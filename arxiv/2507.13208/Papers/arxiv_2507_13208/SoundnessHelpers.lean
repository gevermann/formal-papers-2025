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

public import Papers.arxiv_2507_13208.Unification
public import Papers.arxiv_2507_13208.InstBVarCompat

import Mathlib.Tactic

/-!
# Helper Lemmas for Unification Soundness and Congruence

This module establishes the NbE pattern-substitution compatibility and Gödel similarity-congruence
lemmas needed for the soundness and completeness proofs of `hopsu`:

- `etaLongBetaNorm_toTerm_subst`, `etaLongBetaNorm_subst_patternSubst`: applying a `PatternSubst`
  on `NipkowTerm` agrees modulo $\alpha\beta\eta$ with applying its `Subst` embedding on `Term`.
- `termSim_subst_congr_fv` and `termSim_ge_min_subst`: congruence of `termSim` and
  $(\mathcal{R}, \mu)$-equivalence under substitutions that are pointwise similar on free
  variables under `TNorm.godel`.

## Main declarations

- `etaLongBetaNorm_toTerm_subst`, `etaLongBetaNorm_subst_patternSubst`: pattern-substitution
  commutation with normalization.
- `termSim_subst_congr_fv`, `termSim_ge_min_subst`: Gödel similarity congruence under
  pointwise similar substitutions.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 2 and Section 3: substitution $\alpha\beta\eta$-compatibility and
  congruence of $\simeq_{\mathcal{R}, \mu}$.

## Formalization Notes

None in this module.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

/-! ### Pattern Substitution Compatibility Modulo Alpha-Beta-Eta -/

section PatternSubstCompatibility

variable {B : Type u} {F : Type v} {V : Type w}

/-- Applying a well-typed `PatternSubst` on `NipkowTerm` coincides modulo $\alpha\beta\eta$ with
applying its `Subst` embedding on `Term`. -/
theorem etaLongBetaNorm_toTerm_subst {sig : Signature B F V} {ϑ : PatternSubst B F V}
    (hwt : IsWellTypedPatternSubst sig ϑ) {Γ : List (SimpleType B)}
    {t : NipkowTerm B F V} {τ : SimpleType B} (ht : NipkowTerm.WellTyped sig Γ t τ) :
    etaLongBetaNorm (ht.subst hwt).toTerm_hasType =
      etaLongBetaNorm (hasType_subst hwt.toSubst ht.toTerm_hasType) := by
  induction ht with
  | @lam Γ τ₁ τ₂ body hbody ih =>
    have hL :
        etaLongBetaNorm ((NipkowTerm.WellTyped.lam hbody).subst hwt).toTerm_hasType =
        .lam τ₁ (etaLongBetaNorm (hbody.subst hwt).toTerm_hasType) :=
      (etaLongBetaNorm_congr_term (by simp) _
        (HasType.lam (hbody.subst hwt).toTerm_hasType)).trans
          (etaLongBetaNorm_lam (hbody.subst hwt).toTerm_hasType)
    have hR :
        etaLongBetaNorm (hasType_subst hwt.toSubst
          (NipkowTerm.WellTyped.lam hbody).toTerm_hasType) =
        .lam τ₁ (etaLongBetaNorm (hasType_subst hwt.toSubst hbody.toTerm_hasType)) :=
      (etaLongBetaNorm_congr_term (by simp) _
        (hasType_subst hwt.toSubst (HasType.lam hbody.toTerm_hasType))).trans
          (etaLongBetaNorm_subst_lam hwt.toSubst hbody.toTerm_hasType)
    rw [hL, hR, ih]
  | @rigid Γ ha τs δ args hr hh hlen hargs ih =>
    have hts_sub : List.Forall₂ (HasType sig Γ)
        ((args.map (NipkowTerm.subst ϑ)).map NipkowTerm.toTerm) τs := by
      rw [List.forall₂_iff_get]
      refine ⟨by simp [hlen], fun k hk₁ _ ↦ ?_⟩
      have hk_args : k < args.length := by simpa using hk₁
      simp only [List.get_eq_getElem, List.getElem_map]
      exact ((hargs k hk_args).subst hwt).toTerm_hasType
    have hts_orig : List.Forall₂ (HasType sig Γ) (args.map NipkowTerm.toTerm) τs := by
      rw [List.forall₂_iff_get]
      refine ⟨by simp [hlen], fun k hk₁ _ ↦ ?_⟩
      have hk_args : k < args.length := by simpa using hk₁
      simp only [List.get_eq_getElem, List.getElem_map]
      exact (hargs k hk_args).toTerm_hasType
    cases ha with
    | const c =>
      have hc : sig.constType c = mkArrow τs (.base δ) := hh
      obtain ⟨argsL, hL_eq, hrelL⟩ := etaLongBetaNorm_subst_const_apps
        (isWellTypedSubst_id sig) hc hts_sub
      obtain ⟨argsR, hR_eq, hrelR⟩ := etaLongBetaNorm_subst_const_apps hwt.toSubst hc hts_orig
      have heq_tL :
          ((NipkowTerm.rigid (.const c) args).subst ϑ).toTerm =
            ((Term.const c).apps ((args.map (NipkowTerm.subst ϑ)).map NipkowTerm.toTerm)).subst
              idSubst := by
        rw [NipkowTerm.subst_rigid, NipkowTerm.toTerm_rigid, subst_apps, subst_const, List.map_map]
        congr 1
        rw [List.map_map]
        exact List.map_congr_left fun u _ ↦ (subst_id _).symm
      have hL :
          etaLongBetaNorm ((NipkowTerm.WellTyped.rigid hr hh hlen hargs).subst hwt).toTerm_hasType =
          .neutral (.const c) argsL :=
        (etaLongBetaNorm_congr_term heq_tL _
          (hasType_subst (isWellTypedSubst_id sig)
            (HasType.apps (hc ▸ HasType.const) hts_sub))).trans hL_eq
      have hR :
          etaLongBetaNorm (hasType_subst hwt.toSubst
            (NipkowTerm.WellTyped.rigid hr hh hlen hargs).toTerm_hasType) =
          .neutral (.const c) argsR :=
        (etaLongBetaNorm_congr_term (by simp) _
          (hasType_subst hwt.toSubst (HasType.apps (hc ▸ HasType.const) hts_orig))).trans hR_eq
      rw [hL, hR]
      congr 1
      have hlenL : argsL.length = args.length := by simpa using hrelL.length_eq.symm
      have hlenR : argsR.length = args.length := by simpa using hrelR.length_eq.symm
      refine List.ext_getElem (hlenL.trans hlenR.symm) fun k hk₁ hk₂ ↦ ?_
      have hk_a : k < args.length := hlenL ▸ hk₁
      obtain ⟨τL, htL, heqL⟩ := (List.forall₂_iff_get.mp hrelL).2 k (by simpa using hk_a) hk₁
      obtain ⟨τR, htR, heqR⟩ := (List.forall₂_iff_get.mp hrelR).2 k (by simpa using hk_a) hk₂
      simp only [List.get_eq_getElem, List.getElem_map] at htL heqL htR heqR
      have hτL : τL = τs[k]'(hlen ▸ hk_a) := htL.unique ((hargs k hk_a).subst hwt).toTerm_hasType
      have hτR : τR = τs[k]'(hlen ▸ hk_a) := htR.unique (hargs k hk_a).toTerm_hasType
      subst hτL; subst hτR
      exact heqL.trans
        ((etaLongBetaNorm_congr_term (subst_id _)
            (hasType_subst (isWellTypedSubst_id sig) htL)
            ((hargs k hk_a).subst hwt).toTerm_hasType).trans
          ((ih k hk_a).trans
            ((etaLongBetaNorm_irrel
              (hasType_subst hwt.toSubst (hargs k hk_a).toTerm_hasType)
              (hasType_subst hwt.toSubst htR)).trans heqR.symm)))
    | bvar i =>
      have hi : Γ[i]? = some (mkArrow τs (.base δ)) := hh
      obtain ⟨argsL, hL_eq, hrelL⟩ := etaLongBetaNorm_subst_bvar_apps
        (isWellTypedSubst_id sig) hi hts_sub
      obtain ⟨argsR, hR_eq, hrelR⟩ := etaLongBetaNorm_subst_bvar_apps hwt.toSubst hi hts_orig
      have heq_tL :
          ((NipkowTerm.rigid (.bvar i) args).subst ϑ).toTerm =
            ((Term.bvar i).apps ((args.map (NipkowTerm.subst ϑ)).map NipkowTerm.toTerm)).subst
              idSubst := by
        rw [NipkowTerm.subst_rigid, NipkowTerm.toTerm_rigid, subst_apps, subst_bvar, List.map_map]
        congr 1
        rw [List.map_map]
        exact List.map_congr_left fun u _ ↦ (subst_id _).symm
      have hL :
          etaLongBetaNorm ((NipkowTerm.WellTyped.rigid hr hh hlen hargs).subst hwt).toTerm_hasType =
          .neutral (.bvar i) argsL :=
        (etaLongBetaNorm_congr_term heq_tL _
          (hasType_subst (isWellTypedSubst_id sig)
            (HasType.apps (HasType.bvar hi) hts_sub))).trans hL_eq
      have hR :
          etaLongBetaNorm (hasType_subst hwt.toSubst
            (NipkowTerm.WellTyped.rigid hr hh hlen hargs).toTerm_hasType) =
          .neutral (.bvar i) argsR :=
        (etaLongBetaNorm_congr_term (by simp) _
          (hasType_subst hwt.toSubst (HasType.apps (HasType.bvar hi) hts_orig))).trans hR_eq
      rw [hL, hR]
      congr 1
      have hlenL : argsL.length = args.length := by simpa using hrelL.length_eq.symm
      have hlenR : argsR.length = args.length := by simpa using hrelR.length_eq.symm
      refine List.ext_getElem (hlenL.trans hlenR.symm) fun k hk₁ hk₂ ↦ ?_
      have hk_a : k < args.length := hlenL ▸ hk₁
      obtain ⟨τL, htL, heqL⟩ := (List.forall₂_iff_get.mp hrelL).2 k (by simpa using hk_a) hk₁
      obtain ⟨τR, htR, heqR⟩ := (List.forall₂_iff_get.mp hrelR).2 k (by simpa using hk_a) hk₂
      simp only [List.get_eq_getElem, List.getElem_map] at htL heqL htR heqR
      have hτL : τL = τs[k]'(hlen ▸ hk_a) := htL.unique ((hargs k hk_a).subst hwt).toTerm_hasType
      have hτR : τR = τs[k]'(hlen ▸ hk_a) := htR.unique (hargs k hk_a).toTerm_hasType
      subst hτL; subst hτR
      exact heqL.trans
        ((etaLongBetaNorm_congr_term (subst_id _)
            (hasType_subst (isWellTypedSubst_id sig) htL)
            ((hargs k hk_a).subst hwt).toTerm_hasType).trans
          ((ih k hk_a).trans
            ((etaLongBetaNorm_irrel
              (hasType_subst hwt.toSubst (hargs k hk_a).toTerm_hasType)
              (hasType_subst hwt.toSubst htR)).trans heqR.symm)))
    | fvar _ => exact False.elim hr
  | @flex Γ X τs δ xs hX hlen hxs =>
    cases h : ϑ X with
    | none =>
      refine etaLongBetaNorm_congr_term ?_ _ _
      rw [NipkowTerm.subst_flex, h, NipkowTerm.toTerm_flex, subst_apps,
        subst_fvar, PatternSubst.toSubst_apply, h, List.map_map]
      congr 1
    | some u =>
      have hu : NipkowTerm.WellTyped sig [] u (mkArrow τs (.base δ)) := hX ▸ hwt X u h
      have hstrip := hu.stripLams (Δ := τs)
      rw [List.append_nil] at hstrip
      have hlen_eq : u = NipkowTerm.lams τs (NipkowTerm.stripLams τs.length u) :=
        NipkowTerm.WellTyped.eq_lams_stripLams hu
      have hinst := etaLongBetaNorm_instBVar hlen hxs hstrip
      refine (etaLongBetaNorm_congr_term ?_ _ _).trans
        (hinst.trans (etaLongBetaNorm_congr_term ?_ _ _))
      · simp [NipkowTerm.subst_flex, h, hlen]
      · simp only [NipkowTerm.toTerm_flex, Term.subst_apps, Term.subst_fvar,
          PatternSubst.toSubst_apply, h, List.map_map]
        have hmap : xs.map (Term.subst ϑ.toSubst ∘ Term.bvar) = xs.map Term.bvar :=
          List.map_congr_left fun _ _ ↦ rfl
        rw [hmap, ← hlen_eq]

/-- Substituting a well-typed `PatternSubst` on a `NipkowTerm` and then applying `τ` yields the
same $\eta$-long $\beta$-normal form as applying `compSubst ϑ.toSubst τ` to the original term. -/
theorem etaLongBetaNorm_subst_patternSubst {sig : Signature B F V} {ϑ : PatternSubst B F V}
    (hwt : IsWellTypedPatternSubst sig ϑ) {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    {Γ : List (SimpleType B)} {t : NipkowTerm B F V} {σ : SimpleType B}
    (ht : NipkowTerm.WellTyped sig Γ t σ) :
    etaLongBetaNorm (hasType_subst hτ (ht.subst hwt).toTerm_hasType) =
      etaLongBetaNorm (hasType_subst (hwt.toSubst.comp hτ) ht.toTerm_hasType) := by
  have h1 := etaLongBetaNorm_subst_congr hτ (ht.subst hwt).toTerm_hasType
    (hasType_subst hwt.toSubst ht.toTerm_hasType) (etaLongBetaNorm_toTerm_subst hwt ht)
  exact h1.trans (etaLongBetaNorm_compSubst hwt.toSubst hτ ht.toTerm_hasType).symm

end PatternSubstCompatibility

/-! ### Gödel Similarity Congruence Under Pointwise Similar Substitutions -/

section SubstSimilarityCongruence

variable {B : Type u} {F : Type v} {V : Type w}

private def SimAtLeastRel [DecidableEq B]
    (T : TNorm) (R_A : FuzzyRel (HeadAtom F V)) (d : unitInterval) :
    (τ : SimpleType B) → Sem B F V τ → Sem B F V τ → Prop
  | .base _, v₁, v₂ => ∀ lvl, d ≤ normalTermSim T R_A (v₁ lvl) (v₂ lvl)
  | .arrow τ₁ τ₂, f₁, f₂ => ∀ a₁ a₂, SimAtLeastRel T R_A d τ₁ a₁ a₂ →
      SimAtLeastRel T R_A d τ₂ (f₁ a₁) (f₂ a₂)

private lemma normalTermSim_appendArg_ge [DecidableEq B]
    {T : TNorm} (hidem : ∀ x : unitInterval, T x x = x)
    {R_A : FuzzyRel (HeadAtom F V)} {d : unitInterval}
    {nt₁ nt₂ u₁ u₂ : NormalTerm B F V}
    (hnt : d ≤ normalTermSim T R_A nt₁ nt₂) (hu : d ≤ normalTermSim T R_A u₁ u₂) :
    d ≤ normalTermSim T R_A (nt₁.appendArg u₁) (nt₂.appendArg u₂) := by
  cases nt₁ with
  | lam _ _ =>
    cases nt₂ with
    | lam _ _ => exact hnt
    | neutral _ _ =>
      simp only [NormalTerm.appendArg_lam, NormalTerm.appendArg_neutral]
      rw [normalTermSim_lam_neutral] at hnt ⊢; exact hnt
  | neutral h₁ args₁ =>
    cases nt₂ with
    | lam _ _ =>
      simp only [NormalTerm.appendArg_neutral, NormalTerm.appendArg_lam]
      rw [normalTermSim_neutral_lam] at hnt ⊢; exact hnt
    | neutral h₂ args₂ =>
      simp only [normalTermSim_neutral_neutral, NormalTerm.appendArg_neutral] at hnt ⊢
      by_cases hlen : args₁.length = args₂.length
      · simp only [hlen, ↓reduceIte] at hnt
        have hlen' : (args₁ ++ [u₁]).length = (args₂ ++ [u₂]).length := by simp [hlen]
        simp only [hlen', ↓reduceIte]
        rw [List.zipWith_append (by omega), List.zipWith_cons_cons,
          List.zipWith_nil_left, foldTNorm_append, foldTNorm_cons, foldTNorm_nil, T.one_right,
          ← T.assoc, ← hidem d]
        exact T.mono hnt hu
      · simp only [hlen, ↓reduceIte] at hnt
        have hd0 : d = 0 := le_antisymm hnt bot_le
        subst hd0; exact bot_le

private theorem simAtLeastRel_reify_and_reflect [DecidableEq B]
    {T : TNorm} (hidem : ∀ x : unitInterval, T x x = x)
    {R_A : FuzzyRel (HeadAtom F V)} (hR_refl : ∀ h, R_A h h = 1) (d : unitInterval)
    (τ : SimpleType B) :
    (∀ v₁ v₂, SimAtLeastRel T R_A d τ v₁ v₂ →
      ∀ lvl, d ≤ normalTermSim T R_A (reify B F V τ v₁ lvl) (reify B F V τ v₂ lvl)) ∧
    (∀ ne₁ ne₂, (∀ lvl, d ≤ normalTermSim T R_A (ne₁ lvl) (ne₂ lvl)) →
      SimAtLeastRel T R_A d τ (reflect B F V τ ne₁) (reflect B F V τ ne₂)) := by
  induction τ with
  | base _ => exact ⟨fun _ _ h lvl ↦ h lvl, fun _ _ h lvl ↦ h lvl⟩
  | arrow τ₁ τ₂ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · intro f₁ f₂ hf lvl
      simp only [reify_arrow, normalTermSim_lam_lam, ↓reduceIte]
      apply ih₂.1; apply hf
      exact ih₁.2 _ _ (fun _ ↦ by
        simp only [normalTermSim_neutral_neutral, List.length_nil, ↓reduceIte,
          List.zipWith_nil_left, foldTNorm_nil, T.one_right, hR_refl]
        exact le_top)
    · intro ne₁ ne₂ hne a₁ a₂ ha
      apply ih₂.2; intro lvl
      exact normalTermSim_appendArg_ge hidem (hne lvl) (ih₁.1 a₁ a₂ ha lvl)

private def SimAtLeastEnv [DecidableEq B]
    (T : TNorm) (R_A : FuzzyRel (HeadAtom F V)) (d : unitInterval)
    (Γ : List (SimpleType B)) (ρ₁ ρ₂ : SemEnv B F V Γ) : Prop :=
  ∀ (i : ℕ) (σ : SimpleType B) (hi : Γ[i]? = some σ),
    SimAtLeastRel T R_A d σ (ρ₁ i σ hi) (ρ₂ i σ hi)

private lemma SimAtLeastEnv.cons [DecidableEq B]
    {T : TNorm} {R_A : FuzzyRel (HeadAtom F V)} {d : unitInterval}
    {Γ : List (SimpleType B)} {τ₁ : SimpleType B}
    {v₁ v₂ : Sem B F V τ₁} (hv : SimAtLeastRel T R_A d τ₁ v₁ v₂)
    {ρ₁ ρ₂ : SemEnv B F V Γ} (hρ : SimAtLeastEnv T R_A d Γ ρ₁ ρ₂) :
    SimAtLeastEnv T R_A d (τ₁ :: Γ) (SemEnv.cons v₁ ρ₁) (SemEnv.cons v₂ ρ₂)
  | 0, _, hi => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact hv
  | i + 1, τ, hi => hρ i τ (by simpa using hi)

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

private lemma eval_weaken_eq_of_agree {sig : Signature B F V} {Δ Γ : List (SimpleType B)}
    {t : Term B F V} {τ : SimpleType B}
    (ha : HasType sig Δ t τ) (hb : HasType sig (Δ ++ Γ) t τ)
    {ρ : SemEnv B F V Δ} {ρ' : SemEnv B F V (Δ ++ Γ)}
    (hagree : ∀ i σ hi₀ hi₁, ρ i σ hi₀ = ρ' i σ hi₁) :
    eval ha ρ = eval hb ρ' := by
  induction ha with
  | bvar hi₀ => cases hb with
    | bvar hi₁ => rw [eval_bvar, eval_bvar]; exact hagree _ _ hi₀ hi₁
  | fvar => cases hb; rw [eval_fvar, eval_fvar]
  | const => cases hb; rw [eval_const, eval_const]
  | lam hbody ih =>
    cases hb with
    | lam hb_body =>
      rw [eval_lam hbody ρ, eval_lam hb_body ρ']
      funext a
      refine ih hb_body (ρ' := SemEnv.cons a ρ') fun i σ hi₀ hi₁ ↦ ?_
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi₀ hi₁
        subst hi₀; rfl
      | succ k => exact hagree k σ (by simpa using hi₀) (by simpa using hi₁)
  | @app _ _ _ τ₁ _ hf₀ ha₀ ihf iha =>
    cases hb with
    | @app _ _ _ τ₁' _ hf₁ ha₁ =>
      have hτ : τ₁ = τ₁' := (SimpleType.arrow_inj.mp ((hf₀.weaken (Δ := Γ)).unique hf₁)).1
      subst hτ
      rw [eval_app hf₀ ha₀, eval_app hf₁ ha₁, ihf hf₁ hagree, iha ha₁ hagree]

private lemma eval_weaken_simAtLeastRel [DecidableEq B]
    {T : TNorm} {R_A : FuzzyRel (HeadAtom F V)} {d : unitInterval}
    {sig : Signature B F V} {Δ Γ : List (SimpleType B)} {t₁ t₂ : Term B F V} {τ : SimpleType B}
    (h₀ : HasType sig Δ t₁ τ) (h₁ : HasType sig (Δ ++ Γ) t₁ τ)
    (h₂₀ : HasType sig Δ t₂ τ) (h₂₁ : HasType sig (Δ ++ Γ) t₂ τ)
    {ρ₁ : SemEnv B F V Δ} {ρ₁' : SemEnv B F V (Δ ++ Γ)}
    {ρ₂ : SemEnv B F V Δ} {ρ₂' : SemEnv B F V (Δ ++ Γ)}
    (heq₁ : ∀ i σ hi₀ hi₁, ρ₁ i σ hi₀ = ρ₁' i σ hi₁)
    (heq₂ : ∀ i σ hi₀ hi₁, ρ₂ i σ hi₀ = ρ₂' i σ hi₁)
    (hsim : SimAtLeastRel T R_A d τ (eval h₀ ρ₁) (eval h₂₀ ρ₂)) :
    SimAtLeastRel T R_A d τ (eval h₁ ρ₁') (eval h₂₁ ρ₂') := by
  rw [← eval_weaken_eq_of_agree h₀ h₁ heq₁, ← eval_weaken_eq_of_agree h₂₀ h₂₁ heq₂]
  exact hsim

private lemma normalTerm_simAtLeastRel_apps [DecidableEq B]
    {T : TNorm} {R_A : FuzzyRel (HeadAtom F V)} {d : unitInterval}
    {sig : Signature B F V} {Γ : List (SimpleType B)} {ρ₁ ρ₂ : SemEnv B F V Γ} :
    ∀ {τs : List (SimpleType B)} {δ : B} {h₁ h₂ : Term B F V}
      {ts₁ ts₂ : List (Term B F V)}
      (hh₁ : HasType sig Γ h₁ (mkArrow τs (.base δ)))
      (hh₂ : HasType sig Γ h₂ (mkArrow τs (.base δ)))
      (hts₁ : List.Forall₂ (HasType sig Γ) ts₁ τs)
      (hts₂ : List.Forall₂ (HasType sig Γ) ts₂ τs),
      SimAtLeastRel T R_A d (mkArrow τs (.base δ)) (eval hh₁ ρ₁) (eval hh₂ ρ₂) →
      (∀ (k : ℕ) (hk₁ : k < ts₁.length) (hk₂ : k < ts₂.length) (hkτ : k < τs.length),
        SimAtLeastRel T R_A d (τs[k]'hkτ)
          (eval ((List.forall₂_iff_get.mp hts₁).2 k hk₁ hkτ) ρ₁)
          (eval ((List.forall₂_iff_get.mp hts₂).2 k hk₂ hkτ) ρ₂)) →
      SimAtLeastRel T R_A d (.base δ)
        (eval (HasType.apps hh₁ hts₁) ρ₁) (eval (HasType.apps hh₂ hts₂) ρ₂)
  | [], _, _, _, _, _, hh₁, hh₂, .nil, .nil, hhead, _ => hhead
  | _ :: _, _, _, _, _ :: _, _ :: _, hh₁, hh₂,
      .cons ht₁ hts₁, .cons ht₂ hts₂, hhead, hargs => by
    have ht₀ := hargs 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hhead' : SimAtLeastRel T R_A d (mkArrow _ _)
        (eval (HasType.app hh₁ ht₁) ρ₁) (eval (HasType.app hh₂ ht₂) ρ₂) := by
      have hh₁' : HasType sig Γ _ (_ ⟹ mkArrow _ _) := hh₁
      have hh₂' : HasType sig Γ _ (_ ⟹ mkArrow _ _) := hh₂
      rw [eval_app hh₁' ht₁, eval_app hh₂' ht₂]
      exact hhead _ _ ht₀
    exact normalTerm_simAtLeastRel_apps (HasType.app hh₁ ht₁) (HasType.app hh₂ ht₂) hts₁ hts₂
      hhead' (fun k hk₁ hk₂ hkτ ↦ hargs (k + 1) (Nat.succ_lt_succ hk₁)
        (Nat.succ_lt_succ hk₂) (Nat.succ_lt_succ hkτ))

private lemma headAtom_inv_bvar {sig : Signature B F V} {Γ : List (SimpleType B)}
    {i : ℕ} {args : List (NormalTerm B F V)} {τ : SimpleType B}
    (ht : NormalTerm.WellTyped sig Γ (.neutral (.bvar i) args) τ) :
    ∃ (τs : List (SimpleType B)) (δ : B) (hlen : args.length = τs.length),
      τ = .base δ ∧ Γ[i]? = some (mkArrow τs (.base δ)) ∧
      ∀ (k : ℕ) (hk : k < args.length),
        NormalTerm.WellTyped sig Γ args[k] (τs[k]'(hlen ▸ hk)) := by
  cases ht with | neutral hh hlen hargs => exact ⟨_, _, hlen, rfl, hh, hargs⟩

private lemma headAtom_inv_fvar {sig : Signature B F V} {Γ : List (SimpleType B)}
    {X : V} {args : List (NormalTerm B F V)} {τ : SimpleType B}
    (ht : NormalTerm.WellTyped sig Γ (.neutral (.fvar X) args) τ) :
    ∃ (τs : List (SimpleType B)) (δ : B) (hlen : args.length = τs.length),
      τ = .base δ ∧ sig.varType X = mkArrow τs (.base δ) ∧
      ∀ (k : ℕ) (hk : k < args.length),
        NormalTerm.WellTyped sig Γ args[k] (τs[k]'(hlen ▸ hk)) := by
  cases ht with | neutral hh hlen hargs => exact ⟨_, _, hlen, rfl, hh, hargs⟩

private lemma headAtom_inv_const {sig : Signature B F V} {Γ : List (SimpleType B)}
    {c : F} {args : List (NormalTerm B F V)} {τ : SimpleType B}
    (ht : NormalTerm.WellTyped sig Γ (.neutral (.const c) args) τ) :
    ∃ (τs : List (SimpleType B)) (δ : B) (hlen : args.length = τs.length),
      τ = .base δ ∧ sig.constType c = mkArrow τs (.base δ) ∧
      ∀ (k : ℕ) (hk : k < args.length),
        NormalTerm.WellTyped sig Γ args[k] (τs[k]'(hlen ▸ hk)) := by
  cases ht with | neutral hh hlen hargs => exact ⟨_, _, hlen, rfl, hh, hargs⟩

private lemma headAtom_inv_lam {sig : Signature B F V} {Γ : List (SimpleType B)}
    {τ₁ : SimpleType B} {body : NormalTerm B F V} {τ : SimpleType B}
    (ht : NormalTerm.WellTyped sig Γ (.lam τ₁ body) τ) :
    ∃ τ₂ : SimpleType B, τ = (τ₁ ⟹ τ₂) ∧ NormalTerm.WellTyped sig (τ₁ :: Γ) body τ₂ := by
  cases ht with | lam hbody => exact ⟨_, rfl, hbody⟩

private theorem eval_normalTerm_simAtLeastRel_aux [DecidableEq B]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A)
    {T : TNorm} (hidem : ∀ x : unitInterval, T x x = x) (hR_refl : ∀ h, R_A h h = 1)
    {d : unitInterval} (hd_pos : 0 < d) :
    ∀ (n : ℕ) (nt₁ nt₂ : NormalTerm B F V) (Γ : List (SimpleType B)) (τ : SimpleType B)
      (hnt₁ : NormalTerm.WellTyped sig Γ nt₁ τ) (hnt₂ : NormalTerm.WellTyped sig Γ nt₂ τ)
      {ρ₁ ρ₂ : SemEnv B F V Γ},
      nt₁.size ≤ n → SimAtLeastEnv T R_A d Γ ρ₁ ρ₂ → d ≤ normalTermSim T R_A nt₁ nt₂ →
      SimAtLeastRel T R_A d τ (eval hnt₁.toTerm_hasType ρ₁) (eval hnt₂.toTerm_hasType ρ₂)
  | _, .lam _ _, .neutral _ _, _, _, _, _, _, _, _, _, hd => by
    rw [normalTermSim_lam_neutral] at hd; exact absurd hd (not_le_of_gt hd_pos)
  | _, .neutral _ _, .lam _ _, _, _, _, _, _, _, _, _, hd => by
    rw [normalTermSim_neutral_lam] at hd; exact absurd hd (not_le_of_gt hd_pos)
  | 0, .lam _ _, .lam _ _, _, _, _, _, _, _, hsize, _, _ => by
    rw [NormalTerm.size_lam] at hsize; omega
  | n + 1, .lam τ₁ body₁, .lam τ₂ body₂, Γ, τ, hnt₁, hnt₂, ρ₁, ρ₂, hsize, hρ, hd => by
    rw [normalTermSim_lam_lam] at hd
    split_ifs at hd with hτ
    · subst hτ
      obtain ⟨σ₁, hty₁, hbody₁⟩ := headAtom_inv_lam hnt₁
      obtain ⟨σ₂, hty₂, hbody₂⟩ := headAtom_inv_lam hnt₂
      rw [hty₁] at hty₂
      have hσeq : σ₁ = σ₂ := (SimpleType.arrow_inj.mp hty₂).2
      subst hσeq; subst hty₁
      rw [eval_irrel (by simp) hnt₁.toTerm_hasType (HasType.lam hbody₁.toTerm_hasType) ρ₁,
          eval_irrel (by simp) hnt₂.toTerm_hasType (HasType.lam hbody₂.toTerm_hasType) ρ₂,
          eval_lam hbody₁.toTerm_hasType ρ₁, eval_lam hbody₂.toTerm_hasType ρ₂]
      rw [NormalTerm.size_lam] at hsize
      exact fun _ _ ha ↦ eval_normalTerm_simAtLeastRel_aux hA hidem hR_refl hd_pos n
        body₁ body₂ (τ₁ :: Γ) σ₁ hbody₁ hbody₂ (by omega) (hρ.cons ha) hd
    · exact absurd hd (not_le_of_gt hd_pos)
  | 0, .neutral _ _, .neutral _ _, _, _, _, _, _, _, hsize, _, _ => by
    rw [NormalTerm.size_neutral] at hsize; omega
  | n + 1, .neutral h₁ args₁, .neutral h₂ args₂, Γ, τ, hnt₁, hnt₂, ρ₁, ρ₂, hsize, hρ, hd => by
    have hpos : 0 < normalTermSim T R_A (.neutral h₁ args₁) (.neutral h₂ args₂) :=
      lt_of_lt_of_le hd_pos hd
    obtain ⟨hlen, hh_pos, _⟩ := neutral_sim_pos_parts hpos
    simp only [normalTermSim_neutral_neutral, hlen, ↓reduceIte] at hd
    have hd_head : d ≤ R_A h₁ h₂ := hd.trans (T.le_left _ _)
    have hd_args : ∀ (k : ℕ) (hk₁ : k < args₁.length) (hk₂ : k < args₂.length),
        d ≤ normalTermSim T R_A args₁[k] args₂[k] := by
      intro k hk₁ hk₂
      have hmem : normalTermSim T R_A args₁[k] args₂[k] ∈
          List.zipWith (normalTermSim T R_A) args₁ args₂ := by
        rw [List.mem_iff_getElem]
        exact ⟨k, by simp only [List.length_zipWith, hlen, min_self]; exact hk₂, by simp⟩
      exact hd.trans ((T.le_right _ _).trans (foldTNorm_le_of_mem T hmem))
    rw [NormalTerm.size_neutral] at hsize
    have hsz_lt : ∀ (k : ℕ) (hk : k < args₁.length), args₁[k].size ≤ n := fun k hk ↦ by
      have h1 := List.le_sum_of_mem
        (List.mem_map_of_mem (f := NormalTerm.size) (List.getElem_mem hk))
      omega
    rcases headAtom_eq_of_sim_pos hA hh_pos with
      ⟨i, rfl, rfl⟩ | ⟨X, rfl, rfl⟩ | ⟨f, g, rfl, rfl, hfg⟩
    · obtain ⟨τs₁, δ₁, hlen₁, hty₁, hi₁, hargs₁⟩ := headAtom_inv_bvar hnt₁
      obtain ⟨τs₂, δ₂, hlen₂, hty₂, hi₂, hargs₂⟩ := headAtom_inv_bvar hnt₂
      rw [hty₁] at hty₂; cases SimpleType.base.inj hty₂; subst hty₁
      rw [hi₁] at hi₂; obtain ⟨hτs, _⟩ := mkArrow_base_inj (Option.some.inj hi₂); subst hτs
      have hts₁ : List.Forall₂ (HasType sig Γ) (args₁.map NormalTerm.toTerm) τs₁ := by
        rw [List.forall₂_iff_get]; refine ⟨by simp [hlen₁], fun k hk₁ _ ↦ ?_⟩
        simp only [List.get_eq_getElem, List.getElem_map]
        exact (hargs₁ k (by simpa using hk₁)).toTerm_hasType
      have hts₂ : List.Forall₂ (HasType sig Γ) (args₂.map NormalTerm.toTerm) τs₁ := by
        rw [List.forall₂_iff_get]; refine ⟨by simp [hlen₂], fun k hk₁ _ ↦ ?_⟩
        simp only [List.get_eq_getElem, List.getElem_map]
        exact (hargs₂ k (by simpa using hk₁)).toTerm_hasType
      rw [eval_irrel (by simp) hnt₁.toTerm_hasType (HasType.apps (HasType.bvar hi₁) hts₁) ρ₁,
          eval_irrel (by simp) hnt₂.toTerm_hasType (HasType.apps (HasType.bvar hi₁) hts₂) ρ₂]
      refine normalTerm_simAtLeastRel_apps (HasType.bvar hi₁) (HasType.bvar hi₁) hts₁ hts₂ ?_ ?_
      · rw [eval_bvar hi₁ ρ₁, eval_bvar hi₁ ρ₂]; exact hρ i (mkArrow τs₁ (.base δ₁)) hi₁
      · intro k hk₁ hk₂ hkτ
        have hk_a₁ : k < args₁.length := by simpa using hk₁
        have hk_a₂ : k < args₂.length := by simpa using hk₂
        rw [eval_irrel (by simp) ((List.forall₂_iff_get.mp hts₁).2 k hk₁ hkτ)
              (hargs₁ k hk_a₁).toTerm_hasType ρ₁,
            eval_irrel (by simp) ((List.forall₂_iff_get.mp hts₂).2 k hk₂ hkτ)
              (hargs₂ k hk_a₂).toTerm_hasType ρ₂]
        exact eval_normalTerm_simAtLeastRel_aux hA hidem hR_refl hd_pos n
          args₁[k] args₂[k] Γ (τs₁[k]'(hlen₁ ▸ hk_a₁))
          (hargs₁ k hk_a₁) (hargs₂ k hk_a₂) (hsz_lt k hk_a₁) hρ (hd_args k hk_a₁ hk_a₂)
    · obtain ⟨τs₁, δ₁, hlen₁, hty₁, hX₁, hargs₁⟩ := headAtom_inv_fvar hnt₁
      obtain ⟨τs₂, δ₂, hlen₂, hty₂, hX₂, hargs₂⟩ := headAtom_inv_fvar hnt₂
      rw [hty₁] at hty₂; cases SimpleType.base.inj hty₂; subst hty₁
      rw [hX₁] at hX₂; obtain ⟨hτs, _⟩ := mkArrow_base_inj hX₂; subst hτs
      have hts₁ : List.Forall₂ (HasType sig Γ) (args₁.map NormalTerm.toTerm) τs₁ := by
        rw [List.forall₂_iff_get]; refine ⟨by simp [hlen₁], fun k hk₁ _ ↦ ?_⟩
        simp only [List.get_eq_getElem, List.getElem_map]
        exact (hargs₁ k (by simpa using hk₁)).toTerm_hasType
      have hts₂ : List.Forall₂ (HasType sig Γ) (args₂.map NormalTerm.toTerm) τs₁ := by
        rw [List.forall₂_iff_get]; refine ⟨by simp [hlen₂], fun k hk₁ _ ↦ ?_⟩
        simp only [List.get_eq_getElem, List.getElem_map]
        exact (hargs₂ k (by simpa using hk₁)).toTerm_hasType
      have hhead_wt : HasType sig Γ (.fvar X) (mkArrow τs₁ (.base δ₁)) := hX₁ ▸ HasType.fvar
      rw [eval_irrel (by simp) hnt₁.toTerm_hasType (HasType.apps hhead_wt hts₁) ρ₁,
          eval_irrel (by simp) hnt₂.toTerm_hasType (HasType.apps hhead_wt hts₂) ρ₂]
      refine normalTerm_simAtLeastRel_apps hhead_wt hhead_wt hts₁ hts₂ ?_ ?_
      · rw [eval_fvar_eq hX₁ _ ρ₁, eval_fvar_eq hX₁ _ ρ₂]
        exact (simAtLeastRel_reify_and_reflect hidem hR_refl d (mkArrow τs₁ (.base δ₁))).2 _ _
          (fun _ ↦ by
            simp only [normalTermSim_neutral_neutral, List.length_nil, ↓reduceIte,
              List.zipWith_nil_left, foldTNorm_nil, T.one_right, hR_refl]; exact le_top)
      · intro k hk₁ hk₂ hkτ
        have hk_a₁ : k < args₁.length := by simpa using hk₁
        have hk_a₂ : k < args₂.length := by simpa using hk₂
        rw [eval_irrel (by simp) ((List.forall₂_iff_get.mp hts₁).2 k hk₁ hkτ)
              (hargs₁ k hk_a₁).toTerm_hasType ρ₁,
            eval_irrel (by simp) ((List.forall₂_iff_get.mp hts₂).2 k hk₂ hkτ)
              (hargs₂ k hk_a₂).toTerm_hasType ρ₂]
        exact eval_normalTerm_simAtLeastRel_aux hA hidem hR_refl hd_pos n
          args₁[k] args₂[k] Γ (τs₁[k]'(hlen₁ ▸ hk_a₁))
          (hargs₁ k hk_a₁) (hargs₂ k hk_a₂) (hsz_lt k hk_a₁) hρ (hd_args k hk_a₁ hk_a₂)
    · obtain ⟨τs₁, δ₁, hlen₁, hty₁, hf₁, hargs₁⟩ := headAtom_inv_const hnt₁
      obtain ⟨τs₂, δ₂, hlen₂, hty₂, hg₂, hargs₂⟩ := headAtom_inv_const hnt₂
      rw [hty₁] at hty₂; cases SimpleType.base.inj hty₂; subst hty₁
      rw [hf₁, hg₂] at hfg; obtain ⟨hτs, _⟩ := mkArrow_base_inj hfg; subst hτs
      have hts₁ : List.Forall₂ (HasType sig Γ) (args₁.map NormalTerm.toTerm) τs₁ := by
        rw [List.forall₂_iff_get]; refine ⟨by simp [hlen₁], fun k hk₁ _ ↦ ?_⟩
        simp only [List.get_eq_getElem, List.getElem_map]
        exact (hargs₁ k (by simpa using hk₁)).toTerm_hasType
      have hts₂ : List.Forall₂ (HasType sig Γ) (args₂.map NormalTerm.toTerm) τs₁ := by
        rw [List.forall₂_iff_get]; refine ⟨by simp [hlen₂], fun k hk₁ _ ↦ ?_⟩
        simp only [List.get_eq_getElem, List.getElem_map]
        exact (hargs₂ k (by simpa using hk₁)).toTerm_hasType
      have hcf : HasType sig Γ (.const f) (mkArrow τs₁ (.base δ₁)) := hf₁ ▸ HasType.const
      have hcg : HasType sig Γ (.const g) (mkArrow τs₁ (.base δ₁)) := hg₂ ▸ HasType.const
      rw [eval_irrel (by simp) hnt₁.toTerm_hasType (HasType.apps hcf hts₁) ρ₁,
          eval_irrel (by simp) hnt₂.toTerm_hasType (HasType.apps hcg hts₂) ρ₂]
      refine normalTerm_simAtLeastRel_apps hcf hcg hts₁ hts₂ ?_ ?_
      · rw [eval_const_eq hf₁ _ ρ₁, eval_const_eq hg₂ _ ρ₂]
        exact (simAtLeastRel_reify_and_reflect hidem hR_refl d (mkArrow τs₁ (.base δ₁))).2 _ _
          (fun _ ↦ by
            simp only [normalTermSim_neutral_neutral, List.length_nil, ↓reduceIte,
              List.zipWith_nil_left, foldTNorm_nil, T.one_right]; exact hd_head)
      · intro k hk₁ hk₂ hkτ
        have hk_a₁ : k < args₁.length := by simpa using hk₁
        have hk_a₂ : k < args₂.length := by simpa using hk₂
        rw [eval_irrel (by simp) ((List.forall₂_iff_get.mp hts₁).2 k hk₁ hkτ)
              (hargs₁ k hk_a₁).toTerm_hasType ρ₁,
            eval_irrel (by simp) ((List.forall₂_iff_get.mp hts₂).2 k hk₂ hkτ)
              (hargs₂ k hk_a₂).toTerm_hasType ρ₂]
        exact eval_normalTerm_simAtLeastRel_aux hA hidem hR_refl hd_pos n
          args₁[k] args₂[k] Γ (τs₁[k]'(hlen₁ ▸ hk_a₁))
          (hargs₁ k hk_a₁) (hargs₂ k hk_a₂) (hsz_lt k hk_a₁) hρ (hd_args k hk_a₁ hk_a₂)

private lemma eval_subst_simAtLeastRel [DecidableEq B]
    {T : TNorm} (hidem : ∀ x : unitInterval, T x x = x)
    {R_A : FuzzyRel (HeadAtom F V)} (hR_refl : ∀ h, R_A h h = 1)
    {sig : Signature B F V} {σ₁ σ₂ : Subst B F V}
    (hσ₁ : IsWellTypedSubst sig σ₁) (hσ₂ : IsWellTypedSubst sig σ₂) (d : unitInterval)
    (hσ_sem : ∀ X : V, SimAtLeastRel T R_A d (sig.varType X)
      (eval (hσ₁ X) (SemEnv.empty B F V)) (eval (hσ₂ X) (SemEnv.empty B F V)))
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B} (ht : HasType sig Γ t τ)
    {ρ₁ ρ₂ : SemEnv B F V Γ} (hρ : SimAtLeastEnv T R_A d Γ ρ₁ ρ₂) :
    SimAtLeastRel T R_A d τ (eval (hasType_subst hσ₁ ht) ρ₁) (eval (hasType_subst hσ₂ ht) ρ₂) := by
  induction ht with
  | bvar hi =>
    rw [eval_irrel (subst_bvar _ _) (hasType_subst hσ₁ (HasType.bvar hi)) (HasType.bvar hi) ρ₁,
        eval_irrel (subst_bvar _ _) (hasType_subst hσ₂ (HasType.bvar hi)) (HasType.bvar hi) ρ₂,
        eval_bvar hi ρ₁, eval_bvar hi ρ₂]
    exact hρ _ _ hi
  | @fvar Γ X =>
    have h1 : HasType sig Γ (σ₁ X) (sig.varType X) := by simpa using HasType.weaken (Δ := Γ) (hσ₁ X)
    have h2 : HasType sig Γ (σ₂ X) (sig.varType X) := by simpa using HasType.weaken (Δ := Γ) (hσ₂ X)
    rw [eval_irrel rfl (hasType_subst hσ₁ HasType.fvar) h1 ρ₁,
        eval_irrel rfl (hasType_subst hσ₂ HasType.fvar) h2 ρ₂]
    exact eval_weaken_simAtLeastRel (hσ₁ X) (by simpa using h1) (hσ₂ X) (by simpa using h2)
      (fun _ _ h ↦ by simp at h) (fun _ _ h ↦ by simp at h) (hσ_sem X)
  | const =>
    rw [eval_irrel (subst_const _ _) (hasType_subst hσ₁ HasType.const) HasType.const ρ₁,
        eval_irrel (subst_const _ _) (hasType_subst hσ₂ HasType.const) HasType.const ρ₂,
        eval_const, eval_const]
    exact (simAtLeastRel_reify_and_reflect hidem hR_refl d _).2 _ _ (fun _ ↦ by
      simp only [normalTermSim_neutral_neutral, List.length_nil, ↓reduceIte,
        List.zipWith_nil_left, foldTNorm_nil, T.one_right, hR_refl]; exact le_top)
  | lam hbody ih =>
    rw [eval_irrel (subst_lam _ _ _) (hasType_subst hσ₁ (HasType.lam hbody))
          (HasType.lam (hasType_subst hσ₁ hbody)) ρ₁,
        eval_irrel (subst_lam _ _ _) (hasType_subst hσ₂ (HasType.lam hbody))
          (HasType.lam (hasType_subst hσ₂ hbody)) ρ₂,
        eval_lam (hasType_subst hσ₁ hbody) ρ₁, eval_lam (hasType_subst hσ₂ hbody) ρ₂]
    exact fun _ _ ha ↦ ih (hρ.cons ha)
  | app h₁ h₂ ih₁ ih₂ =>
    rw [eval_irrel (subst_app _ _ _) (hasType_subst hσ₁ (HasType.app h₁ h₂))
          (HasType.app (hasType_subst hσ₁ h₁) (hasType_subst hσ₁ h₂)) ρ₁,
        eval_irrel (subst_app _ _ _) (hasType_subst hσ₂ (HasType.app h₁ h₂))
          (HasType.app (hasType_subst hσ₂ h₁) (hasType_subst hσ₂ h₂)) ρ₂,
        eval_app (hasType_subst hσ₁ h₁) (hasType_subst hσ₁ h₂),
        eval_app (hasType_subst hσ₂ h₁) (hasType_subst hσ₂ h₂)]
    exact ih₁ hρ _ _ (ih₂ hρ)

/-- Congruence of `termSim` under `TNorm.godel` for substitutions whose images are pointwise
`≥ d`-similar on `t.fv`. -/
theorem termSim_subst_congr_fv [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsProximityRel R_A)
    {σ₁ σ₂ : Subst B F V} (hσ₁ : IsWellTypedSubst sig σ₁) (hσ₂ : IsWellTypedSubst sig σ₂)
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) {d : unitInterval}
    (hσ : ∀ X ∈ t.fv, d ≤ termSim TNorm.godel R_A (hσ₁ X) (hσ₂ X)) :
    d ≤ termSim TNorm.godel R_A (hasType_subst hσ₁ ht) (hasType_subst hσ₂ ht) := by
  by_cases hd0 : d = 0
  · rw [hd0]; exact bot_le
  · have hd_pos : 0 < d := lt_of_le_of_ne bot_le (Ne.symm hd0)
    have hidem : ∀ x : unitInterval, TNorm.godel x x = x := fun x ↦ by simp [TNorm.godel_apply]
    let σ₁' : Subst B F V := fun X ↦ (etaLongBetaNorm (hσ₁ X)).toTerm
    let σ₂' : Subst B F V := fun X ↦
      if X ∈ t.fv then (etaLongBetaNorm (hσ₂ X)).toTerm else (etaLongBetaNorm (hσ₁ X)).toTerm
    have hσ₁' : IsWellTypedSubst sig σ₁' :=
      fun X ↦ (etaLongBetaNorm_wellTyped (hσ₁ X)).toTerm_hasType
    have hσ₂' : IsWellTypedSubst sig σ₂' := fun X ↦ by
      dsimp only [σ₂']; split_ifs
      · exact (etaLongBetaNorm_wellTyped (hσ₂ X)).toTerm_hasType
      · exact (etaLongBetaNorm_wellTyped (hσ₁ X)).toTerm_hasType
    have heq₁ : etaLongBetaNorm (hasType_subst hσ₁ ht) = etaLongBetaNorm (hasType_subst hσ₁' ht) :=
      etaLongBetaNorm_subst_congr_fv hσ₁ hσ₁' ht fun X _ ↦
        (etaLongBetaNorm_idem (hσ₁ X)).symm
    have heq₂ : etaLongBetaNorm (hasType_subst hσ₂ ht) = etaLongBetaNorm (hasType_subst hσ₂' ht) :=
      etaLongBetaNorm_subst_congr_fv hσ₂ hσ₂' ht fun X hX ↦ by
        have hσ₂X : HasType sig [] (etaLongBetaNorm (hσ₂ X)).toTerm (sig.varType X) :=
          (etaLongBetaNorm_wellTyped (hσ₂ X)).toTerm_hasType
        exact (etaLongBetaNorm_idem (hσ₂ X)).symm.trans
          (etaLongBetaNorm_congr_term (by simp [σ₂', hX]) hσ₂X (hσ₂' X))
    have hσ_sem : ∀ X : V, SimAtLeastRel TNorm.godel R_A d (sig.varType X)
        (eval (hσ₁' X) (SemEnv.empty B F V)) (eval (hσ₂' X) (SemEnv.empty B F V)) := by
      intro X
      have hnt₁ : NormalTerm.WellTyped sig [] (etaLongBetaNorm (hσ₁ X)) (sig.varType X) :=
        etaLongBetaNorm_wellTyped (hσ₁ X)
      by_cases hX : X ∈ t.fv
      · have hnt₂ : NormalTerm.WellTyped sig [] (etaLongBetaNorm (hσ₂ X)) (sig.varType X) :=
          etaLongBetaNorm_wellTyped (hσ₂ X)
        have hstep := eval_normalTerm_simAtLeastRel_aux hA hidem hR.refl hd_pos
          (etaLongBetaNorm (hσ₁ X)).size (etaLongBetaNorm (hσ₁ X)) (etaLongBetaNorm (hσ₂ X))
          [] (sig.varType X) hnt₁ hnt₂ (ρ₁ := SemEnv.empty B F V) (ρ₂ := SemEnv.empty B F V)
          le_rfl (fun _ _ h ↦ by simp at h) (hσ X hX)
        have hl : eval hnt₁.toTerm_hasType (SemEnv.empty B F V) =
            eval (hσ₁' X) (SemEnv.empty B F V) :=
          eval_irrel rfl hnt₁.toTerm_hasType (hσ₁' X) (SemEnv.empty B F V)
        have hr : eval hnt₂.toTerm_hasType (SemEnv.empty B F V) =
            eval (hσ₂' X) (SemEnv.empty B F V) := by
          simp only [σ₂', hX, ↓reduceIte]
        rw [← hl, ← hr]
        exact hstep
      · have hstep := eval_normalTerm_simAtLeastRel_aux hA hidem hR.refl hd_pos
          (etaLongBetaNorm (hσ₁ X)).size (etaLongBetaNorm (hσ₁ X)) (etaLongBetaNorm (hσ₁ X))
          [] (sig.varType X) hnt₁ hnt₁ (ρ₁ := SemEnv.empty B F V) (ρ₂ := SemEnv.empty B F V)
          le_rfl (fun _ _ h ↦ by simp at h)
          (by rw [(normalTermSim_proximity TNorm.godel hR).refl]; exact le_top)
        have hl : eval hnt₁.toTerm_hasType (SemEnv.empty B F V) =
            eval (hσ₁' X) (SemEnv.empty B F V) :=
          eval_irrel rfl hnt₁.toTerm_hasType (hσ₁' X) (SemEnv.empty B F V)
        have hr : eval hnt₁.toTerm_hasType (SemEnv.empty B F V) =
            eval (hσ₂' X) (SemEnv.empty B F V) := by
          simp only [σ₂', hX, ↓reduceIte]
        rw [← hl, ← hr]
        exact hstep
    have hid_env : SimAtLeastEnv TNorm.godel R_A d Γ (idSemEnv B F V Γ) (idSemEnv B F V Γ) :=
      fun _ _ _ ↦ (simAtLeastRel_reify_and_reflect hidem hR.refl d _).2 _ _ (fun _ ↦ by
        simp only [normalTermSim_neutral_neutral, List.length_nil, ↓reduceIte,
          List.zipWith_nil_left, foldTNorm_nil, TNorm.one_right, hR.refl]; exact le_top)
    have hev := eval_subst_simAtLeastRel hidem hR.refl hσ₁' hσ₂' d hσ_sem ht hid_env
    have hnorm := (simAtLeastRel_reify_and_reflect hidem hR.refl d τ).1 _ _ hev Γ.length
    change d ≤ normalTermSim TNorm.godel R_A
      (etaLongBetaNorm (hasType_subst hσ₁ ht)) (etaLongBetaNorm (hasType_subst hσ₂ ht))
    rw [heq₁, heq₂]
    exact hnorm

/-- Transferring similarity between `t` and `s` across two pointwise `≥ d₁`-similar substitutions
under `TNorm.godel`. -/
theorem termSim_ge_min_subst [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    {σ₁ σ₂ : Subst B F V} (hσ₁ : IsWellTypedSubst sig σ₁) (hσ₂ : IsWellTypedSubst sig σ₂)
    {Γ : List (SimpleType B)} {t s : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) (hs : HasType sig Γ s τ) {d₁ d₂ : unitInterval}
    (hσ : ∀ X ∈ t.fv ∪ s.fv, d₁ ≤ termSim TNorm.godel R_A (hσ₁ X) (hσ₂ X))
    (hts : d₂ ≤ termSim TNorm.godel R_A (hasType_subst hσ₁ ht) (hasType_subst hσ₁ hs)) :
    min d₁ d₂ ≤ termSim TNorm.godel R_A (hasType_subst hσ₂ ht) (hasType_subst hσ₂ hs) := by
  have hL : d₁ ≤ termSim TNorm.godel R_A (hasType_subst hσ₂ ht) (hasType_subst hσ₁ ht) := by
    rw [(termSim_similarity TNorm.godel hR (hasType_subst hσ₂ ht) (hasType_subst hσ₁ ht)
      (hasType_subst hσ₂ ht)).2.1]
    exact termSim_subst_congr_fv hA hR.isProximityRel hσ₁ hσ₂ ht
      fun X hX ↦ hσ X (Finset.mem_union_left _ hX)
  have hR' : d₁ ≤ termSim TNorm.godel R_A (hasType_subst hσ₁ hs) (hasType_subst hσ₂ hs) :=
    termSim_subst_congr_fv hA hR.isProximityRel hσ₁ hσ₂ hs
      fun X hX ↦ hσ X (Finset.mem_union_right _ hX)
  have htr₁ := (termSim_similarity TNorm.godel hR
    (hasType_subst hσ₂ ht) (hasType_subst hσ₁ ht) (hasType_subst hσ₁ hs)).2.2
  rw [TNorm.godel_apply] at htr₁
  have hmid : min d₁ d₂ ≤ termSim TNorm.godel R_A (hasType_subst hσ₂ ht) (hasType_subst hσ₁ hs) :=
    (min_le_min hL hts).trans htr₁
  have htr₂ := (termSim_similarity TNorm.godel hR
    (hasType_subst hσ₂ ht) (hasType_subst hσ₁ hs) (hasType_subst hσ₂ hs)).2.2
  rw [TNorm.godel_apply] at htr₂
  have hle : min d₁ d₂ ≤ min (min d₁ d₂) d₁ := le_min le_rfl (min_le_left _ _)
  exact hle.trans ((min_le_min hmid hR').trans htr₂)

end SubstSimilarityCongruence

end Papers.arxiv_2507_13208
