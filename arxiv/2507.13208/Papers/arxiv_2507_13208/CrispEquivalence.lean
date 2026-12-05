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

public import Papers.arxiv_2507_13208.Completeness

import Mathlib.Tactic

/-!
# Crisp Limit Equivalence (`μ = 1`) and Section 4 Crisp Occurs-Check Example

This module formalizes the pattern-representation bridges, the crisp $\mu = 1$ equivalence, and
the Section 4 crisp occurs-check example from Dundua and Kutsia (`TR-DK-Fuzzy-hopu.tex`,
`arXiv:2507.13208v1`):

1. **Pattern bridges and crisp ($\mu = 1$) equivalence** (`TR-DK-Fuzzy-hopu.tex`, lines 178,
   206–210, 348–355, 787–788):
   - equivalence of `NipkowTerm.IsPattern` and `IsNipkowPattern`
     (`nipkowTerm_isPattern_iff_isNipkowPattern`), and lifting well-typed Nipkow patterns to
     `IsHigherOrderPattern` (`isHigherOrderPattern_of_isNipkowPattern`);
   - characterization of `foldTNorm T xs = 1` (`foldTNorm_eq_one_iff`), the discrete fuzzy
     relation `discreteRel`, and `termSim T discreteRel ht₁ ht₂ = 1 ↔
     etaLongBetaNorm ht₁ = etaLongBetaNorm ht₂` (`termSim_eq_one_iff_etaLongBetaNorm_eq`);
   - exact coincidence of `(discreteRel, 1)`-unifiers with crisp $\alpha\beta\eta$-unifiers
     (`isUnifier_one_discrete_iff`) and the resulting crisp completeness/soundness corollary for
     `hopsu` (`hopsu_crisp_iff`).
2. **Section 4 crisp occurs-check example** (`TR-DK-Fuzzy-hopu.tex`, lines 789–799): starting from
   $\{F \simeq_{\mathcal{R},1}^? c(G),\ G \simeq_{\mathcal{R},1}^? c(F)\}$, `hopsu` executes `LF`
   (calling `varelimsu` through `VE1` and `VE2`) to obtain $[H_2 \simeq^? c(c(H_2))]$, then
   terminates with `.fail`.

## Main declarations

- `nipkowTerm_isPattern_iff_isNipkowPattern`, `isHigherOrderPattern_of_isNipkowPattern`: bridges
  between `NipkowTerm.IsPattern`, `IsNipkowPattern`, and `IsHigherOrderPattern`.
- `foldTNorm_eq_one_iff`, `discreteRel`, `discreteRel_isSimilarityRel`,
  `discreteRel_isAlphabetFuzzyRel`, `termSim_eq_one_iff_etaLongBetaNorm_eq`,
  `isUnifier_one_discrete_iff`, `hopsu_crisp_iff`: crisp $\mu = 1$ specialization.
- `Sec4CrispConst`, `Sec4CrispBaseVar`, `Sec4CrispVar`, `sec4CrispSig`, `sec4CrispRel`,
  `sec4CrispEq1`, `sec4CrispEq2`, `sec4_crisp_occurs_check_fail`: Section 4 crisp occurs-check
  example.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 1 (`\label{sect:intro}`, line 178) & Section 2 (`\label{sect:prelim}`, lines 206–210,
  348–355): pattern bridges and crisp $\mu = 1$ equivalence.
- Section 4 (`\label{sect:discussion}`, lines 787–799): `hopsu_crisp_iff`,
  `sec4_crisp_occurs_check_fail`.

## Formalization Notes

None in this module.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

section LocalHelpers

private lemma projFlexTerm_def_ce {B : Type*} {V : Type*} (F : Type*) (xs : List ℕ)
    (τs : List (SimpleType B)) (H : V) (zs : List ℕ) :
    projFlexTerm F xs τs H zs = NipkowTerm.lams τs (.flex H (posInBoundVars xs zs)) := rfl

private lemma posInBoundVars_nil_ce (xs : List ℕ) : posInBoundVars xs [] = [] := rfl

private lemma ve1Term_def_ce {B F V : Type*} (xs : List ℕ) (τs : List (SimpleType B))
    (a : HeadAtom F V) (σs : List (SimpleType B)) (Hs : List V)
    (hHs_len : Hs.length = σs.length) :
    ve1Term xs τs a σs Hs hHs_len =
      NipkowTerm.lams τs (.rigid (a.liftInLams xs τs)
        (List.ofFn fun k : Fin σs.length ↦
          NipkowTerm.etaExpandFlex (Hs[k.1]'(by omega))
            (List.range τs.length).reverse σs[k.1])) :=
  rfl

private lemma ve1SubEqs_def_ce {B F V : Type*} {sig : Signature B F V}
    (eq : PatternUnifEq sig) (xs : List ℕ) (hxs_nodup : xs.Nodup)
    {τs : List (SimpleType B)} (hlen_xs : xs.length = τs.length)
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

private lemma ve2Subst_apply_ce {B F V : Type*} [DecidableEq V]
    (F₀ G₀ : V) (tF tG : NipkowTerm B F V) (X : V) :
    ve2Subst F₀ G₀ tF tG X = if X = F₀ then some tF else if X = G₀ then some tG else none :=
  rfl

private lemma liftInLams_const_ce {B F V : Type*} (xs : List ℕ) (τs : List (SimpleType B))
    (c : F) :
    (HeadAtom.const c : HeadAtom F V).liftInLams xs τs = .const c := rfl

private lemma headAtom_toTerm_const_ce {B F V : Type*} (c : F) :
    (HeadAtom.const (V := V) c).toTerm = (Term.const c : Term B F V) := rfl

private lemma commonBoundVars_nil_nil_ce : commonBoundVars [] [] = [] := rfl

end LocalHelpers

/-! ### Part 1: Pattern Bridges and Crisp (`μ = 1`) Equivalence -/

section CrispBridges

variable {B : Type u} {F : Type v} {V : Type w}

private lemma nipkowTerm_toTerm_size_lt_rigid_of_mem_ce {args : List (NipkowTerm B F V)}
    {a : NipkowTerm B F V} (ha : a ∈ args) :
    a.toTerm.size < 1 + (args.map (Term.size ∘ NipkowTerm.toTerm)).sum := by
  have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := Term.size ∘ NipkowTerm.toTerm) ha)
  dsimp [Function.comp] at hle
  omega

/-- Equivalence between `NipkowTerm.IsPattern` and `IsNipkowPattern`. -/
theorem nipkowTerm_isPattern_iff_isNipkowPattern :
    ∀ t : NipkowTerm B F V, t.IsPattern ↔ IsNipkowPattern t
  | .lam _ body => by
    simp only [NipkowTerm.IsPattern, isNipkowPattern_lam]
    exact nipkowTerm_isPattern_iff_isNipkowPattern body
  | .rigid _ _ => by
    simp only [NipkowTerm.IsPattern, isNipkowPattern_rigid]
    refine and_congr_right fun _ ↦ ⟨fun h' u hu ↦ ?_, fun h' u hu ↦ ?_⟩
    · exact (nipkowTerm_isPattern_iff_isNipkowPattern u).mp (h' u hu)
    · exact (nipkowTerm_isPattern_iff_isNipkowPattern u).mpr (h' u hu)
  | .flex _ _ => by simp only [NipkowTerm.IsPattern, isNipkowPattern_flex]
termination_by t => t.toTerm.size
decreasing_by
  · simp only [nipkowTerm_toTerm_size_lam]; omega
  · rw [nipkowTerm_toTerm_size_rigid]; exact nipkowTerm_toTerm_size_lt_rigid_of_mem_ce hu
  · rw [nipkowTerm_toTerm_size_rigid]; exact nipkowTerm_toTerm_size_lt_rigid_of_mem_ce hu

/-- Every well-typed `NipkowTerm` satisfying `IsNipkowPattern` embeds to a `Term` satisfying
`IsHigherOrderPattern`. -/
theorem isHigherOrderPattern_of_isNipkowPattern {sig : Signature B F V}
    {Γ : List (SimpleType B)} {t : NipkowTerm B F V} {τ : SimpleType B}
    (ht : NipkowTerm.WellTyped sig Γ t τ) (hpat : IsNipkowPattern t) :
    IsHigherOrderPattern ht.toTerm_hasType := by
  induction ht with
  | @lam Γ τ₁ τ₂ body hbody ih =>
    rw [isNipkowPattern_lam] at hpat
    have hlam :
        etaLongBetaNorm (NipkowTerm.WellTyped.lam hbody).toTerm_hasType =
        .lam τ₁ (etaLongBetaNorm hbody.toTerm_hasType) :=
      (etaLongBetaNorm_congr_term (NipkowTerm.toTerm_lam _ _) _
        (HasType.lam hbody.toTerm_hasType)).trans (etaLongBetaNorm_lam hbody.toTerm_hasType)
    change IsPatternNormal
      (etaLongBetaNorm (NipkowTerm.WellTyped.lam hbody).toTerm_hasType)
    rw [hlam, isPatternNormal_lam]
    exact ih hpat
  | @rigid Γ ha τs δ args hr hh hlen hargs ih =>
    rw [isNipkowPattern_rigid] at hpat
    have hfa : List.Forall₂ (HasType sig Γ) (args.map NipkowTerm.toTerm) τs := by
      rw [List.forall₂_iff_get]
      refine ⟨by simp [hlen], fun k hk _ ↦ ?_⟩
      simp only [List.get_eq_getElem, List.getElem_map]
      exact (hargs k (by simpa using hk)).toTerm_hasType
    cases ha with
    | fvar _ => exact False.elim hr
    | const c =>
      have hc : sig.constType c = mkArrow τs (.base δ) := hh
      obtain ⟨args', heq, hrel⟩ :=
        etaLongBetaNorm_subst_const_apps (isWellTypedSubst_id sig) hc hfa
      have heq' :
          etaLongBetaNorm (NipkowTerm.WellTyped.rigid hr hh hlen hargs).toTerm_hasType =
          .neutral (.const c) args' :=
        (etaLongBetaNorm_congr_term
          (by simp only [NipkowTerm.toTerm_rigid, headAtom_toTerm_const_ce, subst_id])
          _ (hasType_subst (isWellTypedSubst_id sig)
            (HasType.apps (hc ▸ HasType.const) hfa))).trans heq
      change IsPatternNormal
        (etaLongBetaNorm (NipkowTerm.WellTyped.rigid hr hh hlen hargs).toTerm_hasType)
      rw [heq', isPatternNormal_neutral_const]
      intro u hu
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
      have hk_map : k < (args.map NipkowTerm.toTerm).length := hrel.length_eq.symm ▸ hk
      have hk_args : k < args.length := by simpa using hk_map
      obtain ⟨τk, htk, hkeq⟩ := (List.forall₂_iff_get.mp hrel).2 k hk_map hk
      simp only [List.get_eq_getElem, List.getElem_map] at htk hkeq
      have hτk : τk = τs[k]'(hlen ▸ hk_args) :=
        htk.unique (hargs k hk_args).toTerm_hasType
      subst hτk
      have hnorm : args'[k] = etaLongBetaNorm (hargs k hk_args).toTerm_hasType :=
        hkeq.trans (etaLongBetaNorm_congr_term (subst_id _) _ _)
      rw [hnorm]
      exact ih k hk_args (hpat.2 args[k] (List.getElem_mem hk_args))
    | bvar i =>
      have hi : Γ[i]? = some (mkArrow τs (.base δ)) := hh
      obtain ⟨args', heq, hrel⟩ :=
        etaLongBetaNorm_subst_bvar_apps (isWellTypedSubst_id sig) hi hfa
      have heq' :
          etaLongBetaNorm (NipkowTerm.WellTyped.rigid hr hh hlen hargs).toTerm_hasType =
          .neutral (.bvar i) args' :=
        (etaLongBetaNorm_congr_term
          (by simp only [NipkowTerm.toTerm_rigid, HeadAtom.toTerm_bvar, subst_id])
          _ (hasType_subst (isWellTypedSubst_id sig)
            (HasType.apps (HasType.bvar hi) hfa))).trans heq
      change IsPatternNormal
        (etaLongBetaNorm (NipkowTerm.WellTyped.rigid hr hh hlen hargs).toTerm_hasType)
      rw [heq', isPatternNormal_neutral_bvar]
      intro u hu
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
      have hk_map : k < (args.map NipkowTerm.toTerm).length := hrel.length_eq.symm ▸ hk
      have hk_args : k < args.length := by simpa using hk_map
      obtain ⟨τk, htk, hkeq⟩ := (List.forall₂_iff_get.mp hrel).2 k hk_map hk
      simp only [List.get_eq_getElem, List.getElem_map] at htk hkeq
      have hτk : τk = τs[k]'(hlen ▸ hk_args) :=
        htk.unique (hargs k hk_args).toTerm_hasType
      subst hτk
      have hnorm : args'[k] = etaLongBetaNorm (hargs k hk_args).toTerm_hasType :=
        hkeq.trans (etaLongBetaNorm_congr_term (subst_id _) _ _)
      rw [hnorm]
      exact ih k hk_args (hpat.2 args[k] (List.getElem_mem hk_args))
  | @flex Γ F₀ τs δ xs hF hlen hxs =>
    rw [isNipkowPattern_flex] at hpat
    have hfa := bvar_forall₂_of_lookup (sig := sig) hlen hxs
    obtain ⟨args', hev, hrel⟩ := eval_apps_reflect
      (.fvar F₀) (HeadAtom.neutralFamily Γ (.fvar F₀))
      (fun τs' hh' ↦ by
        obtain ⟨hτs, _⟩ := mkArrow_base_inj (HasType.unique (hF ▸ HasType.fvar) hh')
        subst hτs
        exact eval_headAtom (.fvar F₀) hF hh')
      τs (xs.map Term.bvar) (hF ▸ HasType.fvar) hfa
    have hnorm :
        etaLongBetaNorm (NipkowTerm.WellTyped.flex hF hlen hxs).toTerm_hasType =
        .neutral (.fvar F₀) args' := by
      have hcongr := etaLongBetaNorm_congr_term (NipkowTerm.toTerm_flex F₀ xs)
        (NipkowTerm.WellTyped.flex hF hlen hxs).toTerm_hasType
        (HasType.apps (hF ▸ HasType.fvar) hfa)
      refine hcongr.trans ?_
      change reify B F V (.base δ)
          (eval (HasType.apps (hF ▸ HasType.fvar) hfa) (idSemEnv B F V Γ)) Γ.length =
        .neutral (.fvar F₀) args'
      rw [reify_base, hev]
      change args'.foldl NormalTerm.appendArg (.neutral (.fvar F₀) []) = .neutral (.fvar F₀) args'
      rw [NormalTerm.foldl_appendArg_neutral, List.nil_append]
    change IsPatternNormal
      (etaLongBetaNorm (NipkowTerm.WellTyped.flex hF hlen hxs).toTerm_hasType)
    rw [hnorm, isPatternNormal_neutral_fvar]
    refine ⟨Γ.length, xs, hpat, fun i hi ↦ ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
      exact (List.getElem?_eq_some_iff.mp (hxs k hk)).1
    · rw [List.forall₂_iff_get]
      refine ⟨hrel.length_eq.symm.trans (by simp), fun k hk₁ hk₂ ↦ ?_⟩
      have hk_map : k < (xs.map (Term.bvar (B := B) (F := F) (V := V))).length := by
        simpa using hk₂
      obtain ⟨σ, ht', ha_eq⟩ := (List.forall₂_iff_get.mp hrel).2 k hk_map hk₁
      simp only [List.get_eq_getElem, List.getElem_map] at ht' ha_eq
      have hbv_eval : ∀ (i : ℕ) (ht_bv : HasType sig Γ (.bvar i) σ),
          reify B F V σ (eval ht_bv (idSemEnv B F V Γ)) Γ.length =
            boundVarNormal B F V σ i Γ.length := by
        intro i ht_bv
        cases ht_bv with
        | bvar hi =>
          rw [eval_bvar hi (idSemEnv B F V Γ)]
          rfl
      exact ⟨σ, ha_eq.trans (hbv_eval xs[k] ht')⟩

/-- `foldTNorm T xs = 1` if and only if every element of `xs` equals `1`. -/
theorem foldTNorm_eq_one_iff (T : TNorm) :
    ∀ xs : List unitInterval, foldTNorm T xs = 1 ↔ ∀ x ∈ xs, x = 1
  | [] => by simp
  | x :: xs => by
    simp only [foldTNorm_cons, T.eq_one_iff, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ ↦ foldTNorm_eq_one_iff T xs

/-- The discrete (crisp) fuzzy relation on head atoms: `1` on the diagonal and `0` elsewhere. -/
def discreteRel (F : Type v) (V : Type w) [DecidableEq F] [DecidableEq V] :
    FuzzyRel (HeadAtom F V) :=
  fun h₁ h₂ ↦ if h₁ = h₂ then 1 else 0

@[simp]
lemma discreteRel_apply (F : Type v) (V : Type w) [DecidableEq F] [DecidableEq V]
    (h₁ h₂ : HeadAtom F V) :
    discreteRel F V h₁ h₂ = if h₁ = h₂ then 1 else 0 := by
  rw [discreteRel]

/-- `discreteRel F V` is a `T`-similarity relation for every T-norm `T`. -/
theorem discreteRel_isSimilarityRel [DecidableEq F] [DecidableEq V] (T : TNorm) :
    IsSimilarityRel T (discreteRel F V) := by
  refine ⟨⟨fun h ↦ by simp, fun h₁ h₂ ↦ by simp [eq_comm]⟩, fun h₁ h₂ h₃ ↦ ?_⟩
  simp only [discreteRel_apply]
  by_cases h12 : h₁ = h₂
  · subst h12; by_cases h13 : h₁ = h₃ <;> simp [h13, T.one_left]
  · simp [h12, T.zero_left]

/-- `discreteRel F V` satisfies all alphabet fuzzy relation conditions for any signature `sig`. -/
theorem discreteRel_isAlphabetFuzzyRel [DecidableEq F] [DecidableEq V]
    (sig : Signature B F V) : IsAlphabetFuzzyRel sig (discreteRel F V) where
  bvar_ne i j hij := by simp [hij]
  fvar_ne X Y hXY := by simp [hXY]
  const_type f g hty := by
    simp only [discreteRel_apply, HeadAtom.const.injEq]
    rw [ite_eq_right_iff]
    intro hfg; subst hfg; exact absurd rfl hty
  bvar_fvar _ _ := by simp
  fvar_bvar _ _ := by simp
  bvar_const _ _ := by simp
  const_bvar _ _ := by simp
  fvar_const _ _ := by simp
  const_fvar _ _ := by simp

private theorem normalTermSim_discrete_eq_one_iff [DecidableEq B] [DecidableEq F] [DecidableEq V]
    (T : TNorm) :
    ∀ nt₁ nt₂ : NormalTerm B F V,
      normalTermSim T (discreteRel F V) nt₁ nt₂ = 1 ↔ nt₁ = nt₂
  | .lam τ₁ body₁, .lam τ₂ body₂ => by
    have _hlt : body₁.size < (NormalTerm.lam τ₁ body₁).size := by
      rw [NormalTerm.size_lam]; omega
    rw [normalTermSim_lam_lam]
    by_cases hτ : τ₁ = τ₂
    · subst hτ
      simp only [↓reduceIte, NormalTerm.lam.injEq, true_and]
      exact normalTermSim_discrete_eq_one_iff T body₁ body₂
    · simp [hτ]
  | .lam _ _, .neutral _ _ => by simp
  | .neutral _ _, .lam _ _ => by simp
  | .neutral h₁ args₁, .neutral h₂ args₂ => by
    rw [normalTermSim_neutral_neutral]
    by_cases hlen : args₁.length = args₂.length
    · simp only [hlen, ↓reduceIte, T.eq_one_iff, foldTNorm_eq_one_iff, discreteRel_apply]
      constructor
      · rintro ⟨hh, hargs⟩
        have hh_eq : h₁ = h₂ := by
          by_contra hne
          simp [hne] at hh
        subst hh_eq
        congr 1
        refine List.ext_getElem hlen fun k hk₁ hk₂ ↦ ?_
        have hmem : normalTermSim T (discreteRel F V) args₁[k] args₂[k] ∈
            List.zipWith (normalTermSim T (discreteRel F V)) args₁ args₂ := by
          rw [List.mem_iff_getElem]
          exact ⟨k, by simp [hlen, hk₂], by simp⟩
        have _hlt : args₁[k].size < 1 + (args₁.map NormalTerm.size).sum := by
          have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := NormalTerm.size)
            (List.getElem_mem hk₁))
          omega
        exact (normalTermSim_discrete_eq_one_iff T args₁[k] args₂[k]).mp (hargs _ hmem)
      · rintro h
        cases h
        refine ⟨by simp, fun x hx ↦ ?_⟩
        obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
        simp only [List.length_zipWith, min_self] at hk
        simp only [List.getElem_zipWith] at hkx
        rw [← hkx]
        have _hlt : args₁[k].size < 1 + (args₁.map NormalTerm.size).sum := by
          have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := NormalTerm.size)
            (List.getElem_mem hk))
          omega
        exact (normalTermSim_discrete_eq_one_iff T args₁[k] args₁[k]).mpr rfl
    · simp only [hlen, ↓reduceIte, zero_ne_one, NormalTerm.neutral.injEq, false_iff, not_and]
      intro _ heq
      exact hlen (congrArg List.length heq)
termination_by nt₁ => nt₁.size

/-- For the discrete fuzzy relation and any T-norm `T`, `termSim = 1` characterizes crisp
$\alpha\beta\eta$-equivalence `etaLongBetaNorm ht₁ = etaLongBetaNorm ht₂`. -/
theorem termSim_eq_one_iff_etaLongBetaNorm_eq [DecidableEq B] [DecidableEq F] [DecidableEq V]
    (T : TNorm) {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t₁ t₂ : Term B F V} {τ₁ τ₂ : SimpleType B}
    (ht₁ : HasType sig Γ t₁ τ₁) (ht₂ : HasType sig Γ t₂ τ₂) :
    termSim T (discreteRel F V) ht₁ ht₂ = 1 ↔ etaLongBetaNorm ht₁ = etaLongBetaNorm ht₂ :=
  normalTermSim_discrete_eq_one_iff T (etaLongBetaNorm ht₁) (etaLongBetaNorm ht₂)

/-- At cut `μ = 1` with `discreteRel`, `(discreteRel, 1)`-unifiers of `P` coincide with crisp
$\alpha\beta\eta$-unifiers of `P`. -/
theorem isUnifier_one_discrete_iff [DecidableEq B] [DecidableEq F] [DecidableEq V] (T : TNorm)
    {sig : Signature B F V} (P : UnifProb sig) (σ : Subst B F V) (deg : unitInterval) :
    IsUnifier T (discreteRel F V) 1 P σ deg ↔
      deg = 1 ∧ ∃ hσ : IsWellTypedSubst sig σ,
        ∀ eq ∈ P, etaLongBetaNorm (hasType_subst hσ eq.lhs_wt) =
          etaLongBetaNorm (hasType_subst hσ eq.rhs_wt) := by
  constructor
  · rintro ⟨hσ, hdeg, hμ⟩
    have hdeg1 : deg = 1 := le_antisymm le_top hμ
    refine ⟨hdeg1, hσ, fun eq heq ↦ ?_⟩
    rw [hdeg1] at hdeg
    change foldTNorm T (P.map fun eq ↦ termSim T (discreteRel F V)
      (hasType_subst hσ eq.lhs_wt) (hasType_subst hσ eq.rhs_wt)) = 1 at hdeg
    rw [foldTNorm_eq_one_iff] at hdeg
    rw [← termSim_eq_one_iff_etaLongBetaNorm_eq T]
    exact hdeg _ (List.mem_map.mpr ⟨eq, heq, rfl⟩)
  · rintro ⟨rfl, hσ, hall⟩
    refine ⟨hσ, ?_, le_rfl⟩
    change foldTNorm T (P.map fun eq ↦ termSim T (discreteRel F V)
      (hasType_subst hσ eq.lhs_wt) (hasType_subst hσ eq.rhs_wt)) = 1
    rw [foldTNorm_eq_one_iff]
    intro x hx
    obtain ⟨eq, heq, rfl⟩ := List.mem_map.mp hx
    exact (termSim_eq_one_iff_etaLongBetaNorm_eq T _ _).mpr (hall eq heq)

/-- At crisp cut `μ = 1` with `discreteRel`, `hopsu` succeeds on `eq` if and only if `eq` is
crisp $\alpha\beta\eta$-unifiable, and every computed answer is a crisp mgu with degree `1`. -/
theorem hopsu_crisp_iff [DecidableEq B] [DecidableEq F] [DecidableEq V]
    {sig : Signature B F V} (hfresh : HasFreshVars sig) (eq : PatternUnifEq sig) :
    (∃ (σ : Subst B F V) (used : Finset V),
        hopsu sig TNorm.godel (discreteRel F V) 1 hfresh (UnifConfig.init eq) =
          .running [] σ 1 used ∧
        IsMGU TNorm.godel (discreteRel F V) 1 (PatternUnifProb.toUnifProb [eq]) σ) ↔
      ∃ (τ : Subst B F V) (hτ : IsWellTypedSubst sig τ),
        etaLongBetaNorm (hasType_subst hτ eq.lhs_wt.toTerm_hasType) =
          etaLongBetaNorm (hasType_subst hτ eq.rhs_wt.toTerm_hasType) := by
  have hA := discreteRel_isAlphabetFuzzyRel (B := B) (F := F) (V := V) sig
  have hR := discreteRel_isSimilarityRel (F := F) (V := V) TNorm.godel
  constructor
  · rintro ⟨σ, used, hres, _⟩
    have ⟨_, _, hσ, heq1⟩ := hopsu_sound hR.isProximityRel hres
    exact ⟨σ, hσ, (termSim_eq_one_iff_etaLongBetaNorm_eq TNorm.godel _ _).mp heq1⟩
  · rintro ⟨τ, hτ, heta⟩
    have huni : IsUnifier TNorm.godel (discreteRel F V) 1
        (PatternUnifProb.toUnifProb [eq]) τ 1 := by
      refine (isUnifier_one_discrete_iff TNorm.godel _ τ 1).mpr ⟨rfl, hτ, fun eq' heq' ↦ ?_⟩
      simp only [PatternUnifProb.toUnifProb_cons, PatternUnifProb.toUnifProb_nil,
        List.mem_singleton] at heq'
      subst heq'
      exact heta
    obtain ⟨σ, deg, used, hres, hmgu, _⟩ :=
      hopsu_isMGU hA hR zero_lt_one hfresh eq huni
    have ⟨h1_le, _, _⟩ := hopsu_sound hR.isProximityRel hres
    have hdeg1 : deg = 1 := le_antisymm le_top h1_le
    subst hdeg1
    exact ⟨σ, used, hres, hmgu⟩

end CrispBridges

/-! ### Part 2: Section 4 Crisp Occurs-Check Example (`TR-DK-Fuzzy-hopu.tex`, Lines 789–799) -/

section Sec4CrispExample

/-- Constant symbol `c : δ ⟹ δ` for the Section 4 crisp occurs-check example. -/
inductive Sec4CrispConst
  | c
  deriving DecidableEq, Repr

/-- Named base variables `F` and `G` for the Section 4 crisp occurs-check example. -/
inductive Sec4CrispBaseVar
  | F | G
  deriving DecidableEq, Repr

/-- Free variable alphabet with `F, G` and a fresh-variable pool. -/
abbrev Sec4CrispVar := Sec4CrispBaseVar ⊕ (SimpleType Unit × ℕ)

/-- Typed signature for the Section 4 crisp occurs-check example. -/
def sec4CrispSig : Signature Unit Sec4CrispConst Sec4CrispVar where
  constType | .c => .base () ⟹ .base ()
  varType
    | .inl _ => .base ()
    | .inr p => p.1

/-- `sec4CrispSig` satisfies `HasFreshVars`. -/
theorem sec4CrispSig_hasFreshVars : HasFreshVars sec4CrispSig := fun τ ↦
  Infinite.of_injective
    (fun n : ℕ ↦ (⟨.inr (τ, n), rfl⟩ : { X : Sec4CrispVar // sec4CrispSig.varType X = τ }))
    fun _ _ h ↦ by cases h; rfl

/-- Crisp (discrete) similarity relation on `HeadAtom Sec4CrispConst Sec4CrispVar`. -/
def sec4CrispRel : FuzzyRel (HeadAtom Sec4CrispConst Sec4CrispVar) :=
  discreteRel Sec4CrispConst Sec4CrispVar

/-- `sec4CrispRel` is a Gödel similarity relation. -/
theorem sec4CrispRel_isSimilarityRel : IsSimilarityRel TNorm.godel sec4CrispRel :=
  discreteRel_isSimilarityRel TNorm.godel

/-- `sec4CrispRel` satisfies `IsAlphabetFuzzyRel sec4CrispSig`. -/
theorem sec4CrispRel_isAlphabetFuzzyRel : IsAlphabetFuzzyRel sec4CrispSig sec4CrispRel :=
  discreteRel_isAlphabetFuzzyRel sec4CrispSig

private lemma sec4CrispSig_constType_c :
    sec4CrispSig.constType .c = (.base () ⟹ .base ()) := by
  unfold sec4CrispSig; rfl

private lemma sec4CrispSig_varType_inlF :
    sec4CrispSig.varType (.inl .F) = .base () := by
  unfold sec4CrispSig; rfl

private lemma sec4CrispSig_varType_inlG :
    sec4CrispSig.varType (.inl .G) = .base () := by
  unfold sec4CrispSig; rfl

private lemma sec4Crisp_F_wt :
    NipkowTerm.WellTyped sec4CrispSig []
      (.flex (B := Unit) (F := Sec4CrispConst) (.inl .F) []) (.base ()) :=
  .flex (τs := []) sec4CrispSig_varType_inlF rfl fun _ hk ↦ by simp at hk

private lemma sec4Crisp_G_wt :
    NipkowTerm.WellTyped sec4CrispSig []
      (.flex (B := Unit) (F := Sec4CrispConst) (.inl .G) []) (.base ()) :=
  .flex (τs := []) sec4CrispSig_varType_inlG rfl fun _ hk ↦ by simp at hk

private lemma sec4Crisp_cG_wt :
    NipkowTerm.WellTyped sec4CrispSig []
      (.rigid (.const Sec4CrispConst.c) [.flex (.inl .G) []]) (.base ()) :=
  .rigid (τs := [.base ()]) (isRigid_const Sec4CrispConst.c) sec4CrispSig_constType_c rfl
    fun k hk ↦ by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; exact sec4Crisp_G_wt

private lemma sec4Crisp_cF_wt :
    NipkowTerm.WellTyped sec4CrispSig []
      (.rigid (.const Sec4CrispConst.c) [.flex (.inl .F) []]) (.base ()) :=
  .rigid (τs := [.base ()]) (isRigid_const Sec4CrispConst.c) sec4CrispSig_constType_c rfl
    fun k hk ↦ by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; exact sec4Crisp_F_wt

private lemma sec4Crisp_cG_pat :
    IsNipkowPattern (.rigid (B := Unit) (F := Sec4CrispConst) (V := Sec4CrispVar)
      (.const Sec4CrispConst.c) [.flex (.inl .G) []]) := by
  simp only [isNipkowPattern_rigid, isRigid_const, List.mem_singleton, true_and]
  intro u hu; subst hu; rw [isNipkowPattern_flex]; exact List.nodup_nil

private lemma sec4Crisp_cF_pat :
    IsNipkowPattern (.rigid (B := Unit) (F := Sec4CrispConst) (V := Sec4CrispVar)
      (.const Sec4CrispConst.c) [.flex (.inl .F) []]) := by
  simp only [isNipkowPattern_rigid, isRigid_const, List.mem_singleton, true_and]
  intro u hu; subst hu; rw [isNipkowPattern_flex]; exact List.nodup_nil

/-- First equation `F ≃^? c(G)` of the Section 4 crisp occurs-check example. -/
def sec4CrispEq1 : PatternUnifEq sec4CrispSig where
  ctx := []
  lhs := .flex (.inl .F) []
  rhs := .rigid (.const Sec4CrispConst.c) [.flex (.inl .G) []]
  ty := .base ()
  lhs_wt := sec4Crisp_F_wt
  rhs_wt := sec4Crisp_cG_wt
  lhs_pat := by rw [isNipkowPattern_flex]; exact List.nodup_nil
  rhs_pat := sec4Crisp_cG_pat

/-- Second equation `G ≃^? c(F)` of the Section 4 crisp occurs-check example. -/
def sec4CrispEq2 : PatternUnifEq sec4CrispSig where
  ctx := []
  lhs := .flex (.inl .G) []
  rhs := .rigid (.const Sec4CrispConst.c) [.flex (.inl .F) []]
  ty := .base ()
  lhs_wt := sec4Crisp_G_wt
  rhs_wt := sec4Crisp_cF_wt
  lhs_pat := by rw [isNipkowPattern_flex]; exact List.nodup_nil
  rhs_pat := sec4Crisp_cF_pat

private lemma sec4CrispEq1_lhs :
    sec4CrispEq1.lhs = .flex (.inl .F) [] := by unfold sec4CrispEq1; rfl

private lemma sec4CrispEq1_rhs :
    sec4CrispEq1.rhs = .rigid (.const Sec4CrispConst.c) [.flex (.inl .G) []] := by
  unfold sec4CrispEq1; rfl

private lemma sec4CrispEq1_ctx : sec4CrispEq1.ctx = [] := by unfold sec4CrispEq1; rfl

private lemma sec4CrispEq1_ty : sec4CrispEq1.ty = .base () := by unfold sec4CrispEq1; rfl

private lemma sec4CrispEq2_lhs :
    sec4CrispEq2.lhs = .flex (.inl .G) [] := by unfold sec4CrispEq2; rfl

private lemma sec4CrispEq2_rhs :
    sec4CrispEq2.rhs = .rigid (.const Sec4CrispConst.c) [.flex (.inl .F) []] := by
  unfold sec4CrispEq2; rfl

private lemma sec4Crisp_fv_prob :
    PatternUnifProb.fv [sec4CrispEq1, sec4CrispEq2] = {.inl .F, .inl .G} := by
  simp only [PatternUnifProb.fv_cons, PatternUnifProb.fv_nil, PatternUnifEq.fv_apply,
    sec4CrispEq1_lhs, sec4CrispEq1_rhs, sec4CrispEq2_lhs, sec4CrispEq2_rhs,
    nipkowTerm_toTerm_fv_flex, nipkowTerm_toTerm_fv_rigid, headAtom_fv_const,
    List.foldr_cons, List.foldr_nil, Finset.empty_union, Finset.union_empty]
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma sec4Crisp_varelimsu_eval (avoid₀ : Finset Sec4CrispVar)
    (hG_av : .inl .G ∈ avoid₀) :
    ∃ (H₁ H₂ : Sec4CrispVar),
      H₁ ∉ avoid₀ ∧ H₂ ∉ insert H₁ avoid₀ ∧
      sec4CrispSig.varType H₁ = .base () ∧
      sec4CrispSig.varType H₂ = .base () ∧
      (varelimsu sec4CrispSig [sec4CrispEq1] idPatternSubst avoid₀).1 = [] ∧
      (restrictPatternSubst (insert (.inl .F) sec4CrispEq1.rhs.toTerm.fv)
        (varelimsu sec4CrispSig [sec4CrispEq1] idPatternSubst avoid₀).2.1) (.inl .F) =
          some (.rigid (.const Sec4CrispConst.c) [.flex H₂ []]) ∧
      (restrictPatternSubst (insert (.inl .F) sec4CrispEq1.rhs.toTerm.fv)
        (varelimsu sec4CrispSig [sec4CrispEq1] idPatternSubst avoid₀).2.1) (.inl .G) =
          some (.flex H₂ []) := by
  have hex_ve1 : ∃ s', VarElimStep sec4CrispSig ([sec4CrispEq1], idPatternSubst, avoid₀) s' := by
    let p₁ := sec4CrispSig_hasFreshVars.freshVar (.base ())
      (avoid₀ ∪ PatternUnifProb.fv [sec4CrispEq1])
    have hG_wt' : ([NipkowTerm.flex (B := Unit) (F := Sec4CrispConst) (.inl .G) []][0]'(by
        simp)).WellTyped sec4CrispSig sec4CrispEq1.ctx
          (([SimpleType.base ()] : List (SimpleType Unit))[0]'(by simp)) := by
      rw [sec4CrispEq1_ctx]; exact sec4Crisp_G_wt
    refine ⟨_, VarElimStep.ve1 (τs := []) (σs := [.base ()]) (Hs := [p₁.1])
      sec4CrispEq1_lhs sec4CrispEq1_rhs sec4CrispEq1_ty
      sec4CrispSig_varType_inlF rfl (fun _ hk ↦ by simp at hk) (isRigid_const Sec4CrispConst.c)
      (by simp [HeadAtom.hasType_const, sec4CrispSig_constType_c]) trivial rfl
      (fun k hk ↦ by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; exact hG_wt')
      rfl (List.nodup_singleton _)
      (fun H hH ↦ by simp only [List.mem_singleton] at hH; subst hH; exact p₁.2.1)
      (fun k hk ↦ by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; simpa using p₁.2.2)
      List.nodup_nil
      (fun u hu ↦ by
        simp only [List.mem_singleton] at hu; subst hu
        rw [isNipkowPattern_flex]; exact List.nodup_nil)⟩
  have hstep1_eq := varelimsu_eq sec4CrispSig [sec4CrispEq1] idPatternSubst avoid₀
  cases hdet1 : varelimStepDet sec4CrispSig ([sec4CrispEq1], idPatternSubst, avoid₀) with
  | none => exfalso; exact (varelimStepDet_eq_none_iff _ _).mp hdet1 hex_ve1
  | some p1 =>
    rcases p1 with ⟨⟨Q₁, φ₁, av₁⟩, hstep1⟩
    rw [hdet1] at hstep1_eq; dsimp only at hstep1_eq
    cases hstep1 with
    | abs hl _ _ _ _ _ _ => rw [sec4CrispEq1_lhs] at hl; cases hl
    | ve2 _ hr _ _ _ _ _ _ _ _ _ => rw [sec4CrispEq1_rhs] at hr; cases hr
    | @ve1 _ _ _ _ F₁ xs₁ τs₁ δ₁ a₁ ss₁ σs₁ Hs hl₁ hr₁ hty₁ hF₁ hlen_xs₁ hxs₁ _ ha₁ _
        hlen_ss₁ hss₁ hHs_len₁ hHs_nodup₁ hHs_fresh₁ hHs_ty₁ hxs_nodup₁ hss_pat₁ =>
      have hF₁_eq : F₁ = .inl .F := by rw [sec4CrispEq1_lhs] at hl₁; cases hl₁; rfl
      have hxs₁_eq : xs₁ = [] := by rw [sec4CrispEq1_lhs] at hl₁; cases hl₁; rfl
      subst hF₁_eq; subst hxs₁_eq
      have ha₁_eq : a₁ = .const Sec4CrispConst.c := by rw [sec4CrispEq1_rhs] at hr₁; cases hr₁; rfl
      have hss₁_eq : ss₁ = [.flex (.inl .G) []] := by
        rw [sec4CrispEq1_rhs] at hr₁; cases hr₁; rfl
      subst ha₁_eq; cases δ₁
      have hτs₁ : τs₁ = [] := by cases τs₁ <;> simp at hlen_xs₁ ⊢
      subst hτs₁
      have hσs₁ : σs₁ = [.base ()] := by
        have ha1' : sec4CrispSig.constType .c = mkArrow σs₁ (.base ()) := ha₁
        rw [sec4CrispSig_constType_c] at ha1'
        cases σs₁ with
        | nil => cases ha1'
        | cons s₀ σs' =>
          simp only [mkArrow_cons, SimpleType.arrow.injEq] at ha1'
          rcases ha1' with ⟨rfl, ha1''⟩
          cases σs' with
          | nil => rfl
          | cons _ _ => cases ha1''
      subst hσs₁
      rcases Hs with _ | ⟨H₁, _ | _⟩
      · simp at hHs_len₁
      · have hH₁_fresh : H₁ ∉ avoid₀ ∪ PatternUnifProb.fv [sec4CrispEq1] :=
          hHs_fresh₁ H₁ List.mem_cons_self
        have hH₁_av : H₁ ∉ avoid₀ := fun h ↦ hH₁_fresh (Finset.mem_union_left _ h)
        have hH₁_ne_G : H₁ ≠ .inl .G := fun h ↦ hH₁_av (h ▸ hG_av)
        have hH₁_ty : sec4CrispSig.varType H₁ = .base () := by
          simpa using hHs_ty₁ 0 (by simp)
        let Q₁_list :=
          ve1SubEqs sec4CrispEq1 [] hxs_nodup₁ hlen_xs₁ hxs₁ ss₁ [.base ()]
            hlen_ss₁ hss₁ hss_pat₁ [H₁] hHs_len₁ hHs_ty₁ ++ []
        have hQ₁_len : Q₁_list.length = 1 := by simp [Q₁_list, ve1SubEqs_def_ce, hlen_ss₁]
        obtain ⟨eq₂, hQ₁_eq⟩ := List.length_eq_one_iff.mp hQ₁_len
        have heq₂_lhs : eq₂.lhs = .flex H₁ [] := by
          have h0 : Q₁_list[0]'(by rw [hQ₁_eq]; simp) = eq₂ := by simp [hQ₁_eq]
          rw [← h0]; dsimp [Q₁_list]
          simp [ve1SubEqs_def_ce, NipkowTerm.etaExpandFlex_def]
        have heq₂_rhs : eq₂.rhs = .flex (.inl .G) [] := by
          have h0 : Q₁_list[0]'(by rw [hQ₁_eq]; simp) = eq₂ := by simp [hQ₁_eq]
          rw [← h0]; dsimp [Q₁_list]; simp [ve1SubEqs_def_ce, hss₁_eq]
        have heq₂_ctx : eq₂.ctx = [] := by
          have h0 : Q₁_list[0]'(by rw [hQ₁_eq]; simp) = eq₂ := by simp [hQ₁_eq]
          rw [← h0]; dsimp [Q₁_list]; simp [ve1SubEqs_def_ce, sec4CrispEq1_ctx]
        have heq₂_ty : eq₂.ty = .base () := by
          have h0 : Q₁_list[0]'(by rw [hQ₁_eq]; simp) = eq₂ := by simp [hQ₁_eq]
          rw [← h0]; dsimp [Q₁_list]; simp [ve1SubEqs_def_ce]
        let av_mid := avoid₀ ∪ PatternUnifProb.fv [sec4CrispEq1] ∪ [H₁].toFinset
        let φ_mid := compPatternSubst idPatternSubst
          (singlePatternSubst (.inl .F)
            (ve1Term [] [] (.const Sec4CrispConst.c) [.base ()] [H₁] hHs_len₁))
        have hex_ve2 : ∃ s', VarElimStep sec4CrispSig (Q₁_list, φ_mid, av_mid) s' := by
          rw [hQ₁_eq]
          let av₂ := av_mid ∪ PatternUnifProb.fv [eq₂]
          let p₂ := sec4CrispSig_hasFreshVars.freshVar (.base ()) av₂
          let t := projFlexTerm (B := Unit) Sec4CrispConst [] [] p₂.1 []
          let ϑ₂ := ve2Subst H₁ (.inl .G) t t
          have hwt₂ : IsWellTypedPatternSubst sec4CrispSig ϑ₂ := by
            intro X u hu
            dsimp only [ϑ₂] at hu
            rw [ve2Subst_apply_ce] at hu
            split_ifs at hu with hX₁ hX₂
            · subst hX₁; injection hu with hu; subst hu; rw [hH₁_ty]
              exact .flex (τs := []) p₂.2.2 rfl fun _ hk ↦ by
                rw [posInBoundVars_nil_ce] at hk; simp at hk
            · subst hX₂; injection hu with hu; subst hu; rw [sec4CrispSig_varType_inlG]
              exact .flex (τs := []) p₂.2.2 rfl fun _ hk ↦ by
                rw [posInBoundVars_nil_ce] at hk; simp at hk
          have hpat₂ : IsPatternPatternSubst ϑ₂ := by
            intro X u hu
            dsimp only [ϑ₂] at hu
            rw [ve2Subst_apply_ce] at hu
            split_ifs at hu <;>
              (injection hu with hu; subst hu; simp only [t, projFlexTerm_def_ce,
                posInBoundVars_nil_ce, NipkowTerm.lams_nil, isNipkowPattern_flex];
               exact List.nodup_nil)
          refine ⟨_, VarElimStep.ve2 (Q := []) (τs := []) (σs := [])
            heq₂_lhs heq₂_rhs heq₂_ty hH₁_ne_G hH₁_ty rfl sec4CrispSig_varType_inlG rfl
            p₂.2.1 hwt₂ hpat₂⟩
        have hstep2_eq := varelimsu_eq sec4CrispSig Q₁_list φ_mid av_mid
        cases hdet2 : varelimStepDet sec4CrispSig (Q₁_list, φ_mid, av_mid) with
        | none => exfalso; exact (varelimStepDet_eq_none_iff _ _).mp hdet2 hex_ve2
        | some p2 =>
          rcases p2 with ⟨⟨Q₂, φ₂, av₂⟩, hstep2⟩
          rw [hdet2] at hstep2_eq; dsimp only at hstep2_eq; rw [hQ₁_eq] at hstep2
          cases hstep2 with
          | abs hl₂ _ _ _ _ _ _ => rw [heq₂_lhs] at hl₂; cases hl₂
          | ve1 _ hr₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [heq₂_rhs] at hr₂; cases hr₂
          | @ve2 _ _ _ _ F₂ G₂ xs₂ ys₂ τs₂ σs₂ δ₂ H₂ hl₂ hr₂ hty₂ _ hF₂ hlen_xs₂ hG₂ hlen_ys₂
              hH₂_fresh hwt₂ hpat₂ =>
            have hF₂_eq : F₂ = H₁ := by rw [heq₂_lhs] at hl₂; cases hl₂; rfl
            obtain rfl : G₂ = .inl .G := by rw [heq₂_rhs] at hr₂; cases hr₂; rfl
            obtain rfl : xs₂ = [] := by rw [heq₂_lhs] at hl₂; cases hl₂; rfl
            obtain rfl : ys₂ = [] := by rw [heq₂_rhs] at hr₂; cases hr₂; rfl
            cases δ₂
            rw [hF₂_eq] at hF₂
            have hτs₂ : τs₂ = [] := by cases τs₂ <;> simp at hlen_xs₂ ⊢
            have hσs₂ : σs₂ = [] := by cases σs₂ <;> simp at hlen_ys₂ ⊢
            subst hτs₂; subst hσs₂
            have hH₂_fresh' : H₂ ∉ insert H₁ avoid₀ := fun hmem ↦ hH₂_fresh (by
              rcases Finset.mem_insert.mp hmem with rfl | hmem
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
              · exact Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_union_left _ hmem)))
            let tH₂ := projFlexTerm (B := Unit) Sec4CrispConst [] [] H₂ (commonBoundVars [] [])
            let ϑ₂' := ve2Subst H₁ (.inl .G) tH₂ tH₂
            let av_end := insert H₂ (av_mid ∪ PatternUnifProb.fv [eq₂])
            have hstep3_eq := varelimsu_eq sec4CrispSig [] (compPatternSubst φ_mid ϑ₂') av_end
            have hdet3 : varelimStepDet sec4CrispSig ([], compPatternSubst φ_mid ϑ₂', av_end) =
                none :=
              (varelimStepDet_eq_none_iff _ _).mpr fun ⟨_, h⟩ ↦ by cases h
            rw [hdet3] at hstep3_eq; dsimp only at hstep3_eq
            rw [show PatternUnifProb.subst hwt₂ hpat₂ ([] : PatternUnifProb sec4CrispSig) = []
              from rfl] at hstep2_eq
            rw [hF₂_eq] at hstep2_eq
            have htot : varelimsu sec4CrispSig [sec4CrispEq1] idPatternSubst avoid₀ =
                ([], compPatternSubst φ_mid ϑ₂', av_end) :=
              hstep1_eq.trans (hstep2_eq.trans hstep3_eq)
            have hH₂_ty : sec4CrispSig.varType H₂ = .base () := by
              have hF₂_wt := hwt₂ F₂ tH₂ (by rw [hF₂_eq, ve2Subst_apply_ce, ite_eq_left rfl])
              rw [hF₂_eq, hH₁_ty] at hF₂_wt
              simp only [tH₂, projFlexTerm_def_ce, commonBoundVars_nil_nil_ce,
                posInBoundVars_nil_ce, NipkowTerm.lams_nil] at hF₂_wt
              cases hF₂_wt with
              | @flex _ _ ζs _ _ hH2 hlen_ζ _ =>
                have hζ0 : ζs = [] := by cases ζs <;> simp at hlen_ζ ⊢
                subst hζ0; exact hH2
            have hfv_rhs : sec4CrispEq1.rhs.toTerm.fv = {.inl .G} := by
              simp [sec4CrispEq1_rhs]
            refine ⟨H₁, H₂, hH₁_av, hH₂_fresh', hH₁_ty, hH₂_ty, ?_, ?_, ?_⟩
            · rw [htot]
            · rw [htot]
              simp only [restrictPatternSubst_apply, Finset.mem_insert, true_or, ↓reduceIte]
              dsimp only [φ_mid, ϑ₂', tH₂]
              simp [compPatternSubst_apply, idPatternSubst_apply, singlePatternSubst_apply,
                ve1Term_def_ce, liftInLams_const_ce, NipkowTerm.etaExpandFlex_def,
                ve2Subst_apply_ce, projFlexTerm_def_ce, commonBoundVars_nil_nil_ce,
                posInBoundVars_nil_ce]
            · rw [htot]
              simp only [restrictPatternSubst_apply, hfv_rhs, Finset.mem_insert,
                Finset.mem_singleton, or_true, ↓reduceIte]
              dsimp only [φ_mid, ϑ₂', tH₂]
              simp [compPatternSubst_apply, idPatternSubst_apply, singlePatternSubst_apply,
                ve2Subst_apply_ce, hH₁_ne_G.symm, projFlexTerm_def_ce,
                commonBoundVars_nil_nil_ce, posInBoundVars_nil_ce]
      · simp at hHs_len₁

/-- **Section 4 crisp occurs-check example** (`TR-DK-Fuzzy-hopu.tex`, lines 789–799):
on `{F ≃_{R,1}^? c(G), G ≃_{R,1}^? c(F)}`, `varelimsu` runs `VE1 → VE2` leaving `[]` and
binding `F ↦ c(H₂)`, `G ↦ H₂`; rule `LF` produces the cyclic equation `[H₂ ≃^? c(c(H₂))]`,
to which `Fail` applies (occurs-check), so `hopsu` terminates with `.fail`. -/
theorem sec4_crisp_occurs_check_fail :
    ∃ (H₁ H₂ : Sec4CrispVar) (eq_after : PatternUnifEq sec4CrispSig)
      (σ₁ : Subst Unit Sec4CrispConst Sec4CrispVar) (used₁ : Finset Sec4CrispVar),
      H₁ ∉ ({.inl .F, .inl .G} : Finset Sec4CrispVar) ∧
      H₂ ∉ ({.inl .F, .inl .G, H₁} : Finset Sec4CrispVar) ∧
      sec4CrispSig.varType H₁ = .base () ∧
      sec4CrispSig.varType H₂ = .base () ∧
      (varelimsu sec4CrispSig [sec4CrispEq1] idPatternSubst {.inl .F, .inl .G}).1 = [] ∧
      σ₁ (.inl .F) = .app (.const Sec4CrispConst.c) (.fvar H₂) ∧
      σ₁ (.inl .G) = .fvar H₂ ∧
      eq_after.lhs = .flex H₂ [] ∧
      eq_after.rhs =
        .rigid (.const Sec4CrispConst.c) [.rigid (.const Sec4CrispConst.c) [.flex H₂ []]] ∧
      H₂ ∈ eq_after.rhs.toTerm.fv ∧
      StepSU sec4CrispSig TNorm.godel sec4CrispRel 1 sec4CrispSig_hasFreshVars
        (.running [sec4CrispEq1, sec4CrispEq2] idSubst 1 {.inl .F, .inl .G})
        (.running [eq_after] σ₁ 1 used₁) ∧
      StepSU sec4CrispSig TNorm.godel sec4CrispRel 1 sec4CrispSig_hasFreshVars
        (.running [eq_after] σ₁ 1 used₁) .fail ∧
      hopsu sec4CrispSig TNorm.godel sec4CrispRel 1 sec4CrispSig_hasFreshVars
        (.running [sec4CrispEq1, sec4CrispEq2] idSubst 1 {.inl .F, .inl .G}) = .fail := by
  let avoid₀ : Finset Sec4CrispVar := {.inl .F, .inl .G}
  obtain ⟨H₁, H₂, hH₁_av, hH₂_av, hH₁_ty, hH₂_ty, hve_nil, hresF, hresG⟩ :=
    sec4Crisp_varelimsu_eval avoid₀ (by simp [avoid₀])
  have hav_eq : avoid₀ ∪ PatternUnifProb.fv [sec4CrispEq1, sec4CrispEq2] = avoid₀ := by
    rw [sec4Crisp_fv_prob]; simp [avoid₀]
  have hsub : insert (.inl .F) sec4CrispEq1.rhs.toTerm.fv ⊆
      avoid₀ ∪ PatternUnifProb.fv [sec4CrispEq1, sec4CrispEq2] := by
    rw [hav_eq, sec4CrispEq1_rhs]
    simp [avoid₀]
  have hspec := varelimsu_spec sec4CrispSig sec4CrispEq1 (.inl .F) [] avoid₀
    sec4CrispEq1_lhs (by simp [sec4CrispEq1_rhs]) (by rw [← hav_eq]; exact hsub)
  dsimp only at hspec
  let res := varelimsu sec4CrispSig [sec4CrispEq1] idPatternSubst avoid₀
  let ϑ : PatternSubst Unit Sec4CrispConst Sec4CrispVar :=
    restrictPatternSubst (insert (.inl .F) sec4CrispEq1.rhs.toTerm.fv) res.2.1
  have hwt : IsWellTypedPatternSubst sec4CrispSig ϑ := hspec.1
  have hpat : IsPatternPatternSubst ϑ := hspec.2.1
  have hnotmem1 : (.inl .F : Sec4CrispVar) ∉ sec4CrispEq1.rhs.toTerm.fv := by
    simp [sec4CrispEq1_rhs]
  have hve' : (varelimsu sec4CrispSig [sec4CrispEq1] idPatternSubst
      (avoid₀ ∪ PatternUnifProb.fv [sec4CrispEq1, sec4CrispEq2])).1 = [] := by
    rw [hav_eq]; exact hve_nil
  let ϑ' : PatternSubst Unit Sec4CrispConst Sec4CrispVar :=
    restrictPatternSubst (insert (.inl .F) sec4CrispEq1.rhs.toTerm.fv)
      (varelimsu sec4CrispSig [sec4CrispEq1] idPatternSubst
        (avoid₀ ∪ PatternUnifProb.fv [sec4CrispEq1, sec4CrispEq2])).2.1
  have hϑ_eq : ϑ' = ϑ := by simp [ϑ', ϑ, hav_eq, res]
  have hwt' : IsWellTypedPatternSubst sec4CrispSig ϑ' := hϑ_eq ▸ hwt
  have hpat' : IsPatternPatternSubst ϑ' := hϑ_eq ▸ hpat
  have hstep_lf := StepSU.lf (T := TNorm.godel) (R_A := sec4CrispRel) (μ := 1)
    (hfresh := sec4CrispSig_hasFreshVars) (P := [sec4CrispEq2]) (σ := idSubst) (deg := 1)
    (used := avoid₀) sec4CrispEq1_lhs hnotmem1 hve' hwt' hpat' rfl
  let eq_after := sec4CrispEq2.subst hwt' hpat'
  have heq_list :
      PatternUnifProb.subst hwt' hpat' ([sec4CrispEq2] : PatternUnifProb sec4CrispSig) =
        [eq_after] :=
    rfl
  rw [heq_list] at hstep_lf
  have hϑF : ϑ' (.inl .F) = some (.rigid (.const Sec4CrispConst.c) [.flex H₂ []]) := by
    rw [hϑ_eq]; exact hresF
  have hϑG : ϑ' (.inl .G) = some (.flex H₂ []) := by
    rw [hϑ_eq]; exact hresG
  have heq_after_lhs : eq_after.lhs = .flex H₂ [] := by
    simp [eq_after, PatternUnifEq.subst_lhs, sec4CrispEq2_lhs, NipkowTerm.subst_flex, hϑG,
      NipkowTerm.stripLams_zero, NipkowTerm.instBVar_flex]
  have heq_after_rhs :
      eq_after.rhs =
        .rigid (.const Sec4CrispConst.c) [.rigid (.const Sec4CrispConst.c) [.flex H₂ []]] := by
    simp [eq_after, PatternUnifEq.subst_rhs, sec4CrispEq2_rhs, NipkowTerm.subst_rigid,
      NipkowTerm.subst_flex, hϑF, NipkowTerm.stripLams_zero, NipkowTerm.instBVar_rigid_const,
      NipkowTerm.instBVar_flex]
  have hmem_occ : H₂ ∈ eq_after.rhs.toTerm.fv := by
    simp [heq_after_rhs]
  let σ₁ := compSubst idSubst ϑ'.toSubst
  let used₁ := (varelimsu sec4CrispSig [sec4CrispEq1] idPatternSubst
    (avoid₀ ∪ PatternUnifProb.fv [sec4CrispEq1, sec4CrispEq2])).2.2
  have hσ₁F : σ₁ (.inl .F) = .app (.const Sec4CrispConst.c) (.fvar H₂) := by
    simp [σ₁, idSubst_comp, PatternSubst.toSubst_apply, hϑF]
  have hσ₁G : σ₁ (.inl .G) = .fvar H₂ := by
    simp [σ₁, idSubst_comp, PatternSubst.toSubst_apply, hϑG]
  have hfail_cond : CanFail sec4CrispSig TNorm.godel sec4CrispRel 1 1
      (used₁ ∪ PatternUnifProb.fv [eq_after]) eq_after := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨_, _, _, hl, _⟩; rw [heq_after_lhs] at hl; cases hl
    · rintro ⟨_, _, _, _, _, _, _, _, hl, _⟩; rw [heq_after_lhs] at hl; cases hl
    · rintro ⟨_, _, _, _, hr⟩; rw [heq_after_rhs] at hr; cases hr
    · rintro ⟨_, _, _, _, _, hl, _⟩; rw [heq_after_lhs] at hl; cases hl
    · rintro ⟨F₀, _, hl, hnotmem, _⟩
      rw [heq_after_lhs] at hl; injection hl with hF; subst hF
      exact hnotmem hmem_occ
  have hstep_fail := StepSU.fail (T := TNorm.godel) (R_A := sec4CrispRel) (μ := 1)
    (hfresh := sec4CrispSig_hasFreshVars) (P := []) (σ := σ₁) (deg := 1) (used := used₁)
    hfail_cond
  have hnf : Relation.IsNormalForm
      (StepSU sec4CrispSig TNorm.godel sec4CrispRel 1 sec4CrispSig_hasFreshVars)
      (.fail : UnifConfig sec4CrispSig) :=
    (isNormalForm_stepSU_iff sec4CrispSig TNorm.godel sec4CrispRel 1 sec4CrispSig_hasFreshVars
      .fail).mpr (Or.inl rfl)
  have hrtc := (Relation.ReflTransGen.single hstep_lf).tail hstep_fail
  have hH₂_av' : H₂ ∉ ({.inl .F, .inl .G, H₁} : Finset Sec4CrispVar) := fun h ↦
    hH₂_av (by simp only [avoid₀, Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)
  exact ⟨H₁, H₂, eq_after, σ₁, used₁, hH₁_av, hH₂_av', hH₁_ty, hH₂_ty, hve_nil, hσ₁F, hσ₁G,
    heq_after_lhs, heq_after_rhs, hmem_occ, hstep_lf, hstep_fail,
    (stepSU_eq_hopsu_of_hasNormalForm hrtc hnf).symm⟩

end Sec4CrispExample

end Papers.arxiv_2507_13208
