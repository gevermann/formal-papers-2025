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

public import Papers.arxiv_2507_13208.SubstitutionSim

/-!
# Substitution Invariance and Monotonicity of Term Similarity (Proposition 1)

This module establishes **Proposition 1(b)** (`termSim_subst_eq_of_isPattern`:
$\mathcal{R}(t, s) = \mathcal{R}(t\sigma, s\sigma)$ whenever $\mathcal{R}(t, s) > 0$ and $t, s$
are higher-order patterns for any T-norm) and proves the sharp repaired inequality for
**Proposition 1(a)** (`termSim_subst_le_of_idem`: $\mathcal{R}(t, s) \le \mathcal{R}(t\sigma,
s\sigma)$ whenever $\wedge$ is idempotent, repairing the strict equality claimed in
`TR-DK-Fuzzy-hopu.tex` lines 289–294; see `README.md#formalization-notes`).

## Main declarations

- `termSim_subst_eq_of_isPattern`: Proposition 1(b) — similarity preservation under arbitrary
  well-typed substitutions on higher-order patterns for any T-norm.
- `termSim_subst_le_of_idem`: sharp repair of Proposition 1(a) — monotonicity
  $\mathcal{R}(t, s) \le \mathcal{R}(t\sigma, s\sigma)$ under idempotent T-norms.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 2 (`\label{sect:prelim}`, Proposition 1): `termSim_subst_eq_of_isPattern` (part (b))
  and `termSim_subst_le_of_idem` (sharp repair of part (a)).

## Formalization notes

- Proposition 1(a) (`TR-DK-Fuzzy-hopu.tex`, lines 289–294) states $\mathcal{R}(t, s) =
  \mathcal{R}(t\sigma, s\sigma)$ when $\mathcal{R}(t, s) > 0$ and $\wedge$ is idempotent. For
  erasing substitutions (such as $\sigma = \{X \mapsto \lambda x.\, c\}$ on $t = X(a)$, $s = X(b)$
  with $\mathcal{R}_A(a, b) = 1/2$), similarity can strictly increase from $1/2$ to $1$
  (`prop1_idempotent_counterexample` in `FuzzySimilarity.lean`). The sharp valid inequality
  $\mathcal{R}(t, s) \le \mathcal{R}(t\sigma, s\sigma)$ is proved here as
  `termSim_subst_le_of_idem`.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

section Proposition1

variable {B : Type u} {F : Type v} {V : Type w}

private lemma eval_congr {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t₁ t₂ : Term B F V} {τ : SimpleType B} (ht : t₁ = t₂)
    (h₁ : HasType sig Γ t₁ τ) (h₂ : HasType sig Γ t₂ τ) (ρ : SemEnv B F V Γ) :
    eval h₁ ρ = eval h₂ ρ := by
  subst ht
  rw [Subsingleton.elim h₁ h₂]

private lemma eval_const_eq {sig : Signature B F V} {Γ : List (SimpleType B)}
    {c : F} {τ : SimpleType B} (hc : sig.constType c = τ)
    (h : HasType sig Γ (.const c) τ) (ρ : SemEnv B F V Γ) :
    eval h ρ = reflect B F V τ (fun _ ↦ .neutral (.const c) []) := by
  subst hc
  rw [eval_congr rfl h HasType.const ρ, eval_const]

private lemma normalTerm_wellTyped_const_inv {sig : Signature B F V} {Γ : List (SimpleType B)}
    {c : F} {args : List (NormalTerm B F V)} {τ : SimpleType B}
    (ht : NormalTerm.WellTyped sig Γ (.neutral (.const c) args) τ) :
    ∃ (τs : List (SimpleType B)) (δ : B) (hlen : args.length = τs.length),
      τ = .base δ ∧
      sig.constType c = mkArrow τs (.base δ) ∧
      ∀ (k : ℕ) (hk : k < args.length),
        NormalTerm.WellTyped sig Γ args[k] (τs[k]'(hlen ▸ hk)) := by
  cases ht with
  | @neutral _ _ τs δ _ hh hlen hargs =>
    exact ⟨τs, δ, hlen, rfl, hh, fun k hk ↦ hargs k hk⟩

private lemma normalTerm_wellTyped_bvar_inv {sig : Signature B F V} {Γ : List (SimpleType B)}
    {i : ℕ} {args : List (NormalTerm B F V)} {τ : SimpleType B}
    (ht : NormalTerm.WellTyped sig Γ (.neutral (.bvar i) args) τ) :
    ∃ (τs : List (SimpleType B)) (δ : B) (hlen : args.length = τs.length),
      τ = .base δ ∧
      Γ[i]? = some (mkArrow τs (.base δ)) ∧
      ∀ (k : ℕ) (hk : k < args.length),
        NormalTerm.WellTyped sig Γ args[k] (τs[k]'(hlen ▸ hk)) := by
  cases ht with
  | @neutral _ _ τs δ _ hh hlen hargs =>
    exact ⟨τs, δ, hlen, rfl, hh, fun k hk ↦ hargs k hk⟩

private lemma normalTerm_wellTyped_fvar_inv {sig : Signature B F V} {Γ : List (SimpleType B)}
    {X : V} {args : List (NormalTerm B F V)} {τ : SimpleType B}
    (ht : NormalTerm.WellTyped sig Γ (.neutral (.fvar X) args) τ) :
    ∃ (τs : List (SimpleType B)) (δ : B) (hlen : args.length = τs.length),
      τ = .base δ ∧
      sig.varType X = mkArrow τs (.base δ) ∧
      ∀ (k : ℕ) (hk : k < args.length),
        NormalTerm.WellTyped sig Γ args[k] (τs[k]'(hlen ▸ hk)) := by
  cases ht with
  | @neutral _ _ τs δ _ hh hlen hargs =>
    exact ⟨τs, δ, hlen, rfl, hh, fun k hk ↦ hargs k hk⟩

private lemma normalTerm_wellTyped_lam_inv {sig : Signature B F V} {Γ : List (SimpleType B)}
    {τ₁ : SimpleType B} {body : NormalTerm B F V} {τ : SimpleType B}
    (ht : NormalTerm.WellTyped sig Γ (.lam τ₁ body) τ) :
    ∃ τ₂ : SimpleType B, τ = (τ₁ ⟹ τ₂) ∧ NormalTerm.WellTyped sig (τ₁ :: Γ) body τ₂ := by
  cases ht with
  | lam hbody => exact ⟨_, rfl, hbody⟩

private lemma normalTerm_subst_lam {sig : Signature B F V}
    {σ : Subst B F V} (hσ : IsWellTypedSubst sig σ) {Γ : List (SimpleType B)}
    {τ₁ τ₂ : SimpleType B} {body : NormalTerm B F V}
    (hbody : NormalTerm.WellTyped sig (τ₁ :: Γ) body τ₂) :
    etaLongBetaNorm (hasType_subst hσ (NormalTerm.WellTyped.lam hbody).toTerm_hasType) =
      .lam τ₁ (etaLongBetaNorm (hasType_subst hσ hbody.toTerm_hasType)) := by
  have h1 := etaLongBetaNorm_subst_lam hσ hbody.toTerm_hasType
  have hirrel :
      etaLongBetaNorm (hasType_subst hσ (NormalTerm.WellTyped.lam hbody).toTerm_hasType) =
      etaLongBetaNorm (hasType_subst hσ (HasType.lam hbody.toTerm_hasType)) :=
    etaLongBetaNorm_congr_term (by simp [NormalTerm.toTerm_lam]) _ _
  exact hirrel.trans h1

private lemma normalTerm_subst_const_apps {sig : Signature B F V}
    {σ : Subst B F V} (hσ : IsWellTypedSubst sig σ) {Γ : List (SimpleType B)} {c : F}
    {τs : List (SimpleType B)} {δ : B} {args : List (NormalTerm B F V)}
    (hc : sig.constType c = mkArrow τs (.base δ))
    (hlen : args.length = τs.length)
    (hargs : ∀ (k : ℕ) (hk : k < args.length),
      NormalTerm.WellTyped sig Γ args[k] (τs[k]'(hlen ▸ hk))) :
    ∃ args' : List (NormalTerm B F V),
      etaLongBetaNorm (hasType_subst hσ
        (NormalTerm.WellTyped.neutral (h := .const c) hc hlen hargs).toTerm_hasType) =
        .neutral (.const c) args' ∧
      args'.length = args.length ∧
      ∀ (k : ℕ) (hk₁ : k < args.length) (hk₂ : k < args'.length),
        args'[k] = etaLongBetaNorm (hasType_subst hσ (hargs k hk₁).toTerm_hasType) := by
  have hts : List.Forall₂ (HasType sig Γ) (args.map NormalTerm.toTerm) τs := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hlen], fun k hk₁ hk₂ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact (hargs k (by simpa using hk₁)).toTerm_hasType
  obtain ⟨args', heq, hrel⟩ := etaLongBetaNorm_subst_const_apps hσ hc hts
  have hirrel :
      etaLongBetaNorm (hasType_subst hσ
        (NormalTerm.WellTyped.neutral (h := .const c) hc hlen hargs).toTerm_hasType) =
      etaLongBetaNorm (hasType_subst hσ (HasType.apps (hc ▸ HasType.const) hts)) :=
    etaLongBetaNorm_congr_term (by simp) _ _
  refine ⟨args', hirrel.trans heq, ?_, ?_⟩
  · have hlen' := hrel.length_eq
    simp only [List.length_map] at hlen'
    exact hlen'.symm
  · intro k hk₁ hk₂
    have hk_map : k < (args.map NormalTerm.toTerm).length := by simpa using hk₁
    obtain ⟨τk, htk, heq_k⟩ := (List.forall₂_iff_get.mp hrel).2 k hk_map hk₂
    simp only [List.get_eq_getElem, List.getElem_map] at htk heq_k
    have hτk : τk = τs[k]'(hlen ▸ hk₁) := htk.unique (hargs k hk₁).toTerm_hasType
    subst hτk
    exact heq_k.trans (etaLongBetaNorm_irrel (hasType_subst hσ htk)
      (hasType_subst hσ (hargs k hk₁).toTerm_hasType))

private lemma normalTerm_subst_bvar_apps {sig : Signature B F V}
    {σ : Subst B F V} (hσ : IsWellTypedSubst sig σ) {Γ : List (SimpleType B)} {i : ℕ}
    {τs : List (SimpleType B)} {δ : B} {args : List (NormalTerm B F V)}
    (hi : Γ[i]? = some (mkArrow τs (.base δ)))
    (hlen : args.length = τs.length)
    (hargs : ∀ (k : ℕ) (hk : k < args.length),
      NormalTerm.WellTyped sig Γ args[k] (τs[k]'(hlen ▸ hk))) :
    ∃ args' : List (NormalTerm B F V),
      etaLongBetaNorm (hasType_subst hσ
        (NormalTerm.WellTyped.neutral (h := .bvar i) hi hlen hargs).toTerm_hasType) =
        .neutral (.bvar i) args' ∧
      args'.length = args.length ∧
      ∀ (k : ℕ) (hk₁ : k < args.length) (hk₂ : k < args'.length),
        args'[k] = etaLongBetaNorm (hasType_subst hσ (hargs k hk₁).toTerm_hasType) := by
  have hts : List.Forall₂ (HasType sig Γ) (args.map NormalTerm.toTerm) τs := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hlen], fun k hk₁ hk₂ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact (hargs k (by simpa using hk₁)).toTerm_hasType
  obtain ⟨args', heq, hrel⟩ := etaLongBetaNorm_subst_bvar_apps hσ hi hts
  have hirrel :
      etaLongBetaNorm (hasType_subst hσ
        (NormalTerm.WellTyped.neutral (h := .bvar i) hi hlen hargs).toTerm_hasType) =
      etaLongBetaNorm (hasType_subst hσ (HasType.apps (HasType.bvar hi) hts)) :=
    etaLongBetaNorm_congr_term (by simp) _ _
  refine ⟨args', hirrel.trans heq, ?_, ?_⟩
  · have hlen' := hrel.length_eq
    simp only [List.length_map] at hlen'
    exact hlen'.symm
  · intro k hk₁ hk₂
    have hk_map : k < (args.map NormalTerm.toTerm).length := by simpa using hk₁
    obtain ⟨τk, htk, heq_k⟩ := (List.forall₂_iff_get.mp hrel).2 k hk_map hk₂
    simp only [List.get_eq_getElem, List.getElem_map] at htk heq_k
    have hτk : τk = τs[k]'(hlen ▸ hk₁) := htk.unique (hargs k hk₁).toTerm_hasType
    subst hτk
    exact heq_k.trans (etaLongBetaNorm_irrel (hasType_subst hσ htk)
      (hasType_subst hσ (hargs k hk₁).toTerm_hasType))

private def AllBVarHeads : NormalTerm B F V → Prop
  | .lam _ body => AllBVarHeads body
  | .neutral (.bvar _) args => ∀ a ∈ args, AllBVarHeads a
  | .neutral _ _ => False

@[simp]
private lemma allBVarHeads_lam (τ : SimpleType B) (body : NormalTerm B F V) :
    AllBVarHeads (.lam τ body) ↔ AllBVarHeads body := by simp [AllBVarHeads]

@[simp]
private lemma allBVarHeads_neutral_bvar (i : ℕ) (args : List (NormalTerm B F V)) :
    AllBVarHeads (.neutral (.bvar i) args) ↔ ∀ a ∈ args, AllBVarHeads a := by simp [AllBVarHeads]

@[simp]
private lemma allBVarHeads_neutral_fvar (X : V) (args : List (NormalTerm B F V)) :
    AllBVarHeads (.neutral (.fvar X) args) ↔ False := by simp [AllBVarHeads]

@[simp]
private lemma allBVarHeads_neutral_const (c : F) (args : List (NormalTerm B F V)) :
    AllBVarHeads (.neutral (.const c) args) ↔ False := by simp [AllBVarHeads]

private lemma allBVarHeads_reify_reflect (τ : SimpleType B) :
    ∀ (ne : ℕ → NormalTerm B F V),
      (∀ lvl, AllBVarHeads (ne lvl)) →
      ∀ lvl, AllBVarHeads (reify B F V τ (reflect B F V τ ne) lvl) := by
  induction τ with
  | base _ => intro ne hne lvl; exact hne lvl
  | arrow τ₁ τ₂ ih₁ ih₂ =>
    intro ne hne lvl
    rw [reify_arrow, allBVarHeads_lam, reflect_arrow]
    apply ih₂
    intro l
    cases h : ne l with
    | lam _ _ =>
      have h' := hne l
      rw [h] at h'
      simpa using h'
    | neutral hd args =>
      cases hd with
      | fvar _ => have h' := hne l; rw [h] at h'; simp at h'
      | const _ => have h' := hne l; rw [h] at h'; simp at h'
      | bvar i =>
        simp only [NormalTerm.appendArg_neutral, allBVarHeads_neutral_bvar,
          List.mem_append, List.mem_singleton]
        intro a ha
        rcases ha with ha | rfl
        · have h' := hne l; rw [h, allBVarHeads_neutral_bvar] at h'; exact h' a ha
        · apply ih₁
          intro l'
          simp

private lemma allBVarHeads_boundVarNormal (τ : SimpleType B) (i lvl : ℕ) :
    AllBVarHeads (boundVarNormal B F V τ i lvl) :=
  allBVarHeads_reify_reflect τ _ (fun _ ↦ by simp) lvl

private lemma size_lt_neutral_of_mem {args : List (NormalTerm B F V)}
    {a : NormalTerm B F V} (ha : a ∈ args) :
    a.size < 1 + (args.map NormalTerm.size).sum := by
  have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := NormalTerm.size) ha)
  omega

private theorem eq_of_allBVarHeads_sim_pos_aux [DecidableEq B] {sig : Signature B F V}
    {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A) (T : TNorm) :
    ∀ (n : ℕ) (nt₁ nt₂ : NormalTerm B F V),
      nt₁.size ≤ n →
      AllBVarHeads nt₁ → AllBVarHeads nt₂ →
      0 < normalTermSim T R_A nt₁ nt₂ → nt₁ = nt₂
  | _, .lam τ₁ body₁, .neutral _ _, _, _, _, hpos => by simp at hpos
  | _, .neutral _ _, .lam _ _, _, _, _, hpos => by simp at hpos
  | 0, .lam _ _, .lam _ _, hsize, _, _, _ => by
    rw [NormalTerm.size_lam] at hsize; omega
  | n + 1, .lam τ₁ body₁, .lam τ₂ body₂, hsize, h₁, h₂, hpos => by
    rw [normalTermSim_lam_lam] at hpos
    split_ifs at hpos with hτ
    · subst hτ
      rw [NormalTerm.size_lam] at hsize
      simp only [allBVarHeads_lam] at h₁ h₂
      exact congrArg (NormalTerm.lam τ₁)
        (eq_of_allBVarHeads_sim_pos_aux hA T n body₁ body₂ (by omega) h₁ h₂ hpos)
    · exact absurd hpos (lt_irrefl 0)
  | 0, .neutral _ _, .neutral _ _, hsize, _, _, _ => by
    rw [NormalTerm.size_neutral] at hsize; omega
  | n + 1, .neutral hd₁ args₁, .neutral hd₂ args₂, hsize, h₁, h₂, hpos => by
    obtain ⟨hlen, hh_pos, hargs_pos⟩ := neutral_sim_pos_parts hpos
    cases hd₁ with
    | fvar _ => simp at h₁
    | const _ => simp at h₁
    | bvar i =>
      cases hd₂ with
      | fvar _ => simp at h₂
      | const _ => simp at h₂
      | bvar j =>
        simp only [allBVarHeads_neutral_bvar] at h₁ h₂
        have hij : i = j := by
          by_contra hne
          rw [hA.bvar_ne i j hne] at hh_pos
          exact lt_irrefl 0 hh_pos
        subst hij
        rw [NormalTerm.size_neutral] at hsize
        congr 1
        refine List.ext_getElem hlen fun k hk₁ hk₂ ↦ ?_
        have hlt := size_lt_neutral_of_mem (List.getElem_mem hk₁)
        exact eq_of_allBVarHeads_sim_pos_aux hA T n args₁[k] args₂[k] (by omega)
          (h₁ _ (List.getElem_mem hk₁)) (h₂ _ (List.getElem_mem hk₂))
          (hargs_pos k hk₁ hk₂)

private theorem eq_of_allBVarHeads_sim_pos [DecidableEq B] {sig : Signature B F V}
    {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A) (T : TNorm)
    (nt₁ nt₂ : NormalTerm B F V) (h₁ : AllBVarHeads nt₁) (h₂ : AllBVarHeads nt₂)
    (hpos : 0 < normalTermSim T R_A nt₁ nt₂) : nt₁ = nt₂ :=
  eq_of_allBVarHeads_sim_pos_aux hA T nt₁.size nt₁ nt₂ le_rfl h₁ h₂ hpos

private theorem normalTermSim_eq_of_isPatternNormal_aux [DecidableEq B] {sig : Signature B F V}
    {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A)
    (hR : IsProximityRel R_A) (T : TNorm)
    {σ : Subst B F V} (hσ : IsWellTypedSubst sig σ) :
    ∀ (n : ℕ) (nt₁ nt₂ : NormalTerm B F V) (Γ : List (SimpleType B)) (τ : SimpleType B)
      (hnt₁ : NormalTerm.WellTyped sig Γ nt₁ τ)
      (hnt₂ : NormalTerm.WellTyped sig Γ nt₂ τ),
      nt₁.size ≤ n →
      IsPatternNormal nt₁ →
      IsPatternNormal nt₂ →
      0 < normalTermSim T R_A nt₁ nt₂ →
      normalTermSim T R_A nt₁ nt₂ =
        normalTermSim T R_A
          (etaLongBetaNorm (hasType_subst hσ hnt₁.toTerm_hasType))
          (etaLongBetaNorm (hasType_subst hσ hnt₂.toTerm_hasType))
  | _, .lam τ₁ body₁, .neutral _ _, _, _, _, _, _, _, _, hpos => by simp at hpos
  | _, .neutral _ _, .lam _ _, _, _, _, _, _, _, _, hpos => by simp at hpos
  | 0, .lam _ _, .lam _ _, _, _, _, _, hsize, _, _, _ => by
    rw [NormalTerm.size_lam] at hsize; omega
  | n + 1, .lam τ₁ body₁, .lam τ₂ body₂, Γ, τ, hnt₁, hnt₂, hsize, hp₁, hp₂, hpos => by
    simp only [normalTermSim_lam_lam] at hpos ⊢
    split_ifs at hpos with hτ
    · subst hτ
      simp only [↓reduceIte]
      obtain ⟨σ₁, hty₁, hbody₁⟩ := normalTerm_wellTyped_lam_inv hnt₁
      obtain ⟨σ₂, hty₂, hbody₂⟩ := normalTerm_wellTyped_lam_inv hnt₂
      rw [hty₁] at hty₂
      have hσeq : σ₁ = σ₂ := (SimpleType.arrow_inj.mp hty₂).2
      subst hσeq
      subst hty₁
      rw [NormalTerm.size_lam] at hsize
      rw [normalTerm_subst_lam hσ hbody₁, normalTerm_subst_lam hσ hbody₂,
        normalTermSim_lam_lam]
      simp only [↓reduceIte, isPatternNormal_lam] at hp₁ hp₂ ⊢
      exact normalTermSim_eq_of_isPatternNormal_aux hA hR T hσ n body₁ body₂
        (τ₁ :: Γ) σ₁ hbody₁ hbody₂ (by omega) hp₁ hp₂ hpos
    · exact absurd hpos (lt_irrefl 0)
  | 0, .neutral _ _, .neutral _ _, _, _, _, _, hsize, _, _, _ => by
    rw [NormalTerm.size_neutral] at hsize; omega
  | n + 1, .neutral h₁ args₁, .neutral h₂ args₂, Γ, τ, hnt₁, hnt₂, hsize, hp₁, hp₂, hpos => by
    obtain ⟨hlen, hh_pos, hargs_pos⟩ := neutral_sim_pos_parts hpos
    rcases headAtom_eq_of_sim_pos hA hh_pos with
      ⟨i, rfl, rfl⟩ | ⟨X, rfl, rfl⟩ | ⟨f, g, rfl, rfl, hfg⟩
    · obtain ⟨τs₁, δ₁, hlen₁, hty₁, hi₁, hargs₁⟩ := normalTerm_wellTyped_bvar_inv hnt₁
      obtain ⟨τs₂, δ₂, hlen₂, hty₂, hi₂, hargs₂⟩ := normalTerm_wellTyped_bvar_inv hnt₂
      rw [hty₁] at hty₂
      have hδ : δ₁ = δ₂ := SimpleType.base.inj hty₂
      subst hδ
      subst hty₁
      rw [hi₁] at hi₂
      obtain ⟨hτs, _⟩ := mkArrow_base_inj (Option.some.inj hi₂)
      subst hτs
      obtain ⟨args'₁, heq₁, hlen'₁, hget₁⟩ := normalTerm_subst_bvar_apps hσ hi₁ hlen₁ hargs₁
      obtain ⟨args'₂, heq₂, hlen'₂, hget₂⟩ := normalTerm_subst_bvar_apps hσ hi₁ hlen₂ hargs₂
      have hsub₁ := etaLongBetaNorm_irrel (hasType_subst hσ hnt₁.toTerm_hasType)
        (hasType_subst hσ
          (NormalTerm.WellTyped.neutral (h := .bvar i) hi₁ hlen₁ hargs₁).toTerm_hasType)
      have hsub₂ := etaLongBetaNorm_irrel (hasType_subst hσ hnt₂.toTerm_hasType)
        (hasType_subst hσ
          (NormalTerm.WellTyped.neutral (h := .bvar i) hi₁ hlen₂ hargs₂).toTerm_hasType)
      rw [hsub₁, hsub₂, heq₁, heq₂, normalTermSim_neutral_neutral, normalTermSim_neutral_neutral]
      simp only [hlen, hlen'₁, hlen'₂, ↓reduceIte]
      rw [NormalTerm.size_neutral] at hsize
      congr 2
      refine List.ext_getElem
        (by simp only [List.length_zipWith, hlen, hlen'₁, hlen'₂, min_self])
        fun k hk₁ hk₂ ↦ ?_
      simp only [List.length_zipWith] at hk₁ hk₂
      have hk_args₁ : k < args₁.length := by omega
      have hk_args₂ : k < args₂.length := by omega
      have hk'_1 : k < args'₁.length := by omega
      have hk'_2 : k < args'₂.length := by omega
      simp only [List.getElem_zipWith]
      rw [hget₁ k hk_args₁ hk'_1, hget₂ k hk_args₂ hk'_2]
      have hlt := size_lt_neutral_of_mem (List.getElem_mem hk_args₁)
      rw [isPatternNormal_neutral_bvar] at hp₁ hp₂
      exact normalTermSim_eq_of_isPatternNormal_aux hA hR T hσ n
        args₁[k] args₂[k] Γ (τs₁[k]'(hlen₁ ▸ hk_args₁))
        (hargs₁ k hk_args₁) (hargs₂ k hk_args₂) (by omega)
        (hp₁ _ (List.getElem_mem hk_args₁)) (hp₂ _ (List.getElem_mem hk_args₂))
        (hargs_pos k hk_args₁ hk_args₂)
    · rw [isPatternNormal_neutral_fvar] at hp₁ hp₂
      obtain ⟨lvl₁, is₁, _, _, hrel₁⟩ := hp₁
      obtain ⟨lvl₂, is₂, _, _, hrel₂⟩ := hp₂
      have heq_len1 := hrel₁.length_eq
      have heq_len2 := hrel₂.length_eq
      have hargs_eq : args₁ = args₂ := by
        refine List.ext_getElem hlen fun k hk₁ hk₂ ↦ ?_
        obtain ⟨τk₁, hu₁⟩ := (List.forall₂_iff_get.mp hrel₁).2 k hk₁ (heq_len1 ▸ hk₁)
        obtain ⟨τk₂, hu₂⟩ := (List.forall₂_iff_get.mp hrel₂).2 k hk₂ (heq_len2 ▸ hk₂)
        simp only [List.get_eq_getElem] at hu₁ hu₂
        have hpos_k := hargs_pos k hk₁ hk₂
        rw [hu₁, hu₂] at hpos_k ⊢
        exact eq_of_allBVarHeads_sim_pos hA T _ _
          (allBVarHeads_boundVarNormal _ _ _) (allBVarHeads_boundVarNormal _ _ _) hpos_k
      subst hargs_eq
      have hprox : IsProximityRel (normalTermSim (B := B) T R_A) :=
        normalTermSim_proximity T hR
      have hself : normalTermSim T R_A (.neutral (.fvar X) args₁) (.neutral (.fvar X) args₁) = 1 :=
        hprox.refl _
      have hself2 : normalTermSim T R_A
          (etaLongBetaNorm (hasType_subst hσ hnt₁.toTerm_hasType))
          (etaLongBetaNorm (hasType_subst hσ hnt₂.toTerm_hasType)) = 1 := by
        rw [etaLongBetaNorm_irrel (hasType_subst hσ hnt₂.toTerm_hasType)
          (hasType_subst hσ hnt₁.toTerm_hasType)]
        exact hprox.refl _
      exact hself.trans hself2.symm
    · obtain ⟨τs₁, δ₁, hlen₁, hty₁, hf₁, hargs₁⟩ := normalTerm_wellTyped_const_inv hnt₁
      obtain ⟨τs₂, δ₂, hlen₂, hty₂, hg₂, hargs₂⟩ := normalTerm_wellTyped_const_inv hnt₂
      rw [hty₁] at hty₂
      have hδ : δ₁ = δ₂ := SimpleType.base.inj hty₂
      subst hδ
      subst hty₁
      rw [hf₁, hg₂] at hfg
      obtain ⟨hτs, _⟩ := mkArrow_base_inj hfg
      subst hτs
      obtain ⟨args'₁, heq₁, hlen'₁, hget₁⟩ := normalTerm_subst_const_apps hσ hf₁ hlen₁ hargs₁
      obtain ⟨args'₂, heq₂, hlen'₂, hget₂⟩ := normalTerm_subst_const_apps hσ hg₂ hlen₂ hargs₂
      have hsub₁ := etaLongBetaNorm_irrel (hasType_subst hσ hnt₁.toTerm_hasType)
        (hasType_subst hσ
          (NormalTerm.WellTyped.neutral (h := .const f) hf₁ hlen₁ hargs₁).toTerm_hasType)
      have hsub₂ := etaLongBetaNorm_irrel (hasType_subst hσ hnt₂.toTerm_hasType)
        (hasType_subst hσ
          (NormalTerm.WellTyped.neutral (h := .const g) hg₂ hlen₂ hargs₂).toTerm_hasType)
      rw [hsub₁, hsub₂, heq₁, heq₂, normalTermSim_neutral_neutral, normalTermSim_neutral_neutral]
      simp only [hlen, hlen'₁, hlen'₂, ↓reduceIte]
      rw [NormalTerm.size_neutral] at hsize
      congr 2
      refine List.ext_getElem
        (by simp only [List.length_zipWith, hlen, hlen'₁, hlen'₂, min_self])
        fun k hk₁ hk₂ ↦ ?_
      simp only [List.length_zipWith] at hk₁ hk₂
      have hk_args₁ : k < args₁.length := by omega
      have hk_args₂ : k < args₂.length := by omega
      have hk'_1 : k < args'₁.length := by omega
      have hk'_2 : k < args'₂.length := by omega
      simp only [List.getElem_zipWith]
      rw [hget₁ k hk_args₁ hk'_1, hget₂ k hk_args₂ hk'_2]
      have hlt := size_lt_neutral_of_mem (List.getElem_mem hk_args₁)
      rw [isPatternNormal_neutral_const] at hp₁ hp₂
      exact normalTermSim_eq_of_isPatternNormal_aux hA hR T hσ n
        args₁[k] args₂[k] Γ (τs₁[k]'(hlen₁ ▸ hk_args₁))
        (hargs₁ k hk_args₁) (hargs₂ k hk_args₂) (by omega)
        (hp₁ _ (List.getElem_mem hk_args₁)) (hp₂ _ (List.getElem_mem hk_args₂))
        (hargs_pos k hk_args₁ hk_args₂)

private theorem normalTermSim_eq_of_isPatternNormal [DecidableEq B] {sig : Signature B F V}
    {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A)
    (hR : IsProximityRel R_A) (T : TNorm)
    {σ : Subst B F V} (hσ : IsWellTypedSubst sig σ)
    (nt₁ nt₂ : NormalTerm B F V) (Γ : List (SimpleType B)) (τ : SimpleType B)
    (hnt₁ : NormalTerm.WellTyped sig Γ nt₁ τ)
    (hnt₂ : NormalTerm.WellTyped sig Γ nt₂ τ)
    (hp₁ : IsPatternNormal nt₁)
    (hp₂ : IsPatternNormal nt₂)
    (hpos : 0 < normalTermSim T R_A nt₁ nt₂) :
    normalTermSim T R_A nt₁ nt₂ =
      normalTermSim T R_A
        (etaLongBetaNorm (hasType_subst hσ hnt₁.toTerm_hasType))
        (etaLongBetaNorm (hasType_subst hσ hnt₂.toTerm_hasType)) :=
  normalTermSim_eq_of_isPatternNormal_aux hA hR T hσ nt₁.size nt₁ nt₂ Γ τ
    hnt₁ hnt₂ le_rfl hp₁ hp₂ hpos

/-- Proposition 1(b) (`TR-DK-Fuzzy-hopu.tex`, lines 289–294):
if `R_A` is a proximity/similarity alphabet fuzzy relation, `t₁` and `t₂` are higher-order
patterns with `R(t₁, t₂) > 0`, and `σ` is any well-typed substitution, then
`R(t₁, t₂) = R(t₁σ, t₂σ)` for any T-norm `T`. -/
theorem termSim_subst_eq_of_isPattern [DecidableEq B] {sig : Signature B F V}
    {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A)
    (hR : IsProximityRel R_A) (T : TNorm) {σ : Subst B F V} (hσ : IsWellTypedSubst sig σ)
    {Γ : List (SimpleType B)} {t₁ t₂ : Term B F V} {τ : SimpleType B}
    (ht₁ : HasType sig Γ t₁ τ) (ht₂ : HasType sig Γ t₂ τ)
    (hp₁ : IsHigherOrderPattern ht₁) (hp₂ : IsHigherOrderPattern ht₂)
    (hpos : 0 < termSim T R_A ht₁ ht₂) :
    termSim T R_A ht₁ ht₂ = termSim T R_A (hasType_subst hσ ht₁) (hasType_subst hσ ht₂) := by
  have heq := normalTermSim_eq_of_isPatternNormal hA hR T hσ
    (etaLongBetaNorm ht₁) (etaLongBetaNorm ht₂) Γ τ
    (etaLongBetaNorm_wellTyped ht₁) (etaLongBetaNorm_wellTyped ht₂) hp₁ hp₂ hpos
  have hs₁ := etaLongBetaNorm_subst_etaLongBetaNorm hσ ht₁
  have hs₂ := etaLongBetaNorm_subst_etaLongBetaNorm hσ ht₂
  change normalTermSim T R_A (etaLongBetaNorm ht₁) (etaLongBetaNorm ht₂) =
    normalTermSim T R_A (etaLongBetaNorm (hasType_subst hσ ht₁))
      (etaLongBetaNorm (hasType_subst hσ ht₂))
  rw [hs₁, hs₂]
  exact heq

/-! ### Sharp Repair of Proposition 1(a) Under Idempotent T-Norms -/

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
    (hnt : d ≤ normalTermSim T R_A nt₁ nt₂)
    (hu : d ≤ normalTermSim T R_A u₁ u₂) :
    d ≤ normalTermSim T R_A (nt₁.appendArg u₁) (nt₂.appendArg u₂) := by
  cases nt₁ with
  | lam _ _ =>
    cases nt₂ with
    | lam _ _ =>
      simp only [NormalTerm.appendArg_lam]
      exact hnt
    | neutral _ _ =>
      simp only [NormalTerm.appendArg_lam, NormalTerm.appendArg_neutral]
      rw [normalTermSim_lam_neutral] at hnt ⊢
      exact hnt
  | neutral h₁ args₁ =>
    cases nt₂ with
    | lam _ _ =>
      simp only [NormalTerm.appendArg_neutral, NormalTerm.appendArg_lam]
      rw [normalTermSim_neutral_lam] at hnt ⊢
      exact hnt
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
        subst hd0
        exact bot_le

private theorem simAtLeastRel_reify_and_reflect [DecidableEq B]
    {T : TNorm} (hidem : ∀ x : unitInterval, T x x = x)
    {R_A : FuzzyRel (HeadAtom F V)} (hR_refl : ∀ h, R_A h h = 1) (d : unitInterval)
    (τ : SimpleType B) :
    (∀ v₁ v₂, SimAtLeastRel T R_A d τ v₁ v₂ →
      ∀ lvl, d ≤ normalTermSim T R_A (reify B F V τ v₁ lvl) (reify B F V τ v₂ lvl)) ∧
    (∀ ne₁ ne₂, (∀ lvl, d ≤ normalTermSim T R_A (ne₁ lvl) (ne₂ lvl)) →
      SimAtLeastRel T R_A d τ (reflect B F V τ ne₁) (reflect B F V τ ne₂)) := by
  induction τ with
  | base _ =>
    exact ⟨fun _ _ h lvl ↦ h lvl, fun _ _ h lvl ↦ h lvl⟩
  | arrow τ₁ τ₂ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · intro f₁ f₂ hf lvl
      simp only [reify_arrow, normalTermSim_lam_lam, ↓reduceIte]
      apply ih₂.1
      apply hf
      exact ih₁.2 _ _ (fun _ ↦ by
        simp only [normalTermSim_neutral_neutral, List.length_nil, ↓reduceIte,
          List.zipWith_nil_left, foldTNorm_nil, T.one_right, hR_refl]
        exact le_top)
    · intro ne₁ ne₂ hne a₁ a₂ ha
      apply ih₂.2
      intro lvl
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
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact hv
  | i + 1, τ, hi => hρ i τ (by simpa using hi)

private theorem eval_simAtLeastRel [DecidableEq B]
    {T : TNorm} (hidem : ∀ x : unitInterval, T x x = x)
    {R_A : FuzzyRel (HeadAtom F V)} (hR_refl : ∀ h, R_A h h = 1) (d : unitInterval)
    {sig : Signature B F V} {Γ : List (SimpleType B)} {t : Term B F V}
    {τ : SimpleType B} (ht : HasType sig Γ t τ)
    {ρ₁ ρ₂ : SemEnv B F V Γ} (hρ : SimAtLeastEnv T R_A d Γ ρ₁ ρ₂) :
    SimAtLeastRel T R_A d τ (eval ht ρ₁) (eval ht ρ₂) := by
  induction ht with
  | bvar hi =>
    rw [eval_bvar, eval_bvar]
    exact hρ _ _ hi
  | fvar =>
    rw [eval_fvar, eval_fvar]
    exact (simAtLeastRel_reify_and_reflect hidem hR_refl d _).2 _ _ (fun _ ↦ by
      simp only [normalTermSim_neutral_neutral, List.length_nil, ↓reduceIte,
        List.zipWith_nil_left, foldTNorm_nil, T.one_right, hR_refl]
      exact le_top)
  | const =>
    rw [eval_const, eval_const]
    exact (simAtLeastRel_reify_and_reflect hidem hR_refl d _).2 _ _ (fun _ ↦ by
      simp only [normalTermSim_neutral_neutral, List.length_nil, ↓reduceIte,
        List.zipWith_nil_left, foldTNorm_nil, T.one_right, hR_refl]
      exact le_top)
  | lam _ ih =>
    rw [eval_lam, eval_lam]
    exact fun a₁ a₂ ha ↦ ih (hρ.cons ha)
  | app h₁ h₂ ih₁ ih₂ =>
    rw [eval_app h₁ h₂, eval_app h₁ h₂]
    exact ih₁ hρ _ _ (ih₂ hρ)

private lemma eval_apps_simAtLeastRel [DecidableEq B]
    {T : TNorm} {R_A : FuzzyRel (HeadAtom F V)} {d : unitInterval}
    {sig : Signature B F V} {Γ : List (SimpleType B)} {σ : Subst B F V}
    (hσ : IsWellTypedSubst sig σ) {ρ₁ ρ₂ : SemEnv B F V Γ} :
    ∀ {τs : List (SimpleType B)} {δ : B} {h₁ h₂ : Term B F V}
      {ts₁ ts₂ : List (Term B F V)}
      (hh₁ : HasType sig Γ h₁ (mkArrow τs (.base δ)))
      (hh₂ : HasType sig Γ h₂ (mkArrow τs (.base δ)))
      (hts₁ : List.Forall₂ (HasType sig Γ) ts₁ τs)
      (hts₂ : List.Forall₂ (HasType sig Γ) ts₂ τs),
      SimAtLeastRel T R_A d (mkArrow τs (.base δ))
        (eval (hasType_subst hσ hh₁) ρ₁) (eval (hasType_subst hσ hh₂) ρ₂) →
      (∀ (k : ℕ) (hk₁ : k < ts₁.length) (hk₂ : k < ts₂.length) (hkτ : k < τs.length),
        SimAtLeastRel T R_A d (τs[k]'hkτ)
          (eval (hasType_subst hσ ((List.forall₂_iff_get.mp hts₁).2 k hk₁ hkτ)) ρ₁)
          (eval (hasType_subst hσ ((List.forall₂_iff_get.mp hts₂).2 k hk₂ hkτ)) ρ₂)) →
      SimAtLeastRel T R_A d (.base δ)
        (eval (hasType_subst hσ (HasType.apps hh₁ hts₁)) ρ₁)
        (eval (hasType_subst hσ (HasType.apps hh₂ hts₂)) ρ₂)
  | [], _, _, _, _, _, hh₁, hh₂, .nil, .nil, hhead, _ => hhead
  | τ :: τs, δ, h₁, h₂, t₁ :: ts₁, t₂ :: ts₂, hh₁, hh₂,
      .cons ht₁ hts₁, .cons ht₂ hts₂, hhead, hargs => by
    simp only [mkArrow_cons] at hh₁ hh₂
    have ht₀ : SimAtLeastRel T R_A d τ
        (eval (hasType_subst hσ ht₁) ρ₁) (eval (hasType_subst hσ ht₂) ρ₂) :=
      hargs 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hhead' : SimAtLeastRel T R_A d (mkArrow τs (.base δ))
        (eval (hasType_subst hσ (HasType.app hh₁ ht₁)) ρ₁)
        (eval (hasType_subst hσ (HasType.app hh₂ ht₂)) ρ₂) := by
      have hh₁' : HasType sig Γ h₁ (τ ⟹ mkArrow τs (.base δ)) := hh₁
      have hh₂' : HasType sig Γ h₂ (τ ⟹ mkArrow τs (.base δ)) := hh₂
      have hirrel₁ : eval (hasType_subst hσ (HasType.app hh₁' ht₁)) ρ₁ =
          (eval (hasType_subst hσ hh₁') ρ₁) (eval (hasType_subst hσ ht₁) ρ₁) := by
        rw [eval_congr (subst_app σ h₁ t₁) (hasType_subst hσ (HasType.app hh₁' ht₁))
          (HasType.app (hasType_subst hσ hh₁') (hasType_subst hσ ht₁)) ρ₁, eval_app]
      have hirrel₂ : eval (hasType_subst hσ (HasType.app hh₂' ht₂)) ρ₂ =
          (eval (hasType_subst hσ hh₂') ρ₂) (eval (hasType_subst hσ ht₂) ρ₂) := by
        rw [eval_congr (subst_app σ h₂ t₂) (hasType_subst hσ (HasType.app hh₂' ht₂))
          (HasType.app (hasType_subst hσ hh₂') (hasType_subst hσ ht₂)) ρ₂, eval_app]
      rw [hirrel₁, hirrel₂]
      exact hhead _ _ ht₀
    refine eval_apps_simAtLeastRel hσ (HasType.app hh₁ ht₁) (HasType.app hh₂ ht₂) hts₁ hts₂
      hhead' (fun k hk₁ hk₂ hkτ ↦ ?_)
    exact hargs (k + 1) (Nat.succ_lt_succ hk₁) (Nat.succ_lt_succ hk₂) (Nat.succ_lt_succ hkτ)

private theorem eval_normalTerm_subst_simAtLeastRel_aux [DecidableEq B]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A)
    {T : TNorm} (hidem : ∀ x : unitInterval, T x x = x) (hR_refl : ∀ h, R_A h h = 1)
    {σ : Subst B F V} (hσ : IsWellTypedSubst sig σ) {d : unitInterval} (hd_pos : 0 < d) :
    ∀ (n : ℕ) (nt₁ nt₂ : NormalTerm B F V) (Γ : List (SimpleType B)) (τ : SimpleType B)
      (hnt₁ : NormalTerm.WellTyped sig Γ nt₁ τ)
      (hnt₂ : NormalTerm.WellTyped sig Γ nt₂ τ)
      {ρ₁ ρ₂ : SemEnv B F V Γ},
      nt₁.size ≤ n →
      SimAtLeastEnv T R_A d Γ ρ₁ ρ₂ →
      d ≤ normalTermSim T R_A nt₁ nt₂ →
      SimAtLeastRel T R_A d τ
        (eval (hasType_subst hσ hnt₁.toTerm_hasType) ρ₁)
        (eval (hasType_subst hσ hnt₂.toTerm_hasType) ρ₂)
  | _, .lam τ₁ body₁, .neutral _ _, _, _, _, _, _, _, _, _, hd => by
    rw [normalTermSim_lam_neutral] at hd
    exact absurd hd (not_le_of_gt hd_pos)
  | _, .neutral _ _, .lam _ _, _, _, _, _, _, _, _, _, hd => by
    rw [normalTermSim_neutral_lam] at hd
    exact absurd hd (not_le_of_gt hd_pos)
  | 0, .lam _ _, .lam _ _, _, _, _, _, _, _, hsize, _, _ => by
    rw [NormalTerm.size_lam] at hsize; omega
  | n + 1, .lam τ₁ body₁, .lam τ₂ body₂, Γ, τ, hnt₁, hnt₂, ρ₁, ρ₂, hsize, hρ, hd => by
    rw [normalTermSim_lam_lam] at hd
    split_ifs at hd with hτ
    · subst hτ
      obtain ⟨σ₁, hty₁, hbody₁⟩ := normalTerm_wellTyped_lam_inv hnt₁
      obtain ⟨σ₂, hty₂, hbody₂⟩ := normalTerm_wellTyped_lam_inv hnt₂
      rw [hty₁] at hty₂
      have hσeq : σ₁ = σ₂ := (SimpleType.arrow_inj.mp hty₂).2
      subst hσeq
      subst hty₁
      have hev₁ : eval (hasType_subst hσ (NormalTerm.WellTyped.lam hbody₁).toTerm_hasType) ρ₁ =
          fun a₁ ↦ eval (hasType_subst hσ hbody₁.toTerm_hasType) (SemEnv.cons a₁ ρ₁) := by
        rw [eval_congr (by simp) (hasType_subst hσ (NormalTerm.WellTyped.lam hbody₁).toTerm_hasType)
          (HasType.lam (hasType_subst hσ hbody₁.toTerm_hasType)) ρ₁, eval_lam]
      have hev₂ : eval (hasType_subst hσ (NormalTerm.WellTyped.lam hbody₂).toTerm_hasType) ρ₂ =
          fun a₂ ↦ eval (hasType_subst hσ hbody₂.toTerm_hasType) (SemEnv.cons a₂ ρ₂) := by
        rw [eval_congr (by simp) (hasType_subst hσ (NormalTerm.WellTyped.lam hbody₂).toTerm_hasType)
          (HasType.lam (hasType_subst hσ hbody₂.toTerm_hasType)) ρ₂, eval_lam]
      rw [hev₁, hev₂]
      rw [NormalTerm.size_lam] at hsize
      exact fun a₁ a₂ ha ↦
        eval_normalTerm_subst_simAtLeastRel_aux hA hidem hR_refl hσ hd_pos n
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
    rcases headAtom_eq_of_sim_pos hA hh_pos with
      ⟨i, rfl, rfl⟩ | ⟨X, rfl, rfl⟩ | ⟨f, g, rfl, rfl, hfg⟩
    · obtain ⟨τs₁, δ₁, hlen₁, hty₁, hi₁, hargs₁⟩ := normalTerm_wellTyped_bvar_inv hnt₁
      obtain ⟨τs₂, δ₂, hlen₂, hty₂, hi₂, hargs₂⟩ := normalTerm_wellTyped_bvar_inv hnt₂
      rw [hty₁] at hty₂
      have hδ : δ₁ = δ₂ := SimpleType.base.inj hty₂
      subst hδ
      subst hty₁
      rw [hi₁] at hi₂
      obtain ⟨hτs, _⟩ := mkArrow_base_inj (Option.some.inj hi₂)
      subst hτs
      have hts₁ : List.Forall₂ (HasType sig Γ) (args₁.map NormalTerm.toTerm) τs₁ := by
        rw [List.forall₂_iff_get]
        refine ⟨by simp [hlen₁], fun k hk₁ _ ↦ ?_⟩
        simp only [List.get_eq_getElem, List.getElem_map]
        exact (hargs₁ k (by simpa using hk₁)).toTerm_hasType
      have hts₂ : List.Forall₂ (HasType sig Γ) (args₂.map NormalTerm.toTerm) τs₁ := by
        rw [List.forall₂_iff_get]
        refine ⟨by simp [hlen₂], fun k hk₁ _ ↦ ?_⟩
        simp only [List.get_eq_getElem, List.getElem_map]
        exact (hargs₂ k (by simpa using hk₁)).toTerm_hasType
      rw [eval_congr (by simp) (hasType_subst hσ hnt₁.toTerm_hasType)
            (hasType_subst hσ (HasType.apps (HasType.bvar hi₁) hts₁)) ρ₁,
          eval_congr (by simp) (hasType_subst hσ hnt₂.toTerm_hasType)
            (hasType_subst hσ (HasType.apps (HasType.bvar hi₁) hts₂)) ρ₂]
      refine eval_apps_simAtLeastRel hσ (HasType.bvar hi₁) (HasType.bvar hi₁) hts₁ hts₂ ?_ ?_
      · rw [eval_congr (by simp) (hasType_subst hσ (HasType.bvar hi₁)) (HasType.bvar hi₁) ρ₁,
            eval_congr (by simp) (hasType_subst hσ (HasType.bvar hi₁)) (HasType.bvar hi₁) ρ₂,
            eval_bvar, eval_bvar]
        exact hρ i (mkArrow τs₁ (.base δ₁)) hi₁
      · intro k hk₁ hk₂ hkτ
        have hk_a₁ : k < args₁.length := by simpa using hk₁
        have hk_a₂ : k < args₂.length := by simpa using hk₂
        rw [eval_congr (by simp) (hasType_subst hσ ((List.forall₂_iff_get.mp hts₁).2 k hk₁ hkτ))
              (hasType_subst hσ (hargs₁ k hk_a₁).toTerm_hasType) ρ₁,
            eval_congr (by simp) (hasType_subst hσ ((List.forall₂_iff_get.mp hts₂).2 k hk₂ hkτ))
              (hasType_subst hσ (hargs₂ k hk_a₂).toTerm_hasType) ρ₂]
        have hlt := size_lt_neutral_of_mem (List.getElem_mem hk_a₁)
        exact eval_normalTerm_subst_simAtLeastRel_aux hA hidem hR_refl hσ hd_pos n
          args₁[k] args₂[k] Γ (τs₁[k]'(hlen₁ ▸ hk_a₁))
          (hargs₁ k hk_a₁) (hargs₂ k hk_a₂) (by omega) hρ (hd_args k hk_a₁ hk_a₂)
    · obtain ⟨τs₁, δ₁, hlen₁, hty₁, hX₁, hargs₁⟩ := normalTerm_wellTyped_fvar_inv hnt₁
      obtain ⟨τs₂, δ₂, hlen₂, hty₂, hX₂, hargs₂⟩ := normalTerm_wellTyped_fvar_inv hnt₂
      rw [hty₁] at hty₂
      have hδ : δ₁ = δ₂ := SimpleType.base.inj hty₂
      subst hδ
      subst hty₁
      rw [hX₁] at hX₂
      obtain ⟨hτs, _⟩ := mkArrow_base_inj hX₂
      subst hτs
      have hts₁ : List.Forall₂ (HasType sig Γ) (args₁.map NormalTerm.toTerm) τs₁ := by
        rw [List.forall₂_iff_get]
        refine ⟨by simp [hlen₁], fun k hk₁ _ ↦ ?_⟩
        simp only [List.get_eq_getElem, List.getElem_map]
        exact (hargs₁ k (by simpa using hk₁)).toTerm_hasType
      have hts₂ : List.Forall₂ (HasType sig Γ) (args₂.map NormalTerm.toTerm) τs₁ := by
        rw [List.forall₂_iff_get]
        refine ⟨by simp [hlen₂], fun k hk₁ _ ↦ ?_⟩
        simp only [List.get_eq_getElem, List.getElem_map]
        exact (hargs₂ k (by simpa using hk₁)).toTerm_hasType
      have hhead_wt : HasType sig Γ (.fvar X) (mkArrow τs₁ (.base δ₁)) := hX₁ ▸ HasType.fvar
      rw [eval_congr (by simp) (hasType_subst hσ hnt₁.toTerm_hasType)
            (hasType_subst hσ (HasType.apps hhead_wt hts₁)) ρ₁,
          eval_congr (by simp) (hasType_subst hσ hnt₂.toTerm_hasType)
            (hasType_subst hσ (HasType.apps hhead_wt hts₂)) ρ₂]
      refine eval_apps_simAtLeastRel hσ hhead_wt hhead_wt hts₁ hts₂ ?_ ?_
      · have hσX : HasType sig [] (σ X) (mkArrow τs₁ (.base δ₁)) := hX₁ ▸ hσ X
        rw [eval_congr rfl (hasType_subst hσ hhead_wt) (HasType.weaken (Δ := Γ) hσX) ρ₁,
            eval_congr rfl (hasType_subst hσ hhead_wt) (HasType.weaken (Δ := Γ) hσX) ρ₂]
        exact eval_simAtLeastRel hidem hR_refl d (HasType.weaken (Δ := Γ) hσX) hρ
      · intro k hk₁ hk₂ hkτ
        have hk_a₁ : k < args₁.length := by simpa using hk₁
        have hk_a₂ : k < args₂.length := by simpa using hk₂
        rw [eval_congr (by simp) (hasType_subst hσ ((List.forall₂_iff_get.mp hts₁).2 k hk₁ hkτ))
              (hasType_subst hσ (hargs₁ k hk_a₁).toTerm_hasType) ρ₁,
            eval_congr (by simp) (hasType_subst hσ ((List.forall₂_iff_get.mp hts₂).2 k hk₂ hkτ))
              (hasType_subst hσ (hargs₂ k hk_a₂).toTerm_hasType) ρ₂]
        have hlt := size_lt_neutral_of_mem (List.getElem_mem hk_a₁)
        exact eval_normalTerm_subst_simAtLeastRel_aux hA hidem hR_refl hσ hd_pos n
          args₁[k] args₂[k] Γ (τs₁[k]'(hlen₁ ▸ hk_a₁))
          (hargs₁ k hk_a₁) (hargs₂ k hk_a₂) (by omega) hρ (hd_args k hk_a₁ hk_a₂)
    · obtain ⟨τs₁, δ₁, hlen₁, hty₁, hf₁, hargs₁⟩ := normalTerm_wellTyped_const_inv hnt₁
      obtain ⟨τs₂, δ₂, hlen₂, hty₂, hg₂, hargs₂⟩ := normalTerm_wellTyped_const_inv hnt₂
      rw [hty₁] at hty₂
      have hδ : δ₁ = δ₂ := SimpleType.base.inj hty₂
      subst hδ
      subst hty₁
      rw [hf₁, hg₂] at hfg
      obtain ⟨hτs, _⟩ := mkArrow_base_inj hfg
      subst hτs
      have hts₁ : List.Forall₂ (HasType sig Γ) (args₁.map NormalTerm.toTerm) τs₁ := by
        rw [List.forall₂_iff_get]
        refine ⟨by simp [hlen₁], fun k hk₁ _ ↦ ?_⟩
        simp only [List.get_eq_getElem, List.getElem_map]
        exact (hargs₁ k (by simpa using hk₁)).toTerm_hasType
      have hts₂ : List.Forall₂ (HasType sig Γ) (args₂.map NormalTerm.toTerm) τs₁ := by
        rw [List.forall₂_iff_get]
        refine ⟨by simp [hlen₂], fun k hk₁ _ ↦ ?_⟩
        simp only [List.get_eq_getElem, List.getElem_map]
        exact (hargs₂ k (by simpa using hk₁)).toTerm_hasType
      have hcf : HasType sig Γ (.const f) (mkArrow τs₁ (.base δ₁)) := hf₁ ▸ HasType.const
      have hcg : HasType sig Γ (.const g) (mkArrow τs₁ (.base δ₁)) := hg₂ ▸ HasType.const
      rw [eval_congr (by simp) (hasType_subst hσ hnt₁.toTerm_hasType)
            (hasType_subst hσ (HasType.apps hcf hts₁)) ρ₁,
          eval_congr (by simp) (hasType_subst hσ hnt₂.toTerm_hasType)
            (hasType_subst hσ (HasType.apps hcg hts₂)) ρ₂]
      refine eval_apps_simAtLeastRel hσ hcf hcg hts₁ hts₂ ?_ ?_
      · rw [eval_congr (by simp) (hasType_subst hσ hcf) hcf ρ₁,
            eval_congr (by simp) (hasType_subst hσ hcg) hcg ρ₂,
            eval_const_eq hf₁ hcf ρ₁, eval_const_eq hg₂ hcg ρ₂]
        exact (simAtLeastRel_reify_and_reflect hidem hR_refl d (mkArrow τs₁ (.base δ₁))).2
          _ _ (fun _ ↦ by
            simp only [normalTermSim_neutral_neutral, List.length_nil, ↓reduceIte,
              List.zipWith_nil_left, foldTNorm_nil, T.one_right]
            exact hd_head)
      · intro k hk₁ hk₂ hkτ
        have hk_a₁ : k < args₁.length := by simpa using hk₁
        have hk_a₂ : k < args₂.length := by simpa using hk₂
        rw [eval_congr (by simp) (hasType_subst hσ ((List.forall₂_iff_get.mp hts₁).2 k hk₁ hkτ))
              (hasType_subst hσ (hargs₁ k hk_a₁).toTerm_hasType) ρ₁,
            eval_congr (by simp) (hasType_subst hσ ((List.forall₂_iff_get.mp hts₂).2 k hk₂ hkτ))
              (hasType_subst hσ (hargs₂ k hk_a₂).toTerm_hasType) ρ₂]
        have hlt := size_lt_neutral_of_mem (List.getElem_mem hk_a₁)
        exact eval_normalTerm_subst_simAtLeastRel_aux hA hidem hR_refl hσ hd_pos n
          args₁[k] args₂[k] Γ (τs₁[k]'(hlen₁ ▸ hk_a₁))
          (hargs₁ k hk_a₁) (hargs₂ k hk_a₂) (by omega) hρ (hd_args k hk_a₁ hk_a₂)

private theorem eval_normalTerm_subst_simAtLeastRel [DecidableEq B]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A)
    {T : TNorm} (hidem : ∀ x : unitInterval, T x x = x) (hR_refl : ∀ h, R_A h h = 1)
    {σ : Subst B F V} (hσ : IsWellTypedSubst sig σ) {d : unitInterval} (hd_pos : 0 < d)
    (nt₁ nt₂ : NormalTerm B F V) (Γ : List (SimpleType B)) (τ : SimpleType B)
    (hnt₁ : NormalTerm.WellTyped sig Γ nt₁ τ)
    (hnt₂ : NormalTerm.WellTyped sig Γ nt₂ τ)
    {ρ₁ ρ₂ : SemEnv B F V Γ}
    (hρ : SimAtLeastEnv T R_A d Γ ρ₁ ρ₂)
    (hd : d ≤ normalTermSim T R_A nt₁ nt₂) :
    SimAtLeastRel T R_A d τ
      (eval (hasType_subst hσ hnt₁.toTerm_hasType) ρ₁)
      (eval (hasType_subst hσ hnt₂.toTerm_hasType) ρ₂) :=
  eval_normalTerm_subst_simAtLeastRel_aux hA hidem hR_refl hσ hd_pos nt₁.size
    nt₁ nt₂ Γ τ hnt₁ hnt₂ le_rfl hρ hd

/-- Sharp repair of Proposition 1(a) (`TR-DK-Fuzzy-hopu.tex`, lines 289–294):
when the T-norm `T` is idempotent and `R_A` is a proximity/similarity alphabet fuzzy relation,
applying any well-typed substitution `σ` can only preserve or increase similarity:
`R(t₁, t₂) ≤ R(t₁σ, t₂σ)` (strict inequality can occur when `σ` erases variables, as
witnessed by `prop1_idempotent_counterexample`). -/
theorem termSim_subst_le_of_idem [DecidableEq B] {sig : Signature B F V}
    {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A)
    (hR : IsProximityRel R_A) {T : TNorm} (hidem : ∀ x : unitInterval, T x x = x)
    {σ : Subst B F V} (hσ : IsWellTypedSubst sig σ)
    {Γ : List (SimpleType B)} {t₁ t₂ : Term B F V} {τ₁ τ₂ : SimpleType B}
    (ht₁ : HasType sig Γ t₁ τ₁) (ht₂ : HasType sig Γ t₂ τ₂) :
    termSim T R_A ht₁ ht₂ ≤ termSim T R_A (hasType_subst hσ ht₁) (hasType_subst hσ ht₂) := by
  by_cases hd0 : termSim T R_A ht₁ ht₂ = 0
  · rw [hd0]; exact bot_le
  · have hd_pos : 0 < termSim T R_A ht₁ ht₂ := lt_of_le_of_ne bot_le (Ne.symm hd0)
    have hnt₁ := etaLongBetaNorm_wellTyped ht₁
    have hnt₂ := etaLongBetaNorm_wellTyped ht₂
    have hτ : τ₁ = τ₂ := normalTermSim_pos_type_eq hA T hnt₁ hnt₂ hd_pos
    subst hτ
    have hid_env : SimAtLeastEnv T R_A (termSim T R_A ht₁ ht₂) Γ
        (idSemEnv B F V Γ) (idSemEnv B F V Γ) := by
      intro i σ' _
      exact (simAtLeastRel_reify_and_reflect hidem hR.refl _ σ').2 _ _ (fun _ ↦ by
        simp only [normalTermSim_neutral_neutral, List.length_nil, ↓reduceIte,
          List.zipWith_nil_left, foldTNorm_nil, T.one_right, hR.refl]
        exact le_top)
    have hev := eval_normalTerm_subst_simAtLeastRel hA hidem hR.refl hσ hd_pos
      (etaLongBetaNorm ht₁) (etaLongBetaNorm ht₂) Γ τ₁ hnt₁ hnt₂ hid_env le_rfl
    have hreify := (simAtLeastRel_reify_and_reflect hidem hR.refl _ τ₁).1 _ _ hev Γ.length
    have hs₁ := etaLongBetaNorm_subst_etaLongBetaNorm hσ ht₁
    have hs₂ := etaLongBetaNorm_subst_etaLongBetaNorm hσ ht₂
    change normalTermSim T R_A (etaLongBetaNorm ht₁) (etaLongBetaNorm ht₂) ≤
      normalTermSim T R_A (etaLongBetaNorm (hasType_subst hσ ht₁))
        (etaLongBetaNorm (hasType_subst hσ ht₂))
    rw [hs₁, hs₂]
    exact hreify

end Proposition1

end Papers.arxiv_2507_13208
