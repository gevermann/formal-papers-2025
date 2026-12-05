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

public import Papers.arxiv_2507_13208.NormalInst
public import Papers.arxiv_2507_13208.Unification

import Mathlib.Tactic

/-!
# Occurs-Check, Size Preservation, and Bound-Variable Context Obstructions

This module establishes three structural obstructions needed for the completeness of `varelimsu`
and `hopsu`:

1. **Size preservation under positive similarity** (`normalTermSim_pos_size_eq`): positively
   similar normal forms have equal structural size.
2. **Occurs-check impossibility** (`not_termSim_pos_of_flex_mem_rigid_fv`): an equation
   `F₀(x₁, ..., xₙ) ≃^? a(s₁, ..., sₘ)` with `F₀ ∈ fv(a(s₁, ..., sₘ))` cannot have positive
   similarity under any substitution.
3. **Rigid bound-variable context inclusion** (`mem_xs_of_flex_rigid_bvar_sim_pos`): if
   `F₀(x₁, ..., xₙ) ≃^? j(s₁, ..., sₘ)` has positive similarity under a substitution, then the
   bound variable `j` must belong to `{x₁, ..., xₙ}`.

It also provides free-variable containment under `etaLongBetaNorm` (`etaLongBetaNorm_fv_subset`).

## Main declarations

- `NormalTerm.fv_toTerm`, `etaLongBetaNorm_fv_subset`: normalization preserves free-variable
  containment.
- `normalTermSim_pos_size_eq`: positive similarity forces equal `NormalTerm.size`.
- `nipkowTerm_flex_norm_size`, `nipkowTerm_size_ge_of_mem_fv`: structural size bounds for
  substituted Nipkow terms containing `F₀`.
- `not_termSim_pos_of_flex_mem_rigid_fv`: occurs-check failure soundness for completeness.
- `mem_xs_of_flex_rigid_bvar_sim_pos`: bound-variable head membership in `xs` for `VE1`.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 3 (`\label{sect:sim:unif}`, lines 427–443, and `\label{thm:completeness:hopsu}`,
  line 757): `not_termSim_pos_of_flex_mem_rigid_fv`, `mem_xs_of_flex_rigid_bvar_sim_pos`.

## Formalization Notes

None in this module.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

/-! ### Free-Variable Containment Under `etaLongBetaNorm` -/

section FreeVarContainment

variable {B : Type u} {F : Type v} {V : Type w}

/-- Free variables of `nt.toTerm` coincide with `nt.fv`. -/
lemma NormalTerm.fv_toTerm [DecidableEq V] :
    ∀ nt : NormalTerm B F V, nt.toTerm.fv = nt.fv
  | .lam τ body => by
    have hlt : body.size < (NormalTerm.lam τ body).size := by simp
    simp [NormalTerm.fv_toTerm body]
  | .neutral h args => by
    have hfold : ∀ as : List (NormalTerm B F V),
        (∀ a ∈ as, a.size < 1 + (args.map NormalTerm.size).sum) →
        (as.map NormalTerm.toTerm).foldr (fun t acc ↦ t.fv ∪ acc) ∅ =
          as.foldr (fun a acc ↦ a.fv ∪ acc) ∅ := by
      intro as has
      induction as with
      | nil => rfl
      | cons a as iha =>
        have hlt_a := has a List.mem_cons_self
        simp only [List.map_cons, List.foldr_cons, NormalTerm.fv_toTerm a,
          iha (fun b hb ↦ has b (List.mem_cons_of_mem _ hb))]
    have hlt : ∀ a ∈ args, a.size < 1 + (args.map NormalTerm.size).sum :=
      fun _ ha ↦ size_lt_neutral_of_mem ha
    simp [NormalTerm.toTerm_neutral, NormalTerm.fv_neutral, Term.fv_apps, hfold args hlt]
termination_by nt => nt.size

private def FVSubSem [DecidableEq V] (S : Finset V) :
    (τ : SimpleType B) → Sem B F V τ → Prop
  | .base _, v => ∀ lvl, (v lvl).fv ⊆ S
  | .arrow τ₁ τ₂, f => ∀ a, FVSubSem S τ₁ a → FVSubSem S τ₂ (f a)

private lemma fvSubSem_reify_and_reflect [DecidableEq V] (S : Finset V) (τ : SimpleType B) :
    (∀ v, FVSubSem S τ v → ∀ lvl, (reify B F V τ v lvl).fv ⊆ S) ∧
    (∀ ne : ℕ → NormalTerm B F V, (∀ lvl, (ne lvl).fv ⊆ S) →
      FVSubSem S τ (reflect B F V τ ne)) := by
  induction τ with
  | base _ => exact ⟨fun _ h lvl ↦ h lvl, fun _ h lvl ↦ h lvl⟩
  | arrow τ₁ τ₂ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · intro f hf lvl
      rw [reify_arrow, NormalTerm.fv_lam]
      exact ih₂.1 _ (hf _ (ih₁.2 _ fun _ ↦ by simp)) (lvl + 1)
    · intro ne hne a ha
      refine ih₂.2 _ fun lvl ↦ ?_
      have hsub₁ : (ne lvl).fv ⊆ S := hne lvl
      have hsub₂ : (reify B F V τ₁ a lvl).fv ⊆ S := ih₁.1 a ha lvl
      cases hne_val : ne lvl with
      | lam _ _ =>
        simp only [NormalTerm.appendArg_lam]
        simpa [hne_val] using hsub₁
      | neutral h args =>
        simp only [NormalTerm.appendArg_neutral, NormalTerm.fv_neutral]
        intro X hX
        simp only [hne_val, NormalTerm.fv_neutral] at hsub₁
        simp only [Finset.mem_union] at hX
        rcases hX with hX | hX
        · exact hsub₁ (Finset.mem_union_left _ hX)
        · have hmem : ∀ as : List (NormalTerm B F V),
              X ∈ (as ++ [reify B F V τ₁ a lvl]).foldr (fun u acc ↦ u.fv ∪ acc) ∅ →
              X ∈ as.foldr (fun u acc ↦ u.fv ∪ acc) ∅ ∨
                X ∈ (reify B F V τ₁ a lvl).fv := by
            intro as hXm
            induction as with
            | nil => simpa using hXm
            | cons u as iha =>
              simp only [List.cons_append, List.foldr_cons, Finset.mem_union] at hXm ⊢
              rcases hXm with hXm | hXm
              · exact Or.inl (Or.inl hXm)
              · rcases iha hXm with hXm | hXm
                · exact Or.inl (Or.inr hXm)
                · exact Or.inr hXm
          rcases hmem args hX with hX | hX
          · exact hsub₁ (Finset.mem_union_right _ hX)
          · exact hsub₂ hX

private def FVSubEnv [DecidableEq V] (S : Finset V) (Γ : List (SimpleType B))
    (ρ : SemEnv B F V Γ) : Prop :=
  ∀ (i : ℕ) (σ : SimpleType B) (hi : Γ[i]? = some σ), FVSubSem S σ (ρ i σ hi)

private lemma fvSubEnv_cons [DecidableEq V] {S : Finset V} {Γ : List (SimpleType B)}
    {τ : SimpleType B} {v : Sem B F V τ} {ρ : SemEnv B F V Γ}
    (hv : FVSubSem S τ v) (hρ : FVSubEnv S Γ ρ) :
    FVSubEnv S (τ :: Γ) (SemEnv.cons v ρ)
  | 0, _, hi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact hv
  | i + 1, σ, hi => hρ i σ (by simpa using hi)

private lemma eval_fvSubSem [DecidableEq V] {sig : Signature B F V} {S : Finset V}
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) (ht_fv : t.fv ⊆ S)
    {ρ : SemEnv B F V Γ} (hρ : FVSubEnv S Γ ρ) :
    FVSubSem S τ (eval ht ρ) := by
  induction ht with
  | bvar hi =>
    rw [eval_bvar]
    exact hρ _ _ hi
  | @fvar _ X =>
    rw [eval_fvar]
    refine (fvSubSem_reify_and_reflect S (sig.varType X)).2 _ fun _ ↦ ?_
    simpa [Term.fv_fvar] using ht_fv
  | const =>
    rw [eval_const]
    exact (fvSubSem_reify_and_reflect S _).2 _ fun _ ↦ by simp
  | lam _ ih =>
    rw [eval_lam]
    exact fun _ ha ↦ ih (by simpa [Term.fv_lam] using ht_fv) (fvSubEnv_cons ha hρ)
  | @app _ t₁ t₂ _ _ h₁ h₂ ih₁ ih₂ =>
    rw [eval_app h₁ h₂]
    simp only [Term.fv_app, Finset.union_subset_iff] at ht_fv
    exact ih₁ ht_fv.1 hρ _ (ih₂ ht_fv.2 hρ)

/-- Normalization never introduces new free variables: `(etaLongBetaNorm ht).fv ⊆ t.fv`. -/
theorem etaLongBetaNorm_fv_subset [DecidableEq V] {sig : Signature B F V}
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) :
    (etaLongBetaNorm ht).fv ⊆ t.fv := by
  have hid : FVSubEnv t.fv Γ (idSemEnv B F V Γ) := fun _ _ _ ↦
    (fvSubSem_reify_and_reflect t.fv _).2 _ fun _ ↦ by simp
  exact (fvSubSem_reify_and_reflect t.fv τ).1 _
    (eval_fvSubSem ht Finset.Subset.rfl hid) Γ.length

end FreeVarContainment

/-! ### Size Equality Under Positive Similarity and Occurs-Check -/

section OccursCheck

variable {B : Type u} {F : Type v} {V : Type w}

/-- Positively similar normal forms have equal structural size. -/
theorem normalTermSim_pos_size_eq [DecidableEq B] {T : TNorm}
    {R_A : FuzzyRel (HeadAtom F V)} :
    ∀ (nt₁ nt₂ : NormalTerm B F V),
      0 < normalTermSim T R_A nt₁ nt₂ → nt₁.size = nt₂.size
  | .lam _ _, .neutral _ _, hpos => by simp at hpos
  | .neutral _ _, .lam _ _, hpos => by simp at hpos
  | .lam τ₁ body₁, .lam τ₂ body₂, hpos => by
    rw [normalTermSim_lam_lam] at hpos
    split_ifs at hpos with hτ
    · have hlt : body₁.size < (NormalTerm.lam τ₁ body₁).size := by simp
      simp [normalTermSim_pos_size_eq body₁ body₂ hpos]
    · exact absurd hpos (lt_irrefl 0)
  | .neutral h₁ args₁, .neutral h₂ args₂, hpos => by
    obtain ⟨hlen, _, hk_pos⟩ := neutral_sim_pos_parts hpos
    have hsum : (args₁.map NormalTerm.size).sum = (args₂.map NormalTerm.size).sum := by
      congr 1
      refine List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ ↦ ?_
      simp only [List.length_map] at hk₁ hk₂
      simp only [List.getElem_map]
      have hlt := size_lt_neutral_of_mem (List.getElem_mem hk₁)
      exact normalTermSim_pos_size_eq args₁[k] args₂[k] (hk_pos k hk₁ hk₂)
    simp [NormalTerm.size_neutral, hsum]
termination_by nt₁ => nt₁.size

/-- Structural size of `(NipkowTerm.flex F₀ xs • τ)↓` depends only on `F₀` and `τ`. -/
lemma nipkowTerm_flex_norm_size {sig : Signature B F V}
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    {Γ : List (SimpleType B)} {F₀ : V} {δ : B} {xs : List ℕ}
    (hwt : NipkowTerm.WellTyped sig Γ (.flex F₀ xs) (.base δ)) :
    (etaLongBetaNorm (hasType_subst hτ hwt.toTerm_hasType)).size =
      (NormalTerm.stripLams (sig.varType F₀).argTypes.length (etaLongBetaNorm (hτ F₀))).size := by
  cases hwt with
  | @flex _ _ τs _ _ hF hlen hxs =>
    have hτs : τs = (sig.varType F₀).argTypes := by
      rw [hF, SimpleType.argTypes_mkArrow, SimpleType.argTypes_base, List.append_nil]
    have hnorm := etaLongBetaNorm_subst_flex hτ hF hlen hxs
      (NipkowTerm.WellTyped.flex hF hlen hxs)
    have hcongr := etaLongBetaNorm_irrel (hasType_subst hτ (NipkowTerm.WellTyped.flex hF hlen
      hxs).toTerm_hasType) (hasType_subst hτ (NipkowTerm.WellTyped.flex hF hlen hxs).toTerm_hasType)
    rw [hnorm, NormalTerm.size_instBVar, hτs]

private lemma mem_foldr_fv_iff [DecidableEq V] (args : List (NipkowTerm B F V)) (X : V) :
    X ∈ args.foldr (fun a acc ↦ a.toTerm.fv ∪ acc) ∅ ↔
      ∃ (k : ℕ) (hk : k < args.length), X ∈ args[k].toTerm.fv := by
  induction args with
  | nil => simp
  | cons a args ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.length_cons]
    constructor
    · rintro (h | ⟨k, hk, hmem⟩)
      · exact ⟨0, Nat.zero_lt_succ _, h⟩
      · exact ⟨k + 1, Nat.succ_lt_succ hk, hmem⟩
    · rintro ⟨k, hk, hmem⟩
      cases k with
      | zero => exact Or.inl hmem
      | succ k => exact Or.inr ⟨k, Nat.succ_lt_succ_iff.mp hk, hmem⟩

/-- Structural size of `(t • τ)↓` is at least the stripped normal size of `τ F₀` whenever
`F₀ ∈ t.toTerm.fv`, and strictly larger when `t` is a `.lam` or `.rigid` Nipkow term. -/
theorem nipkowTerm_size_ge_of_mem_fv [DecidableEq V] {sig : Signature B F V}
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ) (F₀ : V) :
    ∀ {Γ : List (SimpleType B)} {t : NipkowTerm B F V} {σ : SimpleType B}
      (ht : NipkowTerm.WellTyped sig Γ t σ),
      F₀ ∈ t.toTerm.fv →
      (NormalTerm.stripLams (sig.varType F₀).argTypes.length (etaLongBetaNorm (hτ F₀))).size ≤
        (etaLongBetaNorm (hasType_subst hτ ht.toTerm_hasType)).size ∧
      ((∀ X xs, t ≠ .flex X xs) →
        (NormalTerm.stripLams (sig.varType F₀).argTypes.length (etaLongBetaNorm (hτ F₀))).size <
          (etaLongBetaNorm (hasType_subst hτ ht.toTerm_hasType)).size)
  | _, .lam _ _, _, .lam hbody, hmem => by
    simp only [nipkowTerm_toTerm_fv_lam] at hmem
    obtain ⟨hle, _⟩ := nipkowTerm_size_ge_of_mem_fv hτ F₀ hbody hmem
    have hnorm :
        etaLongBetaNorm (hasType_subst hτ (NipkowTerm.WellTyped.lam hbody).toTerm_hasType) =
        .lam _ (etaLongBetaNorm (hasType_subst hτ hbody.toTerm_hasType)) :=
      (etaLongBetaNorm_congr_term (by simp) _
        (hasType_subst hτ (HasType.lam hbody.toTerm_hasType))).trans
        (etaLongBetaNorm_subst_lam hτ hbody.toTerm_hasType)
    rw [hnorm, NormalTerm.size_lam]
    exact ⟨by omega, fun _ ↦ by omega⟩
  | Γ, .rigid h args, _, .rigid (τs := τs) (δ := δ) hr hh hlen hargs, hmem => by
    simp only [nipkowTerm_toTerm_fv_rigid, headAtom_fv_eq_empty_of_isRigid hr,
      Finset.empty_union, mem_foldr_fv_iff] at hmem
    obtain ⟨k, hk, hmem_k⟩ := hmem
    obtain ⟨hle_k, _⟩ := nipkowTerm_size_ge_of_mem_fv hτ F₀ (hargs k hk) hmem_k
    have hts : List.Forall₂ (HasType sig Γ) (args.map NipkowTerm.toTerm) τs := by
      rw [List.forall₂_iff_get]
      refine ⟨by simp [hlen], fun j hj _ ↦ ?_⟩
      simp only [List.get_eq_getElem, List.getElem_map]
      exact (hargs j (by simpa using hj)).toTerm_hasType
    have hlt_neutral : ∀ args' : List (NormalTerm B F V),
        args'.length = args.length →
        (∀ (j : ℕ) (hj₁ : j < args.length) (hj₂ : j < args'.length),
          args'[j] = etaLongBetaNorm (hasType_subst hτ (hargs j hj₁).toTerm_hasType)) →
        (NormalTerm.stripLams (sig.varType F₀).argTypes.length
          (etaLongBetaNorm (hτ F₀))).size < (NormalTerm.neutral h args').size := by
      intro args' hlen' hget'
      have hk' : k < args'.length := by omega
      have heq_k := hget' k hk hk'
      have hle_sum := List.le_sum_of_mem
        (List.mem_map_of_mem (f := NormalTerm.size) (List.getElem_mem hk'))
      rw [NormalTerm.size_neutral]
      rw [heq_k] at hle_sum
      omega
    cases h with
    | fvar _ => exact False.elim hr
    | const c =>
      have hc : sig.constType c = mkArrow τs (.base δ) := hh
      obtain ⟨args', heq, hrel⟩ := etaLongBetaNorm_subst_const_apps hτ hc hts
      have hirrel :
          etaLongBetaNorm (hasType_subst hτ
            (NipkowTerm.WellTyped.rigid hr hh hlen hargs).toTerm_hasType) =
          etaLongBetaNorm (hasType_subst hτ (HasType.apps (hc ▸ HasType.const) hts)) :=
        etaLongBetaNorm_congr_term (by simp) _ _
      rw [hirrel, heq]
      have hlen' : args'.length = args.length := by simpa using hrel.length_eq.symm
      have hstrict := hlt_neutral args' hlen' fun j hj₁ hj₂ ↦ by
        obtain ⟨τj, htj, heq_j⟩ := (List.forall₂_iff_get.mp hrel).2 j (by simpa using hj₁) hj₂
        simp only [List.get_eq_getElem, List.getElem_map] at htj heq_j
        have hτj := htj.unique (hargs j hj₁).toTerm_hasType
        subst hτj
        exact heq_j.trans (etaLongBetaNorm_irrel _ _)
      exact ⟨Nat.le_of_lt hstrict, fun _ ↦ hstrict⟩
    | bvar i =>
      have hi : Γ[i]? = some (mkArrow τs (.base δ)) := hh
      obtain ⟨args', heq, hrel⟩ := etaLongBetaNorm_subst_bvar_apps hτ hi hts
      have hirrel :
          etaLongBetaNorm (hasType_subst hτ
            (NipkowTerm.WellTyped.rigid hr hh hlen hargs).toTerm_hasType) =
          etaLongBetaNorm (hasType_subst hτ (HasType.apps (HasType.bvar hi) hts)) :=
        etaLongBetaNorm_congr_term (by simp) _ _
      rw [hirrel, heq]
      have hlen' : args'.length = args.length := by simpa using hrel.length_eq.symm
      have hstrict := hlt_neutral args' hlen' fun j hj₁ hj₂ ↦ by
        obtain ⟨τj, htj, heq_j⟩ := (List.forall₂_iff_get.mp hrel).2 j (by simpa using hj₁) hj₂
        simp only [List.get_eq_getElem, List.getElem_map] at htj heq_j
        have hτj := htj.unique (hargs j hj₁).toTerm_hasType
        subst hτj
        exact heq_j.trans (etaLongBetaNorm_irrel _ _)
      exact ⟨Nat.le_of_lt hstrict, fun _ ↦ hstrict⟩
  | _, .flex X xs, _, .flex hX hlen hxs, hmem => by
    simp only [nipkowTerm_toTerm_fv_flex, Finset.mem_singleton] at hmem
    subst hmem
    have hsz := nipkowTerm_flex_norm_size hτ (NipkowTerm.WellTyped.flex hX hlen hxs)
    refine ⟨by omega, fun hne ↦ absurd rfl (hne F₀ xs)⟩

/-- **Occurs-check failure soundness**: if `eq.lhs = .flex F₀ xs`, `eq.rhs = .rigid a ss`, and
`F₀ ∈ eq.rhs.toTerm.fv`, then no substitution can assign `eq` positive similarity. -/
theorem not_termSim_pos_of_flex_mem_rigid_fv [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    (eq : PatternUnifEq sig) {F₀ : V} {xs : List ℕ}
    {a : HeadAtom F V} {ss : List (NipkowTerm B F V)}
    (hlhs : eq.lhs = .flex F₀ xs) (hrhs : eq.rhs = .rigid a ss)
    (hmem : F₀ ∈ eq.rhs.toTerm.fv)
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ) :
    ¬ 0 < termSim T R_A (hasType_subst hτ eq.lhs_wt.toTerm_hasType)
      (hasType_subst hτ eq.rhs_wt.toTerm_hasType) := by
  intro hpos
  have hwt_l : NipkowTerm.WellTyped sig eq.ctx (.flex F₀ xs) eq.ty := hlhs ▸ eq.lhs_wt
  have hwt_r : NipkowTerm.WellTyped sig eq.ctx (.rigid a ss) eq.ty := hrhs ▸ eq.rhs_wt
  have hmem' : F₀ ∈ (NipkowTerm.rigid a ss : NipkowTerm B F V).toTerm.fv := hrhs ▸ hmem
  generalize hty : eq.ty = σ at hwt_l hwt_r
  cases hwt_l with
  | @flex _ _ τs δ₀ _ hF₀ hlen_xs hxs =>
    have hwt_r' : NipkowTerm.WellTyped sig eq.ctx (.rigid a ss) (.base δ₀) := hty ▸ hwt_r
    have hsz_l := nipkowTerm_flex_norm_size hτ (NipkowTerm.WellTyped.flex hF₀ hlen_xs hxs)
    have hsz_r := (nipkowTerm_size_ge_of_mem_fv hτ F₀ hwt_r' hmem').2 (fun _ _ h ↦ by cases h)
    have hsz_eq := normalTermSim_pos_size_eq
      (etaLongBetaNorm (hasType_subst hτ eq.lhs_wt.toTerm_hasType))
      (etaLongBetaNorm (hasType_subst hτ eq.rhs_wt.toTerm_hasType)) hpos
    have hcongr_cast : ∀ {σ₁ σ₂ : SimpleType B} {t₁ t₂ : Term B F V},
        t₁ = t₂ → σ₁ = σ₂ → (h₁ : HasType sig eq.ctx t₁ σ₁) →
        (h₂ : HasType sig eq.ctx t₂ σ₂) →
        etaLongBetaNorm h₁ = etaLongBetaNorm h₂ := by
      intro σ₁ σ₂ t₁ t₂ ht hσ h₁ h₂
      subst ht hσ
      exact etaLongBetaNorm_irrel h₁ h₂
    have hL_irrel :
        etaLongBetaNorm (hasType_subst hτ eq.lhs_wt.toTerm_hasType) =
        etaLongBetaNorm
          (hasType_subst hτ (NipkowTerm.WellTyped.flex hF₀ hlen_xs hxs).toTerm_hasType) :=
      hcongr_cast (by rw [hlhs]) hty _ _
    have hR_irrel :
        etaLongBetaNorm (hasType_subst hτ eq.rhs_wt.toTerm_hasType) =
        etaLongBetaNorm (hasType_subst hτ hwt_r'.toTerm_hasType) :=
      hcongr_cast (by rw [hrhs]) hty _ _
    rw [hL_irrel, hR_irrel] at hsz_eq
    omega

/-- If `F₀(xs) ≃^? bvar j (ss)` has positive similarity under substitution `τ` and an alphabet
fuzzy relation `R_A`, then `j ∈ xs`. -/
theorem mem_xs_of_flex_rigid_bvar_sim_pos [DecidableEq B] {sig : Signature B F V}
    {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A) (T : TNorm)
    {Γ : List (SimpleType B)} {F₀ : V} {xs : List ℕ} {τs : List (SimpleType B)} {δ : B}
    (hF₀ : sig.varType F₀ = mkArrow τs (.base δ))
    (hlen_xs : xs.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (τs[k]'(hlen_xs ▸ hk)))
    (hwt_l : NipkowTerm.WellTyped sig Γ (.flex F₀ xs) (.base δ))
    {j : ℕ} {ss : List (NipkowTerm B F V)}
    {σs : List (SimpleType B)}
    (hj : Γ[j]? = some (mkArrow σs (.base δ)))
    (hlen_ss : ss.length = σs.length)
    (hss : ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig Γ (σs[k]'(hlen_ss ▸ hk)))
    (hwt_r : NipkowTerm.WellTyped sig Γ (.rigid (.bvar j) ss) (.base δ))
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    (hpos : 0 < termSim T R_A (hasType_subst hτ hwt_l.toTerm_hasType)
      (hasType_subst hτ hwt_r.toTerm_hasType)) :
    j ∈ xs := by
  have hnt : NormalTerm.WellTyped sig [] (etaLongBetaNorm (hτ F₀)) (mkArrow τs (.base δ)) :=
    hF₀ ▸ etaLongBetaNorm_wellTyped (hτ F₀)
  have hbody_wt : NormalTerm.WellTyped sig τs.reverse
      (NormalTerm.stripLams τs.length (etaLongBetaNorm (hτ F₀))) (.base δ) := by
    simpa using hnt.stripLams
  have hL : etaLongBetaNorm (hasType_subst hτ hwt_l.toTerm_hasType) =
      (NormalTerm.stripLams τs.length (etaLongBetaNorm (hτ F₀))).instBVar xs :=
    etaLongBetaNorm_subst_flex hτ hF₀ hlen_xs hxs hwt_l
  have hts : List.Forall₂ (HasType sig Γ) (ss.map NipkowTerm.toTerm) σs := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hlen_ss], fun k hk _ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact (hss k (by simpa using hk)).toTerm_hasType
  obtain ⟨args', hR_apps, _⟩ := etaLongBetaNorm_subst_bvar_apps hτ hj hts
  have hR : etaLongBetaNorm (hasType_subst hτ hwt_r.toTerm_hasType) = .neutral (.bvar j) args' :=
    (etaLongBetaNorm_congr_term (by simp) _ _).trans hR_apps
  have hpos' : 0 < normalTermSim T R_A
      ((NormalTerm.stripLams τs.length (etaLongBetaNorm (hτ F₀))).instBVar xs)
      (.neutral (.bvar j) args') := by
    change 0 < normalTermSim T R_A
      (etaLongBetaNorm (hasType_subst hτ hwt_l.toTerm_hasType))
      (etaLongBetaNorm (hasType_subst hτ hwt_r.toTerm_hasType)) at hpos
    rwa [hL, hR] at hpos
  generalize NormalTerm.stripLams τs.length (etaLongBetaNorm (hτ F₀)) = body
    at hbody_wt hpos'
  cases hbody_wt with
  | @neutral _ ha _ _ _ hh _ _ =>
    cases ha with
    | const c =>
      rw [NormalTerm.instBVar_neutral_const] at hpos'
      obtain ⟨_, hh_pos, _⟩ := neutral_sim_pos_parts hpos'
      rw [hA.const_bvar] at hh_pos
      exact absurd hh_pos (lt_irrefl 0)
    | fvar X =>
      rw [NormalTerm.instBVar_neutral_fvar] at hpos'
      obtain ⟨_, hh_pos, _⟩ := neutral_sim_pos_parts hpos'
      rw [hA.fvar_bvar] at hh_pos
      exact absurd hh_pos (lt_irrefl 0)
    | bvar i =>
      rw [NormalTerm.instBVar_neutral_bvar] at hpos'
      obtain ⟨_, hh_pos, _⟩ := neutral_sim_pos_parts hpos'
      have hij : NipkowTerm.instIdx xs i = j := by
        by_contra hne
        rw [hA.bvar_ne _ _ hne] at hh_pos
        exact lt_irrefl 0 hh_pos
      rw [HeadAtom.hasType_bvar] at hh
      have hi_lt : i < xs.length := by
        by_contra hge
        have hlen_rev : τs.reverse.length ≤ i := by simpa [hlen_xs] using Nat.not_lt.mp hge
        rw [List.getElem?_eq_none hlen_rev] at hh
        cases hh
      rw [instIdx_lt xs i hi_lt] at hij
      subst hij
      exact List.getElem_mem (by omega)

end OccursCheck

end Papers.arxiv_2507_13208
