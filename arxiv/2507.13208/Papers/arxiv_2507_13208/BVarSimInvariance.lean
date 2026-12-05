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

public import Papers.arxiv_2507_13208.AbstractBVar

import Mathlib.Tactic

/-!
# Bound-Variable Similarity Invariance and Context Restriction

This module proves injectivity of `NormalTerm.instBVar` (`NormalTerm.instBVar_inj_of_nodup`),
similarity invariance under duplicate-free bound-variable instantiation
(`normalTermSim_instBVar_eq_of_nodup`), bound-variable context restrictions forced by positive
similarity (`normalTerm_bVarInSubset_commonPosVars_of_sim_pos`,
`normalTerm_bVarInSubset_commonBoundVars_of_sim_pos`), and typing inversion for `projFlexTerm`
(`projFlexTerm_wellTyped_inv`).

## Main declarations

- `NormalTerm.instBVar_inj_of_nodup`: injectivity of `NormalTerm.instBVar xs` on well-typed
  normal forms in `Δ.reverse` when `xs.Nodup` and `xs.length = Δ.length`.
- `normalTermSim_lams`, `normalTermSim_instBVar_eq_of_nodup`: `normalTermSim` commutes with
  `NormalTerm.lams` and `NormalTerm.instBVar xs` for duplicate-free `xs`.
- `normalTerm_bVarInSubset_right_of_instBVar_sim_pos`,
  `normalTerm_bVarInSubset_commonPosVars_of_sim_pos`,
  `normalTerm_bVarInSubset_commonBoundVars_of_sim_pos`: context restrictions for `VE1`, `SV`, and
  `VE2`.
- `projFlexTerm_wellTyped_inv`: typing inversion for `projFlexTerm`.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 3 (`\label{lem:completeness:stepsu}`, lines 641–647, 703–710): bound-variable
  context restriction and similarity invariance for `SV`, `VE1`, and `VE2`.

## Formalization Notes

None in this module.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

section BVarSimInvariance

variable {B : Type u} {F : Type v} {V : Type w}

private def instHeadBVar (xs : List ℕ) : HeadAtom F V → HeadAtom F V
  | .bvar i => .bvar (NipkowTerm.instIdx xs i)
  | .fvar X => .fvar X
  | .const c => .const c

private lemma normalTerm_instBVar_neutral_eq (xs : List ℕ) (ha : HeadAtom F V)
    (args : List (NormalTerm B F V)) :
    NormalTerm.instBVar xs (.neutral ha args) =
      .neutral (instHeadBVar xs ha) (args.map (NormalTerm.instBVar xs)) := by
  cases ha <;> simp [instHeadBVar]

private lemma nodup_map_add_one_snoc_zero {xs : List ℕ} (hxs : xs.Nodup) :
    (xs.map (· + 1) ++ [0]).Nodup := by
  rw [List.nodup_append]
  refine ⟨hxs.map (fun _ _ h ↦ Nat.succ.inj h), List.nodup_singleton 0, ?_⟩
  intro a ha b hb
  simp only [List.mem_map] at ha
  simp only [List.mem_singleton] at hb
  obtain ⟨_, _, rfl⟩ := ha
  omega

/-- Injectivity of `NormalTerm.instBVar xs` on well-typed normal forms in `Δ.reverse` when
`xs.Nodup` and `xs.length = Δ.length`. -/
lemma NormalTerm.instBVar_inj_of_nodup {sig : Signature B F V}
    {Δ : List (SimpleType B)} {xs : List ℕ}
    (hxs : xs.Nodup) (hlen : xs.length = Δ.length)
    {nt₁ nt₂ : NormalTerm B F V} {τ₁ τ₂ : SimpleType B}
    (hwt₁ : NormalTerm.WellTyped sig Δ.reverse nt₁ τ₁)
    (hwt₂ : NormalTerm.WellTyped sig Δ.reverse nt₂ τ₂)
    (heq : nt₁.instBVar xs = nt₂.instBVar xs) :
    nt₁ = nt₂ := by
  generalize hE : Δ.reverse = E at hwt₁
  induction hwt₁ generalizing Δ xs nt₂ τ₂ with
  | @lam E τ₁' τ₂' b₁ hb₁ ih =>
    subst hE
    cases hwt₂ with
    | @neutral _ h₂ _ _ _ _ _ _ =>
      cases h₂ <;> simp [NormalTerm.instBVar_neutral] at heq
    | @lam _ _ _ b₂ hb₂ =>
      simp only [NormalTerm.instBVar_lam, NormalTerm.lam.injEq] at heq
      rcases heq with ⟨rfl, heq_b⟩
      have ih_b := ih (Δ := Δ ++ [τ₁']) (nodup_map_add_one_snoc_zero hxs) (by simp [hlen])
        (by simpa using hb₂) heq_b (by simp)
      exact congrArg (NormalTerm.lam τ₁') ih_b
  | @neutral E h₁ τs₁ δ₁ args₁ hh₁ hlen₁ hargs₁ ih =>
    subst hE
    cases hwt₂ with
    | lam _ =>
      cases h₁ <;> simp at heq
    | @neutral _ h₂ τs₂ δ₂ args₂ hh₂ hlen₂ hargs₂ =>
      rw [normalTerm_instBVar_neutral_eq, normalTerm_instBVar_neutral_eq,
        NormalTerm.neutral.injEq] at heq
      have hargs_eq : args₁ = args₂ := by
        have heq_args := heq.2
        have hlen_a : args₁.length = args₂.length := by
          have h := congrArg List.length heq_args
          simpa using h
        refine List.ext_getElem hlen_a fun k hk₁ hk₂ ↦ ?_
        have hk_map := congrArg (fun l ↦ l[k]?) heq_args
        rw [List.getElem?_eq_getElem (by simp only [List.length_map]; exact hk₁),
          List.getElem?_eq_getElem (by simp only [List.length_map]; exact hk₂),
          Option.some.injEq, List.getElem_map, List.getElem_map] at hk_map
        exact ih k hk₁ hxs hlen (hargs₂ k hk₂) hk_map rfl
      have hhead : h₁ = h₂ := by
        have h12 := heq.1
        cases h₁ with
        | const c₁ =>
          cases h₂ with
          | const c₂ => simpa [instHeadBVar] using h12
          | fvar _ | bvar _ => simp [instHeadBVar] at h12
        | fvar X₁ =>
          cases h₂ with
          | fvar X₂ => simpa [instHeadBVar] using h12
          | const _ | bvar _ => simp [instHeadBVar] at h12
        | bvar i₁ =>
          cases h₂ with
          | const _ | fvar _ => simp [instHeadBVar] at h12
          | bvar i₂ =>
            simp only [instHeadBVar, HeadAtom.bvar.injEq] at h12
            rw [HeadAtom.hasType_bvar] at hh₁ hh₂
            have hi₁ : i₁ < xs.length := by
              by_contra hge
              rw [List.getElem?_eq_none (by simp only [List.length_reverse]; omega)] at hh₁
              cases hh₁
            have hi₂ : i₂ < xs.length := by
              by_contra hge
              rw [List.getElem?_eq_none (by simp only [List.length_reverse]; omega)] at hh₂
              cases hh₂
            rw [instIdx_lt xs i₁ hi₁, instIdx_lt xs i₂ hi₂] at h12
            have hpos := (List.Nodup.getElem_inj_iff hxs).mp h12
            have hi_eq : i₁ = i₂ := by omega
            rw [hi_eq]
      rw [hhead, hargs_eq]

/-- Iterated `NormalTerm.lams` commutes with `normalTermSim`. -/
@[simp]
lemma normalTermSim_lams [DecidableEq B] (T : TNorm) (R_A : FuzzyRel (HeadAtom F V)) :
    ∀ (Δ : List (SimpleType B)) (nt₁ nt₂ : NormalTerm B F V),
      normalTermSim T R_A (NormalTerm.lams Δ nt₁) (NormalTerm.lams Δ nt₂) =
        normalTermSim T R_A nt₁ nt₂
  | [], _, _ => by simp
  | τ :: Δ, nt₁, nt₂ => by
    simp only [NormalTerm.lams_cons, normalTermSim_lam_lam, ↓reduceIte]
    exact normalTermSim_lams T R_A Δ nt₁ nt₂

/-- Invariance of `normalTermSim` under `NormalTerm.instBVar` when `xs` is duplicate-free and
both normal forms are well-typed in `Δ.reverse`. -/
theorem normalTermSim_instBVar_eq_of_nodup [DecidableEq B] {sig : Signature B F V}
    (T : TNorm) {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsProximityRel R_A)
    {Δ : List (SimpleType B)} {xs : List ℕ}
    (hxs : xs.Nodup) (hlen : xs.length = Δ.length)
    {nt₁ nt₂ : NormalTerm B F V} {τ₁ τ₂ : SimpleType B}
    (hwt₁ : NormalTerm.WellTyped sig Δ.reverse nt₁ τ₁)
    (hwt₂ : NormalTerm.WellTyped sig Δ.reverse nt₂ τ₂) :
    normalTermSim T R_A (nt₁.instBVar xs) (nt₂.instBVar xs) = normalTermSim T R_A nt₁ nt₂ := by
  generalize hE : Δ.reverse = E at hwt₁
  induction hwt₁ generalizing Δ xs nt₂ τ₂ with
  | @lam E σ₁ _ b₁ hb₁ ih =>
    subst hE
    cases hwt₂ with
    | neutral _ _ _ =>
      rw [NormalTerm.instBVar_lam, normalTerm_instBVar_neutral_eq,
        normalTermSim_lam_neutral, normalTermSim_lam_neutral]
    | @lam _ σ₂ _ b₂ hb₂ =>
      simp only [NormalTerm.instBVar_lam, normalTermSim_lam_lam]
      by_cases hσ : σ₁ = σ₂
      · subst hσ
        simp only [↓reduceIte]
        exact ih (Δ := Δ ++ [σ₁]) (nodup_map_add_one_snoc_zero hxs) (by simp [hlen])
          (by simpa using hb₂) (by simp)
      · simp only [hσ, ↓reduceIte]
  | @neutral E h₁ τs₁ δ₁ args₁ hh₁ hlen₁ hargs₁ ih =>
    subst hE
    cases hwt₂ with
    | lam _ =>
      rw [normalTerm_instBVar_neutral_eq, NormalTerm.instBVar_lam,
        normalTermSim_neutral_lam, normalTermSim_neutral_lam]
    | @neutral _ h₂ τs₂ δ₂ args₂ hh₂ hlen₂ hargs₂ =>
      rw [normalTerm_instBVar_neutral_eq, normalTerm_instBVar_neutral_eq,
        normalTermSim_neutral_neutral, normalTermSim_neutral_neutral]
      simp only [List.length_map]
      by_cases hlen_a : args₁.length = args₂.length
      · simp only [hlen_a, ↓reduceIte]
        have hhead : R_A (instHeadBVar xs h₁) (instHeadBVar xs h₂) = R_A h₁ h₂ := by
          cases h₁ with
          | const c₁ =>
            cases h₂ with
            | const c₂ => rfl
            | fvar X₂ => rfl
            | bvar i₂ => simp [instHeadBVar, hA.const_bvar]
          | fvar X₁ =>
            cases h₂ with
            | const c₂ => rfl
            | fvar X₂ => rfl
            | bvar i₂ => simp [instHeadBVar, hA.fvar_bvar]
          | bvar i₁ =>
            cases h₂ with
            | const c₂ => simp [instHeadBVar, hA.bvar_const]
            | fvar X₂ => simp [instHeadBVar, hA.bvar_fvar]
            | bvar i₂ =>
              rw [HeadAtom.hasType_bvar] at hh₁ hh₂
              have hi₁ : i₁ < xs.length := by
                by_contra hge
                rw [List.getElem?_eq_none (by simp only [List.length_reverse]; omega)] at hh₁
                cases hh₁
              have hi₂ : i₂ < xs.length := by
                by_contra hge
                rw [List.getElem?_eq_none (by simp only [List.length_reverse]; omega)] at hh₂
                cases hh₂
              simp only [instHeadBVar, instIdx_lt xs i₁ hi₁, instIdx_lt xs i₂ hi₂]
              by_cases hij : i₁ = i₂
              · subst hij
                simp [hR.refl]
              · have hne : xs[xs.length - 1 - i₁] ≠ xs[xs.length - 1 - i₂] := by
                  intro heq
                  have hpos := (List.Nodup.getElem_inj_iff hxs).mp heq
                  omega
                rw [hA.bvar_ne _ _ hij, hA.bvar_ne _ _ hne]
        have hzip :
            List.zipWith (normalTermSim T R_A)
              (args₁.map (NormalTerm.instBVar xs)) (args₂.map (NormalTerm.instBVar xs)) =
            List.zipWith (normalTermSim T R_A) args₁ args₂ := by
          refine List.ext_getElem (by simp [hlen_a]) fun k hk₁ hk₂ ↦ ?_
          have hk_args₁ : k < args₁.length := by simp [hlen_a] at hk₁; omega
          have hk_args₂ : k < args₂.length := by omega
          simp only [List.getElem_zipWith, List.getElem_map]
          exact ih k hk_args₁ hxs hlen (hargs₂ k hk_args₂) rfl
        rw [hhead, hzip]
      · simp only [hlen_a, ↓reduceIte]

private lemma normalTerm_bVarInSubset_instBVar_gen {sig : Signature B F V}
    {inner τs : List (SimpleType B)} {xs : List ℕ} (hlen_xs : xs.length = τs.length)
    {nt : NormalTerm B F V} {τ : SimpleType B}
    (hwt : NormalTerm.WellTyped sig (inner ++ τs.reverse) nt τ) :
    NormalTerm.BVarInSubset xs inner.length
      (nt.instBVar (xs.map (· + inner.length) ++ (List.range inner.length).reverse)) := by
  generalize hE : inner ++ τs.reverse = E at hwt
  induction hwt generalizing inner with
  | @lam E τ₁ _ body _ ih =>
    subst hE
    simp only [NormalTerm.instBVar_lam, map_add_one_append_reverse_range,
      NormalTerm.bVarInSubset_lam]
    exact ih (inner := τ₁ :: inner) rfl
  | @neutral E ha _ _ args hh _ _ ih =>
    subst hE
    cases ha with
    | const c =>
      simp only [NormalTerm.instBVar_neutral_const, NormalTerm.bVarInSubset_neutral_const]
      intro a ha_mem
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
      exact ih k hk rfl
    | fvar X =>
      simp only [NormalTerm.instBVar_neutral_fvar, NormalTerm.bVarInSubset_neutral_fvar]
      intro a ha_mem
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
      exact ih k hk rfl
    | bvar i =>
      simp only [NormalTerm.instBVar_neutral_bvar, NormalTerm.bVarInSubset_neutral_bvar]
      rw [HeadAtom.hasType_bvar] at hh
      have hi_lt : i < inner.length + xs.length := by
        by_contra hge
        have hlen_ctx : (inner ++ τs.reverse).length ≤ i := by
          simp only [List.length_append, List.length_reverse]
          omega
        rw [List.getElem?_eq_none hlen_ctx] at hh
        cases hh
      refine ⟨?_, ?_⟩
      · by_cases hi : i < inner.length
        · left
          rw [instIdx_shift_of_lt xs inner.length i hi]
          exact hi
        · right
          have hk : xs.length - 1 - (i - inner.length) < xs.length := by omega
          have hi_eq : i = inner.length + (i - inner.length) := by omega
          rw [hi_eq, instIdx_shift_of_ge_lt xs inner.length (i - inner.length) (by omega)]
          have hsub : xs[xs.length - 1 - (i - inner.length)] + inner.length - inner.length =
              xs[xs.length - 1 - (i - inner.length)] := by omega
          rw [hsub]
          exact List.getElem_mem hk
      · intro a ha_mem
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha_mem
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
        exact ih k hk rfl

private lemma normalTerm_bVarInSubset_right_gen [DecidableEq B] {sig : Signature B F V}
    {T : TNorm} {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A)
    {inner τs : List (SimpleType B)} {xs : List ℕ} (hlen_xs : xs.length = τs.length)
    {nt₁ nt₂ : NormalTerm B F V} {τ₁ : SimpleType B}
    (hwt₁ : NormalTerm.WellTyped sig (inner ++ τs.reverse) nt₁ τ₁)
    (hpos : 0 < normalTermSim T R_A
      (nt₁.instBVar (xs.map (· + inner.length) ++ (List.range inner.length).reverse)) nt₂) :
    NormalTerm.BVarInSubset xs inner.length nt₂ := by
  generalize hE : inner ++ τs.reverse = E at hwt₁
  induction hwt₁ generalizing inner nt₂ with
  | @lam E τ₁' _ b₁ _ ih =>
    subst hE
    cases nt₂ with
    | neutral _ _ => simp at hpos
    | lam τ₂ b₂ =>
      simp only [NormalTerm.instBVar_lam, normalTermSim_lam_lam] at hpos
      split_ifs at hpos with hτ
      · simp only [NormalTerm.bVarInSubset_lam]
        rw [map_add_one_append_reverse_range] at hpos
        exact ih (inner := τ₁' :: inner) hpos rfl
      · exact absurd hpos (lt_irrefl 0)
  | @neutral E h₁ _ _ args₁ hh₁ _ _ ih =>
    subst hE
    cases nt₂ with
    | lam _ _ =>
      rw [normalTerm_instBVar_neutral_eq, normalTermSim_neutral_lam] at hpos
      exact absurd hpos (lt_irrefl 0)
    | neutral h₂ args₂ =>
      rw [normalTerm_instBVar_neutral_eq] at hpos
      obtain ⟨hlen_a, hh_pos, hargs_pos⟩ := neutral_sim_pos_parts hpos
      have hargs₂ : ∀ a ∈ args₂, NormalTerm.BVarInSubset xs inner.length a := by
        intro a ha_mem
        obtain ⟨k, hk₂, rfl⟩ := List.mem_iff_getElem.mp ha_mem
        have hk₁ : k < args₁.length := by simp at hlen_a; omega
        have hmap_k : k < (args₁.map (NormalTerm.instBVar
            (xs.map (· + inner.length) ++ (List.range inner.length).reverse))).length := by
          simpa using hk₁
        have hp := hargs_pos k hmap_k hk₂
        simp only [List.getElem_map] at hp
        exact ih k hk₁ hp rfl
      cases h₂ with
      | const c₂ => exact NormalTerm.BVarInSubset.neutral_const hargs₂
      | fvar X₂ => exact NormalTerm.BVarInSubset.neutral_fvar hargs₂
      | bvar j =>
        refine NormalTerm.BVarInSubset.neutral_bvar ?_ hargs₂
        cases h₁ with
        | const c₁ =>
          simp only [instHeadBVar, hA.const_bvar] at hh_pos
          exact absurd hh_pos (lt_irrefl 0)
        | fvar X₁ =>
          simp only [instHeadBVar, hA.fvar_bvar] at hh_pos
          exact absurd hh_pos (lt_irrefl 0)
        | bvar i =>
          simp only [instHeadBVar] at hh_pos
          have hij : NipkowTerm.instIdx
              (xs.map (· + inner.length) ++ (List.range inner.length).reverse) i = j := by
            by_contra hne
            rw [hA.bvar_ne _ _ hne] at hh_pos
            exact lt_irrefl 0 hh_pos
          subst hij
          rw [HeadAtom.hasType_bvar] at hh₁
          have hi_lt : i < inner.length + xs.length := by
            by_contra hge
            have hlen_ctx : (inner ++ τs.reverse).length ≤ i := by
              simp only [List.length_append, List.length_reverse]
              omega
            rw [List.getElem?_eq_none hlen_ctx] at hh₁
            cases hh₁
          by_cases hi : i < inner.length
          · left
            rw [instIdx_shift_of_lt xs inner.length i hi]
            exact hi
          · right
            have hk : xs.length - 1 - (i - inner.length) < xs.length := by omega
            have hi_eq : i = inner.length + (i - inner.length) := by omega
            rw [hi_eq, instIdx_shift_of_ge_lt xs inner.length (i - inner.length) (by omega)]
            have hsub : xs[xs.length - 1 - (i - inner.length)] + inner.length - inner.length =
                xs[xs.length - 1 - (i - inner.length)] := by omega
            rw [hsub]
            exact List.getElem_mem hk

/-- If `nt₁` is well-typed in `τs.reverse`, `xs.length = τs.length`, and
`0 < normalTermSim T R_A (nt₁.instBVar xs) nt₂`, then every free bound variable of `nt₂` lies in
`xs`. -/
theorem normalTerm_bVarInSubset_right_of_instBVar_sim_pos [DecidableEq B] {sig : Signature B F V}
    {T : TNorm} {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A)
    {τs : List (SimpleType B)} {xs : List ℕ} (hlen_xs : xs.length = τs.length)
    {nt₁ nt₂ : NormalTerm B F V} {τ₁ : SimpleType B}
    (hwt₁ : NormalTerm.WellTyped sig τs.reverse nt₁ τ₁)
    (hpos : 0 < normalTermSim T R_A (nt₁.instBVar xs) nt₂) :
    NormalTerm.BVarInSubset xs 0 nt₂ := by
  simpa using normalTerm_bVarInSubset_right_gen hA hlen_xs (inner := []) hwt₁ (by simpa using hpos)

private lemma normalTerm_bVarInSubset_commonPosVars_gen [DecidableEq B] {sig : Signature B F V}
    {T : TNorm} {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A)
    {inner τs : List (SimpleType B)} {xs ys : List ℕ}
    (hlen_xs : xs.length = τs.length) (hlen_ys : ys.length = τs.length)
    {body : NormalTerm B F V} {τ : SimpleType B}
    (hwt : NormalTerm.WellTyped sig (inner ++ τs.reverse) body τ)
    (hpos : 0 < normalTermSim T R_A
      (body.instBVar (xs.map (· + inner.length) ++ (List.range inner.length).reverse))
      (body.instBVar (ys.map (· + inner.length) ++ (List.range inner.length).reverse))) :
    NormalTerm.BVarInSubset (commonPosVars xs ys) inner.length
      (body.instBVar (xs.map (· + inner.length) ++ (List.range inner.length).reverse)) := by
  generalize hE : inner ++ τs.reverse = E at hwt
  induction hwt generalizing inner with
  | @lam E τ₁ _ b _ ih =>
    subst hE
    simp only [NormalTerm.instBVar_lam, normalTermSim_lam_lam, ↓reduceIte,
      map_add_one_append_reverse_range, NormalTerm.bVarInSubset_lam] at hpos ⊢
    exact ih (inner := τ₁ :: inner) hpos rfl
  | @neutral E ha _ _ args hh _ _ ih =>
    subst hE
    cases ha with
    | const c =>
      rw [NormalTerm.instBVar_neutral_const, NormalTerm.instBVar_neutral_const] at hpos
      obtain ⟨_, _, hargs_pos⟩ := neutral_sim_pos_parts hpos
      simp only [NormalTerm.instBVar_neutral_const, NormalTerm.bVarInSubset_neutral_const]
      intro a ha_mem
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
      have hp := hargs_pos k (by simp only [List.length_map]; exact hk)
        (by simp only [List.length_map]; exact hk)
      simp only [List.getElem_map] at hp
      exact ih k hk hp rfl
    | fvar X =>
      rw [NormalTerm.instBVar_neutral_fvar, NormalTerm.instBVar_neutral_fvar] at hpos
      obtain ⟨_, _, hargs_pos⟩ := neutral_sim_pos_parts hpos
      simp only [NormalTerm.instBVar_neutral_fvar, NormalTerm.bVarInSubset_neutral_fvar]
      intro a ha_mem
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
      have hp := hargs_pos k (by simp only [List.length_map]; exact hk)
        (by simp only [List.length_map]; exact hk)
      simp only [List.getElem_map] at hp
      exact ih k hk hp rfl
    | bvar i =>
      rw [NormalTerm.instBVar_neutral_bvar, NormalTerm.instBVar_neutral_bvar] at hpos
      obtain ⟨_, hh_pos, hargs_pos⟩ := neutral_sim_pos_parts hpos
      simp only [NormalTerm.instBVar_neutral_bvar, NormalTerm.bVarInSubset_neutral_bvar]
      rw [HeadAtom.hasType_bvar] at hh
      have hi_lt : i < inner.length + xs.length := by
        by_contra hge
        have hlen_ctx : (inner ++ τs.reverse).length ≤ i := by
          simp only [List.length_append, List.length_reverse]
          omega
        rw [List.getElem?_eq_none hlen_ctx] at hh
        cases hh
      refine ⟨?_, ?_⟩
      · by_cases hi : i < inner.length
        · left
          rw [instIdx_shift_of_lt xs inner.length i hi]
          exact hi
        · right
          have hij :
              NipkowTerm.instIdx
                (xs.map (· + inner.length) ++ (List.range inner.length).reverse) i =
              NipkowTerm.instIdx
                (ys.map (· + inner.length) ++ (List.range inner.length).reverse) i := by
            by_contra hne
            rw [hA.bvar_ne _ _ hne] at hh_pos
            exact lt_irrefl 0 hh_pos
          have hk_xs : xs.length - 1 - (i - inner.length) < xs.length := by omega
          have hk_ys : ys.length - 1 - (i - inner.length) < ys.length := by omega
          have hidx_eq : xs.length - 1 - (i - inner.length) =
              ys.length - 1 - (i - inner.length) := by omega
          have hi_eq : i = inner.length + (i - inner.length) := by omega
          rw [hi_eq, instIdx_shift_of_ge_lt xs inner.length (i - inner.length) (by omega)]
          rw [hi_eq, instIdx_shift_of_ge_lt xs inner.length (i - inner.length) (by omega),
            instIdx_shift_of_ge_lt ys inner.length (i - inner.length) (by omega)] at hij
          have hxy : xs[xs.length - 1 - (i - inner.length)] =
              ys[xs.length - 1 - (i - inner.length)] := by
            have hy_get : ys[ys.length - 1 - (i - inner.length)] =
                ys[xs.length - 1 - (i - inner.length)] := by
              rw [← Option.some.injEq, ← List.getElem?_eq_getElem hk_ys,
                ← List.getElem?_eq_getElem (by omega), hidx_eq]
            rw [hy_get] at hij
            omega
          have hsub : xs[xs.length - 1 - (i - inner.length)] + inner.length - inner.length =
              xs[xs.length - 1 - (i - inner.length)] := by omega
          rw [hsub]
          exact commonPosVars_mem_iff.mpr ⟨_, hk_xs, by omega, rfl, hxy.symm⟩
      · intro a ha_mem
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha_mem
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
        have hp := hargs_pos k (by simp only [List.length_map]; exact hk)
          (by simp only [List.length_map]; exact hk)
        simp only [List.getElem_map] at hp
        exact ih k hk hp rfl

/-- For `SV`: if `body` is well-typed in `τs.reverse` and `body.instBVar xs` is positively
similar to `body.instBVar ys`, then every free bound variable of `body.instBVar xs` lies in
`commonPosVars xs ys`. -/
theorem normalTerm_bVarInSubset_commonPosVars_of_sim_pos [DecidableEq B] {sig : Signature B F V}
    {T : TNorm} {R_A : FuzzyRel (HeadAtom F V)} (hA : IsAlphabetFuzzyRel sig R_A)
    {τs : List (SimpleType B)} {xs ys : List ℕ}
    (hlen_xs : xs.length = τs.length) (hlen_ys : ys.length = τs.length)
    {body : NormalTerm B F V} {τ : SimpleType B}
    (hwt : NormalTerm.WellTyped sig τs.reverse body τ)
    (hpos : 0 < normalTermSim T R_A (body.instBVar xs) (body.instBVar ys)) :
    NormalTerm.BVarInSubset (commonPosVars xs ys) 0 (body.instBVar xs) := by
  simpa using normalTerm_bVarInSubset_commonPosVars_gen hA hlen_xs hlen_ys (inner := []) hwt
    (by simpa using hpos)

/-- For `VE2`: if `nt₁` and `nt₂` are well-typed in `τs.reverse` and `σs.reverse`, and
`0 < normalTermSim T R_A (nt₁.instBVar xs) (nt₂.instBVar ys)`, then every free bound variable of
`nt₁.instBVar xs` lies in `commonBoundVars xs ys`. -/
theorem normalTerm_bVarInSubset_commonBoundVars_of_sim_pos [DecidableEq B] {sig : Signature B F V}
    {T : TNorm} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsProximityRel R_A)
    {τs σs : List (SimpleType B)} {xs ys : List ℕ}
    (hlen_xs : xs.length = τs.length) (hlen_ys : ys.length = σs.length)
    {nt₁ nt₂ : NormalTerm B F V} {τ₁ τ₂ : SimpleType B}
    (hwt₁ : NormalTerm.WellTyped sig τs.reverse nt₁ τ₁)
    (hwt₂ : NormalTerm.WellTyped sig σs.reverse nt₂ τ₂)
    (hpos : 0 < normalTermSim T R_A (nt₁.instBVar xs) (nt₂.instBVar ys)) :
    NormalTerm.BVarInSubset (commonBoundVars xs ys) 0 (nt₁.instBVar xs) := by
  have h1 : NormalTerm.BVarInSubset xs 0 (nt₁.instBVar xs) := by
    simpa using normalTerm_bVarInSubset_instBVar_gen hlen_xs (inner := []) hwt₁
  have hpos_symm : 0 < normalTermSim T R_A (nt₂.instBVar ys) (nt₁.instBVar xs) := by
    rwa [(normalTermSim_proximity T hR).symm]
  have h2 : NormalTerm.BVarInSubset ys 0 (nt₁.instBVar xs) :=
    normalTerm_bVarInSubset_right_of_instBVar_sim_pos hA hlen_ys hwt₂ hpos_symm
  exact NormalTerm.BVarInSubset.inter h1 h2

/-- Typing inversion for `projFlexTerm F xs τs H zs`: recovers the parameter type list `ζs` of `H`
and proves that `Γ[zs[k]]? = some ζs[k]` for every `k < zs.length`. -/
lemma projFlexTerm_wellTyped_inv {sig : Signature B F V} {Γ : List (SimpleType B)}
    {xs zs : List ℕ} {τs : List (SimpleType B)} {δ : B} {H : V}
    (hlen_xs : xs.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (τs[k]'(hlen_xs ▸ hk)))
    (hsub : ∀ z ∈ zs, z ∈ xs)
    (hwt : NipkowTerm.WellTyped sig [] (projFlexTerm F xs τs H zs) (mkArrow τs (.base δ))) :
    ∃ (ζs : List (SimpleType B)) (hlen_zs : zs.length = ζs.length),
      sig.varType H = mkArrow ζs (.base δ) ∧
      ∀ (k : ℕ) (hk : k < zs.length), Γ[zs[k]]? = some (ζs[k]'(hlen_zs ▸ hk)) := by
  have hproj : projFlexTerm F xs τs H zs =
      NipkowTerm.lams τs (.flex H (posInBoundVars xs zs)) := rfl
  have hpos_def : posInBoundVars xs zs = zs.map (fun z ↦ xs.length - 1 - xs.idxOf z) := rfl
  have hstrip : NipkowTerm.WellTyped sig τs.reverse (.flex H (posInBoundVars xs zs)) (.base δ) := by
    have hs := hwt.stripLams
    rw [hproj, NipkowTerm.stripLams_lams, List.append_nil] at hs
    exact hs
  cases hstrip with
  | @flex _ _ ζs _ _ hH hlen_pos hpos =>
    have hpos_len : (posInBoundVars xs zs).length = zs.length := by
      rw [hpos_def, List.length_map]
    have hlen_zs : zs.length = ζs.length := hpos_len.symm.trans hlen_pos
    refine ⟨ζs, hlen_zs, hH, fun k hk ↦ ?_⟩
    have hk_pos : k < (posInBoundVars xs zs).length := hpos_len.symm ▸ hk
    have hget_pos : (posInBoundVars xs zs)[k] = xs.length - 1 - xs.idxOf zs[k] := by
      rw [← Option.some.injEq, ← List.getElem?_eq_getElem hk_pos, hpos_def,
        List.getElem?_map, List.getElem?_eq_getElem hk]
      rfl
    have hlook := hpos k hk_pos
    rw [hget_pos] at hlook
    have hmem : zs[k] ∈ xs := hsub zs[k] (List.getElem_mem hk)
    have hidx_lt : xs.idxOf zs[k] < xs.length := List.idxOf_lt_length_iff.mpr hmem
    have hidx_τ : xs.idxOf zs[k] < τs.length := hlen_xs ▸ hidx_lt
    rw [List.getElem?_reverse (by omega),
      show τs.length - 1 - (xs.length - 1 - xs.idxOf zs[k]) = xs.idxOf zs[k] by omega,
      List.getElem?_eq_getElem hidx_τ, Option.some.injEq] at hlook
    have hΓ := hxs (xs.idxOf zs[k]) hidx_lt
    rw [List.getElem_idxOf hidx_lt] at hΓ
    simpa [hlook] using hΓ

end BVarSimInvariance

end Papers.arxiv_2507_13208
