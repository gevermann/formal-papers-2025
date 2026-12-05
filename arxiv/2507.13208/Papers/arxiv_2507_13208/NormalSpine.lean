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

public import Papers.arxiv_2507_13208.InstBVarCompat

import Mathlib.Tactic

/-!
# Normal-Term Spine Operations and Bound-Variable Instantiation

This module defines iterated $\lambda$-abstraction (`NormalTerm.lams`), spine stripping
(`NormalTerm.stripLams`), and bound-variable instantiation (`NormalTerm.instBVar`) directly on
$\eta$-long $\beta$-normal forms (`NormalTerm`), together with typing, free-variable, structural
size, and NbE evaluation identities.

## Main declarations

- `NormalTerm.lams`, `NormalTerm.stripLams`, `NormalTerm.WellTyped.eq_lams_stripLams`:
  iterated $\lambda$-abstraction and stripping on `NormalTerm`.
- `NormalTerm.instBVar`, `NormalTerm.size_instBVar`, `NormalTerm.fv_instBVar`,
  `NormalTerm.WellTyped.instBVar`: bound-variable instantiation preserving normal-form structure,
  size, free variables, and typing.
- `eval_normalTerm_instBVar`: NbE evaluation identity for `NormalTerm.instBVar`.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 2 and Section 3:
  $\eta$-long $\beta$-normal spine operations and bound-variable instantiation.

## Formalization Notes

None in this module.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

section NormalTermSpine

variable {B : Type u} {F : Type v} {V : Type w}

/-- Iterated $\lambda$-abstraction on `NormalTerm`. -/
def NormalTerm.lams : List (SimpleType B) → NormalTerm B F V → NormalTerm B F V
  | [], body => body
  | τ :: τs, body => .lam τ (NormalTerm.lams τs body)

@[simp]
lemma NormalTerm.lams_nil (body : NormalTerm B F V) : NormalTerm.lams [] body = body := by
  rw [NormalTerm.lams]

@[simp]
lemma NormalTerm.lams_cons (τ : SimpleType B) (τs : List (SimpleType B))
    (body : NormalTerm B F V) :
    NormalTerm.lams (τ :: τs) body = .lam τ (NormalTerm.lams τs body) := by
  rw [NormalTerm.lams]

@[simp]
lemma NormalTerm.toTerm_lams (τs : List (SimpleType B)) (body : NormalTerm B F V) :
    (NormalTerm.lams τs body).toTerm = Term.lams τs body.toTerm := by
  induction τs with
  | nil => simp
  | cons _ τs ih => simp [ih]

@[simp]
lemma NormalTerm.fv_lams [DecidableEq V] (τs : List (SimpleType B)) (body : NormalTerm B F V) :
    (NormalTerm.lams τs body).fv = body.fv := by
  induction τs with
  | nil => simp
  | cons _ τs ih => simp [ih]

lemma NormalTerm.WellTyped.lams {sig : Signature B F V} {Γ Δ : List (SimpleType B)}
    {body : NormalTerm B F V} {τ : SimpleType B}
    (h : NormalTerm.WellTyped sig (Δ.reverse ++ Γ) body τ) :
    NormalTerm.WellTyped sig Γ (NormalTerm.lams Δ body) (mkArrow Δ τ) := by
  induction Δ generalizing Γ with
  | nil => simpa using h
  | cons _ Δ ih =>
    rw [NormalTerm.lams_cons, mkArrow_cons]
    apply NormalTerm.WellTyped.lam
    apply ih
    simpa [List.append_assoc] using h

/-- Strip `n` outer $\lambda$-abstractions from a `NormalTerm`. -/
def NormalTerm.stripLams : ℕ → NormalTerm B F V → NormalTerm B F V
  | 0, nt => nt
  | n + 1, .lam _ body => NormalTerm.stripLams n body
  | _ + 1, nt => nt

@[simp]
lemma NormalTerm.stripLams_zero (nt : NormalTerm B F V) : NormalTerm.stripLams 0 nt = nt := by
  rw [NormalTerm.stripLams]

@[simp]
lemma NormalTerm.stripLams_succ_lam (n : ℕ) (τ : SimpleType B) (body : NormalTerm B F V) :
    NormalTerm.stripLams (n + 1) (.lam τ body) = NormalTerm.stripLams n body := by
  rw [NormalTerm.stripLams]

@[simp]
lemma NormalTerm.stripLams_lams (τs : List (SimpleType B)) (body : NormalTerm B F V) :
    NormalTerm.stripLams τs.length (NormalTerm.lams τs body) = body := by
  induction τs with
  | nil => simp
  | cons _ τs ih => simp [ih]

lemma NormalTerm.fv_stripLams_subset [DecidableEq V] (n : ℕ) (nt : NormalTerm B F V) :
    (NormalTerm.stripLams n nt).fv ⊆ nt.fv := by
  induction n generalizing nt with
  | zero => simp
  | succ n ih =>
    cases nt with
    | lam _ body => simpa using ih body
    | neutral h args =>
      simp [NormalTerm.stripLams]

lemma NormalTerm.WellTyped.stripLams {sig : Signature B F V} {Γ Δ : List (SimpleType B)}
    {nt : NormalTerm B F V} {τ : SimpleType B}
    (ht : NormalTerm.WellTyped sig Γ nt (mkArrow Δ τ)) :
    NormalTerm.WellTyped sig (Δ.reverse ++ Γ) (NormalTerm.stripLams Δ.length nt) τ := by
  induction Δ generalizing Γ nt with
  | nil => simpa using ht
  | cons _ Δ ih =>
    cases ht with
    | lam hbody =>
      simp only [List.length_cons, NormalTerm.stripLams_succ_lam, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      exact ih hbody

lemma NormalTerm.WellTyped.eq_lams_stripLams {sig : Signature B F V} :
    ∀ {E : List (SimpleType B)} {τs : List (SimpleType B)} {τ : SimpleType B}
      {nt : NormalTerm B F V},
      NormalTerm.WellTyped sig E nt (mkArrow τs τ) →
      nt = NormalTerm.lams τs (NormalTerm.stripLams τs.length nt)
  | _, [], _, _, _ => by simp
  | _, σ :: τs, τ, nt, hnt => by
    cases hnt with
    | lam hbody =>
      simp only [List.length_cons, NormalTerm.stripLams_succ_lam, NormalTerm.lams_cons]
      exact congrArg (NormalTerm.lam σ) (NormalTerm.WellTyped.eq_lams_stripLams hbody)

end NormalTermSpine

/-! ### Bound-Variable Instantiation on `NormalTerm` -/

section NormalTermInst

variable {B : Type u} {F : Type v} {V : Type w}

lemma size_lt_neutral_of_mem {args : List (NormalTerm B F V)}
    {a : NormalTerm B F V} (ha : a ∈ args) :
    a.size < 1 + (args.map NormalTerm.size).sum := by
  have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := NormalTerm.size) ha)
  omega

lemma eval_irrel {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t₁ t₂ : Term B F V} {τ : SimpleType B} (heq : t₁ = t₂)
    (h₁ : HasType sig Γ t₁ τ) (h₂ : HasType sig Γ t₂ τ) (ρ : SemEnv B F V Γ) :
    eval h₁ ρ = eval h₂ ρ := by
  subst heq
  rw [Subsingleton.elim h₁ h₂]

lemma eval_const_eq {sig : Signature B F V} {Γ : List (SimpleType B)}
    {c : F} {τ : SimpleType B} (hc : sig.constType c = τ)
    (h : HasType sig Γ (.const c) τ) (ρ : SemEnv B F V Γ) :
    eval h ρ = reflect B F V τ (fun _ ↦ .neutral (.const c) []) := by
  subst hc
  rw [eval_irrel rfl h HasType.const ρ, eval_const]

lemma eval_fvar_eq {sig : Signature B F V} {Γ : List (SimpleType B)}
    {X : V} {τ : SimpleType B} (hX : sig.varType X = τ)
    (h : HasType sig Γ (.fvar X) τ) (ρ : SemEnv B F V Γ) :
    eval h ρ = reflect B F V τ (fun _ ↦ .neutral (.fvar X) []) := by
  subst hX
  rw [eval_irrel rfl h HasType.fvar ρ, eval_fvar]

lemma semEnv_apply_congr {Γ : List (SimpleType B)} (ρ : SemEnv B F V Γ)
    {i j : ℕ} (hij : i = j) {σ : SimpleType B}
    (hi : Γ[i]? = some σ) (hj : Γ[j]? = some σ) :
    ρ i σ hi = ρ j σ hj := by
  subst hij
  rfl

lemma relSem_symm {τ : SimpleType B} {x y : Sem B F V τ}
    (hxy : RelSem B F V τ x y) : RelSem B F V τ y x := by
  induction τ with
  | base _ => intro lvl; exact (hxy lvl).symm
  | arrow _ _ ih₁ ih₂ => intro a₁ a₂ ha; exact ih₂ (hxy a₂ a₁ (ih₁ ha))

lemma relSem_trans {τ : SimpleType B} {x y z : Sem B F V τ}
    (hxy : RelSem B F V τ x y) (hyz : RelSem B F V τ y z) :
    RelSem B F V τ x z := by
  induction τ with
  | base _ => intro lvl; exact (hxy lvl).trans (hyz lvl)
  | arrow _ _ ih₁ ih₂ =>
    intro a₁ a₂ ha
    have ha_refl := ih₁ (relSem_symm ha) ha
    exact ih₂ (hxy a₁ a₂ ha) (hyz a₂ a₂ ha_refl)

lemma instIdx_def' (xs : List ℕ) (i : ℕ) :
    NipkowTerm.instIdx xs i =
      if hi : i < xs.length then xs[xs.length - 1 - i]'(by omega) else i - xs.length :=
  rfl

lemma instIdx_lt (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    NipkowTerm.instIdx xs i = xs[xs.length - 1 - i] := by
  rw [instIdx_def', dite_eq_left hi]

lemma instIdx_rev_lookup {Γ Δ : List (SimpleType B)} {xs : List ℕ}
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

/-- Reversed semantic environment induced by a bound-variable list `xs`. -/
def instSemEnvRev {Γ Δ : List (SimpleType B)} (ρ : SemEnv B F V Γ) {xs : List ℕ}
    (hlen : xs.length = Δ.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (Δ[k]'(hlen ▸ hk))) :
    SemEnv B F V Δ.reverse :=
  fun _ _ hi ↦ ρ _ _ (instIdx_rev_lookup hlen hxs hi)

lemma instSemEnvRev_apply {Γ Δ : List (SimpleType B)} (ρ : SemEnv B F V Γ) {xs : List ℕ}
    (hlen : xs.length = Δ.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (Δ[k]'(hlen ▸ hk)))
    (i : ℕ) (σ : SimpleType B) (hi : Δ.reverse[i]? = some σ) :
    instSemEnvRev ρ hlen hxs i σ hi = ρ _ _ (instIdx_rev_lookup hlen hxs hi) := by
  rw [instSemEnvRev]

private lemma instIdx_cons_zero (xs : List ℕ) :
    NipkowTerm.instIdx (xs.map (· + 1) ++ [0]) 0 = 0 := by
  rw [instIdx_lt (xs.map (· + 1) ++ [0]) 0 (by simp)]
  simp

private lemma instIdx_cons_succ_of_lt {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    NipkowTerm.instIdx (xs.map (· + 1) ++ [0]) (i + 1) = NipkowTerm.instIdx xs i + 1 := by
  rw [instIdx_lt (xs.map (· + 1) ++ [0]) (i + 1) (by simp; omega), instIdx_lt xs i hi]
  have hsub : xs.length - 1 - i < (xs.map (· + 1)).length := by simp; omega
  have hidx : (xs.map (· + 1) ++ [0]).length - 1 - (i + 1) = xs.length - 1 - i := by
    simp; omega
  simp only [hidx, List.getElem_append_left hsub, List.getElem_map]

/-- Instantiate `xs.length` bound variables (`i ↦ xs[xs.length - 1 - i]`) directly in a
`NormalTerm`, preserving $\eta$-long $\beta$-normal form and structural size. -/
def NormalTerm.instBVar (xs : List ℕ) : NormalTerm B F V → NormalTerm B F V
  | .lam τ body => .lam τ (NormalTerm.instBVar (xs.map (· + 1) ++ [0]) body)
  | .neutral (.bvar i) args =>
      .neutral (.bvar (NipkowTerm.instIdx xs i)) (args.map (NormalTerm.instBVar xs))
  | .neutral (.fvar X) args => .neutral (.fvar X) (args.map (NormalTerm.instBVar xs))
  | .neutral (.const c) args => .neutral (.const c) (args.map (NormalTerm.instBVar xs))

@[simp]
lemma NormalTerm.instBVar_lam (xs : List ℕ) (τ : SimpleType B) (body : NormalTerm B F V) :
    NormalTerm.instBVar xs (.lam τ body) =
      .lam τ (NormalTerm.instBVar (xs.map (· + 1) ++ [0]) body) := by
  rw [NormalTerm.instBVar]

@[simp]
lemma NormalTerm.instBVar_neutral_bvar (xs : List ℕ) (i : ℕ) (args : List (NormalTerm B F V)) :
    NormalTerm.instBVar xs (.neutral (.bvar i) args) =
      .neutral (.bvar (NipkowTerm.instIdx xs i)) (args.map (NormalTerm.instBVar xs)) := by
  rw [NormalTerm.instBVar]

@[simp]
lemma NormalTerm.instBVar_neutral_fvar (xs : List ℕ) (X : V) (args : List (NormalTerm B F V)) :
    NormalTerm.instBVar xs (.neutral (.fvar X) args) =
      .neutral (.fvar X) (args.map (NormalTerm.instBVar xs)) := by
  rw [NormalTerm.instBVar]

@[simp]
lemma NormalTerm.instBVar_neutral_const (xs : List ℕ) (c : F) (args : List (NormalTerm B F V)) :
    NormalTerm.instBVar xs (.neutral (.const c) args) =
      .neutral (.const c) (args.map (NormalTerm.instBVar xs)) := by
  rw [NormalTerm.instBVar]

lemma NormalTerm.instBVar_neutral (xs : List ℕ) (ha : HeadAtom F V)
    (args : List (NormalTerm B F V)) :
    NormalTerm.instBVar xs (.neutral ha args) =
      .neutral (match ha with
        | .bvar i => .bvar (NipkowTerm.instIdx xs i)
        | .fvar X => .fvar X
        | .const c => .const c) (args.map (NormalTerm.instBVar xs)) := by
  cases ha <;> simp

@[simp]
lemma NormalTerm.size_instBVar (xs : List ℕ) :
    ∀ nt : NormalTerm B F V, (NormalTerm.instBVar xs nt).size = nt.size
  | .lam τ body => by
    have hlt : body.size < (NormalTerm.lam τ body).size := by simp
    simp [NormalTerm.size_instBVar (xs.map (· + 1) ++ [0]) body]
  | .neutral h args => by
    have hmap : (args.map (NormalTerm.instBVar xs)).map NormalTerm.size =
        args.map NormalTerm.size := by
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
      simp only [List.length_map] at hk₂
      simp only [List.getElem_map]
      have hlt := size_lt_neutral_of_mem (List.getElem_mem hk₂)
      exact NormalTerm.size_instBVar xs args[k]
    cases h <;> simp [hmap]
termination_by nt => nt.size

@[simp]
lemma NormalTerm.fv_instBVar [DecidableEq V] (xs : List ℕ) :
    ∀ nt : NormalTerm B F V, (NormalTerm.instBVar xs nt).fv = nt.fv
  | .lam τ body => by
    have hlt : body.size < (NormalTerm.lam τ body).size := by simp
    simp [NormalTerm.fv_instBVar (xs.map (· + 1) ++ [0]) body]
  | .neutral h args => by
    have hfold : ∀ as : List (NormalTerm B F V),
        (∀ a ∈ as, a.size < 1 + (args.map NormalTerm.size).sum) →
        (as.map (NormalTerm.instBVar xs)).foldr (fun a acc ↦ a.fv ∪ acc) ∅ =
          as.foldr (fun a acc ↦ a.fv ∪ acc) ∅ := by
      intro as has
      induction as with
      | nil => rfl
      | cons a as iha =>
        have hlt_a := has a List.mem_cons_self
        simp only [List.map_cons, List.foldr_cons, NormalTerm.fv_instBVar xs a,
          iha (fun b hb ↦ has b (List.mem_cons_of_mem _ hb))]
    have hlt : ∀ a ∈ args, a.size < 1 + (args.map NormalTerm.size).sum :=
      fun _ ha ↦ size_lt_neutral_of_mem ha
    cases h <;> simp [hfold args hlt]
termination_by nt => nt.size

lemma NormalTerm.WellTyped.instBVar {sig : Signature B F V} {Γ Δ : List (SimpleType B)}
    {xs : List ℕ} (hlen : xs.length = Δ.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (Δ[k]'(hlen ▸ hk)))
    {nt : NormalTerm B F V} {τ : SimpleType B}
    (hnt : NormalTerm.WellTyped sig Δ.reverse nt τ) :
    NormalTerm.WellTyped sig Γ (NormalTerm.instBVar xs nt) τ := by
  generalize hE : Δ.reverse = E at hnt
  induction hnt generalizing Γ Δ xs with
  | @lam E τ₁ τ₂ body _ ih =>
    subst hE
    simp only [NormalTerm.instBVar_lam]
    apply NormalTerm.WellTyped.lam
    have hlen' : (xs.map (· + 1) ++ [0]).length = (Δ ++ [τ₁]).length := by simp [hlen]
    refine ih (Γ := τ₁ :: Γ) (Δ := Δ ++ [τ₁]) hlen' (fun k hk ↦ ?_) (by simp)
    have hk_add : k < xs.length + 1 := by simpa using hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk_add with hlt | heq_k
    · have h1 : (xs.map (· + 1) ++ [0])[k] = xs[k] + 1 := by
        rw [List.getElem_append_left (by simpa using hlt), List.getElem_map]
      have h2 : (Δ ++ [τ₁])[k]'(hlen' ▸ hk) = Δ[k]'(hlen ▸ hlt) :=
        List.getElem_append_left (hlen ▸ hlt)
      rw [h1, h2]
      simpa using hxs k hlt
    · subst heq_k
      have h1 : (xs.map (· + 1) ++ [0])[xs.length] = 0 := by simp
      have h2 : (Δ ++ [τ₁])[xs.length]'(hlen' ▸ hk) = τ₁ := by simp [hlen]
      rw [h1, h2]
      rfl
  | @neutral E ha τs δ args hh hlen_args _ ih =>
    subst hE
    cases ha with
    | bvar i =>
      rw [HeadAtom.hasType_bvar] at hh
      simp only [NormalTerm.instBVar_neutral_bvar]
      refine NormalTerm.WellTyped.neutral (τs := τs) (δ := δ) ?_ (by simp [hlen_args]) fun k hk ↦ ?_
      · simp only [HeadAtom.hasType_bvar]
        exact instIdx_rev_lookup hlen hxs hh
      · simpa using ih k (by simpa using hk) hlen hxs rfl
    | const c =>
      simp only [NormalTerm.instBVar_neutral_const]
      refine NormalTerm.WellTyped.neutral (τs := τs) (δ := δ) hh (by simp [hlen_args]) fun k hk ↦ ?_
      simpa using ih k (by simpa using hk) hlen hxs rfl
    | fvar X =>
      simp only [NormalTerm.instBVar_neutral_fvar]
      refine NormalTerm.WellTyped.neutral (τs := τs) (δ := δ) hh (by simp [hlen_args]) fun k hk ↦ ?_
      simpa using ih k (by simpa using hk) hlen hxs rfl

private lemma eval_apps_eq_gen {sig : Signature B F V} {Γ₁ Γ₂ : List (SimpleType B)}
    {h₁ h₂ : Term B F V} :
    ∀ {τs : List (SimpleType B)} {σ : SimpleType B} {ts₁ ts₂ : List (Term B F V)}
      (hh₁ : HasType sig Γ₁ h₁ (mkArrow τs σ))
      (hh₂ : HasType sig Γ₂ h₂ (mkArrow τs σ))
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
    exact eval_apps_eq_gen (HasType.app hh₁ ht₁) (HasType.app hh₂ ht₂) hts₁ hts₂ hhead'
      fun k hk₁ hk₂ hkτ ↦ hargs (k + 1) (Nat.succ_lt_succ hk₁)
        (Nat.succ_lt_succ hk₂) (Nat.succ_lt_succ hkτ)

private lemma semEnv_cast_apply {E₁ E₂ : List (SimpleType B)} (hE : E₁ = E₂)
    (ρ : SemEnv B F V E₂) (i : ℕ) (σ : SimpleType B) (hi : E₁[i]? = some σ) :
    (hE ▸ ρ) i σ hi = ρ i σ (hE ▸ hi) := by
  subst hE
  rfl

/-- Evaluation of `body.instBVar xs` agrees with evaluating `body` in `instSemEnvRev ρ`. -/
lemma eval_normalTerm_instBVar {sig : Signature B F V} :
    ∀ {E : List (SimpleType B)} {body : NormalTerm B F V} {τ : SimpleType B}
      (hbody : NormalTerm.WellTyped sig E body τ)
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
        eval ((NormalTerm.WellTyped.lam hbody).instBVar hlen hxs).toTerm_hasType ρ =
        fun a ↦ eval ((hE' ▸ hbody).instBVar hlen' hxs').toTerm_hasType (SemEnv.cons a ρ) := by
      have heq_t :
          (NormalTerm.instBVar xs (.lam τ₁ body)).toTerm =
            Term.lam τ₁ (NormalTerm.instBVar xs' body).toTerm := by
        dsimp only [xs']
        simp only [NormalTerm.instBVar_lam, NormalTerm.toTerm_lam]
      rw [eval_irrel heq_t
          ((NormalTerm.WellTyped.lam hbody).instBVar hlen hxs).toTerm_hasType
          (HasType.lam ((hE' ▸ hbody).instBVar hlen' hxs').toTerm_hasType) ρ,
        eval_lam]
    have hlam_r :
        eval (NormalTerm.WellTyped.lam hbody).toTerm_hasType (instSemEnvRev ρ hlen hxs) =
        fun a ↦ eval hbody.toTerm_hasType (SemEnv.cons a (instSemEnvRev ρ hlen hxs)) := by
      rw [eval_irrel (by simp)
          (NormalTerm.WellTyped.lam hbody).toTerm_hasType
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
      rw [semEnv_cast_apply hE' (instSemEnvRev (SemEnv.cons a ρ) hlen' hxs') 0 τ₁ hi,
        instSemEnvRev_apply]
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
      rw [semEnv_cast_apply hE' (instSemEnvRev (SemEnv.cons a ρ) hlen' hxs') (i + 1) σ hi,
        instSemEnvRev_apply]
      rw [semEnv_apply_congr (SemEnv.cons a ρ) (instIdx_cons_succ_of_lt hi_lt)
        (instIdx_rev_lookup hlen' hxs' (hE' ▸ hi))
        ((instIdx_cons_succ_of_lt hi_lt) ▸ instIdx_rev_lookup hlen' hxs' (hE' ▸ hi))]
      rfl
  | @neutral E ha τs δ args hh hlen_args hargs ih =>
    intro Γ Δ xs hE hlen hxs ρ
    subst hE
    have hts_l : List.Forall₂ (HasType sig Γ)
        ((args.map (NormalTerm.instBVar xs)).map NormalTerm.toTerm) τs := by
      rw [List.forall₂_iff_get]
      refine ⟨by simp [hlen_args], fun k hk₁ _ ↦ ?_⟩
      have hk_args : k < args.length := by simpa using hk₁
      simp only [List.get_eq_getElem, List.getElem_map]
      exact ((hargs k hk_args).instBVar hlen hxs).toTerm_hasType
    have hts_r : List.Forall₂ (HasType sig Δ.reverse) (args.map NormalTerm.toTerm) τs := by
      rw [List.forall₂_iff_get]
      refine ⟨by simp [hlen_args], fun k hk₁ _ ↦ ?_⟩
      have hk_args : k < args.length := by simpa using hk₁
      simp only [List.get_eq_getElem, List.getElem_map]
      exact (hargs k hk_args).toTerm_hasType
    cases ha with
    | bvar j =>
      have hjb : Δ.reverse[j]? = some (mkArrow τs (.base δ)) := hh
      rw [eval_irrel (by simp)
            ((NormalTerm.WellTyped.neutral hh hlen_args hargs).instBVar hlen hxs).toTerm_hasType
            (HasType.apps (HasType.bvar (instIdx_rev_lookup hlen hxs hjb)) hts_l) ρ,
          eval_irrel (by simp)
            (NormalTerm.WellTyped.neutral hh hlen_args hargs).toTerm_hasType
            (HasType.apps (HasType.bvar hjb) hts_r) (instSemEnvRev ρ hlen hxs)]
      refine eval_apps_eq_gen (HasType.bvar (instIdx_rev_lookup hlen hxs hjb))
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
      rw [eval_irrel (by simp)
            ((NormalTerm.WellTyped.neutral hh hlen_args hargs).instBVar hlen hxs).toTerm_hasType
            (HasType.apps (hc ▸ HasType.const) hts_l) ρ,
          eval_irrel (by simp)
            (NormalTerm.WellTyped.neutral hh hlen_args hargs).toTerm_hasType
            (HasType.apps (hc ▸ HasType.const) hts_r) (instSemEnvRev ρ hlen hxs)]
      refine eval_apps_eq_gen (hc ▸ HasType.const) (hc ▸ HasType.const) hts_l hts_r ?_ ?_
      · rw [eval_const_eq hc _ ρ, eval_const_eq hc _ (instSemEnvRev ρ hlen hxs)]
      · intro k hk₁ hk₂ hkτ
        have hk_args : k < args.length := by simpa using hk₁
        rw [eval_irrel (by simp) ((List.forall₂_iff_get.mp hts_l).2 k hk₁ hkτ)
              ((hargs k hk_args).instBVar hlen hxs).toTerm_hasType ρ,
            eval_irrel (by simp) ((List.forall₂_iff_get.mp hts_r).2 k hk₂ hkτ)
              (hargs k hk_args).toTerm_hasType (instSemEnvRev ρ hlen hxs)]
        exact ih k hk_args rfl hlen hxs ρ
    | fvar X =>
      have hX : sig.varType X = mkArrow τs (.base δ) := hh
      rw [eval_irrel (by simp)
            ((NormalTerm.WellTyped.neutral hh hlen_args hargs).instBVar hlen hxs).toTerm_hasType
            (HasType.apps (hX ▸ HasType.fvar) hts_l) ρ,
          eval_irrel (by simp)
            (NormalTerm.WellTyped.neutral hh hlen_args hargs).toTerm_hasType
            (HasType.apps (hX ▸ HasType.fvar) hts_r) (instSemEnvRev ρ hlen hxs)]
      refine eval_apps_eq_gen (hX ▸ HasType.fvar) (hX ▸ HasType.fvar) hts_l hts_r ?_ ?_
      · rw [eval_fvar_eq hX _ ρ, eval_fvar_eq hX _ (instSemEnvRev ρ hlen hxs)]
      · intro k hk₁ hk₂ hkτ
        have hk_args : k < args.length := by simpa using hk₁
        rw [eval_irrel (by simp) ((List.forall₂_iff_get.mp hts_l).2 k hk₁ hkτ)
              ((hargs k hk_args).instBVar hlen hxs).toTerm_hasType ρ,
            eval_irrel (by simp) ((List.forall₂_iff_get.mp hts_r).2 k hk₂ hkτ)
              (hargs k hk_args).toTerm_hasType (instSemEnvRev ρ hlen hxs)]
        exact ih k hk_args rfl hlen hxs ρ

end NormalTermInst

end Papers.arxiv_2507_13208
