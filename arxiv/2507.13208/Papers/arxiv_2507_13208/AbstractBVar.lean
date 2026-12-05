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
# Bound-Variable Abstraction and Roundtrip Identities

This module defines the bound-variable subset predicate (`NormalTerm.BVarInSubset`) and De Bruijn
bound-variable abstraction (`NormalTerm.abstractBVar`) on $\eta$-long $\beta$-normal forms,
proving typing preservation and exact roundtrips with `NormalTerm.instBVar` and
`posInBoundVars`.

## Main declarations

- `NormalTerm.BVarInSubset`, `NormalTerm.BVarInSubset.inter`: bound-variable subset predicate at
  binder depth `d` and closure under intersection (`commonBoundVars`).
- `NormalTerm.abstractIdx`, `NormalTerm.abstractBVar`: De Bruijn abstraction relative to a binder
  depth `d` and variable list `zs`, preserving size and free variables.
- `NormalTerm.WellTyped.abstractBVar`, `NormalTerm.WellTyped.abstractBVar_nil`: typing
  preservation under `NormalTerm.abstractBVar`.
- `NormalTerm.instBVar_abstractBVar`, `NormalTerm.instBVar_posInBoundVars_abstractBVar`: exact
  roundtrips for `VE1`, `VE2`, and `SV` witness construction.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 3 (`\label{lem:completeness:stepsu}`, lines 641–647, 703–710): bound-variable
  abstraction for `SV`, `VE1`, and `VE2`.

## Formalization Notes

None in this module.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

section AbstractBVar

variable {B : Type u} {F : Type v} {V : Type w}

/-- Predicate stating that every free bound variable at binder depth `d` (i.e. index `i ≥ d`)
has shifted index `i - d` lying in `zs`. -/
inductive NormalTerm.BVarInSubset (zs : List ℕ) : ℕ → NormalTerm B F V → Prop
  | lam {d : ℕ} {τ : SimpleType B} {body : NormalTerm B F V}
      (h : NormalTerm.BVarInSubset zs (d + 1) body) :
      NormalTerm.BVarInSubset zs d (.lam τ body)
  | neutral_bvar {d i : ℕ} {args : List (NormalTerm B F V)}
      (hi : i < d ∨ i - d ∈ zs)
      (hargs : ∀ a ∈ args, NormalTerm.BVarInSubset zs d a) :
      NormalTerm.BVarInSubset zs d (.neutral (.bvar i) args)
  | neutral_const {d : ℕ} {c : F} {args : List (NormalTerm B F V)}
      (hargs : ∀ a ∈ args, NormalTerm.BVarInSubset zs d a) :
      NormalTerm.BVarInSubset zs d (.neutral (.const c) args)
  | neutral_fvar {d : ℕ} {X : V} {args : List (NormalTerm B F V)}
      (hargs : ∀ a ∈ args, NormalTerm.BVarInSubset zs d a) :
      NormalTerm.BVarInSubset zs d (.neutral (.fvar X) args)

@[simp]
lemma NormalTerm.bVarInSubset_lam (zs : List ℕ) (d : ℕ) (τ : SimpleType B)
    (body : NormalTerm B F V) :
    NormalTerm.BVarInSubset zs d (.lam τ body) ↔ NormalTerm.BVarInSubset zs (d + 1) body :=
  ⟨fun h ↦ by cases h with | lam h' => exact h', NormalTerm.BVarInSubset.lam⟩

@[simp]
lemma NormalTerm.bVarInSubset_neutral_bvar (zs : List ℕ) (d i : ℕ)
    (args : List (NormalTerm B F V)) :
    NormalTerm.BVarInSubset zs d (.neutral (.bvar i) args) ↔
      (i < d ∨ i - d ∈ zs) ∧ ∀ a ∈ args, NormalTerm.BVarInSubset zs d a :=
  ⟨fun h ↦ by cases h with | neutral_bvar hi ha => exact ⟨hi, ha⟩,
    fun ⟨hi, ha⟩ ↦ NormalTerm.BVarInSubset.neutral_bvar hi ha⟩

@[simp]
lemma NormalTerm.bVarInSubset_neutral_const (zs : List ℕ) (d : ℕ) (c : F)
    (args : List (NormalTerm B F V)) :
    NormalTerm.BVarInSubset zs d (.neutral (.const c) args) ↔
      ∀ a ∈ args, NormalTerm.BVarInSubset zs d a :=
  ⟨fun h ↦ by cases h with | neutral_const ha => exact ha, NormalTerm.BVarInSubset.neutral_const⟩

@[simp]
lemma NormalTerm.bVarInSubset_neutral_fvar (zs : List ℕ) (d : ℕ) (X : V)
    (args : List (NormalTerm B F V)) :
    NormalTerm.BVarInSubset zs d (.neutral (.fvar X) args) ↔
      ∀ a ∈ args, NormalTerm.BVarInSubset zs d a :=
  ⟨fun h ↦ by cases h with | neutral_fvar ha => exact ha, NormalTerm.BVarInSubset.neutral_fvar⟩

lemma NormalTerm.BVarInSubset.inter {zs₁ zs₂ : List ℕ} :
    ∀ {d : ℕ} {nt : NormalTerm B F V},
      NormalTerm.BVarInSubset zs₁ d nt →
      NormalTerm.BVarInSubset zs₂ d nt →
      NormalTerm.BVarInSubset (commonBoundVars zs₁ zs₂) d nt
  | d, .lam τ body, h₁, h₂ => by
    simp only [NormalTerm.bVarInSubset_lam] at h₁ h₂ ⊢
    exact NormalTerm.BVarInSubset.inter h₁ h₂
  | d, .neutral (.bvar i) args, h₁, h₂ => by
    simp only [NormalTerm.bVarInSubset_neutral_bvar] at h₁ h₂ ⊢
    refine ⟨?_, fun a ha ↦ NormalTerm.BVarInSubset.inter (h₁.2 a ha) (h₂.2 a ha)⟩
    rcases h₁.1 with hi | h1
    · exact Or.inl hi
    · rcases h₂.1 with hi | h2
      · exact Or.inl hi
      · exact Or.inr (commonBoundVars_mem_iff.mpr ⟨h1, h2⟩)
  | d, .neutral (.const c) args, h₁, h₂ => by
    simp only [NormalTerm.bVarInSubset_neutral_const] at h₁ h₂ ⊢
    exact fun a ha ↦ NormalTerm.BVarInSubset.inter (h₁ a ha) (h₂ a ha)
  | d, .neutral (.fvar X) args, h₁, h₂ => by
    simp only [NormalTerm.bVarInSubset_neutral_fvar] at h₁ h₂ ⊢
    exact fun a ha ↦ NormalTerm.BVarInSubset.inter (h₁ a ha) (h₂ a ha)

/-- Bound-variable index abstraction relative to binder depth `d` and target list `zs`. -/
def NormalTerm.abstractIdx (d : ℕ) (zs : List ℕ) (i : ℕ) : ℕ :=
  if i < d then i else d + (zs.length - 1 - zs.idxOf (i - d))

lemma NormalTerm.abstractIdx_lt (d : ℕ) (zs : List ℕ) {i : ℕ} (hi : i < d) :
    NormalTerm.abstractIdx d zs i = i := by
  simp [NormalTerm.abstractIdx, hi]

lemma NormalTerm.abstractIdx_ge (d : ℕ) (zs : List ℕ) {i : ℕ} (hi : d ≤ i) :
    NormalTerm.abstractIdx d zs i = d + (zs.length - 1 - zs.idxOf (i - d)) := by
  simp [NormalTerm.abstractIdx, Nat.not_lt.mpr hi]

/-- Abstract bound variables from `zs` at binder depth `d` in a `NormalTerm`. -/
def NormalTerm.abstractBVar (d : ℕ) (zs : List ℕ) : NormalTerm B F V → NormalTerm B F V
  | .lam τ body => .lam τ (NormalTerm.abstractBVar (d + 1) zs body)
  | .neutral (.bvar i) args =>
      .neutral (.bvar (NormalTerm.abstractIdx d zs i))
        (args.map (NormalTerm.abstractBVar d zs))
  | .neutral (.fvar X) args => .neutral (.fvar X) (args.map (NormalTerm.abstractBVar d zs))
  | .neutral (.const c) args => .neutral (.const c) (args.map (NormalTerm.abstractBVar d zs))

@[simp]
lemma NormalTerm.abstractBVar_lam (d : ℕ) (zs : List ℕ) (τ : SimpleType B)
    (body : NormalTerm B F V) :
    NormalTerm.abstractBVar d zs (.lam τ body) =
      .lam τ (NormalTerm.abstractBVar (d + 1) zs body) := by
  rw [NormalTerm.abstractBVar]

@[simp]
lemma NormalTerm.abstractBVar_neutral_bvar (d : ℕ) (zs : List ℕ) (i : ℕ)
    (args : List (NormalTerm B F V)) :
    NormalTerm.abstractBVar d zs (.neutral (.bvar i) args) =
      .neutral (.bvar (NormalTerm.abstractIdx d zs i))
        (args.map (NormalTerm.abstractBVar d zs)) := by
  rw [NormalTerm.abstractBVar]

@[simp]
lemma NormalTerm.abstractBVar_neutral_fvar (d : ℕ) (zs : List ℕ) (X : V)
    (args : List (NormalTerm B F V)) :
    NormalTerm.abstractBVar d zs (.neutral (.fvar X) args) =
      .neutral (.fvar X) (args.map (NormalTerm.abstractBVar d zs)) := by
  rw [NormalTerm.abstractBVar]

@[simp]
lemma NormalTerm.abstractBVar_neutral_const (d : ℕ) (zs : List ℕ) (c : F)
    (args : List (NormalTerm B F V)) :
    NormalTerm.abstractBVar d zs (.neutral (.const c) args) =
      .neutral (.const c) (args.map (NormalTerm.abstractBVar d zs)) := by
  rw [NormalTerm.abstractBVar]

@[simp]
lemma NormalTerm.size_abstractBVar (d : ℕ) (zs : List ℕ) :
    ∀ nt : NormalTerm B F V, (NormalTerm.abstractBVar d zs nt).size = nt.size
  | .lam τ body => by
    have hlt : body.size < (NormalTerm.lam τ body).size := by simp
    simp [NormalTerm.size_abstractBVar (d + 1) zs body]
  | .neutral h args => by
    have hmap : (args.map (NormalTerm.abstractBVar d zs)).map NormalTerm.size =
        args.map NormalTerm.size := by
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
      simp only [List.length_map] at hk₂
      simp only [List.getElem_map]
      have hlt := size_lt_neutral_of_mem (List.getElem_mem hk₂)
      exact NormalTerm.size_abstractBVar d zs args[k]
    cases h <;> simp [hmap]
termination_by nt => nt.size

@[simp]
lemma NormalTerm.fv_abstractBVar [DecidableEq V] (d : ℕ) (zs : List ℕ) :
    ∀ nt : NormalTerm B F V, (NormalTerm.abstractBVar d zs nt).fv = nt.fv
  | .lam τ body => by
    have hlt : body.size < (NormalTerm.lam τ body).size := by simp
    simp [NormalTerm.fv_abstractBVar (d + 1) zs body]
  | .neutral h args => by
    have hfold : ∀ as : List (NormalTerm B F V),
        (∀ a ∈ as, a.size < 1 + (args.map NormalTerm.size).sum) →
        (as.map (NormalTerm.abstractBVar d zs)).foldr (fun a acc ↦ a.fv ∪ acc) ∅ =
          as.foldr (fun a acc ↦ a.fv ∪ acc) ∅ := by
      intro as has
      induction as with
      | nil => rfl
      | cons a as iha =>
        have hlt_a := has a List.mem_cons_self
        simp only [List.map_cons, List.foldr_cons, NormalTerm.fv_abstractBVar d zs a,
          iha (fun b hb ↦ has b (List.mem_cons_of_mem _ hb))]
    have hlt : ∀ a ∈ args, a.size < 1 + (args.map NormalTerm.size).sum :=
      fun _ ha ↦ size_lt_neutral_of_mem ha
    cases h <;> simp [hfold args hlt]
termination_by nt => nt.size

/-- Typing preservation for `NormalTerm.abstractBVar` under `NormalTerm.BVarInSubset`. -/
lemma NormalTerm.WellTyped.abstractBVar {sig : Signature B F V}
    {Γ ζs : List (SimpleType B)} {zs : List ℕ}
    (hlen_zs : zs.length = ζs.length)
    (hzs : ∀ (k : ℕ) (hk : k < zs.length), Γ[zs[k]]? = some (ζs[k]'(hlen_zs ▸ hk)))
    {inner : List (SimpleType B)} {nt : NormalTerm B F V} {τ : SimpleType B}
    (hwt : NormalTerm.WellTyped sig (inner ++ Γ) nt τ)
    (hsub : NormalTerm.BVarInSubset zs inner.length nt) :
    NormalTerm.WellTyped sig (inner ++ ζs.reverse) (nt.abstractBVar inner.length zs) τ := by
  generalize hE : inner ++ Γ = E at hwt
  induction hwt generalizing inner with
  | @lam E τ₁ _ body _ ih =>
    subst hE
    simp only [NormalTerm.bVarInSubset_lam] at hsub
    simp only [NormalTerm.abstractBVar_lam]
    exact NormalTerm.WellTyped.lam (ih (inner := τ₁ :: inner) hsub rfl)
  | @neutral E ha τs δ args hh hlen_args hargs ih =>
    subst hE
    cases ha with
    | const c =>
      simp only [NormalTerm.bVarInSubset_neutral_const] at hsub
      simp only [NormalTerm.abstractBVar_neutral_const]
      refine NormalTerm.WellTyped.neutral (τs := τs) (δ := δ) hh (by simp [hlen_args])
        fun k hk ↦ ?_
      have hk' : k < args.length := by simpa using hk
      simpa using ih k hk' (hsub args[k] (List.getElem_mem hk')) rfl
    | fvar X =>
      simp only [NormalTerm.bVarInSubset_neutral_fvar] at hsub
      simp only [NormalTerm.abstractBVar_neutral_fvar]
      refine NormalTerm.WellTyped.neutral (τs := τs) (δ := δ) hh (by simp [hlen_args])
        fun k hk ↦ ?_
      have hk' : k < args.length := by simpa using hk
      simpa using ih k hk' (hsub args[k] (List.getElem_mem hk')) rfl
    | bvar i =>
      simp only [NormalTerm.bVarInSubset_neutral_bvar] at hsub
      simp only [NormalTerm.abstractBVar_neutral_bvar]
      rw [HeadAtom.hasType_bvar] at hh
      refine NormalTerm.WellTyped.neutral (τs := τs) (δ := δ) ?_ (by simp [hlen_args])
        fun k hk ↦ ?_
      · rw [HeadAtom.hasType_bvar]
        by_cases hi : i < inner.length
        · rw [NormalTerm.abstractIdx_lt _ zs hi]
          rw [List.getElem?_append_left hi] at hh ⊢
          exact hh
        · have hge : inner.length ≤ i := Nat.not_lt.mp hi
          have hmem : i - inner.length ∈ zs := Or.resolve_left hsub.1 hi
          have hidx_lt : zs.idxOf (i - inner.length) < zs.length :=
            List.idxOf_lt_length_iff.mpr hmem
          have hidx_ζ : zs.idxOf (i - inner.length) < ζs.length := hlen_zs ▸ hidx_lt
          rw [List.getElem?_append_right hge] at hh
          have hΓ := hzs (zs.idxOf (i - inner.length)) hidx_lt
          rw [List.getElem_idxOf hidx_lt, hh, Option.some.injEq] at hΓ
          rw [NormalTerm.abstractIdx_ge _ zs hge, List.getElem?_append_right (Nat.le_add_right _ _)]
          have hsub_len : inner.length + (zs.length - 1 - zs.idxOf (i - inner.length)) -
              inner.length = ζs.length - 1 - zs.idxOf (i - inner.length) := by omega
          rw [hsub_len, List.getElem?_reverse (by omega)]
          have hidx_eq : ζs.length - 1 - (ζs.length - 1 - zs.idxOf (i - inner.length)) =
              zs.idxOf (i - inner.length) := by omega
          rw [hidx_eq, List.getElem?_eq_getElem hidx_ζ, Option.some.injEq]
          exact hΓ.symm
      · have hk' : k < args.length := by simpa using hk
        simpa using ih k hk' (hsub.2 args[k] (List.getElem_mem hk')) rfl

lemma NormalTerm.WellTyped.abstractBVar_nil {sig : Signature B F V}
    {Γ ζs : List (SimpleType B)} {zs : List ℕ}
    (hlen_zs : zs.length = ζs.length)
    (hzs : ∀ (k : ℕ) (hk : k < zs.length), Γ[zs[k]]? = some (ζs[k]'(hlen_zs ▸ hk)))
    {nt : NormalTerm B F V} {τ : SimpleType B}
    (hwt : NormalTerm.WellTyped sig Γ nt τ)
    (hsub : NormalTerm.BVarInSubset zs 0 nt) :
    NormalTerm.WellTyped sig ζs.reverse (nt.abstractBVar 0 zs) τ :=
  NormalTerm.WellTyped.abstractBVar hlen_zs hzs (inner := []) hwt hsub

lemma map_add_one_append_reverse_range (xs : List ℕ) (d : ℕ) :
    (xs.map (· + d) ++ (List.range d).reverse).map (· + 1) ++ [0] =
      xs.map (· + (d + 1)) ++ (List.range (d + 1)).reverse := by
  simp only [List.map_append, List.map_map, List.append_assoc]
  congr 1
  rw [List.range_succ_eq_map, List.reverse_cons, List.map_reverse]

lemma instIdx_shift_of_lt (ws : List ℕ) (d i : ℕ) (hi : i < d) :
    NipkowTerm.instIdx (ws.map (· + d) ++ (List.range d).reverse) i = i := by
  have hilt : i < (ws.map (· + d) ++ (List.range d).reverse).length := by simp; omega
  rw [instIdx_lt _ i hilt, ← Option.some.injEq, ← List.getElem?_eq_getElem (by simp; omega)]
  have hsub : (ws.map (· + d) ++ (List.range d).reverse).length - 1 - i =
      ws.length + (d - 1 - i) := by simp; omega
  rw [hsub, List.getElem?_append_right (by simp)]
  simp only [List.length_map]
  rw [show ws.length + (d - 1 - i) - ws.length = d - 1 - i by omega,
    List.getElem?_reverse (by simp; omega), List.length_range,
    List.getElem?_eq_getElem (by simp; omega), List.getElem_range, Option.some.injEq]
  omega

lemma instIdx_shift_of_ge_lt (ws : List ℕ) (d k : ℕ) (hk : k < ws.length) :
    NipkowTerm.instIdx (ws.map (· + d) ++ (List.range d).reverse) (d + k) =
      ws[ws.length - 1 - k] + d := by
  have hilt : d + k < (ws.map (· + d) ++ (List.range d).reverse).length := by simp; omega
  rw [instIdx_lt _ (d + k) hilt, ← Option.some.injEq,
    ← List.getElem?_eq_getElem (by simp; omega)]
  have hsub : (ws.map (· + d) ++ (List.range d).reverse).length - 1 - (d + k) =
      ws.length - 1 - k := by simp; omega
  have hlt : ws.length - 1 - k < (ws.map (· + d)).length := by simp; omega
  rw [hsub, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, List.getElem_map]

lemma NormalTerm.instBVar_abstractBVar_gen (zs : List ℕ) :
    ∀ (d : ℕ) (nt : NormalTerm B F V),
      NormalTerm.BVarInSubset zs d nt →
      (nt.abstractBVar d zs).instBVar (zs.map (· + d) ++ (List.range d).reverse) = nt
  | d, .lam τ body, hsub => by
    simp only [NormalTerm.bVarInSubset_lam] at hsub
    simp only [NormalTerm.abstractBVar_lam, NormalTerm.instBVar_lam,
      map_add_one_append_reverse_range]
    congr 1
    exact NormalTerm.instBVar_abstractBVar_gen zs (d + 1) body hsub
  | d, .neutral (.const c) args, hsub => by
    simp only [NormalTerm.bVarInSubset_neutral_const] at hsub
    simp only [NormalTerm.abstractBVar_neutral_const, NormalTerm.instBVar_neutral_const]
    congr 1
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    simp only [List.getElem_map]
    have _hlt := size_lt_neutral_of_mem (List.getElem_mem hk₂)
    exact NormalTerm.instBVar_abstractBVar_gen zs d args[k] (hsub args[k] (List.getElem_mem hk₂))
  | d, .neutral (.fvar X) args, hsub => by
    simp only [NormalTerm.bVarInSubset_neutral_fvar] at hsub
    simp only [NormalTerm.abstractBVar_neutral_fvar, NormalTerm.instBVar_neutral_fvar]
    congr 1
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    simp only [List.getElem_map]
    have _hlt := size_lt_neutral_of_mem (List.getElem_mem hk₂)
    exact NormalTerm.instBVar_abstractBVar_gen zs d args[k] (hsub args[k] (List.getElem_mem hk₂))
  | d, .neutral (.bvar i) args, hsub => by
    simp only [NormalTerm.bVarInSubset_neutral_bvar] at hsub
    simp only [NormalTerm.abstractBVar_neutral_bvar, NormalTerm.instBVar_neutral_bvar]
    congr 1
    · congr 1
      by_cases hi : i < d
      · rw [NormalTerm.abstractIdx_lt d zs hi, instIdx_shift_of_lt zs d i hi]
      · have hge : d ≤ i := Nat.not_lt.mp hi
        have hmem : i - d ∈ zs := Or.resolve_left hsub.1 hi
        have hidx_lt : zs.idxOf (i - d) < zs.length := List.idxOf_lt_length_iff.mpr hmem
        rw [NormalTerm.abstractIdx_ge d zs hge,
          instIdx_shift_of_ge_lt zs d (zs.length - 1 - zs.idxOf (i - d)) (by omega)]
        have hidx_eq : zs.length - 1 - (zs.length - 1 - zs.idxOf (i - d)) = zs.idxOf (i - d) := by
          omega
        have hget : zs[zs.length - 1 - (zs.length - 1 - zs.idxOf (i - d))]'(by omega) = i - d := by
          rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hidx_eq,
            List.getElem?_eq_getElem hidx_lt, List.getElem_idxOf hidx_lt]
        rw [hget]
        omega
    · refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
      simp only [List.getElem_map]
      have _hlt := size_lt_neutral_of_mem (List.getElem_mem hk₂)
      exact NormalTerm.instBVar_abstractBVar_gen zs d args[k]
        (hsub.2 args[k] (List.getElem_mem hk₂))
termination_by _ nt => nt.size

lemma NormalTerm.instBVar_abstractBVar (zs : List ℕ) {nt : NormalTerm B F V}
    (hsub : NormalTerm.BVarInSubset zs 0 nt) :
    (nt.abstractBVar 0 zs).instBVar zs = nt := by
  simpa using NormalTerm.instBVar_abstractBVar_gen zs 0 nt hsub

lemma NormalTerm.instBVar_posInBoundVars_abstractBVar_gen (ws zs : List ℕ)
    (hsub_ws : ∀ z ∈ zs, z ∈ ws) :
    ∀ (d : ℕ) (nt : NormalTerm B F V),
      NormalTerm.BVarInSubset zs d nt →
      ((nt.abstractBVar d zs).instBVar
          ((posInBoundVars ws zs).map (· + d) ++ (List.range d).reverse)).instBVar
        (ws.map (· + d) ++ (List.range d).reverse) = nt
  | d, .lam τ body, hsub => by
    simp only [NormalTerm.bVarInSubset_lam] at hsub
    simp only [NormalTerm.abstractBVar_lam, NormalTerm.instBVar_lam,
      map_add_one_append_reverse_range]
    congr 1
    exact NormalTerm.instBVar_posInBoundVars_abstractBVar_gen ws zs hsub_ws (d + 1) body hsub
  | d, .neutral (.const c) args, hsub => by
    simp only [NormalTerm.bVarInSubset_neutral_const] at hsub
    simp only [NormalTerm.abstractBVar_neutral_const, NormalTerm.instBVar_neutral_const]
    congr 1
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    simp only [List.getElem_map]
    have _hlt := size_lt_neutral_of_mem (List.getElem_mem hk₂)
    exact NormalTerm.instBVar_posInBoundVars_abstractBVar_gen ws zs hsub_ws d args[k]
      (hsub args[k] (List.getElem_mem hk₂))
  | d, .neutral (.fvar X) args, hsub => by
    simp only [NormalTerm.bVarInSubset_neutral_fvar] at hsub
    simp only [NormalTerm.abstractBVar_neutral_fvar, NormalTerm.instBVar_neutral_fvar]
    congr 1
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    simp only [List.getElem_map]
    have _hlt := size_lt_neutral_of_mem (List.getElem_mem hk₂)
    exact NormalTerm.instBVar_posInBoundVars_abstractBVar_gen ws zs hsub_ws d args[k]
      (hsub args[k] (List.getElem_mem hk₂))
  | d, .neutral (.bvar i) args, hsub => by
    simp only [NormalTerm.bVarInSubset_neutral_bvar] at hsub
    simp only [NormalTerm.abstractBVar_neutral_bvar, NormalTerm.instBVar_neutral_bvar]
    congr 1
    · congr 1
      by_cases hi : i < d
      · rw [NormalTerm.abstractIdx_lt d zs hi, instIdx_shift_of_lt _ d i hi,
          instIdx_shift_of_lt ws d i hi]
      · have hge : d ≤ i := Nat.not_lt.mp hi
        have hmem : i - d ∈ zs := Or.resolve_left hsub.1 hi
        have hidx_zs : zs.idxOf (i - d) < zs.length := List.idxOf_lt_length_iff.mpr hmem
        have hpos_def : posInBoundVars ws zs =
            zs.map (fun z ↦ ws.length - 1 - ws.idxOf z) := rfl
        have hpos_len : (posInBoundVars ws zs).length = zs.length := by
          rw [hpos_def, List.length_map]
        rw [NormalTerm.abstractIdx_ge d zs hge,
          instIdx_shift_of_ge_lt (posInBoundVars ws zs) d
            (zs.length - 1 - zs.idxOf (i - d)) (by omega)]
        have h1 : (posInBoundVars ws zs).length - 1 - (zs.length - 1 - zs.idxOf (i - d)) =
            zs.idxOf (i - d) := by omega
        have hpos_k : (posInBoundVars ws zs)[
            (posInBoundVars ws zs).length - 1 - (zs.length - 1 - zs.idxOf (i - d))]'(by
              omega) = ws.length - 1 - ws.idxOf (i - d) := by
          rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), h1, hpos_def,
            List.getElem?_map, List.getElem?_eq_getElem hidx_zs]
          simp [List.getElem_idxOf hidx_zs]
        have hidx_ws : ws.idxOf (i - d) < ws.length :=
          List.idxOf_lt_length_iff.mpr (hsub_ws (i - d) hmem)
        have h_add_comm :
            (posInBoundVars ws zs)[(posInBoundVars ws zs).length - 1 -
                (zs.length - 1 - zs.idxOf (i - d))]'(by omega) + d =
              d + (ws.length - 1 - ws.idxOf (i - d)) := by
          rw [hpos_k]; omega
        rw [h_add_comm, instIdx_shift_of_ge_lt ws d (ws.length - 1 - ws.idxOf (i - d)) (by omega)]
        have hidx_eq : ws.length - 1 - (ws.length - 1 - ws.idxOf (i - d)) = ws.idxOf (i - d) := by
          omega
        have hget : ws[ws.length - 1 - (ws.length - 1 - ws.idxOf (i - d))]'(by omega) = i - d := by
          rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hidx_eq,
            List.getElem?_eq_getElem hidx_ws, List.getElem_idxOf hidx_ws]
        rw [hget]
        omega
    · refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
      simp only [List.getElem_map]
      have _hlt := size_lt_neutral_of_mem (List.getElem_mem hk₂)
      exact NormalTerm.instBVar_posInBoundVars_abstractBVar_gen ws zs hsub_ws d args[k]
        (hsub.2 args[k] (List.getElem_mem hk₂))
termination_by _ nt => nt.size

lemma NormalTerm.instBVar_posInBoundVars_abstractBVar (ws zs : List ℕ)
    (hsub_ws : ∀ z ∈ zs, z ∈ ws) {nt : NormalTerm B F V}
    (hsub : NormalTerm.BVarInSubset zs 0 nt) :
    ((nt.abstractBVar 0 zs).instBVar (posInBoundVars ws zs)).instBVar ws = nt := by
  simpa using NormalTerm.instBVar_posInBoundVars_abstractBVar_gen ws zs hsub_ws 0 nt hsub

end AbstractBVar

end Papers.arxiv_2507_13208
