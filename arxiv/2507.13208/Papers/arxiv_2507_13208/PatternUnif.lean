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

public import Papers.arxiv_2507_13208.FuzzySimilarity
public import Mathlib.Data.Multiset.DershowitzManna

import Mathlib.Tactic

/-!
# Higher-Order Pattern Operations, Substitutions, and Unification Configurations

This module develops operations on Nipkow higher-order patterns (`IsNipkowPattern`,
`NipkowTerm.lams`, `NipkowTerm.stripLams`, `NipkowTerm.instBVar`, `NipkowTerm.etaExpandFlex`),
capture-avoiding pattern substitutions (`PatternSubst`, `NipkowTerm.subst`, `compPatternSubst`),
typed pattern unification equations and problems (`PatternUnifEq`, `PatternUnifProb`), unification
configurations (`UnifConfig`), and the well-founded Dershowitz–Manna lexicographic termination
measure (`UnifMeasure`, `UnifMeasureLT`, `wellFounded_unifMeasureLT`).

## Main declarations

- `IsNipkowPattern`, `NipkowTerm.lams`, `NipkowTerm.stripLams`, `NipkowTerm.instBVar`,
  `NipkowTerm.etaExpandFlex`: higher-order pattern predicate, $\lambda$-spine manipulation,
  bound-variable instantiation, and $\eta$-expansion of flexible heads.
- `PatternSubst`, `idPatternSubst`, `singlePatternSubst`, `restrictPatternSubst`,
  `compPatternSubst`, `NipkowTerm.subst`, `IsWellTypedPatternSubst`, `IsPatternPatternSubst`:
  pattern substitutions preserving typing and the higher-order pattern property.
- `PatternUnifEq`, `PatternUnifProb`, `UnifConfig`, `UnifMeasure`, `UnifMeasureLT`,
  `wellFounded_unifMeasureLT`: typed pattern unification equations, problems, configurations,
  and well-founded complexity measure.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 2 (`\label{sect:prelim}`, lines 206–225, 348–355): `IsNipkowPattern`, `PatternSubst`,
  `NipkowTerm.subst`.
- Section 3 (`\label{sect:sim:unif}`, lines 381–386, 508–516): `PatternUnifEq`, `PatternUnifProb`,
  `UnifConfig`, `UnifMeasure`, `UnifMeasureLT`, `wellFounded_unifMeasureLT`.

## Formalization Notes

None in this module.
-/

universe u v w

@[expose] public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

/-! ### Local API Lemmas for Substitutions, Head Atoms, and `NipkowTerm` -/

section LocalApi

variable {B : Type u} {F : Type v} {V : Type w}

@[simp]
lemma idSubst_apply (X : V) : (idSubst : Subst B F V) X = fvar X := by rfl

@[simp]
lemma compSubst_apply (σ₁ σ₂ : Subst B F V) (X : V) :
    compSubst σ₁ σ₂ X = (σ₁ X).subst σ₂ := by rfl

@[simp]
lemma singleSubst_apply [DecidableEq V] (X : V) (t : Term B F V) (Y : V) :
    singleSubst X t Y = if Y = X then t else fvar Y := by simp [singleSubst]

@[simp]
lemma restrictSubst_apply [DecidableEq V] (V₀ : Finset V) (σ : Subst B F V) (X : V) :
    restrictSubst V₀ σ X = if X ∈ V₀ then σ X else fvar X := by rfl

@[simp]
lemma headAtom_fv_bvar (i : ℕ) : (HeadAtom.bvar i : HeadAtom F V).fv = ∅ :=
  by rfl

@[simp]
lemma headAtom_fv_fvar (X : V) : (HeadAtom.fvar X : HeadAtom F V).fv = {X} :=
  by rfl

@[simp]
lemma headAtom_fv_const (c : F) : (HeadAtom.const c : HeadAtom F V).fv = ∅ :=
  by rfl

@[simp]
lemma headAtom_toTerm_fv [DecidableEq V] (h : HeadAtom F V) :
    (h.toTerm : Term B F V).fv = h.fv := by
  cases h <;> rfl

@[simp]
lemma headAtom_toTerm_size (h : HeadAtom F V) :
    (h.toTerm : Term B F V).size = 1 := by
  cases h <;> rfl

@[simp]
lemma isRigid_bvar (i : ℕ) : IsRigid (HeadAtom.bvar i : HeadAtom F V) := trivial

@[simp]
lemma isRigid_const (c : F) : IsRigid (HeadAtom.const c : HeadAtom F V) := trivial

@[simp]
lemma not_isRigid_fvar (X : V) : ¬ IsRigid (HeadAtom.fvar X : HeadAtom F V) := not_false

lemma headAtom_fv_eq_empty_of_isRigid {h : HeadAtom F V} (hr : IsRigid h) :
    h.fv = ∅ := by
  cases h with
  | bvar _ | const _ => rfl
  | fvar _ => exact False.elim hr

/-- Higher-order pattern predicate on `NipkowTerm`: rigid heads have pattern arguments and every
flexible head `flex X xs` has pairwise distinct bound-variable arguments `xs.Nodup`. -/
def IsNipkowPattern : NipkowTerm B F V → Prop
  | .lam _ body => IsNipkowPattern body
  | .rigid h args => IsRigid h ∧ ∀ u ∈ args, IsNipkowPattern u
  | .flex _ xs => xs.Nodup

@[simp]
lemma isNipkowPattern_lam (τ : SimpleType B) (body : NipkowTerm B F V) :
    IsNipkowPattern (.lam τ body) ↔ IsNipkowPattern body := by
  rw [IsNipkowPattern]

@[simp]
lemma isNipkowPattern_rigid (h : HeadAtom F V) (args : List (NipkowTerm B F V)) :
    IsNipkowPattern (.rigid h args) ↔ IsRigid h ∧ ∀ u ∈ args, IsNipkowPattern u := by
  rw [IsNipkowPattern]

@[simp]
lemma isNipkowPattern_flex (X : V) (xs : List ℕ) :
    IsNipkowPattern (.flex (B := B) (F := F) X xs) ↔ xs.Nodup := by
  rw [IsNipkowPattern]

lemma nipkowTerm_toTerm_size_lam (τ : SimpleType B) (body : NipkowTerm B F V) :
    (NipkowTerm.lam τ body).toTerm.size = 1 + body.toTerm.size := by
  simp only [NipkowTerm.toTerm_lam, Term.size_lam]

lemma nipkowTerm_toTerm_size_rigid (h : HeadAtom F V) (args : List (NipkowTerm B F V)) :
    (NipkowTerm.rigid h args).toTerm.size = 1 + (args.map (Term.size ∘ NipkowTerm.toTerm)).sum := by
  simp only [NipkowTerm.toTerm_rigid, Term.size_apps, headAtom_toTerm_size, List.map_map]

lemma nipkowTerm_toTerm_size_flex (X : V) (xs : List ℕ) :
    (NipkowTerm.flex (B := B) (F := F) X xs).toTerm.size = 1 + xs.length := by
  simp only [NipkowTerm.toTerm_flex, Term.size_apps, Term.size_fvar, List.map_map,
    Function.comp_def, Term.size_bvar, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]

lemma nipkowTerm_toTerm_fv_lam [DecidableEq V] (τ : SimpleType B) (body : NipkowTerm B F V) :
    (NipkowTerm.lam τ body).toTerm.fv = body.toTerm.fv := by
  simp only [NipkowTerm.toTerm_lam, Term.fv_lam]

lemma nipkowTerm_toTerm_fv_rigid [DecidableEq V] (h : HeadAtom F V)
    (args : List (NipkowTerm B F V)) :
    (NipkowTerm.rigid h args).toTerm.fv =
      h.fv ∪ args.foldr (fun a acc ↦ a.toTerm.fv ∪ acc) ∅ := by
  simp only [NipkowTerm.toTerm_rigid, Term.fv_apps, headAtom_toTerm_fv]
  congr 1
  induction args with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.foldr_cons, ih]

lemma nipkowTerm_toTerm_fv_flex [DecidableEq V] (X : V) (xs : List ℕ) :
    (NipkowTerm.flex (B := B) (F := F) X xs).toTerm.fv = {X} := by
  simp only [NipkowTerm.toTerm_flex, Term.fv_apps, Term.fv_fvar]
  have hfold :
      (xs.map (Term.bvar : ℕ → Term B F V)).foldr (fun t acc ↦ t.fv ∪ acc) ∅ = ∅ := by
    induction xs with
    | nil => rfl
    | cons _ _ ih =>
      simp only [List.map_cons, List.foldr_cons, Term.fv_bvar, Finset.empty_union, ih]
  rw [hfold, Finset.union_empty]

private lemma nipkowTerm_toTerm_size_lt_rigid_of_mem {args : List (NipkowTerm B F V)}
    {a : NipkowTerm B F V} (ha : a ∈ args) :
    a.toTerm.size < 1 + (args.map (Term.size ∘ NipkowTerm.toTerm)).sum := by
  have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := Term.size ∘ NipkowTerm.toTerm) ha)
  dsimp [Function.comp] at hle
  omega

end LocalApi

/-! ### Pattern Substitutions and Operations on `NipkowTerm` -/

section NipkowOperations

variable {B : Type u} {F : Type v} {V : Type w}

/-- Iterated $\lambda$-abstraction on `NipkowTerm`. -/
def NipkowTerm.lams : List (SimpleType B) → NipkowTerm B F V → NipkowTerm B F V
  | [], body => body
  | τ :: τs, body => .lam τ (NipkowTerm.lams τs body)

@[simp]
lemma NipkowTerm.lams_nil (body : NipkowTerm B F V) : NipkowTerm.lams [] body = body :=
  by simp [NipkowTerm.lams]

@[simp]
lemma NipkowTerm.lams_cons (τ : SimpleType B) (τs : List (SimpleType B))
    (body : NipkowTerm B F V) :
    NipkowTerm.lams (τ :: τs) body = .lam τ (NipkowTerm.lams τs body) := by simp [NipkowTerm.lams]

@[simp]
lemma NipkowTerm.toTerm_lams (τs : List (SimpleType B)) (body : NipkowTerm B F V) :
    (NipkowTerm.lams τs body).toTerm = Term.lams τs body.toTerm := by
  induction τs with
  | nil => rfl
  | cons _ τs ih => simp [ih]

@[simp]
lemma NipkowTerm.isNipkowPattern_lams (τs : List (SimpleType B)) (body : NipkowTerm B F V) :
    IsNipkowPattern (NipkowTerm.lams τs body) ↔ IsNipkowPattern body := by
  induction τs with
  | nil => rfl
  | cons _ τs ih => simp [ih]

lemma NipkowTerm.WellTyped.lams {sig : Signature B F V} {Γ Δ : List (SimpleType B)}
    {body : NipkowTerm B F V} {τ : SimpleType B}
    (h : NipkowTerm.WellTyped sig (Δ.reverse ++ Γ) body τ) :
    NipkowTerm.WellTyped sig Γ (NipkowTerm.lams Δ body) (mkArrow Δ τ) := by
  induction Δ generalizing Γ with
  | nil => exact h
  | cons σ Δ ih =>
    apply NipkowTerm.WellTyped.lam
    apply ih
    simpa [List.append_assoc] using h

/-- Strip `n` outer $\lambda$-abstractions from a `NipkowTerm`. -/
def NipkowTerm.stripLams : ℕ → NipkowTerm B F V → NipkowTerm B F V
  | 0, t => t
  | n + 1, .lam _ body => NipkowTerm.stripLams n body
  | _ + 1, t => t

@[simp]
lemma NipkowTerm.stripLams_zero (t : NipkowTerm B F V) : NipkowTerm.stripLams 0 t = t :=
  by simp [NipkowTerm.stripLams]

@[simp]
lemma NipkowTerm.stripLams_succ_flex (n : ℕ) (H : V) (xs : List ℕ) :
    NipkowTerm.stripLams (n + 1) (.flex (B := B) (F := F) H xs) = .flex H xs := by
  simp [NipkowTerm.stripLams]

@[simp]
lemma NipkowTerm.stripLams_lams (τs : List (SimpleType B)) (body : NipkowTerm B F V) :
    NipkowTerm.stripLams τs.length (NipkowTerm.lams τs body) = body := by
  induction τs with
  | nil => rfl
  | cons _ τs ih => simp [NipkowTerm.stripLams, ih]

lemma NipkowTerm.fv_stripLams_subset [DecidableEq V] (n : ℕ) (t : NipkowTerm B F V) :
    (NipkowTerm.stripLams n t).toTerm.fv ⊆ t.toTerm.fv := by
  induction n generalizing t with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    cases t with
    | lam τ body =>
      simp only [NipkowTerm.stripLams, nipkowTerm_toTerm_fv_lam]
      exact ih body
    | rigid _ _ | flex _ _ => exact Finset.Subset.rfl

lemma NipkowTerm.WellTyped.stripLams {sig : Signature B F V} {Γ Δ : List (SimpleType B)}
    {t : NipkowTerm B F V} {τ : SimpleType B}
    (ht : NipkowTerm.WellTyped sig Γ t (mkArrow Δ τ)) :
    NipkowTerm.WellTyped sig (Δ.reverse ++ Γ) (NipkowTerm.stripLams Δ.length t) τ := by
  induction Δ generalizing Γ t with
  | nil => exact ht
  | cons σ Δ ih =>
    cases ht with
    | lam hbody =>
      simpa [NipkowTerm.stripLams, List.append_assoc] using ih hbody

lemma IsNipkowPattern.stripLams {t : NipkowTerm B F V} (ht : IsNipkowPattern t) (n : ℕ) :
    IsNipkowPattern (NipkowTerm.stripLams n t) := by
  induction n generalizing t with
  | zero => exact ht
  | succ n ih =>
    cases t with
    | lam _ body =>
      rw [isNipkowPattern_lam] at ht
      exact ih ht
    | rigid _ _ | flex _ _ => exact ht

/-- De Bruijn index remapping when instantiating `xs.length` bound variables by `xs`. -/
def NipkowTerm.instIdx (xs : List ℕ) (i : ℕ) : ℕ :=
  if hi : i < xs.length then xs[xs.length - 1 - i]'(by omega) else i - xs.length

/-- Instantiate `xs.length` bound variables (`i ↦ xs[xs.length - 1 - i]`) in a `NipkowTerm`. -/
def NipkowTerm.instBVar (xs : List ℕ) : NipkowTerm B F V → NipkowTerm B F V
  | .lam τ body => .lam τ (NipkowTerm.instBVar (xs.map (· + 1) ++ [0]) body)
  | .rigid (.bvar i) args =>
      .rigid (.bvar (NipkowTerm.instIdx xs i)) (args.map (NipkowTerm.instBVar xs))
  | .rigid (.const c) args => .rigid (.const c) (args.map (NipkowTerm.instBVar xs))
  | .rigid (.fvar X) args => .rigid (.fvar X) (args.map (NipkowTerm.instBVar xs))
  | .flex X ys => .flex X (ys.map (NipkowTerm.instIdx xs))

@[simp]
lemma NipkowTerm.instBVar_lam (xs : List ℕ) (τ : SimpleType B) (body : NipkowTerm B F V) :
    NipkowTerm.instBVar xs (.lam τ body) =
      .lam τ (NipkowTerm.instBVar (xs.map (· + 1) ++ [0]) body) := by
  rw [NipkowTerm.instBVar]

@[simp]
lemma NipkowTerm.instBVar_rigid_bvar (xs : List ℕ) (i : ℕ) (args : List (NipkowTerm B F V)) :
    NipkowTerm.instBVar xs (.rigid (.bvar i) args) =
      .rigid (.bvar (NipkowTerm.instIdx xs i)) (args.map (NipkowTerm.instBVar xs)) := by
  rw [NipkowTerm.instBVar]

@[simp]
lemma NipkowTerm.instBVar_rigid_const (xs : List ℕ) (c : F) (args : List (NipkowTerm B F V)) :
    NipkowTerm.instBVar xs (.rigid (.const c) args) =
      .rigid (.const c) (args.map (NipkowTerm.instBVar xs)) := by
  rw [NipkowTerm.instBVar]

@[simp]
lemma NipkowTerm.instBVar_rigid_fvar (xs : List ℕ) (X : V) (args : List (NipkowTerm B F V)) :
    NipkowTerm.instBVar xs (.rigid (.fvar X) args) =
      .rigid (.fvar X) (args.map (NipkowTerm.instBVar xs)) := by
  rw [NipkowTerm.instBVar]

@[simp]
lemma NipkowTerm.instBVar_flex (xs : List ℕ) (X : V) (ys : List ℕ) :
    NipkowTerm.instBVar xs (.flex (B := B) (F := F) X ys) =
      .flex X (ys.map (NipkowTerm.instIdx xs)) := by
  rw [NipkowTerm.instBVar]

@[simp]
lemma NipkowTerm.toTerm_size_instBVar (xs : List ℕ) :
    ∀ t : NipkowTerm B F V, (NipkowTerm.instBVar xs t).toTerm.size = t.toTerm.size
  | .lam τ body => by
    simp [toTerm_size_instBVar _ body]
  | .rigid h args => by
    have hmap : (args.map (NipkowTerm.instBVar xs)).map (Term.size ∘ NipkowTerm.toTerm) =
        args.map (Term.size ∘ NipkowTerm.toTerm) := by
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
      simp only [List.length_map] at hk₂
      simp only [List.getElem_map, Function.comp_apply]
      have hlt := nipkowTerm_toTerm_size_lt_rigid_of_mem (List.getElem_mem hk₂)
      exact toTerm_size_instBVar xs args[k]
    cases h <;>
      simp only [NipkowTerm.instBVar_rigid_bvar, NipkowTerm.instBVar_rigid_const,
        NipkowTerm.instBVar_rigid_fvar, nipkowTerm_toTerm_size_rigid, hmap]
  | .flex X ys => by
    simp only [NipkowTerm.instBVar_flex, nipkowTerm_toTerm_size_flex, List.length_map]
termination_by t => t.toTerm.size

@[simp]
lemma NipkowTerm.toTerm_fv_instBVar [DecidableEq V] (xs : List ℕ) :
    ∀ t : NipkowTerm B F V, (NipkowTerm.instBVar xs t).toTerm.fv = t.toTerm.fv
  | .lam τ body => by
    simp [toTerm_fv_instBVar _ body]
  | .rigid h args => by
    have hfold : ∀ (as : List (NipkowTerm B F V)),
        (∀ a ∈ as, a.toTerm.size < 1 + (args.map (Term.size ∘ NipkowTerm.toTerm)).sum) →
        (as.map (NipkowTerm.instBVar xs)).foldr (fun a acc ↦ a.toTerm.fv ∪ acc) ∅ =
          as.foldr (fun a acc ↦ a.toTerm.fv ∪ acc) ∅ := by
      intro as has
      induction as with
      | nil => rfl
      | cons a as iha =>
        have hlt_a := has a List.mem_cons_self
        simp only [List.map_cons, List.foldr_cons, toTerm_fv_instBVar xs a,
          iha (fun b hb ↦ has b (List.mem_cons_of_mem _ hb))]
    have hlt : ∀ a ∈ args, a.toTerm.size < 1 + (args.map (Term.size ∘ NipkowTerm.toTerm)).sum :=
      fun a ha ↦ nipkowTerm_toTerm_size_lt_rigid_of_mem ha
    cases h <;>
      simp only [NipkowTerm.instBVar_rigid_bvar, NipkowTerm.instBVar_rigid_const,
        NipkowTerm.instBVar_rigid_fvar, nipkowTerm_toTerm_fv_rigid, headAtom_fv_bvar,
        headAtom_fv_const, headAtom_fv_fvar, hfold args hlt]
  | .flex X ys => by
    simp only [NipkowTerm.instBVar_flex, nipkowTerm_toTerm_fv_flex]
termination_by t => t.toTerm.size

lemma IsNipkowPattern.instBVar {sig : Signature B F V} {Δ : List (SimpleType B)}
    {xs : List ℕ} (hxs : xs.Nodup) (hlen : xs.length = Δ.length)
    {t : NipkowTerm B F V} {τ : SimpleType B}
    (hwt : NipkowTerm.WellTyped sig Δ.reverse t τ)
    (ht : IsNipkowPattern t) : IsNipkowPattern (NipkowTerm.instBVar xs t) := by
  generalize hE : Δ.reverse = E at hwt
  induction hwt generalizing Δ xs with
  | @lam E τ₁ τ₂ body _ ih =>
    subst hE
    simp only [NipkowTerm.instBVar_lam, isNipkowPattern_lam] at ht ⊢
    have hxs' : (xs.map (· + 1) ++ [0]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hxs.map (fun _ _ h ↦ Nat.succ.inj h), List.nodup_singleton 0, ?_⟩
      intro a ha b hb
      simp only [List.mem_map] at ha
      simp only [List.mem_singleton] at hb
      obtain ⟨k, _, rfl⟩ := ha
      omega
    exact ih (Δ := Δ ++ [τ₁]) hxs' (by simp [hlen]) ht (by simp)
  | @rigid E ha τs δ args hr hh hlen_args _ ih =>
    subst hE
    simp only [isNipkowPattern_rigid] at ht
    have hsub : ∀ u ∈ args.map (NipkowTerm.instBVar xs), IsNipkowPattern u := by
      intro u hu
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
      exact ih k hk hxs hlen (ht.2 _ (List.getElem_mem hk)) rfl
    cases ha with
    | bvar i =>
      simp only [NipkowTerm.instBVar_rigid_bvar, isNipkowPattern_rigid]
      exact ⟨trivial, hsub⟩
    | const c =>
      simp only [NipkowTerm.instBVar_rigid_const, isNipkowPattern_rigid]
      exact ⟨trivial, hsub⟩
    | fvar _ => exact False.elim hr
  | @flex E X τs δ ys hX hlen_ys hys =>
    subst hE
    simp only [NipkowTerm.instBVar_flex, isNipkowPattern_flex] at ht ⊢
    rw [List.nodup_map_iff_inj_on ht]
    intro j₁ hj₁ j₂ hj₂ heq
    obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp hj₁
    obtain ⟨k₂, hk₂, rfl⟩ := List.mem_iff_getElem.mp hj₂
    have hlt1 : ys[k₁] < xs.length := by
      have hlook := hys k₁ hk₁
      by_contra hge
      rw [List.getElem?_eq_none (by simp; omega)] at hlook
      cases hlook
    have hlt2 : ys[k₂] < xs.length := by
      have hlook := hys k₂ hk₂
      by_contra hge
      rw [List.getElem?_eq_none (by simp; omega)] at hlook
      cases hlook
    simp only [NipkowTerm.instIdx] at heq
    split_ifs at heq
    have hpos := (List.Nodup.getElem_inj_iff hxs).mp heq
    omega

lemma NipkowTerm.WellTyped.instBVar {sig : Signature B F V} {Γ Δ : List (SimpleType B)}
    {xs : List ℕ} (hlen : xs.length = Δ.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (Δ[k]'(hlen ▸ hk)))
    {t : NipkowTerm B F V} {τ : SimpleType B}
    (ht : NipkowTerm.WellTyped sig Δ.reverse t τ) :
    NipkowTerm.WellTyped sig Γ (NipkowTerm.instBVar xs t) τ := by
  generalize hE : Δ.reverse = E at ht
  induction ht generalizing Γ Δ xs with
  | @lam E τ₁ τ₂ body _ ih =>
    subst hE
    simp only [NipkowTerm.instBVar_lam]
    apply NipkowTerm.WellTyped.lam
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
  | @rigid E ha τs δ args hr hh hlen_args _ ih =>
    subst hE
    cases ha with
    | bvar i =>
      rw [HeadAtom.hasType_bvar] at hh
      simp only [NipkowTerm.instBVar_rigid_bvar]
      refine NipkowTerm.WellTyped.rigid (τs := τs) (δ := δ) (isRigid_bvar _) ?_
        (by simp [hlen_args]) fun k hk ↦ ?_
      · simp only [HeadAtom.hasType_bvar, NipkowTerm.instIdx]
        split_ifs with hi
        · have hi_Δ : i < Δ.length := hlen ▸ hi
          rw [List.getElem?_reverse (by simpa using hi_Δ)] at hh
          have hΔ : Δ[Δ.length - 1 - i]'(by omega) = mkArrow τs (.base δ) := by
            rw [List.getElem?_eq_getElem (by omega)] at hh
            exact Option.some.inj hh
          have hΓ := hxs (xs.length - 1 - i) (by omega)
          have hidx_eq : Δ.length - 1 - i = xs.length - 1 - i := by omega
          have hΔ' : Δ[xs.length - 1 - i]'(by omega) = mkArrow τs (.base δ) := by
            simpa [hidx_eq] using hΔ
          rwa [hΔ'] at hΓ
        · exfalso
          rw [List.getElem?_eq_none (by simp; omega)] at hh
          cases hh
      · simpa using ih k (by simpa using hk) hlen hxs rfl
    | const c =>
      simp only [NipkowTerm.instBVar_rigid_const]
      refine NipkowTerm.WellTyped.rigid (τs := τs) (δ := δ) (isRigid_const c) hh
        (by simp [hlen_args]) fun k hk ↦ ?_
      simpa using ih k (by simpa using hk) hlen hxs rfl
    | fvar _ => exact False.elim hr
  | @flex E X τs δ ys hX hlen_ys hys =>
    subst hE
    simp only [NipkowTerm.instBVar_flex]
    refine NipkowTerm.WellTyped.flex hX (by simp [hlen_ys]) fun k hk ↦ ?_
    simp only [List.getElem_map, NipkowTerm.instIdx]
    have hk_ys : k < ys.length := by simpa using hk
    have hlook := hys k hk_ys
    split_ifs with hy
    · have hy_Δ : ys[k] < Δ.length := hlen ▸ hy
      rw [List.getElem?_reverse (by simpa using hy_Δ)] at hlook
      have hΔ : Δ[Δ.length - 1 - ys[k]]'(by omega) = τs[k]'(hlen_ys ▸ hk_ys) := by
        rw [List.getElem?_eq_getElem (by omega)] at hlook
        exact Option.some.inj hlook
      have hΓ := hxs (xs.length - 1 - ys[k]) (by omega)
      have hidx_eq : Δ.length - 1 - ys[k] = xs.length - 1 - ys[k] := by omega
      have hΔ' : Δ[xs.length - 1 - ys[k]]'(by omega) = τs[k]'(hlen_ys ▸ hk_ys) := by
        simpa [hidx_eq] using hΔ
      rwa [hΔ'] at hΓ
    · exfalso
      rw [List.getElem?_eq_none (by simp; omega)] at hlook
      cases hlook

/-- $\eta$-expansion of a flexible head `H` applied to bound variables `xs` at type `τ`. -/
def NipkowTerm.etaExpandFlex (H : V) (xs : List ℕ) (τ : SimpleType B) : NipkowTerm B F V :=
  NipkowTerm.lams τ.argTypes
    (.flex H (xs.map (· + τ.argTypes.length) ++ (List.range τ.argTypes.length).reverse))

lemma IsNipkowPattern.etaExpandFlex (H : V) {xs : List ℕ} (hxs : xs.Nodup)
    (τ : SimpleType B) :
    IsNipkowPattern (NipkowTerm.etaExpandFlex (F := F) H xs τ) := by
  simp only [NipkowTerm.etaExpandFlex, NipkowTerm.isNipkowPattern_lams, isNipkowPattern_flex]
  rw [List.nodup_append]
  refine ⟨hxs.map (fun _ _ h ↦ Nat.add_right_cancel h), List.nodup_reverse.mpr List.nodup_range, ?_⟩
  intro a ha b hb
  simp only [List.mem_map] at ha
  simp only [List.mem_reverse, List.mem_range] at hb
  obtain ⟨x, _, rfl⟩ := ha
  omega

lemma NipkowTerm.WellTyped.etaExpandFlex {sig : Signature B F V} {Γ : List (SimpleType B)}
    {H : V} {τs : List (SimpleType B)} {τ : SimpleType B}
    (hH : sig.varType H = mkArrow τs τ)
    {xs : List ℕ} (hlen : xs.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (τs[k]'(hlen ▸ hk))) :
    NipkowTerm.WellTyped sig Γ (NipkowTerm.etaExpandFlex (F := F) H xs τ) τ := by
  suffices h : NipkowTerm.WellTyped sig Γ (NipkowTerm.etaExpandFlex (F := F) H xs τ)
      (mkArrow τ.argTypes (.base τ.target)) by
    rwa [mkArrow_argTypes_target] at h
  simp only [NipkowTerm.etaExpandFlex]
  apply NipkowTerm.WellTyped.lams
  let r := τ.argTypes.length
  have hH' : sig.varType H = mkArrow (τs ++ τ.argTypes) (.base τ.target) := by
    rw [hH, mkArrow_append, mkArrow_argTypes_target]
  have hlen' : (xs.map (· + r) ++ (List.range r).reverse).length = (τs ++ τ.argTypes).length := by
    simp [hlen, r]
  refine NipkowTerm.WellTyped.flex hH' hlen' fun k hk ↦ ?_
  have hk_add : k < xs.length + r := by simpa [r] using hk
  rcases Nat.lt_or_ge k xs.length with hlt | hge
  · have h1 : (xs.map (· + r) ++ (List.range r).reverse)[k] = xs[k] + r := by
      rw [List.getElem_append_left (by simpa using hlt), List.getElem_map]
    have h2 : (τs ++ τ.argTypes)[k]'(hlen' ▸ hk) = τs[k]'(hlen ▸ hlt) :=
      List.getElem_append_left (hlen ▸ hlt)
    rw [h1, h2, List.getElem?_append_right (by simp [r])]
    have hsub : xs[k] + r - τ.argTypes.reverse.length = xs[k] := by simp [r]
    rw [hsub]
    exact hxs k hlt
  · have hk_sub : k - xs.length < r := by omega
    have h1 : (xs.map (· + r) ++ (List.range r).reverse)[k] = r - 1 - (k - xs.length) := by
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.getElem_reverse, List.getElem_range, List.length_range]
    have h2 : (τs ++ τ.argTypes)[k]'(hlen' ▸ hk) = τ.argTypes[k - xs.length]'(by omega) := by
      rw [List.getElem_append_right (hlen ▸ hge)]
      congr 1; omega
    rw [h1, h2, List.getElem?_append_left (by simp [r]; omega),
      List.getElem?_reverse (by simp [r]; omega)]
    rw [List.getElem?_eq_getElem (by omega)]
    congr 2
    simp only [r]
    omega

/-- Finite-domain substitution on `NipkowTerm` (`none` means unmapped). -/
abbrev PatternSubst (B : Type u) (F : Type v) (V : Type w) := V → Option (NipkowTerm B F V)

/-- Identity pattern substitution. -/
def idPatternSubst : PatternSubst B F V := fun _ ↦ none

/-- Single-variable pattern substitution `{X ↦ t}`. -/
def singlePatternSubst [DecidableEq V] (X : V) (t : NipkowTerm B F V) : PatternSubst B F V :=
  fun Y ↦ if Y = X then some t else none

/-- Domain restriction of a pattern substitution to `V₀`. -/
def restrictPatternSubst [DecidableEq V] (V₀ : Finset V) (ϑ : PatternSubst B F V) :
    PatternSubst B F V :=
  fun X ↦ if X ∈ V₀ then ϑ X else none

/-- Convert a `PatternSubst` to a `Subst` on `Term`. -/
def PatternSubst.toSubst (ϑ : PatternSubst B F V) : Subst B F V :=
  fun X ↦ match ϑ X with
    | some t => t.toTerm
    | none => Term.fvar X

/-- Free variables introduced by `ϑ` on `V₀`. -/
def PatternSubst.fvOn [DecidableEq V] (V₀ : Finset V) (ϑ : PatternSubst B F V) : Finset V :=
  V₀.biUnion fun X ↦ match ϑ X with
    | some t => t.toTerm.fv
    | none => {X}

/-- Apply a pattern substitution `ϑ` to a `NipkowTerm`. -/
def NipkowTerm.subst (ϑ : PatternSubst B F V) : NipkowTerm B F V → NipkowTerm B F V
  | .lam τ body => .lam τ (body.subst ϑ)
  | .rigid h args => .rigid h (args.map (NipkowTerm.subst ϑ))
  | .flex X xs =>
      match ϑ X with
      | some t => NipkowTerm.instBVar xs (NipkowTerm.stripLams xs.length t)
      | none => .flex X xs

@[simp]
lemma NipkowTerm.subst_lam (ϑ : PatternSubst B F V) (τ : SimpleType B) (body : NipkowTerm B F V) :
    (NipkowTerm.lam τ body).subst ϑ = .lam τ (body.subst ϑ) := by
  rw [NipkowTerm.subst]

@[simp]
lemma NipkowTerm.subst_rigid (ϑ : PatternSubst B F V) (h : HeadAtom F V)
    (args : List (NipkowTerm B F V)) :
    (NipkowTerm.rigid h args).subst ϑ = .rigid h (args.map (NipkowTerm.subst ϑ)) := by
  rw [NipkowTerm.subst]

@[simp]
lemma NipkowTerm.subst_flex (ϑ : PatternSubst B F V) (X : V) (xs : List ℕ) :
    (NipkowTerm.flex (B := B) (F := F) X xs).subst ϑ =
      match ϑ X with
      | some t => NipkowTerm.instBVar xs (NipkowTerm.stripLams xs.length t)
      | none => .flex X xs := by
  simp [NipkowTerm.subst]

/-- Left-to-right composition of two pattern substitutions. -/
def compPatternSubst (ϑ₁ ϑ₂ : PatternSubst B F V) : PatternSubst B F V :=
  fun X ↦ match ϑ₁ X with
    | some t => some (t.subst ϑ₂)
    | none => ϑ₂ X

@[simp]
lemma NipkowTerm.subst_id : ∀ t : NipkowTerm B F V, t.subst idPatternSubst = t
  | .lam τ body => by
    simp [subst_id body]
  | .rigid h args => by
    have hmap : args.map (NipkowTerm.subst idPatternSubst) = args := by
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
      simp only [List.getElem_map]
      have hlt := nipkowTerm_toTerm_size_lt_rigid_of_mem (List.getElem_mem hk₂)
      exact subst_id args[k]
    simp only [NipkowTerm.subst_rigid, hmap]
  | .flex X xs => by
    simp only [NipkowTerm.subst_flex]
    rfl
termination_by t => t.toTerm.size

/-- Well-typedness of a pattern substitution. -/
def IsWellTypedPatternSubst (sig : Signature B F V) (ϑ : PatternSubst B F V) : Prop :=
  ∀ X t, ϑ X = some t → NipkowTerm.WellTyped sig [] t (sig.varType X)

/-- Pattern-preservation property of a pattern substitution. -/
def IsPatternPatternSubst (ϑ : PatternSubst B F V) : Prop :=
  ∀ X t, ϑ X = some t → IsNipkowPattern t

lemma IsWellTypedPatternSubst.toSubst {sig : Signature B F V} {ϑ : PatternSubst B F V}
    (hϑ : IsWellTypedPatternSubst sig ϑ) : IsWellTypedSubst sig ϑ.toSubst := by
  intro X
  dsimp [PatternSubst.toSubst]
  cases h : ϑ X with
  | none => exact HasType.fvar
  | some t => exact (hϑ X t h).toTerm_hasType

lemma IsNipkowPattern.subst {sig : Signature B F V} {ϑ : PatternSubst B F V}
    (hwt : IsWellTypedPatternSubst sig ϑ) (hpat : IsPatternPatternSubst ϑ)
    {Γ : List (SimpleType B)} {t : NipkowTerm B F V} {τ : SimpleType B}
    (ht_wt : NipkowTerm.WellTyped sig Γ t τ) (ht : IsNipkowPattern t) :
    IsNipkowPattern (t.subst ϑ) := by
  induction ht_wt with
  | lam _ ih =>
    rw [isNipkowPattern_lam] at ht
    rw [NipkowTerm.subst_lam, isNipkowPattern_lam]
    exact ih ht
  | rigid hr hh hlen _ ih =>
    rw [isNipkowPattern_rigid] at ht
    rcases ht with ⟨_, hargs⟩
    simp only [NipkowTerm.subst_rigid, isNipkowPattern_rigid]
    refine ⟨hr, fun u hu ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    exact ih k hk (hargs _ (List.getElem_mem hk))
  | @flex Γ X τs δ xs hX hlen _ =>
    rw [isNipkowPattern_flex] at ht
    simp only [NipkowTerm.subst_flex]
    cases h : ϑ X with
    | none => simpa
    | some u =>
      have hu_wt : NipkowTerm.WellTyped sig [] u (mkArrow τs (.base δ)) := hX ▸ hwt X u h
      have hstrip := hu_wt.stripLams
      rw [List.append_nil, ← hlen] at hstrip
      exact ((hpat X u h).stripLams xs.length).instBVar ht hlen hstrip

lemma NipkowTerm.WellTyped.subst {sig : Signature B F V} {ϑ : PatternSubst B F V}
    (hϑ : IsWellTypedPatternSubst sig ϑ) {Γ : List (SimpleType B)}
    {t : NipkowTerm B F V} {τ : SimpleType B}
    (ht : NipkowTerm.WellTyped sig Γ t τ) :
    NipkowTerm.WellTyped sig Γ (t.subst ϑ) τ := by
  induction ht with
  | lam _ ih =>
    simp only [NipkowTerm.subst_lam]
    exact NipkowTerm.WellTyped.lam ih
  | rigid hr hh hlen _ ih =>
    simp only [NipkowTerm.subst_rigid]
    refine NipkowTerm.WellTyped.rigid hr hh (by simp [hlen]) fun k hk ↦ ?_
    simpa using ih k (by simpa using hk)
  | @flex Γ X τs δ xs hX hlen hxs =>
    simp only [NipkowTerm.subst_flex]
    cases h : ϑ X with
    | none => exact NipkowTerm.WellTyped.flex hX hlen hxs
    | some u =>
      have hu : NipkowTerm.WellTyped sig [] u (mkArrow τs (.base δ)) := hX ▸ hϑ X u h
      have hstrip := hu.stripLams (Δ := τs)
      rw [List.append_nil, ← hlen] at hstrip
      exact hstrip.instBVar (Γ := Γ) (Δ := τs) hlen hxs

lemma NipkowTerm.toTerm_fv_subst_subset [DecidableEq V] (ϑ : PatternSubst B F V) :
    ∀ {t : NipkowTerm B F V}, IsNipkowPattern t →
      (t.subst ϑ).toTerm.fv ⊆ PatternSubst.fvOn t.toTerm.fv ϑ
  | .lam τ body, ht => by
    rw [isNipkowPattern_lam] at ht
    simpa using NipkowTerm.toTerm_fv_subst_subset ϑ ht
  | .rigid h args, ht => by
    rw [isNipkowPattern_rigid] at ht
    rcases ht with ⟨hr, hargs⟩
    intro Y hY
    simp only [NipkowTerm.subst_rigid, nipkowTerm_toTerm_fv_rigid,
      headAtom_fv_eq_empty_of_isRigid hr, Finset.empty_union] at hY
    have hargs_fv : ∀ as : List (NipkowTerm B F V),
        (∀ a ∈ as, a.toTerm.size < 1 + (args.map (Term.size ∘ NipkowTerm.toTerm)).sum) →
        (∀ a ∈ as, IsNipkowPattern a) →
        Y ∈ (as.map (NipkowTerm.subst ϑ)).foldr (fun a acc ↦ a.toTerm.fv ∪ acc) ∅ →
        Y ∈ PatternSubst.fvOn (as.foldr (fun a acc ↦ a.toTerm.fv ∪ acc) ∅) ϑ := by
      intro as has hpat_as hmem
      induction as with
      | nil => simp at hmem
      | cons a as iha =>
        have hlt_a := has a List.mem_cons_self
        simp only [List.map_cons, List.foldr_cons, Finset.mem_union] at hmem
        simp only [PatternSubst.fvOn, List.foldr_cons, Finset.mem_biUnion, Finset.mem_union]
        rcases hmem with hmem | hmem
        · obtain ⟨X, hX, hYX⟩ := Finset.mem_biUnion.mp
            (NipkowTerm.toTerm_fv_subst_subset ϑ (hpat_as a List.mem_cons_self) hmem)
          exact ⟨X, Or.inl hX, hYX⟩
        · obtain ⟨X, hX, hYX⟩ := Finset.mem_biUnion.mp
            (iha (fun b hb ↦ has b (List.mem_cons_of_mem _ hb))
              (fun b hb ↦ hpat_as b (List.mem_cons_of_mem _ hb)) hmem)
          exact ⟨X, Or.inr hX, hYX⟩
    have hres := hargs_fv args (fun a ha ↦ nipkowTerm_toTerm_size_lt_rigid_of_mem ha) hargs hY
    simp only [PatternSubst.fvOn, nipkowTerm_toTerm_fv_rigid, headAtom_fv_eq_empty_of_isRigid hr,
      Finset.empty_union] at hres ⊢
    exact hres
  | .flex X xs, _ => by
    simp only [NipkowTerm.subst_flex]
    cases h : ϑ X with
    | none =>
      simp only [PatternSubst.fvOn, nipkowTerm_toTerm_fv_flex, Finset.singleton_biUnion, h]
      exact Finset.Subset.rfl
    | some u =>
      simp only [NipkowTerm.toTerm_fv_instBVar, PatternSubst.fvOn, nipkowTerm_toTerm_fv_flex,
        Finset.singleton_biUnion, h]
      exact NipkowTerm.fv_stripLams_subset xs.length u
termination_by t => t.toTerm.size

end NipkowOperations

/-! ### Pattern Unification Equations, Problems, and Configurations -/

section UnificationConfig

variable {B : Type u} {F : Type v} {V : Type w}

/-- A typed higher-order pattern unification equation `lhs ≃^? rhs` in Nipkow representation
(Section 3, line 381). -/
@[ext]
structure PatternUnifEq (sig : Signature B F V) where
  /-- Enclosing typing context of bound variables. -/
  ctx : List (SimpleType B)
  /-- Left-hand side higher-order pattern. -/
  lhs : NipkowTerm B F V
  /-- Right-hand side higher-order pattern. -/
  rhs : NipkowTerm B F V
  /-- Common simple type. -/
  ty : SimpleType B
  /-- Typing derivation for `lhs`. -/
  lhs_wt : lhs.WellTyped sig ctx ty
  /-- Typing derivation for `rhs`. -/
  rhs_wt : rhs.WellTyped sig ctx ty
  /-- Higher-order pattern property for `lhs`. -/
  lhs_pat : IsNipkowPattern lhs
  /-- Higher-order pattern property for `rhs`. -/
  rhs_pat : IsNipkowPattern rhs

/-- Embed a `PatternUnifEq` into a general `UnifEq`. -/
def PatternUnifEq.toUnifEq {sig : Signature B F V} (eq : PatternUnifEq sig) : UnifEq sig where
  ctx := eq.ctx
  lhs := eq.lhs.toTerm
  rhs := eq.rhs.toTerm
  ty := eq.ty
  lhs_wt := eq.lhs_wt.toTerm_hasType
  rhs_wt := eq.rhs_wt.toTerm_hasType

/-- Structural size `size(lhs) + size(rhs)` of a pattern unification equation. -/
def PatternUnifEq.size {sig : Signature B F V} (eq : PatternUnifEq sig) : ℕ :=
  eq.lhs.toTerm.size + eq.rhs.toTerm.size

/-- Free variables occurring in a pattern unification equation. -/
def PatternUnifEq.fv [DecidableEq V] {sig : Signature B F V} (eq : PatternUnifEq sig) : Finset V :=
  eq.lhs.toTerm.fv ∪ eq.rhs.toTerm.fv

/-- Swap the left- and right-hand sides of a pattern unification equation. -/
def PatternUnifEq.swap {sig : Signature B F V} (eq : PatternUnifEq sig) : PatternUnifEq sig where
  ctx := eq.ctx
  lhs := eq.rhs
  rhs := eq.lhs
  ty := eq.ty
  lhs_wt := eq.rhs_wt
  rhs_wt := eq.lhs_wt
  lhs_pat := eq.rhs_pat
  rhs_pat := eq.lhs_pat

/-- Apply a well-typed pattern-preserving substitution to a pattern unification equation. -/
def PatternUnifEq.subst {sig : Signature B F V} {ϑ : PatternSubst B F V}
    (hwt : IsWellTypedPatternSubst sig ϑ) (hpat : IsPatternPatternSubst ϑ)
    (eq : PatternUnifEq sig) : PatternUnifEq sig where
  ctx := eq.ctx
  lhs := eq.lhs.subst ϑ
  rhs := eq.rhs.subst ϑ
  ty := eq.ty
  lhs_wt := eq.lhs_wt.subst hwt
  rhs_wt := eq.rhs_wt.subst hwt
  lhs_pat := eq.lhs_pat.subst hwt hpat eq.lhs_wt
  rhs_pat := eq.rhs_pat.subst hwt hpat eq.rhs_wt

/-- Predicate testing whether a `NipkowTerm` has a rigid head. -/
def NipkowTerm.isRigid : NipkowTerm B F V → Bool
  | .rigid _ _ => true
  | _ => false

/-- Predicate testing whether a `NipkowTerm` has a flexible head. -/
def NipkowTerm.isFlex : NipkowTerm B F V → Bool
  | .flex _ _ => true
  | _ => false

/-- Predicate testing whether an equation has a rigid LHS and a flexible RHS. -/
def PatternUnifEq.isRigidFlex {sig : Signature B F V} (eq : PatternUnifEq sig) : Bool :=
  eq.lhs.isRigid && eq.rhs.isFlex

/-- A finite higher-order pattern unification problem. -/
abbrev PatternUnifProb (sig : Signature B F V) := List (PatternUnifEq sig)

/-- Embed a `PatternUnifProb` into a general `UnifProb`. -/
def PatternUnifProb.toUnifProb {sig : Signature B F V} (P : PatternUnifProb sig) : UnifProb sig :=
  P.map PatternUnifEq.toUnifEq

/-- Free variables occurring in a pattern unification problem `P`. -/
def PatternUnifProb.fv [DecidableEq V] {sig : Signature B F V} (P : PatternUnifProb sig) :
    Finset V :=
  P.foldr (fun eq acc ↦ eq.fv ∪ acc) ∅

/-- Multiset `ms(P)` of equation sizes in `P` (Theorem 2, line 505). -/
def PatternUnifProb.sizeMultiset {sig : Signature B F V} (P : PatternUnifProb sig) : Multiset ℕ :=
  Multiset.ofList (P.map PatternUnifEq.size)

/-- Number of rigid-flex equations in `P` (`N₃` in Theorem 2, line 513). -/
def PatternUnifProb.rigidFlexCount {sig : Signature B F V} (P : PatternUnifProb sig) : ℕ :=
  P.countP PatternUnifEq.isRigidFlex

/-- Apply a well-typed pattern-preserving substitution to every equation in `P`. -/
def PatternUnifProb.subst {sig : Signature B F V} {ϑ : PatternSubst B F V}
    (hwt : IsWellTypedPatternSubst sig ϑ) (hpat : IsPatternPatternSubst ϑ)
    (P : PatternUnifProb sig) : PatternUnifProb sig :=
  P.map (PatternUnifEq.subst hwt hpat)

/-- Unification configuration `P; σ; deg` (tracking seen/fresh variables `used`) or failure `⊥`
(Section 3, lines 381–383, 516). -/
inductive UnifConfig (sig : Signature B F V) : Type _
  | running (prob : PatternUnifProb sig) (subst : Subst B F V)
      (deg : unitInterval) (used : Finset V) : UnifConfig sig
  | fail : UnifConfig sig

/-- Initial unification configuration `{s ≃^? t}; ε; 1` with `used = fv(s, t)`. -/
def UnifConfig.init [DecidableEq V] {sig : Signature B F V} (eq : PatternUnifEq sig) :
    UnifConfig sig :=
  .running [eq] idSubst 1 eq.fv

/-- Lexicographic complexity measure `⟨N₁, N₂, N₃⟩` on unification configurations
(Theorem 2, lines 508–516). -/
abbrev UnifMeasure := ℕ × Multiset ℕ × ℕ

/-- Complexity measure `cm(C) = ⟨P.fv.card, P.sizeMultiset, P.rigidFlexCount⟩` for a running
configuration and `⟨0, 0, 0⟩` for `fail` (Theorem 2, lines 510–516). -/
def UnifConfig.measure [DecidableEq V] {sig : Signature B F V} : UnifConfig sig → UnifMeasure
  | .running P _ _ _ => (P.fv.card, P.sizeMultiset, P.rigidFlexCount)
  | .fail => (0, 0, 0)

/-- Strict lexicographic ordering on `UnifMeasure`, using `Multiset.IsDershowitzMannaLT` on the
second component (Theorem 2, line 516). -/
def UnifMeasureLT : UnifMeasure → UnifMeasure → Prop :=
  Prod.Lex (· < ·) (Prod.Lex Multiset.IsDershowitzMannaLT (· < ·))

/-- Well-foundedness of `UnifMeasureLT` (Theorem 2, line 529). -/
theorem wellFounded_unifMeasureLT : WellFounded UnifMeasureLT :=
  WellFounded.prod_lex wellFounded_lt
    (WellFounded.prod_lex Multiset.wellFounded_isDershowitzMannaLT wellFounded_lt)

lemma NipkowTerm.stripLams_succ_lam (n : ℕ) (τ : SimpleType B) (body : NipkowTerm B F V) :
    NipkowTerm.stripLams (n + 1) (.lam τ body) = NipkowTerm.stripLams n body :=
  by simp [NipkowTerm.stripLams]

lemma NipkowTerm.etaExpandFlex_def (H : V) (xs : List ℕ) (τ : SimpleType B) :
    NipkowTerm.etaExpandFlex (F := F) H xs τ =
      let r := τ.argTypes.length
      NipkowTerm.lams τ.argTypes (.flex H (xs.map (· + r) ++ (List.range r).reverse)) :=
  by simp [NipkowTerm.etaExpandFlex]

lemma idPatternSubst_apply (X : V) : (idPatternSubst : PatternSubst B F V) X = none :=
  by rfl

lemma singlePatternSubst_apply [DecidableEq V] (X : V) (t : NipkowTerm B F V) (Y : V) :
    singlePatternSubst X t Y = if Y = X then some t else none := by rfl

lemma restrictPatternSubst_apply [DecidableEq V] (V₀ : Finset V) (ϑ : PatternSubst B F V) (X : V) :
    restrictPatternSubst V₀ ϑ X = if X ∈ V₀ then ϑ X else none := by simp [restrictPatternSubst]

lemma compPatternSubst_apply (ϑ₁ ϑ₂ : PatternSubst B F V) (X : V) :
    compPatternSubst ϑ₁ ϑ₂ X = match ϑ₁ X with
      | some t => some (t.subst ϑ₂)
      | none => ϑ₂ X := by
  simp only [compPatternSubst]

lemma PatternSubst.fvOn_def [DecidableEq V] (V₀ : Finset V) (ϑ : PatternSubst B F V) :
    PatternSubst.fvOn V₀ ϑ = V₀.biUnion fun X ↦ match ϑ X with
      | some t => t.toTerm.fv
      | none => {X} := by
  simp only [PatternSubst.fvOn]

lemma PatternUnifEq.size_apply {sig : Signature B F V} (eq : PatternUnifEq sig) :
    eq.size = eq.lhs.toTerm.size + eq.rhs.toTerm.size := by simp [PatternUnifEq.size]

lemma PatternUnifEq.fv_apply [DecidableEq V] {sig : Signature B F V} (eq : PatternUnifEq sig) :
    eq.fv = eq.lhs.toTerm.fv ∪ eq.rhs.toTerm.fv := by simp [PatternUnifEq.fv]

lemma PatternUnifEq.swap_ctx {sig : Signature B F V} (eq : PatternUnifEq sig) :
    eq.swap.ctx = eq.ctx := by simp [PatternUnifEq.swap]

lemma PatternUnifEq.swap_lhs {sig : Signature B F V} (eq : PatternUnifEq sig) :
    eq.swap.lhs = eq.rhs := by simp [PatternUnifEq.swap]

lemma PatternUnifEq.swap_rhs {sig : Signature B F V} (eq : PatternUnifEq sig) :
    eq.swap.rhs = eq.lhs := by simp [PatternUnifEq.swap]

lemma PatternUnifEq.swap_ty {sig : Signature B F V} (eq : PatternUnifEq sig) :
    eq.swap.ty = eq.ty := by simp [PatternUnifEq.swap]

lemma PatternUnifEq.subst_ctx {sig : Signature B F V} {ϑ : PatternSubst B F V}
    (hwt : IsWellTypedPatternSubst sig ϑ) (hpat : IsPatternPatternSubst ϑ)
    (eq : PatternUnifEq sig) :
    (eq.subst hwt hpat).ctx = eq.ctx := by simp [PatternUnifEq.subst]

lemma PatternUnifEq.subst_lhs {sig : Signature B F V} {ϑ : PatternSubst B F V}
    (hwt : IsWellTypedPatternSubst sig ϑ) (hpat : IsPatternPatternSubst ϑ)
    (eq : PatternUnifEq sig) :
    (eq.subst hwt hpat).lhs = eq.lhs.subst ϑ := by simp [PatternUnifEq.subst]

lemma PatternUnifEq.subst_rhs {sig : Signature B F V} {ϑ : PatternSubst B F V}
    (hwt : IsWellTypedPatternSubst sig ϑ) (hpat : IsPatternPatternSubst ϑ)
    (eq : PatternUnifEq sig) :
    (eq.subst hwt hpat).rhs = eq.rhs.subst ϑ := by simp [PatternUnifEq.subst]

lemma PatternUnifEq.subst_ty {sig : Signature B F V} {ϑ : PatternSubst B F V}
    (hwt : IsWellTypedPatternSubst sig ϑ) (hpat : IsPatternPatternSubst ϑ)
    (eq : PatternUnifEq sig) :
    (eq.subst hwt hpat).ty = eq.ty := by simp [PatternUnifEq.subst]

lemma NipkowTerm.isRigid_lam (τ : SimpleType B) (body : NipkowTerm B F V) :
    NipkowTerm.isRigid (.lam τ body) = false := by simp [NipkowTerm.isRigid]

lemma NipkowTerm.isRigid_rigid (h : HeadAtom F V) (args : List (NipkowTerm B F V)) :
    NipkowTerm.isRigid (.rigid h args) = true := by simp [NipkowTerm.isRigid]

lemma NipkowTerm.isRigid_flex (X : V) (xs : List ℕ) :
    NipkowTerm.isRigid (.flex (B := B) (F := F) X xs) = false := by simp [NipkowTerm.isRigid]

lemma NipkowTerm.isFlex_lam (τ : SimpleType B) (body : NipkowTerm B F V) :
    NipkowTerm.isFlex (.lam τ body) = false := by simp [NipkowTerm.isFlex]

lemma NipkowTerm.isFlex_rigid (h : HeadAtom F V) (args : List (NipkowTerm B F V)) :
    NipkowTerm.isFlex (.rigid h args) = false := by simp [NipkowTerm.isFlex]

lemma NipkowTerm.isFlex_flex (X : V) (xs : List ℕ) :
    NipkowTerm.isFlex (.flex (B := B) (F := F) X xs) = true := by simp [NipkowTerm.isFlex]

lemma PatternUnifEq.isRigidFlex_apply {sig : Signature B F V} (eq : PatternUnifEq sig) :
    eq.isRigidFlex = (eq.lhs.isRigid && eq.rhs.isFlex) := by simp [PatternUnifEq.isRigidFlex]

lemma PatternUnifProb.fv_nil [DecidableEq V] {sig : Signature B F V} :
    PatternUnifProb.fv ([] : PatternUnifProb sig) = ∅ := by simp [PatternUnifProb.fv]

lemma PatternUnifProb.fv_cons [DecidableEq V] {sig : Signature B F V}
    (eq : PatternUnifEq sig) (P : PatternUnifProb sig) :
    PatternUnifProb.fv (eq :: P) = eq.fv ∪ PatternUnifProb.fv P := by simp [PatternUnifProb.fv]

lemma PatternUnifProb.sizeMultiset_def {sig : Signature B F V} (P : PatternUnifProb sig) :
    P.sizeMultiset = Multiset.ofList (P.map PatternUnifEq.size) :=
  by rfl

lemma PatternUnifProb.rigidFlexCount_def {sig : Signature B F V} (P : PatternUnifProb sig) :
    P.rigidFlexCount = P.countP PatternUnifEq.isRigidFlex := by rfl

lemma PatternUnifProb.subst_def {sig : Signature B F V} {ϑ : PatternSubst B F V}
    (hwt : IsWellTypedPatternSubst sig ϑ) (hpat : IsPatternPatternSubst ϑ)
    (P : PatternUnifProb sig) :
    P.subst hwt hpat = P.map (PatternUnifEq.subst hwt hpat) := by simp [PatternUnifProb.subst]

lemma UnifConfig.measure_running [DecidableEq V] {sig : Signature B F V}
    (P : PatternUnifProb sig) (σ : Subst B F V) (deg : unitInterval) (used : Finset V) :
    (UnifConfig.running P σ deg used).measure = (P.fv.card, P.sizeMultiset, P.rigidFlexCount) :=
  by simp [UnifConfig.measure]

lemma UnifConfig.measure_fail [DecidableEq V] {sig : Signature B F V} :
    (UnifConfig.fail : UnifConfig sig).measure = (0, 0, 0) := by simp [UnifConfig.measure]

lemma UnifMeasureLT_def :
    (UnifMeasureLT : UnifMeasure → UnifMeasure → Prop) =
      Prod.Lex (· < ·) (Prod.Lex Multiset.IsDershowitzMannaLT (· < ·)) := by simp [UnifMeasureLT]

end UnificationConfig

end Papers.arxiv_2507_13208
