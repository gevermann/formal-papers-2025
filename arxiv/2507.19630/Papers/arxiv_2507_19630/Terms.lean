module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Ayala-Rincón, Thaynara Arielly de
   Lima, Georg Ehling, Temur Kutsia, "Graded Quantitative Narrowing", arXiv:2507.19630,
   https://arxiv.org/abs/2507.19630. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Basic
public import Mathlib.ModelTheory.Syntax
public import Papers.arxiv_2507_19630.Quantale

import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Basic
import TauCeti.ModelTheory.Term.Substitution

/-!
# Graded Signatures, Terms, Positions, Linearity, and Grades

This module formalizes graded signatures, positions, subterms, replacement, ground and linear
terms, position and variable grades `∂_p(t)` and `∂_x(t)`, and the extended signature `ℱ'`
from Section 3 of *Graded Quantitative Narrowing* (`arXiv:2507.19630`), built directly on
Mathlib's `FirstOrder.Language.Term`.

## Main definitions

* `GradedSignature`: a `Φ`-graded signature equipping each function symbol with modal grades
  `Fin n → CBE Ω` (`main.tex:338-342`).
* `Position`, `posFinset`, `vposFinset`, `nvposFinset`, `subtermAt`, `replaceAt`: positions,
  variable/non-variable positions, subterms, and replacement (`main.tex:354-358`).
* `IsGround`, `IsLinear`: ground and linear terms (`main.tex:345`).
* `posGrade`, `varGrade`: position grade `∂_p(t)` and variable grade `∂_x(t)`
  (`main.tex:369-385`).
* `extLang`, `extSig`, `embedLHom`, `embedTerm`, `trueTerm`, `eqTerm`: extended signature `ℱ'`
  adding constant `true` and binary `=?` of modal arity `(𝟙, 𝟙)` (`main.tex:494-495`).

## Main results

* `isLinear_iff_pos`: equivalence between recursive linearity and unique variable occurrence.
* `nvposFinset_replaceAt`, `posFinset_subst_split`: position structure under replacement and
  substitution.
* `posGrade_replaceAt`, `posGrade_subst`, `posGrade_append`, `varGrade_subst`: algebraic laws
  for position and variable grades.
-/

public section

namespace Papers.arxiv_2507_19630

open FirstOrder FirstOrder.Language

universe u v w u'

/-! ### Graded Signatures (`main.tex:338-342`) -/

/-- A `Φ`-graded signature (`main.tex:338-342`): a first-order signature whose `n`-ary function
symbols each carry a tuple `Fin n → CBE Ω` of modal sensitivities. -/
structure GradedSignature (Ω : Type u) [Monoid Ω] [CompleteLattice Ω] [IsQuantale Ω] where
  /-- Underlying ranked first-order language. -/
  lang : FirstOrder.Language.{v, w}
  /-- Modal sensitivities (grades) of each function symbol's arguments. -/
  sensitivity : ∀ {n : ℕ}, lang.Functions n → Fin n → CBE Ω

/-! ### Positions, Subterms, Replacement, Size, Groundness, and Linearity -/

/-- A position in a term, encoded as a list of 0-based child indices (`main.tex:354-358`). -/
abbrev Position : Type := List ℕ

section Terms

variable {L : FirstOrder.Language.{v, w}} {V : Type u'}

/-- Boolean test for whether a term is a variable. -/
@[expose] def isVar : L.Term V → Bool
  | .var _ => true
  | .func _ _ => false

/-- Structural size (number of nodes) of a term, always at least `1`. -/
def termSize : L.Term V → ℕ
  | .var _ => 1
  | .func _ ts => 1 + ∑ i, termSize (ts i)

@[simp]
theorem termSize_var (x : V) : termSize (.var x : L.Term V) = 1 := by rfl

@[simp]
theorem termSize_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    termSize (.func f ts) = 1 + ∑ i, termSize (ts i) := by rfl

theorem termSize_pos (t : L.Term V) : 0 < termSize t := by
  cases t with
  | var _ => exact Nat.zero_lt_one
  | func _ _ => rw [termSize_func, Nat.add_comm]; exact Nat.succ_pos _

/-- The finite set of all valid positions `O(t)` in a term `t` (`main.tex:355`). -/
def posFinset : L.Term V → Finset Position
  | .var _ => {[]}
  | .func _ ts => insert [] (Finset.univ.biUnion fun i ↦ (posFinset (ts i)).image (i.val :: ·))

/-- Subterm `t|_p` at position `p`, returning `none` if `p ∉ O(t)` (`main.tex:357`). -/
def subtermAt (t : L.Term V) : Position → Option (L.Term V)
  | [] => some t
  | i :: p =>
      match t with
      | .var _ => none
      | @Term.func _ _ n _ ts => if h : i < n then subtermAt (ts ⟨i, h⟩) p else none

/-- Replacement `t[u]_p` of the subterm at position `p` by `u` (`main.tex:357`). -/
def replaceAt (t : L.Term V) : Position → L.Term V → L.Term V
  | [], u => u
  | i :: p, u =>
      match t with
      | .var x => .var x
      | .func f ts => .func f fun j ↦ if j.val = i then replaceAt (ts j) p u else ts j

/-- Helper test for whether an optional term is a variable. -/
@[expose] def isVarOpt : Option (L.Term V) → Bool
  | some (.var _) => true
  | _ => false

/-- Helper test for whether an optional term is a function application. -/
@[expose] def isFuncOpt : Option (L.Term V) → Bool
  | some (.func _ _) => true
  | _ => false

/-- The finite set of variable positions `O_V(t)` (`main.tex:358`). -/
def vposFinset (t : L.Term V) : Finset Position :=
  (posFinset t).filter fun p ↦ isVarOpt (subtermAt t p) = true

/-- The finite set of non-variable positions `O_F(t)` (`main.tex:358`). -/
def nvposFinset (t : L.Term V) : Finset Position :=
  (posFinset t).filter fun p ↦ isFuncOpt (subtermAt t p) = true

@[simp]
theorem posFinset_var (x : V) : posFinset (.var x : L.Term V) = {[]} := by rfl

@[simp]
theorem posFinset_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    posFinset (.func f ts) =
      insert [] (Finset.univ.biUnion fun i ↦ (posFinset (ts i)).image (i.val :: ·)) := by rfl

@[simp]
theorem nil_mem_posFinset (t : L.Term V) : [] ∈ posFinset t := by
  cases t with
  | var _ => simp only [posFinset_var, Finset.mem_singleton]
  | func _ _ => simp only [posFinset_func, Finset.mem_insert, true_or]

@[simp]
theorem subtermAt_nil (t : L.Term V) : subtermAt t [] = some t := by
  cases t <;> rfl

@[simp]
theorem subtermAt_var_cons (x : V) (i : ℕ) (p : Position) :
    subtermAt (.var x : L.Term V) (i :: p) = none := by rfl

theorem subtermAt_func_cons {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V)
    (i : ℕ) (p : Position) :
    subtermAt (.func f ts) (i :: p) =
      if h : i < n then subtermAt (ts ⟨i, h⟩) p else none := by rfl

@[simp]
theorem replaceAt_nil (t u : L.Term V) : replaceAt t [] u = u := by
  cases t <;> rfl

@[simp]
theorem replaceAt_var_cons (x : V) (i : ℕ) (p : Position) (u : L.Term V) :
    replaceAt (.var x : L.Term V) (i :: p) u = .var x := by rfl

theorem replaceAt_func_cons {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V)
    (i : ℕ) (p : Position) (u : L.Term V) :
    replaceAt (.func f ts) (i :: p) u =
      .func f fun j ↦ if j.val = i then replaceAt (ts j) p u else ts j := by rfl

theorem mem_posFinset_iff_isSome (t : L.Term V) (p : Position) :
    p ∈ posFinset t ↔ (subtermAt t p).isSome := by
  induction t generalizing p with
  | var x =>
    cases p with
    | nil => simp only [posFinset_var, Finset.mem_singleton, subtermAt_nil, Option.isSome_some]
    | cons i q =>
      simp only [posFinset_var, Finset.mem_singleton, reduceCtorEq, subtermAt_var_cons,
        Option.isSome_none]
  | func f ts ih =>
    cases p with
    | nil => simp only [nil_mem_posFinset, subtermAt_nil, Option.isSome_some]
    | cons i q =>
      simp only [posFinset_func, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq, subtermAt_func_cons]
      constructor
      · rintro ⟨j, q', hq', rfl, rfl⟩
        simp only [j.isLt, ↓reduceDIte]
        exact (ih j q').mp hq'
      · intro h
        split_ifs at h with hi
        · exact ⟨⟨i, hi⟩, q, (ih ⟨i, hi⟩ q).mpr h, rfl, rfl⟩
        · simp only [Option.isSome_none, Bool.false_eq_true] at h

theorem mem_posFinset_of_subtermAt_eq_some {t u : L.Term V} {p : Position}
    (h : subtermAt t p = some u) : p ∈ posFinset t :=
  (mem_posFinset_iff_isSome t p).mpr (by rw [h]; rfl)

theorem subtermAt_eq_some_of_mem_posFinset {t : L.Term V} {p : Position}
    (hp : p ∈ posFinset t) : ∃ u, subtermAt t p = some u :=
  Option.isSome_iff_exists.mp ((mem_posFinset_iff_isSome t p).mp hp)

theorem mem_vposFinset_iff (t : L.Term V) (p : Position) :
    p ∈ vposFinset t ↔ ∃ x, subtermAt t p = some (.var x) := by
  simp only [vposFinset, Finset.mem_filter, mem_posFinset_iff_isSome]
  cases h : subtermAt t p with
  | none =>
    simp only [Option.isSome_none, isVarOpt, Bool.false_eq_true, and_self, reduceCtorEq,
      exists_false]
  | some u =>
    cases u with
    | var x =>
      simp only [Option.isSome_some, isVarOpt, and_self, Option.some.injEq, Term.var.injEq,
        exists_eq']
    | func f ts =>
      simp only [Option.isSome_some, isVarOpt, Bool.false_eq_true, and_false, Option.some.injEq,
        reduceCtorEq, exists_false]

theorem mem_nvposFinset_iff (t : L.Term V) (p : Position) :
    p ∈ nvposFinset t ↔ ∃ (n : ℕ) (f : L.Functions n) (ts : Fin n → L.Term V),
      subtermAt t p = some (.func f ts) := by
  simp only [nvposFinset, Finset.mem_filter, mem_posFinset_iff_isSome]
  cases h : subtermAt t p with
  | none =>
    simp only [Option.isSome_none, isFuncOpt, Bool.false_eq_true, and_self, reduceCtorEq,
      exists_false]
  | some u =>
    cases u with
    | var x =>
      simp only [Option.isSome_some, isFuncOpt, Bool.false_eq_true, and_false, Option.some.injEq,
        reduceCtorEq, exists_false]
    | @func n f ts =>
      simp only [Option.isSome_some, isFuncOpt, and_self, true_iff]
      exact ⟨n, f, ts, rfl⟩

theorem vposFinset_subset_posFinset (t : L.Term V) : vposFinset t ⊆ posFinset t :=
  Finset.filter_subset _ _

theorem nvposFinset_subset_posFinset (t : L.Term V) : nvposFinset t ⊆ posFinset t :=
  Finset.filter_subset _ _

theorem nvposFinset_var (x : V) : nvposFinset (.var x : L.Term V) = ∅ := by
  ext p
  simp only [mem_nvposFinset_iff, Finset.notMem_empty, iff_false, not_exists]
  intro n f ts h
  cases p with
  | nil => simp only [subtermAt_nil, Option.some.injEq, reduceCtorEq] at h
  | cons i q => simp only [subtermAt_var_cons, reduceCtorEq] at h

theorem posFinset_prefix_closed {t : L.Term V} {p q : Position}
    (hp : p ∈ posFinset t) (hq : q <+: p) : q ∈ posFinset t := by
  induction t generalizing p q with
  | var x =>
    rw [posFinset_var, Finset.mem_singleton] at hp
    subst hp
    rw [List.prefix_nil] at hq
    subst hq
    exact nil_mem_posFinset _
  | func f ts ih =>
    cases q with
    | nil => exact nil_mem_posFinset _
    | cons i q' =>
      rcases hq with ⟨r, hr⟩
      subst hr
      simp only [List.cons_append, mem_posFinset_iff_isSome, subtermAt_func_cons] at hp ⊢
      split_ifs at hp with hi
      · simp only [hi, ↓reduceDIte]
        exact (mem_posFinset_iff_isSome _ _).mp
          (ih ⟨i, hi⟩ ((mem_posFinset_iff_isSome _ _).mpr hp) ⟨r, rfl⟩)
      · simp only [Option.isSome_none, Bool.false_eq_true] at hp

theorem subtermAt_append {t u : L.Term V} {p q : Position}
    (hp : subtermAt t p = some u) : subtermAt t (p ++ q) = subtermAt u q := by
  induction t generalizing p with
  | var x =>
    cases p with
    | nil =>
      simp only [subtermAt_nil, Option.some.injEq] at hp
      subst hp; rfl
    | cons _ _ => simp only [subtermAt_var_cons, reduceCtorEq] at hp
  | func f ts ih =>
    cases p with
    | nil =>
      simp only [subtermAt_nil, Option.some.injEq] at hp
      subst hp; rfl
    | cons i p' =>
      simp only [subtermAt_func_cons] at hp
      split_ifs at hp with hi
      simp only [List.cons_append, subtermAt_func_cons, hi, ↓reduceDIte]
      exact ih ⟨i, hi⟩ hp

theorem replaceAt_self {t u : L.Term V} {p : Position} (h : subtermAt t p = some u) :
    replaceAt t p u = t := by
  induction t generalizing p with
  | var x =>
    cases p with
    | nil => simp only [subtermAt_nil, Option.some.injEq] at h; rw [replaceAt_nil]; exact h.symm
    | cons _ _ => simp only [subtermAt_var_cons, reduceCtorEq] at h
  | func f ts ih =>
    cases p with
    | nil => simp only [subtermAt_nil, Option.some.injEq] at h; rw [replaceAt_nil]; exact h.symm
    | cons i p' =>
      simp only [subtermAt_func_cons] at h
      split_ifs at h with hi
      rw [replaceAt_func_cons]
      congr 1; funext j
      split_ifs with hj
      · have hj' : j = ⟨i, hi⟩ := Fin.ext hj
        subst hj'
        exact ih ⟨i, hi⟩ h
      · rfl

theorem subtermAt_replaceAt_self {t u : L.Term V} {p : Position} (hp : p ∈ posFinset t) :
    subtermAt (replaceAt t p u) p = some u := by
  induction t generalizing p with
  | var x =>
    rw [posFinset_var, Finset.mem_singleton] at hp; subst hp
    rw [replaceAt_nil, subtermAt_nil]
  | func f ts ih =>
    cases p with
    | nil => rw [replaceAt_nil, subtermAt_nil]
    | cons i p' =>
      rw [mem_posFinset_iff_isSome, subtermAt_func_cons] at hp
      split_ifs at hp with hi
      · rw [replaceAt_func_cons, subtermAt_func_cons]
        simp only [hi, ↓reduceDIte, ↓reduceIte]
        exact ih ⟨i, hi⟩ ((mem_posFinset_iff_isSome _ _).mpr hp)
      · simp only [Option.isSome_none, Bool.false_eq_true] at hp

theorem replaceAt_replaceAt_self {t u v : L.Term V} {p : Position} (hp : p ∈ posFinset t) :
    replaceAt (replaceAt t p u) p v = replaceAt t p v := by
  induction t generalizing p with
  | var x =>
    rw [posFinset_var, Finset.mem_singleton] at hp; subst hp
    rw [replaceAt_nil, replaceAt_nil]
  | func f ts ih =>
    cases p with
    | nil => rw [replaceAt_nil, replaceAt_nil]
    | cons i p' =>
      rw [mem_posFinset_iff_isSome, subtermAt_func_cons] at hp
      split_ifs at hp with hi
      · rw [replaceAt_func_cons, replaceAt_func_cons, replaceAt_func_cons]
        congr 1; funext j
        split_ifs with hj
        · have hj' : j = ⟨i, hi⟩ := Fin.ext hj
          subst hj'
          exact ih ⟨i, hi⟩ ((mem_posFinset_iff_isSome _ _).mpr hp)
        · rfl
      · simp only [Option.isSome_none, Bool.false_eq_true] at hp

theorem replaceAt_append {t u v : L.Term V} {p q : Position}
    (hp : subtermAt t p = some u) :
    replaceAt t (p ++ q) v = replaceAt t p (replaceAt u q v) := by
  induction t generalizing p with
  | var x =>
    cases p with
    | nil =>
      simp only [subtermAt_nil, Option.some.injEq] at hp; subst hp
      rw [List.nil_append, replaceAt_nil]
    | cons _ _ => simp only [subtermAt_var_cons, reduceCtorEq] at hp
  | func f ts ih =>
    cases p with
    | nil =>
      simp only [subtermAt_nil, Option.some.injEq] at hp; subst hp
      rw [List.nil_append, replaceAt_nil]
    | cons i p' =>
      simp only [subtermAt_func_cons] at hp
      split_ifs at hp with hi
      simp only [List.cons_append, replaceAt_func_cons]
      congr 1; funext j
      split_ifs with hj
      · have hj' : j = ⟨i, hi⟩ := Fin.ext hj
        subst hj'
        exact ih ⟨i, hi⟩ hp
      · rfl

theorem subtermAt_replaceAt_of_not_prefix {t u : L.Term V} {p q : Position}
    (hp : ¬ p <+: q) (hq : ¬ q <+: p) :
    subtermAt (replaceAt t p u) q = subtermAt t q := by
  induction t generalizing p q with
  | var x =>
    cases p with
    | nil => exact absurd List.nil_prefix hp
    | cons i p' => rw [replaceAt_var_cons]
  | @func n f ts ih =>
    cases p with
    | nil => exact absurd List.nil_prefix hp
    | cons i p' =>
      cases q with
      | nil => exact absurd List.nil_prefix hq
      | cons j q' =>
        rw [replaceAt_func_cons, subtermAt_func_cons, subtermAt_func_cons]
        by_cases hj : j < n
        · simp only [hj, ↓reduceDIte]
          by_cases hji : j = i
          · subst hji
            change subtermAt (if j = j then replaceAt (ts ⟨j, hj⟩) p' u else ts ⟨j, hj⟩) q' = _
            simp only [↓reduceIte]
            apply ih ⟨j, hj⟩
            · intro h; exact hp (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
            · intro h; exact hq (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
          · change subtermAt (if j = i then replaceAt (ts ⟨j, hj⟩) p' u else ts ⟨j, hj⟩) q' = _
            simp only [hji, ↓reduceIte]
        · simp only [hj, ↓reduceDIte]

theorem nvposFinset_replaceAt {t u : L.Term V} {p : Position} (hp : p ∈ posFinset t) :
    nvposFinset (replaceAt t p u) =
      (nvposFinset t).filter (fun q ↦ ¬ p <+: q) ∪ (nvposFinset u).image (p ++ ·) := by
  ext q
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, mem_nvposFinset_iff]
  constructor
  · rintro ⟨n, f, ts, hq⟩
    by_cases hpq : p <+: q
    · right
      rcases hpq with ⟨r, rfl⟩
      refine ⟨r, ⟨n, f, ts, ?_⟩, rfl⟩
      have hs := subtermAt_append (subtermAt_replaceAt_self (u := u) hp) (q := r)
      rwa [hs] at hq
    · left
      by_cases hqp : q <+: p
      · rcases hqp with ⟨r, rfl⟩
        cases r with
        | nil =>
          simp only [List.append_nil] at hpq
          exact absurd (List.prefix_refl q) hpq
        | cons k r' =>
          have hsub : ∃ (m : ℕ) (g : L.Functions m) (us : Fin m → L.Term V),
              subtermAt t q = some (.func g us) := by
            obtain ⟨w, hw⟩ := subtermAt_eq_some_of_mem_posFinset
              (posFinset_prefix_closed hp ⟨k :: r', rfl⟩)
            cases w with
            | var x =>
              have happ := subtermAt_append hw (q := k :: r')
              rw [subtermAt_var_cons] at happ
              have hp' := (mem_posFinset_iff_isSome t (q ++ k :: r')).mp hp
              rw [happ] at hp'
              simp only [Option.isSome_none, Bool.false_eq_true] at hp'
            | @func m g us => exact ⟨m, g, us, hw⟩
          exact ⟨hsub, hpq⟩
      · rw [subtermAt_replaceAt_of_not_prefix hpq hqp] at hq
        exact ⟨⟨n, f, ts, hq⟩, hpq⟩
  · rintro (⟨⟨n, f, ts, hq⟩, hpq⟩ | ⟨r, ⟨n, f, ts, hr⟩, rfl⟩)
    · by_cases hqp : q <+: p
      · rcases hqp with ⟨r, rfl⟩
        cases r with
        | nil =>
          simp only [List.append_nil] at hpq
          exact absurd (List.prefix_refl q) hpq
        | cons k r' =>
          have hrep : replaceAt t (q ++ k :: r') u =
              replaceAt t q (replaceAt (.func f ts) (k :: r') u) := replaceAt_append hq
          rw [hrep, subtermAt_replaceAt_self (mem_posFinset_of_subtermAt_eq_some hq),
            replaceAt_func_cons]
          exact ⟨n, f, _, rfl⟩
      · rw [subtermAt_replaceAt_of_not_prefix hpq hqp]
        exact ⟨n, f, ts, hq⟩
    · have hs := subtermAt_append (subtermAt_replaceAt_self (u := u) hp) (q := r)
      rw [hs]
      exact ⟨n, f, ts, hr⟩

/-! ### Substitution Interaction with Positions, Subterms, Replacement, and Variables -/

theorem subtermAt_subst {t : L.Term V} {p : Position} {W : Type*} (σ : V → L.Term W)
    (hp : p ∈ posFinset t) :
    subtermAt (t.subst σ) p = (subtermAt t p).map (fun s ↦ s.subst σ) := by
  induction t generalizing p with
  | var x =>
    rw [posFinset_var, Finset.mem_singleton] at hp; subst hp
    rw [subtermAt_nil, subtermAt_nil]; rfl
  | func f ts ih =>
    cases p with
    | nil => rw [subtermAt_nil, subtermAt_nil]; rfl
    | cons i p' =>
      rw [mem_posFinset_iff_isSome, subtermAt_func_cons] at hp
      split_ifs at hp with hi
      · simp only [Term.subst, subtermAt_func_cons, hi, ↓reduceDIte]
        exact ih ⟨i, hi⟩ ((mem_posFinset_iff_isSome _ _).mpr hp)
      · simp only [Option.isSome_none, Bool.false_eq_true] at hp

theorem posFinset_subset_subst {t : L.Term V} {W : Type*} (σ : V → L.Term W) :
    posFinset t ⊆ posFinset (t.subst σ) := by
  intro p hp
  rw [mem_posFinset_iff_isSome, subtermAt_subst σ hp, Option.isSome_map]
  exact (mem_posFinset_iff_isSome t p).mp hp

theorem nvposFinset_subset_subst {t : L.Term V} {W : Type*} (σ : V → L.Term W) :
    nvposFinset t ⊆ nvposFinset (t.subst σ) := by
  intro p hp
  rw [mem_nvposFinset_iff] at hp ⊢
  rcases hp with ⟨n, f, ts, hsub⟩
  have hmem := mem_posFinset_of_subtermAt_eq_some hsub
  rw [subtermAt_subst σ hmem, hsub]
  exact ⟨n, f, fun i ↦ (ts i).subst σ, rfl⟩

theorem subst_replaceAt {t u : L.Term V} {p : Position} {W : Type*} (σ : V → L.Term W)
    (hp : p ∈ posFinset t) :
    (replaceAt t p u).subst σ = replaceAt (t.subst σ) p (u.subst σ) := by
  induction t generalizing p with
  | var x =>
    rw [posFinset_var, Finset.mem_singleton] at hp; subst hp
    rw [replaceAt_nil, replaceAt_nil]
  | func f ts ih =>
    cases p with
    | nil => rw [replaceAt_nil, replaceAt_nil]
    | cons i p' =>
      rw [mem_posFinset_iff_isSome, subtermAt_func_cons] at hp
      split_ifs at hp with hi
      · simp only [replaceAt_func_cons, Term.subst]
        congr 1; funext j
        split_ifs with hj
        · have hj' : j = ⟨i, hi⟩ := Fin.ext hj
          subst hj'
          exact ih ⟨i, hi⟩ ((mem_posFinset_iff_isSome _ _).mpr hp)
        · rfl
      · simp only [Option.isSome_none, Bool.false_eq_true] at hp

theorem posFinset_subst_split {t : L.Term V} {W : Type*} (σ : V → L.Term W) {p : Position}
    (hp : p ∈ posFinset (t.subst σ)) :
    p ∈ nvposFinset t ∨
      ∃ q p' x, q ∈ vposFinset t ∧ subtermAt t q = some (.var x) ∧
        p = q ++ p' ∧ p' ∈ posFinset (σ x) := by
  induction t generalizing p with
  | var x =>
    right
    exact ⟨[], p, x, (mem_vposFinset_iff _ _).mpr ⟨x, rfl⟩, rfl, rfl, hp⟩
  | func f ts ih =>
    cases p with
    | nil =>
      left
      exact (mem_nvposFinset_iff _ _).mpr ⟨_, f, ts, rfl⟩
    | cons i p' =>
      rw [mem_posFinset_iff_isSome, Term.subst, subtermAt_func_cons] at hp
      split_ifs at hp with hi
      · rcases ih ⟨i, hi⟩ ((mem_posFinset_iff_isSome _ _).mpr hp) with
            hnv | ⟨q, r, x, hv, hs, rfl, hr⟩
        · left
          rw [mem_nvposFinset_iff] at hnv ⊢
          rcases hnv with ⟨m, g, us, hsub⟩
          exact ⟨m, g, us, by simp only [subtermAt_func_cons, hi, ↓reduceDIte, hsub]⟩
        · right
          refine ⟨i :: q, r, x, ?_, ?_, rfl, hr⟩
          · exact (mem_vposFinset_iff _ _).mpr
              ⟨x, by simp only [subtermAt_func_cons, hi, ↓reduceDIte, hs]⟩
          · simp only [subtermAt_func_cons, hi, ↓reduceDIte, hs]
      · simp only [Option.isSome_none, Bool.false_eq_true] at hp

theorem subst_congr {t : L.Term V} {W : Type*} [DecidableEq V] {σ τ : V → L.Term W}
    (h : ∀ x ∈ t.varFinset, σ x = τ x) : t.subst σ = t.subst τ := by
  induction t with
  | var x => exact h x (by simp only [Term.varFinset, Finset.mem_singleton])
  | func f ts ih =>
    simp only [Term.subst]
    congr 1; funext i
    apply ih i
    intro x hx
    exact h x (by
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hx⟩)

theorem varFinset_subst [DecidableEq V] {W : Type*} [DecidableEq W]
    (t : L.Term V) (σ : V → L.Term W) :
    (t.subst σ).varFinset = t.varFinset.biUnion (fun x ↦ (σ x).varFinset) := by
  induction t with
  | var x => simp only [Term.subst, Term.varFinset, Finset.singleton_biUnion]
  | func f ts ih =>
    ext y
    simp only [Term.subst, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      rw [ih i, Finset.mem_biUnion] at hi
      rcases hi with ⟨x, hx, hy⟩
      exact ⟨x, ⟨i, hx⟩, hy⟩
    · rintro ⟨x, ⟨i, hx⟩, hy⟩
      refine ⟨i, ?_⟩
      rw [ih i, Finset.mem_biUnion]
      exact ⟨x, hx, hy⟩

theorem varFinset_relabel [DecidableEq V] {W : Type*} [DecidableEq W]
    (t : L.Term V) (g : V → W) :
    (t.relabel g).varFinset = t.varFinset.image g := by
  induction t with
  | var x => simp only [Term.relabel, Term.varFinset, Finset.image_singleton]
  | func f ts ih =>
    ext y
    simp only [Term.relabel, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨i, hi⟩
      rw [ih i, Finset.mem_image] at hi
      rcases hi with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨i, hx⟩, rfl⟩
    · rintro ⟨x, ⟨i, hx⟩, rfl⟩
      refine ⟨i, ?_⟩
      rw [ih i, Finset.mem_image]
      exact ⟨x, hx, rfl⟩

theorem mem_varFinset_iff_exists_subtermAt [DecidableEq V] (t : L.Term V) (x : V) :
    x ∈ t.varFinset ↔ ∃ p, subtermAt t p = some (.var x) := by
  induction t with
  | var y =>
    simp only [Term.varFinset, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], rfl⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => simp only [subtermAt_nil, Option.some.injEq, Term.var.injEq] at hp; exact hp.symm
      | cons _ _ => simp only [subtermAt_var_cons, reduceCtorEq] at hp
  | func f ts ih =>
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      rcases (ih i).mp hi with ⟨p, hp⟩
      exact ⟨i.val :: p, by simp only [subtermAt_func_cons, i.isLt, ↓reduceDIte, hp]⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => simp only [subtermAt_nil, Option.some.injEq, reduceCtorEq] at hp
      | cons i p' =>
        simp only [subtermAt_func_cons] at hp
        split_ifs at hp with hi
        exact ⟨⟨i, hi⟩, (ih ⟨i, hi⟩).mpr ⟨p', hp⟩⟩

theorem varFinset_subtermAt_subset [DecidableEq V] {t u : L.Term V} {p : Position}
    (h : subtermAt t p = some u) : u.varFinset ⊆ t.varFinset := by
  intro x hx
  rw [mem_varFinset_iff_exists_subtermAt] at hx ⊢
  rcases hx with ⟨q, hq⟩
  exact ⟨p ++ q, by rw [subtermAt_append h, hq]⟩

theorem varFinset_replaceAt_subset [DecidableEq V] {t u : L.Term V} {p : Position} :
    (replaceAt t p u).varFinset ⊆ t.varFinset ∪ u.varFinset := by
  induction t generalizing p with
  | var x =>
    cases p with
    | nil => exact Finset.subset_union_right
    | cons _ _ => exact Finset.subset_union_left
  | func f ts ih =>
    cases p with
    | nil => exact Finset.subset_union_right
    | cons i p' =>
      intro x hx
      simp only [replaceAt_func_cons, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hx
      rcases hx with ⟨j, hj⟩
      simp only [Finset.mem_union, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      split_ifs at hj with hji
      · rcases Finset.mem_union.mp (ih j hj) with h1 | h2
        · exact Or.inl ⟨j, h1⟩
        · exact Or.inr h2
      · exact Or.inl ⟨j, hj⟩

/-! ### Ground and Linear Terms (`main.tex:345`) -/

/-- A term is *ground* if it contains no variables (`main.tex:345`). -/
def IsGround [DecidableEq V] (t : L.Term V) : Prop :=
  t.varFinset = ∅

theorem isGround_subst [DecidableEq V] {t : L.Term V} (ht : IsGround t) (σ : V → L.Term V) :
    t.subst σ = t := by
  have h : t.subst σ = t.subst Term.var := by
    apply subst_congr
    intro x hx
    rw [ht] at hx
    exact absurd hx (Finset.notMem_empty x)
  rwa [Term.subst_var] at h

/-- A term is *linear* if no variable occurs more than once in it (`main.tex:345`). -/
def IsLinear [DecidableEq V] : L.Term V → Prop
  | .var _ => True
  | .func _ ts =>
      (∀ i, IsLinear (ts i)) ∧ ∀ i j, i ≠ j → Disjoint (ts i).varFinset (ts j).varFinset

theorem isLinear_var [DecidableEq V] (x : V) : IsLinear (.var x : L.Term V) := trivial

theorem isLinear_func_iff [DecidableEq V] {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    IsLinear (.func f ts : L.Term V) ↔
      (∀ i, IsLinear (ts i)) ∧ ∀ i j, i ≠ j → Disjoint (ts i).varFinset (ts j).varFinset :=
  Iff.rfl

theorem isLinear_of_isGround [DecidableEq V] {t : L.Term V} (hg : IsGround t) : IsLinear t := by
  induction t with
  | var x => trivial
  | func f ts ih =>
    have hempty : ∀ i, (ts i).varFinset = ∅ := by
      intro i
      apply Finset.subset_empty.mp
      rw [← hg]
      intro x hx
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hx⟩
    exact ⟨fun i ↦ ih i (hempty i),
      fun i j _ ↦ by rw [hempty i]; exact Finset.disjoint_empty_left _⟩

theorem isLinear_iff_pos [DecidableEq V] (t : L.Term V) :
    IsLinear t ↔
      ∀ p q x, subtermAt t p = some (.var x) → subtermAt t q = some (.var x) → p = q := by
  induction t with
  | var y =>
    constructor
    · intro _ p q x hp hq
      cases p <;> cases q
      · rfl
      · simp only [subtermAt_var_cons, reduceCtorEq] at hq
      · simp only [subtermAt_var_cons, reduceCtorEq] at hp
      · simp only [subtermAt_var_cons, reduceCtorEq] at hp
    · intro _; trivial
  | func f ts ih =>
    constructor
    · rintro ⟨hlin, hdisj⟩ p q x hp hq
      cases p with
      | nil => simp only [subtermAt_nil, Option.some.injEq, reduceCtorEq] at hp
      | cons i p' =>
        cases q with
        | nil => simp only [subtermAt_nil, Option.some.injEq, reduceCtorEq] at hq
        | cons j q' =>
          simp only [subtermAt_func_cons] at hp hq
          split_ifs at hp with hi
          split_ifs at hq with hj
          have hij : (⟨i, hi⟩ : Fin _) = ⟨j, hj⟩ := by
            by_contra hne
            have hxi : x ∈ (ts ⟨i, hi⟩).varFinset :=
              (mem_varFinset_iff_exists_subtermAt _ _).mpr ⟨p', hp⟩
            have hxj : x ∈ (ts ⟨j, hj⟩).varFinset :=
              (mem_varFinset_iff_exists_subtermAt _ _).mpr ⟨q', hq⟩
            exact Finset.disjoint_left.mp (hdisj _ _ hne) hxi hxj
          have hval : i = j := congrArg Fin.val hij
          subst hval
          congr 1
          exact (ih ⟨i, hi⟩).mp (hlin ⟨i, hi⟩) p' q' x hp hq
    · intro huniq
      refine ⟨fun i ↦ (ih i).mpr fun p q x hp hq ↦ ?_, fun i j hij ↦ ?_⟩
      · have heq := huniq (i.val :: p) (i.val :: q) x
          (by simp only [subtermAt_func_cons, i.isLt, ↓reduceDIte, hp])
          (by simp only [subtermAt_func_cons, i.isLt, ↓reduceDIte, hq])
        exact List.cons.inj heq |>.2
      · rw [Finset.disjoint_left]
        intro x hxi hxj
        rcases (mem_varFinset_iff_exists_subtermAt _ _).mp hxi with ⟨p, hp⟩
        rcases (mem_varFinset_iff_exists_subtermAt _ _).mp hxj with ⟨q, hq⟩
        have heq := huniq (i.val :: p) (j.val :: q) x
          (by simp only [subtermAt_func_cons, i.isLt, ↓reduceDIte, hp])
          (by simp only [subtermAt_func_cons, j.isLt, ↓reduceDIte, hq])
        exact hij (Fin.ext (List.cons.inj heq).1)

theorem isLinear_subtermAt [DecidableEq V] {t u : L.Term V} {p : Position}
    (ht : IsLinear t) (h : subtermAt t p = some u) : IsLinear u := by
  rw [isLinear_iff_pos] at ht ⊢
  intro q₁ q₂ x h1 h2
  have heq := ht (p ++ q₁) (p ++ q₂) x
    (by rw [subtermAt_append h, h1]) (by rw [subtermAt_append h, h2])
  exact List.append_cancel_left heq

theorem isLinear_relabel_of_injOn [DecidableEq V] {W : Type*} [DecidableEq W]
    {t : L.Term V} (ht : IsLinear t) {g : V → W}
    (hg : Set.InjOn g (t.varFinset : Set V)) : IsLinear (t.relabel g) := by
  induction t with
  | var _ => trivial
  | func f ts ih =>
    rcases ht with ⟨hlin, hdisj⟩
    refine ⟨fun i ↦ ih i (hlin i) (hg.mono fun x hx ↦ ?_), fun i j hij ↦ ?_⟩
    · simp only [Finset.mem_coe, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hx⟩
    · rw [varFinset_relabel, varFinset_relabel, Finset.disjoint_left]
      intro y hyi hyj
      rcases Finset.mem_image.mp hyi with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hyj with ⟨x₂, hx₂, heq⟩
      have hx₁t : x₁ ∈ (Term.func f ts).varFinset := by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, hx₁⟩
      have hx₂t : x₂ ∈ (Term.func f ts).varFinset := by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨j, hx₂⟩
      have hx12 : x₁ = x₂ := hg hx₁t hx₂t heq.symm
      subst hx12
      exact Finset.disjoint_left.mp (hdisj i j hij) hx₁ hx₂

theorem isLinear_replaceAt [DecidableEq V] {t u s : L.Term V} {p : Position}
    (ht : IsLinear t) (hu : IsLinear u) (hs : subtermAt t p = some s)
    (hdisj : Disjoint (t.varFinset \ s.varFinset) u.varFinset) :
    IsLinear (replaceAt t p u) := by
  induction t generalizing p with
  | var x =>
    cases p with
    | nil => rw [replaceAt_nil]; exact hu
    | cons _ _ => simp only [subtermAt_var_cons, reduceCtorEq] at hs
  | func f ts ih =>
    cases p with
    | nil => rw [replaceAt_nil]; exact hu
    | cons i p' =>
      simp only [subtermAt_func_cons] at hs
      split_ifs at hs with hi
      rcases ht with ⟨hlin, htd⟩
      rw [replaceAt_func_cons]
      refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
      · dsimp only
        split_ifs with hj
        · have hj' : j = ⟨i, hi⟩ := Fin.ext hj
          subst hj'
          apply ih ⟨i, hi⟩ (hlin ⟨i, hi⟩) hs
          refine hdisj.mono_left ?_
          intro x hx
          rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨?_, hx.2⟩
          simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨⟨i, hi⟩, hx.1⟩
        · exact hlin j
      · dsimp only
        by_cases hji : j.val = i
        · have hki : k.val ≠ i := fun h ↦ hjk (Fin.ext (hji.trans h.symm))
          simp only [hji, hki, ↓reduceIte]
          have hsub := varFinset_replaceAt_subset (t := ts j) (p := p') (u := u)
          refine (Finset.disjoint_union_left.mpr ⟨htd j k hjk, ?_⟩).mono_left hsub
          rw [Finset.disjoint_left]
          intro x hxu hxk
          have hxs : x ∉ s.varFinset := by
            intro hmem
            have hxj : x ∈ (ts j).varFinset := by
              have hj' : j = ⟨i, hi⟩ := Fin.ext hji
              subst hj'
              exact varFinset_subtermAt_subset hs hmem
            exact Finset.disjoint_left.mp (htd j k hjk) hxj hxk
          have hxt : x ∈ (Term.func f ts).varFinset \ s.varFinset := by
            rw [Finset.mem_sdiff]
            exact ⟨by simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
                      exact ⟨k, hxk⟩, hxs⟩
          exact Finset.disjoint_left.mp hdisj hxt hxu
        · by_cases hki : k.val = i
          · simp only [hji, hki, ↓reduceIte]
            have hsub := varFinset_replaceAt_subset (t := ts k) (p := p') (u := u)
            refine (Finset.disjoint_union_right.mpr ⟨htd j k hjk, ?_⟩).mono_right hsub
            rw [Finset.disjoint_left]
            intro x hxj hxu
            have hxs : x ∉ s.varFinset := by
              intro hmem
              have hxk : x ∈ (ts k).varFinset := by
                have hk' : k = ⟨i, hi⟩ := Fin.ext hki
                subst hk'
                exact varFinset_subtermAt_subset hs hmem
              exact Finset.disjoint_left.mp (htd j k hjk) hxj hxk
            have hxt : x ∈ (Term.func f ts).varFinset \ s.varFinset := by
              rw [Finset.mem_sdiff]
              exact ⟨by simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
                        exact ⟨j, hxj⟩, hxs⟩
            exact Finset.disjoint_left.mp hdisj hxt hxu
          · simp only [hji, hki, ↓reduceIte]
            exact htd j k hjk

theorem isLinear_subst_of_linear_disjoint [DecidableEq V] {W : Type*} [DecidableEq W]
    {t : L.Term V} (ht : IsLinear t) {σ : V → L.Term W}
    (hlin : ∀ x ∈ t.varFinset, IsLinear (σ x))
    (hdisj : ∀ x ∈ t.varFinset, ∀ y ∈ t.varFinset, x ≠ y →
      Disjoint (σ x).varFinset (σ y).varFinset) :
    IsLinear (t.subst σ) := by
  induction t with
  | var x =>
    exact hlin x (by simp only [Term.varFinset, Finset.mem_singleton])
  | func f ts ih =>
    rcases ht with ⟨htl, htd⟩
    have hsub : ∀ i, (ts i).varFinset ⊆ (Term.func f ts).varFinset := fun i x hx ↦ by
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hx⟩
    refine ⟨fun i ↦ ih i (htl i) (fun x hx ↦ hlin x (hsub i hx))
      (fun x hx y hy hxy ↦ hdisj x (hsub i hx) y (hsub i hy) hxy), fun i j hij ↦ ?_⟩
    rw [varFinset_subst, varFinset_subst, Finset.disjoint_left]
    intro w hwi hwj
    rcases Finset.mem_biUnion.mp hwi with ⟨x, hx, hwx⟩
    rcases Finset.mem_biUnion.mp hwj with ⟨y, hy, hwy⟩
    have hxy : x ≠ y := by
      rintro rfl
      exact Finset.disjoint_left.mp (htd i j hij) hx hy
    exact Finset.disjoint_left.mp (hdisj x (hsub i hx) y (hsub j hy) hxy) hwx hwy

theorem isLinear_subst_update_var [DecidableEq V] {t : L.Term V} {p : Position} {y : V}
    (ht : IsLinear t) (hp : subtermAt t p = some (.var y))
    {τ τ' : V → L.Term V} (hagree : ∀ x, x ≠ y → τ' x = τ x) :
    t.subst τ' = replaceAt (t.subst τ) p (τ' y) := by
  induction t generalizing p with
  | var x =>
    cases p with
    | nil =>
      simp only [subtermAt_nil, Option.some.injEq, Term.var.injEq] at hp
      subst hp; rw [replaceAt_nil]; rfl
    | cons _ _ => simp only [subtermAt_var_cons, reduceCtorEq] at hp
  | func f ts ih =>
    cases p with
    | nil => simp only [subtermAt_nil, Option.some.injEq, reduceCtorEq] at hp
    | cons i p' =>
      simp only [subtermAt_func_cons] at hp
      split_ifs at hp with hi
      rcases ht with ⟨hlin, hdisj⟩
      simp only [Term.subst, replaceAt_func_cons]
      congr 1; funext j
      split_ifs with hj
      · have hj' : j = ⟨i, hi⟩ := Fin.ext hj
        subst hj'
        exact ih ⟨i, hi⟩ (hlin ⟨i, hi⟩) hp
      · apply subst_congr
        intro x hx
        apply hagree
        rintro rfl
        have hyi : x ∈ (ts ⟨i, hi⟩).varFinset :=
          (mem_varFinset_iff_exists_subtermAt _ _).mpr ⟨p', hp⟩
        have hne : j ≠ ⟨i, hi⟩ := fun h ↦ hj (congrArg Fin.val h)
        exact Finset.disjoint_left.mp (hdisj j ⟨i, hi⟩ hne) hx hyi

theorem isLinear_not_mem_varFinset_outside [DecidableEq V] {t s : L.Term V} {p : Position}
    (ht : IsLinear t) (hp : subtermAt t p = some s) {q : Position} {x : V}
    (hq : subtermAt t q = some (.var x)) (hnot : ¬ p <+: q) :
    x ∉ s.varFinset := by
  intro hx
  rcases (mem_varFinset_iff_exists_subtermAt _ _).mp hx with ⟨r, hr⟩
  have h1 : subtermAt t (p ++ r) = some (.var x) := by rw [subtermAt_append hp, hr]
  have heq : p ++ r = q := (isLinear_iff_pos t).mp ht (p ++ r) q x h1 hq
  exact hnot ⟨r, heq⟩

end Terms

/-! ### Position Grades `∂_p(t)` and Variable Grades `∂_x(t)` (`main.tex:369-385`) -/

section Grades

variable {Ω : Type u} [CommMonoid Ω] [CompleteLattice Ω] [IsQuantale Ω]
variable {V : Type u'}

/-- Grade `∂_p(t)` of a position `p` in a term `t` (`main.tex:371-375`). -/
def posGrade (S : GradedSignature.{u, v, w} Ω) : Position → S.lang.Term V → CBE Ω
  | [], _ => CBE.id Ω
  | _ :: _, .var _ => CBE.id Ω
  | i :: p, @Term.func _ _ n f ts =>
      if h : i < n then (S.sensitivity f ⟨i, h⟩).comp (posGrade S p (ts ⟨i, h⟩))
      else CBE.id Ω

@[simp]
theorem posGrade_nil (S : GradedSignature.{u, v, w} Ω) (t : S.lang.Term V) :
    posGrade S [] t = CBE.id Ω := by rfl

theorem posGrade_func_cons (S : GradedSignature.{u, v, w} Ω) {n : ℕ}
    (f : S.lang.Functions n) (ts : Fin n → S.lang.Term V) (i : ℕ) (p : Position) :
    posGrade S (i :: p) (.func f ts) =
      if h : i < n then (S.sensitivity f ⟨i, h⟩).comp (posGrade S p (ts ⟨i, h⟩))
      else CBE.id Ω := by rfl

theorem posGrade_replaceAt (S : GradedSignature.{u, v, w} Ω) {t u : S.lang.Term V}
    {p : Position} (hp : p ∈ posFinset t) :
    posGrade S p (replaceAt t p u) = posGrade S p t := by
  induction t generalizing p with
  | var x =>
    rw [posFinset_var, Finset.mem_singleton] at hp; subst hp; rfl
  | func f ts ih =>
    cases p with
    | nil => rfl
    | cons i p' =>
      rw [mem_posFinset_iff_isSome, subtermAt_func_cons] at hp
      split_ifs at hp with hi
      · rw [replaceAt_func_cons, posGrade_func_cons, posGrade_func_cons]
        simp only [hi, ↓reduceDIte, ↓reduceIte]
        rw [ih ⟨i, hi⟩ ((mem_posFinset_iff_isSome _ _).mpr hp)]
      · simp only [Option.isSome_none, Bool.false_eq_true] at hp

theorem posGrade_subst (S : GradedSignature.{u, v, w} Ω) {t : S.lang.Term V}
    {W : Type*} (σ : V → S.lang.Term W) {p : Position} (hp : p ∈ posFinset t) :
    posGrade S p (t.subst σ) = posGrade S p t := by
  induction t generalizing p with
  | var x =>
    rw [posFinset_var, Finset.mem_singleton] at hp; subst hp; rfl
  | func f ts ih =>
    cases p with
    | nil => rfl
    | cons i p' =>
      rw [mem_posFinset_iff_isSome, subtermAt_func_cons] at hp
      split_ifs at hp with hi
      · simp only [Term.subst, posGrade_func_cons, hi, ↓reduceDIte]
        rw [ih ⟨i, hi⟩ ((mem_posFinset_iff_isSome _ _).mpr hp)]
      · simp only [Option.isSome_none, Bool.false_eq_true] at hp

theorem posGrade_append (S : GradedSignature.{u, v, w} Ω) {t u : S.lang.Term V}
    {p q : Position} (hp : subtermAt t p = some u) :
    posGrade S (p ++ q) t = (posGrade S p t).comp (posGrade S q u) := by
  induction t generalizing p with
  | var x =>
    cases p with
    | nil =>
      simp only [subtermAt_nil, Option.some.injEq] at hp
      subst hp
      simp only [List.nil_append, posGrade_nil, CBE.id_comp]
    | cons _ _ => simp only [subtermAt_var_cons, reduceCtorEq] at hp
  | func f ts ih =>
    cases p with
    | nil =>
      simp only [subtermAt_nil, Option.some.injEq] at hp
      subst hp
      simp only [List.nil_append, posGrade_nil, CBE.id_comp]
    | cons i p' =>
      simp only [subtermAt_func_cons] at hp
      split_ifs at hp with hi
      simp only [List.cons_append, posGrade_func_cons, hi, ↓reduceDIte]
      rw [ih ⟨i, hi⟩ hp, CBE.comp_assoc]

/-- Grade `∂_x(t)` of a variable `x` in a term `t` (`main.tex:376-383`), defined as the
pointwise tensor product of `∂_p(t)` over all positions `p` with `t|_p = x` (and equal to
the constant map `κ★` when `x ∉ V(t)`). -/
noncomputable def varGrade (S : GradedSignature.{u, v, w} Ω) [DecidableEq V]
    (x : V) (t : S.lang.Term V) : Ω →* Ω := by
  classical
  exact ∏ p ∈ (posFinset t).filter (fun p ↦ subtermAt t p = some (.var x)),
    (posGrade S p t).toMonoidHom

theorem varGrade_var (S : GradedSignature.{u, v, w} Ω) [DecidableEq V] (x y : V) :
    varGrade S x (.var y) = if x = y then MonoidHom.id Ω else 1 := by
  classical
  unfold varGrade
  by_cases hxy : x = y
  · subst hxy
    have hf : (posFinset (.var x : S.lang.Term V)).filter
        (fun p ↦ subtermAt (.var x : S.lang.Term V) p = some (.var x)) = {[]} := by
      ext p; simp only [posFinset_var, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h]; rfl⟩⟩
    rw [hf, Finset.prod_singleton, posGrade_nil, CBE.toMonoidHom_id]
    simp only [↓reduceIte]
  · have hf : (posFinset (.var y : S.lang.Term V)).filter
        (fun p ↦ subtermAt (.var y : S.lang.Term V) p = some (.var x)) = ∅ := by
      ext p
      simp only [posFinset_var, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro rfl h
      simp only [subtermAt_nil, Option.some.injEq, Term.var.injEq] at h
      exact hxy h.symm
    rw [hf, Finset.prod_empty]
    simp only [hxy, ↓reduceIte]

theorem varGrade_of_notMem (S : GradedSignature.{u, v, w} Ω) [DecidableEq V] {x : V}
    {t : S.lang.Term V} (hx : x ∉ t.varFinset) :
    varGrade S x t = 1 := by
  classical
  unfold varGrade
  have hf : (posFinset t).filter (fun p ↦ subtermAt t p = some (.var x)) = ∅ := by
    ext p
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ hp
    exact hx ((mem_varFinset_iff_exists_subtermAt t x).mpr ⟨p, hp⟩)
  rw [hf, Finset.prod_empty]

theorem varGrade_func (S : GradedSignature.{u, v, w} Ω) [DecidableEq V] (x : V)
    {n : ℕ} (f : S.lang.Functions n) (ts : Fin n → S.lang.Term V) :
    varGrade S x (.func f ts) =
      ∏ i : Fin n, (S.sensitivity f i).toMonoidHom.comp (varGrade S x (ts i)) := by
  classical
  unfold varGrade
  have hpart : (posFinset (.func f ts)).filter
      (fun p ↦ subtermAt (.func f ts) p = some (.var x)) =
      Finset.univ.biUnion fun i : Fin n ↦
        ((posFinset (ts i)).filter (fun p ↦ subtermAt (ts i) p = some (.var x))).image
          (i.val :: ·) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨_, hp⟩
      cases p with
      | nil => simp only [subtermAt_nil, Option.some.injEq, reduceCtorEq] at hp
      | cons i p' =>
        simp only [subtermAt_func_cons] at hp
        split_ifs at hp with hi
        exact ⟨⟨i, hi⟩, p', ⟨mem_posFinset_of_subtermAt_eq_some hp, hp⟩, rfl⟩
    · rintro ⟨i, p', ⟨hp', hsub⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [posFinset_func, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨i, p', hp', rfl⟩
      · simp only [subtermAt_func_cons, i.isLt, ↓reduceDIte, hsub]
  rw [hpart, Finset.prod_biUnion]
  · congr 1; funext i
    rw [Finset.prod_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
    rw [monoidHom_comp_finset_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [posGrade_func_cons]
    simp only [i.isLt, ↓reduceDIte, CBE.toMonoidHom_comp]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hpi hpj
    rcases Finset.mem_image.mp hpi with ⟨q₁, _, rfl⟩
    rcases Finset.mem_image.mp hpj with ⟨q₂, _, heq⟩
    exact hij (Fin.ext (List.cons.inj heq).1.symm)

theorem varGrade_subst (S : GradedSignature.{u, v, w} Ω) [DecidableEq V]
    (x : V) (t : S.lang.Term V) (σ : V → S.lang.Term V) :
    varGrade S x (t.subst σ) =
      ∏ y ∈ t.varFinset, (varGrade S y t).comp (varGrade S x (σ y)) := by
  induction t with
  | var z =>
    simp only [Term.subst, Term.varFinset, Finset.prod_singleton, varGrade_var, ↓reduceIte,
      MonoidHom.id_comp]
  | func f ts ih =>
    simp only [Term.subst, varGrade_func]
    have hstep : ∀ i : Fin _,
        (S.sensitivity f i).toMonoidHom.comp (varGrade S x ((ts i).subst σ)) =
          ∏ y ∈ (Term.func f ts).varFinset,
            ((S.sensitivity f i).toMonoidHom.comp (varGrade S y (ts i))).comp
              (varGrade S x (σ y)) := by
      intro i
      rw [ih i, monoidHom_comp_finset_prod]
      have hsub : (ts i).varFinset ⊆ (Term.func f ts).varFinset := fun y hy ↦ by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hy⟩
      refine (Finset.prod_subset hsub ?_).trans (Finset.prod_congr rfl fun y _ ↦ rfl)
      intro y _ hynot
      rw [varGrade_of_notMem S hynot]
      ext a
      simp only [MonoidHom.comp_apply, MonoidHom.one_apply, map_one]
    simp_rw [hstep]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    rw [monoidHom_finset_prod_comp]

end Grades

/-! ### Extended Signature `ℱ'` (`main.tex:494-495`) -/

section ExtendedSignature

/-- The extended first-order language `L'` adding a nullary constant `true` (`none` at arity 0)
and a binary symbol `=?` (`none` at arity 2) (`main.tex:494-495`). -/
@[expose] def extLang (L : FirstOrder.Language.{v, w}) : FirstOrder.Language.{v, w} where
  Functions
    | 0 => Option (L.Functions 0)
    | 1 => L.Functions 1
    | 2 => Option (L.Functions 2)
    | n + 3 => L.Functions (n + 3)
  Relations := L.Relations

/-- Canonical language embedding `L →ᴸ extLang L`. -/
@[expose] def embedLHom (L : FirstOrder.Language.{v, w}) : L →ᴸ extLang L where
  onFunction {n} f :=
    match n, f with
    | 0, f => some f
    | 1, f => f
    | 2, f => some f
    | _ + 3, f => f
  onRelation {_} r := r

theorem embedLHom_onFunction_injective (L : FirstOrder.Language.{v, w}) {n : ℕ} :
    Function.Injective ((embedLHom L).onFunction (n := n)) := by
  intro f g h
  match n with
  | 0 => exact Option.some.inj h
  | 1 => exact h
  | 2 => exact Option.some.inj h
  | k + 3 => exact h

section ExtTermOps

variable {L : FirstOrder.Language.{v, w}} {V : Type u'}

/-- Embed a term over `L` into `extLang L`. -/
def embedTerm (t : L.Term V) : (extLang L).Term V := (embedLHom L).onTerm t

@[simp]
theorem embedTerm_var (x : V) : embedTerm (.var x : L.Term V) = .var x := by rfl

theorem embedTerm_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    embedTerm (.func f ts) = .func ((embedLHom L).onFunction f) (fun i ↦ embedTerm (ts i)) := by
  rfl

theorem embedTerm_injective : Function.Injective (embedTerm (L := L) (V := V)) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | var x =>
    cases t₂ with
    | var y => exact congrArg Term.var (Term.var.inj h)
    | func _ _ => cases h
  | @func n f ts ih =>
    cases t₂ with
    | var _ => cases h
    | @func m g us =>
      rw [embedTerm_func, embedTerm_func] at h
      injection h with hnm hfg hts
      subst hnm
      have hfg' : f = g := embedLHom_onFunction_injective L (eq_of_heq hfg)
      subst hfg'
      congr 1; funext i
      exact ih i (congrFun (eq_of_heq hts) i)

/-- The constant symbol `true` as a term over `extLang L` (`main.tex:494`). -/
@[expose] def trueTerm : (extLang L).Term V :=
  .func (l := 0) (none : (extLang L).Functions 0) Fin.elim0

/-- The binary equation term `t =? s` over `extLang L` (`main.tex:494`). -/
@[expose] def eqTerm (t s : (extLang L).Term V) : (extLang L).Term V :=
  .func (l := 2) (none : (extLang L).Functions 2) ![t, s]

theorem trueTerm_ne_embedTerm (t : L.Term V) : (trueTerm : (extLang L).Term V) ≠ embedTerm t := by
  cases t with
  | var _ => intro h; cases h
  | @func n _ _ =>
    rw [trueTerm, embedTerm_func]
    cases n <;> exact fun h ↦ by cases h

theorem eqTerm_ne_embedTerm (a b : (extLang L).Term V) (t : L.Term V) :
    eqTerm a b ≠ embedTerm t := by
  cases t with
  | var _ => intro h; cases h
  | @func n _ _ =>
    rw [eqTerm, embedTerm_func]
    rcases n with _ | _ | _ | n <;> exact fun h ↦ by cases h

theorem func_ext_zero_none_eq_trueTerm (ts : Fin 0 → (extLang L).Term V) :
    Term.func (l := 0) (none : (extLang L).Functions 0) ts = trueTerm := by
  congr 1; funext i; exact i.elim0

theorem func_ext_two_none_eq_eqTerm (ts : Fin 2 → (extLang L).Term V) :
    Term.func (l := 2) (none : (extLang L).Functions 2) ts = eqTerm (ts 0) (ts 1) := by
  congr 1; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

theorem eqTerm_ne_trueTerm (a b : (extLang L).Term V) : eqTerm a b ≠ trueTerm := fun h ↦ by cases h

theorem eqTerm_inj {a b c d : (extLang L).Term V} (h : eqTerm a b = eqTerm c d) :
    a = c ∧ b = d := by
  unfold eqTerm at h
  injection h with _ _ hts
  exact ⟨by simpa using congrFun hts 0, by simpa using congrFun hts 1⟩

@[simp]
theorem trueTerm_subst (σ : V → (extLang L).Term V) : trueTerm.subst σ = trueTerm := by
  simp only [trueTerm, Term.subst]; congr 1; funext i; exact i.elim0

@[simp]
theorem eqTerm_subst (a b : (extLang L).Term V) (σ : V → (extLang L).Term V) :
    (eqTerm a b).subst σ = eqTerm (a.subst σ) (b.subst σ) := by
  simp only [eqTerm, Term.subst]
  congr 1; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

theorem eqTerm_varFinset [DecidableEq V] (a b : (extLang L).Term V) :
    (eqTerm a b).varFinset = a.varFinset ∪ b.varFinset := by
  ext x
  simp only [eqTerm, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union, Fin.exists_fin_two]
  rfl

theorem isLinear_eqTerm_iff [DecidableEq V] (a b : (extLang L).Term V) :
    IsLinear (eqTerm a b) ↔ IsLinear a ∧ IsLinear b ∧ Disjoint a.varFinset b.varFinset := by
  constructor
  · rintro ⟨hl, hd⟩
    exact ⟨by simpa using hl 0, by simpa using hl 1, by simpa using hd 0 1 (by decide)⟩
  · rintro ⟨ha, hb, hdisj⟩
    refine ⟨fun i ↦ by match i with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb, fun i j hij ↦ ?_⟩
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
    | ⟨0, _⟩, ⟨1, _⟩ => exact hdisj
    | ⟨1, _⟩, ⟨0, _⟩ => exact hdisj.symm

theorem embedTerm_varFinset [DecidableEq V] (t : L.Term V) :
    (embedTerm t).varFinset = t.varFinset := by
  induction t with
  | var _ => rfl
  | func f ts ih => rw [embedTerm_func]; simp only [Term.varFinset]; congr 1; funext i; exact ih i

theorem embedTerm_posFinset (t : L.Term V) : posFinset (embedTerm t) = posFinset t := by
  induction t with
  | var _ => rfl
  | func f ts ih => rw [embedTerm_func, posFinset_func, posFinset_func]; congr 2; funext i; rw [ih]

theorem embedTerm_subtermAt (t : L.Term V) (p : Position) :
    subtermAt (embedTerm t) p = (subtermAt t p).map embedTerm := by
  induction t generalizing p with
  | var _ => cases p <;> rfl
  | func f ts ih =>
    cases p with
    | nil => rw [subtermAt_nil, subtermAt_nil]; rfl
    | cons i p' =>
      rw [embedTerm_func, subtermAt_func_cons, subtermAt_func_cons]
      split_ifs with hi
      · exact ih ⟨i, hi⟩ p'
      · rfl

theorem embedTerm_replaceAt (t u : L.Term V) (p : Position) :
    embedTerm (replaceAt t p u) = replaceAt (embedTerm t) p (embedTerm u) := by
  induction t generalizing p with
  | var _ => cases p <;> rfl
  | func f ts ih =>
    cases p with
    | nil => rw [replaceAt_nil, replaceAt_nil]
    | cons i p' =>
      rw [replaceAt_func_cons, embedTerm_func, embedTerm_func, replaceAt_func_cons]
      congr 1; funext j; split_ifs with hj
      · exact ih j p'
      · rfl

end ExtTermOps

/-- The extended graded signature `ℱ'` adding constant `true` and binary symbol `=?` with
modal arity `(𝟙, 𝟙)` (`main.tex:494-495`). -/
abbrev extSig {Ω : Type u} [Monoid Ω] [CompleteLattice Ω] [IsQuantale Ω]
    (S : GradedSignature.{u, v, w} Ω) : GradedSignature.{u, v, w} Ω where
  lang := extLang S.lang
  sensitivity {n} f :=
    match n, f with
    | 0, none => Fin.elim0
    | 0, some g => S.sensitivity g
    | 1, g => S.sensitivity g
    | 2, none => fun _ ↦ CBE.id Ω
    | 2, some g => S.sensitivity g
    | _ + 3, g => S.sensitivity g

theorem posGrade_embedTerm {Ω : Type u} [CommMonoid Ω] [CompleteLattice Ω] [IsQuantale Ω]
    (S : GradedSignature.{u, v, w} Ω) {V : Type u'} (p : Position) (t : S.lang.Term V) :
    posGrade (extSig S) p (embedTerm t) = posGrade S p t := by
  induction t generalizing p with
  | var _ => cases p <;> rfl
  | @func n f ts ih =>
    cases p with
    | nil => rfl
    | cons i p' =>
      rw [embedTerm_func]
      change (if h : i < n then
          ((extSig S).sensitivity ((embedLHom S.lang).onFunction f) ⟨i, h⟩).comp
            (posGrade (extSig S) p' (embedTerm (ts ⟨i, h⟩)))
        else CBE.id Ω) =
        (if h : i < n then (S.sensitivity f ⟨i, h⟩).comp (posGrade S p' (ts ⟨i, h⟩))
        else CBE.id Ω)
      split_ifs with hi
      · congr 1
        · match n with
          | 0 => exact absurd hi (Nat.not_lt_zero i)
          | 1 => rfl
          | 2 => rfl
          | _ + 3 => rfl
        · exact ih ⟨i, hi⟩ p'
      · rfl

theorem posGrade_eqTerm_left {Ω : Type u} [CommMonoid Ω] [CompleteLattice Ω] [IsQuantale Ω]
    (S : GradedSignature.{u, v, w} Ω) {V : Type u'}
    (a b : (extLang S.lang).Term V) (p : Position) :
    posGrade (extSig S) (0 :: p) (eqTerm a b) = posGrade (extSig S) p a := by
  change (CBE.id Ω).comp (posGrade (extSig S) p a) = posGrade (extSig S) p a
  exact CBE.id_comp _

theorem posGrade_eqTerm_right {Ω : Type u} [CommMonoid Ω] [CompleteLattice Ω] [IsQuantale Ω]
    (S : GradedSignature.{u, v, w} Ω) {V : Type u'}
    (a b : (extLang S.lang).Term V) (p : Position) :
    posGrade (extSig S) (1 :: p) (eqTerm a b) = posGrade (extSig S) p b := by
  change (CBE.id Ω).comp (posGrade (extSig S) p b) = posGrade (extSig S) p b
  exact CBE.id_comp _

section ExtTermOps2

variable {L : FirstOrder.Language.{v, w}} {V : Type u'}

theorem isVar_embedTerm (t : L.Term V) : isVar (embedTerm t) = isVar t := by cases t <;> rfl

theorem isVar_trueTerm : isVar (trueTerm : (extLang L).Term V) = false := by rfl

theorem isVar_eqTerm (a b : (extLang L).Term V) : isVar (eqTerm a b) = false := by rfl

theorem isGround_trueTerm [DecidableEq V] : IsGround (trueTerm : (extLang L).Term V) := by
  simp only [IsGround, trueTerm, Term.varFinset, Finset.univ_eq_empty, Finset.biUnion_empty]

theorem isGround_iff [DecidableEq V] {t : L.Term V} : IsGround t ↔ t.varFinset = ∅ := Iff.rfl

theorem isLinear_trueTerm [DecidableEq V] : IsLinear (trueTerm : (extLang L).Term V) :=
  isLinear_of_isGround isGround_trueTerm

theorem isGround_embedTerm [DecidableEq V] (t : L.Term V) :
    IsGround (embedTerm t) ↔ IsGround t := by
  simp only [IsGround, embedTerm_varFinset]

theorem isLinear_embedTerm [DecidableEq V] (t : L.Term V) :
    IsLinear (embedTerm t) ↔ IsLinear t := by
  induction t with
  | var _ => simp only [embedTerm_var, isLinear_var]
  | func f ts ih =>
    rw [embedTerm_func, isLinear_func_iff, isLinear_func_iff]
    simp only [ih, embedTerm_varFinset]

theorem subtermAt_eqTerm_left (a b : (extLang L).Term V) (p : Position) :
    subtermAt (eqTerm a b) (0 :: p) = subtermAt a p := by rfl

theorem subtermAt_eqTerm_right (a b : (extLang L).Term V) (p : Position) :
    subtermAt (eqTerm a b) (1 :: p) = subtermAt b p := by rfl

theorem subtermAt_eqTerm_ge_two (a b : (extLang L).Term V) {k : ℕ} (hk : 2 ≤ k) (p : Position) :
    subtermAt (eqTerm a b) (k :: p) = none := by
  have hlt : ¬ k < 2 := Nat.not_lt.mpr hk
  simp only [eqTerm, subtermAt, hlt, ↓reduceDIte]

theorem replaceAt_eqTerm_left (a b u : (extLang L).Term V) (p : Position) :
    replaceAt (eqTerm a b) (0 :: p) u = eqTerm (replaceAt a p u) b := by
  simp only [eqTerm, replaceAt]
  congr 1; funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

theorem replaceAt_eqTerm_right (a b u : (extLang L).Term V) (p : Position) :
    replaceAt (eqTerm a b) (1 :: p) u = eqTerm a (replaceAt b p u) := by
  simp only [eqTerm, replaceAt]
  congr 1; funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

theorem subtermAt_trueTerm_cons (k : ℕ) (p : Position) :
    subtermAt (trueTerm : (extLang L).Term V) (k :: p) = none := by
  have hlt : ¬ k < 0 := Nat.not_lt_zero k
  simp only [trueTerm, subtermAt, hlt, ↓reduceDIte]

theorem embedTerm_subst_mem_range [DecidableEq V] {t u : L.Term V} {σ : V → (extLang L).Term V}
    (h : (embedTerm t).subst σ = embedTerm u) :
    ∀ x ∈ t.varFinset, ∃ w : L.Term V, σ x = embedTerm w := by
  induction t generalizing u with
  | var y =>
    intro x hx; simp only [Term.varFinset, Finset.mem_singleton] at hx; subst hx; exact ⟨u, h⟩
  | @func n f ts ih =>
    cases u with
    | var _ => rw [embedTerm_func, Term.subst, embedTerm_var] at h; cases h
    | @func m g us =>
      rw [embedTerm_func, Term.subst, embedTerm_func] at h
      injection h with hnm hfg hts; subst hnm
      intro x hx
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨i, hi⟩
      exact ih i (congrFun (eq_of_heq hts) i) x hi

theorem embedTerm_ne_func_ext_none (t : L.Term V) (a b : (extLang L).Term V) :
    embedTerm t ≠ eqTerm a b := (eqTerm_ne_embedTerm a b t).symm

theorem embedTerm_subst_ne_trueTerm {t : L.Term V} (hnv : isVar t = false)
    (σ : V → (extLang L).Term V) : (embedTerm t).subst σ ≠ trueTerm := by
  cases t with
  | var _ => simp only [isVar, reduceCtorEq] at hnv
  | @func n _ _ =>
    rw [embedTerm_func, Term.subst, trueTerm]
    rcases n with _ | _ | _ | n <;> exact fun h ↦ by cases h

theorem embedTerm_subst_ne_eqTerm {t : L.Term V} (hnv : isVar t = false)
    (σ : V → (extLang L).Term V) (a b : (extLang L).Term V) :
    (embedTerm t).subst σ ≠ eqTerm a b := by
  cases t with
  | var _ => simp only [isVar, reduceCtorEq] at hnv
  | @func n _ _ =>
    rw [embedTerm_func, Term.subst, eqTerm]
    rcases n with _ | _ | _ | n <;> exact fun h ↦ by cases h

theorem subst_eq_trueTerm_of_nonvar {u : (extLang L).Term V} {σ : V → (extLang L).Term V}
    (hnv : isVar u = false) (h : u.subst σ = trueTerm) : u = trueTerm := by
  cases u with
  | var _ => simp only [isVar, reduceCtorEq] at hnv
  | @func n f ts =>
    rw [Term.subst, trueTerm] at h
    injection h with hnm hf _; subst hnm
    have hf' : f = none := eq_of_heq hf; subst hf'
    exact func_ext_zero_none_eq_trueTerm ts

theorem subst_eq_eqTerm_of_nonvar {u a b : (extLang L).Term V} {σ : V → (extLang L).Term V}
    (hnv : isVar u = false) (h : u.subst σ = eqTerm a b) :
    ∃ a' b', u = eqTerm a' b' ∧ a'.subst σ = a ∧ b'.subst σ = b := by
  cases u with
  | var _ => simp only [isVar, reduceCtorEq] at hnv
  | @func n f ts =>
    rw [Term.subst, eqTerm] at h
    injection h with hnm hf hts; subst hnm
    have hf' : f = none := eq_of_heq hf; subst hf'
    have hts' := eq_of_heq hts
    exact ⟨ts 0, ts 1, func_ext_two_none_eq_eqTerm ts,
      by simpa using congrFun hts' 0, by simpa using congrFun hts' 1⟩

end ExtTermOps2

end ExtendedSignature

end Papers.arxiv_2507_19630
