module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Floris-Jan Willemsen, Rob V. van
   Nieuwpoort, Ben van Werkhoven, "Efficient Construction of Large Search Spaces for
   Auto-Tuning", arXiv:2509.26253, https://arxiv.org/abs/2509.26253, DOI:
   https://doi.org/10.1145/3754598.3754601. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26253.Defs
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card

/-!
# Iterative Stack-Based Backtracking Solver (Algorithm 1)

This module formalizes Algorithm 1 (`\label{alg:solver}`, `main.tex` §4.3.1, lines 579–617)
of Willemsen, van Nieuwpoort, and van Werkhoven (`arXiv:2509.26253`): the iterative
stack-based backtracking solver that enumerates all valid configurations of an auto-tuning
CSP `P = (X, D, C)`.

## Main definitions

- `unassigned`, `nextUnassigned`: remaining unassigned variables in ordering `π` and selection
  of the next unassigned variable (`NextUnassigned(π, A)`, Algorithm 1 line 604).
- `pushChildren`, `validChildren`: pushing domain extensions passing `CheckConstraints(A, C)`
  onto the backtrack stack (`main.tex` Algorithm 1, lines 606–614).
- `backtrackLoop`, `backtrackSolve`, `backtrackSolveTotal`, `backtrackSolveSorted`: exact
  iterative stack-based `while B ≠ ∅` solver with well-founded termination via an explicit
  arithmetic potential `stackPotential` (no fuel bound).
- `backtrackSteps`, `subtreeBound`, `Reachable`: exact loop-iteration counter, tight
  search-tree upper bound, and search-state reachability.

## Main results

- `backtrackSolve_sound`, `backtrackSolve_complete`: every solution returned is a valid
  configuration and every valid configuration is found, for any sound partial checker and any
  covering variable ordering `π`.
- `backtrackSolveTotal_toFinset_eq_validSpace`, `backtrackSolveTotal_nodup`,
  `backtrackSolveTotal_length_eq_card_validSpace`: exact set equality with brute-force
  `P.validSpace`, duplicate-freeness, and exact cardinality.
- `backtrackSolveSorted_toFinset_eq_validSpace`: exactness when `π = sortVariables P.constraints`
  (Algorithm 1 line 594) and order-invariance across arbitrary permutations `π`.
- `backtrackSteps_le_subtreeBound`, `backtrackSteps_unconstrained_eq_subtreeBound`: tight
  worst-case iteration bound and exactness without pruning.
- `backtrackSteps_mono_check`, `backtrackSteps_lt_of_pruned`: stricter sound partial checkers
  preserve the exact solution set while visiting at most as many (and strictly fewer whenever a
  reachable branch is pruned) search states.
- `backtrackSolve_empty_vars_false_nullary_counterexample`: documents the exact boundary
  condition at `V = Empty` with a false nullary constraint where Algorithm 1's unguarded
  initial push `B ← ⟨(π, ∅)⟩` admits `emptyAssign`.
-/

public section

namespace Papers.arxiv_2509_26253

open Cslib.Logic.PL

section Primitives

variable {V D : Type*}

/-- The remaining unassigned variables of ordering `π` under partial assignment `A`. -/
@[expose]
def unassigned (π : List V) (A : PartialAssign V D) : List V :=
  π.filter (fun x ↦ (A x).isNone)

/-- Select the first unassigned variable in ordering `π` (`NextUnassigned(π, A)`, Algorithm 1
line 604). -/
@[expose]
def nextUnassigned (π : List V) (A : PartialAssign V D) : Option V :=
  π.find? (fun x ↦ (A x).isNone)

/-- On an empty variable ordering, `nextUnassigned` returns `none`. -/
@[simp]
theorem nextUnassigned_nil (A : PartialAssign V D) :
    nextUnassigned ([] : List V) A = none := rfl

/-- If the head variable `x` is unassigned in `A`, `nextUnassigned (x :: xs) A = some x`. -/
theorem nextUnassigned_cons_of_none {x : V} {xs : List V} {A : PartialAssign V D}
    (hx : A x = none) :
    nextUnassigned (x :: xs) A = some x := by
  simp [nextUnassigned, hx]

/-- If the head variable `x` is assigned in `A`, `nextUnassigned` skips to `xs`. -/
theorem nextUnassigned_cons_of_some {x : V} {xs : List V} {A : PartialAssign V D} {v : D}
    (hx : A x = some v) :
    nextUnassigned (x :: xs) A = nextUnassigned xs A := by
  simp [nextUnassigned, hx]

/-- The head of `unassigned π A` is `nextUnassigned π A`. -/
theorem head?_unassigned (π : List V) (A : PartialAssign V D) :
    (unassigned π A).head? = nextUnassigned π A := by
  induction π with
  | nil => rfl
  | cons x xs ih =>
    unfold unassigned nextUnassigned
    cases h : (A x).isNone <;> simp [h, unassigned, nextUnassigned] at ih ⊢

/-- `nextUnassigned π A = none` iff every variable in `π` is assigned in `A`. -/
theorem nextUnassigned_eq_none_iff {π : List V} {A : PartialAssign V D} :
    nextUnassigned π A = none ↔ ∀ x ∈ π, (A x).isSome := by
  simp only [nextUnassigned, List.find?_eq_none, Option.isNone_iff_eq_none,
    Option.isSome_iff_ne_none]

/-- `unassigned π A = []` iff `nextUnassigned π A = none`. -/
theorem unassigned_eq_nil_iff {π : List V} {A : PartialAssign V D} :
    unassigned π A = [] ↔ nextUnassigned π A = none := by
  rw [← head?_unassigned, List.head?_eq_none_iff]

/-- If `nextUnassigned π A = some x`, then `x ∈ π` and `A x = none`. -/
theorem mem_and_none_of_nextUnassigned_eq_some {π : List V} {A : PartialAssign V D} {x : V}
    (h : nextUnassigned π A = some x) :
    x ∈ π ∧ A x = none := by
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  exact ⟨hmem, Option.isNone_iff_eq_none.mp hpred⟩

/-- If `nextUnassigned π A = some x`, then `unassigned π A = x :: (unassigned π A).tail`. -/
theorem unassigned_eq_cons_tail {π : List V} {A : PartialAssign V D} {x : V}
    (h : nextUnassigned π A = some x) :
    unassigned π A = x :: (unassigned π A).tail := by
  have hhead : (unassigned π A).head? = some x := (head?_unassigned π A).trans h
  cases hu : unassigned π A with
  | nil => simp [hu] at hhead
  | cons y ys =>
    simp only [hu, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rfl

private theorem unassigned_update_sublist [DecidableEq V] (ys : List V) (A : PartialAssign V D)
    (x : V) (v : D) :
    (unassigned ys (Function.update A x (some v))).Sublist (unassigned ys A) := by
  induction ys with
  | nil => exact List.Sublist.slnil
  | cons y ys ih =>
    by_cases hyx : y = x
    · subst hyx
      have hl : unassigned (y :: ys) (Function.update A y (some v)) =
          unassigned ys (Function.update A y (some v)) := by
        simp [unassigned]
      rw [hl]
      cases h : (A y).isNone
      · have hr : unassigned (y :: ys) A = unassigned ys A := by simp [unassigned, h]
        rw [hr]
        exact ih
      · have hr : unassigned (y :: ys) A = y :: unassigned ys A := by simp [unassigned, h]
        rw [hr]
        exact List.Sublist.cons y ih
    · cases h : (A y).isNone
      · have hl : unassigned (y :: ys) (Function.update A x (some v)) =
            unassigned ys (Function.update A x (some v)) := by
          simp [unassigned, Function.update_of_ne hyx, h]
        have hr : unassigned (y :: ys) A = unassigned ys A := by simp [unassigned, h]
        rw [hl, hr]
        exact ih
      · have hl : unassigned (y :: ys) (Function.update A x (some v)) =
            y :: unassigned ys (Function.update A x (some v)) := by
          simp [unassigned, Function.update_of_ne hyx, h]
        have hr : unassigned (y :: ys) A = y :: unassigned ys A := by simp [unassigned, h]
        rw [hl, hr]
        exact List.Sublist.cons_cons y ih

private theorem unassigned_update_eq_of_not_mem [DecidableEq V] {ys : List V} {x : V}
    (hx : x ∉ ys) (A : PartialAssign V D) (v : D) :
    unassigned ys (Function.update A x (some v)) = unassigned ys A := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hyx : y ≠ x := fun h ↦ hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h ↦ hx (List.mem_cons_of_mem y h)
    simp only [unassigned, List.filter_cons, Function.update_of_ne hyx]
    cases (A y).isNone
    · exact ih hxs
    · exact congrArg (y :: ·) (ih hxs)

/-- Assigning the next unassigned variable `x` yields a sublist of `(unassigned π A).tail`. -/
theorem unassigned_update_sublist_tail [DecidableEq V] {π : List V} {A : PartialAssign V D}
    {x : V} (h : nextUnassigned π A = some x) (v : D) :
    (unassigned π (Function.update A x (some v))).Sublist (unassigned π A).tail := by
  induction π with
  | nil => simp [nextUnassigned] at h
  | cons y ys ih =>
    cases hy : (A y).isNone
    · have hyx : y ≠ x := by
        rintro rfl
        have hnone := (mem_and_none_of_nextUnassigned_eq_some h).2
        simp [hnone] at hy
      have hnext : nextUnassigned ys A = some x := by
        simpa [nextUnassigned, List.find?_cons, hy] using h
      have hu1 : unassigned (y :: ys) A = unassigned ys A := by
        simp [unassigned, hy]
      have hu2 :
          unassigned (y :: ys) (Function.update A x (some v)) =
            unassigned ys (Function.update A x (some v)) := by
        simp [unassigned, Function.update_of_ne hyx, hy]
      rw [hu1, hu2]
      exact ih hnext
    · have hyx : y = x := by
        simpa [nextUnassigned, List.find?_cons, hy] using h
      subst hyx
      have hu1 : (unassigned (y :: ys) A).tail = unassigned ys A := by
        simp [unassigned, hy]
      have hu2 :
          unassigned (y :: ys) (Function.update A y (some v)) =
            unassigned ys (Function.update A y (some v)) := by
        simp [unassigned]
      rw [hu1, hu2]
      exact unassigned_update_sublist ys A y v

/-- When `π.Nodup`, assigning `nextUnassigned π A = some x` removes `x` and leaves the exact
tail `(unassigned π A).tail`. -/
theorem unassigned_update_eq_tail_of_nodup [DecidableEq V] {π : List V} (hnd : π.Nodup)
    {A : PartialAssign V D} {x : V} (h : nextUnassigned π A = some x) (v : D) :
    unassigned π (Function.update A x (some v)) = (unassigned π A).tail := by
  induction π with
  | nil => simp [nextUnassigned] at h
  | cons y ys ih =>
    rcases List.nodup_cons.mp hnd with ⟨hynot, hnd_ys⟩
    cases hy : (A y).isNone
    · have hyx : y ≠ x := by
        rintro rfl
        have hnone := (mem_and_none_of_nextUnassigned_eq_some h).2
        simp [hnone] at hy
      have hnext : nextUnassigned ys A = some x := by
        simpa [nextUnassigned, List.find?_cons, hy] using h
      have hu1 : unassigned (y :: ys) A = unassigned ys A := by
        simp [unassigned, hy]
      have hu2 :
          unassigned (y :: ys) (Function.update A x (some v)) =
            unassigned ys (Function.update A x (some v)) := by
        simp [unassigned, Function.update_of_ne hyx, hy]
      rw [hu1, hu2]
      exact ih hnd_ys hnext
    · have hyx : y = x := by
        simpa [nextUnassigned, List.find?_cons, hy] using h
      subst hyx
      have hu1 : (unassigned (y :: ys) A).tail = unassigned ys A := by
        simp [unassigned, hy]
      have hu2 :
          unassigned (y :: ys) (Function.update A y (some v)) =
            unassigned ys (Function.update A y (some v)) := by
        simp [unassigned]
      rw [hu1, hu2]
      exact unassigned_update_eq_of_not_mem hynot A v

/-- Assigning `nextUnassigned π A = some x` strictly decreases `(unassigned π A).length`. -/
theorem length_unassigned_update_lt [DecidableEq V] {π : List V} {A : PartialAssign V D}
    {x : V} (h : nextUnassigned π A = some x) (v : D) :
    (unassigned π (Function.update A x (some v))).length < (unassigned π A).length := by
  have hsub := unassigned_update_sublist_tail h v
  have hlen := hsub.length_le
  have hcons := unassigned_eq_cons_tail h
  rw [hcons, List.length_cons]
  omega

/-- Exact upper bound on the number of nodes in the search tree rooted at remaining variables
`rem`: `subtreeBound domList [] = 1`, `subtreeBound domList (x :: xs) = 1 + |D(x)| * bound xs`. -/
@[expose]
def subtreeBound (domList : V → List D) : List V → ℕ
  | [] => 1
  | x :: xs => 1 + (domList x).length * subtreeBound domList xs

/-- Monotone termination potential on remaining variables `rem`, ensuring `Sublist` monotonicity
even when some domain `domList x` is empty. -/
@[expose]
def subtreeBoundTerm (domList : V → List D) : List V → ℕ
  | [] => 1
  | x :: xs => 1 + max 1 (domList x).length * subtreeBoundTerm domList xs

private theorem subtreeBoundTerm_pos (domList : V → List D) (xs : List V) :
    0 < subtreeBoundTerm domList xs := by
  cases xs <;> simp only [subtreeBoundTerm] <;> omega

private theorem subtreeBoundTerm_sublist_le (domList : V → List D) {l₁ l₂ : List V}
    (h : l₁.Sublist l₂) :
    subtreeBoundTerm domList l₁ ≤ subtreeBoundTerm domList l₂ := by
  induction h with
  | slnil => exact le_rfl
  | @cons l₁ l₂ a _ ih =>
    simp only [subtreeBoundTerm]
    have hmax : 1 ≤ max 1 (domList a).length := le_max_left _ _
    have hmul : subtreeBoundTerm domList l₂ ≤
        max 1 (domList a).length * subtreeBoundTerm domList l₂ := by
      simpa using Nat.mul_le_mul_right (subtreeBoundTerm domList l₂) hmax
    omega
  | @cons_cons l₁ l₂ a _ ih =>
    simp only [subtreeBoundTerm]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) 1

/-- Arithmetic termination potential of a backtrack stack `B` (`main.tex` Algorithm 1): strictly
decreases by at least `1` on every iteration of the `while B ≠ ∅` loop. -/
@[expose]
def stackPotential (π : List V) (domList : V → List D) (B : List (PartialAssign V D)) : ℕ :=
  (B.map fun A ↦ subtreeBoundTerm domList (unassigned π A)).sum

/-- List of child assignments extending `A` at variable `x` with values `v ∈ domList x` that
pass `check` (preserving the order of `domList x`). -/
@[expose]
def validChildren [DecidableEq V] (domList : V → List D) (check : PartialAssign V D → Bool)
    (A : PartialAssign V D) (x : V) : List (PartialAssign V D) :=
  ((domList x).map (fun v ↦ Function.update A x (some v))).filter check

/-- Push all valid domain extensions of `A` at `x` onto backtrack stack `rest`, matching lines
606–614 of Algorithm 1 (`for each v ∈ D(x): A[x] ← v; if CheckConstraints then B.push`). -/
@[expose]
def pushChildren [DecidableEq V] (domList : V → List D) (check : PartialAssign V D → Bool)
    (A : PartialAssign V D) (x : V) (rest : List (PartialAssign V D)) :
    List (PartialAssign V D) :=
  (domList x).foldl
    (fun stk v ↦
      let A' := Function.update A x (some v)
      if check A' then A' :: stk else stk)
    rest

private theorem foldl_push_eq [DecidableEq V] (vs : List D) (check : PartialAssign V D → Bool)
    (A : PartialAssign V D) (x : V) (rest : List (PartialAssign V D)) :
    vs.foldl
      (fun stk v ↦
        let A' := Function.update A x (some v)
        if check A' then A' :: stk else stk)
      rest =
    ((vs.map (fun v ↦ Function.update A x (some v))).filter check).reverse ++ rest := by
  induction vs generalizing rest with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.foldl_cons, List.map_cons, List.filter_cons]
    cases hc : check (Function.update A x (some v))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih rest
    · simp only [↓reduceIte, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (Function.update A x (some v) :: rest)

/-- Pushing children sequentially in a `for` loop prepends `(validChildren ...).reverse` onto
the backtrack stack `rest`. -/
theorem pushChildren_eq_reverse_append [DecidableEq V] (domList : V → List D)
    (check : PartialAssign V D → Bool) (A : PartialAssign V D) (x : V)
    (rest : List (PartialAssign V D)) :
    pushChildren domList check A x rest =
      (validChildren domList check A x).reverse ++ rest :=
  foldl_push_eq (domList x) check A x rest

private theorem stackPotential_append (π : List V) (domList : V → List D)
    (B₁ B₂ : List (PartialAssign V D)) :
    stackPotential π domList (B₁ ++ B₂) =
      stackPotential π domList B₁ + stackPotential π domList B₂ := by
  simp [stackPotential, List.map_append, List.sum_append]

private theorem stackPotential_reverse (π : List V) (domList : V → List D)
    (B : List (PartialAssign V D)) :
    stackPotential π domList B.reverse = stackPotential π domList B := by
  simp [stackPotential, List.map_reverse, List.sum_reverse]

private theorem list_sum_le_length_mul_of_le {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (h : ∀ a ∈ l, f a ≤ M) :
    (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha : f a ≤ M := h a List.mem_cons_self
    have hl : (l.map f).sum ≤ l.length * M := ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    calc f a + (l.map f).sum ≤ M + l.length * M := Nat.add_le_add ha hl
      _ = (l.length + 1) * M := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem stackPotential_pushChildren_lt [DecidableEq V] (π : List V)
    (domList : V → List D) (check : PartialAssign V D → Bool) (A : PartialAssign V D)
    {x : V} (hx : nextUnassigned π A = some x) (rest : List (PartialAssign V D)) :
    stackPotential π domList (pushChildren domList check A x rest) <
      stackPotential π domList (A :: rest) := by
  rw [pushChildren_eq_reverse_append, stackPotential_append, stackPotential_reverse]
  simp only [stackPotential, List.map_cons, List.sum_cons]
  have hcons := unassigned_eq_cons_tail hx
  set tail := (unassigned π A).tail
  have hbound :
      ((validChildren domList check A x).map
        (fun A' ↦ subtreeBoundTerm domList (unassigned π A'))).sum ≤
      (validChildren domList check A x).length * subtreeBoundTerm domList tail := by
    refine list_sum_le_length_mul_of_le _ _ _ fun A' hA' ↦ ?_
    simp only [validChildren, List.mem_filter, List.mem_map] at hA'
    rcases hA'.1 with ⟨v, _, rfl⟩
    exact subtreeBoundTerm_sublist_le domList (unassigned_update_sublist_tail hx v)
  have hlen : (validChildren domList check A x).length ≤ max 1 (domList x).length := by
    have h1 : (validChildren domList check A x).length ≤
        ((domList x).map (fun v ↦ Function.update A x (some v))).length :=
      List.length_filter_le _ _
    rw [List.length_map] at h1
    exact le_trans h1 (le_max_right _ _)
  have hlt :
      ((validChildren domList check A x).map
        (fun A' ↦ subtreeBoundTerm domList (unassigned π A'))).sum <
      subtreeBoundTerm domList (unassigned π A) := by
    rw [hcons, subtreeBoundTerm]
    have hmul :
        (validChildren domList check A x).length * subtreeBoundTerm domList tail ≤
          max 1 (domList x).length * subtreeBoundTerm domList tail :=
      Nat.mul_le_mul_right _ hlen
    omega
  omega

private theorem stackPotential_tail_lt (π : List V) (domList : V → List D)
    (A : PartialAssign V D) (rest : List (PartialAssign V D)) :
    stackPotential π domList rest < stackPotential π domList (A :: rest) := by
  simp only [stackPotential, List.map_cons, List.sum_cons]
  have hpos := subtreeBoundTerm_pos domList (unassigned π A)
  omega

/-! ### Iterative Stack-Based Backtracking Loop (Algorithm 1) -/

/-- Iterative stack-based `while B ≠ ∅` backtracking loop (`main.tex` Algorithm 1, lines
597–616), collecting all satisfying total assignments (as `PartialAssign V D`) into `S`. -/
@[expose]
def backtrackLoop [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) (B : List (PartialAssign V D))
    (S : List (PartialAssign V D)) : List (PartialAssign V D) :=
  match B with
  | [] => S
  | A :: rest =>
    if h : (nextUnassigned π A).isSome then
      let x := (nextUnassigned π A).get h
      backtrackLoop π domList check (pushChildren domList check A x rest) S
    else
      backtrackLoop π domList check rest (A :: S)
termination_by stackPotential π domList B
decreasing_by
  · exact stackPotential_pushChildren_lt π domList check A (Option.some_get h).symm rest
  · exact stackPotential_tail_lt π domList A rest

/-- Exact iteration counter for the `while B ≠ ∅` loop of Algorithm 1. -/
@[expose]
def backtrackSteps [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) (B : List (PartialAssign V D)) : ℕ :=
  match B with
  | [] => 0
  | A :: rest =>
    if h : (nextUnassigned π A).isSome then
      let x := (nextUnassigned π A).get h
      1 + backtrackSteps π domList check (pushChildren domList check A x rest)
    else
      1 + backtrackSteps π domList check rest
termination_by stackPotential π domList B
decreasing_by
  · exact stackPotential_pushChildren_lt π domList check A (Option.some_get h).symm rest
  · exact stackPotential_tail_lt π domList A rest

/-- Algorithm 1 (`\label{alg:solver}`, `main.tex` lines 587–617) initialized with
`B = [emptyAssign]` and `S = []`, returning all valid assignments as `PartialAssign V D`. -/
@[expose]
def backtrackSolve [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) : List (PartialAssign V D) :=
  backtrackLoop π domList check [emptyAssign] []

/-- Iterative stack-based backtracking loop returning total functions `V → D` directly
(extracting total assignments at leaves using the covering proof `hcov`). -/
@[expose]
def backtrackLoopTotal [DecidableEq V] (π : List V) (hcov : ∀ x : V, x ∈ π)
    (domList : V → List D) (check : PartialAssign V D → Bool)
    (B : List (PartialAssign V D)) (S : List (V → D)) : List (V → D) :=
  match B with
  | [] => S
  | A :: rest =>
    match h : nextUnassigned π A with
    | none =>
      let σ : V → D := fun x ↦ (A x).get ((nextUnassigned_eq_none_iff.mp h) x (hcov x))
      backtrackLoopTotal π hcov domList check rest (σ :: S)
    | some x =>
      backtrackLoopTotal π hcov domList check (pushChildren domList check A x rest) S
termination_by stackPotential π domList B
decreasing_by
  · exact stackPotential_tail_lt π domList A rest
  · exact stackPotential_pushChildren_lt π domList check A h rest

/-- Algorithm 1 returning total assignments `List (V → D)`. -/
@[expose]
def backtrackSolveTotal [DecidableEq V] (π : List V) (hcov : ∀ x : V, x ∈ π)
    (domList : V → List D) (check : PartialAssign V D → Bool) : List (V → D) :=
  backtrackLoopTotal π hcov domList check [emptyAssign] []

/-- Full Algorithm 1 (`main.tex` lines 593–616) combining `SortVariables(X)` (`sortVariables`)
with the iterative stack-based backtracking solver. -/
@[expose]
def backtrackSolveSorted {Rel : Type*} [DecidableEq V] (F : CSP Rel V) (vars : List V)
    (hcov : ∀ x : V, x ∈ vars) (domList : V → List D) (check : PartialAssign V D → Bool) :
    List (V → D) :=
  backtrackSolveTotal (sortVariables F vars)
    (fun x ↦ (mem_sortVariables F).mpr (hcov x)) domList check

/-! ### Stack Additivity and Single-State Unfolding -/

private theorem backtrackLoop_cons_none [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) (A : PartialAssign V D)
    (rest S : List (PartialAssign V D)) (h : nextUnassigned π A = none) :
    backtrackLoop π domList check (A :: rest) S = backtrackLoop π domList check rest (A :: S) := by
  rw [backtrackLoop]
  simp [h]

private theorem backtrackLoop_cons_some [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) (A : PartialAssign V D)
    (rest S : List (PartialAssign V D)) {x : V} (h : nextUnassigned π A = some x) :
    backtrackLoop π domList check (A :: rest) S =
      backtrackLoop π domList check (pushChildren domList check A x rest) S := by
  rw [backtrackLoop]
  have hsome : (nextUnassigned π A).isSome := by simp [h]
  simp only [hsome, ↓reduceDIte]
  have hget : (nextUnassigned π A).get hsome = x := by simp [h]
  rw [hget]

private theorem backtrackSteps_cons_none [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) (A : PartialAssign V D)
    (rest : List (PartialAssign V D)) (h : nextUnassigned π A = none) :
    backtrackSteps π domList check (A :: rest) = 1 + backtrackSteps π domList check rest := by
  rw [backtrackSteps]
  simp [h]

private theorem backtrackSteps_cons_some [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) (A : PartialAssign V D)
    (rest : List (PartialAssign V D)) {x : V} (h : nextUnassigned π A = some x) :
    backtrackSteps π domList check (A :: rest) =
      1 + backtrackSteps π domList check (pushChildren domList check A x rest) := by
  rw [backtrackSteps]
  have hsome : (nextUnassigned π A).isSome := by simp [h]
  simp only [hsome, ↓reduceDIte]
  have hget : (nextUnassigned π A).get hsome = x := by simp [h]
  rw [hget]

private theorem backtrackLoopTotal_cons_none [DecidableEq V] (π : List V)
    (hcov : ∀ x : V, x ∈ π) (domList : V → List D) (check : PartialAssign V D → Bool)
    (A : PartialAssign V D) (rest : List (PartialAssign V D)) (S : List (V → D))
    (h : nextUnassigned π A = none) :
    backtrackLoopTotal π hcov domList check (A :: rest) S =
      backtrackLoopTotal π hcov domList check rest
        ((fun x ↦ (A x).get ((nextUnassigned_eq_none_iff.mp h) x (hcov x))) :: S) := by
  rw [backtrackLoopTotal]
  split
  · rfl
  · rename_i x hx
    rw [h] at hx
    cases hx

private theorem backtrackLoopTotal_cons_some [DecidableEq V] (π : List V)
    (hcov : ∀ x : V, x ∈ π) (domList : V → List D) (check : PartialAssign V D → Bool)
    (A : PartialAssign V D) (rest : List (PartialAssign V D)) (S : List (V → D))
    {x : V} (h : nextUnassigned π A = some x) :
    backtrackLoopTotal π hcov domList check (A :: rest) S =
      backtrackLoopTotal π hcov domList check (pushChildren domList check A x rest) S := by
  rw [backtrackLoopTotal]
  split
  · rename_i hx
    rw [h] at hx
    cases hx
  · rename_i y hy
    rw [h] at hy
    cases hy
    rfl

private theorem backtrackLoop_acc_aux [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) :
    ∀ m (B S : List (PartialAssign V D)), stackPotential π domList B = m →
      backtrackLoop π domList check B S = backtrackLoop π domList check B [] ++ S := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro B S hm
    cases B with
    | nil => simp [backtrackLoop]
    | cons A rest =>
      cases h : nextUnassigned π A with
      | none =>
        rw [backtrackLoop_cons_none π domList check A rest S h,
          backtrackLoop_cons_none π domList check A rest [] h]
        have hlt : stackPotential π domList rest < m :=
          hm ▸ stackPotential_tail_lt π domList A rest
        rw [ih _ hlt rest (A :: S) rfl, ih _ hlt rest [A] rfl, List.append_assoc,
          List.singleton_append]
      | some x =>
        rw [backtrackLoop_cons_some π domList check A rest S h,
          backtrackLoop_cons_some π domList check A rest [] h]
        have hlt : stackPotential π domList (pushChildren domList check A x rest) < m :=
          hm ▸ stackPotential_pushChildren_lt π domList check A h rest
        exact ih _ hlt _ S rfl

private theorem backtrackLoop_acc [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) (B S : List (PartialAssign V D)) :
    backtrackLoop π domList check B S = backtrackLoop π domList check B [] ++ S :=
  backtrackLoop_acc_aux π domList check _ B S rfl

private theorem backtrackLoop_append_aux [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) :
    ∀ m (B₁ B₂ S : List (PartialAssign V D)), stackPotential π domList B₁ = m →
      backtrackLoop π domList check (B₁ ++ B₂) S =
        backtrackLoop π domList check B₂ (backtrackLoop π domList check B₁ S) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro B₁ B₂ S hm
    cases B₁ with
    | nil => simp [backtrackLoop]
    | cons A rest =>
      simp only [List.cons_append]
      cases h : nextUnassigned π A with
      | none =>
        rw [backtrackLoop_cons_none π domList check A (rest ++ B₂) S h,
          backtrackLoop_cons_none π domList check A rest S h]
        have hlt : stackPotential π domList rest < m :=
          hm ▸ stackPotential_tail_lt π domList A rest
        exact ih _ hlt rest B₂ (A :: S) rfl
      | some x =>
        rw [backtrackLoop_cons_some π domList check A (rest ++ B₂) S h,
          backtrackLoop_cons_some π domList check A rest S h]
        have hpush :
            pushChildren domList check A x (rest ++ B₂) =
              pushChildren domList check A x rest ++ B₂ := by
          simp [pushChildren_eq_reverse_append, List.append_assoc]
        rw [hpush]
        have hlt : stackPotential π domList (pushChildren domList check A x rest) < m :=
          hm ▸ stackPotential_pushChildren_lt π domList check A h rest
        exact ih _ hlt _ B₂ S rfl

/-- Stack additivity for `backtrackLoop`: processing `B₁ ++ B₂` processes `B₁` first and then
`B₂` with the resulting accumulator. -/
theorem backtrackLoop_append [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) (B₁ B₂ S : List (PartialAssign V D)) :
    backtrackLoop π domList check (B₁ ++ B₂) S =
      backtrackLoop π domList check B₂ (backtrackLoop π domList check B₁ S) :=
  backtrackLoop_append_aux π domList check _ B₁ B₂ S rfl

/-- Executing `backtrackLoop` on a stack `B` flattens the single-state results in reverse stack
order. -/
theorem backtrackLoop_eq_reverse_flatMap [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) (B : List (PartialAssign V D)) :
    backtrackLoop π domList check B [] =
      B.reverse.flatMap (fun A ↦ backtrackLoop π domList check [A] []) := by
  induction B with
  | nil => simp [backtrackLoop]
  | cons A rest ih =>
    calc
      backtrackLoop π domList check (A :: rest) []
        = backtrackLoop π domList check ([A] ++ rest) [] := rfl
      _ = backtrackLoop π domList check rest (backtrackLoop π domList check [A] []) :=
          backtrackLoop_append π domList check [A] rest []
      _ = backtrackLoop π domList check rest [] ++ backtrackLoop π domList check [A] [] :=
          backtrackLoop_acc π domList check rest _
      _ = (A :: rest).reverse.flatMap (fun A ↦ backtrackLoop π domList check [A] []) := by
          rw [ih, List.reverse_cons, List.flatMap_append, List.flatMap_singleton]

/-- Single-state unfolding of `backtrackLoop` when `nextUnassigned π A = none`. -/
theorem backtrackLoop_singleton_none [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) {A : PartialAssign V D}
    (h : nextUnassigned π A = none) :
    backtrackLoop π domList check [A] [] = [A] := by
  rw [backtrackLoop_cons_none π domList check A [] [] h, backtrackLoop]

/-- Single-state unfolding of `backtrackLoop` when `nextUnassigned π A = some x`. -/
theorem backtrackLoop_singleton_some [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) {A : PartialAssign V D} {x : V}
    (h : nextUnassigned π A = some x) :
    backtrackLoop π domList check [A] [] =
      (validChildren domList check A x).flatMap
        (fun A' ↦ backtrackLoop π domList check [A'] []) := by
  rw [backtrackLoop_cons_some π domList check A [] [] h, pushChildren_eq_reverse_append,
    List.append_nil, backtrackLoop_eq_reverse_flatMap, List.reverse_reverse]

private theorem backtrackSteps_append_aux [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) :
    ∀ m (B₁ B₂ : List (PartialAssign V D)), stackPotential π domList B₁ = m →
      backtrackSteps π domList check (B₁ ++ B₂) =
        backtrackSteps π domList check B₁ + backtrackSteps π domList check B₂ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro B₁ B₂ hm
    cases B₁ with
    | nil => simp [backtrackSteps]
    | cons A rest =>
      simp only [List.cons_append]
      cases h : nextUnassigned π A with
      | none =>
        rw [backtrackSteps_cons_none π domList check A (rest ++ B₂) h,
          backtrackSteps_cons_none π domList check A rest h]
        have hlt : stackPotential π domList rest < m :=
          hm ▸ stackPotential_tail_lt π domList A rest
        rw [ih _ hlt rest B₂ rfl, Nat.add_assoc]
      | some x =>
        rw [backtrackSteps_cons_some π domList check A (rest ++ B₂) h,
          backtrackSteps_cons_some π domList check A rest h]
        have hpush :
            pushChildren domList check A x (rest ++ B₂) =
              pushChildren domList check A x rest ++ B₂ := by
          simp [pushChildren_eq_reverse_append, List.append_assoc]
        rw [hpush]
        have hlt : stackPotential π domList (pushChildren domList check A x rest) < m :=
          hm ▸ stackPotential_pushChildren_lt π domList check A h rest
        rw [ih _ hlt _ B₂ rfl, Nat.add_assoc]

/-- Stack additivity for `backtrackSteps`. -/
theorem backtrackSteps_append [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) (B₁ B₂ : List (PartialAssign V D)) :
    backtrackSteps π domList check (B₁ ++ B₂) =
      backtrackSteps π domList check B₁ + backtrackSteps π domList check B₂ :=
  backtrackSteps_append_aux π domList check _ B₁ B₂ rfl

/-- Executing `backtrackSteps` on a stack `B` sums the per-state step counts. -/
theorem backtrackSteps_eq_sum [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) (B : List (PartialAssign V D)) :
    backtrackSteps π domList check B =
      (B.map (fun A ↦ backtrackSteps π domList check [A])).sum := by
  induction B with
  | nil => simp [backtrackSteps]
  | cons A rest ih =>
    calc
      backtrackSteps π domList check (A :: rest)
        = backtrackSteps π domList check ([A] ++ rest) := rfl
      _ = backtrackSteps π domList check [A] + backtrackSteps π domList check rest :=
          backtrackSteps_append π domList check [A] rest
      _ = ((A :: rest).map (fun A ↦ backtrackSteps π domList check [A])).sum := by
          rw [ih, List.map_cons, List.sum_cons]

/-- Single-state step count at a leaf (`nextUnassigned π A = none`). -/
theorem backtrackSteps_singleton_none [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) {A : PartialAssign V D}
    (h : nextUnassigned π A = none) :
    backtrackSteps π domList check [A] = 1 := by
  rw [backtrackSteps_cons_none π domList check A [] h, backtrackSteps]

/-- Single-state step count at an internal node (`nextUnassigned π A = some x`). -/
theorem backtrackSteps_singleton_some [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) {A : PartialAssign V D} {x : V}
    (h : nextUnassigned π A = some x) :
    backtrackSteps π domList check [A] =
      1 + ((validChildren domList check A x).map
        (fun A' ↦ backtrackSteps π domList check [A'])).sum := by
  rw [backtrackSteps_cons_some π domList check A [] h, pushChildren_eq_reverse_append,
    List.append_nil, backtrackSteps_eq_sum, List.map_reverse, List.sum_reverse]

/-- Every single-state call executes at least `1` loop iteration. -/
theorem one_le_backtrackSteps_singleton [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) (A : PartialAssign V D) :
    1 ≤ backtrackSteps π domList check [A] := by
  cases h : nextUnassigned π A with
  | none => rw [backtrackSteps_singleton_none π domList check h]
  | some x =>
    rw [backtrackSteps_singleton_some π domList check h]
    omega

private theorem backtrackLoopTotal_map_toPartial_aux [DecidableEq V] (π : List V)
    (hcov : ∀ x : V, x ∈ π) (domList : V → List D) (check : PartialAssign V D → Bool) :
    ∀ m (B : List (PartialAssign V D)) (S : List (V → D)), stackPotential π domList B = m →
      (backtrackLoopTotal π hcov domList check B S).map toPartial =
        backtrackLoop π domList check B (S.map toPartial) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro B S hm
    cases B with
    | nil => simp [backtrackLoopTotal, backtrackLoop]
    | cons A rest =>
      cases h : nextUnassigned π A with
      | none =>
        rw [backtrackLoopTotal_cons_none π hcov domList check A rest S h,
          backtrackLoop_cons_none π domList check A rest (S.map toPartial) h]
        let σ : V → D := fun x ↦ (A x).get ((nextUnassigned_eq_none_iff.mp h) x (hcov x))
        have hA : toPartial σ = A := by
          funext x
          simp [σ]
        have hlt : stackPotential π domList rest < m :=
          hm ▸ stackPotential_tail_lt π domList A rest
        simpa [List.map_cons, hA] using ih _ hlt rest (σ :: S) rfl
      | some x =>
        rw [backtrackLoopTotal_cons_some π hcov domList check A rest S h,
          backtrackLoop_cons_some π domList check A rest (S.map toPartial) h]
        have hlt : stackPotential π domList (pushChildren domList check A x rest) < m :=
          hm ▸ stackPotential_pushChildren_lt π domList check A h rest
        exact ih _ hlt _ S rfl

/-- Mapping `toPartial` over `backtrackLoopTotal` agrees identically with `backtrackLoop`. -/
theorem backtrackLoopTotal_map_toPartial [DecidableEq V] (π : List V) (hcov : ∀ x : V, x ∈ π)
    (domList : V → List D) (check : PartialAssign V D → Bool)
    (B : List (PartialAssign V D)) (S : List (V → D)) :
    (backtrackLoopTotal π hcov domList check B S).map toPartial =
      backtrackLoop π domList check B (S.map toPartial) :=
  backtrackLoopTotal_map_toPartial_aux π hcov domList check _ B S rfl

/-- Mapping `toPartial` over `backtrackSolveTotal` equals `backtrackSolve`. -/
theorem backtrackSolveTotal_map_toPartial [DecidableEq V] (π : List V) (hcov : ∀ x : V, x ∈ π)
    (domList : V → List D) (check : PartialAssign V D → Bool) :
    (backtrackSolveTotal π hcov domList check).map toPartial =
      backtrackSolve π domList check :=
  backtrackLoopTotal_map_toPartial π hcov domList check [emptyAssign] []

/-! ### Soundness, Completeness, Duplicate-Freeness, and Equivalence to Brute Force -/

private theorem agree_of_mem_backtrackLoop [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) :
    ∀ n (A : PartialAssign V D), (unassigned π A).length = n →
      ∀ sol ∈ backtrackLoop π domList check [A] [], ∀ y w, A y = some w → sol y = some w := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hlen sol hsol y w hy
    cases hnext : nextUnassigned π A with
    | none =>
      rw [backtrackLoop_singleton_none π domList check hnext, List.mem_singleton] at hsol
      exact hsol ▸ hy
    | some x =>
      rw [backtrackLoop_singleton_some π domList check hnext, List.mem_flatMap] at hsol
      rcases hsol with ⟨A', hA', hsol'⟩
      simp only [validChildren, List.mem_filter, List.mem_map] at hA'
      rcases hA'.1 with ⟨v, _, rfl⟩
      have hlt : (unassigned π (Function.update A x (some v))).length < n :=
        hlen ▸ length_unassigned_update_lt hnext v
      have hyx : y ≠ x := by
        rintro rfl
        have hnone := (mem_and_none_of_nextUnassigned_eq_some hnext).2
        rw [hnone] at hy
        cases hy
      exact ih _ hlt _ rfl sol hsol' y w (by simp [hyx, hy])

private theorem mem_backtrackLoop_complete_aux {Rel : Type*} [DecidableEq V]
    (P : AutoTuningCSP Rel V D) (π : List V) (hcov : ∀ x : V, x ∈ π)
    (domList : V → List D) (hdom : ∀ x v, v ∈ P.dom x → v ∈ domList x)
    (check : PartialAssign V D → Bool) (hCheck : IsSoundPartialChecker P check)
    {σ : V → D} (hVal : P.IsValid σ) :
    ∀ n (A : PartialAssign V D), (unassigned π A).length = n →
      Extends A σ → toPartial σ ∈ backtrackLoop π domList check [A] [] := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hlen hExt
    cases hnext : nextUnassigned π A with
    | none =>
      rw [backtrackLoop_singleton_none π domList check hnext, List.mem_singleton]
      funext x
      have hsome : (A x).isSome := (nextUnassigned_eq_none_iff.mp hnext) x (hcov x)
      rcases Option.isSome_iff_exists.mp hsome with ⟨v, hv⟩
      rw [hv, toPartial_apply, hExt.apply hv]
    | some x =>
      rw [backtrackLoop_singleton_some π domList check hnext, List.mem_flatMap]
      have hnone : A x = none := (mem_and_none_of_nextUnassigned_eq_some hnext).2
      let A' := Function.update A x (some (σ x))
      have hExt' : Extends A' σ := (extends_update_some_of_none hnone (σ x)).mpr ⟨hExt, rfl⟩
      have hmem : A' ∈ validChildren domList check A x := by
        simp only [validChildren, List.mem_filter, List.mem_map]
        exact ⟨⟨σ x, hdom x (σ x) (hVal.mem_dom x), rfl⟩, hCheck.sound_prune A' σ hExt' hVal⟩
      have hlt : (unassigned π A').length < n :=
        hlen ▸ length_unassigned_update_lt hnext (σ x)
      exact ⟨A', hmem, ih _ hlt A' rfl hExt'⟩

private theorem mem_backtrackLoop_sound_aux {Rel : Type*} [DecidableEq V]
    (P : AutoTuningCSP Rel V D) (π : List V) (hcov : ∀ x : V, x ∈ π)
    (domList : V → List D) (hdom : ∀ x v, v ∈ domList x → v ∈ P.dom x)
    (check : PartialAssign V D → Bool) (hCheck : IsSoundPartialChecker P check) :
    ∀ n (A : PartialAssign V D), (unassigned π A).length = n →
      IsDomainValid P.dom A →
      (nextUnassigned π A = none → check A = true) →
      ∀ sol ∈ backtrackLoop π domList check [A] [],
        ∃ σ : V → D, sol = toPartial σ ∧ P.IsValid σ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hlen hDom hLeaf sol hsol
    cases hnext : nextUnassigned π A with
    | none =>
      rw [backtrackLoop_singleton_none π domList check hnext, List.mem_singleton] at hsol
      let σ : V → D := fun x ↦ (A x).get ((nextUnassigned_eq_none_iff.mp hnext) x (hcov x))
      have hEq : A = toPartial σ := by
        funext x
        simp [σ]
      have hσdom : ∀ x, σ x ∈ P.dom x := by
        intro x
        exact hDom.apply (by simp [hEq])
      have hEval : P.constraints.eval P.sem σ = true := by
        rw [← hCheck.complete_agree σ hσdom, ← hEq]
        exact hLeaf hnext
      exact ⟨σ, hsol.trans hEq, AutoTuningCSP.isValid_iff.mpr ⟨hσdom, hEval⟩⟩
    | some x =>
      rw [backtrackLoop_singleton_some π domList check hnext, List.mem_flatMap] at hsol
      rcases hsol with ⟨A', hA', hsol'⟩
      simp only [validChildren, List.mem_filter, List.mem_map] at hA'
      rcases hA' with ⟨⟨v, hv, rfl⟩, hchk⟩
      have hlt : (unassigned π (Function.update A x (some v))).length < n :=
        hlen ▸ length_unassigned_update_lt hnext v
      have hDom' : IsDomainValid P.dom (Function.update A x (some v)) :=
        isDomainValid_update_some hDom (hdom x v hv)
      exact ih _ hlt _ rfl hDom' (fun _ ↦ hchk) sol hsol'

private theorem nodup_backtrackLoop_aux [DecidableEq V] (π : List V)
    (domList : V → List D) (hndDom : ∀ x, (domList x).Nodup)
    (check : PartialAssign V D → Bool) :
    ∀ n (A : PartialAssign V D), (unassigned π A).length = n →
      (backtrackLoop π domList check [A] []).Nodup := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hlen
    cases hnext : nextUnassigned π A with
    | none =>
      rw [backtrackLoop_singleton_none π domList check hnext]
      exact List.nodup_singleton A
    | some x =>
      rw [backtrackLoop_singleton_some π domList check hnext, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro A' hA'
        simp only [validChildren, List.mem_filter, List.mem_map] at hA'
        rcases hA'.1 with ⟨v, _, rfl⟩
        have hlt : (unassigned π (Function.update A x (some v))).length < n :=
          hlen ▸ length_unassigned_update_lt hnext v
        exact ih _ hlt _ rfl
      · have hndChildren : (validChildren domList check A x).Nodup := by
          refine List.Nodup.filter _ ?_
          refine (hndDom x).map ?_
          intro v₁ v₂ hEq
          have hx := congrFun hEq x
          simp only [Function.update_self, Option.some.injEq] at hx
          exact hx
        refine hndChildren.imp_of_mem fun {A₁ A₂} hA₁ hA₂ hne ↦ ?_
        simp only [validChildren, List.mem_filter, List.mem_map] at hA₁ hA₂
        rcases hA₁.1 with ⟨v₁, _, rfl⟩
        rcases hA₂.1 with ⟨v₂, _, rfl⟩
        have hvne : v₁ ≠ v₂ := fun h ↦ hne (h ▸ rfl)
        intro sol hsol₁ hsol₂
        have h1 := agree_of_mem_backtrackLoop π domList check _ _ rfl sol hsol₁ x v₁ (by simp)
        have h2 := agree_of_mem_backtrackLoop π domList check _ _ rfl sol hsol₂ x v₂ (by simp)
        rw [h1] at h2
        exact hvne (Option.some.inj h2)

/-- Completeness of Algorithm 1: every valid configuration `σ` of `P` is produced by
`backtrackSolve` for any covering ordering `π` and any sound partial checker. -/
theorem backtrackSolve_complete {Rel : Type*} [DecidableEq V] (P : AutoTuningCSP Rel V D)
    (π : List V) (hcov : ∀ x : V, x ∈ π) (domList : V → List D)
    (hdom : ∀ x v, v ∈ P.dom x → v ∈ domList x) (check : PartialAssign V D → Bool)
    (hCheck : IsSoundPartialChecker P check) {σ : V → D} (hVal : P.IsValid σ) :
    toPartial σ ∈ backtrackSolve π domList check :=
  mem_backtrackLoop_complete_aux P π hcov domList hdom check hCheck hVal _ emptyAssign rfl
    (extends_emptyAssign σ)

/-- Soundness of Algorithm 1: every output of `backtrackSolve` is `toPartial σ` for a valid
configuration `σ` of `P`, provided either `V` is nonempty or `check emptyAssign = true`. -/
theorem backtrackSolve_sound {Rel : Type*} [DecidableEq V] (P : AutoTuningCSP Rel V D)
    (π : List V) (hcov : ∀ x : V, x ∈ π) (domList : V → List D)
    (hdom : ∀ x v, v ∈ domList x → v ∈ P.dom x) (check : PartialAssign V D → Bool)
    (hCheck : IsSoundPartialChecker P check)
    (hinit : Nonempty V ∨ check emptyAssign = true)
    {sol : PartialAssign V D} (hsol : sol ∈ backtrackSolve π domList check) :
    ∃ σ : V → D, sol = toPartial σ ∧ P.IsValid σ := by
  refine mem_backtrackLoop_sound_aux P π hcov domList hdom check hCheck _ emptyAssign rfl
    (isDomainValid_emptyAssign P.dom) ?_ sol hsol
  intro hnone
  rcases hinit with ⟨⟨x⟩⟩ | hchk
  · have hsome := (nextUnassigned_eq_none_iff.mp hnone) x (hcov x)
    simp at hsome
  · exact hchk

/-- Duplicate-freeness of `backtrackSolve` whenever every parameter domain list is `Nodup`. -/
theorem backtrackSolve_nodup [DecidableEq V] (π : List V) (domList : V → List D)
    (hndDom : ∀ x, (domList x).Nodup) (check : PartialAssign V D → Bool) :
    (backtrackSolve π domList check).Nodup :=
  nodup_backtrackLoop_aux π domList hndDom check _ emptyAssign rfl

/-- Exact membership characterization for `backtrackSolveTotal`: a total assignment `σ` is
returned by Algorithm 1 iff `P.IsValid σ`. -/
theorem mem_backtrackSolveTotal_iff {Rel : Type*} [DecidableEq V] (P : AutoTuningCSP Rel V D)
    (π : List V) (hcov : ∀ x : V, x ∈ π) (domList : V → List D)
    (hdom : ∀ x v, v ∈ domList x ↔ v ∈ P.dom x) (check : PartialAssign V D → Bool)
    (hCheck : IsSoundPartialChecker P check)
    (hinit : Nonempty V ∨ check emptyAssign = true) (σ : V → D) :
    σ ∈ backtrackSolveTotal π hcov domList check ↔ P.IsValid σ := by
  constructor
  · intro hmem
    have hpart : toPartial σ ∈ backtrackSolve π domList check := by
      rw [← backtrackSolveTotal_map_toPartial π hcov domList check]
      exact List.mem_map_of_mem hmem
    rcases backtrackSolve_sound P π hcov domList (fun x v ↦ (hdom x v).mp) check hCheck hinit
      hpart with ⟨τ, hEq, hVal⟩
    exact (toPartial_injective hEq) ▸ hVal
  · intro hVal
    have hpart : toPartial σ ∈ backtrackSolve π domList check :=
      backtrackSolve_complete P π hcov domList (fun x v ↦ (hdom x v).mpr) check hCheck hVal
    rw [← backtrackSolveTotal_map_toPartial π hcov domList check, List.mem_map] at hpart
    rcases hpart with ⟨τ, hτ, hEq⟩
    exact (toPartial_injective hEq) ▸ hτ

/-- Duplicate-freeness of `backtrackSolveTotal`. -/
theorem backtrackSolveTotal_nodup [DecidableEq V] (π : List V) (hcov : ∀ x : V, x ∈ π)
    (domList : V → List D) (hndDom : ∀ x, (domList x).Nodup)
    (check : PartialAssign V D → Bool) :
    (backtrackSolveTotal π hcov domList check).Nodup := by
  have hmap := backtrackSolve_nodup π domList hndDom check
  rw [← backtrackSolveTotal_map_toPartial π hcov domList check] at hmap
  exact List.Nodup.of_map toPartial hmap

/-- Main equivalence theorem for Algorithm 1 (`main.tex` §4.3.1, Algorithm 1): the set of
solutions enumerated by the iterative stack-based backtracking solver equals the brute-force
valid search space `P.validSpace`. -/
theorem backtrackSolveTotal_toFinset_eq_validSpace {Rel : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq D] (P : AutoTuningCSP Rel V D) (π : List V) (hcov : ∀ x : V, x ∈ π)
    (domList : V → List D) (hdom : ∀ x v, v ∈ domList x ↔ v ∈ P.dom x)
    (check : PartialAssign V D → Bool) (hCheck : IsSoundPartialChecker P check)
    (hinit : Nonempty V ∨ check emptyAssign = true) :
    (backtrackSolveTotal π hcov domList check).toFinset = P.validSpace := by
  ext σ
  rw [List.mem_toFinset, P.mem_validSpace_iff_isValid]
  exact mem_backtrackSolveTotal_iff P π hcov domList hdom check hCheck hinit σ

/-- Exact solution count: when domain lists have no duplicates, the length of the list returned
by Algorithm 1 equals `P.validSpace.card`. -/
theorem backtrackSolveTotal_length_eq_card_validSpace {Rel : Type*} [Fintype V] [DecidableEq V]
    (P : AutoTuningCSP Rel V D) (π : List V) (hcov : ∀ x : V, x ∈ π)
    (domList : V → List D) (hdom : ∀ x v, v ∈ domList x ↔ v ∈ P.dom x)
    (hndDom : ∀ x, (domList x).Nodup) (check : PartialAssign V D → Bool)
    (hCheck : IsSoundPartialChecker P check)
    (hinit : Nonempty V ∨ check emptyAssign = true) :
    (backtrackSolveTotal π hcov domList check).length = P.validSpace.card := by
  classical
  rw [← backtrackSolveTotal_toFinset_eq_validSpace P π hcov domList hdom check hCheck hinit,
    List.toFinset_card_of_nodup (backtrackSolveTotal_nodup π hcov domList hndDom check)]

/-- Full Algorithm 1 correctness with constraint-count variable sorting (`SortVariables(X)` in
Algorithm 1 line 594): sorting variables by number of incident constraints produces the exact
valid search space `P.validSpace`. -/
theorem backtrackSolveSorted_toFinset_eq_validSpace {Rel : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq D] (P : AutoTuningCSP Rel V D) (vars : List V) (hcov : ∀ x : V, x ∈ vars)
    (domList : V → List D) (hdom : ∀ x v, v ∈ domList x ↔ v ∈ P.dom x)
    (check : PartialAssign V D → Bool) (hCheck : IsSoundPartialChecker P check)
    (hinit : Nonempty V ∨ check emptyAssign = true) :
    (backtrackSolveSorted P.constraints vars hcov domList check).toFinset = P.validSpace :=
  backtrackSolveTotal_toFinset_eq_validSpace P (sortVariables P.constraints vars)
    (fun x ↦ (mem_sortVariables P.constraints).mpr (hcov x)) domList hdom check hCheck hinit

/-- Variable-ordering invariance of Algorithm 1: any two covering orderings `π₁, π₂` produce
the exact same set of valid configurations. -/
theorem backtrackSolveTotal_order_invariant {Rel : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq D] (P : AutoTuningCSP Rel V D) (π₁ π₂ : List V)
    (hcov₁ : ∀ x : V, x ∈ π₁) (hcov₂ : ∀ x : V, x ∈ π₂)
    (domList : V → List D) (hdom : ∀ x v, v ∈ domList x ↔ v ∈ P.dom x)
    (check : PartialAssign V D → Bool) (hCheck : IsSoundPartialChecker P check)
    (hinit : Nonempty V ∨ check emptyAssign = true) :
    (backtrackSolveTotal π₁ hcov₁ domList check).toFinset =
      (backtrackSolveTotal π₂ hcov₂ domList check).toFinset := by
  rw [backtrackSolveTotal_toFinset_eq_validSpace P π₁ hcov₁ domList hdom check hCheck hinit,
    backtrackSolveTotal_toFinset_eq_validSpace P π₂ hcov₂ domList hdom check hCheck hinit]

/-! ### Iteration Bounds and Pruning Monotonicity -/

private theorem backtrackSteps_le_subtreeBound_aux [DecidableEq V] {π : List V} (hnd : π.Nodup)
    (domList : V → List D) (check : PartialAssign V D → Bool) :
    ∀ n (A : PartialAssign V D), (unassigned π A).length = n →
      backtrackSteps π domList check [A] ≤ subtreeBound domList (unassigned π A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hlen
    cases hnext : nextUnassigned π A with
    | none =>
      rw [backtrackSteps_singleton_none π domList check hnext,
        unassigned_eq_nil_iff.mpr hnext, subtreeBound]
    | some x =>
      rw [backtrackSteps_singleton_some π domList check hnext]
      have hcons := unassigned_eq_cons_tail hnext
      set tail := (unassigned π A).tail
      rw [hcons, subtreeBound]
      have hsum :
          ((validChildren domList check A x).map
            (fun A' ↦ backtrackSteps π domList check [A'])).sum ≤
          (validChildren domList check A x).length * subtreeBound domList tail := by
        refine list_sum_le_length_mul_of_le _ _ _ fun A' hA' ↦ ?_
        simp only [validChildren, List.mem_filter, List.mem_map] at hA'
        rcases hA'.1 with ⟨v, _, rfl⟩
        have hlt : (unassigned π (Function.update A x (some v))).length < n :=
          hlen ▸ length_unassigned_update_lt hnext v
        have hEqTail : unassigned π (Function.update A x (some v)) = tail :=
          unassigned_update_eq_tail_of_nodup hnd hnext v
        rw [← hEqTail]
        exact ih _ hlt _ rfl
      have hlenC : (validChildren domList check A x).length ≤ (domList x).length := by
        have h1 := List.length_filter_le check
          ((domList x).map (fun v ↦ Function.update A x (some v)))
        simpa [validChildren] using h1
      calc
        1 + ((validChildren domList check A x).map
              (fun A' ↦ backtrackSteps π domList check [A'])).sum
          ≤ 1 + (validChildren domList check A x).length * subtreeBound domList tail :=
            Nat.add_le_add_left hsum 1
        _ ≤ 1 + (domList x).length * subtreeBound domList tail :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hlenC) 1

/-- Worst-case iteration bound for Algorithm 1: for any duplicate-free ordering `π`, the total
number of `while`-loop iterations never exceeds `subtreeBound domList π`. -/
theorem backtrackSteps_le_subtreeBound [DecidableEq V] {π : List V} (hnd : π.Nodup)
    (domList : V → List D) (check : PartialAssign V D → Bool) :
    backtrackSteps π domList check [emptyAssign] ≤ subtreeBound domList π := by
  have hu : unassigned π (emptyAssign : PartialAssign V D) = π := by
    simp [unassigned]
  simpa [hu] using backtrackSteps_le_subtreeBound_aux hnd domList check _ emptyAssign rfl

private theorem backtrackSteps_unconstrained_aux [DecidableEq V] {π : List V} (hnd : π.Nodup)
    (domList : V → List D) :
    ∀ n (A : PartialAssign V D), (unassigned π A).length = n →
      backtrackSteps π domList (fun _ ↦ true) [A] = subtreeBound domList (unassigned π A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hlen
    cases hnext : nextUnassigned π A with
    | none =>
      rw [backtrackSteps_singleton_none π domList _ hnext,
        unassigned_eq_nil_iff.mpr hnext, subtreeBound]
    | some x =>
      rw [backtrackSteps_singleton_some π domList _ hnext]
      have hcons := unassigned_eq_cons_tail hnext
      set tail := (unassigned π A).tail
      rw [hcons, subtreeBound]
      have hvc : validChildren domList (fun _ ↦ true) A x =
          (domList x).map (fun v ↦ Function.update A x (some v)) := by
        simp [validChildren]
      rw [hvc, List.map_map]
      have hconst :
          ((domList x).map (fun v ↦ backtrackSteps π domList (fun _ ↦ true)
            [Function.update A x (some v)])).sum =
          (domList x).length * subtreeBound domList tail := by
        have hmapEq :
            (domList x).map (fun v ↦ backtrackSteps π domList (fun _ ↦ true)
              [Function.update A x (some v)]) =
            List.replicate (domList x).length (subtreeBound domList tail) := by
          refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
          · simp
          · simp only [List.getElem_map, List.getElem_replicate]
            have hi : i < (domList x).length := by simpa using hi₁
            set v := (domList x)[i]'hi
            have hlt : (unassigned π (Function.update A x (some v))).length < n :=
              hlen ▸ length_unassigned_update_lt hnext v
            have hEqTail : unassigned π (Function.update A x (some v)) = tail :=
              unassigned_update_eq_tail_of_nodup hnd hnext v
            rw [← hEqTail]
            exact ih _ hlt _ rfl
        simp [hmapEq]
      simpa only [Function.comp_def] using congrArg (1 + ·) hconst

/-- Tightness of `subtreeBound`: without pruning (`check = fun _ ↦ true`), Algorithm 1 executes
exactly `subtreeBound domList π` iterations. -/
theorem backtrackSteps_unconstrained_eq_subtreeBound [DecidableEq V] {π : List V} (hnd : π.Nodup)
    (domList : V → List D) :
    backtrackSteps π domList (fun _ ↦ true) [emptyAssign] = subtreeBound domList π := by
  have hu : unassigned π (emptyAssign : PartialAssign V D) = π := by
    simp [unassigned]
  simpa [hu] using backtrackSteps_unconstrained_aux hnd domList _ emptyAssign rfl

/-- Exact 2-variable unfolding of `backtrackSteps` for distinct parameters `a ≠ b`: counts the
root visit, each surviving first-level assignment `A₁`, and each surviving second-level leaf. -/
theorem backtrackSteps_pair [DecidableEq V] {a b : V} (hab : a ≠ b)
    (domList : V → List D) (check : PartialAssign V D → Bool) :
    backtrackSteps [a, b] domList check [emptyAssign] =
      1 + ((validChildren domList check emptyAssign a).map fun A₁ ↦
        1 + (validChildren domList check A₁ b).length).sum := by
  have hroot : nextUnassigned [a, b] (emptyAssign : PartialAssign V D) = some a :=
    nextUnassigned_cons_of_none (emptyAssign_apply a)
  rw [backtrackSteps_singleton_some [a, b] domList check hroot]
  congr 1
  congr 1
  refine List.map_congr_left fun A₁ hA₁ ↦ ?_
  simp only [validChildren, List.mem_filter, List.mem_map] at hA₁
  rcases hA₁.1 with ⟨v, _, rfl⟩
  have hnext₁ : nextUnassigned [a, b] (Function.update emptyAssign a (some v)) = some b := by
    rw [nextUnassigned_cons_of_some (Function.update_self a (some v) emptyAssign)]
    exact nextUnassigned_cons_of_none (by simp [Function.update_of_ne hab.symm])
  rw [backtrackSteps_singleton_some [a, b] domList check hnext₁]
  congr 1
  have hleaves :
      (validChildren domList check (Function.update emptyAssign a (some v)) b).map
        (fun A₂ ↦ backtrackSteps [a, b] domList check [A₂]) =
      List.replicate
        (validChildren domList check (Function.update emptyAssign a (some v)) b).length 1 := by
    refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
    · simp
    · simp only [List.getElem_map, List.getElem_replicate]
      have hi : i < (validChildren domList check
          (Function.update emptyAssign a (some v)) b).length := by
        simpa using hi₁
      set A₂ := (validChildren domList check
          (Function.update emptyAssign a (some v)) b)[i]'hi
      have hmem : A₂ ∈ validChildren domList check (Function.update emptyAssign a (some v)) b :=
        List.getElem_mem hi
      simp only [validChildren, List.mem_filter, List.mem_map] at hmem
      rcases hmem.1 with ⟨w, _, hEq⟩
      rw [← hEq]
      have hnone :
          nextUnassigned [a, b]
            (Function.update (Function.update emptyAssign a (some v)) b (some w)) = none := by
        rw [nextUnassigned_cons_of_some (v := v) (by simp [Function.update_of_ne hab]),
          nextUnassigned_cons_of_some (v := w) (by simp),
          nextUnassigned_nil]
      exact backtrackSteps_singleton_none [a, b] domList check hnone
  simp [hleaves]

private theorem list_sum_map_le_of_sublist {α : Type*} {l₁ l₂ : List α} (hsub : l₁.Sublist l₂)
    {f g : α → ℕ} (hfg : ∀ a ∈ l₁, f a ≤ g a) :
    (l₁.map f).sum ≤ (l₂.map g).sum := by
  induction hsub with
  | slnil => exact le_rfl
  | @cons l₁ l₂ a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have htail := ih hfg
    omega
  | @cons_cons l₁ l₂ a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := hfg a List.mem_cons_self
    have htail := ih fun b hb ↦ hfg b (List.mem_cons_of_mem a hb)
    exact Nat.add_le_add ha htail

private theorem list_filter_sublist_of_imp {α : Type*} (l : List α) {p q : α → Bool}
    (hpq : ∀ a, p a = true → q a = true) :
    (l.filter p).Sublist (l.filter q) := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons a l ih =>
    simp only [List.filter_cons]
    cases hp : p a
    · cases hq : q a
      · exact ih
      · exact List.Sublist.cons a ih
    · rw [hpq a hp]
      exact List.Sublist.cons_cons a ih

private theorem backtrackSteps_mono_check_aux [DecidableEq V] (π : List V)
    (domList : V → List D) {check₁ check₂ : PartialAssign V D → Bool}
    (himp : ∀ A, check₁ A = true → check₂ A = true) :
    ∀ n (A : PartialAssign V D), (unassigned π A).length = n →
      backtrackSteps π domList check₁ [A] ≤ backtrackSteps π domList check₂ [A] := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hlen
    cases hnext : nextUnassigned π A with
    | none =>
      rw [backtrackSteps_singleton_none π domList check₁ hnext,
        backtrackSteps_singleton_none π domList check₂ hnext]
    | some x =>
      rw [backtrackSteps_singleton_some π domList check₁ hnext,
        backtrackSteps_singleton_some π domList check₂ hnext]
      refine Nat.add_le_add_left ?_ 1
      refine list_sum_map_le_of_sublist
        (list_filter_sublist_of_imp _ himp) fun A' hA' ↦ ?_
      simp only [List.mem_filter, List.mem_map] at hA'
      rcases hA'.1 with ⟨v, _, rfl⟩
      have hlt : (unassigned π (Function.update A x (some v))).length < n :=
        hlen ▸ length_unassigned_update_lt hnext v
      exact ih _ hlt _ rfl

/-- Pruning monotonicity theorem (`main.tex` §4.2, §4.3.2): if `check₁` is a stricter partial
checker than `check₂` (`∀ A, check₁ A = true → check₂ A = true`), then Algorithm 1 with
`check₁` visits at most as many search states as Algorithm 1 with `check₂`. -/
theorem backtrackSteps_mono_check [DecidableEq V] (π : List V) (domList : V → List D)
    {check₁ check₂ : PartialAssign V D → Bool}
    (himp : ∀ A, check₁ A = true → check₂ A = true) :
    backtrackSteps π domList check₁ [emptyAssign] ≤
      backtrackSteps π domList check₂ [emptyAssign] :=
  backtrackSteps_mono_check_aux π domList himp _ emptyAssign rfl

/-- Search-tree reachability of partial assignment `A` from root `A₀` under Algorithm 1. -/
inductive Reachable [DecidableEq V] (π : List V) (domList : V → List D)
    (check : PartialAssign V D → Bool) (A₀ : PartialAssign V D) :
    PartialAssign V D → Prop where
  /-- The root assignment `A₀` is reachable. -/
  | root : Reachable π domList check A₀ A₀
  /-- Extending a reachable assignment along `nextUnassigned` with a passing child is reachable. -/
  | step {A : PartialAssign V D} {x : V} {v : D} :
      Reachable π domList check A₀ A →
      nextUnassigned π A = some x →
      v ∈ domList x →
      check (Function.update A x (some v)) = true →
      Reachable π domList check A₀ (Function.update A x (some v))

private theorem list_sum_map_lt_of_sublist_strict {α : Type*} {l₁ l₂ : List α}
    (hsub : l₁.Sublist l₂) {f g : α → ℕ}
    (hfg : ∀ a ∈ l₁, f a ≤ g a)
    (hlt : ∃ a ∈ l₁, f a < g a) :
    (l₁.map f).sum < (l₂.map g).sum := by
  induction hsub with
  | slnil =>
    rcases hlt with ⟨_, hmem, _⟩
    cases hmem
  | @cons l₁ l₂ a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have htail := ih hfg hlt
    omega
  | @cons_cons l₁ l₂ a hsub ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases hlt with ⟨b, hb, hbfg⟩
    rcases List.mem_cons.mp hb with rfl | hbtail
    · have htail := list_sum_map_le_of_sublist hsub fun c hc ↦ hfg c (List.mem_cons_of_mem b hc)
      omega
    · have ha := hfg a List.mem_cons_self
      have htail := ih (fun c hc ↦ hfg c (List.mem_cons_of_mem a hc)) ⟨b, hbtail, hbfg⟩
      omega

private theorem list_sum_map_lt_of_filter_drop {α : Type*} (l : List α) {p q : α → Bool}
    (hpq : ∀ a, p a = true → q a = true) {f g : α → ℕ}
    (hfg : ∀ a ∈ l.filter p, f a ≤ g a)
    (hdrop : ∃ a ∈ l, p a = false ∧ q a = true ∧ 0 < g a) :
    ((l.filter p).map f).sum < ((l.filter q).map g).sum := by
  induction l with
  | nil =>
    rcases hdrop with ⟨_, hmem, _⟩
    cases hmem
  | cons a l ih =>
    simp only [List.filter_cons]
    rcases hdrop with ⟨b, hb, hbp, hbq, hbg⟩
    rcases List.mem_cons.mp hb with rfl | hbtail
    · rw [hbp, hbq]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      have htail := list_sum_map_le_of_sublist (list_filter_sublist_of_imp l hpq)
        (by
          intro c hc
          have hmem : c ∈ (b :: l).filter p := by
            simp [hbp, hc]
          exact hfg c hmem)
      omega
    · cases hpa : p a
      · cases hqa : q a
        · exact ih (fun c hc ↦ hfg c (by simp [hpa, hc]))
            ⟨b, hbtail, hbp, hbq, hbg⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          have htail := ih (fun c hc ↦ hfg c (by simp [hpa, hc]))
            ⟨b, hbtail, hbp, hbq, hbg⟩
          omega
      · rw [hpq a hpa]
        simp only [↓reduceIte, List.map_cons, List.sum_cons]
        have ha : f a ≤ g a := hfg a (by simp [hpa])
        have htail := ih (fun c hc ↦ hfg c (by simp [hpa, hc]))
          ⟨b, hbtail, hbp, hbq, hbg⟩
        omega

private theorem backtrackSteps_lt_of_reachable_lt [DecidableEq V] (π : List V)
    (domList : V → List D) {check₁ check₂ : PartialAssign V D → Bool}
    (himp : ∀ A, check₁ A = true → check₂ A = true)
    {A₀ A : PartialAssign V D} (hR : Reachable π domList check₁ A₀ A)
    (hltA : backtrackSteps π domList check₁ [A] < backtrackSteps π domList check₂ [A]) :
    backtrackSteps π domList check₁ [A₀] < backtrackSteps π domList check₂ [A₀] := by
  induction hR with
  | root => exact hltA
  | @step B x v _ hnext hv hchk ih =>
    apply ih
    rw [backtrackSteps_singleton_some π domList check₁ hnext,
      backtrackSteps_singleton_some π domList check₂ hnext]
    refine Nat.add_lt_add_left ?_ 1
    refine list_sum_map_lt_of_sublist_strict (list_filter_sublist_of_imp _ himp)
      (fun A' _ ↦ backtrackSteps_mono_check_aux π domList himp _ A' rfl) ?_
    refine ⟨Function.update B x (some v), ?_, hltA⟩
    simp only [List.mem_filter, List.mem_map]
    exact ⟨⟨v, hv, rfl⟩, hchk⟩

/-- Strict pruning speedup theorem (`main.tex` §4.2, §4.3.2): if `check₁` is stricter than
`check₂` and prunes at least one child of some `check₁`-reachable state that `check₂` accepts,
then Algorithm 1 with `check₁` executes strictly fewer loop iterations than with `check₂`. -/
theorem backtrackSteps_lt_of_pruned [DecidableEq V] (π : List V) (domList : V → List D)
    {check₁ check₂ : PartialAssign V D → Bool}
    (himp : ∀ A, check₁ A = true → check₂ A = true)
    {A : PartialAssign V D} (hR : Reachable π domList check₁ emptyAssign A)
    {x : V} (hnext : nextUnassigned π A = some x) {v : D} (hv : v ∈ domList x)
    (hpruned : check₁ (Function.update A x (some v)) = false)
    (hkept : check₂ (Function.update A x (some v)) = true) :
    backtrackSteps π domList check₁ [emptyAssign] <
      backtrackSteps π domList check₂ [emptyAssign] := by
  refine backtrackSteps_lt_of_reachable_lt π domList himp hR ?_
  rw [backtrackSteps_singleton_some π domList check₁ hnext,
    backtrackSteps_singleton_some π domList check₂ hnext]
  refine Nat.add_lt_add_left ?_ 1
  refine list_sum_map_lt_of_filter_drop
    ((domList x).map (fun w ↦ Function.update A x (some w)))
    himp
    (fun A' _ ↦ backtrackSteps_mono_check_aux π domList himp _ A' rfl) ?_
  refine ⟨Function.update A x (some v), List.mem_map_of_mem hv, hpruned, hkept, ?_⟩
  exact one_le_backtrackSteps_singleton π domList check₂ _

/-! ### Edge-Case Sharpness for Empty Variable Set -/

/-- Edge-case sharpness for Algorithm 1 (`main.tex` lines 595–602): when the variable set `V`
is empty and `C` contains a false nullary constraint, the unguarded initial stack push
`B ← ⟨([], ∅)⟩` causes `backtrackSolve` to return `[emptyAssign]` even though `validSpace` is
empty, demonstrating that the hypothesis `Nonempty V ∨ check emptyAssign = true` in
`backtrackSolve_sound` is sharp. -/
theorem backtrackSolve_empty_vars_false_nullary_counterexample :
    let P : AutoTuningCSP Bool Empty Unit :=
      { dom := fun x ↦ x.elim
        constraints := [⟨false, []⟩]
        sem := fun b _ ↦ b }
    backtrackSolve ([] : List Empty) (fun x ↦ x.elim)
        (checkCompleteScopes P.sem P.constraints) = [emptyAssign] ∧
      P.validSpace = ∅ := by
  constructor
  · simp [backtrackSolve, backtrackLoop, nextUnassigned]
  · ext σ
    simp [AutoTuningCSP.mem_validSpace_iff_isValid, AutoTuningCSP.isValid_iff,
      CSP.eval, Constraint.eval]

end Primitives

end Papers.arxiv_2509_26253
