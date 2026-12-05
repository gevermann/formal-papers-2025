module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbert Fokkink, Gandhar Joshi,
   "Anti-recurrence sequences", arXiv:2506.13337, https://arxiv.org/abs/2506.13337. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.Decimation
public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Digits.Defs
public import Papers.arxiv_2506_13337.Construction
public import Papers.arxiv_2506_13337.Defs
public import TauCeti.Computability.AutomaticSequence
public import TauCeti.Computability.DFAO

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Computability.AutomaticSequence.ReadingDirection

/-!
# Automaticity of $A_1$-Bounded Anti-Recurrence Sequences

This module formalizes Section 4 (lines 962–1049) of Robbert Fokkink and Gandhar Joshi,
*Anti-recurrence sequences* (`arXiv:2506.13337`), proving that every $A_1$-bounded linear form
`a : Fin k → ℕ` (`2 ≤ k`, `∀ j, 0 < a j`, `IsA1Bounded a`) generates an anti-recurrence sequence
whose shifted difference sequence `n ↦ (antiRecSeq a n : ℤ) - (kappa a : ℤ) * (n + 1)` is
`trace a`-automatic and computed by a `(2 * trace a - 1)`-state DFAO.

All sequences are indexed from `0 : ℕ` (`antiRecSeq a n` is $A_{n+1}$, `nonAntiRecSeq a i` is
$B_{i+1}$, and the `n`-th interval `[\kappa n + 1, \kappa (n + 1)]` corresponds to $I_{n+1}$).

## Main declarations

- `A1BoundedAlphabet`, `card_a1BoundedAlphabet`, `a1BoundedInit`: the `(2 * trace a - 1)`-letter
  alphabet `[initTerm a - (trace a - 1), initTerm a + (trace a - 1)]` (encoded overflow-free in
  `ℕ`) and its initial state `initTerm a`.
- `a1BoundedStep`, `a1BoundedStep_eq`, `a1BoundedMorphism`, `isProlongable_a1BoundedMorphism`,
  `le_fixedPoint_a1BoundedMorphism`: the prolongable `trace a`-uniform morphism on
  `A1BoundedAlphabet a` and the boundary invariant `k + 1 ≤ (fixedPoint ... n).1` (covering
  the `k = 2`, `a 1 = 1` boundary case where `2` lies in `A1BoundedAlphabet a` but is never
  reached).
- `a1Bounded_eq_fixedPoint`, `nonAntiRecSeq_eq_a1Bounded`: exact identification of `antiRecSeq a`
  and `nonAntiRecSeq a` with the fixed point of `a1BoundedMorphism` via `antiRecSeq_unique`.
- `a1Bounded_mem_interval`, `a1Bounded_initial_block`, `a1Bounded_arithmetic_progression`,
  `a1Bounded_residue_range`: Lemma 11 and the arithmetic progression
  `antiRecSeq a (n * trace a) = antiRecSeq a 0 + n * trace a * kappa a`.
- `isAutomatic_of_isA1Bounded`, `isAutomatic_shiftRightPad_of_isA1Bounded`,
  `exists_dfao_card_le_of_isA1Bounded`: Theorem 12.
- `isA1Bounded_antiHoradam_of_le_two`, `isAutomatic_antiHoradam_of_le_two`: the anti-Horadam
  corollary for `2`-dimensional forms `![a₁, a₂]` with `a₂ ≤ 2`.

## Source correspondence

- Lemma 11 (`antirecurrence.tex`, lines 993–1031):
  `a1Bounded_mem_interval`, `a1Bounded_initial_block`, `a1Bounded_arithmetic_progression`,
  `a1Bounded_residue_range`.
- Theorem 12 (`antirecurrence.tex`, lines 1036–1049):
  `A1BoundedAlphabet`, `card_a1BoundedAlphabet`, `a1BoundedMorphism`,
  `isProlongable_a1BoundedMorphism`, `isAutomatic_of_isA1Bounded`,
  `isAutomatic_shiftRightPad_of_isA1Bounded`, `exists_dfao_card_le_of_isA1Bounded`.
- Anti-Horadam corollary (`antirecurrence.tex`, lines 962–964,
  979–980): `isA1Bounded_antiHoradam_of_le_two`, `isAutomatic_antiHoradam_of_le_two`.
-/

public section

namespace Papers.arxiv_2506_13337

open scoped BigOperators

/-! ### Alphabet, step function, and prolongable uniform morphism -/

section AlphabetAndMorphism

/-- The `(2 * trace a - 1)`-letter residue alphabet `[initTerm a - (trace a - 1),
initTerm a + (trace a - 1)]`, stored overflow-free in `ℕ`. -/
@[ext]
structure A1BoundedAlphabet {k : ℕ} (a : Fin k → ℕ) : Type where
  /-- The residue `antiRecSeq a n - kappa a * n`. -/
  val : ℕ
  /-- Lower bound `initTerm a - (trace a - 1) ≤ val` in overflow-free `ℕ` form. -/
  lower : initTerm a + 1 ≤ val + trace a
  /-- Upper bound `val ≤ initTerm a + (trace a - 1)` in overflow-free `ℕ` form. -/
  upper : val + 1 ≤ initTerm a + trace a

/-- Definitional lower bound for an element of `A1BoundedAlphabet a`. -/
theorem a1BoundedAlphabet_lower {k : ℕ} {a : Fin k → ℕ} (r : A1BoundedAlphabet a) :
    initTerm a + 1 ≤ r.val + trace a :=
  r.lower

/-- Definitional upper bound for an element of `A1BoundedAlphabet a`. -/
theorem a1BoundedAlphabet_upper {k : ℕ} {a : Fin k → ℕ} (r : A1BoundedAlphabet a) :
    r.val + 1 ≤ initTerm a + trace a :=
  r.upper

instance {k : ℕ} (a : Fin k → ℕ) : DecidableEq (A1BoundedAlphabet a) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) A1BoundedAlphabet.ext_iff.symm

instance {k : ℕ} (a : Fin k → ℕ) : Fintype (A1BoundedAlphabet a) :=
  Fintype.ofEquiv (Finset.Ico (initTerm a + 1 - trace a) (initTerm a + trace a))
    { toFun := fun x ↦
        ⟨x.1, by have := (Finset.mem_Ico.mp x.2).1; omega,
          by have := (Finset.mem_Ico.mp x.2).2; omega⟩
      invFun := fun r ↦
        ⟨r.val, Finset.mem_Ico.mpr ⟨by have := r.lower; omega, by have := r.upper; omega⟩⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }

private lemma trace_le_initTerm {k : ℕ} (a : Fin k → ℕ) : trace a ≤ initTerm a := by
  rw [trace_def, initTerm_def]
  exact Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left (a j) (Nat.succ_pos j.1)

private lemma one_le_choose_two {k : ℕ} (hk : 2 ≤ k) : 1 ≤ k.choose 2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [show 2 = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
    change 1 ≤ k + k.choose 2
    omega

private lemma le_choose_two_of_three_le {k : ℕ} (hk : 3 ≤ k) : k ≤ k.choose 2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk' ih =>
    rw [show 2 = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
    change k + 1 ≤ k + k.choose 2
    omega

private lemma trace_add_choose_le_initTerm {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ j, 0 < a j) :
    trace a + k.choose 2 ≤ initTerm a := by
  simpa [antiRecSeq_zero_eq hk ha] using trace_add_choose_le_antiRecSeq_zero hk ha

/-- Exact cardinality of `A1BoundedAlphabet a`: `2 * trace a - 1` whenever `2 ≤ k` and all
entries of `a` are positive. -/
theorem card_a1BoundedAlphabet {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j) :
    Fintype.card (A1BoundedAlphabet a) = 2 * trace a - 1 := by
  let e : A1BoundedAlphabet a ≃
      Finset.Ico (initTerm a + 1 - trace a) (initTerm a + trace a) :=
    { toFun := fun r ↦
        ⟨r.val, Finset.mem_Ico.mpr ⟨by have := r.lower; omega, by have := r.upper; omega⟩⟩
      invFun := fun x ↦
        ⟨x.1, by have := (Finset.mem_Ico.mp x.2).1; omega,
          by have := (Finset.mem_Ico.mp x.2).2; omega⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Nat.card_Ico]
  have htr : 2 ≤ trace a := le_trans hk (le_trace ha)
  have hle : trace a ≤ initTerm a := trace_le_initTerm a
  omega

/-- Every residue `r : A1BoundedAlphabet a` satisfies `2 ≤ r.1` when `2 ≤ k` and
`∀ j, 0 < a j`. -/
theorem two_le_of_a1BoundedAlphabet {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    (r : A1BoundedAlphabet a) :
    2 ≤ r.1 := by
  have h1 : trace a + 1 ≤ initTerm a :=
    le_trans (Nat.add_le_add_left (one_le_choose_two hk) (trace a))
      (trace_add_choose_le_initTerm hk ha)
  have h2 := r.lower
  omega

/-- Under `IsA1Bounded a`, every residue `r : A1BoundedAlphabet a` satisfies `r.1 ≤ kappa a`. -/
theorem le_kappa_of_a1BoundedAlphabet {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    (hbd : IsA1Bounded a) (r : A1BoundedAlphabet a) :
    r.1 ≤ kappa a := by
  have hA1 : initTerm a ≤ (k - 1) * trace a + 2 := (isA1Bounded_iff_initTerm hk ha).mp hbd
  have hup := r.upper
  have hkt : (k - 1) * trace a + trace a = k * trace a := by
    calc
      (k - 1) * trace a + trace a = (k - 1 + 1) * trace a := by ring
      _ = k * trace a := by rw [Nat.sub_add_cancel (by omega)]
  rw [kappa_def]
  omega

/-- The initial symbol of `A1BoundedAlphabet a`, with value `initTerm a`. -/
def a1BoundedInit {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j) :
    A1BoundedAlphabet a where
  val := initTerm a
  lower := by have := le_trace ha; omega
  upper := by have := le_trace ha; omega

/-- The underlying numerical value of `a1BoundedInit hk ha` is `initTerm a`. -/
@[simp]
theorem a1BoundedInit_val {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j) :
    (a1BoundedInit hk ha).1 = initTerm a :=
  (rfl)

/-- Transition step computing the next residue from residue `r` and digit `t : Fin (trace a)` via
the block anti-recurrence sum modulo `kappa a`. -/
def a1BoundedStep {k : ℕ} (a : Fin k → ℕ) (r : ℕ) (t : Fin (trace a)) : ℕ :=
  (∑ j : Fin k,
    a j * (if t.1 * k + j.1 + 1 < r then t.1 * k + j.1 + 1 else t.1 * k + j.1 + 2)) -
    kappa a * t.1

/-- Definitional unfolding of `a1BoundedStep`. -/
theorem a1BoundedStep_def {k : ℕ} (a : Fin k → ℕ) (r : ℕ) (t : Fin (trace a)) :
    a1BoundedStep a r t =
      (∑ j : Fin k,
        a j * (if t.1 * k + j.1 + 1 < r then t.1 * k + j.1 + 1 else t.1 * k + j.1 + 2)) -
        kappa a * t.1 :=
  (rfl)

private lemma a1BoundedStep_sum_eq {k : ℕ} (a : Fin k → ℕ) (r : ℕ) (t : Fin (trace a)) :
    (∑ j : Fin k,
      a j * (if t.1 * k + j.1 + 1 < r then t.1 * k + j.1 + 1 else t.1 * k + j.1 + 2)) =
      t.1 * k * trace a + initTerm a +
        ∑ j : Fin k, (if r ≤ t.1 * k + j.1 + 1 then a j else 0) := by
  have hterm : ∀ j : Fin k,
      a j * (if t.1 * k + j.1 + 1 < r then t.1 * k + j.1 + 1 else t.1 * k + j.1 + 2) =
        t.1 * k * a j + (j.1 + 1) * a j + (if r ≤ t.1 * k + j.1 + 1 then a j else 0) := by
    intro j
    split_ifs <;> try omega
    · ring
    · ring
  have htr : t.1 * k * trace a = ∑ j : Fin k, t.1 * k * a j :=
    calc
      t.1 * k * trace a = t.1 * k * ∑ j : Fin k, a j := congrArg (t.1 * k * ·) (trace_def a)
      _ = ∑ j : Fin k, t.1 * k * a j := Finset.mul_sum Finset.univ a (t.1 * k)
  have hinit : initTerm a = ∑ j : Fin k, (j.1 + 1) * a j := initTerm_def a
  calc
    (∑ j : Fin k,
      a j * (if t.1 * k + j.1 + 1 < r then t.1 * k + j.1 + 1 else t.1 * k + j.1 + 2))
      = ∑ j : Fin k,
          (t.1 * k * a j + (j.1 + 1) * a j + (if r ≤ t.1 * k + j.1 + 1 then a j else 0)) :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = (∑ j : Fin k, t.1 * k * a j) + (∑ j : Fin k, (j.1 + 1) * a j) +
          ∑ j : Fin k, (if r ≤ t.1 * k + j.1 + 1 then a j else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = t.1 * k * trace a + initTerm a +
          ∑ j : Fin k, (if r ≤ t.1 * k + j.1 + 1 then a j else 0) := by
        rw [← htr, ← hinit]

/-- Explicit residue identity:
`a1BoundedStep a r t = initTerm a + (∑ j, if r ≤ t.1 * k + j.1 + 1 then a j else 0) - t.1`. -/
theorem a1BoundedStep_eq {k : ℕ} (a : Fin k → ℕ) (r : ℕ) (t : Fin (trace a)) :
    a1BoundedStep a r t =
      initTerm a + (∑ j : Fin k, if r ≤ t.1 * k + j.1 + 1 then a j else 0) - t.1 := by
  have hle : t.1 ≤ initTerm a := le_trans t.2.le (trace_le_initTerm a)
  rw [a1BoundedStep_def, a1BoundedStep_sum_eq, kappa_def]
  have hkt : (k * trace a + 1) * t.1 = t.1 * k * trace a + t.1 := by ring
  rw [hkt]
  omega

/-- Additive form of `a1BoundedStep`, showing no `ℕ`-subtraction truncation occurs. -/
theorem a1BoundedStep_add_kappa_mul {k : ℕ} (a : Fin k → ℕ) (r : ℕ) (t : Fin (trace a)) :
    a1BoundedStep a r t + kappa a * t.1 =
      ∑ j : Fin k,
        a j * (if t.1 * k + j.1 + 1 < r then t.1 * k + j.1 + 1 else t.1 * k + j.1 + 2) := by
  have hle : t.1 ≤ initTerm a := le_trans t.2.le (trace_le_initTerm a)
  rw [a1BoundedStep_def, Nat.sub_add_cancel]
  rw [a1BoundedStep_sum_eq, kappa_def]
  have hkt : (k * trace a + 1) * t.1 = t.1 * k * trace a + t.1 := by ring
  rw [hkt]
  omega

/-- Every step image of an alphabet element `r : A1BoundedAlphabet a` remains inside
`A1BoundedAlphabet a`. -/
theorem a1BoundedStep_mem {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    (r : A1BoundedAlphabet a) (t : Fin (trace a)) :
    initTerm a + 1 ≤ a1BoundedStep a r.1 t + trace a ∧
      a1BoundedStep a r.1 t + 1 ≤ initTerm a + trace a := by
  rw [a1BoundedStep_eq]
  set tail := ∑ j : Fin k, if r.1 ≤ t.1 * k + j.1 + 1 then a j else 0
  have htail_le : tail ≤ trace a := by
    rw [trace_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs <;> omega
  have ht_lt : t.1 < trace a := t.2
  have hti : t.1 ≤ initTerm a := le_trans ht_lt.le (trace_le_initTerm a)
  refine ⟨by omega, ?_⟩
  rcases Nat.eq_zero_or_pos t.1 with ht0 | htpos
  · have hr2 : 2 ≤ r.1 := two_le_of_a1BoundedAlphabet hk ha r
    let j0 : Fin k := ⟨0, by omega⟩
    have hj0_zero : (if r.1 ≤ t.1 * k + j0.1 + 1 then a j0 else 0) = 0 := by
      simp [j0, ht0, show ¬(r.1 ≤ 1) by omega]
    have hsplit_tail :
        tail = (if r.1 ≤ t.1 * k + j0.1 + 1 then a j0 else 0) +
          ∑ j ∈ Finset.univ.erase j0, if r.1 ≤ t.1 * k + j.1 + 1 then a j else 0 :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)).symm
    have hsplit_tr :
        trace a = a j0 + ∑ j ∈ Finset.univ.erase j0, a j := by
      rw [trace_def]
      exact (Finset.add_sum_erase Finset.univ a (Finset.mem_univ j0)).symm
    have herase :
        (∑ j ∈ Finset.univ.erase j0, if r.1 ≤ t.1 * k + j.1 + 1 then a j else 0) ≤
          ∑ j ∈ Finset.univ.erase j0, a j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs <;> omega
    have ha0 : 1 ≤ a j0 := ha j0
    omega
  · omega

/-- At digit `0`, if `k + 1 ≤ r` then `a1BoundedStep a r 0 = initTerm a`. -/
theorem a1BoundedStep_zero_eq {k : ℕ} {a : Fin k → ℕ} (ha : ∀ j, 0 < a j) (hk0 : 0 < k)
    {r : ℕ} (hr : k + 1 ≤ r) :
    have : NeZero (trace a) := ⟨by have := le_trace ha; omega⟩
    a1BoundedStep a r 0 = initTerm a := by
  have htr : 0 < trace a := lt_of_lt_of_le hk0 (le_trace ha)
  have : NeZero (trace a) := ⟨htr.ne'⟩
  suffices h : a1BoundedStep a r 0 = initTerm a from h
  rw [a1BoundedStep_eq]
  have htail0 :
      (∑ j : Fin k, if r ≤ (0 : Fin (trace a)).1 * k + j.1 + 1 then a j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    rw [Fin.val_zero, zero_mul, zero_add] at h
    have := j.2
    omega
  rw [htail0, Nat.add_zero, Fin.val_zero, Nat.sub_zero]

/-- Every output of `a1BoundedStep` from `r : A1BoundedAlphabet a` is at least `k + 1`, including
in the boundary case `k = 2, a 1 = 1` where `2 ∈ A1BoundedAlphabet a`. -/
theorem le_a1BoundedStep {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    (r : A1BoundedAlphabet a) (t : Fin (trace a)) :
    k + 1 ≤ a1BoundedStep a r.1 t := by
  rw [a1BoundedStep_eq]
  set tail := ∑ j : Fin k, if r.1 ≤ t.1 * k + j.1 + 1 then a j else 0
  have hA1 : trace a + k.choose 2 ≤ initTerm a := trace_add_choose_le_initTerm hk ha
  have ht_lt : t.1 < trace a := t.2
  by_cases hk3 : 3 ≤ k
  · have hch : k ≤ k.choose 2 := le_choose_two_of_three_le hk3
    omega
  · obtain rfl : k = 2 := by omega
    let j1 : Fin 2 := 1
    have hA1_eq : initTerm a = trace a + a j1 := by
      rw [initTerm_def, trace_def, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, j1]
      ring
    by_cases ha1 : 2 ≤ a j1
    · omega
    · have ha1_eq : a j1 = 1 := le_antisymm (by omega) (ha j1)
      by_cases ht_last : t.1 + 1 < trace a
      · omega
      · have ht_eq : t.1 + 1 = trace a := by omega
        have hr_le : r.1 ≤ t.1 * 2 + j1.1 + 1 := by
          have hup := r.upper
          have hj1v : j1.1 = 1 := by simp [j1]
          omega
        have hj1_le : a j1 ≤ tail := by
          have hterm : a j1 = if r.1 ≤ t.1 * 2 + j1.1 + 1 then a j1 else 0 := by
            simp [hr_le]
          rw [hterm]
          exact Finset.single_le_sum
            (f := fun j : Fin 2 ↦ if r.1 ≤ t.1 * 2 + j.1 + 1 then a j else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j1)
        omega

/-- The `trace a`-uniform morphism on `A1BoundedAlphabet a` governing an $A_1$-bounded
anti-recurrence sequence. -/
def a1BoundedMorphism {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j) :
    TauCeti.UniformMorphism (trace a) (A1BoundedAlphabet a) where
  block r t := ⟨a1BoundedStep a r.1 t, (a1BoundedStep_mem hk ha r t).1,
    (a1BoundedStep_mem hk ha r t).2⟩

/-- Definitional unfolding of `(a1BoundedMorphism hk ha).block`. -/
@[simp]
theorem a1BoundedMorphism_block_val {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    (r : A1BoundedAlphabet a) (t : Fin (trace a)) :
    ((a1BoundedMorphism hk ha).block r t).1 = a1BoundedStep a r.1 t :=
  (rfl)

/-- The uniform morphism `a1BoundedMorphism hk ha` is prolongable at `a1BoundedInit hk ha`. -/
theorem isProlongable_a1BoundedMorphism {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ j, 0 < a j) :
    have : NeZero (trace a) := ⟨by have := le_trace ha; omega⟩
    (a1BoundedMorphism hk ha).IsProlongable (a1BoundedInit hk ha) := by
  have : NeZero (trace a) := ⟨by have := le_trace ha; omega⟩
  suffices h : (a1BoundedMorphism hk ha).IsProlongable (a1BoundedInit hk ha) from h
  rw [TauCeti.UniformMorphism.isProlongable_iff]
  ext
  rw [a1BoundedMorphism_block_val, a1BoundedInit_val]
  have hk1 : k + 1 ≤ initTerm a := by
    have htr := le_trace ha
    have hch := one_le_choose_two hk
    have hA1 := trace_add_choose_le_initTerm hk ha
    omega
  exact a1BoundedStep_zero_eq ha (by omega) hk1

/-- Every entry of the fixed point `(a1BoundedMorphism hk ha).fixedPoint (a1BoundedInit hk ha)`
is at least `k + 1` (by induction / self-similarity on `n`). -/
theorem le_fixedPoint_a1BoundedMorphism {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ j, 0 < a j) (n : ℕ) :
    have : NeZero (trace a) := ⟨by have := le_trace ha; omega⟩
    k + 1 ≤ ((a1BoundedMorphism hk ha).fixedPoint (a1BoundedInit hk ha) n).1 := by
  have htr : 2 ≤ trace a := le_trans hk (le_trace ha)
  have : NeZero (trace a) := ⟨by omega⟩
  suffices h : k + 1 ≤ ((a1BoundedMorphism hk ha).fixedPoint (a1BoundedInit hk ha) n).1 from h
  have hprol : (a1BoundedMorphism hk ha).IsProlongable (a1BoundedInit hk ha) :=
    isProlongable_a1BoundedMorphism hk ha
  induction n using Nat.strong_induction_on with
  | ind n _ =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [TauCeti.UniformMorphism.fixedPoint_zero, a1BoundedInit_val]
      have := le_trace ha
      have hch := one_le_choose_two hk
      have hA1 := trace_add_choose_le_initTerm hk ha
      omega
    · rw [hprol.fixedPoint_div_mod htr n, a1BoundedMorphism_block_val]
      exact le_a1BoundedStep hk ha _ _

end AlphabetAndMorphism

/-! ### Identification with `antiRecSeq` and `nonAntiRecSeq` -/

section AntiRecurrenceIdentification

private def a1BoundedSeq {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    [NeZero (trace a)] (n : ℕ) : ℕ :=
  kappa a * n + ((a1BoundedMorphism hk ha).fixedPoint (a1BoundedInit hk ha) n).1

private def a1BoundedCompSeq {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    [NeZero (trace a)] (m : ℕ) : ℕ :=
  let K := k * trace a
  let q := m / K
  let p := m % K
  let rq := ((a1BoundedMorphism hk ha).fixedPoint (a1BoundedInit hk ha) q).1
  kappa a * q + (if p + 1 < rq then p + 1 else p + 2)

private lemma isAntiRecurrence_a1BoundedSeq {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ j, 0 < a j) (hbd : IsA1Bounded a) [NeZero (trace a)] :
    IsAntiRecurrence a (a1BoundedSeq hk ha) (a1BoundedCompSeq hk ha) := by
  have htr : 2 ≤ trace a := le_trans hk (le_trace ha)
  have hprol : (a1BoundedMorphism hk ha).IsProlongable (a1BoundedInit hk ha) :=
    isProlongable_a1BoundedMorphism hk ha
  let φ := a1BoundedMorphism hk ha
  let init := a1BoundedInit hk ha
  let r : ℕ → ℕ := fun n ↦ (φ.fixedPoint init n).1
  have hr_ge : ∀ n, 2 ≤ r n := fun n ↦
    two_le_of_a1BoundedAlphabet hk ha (φ.fixedPoint init n)
  have hr_le : ∀ n, r n ≤ kappa a := fun n ↦
    le_kappa_of_a1BoundedAlphabet hk ha hbd (φ.fixedPoint init n)
  let K : ℕ := k * trace a
  have hK_pos : 0 < K := Nat.mul_pos (by omega) (by omega)
  have hkap : kappa a = K + 1 := kappa_def a
  have hA_strict : StrictMono (a1BoundedSeq hk ha) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    dsimp only [a1BoundedSeq]
    change kappa a * n + r n < kappa a * (n + 1) + r (n + 1)
    have h1 : r n ≤ kappa a := hr_le n
    have h2 : 2 ≤ r (n + 1) := hr_ge (n + 1)
    rw [Nat.mul_succ]
    omega
  have hB_strict : StrictMono (a1BoundedCompSeq hk ha) := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    dsimp only [a1BoundedCompSeq]
    change kappa a * (m / K) +
        (if m % K + 1 < r (m / K) then m % K + 1 else m % K + 2) <
      kappa a * ((m + 1) / K) +
        (if (m + 1) % K + 1 < r ((m + 1) / K) then (m + 1) % K + 1 else (m + 1) % K + 2)
    have hp_lt : m % K < K := Nat.mod_lt m hK_pos
    by_cases hlast : m % K + 1 < K
    · have hm1 : m + 1 = K * (m / K) + (m % K + 1) := by
        have := Nat.div_add_mod m K
        omega
      have hdiv : (m + 1) / K = m / K := by
        rw [hm1, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt hlast, Nat.add_zero]
      have hmod : (m + 1) % K = m % K + 1 := by
        rw [hm1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlast]
      rw [hdiv, hmod]
      split_ifs <;> omega
    · have hp_eq : m % K + 1 = K := by omega
      have hm1 : m + 1 = K * (m / K + 1) + 0 := by
        have := Nat.div_add_mod m K
        ring_nf at this ⊢
        omega
      have hdiv : (m + 1) / K = m / K + 1 := by
        rw [hm1, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt hK_pos, Nat.add_zero]
      have hmod : (m + 1) % K = 0 := by
        rw [hm1, Nat.mul_add_mod, Nat.zero_mod]
      rw [hdiv, hmod, Nat.mul_succ, hkap]
      have h2 := hr_ge (m / K + 1)
      split_ifs <;> omega
  have hA1 : ∀ n, 1 ≤ a1BoundedSeq hk ha n := fun n ↦ by
    have := hr_ge n
    dsimp only [a1BoundedSeq]
    change 1 ≤ kappa a * n + r n
    omega
  have hB1 : ∀ m, 1 ≤ a1BoundedCompSeq hk ha m := fun m ↦ by
    dsimp only [a1BoundedCompSeq]
    change 1 ≤ kappa a * (m / K) +
      (if m % K + 1 < r (m / K) then m % K + 1 else m % K + 2)
    split_ifs <;> omega
  have hdisj :
      Disjoint (Set.range (a1BoundedSeq hk ha)) (Set.range (a1BoundedCompSeq hk ha)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ ⟨m, heq⟩
    dsimp only [a1BoundedSeq, a1BoundedCompSeq] at heq
    change kappa a * (m / K) +
        (if m % K + 1 < r (m / K) then m % K + 1 else m % K + 2) =
      kappa a * n + r n at heq
    have hq_bounds :
        kappa a * (m / K) + 1 ≤
          kappa a * (m / K) + (if m % K + 1 < r (m / K) then m % K + 1 else m % K + 2) ∧
        kappa a * (m / K) + (if m % K + 1 < r (m / K) then m % K + 1 else m % K + 2) ≤
          kappa a * (m / K) + kappa a := by
      have hp_lt : m % K < K := Nat.mod_lt m hK_pos
      rw [hkap]
      split_ifs <;> omega
    have hn_bounds :
        kappa a * n + 1 ≤ kappa a * n + r n ∧ kappa a * n + r n ≤ kappa a * n + kappa a := by
      have h1 := hr_ge n
      have h2 := hr_le n
      omega
    have hnq : n = m / K := by
      have hlt1 : kappa a * n < kappa a * (m / K + 1) := by
        rw [Nat.mul_succ]
        omega
      have hlt2 : kappa a * (m / K) < kappa a * (n + 1) := by
        rw [Nat.mul_succ]
        omega
      have hlt1' : n < m / K + 1 := Nat.lt_of_mul_lt_mul_left hlt1
      have hlt2' : m / K < n + 1 := Nat.lt_of_mul_lt_mul_left hlt2
      omega
    subst hnq
    have heq' : (if m % K + 1 < r (m / K) then m % K + 1 else m % K + 2) = r (m / K) := by
      omega
    split_ifs at heq' <;> omega
  have hunion :
      Set.range (a1BoundedSeq hk ha) ∪ Set.range (a1BoundedCompSeq hk ha) = {z : ℕ | 1 ≤ z} := by
    ext z
    simp only [Set.mem_union, Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨n, rfl⟩ | ⟨m, rfl⟩)
      · exact hA1 n
      · exact hB1 m
    · intro hz1
      have hkpos : 0 < kappa a := by omega
      set q := (z - 1) / kappa a
      set u := (z - 1) % kappa a
      have hu_lt : u < kappa a := Nat.mod_lt (z - 1) hkpos
      have hz_eq : z = kappa a * q + (u + 1) := by
        have hdm : kappa a * q + u = z - 1 := Nat.div_add_mod (z - 1) (kappa a)
        omega
      rcases lt_trichotomy (u + 1) (r q) with hlt | heq | hgt
      · have hu_K : u < K := by
          have hrle := hr_le q
          omega
        refine Or.inr ⟨q * K + u, ?_⟩
        have hdiv : (q * K + u) / K = q := by
          rw [mul_comm, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt hu_K, Nat.add_zero]
        have hmod : (q * K + u) % K = u := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu_K]
        dsimp only [a1BoundedCompSeq]
        change kappa a * ((q * K + u) / K) +
            (if (q * K + u) % K + 1 < r ((q * K + u) / K) then (q * K + u) % K + 1
             else (q * K + u) % K + 2) = z
        rw [hdiv, hmod, ite_eq_left_iff.mpr (fun hnot ↦ absurd hlt hnot), ← hz_eq]
      · refine Or.inl ⟨q, ?_⟩
        dsimp only [a1BoundedSeq]
        change kappa a * q + r q = z
        rw [← heq, ← hz_eq]
      · have hu_pos : 1 ≤ u := by
          have hrge := hr_ge q
          omega
        have hp_K : u - 1 < K := by omega
        refine Or.inr ⟨q * K + (u - 1), ?_⟩
        have hdiv : (q * K + (u - 1)) / K = q := by
          rw [mul_comm, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt hp_K, Nat.add_zero]
        have hmod : (q * K + (u - 1)) % K = u - 1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp_K]
        dsimp only [a1BoundedCompSeq]
        change kappa a * ((q * K + (u - 1)) / K) +
            (if (q * K + (u - 1)) % K + 1 < r ((q * K + (u - 1)) / K)
             then (q * K + (u - 1)) % K + 1
             else (q * K + (u - 1)) % K + 2) = z
        rw [hdiv, hmod, ite_eq_right_iff.mpr (fun hlt' ↦ by omega),
          show u - 1 + 2 = u + 1 by omega, ← hz_eq]
  refine IsAntiRecurrence.intro
    (AreComplementary.intro hA_strict hB_strict hA1 hB1 hdisj hunion) ?_
  intro n
  set q := n / trace a
  set t := n % trace a
  have ht_lt : t < trace a := Nat.mod_lt n (by omega)
  have hn_eq : n = q * trace a + t := by
    have hdm : trace a * q + t = n := Nat.div_add_mod n (trace a)
    rw [mul_comm] at hdm
    exact hdm.symm
  have hr_step : r n = a1BoundedStep a (r q) ⟨t, ht_lt⟩ := by
    change (φ.fixedPoint init n).1 = a1BoundedStep a (φ.fixedPoint init q).1 ⟨t, ht_lt⟩
    rw [hprol.fixedPoint_div_mod htr n, a1BoundedMorphism_block_val]
  have hB_term : ∀ j : Fin k,
      a1BoundedCompSeq hk ha (n * k + j.1) =
        kappa a * q +
          (if t * k + j.1 + 1 < r q then t * k + j.1 + 1 else t * k + j.1 + 2) := by
    intro j
    have hm_eq : n * k + j.1 = K * q + (t * k + j.1) := by
      rw [hn_eq]
      dsimp only [K]
      ring
    have hp_lt : t * k + j.1 < K := by
      have h1 : (t + 1) * k ≤ trace a * k := Nat.mul_le_mul_right k ht_lt
      rw [Nat.add_mul, one_mul] at h1
      dsimp only [K]
      nlinarith [j.2]
    have hdiv : (n * k + j.1) / K = q := by
      rw [hm_eq, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt hp_lt, Nat.add_zero]
    have hmod : (n * k + j.1) % K = t * k + j.1 := by
      rw [hm_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hp_lt]
    dsimp only [a1BoundedCompSeq]
    change kappa a * ((n * k + j.1) / K) +
        (if (n * k + j.1) % K + 1 < r ((n * k + j.1) / K) then (n * k + j.1) % K + 1
         else (n * k + j.1) % K + 2) =
      kappa a * q + (if t * k + j.1 + 1 < r q then t * k + j.1 + 1 else t * k + j.1 + 2)
    rw [hdiv, hmod]
  have hsum_kap : kappa a * q * trace a = ∑ j : Fin k, a j * (kappa a * q) := by
    rw [trace_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    a1BoundedSeq hk ha n = kappa a * (q * trace a + t) + r n := by
      dsimp only [a1BoundedSeq]
      change kappa a * n + r n = _
      rw [hn_eq]
    _ = kappa a * q * trace a + (a1BoundedStep a (r q) ⟨t, ht_lt⟩ + kappa a * t) := by
      rw [hr_step]
      ring
    _ = (∑ j : Fin k, a j * (kappa a * q)) +
          ∑ j : Fin k,
            a j * (if t * k + j.1 + 1 < r q then t * k + j.1 + 1 else t * k + j.1 + 2) := by
      rw [a1BoundedStep_add_kappa_mul, hsum_kap]
    _ = ∑ j : Fin k,
          a j *
            (kappa a * q +
              (if t * k + j.1 + 1 < r q then t * k + j.1 + 1 else t * k + j.1 + 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin k, a j * a1BoundedCompSeq hk ha (n * k + j.1) := by
      refine Finset.sum_congr rfl fun j _ ↦ by rw [hB_term j]

/-- Exact identification of `antiRecSeq a` with the fixed point of `a1BoundedMorphism hk ha`
for every $A_1$-bounded linear form. -/
theorem a1Bounded_eq_fixedPoint {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    (hbd : IsA1Bounded a) (n : ℕ) :
    have : NeZero (trace a) := ⟨by have := le_trace ha; omega⟩
    antiRecSeq a n =
      kappa a * n + ((a1BoundedMorphism hk ha).fixedPoint (a1BoundedInit hk ha) n).1 := by
  have : NeZero (trace a) := ⟨by have := le_trace ha; omega⟩
  suffices h : antiRecSeq a n =
      kappa a * n + ((a1BoundedMorphism hk ha).fixedPoint (a1BoundedInit hk ha) n).1 from h
  have huniq := (antiRecSeq_unique hk ha (isAntiRecurrence_a1BoundedSeq hk ha hbd)).1
  exact congrFun huniq.symm n

/-- Exact formula for `nonAntiRecSeq a` in terms of the fixed point of `a1BoundedMorphism hk ha`
for every $A_1$-bounded linear form. -/
theorem nonAntiRecSeq_eq_a1Bounded {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    (hbd : IsA1Bounded a) (m : ℕ) :
    have : NeZero (trace a) := ⟨by have := le_trace ha; omega⟩
    nonAntiRecSeq a m =
      kappa a * (m / (k * trace a)) +
        if m % (k * trace a) + 1 <
            ((a1BoundedMorphism hk ha).fixedPoint (a1BoundedInit hk ha) (m / (k * trace a))).1
        then m % (k * trace a) + 1
        else m % (k * trace a) + 2 := by
  have : NeZero (trace a) := ⟨by have := le_trace ha; omega⟩
  suffices h : nonAntiRecSeq a m =
      kappa a * (m / (k * trace a)) +
        if m % (k * trace a) + 1 <
            ((a1BoundedMorphism hk ha).fixedPoint (a1BoundedInit hk ha) (m / (k * trace a))).1
        then m % (k * trace a) + 1
        else m % (k * trace a) + 2 from h
  have huniq := (antiRecSeq_unique hk ha (isAntiRecurrence_a1BoundedSeq hk ha hbd)).2
  exact congrFun huniq.symm m

end AntiRecurrenceIdentification

/-! ### Lemma 11, Theorem 12, and Anti-Horadam Corollary -/

section MainTheorems

/-- **Lemma 11 (interval containment)**: each $A_1$-bounded anti-recurrence term
`antiRecSeq a n` lies in the `n`-th interval `[\kappa n + 1, \kappa (n + 1)]`. -/
theorem a1Bounded_mem_interval {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    (hbd : IsA1Bounded a) (n : ℕ) :
    kappa a * n + 1 ≤ antiRecSeq a n ∧ antiRecSeq a n ≤ kappa a * (n + 1) := by
  have : NeZero (trace a) := ⟨by have := le_trace ha; omega⟩
  rw [a1Bounded_eq_fixedPoint hk ha hbd n, Nat.mul_succ]
  have hge := two_le_of_a1BoundedAlphabet hk ha
    ((a1BoundedMorphism hk ha).fixedPoint (a1BoundedInit hk ha) n)
  have hle := le_kappa_of_a1BoundedAlphabet hk ha hbd
    ((a1BoundedMorphism hk ha).fixedPoint (a1BoundedInit hk ha) n)
  omega

/-- **Lemma 11 (initial block)**: the initial `B`-block of length `k` inside the
`n`-th interval `[\kappa n + 1, \kappa (n + 1)]` is the contiguous interval
`[\kappa n + 1, \kappa n + k]`. -/
theorem a1Bounded_initial_block {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    (hbd : IsA1Bounded a) (n : ℕ) {r : ℕ} (hr : r < k) :
    nonAntiRecSeq a (n * trace a * k + r) = kappa a * n + r + 1 := by
  have htr : 2 ≤ trace a := le_trans hk (le_trace ha)
  have : NeZero (trace a) := ⟨by omega⟩
  have hK_pos : 0 < k * trace a := Nat.mul_pos (by omega) (by omega)
  have hr_lt : r < k * trace a := lt_of_lt_of_le hr (Nat.le_mul_of_pos_right k (by omega))
  have hm : n * trace a * k + r = (k * trace a) * n + r := by ring
  have hdiv : (n * trace a * k + r) / (k * trace a) = n := by
    rw [hm, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt hr_lt, Nat.add_zero]
  have hmod : (n * trace a * k + r) % (k * trace a) = r := by
    rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  rw [nonAntiRecSeq_eq_a1Bounded hk ha hbd, hdiv, hmod]
  have hk1 : k + 1 ≤ ((a1BoundedMorphism hk ha).fixedPoint (a1BoundedInit hk ha) n).1 :=
    le_fixedPoint_a1BoundedMorphism hk ha n
  rw [ite_eq_left_iff.mpr (fun hnot ↦ by omega)]
  omega

/-- For an $A_1$-bounded linear form, the subsequence `n ↦ antiRecSeq a (n * trace a)` is the
arithmetic progression `antiRecSeq a 0 + n * trace a * kappa a`. -/
theorem a1Bounded_arithmetic_progression {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ j, 0 < a j) (hbd : IsA1Bounded a) (n : ℕ) :
    antiRecSeq a (n * trace a) = antiRecSeq a 0 + n * trace a * kappa a := by
  have htr : 2 ≤ trace a := le_trans hk (le_trace ha)
  have : NeZero (trace a) := ⟨by omega⟩
  have hprol : (a1BoundedMorphism hk ha).IsProlongable (a1BoundedInit hk ha) :=
    isProlongable_a1BoundedMorphism hk ha
  have hfp :
      ((a1BoundedMorphism hk ha).fixedPoint (a1BoundedInit hk ha) (n * trace a)).1 =
        initTerm a := by
    rw [mul_comm, hprol.fixedPoint_mul htr n, a1BoundedMorphism_block_val]
    exact a1BoundedStep_zero_eq ha (by omega) (le_fixedPoint_a1BoundedMorphism hk ha n)
  rw [a1Bounded_eq_fixedPoint hk ha hbd (n * trace a), hfp, antiRecSeq_zero_eq hk ha]
  ring

/-- **Lemma 11 (residue range)**: every residue `antiRecSeq a n - kappa a * n`
lies in `[antiRecSeq a 0 - (trace a - 1), antiRecSeq a 0 + (trace a - 1)]`. -/
theorem a1Bounded_residue_range {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    (hbd : IsA1Bounded a) (n : ℕ) :
    antiRecSeq a 0 + 1 ≤ (antiRecSeq a n - kappa a * n) + trace a ∧
      (antiRecSeq a n - kappa a * n) + 1 ≤ antiRecSeq a 0 + trace a := by
  have : NeZero (trace a) := ⟨by have := le_trace ha; omega⟩
  rw [a1Bounded_eq_fixedPoint hk ha hbd n, Nat.add_sub_cancel_left, antiRecSeq_zero_eq hk ha]
  exact ⟨((a1BoundedMorphism hk ha).fixedPoint (a1BoundedInit hk ha) n).lower,
    ((a1BoundedMorphism hk ha).fixedPoint (a1BoundedInit hk ha) n).upper⟩

/-- **Theorem 12 (DFAO state bound)**: for every $A_1$-bounded linear form, the
difference sequence `n ↦ (antiRecSeq a n : ℤ) - (kappa a : ℤ) * (n + 1)` is computed most
significant digit first by a `(2 * trace a - 1)`-state DFAO over `Fin (trace a)`. -/
theorem exists_dfao_card_le_of_isA1Bounded {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ j, 0 < a j) (hbd : IsA1Bounded a) :
    have : NeZero (trace a) := ⟨by have := le_trace ha; omega⟩
    ∃ (σ : Type) (_ : Fintype σ) (M : TauCeti.DFAO (Fin (trace a)) σ ℤ),
      Fintype.card σ ≤ 2 * trace a - 1 ∧
        ∀ n, (antiRecSeq a n : ℤ) - (kappa a : ℤ) * (n + 1) =
          M.output (M.eval (((Nat.digits (trace a) n).map (Fin.ofNat (trace a))).reverse)) := by
  have : NeZero (trace a) := ⟨by have := le_trace ha; omega⟩
  suffices h : ∃ (σ : Type) (_ : Fintype σ) (M : TauCeti.DFAO (Fin (trace a)) σ ℤ),
      Fintype.card σ ≤ 2 * trace a - 1 ∧
        ∀ n, (antiRecSeq a n : ℤ) - (kappa a : ℤ) * (n + 1) =
          M.output (M.eval (((Nat.digits (trace a) n).map (Fin.ofNat (trace a))).reverse)) from h
  let φ := a1BoundedMorphism hk ha
  let init := a1BoundedInit hk ha
  let τmap : A1BoundedAlphabet a → ℤ := fun r ↦ (r.1 : ℤ) - (kappa a : ℤ)
  refine ⟨A1BoundedAlphabet a, inferInstance, φ.toDFAO init τmap,
    (card_a1BoundedAlphabet hk ha).le, fun n ↦ ?_⟩
  rw [TauCeti.UniformMorphism.toDFAO_output,
    TauCeti.UniformMorphism.eval_toDFAO_digits_reverse,
    a1Bounded_eq_fixedPoint hk ha hbd n]
  dsimp only [τmap]
  push_cast
  ring

/-- **Theorem 12 (automaticity)**: for every $A_1$-bounded linear form, the
shifted difference sequence `n ↦ (antiRecSeq a n : ℤ) - (kappa a : ℤ) * (n + 1)` is
`trace a`-automatic. -/
theorem isAutomatic_of_isA1Bounded {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    (hbd : IsA1Bounded a) :
    have : NeZero (trace a) := ⟨by have := le_trace ha; omega⟩
    TauCeti.IsAutomatic (trace a)
      fun n : ℕ ↦ (antiRecSeq a n : ℤ) - (kappa a : ℤ) * (n + 1) := by
  have : NeZero (trace a) := ⟨by have := le_trace ha; omega⟩
  suffices h : TauCeti.IsAutomatic (trace a)
      fun n : ℕ ↦ (antiRecSeq a n : ℤ) - (kappa a : ℤ) * (n + 1) from h
  obtain ⟨σ, _, M, _, hM⟩ := exists_dfao_card_le_of_isA1Bounded hk ha hbd
  exact TauCeti.isAutomatic_iff_exists_dfao_reverse.mpr ⟨σ, inferInstance, M, hM⟩

/-- **Theorem 12 (1-indexed padded version)**: the 1-indexed padded sequence
sending `0 ↦ 0` and `n + 1 ↦ (antiRecSeq a n : ℤ) - (kappa a : ℤ) * (n + 1)` is
`trace a`-automatic. -/
theorem isAutomatic_shiftRightPad_of_isA1Bounded {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ j, 0 < a j) (hbd : IsA1Bounded a) :
    have : NeZero (trace a) := ⟨by have := le_trace ha; omega⟩
    TauCeti.IsAutomatic (trace a)
      (TauCeti.shiftRightPad 1 (0 : ℤ)
        fun n : ℕ ↦ (antiRecSeq a n : ℤ) - (kappa a : ℤ) * (n + 1)) := by
  have : NeZero (trace a) := ⟨by have := le_trace ha; omega⟩
  suffices h : TauCeti.IsAutomatic (trace a)
      (TauCeti.shiftRightPad 1 (0 : ℤ)
        fun n : ℕ ↦ (antiRecSeq a n : ℤ) - (kappa a : ℤ) * (n + 1)) from h
  exact (isAutomatic_of_isA1Bounded hk ha hbd).shiftRightPad 1 0

/-- Every 2-dimensional positive linear form `![a₁, a₂]` with `a₂ ≤ 2` is $A_1$-bounded. -/
theorem isA1Bounded_antiHoradam_of_le_two {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hle : a₂ ≤ 2) :
    IsA1Bounded (![a₁, a₂] : Fin 2 → ℕ) := by
  have ha : ∀ j : Fin 2, 0 < (![a₁, a₂] : Fin 2 → ℕ) j := fun j ↦ by
    fin_cases j <;> assumption
  exact (isA1Bounded_two_iff ha).mpr hle

/-- **Anti-Horadam Corollary**: for every `a₁ ≥ 1` and `a₂ ∈ {1, 2}`, the shifted difference
sequence of the anti-Horadam sequence for `![a₁, a₂]` is `(a₁ + a₂)`-automatic. -/
theorem isAutomatic_antiHoradam_of_le_two {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hle : a₂ ≤ 2) :
    have : NeZero (a₁ + a₂) := ⟨by omega⟩
    TauCeti.IsAutomatic (a₁ + a₂)
      fun n : ℕ ↦
        (antiRecSeq (![a₁, a₂] : Fin 2 → ℕ) n : ℤ) -
          (kappa (![a₁, a₂] : Fin 2 → ℕ) : ℤ) * (n + 1) := by
  have : NeZero (a₁ + a₂) := ⟨by omega⟩
  suffices h : TauCeti.IsAutomatic (a₁ + a₂)
      fun n : ℕ ↦
        (antiRecSeq (![a₁, a₂] : Fin 2 → ℕ) n : ℤ) -
          (kappa (![a₁, a₂] : Fin 2 → ℕ) : ℤ) * (n + 1) from h
  have ha : ∀ j : Fin 2, 0 < (![a₁, a₂] : Fin 2 → ℕ) j := fun j ↦ by
    fin_cases j <;> assumption
  have htr : trace (![a₁, a₂] : Fin 2 → ℕ) = a₁ + a₂ := by
    rw [trace_def, Fin.sum_univ_two]
    rfl
  have : NeZero (trace (![a₁, a₂] : Fin 2 → ℕ)) := ⟨by omega⟩
  exact (TauCeti.isAutomatic_congr_base htr).mp
    (isAutomatic_of_isA1Bounded (by decide : 2 ≤ 2) ha
      (isA1Bounded_antiHoradam_of_le_two ha₁ ha₂ hle))

end MainTheorems

end Papers.arxiv_2506_13337
