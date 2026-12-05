module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "Chung-Graham and Zeckendorf
   representations", arXiv:2502.18870, https://arxiv.org/abs/2502.18870. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Additive.ChungGraham.Basic
public import PaperLib.NumberTheory.Additive.LucasRepresentation.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Least-Significant-Digit-First Zeckendorf and Chung–Graham Word Numeration

This module formalizes the least-significant-digit-first (LSD) word representations for the
Zeckendorf and Chung–Graham Fibonacci numeration systems from Section 1 of Rob Burns,
*Chung-Graham and Zeckendorf representations* (`arXiv:2502.18870`).

## Main declarations

* `Papers.arxiv_2502_18870.finWordEvalFrom`, `Papers.arxiv_2502_18870.finWordEval`,
  `Papers.arxiv_2502_18870.wordToFinsupp`,
  `Papers.arxiv_2502_18870.chungGrahamEval_wordToFinsupp`: LSD-first Fibonacci evaluation of
  finite digit words and bridge to `ℕ →₀ ℕ`.
* `Papers.arxiv_2502_18870.IsValidZeckWord`, `Papers.arxiv_2502_18870.zeckendorfWord`,
  `Papers.arxiv_2502_18870.finWordEval_lt_fib_of_isValidZeckWord`,
  `Papers.arxiv_2502_18870.finWordEval_zeckendorfWord_of_lt_fib`,
  `Papers.arxiv_2502_18870.existsUnique_isValidZeckWord_of_lt_fib`,
  `Papers.arxiv_2502_18870.existsUnique_zeckendorfSeq`,
  `Papers.arxiv_2502_18870.zeckendorf_seventeen_example`: Zeckendorf binary words, existence and
  uniqueness, and the concrete example `17 = F_2 + F_4 + F_7 = (1, 0, 1, 0, 0, 1)`.
* `Papers.arxiv_2502_18870.IsValidCGWord`,
  `Papers.arxiv_2502_18870.isValidCGWord_iff_isChungGrahamRep`,
  `Papers.arxiv_2502_18870.cgWord`,
  `Papers.arxiv_2502_18870.finWordEval_lt_fib_of_isValidCGWord`,
  `Papers.arxiv_2502_18870.finWordEval_lt_fib_add_three_of_isValidCGWord`,
  `Papers.arxiv_2502_18870.finWordEval_cgWord_of_lt_fib`,
  `Papers.arxiv_2502_18870.existsUnique_isValidCGWord_of_lt_fib`,
  `Papers.arxiv_2502_18870.existsUnique_chungGraham_paper`: Chung–Graham ternary words, sharp
  interval bounds, and existence and uniqueness.

## Source correspondence

* Section 1: `finWordEval`, `IsValidZeckWord`, `zeckendorfWord`,
  `existsUnique_zeckendorfSeq`, `existsUnique_isValidZeckWord_of_lt_fib`,
  `zeckendorf_seventeen_example`.
* Section 1: `IsValidCGWord`,
  `isValidCGWord_iff_isChungGrahamRep`, `cgWord`, `existsUnique_chungGraham_paper`,
  `existsUnique_isValidCGWord_of_lt_fib`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_18870

open PaperLib

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _ | n, ha⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-! ### Fibonacci word evaluation and `Finsupp` bridge -/

/-- Shifted Fibonacci evaluation of a digit word `w : List (Fin k)` starting at index `offset + 2`,
mapping `[d₀, d₁, …]` to `∑ i, dᵢ * F_{offset + i + 2}`. -/
def finWordEvalFrom {k : ℕ} (offset : ℕ) : List (Fin k) → ℕ
  | [] => 0
  | a :: w => (a : ℕ) * Nat.fib (offset + 2) + finWordEvalFrom (offset + 1) w

/-- Definitional unfolding of `finWordEvalFrom`. -/
theorem finWordEvalFrom_def {k : ℕ} (offset : ℕ) (w : List (Fin k)) :
    finWordEvalFrom offset w = match w with
      | [] => 0
      | a :: w => (a : ℕ) * Nat.fib (offset + 2) + finWordEvalFrom (offset + 1) w := by
  cases w <;> rfl

@[simp, grind =]
theorem finWordEvalFrom_nil {k : ℕ} (offset : ℕ) :
    finWordEvalFrom offset ([] : List (Fin k)) = 0 := rfl

@[simp, grind =]
theorem finWordEvalFrom_cons {k : ℕ} (offset : ℕ) (a : Fin k) (w : List (Fin k)) :
    finWordEvalFrom offset (a :: w) =
      (a : ℕ) * Nat.fib (offset + 2) + finWordEvalFrom (offset + 1) w := rfl

/-- `finWordEvalFrom` splits additively across word concatenation. -/
theorem finWordEvalFrom_append {k : ℕ} (offset : ℕ) (u v : List (Fin k)) :
    finWordEvalFrom offset (u ++ v) =
      finWordEvalFrom offset u + finWordEvalFrom (offset + u.length) v := by
  induction u generalizing offset with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, finWordEvalFrom_cons, List.length_cons, ih]
    rw [show offset + 1 + u.length = offset + (u.length + 1) by omega, add_assoc]

@[simp, grind =]
theorem finWordEvalFrom_replicate_zero {k : ℕ} [NeZero k] (offset m : ℕ) :
    finWordEvalFrom offset (List.replicate m (0 : Fin k)) = 0 := by
  induction m generalizing offset with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

/-- Least-significant-digit-first Fibonacci evaluation of `w : List (Fin k)`, equal to
`∑ i < w.length, w[i] * F_{i + 2}`. -/
def finWordEval {k : ℕ} (w : List (Fin k)) : ℕ := finWordEvalFrom 0 w

/-- Definitional unfolding of `finWordEval`. -/
theorem finWordEval_def {k : ℕ} (w : List (Fin k)) : finWordEval w = finWordEvalFrom 0 w := rfl

@[simp, grind =]
theorem finWordEval_nil {k : ℕ} : finWordEval ([] : List (Fin k)) = 0 := rfl

@[simp, grind =]
theorem finWordEval_cons {k : ℕ} (a : Fin k) (w : List (Fin k)) :
    finWordEval (a :: w) = (a : ℕ) * Nat.fib 2 + finWordEvalFrom 1 w := rfl

/-- Appending a single digit `a` at the most-significant end adds `a * F_{w.length + 2}`. -/
@[simp, grind =]
theorem finWordEval_append_singleton {k : ℕ} (w : List (Fin k)) (a : Fin k) :
    finWordEval (w ++ [a]) = finWordEval w + (a : ℕ) * Nat.fib (w.length + 2) := by
  simp [finWordEval_def, finWordEvalFrom_append]

@[simp, grind =]
theorem finWordEval_replicate_zero {k : ℕ} [NeZero k] (m : ℕ) :
    finWordEval (List.replicate m (0 : Fin k)) = 0 :=
  finWordEvalFrom_replicate_zero 0 m

/-- Appending trailing `0`s at the most-significant end preserves `finWordEval`. -/
@[simp, grind =]
theorem finWordEval_append_replicate_zero {k : ℕ} [NeZero k] (w : List (Fin k)) (m : ℕ) :
    finWordEval (w ++ List.replicate m (0 : Fin k)) = finWordEval w := by
  simp [finWordEval_def, finWordEvalFrom_append]

/-- Auxiliary shifted conversion of `w : List (Fin k)` into `ℕ →₀ ℕ` starting at `offset`. -/
noncomputable def wordToFinsuppFrom {k : ℕ} (offset : ℕ) : List (Fin k) → ℕ →₀ ℕ
  | [] => 0
  | a :: w => Finsupp.single offset (a : ℕ) + wordToFinsuppFrom (offset + 1) w

private lemma wordToFinsuppFrom_append {k : ℕ} (offset : ℕ) (u v : List (Fin k)) :
    wordToFinsuppFrom offset (u ++ v) =
      wordToFinsuppFrom offset u + wordToFinsuppFrom (offset + u.length) v := by
  induction u generalizing offset with
  | nil => simp [wordToFinsuppFrom]
  | cons a u ih =>
    simp only [List.cons_append, wordToFinsuppFrom, List.length_cons, ih]
    rw [show offset + 1 + u.length = offset + (u.length + 1) by omega, add_assoc]

/-- Converts a digit word `w : List (Fin k)` into a finitely supported sequence `ℕ →₀ ℕ` mapping
`i < w.length` to `(w[i] : ℕ)` and `i ≥ w.length` to `0`. -/
noncomputable def wordToFinsupp {k : ℕ} (w : List (Fin k)) : ℕ →₀ ℕ := wordToFinsuppFrom 0 w

@[simp, grind =]
theorem wordToFinsupp_nil {k : ℕ} : wordToFinsupp ([] : List (Fin k)) = 0 := rfl

/-- Appending a single digit `a` adds `Finsupp.single w.length (a : ℕ)` to `wordToFinsupp w`. -/
theorem wordToFinsupp_append_singleton {k : ℕ} (w : List (Fin k)) (a : Fin k) :
    wordToFinsupp (w ++ [a]) = wordToFinsupp w + Finsupp.single w.length (a : ℕ) := by
  rw [wordToFinsupp, wordToFinsuppFrom_append, zero_add, wordToFinsuppFrom, wordToFinsuppFrom,
    add_zero]
  rfl

/-- Pointwise evaluation of `wordToFinsupp w` at index `i : ℕ`. -/
@[simp, grind =]
theorem wordToFinsupp_apply {k : ℕ} (w : List (Fin k)) (i : ℕ) :
    wordToFinsupp w i = if h : i < w.length then (w[i] : ℕ) else 0 := by
  classical
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [wordToFinsupp_append_singleton, Finsupp.add_apply, ih, Finsupp.single_apply]
    rcases lt_trichotomy i w.length with hlt | rfl | hgt
    · simp [hlt, show i < w.length + 1 by omega, show w.length ≠ i by omega,
        List.getElem_append_left hlt]
    · simp
    · simp [show ¬ i < w.length by omega, show ¬ i < w.length + 1 by omega,
        show w.length ≠ i by omega]

/-- Characterizes `wordToFinsupp w` as the sum of singletons over `Fin w.length`. -/
theorem wordToFinsupp_def {k : ℕ} (w : List (Fin k)) :
    wordToFinsupp w = ∑ i : Fin w.length, Finsupp.single (i : ℕ) (w[i] : ℕ) := by
  classical
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [wordToFinsupp_append_singleton, ih]
    have hlen : w.length + 1 = (w ++ [a]).length := by simp
    rw [← Equiv.sum_comp (finCongr hlen), Fin.sum_univ_castSucc]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [List.getElem_append_left i.2]
    · simp

@[simp, grind =]
theorem wordToFinsupp_append_zero {k : ℕ} [NeZero k] (w : List (Fin k)) :
    wordToFinsupp (w ++ [0]) = wordToFinsupp w := by
  simp [wordToFinsupp_append_singleton]

@[simp, grind =]
theorem wordToFinsupp_append_replicate_zero {k : ℕ} [NeZero k] (w : List (Fin k)) (m : ℕ) :
    wordToFinsupp (w ++ List.replicate m (0 : Fin k)) = wordToFinsupp w := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ', ← List.append_assoc, wordToFinsupp_append_zero, ih]

/-- Two words of equal length having the same `wordToFinsupp` are equal. -/
theorem eq_of_wordToFinsupp_eq {k : ℕ} {u v : List (Fin k)} (hlen : u.length = v.length)
    (hf : wordToFinsupp u = wordToFinsupp v) : u = v :=
  List.ext_getElem hlen fun i hi₁ hi₂ ↦ Fin.ext (by simpa [hi₁, hi₂] using DFunLike.congr_fun hf i)

/-- Evaluating `wordToFinsupp w` via `Nat.chungGrahamEval` agrees with `finWordEval w`. -/
@[simp, grind =]
theorem chungGrahamEval_wordToFinsupp {k : ℕ} (w : List (Fin k)) :
    Nat.chungGrahamEval (wordToFinsupp w) = finWordEval w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [wordToFinsupp_append_singleton, Nat.chungGrahamEval_add, Nat.chungGrahamEval_single, ih,
      finWordEval_append_singleton]

/-- Expresses `finWordEval w` as a `Finset.range w.length` sum. -/
theorem finWordEval_eq_sum_range {k : ℕ} (w : List (Fin k)) :
    finWordEval w =
      ∑ i ∈ Finset.range w.length,
        (if h : i < w.length then (w[i] : ℕ) else 0) * Nat.fib (i + 2) := by
  have hsup : ∀ i, w.length ≤ i → wordToFinsupp w i = 0 := fun i hi ↦
    by simp [show ¬ i < w.length by omega]
  rw [← chungGrahamEval_wordToFinsupp, Nat.chungGrahamEval_eq_sum_range hsup]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [wordToFinsupp_apply]

/-- Expresses `finWordEval w` as a sum over `Fin w.length`. -/
theorem finWordEval_eq_sum_fin {k : ℕ} (w : List (Fin k)) :
    finWordEval w = ∑ i : Fin w.length, (w[i] : ℕ) * Nat.fib ((i : ℕ) + 2) := by
  rw [finWordEval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

/-! ### Zeckendorf words and uniqueness -/

/-- A binary word `w : List (Fin 2)` is a valid Zeckendorf word if no two adjacent entries are both
equal to `1`. -/
def IsValidZeckWord (w : List (Fin 2)) : Prop :=
  ∀ i, (hi : i + 1 < w.length) → ¬ (w[i] = 1 ∧ w[i + 1] = 1)

/-- Definitional unfolding of `IsValidZeckWord`. -/
theorem isValidZeckWord_def (w : List (Fin 2)) :
    IsValidZeckWord w ↔ ∀ i, (hi : i + 1 < w.length) → ¬ (w[i] = 1 ∧ w[i + 1] = 1) := Iff.rfl

/-- Decidability of `IsValidZeckWord` by bounded index checking. -/
instance instDecidablePredIsValidZeckWord : DecidablePred IsValidZeckWord :=
  fun w ↦ decidable_of_iff
    (∀ j : Fin (w.length - 1), ¬ (w[j.1]'(by omega) = 1 ∧ w[j.1 + 1]'(by omega) = 1))
    ⟨fun h i hi ↦ h ⟨i, by omega⟩, fun h j ↦ h j.1 (by omega)⟩

@[simp, grind .]
theorem isValidZeckWord_nil : IsValidZeckWord [] := fun _ hi ↦ by simp at hi

@[simp, grind .]
theorem isValidZeckWord_singleton (a : Fin 2) : IsValidZeckWord [a] := fun _ hi ↦ by simp at hi

/-- Characterization of `IsValidZeckWord (a :: w)` in terms of the head of `w` and its tail. -/
theorem isValidZeckWord_cons_iff (a : Fin 2) (w : List (Fin 2)) :
    IsValidZeckWord (a :: w) ↔ (∀ b ∈ w.head?, ¬ (a = 1 ∧ b = 1)) ∧ IsValidZeckWord w := by
  cases w with
  | nil => simp
  | cons b u =>
    rw [isValidZeckWord_def, isValidZeckWord_def]
    simp only [List.head?_cons, Option.mem_some_iff, forall_eq']
    refine ⟨fun h ↦ ⟨h 0 (by simp), fun i hi ↦ h (i + 1) (by simp at hi ⊢; omega)⟩, ?_⟩
    rintro ⟨hab, hbu⟩ (_ | i) hi
    · exact hab
    · exact hbu i (by simp at hi ⊢; omega)

/-- Appending a trailing `0` preserves `IsValidZeckWord`. -/
@[simp, grind =]
theorem isValidZeckWord_append_zero (w : List (Fin 2)) :
    IsValidZeckWord (w ++ [0]) ↔ IsValidZeckWord w := by
  rw [isValidZeckWord_def, isValidZeckWord_def]
  constructor
  · intro h i hi
    have h' := h i (by simp; omega)
    rwa [List.getElem_append_left (by omega), List.getElem_append_left hi] at h'
  · intro h i hi
    have hi1 : i + 1 < w.length + 1 := by simpa using hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi1) with hi' | heq
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hi']
      exact h i hi'
    · rintro ⟨_, h01⟩
      have hlast : (w ++ [0])[i + 1]'hi = 0 := by
        rw [List.getElem_append_right (by omega)]
        simp [heq]
      exact absurd (hlast ▸ h01) (by decide)

/-- Appending `m` trailing `0`s preserves `IsValidZeckWord`. -/
@[simp, grind =]
theorem isValidZeckWord_append_replicate_zero (w : List (Fin 2)) (m : ℕ) :
    IsValidZeckWord (w ++ List.replicate m 0) ↔ IsValidZeckWord w := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ', ← List.append_assoc, isValidZeckWord_append_zero, ih]

/-- Prefix of a valid Zeckendorf word is a valid Zeckendorf word. -/
theorem isValidZeckWord_of_append_right {u v : List (Fin 2)} (h : IsValidZeckWord (u ++ v)) :
    IsValidZeckWord u := fun i hi ↦ by
  have h' := h i (by simp; omega)
  rwa [List.getElem_append_left (by omega), List.getElem_append_left hi] at h'

/-- Suffix of a valid Zeckendorf word is a valid Zeckendorf word. -/
theorem isValidZeckWord_of_append_left {u v : List (Fin 2)} (h : IsValidZeckWord (u ++ v)) :
    IsValidZeckWord v := fun i hi ↦ by
  have h' := h (u.length + i) (by simp; omega)
  simpa [List.getElem_append_right (by omega : u.length ≤ u.length + i),
    List.getElem_append_right (by omega : u.length ≤ u.length + i + 1),
    show u.length + i + 1 - u.length = i + 1 by omega] using h'

/-- Every valid Zeckendorf word `w` evaluates strictly below `F_{w.length + 2}`. -/
theorem finWordEval_lt_fib_of_isValidZeckWord {w : List (Fin 2)} (hw : IsValidZeckWord w) :
    finWordEval w < Nat.fib (w.length + 2) := by
  induction hn : w.length using Nat.strongRecOn generalizing w with
  | ind n ih =>
    subst hn
    rcases w.eq_nil_or_concat with rfl | ⟨u, b, rfl⟩
    · simp
    · rcases u.eq_nil_or_concat with rfl | ⟨v, a, rfl⟩
      · rcases fin2_cases b with rfl | rfl <;> decide
      · rw [List.concat_eq_append, List.concat_eq_append] at hw ⊢
        have hva : IsValidZeckWord (v ++ [a]) := isValidZeckWord_of_append_right hw
        have hv : IsValidZeckWord v := isValidZeckWord_of_append_right hva
        have hab : ¬ (a = 1 ∧ b = 1) := by
          simpa [List.getElem_append_left, List.getElem_append_right] using hw v.length (by simp)
        rcases fin2_cases b with rfl | rfl
        · have h1 := ih (v ++ [a]).length (by simp) hva rfl
          have hle : (v ++ [a]).length + 2 ≤ (v ++ [a] ++ [0]).length + 2 := by simp
          rw [finWordEval_append_singleton]
          simpa using lt_of_lt_of_le h1 (Nat.fib_mono hle)
        · obtain rfl : a = 0 := by
            rcases fin2_cases a with rfl | rfl
            · rfl
            · exact False.elim (hab ⟨rfl, rfl⟩)
          have h0 := ih v.length (by simp) hv rfl
          have hrec : Nat.fib (v.length + 1 + 1 + 2) =
              Nat.fib (v.length + 2) + Nat.fib (v.length + 1 + 2) := Nat.fib_add_two
          simp only [finWordEval_append_singleton, List.length_append, List.length_singleton,
            Fin.val_zero, zero_mul, add_zero, Fin.val_one, one_mul]
          omega

/-- The length-`len` least-significant-digit-first Zeckendorf word of `n`, with `i`-th entry
`Nat.zeckendorfDigit n (i + 2)`. -/
def zeckendorfWord (n len : ℕ) : List (Fin 2) :=
  List.ofFn fun i : Fin len ↦
    ⟨Nat.zeckendorfDigit n ((i : ℕ) + 2), Nat.zeckendorfDigit_lt_two n ((i : ℕ) + 2)⟩

/-- Definitional unfolding of `zeckendorfWord`. -/
theorem zeckendorfWord_def (n len : ℕ) :
    zeckendorfWord n len =
      List.ofFn fun i : Fin len ↦
        ⟨Nat.zeckendorfDigit n ((i : ℕ) + 2), Nat.zeckendorfDigit_lt_two n ((i : ℕ) + 2)⟩ := rfl

@[simp, grind =]
theorem length_zeckendorfWord (n len : ℕ) : (zeckendorfWord n len).length = len := by
  simp [zeckendorfWord]

@[simp, grind =]
theorem getElem_zeckendorfWord (n len i : ℕ) (hi : i < (zeckendorfWord n len).length) :
    (zeckendorfWord n len)[i] =
      ⟨Nat.zeckendorfDigit n (i + 2), Nat.zeckendorfDigit_lt_two n (i + 2)⟩ := by
  simp [zeckendorfWord]

/-- `zeckendorfWord n len` is always a valid Zeckendorf word. -/
@[simp, grind .]
theorem isValidZeckWord_zeckendorfWord (n len : ℕ) : IsValidZeckWord (zeckendorfWord n len) := by
  intro i hi ⟨h1, h2⟩
  have hv1 : ((zeckendorfWord n len)[i]'(by omega) : ℕ) = 1 := congrArg Fin.val h1
  have hv2 : ((zeckendorfWord n len)[i + 1]'hi : ℕ) = 1 := congrArg Fin.val h2
  rw [getElem_zeckendorfWord n len i (by omega)] at hv1
  rw [getElem_zeckendorfWord n len (i + 1) hi] at hv2
  change Nat.zeckendorfDigit n (i + 2) = 1 at hv1
  change Nat.zeckendorfDigit n (i + 1 + 2) = 1 at hv2
  rw [show i + 1 + 2 = i + 2 + 1 by omega] at hv2
  have hle := Nat.zeckendorfDigit_add_add_one_le_one n (i + 2)
  omega

/-- Whenever `n < F_{len + 2}`, `zeckendorfWord n len` evaluates to `n`. -/
theorem finWordEval_zeckendorfWord_of_lt_fib {n len : ℕ} (hn : n < Nat.fib (len + 2)) :
    finWordEval (zeckendorfWord n len) = n := by
  have hsum := Nat.sum_zeckendorfDigit_mul_fib_of_lt_fib hn
  rw [show len + 2 = 2 + len by omega, Finset.sum_range_add] at hsum
  have hbot : ∑ x ∈ Finset.range 2, Nat.zeckendorfDigit n x * Nat.fib x = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.zeckendorfDigit_eq_zero_of_lt_two (by decide),
      Nat.zeckendorfDigit_eq_zero_of_lt_two (by decide)]
    simp
  rw [hbot, zero_add] at hsum
  have hsup : ∀ i, len ≤ i → wordToFinsupp (zeckendorfWord n len) i = 0 := fun i hi ↦
    by simp [show ¬ i < len by omega]
  rw [← chungGrahamEval_wordToFinsupp, Nat.chungGrahamEval_eq_sum_range hsup]
  refine Eq.trans (Finset.sum_congr rfl fun i hi ↦ ?_) hsum
  have hilen : i < len := Finset.mem_range.mp hi
  simp [hilen, Nat.add_comm 2 i]

private lemma lt_fib_add_two (n : ℕ) : n < Nat.fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n _ ih1 =>
    have hrec : Nat.fib (n + 2 + 2) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
    change n + 1 < Nat.fib (n + 3) at ih1
    omega

private lemma wordToFinsupp_zeck_props {w : List (Fin 2)} (hw : IsValidZeckWord w) :
    (∀ i, wordToFinsupp w i ≤ 1) ∧ (∀ i, wordToFinsupp w i * wordToFinsupp w (i + 1) = 0) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [wordToFinsupp_apply]
    split_ifs with hi
    · exact Nat.le_of_lt_succ (w[i]).2
    · exact Nat.zero_le 1
  · by_cases hi1 : i + 1 < w.length
    · have hi : i < w.length := by omega
      have hnot := hw i hi1
      simp only [wordToFinsupp_apply, hi, hi1, ↓reduceDIte]
      rcases fin2_cases (w[i]) with h0 | h1
      · simp [h0]
      · rcases fin2_cases (w[i + 1]) with h0' | h1'
        · simp [h0']
        · exact False.elim (hnot ⟨h1, h1'⟩)
    · simp [hi1]

private lemma apply_eq_zeckendorfDigit_of_seq {a : ℕ →₀ ℕ} {n : ℕ} (hle : ∀ i, a i ≤ 1)
    (hgap : ∀ i, a i * a (i + 1) = 0) (heval : Nat.chungGrahamEval a = n) (i : ℕ) :
    a i = Nat.zeckendorfDigit n (i + 2) := by
  let N := a.support.sup id + 1
  have hsup : ∀ j, N ≤ j → a j = 0 := fun j hj ↦ by
    by_contra hne
    have hle_sup : j ≤ a.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
    omega
  let c : ℕ → ℕ := fun j ↦ if j < 2 then 0 else a (j - 2)
  have h01 : ∀ j, c j = 0 ∨ c j = 1 := fun j ↦ by
    dsimp only [c]; split_ifs
    · exact Or.inl rfl
    · have h := hle (j - 2); omega
  have hlt2 : ∀ j < 2, c j = 0 := fun j hj ↦ by simp [c, hj]
  have hcgap : ∀ j, c j + c (j + 1) ≤ 1 := fun j ↦ by
    dsimp only [c]
    rcases Nat.lt_or_ge j 2 with hj | hj
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp
      · simpa using hle 0
    · simp only [show ¬ j < 2 by omega, show ¬ j + 1 < 2 by omega, ↓reduceIte,
        show j + 1 - 2 = j - 2 + 1 by omega]
      have hm := hgap (j - 2)
      have h1 := hle (j - 2)
      have h2 := hle (j - 2 + 1)
      rcases (by omega : a (j - 2) = 0 ∨ a (j - 2) = 1) with ha0 | ha1
      · omega
      · rw [ha1, one_mul] at hm; omega
  have hcsupp : ∀ j, 2 + N ≤ j → c j = 0 := fun j hj ↦ by
    simp only [c, show ¬ j < 2 by omega, ↓reduceIte]
    exact hsup (j - 2) (by omega)
  have hcsum : ∑ j ∈ Finset.range (2 + N), c j * Nat.fib j = n := by
    rw [Finset.sum_range_add]
    have hbot : ∑ x ∈ Finset.range 2, c x * Nat.fib x = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; simp [c]
    rw [hbot, zero_add, ← heval, Nat.chungGrahamEval_eq_sum_range hsup]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [c, Nat.add_comm 2 k]
  simpa [c] using congrFun (Nat.zeckendorfDigit_unique h01 hlt2 hcgap hcsupp hcsum) (i + 2)

/-- Every natural number `n` admits a unique finitely supported `{0, 1}`-sequence `a : ℕ →₀ ℕ`
satisfying `a i * a (i + 1) = 0` for all `i` and `Nat.chungGrahamEval a = n`. -/
theorem existsUnique_zeckendorfSeq (n : ℕ) :
    ∃! a : ℕ →₀ ℕ,
      (∀ i, a i ≤ 1) ∧ (∀ i, a i * a (i + 1) = 0) ∧ Nat.chungGrahamEval a = n := by
  have hprops := wordToFinsupp_zeck_props (isValidZeckWord_zeckendorfWord n n)
  have heval : Nat.chungGrahamEval (wordToFinsupp (zeckendorfWord n n)) = n := by
    rw [chungGrahamEval_wordToFinsupp]
    exact finWordEval_zeckendorfWord_of_lt_fib (lt_fib_add_two n)
  refine ⟨wordToFinsupp (zeckendorfWord n n), ⟨hprops.1, hprops.2, heval⟩, ?_⟩
  rintro a ⟨ha_le, ha_gap, ha_eval⟩
  ext i
  rw [apply_eq_zeckendorfDigit_of_seq ha_le ha_gap ha_eval i,
    apply_eq_zeckendorfDigit_of_seq hprops.1 hprops.2 heval i]

/-- Any valid Zeckendorf word `w` coincides with `zeckendorfWord (finWordEval w) w.length`. -/
theorem eq_zeckendorfWord_of_isValidZeckWord {w : List (Fin 2)} (hw : IsValidZeckWord w) :
    w = zeckendorfWord (finWordEval w) w.length := by
  have hprops := wordToFinsupp_zeck_props hw
  refine List.ext_getElem (length_zeckendorfWord _ _).symm fun i hi₁ hi₂ ↦ Fin.ext ?_
  simpa [hi₁, hi₂] using apply_eq_zeckendorfDigit_of_seq hprops.1 hprops.2
    (chungGrahamEval_wordToFinsupp w) i

/-- Whenever `n < F_{len + 2}`, there exists a unique valid Zeckendorf word of length `len`
evaluating to `n`. -/
theorem existsUnique_isValidZeckWord_of_lt_fib {n len : ℕ} (hn : n < Nat.fib (len + 2)) :
    ∃! w : List (Fin 2), w.length = len ∧ IsValidZeckWord w ∧ finWordEval w = n :=
  ⟨zeckendorfWord n len,
    ⟨length_zeckendorfWord n len, isValidZeckWord_zeckendorfWord n len,
      finWordEval_zeckendorfWord_of_lt_fib hn⟩,
    fun _ ⟨rfl, hw, rfl⟩ ↦ eq_zeckendorfWord_of_isValidZeckWord hw⟩

/-- Concrete Zeckendorf word verification `17 = F_2 + F_4 + F_7 = (1, 0, 1, 0, 0, 1)`. -/
theorem zeckendorf_seventeen_example :
    finWordEval ([1, 0, 1, 0, 0, 1] : List (Fin 2)) = 17 ∧
      IsValidZeckWord [1, 0, 1, 0, 0, 1] := by decide

/-! ### Chung–Graham words and uniqueness -/

/-- A ternary word `w : List (Fin 3)` is a valid Chung–Graham word if all odd-indexed entries equal
`0` and between any two even indices `i < j < w.length` with `w[i] = w[j] = 2` there exists an even
index `k` with `i < k < j` and `w[k] = 0`. -/
def IsValidCGWord (w : List (Fin 3)) : Prop :=
  (∀ i, (hi : i < w.length) → Odd i → w[i] = 0) ∧
    ∀ i j, (hi : i < w.length) → (hj : j < w.length) → Even i → Even j →
      w[i] = 2 → w[j] = 2 → i < j →
        ∃ k, ∃ hk : k < w.length, Even k ∧ i < k ∧ k < j ∧ w[k] = 0

/-- Definitional unfolding of `IsValidCGWord`. -/
theorem isValidCGWord_def (w : List (Fin 3)) :
    IsValidCGWord w ↔
      (∀ i, (hi : i < w.length) → Odd i → w[i] = 0) ∧
        ∀ i j, (hi : i < w.length) → (hj : j < w.length) → Even i → Even j →
          w[i] = 2 → w[j] = 2 → i < j →
            ∃ k, ∃ hk : k < w.length, Even k ∧ i < k ∧ k < j ∧ w[k] = 0 := Iff.rfl

/-- `IsValidCGWord w` holds if and only if `wordToFinsupp w` satisfies `Nat.IsChungGrahamRep`. -/
theorem isValidCGWord_iff_isChungGrahamRep (w : List (Fin 3)) :
    IsValidCGWord w ↔ Nat.IsChungGrahamRep (wordToFinsupp w) := by
  rw [isValidCGWord_def, Nat.isChungGrahamRep_def]
  constructor
  · rintro ⟨hodd, htwo⟩
    refine ⟨fun i ↦ ?_, fun i hi_odd ↦ ?_, fun i j hi_ev hj_ev hai haj hij ↦ ?_⟩
    · rw [wordToFinsupp_apply]; split_ifs with hi
      · exact Nat.le_of_lt_succ (w[i]).2
      · exact Nat.zero_le 2
    · rw [wordToFinsupp_apply]; split_ifs with hi
      · exact congrArg Fin.val (hodd i hi hi_odd)
      · rfl
    · have hj : j < w.length := by by_contra hj; simp [hj] at haj
      have hi : i < w.length := lt_trans hij hj
      simp only [wordToFinsupp_apply, hi, hj, ↓reduceDIte] at hai haj
      obtain ⟨k, hk, hk_ev, hik, hkj, hwk⟩ :=
        htwo i j hi hj hi_ev hj_ev (Fin.ext hai) (Fin.ext haj) hij
      exact ⟨k, hk_ev, hik, hkj, by simpa [hk] using congrArg Fin.val hwk⟩
  · rintro ⟨_, hodd, htwo⟩
    refine ⟨fun i hi hi_odd ↦ ?_, fun i j hi hj hi_ev hj_ev hwi hwj hij ↦ ?_⟩
    · have h0 := hodd i hi_odd
      simp only [wordToFinsupp_apply, hi, ↓reduceDIte] at h0
      exact Fin.ext h0
    · obtain ⟨k, hk_ev, hik, hkj, hak⟩ := htwo i j hi_ev hj_ev
        (by simpa [hi] using congrArg Fin.val hwi) (by simpa [hj] using congrArg Fin.val hwj) hij
      have hk : k < w.length := lt_trans hkj hj
      simp only [wordToFinsupp_apply, hk, ↓reduceDIte] at hak
      exact ⟨k, hk, hk_ev, hik, hkj, Fin.ext hak⟩

@[simp, grind .]
theorem isValidCGWord_nil : IsValidCGWord [] := by
  rw [isValidCGWord_iff_isChungGrahamRep, wordToFinsupp_nil]; exact Nat.isChungGrahamRep_zero

@[simp, grind =]
theorem isValidCGWord_append_zero (w : List (Fin 3)) :
    IsValidCGWord (w ++ [0]) ↔ IsValidCGWord w := by
  rw [isValidCGWord_iff_isChungGrahamRep, isValidCGWord_iff_isChungGrahamRep,
    wordToFinsupp_append_zero]

@[simp, grind =]
theorem isValidCGWord_append_replicate_zero (w : List (Fin 3)) (m : ℕ) :
    IsValidCGWord (w ++ List.replicate m 0) ↔ IsValidCGWord w := by
  rw [isValidCGWord_iff_isChungGrahamRep, isValidCGWord_iff_isChungGrahamRep,
    wordToFinsupp_append_replicate_zero]

/-- Sharp Fibonacci upper bound for valid Chung–Graham words: every valid Chung–Graham word `w`
evaluates strictly below `F_{2 * ((w.length + 1) / 2) + 2}`. -/
theorem finWordEval_lt_fib_of_isValidCGWord {w : List (Fin 3)} (hw : IsValidCGWord w) :
    finWordEval w < Nat.fib (2 * ((w.length + 1) / 2) + 2) := by
  rw [← chungGrahamEval_wordToFinsupp]
  exact ((isValidCGWord_iff_isChungGrahamRep w).mp hw).eval_lt_fib fun i hi ↦
    by simp [show ¬ i < w.length by omega]

/-- Uniform Fibonacci upper bound `finWordEval w < F_{w.length + 3}` for valid Chung–Graham
words. -/
theorem finWordEval_lt_fib_add_three_of_isValidCGWord {w : List (Fin 3)} (hw : IsValidCGWord w) :
    finWordEval w < Nat.fib (w.length + 3) :=
  lt_of_lt_of_le (finWordEval_lt_fib_of_isValidCGWord hw) (Nat.fib_mono (by omega))

/-- The length-`len` least-significant-digit-first Chung–Graham word of `n`, with `i`-th entry
`Nat.chungGraham n i`. -/
noncomputable def cgWord (n len : ℕ) : List (Fin 3) :=
  List.ofFn fun i : Fin len ↦
    ⟨Nat.chungGraham n i, Nat.lt_succ_of_le ((Nat.isChungGrahamRep_chungGraham n).le_two i)⟩

/-- Definitional unfolding of `cgWord`. -/
theorem cgWord_def (n len : ℕ) :
    cgWord n len = List.ofFn fun i : Fin len ↦
      ⟨Nat.chungGraham n i,
        Nat.lt_succ_of_le ((Nat.isChungGrahamRep_chungGraham n).le_two i)⟩ := rfl

@[simp, grind =]
theorem length_cgWord (n len : ℕ) : (cgWord n len).length = len := by simp [cgWord]

@[simp, grind =]
theorem getElem_cgWord (n len i : ℕ) (hi : i < (cgWord n len).length) :
    (cgWord n len)[i] =
      ⟨Nat.chungGraham n i,
        Nat.lt_succ_of_le ((Nat.isChungGrahamRep_chungGraham n).le_two i)⟩ := by simp [cgWord]

/-- `cgWord n len` is always a valid Chung–Graham word. -/
@[simp, grind .]
theorem isValidCGWord_cgWord (n len : ℕ) : IsValidCGWord (cgWord n len) := by
  have hrep := Nat.isChungGrahamRep_chungGraham n
  refine ⟨fun i hi hodd ↦ ?_, fun i j hi hj hi_ev hj_ev hwi hwj hij ↦ ?_⟩
  · apply Fin.ext
    simpa [getElem_cgWord n len i hi] using hrep.apply_eq_zero_of_odd hodd
  · obtain ⟨k, hk_ev, hik, hkj, hak⟩ := hrep.exists_zero_between hi_ev hj_ev
      (by simpa [getElem_cgWord n len i hi] using congrArg Fin.val hwi)
      (by simpa [getElem_cgWord n len j hj] using congrArg Fin.val hwj) hij
    have hk : k < (cgWord n len).length := lt_trans hkj hj
    exact ⟨k, hk, hk_ev, hik, hkj, Fin.ext (by simpa [getElem_cgWord n len k hk] using hak)⟩

private lemma wordToFinsupp_cgWord_of_lt_fib {n len : ℕ}
    (hn : n < Nat.fib (2 * ((len + 1) / 2) + 2)) :
    wordToFinsupp (cgWord n len) = Nat.chungGraham n := by
  have hsup : ∀ i, 2 * ((len + 1) / 2) ≤ i → Nat.chungGraham n i = 0 :=
    Nat.support_lt_of_chungGrahamEval_lt_fib (by simpa using hn)
  ext i
  rw [wordToFinsupp_apply]
  split_ifs with hi
  · simp [getElem_cgWord n len i hi]
  · rw [length_cgWord] at hi
    by_cases hi2 : 2 * ((len + 1) / 2) ≤ i
    · exact (hsup i hi2).symm
    · exact ((Nat.isChungGrahamRep_chungGraham n).apply_eq_zero_of_odd ⟨len / 2, by omega⟩).symm

/-- Whenever `n < F_{2 * ((len + 1) / 2) + 2}`, `cgWord n len` evaluates to `n`. -/
theorem finWordEval_cgWord_of_lt_fib {n len : ℕ}
    (hn : n < Nat.fib (2 * ((len + 1) / 2) + 2)) :
    finWordEval (cgWord n len) = n := by
  rw [← chungGrahamEval_wordToFinsupp, wordToFinsupp_cgWord_of_lt_fib hn,
    Nat.chungGrahamEval_chungGraham]

/-- Any valid Chung–Graham word `w` coincides with `cgWord (finWordEval w) w.length`. -/
theorem eq_cgWord_of_isValidCGWord {w : List (Fin 3)} (hw : IsValidCGWord w) :
    w = cgWord (finWordEval w) w.length := by
  apply eq_of_wordToFinsupp_eq (length_cgWord _ _).symm
  have h1 := Nat.chungGraham_unique ((isValidCGWord_iff_isChungGrahamRep w).mp hw)
    (chungGrahamEval_wordToFinsupp w)
  rw [← h1, wordToFinsupp_cgWord_of_lt_fib (finWordEval_lt_fib_of_isValidCGWord hw)]

/-- Whenever `n < F_{2 * ((len + 1) / 2) + 2}`, there exists a unique valid Chung–Graham word of
length `len` evaluating to `n`. -/
theorem existsUnique_isValidCGWord_of_lt_fib {n len : ℕ}
    (hn : n < Nat.fib (2 * ((len + 1) / 2) + 2)) :
    ∃! w : List (Fin 3), w.length = len ∧ IsValidCGWord w ∧ finWordEval w = n :=
  ⟨cgWord n len,
    ⟨length_cgWord n len, isValidCGWord_cgWord n len, finWordEval_cgWord_of_lt_fib hn⟩,
    fun _ ⟨rfl, hw, rfl⟩ ↦ eq_cgWord_of_isValidCGWord hw⟩

/-- Every natural number `n` admits a unique finitely supported `{0, 1, 2}`-sequence `a : ℕ →₀ ℕ`
vanishing at odd indices, having an even-indexed `0` strictly between any two even-indexed `2`s,
and evaluating to `n`. -/
theorem existsUnique_chungGraham_paper (n : ℕ) :
    ∃! a : ℕ →₀ ℕ,
      (∀ i, a i ≤ 2) ∧ (∀ i, Odd i → a i = 0) ∧
        (∀ i j, Even i → Even j → a i = 2 → a j = 2 → i < j →
          ∃ k, Even k ∧ i < k ∧ k < j ∧ a k = 0) ∧
        Nat.chungGrahamEval a = n := by
  simpa only [Nat.isChungGrahamRep_def, and_assoc] using Nat.existsUnique_isChungGrahamRep n

end Papers.arxiv_2502_18870
