module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "Automating the Analysis of Quantitative Automata with QuAK",
   arXiv:2501.16088, https://arxiv.org/abs/2501.16088. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16088.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Paths, Lassos, and Basic Top-Value Attainment

This module introduces transport-free finite paths (`Path`), reachability (`Reachable`), and
lasso runs (`lassoRun`) in quantitative automata, and establishes:

* Exact evaluation of `valLimInfAvg` and `valLimSupAvg` on any lasso run (`lassoRun_valLimAvg`).
* Finite-range attainment for `valInf`, `valSup`, `valLimInf`, and `valLimSup` (all word, top,
  and bottom values lie in `A.weightSet`).
* Ultimately periodic top-value witnesses for all four basic value functions (`main.tex:249`).
-/

public section

namespace Papers.arxiv_2501_16088

open Cslib Cslib.ωSequence Filter

variable {Sym Q : Type*}

/-! ### Transport-Free Finite Paths and Lassos -/

section Paths

/-- A finite valid path in a quantitative automaton `A`, storing its starting state and list of
`(letter, weight, nextState)` steps without endpoint type indexing. -/
@[ext]
structure Path (A : QuantAutomaton Sym Q) where
  /-- Starting state of the path. -/
  start : Q
  /-- Sequence of `(letter, weight, nextState)` transitions. -/
  steps : List (Sym × ℚ × Q)
  /-- Each step is a valid transition from the previous state. -/
  valid : ∀ i (hi : i < steps.length),
    ((steps[i]'hi).2.1, (steps[i]'hi).2.2) ∈
      A.trans (if i = 0 then start else (steps[i - 1]'(by omega)).2.2) (steps[i]'hi).1

/-- Number of transitions in a path. -/
def Path.length {A : QuantAutomaton Sym Q} (p : Path A) : ℕ :=
  p.steps.length

/-- State visited at step `i ≤ p.length` along `p`. -/
def Path.stateAt {A : QuantAutomaton Sym Q} (p : Path A) (i : ℕ) (hi : i ≤ p.length) : Q :=
  if h0 : i = 0 then p.start else (p.steps[i - 1]'(by unfold Path.length at hi; omega)).2.2

/-- Final state reached by a path `p`. -/
def Path.finish {A : QuantAutomaton Sym Q} (p : Path A) : Q :=
  p.stateAt p.length le_rfl

/-- Input word read along a path. -/
def Path.word {A : QuantAutomaton Sym Q} (p : Path A) : List Sym :=
  p.steps.map Prod.fst

/-- Weight list produced along a path. -/
def Path.weights {A : QuantAutomaton Sym Q} (p : Path A) : List ℚ :=
  p.steps.map fun t ↦ t.2.1

/-- Total rational weight of a path. -/
def Path.totalWeight {A : QuantAutomaton Sym Q} (p : Path A) : ℚ :=
  p.weights.sum

/-- Empty path at state `q`. -/
def Path.nil (A : QuantAutomaton Sym Q) (q : Q) : Path A where
  start := q
  steps := []
  valid := fun _ hi ↦ by simp at hi

/-- Start state of `Path.nil A q` is `q`. -/
@[simp]
theorem Path.nil_start (A : QuantAutomaton Sym Q) (q : Q) : (Path.nil A q).start = q := by
  unfold Path.nil; rfl

/-- Finish state of `Path.nil A q` is `q`. -/
@[simp]
theorem Path.nil_finish (A : QuantAutomaton Sym Q) (q : Q) : (Path.nil A q).finish = q := by
  unfold Path.finish Path.stateAt Path.nil Path.length; rfl

/-- Word of `Path.nil A q` is `[]`. -/
@[simp]
theorem Path.nil_word (A : QuantAutomaton Sym Q) (q : Q) : (Path.nil A q).word = [] := by
  unfold Path.word Path.nil; rfl

/-- Single-transition path `(q --a:x--> q')`. -/
def Path.single (A : QuantAutomaton Sym Q) {q q' : Q} {a : Sym} {x : ℚ}
    (h : (x, q') ∈ A.trans q a) : Path A where
  start := q
  steps := [(a, x, q')]
  valid := fun i hi ↦ by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simpa using h

/-- Start of `Path.single A h` is `q`. -/
@[simp]
theorem Path.single_start (A : QuantAutomaton Sym Q) {q q' : Q} {a : Sym} {x : ℚ}
    (h : (x, q') ∈ A.trans q a) : (Path.single A h).start = q := by
  unfold Path.single; rfl

/-- Finish of `Path.single A h` is `q'`. -/
@[simp]
theorem Path.single_finish (A : QuantAutomaton Sym Q) {q q' : Q} {a : Sym} {x : ℚ}
    (h : (x, q') ∈ A.trans q a) : (Path.single A h).finish = q' := by
  unfold Path.finish Path.stateAt Path.single Path.length; rfl

/-- Word of `Path.single A h` is `[a]`. -/
@[simp]
theorem Path.single_word (A : QuantAutomaton Sym Q) {q q' : Q} {a : Sym} {x : ℚ}
    (h : (x, q') ∈ A.trans q a) : (Path.single A h).word = [a] := by
  unfold Path.word Path.single; rfl

/-- Length of `Path.single A h` is `1`. -/
@[simp]
theorem Path.single_length (A : QuantAutomaton Sym Q) {q q' : Q} {a : Sym} {x : ℚ}
    (h : (x, q') ∈ A.trans q a) : (Path.single A h).length = 1 := by
  unfold Path.length Path.single; rfl

/-- Weights of `Path.single A h` is `[x]`. -/
@[simp]
theorem Path.single_weights (A : QuantAutomaton Sym Q) {q q' : Q} {a : Sym} {x : ℚ}
    (h : (x, q') ∈ A.trans q a) : (Path.single A h).weights = [x] := by
  unfold Path.weights Path.single; rfl

/-- Congruence for `Path.stateAt` in the index argument. -/
theorem Path.stateAt_congr {A : QuantAutomaton Sym Q} (p : Path A) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (h : i = j) : p.stateAt i hi = p.stateAt j hj := by
  subst h; rfl

/-- Transport a path of `A.withInit q` to a path of `A`. -/
def Path.ofWithInit {A : QuantAutomaton Sym Q} {q : Q} (p : Path (A.withInit q)) : Path A where
  start := p.start
  steps := p.steps
  valid := fun i hi ↦ by have hv := p.valid i hi; rwa [A.withInit_trans] at hv

/-- Transport a path of `A` to a path of `A.withInit q`. -/
def Path.toWithInit {A : QuantAutomaton Sym Q} (q : Q) (p : Path A) : Path (A.withInit q) where
  start := p.start
  steps := p.steps
  valid := fun i hi ↦ by rw [A.withInit_trans]; exact p.valid i hi

/-- Start of `p.ofWithInit` is `p.start`. -/
@[simp]
theorem Path.ofWithInit_start {A : QuantAutomaton Sym Q} {q : Q} (p : Path (A.withInit q)) :
    p.ofWithInit.start = p.start := by
  unfold Path.ofWithInit; rfl

/-- Length of `p.ofWithInit` is `p.length`. -/
@[simp]
theorem Path.ofWithInit_length {A : QuantAutomaton Sym Q} {q : Q} (p : Path (A.withInit q)) :
    p.ofWithInit.length = p.length := by
  unfold Path.ofWithInit Path.length; rfl

/-- Finish of `p.ofWithInit` is `p.finish`. -/
@[simp]
theorem Path.ofWithInit_finish {A : QuantAutomaton Sym Q} {q : Q} (p : Path (A.withInit q)) :
    p.ofWithInit.finish = p.finish := by
  unfold Path.finish Path.stateAt Path.ofWithInit Path.length; rfl

/-- Weights of `p.ofWithInit` equal `p.weights`. -/
@[simp]
theorem Path.ofWithInit_weights {A : QuantAutomaton Sym Q} {q : Q} (p : Path (A.withInit q)) :
    p.ofWithInit.weights = p.weights := by
  unfold Path.weights Path.ofWithInit; rfl

/-- Word of `p.ofWithInit` equals `p.word`. -/
@[simp]
theorem Path.ofWithInit_word {A : QuantAutomaton Sym Q} {q : Q} (p : Path (A.withInit q)) :
    p.ofWithInit.word = p.word := by
  unfold Path.word Path.ofWithInit; rfl

/-- Total weight of `p.ofWithInit` equals `p.totalWeight`. -/
@[simp]
theorem Path.ofWithInit_totalWeight {A : QuantAutomaton Sym Q} {q : Q} (p : Path (A.withInit q)) :
    p.ofWithInit.totalWeight = p.totalWeight := by
  unfold Path.totalWeight Path.weights Path.ofWithInit; rfl

/-- Start of `p.toWithInit q` is `p.start`. -/
@[simp]
theorem Path.toWithInit_start {A : QuantAutomaton Sym Q} (q : Q) (p : Path A) :
    (p.toWithInit q).start = p.start := by
  unfold Path.toWithInit; rfl

/-- Length of `p.toWithInit q` is `p.length`. -/
@[simp]
theorem Path.toWithInit_length {A : QuantAutomaton Sym Q} (q : Q) (p : Path A) :
    (p.toWithInit q).length = p.length := by
  unfold Path.toWithInit Path.length; rfl

/-- Finish of `p.toWithInit q` is `p.finish`. -/
@[simp]
theorem Path.toWithInit_finish {A : QuantAutomaton Sym Q} (q : Q) (p : Path A) :
    (p.toWithInit q).finish = p.finish := by
  unfold Path.finish Path.stateAt Path.toWithInit Path.length; rfl

/-- Weights of `p.toWithInit q` equal `p.weights`. -/
@[simp]
theorem Path.toWithInit_weights {A : QuantAutomaton Sym Q} (q : Q) (p : Path A) :
    (p.toWithInit q).weights = p.weights := by
  unfold Path.weights Path.toWithInit; rfl

/-- Total weight of `p.toWithInit q` equals `p.totalWeight`. -/
@[simp]
theorem Path.toWithInit_totalWeight {A : QuantAutomaton Sym Q} (q : Q) (p : Path A) :
    (p.toWithInit q).totalWeight = p.totalWeight := by
  unfold Path.totalWeight Path.weights Path.toWithInit; rfl

/-- Length of `p.word` equals `p.length`. -/
@[simp]
theorem Path.word_length {A : QuantAutomaton Sym Q} (p : Path A) :
    p.word.length = p.length := by
  unfold Path.word Path.length
  simp

/-- Length of `p.weights` equals `p.length`. -/
@[simp]
theorem Path.weights_length {A : QuantAutomaton Sym Q} (p : Path A) :
    p.weights.length = p.length := by
  unfold Path.weights Path.length
  simp

/-- `p.stateAt 0` is `p.start`. -/
@[simp]
theorem Path.stateAt_zero {A : QuantAutomaton Sym Q} (p : Path A) :
    p.stateAt 0 (Nat.zero_le _) = p.start := by
  unfold Path.stateAt
  rfl

/-- `p.stateAt p.length` is `p.finish`. -/
@[simp]
theorem Path.stateAt_length {A : QuantAutomaton Sym Q} (p : Path A) :
    p.stateAt p.length le_rfl = p.finish := by
  unfold Path.finish
  rfl

/-- `p.totalWeight` equals `p.weights.sum`. -/
theorem Path.totalWeight_eq_sum {A : QuantAutomaton Sym Q} (p : Path A) :
    p.totalWeight = p.weights.sum := by
  unfold Path.totalWeight
  rfl

/-- Step validity expressed via `stateAt`, `word`, and `weights`. -/
theorem Path.step_at {A : QuantAutomaton Sym Q} (p : Path A) {i : ℕ} (hi : i < p.length) :
    (p.weights[i]'(by rw [p.weights_length]; exact hi), p.stateAt (i + 1) hi) ∈
      A.trans (p.stateAt i (le_of_lt hi)) (p.word[i]'(by rw [p.word_length]; exact hi)) := by
  have hv := p.valid i hi
  have h1 : p.weights[i]'(by rw [p.weights_length]; exact hi) = (p.steps[i]'hi).2.1 := by
    unfold Path.weights
    exact List.getElem_map _
  have h2 : p.word[i]'(by rw [p.word_length]; exact hi) = (p.steps[i]'hi).1 := by
    unfold Path.word
    exact List.getElem_map _
  have h3 : p.stateAt (i + 1) hi = (p.steps[i]'hi).2.2 := by
    unfold Path.stateAt
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    rfl
  rw [h1, h2, h3]
  by_cases h0 : i = 0
  · subst h0
    simpa [Path.stateAt] using hv
  · simpa [Path.stateAt, h0] using hv

/-- Concatenation of two matching paths `p₁.finish = p₂.start`. -/
def Path.append {A : QuantAutomaton Sym Q} (p₁ p₂ : Path A)
    (h : p₁.finish = p₂.start) : Path A where
  start := p₁.start
  steps := p₁.steps ++ p₂.steps
  valid := by
    intro i hi
    have hlen : (p₁.steps ++ p₂.steps).length = p₁.steps.length + p₂.steps.length :=
      List.length_append
    by_cases h1 : i < p₁.steps.length
    · rw [List.getElem_append_left h1]
      by_cases h0 : i = 0
      · subst h0
        simpa using p₁.valid 0 h1
      · have hp : i - 1 < p₁.steps.length := by omega
        have hprev : (p₁.steps ++ p₂.steps)[i - 1]'(by omega) = p₁.steps[i - 1]'hp :=
          List.getElem_append_left hp
        simpa [h0, hprev] using p₁.valid i h1
    · push Not at h1
      have h2 : i - p₁.steps.length < p₂.steps.length := by omega
      rw [List.getElem_append_right h1]
      by_cases heq : i = p₁.steps.length
      · subst heq
        have hv0 := p₂.valid 0 (by omega)
        simp only [Nat.sub_self, ↓reduceIte] at hv0 ⊢
        rw [← h] at hv0
        by_cases hlen0 : p₁.steps.length = 0
        · simp only [hlen0, ↓reduceIte]
          have hfin : p₁.finish = p₁.start := by
            unfold Path.finish Path.stateAt Path.length
            simp [hlen0]
          rwa [hfin] at hv0
        · simp only [hlen0, ↓reduceIte]
          have hprev : (p₁.steps ++ p₂.steps)[p₁.steps.length - 1]'(by omega) =
              p₁.steps[p₁.steps.length - 1]'(by omega) :=
            List.getElem_append_left (by omega)
          rw [hprev]
          have hfin : p₁.finish = (p₁.steps[p₁.steps.length - 1]'(by omega)).2.2 := by
            unfold Path.finish Path.stateAt Path.length
            simp [hlen0]
          rwa [hfin] at hv0
      · have hgt : p₁.steps.length < i := lt_of_le_of_ne h1 (Ne.symm heq)
        have h0 : i ≠ 0 := by omega
        have hsub0 : i - p₁.steps.length ≠ 0 := by omega
        have hprev : (p₁.steps ++ p₂.steps)[i - 1]'(by omega) =
            p₂.steps[i - p₁.steps.length - 1]'(by omega) := by
          rw [List.getElem_append_right (by omega)]
          congr 1; omega
        have hv := p₂.valid (i - p₁.steps.length) h2
        simp only [hsub0, ↓reduceIte] at hv
        simpa [h0, hprev] using hv

/-- Start state of `p₁.append p₂ h` is `p₁.start`. -/
@[simp]
theorem Path.append_start {A : QuantAutomaton Sym Q} (p₁ p₂ : Path A) (h : p₁.finish = p₂.start) :
    (p₁.append p₂ h).start = p₁.start := by
  unfold Path.append
  rfl

/-- Word of `p₁.append p₂ h` is `p₁.word ++ p₂.word`. -/
@[simp]
theorem Path.append_word {A : QuantAutomaton Sym Q} (p₁ p₂ : Path A) (h : p₁.finish = p₂.start) :
    (p₁.append p₂ h).word = p₁.word ++ p₂.word := by
  unfold Path.append Path.word
  exact List.map_append

/-- Weights of `p₁.append p₂ h` are `p₁.weights ++ p₂.weights`. -/
@[simp]
theorem Path.append_weights {A : QuantAutomaton Sym Q} (p₁ p₂ : Path A)
    (h : p₁.finish = p₂.start) :
    (p₁.append p₂ h).weights = p₁.weights ++ p₂.weights := by
  unfold Path.append Path.weights
  exact List.map_append

/-- Length of `p₁.append p₂ h` is `p₁.length + p₂.length`. -/
@[simp]
theorem Path.append_length {A : QuantAutomaton Sym Q} (p₁ p₂ : Path A) (h : p₁.finish = p₂.start) :
    (p₁.append p₂ h).length = p₁.length + p₂.length := by
  unfold Path.append Path.length
  exact List.length_append

/-- Total weight of `p₁.append p₂ h` is `p₁.totalWeight + p₂.totalWeight`. -/
@[simp]
theorem Path.append_totalWeight {A : QuantAutomaton Sym Q} (p₁ p₂ : Path A)
    (h : p₁.finish = p₂.start) :
    (p₁.append p₂ h).totalWeight = p₁.totalWeight + p₂.totalWeight := by
  unfold Path.append Path.totalWeight Path.weights
  simp [List.map_append, List.sum_append]

/-- Finish state of `p₁.append p₂ h` is `p₂.finish`. -/
@[simp]
theorem Path.append_finish {A : QuantAutomaton Sym Q} (p₁ p₂ : Path A) (h : p₁.finish = p₂.start) :
    (p₁.append p₂ h).finish = p₂.finish := by
  unfold Path.finish Path.stateAt Path.append Path.length
  have hlen : (p₁.steps ++ p₂.steps).length = p₁.steps.length + p₂.steps.length :=
    List.length_append
  by_cases h2 : p₂.steps.length = 0
  · have h2nil : p₂.steps = [] := List.eq_nil_of_length_eq_zero h2
    simp only [h2nil, List.append_nil, List.length_nil, ↓reduceDIte]
    exact h
  · have h12 : (p₁.steps ++ p₂.steps).length ≠ 0 := by omega
    simp only [h12, h2, ↓reduceDIte]
    have hge : p₁.steps.length ≤ (p₁.steps ++ p₂.steps).length - 1 := by omega
    rw [List.getElem_append_right hge]
    have hidx : (p₁.steps ++ p₂.steps).length - 1 - p₁.steps.length = p₂.steps.length - 1 := by
      omega
    simp only [hidx]

/-- Prefix sub-path of length `k ≤ p.length`. -/
def Path.take {A : QuantAutomaton Sym Q} (p : Path A) (k : ℕ) (hk : k ≤ p.length) : Path A where
  start := p.start
  steps := p.steps.take k
  valid := by
    intro i hi
    have hik : i < k := by rw [List.length_take] at hi; omega
    have hip : i < p.steps.length := lt_of_lt_of_le hik hk
    rw [List.getElem_take]
    by_cases h0 : i = 0
    · subst h0
      simpa using p.valid 0 hip
    · simp only [h0, ↓reduceIte, List.getElem_take]
      have hv := p.valid i hip
      simpa [h0] using hv

/-- Suffix sub-path starting at index `k ≤ p.length`. -/
def Path.drop {A : QuantAutomaton Sym Q} (p : Path A) (k : ℕ) (hk : k ≤ p.length) : Path A where
  start := p.stateAt k hk
  steps := p.steps.drop k
  valid := by
    intro i hi
    have hki : k + i < p.steps.length := by rw [List.length_drop] at hi; omega
    have hget : (p.steps.drop k)[i]'hi = p.steps[k + i]'hki := List.getElem_drop
    rw [hget]
    by_cases h0 : i = 0
    · subst h0
      have hv := p.valid k hki
      simp only [↓reduceIte]
      by_cases hk0 : k = 0
      · subst hk0; simpa [Path.stateAt] using hv
      · simpa [Path.stateAt, hk0] using hv
    · have hki0 : k + i ≠ 0 := by omega
      have hsub : k + i - 1 = k + (i - 1) := by omega
      simp only [h0, ↓reduceIte, List.getElem_drop]
      have hv := p.valid (k + i) hki
      simp only [hki0, ↓reduceIte, hsub] at hv
      exact hv

/-- Length of `p.take k hk` is `k`. -/
@[simp]
theorem Path.take_length {A : QuantAutomaton Sym Q} (p : Path A) (k : ℕ) (hk : k ≤ p.length) :
    (p.take k hk).length = k := by
  unfold Path.take Path.length
  exact List.length_take_of_le hk

/-- Indexing into `(p.take k hk).word` matches `p.word`. -/
theorem Path.take_word_getElem {A : QuantAutomaton Sym Q} (p : Path A) (k : ℕ) (hk : k ≤ p.length)
    (i : ℕ) (hi : i < (p.take k hk).word.length) :
    (p.take k hk).word[i]'hi = p.word[i]'(by
      rw [Path.word_length] at hi ⊢; rw [p.take_length] at hi; omega) := by
  simp only [Path.word, Path.take, List.getElem_map, List.getElem_take]

/-- Length of `p.drop k hk` is `p.length - k`. -/
@[simp]
theorem Path.drop_length {A : QuantAutomaton Sym Q} (p : Path A) (k : ℕ) (hk : k ≤ p.length) :
    (p.drop k hk).length = p.length - k := by
  unfold Path.drop Path.length
  exact List.length_drop

/-- Start of `p.take k hk` is `p.start`. -/
@[simp]
theorem Path.take_start {A : QuantAutomaton Sym Q} (p : Path A) (k : ℕ) (hk : k ≤ p.length) :
    (p.take k hk).start = p.start := by
  unfold Path.take
  rfl

/-- Finish of `p.take k hk` is `p.stateAt k hk`. -/
@[simp]
theorem Path.take_finish {A : QuantAutomaton Sym Q} (p : Path A) (k : ℕ) (hk : k ≤ p.length) :
    (p.take k hk).finish = p.stateAt k hk := by
  unfold Path.finish Path.stateAt Path.take Path.length
  have hlen : (p.steps.take k).length = k := List.length_take_of_le hk
  by_cases h0 : k = 0
  · subst h0; simp
  · simp only [hlen, h0, ↓reduceDIte, List.getElem_take]

/-- Start of `p.drop k hk` is `p.stateAt k hk`. -/
@[simp]
theorem Path.drop_start {A : QuantAutomaton Sym Q} (p : Path A) (k : ℕ) (hk : k ≤ p.length) :
    (p.drop k hk).start = p.stateAt k hk := by
  unfold Path.drop
  rfl

/-- Finish of `p.drop k hk` is `p.finish`. -/
@[simp]
theorem Path.drop_finish {A : QuantAutomaton Sym Q} (p : Path A) (k : ℕ) (hk : k ≤ p.length) :
    (p.drop k hk).finish = p.finish := by
  unfold Path.finish Path.stateAt Path.drop Path.length
  have hk' : k ≤ p.steps.length := hk
  by_cases hlen : (p.steps.drop k).length = 0
  · simp only [hlen, ↓reduceDIte]
    have hkeq : k = p.steps.length := by rw [List.length_drop] at hlen; omega
    subst hkeq
    rfl
  · have hplen : p.steps.length ≠ 0 := by rw [List.length_drop] at hlen; omega
    simp only [hlen, hplen, ↓reduceDIte, List.getElem_drop]
    have hidx : k + ((p.steps.drop k).length - 1) = p.steps.length - 1 := by
      rw [List.length_drop] at hlen ⊢; omega
    simp only [hidx]

/-- `p.take k hk` followed by `p.drop k hk` equals `p`. -/
theorem Path.take_append_drop {A : QuantAutomaton Sym Q} (p : Path A) (k : ℕ) (hk : k ≤ p.length) :
    (p.take k hk).append (p.drop k hk) (by simp) = p := by
  apply Path.ext
  · rfl
  · exact List.take_append_drop k p.steps

/-- State at `i` in `p.drop k hk` equals `p.stateAt (k + i)`. -/
theorem Path.stateAt_drop {A : QuantAutomaton Sym Q} (p : Path A) (k : ℕ) (hk : k ≤ p.length)
    (i : ℕ) (hi : i ≤ (p.drop k hk).length) :
    (p.drop k hk).stateAt i hi =
      p.stateAt (k + i) (by rw [p.drop_length] at hi; omega) := by
  have hi' : i ≤ p.steps.length - k := by
    have h1 := p.drop_length k hk
    change i ≤ (p.drop k hk).length at hi
    rw [h1] at hi
    exact hi
  unfold Path.stateAt Path.drop
  by_cases h0 : i = 0
  · subst h0
    simp only [↓reduceDIte, Nat.add_zero]
    unfold Path.stateAt
    rfl
  · have hki : k + i ≠ 0 := by omega
    simp only [h0, hki, ↓reduceDIte, List.getElem_drop]
    have hidx : k + (i - 1) = k + i - 1 := by omega
    simp only [hidx]

/-- Reachability of state `q` from `A.init`. -/
def QuantAutomaton.Reachable (A : QuantAutomaton Sym Q) (q : Q) : Prop :=
  ∃ p : Path A, p.start = A.init ∧ p.finish = q

/-- Unfolding characterization of `QuantAutomaton.Reachable`. -/
theorem QuantAutomaton.reachable_iff (A : QuantAutomaton Sym Q) (q : Q) :
    A.Reachable q ↔ ∃ p : Path A, p.start = A.init ∧ p.finish = q :=
  Iff.rfl

/-- `A.init` is reachable. -/
theorem QuantAutomaton.reachable_init (A : QuantAutomaton Sym Q) : A.Reachable A.init :=
  ⟨Path.nil A A.init, rfl, rfl⟩

/-- Reachability is closed under appending a valid path. -/
theorem QuantAutomaton.Reachable.append {A : QuantAutomaton Sym Q} {q : Q}
    (hq : A.Reachable q) (p : Path A) (hp : p.start = q) : A.Reachable p.finish := by
  rcases hq with ⟨p₀, h0, hf⟩
  exact ⟨p₀.append p (hf.trans hp.symm), by simp [h0], by simp⟩

/-- Extract a finite path of length `n` starting at step `k` of an infinite run `ρ`. -/
def Run.toPath {A : QuantAutomaton Sym Q} {w : ωSequence Sym} (ρ : Run A w) (k n : ℕ) : Path A where
  start := ρ.states k
  steps := List.ofFn fun i : Fin n ↦ (w (k + i.1), ρ.weights (k + i.1), ρ.states (k + i.1 + 1))
  valid := by
    intro i hi
    have hin : i < n := by simpa using hi
    simp only [List.getElem_ofFn]
    by_cases h0 : i = 0
    · subst h0
      simpa using ρ.step k
    · have hsub : k + (i - 1) + 1 = k + i := by omega
      simp only [h0, hsub]
      exact ρ.step (k + i)

/-- Start of `ρ.toPath k n` is `ρ.states k`. -/
@[simp]
theorem Run.toPath_start {A : QuantAutomaton Sym Q} {w : ωSequence Sym} (ρ : Run A w) (k n : ℕ) :
    (ρ.toPath k n).start = ρ.states k := by
  unfold Run.toPath
  rfl

/-- Length of `ρ.toPath k n` is `n`. -/
@[simp]
theorem Run.toPath_length {A : QuantAutomaton Sym Q} {w : ωSequence Sym} (ρ : Run A w) (k n : ℕ) :
    (ρ.toPath k n).length = n := by
  unfold Run.toPath Path.length
  simp

/-- Finish of `ρ.toPath k n` is `ρ.states (k + n)`. -/
@[simp]
theorem Run.toPath_finish {A : QuantAutomaton Sym Q} {w : ωSequence Sym} (ρ : Run A w) (k n : ℕ) :
    (ρ.toPath k n).finish = ρ.states (k + n) := by
  unfold Path.finish Path.stateAt Run.toPath Path.length
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [List.length_ofFn, hn, ↓reduceDIte, List.getElem_ofFn]
    congr 1; omega

/-- Indexing weights of `ρ.toPath k n`. -/
theorem Run.toPath_weights_getElem {A : QuantAutomaton Sym Q} {w : ωSequence Sym} (ρ : Run A w)
    (k n i : ℕ) (hi : i < (ρ.toPath k n).weights.length) :
    (ρ.toPath k n).weights[i]'hi = ρ.weights (k + i) := by
  simp [Path.weights, Run.toPath]

/-- Indexing letters of `(ρ.toPath k n).word`. -/
theorem Run.toPath_word_getElem {A : QuantAutomaton Sym Q} {w : ωSequence Sym} (ρ : Run A w)
    (k n i : ℕ) (hi : i < (ρ.toPath k n).word.length) :
    (ρ.toPath k n).word[i]'hi = w (k + i) := by
  simp [Path.word, Run.toPath]

/-- Helper: list sum of `List.ofFn f` equals `∑ i : Fin n, f i`. -/
private theorem list_sum_ofFn {n : ℕ} (f : Fin n → ℚ) :
    (List.ofFn f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

/-- Total weight of `ρ.toPath k n` equals `∑ i ∈ Finset.range n, ρ.weights (k + i)`. -/
theorem Run.toPath_totalWeight {A : QuantAutomaton Sym Q} {w : ωSequence Sym} (ρ : Run A w)
    (k n : ℕ) :
    (ρ.toPath k n).totalWeight = ∑ i ∈ Finset.range n, ρ.weights (k + i) := by
  unfold Path.totalWeight Path.weights Run.toPath
  rw [List.map_ofFn, list_sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ ρ.weights (k + i)) n

/-- Every state visited by a run is reachable from `A.init`. -/
theorem Run.reachable_state {A : QuantAutomaton Sym Q} {w : ωSequence Sym} (ρ : Run A w) (k : ℕ) :
    A.Reachable (ρ.states k) :=
  ⟨ρ.toPath 0 k, by simp [ρ.init_eq], by simp⟩

/-- Build an infinite run from a stem path (`stem.start = A.init`) and a nonempty cycle
(`cyc.start = stem.finish`, `cyc.finish = cyc.start`, `0 < cyc.length`), reading the ultimately
periodic word `stem.word ++ω periodicWord cyc.word _`. -/
def lassoRun {A : QuantAutomaton Sym Q} (stem cyc : Path A)
    (hinit : stem.start = A.init) (hjoin : stem.finish = cyc.start)
    (hclosed : cyc.finish = cyc.start) (hcyc : 0 < cyc.length) :
    Run A (stem.word ++ω periodicWord cyc.word
      (by intro h; have := cyc.word_length; rw [h] at this; simp at this; omega)) :=
  let L : ℕ := stem.length
  let P : ℕ := cyc.length
  let st : ℕ → Q := fun i ↦
    if hi : i < L then stem.stateAt i (le_of_lt hi)
    else cyc.stateAt ((i - L) % P) (le_of_lt (Nat.mod_lt _ hcyc))
  let wt : ℕ → ℚ := fun i ↦
    if hi : i < L then stem.weights[i]'(by rw [stem.weights_length]; exact hi)
    else cyc.weights[(i - L) % P]'(by rw [cyc.weights_length]; exact Nat.mod_lt _ hcyc)
  { states := ⟨st⟩
    weights := ⟨wt⟩
    init_eq := by
      change st 0 = A.init
      by_cases hL : 0 < L
      · simp only [st, hL, ↓reduceDIte, Path.stateAt_zero, hinit]
      · have hL0 : L = 0 := Nat.eq_zero_of_not_pos hL
        simp only [st, hL, ↓reduceDIte, Nat.zero_sub, Nat.zero_mod, Path.stateAt_zero]
        have hfin : stem.finish = stem.start := by
          unfold Path.finish Path.stateAt
          simp [show stem.length = 0 from hL0]
        rw [← hjoin, hfin, hinit]
    step := by
      intro i
      change (wt i, st (i + 1)) ∈ A.trans (st i) _
      by_cases hi : i < L
      · have hwlen : i < stem.word.length := by rw [stem.word_length]; exact hi
        rw [appendωSequence_get_lt _ _ hwlen]
        have hstep := stem.step_at hi
        simp only [st, wt, hi, ↓reduceDIte]
        by_cases hi1 : i + 1 < L
        · simp only [hi1, ↓reduceDIte]
          exact hstep
        · have heq : i + 1 = L := by omega
          have hnotL : ¬ L < L := lt_irrefl L
          simp only [heq, hnotL, ↓reduceDIte, Nat.sub_self, Nat.zero_mod, Path.stateAt_zero]
          have hstL : stem.stateAt (i + 1) hi = cyc.start := by
            rw [← hjoin, ← stem.stateAt_length]
            congr 1
          rwa [hstL] at hstep
      · push Not at hi
        have hwlen : stem.word.length ≤ i := by rw [stem.word_length]; exact hi
        rw [appendωSequence_get_ge _ _ hwlen, stem.word_length, periodicWord_apply]
        have hnot1 : ¬ i < L := not_lt.2 hi
        have hnot2 : ¬ i + 1 < L := by omega
        simp only [st, wt, hnot1, hnot2, ↓reduceDIte, cyc.word_length]
        set r : ℕ := (i - L) % P
        have hr : r < P := Nat.mod_lt _ hcyc
        have hstep := cyc.step_at hr
        have hi1 : i + 1 - L = (i - L) + 1 := by omega
        have hadd_mod : ((i - L) + 1) % P = (r + 1) % P := by
          dsimp [r]
          rw [Nat.add_mod, Nat.add_mod ((i - L) % P) 1 P, Nat.mod_mod]
        by_cases hr1 : r + 1 < P
        · have hmod : (i + 1 - L) % P = r + 1 := by
            rw [hi1, hadd_mod, Nat.mod_eq_of_lt hr1]
          have hst_eq : cyc.stateAt ((i + 1 - L) % P) (le_of_lt (Nat.mod_lt _ hcyc)) =
              cyc.stateAt (r + 1) hr := by
            congr 1
          rw [hst_eq]
          exact hstep
        · have hreq : r + 1 = P := by omega
          have hmod : (i + 1 - L) % P = 0 := by
            rw [hi1, hadd_mod, hreq, Nat.mod_self]
          have hst_eq : cyc.stateAt ((i + 1 - L) % P) (le_of_lt (Nat.mod_lt _ hcyc)) =
              cyc.start := by
            have h0 : cyc.stateAt ((i + 1 - L) % P) (le_of_lt (Nat.mod_lt _ hcyc)) =
                cyc.stateAt 0 (Nat.zero_le _) := by congr 1
            rw [h0, cyc.stateAt_zero]
          rw [hst_eq]
          have hstP : cyc.stateAt (r + 1) hr = cyc.start := by
            rw [← hclosed, ← cyc.stateAt_length]
            congr 1
          rwa [hstP] at hstep }

/-- Weight of `lassoRun` at index `stem.length + k`. -/
theorem lassoRun_weight_add {A : QuantAutomaton Sym Q} (stem cyc : Path A)
    (hinit : stem.start = A.init) (hjoin : stem.finish = cyc.start)
    (hclosed : cyc.finish = cyc.start) (hcyc : 0 < cyc.length) (k : ℕ) :
    (lassoRun stem cyc hinit hjoin hclosed hcyc).weights (stem.length + k) =
      cyc.weights[k % cyc.length]'(by rw [cyc.weights_length]; exact Nat.mod_lt _ hcyc) := by
  have hnot : ¬ stem.length + k < stem.length := by omega
  change (if hi : stem.length + k < stem.length then _ else _) = _
  simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Weight of `lassoRun` at index `i < stem.length`. -/
theorem lassoRun_weight_lt {A : QuantAutomaton Sym Q} (stem cyc : Path A)
    (hinit : stem.start = A.init) (hjoin : stem.finish = cyc.start)
    (hclosed : cyc.finish = cyc.start) (hcyc : 0 < cyc.length)
    {i : ℕ} (hi : i < stem.length) :
    (lassoRun stem cyc hinit hjoin hclosed hcyc).weights i =
      stem.weights[i]'(by rw [stem.weights_length]; exact hi) := by
  change (if hi' : i < stem.length then _ else _) = _
  simp only [hi, ↓reduceDIte]

/-- The word read by `lassoRun` is ultimately periodic. -/
theorem isUltimatelyPeriodic_lassoWord {A : QuantAutomaton Sym Q} (stem cyc : Path A)
    (hcyc : 0 < cyc.length) :
    IsUltimatelyPeriodic (stem.word ++ω periodicWord cyc.word
      (by intro h; have := cyc.word_length; rw [h] at this; simp at this; omega)) :=
  (isUltimatelyPeriodic_iff _).2 ⟨stem.word, cyc.word,
    by intro h; have := cyc.word_length; rw [h] at this; simp at this; omega, rfl⟩

/-- Periodic repetition of `cyc.weights` has both `valLimInfAvg` and `valLimSupAvg` equal to
`cyc.totalWeight / cyc.length`. -/
theorem lassoRun_valLimAvg [Finite Sym] [Finite Q] [Nonempty Sym]
    {A : QuantAutomaton Sym Q} (stem cyc : Path A)
    (hinit : stem.start = A.init) (hjoin : stem.finish = cyc.start)
    (hclosed : cyc.finish = cyc.start) (hcyc : 0 < cyc.length) :
    valLimInfAvg (lassoRun stem cyc hinit hjoin hclosed hcyc).weights =
      (cyc.totalWeight : ℝ) / (cyc.length : ℝ) ∧
    valLimSupAvg (lassoRun stem cyc hinit hjoin hclosed hcyc).weights =
      (cyc.totalWeight : ℝ) / (cyc.length : ℝ) := by
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  set ρ := lassoRun stem cyc hinit hjoin hclosed hcyc
  have hb := ρ.weight_bounds
  rw [← valLimInfAvg_drop (fun i ↦ (hb i).1) (fun i ↦ (hb i).2) stem.length,
      ← valLimSupAvg_drop (fun i ↦ (hb i).1) (fun i ↦ (hb i).2) stem.length]
  set y : ωSequence ℚ := ρ.weights.drop stem.length
  set P : ℕ := cyc.length
  set μ : ℝ := (cyc.totalWeight : ℝ) / (P : ℝ)
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 hcyc
  have hy_get : ∀ k, y k =
      cyc.weights[k % P]'(by rw [cyc.weights_length]; exact Nat.mod_lt _ hcyc) := fun k ↦ by
    change ρ.weights (k + stem.length) = _
    rw [Nat.add_comm]
    exact lassoRun_weight_add stem cyc hinit hjoin hclosed hcyc k
  have hblock : ∀ m : ℕ, ∑ j ∈ Finset.range P, (y (m * P + j) : ℝ) = (cyc.totalWeight : ℝ) := by
    intro m
    have hsum_eq : ∑ j ∈ Finset.range P, (y (m * P + j) : ℝ) =
        ∑ j : Fin P, (cyc.weights[j.1]'(by rw [cyc.weights_length]; exact j.2) : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (y (m * P + j) : ℝ)) P]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hy_get (m * P + j.1)]
      have hmod : (m * P + j.1) % P = j.1 := by
        rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.2]
      congr 2
    rw [hsum_eq]
    have hlist : ∀ l : List ℚ,
        (l.sum : ℝ) = ∑ j : Fin l.length, (l[j.1] : ℝ) := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.sum_cons, Rat.cast_add, Fin.sum_univ_succ, List.length_cons, ih]
        rfl
    have hcast : (cyc.totalWeight : ℝ) = (cyc.weights.sum : ℝ) := rfl
    rw [hcast, hlist cyc.weights]
    have hlen : cyc.weights.length = P := cyc.weights_length
    exact Finset.sum_equiv (finCongr hlen.symm) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  have hsum_mul : ∀ m : ℕ,
      ∑ i ∈ Finset.range (m * P), (y i : ℝ) = (m : ℝ) * (cyc.totalWeight : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hsplit : (k + 1) * P = k * P + P := by ring
      rw [hsplit, Finset.sum_range_add, ih, hblock k]
      push_cast
      ring
  let B : ℝ := max |(A.minWeight : ℝ)| |(A.maxWeight : ℝ)|
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (le_max_left _ _)
  have hyB : ∀ i, |(y i : ℝ)| ≤ B := fun i ↦ by
    rw [abs_le]
    have hi := hb (i + stem.length)
    exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) hi.1),
      le_trans hi.2 (le_trans (le_abs_self _) (le_max_right _ _))⟩
  have hμB : |μ| ≤ B := by
    have h1 := hblock 0
    have hsum_le : |(cyc.totalWeight : ℝ)| ≤ (P : ℝ) * B := by
      rw [← h1]
      calc |∑ j ∈ Finset.range P, (y (0 * P + j) : ℝ)|
          ≤ ∑ j ∈ Finset.range P, |(y (0 * P + j) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range P, B := Finset.sum_le_sum fun j _ ↦ hyB _
        _ = (P : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
    dsimp [μ]
    rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0]
    linarith
  have hconv : Tendsto (prefixAvg y) atTop (nhds μ) := by
    have hbound : ∀ n ≥ 1, |prefixAvg y n - μ| ≤ (2 * (P : ℝ) * B) / (n : ℝ) := by
      intro n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      set q' : ℕ := n / P
      set r' : ℕ := n % P
      have hqr : n = q' * P + r' := by
        dsimp [q', r']
        linarith [Nat.div_add_mod n P, Nat.mul_comm P (n / P)]
      have hr' : r' < P := Nat.mod_lt n hcyc
      have hsum_n : ∑ i ∈ Finset.range n, (y i : ℝ) =
          (q' : ℝ) * (cyc.totalWeight : ℝ) + ∑ j ∈ Finset.range r', (y (q' * P + j) : ℝ) := by
        conv_lhs => rw [hqr]
        rw [Finset.sum_range_add, hsum_mul q']
      have hrem : |∑ j ∈ Finset.range r', (y (q' * P + j) : ℝ)| ≤ (P : ℝ) * B := by
        calc |∑ j ∈ Finset.range r', (y (q' * P + j) : ℝ)|
            ≤ ∑ j ∈ Finset.range r', |(y (q' * P + j) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range r', B := Finset.sum_le_sum fun j _ ↦ hyB _
          _ = (r' : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (P : ℝ) * B :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hr') hB0
      have hdiff : prefixAvg y n - μ =
          ((∑ j ∈ Finset.range r', (y (q' * P + j) : ℝ)) - (r' : ℝ) * μ) / (n : ℝ) := by
        rw [prefixAvg_eq, hsum_n]
        have hn_eq : (n : ℝ) = (q' : ℝ) * (P : ℝ) + (r' : ℝ) := by exact_mod_cast hqr
        have hP' : (P : ℝ) ≠ 0 := ne_of_gt hP0
        have hn' : (n : ℝ) ≠ 0 := ne_of_gt hn0
        dsimp [μ]
        rw [hn_eq] at hn' ⊢
        field_simp
        ring
      rw [hdiff, abs_div, abs_of_pos hn0]
      gcongr
      have hrμ : |(r' : ℝ) * μ| ≤ (P : ℝ) * B := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r')]
        exact mul_le_mul (by exact_mod_cast le_of_lt hr') hμB (abs_nonneg μ) (le_of_lt hP0)
      calc |(∑ j ∈ Finset.range r', (y (q' * P + j) : ℝ)) - (r' : ℝ) * μ|
          ≤ |∑ j ∈ Finset.range r', (y (q' * P + j) : ℝ)| + |(r' : ℝ) * μ| := abs_sub _ _
        _ ≤ (P : ℝ) * B + (P : ℝ) * B := add_le_add hrem hrμ
        _ = 2 * (P : ℝ) * B := by ring
    have hzero : Tendsto (fun n : ℕ ↦ (2 * (P : ℝ) * B) / (n : ℝ)) atTop (nhds 0) := by
      have h1 := (tendsto_const_nhds (x := 2 * (P : ℝ) * B)).mul tendsto_one_div_atTop_nhds_zero_nat
      have heq : (fun n : ℕ ↦ 2 * (P : ℝ) * B * (1 / (n : ℝ))) =
          fun n : ℕ ↦ (2 * (P : ℝ) * B) / (n : ℝ) := by
        ext n; rw [mul_one_div]
      rw [heq, mul_zero] at h1
      exact h1
    have hsub0 : Tendsto (fun n : ℕ ↦ prefixAvg y n - μ) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hzero.neg) hzero ?_ ?_
      · exact eventually_atTop.2 ⟨1, fun n hn ↦ (abs_le.1 (hbound n hn)).1⟩
      · exact eventually_atTop.2 ⟨1, fun n hn ↦ (abs_le.1 (hbound n hn)).2⟩
    simpa using hsub0.add_const μ
  rw [valLimInfAvg_eq, valLimSupAvg_eq]
  exact ⟨hconv.liminf_eq, hconv.limsup_eq⟩

end Paths

/-! ### Finite-Range Basic Value Functions (`Inf`, `Sup`, `LimInf`, `LimSup`) -/

section BasicTopValue

/-- Any sequence taking values in a finite set `S : Finset ℚ` has `valInf x ∈ S`. -/
theorem valInf_mem_finset {S : Finset ℚ} {x : ωSequence ℚ} (hx : ∀ n, x n ∈ S) :
    ∃ r ∈ S, valInf x = (r : ℝ) := by
  classical
  let T : Finset ℚ := S.filter fun r ↦ ∃ n, x n = r
  have hTne : T.Nonempty := ⟨x 0, Finset.mem_filter.2 ⟨hx 0, 0, rfl⟩⟩
  let r : ℚ := T.min' hTne
  have hrT : r ∈ T := Finset.min'_mem T hTne
  rcases Finset.mem_filter.1 hrT with ⟨hrS, n₀, hn₀⟩
  refine ⟨r, hrS, le_antisymm ?_ ?_⟩
  · have hle : valInf x ≤ (x n₀ : ℝ) :=
      valInf_le_get (m := (r : ℝ)) (fun n ↦ by
        have hmem : x n ∈ T := Finset.mem_filter.2 ⟨hx n, n, rfl⟩
        exact_mod_cast Finset.min'_le T (x n) hmem) n₀
    rwa [hn₀] at hle
  · refine le_valInf fun n ↦ ?_
    have hmem : x n ∈ T := Finset.mem_filter.2 ⟨hx n, n, rfl⟩
    exact_mod_cast Finset.min'_le T (x n) hmem

/-- Any sequence taking values in a finite set `S : Finset ℚ` has `valSup x ∈ S`. -/
theorem valSup_mem_finset {S : Finset ℚ} {x : ωSequence ℚ} (hx : ∀ n, x n ∈ S) :
    ∃ r ∈ S, valSup x = (r : ℝ) := by
  classical
  let T : Finset ℚ := S.filter fun r ↦ ∃ n, x n = r
  have hTne : T.Nonempty := ⟨x 0, Finset.mem_filter.2 ⟨hx 0, 0, rfl⟩⟩
  let r : ℚ := T.max' hTne
  have hrT : r ∈ T := Finset.max'_mem T hTne
  rcases Finset.mem_filter.1 hrT with ⟨hrS, n₀, hn₀⟩
  refine ⟨r, hrS, le_antisymm ?_ ?_⟩
  · refine valSup_le fun n ↦ ?_
    have hmem : x n ∈ T := Finset.mem_filter.2 ⟨hx n, n, rfl⟩
    exact_mod_cast Finset.le_max' T (x n) hmem
  · have hle : (x n₀ : ℝ) ≤ valSup x :=
      get_le_valSup (M := (r : ℝ)) (fun n ↦ by
        have hmem : x n ∈ T := Finset.mem_filter.2 ⟨hx n, n, rfl⟩
        exact_mod_cast Finset.le_max' T (x n) hmem) n₀
    rwa [hn₀] at hle

/-- Any sequence taking values in a finite set `S : Finset ℚ` has `valLimInf x ∈ S`, attained
infinitely often while eventually bounding `x n` from below. -/
theorem valLimInf_mem_finset {S : Finset ℚ} {x : ωSequence ℚ} (hx : ∀ n, x n ∈ S) :
    ∃ r ∈ S, valLimInf x = (r : ℝ) ∧ (∃ᶠ n in atTop, x n = r) ∧
      (∀ᶠ n in atTop, r ≤ x n) := by
  classical
  let I : Finset ℚ := S.filter fun r ↦ ∃ᶠ n in atTop, x n = r
  have hIne : I.Nonempty := by
    by_contra hI
    rw [Finset.not_nonempty_iff_eq_empty] at hI
    have hfin : ∀ r ∈ S, ∃ N, ∀ n ≥ N, x n ≠ r := fun r hr ↦ by
      have hnot : r ∉ I := by rw [hI]; exact Finset.notMem_empty r
      have hnf : ¬ ∃ᶠ n in atTop, x n = r := fun hf ↦ hnot (Finset.mem_filter.2 ⟨hr, hf⟩)
      rw [Filter.not_frequently] at hnf
      exact eventually_atTop.1 hnf
    let Nmax : ℕ := S.sup fun r ↦ if hr : r ∈ S then (hfin r hr).choose else 0
    have hcontra := hx Nmax
    have hle : (if hr : x Nmax ∈ S then (hfin (x Nmax) hr).choose else 0) ≤ Nmax :=
      Finset.le_sup (f := fun r ↦ if hr : r ∈ S then (hfin r hr).choose else 0) hcontra
    simp only [hcontra, ↓reduceDIte] at hle
    exact (hfin (x Nmax) hcontra).choose_spec Nmax hle rfl
  let r : ℚ := I.min' hIne
  have hrI : r ∈ I := Finset.min'_mem I hIne
  rcases Finset.mem_filter.1 hrI with ⟨hrS, hfreq⟩
  have hSmin : S.Nonempty := ⟨r, hrS⟩
  have hev : ∀ᶠ n in atTop, r ≤ x n := by
    let notI : Finset ℚ := S.filter fun q ↦ q ∉ I
    have hfin : ∀ q ∈ notI, ∃ N, ∀ n ≥ N, x n ≠ q := fun q hq ↦ by
      have hq' := Finset.mem_filter.1 hq
      have hnf : ¬ ∃ᶠ n in atTop, x n = q := fun hf ↦ hq'.2 (Finset.mem_filter.2 ⟨hq'.1, hf⟩)
      rw [Filter.not_frequently] at hnf
      exact eventually_atTop.1 hnf
    let Nmax : ℕ := notI.sup fun q ↦ if hq : q ∈ notI then (hfin q hq).choose else 0
    refine eventually_atTop.2 ⟨Nmax, fun n hn ↦ ?_⟩
    by_cases hmem : x n ∈ I
    · exact Finset.min'_le I (x n) hmem
    · exfalso
      have hni : x n ∈ notI := Finset.mem_filter.2 ⟨hx n, hmem⟩
      have hle : (if hq : x n ∈ notI then (hfin (x n) hq).choose else 0) ≤ Nmax :=
        Finset.le_sup (f := fun q ↦ if hq : q ∈ notI then (hfin q hq).choose else 0) hni
      simp only [hni, ↓reduceDIte] at hle
      exact (hfin (x n) hni).choose_spec n (le_trans hle hn) rfl
  have hb := isBoundedUnder_of_bounds (f := fun n ↦ (x n : ℝ))
    (m := (S.min' hSmin : ℝ)) (M := (S.max' hSmin : ℝ))
    (fun n ↦ by exact_mod_cast Finset.min'_le S (x n) (hx n))
    (fun n ↦ by exact_mod_cast Finset.le_max' S (x n) (hx n))
  refine ⟨r, hrS, le_antisymm ?_ ?_, hfreq, hev⟩
  · rw [valLimInf_eq]
    exact Filter.liminf_le_of_frequently_le (hfreq.mono fun n hn ↦ by rw [hn]) hb.2
  · rw [valLimInf_eq]
    exact Filter.le_liminf_of_le hb.1.isCoboundedUnder_ge
      (hev.mono fun n hn ↦ by exact_mod_cast hn)

/-- Any sequence taking values in a finite set `S : Finset ℚ` has `valLimSup x ∈ S`, attained
infinitely often while eventually bounding `x n` from above. -/
theorem valLimSup_mem_finset {S : Finset ℚ} {x : ωSequence ℚ} (hx : ∀ n, x n ∈ S) :
    ∃ r ∈ S, valLimSup x = (r : ℝ) ∧ (∃ᶠ n in atTop, x n = r) ∧
      (∀ᶠ n in atTop, x n ≤ r) := by
  classical
  let Sneg : Finset ℚ := S.image (-·)
  have hxneg : ∀ n, (x.map (-·)) n ∈ Sneg := fun n ↦
    Finset.mem_image.2 ⟨x n, hx n, rfl⟩
  obtain ⟨r', hr'S, hlim, hfreq, hev⟩ := valLimInf_mem_finset hxneg
  rcases Finset.mem_image.1 hr'S with ⟨r, hrS, rfl⟩
  have hSmin : S.Nonempty := ⟨r, hrS⟩
  have hneg := valLimInf_neg (x := x)
    (m := (S.min' hSmin : ℝ)) (M := (S.max' hSmin : ℝ))
    (fun n ↦ by exact_mod_cast Finset.min'_le S (x n) (hx n))
    (fun n ↦ by exact_mod_cast Finset.le_max' S (x n) (hx n))
  refine ⟨r, hrS, ?_, ?_, ?_⟩
  · have : (-(r : ℝ)) = -valLimSup x := by
      rw [← hneg, hlim]
      simp
    linarith
  · exact hfreq.mono fun n hn ↦ neg_inj.1 hn
  · exact hev.mono fun n hn ↦ neg_le_neg_iff.1 hn

/-- Generic attainment of `A.val f w` when `f` takes values in `A.weightSet`. -/
theorem exists_run_val_of_mem_weightSet [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    (hf : ∀ (w : ωSequence Sym) (ρ : Run A w), ∃ r ∈ A.weightSet, f ρ.weights = (r : ℝ))
    (w : ωSequence Sym) :
    ∃ r ∈ A.weightSet, A.val f w = (r : ℝ) ∧ ∃ ρ : Run A w, f ρ.weights = (r : ℝ) := by
  classical
  let T : Finset ℚ := A.weightSet.filter fun r ↦ ∃ ρ : Run A w, f ρ.weights = (r : ℝ)
  obtain ⟨ρ₀⟩ := A.nonempty_run w
  obtain ⟨r₀, hr₀S, hr₀⟩ := hf w ρ₀
  have hTne : T.Nonempty := ⟨r₀, Finset.mem_filter.2 ⟨hr₀S, ρ₀, hr₀⟩⟩
  let r : ℚ := T.max' hTne
  rcases Finset.mem_filter.1 (Finset.max'_mem T hTne) with ⟨hrS, ρ, hρ⟩
  refine ⟨r, hrS, le_antisymm ?_ ?_, ρ, hρ⟩
  · refine A.val_le_of_forall_run fun ρ' ↦ ?_
    obtain ⟨r', hr'S, hr'⟩ := hf w ρ'
    rw [hr']
    exact_mod_cast Finset.le_max' T r' (Finset.mem_filter.2 ⟨hr'S, ρ', hr'⟩)
  · have hb : ValBoundedOn A f A.minWeight A.maxWeight :=
      (valBoundedOn_iff A f A.minWeight A.maxWeight).2 fun w' ρ' ↦ by
        obtain ⟨r', hr'S, hr'⟩ := hf w' ρ'
        rw [hr']
        exact ⟨by exact_mod_cast A.minWeight_le_of_mem hr'S,
          by exact_mod_cast A.le_maxWeight_of_mem hr'S⟩
    rw [← hρ]
    exact A.le_val_of_run hb ρ

/-- For any value function taking values in `A.weightSet`, `A.topVal f` and `A.botVal f` are
attained and belong to `A.weightSet`. -/
theorem exists_topVal_botVal_of_mem_weightSet [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    (hf : ∀ (w : ωSequence Sym) (ρ : Run A w), ∃ r ∈ A.weightSet, f ρ.weights = (r : ℝ)) :
    (∃ r ∈ A.weightSet, A.topVal f = (r : ℝ) ∧ ∃ w, A.val f w = (r : ℝ)) ∧
    (∃ r ∈ A.weightSet, A.botVal f = (r : ℝ) ∧ ∃ w, A.val f w = (r : ℝ)) := by
  classical
  let T : Finset ℚ := A.weightSet.filter fun r ↦ ∃ w : ωSequence Sym, A.val f w = (r : ℝ)
  let w₀ : ωSequence Sym := ωSequence.const (Classical.arbitrary Sym)
  obtain ⟨r₀, hr₀S, hr₀, _⟩ := exists_run_val_of_mem_weightSet A hf w₀
  have hTne : T.Nonempty := ⟨r₀, Finset.mem_filter.2 ⟨hr₀S, w₀, hr₀⟩⟩
  have hb : ValBoundedOn A f A.minWeight A.maxWeight :=
    (valBoundedOn_iff A f A.minWeight A.maxWeight).2 fun w' ρ' ↦ by
      obtain ⟨r', hr'S, hr'⟩ := hf w' ρ'
      rw [hr']
      exact ⟨by exact_mod_cast A.minWeight_le_of_mem hr'S,
        by exact_mod_cast A.le_maxWeight_of_mem hr'S⟩
  constructor
  · let r : ℚ := T.max' hTne
    rcases Finset.mem_filter.1 (Finset.max'_mem T hTne) with ⟨hrS, w, hw⟩
    refine ⟨r, hrS, le_antisymm ?_ ?_, w, hw⟩
    · rw [A.topVal_eq_sSup]
      refine csSup_le ⟨A.val f w₀, w₀, rfl⟩ ?_
      rintro y ⟨w', rfl⟩
      obtain ⟨r', hr'S, hr', _⟩ := exists_run_val_of_mem_weightSet A hf w'
      rw [hr']
      exact_mod_cast Finset.le_max' T r' (Finset.mem_filter.2 ⟨hr'S, w', hr'⟩)
    · rw [← hw]
      exact (A.botVal_le_val_le_topVal hb w).2
  · let r : ℚ := T.min' hTne
    rcases Finset.mem_filter.1 (Finset.min'_mem T hTne) with ⟨hrS, w, hw⟩
    refine ⟨r, hrS, le_antisymm ?_ ?_, w, hw⟩
    · rw [← hw]
      exact (A.botVal_le_val_le_topVal hb w).1
    · rw [A.botVal_eq_sInf]
      refine le_csInf ⟨A.val f w₀, w₀, rfl⟩ ?_
      rintro y ⟨w', rfl⟩
      obtain ⟨r', hr'S, hr', _⟩ := exists_run_val_of_mem_weightSet A hf w'
      rw [hr']
      exact_mod_cast Finset.min'_le T r' (Finset.mem_filter.2 ⟨hr'S, w', hr'⟩)

/-- Ultimately periodic top-value witness for `valInf` (`main.tex:249`). -/
theorem exists_ultimatelyPeriodic_topVal_valInf [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) :
    ∃ w : ωSequence Sym, IsUltimatelyPeriodic w ∧ A.val valInf w = A.topVal valInf := by
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  have hf : ∀ (w : ωSequence Sym) (ρ : Run A w), ∃ r ∈ A.weightSet, valInf ρ.weights = (r : ℝ) :=
    fun _ ρ ↦ valInf_mem_finset (fun i ↦ ρ.weight_mem_weightSet i)
  obtain ⟨⟨r, _, htop, w₀, hw₀⟩, _⟩ := exists_topVal_botVal_of_mem_weightSet A hf
  obtain ⟨r', _, hr'eq, ρ, hρ⟩ := exists_run_val_of_mem_weightSet A hf w₀
  have hge : ∀ i, (r : ℝ) ≤ (ρ.weights i : ℝ) := fun i ↦ by
    have := valInf_le_get (fun n ↦ (ρ.weight_bounds n).1) i
    linarith
  obtain ⟨i, j, hij, hst⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card Q + 1) ↦ ρ.states k.1) (by simp)
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hst.symm (by omega)
  let stem := ρ.toPath 0 i.1
  let cyc := ρ.toPath i.1 (j.1 - i.1)
  have hinit : stem.start = A.init := by simp [stem, ρ.init_eq]
  have hjoin : stem.finish = cyc.start := by simp [stem, cyc]
  have hclosed : cyc.finish = cyc.start := by
    simp only [cyc, Run.toPath_finish, Run.toPath_start, Nat.add_sub_of_le (le_of_lt hlt)]
    exact hst.symm
  have hcyc : 0 < cyc.length := by simp [cyc]; omega
  let ρL := lassoRun stem cyc hinit hjoin hclosed hcyc
  refine ⟨_, isUltimatelyPeriodic_lassoWord stem cyc hcyc, le_antisymm ?_ ?_⟩
  · exact (A.botVal_le_val_le_topVal (valBoundedOn_six A).1 _).2
  · rw [htop]
    refine le_trans ?_ (A.le_val_of_run (valBoundedOn_six A).1 ρL)
    refine le_valInf fun k ↦ ?_
    by_cases hk : k < stem.length
    · rw [lassoRun_weight_lt stem cyc hinit hjoin hclosed hcyc hk]
      rw [Run.toPath_weights_getElem ρ 0 i.1 k, Nat.zero_add]
      exact hge k
    · push Not at hk
      have hk_eq : k = stem.length + (k - stem.length) := (Nat.add_sub_of_le hk).symm
      rw [hk_eq, lassoRun_weight_add stem cyc hinit hjoin hclosed hcyc (k - stem.length)]
      rw [Run.toPath_weights_getElem ρ i.1 (j.1 - i.1)]
      exact hge _

/-- Ultimately periodic top-value witness for `valSup` (`main.tex:249`). -/
theorem exists_ultimatelyPeriodic_topVal_valSup [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) :
    ∃ w : ωSequence Sym, IsUltimatelyPeriodic w ∧ A.val valSup w = A.topVal valSup := by
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  have hf : ∀ (w : ωSequence Sym) (ρ : Run A w), ∃ r ∈ A.weightSet, valSup ρ.weights = (r : ℝ) :=
    fun _ ρ ↦ valSup_mem_finset (fun i ↦ ρ.weight_mem_weightSet i)
  obtain ⟨⟨r, _, htop, w₀, hw₀⟩, _⟩ := exists_topVal_botVal_of_mem_weightSet A hf
  obtain ⟨r', _, hr'eq, ρ, hρ⟩ := exists_run_val_of_mem_weightSet A hf w₀
  have hk₀ : ∃ k₀, (ρ.weights k₀ : ℝ) = (r : ℝ) := by
    by_contra hno
    push Not at hno
    let below : Finset ℚ := A.weightSet.filter fun x : ℚ ↦ (x : ℝ) < (r : ℝ)
    have hlt_all : ∀ k, (ρ.weights k : ℝ) < (r : ℝ) := fun k ↦
      lt_of_le_of_ne (by
        have := get_le_valSup (fun n ↦ (ρ.weight_bounds n).2) k; linarith) (hno k)
    have hne : below.Nonempty :=
      ⟨ρ.weights 0, Finset.mem_filter.2 ⟨ρ.weight_mem_weightSet 0, hlt_all 0⟩⟩
    let m : ℚ := below.max' hne
    have hm_lt : (m : ℝ) < (r : ℝ) := (Finset.mem_filter.1 (Finset.max'_mem below hne)).2
    have hle : valSup ρ.weights ≤ (m : ℝ) := valSup_le fun k ↦ by
      exact_mod_cast Finset.le_max' below (ρ.weights k)
        (Finset.mem_filter.2 ⟨ρ.weight_mem_weightSet k, hlt_all k⟩)
    linarith
  rcases hk₀ with ⟨k₀, hk₀_eq⟩
  obtain ⟨i, j, hij, hst⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (Fintype.card Q + 1) ↦ ρ.states (k₀ + 1 + t.1)) (by simp)
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hst.symm (by omega)
  let stem := ρ.toPath 0 (k₀ + 1 + i.1)
  let cyc := ρ.toPath (k₀ + 1 + i.1) (j.1 - i.1)
  have hinit : stem.start = A.init := by simp [stem, ρ.init_eq]
  have hjoin : stem.finish = cyc.start := by simp [stem, cyc]
  have hclosed : cyc.finish = cyc.start := by
    simp only [cyc, Run.toPath_finish, Run.toPath_start]
    have hij_eq : k₀ + 1 + i.1 + (j.1 - i.1) = k₀ + 1 + j.1 := by omega
    rw [hij_eq]
    exact hst.symm
  have hcyc : 0 < cyc.length := by simp [cyc]; omega
  let ρL := lassoRun stem cyc hinit hjoin hclosed hcyc
  refine ⟨_, isUltimatelyPeriodic_lassoWord stem cyc hcyc, le_antisymm ?_ ?_⟩
  · exact (A.botVal_le_val_le_topVal (valBoundedOn_six A).2.1 _).2
  · rw [htop]
    refine le_trans ?_ (A.le_val_of_run (valBoundedOn_six A).2.1 ρL)
    have hk₀_lt : k₀ < stem.length := by simp [stem]; omega
    have hwt : ρL.weights k₀ = ρ.weights k₀ := by
      rw [lassoRun_weight_lt stem cyc hinit hjoin hclosed hcyc hk₀_lt]
      rw [Run.toPath_weights_getElem ρ 0 (k₀ + 1 + i.1) k₀, Nat.zero_add]
    have hle := get_le_valSup (fun n ↦ (ρL.weight_bounds n).2) k₀
    rw [hwt, hk₀_eq] at hle
    exact hle

/-- Explicit lasso witnessing `A.topVal valLimInf` whose cycle weights are all
`≥ A.topVal valLimInf`. -/
theorem exists_lasso_topVal_valLimInf [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) :
    ∃ (stem cyc : Path A) (_ : stem.start = A.init) (_ : stem.finish = cyc.start)
      (_ : cyc.finish = cyc.start) (_ : 0 < cyc.length),
      ∀ idx (hidx : idx < cyc.weights.length),
        A.topVal valLimInf ≤ (cyc.weights[idx]'hidx : ℝ) := by
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  have hf : ∀ (w : ωSequence Sym) (ρ : Run A w),
      ∃ r ∈ A.weightSet, valLimInf ρ.weights = (r : ℝ) := fun _ ρ ↦ by
    obtain ⟨r, hr, heq, _, _⟩ := valLimInf_mem_finset (fun i ↦ ρ.weight_mem_weightSet i)
    exact ⟨r, hr, heq⟩
  obtain ⟨⟨r, _, htop, w₀, hw₀⟩, _⟩ := exists_topVal_botVal_of_mem_weightSet A hf
  obtain ⟨r', _, hr'eq, ρ, hρ⟩ := exists_run_val_of_mem_weightSet A hf w₀
  obtain ⟨r'', _, hr''eq, _, hev⟩ := valLimInf_mem_finset (fun i ↦ ρ.weight_mem_weightSet i)
  have hrr : (r'' : ℝ) = A.topVal valLimInf := by linarith
  rcases eventually_atTop.1 hev with ⟨N, hN⟩
  obtain ⟨i, j, hij, hst⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (Fintype.card Q + 1) ↦ ρ.states (N + t.1)) (by simp)
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hst.symm (by omega)
  let stem := ρ.toPath 0 (N + i.1)
  let cyc := ρ.toPath (N + i.1) (j.1 - i.1)
  have hinit : stem.start = A.init := by simp [stem, ρ.init_eq]
  have hjoin : stem.finish = cyc.start := by simp [stem, cyc]
  have hclosed : cyc.finish = cyc.start := by
    simp only [cyc, Run.toPath_finish, Run.toPath_start]
    have hij_eq : N + i.1 + (j.1 - i.1) = N + j.1 := by omega
    rw [hij_eq]
    exact hst.symm
  have hcyc : 0 < cyc.length := by simp [cyc]; omega
  refine ⟨stem, cyc, hinit, hjoin, hclosed, hcyc, fun idx hidx ↦ ?_⟩
  rw [Run.toPath_weights_getElem ρ (N + i.1) (j.1 - i.1) idx hidx, ← hrr]
  exact_mod_cast hN (N + i.1 + idx) (by omega)

/-- Ultimately periodic top-value witness for `valLimInf` (`main.tex:249`). -/
theorem exists_ultimatelyPeriodic_topVal_valLimInf [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) :
    ∃ w : ωSequence Sym, IsUltimatelyPeriodic w ∧ A.val valLimInf w = A.topVal valLimInf := by
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  obtain ⟨stem, cyc, hinit, hjoin, hclosed, hcyc, hall⟩ := exists_lasso_topVal_valLimInf A
  let ρL := lassoRun stem cyc hinit hjoin hclosed hcyc
  refine ⟨_, isUltimatelyPeriodic_lassoWord stem cyc hcyc, le_antisymm ?_ ?_⟩
  · exact (A.botVal_le_val_le_topVal (valBoundedOn_six A).2.2.1 _).2
  · refine le_trans ?_ (A.le_val_of_run (valBoundedOn_six A).2.2.1 ρL)
    rw [valLimInf_eq]
    have hb := isBoundedUnder_of_bounds (f := fun n ↦ (ρL.weights n : ℝ))
      (fun n ↦ (ρL.weight_bounds n).1) (fun n ↦ (ρL.weight_bounds n).2)
    refine Filter.le_liminf_of_le hb.1.isCoboundedUnder_ge (eventually_atTop.2 ⟨stem.length, ?_⟩)
    intro n hn
    have hne : n = stem.length + (n - stem.length) := (Nat.add_sub_of_le hn).symm
    rw [hne, lassoRun_weight_add stem cyc hinit hjoin hclosed hcyc (n - stem.length)]
    exact hall ((n - stem.length) % cyc.length)
      (by rw [cyc.weights_length]; exact Nat.mod_lt _ hcyc)

/-- Explicit lasso witnessing `A.topVal valLimSup` whose cycle contains a transition of weight
`A.topVal valLimSup`. -/
theorem exists_lasso_topVal_valLimSup [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) :
    ∃ (stem cyc : Path A) (_ : stem.start = A.init) (_ : stem.finish = cyc.start)
      (_ : cyc.finish = cyc.start) (_ : 0 < cyc.length),
      ∃ idx, ∃ hidx : idx < cyc.weights.length,
        (cyc.weights[idx]'hidx : ℝ) = A.topVal valLimSup := by
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  have hf : ∀ (w : ωSequence Sym) (ρ : Run A w),
      ∃ r ∈ A.weightSet, valLimSup ρ.weights = (r : ℝ) := fun _ ρ ↦ by
    obtain ⟨r, hr, heq, _, _⟩ := valLimSup_mem_finset (fun i ↦ ρ.weight_mem_weightSet i)
    exact ⟨r, hr, heq⟩
  obtain ⟨⟨r, _, htop, w₀, hw₀⟩, _⟩ := exists_topVal_botVal_of_mem_weightSet A hf
  obtain ⟨r', _, hr'eq, ρ, hρ⟩ := exists_run_val_of_mem_weightSet A hf w₀
  obtain ⟨r'', _, hr''eq, hfreq, _⟩ := valLimSup_mem_finset (fun i ↦ ρ.weight_mem_weightSet i)
  have hrr : (r'' : ℝ) = A.topVal valLimSup := by linarith
  have hnext : ∀ m : ℕ, ∃ k ≥ m, ρ.weights k = r'' := fun m ↦ Filter.frequently_atTop.1 hfreq m
  let idxSeq : ℕ → ℕ := Nat.rec (hnext 0).choose (fun _ prev ↦ (hnext (prev + 1)).choose)
  have hidx_wt : ∀ t, ρ.weights (idxSeq t) = r'' := fun t ↦ by
    cases t with
    | zero => exact (hnext 0).choose_spec.2
    | succ k => exact (hnext (idxSeq k + 1)).choose_spec.2
  have hidx_mono : StrictMono idxSeq := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hnext (idxSeq k + 1)).choose_spec.1
  obtain ⟨i, j, hij, hst⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (Fintype.card Q + 1) ↦ ρ.states (idxSeq t.1)) (by simp)
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hst.symm (by omega)
  have hk_lt : idxSeq i.1 < idxSeq j.1 := hidx_mono hlt
  let stem := ρ.toPath 0 (idxSeq i.1)
  let cyc := ρ.toPath (idxSeq i.1) (idxSeq j.1 - idxSeq i.1)
  have hinit : stem.start = A.init := by simp [stem, ρ.init_eq]
  have hjoin : stem.finish = cyc.start := by simp [stem, cyc]
  have hclosed : cyc.finish = cyc.start := by
    simp only [cyc, Run.toPath_finish, Run.toPath_start, Nat.add_sub_of_le (le_of_lt hk_lt)]
    exact hst.symm
  have hcyc : 0 < cyc.length := by simp [cyc]; omega
  refine ⟨stem, cyc, hinit, hjoin, hclosed, hcyc, 0, by rw [cyc.weights_length]; exact hcyc, ?_⟩
  rw [Run.toPath_weights_getElem ρ (idxSeq i.1) (idxSeq j.1 - idxSeq i.1) 0,
    Nat.add_zero, hidx_wt i.1, hrr]

/-- Ultimately periodic top-value witness for `valLimSup` (`main.tex:249`). -/
theorem exists_ultimatelyPeriodic_topVal_valLimSup [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) :
    ∃ w : ωSequence Sym, IsUltimatelyPeriodic w ∧ A.val valLimSup w = A.topVal valLimSup := by
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  obtain ⟨stem, cyc, hinit, hjoin, hclosed, hcyc, idx, hidx, hwt⟩ := exists_lasso_topVal_valLimSup A
  let ρL := lassoRun stem cyc hinit hjoin hclosed hcyc
  refine ⟨_, isUltimatelyPeriodic_lassoWord stem cyc hcyc, le_antisymm ?_ ?_⟩
  · exact (A.botVal_le_val_le_topVal (valBoundedOn_six A).2.2.2.1 _).2
  · refine le_trans ?_ (A.le_val_of_run (valBoundedOn_six A).2.2.2.1 ρL)
    rw [valLimSup_eq]
    have hb := isBoundedUnder_of_bounds (f := fun n ↦ (ρL.weights n : ℝ))
      (fun n ↦ (ρL.weight_bounds n).1) (fun n ↦ (ρL.weight_bounds n).2)
    have hfreq : ∃ᶠ n in atTop, A.topVal valLimSup ≤ (ρL.weights n : ℝ) := by
      rw [Filter.frequently_atTop]
      intro M
      refine ⟨stem.length + (M * cyc.length + idx), ?_, ?_⟩
      · have h1 : M ≤ M * cyc.length := Nat.le_mul_of_pos_right M hcyc
        omega
      · rw [lassoRun_weight_add stem cyc hinit hjoin hclosed hcyc (M * cyc.length + idx)]
        have hidx_lt : idx < cyc.length := by rwa [cyc.weights_length] at hidx
        have hmod : (M * cyc.length + idx) % cyc.length = idx := by
          rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hidx_lt]
        have hget : cyc.weights[(M * cyc.length + idx) % cyc.length]'(by
            rw [cyc.weights_length]; exact Nat.mod_lt _ hcyc) = cyc.weights[idx]'hidx := by
          congr 1
        rw [hget, hwt]
    exact Filter.le_limsup_of_frequently_le hfreq hb.1

end BasicTopValue

end Papers.arxiv_2501_16088
