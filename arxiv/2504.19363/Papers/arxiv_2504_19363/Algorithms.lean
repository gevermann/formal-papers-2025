module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van Long Phuoc Pham, Yeow Meng Chee, Kui
   Cai, Van Khu Vu, "Sequence Reconstruction for Sticky Insertion/Deletion Channels",
   arXiv:2504.19363 (v2), https://arxiv.org/abs/2504.19363. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StickyInsdel

import Mathlib.Algebra.BigOperators.Fin

/-!
# Reconstruction Algorithms and Two-Pointer Search for Sticky-Insdel Channels

This module formalizes the coordinatewise reconstruction conditions, monotonicity slicing lemmas,
naive and two-pointer candidate search algorithms, validity and frequency-counting subroutines, and
full sequence reconstruction procedures from Section 5 of Pham, Chee, Cai, and Vu,
*Sequence Reconstruction for Sticky Insertion/Deletion Channels* (`arXiv:2504.19363v2`), proved in
standard Lean axioms:

1. **Integer-extended maximum ball size and reconstruction conditions (`ballMaxInt`,
   `SatisfiesCond1`, `SatisfiesCond2`, `SatisfiesReconConditions`)**:
   extending `Combinatorics.asymBallMaxSize` to integer error budgets (`0` when either budget is
   negative), proving monotonicity in both budgets, and formulating the coordinatewise interval and
   frequency upper-bound conditions for a candidate run length `u : ℤ`.
2. **Monotonicity slicing lemmas (`claim1_not_cond1_of_gt`, `claim2_not_cond2_of_lt`)**:
   proving that violations of the first condition propagate upward (`α < u`) while violations of
   the second condition propagate downward (`u < β`).
3. **Input validity check and run-length frequency histogram (`checkValid`, `findFrequency`,
   `freqLookup`)**:
   formalizing the left-to-right run-formation scan (repaired to check nonemptiness and final run
   count equality `check_pos = pos`) and the interval frequency histogram
   `c_{j, a_j}, ..., c_{j, b_j}` summing to the sample count.
4. **Naive search and repaired two-pointer search (`naiveFindSatisfiedValue`,
   `optimizedFindSatisfiedValue`)**:
   formalizing the interval scan of size at most `s + t + 1` and the repaired two-pointer search
   of fuel at most `2 * (s + t) + 2` (for `a ≤ b` and `1 ≤ t`), proving soundness (`= some u`
   implies `SatisfiesReconConditions`) and exact agreement under uniqueness.
5. **Full sequence reconstruction (`reconstructWith`, `reconstructNaive`,
   `reconstructOptimized`, `reconstructWith_eq_some`)**:
   combining run-formation validation, coordinatewise min/max extraction, shortcut resolution at
   `b_j = a_j + s + t`, candidate search, and `List.expandRuns` skeleton expansion, together with
   concrete variable-length binary channel witnesses.

## Main declarations

- `ballMaxInt`, `ballMaxInt_natCast`, `ballMaxInt_of_neg_left`, `ballMaxInt_of_neg_right`,
  `ballMaxInt_mono_left`, `ballMaxInt_mono_right`:
  integer-extended maximum asymmetric error-ball size and monotonicity.
- `SatisfiesCond1`, `SatisfiesCond2`, `SatisfiesReconConditions`, `satisfiesCond1_of_le`,
  `claim1_not_cond1_of_gt`, `satisfiesCond2_of_ge`, `claim2_not_cond2_of_lt`:
  coordinatewise reconstruction predicates and monotonicity slicing claims.
- `runFormation`, `matchFormation`, `checkValid`, `checkValid_eq_true_iff`:
  repaired run-formation validity check across variable-length received sequences.
- `findFrequency`, `freqLookup`, `findFrequency_length`, `freqLookup_eq_count`,
  `sum_findFrequency`:
  run-length multiplicity table and lookup API.
- `decideReconConditions`, `naiveFindSatisfiedValue`, `naiveFindSatisfiedValue_eq_some_implies`,
  `naiveFindSatisfiedValue_eq_some_of_unique`, `naiveCandidateCount`, `naiveCandidateCount_le`:
  decidable condition checker and naive linear search over `[b - t, a + s]`.
- `optimizedSearchFuel`, `optimizedSearchFuel_le`, `optimizedFindSatisfiedValue`,
  `optimizedFindSatisfiedValue_eq_some_implies`, `optimizedFindSatisfiedValue_eq_some_of_unique`,
  `optimizedFindSatisfiedValue_eq_naive_of_unique`:
  repaired two-pointer candidate search, fuel bound, soundness, and equivalence with naive search.
- `reconstructWith`, `reconstructNaive`, `reconstructOptimized`, `reconstructWith_eq_some`:
  full sequence reconstruction algorithms and correctness theorem.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2504.19363v2`):
  - Section 4.2 (Lemma 3): `ballMaxInt`, `SatisfiesCond1`,
    `SatisfiesCond2`, `SatisfiesReconConditions`.
  - Section 5.1 and Section 5 Algorithm 3 (`Naive algorithm FindSatisfiedValue`):
    `decideReconConditions`, `naiveFindSatisfiedValue`, `naiveCandidateCount`,
    `naiveCandidateCount_le`.
  - Section 5.2 (Claim 3, Claim 4) and Section 5 Algorithm 4
    (`Optimized algorithm FindSatisfiedValue`): `claim1_not_cond1_of_gt`,
    `claim2_not_cond2_of_lt`, `optimizedSearchFuel`, `optimizedSearchFuel_le`,
    `optimizedFindSatisfiedValue`.
  - Section 5 Algorithm 1 (`CheckValid`): `runFormation`, `matchFormation`,
    `checkValid`, `checkValid_eq_true_iff`.
  - Frequency-counting subroutine (`FindFrequency`): `findFrequency`, `freqLookup`,
    `findFrequency_length`, `freqLookup_eq_count`, `sum_findFrequency`.
  - Section 5 Algorithm 2 (`Reconstruction`): `reconstructWith`,
    `reconstructNaive`, `reconstructOptimized`, `reconstructWith_eq_some`.

See `Papers/arxiv_2504_19363/README.md` (`## Formalization Notes`) for pseudocode discrepancy
notes and counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2504_19363

section IntegerBallSizeAndConditions

/-- Integer-extended maximum asymmetric error-ball size `ballMaxInt t s r`, equal to
`Combinatorics.asymBallMaxSize t.toNat s.toNat r` when `0 ≤ t` and `0 ≤ s`, and `0` when
either budget is negative. -/
def ballMaxInt (t s : ℤ) (r : ℕ) : ℕ :=
  if 0 ≤ t then
    if 0 ≤ s then
      Combinatorics.asymBallMaxSize t.toNat s.toNat r
    else 0
  else 0

/-- Definitional unfolding of `ballMaxInt`. -/
theorem ballMaxInt_def (t s : ℤ) (r : ℕ) :
    ballMaxInt t s r =
      if 0 ≤ t then
        if 0 ≤ s then
          Combinatorics.asymBallMaxSize t.toNat s.toNat r
        else 0
      else 0 :=
  rfl

@[simp, grind =]
theorem ballMaxInt_natCast (t s r : ℕ) :
    ballMaxInt (t : ℤ) (s : ℤ) r = Combinatorics.asymBallMaxSize t s r := by
  simp [ballMaxInt]

@[simp, grind =]
theorem ballMaxInt_of_neg_left {t : ℤ} (ht : t < 0) (s : ℤ) (r : ℕ) :
    ballMaxInt t s r = 0 := by
  unfold ballMaxInt
  split_ifs <;> omega

@[simp, grind =]
theorem ballMaxInt_of_neg_right (t : ℤ) {s : ℤ} (hs : s < 0) (r : ℕ) :
    ballMaxInt t s r = 0 := by
  unfold ballMaxInt
  split_ifs <;> omega

/-- Evaluation of `ballMaxInt` when both integer budgets are nonnegative. -/
theorem ballMaxInt_of_nonneg {t s : ℤ} (ht : 0 ≤ t) (hs : 0 ≤ s) (r : ℕ) :
    ballMaxInt t s r = Combinatorics.asymBallMaxSize t.toNat s.toNat r := by
  unfold ballMaxInt
  split_ifs
  rfl

/-- Symmetry of `ballMaxInt` in its two integer error budgets. -/
theorem ballMaxInt_comm (t s : ℤ) (r : ℕ) : ballMaxInt t s r = ballMaxInt s t r := by
  unfold ballMaxInt
  split_ifs
  · exact Combinatorics.asymBallMaxSize_comm t.toNat s.toNat r
  all_goals rfl

/-- Monotonicity of `ballMaxInt` in the first (insertion) integer budget. -/
theorem ballMaxInt_mono_left {t₁ t₂ : ℤ} (ht : t₁ ≤ t₂) (s : ℤ) (r : ℕ) :
    ballMaxInt t₁ s r ≤ ballMaxInt t₂ s r := by
  by_cases hs : 0 ≤ s
  · by_cases ht₁ : 0 ≤ t₁
    · have ht₂ : 0 ≤ t₂ := ht₁.trans ht
      rw [ballMaxInt_of_nonneg ht₁ hs, ballMaxInt_of_nonneg ht₂ hs]
      exact Combinatorics.asymBallMaxSize_mono_left (by omega) s.toNat r
    · rw [ballMaxInt_of_neg_left (not_le.mp ht₁)]
      exact Nat.zero_le _
  · rw [ballMaxInt_of_neg_right t₁ (not_le.mp hs),
      ballMaxInt_of_neg_right t₂ (not_le.mp hs)]

/-- Monotonicity of `ballMaxInt` in the second (deletion) integer budget. -/
theorem ballMaxInt_mono_right (t : ℤ) {s₁ s₂ : ℤ} (hs : s₁ ≤ s₂) (r : ℕ) :
    ballMaxInt t s₁ r ≤ ballMaxInt t s₂ r := by
  rw [ballMaxInt_comm t s₁ r, ballMaxInt_comm t s₂ r]
  exact ballMaxInt_mono_left hs t r

/-- First coordinatewise reconstruction condition: for every `k : ℕ` with `a ≤ k < u`, the
observed frequency `freq k` does not exceed `ballMaxInt t (s - u + k) (r - 1)`. -/
def SatisfiesCond1 (t s r a : ℕ) (freq : ℕ → ℕ) (u : ℤ) : Prop :=
  ∀ k : ℕ, a ≤ k → (k : ℤ) < u → freq k ≤ ballMaxInt (t : ℤ) ((s : ℤ) - u + (k : ℤ)) (r - 1)

/-- Definitional unfolding of `SatisfiesCond1`. -/
theorem satisfiesCond1_def (t s r a : ℕ) (freq : ℕ → ℕ) (u : ℤ) :
    SatisfiesCond1 t s r a freq u ↔
      ∀ k : ℕ, a ≤ k → (k : ℤ) < u →
        freq k ≤ ballMaxInt (t : ℤ) ((s : ℤ) - u + (k : ℤ)) (r - 1) :=
  Iff.rfl

/-- Second coordinatewise reconstruction condition: for every `k : ℕ` with `u < k ≤ b`, the
observed frequency `freq k` does not exceed `ballMaxInt (t - k + u) s (r - 1)`. -/
def SatisfiesCond2 (t s r b : ℕ) (freq : ℕ → ℕ) (u : ℤ) : Prop :=
  ∀ k : ℕ, u < (k : ℤ) → k ≤ b → freq k ≤ ballMaxInt ((t : ℤ) - (k : ℤ) + u) (s : ℤ) (r - 1)

/-- Definitional unfolding of `SatisfiesCond2`. -/
theorem satisfiesCond2_def (t s r b : ℕ) (freq : ℕ → ℕ) (u : ℤ) :
    SatisfiesCond2 t s r b freq u ↔
      ∀ k : ℕ, u < (k : ℤ) → k ≤ b →
        freq k ≤ ballMaxInt ((t : ℤ) - (k : ℤ) + u) (s : ℤ) (r - 1) :=
  Iff.rfl

/-- Combined coordinatewise reconstruction conditions for candidate run length `u : ℤ`: interval
containment `b - t ≤ u ≤ a + s` together with `SatisfiesCond1` and `SatisfiesCond2`. -/
def SatisfiesReconConditions (t s r a b : ℕ) (freq : ℕ → ℕ) (u : ℤ) : Prop :=
  (b : ℤ) - (t : ℤ) ≤ u ∧ u ≤ (a : ℤ) + (s : ℤ) ∧
    SatisfiesCond1 t s r a freq u ∧ SatisfiesCond2 t s r b freq u

/-- Definitional unfolding of `SatisfiesReconConditions`. -/
theorem satisfiesReconConditions_def (t s r a b : ℕ) (freq : ℕ → ℕ) (u : ℤ) :
    SatisfiesReconConditions t s r a b freq u ↔
      (b : ℤ) - (t : ℤ) ≤ u ∧ u ≤ (a : ℤ) + (s : ℤ) ∧
        SatisfiesCond1 t s r a freq u ∧ SatisfiesCond2 t s r b freq u :=
  Iff.rfl

@[simp]
theorem satisfiesCond1_of_le_natCast {t s r a : ℕ} {freq : ℕ → ℕ} {u : ℤ}
    (hu : u ≤ (a : ℤ)) : SatisfiesCond1 t s r a freq u := by
  intro k ha hku
  omega

@[simp]
theorem satisfiesCond2_of_natCast_le {t s r b : ℕ} {freq : ℕ → ℕ} {u : ℤ}
    (hu : (b : ℤ) ≤ u) : SatisfiesCond2 t s r b freq u := by
  intro k huk hb
  omega

@[simp]
theorem satisfiesCond1_zero_freq {t s r a : ℕ} {u : ℤ} :
    SatisfiesCond1 t s r a (fun _ ↦ 0) u := by
  intro _ _ _
  exact Nat.zero_le _

@[simp]
theorem satisfiesCond2_zero_freq {t s r b : ℕ} {u : ℤ} :
    SatisfiesCond2 t s r b (fun _ ↦ 0) u := by
  intro _ _ _
  exact Nat.zero_le _

/-- At the extreme spread `b = a + s + t`, any `u : ℤ` satisfying `SatisfiesReconConditions`
must equal `a + s`. -/
theorem eq_of_satisfiesReconConditions_of_eq {t s r a b : ℕ} {freq : ℕ → ℕ} {u : ℤ}
    (hba : b = a + s + t) (h : SatisfiesReconConditions t s r a b freq u) :
    u = (a : ℤ) + (s : ℤ) := by
  rcases h with ⟨hlo, hhi, _, _⟩
  omega

end IntegerBallSizeAndConditions

section MonotonicitySlicingClaims

/-- Downward monotonicity of `SatisfiesCond1` in the candidate run length `u`. -/
theorem satisfiesCond1_of_le {t s r a : ℕ} {freq : ℕ → ℕ} {u₁ u₂ : ℤ}
    (hu : u₁ ≤ u₂) (h : SatisfiesCond1 t s r a freq u₂) :
    SatisfiesCond1 t s r a freq u₁ := by
  intro k ha hku₁
  have hku₂ : (k : ℤ) < u₂ := lt_of_lt_of_le hku₁ hu
  exact (h k ha hku₂).trans (ballMaxInt_mono_right (t : ℤ) (by omega) (r - 1))

/-- Monotonicity slicing claim for the first condition: if `α` fails `SatisfiesCond1`, then
every larger candidate `u > α` also fails `SatisfiesCond1`. -/
theorem claim1_not_cond1_of_gt {t s r a : ℕ} {freq : ℕ → ℕ} {α u : ℤ}
    (hα : ¬ SatisfiesCond1 t s r a freq α) (hu : α < u) :
    ¬ SatisfiesCond1 t s r a freq u :=
  fun hcu ↦ hα (satisfiesCond1_of_le (le_of_lt hu) hcu)

/-- Upward monotonicity of `SatisfiesCond2` in the candidate run length `u`. -/
theorem satisfiesCond2_of_ge {t s r b : ℕ} {freq : ℕ → ℕ} {u₁ u₂ : ℤ}
    (hu : u₁ ≤ u₂) (h : SatisfiesCond2 t s r b freq u₁) :
    SatisfiesCond2 t s r b freq u₂ := by
  intro k hu₂k hb
  have hu₁k : u₁ < (k : ℤ) := lt_of_le_of_lt hu hu₂k
  exact (h k hu₁k hb).trans (ballMaxInt_mono_left (by omega) (s : ℤ) (r - 1))

/-- Monotonicity slicing claim for the second condition: if `β` fails `SatisfiesCond2`, then
every smaller candidate `u < β` also fails `SatisfiesCond2`. -/
theorem claim2_not_cond2_of_lt {t s r b : ℕ} {freq : ℕ → ℕ} {β u : ℤ}
    (hβ : ¬ SatisfiesCond2 t s r b freq β) (hu : u < β) :
    ¬ SatisfiesCond2 t s r b freq u :=
  fun hcu ↦ hβ (satisfiesCond2_of_ge (le_of_lt hu) hcu)

end MonotonicitySlicingClaims

section Algorithm1CheckValid

/-- Left-to-right run-formation scan tail helper: records each symbol in a sequence that differs
from the immediately preceding symbol `prev`. -/
def runFormationAux {α : Type*} [DecidableEq α] (prev : α) : List α → List α
  | [] => []
  | x :: xs => if x = prev then runFormationAux prev xs else x :: runFormationAux x xs

/-- Left-to-right run-formation scan of a sequence `y : List α`, extracting its ordered list of
run symbols. -/
def runFormation {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | a :: xs => a :: runFormationAux a xs

/-- Left-to-right verification tail helper for `checkValid`: scans `xs` with previous symbol
`prev` against the remaining expected run symbols `rem`, requiring both prefix agreement at
every run transition and `rem = []` (`check_pos = pos`) upon reaching the end of `xs`. -/
def matchFormationAux {α : Type*} [DecidableEq α] (prev : α) (rem : List α) : List α → Bool
  | [] => rem.isEmpty
  | x :: xs =>
    if x = prev then
      matchFormationAux prev rem xs
    else
      match rem with
      | [] => false
      | f :: fs => decide (x = f) && matchFormationAux x fs xs

/-- Left-to-right run-formation verification of a single sequence `y` against a reference
run formation `formation`. -/
def matchFormation {α : Type*} [DecidableEq α] : List α → List α → Bool
  | [], _ => false
  | _ :: _, [] => false
  | f₀ :: fs, c :: cs => decide (c = f₀) && matchFormationAux c fs cs

/-- Repaired input validity checker: verifies that `ys` is nonempty (`y₁ :: ys'`), `y₁` is
nonempty, and every sequence `y ∈ ys` is nonempty and produces the exact same run formation
(including matching final run count `check_pos = pos`) as `y₁`. -/
def checkValid {α : Type*} [DecidableEq α] : List (List α) → Bool
  | [] => false
  | y₁ :: ys' =>
    !y₁.isEmpty && (y₁ :: ys').all (matchFormation (runFormation y₁))

/-- The left-to-right run-formation scan `runFormation y` coincides with `y.collapse`. -/
theorem runFormation_eq_collapse {α : Type*} [DecidableEq α] (y : List α) :
    runFormation y = y.collapse := by
  induction y using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b t _ ih =>
    have hbt := ih b
    simp only [runFormation, runFormationAux, List.collapse_cons_cons] at hbt ⊢
    split_ifs with hba hab hab
    · subst hba
      exact hbt
    · exfalso
      exact hab hba.symm
    · exfalso
      exact hba hab.symm
    · exact congrArg (a :: ·) hbt

/-- Characterization of `matchFormationAux` in terms of `runFormationAux`. -/
theorem matchFormationAux_eq_true_iff {α : Type*} [DecidableEq α]
    (prev : α) (rem xs : List α) :
    matchFormationAux prev rem xs = true ↔ runFormationAux prev xs = rem := by
  induction xs generalizing prev rem with
  | nil =>
    cases rem <;> simp [matchFormationAux, runFormationAux]
  | cons x xs ih =>
    simp only [matchFormationAux, runFormationAux]
    split_ifs with hxp
    · exact ih prev rem
    · cases rem with
      | nil => simp
      | cons f fs =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, ih x fs, List.cons.injEq]

/-- Characterization of `matchFormation` on a nonempty reference formation `f`. -/
theorem matchFormation_eq_true_iff {α : Type*} [DecidableEq α]
    {f y : List α} (hf : f ≠ []) :
    matchFormation f y = true ↔ y ≠ [] ∧ y.collapse = f := by
  rcases List.exists_cons_of_ne_nil hf with ⟨f₀, fs, rfl⟩
  cases y with
  | nil => simp [matchFormation]
  | cons c cs =>
    rw [← runFormation_eq_collapse]
    simp only [matchFormation, runFormation, Bool.and_eq_true, decide_eq_true_eq,
      matchFormationAux_eq_true_iff, ne_eq, List.cons_ne_nil, not_false_eq_true,
      List.cons.injEq, true_and]

/-- Exact characterization of `checkValid`: `checkValid ys = true` if and only if `ys` is of the
form `y₁ :: ys'` with `y₁ ≠ []` and every `y ∈ ys` satisfies `y ≠ [] ∧ y.collapse = y₁.collapse`. -/
theorem checkValid_eq_true_iff {α : Type*} [DecidableEq α] (ys : List (List α)) :
    checkValid ys = true ↔
      ∃ y₁ ys', ys = y₁ :: ys' ∧ y₁ ≠ [] ∧ ∀ y ∈ ys, y ≠ [] ∧ y.collapse = y₁.collapse := by
  cases ys with
  | nil =>
    simp [checkValid]
  | cons y₁ ys' =>
    simp only [checkValid, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, List.cons.injEq]
    constructor
    · rintro ⟨hy₁, hall⟩
      have hf : runFormation y₁ ≠ [] := by
        rw [runFormation_eq_collapse, ne_eq, List.collapse_eq_nil_iff]
        exact hy₁
      refine ⟨y₁, ys', ⟨rfl, rfl⟩, hy₁, fun y hy ↦ ?_⟩
      have hm := (matchFormation_eq_true_iff hf).mp (hall y hy)
      rwa [runFormation_eq_collapse] at hm
    · rintro ⟨y₁', ys'', ⟨rfl, rfl⟩, hy₁, hall⟩
      have hf : runFormation y₁ ≠ [] := by
        rw [runFormation_eq_collapse, ne_eq, List.collapse_eq_nil_iff]
        exact hy₁
      refine ⟨hy₁, fun y hy ↦ (matchFormation_eq_true_iff hf).mpr ?_⟩
      rw [runFormation_eq_collapse]
      exact hall y hy

/-- Any valid input list `y₁ :: ys'` has at least one run in `y₁`. -/
theorem one_le_length_collapse_of_checkValid {α : Type*} [DecidableEq α]
    {y₁ : List α} {ys' : List (List α)} (hvalid : checkValid (y₁ :: ys') = true) :
    1 ≤ y₁.collapse.length := by
  rcases (checkValid_eq_true_iff (y₁ :: ys')).mp hvalid with ⟨y₁', ys'', heq, hy₁', _⟩
  injection heq with h1 h2
  subst h1 h2
  cases hcol : y₁.collapse with
  | nil =>
    exact absurd ((List.collapse_eq_nil_iff y₁).mp hcol) hy₁'
  | cons _ _ =>
    simp

/-- Every sequence in a valid input list `y₁ :: ys'` has `runLengths` of length
`y₁.collapse.length`. -/
theorem runLengths_length_eq_of_checkValid {α : Type*} [DecidableEq α]
    {y₁ : List α} {ys' : List (List α)} (hvalid : checkValid (y₁ :: ys') = true)
    {y : List α} (hy : y ∈ y₁ :: ys') :
    y.runLengths.length = y₁.collapse.length := by
  rcases (checkValid_eq_true_iff (y₁ :: ys')).mp hvalid with ⟨y₁', ys'', heq, _, hall⟩
  injection heq with h1 h2
  subst h1 h2
  rw [List.runLengths_length, (hall y hy).2]

end Algorithm1CheckValid

section Algorithm2FindFrequency

/-- Compute the frequency table `[c_a, c_{a+1}, ..., c_b]` counting occurrences of each integer
`k ∈ [a, b]` in `vals`. -/
def findFrequency (a b : ℕ) (vals : List ℕ) : List ℕ :=
  (List.range (b + 1 - a)).map fun d ↦ vals.count (a + d)

/-- Lookup the frequency of `k` in `findFrequency a b vals`, returning `0` outside `[a, b]`. -/
def freqLookup (a b : ℕ) (vals : List ℕ) (k : ℕ) : ℕ :=
  if a ≤ k ∧ k ≤ b then
    (findFrequency a b vals).getD (k - a) 0
  else
    0

/-- Length of `findFrequency a b vals`. -/
theorem findFrequency_length (a b : ℕ) (vals : List ℕ) :
    (findFrequency a b vals).length = b + 1 - a := by
  simp [findFrequency]

/-- For every `k` in `[a, b]`, `freqLookup a b vals k` equals `vals.count k`. -/
theorem freqLookup_eq_count {a b k : ℕ} (ha : a ≤ k) (hb : k ≤ b) (vals : List ℕ) :
    freqLookup a b vals k = vals.count k := by
  unfold freqLookup
  rw [ite_eq_left ⟨ha, hb⟩]
  have hlt : k - a < (findFrequency a b vals).length := by
    rw [findFrequency_length]
    omega
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [findFrequency, List.getElem_map, List.getElem_range]
  congr 1
  omega

private theorem sum_map_add (l : List ℕ) (f g : ℕ → ℕ) :
    (l.map fun d ↦ f d + g d).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_range_indicator (a n v : ℕ) :
    ((List.range n).map fun d ↦ if a + d = v then 1 else 0).sum =
      if a ≤ v ∧ v < a + n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_singleton, List.sum_singleton]
    split_ifs <;> omega

private theorem sum_range_count_of_mem_interval (a n : ℕ) (vals : List ℕ)
    (hvals : ∀ v ∈ vals, a ≤ v ∧ v < a + n) :
    ((List.range n).map fun d ↦ vals.count (a + d)).sum = vals.length := by
  induction vals with
  | nil =>
    induction n with
    | zero => simp
    | succ n _ => simp [List.range_succ, List.map_append, List.sum_append]
  | cons v vs ih =>
    have hv : a ≤ v ∧ v < a + n := hvals v (List.mem_cons_self ..)
    have hvs : ∀ w ∈ vs, a ≤ w ∧ w < a + n := fun w hw ↦ hvals w (List.mem_cons_of_mem _ hw)
    have hfun :
        ((List.range n).map fun d ↦ (v :: vs).count (a + d)) =
          ((List.range n).map fun d ↦ (if a + d = v then 1 else 0) + vs.count (a + d)) := by
      refine List.map_congr_left fun d _ ↦ ?_
      by_cases hdv : a + d = v
      · subst hdv
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]
        omega
      · have hne : (v == a + d) = false := beq_eq_false_iff_ne.mpr (Ne.symm hdv)
        simp [List.count_cons, hdv, hne]
    rw [hfun, sum_map_add, sum_range_indicator, ite_eq_left hv, ih hvs, List.length_cons]
    omega

/-- When all entries of `vals` lie in `[a, b]` (with `a ≤ b`), the entries of
`findFrequency a b vals` sum to `vals.length`. -/
theorem sum_findFrequency {a b : ℕ} (hab : a ≤ b) (vals : List ℕ)
    (hvals : ∀ v ∈ vals, a ≤ v ∧ v ≤ b) :
    (findFrequency a b vals).sum = vals.length := by
  unfold findFrequency
  refine sum_range_count_of_mem_interval a (b + 1 - a) vals fun v hv ↦ ?_
  have hvb := hvals v hv
  omega

end Algorithm2FindFrequency

section Algorithm4NaiveSearch

/-- Decidable boolean checker for `SatisfiesCond1 t s r a freq u`. -/
def decideCond1 (t s r a : ℕ) (freq : ℕ → ℕ) (u : ℤ) : Bool :=
  (List.range (u.toNat - a)).all fun d ↦
    decide (freq (a + d) ≤ ballMaxInt (t : ℤ) ((s : ℤ) - u + ((a + d : ℕ) : ℤ)) (r - 1))

/-- Characterization of `decideCond1 t s r a freq u = true`. -/
theorem decideCond1_eq_true_iff (t s r a : ℕ) (freq : ℕ → ℕ) (u : ℤ) :
    decideCond1 t s r a freq u = true ↔ SatisfiesCond1 t s r a freq u := by
  unfold decideCond1 SatisfiesCond1
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h k ha hku
    have hd : k - a < u.toNat - a := by omega
    have hdk : a + (k - a) = k := by omega
    have hres := h (k - a) hd
    rwa [hdk] at hres
  · intro h d hd
    have ha : a ≤ a + d := Nat.le_add_right a d
    have hku : ((a + d : ℕ) : ℤ) < u := by omega
    exact h (a + d) ha hku

/-- Decidable boolean checker for `SatisfiesCond2 t s r b freq u`. -/
def decideCond2 (t s r b : ℕ) (freq : ℕ → ℕ) (u : ℤ) : Bool :=
  let lo : ℕ := if u < 0 then 0 else u.toNat + 1
  (List.range (b + 1 - lo)).all fun d ↦
    decide (freq (lo + d) ≤ ballMaxInt ((t : ℤ) - ((lo + d : ℕ) : ℤ) + u) (s : ℤ) (r - 1))

/-- Characterization of `decideCond2 t s r b freq u = true`. -/
theorem decideCond2_eq_true_iff (t s r b : ℕ) (freq : ℕ → ℕ) (u : ℤ) :
    decideCond2 t s r b freq u = true ↔ SatisfiesCond2 t s r b freq u := by
  unfold decideCond2 SatisfiesCond2
  dsimp only
  set lo : ℕ := if u < 0 then 0 else u.toNat + 1
  have hlo_iff : ∀ k : ℕ, u < (k : ℤ) ↔ lo ≤ k := by
    intro k
    dsimp only [lo]
    split_ifs <;> omega
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h k huk hb
    have hlok : lo ≤ k := (hlo_iff k).mp huk
    have hd : k - lo < b + 1 - lo := by omega
    have hdk : lo + (k - lo) = k := by omega
    have hres := h (k - lo) hd
    rwa [hdk] at hres
  · intro h d hd
    have hlok : lo ≤ lo + d := Nat.le_add_right lo d
    have huk : u < ((lo + d : ℕ) : ℤ) := (hlo_iff (lo + d)).mpr hlok
    have hb : lo + d ≤ b := by omega
    exact h (lo + d) huk hb

/-- Decidable boolean checker for `SatisfiesReconConditions t s r a b freq u`. -/
def decideReconConditions (t s r a b : ℕ) (freq : ℕ → ℕ) (u : ℤ) : Bool :=
  decide ((b : ℤ) - (t : ℤ) ≤ u) &&
    decide (u ≤ (a : ℤ) + (s : ℤ)) &&
    decideCond1 t s r a freq u &&
    decideCond2 t s r b freq u

/-- `decideReconConditions` decides `SatisfiesReconConditions`. -/
theorem decideReconConditions_eq_true_iff (t s r a b : ℕ) (freq : ℕ → ℕ) (u : ℤ) :
    decideReconConditions t s r a b freq u = true ↔ SatisfiesReconConditions t s r a b freq u := by
  unfold decideReconConditions SatisfiesReconConditions
  simp only [Bool.and_eq_true, decide_eq_true_eq, decideCond1_eq_true_iff,
    decideCond2_eq_true_iff, and_assoc]

/-- Ordered candidate list enumerating all integers `u` in `[b - t, a + s]`. -/
def naiveCandidates (t s a b : ℕ) : List ℤ :=
  if b ≤ a + s + t then
    (List.range ((a + s + t + 1) - b)).map fun d : ℕ ↦ ((b : ℤ) - (t : ℤ)) + Int.ofNat d
  else
    []

/-- Number of candidate values inspected by `naiveFindSatisfiedValue`. -/
def naiveCandidateCount (t s a b : ℕ) : ℕ :=
  if b ≤ a + s + t then a + s + t + 1 - b else 0

/-- The length of `naiveCandidates t s a b` equals `naiveCandidateCount t s a b`. -/
theorem naiveCandidates_length (t s a b : ℕ) :
    (naiveCandidates t s a b).length = naiveCandidateCount t s a b := by
  unfold naiveCandidates naiveCandidateCount
  split_ifs <;> simp

/-- For `a ≤ b`, `naiveCandidateCount t s a b` never exceeds `s + t + 1`. -/
theorem naiveCandidateCount_le {t s a b : ℕ} (hab : a ≤ b) :
    naiveCandidateCount t s a b ≤ s + t + 1 := by
  unfold naiveCandidateCount
  split_ifs <;> omega

private theorem mem_map_add_range (z : ℤ) (n : ℕ) (u : ℤ) :
    u ∈ (List.range n).map (fun d : ℕ ↦ z + Int.ofNat d) ↔ z ≤ u ∧ u < z + (n : ℤ) := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.not_mem_nil, Nat.cast_zero, add_zero,
      false_iff]
    omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.mem_append, ih, List.map_singleton,
      List.mem_singleton, Int.ofNat_eq_natCast]
    omega

/-- Membership characterization of `naiveCandidates t s a b`. -/
theorem mem_naiveCandidates_iff (t s a b : ℕ) (u : ℤ) :
    u ∈ naiveCandidates t s a b ↔ (b : ℤ) - (t : ℤ) ≤ u ∧ u ≤ (a : ℤ) + (s : ℤ) := by
  unfold naiveCandidates
  split_ifs with hba
  · rw [mem_map_add_range]
    omega
  · simp only [List.not_mem_nil, false_iff]
    omega

/-- Naive linear-scan candidate search (`FindSatisfiedValue`, Algorithm 4) over `[b - t, a + s]`. -/
def naiveFindSatisfiedValue (t s r a b : ℕ) (freq : ℕ → ℕ) : Option ℤ :=
  (naiveCandidates t s a b).find? (decideReconConditions t s r a b freq)

/-- Soundness of `naiveFindSatisfiedValue`: any returned `some u` satisfies
`SatisfiesReconConditions`. -/
theorem naiveFindSatisfiedValue_eq_some_implies {t s r a b : ℕ} {freq : ℕ → ℕ} {u : ℤ}
    (h : naiveFindSatisfiedValue t s r a b freq = some u) :
    SatisfiesReconConditions t s r a b freq u := by
  unfold naiveFindSatisfiedValue at h
  exact (decideReconConditions_eq_true_iff t s r a b freq u).mp (List.find?_some h)

/-- Completeness of `naiveFindSatisfiedValue` whenever any satisfying candidate exists. -/
theorem exists_naiveFindSatisfiedValue_eq_some {t s r a b : ℕ} {freq : ℕ → ℕ}
    (hex : ∃ u : ℤ, SatisfiesReconConditions t s r a b freq u) :
    ∃ u : ℤ, naiveFindSatisfiedValue t s r a b freq = some u := by
  rcases hex with ⟨u, hu⟩
  have hmem : u ∈ naiveCandidates t s a b :=
    (mem_naiveCandidates_iff t s a b u).mpr ⟨hu.1, hu.2.1⟩
  have hdec : decideReconConditions t s r a b freq u = true :=
    (decideReconConditions_eq_true_iff t s r a b freq u).mpr hu
  have hne : naiveFindSatisfiedValue t s r a b freq ≠ none := by
    unfold naiveFindSatisfiedValue
    rw [ne_eq, List.find?_eq_none]
    intro hall
    exact absurd hdec (by simp [hall u hmem])
  rcases Option.ne_none_iff_exists'.mp hne with ⟨u', hu'⟩
  exact ⟨u', hu'⟩

/-- Exact characterization of `naiveFindSatisfiedValue` under uniqueness of the satisfying
candidate. -/
theorem naiveFindSatisfiedValue_eq_some_of_unique {t s r a b : ℕ} {freq : ℕ → ℕ}
    (huniq : ∃! u : ℤ, SatisfiesReconConditions t s r a b freq u) (u : ℤ) :
    naiveFindSatisfiedValue t s r a b freq = some u ↔
      SatisfiesReconConditions t s r a b freq u := by
  constructor
  · exact naiveFindSatisfiedValue_eq_some_implies
  · intro hu
    rcases exists_naiveFindSatisfiedValue_eq_some ⟨u, hu⟩ with ⟨u', hu'⟩
    have hu'_sat : SatisfiesReconConditions t s r a b freq u' :=
      naiveFindSatisfiedValue_eq_some_implies hu'
    rcases huniq with ⟨w, _, hw⟩
    have heq : u' = u := (hw u' hu'_sat).trans (hw u hu).symm
    rwa [← heq]

end Algorithm4NaiveSearch

section Algorithm5OptimizedSearch

/-- Fuel bound `(a + s + t + 1 - b) + (s + 1) + 1` for the two-pointer search. -/
def optimizedSearchFuel (t s a b : ℕ) : ℕ :=
  (a + s + t + 1 - b) + (s + 1) + 1

/-- For `a ≤ b` and `1 ≤ t`, `optimizedSearchFuel t s a b` is at most `2 * (s + t) + 2`. -/
theorem optimizedSearchFuel_le {t s a b : ℕ} (hab : a ≤ b) (ht : 1 ≤ t) :
    optimizedSearchFuel t s a b ≤ 2 * (s + t) + 2 := by
  unfold optimizedSearchFuel
  omega

/-- For `a ≤ b` and arbitrary `t : ℕ`, `optimizedSearchFuel t s a b` is at most
`2 * (s + t) + 3`. -/
theorem optimizedSearchFuel_le_add_three {t s a b : ℕ} (hab : a ≤ b) :
    optimizedSearchFuel t s a b ≤ 2 * (s + t) + 3 := by
  unfold optimizedSearchFuel
  omega

/-- Fuel-bounded recursive step of the repaired two-pointer search (`Optimized FindSatisfiedValue`,
Algorithm 5). -/
def optimizedSearchAux (t s r a b : ℕ) (freq : ℕ → ℕ) : ℕ → ℤ → ℤ → Option ℤ
  | 0, _, _ => none
  | fuel + 1, u, k =>
    if u < (b : ℤ) - (t : ℤ) then
      none
    else if k < (a : ℤ) then
      if decideCond2 t s r b freq u then some u else none
    else if u ≤ k then
      optimizedSearchAux t s r a b freq fuel u (u - 1)
    else
      let kNat := k.toNat
      if ballMaxInt (t : ℤ) ((s : ℤ) - u + k) (r - 1) < freq kNat then
        optimizedSearchAux t s r a b freq fuel (u - 1) k
      else
        optimizedSearchAux t s r a b freq fuel u (k - 1)

/-- Repaired two-pointer candidate search (`Optimized FindSatisfiedValue`, Algorithm 5) starting
from `u = a + s` and `k = a + s - 1`. -/
def optimizedFindSatisfiedValue (t s r a b : ℕ) (freq : ℕ → ℕ) : Option ℤ :=
  optimizedSearchAux t s r a b freq (optimizedSearchFuel t s a b)
    ((a : ℤ) + (s : ℤ)) ((a : ℤ) + (s : ℤ) - 1)

private def SearchInv (t s r a b : ℕ) (freq : ℕ → ℕ) (fuel : ℕ) (u k : ℤ) : Prop :=
  1 ≤ fuel ∧
    (a : ℤ) ≤ u ∧ u ≤ (a : ℤ) + (s : ℤ) ∧
    (a : ℤ) - 1 ≤ k ∧ k ≤ u ∧
    ((b : ℤ) - (t : ℤ) ≤ u → (a : ℤ) ≤ k →
      ((u - ((b : ℤ) - (t : ℤ))) + (k - (a : ℤ)) + 1).toNat < fuel) ∧
    (∀ u' : ℤ, u < u' → u' ≤ (a : ℤ) + (s : ℤ) → ¬ SatisfiesCond1 t s r a freq u') ∧
    (∀ m : ℕ, a ≤ m → k < (m : ℤ) → (m : ℤ) < u →
      freq m ≤ ballMaxInt (t : ℤ) ((s : ℤ) - u + (m : ℤ)) (r - 1))

private theorem searchInv_init (t s r a b : ℕ) (freq : ℕ → ℕ) :
    SearchInv t s r a b freq (optimizedSearchFuel t s a b)
      ((a : ℤ) + (s : ℤ)) ((a : ℤ) + (s : ℤ) - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold optimizedSearchFuel
    omega
  · omega
  · omega
  · omega
  · omega
  · intro hbu hak
    unfold optimizedSearchFuel
    set d : ℕ :=
      ((a : ℤ) + (s : ℤ) - ((b : ℤ) - (t : ℤ)) + ((a : ℤ) + (s : ℤ) - 1 - a) + 1).toNat
    have hd :
        (d : ℤ) = (a : ℤ) + (s : ℤ) - ((b : ℤ) - (t : ℤ)) + ((a : ℤ) + (s : ℤ) - 1 - a) + 1 :=
      Int.toNat_of_nonneg (by omega)
    omega
  · intro u' hu'1 hu'2
    omega
  · intro m _ hm1 hm2
    omega

private theorem toNat_lt_of_add_one_eq {x y : ℤ} {n : ℕ}
    (hx : 0 ≤ x) (hxy : x + 1 = y) (hy : y.toNat < n + 1) :
    x.toNat < n := by
  omega

private theorem optimizedSearchAux_sound_and_complete
    {t s r a b fuel : ℕ} {freq : ℕ → ℕ} {u k : ℤ}
    (hinv : SearchInv t s r a b freq fuel u k) :
    (∀ z : ℤ, optimizedSearchAux t s r a b freq fuel u k = some z →
      SatisfiesReconConditions t s r a b freq z) ∧
      ((∃ z : ℤ, SatisfiesReconConditions t s r a b freq z) →
        ∃ z : ℤ, optimizedSearchAux t s r a b freq fuel u k = some z) := by
  induction fuel generalizing u k with
  | zero =>
    rcases hinv with ⟨hfuel, _⟩
    omega
  | succ fuel ih =>
    rcases hinv with ⟨_, hua, huas, hka, hku, hbound, habove, hchecked⟩
    rw [optimizedSearchAux]
    by_cases hub : u < (b : ℤ) - (t : ℤ)
    · rw [ite_eq_left hub]
      refine ⟨fun _ h ↦ (nomatch h), fun hex ↦ ?_⟩
      rcases hex with ⟨z, hlo, hhi, hc1, _⟩
      exact absurd hc1 (habove z (by omega) hhi)
    · rw [ite_eq_right hub]
      have hbu : (b : ℤ) - (t : ℤ) ≤ u := not_lt.mp hub
      by_cases hka_lt : k < (a : ℤ)
      · rw [ite_eq_left hka_lt]
        have hcond1 : SatisfiesCond1 t s r a freq u := by
          intro m ha hmu
          exact hchecked m ha (by omega) hmu
        by_cases hcond2b : decideCond2 t s r b freq u = true
        · rw [ite_eq_left hcond2b]
          have hcond2 : SatisfiesCond2 t s r b freq u :=
            (decideCond2_eq_true_iff t s r b freq u).mp hcond2b
          refine ⟨fun _ h ↦ Option.some.inj h ▸ ⟨hbu, huas, hcond1, hcond2⟩, fun _ ↦ ⟨u, rfl⟩⟩
        · rw [ite_eq_right hcond2b]
          have hnot_cond2 : ¬ SatisfiesCond2 t s r b freq u := by
            rw [← decideCond2_eq_true_iff]
            exact hcond2b
          refine ⟨fun _ h ↦ (nomatch h), fun hex ↦ ?_⟩
          rcases hex with ⟨z, _, hhi, hc1, hc2⟩
          rcases lt_trichotomy z u with hlt | rfl | hgt
          · exact absurd hc2 (claim2_not_cond2_of_lt hnot_cond2 hlt)
          · exact absurd hc2 hnot_cond2
          · exact absurd hc1 (habove z hgt hhi)
      · rw [ite_eq_right hka_lt]
        have hak : (a : ℤ) ≤ k := not_lt.mp hka_lt
        have hb_cur := hbound hbu hak
        have hfuel' : 1 ≤ fuel := by
          have hpos : 1 ≤ ((u - ((b : ℤ) - (t : ℤ))) + (k - (a : ℤ)) + 1).toNat := by
            have hge1 : (1 : ℤ) ≤ (u - ((b : ℤ) - (t : ℤ))) + (k - (a : ℤ)) + 1 := by omega
            omega
          omega
        by_cases huk : u ≤ k
        · rw [ite_eq_left huk]
          have hinv' : SearchInv t s r a b freq fuel u (u - 1) := by
            refine ⟨hfuel', hua, huas, by omega, by omega, ?_, habove, ?_⟩
            · intro _ _
              exact toNat_lt_of_add_one_eq (by omega) (by omega) hb_cur
            · intro m _ hm1 hm2
              omega
          exact ih hinv'
        · rw [ite_eq_right huk]
          have hku_lt : k < u := not_le.mp huk
          have hkNat_eq : (k.toNat : ℤ) = k := by omega
          dsimp only
          by_cases hviol : ballMaxInt (t : ℤ) ((s : ℤ) - u + k) (r - 1) < freq k.toNat
          · rw [ite_eq_left hviol]
            have hinv' : SearchInv t s r a b freq fuel (u - 1) k := by
              refine ⟨hfuel', by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
              · intro _ _
                exact toNat_lt_of_add_one_eq (by omega) (by omega) hb_cur
              · intro u' hu'1 hu'2
                rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hu'1) with rfl | hgt
                · intro hc1
                  have hle := hc1 k.toNat (by omega) (by omega)
                  rw [sub_add_cancel, hkNat_eq] at hle
                  omega
                · exact habove u' (by omega) hu'2
              · intro m ha hm1 hm2
                exact (hchecked m ha hm1 (by omega)).trans
                  (ballMaxInt_mono_right (t : ℤ) (by omega) (r - 1))
            exact ih hinv'
          · rw [ite_eq_right hviol]
            have hinv' : SearchInv t s r a b freq fuel u (k - 1) := by
              refine ⟨hfuel', hua, huas, by omega, by omega, ?_, habove, ?_⟩
              · intro _ _
                exact toNat_lt_of_add_one_eq (by omega) (by omega) hb_cur
              · intro m ha hm1 hm2
                rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hm1) with hmk | hgt
                · have hm_eq : m = k.toNat := by omega
                  subst hm_eq
                  rw [hkNat_eq]
                  exact not_lt.mp hviol
                · exact hchecked m ha (by omega) hm2
            exact ih hinv'

/-- Soundness of `optimizedFindSatisfiedValue`: any returned `some u` satisfies
`SatisfiesReconConditions`. -/
theorem optimizedFindSatisfiedValue_eq_some_implies {t s r a b : ℕ} {freq : ℕ → ℕ} {u : ℤ}
    (h : optimizedFindSatisfiedValue t s r a b freq = some u) :
    SatisfiesReconConditions t s r a b freq u :=
  (optimizedSearchAux_sound_and_complete (searchInv_init t s r a b freq)).1 u h

/-- Completeness of `optimizedFindSatisfiedValue` whenever any satisfying candidate exists. -/
theorem exists_optimizedFindSatisfiedValue_eq_some {t s r a b : ℕ} {freq : ℕ → ℕ}
    (hex : ∃ u : ℤ, SatisfiesReconConditions t s r a b freq u) :
    ∃ u : ℤ, optimizedFindSatisfiedValue t s r a b freq = some u :=
  (optimizedSearchAux_sound_and_complete (searchInv_init t s r a b freq)).2 hex

/-- Exact characterization of `optimizedFindSatisfiedValue` under uniqueness of the satisfying
candidate. -/
theorem optimizedFindSatisfiedValue_eq_some_of_unique {t s r a b : ℕ} {freq : ℕ → ℕ}
    (huniq : ∃! u : ℤ, SatisfiesReconConditions t s r a b freq u) (u : ℤ) :
    optimizedFindSatisfiedValue t s r a b freq = some u ↔
      SatisfiesReconConditions t s r a b freq u := by
  constructor
  · exact optimizedFindSatisfiedValue_eq_some_implies
  · intro hu
    rcases exists_optimizedFindSatisfiedValue_eq_some ⟨u, hu⟩ with ⟨u', hu'⟩
    have hu'_sat : SatisfiesReconConditions t s r a b freq u' :=
      optimizedFindSatisfiedValue_eq_some_implies hu'
    rcases huniq with ⟨w, _, hw⟩
    have heq : u' = u := (hw u' hu'_sat).trans (hw u hu).symm
    rwa [← heq]

/-- Under uniqueness, `optimizedFindSatisfiedValue` and `naiveFindSatisfiedValue` return the
exact same result. -/
theorem optimizedFindSatisfiedValue_eq_naive_of_unique {t s r a b : ℕ} {freq : ℕ → ℕ}
    (huniq : ∃! u : ℤ, SatisfiesReconConditions t s r a b freq u) :
    optimizedFindSatisfiedValue t s r a b freq = naiveFindSatisfiedValue t s r a b freq := by
  rcases huniq with ⟨u, hu, hu_uniq⟩
  have h1 : optimizedFindSatisfiedValue t s r a b freq = some u :=
    (optimizedFindSatisfiedValue_eq_some_of_unique ⟨u, hu, hu_uniq⟩ u).mpr hu
  have h2 : naiveFindSatisfiedValue t s r a b freq = some u :=
    (naiveFindSatisfiedValue_eq_some_of_unique ⟨u, hu, hu_uniq⟩ u).mpr hu
  exact h1.trans h2.symm

end Algorithm5OptimizedSearch

section Algorithm3Reconstruction

/-- Minimum element of a list of natural numbers (returning `0` on `[]`). -/
def listMin : List ℕ → ℕ
  | [] => 0
  | x :: xs => xs.foldl min x

/-- Maximum element of a list of natural numbers (returning `0` on `[]`). -/
def listMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => xs.foldl max x

private theorem foldl_min_bounds (init : ℕ) (xs : List ℕ) :
    (∀ y ∈ init :: xs, xs.foldl min init ≤ y) ∧ xs.foldl min init ∈ init :: xs := by
  induction xs generalizing init with
  | nil =>
    simp
  | cons x xs ih =>
    rcases ih (min init x) with ⟨hle, hmem⟩
    have hinit : min init x ≤ init := min_le_left init x
    have hx : min init x ≤ x := min_le_right init x
    refine ⟨?_, ?_⟩
    · intro y hy
      simp only [List.foldl_cons]
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | hy'
      · exact (hle _ (List.mem_cons_self ..)).trans hinit
      · exact (hle _ (List.mem_cons_self ..)).trans hx
      · exact hle y (List.mem_cons_of_mem _ hy')
    · simp only [List.foldl_cons]
      simp only [List.mem_cons] at hmem ⊢
      rcases hmem with heq | hmem'
      · by_cases hix : init ≤ x
        · left
          omega
        · right; left
          omega
      · right; right; exact hmem'

private theorem foldl_max_bounds (init : ℕ) (xs : List ℕ) :
    (∀ y ∈ init :: xs, y ≤ xs.foldl max init) ∧ xs.foldl max init ∈ init :: xs := by
  induction xs generalizing init with
  | nil =>
    simp
  | cons x xs ih =>
    rcases ih (max init x) with ⟨hle, hmem⟩
    have hinit : init ≤ max init x := le_max_left init x
    have hx : x ≤ max init x := le_max_right init x
    refine ⟨?_, ?_⟩
    · intro y hy
      simp only [List.foldl_cons]
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | hy'
      · exact hinit.trans (hle _ (List.mem_cons_self ..))
      · exact hx.trans (hle _ (List.mem_cons_self ..))
      · exact hle y (List.mem_cons_of_mem _ hy')
    · simp only [List.foldl_cons]
      simp only [List.mem_cons] at hmem ⊢
      rcases hmem with heq | hmem'
      · by_cases hix : init ≤ x
        · right; left
          omega
        · left
          omega
      · right; right; exact hmem'

/-- Every element of a nonempty list `l` lies between `listMin l` and `listMax l`. -/
theorem mem_bounds_listMin_listMax {l : List ℕ} (hl : l ≠ []) {y : ℕ} (hy : y ∈ l) :
    listMin l ≤ y ∧ y ≤ listMax l := by
  rcases List.exists_cons_of_ne_nil hl with ⟨x, xs, rfl⟩
  exact ⟨(foldl_min_bounds x xs).1 y hy, (foldl_max_bounds x xs).1 y hy⟩

/-- For any nonempty list `l`, `listMin l` belongs to `l`. -/
theorem listMin_mem {l : List ℕ} (hl : l ≠ []) : listMin l ∈ l := by
  rcases List.exists_cons_of_ne_nil hl with ⟨x, xs, rfl⟩
  exact (foldl_min_bounds x xs).2

/-- For any nonempty list `l`, `listMax l` belongs to `l`. -/
theorem listMax_mem {l : List ℕ} (hl : l ≠ []) : listMax l ∈ l := by
  rcases List.exists_cons_of_ne_nil hl with ⟨x, xs, rfl⟩
  exact (foldl_max_bounds x xs).2

/-- For any nonempty list `l`, `listMin l ≤ listMax l`. -/
theorem listMin_le_listMax {l : List ℕ} (hl : l ≠ []) : listMin l ≤ listMax l :=
  (mem_bounds_listMin_listMax hl (listMax_mem hl)).1

/-- Lower bound characterization for `listMin` on a nonempty list. -/
theorem le_listMin_iff {l : List ℕ} (hl : l ≠ []) (z : ℕ) :
    z ≤ listMin l ↔ ∀ y ∈ l, z ≤ y :=
  ⟨fun hz _ hy ↦ hz.trans (mem_bounds_listMin_listMax hl hy).1,
   fun hall ↦ hall (listMin l) (listMin_mem hl)⟩

/-- Upper bound characterization for `listMax` on a nonempty list. -/
theorem listMax_le_iff {l : List ℕ} (hl : l ≠ []) (z : ℕ) :
    listMax l ≤ z ↔ ∀ y ∈ l, y ≤ z :=
  ⟨fun hz _ hy ↦ (mem_bounds_listMin_listMax hl hy).2.trans hz,
   fun hall ↦ hall (listMax l) (listMax_mem hl)⟩

/-- Extract the list of `j`-th run lengths across all received sequences `ys`. -/
def coordRunLengths {α : Type*} [DecidableEq α] (ys : List (List α)) (j : ℕ) : List ℕ :=
  ys.map fun y ↦ y.runLengths.getD j 0

/-- For any nonempty sequence list `y₁ :: ys'`, `coordRunLengths (y₁ :: ys') j` is nonempty. -/
theorem coordRunLengths_ne_nil {α : Type*} [DecidableEq α]
    (y₁ : List α) (ys' : List (List α)) (j : ℕ) :
    coordRunLengths (y₁ :: ys') j ≠ [] := by
  simp [coordRunLengths]

/-- Under `checkValid (y₁ :: ys') = true`, every entry of `coordRunLengths (y₁ :: ys') j.1`
is at least `1`, hence so is its minimum. -/
theorem one_le_listMin_coordRunLengths {α : Type*} [DecidableEq α]
    {y₁ : List α} {ys' : List (List α)} (hvalid : checkValid (y₁ :: ys') = true)
    (j : Fin y₁.collapse.length) :
    1 ≤ listMin (coordRunLengths (y₁ :: ys') j.1) := by
  rw [le_listMin_iff (coordRunLengths_ne_nil y₁ ys' j.1)]
  intro v hv
  simp only [coordRunLengths, List.mem_map] at hv
  rcases hv with ⟨y, hy, rfl⟩
  have hlen : j.1 < y.runLengths.length := by
    rw [runLengths_length_eq_of_checkValid hvalid hy]
    exact j.isLt
  rw [List.getD_eq_getElem _ _ hlen]
  exact List.one_le_of_mem_runLengths y (List.getElem_mem hlen)

/-- Reconstruct a single positive run length `u_j : Option ℕ` from the `j`-th run-length sample
`vals` using candidate search subroutine `finder`. -/
def reconstructCoord
    (finder : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → Option ℤ)
    (t s r : ℕ) (vals : List ℕ) : Option ℕ :=
  let a := listMin vals
  let b := listMax vals
  if b ≤ a + s + t then
    if b = a + s + t then
      if 1 ≤ a + s then some (a + s) else none
    else
      match finder t s r a b (freqLookup a b vals) with
      | none => none
      | some z => if 1 ≤ z then some z.toNat else none
  else
    none

/-- Sequence `r` coordinate options `Fin r → Option ℕ` into `Option (Fin r → ℕ)`. -/
def sequenceFinOption : {r : ℕ} → (Fin r → Option ℕ) → Option (Fin r → ℕ)
  | 0, _ => some Fin.elim0
  | _ + 1, f =>
    match f 0, sequenceFinOption (fun i ↦ f i.succ) with
    | some x, some xs => some (Fin.cons x xs)
    | _, _ => none

/-- `sequenceFinOption f = some g` whenever `f j = some (g j)` for every `j`. -/
theorem sequenceFinOption_eq_some {r : ℕ} {f : Fin r → Option ℕ} {g : Fin r → ℕ}
    (h : ∀ j : Fin r, f j = some (g j)) :
    sequenceFinOption f = some g := by
  induction r with
  | zero =>
    simp only [sequenceFinOption, Option.some.injEq]
    funext j
    exact Fin.elim0 j
  | succ r ih =>
    simp only [sequenceFinOption]
    rw [h 0, ih (fun i ↦ h i.succ)]
    simp only [Option.some.injEq]
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ i => rfl

/-- Generic sequence reconstruction algorithm (Algorithm 3) parameterized by a candidate finder
`finder`: validates run formations, reconstructs each coordinate run length `u_j`, and expands
the common Smirnov skeleton `y₁.collapse`. -/
def reconstructWith {α : Type*} [DecidableEq α]
    (finder : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → Option ℤ)
    (t s : ℕ) (ys : List (List α)) : Option (List α) :=
  if checkValid ys then
    match ys with
    | [] => none
    | y₁ :: _ =>
      let r := y₁.collapse.length
      (sequenceFinOption fun j : Fin r ↦
        reconstructCoord finder t s r (coordRunLengths ys j.1)).map
        fun u ↦ List.expandRuns y₁.collapse u
  else
    none

/-- Sequence reconstruction instantiated with the naive linear search (`Algorithm 4`). -/
def reconstructNaive {α : Type*} [DecidableEq α]
    (t s : ℕ) (ys : List (List α)) : Option (List α) :=
  reconstructWith naiveFindSatisfiedValue t s ys

/-- Sequence reconstruction instantiated with the repaired two-pointer search (`Algorithm 5`). -/
def reconstructOptimized {α : Type*} [DecidableEq α]
    (t s : ℕ) (ys : List (List α)) : Option (List α) :=
  reconstructWith optimizedFindSatisfiedValue t s ys

/-- Single-coordinate reconstruction correctness for any sound and complete `finder`. -/
theorem reconstructCoord_eq_some
    {finder : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → Option ℤ}
    {t s r : ℕ} {vals : List ℕ} {u : ℕ} (hu_pos : 1 ≤ u)
    (hcond : SatisfiesReconConditions t s r (listMin vals) (listMax vals)
      (freqLookup (listMin vals) (listMax vals) vals) (u : ℤ))
    (hfind : finder t s r (listMin vals) (listMax vals)
      (freqLookup (listMin vals) (listMax vals) vals) = some (u : ℤ)) :
    reconstructCoord finder t s r vals = some u := by
  unfold reconstructCoord
  dsimp only
  set a := listMin vals
  set b := listMax vals
  have hba : b ≤ a + s + t := by
    rcases hcond with ⟨hlo, hhi, _, _⟩
    omega
  rw [ite_eq_left hba]
  by_cases heq : b = a + s + t
  · rw [ite_eq_left heq]
    have hu_eq : (u : ℤ) = (a : ℤ) + (s : ℤ) :=
      eq_of_satisfiesReconConditions_of_eq heq hcond
    have hu_nat : u = a + s := by omega
    have has_pos : 1 ≤ a + s := by omega
    rw [ite_eq_left has_pos]
    exact congrArg some hu_nat.symm
  · rw [ite_eq_right heq, hfind]
    dsimp only
    have hu_int : (1 : ℤ) ≤ (u : ℤ) := by omega
    rw [ite_eq_left hu_int]
    simp

/-- Generic reconstruction theorem for any `finder` matching `SatisfiesReconConditions` under
uniqueness. -/
theorem reconstructWith_eq_some_of_finder {α : Type*} [DecidableEq α]
    {finder : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → Option ℤ}
    (hfinder : ∀ (t s r a b : ℕ) (freq : ℕ → ℕ) (z : ℤ),
      (∃! w : ℤ, SatisfiesReconConditions t s r a b freq w) →
      SatisfiesReconConditions t s r a b freq z →
      finder t s r a b freq = some z)
    {t s : ℕ} {y₁ : List α} {ys' : List (List α)}
    (hvalid : checkValid (y₁ :: ys') = true)
    (u : Combinatorics.PosRunTuple y₁.collapse.length)
    (hcond : ∀ j : Fin y₁.collapse.length,
      let vals := coordRunLengths (y₁ :: ys') j.1
      SatisfiesReconConditions t s y₁.collapse.length (listMin vals) (listMax vals)
        (freqLookup (listMin vals) (listMax vals) vals) (u.1 j : ℤ))
    (huniq : ∀ j : Fin y₁.collapse.length,
      let vals := coordRunLengths (y₁ :: ys') j.1
      ∃! z : ℤ, SatisfiesReconConditions t s y₁.collapse.length (listMin vals) (listMax vals)
        (freqLookup (listMin vals) (listMax vals) vals) z) :
    reconstructWith finder t s (y₁ :: ys') = some (List.expandRuns y₁.collapse u.1) := by
  unfold reconstructWith
  rw [ite_eq_left hvalid]
  dsimp only
  have hseq :
      (sequenceFinOption fun j : Fin y₁.collapse.length ↦
        reconstructCoord finder t s y₁.collapse.length
          (coordRunLengths (y₁ :: ys') j.1)) = some u.1 := by
    refine sequenceFinOption_eq_some fun j ↦ ?_
    exact reconstructCoord_eq_some (u.2 j) (hcond j)
      (hfinder _ _ _ _ _ _ (u.1 j : ℤ) (huniq j) (hcond j))
  rw [hseq]
  rfl

/-- Main reconstruction theorem for both `reconstructNaive` and `reconstructOptimized`: when the
received sequences pass `checkValid` and the coordinatewise conditions have unique solutions
matching `u : Combinatorics.PosRunTuple y₁.collapse.length`, both algorithms reconstruct
`List.expandRuns y₁.collapse u.1`. -/
theorem reconstructWith_eq_some {α : Type*} [DecidableEq α]
    {t s : ℕ} {y₁ : List α} {ys' : List (List α)}
    (hvalid : checkValid (y₁ :: ys') = true)
    (u : Combinatorics.PosRunTuple y₁.collapse.length)
    (hcond : ∀ j : Fin y₁.collapse.length,
      let vals := coordRunLengths (y₁ :: ys') j.1
      SatisfiesReconConditions t s y₁.collapse.length (listMin vals) (listMax vals)
        (freqLookup (listMin vals) (listMax vals) vals) (u.1 j : ℤ))
    (huniq : ∀ j : Fin y₁.collapse.length,
      let vals := coordRunLengths (y₁ :: ys') j.1
      ∃! z : ℤ, SatisfiesReconConditions t s y₁.collapse.length (listMin vals) (listMax vals)
        (freqLookup (listMin vals) (listMax vals) vals) z) :
    reconstructNaive t s (y₁ :: ys') = some (List.expandRuns y₁.collapse u.1) ∧
      reconstructOptimized t s (y₁ :: ys') = some (List.expandRuns y₁.collapse u.1) := by
  refine ⟨?_, ?_⟩
  · exact reconstructWith_eq_some_of_finder
      (fun _ _ _ _ _ _ z hu hz ↦ (naiveFindSatisfiedValue_eq_some_of_unique hu z).mpr hz)
      hvalid u hcond huniq
  · exact reconstructWith_eq_some_of_finder
      (fun _ _ _ _ _ _ z hu hz ↦ (optimizedFindSatisfiedValue_eq_some_of_unique hu z).mpr hz)
      hvalid u hcond huniq

/-- Variant of `reconstructWith_eq_some` stated for an arbitrary list `ys` decomposed as
`ys = y₁ :: ys'`. -/
theorem reconstructWith_eq_some_of_eq {α : Type*} [DecidableEq α]
    {t s : ℕ} {ys : List (List α)} {y₁ : List α} {ys' : List (List α)}
    (hys : ys = y₁ :: ys') (hvalid : checkValid ys = true)
    (u : Combinatorics.PosRunTuple y₁.collapse.length)
    (hcond : ∀ j : Fin y₁.collapse.length,
      let vals := coordRunLengths ys j.1
      SatisfiesReconConditions t s y₁.collapse.length (listMin vals) (listMax vals)
        (freqLookup (listMin vals) (listMax vals) vals) (u.1 j : ℤ))
    (huniq : ∀ j : Fin y₁.collapse.length,
      let vals := coordRunLengths ys j.1
      ∃! z : ℤ, SatisfiesReconConditions t s y₁.collapse.length (listMin vals) (listMax vals)
        (freqLookup (listMin vals) (listMax vals) vals) z) :
    reconstructNaive t s ys = some (List.expandRuns y₁.collapse u.1) ∧
      reconstructOptimized t s ys = some (List.expandRuns y₁.collapse u.1) := by
  subst hys
  exact reconstructWith_eq_some hvalid u hcond huniq

/-- Single-algorithm corollary of `reconstructWith_eq_some` for `reconstructNaive`. -/
theorem reconstructNaive_eq_some {α : Type*} [DecidableEq α]
    {t s : ℕ} {y₁ : List α} {ys' : List (List α)}
    (hvalid : checkValid (y₁ :: ys') = true)
    (u : Combinatorics.PosRunTuple y₁.collapse.length)
    (hcond : ∀ j : Fin y₁.collapse.length,
      let vals := coordRunLengths (y₁ :: ys') j.1
      SatisfiesReconConditions t s y₁.collapse.length (listMin vals) (listMax vals)
        (freqLookup (listMin vals) (listMax vals) vals) (u.1 j : ℤ))
    (huniq : ∀ j : Fin y₁.collapse.length,
      let vals := coordRunLengths (y₁ :: ys') j.1
      ∃! z : ℤ, SatisfiesReconConditions t s y₁.collapse.length (listMin vals) (listMax vals)
        (freqLookup (listMin vals) (listMax vals) vals) z) :
    reconstructNaive t s (y₁ :: ys') = some (List.expandRuns y₁.collapse u.1) :=
  (reconstructWith_eq_some hvalid u hcond huniq).1

/-- Single-algorithm corollary of `reconstructWith_eq_some` for `reconstructOptimized`. -/
theorem reconstructOptimized_eq_some {α : Type*} [DecidableEq α]
    {t s : ℕ} {y₁ : List α} {ys' : List (List α)}
    (hvalid : checkValid (y₁ :: ys') = true)
    (u : Combinatorics.PosRunTuple y₁.collapse.length)
    (hcond : ∀ j : Fin y₁.collapse.length,
      let vals := coordRunLengths (y₁ :: ys') j.1
      SatisfiesReconConditions t s y₁.collapse.length (listMin vals) (listMax vals)
        (freqLookup (listMin vals) (listMax vals) vals) (u.1 j : ℤ))
    (huniq : ∀ j : Fin y₁.collapse.length,
      let vals := coordRunLengths (y₁ :: ys') j.1
      ∃! z : ℤ, SatisfiesReconConditions t s y₁.collapse.length (listMin vals) (listMax vals)
        (freqLookup (listMin vals) (listMax vals) vals) z) :
    reconstructOptimized t s (y₁ :: ys') = some (List.expandRuns y₁.collapse u.1) :=
  (reconstructWith_eq_some hvalid u hcond huniq).2

end Algorithm3Reconstruction

section ConcreteWitnesses

/-- Concrete end-to-end binary channel witness for `(t, s) = (1, 1)` and `r = 2` runs:
`M = 5` distinct variable-length received words all lie in `List.stickyInsdelBall 1 1 x` for
`x = [false, false, false, true, true]`, and both `reconstructNaive` and
`reconstructOptimized` uniquely recover `x` (exercising both `b_j = a_j + s + t` and the
non-trivial two-pointer search where `u = 4` fails Condition 1 and `u = 3` succeeds). -/
theorem reconstruct_witness_bool :
    let x : List Bool := [false, false, false, true, true]
    let ys : List (List Bool) :=
      [[false, false, false, true, true],
       [false, false, false, false, true, true],
       [false, false, false, true, true, true],
       [false, false, false, true],
       [false, false, false, false, true]]
    ys.Nodup ∧ ys.length = 5 ∧ (∀ y ∈ ys, y ∈ List.stickyInsdelBall 1 1 x) ∧
      reconstructNaive 1 1 ys = some x ∧
      reconstructOptimized 1 1 ys = some x := by
  dsimp only
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  intro y hy
  rw [List.mem_stickyInsdelBall_iff_isStickyInsdelReachable]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact List.isStickyInsdelReachable_self 1 1 _
  · refine ⟨1, 0, [false, false, false, false, true, true], le_rfl, Nat.zero_le _, ?_, .refl _⟩
    exact .step (.here false [false, false, true, true]) (.refl _)
  · refine ⟨1, 0, [false, false, false, true, true, true], le_rfl, Nat.zero_le _, ?_, .refl _⟩
    exact .step (.cons false (.cons false (.cons false (.here true [true])))) (.refl _)
  · refine ⟨0, 1, [false, false, false, true, true], Nat.zero_le _, le_rfl, .refl _, ?_⟩
    exact .step (.cons false (.cons false (.cons false (.here true [])))) (.refl _)
  · refine ⟨1, 1, [false, false, false, false, true, true], le_rfl, le_rfl, ?_, ?_⟩
    · exact .step (.here false [false, false, true, true]) (.refl _)
    · exact .step
        (.cons false (.cons false (.cons false (.cons false (.here true []))))) (.refl _)

/-- Concrete negative witness for `checkValid`: sequences with strictly fewer runs whose run
symbols match a prefix of the first sequence's formation are rejected. -/
theorem checkValid_prefix_collapse_witness_bool :
    checkValid [[false, true], [false, false]] = false ∧
      reconstructNaive 1 1 [[false, true], [false, false]] = none ∧
      reconstructOptimized 1 1 [[false, true], [false, false]] = none := by
  decide

/-- Concrete witness for the repaired two-pointer search at `s = 0` (`a = 1, b = 1, t = 1, r = 2`):
`optimizedFindSatisfiedValue` terminates cleanly and matches `naiveFindSatisfiedValue` both
when a unique valid run length exists and when Condition 2 is violated. -/
theorem optimizedFindSatisfiedValue_zero_s_witness :
    optimizedFindSatisfiedValue 1 0 2 1 1 (fun k ↦ if k = 1 then 1 else 0) = some 1 ∧
      optimizedFindSatisfiedValue 1 0 2 1 2 (fun k ↦ if k = 2 then 3 else 0) = none := by
  decide

/-- Concrete witness directly instantiating Claim 3 (`claim1_not_cond1_of_gt`) at
`(t, s, r, a) = (2, 2, 3, 1)`, `α = 3`, `u = 4`. -/
theorem claim3_witness_bool :
    let freq : ℕ → ℕ := fun k ↦ if k = 1 then 11 else 0
    ¬ SatisfiesCond1 2 2 3 1 freq 4 := by
  intro freq
  refine claim1_not_cond1_of_gt (α := 3) (u := 4) ?_ (by omega)
  rw [← decideCond1_eq_true_iff]
  decide

/-- Concrete witness directly instantiating Claim 4 (`claim2_not_cond2_of_lt`) at
`(t, s, r, b) = (1, 0, 2, 2)`, `β = 1`, `u = 0`. -/
theorem claim4_witness_bool :
    let freq : ℕ → ℕ := fun k ↦ if k = 2 then 3 else 0
    ¬ SatisfiesCond2 1 0 2 2 freq 0 := by
  intro freq
  refine claim2_not_cond2_of_lt (β := 1) (u := 0) ?_ (by omega)
  rw [← decideCond2_eq_true_iff]
  decide

end ConcreteWitnesses

end Papers.arxiv_2504_19363
