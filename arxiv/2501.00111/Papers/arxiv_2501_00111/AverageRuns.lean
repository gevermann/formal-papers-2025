module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Cunha, Mário Medina, "Binary Jumbled
   Indexing: Suffix tree histogram", arXiv:2501.00111, https://arxiv.org/abs/2501.00111.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.BitString
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2501_00111.SuffixTreeAlgorithm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic

/-!
# Theorem 1: Exact Distribution, Average Number of Runs, and Second Moment

This module formalizes Theorem 1 and the first/second-moment analysis in Section 4
(`main.tex:875-906`) of Luís Cunha and Mário Medina,
*Binary Jumbled Indexing: Suffix tree histogram* (`arXiv:2501.00111`), including:

- The exact distribution of the number of runs of `1`s (`ρ`) over `{0, 1}^n`:
  `#{w ∈ {0, 1}^n | numOneRuns w = r} = (n + 1).choose (2 * r)` (`card_words_with_numOneRuns`),
  proved via the padded-transition bijection, together with the exact stars-and-bars formula from
  Theorem 1's proof (`stars_and_bars_eq_choose`, `main.tex:888`).
- The exact maximum number of runs of `1`s (`numOneRuns_le_half_succ`,
  `exists_numOneRuns_eq_half_succ`), equal to `⌊(n + 1) / 2⌋` (with concrete witness `101` at
  `n = 3` refuting the proof's `n / 2` bound for odd `n`, `main.tex:893`).
- **Theorem 1 (`thm:averageruns`, Case-1 formalization note + sharp repair)**: the exact average
  number of runs of `1`s over `{0, 1}^n` (`averageOneRuns n`, proved equal to the expectation
  under `Cslib.BitString.uniformList n`) is `(n + 1) / 4` for every `n ≥ 1` (`averageOneRuns_eq`),
  never `n / 4` (`averageOneRuns_ne_div_four`), while `averageOneRuns n / n → 1 / 4`
  (`tendsto_averageOneRuns_div`) and `averageOneRuns =Θ(n)` (`averageOneRuns_isTheta`).
- **Average-case quadratic complexity for `JBM2017` (`main.tex:901-905`)**:
  exact second moment `𝔼[ρ^2] = (n + 1)(n + 2) / 16` (`averageOneRunsSq_eq`),
  `averageOneRunsSq_isTheta`, and `𝔼[ρ(ρ + 1) / 2] = (n + 1)(n + 6) / 32`
  (`averageJbm2017Pairs_eq`). The `SFTree` collision and `Θ(n^2)` analysis lives in
  `AverageComplexity.lean`.
-/

public section

namespace Papers.arxiv_2501_00111

open scoped BigOperators
open Filter Asymptotics

/-! ### Exact Distribution of Runs of `1`s via Padded Transitions -/

/-- The bit of `w : Fin n → Bool` padded with sentinel `false` at positions `0` and `n + 1`. -/
private def paddedBit {n : ℕ} (w : Fin n → Bool) (k : ℕ) : Bool :=
  if h : 1 ≤ k ∧ k ≤ n then w ⟨k - 1, by omega⟩ else false

/-- The set of bit-transition positions `i ∈ Fin (n + 1)` where
`paddedBit w i ≠ paddedBit w (i + 1)`. -/
private def transitionSet {n : ℕ} (w : Fin n → Bool) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i : Fin (n + 1) ↦ paddedBit w i.1 ≠ paddedBit w (i.1 + 1)

/-- Reconstructing `w : Fin n → Bool` from a transition set `S ⊆ Fin (n + 1)` by prefix parity. -/
private def wordOfTransitionSet {n : ℕ} (S : Finset (Fin (n + 1))) : Fin n → Bool :=
  fun j ↦ decide ((S.filter fun i : Fin (n + 1) ↦ i.1 ≤ j.1).card % 2 = 1)

/-- Parity of the number of transitions strictly before `k` equals `paddedBit w k`. -/
private theorem card_transitionSet_lt_mod_two {n : ℕ} (w : Fin n → Bool) {k : ℕ}
    (hk : k ≤ n + 1) :
    ((transitionSet w).filter fun i : Fin (n + 1) ↦ i.1 < k).card % 2 =
      if paddedBit w k then 1 else 0 := by
  induction k with
  | zero =>
    simp [paddedBit]
  | succ m ih =>
    have hlt : m < n + 1 := by omega
    have hsplit :
        ((transitionSet w).filter fun i : Fin (n + 1) ↦ i.1 < m + 1) =
        if paddedBit w m ≠ paddedBit w (m + 1) then
          insert ⟨m, hlt⟩ ((transitionSet w).filter fun i : Fin (n + 1) ↦ i.1 < m)
        else
          (transitionSet w).filter fun i : Fin (n + 1) ↦ i.1 < m := by
      split_ifs with hne
      · ext i
        simp only [Finset.mem_filter, Finset.mem_insert, transitionSet, Finset.mem_univ, true_and,
          Fin.ext_iff]
        constructor
        · rintro ⟨ht, hilt⟩
          by_cases him : i.1 = m
          · exact Or.inl him
          · exact Or.inr ⟨ht, by omega⟩
        · rintro (rfl | ⟨ht, hilt⟩)
          · exact ⟨hne, Nat.lt_succ_self _⟩
          · exact ⟨ht, Nat.lt_succ_of_lt hilt⟩
      · ext i
        simp only [Finset.mem_filter, transitionSet, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨ht, hilt⟩
          refine ⟨ht, ?_⟩
          by_contra hge
          have him : i.1 = m := by omega
          rw [him] at ht
          exact hne ht
        · rintro ⟨ht, hilt⟩
          exact ⟨ht, Nat.lt_succ_of_lt hilt⟩
    have hnm : (⟨m, hlt⟩ : Fin (n + 1)) ∉
        (transitionSet w).filter (fun i : Fin (n + 1) ↦ i.1 < m) := by
      simp
    have hih := ih (by omega)
    rw [hsplit]
    by_cases hne : paddedBit w m ≠ paddedBit w (m + 1)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hne), Finset.card_insert_of_notMem hnm]
      cases hm1 : paddedBit w m <;> cases hm2 : paddedBit w (m + 1) <;>
        simp [hm1, hm2] at hne hih ⊢ <;> omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
      have hEq : paddedBit w m = paddedBit w (m + 1) := not_not.mp hne
      rwa [← hEq]

/-- `wordOfTransitionSet` is a left inverse to `transitionSet`. -/
private theorem wordOfTransitionSet_transitionSet {n : ℕ} (w : Fin n → Bool) :
    wordOfTransitionSet (transitionSet w) = w := by
  funext j
  unfold wordOfTransitionSet
  have hlt := card_transitionSet_lt_mod_two w (k := j.1 + 1) (by omega)
  have hfilt : ((transitionSet w).filter fun i : Fin (n + 1) ↦ i.1 ≤ j.1) =
      ((transitionSet w).filter fun i : Fin (n + 1) ↦ i.1 < j.1 + 1) := by
    ext i; simp only [Finset.mem_filter, Nat.lt_succ_iff]
  rw [hfilt, hlt]
  have hpad : paddedBit w (j.1 + 1) = w j := by
    unfold paddedBit
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    congr 1
  rw [hpad]
  cases w j <;> decide

/-- `transitionSet` is a left inverse to `wordOfTransitionSet` on even-cardinality sets. -/
private theorem transitionSet_wordOfTransitionSet {n : ℕ} {S : Finset (Fin (n + 1))}
    (heven : Even S.card) :
    transitionSet (wordOfTransitionSet S) = S := by
  have hpad_eq : ∀ k ≤ n + 1,
      paddedBit (wordOfTransitionSet S) k =
        decide ((S.filter fun i : Fin (n + 1) ↦ i.1 < k).card % 2 = 1) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [paddedBit]
    · by_cases hkn : k ≤ n
      · unfold paddedBit
        rw [dite_eq_left_of_eq_true (eq_true (by omega))]
        unfold wordOfTransitionSet
        have hfilt : (S.filter fun i : Fin (n + 1) ↦ i.1 ≤ k - 1) =
            S.filter fun i : Fin (n + 1) ↦ i.1 < k := by
          ext i
          simp only [Finset.mem_filter]
          exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        rw [hfilt]
      · have hkeq : k = n + 1 := by omega
        subst hkeq
        have hpad0 : paddedBit (wordOfTransitionSet S) (n + 1) = false := by
          unfold paddedBit
          rw [dite_eq_right_of_eq_false (eq_false (by omega))]
        rw [hpad0]
        have hall : (S.filter fun i : Fin (n + 1) ↦ i.1 < n + 1) = S :=
          Finset.filter_true_of_mem fun i _ ↦ i.isLt
        rw [hall]
        rcases heven with ⟨m, hm⟩
        have hmod : S.card % 2 = 0 := by omega
        simp [hmod]
  ext i
  simp only [transitionSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hpad_eq i.1 (by omega), hpad_eq (i.1 + 1) (by omega)]
  have hsplit : (S.filter fun j : Fin (n + 1) ↦ j.1 < i.1 + 1) =
      if i ∈ S then insert i (S.filter fun j : Fin (n + 1) ↦ j.1 < i.1)
      else S.filter fun j : Fin (n + 1) ↦ j.1 < i.1 := by
    split_ifs with hi
    · ext j
      simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hj, hlt⟩
        by_cases hje : j.1 = i.1
        · exact Or.inl hje
        · exact Or.inr ⟨hj, by omega⟩
      · rintro (hje | ⟨hj, hlt⟩)
        · have : j = i := Fin.ext hje
          subst this; exact ⟨hi, Nat.lt_succ_self _⟩
        · exact ⟨hj, Nat.lt_succ_of_lt hlt⟩
    · ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hj, hlt⟩
        refine ⟨hj, ?_⟩
        by_contra hge
        have : j = i := Fin.ext (by omega)
        subst this; exact hi hj
      · rintro ⟨hj, hlt⟩
        exact ⟨hj, Nat.lt_succ_of_lt hlt⟩
  have hnm : i ∉ S.filter (fun j : Fin (n + 1) ↦ j.1 < i.1) := by simp
  rw [hsplit]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, iff_true]
    rw [Finset.card_insert_of_notMem hnm]
    set c := (S.filter fun j : Fin (n + 1) ↦ j.1 < i.1).card
    intro hEq
    have hiff : (c % 2 = 1) ↔ ((c + 1) % 2 = 1) := by
      simpa using congrArg (· = true) hEq
    rcases Nat.mod_two_eq_zero_or_one c with hm | hm
    · have h1 : (c + 1) % 2 = 1 := by omega
      have := hiff.mpr h1
      omega
    · have h1 : (c + 1) % 2 = 0 := by omega
      have := hiff.mp hm
      omega
  · simp [hi]

/-- The cardinality of `transitionSet w` is exactly `2 * numOneRuns (List.ofFn w)`. -/
private theorem card_transitionSet_eq_two_mul_numOneRuns {n : ℕ} (w : Fin n → Bool) :
    (transitionSet w).card = 2 * numOneRuns (List.ofFn w) := by
  let upSet := Finset.univ.filter fun i : Fin (n + 1) ↦
    paddedBit w i.1 = false ∧ paddedBit w (i.1 + 1) = true
  let downSet := Finset.univ.filter fun i : Fin (n + 1) ↦
    paddedBit w i.1 = true ∧ paddedBit w (i.1 + 1) = false
  have hpart : transitionSet w = upSet ∪ downSet := by
    ext i
    simp only [transitionSet, upSet, downSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases paddedBit w i.1 <;> cases paddedBit w (i.1 + 1) <;> simp
  have hdisj : Disjoint upSet downSet := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [upSet, downSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.1] at h2
    exact Bool.noConfusion h2.1
  have hbal : ∀ k ≤ n + 1,
      (upSet.filter fun i : Fin (n + 1) ↦ i.1 < k).card =
      (downSet.filter fun i : Fin (n + 1) ↦ i.1 < k).card +
        if paddedBit w k then 1 else 0 := by
    intro k hk
    induction k with
    | zero => simp [paddedBit]
    | succ m ih =>
      have hlt : m < n + 1 := by omega
      have hih := ih (by omega)
      have hstep_set : ∀ (P : Fin (n + 1) → Prop) [DecidablePred P],
          ((Finset.univ.filter P).filter fun i : Fin (n + 1) ↦ i.1 < m + 1).card =
          ((Finset.univ.filter P).filter fun i : Fin (n + 1) ↦ i.1 < m).card +
            if P ⟨m, hlt⟩ then 1 else 0 := by
        intro P _
        have hEq : ((Finset.univ.filter P).filter fun i : Fin (n + 1) ↦ i.1 < m + 1) =
            if P ⟨m, hlt⟩ then
              insert ⟨m, hlt⟩ ((Finset.univ.filter P).filter fun i : Fin (n + 1) ↦ i.1 < m)
            else
              (Finset.univ.filter P).filter fun i : Fin (n + 1) ↦ i.1 < m := by
          split_ifs with hPm
          · ext i
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and, Fin.ext_iff]
            constructor
            · rintro ⟨hp, hilt⟩
              by_cases him : i.1 = m
              · exact Or.inl him
              · exact Or.inr ⟨hp, by omega⟩
            · rintro (him | ⟨hp, hilt⟩)
              · have : i = ⟨m, hlt⟩ := Fin.ext him
                subst this; exact ⟨hPm, Nat.lt_succ_self _⟩
              · exact ⟨hp, Nat.lt_succ_of_lt hilt⟩
          · ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hp, hilt⟩
              refine ⟨hp, ?_⟩
              by_contra hge
              have : i = ⟨m, hlt⟩ := Fin.ext (by dsimp; omega)
              subst this; exact hPm hp
            · rintro ⟨hp, hilt⟩
              exact ⟨hp, Nat.lt_succ_of_lt hilt⟩
        have hnm : (⟨m, hlt⟩ : Fin (n + 1)) ∉
            (Finset.univ.filter P).filter (fun i : Fin (n + 1) ↦ i.1 < m) := by simp
        rw [hEq]
        split_ifs with hPm
        · rw [Finset.card_insert_of_notMem hnm]
        · simp
      have hu := hstep_set (fun i : Fin (n + 1) ↦
        paddedBit w i.1 = false ∧ paddedBit w (i.1 + 1) = true)
      have hd := hstep_set (fun i : Fin (n + 1) ↦
        paddedBit w i.1 = true ∧ paddedBit w (i.1 + 1) = false)
      change ((Finset.univ.filter _).filter _).card =
        ((Finset.univ.filter _).filter _).card + _
      rw [hu, hd]
      dsimp only [upSet, downSet] at hih
      cases hm1 : paddedBit w m <;> cases hm2 : paddedBit w (m + 1)
      · simp [hm1] at hih ⊢; omega
      · simp [hm1] at hih ⊢; omega
      · simp [hm1] at hih ⊢; omega
      · simp [hm1] at hih ⊢; omega
  have hup_eq_down : upSet.card = downSet.card := by
    have h := hbal (n + 1) (le_refl _)
    have h1 : (upSet.filter fun i : Fin (n + 1) ↦ i.1 < n + 1) = upSet :=
      Finset.filter_true_of_mem fun i _ ↦ i.isLt
    have h2 : (downSet.filter fun i : Fin (n + 1) ↦ i.1 < n + 1) = downSet :=
      Finset.filter_true_of_mem fun i _ ↦ i.isLt
    have hp : paddedBit w (n + 1) = false := by
      unfold paddedBit
      rw [dite_eq_right_of_eq_false (eq_false (by omega))]
    rw [h1, h2, hp] at h
    simpa using h
  have hup_eq_runs : upSet.card = numOneRuns (List.ofFn w) := by
    rw [numOneRuns_eq_card_starts, List.length_ofFn]
    refine Finset.card_bij (fun (i : Fin (n + 1)) _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hilt : i.1 < n := by
        by_contra hge
        have hpad : paddedBit w (i.1 + 1) = false := by
          unfold paddedBit
          rw [dite_eq_right_of_eq_false (eq_false (by omega))]
        rw [hpad] at hi
        exact Bool.noConfusion hi.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hilt, ?_, ?_⟩
      · rw [List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hilt)]
        have hpad : paddedBit w (i.1 + 1) = w ⟨i.1, hilt⟩ := by
          unfold paddedBit
          rw [dite_eq_left_of_eq_true (eq_true (by omega))]
          simp
        rw [← hpad, hi.2]
      · by_cases hi0 : i.1 = 0
        · exact Or.inl hi0
        · right
          rw [List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true (by omega))]
          have hpad : paddedBit w i.1 = w ⟨i.1 - 1, by omega⟩ := by
            unfold paddedBit
            rw [dite_eq_left_of_eq_true (eq_true (by omega))]
          rw [← hpad, hi.1]
          simp
    · intro i₁ _ i₂ _ hEq
      exact Fin.ext hEq
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rcases hj with ⟨hjlt, hjtrue, hjstart⟩
      refine ⟨⟨j, by omega⟩, ?_, rfl⟩
      simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rcases hjstart with rfl | hprev
        · simp [paddedBit]
        · by_cases hj0 : j = 0
          · subst hj0; simp [paddedBit]
          · unfold paddedBit
            rw [dite_eq_left_of_eq_true (eq_true (by omega))]
            rw [List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true (by omega))] at hprev
            cases hval : w ⟨j - 1, by omega⟩
            · rfl
            · exact (hprev (by simp [hval])).elim
      · unfold paddedBit
        rw [dite_eq_left_of_eq_true (eq_true (by omega))]
        rw [List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hjlt)] at hjtrue
        simpa using Option.some.inj hjtrue
  rw [hpart, Finset.card_union_of_disjoint hdisj, ← hup_eq_down, hup_eq_runs]
  omega

/-- Exact combinatorial distribution of the number of runs of `1`s: for all `n, r : ℕ`, the
number of binary strings of length `n` with exactly `r` runs of `1`s is `Nat.choose (n + 1) (2 * r)`
(refining Theorem 1's proof, `main.tex:882-895`). -/
theorem card_words_with_numOneRuns (n r : ℕ) :
    (Finset.univ.filter fun w : Fin n → Bool ↦ numOneRuns (List.ofFn w) = r).card =
      (n + 1).choose (2 * r) := by
  have hpow : (Finset.powersetCard (2 * r) (Finset.univ : Finset (Fin (n + 1)))).card =
      (n + 1).choose (2 * r) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpow]
  refine Finset.card_bij (fun w _ ↦ transitionSet w) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [card_transitionSet_eq_two_mul_numOneRuns, hw.2]
  · intro w₁ _ w₂ _ hEq
    have := congrArg wordOfTransitionSet hEq
    rwa [wordOfTransitionSet_transitionSet, wordOfTransitionSet_transitionSet] at this
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    have heven : Even S.card := ⟨r, by omega⟩
    have htr : transitionSet (wordOfTransitionSet S) = S :=
      transitionSet_wordOfTransitionSet heven
    refine ⟨wordOfTransitionSet S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, htr⟩
    have hcard := card_transitionSet_eq_two_mul_numOneRuns (wordOfTransitionSet S)
    rw [htr, hS.2] at hcard
    omega

/-- Upper-index Vandermonde identity:
`∑_{i=0}^κ C(i + a, a) C(κ - i + b, b) = C(κ + a + b + 1, a + b + 1)`. -/
private theorem sum_choose_add_mul_choose_add (κ a b : ℕ) :
    ∑ i ∈ Finset.range (κ + 1), (i + a).choose a * (κ - i + b).choose b =
      (κ + a + b + 1).choose (a + b + 1) := by
  induction a generalizing κ with
  | zero =>
    simp only [Nat.add_zero, Nat.choose_zero_right, one_mul, Nat.zero_add]
    induction κ with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [ih]
      have h1 : m + 1 + b = m + b + 1 := by omega
      rw [h1]
      conv_rhs => rw [Nat.choose_succ_succ]
      ring
  | succ a' iha =>
    induction κ with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_add, Nat.choose_self, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      have hsplit :
          ∑ i ∈ Finset.range (m + 1),
            (i + 1 + (a' + 1)).choose (a' + 1) * (m - i + b).choose b =
          (∑ i ∈ Finset.range (m + 1),
            (i + 1 + a').choose a' * (m - i + b).choose b) +
          (∑ i ∈ Finset.range (m + 1),
            (i + (a' + 1)).choose (a' + 1) * (m - i + b).choose b) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hstep : (i + 1 + (a' + 1)).choose (a' + 1) =
            (i + 1 + a').choose a' + (i + (a' + 1)).choose (a' + 1) := by
          have h1 : i + 1 + (a' + 1) = (i + a' + 1) + 1 := by omega
          have h2 : i + 1 + a' = i + a' + 1 := by omega
          have h3 : i + (a' + 1) = i + a' + 1 := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
        rw [hstep, add_mul]
      rw [hsplit]
      have hfirst :
          (m + 1 + b).choose b +
            ∑ i ∈ Finset.range (m + 1), (i + 1 + a').choose a' * (m - i + b).choose b =
          ∑ i ∈ Finset.range (m + 1 + 1), (i + a').choose a' * (m + 1 - i + b).choose b := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [Nat.zero_add, Nat.choose_self, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        ring
      have hsum1 := iha (m + 1)
      have h1 : m + 1 + a' + b + 1 = m + (a' + 1) + b + 1 := by omega
      have h2 : m + 1 + (a' + 1) + b + 1 = (m + (a' + 1) + b + 1) + 1 := by omega
      have h3 : a' + 1 + b + 1 = (a' + b + 1) + 1 := by omega
      calc
        ∑ i ∈ Finset.range (m + 1), (i + 1 + a').choose a' * (m - i + b).choose b +
            ∑ i ∈ Finset.range (m + 1), (i + (a' + 1)).choose (a' + 1) * (m - i + b).choose b +
            (m + 1 + b).choose b
            = ((m + 1 + b).choose b +
                ∑ i ∈ Finset.range (m + 1), (i + 1 + a').choose a' * (m - i + b).choose b) +
              ∑ i ∈ Finset.range (m + 1),
                (i + (a' + 1)).choose (a' + 1) * (m - i + b).choose b := by
              ring
        _ = (m + 1 + a' + b + 1).choose (a' + b + 1) +
              (m + (a' + 1) + b + 1).choose (a' + 1 + b + 1) := by
              rw [hfirst, hsum1, ihm]
        _ = (m + 1 + (a' + 1) + b + 1).choose (a' + 1 + b + 1) := by
              rw [h1, h2, h3]
              exact (Nat.choose_succ_succ _ _).symm

/-- The exact stars-and-bars counting formula in Theorem 1's proof (`main.tex:888`) evaluates to
`Nat.choose (n + 1) (2 * r)`, matching `card_words_with_numOneRuns`. -/
theorem stars_and_bars_eq_choose (n r : ℕ) (hr : 1 ≤ r) (h2r : 2 * r ≤ n + 1) :
    ∑ i ∈ Finset.range (n + 1 - 2 * r + 1),
      (i + r - 1).choose (r - 1) * (n + 1 - 2 * r - i + r).choose r =
      (n + 1).choose (2 * r) := by
  have h := sum_choose_add_mul_choose_add (n + 1 - 2 * r) (r - 1) r
  have h1 : n + 1 - 2 * r + (r - 1) + r + 1 = n + 1 := by omega
  have h2 : r - 1 + r + 1 = 2 * r := by omega
  rw [h1, h2] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : i + r - 1 = i + (r - 1) := by omega
  rw [hsub]

/-! ### Exact Maximum Number of Runs (`⌊(n + 1) / 2⌋` vs `n / 2`) -/

/-- Upper bound on the number of runs of `1`s: for any binary string `w`,
`numOneRuns w ≤ (w.length + 1) / 2`. -/
theorem numOneRuns_le_half_succ (w : List Bool) :
    numOneRuns w ≤ (w.length + 1) / 2 := by
  let wf : Fin w.length → Bool := fun i ↦ w[i.1]
  have hof : List.ofFn wf = w := List.ofFn_getElem
  have htr := card_transitionSet_eq_two_mul_numOneRuns wf
  rw [hof] at htr
  have hle : (transitionSet wf).card ≤ w.length + 1 := by
    calc
      (transitionSet wf).card ≤ (Finset.univ : Finset (Fin (w.length + 1))).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = w.length + 1 := by simp
  omega

/-- The upper bound `(n + 1) / 2` is attained for every `n : ℕ`. -/
theorem exists_numOneRuns_eq_half_succ (n : ℕ) :
    ∃ w : List Bool, w.length = n ∧ numOneRuns w = (n + 1) / 2 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨alternatingWord k, ?_, ?_⟩
    · rw [length_alternatingWord]; omega
    · rw [numOneRuns_alternatingWord]; omega
  · refine ⟨alternatingWord k ++ [true], ?_, ?_⟩
    · simp [length_alternatingWord]
    · rw [numOneRuns_eq_length_filter_rle, rle_alternatingWord_append_true, List.filter_append,
        List.length_append]
      have h1 : ((alternatingRle k).filter fun p ↦ p.1 == true).length = k := by
        have h := numOneRuns_alternatingWord k
        rw [numOneRuns_eq_length_filter_rle, rle_alternatingWord] at h
        exact h
      rw [h1]
      simp; omega

/-- Concrete witness refuting the proof claim `max ρ = n / 2` for odd `n` (`main.tex:893`):
`101` has length `3` and `2 > 3 / 2` runs of `1`s. -/
theorem counterexample_max_runs_odd :
    let w := ofBits [1, 0, 1]
    w.length = 3 ∧ ((numOneRuns w : ℝ) > (w.length : ℝ) / 2) := by
  refine ⟨rfl, ?_⟩
  have h : numOneRuns (ofBits [1, 0, 1]) = 2 := by decide
  have hl : (ofBits [1, 0, 1]).length = 3 := rfl
  rw [h, hl]
  norm_num

/-! ### Exact Average Number of Runs (Theorem 1: Counterexample, Sharp Repair, Asymptotics) -/

/-- The average number of runs of `1`s (`ρ`) over all `2^n` binary strings of length `n`
(Theorem 1, `main.tex:878-880`). -/
@[expose]
noncomputable def averageOneRuns (n : ℕ) : ℝ :=
  (∑ w : Fin n → Bool, (numOneRuns (List.ofFn w) : ℝ)) / (2 ^ n : ℝ)

/-- `averageOneRuns n` equals the expectation of `numOneRuns` under the uniform bit-string
distribution `Cslib.BitString.uniformList n` from `CslibFrontier.Probability.BitString`. -/
theorem averageOneRuns_eq_pmf_expectation (n : ℕ) :
    averageOneRuns n =
      ∑ r ∈ Finset.range (n + 1),
        (r : ℝ) * (((Cslib.BitString.uniformList n).map numOneRuns) r).toReal := by
  unfold averageOneRuns
  have hcard_le : ∀ w : Fin n → Bool, numOneRuns (List.ofFn w) ∈ Finset.range (n + 1) := by
    intro w
    rw [Finset.mem_range]
    have h := numOneRuns_le_half_succ (List.ofFn w)
    rw [List.length_ofFn] at h
    omega
  have hfiber :
      ∑ w : Fin n → Bool, (numOneRuns (List.ofFn w) : ℝ) =
        ∑ r ∈ Finset.range (n + 1),
          (r : ℝ) *
            ((Finset.univ.filter fun w : Fin n → Bool ↦
              numOneRuns (List.ofFn w) = r).card : ℝ) := by
    have h := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n → Bool)))
      (t := Finset.range (n + 1)) (g := fun w ↦ numOneRuns (List.ofFn w))
      (f := fun w ↦ (numOneRuns (List.ofFn w) : ℝ)) (fun w _ ↦ hcard_le w)
    rw [← h]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hconst : ∑ x ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ numOneRuns (List.ofFn w) = r),
        (numOneRuns (List.ofFn x) : ℝ) =
      ∑ _x ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ numOneRuns (List.ofFn w) = r),
        (r : ℝ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_filter] at hx
      rw [hx.2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hfiber, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Cslib.BitString.uniformList_map_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, mul_div_assoc]

/-- Binomial sum of even-indexed entries: for `m ≥ 1`,
`∑ k ∈ range (m + 1), (if k % 2 = 0 then m.choose k else 0) = 2 ^ (m - 1)`. -/
private theorem sum_even_choose {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (m + 1), (if k % 2 = 0 then m.choose k else 0) = 2 ^ (m - 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.succ_sub_one]
  induction m' with
  | zero => decide
  | succ j ih =>
    have hrec : ∀ n : ℕ,
        ∑ k ∈ Finset.range (n + 2), (if k % 2 = 0 then (n + 1).choose k else 0) =
        ∑ k ∈ Finset.range (n + 1), (if k % 2 = 0 then n.choose k else 0) +
        ∑ k ∈ Finset.range (n + 1), (if k % 2 = 1 then n.choose k else 0) := by
      intro n
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_mod, ↓reduceIte, Nat.choose_zero_right]
      have h2 : ∑ k ∈ Finset.range (n + 1),
          (if (k + 1) % 2 = 0 then (n + 1).choose (k + 1) else 0) =
        ∑ k ∈ Finset.range (n + 1), (if k % 2 = 1 then n.choose k else 0) +
        ∑ k ∈ Finset.range (n + 1), (if k % 2 = 1 then n.choose (k + 1) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpar : ((k + 1) % 2 = 0) ↔ (k % 2 = 1) := by omega
        by_cases hk : k % 2 = 1
        · simp [hpar.mpr hk, hk, Nat.choose_succ_succ]
        · have hk' : (k + 1) % 2 ≠ 0 := fun h ↦ hk (hpar.mp h)
          simp [hk, hk']
      rw [h2]
      have hshift :
          ∑ k ∈ Finset.range (n + 1), (if k % 2 = 1 then n.choose (k + 1) else 0) =
          ∑ k ∈ Finset.range n, (if k % 2 = 1 then n.choose (k + 1) else 0) := by
        rw [Finset.sum_range_succ]
        simp
      have h3' : (∑ k ∈ Finset.range n, (if k % 2 = 1 then n.choose (k + 1) else 0)) + 1 =
          ∑ k ∈ Finset.range (n + 1), (if k % 2 = 0 then n.choose k else 0) := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [Nat.zero_mod, ↓reduceIte, Nat.choose_zero_right]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpar : ((k + 1) % 2 = 0) ↔ (k % 2 = 1) := by omega
        by_cases hk : k % 2 = 1
        · simp [hpar.mpr hk, hk]
        · have hk' : (k + 1) % 2 ≠ 0 := fun h ↦ hk (hpar.mp h)
          simp [hk, hk']
      linarith
    have htotal : ∀ n : ℕ,
        ∑ k ∈ Finset.range (n + 1), (if k % 2 = 0 then n.choose k else 0) +
        ∑ k ∈ Finset.range (n + 1), (if k % 2 = 1 then n.choose k else 0) = 2 ^ n := by
      intro n
      rw [← Finset.sum_add_distrib, ← Nat.sum_range_choose n]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k % 2 = 0
      · simp [hk]
      · have hk1 : k % 2 = 1 := by omega
        simp [hk1]
    rw [hrec (j + 1), htotal (j + 1)]

/-- Binomial sum of odd-indexed entries: for `m ≥ 1`,
`∑ k ∈ range (m + 1), (if k % 2 = 1 then m.choose k else 0) = 2 ^ (m - 1)`. -/
private theorem sum_odd_choose {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (m + 1), (if k % 2 = 1 then m.choose k else 0) = 2 ^ (m - 1) := by
  have htotal :
      ∑ k ∈ Finset.range (m + 1), (if k % 2 = 0 then m.choose k else 0) +
      ∑ k ∈ Finset.range (m + 1), (if k % 2 = 1 then m.choose k else 0) = 2 ^ m := by
    rw [← Finset.sum_add_distrib, ← Nat.sum_range_choose m]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k % 2 = 0
    · simp [hk]
    · have hk1 : k % 2 = 1 := by omega
      simp [hk1]
  rw [sum_even_choose hm] at htotal
  have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [Nat.pow_succ, Nat.mul_two]
  omega

/-- Exact first moment of `numOneRuns`: for all `n ≥ 1`,
`∑ w : Fin n → Bool, numOneRuns (List.ofFn w) = (n + 1) * 2 ^ (n - 1) / 2`, i.e.,
`4 * ∑ w, numOneRuns w = (n + 1) * 2 ^ n`. -/
theorem sum_numOneRuns_eq {n : ℕ} (hn : 1 ≤ n) :
    4 * ∑ w : Fin n → Bool, numOneRuns (List.ofFn w) = (n + 1) * 2 ^ n := by
  have hfiber :
      ∑ w : Fin n → Bool, numOneRuns (List.ofFn w) =
        ∑ r ∈ Finset.range (n + 1), r * (n + 1).choose (2 * r) := by
    have hmaps : ∀ w ∈ (Finset.univ : Finset (Fin n → Bool)),
        numOneRuns (List.ofFn w) ∈ Finset.range (n + 1) := by
      intro w _
      rw [Finset.mem_range]
      have := numOneRuns_le_half_succ (List.ofFn w)
      rw [List.length_ofFn] at this
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hconst : ∑ x ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ numOneRuns (List.ofFn w) = r),
        numOneRuns (List.ofFn x) =
      ∑ _x ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ numOneRuns (List.ofFn w) = r), r := by
      refine Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, card_words_with_numOneRuns]
  have h2r :
      2 * ∑ r ∈ Finset.range (n + 1), r * (n + 1).choose (2 * r) =
        ∑ k ∈ Finset.range (n + 2), if k % 2 = 0 then k * (n + 1).choose k else 0 := by
    rw [Finset.mul_sum]
    have hfilt :
        (∑ k ∈ Finset.range (n + 2), if k % 2 = 0 then k * (n + 1).choose k else 0) =
        ∑ k ∈ (Finset.range (n + 2)).filter (fun k ↦ k % 2 = 0), k * (n + 1).choose k := by
      rw [Finset.sum_filter]
    rw [hfilt]
    have hzero :
        ∑ r ∈ Finset.range (n + 1), 2 * (r * (n + 1).choose (2 * r)) =
        ∑ r ∈ (Finset.range (n + 1)).filter (fun r ↦ 2 * r < n + 2),
          2 * (r * (n + 1).choose (2 * r)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_
      rw [Finset.mem_filter] at hnot
      have hge : ¬ 2 * r < n + 2 := fun h ↦ hnot ⟨hr, h⟩
      have hgt : n + 1 < 2 * r := by omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    rw [hzero]
    refine Finset.sum_bij (fun r _ ↦ 2 * r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter] at hr ⊢
      exact ⟨Finset.mem_range.mpr hr.2, by omega⟩
    · intro r₁ _ r₂ _ hEq; omega
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨k / 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro r _; ring
  have hshift :
      ∑ k ∈ Finset.range (n + 2), (if k % 2 = 0 then k * (n + 1).choose k else 0) =
        (n + 1) * ∑ j ∈ Finset.range (n + 1), (if j % 2 = 1 then n.choose j else 0) := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.zero_mod, ↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpar : ((j + 1) % 2 = 0) ↔ (j % 2 = 1) := by omega
    by_cases hj : j % 2 = 1
    · simp only [hpar.mpr hj, hj, ↓reduceIte]
      have habs := Nat.add_one_mul_choose_eq n j
      linarith
    · have hj' : (j + 1) % 2 ≠ 0 := fun h ↦ hj (hpar.mp h)
      simp [hj, hj']
  rw [hfiber]
  have hodd := sum_odd_choose hn
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [Nat.pow_succ, Nat.mul_comm]
  calc
    4 * ∑ r ∈ Finset.range (n + 1), r * (n + 1).choose (2 * r)
        = 2 * (2 * ∑ r ∈ Finset.range (n + 1), r * (n + 1).choose (2 * r)) := by ring
    _ = 2 * ((n + 1) * 2 ^ (n - 1)) := by rw [h2r, hshift, hodd]
    _ = (n + 1) * (2 * 2 ^ (n - 1)) := by ring
    _ = (n + 1) * 2 ^ n := by rw [hpow]

/-- Exact sharp repair of Theorem 1 (`thm:averageruns`, `main.tex:878-880`): for every `n ≥ 1`,
the exact average number of runs of `1`s in a binary string of length `n` is `(n + 1) / 4`. -/
theorem averageOneRuns_eq {n : ℕ} (hn : 1 ≤ n) :
    averageOneRuns n = ((n : ℝ) + 1) / 4 := by
  unfold averageOneRuns
  have hsum : (4 : ℝ) * ∑ w : Fin n → Bool, (numOneRuns (List.ofFn w) : ℝ) =
      ((n : ℝ) + 1) * (2 : ℝ) ^ n := by
    exact_mod_cast sum_numOneRuns_eq hn
  have h2pos : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2pos]
  linarith

/-- For `n = 0`, the average number of runs of `1`s is `0`. -/
@[simp]
theorem averageOneRuns_zero : averageOneRuns 0 = 0 := by
  unfold averageOneRuns
  simp

/-- Public counterexample to the literal statement of Theorem 1 (`thm:averageruns`,
`main.tex:878-880`): for every `n ≥ 1`, the exact average number of runs of `1`s is `(n + 1) / 4`,
which strictly differs from `n / 4` by `1 / 4`. -/
theorem averageOneRuns_ne_div_four {n : ℕ} (hn : 1 ≤ n) :
    averageOneRuns n ≠ (n : ℝ) / 4 := by
  rw [averageOneRuns_eq hn]
  linarith

/-- Concrete ground witnesses for the Theorem 1 discrepancy: at `n = 1` the average is
`1 / 2 ≠ 1 / 4`, and at `n = 4` the average is `5 / 4 ≠ 1`. -/
theorem averageOneRuns_witness_one_four :
    averageOneRuns 1 = 1 / 2 ∧ averageOneRuns 4 = 5 / 4 := by
  rw [averageOneRuns_eq (by decide), averageOneRuns_eq (by decide)]
  norm_num

/-- Asymptotic agreement with Theorem 1 (`main.tex:878-880`): `averageOneRuns n / n → 1 / 4` as
`n → ∞`. -/
theorem tendsto_averageOneRuns_div :
    Tendsto (fun n : ℕ ↦ averageOneRuns n / (n : ℝ)) atTop (nhds (1 / 4)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (4 * ε))
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [averageOneRuns_eq hn1, Real.dist_eq]
  have hdiff : ((n : ℝ) + 1) / 4 / (n : ℝ) - 1 / 4 = 1 / (4 * (n : ℝ)) := by
    field_simp [ne_of_gt hn_pos]
    ring
  rw [hdiff, abs_of_pos (by positivity)]
  have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
  have hlt : 1 / (4 * ε) < (n : ℝ) := lt_of_lt_of_le hN hN_le
  have h1 : 1 < 4 * ε * (n : ℝ) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ε)).mp hlt
    linarith
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- `averageOneRuns` grows linearly with `n`: `averageOneRuns =Θ(n)`
(Section 1, `main.tex:496`; Theorem 1, `main.tex:878`). -/
theorem averageOneRuns_isTheta :
    averageOneRuns =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1 / 2, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    rw [averageOneRuns_eq hn, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨4, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    rw [averageOneRuns_eq hn, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    linarith

/-! ### Average-Case Quadratic Complexity for `JBM2017` (`main.tex:901-905`) -/

/-- The second moment `𝔼[ρ^2]` of the number of runs of `1`s over `{0, 1}^n`. -/
@[expose]
noncomputable def averageOneRunsSq (n : ℕ) : ℝ :=
  (∑ w : Fin n → Bool, ((numOneRuns (List.ofFn w) : ℝ) ^ 2)) / (2 ^ n : ℝ)

/-- Exact second moment identity: for all `n ≥ 2`,
`16 * ∑ w, (numOneRuns w)^2 = (n + 1) * (n + 2) * 2 ^ n`. -/
theorem sum_numOneRuns_sq_eq {n : ℕ} (hn : 2 ≤ n) :
    16 * ∑ w : Fin n → Bool, (numOneRuns (List.ofFn w)) ^ 2 =
      (n + 1) * (n + 2) * 2 ^ n := by
  have hfiber :
      ∑ w : Fin n → Bool, (numOneRuns (List.ofFn w)) ^ 2 =
        ∑ r ∈ Finset.range (n + 1), r ^ 2 * (n + 1).choose (2 * r) := by
    have hmaps : ∀ w ∈ (Finset.univ : Finset (Fin n → Bool)),
        numOneRuns (List.ofFn w) ∈ Finset.range (n + 1) := by
      intro w _
      rw [Finset.mem_range]
      have := numOneRuns_le_half_succ (List.ofFn w)
      rw [List.length_ofFn] at this
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hconst : ∑ x ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ numOneRuns (List.ofFn w) = r),
        (numOneRuns (List.ofFn x)) ^ 2 =
      ∑ _x ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ numOneRuns (List.ofFn w) = r), r ^ 2 := by
      refine Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, card_words_with_numOneRuns]
  have h4r2 :
      4 * ∑ r ∈ Finset.range (n + 1), r ^ 2 * (n + 1).choose (2 * r) =
        ∑ k ∈ Finset.range (n + 2),
          if k % 2 = 0 then k * (k - 1) * (n + 1).choose k + k * (n + 1).choose k else 0 := by
    rw [Finset.mul_sum]
    have hfilt :
        (∑ k ∈ Finset.range (n + 2),
          if k % 2 = 0 then k * (k - 1) * (n + 1).choose k + k * (n + 1).choose k else 0) =
        ∑ k ∈ (Finset.range (n + 2)).filter (fun k ↦ k % 2 = 0),
          (k * (k - 1) * (n + 1).choose k + k * (n + 1).choose k) := by
      rw [Finset.sum_filter]
    rw [hfilt]
    have hzero :
        ∑ r ∈ Finset.range (n + 1), 4 * (r ^ 2 * (n + 1).choose (2 * r)) =
        ∑ r ∈ (Finset.range (n + 1)).filter (fun r ↦ 2 * r < n + 2),
          4 * (r ^ 2 * (n + 1).choose (2 * r)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_
      rw [Finset.mem_filter] at hnot
      have hge : ¬ 2 * r < n + 2 := fun h ↦ hnot ⟨hr, h⟩
      simp [Nat.choose_eq_zero_of_lt (by omega : n + 1 < 2 * r)]
    rw [hzero]
    refine Finset.sum_bij (fun r _ ↦ 2 * r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter] at hr ⊢
      exact ⟨Finset.mem_range.mpr hr.2, by omega⟩
    · intro r₁ _ r₂ _ hEq; omega
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨k / 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro r _
      cases r with
      | zero => simp
      | succ r' =>
        have hsub : 2 * (r' + 1) - 1 = 2 * r' + 1 := by omega
        rw [hsub]
        ring
  have hfall :
      ∑ k ∈ Finset.range (n + 2), (if k % 2 = 0 then k * (k - 1) * (n + 1).choose k else 0) =
        (n + 1) * n * ∑ j ∈ Finset.range n, (if j % 2 = 0 then (n - 1).choose j else 0) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h1mod : (0 + 1) % 2 ≠ 0 := by decide
    simp only [Nat.zero_mod, h1mod, ↓reduceIte, zero_mul, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpar : ((j + 1 + 1) % 2 = 0) ↔ (j % 2 = 0) := by omega
    by_cases hj : j % 2 = 0
    · simp only [hpar.mpr hj, hj, ↓reduceIte]
      have h1 : (j + 2) * (n + 1).choose (j + 2) = (n + 1) * n.choose (j + 1) := by
        have := Nat.add_one_mul_choose_eq n (j + 1)
        linarith
      have h2 : (j + 1) * n.choose (j + 1) = n * (n - 1).choose j := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have := Nat.add_one_mul_choose_eq m j
        simp only [Nat.succ_sub_one]
        linarith
      have hadd2 : j + 1 + 1 = j + 2 := by omega
      have hsub : j + 2 - 1 = j + 1 := by omega
      rw [hadd2, hsub]
      calc
        (j + 2) * (j + 1) * (n + 1).choose (j + 2)
            = (j + 1) * ((j + 2) * (n + 1).choose (j + 2)) := by ring
        _ = (j + 1) * ((n + 1) * n.choose (j + 1)) := by rw [h1]
        _ = (n + 1) * ((j + 1) * n.choose (j + 1)) := by ring
        _ = (n + 1) * (n * (n - 1).choose j) := by rw [h2]
        _ = (n + 1) * n * (n - 1).choose j := by ring
    · have hj' : (j + 1 + 1) % 2 ≠ 0 := fun h ↦ hj (hpar.mp h)
      simp [hj, hj']
  have hlin :
      ∑ k ∈ Finset.range (n + 2), (if k % 2 = 0 then k * (n + 1).choose k else 0) =
        (n + 1) * 2 ^ (n - 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_mod, ↓reduceIte, zero_mul, add_zero]
    rw [← sum_odd_choose (by omega : 1 ≤ n), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpar : ((j + 1) % 2 = 0) ↔ (j % 2 = 1) := by omega
    by_cases hj : j % 2 = 1
    · simp only [hpar.mpr hj, hj, ↓reduceIte]
      have := Nat.add_one_mul_choose_eq n j
      linarith
    · have hj' : (j + 1) % 2 ≠ 0 := fun h ↦ hj (hpar.mp h)
      simp [hj, hj']
  have hev : ∑ j ∈ Finset.range n, (if j % 2 = 0 then (n - 1).choose j else 0) = 2 ^ (n - 2) := by
    have hEq : n = (n - 1) + 1 := by omega
    rw [hEq]
    simpa [show n - 1 - 1 = n - 2 by omega] using sum_even_choose (m := n - 1) (by omega)
  have hsplit :
      ∑ k ∈ Finset.range (n + 2),
        (if k % 2 = 0 then k * (k - 1) * (n + 1).choose k + k * (n + 1).choose k else 0) =
      (∑ k ∈ Finset.range (n + 2), if k % 2 = 0 then k * (k - 1) * (n + 1).choose k else 0) +
      (∑ k ∈ Finset.range (n + 2), if k % 2 = 0 then k * (n + 1).choose k else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  have hpow1 : 4 * 2 ^ (n - 2) = 2 ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp [Nat.pow_succ]; ring
  have hpow2 : 2 * 2 ^ (n - 1) = 2 ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Nat.pow_succ]; ring
  rw [hfiber]
  calc
    16 * ∑ r ∈ Finset.range (n + 1), r ^ 2 * (n + 1).choose (2 * r)
        = 4 * (4 * ∑ r ∈ Finset.range (n + 1), r ^ 2 * (n + 1).choose (2 * r)) := by ring
    _ = 4 * ((n + 1) * n * 2 ^ (n - 2) + (n + 1) * 2 ^ (n - 1)) := by
          rw [h4r2, hsplit, hfall, hev, hlin]
    _ = (n + 1) * n * (4 * 2 ^ (n - 2)) + 2 * (n + 1) * (2 * 2 ^ (n - 1)) := by ring
    _ = (n + 1) * n * 2 ^ n + 2 * (n + 1) * 2 ^ n := by rw [hpow1, hpow2]
    _ = (n + 1) * (n + 2) * 2 ^ n := by ring

/-- Exact closed form for `𝔼[ρ^2]`: for all `n ≥ 2`, `averageOneRunsSq n = (n + 1)(n + 2) / 16`
(Section 4, `main.tex:901-905`). -/
theorem averageOneRunsSq_eq {n : ℕ} (hn : 2 ≤ n) :
    averageOneRunsSq n = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 16 := by
  unfold averageOneRunsSq
  have hsum : (16 : ℝ) * ∑ w : Fin n → Bool, ((numOneRuns (List.ofFn w) : ℝ) ^ 2) =
      ((n : ℝ) + 1) * ((n : ℝ) + 2) * (2 : ℝ) ^ n := by
    exact_mod_cast sum_numOneRuns_sq_eq hn
  have h2pos : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2pos]
  linarith

/-- Average-case quadratic complexity corollary for `JBM2017` (`main.tex:901-905`):
both `𝔼[ρ^2]` and `(𝔼[ρ])^2` are `Θ(n^2)`. -/
theorem averageOneRunsSq_isTheta :
    averageOneRunsSq =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) ∧
      (fun n ↦ (averageOneRuns n) ^ 2) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  constructor
  · constructor
    · rw [Asymptotics.isBigO_iff]
      refine ⟨1, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
      rw [averageOneRunsSq_eq hn, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      nlinarith
    · rw [Asymptotics.isBigO_iff]
      refine ⟨16, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
      rw [averageOneRunsSq_eq hn, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
  · constructor
    · rw [Asymptotics.isBigO_iff]
      refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
      rw [averageOneRuns_eq hn, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      nlinarith
    · rw [Asymptotics.isBigO_iff]
      refine ⟨16, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
      rw [averageOneRuns_eq hn, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith

/-- Average number of `JBM2017` pairs `ρ (ρ + 1) / 2` over `{0, 1}^n`. -/
@[expose]
noncomputable def averageJbm2017Pairs (n : ℕ) : ℝ :=
  (∑ w : Fin n → Bool, ((jbm2017Pairs true (List.ofFn w)).length : ℝ)) / (2 ^ n : ℝ)

/-- Exact closed form for `averageJbm2017Pairs`: for all `n ≥ 2`,
`averageJbm2017Pairs n = (n + 1)(n + 6) / 32`. -/
theorem averageJbm2017Pairs_eq {n : ℕ} (hn : 2 ≤ n) :
    averageJbm2017Pairs n = ((n : ℝ) + 1) * ((n : ℝ) + 6) / 32 := by
  unfold averageJbm2017Pairs
  have hpair : ∀ w : Fin n → Bool,
      ((jbm2017Pairs true (List.ofFn w)).length : ℝ) =
        (((numOneRuns (List.ofFn w) : ℝ) ^ 2) + (numOneRuns (List.ofFn w) : ℝ)) / 2 := by
    intro w
    rw [length_jbm2017Pairs]
    have heven : 2 ∣ numOneRuns (List.ofFn w) * (numOneRuns (List.ofFn w) + 1) :=
      Nat.even_mul_succ_self _ |>.two_dvd
    have hmul :
        (2 : ℝ) * ((numOneRuns (List.ofFn w) * (numOneRuns (List.ofFn w) + 1) / 2 : ℕ) : ℝ) =
        ((numOneRuns (List.ofFn w) : ℝ) ^ 2) + (numOneRuns (List.ofFn w) : ℝ) := by
      have hnat : 2 * (numOneRuns (List.ofFn w) * (numOneRuns (List.ofFn w) + 1) / 2) =
          numOneRuns (List.ofFn w) ^ 2 + numOneRuns (List.ofFn w) := by
        rw [Nat.mul_div_cancel' heven]; ring
      exact_mod_cast hnat
    linarith
  have hsum :
      (∑ w : Fin n → Bool, ((jbm2017Pairs true (List.ofFn w)).length : ℝ)) / (2 ^ n : ℝ) =
        (averageOneRunsSq n + averageOneRuns n) / 2 := by
    simp only [hpair, ← Finset.sum_div, Finset.sum_add_distrib, averageOneRunsSq, averageOneRuns]
    ring
  rw [hsum, averageOneRunsSq_eq hn, averageOneRuns_eq (by omega)]
  ring

/-- Pointwise upper bound implies an upper bound on `averageJbm2017Pairs n`. -/
theorem averageJbm2017Pairs_le_of_pointwise {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (h : ∀ w : Fin n → Bool, ((jbm2017Pairs true (List.ofFn w)).length : ℝ) ≤ f w) :
    averageJbm2017Pairs n ≤ (∑ w : Fin n → Bool, f w) / (2 ^ n : ℝ) := by
  unfold averageJbm2017Pairs
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ ↦ h w) (by positivity)

/-- Pointwise lower bound implies a lower bound on `averageJbm2017Pairs n`. -/
theorem le_averageJbm2017Pairs_of_pointwise {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (h : ∀ w : Fin n → Bool, f w ≤ ((jbm2017Pairs true (List.ofFn w)).length : ℝ)) :
    (∑ w : Fin n → Bool, f w) / (2 ^ n : ℝ) ≤ averageJbm2017Pairs n := by
  unfold averageJbm2017Pairs
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ ↦ h w) (by positivity)

end Papers.arxiv_2501_00111

end
