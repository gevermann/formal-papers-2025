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

public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2506_13337.Construction
public import Papers.arxiv_2506_13337.Defs
public import TauCeti.Computability.AutomaticSequence
public import TauCeti.Computability.DFAO

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Computability.AutomaticSequence.ReadingDirection

/-!
# Anti-$k$-bonacci Sequences, Morphic Substitution, and Automaticity

This module formalizes Section 3 of Robbert Fokkink and Gandhar Joshi, *Anti-recurrence sequences*
(`arXiv:2506.13337`, Section 3, lines 669–938), proving Clergyman's Conjecture for all
anti-$k$-bonacci vectors $\mathbf{a} = (1, \dots, 1)$ (`k ≥ 2`) via an explicit prolongable
`k`-uniform morphism over a `k`-letter alphabet.

## Main declarations

- `antiBonacciVec`, `triNum`: the constant-$1$ linear form of dimension `k` and triangular numbers
  $t_n = \binom{n+1}{2}$.
- `AntibonacciAlphabet`, `antibonacciInit`, `antibonacciMorphism`, `card_antibonacciAlphabet`,
  `isProlongable_antibonacciMorphism`, `antibonacciSeq_unique_fixedPoint`: the `k`-letter
  alphabet (`{1, ..., k}` for even `k`, `{0, ..., k - 1}` for odd `k`), initial letter
  $\lfloor k / 2 \rfloor$, prolongable `k`-uniform substitution, and unique fixed point.
- `antibonacci_eq_fixedPoint`, `nonAntiRecSeq_antiBonacciVec_eq`, `antibonacci_mem_interval`:
  the explicit morphic formula $A_{n+1} = (k^2 + 1)n + t_k - \lfloor k/2 \rfloor + i_n$,
  complementary sequence formula, and block-interval containment.
- `antibonacciRem`, `antibonacci_rem_even`, `antibonacci_rem_odd`, `antibonacci_rem_rec_even`,
  `antibonacci_rem_rec_odd_le`, `antibonacci_rem_rec_odd_gt`: the normalized remainders and
  explicit substitution recurrences.
- `antibonacci_mul_add_one_progression`, `isAutomatic_antibonacci`,
  `isAutomatic_antibonacci_clergyman`: arithmetic progression along $k n$ (1-based $k n + 1$)
  and $k$-automaticity of the difference sequence.
- `antiTribonacciDepictedDFAO`, `antiTribonacciCorrectedDFAO`, `antiTetrabonacciDFAO`,
  `antiPentabonacciDFAO`: concrete figure checks for $k = 3, 4, 5$.

## Source correspondence

- Section 3 definitions (`antirecurrence.tex`, lines 669–780):
  `antiBonacciVec`, `triNum`, `trace_antiBonacciVec`, `kappa_antiBonacciVec`,
  `initTerm_antiBonacciVec`.
- `\label{fig:A111}`, `\label{fig:A11111}`
  (`antirecurrence.tex`, lines 714–761):
  `antiTribonacciDepictedDFAO`, `antiTribonacciCorrectedDFAO`, `antiTetrabonacciDFAO`,
  `antiPentabonacciDFAO`, `antibonacciMorphism_four_block`, `antibonacciMorphism_five_block`.
- `\label{lem:an}`, `\label{eq:k-odd2}`
  (`antirecurrence.tex`, lines 784–902):
  `antibonacci_mem_interval`, `antibonacciRem`, `antibonacci_rem_even`, `antibonacci_rem_odd`,
  `antibonacci_rem_rec_even`, `antibonacci_rem_rec_odd_le`, `antibonacci_rem_rec_odd_gt`.
- `\label{thm:abonacci}` (`antirecurrence.tex`, lines 908–938):
  `AntibonacciAlphabet`, `antibonacciInit`, `antibonacciMorphism`, `card_antibonacciAlphabet`,
  `isProlongable_antibonacciMorphism`, `antibonacciSeq_unique_fixedPoint`,
  `antibonacci_eq_fixedPoint`, `antibonacci_mul_add_one_progression`,
  `isAutomatic_antibonacci`, `isAutomatic_antibonacci_clergyman`.

## Formalization Notes

In Figure `\label{fig:A111}` (`A111.png`), the state output
labels on vertices `b` and `c` are swapped (`b/0, c/2` instead of `b/2, c/0`): the depicted
machine `antiTribonacciDepictedDFAO` disagrees with `antiRecSeq ![1, 1, 1] n - 10 * n - 5` at
`n = 2` and `n = 14` (base-3 word `112`, where the caption claims output `2` for $A_{15} = 147$),
whereas swapping the outputs to `b/2, c/0` (`antiTribonacciCorrectedDFAO`) agrees with
`antibonacciMorphism 3` and the difference sequence for all `n`.
-/

public section

namespace Papers.arxiv_2506_13337

open scoped BigOperators

/-! ### Anti-$k$-bonacci vectors, triangular numbers, and parameters -/

section BasicParameters

/-- The `k`-dimensional anti-$k$-bonacci linear form `(1, ..., 1)`. -/
def antiBonacciVec (k : ℕ) : Fin k → ℕ :=
  fun _ ↦ 1

/-- Definitional unfolding of `antiBonacciVec`. -/
theorem antiBonacciVec_def (k : ℕ) : antiBonacciVec k = fun _ ↦ 1 :=
  (rfl)

/-- Every entry of `antiBonacciVec k` is `1`. -/
@[simp, grind =]
theorem antiBonacciVec_apply (k : ℕ) (j : Fin k) : antiBonacciVec k j = 1 :=
  (rfl)

/-- Every entry of `antiBonacciVec k` is positive. -/
theorem antiBonacciVec_pos (k : ℕ) (j : Fin k) : 0 < antiBonacciVec k j := by
  simp

/-- The `n`-th triangular number $t_n = n(n + 1)/2$. -/
def triNum (n : ℕ) : ℕ :=
  n * (n + 1) / 2

/-- Definitional unfolding of `triNum`. -/
theorem triNum_def (n : ℕ) : triNum n = n * (n + 1) / 2 :=
  (rfl)

/-- Equivalence between `triNum n` and the binomial coefficient `(n + 1).choose 2`. -/
theorem triNum_eq_choose (n : ℕ) : triNum n = (n + 1).choose 2 := by
  rw [triNum_def, Nat.choose_two_right]
  simp [Nat.mul_comm]

/-- The trace of `antiBonacciVec k` equals `k`. -/
@[simp, grind =]
theorem trace_antiBonacciVec (k : ℕ) : trace (antiBonacciVec k) = k := by
  simp [trace_def]

/-- The linear slope `kappa (antiBonacciVec k)` equals `k ^ 2 + 1`. -/
@[simp, grind =]
theorem kappa_antiBonacciVec (k : ℕ) : kappa (antiBonacciVec k) = k ^ 2 + 1 := by
  rw [kappa_def, trace_antiBonacciVec, sq]

private lemma choose_two_eq_sum_fin' (k : ℕ) : k.choose 2 = ∑ j : Fin k, j.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Fin.sum_univ_castSucc, ih]
    simp [Nat.add_comm]

/-- The initial anti-$k$-bonacci term `initTerm (antiBonacciVec k)` equals `(k + 1).choose 2`. -/
@[simp, grind =]
theorem initTerm_antiBonacciVec (k : ℕ) : initTerm (antiBonacciVec k) = (k + 1).choose 2 := by
  rw [initTerm_def]
  calc
    ∑ j : Fin k, (j.1 + 1) * antiBonacciVec k j = ∑ j : Fin k, (j.1 + 1) := by simp
    _ = (∑ j : Fin k, j.1) + k := by simp [Finset.sum_add_distrib]
    _ = k.choose 2 + k := by rw [choose_two_eq_sum_fin']
    _ = (k + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

/-- Explicit identification `antiBonacciVec 3 = ![1, 1, 1]`. -/
theorem antiBonacciVec_three : antiBonacciVec 3 = ![1, 1, 1] := by
  ext j; fin_cases j <;> rfl

/-- Explicit identification `antiBonacciVec 4 = ![1, 1, 1, 1]`. -/
theorem antiBonacciVec_four : antiBonacciVec 4 = ![1, 1, 1, 1] := by
  ext j; fin_cases j <;> rfl

/-- Explicit identification `antiBonacciVec 5 = ![1, 1, 1, 1, 1]`. -/
theorem antiBonacciVec_five : antiBonacciVec 5 = ![1, 1, 1, 1, 1] := by
  ext j; fin_cases j <;> rfl

end BasicParameters

/-! ### The `k`-letter alphabet and prolongable `k`-uniform substitution -/

section AlphabetAndMorphism

/-- The `k`-letter substitution alphabet for the anti-$k$-bonacci difference sequence:
`{1, ..., k}` when `k` is even, and `{0, ..., k - 1}` when `k` is odd. -/
@[ext]
structure AntibonacciAlphabet (k : ℕ) : Type where
  /-- The underlying natural-number label in `{1, ..., k}` (even `k`) or `{0, ..., k - 1}`
  (odd `k`). -/
  val : ℕ
  /-- The parity-dependent range constraint on `val`. -/
  prop : if Even k then 1 ≤ val ∧ val ≤ k else val < k

/-- Characterization of the underlying integer bounds of `AntibonacciAlphabet k` for even `k`. -/
theorem antibonacciAlphabet_even_prop {k : ℕ} (hk : Even k) (x : AntibonacciAlphabet k) :
    1 ≤ x.1 ∧ x.1 ≤ k := by
  simpa [hk] using x.2

/-- Characterization of the underlying integer bound of `AntibonacciAlphabet k` for odd `k`. -/
theorem antibonacciAlphabet_odd_prop {k : ℕ} (hk : ¬ Even k) (x : AntibonacciAlphabet k) :
    x.1 < k := by
  simpa [hk] using x.2

instance (k : ℕ) : DecidableEq (AntibonacciAlphabet k) := fun a b ↦
  decidable_of_iff (a.1 = b.1) AntibonacciAlphabet.ext_iff.symm

/-- Canonical bijection between `AntibonacciAlphabet k` and `Fin k`. -/
def antibonacciAlphabetEquivFin (k : ℕ) : AntibonacciAlphabet k ≃ Fin k where
  toFun x :=
    if hk : Even k then
      ⟨x.1 - 1, by have hx := antibonacciAlphabet_even_prop hk x; omega⟩
    else
      ⟨x.1, antibonacciAlphabet_odd_prop hk x⟩
  invFun j :=
    if hk : Even k then
      ⟨j.1 + 1, by simp only [hk, ↓reduceIte]; exact ⟨by omega, j.isLt⟩⟩
    else
      ⟨j.1, by simp only [hk, ↓reduceIte]; exact j.isLt⟩
  left_inv x := by
    apply AntibonacciAlphabet.ext
    by_cases hk : Even k
    · have hx := antibonacciAlphabet_even_prop hk x
      simp only [hk, ↓reduceDIte]
      omega
    · simp only [hk, ↓reduceDIte]
  right_inv j := by
    apply Fin.ext
    by_cases hk : Even k
    · simp only [hk, ↓reduceDIte]
      omega
    · simp only [hk, ↓reduceDIte]

instance (k : ℕ) : Fintype (AntibonacciAlphabet k) :=
  Fintype.ofEquiv (Fin k) (antibonacciAlphabetEquivFin k).symm

/-- The `k`-letter alphabet `AntibonacciAlphabet k` has cardinality `k`. -/
@[simp]
theorem card_antibonacciAlphabet (k : ℕ) : Fintype.card (AntibonacciAlphabet k) = k :=
  (Fintype.card_congr (antibonacciAlphabetEquivFin k)).trans (Fintype.card_fin k)

/-- The initial symbol $\lfloor k / 2 \rfloor$ of the anti-$k$-bonacci substitution. -/
def antibonacciInit (k : ℕ) (hk : 2 ≤ k) : AntibonacciAlphabet k :=
  ⟨k / 2, by split_ifs <;> omega⟩

/-- The integer value of `antibonacciInit k hk` is `k / 2`. -/
@[simp, grind =]
theorem antibonacciInit_val (k : ℕ) (hk : 2 ≤ k) : (antibonacciInit k hk).1 = k / 2 :=
  (rfl)

private lemma even_half_eq {k : ℕ} (hk : Even k) : 2 * (k / 2) = k := by
  obtain ⟨m, rfl⟩ := hk
  omega

private lemma not_even_half_eq {k : ℕ} (hk : ¬ Even k) : 2 * (k / 2) + 1 = k := by
  have hmod : k % 2 = 1 := by
    by_contra h0
    have hmod0 : k % 2 = 0 := by omega
    exact hk ⟨k / 2, by omega⟩
  omega

private def antibonacciBlockVal (k : ℕ) (x : ℕ) (ℓ : ℕ) : ℕ :=
  let i := k / 2
  if Even k then
    if ℓ < i then i - ℓ
    else if ℓ = i then k + 1 - x
    else k - (ℓ - i)
  else
    if x ≤ i then
      if ℓ < i then i - ℓ
      else if ℓ = i then i + 1 - x
      else k + i - ℓ
    else
      if ℓ ≤ i then i - ℓ
      else if ℓ = i + 1 then k + i - x
      else k + i - ℓ

private lemma antibonacciBlockVal_mem (k : ℕ) (hk : 2 ≤ k) (x : AntibonacciAlphabet k)
    (ℓ : Fin k) :
    if Even k then 1 ≤ antibonacciBlockVal k x.1 ℓ.1 ∧ antibonacciBlockVal k x.1 ℓ.1 ≤ k
    else antibonacciBlockVal k x.1 ℓ.1 < k := by
  have hℓ := ℓ.isLt
  by_cases he : Even k
  · have hx := antibonacciAlphabet_even_prop he x
    have hk2 := even_half_eq he
    simp only [he, ↓reduceIte, antibonacciBlockVal]
    split_ifs <;> omega
  · have hx := antibonacciAlphabet_odd_prop he x
    have hk2 := not_even_half_eq he
    simp only [he, ↓reduceIte, antibonacciBlockVal]
    split_ifs <;> omega

/-- The prolongable `k`-uniform morphism generating the shifted anti-$k$-bonacci remainders. -/
def antibonacciMorphism (k : ℕ) (hk : 2 ≤ k) :
    TauCeti.UniformMorphism k (AntibonacciAlphabet k) where
  block x ℓ := ⟨antibonacciBlockVal k x.1 ℓ.1, antibonacciBlockVal_mem k hk x ℓ⟩

/-- Even-`k` first segment (`ℓ.1 < k / 2`) of `antibonacciMorphism`. -/
theorem antibonacciMorphism_block_even_lt {k : ℕ} (hk : 2 ≤ k) (he : Even k)
    (x : AntibonacciAlphabet k) {ℓ : Fin k} (hℓ : ℓ.1 < k / 2) :
    ((antibonacciMorphism k hk).block x ℓ).1 = k / 2 - ℓ.1 := by
  change antibonacciBlockVal k x.1 ℓ.1 = _
  simp [antibonacciBlockVal, he, hℓ]

/-- Even-`k` middle digit (`ℓ.1 = k / 2`) of `antibonacciMorphism`. -/
theorem antibonacciMorphism_block_even_eq {k : ℕ} (hk : 2 ≤ k) (he : Even k)
    (x : AntibonacciAlphabet k) {ℓ : Fin k} (hℓ : ℓ.1 = k / 2) :
    ((antibonacciMorphism k hk).block x ℓ).1 = k + 1 - x.1 := by
  change antibonacciBlockVal k x.1 ℓ.1 = _
  simp [antibonacciBlockVal, he, hℓ]

/-- Even-`k` final segment (`k / 2 < ℓ.1`) of `antibonacciMorphism`. -/
theorem antibonacciMorphism_block_even_gt {k : ℕ} (hk : 2 ≤ k) (he : Even k)
    (x : AntibonacciAlphabet k) {ℓ : Fin k} (hℓ : k / 2 < ℓ.1) :
    ((antibonacciMorphism k hk).block x ℓ).1 = k - (ℓ.1 - k / 2) := by
  change antibonacciBlockVal k x.1 ℓ.1 = _
  simp [antibonacciBlockVal, he, Nat.not_lt_of_gt hℓ, hℓ.ne']

/-- Odd-`k` (`x.1 ≤ k / 2`) first segment (`ℓ.1 < k / 2`) of `antibonacciMorphism`. -/
theorem antibonacciMorphism_block_odd_le_lt {k : ℕ} (hk : 2 ≤ k) (ho : ¬ Even k)
    (x : AntibonacciAlphabet k) (hx : x.1 ≤ k / 2) {ℓ : Fin k} (hℓ : ℓ.1 < k / 2) :
    ((antibonacciMorphism k hk).block x ℓ).1 = k / 2 - ℓ.1 := by
  change antibonacciBlockVal k x.1 ℓ.1 = _
  simp [antibonacciBlockVal, ho, hx, hℓ]

/-- Odd-`k` (`x.1 ≤ k / 2`) middle digit (`ℓ.1 = k / 2`) of `antibonacciMorphism`. -/
theorem antibonacciMorphism_block_odd_le_eq {k : ℕ} (hk : 2 ≤ k) (ho : ¬ Even k)
    (x : AntibonacciAlphabet k) (hx : x.1 ≤ k / 2) {ℓ : Fin k} (hℓ : ℓ.1 = k / 2) :
    ((antibonacciMorphism k hk).block x ℓ).1 = k / 2 + 1 - x.1 := by
  change antibonacciBlockVal k x.1 ℓ.1 = _
  simp [antibonacciBlockVal, ho, hx, hℓ]

/-- Odd-`k` (`x.1 ≤ k / 2`) final segment (`k / 2 < ℓ.1`) of `antibonacciMorphism`. -/
theorem antibonacciMorphism_block_odd_le_gt {k : ℕ} (hk : 2 ≤ k) (ho : ¬ Even k)
    (x : AntibonacciAlphabet k) (hx : x.1 ≤ k / 2) {ℓ : Fin k} (hℓ : k / 2 < ℓ.1) :
    ((antibonacciMorphism k hk).block x ℓ).1 = k + k / 2 - ℓ.1 := by
  change antibonacciBlockVal k x.1 ℓ.1 = _
  simp [antibonacciBlockVal, ho, hx, Nat.not_lt_of_gt hℓ, hℓ.ne']

/-- Odd-`k` (`k / 2 < x.1`) first segment (`ℓ.1 ≤ k / 2`) of `antibonacciMorphism`. -/
theorem antibonacciMorphism_block_odd_gt_le {k : ℕ} (hk : 2 ≤ k) (ho : ¬ Even k)
    (x : AntibonacciAlphabet k) (hx : k / 2 < x.1) {ℓ : Fin k} (hℓ : ℓ.1 ≤ k / 2) :
    ((antibonacciMorphism k hk).block x ℓ).1 = k / 2 - ℓ.1 := by
  change antibonacciBlockVal k x.1 ℓ.1 = _
  simp [antibonacciBlockVal, ho, Nat.not_le_of_gt hx, hℓ]

/-- Odd-`k` (`k / 2 < x.1`) middle digit (`ℓ.1 = k / 2 + 1`) of `antibonacciMorphism`. -/
theorem antibonacciMorphism_block_odd_gt_eq {k : ℕ} (hk : 2 ≤ k) (ho : ¬ Even k)
    (x : AntibonacciAlphabet k) (hx : k / 2 < x.1) {ℓ : Fin k} (hℓ : ℓ.1 = k / 2 + 1) :
    ((antibonacciMorphism k hk).block x ℓ).1 = k + k / 2 - x.1 := by
  change antibonacciBlockVal k x.1 ℓ.1 = _
  simp [antibonacciBlockVal, ho, Nat.not_le_of_gt hx, hℓ]

/-- Odd-`k` (`k / 2 < x.1`) final segment (`k / 2 + 1 < ℓ.1`) of `antibonacciMorphism`. -/
theorem antibonacciMorphism_block_odd_gt_gt {k : ℕ} (hk : 2 ≤ k) (ho : ¬ Even k)
    (x : AntibonacciAlphabet k) (hx : k / 2 < x.1) {ℓ : Fin k} (hℓ : k / 2 + 1 < ℓ.1) :
    ((antibonacciMorphism k hk).block x ℓ).1 = k + k / 2 - ℓ.1 := by
  change antibonacciBlockVal k x.1 ℓ.1 = _
  have hnotle : ¬ ℓ.1 ≤ k / 2 := by omega
  have hne : ℓ.1 ≠ k / 2 + 1 := by omega
  simp [antibonacciBlockVal, ho, Nat.not_le_of_gt hx, hnotle, hne]

/-- Every substitution block of `antibonacciMorphism k hk` starts with `antibonacciInit k hk`. -/
theorem antibonacciMorphism_block_zero (k : ℕ) (hk : 2 ≤ k) (x : AntibonacciAlphabet k) :
    (antibonacciMorphism k hk).block x ⟨0, by omega⟩ = antibonacciInit k hk := by
  apply AntibonacciAlphabet.ext
  rw [antibonacciInit_val]
  have hi : 0 < k / 2 := by omega
  by_cases he : Even k
  · rw [antibonacciMorphism_block_even_lt hk he x hi, Nat.sub_zero]
  · by_cases hx : x.1 ≤ k / 2
    · rw [antibonacciMorphism_block_odd_le_lt hk he x hx hi, Nat.sub_zero]
    · rw [antibonacciMorphism_block_odd_gt_le hk he x (Nat.lt_of_not_ge hx) hi.le, Nat.sub_zero]

/-- `antibonacciMorphism k hk` is prolongable at `antibonacciInit k hk`. -/
theorem isProlongable_antibonacciMorphism (k : ℕ) (hk : 2 ≤ k) :
    have : NeZero k := ⟨by omega⟩
    (antibonacciMorphism k hk).IsProlongable (antibonacciInit k hk) := by
  have : NeZero k := ⟨by omega⟩
  rw [TauCeti.UniformMorphism.isProlongable_iff]
  exact antibonacciMorphism_block_zero k hk (antibonacciInit k hk)

/-- Uniqueness characterization for the morphic fixed point of `antibonacciMorphism k hk`. -/
theorem antibonacciSeq_unique_fixedPoint (k : ℕ) (hk : 2 ≤ k)
    (x : ℕ → AntibonacciAlphabet k) :
    have : NeZero k := ⟨by omega⟩
    x = (antibonacciMorphism k hk).fixedPoint (antibonacciInit k hk) ↔
      x 0 = antibonacciInit k hk ∧
        ∀ (n : ℕ) (d : Fin k), x (k * n + d) = (antibonacciMorphism k hk).block (x n) d := by
  have : NeZero k := ⟨by omega⟩
  exact (isProlongable_antibonacciMorphism k hk).eq_fixedPoint_iff hk

end AlphabetAndMorphism

/-! ### Morphic formula, interval bounds, remainder recurrences, and automaticity -/

section FixedPointIdentity

private lemma div_two_le_choose_two (k : ℕ) : k / 2 ≤ (k + 1).choose 2 := by
  rw [← triNum_eq_choose, triNum_def]
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain rfl : k = 0 := by omega
    decide
  · decide
  · have hk2' : 2 ≤ k + 1 := by omega
    calc
      k / 2 ≤ k := Nat.div_le_self k 2
      _ = 2 * k / 2 := by omega
      _ ≤ (k + 1) * k / 2 := Nat.div_le_div_right (Nat.mul_le_mul_right k hk2')
      _ = k * (k + 1) / 2 := by rw [Nat.mul_comm]

private lemma choose_two_sub_half_even {k : ℕ} (he : Even k) :
    (k + 1).choose 2 - k / 2 = (k / 2) * k := by
  rw [← triNum_eq_choose, triNum_def]
  have hk2 := even_half_eq he
  have hprod : k * (k + 1) = 2 * ((k / 2) * (k + 1)) := by
    calc
      k * (k + 1) = (2 * (k / 2)) * (k + 1) := by rw [hk2]
      _ = 2 * ((k / 2) * (k + 1)) := by ring
  rw [hprod, Nat.mul_div_right _ (by decide)]
  calc
    (k / 2) * (k + 1) - k / 2 = (k / 2) * k + k / 2 - k / 2 := by ring_nf
    _ = (k / 2) * k := Nat.add_sub_cancel _ _

private lemma choose_two_sub_half_odd {k : ℕ} (ho : ¬ Even k) :
    (k + 1).choose 2 - k / 2 = (k / 2) * k + k / 2 + 1 := by
  rw [← triNum_eq_choose, triNum_def]
  have hk2 := not_even_half_eq ho
  have hk1 : k + 1 = 2 * (k / 2 + 1) := by omega
  have hprod : k * (k + 1) = 2 * (k * (k / 2 + 1)) := by
    rw [hk1]; ring
  rw [hprod, Nat.mul_div_right _ (by decide)]
  have hmul : k * (k / 2 + 1) = (k / 2) * k + k := by ring
  rw [hmul, ← hk2]
  omega

private def omegaState (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : AntibonacciAlphabet k :=
  have : NeZero k := ⟨by omega⟩
  (antibonacciMorphism k hk).fixedPoint (antibonacciInit k hk) n

private def omegaVal (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : ℕ :=
  (omegaState k hk n).1

private def rVal (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : ℕ :=
  (k + 1).choose 2 - k / 2 + omegaVal k hk n

private lemma rVal_even {k : ℕ} (hk : 2 ≤ k) (he : Even k) (n : ℕ) :
    rVal k hk n = (k / 2) * k + omegaVal k hk n := by
  rw [rVal, choose_two_sub_half_even he]

private lemma rVal_odd {k : ℕ} (hk : 2 ≤ k) (ho : ¬ Even k) (n : ℕ) :
    rVal k hk n = (k / 2) * k + k / 2 + 1 + omegaVal k hk n := by
  rw [rVal, choose_two_sub_half_odd ho]

private lemma rVal_bounds (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    k + 1 ≤ rVal k hk n ∧ rVal k hk n ≤ k ^ 2 := by
  by_cases he : Even k
  · have hk2 := even_half_eq he
    have hx := antibonacciAlphabet_even_prop he (omegaState k hk n)
    change 1 ≤ omegaVal k hk n ∧ omegaVal k hk n ≤ k at hx
    rw [rVal_even hk he n, sq]
    have hi : 1 ≤ k / 2 := by omega
    have hlo : 1 * k ≤ (k / 2) * k := Nat.mul_le_mul_right k hi
    have hhi1 : (k / 2 + 1) ≤ k := by omega
    have hhi : (k / 2 + 1) * k ≤ k * k := Nat.mul_le_mul_right k hhi1
    rw [one_mul] at hlo
    rw [Nat.add_mul, one_mul] at hhi
    omega
  · have hk2 := not_even_half_eq he
    have hx : omegaVal k hk n < k := antibonacciAlphabet_odd_prop he (omegaState k hk n)
    rw [rVal_odd hk he n, sq]
    have hi : 1 ≤ k / 2 := by omega
    have hlo : 1 * k ≤ (k / 2) * k := Nat.mul_le_mul_right k hi
    have hkk : (k / 2) * k + (k / 2 + 1) * k = k * k := by
      calc
        (k / 2) * k + (k / 2 + 1) * k = (2 * (k / 2) + 1) * k := by ring
        _ = k * k := by rw [hk2]
    have hhi1 : k / 2 + 1 + omegaVal k hk n ≤ (k / 2 + 1) * k := by
      have : k / 2 + 1 + omegaVal k hk n ≤ 2 * k := by omega
      have : 2 ≤ k / 2 + 1 := by omega
      nlinarith
    rw [one_mul] at hlo
    omega

private def ACan (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : ℕ :=
  (k ^ 2 + 1) * n + rVal k hk n

private def BCan (k : ℕ) (hk : 2 ≤ k) (m : ℕ) : ℕ :=
  let q := m / (k * k)
  let p := m % (k * k)
  (k ^ 2 + 1) * q + (if p + 1 < rVal k hk q then p + 1 else p + 2)

private lemma ACan_strictMono (k : ℕ) (hk : 2 ≤ k) : StrictMono (ACan k hk) := by
  intro n₁ n₂ hlt
  have h1 := rVal_bounds k hk n₁
  have h2 := rVal_bounds k hk n₂
  simp only [ACan]
  nlinarith

private lemma BCan_off_bounds (k : ℕ) (hk : 2 ≤ k) (q p : ℕ) (hp : p < k * k) :
    1 ≤ (if p + 1 < rVal k hk q then p + 1 else p + 2) ∧
      (if p + 1 < rVal k hk q then p + 1 else p + 2) ≤ k ^ 2 + 1 ∧
      (if p + 1 < rVal k hk q then p + 1 else p + 2) ≠ rVal k hk q := by
  have hr := rVal_bounds k hk q
  rw [sq] at hr ⊢
  split_ifs <;> omega

private lemma BCan_strictMono (k : ℕ) (hk : 2 ≤ k) : StrictMono (BCan k hk) := by
  intro m₁ m₂ hm
  have hk2pos : 0 < k * k := by nlinarith
  set q₁ := m₁ / (k * k)
  set p₁ := m₁ % (k * k)
  set q₂ := m₂ / (k * k)
  set p₂ := m₂ % (k * k)
  have hp1 : p₁ < k * k := Nat.mod_lt m₁ hk2pos
  have hp2 : p₂ < k * k := Nat.mod_lt m₂ hk2pos
  have hdm1 : q₁ * (k * k) + p₁ = m₁ := by rw [Nat.mul_comm]; exact Nat.div_add_mod m₁ (k * k)
  have hdm2 : q₂ * (k * k) + p₂ = m₂ := by rw [Nat.mul_comm]; exact Nat.div_add_mod m₂ (k * k)
  have hq : q₁ ≤ q₂ := Nat.div_le_div_right hm.le
  rcases eq_or_lt_of_le hq with hqeq | hqlt
  · have hp12 : p₁ < p₂ := by
      have : q₁ * (k * k) + p₁ < q₂ * (k * k) + p₂ := by rw [hdm1, hdm2]; exact hm
      rw [hqeq] at this
      omega
    have hlt_off :
        (if p₁ + 1 < rVal k hk q₁ then p₁ + 1 else p₁ + 2) <
          (if p₂ + 1 < rVal k hk q₂ then p₂ + 1 else p₂ + 2) := by
      rw [hqeq]
      split_ifs <;> omega
    change (k ^ 2 + 1) * q₁ + (if p₁ + 1 < rVal k hk q₁ then p₁ + 1 else p₁ + 2) <
      (k ^ 2 + 1) * q₂ + (if p₂ + 1 < rVal k hk q₂ then p₂ + 1 else p₂ + 2)
    rw [hqeq] at hlt_off ⊢
    exact Nat.add_lt_add_left hlt_off ((k ^ 2 + 1) * q₂)
  · have h1 := BCan_off_bounds k hk q₁ p₁ hp1
    have h2 := BCan_off_bounds k hk q₂ p₂ hp2
    change (k ^ 2 + 1) * q₁ + (if p₁ + 1 < rVal k hk q₁ then p₁ + 1 else p₁ + 2) <
      (k ^ 2 + 1) * q₂ + (if p₂ + 1 < rVal k hk q₂ then p₂ + 1 else p₂ + 2)
    nlinarith

private lemma areComplementary_ACan_BCan (k : ℕ) (hk : 2 ≤ k) :
    AreComplementary (ACan k hk) (BCan k hk) := by
  have hk2pos : 0 < k * k := by nlinarith
  have hκpos : 0 < k ^ 2 + 1 := by omega
  refine AreComplementary.intro (ACan_strictMono k hk) (BCan_strictMono k hk) ?_ ?_ ?_ ?_
  · intro n
    have hr := rVal_bounds k hk n
    simp only [ACan]; omega
  · intro m
    have hp := Nat.mod_lt m hk2pos
    have ho := BCan_off_bounds k hk (m / (k * k)) (m % (k * k)) hp
    simp only [BCan]; omega
  · rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ ⟨m, hm⟩
    have hr := rVal_bounds k hk n
    set q := m / (k * k)
    set p := m % (k * k)
    have hp : p < k * k := Nat.mod_lt m hk2pos
    have ho := BCan_off_bounds k hk q p hp
    set off := if p + 1 < rVal k hk q then p + 1 else p + 2
    have heq1 : ACan k hk n - 1 = BCan k hk m - 1 := congrArg (· - 1) hm.symm
    have hA1 : ACan k hk n - 1 = (k ^ 2 + 1) * n + (rVal k hk n - 1) := by
      simp only [ACan]; omega
    have hB1 : BCan k hk m - 1 = (k ^ 2 + 1) * q + (off - 1) := by
      change (k ^ 2 + 1) * q + off - 1 = _; omega
    have hrlt : rVal k hk n - 1 < k ^ 2 + 1 := by omega
    have holt : off - 1 < k ^ 2 + 1 := by omega
    have hdivA : (ACan k hk n - 1) / (k ^ 2 + 1) = n := by
      rw [hA1, Nat.add_comm, Nat.add_mul_div_left _ _ hκpos, Nat.div_eq_of_lt hrlt, Nat.zero_add]
    have hdivB : (BCan k hk m - 1) / (k ^ 2 + 1) = q := by
      rw [hB1, Nat.add_comm, Nat.add_mul_div_left _ _ hκpos, Nat.div_eq_of_lt holt, Nat.zero_add]
    have hqeq : n = q := by rw [← hdivA, heq1, hdivB]
    have hmodA : (ACan k hk n - 1) % (k ^ 2 + 1) = rVal k hk n - 1 := by
      rw [hA1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
    have hmodB : (BCan k hk m - 1) % (k ^ 2 + 1) = off - 1 := by
      rw [hB1, Nat.mul_add_mod, Nat.mod_eq_of_lt holt]
    have hmodeq : rVal k hk n - 1 = off - 1 := by rw [← hmodA, heq1, hmodB]
    have : rVal k hk q = off := by rw [← hqeq]; omega
    exact ho.2.2 this.symm
  · ext z
    simp only [Set.mem_union, Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨n, rfl⟩ | ⟨m, rfl⟩)
      · have hr := rVal_bounds k hk n
        simp only [ACan]; omega
      · have hp := Nat.mod_lt m hk2pos
        have ho := BCan_off_bounds k hk (m / (k * k)) (m % (k * k)) hp
        simp only [BCan]; omega
    · intro hz1
      set q := (z - 1) / (k ^ 2 + 1)
      set s := (z - 1) % (k ^ 2 + 1)
      have hs : s < k ^ 2 + 1 := Nat.mod_lt (z - 1) hκpos
      have hz_eq : z = (k ^ 2 + 1) * q + (s + 1) := by
        have hdm : (k ^ 2 + 1) * q + s = z - 1 := Nat.div_add_mod (z - 1) (k ^ 2 + 1)
        omega
      have hr := rVal_bounds k hk q
      have hrsq : rVal k hk q ≤ k * k := by rw [← sq]; exact hr.2
      have hssq : s < k * k + 1 := by rw [← sq]; exact hs
      rcases lt_trichotomy (s + 1) (rVal k hk q) with hlt | heq | hgt
      · refine Or.inr ⟨q * (k * k) + s, ?_⟩
        have hslt : s < k * k := by omega
        have hdiv : (q * (k * k) + s) / (k * k) = q := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk2pos, Nat.div_eq_of_lt hslt, Nat.zero_add]
        have hmod : (q * (k * k) + s) % (k * k) = s := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hslt]
        simp only [BCan, hdiv, hmod, hlt, ↓reduceIte, ← hz_eq]
      · refine Or.inl ⟨q, ?_⟩
        simp only [ACan, ← heq, ← hz_eq]
      · refine Or.inr ⟨q * (k * k) + (s - 1), ?_⟩
        have hslt : s - 1 < k * k := by omega
        have hdiv : (q * (k * k) + (s - 1)) / (k * k) = q := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk2pos, Nat.div_eq_of_lt hslt, Nat.zero_add]
        have hmod : (q * (k * k) + (s - 1)) % (k * k) = s - 1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hslt]
        have hnotlt : ¬ (s - 1 + 1 < rVal k hk q) := by omega
        simp only [BCan, hdiv, hmod, hnotlt, ↓reduceIte]
        rw [hz_eq]
        omega

private lemma omegaVal_mul_add (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (d : Fin k) :
    omegaVal k hk (n * k + d.1) =
      ((antibonacciMorphism k hk).block (omegaState k hk n) d).1 := by
  have : NeZero k := ⟨by omega⟩
  rw [Nat.mul_comm n k]
  exact congrArg AntibonacciAlphabet.val
    ((isProlongable_antibonacciMorphism k hk).fixedPoint_mul_add hk d n)

private lemma count_ge_lt_block {k ℓ r : ℕ} (hr : (ℓ + 1) * k < r) :
    (∑ j : Fin k, if ℓ * k + j.1 + 1 < r then 0 else 1) = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj : ℓ * k + j.1 + 1 < r := by
    have : ℓ * k + j.1 + 1 ≤ (ℓ + 1) * k := by rw [Nat.add_mul, one_mul]; omega
    exact lt_of_le_of_lt this hr
  simp [hj]

private lemma count_ge_gt_block {k ℓ r : ℕ} (hr : r ≤ ℓ * k + 1) :
    (∑ j : Fin k, if ℓ * k + j.1 + 1 < r then 0 else 1) = k := by
  have hsum : (∑ j : Fin k, if ℓ * k + j.1 + 1 < r then 0 else 1) = ∑ _j : Fin k, 1 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot : ¬ (ℓ * k + j.1 + 1 < r) := by omega
    simp [hnot]
  rw [hsum]
  simp

private lemma count_ge_in_block {k ℓ r : ℕ} (hlo : ℓ * k + 1 ≤ r) (hhi : r ≤ (ℓ + 1) * k) :
    (∑ j : Fin k, if ℓ * k + j.1 + 1 < r then 0 else 1) = (ℓ + 1) * k + 1 - r := by
  let c : ℕ := r - ℓ * k - 1
  have hc_lt : c < k := by rw [Nat.add_mul, one_mul] at hhi; omega
  have hc_eq : r = ℓ * k + c + 1 := by omega
  have hsplit :
      (∑ j : Fin k, if ℓ * k + j.1 + 1 < r then 0 else 1) =
        ∑ j : Fin k, if c ≤ j.1 then 1 else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : c ≤ j.1
    · have hnot : ¬ (ℓ * k + j.1 + 1 < r) := by omega
      simp [hj, hnot]
    · have hlt : ℓ * k + j.1 + 1 < r := by omega
      simp [hj, hlt]
  rw [hsplit, ← Finset.card_filter]
  have hsum_comp :
      (Finset.univ.filter (fun j : Fin k ↦ c ≤ j.1)).card +
          (Finset.univ.filter (fun j : Fin k ↦ ¬ c ≤ j.1)).card = k := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun j : Fin k ↦ c ≤ j.1)
    simpa using this
  have hlt_card :
      (Finset.univ.filter (fun j : Fin k ↦ ¬ c ≤ j.1)).card = c := by
    let emb : Fin c ↪ Fin k :=
      ⟨fun i ↦ ⟨i.1, lt_trans i.isLt hc_lt⟩,
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have himg :
        Finset.univ.filter (fun j : Fin k ↦ ¬ c ≤ j.1) = Finset.univ.map emb := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · intro hj
        exact ⟨⟨j.1, by omega⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩
        exact Nat.not_le_of_gt i.isLt
    rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [Nat.add_mul, one_mul]
  omega

private lemma isAntiRecurrence_ACan_BCan (k : ℕ) (hk : 2 ≤ k) :
    IsAntiRecurrence (antiBonacciVec k) (ACan k hk) (BCan k hk) := by
  refine IsAntiRecurrence.intro (areComplementary_ACan_BCan k hk) fun N ↦ ?_
  have hk0 : 0 < k := by omega
  have hk2pos : 0 < k * k := by nlinarith
  set n := N / k
  set ℓ := N % k
  have hℓ : ℓ < k := Nat.mod_lt N hk0
  have hN : N = n * k + ℓ := by rw [Nat.mul_comm]; exact (Nat.div_add_mod N k).symm
  have hblock_sum :
      ∑ j : Fin k, antiBonacciVec k j * BCan k hk (N * k + j.1) =
        k * (k ^ 2 + 1) * n + k ^ 2 * ℓ + (k + 1).choose 2 +
          ∑ j : Fin k, if ℓ * k + j.1 + 1 < rVal k hk n then 0 else 1 := by
    have hidx : ∀ j : Fin k, N * k + j.1 = n * (k * k) + (ℓ * k + j.1) := fun j ↦ by
      rw [hN]; ring
    have hrem : ∀ j : Fin k, ℓ * k + j.1 < k * k := fun j ↦ by
      have : ℓ + 1 ≤ k := hℓ
      have : (ℓ + 1) * k ≤ k * k := Nat.mul_le_mul_right k this
      rw [Nat.add_mul, one_mul] at this
      omega
    have hterm :
        ∀ j : Fin k, antiBonacciVec k j * BCan k hk (N * k + j.1) =
          (k ^ 2 + 1) * n + (ℓ * k + j.1 + 1) +
            (if ℓ * k + j.1 + 1 < rVal k hk n then 0 else 1) := fun j ↦ by
      rw [antiBonacciVec_apply, one_mul, hidx j]
      have hdiv : (n * (k * k) + (ℓ * k + j.1)) / (k * k) = n := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk2pos,
          Nat.div_eq_of_lt (hrem j), Nat.zero_add]
      have hmod : (n * (k * k) + (ℓ * k + j.1)) % (k * k) = ℓ * k + j.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hrem j)]
      simp only [BCan, hdiv, hmod]
      split_ifs <;> omega
    have htri : ∑ j : Fin k, (j.1 + 1) = (k + 1).choose 2 := by
      rw [← initTerm_antiBonacciVec k, initTerm_def]
      simp
    have hlin : ∑ j : Fin k, (ℓ * k + j.1 + 1) = k ^ 2 * ℓ + (k + 1).choose 2 := by
      calc
        ∑ j : Fin k, (ℓ * k + j.1 + 1) = ∑ j : Fin k, (ℓ * k + (j.1 + 1)) :=
          Finset.sum_congr rfl fun j _ ↦ by omega
        _ = (∑ _j : Fin k, ℓ * k) + ∑ j : Fin k, (j.1 + 1) := Finset.sum_add_distrib
        _ = k * (ℓ * k) + (k + 1).choose 2 := by simp [htri]
        _ = k ^ 2 * ℓ + (k + 1).choose 2 := by ring
    calc
      ∑ j : Fin k, antiBonacciVec k j * BCan k hk (N * k + j.1) =
          ∑ j : Fin k,
            (((k ^ 2 + 1) * n + (ℓ * k + j.1 + 1)) +
              (if ℓ * k + j.1 + 1 < rVal k hk n then 0 else 1)) :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = (∑ _j : Fin k, (k ^ 2 + 1) * n) + (∑ j : Fin k, (ℓ * k + j.1 + 1)) +
            ∑ j : Fin k, if ℓ * k + j.1 + 1 < rVal k hk n then 0 else 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = k * (k ^ 2 + 1) * n + k ^ 2 * ℓ + (k + 1).choose 2 +
            ∑ j : Fin k, if ℓ * k + j.1 + 1 < rVal k hk n then 0 else 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hlin]
        ring
  rw [hblock_sum]
  have hω :
      omegaVal k hk N = ((antibonacciMorphism k hk).block (omegaState k hk n) ⟨ℓ, hℓ⟩).1 := by
    rw [hN]; exact omegaVal_mul_add k hk n ⟨ℓ, hℓ⟩
  have hA_eq :
      ACan k hk N =
        k * (k ^ 2 + 1) * n + k ^ 2 * ℓ + ℓ + ((k + 1).choose 2 - k / 2) + omegaVal k hk N := by
    simp only [ACan, rVal]
    rw [hN]
    ring
  rw [hA_eq, hω]
  have hle := div_two_le_choose_two k
  suffices h :
      ℓ + ((antibonacciMorphism k hk).block (omegaState k hk n) ⟨ℓ, hℓ⟩).1 =
        k / 2 + ∑ j : Fin k, if ℓ * k + j.1 + 1 < rVal k hk n then 0 else 1 by
    omega
  by_cases he : Even k
  · have hk2 := even_half_eq he
    have hx := antibonacciAlphabet_even_prop he (omegaState k hk n)
    dsimp only [omegaVal] at *
    have hr : rVal k hk n = (k / 2) * k + (omegaState k hk n).1 := rVal_even hk he n
    rcases lt_trichotomy ℓ (k / 2) with h1 | h1 | h1
    · have hlt : (ℓ + 1) * k < rVal k hk n := by
        have : (ℓ + 1) * k ≤ (k / 2) * k := Nat.mul_le_mul_right k h1
        omega
      rw [antibonacciMorphism_block_even_lt hk he _ h1, count_ge_lt_block hlt]
      dsimp only
      omega
    · have hlo : ℓ * k + 1 ≤ rVal k hk n := by rw [hr, h1]; omega
      have hhi : rVal k hk n ≤ (ℓ + 1) * k := by rw [hr, h1, Nat.add_mul, one_mul]; omega
      rw [antibonacciMorphism_block_even_eq hk he _ h1, count_ge_in_block hlo hhi, hr, h1,
        Nat.add_mul, one_mul]
      omega
    · have hgt : rVal k hk n ≤ ℓ * k + 1 := by
        have hmul : (k / 2) * k + k ≤ ℓ * k := by
          calc
            (k / 2) * k + k = (k / 2 + 1) * k := by ring
            _ ≤ ℓ * k := Nat.mul_le_mul_right k h1
        omega
      rw [antibonacciMorphism_block_even_gt hk he _ h1, count_ge_gt_block hgt]
      dsimp only
      omega
  · have hk2 := not_even_half_eq he
    have hx : (omegaState k hk n).1 < k := antibonacciAlphabet_odd_prop he (omegaState k hk n)
    have hr : rVal k hk n = (k / 2) * k + k / 2 + 1 + (omegaState k hk n).1 := rVal_odd hk he n
    by_cases hxle : (omegaState k hk n).1 ≤ k / 2
    · rcases lt_trichotomy ℓ (k / 2) with h1 | h1 | h1
      · have hlt : (ℓ + 1) * k < rVal k hk n := by
          have : (ℓ + 1) * k ≤ (k / 2) * k := Nat.mul_le_mul_right k h1
          omega
        rw [antibonacciMorphism_block_odd_le_lt hk he _ hxle h1, count_ge_lt_block hlt]
        dsimp only
        omega
      · have hlo : ℓ * k + 1 ≤ rVal k hk n := by rw [hr, h1]; omega
        have hhi : rVal k hk n ≤ (ℓ + 1) * k := by rw [hr, h1, Nat.add_mul, one_mul]; omega
        rw [antibonacciMorphism_block_odd_le_eq hk he _ hxle h1, count_ge_in_block hlo hhi,
          hr, h1, Nat.add_mul, one_mul]
        omega
      · have hgt : rVal k hk n ≤ ℓ * k + 1 := by
          have hmul : (k / 2) * k + k ≤ ℓ * k := by
            calc
              (k / 2) * k + k = (k / 2 + 1) * k := by ring
              _ ≤ ℓ * k := Nat.mul_le_mul_right k h1
          omega
        rw [antibonacciMorphism_block_odd_le_gt hk he _ hxle h1, count_ge_gt_block hgt]
        dsimp only
        omega
    · have hxgt : k / 2 < (omegaState k hk n).1 := Nat.lt_of_not_ge hxle
      rcases lt_trichotomy ℓ (k / 2 + 1) with h1 | h1 | h1
      · have hle' : ℓ ≤ k / 2 := by omega
        have hlt : (ℓ + 1) * k < rVal k hk n := by
          have hmul : (ℓ + 1) * k ≤ (k / 2) * k + k := by
            calc
              (ℓ + 1) * k ≤ (k / 2 + 1) * k := Nat.mul_le_mul_right k (by omega)
              _ = (k / 2) * k + k := by ring
          omega
        rw [antibonacciMorphism_block_odd_gt_le hk he _ hxgt hle', count_ge_lt_block hlt]
        dsimp only
        omega
      · have hlo : ℓ * k + 1 ≤ rVal k hk n := by
          rw [hr, h1, Nat.add_mul, one_mul]
          omega
        have hhi : rVal k hk n ≤ (ℓ + 1) * k := by
          rw [hr, h1, Nat.add_mul, Nat.add_mul, one_mul]
          omega
        rw [antibonacciMorphism_block_odd_gt_eq hk he _ hxgt h1, count_ge_in_block hlo hhi,
          hr, h1, Nat.add_mul, Nat.add_mul, one_mul]
        omega
      · have hgt : rVal k hk n ≤ ℓ * k + 1 := by
          have hmul : (k / 2) * k + 2 * k ≤ ℓ * k := by
            calc
              (k / 2) * k + 2 * k = (k / 2 + 2) * k := by ring
              _ ≤ ℓ * k := Nat.mul_le_mul_right k h1
          omega
        rw [antibonacciMorphism_block_odd_gt_gt hk he _ hxgt h1, count_ge_gt_block hgt]
        dsimp only
        omega

/-- **Theorem 7**: for every `k ≥ 2`, the anti-$k$-bonacci sequence
`antiRecSeq (antiBonacciVec k)` satisfies
$A_{n+1} = (k^2 + 1)n + t_k - \lfloor k/2 \rfloor + i_n$, where `(i_n)` is the unique morphic
fixed point of `antibonacciMorphism k hk` starting from `antibonacciInit k hk`. -/
theorem antibonacci_eq_fixedPoint (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    have : NeZero k := ⟨by omega⟩
    antiRecSeq (antiBonacciVec k) n =
      (k ^ 2 + 1) * n + (k + 1).choose 2 - k / 2 +
        ((antibonacciMorphism k hk).fixedPoint (antibonacciInit k hk) n).1 := by
  have huniq := (antiRecSeq_unique hk (antiBonacciVec_pos k) (isAntiRecurrence_ACan_BCan k hk)).1
  have h := congrFun huniq n
  have hle : k / 2 ≤ (k + 1).choose 2 := div_two_le_choose_two k
  rw [← h]
  simp only [ACan, rVal, omegaVal, omegaState]
  omega

/-- Explicit formula for the complementary non-anti-$k$-bonacci sequence
`nonAntiRecSeq (antiBonacciVec k)`. -/
theorem nonAntiRecSeq_antiBonacciVec_eq (k : ℕ) (hk : 2 ≤ k) (m : ℕ) :
    have : NeZero k := ⟨by omega⟩
    let q := m / (k * k)
    let p := m % (k * k)
    let r := (k + 1).choose 2 - k / 2 +
      ((antibonacciMorphism k hk).fixedPoint (antibonacciInit k hk) q).1
    nonAntiRecSeq (antiBonacciVec k) m =
      (k ^ 2 + 1) * q + (if p + 1 < r then p + 1 else p + 2) := by
  have huniq := (antiRecSeq_unique hk (antiBonacciVec_pos k) (isAntiRecurrence_ACan_BCan k hk)).2
  exact (congrFun huniq m).symm

/-- **Lemma 6**: for every `k ≥ 2` and `n : ℕ`, the anti-$k$-bonacci term
`antiRecSeq (antiBonacciVec k) n` belongs to the interval
$[(k^2 + 1)n + 1, (k^2 + 1)(n + 1)]$. -/
theorem antibonacci_mem_interval (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    (k ^ 2 + 1) * n + 1 ≤ antiRecSeq (antiBonacciVec k) n ∧
      antiRecSeq (antiBonacciVec k) n ≤ (k ^ 2 + 1) * (n + 1) := by
  have huniq := (antiRecSeq_unique hk (antiBonacciVec_pos k) (isAntiRecurrence_ACan_BCan k hk)).1
  rw [← huniq]
  have hr := rVal_bounds k hk n
  have hmul : (k ^ 2 + 1) * (n + 1) = (k ^ 2 + 1) * n + (k ^ 2 + 1) := by ring
  simp only [ACan]
  omega

/-- The normalized remainder $a_{n+1} = A_{n+1} - (k^2 + 1)n - \lfloor k/2 \rfloor k$ appearing in
Lemma 6. -/
noncomputable def antibonacciRem (k n : ℕ) : ℕ :=
  antiRecSeq (antiBonacciVec k) n - (k ^ 2 + 1) * n - (k / 2) * k

/-- Definitional unfolding of `antibonacciRem`. -/
theorem antibonacciRem_def (k n : ℕ) :
    antibonacciRem k n = antiRecSeq (antiBonacciVec k) n - (k ^ 2 + 1) * n - (k / 2) * k :=
  (rfl)

/-- For even `k ≥ 2`, `antibonacciRem k n` coincides with the morphic letter in `{1, ..., k}`
and satisfies $A_{n+1} = (k^2 + 1)n + (k/2)k + a_{n+1}$. -/
theorem antibonacci_rem_even {k : ℕ} (hk : 2 ≤ k) (he : Even k) (n : ℕ) :
    have : NeZero k := ⟨by omega⟩
    antibonacciRem k n =
        ((antibonacciMorphism k hk).fixedPoint (antibonacciInit k hk) n).1 ∧
      1 ≤ antibonacciRem k n ∧ antibonacciRem k n ≤ k ∧
      antiRecSeq (antiBonacciVec k) n = (k ^ 2 + 1) * n + (k / 2) * k + antibonacciRem k n := by
  have : NeZero k := ⟨by omega⟩
  have heq := antibonacci_eq_fixedPoint k hk n
  have hsub := choose_two_sub_half_even he
  have hle := div_two_le_choose_two k
  have hx := antibonacciAlphabet_even_prop he (omegaState k hk n)
  have hrem :
      antibonacciRem k n =
        ((antibonacciMorphism k hk).fixedPoint (antibonacciInit k hk) n).1 := by
    rw [antibonacciRem_def, heq]
    omega
  refine ⟨hrem, ?_, ?_, ?_⟩
  · rw [hrem]; exact hx.1
  · rw [hrem]; exact hx.2
  · rw [hrem, heq]; omega

/-- For odd `k ≥ 2`, `antibonacciRem k n` shifts the morphic letter into `[k / 2 + 1, k / 2 + k]`
and satisfies $A_{n+1} = (k^2 + 1)n + \lfloor k/2 \rfloor k + a_{n+1}$. -/
theorem antibonacci_rem_odd {k : ℕ} (hk : 2 ≤ k) (ho : ¬ Even k) (n : ℕ) :
    have : NeZero k := ⟨by omega⟩
    antibonacciRem k n =
        k / 2 + 1 + ((antibonacciMorphism k hk).fixedPoint (antibonacciInit k hk) n).1 ∧
      k / 2 + 1 ≤ antibonacciRem k n ∧ antibonacciRem k n ≤ k / 2 + k ∧
      antiRecSeq (antiBonacciVec k) n = (k ^ 2 + 1) * n + (k / 2) * k + antibonacciRem k n := by
  have : NeZero k := ⟨by omega⟩
  have heq := antibonacci_eq_fixedPoint k hk n
  have hsub := choose_two_sub_half_odd ho
  have hle := div_two_le_choose_two k
  have hx := antibonacciAlphabet_odd_prop ho (omegaState k hk n)
  dsimp only [omegaState] at hx
  have hrem :
      antibonacciRem k n =
        k / 2 + 1 + ((antibonacciMorphism k hk).fixedPoint (antibonacciInit k hk) n).1 := by
    rw [antibonacciRem_def, heq]
    omega
  refine ⟨hrem, ?_, ?_, ?_⟩
  · rw [hrem]; omega
  · rw [hrem]; omega
  · rw [hrem, heq]; omega

/-- Remainder recurrence for even `k ≥ 2` (Equation `eq:k-even`, 0-indexed `ℓ < k`). -/
theorem antibonacci_rem_rec_even {k : ℕ} (hk : 2 ≤ k) (he : Even k) (n ℓ : ℕ) (hℓ : ℓ < k) :
    antibonacciRem k (n * k + ℓ) =
      if ℓ < k / 2 then k / 2 - ℓ
      else if ℓ = k / 2 then k + 1 - antibonacciRem k n
      else k - (ℓ - k / 2) := by
  have hremN := (antibonacci_rem_even hk he (n * k + ℓ)).1
  have hremn := (antibonacci_rem_even hk he n).1
  have hω : omegaVal k hk (n * k + ℓ) =
      ((antibonacciMorphism k hk).block (omegaState k hk n) ⟨ℓ, hℓ⟩).1 :=
    omegaVal_mul_add k hk n ⟨ℓ, hℓ⟩
  dsimp only [omegaVal, omegaState] at hω
  rw [hremN, hω]
  rcases lt_trichotomy ℓ (k / 2) with h1 | h1 | h1
  · simp only [h1, ↓reduceIte]
    exact antibonacciMorphism_block_even_lt hk he _ h1
  · have hnot : ¬ ℓ < k / 2 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      antibonacciMorphism_block_even_eq hk he _ h1, hremn]
  · have hnot : ¬ ℓ < k / 2 := by omega
    simp only [hnot, h1.ne', ↓reduceIte]
    exact antibonacciMorphism_block_even_gt hk he _ h1

/-- Remainder recurrence for odd `k ≥ 2` when `antibonacciRem k n ≤ k`
(Equation `eq:k-odd1`, 0-indexed `ℓ < k`). -/
theorem antibonacci_rem_rec_odd_le {k : ℕ} (hk : 2 ≤ k) (ho : ¬ Even k) (n : ℕ)
    (hle : antibonacciRem k n ≤ k) (ℓ : ℕ) (hℓ : ℓ < k) :
    antibonacciRem k (n * k + ℓ) =
      if ℓ < k / 2 then k - ℓ
      else if ℓ = k / 2 then k + k / 2 + 2 - antibonacciRem k n
      else 2 * k - ℓ := by
  have : NeZero k := ⟨by omega⟩
  have hk2 := not_even_half_eq ho
  have hremN := (antibonacci_rem_odd hk ho (n * k + ℓ)).1
  have hremn := (antibonacci_rem_odd hk ho n).1
  have hx : ((antibonacciMorphism k hk).fixedPoint (antibonacciInit k hk) n).1 ≤ k / 2 := by
    omega
  have hω : omegaVal k hk (n * k + ℓ) =
      ((antibonacciMorphism k hk).block
        ((antibonacciMorphism k hk).fixedPoint (antibonacciInit k hk) n) ⟨ℓ, hℓ⟩).1 :=
    omegaVal_mul_add k hk n ⟨ℓ, hℓ⟩
  dsimp only [omegaVal, omegaState] at hω
  rw [hremN, hω]
  rcases lt_trichotomy ℓ (k / 2) with h1 | h1 | h1
  · simp only [h1, ↓reduceIte]
    rw [antibonacciMorphism_block_odd_le_lt hk ho _ hx h1]
    dsimp only
    omega
  · have hnot : ¬ ℓ < k / 2 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      antibonacciMorphism_block_odd_le_eq hk ho _ hx h1]
    omega
  · have hnot : ¬ ℓ < k / 2 := by omega
    simp only [hnot, h1.ne', ↓reduceIte]
    rw [antibonacciMorphism_block_odd_le_gt hk ho _ hx h1]
    dsimp only
    omega

/-- Remainder recurrence for odd `k ≥ 2` when `k < antibonacciRem k n`
(Equation `eq:k-odd2`, 0-indexed `ℓ < k`). -/
theorem antibonacci_rem_rec_odd_gt {k : ℕ} (hk : 2 ≤ k) (ho : ¬ Even k) (n : ℕ)
    (hgt : k < antibonacciRem k n) (ℓ : ℕ) (hℓ : ℓ < k) :
    antibonacciRem k (n * k + ℓ) =
      if ℓ ≤ k / 2 then k - ℓ
      else if ℓ = k / 2 + 1 then 2 * k + k / 2 + 1 - antibonacciRem k n
      else 2 * k - ℓ := by
  have : NeZero k := ⟨by omega⟩
  have hk2 := not_even_half_eq ho
  have hremN := (antibonacci_rem_odd hk ho (n * k + ℓ)).1
  have hremn := (antibonacci_rem_odd hk ho n).1
  have hx : k / 2 < ((antibonacciMorphism k hk).fixedPoint (antibonacciInit k hk) n).1 := by
    omega
  have hω : omegaVal k hk (n * k + ℓ) =
      ((antibonacciMorphism k hk).block
        ((antibonacciMorphism k hk).fixedPoint (antibonacciInit k hk) n) ⟨ℓ, hℓ⟩).1 :=
    omegaVal_mul_add k hk n ⟨ℓ, hℓ⟩
  dsimp only [omegaVal, omegaState] at hω
  rw [hremN, hω]
  rcases lt_trichotomy ℓ (k / 2 + 1) with h1 | h1 | h1
  · have hle : ℓ ≤ k / 2 := by omega
    simp only [hle, ↓reduceIte]
    rw [antibonacciMorphism_block_odd_gt_le hk ho _ hx hle]
    dsimp only
    omega
  · have hnotle : ¬ (ℓ ≤ k / 2) := by omega
    have hxlt := antibonacciAlphabet_odd_prop ho
      ((antibonacciMorphism k hk).fixedPoint (antibonacciInit k hk) n)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotle),
      ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      antibonacciMorphism_block_odd_gt_eq hk ho _ hx h1]
    omega
  · have hnotle : ¬ (ℓ ≤ k / 2) := by omega
    simp only [hnotle, h1.ne', ↓reduceIte]
    rw [antibonacciMorphism_block_odd_gt_gt hk ho _ hx h1]
    dsimp only
    omega

/-- The subsequence `antiRecSeq (antiBonacciVec k) (k * n)` (1-based $A_{kn+1}$) forms an
arithmetic progression with increment $k(k^2 + 1) = k^3 + k$. -/
theorem antibonacci_mul_add_one_progression (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    antiRecSeq (antiBonacciVec k) (k * n) =
      antiRecSeq (antiBonacciVec k) 0 + n * k * (k ^ 2 + 1) := by
  have : NeZero k := ⟨by omega⟩
  have hkn := antibonacci_eq_fixedPoint k hk (k * n)
  have h0 : antiRecSeq (antiBonacciVec k) 0 = (k + 1).choose 2 := by
    rw [antiRecSeq_zero_eq hk (antiBonacciVec_pos k), initTerm_antiBonacciVec]
  have hfp :
      (antibonacciMorphism k hk).fixedPoint (antibonacciInit k hk) (k * n) =
        antibonacciInit k hk := by
    rw [(isProlongable_antibonacciMorphism k hk).fixedPoint_mul hk n]
    exact antibonacciMorphism_block_zero k hk _
  have hle := div_two_le_choose_two k
  have hmul : (k ^ 2 + 1) * (k * n) = n * k * (k ^ 2 + 1) := by ring
  rw [hkn, h0, hfp, antibonacciInit_val]
  omega

/-- The shifted anti-$k$-bonacci difference sequence
`n ↦ (antiRecSeq (antiBonacciVec k) n : ℤ) - (k^2 + 1) * (n + 1)` is `k`-automatic for all
`k ≥ 2`. -/
theorem isAutomatic_antibonacci (k : ℕ) (hk : 2 ≤ k) :
    have : NeZero k := ⟨by omega⟩
    TauCeti.IsAutomatic k
      (fun n : ℕ ↦ (antiRecSeq (antiBonacciVec k) n : ℤ) - ((k ^ 2 + 1 : ℕ) : ℤ) * (n + 1)) := by
  have : NeZero k := ⟨by omega⟩
  let τ : AntibonacciAlphabet k → ℤ := fun x ↦
    (((k + 1).choose 2 - k / 2 : ℕ) : ℤ) - ((k ^ 2 + 1 : ℕ) : ℤ) + (x.1 : ℤ)
  have hle := div_two_le_choose_two k
  have heq :
      (fun n : ℕ ↦ (antiRecSeq (antiBonacciVec k) n : ℤ) - ((k ^ 2 + 1 : ℕ) : ℤ) * (n + 1)) =
        fun n ↦ τ ((antibonacciMorphism k hk).fixedPoint (antibonacciInit k hk) n) := by
    funext n
    have hn := antibonacci_eq_fixedPoint k hk n
    have hle' : k / 2 ≤ (k ^ 2 + 1) * n + (k + 1).choose 2 := le_trans hle (Nat.le_add_left _ _)
    simp only [τ]
    zify [hle, hle'] at hn ⊢
    linarith
  dsimp only
  rw [heq]
  exact (antibonacciMorphism k hk).isAutomatic_map_fixedPoint (antibonacciInit k hk) τ

/-- Clergyman's Conjecture holds for every anti-$k$-bonacci vector `antiBonacciVec k` (`k ≥ 2`),
stated directly in terms of `trace` and `kappa`. -/
theorem isAutomatic_antibonacci_clergyman (k : ℕ) (hk : 2 ≤ k) :
    have : NeZero (trace (antiBonacciVec k)) := ⟨by rw [trace_antiBonacciVec]; omega⟩
    TauCeti.IsAutomatic (trace (antiBonacciVec k))
      fun n : ℕ ↦
        (antiRecSeq (antiBonacciVec k) n : ℤ) - (kappa (antiBonacciVec k) : ℤ) * (n + 1) := by
  have h := isAutomatic_antibonacci k hk
  simpa [trace_antiBonacciVec, kappa_antiBonacciVec] using h

/-- The normalized anti-$k$-bonacci difference sequence
`n ↦ (antiRecSeq (antiBonacciVec k) n : ℤ) - (k^2 + 1) * n - (t_k - k / 2)` is `k`-automatic
for all `k ≥ 2`. -/
theorem isAutomatic_antibonacci_diff_sub (k : ℕ) (hk : 2 ≤ k) :
    have : NeZero k := ⟨by omega⟩
    TauCeti.IsAutomatic k
      (fun n : ℕ ↦
        (antiRecSeq (antiBonacciVec k) n : ℤ) - ((k ^ 2 + 1 : ℕ) : ℤ) * n -
          (((k + 1).choose 2 - k / 2 : ℕ) : ℤ)) := by
  have : NeZero k := ⟨by omega⟩
  have hle := div_two_le_choose_two k
  have heq :
      (fun n : ℕ ↦
        (antiRecSeq (antiBonacciVec k) n : ℤ) - ((k ^ 2 + 1 : ℕ) : ℤ) * n -
          (((k + 1).choose 2 - k / 2 : ℕ) : ℤ)) =
        fun n ↦ (((antibonacciMorphism k hk).fixedPoint (antibonacciInit k hk) n).1 : ℤ) := by
    funext n
    have hn := antibonacci_eq_fixedPoint k hk n
    have hle' : k / 2 ≤ (k ^ 2 + 1) * n + (k + 1).choose 2 := le_trans hle (Nat.le_add_left _ _)
    zify [hle, hle'] at hn ⊢
    linarith
  dsimp only
  rw [heq]
  exact (antibonacciMorphism k hk).isAutomatic_map_fixedPoint (antibonacciInit k hk)
    (fun x : AntibonacciAlphabet k ↦ (x.1 : ℤ))

end FixedPointIdentity

/-! ### Concrete checks against the $k = 3, 4, 5$ figures -/

section ConcreteFigures

private lemma dfao_evalFrom_comm {k : ℕ} {σ α : Type}
    (M : TauCeti.DFAO (Fin k) σ ℕ) (φ : TauCeti.UniformMorphism k α) (a₀ : α)
    (e : σ → α) (he_step : ∀ s d, e (M.step s d) = φ.block (e s) d)
    (s : σ) (w : List (Fin k)) :
    e (M.evalFrom s w) = (φ.toDFAO a₀ id).evalFrom (e s) w := by
  induction w generalizing s with
  | nil => simp
  | cons d u ih =>
    simp only [TauCeti.DFAO.evalFrom_cons, TauCeti.UniformMorphism.toDFAO_step]
    rw [ih (M.step s d), he_step s d]

private lemma dfao_eval_eq_fixedPoint {k : ℕ} (hk : 2 ≤ k) {σ : Type}
    (M : TauCeti.DFAO (Fin k) σ ℕ) (e : σ → AntibonacciAlphabet k)
    (he_start : e M.start = antibonacciInit k hk)
    (he_step : ∀ s d, e (M.step s d) = (antibonacciMorphism k hk).block (e s) d)
    (he_out : ∀ s, M.output s = (e s).1) (n : ℕ) :
    have : NeZero k := ⟨by omega⟩
    M.output (M.eval (((Nat.digits k n).map (Fin.ofNat k)).reverse)) =
      ((antibonacciMorphism k hk).fixedPoint (antibonacciInit k hk) n).1 := by
  have : NeZero k := ⟨by omega⟩
  dsimp only
  rw [TauCeti.UniformMorphism.fixedPoint_def, he_out, TauCeti.DFAO.eval_eq_evalFrom]
  have hcomm :=
    dfao_evalFrom_comm M (antibonacciMorphism k hk) (antibonacciInit k hk) e he_step M.start
      (((Nat.digits k n).map (Fin.ofNat k)).reverse)
  have h1 :
      (e (M.evalFrom M.start (((Nat.digits k n).map (Fin.ofNat k)).reverse))).1 =
        (((antibonacciMorphism k hk).toDFAO (antibonacciInit k hk) id).evalFrom (e M.start)
          (((Nat.digits k n).map (Fin.ofNat k)).reverse)).1 :=
    congrArg AntibonacciAlphabet.val hcomm
  rw [h1, he_start, TauCeti.DFAO.eval_eq_evalFrom, TauCeti.UniformMorphism.toDFAO_start]

/-- The 3-DFAO literally depicted in `A111.png` (`a/1, b/0, c/2`), encoded on `Fin 3` with
`0 = a`, `1 = b`, `2 = c`. -/
def antiTribonacciDepictedDFAO : TauCeti.DFAO (Fin 3) (Fin 3) ℕ where
  step
    | 0, 0 => 0
    | 0, 1 => 0
    | 0, 2 => 1
    | 1, 0 => 0
    | 1, 1 => 2
    | 1, 2 => 1
    | 2, 0 => 0
    | 2, 1 => 1
    | 2, 2 => 1
  start := 0
  output
    | 0 => 1
    | 1 => 0
    | 2 => 2

/-- The corrected 3-DFAO obtained from `A111.png` by swapping the outputs on states `b` and `c`
(`a/1, b/2, c/0`). -/
def antiTribonacciCorrectedDFAO : TauCeti.DFAO (Fin 3) (Fin 3) ℕ where
  step := antiTribonacciDepictedDFAO.step
  start := 0
  output
    | 0 => 1
    | 1 => 2
    | 2 => 0

private def fin3ToAlpha : Fin 3 → AntibonacciAlphabet 3
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨0, by decide⟩

/-- The corrected 3-DFAO `antiTribonacciCorrectedDFAO` agrees with the fixed point of
`antibonacciMorphism 3` for every `n : ℕ`. -/
theorem antiTribonacciCorrectedDFAO_eval_eq (n : ℕ) :
    antiTribonacciCorrectedDFAO.output
        (antiTribonacciCorrectedDFAO.eval (((Nat.digits 3 n).map (Fin.ofNat 3)).reverse)) =
      ((antibonacciMorphism 3 (by decide)).fixedPoint
        (antibonacciInit 3 (by decide)) n).1 := by
  refine dfao_eval_eq_fixedPoint (by decide) antiTribonacciCorrectedDFAO fin3ToAlpha
    (AntibonacciAlphabet.ext rfl) (fun s d ↦ ?_) (fun s ↦ ?_) n
  · apply AntibonacciAlphabet.ext
    fin_cases s <;> fin_cases d <;> rfl
  · fin_cases s <;> rfl

/-- `antiTribonacciCorrectedDFAO` computes `antiRecSeq ![1, 1, 1] n - 10 * n - 5` for every
`n : ℕ`. -/
theorem antiTribonacciCorrectedDFAO_eq_diff (n : ℕ) :
    (antiTribonacciCorrectedDFAO.output
        (antiTribonacciCorrectedDFAO.eval (((Nat.digits 3 n).map (Fin.ofNat 3)).reverse)) : ℤ) =
      (antiRecSeq ![1, 1, 1] n : ℤ) - 10 * n - 5 := by
  rw [antiTribonacciCorrectedDFAO_eval_eq n, ← antiBonacciVec_three]
  have hn := antibonacci_eq_fixedPoint 3 (by decide) n
  have hle : 3 / 2 ≤ (3 + 1).choose 2 := div_two_le_choose_two 3
  have h3 : (3 + 1).choose 2 - 3 / 2 = 5 := by decide
  rw [Nat.add_sub_assoc hle, h3] at hn
  omega

private lemma antiTribonacciCorrectedDFAO_at_two :
    antiTribonacciCorrectedDFAO.output
      (antiTribonacciCorrectedDFAO.eval (((Nat.digits 3 2).map (Fin.ofNat 3)).reverse)) = 2 := by
  have hdig : ((Nat.digits 3 2).map (Fin.ofNat 3)).reverse = [2] := by decide
  rw [hdig, TauCeti.DFAO.eval_singleton]
  rfl

private lemma antiTribonacciCorrectedDFAO_at_fourteen :
    antiTribonacciCorrectedDFAO.output
      (antiTribonacciCorrectedDFAO.eval (((Nat.digits 3 14).map (Fin.ofNat 3)).reverse)) = 2 := by
  have hdig : ((Nat.digits 3 14).map (Fin.ofNat 3)).reverse = [1, 1, 2] := by decide
  rw [hdig, TauCeti.DFAO.eval_cons, TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_singleton]
  rfl

/-- Concrete value `antiRecSeq ![1, 1, 1] 2 = 27` ($A_3 = 27$). -/
theorem antiRecSeq_antiTribonacci_two : antiRecSeq ![1, 1, 1] 2 = 27 := by
  have heq := antiTribonacciCorrectedDFAO_eq_diff 2
  rw [antiTribonacciCorrectedDFAO_at_two] at heq
  omega

/-- Concrete value `antiRecSeq ![1, 1, 1] 14 = 147` ($A_{15} = 147$, base-3 input `112`). -/
theorem antiRecSeq_antiTribonacci_fourteen : antiRecSeq ![1, 1, 1] 14 = 147 := by
  have heq := antiTribonacciCorrectedDFAO_eq_diff 14
  rw [antiTribonacciCorrectedDFAO_at_fourteen] at heq
  omega

/-- `antiTribonacciDepictedDFAO` (literally `a/1, b/0, c/2` from `A111.png`) disagrees with the
anti-Tribonacci difference sequence at `n = 2`. -/
theorem antiTribonacciDepictedDFAO_ne_at_two :
    (antiTribonacciDepictedDFAO.output
        (antiTribonacciDepictedDFAO.eval (((Nat.digits 3 2).map (Fin.ofNat 3)).reverse)) : ℤ) ≠
      (antiRecSeq ![1, 1, 1] 2 : ℤ) - 10 * 2 - 5 := by
  have hdig : ((Nat.digits 3 2).map (Fin.ofNat 3)).reverse = [2] := by decide
  have heval :
      antiTribonacciDepictedDFAO.output
        (antiTribonacciDepictedDFAO.eval (((Nat.digits 3 2).map (Fin.ofNat 3)).reverse)) = 0 := by
    rw [hdig, TauCeti.DFAO.eval_singleton]
    rfl
  rw [heval, antiRecSeq_antiTribonacci_two]
  omega

/-- `antiTribonacciDepictedDFAO` (literally `a/1, b/0, c/2` from `A111.png`) disagrees with the
anti-Tribonacci difference sequence at `n = 14` (base-3 expansion `112`). -/
theorem antiTribonacciDepictedDFAO_ne_at_fourteen :
    (antiTribonacciDepictedDFAO.output
        (antiTribonacciDepictedDFAO.eval (((Nat.digits 3 14).map (Fin.ofNat 3)).reverse)) : ℤ) ≠
      (antiRecSeq ![1, 1, 1] 14 : ℤ) - 10 * 14 - 5 := by
  have hdig : ((Nat.digits 3 14).map (Fin.ofNat 3)).reverse = [1, 1, 2] := by decide
  have heval :
      antiTribonacciDepictedDFAO.output
        (antiTribonacciDepictedDFAO.eval
          (((Nat.digits 3 14).map (Fin.ofNat 3)).reverse)) = 0 := by
    rw [hdig, TauCeti.DFAO.eval_cons, TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_singleton]
    rfl
  rw [heval, antiRecSeq_antiTribonacci_fourteen]
  omega

/-- For `k = 4`, `antibonacciMorphism 4` matches the caption rule `x ↦ 2, 1, 5 - x, 3` of
`A1111.png`. -/
theorem antibonacciMorphism_four_block (x : AntibonacciAlphabet 4) (d : Fin 4) :
    ((antibonacciMorphism 4 (by decide)).block x d).1 = ![2, 1, 5 - x.1, 3] d := by
  have hx := antibonacciAlphabet_even_prop (by decide : Even 4) x
  fin_cases d
  · exact antibonacciMorphism_block_even_lt (by decide) (by decide) x (by decide)
  · exact antibonacciMorphism_block_even_lt (by decide) (by decide) x (by decide)
  · exact antibonacciMorphism_block_even_eq (by decide) (by decide) x rfl
  · exact antibonacciMorphism_block_even_gt (by decide) (by decide) x (by decide)

/-- The 4-DFAO from `A1111.png` (`a/2, b/1, c/3, d/4`), encoded on `Fin 4` with
`0 = a, 1 = b, 2 = c, 3 = d`. -/
def antiTetrabonacciDFAO : TauCeti.DFAO (Fin 4) (Fin 4) ℕ where
  step
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => 2
    | 0, 3 => 2
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 3
    | 1, 3 => 2
    | 2, 0 => 0
    | 2, 1 => 1
    | 2, 2 => 0
    | 2, 3 => 2
    | 3, 0 => 0
    | 3, 1 => 1
    | 3, 2 => 1
    | 3, 3 => 2
  start := 0
  output
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 4

private def fin4ToAlpha : Fin 4 → AntibonacciAlphabet 4
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨4, by decide⟩

/-- `antiTetrabonacciDFAO` computes `antiRecSeq ![1, 1, 1, 1] n - 17 * n - 8` for every
`n : ℕ`. -/
theorem antiTetrabonacciDFAO_eq_diff (n : ℕ) :
    (antiTetrabonacciDFAO.output
        (antiTetrabonacciDFAO.eval (((Nat.digits 4 n).map (Fin.ofNat 4)).reverse)) : ℤ) =
      (antiRecSeq ![1, 1, 1, 1] n : ℤ) - 17 * n - 8 := by
  have hfp :
      antiTetrabonacciDFAO.output
          (antiTetrabonacciDFAO.eval (((Nat.digits 4 n).map (Fin.ofNat 4)).reverse)) =
        ((antibonacciMorphism 4 (by decide)).fixedPoint (antibonacciInit 4 (by decide)) n).1 := by
    refine dfao_eval_eq_fixedPoint (by decide) antiTetrabonacciDFAO fin4ToAlpha
      (AntibonacciAlphabet.ext rfl) (fun s d ↦ ?_) (fun s ↦ ?_) n
    · apply AntibonacciAlphabet.ext
      rw [antibonacciMorphism_four_block]
      fin_cases s <;> fin_cases d <;> rfl
    · fin_cases s <;> rfl
  rw [hfp, ← antiBonacciVec_four]
  have hn := antibonacci_eq_fixedPoint 4 (by decide) n
  have hle : 4 / 2 ≤ (4 + 1).choose 2 := div_two_le_choose_two 4
  have h4 : (4 + 1).choose 2 - 4 / 2 = 8 := by decide
  rw [Nat.add_sub_assoc hle, h4] at hn
  omega

/-- For `k = 5`, `antibonacciMorphism 5` matches the caption rule of `a11111.png`:
`x ↦ 2, 1, (3 - x) % 5, 4, 3` except `4 ↦ 2, 1, 0, 3, 3`. -/
theorem antibonacciMorphism_five_block (x : AntibonacciAlphabet 5) (d : Fin 5) :
    ((antibonacciMorphism 5 (by decide)).block x d).1 =
      if x.1 = 4 then ![2, 1, 0, 3, 3] d else ![2, 1, (3 - x.1) % 5, 4, 3] d := by
  have hx : x.1 < 5 := antibonacciAlphabet_odd_prop (by decide : ¬ Even 5) x
  have h5 : ¬ Even 5 := by decide
  by_cases hx4 : x.1 = 4
  · have hxgt : 5 / 2 < x.1 := by omega
    simp only [hx4, ↓reduceIte]
    fin_cases d
    · exact antibonacciMorphism_block_odd_gt_le (by decide) h5 x hxgt (by decide)
    · exact antibonacciMorphism_block_odd_gt_le (by decide) h5 x hxgt (by decide)
    · exact antibonacciMorphism_block_odd_gt_le (by decide) h5 x hxgt (by decide)
    · rw [antibonacciMorphism_block_odd_gt_eq (by decide) h5 x hxgt rfl, hx4]; rfl
    · exact antibonacciMorphism_block_odd_gt_gt (by decide) h5 x hxgt (by decide)
  · simp only [hx4, ↓reduceIte]
    rcases le_or_gt x.1 2 with hxle | hxgt
    · fin_cases d
      · exact antibonacciMorphism_block_odd_le_lt (by decide) h5 x hxle (by decide)
      · exact antibonacciMorphism_block_odd_le_lt (by decide) h5 x hxle (by decide)
      · rw [antibonacciMorphism_block_odd_le_eq (by decide) h5 x hxle rfl]
        change 5 / 2 + 1 - x.1 = (3 - x.1) % 5
        omega
      · exact antibonacciMorphism_block_odd_le_gt (by decide) h5 x hxle (by decide)
      · exact antibonacciMorphism_block_odd_le_gt (by decide) h5 x hxle (by decide)
    · have hx3 : x.1 = 3 := by omega
      have hxgt' : 5 / 2 < x.1 := by omega
      fin_cases d
      · exact antibonacciMorphism_block_odd_gt_le (by decide) h5 x hxgt' (by decide)
      · exact antibonacciMorphism_block_odd_gt_le (by decide) h5 x hxgt' (by decide)
      · rw [antibonacciMorphism_block_odd_gt_le (by decide) h5 x hxgt' (by decide), hx3]; rfl
      · rw [antibonacciMorphism_block_odd_gt_eq (by decide) h5 x hxgt' rfl, hx3]; rfl
      · exact antibonacciMorphism_block_odd_gt_gt (by decide) h5 x hxgt' (by decide)

/-- The 5-DFAO from `a11111.png` (`a/2, b/1, c/3, d/4, e/0`), encoded on `Fin 5` with
`0 = a, 1 = b, 2 = c, 3 = d, 4 = e`. -/
def antiPentabonacciDFAO : TauCeti.DFAO (Fin 5) (Fin 5) ℕ where
  step
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => 1
    | 0, 3 => 3
    | 0, 4 => 2
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 0
    | 1, 3 => 3
    | 1, 4 => 2
    | 2, 0 => 0
    | 2, 1 => 1
    | 2, 2 => 4
    | 2, 3 => 3
    | 2, 4 => 2
    | 3, 0 => 0
    | 3, 1 => 1
    | 3, 2 => 4
    | 3, 3 => 2
    | 3, 4 => 2
    | 4, 0 => 0
    | 4, 1 => 1
    | 4, 2 => 2
    | 4, 3 => 3
    | 4, 4 => 2
  start := 0
  output
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 0

private def fin5ToAlpha : Fin 5 → AntibonacciAlphabet 5
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨4, by decide⟩
  | 4 => ⟨0, by decide⟩

/-- `antiPentabonacciDFAO` computes `antiRecSeq ![1, 1, 1, 1, 1] n - 26 * n - 13` for every
`n : ℕ`. -/
theorem antiPentabonacciDFAO_eq_diff (n : ℕ) :
    (antiPentabonacciDFAO.output
        (antiPentabonacciDFAO.eval (((Nat.digits 5 n).map (Fin.ofNat 5)).reverse)) : ℤ) =
      (antiRecSeq ![1, 1, 1, 1, 1] n : ℤ) - 26 * n - 13 := by
  have hfp :
      antiPentabonacciDFAO.output
          (antiPentabonacciDFAO.eval (((Nat.digits 5 n).map (Fin.ofNat 5)).reverse)) =
        ((antibonacciMorphism 5 (by decide)).fixedPoint (antibonacciInit 5 (by decide)) n).1 := by
    refine dfao_eval_eq_fixedPoint (by decide) antiPentabonacciDFAO fin5ToAlpha
      (AntibonacciAlphabet.ext rfl) (fun s d ↦ ?_) (fun s ↦ ?_) n
    · apply AntibonacciAlphabet.ext
      rw [antibonacciMorphism_five_block]
      fin_cases s <;> fin_cases d <;> rfl
    · fin_cases s <;> rfl
  rw [hfp, ← antiBonacciVec_five]
  have hn := antibonacci_eq_fixedPoint 5 (by decide) n
  have hle : 5 / 2 ≤ (5 + 1).choose 2 := div_two_le_choose_two 5
  have h5 : (5 + 1).choose 2 - 5 / 2 = 13 := by decide
  rw [Nat.add_sub_assoc hle, h5] at hn
  omega

end ConcreteFigures

end Papers.arxiv_2506_13337
