module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siqiong Yao, Akira Toyohara, "The length of
   the repeating decimal", arXiv:2507.01295v1, https://arxiv.org/abs/2507.01295v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Rat.RadixExpansion
public import PaperLib.NumberTheory.ArtinPrimitiveRoot.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2507_01295.CompositeNumbers
public import Papers.arxiv_2507_01295.PrimePowers

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Worked Examples, Open Problems, and Errata Counterexamples

Formalizes Section 4 worked numerical calculations, Section 5.2 open-problem predicates and
witnesses, and compiling Lean 4 counterexamples for the boundary discrepancies in Siqiong Yao
and Akira Toyohara, *"The length of the repeating decimal"* (`arXiv:2507.01295v1`), proved in
standard Lean axioms:

1. **Section 4.1 (Primes)**: concrete evaluations of $l_p$, $l_p \mid p - 1$, and $c_p$ for
   $p = 7, 11, 13$.
2. **Section 4.2 (Prime powers)**: evaluations of $v_p(c_p)$ and $l_{p^n}$ for $7^2 = 49$,
   $3^3 = 27$, and $5^3 = 125$ via `unitRepeatingDecimalLen_prime_pow_eq` (Theorem 2.1) and the
   terminating power rule, plus the non-vacuity witness $7 \nmid c_{7^1}$.
3. **Section 4.3 (Composite numbers)**: evaluations of $l_{42} = 6$, $l_{90} = 1$, and
   $l_{2310} = 6$ via `theorem_2_2_fin` (Theorem 2.2).
4. **Section 5.2 (Open problems and witnesses)**: divisor equivalence
   $l_p \mid d \iff 10^d \equiv 1 \pmod p$, full-reptend primes `IsFullReptendPrime` (excluding
   terminating primes $p = 2, 5$), equivalence with Artin's primitive root predicate
   `Int.IsArtinPrimitiveRoot 10`, witnesses $7, 2, 3, 5, 11$, and base-$10$ Wieferich exponents
   `baseTenWieferichExponent` with congruence characterization
   $r \le m_p \iff 10^{p-1} \equiv 1 \pmod{p^{r+1}}$ and witnesses $p = 7, 3, 487$.
5. **Source discrepancy counterexamples**: compiling counterexamples at $p = 2, 5, 6$ and
   $p^n = 7^2, 7^1$ for the unguarded statements of Equation `(\ref{eq:minA_p})`,
   Lemma `\ref{lemma:l_p|p-1}`(1), Theorem `\ref{thm:2.1}` (both repetend-factorization and
   piecewise-formula forms), and Lemma `\ref{lemma:l_p^n=l_pp^m}`.

## Main declarations

* Section 4.1: `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_seven_eq`,
  `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_seven_dvd_sub_one`,
  `Papers.arxiv_2507_01295.unitRepetend_seven_eq`,
  `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_eleven_eq`,
  `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_eleven_dvd_sub_one`,
  `Papers.arxiv_2507_01295.unitRepetend_eleven_eq`,
  `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_thirteen_eq`,
  `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_thirteen_dvd_sub_one`,
  `Papers.arxiv_2507_01295.unitRepetend_thirteen_eq`.
* Section 4.2: `Papers.arxiv_2507_01295.padicValNat_seven_unitRepetend`,
  `Papers.arxiv_2507_01295.not_dvd_unitRepetend_seven`,
  `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_fortyNine_eq`,
  `Papers.arxiv_2507_01295.unitRepetend_three_eq`,
  `Papers.arxiv_2507_01295.padicValNat_three_unitRepetend`,
  `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_twentySeven_eq`,
  `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_oneHundredTwentyFive_eq`.
* Section 4.3: `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_fortyTwo_via_thm`,
  `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_ninety_via_thm`,
  `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_twoThousandThreeHundredTen_via_thm`.
* Section 5.2: `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_dvd_divisor_iff`,
  `Papers.arxiv_2507_01295.IsFullReptendPrime`,
  `Papers.arxiv_2507_01295.isFullReptendPrime_iff_orderOf`,
  `Papers.arxiv_2507_01295.InfinitelyManyFullReptendPrimes`,
  `Papers.arxiv_2507_01295.infinitelyManyFullReptendPrimes_iff_isArtinPrimitiveRoot`,
  `Papers.arxiv_2507_01295.not_isFullReptendPrime_two`,
  `Papers.arxiv_2507_01295.not_isFullReptendPrime_five`,
  `Papers.arxiv_2507_01295.baseTenWieferichExponent`,
  `Papers.arxiv_2507_01295.le_baseTenWieferichExponent_iff_pow_sub_one_modEq`,
  `Papers.arxiv_2507_01295.baseTenWieferichExponent_pos_iff_pow_sub_one_modEq`,
  `Papers.arxiv_2507_01295.baseTenWieferichExponent_487`,
  `Papers.arxiv_2507_01295.InfinitelyManyPosBaseTenWieferichPrimes`,
  `Papers.arxiv_2507_01295.ExistsBaseTenWieferichExponentGeTwo`.
* Errata counterexamples: `Papers.arxiv_2507_01295.erratum_lemma_2_1_part1_counterexample_two`,
  `Papers.arxiv_2507_01295.erratum_lemma_2_1_part1_counterexample_five`,
  `Papers.arxiv_2507_01295.erratum_eq_minA_counterexample_two`,
  `Papers.arxiv_2507_01295.erratum_eq_minA_counterexample_five`,
  `Papers.arxiv_2507_01295.erratum_eq_minA_counterexample_six`,
  `Papers.arxiv_2507_01295.erratum_thm_2_1_counterexample_two`,
  `Papers.arxiv_2507_01295.erratum_thm_2_1_counterexample_five`,
  `Papers.arxiv_2507_01295.erratum_thm_2_1_formula_counterexample_two`,
  `Papers.arxiv_2507_01295.erratum_thm_2_1_formula_counterexample_five`,
  `Papers.arxiv_2507_01295.erratum_lemma_3_2_counterexample_seven_sq`,
  `Papers.arxiv_2507_01295.erratum_lemma_3_2_counterexample_seven_one`.

## Source correspondence

From `LRD_adv.tex` (`arXiv:2507.01295v1`):
* Section 4.1 (`\subsection{Calculating Repeating Decimal Lengths for Prime Numbers}`, lines
  715–746): prime calculations for $p = 7, 11, 13$.
* Section 4.2 (`\subsection{Calculating Repeating Decimal Lengths for Prime Powers}`, lines
  748–779): prime-power calculations for $7^2, 3^3, 5^3$.
* Section 4.3 (`\subsection{Calculating Repeating Decimal Lengths for Composite Numbers}`, lines
  780–804): composite calculations for $42, 90, 2310$ via Theorem `\ref{thm:2.2}`.
* Section 5.2 (`\subsection{Open Problems}`, lines 870–929): divisor characterization
  (`unitRepeatingDecimalLen_dvd_divisor_iff`), full-reptend prime definitions, Artin primitive-root
  equivalence (`IsFullReptendPrime`, `isFullReptendPrime_iff_orderOf`,
  `InfinitelyManyFullReptendPrimes`, `infinitelyManyFullReptendPrimes_iff_isArtinPrimitiveRoot`),
  and base-$10$ Wieferich exponent characterization, open-problem predicates, and $p = 487$ witness
  (`baseTenWieferichExponent`, `le_baseTenWieferichExponent_iff_pow_sub_one_modEq`,
  `baseTenWieferichExponent_pos_iff_pow_sub_one_modEq`, `baseTenWieferichExponent_487`,
  `InfinitelyManyPosBaseTenWieferichPrimes`, `ExistsBaseTenWieferichExponentGeTwo`, line 915).

## Formalization Notes

* Equation `(\ref{eq:minA_p})` and Lemma `\ref{lemma:l_p|p-1}`(1) omit $\gcd(p, 10) = 1$ (in
  particular $p \neq 2, 5$): disproved at $p = 2, 5, 6$ by
  `erratum_lemma_2_1_part1_counterexample_two`, `erratum_lemma_2_1_part1_counterexample_five`,
  `erratum_eq_minA_counterexample_two`, `erratum_eq_minA_counterexample_five`, and
  `erratum_eq_minA_counterexample_six`.
* Theorem `\ref{thm:2.1}` omits $p \neq 2, 5$: disproved at $p = 2, 5$ in both factorization and
  piecewise-formula forms by `erratum_thm_2_1_counterexample_two`,
  `erratum_thm_2_1_counterexample_five`, `erratum_thm_2_1_formula_counterexample_two`, and
  `erratum_thm_2_1_formula_counterexample_five`.
* Lemma `\ref{lemma:l_p^n=l_pp^m}` writes $0 \le m < n - 1$ instead of $0 \le m \le n - 1$:
  disproved at $(p, n) = (7, 2)$ and $(7, 1)$ by `erratum_lemma_3_2_counterexample_seven_sq` and
  `erratum_lemma_3_2_counterexample_seven_one`.
-/

public section

namespace Papers.arxiv_2507_01295

private lemma unitRepetend_eq_of_len {p L : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime p 10)
    (hlen : unitRepeatingDecimalLen p = L) :
    unitRepetend p = (10 ^ L - 1) / p := by
  rw [unitRepetend_eq_pow_sub_one_div hp hcop, hlen]

private lemma lcm_fin3 (g : Fin 3 → ℕ) :
    (Finset.univ : Finset (Fin 3)).lcm g = Nat.lcm (g 0) (Nat.lcm (g 1) (g 2)) := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  simp [huniv]
  rfl

private lemma lcm_fin5 (g : Fin 5 → ℕ) :
    (Finset.univ : Finset (Fin 5)).lcm g =
      Nat.lcm (g 0) (Nat.lcm (g 1) (Nat.lcm (g 2) (Nat.lcm (g 3) (g 4)))) := by
  have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  simp [huniv]
  rfl

/-! ### Worked Prime Examples -/

/-- The repeating decimal period length of $1 / 7$ is $l_7 = 6$. -/
theorem unitRepeatingDecimalLen_seven_eq : unitRepeatingDecimalLen 7 = 6 :=
  unitRepeatingDecimalLen_seven

/-- For $p = 7$, the repeating decimal length $l_7 = 6$ divides $7 - 1 = 6$. -/
theorem unitRepeatingDecimalLen_seven_dvd_sub_one : unitRepeatingDecimalLen 7 ∣ 7 - 1 :=
  unitRepeatingDecimalLen_dvd_sub_one (by decide)

/-- The repeating decimal period (repetend) of $1 / 7$ is $c_7 = 142857$. -/
theorem unitRepetend_seven_eq : unitRepetend 7 = 142857 := by
  rw [unitRepetend_eq_of_len (by decide) (by decide) unitRepeatingDecimalLen_seven_eq]
  decide

/-- The repeating decimal period length of $1 / 11$ is $l_{11} = 2$. -/
theorem unitRepeatingDecimalLen_eleven_eq : unitRepeatingDecimalLen 11 = 2 :=
  unitRepeatingDecimalLen_eleven

/-- For $p = 11$, the repeating decimal length $l_{11} = 2$ divides $11 - 1 = 10$. -/
theorem unitRepeatingDecimalLen_eleven_dvd_sub_one : unitRepeatingDecimalLen 11 ∣ 11 - 1 :=
  unitRepeatingDecimalLen_dvd_sub_one (by decide)

/-- The repeating decimal period (repetend) of $1 / 11$ is $c_{11} = 9$. -/
theorem unitRepetend_eleven_eq : unitRepetend 11 = 9 := by
  rw [unitRepetend_eq_of_len (by decide) (by decide) unitRepeatingDecimalLen_eleven_eq]
  decide

/-- The repeating decimal period length of $1 / 13$ is $l_{13} = 6$. -/
theorem unitRepeatingDecimalLen_thirteen_eq : unitRepeatingDecimalLen 13 = 6 := by
  rw [unitRepeatingDecimalLen_eq_orderOf (by decide) (by decide), orderOf_eq_iff (by decide)]
  decide

/-- For $p = 13$, the repeating decimal length $l_{13} = 6$ divides $13 - 1 = 12$. -/
theorem unitRepeatingDecimalLen_thirteen_dvd_sub_one : unitRepeatingDecimalLen 13 ∣ 13 - 1 :=
  unitRepeatingDecimalLen_dvd_sub_one (by decide)

/-- The repeating decimal period (repetend) of $1 / 13$ is $c_{13} = 76923$. -/
theorem unitRepetend_thirteen_eq : unitRepetend 13 = 76923 := by
  rw [unitRepetend_eq_of_len (by decide) (by decide) unitRepeatingDecimalLen_thirteen_eq]
  decide

/-! ### Worked Prime-Power Examples -/

/-- The $7$-adic valuation of $c_7 = 142857$ is $v_7(c_7) = 0$. -/
theorem padicValNat_seven_unitRepetend : padicValNat 7 (unitRepetend 7) = 0 := by
  rw [unitRepetend_seven_eq, Nat.padicValNat_def]
  exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)

/-- Non-vacuity witness for `not_dvd_unitRepetend_prime_pow_succ`: $7 \nmid c_{7^1} = 142857$. -/
theorem not_dvd_unitRepetend_seven : ¬ 7 ∣ unitRepetend (7 ^ 1) := by
  rw [pow_one, unitRepetend_seven_eq]
  decide

/-- The repeating decimal length of $1 / 7^2 = 1 / 49$ is $l_{7^2} = 7^1 \cdot 6 = 42$. -/
theorem unitRepeatingDecimalLen_fortyNine_eq : unitRepeatingDecimalLen (7 ^ 2) = 42 := by
  rw [unitRepeatingDecimalLen_prime_pow_eq (by decide) (by decide) (by decide) (by decide),
    padicValNat_seven_unitRepetend, unitRepeatingDecimalLen_seven_eq]
  decide

/-- The repeating decimal period (repetend) of $1 / 3$ is $c_3 = 3$. -/
theorem unitRepetend_three_eq : unitRepetend 3 = 3 := by
  rw [unitRepetend_eq_of_len (by decide) (by decide) unitRepeatingDecimalLen_three]
  decide

/-- The $3$-adic valuation of $c_3 = 3$ is $v_3(c_3) = 1$. -/
theorem padicValNat_three_unitRepetend : padicValNat 3 (unitRepetend 3) = 1 := by
  rw [unitRepetend_three_eq, Nat.padicValNat_def]
  exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)

/-- The repeating decimal length of $1 / 3^3 = 1 / 27$ is $l_{3^3} = 3^1 \cdot 1 = 3$. -/
theorem unitRepeatingDecimalLen_twentySeven_eq : unitRepeatingDecimalLen (3 ^ 3) = 3 := by
  rw [unitRepeatingDecimalLen_prime_pow_eq (by decide) (by decide) (by decide) (by decide),
    padicValNat_three_unitRepetend, unitRepeatingDecimalLen_three]
  decide

/-- Because $1 / 5^3 = 1 / 125$ terminates in base $10$, its repeating decimal length is
$l_{5^3} = 1$. -/
theorem unitRepeatingDecimalLen_oneHundredTwentyFive_eq : unitRepeatingDecimalLen (5 ^ 3) = 1 :=
  unitRepeatingDecimalLen_five_pow 3

/-! ### Worked Composite Examples -/

/-- Composite period evaluation $l_{42} = \mathrm{lcm}(l_2, l_3, l_7) = \mathrm{lcm}(1, 1, 6) = 6$
via the indexed prime-power LCM formula. -/
theorem unitRepeatingDecimalLen_fortyTwo_via_thm : unitRepeatingDecimalLen 42 = 6 := by
  have h42 : (42 : ℕ) = ∏ k : Fin 3, ![2, 3, 7] k ^ ![1, 1, 1] k := by decide
  rw [h42, theorem_2_2_fin ![2, 3, 7] ![1, 1, 1] (by decide) (by decide), lcm_fin3]
  change Nat.lcm (unitRepeatingDecimalLen (2 ^ 1))
    (Nat.lcm (unitRepeatingDecimalLen (3 ^ 1)) (unitRepeatingDecimalLen (7 ^ 1))) = 6
  rw [unitRepeatingDecimalLen_two_pow 1, pow_one, pow_one,
    unitRepeatingDecimalLen_three, unitRepeatingDecimalLen_seven_eq]
  decide

/-- Composite period evaluation
$l_{90} = \mathrm{lcm}(l_2, l_{3^2}, l_5) = \mathrm{lcm}(1, 1, 1) = 1$ via the indexed prime-power
LCM formula. -/
theorem unitRepeatingDecimalLen_ninety_via_thm : unitRepeatingDecimalLen 90 = 1 := by
  have h90 : (90 : ℕ) = ∏ k : Fin 3, ![2, 3, 5] k ^ ![1, 2, 1] k := by decide
  rw [h90, theorem_2_2_fin ![2, 3, 5] ![1, 2, 1] (by decide) (by decide), lcm_fin3]
  change Nat.lcm (unitRepeatingDecimalLen (2 ^ 1))
    (Nat.lcm (unitRepeatingDecimalLen (3 ^ 2)) (unitRepeatingDecimalLen (5 ^ 1))) = 1
  rw [unitRepeatingDecimalLen_two_pow 1, show (3 ^ 2 : ℕ) = 9 by norm_num,
    unitRepeatingDecimalLen_nine, unitRepeatingDecimalLen_five_pow 1]
  decide

/-- Composite period evaluation
$l_{2310} = \mathrm{lcm}(l_2, l_3, l_5, l_7, l_{11}) = \mathrm{lcm}(1, 1, 1, 6, 2) = 6$ via the
indexed prime-power LCM formula. -/
theorem unitRepeatingDecimalLen_twoThousandThreeHundredTen_via_thm :
    unitRepeatingDecimalLen 2310 = 6 := by
  have h2310 : (2310 : ℕ) = ∏ k : Fin 5, ![2, 3, 5, 7, 11] k ^ ![1, 1, 1, 1, 1] k := by decide
  rw [h2310, theorem_2_2_fin ![2, 3, 5, 7, 11] ![1, 1, 1, 1, 1] (by decide) (by decide), lcm_fin5]
  change Nat.lcm (unitRepeatingDecimalLen (2 ^ 1))
    (Nat.lcm (unitRepeatingDecimalLen (3 ^ 1))
      (Nat.lcm (unitRepeatingDecimalLen (5 ^ 1))
        (Nat.lcm (unitRepeatingDecimalLen (7 ^ 1)) (unitRepeatingDecimalLen (11 ^ 1))))) = 6
  rw [unitRepeatingDecimalLen_two_pow 1, pow_one, unitRepeatingDecimalLen_three,
    unitRepeatingDecimalLen_five_pow 1, pow_one, unitRepeatingDecimalLen_seven_eq,
    pow_one, unitRepeatingDecimalLen_eleven_eq]
  decide

/-! ### Open Problems and Witnesses -/

/-- For every prime $p \notin \{2, 5\}$ and natural number $d$, $l_p$ divides $d$ if and only if
$10^d \equiv 1 \pmod p$. -/
theorem unitRepeatingDecimalLen_dvd_divisor_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp5 : p ≠ 5) (d : ℕ) :
    unitRepeatingDecimalLen p ∣ d ↔ 10 ^ d ≡ 1 [MOD p] :=
  unitRepeatingDecimalLen_dvd_iff_pow_modEq hp.pos (coprime_ten_of_prime hp hp2 hp5)

/-- A prime $p \notin \{2, 5\}$ is a full-reptend prime (or cyclic number prime) if the repeating
decimal length of $1 / p$ attains the maximal value $l_p = p - 1$. -/
def IsFullReptendPrime (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ unitRepeatingDecimalLen p = p - 1

/-- Definitional equation for `IsFullReptendPrime`. -/
lemma isFullReptendPrime_def (p : ℕ) :
    IsFullReptendPrime p = (p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ unitRepeatingDecimalLen p = p - 1) := by
  rfl

/-- Logical equivalence unfolding `IsFullReptendPrime`. -/
@[simp, grind =]
lemma isFullReptendPrime_iff {p : ℕ} :
    IsFullReptendPrime p ↔ p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ unitRepeatingDecimalLen p = p - 1 := by
  rfl

/-- A natural number $p$ is a full-reptend prime if and only if $p$ is prime and $10$ is a
primitive root modulo $p$. -/
theorem isFullReptendPrime_iff_orderOf {p : ℕ} :
    IsFullReptendPrime p ↔ p.Prime ∧ orderOf ((10 : ℤ) : ZMod p) = p - 1 := by
  rw [isFullReptendPrime_iff]
  constructor
  · rintro ⟨hp, hp2, hp5, hlen⟩
    refine ⟨hp, ?_⟩
    have hcop := coprime_ten_of_prime hp hp2 hp5
    simpa [unitRepeatingDecimalLen_eq_orderOf hp.pos hcop] using hlen
  · rintro ⟨hp, hord⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      have hpow : ((10 : ℤ) : ZMod 2) ^ (2 - 1) = 1 := by
        rw [← hord]
        exact pow_orderOf_eq_one _
      exact absurd hpow (by decide)
    have hp5 : p ≠ 5 := by
      rintro rfl
      have hpow : ((10 : ℤ) : ZMod 5) ^ (5 - 1) = 1 := by
        rw [← hord]
        exact pow_orderOf_eq_one _
      exact absurd hpow (by decide)
    have hcop := coprime_ten_of_prime hp hp2 hp5
    refine ⟨hp, hp2, hp5, ?_⟩
    rw [unitRepeatingDecimalLen_eq_orderOf hp.pos hcop]
    simpa using hord

/-- Open problem (Gauss's primitive root conjecture for base $10$): whether there exist infinitely
many full-reptend primes $p$ satisfying $l_p = p - 1$. -/
def InfinitelyManyFullReptendPrimes : Prop :=
  Set.Infinite { p : ℕ | IsFullReptendPrime p }

/-- Definitional equation for `InfinitelyManyFullReptendPrimes`. -/
lemma infinitelyManyFullReptendPrimes_def :
    InfinitelyManyFullReptendPrimes = Set.Infinite { p : ℕ | IsFullReptendPrime p } := by
  rfl

/-- Infinitely many full-reptend primes exist if and only if $10$ is an Artin primitive root. -/
theorem infinitelyManyFullReptendPrimes_iff_isArtinPrimitiveRoot :
    InfinitelyManyFullReptendPrimes ↔ Int.IsArtinPrimitiveRoot 10 := by
  rw [infinitelyManyFullReptendPrimes_def, Int.isArtinPrimitiveRoot_iff]
  simp only [isFullReptendPrime_iff_orderOf]

/-- Positive witness: $p = 7$ is a full-reptend prime since $l_7 = 6 = 7 - 1$. -/
theorem isFullReptendPrime_seven : IsFullReptendPrime 7 := by
  rw [isFullReptendPrime_iff, unitRepeatingDecimalLen_seven_eq]
  decide

/-- Negative witness: $p = 2$ is not a full-reptend prime since $1 / 2$ terminates. -/
theorem not_isFullReptendPrime_two : ¬ IsFullReptendPrime 2 := by
  rw [isFullReptendPrime_iff]
  decide

/-- Negative witness: $p = 3$ is not a full-reptend prime since $l_3 = 1 \neq 3 - 1$. -/
theorem not_isFullReptendPrime_three : ¬ IsFullReptendPrime 3 := by
  rw [isFullReptendPrime_iff, unitRepeatingDecimalLen_three]
  decide

/-- Negative witness: $p = 5$ is not a full-reptend prime since $1 / 5$ terminates. -/
theorem not_isFullReptendPrime_five : ¬ IsFullReptendPrime 5 := by
  rw [isFullReptendPrime_iff]
  decide

/-- Negative witness: $p = 11$ is not a full-reptend prime since $l_{11} = 2 \neq 11 - 1$. -/
theorem not_isFullReptendPrime_eleven : ¬ IsFullReptendPrime 11 := by
  rw [isFullReptendPrime_iff, unitRepeatingDecimalLen_eleven_eq]
  decide

/-- The base-$10$ Wieferich exponent $m_p = v_p(c_p)$ of $p$, defined as the $p$-adic valuation
of the unit repetend $c_p$. -/
noncomputable def baseTenWieferichExponent (p : ℕ) : ℕ :=
  padicValNat p (unitRepetend p)

/-- Definitional equation for `baseTenWieferichExponent`. -/
lemma baseTenWieferichExponent_def (p : ℕ) :
    baseTenWieferichExponent p = padicValNat p (unitRepetend p) := by
  rfl

/-- Congruence characterization of the base-$10$ Wieferich exponent: for every prime
$p \notin \{2, 5\}$ and $r \in \mathbb{N}$, $r \le m_p$ if and only if
$10^{p - 1} \equiv 1 \pmod{p^{r + 1}}$. -/
theorem le_baseTenWieferichExponent_iff_pow_sub_one_modEq {p r : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    r ≤ baseTenWieferichExponent p ↔ 10 ^ (p - 1) ≡ 1 [MOD p ^ (r + 1)] := by
  have hcop : Nat.Coprime p 10 := coprime_ten_of_prime hp hp2 hp5
  have hc_pos : 0 < unitRepetend p := unitRepetend_pos hp.two_le hcop
  set m := baseTenWieferichExponent p with hm_def
  set k := (unitRepetend p).divMaxPow p
  have hk_eq : unitRepetend p = p ^ m * k := by
    rw [hm_def, baseTenWieferichExponent_def, mul_comm]
    exact (Nat.divMaxPow_mul_pow_padicValNat p (unitRepetend p)).symm
  have hp_ndvd_k : ¬ p ∣ k := Nat.not_dvd_divMaxPow hp.one_lt hc_pos.ne'
  have hpowL : 10 ^ unitRepeatingDecimalLen p = p ^ (m + 1) * k + 1 := by
    rw [pow_unitRepeatingDecimalLen_eq hp.two_le hcop, hk_eq, pow_succ']
    ring
  obtain ⟨d, hd_eq⟩ := unitRepeatingDecimalLen_dvd_sub_one hp
  have hp_gt1 : 1 < p := hp.one_lt
  have hd_pos : 0 < d := by
    by_contra hd0
    have hdz : d = 0 := Nat.eq_zero_of_not_pos hd0
    rw [hdz, mul_zero] at hd_eq
    omega
  have hp_ndvd_d : ¬ p ∣ d := by
    intro hpd
    have hpp1 : p ∣ p - 1 := hd_eq ▸ dvd_mul_of_dvd_right hpd _
    have hle : p ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp_gt1) hpp1
    omega
  obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  rw [Nat.succ_eq_add_one] at hd'
  subst hd'
  have hpow_expand : 10 ^ (p - 1) =
      (∑ j ∈ Finset.range d', (p ^ (m + 1) * k) ^ (j + 2) * (d' + 1).choose (j + 2)) +
        p ^ (m + 1) * k * (d' + 1) + 1 := by
    rw [hd_eq, pow_mul, hpowL, add_pow]
    simp only [one_pow, mul_one, Nat.cast_id]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.zero_add, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
      mul_one, Nat.add_assoc]
  set S := ∑ j ∈ Finset.range d', (p ^ (m + 1) * k) ^ (j + 2) * (d' + 1).choose (j + 2)
  have hpm2_dvd_S : p ^ (m + 2) ∣ S := by
    refine Finset.dvd_sum fun j _ ↦ ?_
    rw [mul_pow, ← pow_mul]
    have hexp : m + 2 ≤ (m + 1) * (j + 2) := by nlinarith
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hexp) _) _
  obtain ⟨Q, hQ⟩ := hpm2_dvd_S
  have hsub_eq : 10 ^ (p - 1) - 1 = p ^ (m + 1) * (p * Q + k * (d' + 1)) := by
    rw [hpow_expand, Nat.add_sub_cancel, hQ, pow_succ]
    ring
  have hp_ndvd_fac : ¬ p ∣ p * Q + k * (d' + 1) := by
    rw [Nat.dvd_add_right (dvd_mul_right p Q), hp.dvd_mul]
    push Not
    exact ⟨hp_ndvd_k, hp_ndvd_d⟩
  have hmod_iff : 10 ^ (p - 1) ≡ 1 [MOD p ^ (r + 1)] ↔ p ^ (r + 1) ∣ 10 ^ (p - 1) - 1 := by
    rw [Nat.ModEq.comm]
    exact Nat.modEq_iff_dvd' (Nat.one_le_pow (p - 1) 10 (by decide))
  rw [hmod_iff, hsub_eq]
  constructor
  · intro hrm
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (Nat.succ_le_succ hrm)) _
  · intro hdvd
    by_contra hlt
    push Not at hlt
    have hpm2_dvd : p ^ (m + 2) ∣ p ^ (m + 1) * (p * Q + k * (d' + 1)) :=
      dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
    rw [pow_succ] at hpm2_dvd
    exact hp_ndvd_fac ((mul_dvd_mul_iff_left (pow_ne_zero (m + 1) hp.ne_zero)).mp hpm2_dvd)

/-- For every prime $p \notin \{2, 5\}$, the base-$10$ Wieferich exponent is positive ($m_p > 0$)
if and only if $p$ is a base-$10$ Wieferich prime ($10^{p - 1} \equiv 1 \pmod{p^2}$). -/
theorem baseTenWieferichExponent_pos_iff_pow_sub_one_modEq {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    0 < baseTenWieferichExponent p ↔ 10 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  simpa [Nat.succ_le_iff] using
    le_baseTenWieferichExponent_iff_pow_sub_one_modEq (r := 1) hp hp2 hp5

/-- Open problem: whether there exist infinitely many primes $p \notin \{2, 5\}$ with positive
base-$10$ Wieferich exponent $m_p > 0$. -/
def InfinitelyManyPosBaseTenWieferichPrimes : Prop :=
  Set.Infinite { p : ℕ | p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ 0 < baseTenWieferichExponent p }

/-- Definitional equation for `InfinitelyManyPosBaseTenWieferichPrimes`. -/
lemma infinitelyManyPosBaseTenWieferichPrimes_def :
    InfinitelyManyPosBaseTenWieferichPrimes =
      Set.Infinite { p : ℕ | p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ 0 < baseTenWieferichExponent p } := by
  rfl

/-- Open problem: whether there exists any prime $p \notin \{2, 5\}$ with base-$10$ Wieferich
exponent $m_p \ge 2$. -/
def ExistsBaseTenWieferichExponentGeTwo : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ 2 ≤ baseTenWieferichExponent p

/-- Definitional equation for `ExistsBaseTenWieferichExponentGeTwo`. -/
lemma existsBaseTenWieferichExponentGeTwo_def :
    ExistsBaseTenWieferichExponentGeTwo =
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ 2 ≤ baseTenWieferichExponent p := by
  rfl

/-- Witness: at $p = 7$, the base-$10$ Wieferich exponent is $m_7 = v_7(c_7) = 0$. -/
theorem baseTenWieferichExponent_seven : baseTenWieferichExponent 7 = 0 := by
  rw [baseTenWieferichExponent_def, padicValNat_seven_unitRepetend]

/-- Witness: at $p = 3$, the base-$10$ Wieferich exponent is $m_3 = v_3(c_3) = 1$. -/
theorem baseTenWieferichExponent_three : baseTenWieferichExponent 3 = 1 := by
  rw [baseTenWieferichExponent_def, padicValNat_three_unitRepetend]

/-- Witness: at the base-$10$ Wieferich prime $p = 487$, $m_{487} = v_{487}(c_{487}) = 1$. -/
theorem baseTenWieferichExponent_487 : baseTenWieferichExponent 487 = 1 := by
  have h487 : Nat.Prime 487 := by norm_num
  have hge1 : 1 ≤ baseTenWieferichExponent 487 := by
    rw [le_baseTenWieferichExponent_iff_pow_sub_one_modEq h487 (by decide) (by decide),
      Nat.ModEq, show (487 - 1 : ℕ) = 243 * 2 by norm_num, pow_mul, Nat.pow_mod]
    norm_num
  have hnotge2 : ¬ 2 ≤ baseTenWieferichExponent 487 := by
    rw [le_baseTenWieferichExponent_iff_pow_sub_one_modEq h487 (by decide) (by decide),
      Nat.ModEq, show (487 - 1 : ℕ) = 243 * 2 by norm_num, pow_mul, Nat.pow_mod]
    norm_num
  omega

/-! ### Source Discrepancy Counterexamples -/

/-- Counterexample at $p = 2$: $2$ is prime, yet $2 - 1 = 1 \notin A_2$ since $A_2 = \emptyset$. -/
theorem erratum_lemma_2_1_part1_counterexample_two :
    Nat.Prime 2 ∧ ¬ (2 - 1 ∈ modTenOrderSet 2) := by
  refine ⟨Nat.prime_two, ?_⟩
  rw [modTenOrderSet_two]
  exact Set.notMem_empty (2 - 1)

/-- Counterexample at $p = 5$: $5$ is prime, yet $5 - 1 = 4 \notin A_5$ since $A_5 = \emptyset$. -/
theorem erratum_lemma_2_1_part1_counterexample_five :
    Nat.Prime 5 ∧ ¬ (5 - 1 ∈ modTenOrderSet 5) := by
  refine ⟨by decide, ?_⟩
  rw [modTenOrderSet_five]
  exact Set.notMem_empty (5 - 1)

/-- Counterexample at $p = 2$: $2$ is prime, yet $l_2 = 1 \neq 0 = \min A_2$ (with
$A_2 = \emptyset$). -/
theorem erratum_eq_minA_counterexample_two :
    Nat.Prime 2 ∧ unitRepeatingDecimalLen 2 ≠ sInf (modTenOrderSet 2) := by
  refine ⟨Nat.prime_two, ?_⟩
  have hlen : unitRepeatingDecimalLen 2 = 1 := by simpa using unitRepeatingDecimalLen_two_pow 1
  rw [hlen, modTenOrderSet_two, Nat.sInf_empty]
  decide

/-- Counterexample at $p = 5$: $5$ is prime, yet $l_5 = 1 \neq 0 = \min A_5$ (with
$A_5 = \emptyset$). -/
theorem erratum_eq_minA_counterexample_five :
    Nat.Prime 5 ∧ unitRepeatingDecimalLen 5 ≠ sInf (modTenOrderSet 5) := by
  refine ⟨by decide, ?_⟩
  have hlen : unitRepeatingDecimalLen 5 = 1 := by simpa using unitRepeatingDecimalLen_five_pow 1
  rw [hlen, modTenOrderSet_five, Nat.sInf_empty]
  decide

/-- Counterexample at composite $p = 6$: $1 / 6 = 0.1\overline{6}$ is non-terminating with
$l_6 = 1$, yet $A_6 = \emptyset$ so $l_6 \neq \min A_6$. -/
theorem erratum_eq_minA_counterexample_six :
    ¬ Rat.IsTerminatingRadix 10 (1 / 6 : ℚ) ∧
      unitRepeatingDecimalLen 6 = 1 ∧
      unitRepeatingDecimalLen 6 ≠ sInf (modTenOrderSet 6) := by
  have hlen6 : unitRepeatingDecimalLen 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num,
      unitRepeatingDecimalLen_mul_of_coprime (by decide) (by decide) (by decide),
      show (2 : ℕ) = 2 ^ 1 by norm_num, unitRepeatingDecimalLen_two_pow 1,
      unitRepeatingDecimalLen_three]
    decide
  refine ⟨?_, hlen6, ?_⟩
  · rw [Rat.isTerminatingRadix_iff_radixCoprimePart_eq_one (by decide)]
    have hden : (1 / 6 : ℚ).den = 6 := by norm_num
    rw [hden, show (6 : ℕ) = 2 * 3 by norm_num, Rat.radixCoprimePart_mul]
    have hcop3 : Rat.radixCoprimePart 10 3 = 3 :=
      Rat.radixCoprimePart_eq_self_of_coprime (by decide)
    have hpos2 : 0 < Rat.radixCoprimePart 10 2 := Rat.radixCoprimePart_pos (by decide)
    rw [hcop3]
    omega
  · rw [hlen6, modTenOrderSet_eq_empty_of_not_coprime (by decide), Nat.sInf_empty]
    decide

/-- Counterexample at $p = 2$: $2$ is prime with $2 \le 2$, yet $c_2 = 0$ admits no representation
$c_2 = 2^m \cdot k$ with $2 \nmid k$. -/
theorem erratum_thm_2_1_counterexample_two :
    Nat.Prime 2 ∧ 2 ≤ 2 ∧ ¬ ∃ m k : ℕ, unitRepetend 2 = 2 ^ m * k ∧ ¬ 2 ∣ k := by
  refine ⟨Nat.prime_two, le_rfl, ?_⟩
  have hrep : unitRepetend 2 = 0 := by simpa using unitRepetend_two_pow 1
  rintro ⟨m, k, hmk, hk⟩
  rw [hrep] at hmk
  rcases mul_eq_zero.mp hmk.symm with hm | rfl
  · exact absurd hm (pow_ne_zero m (by decide))
  · exact hk (dvd_zero 2)

/-- Counterexample at $p = 5$: $5$ is prime with $2 \le 5$, yet $c_5 = 0$ admits no representation
$c_5 = 5^m \cdot k$ with $5 \nmid k$. -/
theorem erratum_thm_2_1_counterexample_five :
    Nat.Prime 5 ∧ 2 ≤ 5 ∧ ¬ ∃ m k : ℕ, unitRepetend 5 = 5 ^ m * k ∧ ¬ 5 ∣ k := by
  refine ⟨by decide, by decide, ?_⟩
  have hrep : unitRepetend 5 = 0 := by simpa using unitRepetend_five_pow 1
  rintro ⟨m, k, hmk, hk⟩
  rw [hrep] at hmk
  rcases mul_eq_zero.mp hmk.symm with hm | rfl
  · exact absurd hm (pow_ne_zero m (by decide))
  · exact hk (dvd_zero 5)

/-- Formula counterexample at $p = 2$: no $m \in \mathbb{N}$ makes the piecewise formula match
$l_{2^n} = 1$ for all $n \ge 1$. -/
theorem erratum_thm_2_1_formula_counterexample_two :
    ¬ ∃ m : ℕ, ∀ n : ℕ, 1 ≤ n →
      unitRepeatingDecimalLen (2 ^ n) =
        if n ≤ m + 1 then unitRepeatingDecimalLen 2
        else 2 ^ (n - (m + 1)) * unitRepeatingDecimalLen 2 := by
  rintro ⟨m, hm⟩
  have h := hm (m + 2) (by omega)
  have h2 : unitRepeatingDecimalLen 2 = 1 := by simpa using unitRepeatingDecimalLen_two_pow 1
  split_ifs at h with hle
  · omega
  · rw [unitRepeatingDecimalLen_two_pow, h2] at h
    have hsub : m + 2 - (m + 1) = 1 := by omega
    rw [hsub] at h
    norm_num at h

/-- Formula counterexample at $p = 5$: no $m \in \mathbb{N}$ makes the piecewise formula match
$l_{5^n} = 1$ for all $n \ge 1$. -/
theorem erratum_thm_2_1_formula_counterexample_five :
    ¬ ∃ m : ℕ, ∀ n : ℕ, 1 ≤ n →
      unitRepeatingDecimalLen (5 ^ n) =
        if n ≤ m + 1 then unitRepeatingDecimalLen 5
        else 5 ^ (n - (m + 1)) * unitRepeatingDecimalLen 5 := by
  rintro ⟨m, hm⟩
  have h := hm (m + 2) (by omega)
  have h5 : unitRepeatingDecimalLen 5 = 1 := by simpa using unitRepeatingDecimalLen_five_pow 1
  split_ifs at h with hle
  · omega
  · rw [unitRepeatingDecimalLen_five_pow, h5] at h
    have hsub : m + 2 - (m + 1) = 1 := by omega
    rw [hsub] at h
    norm_num at h

/-- Counterexample at $(p, n) = (7, 2)$: $l_{7^2} = 42 = 6 \cdot 7^1$ requires $m = 1 = 2 - 1$,
refuting the strict inequality $m < 2 - 1$. -/
theorem erratum_lemma_3_2_counterexample_seven_sq :
    Nat.Prime 7 ∧ 1 ≤ 2 ∧
      ¬ ∃ m : ℕ, m < 2 - 1 ∧
        unitRepeatingDecimalLen (7 ^ 2) = unitRepeatingDecimalLen 7 * 7 ^ m := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨m, hm_lt, hm_eq⟩
  have hm0 : m = 0 := by omega
  subst hm0
  rw [unitRepeatingDecimalLen_fortyNine_eq, unitRepeatingDecimalLen_seven_eq] at hm_eq
  exact absurd hm_eq (by decide)

/-- Counterexample at $(p, n) = (7, 1)$: no natural number $m$ satisfies the strict inequality
$m < 1 - 1$. -/
theorem erratum_lemma_3_2_counterexample_seven_one :
    Nat.Prime 7 ∧ 1 ≤ 1 ∧
      ¬ ∃ m : ℕ, m < 1 - 1 ∧
        unitRepeatingDecimalLen (7 ^ 1) = unitRepeatingDecimalLen 7 * 7 ^ m := by
  refine ⟨by decide, le_rfl, ?_⟩
  rintro ⟨m, hm_lt, _⟩
  omega

end Papers.arxiv_2507_01295

end
