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
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Repeating Decimal Definitions, Multiplicative Order, and Fermat Divisibility

Formalizes Section 2 definitions and preliminary results of Siqiong Yao and Akira Toyohara,
*"The length of the repeating decimal"* (`arXiv:2507.01295v1`):

1. **Repeating decimal cycle length and repetend**: `repeatingDecimalLen` ($l_{q/p}$),
   `unitRepeatingDecimalLen` ($l_p = l_{1/p}$), `modTenOrderSet`
   ($A_p = \{n \in \mathbb{N}_{\ge 1} \mid 10^n \equiv 1 \pmod p\}$), and `unitRepetend` ($c_p$).
2. **Reduced-fraction invariance and minimal-period characterization**: $l_{q/p} = l_p$ for
   coprime $q, p$, $l_p = \min A_p = \mathrm{ord}_p(10)$ for $\gcd(p, 10) = 1$ with $p > 0$,
   terminating behavior $l_{2^n} = l_{5^n} = 1$ and $c_{2^n} = c_{5^n} = 0$, and the exact unit
   repetend identity $1 / p = c_p / (10^{l_p} - 1)$ for $p \ge 2$ coprime to $10$.
3. **Fermat divisibility**: $p - 1 \in A_p$ for primes $p \neq 2, 5$ and
   $l_p \mid p - 1$ for every prime $p$.

## Main declarations

* `Papers.arxiv_2507_01295.repeatingDecimalLen`,
  `Papers.arxiv_2507_01295.unitRepeatingDecimalLen`,
  `Papers.arxiv_2507_01295.modTenOrderSet`,
  `Papers.arxiv_2507_01295.unitRepetend`.
* `Papers.arxiv_2507_01295.modTenOrderSet_eq_empty_of_not_coprime`,
  `Papers.arxiv_2507_01295.repeatingDecimalLen_eq_unitRepeatingDecimalLen`,
  `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_eq_sInf_modTenOrderSet`,
  `Papers.arxiv_2507_01295.one_div_eq_unitRepetend_div`,
  `Papers.arxiv_2507_01295.unitRepetend_eq_pow_sub_one_div`,
  `Papers.arxiv_2507_01295.mem_modTenOrderSet_sub_one`,
  `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_dvd_sub_one`.

## Source correspondence

From `LRD_adv.tex` (`arXiv:2507.01295v1`, Section 2):
* `\label{def:l_p}`: `repeatingDecimalLen`, `unitRepeatingDecimalLen`.
* `\label{def:A_p}`: `modTenOrderSet`.
* Equation `(2.1)`: `repeatingDecimalLen_eq_unitRepeatingDecimalLen`.
* `\label{eq:minA_p}`: `unitRepeatingDecimalLen_eq_sInf_modTenOrderSet` (for $p > 0$ with
  $\gcd(p, 10) = 1$, excluding denominators not coprime to $10$ where $A_p = \emptyset$).
* `\label{def:c_p}` and the unnumbered repetend identities (lines 209–216): `unitRepetend`,
  `one_div_eq_unitRepetend_div`, `unitRepetend_eq_pow_sub_one_div`.
* `\label{lemma:l_p|p-1}` (with Equations `(2.3)`–`(2.4)` in its proof):
  `mem_modTenOrderSet_sub_one` (with $p \neq 2, 5$ repaired), `pow_unitRepeatingDecimalLen_modEq`,
  and `unitRepeatingDecimalLen_dvd_sub_one` (unconditional for all primes $p$).

## Formalization Notes

* `\label{lemma:l_p|p-1}`(1) and `\label{eq:minA_p}` omit the hypothesis $p \neq 2, 5$: at $p = 2$
  and $p = 5$, $10^n \equiv 0 \not\equiv 1 \pmod p$ for all $n \ge 1$, so $A_2 = A_5 = \emptyset$
  and $p - 1 \notin A_p$; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2507_01295

/-! ### Core Definitions -/

/-- The repeating decimal cycle length $l_{q/p}$ of a rational fraction $q / p$
($q, p \in \mathbb{N}$), equal to the minimal repeating cycle length when $q / p$ is
non-terminating in base $10$ and $1$ when $q / p$ terminates in base $10$. -/
noncomputable def repeatingDecimalLen (q p : ℕ) : ℕ :=
  Rat.repeatingCycleLen 10 ((q : ℚ) / (p : ℚ))

/-- Definitional equation for `repeatingDecimalLen`. -/
lemma repeatingDecimalLen_def (q p : ℕ) :
    repeatingDecimalLen q p = Rat.repeatingCycleLen 10 ((q : ℚ) / (p : ℚ)) := by
  rfl

/-- The repeating decimal cycle length $l_p = l_{1/p}$ of the unit fraction $1 / p$. -/
noncomputable def unitRepeatingDecimalLen (p : ℕ) : ℕ :=
  repeatingDecimalLen 1 p

/-- Definitional equation for `unitRepeatingDecimalLen`. -/
lemma unitRepeatingDecimalLen_def (p : ℕ) :
    unitRepeatingDecimalLen p = repeatingDecimalLen 1 p := by
  rfl

/-- Unfolding `unitRepeatingDecimalLen p` directly to `Rat.repeatingCycleLen 10 (1 / (p : ℚ))`. -/
lemma unitRepeatingDecimalLen_eq_repeatingCycleLen (p : ℕ) :
    unitRepeatingDecimalLen p = Rat.repeatingCycleLen 10 (1 / (p : ℚ)) := by
  rw [unitRepeatingDecimalLen_def, repeatingDecimalLen_def, Nat.cast_one]

/-- For every $q, p \in \mathbb{N}$, `repeatingDecimalLen q p` is strictly positive. -/
theorem repeatingDecimalLen_pos (q p : ℕ) : 0 < repeatingDecimalLen q p :=
  Rat.repeatingCycleLen_pos (by decide) _

/-- For every $p \in \mathbb{N}$, `unitRepeatingDecimalLen p` is strictly positive. -/
theorem unitRepeatingDecimalLen_pos (p : ℕ) : 0 < unitRepeatingDecimalLen p :=
  repeatingDecimalLen_pos 1 p

/-- Whenever $q / p$ has a terminating decimal expansion, $l_{q/p} = 1$. -/
theorem repeatingDecimalLen_of_isTerminatingRadix {q p : ℕ}
    (hx : Rat.IsTerminatingRadix 10 ((q : ℚ) / (p : ℚ))) :
    repeatingDecimalLen q p = 1 :=
  Rat.repeatingCycleLen_of_isTerminatingRadix hx

/-- Whenever $1 / p$ has a terminating decimal expansion, $l_p = 1$. -/
theorem unitRepeatingDecimalLen_of_isTerminatingRadix {p : ℕ}
    (hx : Rat.IsTerminatingRadix 10 (1 / (p : ℚ))) :
    unitRepeatingDecimalLen p = 1 :=
  repeatingDecimalLen_of_isTerminatingRadix (by simpa using hx)

/-- The set $A_p = \{n \in \mathbb{N}_{\ge 1} \mid 10^n \equiv 1 \pmod p\}$ of positive integer
exponents $n \ge 1$ satisfying $10^n \equiv 1 \pmod p$. -/
def modTenOrderSet (p : ℕ) : Set ℕ :=
  { n : ℕ | 0 < n ∧ 10 ^ n ≡ 1 [MOD p] }

/-- Definitional equation for `modTenOrderSet`. -/
lemma modTenOrderSet_def (p : ℕ) :
    modTenOrderSet p = { n : ℕ | 0 < n ∧ 10 ^ n ≡ 1 [MOD p] } := by
  rfl

/-- Membership characterization for `modTenOrderSet`. -/
@[simp, grind =]
lemma mem_modTenOrderSet_iff {p n : ℕ} :
    n ∈ modTenOrderSet p ↔ 0 < n ∧ 10 ^ n ≡ 1 [MOD p] :=
  Iff.rfl

/-- Whenever $\gcd(p, 10) \neq 1$, the congruence set $A_p$ is empty. -/
theorem modTenOrderSet_eq_empty_of_not_coprime {p : ℕ} (hcop : ¬ Nat.Coprime p 10) :
    modTenOrderSet p = ∅ := by
  ext n
  simp only [mem_modTenOrderSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hn hmod
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hcop
  have hqp : q ∣ p := hqdvd.trans (Nat.gcd_dvd_left p 10)
  have hq10 : q ∣ 10 := hqdvd.trans (Nat.gcd_dvd_right p 10)
  have hqpow : q ∣ 10 ^ n := dvd_pow hq10 hn.ne'
  have hmodq : 10 ^ n ≡ 1 [MOD q] := hmod.of_dvd hqp
  rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hqpow, Nat.mod_eq_of_lt hq.one_lt] at hmodq
  exact Nat.zero_ne_one hmodq

/-- At $p = 2$, the congruence set $A_2$ is empty because $2 \mid 10^n$ for every $n \ge 1$. -/
theorem modTenOrderSet_two : modTenOrderSet 2 = ∅ :=
  modTenOrderSet_eq_empty_of_not_coprime (by decide)

/-- At $p = 5$, the congruence set $A_5$ is empty because $5 \mid 10^n$ for every $n \ge 1$. -/
theorem modTenOrderSet_five : modTenOrderSet 5 = ∅ :=
  modTenOrderSet_eq_empty_of_not_coprime (by decide)

/-- The repeating decimal period (repetend integer) $c_p$ of $1 / p$, equal to $0$ when $1 / p$
is a terminating decimal. -/
noncomputable def unitRepetend (p : ℕ) : ℕ :=
  Rat.repetend 10 (1 / (p : ℚ))

/-- Definitional equation for `unitRepetend`. -/
lemma unitRepetend_def (p : ℕ) :
    unitRepetend p = Rat.repetend 10 (1 / (p : ℚ)) := by
  rfl

/-- Whenever $1 / p$ is a terminating decimal, $c_p = 0$. -/
theorem unitRepetend_eq_zero_of_isTerminatingRadix {p : ℕ}
    (hx : Rat.IsTerminatingRadix 10 (1 / (p : ℚ))) :
    unitRepetend p = 0 :=
  Rat.repetend_eq_zero_of_isTerminatingRadix hx

/-! ### Multiplicative Order, Reduced Fractions, and Repetend Formulas -/

/-- For $p > 0$ with $\gcd(p, 10) = 1$, $l_p$ equals the multiplicative order of $10$ modulo $p$. -/
theorem unitRepeatingDecimalLen_eq_orderOf {p : ℕ} (hp : 0 < p) (hcop : Nat.Coprime p 10) :
    unitRepeatingDecimalLen p = orderOf (10 : ZMod p) := by
  rw [unitRepeatingDecimalLen_eq_repeatingCycleLen]
  exact Rat.repeatingCycleLen_one_div_of_coprime (by decide) hp hcop

/-- At $p = 1$, the decimal expansion of $1 / 1 = 1$ terminates with $l_1 = 1$. -/
@[simp, grind =]
theorem unitRepeatingDecimalLen_one : unitRepeatingDecimalLen 1 = 1 := by
  rw [unitRepeatingDecimalLen_eq_repeatingCycleLen]
  simpa using Rat.repeatingCycleLen_natCast 10 1

/-- For every $n \in \mathbb{N}$, $1 / 2^n$ terminates in base $10$, so $l_{2^n} = 1$. -/
@[simp, grind =]
theorem unitRepeatingDecimalLen_two_pow (n : ℕ) : unitRepeatingDecimalLen (2 ^ n) = 1 :=
  unitRepeatingDecimalLen_of_isTerminatingRadix
    (Rat.isTerminatingRadix_one_div_of_dvd_pow (by decide) (pow_dvd_pow_of_dvd (by decide) n))

/-- For every $n \in \mathbb{N}$, $1 / 5^n$ terminates in base $10$, so $l_{5^n} = 1$. -/
@[simp, grind =]
theorem unitRepeatingDecimalLen_five_pow (n : ℕ) : unitRepeatingDecimalLen (5 ^ n) = 1 :=
  unitRepeatingDecimalLen_of_isTerminatingRadix
    (Rat.isTerminatingRadix_one_div_of_dvd_pow (by decide) (pow_dvd_pow_of_dvd (by decide) n))

/-- For every $a, b \in \mathbb{N}$, $1 / (2^a 5^b)$ terminates in base $10$, so
$l_{2^a 5^b} = 1$. -/
theorem unitRepeatingDecimalLen_two_pow_mul_five_pow (a b : ℕ) :
    unitRepeatingDecimalLen (2 ^ a * 5 ^ b) = 1 := by
  refine unitRepeatingDecimalLen_of_isTerminatingRadix
    (Rat.isTerminatingRadix_one_div_of_dvd_pow (by decide) (N := a + b) ?_)
  rw [pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (by decide) a) (pow_dvd_pow_of_dvd (by decide) b)

/-- For every $n \in \mathbb{N}$, $1 / 2^n$ terminates in base $10$, so $c_{2^n} = 0$. -/
@[simp, grind =]
theorem unitRepetend_two_pow (n : ℕ) : unitRepetend (2 ^ n) = 0 :=
  unitRepetend_eq_zero_of_isTerminatingRadix
    (Rat.isTerminatingRadix_one_div_of_dvd_pow (by decide) (pow_dvd_pow_of_dvd (by decide) n))

/-- For every $n \in \mathbb{N}$, $1 / 5^n$ terminates in base $10$, so $c_{5^n} = 0$. -/
@[simp, grind =]
theorem unitRepetend_five_pow (n : ℕ) : unitRepetend (5 ^ n) = 0 :=
  unitRepetend_eq_zero_of_isTerminatingRadix
    (Rat.isTerminatingRadix_one_div_of_dvd_pow (by decide) (pow_dvd_pow_of_dvd (by decide) n))

/-- Equation `(2.1)`: when $q / p$ is an irreducible fraction ($\gcd(q, p) = 1$),
$l_{q/p} = l_p$. -/
theorem repeatingDecimalLen_eq_unitRepeatingDecimalLen {q p : ℕ} (hqp : Nat.Coprime q p) :
    repeatingDecimalLen q p = unitRepeatingDecimalLen p := by
  rcases eq_or_ne p 0 with rfl | hp
  · have hq : q = 1 := (Nat.coprime_zero_right q).mp hqp
    subst hq
    rfl
  · rw [repeatingDecimalLen_def, unitRepeatingDecimalLen_eq_repeatingCycleLen]
    exact Rat.repeatingCycleLen_div_eq_of_coprime (by decide) (Nat.pos_of_ne_zero hp) hqp

/-- Equation `(\ref{eq:minA_p})`: for every $p > 0$ with $\gcd(p, 10) = 1$, $l_p = \min A_p$. -/
theorem unitRepeatingDecimalLen_eq_sInf_modTenOrderSet {p : ℕ} (hp : 0 < p)
    (hcop : Nat.Coprime p 10) :
    unitRepeatingDecimalLen p = sInf (modTenOrderSet p) := by
  rw [unitRepeatingDecimalLen_eq_orderOf hp hcop]
  let u := ZMod.unitOfCoprime 10 hcop.symm
  have hu_pos : 0 < orderOf (10 : ZMod p) := by
    change 0 < orderOf (u : ZMod p)
    rw [orderOf_units]
    exact orderOf_pos u
  have hu_mem : orderOf (10 : ZMod p) ∈ modTenOrderSet p := by
    refine ⟨hu_pos, (ZMod.natCast_eq_natCast_iff _ _ p).mp ?_⟩
    push_cast
    exact pow_orderOf_eq_one _
  refine le_antisymm ?_ (Nat.sInf_le hu_mem)
  refine le_csInf ⟨_, hu_mem⟩ fun n hn ↦ Nat.le_of_dvd hn.1 ?_
  refine orderOf_dvd_of_pow_eq_one ?_
  have hz := (ZMod.natCast_eq_natCast_iff (10 ^ n) 1 p).mpr hn.2
  simpa using hz

/-- For every prime $p \notin \{2, 5\}$, $l_p = \min A_p$. -/
theorem unitRepeatingDecimalLen_prime_eq_sInf {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp5 : p ≠ 5) :
    unitRepeatingDecimalLen p = sInf (modTenOrderSet p) := by
  have hcop : Nat.Coprime p 10 := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num]
    exact (hp.coprime_iff_not_dvd.mpr fun h ↦
      hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)).mul_right
      (hp.coprime_iff_not_dvd.mpr fun h ↦
        hp5 ((Nat.dvd_prime (by decide)).mp h |>.resolve_left hp.ne_one))
  exact unitRepeatingDecimalLen_eq_sInf_modTenOrderSet hp.pos hcop

/-- For every $p > 0$ with $\gcd(p, 10) = 1$, $l_p \in A_p$. -/
theorem unitRepeatingDecimalLen_mem_modTenOrderSet {p : ℕ} (hp : 0 < p)
    (hcop : Nat.Coprime p 10) :
    unitRepeatingDecimalLen p ∈ modTenOrderSet p := by
  rw [unitRepeatingDecimalLen_eq_sInf_modTenOrderSet hp hcop]
  let u := ZMod.unitOfCoprime 10 hcop.symm
  have hu_pos : 0 < orderOf (10 : ZMod p) := by
    change 0 < orderOf (u : ZMod p)
    rw [orderOf_units]
    exact orderOf_pos u
  refine Nat.sInf_mem ⟨orderOf (10 : ZMod p), hu_pos, (ZMod.natCast_eq_natCast_iff _ _ p).mp ?_⟩
  push_cast
  exact pow_orderOf_eq_one _

/-- For every $p > 0$ with $\gcd(p, 10) = 1$, $10^{l_p} \equiv 1 \pmod p$. -/
theorem pow_unitRepeatingDecimalLen_modEq {p : ℕ} (hp : 0 < p) (hcop : Nat.Coprime p 10) :
    10 ^ unitRepeatingDecimalLen p ≡ 1 [MOD p] :=
  (unitRepeatingDecimalLen_mem_modTenOrderSet hp hcop).2

/-- For $p > 0$ with $\gcd(p, 10) = 1$ and $n \in \mathbb{N}$, $l_p \mid n$ if and only if
$10^n \equiv 1 \pmod p$. -/
theorem unitRepeatingDecimalLen_dvd_iff_pow_modEq {p n : ℕ} (hp : 0 < p)
    (hcop : Nat.Coprime p 10) :
    unitRepeatingDecimalLen p ∣ n ↔ 10 ^ n ≡ 1 [MOD p] := by
  rw [unitRepeatingDecimalLen_eq_orderOf hp hcop, orderOf_dvd_iff_pow_eq_one,
    ← ZMod.natCast_eq_natCast_iff]
  simp

/-- For $p \ge 2$ with $\gcd(p, 10) = 1$,
$\frac{1}{p} = \frac{c_p}{10^{l_p} - 1}$ in $\mathbb{Q}$. -/
theorem one_div_eq_unitRepetend_div {p : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime p 10) :
    (1 : ℚ) / (p : ℚ) =
      (unitRepetend p : ℚ) / ((10 : ℚ) ^ unitRepeatingDecimalLen p - 1) := by
  rw [unitRepetend_def, unitRepeatingDecimalLen_eq_repeatingCycleLen]
  exact Rat.one_div_eq_repetend_div_of_coprime (by decide) hp hcop

/-- Cleared-denominator unit repetend identity $p \cdot c_p = 10^{l_p} - 1$ for $p \ge 2$ with
$\gcd(p, 10) = 1$. -/
theorem mul_unitRepetend_eq_pow_sub_one {p : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime p 10) :
    p * unitRepetend p = 10 ^ unitRepeatingDecimalLen p - 1 := by
  rw [unitRepetend_def, unitRepeatingDecimalLen_eq_repeatingCycleLen]
  exact Rat.mul_repetend_one_div_eq_of_coprime (by decide) hp hcop

/-- For $p \ge 2$ with $\gcd(p, 10) = 1$,
$c_p = \frac{10^{l_p} - 1}{p}$ in $\mathbb{N}$. -/
theorem unitRepetend_eq_pow_sub_one_div {p : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime p 10) :
    unitRepetend p = (10 ^ unitRepeatingDecimalLen p - 1) / p := by
  rw [unitRepetend_def, unitRepeatingDecimalLen_eq_repeatingCycleLen]
  exact Rat.repetend_one_div_eq_div_of_coprime (by decide) hp hcop

/-- For $p \ge 2$ with $\gcd(p, 10) = 1$, the repetend $c_p$ is strictly positive. -/
theorem unitRepetend_pos {p : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime p 10) :
    0 < unitRepetend p := by
  rw [unitRepetend_def]
  exact Rat.repetend_one_div_pos_of_coprime (by decide) hp hcop

/-- Additive form $10^{l_p} = p \cdot c_p + 1$ for $p \ge 2$ with $\gcd(p, 10) = 1$. -/
theorem pow_unitRepeatingDecimalLen_eq {p : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime p 10) :
    10 ^ unitRepeatingDecimalLen p = p * unitRepetend p + 1 := by
  have h1 : 1 ≤ 10 ^ unitRepeatingDecimalLen p :=
    Nat.one_le_pow (unitRepeatingDecimalLen p) 10 (by decide)
  have hmul := mul_unitRepetend_eq_pow_sub_one hp hcop
  omega

/-! ### Fermat Divisibility -/

/-- Helper: every prime $p \notin \{2, 5\}$ is coprime to $10$. -/
theorem coprime_ten_of_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    Nat.Coprime p 10 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num]
  exact (hp.coprime_iff_not_dvd.mpr fun h ↦
    hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)).mul_right
    (hp.coprime_iff_not_dvd.mpr fun h ↦
      hp5 ((Nat.dvd_prime (by decide)).mp h |>.resolve_left hp.ne_one))

/-- Lemma `\ref{lemma:l_p|p-1}`(1) (repaired with $p \neq 2, 5$): for every prime
$p \notin \{2, 5\}$, $p - 1 \in A_p$, i.e., $10^{p-1} \equiv 1 \pmod p$. -/
theorem mem_modTenOrderSet_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    p - 1 ∈ modTenOrderSet p := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime p 10 := coprime_ten_of_prime hp hp2 hp5
  have h10_ne : (10 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 10 := (ZMod.natCast_eq_zero_iff 10 p).mp h0
    exact hp.not_dvd_one (hcop.dvd_of_dvd_mul_left hdvd)
  refine ⟨Nat.sub_pos_of_lt hp.one_lt, (ZMod.natCast_eq_natCast_iff _ _ p).mp ?_⟩
  push_cast
  exact ZMod.pow_card_sub_one_eq_one h10_ne

/-- Lemma `\ref{lemma:l_p|p-1}`(2): for every prime $p$, $l_p \mid (p - 1)$. -/
theorem unitRepeatingDecimalLen_dvd_sub_one {p : ℕ} (hp : p.Prime) :
    unitRepeatingDecimalLen p ∣ p - 1 := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [show (2 : ℕ) = 2 ^ 1 by norm_num, unitRepeatingDecimalLen_two_pow]
    exact one_dvd 1
  by_cases hp5 : p = 5
  · subst hp5
    rw [show (5 : ℕ) = 5 ^ 1 by norm_num, unitRepeatingDecimalLen_five_pow]
    exact one_dvd 4
  have hcop : Nat.Coprime p 10 := coprime_ten_of_prime hp hp2 hp5
  rw [unitRepeatingDecimalLen_dvd_iff_pow_modEq hp.pos hcop]
  exact (mem_modTenOrderSet_sub_one hp hp2 hp5).2

end Papers.arxiv_2507_01295

end
