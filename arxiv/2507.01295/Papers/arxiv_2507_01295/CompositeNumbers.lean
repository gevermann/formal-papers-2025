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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Function
public import Papers.arxiv_2507_01295.Defs

import PaperLib.Data.Rat.RadixExpansion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.NormNum

/-!
# Composite Denominators and LCM Period Formula

Formalizes the composite-denominator repeating decimal period theorems of Siqiong Yao and Akira
Toyohara, *"The length of the repeating decimal"* (`arXiv:2507.01295v1`, Section 2, Section 3,
and Section 4.3):

1. **General coprime multiplicativity**: $l_{ab} = \mathrm{lcm}(l_a, l_b)$ for all coprime
   positive integers $a, b > 0$ (`unitRepeatingDecimalLen_mul_of_coprime`).
2. **Distinct prime-power product**:
   $l_{p_1^n p_2^m} = \mathrm{lcm}(l_{p_1^n}, l_{p_2^m})$ for distinct primes $p_1 \neq p_2$
   (`unitRepeatingDecimalLen_prime_pow_mul`).
3. **General composite LCM formula**:
   $l_p = \mathrm{lcm}\{l_{p_1^{m_1}}, \ldots, l_{p_n^{m_n}}\}$ for $p = \prod_{k=1}^n p_k^{m_k}$,
   formalized in canonical `Nat.primeFactors` form (`theorem_2_2`), general `Finset` indexed
   product form (`unitRepeatingDecimalLen_prod_prime_pow`), and `Fin n` product form
   (`theorem_2_2_fin`), together with reduced-fraction extensions and concrete worked examples
   ($l_{42} = 6$, $l_{90} = 1$, $l_{2310} = 6$).

## Main declarations

* `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_mul_of_coprime`
* `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_prime_pow_mul`
* `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_prod_prime_pow`
* `Papers.arxiv_2507_01295.theorem_2_2`
* `Papers.arxiv_2507_01295.theorem_2_2_fin`
* `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_dvd_of_dvd`
* `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_pow_dvd`
* `Papers.arxiv_2507_01295.repeatingDecimalLen_eq_lcm_primeFactors`
* `Papers.arxiv_2507_01295.repeatingDecimalLen_prod_prime_pow`

## Source correspondence

From `LRD_adv.tex` (`arXiv:2507.01295v1`):
* `\label{lemma:l12=lcm12}` (Section 3): `unitRepeatingDecimalLen_prime_pow_mul` (derived from
  `unitRepeatingDecimalLen_mul_of_coprime`).
* `\label{thm:2.2}` (Sections 2 and 3): `theorem_2_2`,
  `unitRepeatingDecimalLen_prod_prime_pow`, and `theorem_2_2_fin`.
* Section 4.3 (`\subsection{Calculating Repeating Decimal Lengths for Composite Numbers}`):
  worked evaluations for $p = 42, 90, 2310$.

## Formalization Notes

* In `\label{thm:2.2}` (Section 2), the theorem statement writes $p = \prod_{k=1}^n p_k^{m_k}$
  with $p_1, \ldots, p_n \in \mathbb{P}$ without explicitly stating pairwise distinctness in the
  statement itself (though Section 3's proof states that $p_1, \ldots, p_n$ are distinct primes,
  and $p > 0$ is implicit). Pairwise distinctness (`p₁ ≠ p₂`, `Set.InjOn p s`,
  `Function.Injective p`) is required because $l_{7^1 \cdot 7^1} = l_{49} = 42 \neq 6 =
  \mathrm{lcm}(l_7, l_7)$.
* In the proof of `\label{lemma:l12=lcm12}` (Section 3), the narrative characterizes $l_{p_i^k}$
  as the minimal positive exponent with $10^e \equiv 1 \pmod{p_i^k}$, which applies when
  $p_i \notin \{2, 5\}$ (or $k = 0$), whereas $1/2^k$ and $1/5^k$ terminate with
  $l_{2^k} = l_{5^k} = 1$; the stated LCM formula nonetheless holds for all distinct primes
  including $2$ and $5$.
-/

public section

namespace Papers.arxiv_2507_01295

/-! ### Coprime Multiplicativity and Distinct Prime Powers -/

/-- For any coprime positive integers $a, b > 0$, the unit repeating decimal length satisfies
$l_{ab} = \mathrm{lcm}(l_a, l_b)$. -/
theorem unitRepeatingDecimalLen_mul_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    unitRepeatingDecimalLen (a * b) =
      Nat.lcm (unitRepeatingDecimalLen a) (unitRepeatingDecimalLen b) := by
  rw [unitRepeatingDecimalLen_eq_repeatingCycleLen, unitRepeatingDecimalLen_eq_repeatingCycleLen,
    unitRepeatingDecimalLen_eq_repeatingCycleLen]
  exact Rat.repeatingCycleLen_one_div_mul_of_coprime (by decide) ha hb hab

/-- For distinct primes $p_1 \neq p_2$ and $n, m \in \mathbb{N}$, the unit repeating decimal
length of $p_1^n p_2^m$ is $l_{p_1^n p_2^m} = \mathrm{lcm}(l_{p_1^n}, l_{p_2^m})$. -/
theorem unitRepeatingDecimalLen_prime_pow_mul {p₁ p₂ : ℕ} (hp1 : p₁.Prime) (hp2 : p₂.Prime)
    (hne : p₁ ≠ p₂) (n m : ℕ) :
    unitRepeatingDecimalLen (p₁ ^ n * p₂ ^ m) =
      Nat.lcm (unitRepeatingDecimalLen (p₁ ^ n)) (unitRepeatingDecimalLen (p₂ ^ m)) :=
  unitRepeatingDecimalLen_mul_of_coprime (pow_pos hp1.pos n) (pow_pos hp2.pos m)
    (((Nat.coprime_primes hp1 hp2).mpr hne).pow_left n |>.pow_right m)

/-! ### General Composite LCM Theorems -/

/-- Indexed finite-product LCM formula: for any finite family of pairwise distinct primes
$(p_i)_{i \in s}$ and exponents $(m_i)_{i \in s}$,
$l_{\prod_{i \in s} p_i^{m_i}} = \mathrm{lcm}_{i \in s} l_{p_i^{m_i}}$. -/
theorem unitRepeatingDecimalLen_prod_prime_pow {ι : Type*} (s : Finset ι) (p m : ι → ℕ)
    (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p s) :
    unitRepeatingDecimalLen (∏ i ∈ s, p i ^ m i) =
      s.lcm (fun i ↦ unitRepeatingDecimalLen (p i ^ m i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, unitRepeatingDecimalLen_one, Finset.lcm_empty]
  | insert a s ha ih =>
    have hp_a : (p a).Prime := hp a (Finset.mem_insert_self a s)
    have hp_s : ∀ i ∈ s, (p i).Prime := fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    have hinj_s : Set.InjOn p s := hinj.mono (Finset.subset_insert a s)
    have hpos_a : 0 < p a ^ m a := pow_pos hp_a.pos (m a)
    have hpos_s : 0 < ∏ i ∈ s, p i ^ m i :=
      Finset.prod_pos fun i hi ↦ pow_pos (hp_s i hi).pos (m i)
    have hcop : Nat.Coprime (p a ^ m a) (∏ i ∈ s, p i ^ m i) := by
      refine Nat.Coprime.prod_right fun i hi ↦ ?_
      have hne : p a ≠ p i := fun heq ↦
        ha (hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) heq ▸ hi)
      exact (((Nat.coprime_primes hp_a (hp_s i hi)).mpr hne).pow_left (m a)).pow_right (m i)
    rw [Finset.prod_insert ha, Finset.lcm_insert,
      unitRepeatingDecimalLen_mul_of_coprime hpos_a hpos_s hcop, ih hp_s hinj_s]
    rfl

/-- Canonical prime-factorization LCM formula: for every positive integer $p > 0$,
$l_p = \mathrm{lcm}_{q \in \mathrm{primeFactors}(p)} l_{q^{v_q(p)}}$. -/
theorem theorem_2_2 {p : ℕ} (hp : 0 < p) :
    unitRepeatingDecimalLen p =
      p.primeFactors.lcm (fun q ↦ unitRepeatingDecimalLen (q ^ p.factorization q)) := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hp.ne']
  exact unitRepeatingDecimalLen_prod_prime_pow p.primeFactors id p.factorization
    (fun _ hq ↦ Nat.prime_of_mem_primeFactors hq) (Set.injOn_id _)

/-- Tuple-indexed prime-factorization LCM formula: for any pairwise distinct primes
$p_0, \ldots, p_{n-1}$ and exponents $m_0, \ldots, m_{n-1} \in \mathbb{N}$,
$l_{\prod_{k} p_k^{m_k}} = \mathrm{lcm}_{k} l_{p_k^{m_k}}$. -/
theorem theorem_2_2_fin {n : ℕ} (p m : Fin n → ℕ) (hp : ∀ k, (p k).Prime)
    (hinj : Function.Injective p) :
    unitRepeatingDecimalLen (∏ k : Fin n, p k ^ m k) =
      Finset.univ.lcm (fun k : Fin n ↦ unitRepeatingDecimalLen (p k ^ m k)) :=
  unitRepeatingDecimalLen_prod_prime_pow Finset.univ p m (fun k _ ↦ hp k) hinj.injOn

/-! ### Divisibility Monotonicity and Reduced Fractions -/

/-- Whenever $a \mid b$ with $b > 0$, the unit repeating decimal length satisfies $l_a \mid l_b$. -/
theorem unitRepeatingDecimalLen_dvd_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    unitRepeatingDecimalLen a ∣ unitRepeatingDecimalLen b := by
  rw [unitRepeatingDecimalLen_eq_repeatingCycleLen, unitRepeatingDecimalLen_eq_repeatingCycleLen]
  exact Rat.repeatingCycleLen_one_div_dvd_of_dvd (by decide) hb hab

/-- For every $p \in \mathbb{N}$ and positive exponent $n > 0$, $l_p \mid l_{p^n}$. -/
theorem unitRepeatingDecimalLen_pow_dvd {p n : ℕ} (hn : 0 < n) :
    unitRepeatingDecimalLen p ∣ unitRepeatingDecimalLen (p ^ n) := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_pow hn.ne']
  · exact unitRepeatingDecimalLen_dvd_of_dvd (pow_pos (Nat.pos_of_ne_zero hp) n)
      (dvd_pow_self p hn.ne')

/-- For an irreducible fraction $q / p$ with $p > 0$ and $\gcd(q, p) = 1$,
$l_{q/p} = \mathrm{lcm}_{r \in \mathrm{primeFactors}(p)} l_{r^{v_r(p)}}$. -/
theorem repeatingDecimalLen_eq_lcm_primeFactors {q p : ℕ} (hp : 0 < p) (hqp : Nat.Coprime q p) :
    repeatingDecimalLen q p =
      p.primeFactors.lcm (fun r ↦ unitRepeatingDecimalLen (r ^ p.factorization r)) := by
  rw [repeatingDecimalLen_eq_unitRepeatingDecimalLen hqp, theorem_2_2 hp]

/-- For an irreducible fraction $q / \prod_{i \in s} p_i^{m_i}$ where $(p_i)_{i \in s}$ are
pairwise distinct primes and $\gcd(q, p_i) = 1$ whenever $m_i \neq 0$,
$l_{q / \prod_{i \in s} p_i^{m_i}} = \mathrm{lcm}_{i \in s} l_{p_i^{m_i}}$. -/
theorem repeatingDecimalLen_prod_prime_pow {ι : Type*} (q : ℕ) (s : Finset ι) (p m : ι → ℕ)
    (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p s)
    (hcop : ∀ i ∈ s, m i ≠ 0 → Nat.Coprime q (p i)) :
    repeatingDecimalLen q (∏ i ∈ s, p i ^ m i) =
      s.lcm (fun i ↦ unitRepeatingDecimalLen (p i ^ m i)) := by
  have hcop_prod : Nat.Coprime q (∏ i ∈ s, p i ^ m i) := by
    refine Nat.Coprime.prod_right fun i hi ↦ ?_
    rcases eq_or_ne (m i) 0 with hmi | hmi
    · rw [hmi, pow_zero]
      exact Nat.coprime_one_right q
    · exact (hcop i hi hmi).pow_right (m i)
  rw [repeatingDecimalLen_eq_unitRepeatingDecimalLen hcop_prod,
    unitRepeatingDecimalLen_prod_prime_pow s p m hp hinj]

/-! ### Worked Examples and Distinctness Sharpness -/

/-- The decimal repeating length of $1 / 3$ is $1$. -/
theorem unitRepeatingDecimalLen_three : unitRepeatingDecimalLen 3 = 1 := by
  rw [unitRepeatingDecimalLen_eq_orderOf (by decide) (by decide), orderOf_eq_iff (by decide)]
  decide

/-- The decimal repeating length of $1 / 7$ is $6$. -/
theorem unitRepeatingDecimalLen_seven : unitRepeatingDecimalLen 7 = 6 := by
  rw [unitRepeatingDecimalLen_eq_orderOf (by decide) (by decide), orderOf_eq_iff (by decide)]
  decide

/-- The decimal repeating length of $1 / 9$ is $1$. -/
theorem unitRepeatingDecimalLen_nine : unitRepeatingDecimalLen 9 = 1 := by
  rw [unitRepeatingDecimalLen_eq_orderOf (by decide) (by decide), orderOf_eq_iff (by decide)]
  decide

/-- The decimal repeating length of $1 / 11$ is $2$. -/
theorem unitRepeatingDecimalLen_eleven : unitRepeatingDecimalLen 11 = 2 := by
  rw [unitRepeatingDecimalLen_eq_orderOf (by decide) (by decide), orderOf_eq_iff (by decide)]
  decide

/-- Worked composite example: $l_{42} = l_{2 \cdot 3 \cdot 7} = \mathrm{lcm}(1, 1, 6) = 6$. -/
theorem unitRepeatingDecimalLen_fortyTwo : unitRepeatingDecimalLen 42 = 6 := by
  rw [show (42 : ℕ) = 2 ^ 1 * (3 ^ 1 * 7 ^ 1) by norm_num,
    unitRepeatingDecimalLen_mul_of_coprime (by decide) (by decide) (by decide),
    unitRepeatingDecimalLen_prime_pow_mul (by decide) (by decide) (by decide) 1 1,
    unitRepeatingDecimalLen_two_pow 1, pow_one, pow_one,
    unitRepeatingDecimalLen_three, unitRepeatingDecimalLen_seven]
  decide

/-- Worked composite example: $l_{90} = l_{2 \cdot 3^2 \cdot 5} = \mathrm{lcm}(1, 1, 1) = 1$. -/
theorem unitRepeatingDecimalLen_ninety : unitRepeatingDecimalLen 90 = 1 := by
  rw [show (90 : ℕ) = (2 ^ 1 * 5 ^ 1) * 9 by norm_num,
    unitRepeatingDecimalLen_mul_of_coprime (by decide) (by decide) (by decide),
    unitRepeatingDecimalLen_two_pow_mul_five_pow 1 1, unitRepeatingDecimalLen_nine]
  decide

/-- Worked composite example:
$l_{2310} = l_{2 \cdot 3 \cdot 5 \cdot 7 \cdot 11} = \mathrm{lcm}(1, 1, 1, 6, 2) = 6$. -/
theorem unitRepeatingDecimalLen_twoThousandThreeHundredTen :
    unitRepeatingDecimalLen 2310 = 6 := by
  rw [show (2310 : ℕ) = (2 ^ 1 * 5 ^ 1) * (3 ^ 1 * (7 ^ 1 * 11 ^ 1)) by norm_num,
    unitRepeatingDecimalLen_mul_of_coprime (by decide) (by decide) (by decide),
    unitRepeatingDecimalLen_two_pow_mul_five_pow 1 1,
    unitRepeatingDecimalLen_mul_of_coprime (by decide) (by decide) (by decide),
    unitRepeatingDecimalLen_prime_pow_mul (by decide) (by decide) (by decide) 1 1,
    pow_one, pow_one, pow_one, unitRepeatingDecimalLen_three,
    unitRepeatingDecimalLen_seven, unitRepeatingDecimalLen_eleven]
  decide

/-- Sharpness of distinctness: at $p_1 = p_2 = 7$ and $n = m = 1$,
$l_{7^1 \cdot 7^1} = l_{49} = 42 \neq 6 = \mathrm{lcm}(l_{7^1}, l_{7^1})$. -/
theorem unitRepeatingDecimalLen_fortyNine_ne_lcm :
    unitRepeatingDecimalLen (7 ^ 1 * 7 ^ 1) ≠
      Nat.lcm (unitRepeatingDecimalLen (7 ^ 1)) (unitRepeatingDecimalLen (7 ^ 1)) := by
  have h49 : unitRepeatingDecimalLen (7 ^ 1 * 7 ^ 1) = 42 := by
    rw [show (7 ^ 1 * 7 ^ 1 : ℕ) = 49 by norm_num,
      unitRepeatingDecimalLen_eq_orderOf (by decide) (by decide), orderOf_eq_iff (by decide)]
    decide
  rw [h49, pow_one, unitRepeatingDecimalLen_seven]
  decide

end Papers.arxiv_2507_01295

end
