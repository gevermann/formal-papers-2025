module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery Asiryan, "The Linear Slicing Method
   for Equal Sums of Like Powers: Modular and Geometric Constraints", arXiv:2512.00551
   (2025-12-06), https://arxiv.org/abs/2512.00551. Original paper copyright (c) 2025 Valery
   Asiryan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import TauCeti.NumberTheory.LcmUpto

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Modular Divisibility Obstruction for Equal Sums of Like Powers

This module formalizes under standard Lean axioms the modular divisibility obstruction (MDO) on
the linear-slice shift $h = (c + d) - (a + b)$ for integer solutions of $a^k + b^k = c^k + d^k$
with integer exponent $k \ge 2$, together with squarefree maximality, parity and prime-exponent
specializations, asymptotic shift density, even- and odd-exponent evaluations, rapid-growth
benchmarks, limsup/liminf oscillation of shift densities, and classical taxicab witnesses.

## Main declarations

* `Papers.arxiv_2512_00551.mdoPrimes`, `Papers.arxiv_2512_00551.mem_mdoPrimes_iff`: the
  finite set $\mathcal{P}_k = \{p\text{ prime} : (p - 1) \mid (k - 1)\}$ for $k \ge 2$.
* `Papers.arxiv_2512_00551.mdoModulus`, `Papers.arxiv_2512_00551.squarefree_mdoModulus`,
  `Papers.arxiv_2512_00551.two_le_mdoModulus`, `Papers.arxiv_2512_00551.mdoModulus_pos`,
  `Papers.arxiv_2512_00551.prime_dvd_mdoModulus_iff`: the squarefree modulus
  $M_k = \prod_{p \in \mathcal{P}_k} p$ and its basic arithmetic properties.
* `Papers.arxiv_2512_00551.int_pow_modEq_self_mdoModulus`,
  `Papers.arxiv_2512_00551.mdoModulus_dvd_shift`,
  `Papers.arxiv_2512_00551.mdoModulus_dvd_nat_shift`: universal congruence
  $x^k \equiv x \pmod{M_k}$ and the modular divisibility obstruction $M_k \mid h$ when
  $a^k + b^k = c^k + d^k$.
* `Papers.arxiv_2512_00551.dvd_mdoModulus_of_squarefree_of_pow_modEq`,
  `Papers.arxiv_2512_00551.dvd_mdoModulus_int_of_squarefree_of_pow_modEq`,
  `Papers.arxiv_2512_00551.squarefree_and_forall_pow_modEq_iff_dvd_mdoModulus`: maximality of
  $M_k$ among squarefree moduli satisfying $x^k \equiv x \pmod N$ for all $x \in \mathbb{Z}$.
* `Papers.arxiv_2512_00551.two_mem_mdoPrimes`, `Papers.arxiv_2512_00551.two_dvd_shift`,
  `Papers.arxiv_2512_00551.self_mem_mdoPrimes_of_prime`,
  `Papers.arxiv_2512_00551.prime_dvd_shift`: parity ($2 \mid h$) and prime-exponent ($k \mid h$)
  specializations.
* `Papers.arxiv_2512_00551.intWindowDensity`,
  `Papers.arxiv_2512_00551.HasIntAsymptoticDensity`,
  `Papers.arxiv_2512_00551.hasIntAsymptoticDensity_mdoModulus_dvd`,
  `Papers.arxiv_2512_00551.hasAsymptoticDensity_nat_mdoModulus_dvd`,
  `Papers.arxiv_2512_00551.shiftDensity`: symmetric-window integer asymptotic density and the
  $1 / M_k$ density of admissible shifts.
* `Papers.arxiv_2512_00551.not_pow_add_eq_of_prime_not_dvd_shift`,
  `Papers.arxiv_2512_00551.not_odd_pow_add_eq_of_three_not_dvd_shift`,
  `Papers.arxiv_2512_00551.mdoPrimes_of_even`, `Papers.arxiv_2512_00551.mdoModulus_of_even`:
  forbidden arithmetic progressions of exponents for fixed $h$ and collapse to $M_k = 2$ for
  even $k \ge 2$.
* `Papers.arxiv_2512_00551.mdoModulus_three` .. `Papers.arxiv_2512_00551.mdoModulus_nineteen`,
  `Papers.arxiv_2512_00551.mdoPrimes_61`, `Papers.arxiv_2512_00551.mdoModulus_61`,
  `Papers.arxiv_2512_00551.natAbs_shift_ge_of_pow_61`,
  `Papers.arxiv_2512_00551.ten_pow_21_lt_mdoModulus_841`,
  `Papers.arxiv_2512_00551.natAbs_shift_gt_ten_pow_21_of_pow_841`: exact odd-exponent table
  values ($k \le 19$) and rapid-growth benchmarks at $k = 61$ and $k = 841$.
* `Papers.arxiv_2512_00551.primes_subset_mdoPrimes_mul_lcmUpto`,
  `Papers.arxiv_2512_00551.tendsto_mdoModulus_mul_lcmUpto_atTop`,
  `Papers.arxiv_2512_00551.not_bddAbove_range_mdoModulus`,
  `Papers.arxiv_2512_00551.limsup_shiftDensity`,
  `Papers.arxiv_2512_00551.liminf_shiftDensity`: unboundedness of $M_k$ along multiples of
  $\mathrm{lcm}(1, \dots, n)$ and oscillation of $d_k = 1 / M_k$ between $0$ and $1 / 2$.
* `Papers.arxiv_2512_00551.taxicab_three_witness`,
  `Papers.arxiv_2512_00551.taxicab_four_witness`: order-$3$ ($1729$) and order-$4$ ($635318657$)
  taxicab examples and their shift divisibility.

## Source correspondence

Corresponds to `ak+bk=ck+dk.tex`:
* Lines 80–85 (order-$3$ and order-$4$ taxicab examples):
  `Papers.arxiv_2512_00551.taxicab_three_witness`,
  `Papers.arxiv_2512_00551.taxicab_four_witness`.
* `\label{sec:modular}` (Section 4): modular constraints on the shift $h$.
* `\label{thm:MDO}` (Theorem 4.1): `Papers.arxiv_2512_00551.mdoPrimes`,
  `Papers.arxiv_2512_00551.mdoModulus`,
  `Papers.arxiv_2512_00551.int_pow_modEq_self_mdoModulus`,
  `Papers.arxiv_2512_00551.mdoModulus_dvd_shift`,
  `Papers.arxiv_2512_00551.mdoModulus_dvd_nat_shift`.
* `\label{lem:maximality}` (Lemma 4.2):
  `Papers.arxiv_2512_00551.dvd_mdoModulus_of_squarefree_of_pow_modEq`,
  `Papers.arxiv_2512_00551.dvd_mdoModulus_int_of_squarefree_of_pow_modEq`,
  `Papers.arxiv_2512_00551.squarefree_and_forall_pow_modEq_iff_dvd_mdoModulus`.
* `\label{cor:parity}` (Corollary 4.3): `Papers.arxiv_2512_00551.two_mem_mdoPrimes`,
  `Papers.arxiv_2512_00551.two_dvd_shift`.
* `\label{cor:prime-k}` (Corollary 4.4): `Papers.arxiv_2512_00551.self_mem_mdoPrimes_of_prime`,
  `Papers.arxiv_2512_00551.prime_dvd_shift`.
* `\label{cor:density}` (Corollary 4.5): `Papers.arxiv_2512_00551.intWindowDensity`,
  `Papers.arxiv_2512_00551.HasIntAsymptoticDensity`,
  `Papers.arxiv_2512_00551.hasIntAsymptoticDensity_mdoModulus_dvd`,
  `Papers.arxiv_2512_00551.hasAsymptoticDensity_nat_mdoModulus_dvd`.
* `\label{rem:progressions}` (Remark 4.6):
  `Papers.arxiv_2512_00551.not_pow_add_eq_of_prime_not_dvd_shift`,
  `Papers.arxiv_2512_00551.not_odd_pow_add_eq_of_three_not_dvd_shift`.
* `\label{rem:even}` (Remark 4.7): `Papers.arxiv_2512_00551.mdoPrimes_of_even`,
  `Papers.arxiv_2512_00551.mdoModulus_of_even`,
  `Papers.arxiv_2512_00551.shiftDensity_of_even`.
* Odd-exponent table (lines 345–364): `Papers.arxiv_2512_00551.mdoPrimes_three` ..
  `Papers.arxiv_2512_00551.mdoPrimes_nineteen`, `Papers.arxiv_2512_00551.mdoModulus_three` ..
  `Papers.arxiv_2512_00551.mdoModulus_nineteen`.
* `\label{rem:rapid-growth}` (Remark 4.8): `Papers.arxiv_2512_00551.mdoPrimes_61`,
  `Papers.arxiv_2512_00551.mdoModulus_61`,
  `Papers.arxiv_2512_00551.natAbs_shift_ge_of_pow_61`,
  `Papers.arxiv_2512_00551.ten_pow_21_lt_mdoModulus_841`,
  `Papers.arxiv_2512_00551.natAbs_shift_gt_ten_pow_21_of_pow_841`.
* `\label{rem:oscillation}` (Remark 4.9): `Papers.arxiv_2512_00551.shiftDensity`,
  `Papers.arxiv_2512_00551.primes_subset_mdoPrimes_mul_lcmUpto`,
  `Papers.arxiv_2512_00551.prod_primes_le_mdoModulus_mul_lcmUpto`,
  `Papers.arxiv_2512_00551.tendsto_mdoModulus_mul_lcmUpto_atTop`,
  `Papers.arxiv_2512_00551.not_bddAbove_range_mdoModulus`,
  `Papers.arxiv_2512_00551.isBoundedUnder_le_shiftDensity`,
  `Papers.arxiv_2512_00551.isCoboundedUnder_le_shiftDensity`,
  `Papers.arxiv_2512_00551.isBoundedUnder_ge_shiftDensity`,
  `Papers.arxiv_2512_00551.isCoboundedUnder_ge_shiftDensity`,
  `Papers.arxiv_2512_00551.limsup_shiftDensity`,
  `Papers.arxiv_2512_00551.liminf_shiftDensity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_00551

open scoped Topology

/-! ### Prime set $\mathcal{P}_k$ and squarefree modulus $M_k$ -/

/-- The finite set $\mathcal{P}_k = \{p \le k : p\text{ prime} \land (p - 1) \mid (k - 1)\}$
governing the modular divisibility obstruction at exponent $k \in \mathbb{N}$. For $k \ge 2$, every
prime $p$ satisfying $(p - 1) \mid (k - 1)$ automatically satisfies $p \le k$. -/
def mdoPrimes (k : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ (k - 1))

/-- Unfolding formula for `Papers.arxiv_2512_00551.mdoPrimes`. -/
lemma mdoPrimes_def (k : ℕ) :
    mdoPrimes k = (Finset.range (k + 1)).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ (k - 1)) := by
  unfold mdoPrimes
  rfl

/-- At $k = 0$, `mdoPrimes 0` is empty. -/
@[simp, grind =]
lemma mdoPrimes_zero : mdoPrimes 0 = ∅ := by decide

/-- At $k = 1$, `mdoPrimes 1` is empty. -/
@[simp, grind =]
lemma mdoPrimes_one : mdoPrimes 1 = ∅ := by decide

/-- Every element of `Papers.arxiv_2512_00551.mdoPrimes k` is prime. -/
lemma prime_of_mem_mdoPrimes {k p : ℕ} (hp : p ∈ mdoPrimes k) : p.Prime :=
  (Finset.mem_filter.mp hp).2.1

/-- For every $p \in \mathcal{P}_k$, $p - 1$ divides $k - 1$. -/
lemma sub_one_dvd_of_mem_mdoPrimes {k p : ℕ} (hp : p ∈ mdoPrimes k) : (p - 1) ∣ (k - 1) :=
  (Finset.mem_filter.mp hp).2.2

/-- Every element of `Papers.arxiv_2512_00551.mdoPrimes k` is at most $k$. -/
lemma le_of_mem_mdoPrimes {k p : ℕ} (hp : p ∈ mdoPrimes k) : p ≤ k :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)

/-- For $k \ge 2$, a natural number $p$ belongs to $\mathcal{P}_k$ if and only if $p$ is prime and
$(p - 1) \mid (k - 1)$. -/
@[simp, grind =]
theorem mem_mdoPrimes_iff {k p : ℕ} (hk : 2 ≤ k) :
    p ∈ mdoPrimes k ↔ p.Prime ∧ (p - 1) ∣ (k - 1) := by
  rw [mdoPrimes_def, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun ⟨hp, hdvd⟩ ↦ ⟨?_, hp, hdvd⟩⟩
  have hle : p - 1 ≤ k - 1 := Nat.le_of_dvd (by omega) hdvd
  have hp2 : 2 ≤ p := hp.two_le
  omega

/-- For every $k \ge 2$, the prime $2$ belongs to $\mathcal{P}_k$. -/
theorem two_mem_mdoPrimes {k : ℕ} (hk : 2 ≤ k) : 2 ∈ mdoPrimes k :=
  (mem_mdoPrimes_iff hk).mpr ⟨Nat.prime_two, one_dvd _⟩

/-- The modular divisibility obstruction modulus $M_k = \prod_{p \in \mathcal{P}_k} p$. -/
def mdoModulus (k : ℕ) : ℕ := ∏ p ∈ mdoPrimes k, p

/-- Unfolding formula for `Papers.arxiv_2512_00551.mdoModulus`. -/
lemma mdoModulus_def (k : ℕ) : mdoModulus k = ∏ p ∈ mdoPrimes k, p := by
  unfold mdoModulus
  rfl

/-- At $k = 0$, the empty product gives `mdoModulus 0 = 1`. -/
@[simp, grind =]
lemma mdoModulus_zero : mdoModulus 0 = 1 := by decide

/-- At $k = 1$, the empty product gives `mdoModulus 1 = 1`. -/
@[simp, grind =]
lemma mdoModulus_one : mdoModulus 1 = 1 := by decide

/-- Every prime $p \in \mathcal{P}_k$ divides $M_k$. -/
lemma dvd_mdoModulus_of_mem_mdoPrimes {k p : ℕ} (hp : p ∈ mdoPrimes k) : p ∣ mdoModulus k :=
  Finset.dvd_prod_of_mem _ hp

/-- The modulus $M_k$ is squarefree for every $k \in \mathbb{N}$. -/
theorem squarefree_mdoModulus (k : ℕ) : Squarefree (mdoModulus k) := by
  rw [mdoModulus_def]
  exact Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq ↦ Nat.coprime_iff_isRelPrime.mp <|
      (Nat.coprime_primes (prime_of_mem_mdoPrimes hp) (prime_of_mem_mdoPrimes hq)).mpr hpq)
    (fun p hp ↦ (prime_of_mem_mdoPrimes hp).squarefree)

/-- For every $k \ge 2$, the modulus $M_k$ is at least $2$. -/
theorem two_le_mdoModulus {k : ℕ} (hk : 2 ≤ k) : 2 ≤ mdoModulus k := by
  have hpos : 0 < mdoModulus k :=
    Finset.prod_pos fun p hp ↦ (prime_of_mem_mdoPrimes hp).pos
  exact Nat.le_of_dvd hpos (dvd_mdoModulus_of_mem_mdoPrimes (two_mem_mdoPrimes hk))

/-- For every $k \ge 2$, the modulus $M_k$ is strictly positive. -/
theorem mdoModulus_pos {k : ℕ} (hk : 2 ≤ k) : 0 < mdoModulus k :=
  Nat.zero_lt_of_lt (two_le_mdoModulus hk)

/-- For $k \ge 2$ and any prime $p$, $p$ divides $M_k$ if and only if $(p - 1) \mid (k - 1)$. -/
theorem prime_dvd_mdoModulus_iff {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) :
    p ∣ mdoModulus k ↔ (p - 1) ∣ (k - 1) := by
  rw [mdoModulus_def, hp.prime.dvd_finsetProd_iff]
  refine ⟨fun ⟨q, hq, hpq⟩ ↦ ?_, fun hdvd ↦ ⟨p, (mem_mdoPrimes_iff hk).mpr ⟨hp, hdvd⟩, dvd_rfl⟩⟩
  have hqp : q = p := ((prime_of_mem_mdoPrimes hq).dvd_iff_eq hp.ne_one).mp hpq
  exact hqp ▸ sub_one_dvd_of_mem_mdoPrimes hq

/-! ### Universal congruence, modular divisibility obstruction, and squarefree maximality -/

private lemma zmod_pow_eq_self_of_sub_one_dvd {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hdvd : (p - 1) ∣ (k - 1)) (z : ZMod p) : z ^ k = z := by
  have hfp : Fact p.Prime := ⟨hp⟩
  by_cases hz : z = 0
  · subst hz
    exact zero_pow (by omega)
  · obtain ⟨m, hm⟩ := hdvd
    have hk_eq : k = (p - 1) * m + 1 := by omega
    rw [hk_eq, pow_add, pow_one, pow_mul, ZMod.pow_card_sub_one_eq_one hz, one_pow, one_mul]

/-- For every integer $k \ge 2$ and every integer $x \in \mathbb{Z}$, $x^k \equiv x \pmod{M_k}$. -/
theorem int_pow_modEq_self_mdoModulus {k : ℕ} (hk : 2 ≤ k) (x : ℤ) :
    x ^ k ≡ x [ZMOD (mdoModulus k : ℤ)] := by
  symm
  rw [Int.modEq_iff_dvd, mdoModulus_def, Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime ?_ (fun p hp ↦ ?_)
  · intro p hp q hq hpq
    exact Nat.isCoprime_iff_coprime.mpr <|
      (Nat.coprime_primes (prime_of_mem_mdoPrimes hp) (prime_of_mem_mdoPrimes hq)).mpr hpq
  · rw [← Int.modEq_iff_dvd]
    symm
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    exact zmod_pow_eq_self_of_sub_one_dvd (prime_of_mem_mdoPrimes hp) (by omega)
      (sub_one_dvd_of_mem_mdoPrimes hp) (x : ZMod p)

/-- Modular divisibility obstruction: for every integer $k \ge 2$ and integers $a, b, c, d, h$
satisfying $a^k + b^k = c^k + d^k$ and $h = (c + d) - (a + b)$, the squarefree modulus $M_k$
divides $h$. -/
theorem mdoModulus_dvd_shift {k : ℕ} (hk : 2 ≤ k) {a b c d h : ℤ}
    (hpow : a ^ k + b ^ k = c ^ k + d ^ k) (hh : h = (c + d) - (a + b)) :
    (mdoModulus k : ℤ) ∣ h := by
  have hab : a ^ k + b ^ k ≡ a + b [ZMOD (mdoModulus k : ℤ)] :=
    (int_pow_modEq_self_mdoModulus hk a).add (int_pow_modEq_self_mdoModulus hk b)
  have hcd : c ^ k + d ^ k ≡ c + d [ZMOD (mdoModulus k : ℤ)] :=
    (int_pow_modEq_self_mdoModulus hk c).add (int_pow_modEq_self_mdoModulus hk d)
  have hsum : a + b ≡ c + d [ZMOD (mdoModulus k : ℤ)] :=
    hab.symm.trans (hpow ▸ hcd)
  rw [hh]
  exact Int.modEq_iff_dvd.mp hsum

/-- Natural-number base specialization of the modular divisibility obstruction: if
$a, b, c, d \in \mathbb{N}$ satisfy $a^k + b^k = c^k + d^k$ for $k \ge 2$ and
$h = (c + d) - (a + b) \in \mathbb{Z}$, then $M_k \mid h$. -/
theorem mdoModulus_dvd_nat_shift {k : ℕ} (hk : 2 ≤ k) {a b c d : ℕ} {h : ℤ}
    (hpow : a ^ k + b ^ k = c ^ k + d ^ k)
    (hh : h = ((c : ℤ) + (d : ℤ)) - ((a : ℤ) + (b : ℤ))) :
    (mdoModulus k : ℤ) ∣ h := by
  have hpow_int : (a : ℤ) ^ k + (b : ℤ) ^ k = (c : ℤ) ^ k + (d : ℤ) ^ k := by
    exact_mod_cast hpow
  exact mdoModulus_dvd_shift hk hpow_int hh

/-- If $k \ge 2$ and $a^k + b^k = c^k + d^k$ with nonzero shift $h = (c + d) - (a + b) \ne 0$,
then $|h| \ge M_k$. -/
theorem mdoModulus_le_natAbs_shift_of_ne_zero {k : ℕ} (hk : 2 ≤ k) {a b c d h : ℤ}
    (hpow : a ^ k + b ^ k = c ^ k + d ^ k) (hh : h = (c + d) - (a + b)) (hne : h ≠ 0) :
    mdoModulus k ≤ h.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
    (Int.natCast_dvd.mp (mdoModulus_dvd_shift hk hpow hh))

private lemma sub_one_dvd_of_prime_pow_modEq {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hcong : ∀ x : ℤ, x ^ k ≡ x [ZMOD (p : ℤ)]) : (p - 1) ∣ (k - 1) := by
  have hfp : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hu
  have hmod : (((u : ZMod p).val : ℤ) ^ k : ℤ) ≡ ((u : ZMod p).val : ℤ) [ZMOD (p : ℤ)] :=
    hcong ((u : ZMod p).val : ℤ)
  have hzmod : ((((u : ZMod p).val : ℤ) ^ k : ℤ) : ZMod p) = (((u : ZMod p).val : ℤ) : ZMod p) :=
    (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
  simp only [Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val] at hzmod
  have hk_eq : k = (k - 1) + 1 := by omega
  have hmul : (u : ZMod p) ^ (k - 1) * (u : ZMod p) = 1 * (u : ZMod p) := by
    rw [← pow_succ, ← hk_eq, hzmod, one_mul]
  have hval_pow : (u : ZMod p) ^ (k - 1) = 1 := mul_right_cancel₀ (Units.ne_zero u) hmul
  have hunit_pow : u ^ (k - 1) = 1 := by
    ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hval_pow
  rw [← hu]
  exact orderOf_dvd_of_pow_eq_one hunit_pow

/-- Maximality of $M_k$ among squarefree natural moduli: if $k \ge 2$, $N \in \mathbb{N}$ is
squarefree, and $x^k \equiv x \pmod N$ holds for every $x \in \mathbb{Z}$, then $N \mid M_k$. -/
theorem dvd_mdoModulus_of_squarefree_of_pow_modEq {k N : ℕ} (hk : 2 ≤ k) (hsq : Squarefree N)
    (hcong : ∀ x : ℤ, x ^ k ≡ x [ZMOD (N : ℤ)]) : N ∣ mdoModulus k := by
  rw [← Nat.prod_primeFactors_of_squarefree hsq, mdoModulus_def]
  refine Finset.prod_dvd_prod_of_subset N.primeFactors (mdoPrimes k) id (fun p hp ↦ ?_)
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : (p : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)
  exact (mem_mdoPrimes_iff hk).mpr ⟨hp_prime,
    sub_one_dvd_of_prime_pow_modEq hk hp_prime (fun x ↦ (hcong x).of_dvd hp_dvd)⟩

/-- Maximality of $M_k$ among squarefree integer moduli: if $k \ge 2$, $N \in \mathbb{Z}$ is
squarefree, and $x^k \equiv x \pmod N$ holds for every $x \in \mathbb{Z}$, then $N \mid M_k$ in
$\mathbb{Z}$. -/
theorem dvd_mdoModulus_int_of_squarefree_of_pow_modEq {k : ℕ} {N : ℤ} (hk : 2 ≤ k)
    (hsq : Squarefree N) (hcong : ∀ x : ℤ, x ^ k ≡ x [ZMOD N]) : N ∣ (mdoModulus k : ℤ) := by
  have hsq_nat : Squarefree N.natAbs := Int.squarefree_natAbs.mpr hsq
  have hcong_nat : ∀ x : ℤ, x ^ k ≡ x [ZMOD (N.natAbs : ℤ)] := fun x ↦
    Int.ModEq.of_dvd (Int.natAbs_dvd.mpr dvd_rfl) (hcong x)
  have hdvd : N.natAbs ∣ mdoModulus k :=
    dvd_mdoModulus_of_squarefree_of_pow_modEq hk hsq_nat hcong_nat
  exact Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr hdvd)

/-- Exact characterization of divisors of $M_k$ for $k \ge 2$: a natural number $N$ divides $M_k$
if and only if $N$ is squarefree and $x^k \equiv x \pmod N$ holds for every integer $x$. -/
theorem squarefree_and_forall_pow_modEq_iff_dvd_mdoModulus {k N : ℕ} (hk : 2 ≤ k) :
    (Squarefree N ∧ ∀ x : ℤ, x ^ k ≡ x [ZMOD (N : ℤ)]) ↔ N ∣ mdoModulus k := by
  refine ⟨fun ⟨hsq, hcong⟩ ↦ dvd_mdoModulus_of_squarefree_of_pow_modEq hk hsq hcong, fun hdvd ↦ ?_⟩
  refine ⟨(squarefree_mdoModulus k).squarefree_of_dvd hdvd, fun x ↦ ?_⟩
  exact (int_pow_modEq_self_mdoModulus hk x).of_dvd (Int.natCast_dvd_natCast.mpr hdvd)

/-! ### Parity and prime-exponent corollaries -/

/-- Parity obstruction: for every integer $k \ge 2$, any integer solution to $a^k + b^k = c^k + d^k$
with shift $h = (c + d) - (a + b)$ satisfies $2 \mid h$. -/
theorem two_dvd_shift {k : ℕ} (hk : 2 ≤ k) {a b c d h : ℤ}
    (hpow : a ^ k + b ^ k = c ^ k + d ^ k) (hh : h = (c + d) - (a + b)) :
    (2 : ℤ) ∣ h :=
  dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mdoModulus_of_mem_mdoPrimes (two_mem_mdoPrimes hk)))
    (mdoModulus_dvd_shift hk hpow hh)

/-- Every prime exponent $k$ belongs to $\mathcal{P}_k$. -/
theorem self_mem_mdoPrimes_of_prime {k : ℕ} (hk : k.Prime) : k ∈ mdoPrimes k :=
  (mem_mdoPrimes_iff hk.two_le).mpr ⟨hk, dvd_rfl⟩

/-- Prime-exponent obstruction: if $k$ is prime and $a, b, c, d \in \mathbb{Z}$ satisfy
$a^k + b^k = c^k + d^k$ with shift $h = (c + d) - (a + b)$, then $k \mid h$. -/
theorem prime_dvd_shift {k : ℕ} (hk : k.Prime) {a b c d h : ℤ}
    (hpow : a ^ k + b ^ k = c ^ k + d ^ k) (hh : h = (c + d) - (a + b)) :
    (k : ℤ) ∣ h :=
  dvd_trans (Int.natCast_dvd_natCast.mpr
      (dvd_mdoModulus_of_mem_mdoPrimes (self_mem_mdoPrimes_of_prime hk)))
    (mdoModulus_dvd_shift hk.two_le hpow hh)

/-! ### Symmetric integer asymptotic density and density of admissible shifts -/

/-- Empirical density $|E \cap [-B, B]| / (2B + 1)$ of a subset $E \subseteq \mathbb{Z}$ in the
symmetric integer window $[-B, B]$ for $B \in \mathbb{N}$. -/
noncomputable def intWindowDensity (E : Set ℤ) (B : ℕ) : ℝ := by
  classical
  exact (((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (· ∈ E)).card : ℝ) /
    ((Finset.Icc (-(B : ℤ)) (B : ℤ)).card : ℝ)

/-- Unfolding formula for `Papers.arxiv_2512_00551.intWindowDensity`. -/
lemma intWindowDensity_def (E : Set ℤ) (B : ℕ) :
    intWindowDensity E B = by
      classical
      exact (((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (· ∈ E)).card : ℝ) /
        ((Finset.Icc (-(B : ℤ)) (B : ℤ)).card : ℝ) := by
  unfold intWindowDensity
  rfl

private lemma card_Icc_neg_natCast (B : ℕ) :
    (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
  rw [Int.card_Icc]
  omega

/-- Explicit formula for `Papers.arxiv_2512_00551.intWindowDensity` with denominator $2B + 1$
under any `DecidablePred (· ∈ E)` instance. -/
lemma intWindowDensity_eq_card_filter_div (E : Set ℤ) [DecidablePred (· ∈ E)] (B : ℕ) :
    intWindowDensity E B =
      (((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (· ∈ E)).card : ℝ) / (2 * (B : ℝ) + 1) := by
  rw [intWindowDensity_def]
  congr 1
  · exact_mod_cast congrArg Finset.card
      (@Finset.filter_congr_decidable _ (Finset.Icc (-(B : ℤ)) B) (· ∈ E) (Classical.decPred _) _)
  · rw [card_Icc_neg_natCast]
    push_cast
    ring

/-- The empirical window density of $\emptyset \subseteq \mathbb{Z}$ is $0$ for every
$B \in \mathbb{N}$. -/
@[simp, grind =]
lemma intWindowDensity_empty (B : ℕ) : intWindowDensity ∅ B = 0 := by
  classical
  simp [intWindowDensity_def]

/-- The empirical window density of `Set.univ` is $1$ for every $B \in \mathbb{N}$. -/
@[simp, grind =]
lemma intWindowDensity_univ (B : ℕ) : intWindowDensity Set.univ B = 1 := by
  have huniv : (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (· ∈ (Set.univ : Set ℤ)) =
      Finset.Icc (-(B : ℤ)) (B : ℤ) :=
    Finset.filter_true_of_mem fun _ _ ↦ Set.mem_univ _
  rw [intWindowDensity_eq_card_filter_div, huniv, card_Icc_neg_natCast]
  push_cast
  exact div_self (by positivity)

/-- For every $E \subseteq \mathbb{Z}$ and $B \in \mathbb{N}$, `intWindowDensity E B` is
nonnegative. -/
lemma intWindowDensity_nonneg (E : Set ℤ) (B : ℕ) : 0 ≤ intWindowDensity E B := by
  rw [intWindowDensity_def]
  positivity

/-- For every $E \subseteq \mathbb{Z}$ and $B \in \mathbb{N}$, `intWindowDensity E B` is at most
$1$. -/
lemma intWindowDensity_le_one (E : Set ℤ) (B : ℕ) : intWindowDensity E B ≤ 1 := by
  classical
  have hpos : (0 : ℝ) < ((Finset.Icc (-(B : ℤ)) (B : ℤ)).card : ℝ) := by
    rw [card_Icc_neg_natCast]
    positivity
  rw [intWindowDensity_def, div_le_one hpos]
  exact_mod_cast Finset.card_filter_le _ _

/-- Symmetric-window asymptotic density of a subset $E \subseteq \mathbb{Z}$:
$\lim_{B \to \infty} |E \cap [-B, B]| / (2B + 1) = d$ in $\mathbb{R}$. -/
def HasIntAsymptoticDensity (E : Set ℤ) (d : ℝ) : Prop :=
  Filter.Tendsto (intWindowDensity E) Filter.atTop (𝓝 d)

/-- Unfolding formula for `Papers.arxiv_2512_00551.HasIntAsymptoticDensity`. -/
lemma hasIntAsymptoticDensity_def (E : Set ℤ) (d : ℝ) :
    HasIntAsymptoticDensity E d = Filter.Tendsto (intWindowDensity E) Filter.atTop (𝓝 d) := by
  unfold HasIntAsymptoticDensity
  rfl

/-- Characterization of `Papers.arxiv_2512_00551.HasIntAsymptoticDensity` as a `Filter.Tendsto`
limit. -/
@[simp, grind =]
lemma hasIntAsymptoticDensity_iff {E : Set ℤ} {d : ℝ} :
    HasIntAsymptoticDensity E d ↔ Filter.Tendsto (intWindowDensity E) Filter.atTop (𝓝 d) := by
  unfold HasIntAsymptoticDensity
  rfl

/-- Uniqueness of symmetric-window asymptotic density on $\mathbb{Z}$. -/
theorem HasIntAsymptoticDensity.unique {E : Set ℤ} {d₁ d₂ : ℝ}
    (h₁ : HasIntAsymptoticDensity E d₁) (h₂ : HasIntAsymptoticDensity E d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Any symmetric-window asymptotic density $d$ of $E \subseteq \mathbb{Z}$ satisfies $0 \le d$. -/
theorem HasIntAsymptoticDensity.nonneg {E : Set ℤ} {d : ℝ}
    (h : HasIntAsymptoticDensity E d) : 0 ≤ d :=
  ge_of_tendsto' h (intWindowDensity_nonneg E)

/-- Any symmetric-window asymptotic density $d$ of $E \subseteq \mathbb{Z}$ satisfies $d \le 1$. -/
theorem HasIntAsymptoticDensity.le_one {E : Set ℤ} {d : ℝ}
    (h : HasIntAsymptoticDensity E d) : d ≤ 1 :=
  le_of_tendsto' h (intWindowDensity_le_one E)

/-- The empty set $\emptyset \subseteq \mathbb{Z}$ has symmetric-window asymptotic density $0$. -/
theorem hasIntAsymptoticDensity_empty : HasIntAsymptoticDensity ∅ 0 := by
  rw [hasIntAsymptoticDensity_iff, funext intWindowDensity_empty]
  exact tendsto_const_nhds

/-- The full set $\mathbb{Z}$ has symmetric-window asymptotic density $1$. -/
theorem hasIntAsymptoticDensity_univ : HasIntAsymptoticDensity Set.univ 1 := by
  rw [hasIntAsymptoticDensity_iff, funext intWindowDensity_univ]
  exact tendsto_const_nhds

private lemma card_Icc_filter_natCast_dvd {M : ℕ} (hM : 0 < M) (B : ℕ)
    [DecidablePred (· ∈ {h : ℤ | (M : ℤ) ∣ h})] :
    ((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (· ∈ {h : ℤ | (M : ℤ) ∣ h})).card =
      2 * (B / M) + 1 := by
  let Q : ℕ := B / M
  have hM_ne : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hM_pos : (0 : ℤ) < M := Nat.cast_pos.mpr hM
  have hB_lt : (B : ℤ) < (M : ℤ) * ((Q : ℤ) + 1) := by
    have hdm := Nat.div_add_mod B M
    have hrem : B % M < M := Nat.mod_lt B hM
    have hnat : B < M * (Q + 1) := by
      dsimp only [Q]
      nlinarith
    exact_mod_cast hnat
  let emb : ℤ ↪ ℤ := ⟨fun q ↦ (M : ℤ) * q, mul_right_injective₀ hM_ne⟩
  have heq : (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (· ∈ {h : ℤ | (M : ℤ) ∣ h}) =
      (Finset.Icc (-(Q : ℤ)) (Q : ℤ)).map emb := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq, Finset.mem_map, emb,
      Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨⟨hlo, hhi⟩, ⟨q, hq⟩⟩ ↦ ⟨q, ⟨?_, ?_⟩, hq.symm⟩, fun ⟨q, ⟨hqlo, hqhi⟩, hq⟩ ↦ ?_⟩
    · have hlt_mul : (M : ℤ) * (-((Q : ℤ) + 1)) < (M : ℤ) * q := by linarith
      have hlt_q : -((Q : ℤ) + 1) < q := (mul_lt_mul_iff_right₀ hM_pos).mp hlt_mul
      omega
    · have hlt_mul : (M : ℤ) * q < (M : ℤ) * ((Q : ℤ) + 1) := by linarith
      have hlt_q : q < (Q : ℤ) + 1 := (mul_lt_mul_iff_right₀ hM_pos).mp hlt_mul
      omega
    · subst hq
      have hQM : (M : ℤ) * (Q : ℤ) ≤ (B : ℤ) := by
        exact_mod_cast Nat.mul_div_le B M
      refine ⟨⟨?_, ?_⟩, ⟨q, rfl⟩⟩
      · have hmul : (M : ℤ) * (-(Q : ℤ)) ≤ (M : ℤ) * q :=
          mul_le_mul_of_nonneg_left hqlo hM_pos.le
        linarith
      · exact (mul_le_mul_of_nonneg_left hqhi hM_pos.le).trans hQM
  rw [heq, Finset.card_map, card_Icc_neg_natCast]

/-- For every positive natural modulus $M > 0$, the lattice of multiples
$\{h \in \mathbb{Z} \mid M \mid h\}$ has symmetric-window asymptotic density $1 / M$. -/
theorem hasIntAsymptoticDensity_natCast_dvd {M : ℕ} (hM : 0 < M) :
    HasIntAsymptoticDensity {h : ℤ | (M : ℤ) ∣ h} (1 / (M : ℝ)) := by
  classical
  rw [hasIntAsymptoticDensity_iff, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun B ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [intWindowDensity_eq_card_filter_div, card_Icc_filter_natCast_dvd hM B]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hden_pos : (0 : ℝ) < 2 * (B : ℝ) + 1 := by positivity
  have hdiff : (((2 * (B / M) + 1 : ℕ) : ℝ) / (2 * (B : ℝ) + 1)) - 1 / (M : ℝ) =
      (((2 * (B / M) + 1 : ℕ) : ℝ) * M - (2 * (B : ℝ) + 1)) / ((2 * (B : ℝ) + 1) * M) := by
    field_simp
  rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hden_pos hM_pos)]
  have hdm := Nat.div_add_mod B M
  have hrem : B % M < M := Nat.mod_lt B hM
  have hnum_abs : |((2 * (B / M) + 1 : ℕ) : ℝ) * M - (2 * (B : ℝ) + 1)| ≤ M := by
    have hdm_r : (M : ℝ) * ((B / M : ℕ) : ℝ) + ((B % M : ℕ) : ℝ) = (B : ℝ) := by
      exact_mod_cast hdm
    have hrem_r : ((B % M : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by
      exact_mod_cast hrem
    have hrem_nn : (0 : ℝ) ≤ ((B % M : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    push_cast
    constructor <;> linarith
  calc
    |((2 * (B / M) + 1 : ℕ) : ℝ) * M - (2 * (B : ℝ) + 1)| / ((2 * (B : ℝ) + 1) * M)
        ≤ (M : ℝ) / ((2 * (B : ℝ) + 1) * M) :=
      div_le_div_of_nonneg_right hnum_abs (mul_pos hden_pos hM_pos).le
    _ = 1 / (2 * (B : ℝ) + 1) := by field_simp
    _ ≤ 1 / ((B : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Density of admissible integer shifts: for every $k \ge 2$, the set
$\{h \in \mathbb{Z} \mid M_k \mid h\}$ has symmetric-window asymptotic density $1 / M_k$. -/
theorem hasIntAsymptoticDensity_mdoModulus_dvd {k : ℕ} (hk : 2 ≤ k) :
    HasIntAsymptoticDensity {h : ℤ | (mdoModulus k : ℤ) ∣ h} (1 / (mdoModulus k : ℝ)) :=
  hasIntAsymptoticDensity_natCast_dvd (mdoModulus_pos hk)

/-- Density of admissible nonnegative shifts: for every $k \ge 2$, the set
$\{h \in \mathbb{N} \mid M_k \mid h\}$ has asymptotic natural density $1 / M_k$. -/
theorem hasAsymptoticDensity_nat_mdoModulus_dvd {k : ℕ} (hk : 2 ≤ k) :
    ProbabilityTheory.HasAsymptoticDensity {h : ℕ | mdoModulus k ∣ h} (1 / (mdoModulus k : ℝ)) := by
  have hset : {h : ℕ | mdoModulus k ∣ h} = {h : ℕ | h % mdoModulus k = 0 % mdoModulus k} := by
    ext h
    simp [Nat.dvd_iff_mod_eq_zero]
  rw [hset]
  exact ProbabilityTheory.hasAsymptoticDensity_mod (mdoModulus_pos hk).ne' 0

/-- The asymptotic density $d_k = 1 / M_k \in \mathbb{R}$ of shifts permitted by the modular
divisibility obstruction at exponent $k$. -/
noncomputable def shiftDensity (k : ℕ) : ℝ := 1 / (mdoModulus k : ℝ)

/-- Unfolding formula for `Papers.arxiv_2512_00551.shiftDensity`. -/
lemma shiftDensity_def (k : ℕ) : shiftDensity k = 1 / (mdoModulus k : ℝ) := by
  unfold shiftDensity
  rfl

/-- For every $k \in \mathbb{N}$, the shift density $d_k$ is nonnegative. -/
lemma shiftDensity_nonneg (k : ℕ) : 0 ≤ shiftDensity k := by
  rw [shiftDensity_def]
  positivity

/-- For every $k \ge 2$, the shift density $d_k = 1 / M_k$ is strictly positive. -/
theorem shiftDensity_pos {k : ℕ} (hk : 2 ≤ k) : 0 < shiftDensity k := by
  rw [shiftDensity_def]
  exact one_div_pos.mpr (Nat.cast_pos.mpr (mdoModulus_pos hk))

/-- For every $k \ge 2$, the shift density satisfies $d_k \le 1 / 2$. -/
theorem shiftDensity_le_half {k : ℕ} (hk : 2 ≤ k) : shiftDensity k ≤ 1 / 2 := by
  rw [shiftDensity_def]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast two_le_mdoModulus hk)

/-! ### Excluded progressions in $k$ and even exponents -/

/-- Forbidden arithmetic progression of exponents: if $k \ge 2$, $p$ is a prime not dividing the
shift $h = (c + d) - (a + b)$, and $(p - 1) \mid (k - 1)$, then $a^k + b^k \ne c^k + d^k$. -/
theorem not_pow_add_eq_of_prime_not_dvd_shift {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    {a b c d h : ℤ} (hndvd : ¬ (p : ℤ) ∣ h) (hdvd : (p - 1) ∣ (k - 1))
    (hh : h = (c + d) - (a + b)) :
    a ^ k + b ^ k ≠ c ^ k + d ^ k := by
  intro hpow
  have hp_mem : p ∈ mdoPrimes k := (mem_mdoPrimes_iff hk).mpr ⟨hp, hdvd⟩
  exact hndvd (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mdoModulus_of_mem_mdoPrimes hp_mem))
    (mdoModulus_dvd_shift hk hpow hh))

/-- If $3 \nmid h$ for $h = (c + d) - (a + b)$, then no integer solution to
$a^k + b^k = c^k + d^k$ exists for any odd exponent $k \in \mathbb{N}$. -/
theorem not_odd_pow_add_eq_of_three_not_dvd_shift {k : ℕ} (hk : Odd k)
    {a b c d h : ℤ} (hndvd : ¬ (3 : ℤ) ∣ h) (hh : h = (c + d) - (a + b)) :
    a ^ k + b ^ k ≠ c ^ k + d ^ k := by
  obtain ⟨m, rfl⟩ := hk
  rcases eq_or_ne m 0 with rfl | hm
  · intro hpow
    simp only [mul_zero, zero_add, pow_one] at hpow
    have hh0 : h = 0 := by omega
    exact hndvd (hh0 ▸ dvd_zero 3)
  · exact not_pow_add_eq_of_prime_not_dvd_shift (by omega) Nat.prime_three hndvd ⟨m, by omega⟩ hh

/-- For every even exponent $k \ge 2$, the prime set $\mathcal{P}_k$ reduces to $\{2\}$. -/
theorem mdoPrimes_of_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k) : mdoPrimes k = {2} := by
  ext p
  rw [mem_mdoPrimes_iff hk, Finset.mem_singleton]
  refine ⟨fun ⟨hp, hdvd⟩ ↦ ?_, fun hp ↦ hp ▸ ⟨Nat.prime_two, one_dvd _⟩⟩
  by_contra hp2
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨m, hm⟩ := hp_odd
  have h2dvd : 2 ∣ p - 1 := ⟨m, by omega⟩
  have h2k : 2 ∣ k - 1 := dvd_trans h2dvd hdvd
  obtain ⟨r, rfl⟩ := heven
  omega

/-- For every even exponent $k \ge 2$, the modulus $M_k$ equals $2$. -/
theorem mdoModulus_of_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k) : mdoModulus k = 2 := by
  rw [mdoModulus_def, mdoPrimes_of_even hk heven, Finset.prod_singleton]

/-- For every even exponent $k \ge 2$, the admissible-shift density $d_k$ equals $1 / 2$. -/
theorem shiftDensity_of_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k) : shiftDensity k = 1 / 2 := by
  rw [shiftDensity_def, mdoModulus_of_even hk heven]
  norm_num

/-! ### Odd-exponent table ($3 \le k \le 19$) and rapid-growth benchmarks ($k = 61, 841$) -/

/-- At $k = 3$, $\mathcal{P}_3 = \{2, 3\}$. -/
@[simp, grind =]
theorem mdoPrimes_three : mdoPrimes 3 = {2, 3} := by decide

/-- At $k = 3$, $M_3 = 6$. -/
@[simp, grind =]
theorem mdoModulus_three : mdoModulus 3 = 6 := by decide

/-- At $k = 5$, $\mathcal{P}_5 = \{2, 3, 5\}$. -/
@[simp, grind =]
theorem mdoPrimes_five : mdoPrimes 5 = {2, 3, 5} := by decide

/-- At $k = 5$, $M_5 = 30$. -/
@[simp, grind =]
theorem mdoModulus_five : mdoModulus 5 = 30 := by decide

/-- At $k = 7$, $\mathcal{P}_7 = \{2, 3, 7\}$. -/
@[simp, grind =]
theorem mdoPrimes_seven : mdoPrimes 7 = {2, 3, 7} := by decide

/-- At $k = 7$, $M_7 = 42$. -/
@[simp, grind =]
theorem mdoModulus_seven : mdoModulus 7 = 42 := by decide

/-- At $k = 9$, $\mathcal{P}_9 = \{2, 3, 5\}$. -/
@[simp, grind =]
theorem mdoPrimes_nine : mdoPrimes 9 = {2, 3, 5} := by decide

/-- At $k = 9$, $M_9 = 30$. -/
@[simp, grind =]
theorem mdoModulus_nine : mdoModulus 9 = 30 := by decide

/-- At $k = 11$, $\mathcal{P}_{11} = \{2, 3, 11\}$. -/
@[simp, grind =]
theorem mdoPrimes_eleven : mdoPrimes 11 = {2, 3, 11} := by decide

/-- At $k = 11$, $M_{11} = 66$. -/
@[simp, grind =]
theorem mdoModulus_eleven : mdoModulus 11 = 66 := by decide

/-- At $k = 13$, $\mathcal{P}_{13} = \{2, 3, 5, 7, 13\}$. -/
@[simp, grind =]
theorem mdoPrimes_thirteen : mdoPrimes 13 = {2, 3, 5, 7, 13} := by decide

/-- At $k = 13$, $M_{13} = 2730$. -/
@[simp, grind =]
theorem mdoModulus_thirteen : mdoModulus 13 = 2730 := by decide

/-- At $k = 15$, $\mathcal{P}_{15} = \{2, 3\}$. -/
@[simp, grind =]
theorem mdoPrimes_fifteen : mdoPrimes 15 = {2, 3} := by decide

/-- At $k = 15$, $M_{15} = 6$. -/
@[simp, grind =]
theorem mdoModulus_fifteen : mdoModulus 15 = 6 := by decide

/-- At $k = 17$, $\mathcal{P}_{17} = \{2, 3, 5, 17\}$. -/
@[simp, grind =]
theorem mdoPrimes_seventeen : mdoPrimes 17 = {2, 3, 5, 17} := by decide

/-- At $k = 17$, $M_{17} = 510$. -/
@[simp, grind =]
theorem mdoModulus_seventeen : mdoModulus 17 = 510 := by decide

/-- At $k = 19$, $\mathcal{P}_{19} = \{2, 3, 7, 19\}$. -/
@[simp, grind =]
theorem mdoPrimes_nineteen : mdoPrimes 19 = {2, 3, 7, 19} := by decide

/-- At $k = 19$, $M_{19} = 798$. -/
@[simp, grind =]
theorem mdoModulus_nineteen : mdoModulus 19 = 798 := by decide

/-- At $k = 61$ ($k - 1 = 60$), $\mathcal{P}_{61} = \{2, 3, 5, 7, 11, 13, 31, 61\}$. -/
@[simp, grind =]
theorem mdoPrimes_61 : mdoPrimes 61 = {2, 3, 5, 7, 11, 13, 31, 61} := by decide

/-- At $k = 61$, $M_{61} = 56786730$. -/
@[simp, grind =]
theorem mdoModulus_61 : mdoModulus 61 = 56786730 := by decide

/-- Any integer solution to $a^{61} + b^{61} = c^{61} + d^{61}$ with nonzero shift
$h = (c + d) - (a + b) \ne 0$ satisfies $|h| \ge 56786730$. -/
theorem natAbs_shift_ge_of_pow_61 {a b c d h : ℤ}
    (hpow : a ^ 61 + b ^ 61 = c ^ 61 + d ^ 61) (hh : h = (c + d) - (a + b)) (hne : h ≠ 0) :
    56786730 ≤ h.natAbs := by
  simpa only [mdoModulus_61] using mdoModulus_le_natAbs_shift_of_ne_zero (by decide) hpow hh hne

private lemma mem_mdoPrimes_841 {p : ℕ} (hp : p.Prime) (hdvd : (p - 1) ∣ 840) :
    p ∈ mdoPrimes 841 :=
  (mem_mdoPrimes_iff (by norm_num)).mpr ⟨hp, hdvd⟩

/-- At $k = 841$ ($k - 1 = 840$), the modulus $M_{841}$ strictly exceeds $10^{21}$. -/
theorem ten_pow_21_lt_mdoModulus_841 : 10 ^ 21 < mdoModulus 841 := by
  let S : Finset ℕ := {2, 3, 5, 7, 11, 13, 29, 31, 41, 43, 61, 71, 211, 281, 421}
  have hsub : S ⊆ mdoPrimes 841 := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;>
      exact mem_mdoPrimes_841 (by norm_num) (by norm_num)
  have hprod_le : ∏ p ∈ S, p ≤ mdoModulus 841 := by
    rw [mdoModulus_def]
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun p hp _ ↦ (prime_of_mem_mdoPrimes hp).one_le)
  have hprod_gt : 10 ^ 21 < ∏ p ∈ S, p := by
    dsimp only [S]
    norm_num
  exact hprod_gt.trans_le hprod_le

/-- Any integer solution to $a^{841} + b^{841} = c^{841} + d^{841}$ with nonzero shift
$h = (c + d) - (a + b) \ne 0$ satisfies $|h| > 10^{21}$. -/
theorem natAbs_shift_gt_ten_pow_21_of_pow_841 {a b c d h : ℤ}
    (hpow : a ^ 841 + b ^ 841 = c ^ 841 + d ^ 841) (hh : h = (c + d) - (a + b)) (hne : h ≠ 0) :
    10 ^ 21 < h.natAbs :=
  ten_pow_21_lt_mdoModulus_841.trans_le
    (mdoModulus_le_natAbs_shift_of_ne_zero (by norm_num) hpow hh hne)

/-! ### Unboundedness of $M_k$ and oscillation of shift densities -/

/-- When $k - 1 = m \cdot \mathrm{lcm}(1, \dots, n)$ with $m \ge 1$, every prime $p \le n + 1$
belongs to $\mathcal{P}_k$. -/
theorem primes_subset_mdoPrimes_mul_lcmUpto {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (Finset.range (n + 2)).filter Nat.Prime ⊆ mdoPrimes (m * Nat.lcmUpto n + 1) := by
  have hlcm_pos : 0 < Nat.lcmUpto n := Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero n)
  have hk : 2 ≤ m * Nat.lcmUpto n + 1 := by
    have hmul : 1 ≤ m * Nat.lcmUpto n := Nat.mul_pos hm hlcm_pos
    omega
  intro p hp
  rw [Finset.mem_filter, Finset.mem_range] at hp
  rw [mem_mdoPrimes_iff hk]
  have hp2 : 2 ≤ p := hp.2.two_le
  refine ⟨hp.2, ?_⟩
  rw [Nat.add_sub_cancel]
  exact dvd_mul_of_dvd_right (Nat.dvd_lcmUpto (by omega) (by omega)) m

/-- When $m \ge 1$, the primorial $\prod_{p \le n + 1} p$ is bounded above by
$M_{m \cdot \mathrm{lcm}(1, \dots, n) + 1}$ for every $n \in \mathbb{N}$. -/
theorem prod_primes_le_mdoModulus_mul_lcmUpto {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (∏ p ∈ (Finset.range (n + 2)).filter Nat.Prime, p) ≤ mdoModulus (m * Nat.lcmUpto n + 1) := by
  rw [mdoModulus_def]
  exact Finset.prod_le_prod_of_subset_of_one_le (primes_subset_mdoPrimes_mul_lcmUpto hm n)
    (fun p hp _ ↦ (prime_of_mem_mdoPrimes hp).one_le)

private lemma succ_le_prod_primes_upto (n : ℕ) :
    n + 1 ≤ ∏ p ∈ (Finset.range (n + 2)).filter Nat.Prime, p := by
  let P := ∏ p ∈ (Finset.range (n + 2)).filter Nat.Prime, p
  by_contra hlt
  push Not at hlt
  have hP_pos : 0 < P := Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp hp).2.pos
  let q := (P + 1).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_succ : q ∣ P + 1 := Nat.minFac_dvd (P + 1)
  have hq_le : q ≤ P + 1 := Nat.minFac_le (by omega)
  have hq_mem : q ∈ (Finset.range (n + 2)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq_prime⟩
  have hq_dvd_P : q ∣ P := Finset.dvd_prod_of_mem _ hq_mem
  have hq_dvd_one : q ∣ 1 := (Nat.dvd_add_right hq_dvd_P).mp hq_dvd_succ
  exact hq_prime.not_dvd_one hq_dvd_one

/-- For every multiplier $m \ge 1$, the sequence
$n \mapsto M_{m \cdot \mathrm{lcm}(1, \dots, n) + 1}$ tends to $+\infty$ as $n \to \infty$. -/
theorem tendsto_mdoModulus_mul_lcmUpto_atTop {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun n ↦ mdoModulus (m * Nat.lcmUpto n + 1)) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono
    (fun n ↦ (Nat.le_succ n).trans ((succ_le_prod_primes_upto n).trans
      (prod_primes_le_mdoModulus_mul_lcmUpto hm n)))
    Filter.tendsto_id

/-- For every bound $B \in \mathbb{N}$, there exists an exponent $k \ge 2$ with $B \le M_k$. -/
theorem exists_mdoModulus_ge (B : ℕ) : ∃ k ≥ 2, B ≤ mdoModulus k := by
  let n := B + 1
  have hlcm_pos : 0 < Nat.lcmUpto n := Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero n)
  refine ⟨1 * Nat.lcmUpto n + 1, by omega, ?_⟩
  calc
    B ≤ n + 1 := by omega
    _ ≤ ∏ p ∈ (Finset.range (n + 2)).filter Nat.Prime, p := succ_le_prod_primes_upto n
    _ ≤ mdoModulus (1 * Nat.lcmUpto n + 1) :=
      prod_primes_le_mdoModulus_mul_lcmUpto le_rfl n

/-- The set of moduli $\{M_k : k \in \mathbb{N}\}$ is unbounded above. -/
theorem not_bddAbove_range_mdoModulus : ¬ BddAbove (Set.range mdoModulus) := by
  rintro ⟨B, hB⟩
  obtain ⟨k, _, hk⟩ := exists_mdoModulus_ge (B + 1)
  have hle : mdoModulus k ≤ B := hB ⟨k, rfl⟩
  omega

/-- `Papers.arxiv_2512_00551.shiftDensity` is bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_le_shiftDensity :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop shiftDensity := by
  refine ⟨1 / 2, Filter.eventually_map.mpr ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk using shiftDensity_le_half hk

/-- `Papers.arxiv_2512_00551.shiftDensity` is cobounded under `≤` along `Filter.atTop`. -/
theorem isCoboundedUnder_le_shiftDensity :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop shiftDensity :=
  (Filter.isBoundedUnder_of ⟨0, fun k ↦ shiftDensity_nonneg k⟩).isCobounded_le

/-- `Papers.arxiv_2512_00551.shiftDensity` is bounded below along `Filter.atTop`. -/
theorem isBoundedUnder_ge_shiftDensity :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop shiftDensity :=
  Filter.isBoundedUnder_of ⟨0, fun k ↦ shiftDensity_nonneg k⟩

/-- `Papers.arxiv_2512_00551.shiftDensity` is cobounded under `≥` along `Filter.atTop`. -/
theorem isCoboundedUnder_ge_shiftDensity :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop shiftDensity :=
  isBoundedUnder_le_shiftDensity.isCobounded_ge

/-- The upper limit of admissible-shift densities satisfies $\limsup_{k \to \infty} d_k = 1 / 2$. -/
theorem limsup_shiftDensity : Filter.limsup shiftDensity Filter.atTop = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · refine Filter.limsup_le_of_le isCoboundedUnder_le_shiftDensity ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk using shiftDensity_le_half hk
  · have hfreq : ∃ᶠ k in Filter.atTop, (1 / 2 : ℝ) ≤ shiftDensity k := by
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨2 * (N + 1), by omega, ?_⟩
      rw [shiftDensity_of_even (by omega) ⟨N + 1, by ring⟩]
    exact Filter.le_limsup_of_frequently_le hfreq isBoundedUnder_le_shiftDensity

/-- The lower limit of admissible-shift densities satisfies $\liminf_{k \to \infty} d_k = 0$. -/
theorem liminf_shiftDensity : Filter.liminf shiftDensity Filter.atTop = 0 := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hfreq : ∃ᶠ k in Filter.atTop, shiftDensity k ≤ ε := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨B, hB⟩ := exists_nat_gt (1 / ε)
      let n := max N B + 1
      have hlcm_pos : 0 < Nat.lcmUpto n := Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero n)
      let k := n * Nat.lcmUpto n + 1
      have hk_ge_N : N ≤ k := by
        have h1 : n ≤ n * Nat.lcmUpto n := Nat.le_mul_of_pos_right n hlcm_pos
        have h2 : N ≤ max N B := le_max_left N B
        omega
      refine ⟨k, hk_ge_N, ?_⟩
      have hB_le_n : B + 1 ≤ n + 1 := by
        have h2 : B ≤ max N B := le_max_right N B
        omega
      have hM_ge : B + 1 ≤ mdoModulus k :=
        hB_le_n.trans ((succ_le_prod_primes_upto n).trans
          (prod_primes_le_mdoModulus_mul_lcmUpto (by omega) n))
      have hM_gt : 1 / ε < (mdoModulus k : ℝ) := by
        refine hB.trans (lt_of_lt_of_le ?_ (Nat.cast_le.mpr hM_ge))
        exact_mod_cast Nat.lt_succ_self B
      rw [shiftDensity_def]
      exact (one_div_le (lt_trans (one_div_pos.mpr hε) hM_gt) hε).mpr hM_gt.le
    exact Filter.liminf_le_of_frequently_le hfreq isBoundedUnder_ge_shiftDensity
  · exact Filter.le_liminf_of_le isCoboundedUnder_ge_shiftDensity
      (Filter.Eventually.of_forall shiftDensity_nonneg)

/-! ### Classical taxicab witnesses ($k = 3$ and $k = 4$) -/

/-- The first order-$3$ taxicab identity $1^3 + 12^3 = 9^3 + 10^3 = 1729$ has shift
$(9 + 10) - (1 + 12) = 6 = M_3$. -/
theorem taxicab_three_witness :
    (1 : ℕ) ^ 3 + 12 ^ 3 = 1729 ∧
      (9 : ℕ) ^ 3 + 10 ^ 3 = 1729 ∧
      ((9 : ℤ) + 10) - (1 + 12) = (mdoModulus 3 : ℤ) := by
  simp only [mdoModulus_three]
  norm_num

/-- The first order-$4$ taxicab identity $59^4 + 158^4 = 133^4 + 134^4 = 635318657$ has shift
$(133 + 134) - (59 + 158) = 50$, which is divisible by $M_4 = 2$. -/
theorem taxicab_four_witness :
    (59 : ℕ) ^ 4 + 158 ^ 4 = 635318657 ∧
      (133 : ℕ) ^ 4 + 134 ^ 4 = 635318657 ∧
      ((133 : ℤ) + 134) - (59 + 158) = 50 ∧
      (mdoModulus 4 : ℤ) ∣ 50 := by
  have hm4 : mdoModulus 4 = 2 := mdoModulus_of_even (by decide) ⟨2, rfl⟩
  rw [hm4]
  norm_num

end Papers.arxiv_2512_00551
