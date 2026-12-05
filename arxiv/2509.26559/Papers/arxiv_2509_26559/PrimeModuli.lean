module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Sriram, A. David Christopher,
   "Congruences Relating Regular Partition Functions, a Genearalised Tau Function and Partition
   Function Weighted Composition Sums", arXiv:2509.26559, https://arxiv.org/abs/2509.26559.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26559.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Multiplicity
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Prime-Modulus Congruences for $\tau_k(n + 1)$ and $R_p(n)$

This module formalizes Subsection 3.3 and the prime-modulus regular partition congruence of
Subsection 3.4 of S. Sriram and A. David Christopher, *Congruences Relating Regular Partition
Functions, a Genearalised Tau Function and Partition Function Weighted Composition Sums*
(`arXiv:2509.26559`), proved under standard Lean axioms:

1. **Prime-power parameter $\tau_{p^s}(n + 1) \pmod p$**: the prime-power binomial divisibility
   $\binom{p^s}{t} \equiv 0 \pmod p$ for $1 \le t \le p^s - 1$, the dilated Euler pentagonal
   coefficient formula for $\prod_{m=1}^{\infty}(1 - X^{p^s m})$, and both the `pentagonal`
   piecewise form and the explicit $p^s(3t^2 \mp t)/2$ form of $\tau_{p^s}(n + 1) \pmod p$.
2. **$p$-adic valuations and binomial congruences modulo $p$**: exact $p$-adic valuations
   $\vartheta_p(k!) = 0$ and $\vartheta_p((2p)(2p - 1)\cdots(2p - k + 1)) = 1$ (for odd prime $p$
   and $1 \le k \le p - 1$), together with the modulo-$p$ binomial congruences for $\binom{2p}{k}$,
   $\binom{2p}{p}$, $\binom{2p + 1}{r}$, $\binom{2p + 1}{p}$, and $\binom{p^2 + 1}{k}$.
3. **Sharp congruences for $\tau_{2p}(n + 1)$, $\tau_{2p + 1}(n + 1)$, and $\tau_{p^2 + 1}(n + 1)$
   modulo $p$**: characteristic-$p$ power series reductions and pentagonal convolution sums for all
   primes $p$, together with the vanishing corollary $\tau_{2p}(n + 1) \equiv 0 \pmod p$ when
   $p \nmid n$.
4. **Low-order polynomial formulas and counterexamples to the unshifted $n + 1$ statements**:
   exact polynomial formulas for $\tau_k(2)$, $\tau_k(3)$, and $\tau_k(4)$, explicit values
   $\tau_6(4) = 10$, $\tau_7(3) = 14$, $\tau_7(4) = 7$, $\tau_{10}(3) = 35$, and
   $\tau_{10}(4) = -30$, and counterexamples at the odd prime $p = 3$ refuting the unshifted
   $n + 1 = \dots$ / $p \nmid n + 1$ formulations.
5. **Prime-regular partition congruence $R_p(n) \equiv \tau_{p - 1}(n + 1) \pmod p$**: the binomial
   alternating congruence $\binom{p - 1}{k} \equiv (-1)^k \pmod p$, the generating-series identity
   in $(\mathbb{Z}/p\mathbb{Z})\llbracket X \rrbracket$, and the coefficient congruence for all
   primes $p$ and $n \in \mathbb{N}$.

## Main declarations

- `Papers.«arxiv-2509.26559».choose_prime_pow_modEq_zero`,
  `Papers.«arxiv-2509.26559».tauGen_prime_pow_succ_modEq`,
  `Papers.«arxiv-2509.26559».tauGen_prime_pow_succ_modEq_pm`,
  `Papers.«arxiv-2509.26559».tauGen_prime_succ_modEq_eulerOmega`:
  prime-power binomial divisibility and $\tau_{p^s}(n + 1) \pmod p$.
- `Papers.«arxiv-2509.26559».padicExponent_factorial_eq_zero`,
  `Papers.«arxiv-2509.26559».padicExponent_descFactorial_two_mul_prime`,
  `Papers.«arxiv-2509.26559».choose_two_mul_prime_modEq_zero`,
  `Papers.«arxiv-2509.26559».choose_two_mul_prime_self_modEq`,
  `Papers.«arxiv-2509.26559».choose_two_mul_prime_add_one_modEq_zero`,
  `Papers.«arxiv-2509.26559».choose_two_mul_prime_add_one_self_modEq`,
  `Papers.«arxiv-2509.26559».choose_prime_sq_add_one_modEq_zero`:
  $p$-adic valuation lemmas and binomial congruences modulo $p$.
- `Papers.«arxiv-2509.26559».tauGen_two_mul_prime_succ_modEq`,
  `Papers.«arxiv-2509.26559».tauGen_two_mul_prime_succ_modEq_zero`,
  `Papers.«arxiv-2509.26559».tauGen_two_mul_prime_add_one_succ_modEq`,
  `Papers.«arxiv-2509.26559».tauGen_prime_sq_add_one_succ_modEq`:
  sharp repaired pentagonal-sum congruences modulo $p$ (generalized from odd primes to all primes)
  and the $p \nmid n$ vanishing corollary for $\tau_{2p}(n + 1)$.
- `Papers.«arxiv-2509.26559».not_tauGen_two_mul_prime_succ_unshifted`,
  `Papers.«arxiv-2509.26559».not_tauGen_two_mul_prime_corollary_unshifted`,
  `Papers.«arxiv-2509.26559».not_tauGen_two_mul_prime_add_one_succ_unshifted`,
  `Papers.«arxiv-2509.26559».not_tauGen_prime_sq_add_one_succ_unshifted`:
  counterexamples at the odd prime $p = 3$ refuting the unshifted $n + 1$ statements.
- `Papers.«arxiv-2509.26559».choose_prime_sub_one_modEq`,
  `Papers.«arxiv-2509.26559».regularPartitionSeries_prime_zmod`,
  `Papers.«arxiv-2509.26559».regularPartitionCount_prime_modEq_tauGen`:
  binomial congruence for $\binom{p - 1}{k}$ and $R_p(n) \equiv \tau_{p - 1}(n + 1) \pmod p$.

## Source correspondence

Source file: `manuscript-new.tex`:

- Subsection 3.3 (lines 765–905):
  - Theorem 3.24 (`\label{tau-prime-modulo}`, lines 767–795): `choose_prime_pow_modEq_zero`,
    `coeff_expand_pentagonalSeries`, `tauGen_prime_pow_succ_modEq`,
    `tauGen_prime_pow_succ_modEq_pm`, `tauGen_prime_succ_modEq_eulerOmega`.
  - Definition 3.25 and binomial congruences (lines 796–895):
    `padicExponent_factorial_eq_zero`, `padicExponent_descFactorial_two_mul_prime`,
    `choose_two_mul_prime_modEq_zero`, `choose_two_mul_prime_self_modEq`,
    `choose_two_mul_prime_add_one_modEq_zero`, `choose_two_mul_prime_add_one_self_modEq`,
    `choose_prime_sq_add_one_modEq_zero`.
  - Theorem 3.26 and Corollary 3.27 on $\tau_{2p}(n + 1)$ (lines 799–833):
    `pentagonalSeries_pow_two_mul_prime_zmod`, `coeff_expand_pentagonalSeries_sq`,
    `tauGen_two_mul_prime_succ_modEq`, `tauGen_two_mul_prime_succ_modEq_zero`,
    `not_tauGen_two_mul_prime_succ_unshifted`, `not_tauGen_two_mul_prime_corollary_unshifted`.
  - Theorem 3.28 on $\tau_{2p + 1}(n + 1)$ (lines 834–873):
    `pentagonalSeries_pow_two_mul_prime_add_one_zmod`, `coeff_pentagonalSeries_mul_expand_sq`,
    `tauGen_two_mul_prime_add_one_succ_modEq`, `not_tauGen_two_mul_prime_add_one_succ_unshifted`.
  - Theorem 3.29 on $\tau_{p^2 + 1}(n + 1)$ (lines 874–905):
    `pentagonalSeries_pow_prime_sq_add_one_zmod`, `coeff_pentagonalSeries_mul_expand`,
    `tauGen_prime_sq_add_one_succ_modEq`, `not_tauGen_prime_sq_add_one_succ_unshifted`.
- Subsection 3.4, Theorem 3.32 on $R_p(n) \pmod p$ (lines 957–975):
  `choose_prime_sub_one_modEq`, `regularPartitionSeries_prime_zmod`,
  `regularPartitionCount_prime_modEq_tauGen`.
-/

public section

open scoped Finset PowerSeries

namespace Papers.arxiv_2509_26559

/-! ### 1. Characteristic-$p$ Power Series Bridge and $\tau_{p^s}(n + 1) \pmod p$ -/

private lemma intCast_coeff_zmod (p : ℕ) (f : ℤ⟦X⟧) (n : ℕ) :
    ((f.coeff n : ℤ) : ZMod p) = (f.map (Int.castRingHom (ZMod p))).coeff n := by
  rw [PowerSeries.coeff_map, Int.coe_castRingHom]

private lemma cast_tauGen_natCast_succ_zmod (p k n : ℕ) :
    (tauGen (k : ℤ) (n + 1) : ZMod p) =
      ((PowerSeries.pentagonalSeries (ZMod p)) ^ k).coeff n := by
  rw [tauGen_succ, tauGenUnitSeries_natCast, intCast_coeff_zmod,
    map_pow, PowerSeries.map_pentagonalSeries]

/-- For every prime $p$, natural number $s$, and index $t$ with $1 \le t \le p^s - 1$, the binomial
coefficient $\binom{p^s}{t}$ is divisible by $p$. -/
theorem choose_prime_pow_modEq_zero {p s t : ℕ} (hp : p.Prime) (ht1 : 1 ≤ t)
    (ht2 : t ≤ p ^ s - 1) :
    Nat.choose (p ^ s) t ≡ 0 [MOD p] := by
  have hps : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
  exact Nat.modEq_zero_iff_dvd.mpr (hp.dvd_choose_pow (by omega) (by omega))

section PrimePowPiecewise

attribute [local instance 10] Classical.propDecidable

/-- Explicit $n$-th coefficient of the dilated Euler pentagonal series
$\prod_{m=1}^{\infty} (1 - X^{d m}) \in \mathbb{Z}\llbracket X \rrbracket$ for $d \ge 1$: it equals
$(-1)^z$ when $n = d \cdot \mathrm{pentagonal}(z)$ and $0$ otherwise. -/
theorem coeff_expand_pentagonalSeries {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (PowerSeries.expand d (by omega) (PowerSeries.pentagonalSeries ℤ)).coeff n =
      if h : ∃ z : ℤ, n = d * pentagonal z then (Int.negOnePow h.choose : ℤ) else 0 := by
  rw [PowerSeries.coeff_expand]
  by_cases h : ∃ z : ℤ, n = d * pentagonal z
  · let z : ℤ := h.choose
    have hz : n = d * pentagonal z := h.choose_spec
    have hdvd : d ∣ n := ⟨pentagonal z, hz⟩
    rw [ite_eq_left hdvd, dite_eq_left h]
    have hdiv : n / d = pentagonal z := by
      rw [hz, Nat.mul_div_right _ (by omega)]
    rw [hdiv, PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id]
  · rw [dite_eq_right h]
    by_cases hdvd : d ∣ n
    · rw [ite_eq_left hdvd]
      refine PowerSeries.coeff_pentagonalSeries_eq_zero ℤ ?_
      rintro ⟨z, hz⟩
      exact h ⟨z, by rw [hz, Nat.mul_div_cancel' hdvd]⟩
    · rw [ite_eq_right hdvd]

/-- Prime-power parameter congruence for $\tau_{p^s}(n + 1)$ modulo $p$: for every prime $p$,
$s \ge 1$, and $n \in \mathbb{N}$, $\tau_{p^s}(n + 1) \equiv (-1)^z \pmod p$ if
$n = p^s \cdot \mathrm{pentagonal}(z)$ for some $z \in \mathbb{Z}$, and
$\tau_{p^s}(n + 1) \equiv 0 \pmod p$ otherwise. -/
theorem tauGen_prime_pow_succ_modEq {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (n : ℕ) :
    tauGen ((p ^ s : ℕ) : ℤ) (n + 1) ≡
      (if h : ∃ z : ℤ, n = p ^ s * pentagonal z then Int.negOnePow h.choose else 0)
        [ZMOD (p : ℤ)] := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff, cast_tauGen_natCast_succ_zmod,
    pentagonalSeries_pow_prime_pow_zmod p s hs]
  have hps : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
  rw [← coeff_expand_pentagonalSeries hps n, intCast_coeff_zmod,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]

end PrimePowPiecewise

/-- Explicit $p^s(3t^2 \mp t)/2$ form of the prime-power congruence for $\tau_{p^s}(n + 1)$ modulo
$p$ ($s \ge 1$). -/
theorem tauGen_prime_pow_succ_modEq_pm {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (n : ℕ) :
    (∀ t : ℕ, n = p ^ s * (t * (3 * t - 1) / 2) →
      tauGen ((p ^ s : ℕ) : ℤ) (n + 1) ≡ (-1 : ℤ) ^ t [ZMOD (p : ℤ)]) ∧
    (∀ t : ℕ, n = p ^ s * (t * (3 * t + 1) / 2) →
      tauGen ((p ^ s : ℕ) : ℤ) (n + 1) ≡ (-1 : ℤ) ^ t [ZMOD (p : ℤ)]) ∧
    ((∀ t : ℕ, n ≠ p ^ s * (t * (3 * t - 1) / 2) ∧ n ≠ p ^ s * (t * (3 * t + 1) / 2)) →
      tauGen ((p ^ s : ℕ) : ℤ) (n + 1) ≡ 0 [ZMOD (p : ℤ)]) := by
  classical
  have hbase := tauGen_prime_pow_succ_modEq hp hs n
  have hps_pos : 0 < p ^ s := pow_pos hp.pos s
  refine ⟨?_, ?_, ?_⟩
  · intro t hn
    have hex : ∃ z : ℤ, n = p ^ s * pentagonal z :=
      ⟨(t : ℤ), by rw [pentagonal_natCast_eq, hn]⟩
    refine hbase.trans ?_
    rw [dite_eq_left hex]
    have hchoose : hex.choose = (t : ℤ) := by
      apply pentagonal_injective
      have hmul : p ^ s * pentagonal hex.choose = p ^ s * pentagonal (t : ℤ) := by
        rw [← hex.choose_spec, hn, pentagonal_natCast_eq]
      exact Nat.eq_of_mul_eq_mul_left hps_pos hmul
    rw [hchoose, Int.coe_negOnePow_natCast]
  · intro t hn
    have hex : ∃ z : ℤ, n = p ^ s * pentagonal z :=
      ⟨-(t : ℤ), by rw [pentagonal_neg_natCast_eq, hn]⟩
    refine hbase.trans ?_
    rw [dite_eq_left hex]
    have hchoose : hex.choose = -(t : ℤ) := by
      apply pentagonal_injective
      have hmul : p ^ s * pentagonal hex.choose = p ^ s * pentagonal (-(t : ℤ)) := by
        rw [← hex.choose_spec, hn, pentagonal_neg_natCast_eq]
      exact Nat.eq_of_mul_eq_mul_left hps_pos hmul
    rw [hchoose, Int.negOnePow_neg, Int.coe_negOnePow_natCast]
  · intro hnone
    have hno : ¬ ∃ z : ℤ, n = p ^ s * pentagonal z := by
      rintro ⟨z, hz⟩
      obtain ⟨t, ht | ht⟩ := (mem_range_pentagonal_iff (pentagonal z)).mp ⟨z, rfl⟩
      · exact (hnone t).1 (by rw [hz, ht])
      · exact (hnone t).2 (by rw [hz, ht])
    refine hbase.trans ?_
    rw [dite_eq_right hno]

/-- Specialization at $s = 1$: for every prime $p$ and $n \in \mathbb{N}$,
$\tau_p(n + 1) \equiv \omega(n / p) \pmod p$ when $p \mid n$, and $0 \pmod p$ otherwise. -/
theorem tauGen_prime_succ_modEq_eulerOmega {p : ℕ} (hp : p.Prime) (n : ℕ) :
    tauGen (p : ℤ) (n + 1) ≡
      (if p ∣ n then eulerOmega (n / p) else 0) [ZMOD (p : ℤ)] := by
  classical
  have h1 := tauGen_prime_pow_succ_modEq hp (le_refl 1) n
  simp only [pow_one] at h1
  refine h1.trans ?_
  by_cases hdvd : p ∣ n
  · rw [ite_eq_left hdvd]
    by_cases h : ∃ z : ℤ, n = p * pentagonal z
    · let z : ℤ := h.choose
      have hz : n = p * pentagonal z := h.choose_spec
      rw [dite_eq_left h]
      have hdiv : n / p = pentagonal z := by
        rw [hz, Nat.mul_div_right _ hp.pos]
      rw [hdiv, eulerOmega_pentagonal]
    · rw [dite_eq_right h, eulerOmega_eq_zero]
      rintro ⟨z, hz⟩
      exact h ⟨z, by rw [hz, Nat.mul_div_cancel' hdvd]⟩
  · rw [ite_eq_right hdvd]
    have hno : ¬ ∃ z : ℤ, n = p * pentagonal z := fun ⟨z, hz⟩ ↦ hdvd ⟨pentagonal z, hz⟩
    rw [dite_eq_right hno]

/-! ### 2. $p$-adic Valuations and Binomial Congruences Modulo $p$ -/

/-- For a prime $p$ and $k \le p - 1$, the $p$-adic valuation $\vartheta_p(k!)$ vanishes. -/
theorem padicExponent_factorial_eq_zero {p k : ℕ} (hp : p.Prime) (hk : k ≤ p - 1) :
    padicValNat p k.factorial = 0 := by
  rw [padicValNat_eq_iff hp (Nat.factorial_pos k)]
  refine ⟨by simp, ?_⟩
  rw [pow_one, hp.dvd_factorial]
  have := hp.pos
  omega

/-- For an odd prime $p$ and $1 \le k \le p - 1$, the descending factorial
$(2p)(2p - 1)\cdots(2p - k + 1)$ has exact $p$-adic valuation $1$. -/
theorem padicExponent_descFactorial_two_mul_prime {p k : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hk1 : 1 ≤ k) (hk2 : k ≤ p - 1) :
    padicValNat p ((2 * p).descFactorial k) = 1 := by
  have hp2 : 2 < p := by
    have hp_ge := hp.two_le
    rcases hodd with ⟨t, rfl⟩
    omega
  have hpos : 1 ≤ (2 * p).descFactorial k :=
    Nat.pos_of_ne_zero (Nat.ne_zero_of_lt (Nat.descFactorial_pos.mpr (by omega)))
  rw [padicValNat_eq_iff hp hpos]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hfact : (2 * p).descFactorial (m + 1) = 2 * p * (2 * p - 1).descFactorial m := by
    rw [Nat.descFactorial_eq_prod_range, Finset.prod_range_succ', Nat.sub_zero, mul_comm]
    congr 1
    rw [Nat.descFactorial_eq_prod_range]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    omega
  rw [hfact, pow_one]
  refine ⟨⟨2 * (2 * p - 1).descFactorial m, by ring⟩, ?_⟩
  intro hdvd
  have hsq : p * p ∣ p * (2 * (2 * p - 1).descFactorial m) := by
    simpa [sq, mul_assoc, mul_left_comm] using hdvd
  have hp_dvd : p ∣ 2 * (2 * p - 1).descFactorial m :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp hsq
  rcases hp.dvd_mul.mp hp_dvd with hp2_dvd | hdesc_dvd
  · have := Nat.le_of_dvd (by decide) hp2_dvd
    omega
  · rw [Nat.descFactorial_eq_prod_range] at hdesc_dvd
    obtain ⟨i, hi, hidvd⟩ := Prime.exists_mem_finset_dvd hp.prime hdesc_dvd
    rw [Finset.mem_range] at hi
    obtain ⟨c, hc⟩ := hidvd
    rcases le_or_gt c 1 with hc1 | hc2
    · have hle : p * c ≤ p * 1 := Nat.mul_le_mul_left p hc1
      omega
    · have hge : p * 2 ≤ p * c := Nat.mul_le_mul_left p hc2
      omega

/-- For any prime $p$ and $1 \le k \le p - 1$, $\binom{2p}{k} \equiv 0 \pmod p$. -/
theorem choose_two_mul_prime_modEq_zero {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k)
    (hk2 : k ≤ p - 1) :
    Nat.choose (2 * p) k ≡ 0 [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * p) (k := k)
  have hk_lt : k < p := by have := hp.pos; omega
  rw [Nat.mul_mod_left, Nat.mod_eq_of_lt hk_lt,
    Nat.choose_eq_zero_of_lt (n := 0) (k := k) (by omega), zero_mul] at h
  exact h

/-- For any prime $p$, $\binom{2p}{p} \equiv 2 \pmod p$. -/
theorem choose_two_mul_prime_self_modEq {p : ℕ} (hp : p.Prime) :
    Nat.choose (2 * p) p ≡ 2 [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  simpa [mul_comm 2 p] using Choose.choose_mul_mul_modEq_choose_nat (p := p) (a := 2) (b := 1)

/-- For any prime $p$ and $2 \le r \le p - 1$, $\binom{2p + 1}{r} \equiv 0 \pmod p$. -/
theorem choose_two_mul_prime_add_one_modEq_zero {p r : ℕ} (hp : p.Prime) (hr1 : 2 ≤ r)
    (hr2 : r ≤ p - 1) :
    Nat.choose (2 * p + 1) r ≡ 0 [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * p + 1) (k := r)
  have hp2 : 1 < p := hp.one_lt
  have hr_lt : r < p := by omega
  have hmod : (2 * p + 1) % p = 1 := by
    rw [mul_comm 2 p, Nat.mul_add_mod, Nat.mod_eq_of_lt hp2]
  rw [hmod, Nat.mod_eq_of_lt hr_lt,
    Nat.choose_eq_zero_of_lt (n := 1) (k := r) hr1, zero_mul] at h
  exact h

/-- For any prime $p$, $\binom{2p + 1}{p} \equiv 2 \pmod p$. -/
theorem choose_two_mul_prime_add_one_self_modEq {p : ℕ} (hp : p.Prime) :
    Nat.choose (2 * p + 1) p ≡ 2 [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * p + 1) (k := p)
  have hp2 : 1 < p := hp.one_lt
  have hmod : (2 * p + 1) % p = 1 := by
    rw [mul_comm 2 p, Nat.mul_add_mod, Nat.mod_eq_of_lt hp2]
  have hdiv : (2 * p + 1) / p = 2 := by
    rw [mul_comm 2 p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hp2, add_zero]
  rw [hmod, Nat.mod_self, hdiv, Nat.div_self hp.pos] at h
  simpa using h

/-- For any prime $p$ and $2 \le k \le p^2 - 1$, $\binom{p^2 + 1}{k} \equiv 0 \pmod p$. -/
theorem choose_prime_sq_add_one_modEq_zero {p k : ℕ} (hp : p.Prime) (hk1 : 2 ≤ k)
    (hk2 : k ≤ p ^ 2 - 1) :
    Nat.choose (p ^ 2 + 1) k ≡ 0 [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpoly : ((Polynomial.X : Polynomial (ZMod p)) + 1) ^ (p ^ 2 + 1) =
      Polynomial.X ^ (p ^ 2 + 1) + Polynomial.X ^ (p ^ 2) + Polynomial.X + 1 := by
    rw [pow_succ, pow_two, pow_mul, add_pow_char, one_pow, add_pow_char, one_pow, ← pow_mul,
      ← pow_two]
    ring
  have hc := congrArg (fun f : Polynomial (ZMod p) ↦ f.coeff k) hpoly
  rw [Polynomial.coeff_X_add_one_pow] at hc
  have hk_ne0 : k ≠ 0 := by omega
  have hk_ne1 : k ≠ 1 := by omega
  have hk_ne_sq : k ≠ p ^ 2 := by omega
  have hk_ne_sq1 : k ≠ p ^ 2 + 1 := by omega
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_one, hk_ne_sq1, hk_ne_sq, hk_ne1.symm, hk_ne0, ite_false, add_zero] at hc
  exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ p).mp hc)

/-! ### 3. Sharp Congruences for $\tau_{2p}$, $\tau_{2p + 1}$, and $\tau_{p^2 + 1}$ Modulo $p$ -/

private lemma coeff_expand_pentagonalSeries_eq_sum {d : ℕ} (hd : 1 ≤ d) {m n : ℕ} (hm : m ≤ n) :
    (PowerSeries.expand d (by omega) (PowerSeries.pentagonalSeries ℤ)).coeff m =
      ∑ r ∈ (pentagonalLeFinset n).filter (fun r ↦ d * pentagonal r = m),
        (Int.negOnePow r : ℤ) := by
  classical
  rw [coeff_expand_pentagonalSeries hd m]
  by_cases h : ∃ z : ℤ, m = d * pentagonal z
  · rw [dite_eq_left h]
    have hmem : h.choose ∈ pentagonalLeFinset n := by
      rw [mem_pentagonalLeFinset]
      have hmul : pentagonal h.choose ≤ d * pentagonal h.choose :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hspec := h.choose_spec
      omega
    have huniq : (pentagonalLeFinset n).filter (fun r ↦ d * pentagonal r = m) = {h.choose} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨_, hr⟩ ↦ pentagonal_injective ?_, ?_⟩
      · exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (hr.trans h.choose_spec)
      · rintro rfl
        exact ⟨hmem, h.choose_spec.symm⟩
    rw [huniq, Finset.sum_singleton]
  · rw [dite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_filter] at hr
    exact absurd ⟨r, hr.2.symm⟩ h

private lemma coeff_pentagonalSeries_eq_sum {m n : ℕ} (hm : m ≤ n) :
    (PowerSeries.pentagonalSeries ℤ).coeff m =
      ∑ r ∈ (pentagonalLeFinset n).filter (fun r ↦ pentagonal r = m),
        (Int.negOnePow r : ℤ) := by
  have hexp : PowerSeries.expand 1 one_ne_zero (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.pentagonalSeries ℤ :=
    DFunLike.congr_fun PowerSeries.expand_one (PowerSeries.pentagonalSeries ℤ)
  have h := coeff_expand_pentagonalSeries_eq_sum (le_refl 1) hm
  simpa [hexp] using h

private lemma coeff_mul_eq_sum_product_filter {α β : Type*}
    (A B : ℤ⟦X⟧) {S : Finset α} {T : Finset β} {w₁ : α → ℕ} {w₂ : β → ℕ}
    {f₁ : α → ℤ} {f₂ : β → ℤ} {n : ℕ}
    (hA : ∀ m ≤ n, A.coeff m = ∑ a ∈ S.filter (fun a ↦ w₁ a = m), f₁ a)
    (hB : ∀ m ≤ n, B.coeff m = ∑ b ∈ T.filter (fun b ↦ w₂ b = m), f₂ b) :
    ∀ m ≤ n, (A * B).coeff m =
      ∑ ab ∈ (S ×ˢ T).filter (fun ab ↦ w₁ ab.1 + w₂ ab.2 = m), f₁ ab.1 * f₂ ab.2 := by
  classical
  intro m hm
  rw [PowerSeries.coeff_mul]
  have hterm : ∀ uv ∈ Finset.HasAntidiagonal.antidiagonal m,
      A.coeff uv.1 * B.coeff uv.2 =
        ∑ ab ∈ S ×ˢ T, if (w₁ ab.1, w₂ ab.2) = uv then f₁ ab.1 * f₂ ab.2 else 0 := by
    intro uv huv
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    rw [hA uv.1 (by omega), hB uv.2 (by omega)]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rcases uv with ⟨u, v⟩
    by_cases h1 : w₁ ab.1 = u <;> by_cases h2 : w₂ ab.2 = v <;>
      simp [Prod.mk.injEq, h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq, Finset.HasAntidiagonal.mem_antidiagonal, ← Finset.sum_filter]

/-- Modulo a prime $p$, the $(2p)$-th power of Euler's pentagonal series factors as
$\bigl(\prod_{m=1}^{\infty} (1 - X^{pm})\bigr)^2$ in
$(\mathbb{Z}/p\mathbb{Z})\llbracket X \rrbracket$. -/
theorem pentagonalSeries_pow_two_mul_prime_zmod (p : ℕ) [Fact p.Prime] :
    (PowerSeries.pentagonalSeries (ZMod p)) ^ (2 * p) =
      (PowerSeries.expand p (Fact.out : p.Prime).ne_zero
        (PowerSeries.pentagonalSeries (ZMod p))) ^ 2 := by
  rw [mul_comm 2 p, pow_mul, PowerSeries.pentagonalSeries_pow_prime_zmod Fact.out]

/-- Modulo a prime $p$, the $(2p + 1)$-st power of Euler's pentagonal series factors as
$\prod_{m=1}^{\infty}(1 - X^m) \cdot \bigl(\prod_{m=1}^{\infty}(1 - X^{pm})\bigr)^2$ in
$(\mathbb{Z}/p\mathbb{Z})\llbracket X \rrbracket$. -/
theorem pentagonalSeries_pow_two_mul_prime_add_one_zmod (p : ℕ) [Fact p.Prime] :
    (PowerSeries.pentagonalSeries (ZMod p)) ^ (2 * p + 1) =
      PowerSeries.pentagonalSeries (ZMod p) *
        (PowerSeries.expand p (Fact.out : p.Prime).ne_zero
          (PowerSeries.pentagonalSeries (ZMod p))) ^ 2 := by
  rw [pow_succ', pentagonalSeries_pow_two_mul_prime_zmod]

/-- Modulo a prime $p$, the $(p^2 + 1)$-st power of Euler's pentagonal series factors as
$\prod_{m=1}^{\infty}(1 - X^m) \cdot \prod_{m=1}^{\infty}(1 - X^{p^2 m})$ in
$(\mathbb{Z}/p\mathbb{Z})\llbracket X \rrbracket$. -/
theorem pentagonalSeries_pow_prime_sq_add_one_zmod (p : ℕ) [Fact p.Prime] :
    (PowerSeries.pentagonalSeries (ZMod p)) ^ (p ^ 2 + 1) =
      PowerSeries.pentagonalSeries (ZMod p) *
        PowerSeries.expand (p ^ 2) (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)
          (PowerSeries.pentagonalSeries (ZMod p)) := by
  rw [pow_succ', pentagonalSeries_pow_prime_pow_zmod p 2 (by decide)]

/-- Exact $n$-th coefficient of $\bigl(\prod_{m=1}^{\infty}(1 - X^{dm})\bigr)^2 \in
\mathbb{Z}\llbracket X \rrbracket$ for $d \ge 1$. -/
theorem coeff_expand_pentagonalSeries_sq {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ((PowerSeries.expand d (by omega) (PowerSeries.pentagonalSeries ℤ)) ^ 2).coeff n =
      ∑ rs ∈ (pentagonalLeFinset n ×ˢ pentagonalLeFinset n).filter
          (fun rs ↦ d * (pentagonal rs.1 + pentagonal rs.2) = n),
        (Int.negOnePow (rs.1 + rs.2) : ℤ) := by
  set E : ℤ⟦X⟧ := PowerSeries.expand d (by omega) (PowerSeries.pentagonalSeries ℤ)
  rw [sq]
  have hconv := coeff_mul_eq_sum_product_filter E E (n := n)
    (fun m hm ↦ coeff_expand_pentagonalSeries_eq_sum hd hm)
    (fun m hm ↦ coeff_expand_pentagonalSeries_eq_sum hd hm) n (le_refl n)
  rw [hconv]
  simp_rw [← mul_add, ← Units.val_mul, ← Int.negOnePow_add]

/-- Exact $n$-th coefficient of
$\prod_{m=1}^{\infty}(1 - X^m) \cdot \bigl(\prod_{m=1}^{\infty}(1 - X^{dm})\bigr)^2 \in
\mathbb{Z}\llbracket X \rrbracket$ for $d \ge 1$. -/
theorem coeff_pentagonalSeries_mul_expand_sq {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (PowerSeries.pentagonalSeries ℤ *
        (PowerSeries.expand d (by omega) (PowerSeries.pentagonalSeries ℤ)) ^ 2).coeff n =
      ∑ rst ∈ ((pentagonalLeFinset n ×ˢ pentagonalLeFinset n) ×ˢ pentagonalLeFinset n).filter
          (fun q ↦ pentagonal q.1.1 + d * (pentagonal q.1.2 + pentagonal q.2) = n),
        (Int.negOnePow (rst.1.1 + rst.1.2 + rst.2) : ℤ) := by
  set P : ℤ⟦X⟧ := PowerSeries.pentagonalSeries ℤ
  set E : ℤ⟦X⟧ := PowerSeries.expand d (by omega) (PowerSeries.pentagonalSeries ℤ)
  rw [sq, ← mul_assoc]
  have h1 := coeff_mul_eq_sum_product_filter P E (n := n)
    (fun m hm ↦ coeff_pentagonalSeries_eq_sum hm)
    (fun m hm ↦ coeff_expand_pentagonalSeries_eq_sum hd hm)
  have h2 := coeff_mul_eq_sum_product_filter (P * E) E (n := n) h1
    (fun m hm ↦ coeff_expand_pentagonalSeries_eq_sum hd hm) n (le_refl n)
  rw [h2]
  have hfilt :
      ((pentagonalLeFinset n ×ˢ pentagonalLeFinset n) ×ˢ pentagonalLeFinset n).filter
          (fun q ↦ (pentagonal q.1.1 + d * pentagonal q.1.2) + d * pentagonal q.2 = n) =
        ((pentagonalLeFinset n ×ˢ pentagonalLeFinset n) ×ˢ pentagonalLeFinset n).filter
          (fun q ↦ pentagonal q.1.1 + d * (pentagonal q.1.2 + pentagonal q.2) = n) := by
    refine Finset.filter_congr fun q _ ↦ ?_
    rw [add_assoc, ← mul_add]
  rw [hfilt]
  refine Finset.sum_congr rfl fun rst _ ↦ ?_
  rw [← Units.val_mul, ← Int.negOnePow_add, ← Units.val_mul, ← Int.negOnePow_add]

/-- Exact $n$-th coefficient of
$\prod_{m=1}^{\infty}(1 - X^m) \cdot \prod_{m=1}^{\infty}(1 - X^{dm}) \in
\mathbb{Z}\llbracket X \rrbracket$ for $d \ge 1$. -/
theorem coeff_pentagonalSeries_mul_expand {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (PowerSeries.pentagonalSeries ℤ *
        PowerSeries.expand d (by omega) (PowerSeries.pentagonalSeries ℤ)).coeff n =
      ∑ rs ∈ (pentagonalLeFinset n ×ˢ pentagonalLeFinset n).filter
          (fun rs ↦ pentagonal rs.1 + d * pentagonal rs.2 = n),
        (Int.negOnePow (rs.1 + rs.2) : ℤ) := by
  set P : ℤ⟦X⟧ := PowerSeries.pentagonalSeries ℤ
  set E : ℤ⟦X⟧ := PowerSeries.expand d (by omega) (PowerSeries.pentagonalSeries ℤ)
  have hconv := coeff_mul_eq_sum_product_filter P E (n := n)
    (fun m hm ↦ coeff_pentagonalSeries_eq_sum hm)
    (fun m hm ↦ coeff_expand_pentagonalSeries_eq_sum hd hm) n (le_refl n)
  rw [hconv]
  simp_rw [← Units.val_mul, ← Int.negOnePow_add]

/-- Sharp pentagonal-sum congruence for $\tau_{2p}(n + 1)$ modulo any prime $p$:
$\tau_{2p}(n + 1) \equiv \sum_{p(\mathrm{pentagonal}(r) + \mathrm{pentagonal}(s)) = n} (-1)^{r + s}
\pmod p$. -/
theorem tauGen_two_mul_prime_succ_modEq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    tauGen ((2 * p : ℕ) : ℤ) (n + 1) ≡
      ∑ rs ∈ (pentagonalLeFinset n ×ˢ pentagonalLeFinset n).filter
          (fun rs ↦ p * (pentagonal rs.1 + pentagonal rs.2) = n),
        Int.negOnePow (rs.1 + rs.2) [ZMOD (p : ℤ)] := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← coeff_expand_pentagonalSeries_sq hp.pos n, ← ZMod.intCast_eq_intCast_iff,
    cast_tauGen_natCast_succ_zmod, pentagonalSeries_pow_two_mul_prime_zmod, intCast_coeff_zmod]
  congr 1
  rw [map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]

/-- Vanishing corollary for $\tau_{2p}(n + 1)$ modulo a prime $p$: if $p \nmid n$, then
$\tau_{2p}(n + 1) \equiv 0 \pmod p$. -/
theorem tauGen_two_mul_prime_succ_modEq_zero {p : ℕ} (hp : p.Prime) {n : ℕ}
    (hndvd : ¬ p ∣ n) :
    tauGen ((2 * p : ℕ) : ℤ) (n + 1) ≡ 0 [ZMOD (p : ℤ)] := by
  refine (tauGen_two_mul_prime_succ_modEq hp n).trans ?_
  have hzero :
      (∑ rs ∈ (pentagonalLeFinset n ×ˢ pentagonalLeFinset n).filter
          (fun rs ↦ p * (pentagonal rs.1 + pentagonal rs.2) = n),
        (Int.negOnePow (rs.1 + rs.2) : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun rs hrs ↦ ?_
    rw [Finset.mem_filter] at hrs
    exact absurd ⟨pentagonal rs.1 + pentagonal rs.2, hrs.2.symm⟩ hndvd
  rw [hzero]

/-- Sharp pentagonal-sum congruence for $\tau_{2p + 1}(n + 1)$ modulo any prime $p$:
$\tau_{2p + 1}(n + 1) \equiv
\sum_{\mathrm{pentagonal}(r) + p(\mathrm{pentagonal}(s) + \mathrm{pentagonal}(t)) = n}
(-1)^{r + s + t} \pmod p$. -/
theorem tauGen_two_mul_prime_add_one_succ_modEq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    tauGen ((2 * p + 1 : ℕ) : ℤ) (n + 1) ≡
      ∑ rst ∈ ((pentagonalLeFinset n ×ˢ pentagonalLeFinset n) ×ˢ pentagonalLeFinset n).filter
          (fun q ↦ pentagonal q.1.1 + p * (pentagonal q.1.2 + pentagonal q.2) = n),
        Int.negOnePow (rst.1.1 + rst.1.2 + rst.2) [ZMOD (p : ℤ)] := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← coeff_pentagonalSeries_mul_expand_sq hp.pos n, ← ZMod.intCast_eq_intCast_iff,
    cast_tauGen_natCast_succ_zmod, pentagonalSeries_pow_two_mul_prime_add_one_zmod,
    intCast_coeff_zmod]
  congr 1
  rw [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]

/-- Sharp pentagonal-sum congruence for $\tau_{p^2 + 1}(n + 1)$ modulo any prime $p$:
$\tau_{p^2 + 1}(n + 1) \equiv
\sum_{\mathrm{pentagonal}(r) + p^2 \mathrm{pentagonal}(s) = n} (-1)^{r + s} \pmod p$. -/
theorem tauGen_prime_sq_add_one_succ_modEq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    tauGen ((p ^ 2 + 1 : ℕ) : ℤ) (n + 1) ≡
      ∑ rs ∈ (pentagonalLeFinset n ×ˢ pentagonalLeFinset n).filter
          (fun rs ↦ pentagonal rs.1 + p ^ 2 * pentagonal rs.2 = n),
        Int.negOnePow (rs.1 + rs.2) [ZMOD (p : ℤ)] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpsq : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  rw [← coeff_pentagonalSeries_mul_expand hpsq n, ← ZMod.intCast_eq_intCast_iff,
    cast_tauGen_natCast_succ_zmod, pentagonalSeries_pow_prime_sq_add_one_zmod, intCast_coeff_zmod]
  congr 1
  rw [map_mul, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]

/-! ### 4. Low-Order Polynomial Formulas and Counterexamples to Unshifted Statements -/

private lemma tauGen_step_succ (k : ℤ) (m : ℕ) :
    tauGen (k + 1) (m + 1) =
      ∑ i ∈ Finset.range (m + 1), tauGen k (m - i + 1) * eulerOmega i := by
  have hmul := congrArg (PowerSeries.coeff m) (tauGenUnitSeries_sub_one_mul (k + 1))
  rw [add_sub_cancel_right, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hmul
  rw [tauGen_succ, ← hmul, ← Finset.sum_flip]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [Nat.sub_sub_self (by omega), tauGen_succ, eulerOmega_def]

/-- Polynomial formula at $n = 2$: for every $k \in \mathbb{N}$, $\tau_k(2) = -k$. -/
theorem tauGen_natCast_two (k : ℕ) : tauGen (k : ℤ) 2 = -(k : ℤ) := by
  induction k with
  | zero => simp [tauGenUnitSeries_zero]
  | succ k ih =>
    have hstep := tauGen_step_succ (k : ℤ) 1
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hstep
    simp only [Nat.sub_zero, Nat.sub_self, zero_add, eulerOmega_zero, eulerOmega_one,
      tauGen_one, mul_one, mul_neg] at hstep
    push_cast
    linarith

/-- Polynomial formula at $n = 3$: for every $k \in \mathbb{N}$,
$2 \tau_k(3) = k(k - 3)$. -/
theorem two_mul_tauGen_natCast_three (k : ℕ) :
    2 * tauGen (k : ℤ) 3 = (k : ℤ) * ((k : ℤ) - 3) := by
  induction k with
  | zero => simp [tauGenUnitSeries_zero]
  | succ k ih =>
    have hstep := tauGen_step_succ (k : ℤ) 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hstep
    change tauGen ((k : ℤ) + 1) 3 =
      tauGen (k : ℤ) 3 * eulerOmega 0 + tauGen (k : ℤ) 2 * eulerOmega 1 +
        tauGen (k : ℤ) 1 * eulerOmega 2 at hstep
    rw [eulerOmega_zero, eulerOmega_one, eulerOmega_two, tauGen_natCast_two, tauGen_one] at hstep
    push_cast
    linear_combination ih + 2 * hstep

/-- Polynomial formula at $n = 4$: for every $k \in \mathbb{N}$,
$6 \tau_k(4) = -k(k - 1)(k - 8)$. -/
theorem six_mul_tauGen_natCast_four (k : ℕ) :
    6 * tauGen (k : ℤ) 4 = -(k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 8) := by
  induction k with
  | zero => simp [tauGenUnitSeries_zero]
  | succ k ih =>
    have hstep := tauGen_step_succ (k : ℤ) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hstep
    change tauGen ((k : ℤ) + 1) 4 =
      tauGen (k : ℤ) 4 * eulerOmega 0 + tauGen (k : ℤ) 3 * eulerOmega 1 +
        tauGen (k : ℤ) 2 * eulerOmega 2 + tauGen (k : ℤ) 1 * eulerOmega 3 at hstep
    rw [eulerOmega_zero, eulerOmega_one, eulerOmega_two, eulerOmega_three,
      tauGen_natCast_two, tauGen_one] at hstep
    have h3 := two_mul_tauGen_natCast_three k
    push_cast
    linear_combination ih + 6 * hstep - 3 * h3

/-- Explicit value $\tau_6(4) = 10$. -/
theorem tauGen_six_four : tauGen 6 4 = 10 := by
  have h := six_mul_tauGen_natCast_four 6
  rw [Nat.cast_ofNat] at h
  linarith

/-- Explicit value $\tau_7(3) = 14$. -/
theorem tauGen_seven_three : tauGen 7 3 = 14 := by
  have h := two_mul_tauGen_natCast_three 7
  rw [Nat.cast_ofNat] at h
  linarith

/-- Explicit value $\tau_7(4) = 7$. -/
theorem tauGen_seven_four : tauGen 7 4 = 7 := by
  have h := six_mul_tauGen_natCast_four 7
  rw [Nat.cast_ofNat] at h
  linarith

/-- Explicit value $\tau_{10}(3) = 35$. -/
theorem tauGen_ten_three : tauGen 10 3 = 35 := by
  have h := two_mul_tauGen_natCast_three 10
  rw [Nat.cast_ofNat] at h
  linarith

/-- Explicit value $\tau_{10}(4) = -30$. -/
theorem tauGen_ten_four : tauGen 10 4 = -30 := by
  have h := six_mul_tauGen_natCast_four 10
  rw [Nat.cast_ofNat] at h
  linarith

/-- Counterexample at the odd prime $p = 3$ and $n = 3$ refuting the unshifted $n + 1 = \dots$
version of the $\tau_{2p}(n + 1)$ congruence: $\tau_6(4) = 10 \equiv 1 \pmod 3$, whereas the sum
over $3(\mathrm{pentagonal}(r) + \mathrm{pentagonal}(s)) = 4$ is $0$. -/
theorem not_tauGen_two_mul_prime_succ_unshifted :
    ¬ ∀ p n : ℕ, p.Prime → Odd p → 1 ≤ n →
      tauGen (2 * p) (n + 1) ≡
        ∑ rs ∈ (pentagonalLeFinset (n + 1) ×ˢ pentagonalLeFinset (n + 1)).filter
            (fun rs ↦ p * (pentagonal rs.1 + pentagonal rs.2) = n + 1),
          Int.negOnePow (rs.1 + rs.2) [ZMOD p] := by
  intro h
  have h3 := h 3 3 (by decide) (by decide) (by decide)
  have hsum :
      (∑ rs ∈ (pentagonalLeFinset 4 ×ˢ pentagonalLeFinset 4).filter
          (fun rs ↦ 3 * (pentagonal rs.1 + pentagonal rs.2) = 4),
        (Int.negOnePow (rs.1 + rs.2) : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun rs hrs ↦ ?_
    rw [Finset.mem_filter] at hrs
    omega
  change tauGen 6 4 ≡
    (∑ rs ∈ (pentagonalLeFinset 4 ×ˢ pentagonalLeFinset 4).filter
        (fun rs ↦ 3 * (pentagonal rs.1 + pentagonal rs.2) = 4),
      (Int.negOnePow (rs.1 + rs.2) : ℤ)) [ZMOD 3] at h3
  rw [tauGen_six_four, hsum] at h3
  exact (by decide : ¬ (10 : ℤ) ≡ 0 [ZMOD 3]) h3

/-- Counterexample at the odd prime $p = 3$ and $n = 3$ refuting the unshifted $p \nmid n + 1$
version of the $\tau_{2p}(n + 1)$ corollary: $3 \nmid 4$, yet $\tau_6(4) = 10 \not\equiv 0
\pmod 3$. -/
theorem not_tauGen_two_mul_prime_corollary_unshifted :
    ¬ ∀ p n : ℕ, p.Prime → Odd p → 1 ≤ n → ¬ p ∣ (n + 1) →
      tauGen (2 * p) (n + 1) ≡ 0 [ZMOD p] := by
  intro h
  have h3 := h 3 3 (by decide) (by decide) (by decide) (by decide)
  change tauGen 6 4 ≡ 0 [ZMOD 3] at h3
  rw [tauGen_six_four] at h3
  exact (by decide : ¬ (10 : ℤ) ≡ 0 [ZMOD 3]) h3

/-- Counterexample at the odd prime $p = 3$ and $n = 2$ refuting the unshifted $n + 1 = \dots$
version of the $\tau_{2p + 1}(n + 1)$ congruence: $\tau_7(3) = 14 \equiv 2 \pmod 3$, whereas the
sum for $n + 1 = 3$ is congruent modulo $3$ to $\tau_7(4) = 7 \equiv 1 \pmod 3$. -/
theorem not_tauGen_two_mul_prime_add_one_succ_unshifted :
    ¬ ∀ p n : ℕ, p.Prime → Odd p → 1 ≤ n →
      tauGen (2 * p + 1) (n + 1) ≡
        ∑ rst ∈ ((pentagonalLeFinset (n + 1) ×ˢ pentagonalLeFinset (n + 1)) ×ˢ
            pentagonalLeFinset (n + 1)).filter
            (fun q ↦ pentagonal q.1.1 + p * (pentagonal q.1.2 + pentagonal q.2) = n + 1),
          Int.negOnePow (rst.1.1 + rst.1.2 + rst.2) [ZMOD p] := by
  intro h
  have hbad := h 3 2 (by decide) (by decide) (by decide)
  have htrue := tauGen_two_mul_prime_add_one_succ_modEq (p := 3) (by decide) 3
  change tauGen 7 3 ≡ _ [ZMOD 3] at hbad
  change tauGen 7 4 ≡ _ [ZMOD 3] at htrue
  rw [tauGen_seven_three] at hbad
  rw [tauGen_seven_four] at htrue
  exact (by decide : ¬ (14 : ℤ) ≡ 7 [ZMOD 3]) (hbad.trans htrue.symm)

/-- Counterexample at the odd prime $p = 3$ and $n = 2$ refuting the unshifted $n + 1 = \dots$
version of the $\tau_{p^2 + 1}(n + 1)$ congruence: $\tau_{10}(3) = 35 \equiv 2 \pmod 3$, whereas
the sum for $n + 1 = 3$ is congruent modulo $3$ to $\tau_{10}(4) = -30 \equiv 0 \pmod 3$. -/
theorem not_tauGen_prime_sq_add_one_succ_unshifted :
    ¬ ∀ p n : ℕ, p.Prime → Odd p → 1 ≤ n →
      tauGen (p ^ 2 + 1) (n + 1) ≡
        ∑ rs ∈ (pentagonalLeFinset (n + 1) ×ˢ pentagonalLeFinset (n + 1)).filter
            (fun rs ↦ pentagonal rs.1 + p ^ 2 * pentagonal rs.2 = n + 1),
          Int.negOnePow (rs.1 + rs.2) [ZMOD p] := by
  intro h
  have hbad := h 3 2 (by decide) (by decide) (by decide)
  have htrue := tauGen_prime_sq_add_one_succ_modEq (p := 3) (by decide) 3
  change tauGen 10 3 ≡ _ [ZMOD 3] at hbad
  change tauGen 10 4 ≡ _ [ZMOD 3] at htrue
  rw [tauGen_ten_three] at hbad
  rw [tauGen_ten_four] at htrue
  exact (by decide : ¬ (35 : ℤ) ≡ -30 [ZMOD 3]) (hbad.trans htrue.symm)

/-! ### 5. Prime-Regular Partition Congruence $R_p(n) \equiv \tau_{p - 1}(n + 1) \pmod p$ -/

/-- For every prime $p$ and $k \le p - 1$, $\binom{p - 1}{k} \equiv (-1)^k \pmod p$. -/
theorem choose_prime_sub_one_modEq {p k : ℕ} (hp : p.Prime) (hk : k ≤ p - 1) :
    (Nat.choose (p - 1) k : ℤ) ≡ (-1 : ℤ) ^ k [ZMOD (p : ℤ)] := by
  induction k with
  | zero => simp [Int.ModEq.refl]
  | succ k ih =>
    have hprev := ih (by omega)
    have hp_eq : p = (p - 1) + 1 := by
      have := hp.pos
      omega
    have hpascal : Nat.choose (p - 1) k + Nat.choose (p - 1) (k + 1) = Nat.choose p (k + 1) := by
      conv_rhs => rw [hp_eq]
      exact (Nat.choose_succ_succ (p - 1) k).symm
    have hdvd : (p : ℤ) ∣ (Nat.choose p (k + 1) : ℤ) := by
      exact_mod_cast hp.dvd_choose_self (Nat.succ_ne_zero k) (by have := hp.pos; omega)
    have hsum :
        (Nat.choose (p - 1) k : ℤ) + (Nat.choose (p - 1) (k + 1) : ℤ) ≡ 0 [ZMOD (p : ℤ)] := by
      rw [← Nat.cast_add, hpascal]
      exact Int.modEq_zero_iff_dvd.mpr hdvd
    have hsub := hsum.sub hprev
    simpa [pow_succ] using hsub

/-- Generating-series congruence in $(\mathbb{Z}/p\mathbb{Z})\llbracket X \rrbracket$: for every
prime $p$, $\sum_{n=0}^{\infty} R_p(n) X^n = \bigl(\prod_{m=1}^{\infty}(1 - X^m)\bigr)^{p - 1}$. -/
theorem regularPartitionSeries_prime_zmod (p : ℕ) [Fact p.Prime] :
    Nat.Partition.regularPartitionSeries (ZMod p) p =
      (PowerSeries.pentagonalSeries (ZMod p)) ^ (p - 1) := by
  have hp : p.Prime := Fact.out
  let P : (ZMod p)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod p)
  have hmul : Nat.Partition.regularPartitionSeries (ZMod p) p * P = P ^ (p - 1) * P := by
    rw [Nat.Partition.regularPartitionSeries_mul_pentagonalSeries (ZMod p) hp.ne_zero,
      ← PowerSeries.pentagonalSeries_pow_prime_zmod hp]
    have hp_eq : p = (p - 1) + 1 := by
      have := hp.pos
      omega
    conv_rhs => rw [← pow_succ, ← hp_eq]
  have hcancel := congrArg (· * Nat.Partition.partitionSeries (ZMod p)) hmul
  simpa [P, mul_assoc, Nat.Partition.pentagonalSeries_mul_partitionSeries] using hcancel

/-- For every prime $p$ and $n \in \mathbb{N}$, the $p$-regular partition count satisfies
$R_p(n) \equiv \tau_{p - 1}(n + 1) \pmod p$. -/
theorem regularPartitionCount_prime_modEq_tauGen {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Nat.Partition.regularPartitionCount p n : ℤ) ≡
      tauGen ((p - 1 : ℕ) : ℤ) (n + 1) [ZMOD (p : ℤ)] := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast,
    ← Nat.Partition.coeff_regularPartitionSeries,
    regularPartitionSeries_prime_zmod, cast_tauGen_natCast_succ_zmod]

end Papers.arxiv_2509_26559
