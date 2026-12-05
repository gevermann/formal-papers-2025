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

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Divisibility of Partition Function Weighted Composition Sums

This module formalizes Section 4 (*Divisibility of Partition Function Weighted Composition Sums*,
lines 976–1113 of `manuscript-new.tex`) of S. Sriram and A. David Christopher, *Congruences
Relating Regular Partition Functions, a Genearalised Tau Function and Partition Function Weighted
Composition Sums* (`arXiv:2509.26559`), proved under standard Lean axioms:

1. **Generating-series bridge for partition-weighted weak compositions**: exact equality between
   $\tau_{-k}(n + 1)$ and the $k$-fold partition-weighted weak composition sum
   $\sum_{a_1 + \cdots + a_k = n} p(a_1) \cdots p(a_k)$, its two-part specialization over
   `Finset.antidiagonal n`, and strict positivity for all $k \ge 1$ and $n \ge 0$.
2. **Prime-modulus binomial congruence**: evaluation of $\binom{n + k}{k} \bmod l$ for any prime
   $l$ and $k < l$ in terms of the Euclidean remainder $r = n \bmod l$, yielding
   $(-1)^r \binom{l - k - 1}{r} \pmod{l}$ when $r \le l - k - 1$ and $0 \pmod{l}$ when
   $l - k \le r$.
3. **Prime-modulus congruences for partition-weighted composition sums**: counterexamples at
   $(k, l, n) = (2, 3, 1)$ showing the $+1$ index shift needed on $\tau_{l-k}$, together with the
   repaired congruences for $\tau_{-k}(n + 1)$ and $\sum_{a_1 + \cdots + a_k = n} \prod_i p(a_i)$
   modulo any prime $l \ge k$ in both shifted-argument (`t + l * s = n`) and shifted-sum
   (`t + l * s = n + 1`) forms.
4. **Consequences and Ramanujan's modulo-$7$ congruence**: the modulo-$3$ two-part partition
   convolution congruence in terms of Euler's pentagonal sequence $\omega(t)$, the vanishing
   criterion modulo primes $l \ge 5$ for $(l - 3)$-part partition-weighted composition sums via
   Jacobi's triangular-number series and half-range binomial remainders, Ramanujan's congruence
   $\tau(7n) \equiv 0 \pmod{7}$, and intended-domain joint non-vacuity witnesses at $l = 7$,
   $l = 11$, and powers of $7$.

## Main declarations

- `Papers.«arxiv-2509.26559».tauGen_neg_natCast_succ_eq_sum_weakCompositions`,
  `Papers.«arxiv-2509.26559».sum_weakCompositions_two_eq_sum_antidiagonal`,
  `Papers.«arxiv-2509.26559».tauGen_neg_two_succ_eq_sum_antidiagonal`,
  `Papers.«arxiv-2509.26559».sum_weakCompositions_partition_pos`: identity between
  $\tau_{-k}(n + 1)$ and partition-weighted weak composition sums, antidiagonal specialization at
  $k = 2$, and universal strict positivity for $k \ge 1$.
- `Papers.«arxiv-2509.26559».choose_add_modEq_prime`,
  `Papers.«arxiv-2509.26559».choose_add_modEq_prime_of_mod_le`,
  `Papers.«arxiv-2509.26559».choose_add_modEq_prime_of_le_mod`: prime-modulus congruence for
  $\binom{n + k}{k}$ and its non-vanishing and vanishing remainder branches.
- `Papers.«arxiv-2509.26559».not_tauGen_neg_succ_modEq_unshifted`,
  `Papers.«arxiv-2509.26559».not_weakCompositions_sum_modEq_unshifted`,
  `Papers.«arxiv-2509.26559».tauGen_neg_natCast_succ_modEq_prime`,
  `Papers.«arxiv-2509.26559».sum_weakCompositions_partition_modEq_prime`,
  `Papers.«arxiv-2509.26559».tauGen_neg_natCast_succ_modEq_prime_shifted_index`,
  `Papers.«arxiv-2509.26559».sum_weakCompositions_partition_modEq_prime_shifted_index`:
  counterexamples to the unshifted $\tau_{l-k}(t)$ formula and sharp repaired prime-modulus
  congruences.
- `Papers.«arxiv-2509.26559».sum_weakCompositions_two_partition_modEq_three`,
  `Papers.«arxiv-2509.26559».sum_pair_partition_modEq_three`: modulo-$3$ congruence for two-part
  partition convolutions weighted by `eulerOmega`.
- `Papers.«arxiv-2509.26559».sum_weakCompositions_sub_three_modEq_triangular`,
  `Papers.«arxiv-2509.26559».sum_weakCompositions_sub_three_modEq_zero`: Jacobi triangular-number
  reduction and sufficient vanishing criterion modulo primes $l \ge 5$ for $(l - 3)$-part
  partition-weighted composition sums.
- `Papers.«arxiv-2509.26559».ramanujanTau_seven_mul_modEq_zero`,
  `Papers.«arxiv-2509.26559».tauGen_twentyFour_seven_mul_modEq_zero`: Ramanujan's modulo-$7$
  congruence $\tau(7n) \equiv 0 \pmod{7}$.
- `Papers.«arxiv-2509.26559».corollary_four_four_nonvacuity_seven`,
  `Papers.«arxiv-2509.26559».corollary_four_four_nonvacuity_eleven`,
  `Papers.«arxiv-2509.26559».corollary_four_five_nonvacuity_prime_pow`: intended-domain joint
  non-vacuity witnesses and explicit non-zero evaluations.

## Source correspondence

Source file: `manuscript-new.tex`, Section 4 (lines 976–1113):

- Section 4, Lemma 4.1 (`\label{binomialmodulooddprime}`, lines 988–1022):
  `choose_add_modEq_prime`, `choose_add_modEq_prime_of_mod_le`,
  `choose_add_modEq_prime_of_le_mod`.
- Section 4, Theorem 4.2 (`\label{compositionsum}`, lines 1024–1047, and line 985):
  `tauGen_neg_natCast_succ_eq_sum_weakCompositions`,
  `not_tauGen_neg_succ_modEq_unshifted`, `not_weakCompositions_sum_modEq_unshifted`,
  `tauGen_neg_natCast_succ_modEq_prime`, `sum_weakCompositions_partition_modEq_prime`,
  `tauGen_neg_natCast_succ_modEq_prime_shifted_index`,
  `sum_weakCompositions_partition_modEq_prime_shifted_index`.
- Section 4, Corollary 4.3 (lines 1048–1058):
  `sum_weakCompositions_two_eq_sum_antidiagonal`, `tauGen_neg_two_succ_eq_sum_antidiagonal`,
  `sum_weakCompositions_two_partition_modEq_three`, `sum_pair_partition_modEq_three`.
- Section 4, Corollary 4.4 (lines 1062–1095):
  `sum_weakCompositions_sub_three_modEq_triangular`, `sum_weakCompositions_sub_three_modEq_zero`,
  `corollary_four_four_nonvacuity_seven`, `corollary_four_four_nonvacuity_eleven`.
- Section 4, Corollary 4.5 (lines 1097–1113):
  `ramanujanTau_seven_mul_modEq_zero`, `tauGen_twentyFour_seven_mul_modEq_zero`,
  `corollary_four_five_nonvacuity_prime_pow`.
-/

public section

open scoped Finset PowerSeries

namespace Papers.arxiv_2509_26559

/-! ### 1. Partition-Weighted Weak Composition Sums and Generating-Series Bridges -/

/-- For every $k, n \in \mathbb{N}$, the generalized tau coefficient $\tau_{-k}(n + 1)$ equals the
partition-weighted weak composition sum $\sum_{a_1 + \cdots + a_k = n} \prod_{i=1}^k p(a_i)$. -/
theorem tauGen_neg_natCast_succ_eq_sum_weakCompositions (k n : ℕ) :
    tauGen (-(k : ℤ)) (n + 1) =
      ∑ a ∈ Finset.CountingToolbox.weakCompositions k n,
        ∏ i : Fin k, (Fintype.card (a i).Partition : ℤ) := by
  rw [tauGen_neg_natCast_succ, coeff_pow_eq_sum_weakCompositions]
  simp only [Nat.Partition.coeff_partitionSeries]

/-- Summing a two-factor product $\prod_{i \in \mathrm{Fin}\,2} f(a_i)$ over
`Finset.CountingToolbox.weakCompositions 2 n` agrees with summing $f(u) f(v)$ over
`(u, v) ∈ Finset.HasAntidiagonal.antidiagonal n`. -/
theorem sum_weakCompositions_two_eq_sum_antidiagonal (f : ℕ → ℤ) (n : ℕ) :
    (∑ a ∈ Finset.CountingToolbox.weakCompositions 2 n, ∏ i : Fin 2, f (a i)) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n, f ab.1 * f ab.2 := by
  refine Finset.sum_bij (fun a _ ↦ (a 0, a 1)) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.CountingToolbox.mem_weakCompositions, Fin.sum_univ_two] at ha
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr ha
  · intro a₁ _ a₂ _ h
    have h0 : a₁ 0 = a₂ 0 := (Prod.mk.inj h).1
    have h1 : a₁ 1 = a₂ 1 := (Prod.mk.inj h).2
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro ⟨u, v⟩ huv
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    refine ⟨![u, v], ?_, by simp⟩
    rw [Finset.CountingToolbox.mem_weakCompositions, Fin.sum_univ_two]
    simpa using huv
  · intro a _
    exact Fin.prod_univ_two fun i ↦ f (a i)

/-- At $k = 2$, $\tau_{-2}(n + 1)$ equals the two-part partition convolution
$\sum_{a + b = n} p(a) p(b)$. -/
theorem tauGen_neg_two_succ_eq_sum_antidiagonal (n : ℕ) :
    tauGen (-2) (n + 1) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
        (Fintype.card ab.1.Partition : ℤ) * (Fintype.card ab.2.Partition : ℤ) := by
  have h2 : (-2 : ℤ) = -((2 : ℕ) : ℤ) := rfl
  rw [h2, tauGen_neg_natCast_succ_eq_sum_weakCompositions]
  exact sum_weakCompositions_two_eq_sum_antidiagonal (fun m ↦ (Fintype.card m.Partition : ℤ)) n

/-- For every $k \ge 1$ and $n \in \mathbb{N}$, the $k$-part partition-weighted weak composition
sum of $n$ is strictly positive. -/
theorem sum_weakCompositions_partition_pos {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    0 < ∑ a ∈ Finset.CountingToolbox.weakCompositions k n,
      ∏ i : Fin k, (Fintype.card (a i).Partition : ℤ) := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let a₀ : Fin k → ℕ := fun i ↦ if i = i₀ then n else 0
  have ha₀ : a₀ ∈ Finset.CountingToolbox.weakCompositions k n := by
    rw [Finset.CountingToolbox.mem_weakCompositions]
    simp [a₀, i₀]
  have hterm_pos : ∀ a ∈ Finset.CountingToolbox.weakCompositions k n,
      0 < ∏ i : Fin k, (Fintype.card (a i).Partition : ℤ) := by
    intro a _
    refine Finset.prod_pos fun i _ ↦ ?_
    exact_mod_cast Fintype.card_pos (α := (a i).Partition)
  exact Finset.sum_pos' (fun a ha ↦ (hterm_pos a ha).le) ⟨a₀, ha₀, hterm_pos a₀ ha₀⟩

/-! ### 2. Prime-Modulus Binomial Coefficient Congruences -/

private lemma natCast_factorial_ne_zero_zmod {l m : ℕ} (hl : l.Prime) (hm : m < l) :
    (m.factorial : ZMod l) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, hl.dvd_factorial, not_le]
  exact hm

private lemma factorial_mul_choose_add_zmod (l n k : ℕ) :
    (k.factorial : ZMod l) * ((n + k).choose k : ZMod l) =
      ∏ i ∈ Finset.range k, ((n : ZMod l) + 1 + (i : ZMod l)) := by
  have hasc : k.factorial * (n + k).choose k = ∏ i ∈ Finset.range k, (n + 1 + i) := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  have hcast := congrArg (fun x : ℕ ↦ (x : ZMod l)) hasc
  simpa [Nat.cast_mul, Nat.cast_prod, add_assoc] using hcast

private lemma factorial_mul_choose_desc_zmod (l m r : ℕ) :
    (r.factorial : ZMod l) * (m.choose r : ZMod l) =
      ∏ i ∈ Finset.range r, ((m - i : ℕ) : ZMod l) := by
  have hdesc : r.factorial * m.choose r = ∏ i ∈ Finset.range r, (m - i) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  have hcast := congrArg (fun x : ℕ ↦ (x : ZMod l)) hdesc
  simpa [Nat.cast_mul, Nat.cast_prod] using hcast

/-- Prime-modulus evaluation of $\binom{n + k}{k}$: for any prime $l$, any $k < l$, and any
$n \in \mathbb{N}$ with Euclidean remainder $r = n \bmod l$,
$\binom{n + k}{k} \equiv (-1)^r \binom{l - k - 1}{r} \pmod{l}$ when $r \le l - k - 1$, and
$\binom{n + k}{k} \equiv 0 \pmod{l}$ when $l - k \le r$. -/
theorem choose_add_modEq_prime {l k : ℕ} (hl : l.Prime) (hkl : k < l) (n : ℕ) :
    (Nat.choose (n + k) k : ℤ) ≡
      (if n % l ≤ l - k - 1 then
        (-1 : ℤ) ^ (n % l) * (Nat.choose (l - k - 1) (n % l) : ℤ)
       else 0) [ZMOD (l : ℤ)] := by
  let _ : Fact l.Prime := ⟨hl⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  set r : ℕ := n % l
  have hrl : r < l := Nat.mod_lt n hl.pos
  have hnr : (n : ZMod l) = (r : ZMod l) := by
    conv_lhs => rw [← Nat.div_add_mod n l]
    simp [r]
  have hk_ne : (k.factorial : ZMod l) ≠ 0 := natCast_factorial_ne_zero_zmod hl hkl
  have hred : ((n + k).choose k : ZMod l) = ((r + k).choose k : ZMod l) := by
    apply mul_left_cancel₀ hk_ne
    rw [factorial_mul_choose_add_zmod, factorial_mul_choose_add_zmod, hnr]
  push_cast
  rw [hred]
  split_ifs with hr
  · have hsymm : (r + k).choose k = (k + r).choose r := by
      rw [Nat.add_comm r k, Nat.choose_symm_add]
    rw [hsymm]
    have hr_ne : (r.factorial : ZMod l) ≠ 0 := natCast_factorial_ne_zero_zmod hl hrl
    apply mul_left_cancel₀ hr_ne
    rw [factorial_mul_choose_add_zmod, mul_left_comm, factorial_mul_choose_desc_zmod]
    have hneg_pow : (-1 : ZMod l) ^ r = ∏ _i ∈ Finset.range r, (-1 : ZMod l) := by
      simp
    rw [hneg_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hsum_nat : (l - k - 1 - i) + (k + 1 + i) = l := by omega
    have hsum_zmod : ((l - k - 1 - i : ℕ) : ZMod l) + ((k + 1 + i : ℕ) : ZMod l) = 0 := by
      have hc := congrArg (fun x : ℕ ↦ (x : ZMod l)) hsum_nat
      simpa [Nat.cast_add] using hc
    have heq : (-1 : ZMod l) * ((l - k - 1 - i : ℕ) : ZMod l) = ((k + 1 + i : ℕ) : ZMod l) := by
      linear_combination -hsum_zmod
    simpa [add_assoc] using heq.symm
  · apply mul_left_cancel₀ hk_ne
    rw [factorial_mul_choose_add_zmod, mul_zero]
    have hj_lt : l - 1 - r < k := by omega
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hj_lt) ?_
    have hj_sum : r + 1 + (l - 1 - r) = l := by omega
    have hc := congrArg (fun x : ℕ ↦ (x : ZMod l)) hj_sum
    simpa [Nat.cast_add, add_assoc] using hc

/-- Non-vanishing remainder branch of the prime-modulus binomial congruence: when
$n \bmod l \le l - k - 1$ for a prime $l > k$,
$\binom{n + k}{k} \equiv (-1)^{n \bmod l} \binom{l - k - 1}{n \bmod l} \pmod{l}$. -/
theorem choose_add_modEq_prime_of_mod_le {l k n : ℕ} (hl : l.Prime) (hkl : k < l)
    (hr : n % l ≤ l - k - 1) :
    (Nat.choose (n + k) k : ℤ) ≡
      (-1 : ℤ) ^ (n % l) * (Nat.choose (l - k - 1) (n % l) : ℤ) [ZMOD (l : ℤ)] := by
  have h := choose_add_modEq_prime hl hkl n
  rwa [ite_eq_left hr] at h

/-- Vanishing remainder branch of the prime-modulus binomial congruence: when
$l - k \le n \bmod l$ for a prime $l > k$, $\binom{n + k}{k} \equiv 0 \pmod{l}$. -/
theorem choose_add_modEq_prime_of_le_mod {l k n : ℕ} (hl : l.Prime) (hkl : k < l)
    (hr : l - k ≤ n % l) :
    (Nat.choose (n + k) k : ℤ) ≡ 0 [ZMOD (l : ℤ)] := by
  have hnot : ¬ n % l ≤ l - k - 1 := by omega
  have h := choose_add_modEq_prime hl hkl n
  rwa [ite_eq_right hnot] at h

/-! ### 3. Prime-Modulus Composition Sum Congruences and Unshifted Counterexamples -/

private lemma coeff_mul_expand_eq_sum_filter {R : Type*} [CommRing R] (f g : R⟦X⟧) {l : ℕ}
    (hl : 0 < l) (n : ℕ) :
    (f * PowerSeries.expand l hl.ne' g).coeff n =
      ∑ ts ∈ (Finset.Iic n ×ˢ Finset.Iic n).filter (fun ts ↦ ts.1 + l * ts.2 = n),
        f.coeff ts.1 * g.coeff ts.2 := by
  rw [PowerSeries.coeff_mul]
  have hsplit :
      (∑ uv ∈ Finset.HasAntidiagonal.antidiagonal n,
          f.coeff uv.1 * (PowerSeries.expand l hl.ne' g).coeff uv.2) =
        ∑ uv ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun uv ↦ l ∣ uv.2),
          f.coeff uv.1 * (PowerSeries.expand l hl.ne' g).coeff uv.2 := by
    refine (Finset.sum_filter_of_ne fun uv _ hne ↦ ?_).symm
    by_contra hnot
    apply hne
    rw [PowerSeries.coeff_expand_of_not_dvd l hl.ne' g hnot, mul_zero]
  rw [hsplit]
  symm
  refine Finset.sum_bij
    (fun ts _ ↦ (ts.1, l * ts.2))
    (fun ts hts ↦ ?_)
    (fun ts₁ _ ts₂ _ heq ↦ ?_)
    (fun uv huv ↦ ?_)
    (fun ts _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
      Finset.HasAntidiagonal.mem_antidiagonal] at hts ⊢
    exact ⟨hts.2, dvd_mul_right l ts.2⟩
  · have h1 : ts₁.1 = ts₂.1 := (Prod.mk.inj heq).1
    have h2 : ts₁.2 = ts₂.2 := Nat.eq_of_mul_eq_mul_left hl (Prod.mk.inj heq).2
    exact Prod.ext h1 h2
  · simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at huv
    obtain ⟨s, hs⟩ := huv.2
    have hle1 : uv.1 ≤ n := by omega
    have hle2 : s ≤ n := by
      have hls : s ≤ l * s := Nat.le_mul_of_pos_left s hl
      omega
    refine ⟨(uv.1, s), ?_, Prod.ext rfl hs.symm⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
    exact ⟨⟨hle1, hle2⟩, by omega⟩
  · rw [PowerSeries.coeff_expand_mul]

private lemma card_partition_zero : (Fintype.card (Nat.Partition 0) : ℤ) = 1 := by
  have h := Nat.Partition.constantCoeff_partitionSeries ℤ
  rwa [← PowerSeries.coeff_zero_eq_constantCoeff, Nat.Partition.coeff_partitionSeries] at h

private lemma card_partition_one : (Fintype.card (Nat.Partition 1) : ℤ) = 1 := by
  have h := Nat.Partition.card_partition_eq_sum_pentagonal (by decide : 1 ≤ 1)
  have hset :
      ((Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)).filter
        (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ 1)) = {1} := by
    ext k
    simp only [Nat.cast_one, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hk0, hp⟩
      interval_cases k
      · simp [pentagonal_def] at hp
      · contradiction
      · rfl
    · rintro rfl
      simp [pentagonal_def]
  have hp1 : pentagonal 1 = 1 := by simp [pentagonal_def]
  rw [hset, Finset.sum_singleton, hp1, Nat.sub_self, sub_self, Int.negOnePow_zero,
    Units.val_one, one_mul, card_partition_zero] at h
  exact h

/-- Counterexample showing that the unshifted right-hand side
$\sum_{t + ls = n} \tau_{l-k}(t) p(s)$ is not congruent to $\tau_{-k}(n + 1)$ modulo $l$ under
$k \ge 2$, $l > k$ an odd prime, and $n \ge 1$ (witnessed at $k = 2$, $l = 3$, $n = 1$, where
$\tau_{-2}(2) = 2$ and $\tau_1(1) p(0) = 1$). -/
theorem not_tauGen_neg_succ_modEq_unshifted :
    ¬ ∀ k l n : ℕ, 2 ≤ k → k < l → l.Prime → Odd l → 1 ≤ n →
      tauGen (-(k : ℤ)) (n + 1) ≡
        ∑ ts ∈ (Finset.Iic n ×ˢ Finset.Iic n).filter (fun ts ↦ ts.1 + l * ts.2 = n),
          tauGen ((l - k : ℕ) : ℤ) ts.1 * (Fintype.card ts.2.Partition : ℤ) [ZMOD (l : ℤ)] := by
  intro hall
  have hinst := hall 2 3 1 (by decide) (by decide) Nat.prime_three ⟨1, rfl⟩ (by decide)
  have hlhs : tauGen (-((2 : ℕ) : ℤ)) (1 + 1) = 2 := by
    rw [show (-((2 : ℕ) : ℤ)) = (-2 : ℤ) from rfl, tauGen_neg_two_succ_eq_sum_antidiagonal]
    have hant : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [hant, Finset.sum_pair (by decide)]
    dsimp only
    rw [card_partition_zero, card_partition_one]
    ring
  have hfilter :
      ((Finset.Iic 1 ×ˢ Finset.Iic 1).filter (fun ts ↦ ts.1 + 3 * ts.2 = 1)) = {(1, 0)} := by
    ext ⟨t, s⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, Finset.mem_singleton,
      Prod.mk.injEq]
    omega
  have hrhs :
      (∑ ts ∈ (Finset.Iic 1 ×ˢ Finset.Iic 1).filter (fun ts ↦ ts.1 + 3 * ts.2 = 1),
        tauGen ((3 - 2 : ℕ) : ℤ) ts.1 * (Fintype.card ts.2.Partition : ℤ)) = 1 := by
    rw [hfilter, Finset.sum_singleton]
    dsimp only
    rw [tauGen_one, card_partition_zero]
    ring
  rw [hlhs, hrhs] at hinst
  norm_num [Int.ModEq] at hinst

/-- Counterexample showing that the unshifted right-hand side
$\sum_{t + ls = n} \tau_{l-k}(t) p(s)$ is not congruent modulo $l$ to the $k$-part
partition-weighted weak composition sum $\sum_{a_1 + \cdots + a_k = n} \prod_i p(a_i)$ under
$k \ge 2$, $l > k$ an odd prime, and $n \ge 1$ (witnessed at $k = 2$, $l = 3$, $n = 1$). -/
theorem not_weakCompositions_sum_modEq_unshifted :
    ¬ ∀ k l n : ℕ, 2 ≤ k → k < l → l.Prime → Odd l → 1 ≤ n →
      (∑ a ∈ Finset.CountingToolbox.weakCompositions k n,
          ∏ i : Fin k, (Fintype.card (a i).Partition : ℤ)) ≡
        ∑ ts ∈ (Finset.Iic n ×ˢ Finset.Iic n).filter (fun ts ↦ ts.1 + l * ts.2 = n),
          tauGen ((l - k : ℕ) : ℤ) ts.1 * (Fintype.card ts.2.Partition : ℤ) [ZMOD (l : ℤ)] := by
  intro hall
  apply not_tauGen_neg_succ_modEq_unshifted
  intro k l n hk2 hkl hl hoddl hn1
  rw [tauGen_neg_natCast_succ_eq_sum_weakCompositions]
  exact hall k l n hk2 hkl hl hoddl hn1

/-- Repaired prime-modulus congruence for $\tau_{-k}(n + 1)$: for every prime $l$, every $k \le l$,
and every $n \in \mathbb{N}$,
$\tau_{-k}(n + 1) \equiv \sum_{t + ls = n} \tau_{l-k}(t + 1) p(s) \pmod{l}$. -/
theorem tauGen_neg_natCast_succ_modEq_prime {k l : ℕ} (hl : l.Prime) (hkl : k ≤ l) (n : ℕ) :
    tauGen (-(k : ℤ)) (n + 1) ≡
      ∑ ts ∈ (Finset.Iic n ×ˢ Finset.Iic n).filter (fun ts ↦ ts.1 + l * ts.2 = n),
        tauGen ((l - k : ℕ) : ℤ) (ts.1 + 1) * (Fintype.card ts.2.Partition : ℤ) [ZMOD (l : ℤ)] := by
  let _ : Fact l.Prime := ⟨hl⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  set P : (ZMod l)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod l)
  set V : (ZMod l)⟦X⟧ := Nat.Partition.partitionSeries (ZMod l)
  have hl0 : l ≠ 0 := hl.ne_zero
  have hPV : P * V = 1 := Nat.Partition.pentagonalSeries_mul_partitionSeries (ZMod l)
  have hexp_PV : PowerSeries.expand l hl0 P * PowerSeries.expand l hl0 V = 1 := by
    rw [← map_mul, hPV, map_one]
  have hPl : P ^ l = PowerSeries.expand l hl0 P :=
    PowerSeries.pentagonalSeries_pow_prime_zmod hl
  have hVk : V ^ k = P ^ (l - k) * PowerSeries.expand l hl0 V := by
    calc V ^ k
      _ = V ^ k * (PowerSeries.expand l hl0 P * PowerSeries.expand l hl0 V) := by
          rw [hexp_PV, mul_one]
      _ = (V ^ k * P ^ l) * PowerSeries.expand l hl0 V := by
          rw [← hPl, mul_assoc]
      _ = (V ^ k * (P ^ k * P ^ (l - k))) * PowerSeries.expand l hl0 V := by
          rw [← pow_add, Nat.add_sub_of_le hkl]
      _ = ((V * P) ^ k * P ^ (l - k)) * PowerSeries.expand l hl0 V := by
          rw [← mul_assoc, ← mul_pow]
      _ = P ^ (l - k) * PowerSeries.expand l hl0 V := by
          rw [mul_comm V P, hPV, one_pow, one_mul]
  have hlhs : (tauGen (-(k : ℤ)) (n + 1) : ZMod l) = (V ^ k).coeff n := by
    rw [tauGen_neg_natCast_succ]
    change (Int.castRingHom (ZMod l)) (((Nat.Partition.partitionSeries ℤ) ^ k).coeff n) = _
    rw [← PowerSeries.coeff_map, map_pow, Nat.Partition.map_partitionSeries]
  have htau_coeff :
      ∀ t : ℕ, (tauGen ((l - k : ℕ) : ℤ) (t + 1) : ZMod l) = (P ^ (l - k)).coeff t := by
    intro t
    rw [tauGen_succ, tauGenUnitSeries_natCast]
    change (Int.castRingHom (ZMod l)) (((PowerSeries.pentagonalSeries ℤ) ^ (l - k)).coeff t) = _
    rw [← PowerSeries.coeff_map, map_pow, PowerSeries.map_pentagonalSeries]
  rw [hlhs, hVk, coeff_mul_expand_eq_sum_filter (P ^ (l - k)) V hl.pos n, Int.cast_sum]
  refine Finset.sum_congr rfl fun ts _ ↦ ?_
  rw [Int.cast_mul, htau_coeff, Int.cast_natCast, Nat.Partition.coeff_partitionSeries]

/-- Repaired prime-modulus congruence for $k$-part partition-weighted weak composition sums: for
every prime $l$, every $k \le l$, and every $n \in \mathbb{N}$,
$\sum_{a_1 + \cdots + a_k = n} \prod_{i=1}^k p(a_i) \equiv
\sum_{t + ls = n} \tau_{l-k}(t + 1) p(s) \pmod{l}$. -/
theorem sum_weakCompositions_partition_modEq_prime {k l : ℕ} (hl : l.Prime) (hkl : k ≤ l)
    (n : ℕ) :
    (∑ a ∈ Finset.CountingToolbox.weakCompositions k n,
        ∏ i : Fin k, (Fintype.card (a i).Partition : ℤ)) ≡
      ∑ ts ∈ (Finset.Iic n ×ˢ Finset.Iic n).filter (fun ts ↦ ts.1 + l * ts.2 = n),
        tauGen ((l - k : ℕ) : ℤ) (ts.1 + 1) * (Fintype.card ts.2.Partition : ℤ) [ZMOD (l : ℤ)] := by
  rw [← tauGen_neg_natCast_succ_eq_sum_weakCompositions]
  exact tauGen_neg_natCast_succ_modEq_prime hl hkl n

private lemma sum_shifted_index_eq {l : ℕ} (hl : 0 < l) (m : ℤ) (n : ℕ) :
    (∑ ts ∈ (Finset.Iic n ×ˢ Finset.Iic n).filter (fun ts ↦ ts.1 + l * ts.2 = n),
        tauGen m (ts.1 + 1) * (Fintype.card ts.2.Partition : ℤ)) =
      ∑ us ∈ (Finset.Iic (n + 1) ×ˢ Finset.Iic (n + 1)).filter (fun us ↦ us.1 + l * us.2 = n + 1),
        tauGen m us.1 * (Fintype.card us.2.Partition : ℤ) := by
  have hpos_filter :
      (∑ us ∈ (Finset.Iic (n + 1) ×ˢ Finset.Iic (n + 1)).filter
          (fun us ↦ us.1 + l * us.2 = n + 1),
          tauGen m us.1 * (Fintype.card us.2.Partition : ℤ)) =
        ∑ us ∈ ((Finset.Iic (n + 1) ×ˢ Finset.Iic (n + 1)).filter
            (fun us ↦ us.1 + l * us.2 = n + 1)).filter (fun us ↦ 1 ≤ us.1),
          tauGen m us.1 * (Fintype.card us.2.Partition : ℤ) := by
    refine (Finset.sum_filter_of_ne fun us _ hne ↦ ?_).symm
    by_contra hlt
    have hu0 : us.1 = 0 := by omega
    rw [hu0, tauGen_zero, zero_mul] at hne
    exact hne rfl
  rw [hpos_filter]
  refine Finset.sum_bij
    (fun ts _ ↦ (ts.1 + 1, ts.2))
    (fun ts hts ↦ ?_)
    (fun ts₁ _ ts₂ _ heq ↦ ?_)
    (fun us hus ↦ ?_)
    (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at hts ⊢
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  · exact Prod.ext (by simpa using (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at hus
    have hls : us.2 ≤ l * us.2 := Nat.le_mul_of_pos_left us.2 hl
    refine ⟨(us.1 - 1, us.2), ?_, Prod.ext (by omega) rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
    exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- Equivalent shifted-sum formulation of the prime-modulus congruence for $\tau_{-k}(n + 1)$:
for every prime $l$, every $k \le l$, and every $n \in \mathbb{N}$,
$\tau_{-k}(n + 1) \equiv \sum_{t + ls = n + 1} \tau_{l-k}(t) p(s) \pmod{l}$. -/
theorem tauGen_neg_natCast_succ_modEq_prime_shifted_index {k l : ℕ} (hl : l.Prime) (hkl : k ≤ l)
    (n : ℕ) :
    tauGen (-(k : ℤ)) (n + 1) ≡
      ∑ ts ∈ (Finset.Iic (n + 1) ×ˢ Finset.Iic (n + 1)).filter
          (fun ts ↦ ts.1 + l * ts.2 = n + 1),
        tauGen ((l - k : ℕ) : ℤ) ts.1 * (Fintype.card ts.2.Partition : ℤ) [ZMOD (l : ℤ)] := by
  rw [← sum_shifted_index_eq hl.pos ((l - k : ℕ) : ℤ) n]
  exact tauGen_neg_natCast_succ_modEq_prime hl hkl n

/-- Equivalent shifted-sum formulation of the prime-modulus congruence for $k$-part
partition-weighted weak composition sums: for every prime $l$, every $k \le l$, and every
$n \in \mathbb{N}$,
$\sum_{a_1 + \cdots + a_k = n} \prod_{i=1}^k p(a_i) \equiv
\sum_{t + ls = n + 1} \tau_{l-k}(t) p(s) \pmod{l}$. -/
theorem sum_weakCompositions_partition_modEq_prime_shifted_index {k l : ℕ} (hl : l.Prime)
    (hkl : k ≤ l) (n : ℕ) :
    (∑ a ∈ Finset.CountingToolbox.weakCompositions k n,
        ∏ i : Fin k, (Fintype.card (a i).Partition : ℤ)) ≡
      ∑ ts ∈ (Finset.Iic (n + 1) ×ˢ Finset.Iic (n + 1)).filter
          (fun ts ↦ ts.1 + l * ts.2 = n + 1),
        tauGen ((l - k : ℕ) : ℤ) ts.1 * (Fintype.card ts.2.Partition : ℤ) [ZMOD (l : ℤ)] := by
  rw [← tauGen_neg_natCast_succ_eq_sum_weakCompositions]
  exact tauGen_neg_natCast_succ_modEq_prime_shifted_index hl hkl n

/-! ### 4. Modulo-3 Two-Part Partition Convolution Congruence -/

/-- Modulo-$3$ congruence for two-part partition-weighted weak compositions in terms of Euler's
pentagonal sequence `eulerOmega`:
$\sum_{a_1 + a_2 = n} p(a_1) p(a_2) \equiv \sum_{t + 3s = n} \omega(t) p(s) \pmod{3}$. -/
theorem sum_weakCompositions_two_partition_modEq_three (n : ℕ) :
    (∑ a ∈ Finset.CountingToolbox.weakCompositions 2 n,
        ∏ i : Fin 2, (Fintype.card (a i).Partition : ℤ)) ≡
      ∑ ts ∈ (Finset.Iic n ×ˢ Finset.Iic n).filter (fun ts ↦ ts.1 + 3 * ts.2 = n),
        eulerOmega ts.1 * (Fintype.card ts.2.Partition : ℤ) [ZMOD 3] := by
  have h := sum_weakCompositions_partition_modEq_prime Nat.prime_three (by decide : 2 ≤ 3) n
  have hrhs :
      (∑ ts ∈ (Finset.Iic n ×ˢ Finset.Iic n).filter (fun ts ↦ ts.1 + 3 * ts.2 = n),
          tauGen ((3 - 2 : ℕ) : ℤ) (ts.1 + 1) * (Fintype.card ts.2.Partition : ℤ)) =
        ∑ ts ∈ (Finset.Iic n ×ˢ Finset.Iic n).filter (fun ts ↦ ts.1 + 3 * ts.2 = n),
          eulerOmega ts.1 * (Fintype.card ts.2.Partition : ℤ) := by
    refine Finset.sum_congr rfl fun ts _ ↦ ?_
    rw [show ((3 - 2 : ℕ) : ℤ) = 1 from rfl, tauGen_one_left_succ]
  rwa [hrhs] at h

/-- Modulo-$3$ congruence for the antidiagonal partition convolution:
$\sum_{a + b = n} p(a) p(b) \equiv \sum_{t + 3s = n} \omega(t) p(s) \pmod{3}$. -/
theorem sum_pair_partition_modEq_three (n : ℕ) :
    (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
        (Fintype.card ab.1.Partition : ℤ) * (Fintype.card ab.2.Partition : ℤ)) ≡
      ∑ ts ∈ (Finset.Iic n ×ˢ Finset.Iic n).filter (fun ts ↦ ts.1 + 3 * ts.2 = n),
        eulerOmega ts.1 * (Fintype.card ts.2.Partition : ℤ) [ZMOD 3] := by
  rw [← sum_weakCompositions_two_eq_sum_antidiagonal (fun m ↦ (Fintype.card m.Partition : ℤ))]
  exact sum_weakCompositions_two_partition_modEq_three n

/-! ### 5. Divisibility Criterion for $(l - 3)$-Part Partition Composition Sums -/

/-- Jacobi triangular-number reduction for $(l - 3)$-part partition-weighted weak composition sums
modulo any prime $l \ge 3$:
$\sum_{a_1 + \cdots + a_{l-3} = n} \prod_i p(a_i) \equiv
\sum_{j(j+1)/2 + ls = n} (-1)^j (2j + 1) p(s) \pmod{l}$. -/
theorem sum_weakCompositions_sub_three_modEq_triangular {l : ℕ} (hl : l.Prime) (hl3 : 3 ≤ l)
    (n : ℕ) :
    (∑ a ∈ Finset.CountingToolbox.weakCompositions (l - 3) n,
        ∏ i : Fin (l - 3), (Fintype.card (a i).Partition : ℤ)) ≡
      ∑ js ∈ (triangularLeFinset n ×ˢ Finset.Iic n).filter
          (fun js ↦ triangular js.1 + l * js.2 = n),
        (-1 : ℤ) ^ js.1 * (2 * (js.1 : ℤ) + 1) *
          (Fintype.card js.2.Partition : ℤ) [ZMOD (l : ℤ)] := by
  have h := sum_weakCompositions_partition_modEq_prime hl (by omega : l - 3 ≤ l) n
  have hsub : ((l - (l - 3) : ℕ) : ℤ) = 3 := by omega
  suffices hsum :
      (∑ ts ∈ (Finset.Iic n ×ˢ Finset.Iic n).filter (fun ts ↦ ts.1 + l * ts.2 = n),
          tauGen ((l - (l - 3) : ℕ) : ℤ) (ts.1 + 1) * (Fintype.card ts.2.Partition : ℤ)) =
        ∑ js ∈ (triangularLeFinset n ×ˢ Finset.Iic n).filter
            (fun js ↦ triangular js.1 + l * js.2 = n),
          (-1 : ℤ) ^ js.1 * (2 * (js.1 : ℤ) + 1) * (Fintype.card js.2.Partition : ℤ) by
    rwa [hsum] at h
  simp_rw [hsub, tauGen_three_succ]
  symm
  refine Finset.sum_of_injOn (fun js : ℕ × ℕ ↦ (triangular js.1, js.2))
    (fun js₁ _ js₂ _ heq ↦ Prod.ext (triangular_injective (Prod.mk.inj heq).1) (Prod.mk.inj heq).2)
    (fun js hjs ↦ ?_)
    (fun ts hts hnot ↦ ?_)
    (fun js _ ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_triangularLeFinset,
      Finset.mem_Iic] at hjs ⊢
    exact ⟨⟨hjs.1.1, hjs.1.2⟩, hjs.2⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at hts
    have hnot_tri : ∀ j : ℕ, j * (j + 1) / 2 ≠ ts.1 := by
      intro j hj
      apply hnot
      refine ⟨(j, ts.2), ?_, Prod.ext (by dsimp only; rwa [triangular_def]) rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_triangularLeFinset,
        Finset.mem_Iic]
      have htri : triangular j = ts.1 := by rwa [triangular_def]
      exact ⟨⟨by omega, hts.1.2⟩, by omega⟩
    rw [PowerSeries.coeff_jacobiCubeSeries_eq_zero ℤ hnot_tri, zero_mul]
  · rw [triangular_def, PowerSeries.coeff_jacobiCubeSeries_tri]

/-- Sufficient criterion for divisibility by a prime $l \ge 5$ of the $(l - 3)$-part
partition-weighted weak composition sum: if $m \not\equiv 0 \pmod{l}$ and
$m \not\equiv R((-1)^r \binom{l - 3}{r}, l) \pmod{l}$ for every $0 \le r \le (l - 3) / 2$, then
for every $n \equiv m \pmod{l}$,
$\sum_{a_1 + \cdots + a_{l-3} = n} \prod_{i=1}^{l-3} p(a_i) \equiv 0 \pmod{l}$. -/
theorem sum_weakCompositions_sub_three_modEq_zero {l : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l)
    {m n : ℕ} (hm0 : ¬ ((m : ℤ) ≡ 0 [ZMOD (l : ℤ)]))
    (hmr : ∀ r : ℕ, r ≤ (l - 3) / 2 →
      ¬ ((m : ℤ) ≡ intModRemainder ((-1 : ℤ) ^ r * (Nat.choose (l - 3) r : ℤ)) l [ZMOD (l : ℤ)]))
    (hnm : n ≡ m [MOD l]) :
    (∑ a ∈ Finset.CountingToolbox.weakCompositions (l - 3) n,
        ∏ i : Fin (l - 3), (Fintype.card (a i).Partition : ℤ)) ≡
      0 [ZMOD (l : ℤ)] := by
  have htri := sum_weakCompositions_sub_three_modEq_triangular hl (by omega : 3 ≤ l) n
  suffices hemp :
      ((triangularLeFinset n ×ˢ Finset.Iic n).filter
        (fun js ↦ triangular js.1 + l * js.2 = n)) = ∅ by
    rwa [hemp, Finset.sum_empty] at htri
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro ⟨j, s⟩ hjs
  simp only [Finset.mem_filter, Finset.mem_product, mem_triangularLeFinset,
    Finset.mem_Iic] at hjs
  have htn : triangular j ≡ n [MOD l] := by
    rw [Nat.ModEq, ← hjs.2, Nat.add_mul_mod_self_left]
  have htm : triangular j ≡ m [MOD l] := htn.trans hnm
  have hchoose_eq : triangular j = (j + 1).choose 2 := by
    rw [triangular_def, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  have hm_choose : (m : ℤ) ≡ ((j + 1).choose 2 : ℤ) [ZMOD (l : ℤ)] :=
    (Int.natCast_modEq_iff.mpr (hchoose_eq ▸ htm)).symm
  rcases j with _ | q
  · norm_num at hm_choose
    exact hm0 hm_choose
  · have hmod := choose_add_modEq_prime hl (by omega : 2 < l) q
    have hsub3 : l - 2 - 1 = l - 3 := by omega
    rw [hsub3] at hmod
    have hm_if : (m : ℤ) ≡
        (if q % l ≤ l - 3 then
          (-1 : ℤ) ^ (q % l) * ((l - 3).choose (q % l) : ℤ)
         else 0) [ZMOD (l : ℤ)] :=
      hm_choose.trans hmod
    set r : ℕ := q % l
    by_cases hr : r ≤ l - 3
    · rw [ite_eq_left hr] at hm_if
      have hrem_symm : ∀ x : ℤ, x ≡ intModRemainder x l [ZMOD (l : ℤ)] := fun x ↦ by
        rw [intModRemainder_def]
        exact (Int.mod_modEq x (l : ℤ)).symm
      by_cases hr2 : r ≤ (l - 3) / 2
      · exact hmr r hr2 (hm_if.trans (hrem_symm _))
      · set r' : ℕ := l - 3 - r
        have hr'2 : r' ≤ (l - 3) / 2 := by omega
        obtain ⟨d, hd⟩ := hl.odd_of_ne_two (by omega)
        have hsign : (-1 : ℤ) ^ r = (-1 : ℤ) ^ r' := by
          have heven : r + r' = 2 * (d - 1) := by omega
          have hprod : (-1 : ℤ) ^ r * (-1 : ℤ) ^ r' = 1 := by
            rw [← pow_add, heven, pow_mul]
            norm_num
          calc (-1 : ℤ) ^ r
            _ = (-1 : ℤ) ^ r * ((-1 : ℤ) ^ r * (-1 : ℤ) ^ r') := by rw [hprod, mul_one]
            _ = ((-1 : ℤ) ^ 2) ^ r * (-1 : ℤ) ^ r' := by rw [← mul_assoc, ← sq, pow_right_comm]
            _ = (-1 : ℤ) ^ r' := by norm_num
        have hch : (l - 3).choose r = (l - 3).choose r' := (Nat.choose_symm hr).symm
        rw [hsign, hch] at hm_if
        exact hmr r' hr'2 (hm_if.trans (hrem_symm _))
    · rw [ite_eq_right hr] at hm_if
      exact hm0 hm_if

/-! ### 6. Ramanujan's Modulo-7 Congruence for $\tau(7n)$ -/

/-- Ramanujan's modulo-$7$ congruence: for every $n \in \mathbb{N}$,
`ModularForm.ramanujanTau (7 * n) ≡ 0 [ZMOD 7]`. -/
theorem ramanujanTau_seven_mul_modEq_zero (n : ℕ) :
    ModularForm.ramanujanTau (7 * n) ≡ 0 [ZMOD 7] := by
  rcases n with _ | d
  · simp
  · have hidx : 7 * (d + 1) = (7 * d + 6) + 1 := by omega
    rw [hidx, ← tauGen_twentyFour, tauGen_succ, show (24 : ℤ) = ((24 : ℕ) : ℤ) from rfl,
      tauGenUnitSeries_natCast]
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    rw [show (7 : ℤ) = ((7 : ℕ) : ℤ) from rfl, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
    set P : (ZMod 7)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 7)
    set J : (ZMod 7)⟦X⟧ := PowerSeries.jacobiCubeSeries (ZMod 7)
    have hlhs :
        (((PowerSeries.pentagonalSeries ℤ) ^ 24).coeff (7 * d + 6) : ZMod 7) =
          (P ^ 24).coeff (7 * d + 6) := by
      change (Int.castRingHom (ZMod 7))
        (((PowerSeries.pentagonalSeries ℤ) ^ 24).coeff (7 * d + 6)) = _
      rw [← PowerSeries.coeff_map, map_pow, PowerSeries.map_pentagonalSeries]
    have hJ7 : J ^ 7 = PowerSeries.expand 7 (Fact.out : Nat.Prime 7).ne_zero J := by
      simpa [ZMod.card 7] using (FiniteField.PowerSeries.expand_card (K := ZMod 7) J).symm
    have hP24 : P ^ 24 = J * PowerSeries.expand 7 (Fact.out : Nat.Prime 7).ne_zero J := by
      have h24 : (24 : ℕ) = 3 + 3 * 7 := rfl
      rw [h24, pow_add, pow_mul, PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries (ZMod 7),
        hJ7]
    rw [hlhs, hP24, coeff_mul_expand_eq_sum_filter J J (by decide : 0 < 7) (7 * d + 6)]
    refine Finset.sum_eq_zero fun ts hts ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at hts
    by_cases htri : ∃ m : ℕ, m * (m + 1) / 2 = ts.1
    · obtain ⟨m, hm⟩ := htri
      rcases m with _ | q
      · simp only [Nat.zero_mul, Nat.zero_div] at hm
        omega
      · have hchoose_eq : (q + 1) * (q + 1 + 1) / 2 = (q + 2).choose 2 := by
          rw [Nat.choose_two_right]
          congr 1
          change (q + 1) * (q + 2) = (q + 2) * (q + 1)
          ring
        have hmod6 : ((q + 2).choose 2 : ℤ) ≡ 6 [ZMOD 7] := by
          have hnat : (q + 2).choose 2 ≡ 6 [MOD 7] := by
            rw [Nat.ModEq]
            omega
          exact_mod_cast hnat
        have hlem := choose_add_modEq_prime (by decide : Nat.Prime 7) (by decide : 2 < 7) q
        set r : ℕ := q % 7
        have hcomb :
            (if r ≤ 4 then (-1 : ℤ) ^ r * (Nat.choose 4 r : ℤ) else 0) ≡ 6 [ZMOD 7] :=
          hlem.symm.trans hmod6
        have hr7 : r < 7 := Nat.mod_lt q (by decide)
        have hr2 : r = 2 := by
          revert hcomb
          interval_cases r <;> decide
        have h2m1 : (2 * ((q + 1 : ℕ) : ZMod 7) + 1) = 0 := by
          have hdiv : 7 ∣ 2 * (q + 1) + 1 := ⟨2 * (q / 7) + 1, by omega⟩
          have hc := (ZMod.natCast_eq_zero_iff (2 * (q + 1) + 1) 7).mpr hdiv
          simpa [Nat.cast_add, Nat.cast_mul] using hc
        rw [← hm]
        have hJ : J.coeff ((q + 1) * (q + 1 + 1) / 2) = 0 := by
          rw [PowerSeries.coeff_jacobiCubeSeries_tri (ZMod 7) (q + 1), h2m1, mul_zero]
        rw [hJ, zero_mul]
    · push Not at htri
      rw [PowerSeries.coeff_jacobiCubeSeries_eq_zero (ZMod 7) htri, zero_mul]

/-- Generalized-tau form of Ramanujan's modulo-$7$ congruence:
`tauGen 24 (7 * n) ≡ 0 [ZMOD 7]` for every $n \in \mathbb{N}$. -/
theorem tauGen_twentyFour_seven_mul_modEq_zero (n : ℕ) :
    tauGen 24 (7 * n) ≡ 0 [ZMOD 7] := by
  rw [tauGen_twentyFour]
  exact ramanujanTau_seven_mul_modEq_zero n

/-! ### 7. Intended-Domain Joint Non-Vacuity Witnesses -/

private lemma pentagonal_filter_eq_of_le_nine {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) :
    ((Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n)) =
      ({1, -1, 2, -2} : Finset ℤ).filter (fun k ↦ pentagonal k ≤ n) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hk0, hp⟩
    refine ⟨?_, hp⟩
    have hmul := two_mul_natCast_pentagonal k
    have hbound : k * (3 * k - 1) ≤ 18 := by
      have hp2 : (2 : ℤ) * (pentagonal k : ℤ) ≤ 18 := by omega
      linarith
    have hk_lo : -2 ≤ k := by by_contra! hbad; nlinarith
    have hk_hi : k ≤ 2 := by by_contra! hbad; nlinarith
    interval_cases k <;> omega
  · rintro ⟨hk, hp⟩
    refine ⟨neg_le_and_le_of_pentagonal_le hp, ?_, hp⟩
    rcases hk with rfl | rfl | rfl | rfl <;> decide

private lemma card_partition_low_values :
    (Fintype.card (Nat.Partition 0) : ℤ) = 1 ∧
      (Fintype.card (Nat.Partition 1) : ℤ) = 1 ∧
      (Fintype.card (Nat.Partition 2) : ℤ) = 2 ∧
      (Fintype.card (Nat.Partition 3) : ℤ) = 3 ∧
      (Fintype.card (Nat.Partition 4) : ℤ) = 5 ∧
      (Fintype.card (Nat.Partition 5) : ℤ) = 7 ∧
      (Fintype.card (Nat.Partition 6) : ℤ) = 11 ∧
      (Fintype.card (Nat.Partition 7) : ℤ) = 15 ∧
      (Fintype.card (Nat.Partition 8) : ℤ) = 22 ∧
      (Fintype.card (Nat.Partition 9) : ℤ) = 30 := by
  have hp1 : pentagonal 1 = 1 := by simp [pentagonal_def]
  have hpm1 : pentagonal (-1) = 2 := by simp [pentagonal_def]
  have hp2 : pentagonal 2 = 5 := by simp [pentagonal_def]
  have hpm2 : pentagonal (-2) = 7 := by simp [pentagonal_def]
  have c0 := card_partition_zero
  have c1 := card_partition_one
  have step : ∀ n : ℕ, 1 ≤ n → n ≤ 9 →
      (Fintype.card n.Partition : ℤ) =
        (if 1 ≤ n then (Fintype.card (n - 1).Partition : ℤ) else 0) +
        (if 2 ≤ n then (Fintype.card (n - 2).Partition : ℤ) else 0) -
        (if 5 ≤ n then (Fintype.card (n - 5).Partition : ℤ) else 0) -
        (if 7 ≤ n then (Fintype.card (n - 7).Partition : ℤ) else 0) := by
    intro n hn1 hn9
    rw [Nat.Partition.card_partition_eq_sum_neg_negOnePow hn1,
      pentagonal_filter_eq_of_le_nine hn1 hn9, Finset.sum_filter,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hp1, hpm1, hp2, hpm2]
    rw [show -Int.negOnePow 1 = (1 : ℤ) by decide,
      show -Int.negOnePow (-1) = (1 : ℤ) by decide,
      show -Int.negOnePow 2 = (-1 : ℤ) by decide,
      show -Int.negOnePow (-2) = (-1 : ℤ) by decide]
    have hneg_if : ∀ (P : Prop) [Decidable P] (x : ℤ),
        (if P then -x else 0) = -(if P then x else 0) := fun _ _ _ ↦ by split_ifs <;> ring
    simp only [one_mul, neg_one_mul]
    rw [hneg_if, hneg_if]
    ring
  have c2 : (Fintype.card (Nat.Partition 2) : ℤ) = 2 := by
    rw [step 2 (by decide) (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), c1, c0]; ring
  have c3 : (Fintype.card (Nat.Partition 3) : ℤ) = 3 := by
    rw [step 3 (by decide) (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), c2, c1]; ring
  have c4 : (Fintype.card (Nat.Partition 4) : ℤ) = 5 := by
    rw [step 4 (by decide) (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), c3, c2]; ring
  have c5 : (Fintype.card (Nat.Partition 5) : ℤ) = 7 := by
    rw [step 5 (by decide) (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
      ite_eq_left (by decide), ite_eq_right (by decide), c4, c3, c0]; ring
  have c6 : (Fintype.card (Nat.Partition 6) : ℤ) = 11 := by
    rw [step 6 (by decide) (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
      ite_eq_left (by decide), ite_eq_right (by decide), c5, c4, c1]; ring
  have c7 : (Fintype.card (Nat.Partition 7) : ℤ) = 15 := by
    rw [step 7 (by decide) (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
      ite_eq_left (by decide), ite_eq_left (by decide), c6, c5, c2, c0]; ring
  have c8 : (Fintype.card (Nat.Partition 8) : ℤ) = 22 := by
    rw [step 8 (by decide) (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
      ite_eq_left (by decide), ite_eq_left (by decide), c7, c6, c3, c1]; ring
  have c9 : (Fintype.card (Nat.Partition 9) : ℤ) = 30 := by
    rw [step 9 (by decide) (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
      ite_eq_left (by decide), ite_eq_left (by decide), c8, c7, c4, c2]; ring
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩

private lemma coeff_nine_partitionSeries_pow_four :
    ((Nat.Partition.partitionSeries ℤ) ^ 4).coeff 9 = 5180 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := card_partition_low_values
  set V : ℤ⟦X⟧ := Nat.Partition.partitionSeries ℤ
  have sq_coeff : ∀ k : ℕ, (V ^ 2).coeff k = ∑ i ∈ Finset.range (k + 1),
      (Fintype.card i.Partition : ℤ) * (Fintype.card (k - i).Partition : ℤ) := fun k ↦ by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [V]
  change (V ^ 4).coeff 9 = 5180
  rw [show V ^ 4 = V ^ 2 * V ^ 2 by ring, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sq_coeff]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]
  ring

/-- Intended-domain joint non-vacuity witness at prime $l = 7$, residue $m = 2$, and $n = 9$:
all hypotheses of `sum_weakCompositions_sub_three_modEq_zero` hold simultaneously, and the $4$-part
partition-weighted weak composition sum equals $5180 = 7 \times 740 > 0$ and satisfies
$\equiv 0 \pmod{7}$. -/
theorem corollary_four_four_nonvacuity_seven :
    Nat.Prime 7 ∧ 5 ≤ 7 ∧ ¬ ((2 : ℤ) ≡ 0 [ZMOD (7 : ℤ)]) ∧
      (∀ r : ℕ, r ≤ (7 - 3) / 2 →
        ¬ ((2 : ℤ) ≡
          intModRemainder ((-1 : ℤ) ^ r * (Nat.choose (7 - 3) r : ℤ)) 7 [ZMOD (7 : ℤ)])) ∧
      9 ≡ 2 [MOD 7] ∧
      (∑ a ∈ Finset.CountingToolbox.weakCompositions (7 - 3) 9,
          ∏ i : Fin (7 - 3), (Fintype.card (a i).Partition : ℤ)) = 5180 ∧
      (∑ a ∈ Finset.CountingToolbox.weakCompositions (7 - 3) 9,
          ∏ i : Fin (7 - 3), (Fintype.card (a i).Partition : ℤ)) ≡ 0 [ZMOD 7] := by
  have hl : Nat.Prime 7 := by decide
  have hl5 : 5 ≤ 7 := by decide
  have hm0 : ¬ ((2 : ℤ) ≡ 0 [ZMOD (7 : ℤ)]) := by decide
  have hmr : ∀ r : ℕ, r ≤ (7 - 3) / 2 →
      ¬ ((2 : ℤ) ≡
        intModRemainder ((-1 : ℤ) ^ r * (Nat.choose (7 - 3) r : ℤ)) 7 [ZMOD (7 : ℤ)]) := by
    intro r hr
    rw [intModRemainder_def]
    interval_cases r <;> decide
  have hnm : 9 ≡ 2 [MOD 7] := by decide
  have hval :
      (∑ a ∈ Finset.CountingToolbox.weakCompositions (7 - 3) 9,
          ∏ i : Fin (7 - 3), (Fintype.card (a i).Partition : ℤ)) = 5180 := by
    rw [← tauGen_neg_natCast_succ_eq_sum_weakCompositions, tauGen_neg_natCast_succ]
    exact coeff_nine_partitionSeries_pow_four
  exact ⟨hl, hl5, hm0, hmr, hnm, hval, sum_weakCompositions_sub_three_modEq_zero hl hl5 hm0 hmr hnm⟩

/-- Second intended-domain joint non-vacuity witness at prime $l = 11$, residue $m = 2$, and
$n = 13$: all hypotheses of `sum_weakCompositions_sub_three_modEq_zero` hold simultaneously for the
$8$-part partition-weighted weak composition sum of $13$, which is strictly positive and congruent
to $0$ modulo $11$. -/
theorem corollary_four_four_nonvacuity_eleven :
    Nat.Prime 11 ∧ 5 ≤ 11 ∧ ¬ ((2 : ℤ) ≡ 0 [ZMOD (11 : ℤ)]) ∧
      (∀ r : ℕ, r ≤ (11 - 3) / 2 →
        ¬ ((2 : ℤ) ≡
          intModRemainder ((-1 : ℤ) ^ r * (Nat.choose (11 - 3) r : ℤ)) 11 [ZMOD (11 : ℤ)])) ∧
      13 ≡ 2 [MOD 11] ∧
      0 < (∑ a ∈ Finset.CountingToolbox.weakCompositions (11 - 3) 13,
          ∏ i : Fin (11 - 3), (Fintype.card (a i).Partition : ℤ)) ∧
      (∑ a ∈ Finset.CountingToolbox.weakCompositions (11 - 3) 13,
          ∏ i : Fin (11 - 3), (Fintype.card (a i).Partition : ℤ)) ≡ 0 [ZMOD 11] := by
  have hl : Nat.Prime 11 := by decide
  have hl5 : 5 ≤ 11 := by decide
  have hm0 : ¬ ((2 : ℤ) ≡ 0 [ZMOD (11 : ℤ)]) := by decide
  have hmr : ∀ r : ℕ, r ≤ (11 - 3) / 2 →
      ¬ ((2 : ℤ) ≡
        intModRemainder ((-1 : ℤ) ^ r * (Nat.choose (11 - 3) r : ℤ)) 11 [ZMOD (11 : ℤ)]) := by
    intro r hr
    rw [intModRemainder_def]
    interval_cases r <;> decide
  have hnm : 13 ≡ 2 [MOD 11] := by decide
  exact ⟨hl, hl5, hm0, hmr, hnm, sum_weakCompositions_partition_pos (by decide) 13,
    sum_weakCompositions_sub_three_modEq_zero hl hl5 hm0 hmr hnm⟩

private lemma ramanujanTau_seven_eq : ModularForm.ramanujanTau 7 = -16744 := by
  rw [← tauGen_twentyFour, show (7 : ℕ) = 6 + 1 from rfl, tauGen_succ,
    show (24 : ℤ) = ((24 : ℕ) : ℤ) from rfl, tauGenUnitSeries_natCast]
  rw [show (24 : ℕ) = 3 * 8 from rfl, pow_mul,
    PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]
  obtain ⟨j0, j1, j2, j3⟩ := PowerSeries.jacobiCubeSeries_low_coeffs ℤ
  set J : ℤ⟦X⟧ := PowerSeries.jacobiCubeSeries ℤ
  have j_gap : ∀ m : ℕ, 3 < m → m < 6 → J.coeff m = 0 := fun m hm3 hm6 ↦
    PowerSeries.coeff_jacobiCubeSeries_eq_zero ℤ fun k hk ↦ by
      rcases le_or_gt k 3 with hle | hgt
      · interval_cases k <;> omega
      · have hmul := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
        nlinarith
  have j4 : J.coeff 4 = 0 := j_gap 4 (by decide) (by decide)
  have j5 : J.coeff 5 = 0 := j_gap 5 (by decide) (by decide)
  have j6 : J.coeff 6 = -7 := by
    have h := PowerSeries.coeff_jacobiCubeSeries_tri ℤ 3; norm_num at h; exact h
  have sqJ : ∀ f : ℤ⟦X⟧, ∀ k : ℕ, (f ^ 2).coeff k =
      ∑ i ∈ Finset.range (k + 1), f.coeff i * f.coeff (k - i) := fun f k ↦ by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have a0 : (J ^ 2).coeff 0 = 1 := by rw [sqJ J 0, Finset.sum_range_one, Nat.sub_zero, j0]; ring
  have a1 : (J ^ 2).coeff 1 = -6 := by
    rw [sqJ J 1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; rw [j0, j1]; ring
  have a2 : (J ^ 2).coeff 2 = 9 := by
    rw [sqJ J 2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; rw [j0, j1, j2]; ring
  have a3 : (J ^ 2).coeff 3 = 10 := by
    rw [sqJ J 3]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [j0, j1, j2, j3]; ring
  have a4 : (J ^ 2).coeff 4 = -30 := by
    rw [sqJ J 4]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [j0, j1, j2, j3, j4]; ring
  have a5 : (J ^ 2).coeff 5 = 0 := by
    rw [sqJ J 5]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [j0, j1, j2, j3, j4, j5]; ring
  have a6 : (J ^ 2).coeff 6 = 11 := by
    rw [sqJ J 6]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [j0, j1, j2, j3, j4, j5, j6]; ring
  change (J ^ 8).coeff 6 = -16744
  rw [show J ^ 8 = ((J ^ 2) ^ 2) ^ 2 by ring, sqJ ((J ^ 2) ^ 2) 6]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sqJ (J ^ 2)]
  rw [a0, a1, a2, a3, a4, a5, a6]
  ring

/-- Infinite non-vacuity family for Ramanujan's modulo-$7$ congruence:
`ModularForm.ramanujanTau 7 = -16744`, and for every $r \in \mathbb{N}$,
`ModularForm.ramanujanTau (7 * 7 ^ r)` is a non-zero integer congruent to $0$ modulo $7$. -/
theorem corollary_four_five_nonvacuity_prime_pow :
    ModularForm.ramanujanTau 7 = -16744 ∧
      ∀ r : ℕ,
        ModularForm.ramanujanTau (7 * 7 ^ r) ≠ 0 ∧
          ModularForm.ramanujanTau (7 * 7 ^ r) ≡ 0 [ZMOD 7] := by
  refine ⟨ramanujanTau_seven_eq, fun r ↦ ⟨?_, ramanujanTau_seven_mul_modEq_zero (7 ^ r)⟩⟩
  rw [← pow_succ']
  exact ModularForm.ramanujanTau_prime_pow_ne_zero (by decide : Nat.Prime 7)
    (by rw [ramanujanTau_seven_eq]; decide) (r + 1)

end Papers.arxiv_2509_26559
