module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Mandal, "Exploring the Relationships
   Between the Divisors of Friends of $10$", arXiv:2504.08295 (v1),
   https://arxiv.org/abs/2504.08295, DOI: https://doi.org/10.5281/zenodo.15206287. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08295.Basic
public import Papers.arxiv_2504_08295.Exponents

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Congruence Relations and Lower Bounds for Friends of $10$

Formalization of Proposition 2.3, Theorems 1.3, 1.4, and 1.5, the $a = 1$ linear-form
application, and the $\omega(F)$-dependent lower bound corollary (Corollary 1.6) from Sagar Mandal,
*Exploring the Relationships Between the Divisors of Friends of $10$* (`arXiv:2504.08295v1`):
* **Proposition 2.3**: Modulo-$8$ residue classification of $\sigma_1(5^{2a})$
  according to $a \bmod 4 \in \{0, 1, 2, 3\}$ (`sigma_one_five_pow_two_mul_mod_eight`).
* **Theorem 1.3**: If $F = 5^{2a} Q^2$ ($a \ge 1$, $Q$ odd, $\gcd(5, Q) = 1$)
  is a friend of $10$, then $\sigma_1(5^{2a}) + \sigma_1(Q^2) \equiv 6 \pmod 8$ if and only if
  $a$ is even (`sigma_one_add_sigma_one_sq_mod_eight_eq_six_iff`).
* **Theorem 1.4**: If $F = 5^{2a} Q^2$ ($a \ge 1$, $Q$ odd, $\gcd(5, Q) = 1$)
  is a friend of $10$, then $\sigma_1(5^{2a}) + \sigma_1(Q^2) \equiv 2 \pmod 8$ if and only if
  $a$ is odd (`sigma_one_add_sigma_one_sq_mod_eight_eq_two_iff`).
* **Section 1 $a = 1$ application (lines 100–120)**: If $F = 5^2 Q^2$ ($Q$ odd,
  $\gcd(15, Q) = 1$) is a friend of $10$, then $\sigma_1(Q^2) \equiv 3 \pmod 8$,
  $45 Q^2 = 31 \sigma_1(Q^2)$, and $Q^2 = 248 t' + 217$, $F = 6200 t' + 5425$ for some
  $t' \in \mathbb{N}$ (`friendOfTen_twentyFive_mul_sq_form`).
* **Theorem 1.5**: Strict AM-GM lower bound
  $F > \frac{25}{81} \prod_{i=1}^{\omega(F)} (2 a_i + 1)^2$
  (`lt_of_isFriendOfTen_indexed` and `lt_of_isFriendOfTen_primeFactors`).
* **Corollary 1.6 (Section 1, lines 128–135)**: Unconditional lower bound
  $F > 625 \cdot 9^{\omega(F) - 3}$ for every friend $F$ of $10$
  (`sixHundredTwentyFive_mul_nine_pow_lt_of_isFriendOfTen`).

## Main declarations

- `Papers.arxiv_2504_08295.sigma_one_five_pow_two_mul_mod_eight`: Proposition 2.3.
- `Papers.arxiv_2504_08295.sigma_one_add_sigma_one_sq_mod_eight_eq_six_iff`: Theorem 1.3.
- `Papers.arxiv_2504_08295.sigma_one_add_sigma_one_sq_mod_eight_eq_two_iff`: Theorem 1.4.
- `Papers.arxiv_2504_08295.friendOfTen_twentyFive_mul_sq_form`: Section 1 $F = 25 Q^2$
  congruence and linear parametrization.
- `Papers.arxiv_2504_08295.lt_of_isFriendOfTen_indexed` and
  `Papers.arxiv_2504_08295.lt_of_isFriendOfTen_primeFactors`: Theorem 1.5.
- `Papers.arxiv_2504_08295.sixHundredTwentyFive_mul_nine_pow_lt_of_isFriendOfTen`: Corollary 1.6.

## Source correspondence

- `main.tex`, Section 2, Proposition 2.3 (lines 160–198):
  `sigma_one_five_pow_two_mul_mod_eight`.
- `main.tex`, Theorem 1.3 (lines 94–96) &
  Section 2.3 (lines 230–257): `sigma_one_add_sigma_one_sq_mod_eight_eq_six_iff`.
- `main.tex`, Theorem 1.4 (lines 97–99) &
  Section 2.4 (lines 259–286): `sigma_one_add_sigma_one_sq_mod_eight_eq_two_iff`.
- `main.tex`, Section 1 (lines 100–120 & Eq. (2)):
  `friendOfTen_twentyFive_mul_sq_form`.
- `main.tex`, Theorem 1.5 (lines 124–126) &
  Section 2.5 (lines 287–315): `lt_of_isFriendOfTen_indexed`,
  `lt_of_isFriendOfTen_primeFactors`.
- `main.tex`, Corollary 1.6 (lines 128–135):
  `sixHundredTwentyFive_mul_nine_pow_lt_of_isFriendOfTen`.
-/

@[expose] public section

namespace Papers.arxiv_2504_08295

open Finset
open scoped ArithmeticFunction.sigma

section ModuloEightCongruences

/-- **Proposition 2.3** (lines 160–198): for any $a \in \mathbb{N}$ (in
particular any positive integer $a$), the residue of $\sigma_1(5^{2a})$ modulo $8$ is determined
by $a \bmod 4$:
* $a \equiv 0 \pmod 4 \implies \sigma_1(5^{2a}) \equiv 1 \pmod 8$,
* $a \equiv 1 \pmod 4 \implies \sigma_1(5^{2a}) \equiv 7 \pmod 8$,
* $a \equiv 2 \pmod 4 \implies \sigma_1(5^{2a}) \equiv 5 \pmod 8$,
* $a \equiv 3 \pmod 4 \implies \sigma_1(5^{2a}) \equiv 3 \pmod 8$. -/
theorem sigma_one_five_pow_two_mul_mod_eight (a : ℕ) :
    (a % 4 = 0 → σ 1 (5 ^ (2 * a)) % 8 = 1) ∧
      (a % 4 = 1 → σ 1 (5 ^ (2 * a)) % 8 = 7) ∧
      (a % 4 = 2 → σ 1 (5 ^ (2 * a)) % 8 = 5) ∧
      (a % 4 = 3 → σ 1 (5 ^ (2 * a)) % 8 = 3) := by
  induction a with
  | zero => decide
  | succ k ih =>
    have hstep : σ 1 (5 ^ (2 * (k + 1))) = 25 * σ 1 (5 ^ (2 * k)) + 6 := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 from by ring,
        ArithmeticFunction.sigma_prime_pow_succ Nat.prime_five,
        ArithmeticFunction.sigma_prime_pow_succ Nat.prime_five, pow_one]
      ring
    omega

private lemma five_pow_odd_mod_eight {n : ℕ} (hn : Odd n) : 5 ^ n % 8 = 5 := by
  obtain ⟨k, rfl⟩ := hn
  induction k with
  | zero => decide
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 from by ring, pow_add, Nat.mul_mod, ih]
    decide

private lemma odd_sq_mod_eight {Q : ℕ} (hQ : Odd Q) : Q ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hQ
  have hsq : (2 * k + 1) ^ 2 = 4 * k * (k + 1) + 1 := by ring
  have heven : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m * (k + 1), by rw [hm]; ring⟩
    · exact ⟨k * (m + 1), by rw [hm]; ring⟩
  obtain ⟨t, ht⟩ := heven
  rw [hsq, show 4 * k * (k + 1) + 1 = 4 * (k * (k + 1)) + 1 from by ring, ht]
  omega

private lemma friendOfTen_sigma_prod_mod_eight {F a Q : ℕ} (hF : IsFriendOfTen F)
    (hform : F = 5 ^ (2 * a) * Q ^ 2) (ha : 1 ≤ a) (hQ : Odd Q) (hcop : Nat.Coprime 5 Q) :
    (σ 1 (5 ^ (2 * a)) * σ 1 (Q ^ 2)) % 8 = 5 := by
  rw [hF.sigma_one_five_pow_mul_sigma_one_sq_eq hform ha hcop]
  have h5_odd : Odd (2 * a - 1) := ⟨a - 1, by omega⟩
  have h5_mod : 5 ^ (2 * a - 1) % 8 = 5 := five_pow_odd_mod_eight h5_odd
  have hQ_mod : Q ^ 2 % 8 = 1 := odd_sq_mod_eight hQ
  rw [Nat.mul_mod, Nat.mul_mod 9, h5_mod, hQ_mod]

/-- **Theorem 1.3** (lines 94–96 & Section 2.3, lines 230–257):
if $F = 5^{2a} Q^2$ ($a \ge 1$, $Q$ odd, $\gcd(5, Q) = 1$) is a friend of $10$, then
$\sigma_1(5^{2a}) + \sigma_1(Q^2) \equiv 6 \pmod 8$ if and only if $a$ is even. -/
theorem sigma_one_add_sigma_one_sq_mod_eight_eq_six_iff {F a Q : ℕ} (hF : IsFriendOfTen F)
    (hform : F = 5 ^ (2 * a) * Q ^ 2) (ha : 1 ≤ a) (hQ : Odd Q) (hcop : Nat.Coprime 5 Q) :
    (σ 1 (5 ^ (2 * a)) + σ 1 (Q ^ 2)) % 8 = 6 ↔ Even a := by
  have hprod := friendOfTen_sigma_prod_mod_eight hF hform ha hQ hcop
  have hprop := sigma_one_five_pow_two_mul_mod_eight a
  have hmod4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rw [Nat.mul_mod] at hprod
  constructor
  · intro hsum
    rcases hmod4 with h0 | h1 | h2 | h3
    · exact ⟨a / 2, by omega⟩
    · have h7 := hprop.2.1 h1
      rw [h7] at hprod
      omega
    · exact ⟨a / 2, by omega⟩
    · have h3' := hprop.2.2.2 h3
      rw [h3'] at hprod
      omega
  · intro heven
    have h02 : a % 4 = 0 ∨ a % 4 = 2 := by
      obtain ⟨k, hk⟩ := heven
      omega
    rcases h02 with h0 | h2
    · have h1 := hprop.1 h0
      rw [h1] at hprod
      omega
    · have h5 := hprop.2.2.1 h2
      rw [h5] at hprod
      omega

/-- **Theorem 1.4** (lines 97–99 & Section 2.4, lines 259–286):
if $F = 5^{2a} Q^2$ ($a \ge 1$, $Q$ odd, $\gcd(5, Q) = 1$) is a friend of $10$, then
$\sigma_1(5^{2a}) + \sigma_1(Q^2) \equiv 2 \pmod 8$ if and only if $a$ is odd. -/
theorem sigma_one_add_sigma_one_sq_mod_eight_eq_two_iff {F a Q : ℕ} (hF : IsFriendOfTen F)
    (hform : F = 5 ^ (2 * a) * Q ^ 2) (ha : 1 ≤ a) (hQ : Odd Q) (hcop : Nat.Coprime 5 Q) :
    (σ 1 (5 ^ (2 * a)) + σ 1 (Q ^ 2)) % 8 = 2 ↔ Odd a := by
  have hprod := friendOfTen_sigma_prod_mod_eight hF hform ha hQ hcop
  have hprop := sigma_one_five_pow_two_mul_mod_eight a
  have hmod4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rw [Nat.mul_mod] at hprod
  constructor
  · intro hsum
    rcases hmod4 with h0 | h1 | h2 | h3
    · have h1' := hprop.1 h0
      rw [h1'] at hprod
      omega
    · exact ⟨a / 2, by omega⟩
    · have h5 := hprop.2.2.1 h2
      rw [h5] at hprod
      omega
    · exact ⟨a / 2, by omega⟩
  · intro hodd
    have h13 : a % 4 = 1 ∨ a % 4 = 3 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    rcases h13 with h1 | h3
    · have h7 := hprop.2.1 h1
      rw [h7] at hprod
      omega
    · have h3' := hprop.2.2.2 h3
      rw [h3'] at hprod
      omega

/-- Worked application of Theorem 1.4 in Section 1 (lines 100–120 & Eq. (2)):
if $F = 5^2 Q^2$ ($Q$ odd, $\gcd(5, Q) = 1$) is a friend of $10$, then $\sigma_1(Q^2) \equiv 3
\pmod 8$, $45 Q^2 = 31 \sigma_1(Q^2)$, and there exists $t' \in \mathbb{N}$ such that
$Q^2 = 248 t' + 217$ and $F = 6200 t' + 5425$. -/
theorem friendOfTen_twentyFive_mul_sq_form {F Q : ℕ} (hF : IsFriendOfTen F)
    (hform : F = 5 ^ 2 * Q ^ 2) (hQ : Odd Q) (hcop : Nat.Coprime 5 Q) :
    σ 1 (Q ^ 2) % 8 = 3 ∧ 45 * Q ^ 2 = 31 * σ 1 (Q ^ 2) ∧
      ∃ t' : ℕ, Q ^ 2 = 248 * t' + 217 ∧ F = 6200 * t' + 5425 := by
  have hform1 : F = 5 ^ (2 * 1) * Q ^ 2 := by simpa using hform
  have hthm4 := (sigma_one_add_sigma_one_sq_mod_eight_eq_two_iff hF hform1
    (by decide : 1 ≤ 1) hQ hcop).mpr odd_one
  have hfund := hF.sigma_one_five_pow_mul_sigma_one_sq_eq hform1 (by decide : 1 ≤ 1) hcop
  have hsig25 : σ 1 (5 ^ 2) = 31 := by decide +kernel
  have hsig_mod8 : σ 1 (Q ^ 2) % 8 = 3 := by
    rw [show 2 * 1 = 2 from rfl, hsig25] at hthm4
    omega
  have h45 : 45 * Q ^ 2 = 31 * σ 1 (Q ^ 2) := by
    rw [show 2 * 1 = 2 from rfl, hsig25] at hfund
    norm_num at hfund
    exact hfund.symm
  obtain ⟨t, ht⟩ : ∃ t : ℕ, σ 1 (Q ^ 2) = 8 * t + 3 :=
    ⟨σ 1 (Q ^ 2) / 8, by omega⟩
  have h45_dvd : 45 ∣ 8 * t + 3 :=
    (show Nat.Coprime 45 31 by decide).dvd_of_dvd_mul_left
      ⟨Q ^ 2, by rw [← ht, ← h45]⟩
  obtain ⟨t', ht'⟩ : ∃ t' : ℕ, t = 45 * t' + 39 := ⟨t / 45, by omega⟩
  have hQ2 : Q ^ 2 = 248 * t' + 217 := by nlinarith
  refine ⟨hsig_mod8, h45, t', hQ2, ?_⟩
  rw [hform, hQ2]
  ring

end ModuloEightCongruences

section LowerBounds

private lemma geom_sum_index_eq (a : ℕ) :
    ∑ j ∈ Finset.range (2 * a + 1), j = a * (2 * a + 1) := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 from by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

/-- Strict AM-GM lower bound on $\sigma_1(p^{2a})$ for a prime $p$ and $a \ge 1$
(Section 2.5, lines 288–293): $(2a + 1) p^a < \sigma_1(p^{2a})$. -/
theorem two_mul_add_one_mul_pow_lt_sigma_one_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    (2 * a + 1) * p ^ a < σ 1 (p ^ (2 * a)) := by
  let s : Finset ℕ := Finset.range (2 * a + 1)
  let N : ℝ := ((2 * a + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (by omega)
  let w : ℕ → ℝ := fun _ ↦ 1 / N
  let z : ℕ → ℝ := fun j ↦ (p : ℝ) ^ j
  have hw_pos : ∀ j ∈ s, 0 < w j := fun _ _ ↦ div_pos zero_lt_one hN_pos
  have hw_sum : ∑ j ∈ s, w j = 1 := by
    simp only [s, w, Finset.sum_const, Finset.card_range, nsmul_eq_mul, N]
    exact mul_one_div_cancel hN_pos.ne'
  have hz_nonneg : ∀ j ∈ s, 0 ≤ z j := fun j _ ↦ pow_nonneg (Nat.cast_nonneg p) j
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have h0_mem : 0 ∈ s := Finset.mem_range.mpr (by omega)
  have h1_mem : 1 ∈ s := Finset.mem_range.mpr (by omega)
  have hne01 : z 0 ≠ z 1 := by
    simp only [z, pow_zero, pow_one]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp.two_le
    linarith
  have hamgm := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos s w z hw_pos hw_sum hz_nonneg).mpr
    ⟨0, h0_mem, 1, h1_mem, hne01⟩
  have hlhs : ∏ j ∈ s, z j ^ w j = (p : ℝ) ^ a := by
    calc ∏ j ∈ s, ((p : ℝ) ^ j) ^ (1 / N)
        = ∏ j ∈ s, (p : ℝ) ^ ((j : ℝ) * (1 / N)) :=
            Finset.prod_congr rfl fun j _ ↦ (Real.rpow_natCast_mul hp_pos_r.le j (1 / N)).symm
      _ = (p : ℝ) ^ (∑ j ∈ s, (j : ℝ) * (1 / N)) :=
            (Real.rpow_sum_of_pos hp_pos_r _ _).symm
      _ = (p : ℝ) ^ (((∑ j ∈ s, j : ℕ) : ℝ) * (1 / N)) := by
            rw [← Finset.sum_mul, Nat.cast_sum]
      _ = (p : ℝ) ^ (((a * (2 * a + 1) : ℕ) : ℝ) * (1 / N)) := by
            rw [geom_sum_index_eq a]
      _ = (p : ℝ) ^ (a : ℝ) := by
            rw [Nat.cast_mul]
            have hcancel : (a : ℝ) * N * (1 / N) = (a : ℝ) := by
              rw [mul_assoc, mul_one_div_cancel hN_pos.ne', mul_one]
            rw [hcancel]
      _ = (p : ℝ) ^ a := Real.rpow_natCast (p : ℝ) a
  have hrhs : ∑ j ∈ s, w j * z j = (σ 1 (p ^ (2 * a)) : ℝ) / N := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    simp only [s, w, z, ← Finset.mul_sum, Nat.cast_sum, Nat.cast_pow, div_eq_inv_mul, mul_one]
  rw [hlhs, hrhs, lt_div_iff₀ hN_pos, mul_comm] at hamgm
  dsimp only [N] at hamgm
  exact_mod_cast hamgm

/-- **Theorem 1.5** (lines 124–126 & Section 2.5, lines 287–315, indexed
prime-power product form): if $F = 5^{2a_1} \prod_{i \in I} p_i^{2a_i}$ ($p_1 = 5$) is a friend
of $10$ with $1 \le a_1$, $1 \le a_i$, and pairwise distinct primes $p_i \ge 7$, then
$$F > \frac{25}{81} \cdot (2 a_1 + 1)^2 \prod_{i \in I} (2 a_i + 1)^2.$$ -/
theorem lt_of_isFriendOfTen_indexed {ι : Type*} {I : Finset ι} {F a₁ : ℕ} {p a : ι → ℕ}
    (hF : IsFriendOfTen F) (hform : F = 5 ^ (2 * a₁) * ∏ i ∈ I, p i ^ (2 * a i))
    (ha₁ : 1 ≤ a₁) (ha : ∀ i ∈ I, 1 ≤ a i) (hp : ∀ i ∈ I, (p i).Prime)
    (hp7 : ∀ i ∈ I, 7 ≤ p i) (hpinj : Set.InjOn p I) :
    (25 / 81 : ℚ) * (((2 * a₁ + 1 : ℕ) : ℚ) ^ 2 * ∏ i ∈ I, ((2 * a i + 1 : ℕ) : ℚ) ^ 2) <
      (F : ℚ) := by
  have hp5 : ∀ i ∈ I, p i ≠ 5 := fun i hi ↦ by have := hp7 i hi; omega
  have h1 : (2 * a₁ + 1) * 5 ^ a₁ < σ 1 (5 ^ (2 * a₁)) :=
    two_mul_add_one_mul_pow_lt_sigma_one_prime_pow Nat.prime_five ha₁
  have hi_lt : ∀ i ∈ I, (2 * a i + 1) * p i ^ a i < σ 1 (p i ^ (2 * a i)) :=
    fun i hi ↦ two_mul_add_one_mul_pow_lt_sigma_one_prime_pow (hp i hi) (ha i hi)
  have hprod_le : (∏ i ∈ I, (2 * a i + 1) * p i ^ a i) ≤ ∏ i ∈ I, σ 1 (p i ^ (2 * a i)) :=
    Finset.prod_le_prod fun i hi ↦ (hi_lt i hi).le
  have hprod_pos : 0 < ∏ i ∈ I, σ 1 (p i ^ (2 * a i)) :=
    Finset.prod_pos fun i hi ↦ ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ (hp i hi).ne_zero)
  have hstrict :
      ((2 * a₁ + 1) * 5 ^ a₁) * (∏ i ∈ I, (2 * a i + 1) * p i ^ a i) <
        σ 1 (5 ^ (2 * a₁)) * ∏ i ∈ I, σ 1 (p i ^ (2 * a i)) :=
    mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h1 hprod_le (Nat.zero_le _) hprod_pos
  have hfund := hF.prod_sigma_one_eq hform ha₁ hp hp5 hpinj
  rw [hfund] at hstrict
  have h9F :
      5 * (((2 * a₁ + 1) * 5 ^ a₁) * (∏ i ∈ I, (2 * a i + 1) * p i ^ a i)) < 9 * F := by
    have h5mul : 5 * (9 * 5 ^ (2 * a₁ - 1) * ∏ i ∈ I, p i ^ (2 * a i)) = 9 * F := by
      rw [hform]
      have hexp : 2 * a₁ = (2 * a₁ - 1) + 1 := by omega
      calc 5 * (9 * 5 ^ (2 * a₁ - 1) * ∏ i ∈ I, p i ^ (2 * a i))
          = 9 * (5 ^ ((2 * a₁ - 1) + 1) * ∏ i ∈ I, p i ^ (2 * a i)) := by rw [pow_succ]; ring
        _ = 9 * (5 ^ (2 * a₁) * ∏ i ∈ I, p i ^ (2 * a i)) := by rw [← hexp]
    linarith [Nat.mul_lt_mul_of_pos_left hstrict (by decide : 0 < 5)]
  have hsqrtF_sq :
      (5 ^ a₁ * ∏ i ∈ I, p i ^ a i) ^ 2 = F := by
    rw [hform, mul_pow, ← pow_mul, mul_comm a₁ 2, sq, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add, two_mul]
  have hlin_nat :
      5 * ((2 * a₁ + 1) * ∏ i ∈ I, (2 * a i + 1)) * (5 ^ a₁ * ∏ i ∈ I, p i ^ a i) < 9 * F := by
    have hrearr :
        5 * (((2 * a₁ + 1) * 5 ^ a₁) * (∏ i ∈ I, (2 * a i + 1) * p i ^ a i)) =
          5 * ((2 * a₁ + 1) * ∏ i ∈ I, (2 * a i + 1)) * (5 ^ a₁ * ∏ i ∈ I, p i ^ a i) := by
      rw [Finset.prod_mul_distrib]
      ring
    rwa [hrearr] at h9F
  have hsq_nat :
      (5 * ((2 * a₁ + 1) * ∏ i ∈ I, (2 * a i + 1))) ^ 2 * F < (9 * F) ^ 2 := by
    have hpow2 := Nat.pow_lt_pow_left hlin_nat (by decide : 2 ≠ 0)
    rwa [mul_pow, hsqrtF_sq] at hpow2
  have hF_pos_q : (0 : ℚ) < (F : ℚ) := Nat.cast_pos.mpr hF.pos
  have hsq_q :
      (25 : ℚ) * (((2 * a₁ + 1 : ℕ) : ℚ) ^ 2 * ∏ i ∈ I, ((2 * a i + 1 : ℕ) : ℚ) ^ 2) * (F : ℚ) <
        81 * (F : ℚ) * (F : ℚ) := by
    have hcast :
        (((5 * ((2 * a₁ + 1) * ∏ i ∈ I, (2 * a i + 1))) ^ 2 * F : ℕ) : ℚ) <
          (((9 * F) ^ 2 : ℕ) : ℚ) := by
      exact_mod_cast hsq_nat
    rw [mul_pow, mul_pow, mul_pow, ← Finset.prod_pow] at hcast
    push_cast at hcast ⊢
    linarith [show (5 : ℚ) ^ 2 * ((2 * (a₁ : ℚ) + 1) ^ 2 *
          ∏ i ∈ I, (2 * (a i : ℚ) + 1) ^ 2) * (F : ℚ) =
        25 * ((2 * (a₁ : ℚ) + 1) ^ 2 * ∏ i ∈ I, (2 * (a i : ℚ) + 1) ^ 2) * (F : ℚ) by ring,
      show (9 * (F : ℚ)) ^ 2 = 81 * (F : ℚ) * (F : ℚ) by ring]
  have hcancel :
      (25 : ℚ) * (((2 * a₁ + 1 : ℕ) : ℚ) ^ 2 * ∏ i ∈ I, ((2 * a i + 1 : ℕ) : ℚ) ^ 2) <
        81 * (F : ℚ) :=
    lt_of_mul_lt_mul_right hsq_q hF_pos_q.le
  linarith

/-- Canonical `F.primeFactors` form of **Theorem 1.5**: for any friend $F$ of
$10$,
$$F > \frac{25}{81} \cdot \prod_{p \in F.\mathrm{primeFactors}} \bigl(2 (v_p(F)/2) + 1\bigr)^2.$$ -/
theorem lt_of_isFriendOfTen_primeFactors {F : ℕ} (hF : IsFriendOfTen F) :
    (25 / 81 : ℚ) *
      (∏ p ∈ F.primeFactors, ((2 * (F.factorization p / 2) + 1 : ℕ) : ℚ) ^ 2) < (F : ℚ) := by
  have hF0 : F ≠ 0 := hF.ne_zero
  have hsq : IsSquare F := hF.isSquare
  have hfac_even : ∀ p ∈ F.primeFactors, Even (F.factorization p) := by
    intro p _
    obtain ⟨r, rfl⟩ := hsq
    rw [← sq, Nat.factorization_pow]
    exact even_two_mul _
  have hfac_eq : ∀ p ∈ F.primeFactors, F.factorization p = 2 * (F.factorization p / 2) := by
    intro p hp
    obtain ⟨m, hm⟩ := hfac_even p hp
    omega
  have ha_pos : ∀ p ∈ F.primeFactors, 1 ≤ F.factorization p / 2 := by
    intro p hp
    have hpos : 1 ≤ F.factorization p :=
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hF0
        (Nat.dvd_of_mem_primeFactors hp)
    have hev := hfac_eq p hp
    omega
  have h5mem : 5 ∈ F.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, hF.five_dvd, hF0⟩
  have hstrict_prod :
      (∏ p ∈ F.primeFactors, (2 * (F.factorization p / 2) + 1) * p ^ (F.factorization p / 2)) <
        σ 1 F := by
    rw [Nat.sigma_one_eq_prod_primeFactors hF0]
    refine Finset.prod_lt_prod_of_nonempty₀
      (fun p hp ↦ mul_pos (Nat.zero_lt_succ _)
        (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _))
      (fun p hp ↦ ?_) ⟨5, h5mem⟩
    have hev := hfac_eq p hp
    have hlt := two_mul_add_one_mul_pow_lt_sigma_one_prime_pow
      (Nat.prime_of_mem_primeFactors hp) (ha_pos p hp)
    conv_rhs => rw [hev]
    exact hlt
  have hsqrtF_sq : (∏ p ∈ F.primeFactors, p ^ (F.factorization p / 2)) ^ 2 = F := by
    have hfac_prod : ∏ p ∈ F.primeFactors, p ^ F.factorization p = F := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hF0
    conv_rhs => rw [← hfac_prod]
    rw [sq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hev := hfac_eq p hp
    rw [← pow_add]
    congr 1
    omega
  have h9F :
      5 * (∏ p ∈ F.primeFactors, (2 * (F.factorization p / 2) + 1)) *
        (∏ p ∈ F.primeFactors, p ^ (F.factorization p / 2)) < 9 * F := by
    rw [← hF.five_mul_sigma_one_eq, mul_assoc, ← Finset.prod_mul_distrib]
    exact Nat.mul_lt_mul_of_pos_left hstrict_prod (by decide : 0 < 5)
  have hsq_nat :
      (5 * ∏ p ∈ F.primeFactors, (2 * (F.factorization p / 2) + 1)) ^ 2 * F < (9 * F) ^ 2 := by
    have hpow2 := Nat.pow_lt_pow_left h9F (by decide : 2 ≠ 0)
    rwa [mul_pow, hsqrtF_sq] at hpow2
  have hF_pos_q : (0 : ℚ) < (F : ℚ) := Nat.cast_pos.mpr hF.pos
  have hsq_q :
      (25 : ℚ) * (∏ p ∈ F.primeFactors, ((2 * (F.factorization p / 2) + 1 : ℕ) : ℚ) ^ 2) *
          (F : ℚ) <
        81 * (F : ℚ) * (F : ℚ) := by
    have hcast :
        (((5 * ∏ p ∈ F.primeFactors, (2 * (F.factorization p / 2) + 1)) ^ 2 * F : ℕ) : ℚ) <
          (((9 * F) ^ 2 : ℕ) : ℚ) := by
      exact_mod_cast hsq_nat
    rw [mul_pow, ← Finset.prod_pow] at hcast
    push_cast at hcast ⊢
    linarith [show (5 : ℚ) ^ 2 *
          (∏ p ∈ F.primeFactors, (2 * ((F.factorization p / 2 : ℕ) : ℚ) + 1) ^ 2) * (F : ℚ) =
        25 * (∏ p ∈ F.primeFactors, (2 * ((F.factorization p / 2 : ℕ) : ℚ) + 1) ^ 2) *
          (F : ℚ) by ring,
      show (9 * (F : ℚ)) ^ 2 = 81 * (F : ℚ) * (F : ℚ) by ring]
  have hcancel :
      (25 : ℚ) * (∏ p ∈ F.primeFactors, ((2 * (F.factorization p / 2) + 1 : ℕ) : ℚ) ^ 2) <
        81 * (F : ℚ) :=
    lt_of_mul_lt_mul_right hsq_q hF_pos_q.le
  linarith

/-- **Corollary 1.6** (Section 1, lines 128–135): if $F$ is a friend of $10$, then
$$F > 625 \cdot 9^{\omega(F) - 3}.$$ -/
theorem sixHundredTwentyFive_mul_nine_pow_lt_of_isFriendOfTen {F : ℕ} (hF : IsFriendOfTen F) :
    625 * 9 ^ (F.primeFactors.card - 3) < F := by
  have hF0 : F ≠ 0 := hF.ne_zero
  have homega3 : 3 ≤ F.primeFactors.card := hF.three_le_card_primeFactors
  obtain ⟨q, hq_mem, hq_half2, _⟩ := exists_primeFactor_four_le_factorization hF
  have ha_pos : ∀ p ∈ F.primeFactors, 1 ≤ F.factorization p / 2 := by
    intro p hp
    have hpos : 1 ≤ F.factorization p :=
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hF0
        (Nat.dvd_of_mem_primeFactors hp)
    have heven : Even (F.factorization p) := by
      obtain ⟨r, rfl⟩ := hF.isSquare
      rw [← sq, Nat.factorization_pow]
      exact even_two_mul _
    obtain ⟨m, hm⟩ := heven
    omega
  have hprod_ge :
      (25 : ℚ) * 9 ^ (F.primeFactors.card - 1) ≤
        ∏ p ∈ F.primeFactors, ((2 * (F.factorization p / 2) + 1 : ℕ) : ℚ) ^ 2 := by
    rw [← Finset.mul_prod_erase _ _ hq_mem]
    have hq_ge : (25 : ℚ) ≤ ((2 * (F.factorization q / 2) + 1 : ℕ) : ℚ) ^ 2 := by
      have hq_nat : 25 ≤ (2 * (F.factorization q / 2) + 1) ^ 2 := by nlinarith
      exact_mod_cast hq_nat
    have herase_ge :
        (9 : ℚ) ^ (F.primeFactors.card - 1) ≤
          ∏ p ∈ F.primeFactors.erase q, ((2 * (F.factorization p / 2) + 1 : ℕ) : ℚ) ^ 2 := by
      have hcard_erase : (F.primeFactors.erase q).card = F.primeFactors.card - 1 :=
        Finset.card_erase_of_mem hq_mem
      calc (9 : ℚ) ^ (F.primeFactors.card - 1)
          = ∏ _ ∈ F.primeFactors.erase q, (9 : ℚ) := by
              rw [Finset.prod_const, hcard_erase]
        _ ≤ ∏ p ∈ F.primeFactors.erase q, ((2 * (F.factorization p / 2) + 1 : ℕ) : ℚ) ^ 2 :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun p hp ↦ by
                have hp_mem := Finset.mem_of_mem_erase hp
                have hp_pos := ha_pos p hp_mem
                have hp_nat : 9 ≤ (2 * (F.factorization p / 2) + 1) ^ 2 := by nlinarith
                exact_mod_cast hp_nat
    exact mul_le_mul hq_ge herase_ge (by positivity) (by positivity)
  have hthm5 := lt_of_isFriendOfTen_primeFactors hF
  have hrat : (625 : ℚ) * (9 : ℚ) ^ (F.primeFactors.card - 3) < (F : ℚ) := by
    have hpow_eq : (9 : ℚ) ^ (F.primeFactors.card - 1) =
        9 ^ 2 * (9 : ℚ) ^ (F.primeFactors.card - 3) := by
      rw [← pow_add, show 2 + (F.primeFactors.card - 3) = F.primeFactors.card - 1 from by omega]
    have hmul_le :
        (25 / 81 : ℚ) * ((25 : ℚ) * 9 ^ (F.primeFactors.card - 1)) ≤
          (25 / 81 : ℚ) *
            ∏ p ∈ F.primeFactors, ((2 * (F.factorization p / 2) + 1 : ℕ) : ℚ) ^ 2 :=
      mul_le_mul_of_nonneg_left hprod_ge (by norm_num)
    rw [hpow_eq] at hmul_le
    linarith [show (25 / 81 : ℚ) * ((25 : ℚ) * (9 ^ 2 * (9 : ℚ) ^ (F.primeFactors.card - 3))) =
      625 * (9 : ℚ) ^ (F.primeFactors.card - 3) by ring]
  exact_mod_cast hrat

end LowerBounds

end Papers.arxiv_2504_08295
