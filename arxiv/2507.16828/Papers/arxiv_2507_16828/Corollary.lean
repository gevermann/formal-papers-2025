module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jialai She,
"Nonexistence of Consecutive Powerful Triplets Around Cubes with Prime-Square Factors",
arXiv:2507.16828 (2025-09-24 revision), https://arxiv.org/abs/2507.16828.
Original paper copyright (c) 2025 Jialai She, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.Consecutive

import PaperLib.NumberTheory.Diophantine.PureCubicUnit
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2507_16828.ElementaryLemmas
import Papers.arxiv_2507_16828.Lemmas
import Papers.arxiv_2507_16828.MainResult

/-!
# Corollary 1 ($x^6 - 1 = p^2 q^2 a^3$) and Higher-Power Conjecture Implications

This module formalizes Corollary 1 and the Section 4 (`\section{Conclusion}`)
conjectural implications of Jialai She's preprint *Nonexistence of Consecutive Powerful Triplets
Around Cubes with Prime-Square Factors* (`arXiv:2507.16828`, 2025-09-24 revision, `nt-19.tex`):

1. **Corollary 1**: for any primes $p, q$ and integers $x, a$ with $a \ne 0$, the
   equation $x^6 - 1 = p^2 q^2 a^3$ has no integer solutions. Following Section 3 of `nt-19.tex`:
   - Factoring $(x^3 - 1)(x^3 + 1) = p^2 q^2 a^3$, we have $\gcd(x^3 - 1, x^3 + 1) \in \{1, 2\}$.
   - When $\gcd(x^3 - 1, x^3 + 1) = 1$, either $p^2 q^2$ divides one factor (leaving the other a
     perfect cube, ruled out by `cube_sub_cube_eq_one_iff`) or $p^2$ and $q^2$ split across
     $x^3 - 1$ and $x^3 + 1$ (contradicting `not_cube_sub_one_eq_prime_sq_mul_cube_and_add_one`).
   - When $\gcd(x^3 - 1, x^3 + 1) = 2$, the cases $p = 2$ or $q = 2$ reduce to
     $2 v^3 - x^3 = 1$ or $x^3 - 2 u^3 = 1$ (`two_mul_cube_sub_cube_eq_one_iff`,
     `Int.cube_sub_two_mul_cube_eq_one_iff`), forcing $x = \pm 1$ and $a = 0$.
   - For odd primes $p, q$, either $p^2 q^2$ divides one factor (contradicting
     `two_mul_cube_sub_cube_eq_one_iff`, `Int.cube_sub_two_mul_cube_eq_one_iff`, or
     `cube_sub_four_mul_cube_eq_one_iff`) or the system reduces (directly or via $(x, u, v, p, q)
     \mapsto (-x, -v, -u, q, p)$) to the auxiliary system $x^3 - 1 = 2 p^2 u^3$,
     $x^3 + 1 = 4 q^2 v^3$, which is eliminated across $(g_-, g_+) \in \{(1, 1), (3, 1), (1, 3)\}$
     via `exists_cube_eq_sq_add_self_add_one_iff`, `exists_cube_eq_sq_sub_self_add_one_iff`,
     `Int.sq_add_self_add_one_eq_three_mul_cube_iff`,
     `Int.sq_sub_self_add_one_eq_three_mul_cube_iff`, `two_mul_cube_sub_cube_eq_one_iff`,
     `eighteen_mul_cube_sub_cube_eq_one_iff`, and modulo-$9$ congruences.
2. **Section 4 Conjectural Implications (`\section{Conclusion}`)**: under the canonical open
   conjecture `Nat.PowSubOneNotPowerfulConjecture` (that $x^n - 1$ is never powerful for $x > 1$
   and $n > 2$), both the cube-centered powerful triplet exclusion ($n = 3$) and the $a > 2$
   regime of Catalan's equation ($x^a - y^b \ne 1$ for $x, y > 1, a > 2, b > 1$) follow
   immediately.

## Main declarations

- `not_sub_one_eq_two_prime_sq_and_add_one_eq_four_prime_sq`: the auxiliary system
  $x^3 - 1 = 2 p^2 u^3$ and $x^3 + 1 = 4 q^2 v^3$ has no solution in primes $p, q$ and integers
  $x, u, v$ with $x \ne 1$ and $x \ne -1$.
- `not_pow_six_sub_one_eq_prime_sq_mul_prime_sq_mul_cube`: Corollary 1 — for any
  primes $p, q$ and integers $x, a$ with $a \ne 0$, $x^6 - 1 \ne p^2 q^2 a^3$.
- `not_exists_pow_six_sub_one_eq_prime_sq_mul_prime_sq_mul_cube`: negated existential form of
  `not_pow_six_sub_one_eq_prime_sq_mul_prime_sq_mul_cube`.
- `exists_pow_six_sub_one_eq_prime_sq_mul_prime_sq_mul_cube_at_zero`: sharpness benchmark showing
  the hypothesis $a \ne 0$ in Corollary 1 is necessary ($x = 1, a = 0$).
- `not_exists_powerfulPos_triplet_around_cube_of_powSubOneNotPowerfulConjecture`: Section 4
  implication that `Nat.PowSubOneNotPowerfulConjecture` rules out all cube-centered positive
  powerful triplets $(x^3 - 1, x^3, x^3 + 1)$.
- `catalan_mihailescu_of_powSubOneNotPowerfulConjecture`: Section 4 implication that
  `Nat.PowSubOneNotPowerfulConjecture` implies $x^a - y^b \ne 1$ for $x, y > 1, a > 2, b > 1$.

## Source correspondence

- `arXiv:2507.16828` (2025-09-24 revision, `nt-19.tex`):
  - Auxiliary system `\eqref{subcaseeqcor}` (Section 3):
    `not_sub_one_eq_two_prime_sq_and_add_one_eq_four_prime_sq`.
  - Corollary 1:
    `not_pow_six_sub_one_eq_prime_sq_mul_prime_sq_mul_cube`,
    `not_exists_pow_six_sub_one_eq_prime_sq_mul_prime_sq_mul_cube`,
    `exists_pow_six_sub_one_eq_prime_sq_mul_prime_sq_mul_cube_at_zero`.
  - Conclusion (`\section{Conclusion}`):
    `not_exists_powerfulPos_triplet_around_cube_of_powSubOneNotPowerfulConjecture`,
    `catalan_mihailescu_of_powSubOneNotPowerfulConjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_16828

open Int
open PaperLib
open PaperLib.Int (IsPowerfulPos)

private lemma not_prime_sq_mul_cube_eq_small {r : ℕ} {k m : ℤ} (hr : r.Prime)
    (heq : m = (r : ℤ) ^ 2 * k ^ 3)
    (hm : m = -10 ∨ m = 5 ∨ m = 13) : False := by
  have hdvd_nat : r ^ 2 ∣ m.natAbs := by
    have hdvd_int : ((r ^ 2 : ℕ) : ℤ) ∣ m := ⟨k ^ 3, by push_cast; exact heq⟩
    exact Int.natCast_dvd.mp hdvd_int
  have hpos_nat : 0 < m.natAbs := by
    rcases hm with rfl | rfl | rfl <;> decide
  have hle_13 : m.natAbs ≤ 13 := by
    rcases hm with rfl | rfl | rfl <;> decide
  have hr_sq_le : r ^ 2 ≤ 13 := (Nat.le_of_dvd hpos_nat hdvd_nat).trans hle_13
  have hr_le : r ≤ 3 := by nlinarith
  have hr_two : 2 ≤ r := hr.two_le
  have hr_cases : r = 2 ∨ r = 3 := by omega
  rcases hr_cases with rfl | rfl <;>
    rcases hm with rfl | rfl | rfl <;>
    norm_num at hdvd_nat

private lemma gcd_three_of_dvd {a b : ℤ} (h : (3 : ℤ) ∣ a) (hg : Int.gcd a b = Int.gcd a 3) :
    Int.gcd a b = 3 := by
  rw [hg]
  apply Nat.dvd_antisymm
  · exact Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a 3)
  · exact Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd h dvd_rfl)

private lemma coprime_of_gcd_three_extract {A B : ℤ} (hg : Int.gcd A B = 3)
    {P Q : ℤ} (hP : A = 3 * P) (hQ : B = 3 * Q) : Int.gcd P Q = 1 := by
  have hmul : 3 * Int.gcd P Q = 3 * 1 := by
    calc
      3 * Int.gcd P Q = Int.gcd ((3 : ℤ) * P) ((3 : ℤ) * Q) := (Int.gcd_mul_left 3 P Q).symm
      _ = 3 := by rw [← hP, ← hQ, hg]
      _ = 3 * 1 := (Nat.mul_one 3).symm
  exact Nat.eq_of_mul_eq_mul_left (by decide) hmul

private lemma gcd_eq_one_of_odd_not_dvd_three {Q : ℤ} (hodd : Odd Q) (h3 : ¬ (3 : ℤ) ∣ Q) :
    Int.gcd 6 Q = 1 := by
  have h2_int : Prime (2 : ℤ) := _root_.Nat.prime_iff_prime_int.mp _root_.Nat.prime_two
  have h3_int : Prime (3 : ℤ) := _root_.Nat.prime_iff_prime_int.mp _root_.Nat.prime_three
  have hndvd2 : ¬ (2 : ℤ) ∣ Q := by
    rintro ⟨k, rfl⟩
    obtain ⟨m, hm⟩ := hodd
    omega
  have hcop2 : IsCoprime (2 : ℤ) Q := h2_int.coprime_iff_not_dvd.mpr hndvd2
  have hcop3 : IsCoprime (3 : ℤ) Q := h3_int.coprime_iff_not_dvd.mpr h3
  have hcop6 : IsCoprime (6 : ℤ) Q := by
    have hmul : IsCoprime ((2 : ℤ) * 3) Q := hcop2.mul_left hcop3
    rwa [show (2 : ℤ) * 3 = 6 by norm_num] at hmul
  exact Int.isCoprime_iff_gcd_eq_one.mp hcop6

private lemma gcd_eq_one_of_odd_not_dvd_three_twelve {Q : ℤ} (hodd : Odd Q) (h3 : ¬ (3 : ℤ) ∣ Q) :
    Int.gcd 12 Q = 1 := by
  have h2_int : Prime (2 : ℤ) := _root_.Nat.prime_iff_prime_int.mp _root_.Nat.prime_two
  have h3_int : Prime (3 : ℤ) := _root_.Nat.prime_iff_prime_int.mp _root_.Nat.prime_three
  have hndvd2 : ¬ (2 : ℤ) ∣ Q := by
    rintro ⟨k, rfl⟩
    obtain ⟨m, hm⟩ := hodd
    omega
  have hcop2 : IsCoprime (2 : ℤ) Q := h2_int.coprime_iff_not_dvd.mpr hndvd2
  have hcop3 : IsCoprime (3 : ℤ) Q := h3_int.coprime_iff_not_dvd.mpr h3
  have hcop4 : IsCoprime ((2 : ℤ) ^ 2) Q := hcop2.pow_left (m := 2)
  have hcop12 : IsCoprime (12 : ℤ) Q := by
    have hmul : IsCoprime (((2 : ℤ) ^ 2) * 3) Q := hcop4.mul_left hcop3
    rwa [show ((2 : ℤ) ^ 2) * 3 = 12 by norm_num] at hmul
  exact Int.isCoprime_iff_gcd_eq_one.mp hcop12

private lemma split_aux_sub_one_mod_zero {p : ℕ} (hp : p.Prime)
    {x u : ℤ} (hodd : Odd x) (h3 : ¬ (3 : ℤ) ∣ x - 1)
    (h1 : x ^ 3 - 1 = 2 * (p : ℤ) ^ 2 * u ^ 3) :
    (∃ t₁ t₂ : ℤ, x - 1 = 2 * t₁ ^ 3 ∧ x ^ 2 + x + 1 = (p : ℤ) ^ 2 * t₂ ^ 3) ∨
      (∃ t₁ t₂ : ℤ, x - 1 = 2 * (p : ℤ) ^ 2 * t₁ ^ 3 ∧ x ^ 2 + x + 1 = t₂ ^ 3) := by
  have hgcd : Int.gcd (x - 1) (x ^ 2 + x + 1) = 1 := by
    rw [gcd_sub_one_sq_add_self_add_one]
    have hdvd3 : Int.gcd (x - 1) 3 ∣ 3 :=
      Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (x - 1) 3)
    rcases (_root_.Nat.dvd_prime _root_.Nat.prime_three).mp hdvd3 with h1' | h3'
    · exact h1'
    · exfalso
      have hdvd_x : (3 : ℤ) ∣ x - 1 := by
        simpa [h3'] using Int.gcd_dvd_left (x - 1) 3
      exact h3 hdvd_x
  obtain ⟨k, hx⟩ := hodd
  have hR : x - 1 = 2 * k := by omega
  have hprod : k * (x ^ 2 + x + 1) = (p : ℤ) ^ 2 * u ^ 3 := by
    have hmul : 2 * (k * (x ^ 2 + x + 1)) = 2 * ((p : ℤ) ^ 2 * u ^ 3) := by
      calc
        2 * (k * (x ^ 2 + x + 1)) = (2 * k) * (x ^ 2 + x + 1) := by ring
        _ = (x - 1) * (x ^ 2 + x + 1) := by rw [← hR]
        _ = x ^ 3 - 1 := by ring
        _ = 2 * ((p : ℤ) ^ 2 * u ^ 3) := by linear_combination h1
    linarith
  have hgcd_k : Int.gcd k (x ^ 2 + x + 1) = 1 := by
    have hcop := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
    rw [hR] at hcop
    exact Int.isCoprime_iff_gcd_eq_one.mp hcop.of_mul_left_right
  rcases coprime_split_prime_sq_mul_cube hp hprod hgcd_k with
    ⟨t₁, t₂, hk, hq⟩ | ⟨t₁, t₂, hk, hq⟩
  · exact Or.inl ⟨t₁, t₂, by rw [hR, hk], hq⟩
  · exact Or.inr ⟨t₁, t₂, by rw [hR, hk]; ring, hq⟩

private lemma split_aux_add_one_mod_zero {q : ℕ} (hq : q.Prime)
    {x v : ℤ} (hodd : Odd x) (h3 : ¬ (3 : ℤ) ∣ x + 1)
    (h2 : x ^ 3 + 1 = 4 * (q : ℤ) ^ 2 * v ^ 3) :
    (∃ t₃ t₄ : ℤ, x + 1 = 4 * t₃ ^ 3 ∧ x ^ 2 - x + 1 = (q : ℤ) ^ 2 * t₄ ^ 3) ∨
      (∃ t₃ t₄ : ℤ, x + 1 = 4 * (q : ℤ) ^ 2 * t₃ ^ 3 ∧ x ^ 2 - x + 1 = t₄ ^ 3) := by
  have hgcd : Int.gcd (x + 1) (x ^ 2 - x + 1) = 1 := by
    rw [gcd_add_one_sq_sub_self_add_one]
    have hdvd3 : Int.gcd (x + 1) 3 ∣ 3 :=
      Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (x + 1) 3)
    rcases (_root_.Nat.dvd_prime _root_.Nat.prime_three).mp hdvd3 with h1' | h3'
    · exact h1'
    · exfalso
      have hdvd_x : (3 : ℤ) ∣ x + 1 := by
        simpa [h3'] using Int.gcd_dvd_left (x + 1) 3
      exact h3 hdvd_x
  have h2_int : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have hquad_odd : ¬ (2 : ℤ) ∣ (x ^ 2 - x + 1) := by
    obtain ⟨k, hx⟩ := hodd
    rw [hx]
    rintro ⟨m, hm⟩
    have hid : (2 * k + 1) ^ 2 - (2 * k + 1) + 1 = 4 * k ^ 2 + 2 * k + 1 := by ring
    omega
  have hcop4 : IsCoprime (4 : ℤ) (x ^ 2 - x + 1) := by
    have hcop2 := h2_int.coprime_iff_not_dvd.mpr hquad_odd
    have hpow := hcop2.pow_left (m := 2)
    rwa [show ((2 : ℤ) ^ 2) = 4 by norm_num] at hpow
  have h4_dvd_add : (4 : ℤ) ∣ x + 1 := by
    refine hcop4.dvd_of_dvd_mul_right ⟨(q : ℤ) ^ 2 * v ^ 3, ?_⟩
    linear_combination h2
  obtain ⟨m, hm⟩ := h4_dvd_add
  have hprod : m * (x ^ 2 - x + 1) = (q : ℤ) ^ 2 * v ^ 3 := by
    have hmul : 4 * (m * (x ^ 2 - x + 1)) = 4 * ((q : ℤ) ^ 2 * v ^ 3) := by
      calc
        4 * (m * (x ^ 2 - x + 1)) = (4 * m) * (x ^ 2 - x + 1) := by ring
        _ = (x + 1) * (x ^ 2 - x + 1) := by rw [← hm]
        _ = x ^ 3 + 1 := by ring
        _ = 4 * ((q : ℤ) ^ 2 * v ^ 3) := by linear_combination h2
    linarith
  have hgcd_m : Int.gcd m (x ^ 2 - x + 1) = 1 := by
    have hcop := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
    rw [hm] at hcop
    exact Int.isCoprime_iff_gcd_eq_one.mp hcop.of_mul_left_right
  rcases coprime_split_prime_sq_mul_cube hq hprod hgcd_m with
    ⟨t₃, t₄, hm', hq'⟩ | ⟨t₃, t₄, hm', hq'⟩
  · exact Or.inl ⟨t₃, t₄, by rw [hm, hm'], hq'⟩
  · exact Or.inr ⟨t₃, t₄, by rw [hm, hm']; ring, hq'⟩

private lemma split_aux_sub_one_mod_one {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {x u : ℤ} (hodd : Odd x) (h3 : (3 : ℤ) ∣ x - 1)
    (h1 : x ^ 3 - 1 = 2 * (p : ℤ) ^ 2 * u ^ 3) :
    (∃ t₁ t₂ : ℤ, x - 1 = 18 * t₁ ^ 3 ∧ x ^ 2 + x + 1 = 3 * (p : ℤ) ^ 2 * t₂ ^ 3) ∨
      (∃ t₁ t₂ : ℤ, x - 1 = 18 * (p : ℤ) ^ 2 * t₁ ^ 3 ∧ x ^ 2 + x + 1 = 3 * t₂ ^ 3) := by
  have hgcd3 : Int.gcd (x - 1) (x ^ 2 + x + 1) = 3 :=
    gcd_three_of_dvd h3 (gcd_sub_one_sq_add_self_add_one x)
  obtain ⟨P, hP⟩ := id h3
  have h3_dvd_quad : (3 : ℤ) ∣ x ^ 2 + x + 1 := by
    have hd := Int.gcd_dvd_right (x - 1) (x ^ 2 + x + 1)
    rw [hgcd3] at hd
    norm_num at hd
    exact hd
  obtain ⟨Q, hQ⟩ := h3_dvd_quad
  have hgcd_PQ : Int.gcd P Q = 1 := coprime_of_gcd_three_extract hgcd3 hP hQ
  have hQ_ndvd3 : ¬ (3 : ℤ) ∣ Q := by
    rintro ⟨q₀, hq₀⟩
    have hq₀_ne : q₀ ≠ 0 := by
      have hpos := sq_add_self_add_one_pos x
      omega
    have hval := padicValInt_three_sq_add_self_add_one h3
    have hfact : Fact (Nat.Prime 3) := ⟨by decide⟩
    have heq1 : x ^ 2 + x + 1 = (q₀ * (3 : ℕ)) * (3 : ℕ) := by
      rw [hQ, hq₀]; push_cast; ring
    have hq3_ne : q₀ * (3 : ℕ) ≠ 0 := mul_ne_zero hq₀_ne (by decide)
    rw [heq1, padicValInt_mul_eq_succ _ hq3_ne, padicValInt_mul_eq_succ _ hq₀_ne] at hval
    omega
  have hQ_odd : Odd Q := by
    obtain ⟨m, hx⟩ := hodd
    have hid : x ^ 2 + x + 1 = 4 * m ^ 2 + 6 * m + 3 := by rw [hx]; ring
    rcases Int.even_or_odd Q with ⟨r, hr⟩ | hQo
    · exfalso; omega
    · exact hQo
  have h3_int : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have hp_ndvd3 : ¬ (3 : ℤ) ∣ (p : ℤ) := by
    intro hdvd
    have hdvd_nat : 3 ∣ p := Int.natCast_dvd_natCast.mp hdvd
    exact hp3 ((_root_.Nat.prime_dvd_prime_iff_eq _root_.Nat.prime_three hp).mp hdvd_nat).symm
  have h3_dvd_u3 : (3 : ℤ) ∣ u ^ 3 := by
    have h3_dvd_rhs : (3 : ℤ) ∣ 2 * (p : ℤ) ^ 2 * u ^ 3 := by
      refine ⟨P * (x ^ 2 + x + 1), ?_⟩
      linear_combination -h1 + (x ^ 2 + x + 1) * hP
    rcases h3_int.dvd_or_dvd h3_dvd_rhs with h2p | hu3
    · rcases h3_int.dvd_or_dvd h2p with h2 | hp2
      · omega
      · exact absurd (h3_int.dvd_of_dvd_pow hp2) hp_ndvd3
    · exact hu3
  obtain ⟨u₀, hu₀⟩ := h3_int.dvd_of_dvd_pow h3_dvd_u3
  have hPQ : P * Q = 6 * (p : ℤ) ^ 2 * u₀ ^ 3 := by
    have hmul : 9 * (P * Q) = 9 * (6 * (p : ℤ) ^ 2 * u₀ ^ 3) := by
      calc
        9 * (P * Q) = (3 * P) * (3 * Q) := by ring
        _ = (x - 1) * (x ^ 2 + x + 1) := by rw [← hP, ← hQ]
        _ = x ^ 3 - 1 := by ring
        _ = 2 * (p : ℤ) ^ 2 * (3 * u₀) ^ 3 := by rw [← hu₀]; exact h1
        _ = 9 * (6 * (p : ℤ) ^ 2 * u₀ ^ 3) := by ring
    linarith
  have hcop6Q : IsCoprime (6 : ℤ) Q :=
    Int.isCoprime_iff_gcd_eq_one.mpr (gcd_eq_one_of_odd_not_dvd_three hQ_odd hQ_ndvd3)
  have h6_dvd_PQ : (6 : ℤ) ∣ P * Q := ⟨(p : ℤ) ^ 2 * u₀ ^ 3, by linarith⟩
  obtain ⟨P', hP'_eq⟩ := hcop6Q.dvd_of_dvd_mul_right h6_dvd_PQ
  have hP'Q : P' * Q = (p : ℤ) ^ 2 * u₀ ^ 3 := by
    have hmul : 6 * (P' * Q) = 6 * ((p : ℤ) ^ 2 * u₀ ^ 3) := by
      calc
        6 * (P' * Q) = (6 * P') * Q := by ring
        _ = P * Q := by rw [← hP'_eq]
        _ = 6 * ((p : ℤ) ^ 2 * u₀ ^ 3) := by linarith
    linarith
  have hgcd_P'Q : Int.gcd P' Q = 1 := by
    have hcop_PQ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd_PQ
    rw [hP'_eq] at hcop_PQ
    exact Int.isCoprime_iff_gcd_eq_one.mp hcop_PQ.of_mul_left_right
  rcases coprime_split_prime_sq_mul_cube hp hP'Q hgcd_P'Q with
    ⟨t₁, t₂, hP', hQ'⟩ | ⟨t₁, t₂, hP', hQ'⟩
  · exact Or.inl ⟨t₁, t₂, by rw [hP, hP'_eq, hP']; ring, by rw [hQ, hQ']; ring⟩
  · exact Or.inr ⟨t₁, t₂, by rw [hP, hP'_eq, hP']; ring, by rw [hQ, hQ']⟩

private lemma split_aux_add_one_mod_two {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    {x v : ℤ} (hodd : Odd x) (h3 : (3 : ℤ) ∣ x + 1)
    (h2 : x ^ 3 + 1 = 4 * (q : ℤ) ^ 2 * v ^ 3) :
    (∃ t₃ t₄ : ℤ, x + 1 = 36 * t₃ ^ 3 ∧ x ^ 2 - x + 1 = 3 * (q : ℤ) ^ 2 * t₄ ^ 3) ∨
      (∃ t₃ t₄ : ℤ, x + 1 = 36 * (q : ℤ) ^ 2 * t₃ ^ 3 ∧ x ^ 2 - x + 1 = 3 * t₄ ^ 3) := by
  have hgcd3 : Int.gcd (x + 1) (x ^ 2 - x + 1) = 3 :=
    gcd_three_of_dvd h3 (gcd_add_one_sq_sub_self_add_one x)
  obtain ⟨P, hP⟩ := id h3
  have h3_dvd_quad : (3 : ℤ) ∣ x ^ 2 - x + 1 := by
    have hd := Int.gcd_dvd_right (x + 1) (x ^ 2 - x + 1)
    rw [hgcd3] at hd
    norm_num at hd
    exact hd
  obtain ⟨Q, hQ⟩ := h3_dvd_quad
  have hgcd_PQ : Int.gcd P Q = 1 := coprime_of_gcd_three_extract hgcd3 hP hQ
  have hQ_ndvd3 : ¬ (3 : ℤ) ∣ Q := by
    rintro ⟨q₀, hq₀⟩
    have hq₀_ne : q₀ ≠ 0 := by
      have hpos := sq_sub_self_add_one_pos x
      omega
    have hval := padicValInt_three_sq_sub_self_add_one h3
    have hfact : Fact (Nat.Prime 3) := ⟨by decide⟩
    have heq1 : x ^ 2 - x + 1 = (q₀ * (3 : ℕ)) * (3 : ℕ) := by
      rw [hQ, hq₀]; push_cast; ring
    have hq3_ne : q₀ * (3 : ℕ) ≠ 0 := mul_ne_zero hq₀_ne (by decide)
    rw [heq1, padicValInt_mul_eq_succ _ hq3_ne, padicValInt_mul_eq_succ _ hq₀_ne] at hval
    omega
  have hQ_odd : Odd Q := by
    obtain ⟨m, hx⟩ := hodd
    have hid : x ^ 2 - x + 1 = 4 * m ^ 2 + 2 * m + 1 := by rw [hx]; ring
    rcases Int.even_or_odd Q with ⟨r, hr⟩ | hQo
    · exfalso; omega
    · exact hQo
  have h3_int : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have hq_ndvd3 : ¬ (3 : ℤ) ∣ (q : ℤ) := by
    intro hdvd
    have hdvd_nat : 3 ∣ q := Int.natCast_dvd_natCast.mp hdvd
    exact hq3 ((_root_.Nat.prime_dvd_prime_iff_eq _root_.Nat.prime_three hq).mp hdvd_nat).symm
  have h3_dvd_v3 : (3 : ℤ) ∣ v ^ 3 := by
    have h3_dvd_rhs : (3 : ℤ) ∣ 4 * (q : ℤ) ^ 2 * v ^ 3 := by
      refine ⟨P * (x ^ 2 - x + 1), ?_⟩
      linear_combination -h2 + (x ^ 2 - x + 1) * hP
    rcases h3_int.dvd_or_dvd h3_dvd_rhs with h4q | hv3
    · rcases h3_int.dvd_or_dvd h4q with h4 | hq2
      · omega
      · exact absurd (h3_int.dvd_of_dvd_pow hq2) hq_ndvd3
    · exact hv3
  obtain ⟨v₀, hv₀⟩ := h3_int.dvd_of_dvd_pow h3_dvd_v3
  have hPQ : P * Q = 12 * (q : ℤ) ^ 2 * v₀ ^ 3 := by
    have hmul : 9 * (P * Q) = 9 * (12 * (q : ℤ) ^ 2 * v₀ ^ 3) := by
      calc
        9 * (P * Q) = (3 * P) * (3 * Q) := by ring
        _ = (x + 1) * (x ^ 2 - x + 1) := by rw [← hP, ← hQ]
        _ = x ^ 3 + 1 := by ring
        _ = 4 * (q : ℤ) ^ 2 * (3 * v₀) ^ 3 := by rw [← hv₀]; exact h2
        _ = 9 * (12 * (q : ℤ) ^ 2 * v₀ ^ 3) := by ring
    linarith
  have hcop12Q : IsCoprime (12 : ℤ) Q :=
    Int.isCoprime_iff_gcd_eq_one.mpr (gcd_eq_one_of_odd_not_dvd_three_twelve hQ_odd hQ_ndvd3)
  have h12_dvd_PQ : (12 : ℤ) ∣ P * Q := ⟨(q : ℤ) ^ 2 * v₀ ^ 3, by linarith⟩
  obtain ⟨P', hP'_eq⟩ := hcop12Q.dvd_of_dvd_mul_right h12_dvd_PQ
  have hP'Q : P' * Q = (q : ℤ) ^ 2 * v₀ ^ 3 := by
    have hmul : 12 * (P' * Q) = 12 * ((q : ℤ) ^ 2 * v₀ ^ 3) := by
      calc
        12 * (P' * Q) = (12 * P') * Q := by ring
        _ = P * Q := by rw [← hP'_eq]
        _ = 12 * ((q : ℤ) ^ 2 * v₀ ^ 3) := by linarith
    linarith
  have hgcd_P'Q : Int.gcd P' Q = 1 := by
    have hcop_PQ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd_PQ
    rw [hP'_eq] at hcop_PQ
    exact Int.isCoprime_iff_gcd_eq_one.mp hcop_PQ.of_mul_left_right
  rcases coprime_split_prime_sq_mul_cube hq hP'Q hgcd_P'Q with
    ⟨t₃, t₄, hP', hQ'⟩ | ⟨t₃, t₄, hP', hQ'⟩
  · exact Or.inl ⟨t₃, t₄, by rw [hP, hP'_eq, hP']; ring, by rw [hQ, hQ']; ring⟩
  · exact Or.inr ⟨t₃, t₄, by rw [hP, hP'_eq, hP']; ring, by rw [hQ, hQ']⟩

/-- There exist no primes $p, q$ and integers $x, u, v$ with $x \ne 1$ and $x \ne -1$ satisfying
$x^3 - 1 = 2 p^2 u^3$ and $x^3 + 1 = 4 q^2 v^3$. -/
theorem not_sub_one_eq_two_prime_sq_and_add_one_eq_four_prime_sq {p q : ℕ} {x u v : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hx_ne1 : x ≠ 1) (hx_neg1 : x ≠ -1) :
    ¬ (x ^ 3 - 1 = 2 * (p : ℤ) ^ 2 * u ^ 3 ∧ x ^ 3 + 1 = 4 * (q : ℤ) ^ 2 * v ^ 3) := by
  rintro ⟨h1, h2⟩
  have hodd : Odd x := by
    by_contra heven
    rw [Int.not_odd_iff_even] at heven
    obtain ⟨k, rfl⟩ := heven
    have h1' : 8 * (k ^ 3) - 1 = 2 * ((p : ℤ) ^ 2 * u ^ 3) := by linear_combination h1
    omega
  have hmod_ge : 0 ≤ x % 3 := Int.emod_nonneg x (by decide)
  have hmod_lt : x % 3 < 3 := Int.emod_lt_of_pos x (by decide)
  have hcases : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hcases with hx0 | hx1 | hx2
  · have h3_ndvd_sub : ¬ (3 : ℤ) ∣ x - 1 := by omega
    have h3_ndvd_add : ¬ (3 : ℤ) ∣ x + 1 := by omega
    rcases split_aux_sub_one_mod_zero hp hodd h3_ndvd_sub h1 with
      ⟨t₁, t₂, ht₁, ht₂⟩ | ⟨t₁, _, ht₁, ht₂⟩
    · rcases split_aux_add_one_mod_zero hq hodd h3_ndvd_add h2 with
        ⟨t₃, _, ht₃, _⟩ | ⟨t₃, _, ht₃, ht₄⟩
      · have hdiff : 2 * t₃ ^ 3 - t₁ ^ 3 = 1 := by
          have hmul : 2 * (2 * t₃ ^ 3 - t₁ ^ 3) = 2 * 1 := by
            calc
              2 * (2 * t₃ ^ 3 - t₁ ^ 3) = 4 * t₃ ^ 3 - 2 * t₁ ^ 3 := by ring
              _ = (x + 1) - (x - 1) := by rw [← ht₃, ← ht₁]
              _ = 2 * 1 := by ring
          linarith
        rcases two_mul_cube_sub_cube_eq_one_iff.mp hdiff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · omega
        · have hx3 : x = 3 := by omega
          subst hx3
          exact not_prime_sq_mul_cube_eq_small hp ht₂ (by norm_num)
      · have hex : ∃ w : ℤ, x ^ 2 - x + 1 = w ^ 3 := ⟨_, ht₄⟩
        rcases exists_cube_eq_sq_sub_self_add_one_iff.mp hex with rfl | rfl | rfl | rfl
        · obtain ⟨k, hk⟩ := hodd; omega
        · obtain ⟨k, hk⟩ := hodd; omega
        · omega
        · have hq_eq : 5 = (q : ℤ) ^ 2 * t₃ ^ 3 := by
            have hmul : 4 * 5 = 4 * ((q : ℤ) ^ 2 * t₃ ^ 3) := by linear_combination ht₃
            linarith
          exact not_prime_sq_mul_cube_eq_small hq hq_eq (by norm_num)
    · have hex : ∃ w : ℤ, x ^ 2 + x + 1 = w ^ 3 := ⟨_, ht₂⟩
      rcases exists_cube_eq_sq_add_self_add_one_iff.mp hex with rfl | rfl | rfl | rfl
      · have hp_eq : (-10 : ℤ) = (p : ℤ) ^ 2 * t₁ ^ 3 := by
          have hmul : 2 * (-10 : ℤ) = 2 * ((p : ℤ) ^ 2 * t₁ ^ 3) := by linear_combination ht₁
          linarith
        exact not_prime_sq_mul_cube_eq_small hp hp_eq (by norm_num)
      · omega
      · obtain ⟨k, hk⟩ := hodd; omega
      · obtain ⟨k, hk⟩ := hodd; omega
  · by_cases hp3 : p = 3
    · subst hp3
      have hcube : x ^ 3 - 18 * u ^ 3 = 1 := by linear_combination h1
      obtain ⟨rfl, _⟩ := cube_sub_eighteen_mul_cube_eq_one_iff.mp hcube
      exact hx_ne1 rfl
    · have h3_dvd_sub : (3 : ℤ) ∣ x - 1 := ⟨x / 3, by omega⟩
      have h3_ndvd_add : ¬ (3 : ℤ) ∣ x + 1 := by omega
      rcases split_aux_sub_one_mod_one hp hp3 hodd h3_dvd_sub h1 with
        ⟨t₁, _, ht₁, _⟩ | ⟨_, t₂, _, ht₂⟩
      · rcases split_aux_add_one_mod_zero hq hodd h3_ndvd_add h2 with
          ⟨t₃, _, ht₃, _⟩ | ⟨t₃, _, ht₃, ht₄⟩
        · have hmod9 : ∀ z : ZMod 9, 2 * z ^ 3 ≠ 1 := by decide
          have hrel : 2 * t₃ ^ 3 - 9 * t₁ ^ 3 = 1 := by
            have hmul : 2 * (2 * t₃ ^ 3 - 9 * t₁ ^ 3) = 2 * 1 := by
              calc
                2 * (2 * t₃ ^ 3 - 9 * t₁ ^ 3) = 4 * t₃ ^ 3 - 18 * t₁ ^ 3 := by ring
                _ = (x + 1) - (x - 1) := by rw [← ht₃, ← ht₁]
                _ = 2 * 1 := by ring
            linarith
          have hcast : 2 * (t₃ : ZMod 9) ^ 3 = 1 := by
            have h90 : (9 : ZMod 9) = 0 := by decide
            have := congrArg (Int.cast : ℤ → ZMod 9) hrel
            push_cast at this
            rw [h90, zero_mul, sub_zero] at this
            exact this
          exact hmod9 (t₃ : ZMod 9) hcast
        · have hex : ∃ w : ℤ, x ^ 2 - x + 1 = w ^ 3 := ⟨_, ht₄⟩
          rcases exists_cube_eq_sq_sub_self_add_one_iff.mp hex with rfl | rfl | rfl | rfl
          · obtain ⟨k, hk⟩ := hodd; omega
          · obtain ⟨k, hk⟩ := hodd; omega
          · omega
          · have hq_eq : 5 = (q : ℤ) ^ 2 * t₃ ^ 3 := by
              have hmul : 4 * 5 = 4 * ((q : ℤ) ^ 2 * t₃ ^ 3) := by linear_combination ht₃
              linarith
            exact not_prime_sq_mul_cube_eq_small hq hq_eq (by norm_num)
      · rcases sq_add_self_add_one_eq_three_mul_cube_iff.mp ht₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · obtain ⟨k, hk⟩ := hodd; omega
        · exact hx_ne1 rfl
  · by_cases hq3 : q = 3
    · subst hq3
      have hcube : (-x) ^ 3 - 36 * (-v) ^ 3 = 1 := by linear_combination -h2
      obtain ⟨hx_eq, _⟩ := cube_sub_thirtySix_mul_cube_eq_one_iff.mp hcube
      exact hx_neg1 (by omega)
    · have h3_dvd_add : (3 : ℤ) ∣ x + 1 := ⟨x / 3 + 1, by omega⟩
      have h3_ndvd_sub : ¬ (3 : ℤ) ∣ x - 1 := by omega
      rcases split_aux_add_one_mod_two hq hq3 hodd h3_dvd_add h2 with
        ⟨t₃, _, ht₃, _⟩ | ⟨_, t₄, _, ht₄⟩
      · rcases split_aux_sub_one_mod_zero hp hodd h3_ndvd_sub h1 with
          ⟨t₁, _, ht₁, _⟩ | ⟨t₁, _, ht₁, ht₂⟩
        · have hrel : 18 * t₃ ^ 3 - t₁ ^ 3 = 1 := by
            have hmul : 2 * (18 * t₃ ^ 3 - t₁ ^ 3) = 2 * 1 := by
              calc
                2 * (18 * t₃ ^ 3 - t₁ ^ 3) = 36 * t₃ ^ 3 - 2 * t₁ ^ 3 := by ring
                _ = (x + 1) - (x - 1) := by rw [← ht₃, ← ht₁]
                _ = 2 * 1 := by ring
            linarith
          obtain ⟨rfl, rfl⟩ := eighteen_mul_cube_sub_cube_eq_one_iff.mp hrel
          omega
        · have hex : ∃ w : ℤ, x ^ 2 + x + 1 = w ^ 3 := ⟨_, ht₂⟩
          rcases exists_cube_eq_sq_add_self_add_one_iff.mp hex with rfl | rfl | rfl | rfl
          · have hp_eq : (-10 : ℤ) = (p : ℤ) ^ 2 * t₁ ^ 3 := by
              have hmul : 2 * (-10 : ℤ) = 2 * ((p : ℤ) ^ 2 * t₁ ^ 3) := by linear_combination ht₁
              linarith
            exact not_prime_sq_mul_cube_eq_small hp hp_eq (by norm_num)
          · omega
          · obtain ⟨k, hk⟩ := hodd; omega
          · obtain ⟨k, hk⟩ := hodd; omega
      · rcases sq_sub_self_add_one_eq_three_mul_cube_iff.mp ht₄ with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · obtain ⟨k, hk⟩ := hodd; omega
        · exact hx_neg1 rfl

private lemma coprime_split_two_primes_cube {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {R S C : ℤ} (hRS : R * S = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * C ^ 3) (hg : Int.gcd R S = 1) :
    (∃ u v : ℤ, R = u ^ 3 ∧ S = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * v ^ 3) ∨
      (∃ u v : ℤ, R = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * u ^ 3 ∧ S = v ^ 3) ∨
      (∃ u v : ℤ, R = (p : ℤ) ^ 2 * u ^ 3 ∧ S = (q : ℤ) ^ 2 * v ^ 3) ∨
      (∃ u v : ℤ, R = (q : ℤ) ^ 2 * u ^ 3 ∧ S = (p : ℤ) ^ 2 * v ^ 3) := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hp2_ne : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (_root_.Nat.cast_ne_zero.mpr hp.ne_zero)
  have hq2_ne : ((q : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (_root_.Nat.cast_ne_zero.mpr hq.ne_zero)
  have hpq2_ne : ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) ≠ 0 := mul_ne_zero hp2_ne hq2_ne
  by_cases hpR : (p : ℤ) ∣ R
  · have hpS : ¬ (p : ℤ) ∣ S := fun hS ↦
      hp_int.not_isUnit (isUnit_of_dvd_one (by simpa [hg] using Int.dvd_coe_gcd hpR hS))
    have hSp : IsCoprime S ((p : ℤ) ^ 2) := (hp_int.coprime_iff_not_dvd.mpr hpS).symm.pow_right
    by_cases hqR : (q : ℤ) ∣ R
    · have hqS : ¬ (q : ℤ) ∣ S := fun hS ↦
        hq_int.not_isUnit (isUnit_of_dvd_one (by simpa [hg] using Int.dvd_coe_gcd hqR hS))
      have hSq : IsCoprime S ((q : ℤ) ^ 2) := (hq_int.coprime_iff_not_dvd.mpr hqS).symm.pow_right
      have hSR : Int.gcd S R = 1 := by rwa [Int.gcd_comm]
      obtain ⟨v, hv⟩ := exists_cube_of_mul_eq_mul_cube_of_isCoprime
        hSR (Int.isCoprime_iff_gcd_eq_one.mp (hSp.mul_right hSq)) ((mul_comm S R).trans hRS)
      have hpq_dvd_R : ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) ∣ R :=
        (hSp.symm.mul_left hSq.symm).dvd_of_dvd_mul_right ⟨C ^ 3, by linear_combination hRS⟩
      obtain ⟨R', hR'⟩ := hpq_dvd_R
      have hR'v : R' * v ^ 3 = C ^ 3 := by
        apply mul_left_cancel₀ hpq2_ne
        calc
          ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) * (R' * v ^ 3) =
              ((p : ℤ) ^ 2 * (q : ℤ) ^ 2 * R') * v ^ 3 := by ring
          _ = R * S := by rw [← hR', ← hv]
          _ = ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) * C ^ 3 := by linear_combination hRS
      have hR'v_cop : IsCoprime R' (v ^ 3) := by
        have hcop := Int.isCoprime_iff_gcd_eq_one.mpr hg
        rw [hR', hv] at hcop
        exact hcop.of_mul_left_right
      obtain ⟨⟨u, hu⟩, _⟩ := Int.eq_pow_of_mul_eq_pow_odd hR'v_cop (by decide : Odd 3) hR'v
      exact Or.inr (Or.inl ⟨u, v, by rw [hR', hu], hv⟩)
    · have hRq : IsCoprime R ((q : ℤ) ^ 2) := (hq_int.coprime_iff_not_dvd.mpr hqR).symm.pow_right
      have hp2_dvd_R : (p : ℤ) ^ 2 ∣ R :=
        hSp.symm.dvd_of_dvd_mul_right ⟨(q : ℤ) ^ 2 * C ^ 3, by linear_combination hRS⟩
      have hq2_dvd_S : (q : ℤ) ^ 2 ∣ S :=
        hRq.symm.dvd_of_dvd_mul_left ⟨(p : ℤ) ^ 2 * C ^ 3, by linear_combination hRS⟩
      obtain ⟨R', hR'⟩ := hp2_dvd_R
      obtain ⟨S', hS'⟩ := hq2_dvd_S
      have hR'S' : R' * S' = C ^ 3 := by
        apply mul_left_cancel₀ hpq2_ne
        calc
          ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) * (R' * S') =
              ((p : ℤ) ^ 2 * R') * ((q : ℤ) ^ 2 * S') := by ring
          _ = R * S := by rw [← hR', ← hS']
          _ = ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) * C ^ 3 := by linear_combination hRS
      have hR'S'_cop : IsCoprime R' S' := by
        have hcop := Int.isCoprime_iff_gcd_eq_one.mpr hg
        rw [hR', hS'] at hcop
        exact hcop.of_mul_left_right.of_mul_right_right
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ :=
        Int.eq_pow_of_mul_eq_pow_odd hR'S'_cop (by decide : Odd 3) hR'S'
      exact Or.inr (Or.inr (Or.inl ⟨u, v, by rw [hR', hu], by rw [hS', hv]⟩))
  · have hRp : IsCoprime R ((p : ℤ) ^ 2) := (hp_int.coprime_iff_not_dvd.mpr hpR).symm.pow_right
    by_cases hqR : (q : ℤ) ∣ R
    · have hqS : ¬ (q : ℤ) ∣ S := fun hS ↦
        hq_int.not_isUnit (isUnit_of_dvd_one (by simpa [hg] using Int.dvd_coe_gcd hqR hS))
      have hSq : IsCoprime S ((q : ℤ) ^ 2) := (hq_int.coprime_iff_not_dvd.mpr hqS).symm.pow_right
      have hq2_dvd_R : (q : ℤ) ^ 2 ∣ R :=
        hSq.symm.dvd_of_dvd_mul_right ⟨(p : ℤ) ^ 2 * C ^ 3, by linear_combination hRS⟩
      have hp2_dvd_S : (p : ℤ) ^ 2 ∣ S :=
        hRp.symm.dvd_of_dvd_mul_left ⟨(q : ℤ) ^ 2 * C ^ 3, by linear_combination hRS⟩
      obtain ⟨R', hR'⟩ := hq2_dvd_R
      obtain ⟨S', hS'⟩ := hp2_dvd_S
      have hR'S' : R' * S' = C ^ 3 := by
        apply mul_left_cancel₀ hpq2_ne
        calc
          ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) * (R' * S') =
              ((q : ℤ) ^ 2 * R') * ((p : ℤ) ^ 2 * S') := by ring
          _ = R * S := by rw [← hR', ← hS']
          _ = ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) * C ^ 3 := by linear_combination hRS
      have hR'S'_cop : IsCoprime R' S' := by
        have hcop := Int.isCoprime_iff_gcd_eq_one.mpr hg
        rw [hR', hS'] at hcop
        exact hcop.of_mul_left_right.of_mul_right_right
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ :=
        Int.eq_pow_of_mul_eq_pow_odd hR'S'_cop (by decide : Odd 3) hR'S'
      exact Or.inr (Or.inr (Or.inr ⟨u, v, by rw [hR', hu], by rw [hS', hv]⟩))
    · have hRq : IsCoprime R ((q : ℤ) ^ 2) := (hq_int.coprime_iff_not_dvd.mpr hqR).symm.pow_right
      obtain ⟨u, hu⟩ := exists_cube_of_mul_eq_mul_cube_of_isCoprime
        hg (Int.isCoprime_iff_gcd_eq_one.mp (hRp.mul_right hRq)) hRS
      have hpq_dvd_S : ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) ∣ S :=
        (hRp.symm.mul_left hRq.symm).dvd_of_dvd_mul_left ⟨C ^ 3, by linear_combination hRS⟩
      obtain ⟨S', hS'⟩ := hpq_dvd_S
      have huS' : u ^ 3 * S' = C ^ 3 := by
        apply mul_left_cancel₀ hpq2_ne
        calc
          ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) * (u ^ 3 * S') =
              u ^ 3 * ((p : ℤ) ^ 2 * (q : ℤ) ^ 2 * S') := by ring
          _ = R * S := by rw [← hu, ← hS']
          _ = ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) * C ^ 3 := by linear_combination hRS
      have huS'_cop : IsCoprime (u ^ 3) S' := by
        have hcop := Int.isCoprime_iff_gcd_eq_one.mpr hg
        rw [hu, hS'] at hcop
        exact hcop.of_mul_right_right
      obtain ⟨_, ⟨v, hv⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd huS'_cop (by decide : Odd 3) huS'
      exact Or.inl ⟨u, v, hu, by rw [hS', hv]⟩

/-- For any primes $p, q$ and any integers $x, a$ with $a \ne 0$, the Diophantine equation
$x^6 - 1 = p^2 q^2 a^3$ has no solution. -/
theorem not_pow_six_sub_one_eq_prime_sq_mul_prime_sq_mul_cube {p q : ℕ} {x a : ℤ}
    (hp : p.Prime) (hq : q.Prime) (ha : a ≠ 0) :
    x ^ 6 - 1 ≠ (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * a ^ 3 := by
  intro heq
  have hx_ne1 : x ≠ 1 := by
    rintro rfl
    have ha3 : ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) * a ^ 3 = 0 := by linear_combination -heq
    have hpq_ne : ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (_root_.Nat.cast_ne_zero.mpr hp.ne_zero))
        (pow_ne_zero 2 (_root_.Nat.cast_ne_zero.mpr hq.ne_zero))
    have ha0 := (mul_eq_zero.mp ha3).resolve_left hpq_ne
    rcases mul_eq_zero.mp (show a * (a * a) = 0 by linear_combination ha0) with rfl | h2
    · exact ha rfl
    · rcases mul_eq_zero.mp h2 with rfl | rfl <;> exact ha rfl
  have hx_neg1 : x ≠ -1 := by
    rintro rfl
    have ha3 : ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) * a ^ 3 = 0 := by linear_combination -heq
    have hpq_ne : ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (_root_.Nat.cast_ne_zero.mpr hp.ne_zero))
        (pow_ne_zero 2 (_root_.Nat.cast_ne_zero.mpr hq.ne_zero))
    have ha0 := (mul_eq_zero.mp ha3).resolve_left hpq_ne
    rcases mul_eq_zero.mp (show a * (a * a) = 0 by linear_combination ha0) with rfl | h2
    · exact ha rfl
    · rcases mul_eq_zero.mp h2 with rfl | rfl <;> exact ha rfl
  have hprod : (x ^ 3 - 1) * (x ^ 3 + 1) = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * a ^ 3 := by
    linear_combination heq
  have hgcd_dvd2 : Int.gcd (x ^ 3 - 1) (x ^ 3 + 1) ∣ 2 := by
    rw [← Int.natCast_dvd_natCast]
    have hdiff : (x ^ 3 + 1) - (x ^ 3 - 1) = (2 : ℤ) := by ring
    change ((Int.gcd (x ^ 3 - 1) (x ^ 3 + 1) : ℕ) : ℤ) ∣ (2 : ℤ)
    rw [← hdiff]
    exact dvd_sub (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
  rcases (_root_.Nat.dvd_prime _root_.Nat.prime_two).mp hgcd_dvd2 with hg1 | hg2
  · rcases coprime_split_two_primes_cube hp hq hprod hg1 with
      ⟨u, _, hu, _⟩ | ⟨_, v, _, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨u, v, hu, hv⟩
    · have h1 : x ^ 3 - u ^ 3 = 1 := by linear_combination hu
      rcases cube_sub_cube_eq_one_iff.mp h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hx_ne1 rfl
      · have hpq : ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) * a ^ 3 = -1 := by linear_combination -heq
        have hdvd : ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) ∣ (-1 : ℤ) := ⟨a ^ 3, hpq.symm⟩
        have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) (dvd_neg.mp hdvd)
        have hp2 : (2 : ℤ) ≤ p := _root_.Nat.cast_le.mpr hp.two_le
        have hq2 : (2 : ℤ) ≤ q := _root_.Nat.cast_le.mpr hq.two_le
        have hp4 : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
        have hq4 : (4 : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith
        nlinarith
    · have h1 : v ^ 3 - x ^ 3 = 1 := by linear_combination -hv
      rcases cube_sub_cube_eq_one_iff.mp h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · have hpq : ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) * a ^ 3 = -1 := by linear_combination -heq
        have hdvd : ((p : ℤ) ^ 2 * (q : ℤ) ^ 2) ∣ (-1 : ℤ) := ⟨a ^ 3, hpq.symm⟩
        have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) (dvd_neg.mp hdvd)
        have hp2 : (2 : ℤ) ≤ p := _root_.Nat.cast_le.mpr hp.two_le
        have hq2 : (2 : ℤ) ≤ q := _root_.Nat.cast_le.mpr hq.two_le
        have hp4 : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
        have hq4 : (4 : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith
        nlinarith
      · exact hx_neg1 rfl
    · exact not_cube_sub_one_eq_prime_sq_mul_cube_and_add_one hp hq ⟨hu, hv⟩
    · exact not_cube_sub_one_eq_prime_sq_mul_cube_and_add_one hq hp ⟨hu, hv⟩
  · obtain ⟨R, hR⟩ : (2 : ℤ) ∣ x ^ 3 - 1 := by
      have hd := Int.gcd_dvd_left (x ^ 3 - 1) (x ^ 3 + 1)
      rw [hg2] at hd
      norm_num at hd
      exact hd
    obtain ⟨S, hS⟩ : (2 : ℤ) ∣ x ^ 3 + 1 := by
      have hd := Int.gcd_dvd_right (x ^ 3 - 1) (x ^ 3 + 1)
      rw [hg2] at hd
      norm_num at hd
      exact hd
    have hgRS : Int.gcd R S = 1 := by
      have hmul : 2 * Int.gcd R S = 2 * 1 := by
        calc
          2 * Int.gcd R S = Int.gcd ((2 : ℤ) * R) ((2 : ℤ) * S) := (Int.gcd_mul_left 2 R S).symm
          _ = 2 := by rw [← hR, ← hS, hg2]
          _ = 2 * 1 := (_root_.Nat.mul_one 2).symm
      exact _root_.Nat.eq_of_mul_eq_mul_left (by decide) hmul
    by_cases hp2 : p = 2
    · subst hp2
      have hRS : R * S = (q : ℤ) ^ 2 * a ^ 3 := by
        have hmul : 4 * (R * S) = 4 * ((q : ℤ) ^ 2 * a ^ 3) := by
          calc
            4 * (R * S) = (2 * R) * (2 * S) := by ring
            _ = (x ^ 3 - 1) * (x ^ 3 + 1) := by rw [← hR, ← hS]
            _ = (2 : ℤ) ^ 2 * (q : ℤ) ^ 2 * a ^ 3 := hprod
            _ = 4 * ((q : ℤ) ^ 2 * a ^ 3) := by ring
        linarith
      rcases coprime_split_prime_sq_mul_cube hq hRS hgRS with
        ⟨u, _, hu, _⟩ | ⟨_, v, _, hv⟩
      · have h2u : x ^ 3 - 2 * u ^ 3 = 1 := by rw [hu] at hR; linarith
        rcases cube_sub_two_mul_cube_eq_one_iff.mp h2u with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact hx_ne1 hx
        · exact hx_neg1 hx
      · have h2v : 2 * v ^ 3 - x ^ 3 = 1 := by rw [hv] at hS; linarith
        rcases two_mul_cube_sub_cube_eq_one_iff.mp h2v with ⟨_, hx⟩ | ⟨_, hx⟩
        · exact hx_neg1 hx
        · exact hx_ne1 hx
    · by_cases hq2 : q = 2
      · subst hq2
        have hRS : R * S = (p : ℤ) ^ 2 * a ^ 3 := by
          have hmul : 4 * (R * S) = 4 * ((p : ℤ) ^ 2 * a ^ 3) := by
            calc
              4 * (R * S) = (2 * R) * (2 * S) := by ring
              _ = (x ^ 3 - 1) * (x ^ 3 + 1) := by rw [← hR, ← hS]
              _ = (p : ℤ) ^ 2 * (2 : ℤ) ^ 2 * a ^ 3 := hprod
              _ = 4 * ((p : ℤ) ^ 2 * a ^ 3) := by ring
          linarith
        rcases coprime_split_prime_sq_mul_cube hp hRS hgRS with
          ⟨u, _, hu, _⟩ | ⟨_, v, _, hv⟩
        · have h2u : x ^ 3 - 2 * u ^ 3 = 1 := by rw [hu] at hR; linarith
          rcases cube_sub_two_mul_cube_eq_one_iff.mp h2u with ⟨hx, _⟩ | ⟨hx, _⟩
          · exact hx_ne1 hx
          · exact hx_neg1 hx
        · have h2v : 2 * v ^ 3 - x ^ 3 = 1 := by rw [hv] at hS; linarith
          rcases two_mul_cube_sub_cube_eq_one_iff.mp h2v with ⟨_, hx⟩ | ⟨_, hx⟩
          · exact hx_neg1 hx
          · exact hx_ne1 hx
      · have h2_int : Prime (2 : ℤ) := _root_.Nat.prime_iff_prime_int.mp _root_.Nat.prime_two
        have hp_ndvd2 : ¬ (2 : ℤ) ∣ (p : ℤ) := fun hd ↦ hp2
          ((_root_.Nat.prime_dvd_prime_iff_eq _root_.Nat.prime_two hp).mp
            (Int.natCast_dvd_natCast.mp hd)).symm
        have hq_ndvd2 : ¬ (2 : ℤ) ∣ (q : ℤ) := fun hd ↦ hq2
          ((_root_.Nat.prime_dvd_prime_iff_eq _root_.Nat.prime_two hq).mp
            (Int.natCast_dvd_natCast.mp hd)).symm
        obtain ⟨b, hb_eq⟩ : (2 : ℤ) ∣ a := by
          have h4RS : 4 * (R * S) = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * a ^ 3 := by
            calc
              4 * (R * S) = (2 * R) * (2 * S) := by ring
              _ = (x ^ 3 - 1) * (x ^ 3 + 1) := by rw [← hR, ← hS]
              _ = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * a ^ 3 := hprod
          have h2_dvd_rhs : (2 : ℤ) ∣ (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * a ^ 3 :=
            ⟨2 * (R * S), by linarith⟩
          rcases h2_int.dvd_or_dvd h2_dvd_rhs with hpq | ha3
          · rcases h2_int.dvd_or_dvd hpq with hp' | hq'
            · exact absurd (h2_int.dvd_of_dvd_pow hp') hp_ndvd2
            · exact absurd (h2_int.dvd_of_dvd_pow hq') hq_ndvd2
          · exact h2_int.dvd_of_dvd_pow ha3
        have hRS : R * S = 2 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * b ^ 3 := by
          have hmul : 4 * (R * S) = 4 * (2 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * b ^ 3) := by
            calc
              4 * (R * S) = (2 * R) * (2 * S) := by ring
              _ = (x ^ 3 - 1) * (x ^ 3 + 1) := by rw [← hR, ← hS]
              _ = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * (2 * b) ^ 3 := by rw [← hb_eq]; exact hprod
              _ = 4 * (2 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * b ^ 3) := by ring
          linarith
        have h2_dvd_RS : (2 : ℤ) ∣ R * S := ⟨(p : ℤ) ^ 2 * (q : ℤ) ^ 2 * b ^ 3, by linarith⟩
        rcases h2_int.dvd_or_dvd h2_dvd_RS with ⟨R', hR'_eq⟩ | ⟨S', hS'_eq⟩
        · have hR'S : R' * S = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * b ^ 3 := by
            have hmul : 2 * (R' * S) = 2 * ((p : ℤ) ^ 2 * (q : ℤ) ^ 2 * b ^ 3) := by
              calc
                2 * (R' * S) = (2 * R') * S := by ring
                _ = R * S := by rw [← hR'_eq]
                _ = 2 * ((p : ℤ) ^ 2 * (q : ℤ) ^ 2 * b ^ 3) := by linear_combination hRS
            linarith
          have hgR'S : Int.gcd R' S = 1 := by
            have hcop := Int.isCoprime_iff_gcd_eq_one.mpr hgRS
            rw [hR'_eq] at hcop
            exact Int.isCoprime_iff_gcd_eq_one.mp hcop.of_mul_left_right
          rcases coprime_split_two_primes_cube hp hq hR'S hgR'S with
            ⟨u, _, hu, _⟩ | ⟨_, v, _, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨u, v, hu, hv⟩
          · have h4u : x ^ 3 - 4 * u ^ 3 = 1 := by
              have h4R' : x ^ 3 - 1 = 4 * R' := by linear_combination hR + 2 * hR'_eq
              rw [hu] at h4R'; linarith
            obtain ⟨hx, _⟩ := cube_sub_four_mul_cube_eq_one_iff.mp h4u
            exact hx_ne1 hx
          · have h2v : 2 * v ^ 3 - x ^ 3 = 1 := by rw [hv] at hS; linarith
            rcases two_mul_cube_sub_cube_eq_one_iff.mp h2v with ⟨_, hx⟩ | ⟨_, hx⟩
            · exact hx_neg1 hx
            · exact hx_ne1 hx
          · refine not_sub_one_eq_two_prime_sq_and_add_one_eq_four_prime_sq (u := -v) (v := -u)
              hq hp (show -x ≠ 1 by omega) (show -x ≠ -1 by omega) ⟨?_, ?_⟩
            · rw [hv] at hS; linear_combination -hS
            · have h4R' : x ^ 3 - 1 = 4 * R' := by linear_combination hR + 2 * hR'_eq
              rw [hu] at h4R'; linear_combination -h4R'
          · refine not_sub_one_eq_two_prime_sq_and_add_one_eq_four_prime_sq (u := -v) (v := -u)
              hp hq (show -x ≠ 1 by omega) (show -x ≠ -1 by omega) ⟨?_, ?_⟩
            · rw [hv] at hS; linear_combination -hS
            · have h4R' : x ^ 3 - 1 = 4 * R' := by linear_combination hR + 2 * hR'_eq
              rw [hu] at h4R'; linear_combination -h4R'
        · have hRS' : R * S' = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * b ^ 3 := by
            have hmul : 2 * (R * S') = 2 * ((p : ℤ) ^ 2 * (q : ℤ) ^ 2 * b ^ 3) := by
              calc
                2 * (R * S') = R * (2 * S') := by ring
                _ = R * S := by rw [← hS'_eq]
                _ = 2 * ((p : ℤ) ^ 2 * (q : ℤ) ^ 2 * b ^ 3) := by linear_combination hRS
            linarith
          have hgRS' : Int.gcd R S' = 1 := by
            have hcop := Int.isCoprime_iff_gcd_eq_one.mpr hgRS
            rw [hS'_eq] at hcop
            exact Int.isCoprime_iff_gcd_eq_one.mp hcop.of_mul_right_right
          rcases coprime_split_two_primes_cube hp hq hRS' hgRS' with
            ⟨u, _, hu, _⟩ | ⟨_, v, _, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨u, v, hu, hv⟩
          · have h2u : x ^ 3 - 2 * u ^ 3 = 1 := by rw [hu] at hR; linarith
            rcases cube_sub_two_mul_cube_eq_one_iff.mp h2u with ⟨hx, _⟩ | ⟨hx, _⟩
            · exact hx_ne1 hx
            · exact hx_neg1 hx
          · have h4v : (-x) ^ 3 - 4 * (-v) ^ 3 = 1 := by
              have h4S' : x ^ 3 + 1 = 4 * S' := by linear_combination hS + 2 * hS'_eq
              rw [hv] at h4S'; linear_combination -h4S'
            obtain ⟨hx, _⟩ := cube_sub_four_mul_cube_eq_one_iff.mp h4v
            exact hx_neg1 (by omega)
          · refine not_sub_one_eq_two_prime_sq_and_add_one_eq_four_prime_sq (u := u) (v := v)
              hp hq hx_ne1 hx_neg1 ⟨?_, ?_⟩
            · rw [hu] at hR; linear_combination hR
            · have h4S' : x ^ 3 + 1 = 4 * S' := by linear_combination hS + 2 * hS'_eq
              rw [hv] at h4S'; linear_combination h4S'
          · refine not_sub_one_eq_two_prime_sq_and_add_one_eq_four_prime_sq (u := u) (v := v)
              hq hp hx_ne1 hx_neg1 ⟨?_, ?_⟩
            · rw [hu] at hR; linear_combination hR
            · have h4S' : x ^ 3 + 1 = 4 * S' := by linear_combination hS + 2 * hS'_eq
              rw [hv] at h4S'; linear_combination h4S'

/-- Existential form of `not_pow_six_sub_one_eq_prime_sq_mul_prime_sq_mul_cube`. -/
theorem not_exists_pow_six_sub_one_eq_prime_sq_mul_prime_sq_mul_cube :
    ¬ ∃ p q : ℕ, ∃ x a : ℤ,
      p.Prime ∧ q.Prime ∧ a ≠ 0 ∧ x ^ 6 - 1 = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * a ^ 3 := by
  rintro ⟨p, q, x, a, hp, hq, ha, heq⟩
  exact not_pow_six_sub_one_eq_prime_sq_mul_prime_sq_mul_cube hp hq ha heq

/-- Sharpness witness: the condition $a \ne 0$ in
`not_pow_six_sub_one_eq_prime_sq_mul_prime_sq_mul_cube` is necessary, as $(p, q, x, a) =
(2, 3, 1, 0)$ satisfies $x^6 - 1 = p^2 q^2 a^3$. -/
theorem exists_pow_six_sub_one_eq_prime_sq_mul_prime_sq_mul_cube_at_zero :
    ∃ p q : ℕ, ∃ x : ℤ, p.Prime ∧ q.Prime ∧ x ^ 6 - 1 = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * (0 : ℤ) ^ 3 :=
  ⟨2, 3, 1, _root_.Nat.prime_two, _root_.Nat.prime_three, by norm_num⟩

/-- Assuming `Nat.PowSubOneNotPowerfulConjecture` (that $x^n - 1$ is never powerful for integers
$x > 1$ and $n > 2$), there is no integer $x$ for which $(x^3 - 1, x^3, x^3 + 1)$ consists of
positive powerful integers. -/
theorem not_exists_powerfulPos_triplet_around_cube_of_powSubOneNotPowerfulConjecture
    (hconj : Nat.PowSubOneNotPowerfulConjecture) :
    ¬ ∃ x : ℤ, IsPowerfulPos (x ^ 3 - 1) ∧ IsPowerfulPos (x ^ 3) ∧ IsPowerfulPos (x ^ 3 + 1) := by
  rintro ⟨x, h1, h2, h3⟩
  exact hconj.not_powerful_triplet_around_cube x ⟨h1, h2, h3⟩

/-- Assuming `Nat.PowSubOneNotPowerfulConjecture`, there exist no natural numbers $x > 1$,
$y > 1$, $a > 2$, and $b > 1$ with $x^a - y^b = 1$ (the $a > 2$ regime of Catalan's equation). -/
theorem catalan_mihailescu_of_powSubOneNotPowerfulConjecture
    (hconj : Nat.PowSubOneNotPowerfulConjecture) :
    ∀ x y a b : ℕ, 1 < x → 1 < y → 2 < a → 1 < b → (x : ℤ) ^ a - (y : ℤ) ^ b ≠ 1 := by
  intro x y a b hx hy ha hb heq
  have hnat : x ^ a = y ^ b + 1 := by exact_mod_cast (show (x : ℤ) ^ a = (y : ℤ) ^ b + 1 by omega)
  exact hconj.pow_ne_pow_add_one hx hy ha hb hnat

end Papers.arxiv_2507_16828
