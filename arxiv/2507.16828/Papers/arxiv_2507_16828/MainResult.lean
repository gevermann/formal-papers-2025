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
public import PaperLib.RingTheory.UniqueFactorizationDomain.Powerful

import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2507_16828.Lemmas

/-!
# Main Theorem: Nonexistence of Cube-Centered Powerful Triplets with Prime-Square Factors

This module formalizes Theorem 1 of Jialai She's preprint
*Nonexistence of Consecutive Powerful Triplets Around Cubes with Prime-Square Factors*
(`arXiv:2507.16828`, 2025-09-24 revision, `nt-19.tex`): there are no primes $p, q$ and integers
$x, a, b$ satisfying
$$x^3 - 1 = p^2 a^3, \qquad x^3 + 1 = q^2 b^3.$$

Following the proof in Section 2 of `nt-19.tex`, we set
$g_- = \gcd(x - 1, x^2 + x + 1)$ and $g_+ = \gcd(x + 1, x^2 - x + 1)$, which by
`gcd_sub_one_sq_add_self_add_one` and `gcd_add_one_sq_sub_self_add_one` reduce to three residue
classes modulo $3$:

1. **$x \equiv 0 \pmod{3}$ ($(g_-, g_+) = (1, 1)$)**: coprime splitting on both equations reduces
   all four factor combinations to $s^3 - u^3 = 2$ (`cube_sub_cube_eq_two_iff`) and
   $x^2 \pm x + 1 = t^3$ (`exists_cube_eq_sq_add_self_add_one_iff`,
   `exists_cube_eq_sq_sub_self_add_one_iff`), leaving only finitely many candidate values of $x$,
   each ruled out by $p^2 \nmid x^3 - 1$ or $q^2 \nmid x + 1$ / $p^2 \nmid x - 1$.
2. **$x \equiv 2 \pmod{3}$ ($(g_-, g_+) = (1, 3)$)**: when $q = 3$, coprime cube extraction yields
   $x^2 - x + 1 = 3 s^3$ (`Int.sq_sub_self_add_one_eq_three_mul_cube_iff`), giving
   $x \in \{-1, 2\}$, neither compatible with $x^3 - 1 = p^2 a^3$; when $q \ne 3$, exact $3$-adic
   valuation $v_3(x^2 - x + 1) = 1$ (`padicValInt_three_sq_sub_self_add_one`) forces
   $9 \mid x + 1$, which rules out $x - 1 = u^3$ modulo $9$ and eliminates $x^2 + x + 1 = v^3$.
3. **$x \equiv 1 \pmod{3}$ ($(g_-, g_+) = (3, 1)$)**: negation $(x, a, b, p, q) \mapsto
   (-x, -b, -a, q, p)$ reduces directly to the $x \equiv 2 \pmod{3}$ case.

We also record the equivalent `Int.IsPowerfulPos` and `Monoid.IsPowerful` triplet formulations
together with concrete non-vacuity/sharpness witnesses showing that relaxing either side of the
Diophantine system admits solutions.

## Main declarations

- `not_cube_sub_one_eq_prime_sq_mul_cube_and_add_one`: no primes $p, q$ and integers $x, a, b$
  satisfy $x^3 - 1 = p^2 a^3$ and $x^3 + 1 = q^2 b^3$.
- `not_exists_cube_sub_one_eq_prime_sq_mul_cube_and_add_one`: negated existential form of
  `not_cube_sub_one_eq_prime_sq_mul_cube_and_add_one`.
- `not_exists_powerfulPos_triplet_around_cube_prime_sq`: no consecutive positive powerful integer
  triplet $(x^3 - 1, x^3, x^3 + 1)$ satisfies $x^3 - 1 = p^2 a^3$ and $x^3 + 1 = q^2 b^3$ for
  primes $p, q$.
- `not_exists_nat_powerful_triplet_around_cube_prime_sq`: natural-number formulation of
  `not_exists_powerfulPos_triplet_around_cube_prime_sq`.
- `exists_cube_add_one_eq_prime_sq_mul_cube_and_powerful`: sharpness witness showing $x^3$ and
  $x^3 + 1 = q^2 b^3$ can both be powerful ($q = 3, x = 2, b = 1$).
- `exists_cube_sub_one_eq_prime_sq_mul_cube`: sharpness witness showing $x^3 - 1 = p^2 a^3$ alone
  admits solutions ($p = 3, x = -2, a = -1$).

## Source correspondence

- `arXiv:2507.16828` (2025-09-24 revision, `nt-19.tex`):
  - Theorem 1: `not_cube_sub_one_eq_prime_sq_mul_cube_and_add_one`,
    `not_exists_cube_sub_one_eq_prime_sq_mul_cube_and_add_one`,
    `not_exists_powerfulPos_triplet_around_cube_prime_sq`,
    `not_exists_nat_powerful_triplet_around_cube_prime_sq`.
  - Sharpness benchmarks (one-sided relaxations of `\label{thm:main}`):
    `exists_cube_add_one_eq_prime_sq_mul_cube_and_powerful`,
    `exists_cube_sub_one_eq_prime_sq_mul_cube`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_16828

open Int
open PaperLib
open PaperLib.Int (IsPowerfulPos isPowerfulPos_natCast_iff)

private lemma not_prime_sq_mul_cube_eq {r : ℕ} {k m : ℤ} (hr : r.Prime)
    (heq : m = (r : ℤ) ^ 2 * k ^ 3)
    (hm : m = -20 ∨ m = -17 ∨ m = -2 ∨ m = -1 ∨ m = 1 ∨ m = 2 ∨ m = 7 ∨ m = 17 ∨ m = 20) :
    False := by
  have hdvd_nat : r ^ 2 ∣ m.natAbs := by
    have hdvd_int : ((r ^ 2 : ℕ) : ℤ) ∣ m := ⟨k ^ 3, by push_cast; exact heq⟩
    exact Int.natCast_dvd.mp hdvd_int
  have hpos_nat : 0 < m.natAbs := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hle_20 : m.natAbs ≤ 20 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hr_sq_le : r ^ 2 ≤ 20 := (Nat.le_of_dvd hpos_nat hdvd_nat).trans hle_20
  have hr_le : r ≤ 4 := by nlinarith
  have hr_two : 2 ≤ r := hr.two_le
  have hr_cases : r = 2 ∨ r = 3 := by
    have h4 : r ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hr
    omega
  rcases hr_cases with rfl | rfl
  · have hm_20 : m = -20 ∨ m = 20 := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp_all (config := { decide := true })
    have hk_nat : k.natAbs ^ 3 = 5 := by
      have habs := congrArg Int.natAbs heq
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast] at habs
      rcases hm_20 with rfl | rfl <;> norm_num at habs <;> omega
    rcases lt_or_ge k.natAbs 2 with hlt | hge
    · interval_cases k.natAbs <;> norm_num at hk_nat
    · have h8 : 2 ^ 3 ≤ k.natAbs ^ 3 := Nat.pow_le_pow_left hge 3
      omega
  · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num at hdvd_nat

private lemma gcd_eq_one_of_three_not_dvd_sub_one {x : ℤ} (h : ¬ (3 : ℤ) ∣ x - 1) :
    Int.gcd (x - 1) (x ^ 2 + x + 1) = 1 := by
  rw [gcd_sub_one_sq_add_self_add_one]
  have hdvd3 : Int.gcd (x - 1) 3 ∣ 3 :=
    Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (x - 1) 3)
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd3 with h1 | h3
  · exact h1
  · exfalso
    have hdvd_x : (3 : ℤ) ∣ x - 1 := by
      simpa [h3] using Int.gcd_dvd_left (x - 1) 3
    exact h hdvd_x

private lemma gcd_eq_one_of_three_not_dvd_add_one {x : ℤ} (h : ¬ (3 : ℤ) ∣ x + 1) :
    Int.gcd (x + 1) (x ^ 2 - x + 1) = 1 := by
  rw [gcd_add_one_sq_sub_self_add_one]
  have hdvd3 : Int.gcd (x + 1) 3 ∣ 3 :=
    Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (x + 1) 3)
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd3 with h1 | h3
  · exact h1
  · exfalso
    have hdvd_x : (3 : ℤ) ∣ x + 1 := by
      simpa [h3] using Int.gcd_dvd_left (x + 1) 3
    exact h hdvd_x

private lemma case_mod_three_eq_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {x a b : ℤ} (hx : x % 3 = 2)
    (h1 : x ^ 3 - 1 = (p : ℤ) ^ 2 * a ^ 3)
    (h2 : x ^ 3 + 1 = (q : ℤ) ^ 2 * b ^ 3) : False := by
  have h3_dvd_add : (3 : ℤ) ∣ x + 1 := ⟨x / 3 + 1, by omega⟩
  have h3_ndvd_sub : ¬ (3 : ℤ) ∣ x - 1 := by omega
  by_cases hq3 : q = 3
  · subst hq3
    have hgcd3 : Int.gcd (x + 1) (x ^ 2 - x + 1) = 3 := by
      rw [gcd_add_one_sq_sub_self_add_one]
      apply Nat.dvd_antisymm
      · exact Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (x + 1) 3)
      · exact Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd h3_dvd_add dvd_rfl)
    obtain ⟨A, hA⟩ := h3_dvd_add
    have h3_dvd_quad : (3 : ℤ) ∣ x ^ 2 - x + 1 := by
      have h := Int.gcd_dvd_right (x + 1) (x ^ 2 - x + 1)
      rw [hgcd3] at h
      norm_num at h
      exact h
    obtain ⟨B, hB⟩ := h3_dvd_quad
    have hgcd_AB : Int.gcd A B = 1 := by
      have hmul : 3 * Int.gcd A B = 3 * 1 := by
        calc
          3 * Int.gcd A B = Int.gcd ((3 : ℤ) * A) ((3 : ℤ) * B) :=
            (Int.gcd_mul_left 3 A B).symm
          _ = 3 := by rw [← hA, ← hB, hgcd3]
          _ = 3 * 1 := (Nat.mul_one 3).symm
      exact Nat.eq_of_mul_eq_mul_left (by decide) hmul
    have hgcd_BA : Int.gcd B A = 1 := by rwa [Int.gcd_comm]
    have hBA : B * A = 1 * b ^ 3 := by
      have hmul : (3 * B) * (3 * A) = 9 * b ^ 3 := by
        rw [← hB, ← hA]
        linear_combination h2
      linarith
    obtain ⟨s, hs⟩ := exists_cube_of_mul_eq_mul_cube_of_isCoprime
      hgcd_BA (Int.gcd_one_right B) hBA
    have hquad : x ^ 2 - x + 1 = 3 * s ^ 3 := by rw [hB, hs]
    rcases sq_sub_self_add_one_eq_three_mul_cube_iff.mp hquad with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact not_prime_sq_mul_cube_eq hp h1 (by norm_num)
    · exact not_prime_sq_mul_cube_eq hp h1 (by norm_num)
  · have h9_dvd : (9 : ℤ) ∣ x + 1 := by
      by_cases hb0 : b = 0
      · subst hb0
        have hmul0 : (x + 1) * (x ^ 2 - x + 1) = 0 := by linear_combination h2
        have hquad_pos := sq_sub_self_add_one_pos x
        rcases mul_eq_zero.mp hmul0 with hadd0 | hq0
        · rw [hadd0]
          exact dvd_zero 9
        · omega
      · have h3_int : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
        have hq_ndvd3 : ¬ (3 : ℤ) ∣ (q : ℤ) := by
          intro hdvd
          have hdvd_nat : 3 ∣ q := Int.natCast_dvd_natCast.mp hdvd
          exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hdvd_nat).symm
        have h3_dvd_rhs : (3 : ℤ) ∣ (q : ℤ) ^ 2 * b ^ 3 := by
          obtain ⟨k, hk⟩ := h3_dvd_add
          refine ⟨k * (x ^ 2 - x + 1), ?_⟩
          linear_combination -h2 + (x ^ 2 - x + 1) * hk
        have h3_dvd_b3 : (3 : ℤ) ∣ b ^ 3 := by
          rcases h3_int.dvd_or_dvd h3_dvd_rhs with hq2 | hb3
          · exact absurd (h3_int.dvd_of_dvd_pow hq2) hq_ndvd3
          · exact hb3
        obtain ⟨b₀, rfl⟩ := h3_int.dvd_of_dvd_pow h3_dvd_b3
        have h3_dvd_quad : (3 : ℤ) ∣ x ^ 2 - x + 1 := by
          obtain ⟨k, hk⟩ := h3_dvd_add
          exact ⟨(x + 1) * k - 3 * k + 1, by linear_combination (x - 2) * hk⟩
        obtain ⟨B, hB⟩ := h3_dvd_quad
        have hB_ndvd3 : ¬ (3 : ℤ) ∣ B := by
          intro ⟨q₀, hq₀⟩
          have hq₀_ne : q₀ ≠ 0 := by
            intro hzero
            have hpos := sq_sub_self_add_one_pos x
            rw [hB, hq₀, hzero] at hpos
            omega
          have hval := padicValInt_three_sq_sub_self_add_one h3_dvd_add
          have hfact : Fact (Nat.Prime 3) := ⟨by decide⟩
          have heq1 : x ^ 2 - x + 1 = (q₀ * (3 : ℕ)) * (3 : ℕ) := by
            rw [hB, hq₀]
            push_cast
            ring
          have hq3_ne : q₀ * (3 : ℕ) ≠ 0 := mul_ne_zero hq₀_ne (by decide)
          rw [heq1, padicValInt_mul_eq_succ _ hq3_ne, padicValInt_mul_eq_succ _ hq₀_ne] at hval
          omega
        have h27 : (9 : ℤ) ∣ (x + 1) * B := by
          refine ⟨(q : ℤ) ^ 2 * b₀ ^ 3, ?_⟩
          have hmul : 3 * ((x + 1) * B) = 3 * (9 * ((q : ℤ) ^ 2 * b₀ ^ 3)) := by
            rw [mul_left_comm, ← hB]
            linear_combination h2
          linarith
        have hcop9B : IsCoprime (9 : ℤ) B := by
          have hcop3B : IsCoprime (3 : ℤ) B := h3_int.coprime_iff_not_dvd.mpr hB_ndvd3
          have hpow : IsCoprime ((3 : ℤ) ^ 2) B := hcop3B.pow_left
          rwa [show ((3 : ℤ) ^ 2) = 9 by norm_num] at hpow
        exact hcop9B.dvd_of_dvd_mul_right h27
    have hfac : (x - 1) * (x ^ 2 + x + 1) = (p : ℤ) ^ 2 * a ^ 3 := by
      linear_combination h1
    have hgcd := gcd_eq_one_of_three_not_dvd_sub_one h3_ndvd_sub
    rcases coprime_split_prime_sq_mul_cube hp hfac hgcd with
      ⟨u, _, hu, _⟩ | ⟨u, v, hu, hv⟩
    · have hmod9 : ∀ z : ZMod 9, z ^ 3 ≠ -2 := by decide
      have hx9 : (x : ZMod 9) + 1 = 0 := by
        obtain ⟨k, hk⟩ := h9_dvd
        have h90 : (9 : ZMod 9) = 0 := by decide
        have := congrArg (Int.cast : ℤ → ZMod 9) hk
        push_cast at this
        rw [h90, zero_mul] at this
        exact this
      have hu9 : (u : ZMod 9) ^ 3 = -2 := by
        have := congrArg (Int.cast : ℤ → ZMod 9) hu
        push_cast at this
        linear_combination -this + hx9
      exact hmod9 (u : ZMod 9) hu9
    · have hex : ∃ t : ℤ, x ^ 2 + x + 1 = t ^ 3 := ⟨v, hv⟩
      rcases exists_cube_eq_sq_add_self_add_one_iff.mp hex with rfl | rfl | rfl | rfl
      · exact not_prime_sq_mul_cube_eq hp hu (by norm_num)
      · exact not_prime_sq_mul_cube_eq hp hu (by norm_num)
      · exfalso
        omega
      · exfalso
        omega

/-- For any primes $p, q$ and integers $x, a, b$, the simultaneous Diophantine equations
$x^3 - 1 = p^2 a^3$ and $x^3 + 1 = q^2 b^3$ cannot both hold. -/
theorem not_cube_sub_one_eq_prime_sq_mul_cube_and_add_one {p q : ℕ} {x a b : ℤ}
    (hp : p.Prime) (hq : q.Prime) :
    ¬ (x ^ 3 - 1 = (p : ℤ) ^ 2 * a ^ 3 ∧ x ^ 3 + 1 = (q : ℤ) ^ 2 * b ^ 3) := by
  rintro ⟨h1, h2⟩
  have hmod_ge : 0 ≤ x % 3 := Int.emod_nonneg x (by decide)
  have hmod_lt : x % 3 < 3 := Int.emod_lt_of_pos x (by decide)
  have hcases : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hcases with hx0 | hx1 | hx2
  · have h3_ndvd_sub : ¬ (3 : ℤ) ∣ x - 1 := by omega
    have h3_ndvd_add : ¬ (3 : ℤ) ∣ x + 1 := by omega
    have hfac1 : (x - 1) * (x ^ 2 + x + 1) = (p : ℤ) ^ 2 * a ^ 3 := by
      linear_combination h1
    have hfac2 : (x + 1) * (x ^ 2 - x + 1) = (q : ℤ) ^ 2 * b ^ 3 := by
      linear_combination h2
    have hgcd1 := gcd_eq_one_of_three_not_dvd_sub_one h3_ndvd_sub
    have hgcd2 := gcd_eq_one_of_three_not_dvd_add_one h3_ndvd_add
    rcases coprime_split_prime_sq_mul_cube hp hfac1 hgcd1 with
      ⟨u, _, hu, _⟩ | ⟨u, v, hu, hv⟩ <;>
      rcases coprime_split_prime_sq_mul_cube hq hfac2 hgcd2 with
        ⟨s, _, hs, _⟩ | ⟨s, t, hs, ht⟩
    · have hdiff : s ^ 3 - u ^ 3 = 2 := by linear_combination -hs + hu
      obtain ⟨rfl, rfl⟩ := cube_sub_cube_eq_two_iff.mp hdiff
      have hx_eq : x = 0 := by omega
      subst hx_eq
      exact not_prime_sq_mul_cube_eq hp h1 (by norm_num)
    · have hex : ∃ w : ℤ, x ^ 2 - x + 1 = w ^ 3 := ⟨t, ht⟩
      rcases exists_cube_eq_sq_sub_self_add_one_iff.mp hex with rfl | rfl | rfl | rfl <;>
        exact not_prime_sq_mul_cube_eq hq hs (by norm_num)
    · have hex : ∃ w : ℤ, x ^ 2 + x + 1 = w ^ 3 := ⟨v, hv⟩
      rcases exists_cube_eq_sq_add_self_add_one_iff.mp hex with rfl | rfl | rfl | rfl <;>
        exact not_prime_sq_mul_cube_eq hp hu (by norm_num)
    · have hex1 : ∃ w : ℤ, x ^ 2 + x + 1 = w ^ 3 := ⟨v, hv⟩
      have hex2 : ∃ w : ℤ, x ^ 2 - x + 1 = w ^ 3 := ⟨t, ht⟩
      have hx_eq : x = 0 := by
        rcases exists_cube_eq_sq_add_self_add_one_iff.mp hex1 with
          hx_a | hx_a | hx_a | hx_a <;>
          rcases exists_cube_eq_sq_sub_self_add_one_iff.mp hex2 with
            hx_b | hx_b | hx_b | hx_b <;>
          omega
      subst hx_eq
      exact not_prime_sq_mul_cube_eq hp h1 (by norm_num)
  · have hx_neg : (-x) % 3 = 2 := by omega
    have h1_neg : (-x) ^ 3 - 1 = (q : ℤ) ^ 2 * (-b) ^ 3 := by linear_combination -h2
    have h2_neg : (-x) ^ 3 + 1 = (p : ℤ) ^ 2 * (-a) ^ 3 := by linear_combination -h1
    exact case_mod_three_eq_two hq hp hx_neg h1_neg h2_neg
  · exact case_mod_three_eq_two hp hq hx2 h1 h2

/-- Existential form of `not_cube_sub_one_eq_prime_sq_mul_cube_and_add_one`: there exist no
primes $p, q$ and integers $x, a, b$ such that $x^3 - 1 = p^2 a^3$ and $x^3 + 1 = q^2 b^3$. -/
theorem not_exists_cube_sub_one_eq_prime_sq_mul_cube_and_add_one :
    ¬ ∃ p q : ℕ, ∃ x a b : ℤ,
      p.Prime ∧ q.Prime ∧ x ^ 3 - 1 = (p : ℤ) ^ 2 * a ^ 3 ∧ x ^ 3 + 1 = (q : ℤ) ^ 2 * b ^ 3 := by
  rintro ⟨p, q, x, a, b, hp, hq, h1, h2⟩
  exact not_cube_sub_one_eq_prime_sq_mul_cube_and_add_one hp hq ⟨h1, h2⟩

/-- Powerful-triplet formulation over `ℤ`: there are no primes $p, q$ and integers $x, a, b$
giving a consecutive triplet $(x^3 - 1, x^3, x^3 + 1)$ of positive powerful integers with
$x^3 - 1 = p^2 a^3$ and $x^3 + 1 = q^2 b^3$. -/
theorem not_exists_powerfulPos_triplet_around_cube_prime_sq :
    ¬ ∃ p q : ℕ, ∃ x a b : ℤ,
      p.Prime ∧ q.Prime ∧
        IsPowerfulPos (x ^ 3 - 1) ∧ IsPowerfulPos (x ^ 3) ∧ IsPowerfulPos (x ^ 3 + 1) ∧
        x ^ 3 - 1 = (p : ℤ) ^ 2 * a ^ 3 ∧ x ^ 3 + 1 = (q : ℤ) ^ 2 * b ^ 3 := by
  rintro ⟨p, q, x, a, b, hp, hq, _, _, _, h1, h2⟩
  exact not_cube_sub_one_eq_prime_sq_mul_cube_and_add_one hp hq ⟨h1, h2⟩

/-- Natural-number formulation of the main theorem: there are no primes $p, q$ and natural
numbers $x, a, b$ giving a consecutive powerful triplet $(x^3 - 1, x^3, x^3 + 1)$ with
$(x^3 : \mathbb{Z}) - 1 = p^2 a^3$ and $(x^3 : \mathbb{Z}) + 1 = q^2 b^3$. -/
theorem not_exists_nat_powerful_triplet_around_cube_prime_sq :
    ¬ ∃ p q x a b : ℕ,
      p.Prime ∧ q.Prime ∧
        Monoid.IsPowerful (x ^ 3 - 1) ∧ Monoid.IsPowerful (x ^ 3) ∧
        Monoid.IsPowerful (x ^ 3 + 1) ∧
        (x ^ 3 : ℤ) - 1 = (p : ℤ) ^ 2 * (a : ℤ) ^ 3 ∧
        (x ^ 3 : ℤ) + 1 = (q : ℤ) ^ 2 * (b : ℤ) ^ 3 := by
  rintro ⟨p, q, x, a, b, hp, hq, _, _, _, h1, h2⟩
  exact not_cube_sub_one_eq_prime_sq_mul_cube_and_add_one hp hq ⟨h1, h2⟩

/-- Sharpness witness (one-sided relaxation): $x^3$ and $x^3 + 1 = q^2 b^3$ can both be positive
powerful integers for a prime $q$, witnessed by $(q, x, b) = (3, 2, 1)$ giving $(8, 9)$. -/
theorem exists_cube_add_one_eq_prime_sq_mul_cube_and_powerful :
    ∃ q : ℕ, ∃ x b : ℤ,
      q.Prime ∧ IsPowerfulPos (x ^ 3) ∧ IsPowerfulPos (x ^ 3 + 1) ∧
        x ^ 3 + 1 = (q : ℤ) ^ 2 * b ^ 3 := by
  refine ⟨3, 2, 1, Nat.prime_three, ?_, ?_, by norm_num⟩
  · rw [show (2 : ℤ) ^ 3 = ((8 : ℕ) : ℤ) by norm_num, isPowerfulPos_natCast_iff]
    exact PaperLib.Nat.isPowerful_eight
  · rw [show (2 : ℤ) ^ 3 + 1 = ((9 : ℕ) : ℤ) by norm_num, isPowerfulPos_natCast_iff]
    exact PaperLib.Nat.isPowerful_nine

/-- Sharpness witness (one-sided relaxation): $x^3 - 1 = p^2 a^3$ alone admits integer solutions
with prime $p$, witnessed by $(p, x, a) = (3, -2, -1)$. -/
theorem exists_cube_sub_one_eq_prime_sq_mul_cube :
    ∃ p : ℕ, ∃ x a : ℤ, p.Prime ∧ x ^ 3 - 1 = (p : ℤ) ^ 2 * a ^ 3 :=
  ⟨3, -2, -1, Nat.prime_three, by norm_num⟩

end Papers.arxiv_2507_16828
