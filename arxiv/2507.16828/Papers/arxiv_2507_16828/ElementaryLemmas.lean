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

public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Elementary Divisibility, Cube-Difference, and $3$-Adic Cyclotomic Lemmas

This module formalizes the four elementary preparatory lemmas used in Jialai She's proof of the
nonexistence of consecutive powerful triplets of the form $(x^3 - 1, x^3, x^3 + 1)$ with
$x^3 - 1 = p^2 a^3$ and $x^3 + 1 = q^2 b^3$ (`arXiv:2507.16828`, 2025-09-24 revision):

1. **Multiplicative splitting of $p^2 C^3$**: coprime cube extraction from $A B = m C^3$, together
   with complete factorization case splits for $R S = p^2 C^3$ when $\gcd(R, S) = 1$ and when
   $\gcd(R, S)$ is prime.
2. **Greatest common divisors of cyclotomic factors of $x^3 \mp 1$**: reduction of
   $\gcd(x - 1, x^2 + x + 1)$ to $\gcd(x - 1, 3)$ and of $\gcd(x + 1, x^2 - x + 1)$ to
   $\gcd(x + 1, 3)$.
3. **Small differences of integer cubes**: complete classification of integer solutions to
   $u^3 - v^3 = 2$ and $u^3 - v^3 = 1$.
4. **Positivity and $3$-adic valuation of $x^2 \pm x + 1$**: strict positivity of $x^2 \pm x + 1$
   on $\mathbb{Z}$ and exact valuation $v_3(x^2 \pm x + 1) = 1$ when $3 \mid x \mp 1$.

## Main declarations

- `exists_cube_of_mul_eq_mul_cube_of_isCoprime`: if $\gcd(A, B) = 1$, $\gcd(A, m) = 1$, and
  $A B = m C^3$, then $A$ is a perfect cube in $\mathbb{Z}$.
- `coprime_split_prime_sq_mul_cube`: if $p$ is prime, $R S = p^2 C^3$, and $\gcd(R, S) = 1$,
  then either $(R, S) = (u^3, p^2 v^3)$ or $(R, S) = (p^2 u^3, v^3)$ for some $u, v \in \mathbb{Z}$.
- `prime_gcd_split_prime_sq_mul_cube`: if $p$ is prime, $R S = p^2 C^3$, and $g = \gcd(R, S)$
  is prime, then $(R, S) = (g C_1^3, g C_2^3)$, $\{R, S\} = \{g C_1^3, g^2 p^2 C_2^3\}$, or
  $\{R, S\} = \{g p^2 C_1^3, g^2 C_2^3\}$ for some $C_1, C_2 \in \mathbb{Z}$.
- `prime_gcd_split_prime_sq_mul_cube_ordered`: explicit ordered-pair expansion of
  `prime_gcd_split_prime_sq_mul_cube` into five conjunction branches.
- `gcd_sub_one_sq_add_self_add_one`: $\gcd(x - 1, x^2 + x + 1) = \gcd(x - 1, 3)$.
- `gcd_add_one_sq_sub_self_add_one`: $\gcd(x + 1, x^2 - x + 1) = \gcd(x + 1, 3)$.
- `gcd_cyclotomic_three_pair`: combined identity for $\gcd(x \mp 1, x^2 \pm x + 1)$.
- `cube_sub_cube_eq_two_iff`: $u^3 - v^3 = 2 \iff u = 1 \wedge v = -1$.
- `cube_sub_cube_eq_one_iff`:
  $u^3 - v^3 = 1 \iff (u = 1 \wedge v = 0) \vee (u = 0 \wedge v = -1)$.
- `sq_add_self_add_one_pos`: $0 < x^2 + x + 1$ for every $x \in \mathbb{Z}$.
- `sq_sub_self_add_one_pos`: $0 < x^2 - x + 1$ for every $x \in \mathbb{Z}$.
- `padicValInt_three_sq_add_self_add_one`: $3 \mid x - 1 \implies v_3(x^2 + x + 1) = 1$.
- `padicValInt_three_sq_sub_self_add_one`: $3 \mid x + 1 \implies v_3(x^2 - x + 1) = 1$.

## Source correspondence

- `arXiv:2507.16828` (2025-09-24 revision, `nt-19.tex`):
  - Lemma 1: `exists_cube_of_mul_eq_mul_cube_of_isCoprime`,
    `coprime_split_prime_sq_mul_cube`, `prime_gcd_split_prime_sq_mul_cube`,
    `prime_gcd_split_prime_sq_mul_cube_ordered`.
  - Lemma 4: `gcd_sub_one_sq_add_self_add_one`,
    `gcd_add_one_sq_sub_self_add_one`, `gcd_cyclotomic_three_pair`.
  - Lemma 5: `cube_sub_cube_eq_two_iff`,
    `cube_sub_cube_eq_one_iff`.
  - Lemma 6 (`\label{lem:corrv3}` and equation `\eqref{factor3}`): `sq_add_self_add_one_pos`,
    `sq_sub_self_add_one_pos`, `padicValInt_three_sq_add_self_add_one`,
    `padicValInt_three_sq_sub_self_add_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_16828

/-! ### 1. Multiplicative Splitting of $p^2 C^3$ -/

private lemma coprime_split_mul_cube_of_ne_zero {A B m C : ℤ} (hm : m ≠ 0)
    (hAB : Int.gcd A B = 1) (hAm : Int.gcd A m = 1) (heq : A * B = m * C ^ 3) :
    ∃ u v : ℤ, A = u ^ 3 ∧ B = m * v ^ 3 := by
  have hAB_cop : IsCoprime A B := Int.isCoprime_iff_gcd_eq_one.mpr hAB
  have hmA_cop : IsCoprime m A := (Int.isCoprime_iff_gcd_eq_one.mpr hAm).symm
  have hm_dvd_AB : m ∣ A * B := ⟨C ^ 3, heq⟩
  obtain ⟨B', rfl⟩ := hmA_cop.dvd_of_dvd_mul_left hm_dvd_AB
  have hAB'_eq : A * B' = C ^ 3 := mul_left_cancel₀ hm (by linear_combination heq)
  have hAB'_cop : IsCoprime A B' := hAB_cop.of_mul_right_right
  obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hAB'_cop (by decide : Odd 3) hAB'_eq
  exact ⟨u, v, rfl, rfl⟩

/-- If integers $A, B, m, C$ satisfy $\gcd(A, B) = 1$, $\gcd(A, m) = 1$, and $A B = m C^3$, then
$A$ is a perfect cube in $\mathbb{Z}$. -/
theorem exists_cube_of_mul_eq_mul_cube_of_isCoprime {A B m C : ℤ}
    (hAB : Int.gcd A B = 1) (hAm : Int.gcd A m = 1) (heq : A * B = m * C ^ 3) :
    ∃ t : ℤ, A = t ^ 3 := by
  by_cases hm : m = 0
  · subst hm
    simp only [zero_mul, mul_eq_zero] at heq
    rcases heq with rfl | rfl
    · exact ⟨0, by norm_num⟩
    · simp only [Int.gcd_zero_right] at hAB
      rcases Int.natAbs_eq_iff.mp hAB with rfl | rfl
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
  · obtain ⟨u, _, rfl, _⟩ := coprime_split_mul_cube_of_ne_zero hm hAB hAm heq
    exact ⟨u, rfl⟩

/-- If $p$ is prime and integers $R, S, C$ satisfy $R S = p^2 C^3$ with $\gcd(R, S) = 1$, then one
of $R, S$ is a perfect cube and the other is $p^2$ times a perfect cube. -/
theorem coprime_split_prime_sq_mul_cube {p : ℕ} {R S C : ℤ} (hp : p.Prime)
    (hRS : R * S = (p : ℤ) ^ 2 * C ^ 3) (hg : Int.gcd R S = 1) :
    (∃ u v : ℤ, R = u ^ 3 ∧ S = (p : ℤ) ^ 2 * v ^ 3) ∨
      (∃ u v : ℤ, R = (p : ℤ) ^ 2 * u ^ 3 ∧ S = v ^ 3) := by
  have hp2_ne : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases hpR : (p : ℤ) ∣ R
  · right
    have hpS : ¬ (p : ℤ) ∣ S := by
      intro hS
      have hdvd1 : (p : ℤ) ∣ 1 := by
        simpa [hg] using Int.dvd_coe_gcd hpR hS
      exact hp_int.not_isUnit (isUnit_of_dvd_one hdvd1)
    have hSp_cop : IsCoprime S ((p : ℤ) ^ 2) := (hp_int.coprime_iff_not_dvd.mpr hpS).symm.pow_right
    have hSR_gcd : Int.gcd S R = 1 := by rwa [Int.gcd_comm]
    obtain ⟨v, u, rfl, rfl⟩ := coprime_split_mul_cube_of_ne_zero hp2_ne hSR_gcd
      (Int.isCoprime_iff_gcd_eq_one.mp hSp_cop) ((mul_comm S R).trans hRS)
    exact ⟨u, v, rfl, rfl⟩
  · left
    have hRp_cop : IsCoprime R ((p : ℤ) ^ 2) := (hp_int.coprime_iff_not_dvd.mpr hpR).symm.pow_right
    exact coprime_split_mul_cube_of_ne_zero hp2_ne hg
      (Int.isCoprime_iff_gcd_eq_one.mp hRp_cop) hRS

/-- Ordered-pair form of prime-gcd splitting for $R S = p^2 C^3$: when $p$ and $g = \gcd(R, S)$
are primes, there exist integers $C_1, C_2$ placing $(R, S)$ into one of the five explicit ordered
factorizations. -/
theorem prime_gcd_split_prime_sq_mul_cube_ordered {p : ℕ} {R S C : ℤ} (hp : p.Prime)
    (hRS : R * S = (p : ℤ) ^ 2 * C ^ 3) (hg : (Int.gcd R S).Prime) :
    ∃ C₁ C₂ : ℤ,
      (R = (Int.gcd R S : ℤ) * C₁ ^ 3 ∧ S = (Int.gcd R S : ℤ) * C₂ ^ 3) ∨
        (R = (Int.gcd R S : ℤ) * C₁ ^ 3 ∧
          S = (Int.gcd R S : ℤ) ^ 2 * (p : ℤ) ^ 2 * C₂ ^ 3) ∨
        (R = (Int.gcd R S : ℤ) ^ 2 * (p : ℤ) ^ 2 * C₂ ^ 3 ∧
          S = (Int.gcd R S : ℤ) * C₁ ^ 3) ∨
        (R = (Int.gcd R S : ℤ) * (p : ℤ) ^ 2 * C₁ ^ 3 ∧
          S = (Int.gcd R S : ℤ) ^ 2 * C₂ ^ 3) ∨
        (R = (Int.gcd R S : ℤ) ^ 2 * C₂ ^ 3 ∧
          S = (Int.gcd R S : ℤ) * (p : ℤ) ^ 2 * C₁ ^ 3) := by
  set g : ℕ := Int.gcd R S
  have hg_pos : 0 < g := hg.pos
  have hg_ne_zero : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne_zero
  have hg2_ne_zero : ((g : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 hg_ne_zero
  obtain ⟨R₀, hR₀⟩ : (g : ℤ) ∣ R := Int.gcd_dvd_left R S
  obtain ⟨S₀, hS₀⟩ : (g : ℤ) ∣ S := Int.gcd_dvd_right R S
  have hg₀ : Int.gcd R₀ S₀ = 1 := by
    have hmul : g * Int.gcd R₀ S₀ = g * 1 := by
      calc
        g * Int.gcd R₀ S₀ = Int.gcd ((g : ℤ) * R₀) ((g : ℤ) * S₀) :=
          (Int.gcd_mul_left g R₀ S₀).symm
        _ = g := by rw [← hR₀, ← hS₀]
        _ = g * 1 := (Nat.mul_one g).symm
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  by_cases hgp : g = p
  · have hR₀S₀ : R₀ * S₀ = C ^ 3 := by
      apply mul_left_cancel₀ hg2_ne_zero
      calc
        (g : ℤ) ^ 2 * (R₀ * S₀) = ((g : ℤ) * R₀) * ((g : ℤ) * S₀) := by ring
        _ = R * S := by rw [← hR₀, ← hS₀]
        _ = (p : ℤ) ^ 2 * C ^ 3 := hRS
        _ = (g : ℤ) ^ 2 * C ^ 3 := by rw [hgp]
    obtain ⟨⟨C₁, rfl⟩, ⟨C₂, rfl⟩⟩ :=
      Int.eq_pow_of_mul_eq_pow_odd (Int.isCoprime_iff_gcd_eq_one.mpr hg₀) (by decide : Odd 3) hR₀S₀
    exact ⟨C₁, C₂, Or.inl ⟨hR₀, hS₀⟩⟩
  · have hg_int : Prime (g : ℤ) := Nat.prime_iff_prime_int.mp hg
    have hgp_cop_nat : Nat.Coprime g p := (Nat.coprime_primes hg hp).mpr hgp
    have hgp_cop : IsCoprime (g : ℤ) ((p : ℤ) ^ 2) := by
      refine (Int.isCoprime_iff_nat_coprime.mpr ?_).pow_right
      simpa only [Int.natAbs_natCast] using hgp_cop_nat
    have hg_dvd_C3 : (g : ℤ) ∣ C ^ 3 := by
      refine hgp_cop.dvd_of_dvd_mul_left ?_
      rw [← hRS, hR₀]
      exact ⟨R₀ * S, by ring⟩
    obtain ⟨C₀, rfl⟩ := hg_int.dvd_of_dvd_pow hg_dvd_C3
    have hR₀S₀ : R₀ * S₀ = (g : ℤ) * ((p : ℤ) ^ 2 * C₀ ^ 3) := by
      apply mul_left_cancel₀ hg2_ne_zero
      calc
        (g : ℤ) ^ 2 * (R₀ * S₀) = ((g : ℤ) * R₀) * ((g : ℤ) * S₀) := by ring
        _ = R * S := by rw [← hR₀, ← hS₀]
        _ = (p : ℤ) ^ 2 * ((g : ℤ) * C₀) ^ 3 := hRS
        _ = (g : ℤ) ^ 2 * ((g : ℤ) * ((p : ℤ) ^ 2 * C₀ ^ 3)) := by ring
    have hg_dvd_mul : (g : ℤ) ∣ R₀ * S₀ := ⟨(p : ℤ) ^ 2 * C₀ ^ 3, hR₀S₀⟩
    rcases hg_int.dvd_or_dvd hg_dvd_mul with ⟨R₁, rfl⟩ | ⟨S₁, rfl⟩
    · have hg₁ : Int.gcd R₁ S₀ = 1 :=
        Int.isCoprime_iff_gcd_eq_one.mp
          ((Int.isCoprime_iff_gcd_eq_one.mpr hg₀).of_mul_left_right)
      have hR₁S₀ : R₁ * S₀ = (p : ℤ) ^ 2 * C₀ ^ 3 :=
        mul_left_cancel₀ hg_ne_zero (by linear_combination hR₀S₀)
      rcases coprime_split_prime_sq_mul_cube hp hR₁S₀ hg₁ with
        ⟨C₂, C₁, rfl, rfl⟩ | ⟨C₂, C₁, rfl, rfl⟩
      · refine ⟨C₁, C₂, Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩)))⟩
        · linear_combination hR₀
        · linear_combination hS₀
      · refine ⟨C₁, C₂, Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))⟩
        · linear_combination hR₀
        · linear_combination hS₀
    · have hg₁ : Int.gcd R₀ S₁ = 1 :=
        Int.isCoprime_iff_gcd_eq_one.mp
          ((Int.isCoprime_iff_gcd_eq_one.mpr hg₀).of_mul_right_right)
      have hR₀S₁ : R₀ * S₁ = (p : ℤ) ^ 2 * C₀ ^ 3 :=
        mul_left_cancel₀ hg_ne_zero (by linear_combination hR₀S₀)
      rcases coprime_split_prime_sq_mul_cube hp hR₀S₁ hg₁ with
        ⟨C₁, C₂, rfl, rfl⟩ | ⟨C₁, C₂, rfl, rfl⟩
      · refine ⟨C₁, C₂, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
        · linear_combination hR₀
        · linear_combination hS₀
      · refine ⟨C₁, C₂, Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))⟩
        · linear_combination hR₀
        · linear_combination hS₀

/-- If $p$ is prime and integers $R, S, C$ satisfy $R S = p^2 C^3$ with $g = \gcd(R, S)$ prime,
then there exist integers $C_1, C_2$ such that either $(R, S) = (g C_1^3, g C_2^3)$,
$\{R, S\} = \{g C_1^3, g^2 p^2 C_2^3\}$, or $\{R, S\} = \{g p^2 C_1^3, g^2 C_2^3\}$. -/
theorem prime_gcd_split_prime_sq_mul_cube {p : ℕ} {R S C : ℤ} (hp : p.Prime)
    (hRS : R * S = (p : ℤ) ^ 2 * C ^ 3) (hg : (Int.gcd R S).Prime) :
    ∃ C₁ C₂ : ℤ,
      (R, S) = ((Int.gcd R S : ℤ) * C₁ ^ 3, (Int.gcd R S : ℤ) * C₂ ^ 3) ∨
        ({R, S} : Set ℤ) =
          {(Int.gcd R S : ℤ) * C₁ ^ 3, (Int.gcd R S : ℤ) ^ 2 * (p : ℤ) ^ 2 * C₂ ^ 3} ∨
        ({R, S} : Set ℤ) =
          {(Int.gcd R S : ℤ) * (p : ℤ) ^ 2 * C₁ ^ 3, (Int.gcd R S : ℤ) ^ 2 * C₂ ^ 3} := by
  obtain ⟨C₁, C₂, h⟩ := prime_gcd_split_prime_sq_mul_cube_ordered hp hRS hg
  refine ⟨C₁, C₂, ?_⟩
  have hpair : ∀ {A B : ℤ}, R = A → S = B → ({R, S} : Set ℤ) = {A, B} :=
    fun hA hB ↦ congrArg₂ (fun a b ↦ ({a, b} : Set ℤ)) hA hB
  rcases h with ⟨hR, hS⟩ | ⟨hR, hS⟩ | ⟨hR, hS⟩ | ⟨hR, hS⟩ | ⟨hR, hS⟩
  · exact Or.inl (Prod.ext hR hS)
  · exact Or.inr (Or.inl (hpair hR hS))
  · exact Or.inr (Or.inl ((hpair hR hS).trans (Set.pair_comm _ _)))
  · exact Or.inr (Or.inr (hpair hR hS))
  · exact Or.inr (Or.inr ((hpair hR hS).trans (Set.pair_comm _ _)))

/-! ### 2. Greatest Common Divisors of Cyclotomic Factors -/

/-- For every integer $x$, $\gcd(x - 1, x^2 + x + 1) = \gcd(x - 1, 3)$. -/
theorem gcd_sub_one_sq_add_self_add_one (x : ℤ) :
    Int.gcd (x - 1) (x ^ 2 + x + 1) = Int.gcd (x - 1) 3 := by
  apply Nat.dvd_antisymm
  · rw [← Int.natCast_dvd_natCast]
    refine Int.dvd_coe_gcd (Int.gcd_dvd_left _ _) ?_
    obtain ⟨a, ha⟩ := Int.gcd_dvd_left (x - 1) (x ^ 2 + x + 1)
    obtain ⟨b, hb⟩ := Int.gcd_dvd_right (x - 1) (x ^ 2 + x + 1)
    exact ⟨b - a * (x + 2), by linear_combination hb - ha * (x + 2)⟩
  · rw [← Int.natCast_dvd_natCast]
    refine Int.dvd_coe_gcd (Int.gcd_dvd_left _ _) ?_
    obtain ⟨a, ha⟩ := Int.gcd_dvd_left (x - 1) 3
    obtain ⟨b, hb⟩ := Int.gcd_dvd_right (x - 1) 3
    exact ⟨a * (x + 2) + b, by linear_combination ha * (x + 2) + hb⟩

/-- For every integer $x$, $\gcd(x + 1, x^2 - x + 1) = \gcd(x + 1, 3)$. -/
theorem gcd_add_one_sq_sub_self_add_one (x : ℤ) :
    Int.gcd (x + 1) (x ^ 2 - x + 1) = Int.gcd (x + 1) 3 := by
  have h := gcd_sub_one_sq_add_self_add_one (-x)
  have h1 : -x - 1 = -(x + 1) := by ring
  have h2 : (-x) ^ 2 + -x + 1 = x ^ 2 - x + 1 := by ring
  rw [h1, h2, Int.neg_gcd, Int.neg_gcd] at h
  exact h

/-- Combined greatest-common-divisor reduction for the linear and quadratic factors of
$x^3 - 1$ and $x^3 + 1$. -/
theorem gcd_cyclotomic_three_pair (x : ℤ) :
    Int.gcd (x - 1) (x ^ 2 + x + 1) = Int.gcd (x - 1) 3 ∧
      Int.gcd (x + 1) (x ^ 2 - x + 1) = Int.gcd (x + 1) 3 :=
  ⟨gcd_sub_one_sq_add_self_add_one x, gcd_add_one_sq_sub_self_add_one x⟩

/-! ### 3. Small Differences of Integer Cubes -/

/-- The Diophantine equation $u^3 - v^3 = 2$ over $\mathbb{Z}$ has the unique solution
$(u, v) = (1, -1)$. -/
theorem cube_sub_cube_eq_two_iff {u v : ℤ} :
    u ^ 3 - v ^ 3 = 2 ↔ u = 1 ∧ v = -1 := by
  constructor
  · intro h
    have hfac : (u - v) * ((2 * u + v) ^ 2 + 3 * v ^ 2) = 8 := by linear_combination 4 * h
    have huv_pos : 1 ≤ u - v := by nlinarith [sq_nonneg (2 * u + v), sq_nonneg v]
    have hquad_le : (2 * u + v) ^ 2 + 3 * v ^ 2 ≤ 8 := by
      nlinarith [sq_nonneg (2 * u + v), sq_nonneg v]
    have hv_lo : -1 ≤ v := by nlinarith [sq_nonneg (2 * u + v)]
    have hv_hi : v ≤ 1 := by nlinarith [sq_nonneg (2 * u + v)]
    have hu_lo : -2 ≤ u := by nlinarith [sq_nonneg v]
    have hu_hi : u ≤ 2 := by nlinarith [sq_nonneg v]
    interval_cases u <;> interval_cases v <;> omega
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- The Diophantine equation $u^3 - v^3 = 1$ over $\mathbb{Z}$ has the sole solutions
$(u, v) = (1, 0)$ and $(u, v) = (0, -1)$. -/
theorem cube_sub_cube_eq_one_iff {u v : ℤ} :
    u ^ 3 - v ^ 3 = 1 ↔ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = -1) := by
  constructor
  · intro h
    have hfac : (u - v) * ((2 * u + v) ^ 2 + 3 * v ^ 2) = 4 := by linear_combination 4 * h
    have huv_pos : 1 ≤ u - v := by nlinarith [sq_nonneg (2 * u + v), sq_nonneg v]
    have hquad_le : (2 * u + v) ^ 2 + 3 * v ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg (2 * u + v), sq_nonneg v]
    have hv_lo : -1 ≤ v := by nlinarith [sq_nonneg (2 * u + v)]
    have hv_hi : v ≤ 1 := by nlinarith [sq_nonneg (2 * u + v)]
    have hu_lo : -1 ≤ u := by nlinarith [sq_nonneg v]
    have hu_hi : u ≤ 1 := by nlinarith [sq_nonneg v]
    interval_cases u <;> interval_cases v <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-! ### 4. Positivity and $3$-Adic Valuation of $x^2 \pm x + 1$ -/

/-- For every integer $x$, the cyclotomic polynomial $x^2 + x + 1$ is strictly positive. -/
theorem sq_add_self_add_one_pos (x : ℤ) : 0 < x ^ 2 + x + 1 := by
  nlinarith [sq_nonneg (2 * x + 1)]

/-- For every integer $x$, the quadratic polynomial $x^2 - x + 1$ is strictly positive. -/
theorem sq_sub_self_add_one_pos (x : ℤ) : 0 < x ^ 2 - x + 1 := by
  nlinarith [sq_nonneg (2 * x - 1)]

/-- If $3 \mid x - 1$, then the $3$-adic valuation of $x^2 + x + 1$ equals $1$. -/
theorem padicValInt_three_sq_add_self_add_one {x : ℤ} (h : (3 : ℤ) ∣ x - 1) :
    padicValInt 3 (x ^ 2 + x + 1) = 1 := by
  obtain ⟨k, hk⟩ := h
  have hx : x = 3 * k + 1 := by omega
  set m : ℤ := 3 * k ^ 2 + 3 * k + 1
  have hm_eq : x ^ 2 + x + 1 = m * (3 : ℕ) := by
    rw [hx]
    dsimp [m]
    ring
  have hm_ne : m ≠ 0 := by
    dsimp [m]
    omega
  have hm_ndvd : ¬ ((3 : ℕ) : ℤ) ∣ m := by
    rintro ⟨q, hq⟩
    dsimp [m] at hq
    omega
  have hfact : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [hm_eq, padicValInt_mul_eq_succ m hm_ne, padicValInt.eq_zero_of_not_dvd hm_ndvd, zero_add]

/-- If $3 \mid x + 1$, then the $3$-adic valuation of $x^2 - x + 1$ equals $1$. -/
theorem padicValInt_three_sq_sub_self_add_one {x : ℤ} (h : (3 : ℤ) ∣ x + 1) :
    padicValInt 3 (x ^ 2 - x + 1) = 1 := by
  have hneg : (3 : ℤ) ∣ -x - 1 := by
    obtain ⟨k, hk⟩ := h
    exact ⟨-k, by omega⟩
  have hval := padicValInt_three_sq_add_self_add_one hneg
  have heq : (-x) ^ 2 + -x + 1 = x ^ 2 - x + 1 := by ring
  rwa [heq] at hval

end Papers.arxiv_2507_16828
