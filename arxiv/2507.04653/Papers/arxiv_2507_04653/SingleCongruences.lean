module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin-Yue Li, Rong-Hua Wang, "$q$-Congruences
   for Z.-W. Sun's generalized polynomials $w^{(α)}_k(x)$", arXiv:2507.04653,
   https://arxiv.org/abs/2507.04653v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_04653/README.md.
-/

public import Papers.arxiv_2507_04653.Defs
public import Papers.arxiv_2507_04653.QLucas
public import Papers.arxiv_2507_04653.QSunPoly

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Polynomial $q$-Congruences and $q = 1$ Specializations

This module formalizes the single-polynomial $q$-congruences and their $q = 1$ specializations for
Z.-W. Sun's generalized polynomials $w_k^{(\alpha)}(x)$ in Li and Wang (`arXiv:2507.04653v1`), all
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_04653.qCongruence_single_mod_cyclotomic`: cyclotomic-modulus congruence
  $\Phi_d(q) \mid \sum_{k=0}^{n-1} [k(k+1)]^r [2k+1] q^{(n-1-k)(\alpha m+1)}
  w_k^{(\alpha)}(x; q)^m$ for every divisor $d > 1$ of $n$.
- `Papers.arxiv_2507_04653.qCongruence_single_mod_qInt`: combined $[n]_q$-modulus congruence.
- `Papers.arxiv_2507_04653.qCongruence_alt_single_mod_cyclotomic_odd`,
  `Papers.arxiv_2507_04653.qCongruence_alt_single_mod_cyclotomic_even`, and
  `Papers.arxiv_2507_04653.qCongruence_alt_single_mod_cyclotomic_prod`: odd-divisor,
  even-divisor, and combined alternating $q$-congruence modulo
  $\prod_{d \mid n,\, d > 1\text{ odd}} \Phi_d(q) \cdot
  \prod_{d \mid n,\, d > 1\text{ even}} \Phi_d(q^2)$.
- `Papers.arxiv_2507_04653.single_sum_dvd_pred`, `Papers.arxiv_2507_04653.single_sum_dvd_add`,
  `Papers.arxiv_2507_04653.gcd_two_dvd_three_consecutive`, and
  `Papers.arxiv_2507_04653.lcm_three_consecutive`: $q = 1$ specializations and three-consecutive
  LCM/GCD arithmetic.
- `Papers.arxiv_2507_04653.genSunPoly_single_sum_dvd`,
  `Papers.arxiv_2507_04653.genSunPoly_single_sum_int`,
  `Papers.arxiv_2507_04653.genSunPoly_alt_single_sum_dvd`, and
  `Papers.arxiv_2507_04653.genSunPoly_alt_single_sum_int`: exact $\mathbb{Z}[x]$ divisibility
  and literal $\mathbb{Q}[x]$ integrality forms of both non-alternating and alternating $q = 1$
  congruences.
- `Papers.arxiv_2507_04653.sun_conj_5_2_eq1_dvd`,
  `Papers.arxiv_2507_04653.sun_conj_5_2_eq1`,
  `Papers.arxiv_2507_04653.sun_conj_5_2_eq2_dvd_of_odd`,
  `Papers.arxiv_2507_04653.sun_conj_5_2_eq2_of_odd`,
  `Papers.arxiv_2507_04653.sun_conj_5_2_eq3_dvd_of_odd`, and
  `Papers.arxiv_2507_04653.sun_conj_5_2_eq3_of_odd`: corollaries for Sun's Conjecture 5.2
  (Conjecture 1.1).

## Source correspondence

- Section 2, Theorem 2.1 of
  `arXiv:2507.04653v1`: `qCongruence_single_mod_cyclotomic`.
- Section 1, Theorem 1.3:
  `qCongruence_single_mod_qInt`.
- Section 1 & Section 3, Theorem 1.4: `qCongruence_alt_single_mod_cyclotomic_odd`,
  `qCongruence_alt_single_mod_cyclotomic_even`, `qCongruence_alt_single_mod_cyclotomic_prod`.
- Section 1, $q = 1$ reduction & Theorem 1.5 (`\label{th:2022sun Conjecture 5.2 generalize}`,
  `\eqref{eq:th w(n,k)}`, `\eqref{eq:th -w(n,k)}`): `single_sum_dvd_pred`, `single_sum_dvd_add`,
  `genSunPoly_single_sum_dvd`, `genSunPoly_single_sum_int`, `genSunPoly_alt_single_sum_dvd`,
  `genSunPoly_alt_single_sum_int`.
- Section 1, Conjecture 1.1 (Sun Conjecture 5.2, `\eqref{eq:coj w(n,k)}`,
  `\eqref{eq:coj (2,m-1,n)}`, `\eqref{eq:coj 1/n(n+1)(n+2)}`): `sun_conj_5_2_eq1_dvd`,
  `sun_conj_5_2_eq1`, `sun_conj_5_2_eq2_dvd_of_odd`, `sun_conj_5_2_eq2_of_odd`,
  `sun_conj_5_2_eq3_dvd_of_odd`, `sun_conj_5_2_eq3_of_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_04653

open scoped Polynomial LaurentPolynomial

/-! ### Private algebraic, summation, and cyclotomic congruence helpers -/

private lemma dvd_eq_sub {R : Type*} [Ring R] {m x y : R} (h : x = y) : m ∣ x - y := by
  rw [h, sub_self]; exact dvd_zero m

private lemma C_dvd_sub_C {d x y : ℤ[T;T⁻¹]} (h : d ∣ x - y) :
    Polynomial.C d ∣ Polynomial.C x - Polynomial.C y := by
  rw [← map_sub]; exact map_dvd Polynomial.C h

private lemma dvd_mul_sub_mul {R : Type*} [CommRing R] {m x₁ y₁ x₂ y₂ : R}
    (h1 : m ∣ x₁ - y₁) (h2 : m ∣ x₂ - y₂) : m ∣ x₁ * x₂ - y₁ * y₂ := by
  rw [show x₁ * x₂ - y₁ * y₂ = (x₁ - y₁) * x₂ + y₁ * (x₂ - y₂) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h1 x₂) (dvd_mul_of_dvd_right h2 y₁)

private lemma dvd_mul3_sub_mul3 {R : Type*} [CommRing R] {m x₁ y₁ x₂ y₂ x₃ y₃ : R}
    (h1 : m ∣ x₁ - y₁) (h2 : m ∣ x₂ - y₂) (h3 : m ∣ x₃ - y₃) :
    m ∣ x₁ * x₂ * x₃ - y₁ * y₂ * y₃ :=
  dvd_mul_sub_mul (dvd_mul_sub_mul h1 h2) h3

private lemma dvd_mul4_sub_mul4 {R : Type*} [CommRing R] {m x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : R}
    (h1 : m ∣ x₁ - y₁) (h2 : m ∣ x₂ - y₂) (h3 : m ∣ x₃ - y₃) (h4 : m ∣ x₄ - y₄) :
    m ∣ x₁ * x₂ * x₃ * x₄ - y₁ * y₂ * y₃ * y₄ :=
  dvd_mul_sub_mul (dvd_mul3_sub_mul3 h1 h2 h3) h4

private lemma sum_range_mul_eq {M : Type*} [AddCommMonoid M] (h d : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range (h * d), f k =
      ∑ a ∈ Finset.range h, ∑ b ∈ Finset.range d, f (a * d + b) := by
  induction h with
  | zero => simp
  | succ h ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma sum_range_split_ends {M : Type*} [AddCommMonoid M] {d : ℕ} (hd : 2 < d)
    (g : ℕ → M) :
    ∑ b ∈ Finset.range d, g b = g 0 + g (d - 1) + ∑ b ∈ Finset.Icc 1 (d - 2), g b := by
  have hset : Finset.range d = insert 0 (insert (d - 1) (Finset.Icc 1 (d - 2))) := by
    ext b; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : (0 : ℕ) ∉ insert (d - 1) (Finset.Icc 1 (d - 2)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hd1 : d - 1 ∉ Finset.Icc 1 (d - 2) := by simp only [Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert h0, Finset.sum_insert hd1, add_assoc]

private lemma sum_range_eq_sum_Icc_one_pred {M : Type*} [AddCommMonoid M] {n : ℕ}
    (hn : 1 ≤ n) {f : ℕ → M} (hf0 : f 0 = 0) :
    ∑ k ∈ Finset.range n, f k = ∑ k ∈ Finset.Icc 1 (n - 1), f k := by
  have hset : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert h0, hf0, zero_add]

private lemma neg_one_pow_eq_of_even_add {R : Type*} [Ring R] {i j : ℕ}
    (h : Even (i + j)) : (-1 : R) ^ i = (-1 : R) ^ j := by
  obtain ⟨k, hk⟩ := h
  have hmul : (-1 : R) ^ i * (-1 : R) ^ j = 1 := by
    rw [← pow_add, hk, ← two_mul, pow_mul]; norm_num
  calc
    (-1 : R) ^ i = (-1 : R) ^ i * ((-1 : R) ^ j * (-1 : R) ^ j) := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    _ = ((-1 : R) ^ i * (-1 : R) ^ j) * (-1 : R) ^ j := by rw [mul_assoc]
    _ = (-1 : R) ^ j := by rw [hmul, one_mul]

private lemma neg_one_pow_eq_neg_of_odd_add {R : Type*} [Ring R] {i j : ℕ}
    (h : Odd (i + j)) : (-1 : R) ^ i = -((-1 : R) ^ j) := by
  obtain ⟨k, hk⟩ := h
  have hmul : (-1 : R) ^ i * (-1 : R) ^ j = -1 := by
    rw [← pow_add, hk, pow_succ, pow_mul]; norm_num
  calc
    (-1 : R) ^ i = (-1 : R) ^ i * ((-1 : R) ^ j * (-1 : R) ^ j) := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    _ = ((-1 : R) ^ i * (-1 : R) ^ j) * (-1 : R) ^ j := by rw [mul_assoc]
    _ = -((-1 : R) ^ j) := by rw [hmul, neg_one_mul]

private lemma odd_symm_cancel_shift (c b : ℤ) :
    laurentQInt (2 * b + 1) * LaurentPolynomial.T (c + (-1 - b)) +
      laurentQInt (-2 * b - 1) * LaurentPolynomial.T (c + b) = 0 := by
  have hfac :
      laurentQInt (2 * b + 1) * LaurentPolynomial.T (c + (-1 - b)) +
        laurentQInt (-2 * b - 1) * LaurentPolynomial.T (c + b) =
      LaurentPolynomial.T c *
        (laurentQInt (2 * b + 1) * LaurentPolynomial.T (-1 - b) +
          laurentQInt (-2 * b - 1) * LaurentPolynomial.T b) := by
    rw [LaurentPolynomial.T_add, LaurentPolynomial.T_add]; ring
  rw [hfac, laurentQInt_odd_symm_cancel, mul_zero]

private lemma odd_symm_cancel_mul (A : ℤ[T;T⁻¹]) (c b : ℤ) :
    A * laurentQInt (2 * b + 1) * LaurentPolynomial.T (c + (-1 - b)) +
      A * laurentQInt (-2 * b - 1) * LaurentPolynomial.T (c + b) = 0 := by
  linear_combination A * odd_symm_cancel_shift c b

private lemma laurentCyclotomic_dvd_T_add_mul (d : ℕ) (a b : ℤ) :
    laurentCyclotomic d ∣ LaurentPolynomial.T (a * d + b) - LaurentPolynomial.T b := by
  rw [show (LaurentPolynomial.T (a * d + b) - LaurentPolynomial.T b : ℤ[T;T⁻¹]) =
      (LaurentPolynomial.T (a * d) - 1) * LaurentPolynomial.T b by
    rw [sub_mul, one_mul, ← LaurentPolynomial.T_add]]
  exact dvd_mul_of_dvd_left (laurentCyclotomic_dvd_T_mul_sub_one d a) _

private lemma laurentCyclotomic_dvd_qInt_mul_succ_of_dvd {d k : ℕ} (hd1 : 1 < d)
    (hdiv : d ∣ k * (k + 1)) :
    laurentCyclotomic d ∣ laurentQInt ((k : ℤ) * ((k : ℤ) + 1)) := by
  have h := laurentCyclotomic_dvd_laurentQInt hdiv hd1
  rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h

private lemma laurentCyclotomic_dvd_qInt_mul_succ_shift {d : ℕ} (hd1 : 1 < d) (a b : ℕ) :
    laurentCyclotomic d ∣
      laurentQInt (((a * d + b : ℕ) : ℤ) * (((a * d + b : ℕ) : ℤ) + 1)) -
        laurentQInt ((b : ℤ) * ((b : ℤ) + 1)) := by
  have h := laurentCyclotomic_dvd_laurentQInt_add_mul hd1
    ((a : ℤ) * ((a : ℤ) * (d : ℤ) + 2 * (b : ℤ) + 1)) ((b : ℤ) * ((b : ℤ) + 1))
  rwa [show (a : ℤ) * ((a : ℤ) * (d : ℤ) + 2 * (b : ℤ) + 1) * (d : ℤ) +
      (b : ℤ) * ((b : ℤ) + 1) =
      ((a * d + b : ℕ) : ℤ) * (((a * d + b : ℕ) : ℤ) + 1) by push_cast; ring] at h

private lemma laurentCyclotomic_dvd_qInt_two_mul_shift {d : ℕ} (hd1 : 1 < d) (a b : ℕ) :
    laurentCyclotomic d ∣
      laurentQInt (2 * ((a * d + b : ℕ) : ℤ) + 1) - laurentQInt (2 * (b : ℤ) + 1) := by
  have h := laurentCyclotomic_dvd_laurentQInt_add_mul hd1 (2 * (a : ℤ)) (2 * (b : ℤ) + 1)
  rwa [show 2 * (a : ℤ) * (d : ℤ) + (2 * (b : ℤ) + 1) =
      2 * ((a * d + b : ℕ) : ℤ) + 1 by push_cast; ring] at h

private lemma add_lt_mul_of_lt {h d a b : ℕ} (ha : a < h) (hb : b < d) :
    a * d + b < h * d := by
  have hle : (a + 1) * d ≤ h * d := Nat.mul_le_mul_right d ha
  rw [add_mul, one_mul] at hle; omega

private lemma reflect_index_eq {h d a b : ℕ} (ha : a < h) (hb : b < d) :
    h * d - 1 - (a * d + b) = (h - 1 - a) * d + d - b - 1 := by
  have hle : (a + 1) * d ≤ h * d := Nat.mul_le_mul_right d ha
  rw [add_mul, one_mul] at hle
  have hmul : (h - 1 - a) * d + d = h * d - a * d := by
    calc
      (h - 1 - a) * d + d = ((h - 1 - a) + 1) * d := by rw [add_mul, one_mul]
      _ = (h - a) * d := by rw [show h - 1 - a + 1 = h - a by omega]
      _ = h * d - a * d := Nat.sub_mul h a d
  omega

private lemma cast_reflect_index {h d a b : ℕ} (ha : a < h) (hb : b < d) :
    ((h * d - 1 - (a * d + b) : ℕ) : ℤ) = ((h : ℤ) - (a : ℤ)) * (d : ℤ) - (b : ℤ) - 1 := by
  have hlt := add_lt_mul_of_lt ha hb
  rw [Nat.cast_sub (by omega : a * d + b ≤ h * d - 1), Nat.cast_sub (by omega : 1 ≤ h * d)]
  push_cast; ring

private lemma laurentCyclotomic_dvd_qInt_mul_succ_reflect {d : ℕ} (hd1 : 1 < d) {h a b : ℕ}
    (ha : a < h) (hb : b < d) :
    laurentCyclotomic d ∣
      laurentQInt (((h * d - 1 - (a * d + b) : ℕ) : ℤ) *
          (((h * d - 1 - (a * d + b) : ℕ) : ℤ) + 1)) -
        laurentQInt ((b : ℤ) * ((b : ℤ) + 1)) := by
  rw [cast_reflect_index ha hb]
  have h' := laurentCyclotomic_dvd_laurentQInt_add_mul hd1
    (((h : ℤ) - (a : ℤ)) * (((h : ℤ) - (a : ℤ)) * (d : ℤ) - 2 * (b : ℤ) - 1))
    ((b : ℤ) * ((b : ℤ) + 1))
  rwa [show ((h : ℤ) - (a : ℤ)) * (((h : ℤ) - (a : ℤ)) * (d : ℤ) - 2 * (b : ℤ) - 1) * (d : ℤ) +
      (b : ℤ) * ((b : ℤ) + 1) =
      (((h : ℤ) - (a : ℤ)) * (d : ℤ) - (b : ℤ) - 1) *
        ((((h : ℤ) - (a : ℤ)) * (d : ℤ) - (b : ℤ) - 1) + 1) by ring] at h'

private lemma laurentCyclotomic_dvd_qInt_two_mul_reflect {d : ℕ} (hd1 : 1 < d) {h a b : ℕ}
    (ha : a < h) (hb : b < d) :
    laurentCyclotomic d ∣
      laurentQInt (2 * ((h * d - 1 - (a * d + b) : ℕ) : ℤ) + 1) -
        laurentQInt (-2 * (b : ℤ) - 1) := by
  rw [cast_reflect_index ha hb]
  have h' := laurentCyclotomic_dvd_laurentQInt_add_mul hd1
    (2 * ((h : ℤ) - (a : ℤ))) (-2 * (b : ℤ) - 1)
  rwa [show 2 * ((h : ℤ) - (a : ℤ)) * (d : ℤ) + (-2 * (b : ℤ) - 1) =
      2 * (((h : ℤ) - (a : ℤ)) * (d : ℤ) - (b : ℤ) - 1) + 1 by ring] at h'

private lemma dvd_mul_succ_of_ends {d : ℕ} (a : ℕ) {b : ℕ} (hd : 1 ≤ d)
    (hb : b = 0 ∨ b = d - 1) : d ∣ (a * d + b) * (a * d + b + 1) := by
  rcases hb with rfl | rfl
  · exact dvd_mul_of_dvd_left (by simp) _
  · rw [show a * d + (d - 1) + 1 = (a + 1) * d by rw [add_mul, one_mul]; omega]
    exact dvd_mul_of_dvd_right (dvd_mul_left d (a + 1)) _

private lemma dvd_reflect_mul_succ_of_ends {h d a b : ℕ} (ha : a < h) (hd : 1 ≤ d)
    (hb : b = 0 ∨ b = d - 1) :
    d ∣ (h * d - 1 - (a * d + b)) * (h * d - 1 - (a * d + b) + 1) := by
  have hle : (a + 1) * d ≤ h * d := Nat.mul_le_mul_right d ha
  rw [add_mul, one_mul] at hle
  rcases hb with rfl | rfl
  · rw [show h * d - 1 - (a * d + 0) + 1 = (h - a) * d by rw [Nat.sub_mul]; omega]
    exact dvd_mul_of_dvd_right (dvd_mul_left d (h - a)) _
  · have hEq : h * d - 1 - (a * d + (d - 1)) = (h - 1 - a) * d := by
      have hsub : (h - 1 - a) * d = h * d - (a + 1) * d := by
        rw [show h - 1 - a = h - (a + 1) by omega, Nat.sub_mul]
      rw [hsub, add_mul, one_mul]; omega
    rw [hEq]
    exact dvd_mul_of_dvd_left (dvd_mul_left d (h - 1 - a)) _

private lemma laurentCyclotomic_dvd_subSq_of_odd_of_dvd {d : ℕ} (hd1 : 1 < d) (hodd : Odd d)
    {x : ℤ[T;T⁻¹]} (hx : laurentCyclotomic d ∣ x) : laurentCyclotomic d ∣ laurentSubSq x :=
  dvd_trans (laurentCyclotomic_dvd_subSq_of_odd hd1 hodd) (map_dvd laurentSubSq hx)

private lemma laurentCyclotomic_dvd_subSq_sub_of_odd {d : ℕ} (hd1 : 1 < d) (hodd : Odd d)
    {x y : ℤ[T;T⁻¹]} (h : laurentCyclotomic d ∣ x - y) :
    laurentCyclotomic d ∣ laurentSubSq x - laurentSubSq y := by
  simpa only [map_sub] using laurentCyclotomic_dvd_subSq_of_odd_of_dvd hd1 hodd h

private lemma laurentCyclotomic_two_mul_dvd_subSq_of_even {d : ℕ} (hde : Even d)
    {x : ℤ[T;T⁻¹]} (h : laurentCyclotomic d ∣ x) :
    laurentCyclotomic (2 * d) ∣ laurentSubSq x := by
  rw [← laurentSubSq_laurentCyclotomic_of_even hde]
  exact map_dvd laurentSubSq h

private lemma laurentCyclotomic_two_mul_dvd_subSq_sub_of_even {d : ℕ} (hde : Even d)
    {x y : ℤ[T;T⁻¹]} (h : laurentCyclotomic d ∣ x - y) :
    laurentCyclotomic (2 * d) ∣ laurentSubSq x - laurentSubSq y := by
  simpa only [map_sub] using laurentCyclotomic_two_mul_dvd_subSq_of_even hde h

private lemma laurentCyclotomic_two_mul_dvd_neg_T_sub {d : ℕ} (hd1 : 1 ≤ d) (hde : Even d)
    (x : ℤ) :
    laurentCyclotomic (2 * d) ∣
      -LaurentPolynomial.T (x - (d : ℤ)) - LaurentPolynomial.T x := by
  have hT := laurentSubSq_cyclotomic_dvd_T_add_one_of_even hd1 hde
  rw [laurentSubSq_laurentCyclotomic_of_even hde] at hT
  have heq : (-LaurentPolynomial.T (x - (d : ℤ)) - LaurentPolynomial.T x : ℤ[T;T⁻¹]) =
      -LaurentPolynomial.T (x - (d : ℤ)) * (LaurentPolynomial.T (d : ℤ) + 1) := by
    rw [mul_add, mul_one, neg_mul, ← LaurentPolynomial.T_add,
      show x - (d : ℤ) + (d : ℤ) = x by ring]; ring
  rw [heq]
  exact dvd_mul_of_dvd_right hT _

/-- Shared reflection-pairing reduction modulo $\Phi_D(q)$: if a sum over $0 \le k < h d$
vanishes at the residue endpoints $b \in \{0, d - 1\}$, reduces modulo $\Phi_D(q)$ to $G(a, b)$
directly and to $G'(h - 1 - a, b)$ under $k \mapsto h d - 1 - k$, and satisfies
$G(a, b) + G'(a, b) = 0$, then $\Phi_D(q)$ divides the sum. -/
private lemma C_laurentCyclotomic_dvd_sum_of_reflect_pair {D d h : ℕ} (hD : 1 ≤ D) (hd2 : 2 < d)
    (F : ℕ → (ℤ[T;T⁻¹])[X]) (G G' : ℕ → ℕ → (ℤ[T;T⁻¹])[X])
    (hF_end : ∀ a b, b = 0 ∨ b = d - 1 → Polynomial.C (laurentCyclotomic D) ∣ F (a * d + b))
    (hF_ref_end : ∀ a, a < h → ∀ b, b = 0 ∨ b = d - 1 →
      Polynomial.C (laurentCyclotomic D) ∣ F (h * d - 1 - (a * d + b)))
    (hfwd : ∀ a < h, ∀ b ∈ Finset.Icc 1 (d - 2),
      Polynomial.C (laurentCyclotomic D) ∣ F (a * d + b) - G a b)
    (href : ∀ a < h, ∀ b ∈ Finset.Icc 1 (d - 2),
      Polynomial.C (laurentCyclotomic D) ∣ F (h * d - 1 - (a * d + b)) - G' (h - 1 - a) b)
    (hcancel : ∀ a b, G a b + G' a b = 0) :
    Polynomial.C (laurentCyclotomic D) ∣ ∑ k ∈ Finset.range (h * d), F k := by
  have hfwd_sum : Polynomial.C (laurentCyclotomic D) ∣
      (∑ k ∈ Finset.range (h * d), F k) -
        ∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 2), G a b := by
    rw [sum_range_mul_eq h d F, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun a ha_mem ↦ ?_
    rw [sum_range_split_ends hd2 (fun b ↦ F (a * d + b)), add_sub_assoc]
    refine dvd_add (dvd_add (hF_end a 0 (Or.inl rfl)) (hF_end a (d - 1) (Or.inr rfl))) ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun b hb ↦ hfwd a (Finset.mem_range.mp ha_mem) b hb
  have href_sum : Polynomial.C (laurentCyclotomic D) ∣
      (∑ k ∈ Finset.range (h * d), F k) -
        ∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 2), G' a b := by
    rw [(Finset.sum_range_reflect F (h * d)).symm,
      (Finset.sum_range_reflect (fun a ↦ ∑ b ∈ Finset.Icc 1 (d - 2), G' a b) h).symm,
      sum_range_mul_eq h d (fun k ↦ F (h * d - 1 - k)), ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun a ha_mem ↦ ?_
    have ha : a < h := Finset.mem_range.mp ha_mem
    rw [sum_range_split_ends hd2 (fun b ↦ F (h * d - 1 - (a * d + b))), add_sub_assoc]
    refine dvd_add
      (dvd_add (hF_ref_end a ha 0 (Or.inl rfl)) (hF_ref_end a ha (d - 1) (Or.inr rfl))) ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun b hb ↦ href a ha b hb
  have hsum0 :
      (∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 2), G a b) +
        (∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 2), G' a b) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun b _ ↦ hcancel a b
  have htwo : Polynomial.C (laurentCyclotomic D) ∣ 2 * ∑ k ∈ Finset.range (h * d), F k := by
    have hadd := dvd_add hfwd_sum href_sum
    have hEq :
        ((∑ k ∈ Finset.range (h * d), F k) -
            ∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 2), G a b) +
          ((∑ k ∈ Finset.range (h * d), F k) -
            ∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 2), G' a b) =
        2 * ∑ k ∈ Finset.range (h * d), F k := by linear_combination -hsum0
    rwa [hEq] at hadd
  exact C_laurentCyclotomic_dvd_of_dvd_two_mul hD htwo

/-! ### Non-alternating single-polynomial $q$-congruences -/

/-- For positive integers $\alpha, m, n, r$ and every divisor $d > 1$ of $n$, the cyclotomic
polynomial $\Phi_d(q)$ divides
$\sum_{k=0}^{n-1} [k(k+1)]_q^r [2k+1]_q q^{(n-1-k)(\alpha m+1)} w_k^{(\alpha)}(x; q)^m$ in
$(\mathbb{Z}[T, T^{-1}])[X]$. -/
theorem qCongruence_single_mod_cyclotomic {α m n r d : ℕ}
    (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) (hd : d ∣ n) (hd1 : 1 < d) :
    Polynomial.C (laurentCyclotomic d) ∣
      ∑ k ∈ Finset.range n,
        Polynomial.C
          (laurentQInt ((k : ℤ) * ((k : ℤ) + 1)) ^ r *
            laurentQInt (2 * (k : ℤ) + 1) *
            LaurentPolynomial.T (((n : ℤ) - 1 - (k : ℤ)) * ((α : ℤ) * (m : ℤ) + 1))) *
          (qGenSunPoly α k) ^ m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  set M : ℕ := m' + 1
  rcases eq_or_lt_of_le (show 2 ≤ d by omega) with rfl | hd2
  · refine Finset.dvd_sum fun k _ ↦ ?_
    have hev : 2 ∣ k * (k + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self k)
    have hqr := dvd_pow (laurentCyclotomic_dvd_qInt_mul_succ_of_dvd hd1 hev) (by omega : r ≠ 0)
    exact dvd_mul_of_dvd_left
      (map_dvd Polynomial.C (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqr _) _)) _
  · obtain ⟨h, rfl⟩ := hd
    rw [mul_comm d h]
    let F : ℕ → (ℤ[T;T⁻¹])[X] := fun k ↦
      Polynomial.C
        (laurentQInt ((k : ℤ) * ((k : ℤ) + 1)) ^ r * laurentQInt (2 * (k : ℤ) + 1) *
          LaurentPolynomial.T
            ((((h * d : ℕ) : ℤ) - 1 - (k : ℤ)) * ((α : ℤ) * (M : ℤ) + 1))) *
        (qGenSunPoly α k) ^ M
    let G : ℕ → ℕ → (ℤ[T;T⁻¹])[X] := fun a b ↦
      Polynomial.C
        (laurentQInt ((b : ℤ) * ((b : ℤ) + 1)) ^ r * laurentQInt (2 * (b : ℤ) + 1) *
          LaurentPolynomial.T (-((α : ℤ) * (M : ℤ) * ((b : ℤ) + 1)) + (-1 - (b : ℤ)))) *
        (qBPoly α a (b : ℤ) d) ^ M
    let G' : ℕ → ℕ → (ℤ[T;T⁻¹])[X] := fun a b ↦
      Polynomial.C
        (laurentQInt ((b : ℤ) * ((b : ℤ) + 1)) ^ r * laurentQInt (-2 * (b : ℤ) - 1) *
          LaurentPolynomial.T (-((α : ℤ) * (M : ℤ) * ((b : ℤ) + 1)) + (b : ℤ))) *
        (qBPoly α a (b : ℤ) d) ^ M
    refine C_laurentCyclotomic_dvd_sum_of_reflect_pair (by omega : 1 ≤ d) hd2 F G G'
      ?_ ?_ ?_ ?_ ?_
    · intro a b hb
      have hq := dvd_pow
        (laurentCyclotomic_dvd_qInt_mul_succ_of_dvd hd1 (dvd_mul_succ_of_ends a (by omega) hb))
        (by omega : r ≠ 0)
      exact dvd_mul_of_dvd_left
        (map_dvd Polynomial.C (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq _) _)) _
    · intro a ha b hb
      have hq := dvd_pow
        (laurentCyclotomic_dvd_qInt_mul_succ_of_dvd hd1
          (dvd_reflect_mul_succ_of_ends ha (by omega) hb))
        (by omega : r ≠ 0)
      exact dvd_mul_of_dvd_left
        (map_dvd Polynomial.C (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq _) _)) _
    · intro a _ b hb
      obtain ⟨hb1, hbd⟩ := Finset.mem_Icc.mp hb
      have h1 := dvd_trans (laurentCyclotomic_dvd_qInt_mul_succ_shift hd1 a b)
        (sub_dvd_pow_sub_pow _ _ r)
      have h2 := laurentCyclotomic_dvd_qInt_two_mul_shift hd1 a b
      have h3 : laurentCyclotomic d ∣
          LaurentPolynomial.T
              ((((h * d : ℕ) : ℤ) - 1 - ((a * d + b : ℕ) : ℤ)) * ((α : ℤ) * (M : ℤ) + 1)) -
            LaurentPolynomial.T (-((α : ℤ) * (M : ℤ) * ((b : ℤ) + 1)) + (-1 - (b : ℤ))) := by
        have h' := laurentCyclotomic_dvd_T_add_mul d
          (((h : ℤ) - (a : ℤ)) * ((α : ℤ) * (M : ℤ) + 1))
          (-((α : ℤ) * (M : ℤ) * ((b : ℤ) + 1)) + (-1 - (b : ℤ)))
        rwa [show ((h : ℤ) - (a : ℤ)) * ((α : ℤ) * (M : ℤ) + 1) * (d : ℤ) +
            (-((α : ℤ) * (M : ℤ) * ((b : ℤ) + 1)) + (-1 - (b : ℤ))) =
            (((h * d : ℕ) : ℤ) - 1 - ((a * d + b : ℕ) : ℤ)) * ((α : ℤ) * (M : ℤ) + 1) by
          push_cast; ring] at h'
      have hw := dvd_trans (qGenSunPoly_mod_cyclotomic hα hd2 a hb1 hbd)
        (sub_dvd_pow_sub_pow _ _ M)
      exact dvd_mul_sub_mul (C_dvd_sub_C (dvd_mul3_sub_mul3 h1 h2 h3)) hw
    · intro a ha b hb
      obtain ⟨hb1, hbd⟩ := Finset.mem_Icc.mp hb
      have hb_lt : b < d := by omega
      have h1 := dvd_trans (laurentCyclotomic_dvd_qInt_mul_succ_reflect hd1 ha hb_lt)
        (sub_dvd_pow_sub_pow _ _ r)
      have h2 := laurentCyclotomic_dvd_qInt_two_mul_reflect hd1 ha hb_lt
      have h3 : laurentCyclotomic d ∣
          LaurentPolynomial.T
              ((((h * d : ℕ) : ℤ) - 1 - ((h * d - 1 - (a * d + b) : ℕ) : ℤ)) *
                ((α : ℤ) * (M : ℤ) + 1)) -
            LaurentPolynomial.T ((b : ℤ) * ((α : ℤ) * (M : ℤ) + 1)) := by
        rw [cast_reflect_index ha hb_lt]
        have h' := laurentCyclotomic_dvd_T_add_mul d
          ((a : ℤ) * ((α : ℤ) * (M : ℤ) + 1)) ((b : ℤ) * ((α : ℤ) * (M : ℤ) + 1))
        rwa [show (a : ℤ) * ((α : ℤ) * (M : ℤ) + 1) * (d : ℤ) +
            (b : ℤ) * ((α : ℤ) * (M : ℤ) + 1) =
            (((h * d : ℕ) : ℤ) - 1 - (((h : ℤ) - (a : ℤ)) * (d : ℤ) - (b : ℤ) - 1)) *
              ((α : ℤ) * (M : ℤ) + 1) by push_cast; ring] at h'
      have hw : Polynomial.C (laurentCyclotomic d) ∣
          (qGenSunPoly α (h * d - 1 - (a * d + b))) ^ M -
            Polynomial.C (LaurentPolynomial.T (-((α : ℤ) * (M : ℤ) * (2 * (b : ℤ) + 1)))) *
              (qBPoly α (h - 1 - a) (b : ℤ) d) ^ M := by
        rw [reflect_index_eq ha hb_lt]
        have hstep := dvd_trans
          (qGenSunPoly_reflect_mod_cyclotomic hα hd2 (h - 1 - a) hb1 hbd)
          (sub_dvd_pow_sub_pow _ _ M)
        rwa [mul_pow, ← Polynomial.C_pow, LaurentPolynomial.T_pow,
          show (M : ℤ) * -((α : ℤ) * (2 * (b : ℤ) + 1)) =
            -((α : ℤ) * (M : ℤ) * (2 * (b : ℤ) + 1)) by ring] at hstep
      have hcomb := dvd_mul_sub_mul (C_dvd_sub_C (dvd_mul3_sub_mul3 h1 h2 h3)) hw
      have hG'_eq :
          Polynomial.C
              (laurentQInt ((b : ℤ) * ((b : ℤ) + 1)) ^ r * laurentQInt (-2 * (b : ℤ) - 1) *
                LaurentPolynomial.T ((b : ℤ) * ((α : ℤ) * (M : ℤ) + 1))) *
            (Polynomial.C (LaurentPolynomial.T (-((α : ℤ) * (M : ℤ) * (2 * (b : ℤ) + 1)))) *
              (qBPoly α (h - 1 - a) (b : ℤ) d) ^ M) = G' (h - 1 - a) b := by
        dsimp only [G']
        rw [← mul_assoc, ← map_mul, mul_assoc _ (LaurentPolynomial.T _),
          ← LaurentPolynomial.T_add,
          show (b : ℤ) * ((α : ℤ) * (M : ℤ) + 1) + -((α : ℤ) * (M : ℤ) * (2 * (b : ℤ) + 1)) =
            -((α : ℤ) * (M : ℤ) * ((b : ℤ) + 1)) + (b : ℤ) by ring]
      rwa [hG'_eq] at hcomb
    · intro a b
      dsimp only [G, G']
      rw [← add_mul, ← map_add, odd_symm_cancel_mul, map_zero, zero_mul]

/-- For positive integers $\alpha, m, n, r$, the $q$-integer $[n]_q$ divides
$\sum_{k=0}^{n-1} [k(k+1)]_q^r [2k+1]_q q^{(n-1-k)(\alpha m+1)} w_k^{(\alpha)}(x; q)^m$ in
$(\mathbb{Z}[T, T^{-1}])[X]$. -/
theorem qCongruence_single_mod_qInt {α m n r : ℕ}
    (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Polynomial.C (laurentQInt (n : ℤ)) ∣
      ∑ k ∈ Finset.range n,
        Polynomial.C
          (laurentQInt ((k : ℤ) * ((k : ℤ) + 1)) ^ r *
            laurentQInt (2 * (k : ℤ) + 1) *
            LaurentPolynomial.T (((n : ℤ) - 1 - (k : ℤ)) * ((α : ℤ) * (m : ℤ) + 1))) *
          (qGenSunPoly α k) ^ m :=
  C_laurentQInt_dvd_of_forall_cyclotomic_dvd hn fun _ hd hd1 ↦
    qCongruence_single_mod_cyclotomic hα hm hn hr hd hd1

/-! ### Alternating single-polynomial $q$-congruences -/

/-- For positive integers $\alpha, m, n, r$ and every odd divisor $d > 1$ of $n$, $\Phi_d(q)$
divides $\sum_{k=0}^{n-1} (-1)^k [k(k+1)]_{q^2}^r [2k+1]_q q^{(n-1-k)(2\alpha m+1)}
w_k^{(\alpha)}(x; q^2)^m$ in $(\mathbb{Z}[T, T^{-1}])[X]$. -/
theorem qCongruence_alt_single_mod_cyclotomic_odd {α m n r d : ℕ}
    (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hd : d ∣ n) (hd1 : 1 < d) (hodd : Odd d) :
    Polynomial.C (laurentCyclotomic d) ∣
      ∑ k ∈ Finset.range n,
        Polynomial.C
          ((-1 : ℤ[T;T⁻¹]) ^ k *
            laurentSubSq (laurentQInt ((k : ℤ) * ((k : ℤ) + 1))) ^ r *
            laurentQInt (2 * (k : ℤ) + 1) *
            LaurentPolynomial.T
              (((n : ℤ) - 1 - (k : ℤ)) * (2 * (α : ℤ) * (m : ℤ) + 1))) *
          (polyLaurSubSq (qGenSunPoly α k)) ^ m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  set M : ℕ := m' + 1
  have hd2 : 2 < d := by obtain ⟨u, rfl⟩ := hodd; omega
  obtain ⟨h, rfl⟩ := hd
  rw [mul_comm d h]
  have hsubSq_C : Polynomial.C (laurentCyclotomic d) ∣
      Polynomial.C (laurentSubSq (laurentCyclotomic d)) :=
    map_dvd Polynomial.C (laurentCyclotomic_dvd_subSq_of_odd hd1 hodd)
  let F : ℕ → (ℤ[T;T⁻¹])[X] := fun k ↦
    Polynomial.C
      ((-1 : ℤ[T;T⁻¹]) ^ k * laurentSubSq (laurentQInt ((k : ℤ) * ((k : ℤ) + 1))) ^ r *
        laurentQInt (2 * (k : ℤ) + 1) *
        LaurentPolynomial.T
          ((((h * d : ℕ) : ℤ) - 1 - (k : ℤ)) * (2 * (α : ℤ) * (M : ℤ) + 1))) *
      (polyLaurSubSq (qGenSunPoly α k)) ^ M
  let G : ℕ → ℕ → (ℤ[T;T⁻¹])[X] := fun a b ↦
    Polynomial.C
      ((-1 : ℤ[T;T⁻¹]) ^ (a * d + b) * laurentSubSq (laurentQInt ((b : ℤ) * ((b : ℤ) + 1))) ^ r *
        laurentQInt (2 * (b : ℤ) + 1) *
        LaurentPolynomial.T (-(2 * (α : ℤ) * (M : ℤ) * ((b : ℤ) + 1)) + (-1 - (b : ℤ)))) *
      (polyLaurSubSq (qBPoly α a (b : ℤ) d)) ^ M
  let G' : ℕ → ℕ → (ℤ[T;T⁻¹])[X] := fun a b ↦
    Polynomial.C
      ((-1 : ℤ[T;T⁻¹]) ^ (a * d + b) * laurentSubSq (laurentQInt ((b : ℤ) * ((b : ℤ) + 1))) ^ r *
        laurentQInt (-2 * (b : ℤ) - 1) *
        LaurentPolynomial.T (-(2 * (α : ℤ) * (M : ℤ) * ((b : ℤ) + 1)) + (b : ℤ))) *
      (polyLaurSubSq (qBPoly α a (b : ℤ) d)) ^ M
  refine C_laurentCyclotomic_dvd_sum_of_reflect_pair (by omega : 1 ≤ d) hd2 F G G'
    ?_ ?_ ?_ ?_ ?_
  · intro a b hb
    have hq := dvd_pow
      (laurentCyclotomic_dvd_subSq_of_odd_of_dvd hd1 hodd
        (laurentCyclotomic_dvd_qInt_mul_succ_of_dvd hd1 (dvd_mul_succ_of_ends a (by omega) hb)))
      (by omega : r ≠ 0)
    exact dvd_mul_of_dvd_left
      (map_dvd Polynomial.C
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)) _
  · intro a ha b hb
    have hq := dvd_pow
      (laurentCyclotomic_dvd_subSq_of_odd_of_dvd hd1 hodd
        (laurentCyclotomic_dvd_qInt_mul_succ_of_dvd hd1
          (dvd_reflect_mul_succ_of_ends ha (by omega) hb)))
      (by omega : r ≠ 0)
    exact dvd_mul_of_dvd_left
      (map_dvd Polynomial.C
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)) _
  · intro a _ b hb
    obtain ⟨hb1, hbd⟩ := Finset.mem_Icc.mp hb
    have h1 := dvd_trans
      (laurentCyclotomic_dvd_subSq_sub_of_odd hd1 hodd
        (laurentCyclotomic_dvd_qInt_mul_succ_shift hd1 a b))
      (sub_dvd_pow_sub_pow _ _ r)
    have h2 := laurentCyclotomic_dvd_qInt_two_mul_shift hd1 a b
    have h3 : laurentCyclotomic d ∣
        LaurentPolynomial.T
            ((((h * d : ℕ) : ℤ) - 1 - ((a * d + b : ℕ) : ℤ)) * (2 * (α : ℤ) * (M : ℤ) + 1)) -
          LaurentPolynomial.T (-(2 * (α : ℤ) * (M : ℤ) * ((b : ℤ) + 1)) + (-1 - (b : ℤ))) := by
      have h' := laurentCyclotomic_dvd_T_add_mul d
        (((h : ℤ) - (a : ℤ)) * (2 * (α : ℤ) * (M : ℤ) + 1))
        (-(2 * (α : ℤ) * (M : ℤ) * ((b : ℤ) + 1)) + (-1 - (b : ℤ)))
      rwa [show ((h : ℤ) - (a : ℤ)) * (2 * (α : ℤ) * (M : ℤ) + 1) * (d : ℤ) +
          (-(2 * (α : ℤ) * (M : ℤ) * ((b : ℤ) + 1)) + (-1 - (b : ℤ))) =
          (((h * d : ℕ) : ℤ) - 1 - ((a * d + b : ℕ) : ℤ)) * (2 * (α : ℤ) * (M : ℤ) + 1) by
        push_cast; ring] at h'
    have hw := dvd_trans
      (dvd_trans hsubSq_C (polyLaurSubSq_qGenSunPoly_mod_cyclotomic hα hd2 a hb1 hbd))
      (sub_dvd_pow_sub_pow _ _ M)
    exact dvd_mul_sub_mul (C_dvd_sub_C (dvd_mul4_sub_mul4 (dvd_eq_sub rfl) h1 h2 h3)) hw
  · intro a ha b hb
    obtain ⟨hb1, hbd⟩ := Finset.mem_Icc.mp hb
    have hb_lt : b < d := by omega
    have hsign : (-1 : ℤ[T;T⁻¹]) ^ (h * d - 1 - (a * d + b)) =
        (-1 : ℤ[T;T⁻¹]) ^ ((h - 1 - a) * d + b) := by
      rw [reflect_index_eq ha hb_lt]
      obtain ⟨u, hu⟩ := hodd
      exact neg_one_pow_eq_of_even_add ⟨(h - 1 - a) * d + u, by omega⟩
    have h1 := dvd_trans
      (laurentCyclotomic_dvd_subSq_sub_of_odd hd1 hodd
        (laurentCyclotomic_dvd_qInt_mul_succ_reflect hd1 ha hb_lt))
      (sub_dvd_pow_sub_pow _ _ r)
    have h2 := laurentCyclotomic_dvd_qInt_two_mul_reflect hd1 ha hb_lt
    have h3 : laurentCyclotomic d ∣
        LaurentPolynomial.T
            ((((h * d : ℕ) : ℤ) - 1 - ((h * d - 1 - (a * d + b) : ℕ) : ℤ)) *
              (2 * (α : ℤ) * (M : ℤ) + 1)) -
          LaurentPolynomial.T ((b : ℤ) * (2 * (α : ℤ) * (M : ℤ) + 1)) := by
      rw [cast_reflect_index ha hb_lt]
      have h' := laurentCyclotomic_dvd_T_add_mul d
        ((a : ℤ) * (2 * (α : ℤ) * (M : ℤ) + 1)) ((b : ℤ) * (2 * (α : ℤ) * (M : ℤ) + 1))
      rwa [show (a : ℤ) * (2 * (α : ℤ) * (M : ℤ) + 1) * (d : ℤ) +
          (b : ℤ) * (2 * (α : ℤ) * (M : ℤ) + 1) =
          (((h * d : ℕ) : ℤ) - 1 - (((h : ℤ) - (a : ℤ)) * (d : ℤ) - (b : ℤ) - 1)) *
            (2 * (α : ℤ) * (M : ℤ) + 1) by push_cast; ring] at h'
    have hw : Polynomial.C (laurentCyclotomic d) ∣
        (polyLaurSubSq (qGenSunPoly α (h * d - 1 - (a * d + b)))) ^ M -
          Polynomial.C (LaurentPolynomial.T (-(2 * (α : ℤ) * (M : ℤ) * (2 * (b : ℤ) + 1)))) *
            (polyLaurSubSq (qBPoly α (h - 1 - a) (b : ℤ) d)) ^ M := by
      rw [reflect_index_eq ha hb_lt]
      have hstep := dvd_trans
        (dvd_trans hsubSq_C
          (polyLaurSubSq_qGenSunPoly_reflect_mod_cyclotomic hα hd2 (h - 1 - a) hb1 hbd))
        (sub_dvd_pow_sub_pow _ _ M)
      rwa [mul_pow, ← Polynomial.C_pow, LaurentPolynomial.T_pow,
        show (M : ℤ) * -((2 * (α : ℤ)) * (2 * (b : ℤ) + 1)) =
          -(2 * (α : ℤ) * (M : ℤ) * (2 * (b : ℤ) + 1)) by ring] at hstep
    have hcomb := dvd_mul_sub_mul (C_dvd_sub_C (dvd_mul4_sub_mul4 (dvd_eq_sub hsign) h1 h2 h3)) hw
    have hG'_eq :
        Polynomial.C
            ((-1 : ℤ[T;T⁻¹]) ^ ((h - 1 - a) * d + b) *
              laurentSubSq (laurentQInt ((b : ℤ) * ((b : ℤ) + 1))) ^ r *
              laurentQInt (-2 * (b : ℤ) - 1) *
              LaurentPolynomial.T ((b : ℤ) * (2 * (α : ℤ) * (M : ℤ) + 1))) *
          (Polynomial.C (LaurentPolynomial.T (-(2 * (α : ℤ) * (M : ℤ) * (2 * (b : ℤ) + 1)))) *
            (polyLaurSubSq (qBPoly α (h - 1 - a) (b : ℤ) d)) ^ M) = G' (h - 1 - a) b := by
      dsimp only [G']
      rw [← mul_assoc, ← map_mul, mul_assoc _ (LaurentPolynomial.T _), ← LaurentPolynomial.T_add,
        show (b : ℤ) * (2 * (α : ℤ) * (M : ℤ) + 1) +
            -(2 * (α : ℤ) * (M : ℤ) * (2 * (b : ℤ) + 1)) =
          -(2 * (α : ℤ) * (M : ℤ) * ((b : ℤ) + 1)) + (b : ℤ) by ring]
    rwa [hG'_eq] at hcomb
  · intro a b
    dsimp only [G, G']
    rw [← add_mul, ← map_add, odd_symm_cancel_mul, map_zero, zero_mul]

/-- For positive integers $\alpha, m, n, r$ and every even divisor $d > 1$ of $n$, $\Phi_d(q^2)$
divides $\sum_{k=0}^{n-1} (-1)^k [k(k+1)]_{q^2}^r [2k+1]_q q^{(n-1-k)(2\alpha m+1)}
w_k^{(\alpha)}(x; q^2)^m$ in $(\mathbb{Z}[T, T^{-1}])[X]$. -/
theorem qCongruence_alt_single_mod_cyclotomic_even {α m n r d : ℕ}
    (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hd : d ∣ n) (hd1 : 1 < d) (heven : Even d) :
    Polynomial.C (laurentSubSq (laurentCyclotomic d)) ∣
      ∑ k ∈ Finset.range n,
        Polynomial.C
          ((-1 : ℤ[T;T⁻¹]) ^ k *
            laurentSubSq (laurentQInt ((k : ℤ) * ((k : ℤ) + 1))) ^ r *
            laurentQInt (2 * (k : ℤ) + 1) *
            LaurentPolynomial.T
              (((n : ℤ) - 1 - (k : ℤ)) * (2 * (α : ℤ) * (m : ℤ) + 1))) *
          (polyLaurSubSq (qGenSunPoly α k)) ^ m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  set M : ℕ := m' + 1
  rcases eq_or_lt_of_le (show 2 ≤ d by omega) with rfl | hd2
  · refine Finset.dvd_sum fun k _ ↦ ?_
    have hev : 2 ∣ k * (k + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self k)
    have hq := dvd_pow
      (map_dvd laurentSubSq (laurentCyclotomic_dvd_qInt_mul_succ_of_dvd hd1 hev))
      (by omega : r ≠ 0)
    exact dvd_mul_of_dvd_left
      (map_dvd Polynomial.C
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)) _
  · rw [laurentSubSq_laurentCyclotomic_of_even heven]
    obtain ⟨h, rfl⟩ := hd
    rw [mul_comm d h]
    let F : ℕ → (ℤ[T;T⁻¹])[X] := fun k ↦
      Polynomial.C
        ((-1 : ℤ[T;T⁻¹]) ^ k * laurentSubSq (laurentQInt ((k : ℤ) * ((k : ℤ) + 1))) ^ r *
          laurentQInt (2 * (k : ℤ) + 1) *
          LaurentPolynomial.T
            ((((h * d : ℕ) : ℤ) - 1 - (k : ℤ)) * (2 * (α : ℤ) * (M : ℤ) + 1))) *
        (polyLaurSubSq (qGenSunPoly α k)) ^ M
    let G : ℕ → ℕ → (ℤ[T;T⁻¹])[X] := fun a b ↦
      Polynomial.C
        ((-1 : ℤ[T;T⁻¹]) ^ b * laurentSubSq (laurentQInt ((b : ℤ) * ((b : ℤ) + 1))) ^ r *
          laurentQInt (2 * (b : ℤ) + 1) *
          LaurentPolynomial.T
            ((((h : ℤ) - (a : ℤ)) * (d : ℤ) - 2 * (α : ℤ) * (M : ℤ) * ((b : ℤ) + 1)) +
              (-1 - (b : ℤ)))) *
        (polyLaurSubSq (qBPoly α a (b : ℤ) d)) ^ M
    let G' : ℕ → ℕ → (ℤ[T;T⁻¹])[X] := fun a b ↦
      Polynomial.C
        ((-1 : ℤ[T;T⁻¹]) ^ b * laurentSubSq (laurentQInt ((b : ℤ) * ((b : ℤ) + 1))) ^ r *
          laurentQInt (-2 * (b : ℤ) - 1) *
          LaurentPolynomial.T
            ((((h : ℤ) - (a : ℤ)) * (d : ℤ) - 2 * (α : ℤ) * (M : ℤ) * ((b : ℤ) + 1)) +
              (b : ℤ))) *
        (polyLaurSubSq (qBPoly α a (b : ℤ) d)) ^ M
    refine C_laurentCyclotomic_dvd_sum_of_reflect_pair (by omega : 1 ≤ 2 * d) hd2 F G G'
      ?_ ?_ ?_ ?_ ?_
    · intro a b hb
      have hq := dvd_pow
        (laurentCyclotomic_two_mul_dvd_subSq_of_even heven
          (laurentCyclotomic_dvd_qInt_mul_succ_of_dvd hd1 (dvd_mul_succ_of_ends a (by omega) hb)))
        (by omega : r ≠ 0)
      exact dvd_mul_of_dvd_left
        (map_dvd Polynomial.C
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)) _
    · intro a ha b hb
      have hq := dvd_pow
        (laurentCyclotomic_two_mul_dvd_subSq_of_even heven
          (laurentCyclotomic_dvd_qInt_mul_succ_of_dvd hd1
            (dvd_reflect_mul_succ_of_ends ha (by omega) hb)))
        (by omega : r ≠ 0)
      exact dvd_mul_of_dvd_left
        (map_dvd Polynomial.C
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)) _
    · intro a _ b hb
      obtain ⟨hb1, hbd⟩ := Finset.mem_Icc.mp hb
      have hsign : (-1 : ℤ[T;T⁻¹]) ^ (a * d + b) = (-1 : ℤ[T;T⁻¹]) ^ b := by
        obtain ⟨u, hu⟩ := heven
        exact neg_one_pow_eq_of_even_add ⟨a * u + b, by rw [hu]; ring⟩
      have h1 := dvd_trans
        (laurentCyclotomic_two_mul_dvd_subSq_sub_of_even heven
          (laurentCyclotomic_dvd_qInt_mul_succ_shift hd1 a b))
        (sub_dvd_pow_sub_pow _ _ r)
      have h2 : laurentCyclotomic (2 * d) ∣
          laurentQInt (2 * ((a * d + b : ℕ) : ℤ) + 1) - laurentQInt (2 * (b : ℤ) + 1) := by
        have h' := laurentCyclotomic_dvd_laurentQInt_add_mul (d := 2 * d) (by omega)
          (a : ℤ) (2 * (b : ℤ) + 1)
        rwa [show (a : ℤ) * ((2 * d : ℕ) : ℤ) + (2 * (b : ℤ) + 1) =
            2 * ((a * d + b : ℕ) : ℤ) + 1 by push_cast; ring] at h'
      have h3 : laurentCyclotomic (2 * d) ∣
          LaurentPolynomial.T
              ((((h * d : ℕ) : ℤ) - 1 - ((a * d + b : ℕ) : ℤ)) * (2 * (α : ℤ) * (M : ℤ) + 1)) -
            LaurentPolynomial.T
              ((((h : ℤ) - (a : ℤ)) * (d : ℤ) - 2 * (α : ℤ) * (M : ℤ) * ((b : ℤ) + 1)) +
                (-1 - (b : ℤ))) := by
        have h' := laurentCyclotomic_dvd_T_add_mul (2 * d)
          (((h : ℤ) - (a : ℤ)) * (α : ℤ) * (M : ℤ))
          ((((h : ℤ) - (a : ℤ)) * (d : ℤ) - 2 * (α : ℤ) * (M : ℤ) * ((b : ℤ) + 1)) +
            (-1 - (b : ℤ)))
        rwa [show ((h : ℤ) - (a : ℤ)) * (α : ℤ) * (M : ℤ) * ((2 * d : ℕ) : ℤ) +
            ((((h : ℤ) - (a : ℤ)) * (d : ℤ) - 2 * (α : ℤ) * (M : ℤ) * ((b : ℤ) + 1)) +
              (-1 - (b : ℤ))) =
            (((h * d : ℕ) : ℤ) - 1 - ((a * d + b : ℕ) : ℤ)) * (2 * (α : ℤ) * (M : ℤ) + 1) by
          push_cast; ring] at h'
      have hw : Polynomial.C (laurentCyclotomic (2 * d)) ∣
          (polyLaurSubSq (qGenSunPoly α (a * d + b))) ^ M -
            (polyLaurSubSq (qBPoly α a (b : ℤ) d)) ^ M := by
        have hstep := polyLaurSubSq_qGenSunPoly_mod_cyclotomic hα hd2 a hb1 hbd
        rw [laurentSubSq_laurentCyclotomic_of_even heven] at hstep
        exact dvd_trans hstep (sub_dvd_pow_sub_pow _ _ M)
      exact dvd_mul_sub_mul (C_dvd_sub_C (dvd_mul4_sub_mul4 (dvd_eq_sub hsign) h1 h2 h3)) hw
    · intro a ha b hb
      obtain ⟨hb1, hbd⟩ := Finset.mem_Icc.mp hb
      have hb_lt : b < d := by omega
      have hsign : (-1 : ℤ[T;T⁻¹]) ^ (h * d - 1 - (a * d + b)) = -((-1 : ℤ[T;T⁻¹]) ^ b) := by
        obtain ⟨u, hu⟩ := heven
        have hle : (a + 1) * d ≤ h * d := Nat.mul_le_mul_right d ha
        rw [add_mul, one_mul] at hle
        have hpos : 1 ≤ (h - a) * u := Nat.mul_pos (by omega) (by omega)
        refine neg_one_pow_eq_neg_of_odd_add ⟨(h - a) * u - 1, ?_⟩
        have hsub : (h - a) * d = h * d - a * d := Nat.sub_mul h a d
        have hd_eq : (h - a) * d = 2 * ((h - a) * u) := by
          rw [show d = 2 * u by omega, ← mul_assoc, mul_comm (h - a) 2, mul_assoc]
        omega
      have h1 := dvd_trans
        (laurentCyclotomic_two_mul_dvd_subSq_sub_of_even heven
          (laurentCyclotomic_dvd_qInt_mul_succ_reflect hd1 ha hb_lt))
        (sub_dvd_pow_sub_pow _ _ r)
      have h2 : laurentCyclotomic (2 * d) ∣
          laurentQInt (2 * ((h * d - 1 - (a * d + b) : ℕ) : ℤ) + 1) -
            laurentQInt (-2 * (b : ℤ) - 1) := by
        rw [cast_reflect_index ha hb_lt]
        have h' := laurentCyclotomic_dvd_laurentQInt_add_mul (d := 2 * d) (by omega)
          ((h : ℤ) - (a : ℤ)) (-2 * (b : ℤ) - 1)
        rwa [show ((h : ℤ) - (a : ℤ)) * ((2 * d : ℕ) : ℤ) + (-2 * (b : ℤ) - 1) =
            2 * (((h : ℤ) - (a : ℤ)) * (d : ℤ) - (b : ℤ) - 1) + 1 by push_cast; ring] at h'
      have h3 : laurentCyclotomic (2 * d) ∣
          LaurentPolynomial.T
              ((((h * d : ℕ) : ℤ) - 1 - ((h * d - 1 - (a * d + b) : ℕ) : ℤ)) *
                (2 * (α : ℤ) * (M : ℤ) + 1)) -
            LaurentPolynomial.T
              ((a : ℤ) * (d : ℤ) + (b : ℤ) * (2 * (α : ℤ) * (M : ℤ) + 1)) := by
        rw [cast_reflect_index ha hb_lt]
        have h' := laurentCyclotomic_dvd_T_add_mul (2 * d)
          ((a : ℤ) * (α : ℤ) * (M : ℤ))
          ((a : ℤ) * (d : ℤ) + (b : ℤ) * (2 * (α : ℤ) * (M : ℤ) + 1))
        rwa [show (a : ℤ) * (α : ℤ) * (M : ℤ) * ((2 * d : ℕ) : ℤ) +
            ((a : ℤ) * (d : ℤ) + (b : ℤ) * (2 * (α : ℤ) * (M : ℤ) + 1)) =
            (((h * d : ℕ) : ℤ) - 1 - (((h : ℤ) - (a : ℤ)) * (d : ℤ) - (b : ℤ) - 1)) *
              (2 * (α : ℤ) * (M : ℤ) + 1) by push_cast; ring] at h'
      have hw : Polynomial.C (laurentCyclotomic (2 * d)) ∣
          (polyLaurSubSq (qGenSunPoly α (h * d - 1 - (a * d + b)))) ^ M -
            Polynomial.C (LaurentPolynomial.T (-(2 * (α : ℤ) * (M : ℤ) * (2 * (b : ℤ) + 1)))) *
              (polyLaurSubSq (qBPoly α (h - 1 - a) (b : ℤ) d)) ^ M := by
        rw [reflect_index_eq ha hb_lt]
        have hstep := polyLaurSubSq_qGenSunPoly_reflect_mod_cyclotomic hα hd2 (h - 1 - a) hb1 hbd
        rw [laurentSubSq_laurentCyclotomic_of_even heven] at hstep
        have hpow := dvd_trans hstep (sub_dvd_pow_sub_pow _ _ M)
        rwa [mul_pow, ← Polynomial.C_pow, LaurentPolynomial.T_pow,
          show (M : ℤ) * -((2 * (α : ℤ)) * (2 * (b : ℤ) + 1)) =
            -(2 * (α : ℤ) * (M : ℤ) * (2 * (b : ℤ) + 1)) by ring] at hpow
      have hcomb1 := dvd_mul_sub_mul
        (C_dvd_sub_C (dvd_mul4_sub_mul4 (dvd_eq_sub hsign) h1 h2 h3)) hw
      let E : ℤ :=
        (((h : ℤ) - ((h - 1 - a : ℕ) : ℤ)) * (d : ℤ) - 2 * (α : ℤ) * (M : ℤ) * ((b : ℤ) + 1)) +
          (b : ℤ)
      have hE_sub :
          ((a : ℤ) * (d : ℤ) + (b : ℤ) * (2 * (α : ℤ) * (M : ℤ) + 1)) +
            -(2 * (α : ℤ) * (M : ℤ) * (2 * (b : ℤ) + 1)) = E - (d : ℤ) := by
        dsimp only [E]
        have hcast : ((h - 1 - a : ℕ) : ℤ) = (h : ℤ) - 1 - (a : ℤ) := by omega
        rw [hcast]; ring
      have hcomb2 : Polynomial.C (laurentCyclotomic (2 * d)) ∣
          Polynomial.C
              (-((-1 : ℤ[T;T⁻¹]) ^ b) *
                laurentSubSq (laurentQInt ((b : ℤ) * ((b : ℤ) + 1))) ^ r *
                laurentQInt (-2 * (b : ℤ) - 1) *
                LaurentPolynomial.T
                  ((a : ℤ) * (d : ℤ) + (b : ℤ) * (2 * (α : ℤ) * (M : ℤ) + 1))) *
            (Polynomial.C (LaurentPolynomial.T (-(2 * (α : ℤ) * (M : ℤ) * (2 * (b : ℤ) + 1)))) *
              (polyLaurSubSq (qBPoly α (h - 1 - a) (b : ℤ) d)) ^ M) -
            G' (h - 1 - a) b := by
        dsimp only [G']
        rw [← mul_assoc, ← map_mul, mul_assoc _ (LaurentPolynomial.T _),
          ← LaurentPolynomial.T_add, hE_sub, ← sub_mul, ← map_sub]
        refine dvd_mul_of_dvd_left (map_dvd Polynomial.C ?_) _
        have hfac :
            -((-1 : ℤ[T;T⁻¹]) ^ b) * laurentSubSq (laurentQInt ((b : ℤ) * ((b : ℤ) + 1))) ^ r *
                laurentQInt (-2 * (b : ℤ) - 1) * LaurentPolynomial.T (E - (d : ℤ)) -
              (-1 : ℤ[T;T⁻¹]) ^ b * laurentSubSq (laurentQInt ((b : ℤ) * ((b : ℤ) + 1))) ^ r *
                laurentQInt (-2 * (b : ℤ) - 1) * LaurentPolynomial.T E =
            (-1 : ℤ[T;T⁻¹]) ^ b * laurentSubSq (laurentQInt ((b : ℤ) * ((b : ℤ) + 1))) ^ r *
              laurentQInt (-2 * (b : ℤ) - 1) *
              (-LaurentPolynomial.T (E - (d : ℤ)) - LaurentPolynomial.T E) := by ring
        rw [hfac]
        exact dvd_mul_of_dvd_right (laurentCyclotomic_two_mul_dvd_neg_T_sub (by omega) heven E) _
      have htot := dvd_add hcomb1 hcomb2
      rwa [sub_add_sub_cancel] at htot
    · intro a b
      dsimp only [G, G']
      rw [← add_mul, ← map_add, odd_symm_cancel_mul, map_zero, zero_mul]

/-- For positive integers $\alpha, m, n, r$, the mixed cyclotomic product
$\prod_{d \mid n,\, d > 1\text{ odd}} \Phi_d(q) \cdot
\prod_{d \mid n,\, d > 1\text{ even}} \Phi_d(q^2)$ divides
$\sum_{k=0}^{n-1} (-1)^k [k(k+1)]_{q^2}^r [2k+1]_q q^{(n-1-k)(2\alpha m+1)}
w_k^{(\alpha)}(x; q^2)^m$ in $(\mathbb{Z}[T, T^{-1}])[X]$. -/
theorem qCongruence_alt_single_mod_cyclotomic_prod {α m n r : ℕ}
    (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Polynomial.C
      ((∏ d ∈ (n.divisors.erase 1).filter Odd, laurentCyclotomic d) *
        (∏ d ∈ (n.divisors.erase 1).filter Even, laurentSubSq (laurentCyclotomic d))) ∣
      ∑ k ∈ Finset.range n,
        Polynomial.C
          ((-1 : ℤ[T;T⁻¹]) ^ k *
            laurentSubSq (laurentQInt ((k : ℤ) * ((k : ℤ) + 1))) ^ r *
            laurentQInt (2 * (k : ℤ) + 1) *
            LaurentPolynomial.T
              (((n : ℤ) - 1 - (k : ℤ)) * (2 * (α : ℤ) * (m : ℤ) + 1))) *
          (polyLaurSubSq (qGenSunPoly α k)) ^ m :=
  C_odd_even_cyclotomic_prod_dvd_of_forall_dvd hn
    (fun _ hd hd1 hodd ↦ qCongruence_alt_single_mod_cyclotomic_odd hα hm hn hr hd hd1 hodd)
    (fun _ hd hd1 heven ↦ qCongruence_alt_single_mod_cyclotomic_even hα hm hn hr hd hd1 heven)

/-! ### $q = 1$ specializations and three-consecutive arithmetic -/

private lemma C_dvd_iff_forall_dvd_coeff_int (d : ℤ) (P : ℤ[X]) :
    Polynomial.C d ∣ P ↔ ∀ i : ℕ, d ∣ P.coeff i := by
  classical
  refine ⟨fun ⟨Q, hQ⟩ i ↦ ?_, fun h ↦ ?_⟩
  · rw [hQ, Polynomial.coeff_C_mul]
    exact dvd_mul_right d (Q.coeff i)
  · choose q hq using h
    refine ⟨∑ i ∈ P.support, Polynomial.C (q i) * Polynomial.X ^ i, ?_⟩
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← map_mul, ← hq i]

private lemma C_natCast_lcm_dvd {a b : ℕ} {P : ℤ[X]}
    (ha : Polynomial.C (a : ℤ) ∣ P) (hb : Polynomial.C (b : ℤ) ∣ P) :
    Polynomial.C ((Nat.lcm a b : ℕ) : ℤ) ∣ P := by
  rw [C_dvd_iff_forall_dvd_coeff_int] at ha hb ⊢
  intro i
  exact Int.natCast_dvd.mpr
    (Nat.lcm_dvd (Int.natCast_dvd.mp (ha i)) (Int.natCast_dvd.mp (hb i)))

/-- Specialization at $q = 1$: for positive integers $\alpha, m, n, r$ and
$\varepsilon \in \{1, -1\}$, $n$ divides
$\sum_{k=1}^{n-1} \varepsilon^k k^r (k + 1)^r (2k + 1) w_k^{(\alpha)}(x)^m$ in $\mathbb{Z}[X]$. -/
theorem single_sum_dvd_pred {α m n r : ℕ} {ε : ℤ}
    (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) (hε : ε = 1 ∨ ε = -1) :
    Polynomial.C (n : ℤ) ∣
      ∑ k ∈ Finset.Icc 1 (n - 1),
        Polynomial.C
          (ε ^ k * (k : ℤ) ^ r * ((k : ℤ) + 1) ^ r * (2 * (k : ℤ) + 1)) *
          (genSunPoly α k) ^ m := by
  rcases hε with rfl | rfl
  · have hq := map_dvd polyLaurEvalOne (qCongruence_single_mod_qInt hα hm hn hr)
    rw [polyLaurEvalOne_C, laurentEval_one_laurentQInt, map_sum] at hq
    have hsum :
        (∑ k ∈ Finset.range n,
          polyLaurEvalOne
            (Polynomial.C
              (laurentQInt ((k : ℤ) * ((k : ℤ) + 1)) ^ r *
                laurentQInt (2 * (k : ℤ) + 1) *
                LaurentPolynomial.T (((n : ℤ) - 1 - (k : ℤ)) * ((α : ℤ) * (m : ℤ) + 1))) *
              (qGenSunPoly α k) ^ m)) =
        ∑ k ∈ Finset.Icc 1 (n - 1),
          Polynomial.C
            ((1 : ℤ) ^ k * (k : ℤ) ^ r * ((k : ℤ) + 1) ^ r * (2 * (k : ℤ) + 1)) *
            (genSunPoly α k) ^ m := by
      rw [← sum_range_eq_sum_Icc_one_pred hn (by simp [zero_pow (by omega : r ≠ 0)])]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, polyLaurEvalOne_C, map_pow, polyLaurEvalOne_qGenSunPoly]
      congr 1; congr 1
      simp only [map_mul, map_pow, laurentEval_one_laurentQInt, TauCeti.laurentEval_T, one_zpow,
        Units.val_one, mul_one, mul_pow, one_pow, one_mul]
    rwa [hsum] at hq
  · have hq := map_dvd polyLaurEvalOne
      (qCongruence_alt_single_mod_cyclotomic_prod hα hm hn hr)
    rw [polyLaurEvalOne_C, laurentEval_one_odd_even_cyclotomic_prod hn, map_sum] at hq
    have hsum :
        (∑ k ∈ Finset.range n,
          polyLaurEvalOne
            (Polynomial.C
              ((-1 : ℤ[T;T⁻¹]) ^ k *
                laurentSubSq (laurentQInt ((k : ℤ) * ((k : ℤ) + 1))) ^ r *
                laurentQInt (2 * (k : ℤ) + 1) *
                LaurentPolynomial.T
                  (((n : ℤ) - 1 - (k : ℤ)) * (2 * (α : ℤ) * (m : ℤ) + 1))) *
              (polyLaurSubSq (qGenSunPoly α k)) ^ m)) =
        ∑ k ∈ Finset.Icc 1 (n - 1),
          Polynomial.C
            ((-1 : ℤ) ^ k * (k : ℤ) ^ r * ((k : ℤ) + 1) ^ r * (2 * (k : ℤ) + 1)) *
            (genSunPoly α k) ^ m := by
      rw [← sum_range_eq_sum_Icc_one_pred hn (by simp [zero_pow (by omega : r ≠ 0)])]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, polyLaurEvalOne_C, map_pow, polyLaurEvalOne_polyLaurSubSq_qGenSunPoly]
      congr 1; congr 1
      simp only [map_mul, map_pow, map_neg, map_one, laurentEval_one_laurentSubSq,
        laurentEval_one_laurentQInt, TauCeti.laurentEval_T, one_zpow, Units.val_one, mul_one,
        mul_pow]
      ring
    rwa [hsum] at hq

/-- For positive integers $\alpha, m, n, r$, $\varepsilon \in \{1, -1\}$, and $i \in \{0, 1, 2\}$,
$n + i$ divides $\sum_{k=1}^{n} \varepsilon^k k^r (k + 1)^r (2k + 1) w_k^{(\alpha)}(x)^m$ in
$\mathbb{Z}[X]$. -/
theorem single_sum_dvd_add {α m n r i : ℕ} {ε : ℤ}
    (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) (hε : ε = 1 ∨ ε = -1)
    (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    Polynomial.C ((n + i : ℕ) : ℤ) ∣
      ∑ k ∈ Finset.Icc 1 n,
        Polynomial.C
          (ε ^ k * (k : ℤ) ^ r * ((k : ℤ) + 1) ^ r * (2 * (k : ℤ) + 1)) *
          (genSunPoly α k) ^ m := by
  let term : ℕ → ℤ[X] := fun k ↦
    Polynomial.C
      (ε ^ k * (k : ℤ) ^ r * ((k : ℤ) + 1) ^ r * (2 * (k : ℤ) + 1)) *
      (genSunPoly α k) ^ m
  change Polynomial.C ((n + i : ℕ) : ℤ) ∣ ∑ k ∈ Finset.Icc 1 n, term k
  rcases hi with rfl | rfl | rfl
  · rw [add_zero]
    have hsplit :
        ∑ k ∈ Finset.Icc 1 n, term k = (∑ k ∈ Finset.Icc 1 (n - 1), term k) + term n := by
      have hsucc : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      conv_lhs => rw [hsucc]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ (n - 1) + 1), ← hsucc]
    rw [hsplit]
    refine dvd_add (single_sum_dvd_pred hα hm hn hr hε) ?_
    have hnr : (n : ℤ) ∣ (n : ℤ) ^ r := dvd_pow_self (n : ℤ) (by omega : r ≠ 0)
    exact dvd_mul_of_dvd_left
      (map_dvd Polynomial.C
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hnr _) _) _)) _
  · have h := single_sum_dvd_pred hα hm (by omega : 1 ≤ n + 1) hr hε
    rwa [Nat.add_sub_cancel] at h
  · have h := single_sum_dvd_pred hα hm (by omega : 1 ≤ n + 2) hr hε
    rw [show n + 2 - 1 = n + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)] at h
    have hlast : Polynomial.C ((n + 2 : ℕ) : ℤ) ∣ term (n + 1) := by
      have hnr : ((n + 2 : ℕ) : ℤ) ∣ (((n + 1 : ℕ) : ℤ) + 1) ^ r := by
        rw [show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by push_cast; ring]
        exact dvd_pow_self _ (by omega : r ≠ 0)
      exact dvd_mul_of_dvd_left
        (map_dvd Polynomial.C (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hnr _) _)) _
    have hdiff := dvd_sub h hlast
    rwa [add_sub_cancel_right] at hdiff

/-- $\gcd(2, n)$ divides $n(n + 1)(n + 2)$ for every $n \in \mathbb{N}$. -/
theorem gcd_two_dvd_three_consecutive (n : ℕ) :
    Nat.gcd 2 n ∣ n * (n + 1) * (n + 2) :=
  (Nat.gcd_dvd_right 2 n).trans (dvd_mul_of_dvd_left (dvd_mul_right n (n + 1)) (n + 2))

/-- For every $n \in \mathbb{N}$, $\mathrm{lcm}(n, n + 1, n + 2) =
n(n + 1)(n + 2) / \gcd(2, n)$. -/
theorem lcm_three_consecutive (n : ℕ) :
    Nat.lcm (Nat.lcm n (n + 1)) (n + 2) = n * (n + 1) * (n + 2) / Nat.gcd 2 n := by
  have hcop1 : Nat.Coprime n (n + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  have hcop2 : Nat.Coprime (n + 1) (n + 2) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (n + 1))
  rw [hcop1.lcm_eq_mul]
  have hgcd : Nat.gcd (n * (n + 1)) (n + 2) = Nat.gcd 2 n := by
    rw [hcop2.gcd_mul_right_cancel n, Nat.gcd_self_add_right, Nat.gcd_comm]
  have hmul := Nat.gcd_mul_lcm (n * (n + 1)) (n + 2)
  rw [hgcd] at hmul
  have hpos : 0 < Nat.gcd 2 n := Nat.gcd_pos_of_pos_left n (by omega)
  exact Nat.eq_div_of_mul_eq_right hpos.ne' hmul

private lemma exists_map_eq_C_gcd_div_three_consecutive {n : ℕ} (hn : 1 ≤ n) {S : ℤ[X]}
    (hdvd : Polynomial.C ((n * (n + 1) * (n + 2) / Nat.gcd 2 n : ℕ) : ℤ) ∣ S) :
    ∃ P : ℤ[X],
      P.map (Int.castRingHom ℚ) =
        Polynomial.C ((Nat.gcd 2 n : ℚ) / ((n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2))) *
          (S.map (Int.castRingHom ℚ)) := by
  obtain ⟨P, hP⟩ := hdvd
  refine ⟨P, ?_⟩
  have hmul_nat :
      (n * (n + 1) * (n + 2) / Nat.gcd 2 n) * Nat.gcd 2 n = n * (n + 1) * (n + 2) :=
    Nat.div_mul_cancel (gcd_two_dvd_three_consecutive n)
  have hmul_rat :
      ((n * (n + 1) * (n + 2) / Nat.gcd 2 n : ℕ) : ℚ) * (Nat.gcd 2 n : ℚ) =
        (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) := by
    exact_mod_cast hmul_nat
  have hden_ne : (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) ≠ 0 := by positivity
  have hcoeff :
      ((Nat.gcd 2 n : ℚ) / ((n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2))) *
        ((n * (n + 1) * (n + 2) / Nat.gcd 2 n : ℕ) : ℚ) = 1 := by
    rw [div_mul_eq_mul_div, mul_comm, hmul_rat, div_self hden_ne]
  have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) hP
  rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast, Int.cast_natCast] at hmap
  rw [hmap, ← mul_assoc, ← Polynomial.C_mul, hcoeff, map_one, one_mul]

private lemma single_sum_dvd_three_consecutive {α m n r : ℕ} {ε : ℤ}
    (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) (hε : ε = 1 ∨ ε = -1) :
    Polynomial.C ((n * (n + 1) * (n + 2) / Nat.gcd 2 n : ℕ) : ℤ) ∣
      ∑ k ∈ Finset.Icc 1 n,
        Polynomial.C
          (ε ^ k * (k : ℤ) ^ r * ((k : ℤ) + 1) ^ r * (2 * (k : ℤ) + 1)) *
          (genSunPoly α k) ^ m := by
  have h0 := single_sum_dvd_add hα hm hn hr hε (Or.inl rfl)
  have h1 := single_sum_dvd_add hα hm hn hr hε (Or.inr (Or.inl rfl))
  have h2 := single_sum_dvd_add hα hm hn hr hε (Or.inr (Or.inr rfl))
  rw [add_zero] at h0
  have hlcm := C_natCast_lcm_dvd (C_natCast_lcm_dvd h0 h1) h2
  rwa [lcm_three_consecutive] at hlcm

/-! ### Generalized Sun-polynomial $q = 1$ integrality theorems -/

/-- Exact $\mathbb{Z}[X]$ divisibility for the non-alternating sum: for positive integers
$\alpha, m, n, r$, $n(n + 1)(n + 2) / \gcd(2, n)$ divides
$\sum_{k=1}^{n} k^r (k + 1)^r (2k + 1) w_k^{(\alpha)}(x)^m$ in $\mathbb{Z}[X]$. -/
theorem genSunPoly_single_sum_dvd {α m n r : ℕ}
    (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Polynomial.C ((n * (n + 1) * (n + 2) / Nat.gcd 2 n : ℕ) : ℤ) ∣
      ∑ k ∈ Finset.Icc 1 n,
        Polynomial.C ((k : ℤ) ^ r * ((k : ℤ) + 1) ^ r * (2 * (k : ℤ) + 1)) *
          (genSunPoly α k) ^ m := by
  have h := single_sum_dvd_three_consecutive hα hm hn hr (ε := 1) (Or.inl rfl)
  simpa only [one_pow, one_mul] using h

/-- Rational-polynomial integrality for the non-alternating sum: for positive integers
$\alpha, m, n, r$,
$\frac{\gcd(2, n)}{n(n + 1)(n + 2)} \sum_{k=1}^{n} k^r (k + 1)^r (2k + 1) w_k^{(\alpha)}(x)^m \in
\mathbb{Z}[x]$. -/
theorem genSunPoly_single_sum_int {α m n r : ℕ}
    (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∃ P : ℤ[X],
      P.map (Int.castRingHom ℚ) =
        Polynomial.C ((Nat.gcd 2 n : ℚ) / ((n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2))) *
          ((∑ k ∈ Finset.Icc 1 n,
            Polynomial.C ((k : ℤ) ^ r * ((k : ℤ) + 1) ^ r * (2 * (k : ℤ) + 1)) *
              (genSunPoly α k) ^ m).map (Int.castRingHom ℚ)) :=
  exists_map_eq_C_gcd_div_three_consecutive hn (genSunPoly_single_sum_dvd hα hm hn hr)

/-- Exact $\mathbb{Z}[X]$ divisibility for the alternating sum: for positive integers
$\alpha, m, n, r$, $n(n + 1)(n + 2) / \gcd(2, n)$ divides
$\sum_{k=1}^{n} (-1)^k k^r (k + 1)^r (2k + 1) w_k^{(\alpha)}(x)^m$ in $\mathbb{Z}[X]$. -/
theorem genSunPoly_alt_single_sum_dvd {α m n r : ℕ}
    (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Polynomial.C ((n * (n + 1) * (n + 2) / Nat.gcd 2 n : ℕ) : ℤ) ∣
      ∑ k ∈ Finset.Icc 1 n,
        Polynomial.C ((-1 : ℤ) ^ k * (k : ℤ) ^ r * ((k : ℤ) + 1) ^ r * (2 * (k : ℤ) + 1)) *
          (genSunPoly α k) ^ m :=
  single_sum_dvd_three_consecutive hα hm hn hr (ε := -1) (Or.inr rfl)

/-- Rational-polynomial integrality for the alternating sum: for positive integers
$\alpha, m, n, r$,
$\frac{\gcd(2, n)}{n(n + 1)(n + 2)} \sum_{k=1}^{n} (-1)^k k^r (k + 1)^r (2k + 1)
w_k^{(\alpha)}(x)^m \in \mathbb{Z}[x]$. -/
theorem genSunPoly_alt_single_sum_int {α m n r : ℕ}
    (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∃ P : ℤ[X],
      P.map (Int.castRingHom ℚ) =
        Polynomial.C ((Nat.gcd 2 n : ℚ) / ((n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2))) *
          ((∑ k ∈ Finset.Icc 1 n,
            Polynomial.C ((-1 : ℤ) ^ k * (k : ℤ) ^ r * ((k : ℤ) + 1) ^ r * (2 * (k : ℤ) + 1)) *
              (genSunPoly α k) ^ m).map (Int.castRingHom ℚ)) :=
  exists_map_eq_C_gcd_div_three_consecutive hn (genSunPoly_alt_single_sum_dvd hα hm hn hr)

/-! ### Corollaries for Sun's conjecture -/

private lemma gcd_two_eq_one_of_odd {n : ℕ} (hodd : Odd n) : Nat.gcd 2 n = 1 := by
  have hndvd : ¬ 2 ∣ n := by
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact hodd
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd).gcd_eq_one

/-- Exact $\mathbb{Z}[X]$ divisibility form of the first non-alternating part of Sun's conjecture:
for all positive integers $\alpha, m, n$, $n(n + 1)(n + 2) / \gcd(2, n)$ divides
$\sum_{k=1}^{n} k(k + 1)(2k + 1) w_k^{(\alpha)}(x)^m$ in $\mathbb{Z}[X]$. -/
theorem sun_conj_5_2_eq1_dvd {α m n : ℕ} (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Polynomial.C ((n * (n + 1) * (n + 2) / Nat.gcd 2 n : ℕ) : ℤ) ∣
      ∑ k ∈ Finset.Icc 1 n,
        Polynomial.C ((k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1)) *
          (genSunPoly α k) ^ m := by
  simpa only [pow_one] using genSunPoly_single_sum_dvd hα hm hn (r := 1) le_rfl

/-- First non-alternating part of Sun's conjecture: for all positive integers $\alpha, m, n$,
$\frac{\gcd(2, n)}{n(n + 1)(n + 2)} \sum_{k=1}^{n} k(k + 1)(2k + 1) w_k^{(\alpha)}(x)^m \in
\mathbb{Z}[x]$. -/
theorem sun_conj_5_2_eq1 {α m n : ℕ} (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ P : ℤ[X],
      P.map (Int.castRingHom ℚ) =
        Polynomial.C ((Nat.gcd 2 n : ℚ) / ((n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2))) *
          ((∑ k ∈ Finset.Icc 1 n,
            Polynomial.C ((k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1)) *
              (genSunPoly α k) ^ m).map (Int.castRingHom ℚ)) :=
  exists_map_eq_C_gcd_div_three_consecutive hn (sun_conj_5_2_eq1_dvd hα hm hn)

/-- Exact $\mathbb{Z}[X]$ divisibility form of the alternating Sun-polynomial conjecture for odd
$n$: for positive integers $m, n$ with $n$ odd, $n(n + 1)(n + 2)$ divides
$\sum_{k=1}^{n} (-1)^k k(k + 1)(2k + 1) w_k(x)^m$ in $\mathbb{Z}[X]$. -/
theorem sun_conj_5_2_eq2_dvd_of_odd {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hodd : Odd n) :
    Polynomial.C ((n * (n + 1) * (n + 2) : ℕ) : ℤ) ∣
      ∑ k ∈ Finset.Icc 1 n,
        Polynomial.C ((-1 : ℤ) ^ k * (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1)) *
          (sunPoly k) ^ m := by
  have h := genSunPoly_alt_single_sum_dvd (α := 1) le_rfl hm hn (r := 1) le_rfl
  rw [gcd_two_eq_one_of_odd hodd, Nat.div_one] at h
  simpa only [pow_one, genSunPoly_one_left] using h

/-- Alternating Sun-polynomial part of Sun's conjecture for odd $n$: for positive integers $m, n$
with $n$ odd,
$\frac{\gcd(2, m - 1, n)}{n(n + 1)(n + 2)} \sum_{k=1}^{n} (-1)^k k(k + 1)(2k + 1) w_k(x)^m \in
\mathbb{Z}[x]$. -/
theorem sun_conj_5_2_eq2_of_odd {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hodd : Odd n) :
    ∃ P : ℤ[X],
      P.map (Int.castRingHom ℚ) =
        Polynomial.C
            ((Nat.gcd (Nat.gcd 2 (m - 1)) n : ℚ) /
              ((n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2))) *
          ((∑ k ∈ Finset.Icc 1 n,
            Polynomial.C ((-1 : ℤ) ^ k * (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1)) *
              (sunPoly k) ^ m).map (Int.castRingHom ℚ)) := by
  have hgcd2 : Nat.gcd 2 n = 1 := gcd_two_eq_one_of_odd hodd
  have hgcd3 : Nat.gcd (Nat.gcd 2 (m - 1)) n = Nat.gcd 2 n := by
    have hdvd : Nat.gcd (Nat.gcd 2 (m - 1)) n ∣ Nat.gcd 2 n :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left 2 (m - 1)))
        (Nat.gcd_dvd_right _ _)
    rw [hgcd2] at hdvd
    rw [Nat.dvd_one.mp hdvd, hgcd2]
  rw [hgcd3]
  have h := genSunPoly_alt_single_sum_int (α := 1) le_rfl hm hn (r := 1) le_rfl
  simpa only [pow_one, genSunPoly_one_left] using h

/-- Exact $\mathbb{Z}[X]$ divisibility form of the alternating generalized Sun-polynomial
conjecture for $\alpha > 1$ and odd $n$: $n(n + 1)(n + 2)$ divides
$\sum_{k=1}^{n} (-1)^k k(k + 1)(2k + 1) w_k^{(\alpha)}(x)^m$ in $\mathbb{Z}[X]$. -/
theorem sun_conj_5_2_eq3_dvd_of_odd {α m n : ℕ}
    (hα : 1 < α) (hm : 1 ≤ m) (hn : 1 ≤ n) (hodd : Odd n) :
    Polynomial.C ((n * (n + 1) * (n + 2) : ℕ) : ℤ) ∣
      ∑ k ∈ Finset.Icc 1 n,
        Polynomial.C ((-1 : ℤ) ^ k * (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1)) *
          (genSunPoly α k) ^ m := by
  have h := genSunPoly_alt_single_sum_dvd (by omega : 1 ≤ α) hm hn (r := 1) le_rfl
  rw [gcd_two_eq_one_of_odd hodd, Nat.div_one] at h
  simpa only [pow_one] using h

/-- Alternating generalized Sun-polynomial part of Sun's conjecture for $\alpha > 1$ and odd $n$:
$\frac{1}{n(n + 1)(n + 2)} \sum_{k=1}^{n} (-1)^k k(k + 1)(2k + 1) w_k^{(\alpha)}(x)^m \in
\mathbb{Z}[x]$. -/
theorem sun_conj_5_2_eq3_of_odd {α m n : ℕ}
    (hα : 1 < α) (hm : 1 ≤ m) (hn : 1 ≤ n) (hodd : Odd n) :
    ∃ P : ℤ[X],
      P.map (Int.castRingHom ℚ) =
        Polynomial.C ((1 : ℚ) / ((n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2))) *
          ((∑ k ∈ Finset.Icc 1 n,
            Polynomial.C ((-1 : ℤ) ^ k * (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1)) *
              (genSunPoly α k) ^ m).map (Int.castRingHom ℚ)) := by
  have h := genSunPoly_alt_single_sum_int (by omega : 1 ≤ α) hm hn (r := 1) le_rfl
  rw [gcd_two_eq_one_of_odd hodd, Nat.cast_one] at h
  simpa only [pow_one] using h

end Papers.arxiv_2507_04653
