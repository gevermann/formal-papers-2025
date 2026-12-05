module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen Cung, Son Duong Hong, "On the
   largest prime divisor of polynomial and related problem", arXiv:2503.07793,
   https://arxiv.org/abs/2503.07793. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevKinds
public import Papers.arxiv_2503_07793.Defs
public import Papers.arxiv_2503_07793.Preliminaries

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_07793.DivisibilityLemmas
import Papers.arxiv_2503_07793.PellDivisibility

/-!
# Chebyshev Polynomials of All Four Kinds in $\mathcal{P}$

Formalization of Section 3.5 of Cung and Duong Hong (`arXiv:2503.07793v1`) under standard Lean
axioms:
- **Theorem 3.8**: `chebyshevT_inFactorialSet`, `chebyshevT_nat_inFactorialSet`,
  `chebyshevT_maxPrimeFac_lt_rpow`, `chebyshevT_nat_maxPrimeFac_lt_rpow`.
- **Theorem 3.9**: `prod_chebyshevT_inFactorialSet`, `prod_chebyshevT_maxPrimeFac_lt_rpow`.
- **Chebyshev polynomials of kinds 2, 3, 4**: `chebyshevU_eq_prod_invCyclotomicPoly`,
  `chebyshevV_eq_prod_invCyclotomicPoly`, `chebyshevW_eq_prod_invCyclotomicPoly`,
  `chebyshevU_comp_chebyshevT`, `chebyshevV_comp_chebyshevT`, `chebyshevW_comp_chebyshevT`,
  `chebyshevU_comp_T_eq_prod_invCyclotomicPoly`, `chebyshevV_comp_T_eq_prod_invCyclotomicPoly`,
  `chebyshevW_comp_T_eq_prod_invCyclotomicPoly`, and `chebyshev{U,V,W}_{inFactorialSet,
  maxPrimeFac_lt_rpow}`.

## Source correspondence

- `main.tex`, Section 3.5 (lines 304–346).

## Formalization notes

- In `main.tex` (line 335, proof of Theorem 3.9), the displayed
  product writes $\psi_{4d}(m)$ instead of $\psi_{4d}(2m)$ (missing factor of $2$; compare
  lines 314 and 341).
- The factorization proofs in Section 3.5 assume positive indices ($m \ge 1$ and $m_i \ge 1$);
  for $m = 0$, $T_0(x) = 1$ trivially satisfies $1 \in \mathcal{P}$ and
  $P^+(|T_0(n)|) = 1 < n^\varepsilon$ ($n \ge 2$), handled explicitly in all statements.
-/

open scoped BigOperators Polynomial
open Polynomial Finset

namespace Papers.arxiv_2503_07793

/-! ### 1. Complex Evaluations at `(z + z⁻¹) / 2` -/

private lemma inj_half_add_inv :
    Function.Injective (fun k : ℕ ↦ (((k + 2 : ℕ) : ℂ) + ((k + 2 : ℕ) : ℂ)⁻¹) / 2) := by
  intro a b hab
  have hsum : ((a + 2 : ℕ) : ℂ) + ((a + 2 : ℕ) : ℂ)⁻¹ =
      ((b + 2 : ℕ) : ℂ) + ((b + 2 : ℕ) : ℂ)⁻¹ := by linear_combination 2 * hab
  have ha0 : ((a + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hb0 : ((b + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hre := congr_arg Complex.re hsum
  simp only [Complex.add_re, Complex.natCast_re, Complex.inv_re, Complex.normSq_natCast] at hre
  by_contra hne
  have h1 : (((a + 2 : ℕ) : ℝ) * ((b + 2 : ℕ) : ℝ) - 1) *
      (((a + 2 : ℕ) : ℝ) - ((b + 2 : ℕ) : ℝ)) = 0 := by field_simp [ha0, hb0] at hre; linarith
  have ha2 : (2 : ℝ) ≤ ((a + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ a + 2)
  have hb2 : (2 : ℝ) ≤ ((b + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ b + 2)
  rcases mul_eq_zero.mp h1 with h0 | h0
  · nlinarith
  · exact absurd (sub_eq_zero.mp h0) (by exact_mod_cast (by omega : a + 2 ≠ b + 2))

private lemma eq_of_eval_half_add_inv {P Q : ℤ[X]}
    (h : ∀ k : ℕ, (map (Int.castRingHom ℂ) P).eval
        ((((k + 2 : ℕ) : ℂ) + ((k + 2 : ℕ) : ℂ)⁻¹) / 2) =
      (map (Int.castRingHom ℂ) Q).eval
        ((((k + 2 : ℕ) : ℂ) + ((k + 2 : ℕ) : ℂ)⁻¹) / 2)) : P = Q := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective inj_half_add_inv).mono ?_
  rintro _ ⟨k, rfl⟩
  exact h k

private lemma natCast_ge_two_props (k : ℕ) :
    ((k + 2 : ℕ) : ℂ) ≠ 0 ∧ ((k + 2 : ℕ) : ℂ) - 1 ≠ 0 ∧ ((k + 2 : ℕ) : ℂ) + 1 ≠ 0 ∧
      ((k + 2 : ℕ) : ℂ) ^ 2 - 1 ≠ 0 ∧
      ∀ {m : ℕ}, 1 ≤ m → ((k + 2 : ℕ) : ℂ) ^ m - 1 ≠ 0 := by
  set z : ℂ := ((k + 2 : ℕ) : ℂ)
  have hzn : (1 : ℝ) < ‖z‖ := by rw [Complex.norm_natCast]; exact_mod_cast (by omega : 1 < k + 2)
  refine ⟨Nat.cast_ne_zero.mpr (by omega), fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun {m} hm h ↦ ?_⟩
  · have : ‖z‖ = 1 := by rw [sub_eq_zero.mp h, norm_one]
    linarith
  · have : ‖z‖ = 1 := by rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_one]
    linarith
  · have : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, sub_eq_zero.mp h, norm_one]
    linarith [one_lt_pow₀ hzn (by omega : 2 ≠ 0)]
  · have : ‖z‖ ^ m = 1 := by rw [← norm_pow, sub_eq_zero.mp h, norm_one]
    linarith [one_lt_pow₀ hzn (by omega : m ≠ 0)]

private lemma twoStep_eval_half_add_inv (F : ℕ → ℤ[X])
    (hrec : ∀ k : ℕ, F (k + 2) = 2 * X * F (k + 1) - F k)
    {z : ℂ} (hz : z ≠ 0) (A C D : ℂ)
    (h0 : A * (map (Int.castRingHom ℂ) (F 0)).eval ((z + z⁻¹) / 2) = C + D)
    (h1 : A * z * (map (Int.castRingHom ℂ) (F 1)).eval ((z + z⁻¹) / 2) = C * z ^ 2 + D)
    (n : ℕ) :
    A * z ^ n * (map (Int.castRingHom ℂ) (F n)).eval ((z + z⁻¹) / 2) = C * z ^ (2 * n) + D := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => simpa using h1
  | more k ih1 ih2 =>
    rw [hrec]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X,
      eval_sub, eval_mul, eval_ofNat, eval_X]
    set f1 := (map (Int.castRingHom ℂ) (F (k + 1))).eval ((z + z⁻¹) / 2)
    set f0 := (map (Int.castRingHom ℂ) (F k)).eval ((z + z⁻¹) / 2)
    have hmul : z ^ (k + 2) * (2 * ((z + z⁻¹) / 2)) = (z ^ 2 + 1) * z ^ (k + 1) := by
      field_simp [hz]; ring
    calc A * z ^ (k + 2) * (2 * ((z + z⁻¹) / 2) * f1 - f0)
      _ = (z ^ 2 + 1) * (A * z ^ (k + 1) * f1) - z ^ 2 * (A * z ^ k * f0) := by
        rw [mul_sub, ← mul_assoc _ _ f1, mul_assoc A, hmul]; ring
      _ = (z ^ 2 + 1) * (C * z ^ (2 * (k + 1)) + D) - z ^ 2 * (C * z ^ (2 * k) + D) := by
        rw [ih2, ih1]
      _ = C * z ^ (2 * (k + 2)) + D := by
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, show 2 * (k + 2) = 2 * k + 4 by ring]; ring

private lemma chebyshevT_eval_half_add_inv (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (map (Int.castRingHom ℂ) (Polynomial.Chebyshev.T ℤ (n : ℤ))).eval ((z + z⁻¹) / 2) =
      (z ^ n + (z ^ n)⁻¹) / 2 := by
  have hmain := twoStep_eval_half_add_inv (fun k : ℕ ↦ Polynomial.Chebyshev.T ℤ (k : ℤ))
    (fun k ↦ by
      rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
        Polynomial.Chebyshev.T_add_two,
        ← show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring])
    hz 2 1 1 (by simp; norm_num) (by simp [Polynomial.Chebyshev.T_one]; field_simp [hz]) n
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero' ℂ) (pow_ne_zero n hz))
  rw [one_mul] at hmain
  rw [hmain]; have hzn : z ^ n ≠ 0 := pow_ne_zero n hz; field_simp [hzn]; rw [← pow_mul]; ring

private lemma chebyshevU_eval_half_add_inv (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (z ^ 2 - 1) * z ^ n *
        (map (Int.castRingHom ℂ) (Polynomial.Chebyshev.U ℤ (n : ℤ))).eval ((z + z⁻¹) / 2) =
      z ^ (2 * n + 2) - 1 := by
  have hmain := twoStep_eval_half_add_inv (fun k : ℕ ↦ Polynomial.Chebyshev.U ℤ (k : ℤ))
    (fun k ↦ by
      rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
        Polynomial.Chebyshev.U_add_two,
        ← show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring])
    hz (z ^ 2 - 1) (z ^ 2) (-1) (by simp; ring)
    (by simp [Polynomial.Chebyshev.U_one]; field_simp [hz]; ring) n
  rw [hmain, show 2 * n + 2 = 2 + 2 * n by ring, pow_add]; ring

private lemma chebyshevV_eval_half_add_inv (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (z + 1) * z ^ n *
        (map (Int.castRingHom ℂ) (Polynomial.Chebyshev.V ℤ n)).eval ((z + z⁻¹) / 2) =
      z ^ (2 * n + 1) + 1 := by
  have hmain := twoStep_eval_half_add_inv (Polynomial.Chebyshev.V ℤ)
    (Polynomial.Chebyshev.V_add_two ℤ) hz (z + 1) z 1 (by simp)
    (by simp [Polynomial.Chebyshev.V_one]; field_simp [hz]; ring) n
  rw [hmain, show 2 * n + 1 = 1 + 2 * n by ring, pow_add, pow_one]

private lemma chebyshevW_eval_half_add_inv (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (z - 1) * z ^ n *
        (map (Int.castRingHom ℂ) (Polynomial.Chebyshev.W ℤ n)).eval ((z + z⁻¹) / 2) =
      z ^ (2 * n + 1) - 1 := by
  have hmain := twoStep_eval_half_add_inv (Polynomial.Chebyshev.W ℤ)
    (Polynomial.Chebyshev.W_add_two ℤ) hz (z - 1) z (-1) (by simp; ring)
    (by simp [Polynomial.Chebyshev.W_one]; field_simp [hz]; ring) n
  rw [hmain, show 2 * n + 1 = 1 + 2 * n by ring, pow_add, pow_one]; ring

/-! ### 2. Factorizations and Composition Laws for `U`, `V`, and `W` -/

private lemma prod_invCyclotomicPoly_comp_eval {S : Finset ℕ} {c n : ℕ}
    (hc3 : ∀ d ∈ S, 3 ≤ c * d) (hdeg : ∑ d ∈ S, (c * d).totient / 2 = n)
    {z : ℂ} (hz : z ≠ 0) (A : ℂ) :
    A * z ^ n * ∏ d ∈ S, (map (Int.castRingHom ℂ) ((invCyclotomicPoly (c * d)).comp (2 * X))).eval
        ((z + z⁻¹) / 2) =
      A * ∏ d ∈ S, (map (Int.castRingHom ℂ) (Polynomial.cyclotomic (c * d) ℤ)).eval z := by
  rw [mul_assoc, mul_comm (z ^ n), ← mul_assoc _ _ (z ^ n), mul_assoc]
  congr 1
  conv_lhs => rw [← hdeg, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d hd ↦ ?_
  rw [Polynomial.map_comp, eval_comp]
  have h2x : (map (Int.castRingHom ℂ) (2 * X : ℤ[X])).eval ((z + z⁻¹) / 2) = z + z⁻¹ := by
    simp only [Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X, eval_mul, eval_ofNat,
      eval_X]
    ring
  rw [h2x]
  exact invCyclotomicPoly_eval_complex (hc3 d hd) hz

private lemma divisors_two_mul_filter_lt_three (n : ℕ) :
    (2 * (n + 1)).divisors.filter (fun d ↦ ¬ 3 ≤ d) = {1, 2} := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨⟨_, _⟩, _⟩ ↦ ?_, ?_⟩
  · have hd0 : d ≠ 0 := by rintro rfl; simp_all
    omega
  · rintro (rfl | rfl)
    · exact ⟨⟨one_dvd _, by omega⟩, by omega⟩
    · exact ⟨⟨dvd_mul_right 2 (n + 1), by omega⟩, by omega⟩

private lemma divisors_odd_filter_lt_three (n : ℕ) :
    (2 * n + 1).divisors.filter (fun d ↦ ¬ 3 ≤ d) = {1} := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
  refine ⟨fun ⟨⟨hd, _⟩, _⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨⟨one_dvd _, by omega⟩, by omega⟩⟩
  by_contra hd1
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have hd2 : d = 2 := by omega
  subst hd2; omega

private lemma odd_divisors_sum_totient_div_two (n : ℕ) :
    ∑ d ∈ (2 * n + 1).divisors.filter (3 ≤ ·), d.totient / 2 = n := by
  have h2sum : 2 * ∑ d ∈ (2 * n + 1).divisors.filter (3 ≤ ·), d.totient / 2 =
      ∑ d ∈ (2 * n + 1).divisors.filter (3 ≤ ·), d.totient := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d hd ↦ Nat.two_mul_div_two_of_even
      (Nat.totient_even (by have := (Finset.mem_filter.mp hd).2; omega))
  have hsplit := (Finset.sum_filter_add_sum_filter_not (2 * n + 1).divisors (3 ≤ ·)
    Nat.totient).symm
  rw [Nat.sum_totient, divisors_odd_filter_lt_three] at hsplit
  simp only [Finset.sum_singleton, Nat.totient_one] at hsplit; omega

private lemma divisors_filter_ge3_split {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (h2 : 2 ∣ B ∨ Odd (A * B)) (f : ℕ → ℤ[X]) :
    (∏ d ∈ (A * B).divisors.filter (3 ≤ ·), f d) =
      (∏ d ∈ (A * B).divisors.filter (fun d ↦ ¬ d ∣ B), f d) *
        (∏ d ∈ B.divisors.filter (3 ≤ ·), f d) := by
  have hsub : ((A * B).divisors.filter (3 ≤ ·)).filter (· ∣ B) = B.divisors.filter (3 ≤ ·) := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun ⟨⟨_, h3⟩, hd⟩ ↦ ⟨⟨hd, hB.ne'⟩, h3⟩,
      fun ⟨⟨hd, _⟩, h3⟩ ↦ ⟨⟨⟨dvd_mul_of_dvd_right hd _, (mul_pos hA hB).ne'⟩, h3⟩, hd⟩⟩
  have hnot : ((A * B).divisors.filter (3 ≤ ·)).filter (fun d ↦ ¬ d ∣ B) =
      (A * B).divisors.filter (fun d ↦ ¬ d ∣ B) := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨fun ⟨⟨hd, _⟩, hnd⟩ ↦ ⟨hd, hnd⟩, fun ⟨⟨hd, hne⟩, hnd⟩ ↦ ?_⟩
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (mul_pos hA hB)
    have hd1 : d ≠ 1 := by rintro rfl; exact hnd (one_dvd _)
    have hd2 : d ≠ 2 := by
      rintro rfl; rcases h2 with h2B | hodd
      · exact hnd h2B
      · exact absurd (Odd.of_dvd_nat hodd hd) (by decide)
    exact ⟨⟨⟨hd, hne⟩, by omega⟩, hnd⟩
  rw [← Finset.prod_filter_not_mul_prod_filter ((A * B).divisors.filter (3 ≤ ·)) (· ∣ B),
    hsub, hnot]

private lemma chebyshevVW_comp_chebyshevT_aux (F : ℕ → ℤ[X]) (s : ℂ)
    (hs : ∀ k : ℕ, ((k + 2 : ℕ) : ℂ) + s ≠ 0)
    (heval : ∀ (n : ℕ) {z : ℂ}, z ≠ 0 →
      (z + s) * z ^ n * (map (Int.castRingHom ℂ) (F n)).eval ((z + z⁻¹) / 2) =
        z ^ (2 * n + 1) + s)
    (m j : ℕ) :
    (F m).comp (Polynomial.Chebyshev.T ℤ ((2 * j + 1 : ℕ) : ℤ)) * F j =
      F (m * (2 * j + 1) + j) := by
  refine eq_of_eval_half_add_inv fun k ↦ ?_
  simp only [Polynomial.map_mul, Polynomial.map_comp, eval_mul, eval_comp]
  set z : ℂ := ((k + 2 : ℕ) : ℂ)
  obtain ⟨hz0, _, _, _, _⟩ := natCast_ge_two_props k
  set w : ℂ := z ^ (2 * j + 1)
  rw [chebyshevT_eval_half_add_inv (2 * j + 1) hz0]
  apply mul_left_cancel₀ (mul_ne_zero (hs k) (pow_ne_zero (m * (2 * j + 1) + j) hz0))
  rw [heval (m * (2 * j + 1) + j) hz0]
  set f1 := (map (Int.castRingHom ℂ) (F m)).eval ((w + w⁻¹) / 2)
  set f2 := (map (Int.castRingHom ℂ) (F j)).eval ((z + z⁻¹) / 2)
  have hexp : z ^ (m * (2 * j + 1) + j) = w ^ m * z ^ j := by
    rw [pow_add, show w ^ m = z ^ (m * (2 * j + 1)) by simp [w, ← pow_mul, mul_comm]]
  calc (z + s) * z ^ (m * (2 * j + 1) + j) * (f1 * f2)
    _ = (w ^ m * f1) * ((z + s) * z ^ j * f2) := by rw [hexp]; ring
    _ = (w + s) * w ^ m * f1 := by rw [heval j hz0]; ring
    _ = w ^ (2 * m + 1) + s := heval m (pow_ne_zero (2 * j + 1) hz0)
    _ = z ^ (2 * (m * (2 * j + 1) + j) + 1) + s := by
        rw [show 2 * (m * (2 * j + 1) + j) + 1 = (2 * j + 1) * (2 * m + 1) by ring, pow_mul]

private lemma eq_prod_invCyclotomicPoly_of_eval {P : ℤ[X]} {m n : ℕ} (hm : 0 < m)
    (hdeg_sum : ∑ d ∈ m.divisors.filter (3 ≤ ·), d.totient / 2 = n)
    (A : ℂ → ℂ) (hA_ne : ∀ k : ℕ, A ((k + 2 : ℕ) : ℂ) ≠ 0)
    (hP : ∀ k : ℕ, A ((k + 2 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) ^ n *
        (map (Int.castRingHom ℂ) P).eval ((((k + 2 : ℕ) : ℂ) + ((k + 2 : ℕ) : ℂ)⁻¹) / 2) =
      ((k + 2 : ℕ) : ℂ) ^ m - 1)
    (hrem : ∀ k : ℕ, ∏ d ∈ m.divisors.filter (fun d ↦ ¬ 3 ≤ d),
        (map (Int.castRingHom ℂ) (Polynomial.cyclotomic d ℤ)).eval ((k + 2 : ℕ) : ℂ) =
      A ((k + 2 : ℕ) : ℂ)) :
    P = ∏ d ∈ m.divisors.filter (3 ≤ ·), (invCyclotomicPoly d).comp (2 * X) := by
  refine eq_of_eval_half_add_inv fun k ↦ ?_
  obtain ⟨hz0, _⟩ := natCast_ge_two_props k
  apply mul_left_cancel₀ (mul_ne_zero (hA_ne k) (pow_ne_zero n hz0))
  rw [hP k, Polynomial.map_prod, eval_prod]
  have hprod := prod_invCyclotomicPoly_comp_eval (S := m.divisors.filter (3 ≤ ·)) (c := 1)
    (fun d hd ↦ by simpa using (Finset.mem_filter.mp hd).2)
    (by simpa [one_mul] using hdeg_sum) hz0 (A ((k + 2 : ℕ) : ℂ))
  simp only [one_mul] at hprod
  rw [hprod]
  have hsplit := Finset.prod_filter_mul_prod_filter_not m.divisors (3 ≤ ·)
    (fun d ↦ (map (Int.castRingHom ℂ) (Polynomial.cyclotomic d ℤ)).eval ((k + 2 : ℕ) : ℂ))
  rw [hrem k, mul_comm] at hsplit
  rw [hsplit, ← eval_prod, ← Polynomial.map_prod, prod_cyclotomic_int_eq_X_pow_sub_one hm]
  simp

public section

/-- Reciprocal-cyclotomic factorization of the Chebyshev polynomial of the second kind:
`U_n(X) = ∏_{d ∣ 2(n+1), 3 ≤ d} ψ_d(2X)` in `ℤ[X]`. -/
theorem chebyshevU_eq_prod_invCyclotomicPoly (n : ℕ) :
    Polynomial.Chebyshev.U ℤ (n : ℤ) =
      ∏ d ∈ (2 * (n + 1)).divisors.filter (3 ≤ ·),
        (invCyclotomicPoly d).comp (2 * X) := by
  refine eq_prod_invCyclotomicPoly_of_eval (by omega) ?_ (fun z ↦ z ^ 2 - 1)
    (fun k ↦ (natCast_ge_two_props k).2.2.2.1)
    (fun k ↦ chebyshevU_eval_half_add_inv n (natCast_ge_two_props k).1) fun k ↦ ?_
  · have h2sum : 2 * ∑ d ∈ (2 * (n + 1)).divisors.filter (3 ≤ ·), d.totient / 2 =
        ∑ d ∈ (2 * (n + 1)).divisors.filter (3 ≤ ·), d.totient := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d hd ↦ Nat.two_mul_div_two_of_even
        (Nat.totient_even (by have := (Finset.mem_filter.mp hd).2; omega))
    have hsplit := (Finset.sum_filter_add_sum_filter_not (2 * (n + 1)).divisors (3 ≤ ·)
      Nat.totient).symm
    rw [Nat.sum_totient, divisors_two_mul_filter_lt_three] at hsplit
    have h12 : ∑ d ∈ ({1, 2} : Finset ℕ), d.totient = 2 := by decide
    rw [h12] at hsplit; omega
  · rw [divisors_two_mul_filter_lt_three, Finset.prod_pair (by omega : (1 : ℕ) ≠ 2)]
    simp only [Polynomial.cyclotomic_one, Polynomial.cyclotomic_two, Polynomial.map_sub,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, eval_sub, eval_add, eval_X,
      eval_one]; ring

/-- Reciprocal-cyclotomic factorization of the Chebyshev polynomial of the fourth kind:
`W_n(X) = ∏_{d ∣ 2n+1, 3 ≤ d} ψ_d(2X)` in `ℤ[X]`. -/
theorem chebyshevW_eq_prod_invCyclotomicPoly (n : ℕ) :
    Polynomial.Chebyshev.W ℤ n =
      ∏ d ∈ (2 * n + 1).divisors.filter (3 ≤ ·), (invCyclotomicPoly d).comp (2 * X) := by
  refine eq_prod_invCyclotomicPoly_of_eval (by omega) (odd_divisors_sum_totient_div_two n)
    (fun z ↦ z - 1) (fun k ↦ (natCast_ge_two_props k).2.1)
    (fun k ↦ chebyshevW_eval_half_add_inv n (natCast_ge_two_props k).1) fun k ↦ ?_
  rw [divisors_odd_filter_lt_three, Finset.prod_singleton]
  simp only [Polynomial.cyclotomic_one, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    eval_sub, eval_X, eval_one]

/-- Reciprocal-cyclotomic factorization of the Chebyshev polynomial of the third kind:
`V_n(X) = ∏_{d ∣ 2n+1, 3 ≤ d} ψ_{2d}(2X)` in `ℤ[X]`. -/
theorem chebyshevV_eq_prod_invCyclotomicPoly (n : ℕ) :
    Polynomial.Chebyshev.V ℤ n =
      ∏ d ∈ (2 * n + 1).divisors.filter (3 ≤ ·), (invCyclotomicPoly (2 * d)).comp (2 * X) := by
  refine eq_of_eval_half_add_inv fun k ↦ ?_
  obtain ⟨hz0, _, hz_add1, _, hpow_ne⟩ := natCast_ge_two_props k
  set S := (2 * n + 1).divisors.filter (3 ≤ ·)
  have hd_odd : ∀ d ∈ S, Odd d := fun d hd ↦
    Odd.of_dvd_nat ⟨n, rfl⟩ (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  have hdeg_sum : ∑ d ∈ S, (2 * d).totient / 2 = n :=
    (Finset.sum_congr rfl fun d hd ↦ by rw [Nat.totient_two_mul_of_odd (hd_odd d hd)]).trans
      (odd_divisors_sum_totient_div_two n)
  apply mul_left_cancel₀ (mul_ne_zero hz_add1 (pow_ne_zero n hz0))
  rw [chebyshevV_eval_half_add_inv n hz0, Polynomial.map_prod, eval_prod,
    prod_invCyclotomicPoly_comp_eval (c := 2)
      (fun d hd ↦ by have := (Finset.mem_filter.mp hd).2; omega) hdeg_sum hz0
      (((k + 2 : ℕ) : ℂ) + 1)]
  apply mul_left_cancel₀ (hpow_ne (by omega : 1 ≤ 2 * n + 1))
  have hunion : (2 * (2 * n + 1)).divisors =
      (2 * n + 1).divisors ∪ (2 * n + 1).divisors.image (2 * ·) := by
    ext m; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    refine ⟨fun ⟨hm, _⟩ ↦ ?_, ?_⟩
    · by_cases hm_even : Even m
      · obtain ⟨d, rfl⟩ := hm_even; rw [← two_mul] at hm ⊢
        exact Or.inr ⟨d, ⟨Nat.dvd_of_mul_dvd_mul_left (by omega) hm, by omega⟩, rfl⟩
      · exact Or.inl ⟨(Nat.not_even_iff_odd.mp hm_even).coprime_two_left.symm.dvd_of_dvd_mul_left
          hm, by omega⟩
    · rintro (⟨hm, _⟩ | ⟨d, ⟨hd, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hm 2, by omega⟩
      · exact ⟨Nat.mul_dvd_mul_left 2 hd, by omega⟩
  have hdisj : Disjoint (2 * n + 1).divisors ((2 * n + 1).divisors.image (2 * ·)) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
      simp only [Nat.mem_divisors, Finset.mem_image] at hm1 hm2
      rcases hm2 with ⟨d, _, rfl⟩; have : 2 ∣ 2 * n + 1 := dvd_trans ⟨d, rfl⟩ hm1.1; omega
  let ev : ℕ → ℂ := fun d ↦
    (map (Int.castRingHom ℂ) (Polynomial.cyclotomic d ℤ)).eval ((k + 2 : ℕ) : ℂ)
  have heven_split :
      ∏ d ∈ (2 * n + 1).divisors, ev (2 * d) = (((k + 2 : ℕ) : ℂ) + 1) * ∏ d ∈ S, ev (2 * d) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (2 * n + 1).divisors (3 ≤ ·),
      divisors_odd_filter_lt_three, Finset.prod_singleton, mul_comm]
    simp only [Nat.mul_one, Polynomial.cyclotomic_two, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one, eval_add, eval_X, eval_one, ev]; rfl
  have hsplit_all : ∏ m ∈ (2 * (2 * n + 1)).divisors, ev m =
      (∏ d ∈ (2 * n + 1).divisors, ev d) * ∏ d ∈ (2 * n + 1).divisors, ev (2 * d) := by
    rw [hunion, Finset.prod_union hdisj, Finset.prod_image (fun a _ b _ h ↦ by omega)]
  have hpow_cyc : ∀ {m : ℕ}, 0 < m → ∏ d ∈ m.divisors, ev d = ((k + 2 : ℕ) : ℂ) ^ m - 1 := by
    intro m hm
    rw [← eval_prod, ← Polynomial.map_prod, prod_cyclotomic_int_eq_X_pow_sub_one hm]; simp
  rw [hpow_cyc (by omega : 0 < 2 * (2 * n + 1)), hpow_cyc (by omega : 0 < 2 * n + 1),
    heven_split] at hsplit_all
  calc (((k + 2 : ℕ) : ℂ) ^ (2 * n + 1) - 1) * (((k + 2 : ℕ) : ℂ) ^ (2 * n + 1) + 1)
    _ = ((k + 2 : ℕ) : ℂ) ^ (2 * (2 * n + 1)) - 1 := by rw [two_mul, pow_add]; ring
    _ = _ := hsplit_all

/-- Composition identity for second-kind Chebyshev polynomials:
`(U_m ∘ T_K) * U_{K-1} = U_{(m+1)K - 1}` for all `m : ℕ` and `1 ≤ K`. -/
theorem chebyshevU_comp_chebyshevT (m : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    (Polynomial.Chebyshev.U ℤ (m : ℤ)).comp (Polynomial.Chebyshev.T ℤ (K : ℤ)) *
        Polynomial.Chebyshev.U ℤ ((K - 1 : ℕ) : ℤ) =
      Polynomial.Chebyshev.U ℤ (((m + 1) * K - 1 : ℕ) : ℤ) := by
  refine eq_of_eval_half_add_inv fun k ↦ ?_
  simp only [Polynomial.map_mul, Polynomial.map_comp, eval_mul, eval_comp]
  set z : ℂ := ((k + 2 : ℕ) : ℂ)
  obtain ⟨hz0, _, _, hz2, _⟩ := natCast_ge_two_props k
  set w : ℂ := z ^ K
  rw [chebyshevT_eval_half_add_inv K hz0]
  have hmK_pos : 1 ≤ (m + 1) * K := Nat.mul_pos (Nat.succ_pos m) hK
  have hidx : (m + 1) * K - 1 = m * K + (K - 1) := by rw [add_mul, one_mul]; omega
  apply mul_left_cancel₀ (mul_ne_zero hz2 (pow_ne_zero ((m + 1) * K - 1) hz0))
  rw [chebyshevU_eval_half_add_inv ((m + 1) * K - 1) hz0]
  have hUK := chebyshevU_eval_half_add_inv (K - 1) hz0
  rw [show 2 * (K - 1) + 2 = 2 * K by omega,
    show z ^ (2 * K) = w ^ 2 by simp [w, ← pow_mul]; ring_nf] at hUK
  set u1 := (map (Int.castRingHom ℂ) (Polynomial.Chebyshev.U ℤ (m : ℤ))).eval ((w + w⁻¹) / 2)
  set u2 := (map (Int.castRingHom ℂ) (Polynomial.Chebyshev.U ℤ ((K - 1 : ℕ) : ℤ))).eval
    ((z + z⁻¹) / 2)
  have hexp : z ^ ((m + 1) * K - 1) = w ^ m * z ^ (K - 1) := by
    rw [hidx, pow_add, show w ^ m = z ^ (m * K) by simp [w, ← pow_mul, mul_comm]]
  calc (z ^ 2 - 1) * z ^ ((m + 1) * K - 1) * (u1 * u2)
    _ = (w ^ m * u1) * ((z ^ 2 - 1) * z ^ (K - 1) * u2) := by rw [hexp]; ring
    _ = (w ^ 2 - 1) * w ^ m * u1 := by rw [hUK]; ring
    _ = w ^ (2 * m + 2) - 1 := chebyshevU_eval_half_add_inv m (pow_ne_zero K hz0)
    _ = z ^ (2 * ((m + 1) * K - 1) + 2) - 1 := by
        rw [show 2 * ((m + 1) * K - 1) + 2 = K * (2 * m + 2) by
          rw [show 2 * ((m + 1) * K - 1) + 2 = 2 * ((m + 1) * K) by omega]; ring, pow_mul]

/-- Composition identity for third-kind Chebyshev polynomials at odd indices `K = 2 * j + 1`:
`(V_m ∘ T_{2j+1}) * V_j = V_{m(2j+1) + j}`. -/
theorem chebyshevV_comp_chebyshevT (m j : ℕ) :
    (Polynomial.Chebyshev.V ℤ m).comp (Polynomial.Chebyshev.T ℤ ((2 * j + 1 : ℕ) : ℤ)) *
        Polynomial.Chebyshev.V ℤ j =
      Polynomial.Chebyshev.V ℤ (m * (2 * j + 1) + j) :=
  chebyshevVW_comp_chebyshevT_aux (Polynomial.Chebyshev.V ℤ) 1
    (fun k ↦ (natCast_ge_two_props k).2.2.1) (fun n _ hz ↦ chebyshevV_eval_half_add_inv n hz) m j

/-- Composition identity for fourth-kind Chebyshev polynomials at odd indices `K = 2 * j + 1`:
`(W_m ∘ T_{2j+1}) * W_j = W_{m(2j+1) + j}`. -/
theorem chebyshevW_comp_chebyshevT (m j : ℕ) :
    (Polynomial.Chebyshev.W ℤ m).comp (Polynomial.Chebyshev.T ℤ ((2 * j + 1 : ℕ) : ℤ)) *
        Polynomial.Chebyshev.W ℤ j =
      Polynomial.Chebyshev.W ℤ (m * (2 * j + 1) + j) :=
  chebyshevVW_comp_chebyshevT_aux (Polynomial.Chebyshev.W ℤ) (-1)
    (fun k ↦ by simpa [← sub_eq_add_neg] using (natCast_ge_two_props k).2.1)
    (fun n _ hz ↦ by simpa only [← sub_eq_add_neg] using chebyshevW_eval_half_add_inv n hz) m j

/-- Reciprocal-cyclotomic factorization of `U_m ∘ T_K` for `1 ≤ K`:
`U_m(T_K(X)) = ∏_{d ∣ 2(m+1)K, d ∤ 2K} ψ_d(2X)`. -/
theorem chebyshevU_comp_T_eq_prod_invCyclotomicPoly (m : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    (Polynomial.Chebyshev.U ℤ (m : ℤ)).comp (Polynomial.Chebyshev.T ℤ (K : ℤ)) =
      ∏ d ∈ (2 * (m + 1) * K).divisors.filter (fun d ↦ ¬ d ∣ 2 * K),
        (invCyclotomicPoly d).comp (2 * X) := by
  apply mul_right_cancel₀ (Polynomial.Chebyshev.U_ne_zero ℤ ((K - 1 : ℕ) : ℤ) (by omega))
  rw [chebyshevU_comp_chebyshevT m hK, chebyshevU_eq_prod_invCyclotomicPoly,
    chebyshevU_eq_prod_invCyclotomicPoly]
  have hmK_pos : 1 ≤ (m + 1) * K := Nat.mul_pos (Nat.succ_pos m) hK
  rw [show 2 * (((m + 1) * K - 1) + 1) = (m + 1) * (2 * K) by
      rw [Nat.sub_add_cancel hmK_pos]; ring,
    show 2 * ((K - 1) + 1) = 2 * K by omega,
    show 2 * (m + 1) * K = (m + 1) * (2 * K) by ring]
  exact divisors_filter_ge3_split (Nat.succ_pos m) (by omega : 0 < 2 * K) (Or.inl ⟨K, rfl⟩)
    (fun d ↦ (invCyclotomicPoly d).comp (2 * X))

/-- Reciprocal-cyclotomic factorization of `W_m ∘ T_{2j+1}`:
`W_m(T_{2j+1}(X)) = ∏_{d ∣ (2m+1)(2j+1), d ∤ 2j+1} ψ_d(2X)`. -/
theorem chebyshevW_comp_T_eq_prod_invCyclotomicPoly (m j : ℕ) :
    (Polynomial.Chebyshev.W ℤ m).comp (Polynomial.Chebyshev.T ℤ ((2 * j + 1 : ℕ) : ℤ)) =
      ∏ d ∈ ((2 * m + 1) * (2 * j + 1)).divisors.filter (fun d ↦ ¬ d ∣ 2 * j + 1),
        (invCyclotomicPoly d).comp (2 * X) := by
  apply mul_right_cancel₀ (Polynomial.Chebyshev.W_ne_zero ℤ j)
  rw [chebyshevW_comp_chebyshevT, chebyshevW_eq_prod_invCyclotomicPoly,
    chebyshevW_eq_prod_invCyclotomicPoly,
    show 2 * (m * (2 * j + 1) + j) + 1 = (2 * m + 1) * (2 * j + 1) by ring]
  exact divisors_filter_ge3_split (by omega : 0 < 2 * m + 1) (by omega : 0 < 2 * j + 1)
    (Or.inr (Odd.mul ⟨m, rfl⟩ ⟨j, rfl⟩)) (fun d ↦ (invCyclotomicPoly d).comp (2 * X))

/-- Reciprocal-cyclotomic factorization of `V_m ∘ T_{2j+1}`:
`V_m(T_{2j+1}(X)) = ∏_{d ∣ (2m+1)(2j+1), d ∤ 2j+1} ψ_{2d}(2X)`. -/
theorem chebyshevV_comp_T_eq_prod_invCyclotomicPoly (m j : ℕ) :
    (Polynomial.Chebyshev.V ℤ m).comp (Polynomial.Chebyshev.T ℤ ((2 * j + 1 : ℕ) : ℤ)) =
      ∏ d ∈ ((2 * m + 1) * (2 * j + 1)).divisors.filter (fun d ↦ ¬ d ∣ 2 * j + 1),
        (invCyclotomicPoly (2 * d)).comp (2 * X) := by
  apply mul_right_cancel₀ (Polynomial.Chebyshev.V_ne_zero ℤ j)
  rw [chebyshevV_comp_chebyshevT, chebyshevV_eq_prod_invCyclotomicPoly,
    chebyshevV_eq_prod_invCyclotomicPoly,
    show 2 * (m * (2 * j + 1) + j) + 1 = (2 * m + 1) * (2 * j + 1) by ring]
  exact divisors_filter_ge3_split (by omega : 0 < 2 * m + 1) (by omega : 0 < 2 * j + 1)
    (Or.inr (Odd.mul ⟨m, rfl⟩ ⟨j, rfl⟩)) (fun d ↦ (invCyclotomicPoly (2 * d)).comp (2 * X))

end

/-! ### 3. Prime-Product Degree Reduction and Factorial Divisibility Bridge -/

private lemma totient_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha := hS a (Finset.mem_insert_self a t)
    have ht : ∀ p ∈ t, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp ↦
      (ha.coprime_iff_not_dvd).mpr fun hdvd ↦ hat
        (((ht p hp).eq_one_or_self_of_dvd a hdvd |>.resolve_left ha.ne_one) ▸ hp)
    rw [Finset.prod_insert hat, Nat.totient_mul hcop, Nat.totient_prime ha, ih ht,
      Finset.prod_insert hat]

private lemma totient_four_mul_le (d : ℕ) : (4 * d).totient ≤ 4 * d.totient := by
  rw [show 4 * d = 2 * (2 * d) by ring, Nat.totient_two_mul_of_even (even_two_mul d)]
  by_cases hd : Even d
  · rw [Nat.totient_two_mul_of_even hd]; omega
  · rw [Nat.totient_two_mul_of_odd (Nat.not_even_iff_odd.mp hd)]; omega

private lemma invCyclotomicPoly_comp_two_mul_X_ne_zero {k : ℕ} (hk : 3 ≤ k) :
    (invCyclotomicPoly k).comp (2 * X) ≠ 0 := by
  rw [ne_eq, Polynomial.comp_eq_zero_iff]
  rintro (h0 | ⟨_, h2x⟩)
  · exact (invCyclotomicPoly_monic hk).ne_zero h0
  · have hdeg : (2 * X : ℤ[X]).natDegree = 1 := by compute_degree!
    rw [h2x, natDegree_C] at hdeg; omega

private lemma natDegree_invCyclotomicPoly_comp_two_mul_X {k : ℕ} (hk : 3 ≤ k) :
    ((invCyclotomicPoly k).comp (2 * X)).natDegree = k.totient / 2 := by
  have h2x : (2 * X : ℤ[X]).natDegree = 1 := by compute_degree!
  rw [natDegree_comp, natDegree_invCyclotomicPoly hk, h2x, mul_one]

private lemma exists_odd_primes_prod_degree_bound (M₀ : ℕ) (hM₀ : 2 ≤ M₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ K : ℕ, 3 ≤ K ∧ Odd K ∧ (∀ a : ℕ, 1 ≤ a → a ≤ M₀ → Nat.Coprime a K) ∧
      2 * M₀ * K.totient + 1 ≤ K ∧ ((2 * M₀ * K.totient + 1 : ℕ) : ℝ) ≤ ε * (K : ℝ) := by
  set ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  set B : ℝ := 8 * (M₀ : ℝ) / ε'
  obtain ⟨Np, _, hB_lt⟩ := exists_finset_primes_gt_prod_gt M₀ B
  set S := (Finset.Icc (M₀ + 1) Np).filter Nat.Prime
  set K : ℕ := ∏ p ∈ S, p
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hS_gt : ∀ p ∈ S, M₀ + 1 ≤ p := fun p hp ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hM₀_real : (2 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀
  have hB_gt_one : 1 < B := (one_lt_div hε'_pos).mpr (by linarith)
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h_emp ↦ by
    rw [h_emp, Finset.prod_empty] at hB_lt; linarith
  have hK_pos : 0 < K := Finset.prod_pos fun p hp ↦ (hS_prime p hp).pos
  have hK_odd : Odd K :=
    Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun p hp ↦
      (hS_prime p hp).odd_of_ne_two (by have := hS_gt p hp; omega)
  have hK3 : 3 ≤ K := by
    obtain ⟨p₀, hp₀⟩ := hS_ne
    have := hS_gt p₀ hp₀; have := Nat.le_of_dvd hK_pos (Finset.dvd_prod_of_mem _ hp₀); omega
  have hK_cop : ∀ a : ℕ, 1 ≤ a → a ≤ M₀ → Nat.Coprime a K := fun a ha1 haM ↦
    Nat.Coprime.prod_right fun p hp ↦ ((hS_prime p hp).coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have := Nat.le_of_dvd ha1 hdvd; have := hS_gt p hp; omega).symm
  have hprod_eq : (∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1)) = (K : ℝ) / (K.totient : ℝ) := by
    rw [Finset.prod_div_distrib, totient_prod_primes hS_prime]
    have hden : (∏ p ∈ S, ((p : ℝ) - 1)) = ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) := by
      push_cast; refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [Nat.cast_sub (hS_prime p hp).one_lt.le, Nat.cast_one]
    rw [hden]; simp [K]
  rw [hprod_eq] at hB_lt
  have hK_tot_real : (0 : ℝ) < (K.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hK_pos
  have hineq : 8 * (M₀ : ℝ) * (K.totient : ℝ) < ε' * (K : ℝ) := by
    have h2 : B * (K.totient : ℝ) * ε' < (K : ℝ) * ε' :=
      mul_lt_mul_of_pos_right ((lt_div_iff₀ hK_tot_real).mp hB_lt) hε'_pos
    have hB_mul : B * (K.totient : ℝ) * ε' = 8 * (M₀ : ℝ) * (K.totient : ℝ) := by
      dsimp [B]; field_simp [hε'_pos.ne']
    linarith
  set d_max := 2 * M₀ * K.totient
  have hd_ge4 : 4 ≤ d_max := by calc 4 = 2 * 2 * 1 := by norm_num
    _ ≤ 2 * M₀ * K.totient := by gcongr; exact Nat.totient_pos.mpr hK_pos
  have hd_real : ((d_max + 1 : ℕ) : ℝ) ≤ 4 * (M₀ : ℝ) * (K.totient : ℝ) := by
    exact_mod_cast (calc d_max + 1 ≤ 2 * d_max := by omega
      _ = 4 * M₀ * K.totient := by simp [d_max]; ring)
  have h2_le : (ε' / 2) * (K : ℝ) ≤ ε * (K : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg K)
  have h4_le : (ε' / 2) * (K : ℝ) ≤ (1 / 4) * (K : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg K)
  exact ⟨K, hK3, hK_odd, hK_cop, by exact_mod_cast (by linarith : ((d_max + 1 : ℕ) : ℝ) ≤ K),
    by linarith⟩

private lemma prod_range_eval_getD_eq_list_prod (Ps : List ℤ[X]) (x : ℤ) :
    ∏ i ∈ Finset.range Ps.length, (Ps.getD i 1).eval x = (Ps.map fun P ↦ P.eval x).prod := by
  induction Ps with
  | nil => simp
  | cons P Ps ih =>
    rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons, mul_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ, ih]

private lemma list_getD_mem {α : Type*} :
    ∀ (xs : List α) (d : α) {i : ℕ}, i < xs.length → xs.getD i d ∈ xs
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => List.mem_cons_self
  | _ :: xs, d, _ + 1, hi =>
    List.mem_cons_of_mem _ (list_getD_mem xs d (Nat.succ_lt_succ_iff.mp hi))

private lemma natAbs_eval_le_sum_coeff_mul_pow {P : ℤ[X]} {d n : ℕ} (hdeg : P.natDegree ≤ d)
    (hn : 1 ≤ n) :
    (P.eval (n : ℤ)).natAbs ≤ (∑ j ∈ Finset.range (d + 1), (P.coeff j).natAbs) * n ^ d := by
  have habs : |P.eval (n : ℤ)| ≤ (∑ j ∈ Finset.range (d + 1), |P.coeff j|) * (n : ℤ) ^ d := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    calc |∑ j ∈ Finset.range (d + 1), P.coeff j * (n : ℤ) ^ j|
      _ ≤ ∑ j ∈ Finset.range (d + 1), |P.coeff j * (n : ℤ) ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range (d + 1), |P.coeff j| * (n : ℤ) ^ j :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) j : (0 : ℤ) ≤ _)]
      _ ≤ ∑ j ∈ Finset.range (d + 1), |P.coeff j| * (n : ℤ) ^ d :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by exact_mod_cast hn)
            (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (abs_nonneg _)
      _ = (∑ j ∈ Finset.range (d + 1), |P.coeff j|) * (n : ℤ) ^ d := by rw [← Finset.sum_mul]
  exact Int.ofNat_le.mp
    (by rw [Int.natCast_natAbs]; refine habs.trans (le_of_eq ?_); push_cast; rfl)

private lemma chebyshev_witnesses_of_comp_dvd (P : ℤ[X]) {K d_max : ℕ} (hK3 : 3 ≤ K)
    {ε : ℝ} (hε : 0 < ε) (hd_le : d_max + 1 ≤ K) (hd_rpow : ((d_max + 1 : ℕ) : ℝ) ≤ ε * (K : ℝ))
    (Fs : List ℤ[X]) (hFs : ∀ f ∈ Fs, f ≠ 0 ∧ f.natDegree ≤ d_max)
    (hdvd : P.comp (Polynomial.Chebyshev.T ℤ (K : ℤ)) ∣ Fs.prod) :
    ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ P.eval (n : ℤ) ≠ 0 ∧
      P.eval (n : ℤ) ∣ (n.factorial : ℤ) ∧
      (Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ ε := by
  classical
  set Q : ℤ[X] := Polynomial.Chebyshev.T ℤ (K : ℤ)
  have hQ_deg : Q.natDegree = K := by simp [Q, Polynomial.Chebyshev.natDegree_T]
  have hQ_lead : Q.leadingCoeff = 2 ^ (K - 1) := by simp [Q, Polynomial.Chebyshev.leadingCoeff_T]
  have hQ_lead_pos : 0 < Q.leadingCoeff := by rw [hQ_lead]; positivity
  obtain ⟨N₁, hN₁⟩ := eval_list_prod_dvd_eval_factorial_of_natDegree_le Fs d_max hFs hQ_lead_pos
    (by omega)
  set R : ℤ[X] := Q - X ^ K
  have hR_coeff : 0 < R.coeff K := by
    have hQ_top : Q.coeff K = 2 ^ (K - 1) := by rw [← hQ_deg, ← leadingCoeff, hQ_lead, hQ_deg]
    have h2_ge4 : (4 : ℤ) ≤ 2 ^ (K - 1) := by
      exact_mod_cast (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ K - 1))
    simp only [R, coeff_sub, coeff_X_pow, ite_true, hQ_top]; omega
  have hR_deg : R.natDegree = K := le_antisymm
    ((natDegree_sub_le _ _).trans (max_le hQ_deg.le (natDegree_X_pow K).le))
    (le_natDegree_of_ne_zero hR_coeff.ne')
  obtain ⟨N₂, hN₂⟩ := eval_list_prod_dvd_eval_factorial_of_natDegree_le [] 0 (by simp)
    (by rw [leadingCoeff, hR_deg]; exact hR_coeff) (by omega)
  have hFs_prod_ne : Fs.prod ≠ 0 := List.prod_ne_zero (fun h0 ↦ (hFs 0 h0).1 rfl)
  set N₃ : ℕ := Fs.prod.roots.toFinset.sup Int.natAbs + 1
  have hN₃ : ∀ s ≥ N₃, Fs.prod.eval (s : ℤ) ≠ 0 := fun s hs h0 ↦ by
    have hle : s ≤ Fs.prod.roots.toFinset.sup Int.natAbs := by
      simpa using Finset.le_sup (f := Int.natAbs)
        (Multiset.mem_toFinset.mpr ((mem_roots hFs_prod_ne).mpr h0))
    omega
  set C₁ : ℕ :=
    1 + Fs.toFinset.sup (fun f ↦ ∑ j ∈ Finset.range (d_max + 1), (f.coeff j).natAbs)
  have hC₁_pos : 0 < C₁ := by omega
  have hcoeff_bound : ∀ f ∈ Fs, ∑ j ∈ Finset.range (d_max + 1), (f.coeff j).natAbs ≤ C₁ :=
    fun f hf ↦ Nat.le_trans
      (Finset.le_sup (f := fun g : ℤ[X] ↦ ∑ j ∈ Finset.range (d_max + 1), (g.coeff j).natAbs)
        (List.mem_toFinset.mpr hf)) (by omega)
  intro N
  set s : ℕ := max (max N₁ N₂) (max N₃ (max (C₁ + 2) N))
  have hsC : C₁ + 2 ≤ s :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hsN : N ≤ s :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hQ_pos, hFs_dvd⟩ := hN₁ s (le_trans (le_max_left _ _) (le_max_left _ _))
  have hR_pos : 0 < R.eval (s : ℤ) :=
    (hN₂ s (le_trans (le_max_right _ _) (le_max_left _ _))).1
  have hsK_lt_Q : (s : ℤ) ^ K < Q.eval (s : ℤ) := by
    simp only [R, eval_sub, eval_pow, eval_X] at hR_pos; linarith
  set n : ℕ := (Q.eval (s : ℤ)).natAbs
  have hn_cast : (n : ℤ) = Q.eval (s : ℤ) := Int.natAbs_of_nonneg hQ_pos.le
  have hsK_lt_n : s ^ K < n := Int.ofNat_lt.mp (by push_cast; linarith : ((s ^ K : ℕ) : ℤ) < n)
  have hs_le_sK : s ≤ s ^ K := Nat.le_self_pow (by omega) s
  have hP_dvd_Fs : P.eval (n : ℤ) ∣ Fs.prod.eval (s : ℤ) := by
    rw [hn_cast, ← eval_comp]; exact eval_dvd hdvd
  have hFs_eval_ne : Fs.prod.eval (s : ℤ) ≠ 0 :=
    hN₃ s (le_trans (le_max_left _ _) (le_max_right _ _))
  have hP_ne : P.eval (n : ℤ) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hP_dvd_Fs; exact hFs_eval_ne hP_dvd_Fs
  have hm_ne : ∀ i ∈ Finset.range Fs.length, (Fs.getD i 1).eval (s : ℤ) ≠ 0 ∧
      ((Fs.getD i 1).eval (s : ℤ)).natAbs ≤ C₁ * s ^ d_max := fun i hi ↦ by
    have hmem : Fs.getD i 1 ∈ Fs := list_getD_mem Fs 1 (Finset.mem_range.mp hi)
    refine ⟨fun h0 ↦ hFs_eval_ne ?_, (natAbs_eval_le_sum_coeff_mul_pow (hFs _ hmem).2
      (by omega)).trans (Nat.mul_le_mul_right _ (hcoeff_bound _ hmem))⟩
    rw [eval_list_prod]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨Fs.getD i 1, hmem, h0⟩)
  have hdvd_range :
      P.eval (n : ℤ) ∣ ∏ i ∈ Finset.range Fs.length, (Fs.getD i 1).eval (s : ℤ) := by
    rwa [prod_range_eval_getD_eq_list_prod, ← eval_list_prod]
  have hmp_lt := maxPrimeFac_mul_prod_seq_lt_const_mul_pow (Finset.range Fs.length)
    (fun i ↦ (Fs.getD i 1).eval (s : ℤ)) hdvd_range hC₁_pos (by omega : 1 ≤ s) hm_ne
  have hbound : ((C₁ : ℝ) + 1) * (s : ℝ) ^ d_max < (n : ℝ) ^ ε :=
    calc ((C₁ : ℝ) + 1) * (s : ℝ) ^ d_max
      _ < (s : ℝ) * (s : ℝ) ^ d_max :=
        mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : C₁ + 1 < s)) (by positivity)
      _ = (s : ℝ) ^ ((d_max + 1 : ℕ) : ℝ) := by rw [← pow_succ', Real.rpow_natCast]
      _ ≤ (s : ℝ) ^ (ε * (K : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ s)) hd_rpow
      _ = ((s : ℝ) ^ K) ^ ε := by
        rw [mul_comm, Real.rpow_mul (Nat.cast_nonneg s), Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ ε :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hsK_lt_n.le) hε.le
  exact ⟨n, le_trans hsN (le_trans hs_le_sK hsK_lt_n.le),
    le_trans (by omega : 1 ≤ s) (le_trans hs_le_sK hsK_lt_n.le), hP_ne,
    dvd_trans hP_dvd_Fs (by simpa [n] using hFs_dvd), lt_trans hmp_lt hbound⟩

private lemma witnesses_one {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n ≥ N, 1 ≤ n ∧ (1 : ℤ[X]).eval (n : ℤ) ≠ 0 ∧
      (1 : ℤ[X]).eval (n : ℤ) ∣ (n.factorial : ℤ) ∧
      (Nat.maxPrimeFac ((1 : ℤ[X]).eval (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ ε := by
  refine ⟨max N 2, le_max_left _ _, by omega, by simp, by rw [eval_one]; exact one_dvd _, ?_⟩
  simp only [eval_one, Int.natAbs_one, Nat.maxPrimeFac_one, Nat.cast_one]
  exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < max N 2)) hε

private lemma inFactorialSet_of_witnesses (P : ℤ[X])
    (hw : ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ P.eval (n : ℤ) ≠ 0 ∧
      P.eval (n : ℤ) ∣ (n.factorial : ℤ) ∧
      (Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ)) :
    InFactorialSet P := by
  rw [inFactorialSet_iff_forall_exists]
  intro N; obtain ⟨n, hnN, _, _, hdvd, _⟩ := hw N; exact ⟨n, hnN, hdvd⟩

private lemma infinite_maxPrimeFac_lt_rpow_of_witnesses (P : ℤ[X]) {ε : ℝ}
    (hw : ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ P.eval (n : ℤ) ≠ 0 ∧
      P.eval (n : ℤ) ∣ (n.factorial : ℤ) ∧
      (Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ ε) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ P.eval (n : ℤ) ≠ 0 ∧
      (Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ ε} := by
  rw [Set.infinite_iff_exists_gt]
  intro N; obtain ⟨n, hnN, hn1, hne, _, hlt⟩ := hw (N + 1); exact ⟨n, ⟨hn1, hne, hlt⟩, by omega⟩

/-! ### 4. Theorems 3.8 and 3.9, and Chebyshev Polynomials of Kinds 2, 3, and 4 -/

private lemma chebyshevT_prod_list_witnesses (ms : List ℕ) (hms : ∀ m ∈ ms, 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧
      (ms.map fun m : ℕ ↦ Polynomial.Chebyshev.T ℤ (m : ℤ)).prod.eval (n : ℤ) ≠ 0 ∧
      (ms.map fun m : ℕ ↦ Polynomial.Chebyshev.T ℤ (m : ℤ)).prod.eval (n : ℤ) ∣
        (n.factorial : ℤ) ∧
      (Nat.maxPrimeFac
        ((ms.map fun m : ℕ ↦ Polynomial.Chebyshev.T ℤ (m : ℤ)).prod.eval (n : ℤ)).natAbs : ℝ) <
        (n : ℝ) ^ ε := by
  classical
  by_cases hemp : ms = []
  · subst hemp; simpa using witnesses_one hε
  set M₀ : ℕ := max (ms.toFinset.sup id) 2
  have hM₀ : 2 ≤ M₀ := le_max_right _ _
  have hm_le_M₀ : ∀ m ∈ ms, 1 ≤ m ∧ m ≤ M₀ := fun m hm ↦
    ⟨hms m hm, le_trans (Finset.le_sup (f := id) (List.mem_toFinset.mpr hm)) (le_max_left _ _)⟩
  obtain ⟨K, hK3, _, hK_cop, hd_le, hd_rpow⟩ := exists_odd_primes_prod_degree_bound M₀ hM₀ hε
  set Fs_of : ℕ → List ℤ[X] := fun m ↦
    ((m * K).divisors.filter (fun d ↦ Odd (m * K / d))).toList.map
      (fun d ↦ (invCyclotomicPoly (4 * d)).comp (2 * X))
  set Fs : List ℤ[X] := (ms.map Fs_of).flatten
  have hFs : ∀ f ∈ Fs, f ≠ 0 ∧ f.natDegree ≤ 2 * M₀ * K.totient := by
    intro f hf
    simp only [Fs, List.mem_flatten, List.mem_map] at hf
    rcases hf with ⟨_, ⟨m, hm, rfl⟩, hf_ls⟩
    simp only [Fs_of, List.mem_map, Finset.mem_toList, Finset.mem_filter, Nat.mem_divisors]
      at hf_ls
    rcases hf_ls with ⟨d, ⟨⟨hdvd, _⟩, _⟩, rfl⟩
    obtain ⟨hm1, hmM⟩ := hm_le_M₀ m hm
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by positivity)
    refine ⟨invCyclotomicPoly_comp_two_mul_X_ne_zero (by omega), ?_⟩
    rw [natDegree_invCyclotomicPoly_comp_two_mul_X (by omega)]
    have htot1 : (4 * d).totient / 2 ≤ 2 * d.totient := by have := totient_four_mul_le d; omega
    have htot2 : d.totient ≤ (m * K).totient :=
      Nat.le_of_dvd (Nat.totient_pos.mpr (by positivity)) (Nat.totient_dvd_of_dvd hdvd)
    have htot3 : (m * K).totient ≤ m * K.totient := by
      rw [Nat.totient_mul (hK_cop m hm1 hmM)]
      exact Nat.mul_le_mul_right _ (Nat.totient_le m)
    calc (4 * d).totient / 2 ≤ 2 * d.totient := htot1
      _ ≤ 2 * (m * K).totient := Nat.mul_le_mul_left 2 htot2
      _ ≤ 2 * (m * K.totient) := Nat.mul_le_mul_left 2 htot3
      _ ≤ 2 * (M₀ * K.totient) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hmM)
      _ = 2 * M₀ * K.totient := by ring
  have hdvd : (ms.map fun m : ℕ ↦ Polynomial.Chebyshev.T ℤ (m : ℤ)).prod.comp
      (Polynomial.Chebyshev.T ℤ (K : ℤ)) ∣ Fs.prod := by
    rw [Polynomial.list_prod_comp]
    have hgen : ∀ ls : List ℕ, (∀ m ∈ ls, 1 ≤ m) →
        (ls.map fun m : ℕ ↦
          (Polynomial.Chebyshev.T ℤ (m : ℤ)).comp (Polynomial.Chebyshev.T ℤ (K : ℤ))).prod ∣
          (ls.map Fs_of).flatten.prod := fun ls ↦ by
      induction ls with
      | nil => intro _; simp
      | cons a t ih =>
        intro hls
        have hfactor : (Polynomial.Chebyshev.T ℤ (a : ℤ)).comp
            (Polynomial.Chebyshev.T ℤ (K : ℤ)) ∣ (Fs_of a).prod := by
          refine ⟨2, ?_⟩
          have ha1 : 1 ≤ a := hls a List.mem_cons_self
          rw [mul_comm, ← Polynomial.Chebyshev.T_mul,
            show (a : ℤ) * (K : ℤ) = ((a * K : ℕ) : ℤ) by push_cast; ring,
            two_mul_chebyshevT_eq_prod_invCyclotomicPoly (by positivity)]
          simp only [Fs_of, Finset.prod_map_toList]
        simp only [List.map_cons, List.prod_cons, List.flatten_cons, List.prod_append]
        exact mul_dvd_mul hfactor (ih fun m hm ↦ hls m (List.mem_cons_of_mem a hm))
    simpa only [List.map_map, Function.comp_def] using hgen ms hms
  exact chebyshev_witnesses_of_comp_dvd _ hK3 hε hd_le hd_rpow Fs hFs hdvd

private lemma prod_chebyshevT_filter_ne_zero (ms : List ℕ) :
    (ms.map fun m : ℕ ↦ Polynomial.Chebyshev.T ℤ (m : ℤ)).prod =
      ((ms.filter (fun m : ℕ ↦ decide (m ≠ 0))).map
        fun m : ℕ ↦ Polynomial.Chebyshev.T ℤ (m : ℤ)).prod := by
  induction ms with
  | nil => simp
  | cons a t ih => by_cases ha : a = 0 <;> simp [ha, ih]

public section

/-- **Theorem 3.9**: for every `ms : List ℕ`,
`(ms.map (fun m ↦ Polynomial.Chebyshev.T ℤ (m : ℤ))).prod` belongs to $\mathcal{P}$. -/
theorem prod_chebyshevT_inFactorialSet (ms : List ℕ) :
    InFactorialSet (ms.map fun m : ℕ ↦ Polynomial.Chebyshev.T ℤ (m : ℤ)).prod := by
  rw [prod_chebyshevT_filter_ne_zero ms]
  refine inFactorialSet_of_witnesses _ (chebyshevT_prod_list_witnesses
    (ms.filter (fun m : ℕ ↦ decide (m ≠ 0))) (fun m hm ↦ ?_) (by norm_num))
  simp only [List.mem_filter, decide_eq_true_eq] at hm; omega

/-- **Theorem 3.9 (prime-divisor growth)**: for every `ms : List ℕ` and `0 < ε : ℝ`, infinitely
many `n ≥ 1` satisfy `∏ m ∈ ms, T_m(n) ≠ 0` and `Nat.maxPrimeFac (∏ m ∈ ms, T_m(n)) < n ^ ε`. -/
theorem prod_chebyshevT_maxPrimeFac_lt_rpow (ms : List ℕ) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧
      (ms.map fun m : ℕ ↦ Polynomial.Chebyshev.T ℤ (m : ℤ)).prod.eval (n : ℤ) ≠ 0 ∧
      (Nat.maxPrimeFac ((ms.map fun m : ℕ ↦ Polynomial.Chebyshev.T ℤ (m : ℤ)).prod.eval
        (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ ε} := by
  rw [prod_chebyshevT_filter_ne_zero ms]
  refine infinite_maxPrimeFac_lt_rpow_of_witnesses _ (chebyshevT_prod_list_witnesses
    (ms.filter (fun m : ℕ ↦ decide (m ≠ 0))) (fun m hm ↦ ?_) hε)
  simp only [List.mem_filter, decide_eq_true_eq] at hm; omega

/-- **Theorem 3.8 (natural index)**: for every `m : ℕ`, `T_m(X) ∈ ℤ[X]` belongs to $\mathcal{P}$. -/
theorem chebyshevT_nat_inFactorialSet (m : ℕ) :
    InFactorialSet (Polynomial.Chebyshev.T ℤ (m : ℤ)) := by
  simpa using prod_chebyshevT_inFactorialSet [m]

/-- **Theorem 3.8 (integer index)**: for every `m : ℤ`, `T_m(X) ∈ ℤ[X]` belongs to $\mathcal{P}$
(using `T ℤ (-n) = T ℤ n`). -/
theorem chebyshevT_inFactorialSet (m : ℤ) :
    InFactorialSet (Polynomial.Chebyshev.T ℤ m) := by
  rw [← Polynomial.Chebyshev.T_natAbs]; exact chebyshevT_nat_inFactorialSet m.natAbs

/-- **Theorem 3.8 (prime-divisor growth, natural index)**: for every `m : ℕ` and `0 < ε : ℝ`,
infinitely many `n ≥ 1` satisfy `T_m(n) ≠ 0` and `Nat.maxPrimeFac (T_m(n)).natAbs < n ^ ε`. -/
theorem chebyshevT_nat_maxPrimeFac_lt_rpow (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ (Polynomial.Chebyshev.T ℤ (m : ℤ)).eval (n : ℤ) ≠ 0 ∧
      (Nat.maxPrimeFac ((Polynomial.Chebyshev.T ℤ (m : ℤ)).eval (n : ℤ)).natAbs : ℝ) <
        (n : ℝ) ^ ε} := by
  simpa using prod_chebyshevT_maxPrimeFac_lt_rpow [m] hε

/-- **Theorem 3.8 (prime-divisor growth, integer index)**: for every `m : ℤ` and `0 < ε : ℝ`,
infinitely many `n ≥ 1` satisfy `T_m(n) ≠ 0` and `Nat.maxPrimeFac (T_m(n)).natAbs < n ^ ε`. -/
theorem chebyshevT_maxPrimeFac_lt_rpow (m : ℤ) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ (Polynomial.Chebyshev.T ℤ m).eval (n : ℤ) ≠ 0 ∧
      (Nat.maxPrimeFac ((Polynomial.Chebyshev.T ℤ m).eval (n : ℤ)).natAbs : ℝ) <
        (n : ℝ) ^ ε} := by
  rw [← Polynomial.Chebyshev.T_natAbs]; exact chebyshevT_nat_maxPrimeFac_lt_rpow m.natAbs hε

end

private lemma chebyshev_factor_witnesses (M c : ℕ) (hM : 2 ≤ M) (hc : c = 1 ∨ c = 2)
    (P : ℤ[X])
    (hS : ∀ K : ℕ, 3 ≤ K → Odd K → ∃ S : Finset ℕ,
      (∀ d ∈ S, d ∣ M * K ∧ 3 ≤ c * d) ∧
      P.comp (Polynomial.Chebyshev.T ℤ (K : ℤ)) =
        ∏ d ∈ S, (invCyclotomicPoly (c * d)).comp (2 * X))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ P.eval (n : ℤ) ≠ 0 ∧ P.eval (n : ℤ) ∣ (n.factorial : ℤ) ∧
      (Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ ε := by
  obtain ⟨K, hK3, hK_odd, hK_cop, hd_le, hd_rpow⟩ :=
    exists_odd_primes_prod_degree_bound M hM hε
  obtain ⟨S, hS_props, hcomp⟩ := hS K hK3 hK_odd
  set Fs : List ℤ[X] := S.toList.map (fun d ↦ (invCyclotomicPoly (c * d)).comp (2 * X))
  have hFs : ∀ f ∈ Fs, f ≠ 0 ∧ f.natDegree ≤ 2 * M * K.totient := by
    intro f hf
    simp only [Fs, List.mem_map, Finset.mem_toList] at hf
    rcases hf with ⟨d, hdS, rfl⟩
    obtain ⟨hdvd, hcd3⟩ := hS_props d hdS
    have hK_pos : 0 < K := by omega
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by positivity)
    refine ⟨invCyclotomicPoly_comp_two_mul_X_ne_zero hcd3, ?_⟩
    rw [natDegree_invCyclotomicPoly_comp_two_mul_X hcd3]
    have hcd_le : (c * d).totient ≤ 2 * d.totient := by
      rcases hc with rfl | rfl
      · simp; omega
      · by_cases hd : Even d
        · rw [Nat.totient_two_mul_of_even hd]
        · rw [Nat.totient_two_mul_of_odd (Nat.not_even_iff_odd.mp hd)]; omega
    have htot2 : d.totient ≤ (M * K).totient :=
      Nat.le_of_dvd (Nat.totient_pos.mpr (by positivity)) (Nat.totient_dvd_of_dvd hdvd)
    have htot3 : (M * K).totient ≤ M * K.totient := by
      rw [Nat.totient_mul (hK_cop M (by omega) le_rfl)]
      exact Nat.mul_le_mul_right _ (Nat.totient_le M)
    calc (c * d).totient / 2 ≤ d.totient := by omega
      _ ≤ (M * K).totient := htot2
      _ ≤ M * K.totient := htot3
      _ ≤ 2 * M * K.totient := Nat.mul_le_mul_right _ (by omega)
  have hdvd : P.comp (Polynomial.Chebyshev.T ℤ (K : ℤ)) ∣ Fs.prod := by
    rw [hcomp]; simp only [Fs, Finset.prod_map_toList]; exact dvd_rfl
  exact chebyshev_witnesses_of_comp_dvd _ hK3 hε hd_le hd_rpow Fs hFs hdvd

private lemma chebyshevU_witnesses (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ (Polynomial.Chebyshev.U ℤ (m : ℤ)).eval (n : ℤ) ≠ 0 ∧
      (Polynomial.Chebyshev.U ℤ (m : ℤ)).eval (n : ℤ) ∣ (n.factorial : ℤ) ∧
      (Nat.maxPrimeFac ((Polynomial.Chebyshev.U ℤ (m : ℤ)).eval (n : ℤ)).natAbs : ℝ) <
        (n : ℝ) ^ ε := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simpa using witnesses_one hε
  refine chebyshev_factor_witnesses (2 * (m + 1)) 1 (by omega) (Or.inl rfl) _
    (fun K hK3 _ ↦ ?_) hε
  refine ⟨(2 * (m + 1) * K).divisors.filter (fun d ↦ ¬ d ∣ 2 * K), fun d hd ↦ ?_, ?_⟩
  · simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 (by positivity)
    have hd1 : d ≠ 1 := by rintro rfl; exact hd.2 (one_dvd _)
    have hd2 : d ≠ 2 := by rintro rfl; exact hd.2 (dvd_mul_right 2 K)
    exact ⟨hd.1.1, by omega⟩
  · simpa [one_mul] using chebyshevU_comp_T_eq_prod_invCyclotomicPoly m (by omega : 1 ≤ K)

private lemma chebyshevVW_witnesses (m c : ℕ) (hc : c = 1 ∨ c = 2) (P : ℤ[X])
    (hcomp : ∀ j : ℕ, P.comp (Polynomial.Chebyshev.T ℤ ((2 * j + 1 : ℕ) : ℤ)) =
      ∏ d ∈ ((2 * m + 1) * (2 * j + 1)).divisors.filter (fun d ↦ ¬ d ∣ 2 * j + 1),
        (invCyclotomicPoly (c * d)).comp (2 * X))
    (hzero : m = 0 → P = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ P.eval (n : ℤ) ≠ 0 ∧ P.eval (n : ℤ) ∣ (n.factorial : ℤ) ∧
      (Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ ε := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [hzero rfl]; exact witnesses_one hε
  refine chebyshev_factor_witnesses (2 * m + 1) c (by omega) hc P (fun K _ hK_odd ↦ ?_) hε
  obtain ⟨j, rfl⟩ := hK_odd
  refine ⟨((2 * m + 1) * (2 * j + 1)).divisors.filter (fun d ↦ ¬ d ∣ 2 * j + 1),
    fun d hd ↦ ?_, hcomp j⟩
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 (by positivity)
  have hd_odd : Odd d := Odd.of_dvd_nat (Odd.mul ⟨m, rfl⟩ ⟨j, rfl⟩) hd.1.1
  have hd1 : d ≠ 1 := by rintro rfl; exact hd.2 (one_dvd _)
  have hd2 : d ≠ 2 := by rintro rfl; exact absurd hd_odd (by decide)
  exact ⟨hd.1.1, by rcases hc with rfl | rfl <;> omega⟩

public section

/-- For every `m : ℕ`, `U_m(X) ∈ ℤ[X]` belongs to $\mathcal{P}$. -/
theorem chebyshevU_inFactorialSet (m : ℕ) :
    InFactorialSet (Polynomial.Chebyshev.U ℤ (m : ℤ)) :=
  inFactorialSet_of_witnesses _ (chebyshevU_witnesses m (by norm_num : (0 : ℝ) < 1 / 2))

/-- For every `m : ℕ` and `0 < ε : ℝ`, infinitely many `n ≥ 1` satisfy `U_m(n) ≠ 0` and
`Nat.maxPrimeFac (U_m(n)).natAbs < n ^ ε`. -/
theorem chebyshevU_maxPrimeFac_lt_rpow (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ (Polynomial.Chebyshev.U ℤ (m : ℤ)).eval (n : ℤ) ≠ 0 ∧
      (Nat.maxPrimeFac ((Polynomial.Chebyshev.U ℤ (m : ℤ)).eval (n : ℤ)).natAbs : ℝ) <
        (n : ℝ) ^ ε} :=
  infinite_maxPrimeFac_lt_rpow_of_witnesses _ (chebyshevU_witnesses m hε)

/-- For every `m : ℕ`, `V_m(X) ∈ ℤ[X]` belongs to $\mathcal{P}$. -/
theorem chebyshevV_inFactorialSet (m : ℕ) :
    InFactorialSet (Polynomial.Chebyshev.V ℤ m) :=
  inFactorialSet_of_witnesses _ (chebyshevVW_witnesses m 2 (Or.inr rfl) _
    (chebyshevV_comp_T_eq_prod_invCyclotomicPoly m)
    (fun h ↦ by subst h; exact Polynomial.Chebyshev.V_zero ℤ) (by norm_num : (0 : ℝ) < 1 / 2))

/-- For every `m : ℕ` and `0 < ε : ℝ`, infinitely many `n ≥ 1` satisfy `V_m(n) ≠ 0` and
`Nat.maxPrimeFac (V_m(n)).natAbs < n ^ ε`. -/
theorem chebyshevV_maxPrimeFac_lt_rpow (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ (Polynomial.Chebyshev.V ℤ m).eval (n : ℤ) ≠ 0 ∧
      (Nat.maxPrimeFac ((Polynomial.Chebyshev.V ℤ m).eval (n : ℤ)).natAbs : ℝ) <
        (n : ℝ) ^ ε} :=
  infinite_maxPrimeFac_lt_rpow_of_witnesses _ (chebyshevVW_witnesses m 2 (Or.inr rfl) _
    (chebyshevV_comp_T_eq_prod_invCyclotomicPoly m)
    (fun h ↦ by subst h; exact Polynomial.Chebyshev.V_zero ℤ) hε)

/-- For every `m : ℕ`, `W_m(X) ∈ ℤ[X]` belongs to $\mathcal{P}$. -/
theorem chebyshevW_inFactorialSet (m : ℕ) :
    InFactorialSet (Polynomial.Chebyshev.W ℤ m) :=
  inFactorialSet_of_witnesses _ (chebyshevVW_witnesses m 1 (Or.inl rfl) _
    (fun j ↦ by simpa [one_mul] using chebyshevW_comp_T_eq_prod_invCyclotomicPoly m j)
    (fun h ↦ by subst h; exact Polynomial.Chebyshev.W_zero ℤ) (by norm_num : (0 : ℝ) < 1 / 2))

/-- For every `m : ℕ` and `0 < ε : ℝ`, infinitely many `n ≥ 1` satisfy `W_m(n) ≠ 0` and
`Nat.maxPrimeFac (W_m(n)).natAbs < n ^ ε`. -/
theorem chebyshevW_maxPrimeFac_lt_rpow (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ (Polynomial.Chebyshev.W ℤ m).eval (n : ℤ) ≠ 0 ∧
      (Nat.maxPrimeFac ((Polynomial.Chebyshev.W ℤ m).eval (n : ℤ)).natAbs : ℝ) <
        (n : ℝ) ^ ε} :=
  infinite_maxPrimeFac_lt_rpow_of_witnesses _ (chebyshevVW_witnesses m 1 (Or.inl rfl) _
    (fun j ↦ by simpa [one_mul] using chebyshevW_comp_T_eq_prod_invCyclotomicPoly m j)
    (fun h ↦ by subst h; exact Polynomial.Chebyshev.W_zero ℤ) hε)

end

end Papers.arxiv_2503_07793
