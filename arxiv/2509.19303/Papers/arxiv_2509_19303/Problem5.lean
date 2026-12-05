module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Bajnok, "Report on the 63rd Annual
   International Mathematical Olympiad", arXiv:2509.19303 (v1),
   https://arxiv.org/abs/2509.19303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# IMO 2022 Problem 5

Formalization under standard Lean axioms of Problem 5 (proposed by Belgium) and its solution
from Béla Bajnok, *Report on the 63rd Annual International Mathematical Olympiad*
(`arXiv:2509.19303v1`, `IMO2022toMathMag.tex`, lines 162–182).

## Problem Statement

Find all triples `(a, b, p)` of positive integers with `p` prime such that
`a ^ p = b.factorial + p`. The only solutions are `(2, 2, 2)` and `(3, 4, 3)`.

## Main Declarations

- `Papers.arxiv_2509_19303.lt_two_mul_of_pow_eq_factorial_add`: Any solution satisfies
  `b < 2 * p`.
- `Papers.arxiv_2509_19303.eq_two_or_lt_of_pow_eq_factorial_add`: Unless
  `(a, b, p) = (2, 2, 2)`, any solution satisfies `p < b`.
- `Papers.arxiv_2509_19303.eq_of_lt_of_lt_two_mul`: When `p < b < 2 * p`, any solution
  satisfies `a = p`.
- `Papers.arxiv_2509_19303.not_five_le_of_pow_eq_factorial_add`: No solution with `p < b` has
  `5 ≤ p`.
- `Papers.arxiv_2509_19303.imo2022_p5`: Full characterization of all positive integer triples
  `(a, b, p)` with `p` prime and `a ^ p = b.factorial + p`.

## Source Correspondence

- `IMO2022toMathMag.tex` (lines 162–163): Problem 5 statement (`imo2022_p5`).
- `IMO2022toMathMag.tex` (lines 169–173): Proof that `b < 2 * p` and that unless `a = b = p = 2`,
  `p < b` (`lt_two_mul_of_pow_eq_factorial_add`, `eq_two_or_lt_of_pow_eq_factorial_add`).
- `IMO2022toMathMag.tex` (lines 174–175): Proof that `a = p` when `p < b < 2 * p`
  (`eq_of_lt_of_lt_two_mul`).
- `IMO2022toMathMag.tex` (lines 177–181): Elimination of primes `p ≥ 5` via `(p + 1) ^ 2`
  divisibility (`not_five_le_of_pow_eq_factorial_add`) and conclusion for `p = 2, 3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_19303

private lemma add_pow_ge_of_two_le (b : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    b ^ p + p * b + 1 ≤ (b + 1) ^ p := by
  induction p, hp using Nat.le_induction with
  | base =>
    ring_nf
    omega
  | succ k hk ih =>
    have hmul :
        (b ^ k + k * b + 1) * (b + 1) =
          b ^ (k + 1) + (k + 1) * b + 1 + (b ^ k + k * b ^ 2) := by ring
    calc
      b ^ (k + 1) + (k + 1) * b + 1
        ≤ (b ^ k + k * b + 1) * (b + 1) := by omega
      _ ≤ (b + 1) ^ k * (b + 1) := Nat.mul_le_mul_right (b + 1) ih
      _ = (b + 1) ^ (k + 1) := by ring

private lemma factorial_le_pow_self (b : ℕ) : b.factorial ≤ b ^ b := by
  induction b with
  | zero => norm_num
  | succ n ih =>
    calc
      (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
      _ ≤ (n + 1) * n ^ n := Nat.mul_le_mul_left (n + 1) ih
      _ ≤ (n + 1) * (n + 1) ^ n :=
        Nat.mul_le_mul_left (n + 1) (Nat.pow_le_pow_left (Nat.le_succ n) n)
      _ = (n + 1) ^ (n + 1) := by ring

private lemma factorial_le_pow_pred {n : ℕ} (hn : 1 ≤ n) : n.factorial ≤ n ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : (k + 1) * (k + 1) ^ (k - 1) = (k + 1) ^ k := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    calc
      (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      _ ≤ (k + 1) * k ^ (k - 1) := Nat.mul_le_mul_left (k + 1) ih
      _ ≤ (k + 1) * (k + 1) ^ (k - 1) :=
        Nat.mul_le_mul_left (k + 1) (Nat.pow_le_pow_left (Nat.le_succ k) (k - 1))
      _ = (k + 1) ^ ((k + 1) - 1) := by simpa using hpow

private lemma add_factorial_le_pow_mul {p : ℕ} (hp : 2 ≤ p) :
    ∀ k : ℕ, k ≤ p - 1 → (p + k).factorial ≤ p ^ (2 * k + 1) * (p - 1 - k).factorial
  | 0, _ => by
    have hfac : p * (p - 1).factorial = p.factorial := Nat.mul_factorial_pred (by omega)
    simpa [Nat.pow_one] using hfac.ge
  | k + 1, hk => by
    have ih := add_factorial_le_pow_mul hp k (by omega)
    have hfac1 : (p + (k + 1)).factorial = (p + k + 1) * (p + k).factorial := by
      rw [show p + (k + 1) = (p + k) + 1 by omega, Nat.factorial_succ]
    have hfac2 : (p - 1 - k).factorial = (p - 1 - k) * (p - 1 - (k + 1)).factorial := by
      have hpred : (p - 1 - k) * (p - 1 - k - 1).factorial = (p - 1 - k).factorial :=
        Nat.mul_factorial_pred (by omega)
      rw [show p - 1 - (k + 1) = p - 1 - k - 1 by omega]
      exact hpred.symm
    have hpair : (p + k + 1) * (p - 1 - k) ≤ p ^ 2 := by
      rw [show p - 1 - k = p - (k + 1) by omega]
      zify [show k + 1 ≤ p by omega]
      nlinarith
    have hpow : p ^ (2 * (k + 1) + 1) = p ^ 2 * p ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, pow_add]
    calc
      (p + (k + 1)).factorial
        = (p + k + 1) * (p + k).factorial := hfac1
      _ ≤ (p + k + 1) * (p ^ (2 * k + 1) * (p - 1 - k).factorial) :=
          Nat.mul_le_mul_left _ ih
      _ = (p + k + 1) * (p - 1 - k) * p ^ (2 * k + 1) * (p - 1 - (k + 1)).factorial := by
          rw [hfac2]; ring
      _ ≤ p ^ 2 * p ^ (2 * k + 1) * (p - 1 - (k + 1)).factorial :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpair)
      _ = p ^ (2 * (k + 1) + 1) * (p - 1 - (k + 1)).factorial := by
          rw [hpow]

private lemma two_mul_sub_one_factorial_lt {p : ℕ} (hp : 2 ≤ p) :
    (2 * p - 1).factorial < p ^ (2 * p - 1) := by
  have hle := add_factorial_le_pow_mul hp (p - 2) (by omega)
  have h1 : p + (p - 2) = 2 * p - 2 := by omega
  have h2 : 2 * (p - 2) + 1 = 2 * p - 3 := by omega
  have h3 : p - 1 - (p - 2) = 1 := by omega
  rw [h1, h2, h3, Nat.factorial_one, mul_one] at hle
  have hfac : (2 * p - 1).factorial = (2 * p - 1) * (2 * p - 2).factorial := by
    have hpred : (2 * p - 1) * (2 * p - 1 - 1).factorial = (2 * p - 1).factorial :=
      Nat.mul_factorial_pred (by omega)
    rw [show 2 * p - 2 = 2 * p - 1 - 1 by omega]
    exact hpred.symm
  have hlt : 2 * p - 1 < p ^ 2 := by
    zify [show 1 ≤ 2 * p by omega]
    nlinarith
  have hpos : 0 < p ^ (2 * p - 3) := pow_pos (by omega) _
  have hpow : p ^ 2 * p ^ (2 * p - 3) = p ^ (2 * p - 1) := by
    rw [← pow_add, show 2 + (2 * p - 3) = 2 * p - 1 by omega]
  calc
    (2 * p - 1).factorial
      = (2 * p - 1) * (2 * p - 2).factorial := hfac
    _ ≤ (2 * p - 1) * p ^ (2 * p - 3) := Nat.mul_le_mul_left _ hle
    _ < p ^ 2 * p ^ (2 * p - 3) := Nat.mul_lt_mul_of_pos_right hlt hpos
    _ = p ^ (2 * p - 1) := hpow

private lemma mul_three_dvd_factorial {x y z b : ℕ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hzb : z ≤ b) :
    x * y * z ∣ b.factorial := by
  have hz_fac : z.factorial ∣ b.factorial := Nat.factorial_dvd_factorial hzb
  have hz_eq : z * (z - 1).factorial = z.factorial := Nat.mul_factorial_pred (by omega)
  have hy_fac : y.factorial ∣ (z - 1).factorial := Nat.factorial_dvd_factorial (by omega)
  have hy_eq : y * (y - 1).factorial = y.factorial := Nat.mul_factorial_pred (by omega)
  have hx_dvd : x ∣ (y - 1).factorial := Nat.dvd_factorial hx (by omega)
  have hxy_dvd : x * y ∣ y.factorial := by
    rw [← hy_eq, mul_comm y]
    exact mul_dvd_mul_right hx_dvd y
  have hxyz_dvd : x * y * z ∣ z.factorial := by
    rw [← hz_eq, mul_comm z]
    exact mul_dvd_mul_right (dvd_trans hxy_dvd hy_fac) z
  exact dvd_trans hxyz_dvd hz_fac

private lemma sq_add_one_dvd_factorial {p b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpb : p < b) :
    (p + 1) ^ 2 ∣ b.factorial := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hp_odd
  have hk_eq : (p + 1) / 2 = k + 1 := by omega
  have hdvd : 2 * (k + 1) * (p + 1) ∣ b.factorial :=
    mul_three_dvd_factorial (by omega) (by omega) (by omega) (by omega)
  have hsq : 2 * (k + 1) * (p + 1) = (p + 1) ^ 2 := by
    rw [show 2 * (k + 1) = p + 1 by omega, sq]
  rwa [hsq] at hdvd

/-- If `a`, `b`, `p` are positive integers with `p` prime and `a ^ p = b.factorial + p`, then
`b < 2 * p`. -/
theorem lt_two_mul_of_pow_eq_factorial_add {a b p : ℕ} (hp : p.Prime)
    (h : a ^ p = b.factorial + p) : b < 2 * p := by
  by_contra! h2p
  have hp2 : 2 ≤ p := hp.two_le
  have hdvd1 : p ∣ 2 * p := dvd_mul_left p 2
  have hdvd2 : p ∣ (2 * p - 1).factorial := Nat.dvd_factorial hp.pos (by omega)
  have hfac2p : (2 * p) * (2 * p - 1).factorial = (2 * p).factorial :=
    Nat.mul_factorial_pred (by omega)
  have hp2_fac2p : p ^ 2 ∣ (2 * p).factorial := by
    rw [← hfac2p, sq]
    exact mul_dvd_mul hdvd1 hdvd2
  have hp2_fac : p ^ 2 ∣ b.factorial :=
    dvd_trans hp2_fac2p (Nat.factorial_dvd_factorial h2p)
  have hp_fac : p ∣ b.factorial := dvd_trans (dvd_pow_self p (by norm_num)) hp2_fac
  have hp_ap : p ∣ a ^ p := by
    rw [h]
    exact dvd_add hp_fac dvd_rfl
  have hp_a : p ∣ a := hp.dvd_of_dvd_pow hp_ap
  have hp2_ap : p ^ 2 ∣ a ^ p :=
    dvd_trans (Nat.pow_dvd_pow p hp2) (pow_dvd_pow_of_dvd hp_a p)
  have hp2_p : p ^ 2 ∣ p := (Nat.dvd_add_right hp2_fac).mp (h ▸ hp2_ap)
  have hp2_le : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hp2_p
  nlinarith

/-- If `a`, `b`, `p` are positive integers with `p` prime and `a ^ p = b.factorial + p`, then
either `(a, b, p) = (2, 2, 2)` or `p < b`. -/
theorem eq_two_or_lt_of_pow_eq_factorial_add {a b p : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : p.Prime) (h : a ^ p = b.factorial + p) :
    (a = 2 ∧ b = 2 ∧ p = 2) ∨ p < b := by
  by_cases hpb : p < b
  · exact Or.inr hpb
  · have hbp : b ≤ p := Nat.le_of_not_lt hpb
    have hab : a ≤ b := by
      by_contra! hba
      have h1 : (b + 1) ^ p ≤ a ^ p := Nat.pow_le_pow_left hba p
      have h2 : b ^ p + p * b + 1 ≤ (b + 1) ^ p := add_pow_ge_of_two_le b hp.two_le
      have h3 : b.factorial ≤ b ^ b := factorial_le_pow_self b
      have h4 : b ^ b ≤ b ^ p := Nat.pow_le_pow_right hb hbp
      have h5 : p ≤ p * b := Nat.le_mul_of_pos_right p hb
      omega
    have ha1 : 1 < a := by
      by_contra! ha_le
      have ha_eq : a = 1 := by omega
      rw [ha_eq, one_pow] at h
      have hp2 := hp.two_le
      omega
    have ha_fac : a ∣ b.factorial := Nat.dvd_factorial ha hab
    have ha_ap : a ∣ a ^ p := dvd_pow_self a hp.ne_zero
    have ha_p : a ∣ p := (Nat.dvd_add_right ha_fac).mp (h ▸ ha_ap)
    have hap : a = p := (hp.eq_one_or_self_of_dvd a ha_p).resolve_left (by omega)
    have hbp_eq : b = p := le_antisymm hbp (hap ▸ hab)
    rw [hap, hbp_eq] at h
    by_cases hp2 : p = 2
    · exact Or.inl ⟨hap.trans hp2, hbp_eq.trans hp2, hp2⟩
    · exfalso
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hfac_le : p.factorial ≤ p ^ (p - 1) := factorial_le_pow_pred hp.pos
      have hp_le : p ≤ p ^ (p - 1) := by
        conv_lhs => rw [← Nat.pow_one p]
        exact Nat.pow_le_pow_right hp.pos (by omega)
      have hpos : 0 < p ^ (p - 1) := pow_pos hp.pos _
      have hlt : 2 * p ^ (p - 1) < p * p ^ (p - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hpos
      have hpow : p * p ^ (p - 1) = p ^ p := by
        rw [← pow_succ', show p - 1 + 1 = p by omega]
      omega

/-- If `a`, `b`, `p` are positive integers with `p` prime, `p < b < 2 * p`, and
`a ^ p = b.factorial + p`, then `a = p`. -/
theorem eq_of_lt_of_lt_two_mul {a b p : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hpb : p < b) (hb2p : b < 2 * p) (h : a ^ p = b.factorial + p) : a = p := by
  have hp_fac : p ∣ b.factorial := Nat.dvd_factorial hp.pos hpb.le
  have hp_ap : p ∣ a ^ p := by
    rw [h]
    exact dvd_add hp_fac dvd_rfl
  obtain ⟨q, rfl⟩ := hp.dvd_of_dvd_pow hp_ap
  have hq_pos : 0 < q := Nat.pos_of_mul_pos_left ha
  by_cases hqp : q < p
  · have hqb : q ≤ b := by omega
    have hq_fac : q ∣ b.factorial := Nat.dvd_factorial hq_pos hqb
    have hq_pq : q ∣ p * q := dvd_mul_left q p
    have hq_ap : q ∣ (p * q) ^ p := dvd_trans hq_pq (dvd_pow_self (p * q) hp.ne_zero)
    have hq_p : q ∣ p := (Nat.dvd_add_right hq_fac).mp (h ▸ hq_ap)
    have hq1 : q = 1 := (hp.eq_one_or_self_of_dvd q hq_p).resolve_right (by omega)
    rw [hq1, mul_one]
  · exfalso
    have hpq : p ≤ q := Nat.le_of_not_lt hqp
    have hp2_le : p ^ 2 ≤ p * q := by
      rw [sq]
      exact Nat.mul_le_mul_left p hpq
    have hp2p_le : p ^ (2 * p) ≤ (p * q) ^ p := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hp2_le p
    have hfac_le : b.factorial ≤ (2 * p - 1).factorial :=
      Nat.factorial_dvd_factorial (by omega) |> Nat.le_of_dvd (Nat.factorial_pos _)
    have hfac_lt : (2 * p - 1).factorial < p ^ (2 * p - 1) :=
      two_mul_sub_one_factorial_lt hp.two_le
    have hp_le : p ≤ p ^ (2 * p - 1) := by
      have hp2 := hp.two_le
      conv_lhs => rw [← Nat.pow_one p]
      exact Nat.pow_le_pow_right hp.pos (by omega)
    have hmul_le : 2 * p ^ (2 * p - 1) ≤ p * p ^ (2 * p - 1) :=
      Nat.mul_le_mul_right _ hp.two_le
    have hpow : p * p ^ (2 * p - 1) = p ^ (2 * p) := by
      have hp2 := hp.two_le
      rw [← pow_succ', show 2 * p - 1 + 1 = 2 * p by omega]
    omega

/-- No prime `p ≥ 5` satisfies `p ^ p = b.factorial + p` with `p < b`. -/
theorem not_five_le_of_pow_eq_factorial_add {b p : ℕ} (hp : p.Prime)
    (hpb : p < b) (h : p ^ p = b.factorial + p) : ¬ 5 ≤ p := by
  intro hp5
  have hsq_dvd : (p + 1) ^ 2 ∣ b.factorial := sq_add_one_dvd_factorial hp hp5 hpb
  have hsq_zdvd : ((p + 1 : ℤ) ^ 2) ∣ (b.factorial : ℤ) := by
    exact_mod_cast hsq_dvd
  have hsub_eq : (p : ℤ) ^ p - (p : ℤ) = (b.factorial : ℤ) := by
    zify at h
    omega
  let f : ℕ → ℤ := fun m => (p + 1 : ℤ) ^ m * (-1 : ℤ) ^ (p - m) * (p.choose m : ℤ)
  have hexp : (p : ℤ) ^ p = ∑ m ∈ Finset.range (p + 1), f m := by
    have hp_eq : (p : ℤ) = (p + 1 : ℤ) + (-1 : ℤ) := by ring
    rw [hp_eq, add_pow]
  have hsplit :
      ∑ m ∈ Finset.range (p + 1), f m =
        (∑ m ∈ Finset.range (p - 1), f (m + 2)) + f 1 + f 0 := by
    have hp_succ : p + 1 = (p - 1 + 1) + 1 := by omega
    rw [hp_succ, Finset.sum_range_succ', Finset.sum_range_succ']
  have hsum_dvd : ((p + 1 : ℤ) ^ 2) ∣ ∑ m ∈ Finset.range (p - 1), f (m + 2) := by
    refine Finset.dvd_sum fun m _ => ?_
    dsimp only [f]
    rw [add_comm m 2, pow_add]
    simp only [mul_assoc]
    exact dvd_mul_right _ _
  have hf0 : f 0 = -1 := by
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    dsimp only [f]
    simp [hp_odd.neg_one_pow]
  have hf1 : f 1 = (p + 1 : ℤ) * (p : ℤ) := by
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have hp1_even : Even (p - 1) := by
      obtain ⟨k, hk⟩ := hp_odd
      exact ⟨k, by omega⟩
    dsimp only [f]
    simp [hp1_even.neg_one_pow]
  have hrem_dvd : ((p + 1 : ℤ) ^ 2) ∣ ((p : ℤ) - 1) * ((p : ℤ) + 1) := by
    have hid :
        (p : ℤ) ^ p - (p : ℤ) =
          (∑ m ∈ Finset.range (p - 1), f (m + 2)) + ((p : ℤ) - 1) * ((p : ℤ) + 1) := by
      rw [hexp, hsplit, hf0, hf1]
      ring
    rw [← hsub_eq, hid] at hsq_zdvd
    exact (Int.dvd_add_right hsum_dvd).mp hsq_zdvd
  have hp1_dvd : (p + 1 : ℤ) ∣ (p : ℤ) - 1 := by
    rw [sq] at hrem_dvd
    exact (mul_dvd_mul_iff_right (by omega)).mp hrem_dvd
  have hp1_le : (p + 1 : ℤ) ≤ (p : ℤ) - 1 := Int.le_of_dvd (by omega) hp1_dvd
  omega

/-- **IMO 2022 Problem 5**: The only triples `(a, b, p)` of positive integers with `p` prime such
that `a ^ p = b.factorial + p` are `(2, 2, 2)` and `(3, 4, 3)`. -/
theorem imo2022_p5 (a b p : ℕ) (ha : 0 < a) (hb : 0 < b) (hp : p.Prime) :
    a ^ p = b.factorial + p ↔ (a = 2 ∧ b = 2 ∧ p = 2) ∨ (a = 3 ∧ b = 4 ∧ p = 3) := by
  constructor
  · intro h
    rcases eq_two_or_lt_of_pow_eq_factorial_add ha hb hp h with h222 | hpb
    · exact Or.inl h222
    · have hb2p : b < 2 * p := lt_two_mul_of_pow_eq_factorial_add hp h
      have hap : a = p := eq_of_lt_of_lt_two_mul ha hp hpb hb2p h
      rw [hap] at h
      have hp5 : ¬ 5 ≤ p := not_five_le_of_pow_eq_factorial_add hp hpb h
      have hp2 : 2 ≤ p := hp.two_le
      interval_cases p
      · have hb3 : b = 3 := by omega
        rw [hb3] at h
        exact absurd h (by decide)
      · have hb45 : b = 4 ∨ b = 5 := by omega
        rcases hb45 with rfl | rfl
        · exact Or.inr ⟨hap, rfl, rfl⟩
        · exact absurd h (by decide)
      · exact absurd hp (by decide)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

end Papers.arxiv_2509_19303

end
