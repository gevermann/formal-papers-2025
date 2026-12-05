module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jovan Mikić, "On a New Congruence in the
   Catalan Triangle", arXiv:2503.05013, https://arxiv.org/abs/2503.05013. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05013.MainFormula

import Mathlib.Tactic.Ring

/-!
# Divisibility of the Alternating Catalan Triangle Convolution by $\binom{2n}{n}$

This module formalizes divisibility of the alternating Catalan triangle convolution $S(2n, m)$
by the central binomial coefficient $\binom{2n}{n}$ for all $n \ge 0$ and $m \ge 1$ from
Jovan Mikić's *"On a New Congruence in the Catalan Triangle"* (`arXiv:2503.05013`). All results
are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_05013.theorem3_first_part`: divisibility of `catalanAltSum n 1` by
  $\binom{2n}{n}$ for all $n \in \mathbb{N}$.
- `Papers.arxiv_2503_05013.centralBinom_dvd_mSum_one`,
  `Papers.arxiv_2503_05013.centralBinom_dvd_mSum_succ`: divisibility of
  `mSum catalanKernel (2 * n) j (t + 1) 0` by $\binom{2n}{n}$ for all $n, j, t \in \mathbb{N}$.
- `Papers.arxiv_2503_05013.theorem3_dvd`: divisibility of `catalanAltSum n m` by
  $\binom{2n}{n}$ for all $n \in \mathbb{N}$ and $m \ge 1$.
- `Papers.arxiv_2503_05013.centralBinom_two_dvd_catalanAltSum_two_one`,
  `Papers.arxiv_2503_05013.catalanAltSum_two_one_quot`,
  `Papers.arxiv_2503_05013.catalanAltSum_two_two_dvd_witness`,
  `Papers.arxiv_2503_05013.theorem2_and_theorem3_joint_witness`: concrete evaluation, quotient,
  and joint non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:2503.05013`, Sections 1 and 6):
  - Section `\label{s:6.2}`, Eqs. (46)–(47): `theorem3_first_part`.
  - Section `\label{s:6.6}`, Eqs. (56)–(69): `centralBinom_dvd_mSum_one`,
    `centralBinom_dvd_mSum_succ`.
  - Theorem `\label{t:3}`: `theorem3_dvd`.
  - Concrete divisibility and joint non-vacuity witnesses:
    `centralBinom_two_dvd_catalanAltSum_two_one`, `catalanAltSum_two_one_quot`,
    `catalanAltSum_two_two_dvd_witness`, `theorem2_and_theorem3_joint_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_05013

open PaperLib

/-! ### First Part: Divisibility at $m = 1$ -/

private lemma add_one_mul_two_mul_add_one_dvd_poly_mul_choose (n : ℕ) :
    (n + 1) * (2 * n + 1) ∣ (2 * n ^ 2 + n + 1) * (3 * n).choose n := by
  have hpoly :
      (2 * n ^ 2 + n + 1) * (3 * n).choose n =
        n ^ 2 * (2 * (3 * n).choose n) + (n + 1) * ((2 * n + 1) * Nat.raneyCatalan 3 n) := by
    rw [Nat.two_mul_add_one_mul_raneyCatalan_three]
    ring
  rw [hpoly]
  refine dvd_add (dvd_mul_of_dvd_right (prop2_dvd n) _) ?_
  rw [← mul_assoc]
  exact dvd_mul_right _ _

/-- Divisibility of the alternating Catalan triangle convolution at $m = 1$ by the central
binomial coefficient $\binom{2n}{n}$ for all $n \in \mathbb{N}$. -/
theorem theorem3_first_part (n : ℕ) : ((2 * n).choose n : ℤ) ∣ catalanAltSum n 1 := by
  obtain ⟨k, hk⟩ := add_one_mul_two_mul_add_one_dvd_poly_mul_choose n
  have hkz :
      (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1) * ((3 * n).choose n : ℤ) =
        (((n : ℤ) + 1) * (2 * (n : ℤ) + 1)) * (k : ℤ) := by
    exact_mod_cast hk
  have hcat : ((n : ℤ) + 1) * (catalan n : ℤ) = ((2 * n).choose n : ℤ) := by
    have h := succ_mul_catalan_eq_centralBinom n
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    exact_mod_cast h
  have hraney : (2 * (n : ℤ) + 1) * (Nat.raneyCatalan 3 n : ℤ) = ((3 * n).choose n : ℤ) := by
    exact_mod_cast Nat.two_mul_add_one_mul_raneyCatalan_three n
  have hmul :
      (((n : ℤ) + 1) * (2 * (n : ℤ) + 1)) * catalanAltSum n 1 =
        (((n : ℤ) + 1) * (2 * (n : ℤ) + 1)) *
          (((2 * n).choose n : ℤ) * ((-1 : ℤ) ^ n * (k : ℤ))) := by
    calc
      (((n : ℤ) + 1) * (2 * (n : ℤ) + 1)) * catalanAltSum n 1
        = (((n : ℤ) + 1) * (2 * (n : ℤ) + 1)) *
            ((-1 : ℤ) ^ n * (Nat.raneyCatalan 3 n : ℤ) * (catalan n : ℤ) *
              (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1)) := by
            rw [theorem1_int]
      _ = (-1 : ℤ) ^ n * ((2 * (n : ℤ) + 1) * (Nat.raneyCatalan 3 n : ℤ)) *
            (((n : ℤ) + 1) * (catalan n : ℤ)) * (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1) := by ring
      _ = (-1 : ℤ) ^ n * ((3 * n).choose n : ℤ) * ((2 * n).choose n : ℤ) *
            (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1) := by rw [hraney, hcat]
      _ = (-1 : ℤ) ^ n * ((2 * n).choose n : ℤ) *
            ((2 * (n : ℤ) ^ 2 + (n : ℤ) + 1) * ((3 * n).choose n : ℤ)) := by ring
      _ = (-1 : ℤ) ^ n * ((2 * n).choose n : ℤ) *
            ((((n : ℤ) + 1) * (2 * (n : ℤ) + 1)) * (k : ℤ)) := by rw [hkz]
      _ = (((n : ℤ) + 1) * (2 * (n : ℤ) + 1)) *
            (((2 * n).choose n : ℤ) * ((-1 : ℤ) ^ n * (k : ℤ))) := by ring
  have hne : ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) ≠ 0 := mul_ne_zero (by omega) (by omega)
  exact ⟨(-1 : ℤ) ^ n * (k : ℤ), mul_left_cancel₀ hne hmul⟩

/-! ### Second Part: Divisibility of $M$-Sums and $S(2n, m)$ -/

private lemma add_add_one_mul_tCoeffNat {n t : ℕ} (ht : t ≤ n) :
    (n + t + 1) * tCoeffNat n t = (2 * n + t).choose t * (2 * n).choose (n + t) := by
  have hnat : (2 * n + 1) * tCoeffNat n t =
      (2 * n + t).choose t * (2 * n + 1).choose (n + t + 1) := by
    rw [tCoeffNat_def]
    exact Nat.mul_div_cancel' (two_mul_add_one_dvd_tCoeff_num n t ht)
  have hc : (2 * n + 1).choose (n + t + 1) * (n + t + 1) =
      (2 * n + 1) * (2 * n).choose (n + t) :=
    (Nat.add_one_mul_choose_eq (2 * n) (n + t)).symm
  refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (2 * n)) ?_
  calc
    (2 * n + 1) * ((n + t + 1) * tCoeffNat n t)
      = (n + t + 1) * ((2 * n + 1) * tCoeffNat n t) := by ring
    _ = (n + t + 1) * ((2 * n + t).choose t * (2 * n + 1).choose (n + t + 1)) := by rw [hnat]
    _ = (2 * n + t).choose t * ((2 * n + 1).choose (n + t + 1) * (n + t + 1)) := by ring
    _ = (2 * n + t).choose t * ((2 * n + 1) * (2 * n).choose (n + t)) := by rw [hc]
    _ = (2 * n + 1) * ((2 * n + t).choose t * (2 * n).choose (n + t)) := by ring

private lemma choose_prod_eq_60 (n j u : ℕ) :
    (3 * n).choose (2 * n) * (2 * n).choose j * (2 * n - j).choose u =
      (3 * n).choose (n + (j + u)) * (n + (j + u)).choose n * (j + u).choose j := by
  have hsym3n : (3 * n).choose (2 * n) = (3 * n).choose n :=
    Nat.choose_symm_of_eq_add (by omega : 3 * n = 2 * n + n)
  have h1 : (2 * n).choose (j + u) * (j + u).choose j =
      (2 * n).choose j * (2 * n - j).choose u := by
    have h := Nat.choose_mul (n := 2 * n) (k := j + u) (s := j) (Nat.le_add_right j u)
    rwa [Nat.add_sub_cancel_left] at h
  have h2 : (3 * n).choose (n + (j + u)) * (n + (j + u)).choose n =
      (3 * n).choose n * (2 * n).choose (j + u) := by
    have h := Nat.choose_mul (n := 3 * n) (k := n + (j + u)) (s := n) (Nat.le_add_right n (j + u))
    rwa [show 3 * n - n = 2 * n by omega, Nat.add_sub_cancel_left] at h
  calc
    (3 * n).choose (2 * n) * (2 * n).choose j * (2 * n - j).choose u
      = (3 * n).choose n * ((2 * n).choose j * (2 * n - j).choose u) := by rw [hsym3n]; ring
    _ = (3 * n).choose n * ((2 * n).choose (j + u) * (j + u).choose j) := by rw [← h1]
    _ = ((3 * n).choose n * (2 * n).choose (j + u)) * (j + u).choose j := by ring
    _ = (3 * n).choose (n + (j + u)) * (n + (j + u)).choose n * (j + u).choose j := by rw [← h2]

private lemma choose_prod_eq_61 (n t : ℕ) :
    (2 * n).choose (n + t) * (n + t).choose n = (2 * n).choose n * n.choose t := by
  have h := Nat.choose_mul (n := 2 * n) (k := n + t) (s := n) (Nat.le_add_right n t)
  rwa [show 2 * n - n = n by omega, Nat.add_sub_cancel_left] at h

private lemma choose_three_mul_step {n t : ℕ} (ht : t ≤ 2 * n) :
    (n + t + 1) * (3 * n).choose (n + t + 1) = (2 * n - t) * (3 * n).choose (n + t) := by
  have h := Nat.choose_succ_right_eq (3 * n) (n + t)
  have hsub : 3 * n - (n + t) = 2 * n - t := by omega
  rw [hsub] at h
  rw [mul_comm (n + t + 1), h, mul_comm]

private lemma centralBinom_dvd_mSum_one_term {n j u : ℕ} (hju : j + u ≤ n) :
    ((2 * n).choose n : ℤ) ∣
      ((2 * n).choose j : ℤ) * (((2 * n - j).choose u : ℤ) *
        mSum catalanKernel (2 * n) (j + u) 0 0) := by
  set t := j + u
  have ht : t ≤ n := hju
  have ht2n : t ≤ 2 * n := by omega
  obtain ⟨q₁, hq₁⟩ := prop4_dvd n t
  obtain ⟨q₂, hq₂⟩ := remark1_dvd n t
  let N₁ : ℤ := (-1 : ℤ) ^ n * (q₁ : ℤ) * (n.choose t : ℤ) * (t.choose j : ℤ)
  let N₂ : ℤ := (n : ℤ) * (-1 : ℤ) ^ n * (q₂ : ℤ) * (n.choose t : ℤ) * (t.choose j : ℤ)
  have hq₁z : (2 * (n : ℤ) + 1) * (q₁ : ℤ) =
      ((3 * n).choose (n + t) : ℤ) * ((2 * n + t).choose (2 * n) : ℤ) := by
    exact_mod_cast hq₁.symm
  have hq₂z : (2 * (n : ℤ) + 1) * (q₂ : ℤ) =
      ((3 * n).choose (n + t + 1) : ℤ) * ((2 * n + t).choose (2 * n) : ℤ) := by
    exact_mod_cast hq₂.symm
  have hstepz :
      ((n : ℤ) + (t : ℤ) + 1) * ((3 * n).choose (n + t + 1) : ℤ) =
        (2 * (n : ℤ) - (t : ℤ)) * ((3 * n).choose (n + t) : ℤ) := by
    have h : (((n + t + 1) * (3 * n).choose (n + t + 1) : ℕ) : ℤ) =
        (((2 * n - t) * (3 * n).choose (n + t) : ℕ) : ℤ) :=
      congrArg Nat.cast (choose_three_mul_step ht2n)
    push_cast [ht2n] at h
    exact h
  have hraney : (2 * (n : ℤ) + 1) * (Nat.raneyCatalan 3 n : ℤ) = ((3 * n).choose (2 * n) : ℤ) := by
    have hsym : (3 * n).choose n = (3 * n).choose (2 * n) :=
      Nat.choose_symm_of_eq_add (by omega : 3 * n = n + 2 * n)
    have h := Nat.two_mul_add_one_mul_raneyCatalan_three n
    rw [hsym] at h
    exact_mod_cast h
  have htcoeff : ((n : ℤ) + (t : ℤ) + 1) * (tCoeffNat n t : ℤ) =
      ((2 * n + t).choose t : ℤ) * ((2 * n).choose (n + t) : ℤ) := by
    exact_mod_cast add_add_one_mul_tCoeffNat ht
  have h60 : ((3 * n).choose (2 * n) : ℤ) * ((2 * n).choose j : ℤ) * ((2 * n - j).choose u : ℤ) =
      ((3 * n).choose (n + t) : ℤ) * ((n + t).choose n : ℤ) * (t.choose j : ℤ) := by
    exact_mod_cast choose_prod_eq_60 n j u
  have h61 : ((2 * n).choose (n + t) : ℤ) * ((n + t).choose n : ℤ) =
      ((2 * n).choose n : ℤ) * (n.choose t : ℤ) := by
    exact_mod_cast choose_prod_eq_61 n t
  have hsym_t : ((2 * n + t).choose (2 * n) : ℤ) = ((2 * n + t).choose t : ℤ) := by
    exact_mod_cast Nat.choose_symm_add (a := 2 * n) (b := t)
  have hL :
      (((n : ℤ) + (t : ℤ) + 1) * (2 * (n : ℤ) + 1)) *
          (((2 * n).choose j : ℤ) * (((2 * n - j).choose u : ℤ) *
            mSum catalanKernel (2 * n) t 0 0)) =
        (-1 : ℤ) ^ n * ((3 * n).choose (n + t) : ℤ) * ((2 * n).choose n : ℤ) *
          (n.choose t : ℤ) * (t.choose j : ℤ) * ((2 * n + t).choose t : ℤ) *
          (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (t : ℤ) * ((n : ℤ) - 1)) := by
    rw [lemma1_mSum_eq_tCoeff ht]
    calc
      (((n : ℤ) + (t : ℤ) + 1) * (2 * (n : ℤ) + 1)) *
          (((2 * n).choose j : ℤ) * (((2 * n - j).choose u : ℤ) *
            ((-1 : ℤ) ^ n * (Nat.raneyCatalan 3 n : ℤ) * (tCoeffNat n t : ℤ) *
              (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (t : ℤ) * ((n : ℤ) - 1)))))
        = (-1 : ℤ) ^ n *
            (((2 * (n : ℤ) + 1) * (Nat.raneyCatalan 3 n : ℤ)) *
              ((2 * n).choose j : ℤ) * ((2 * n - j).choose u : ℤ)) *
            (((n : ℤ) + (t : ℤ) + 1) * (tCoeffNat n t : ℤ)) *
            (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (t : ℤ) * ((n : ℤ) - 1)) := by ring
      _ = (-1 : ℤ) ^ n *
            (((3 * n).choose (2 * n) : ℤ) * ((2 * n).choose j : ℤ) * ((2 * n - j).choose u : ℤ)) *
            (((2 * n + t).choose t : ℤ) * ((2 * n).choose (n + t) : ℤ)) *
            (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (t : ℤ) * ((n : ℤ) - 1)) := by
            rw [hraney, htcoeff]
      _ = (-1 : ℤ) ^ n *
            (((3 * n).choose (n + t) : ℤ) * ((n + t).choose n : ℤ) * (t.choose j : ℤ)) *
            (((2 * n + t).choose t : ℤ) * ((2 * n).choose (n + t) : ℤ)) *
            (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (t : ℤ) * ((n : ℤ) - 1)) := by
            rw [h60]
      _ = (-1 : ℤ) ^ n * ((3 * n).choose (n + t) : ℤ) *
            (((2 * n).choose (n + t) : ℤ) * ((n + t).choose n : ℤ)) *
            (t.choose j : ℤ) * ((2 * n + t).choose t : ℤ) *
            (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (t : ℤ) * ((n : ℤ) - 1)) := by ring
      _ = (-1 : ℤ) ^ n * ((3 * n).choose (n + t) : ℤ) *
            (((2 * n).choose n : ℤ) * (n.choose t : ℤ)) *
            (t.choose j : ℤ) * ((2 * n + t).choose t : ℤ) *
            (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (t : ℤ) * ((n : ℤ) - 1)) := by rw [h61]
      _ = (-1 : ℤ) ^ n * ((3 * n).choose (n + t) : ℤ) * ((2 * n).choose n : ℤ) *
            (n.choose t : ℤ) * (t.choose j : ℤ) * ((2 * n + t).choose t : ℤ) *
            (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (t : ℤ) * ((n : ℤ) - 1)) := by ring
  have hR :
      (((n : ℤ) + (t : ℤ) + 1) * (2 * (n : ℤ) + 1)) * (((2 * n).choose n : ℤ) * (N₁ + N₂)) =
        (-1 : ℤ) ^ n * ((3 * n).choose (n + t) : ℤ) * ((2 * n).choose n : ℤ) *
          (n.choose t : ℤ) * (t.choose j : ℤ) * ((2 * n + t).choose t : ℤ) *
          (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (t : ℤ) * ((n : ℤ) - 1)) := by
    have hpoly :
        ((n : ℤ) + (t : ℤ) + 1) + (n : ℤ) * (2 * (n : ℤ) - (t : ℤ)) =
          2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (t : ℤ) * ((n : ℤ) - 1) := by ring
    calc
      (((n : ℤ) + (t : ℤ) + 1) * (2 * (n : ℤ) + 1)) * (((2 * n).choose n : ℤ) * (N₁ + N₂))
        = ((2 * n).choose n : ℤ) * (-1 : ℤ) ^ n * (n.choose t : ℤ) * (t.choose j : ℤ) *
            (((n : ℤ) + (t : ℤ) + 1) * ((2 * (n : ℤ) + 1) * (q₁ : ℤ)) +
              (n : ℤ) * (((n : ℤ) + (t : ℤ) + 1) * ((2 * (n : ℤ) + 1) * (q₂ : ℤ)))) := by
            simp only [N₁, N₂]
            ring
      _ = ((2 * n).choose n : ℤ) * (-1 : ℤ) ^ n * (n.choose t : ℤ) * (t.choose j : ℤ) *
            (((n : ℤ) + (t : ℤ) + 1) *
                (((3 * n).choose (n + t) : ℤ) * ((2 * n + t).choose (2 * n) : ℤ)) +
              (n : ℤ) * (((n : ℤ) + (t : ℤ) + 1) *
                (((3 * n).choose (n + t + 1) : ℤ) * ((2 * n + t).choose (2 * n) : ℤ)))) := by
            rw [hq₁z, hq₂z]
      _ = ((2 * n).choose n : ℤ) * (-1 : ℤ) ^ n * (n.choose t : ℤ) * (t.choose j : ℤ) *
            ((2 * n + t).choose (2 * n) : ℤ) *
            (((n : ℤ) + (t : ℤ) + 1) * ((3 * n).choose (n + t) : ℤ) +
              (n : ℤ) * (((n : ℤ) + (t : ℤ) + 1) * ((3 * n).choose (n + t + 1) : ℤ))) := by ring
      _ = ((2 * n).choose n : ℤ) * (-1 : ℤ) ^ n * (n.choose t : ℤ) * (t.choose j : ℤ) *
            ((2 * n + t).choose t : ℤ) *
            (((n : ℤ) + (t : ℤ) + 1) * ((3 * n).choose (n + t) : ℤ) +
              (n : ℤ) * ((2 * (n : ℤ) - (t : ℤ)) * ((3 * n).choose (n + t) : ℤ))) := by
            rw [hsym_t, hstepz]
      _ = (-1 : ℤ) ^ n * ((3 * n).choose (n + t) : ℤ) * ((2 * n).choose n : ℤ) *
            (n.choose t : ℤ) * (t.choose j : ℤ) * ((2 * n + t).choose t : ℤ) *
            (((n : ℤ) + (t : ℤ) + 1) + (n : ℤ) * (2 * (n : ℤ) - (t : ℤ))) := by ring
      _ = (-1 : ℤ) ^ n * ((3 * n).choose (n + t) : ℤ) * ((2 * n).choose n : ℤ) *
            (n.choose t : ℤ) * (t.choose j : ℤ) * ((2 * n + t).choose t : ℤ) *
            (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (t : ℤ) * ((n : ℤ) - 1)) := by rw [hpoly]
  have hne : ((n : ℤ) + (t : ℤ) + 1) * (2 * (n : ℤ) + 1) ≠ 0 :=
    mul_ne_zero (by omega) (by omega)
  exact ⟨N₁ + N₂, mul_left_cancel₀ hne (hL.trans hR.symm)⟩

/-- Divisibility of `mSum catalanKernel (2 * n) j 1 0` by the central binomial coefficient
$\binom{2n}{n}$ for all $n, j \in \mathbb{N}$. -/
theorem centralBinom_dvd_mSum_one (n j : ℕ) :
    ((2 * n).choose n : ℤ) ∣ mSum catalanKernel (2 * n) j 1 0 := by
  by_cases hj : j ≤ n
  · rw [mSum_succ]
    have hhalf : (2 * n - 2 * j) / 2 = n - j := by omega
    rw [hhalf, Finset.mul_sum]
    refine Finset.dvd_sum fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    exact centralBinom_dvd_mSum_one_term (by omega : j + u ≤ n)
  · rw [mSum_eq_zero_of_lt (by omega : 2 * n < 2 * j)]
    exact dvd_zero _

/-- Divisibility of `mSum catalanKernel (2 * n) j (t + 1) 0` by the central binomial
coefficient $\binom{2n}{n}$ for all $n, j, t \in \mathbb{N}$. -/
theorem centralBinom_dvd_mSum_succ (n j t : ℕ) :
    ((2 * n).choose n : ℤ) ∣ mSum catalanKernel (2 * n) j (t + 1) 0 := by
  induction t generalizing j with
  | zero => exact centralBinom_dvd_mSum_one n j
  | succ t ih =>
    rw [mSum_succ]
    refine dvd_mul_of_dvd_right (Finset.dvd_sum fun u _ ↦ ?_) _
    exact dvd_mul_of_dvd_right (ih (j + u)) _

/-- Divisibility of the alternating Catalan triangle convolution `catalanAltSum n m` by the
central binomial coefficient $\binom{2n}{n}$ for all $n \in \mathbb{N}$ and $m \ge 1$. -/
theorem theorem3_dvd (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ((2 * n).choose n : ℤ) ∣ catalanAltSum n m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact theorem3_first_part n
  · have hm' : m - 1 = (m - 2) + 1 := by omega
    rw [catalanAltSum_eq_mSum_zero n hm, hm']
    exact centralBinom_dvd_mSum_succ n 0 (m - 2)

/-! ### Concrete Witnesses and Joint Non-Vacuity Checks -/

/-- Concrete divisibility witness at $n = 2$, $m = 1$: $\binom{4}{2} \mid S(4, 1)$. -/
theorem centralBinom_two_dvd_catalanAltSum_two_one :
    ((2 * 2).choose 2 : ℤ) ∣ catalanAltSum 2 1 :=
  theorem3_first_part 2

/-- Concrete quotient verification at $n = 2$, $m = 1$: $\binom{4}{2} = 6$, $S(4, 1) = 66$,
$6 \mid 66$, and $S(4, 1) = \binom{4}{2} \cdot 11$. -/
theorem catalanAltSum_two_one_quot :
    ((2 * 2).choose 2 : ℤ) = 6 ∧ catalanAltSum 2 1 = 66 ∧ (6 : ℤ) ∣ 66 ∧
      catalanAltSum 2 1 = ((2 * 2).choose 2 : ℤ) * 11 := by
  refine ⟨by decide, catalanAltSum_two_one, ⟨11, by decide⟩, ?_⟩
  rw [catalanAltSum_two_one]
  decide

/-- Simultaneous divisibility witness at $n = 2$, $m = 2$: both $C_2^{(3)} = 3$ and
$\binom{4}{2} = 6$ divide $S(4, 2) = 1152$. -/
theorem catalanAltSum_two_two_dvd_witness :
    (Nat.raneyCatalan 3 2 : ℤ) ∣ catalanAltSum 2 2 ∧
      ((2 * 2).choose 2 : ℤ) ∣ catalanAltSum 2 2 :=
  ⟨theorem2_dvd 2 (by decide), theorem3_dvd 2 (by decide)⟩

/-- Joint non-vacuity witness showing that the hypotheses of both main divisibility results are
simultaneously satisfied with $1 \le m$, $2 \le n$, and $S(2n, m) \ne 0$. -/
theorem theorem2_and_theorem3_joint_witness :
    ∃ n m : ℕ, 1 ≤ m ∧ 2 ≤ n ∧ (Nat.raneyCatalan 3 n : ℤ) ∣ catalanAltSum n m ∧
      ((2 * n).choose n : ℤ) ∣ catalanAltSum n m ∧ catalanAltSum n m ≠ 0 :=
  ⟨2, 2, by decide, by decide, theorem2_dvd 2 (by decide), theorem3_dvd 2 (by decide), by
    rw [catalanAltSum_two_two]
    decide⟩

end Papers.arxiv_2503_05013
