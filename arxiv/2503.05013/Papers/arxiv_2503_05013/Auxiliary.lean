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

public import PaperLib.Combinatorics.Enumerative.BallotPath.SlopeBallot

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Auxiliary Binomial Divisibilities and the Coefficients $T(n, j)$

This module formalizes the auxiliary coefficients $T(n, j)$ and the binomial divisibility
relations from Jovan Mikić's *"On a New Congruence in the Catalan Triangle"* (`arXiv:2503.05013`).

## Main declarations

- `Papers.arxiv_2503_05013.tCoeff`, `Papers.arxiv_2503_05013.tCoeffNat`,
  `Papers.arxiv_2503_05013.tCoeff_def`, `Papers.arxiv_2503_05013.tCoeffNat_def`,
  `Papers.arxiv_2503_05013.tCoeff_zero_zero`, `Papers.arxiv_2503_05013.tCoeffNat_zero_zero`,
  `Papers.arxiv_2503_05013.tCoeff_zero_right`, `Papers.arxiv_2503_05013.tCoeffNat_zero_right`,
  `Papers.arxiv_2503_05013.tCoeff_eq_zero_of_lt`,
  `Papers.arxiv_2503_05013.tCoeffNat_eq_zero_of_lt`: the rational and natural-number
  definitions of $T(n, j)$ together with boundary evaluations and vanishing beyond the diagonal.
- `Papers.arxiv_2503_05013.two_mul_add_one_dvd_tCoeff_num`,
  `Papers.arxiv_2503_05013.prop1_isInt`, `Papers.arxiv_2503_05013.cast_tCoeffNat_eq_tCoeff`,
  `Papers.arxiv_2503_05013.mul_tCoeffNat_eq`, `Papers.arxiv_2503_05013.prop1_eq_div`:
  integrality of $T(n, j)$ for $j \le n$ and the alternate closed form for $n \ge 1$.
- `Papers.arxiv_2503_05013.prop2_dvd`, `Papers.arxiv_2503_05013.prop2_isInt`,
  `Papers.arxiv_2503_05013.prop3_dvd`, `Papers.arxiv_2503_05013.prop4_dvd`,
  `Papers.arxiv_2503_05013.prop5_dvd`, `Papers.arxiv_2503_05013.remark1_dvd`:
  auxiliary divisibility properties involving $(n + 1)(2n + 1)$ and $(2n + 1)$.
- `Papers.arxiv_2503_05013.tCoeffNat_two_one`, `Papers.arxiv_2503_05013.tCoeff_two_one`,
  `Papers.arxiv_2503_05013.prop2_quot_three`: concrete evaluation witnesses.

## Source correspondence

- `main.tex`:
  - Section `\label{s:1}` and Section `\label{s:5.2}`: `tCoeff`, `tCoeffNat`,
    `tCoeff_zero_zero`, `tCoeffNat_zero_zero`, `tCoeff_zero_right`, `tCoeffNat_zero_right`,
    `tCoeff_eq_zero_of_lt`, `tCoeffNat_eq_zero_of_lt`, `two_mul_add_one_dvd_tCoeff_num`,
    `prop1_isInt`, `cast_tCoeffNat_eq_tCoeff`, `mul_tCoeffNat_eq`, `prop1_eq_div`.
  - Section `\label{s:3}` and Section `\label{s:6.1}`: `prop2_dvd`, `prop2_isInt`.
  - Section `\label{s:3}` and Section `\label{s:6.3}`: `prop3_dvd`.
  - Section `\label{s:3}` and Section `\label{s:6.4}`: `prop4_dvd`.
  - Section `\label{s:3}` and Section `\label{s:6.5}`:
    `prop5_dvd`, `remark1_dvd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_05013

/-! ### The Coefficients $T(n, j)$ -/

/-- The auxiliary rational coefficient
$T(n, j) = \frac{1}{2n + 1} \binom{2n + j}{j} \binom{2n + 1}{n + j + 1}$. -/
def tCoeff (n j : ℕ) : ℚ :=
  ((2 * n + j).choose j : ℚ) * ((2 * n + 1).choose (n + j + 1) : ℚ) / (2 * n + 1 : ℚ)

/-- The natural-number truncated quotient
$\left\lfloor \frac{1}{2n + 1} \binom{2n + j}{j} \binom{2n + 1}{n + j + 1} \right\rfloor$,
which agrees with `tCoeff n j` whenever `j ≤ n` (and in fact for all `n, j`). -/
def tCoeffNat (n j : ℕ) : ℕ :=
  ((2 * n + j).choose j * (2 * n + 1).choose (n + j + 1)) / (2 * n + 1)

/-- Definitional unfolding lemma for `tCoeff`. -/
theorem tCoeff_def (n j : ℕ) :
    tCoeff n j =
      ((2 * n + j).choose j : ℚ) * ((2 * n + 1).choose (n + j + 1) : ℚ) / (2 * n + 1 : ℚ) :=
  rfl

/-- Definitional unfolding lemma for `tCoeffNat`. -/
theorem tCoeffNat_def (n j : ℕ) :
    tCoeffNat n j = ((2 * n + j).choose j * (2 * n + 1).choose (n + j + 1)) / (2 * n + 1) :=
  rfl

/-- Base evaluation $T(0, 0) = 1$ in $\mathbb{Q}$. -/
@[simp]
theorem tCoeff_zero_zero : tCoeff 0 0 = 1 := by
  rw [tCoeff_def]
  norm_num

/-- Base evaluation $T(0, 0) = 1$ in $\mathbb{N}$. -/
@[simp]
theorem tCoeffNat_zero_zero : tCoeffNat 0 0 = 1 := by
  rw [tCoeffNat_def]
  decide

private lemma two_mul_add_one_choose_succ (n : ℕ) :
    (2 * n + 1).choose (n + 1) = (2 * n + 1) * catalan n := by
  have h1 := Nat.add_one_mul_choose_eq (2 * n) n
  have h2 : (n + 1) * catalan n = (2 * n).choose n := by
    rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
  have hmul : (n + 1) * (2 * n + 1).choose (n + 1) = (n + 1) * ((2 * n + 1) * catalan n) := by
    calc
      (n + 1) * (2 * n + 1).choose (n + 1)
        = (2 * n + 1).choose (n + 1) * (n + 1) := mul_comm _ _
      _ = (2 * n + 1) * (2 * n).choose n := h1.symm
      _ = (2 * n + 1) * ((n + 1) * catalan n) := by rw [h2]
      _ = (n + 1) * ((2 * n + 1) * catalan n) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hmul

/-- At $j = 0$, $T(n, 0)$ equals the $n$-th Catalan number over $\mathbb{Q}$. -/
theorem tCoeff_zero_right (n : ℕ) : tCoeff n 0 = (catalan n : ℚ) := by
  rw [tCoeff_def, add_zero, Nat.choose_zero_right, add_zero, two_mul_add_one_choose_succ]
  have hne : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hne]

/-- At $j = 0$, `tCoeffNat n 0` equals the $n$-th Catalan number. -/
theorem tCoeffNat_zero_right (n : ℕ) : tCoeffNat n 0 = catalan n := by
  rw [tCoeffNat_def, add_zero, Nat.choose_zero_right, add_zero, one_mul,
    two_mul_add_one_choose_succ, Nat.mul_div_cancel_left _ (Nat.succ_pos (2 * n))]

/-- For $n < j$, the rational coefficient $T(n, j)$ vanishes. -/
theorem tCoeff_eq_zero_of_lt {n j : ℕ} (h : n < j) : tCoeff n j = 0 := by
  rw [tCoeff_def, Nat.choose_eq_zero_of_lt (by omega : 2 * n + 1 < n + j + 1)]
  simp

/-- For $n < j$, the natural-number coefficient `tCoeffNat n j` vanishes. -/
theorem tCoeffNat_eq_zero_of_lt {n j : ℕ} (h : n < j) : tCoeffNat n j = 0 := by
  rw [tCoeffNat_def, Nat.choose_eq_zero_of_lt (by omega : 2 * n + 1 < n + j + 1),
    mul_zero, Nat.zero_div]

private lemma prop1_mul_identity {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    n * ((2 * n + j).choose j * (2 * n + 1).choose (n + j + 1)) =
      (2 * n + 1) * (n.choose j * (2 * n + j).choose (n - 1)) := by
  have h1 : (n + j + 1) * (2 * n + 1).choose (n + j + 1) =
      (2 * n + 1) * (2 * n).choose (n + j) := by
    have h := Nat.add_one_mul_choose_eq (2 * n) (n + j)
    linarith
  have h2 : (2 * n + j).choose j * (2 * n).choose (n + j) =
      (2 * n + j).choose (n + j) * n.choose j := by
    have hsym1 : (2 * n + j).choose (2 * n) = (2 * n + j).choose j := Nat.choose_symm_add
    have hcm := Nat.choose_mul (n := 2 * n + j) (k := 2 * n) (s := n + j) (by omega)
    have hsub1 : 2 * n + j - (n + j) = n := by omega
    have hsub2 : 2 * n - (n + j) = n - j := by omega
    rw [hsym1, hsub1, hsub2, Nat.choose_symm hj] at hcm
    exact hcm
  have h3 : (n + j + 1) * (2 * n + j).choose (n - 1) =
      n * (2 * n + j).choose (n + j) := by
    have hsym2 : (2 * n + j).choose (n - 1) = (2 * n + j).choose (n + j + 1) :=
      Nat.choose_symm_of_eq_add (by omega)
    have hsr := Nat.choose_succ_right_eq (2 * n + j) (n + j)
    have hsub3 : 2 * n + j - (n + j) = n := by omega
    rw [hsub3] at hsr
    rw [hsym2]
    linarith
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (n + j))
  calc
    (n + j + 1) * (n * ((2 * n + j).choose j * (2 * n + 1).choose (n + j + 1)))
      = n * ((2 * n + j).choose j * ((n + j + 1) * (2 * n + 1).choose (n + j + 1))) := by ring
    _ = n * ((2 * n + j).choose j * ((2 * n + 1) * (2 * n).choose (n + j))) := by rw [h1]
    _ = (2 * n + 1) * (n * ((2 * n + j).choose j * (2 * n).choose (n + j))) := by ring
    _ = (2 * n + 1) * (n * ((2 * n + j).choose (n + j) * n.choose j)) := by rw [h2]
    _ = (2 * n + 1) * ((n * (2 * n + j).choose (n + j)) * n.choose j) := by ring
    _ = (2 * n + 1) * (((n + j + 1) * (2 * n + j).choose (n - 1)) * n.choose j) := by rw [← h3]
    _ = (n + j + 1) * ((2 * n + 1) * (n.choose j * (2 * n + j).choose (n - 1))) := by ring

private lemma coprime_two_mul_add_one_self (n : ℕ) : Nat.Coprime (2 * n + 1) n := by
  have h1 : 2 * n + 1 = (n + 1) + n := by omega
  have h2 : n + 1 = 1 + n := by omega
  rw [h1, Nat.coprime_add_self_left, h2, Nat.coprime_add_self_left]
  exact Nat.coprime_one_left n

/-- For $j \le n$, the integer $2n + 1$ divides the numerator
$\binom{2n + j}{j} \binom{2n + 1}{n + j + 1}$ of $T(n, j)$. -/
theorem two_mul_add_one_dvd_tCoeff_num (n j : ℕ) (hj : j ≤ n) :
    2 * n + 1 ∣ (2 * n + j).choose j * (2 * n + 1).choose (n + j + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine (coprime_two_mul_add_one_self n).dvd_of_dvd_mul_left ?_
    rw [prop1_mul_identity hn hj]
    exact dvd_mul_right _ _

/-- For $j \le n$, the rational coefficient `tCoeff n j` equals the cast of `tCoeffNat n j`. -/
theorem cast_tCoeffNat_eq_tCoeff {n j : ℕ} (hj : j ≤ n) :
    (tCoeffNat n j : ℚ) = tCoeff n j := by
  have hdvd := two_mul_add_one_dvd_tCoeff_num n j hj
  have hnat : (2 * n + 1) * tCoeffNat n j =
      (2 * n + j).choose j * (2 * n + 1).choose (n + j + 1) := by
    rw [tCoeffNat_def]
    exact Nat.mul_div_cancel' hdvd
  have hq : ((2 * n + 1 : ℕ) : ℚ) * (tCoeffNat n j : ℚ) =
      (((2 * n + j).choose j * (2 * n + 1).choose (n + j + 1) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  have hne : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  rw [tCoeff_def]
  push_cast at hq
  field_simp [hne]
  linarith

/-- For $j \le n$, `tCoeff n j` is an integer. -/
theorem prop1_isInt (n j : ℕ) (hj : j ≤ n) : ∃ z : ℤ, (z : ℚ) = tCoeff n j :=
  ⟨(tCoeffNat n j : ℤ), by simpa using cast_tCoeffNat_eq_tCoeff hj⟩

/-- Multiplicative identity $n \cdot T(n, j) = \binom{n}{j} \binom{2n + j}{n - 1}$ in
$\mathbb{N}$ for $1 \le n$ and $j \le n$. -/
theorem mul_tCoeffNat_eq {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    n * tCoeffNat n j = n.choose j * (2 * n + j).choose (n - 1) := by
  have hdvd := two_mul_add_one_dvd_tCoeff_num n j hj
  have hnat : (2 * n + 1) * tCoeffNat n j =
      (2 * n + j).choose j * (2 * n + 1).choose (n + j + 1) := by
    rw [tCoeffNat_def]
    exact Nat.mul_div_cancel' hdvd
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (2 * n))
  calc
    (2 * n + 1) * (n * tCoeffNat n j)
      = n * ((2 * n + 1) * tCoeffNat n j) := by ring
    _ = n * ((2 * n + j).choose j * (2 * n + 1).choose (n + j + 1)) := by rw [hnat]
    _ = (2 * n + 1) * (n.choose j * (2 * n + j).choose (n - 1)) :=
        prop1_mul_identity hn hj

/-- Rational closed form $T(n, j) = \frac{1}{n} \binom{n}{j} \binom{2n + j}{n - 1}$ for
$1 \le n$ and $j \le n$. -/
theorem prop1_eq_div {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    tCoeff n j = ((n.choose j : ℚ) * ((2 * n + j).choose (n - 1) : ℚ)) / (n : ℚ) := by
  rw [← cast_tCoeffNat_eq_tCoeff hj]
  have hq : (n : ℚ) * (tCoeffNat n j : ℚ) =
      ((n.choose j : ℚ) * ((2 * n + j).choose (n - 1) : ℚ)) := by
    exact_mod_cast mul_tCoeffNat_eq hn hj
  have hne : (n : ℚ) ≠ 0 := by positivity
  field_simp [hne]
  linarith

/-! ### Auxiliary Divisibilities -/

/-- For every $n \in \mathbb{N}$, $(n + 1)(2n + 1) \mid 2 \binom{3n}{n}$. -/
theorem prop2_dvd (n : ℕ) : (n + 1) * (2 * n + 1) ∣ 2 * (3 * n).choose n := by
  have hdvd1 : n + 1 ∣ 2 * (3 * n).choose n := by
    have hcop1 : Nat.Coprime (n + 1) n := by
      rw [add_comm n 1, Nat.coprime_add_self_left]
      exact Nat.coprime_one_left n
    refine hcop1.dvd_of_dvd_mul_left ?_
    have hsr := Nat.choose_succ_right_eq (3 * n) n
    have hsub : 3 * n - n = 2 * n := by omega
    rw [hsub] at hsr
    have heq : n * (2 * (3 * n).choose n) = (3 * n).choose (n + 1) * (n + 1) := by
      linarith
    rw [heq]
    exact dvd_mul_left _ _
  have hdvd2 : 2 * n + 1 ∣ 2 * (3 * n).choose n :=
    dvd_mul_of_dvd_right (PaperLib.Nat.two_mul_add_one_dvd_three_mul_choose n) 2
  have hcop : Nat.Coprime (n + 1) (2 * n + 1) := by
    have h1 : 2 * n + 1 = (n + 1) + n := by omega
    have h2 : n + 1 = 1 + n := by omega
    rw [h1, Nat.coprime_self_add_right, h2, Nat.coprime_add_self_left]
    exact Nat.coprime_one_left n
  exact hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2

/-- For every $n \in \mathbb{N}$, $\frac{2 \binom{3n}{n}}{(n + 1)(2n + 1)}$ is an integer. -/
theorem prop2_isInt (n : ℕ) :
    ∃ z : ℤ, (z : ℚ) = (2 * ((3 * n).choose n : ℚ)) / (((n : ℚ) + 1) * (2 * (n : ℚ) + 1)) := by
  obtain ⟨k, hk⟩ := prop2_dvd n
  refine ⟨(k : ℤ), ?_⟩
  have h : (((n + 1) * (2 * n + 1) * k : ℕ) : ℚ) = ((2 * (3 * n).choose n : ℕ) : ℚ) := by
    exact_mod_cast hk.symm
  push_cast at h
  have hq : ((k : ℤ) : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) =
      2 * ((3 * n).choose n : ℚ) := by
    push_cast
    rw [← h]
    ring
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hn2 : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hn1, hn2]
  exact hq

/-- For all $n, t \in \mathbb{N}$, $2n + 1 \mid t \binom{2n + t}{t}$. -/
theorem prop3_dvd (n t : ℕ) : 2 * n + 1 ∣ t * (2 * n + t).choose t := by
  cases t with
  | zero =>
    rw [zero_mul]
    exact dvd_zero _
  | succ s =>
    have hsr := Nat.choose_succ_right_eq (2 * n + (s + 1)) s
    have hsub : 2 * n + (s + 1) - s = 2 * n + 1 := by omega
    rw [hsub] at hsr
    have heq : (s + 1) * (2 * n + (s + 1)).choose (s + 1) =
        (2 * n + 1) * (2 * n + (s + 1)).choose s := by
      linarith
    rw [heq]
    exact dvd_mul_right _ _

private lemma two_mul_add_one_dvd_sub_mul_choose (n t : ℕ) (ht : t ≤ 2 * n) :
    2 * n + 1 ∣ (2 * n + 1 - t) * (2 * n + t).choose (2 * n) := by
  rw [← Int.natCast_dvd_natCast]
  have hle : t ≤ 2 * n + 1 := by omega
  have hsym : (2 * n + t).choose (2 * n) = (2 * n + t).choose t := Nat.choose_symm_add
  have hprop3 : ((2 * n + 1 : ℕ) : ℤ) ∣ ((t * (2 * n + t).choose t : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (prop3_dvd n t)
  have heqZ :
      (((2 * n + 1 - t) * (2 * n + t).choose (2 * n) : ℕ) : ℤ) =
        ((2 * n + 1 : ℕ) : ℤ) * ((2 * n + t).choose (2 * n) : ℤ) -
          ((t * (2 * n + t).choose t : ℕ) : ℤ) := by
    rw [hsym]
    push_cast [hle]
    ring
  rw [heqZ]
  exact dvd_sub (dvd_mul_right _ _) hprop3

/-- For all $n, t \in \mathbb{N}$, $2n + 1 \mid \binom{3n}{n + t} \binom{2n + t}{2n}$. -/
theorem prop4_dvd (n t : ℕ) :
    2 * n + 1 ∣ (3 * n).choose (n + t) * (2 * n + t).choose (2 * n) := by
  rcases lt_or_ge (2 * n) t with ht | ht
  · rw [Nat.choose_eq_zero_of_lt (by omega : 3 * n < n + t), zero_mul]
    exact dvd_zero _
  · have hcop : Nat.Coprime (2 * n + 1) (3 * n + 1) := by
      have h1 : 3 * n + 1 = (2 * n + 1) + n := by omega
      rw [h1, Nat.coprime_self_add_right]
      exact coprime_two_mul_add_one_self n
    refine hcop.dvd_of_dvd_mul_left ?_
    have hcm := Nat.choose_mul_succ_eq (3 * n) (n + t)
    have hsub : 3 * n + 1 - (n + t) = 2 * n + 1 - t := by omega
    rw [hsub] at hcm
    have hprod :
        (3 * n + 1) * ((3 * n).choose (n + t) * (2 * n + t).choose (2 * n)) =
          (3 * n + 1).choose (n + t) * ((2 * n + 1 - t) * (2 * n + t).choose (2 * n)) := by
      calc
        (3 * n + 1) * ((3 * n).choose (n + t) * (2 * n + t).choose (2 * n))
          = ((3 * n).choose (n + t) * (3 * n + 1)) * (2 * n + t).choose (2 * n) := by ring
        _ = ((3 * n + 1).choose (n + t) * (2 * n + 1 - t)) * (2 * n + t).choose (2 * n) := by
            rw [hcm]
        _ = (3 * n + 1).choose (n + t) * ((2 * n + 1 - t) * (2 * n + t).choose (2 * n)) := by
            ring
    rw [hprod]
    exact dvd_mul_of_dvd_right (two_mul_add_one_dvd_sub_mul_choose n t ht) _

/-- For all $n, t \in \mathbb{N}$, $2n + 1 \mid \binom{3n + 1}{n + t + 1} \binom{2n + t}{2n}$. -/
theorem prop5_dvd (n t : ℕ) :
    2 * n + 1 ∣ (3 * n + 1).choose (n + t + 1) * (2 * n + t).choose (2 * n) := by
  rcases lt_or_ge (2 * n) t with ht | ht
  · rw [Nat.choose_eq_zero_of_lt (by omega : 3 * n + 1 < n + t + 1), zero_mul]
    exact dvd_zero _
  · have hcop : Nat.Coprime (2 * n + 1) (3 * n + 2) := by
      have h1 : 3 * n + 2 = (2 * n + 1) + (n + 1) := by omega
      have h2 : 2 * n + 1 = n + (n + 1) := by omega
      rw [h1, Nat.coprime_self_add_right, h2, Nat.coprime_add_self_left,
        Nat.coprime_self_add_right]
      exact Nat.coprime_one_right n
    refine hcop.dvd_of_dvd_mul_left ?_
    have hcm := Nat.choose_mul_succ_eq (3 * n + 1) (n + t + 1)
    have hsub : 3 * n + 1 + 1 - (n + t + 1) = 2 * n + 1 - t := by omega
    rw [hsub] at hcm
    have hprod :
        (3 * n + 2) * ((3 * n + 1).choose (n + t + 1) * (2 * n + t).choose (2 * n)) =
          (3 * n + 2).choose (n + t + 1) * ((2 * n + 1 - t) * (2 * n + t).choose (2 * n)) := by
      calc
        (3 * n + 2) * ((3 * n + 1).choose (n + t + 1) * (2 * n + t).choose (2 * n))
          = ((3 * n + 1).choose (n + t + 1) * (3 * n + 1 + 1)) *
              (2 * n + t).choose (2 * n) := by ring
        _ = ((3 * n + 1 + 1).choose (n + t + 1) * (2 * n + 1 - t)) *
              (2 * n + t).choose (2 * n) := by rw [hcm]
        _ = (3 * n + 2).choose (n + t + 1) *
              ((2 * n + 1 - t) * (2 * n + t).choose (2 * n)) := by ring
    rw [hprod]
    exact dvd_mul_of_dvd_right (two_mul_add_one_dvd_sub_mul_choose n t ht) _

/-- For all $n, t \in \mathbb{N}$, $2n + 1 \mid \binom{3n}{n + t + 1} \binom{2n + t}{2n}$. -/
theorem remark1_dvd (n t : ℕ) :
    2 * n + 1 ∣ (3 * n).choose (n + t + 1) * (2 * n + t).choose (2 * n) := by
  have hpascal : (3 * n + 1).choose (n + t + 1) =
      (3 * n).choose (n + t) + (3 * n).choose (n + t + 1) :=
    Nat.choose_succ_succ' (3 * n) (n + t)
  have hsum :
      (3 * n + 1).choose (n + t + 1) * (2 * n + t).choose (2 * n) =
        (3 * n).choose (n + t) * (2 * n + t).choose (2 * n) +
          (3 * n).choose (n + t + 1) * (2 * n + t).choose (2 * n) := by
    rw [hpascal, add_mul]
  have h5 := prop5_dvd n t
  rw [hsum] at h5
  exact (Nat.dvd_add_right (prop4_dvd n t)).mp h5

/-! ### Concrete Evaluation Witnesses -/

/-- Concrete evaluation witness: `tCoeffNat 2 1 = 5`. -/
theorem tCoeffNat_two_one : tCoeffNat 2 1 = 5 := by
  rw [tCoeffNat_def]
  decide

/-- Concrete evaluation witness: `tCoeff 2 1 = 5`. -/
theorem tCoeff_two_one : tCoeff 2 1 = 5 := by
  rw [← cast_tCoeffNat_eq_tCoeff (n := 2) (j := 1) (by decide), tCoeffNat_two_one]
  norm_num

/-- Concrete evaluation witness at $n = 3$ for the quotient $\frac{2\binom{3n}{n}}{(n+1)(2n+1)}$. -/
theorem prop2_quot_three : 2 * (3 * 3).choose 3 / ((3 + 1) * (2 * 3 + 1)) = 6 := by
  decide

end Papers.arxiv_2503_05013
