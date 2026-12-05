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

public import PaperLib.Combinatorics.Enumerative.Narayana
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sun Numbers, Narayana Numbers, and Generalized Sun Polynomials

This module formalizes the classical combinatorial sequences, polynomial families, and algebraic
identities introduced by Z.-W. Sun and recalled in the introduction of Li and Wang
(`arXiv:2507.04653v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_04653.sunNumber`: Sun's integer sequence
  $w(n, k) = \binom{n - 1}{k - 1}\binom{n + k}{k} - \binom{n}{k}\binom{n + k}{k - 1}$ for
  $n, k \ge 1$ (and $0$ when $n = 0$ or $k = 0$), together with its cleared-denominator and
  rational formulas $\frac{1}{k}\binom{n - 1}{k - 1}\binom{n + k}{k - 1}$, nonnegativity, and
  Catalan diagonal specialization $w(n, n) = C_n$.
* `Papers.arxiv_2507_04653.sunNumber_eq_sum_narayanaNumber` and
  `Papers.arxiv_2507_04653.narayanaNumber_eq_sum_sunNumber`: mutual binomial transforms between
  $w(n, k)$ and the canonical Narayana numbers `Nat.narayanaNumber`
  ($N(n, k) = \frac{1}{n}\binom{n}{k}\binom{n}{k - 1}$).
* `Papers.arxiv_2507_04653.odd_sum_sunNumber_of_pos`,
  `Papers.arxiv_2507_04653.odd_sum_ringChoose_sunNumber`,
  `Papers.arxiv_2507_04653.not_odd_sum_sunNumber_zero`, and
  `Papers.arxiv_2507_04653.odd_sum_ringChoose_sunNumber_zero`: oddness of
  $\sum_{k=0}^{2b} w(n, k + 1)$ for all $n \ge 1$ and $b \in \mathbb{N}$ (and for all
  $n, b \in \mathbb{N}$ via polynomial binomial coefficients `Ring.choose`).
* `Papers.arxiv_2507_04653.sunPoly`, `Papers.arxiv_2507_04653.littleSchroederPoly`, and
  `Papers.arxiv_2507_04653.genSunPoly`: Sun's polynomials $w_n(x)$, the little Schröder
  polynomials $s_n(x)$, and Sun's generalized polynomials $w_k^{(\alpha)}(x)$, along with
  $w_n(x) = s_n(x)$, $w_n(-1 - x) = (-1)^{n - 1} w_n(x)$, $(2x + 1) \mid w_{2j}(x)$, and
  $(2x + 1)\sum_{k=1}^n k(k+1)(2k+1)(-1)^{n-k} w_k(x)^2 = n(n+1)(n+2) w_n(x) w_{n+1}(x)$.

## Source correspondence

* Abstract & Section 1, lines 83–156 and 185 of `arXiv:2507.04653v1`: definitions of $w(n, k)$,
  $N(n, k)$, $(x)_n$, $w_n(x)$, $s_n(x)$, $w_n^{(\alpha)}(x)$, and the classical identities and
  divisibility properties recalled in the introduction.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_04653

open Finset Polynomial PaperLib

/-! ### Sun numbers $w(n, k)$ and Catalan diagonal specialization -/

/-- Sun's integer sequence $w(n, k)$, defined for $n, k \ge 1$ by the denominator-free formula
$\binom{n - 1}{k - 1}\binom{n + k}{k} - \binom{n}{k}\binom{n + k}{k - 1}$ and set to $0$ when
$n = 0$ or $k = 0$. -/
def sunNumber (n k : ℕ) : ℤ :=
  if n = 0 ∨ k = 0 then 0
  else ((n - 1).choose (k - 1) : ℤ) * ((n + k).choose k : ℤ) -
    (n.choose k : ℤ) * ((n + k).choose (k - 1) : ℤ)

/-- Unfolding equation for `sunNumber`. -/
theorem sunNumber_def (n k : ℕ) :
    sunNumber n k =
      if n = 0 ∨ k = 0 then 0
      else ((n - 1).choose (k - 1) : ℤ) * ((n + k).choose k : ℤ) -
        (n.choose k : ℤ) * ((n + k).choose (k - 1) : ℤ) :=
  rfl

/-- Explicit binomial difference formula for `sunNumber n k` when $1 \le n$ and $1 \le k$. -/
theorem sunNumber_of_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    sunNumber n k =
      ((n - 1).choose (k - 1) : ℤ) * ((n + k).choose k : ℤ) -
        (n.choose k : ℤ) * ((n + k).choose (k - 1) : ℤ) := by
  rw [sunNumber_def]
  split_ifs with h
  · lia
  · rfl

@[simp, grind =]
theorem sunNumber_zero_left (k : ℕ) : sunNumber 0 k = 0 := by
  simp [sunNumber]

@[simp, grind =]
theorem sunNumber_zero_right (n : ℕ) : sunNumber n 0 = 0 := by
  simp [sunNumber]

/-- Formula for `sunNumber (n + 1) (k + 1)` without natural subtraction. -/
theorem sunNumber_succ_succ (n k : ℕ) :
    sunNumber (n + 1) (k + 1) =
      (n.choose k : ℤ) * ((n + k + 2).choose (k + 1) : ℤ) -
        ((n + 1).choose (k + 1) : ℤ) * ((n + k + 2).choose k : ℤ) := by
  rw [sunNumber_of_pos (by lia) (by lia)]
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- `sunNumber n k` vanishes whenever $n < k$. -/
theorem sunNumber_eq_zero_of_lt {n k : ℕ} (h : n < k) : sunNumber n k = 0 := by
  rw [sunNumber_def]
  split_ifs with h0
  · rfl
  · push Not at h0
    have h1 : (n - 1).choose (k - 1) = 0 := Nat.choose_eq_zero_of_lt (by lia)
    have h2 : n.choose k = 0 := Nat.choose_eq_zero_of_lt h
    simp [h1, h2]

@[simp, grind =]
theorem sunNumber_succ_one (n : ℕ) : sunNumber (n + 1) 1 = 1 := by
  rw [sunNumber_succ_succ]
  simp

/-- For $1 \le n$, $w(n, 1) = 1$. -/
theorem sunNumber_one_right {n : ℕ} (hn : 1 ≤ n) : sunNumber n 1 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact sunNumber_succ_one m

/-- Cleared-denominator identity $k \, w(n, k) = \binom{n - 1}{k - 1}\binom{n + k}{k - 1}$ for
$1 \le n$ and $1 \le k$. -/
theorem mul_sunNumber {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (k : ℤ) * sunNumber n k =
      ((n - 1).choose (k - 1) : ℤ) * ((n + k).choose (k - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [sunNumber_succ_succ]
  have h1 : (((m + j + 2).choose (j + 1) : ℤ) * (j + 1 : ℤ)) =
      ((m + j + 2).choose j : ℤ) * (m + 2 : ℤ) := by
    have hnat := Nat.choose_succ_right_eq (m + j + 2) j
    have hsub : m + j + 2 - j = m + 2 := by lia
    rw [hsub] at hnat
    exact_mod_cast hnat
  have h2 : (((m + 1).choose (j + 1) : ℤ) * (j + 1 : ℤ)) =
      (m + 1 : ℤ) * (m.choose j : ℤ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hrw : m + 1 + (j + 1) = m + j + 2 := by lia
  rw [hrw]
  calc
    ((j : ℤ) + 1) * ((m.choose j : ℤ) * ((m + j + 2).choose (j + 1) : ℤ) -
        ((m + 1).choose (j + 1) : ℤ) * ((m + j + 2).choose j : ℤ))
      = (m.choose j : ℤ) * (((m + j + 2).choose (j + 1) : ℤ) * ((j : ℤ) + 1)) -
          (((m + 1).choose (j + 1) : ℤ) * ((j : ℤ) + 1)) * ((m + j + 2).choose j : ℤ) := by ring
    _ = (m.choose j : ℤ) * (((m + j + 2).choose j : ℤ) * ((m : ℤ) + 2)) -
          (((m : ℤ) + 1) * (m.choose j : ℤ)) * ((m + j + 2).choose j : ℤ) := by rw [h1, h2]
    _ = (m.choose j : ℤ) * ((m + j + 2).choose j : ℤ) := by ring

/-- Exact natural-number divisibility $k \mid \binom{n - 1}{k - 1}\binom{n + k}{k - 1}$ for
$1 \le n$ and $1 \le k$. -/
theorem dvd_choose_mul_choose_sunNumber {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    k ∣ (n - 1).choose (k - 1) * (n + k).choose (k - 1) := by
  have hkpos : (0 : ℤ) < k := by exact_mod_cast hk
  have hmul := mul_sunNumber hn hk
  have hnonneg : 0 ≤ sunNumber n k := by
    have hprod : (0 : ℤ) ≤ ((n - 1).choose (k - 1) : ℤ) * ((n + k).choose (k - 1) : ℤ) := by
      positivity
    exact nonneg_of_mul_nonneg_right (hmul.symm ▸ hprod) hkpos
  rw [← Int.ofNat_dvd]
  refine ⟨sunNumber n k, ?_⟩
  push_cast
  exact hmul.symm

/-- `sunNumber n k` is nonnegative for all $n, k \in \mathbb{N}$. -/
theorem sunNumber_nonneg (n k : ℕ) : 0 ≤ sunNumber n k := by
  by_cases hn : n = 0
  · subst hn; simp
  · by_cases hk : k = 0
    · subst hk; simp
    · have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hk' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hkpos : (0 : ℤ) < k := by exact_mod_cast hk'
      have hprod : (0 : ℤ) ≤ ((n - 1).choose (k - 1) : ℤ) * ((n + k).choose (k - 1) : ℤ) := by
        positivity
      exact nonneg_of_mul_nonneg_right (mul_sunNumber hn' hk' ▸ hprod) hkpos

/-- Exact rational formula $w(n, k) = \frac{1}{k}\binom{n - 1}{k - 1}\binom{n + k}{k - 1}$ for
$1 \le n$ and $1 \le k$. -/
theorem cast_sunNumber_rat {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (sunNumber n k : ℚ) =
      (1 / (k : ℚ)) * ((n - 1).choose (k - 1) : ℚ) * ((n + k).choose (k - 1) : ℚ) := by
  have hkne : (k : ℚ) ≠ 0 := by positivity
  have hmul : (k : ℚ) * (sunNumber n k : ℚ) =
      ((n - 1).choose (k - 1) : ℚ) * ((n + k).choose (k - 1) : ℚ) := by
    exact_mod_cast mul_sunNumber hn hk
  calc
    (sunNumber n k : ℚ) = (1 / (k : ℚ)) * ((k : ℚ) * (sunNumber n k : ℚ)) := by
      field_simp
    _ = (1 / (k : ℚ)) * ((n - 1).choose (k - 1) : ℚ) * ((n + k).choose (k - 1) : ℚ) := by
      rw [hmul, mul_assoc]

/-- Cleared Catalan identity $(n + 1) w(n, n) = \binom{2n}{n}$ for $1 \le n$. -/
theorem succ_mul_sunNumber_diag {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℤ) + 1) * sunNumber n n = ((2 * n).choose n : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hmul := mul_sunNumber (n := m + 1) (k := m + 1) (by lia) (by lia)
  simp only [Nat.add_sub_cancel, Nat.choose_self, Int.ofNat_one, one_mul] at hmul
  have hrw : m + 1 + (m + 1) = 2 * (m + 1) := by lia
  rw [hrw] at hmul
  have habs : ((2 * (m + 1)).choose (m + 1) : ℤ) * (m + 1 : ℤ) =
      ((2 * (m + 1)).choose m : ℤ) * (m + 2 : ℤ) := by
    have hnat := Nat.choose_succ_right_eq (2 * (m + 1)) m
    have hsub : 2 * (m + 1) - m = m + 2 := by lia
    rw [hsub] at hnat
    exact_mod_cast hnat
  have hne : ((m + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  calc
    ((m + 1 : ℕ) : ℤ) * ((((m + 1 : ℕ) : ℤ) + 1) * sunNumber (m + 1) (m + 1))
      = (((m + 1 : ℕ) : ℤ) + 1) * (((m + 1 : ℕ) : ℤ) * sunNumber (m + 1) (m + 1)) := by ring
    _ = (((m + 1 : ℕ) : ℤ) + 1) * ((2 * (m + 1)).choose m : ℤ) := by rw [hmul]
    _ = ((2 * (m + 1)).choose m : ℤ) * (m + 2 : ℤ) := by push_cast; ring
    _ = ((2 * (m + 1)).choose (m + 1) : ℤ) * (m + 1 : ℤ) := habs.symm
    _ = ((m + 1 : ℕ) : ℤ) * ((2 * (m + 1)).choose (m + 1) : ℤ) := by push_cast; ring

/-- Diagonal specialization $w(n, n) = C_n$ to the Catalan numbers for $1 \le n$. -/
theorem sunNumber_diag_eq_catalan {n : ℕ} (hn : 1 ≤ n) :
    sunNumber n n = (catalan n : ℤ) := by
  have h1 := succ_mul_sunNumber_diag hn
  have h2 : ((n : ℤ) + 1) * (catalan n : ℤ) = ((2 * n).choose n : ℤ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hne : ((n : ℤ) + 1) ≠ 0 := by positivity
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

/-- Rational Catalan diagonal formula $w(n, n) = \binom{2n}{n} / (n + 1)$ for $1 \le n$. -/
theorem cast_sunNumber_diag_rat {n : ℕ} (hn : 1 ≤ n) :
    (sunNumber n n : ℚ) = ((2 * n).choose n : ℚ) / ((n : ℚ) + 1) := by
  have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hmul : (((n : ℚ) + 1) * (sunNumber n n : ℚ)) = ((2 * n).choose n : ℚ) := by
    exact_mod_cast succ_mul_sunNumber_diag hn
  rw [eq_div_iff hne, mul_comm]
  exact hmul

/-! ### Narayana numbers $N(n, k)$ and mutual binomial transforms with $w(n, k)$ -/

/-- Exact rational formula $N(n, k) = \frac{1}{n}\binom{n}{k}\binom{n}{k - 1}$ for
`Nat.narayanaNumber` when $1 \le n$ and $1 \le k$. -/
theorem cast_narayanaNumber_rat {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (Nat.narayanaNumber n k : ℚ) =
      (1 / (n : ℚ)) * (n.choose k : ℚ) * (n.choose (k - 1) : ℚ) := by
  have hnne : (n : ℚ) ≠ 0 := by positivity
  have hmul : (n : ℚ) * (Nat.narayanaNumber n k : ℚ) =
      (n.choose k : ℚ) * (n.choose (k - 1) : ℚ) := by
    exact_mod_cast Nat.mul_narayanaNumber (n := n) hk
  calc
    (Nat.narayanaNumber n k : ℚ) =
        (1 / (n : ℚ)) * ((n : ℚ) * (Nat.narayanaNumber n k : ℚ)) := by
      field_simp
    _ = (1 / (n : ℚ)) * (n.choose k : ℚ) * (n.choose (k - 1) : ℚ) := by
      rw [hmul, mul_assoc]

/-- Sun's binomial transform $w(n, k) = \sum_{j=1}^{k} \binom{n - j}{k - j} N(n, j)$ for
$1 \le k \le n$. -/
theorem sunNumber_eq_sum_narayanaNumber {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    sunNumber n k =
      ∑ j ∈ Icc 1 k, ((n - j).choose (k - j) : ℤ) * (Nat.narayanaNumber n j : ℤ) := by
  have hn : 1 ≤ n := hk.trans hkn
  have hnk_ne : ((n : ℤ) * (k : ℤ)) ≠ 0 := by positivity
  apply mul_left_cancel₀ hnk_ne
  have hlhs : ((n : ℤ) * (k : ℤ)) * sunNumber n k =
      (k : ℤ) * ((n.choose k : ℤ) * ((n + k).choose (k - 1) : ℤ)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hmul := mul_sunNumber (n := m + 1) (k := r + 1) (by lia) (by lia)
    have habs : ((m + 1 : ℕ) : ℤ) * (m.choose r : ℤ) =
        ((m + 1).choose (r + 1) : ℤ) * ((r + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m r
    simp only [Nat.add_sub_cancel] at hmul ⊢
    calc
      (((m + 1 : ℕ) : ℤ) * ((r + 1 : ℕ) : ℤ)) * sunNumber (m + 1) (r + 1)
        = ((m + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) * sunNumber (m + 1) (r + 1)) := by ring
      _ = ((m + 1 : ℕ) : ℤ) * ((m.choose r : ℤ) * ((m + 1 + (r + 1)).choose r : ℤ)) := by rw [hmul]
      _ = (((m + 1 : ℕ) : ℤ) * (m.choose r : ℤ)) * ((m + 1 + (r + 1)).choose r : ℤ) := by ring
      _ = (((m + 1).choose (r + 1) : ℤ) * ((r + 1 : ℕ) : ℤ)) *
            ((m + 1 + (r + 1)).choose r : ℤ) := by rw [habs]
      _ = ((r + 1 : ℕ) : ℤ) * (((m + 1).choose (r + 1) : ℤ) *
            ((m + 1 + (r + 1)).choose r : ℤ)) := by ring
  have hrhs :
      (n : ℤ) * (∑ j ∈ Icc 1 k, ((n - j).choose (k - j) : ℤ) * (Nat.narayanaNumber n j : ℤ)) =
      (n.choose k : ℤ) * ((n + k).choose (k - 1) : ℤ) := by
    rw [mul_sum]
    have hstep : ∀ j ∈ Icc 1 k,
        (n : ℤ) * (((n - j).choose (k - j) : ℤ) * (Nat.narayanaNumber n j : ℤ)) =
          (n.choose k : ℤ) * ((k.choose (k - j) : ℤ) * (n.choose (j - 1) : ℤ)) := by
      intro j hj
      rw [mem_Icc] at hj
      have hmulN : (n : ℤ) * (Nat.narayanaNumber n j : ℤ) =
          (n.choose j : ℤ) * (n.choose (j - 1) : ℤ) := by
        exact_mod_cast Nat.mul_narayanaNumber (n := n) hj.1
      have hch : n.choose j * (n - j).choose (k - j) = n.choose k * k.choose j :=
        (Nat.choose_mul hj.2).symm
      have hsymm : k.choose j = k.choose (k - j) := (Nat.choose_symm hj.2).symm
      calc
        (n : ℤ) * (((n - j).choose (k - j) : ℤ) * (Nat.narayanaNumber n j : ℤ))
          = ((n - j).choose (k - j) : ℤ) * ((n : ℤ) * (Nat.narayanaNumber n j : ℤ)) := by ring
        _ = ((n - j).choose (k - j) : ℤ) * ((n.choose j : ℤ) * (n.choose (j - 1) : ℤ)) := by
              rw [hmulN]
        _ = ((n.choose j * (n - j).choose (k - j) : ℕ) : ℤ) * (n.choose (j - 1) : ℤ) := by
              push_cast; ring
        _ = ((n.choose k * k.choose j : ℕ) : ℤ) * (n.choose (j - 1) : ℤ) := by rw [hch]
        _ = (n.choose k : ℤ) * ((k.choose (k - j) : ℤ) * (n.choose (j - 1) : ℤ)) := by
              rw [hsymm]; push_cast; ring
    rw [sum_congr rfl hstep, ← mul_sum]
    congr 1
    have hvand : ((n + k).choose (k - 1) : ℤ) =
        ∑ i ∈ range k, (k.choose (k - 1 - i) : ℤ) * (n.choose i : ℤ) := by
      rw [Nat.add_choose_eq n k (k - 1), Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hrw : (k - 1).succ = k := by lia
      rw [hrw]
      push_cast
      exact sum_congr rfl fun i _ => mul_comm _ _
    rw [hvand]
    refine sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; lia
    · intro j₁ hj₁ j₂ hj₂ heq; rw [mem_Icc] at hj₁ hj₂; lia
    · intro i hi; rw [mem_range] at hi
      exact ⟨i + 1, mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro j hj; rw [mem_Icc] at hj
      have hsub : k - 1 - (j - 1) = k - j := by lia
      rw [hsub]
  rw [hlhs]
  calc
    (k : ℤ) * ((n.choose k : ℤ) * ((n + k).choose (k - 1) : ℤ))
      = (k : ℤ) *
          ((n : ℤ) * ∑ j ∈ Icc 1 k,
            ((n - j).choose (k - j) : ℤ) * (Nat.narayanaNumber n j : ℤ)) := by
          rw [hrhs]
    _ = ((n : ℤ) * (k : ℤ)) *
          ∑ j ∈ Icc 1 k, ((n - j).choose (k - j) : ℤ) * (Nat.narayanaNumber n j : ℤ) := by ring

/-- Inverse binomial transform $N(n, k) = \sum_{j=1}^{k} \binom{n - j}{k - j} (-1)^{k - j} w(n, j)$
for $1 \le k \le n$. -/
theorem narayanaNumber_eq_sum_sunNumber {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.narayanaNumber n k : ℤ) =
      ∑ j ∈ Icc 1 k, ((n - j).choose (k - j) : ℤ) * (-1) ^ (k - j) * sunNumber n j := by
  have hsub_sum :
      ∑ j ∈ Icc 1 k, ((n - j).choose (k - j) : ℤ) * (-1) ^ (k - j) * sunNumber n j =
        ∑ j ∈ Icc 1 k, ∑ r ∈ Icc 1 j,
          ((n - j).choose (k - j) : ℤ) * (-1) ^ (k - j) *
            (((n - r).choose (j - r) : ℤ) * (Nat.narayanaNumber n r : ℤ)) := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_Icc] at hj
    rw [sunNumber_eq_sum_narayanaNumber hj.1 (hj.2.trans hkn), mul_sum]
  rw [hsub_sum]
  have hswap :
      (∑ j ∈ Icc 1 k, ∑ r ∈ Icc 1 j,
        ((n - j).choose (k - j) : ℤ) * (-1) ^ (k - j) *
          (((n - r).choose (j - r) : ℤ) * (Nat.narayanaNumber n r : ℤ))) =
      ∑ r ∈ Icc 1 k, (Nat.narayanaNumber n r : ℤ) *
        (∑ j ∈ Icc r k, ((n - j).choose (k - j) : ℤ) * ((n - r).choose (j - r) : ℤ) *
          (-1) ^ (k - j)) := by
    trans ∑ j ∈ Icc 1 k, ∑ r ∈ Icc 1 k,
        if r ≤ j then
          ((n - j).choose (k - j) : ℤ) * (-1) ^ (k - j) *
            (((n - r).choose (j - r) : ℤ) * (Nat.narayanaNumber n r : ℤ))
        else 0
    · refine sum_congr rfl fun j hj => ?_
      rw [mem_Icc] at hj
      rw [← sum_filter]
      congr 1
      ext r
      simp only [mem_filter, mem_Icc]
      lia
    · rw [sum_comm]
      refine sum_congr rfl fun r hr => ?_
      rw [mem_Icc] at hr
      rw [← sum_filter, mul_sum]
      have hfilt : (Icc 1 k).filter (fun j => r ≤ j) = Icc r k := by
        ext j
        simp only [mem_filter, mem_Icc]
        lia
      rw [hfilt]
      refine sum_congr rfl fun j _ => by ring
  rw [hswap]
  have hinner : ∀ r ∈ Icc 1 k,
      (∑ j ∈ Icc r k, ((n - j).choose (k - j) : ℤ) * ((n - r).choose (j - r) : ℤ) *
        (-1) ^ (k - j)) = if r = k then 1 else 0 := by
    intro r hr
    rw [mem_Icc] at hr
    have hterm : ∀ j ∈ Icc r k,
        ((n - j).choose (k - j) : ℤ) * ((n - r).choose (j - r) : ℤ) * (-1) ^ (k - j) =
          ((n - r).choose (k - r) : ℤ) * (((k - r).choose (j - r) : ℤ) * (-1) ^ (k - j)) := by
      intro j hj
      rw [mem_Icc] at hj
      have hcm := Nat.choose_mul (n := n - r) (k := k - r) (s := j - r) (by lia)
      have hsub1 : n - r - (j - r) = n - j := by lia
      have hsub2 : k - r - (j - r) = k - j := by lia
      rw [hsub1, hsub2] at hcm
      calc
        ((n - j).choose (k - j) : ℤ) * ((n - r).choose (j - r) : ℤ) * (-1) ^ (k - j)
          = (((n - r).choose (j - r) * (n - j).choose (k - j) : ℕ) : ℤ) * (-1) ^ (k - j) := by
              push_cast; ring
        _ = (((n - r).choose (k - r) * (k - r).choose (j - r) : ℕ) : ℤ) * (-1) ^ (k - j) := by
              rw [← hcm]
        _ = ((n - r).choose (k - r) : ℤ) * (((k - r).choose (j - r) : ℤ) * (-1) ^ (k - j)) := by
              push_cast; ring
    rw [sum_congr rfl hterm, ← mul_sum]
    have hbij :
        (∑ j ∈ Icc r k, ((k - r).choose (j - r) : ℤ) * (-1) ^ (k - j)) =
          ∑ s ∈ range (k - r + 1), (1 : ℤ) ^ s * (-1 : ℤ) ^ (k - r - s) *
            ((k - r).choose s : ℤ) := by
      refine sum_bij (fun j _ => j - r) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; lia
      · intro j₁ hj₁ j₂ hj₂ heq; rw [mem_Icc] at hj₁ hj₂; lia
      · intro s hs; rw [mem_range] at hs
        exact ⟨r + s, mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
      · intro j hj; rw [mem_Icc] at hj
        have hsub : k - r - (j - r) = k - j := by lia
        rw [hsub, one_pow, one_mul, mul_comm]
    rw [hbij, ← add_pow (1 : ℤ) (-1 : ℤ) (k - r)]
    have hzero : (1 : ℤ) + (-1 : ℤ) = 0 := by ring
    rw [hzero]
    by_cases hrk : r = k
    · subst hrk
      simp
    · rw [ite_eq_right_iff.mpr fun h => absurd h hrk]
      rw [zero_pow (by lia), mul_zero]
  have hsum :
      (∑ r ∈ Icc 1 k, (Nat.narayanaNumber n r : ℤ) *
        (∑ j ∈ Icc r k, ((n - j).choose (k - j) : ℤ) * ((n - r).choose (j - r) : ℤ) *
          (-1) ^ (k - j))) =
      ∑ r ∈ Icc 1 k, if r = k then (Nat.narayanaNumber n r : ℤ) else 0 := by
    refine sum_congr rfl fun r hr => ?_
    rw [hinner r hr]
    split_ifs <;> ring
  rw [hsum, sum_ite_eq' (Icc 1 k) k]
  have hkmem : k ∈ Icc 1 k := mem_Icc.mpr ⟨hk, le_rfl⟩
  simp [hkmem]

/-! ### Parity of partial sums $\sum_{k=0}^{2b} w(n, k + 1)$ and $n = 0$ boundary behavior -/

private lemma modEq_two_choose_two_mul_two_mul (a b : ℕ) :
    (2 * a).choose (2 * b) ≡ a.choose b [MOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Choose.choose_mul_mul_modEq_choose_nat (p := 2) (a := a) (b := b)

private lemma modEq_two_choose_two_mul_succ (a b : ℕ) :
    (2 * a).choose (2 * b + 1) ≡ 0 [MOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * a) (k := 2 * b + 1) (p := 2)
  have hm1 : (2 * a) % 2 = 0 := by lia
  have hm2 : (2 * b + 1) % 2 = 1 := by lia
  rw [hm1, hm2] at h
  simpa using h

private lemma modEq_two_choose_succ_two_mul (a b : ℕ) :
    (2 * a + 1).choose (2 * b) ≡ a.choose b [MOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * a + 1) (k := 2 * b) (p := 2)
  have hm1 : (2 * a + 1) % 2 = 1 := by lia
  have hm2 : (2 * b) % 2 = 0 := by lia
  have hd1 : (2 * a + 1) / 2 = a := by lia
  have hd2 : (2 * b) / 2 = b := by lia
  rw [hm1, hm2, hd1, hd2] at h
  simpa using h

private lemma modEq_two_choose_succ_succ (a b : ℕ) :
    (2 * a + 1).choose (2 * b + 1) ≡ a.choose b [MOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * a + 1) (k := 2 * b + 1) (p := 2)
  have hm1 : (2 * a + 1) % 2 = 1 := by lia
  have hm2 : (2 * b + 1) % 2 = 1 := by lia
  have hd1 : (2 * a + 1) / 2 = a := by lia
  have hd2 : (2 * b + 1) / 2 = b := by lia
  rw [hm1, hm2, hd1, hd2] at h
  simpa using h

private lemma choose_mul_add_choose_mod_two :
    ∀ j : ℕ, 1 ≤ j → ∀ m : ℕ, (m.choose j * (m + j).choose j) % 2 = 0 := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj m
    rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hr : 1 ≤ r := by lia
      have hrlt : r < r + r := by lia
      have h2r : r + r = 2 * r := by lia
      rw [h2r]
      rcases Nat.even_or_odd m with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · have h2a : a + a = 2 * a := by lia
        have hsum : 2 * a + 2 * r = 2 * (a + r) := by lia
        rw [h2a, hsum]
        have h1 := modEq_two_choose_two_mul_two_mul a r
        have h2 := modEq_two_choose_two_mul_two_mul (a + r) r
        have hm := h1.mul h2
        rw [Nat.ModEq] at hm
        rw [hm, ih r hrlt hr a]
      · have hsum : 2 * a + 1 + 2 * r = 2 * (a + r) + 1 := by lia
        rw [hsum]
        have h1 := modEq_two_choose_succ_two_mul a r
        have h2 := modEq_two_choose_succ_two_mul (a + r) r
        have hm := h1.mul h2
        rw [Nat.ModEq] at hm
        rw [hm, ih r hrlt hr a]
    · rcases Nat.even_or_odd m with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · have h2a : a + a = 2 * a := by lia
        rw [h2a]
        have h1 := modEq_two_choose_two_mul_succ a r
        have hm := h1.mul_right ((2 * a + (2 * r + 1)).choose (2 * r + 1))
        simpa [Nat.ModEq] using hm
      · have hsum : 2 * a + 1 + (2 * r + 1) = 2 * (a + r + 1) := by lia
        rw [hsum]
        have h2 := modEq_two_choose_two_mul_succ (a + r + 1) r
        have hm := h2.mul_left ((2 * a + 1).choose (2 * r + 1))
        simpa [Nat.ModEq] using hm

/-- Every consecutive pair $w(n, 2j) + w(n, 2j + 1)$ is even for $1 \le n$ and $1 \le j$. -/
theorem even_sunNumber_two_mul_add_succ {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) :
    Even (sunNumber n (2 * j) + sunNumber n (2 * j + 1)) := by
  -- Multiply by `2 * j + 1` (odd), reducing parity to `(2 * j + 1) * (...)`
  have hodd_factor : ¬ Even (2 * (j : ℤ) + 1) := by
    rw [Int.not_even_iff_odd]
    exact ⟨j, rfl⟩
  suffices heven_mul : Even ((2 * (j : ℤ) + 1) * (sunNumber n (2 * j) + sunNumber n (2 * j + 1))) by
    rcases Int.even_mul.mp heven_mul with h1 | h2
    · exact absurd h1 hodd_factor
    · exact h2
  have hmul_odd := mul_sunNumber (n := n) (k := 2 * j + 1) hn (by lia)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one] at hmul_odd
  have heven_def := sunNumber_of_pos (n := n) (k := 2 * j) hn (by lia)
  -- Express mod 2 via `2 ∣ ...`
  rw [even_iff_two_dvd]
  rw [mul_add, hmul_odd, heven_def]
  -- Reduce `2 * (j : ℤ) + 1 ≡ 1 (mod 2)`:
  have hsplit :
      (2 * (j : ℤ) + 1) * (((n - 1).choose (2 * j - 1) : ℤ) * ((n + 2 * j).choose (2 * j) : ℤ) -
        (n.choose (2 * j) : ℤ) * ((n + 2 * j).choose (2 * j - 1) : ℤ)) +
      ((n - 1).choose (2 * j) : ℤ) * ((n + (2 * j + 1)).choose (2 * j) : ℤ) =
      2 * (j : ℤ) * (((n - 1).choose (2 * j - 1) : ℤ) * ((n + 2 * j).choose (2 * j) : ℤ) -
        (n.choose (2 * j) : ℤ) * ((n + 2 * j).choose (2 * j - 1) : ℤ) +
        (n.choose (2 * j) : ℤ) * ((n + 2 * j).choose (2 * j - 1) : ℤ)) -
      2 * ((j : ℤ) + 1) * ((n.choose (2 * j) : ℤ) * ((n + 2 * j).choose (2 * j - 1) : ℤ)) +
      (((n - 1).choose (2 * j - 1) * (n + 2 * j).choose (2 * j) +
        (n.choose (2 * j) * (n + 2 * j).choose (2 * j - 1)) +
        (n - 1).choose (2 * j) * (n + (2 * j + 1)).choose (2 * j) : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hsplit]
  have hdvd_first :
      (2 : ℤ) ∣
        2 * (j : ℤ) * (((n - 1).choose (2 * j - 1) : ℤ) * ((n + 2 * j).choose (2 * j) : ℤ) -
          (n.choose (2 * j) : ℤ) * ((n + 2 * j).choose (2 * j - 1) : ℤ) +
          (n.choose (2 * j) : ℤ) * ((n + 2 * j).choose (2 * j - 1) : ℤ)) -
        2 * ((j : ℤ) + 1) * ((n.choose (2 * j) : ℤ) * ((n + 2 * j).choose (2 * j - 1) : ℤ)) := by
    refine ⟨(j : ℤ) * (((n - 1).choose (2 * j - 1) : ℤ) * ((n + 2 * j).choose (2 * j) : ℤ)) -
      ((j : ℤ) + 1) * ((n.choose (2 * j) : ℤ) * ((n + 2 * j).choose (2 * j - 1) : ℤ)), ?_⟩
    ring
  refine dvd_add hdvd_first ?_
  change ((2 : ℕ) : ℤ) ∣ _
  rw [Int.ofNat_dvd, Nat.dvd_iff_mod_eq_zero]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h2r1 : 2 * (r + 1) - 1 = 2 * r + 1 := by lia
  have h2r2 : 2 * (r + 1) = 2 * r + 2 := by lia
  rw [h2r1]
  rcases Nat.even_or_odd (n - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- `n - 1 = 2 * m`, so `n = 2 * m + 1`
    have hn_eq : n = 2 * m + 1 := by lia
    have h2m : m + m = 2 * m := by lia
    rw [hm, h2m, hn_eq]
    have hc1 := modEq_two_choose_two_mul_succ m r
    have hc2 := modEq_two_choose_succ_two_mul m (r + 1)
    have hc3 : (2 * m + 1 + 2 * (r + 1)).choose (2 * r + 1) ≡ (m + r + 1).choose r [MOD 2] := by
      have hrw : 2 * m + 1 + 2 * (r + 1) = 2 * (m + r + 1) + 1 := by lia
      rw [hrw]
      exact modEq_two_choose_succ_succ (m + r + 1) r
    have hc4 := modEq_two_choose_two_mul_two_mul m (r + 1)
    have hc5 :
        (2 * m + 1 + (2 * (r + 1) + 1)).choose (2 * (r + 1)) ≡
          (m + r + 2).choose (r + 1) [MOD 2] := by
      have hrw : 2 * m + 1 + (2 * (r + 1) + 1) = 2 * (m + r + 2) := by lia
      rw [hrw]
      exact modEq_two_choose_two_mul_two_mul (m + r + 2) (r + 1)
    have hmod :
        (2 * m).choose (2 * r + 1) * (2 * m + 1 + 2 * (r + 1)).choose (2 * (r + 1)) +
          (2 * m + 1).choose (2 * (r + 1)) * (2 * m + 1 + 2 * (r + 1)).choose (2 * r + 1) +
          (2 * m).choose (2 * (r + 1)) * (2 * m + 1 + (2 * (r + 1) + 1)).choose (2 * (r + 1)) ≡
        0 * (2 * m + 1 + 2 * (r + 1)).choose (2 * (r + 1)) +
          m.choose (r + 1) * (m + r + 1).choose r +
          m.choose (r + 1) * (m + r + 2).choose (r + 1) [MOD 2] :=
      ((hc1.mul_right _).add (hc2.mul hc3)).add (hc4.mul hc5)
    -- By Pascal: `(m + r + 2).choose (r + 1) = (m + r + 1).choose r + (m + r + 1).choose (r + 1)`
    have hpasc : (m + r + 2).choose (r + 1) =
        (m + r + 1).choose r + (m + r + 1).choose (r + 1) := by
      have hrw : m + r + 2 = (m + r + 1) + 1 := by lia
      rw [hrw, Nat.choose_succ_succ']
    rw [Nat.ModEq] at hmod
    rw [hmod, zero_mul, zero_add, hpasc, mul_add, ← add_assoc, ← two_mul,
      Nat.mul_add_mod_self_left]
    exact choose_mul_add_choose_mod_two (r + 1) (by lia) m
  · -- `n - 1 = 2 * m + 1`, so `n = 2 * (m + 1)`
    have hn_eq : n = 2 * (m + 1) := by lia
    rw [hm, hn_eq]
    have hc1 := modEq_two_choose_succ_succ m r
    have hc2 :
        (2 * (m + 1) + 2 * (r + 1)).choose (2 * (r + 1)) ≡
          (m + 1 + (r + 1)).choose (r + 1) [MOD 2] := by
      have hrw : 2 * (m + 1) + 2 * (r + 1) = 2 * (m + 1 + (r + 1)) := by lia
      rw [hrw]
      exact modEq_two_choose_two_mul_two_mul (m + 1 + (r + 1)) (r + 1)
    have hc3 : (2 * (m + 1) + 2 * (r + 1)).choose (2 * r + 1) ≡ 0 [MOD 2] := by
      have hrw : 2 * (m + 1) + 2 * (r + 1) = 2 * (m + r + 2) := by lia
      rw [hrw]
      exact modEq_two_choose_two_mul_succ (m + r + 2) r
    have hc4 := modEq_two_choose_succ_two_mul m (r + 1)
    have hc5 :
        (2 * (m + 1) + (2 * (r + 1) + 1)).choose (2 * (r + 1)) ≡
          (m + 1 + (r + 1)).choose (r + 1) [MOD 2] := by
      have hrw : 2 * (m + 1) + (2 * (r + 1) + 1) = 2 * (m + 1 + (r + 1)) + 1 := by lia
      rw [hrw]
      exact modEq_two_choose_succ_two_mul (m + 1 + (r + 1)) (r + 1)
    have hmod :
        (2 * m + 1).choose (2 * r + 1) * (2 * (m + 1) + 2 * (r + 1)).choose (2 * (r + 1)) +
          (2 * (m + 1)).choose (2 * (r + 1)) * (2 * (m + 1) + 2 * (r + 1)).choose (2 * r + 1) +
          (2 * m + 1).choose (2 * (r + 1)) *
            (2 * (m + 1) + (2 * (r + 1) + 1)).choose (2 * (r + 1)) ≡
        m.choose r * (m + 1 + (r + 1)).choose (r + 1) +
          (2 * (m + 1)).choose (2 * (r + 1)) * 0 +
          m.choose (r + 1) * (m + 1 + (r + 1)).choose (r + 1) [MOD 2] :=
      ((hc1.mul hc2).add (hc3.mul_left _)).add (hc4.mul hc5)
    rw [Nat.ModEq] at hmod
    have hpasc : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) :=
      Nat.choose_succ_succ' m r
    rw [hmod, mul_zero, add_zero, ← add_mul, ← hpasc]
    exact choose_mul_add_choose_mod_two (r + 1) (by lia) (m + 1)

/-- For every positive integer $n \ge 1$ and every $b \in \mathbb{N}$, the partial sum
$\sum_{k=0}^{2b} w(n, k + 1)$ is odd. -/
theorem odd_sum_sunNumber_of_pos {n : ℕ} (hn : 1 ≤ n) (b : ℕ) :
    Odd (∑ k ∈ range (2 * b + 1), sunNumber n (k + 1)) := by
  induction b with
  | zero =>
    simp [sunNumber_one_right hn]
  | succ b ih =>
    have hrw : 2 * (b + 1) + 1 = (2 * b + 1) + 1 + 1 := by lia
    rw [hrw, sum_range_succ, sum_range_succ, add_assoc]
    have hpair :
        sunNumber n (2 * b + 1 + 1) + sunNumber n (2 * b + 1 + 1 + 1) =
          sunNumber n (2 * (b + 1)) + sunNumber n (2 * (b + 1) + 1) := by
      have h1 : 2 * b + 1 + 1 = 2 * (b + 1) := by lia
      rw [h1]
    rw [hpair]
    exact ih.add_even (even_sunNumber_two_mul_add_succ hn (by lia))

/-- Counterexample at $n = 0$ for the zero-extended sequence `sunNumber`: for all $b$,
$\sum_{k=0}^{2b} w(0, k + 1) = 0$ is not odd. -/
theorem not_odd_sum_sunNumber_zero (b : ℕ) :
    ¬ Odd (∑ k ∈ range (2 * b + 1), sunNumber 0 (k + 1)) := by
  simp

/-- Generalized binomial evaluation at $n = 0$: using `Ring.choose (-1 : ℤ) k`, both the cleared
rational expression and the binomial difference evaluate to $(-1)^k$. -/
theorem ringChoose_sunNumber_zero_eq (k : ℕ) :
    Ring.choose (-1 : ℤ) k * ((k + 1).choose (k + 1) : ℤ) -
        Ring.choose (0 : ℤ) (k + 1) * ((k + 1).choose k : ℤ) = (-1 : ℤ) ^ k ∧
      Ring.choose (-1 : ℤ) k * ((k + 1).choose k : ℤ) = ((k : ℤ) + 1) * (-1 : ℤ) ^ k := by
  have hneg : Ring.choose (-1 : ℤ) k = (-1 : ℤ) ^ k := by
    have h := Ring.choose_neg (1 : ℤ) k
    have hrw : (1 : ℤ) + (k : ℤ) - 1 = (k : ℤ) := by ring
    rw [hrw, Ring.choose_natCast, Nat.choose_self, Nat.cast_one] at h
    rw [h]
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h2r : r + r = 2 * r := by lia
      rw [h2r, Int.negOnePow_even _ ⟨r, by lia⟩, one_smul, pow_mul]
      norm_num
    · rw [Int.negOnePow_odd _ ⟨r, by push_cast; ring⟩, Units.neg_smul, one_smul, pow_add, pow_mul]
      norm_num
  rw [hneg, Ring.choose_zero_succ, Nat.choose_self, Nat.choose_succ_self_right]
  constructor <;> push_cast <;> ring

/-- Under the generalized binomial extension $w(0, k + 1) = (-1)^k$ via `Ring.choose (-1 : ℤ) k`,
the partial sum $\sum_{k=0}^{2b} (-1)^k$ equals $1$ and is odd for every $b \in \mathbb{N}$. -/
theorem odd_sum_ringChoose_sunNumber_zero (b : ℕ) :
    Odd (∑ k ∈ range (2 * b + 1),
      (Ring.choose (-1 : ℤ) k * ((k + 1).choose (k + 1) : ℤ) -
        Ring.choose (0 : ℤ) (k + 1) * ((k + 1).choose k : ℤ))) := by
  have halt : ∀ c : ℕ, (∑ k ∈ range (2 * c + 1), (-1 : ℤ) ^ k) = 1 := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      have hrw : 2 * (c + 1) + 1 = (2 * c + 1) + 1 + 1 := by lia
      rw [hrw, sum_range_succ, sum_range_succ, ih]
      have hpow1 : (-1 : ℤ) ^ (2 * c + 1) = -1 := by
        rw [pow_add, pow_mul]
        norm_num
      have hpow2 : (-1 : ℤ) ^ (2 * c + 1 + 1) = 1 := by
        rw [pow_succ, hpow1]
        ring
      linarith
  have hcongr :
      (∑ k ∈ range (2 * b + 1),
        (Ring.choose (-1 : ℤ) k * ((k + 1).choose (k + 1) : ℤ) -
          Ring.choose (0 : ℤ) (k + 1) * ((k + 1).choose k : ℤ))) =
      ∑ k ∈ range (2 * b + 1), (-1 : ℤ) ^ k :=
    sum_congr rfl fun k _ => (ringChoose_sunNumber_zero_eq k).1
  rw [hcongr, halt b]
  exact odd_one

/-- For every $n, b \in \mathbb{N}$ (including $n = 0$), the partial sum
$\sum_{k=0}^{2b} \left(\binom{n - 1}{k}\binom{n + k + 1}{k + 1} -
\binom{n}{k + 1}\binom{n + k + 1}{k}\right)$ formed with polynomial binomial coefficients
`Ring.choose` agrees with $\sum_{k=0}^{2b} w(n, k + 1)$ for $n \ge 1$ and is odd. -/
theorem odd_sum_ringChoose_sunNumber (n b : ℕ) :
    Odd (∑ k ∈ range (2 * b + 1),
      (Ring.choose ((n : ℤ) - 1) k * ((n + k + 1).choose (k + 1) : ℤ) -
        Ring.choose (n : ℤ) (k + 1) * ((n + k + 1).choose k : ℤ))) := by
  cases n with
  | zero =>
    simpa using odd_sum_ringChoose_sunNumber_zero b
  | succ m =>
    have hcongr :
        (∑ k ∈ range (2 * b + 1),
          (Ring.choose (((m + 1 : ℕ) : ℤ) - 1) k * ((m + 1 + k + 1).choose (k + 1) : ℤ) -
            Ring.choose ((m + 1 : ℕ) : ℤ) (k + 1) * ((m + 1 + k + 1).choose k : ℤ))) =
        ∑ k ∈ range (2 * b + 1), sunNumber (m + 1) (k + 1) := by
      refine sum_congr rfl fun k _ => ?_
      have hm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
      have hadd : m + 1 + k + 1 = m + k + 2 := by lia
      rw [hm, hadd, Ring.choose_natCast, Ring.choose_natCast, sunNumber_succ_succ]
    rw [hcongr]
    exact odd_sum_sunNumber_of_pos (by lia) b

/-! ### Sun polynomials $w_n(x)$, little Schröder polynomials $s_n(x)$, and $w_k^{(\alpha)}(x)$ -/

/-- Sun's polynomial $w_n(x) = \sum_{k=1}^{n} w(n, k) x^{k - 1}$ in $\mathbb{Z}[x]$. -/
noncomputable def sunPoly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Icc 1 n, C (sunNumber n k) * X ^ (k - 1)

/-- Unfolding equation for `sunPoly`. -/
theorem sunPoly_def (n : ℕ) :
    sunPoly n = ∑ k ∈ Icc 1 n, C (sunNumber n k) * X ^ (k - 1) :=
  rfl

/-- Sun's generalized polynomial $w_k^{(\alpha)}(x) = \sum_{j=1}^{k} w(k, j)^{\alpha} x^{j - 1}$ in
$\mathbb{Z}[x]$. -/
noncomputable def genSunPoly (α k : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Icc 1 k, C (sunNumber k j ^ α) * X ^ (j - 1)

/-- Unfolding equation for `genSunPoly`. -/
theorem genSunPoly_def (α k : ℕ) :
    genSunPoly α k = ∑ j ∈ Icc 1 k, C (sunNumber k j ^ α) * X ^ (j - 1) :=
  rfl

/-- The little Schröder polynomial
$s_n(x) = \sum_{k=1}^{n} N(n, k) x^{k - 1} (x + 1)^{n - k}$ in $\mathbb{Z}[x]$. -/
noncomputable def littleSchroederPoly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Icc 1 n, C (Nat.narayanaNumber n k : ℤ) * X ^ (k - 1) * (X + 1) ^ (n - k)

/-- Unfolding equation for `littleSchroederPoly`. -/
theorem littleSchroederPoly_def (n : ℕ) :
    littleSchroederPoly n =
      ∑ k ∈ Icc 1 n, C (Nat.narayanaNumber n k : ℤ) * X ^ (k - 1) * (X + 1) ^ (n - k) :=
  rfl

@[simp, grind =]
theorem sunPoly_zero : sunPoly 0 = 0 := by
  simp [sunPoly]

@[simp, grind =]
theorem genSunPoly_zero_right (α : ℕ) : genSunPoly α 0 = 0 := by
  simp [genSunPoly]

@[simp, grind =]
theorem littleSchroederPoly_zero : littleSchroederPoly 0 = 0 := by
  simp [littleSchroederPoly]

@[simp]
theorem sunPoly_one : sunPoly 1 = 1 := by
  simp [sunPoly]

@[simp]
theorem sunPoly_two : sunPoly 2 = 2 * X + 1 := by
  have hIcc : Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hw22 : sunNumber 2 2 = 2 := by
    rw [sunNumber_diag_eq_catalan (by lia), catalan_two]
    rfl
  rw [sunPoly_def, hIcc, sum_pair (by decide)]
  simp [hw22]
  ring

/-- Specializing $\alpha = 1$ in $w_n^{(\alpha)}(x)$ recovers $w_n(x)$. -/
@[simp, grind =]
theorem genSunPoly_one_left (n : ℕ) : genSunPoly 1 n = sunPoly n := by
  simp [genSunPoly, sunPoly]

/-- Coefficient extraction for `sunPoly`: the coefficient of $X^m$ in $w_n(x)$ is $w(n, m + 1)$. -/
@[simp, grind =]
theorem coeff_sunPoly (n m : ℕ) : (sunPoly n).coeff m = sunNumber n (m + 1) := by
  rw [sunPoly_def, finsetSum_coeff]
  have hterm : ∀ k ∈ Icc 1 n,
      (C (sunNumber n k) * X ^ (k - 1)).coeff m =
        if k = m + 1 then sunNumber n (m + 1) else 0 := by
    intro k hk
    rw [mem_Icc] at hk
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hkm : k = m + 1
    · subst hkm
      simp
    · have hne : m ≠ k - 1 := by lia
      simp [hne, hkm]
  rw [sum_congr rfl hterm, sum_ite_eq' (Icc 1 n) (m + 1)]
  by_cases hmn : m + 1 ≤ n
  · have hmem : m + 1 ∈ Icc 1 n := mem_Icc.mpr ⟨by lia, hmn⟩
    simp [hmem]
  · have hmem : m + 1 ∉ Icc 1 n := by
      rw [mem_Icc]
      lia
    have hlt : n < m + 1 := by lia
    simp [hmem, sunNumber_eq_zero_of_lt hlt]

/-- Coefficient extraction for `genSunPoly`: the coefficient of $X^m$ in $w_k^{(\alpha)}(x)$ is
$w(k, m + 1)^\alpha$ for $m < k$, and $0$ for $k \le m$. -/
theorem coeff_genSunPoly (α k m : ℕ) :
    (genSunPoly α k).coeff m = if m < k then sunNumber k (m + 1) ^ α else 0 := by
  rw [genSunPoly_def, finsetSum_coeff]
  have hterm : ∀ j ∈ Icc 1 k,
      (C (sunNumber k j ^ α) * X ^ (j - 1)).coeff m =
        if j = m + 1 then sunNumber k (m + 1) ^ α else 0 := by
    intro j hj
    rw [mem_Icc] at hj
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hjm : j = m + 1
    · subst hjm
      simp
    · have hne : m ≠ j - 1 := by lia
      simp [hne, hjm]
  rw [sum_congr rfl hterm, sum_ite_eq' (Icc 1 k) (m + 1)]
  by_cases hmk : m < k
  · have hmem : m + 1 ∈ Icc 1 k := mem_Icc.mpr ⟨by lia, by lia⟩
    simp [hmem, hmk]
  · have hmem : m + 1 ∉ Icc 1 k := by
      rw [mem_Icc]
      lia
    simp [hmem, hmk]

/-- Sun's identity $w_n(x) = s_n(x)$ equating `sunPoly n` with the little Schröder polynomial
`littleSchroederPoly n` for every $n \in \mathbb{N}$ (in particular for $1 \le n$). -/
theorem sunPoly_eq_littleSchroederPoly (n : ℕ) :
    sunPoly n = littleSchroederPoly n := by
  ext m
  rw [coeff_sunPoly, littleSchroederPoly_def, finsetSum_coeff]
  have hterm : ∀ j ∈ Icc 1 n,
      (C (Nat.narayanaNumber n j : ℤ) * X ^ (j - 1) * (X + 1) ^ (n - j)).coeff m =
        if j ≤ m + 1 then ((n - j).choose (m + 1 - j) : ℤ) * (Nat.narayanaNumber n j : ℤ)
        else 0 := by
    intro j hj
    rw [mem_Icc] at hj
    rw [mul_assoc, coeff_C_mul]
    by_cases hjm : j ≤ m + 1
    · have hm_eq : m = (m + 1 - j) + (j - 1) := by lia
      conv_lhs => rw [hm_eq]
      rw [coeff_X_pow_mul, coeff_X_add_one_pow, ite_eq_left_iff.mpr fun h => absurd hjm h,
        mul_comm]
    · have hlt : m < j - 1 := by lia
      have hvan : (X ^ (j - 1) * (X + 1 : Polynomial ℤ) ^ (n - j)).coeff m = 0 := by
        rw [mul_comm, coeff_mul_X_pow']
        have hnlt : ¬ j - 1 ≤ m := by lia
        simp [hnlt]
      rw [hvan, mul_zero, ite_eq_right_iff.mpr fun h => absurd h hjm]
  rw [sum_congr rfl hterm, ← sum_filter]
  by_cases hmn : m + 1 ≤ n
  · have hfilt : (Icc 1 n).filter (fun j => j ≤ m + 1) = Icc 1 (m + 1) := by
      ext j
      simp only [mem_filter, mem_Icc]
      lia
    rw [hfilt, sunNumber_eq_sum_narayanaNumber (by lia) hmn]
  · have hgt : n < m + 1 := by lia
    rw [sunNumber_eq_zero_of_lt hgt]
    symm
    refine sum_eq_zero fun j hj => ?_
    simp only [mem_filter, mem_Icc] at hj
    have hch : (n - j).choose (m + 1 - j) = 0 := Nat.choose_eq_zero_of_lt (by lia)
    simp [hch]

/-- Sun's functional equation $w_n(-1 - x) = (-1)^{n - 1} w_n(x)$ for $1 \le n$. -/
theorem sunPoly_comp_neg_one_sub {n : ℕ} (hn : 1 ≤ n) :
    (sunPoly n).comp (-1 - X) = (-1) ^ (n - 1) * sunPoly n := by
  rw [sunPoly_eq_littleSchroederPoly n, littleSchroederPoly_def, Polynomial.sum_comp]
  have hterm : ∀ k ∈ Icc 1 n,
      (C (Nat.narayanaNumber n k : ℤ) * X ^ (k - 1) * (X + 1) ^ (n - k)).comp (-1 - X) =
        (-1 : Polynomial ℤ) ^ (n - 1) *
          (C (Nat.narayanaNumber n (n + 1 - k) : ℤ) * X ^ (n - k) * (X + 1) ^ (k - 1)) := by
    intro k hk
    rw [mem_Icc] at hk
    simp only [mul_comp, C_comp, pow_comp, X_comp, add_comp, one_comp]
    have h1 : (-1 - X : Polynomial ℤ) = (-1) * (X + 1) := by ring
    have h2 : (-1 - X + 1 : Polynomial ℤ) = (-1) * X := by ring
    rw [h2, h1, mul_pow, mul_pow, Nat.narayanaNumber_symm hk.1 hk.2]
    have hexp : (-1 : Polynomial ℤ) ^ (k - 1) * (-1 : Polynomial ℤ) ^ (n - k) =
        (-1 : Polynomial ℤ) ^ (n - 1) := by
      rw [← pow_add]
      congr 1
      lia
    calc
      C (Nat.narayanaNumber n k : ℤ) * ((-1) ^ (k - 1) * (X + 1) ^ (k - 1)) *
          ((-1) ^ (n - k) * X ^ (n - k))
        = ((-1 : Polynomial ℤ) ^ (k - 1) * (-1 : Polynomial ℤ) ^ (n - k)) *
            (C (Nat.narayanaNumber n k : ℤ) * X ^ (n - k) * (X + 1) ^ (k - 1)) := by ring
      _ = (-1 : Polynomial ℤ) ^ (n - 1) *
            (C (Nat.narayanaNumber n k : ℤ) * X ^ (n - k) * (X + 1) ^ (k - 1)) := by rw [hexp]
  rw [sum_congr rfl hterm, ← mul_sum]
  congr 1
  refine sum_bij (fun k _ => n + 1 - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_Icc] at hk ⊢; lia
  · intro k₁ hk₁ k₂ hk₂ heq; rw [mem_Icc] at hk₁ hk₂; lia
  · intro j hj; rw [mem_Icc] at hj
    exact ⟨n + 1 - j, mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
  · intro k hk; rw [mem_Icc] at hk
    have hsub1 : n + 1 - k - 1 = n - k := by lia
    have hsub2 : n - (n + 1 - k) = k - 1 := by lia
    rw [hsub1, hsub2]

/-- Sun's alternating binomial involution
$\sum_{k=m}^{n} (-1)^{n - k} \binom{k - 1}{m - 1} w(n, k) = w(n, m)$ for $1 \le m \le n$. -/
theorem sum_alternating_choose_mul_sunNumber {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Icc m n, (-1 : ℤ) ^ (n - k) * ((k - 1).choose (m - 1) : ℤ) * sunNumber n k =
      sunNumber n m := by
  have hn : 1 ≤ n := hm.trans hmn
  have hcomp := congr_arg (fun p : Polynomial ℤ => (-1 : ℤ) ^ (n - 1) * p.coeff (m - 1))
    (sunPoly_comp_neg_one_sub hn)
  have hrhs : (-1 : ℤ) ^ (n - 1) * ((-1 : Polynomial ℤ) ^ (n - 1) * sunPoly n).coeff (m - 1) =
      sunNumber n m := by
    have hC : (-1 : Polynomial ℤ) ^ (n - 1) = C ((-1 : ℤ) ^ (n - 1)) := by simp
    rw [hC, coeff_C_mul, ← mul_assoc, ← pow_add]
    have heven : (-1 : ℤ) ^ (n - 1 + (n - 1)) = 1 := by
      have hrw : n - 1 + (n - 1) = 2 * (n - 1) := by lia
      rw [hrw, pow_mul]
      norm_num
    have hm1 : m - 1 + 1 = m := by lia
    rw [heven, one_mul, coeff_sunPoly, hm1]
  rw [hrhs] at hcomp
  rw [← hcomp, sunPoly_def, Polynomial.sum_comp, finsetSum_coeff, mul_sum]
  have hterm : ∀ k ∈ Icc 1 n,
      (-1 : ℤ) ^ (n - 1) * ((C (sunNumber n k) * X ^ (k - 1)).comp (-1 - X)).coeff (m - 1) =
        if m ≤ k then (-1 : ℤ) ^ (n - k) * ((k - 1).choose (m - 1) : ℤ) * sunNumber n k
        else 0 := by
    intro k hk
    rw [mem_Icc] at hk
    simp only [mul_comp, C_comp, pow_comp, X_comp]
    have h1 : (-1 - X : Polynomial ℤ) = C (-1 : ℤ) * (X + 1) := by simp; ring
    rw [h1, mul_pow, ← map_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_add_one_pow]
    by_cases hmk : m ≤ k
    · rw [ite_eq_left_iff.mpr fun h => absurd hmk h]
      have hpow : (-1 : ℤ) ^ (n - 1) * (-1 : ℤ) ^ (k - 1) = (-1 : ℤ) ^ (n - k) := by
        have hexp : n - 1 + (k - 1) = 2 * (k - 1) + (n - k) := by lia
        rw [← pow_add, hexp, pow_add, pow_mul]
        norm_num
      calc
        (-1 : ℤ) ^ (n - 1) * ((sunNumber n k * (-1 : ℤ) ^ (k - 1)) *
            ((k - 1).choose (m - 1) : ℤ))
          = ((-1 : ℤ) ^ (n - 1) * (-1 : ℤ) ^ (k - 1)) *
              ((k - 1).choose (m - 1) : ℤ) * sunNumber n k := by ring
        _ = (-1 : ℤ) ^ (n - k) * ((k - 1).choose (m - 1) : ℤ) * sunNumber n k := by rw [hpow]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hmk]
      have hch : (k - 1).choose (m - 1) = 0 := Nat.choose_eq_zero_of_lt (by lia)
      simp [hch]
  rw [sum_congr rfl hterm, ← sum_filter]
  have hfilt : (Icc 1 n).filter (fun k => m ≤ k) = Icc m n := by
    ext k
    simp only [mem_filter, mem_Icc]
    lia
  rw [hfilt]

/-- Sun's divisibility $(2X + 1) \mid w_{2j}(X)$ in $\mathbb{Z}[X]$ for every $j \ge 1$. -/
theorem two_mul_X_add_one_dvd_sunPoly_two_mul {j : ℕ} (hj : 1 ≤ j) :
    (2 * X + 1 : Polynomial ℤ) ∣ sunPoly (2 * j) := by
  have hprim : (2 * X + 1 : Polynomial ℤ).IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    obtain ⟨q, hq⟩ := hr
    have hc0 : (2 * X + 1 : Polynomial ℤ).coeff 0 = 1 := by simp
    have hrc : (C r * q).coeff 0 = r * q.coeff 0 := by rw [coeff_C_mul]
    rw [hq, hrc] at hc0
    exact IsUnit.of_mul_eq_one (q.coeff 0) hc0
  rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hprim]
  have hmap1 : (2 * X + 1 : Polynomial ℤ).map (Int.castRingHom ℚ) =
      C (2 : ℚ) * (X - C (-1 / 2 : ℚ)) := by
    rw [mul_sub, ← C_mul]
    have h2 : (2 : ℚ) * (-1 / 2 : ℚ) = -1 := by norm_num
    rw [h2, C_neg, C_1, sub_neg_eq_add, C_ofNat]
    simp
  rw [hmap1]
  have hunit : IsUnit (C (2 : ℚ)) := isUnit_C.mpr (by norm_num)
  rw [hunit.mul_left_dvd, dvd_iff_isRoot, IsRoot.def]
  have h2j : 1 ≤ 2 * j := by lia
  have hfeq := congr_arg (fun p : Polynomial ℤ => (p.map (Int.castRingHom ℚ)).eval (-1 / 2 : ℚ))
    (sunPoly_comp_neg_one_sub h2j)
  have hlhs :
      (((sunPoly (2 * j)).comp (-1 - X)).map (Int.castRingHom ℚ)).eval (-1 / 2 : ℚ) =
        ((sunPoly (2 * j)).map (Int.castRingHom ℚ)).eval (-1 / 2 : ℚ) := by
    rw [map_comp, eval_comp]
    congr 1
    simp
    norm_num
  have hrhs :
      (((-1 : Polynomial ℤ) ^ (2 * j - 1) * sunPoly (2 * j)).map (Int.castRingHom ℚ)).eval
          (-1 / 2 : ℚ) =
        -((sunPoly (2 * j)).map (Int.castRingHom ℚ)).eval (-1 / 2 : ℚ) := by
    have hodd : (-1 : Polynomial ℤ) ^ (2 * j - 1) = -1 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
      have hexp : 2 * (r + 1) - 1 = 2 * r + 1 := by lia
      rw [hexp, pow_add, pow_mul]
      norm_num
    rw [hodd]
    simp
  rw [hlhs, hrhs] at hfeq
  linarith

/-! ### Three-term recurrence and Sun's alternating square sum identity -/

private lemma sunNumber_three_term_recurrence {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ((n : ℤ) + 2) * sunNumber (n + 1) (m + 1) + ((n : ℤ) - 1) * sunNumber (n - 1) (m + 1) =
      (2 * (n : ℤ) + 1) * (sunNumber n (m + 1) + 2 * sunNumber n m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases d with
  | zero =>
    cases m with
    | zero =>
      simp
    | succ m' =>
      cases m' with
      | zero =>
        have hw22 : sunNumber 2 2 = 2 := by
          rw [sunNumber_diag_eq_catalan (by lia), catalan_two]
          rfl
        have hw12 : sunNumber 1 2 = 0 := sunNumber_eq_zero_of_lt (by lia)
        simp [hw22, hw12]
      | succ r =>
        have hw2 : sunNumber 2 (r + 3) = 0 := sunNumber_eq_zero_of_lt (by lia)
        have hw1a : sunNumber 1 (r + 3) = 0 := sunNumber_eq_zero_of_lt (by lia)
        have hw1b : sunNumber 1 (r + 2) = 0 := sunNumber_eq_zero_of_lt (by lia)
        simp [hw2, hw1a, hw1b]
  | succ a =>
    cases m with
    | zero =>
      simp
      ring
    | succ j =>
      have hne : (((j : ℤ) + 2) * ((j : ℤ) + 1) ^ 2) ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      set U0 : ℤ := ((a + 1).choose j : ℤ)
      set V0 : ℤ := ((a + j + 3).choose j : ℤ)
      have hu_succ : ((j : ℤ) + 1) * ((a + 1).choose (j + 1) : ℤ) =
          ((a : ℤ) + 1 - (j : ℤ)) * U0 := by
        by_cases hja : j ≤ a + 1
        · have hcast := congr_arg (fun t : ℕ => (t : ℤ)) (Nat.choose_succ_right_eq (a + 1) j)
          push_cast at hcast
          have hsub : ((a + 1 - j : ℕ) : ℤ) = (a : ℤ) + 1 - (j : ℤ) := by lia
          rw [hsub] at hcast
          dsimp only [U0]
          linarith
        · have h1 : (a + 1).choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by lia)
          have h2 : (a + 1).choose j = 0 := Nat.choose_eq_zero_of_lt (by lia)
          simp [U0, h1, h2]
      have hu_add2 : ((j : ℤ) + 1) * ((a + 2).choose (j + 1) : ℤ) = ((a : ℤ) + 2) * U0 := by
        have hcast := congr_arg (fun t : ℕ => (t : ℤ)) (Nat.add_one_mul_choose_eq (a + 1) j)
        have ha2 : a + 1 + 1 = a + 2 := rfl
        rw [ha2] at hcast
        push_cast at hcast
        dsimp only [U0]
        linarith
      have hu_a : ((a : ℤ) + 1) * (a.choose (j + 1) : ℤ) =
          ((a : ℤ) - (j : ℤ)) * ((a + 1).choose (j + 1) : ℤ) := by
        have hpasc : ((a + 1).choose (j + 1) : ℤ) =
            (a.choose j : ℤ) + (a.choose (j + 1) : ℤ) := by
          exact_mod_cast Nat.choose_succ_succ' a j
        have habs := congr_arg (fun t : ℕ => (t : ℤ)) (Nat.add_one_mul_choose_eq a j)
        push_cast at habs
        calc
          ((a : ℤ) + 1) * (a.choose (j + 1) : ℤ)
            = ((a : ℤ) + 1) * ((a.choose j : ℤ) + (a.choose (j + 1) : ℤ)) -
                ((a : ℤ) + 1) * (a.choose j : ℤ) := by ring
          _ = ((a : ℤ) + 1) * ((a + 1).choose (j + 1) : ℤ) -
                ((a + 1).choose (j + 1) : ℤ) * ((j : ℤ) + 1) := by rw [← hpasc, habs]
          _ = ((a : ℤ) - (j : ℤ)) * ((a + 1).choose (j + 1) : ℤ) := by ring
      have hv_3 : ((j : ℤ) + 1) * ((a + j + 3).choose (j + 1) : ℤ) = ((a : ℤ) + 3) * V0 := by
        have hnat := Nat.choose_succ_right_eq (a + j + 3) j
        have hsub : a + j + 3 - j = a + 3 := by lia
        rw [hsub] at hnat
        have hcast := congr_arg (fun t : ℕ => (t : ℤ)) hnat
        push_cast at hcast
        dsimp only [V0]
        linarith
      have hv_4 : ((j : ℤ) + 1) * ((a + j + 4).choose (j + 1) : ℤ) =
          ((a : ℤ) + (j : ℤ) + 4) * V0 := by
        have hcast := congr_arg (fun t : ℕ => (t : ℤ)) (Nat.add_one_mul_choose_eq (a + j + 3) j)
        have ha4 : a + j + 3 + 1 = a + j + 4 := rfl
        rw [ha4] at hcast
        push_cast at hcast
        dsimp only [V0]
        linarith
      have hv_5 : ((a : ℤ) + 4) * (((j : ℤ) + 1) * ((a + j + 5).choose (j + 1) : ℤ)) =
          ((a : ℤ) + (j : ℤ) + 5) * ((a : ℤ) + (j : ℤ) + 4) * V0 := by
        have hnat1 := Nat.add_one_mul_choose_eq (a + j + 4) j
        have hnat2 := Nat.choose_mul_succ_eq (a + j + 3) j
        have hsub : a + j + 3 + 1 - j = a + 4 := by lia
        rw [hsub] at hnat2
        have ha5 : a + j + 4 + 1 = a + j + 5 := rfl
        have ha4 : a + j + 3 + 1 = a + j + 4 := rfl
        rw [ha5] at hnat1
        rw [ha4] at hnat2
        have hcast1 := congr_arg (fun t : ℕ => (t : ℤ)) hnat1
        have hcast2 := congr_arg (fun t : ℕ => (t : ℤ)) hnat2
        push_cast at hcast1 hcast2
        calc
          ((a : ℤ) + 4) * (((j : ℤ) + 1) * ((a + j + 5).choose (j + 1) : ℤ))
            = ((a : ℤ) + 4) * (((a + j + 5).choose (j + 1) : ℤ) * ((j : ℤ) + 1)) := by ring
          _ = ((a : ℤ) + 4) * (((a + (j : ℤ) + 5) * ((a + j + 4).choose j : ℤ))) := by
                rw [← hcast1]
          _ = ((a : ℤ) + (j : ℤ) + 5) * (((a + j + 4).choose j : ℤ) * ((a : ℤ) + 4)) := by ring
          _ = ((a : ℤ) + (j : ℤ) + 5) * (((a + j + 3).choose j : ℤ) * ((a : ℤ) + (j : ℤ) + 4)) := by
                rw [← hcast2]
          _ = ((a : ℤ) + (j : ℤ) + 5) * ((a : ℤ) + (j : ℤ) + 4) * V0 := by dsimp only [V0]; ring
      have hw1 := mul_sunNumber (n := a + 3) (k := j + 2) (by lia) (by lia)
      have hw2 := mul_sunNumber (n := a + 1) (k := j + 2) (by lia) (by lia)
      have hw3 := mul_sunNumber (n := a + 2) (k := j + 2) (by lia) (by lia)
      have hw4 := mul_sunNumber (n := a + 2) (k := j + 1) (by lia) (by lia)
      have hr1 : a + 3 - 1 = a + 2 := by lia
      have hr2 : a + 3 + (j + 2) = a + j + 5 := by lia
      have hr3 : j + 2 - 1 = j + 1 := by lia
      have hr4 : a + 1 - 1 = a := by lia
      have hr5 : a + 1 + (j + 2) = a + j + 3 := by lia
      have hr6 : a + 2 - 1 = a + 1 := by lia
      have hr7 : a + 2 + (j + 2) = a + j + 4 := by lia
      have hr8 : a + 2 + (j + 1) = a + j + 3 := by lia
      rw [hr1, hr2, hr3] at hw1
      rw [hr4, hr5, hr3] at hw2
      rw [hr6, hr7, hr3] at hw3
      rw [hr6, hr8] at hw4
      simp only [Nat.add_sub_cancel] at hw4 ⊢
      push_cast at hw1 hw2 hw3 hw4 ⊢
      have hterm1 :
          (((j : ℤ) + 2) * ((j : ℤ) + 1) ^ 2) *
            (((a : ℤ) + 2 + 2) * sunNumber (a + 2 + 1) (j + 1 + 1)) =
          ((a : ℤ) + 2) * ((a : ℤ) + (j : ℤ) + 5) * ((a : ℤ) + (j : ℤ) + 4) * U0 * V0 := by
        have hw1' : ((j : ℤ) + 2) * sunNumber (a + 2 + 1) (j + 1 + 1) =
            ((a + 2).choose (j + 1) : ℤ) * ((a + j + 5).choose (j + 1) : ℤ) := hw1
        calc
          (((j : ℤ) + 2) * ((j : ℤ) + 1) ^ 2) *
              (((a : ℤ) + 2 + 2) * sunNumber (a + 2 + 1) (j + 1 + 1))
            = ((a : ℤ) + 4) * ((j : ℤ) + 1) ^ 2 *
                (((j : ℤ) + 2) * sunNumber (a + 2 + 1) (j + 1 + 1)) := by ring
          _ = (((j : ℤ) + 1) * ((a + 2).choose (j + 1) : ℤ)) *
                (((a : ℤ) + 4) * (((j : ℤ) + 1) * ((a + j + 5).choose (j + 1) : ℤ))) := by
                rw [hw1']; ring
          _ = (((a : ℤ) + 2) * U0) *
                (((a : ℤ) + (j : ℤ) + 5) * ((a : ℤ) + (j : ℤ) + 4) * V0) := by
                rw [hu_add2, hv_5]
          _ = ((a : ℤ) + 2) * ((a : ℤ) + (j : ℤ) + 5) * ((a : ℤ) + (j : ℤ) + 4) * U0 * V0 := by
                ring
      have hterm2 :
          (((j : ℤ) + 2) * ((j : ℤ) + 1) ^ 2) *
            (((a : ℤ) + 2 - 1) * sunNumber (a + 1) (j + 1 + 1)) =
          ((a : ℤ) - (j : ℤ)) * ((a : ℤ) + 1 - (j : ℤ)) * ((a : ℤ) + 3) * U0 * V0 := by
        have hw2' : ((j : ℤ) + 2) * sunNumber (a + 1) (j + 1 + 1) =
            (a.choose (j + 1) : ℤ) * ((a + j + 3).choose (j + 1) : ℤ) := hw2
        calc
          (((j : ℤ) + 2) * ((j : ℤ) + 1) ^ 2) *
              (((a : ℤ) + 2 - 1) * sunNumber (a + 1) (j + 1 + 1))
            = ((a : ℤ) + 1) * ((j : ℤ) + 1) ^ 2 *
                (((j : ℤ) + 2) * sunNumber (a + 1) (j + 1 + 1)) := by ring
          _ = ((j : ℤ) + 1) * (((a : ℤ) + 1) * (a.choose (j + 1) : ℤ)) *
                (((j : ℤ) + 1) * ((a + j + 3).choose (j + 1) : ℤ)) := by rw [hw2']; ring
          _ = ((j : ℤ) + 1) * (((a : ℤ) - (j : ℤ)) * ((a + 1).choose (j + 1) : ℤ)) *
                (((a : ℤ) + 3) * V0) := by rw [hu_a, hv_3]
          _ = ((a : ℤ) - (j : ℤ)) * (((j : ℤ) + 1) * ((a + 1).choose (j + 1) : ℤ)) *
                (((a : ℤ) + 3) * V0) := by ring
          _ = ((a : ℤ) - (j : ℤ)) * (((a : ℤ) + 1 - (j : ℤ)) * U0) * (((a : ℤ) + 3) * V0) := by
                rw [hu_succ]
          _ = ((a : ℤ) - (j : ℤ)) * ((a : ℤ) + 1 - (j : ℤ)) * ((a : ℤ) + 3) * U0 * V0 := by ring
      have hterm3 :
          (((j : ℤ) + 2) * ((j : ℤ) + 1) ^ 2) * sunNumber (a + 2) (j + 1 + 1) =
          ((a : ℤ) + 1 - (j : ℤ)) * ((a : ℤ) + (j : ℤ) + 4) * U0 * V0 := by
        have hw3' : ((j : ℤ) + 2) * sunNumber (a + 2) (j + 1 + 1) =
            ((a + 1).choose (j + 1) : ℤ) * ((a + j + 4).choose (j + 1) : ℤ) := hw3
        calc
          (((j : ℤ) + 2) * ((j : ℤ) + 1) ^ 2) * sunNumber (a + 2) (j + 1 + 1)
            = ((j : ℤ) + 1) ^ 2 * (((j : ℤ) + 2) * sunNumber (a + 2) (j + 1 + 1)) := by ring
          _ = (((j : ℤ) + 1) * ((a + 1).choose (j + 1) : ℤ)) *
                (((j : ℤ) + 1) * ((a + j + 4).choose (j + 1) : ℤ)) := by rw [hw3']; ring
          _ = (((a : ℤ) + 1 - (j : ℤ)) * U0) * (((a : ℤ) + (j : ℤ) + 4) * V0) := by
                rw [hu_succ, hv_4]
          _ = ((a : ℤ) + 1 - (j : ℤ)) * ((a : ℤ) + (j : ℤ) + 4) * U0 * V0 := by ring
      have hterm4 :
          (((j : ℤ) + 2) * ((j : ℤ) + 1) ^ 2) * sunNumber (a + 2) (j + 1) =
          ((j : ℤ) + 2) * ((j : ℤ) + 1) * U0 * V0 := by
        have hw4' : ((j : ℤ) + 1) * sunNumber (a + 2) (j + 1) = U0 * V0 := hw4
        calc
          (((j : ℤ) + 2) * ((j : ℤ) + 1) ^ 2) * sunNumber (a + 2) (j + 1)
            = ((j : ℤ) + 2) * ((j : ℤ) + 1) * (((j : ℤ) + 1) * sunNumber (a + 2) (j + 1)) := by
                ring
          _ = ((j : ℤ) + 2) * ((j : ℤ) + 1) * U0 * V0 := by rw [hw4']; ring
      calc
        (((j : ℤ) + 2) * ((j : ℤ) + 1) ^ 2) *
            ((((a : ℤ) + 2 + 2) * sunNumber (a + 2 + 1) (j + 1 + 1)) +
              (((a : ℤ) + 2 - 1) * sunNumber (a + 1) (j + 1 + 1)))
          = (((j : ℤ) + 2) * ((j : ℤ) + 1) ^ 2) *
              (((a : ℤ) + 2 + 2) * sunNumber (a + 2 + 1) (j + 1 + 1)) +
            (((j : ℤ) + 2) * ((j : ℤ) + 1) ^ 2) *
              (((a : ℤ) + 2 - 1) * sunNumber (a + 1) (j + 1 + 1)) := by ring
        _ = ((a : ℤ) + 2) * ((a : ℤ) + (j : ℤ) + 5) * ((a : ℤ) + (j : ℤ) + 4) * U0 * V0 +
              ((a : ℤ) - (j : ℤ)) * ((a : ℤ) + 1 - (j : ℤ)) * ((a : ℤ) + 3) * U0 * V0 := by
              rw [hterm1, hterm2]
        _ = (2 * ((a : ℤ) + 2) + 1) *
              (((a : ℤ) + 1 - (j : ℤ)) * ((a : ℤ) + (j : ℤ) + 4) * U0 * V0 +
                2 * (((j : ℤ) + 2) * ((j : ℤ) + 1) * U0 * V0)) := by ring
        _ = (2 * ((a : ℤ) + 2) + 1) *
              ((((j : ℤ) + 2) * ((j : ℤ) + 1) ^ 2) * sunNumber (a + 2) (j + 1 + 1) +
                2 * ((((j : ℤ) + 2) * ((j : ℤ) + 1) ^ 2) * sunNumber (a + 2) (j + 1))) := by
              rw [hterm3, hterm4]
        _ = (((j : ℤ) + 2) * ((j : ℤ) + 1) ^ 2) *
              ((2 * ((a : ℤ) + 2) + 1) *
                (sunNumber (a + 2) (j + 1 + 1) + 2 * sunNumber (a + 2) (j + 1))) := by ring

/-- Three-term recurrence $(n + 2) w_{n+1}(x) + (n - 1) w_{n-1}(x) = (2n + 1)(2x + 1) w_n(x)$ for
$1 \le n$ (with $w_0(x) = 0$). -/
theorem sunPoly_three_term_recurrence {n : ℕ} (hn : 1 ≤ n) :
    C ((n : ℤ) + 2) * sunPoly (n + 1) + C ((n : ℤ) - 1) * sunPoly (n - 1) =
      C (2 * (n : ℤ) + 1) * (2 * X + 1) * sunPoly n := by
  ext m
  have hrec := sunNumber_three_term_recurrence hn m
  rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_sunPoly, coeff_sunPoly]
  have hrhs :
      (C (2 * (n : ℤ) + 1) * (2 * X + 1) * sunPoly n).coeff m =
        (2 * (n : ℤ) + 1) * (sunNumber n (m + 1) + 2 * sunNumber n m) := by
    rw [mul_assoc, coeff_C_mul]
    congr 1
    rw [add_mul, one_mul, coeff_add, coeff_sunPoly]
    cases m with
    | zero =>
      have h2X : (2 * X * sunPoly n).coeff 0 = 0 := by
        rw [mul_assoc, show (2 : Polynomial ℤ) = C 2 by simp, coeff_C_mul, coeff_X_mul_zero,
          mul_zero]
      rw [h2X, sunNumber_zero_right, mul_zero, add_zero, zero_add]
    | succ r =>
      have h2X : (2 * X * sunPoly n).coeff (r + 1) = 2 * sunNumber n (r + 1) := by
        rw [mul_assoc, show (2 : Polynomial ℤ) = C 2 by simp, coeff_C_mul, coeff_X_mul,
          coeff_sunPoly]
      rw [h2X, add_comm]
  rw [hrhs, hrec]

/-- Sun's identity
$(2x + 1)\sum_{k=1}^{n} k(k + 1)(2k + 1)(-1)^{n - k} w_k(x)^2 = n(n + 1)(n + 2) w_n(x) w_{n+1}(x)$
for $1 \le n$. -/
theorem two_mul_X_add_one_mul_sum_sunPoly_sq {n : ℕ} (hn : 1 ≤ n) :
    (2 * X + 1) *
        ∑ k ∈ Icc 1 n,
          C ((-1 : ℤ) ^ (n - k) * (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1)) * sunPoly k ^ 2 =
      C ((n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2)) * sunPoly n * sunPoly (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    have hIcc : Icc (1 : ℕ) 1 = {1} := by decide
    rw [hIcc, sum_singleton]
    simp [sunPoly_one, sunPoly_two]
    ring
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by lia
    specialize ih hm1
    have hsplit : Icc 1 (m + 1 + 1) = insert (m + 1 + 1) (Icc 1 (m + 1)) := by
      ext k
      simp only [mem_insert, mem_Icc]
      lia
    have hnotmem : m + 1 + 1 ∉ Icc 1 (m + 1) := by
      rw [mem_Icc]
      lia
    rw [hsplit, sum_insert hnotmem, mul_add]
    have hprev :
        (∑ k ∈ Icc 1 (m + 1),
          C ((-1 : ℤ) ^ (m + 1 + 1 - k) * (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1)) *
            sunPoly k ^ 2) =
        (-1 : Polynomial ℤ) *
          ∑ k ∈ Icc 1 (m + 1),
            C ((-1 : ℤ) ^ (m + 1 - k) * (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1)) *
              sunPoly k ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Icc] at hk
      have hsub : m + 1 + 1 - k = (m + 1 - k) + 1 := by lia
      rw [hsub, pow_succ]
      have hC : C ((-1 : ℤ) ^ (m + 1 - k) * (-1) * (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1)) =
          (-1 : Polynomial ℤ) *
            C ((-1 : ℤ) ^ (m + 1 - k) * (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1)) := by
        simp only [← C_1, ← C_neg, ← C_mul]
        congr 1
        ring
      rw [hC, mul_assoc]
    rw [hprev]
    have hmul_prev :
        (2 * X + 1) * ((-1 : Polynomial ℤ) *
          ∑ k ∈ Icc 1 (m + 1),
            C ((-1 : ℤ) ^ (m + 1 - k) * (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1)) *
              sunPoly k ^ 2) =
        - (C (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) + 1) * (((m + 1 : ℕ) : ℤ) + 2)) *
            sunPoly (m + 1) * sunPoly (m + 1 + 1)) := by
      calc
        (2 * X + 1) * ((-1 : Polynomial ℤ) *
            ∑ k ∈ Icc 1 (m + 1),
              C ((-1 : ℤ) ^ (m + 1 - k) * (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1)) *
                sunPoly k ^ 2)
          = - ((2 * X + 1) *
              ∑ k ∈ Icc 1 (m + 1),
                C ((-1 : ℤ) ^ (m + 1 - k) * (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1)) *
                  sunPoly k ^ 2) := by ring
        _ = - (C (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) + 1) * (((m + 1 : ℕ) : ℤ) + 2)) *
              sunPoly (m + 1) * sunPoly (m + 1 + 1)) := by rw [ih]
    rw [hmul_prev]
    have hrec := sunPoly_three_term_recurrence (n := m + 1 + 1) (by lia)
    have hsub_self : m + 1 + 1 - (m + 1 + 1) = 0 := by lia
    have hsub_one : m + 1 + 1 - 1 = m + 1 := by lia
    rw [hsub_one] at hrec
    rw [hsub_self, pow_zero, one_mul]
    set N : ℤ := ((m + 1 + 1 : ℕ) : ℤ)
    have hN1 : (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) + 1) * (((m + 1 : ℕ) : ℤ) + 2)) =
        (N - 1) * N * (N + 1) := by
      simp only [N]
      push_cast
      ring
    rw [hN1]
    have hC1 : C (N * (N + 1) * (2 * N + 1)) = C (N * (N + 1)) * C (2 * N + 1) := by
      rw [← C_mul]
    have hC2 : C ((N - 1) * N * (N + 1)) = C (N * (N + 1)) * C (N - 1) := by
      rw [← C_mul]; congr 1; ring
    have hC3 : C (N * (N + 1) * (N + 2)) = C (N * (N + 1)) * C (N + 2) := by
      rw [← C_mul]
    rw [hC1, hC2, hC3]
    calc
      (2 * X + 1) * (C (N * (N + 1)) * C (2 * N + 1) * sunPoly (m + 1 + 1) ^ 2) +
          -(C (N * (N + 1)) * C (N - 1) * sunPoly (m + 1) * sunPoly (m + 1 + 1))
        = C (N * (N + 1)) * sunPoly (m + 1 + 1) *
            (C (2 * N + 1) * (2 * X + 1) * sunPoly (m + 1 + 1) -
              C (N - 1) * sunPoly (m + 1)) := by ring
      _ = C (N * (N + 1)) * sunPoly (m + 1 + 1) *
            (C (N + 2) * sunPoly (m + 1 + 1 + 1)) := by
            rw [← hrec]
            ring
      _ = C (N * (N + 1)) * C (N + 2) * sunPoly (m + 1 + 1) * sunPoly (m + 1 + 1 + 1) := by ring

/-! ### Rising factorial $(x)_n$ helper API -/

/-- Integer-cast product expansion of the rising factorial
$(k)_\beta = \prod_{i=0}^{\beta-1} (k + i)$ matching $(x)_0 = 1$ and
$(x)_n = x(x + 1)\cdots(x + n - 1)$. -/
theorem cast_ascFactorial_eq_prod (k β : ℕ) :
    (k.ascFactorial β : ℤ) = ∏ i ∈ range β, ((k : ℤ) + (i : ℤ)) := by
  induction β with
  | zero => simp
  | succ β ih =>
    rw [Nat.ascFactorial_succ, prod_range_succ, Nat.cast_mul, ih]
    push_cast
    ring

/-- Polynomial specialization `(ascPochhammer ℤ β).eval (k : ℤ) = (k.ascFactorial β : ℤ)`. -/
theorem eval_ascPochhammer_natCast (k β : ℕ) :
    (ascPochhammer ℤ β).eval (k : ℤ) = (k.ascFactorial β : ℤ) := by
  have h := ascPochhammer_nat_eq_ascFactorial k β
  rw [← ascPochhammer_map (Int.ofNatHom) β, eval_map]
  simpa using congr_arg (fun m : ℕ => (m : ℤ)) h

end Papers.arxiv_2507_04653
