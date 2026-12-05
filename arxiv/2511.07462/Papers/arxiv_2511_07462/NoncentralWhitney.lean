module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahid M. Mangontarum, Norlailah M. Madid,
   and Asnawi A. Campong, "Integral Formulas for the Noncentral Tanny-Dowling Polynomials",
   arXiv:2511.07462, https://arxiv.org/abs/2511.07462
   (DOI: https://doi.org/10.29020/nybg.ejpam.v18i4.6743).
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.BooleanChainBound
public import PaperLib.Combinatorics.Enumerative.FubiniPolynomial
public import PaperLib.Combinatorics.Enumerative.Touchard
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Exp

import PaperLib.Combinatorics.Enumerative.Stirling
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Noncentral Whitney Numbers, Noncentral Dowling Polynomials, and Noncentral Tanny–Dowling
Polynomials

This module defines the noncentral Whitney numbers of the second kind $\widetilde{W}_{m, a}(n, k)$,
the noncentral Dowling polynomials $\widetilde{D}_{m, a}(n; x)$, and the noncentral Tanny–Dowling
polynomials $\widetilde{F}_{m, a}(n; x)$ over arbitrary commutative rings, recalls the falling
Pochhammer expansion of powers and monomials, connects $(m, a) = (1, 0)$ specializations to the
canonical Touchard polynomials `Polynomial.touchardPoly` and Fubini polynomials `Polynomial.fubini`,
and establishes closed-form alternating binomial formulas and formal exponential generating series.

## Main declarations

- `Papers.arxiv_2511_07462.pow_eq_sum_stirlingSecond_mul_descPochhammer`,
  `Papers.arxiv_2511_07462.X_pow_eq_sum_stirlingSecond_descPochhammer`: falling Pochhammer basis
  expansions $x^n = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} (x)_k$ and
  $X^n = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} (X)_k$.
- `Papers.arxiv_2511_07462.noncentralWhitneySecond`: noncentral Whitney numbers of the second
  kind $\widetilde{W}_{m, a}(n, k)$ over any commutative ring $R$, with recurrence, vanishing,
  Stirling specialization $\widetilde{W}_{1, 0}(n, k) = \genfrac{\{}{\}}{0pt}{}{n}{k}$, and
  explicit alternating binomial formula.
- `Papers.arxiv_2511_07462.noncentralDowlingPoly`,
  `Papers.arxiv_2511_07462.noncentralTannyDowlingPoly`: noncentral Dowling polynomials
  $\widetilde{D}_{m, a}(n; x)$ and noncentral Tanny–Dowling polynomials
  $\widetilde{F}_{m, a}(n; x)$ in $R[X]$, with $(m, a) = (1, 0)$ specializations to
  `Polynomial.touchardPoly` and `Polynomial.fubini`, plus
  `Papers.arxiv_2511_07462.eval_fubini_one` ($F_n(1) = \mathrm{orderedBell}(n)$).
- `Papers.arxiv_2511_07462.noncentralWhitneySecondSeries`,
  `Papers.arxiv_2511_07462.noncentralTannyDowlingSeries`,
  `Papers.arxiv_2511_07462.fubiniSeries_mul_one_sub`,
  `Papers.arxiv_2511_07462.orderedBellSeries_mul_two_sub_exp`: formal exponential generating
  series over any commutative $\mathbb{Q}$-algebra $R$, proving
  $k!\, m^k \sum_{n=0}^{\infty} \widetilde{W}_{m, a}(n, k) \frac{Z^n}{n!}
    = e^{-aZ}(e^{mZ} - 1)^k$ and
  $\left(\sum_{n=0}^{\infty} \widetilde{F}_{m, a}(n; x) \frac{Z^n}{n!}\right)
    (m - x(e^{mZ} - 1)) = m e^{-aZ}$.

## Source correspondence

Formalizes the definitions, explicit formulas, and formal exponential generating functions from
`Integral_Formulas_for_the_Noncentral_Tanny-Dowling_polynomials.tex`
(`arXiv:2511.07462`):
- Eq. (1) (lines 79–81):
  `Papers.arxiv_2511_07462.pow_eq_sum_stirlingSecond_mul_descPochhammer`,
  `Papers.arxiv_2511_07462.X_pow_eq_sum_stirlingSecond_descPochhammer`.
- `\label{eq:geopoly}` (line 84): `Polynomial.fubini`, `Polynomial.eval_fubini`,
  `Papers.arxiv_2511_07462.eval_fubini_eq_sum`.
- `\label{eq:geopoly-egf}` (line 88): `Papers.arxiv_2511_07462.fubiniSeries_mul_one_sub`.
- Eq. (4) (line 92) and Eq. (5) (line 96): `Papers.arxiv_2511_07462.eval_fubini_one`,
  `Papers.arxiv_2511_07462.orderedBellSeries_mul_two_sub_exp`.
- Eq. (10) (line 117): `Polynomial.touchardPoly`,
  `Papers.arxiv_2511_07462.eval_touchardPoly_eq_sum`,
  `Papers.arxiv_2511_07462.noncentralDowlingPoly_one_zero`.
- `\label{eq:noncentralTDpoly}` (line 131):
  `Papers.arxiv_2511_07462.noncentralTannyDowlingPoly`,
  `Papers.arxiv_2511_07462.eval_noncentralTannyDowlingPoly`.
- `\label{eq:noncentralTDpoly-egf}` (line 135):
  `Papers.arxiv_2511_07462.noncentralTannyDowlingSeries_mul`.
- Explicit formula of $\widetilde{W}_{m, a}(n, k)$ (line 192):
  `Papers.arxiv_2511_07462.factorial_mul_pow_mul_noncentralWhitneySecond`,
  `Papers.arxiv_2511_07462.noncentralWhitneySecond_eq_sum_choose`.
- Noncentral Dowling polynomial definition (line 207):
  `Papers.arxiv_2511_07462.noncentralDowlingPoly`,
  `Papers.arxiv_2511_07462.eval_noncentralDowlingPoly`.

## Formalization Notes

None for the formal identities in this module (see `README.md#formalization-notes` for
typographical notes on the source TeX equations).
-/

public section

namespace Papers.arxiv_2511_07462

open Finset Polynomial

/-! ### Stirling numbers and falling Pochhammer basis -/

section StirlingPochhammer

/-- Falling-factorial basis expansion of powers:
$x^n = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} (x)_k$ over any ring $R$. -/
theorem pow_eq_sum_stirlingSecond_mul_descPochhammer {R : Type*} [Ring R] (n : ℕ) (x : R) :
    x ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : R) * (descPochhammer R k).eval x := by
  exact TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval n x

/-- Falling-factorial polynomial basis expansion of monomials:
$X^n = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} (X)_k$ in $R[X]$ over any ring $R$. -/
theorem X_pow_eq_sum_stirlingSecond_descPochhammer (R : Type*) [Ring R] (n : ℕ) :
    (Polynomial.X : R[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : R) • descPochhammer R k := by
  exact _root_.X_pow_eq_sum_stirlingSecond_descPochhammer R n

end StirlingPochhammer

/-! ### Noncentral Whitney numbers of the second kind -/

section CommRing

variable {R : Type*} [CommRing R]

/-- The noncentral Whitney numbers of the second kind $\widetilde{W}_{m, a}(n, k)$ over a
commutative ring $R$, defined recursively by $\widetilde{W}_{m, a}(0, 0) = 1$,
$\widetilde{W}_{m, a}(0, k + 1) = 0$,
$\widetilde{W}_{m, a}(n + 1, 0) = (-a)\,\widetilde{W}_{m, a}(n, 0)$, and
$\widetilde{W}_{m, a}(n + 1, k + 1) = \widetilde{W}_{m, a}(n, k) +
(m(k + 1) - a)\,\widetilde{W}_{m, a}(n, k + 1)$. -/
def noncentralWhitneySecond (m a : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (-a) * noncentralWhitneySecond m a n 0
  | n + 1, k + 1 =>
      noncentralWhitneySecond m a n k +
        (m * ((k + 1 : ℕ) : R) - a) * noncentralWhitneySecond m a n (k + 1)

/-- Definitional pattern-matching unfolding of
`Papers.arxiv_2511_07462.noncentralWhitneySecond`. -/
theorem noncentralWhitneySecond_def (m a : R) (n k : ℕ) :
    noncentralWhitneySecond m a n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n' + 1, 0 => (-a) * noncentralWhitneySecond m a n' 0
      | n' + 1, k' + 1 =>
          noncentralWhitneySecond m a n' k' +
            (m * ((k' + 1 : ℕ) : R) - a) * noncentralWhitneySecond m a n' (k' + 1) := by
  cases n <;> cases k <;> rfl

/-- Base value $\widetilde{W}_{m, a}(0, 0) = 1$ (specializing `noncentralWhitneySecond_self`). -/
theorem noncentralWhitneySecond_zero_zero (m a : R) :
    noncentralWhitneySecond m a 0 0 = 1 := by
  rfl

/-- Upper-row vanishing $\widetilde{W}_{m, a}(0, k + 1) = 0$. -/
@[simp, grind =]
theorem noncentralWhitneySecond_zero_succ (m a : R) (k : ℕ) :
    noncentralWhitneySecond m a 0 (k + 1) = 0 := by
  rfl

/-- Zeroth-column recurrence $\widetilde{W}_{m, a}(n + 1, 0) = (-a)\,\widetilde{W}_{m, a}(n, 0)$. -/
theorem noncentralWhitneySecond_succ_zero (m a : R) (n : ℕ) :
    noncentralWhitneySecond m a (n + 1) 0 = (-a) * noncentralWhitneySecond m a n 0 := by
  rfl

/-- Triangular recurrence for $\widetilde{W}_{m, a}(n + 1, k + 1)$. -/
theorem noncentralWhitneySecond_succ_succ (m a : R) (n k : ℕ) :
    noncentralWhitneySecond m a (n + 1) (k + 1) =
      noncentralWhitneySecond m a n k +
        (m * ((k + 1 : ℕ) : R) - a) * noncentralWhitneySecond m a n (k + 1) := by
  rfl

/-- Closed form for the zeroth column: $\widetilde{W}_{m, a}(n, 0) = (-a)^n$. -/
@[simp, grind =]
theorem noncentralWhitneySecond_zero_right (m a : R) (n : ℕ) :
    noncentralWhitneySecond m a n 0 = (-a) ^ n := by
  induction n with
  | zero => rw [noncentralWhitneySecond_zero_zero, pow_zero]
  | succ n ih => rw [noncentralWhitneySecond_succ_zero, ih, pow_succ']

/-- Vanishing above the main diagonal: $\widetilde{W}_{m, a}(n, k) = 0$ for $n < k$. -/
theorem noncentralWhitneySecond_eq_zero_of_lt (m a : R) {n k : ℕ} (h : n < k) :
    noncentralWhitneySecond m a n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ k => exact noncentralWhitneySecond_zero_succ m a k
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      rw [noncentralWhitneySecond_succ_succ, ih (Nat.lt_of_succ_lt_succ h),
        ih (Nat.lt_of_succ_lt h), mul_zero, add_zero]

/-- Diagonal evaluation: $\widetilde{W}_{m, a}(n, n) = 1$. -/
@[simp, grind =]
theorem noncentralWhitneySecond_self (m a : R) (n : ℕ) :
    noncentralWhitneySecond m a n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [noncentralWhitneySecond_succ_succ, ih,
      noncentralWhitneySecond_eq_zero_of_lt m a (Nat.lt_succ_self n), mul_zero, add_zero]

/-- Ring homomorphisms preserve `Papers.arxiv_2511_07462.noncentralWhitneySecond`. -/
@[simp]
theorem map_noncentralWhitneySecond {S : Type*} [CommRing S] (f : R →+* S) (m a : R) (n k : ℕ) :
    f (noncentralWhitneySecond m a n k) = noncentralWhitneySecond (f m) (f a) n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [noncentralWhitneySecond_zero_zero, noncentralWhitneySecond_zero_zero, map_one]
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [noncentralWhitneySecond_succ_zero, noncentralWhitneySecond_succ_zero, map_mul, map_neg,
        ih]
    | succ k =>
      rw [noncentralWhitneySecond_succ_succ, noncentralWhitneySecond_succ_succ, map_add, map_mul,
        map_sub, map_mul, map_natCast, ih, ih]

/-- Specialization to Stirling numbers of the second kind:
$\widetilde{W}_{1, 0}(n, k) = \genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
@[simp, grind =]
theorem noncentralWhitneySecond_one_zero (n k : ℕ) :
    noncentralWhitneySecond (1 : R) 0 n k = (Nat.stirlingSecond n k : R) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [noncentralWhitneySecond_zero_zero]; simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [noncentralWhitneySecond_zero_right, neg_zero, zero_pow (Nat.succ_ne_zero n),
        Nat.stirlingSecond_succ_zero, Nat.cast_zero]
    | succ k =>
      rw [noncentralWhitneySecond_succ_succ, ih k, ih (k + 1), one_mul, sub_zero,
        Nat.stirlingSecond_succ_succ]
      push_cast
      ring

/-- Division-free explicit alternating binomial formula over any commutative ring:
$k!\, m^k\, \widetilde{W}_{m, a}(n, k) = \sum_{j=0}^{k} \binom{k}{j} (-1)^{k - j} (m j - a)^n$. -/
theorem factorial_mul_pow_mul_noncentralWhitneySecond (m a : R) (n k : ℕ) :
    (k.factorial : R) * m ^ k * noncentralWhitneySecond m a n k =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : R) * (-1 : R) ^ (k - j) * (m * (j : R) - a) ^ n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [noncentralWhitneySecond_zero_succ, mul_zero]
      have hbin := add_pow (1 : R) (-1 : R) (k + 1)
      rw [add_neg_cancel, zero_pow (Nat.succ_ne_zero k)] at hbin
      refine hbin.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      simp [mul_comm]
  | succ n ih =>
    cases k with
    | zero => simp [noncentralWhitneySecond_zero_right]
    | succ k =>
      have hlhs :
          ((k + 1).factorial : R) * m ^ (k + 1) * noncentralWhitneySecond m a (n + 1) (k + 1) =
            ((k + 1 : ℕ) : R) * m * ((k.factorial : R) * m ^ k * noncentralWhitneySecond m a n k) +
              (m * ((k + 1 : ℕ) : R) - a) *
                (((k + 1).factorial : R) * m ^ (k + 1) *
                  noncentralWhitneySecond m a n (k + 1)) := by
        rw [noncentralWhitneySecond_succ_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring
      rw [hlhs, ih k, ih (k + 1)]
      have hterm :
          ∀ j ∈ Finset.range (k + 2),
            ((k + 1).choose j : R) * (-1 : R) ^ (k + 1 - j) * (m * (j : R) - a) ^ (n + 1) =
              (m * ((k + 1 : ℕ) : R) - a) *
                  (((k + 1).choose j : R) * (-1 : R) ^ (k + 1 - j) * (m * (j : R) - a) ^ n) +
                m * (((k + 1 - j : ℕ) : R) * ((k + 1).choose j : R)) *
                  (-(-1 : R) ^ (k + 1 - j)) * (m * (j : R) - a) ^ n := fun j hj ↦ by
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), pow_succ]; ring
      symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, add_comm]
      congr 1
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, zero_mul,
        zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt : j < k + 1 := Finset.mem_range.mp hj
      have hchoose : (k + 1 - j) * (k + 1).choose j = (k + 1) * k.choose j := by
        linarith [Nat.choose_mul_succ_eq k j]
      have hpow : -(-1 : R) ^ (k + 1 - j) = (-1 : R) ^ (k - j) := by
        rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]; ring
      have hchooseR : (((k + 1 - j : ℕ) : R) * ((k + 1).choose j : R)) =
          ((k + 1 : ℕ) : R) * (k.choose j : R) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, hchoose]
      rw [hchooseR, hpow]
      ring

end CommRing

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- Explicit closed-form formula for the noncentral Whitney numbers of the second kind over a
characteristic-zero field for $m \ne 0$:
$\widetilde{W}_{m, a}(n, k) =
\frac{1}{m^k k!} \sum_{j=0}^{k} \binom{k}{j} (-1)^{k - j} (m j - a)^n$. -/
theorem noncentralWhitneySecond_eq_sum_choose {m : K} (hm : m ≠ 0) (a : K) (n k : ℕ) :
    noncentralWhitneySecond m a n k =
      (1 / (m ^ k * (k.factorial : K))) *
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : K) * (-1 : K) ^ (k - j) * (m * (j : K) - a) ^ n := by
  have hfac : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmk : m ^ k ≠ 0 := pow_ne_zero k hm
  have hmul := factorial_mul_pow_mul_noncentralWhitneySecond m a n k
  rw [one_div, eq_inv_mul_iff_mul_eq₀ (mul_ne_zero hmk hfac)]
  linear_combination hmul

end Field

/-! ### Noncentral Dowling and noncentral Tanny–Dowling polynomials -/

section Polynomials

variable {R : Type*} [CommRing R]

/-- The $n$-th noncentral Dowling polynomial
$\widetilde{D}_{m, a}(n; X) = \sum_{k=0}^{n} \widetilde{W}_{m, a}(n, k) X^k \in R[X]$. -/
noncomputable def noncentralDowlingPoly (m a : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (noncentralWhitneySecond m a n k)

/-- The $n$-th noncentral Tanny–Dowling polynomial
$\widetilde{F}_{m, a}(n; X) = \sum_{k=0}^{n} k!\, \widetilde{W}_{m, a}(n, k) X^k \in R[X]$. -/
noncomputable def noncentralTannyDowlingPoly (m a : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.monomial k ((k.factorial : R) * noncentralWhitneySecond m a n k)

/-- Definitional expansion of `Papers.arxiv_2511_07462.noncentralDowlingPoly`. -/
theorem noncentralDowlingPoly_def (m a : R) (n : ℕ) :
    noncentralDowlingPoly m a n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (noncentralWhitneySecond m a n k) := by
  rfl

/-- Definitional expansion of `Papers.arxiv_2511_07462.noncentralTannyDowlingPoly`. -/
theorem noncentralTannyDowlingPoly_def (m a : R) (n : ℕ) :
    noncentralTannyDowlingPoly m a n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.monomial k ((k.factorial : R) * noncentralWhitneySecond m a n k) := by
  rfl

/-- Evaluation of the noncentral Dowling polynomial:
$\widetilde{D}_{m, a}(n; x) = \sum_{k=0}^{n} \widetilde{W}_{m, a}(n, k) x^k$. -/
@[simp, grind =]
theorem eval_noncentralDowlingPoly (m a : R) (n : ℕ) (x : R) :
    (noncentralDowlingPoly m a n).eval x =
      ∑ k ∈ Finset.range (n + 1), noncentralWhitneySecond m a n k * x ^ k := by
  simp [noncentralDowlingPoly_def, Polynomial.eval_finsetSum]

/-- Evaluation of the noncentral Tanny–Dowling polynomial:
$\widetilde{F}_{m, a}(n; x) = \sum_{k=0}^{n} k!\, \widetilde{W}_{m, a}(n, k) x^k$. -/
@[simp, grind =]
theorem eval_noncentralTannyDowlingPoly (m a : R) (n : ℕ) (x : R) :
    (noncentralTannyDowlingPoly m a n).eval x =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : R) * noncentralWhitneySecond m a n k * x ^ k := by
  simp [noncentralTannyDowlingPoly_def, Polynomial.eval_finsetSum]

/-- Coefficient of $X^k$ in `Papers.arxiv_2511_07462.noncentralDowlingPoly`. -/
@[simp]
theorem coeff_noncentralDowlingPoly (m a : R) (n k : ℕ) :
    (noncentralDowlingPoly m a n).coeff k = noncentralWhitneySecond m a n k := by
  simp only [noncentralDowlingPoly_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases h : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h)) hnot
  · rw [noncentralWhitneySecond_eq_zero_of_lt m a (Nat.lt_of_not_ge h)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
    simp [hjk]

/-- Coefficient of $X^k$ in `Papers.arxiv_2511_07462.noncentralTannyDowlingPoly`. -/
@[simp]
theorem coeff_noncentralTannyDowlingPoly (m a : R) (n k : ℕ) :
    (noncentralTannyDowlingPoly m a n).coeff k =
      (k.factorial : R) * noncentralWhitneySecond m a n k := by
  simp only [noncentralTannyDowlingPoly_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases h : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h)) hnot
  · rw [noncentralWhitneySecond_eq_zero_of_lt m a (Nat.lt_of_not_ge h), mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
    simp [hjk]

/-- Specialization $\widetilde{D}_{1, 0}(n; X) = P_n(X)$ to the classical Touchard
(exponential) polynomial `Polynomial.touchardPoly`. -/
@[simp, grind =]
theorem noncentralDowlingPoly_one_zero (n : ℕ) :
    noncentralDowlingPoly (1 : R) 0 n = Polynomial.touchardPoly R n := by
  rw [noncentralDowlingPoly_def, Polynomial.touchardPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [noncentralWhitneySecond_one_zero, Polynomial.C_mul_X_pow_eq_monomial]

/-- Specialization $\widetilde{F}_{1, 0}(n; X) = F_n(X)$ to the classical Fubini (geometric)
polynomial `Polynomial.fubini`. -/
@[simp, grind =]
theorem noncentralTannyDowlingPoly_one_zero (n : ℕ) :
    noncentralTannyDowlingPoly (1 : R) 0 n = Polynomial.fubini R n := by
  rw [noncentralTannyDowlingPoly_def, Polynomial.fubini_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [noncentralWhitneySecond_one_zero, Polynomial.C_mul_X_pow_eq_monomial]

/-- Evaluation at $x = 1$: $F_n(1) = \mathrm{orderedBell}(n)$ (geometric/Fubini numbers). -/
theorem eval_fubini_one (n : ℕ) :
    (Polynomial.fubini R n).eval 1 = (Nat.orderedBell n : R) := by
  rw [Polynomial.eval_fubini, fubiniPoly_one_right]

/-- Explicit evaluation of the classical Touchard (exponential) polynomial (Eq. (10)):
$\phi_n(x) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} x^k$. -/
theorem eval_touchardPoly_eq_sum (n : ℕ) (x : R) :
    (Polynomial.touchardPoly R n).eval x =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : R) * x ^ k := by
  simpa [noncentralDowlingPoly_one_zero, noncentralWhitneySecond_one_zero] using
    eval_noncentralDowlingPoly (1 : R) 0 n x

/-- Explicit evaluation of the classical Fubini (geometric) polynomial (Eq. (2)):
$w_n(x) = \sum_{k=0}^{n} k! \genfrac{\{}{\}}{0pt}{}{n}{k} x^k$. -/
theorem eval_fubini_eq_sum (n : ℕ) (x : R) :
    (Polynomial.fubini R n).eval x =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : R) * (Nat.stirlingSecond n k : R) * x ^ k := by
  simpa [noncentralTannyDowlingPoly_one_zero, noncentralWhitneySecond_one_zero] using
    eval_noncentralTannyDowlingPoly (1 : R) 0 n x

/-- Base evaluation $\widetilde{D}_{m, a}(0; X) = 1$. -/
@[simp]
theorem noncentralDowlingPoly_zero (m a : R) : noncentralDowlingPoly m a 0 = 1 := by
  simp [noncentralDowlingPoly_def]

/-- Base evaluation $\widetilde{F}_{m, a}(0; X) = 1$. -/
@[simp]
theorem noncentralTannyDowlingPoly_zero (m a : R) : noncentralTannyDowlingPoly m a 0 = 1 := by
  simp [noncentralTannyDowlingPoly_def]

/-- Ring homomorphisms preserve `Papers.arxiv_2511_07462.noncentralDowlingPoly`. -/
@[simp]
theorem map_noncentralDowlingPoly {S : Type*} [CommRing S] (f : R →+* S) (m a : R) (n : ℕ) :
    (noncentralDowlingPoly m a n).map f = noncentralDowlingPoly (f m) (f a) n := by
  simp [noncentralDowlingPoly_def, Polynomial.map_sum]

/-- Ring homomorphisms preserve `Papers.arxiv_2511_07462.noncentralTannyDowlingPoly`. -/
@[simp]
theorem map_noncentralTannyDowlingPoly {S : Type*} [CommRing S] (f : R →+* S) (m a : R) (n : ℕ) :
    (noncentralTannyDowlingPoly m a n).map f = noncentralTannyDowlingPoly (f m) (f a) n := by
  simp [noncentralTannyDowlingPoly_def, Polynomial.map_sum]

end Polynomials

/-! ### Formal exponential generating series -/

section FormalEGF

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $k$-th formal exponential generating series of the noncentral Whitney numbers of the second
kind:
$\sum_{n=0}^{\infty} \widetilde{W}_{m, a}(n, k) \frac{Z^n}{n!} \in R\llbracket Z \rrbracket$. -/
def noncentralWhitneySecondSeries (m a : R) (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦
    noncentralWhitneySecond m a n k * algebraMap ℚ R (1 / (n.factorial : ℚ))

/-- The formal exponential generating series of the noncentral Tanny–Dowling polynomials evaluated
at $x \in R$:
$\sum_{n=0}^{\infty} \widetilde{F}_{m, a}(n; x) \frac{Z^n}{n!} \in R\llbracket Z \rrbracket$. -/
noncomputable def noncentralTannyDowlingSeries (m a x : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦
    (noncentralTannyDowlingPoly m a n).eval x * algebraMap ℚ R (1 / (n.factorial : ℚ))

/-- Definitional unfolding of `Papers.arxiv_2511_07462.noncentralWhitneySecondSeries`. -/
theorem noncentralWhitneySecondSeries_def (m a : R) (k : ℕ) :
    noncentralWhitneySecondSeries m a k =
      PowerSeries.mk fun n ↦
        noncentralWhitneySecond m a n k * algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
  rfl

/-- Definitional unfolding of `Papers.arxiv_2511_07462.noncentralTannyDowlingSeries`. -/
theorem noncentralTannyDowlingSeries_def (m a x : R) :
    noncentralTannyDowlingSeries m a x =
      PowerSeries.mk fun n ↦
        (noncentralTannyDowlingPoly m a n).eval x * algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
  rfl

/-- Coefficient of $Z^n$ in `Papers.arxiv_2511_07462.noncentralWhitneySecondSeries`. -/
@[simp, grind =]
theorem coeff_noncentralWhitneySecondSeries (m a : R) (k n : ℕ) :
    PowerSeries.coeff n (noncentralWhitneySecondSeries m a k) =
      noncentralWhitneySecond m a n k * algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
  rw [noncentralWhitneySecondSeries_def, PowerSeries.coeff_mk]

/-- Coefficient of $Z^n$ in `Papers.arxiv_2511_07462.noncentralTannyDowlingSeries`. -/
@[simp, grind =]
theorem coeff_noncentralTannyDowlingSeries (m a x : R) (n : ℕ) :
    PowerSeries.coeff n (noncentralTannyDowlingSeries m a x) =
      (noncentralTannyDowlingPoly m a n).eval x * algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
  rw [noncentralTannyDowlingSeries_def, PowerSeries.coeff_mk]

/-- Zeroth column exponential generating series:
$\sum_{n=0}^{\infty} \widetilde{W}_{m, a}(n, 0) \frac{Z^n}{n!} = e^{-aZ}$. -/
@[simp]
theorem noncentralWhitneySecondSeries_zero (m a : R) :
    noncentralWhitneySecondSeries m a 0 = PowerSeries.rescale (-a) (PowerSeries.exp R) := by
  ext n
  simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]

/-- Formal exponential generating identity for
`Papers.arxiv_2511_07462.noncentralWhitneySecondSeries`:
$k!\, m^k \sum_{n=0}^{\infty} \widetilde{W}_{m, a}(n, k) \frac{Z^n}{n!}
  = e^{-aZ}(e^{mZ} - 1)^k$. -/
theorem factorial_mul_pow_mul_noncentralWhitneySecondSeries (m a : R) (k : ℕ) :
    PowerSeries.C ((k.factorial : R) * m ^ k) * noncentralWhitneySecondSeries m a k =
      PowerSeries.rescale (-a) (PowerSeries.exp R) *
        (PowerSeries.rescale m (PowerSeries.exp R) - 1) ^ k := by
  have hsub :
      (PowerSeries.rescale m (PowerSeries.exp R) - 1) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          PowerSeries.C ((k.choose j : R) * (-1 : R) ^ (k - j)) *
            PowerSeries.rescale (m * (j : R)) (PowerSeries.exp R) := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : (PowerSeries.rescale m (PowerSeries.exp R)) ^ j =
        PowerSeries.rescale (m * (j : R)) (PowerSeries.exp R) := by
      rw [← map_pow, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.rescale_rescale, mul_comm]
    have hneg : (-1 : PowerSeries R) ^ (k - j) = PowerSeries.C ((-1 : R) ^ (k - j)) := by
      rw [← map_one PowerSeries.C, ← map_neg, ← map_pow]
    rw [hpow, hneg, ← map_natCast PowerSeries.C (k.choose j), map_mul]
    ring
  rw [hsub, Finset.mul_sum]
  ext n
  rw [PowerSeries.coeff_C_mul, coeff_noncentralWhitneySecondSeries, map_sum,
    ← mul_assoc, factorial_mul_pow_mul_noncentralWhitneySecond, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprod :
      PowerSeries.rescale (-a) (PowerSeries.exp R) *
          (PowerSeries.C ((k.choose j : R) * (-1 : R) ^ (k - j)) *
            PowerSeries.rescale (m * (j : R)) (PowerSeries.exp R)) =
        PowerSeries.C ((k.choose j : R) * (-1 : R) ^ (k - j)) *
          PowerSeries.rescale (m * (j : R) - a) (PowerSeries.exp R) := by
    rw [mul_left_comm, PowerSeries.exp_mul_exp_eq_exp_add, sub_eq_add_neg, add_comm]
  rw [hprod, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]; ring

private lemma coeff_noncentralWhitneySecondSeries_mul_exp_sub_one (m a : R) (k n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.rescale m (PowerSeries.exp R) - 1) *
          noncentralWhitneySecondSeries m a k) =
      ((k + 1 : ℕ) : R) * m *
        PowerSeries.coeff n (noncentralWhitneySecondSeries m a (k + 1)) := by
  have hrec :
      (PowerSeries.rescale m (PowerSeries.exp R) - 1) * noncentralWhitneySecondSeries m a k =
        PowerSeries.C (((k + 1 : ℕ) : R) * m) * noncentralWhitneySecondSeries m a (k + 1) := by
    ext r
    rw [PowerSeries.coeff_C_mul, coeff_noncentralWhitneySecondSeries, PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_one,
      coeff_noncentralWhitneySecondSeries]
    have hcoeff_step :
        ∀ t ∈ Finset.range (r + 1),
          (m ^ t * algebraMap ℚ R (1 / (t.factorial : ℚ)) - if t = 0 then 1 else 0) *
              (noncentralWhitneySecond m a (r - t) k *
                algebraMap ℚ R (1 / ((r - t).factorial : ℚ))) =
            (if t = 0 then 0
             else (r.choose t : R) * m ^ t * noncentralWhitneySecond m a (r - t) k) *
              algebraMap ℚ R (1 / (r.factorial : ℚ)) := by
      intro t ht
      have hle : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      by_cases ht0 : t = 0
      · subst ht0; simp
      · simp only [ht0, ↓reduceIte, sub_zero]
        have hq :
            (1 / (t.factorial : ℚ)) * (1 / ((r - t).factorial : ℚ)) =
              (r.choose t : ℚ) * (1 / (r.factorial : ℚ)) := by
          have hchoose : (r.choose t : ℚ) * (t.factorial : ℚ) * ((r - t).factorial : ℚ) =
              (r.factorial : ℚ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
          have ht' : (t.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
          have hrt' : ((r - t).factorial : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - t))
          have hr' : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
          field_simp
          linarith
        have hqR := congrArg (algebraMap ℚ R) hq
        simp only [map_mul, map_natCast] at hqR
        calc m ^ t * algebraMap ℚ R (1 / (t.factorial : ℚ)) *
              (noncentralWhitneySecond m a (r - t) k *
                algebraMap ℚ R (1 / ((r - t).factorial : ℚ)))
            = m ^ t * noncentralWhitneySecond m a (r - t) k *
                (algebraMap ℚ R (1 / (t.factorial : ℚ)) *
                  algebraMap ℚ R (1 / ((r - t).factorial : ℚ))) := by ring
          _ = (r.choose t : R) * m ^ t * noncentralWhitneySecond m a (r - t) k *
                algebraMap ℚ R (1 / (r.factorial : ℚ)) := by rw [hqR]; ring
    rw [Finset.sum_congr rfl hcoeff_step, ← Finset.sum_mul, ← mul_assoc]
    congr 1
    clear hcoeff_step
    induction r generalizing k with
    | zero => simp
    | succ r ihr =>
      rw [noncentralWhitneySecond_succ_succ, mul_add, Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero]
      have hpascal :
          ∀ t ∈ Finset.range (r + 1),
            (if t + 1 = 0 then (0 : R)
             else ((r + 1).choose (t + 1) : R) * m ^ (t + 1) *
                noncentralWhitneySecond m a (r + 1 - (t + 1)) k) =
              ((r.choose t : R) * m ^ (t + 1) * noncentralWhitneySecond m a (r - t) k) +
                ((r.choose (t + 1) : R) * m ^ (t + 1) * noncentralWhitneySecond m a (r - t) k) :=
        fun t _ ↦ by
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_add_right, Nat.choose_succ_succ,
            Nat.cast_add]
          ring
      rw [Finset.sum_congr rfl hpascal, Finset.sum_add_distrib]
      have hsum1 :
          ∑ t ∈ Finset.range (r + 1),
              (r.choose t : R) * m ^ (t + 1) * noncentralWhitneySecond m a (r - t) k =
            m * noncentralWhitneySecond m a r k +
              m * ∑ t ∈ Finset.range (r + 1),
                (if t = 0 then (0 : R)
                 else (r.choose t : R) * m ^ t * noncentralWhitneySecond m a (r - t) k) := by
        rw [Finset.mul_sum, Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, one_mul,
          Nat.sub_zero, mul_zero, add_zero, Nat.succ_ne_zero]
        rw [add_comm, pow_one]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [pow_succ m (t + 1)]
        ring
      have hsum2 :
          ∑ t ∈ Finset.range (r + 1),
              (r.choose (t + 1) : R) * m ^ (t + 1) * noncentralWhitneySecond m a (r - t) k =
            (if k = 0 then (-a) * ∑ t ∈ Finset.range (r + 1),
                (if t = 0 then (0 : R)
                 else (r.choose t : R) * m ^ t * noncentralWhitneySecond m a (r - t) 0)
             else
              (∑ t ∈ Finset.range (r + 1),
                (if t = 0 then (0 : R)
                 else (r.choose t : R) * m ^ t * noncentralWhitneySecond m a (r - t) (k - 1))) +
              (m * (k : R) - a) * ∑ t ∈ Finset.range (r + 1),
                (if t = 0 then (0 : R)
                 else (r.choose t : R) * m ^ t * noncentralWhitneySecond m a (r - t) k)) := by
        have hdrop :
            ∑ t ∈ Finset.range (r + 1),
                (r.choose (t + 1) : R) * m ^ (t + 1) * noncentralWhitneySecond m a (r - t) k =
              ∑ t ∈ Finset.range r,
                (r.choose (t + 1) : R) * m ^ (t + 1) * noncentralWhitneySecond m a (r - t) k := by
          rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r),
            Nat.cast_zero, zero_mul, zero_mul, add_zero]
        have hshift :
            ∀ k',
              ∑ t ∈ Finset.range (r + 1),
                  (if t = 0 then (0 : R)
                   else (r.choose t : R) * m ^ t * noncentralWhitneySecond m a (r - t) k') =
                ∑ t ∈ Finset.range r,
                  (r.choose (t + 1) : R) * m ^ (t + 1) *
                    noncentralWhitneySecond m a (r - (t + 1)) k' := fun k' ↦ by
          rw [Finset.sum_range_succ']
          simp only [↓reduceIte, add_zero]
          exact Finset.sum_congr rfl fun t _ ↦ by simp
        rw [hdrop]
        cases k with
        | zero =>
          simp only [↓reduceIte, hshift 0, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hlt : t < r := Finset.mem_range.mp ht
          rw [show r - t = (r - (t + 1)) + 1 by omega, noncentralWhitneySecond_succ_zero]
          ring
        | succ k' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hshift k',
            hshift (k' + 1), Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hlt : t < r := Finset.mem_range.mp ht
          rw [show r - t = (r - (t + 1)) + 1 by omega, noncentralWhitneySecond_succ_succ]
          ring
      rw [hsum1, hsum2]
      cases k with
      | zero => simp only [↓reduceIte, ihr 0, zero_add, Nat.cast_one, one_mul]; ring
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ihr k', ihr (k' + 1)]
        push_cast
        ring
  rw [hrec, PowerSeries.coeff_C_mul]

/-- Formal exponential generating function identity for the noncentral Tanny–Dowling polynomials:
$\left(\sum_{n=0}^{\infty} \widetilde{F}_{m, a}(n; x) \frac{Z^n}{n!}\right)
  (m - x(e^{mZ} - 1)) = m e^{-aZ}$
in $R\llbracket Z \rrbracket$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem noncentralTannyDowlingSeries_mul (m a x : R) :
    noncentralTannyDowlingSeries m a x *
        (PowerSeries.C m - PowerSeries.C x * (PowerSeries.rescale m (PowerSeries.exp R) - 1)) =
      PowerSeries.C m * PowerSeries.rescale (-a) (PowerSeries.exp R) := by
  ext n
  have h1 :
      PowerSeries.coeff n (noncentralTannyDowlingSeries m a x * PowerSeries.C m) =
        ∑ k ∈ Finset.range (n + 1),
          m * (k.factorial : R) * x ^ k *
            PowerSeries.coeff n (noncentralWhitneySecondSeries m a k) := by
    rw [mul_comm, PowerSeries.coeff_C_mul, coeff_noncentralTannyDowlingSeries,
      eval_noncentralTannyDowlingPoly, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_noncentralWhitneySecondSeries]; ring
  have h2 :
      PowerSeries.coeff n
          (noncentralTannyDowlingSeries m a x *
            (PowerSeries.C x * (PowerSeries.rescale m (PowerSeries.exp R) - 1))) =
        ∑ k ∈ Finset.range (n + 1),
          (k.factorial : R) * x ^ (k + 1) *
            PowerSeries.coeff n
              ((PowerSeries.rescale m (PowerSeries.exp R) - 1) *
                noncentralWhitneySecondSeries m a k) := by
    have hrearr :
        noncentralTannyDowlingSeries m a x *
            (PowerSeries.C x * (PowerSeries.rescale m (PowerSeries.exp R) - 1)) =
          PowerSeries.C x *
            ((PowerSeries.rescale m (PowerSeries.exp R) - 1) *
              noncentralTannyDowlingSeries m a x) := by ring
    rw [hrearr, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [coeff_noncentralTannyDowlingSeries, eval_noncentralTannyDowlingPoly]
    have hswap :
        ∀ t ∈ Finset.range (n + 1),
          PowerSeries.coeff t (PowerSeries.rescale m (PowerSeries.exp R) - 1) *
              ((∑ k ∈ Finset.range (n - t + 1),
                  (k.factorial : R) * noncentralWhitneySecond m a (n - t) k * x ^ k) *
                algebraMap ℚ R (1 / ((n - t).factorial : ℚ))) =
            ∑ k ∈ Finset.range (n + 1),
              (k.factorial : R) * x ^ k *
                (PowerSeries.coeff t (PowerSeries.rescale m (PowerSeries.exp R) - 1) *
                  PowerSeries.coeff (n - t) (noncentralWhitneySecondSeries m a k)) := by
      intro t _
      have hsub :
          ∑ k ∈ Finset.range (n - t + 1),
              (k.factorial : R) * noncentralWhitneySecond m a (n - t) k * x ^ k =
            ∑ k ∈ Finset.range (n + 1),
              (k.factorial : R) * noncentralWhitneySecond m a (n - t) k * x ^ k := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
        have hlt : n - t < k := by simp only [Finset.mem_range, not_lt] at hnot; omega
        rw [noncentralWhitneySecond_eq_zero_of_lt m a hlt, mul_zero, zero_mul]
      rw [hsub, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_noncentralWhitneySecondSeries]; ring
    rw [Finset.sum_congr rfl hswap, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      pow_succ]
    ring
  rw [mul_sub, map_sub, h1, h2]
  simp_rw [coeff_noncentralWhitneySecondSeries_mul_exp_sub_one]
  have hdrop :
      ∑ k ∈ Finset.range (n + 1),
          (k.factorial : R) * x ^ (k + 1) *
            (((k + 1 : ℕ) : R) * m *
              PowerSeries.coeff n (noncentralWhitneySecondSeries m a (k + 1))) =
        ∑ k ∈ Finset.range n,
          m * ((k + 1).factorial : R) * x ^ (k + 1) *
            PowerSeries.coeff n (noncentralWhitneySecondSeries m a (k + 1)) := by
    rw [Finset.sum_range_succ, coeff_noncentralWhitneySecondSeries,
      noncentralWhitneySecond_eq_zero_of_lt m a (Nat.lt_succ_self n), zero_mul, mul_zero,
      mul_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.factorial_succ, Nat.cast_mul]; ring
  rw [hdrop, Finset.sum_range_succ', add_sub_cancel_left]
  rw [Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero, mul_one,
    noncentralWhitneySecondSeries_zero, PowerSeries.coeff_C_mul]

/-- Formal exponential generating function identity for the classical Fubini (geometric)
polynomials:
$\left(\sum_{n=0}^{\infty} F_n(x) \frac{Z^n}{n!}\right) (1 - x(e^Z - 1)) = 1$. -/
theorem fubiniSeries_mul_one_sub (x : R) :
    (PowerSeries.mk fun n ↦
        (Polynomial.fubini R n).eval x * algebraMap ℚ R (1 / (n.factorial : ℚ))) *
        (1 - PowerSeries.C x * (PowerSeries.exp R - 1)) = 1 := by
  have h := noncentralTannyDowlingSeries_mul (1 : R) 0 x
  have hser :
      noncentralTannyDowlingSeries (1 : R) 0 x =
        PowerSeries.mk fun n ↦
          (Polynomial.fubini R n).eval x * algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
    ext n; rw [coeff_noncentralTannyDowlingSeries, PowerSeries.coeff_mk,
      noncentralTannyDowlingPoly_one_zero]
  rw [hser, map_one, one_mul, PowerSeries.rescale_one, neg_zero, PowerSeries.rescale_zero] at h
  simpa using h

/-- Formal exponential generating function identity for the geometric (Fubini / ordered Bell)
numbers:
$\left(\sum_{n=0}^{\infty} w_n \frac{Z^n}{n!}\right) (2 - e^Z) = 1$. -/
theorem orderedBellSeries_mul_two_sub_exp :
    (PowerSeries.mk fun n ↦
        (Nat.orderedBell n : R) * algebraMap ℚ R (1 / (n.factorial : ℚ))) *
        (2 - PowerSeries.exp R) = 1 := by
  have h := fubiniSeries_mul_one_sub (1 : R)
  have hser :
      (PowerSeries.mk fun n ↦
          (Polynomial.fubini R n).eval (1 : R) * algebraMap ℚ R (1 / (n.factorial : ℚ))) =
        PowerSeries.mk fun n ↦
          (Nat.orderedBell n : R) * algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, eval_fubini_one]
  have h1 : (1 - PowerSeries.C (1 : R) * (PowerSeries.exp R - 1)) = 2 - PowerSeries.exp R := by
    rw [map_one, one_mul]; ring
  rw [hser, h1] at h; exact h

end FormalEGF

end Papers.arxiv_2511_07462
