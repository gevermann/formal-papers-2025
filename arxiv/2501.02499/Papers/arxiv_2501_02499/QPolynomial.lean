module

/- Source paper attribution (adapted work): Bakir Farhi, "$q$-analogues of sums of consecutive
powers of natural numbers and extended Carlitz $q$-Bernoulli numbers and polynomials",
arXiv:2501.02499v1 (v1, submitted 2025-01-05), https://arxiv.org/abs/2501.02499.
Copyright © 2025 Bakir Farhi. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/; legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided as-is without warranties
(Section 5 disclaimer of warranties). This Lean 4 module is an AI-generated formalization adapted
from the source preprint; no endorsement by the author is implied. -/

public import PaperLib.Combinatorics.Enumerative.QStirling
public import PaperLib.NumberTheory.BernoulliPolynomial.PolyBernoulli
public import PaperLib.NumberTheory.BernoulliPolynomial.QGenocchi
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# $q$-Polynomials, Falling $q$-Factorials, and Carlitz-Type $q$-Polynomial Sequences

This module develops the algebra and real-analytic theory of $q$-polynomials and Carlitz-type
$q$-polynomial sequences, together with the supporting classical identities on Bernoulli numbers,
Gaussian binomial coefficients, forward differences, binomial inversion, falling $q$-factorials,
and Carlitz $q$-Stirling numbers of the second kind. Because $[X] = (q^X - 1)/(q - 1)$ and the
defining formula of Carlitz-type sequences divide by powers of $q - 1$, theorems involving those
rational expressions make $q \neq 1$ explicit; in `\label{eq7}`, $S_q(n, k)$ defined via
$[X]^n = \sum_{k=0}^n q^{\binom{k}{2}} S_q(n, k) [X]_k$ corresponds to the unshifted Carlitz
$q$-Stirling numbers `QAnalogue.tildeQStirlingSecond q n k`.

## Main declarations

- `Papers.arxiv_2501_02499.qInt_pos_of_pos`, `Papers.arxiv_2501_02499.qInt_pos_of_abs_lt_one`,
  `Papers.arxiv_2501_02499.qFactorial_pos_of_pos`,
  `Papers.arxiv_2501_02499.qFactorial_pos_of_abs_lt_one`: positivity guards for $q$-integers and
  $q$-factorials on $(0, \infty)$ and $(-1, 1)$.
- `Papers.arxiv_2501_02499.bernoulli_eq_sum_stirlingSecond_rat`,
  `Papers.arxiv_2501_02499.bernoulli_eq_sum_stirlingSecond`: Bernoulli numbers expressed in terms
  of Stirling numbers of the second kind.
- `Papers.arxiv_2501_02499.gauss_binomial_formula`: Gauss's $q$-binomial theorem over any
  commutative ring.
- `Papers.arxiv_2501_02499.fwdDiff_iter_poly_eval`,
  `Papers.arxiv_2501_02499.sum_neg_one_pow_choose_poly_eval_eq_zero`,
  `Papers.arxiv_2501_02499.binomial_inversion_iff`: iterated forward differences of polynomials and
  binomial inversion over any commutative ring.
- `Papers.arxiv_2501_02499.qFalling`,
  `Papers.arxiv_2501_02499.qInt_pow_eq_sum_tildeQStirlingSecond_qFalling`: real falling
  $q$-factorials $[x]_k = \prod_{j=0}^{k-1} [x - j]_q$ and Carlitz's $q$-Stirling expansion.
- `Papers.arxiv_2501_02499.qPolyEval`, `Papers.arxiv_2501_02499.qPolySpace`,
  `Papers.arxiv_2501_02499.qPolySpaceLE`, `Papers.arxiv_2501_02499.qBracketPoly`,
  `Papers.arxiv_2501_02499.qBracketShiftPoly`, `Papers.arxiv_2501_02499.qFallingPoly`,
  `Papers.arxiv_2501_02499.qPolyBasisEquiv`, `Papers.arxiv_2501_02499.qPolyEvalAlgEquiv`,
  `Papers.arxiv_2501_02499.finrank_qPolySpaceLE`,
  `Papers.arxiv_2501_02499.qBracketPoly_pow_eq_sum_tildeQStirlingSecond`: the $\mathbb{R}$-algebra
  $\mathscr{E}$ of $q$-polynomials, degree-bounded subspaces $\mathscr{E}_d$, polynomial models for
  $[X]_q$ and $[X]_k$, and the polynomial $q$-Stirling identity.
- `Papers.arxiv_2501_02499.carlitzSeq`, `Papers.arxiv_2501_02499.IsCarlitzTypeWith`,
  `Papers.arxiv_2501_02499.IsCarlitzType`, `Papers.arxiv_2501_02499.isCarlitzType_iff`:
  Carlitz-type $q$-polynomial sequences, their Appell-type characterization, and structural
  shift/difference transformations.

## Source correspondence

- `main.tex` (`arXiv:2501.02499v1`):
  - Section 1 (`\label{sec1}`): `\label{eqn3}` (`bernoulli_eq_sum_stirlingSecond_rat`,
    `bernoulli_eq_sum_stirlingSecond`), `\label{eqn1}` (`gauss_binomial_formula`), `\label{eqn2}`
    (`fwdDiff_iter_poly_eval`, `sum_neg_one_pow_choose_poly_eval_eq_zero`), `\label{eq7}`
    (`qInt_pow_eq_sum_tildeQStirlingSecond_qFalling`,
    `qBracketPoly_pow_eq_sum_tildeQStirlingSecond`), and $\mathscr{E}, \mathscr{E}_d$
    (`qPolyEval`, `qPolySpace`, `qPolySpaceLE`, `qPolyBasisEquiv`, `qPolyEvalAlgEquiv`,
    `finrank_qPolySpaceLE`).
  - Section 2.1 (`\label{subsec1}`): `carlitzSeq`, `IsCarlitzTypeWith`, `IsCarlitzType`,
    `\label{l1}` (`binomial_inversion_iff`), `\label{eq10}` (`IsCarlitzTypeWith.associated_eq`),
    `\label{t1}` (`isCarlitzType_iff`, `IsCarlitzType.eval_rpow`, `IsCarlitzType.eval_pow_nat`),
    and `\label{p1}` (`IsCarlitzTypeWith.shift_mul_X`, `IsCarlitzTypeWith.X_dvd_succ`,
    `IsCarlitzTypeWith.divX_succ_div`, `IsCarlitzTypeWith.eval_divX_succ_div_rpow`,
    `IsCarlitzTypeWith.X_dvd_add_mul_succ`, `IsCarlitzTypeWith.divX_add_mul_succ`,
    `IsCarlitzTypeWith.eval_divX_add_mul_succ_rpow`,
    `IsCarlitzTypeWith.eval_divX_add_mul_succ_one`, `IsCarlitzTypeWith.shift_add_mul`).
-/

@[expose] public section

namespace Papers.arxiv_2501_02499

open QAnalogue

section ClassicalIdentities

/-- Positivity of $[m]_q$ for $q > 0$ and $m > 0$. -/
theorem qInt_pos_of_pos {q : ℝ} (hq : 0 < q) {m : ℕ} (hm : 0 < m) : 0 < qInt q m := by
  rw [qInt_def]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq i) (Finset.nonempty_range_iff.mpr hm.ne')

/-- Positivity of $[m]_q$ for $|q| < 1$ and $m > 0$. -/
theorem qInt_pos_of_abs_lt_one {q : ℝ} (hq : |q| < 1) {m : ℕ} (hm : 0 < m) : 0 < qInt q m := by
  have h1q : 0 < 1 - q := sub_pos.mpr (abs_lt.mp hq).2
  have hqn : q ^ m < 1 := (le_abs_self _).trans_lt <| by
    rw [abs_pow]; exact (pow_lt_pow_left₀ hq (abs_nonneg q) hm.ne').trans_eq (one_pow m)
  exact pos_of_mul_pos_right (by rw [one_sub_mul_qInt]; exact sub_pos.mpr hqn) h1q.le

/-- Positivity of $[n]_q!$ for $q > 0$ and all $n \in \mathbb{N}$. -/
theorem qFactorial_pos_of_pos {q : ℝ} (hq : 0 < q) (n : ℕ) : 0 < qFactorial q n := by
  rw [qFactorial_def]; exact Finset.prod_pos fun i _ ↦ qInt_pos_of_pos hq (Nat.succ_pos i)

/-- Positivity of $[n]_q!$ for $|q| < 1$ and all $n \in \mathbb{N}$. -/
theorem qFactorial_pos_of_abs_lt_one {q : ℝ} (hq : |q| < 1) (n : ℕ) : 0 < qFactorial q n := by
  rw [qFactorial_def]; exact Finset.prod_pos fun i _ ↦ qInt_pos_of_abs_lt_one hq (Nat.succ_pos i)

/-- Expression of the classical rational Bernoulli number $B_n$ in terms of Stirling numbers of the
second kind: $B_n = \sum_{k=0}^n (-1)^k \frac{k!}{k + 1} S(n, k)$ for all $n \in \mathbb{N}$. -/
theorem bernoulli_eq_sum_stirlingSecond_rat (n : ℕ) :
    bernoulli n = ∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ k * (k.factorial : ℚ) / (k + 1 : ℚ) * (Nat.stirlingSecond n k : ℚ) := by
  have hb : bernoulli n = (-1 : ℚ) ^ n * Bernoulli.polyBernoulli 1 n := by
    rw [Bernoulli.polyBernoulli_one_left, bernoulli'_eq_bernoulli, ← mul_assoc, ← mul_pow]; simp
  rw [hb, Bernoulli.polyBernoulli_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsign : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - k) = (-1 : ℚ) ^ k := by
    rw [← pow_add, show n + (n - k) = 2 * (n - k) + k by omega, pow_add, pow_mul]; simp
  rw [pow_one, ← mul_div_assoc, ← mul_assoc, ← mul_assoc, hsign]; ring

/-- Real-cast expression of the classical Bernoulli number $B_n$ in terms of Stirling numbers of
the second kind: $(B_n : \mathbb{R}) = \sum_{k=0}^n (-1)^k \frac{k!}{k + 1} S(n, k)$. -/
theorem bernoulli_eq_sum_stirlingSecond (n : ℕ) :
    (bernoulli n : ℝ) = ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (k.factorial : ℝ) / (k + 1 : ℝ) * (Nat.stirlingSecond n k : ℝ) := by
  simpa using congrArg (fun r : ℚ ↦ (r : ℝ)) (bernoulli_eq_sum_stirlingSecond_rat n)

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k + k.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]

/-- Gauss's $q$-binomial theorem over any commutative ring `R`:
$\prod_{k=0}^{n-1} (x + q^k y) = \sum_{k=0}^n q^{\binom{k}{2}} \binom{n}{k}_q x^{n - k} y^k$. -/
theorem gauss_binomial_formula {R : Type*} [CommRing R] (q x y : R) (n : ℕ) :
    ∏ k ∈ Finset.range n, (x + q ^ k * y) =
      ∑ k ∈ Finset.range (n + 1), q ^ (k.choose 2) * qBinom q n k * x ^ (n - k) * y ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, mul_add, Finset.sum_mul, Finset.sum_mul]
    have h1 : ∑ k ∈ Finset.range (n + 1),
          q ^ (k.choose 2) * qBinom q n k * x ^ (n - k) * y ^ k * x =
        x ^ (n + 1) + ∑ k ∈ Finset.range n,
          q ^ ((k + 1).choose 2) * qBinom q n (k + 1) * x ^ (n - k) * y ^ (k + 1) := by
      rw [Finset.sum_range_succ', add_comm]
      refine congrArg₂ (· + ·) (by simp [pow_succ]) (Finset.sum_congr rfl fun k hk ↦ ?_)
      rw [← show n - (k + 1) + 1 = n - k by have := Finset.mem_range.mp hk; omega, pow_succ]; ring
    have h2 : ∑ k ∈ Finset.range (n + 1),
          q ^ (k.choose 2) * qBinom q n k * x ^ (n - k) * y ^ k * (q ^ n * y) =
        (∑ k ∈ Finset.range n, q ^ ((k + 1).choose 2) * (q ^ (n - k) * qBinom q n k) *
            x ^ (n - k) * y ^ (k + 1)) + q ^ ((n + 1).choose 2) * y ^ (n + 1) := by
      rw [Finset.sum_range_succ]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ ?_) ?_
      · have hexp : k.choose 2 + n = (k + 1).choose 2 + (n - k) := by
          have := Finset.mem_range.mp hk; rw [choose_two_succ]; omega
        rw [show q ^ (k.choose 2) * qBinom q n k * x ^ (n - k) * y ^ k * (q ^ n * y) =
            (q ^ (k.choose 2) * q ^ n) * qBinom q n k * x ^ (n - k) * (y ^ k * y) by ring,
          ← pow_add, hexp, pow_add, ← pow_succ]; ring
      · have hexp : n.choose 2 + n = (n + 1).choose 2 := by rw [choose_two_succ]; omega
        simp only [qBinom_self, Nat.sub_self, pow_zero, mul_one]
        rw [show q ^ (n.choose 2) * y ^ n * (q ^ n * y) =
            (q ^ (n.choose 2) * q ^ n) * (y ^ n * y) by ring, ← pow_add, hexp, ← pow_succ]
    have hrhs : ∑ k ∈ Finset.range (n + 2),
          q ^ (k.choose 2) * qBinom q (n + 1) k * x ^ (n + 1 - k) * y ^ k =
        x ^ (n + 1) + (∑ k ∈ Finset.range n,
          q ^ ((k + 1).choose 2) * qBinom q (n + 1) (k + 1) * x ^ (n - k) * y ^ (k + 1)) +
          q ^ ((n + 1).choose 2) * y ^ (n + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [qBinom_self, Nat.sub_self, pow_zero, mul_one, Nat.choose_zero_succ,
        qBinom_zero_right, Nat.sub_zero, one_mul, Nat.succ_sub_succ_eq_sub]
      rw [add_comm (∑ k ∈ Finset.range n, _)]
    have hmid : (∑ k ∈ Finset.range n,
          q ^ ((k + 1).choose 2) * qBinom q n (k + 1) * x ^ (n - k) * y ^ (k + 1)) +
        (∑ k ∈ Finset.range n, q ^ ((k + 1).choose 2) * (q ^ (n - k) * qBinom q n k) *
          x ^ (n - k) * y ^ (k + 1)) =
        ∑ k ∈ Finset.range n,
          q ^ ((k + 1).choose 2) * qBinom q (n + 1) (k + 1) * x ^ (n - k) * y ^ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [qBinom_succ_succ']; ring
    rw [h1, h2, hrhs, add_assoc, ← add_assoc (∑ k ∈ Finset.range n, _), hmid, ← add_assoc]

/-- Explicit formula for the $n$-fold forward difference of a polynomial over a commutative ring
`R`: $(\Delta^n P)(x) = \sum_{k=0}^n (-1)^{n - k} \binom{n}{k} P(x + k)$. -/
theorem fwdDiff_iter_poly_eval {R : Type*} [CommRing R] (P : Polynomial R) (n : ℕ) (x : R) :
    (fwdDiff (1 : R))^[n] P.eval x =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (n.choose k : R) * P.eval (x + k) := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zsmul_eq_mul, nsmul_eq_mul, mul_one]; push_cast; rfl

/-- Vanishing of the $n$-th forward difference at $0$ for any polynomial of degree strictly less
than $n$ over a commutative ring `R`:
$\sum_{k=0}^n (-1)^{n - k} \binom{n}{k} P(k) = 0$. -/
theorem sum_neg_one_pow_choose_poly_eval_eq_zero {R : Type*} [CommRing R]
    {P : Polynomial R} {n : ℕ} (hn : P.natDegree < n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (n.choose k : R) * P.eval (k : R) = 0 := by
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hn) (0 : R)
  rw [fwdDiff_iter_poly_eval] at h; simpa using h

/-- Binomial inversion over any commutative ring `R`:
$u_n = \sum_{k=0}^n \binom{n}{k} v_k$ for all $n$ if and only if
$v_n = \sum_{k=0}^n (-1)^{n - k} \binom{n}{k} u_k$ for all $n$. -/
theorem binomial_inversion_iff {R : Type*} [CommRing R] (u v : ℕ → R) :
    (∀ n, u n = ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * v k) ↔
      (∀ n, v n = ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (n.choose k : R) * u k) := by
  have hfwd : ∀ (f : ℕ → R) (n : ℕ), (fwdDiff 1)^[n] f 0 =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (n.choose k : R) * f k := fun f n ↦ by
    rw [fwdDiff_iter_eq_sum_shift]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zsmul_eq_mul, smul_eq_mul, mul_one, zero_add]; push_cast; rfl
  have hshift : ∀ (f : ℕ → R) (n : ℕ),
      f n = ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (fwdDiff 1)^[k] f 0 := fun f n ↦ by
    simpa [smul_eq_mul, nsmul_eq_mul] using shift_eq_sum_fwdDiff_iter (1 : ℕ) f n 0
  constructor
  · intro hu n
    have hv_eq : ∀ m, (fwdDiff 1)^[m] u 0 = v m := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        have h3 := (hshift u m).symm.trans (hu m)
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)],
          Nat.choose_self, Nat.cast_one, one_mul, one_mul] at h3
        exact add_left_cancel h3
    rw [← hv_eq n, hfwd u n]
  · intro hv n
    rw [hshift u n]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [(hfwd u k).trans (hv k).symm]

end ClassicalIdentities

section QFalling

/-- The real falling $q$-factorial $[x]_k = \prod_{j=0}^{k-1} [x - j]_q$. -/
noncomputable def qFalling (q x : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, Real.qBracket q (x - (j : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2501_02499.qFalling`. -/
theorem qFalling_def (q x : ℝ) (k : ℕ) :
    qFalling q x k = ∏ j ∈ Finset.range k, Real.qBracket q (x - (j : ℝ)) := rfl

@[simp, grind =] theorem qFalling_zero (q x : ℝ) : qFalling q x 0 = 1 := by simp [qFalling_def]

@[simp, grind =] theorem qFalling_one (q x : ℝ) : qFalling q x 1 = Real.qBracket q x := by
  simp [qFalling_def]

/-- Right-step recurrence $[x]_{k + 1} = [x]_k [x - k]_q$. -/
theorem qFalling_succ (q x : ℝ) (k : ℕ) :
    qFalling q x (k + 1) = qFalling q x k * Real.qBracket q (x - (k : ℝ)) :=
  Finset.prod_range_succ (fun j ↦ Real.qBracket q (x - (j : ℝ))) k

/-- Left-step recurrence $[x]_{k + 1} = [x]_q [x - 1]_k$. -/
theorem qFalling_succ_left (q x : ℝ) (k : ℕ) :
    qFalling q x (k + 1) = Real.qBracket q x * qFalling q (x - 1) k := by
  rw [qFalling_def, Finset.prod_range_succ', qFalling_def, mul_comm]
  simp only [Nat.cast_zero, sub_zero]
  exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by push_cast; ring_nf)

/-- On natural numbers $n \ge k$ with $q > 0$, $[n]_k = \prod_{j=0}^{k-1} [n - j]_q$. -/
theorem qFalling_natCast {q : ℝ} (hq : 0 < q) {n k : ℕ} (hkn : k ≤ n) :
    qFalling q (n : ℝ) k = ∏ j ∈ Finset.range k, qInt q (n - j) := by
  rw [qFalling_def]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := le_trans (Nat.le_of_lt (Finset.mem_range.mp hj)) hkn
  rw [← Nat.cast_sub hjn, ← Int.cast_natCast (n - j), Real.qBracket_intCast hq,
    _root_.qBracket_natCast]

/-- For $n < k$, the falling $q$-factorial $[n]_k$ vanishes. -/
theorem qFalling_natCast_of_lt (q : ℝ) {n k : ℕ} (hnk : n < k) :
    qFalling q (n : ℝ) k = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr hnk) (by simp)

private lemma prod_range_qInt_sub_rev (q : ℝ) (m : ℕ) :
    ∏ j ∈ Finset.range m, qInt q (m - j) = qFactorial q m := by
  rw [qFactorial_def]
  refine Finset.prod_nbij (fun j ↦ m - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  · intro j₁ hj₁ j₂ hj₂ heq
    have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; dsimp only at heq; omega
  · intro i hi; have := Finset.mem_range.mp hi
    exact ⟨m - 1 - i, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
  · intro j hj; have := Finset.mem_range.mp hj; congr 1; omega

/-- For $q > 0$, the full falling $q$-factorial $[n]_n$ equals the $q$-factorial $[n]_q!$. -/
theorem qFalling_self {q : ℝ} (hq : 0 < q) (n : ℕ) : qFalling q (n : ℝ) n = qFactorial q n :=
  (qFalling_natCast hq le_rfl).trans (prod_range_qInt_sub_rev q n)

/-- Positivity of $[n]_k$ for $q > 0$ and $k \le n$. -/
theorem qFalling_pos_of_le {q : ℝ} (hq : 0 < q) {n k : ℕ} (hkn : k ≤ n) :
    0 < qFalling q (n : ℝ) k := by
  rw [qFalling_natCast hq hkn]
  exact Finset.prod_pos fun j hj ↦
    qInt_pos_of_pos hq (Nat.sub_pos_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hkn))

/-- Evaluation of the falling $q$-factorial at $-1$ for $q > 0$:
$[-1]_k = (-1)^k q^{-\binom{k + 1}{2}} [k]_q!$. -/
theorem qFalling_neg_one {q : ℝ} (hq : 0 < q) (k : ℕ) :
    qFalling q (-1) k = (-1 : ℝ) ^ k * q ^ (-(((k + 1).choose 2 : ℤ))) * qFactorial q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qFalling_succ, ih, qFactorial_succ]
    have hbr : Real.qBracket q (-1 - (k : ℝ)) = -(q ^ (-((k + 1 : ℕ) : ℤ)) * qInt q (k + 1)) := by
      rw [show (-1 : ℝ) - (k : ℝ) = ((-(k + 1 : ℕ) : ℤ) : ℝ) by push_cast; ring,
        Real.qBracket_intCast hq, _root_.qBracket_neg hq.ne', _root_.qBracket_natCast]
    have hexp : -(((k + 1).choose 2 : ℤ)) + -((k + 1 : ℕ) : ℤ) = -(((k + 2).choose 2 : ℤ)) := by
      have hch : (k + 2).choose 2 = (k + 1) + (k + 1).choose 2 := choose_two_succ (k + 1); omega
    rw [hbr, show (-1 : ℝ) ^ k * q ^ (-(((k + 1).choose 2 : ℤ))) * qFactorial q k *
        -(q ^ (-((k + 1 : ℕ) : ℤ)) * qInt q (k + 1)) =
      (-1 : ℝ) ^ (k + 1) * (q ^ (-(((k + 1).choose 2 : ℤ))) * q ^ (-((k + 1 : ℕ) : ℤ))) *
        (qFactorial q k * qInt q (k + 1)) by rw [pow_succ]; ring, ← zpow_add₀ hq.ne', hexp]

/-- Relationship between falling $q$-factorials and Gaussian $q$-binomial coefficients for $q > 0$:
$[n]_k = \binom{n}{k}_q [k]_q!$. -/
theorem qFalling_eq_qBinom_mul_qFactorial {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    qFalling q (n : ℝ) k = qBinom q n k * qFactorial q k := by
  by_cases hkn : k ≤ n
  · apply mul_right_cancel₀ (qFactorial_pos_of_pos hq (n - k)).ne'
    rw [qBinom_mul_qFactorial_mul_qFactorial q hkn, ← qFalling_self hq n, qFalling_natCast hq hkn,
      qFalling_natCast hq le_rfl, ← prod_range_qInt_sub_rev q (n - k)]
    have hnk : n = k + (n - k) := (Nat.add_sub_of_le hkn).symm
    conv_rhs => rw [hnk]
    rw [Finset.prod_range_add]
    congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by rw [← hnk]
    · exact Finset.prod_congr rfl fun j _ ↦ by congr 1; omega
  · have hnk : n < k := Nat.lt_of_not_ge hkn
    rw [qFalling_natCast_of_lt q hnk, qBinom_eq_zero_of_lt q hnk, zero_mul]

/-- Quotient representation $\binom{n}{k}_q = [n]_k / [k]_q!$ for $q > 0$. -/
theorem qBinom_eq_qFalling_div {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    qBinom q n k = qFalling q (n : ℝ) k / qFactorial q k := by
  rw [qFalling_eq_qBinom_mul_qFactorial hq n k,
    mul_div_cancel_right₀ _ (qFactorial_pos_of_pos hq k).ne']

/-- Specialization of `[x]_k` at $q = 1$ to Mathlib's descending Pochhammer polynomial. -/
theorem qFalling_one_left (x : ℝ) (k : ℕ) : qFalling 1 x k = (descPochhammer ℝ k).eval x := by
  rw [qFalling_def, descPochhammer_eval_eq_prod_range]; simp

/-- Continuity of $x \mapsto [x]_k$ on $\mathbb{R}$ for $q > 0$. -/
theorem continuous_qFalling {q : ℝ} (hq : 0 < q) (k : ℕ) :
    Continuous (fun x ↦ qFalling q x k) := by
  simp only [qFalling_def]
  exact continuous_finsetProd _ fun j _ ↦
    (Real.continuous_qBracket hq).comp (continuous_id.sub continuous_const)

/-- Carlitz $q$-Stirling expansion on natural numbers for $q > 0$:
$[x]_q^n = \sum_{k=0}^n q^{\binom{k}{2}} \tilde{S}_q(n, k) [x]_k$. -/
theorem qInt_pow_eq_sum_tildeQStirlingSecond_qFalling {q : ℝ} (hq : 0 < q) (x n : ℕ) :
    qInt q x ^ n = ∑ k ∈ Finset.range (n + 1),
      q ^ (k.choose 2) * tildeQStirlingSecond q n k * qFalling q (x : ℝ) k := by
  rw [qInt_pow_eq_sum_tildeQStirlingSecond q x n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [prod_qInt_sub_eq_pow_mul_prod_qInt_sub q x k]
  by_cases hkx : k ≤ x
  · rw [qFalling_natCast hq hkx]; ring
  · have hxk : x < k := Nat.lt_of_not_ge hkx
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hxk) (by simp),
      qFalling_natCast_of_lt q hxk, mul_zero, mul_zero, mul_zero]

end QFalling

section QPolynomials

/-- Evaluation $\mathbb{R}$-algebra homomorphism sending $P \in \mathbb{R}[X]$ to
$x \mapsto P(q^x)$. -/
noncomputable def qPolyEval (q : ℝ) : Polynomial ℝ →ₐ[ℝ] (ℝ → ℝ) where
  toFun P x := P.eval (q ^ x)
  map_one' := by ext x; simp
  map_mul' P Q := by ext x; simp
  map_zero' := by ext x; simp
  map_add' P Q := by ext x; simp
  commutes' r := by ext x; simp

theorem qPolyEval_def (q : ℝ) (P : Polynomial ℝ) :
    qPolyEval q P = fun x ↦ P.eval (q ^ x) := rfl

@[simp, grind =] theorem qPolyEval_apply (q : ℝ) (P : Polynomial ℝ) (x : ℝ) :
    qPolyEval q P x = P.eval (q ^ x) := rfl

/-- The $\mathbb{R}$-subalgebra $\mathscr{E} \subseteq \mathbb{R}^{\mathbb{R}}$ of $q$-polynomials
$x \mapsto P(q^x)$. -/
noncomputable def qPolySpace (q : ℝ) : Subalgebra ℝ (ℝ → ℝ) := (qPolyEval q).range

theorem qPolySpace_def (q : ℝ) : qPolySpace q = (qPolyEval q).range := rfl

/-- The $\mathbb{R}$-subspace $\mathscr{E}_d \subseteq \mathbb{R}^{\mathbb{R}}$ of $q$-polynomials
of degree at most $d$. -/
noncomputable def qPolySpaceLE (q : ℝ) (d : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  (Polynomial.degreeLE ℝ d).map (qPolyEval q).toLinearMap

theorem qPolySpaceLE_def (q : ℝ) (d : ℕ) :
    qPolySpaceLE q d = (Polynomial.degreeLE ℝ d).map (qPolyEval q).toLinearMap := rfl

/-- Polynomial model $(q - 1)^{-1} (X - 1) \in \mathbb{R}[X]$ for $[x]_q$ in $X = q^x$. -/
noncomputable def qBracketPoly (q : ℝ) : Polynomial ℝ :=
  Polynomial.C (q - 1)⁻¹ * (Polynomial.X - 1)

theorem qBracketPoly_def (q : ℝ) :
    qBracketPoly q = Polynomial.C (q - 1)⁻¹ * (Polynomial.X - 1) := rfl

/-- Polynomial model $(q - 1)^{-1} (q^{-j} X - 1) \in \mathbb{R}[X]$ for $[x - j]_q$ in
$X = q^x$. -/
noncomputable def qBracketShiftPoly (q : ℝ) (j : ℤ) : Polynomial ℝ :=
  Polynomial.C (q - 1)⁻¹ * (Polynomial.C (q ^ (-j)) * Polynomial.X - 1)

theorem qBracketShiftPoly_def (q : ℝ) (j : ℤ) :
    qBracketShiftPoly q j =
      Polynomial.C (q - 1)⁻¹ * (Polynomial.C (q ^ (-j)) * Polynomial.X - 1) := rfl

@[simp, grind =] theorem qBracketShiftPoly_zero (q : ℝ) :
    qBracketShiftPoly q 0 = qBracketPoly q := by simp [qBracketShiftPoly_def, qBracketPoly_def]

/-- Polynomial model $\prod_{j=0}^{k-1} (q - 1)^{-1}(q^{-j} X - 1) \in \mathbb{R}[X]$ for the
falling $q$-factorial $[x]_k$ in $X = q^x$. -/
noncomputable def qFallingPoly (q : ℝ) (k : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.range k, qBracketShiftPoly q (j : ℤ)

theorem qFallingPoly_def (q : ℝ) (k : ℕ) :
    qFallingPoly q k = ∏ j ∈ Finset.range k, qBracketShiftPoly q (j : ℤ) := rfl

@[simp, grind =] theorem qFallingPoly_zero (q : ℝ) : qFallingPoly q 0 = 1 := by
  simp [qFallingPoly_def]

@[simp, grind =] theorem qFallingPoly_one (q : ℝ) : qFallingPoly q 1 = qBracketPoly q := by
  simp [qFallingPoly_def]

/-- Right-step recurrence for `Papers.arxiv_2501_02499.qFallingPoly`. -/
theorem qFallingPoly_succ (q : ℝ) (k : ℕ) :
    qFallingPoly q (k + 1) = qFallingPoly q k * qBracketShiftPoly q (k : ℤ) :=
  Finset.prod_range_succ (fun j ↦ qBracketShiftPoly q (j : ℤ)) k

/-- Left-step recurrence for `Papers.arxiv_2501_02499.qFallingPoly`. -/
theorem qFallingPoly_succ_left (q : ℝ) (k : ℕ) :
    qFallingPoly q (k + 1) =
      qBracketPoly q * ∏ j ∈ Finset.range k, qBracketShiftPoly q ((j + 1 : ℕ) : ℤ) := by
  rw [qFallingPoly_def, Finset.prod_range_succ', mul_comm]; simp

/-- Evaluating `qBracketPoly q` at $q^x$ gives `Real.qBracket q x` for $q \neq 1$. -/
theorem eval_qBracketPoly_rpow {q : ℝ} (hq1 : q ≠ 1) (x : ℝ) :
    (qBracketPoly q).eval (q ^ x) = Real.qBracket q x := by
  rw [qBracketPoly_def, Real.qBracket_def]
  simp only [hq1, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one]
  field_simp [sub_ne_zero.mpr hq1, sub_ne_zero.mpr (Ne.symm hq1)]; ring

/-- Evaluating `qBracketShiftPoly q j` at $q^x$ gives `Real.qBracket q (x - j)` for $q > 0$,
$q \neq 1$. -/
theorem eval_qBracketShiftPoly_rpow {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (j : ℤ) (x : ℝ) :
    (qBracketShiftPoly q j).eval (q ^ x) = Real.qBracket q (x - j) := by
  rw [qBracketShiftPoly_def, Real.qBracket_def]
  simp only [hq1, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one]
  rw [show q ^ (-j) * q ^ x = q ^ (x - (j : ℝ)) by
    rw [Real.rpow_sub hq, Real.rpow_intCast, zpow_neg, inv_mul_eq_div]]
  field_simp [sub_ne_zero.mpr hq1, sub_ne_zero.mpr (Ne.symm hq1)]; ring

/-- Evaluating `qFallingPoly q k` at $q^x$ gives `qFalling q x k` for $q > 0$, $q \neq 1$. -/
theorem eval_qFallingPoly_rpow {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (k : ℕ) (x : ℝ) :
    (qFallingPoly q k).eval (q ^ x) = qFalling q x k := by
  rw [qFallingPoly_def, Polynomial.eval_prod, qFalling_def]
  exact Finset.prod_congr rfl fun j _ ↦ by simpa using eval_qBracketShiftPoly_rpow hq hq1 (j : ℤ) x

/-- Evaluating `qBracketShiftPoly q j` at $q^n$ ($n \in \mathbb{N}$) gives
`_root_.qBracket q (n - j)` for $q \neq 0$, $q \neq 1$. -/
theorem eval_qBracketShiftPoly_pow_nat {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (j : ℤ) (n : ℕ) :
    (qBracketShiftPoly q j).eval (q ^ n) = _root_.qBracket q ((n : ℤ) - j) := by
  rw [qBracketShiftPoly_def, _root_.qBracket_eq_div hq0 hq1]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one]
  rw [show q ^ (-j) * q ^ n = q ^ ((n : ℤ) - j) by
    rw [← zpow_natCast, ← zpow_add₀ hq0, neg_add_eq_sub]]
  field_simp [sub_ne_zero.mpr hq1, sub_ne_zero.mpr (Ne.symm hq1)]; ring

/-- Evaluating `qFallingPoly q k` at $q^n$ gives `qFalling q (n : ℝ) k` for $q > 0$, $q \neq 1$. -/
theorem eval_qFallingPoly_pow_nat {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (k n : ℕ) :
    (qFallingPoly q k).eval (q ^ n) = qFalling q (n : ℝ) k := by
  simpa [Real.rpow_natCast] using eval_qFallingPoly_rpow hq hq1 k (n : ℝ)

/-- Exact degree $\deg((q - 1)^{-1}(q^{-j} X - 1)) = 1$ for $q \neq 0$, $q \neq 1$. -/
theorem natDegree_qBracketShiftPoly {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (j : ℤ) :
    (qBracketShiftPoly q j).natDegree = 1 := by
  have hlin : qBracketShiftPoly q j =
      Polynomial.C ((q - 1)⁻¹ * q ^ (-j)) * Polynomial.X + Polynomial.C (-(q - 1)⁻¹) := by
    rw [qBracketShiftPoly_def, mul_sub, mul_one, ← mul_assoc, ← map_mul, sub_eq_add_neg, map_neg]
  rw [hlin, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _
    (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hq1)) (zpow_ne_zero _ hq0))]

/-- Exact degree $\deg(\mathrm{qFallingPoly}\ q\ k) = k$ for $q \neq 0$, $q \neq 1$. -/
theorem natDegree_qFallingPoly {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (k : ℕ) :
    (qFallingPoly q k).natDegree = k := by
  rw [qFallingPoly_def, Polynomial.natDegree_prod]
  · simp [natDegree_qBracketShiftPoly hq0 hq1]
  · intro j _ h0
    have hdeg := natDegree_qBracketShiftPoly hq0 hq1 (j : ℤ)
    rw [h0, Polynomial.natDegree_zero] at hdeg; exact zero_ne_one hdeg

/-- Affine $\mathbb{R}$-algebra automorphism of $\mathbb{R}[X]$ sending $X \mapsto [X]_q$ with
inverse $X \mapsto (q - 1) X + 1$ for $q \neq 1$. -/
noncomputable def qPolyBasisEquiv (q : ℝ) (hq1 : q ≠ 1) : Polynomial ℝ ≃ₐ[ℝ] Polynomial ℝ :=
  AlgEquiv.ofAlgHom (Polynomial.aeval (qBracketPoly q))
    (Polynomial.aeval (Polynomial.C (q - 1) * Polynomial.X + 1))
    (Polynomial.algHom_ext <| by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Polynomial.aeval_X, Polynomial.aeval_add,
        Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_one, qBracketPoly_def,
        Polynomial.algebraMap_eq]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hq1), map_one, one_mul,
        sub_add_cancel])
    (Polynomial.algHom_ext <| by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Polynomial.aeval_X, qBracketPoly_def,
        Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_sub, Polynomial.aeval_one,
        Polynomial.algebraMap_eq, add_sub_cancel_right]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hq1), map_one, one_mul])

@[simp, grind =] theorem qPolyBasisEquiv_apply (q : ℝ) (hq1 : q ≠ 1) (P : Polynomial ℝ) :
    qPolyBasisEquiv q hq1 P = P.comp (qBracketPoly q) := by
  simp only [qPolyBasisEquiv, AlgEquiv.ofAlgHom_apply, Polynomial.aeval_def,
    Polynomial.algebraMap_eq]; rfl

@[simp, grind =] theorem qPolyBasisEquiv_symm_apply (q : ℝ) (hq1 : q ≠ 1) (P : Polynomial ℝ) :
    (qPolyBasisEquiv q hq1).symm P = P.comp (Polynomial.C (q - 1) * Polynomial.X + 1) := by
  simp only [qPolyBasisEquiv, AlgEquiv.ofAlgHom_symm_apply, Polynomial.aeval_def,
    Polynomial.algebraMap_eq]; rfl

theorem qPolyBasisEquiv_X (q : ℝ) (hq1 : q ≠ 1) :
    qPolyBasisEquiv q hq1 Polynomial.X = qBracketPoly q := by simp

theorem qPolyBasisEquiv_symm_X (q : ℝ) (hq1 : q ≠ 1) :
    (qPolyBasisEquiv q hq1).symm Polynomial.X = Polynomial.C (q - 1) * Polynomial.X + 1 := by simp

/-- `Papers.arxiv_2501_02499.qPolyBasisEquiv` preserves `Polynomial.natDegree` for $q \neq 1$. -/
theorem natDegree_qPolyBasisEquiv (q : ℝ) (hq1 : q ≠ 1) (P : Polynomial ℝ) :
    (qPolyBasisEquiv q hq1 P).natDegree = P.natDegree := by
  rw [qPolyBasisEquiv_apply]
  have hlin : qBracketPoly q =
      Polynomial.C (q - 1)⁻¹ * Polynomial.X + Polynomial.C (-(q - 1)⁻¹) := by
    rw [qBracketPoly_def, mul_sub, mul_one, sub_eq_add_neg, map_neg]
  rw [Polynomial.natDegree_comp, hlin, Polynomial.natDegree_add_C,
    Polynomial.natDegree_C_mul_X _ (inv_ne_zero (sub_ne_zero.mpr hq1)), mul_one]

/-- Polynomial uniqueness from agreement at $q^N$ for all $N \ge 1$ when $q > 0$, $q \neq 1$. -/
theorem eq_of_eval_q_pow_nat {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {P Q : Polynomial ℝ}
    (h : ∀ N : ℕ, 1 ≤ N → P.eval (q ^ N) = Q.eval (q ^ N)) : P = Q := by
  refine Polynomial.eq_of_infinite_eval_eq P Q ?_
  have hinj : Function.Injective (fun N : ℕ ↦ q ^ (N + 1)) := fun a b hab ↦ by
    have hlt : ∀ x y : ℕ, x < y → q ^ (x + 1) ≠ q ^ (y + 1) := fun x y hxy ↦ by
      rcases lt_or_gt_of_ne hq1 with hlt1 | hgt1
      · exact (pow_lt_pow_right_of_lt_one₀ hq hlt1 (Nat.add_lt_add_right hxy 1)).ne'
      · exact (pow_lt_pow_right₀ hgt1 (Nat.add_lt_add_right hxy 1)).ne
    rcases lt_trichotomy a b with hlt' | rfl | hgt'
    · exact absurd hab (hlt a b hlt')
    · rfl
    · exact absurd hab.symm (hlt b a hgt')
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨N, rfl⟩; exact h (N + 1) (Nat.succ_pos N)

/-- Injectivity of `Papers.arxiv_2501_02499.qPolyEval q` for $q > 0$, $q \neq 1$. -/
theorem qPolyEval_injective {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    Function.Injective (qPolyEval q) := fun _ _ hPQ ↦
  eq_of_eval_q_pow_nat hq hq1 fun N _ ↦ by
    simpa [qPolyEval_apply, Real.rpow_natCast] using congrFun hPQ (N : ℝ)

/-- $\mathbb{R}$-algebra isomorphism between $\mathbb{R}[X]$ and $\mathscr{E}$ for $q > 0$,
$q \neq 1$. -/
noncomputable def qPolyEvalAlgEquiv {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    Polynomial ℝ ≃ₐ[ℝ] qPolySpace q :=
  AlgEquiv.ofInjective (qPolyEval q) (qPolyEval_injective hq hq1)

@[simp, grind =] theorem qPolyEvalAlgEquiv_apply {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    (P : Polynomial ℝ) : (qPolyEvalAlgEquiv hq hq1 P : ℝ → ℝ) = qPolyEval q P := rfl

@[simp, grind =] theorem qPolyEval_qPolyEvalAlgEquiv_symm {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    (f : qPolySpace q) : qPolyEval q ((qPolyEvalAlgEquiv hq hq1).symm f) = (f : ℝ → ℝ) :=
  congrArg Subtype.val ((qPolyEvalAlgEquiv hq hq1).apply_symm_apply f)

/-- Exact $\mathbb{R}$-vector space dimension $\dim_{\mathbb{R}} \mathscr{E}_d = d + 1$ for
$q > 0$, $q \neq 1$. -/
theorem finrank_qPolySpaceLE {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (d : ℕ) :
    Module.finrank ℝ (qPolySpaceLE q d) = d + 1 := by
  have e1 : Polynomial.degreeLE ℝ d ≃ₗ[ℝ] qPolySpaceLE q d :=
    Submodule.equivMapOfInjective (qPolyEval q).toLinearMap (qPolyEval_injective hq hq1)
      (Polynomial.degreeLE ℝ d)
  have e2 : Polynomial.degreeLT ℝ (d + 1) ≃ₗ[ℝ] Polynomial.degreeLE ℝ d :=
    LinearEquiv.ofEq _ _ Polynomial.degreeLT_succ_eq_degreeLE
  rw [(e1.symm.trans (e2.symm.trans (Polynomial.degreeLTEquiv ℝ (d + 1)))).finrank_eq,
    Module.finrank_fin_fun]

/-- Polynomial Carlitz $q$-Stirling identity in $\mathbb{R}[X]$ for $q > 0$, $q \neq 1$:
$[X]_q^n = \sum_{k=0}^n q^{\binom{k}{2}} \tilde{S}_q(n, k) [X]_k$. -/
theorem qBracketPoly_pow_eq_sum_tildeQStirlingSecond {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (n : ℕ) :
    (qBracketPoly q) ^ n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (q ^ (k.choose 2) * tildeQStirlingSecond q n k) * qFallingPoly q k := by
  refine eq_of_eval_q_pow_nat hq hq1 fun N _ ↦ ?_
  rw [Polynomial.eval_pow, Polynomial.eval_finsetSum]
  have hbr : (qBracketPoly q).eval (q ^ N) = qInt q N := by
    have h := eval_qBracketPoly_rpow hq1 (N : ℝ)
    rwa [Real.rpow_natCast, ← Int.cast_natCast N, Real.qBracket_intCast hq,
      _root_.qBracket_natCast] at h
  rw [hbr, qInt_pow_eq_sum_tildeQStirlingSecond_qFalling hq N n]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_qFallingPoly_pow_nat hq hq1 k N]

end QPolynomials

section CarlitzType

/-- The $n$-th polynomial in the Carlitz-type sequence associated to a real sequence `a`:
$T_n(X) = (q - 1)^{-n} \sum_{k=0}^n (-1)^{n - k} \binom{n}{k} a_k X^k \in \mathbb{R}[X]$. -/
noncomputable def carlitzSeq (q : ℝ) (a : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  Polynomial.C (((q - 1) ^ n)⁻¹) *
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * a k) * Polynomial.X ^ k

theorem carlitzSeq_def (q : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    carlitzSeq q a n = Polynomial.C (((q - 1) ^ n)⁻¹) *
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * a k) * Polynomial.X ^ k := rfl

/-- Predicate stating that `T` is the Carlitz-type $q$-polynomial sequence associated to `a`. -/
def IsCarlitzTypeWith (q : ℝ) (T : ℕ → Polynomial ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ n, T n = carlitzSeq q a n

@[simp, grind =] theorem isCarlitzTypeWith_iff (q : ℝ) (T : ℕ → Polynomial ℝ) (a : ℕ → ℝ) :
    IsCarlitzTypeWith q T a ↔ ∀ n, T n = carlitzSeq q a n := Iff.rfl

/-- Predicate stating that `T` is a Carlitz-type $q$-polynomial sequence. -/
def IsCarlitzType (q : ℝ) (T : ℕ → Polynomial ℝ) : Prop :=
  ∃ a, IsCarlitzTypeWith q T a

theorem isCarlitzType_def (q : ℝ) (T : ℕ → Polynomial ℝ) :
    IsCarlitzType q T ↔ ∃ a, IsCarlitzTypeWith q T a := Iff.rfl

/-- `Papers.arxiv_2501_02499.carlitzSeq q a` is Carlitz-type with associated sequence `a`. -/
theorem isCarlitzTypeWith_carlitzSeq (q : ℝ) (a : ℕ → ℝ) :
    IsCarlitzTypeWith q (carlitzSeq q a) a := fun _ ↦ rfl

@[simp, grind =] theorem carlitzSeq_zero (q : ℝ) (a : ℕ → ℝ) :
    carlitzSeq q a 0 = Polynomial.C (a 0) := by simp [carlitzSeq_def]

/-- Evaluation of `Papers.arxiv_2501_02499.carlitzSeq q a n` at $q^x$ for $q > 0$. -/
theorem eval_carlitzSeq_rpow {q : ℝ} (hq : 0 < q) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (carlitzSeq q a n).eval (q ^ x) = ((q - 1) ^ n)⁻¹ *
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * a k * q ^ ((k : ℝ) * x) := by
  rw [carlitzSeq_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← Real.rpow_natCast (q ^ x) k, ← Real.rpow_mul hq.le, mul_comm x (k : ℝ)]

/-- Evaluation of `Papers.arxiv_2501_02499.carlitzSeq q a n` at $1$ (corresponding to $x = 0$). -/
theorem eval_carlitzSeq_one (q : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    (carlitzSeq q a n).eval 1 = ((q - 1) ^ n)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * a k := by
  rw [carlitzSeq_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]; simp

/-- Evaluation of `Papers.arxiv_2501_02499.carlitzSeq q a n` at $q^N$ for $N \in \mathbb{N}$. -/
theorem eval_carlitzSeq_pow_nat (q : ℝ) (a : ℕ → ℝ) (n N : ℕ) :
    (carlitzSeq q a n).eval (q ^ N) = ((q - 1) ^ n)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * a k * q ^ (k * N) := by
  rw [carlitzSeq_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul,
    mul_comm N k]

private theorem coeff_carlitzSeq (q : ℝ) (a : ℕ → ℝ) (n k : ℕ) :
    (carlitzSeq q a n).coeff k =
      if k ≤ n then ((q - 1) ^ n)⁻¹ * ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * a k) else 0 := by
  rw [carlitzSeq_def, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  split_ifs with hkn
  · rw [Finset.sum_eq_single k]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro j _ hjk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hjk.symm, mul_zero]
    · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hk
  · rw [Finset.sum_eq_zero, mul_zero]; intro j hj
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right (show k ≠ j by have := Finset.mem_range.mp hj; omega), mul_zero]

/-- Constant term of `Papers.arxiv_2501_02499.carlitzSeq q a n`. -/
theorem coeff_carlitzSeq_zero (q : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    (carlitzSeq q a n).coeff 0 = ((q - 1) ^ n)⁻¹ * (-1 : ℝ) ^ n * a 0 := by
  simp [coeff_carlitzSeq, mul_assoc]

/-- Additivity of Carlitz-type $q$-polynomial sequences. -/
theorem IsCarlitzTypeWith.add {q : ℝ} {T S : ℕ → Polynomial ℝ} {a b : ℕ → ℝ}
    (hT : IsCarlitzTypeWith q T a) (hS : IsCarlitzTypeWith q S b) :
    IsCarlitzTypeWith q (fun n ↦ T n + S n) (fun k ↦ a k + b k) := fun n ↦ by
  dsimp only
  rw [hT n, hS n, carlitzSeq_def, carlitzSeq_def, carlitzSeq_def, ← mul_add,
    ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [mul_add, map_add, add_mul])

/-- Scalar multiplication of a Carlitz-type $q$-polynomial sequence. -/
theorem IsCarlitzTypeWith.smul {q : ℝ} {T : ℕ → Polynomial ℝ} {a : ℕ → ℝ} (c : ℝ)
    (hT : IsCarlitzTypeWith q T a) :
    IsCarlitzTypeWith q (fun n ↦ Polynomial.C c * T n) (fun k ↦ c * a k) := fun n ↦ by
  dsimp only
  rw [hT n, carlitzSeq_def, carlitzSeq_def, mul_left_comm, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← mul_assoc, ← map_mul, show (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * (c * a k) =
    c * ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * a k) by ring]

/-- Uniqueness of the associated sequence of a Carlitz-type $q$-polynomial sequence for
$q \neq 1$. -/
theorem IsCarlitzTypeWith.unique {q : ℝ} (hq1 : q ≠ 1) {T : ℕ → Polynomial ℝ} {a b : ℕ → ℝ}
    (ha : IsCarlitzTypeWith q T a) (hb : IsCarlitzTypeWith q T b) : a = b := by
  ext n
  have hcoeff := congrArg (fun P : Polynomial ℝ ↦ P.coeff n) ((ha n).symm.trans (hb n))
  rw [coeff_carlitzSeq, coeff_carlitzSeq] at hcoeff
  simp only [le_rfl, ↓reduceIte, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    at hcoeff
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero n (sub_ne_zero.mpr hq1))) hcoeff

/-- Recovery of the associated sequence from values at $1$:
$a_n = \sum_{k=0}^n \binom{n}{k} (q - 1)^k T_k(1)$ for $q \neq 1$. -/
theorem IsCarlitzTypeWith.associated_eq {q : ℝ} (hq1 : q ≠ 1) {T : ℕ → Polynomial ℝ} {a : ℕ → ℝ}
    (hT : IsCarlitzTypeWith q T a) (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (q - 1) ^ k * (T k).eval 1 := by
  have hinv : ∀ m, (q - 1) ^ m * (T m).eval 1 =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * a k := fun m ↦ by
    rw [hT m, eval_carlitzSeq_one, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero m (sub_ne_zero.mpr hq1)), one_mul]
  simpa [mul_assoc] using
    (binomial_inversion_iff a (fun k ↦ (q - 1) ^ k * (T k).eval 1)).mpr hinv n

private lemma choose_succ_mul_eq (n k : ℕ) :
    (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1) := by
  have h1 := Nat.choose_mul_succ_eq n k
  have h2 := Nat.choose_succ_right_eq (n + 1) k
  rw [mul_comm (n.choose k) (n + 1)] at h1; rw [mul_comm ((n + 1).choose (k + 1)) (k + 1)] at h2
  linarith

private theorem carlitzSeq_eq_sum_eval_one {q : ℝ} (hq1 : q ≠ 1) (a : ℕ → ℝ) (n : ℕ) :
    carlitzSeq q a n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((n.choose k : ℝ) * (carlitzSeq q a k).eval 1) *
        Polynomial.X ^ k * (qBracketPoly q) ^ (n - k) := by
  have hq : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  let t : ℕ → ℝ := fun i ↦ (carlitzSeq q a i).eval 1
  have ha : ∀ k, a k = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (q - 1) ^ i * t i :=
    fun k ↦ (isCarlitzTypeWith_carlitzSeq q a).associated_eq hq1 k
  let f1 : (k : ℕ) × ℕ → Polynomial ℝ := fun p ↦
    Polynomial.C ((-1 : ℝ) ^ (n - p.1) * (n.choose p.1 : ℝ) *
      ((p.1.choose p.2 : ℝ) * (q - 1) ^ p.2 * t p.2)) * Polynomial.X ^ p.1
  let f2 : (i : ℕ) × ℕ → Polynomial ℝ := fun p ↦
    Polynomial.C ((-1 : ℝ) ^ (n - p.1 - p.2) * (n.choose p.1 : ℝ) *
      (((n - p.1).choose p.2 : ℝ) * (q - 1) ^ p.1 * t p.1)) * Polynomial.X ^ (p.1 + p.2)
  have hstep1 : ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * a k) * Polynomial.X ^ k =
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1), f1 ⟨k, i⟩ :=
    Finset.sum_congr rfl fun k _ ↦ by rw [ha k, Finset.mul_sum, map_sum, Finset.sum_mul]
  have hswap : (∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1), f1 ⟨k, i⟩) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1), f2 ⟨i, j⟩ := by
    rw [← Finset.sum_sigma, ← Finset.sum_sigma]
    refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp ⊢
      dsimp only; omega
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have hfst : b₁ = b₂ := congrArg Sigma.fst heq
      have hsnd : a₁ - b₁ = a₂ - b₂ := by simpa [hfst] using (Sigma.mk.inj_iff.mp heq).2
      have ha' : a₁ = a₂ := by omega
      exact Sigma.ext ha' (heq_of_eq hfst)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
      refine ⟨⟨p.1 + p.2, p.1⟩, ?_, Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left p.1 p.2))⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
      have hik : p.2 ≤ p.1 := by omega
      have hch : (n.choose p.1 : ℝ) * (p.1.choose p.2 : ℝ) =
          (n.choose p.2 : ℝ) * ((n - p.2).choose (p.1 - p.2) : ℝ) := by
        exact_mod_cast Nat.choose_mul (n := n) hik
      dsimp only [f1, f2]
      rw [show n - p.2 - (p.1 - p.2) = n - p.1 by omega, Nat.add_sub_of_le hik]
      congr 1; apply congrArg Polynomial.C
      rw [show (-1 : ℝ) ^ (n - p.1) * (n.choose p.1 : ℝ) *
          ((p.1.choose p.2 : ℝ) * (q - 1) ^ p.2 * t p.2) =
          (-1 : ℝ) ^ (n - p.1) * ((n.choose p.1 : ℝ) * (p.1.choose p.2 : ℝ)) *
            ((q - 1) ^ p.2 * t p.2) by ring, hch]; ring
  rw [carlitzSeq_def, hstep1, hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hinner : ∑ j ∈ Finset.range (n - i + 1), f2 ⟨i, j⟩ =
      Polynomial.C ((n.choose i : ℝ) * (q - 1) ^ i * t i) * Polynomial.X ^ i *
        (Polynomial.X - 1) ^ (n - i) := by
    rw [show (Polynomial.X - 1 : Polynomial ℝ) ^ (n - i) =
      ∑ j ∈ Finset.range (n - i + 1), Polynomial.X ^ j * (-1 : Polynomial ℝ) ^ (n - i - j) *
        (((n - i).choose j : ℕ) : Polynomial ℝ) by rw [sub_eq_add_neg, add_pow], Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f2]
    rw [pow_add, show (-1 : Polynomial ℝ) ^ (n - i - j) = Polynomial.C ((-1 : ℝ) ^ (n - i - j))
        by simp,
      show (((n - i).choose j : ℕ) : Polynomial ℝ) = Polynomial.C (((n - i).choose j : ℝ)) by simp]
    simp only [map_mul]; ring
  have hpow_q : ((q - 1) ^ n)⁻¹ * (q - 1) ^ i = ((q - 1)⁻¹) ^ (n - i) := by
    rw [inv_pow, ← Nat.add_sub_of_le hin, pow_add, mul_inv, mul_comm (((q - 1) ^ i)⁻¹), mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero i hq), mul_one, Nat.add_sub_cancel_left]
  rw [hinner, qBracketPoly_def, mul_pow, ← map_pow,
    show Polynomial.C (((q - 1) ^ n)⁻¹) *
        (Polynomial.C ((n.choose i : ℝ) * (q - 1) ^ i * t i) * Polynomial.X ^ i *
          (Polynomial.X - 1) ^ (n - i)) =
      Polynomial.C ((((q - 1) ^ n)⁻¹ * (q - 1) ^ i) * ((n.choose i : ℝ) * t i)) *
        Polynomial.X ^ i * (Polynomial.X - 1) ^ (n - i) by simp only [map_mul]; ring,
    hpow_q, map_mul]; ring

/-- Characterization of Carlitz-type $q$-polynomial sequences for $q \neq 1$: a sequence `T` is
Carlitz-type if and only if
$T_n(X) = \sum_{k=0}^n \binom{n}{k} T_k(1) X^k [X]_q^{n - k}$ for all $n \in \mathbb{N}$. -/
theorem isCarlitzType_iff {q : ℝ} (hq1 : q ≠ 1) (T : ℕ → Polynomial ℝ) :
    IsCarlitzType q T ↔ ∀ n, T n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((n.choose k : ℝ) * (T k).eval 1) *
        Polynomial.X ^ k * (qBracketPoly q) ^ (n - k) := by
  constructor
  · rintro ⟨a, hT⟩ n
    rw [hT n, carlitzSeq_eq_sum_eval_one hq1 a n]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hT k]
  · intro hT
    let a : ℕ → ℝ := fun n ↦
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (q - 1) ^ k * (T k).eval 1
    refine ⟨a, fun n ↦ ?_⟩
    have hval : ∀ k, (carlitzSeq q a k).eval 1 = (T k).eval 1 := fun k ↦ by
      have hinv := (binomial_inversion_iff a (fun j ↦ (q - 1) ^ j * (T j).eval 1)).mp
        (fun m ↦ by simp only [a, mul_assoc]) k
      rw [eval_carlitzSeq_one, ← hinv, inv_mul_cancel_left₀ (pow_ne_zero k (sub_ne_zero.mpr hq1))]
    rw [hT n, carlitzSeq_eq_sum_eval_one hq1 a n]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hval k]

/-- Pointwise evaluation of a Carlitz-type $q$-polynomial sequence at $q^x$ for $q > 0$,
$q \neq 1$: $T_n(q^x) = \sum_{k=0}^n \binom{n}{k} T_k(1) q^{k x} [x]_q^{n - k}$. -/
theorem IsCarlitzType.eval_rpow {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {T : ℕ → Polynomial ℝ}
    (hT : IsCarlitzType q T) (n : ℕ) (x : ℝ) :
    (T n).eval (q ^ x) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (T k).eval 1 * q ^ ((k : ℝ) * x) * (Real.qBracket q x) ^ (n - k) := by
  rw [(isCarlitzType_iff hq1 T).mp hT n, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_pow, eval_qBracketPoly_rpow hq1 x,
    ← Real.rpow_natCast (q ^ x) k, ← Real.rpow_mul hq.le, mul_comm x (k : ℝ)]

/-- Pointwise evaluation of a Carlitz-type $q$-polynomial sequence at $q^N$ ($N \in \mathbb{N}$) for
all $q \neq 1$: $T_n(q^N) = \sum_{k=0}^n \binom{n}{k} T_k(1) q^{k N} [N]_q^{n - k}$. -/
theorem IsCarlitzType.eval_pow_nat {q : ℝ} (hq1 : q ≠ 1) {T : ℕ → Polynomial ℝ}
    (hT : IsCarlitzType q T) (n N : ℕ) :
    (T n).eval (q ^ N) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (T k).eval 1 * q ^ (k * N) * (qInt q N) ^ (n - k) := by
  rw [(isCarlitzType_iff hq1 T).mp hT n, Polynomial.eval_finsetSum]
  have hbr : (qBracketPoly q).eval (q ^ N) = qInt q N := by
    rw [qBracketPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, ← qInt_mul_sub_one q N, mul_comm (qInt q N),
      inv_mul_cancel_left₀ (sub_ne_zero.mpr hq1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_pow, hbr, ← pow_mul, mul_comm N k]

/-- Shifting a Carlitz-type sequence by $n X T_{n-1}(X)$ produces a Carlitz-type sequence with
associated sequence $(q - 1) k a_{k-1}$ (with $0$ at index $0$) for $q \neq 1$. -/
theorem IsCarlitzTypeWith.shift_mul_X {q : ℝ} (hq1 : q ≠ 1) {T : ℕ → Polynomial ℝ} {a : ℕ → ℝ}
    (hT : IsCarlitzTypeWith q T a) :
    IsCarlitzTypeWith q
      (fun n ↦ if n = 0 then 0 else Polynomial.C (n : ℝ) * Polynomial.X * T (n - 1))
      (fun k ↦ if k = 0 then 0 else (q - 1) * (k : ℝ) * a (k - 1)) := by
  intro n
  cases n with
  | zero => simp [carlitzSeq_def]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    apply AddMonoidAlgebra.ext; ext k
    rw [mul_assoc, Polynomial.coeff_C_mul, hT n, coeff_carlitzSeq]
    cases k with
    | zero => simp
    | succ k =>
      rw [Polynomial.coeff_X_mul, coeff_carlitzSeq, Nat.add_sub_cancel]
      simp only [Nat.succ_le_succ_iff, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_succ_eq_sub]
      split_ifs with hkn
      · have hch : ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) =
            ((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ) := by
          exact_mod_cast choose_succ_mul_eq n k
        have hq : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
        rw [pow_succ (q - 1) n, mul_inv]
        calc
          ((n + 1 : ℕ) : ℝ) * (((q - 1) ^ n)⁻¹ * ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * a k))
            = ((q - 1) ^ n)⁻¹ * ((-1 : ℝ) ^ (n - k) *
                (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) * a k) := by ring
          _ = ((q - 1) ^ n)⁻¹ * (q - 1)⁻¹ *
                ((-1 : ℝ) ^ (n - k) * ((n + 1).choose (k + 1) : ℝ) *
                  ((q - 1) * ((k + 1 : ℕ) : ℝ) * a k)) := by rw [hch]; field_simp [hq]
      · simp

/-- If $T_0 = 0$ in a Carlitz-type sequence, then $X$ divides $T_{n + 1}$ for every
$n \in \mathbb{N}$. -/
theorem IsCarlitzTypeWith.X_dvd_succ {q : ℝ} {T : ℕ → Polynomial ℝ} {a : ℕ → ℝ}
    (hT : IsCarlitzTypeWith q T a) (hT0 : T 0 = 0) (n : ℕ) :
    Polynomial.X ∣ T (n + 1) := by
  have ha0 : a 0 = 0 := Polynomial.C_eq_zero.mp (by simpa [hT0, carlitzSeq_zero] using (hT 0).symm)
  rw [Polynomial.X_dvd_iff, hT (n + 1), coeff_carlitzSeq_zero, ha0, mul_zero]

/-- Applying `Polynomial.divX` to $T_{n + 1}$ and dividing by $n + 1$ yields the Carlitz-type
sequence associated to $(q - 1)^{-1} a_{k + 1} / (k + 1)$. -/
theorem IsCarlitzTypeWith.divX_succ_div {q : ℝ} {T : ℕ → Polynomial ℝ} {a : ℕ → ℝ}
    (hT : IsCarlitzTypeWith q T a) :
    IsCarlitzTypeWith q
      (fun n ↦ Polynomial.C (((n + 1 : ℝ))⁻¹) * (T (n + 1)).divX)
      (fun k ↦ (q - 1)⁻¹ * (a (k + 1) / (k + 1 : ℝ))) := by
  intro n; apply AddMonoidAlgebra.ext; ext k
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_divX, hT (n + 1), coeff_carlitzSeq, coeff_carlitzSeq]
  by_cases hkn : k ≤ n
  · have hkn1 : k + 1 ≤ n + 1 := Nat.succ_le_succ hkn
    simp only [hkn, hkn1, ↓reduceIte, Nat.succ_sub_succ_eq_sub]
    have hch : ((n + 1).choose (k + 1) : ℝ) * (k + 1 : ℝ) = (n.choose k : ℝ) * (n + 1 : ℝ) := by
      have hnat : (n + 1).choose (k + 1) * (k + 1) = n.choose k * (n + 1) := by
        linarith [choose_succ_mul_eq n k]
      exact_mod_cast hnat
    have hch' : ((n + 1).choose (k + 1) : ℝ) / (n + 1 : ℝ) = (n.choose k : ℝ) / (k + 1 : ℝ) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; exact hch
    rw [pow_succ, mul_inv,
      show ((n + 1 : ℝ))⁻¹ * ((((q - 1) ^ n)⁻¹ * (q - 1)⁻¹) *
          ((-1 : ℝ) ^ (n - k) * ((n + 1).choose (k + 1) : ℝ) * a (k + 1))) =
        ((q - 1) ^ n)⁻¹ * ((-1 : ℝ) ^ (n - k) *
          (((n + 1).choose (k + 1) : ℝ) / (n + 1 : ℝ)) * ((q - 1)⁻¹ * a (k + 1))) by ring, hch']
    ring
  · simp [hkn, show ¬ k + 1 ≤ n + 1 by omega]

private lemma X_mul_divX_of_dvd {P : Polynomial ℝ} (h : Polynomial.X ∣ P) :
    Polynomial.X * P.divX = P := by
  have hadd := Polynomial.X_mul_divX_add P
  rwa [Polynomial.X_dvd_iff.mp h, map_zero, add_zero] at hadd

/-- Exact polynomial division identity $(n + 1) X \cdot ((n + 1)^{-1} \mathrm{divX}(T_{n + 1})) =
T_{n + 1}$ when $T_0 = 0$. -/
theorem IsCarlitzTypeWith.X_mul_divX_succ_div {q : ℝ} {T : ℕ → Polynomial ℝ} {a : ℕ → ℝ}
    (hT : IsCarlitzTypeWith q T a) (hT0 : T 0 = 0) (n : ℕ) :
    Polynomial.C (n + 1 : ℝ) * Polynomial.X *
        (Polynomial.C (((n + 1 : ℝ))⁻¹) * (T (n + 1)).divX) = T (n + 1) := by
  rw [show Polynomial.C (n + 1 : ℝ) * Polynomial.X *
        (Polynomial.C (((n + 1 : ℝ))⁻¹) * (T (n + 1)).divX) =
      (Polynomial.C (n + 1 : ℝ) * Polynomial.C (((n + 1 : ℝ))⁻¹)) *
        (Polynomial.X * (T (n + 1)).divX) by ring,
    ← map_mul, mul_inv_cancel₀ (by positivity), map_one, one_mul,
    X_mul_divX_of_dvd (hT.X_dvd_succ hT0 n)]

/-- Pointwise evaluation at $q^x$ ($q > 0$) of the divided-shift sequence from
`IsCarlitzTypeWith.divX_succ_div` when $T_0 = 0$. -/
theorem IsCarlitzTypeWith.eval_divX_succ_div_rpow {q : ℝ} (hq : 0 < q) {T : ℕ → Polynomial ℝ}
    {a : ℕ → ℝ} (hT : IsCarlitzTypeWith q T a) (hT0 : T 0 = 0) (n : ℕ) (x : ℝ) :
    (Polynomial.C (((n + 1 : ℝ))⁻¹) * (T (n + 1)).divX).eval (q ^ x) =
      q ^ (-x) * (T (n + 1)).eval (q ^ x) / (n + 1 : ℝ) := by
  have hev := congrArg (fun P : Polynomial ℝ ↦ P.eval (q ^ x))
    (X_mul_divX_of_dvd (hT.X_dvd_succ hT0 n))
  rw [Polynomial.eval_mul, Polynomial.eval_X] at hev
  rw [Polynomial.eval_mul, Polynomial.eval_C,
    show ((T (n + 1)).divX).eval (q ^ x) = q ^ (-x) * (T (n + 1)).eval (q ^ x) by
      rw [Real.rpow_neg hq.le, ← hev, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hq x).ne']]
  ring

/-- For every Carlitz-type sequence and $q \neq 1$, $X$ divides $T_n + (q - 1) T_{n + 1}$. -/
theorem IsCarlitzTypeWith.X_dvd_add_mul_succ {q : ℝ} (hq1 : q ≠ 1) {T : ℕ → Polynomial ℝ}
    {a : ℕ → ℝ} (hT : IsCarlitzTypeWith q T a) (n : ℕ) :
    Polynomial.X ∣ (T n + Polynomial.C (q - 1) * T (n + 1)) := by
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_add, Polynomial.coeff_C_mul, hT n, hT (n + 1),
    coeff_carlitzSeq_zero, coeff_carlitzSeq_zero, pow_succ, mul_inv, pow_succ]
  field_simp [sub_ne_zero.mpr hq1]; ring

/-- Dividing $T_n + (q - 1) T_{n + 1}$ by $X$ yields the Carlitz-type sequence associated to the
shifted sequence $k \mapsto a_{k + 1}$ for $q \neq 1$. -/
theorem IsCarlitzTypeWith.divX_add_mul_succ {q : ℝ} (hq1 : q ≠ 1) {T : ℕ → Polynomial ℝ}
    {a : ℕ → ℝ} (hT : IsCarlitzTypeWith q T a) :
    IsCarlitzTypeWith q
      (fun n ↦ (T n + Polynomial.C (q - 1) * T (n + 1)).divX) (fun k ↦ a (k + 1)) := by
  have hq : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  intro n; apply AddMonoidAlgebra.ext; ext k
  rw [Polynomial.coeff_divX, Polynomial.coeff_add, Polynomial.coeff_C_mul, hT n, hT (n + 1),
    coeff_carlitzSeq, coeff_carlitzSeq, coeff_carlitzSeq]
  by_cases hkn : k ≤ n
  · have hkn1 : k + 1 ≤ n + 1 := Nat.succ_le_succ hkn
    by_cases hklt : k + 1 ≤ n
    · simp only [hkn, hkn1, hklt, ↓reduceIte, Nat.succ_sub_succ_eq_sub]
      have hch : ((n + 1).choose (k + 1) : ℝ) = (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ n k
      rw [hch, show n - k = (n - (k + 1)) + 1 by omega, pow_succ (q - 1) n, mul_inv,
        pow_succ (-1 : ℝ)]
      field_simp [hq]; ring
    · obtain rfl : k = n := by omega
      simp only [le_rfl, ↓reduceIte, Nat.not_succ_le_self, Nat.sub_self, pow_zero,
        Nat.choose_self, Nat.cast_one, one_mul, zero_add]
      rw [pow_succ (q - 1) k, mul_inv]; field_simp [hq]
  · simp [hkn, show ¬ k + 1 ≤ n by omega, show ¬ k + 1 ≤ n + 1 by omega]

/-- Pointwise evaluation at $q^x$ ($q > 0$, $q \neq 1$) of the difference-shift sequence from
`IsCarlitzTypeWith.divX_add_mul_succ`. -/
theorem IsCarlitzTypeWith.eval_divX_add_mul_succ_rpow {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    {T : ℕ → Polynomial ℝ} {a : ℕ → ℝ} (hT : IsCarlitzTypeWith q T a) (n : ℕ) (x : ℝ) :
    ((T n + Polynomial.C (q - 1) * T (n + 1)).divX).eval (q ^ x) =
      q ^ (-x) * ((T n).eval (q ^ x) + (q - 1) * (T (n + 1)).eval (q ^ x)) := by
  have hev := congrArg (fun P : Polynomial ℝ ↦ P.eval (q ^ x))
    (X_mul_divX_of_dvd (hT.X_dvd_add_mul_succ hq1 n))
  rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C] at hev
  rw [Real.rpow_neg hq.le, ← hev, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hq x).ne']

/-- Evaluation at $1$ (corresponding to $x = 0$) of the difference-shift sequence from
`IsCarlitzTypeWith.divX_add_mul_succ`, valid for all $q \neq 1$. -/
theorem IsCarlitzTypeWith.eval_divX_add_mul_succ_one {q : ℝ} (hq1 : q ≠ 1) {T : ℕ → Polynomial ℝ}
    {a : ℕ → ℝ} (hT : IsCarlitzTypeWith q T a) (n : ℕ) :
    ((T n + Polynomial.C (q - 1) * T (n + 1)).divX).eval 1 =
      (T n).eval 1 + (q - 1) * (T (n + 1)).eval 1 := by
  simpa using congrArg (fun P : Polynomial ℝ ↦ P.eval 1)
    (X_mul_divX_of_dvd (hT.X_dvd_add_mul_succ hq1 n))

/-- Combining the difference-shift and multiplication-by-$X$ operations yields the Carlitz-type
sequence $n (T_{n - 1} + (q - 1) T_n)$ (with $0$ at $n = 0$) associated to $(q - 1) k a_k$. -/
theorem IsCarlitzTypeWith.shift_add_mul {q : ℝ} (hq1 : q ≠ 1) {T : ℕ → Polynomial ℝ} {a : ℕ → ℝ}
    (hT : IsCarlitzTypeWith q T a) :
    IsCarlitzTypeWith q
      (fun n ↦ if n = 0 then 0 else Polynomial.C (n : ℝ) * (T (n - 1) + Polynomial.C (q - 1) * T n))
      (fun k ↦ (q - 1) * (k : ℝ) * a k) := fun n ↦ by
  have h1 := (hT.divX_add_mul_succ hq1).shift_mul_X hq1 n; dsimp only at h1 ⊢
  rw [show (fun k : ℕ ↦ (q - 1) * (k : ℝ) * a k) =
      (fun k : ℕ ↦ if k = 0 then 0 else (q - 1) * (k : ℝ) * a (k - 1 + 1)) by
    ext k; cases k <;> simp, ← h1]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [mul_assoc, X_mul_divX_of_dvd (hT.X_dvd_add_mul_succ hq1 n)]

end CarlitzType

end Papers.arxiv_2501_02499
