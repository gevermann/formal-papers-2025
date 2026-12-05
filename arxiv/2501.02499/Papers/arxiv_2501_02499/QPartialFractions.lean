module

/- Source paper attribution (adapted work): Bakir Farhi, "$q$-analogues of sums of consecutive
powers of natural numbers and extended Carlitz $q$-Bernoulli numbers and polynomials",
arXiv:2501.02499v1 (v1, submitted 2025-01-05), https://arxiv.org/abs/2501.02499.
Copyright © 2025 Bakir Farhi. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/; legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided as-is without warranties
(Section 5 disclaimer of warranties). This Lean 4 module is an AI-generated formalization adapted
from the source preprint; no endorsement by the author is implied. -/

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Papers.arxiv_2501_02499.QPolynomial

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# $q$-Partial Fractions and Interpolating Sums of Falling $q$-Factorials

Preparatory identities for expressing the extended Carlitz $q$-Bernoulli numbers $\beta_n^{(r)}$
in terms of $q$-Stirling numbers of the second kind: weighted sums of falling $q$-factorials,
their interpolating $q$-polynomials $f_r(q, k, X)$ and limits $g_r(q, k)$, the $q$-partial fraction
decomposition of $q^{k X} / [X]_{k + 1}$, and the equivalence of the two forms of $\varphi_r(q, k)$.
Statements that divide by $q - 1$ or use unique interpolation across $q^N$ ($N \ge 1$) carry the
explicit hypothesis `q ≠ 1`, while `sum_qPow_mul_qFalling`, `qPow_div_qFalling_natCast`, and
`varphi_eq_varphiAlt` hold for all $q > 0$.

## Main declarations

- `Papers.arxiv_2501_02499.sum_qPow_mul_qFalling`: weighted sum formula for
  $\sum_{i=0}^{N-1} q^{i r} [i]_k$.
- `Papers.arxiv_2501_02499.qFallingSumFun`, `Papers.arxiv_2501_02499.qFallingSumPoly`,
  `Papers.arxiv_2501_02499.eval_qFallingSumPoly_pow_nat`,
  `Papers.arxiv_2501_02499.qFallingSumPoly_unique`,
  `Papers.arxiv_2501_02499.existsUnique_qFallingSumPoly`: interpolating $q$-polynomial
  $f_r(q, k, X)$ and its uniqueness.
- `Papers.arxiv_2501_02499.qFallingSumLimit`,
  `Papers.arxiv_2501_02499.tendsto_qFallingSumPoly_div_qBracket`,
  `Papers.arxiv_2501_02499.qFallingSumLimit_eq_sum`: limit $g_r(q, k)$ and its first closed form.
- `Papers.arxiv_2501_02499.qLagrangeBasisPoly`,
  `Papers.arxiv_2501_02499.linearIndependent_qLagrangeBasisPoly`,
  `Papers.arxiv_2501_02499.qLagrangeBasis`,
  `Papers.arxiv_2501_02499.existsUnique_qPartialFraction_coeffs`,
  `Papers.arxiv_2501_02499.X_pow_eq_sum_qLagrangeBasisPoly`,
  `Papers.arxiv_2501_02499.qPow_div_qFalling_eq_sum`,
  `Papers.arxiv_2501_02499.qPow_div_qFalling_natCast`: Lagrange basis of degree $\le k$ and
  $q$-partial fractions.
- `Papers.arxiv_2501_02499.varphi`, `Papers.arxiv_2501_02499.varphiAlt`,
  `Papers.arxiv_2501_02499.varphi_eq_varphiAlt`,
  `Papers.arxiv_2501_02499.qFallingSumLimit_eq_varphiAlt`,
  `Papers.arxiv_2501_02499.qFallingSumLimit_eq_sum_alt`,
  `Papers.arxiv_2501_02499.continuousOn_varphiAlt`, `Papers.arxiv_2501_02499.tendsto_varphiAlt_one`:
  the two expressions for $\varphi_r(q, k)$, equivalence with $g_r(q, k)$, and specialization at
  $q = 1$.

## Source correspondence

- `main.tex` (`arXiv:2501.02499v1`, Section 2.2.3):
  - `\label{p3}`: `sum_qPow_mul_qFalling`.
  - `\label{c5}`: `qFallingSumFun`, `qFallingSumPoly`, `eval_qFallingSumPoly_pow_nat`,
    `qFallingSumPoly_unique`, `qFallingSumLimit`, `tendsto_qFallingSumPoly_div_qBracket`,
    `qFallingSumLimit_eq_sum`.
  - `\label{p4}` and `\label{eq34}`: `qLagrangeBasisPoly`, `linearIndependent_qLagrangeBasisPoly`,
    `qLagrangeBasis`, `existsUnique_qPartialFraction_coeffs`, `X_pow_eq_sum_qLagrangeBasisPoly`,
    `qPow_div_qFalling_eq_sum`, `qPow_div_qFalling_natCast`.
  - `\label{p5}`: `varphi`, `varphiAlt`, `varphi_eq_varphiAlt`, `qFallingSumLimit_eq_varphi`,
    `qFallingSumLimit_eq_varphiAlt`, `qFallingSumLimit_eq_sum_alt`.
-/

@[expose] public section

namespace Papers.arxiv_2501_02499

open QAnalogue

section QFallingSums

private lemma qInt_eq_realQBracket {q : ℝ} (hq : 0 < q) (n : ℕ) :
    qInt q n = Real.qBracket q (n : ℝ) := by
  rw [← _root_.qBracket_natCast (K := ℝ) q n, ← Real.qBracket_intCast hq (n : ℤ)]; simp

private lemma qPow_mul_qFalling_succ_sub {q : ℝ} (hq : 0 < q) {r : ℕ} (hr : 1 ≤ r) (X k : ℕ) :
    q ^ k * (q ^ ((r - 1) * (X + 1)) * qFalling q ((X + 1 : ℕ) : ℝ) (k + 1) -
        q ^ ((r - 1) * X) * qFalling q (X : ℝ) (k + 1)) =
      q ^ (r * X) * qInt q (k + r) * qFalling q (X : ℝ) k -
        q ^ ((r - 1) * X + k) * qInt q (r - 1) * qFalling q (X : ℝ) k := by
  have hbracket : qInt q (r - 1) + q ^ (r - 1) * Real.qBracket q ((X : ℝ) + 1) =
      Real.qBracket q ((X : ℝ) - (k : ℝ)) + q ^ ((X : ℝ) - (k : ℝ)) * qInt q (k + r) := by
    have h1 := Real.qBracket_add hq ((r - 1 : ℕ) : ℝ) ((X : ℝ) + 1)
    have h2 := Real.qBracket_add hq ((X : ℝ) - (k : ℝ)) ((k + r : ℕ) : ℝ)
    have harg : ((r - 1 : ℕ) : ℝ) + ((X : ℝ) + 1) = ((X : ℝ) - (k : ℝ)) + ((k + r : ℕ) : ℝ) := by
      push_cast; linarith [show ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) by
        exact_mod_cast Nat.sub_add_cancel hr]
    rw [harg, Real.rpow_natCast, ← qInt_eq_realQBracket hq (r - 1)] at h1
    rw [← qInt_eq_realQBracket hq (k + r)] at h2; exact h1.symm.trans h2
  have hrx : (r - 1) * X + X = r * X := by
    calc (r - 1) * X + X = (r - 1 + 1) * X := by ring
    _ = r * X := by rw [Nat.sub_add_cancel hr]
  have hpow1 : q ^ k * q ^ ((r - 1) * X) * q ^ ((X : ℝ) - (k : ℝ)) = q ^ (r * X) := by
    have hrx' : (((r - 1) * X : ℕ) : ℝ) + (X : ℝ) = ((r * X : ℕ) : ℝ) := by exact_mod_cast hrx
    rw [← Real.rpow_natCast q k, ← Real.rpow_natCast q ((r - 1) * X), ← Real.rpow_add hq,
      ← Real.rpow_add hq, show (k : ℝ) + (((r - 1) * X : ℕ) : ℝ) + ((X : ℝ) - (k : ℝ)) =
        ((r * X : ℕ) : ℝ) by linarith, Real.rpow_natCast]
  have hsucc_left : qFalling q ((X + 1 : ℕ) : ℝ) (k + 1) =
      Real.qBracket q ((X : ℝ) + 1) * qFalling q (X : ℝ) k := by
    rw [Nat.cast_add, Nat.cast_one, qFalling_succ_left, add_sub_cancel_right]
  rw [hsucc_left, qFalling_succ]
  have hmul : q ^ k * (q ^ ((r - 1) * (X + 1)) * Real.qBracket q ((X : ℝ) + 1) -
        q ^ ((r - 1) * X) * Real.qBracket q ((X : ℝ) - (k : ℝ))) =
      q ^ (r * X) * qInt q (k + r) - q ^ ((r - 1) * X + k) * qInt q (r - 1) := by
    rw [show q ^ ((r - 1) * (X + 1)) = q ^ ((r - 1) * X) * q ^ (r - 1) by
      rw [mul_add, mul_one, pow_add], ← hpow1, pow_add]
    linear_combination (q ^ k * q ^ ((r - 1) * X)) * hbracket
  rw [show q ^ k * (q ^ ((r - 1) * (X + 1)) * (Real.qBracket q ((X : ℝ) + 1) *
          qFalling q (X : ℝ) k) -
        q ^ ((r - 1) * X) * (qFalling q (X : ℝ) k * Real.qBracket q ((X : ℝ) - (k : ℝ)))) =
      q ^ k * (q ^ ((r - 1) * (X + 1)) * Real.qBracket q ((X : ℝ) + 1) -
        q ^ ((r - 1) * X) * Real.qBracket q ((X : ℝ) - (k : ℝ))) * qFalling q (X : ℝ) k by ring,
    hmul]; ring

private lemma sum_qPow_mul_qFalling_rec {q : ℝ} (hq : 0 < q) {r : ℕ} (hr : 1 ≤ r) (N k : ℕ) :
    ∑ i ∈ Finset.range N, q ^ (i * r) * qFalling q (i : ℝ) k =
      (q ^ ((r - 1) * N + k) / qInt q (k + r)) * qFalling q (N : ℝ) (k + 1) +
        q ^ k * (qInt q (r - 1) / qInt q (k + r)) *
          ∑ i ∈ Finset.range N, q ^ (i * (r - 1)) * qFalling q (i : ℝ) k := by
  have hpos : 0 < qInt q (k + r) := qInt_pos_of_pos hq (by omega)
  let F : ℕ → ℝ := fun X ↦ q ^ ((r - 1) * X) * qFalling q (X : ℝ) (k + 1)
  have htele : ∑ X ∈ Finset.range N, (F (X + 1) - F X) = F N := by
    rw [Finset.sum_range_sub F N, show F 0 = 0 by simp [F, qFalling_succ_left], sub_zero]
  have hsum : q ^ k * F N = qInt q (k + r) * ∑ i ∈ Finset.range N, q ^ (i * r) *
        qFalling q (i : ℝ) k - q ^ k * qInt q (r - 1) *
        ∑ i ∈ Finset.range N, q ^ (i * (r - 1)) * qFalling q (i : ℝ) k := by
    rw [← htele, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun X _ ↦ ?_; dsimp only [F]
    rw [qPow_mul_qFalling_succ_sub hq hr X k, mul_comm X r, mul_comm X (r - 1), pow_add]; ring
  rw [← show (q ^ k * F N + q ^ k * qInt q (r - 1) *
        ∑ i ∈ Finset.range N, q ^ (i * (r - 1)) * qFalling q (i : ℝ) k) / qInt q (k + r) =
      ∑ i ∈ Finset.range N, q ^ (i * r) * qFalling q (i : ℝ) k by
    rw [hsum, sub_add_cancel, mul_div_cancel_left₀ _ hpos.ne']]
  dsimp only [F]; rw [add_div, pow_add]; ring

/-- Weighted sum formula for falling $q$-factorials (valid for all $q > 0$, $r \ge 1$, and
$N, k \in \mathbb{N}$):
$\sum_{i=0}^{N-1} q^{i r} [i]_k =
\left(\sum_{\ell=0}^{r-1} q^{(r-\ell-1)N + (\ell+1)k} \frac{[r-1]_\ell}{[k+r]_{\ell+1}}\right)
[N]_{k+1}$. -/
theorem sum_qPow_mul_qFalling {q : ℝ} (hq : 0 < q) {r : ℕ} (hr : 1 ≤ r) (N k : ℕ) :
    ∑ i ∈ Finset.range N, q ^ (i * r) * qFalling q (i : ℝ) k =
      (∑ l ∈ Finset.range r,
        q ^ ((r - l - 1) * N + (l + 1) * k) *
          (qFalling q ((r - 1 : ℕ) : ℝ) l / qFalling q ((k + r : ℕ) : ℝ) (l + 1))) *
        qFalling q (N : ℝ) (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  clear hr; induction m with
  | zero =>
    have hrec := sum_qPow_mul_qFalling_rec hq (r := 1) le_rfl N k
    simp only [Nat.sub_self, zero_mul, zero_add, qInt_zero, zero_div, mul_zero, add_zero,
      Finset.range_one, Finset.sum_singleton, Nat.cast_zero, qFalling_zero, qFalling_one,
      one_div] at hrec ⊢
    rw [hrec, qInt_eq_realQBracket hq (k + 1)]; ring
  | succ m ih =>
    have hrec := sum_qPow_mul_qFalling_rec hq (r := m + 2) (by omega) N k
    rw [show m + 2 - 1 = m + 1 by omega] at hrec; rw [hrec, ih]
    conv_rhs => rw [Finset.sum_range_succ', add_mul]
    have h0 : q ^ ((m + 1) * N + k) / qInt q (k + (m + 2)) * qFalling q (N : ℝ) (k + 1) =
        q ^ ((m + 2 - 0 - 1) * N + (0 + 1) * k) * (qFalling q ((m + 2 - 1 : ℕ) : ℝ) 0 /
          qFalling q ((k + (m + 2) : ℕ) : ℝ) (0 + 1)) * qFalling q (N : ℝ) (k + 1) := by
      rw [show m + 2 - 0 - 1 = m + 1 by omega, show m + 2 - 1 = m + 1 by omega, Nat.zero_add,
        Nat.one_mul, qFalling_zero, qFalling_one, ← qInt_eq_realQBracket hq (k + (m + 2))]; ring
    have htail : q ^ k * (qInt q (m + 1) / qInt q (k + (m + 2))) *
          ((∑ l ∈ Finset.range (m + 1), q ^ ((m + 1 - l - 1) * N + (l + 1) * k) *
              (qFalling q ((m + 1 - 1 : ℕ) : ℝ) l /
                qFalling q ((k + (m + 1) : ℕ) : ℝ) (l + 1))) *
            qFalling q (N : ℝ) (k + 1)) =
        (∑ l ∈ Finset.range (m + 1), q ^ ((m + 2 - (l + 1) - 1) * N + (l + 1 + 1) * k) *
            (qFalling q ((m + 2 - 1 : ℕ) : ℝ) (l + 1) /
              qFalling q ((k + (m + 2) : ℕ) : ℝ) (l + 1 + 1))) *
          qFalling q (N : ℝ) (k + 1) := by
      rw [← mul_assoc (q ^ k * (qInt q (m + 1) / qInt q (k + (m + 2)))) _
          (qFalling q (N : ℝ) (k + 1)), Finset.mul_sum]
      refine congrArg (· * _) (Finset.sum_congr rfl fun l _ ↦ ?_)
      have hnum : qInt q (m + 1) * qFalling q ((m + 1 - 1 : ℕ) : ℝ) l =
          qFalling q ((m + 2 - 1 : ℕ) : ℝ) (l + 1) := by
        rw [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, qFalling_succ_left,
          qInt_eq_realQBracket hq (m + 1)]; push_cast; simp
      have hden : qInt q (k + (m + 2)) * qFalling q ((k + (m + 1) : ℕ) : ℝ) (l + 1) =
          qFalling q ((k + (m + 2) : ℕ) : ℝ) (l + 1 + 1) := by
        conv_rhs => rw [qFalling_succ_left]
        rw [qInt_eq_realQBracket hq (k + (m + 2))]; push_cast
        rw [show (k : ℝ) + ((m : ℝ) + 2) - 1 = (k : ℝ) + ((m : ℝ) + 1) by ring]
      rw [← hnum, ← hden, ← show k + ((m + 1 - l - 1) * N + (l + 1) * k) =
          (m + 2 - (l + 1) - 1) * N + (l + 1 + 1) * k by
        rw [show m + 1 - l - 1 = m + 2 - (l + 1) - 1 by omega]; ring, pow_add]; ring
    rw [htail, h0, add_comm]

/-- The sequence $f_r(q, k, N) := q^{\binom{k}{2}} \sum_{i=0}^{N-1} q^{i r} [i]_k$ evaluated at
nonnegative integers $N$. -/
noncomputable def qFallingSumFun (q : ℝ) (r k N : ℕ) : ℝ :=
  q ^ (k.choose 2) * ∑ i ∈ Finset.range N, q ^ (i * r) * qFalling q (i : ℝ) k

/-- Definitional unfolding of `QAnalogue.qFallingSumFun`. -/
theorem qFallingSumFun_def (q : ℝ) (r k N : ℕ) : qFallingSumFun q r k N =
    q ^ (k.choose 2) * ∑ i ∈ Finset.range N, q ^ (i * r) * qFalling q (i : ℝ) k := rfl

@[simp, grind =] theorem qFallingSumFun_zero (q : ℝ) (r k : ℕ) :
    qFallingSumFun q r k 0 = 0 := by simp [qFallingSumFun_def]

/-- The interpolating polynomial in $\mathbb{R}[X]$ representing $f_r(q, k, X)$ under
$X = q^x$:
$q^{\binom{k}{2}} \left(\sum_{\ell=0}^{r-1} q^{(\ell+1)k} \frac{[r-1]_\ell}{[k+r]_{\ell+1}}
X^{r-\ell-1}\right) [X]_{k+1}$. -/
noncomputable def qFallingSumPoly (q : ℝ) (r k : ℕ) : Polynomial ℝ :=
  Polynomial.C (q ^ (k.choose 2)) * (∑ l ∈ Finset.range r, Polynomial.C (q ^ ((l + 1) * k) *
    (qFalling q ((r - 1 : ℕ) : ℝ) l / qFalling q ((k + r : ℕ) : ℝ) (l + 1))) *
    Polynomial.X ^ (r - l - 1)) * qFallingPoly q (k + 1)

/-- Definitional unfolding of `QAnalogue.qFallingSumPoly`. -/
theorem qFallingSumPoly_def (q : ℝ) (r k : ℕ) : qFallingSumPoly q r k =
    Polynomial.C (q ^ (k.choose 2)) * (∑ l ∈ Finset.range r, Polynomial.C (q ^ ((l + 1) * k) *
      (qFalling q ((r - 1 : ℕ) : ℝ) l / qFalling q ((k + r : ℕ) : ℝ) (l + 1))) *
      Polynomial.X ^ (r - l - 1)) * qFallingPoly q (k + 1) := rfl

/-- Evaluating `QAnalogue.qFallingSumPoly q r k` at $q^N$ recovers
`QAnalogue.qFallingSumFun q r k N` for $q > 0$, $q \neq 1$, and $r \ge 1$. -/
theorem eval_qFallingSumPoly_pow_nat {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {r : ℕ} (hr : 1 ≤ r)
    (k N : ℕ) : (qFallingSumPoly q r k).eval (q ^ N) = qFallingSumFun q r k N := by
  rw [qFallingSumPoly_def, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, eval_qFallingPoly_pow_nat hq hq1 (k + 1) N, qFallingSumFun_def,
    sum_qPow_mul_qFalling hq hr N k, mul_assoc]
  refine congrArg _ (congrArg (· * _) (Finset.sum_congr rfl fun l _ ↦ ?_))
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul,
    mul_comm N (r - l - 1), mul_right_comm, ← pow_add]; ring

/-- Uniqueness of the interpolating polynomial `QAnalogue.qFallingSumPoly q r k` from its values at
$q^N$ for $N \ge 1$ when $q > 0$, $q \neq 1$, and $r \ge 1$. -/
theorem qFallingSumPoly_unique {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {r : ℕ} (hr : 1 ≤ r) (k : ℕ)
    {P : Polynomial ℝ} (hP : ∀ N : ℕ, 1 ≤ N → P.eval (q ^ N) = qFallingSumFun q r k N) :
    P = qFallingSumPoly q r k :=
  eq_of_eval_q_pow_nat hq hq1 fun N hN ↦
    (hP N hN).trans (eval_qFallingSumPoly_pow_nat hq hq1 hr k N).symm

/-- Existence and uniqueness of the interpolating polynomial for `QAnalogue.qFallingSumFun q r k`
when $q > 0$, $q \neq 1$, and $r \ge 1$. -/
theorem existsUnique_qFallingSumPoly {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {r : ℕ} (hr : 1 ≤ r)
    (k : ℕ) : ∃! P : Polynomial ℝ, ∀ N : ℕ, 1 ≤ N → P.eval (q ^ N) = qFallingSumFun q r k N :=
  ⟨qFallingSumPoly q r k, fun N _ ↦ eval_qFallingSumPoly_pow_nat hq hq1 hr k N,
    fun _ hP ↦ qFallingSumPoly_unique hq hq1 hr k hP⟩

/-- The limit $g_r(q, k) := \lim_{x \to 0} f_r(q, k, q^x) / [x]_q$ along punctured neighborhoods of
$0$. -/
noncomputable def qFallingSumLimit (q : ℝ) (r k : ℕ) : ℝ :=
  Filter.limUnder (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
    (fun x ↦ (qFallingSumPoly q r k).eval (q ^ x) / Real.qBracket q x)

/-- Definitional unfolding of `QAnalogue.qFallingSumLimit`. -/
theorem qFallingSumLimit_def (q : ℝ) (r k : ℕ) : qFallingSumLimit q r k =
    Filter.limUnder (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
      (fun x ↦ (qFallingSumPoly q r k).eval (q ^ x) / Real.qBracket q x) := rfl

/-- Nonvanishing of `Real.qBracket q x` for $q > 0$, $q \neq 1$, and $x \neq 0$. -/
theorem qBracket_ne_zero {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {x : ℝ} (hx : x ≠ 0) :
    Real.qBracket q x ≠ 0 := by
  rw [Real.qBracket_def]; simp only [hq1, ↓reduceIte, ne_eq, div_eq_zero_iff, sub_eq_zero]
  rintro (hpow | h1q)
  · have hlog := congrArg Real.log hpow.symm
    rw [Real.log_rpow hq, Real.log_one, mul_eq_zero] at hlog
    exact hlog.elim hx (Real.log_ne_zero_of_pos_of_ne_one hq hq1)
  · exact hq1 h1q.symm

private lemma choose_two_succ_nat (k : ℕ) : (k + 1).choose 2 = k + k.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]

/-- Limit evaluation for `QAnalogue.qFallingSumPoly q r k` divided by `[x]_q` as $x \to 0$
($x \neq 0$) when $q > 0$, $q \neq 1$, and $r \ge 1$. -/
theorem tendsto_qFallingSumPoly_div_qBracket {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {r : ℕ}
    (hr : 1 ≤ r) (k : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ (qFallingSumPoly q r k).eval (q ^ x) / Real.qBracket q x)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
      (nhds ((-1 : ℝ) ^ k * qFactorial q k *
        ∑ i ∈ Finset.range r,
          q ^ (i * k) * (qFalling q ((r - 1 : ℕ) : ℝ) i / qFalling q ((k + r : ℕ) : ℝ) (i + 1))))
    := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  clear hr
  let F : ℝ → ℝ := fun x ↦
    q ^ (k.choose 2) * (∑ l ∈ Finset.range (m + 1), q ^ ((l + 1) * k) *
      (qFalling q (m : ℝ) l / qFalling q ((k + (m + 1) : ℕ) : ℝ) (l + 1)) *
      (q ^ x) ^ (m + 1 - l - 1)) * qFalling q (x - 1) k
  have hcont : Continuous F := by
    refine Continuous.mul (continuous_const.mul (continuous_finsetSum _ fun l _ ↦ ?_))
      ((continuous_qFalling hq k).comp (continuous_id.sub continuous_const))
    exact continuous_const.mul
      ((Continuous.rpow continuous_const continuous_id (fun _ ↦ Or.inl hq.ne')).pow _)
  have hF0 : F 0 = (-1 : ℝ) ^ k * qFactorial q k * ∑ i ∈ Finset.range (m + 1),
      q ^ (i * k) * (qFalling q ((m + 1 - 1 : ℕ) : ℝ) i /
        qFalling q ((k + (m + 1) : ℕ) : ℝ) (i + 1)) := by
    dsimp only [F]; rw [Real.rpow_zero, zero_sub, qFalling_neg_one hq k, Nat.add_sub_cancel]
    have hsum : ∑ l ∈ Finset.range (m + 1), q ^ ((l + 1) * k) *
          (qFalling q (m : ℝ) l / qFalling q ((k + (m + 1) : ℕ) : ℝ) (l + 1)) *
          (1 : ℝ) ^ (m + 1 - l - 1) =
        q ^ k * ∑ i ∈ Finset.range (m + 1), q ^ (i * k) *
          (qFalling q (m : ℝ) i / qFalling q ((k + (m + 1) : ℕ) : ℝ) (i + 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [one_pow, mul_one, add_mul, one_mul, add_comm (l * k) k, pow_add]; ring
    have hexp : q ^ (k.choose 2) * q ^ k * q ^ (-(((k + 1).choose 2 : ℤ))) = 1 := by
      rw [← zpow_natCast q (k.choose 2), ← zpow_natCast q k, ← zpow_add₀ hq.ne',
        ← zpow_add₀ hq.ne', show ((k.choose 2 : ℕ) : ℤ) + k + -(((k + 1).choose 2 : ℕ) : ℤ) = 0
          by have := choose_two_succ_nat k; omega, zpow_zero]
    rw [hsum, show q ^ (k.choose 2) * (q ^ k * ∑ i ∈ Finset.range (m + 1), q ^ (i * k) *
          (qFalling q (m : ℝ) i / qFalling q ((k + (m + 1) : ℕ) : ℝ) (i + 1))) *
          ((-1 : ℝ) ^ k * q ^ (-(((k + 1).choose 2 : ℤ))) * qFactorial q k) =
        (q ^ (k.choose 2) * q ^ k * q ^ (-(((k + 1).choose 2 : ℤ)))) *
          ((-1 : ℝ) ^ k * qFactorial q k * ∑ i ∈ Finset.range (m + 1), q ^ (i * k) *
            (qFalling q (m : ℝ) i / qFalling q ((k + (m + 1) : ℕ) : ℝ) (i + 1))) by ring,
      hexp, one_mul]
  refine ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' ?_).trans (by rw [hF0])
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hbr0 : Real.qBracket q x ≠ 0 := qBracket_ne_zero hq hq1 hx
  rw [qFallingSumPoly_def, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, eval_qFallingPoly_rpow hq hq1 (k + 1) x, qFalling_succ_left]
  have hpoly : ∑ l ∈ Finset.range (m + 1), (Polynomial.C (q ^ ((l + 1) * k) *
        (qFalling q ((m + 1 - 1 : ℕ) : ℝ) l / qFalling q ((k + (m + 1) : ℕ) : ℝ) (l + 1))) *
        Polynomial.X ^ (m + 1 - l - 1)).eval (q ^ x) =
      ∑ l ∈ Finset.range (m + 1), q ^ ((l + 1) * k) *
        (qFalling q (m : ℝ) l / qFalling q ((k + (m + 1) : ℕ) : ℝ) (l + 1)) *
        (q ^ x) ^ (m + 1 - l - 1) := Finset.sum_congr rfl fun l _ ↦ by simp
  dsimp only [F]; rw [hpoly]; field_simp [hbr0]

/-- Explicit closed form for $g_r(q, k)$ when $q > 0$, $q \neq 1$, and $r \ge 1$:
$g_r(q, k) = (-1)^k [k]! \sum_{i=0}^{r-1} q^{i k} \frac{[r-1]_i}{[k+r]_{i+1}}$. -/
theorem qFallingSumLimit_eq_sum {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    qFallingSumLimit q r k =
      (-1 : ℝ) ^ k * qFactorial q k *
        ∑ i ∈ Finset.range r,
          q ^ (i * k) * (qFalling q ((r - 1 : ℕ) : ℝ) i / qFalling q ((k + r : ℕ) : ℝ) (i + 1)) :=
  (tendsto_qFallingSumPoly_div_qBracket hq hq1 hr k).limUnder_eq

end QFallingSums

section QPartialFractions

/-- The $i$-th Lagrange basis polynomial $\prod_{\substack{0 \le j \le k \\ j \neq i}} [X - j]_q$
in $\mathbb{R}[X]$ (under $X = q^x$). -/
noncomputable def qLagrangeBasisPoly (q : ℝ) (k i : ℕ) : Polynomial ℝ :=
  ∏ j ∈ (Finset.range (k + 1)).erase i, qBracketShiftPoly q (j : ℤ)

/-- Definitional unfolding of `QAnalogue.qLagrangeBasisPoly`. -/
theorem qLagrangeBasisPoly_def (q : ℝ) (k i : ℕ) : qLagrangeBasisPoly q k i =
    ∏ j ∈ (Finset.range (k + 1)).erase i, qBracketShiftPoly q (j : ℤ) := rfl

private lemma degree_qBracketShiftPoly_le (q : ℝ) (j : ℤ) :
    (qBracketShiftPoly q j).degree ≤ 1 := by
  rw [qBracketShiftPoly_def, mul_sub, mul_one, ← mul_assoc, ← map_mul]
  exact (Polynomial.degree_sub_le _ _).trans (max_le
    ((Polynomial.degree_C_mul_X_le _).trans (by simp)) (Polynomial.degree_C_le.trans (by simp)))

/-- Each `QAnalogue.qLagrangeBasisPoly q k i` ($i \le k$) belongs to `Polynomial.degreeLE ℝ k`. -/
theorem qLagrangeBasisPoly_mem_degreeLE (q : ℝ) {k i : ℕ} (hik : i ≤ k) :
    qLagrangeBasisPoly q k i ∈ Polynomial.degreeLE ℝ k := by
  rw [Polynomial.mem_degreeLE, qLagrangeBasisPoly_def]
  refine (Polynomial.degree_prod_le _ _).trans ((Finset.sum_le_sum
    (s := (Finset.range (k + 1)).erase i) (g := fun _ ↦ (1 : WithBot ℕ)) fun j _ ↦
      degree_qBracketShiftPoly_le q (j : ℤ)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hik)),
    Finset.card_range, Nat.succ_sub_one, nsmul_eq_mul, mul_one, Nat.cast_withBot]

/-- Exact degree $\deg(\mathrm{qLagrangeBasisPoly}\ q\ k\ i) = k$ for $q \neq 0$, $q \neq 1$, and
$i \le k$. -/
theorem natDegree_qLagrangeBasisPoly {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {k i : ℕ}
    (hik : i ≤ k) : (qLagrangeBasisPoly q k i).natDegree = k := by
  rw [qLagrangeBasisPoly_def, Polynomial.natDegree_prod]
  · simp [natDegree_qBracketShiftPoly hq0 hq1,
      Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))]
  · intro j _ h0
    have hdeg := natDegree_qBracketShiftPoly hq0 hq1 (j : ℤ)
    rw [h0, Polynomial.natDegree_zero] at hdeg; exact zero_ne_one hdeg

/-- Product identity relating `QAnalogue.qLagrangeBasisPoly` to `QAnalogue.qFallingPoly`:
$\left(\prod_{j \neq i} [X - j]_q\right) [X - i]_q = [X]_{k + 1}$ for $i \le k$. -/
theorem qLagrangeBasisPoly_mul_qBracketShiftPoly (q : ℝ) {k i : ℕ} (hik : i ≤ k) :
    qLagrangeBasisPoly q k i * qBracketShiftPoly q (i : ℤ) = qFallingPoly q (k + 1) := by
  rw [qLagrangeBasisPoly_def, qFallingPoly_def, mul_comm]
  exact Finset.mul_prod_erase (Finset.range (k + 1)) (fun j ↦ qBracketShiftPoly q (j : ℤ))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))

/-- Vanishing of `QAnalogue.qLagrangeBasisPoly q k i` at $q^l$ for $l \le k$ with $l \neq i$. -/
theorem eval_qLagrangeBasisPoly_pow_nat_of_ne {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {k i l : ℕ}
    (hlk : l ≤ k) (hli : l ≠ i) : (qLagrangeBasisPoly q k i).eval (q ^ l) = 0 := by
  rw [qLagrangeBasisPoly_def, Polynomial.eval_prod]
  refine Finset.prod_eq_zero
    (Finset.mem_erase.mpr ⟨hli, Finset.mem_range.mpr (Nat.lt_succ_of_le hlk)⟩) ?_
  rw [← Real.rpow_natCast q l, eval_qBracketShiftPoly_rpow hq hq1 (l : ℤ) (l : ℝ),
    Int.cast_natCast, sub_self, Real.qBracket_zero]

/-- Explicit value of `QAnalogue.qLagrangeBasisPoly q k i` at $q^i$ for $q > 0$, $q \neq 1$, and
$i \le k$. -/
theorem eval_qLagrangeBasisPoly_pow_nat_self {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {k i : ℕ}
    (hik : i ≤ k) :
    (qLagrangeBasisPoly q k i).eval (q ^ i) = (-1 : ℝ) ^ (k - i) *
      q ^ (-(((k - i + 1).choose 2 : ℤ))) * qFactorial q i * qFactorial q (k - i) := by
  rw [qLagrangeBasisPoly_def, Polynomial.eval_prod]
  have hunion : (Finset.range (k + 1)).erase i = Finset.range i ∪ Finset.Icc (i + 1) k := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range i) (Finset.Icc (i + 1) k) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      rw [Finset.mem_range] at hj1; rw [Finset.mem_Icc] at hj2; omega
  have hleft :
      ∏ j ∈ Finset.range i, (qBracketShiftPoly q (j : ℤ)).eval (q ^ i) = qFactorial q i := by
    rw [← qFalling_self hq i, qFalling_def]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← Real.rpow_natCast q i, eval_qBracketShiftPoly_rpow hq hq1 (j : ℤ) (i : ℝ),
        Int.cast_natCast]
  have hright : ∏ j ∈ Finset.Icc (i + 1) k, (qBracketShiftPoly q (j : ℤ)).eval (q ^ i) =
      (-1 : ℝ) ^ (k - i) * q ^ (-(((k - i + 1).choose 2 : ℤ))) * qFactorial q (k - i) := by
    rw [← qFalling_neg_one hq (k - i), qFalling_def]
    refine Finset.prod_nbij (fun j ↦ j - (i + 1)) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂; dsimp only at heq; omega
    · intro t ht; rw [Finset.mem_coe, Finset.mem_range] at ht
      exact ⟨i + 1 + t, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        by dsimp only; omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      rw [← Real.rpow_natCast q i, eval_qBracketShiftPoly_rpow hq hq1 (j : ℤ) (i : ℝ)]
      have : ((j - (i + 1) : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) - 1 := by zify [hj.1]; ring
      congr 1; push_cast; rw [this]; ring
  rw [hunion, Finset.prod_union hdisj, hleft, hright]; ring

/-- Nonvanishing of `QAnalogue.qLagrangeBasisPoly q k i` at $q^i$ for $q > 0$, $q \neq 1$, and
$i \le k$. -/
theorem eval_qLagrangeBasisPoly_pow_nat_self_ne_zero {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {k i : ℕ}
    (hik : i ≤ k) : (qLagrangeBasisPoly q k i).eval (q ^ i) ≠ 0 := by
  rw [eval_qLagrangeBasisPoly_pow_nat_self hq hq1 hik]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (zpow_ne_zero _ hq.ne')) (qFactorial_pos_of_pos hq i).ne')
    (qFactorial_pos_of_pos hq (k - i)).ne'

private lemma qPow_nat_inj {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    Function.Injective (fun n : ℕ ↦ q ^ n) := fun a b hab ↦ by
  have hlt : ∀ x y : ℕ, x < y → q ^ x ≠ q ^ y := fun x y hxy ↦ by
    rcases lt_or_gt_of_ne hq1 with hlt1 | hgt1
    · exact (pow_lt_pow_right_of_lt_one₀ hq hlt1 hxy).ne'
    · exact (pow_lt_pow_right₀ hgt1 hxy).ne
  rcases lt_trichotomy a b with h | rfl | h
  · exact absurd hab (hlt a b h)
  · rfl
  · exact absurd hab.symm (hlt b a h)

/-- Linear independence of the Lagrange basis polynomials
`QAnalogue.qLagrangeBasisPoly q k i` ($i < k + 1$) in `Polynomial.degreeLE ℝ k` for $q > 0$,
$q \neq 1$. -/
theorem linearIndependent_qLagrangeBasisPoly {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (k : ℕ) :
    LinearIndependent ℝ
      (fun i : Fin (k + 1) ↦
        (⟨qLagrangeBasisPoly q k i,
          qLagrangeBasisPoly_mem_degreeLE q (Nat.lt_succ_iff.mp i.isLt)⟩ :
          Polynomial.degreeLE ℝ k)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc l
  have hsum : (∑ i : Fin (k + 1), Polynomial.C (c i) * qLagrangeBasisPoly q k i).eval
      (q ^ (l : ℕ)) = 0 := by
    simpa [Polynomial.smul_eq_C_mul] using
      congrArg (fun p : Polynomial.degreeLE ℝ k ↦ (p : Polynomial ℝ).eval (q ^ (l : ℕ))) hc
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single l] at hsum
  · rw [Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hsum
    exact hsum.resolve_right
      (eval_qLagrangeBasisPoly_pow_nat_self_ne_zero hq hq1 (Nat.lt_succ_iff.mp l.isLt))
  · intro i _ hil
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_qLagrangeBasisPoly_pow_nat_of_ne hq hq1
      (Nat.lt_succ_iff.mp l.isLt) (Fin.val_ne_of_ne hil.symm), mul_zero]
  · intro hl; exact absurd (Finset.mem_univ l) hl

private lemma finrank_degreeLE (k : ℕ) : Module.finrank ℝ (Polynomial.degreeLE ℝ k) = k + 1 := by
  have e : Polynomial.degreeLT ℝ (k + 1) ≃ₗ[ℝ] Polynomial.degreeLE ℝ k :=
    LinearEquiv.ofEq _ _ Polynomial.degreeLT_succ_eq_degreeLE
  rw [(e.symm.trans (Polynomial.degreeLTEquiv ℝ (k + 1))).finrank_eq, Module.finrank_fin_fun]

/-- The basis of `Polynomial.degreeLE ℝ k` formed by the Lagrange basis polynomials
`QAnalogue.qLagrangeBasisPoly q k i` ($i < k + 1$) for $q > 0$, $q \neq 1$. -/
noncomputable def qLagrangeBasis {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (k : ℕ) :
    Module.Basis (Fin (k + 1)) ℝ (Polynomial.degreeLE ℝ k) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_qLagrangeBasisPoly hq hq1 k)
    (by rw [Fintype.card_fin, finrank_degreeLE k])

@[simp, grind =] theorem qLagrangeBasis_apply {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (k : ℕ)
    (i : Fin (k + 1)) :
    (qLagrangeBasis hq hq1 k i : Polynomial ℝ) = qLagrangeBasisPoly q k i := by
  simp [qLagrangeBasis]

/-- Existence and uniqueness of coefficients expressing $X^k$ as a linear combination of the
Lagrange basis polynomials `QAnalogue.qLagrangeBasisPoly q k i` for $q > 0$, $q \neq 1$. -/
theorem existsUnique_qPartialFraction_coeffs {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (k : ℕ) :
    ∃! c : Fin (k + 1) → ℝ,
      Polynomial.X ^ k = ∑ i : Fin (k + 1), Polynomial.C (c i) * qLagrangeBasisPoly q k i := by
  have hmem : (Polynomial.X : Polynomial ℝ) ^ k ∈ Polynomial.degreeLE ℝ k := by
    rw [Polynomial.mem_degreeLE, Polynomial.degree_X_pow]
  let B := qLagrangeBasis hq hq1 k
  refine ⟨fun i ↦ B.repr ⟨Polynomial.X ^ k, hmem⟩ i, ?_, ?_⟩
  · have hval := congrArg (fun p : Polynomial.degreeLE ℝ k ↦ (p : Polynomial ℝ))
      (B.sum_repr ⟨Polynomial.X ^ k, hmem⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul, B, qLagrangeBasis_apply,
      Polynomial.smul_eq_C_mul] at hval; exact hval.symm
  · intro c hc
    have hc' : (∑ i : Fin (k + 1), c i • B i) = ⟨Polynomial.X ^ k, hmem⟩ := by
      ext1; simp [B, Polynomial.smul_eq_C_mul, hc]
    have hdiff : ∑ i : Fin (k + 1), (c i - B.repr ⟨Polynomial.X ^ k, hmem⟩ i) • B i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, B.sum_repr ⟨Polynomial.X ^ k, hmem⟩, hc',
        sub_self]
    ext i; exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp B.linearIndependent) _ hdiff i)

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · cases k with
    | zero => simp
    | succ k =>
      refine Nat.mul_div_cancel' ⟨(k + 1) * (2 * k + 1), ?_⟩
      rw [show k + 1 + (k + 1) - 1 = 2 * k + 1 by omega]; ring
  · exact Nat.mul_div_cancel' ⟨(2 * k + 1) * k, by rw [Nat.add_sub_cancel]; ring⟩

private lemma choose_two_add_choose_two_sub {k i : ℕ} (hik : i ≤ k) :
    ((k + 1).choose 2 : ℤ) + (i.choose 2 : ℤ) - ((k - i + 1).choose 2 : ℤ) =
      (k : ℤ) * (i : ℤ) := by
  have h1 := two_mul_choose_two (k + 1)
  have h2 := two_mul_choose_two i
  have h3 := two_mul_choose_two (k - i + 1)
  rw [Nat.add_sub_cancel] at h1 h3
  have h2z : (2 : ℤ) * (i.choose 2 : ℤ) = (i : ℤ) * ((i : ℤ) - 1) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · zify [hi] at h2; exact h2
  zify [hik] at h1 h3
  linarith

/-- Cleared-denominator $q$-partial fraction identity in $\mathbb{R}[X]$ for $q > 0$, $q \neq 1$:
$X^k = \sum_{i=0}^k [k]!^{-1} (-1)^{k-i} \binom{k}{i}_q
q^{\binom{k+1}{2} + \binom{i}{2}} \prod_{j \neq i} [X - j]_q$. -/
theorem X_pow_eq_sum_qLagrangeBasisPoly {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (k : ℕ) :
    Polynomial.X ^ k =
      ∑ i ∈ Finset.range (k + 1),
        Polynomial.C ((qFactorial q k)⁻¹ * (-1 : ℝ) ^ (k - i) * qBinom q k i *
          q ^ ((k + 1).choose 2 + i.choose 2)) * qLagrangeBasisPoly q k i := by
  let R : Polynomial ℝ := ∑ i ∈ Finset.range (k + 1), Polynomial.C ((qFactorial q k)⁻¹ *
    (-1 : ℝ) ^ (k - i) * qBinom q k i * q ^ ((k + 1).choose 2 + i.choose 2)) *
    qLagrangeBasisPoly q k i
  have hdegR : R.natDegree ≤ k := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦
    (Polynomial.natDegree_C_mul_le _ _).trans
      (natDegree_qLagrangeBasisPoly hq.ne' hq1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).le
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq (Polynomial.X ^ k) R
    (f := fun l : Fin (k + 1) ↦ q ^ (l : ℕ)) (fun a b hab ↦ Fin.ext (qPow_nat_inj hq hq1 hab))
    ?_ ?_
  · intro l; have hlk : (l : ℕ) ≤ k := Nat.lt_succ_iff.mp l.isLt
    dsimp only [R]
    rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
      Finset.sum_eq_single (l : ℕ)]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, eval_qLagrangeBasisPoly_pow_nat_self hq hq1 hlk]
      have hfac : (qFactorial q k)⁻¹ * (qBinom q k l * qFactorial q l * qFactorial q (k - l)) =
          1 := by
        rw [qBinom_mul_qFactorial_mul_qFactorial q hlk,
          inv_mul_cancel₀ (qFactorial_pos_of_pos hq k).ne']
      have hsign : (-1 : ℝ) ^ (k - l) * (-1 : ℝ) ^ (k - l) = 1 := by
        rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
      have hpow : q ^ ((k + 1).choose 2 + (l : ℕ).choose 2) * q ^ (-(((k - l + 1).choose 2 : ℤ))) =
          (q ^ (l : ℕ)) ^ k := by
        rw [← pow_mul, mul_comm (l : ℕ) k, ← zpow_natCast q ((k + 1).choose 2 + (l : ℕ).choose 2),
          ← zpow_natCast q (k * l), ← zpow_add₀ hq.ne']
        congr 1; have := choose_two_add_choose_two_sub hlk; push_cast; linarith
      rw [show (qFactorial q k)⁻¹ * (-1 : ℝ) ^ (k - l) * qBinom q k l *
            q ^ ((k + 1).choose 2 + (l : ℕ).choose 2) * ((-1 : ℝ) ^ (k - l) *
            q ^ (-(((k - l + 1).choose 2 : ℤ))) * qFactorial q l * qFactorial q (k - l)) =
          ((qFactorial q k)⁻¹ * (qBinom q k l * qFactorial q l * qFactorial q (k - l))) *
            ((-1 : ℝ) ^ (k - l) * (-1 : ℝ) ^ (k - l)) *
            (q ^ ((k + 1).choose 2 + (l : ℕ).choose 2) * q ^ (-(((k - l + 1).choose 2 : ℤ))))
          by ring, hfac, hsign, hpow, one_mul, one_mul]
    · intro i _ hil
      rw [Polynomial.eval_mul, Polynomial.eval_C,
        eval_qLagrangeBasisPoly_pow_nat_of_ne hq hq1 hlk hil.symm, mul_zero]
    · intro hl; exact absurd (Finset.mem_range.mpr l.isLt) hl
  · rw [Polynomial.natDegree_X_pow, Fintype.card_fin]
    exact max_lt (Nat.lt_succ_self k) (Nat.lt_succ_of_le hdegR)

/-- Pointwise $q$-partial fraction decomposition for $q > 0$, $q \neq 1$, and
$x \notin \{0, \dots, k\}$:
$\frac{q^{k x}}{[x]_{k + 1}} = \frac{1}{[k]_q!} \sum_{i = 0}^k (-1)^{k - i} \binom{k}{i}_q
q^{\binom{k + 1}{2} + \binom{i}{2}} \frac{1}{[x - i]_q}$. -/
theorem qPow_div_qFalling_eq_sum {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (k : ℕ) (x : ℝ)
    (hx : ∀ i ∈ Finset.range (k + 1), x ≠ (i : ℝ)) :
    q ^ ((k : ℝ) * x) / qFalling q x (k + 1) =
      (qFactorial q k)⁻¹ *
        ∑ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - i) * qBinom q k i *
            q ^ ((k + 1).choose 2 + i.choose 2) * (Real.qBracket q (x - (i : ℝ)))⁻¹ := by
  have hbr_ne : ∀ i ∈ Finset.range (k + 1), Real.qBracket q (x - (i : ℝ)) ≠ 0 := fun i hi ↦
    qBracket_ne_zero hq hq1 (sub_ne_zero.mpr (hx i hi))
  have hfall_ne : qFalling q x (k + 1) ≠ 0 := by
    rw [qFalling_def, Finset.prod_ne_zero_iff]; exact hbr_ne
  have heval := congrArg (fun p : Polynomial ℝ ↦ p.eval (q ^ x) / qFalling q x (k + 1))
    (X_pow_eq_sum_qLagrangeBasisPoly hq hq1 k)
  rw [Polynomial.eval_pow, Polynomial.eval_X, ← Real.rpow_natCast (q ^ x) k,
    ← Real.rpow_mul hq.le, mul_comm x (k : ℝ), Polynomial.eval_finsetSum, Finset.sum_div] at heval
  rw [Finset.mul_sum]
  refine heval.trans (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hprod : (qLagrangeBasisPoly q k i).eval (q ^ x) * Real.qBracket q (x - (i : ℝ)) =
      qFalling q x (k + 1) := by
    have hmul := congrArg (fun p : Polynomial ℝ ↦ p.eval (q ^ x))
      (qLagrangeBasisPoly_mul_qBracketShiftPoly q hik)
    rwa [Polynomial.eval_mul, eval_qBracketShiftPoly_rpow hq hq1 (i : ℤ) x,
      eval_qFallingPoly_rpow hq hq1 (k + 1) x, Int.cast_natCast] at hmul
  have hdiv_basis : (qLagrangeBasisPoly q k i).eval (q ^ x) / qFalling q x (k + 1) =
      (Real.qBracket q (x - (i : ℝ)))⁻¹ := by
    rw [div_eq_iff hfall_ne, ← hprod]; field_simp [hbr_ne i hi]
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc, hdiv_basis]; ring

/-- Natural-number specialization of the $q$-partial fraction decomposition, valid for all
$q > 0$ (including $q = 1$) and $k < n$. -/
theorem qPow_div_qFalling_natCast {q : ℝ} (hq : 0 < q) {k n : ℕ} (hkn : k < n) :
    q ^ (k * n) / qFalling q (n : ℝ) (k + 1) =
      (qFactorial q k)⁻¹ *
        ∑ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - i) * qBinom q k i *
            q ^ ((k + 1).choose 2 + i.choose 2) * (qInt q (n - i))⁻¹ := by
  have heq_ne : ∀ {t : ℝ}, 0 < t → t ≠ 1 →
      t ^ (k * n) / qFalling t (n : ℝ) (k + 1) = (qFactorial t k)⁻¹ *
        ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * qBinom t k i *
          t ^ ((k + 1).choose 2 + i.choose 2) * (qInt t (n - i))⁻¹ := by
    intro t ht ht1
    have h := qPow_div_qFalling_eq_sum ht ht1 k (n : ℝ) fun i hi ↦ by
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact (Nat.cast_injective (R := ℝ)).ne (by omega : n ≠ i)
    rw [← Real.rpow_natCast t (k * n), show ((k * n : ℕ) : ℝ) = (k : ℝ) * (n : ℝ) by push_cast; rfl,
      h]
    refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hin : i ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hkn.le
    rw [show (n : ℝ) - (i : ℝ) = ((n - i : ℕ) : ℝ) by rw [Nat.cast_sub hin],
      ← qInt_eq_realQBracket ht (n - i)]
  by_cases hq1 : q = 1
  · subst hq1
    let L : ℝ → ℝ := fun t ↦ t ^ (k * n) / ∏ j ∈ Finset.range (k + 1), qInt t (n - j)
    let R : ℝ → ℝ := fun t ↦ (qFactorial t k)⁻¹ * ∑ i ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ (k - i) * qBinom t k i * t ^ ((k + 1).choose 2 + i.choose 2) * (qInt t (n - i))⁻¹
    have hqInt_cont : ∀ m : ℕ, Continuous (fun t : ℝ ↦ qInt t m) := fun m ↦ by
      simpa only [eval_polyQInt] using (polyQInt ℝ m).continuous
    have hL_cont : ContinuousAt L 1 := ContinuousAt.div (continuous_pow _).continuousAt
      (continuous_finsetProd _ fun j _ ↦ hqInt_cont (n - j)).continuousAt
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦ (qInt_pos_of_pos one_pos
        (Nat.sub_pos_of_lt ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans_lt hkn))).ne')
    have hR_cont : ContinuousAt R 1 := by
      refine ContinuousOn.continuousAt (ContinuousOn.mul ?_
          (continuousOn_finsetSum _ fun i hi ↦ ?_)) (isOpen_Ioi.mem_nhds one_pos)
      · refine ContinuousOn.inv₀ ?_ fun t ht ↦ (qFactorial_pos_of_pos ht k).ne'
        simpa only [eval_polyQFactorial] using (polyQFactorial ℝ k).continuous.continuousOn
      · have hbin : Continuous (fun t : ℝ ↦ qBinom t k i) := by
          simpa only [eval_polyQBinom] using (polyQBinom ℝ k i).continuous
        have hin : i < n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt hkn
        exact ((continuous_const.mul hbin).mul (continuous_pow _)).continuousOn.mul
          ((hqInt_cont (n - i)).continuousOn.inv₀
            fun t ht ↦ (qInt_pos_of_pos ht (Nat.sub_pos_of_lt hin)).ne')
    have h_ev : ∀ᶠ t in nhdsWithin (1 : ℝ) {(1 : ℝ)}ᶜ, L t = R t := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds one_pos), self_mem_nhdsWithin] with
        t ht ht1
      dsimp only [L, R]; rw [← qFalling_natCast ht hkn]; exact heq_ne ht ht1
    have h1 := tendsto_nhds_unique ((hL_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' h_ev)
      (hR_cont.tendsto.mono_left nhdsWithin_le_nhds)
    dsimp only [L, R] at h1; rwa [qFalling_natCast one_pos hkn]
  · exact heq_ne hq hq1

end QPartialFractions

section VarphiIdentities

/-- First form of Farhi's coefficient $\varphi_r(q, k)$:
$\varphi_r(q, k) = (-1)^k [k]_q! \sum_{i=0}^{r-1} q^{i k} \frac{[r-1]_i}{[k+r]_{i+1}}$. -/
noncomputable def varphi (q : ℝ) (r k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * qFactorial q k *
    ∑ i ∈ Finset.range r,
      q ^ (i * k) * (qFalling q ((r - 1 : ℕ) : ℝ) i / qFalling q ((k + r : ℕ) : ℝ) (i + 1))

/-- Definitional unfolding of `QAnalogue.varphi`. -/
theorem varphi_def (q : ℝ) (r k : ℕ) : varphi q r k = (-1 : ℝ) ^ k * qFactorial q k *
    ∑ i ∈ Finset.range r,
      q ^ (i * k) * (qFalling q ((r - 1 : ℕ) : ℝ) i / qFalling q ((k + r : ℕ) : ℝ) (i + 1)) := rfl

/-- Second form of Farhi's coefficient $\varphi_r(q, k)$ (well-behaved as $q \to 1$):
$(-1)^k [k]_q! [r-1]_q! q^{-r+1}
\sum_{i=0}^{r-1} \frac{(q-1)^i q^{\binom{i+1}{2} - i(r-1)}}{[r-1-i]_q!} \frac{1}{[k+i+1]_q}$. -/
noncomputable def varphiAlt (q : ℝ) (r k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * qFactorial q k * qFactorial q (r - 1) * q ^ (-((r - 1 : ℕ) : ℤ)) *
    ∑ i ∈ Finset.range r, ((q - 1) ^ i *
      q ^ (((i + 1).choose 2 : ℤ) - (i : ℤ) * ((r - 1 : ℕ) : ℤ)) /
      qFactorial q (r - 1 - i)) * (qInt q (k + i + 1))⁻¹

/-- Definitional unfolding of `QAnalogue.varphiAlt`. -/
theorem varphiAlt_def (q : ℝ) (r k : ℕ) : varphiAlt q r k =
    (-1 : ℝ) ^ k * qFactorial q k * qFactorial q (r - 1) * q ^ (-((r - 1 : ℕ) : ℤ)) *
      ∑ i ∈ Finset.range r, ((q - 1) ^ i *
        q ^ (((i + 1).choose 2 : ℤ) - (i : ℤ) * ((r - 1 : ℕ) : ℤ)) /
        qFactorial q (r - 1 - i)) * (qInt q (k + i + 1))⁻¹ := rfl

/-- Specialization $\varphi_1(q, k) = (-1)^k [k]_q! / [k + 1]_q$ for $q > 0$. -/
theorem varphi_one {q : ℝ} (hq : 0 < q) (k : ℕ) :
    varphi q 1 k = (-1 : ℝ) ^ k * qFactorial q k / qInt q (k + 1) := by
  rw [varphi_def, Finset.range_one, Finset.sum_singleton, Nat.sub_self, zero_mul, pow_zero,
    Nat.cast_zero, qFalling_zero, zero_add, qFalling_one, ← qInt_eq_realQBracket hq (k + 1)]; ring

/-- Specialization of `QAnalogue.varphiAlt` at $r = 1$: $(-1)^k [k]_q! / [k + 1]_q$. -/
theorem varphiAlt_one (q : ℝ) (k : ℕ) :
    varphiAlt q 1 k = (-1 : ℝ) ^ k * qFactorial q k / qInt q (k + 1) := by
  rw [varphiAlt_def, Finset.range_one, Finset.sum_singleton]; simp [div_eq_mul_inv]

/-- Specialization of `QAnalogue.varphiAlt` at $r = 2$:
$(-1)^k [k]_q! q^{-1} \left(\frac{1}{[k + 1]_q} + \frac{q - 1}{[k + 2]_q}\right)$. -/
theorem varphiAlt_two (q : ℝ) (k : ℕ) : varphiAlt q 2 k = (-1 : ℝ) ^ k * qFactorial q k * q⁻¹ *
    ((qInt q (k + 1))⁻¹ + (q - 1) * (qInt q (k + 2))⁻¹) := by
  rw [varphiAlt_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]; simp

/-- Specialization of `QAnalogue.varphiAlt` at $q = 1$ for every $r \ge 1$:
$(-1)^k k! / (k + 1)$. -/
theorem varphiAlt_one_left {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    varphiAlt 1 r k = (-1 : ℝ) ^ k * (k.factorial : ℝ) / (k + 1 : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  clear hr; rw [varphiAlt_def, Nat.add_sub_cancel, Finset.sum_range_succ']
  have hzero : ∑ i ∈ Finset.range m, (((1 : ℝ) - 1) ^ (i + 1) * (1 : ℝ) ^
        (((i + 1 + 1).choose 2 : ℤ) - ((i + 1 : ℕ) : ℤ) * (m : ℤ)) /
        qFactorial 1 (m - (i + 1))) * (qInt 1 (k + (i + 1) + 1))⁻¹ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [sub_self, zero_pow (Nat.succ_ne_zero i)]
  rw [hzero, zero_add]
  simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, one_zpow, mul_one, Nat.sub_zero,
    qFactorial_one_left, one_div, qInt_one_left, Nat.cast_add, Nat.cast_one, add_zero]
  have hm : ((m.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [show (-1 : ℝ) ^ k * (k.factorial : ℝ) * (m.factorial : ℝ) *
      (((m.factorial : ℝ))⁻¹ * ((k : ℝ) + 1)⁻¹) = ((-1 : ℝ) ^ k * (k.factorial : ℝ) / (k + 1 : ℝ)) *
      ((m.factorial : ℝ) * (m.factorial : ℝ)⁻¹) by ring, mul_inv_cancel₀ hm, mul_one]

/-- First expression of `QAnalogue.qFallingSumLimit` as `QAnalogue.varphi` for $q > 0$,
$q \neq 1$, and $r \ge 1$. -/
theorem qFallingSumLimit_eq_varphi {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {r : ℕ} (hr : 1 ≤ r)
    (k : ℕ) : qFallingSumLimit q r k = varphi q r k :=
  (qFallingSumLimit_eq_sum hq hq1 hr k).trans (varphi_def q r k).symm

private lemma qBinom_mul_qBinom {q : ℝ} (hq : 0 < q) {m i j : ℕ} (hji : j ≤ i) (him : i ≤ m) :
    qBinom q m i * qBinom q i j = qBinom q m j * qBinom q (m - j) (i - j) := by
  have hden : qFactorial q j * qFactorial q (i - j) * qFactorial q (m - i) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (qFactorial_pos_of_pos hq _).ne' (qFactorial_pos_of_pos hq _).ne')
      (qFactorial_pos_of_pos hq _).ne'
  apply mul_right_cancel₀ hden
  have h1 := qBinom_mul_qFactorial_mul_qFactorial q hji
  have h2 := qBinom_mul_qFactorial_mul_qFactorial q him
  have h3 := qBinom_mul_qFactorial_mul_qFactorial q (hji.trans him)
  have h4 := qBinom_mul_qFactorial_mul_qFactorial q (Nat.sub_le_sub_right him j)
  rw [show m - j - (i - j) = m - i by omega] at h4
  linear_combination (qBinom q m i * qFactorial q (m - i)) * h1 + h2 - h3 -
    (qBinom q m j * qFactorial q j) * h4

private lemma varphi_zpow_inner (m j l : ℕ) :
    -((j + l : ℤ) * ((m : ℤ) + 1)) + (((j + l + 1).choose 2 : ℤ) + (j.choose 2 : ℤ)) =
      (l.choose 2 : ℤ) + (l : ℤ) * ((j : ℤ) - (m : ℤ)) +
        ((j : ℤ) ^ 2 - (j : ℤ) * ((m : ℤ) + 1)) := by
  have h1 := two_mul_choose_two (j + l + 1)
  have h2 := two_mul_choose_two j
  have h3 := two_mul_choose_two l
  rw [Nat.add_sub_cancel] at h1
  have h2z : (2 : ℤ) * (j.choose 2 : ℤ) = (j : ℤ) * ((j : ℤ) - 1) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj; · simp
    · zify [hj] at h2; exact h2
  have h3z : (2 : ℤ) * (l.choose 2 : ℤ) = (l : ℤ) * ((l : ℤ) - 1) := by
    rcases Nat.eq_zero_or_pos l with rfl | hl; · simp
    · zify [hl] at h3; exact h3
  zify at h1; linarith

private lemma varphi_zpow_outer (m i : ℕ) (him : i ≤ m) :
    -(((i + 1).choose 2 : ℤ)) + (((m - i : ℕ) : ℤ) ^ 2 - ((m - i : ℕ) : ℤ) * ((m : ℤ) + 1)) =
      -(m : ℤ) + (((i + 1).choose 2 : ℤ) - (i : ℤ) * (m : ℤ)) := by
  have h1 := two_mul_choose_two (i + 1); rw [Nat.add_sub_cancel] at h1; zify at h1
  have hsub : ((m - i : ℕ) : ℤ) = (m : ℤ) - (i : ℤ) := by zify [him]
  rw [hsub]; linarith

private lemma sum_Icc_one_eq_choose_two (d : ℕ) :
    ∑ t ∈ Finset.Icc 1 d, (t : ℤ) = ((d + 1).choose 2 : ℤ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos d), ih, choose_two_succ_nat (d + 1)]
    push_cast; ring

private lemma gauss_binom_eval_neg_zpow {q : ℝ} (hq : 0 < q) (d : ℕ) :
    (∑ l ∈ Finset.range (d + 1),
        q ^ (l.choose 2) * qBinom q d l * (1 : ℝ) ^ (d - l) * (-q ^ (-(d : ℤ))) ^ l) =
      q ^ (-(((d + 1).choose 2 : ℤ))) * (q - 1) ^ d * qFactorial q d := by
  rw [← gauss_binomial_formula q (1 : ℝ) (-q ^ (-(d : ℤ))) d]
  have hprod : ∏ l ∈ Finset.range d, ((1 : ℝ) + q ^ l * (-q ^ (-(d : ℤ)))) =
      ∏ t ∈ Finset.Icc 1 d, (q ^ (-(t : ℤ)) * (q - 1) * qInt q t) := by
    refine Finset.prod_nbij (fun l ↦ d - l) ?_ ?_ ?_ ?_
    · intro l hl; rw [Finset.mem_range] at hl; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro l₁ hl₁ l₂ hl₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hl₁ hl₂; dsimp only at heq; omega
    · intro t ht; rw [Finset.mem_coe, Finset.mem_Icc] at ht
      exact ⟨d - t, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro l hl; rw [Finset.mem_range] at hl
      have hexp : (l : ℤ) + -(d : ℤ) = -((d - l : ℕ) : ℤ) := by zify [hl.le]; ring
      rw [mul_neg, ← zpow_natCast q l, ← zpow_add₀ hq.ne', hexp, ← sub_eq_add_neg,
        show (1 : ℝ) - q ^ (-((d - l : ℕ) : ℤ)) = q ^ (-((d - l : ℕ) : ℤ)) * (q ^ (d - l) - 1)
          by rw [mul_sub, mul_one, ← zpow_natCast q (d - l), ← zpow_add₀ hq.ne', neg_add_cancel,
            zpow_zero], ← qInt_mul_sub_one q (d - l)]; ring
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Icc, Nat.add_sub_cancel, ← qFactorial_eq_prod_Icc]
  congr 2
  have hzp : ∀ s : Finset ℕ, (∏ t ∈ s, q ^ (-(t : ℤ))) = q ^ (-∑ t ∈ s, (t : ℤ)) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ihs =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ihs, ← zpow_add₀ hq.ne', neg_add]
  rw [hzp, sum_Icc_one_eq_choose_two]

private lemma varphi_double_sum_swap {q : ℝ} (hq : 0 < q) (k m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1),
        q ^ (-((i * (m + 1) : ℕ) : ℤ)) * qBinom q m i *
          ((-1 : ℝ) ^ (i - j) * qBinom q i j * q ^ ((i + 1).choose 2 + j.choose 2) *
            (qInt q (k + (m + 1) - j))⁻¹)) =
      ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m - j + 1),
        (q ^ (l.choose 2) * qBinom q (m - j) l * (1 : ℝ) ^ (m - j - l) *
            (-q ^ (-((m - j : ℕ) : ℤ))) ^ l) *
          (q ^ ((j : ℤ) ^ 2 - (j : ℤ) * ((m : ℤ) + 1)) * qBinom q m j *
            (qInt q (k + (m + 1) - j))⁻¹) := by
  let g : (i : ℕ) × ℕ → ℝ := fun p ↦ q ^ (-((p.1 * (m + 1) : ℕ) : ℤ)) * qBinom q m p.1 *
    ((-1 : ℝ) ^ (p.1 - p.2) * qBinom q p.1 p.2 * q ^ ((p.1 + 1).choose 2 + p.2.choose 2) *
      (qInt q (k + (m + 1) - p.2))⁻¹)
  let h : (j : ℕ) × ℕ → ℝ := fun p ↦ (q ^ (p.2.choose 2) * qBinom q (m - p.1) p.2 *
      (1 : ℝ) ^ (m - p.1 - p.2) * (-q ^ (-((m - p.1 : ℕ) : ℤ))) ^ p.2) *
    (q ^ ((p.1 : ℤ) ^ 2 - (p.1 : ℤ) * ((m : ℤ) + 1)) * qBinom q m p.1 *
      (qInt q (k + (m + 1) - p.1))⁻¹)
  change (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1), g ⟨i, j⟩) =
    ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m - j + 1), h ⟨j, l⟩
  rw [← Finset.sum_sigma, ← Finset.sum_sigma]
  refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp ⊢; dsimp only; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
    have hj : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have hs : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by simpa [hj] using (Sigma.mk.inj_iff.mp heq).2
    exact Sigma.ext (by omega) (heq_of_eq hj)
  · intro p hp; simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨⟨p.1 + p.2, p.1⟩, ?_, Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left p.1 p.2))⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
  · intro p hp; rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
    have hji : p.2 ≤ p.1 := Nat.lt_succ_iff.mp hp.2
    have him : p.1 ≤ m := Nat.lt_succ_iff.mp hp.1
    set j := p.2; set l := p.1 - p.2; have hi_eq : p.1 = j + l := (Nat.add_sub_of_le hji).symm
    have hneg : (-q ^ (-((m - j : ℕ) : ℤ))) ^ l =
        (-1 : ℝ) ^ l * q ^ ((l : ℤ) * ((j : ℤ) - (m : ℤ))) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← zpow_natCast (q ^ (-((m - j : ℕ) : ℤ))) l, ← zpow_mul,
        show (-((m - j : ℕ) : ℤ)) * (l : ℤ) = (l : ℤ) * ((j : ℤ) - (m : ℤ)) by
          have : ((m - j : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) := by zify [hji.trans him]
          rw [this]; ring]
    have hbin := qBinom_mul_qBinom hq hji him
    have hexp : q ^ (-(((j + l) * (m + 1) : ℕ) : ℤ)) * q ^ ((j + l + 1).choose 2 + j.choose 2) =
        q ^ (l.choose 2) * q ^ ((l : ℤ) * ((j : ℤ) - (m : ℤ))) *
          q ^ ((j : ℤ) ^ 2 - (j : ℤ) * ((m : ℤ) + 1)) := by
      rw [← zpow_natCast q ((j + l + 1).choose 2 + j.choose 2), ← zpow_natCast q (l.choose 2),
        ← zpow_add₀ hq.ne', ← zpow_add₀ hq.ne', ← zpow_add₀ hq.ne']
      congr 1; simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using varphi_zpow_inner m j l
    rw [← hi_eq] at hexp; dsimp only [g, h]
    rw [one_pow, mul_one, hneg, show p.1 - p.2 = l from rfl, show p.2 = j from rfl,
      show q ^ (-((p.1 * (m + 1) : ℕ) : ℤ)) * qBinom q m p.1 * ((-1 : ℝ) ^ l * qBinom q p.1 j *
            q ^ ((p.1 + 1).choose 2 + j.choose 2) * (qInt q (k + (m + 1) - j))⁻¹) =
        (-1 : ℝ) ^ l * (qBinom q m p.1 * qBinom q p.1 j) *
          (q ^ (-((p.1 * (m + 1) : ℕ) : ℤ)) * q ^ ((p.1 + 1).choose 2 + j.choose 2)) *
          (qInt q (k + (m + 1) - j))⁻¹ by ring, hbin, hexp]; ring

private lemma varphi_rev_sum {q : ℝ} (hq : 0 < q) (k m : ℕ) :
    ∑ j ∈ Finset.range (m + 1),
        (q ^ (-(((m - j + 1).choose 2 : ℤ))) * (q - 1) ^ (m - j) * qFactorial q (m - j)) *
          (q ^ ((j : ℤ) ^ 2 - (j : ℤ) * ((m : ℤ) + 1)) * qBinom q m j *
            (qInt q (k + (m + 1) - j))⁻¹) =
      qFactorial q m * q ^ (-(m : ℤ)) * ∑ i ∈ Finset.range (m + 1),
        ((q - 1) ^ i * q ^ (((i + 1).choose 2 : ℤ) - (i : ℤ) * (m : ℤ)) /
          qFactorial q (m - i)) * (qInt q (k + i + 1))⁻¹ := by
  rw [Finset.mul_sum]; refine Finset.sum_nbij (fun j ↦ m - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂; dsimp only at heq; omega
  · intro i hi; rw [Finset.mem_coe, Finset.mem_range] at hi
    exact ⟨m - i, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
  · intro j hj; rw [Finset.mem_range] at hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp hj
    have hsub_id : m - (m - j) = j := Nat.sub_sub_self hjm
    have hfac : qFactorial q (m - j) * qBinom q m j = qFactorial q m / qFactorial q j := by
      rw [eq_div_iff (qFactorial_pos_of_pos hq j).ne', ← qBinom_sub_self q hjm]
      have := qBinom_mul_qFactorial_mul_qFactorial q (Nat.sub_le m j)
      rw [hsub_id] at this; linarith
    have hexp :
        q ^ (-(((m - j + 1).choose 2 : ℤ))) * q ^ ((j : ℤ) ^ 2 - (j : ℤ) * ((m : ℤ) + 1)) =
          q ^ (-(m : ℤ)) * q ^ (((m - j + 1).choose 2 : ℤ) - ((m - j : ℕ) : ℤ) * (m : ℤ)) := by
      rw [← zpow_add₀ hq.ne', ← zpow_add₀ hq.ne']
      congr 1; simpa [hsub_id] using varphi_zpow_outer m (m - j) (Nat.sub_le m j)
    rw [show k + (m + 1) - j = k + (m - j) + 1 by omega, hsub_id,
      show q ^ (-(((m - j + 1).choose 2 : ℤ))) * (q - 1) ^ (m - j) * qFactorial q (m - j) *
          (q ^ ((j : ℤ) ^ 2 - (j : ℤ) * ((m : ℤ) + 1)) * qBinom q m j *
            (qInt q (k + (m - j) + 1))⁻¹) =
        (q ^ (-(((m - j + 1).choose 2 : ℤ))) * q ^ ((j : ℤ) ^ 2 - (j : ℤ) * ((m : ℤ) + 1))) *
          (qFactorial q (m - j) * qBinom q m j) * (q - 1) ^ (m - j) *
          (qInt q (k + (m - j) + 1))⁻¹ by ring, hexp, hfac]; ring

/-- Equivalence of the two expressions `QAnalogue.varphi` and `QAnalogue.varphiAlt` for all
$q > 0$ (including $q = 1$), $r \ge 1$, and $k \in \mathbb{N}$. -/
theorem varphi_eq_varphiAlt {q : ℝ} (hq : 0 < q) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    varphi q r k = varphiAlt q r k := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  clear hr; rw [varphi_def, varphiAlt_def, Nat.add_sub_cancel]
  have hstep1 : ∑ i ∈ Finset.range (m + 1), q ^ (i * k) * (qFalling q (m : ℝ) i /
        qFalling q ((k + (m + 1) : ℕ) : ℝ) (i + 1)) =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1),
        q ^ (-((i * (m + 1) : ℕ) : ℤ)) * qBinom q m i * ((-1 : ℝ) ^ (i - j) * qBinom q i j *
          q ^ ((i + 1).choose 2 + j.choose 2) * (qInt q (k + (m + 1) - j))⁻¹) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : q ^ (i * k) = q ^ (-((i * (m + 1) : ℕ) : ℤ)) * q ^ (i * (k + (m + 1))) := by
      rw [← zpow_natCast q (i * k), ← zpow_natCast q (i * (k + (m + 1))), ← zpow_add₀ hq.ne']
      congr 1; push_cast; ring
    rw [hpow, show q ^ (-((i * (m + 1) : ℕ) : ℤ)) * q ^ (i * (k + (m + 1))) *
          (qFalling q (m : ℝ) i / qFalling q ((k + (m + 1) : ℕ) : ℝ) (i + 1)) =
        q ^ (-((i * (m + 1) : ℕ) : ℤ)) * qFalling q (m : ℝ) i *
          (q ^ (i * (k + (m + 1))) / qFalling q ((k + (m + 1) : ℕ) : ℝ) (i + 1)) by ring,
      qPow_div_qFalling_natCast hq (by omega : i < k + (m + 1)),
      ← mul_assoc _ _ (∑ j ∈ Finset.range (i + 1), _),
      mul_assoc (q ^ (-((i * (m + 1) : ℕ) : ℤ))) (qFalling q (m : ℝ) i) (qFactorial q i)⁻¹,
      ← div_eq_mul_inv, ← qBinom_eq_qFalling_div hq m i, mul_assoc _ (qBinom q m i) _,
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hgauss : ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m - j + 1),
        (q ^ (l.choose 2) * qBinom q (m - j) l * (1 : ℝ) ^ (m - j - l) *
            (-q ^ (-((m - j : ℕ) : ℤ))) ^ l) *
          (q ^ ((j : ℤ) ^ 2 - (j : ℤ) * ((m : ℤ) + 1)) * qBinom q m j *
            (qInt q (k + (m + 1) - j))⁻¹) =
      ∑ j ∈ Finset.range (m + 1),
        (q ^ (-(((m - j + 1).choose 2 : ℤ))) * (q - 1) ^ (m - j) * qFactorial q (m - j)) *
          (q ^ ((j : ℤ) ^ 2 - (j : ℤ) * ((m : ℤ) + 1)) * qBinom q m j *
            (qInt q (k + (m + 1) - j))⁻¹) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, gauss_binom_eval_neg_zpow hq (m - j)]
  rw [hstep1, varphi_double_sum_swap hq k m, hgauss, varphi_rev_sum hq k m]; ring

/-- Specialization of `QAnalogue.varphi` at $q = 1$ for every $r \ge 1$:
$(-1)^k k! / (k + 1)$. -/
theorem varphi_one_left {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    varphi 1 r k = (-1 : ℝ) ^ k * (k.factorial : ℝ) / (k + 1 : ℝ) :=
  (varphi_eq_varphiAlt one_pos hr k).trans (varphiAlt_one_left hr k)

/-- Equivalence of `QAnalogue.qFallingSumLimit` and `QAnalogue.varphiAlt` for $q > 0$, $q \neq 1$,
and $r \ge 1$. -/
theorem qFallingSumLimit_eq_varphiAlt {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {r : ℕ} (hr : 1 ≤ r)
    (k : ℕ) : qFallingSumLimit q r k = varphiAlt q r k :=
  (qFallingSumLimit_eq_varphi hq hq1 hr k).trans (varphi_eq_varphiAlt hq hr k)

/-- Second closed form for $g_r(q, k)$ when $q > 0$, $q \neq 1$, and $r \ge 1$:
$g_r(q, k) = (-1)^k [k]_q! [r-1]_q! q^{-r+1}
\sum_{i=0}^{r-1} \frac{(q-1)^i q^{\binom{i+1}{2} - i(r-1)}}{[r-1-i]_q!} \frac{1}{[k+i+1]_q}$. -/
theorem qFallingSumLimit_eq_sum_alt {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {r : ℕ} (hr : 1 ≤ r)
    (k : ℕ) : qFallingSumLimit q r k = (-1 : ℝ) ^ k * qFactorial q k * qFactorial q (r - 1) *
      q ^ (-((r - 1 : ℕ) : ℤ)) * ∑ i ∈ Finset.range r, ((q - 1) ^ i *
        q ^ (((i + 1).choose 2 : ℤ) - (i : ℤ) * ((r - 1 : ℕ) : ℤ)) /
        qFactorial q (r - 1 - i)) * (qInt q (k + i + 1))⁻¹ :=
  (qFallingSumLimit_eq_varphiAlt hq hq1 hr k).trans (varphiAlt_def q r k)

/-- Continuity of $q \mapsto \varphi_r^{\mathrm{alt}}(q, k)$ on $(0, \infty)$ for all $r \ge 1$
and $k \in \mathbb{N}$. -/
theorem continuousOn_varphiAlt {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ContinuousOn (fun q : ℝ ↦ varphiAlt q r k) (Set.Ioi 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  clear hr
  have hfac : ∀ n : ℕ, ContinuousOn (fun q : ℝ ↦ qFactorial q n) (Set.Ioi 0) := fun n ↦ by
    simpa only [eval_polyQFactorial] using (polyQFactorial ℝ n).continuous.continuousOn
  have hint : ∀ n : ℕ, ContinuousOn (fun q : ℝ ↦ qInt q n) (Set.Ioi 0) := fun n ↦ by
    simpa only [eval_polyQInt] using (polyQInt ℝ n).continuous.continuousOn
  have hzpow : ∀ e : ℤ, ContinuousOn (fun q : ℝ ↦ q ^ e) (Set.Ioi 0) := fun e ↦
    continuousOn_id.zpow₀ e (fun q hq ↦ Or.inl (Set.mem_Ioi.mp hq).ne')
  simp only [varphiAlt_def, Nat.add_sub_cancel]
  exact ContinuousOn.mul (((continuousOn_const.mul (hfac k)).mul (hfac m)).mul
      (hzpow (-(m : ℤ)))) (continuousOn_finsetSum _ fun i _ ↦ ContinuousOn.mul
    (ContinuousOn.div (((continuousOn_id.sub continuousOn_const).pow i).mul
        (hzpow (((i + 1).choose 2 : ℤ) - (i : ℤ) * (m : ℤ))))
      (hfac (m - i)) fun q hq ↦ (qFactorial_pos_of_pos hq (m - i)).ne')
    ((hint (k + i + 1)).inv₀ fun q hq ↦ (qInt_pos_of_pos hq (Nat.succ_pos _)).ne'))

/-- Limit as $q \to 1$ of `QAnalogue.varphiAlt q r k` for $r \ge 1$:
$\lim_{q \to 1} \varphi_r^{\mathrm{alt}}(q, k) = (-1)^k \frac{k!}{k + 1}$. -/
theorem tendsto_varphiAlt_one {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ varphiAlt q r k) (nhds 1)
      (nhds ((-1 : ℝ) ^ k * (k.factorial : ℝ) / (k + 1 : ℝ))) := by
  simpa [varphiAlt_one_left hr k] using
    ((continuousOn_varphiAlt hr k).continuousAt (isOpen_Ioi.mem_nhds one_pos)).tendsto

/-- Continuity of $q \mapsto \varphi_r(q, k)$ on $(0, \infty)$ for all $r \ge 1$ and
$k \in \mathbb{N}$. -/
theorem continuousOn_varphi {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ContinuousOn (fun q : ℝ ↦ varphi q r k) (Set.Ioi 0) :=
  (continuousOn_varphiAlt hr k).congr fun _ hq ↦ varphi_eq_varphiAlt hq hr k

/-- Limit as $q \to 1$ of `QAnalogue.varphi q r k` for $r \ge 1$:
$\lim_{q \to 1} \varphi_r(q, k) = (-1)^k \frac{k!}{k + 1}$. -/
theorem tendsto_varphi_one {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ varphi q r k) (nhds 1)
      (nhds ((-1 : ℝ) ^ k * (k.factorial : ℝ) / (k + 1 : ℝ))) :=
  (tendsto_varphiAlt_one hr k).congr' (Filter.Eventually.mono (isOpen_Ioi.mem_nhds one_pos)
    fun _ hq ↦ (varphi_eq_varphiAlt hq hr k).symm)

end VarphiIdentities

end Papers.arxiv_2501_02499
