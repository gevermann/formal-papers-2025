module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Bivariate
   $q$-Appell Polynomials", arXiv:2505.22500 (arXiv:2505.22500v1),
   https://arxiv.org/abs/2505.22500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22500.Bivariate

/-!
# Scaling Sequence $\mathrm{A}_{n,q}(a; u)$ and Rescaling Expansion

This module formalizes Theorem 8 and the associated sequence $\mathrm{A}_{n,q}(a; u)$ in Section
2.1 of Ronald Orozco López, *Deformed Bivariate $q$-Appell Polynomials* (`arXiv:2505.22500v1`):

1. **Recursive Sequence $\mathrm{A}_{n,q}(a; u)$**: recursive definition via
   $\sum_{k=0}^n \binom{n}{k}_q u^{-(k(n-k))} a^k \mathrm{A}_{n-k,q}(a; u) = 1$, equivalent
   `Finset.Icc 1 (n + 1)` recurrence, and closed formulas at $n = 0, 1, 2, 3$.
2. **Formal Generating-Function Factorization and Scaling Expansion**: factorization
   $\mathrm{e}_q(y t, u) = \mathrm{e}_q(a y t, u) \sum_{n=0}^\infty u^{\binom{n}{2}}
   \mathrm{A}_{n,q}(a; u) \frac{(y t)^n}{[n]_q!}$ for $u \ne 0$ and the scaling expansion of
   $\mathrm{P}_{n,q}^{(\alpha)}(x, y; u)$ in terms of $\mathrm{P}_{n-k,q}^{(\alpha)}(x, a y; u)$.
3. **$q$-Pochhammer Specializations**: $\mathrm{A}_{n,q}(a; 1) = (a; q)_n$ and
   $\mathrm{A}_{n,q}(a; q) = (a; q^{-1})_n$.

## Main declarations

* `Papers.«arxiv-2505.22500».seqA`, `Papers.«arxiv-2505.22500».seqA_succ_Icc`,
  `Papers.«arxiv-2505.22500».sum_seqA_rec`, `Papers.«arxiv-2505.22500».seqA_zero`,
  `Papers.«arxiv-2505.22500».seqA_one_nat`, `Papers.«arxiv-2505.22500».seqA_two_nat`,
  `Papers.«arxiv-2505.22500».seqA_three_nat`.
* `Papers.«arxiv-2505.22500».deformedQExpSeries_eq_mul_seqA`,
  `Papers.«arxiv-2505.22500».deformedBivariateQAppell_eq_sum_seqA`,
  `Papers.«arxiv-2505.22500».seqA_one_param`, `Papers.«arxiv-2505.22500».seqA_self_param`.

## Source correspondence

* `main.tex` (`arXiv:2505.22500v1`, Section 2.1):
  - Theorem 8 (`\label{theo_iden8}`, lines 300--338): `seqA`, `sum_seqA_rec`, `seqA_zero`,
    `seqA_one_nat`, `seqA_two_nat`, `seqA_three_nat`, `deformedQExpSeries_eq_mul_seqA`,
    `deformedBivariateQAppell_eq_sum_seqA`, `seqA_one_param`, `seqA_self_param`.
-/

@[expose] public section

namespace Papers.arxiv_2505_22500

open Finset

section SeqA

variable {K : Type*} [Field K]

/-- The sequence $\mathrm{A}_{n,q}(a; u)$ defined recursively via
$\sum_{k=0}^n \binom{n}{k}_q u^{k(k-n)} a^k \mathrm{A}_{n-k,q}(a; u) = 1$, i.e.
$\mathrm{A}_{n+1,q}(a; u) =
1 - \sum_{j=0}^n \binom{n+1}{j+1}_q u^{-(j+1)(n-j)} a^{j+1} \mathrm{A}_{n-j,q}(a; u)$. -/
noncomputable def seqA (q a u : K) : ℕ → K
  | 0 => 1
  | n + 1 =>
    1 - ∑ j ∈ Finset.range (n + 1),
      QAnalogue.qBinom q (n + 1) (j + 1) * (u ^ ((j + 1) * (n - j)))⁻¹ * a ^ (j + 1) *
        seqA q a u (n - j)
termination_by n => n
decreasing_by omega

/-- Equivalent `Finset.Icc 1 (n + 1)` form of the recurrence for `seqA`:
$\mathrm{A}_{n+1,q}(a; u) =
1 - \sum_{k=1}^{n+1} \binom{n+1}{k}_q u^{-k(n+1-k)} a^k \mathrm{A}_{n+1-k,q}(a; u)$. -/
theorem seqA_succ_Icc (q a u : K) (n : ℕ) :
    seqA q a u (n + 1) =
      1 - ∑ k ∈ Finset.Icc 1 (n + 1),
        QAnalogue.qBinom q (n + 1) k * (u ^ (k * (n + 1 - k)))⁻¹ * a ^ k *
          seqA q a u (n + 1 - k) := by
  have hIcc : (Finset.range (n + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ =
      Finset.Icc 1 (n + 1) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk, Finset.mem_Icc]
    constructor
    · rintro ⟨y, hy, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
  rw [seqA.eq_2, ← hIcc, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Base case $\mathrm{A}_{0,q}(a; u) = 1$. -/
@[simp, grind =]
theorem seqA_zero (q a u : K) : seqA q a u 0 = 1 := by
  rw [seqA.eq_1]

/-- Value at $n = 1$: $\mathrm{A}_{1,q}(a; u) = 1 - a$. -/
theorem seqA_one_nat (q a u : K) : seqA q a u 1 = 1 - a := by
  rw [seqA.eq_2]
  simp

/-- Value at $n = 2$: $\mathrm{A}_{2,q}(a; u) = 1 - [2]_q u^{-1} a (1 - a) - a^2$. -/
theorem seqA_two_nat (q a u : K) :
    seqA q a u 2 = 1 - QAnalogue.qInt q 2 * u⁻¹ * a * (1 - a) - a ^ 2 := by
  rw [seqA.eq_2, Finset.sum_range_succ, Finset.sum_range_one]
  change 1 - (QAnalogue.qBinom q 2 1 * (u ^ 1)⁻¹ * a ^ 1 * seqA q a u 1 +
    QAnalogue.qBinom q 2 2 * (u ^ 0)⁻¹ * a ^ 2 * seqA q a u 0) = _
  rw [QAnalogue.qBinom_one_right, QAnalogue.qBinom_self, seqA_one_nat, seqA_zero]
  simp only [pow_one, pow_zero, inv_one, mul_one]
  ring

/-- Value at $n = 3$ from the defining recurrence:
$\mathrm{A}_{3,q}(a; u) = 1 - [3]_q u^{-2} a +
[3]_q u^{-2} ([2]_q u^{-1} - 1) a^2 (1 - a) + ([3]_q u^{-2} - 1) a^3$. -/
theorem seqA_three_nat (q a u : K) :
    seqA q a u 3 =
      1 - QAnalogue.qInt q 3 * (u ^ 2)⁻¹ * a +
        QAnalogue.qInt q 3 * (u ^ 2)⁻¹ * (QAnalogue.qInt q 2 * u⁻¹ - 1) * a ^ 2 * (1 - a) +
        (QAnalogue.qInt q 3 * (u ^ 2)⁻¹ - 1) * a ^ 3 := by
  have hq32 : QAnalogue.qBinom q 3 2 = QAnalogue.qInt q 3 := by
    simpa using (QAnalogue.qBinom_sub_self q (show 1 ≤ 3 by decide)).trans
      (QAnalogue.qBinom_one_right q 3)
  rw [seqA.eq_2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  change 1 - ((QAnalogue.qBinom q 3 1 * (u ^ 2)⁻¹ * a ^ 1 * seqA q a u 2 +
    QAnalogue.qBinom q 3 2 * (u ^ 2)⁻¹ * a ^ 2 * seqA q a u 1) +
      QAnalogue.qBinom q 3 3 * (u ^ 0)⁻¹ * a ^ 3 * seqA q a u 0) = _
  rw [QAnalogue.qBinom_one_right, hq32, QAnalogue.qBinom_self, seqA_two_nat, seqA_one_nat,
    seqA_zero]
  simp only [pow_one, pow_zero, inv_one, mul_one]
  ring

/-- Defining recurrence of $\mathrm{A}_{n,q}(a; u)$:
$\sum_{k=0}^n \binom{n}{k}_q u^{-(k(n-k))} a^k \mathrm{A}_{n-k,q}(a; u) = 1$. -/
theorem sum_seqA_rec (q a u : K) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      QAnalogue.qBinom q n k * (u ^ (k * (n - k)))⁻¹ * a ^ k * seqA q a u (n - k)) = 1 := by
  rcases n with _ | m
  · simp
  · rw [Finset.sum_range_succ' _ (m + 1)]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, QAnalogue.qBinom_zero_right, zero_mul,
      pow_zero, inv_one, one_mul]
    conv_lhs => rhs; rw [seqA.eq_2]
    ring

/-- Generating-function factorization of $\mathrm{e}_q(y t, u)$ via $\mathrm{A}_{n,q}(a; u)$ for
$u \ne 0$:
$\mathrm{e}_q(y t, u) =
\mathrm{e}_q(a y t, u) \sum_{n=0}^\infty u^{\binom{n}{2}} \mathrm{A}_{n,q}(a; u)
\frac{(y t)^n}{[n]_q!}$. -/
theorem deformedQExpSeries_eq_mul_seqA {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (a : K) {u : K} (hu : u ≠ 0) (y : K) :
    PowerSeries.rescale y (deformedQExpSeries q u) =
      PowerSeries.rescale (a * y) (deformedQExpSeries q u) *
        qEGF q (fun n ↦ u ^ (n.choose 2) * seqA q a u n * y ^ n) := by
  rw [rescale_deformedQExpSeries_eq_qEGF, rescale_deformedQExpSeries_eq_qEGF, qEGF_mul_qEGF hq]
  congr 1
  funext n
  have hrec := sum_seqA_rec q a u n
  calc
    u ^ n.choose 2 * y ^ n
        = (u ^ n.choose 2 * y ^ n) * 1 := by ring
    _ = (u ^ n.choose 2 * y ^ n) *
          (∑ k ∈ Finset.range (n + 1),
            QAnalogue.qBinom q n k * (u ^ (k * (n - k)))⁻¹ * a ^ k * seqA q a u (n - k)) := by
          rw [hrec]
    _ = ∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * (u ^ k.choose 2 * (a * y) ^ k) *
            (u ^ (n - k).choose 2 * seqA q a u (n - k) * y ^ (n - k)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hch := choose_two_add_choose_two_sub hkn
          have hu_pow : u ^ n.choose 2 * (u ^ (k * (n - k)))⁻¹ =
              u ^ k.choose 2 * u ^ ((n - k).choose 2) := by
            rw [← hch, pow_add u (k.choose 2 + (n - k).choose 2) (k * (n - k)),
              pow_add u (k.choose 2) ((n - k).choose 2)]
            field_simp [pow_ne_zero (k * (n - k)) hu]
          have hy_pow : y ^ k * y ^ (n - k) = y ^ n := by
            rw [← pow_add, Nat.add_sub_cancel' hkn]
          rw [mul_pow a y k]
          calc
            u ^ n.choose 2 * y ^ n *
                (QAnalogue.qBinom q n k * (u ^ (k * (n - k)))⁻¹ * a ^ k * seqA q a u (n - k))
                = QAnalogue.qBinom q n k * (u ^ n.choose 2 * (u ^ (k * (n - k)))⁻¹) *
                    a ^ k * seqA q a u (n - k) * y ^ n := by ring
            _ = QAnalogue.qBinom q n k * (u ^ k.choose 2 * u ^ ((n - k).choose 2)) *
                  a ^ k * seqA q a u (n - k) * (y ^ k * y ^ (n - k)) := by
                rw [hu_pow, hy_pow]
            _ = QAnalogue.qBinom q n k * (u ^ k.choose 2 * (a ^ k * y ^ k)) *
                  (u ^ (n - k).choose 2 * seqA q a u (n - k) * y ^ (n - k)) := by ring

/-- Scaling expansion of $\mathrm{P}_{n,q}^{(\alpha)}(x, y; u)$ in terms of
$\mathrm{P}_{n-k,q}^{(\alpha)}(x, a y; u)$ and $\mathrm{A}_{k,q}(a; u)$ for $u \ne 0$. -/
theorem deformedBivariateQAppell_eq_sum_seqA {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (a : K) {u : K} (hu : u ≠ 0)
    (c : ℕ → K) (n : ℕ) (x y : K) :
    deformedBivariateQAppell q u c n x y =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * u ^ (k.choose 2) * seqA q a u k * y ^ k *
          deformedBivariateQAppell q u c (n - k) x (a * y) := by
  have hgf : qEGF q c * PowerSeries.rescale x (deformedQExpSeries q 1) *
      PowerSeries.rescale y (deformedQExpSeries q u) =
      qEGF q (fun k ↦ u ^ (k.choose 2) * seqA q a u k * y ^ k) *
        (qEGF q c * PowerSeries.rescale x (deformedQExpSeries q 1) *
          PowerSeries.rescale (a * y) (deformedQExpSeries q u)) := by
    rw [deformedQExpSeries_eq_mul_seqA hq a hu y]
    ring
  rw [qEGF_deformedBivariateQAppell hq u c x y,
    qEGF_deformedBivariateQAppell hq u c x (a * y)] at hgf
  have hcoeff := congrArg (PowerSeries.coeff n) hgf
  rw [coeff_qEGF, coeff_qEGF_mul_qEGF hq] at hcoeff
  have heq := (div_left_inj₀ (hq n)).mp hcoeff
  rw [heq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Specialization at $u = 1$: $\mathrm{A}_{n,q}(a; 1) = (a; q)_n$. -/
theorem seqA_one_param (q a : K) (n : ℕ) :
    seqA q a 1 n = TauCeti.qPochhammer a q n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hrec := sum_seqA_rec q a 1 n
    have hqbin_sum : (∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * a ^ k * TauCeti.qPochhammer a q (n - k)) = 1 := by
      clear ih hrec
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ' _ (m + 1)]
        have hstep :
            (∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q (m + 1) (k + 1) * a ^ (k + 1) *
                TauCeti.qPochhammer a q (m + 1 - (k + 1))) +
            QAnalogue.qBinom q (m + 1) 0 * a ^ 0 * TauCeti.qPochhammer a q (m + 1 - 0) =
            (∑ k ∈ Finset.range (m + 1),
              (QAnalogue.qBinom q m (k + 1) + q ^ (m - k) * QAnalogue.qBinom q m k) *
                a ^ (k + 1) * TauCeti.qPochhammer a q (m - k)) +
            TauCeti.qPochhammer a q (m + 1) := by
          simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, QAnalogue.qBinom_zero_right, pow_zero,
            one_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [QAnalogue.qBinom_succ_succ']
        rw [hstep]
        have hsplit :
            (∑ k ∈ Finset.range (m + 1),
              (QAnalogue.qBinom q m (k + 1) + q ^ (m - k) * QAnalogue.qBinom q m k) *
                a ^ (k + 1) * TauCeti.qPochhammer a q (m - k)) =
            (∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q m (k + 1) * a ^ (k + 1) * TauCeti.qPochhammer a q (m - k)) +
            ∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q m k * a ^ k *
                (TauCeti.qPochhammer a q (m - k) * (a * q ^ (m - k))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ a k]
          ring
        rw [hsplit]
        have hshift :
            (∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q m (k + 1) * a ^ (k + 1) * TauCeti.qPochhammer a q (m - k)) +
            TauCeti.qPochhammer a q (m + 1) =
            ∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q m k * a ^ k * TauCeti.qPochhammer a q (m + 1 - k) := by
          conv_rhs => rw [Finset.sum_range_succ' _ m]
          rw [Finset.sum_range_succ (fun k ↦
            QAnalogue.qBinom q m (k + 1) * a ^ (k + 1) * TauCeti.qPochhammer a q (m - k)) m]
          simp only [Nat.sub_zero, QAnalogue.qBinom_zero_right, pow_zero, one_mul,
            QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self m), zero_mul, add_zero, add_left_inj]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Nat.succ_sub_succ_eq_sub]
        have hrearr :
            (∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q m (k + 1) * a ^ (k + 1) * TauCeti.qPochhammer a q (m - k)) +
            (∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q m k * a ^ k *
                (TauCeti.qPochhammer a q (m - k) * (a * q ^ (m - k)))) +
            TauCeti.qPochhammer a q (m + 1) =
            (∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q m k * a ^ k *
                (TauCeti.qPochhammer a q (m - k) * (a * q ^ (m - k)))) +
            ((∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q m (k + 1) * a ^ (k + 1) * TauCeti.qPochhammer a q (m - k)) +
              TauCeti.qPochhammer a q (m + 1)) := by ring
        rw [hrearr, hshift, ← Finset.sum_add_distrib]
        calc
          (∑ k ∈ Finset.range (m + 1),
            (QAnalogue.qBinom q m k * a ^ k *
              (TauCeti.qPochhammer a q (m - k) * (a * q ^ (m - k))) +
              QAnalogue.qBinom q m k * a ^ k * TauCeti.qPochhammer a q (m + 1 - k)))
              = ∑ k ∈ Finset.range (m + 1),
                  QAnalogue.qBinom q m k * a ^ k * TauCeti.qPochhammer a q (m - k) := by
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                have hsub : m + 1 - k = (m - k) + 1 := by omega
                rw [hsub, TauCeti.qPochhammer_succ]
                ring
          _ = 1 := ihm
    rw [Finset.sum_range_succ' _ n] at hrec hqbin_sum
    simp only [Nat.sub_zero, QAnalogue.qBinom_zero_right, zero_mul, pow_zero, inv_one, one_pow,
      one_mul, mul_one] at hrec hqbin_sum
    have htail :
        (∑ k ∈ Finset.range n,
          QAnalogue.qBinom q n (k + 1) * a ^ (k + 1) * seqA q a 1 (n - (k + 1))) =
        ∑ k ∈ Finset.range n,
          QAnalogue.qBinom q n (k + 1) * a ^ (k + 1) * TauCeti.qPochhammer a q (n - (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [ih (n - (k + 1)) (by omega)]
    rw [htail] at hrec
    linear_combination hrec - hqbin_sum

/-- Specialization at $u = q$: $\mathrm{A}_{n,q}(a; q) = (a; q^{-1})_n$ for $q \ne 0$. -/
theorem seqA_self_param {q : K} (hq0 : q ≠ 0) (a : K) (n : ℕ) :
    seqA q a q n = TauCeti.qPochhammer a q⁻¹ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hrec := sum_seqA_rec q a q n
    have hqbin_sum : (∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * (q ^ (k * (n - k)))⁻¹ * a ^ k *
          TauCeti.qPochhammer a q⁻¹ (n - k)) = 1 := by
      clear ih hrec
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ' _ (m + 1)]
        have hstep :
            (∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q (m + 1) (k + 1) * (q ^ ((k + 1) * (m + 1 - (k + 1))))⁻¹ *
                a ^ (k + 1) * TauCeti.qPochhammer a q⁻¹ (m + 1 - (k + 1))) +
            QAnalogue.qBinom q (m + 1) 0 * (q ^ (0 * (m + 1 - 0)))⁻¹ * a ^ 0 *
              TauCeti.qPochhammer a q⁻¹ (m + 1 - 0) =
            (∑ k ∈ Finset.range (m + 1),
              (QAnalogue.qBinom q m k + q ^ (k + 1) * QAnalogue.qBinom q m (k + 1)) *
                (q ^ ((k + 1) * (m - k)))⁻¹ * a ^ (k + 1) *
                TauCeti.qPochhammer a q⁻¹ (m - k)) +
            TauCeti.qPochhammer a q⁻¹ (m + 1) := by
          simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, QAnalogue.qBinom_zero_right, zero_mul,
            pow_zero, inv_one, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [QAnalogue.qBinom_succ_succ, add_comm]
        rw [hstep]
        have hsplit :
            (∑ k ∈ Finset.range (m + 1),
              (QAnalogue.qBinom q m k + q ^ (k + 1) * QAnalogue.qBinom q m (k + 1)) *
                (q ^ ((k + 1) * (m - k)))⁻¹ * a ^ (k + 1) *
                TauCeti.qPochhammer a q⁻¹ (m - k)) =
            (∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q m (k + 1) * (q ^ ((k + 1) * (m - (k + 1))))⁻¹ * a ^ (k + 1) *
                TauCeti.qPochhammer a q⁻¹ (m - k)) +
            ∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q m k * (q ^ (k * (m - k)))⁻¹ * a ^ k *
                (TauCeti.qPochhammer a q⁻¹ (m - k) * (a * (q⁻¹) ^ (m - k))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          by_cases hkm : k < m
          · have hexp1 : (k + 1) * (m - k) = (k + 1) * (m - (k + 1)) + (k + 1) := by
              have hsub : m - k = (m - (k + 1)) + 1 := by omega
              rw [hsub]; ring
            have hexp2 : (k + 1) * (m - k) = k * (m - k) + (m - k) := by ring
            have h1 : q ^ (k + 1) * (q ^ ((k + 1) * (m - k)))⁻¹ =
                (q ^ ((k + 1) * (m - (k + 1))))⁻¹ := by
              rw [hexp1, pow_add q ((k + 1) * (m - (k + 1))) (k + 1), mul_inv]
              field_simp [pow_ne_zero (k + 1) hq0]
            have h2 : (q ^ ((k + 1) * (m - k)))⁻¹ =
                (q ^ (k * (m - k)))⁻¹ * (q⁻¹) ^ (m - k) := by
              rw [hexp2, pow_add q (k * (m - k)) (m - k), mul_inv, inv_pow]
            rw [add_mul, add_mul, add_mul, add_comm]
            congr 1
            · calc
                q ^ (k + 1) * QAnalogue.qBinom q m (k + 1) * (q ^ ((k + 1) * (m - k)))⁻¹ *
                    a ^ (k + 1) * TauCeti.qPochhammer a q⁻¹ (m - k)
                    = QAnalogue.qBinom q m (k + 1) *
                        (q ^ (k + 1) * (q ^ ((k + 1) * (m - k)))⁻¹) * a ^ (k + 1) *
                        TauCeti.qPochhammer a q⁻¹ (m - k) := by ring
                _ = QAnalogue.qBinom q m (k + 1) * (q ^ ((k + 1) * (m - (k + 1))))⁻¹ *
                      a ^ (k + 1) * TauCeti.qPochhammer a q⁻¹ (m - k) := by rw [h1]
            · rw [h2, pow_succ a k]
              ring
          · have hkeq : k = m := by
              have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              omega
            subst hkeq
            simp [pow_succ]
        rw [hsplit]
        have hshift :
            (∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q m (k + 1) * (q ^ ((k + 1) * (m - (k + 1))))⁻¹ * a ^ (k + 1) *
                TauCeti.qPochhammer a q⁻¹ (m - k)) +
            TauCeti.qPochhammer a q⁻¹ (m + 1) =
            ∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q m k * (q ^ (k * (m - k)))⁻¹ * a ^ k *
                TauCeti.qPochhammer a q⁻¹ (m + 1 - k) := by
          conv_rhs => rw [Finset.sum_range_succ' _ m]
          rw [Finset.sum_range_succ (fun k ↦
            QAnalogue.qBinom q m (k + 1) * (q ^ ((k + 1) * (m - (k + 1))))⁻¹ * a ^ (k + 1) *
              TauCeti.qPochhammer a q⁻¹ (m - k)) m]
          simp only [Nat.sub_zero, QAnalogue.qBinom_zero_right, zero_mul, pow_zero, inv_one,
            one_mul, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self m), add_zero, add_left_inj]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Nat.succ_sub_succ_eq_sub]
        have hrearr :
            (∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q m (k + 1) * (q ^ ((k + 1) * (m - (k + 1))))⁻¹ * a ^ (k + 1) *
                TauCeti.qPochhammer a q⁻¹ (m - k)) +
            (∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q m k * (q ^ (k * (m - k)))⁻¹ * a ^ k *
                (TauCeti.qPochhammer a q⁻¹ (m - k) * (a * (q⁻¹) ^ (m - k)))) +
            TauCeti.qPochhammer a q⁻¹ (m + 1) =
            (∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q m k * (q ^ (k * (m - k)))⁻¹ * a ^ k *
                (TauCeti.qPochhammer a q⁻¹ (m - k) * (a * (q⁻¹) ^ (m - k)))) +
            ((∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q m (k + 1) * (q ^ ((k + 1) * (m - (k + 1))))⁻¹ * a ^ (k + 1) *
                TauCeti.qPochhammer a q⁻¹ (m - k)) +
              TauCeti.qPochhammer a q⁻¹ (m + 1)) := by ring
        rw [hrearr, hshift, ← Finset.sum_add_distrib]
        calc
          (∑ k ∈ Finset.range (m + 1),
            (QAnalogue.qBinom q m k * (q ^ (k * (m - k)))⁻¹ * a ^ k *
              (TauCeti.qPochhammer a q⁻¹ (m - k) * (a * (q⁻¹) ^ (m - k))) +
              QAnalogue.qBinom q m k * (q ^ (k * (m - k)))⁻¹ * a ^ k *
                TauCeti.qPochhammer a q⁻¹ (m + 1 - k)))
              = ∑ k ∈ Finset.range (m + 1),
                  QAnalogue.qBinom q m k * (q ^ (k * (m - k)))⁻¹ * a ^ k *
                    TauCeti.qPochhammer a q⁻¹ (m - k) := by
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                have hsub : m + 1 - k = (m - k) + 1 := by omega
                rw [hsub, TauCeti.qPochhammer_succ]
                ring
          _ = 1 := ihm
    rw [Finset.sum_range_succ' _ n] at hrec hqbin_sum
    simp only [Nat.sub_zero, QAnalogue.qBinom_zero_right, zero_mul, pow_zero, inv_one, one_mul,
      mul_one] at hrec hqbin_sum
    have htail :
        (∑ k ∈ Finset.range n,
          QAnalogue.qBinom q n (k + 1) * (q ^ ((k + 1) * (n - (k + 1))))⁻¹ * a ^ (k + 1) *
            seqA q a q (n - (k + 1))) =
        ∑ k ∈ Finset.range n,
          QAnalogue.qBinom q n (k + 1) * (q ^ ((k + 1) * (n - (k + 1))))⁻¹ * a ^ (k + 1) *
            TauCeti.qPochhammer a q⁻¹ (n - (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [ih (n - (k + 1)) (by omega)]
    rw [htail] at hrec
    linear_combination hrec - hqbin_sum

end SeqA

end Papers.arxiv_2505_22500
