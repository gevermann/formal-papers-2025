module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Tauraso, "A q-analogue of the Koecher-Leshchiner generating function of odd zeta values",
arXiv:2511.18034 (2025-11-22), https://arxiv.org/abs/2511.18034. Original paper copyright (c) 2025
Roberto Tauraso, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2511_18034.QMultipleHarmonic

import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Finite $q$-Markov--Ap\'ery and $q$-Koecher--Leshchiner Identities

Formalization of Section 2 of Roberto Tauraso's preprint
*A $q$-analogue of the Koecher-Leshchiner generating function of odd zeta values*
(`qKLgf.tex`, `arXiv:2511.18034`), proving the finite
$q$-Markov--Ap\'ery identity over an arbitrary field `K` via double telescoping and deducing the
finite $q$-Koecher--Leshchiner generating function identity by coefficient extraction in formal
power series `PowerSeries K`.

## Main declarations

- `Papers.arxiv_2511_18034.qHarmonicTwo_weighted_rec`: weighted recurrence step for
  $H_{q,k}(\{2\}^s)$.
- `Papers.arxiv_2511_18034.qHarmonicTwo_inner_telescope_step`,
  `Papers.arxiv_2511_18034.qHarmonicTwo_inner_sum_eq`: inner $k$-telescoping step and sum over
  $1 \le k \le n - 1$.
- `Papers.arxiv_2511_18034.qHarmonicTwo_rescaled_sum_eq`: rescaled $s$-sum over
  $0 \le s \le r - 1$.
- `Papers.arxiv_2511_18034.outer_qInt_prod_telescope`: outer $n$-telescoping sum after
  interchanging summation.
- `Papers.arxiv_2511_18034.finite_qMarkovApery_of_pos`: positive-index ($r \ge 1$) finite
  identity.
- `Papers.arxiv_2511_18034.finite_qMarkovApery`: main finite $q$-Markov--Ap\'ery identity for
  all $r, N \in \mathbb{N}$ and all $q \in K$.
- `Papers.arxiv_2511_18034.finite_qKoecherLeshchiner`: finite $q$-Koecher--Leshchiner generating
  function identity for all $N \in \mathbb{N}$ and all $q, x \in K$.
- `Papers.arxiv_2511_18034.finite_qMarkovApery_half_zero_two`,
  `Papers.arxiv_2511_18034.finite_qKoecherLeshchiner_half_third_one`: concrete rational
  evaluation checks.

## Source correspondence

- `qKLgf.tex`, Section 2:
  - lines 149–158: `Papers.arxiv_2511_18034.qHarmonicTwo_weighted_rec`,
    `Papers.arxiv_2511_18034.qHarmonicTwo_inner_telescope_step`;
  - lines 159–169: `Papers.arxiv_2511_18034.qHarmonicTwo_inner_sum_eq`;
  - lines 170–207: `Papers.arxiv_2511_18034.qHarmonicTwo_rescaled_sum_eq`;
  - lines 208–234: `Papers.arxiv_2511_18034.outer_qInt_prod_telescope`;
  - lines 235–244: `Papers.arxiv_2511_18034.finite_qMarkovApery_of_pos`;
  - lines 134–143: `Papers.arxiv_2511_18034.finite_qMarkovApery`;
  - lines 106–111 (finite $N$ form): `Papers.arxiv_2511_18034.finite_qKoecherLeshchiner`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_18034

open Finset QAnalogue

section Helpers

private lemma neg_one_pow_add_two_mul {R : Type*} [Ring R] (a b : ℕ) :
    (-1 : R) ^ (a + 2 * b) = (-1 : R) ^ a := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma neg_one_pow_sub_one_add {R : Type*} [Ring R] {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    (-1 : R) ^ (k - 1 + r) = -(-1 : R) ^ (k + r) := by
  rw [show k + r = (k - 1 + r) + 1 by omega, pow_succ, mul_neg, mul_one, neg_neg]

private lemma choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma two_mul_choose_two_z (m : ℕ) :
    (2 : ℤ) * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with | zero => simp | succ m ih => rw [choose_two_succ]; push_cast; linarith

private lemma choose_two_le_mul {k n : ℕ} (hkn : k ≤ n) : k.choose 2 ≤ n * k := by
  have := two_mul_choose_two_z k; zify; nlinarith

private lemma choose_two_le_mul_succ (k : ℕ) : k.choose 2 ≤ k * (k + 1) := by
  have := choose_two_le_mul (le_refl k); nlinarith

private lemma choose_two_sub_eq_add {n k : ℕ} (hkn : k ≤ n) :
    (n - k + 1).choose 2 + n * k = n.choose 2 + n + k.choose 2 := by
  have h1 := two_mul_choose_two_z (n - k + 1); have h2 := two_mul_choose_two_z n
  have h3 := two_mul_choose_two_z k; zify [hkn] at h1 ⊢; linarith

private lemma mul_succ_sub_choose_two (k : ℕ) :
    k * (k + 1) - k.choose 2 = (k + 1).choose 2 + k := by
  have h1 := two_mul_choose_two_z k; have h2 := two_mul_choose_two_z (k + 1)
  push_cast at h2; zify [choose_two_le_mul_succ k] at ⊢; linarith

private lemma qFactorial_ne_zero {K : Type*} [Field K] {q : K} {M m : ℕ} (hm : m ≤ M)
    (hqInt : ∀ j ∈ Icc 1 M, qInt q j ≠ 0) : qFactorial q m ≠ 0 := by
  rw [qFactorial_eq_prod_Icc, prod_ne_zero_iff]
  exact fun j hj ↦ hqInt j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hm⟩)

private lemma qBinom_ne_zero {K : Type*} [Field K] {q : K} {M n k : ℕ} (hkn : k ≤ n)
    (hn : n ≤ M) (hqInt : ∀ j ∈ Icc 1 M, qInt q j ≠ 0) : qBinom q n k ≠ 0 := by
  intro h0; have hfac := qBinom_mul_qFactorial q hkn; rw [h0, zero_mul] at hfac
  exact qFactorial_ne_zero hn hqInt hfac.symm

private lemma prod_Icc_qInt_ne_zero {K : Type*} [Field K] {q : K} {a b M : ℕ} (ha : 1 ≤ a)
    (hb : b ≤ M) (hqInt : ∀ j ∈ Icc 1 M, qInt q j ≠ 0) : (∏ j ∈ Icc a b, qInt q j) ≠ 0 :=
  prod_ne_zero_iff.mpr fun j hj ↦
    hqInt j (mem_Icc.mpr ⟨ha.trans (mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hb⟩)

private lemma prod_Icc_split_ends {K : Type*} [CommMonoid K] (f : ℕ → K) {a b : ℕ}
    (hab : a < b) : ∏ j ∈ Icc a b, f j = f a * (∏ j ∈ Icc (a + 1) (b - 1), f j) * f b := by
  rw [show Icc a b = insert b (Icc a (b - 1)) by ext j; simp only [mem_Icc, mem_insert]; omega,
    prod_insert (by simp only [mem_Icc]; omega), show Icc a (b - 1) = insert a (Icc (a + 1) (b - 1))
      by ext j; simp only [mem_Icc, mem_insert]; omega,
    prod_insert (by simp only [mem_Icc]; omega)]; ac_rfl

private lemma sum_Icc_one_succ {K : Type*} [AddCommMonoid K] (f : ℕ → K) (r : ℕ) :
    ∑ j ∈ Icc 1 (r + 1), f j = f 1 + ∑ j ∈ Icc 1 r, f (j + 1) := by
  induction r with | zero => simp | succ r ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega), add_assoc]

private lemma sum_Icc_sum_Icc_sub_one_swap {K : Type*} [AddCommMonoid K] (f : ℕ → ℕ → K)
    (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 (n - 1), f n k =
      ∑ k ∈ Icc 1 (N - 1), ∑ n ∈ Icc (k + 1) N, f n k := by
  induction N with
  | zero => simp
  | succ N ih =>
    cases N with | zero => simp | succ N =>
      have hN : 1 ≤ N + 1 := Nat.succ_pos N
      rw [sum_Icc_succ_top (by omega : 1 ≤ N + 2), Nat.add_sub_cancel, ih, Nat.add_sub_cancel,
        sum_Icc_succ_top hN (f := fun k ↦ ∑ n ∈ Icc (k + 1) (N + 2), f n k),
        show ∑ n ∈ Icc (N + 1 + 1) (N + 2), f n (N + 1) = f (N + 2) (N + 1) by
          rw [show N + 1 + 1 = N + 2 from rfl, Icc_self, sum_singleton],
        sum_Icc_succ_top hN (f := f (N + 2)),
        show ∑ k ∈ Icc 1 N, ∑ n ∈ Icc (k + 1) (N + 2), f n k = ∑ k ∈ Icc 1 N,
            ((∑ n ∈ Icc (k + 1) (N + 1), f n k) + f (N + 2) k) from sum_congr rfl fun k hk ↦ by
          have := (mem_Icc.mp hk).2; rw [sum_Icc_succ_top (by omega : k + 1 ≤ N + 2)],
        sum_add_distrib]; abel

private lemma inner_n_telescope {K : Type*} [Field K] (q : K) {k N : ℕ}
    (hk : 1 ≤ k) (hkN : k + 1 ≤ N) (hqInt : ∀ j ∈ Icc 1 (2 * N), qInt q j ≠ 0) :
    ∑ n ∈ Icc (k + 1) N, (1 + q ^ n) * q ^ (n * k) / ∏ j ∈ Icc (n - k) (n + k), qInt q j =
      (q ^ ((k + 1) * k) / qFactorial q (2 * k) -
          q ^ ((N + 1) * k) / ∏ j ∈ Icc (N - k + 1) (N + k), qInt q j) / qInt q k := by
  let g : ℕ → K := fun n ↦ q ^ (n * k) / ∏ j ∈ Icc (n - k) (n + k - 1), qInt q j
  have hqk := hqInt k (mem_Icc.mpr ⟨hk, by omega⟩)
  have hstep : ∀ n ∈ Icc (k + 1) N,
      (1 + q ^ n) * q ^ (n * k) / ∏ j ∈ Icc (n - k) (n + k), qInt q j =
        (g n - g (n + 1)) / qInt q k := fun n hn ↦ by
    have hkn1 := (mem_Icc.mp hn).1; have hnN := (mem_Icc.mp hn).2
    have htop : ∏ j ∈ Icc (n - k) (n + k), qInt q j =
        (∏ j ∈ Icc (n - k) (n + k - 1), qInt q j) * qInt q (n + k) := by
      conv_lhs => rw [show n + k = (n + k - 1) + 1 by omega, prod_Icc_succ_top (by omega)]
      rw [show n + k - 1 + 1 = n + k by omega]
    have hbot : ∏ j ∈ Icc (n - k) (n + k), qInt q j =
        qInt q (n - k) * ∏ j ∈ Icc (n + 1 - k) (n + 1 + k - 1), qInt q j := by
      rw [show Icc (n - k) (n + k) = insert (n - k) (Icc (n + 1 - k) (n + 1 + k - 1)) by
        ext j; simp only [mem_Icc, mem_insert]; omega, prod_insert (by simp only [mem_Icc]; omega)]
    have hp1 := prod_Icc_qInt_ne_zero (by omega : 1 ≤ n - k) (by omega : n + k - 1 ≤ 2 * N) hqInt
    have hp2 := prod_Icc_qInt_ne_zero (by omega : 1 ≤ n + 1 - k)
      (by omega : n + 1 + k - 1 ≤ 2 * N) hqInt
    have hprod_ne := prod_Icc_qInt_ne_zero (by omega : 1 ≤ n - k) (by omega : n + k ≤ 2 * N) hqInt
    dsimp only [g]; field_simp [hqk, hprod_ne, hp1, hp2]
    calc _ = ((1 + q ^ n) * q ^ (n * k) * qInt q k) * (∏ j ∈ Icc (n - k) (n + k - 1), qInt q j) *
          (∏ j ∈ Icc (n + 1 - k) (n + 1 + k - 1), qInt q j) := by ring
      _ = q ^ (n * k) * ((∏ j ∈ Icc (n - k) (n + k - 1), qInt q j) * qInt q (n + k)) *
            (∏ j ∈ Icc (n + 1 - k) (n + 1 + k - 1), qInt q j) -
          q ^ ((n + 1) * k) * (qInt q (n - k) * ∏ j ∈ Icc (n + 1 - k) (n + 1 + k - 1), qInt q j) *
            (∏ j ∈ Icc (n - k) (n + k - 1), qInt q j) := by
          rw [one_add_pow_mul_qInt_eq_sub q (by omega : k ≤ n)]; ring
      _ = _ := by rw [← htop, ← hbot]; ring
  rw [sum_congr rfl hstep]; simp_rw [div_eq_mul_inv]
  rw [← sum_mul, show ∑ n ∈ Icc (k + 1) N, (g n - g (n + 1)) = g (k + 1) - g (N + 1) by
    rw [show Icc (k + 1) N = Ico (k + 1) (N + 1) by ext n; simp only [mem_Icc, mem_Ico]; omega,
      sum_Ico_eq_sum_range, show N + 1 - (k + 1) = N - k by omega,
      show ∑ i ∈ range (N - k), (g (k + 1 + i) - g (k + 1 + i + 1)) =
          ∑ i ∈ range (N - k), (g (k + 1 + i) - g (k + 1 + (i + 1))) from
        sum_congr rfl fun i _ ↦ by rw [show k + 1 + i + 1 = k + 1 + (i + 1) by omega],
      sum_range_sub' (fun i ↦ g (k + 1 + i)) (N - k), add_zero,
      show k + 1 + (N - k) = N + 1 by omega]]
  dsimp only [g]
  rw [show k + 1 - k = 1 by omega, show k + 1 + k - 1 = 2 * k by omega,
    show N + 1 - k = N - k + 1 by omega, show N + 1 + k - 1 = N + k by omega,
    qFactorial_eq_prod_Icc]; simp only [div_eq_mul_inv]

private lemma rescaled_rhs_step {K : Type*} [Field K] (q : K) (n r k s : ℕ)
    (hq : q ≠ 0) (hk1 : 1 ≤ k) (hkn : k < n) (hsr : s < r)
    (hqInt : ∀ j ∈ Icc 1 (2 * n), qInt q j ≠ 0) :
    let trhs : ℕ → ℕ → K := fun k s ↦ if s = 0 then 0
      else (-1 : K) ^ (s - 1) * q ^ ((r - s + 1) * n) / qInt q n ^ (2 * (r - s)) *
        qHarmonicTwo q (k - 1) (s - 1)
    (-1 : K) ^ s * q ^ (n.choose 2 + (r - s) * n) * (1 + q ^ n) / qInt q n ^ (2 * r - 2 * s) *
        (((-1 : K) ^ k * qFactorial q (k - 1) ^ 2) /
            (q ^ (n - k + 1).choose 2 * ∏ j ∈ Icc (n - k) (n + k), qInt q j) *
          (qInt q n ^ 2 * qHarmonicTwo q (k - 1) s +
            q ^ n * (if s = 0 then 0 else qHarmonicTwo q (k - 1) (s - 1)))) =
      q ^ n.choose 2 * (1 + q ^ n) * ((-1 : K) ^ k * qFactorial q (k - 1) ^ 2 /
          (q ^ (n - k + 1).choose 2 * ∏ j ∈ Icc (n - k) (n + k), qInt q j)) *
        (trhs k (s + 1) - trhs k s) := by
  intro trhs
  have hqn := hqInt n (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hprod_ne := prod_Icc_qInt_ne_zero (by omega : 1 ≤ n - k) (by omega : n + k ≤ 2 * n) hqInt
  have hqch_ne : q ^ (n - k + 1).choose 2 ≠ 0 := pow_ne_zero _ hq
  have hq_exp := pow_add q (n.choose 2) ((r - s) * n)
  have hqn_split : qInt q n ^ (2 * r - 2 * s) = qInt q n ^ (2 * (r - s - 1)) * qInt q n ^ 2 := by
    rw [← pow_add, show 2 * (r - s - 1) + 2 = 2 * r - 2 * s by omega]
  cases s with
  | zero =>
    rw [show trhs k 0 = 0 from ite_eq_left rfl, show trhs k 1 =
        q ^ (r * n) / qInt q n ^ (2 * (r - 1)) * qHarmonicTwo q (k - 1) 0 by
      dsimp only [trhs]; rw [ite_eq_right one_ne_zero, Nat.sub_self, pow_zero, one_mul,
        show r - 1 + 1 = r by omega], hqn_split, hq_exp]
    simp only [Nat.sub_zero, pow_zero, one_mul, ↓reduceIte, mul_zero, add_zero, sub_zero]
    field_simp [hqn, hprod_ne, hqch_ne]
  | succ s' =>
    have hpow_rs : q ^ ((r - (s' + 1)) * n) * q ^ n = q ^ ((r - s') * n) := by
      rw [← pow_add]; congr 1; have := Nat.sub_add_cancel (by omega : 1 ≤ r - s')
      nlinarith [show r - (s' + 1) = r - s' - 1 by omega]
    have hqn_s : qInt q n ^ (2 * (r - (s' + 1))) =
        qInt q n ^ (2 * (r - (s' + 1) - 1)) * qInt q n ^ 2 := by
      rw [← pow_add, show 2 * (r - (s' + 1) - 1) + 2 = 2 * (r - (s' + 1)) by omega]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [show trhs k (s' + 2) = (-1 : K) ^ (s' + 1) * q ^ ((r - (s' + 1)) * n) /
          qInt q n ^ (2 * (r - (s' + 1) - 1)) * qHarmonicTwo q (k - 1) (s' + 1) by
        dsimp only [trhs]; rw [ite_eq_right (Nat.succ_ne_zero _), show s' + 2 - 1 = s' + 1 by omega,
          show r - (s' + 2) + 1 = r - (s' + 1) by omega,
          show r - (s' + 2) = r - (s' + 1) - 1 by omega],
      show trhs k (s' + 1) = (-1 : K) ^ s' * q ^ ((r - s') * n) / qInt q n ^ (2 * (r - (s' + 1))) *
          qHarmonicTwo q (k - 1) s' by
        dsimp only [trhs]; rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
          show r - (s' + 1) + 1 = r - s' by omega], hqn_split, hqn_s, hq_exp]
    field_simp [hqn, hprod_ne, hqch_ne]; rw [← hpow_rs, pow_succ (-1 : K) s']; ring

private lemma outer_telescope_k_term {K : Type*} [Field K] (q : K) {r N k : ℕ}
    (hq : q ≠ 0) (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hkN : k + 1 ≤ N)
    (hqInt : ∀ j ∈ Icc 1 (2 * N), qInt q j ≠ 0) :
    (-1 : K) ^ (r - 1) * ∑ n ∈ Icc (k + 1) N, (1 + q ^ n) *
          ((-1 : K) ^ k * q ^ (n * k) * qFactorial q (k - 1) ^ 2 /
              (q ^ k.choose 2 * ∏ j ∈ Icc (n - k) (n + k), qInt q j) *
            qHarmonicTwo q (k - 1) (r - 1)) =
      (-1 : K) ^ (k - 1 + r) * q ^ ((k + 1).choose 2 + k) /
          (qInt q k ^ 3 * qBinom q (2 * k) k) * qHarmonicTwo q (k - 1) (r - 1) -
        (-1 : K) ^ (k - 1 + r) * q ^ (N * k + k - k.choose 2) /
          (qInt q k ^ 3 * qBinom q N k * qBinom q (N + k) k) * qHarmonicTwo q (k - 1) (r - 1) := by
  trans ((-1 : K) ^ (k - 1 + r) * qFactorial q (k - 1) ^ 2 / q ^ k.choose 2 *
      qHarmonicTwo q (k - 1) (r - 1)) *
      ∑ n ∈ Icc (k + 1) N, (1 + q ^ n) * q ^ (n * k) / ∏ j ∈ Icc (n - k) (n + k), qInt q j
  · rw [mul_sum, mul_sum]; refine sum_congr rfl fun n _ ↦ ?_
    rw [show (-1 : K) ^ (k - 1 + r) = (-1 : K) ^ (r - 1) * (-1 : K) ^ k by
      rw [← pow_add, show r - 1 + k = k - 1 + r by omega]]; ring
  rw [inner_n_telescope q hk1 hkN hqInt]
  have hqk := hqInt k (mem_Icc.mpr ⟨hk1, by omega⟩)
  have hfac_rel : qFactorial q (k - 1) * qInt q k = qFactorial q k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk1, qFactorial_succ, Nat.sub_add_cancel hk1]
  have hexp1 : q ^ ((k + 1) * k) / q ^ k.choose 2 = q ^ ((k + 1).choose 2 + k) := by
    have := choose_two_le_mul_succ k
    rw [mul_comm (k + 1) k, show k * (k + 1) = (k * (k + 1) - k.choose 2) + k.choose 2 by omega,
      mul_succ_sub_choose_two k, pow_add]; field_simp [pow_ne_zero (k.choose 2) hq]
  have hexp2 : q ^ ((N + 1) * k) / q ^ k.choose 2 = q ^ (N * k + k - k.choose 2) := by
    have h1 := (choose_two_le_mul (by omega : k ≤ N)).trans (Nat.le_add_right _ k)
    rw [show (N + 1) * k = (N * k + k - k.choose 2) + k.choose 2 by
        rw [add_mul, one_mul, Nat.sub_add_cancel h1], pow_add]
    field_simp [pow_ne_zero (k.choose 2) hq]
  have hterm1 : qFactorial q (k - 1) ^ 2 / (qFactorial q (2 * k) * qInt q k) =
      1 / (qInt q k ^ 3 * qBinom q (2 * k) k) := by
    field_simp [hqk, qFactorial_ne_zero (by omega : 2 * k ≤ 2 * N) hqInt,
      qBinom_ne_zero (by omega : k ≤ 2 * k) (by omega : 2 * k ≤ 2 * N) hqInt]
    rw [← qBinom_two_mul_self_mul_qFactorial_sq q k, ← hfac_rel]; ring
  have hterm2 : qFactorial q (k - 1) ^ 2 /
        ((∏ j ∈ Icc (N - k + 1) (N + k), qInt q j) * qInt q k) =
      1 / (qInt q k ^ 3 * qBinom q N k * qBinom q (N + k) k) := by
    have hprod_eq := (qBinom_mul_qBinom_add_mul_qFactorial_sq q (by omega : k ≤ N)
      (qFactorial_ne_zero (by omega : N ≤ 2 * N) hqInt)).symm
    field_simp [hqk, prod_Icc_qInt_ne_zero (by omega : 1 ≤ N - k + 1) (by omega : N + k ≤ 2 * N)
      hqInt, qBinom_ne_zero (by omega : k ≤ N) (by omega : N ≤ 2 * N) hqInt,
      qBinom_ne_zero (by omega : k ≤ N + k) (by omega : N + k ≤ 2 * N) hqInt]
    rw [hprod_eq, ← hfac_rel]; ring
  calc _ = (-1 : K) ^ (k - 1 + r) * qHarmonicTwo q (k - 1) (r - 1) *
        ((q ^ ((k + 1) * k) / q ^ k.choose 2) * (qFactorial q (k - 1) ^ 2 /
            (qFactorial q (2 * k) * qInt q k)) - (q ^ ((N + 1) * k) / q ^ k.choose 2) *
          (qFactorial q (k - 1) ^ 2 / ((∏ j ∈ Icc (N - k + 1) (N + k), qInt q j) * qInt q k))) :=
      by ring
    _ = _ := by rw [hexp1, hexp2, hterm1, hterm2]; ring

end Helpers

section Telescoping

variable {K : Type*} [Field K]

/-- Weighted recurrence step for `Papers.arxiv_2511_18034.qHarmonicTwo` when $s = 0$:
$q^{n - k} H_{q, k}(\{2\}^0) + \frac{[n + k]_q [n - k]_q}{[k]_q^2} H_{q, k - 1}(\{2\}^0) =
\frac{[n]_q^2}{[k]_q^2} H_{q, k - 1}(\{2\}^0)$. -/
theorem qHarmonicTwo_weighted_rec_zero (q : K) {n k : ℕ} (hkn : k ≤ n) (hqk : qInt q k ≠ 0) :
    q ^ (n - k) * qHarmonicTwo q k 0 +
        qInt q (n + k) * qInt q (n - k) / qInt q k ^ 2 * qHarmonicTwo q (k - 1) 0 =
      qInt q n ^ 2 / qInt q k ^ 2 * qHarmonicTwo q (k - 1) 0 := by
  simp only [qHarmonicTwo_zero_right, mul_one]; field_simp [hqk]; exact qInt_sq_sub_mul_qInt q hkn

/-- Weighted recurrence step for `Papers.arxiv_2511_18034.qHarmonicTwo` at positive depth
$s + 1$:
$q^{n - k} H_{q, k}(\{2\}^{s + 1}) + \frac{[n + k]_q [n - k]_q}{[k]_q^2} H_{q, k - 1}(\{2\}^{s + 1})
= \frac{[n]_q^2}{[k]_q^2} H_{q, k - 1}(\{2\}^{s + 1}) +
\frac{q^n}{[k]_q^2} H_{q, k - 1}(\{2\}^s)$. -/
theorem qHarmonicTwo_weighted_rec_succ (q : K) {n k : ℕ} (s : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hqk : qInt q k ≠ 0) :
    q ^ (n - k) * qHarmonicTwo q k (s + 1) +
        qInt q (n + k) * qInt q (n - k) / qInt q k ^ 2 * qHarmonicTwo q (k - 1) (s + 1) =
      qInt q n ^ 2 / qInt q k ^ 2 * qHarmonicTwo q (k - 1) (s + 1) +
        q ^ n / qInt q k ^ 2 * qHarmonicTwo q (k - 1) s := by
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩; subst hk'
  rw [Nat.add_sub_cancel, qHarmonicTwo_succ_succ_eq_add q k' s, mul_add]; field_simp [hqk]
  calc _ = (q ^ (n - (k' + 1)) * qInt q (k' + 1) ^ 2 +
          qInt q (n + (k' + 1)) * qInt q (n - (k' + 1))) * qHarmonicTwo q k' (s + 1) +
        (q ^ (n - (k' + 1)) * q ^ (k' + 1)) * qHarmonicTwo q k' s := by ring
    _ = _ := by rw [qInt_sq_sub_mul_qInt q hkn, ← pow_add, Nat.sub_add_cancel hkn]; ring

/-- Unified weighted recurrence step for `Papers.arxiv_2511_18034.qHarmonicTwo` for all depths
$s \in \mathbb{N}$ and $1 \le k \le n$. -/
theorem qHarmonicTwo_weighted_rec (q : K) {n k : ℕ} (s : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hqk : qInt q k ≠ 0) :
    q ^ (n - k) * qHarmonicTwo q k s +
        qInt q (n + k) * qInt q (n - k) / qInt q k ^ 2 * qHarmonicTwo q (k - 1) s =
      qInt q n ^ 2 / qInt q k ^ 2 * qHarmonicTwo q (k - 1) s +
        q ^ n / qInt q k ^ 2 * (if s = 0 then 0 else qHarmonicTwo q (k - 1) (s - 1)) := by
  cases s with
  | zero => simpa using qHarmonicTwo_weighted_rec_zero q hkn hqk
  | succ s => simpa using qHarmonicTwo_weighted_rec_succ q s hk hkn hqk

/-- Inner $k$-telescoping step for $1 \le k < n$ and $q \ne 0$. -/
theorem qHarmonicTwo_inner_telescope_step (q : K) {n k : ℕ} (s : ℕ)
    (hq : q ≠ 0) (hk : 1 ≤ k) (hkn : k < n) (hqk : qInt q k ≠ 0)
    (hqIcc : ∀ j ∈ Icc (n - k) (n + k), qInt q j ≠ 0) :
    ((-1 : K) ^ k * qFactorial q k ^ 2) /
          (q ^ (n - k).choose 2 * ∏ j ∈ Icc (n - k) (n + k), qInt q j) * qHarmonicTwo q k s -
      ((-1 : K) ^ (k - 1) * qFactorial q (k - 1) ^ 2) /
          (q ^ (n - (k - 1)).choose 2 * ∏ j ∈ Icc (n - (k - 1)) (n + (k - 1)), qInt q j) *
        qHarmonicTwo q (k - 1) s =
    ((-1 : K) ^ k * qFactorial q (k - 1) ^ 2) /
        (q ^ (n - k + 1).choose 2 * ∏ j ∈ Icc (n - k) (n + k), qInt q j) *
      (qInt q n ^ 2 * qHarmonicTwo q (k - 1) s +
        q ^ n * (if s = 0 then 0 else qHarmonicTwo q (k - 1) (s - 1))) := by
  have hrec := qHarmonicTwo_weighted_rec q s hk hkn.le hqk
  have hprod_split : ∏ j ∈ Icc (n - k) (n + k), qInt q j =
      qInt q (n - k) * (∏ j ∈ Icc (n - k + 1) (n + (k - 1)), qInt q j) * qInt q (n + k) := by
    have hs := prod_Icc_split_ends (qInt q) (by omega : n - k < n + k)
    rwa [show n + k - 1 = n + (k - 1) by omega] at hs
  have hprod_inner_ne : (∏ j ∈ Icc (n - k + 1) (n + (k - 1)), qInt q j) ≠ 0 := fun h0 ↦
    prod_ne_zero_iff.mpr hqIcc (by rw [hprod_split, h0, mul_zero, zero_mul])
  have hfac : qFactorial q k = qFactorial q (k - 1) * qInt q k := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, qFactorial_succ, Nat.sub_add_cancel hk]
  have hsign : (-1 : K) ^ k = -(-1 : K) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    ring
  have hmult := congrArg (fun t ↦ ((-1 : K) ^ k * qFactorial q k ^ 2) /
    (q ^ (n - k + 1).choose 2 * ∏ j ∈ Icc (n - k) (n + k), qInt q j) * t) hrec
  rw [show n - (k - 1) = n - k + 1 by omega, hprod_split, hfac, hsign, choose_two_succ, pow_add]
  rw [hprod_split, hfac, hsign, choose_two_succ, pow_add] at hmult
  field_simp [hq, hqk, pow_ne_zero ((n - k).choose 2) hq,
    pow_ne_zero ((n - k + 1).choose 2) hq, hqIcc (n - k) (mem_Icc.mpr ⟨le_rfl, by omega⟩),
    hqIcc (n + k) (mem_Icc.mpr ⟨by omega, le_rfl⟩), hprod_inner_ne] at hmult ⊢
  calc _ = -(qFactorial q (k - 1) ^ 2 * (qInt q k ^ 2 * q ^ (n - k) * qHarmonicTwo q k s +
          qInt q (n - k) * qInt q (n + k) * qHarmonicTwo q (k - 1) s)) := by ring
    _ = _ := hmult

/-- Inner $k$-sum over $1 \le k \le n - 1$ for $n \ge 1$ and $q \ne 0$. -/
theorem qHarmonicTwo_inner_sum_eq (q : K) (n s : ℕ) (hq : q ≠ 0) (hn : 1 ≤ n)
    (hqInt : ∀ j ∈ Icc 1 (2 * n), qInt q j ≠ 0) :
    (-1 : K) ^ (n - 1) * (1 + q ^ n) / (qInt q n * qBinom q (2 * n) n) *
          qHarmonicTwo q (n - 1) s -
        1 / (q ^ n.choose 2 * qInt q n) * qHarmonicTwo q 0 s =
      ∑ k ∈ Icc 1 (n - 1),
        ((-1 : K) ^ k * qFactorial q (k - 1) ^ 2) /
            (q ^ (n - k + 1).choose 2 * ∏ j ∈ Icc (n - k) (n + k), qInt q j) *
          (qInt q n ^ 2 * qHarmonicTwo q (k - 1) s +
            q ^ n * (if s = 0 then 0 else qHarmonicTwo q (k - 1) (s - 1))) := by
  let f : ℕ → K := fun k ↦ ((-1 : K) ^ k * qFactorial q k ^ 2) /
      (q ^ (n - k).choose 2 * ∏ j ∈ Icc (n - k) (n + k), qInt q j) * qHarmonicTwo q k s
  have htel : ∑ k ∈ Icc 1 (n - 1), (f k - f (k - 1)) = f (n - 1) - f 0 := by
    rw [show Icc 1 (n - 1) = Ico 1 n by ext k; simp only [mem_Icc, mem_Ico]; omega,
      sum_Ico_eq_sum_range, show ∑ x ∈ range (n - 1), (f (1 + x) - f (1 + x - 1)) =
        ∑ x ∈ range (n - 1), (f (x + 1) - f x) from
      sum_congr rfl fun x _ ↦ by rw [add_comm 1 x, Nat.add_sub_cancel], sum_range_sub f (n - 1)]
  have hf0 : f 0 = 1 / (q ^ n.choose 2 * qInt q n) * qHarmonicTwo q 0 s := by
    dsimp only [f]; simp [Icc_self]
  have hfn : f (n - 1) = (-1 : K) ^ (n - 1) * (1 + q ^ n) / (qInt q n * qBinom q (2 * n) n) *
      qHarmonicTwo q (n - 1) s := by
    have hqn := hqInt n (mem_Icc.mpr ⟨hn, by omega⟩)
    have hkey : qFactorial q (n - 1) ^ 2 * qInt q n * qBinom q (2 * n) n =
        qFactorial q (2 * n - 1) * (1 + q ^ n) := by
      apply mul_right_cancel₀ hqn
      calc _ = qBinom q (2 * n) n * (qFactorial q (n - 1) * qInt q n) ^ 2 := by ring
        _ = qFactorial q (2 * n) := by
          rw [show qFactorial q (n - 1) * qInt q n = qFactorial q n by
            conv_rhs => rw [← Nat.sub_add_cancel hn, qFactorial_succ, Nat.sub_add_cancel hn],
            qBinom_two_mul_self_mul_qFactorial_sq]
        _ = _ := by
          conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, qFactorial_succ,
            show 2 * n - 1 + 1 = 2 * n by omega, qInt_two_mul]
          ring
    dsimp only [f]
    rw [show Icc (n - (n - 1)) (n + (n - 1)) = Icc 1 (2 * n - 1) by congr 1 <;> omega,
      show (n - (n - 1)).choose 2 = 0 by rw [show n - (n - 1) = 1 by omega]; rfl,
      pow_zero, one_mul, ← qFactorial_eq_prod_Icc]
    field_simp [hqn, qBinom_ne_zero (by omega : n ≤ 2 * n) le_rfl hqInt,
      qFactorial_ne_zero (by omega : 2 * n - 1 ≤ 2 * n) hqInt]
    rw [show qFactorial q (n - 1) ^ 2 * qHarmonicTwo q (n - 1) s * qInt q n * qBinom q (2 * n) n =
      (qFactorial q (n - 1) ^ 2 * qInt q n * qBinom q (2 * n) n) * qHarmonicTwo q (n - 1) s by
        ring, hkey]; ring
  symm; refine (sum_congr rfl fun k hk ↦ ?_).trans (by rw [htel, hf0, hfn])
  have hk1 := (mem_Icc.mp hk).1; have hkn : k < n := by have := (mem_Icc.mp hk).2; omega
  exact (qHarmonicTwo_inner_telescope_step q s hq hk1 hkn (hqInt k (mem_Icc.mpr ⟨hk1, by omega⟩))
    (fun j hj ↦ hqInt j (mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega,
      by have := (mem_Icc.mp hj).2; omega⟩))).symm

/-- Rescaled $s$-sum over $0 \le s \le r - 1$ for $n \ge 1$, $r \ge 1$, and $q \ne 0$. -/
theorem qHarmonicTwo_rescaled_sum_eq (q : K) (n r : ℕ) (hq : q ≠ 0) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hqInt : ∀ j ∈ Icc 1 (2 * n), qInt q j ≠ 0) :
    (-1 : K) ^ (r + n - 1) * q ^ n.choose 2 * (1 + q ^ n) ^ 2 / qBinom q (2 * n) n *
          ∑ j ∈ Icc 1 r,
            (-1 : K) ^ j * q ^ (n * j) / qInt q n ^ (2 * j + 1) *
              qHarmonicTwo q (n - 1) (r - j) -
        (q ^ (r * n) + q ^ ((r + 1) * n)) / qInt q n ^ (2 * r + 1) =
      (-1 : K) ^ (r - 1) * (1 + q ^ n) *
        ∑ k ∈ Icc 1 (n - 1),
          (-1 : K) ^ k * q ^ (n * k) * qFactorial q (k - 1) ^ 2 /
              (q ^ k.choose 2 * ∏ j ∈ Icc (n - k) (n + k), qInt q j) *
            qHarmonicTwo q (k - 1) (r - 1) := by
  let trhs : ℕ → ℕ → K := fun k s ↦ if s = 0 then 0
    else (-1 : K) ^ (s - 1) * q ^ ((r - s + 1) * n) / qInt q n ^ (2 * (r - s)) *
      qHarmonicTwo q (k - 1) (s - 1)
  let L1 : ℕ → K := fun s ↦ ((-1 : K) ^ (s + n - 1) * q ^ (n.choose 2 + (r - s) * n) *
      (1 + q ^ n) ^ 2) / (qInt q n ^ (2 * r - 2 * s + 1) * qBinom q (2 * n) n) *
    qHarmonicTwo q (n - 1) s
  let L2 : ℕ → K := fun s ↦ (q ^ ((r - s) * n) + q ^ ((r - s + 1) * n)) /
    qInt q n ^ (2 * r - 2 * s + 1) * qHarmonicTwo q 0 s
  let W : ℕ → K := fun k ↦ q ^ n.choose 2 * (1 + q ^ n) * ((-1 : K) ^ k *
    qFactorial q (k - 1) ^ 2 / (q ^ (n - k + 1).choose 2 * ∏ j ∈ Icc (n - k) (n + k), qInt q j))
  let M : ℕ → K := fun s ↦ (-1 : K) ^ s * q ^ (n.choose 2 + (r - s) * n) * (1 + q ^ n) /
    qInt q n ^ (2 * r - 2 * s)
  have hqn := hqInt n (mem_Icc.mpr ⟨hn, by omega⟩)
  have hb_ne := qBinom_ne_zero (by omega : n ≤ 2 * n) le_rfl hqInt
  have hsum : ∑ s ∈ range r, (L1 s - L2 s) =
      ∑ s ∈ range r, ∑ k ∈ Icc 1 (n - 1), W k * (trhs k (s + 1) - trhs k s) := by
    refine sum_congr rfl fun s hs ↦ ?_
    have hsr := mem_range.mp hs
    have hmult := congrArg (M s * ·) (qHarmonicTwo_inner_sum_eq q n s hq hn hqInt)
    have hqn_exp := pow_succ (qInt q n) (2 * r - 2 * s)
    rw [mul_sub] at hmult
    rw [← show M s * ((-1 : K) ^ (n - 1) * (1 + q ^ n) / (qInt q n * qBinom q (2 * n) n) *
        qHarmonicTwo q (n - 1) s) = L1 s by
        dsimp only [M, L1]; rw [hqn_exp]; field_simp [hqn, hb_ne]
        rw [show (-1 : K) ^ (s + n - 1) = (-1 : K) ^ s * (-1 : K) ^ (n - 1) by
          rw [← pow_add, show s + (n - 1) = s + n - 1 by omega]]; ring,
      ← show M s * (1 / (q ^ n.choose 2 * qInt q n) * qHarmonicTwo q 0 s) = L2 s by
        dsimp only [M, L2]; rw [hqn_exp, pow_add q (n.choose 2) ((r - s) * n)]; field_simp [hq, hqn]
        calc _ = (q ^ ((r - s) * n) + q ^ ((r - s) * n) * q ^ n) *
              ((-1 : K) ^ s * qHarmonicTwo q 0 s) := by ring
          _ = _ := by rw [← pow_add, show (r - s) * n + n = (r - s + 1) * n by ring,
            show (-1 : K) ^ s * qHarmonicTwo q 0 s = qHarmonicTwo q 0 s by cases s <;> simp]; ring,
      hmult]; dsimp only [M, W]; rw [mul_sum]
    exact sum_congr rfl fun k hk ↦ rescaled_rhs_step q n r k s hq (mem_Icc.mp hk).1
      (by have := (mem_Icc.mp hk).2; omega) hsr hqInt
  rw [sum_sub_distrib] at hsum
  have hlhs_1 : ∑ s ∈ range r, L1 s =
      (-1 : K) ^ (r + n - 1) * q ^ n.choose 2 * (1 + q ^ n) ^ 2 / qBinom q (2 * n) n *
        ∑ j ∈ Icc 1 r, (-1 : K) ^ j * q ^ (n * j) / qInt q n ^ (2 * j + 1) *
          qHarmonicTwo q (n - 1) (r - j) := by
    rw [mul_sum]; refine sum_bij (fun s _ ↦ r - s)
      (fun s hs ↦ mem_Icc.mpr ⟨by have := mem_range.mp hs; omega, Nat.sub_le r s⟩)
      (fun _ h₁ _ h₂ heq ↦ by have := mem_range.mp h₁; have := mem_range.mp h₂; omega)
      (fun j hj ↦ ⟨r - j, mem_range.mpr (by have := (mem_Icc.mp hj).1; omega),
        by have := (mem_Icc.mp hj).2; omega⟩) fun s hs ↦ ?_
    have := mem_range.mp hs; dsimp only [L1]
    rw [show r - (r - s) = s by omega, pow_add, show 2 * r - 2 * s + 1 = 2 * (r - s) + 1 by omega,
      show n * (r - s) = (r - s) * n by ring,
      show (-1 : K) ^ (s + n - 1) = (-1 : K) ^ (r + n - 1) * (-1 : K) ^ (r - s) by
        rw [← pow_add, show r + n - 1 + (r - s) = (s + n - 1) + 2 * (r - s) by omega,
          neg_one_pow_add_two_mul]]; ring
  have hlhs_2 : ∑ s ∈ range r, L2 s =
      (q ^ (r * n) + q ^ ((r + 1) * n)) / qInt q n ^ (2 * r + 1) := by
    rw [sum_eq_single 0 (fun s _ hs0 ↦ by
      obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0; simp [L2])
      fun hnot ↦ absurd (mem_range.mpr hr) hnot]; simp [L2]
  have hrhs_sum : ∑ s ∈ range r, ∑ k ∈ Icc 1 (n - 1), W k * (trhs k (s + 1) - trhs k s) =
      (-1 : K) ^ (r - 1) * (1 + q ^ n) * ∑ k ∈ Icc 1 (n - 1),
        (-1 : K) ^ k * q ^ (n * k) * qFactorial q (k - 1) ^ 2 /
            (q ^ k.choose 2 * ∏ j ∈ Icc (n - k) (n + k), qInt q j) *
          qHarmonicTwo q (k - 1) (r - 1) := by
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := by have := (mem_Icc.mp hk).2; omega
    have hprod_ne := prod_Icc_qInt_ne_zero (by omega : 1 ≤ n - k) (by omega : n + k ≤ 2 * n) hqInt
    rw [← mul_sum, sum_range_sub (trhs k) r, show trhs k 0 = 0 from ite_eq_left rfl, sub_zero,
      show trhs k r = (-1 : K) ^ (r - 1) * q ^ n * qHarmonicTwo q (k - 1) (r - 1) by
        dsimp only [trhs]; rw [ite_eq_right (by omega : r ≠ 0), Nat.sub_self, mul_zero, pow_zero,
          div_one, show (0 + 1) * n = n by ring]]
    dsimp only [W]; field_simp [pow_ne_zero (k.choose 2) hq,
      pow_ne_zero ((n - k + 1).choose 2) hq, hprod_ne]
    calc _ = (1 + q ^ n) * qFactorial q (k - 1) ^ 2 * qHarmonicTwo q (k - 1) (r - 1) *
          (q ^ n.choose 2 * q ^ n * q ^ k.choose 2) := by ring
      _ = _ := by
          rw [show q ^ n.choose 2 * q ^ n * q ^ k.choose 2 = q ^ (n - k + 1).choose 2 * q ^ (n * k)
            by rw [← pow_add, ← pow_add, ← pow_add, choose_two_sub_eq_add hkn.le]]; ring
  rw [hlhs_1, hlhs_2, hrhs_sum] at hsum; exact hsum

/-- Outer $n$-telescoping sum after interchanging summation over $1 \le n \le N$ and
$1 \le k \le n - 1$, for $r \ge 1$ and $q \ne 0$. -/
theorem outer_qInt_prod_telescope (q : K) (r N : ℕ) (hq : q ≠ 0) (hr : 1 ≤ r)
    (hqInt : ∀ j ∈ Icc 1 (2 * N), qInt q j ≠ 0) :
    (-1 : K) ^ (r - 1) *
        ∑ n ∈ Icc 1 N, (1 + q ^ n) *
          ∑ k ∈ Icc 1 (n - 1),
            (-1 : K) ^ k * q ^ (n * k) * qFactorial q (k - 1) ^ 2 /
                (q ^ k.choose 2 * ∏ j ∈ Icc (n - k) (n + k), qInt q j) *
              qHarmonicTwo q (k - 1) (r - 1) =
      ∑ k ∈ Icc 1 N,
          (-1 : K) ^ (k - 1 + r) * q ^ ((k + 1).choose 2 + k) /
              (qInt q k ^ 3 * qBinom q (2 * k) k) *
            qHarmonicTwo q (k - 1) (r - 1) -
        ∑ k ∈ Icc 1 N,
          (-1 : K) ^ (k - 1 + r) * q ^ (N * k + k - k.choose 2) /
              (qInt q k ^ 3 * qBinom q N k * qBinom q (N + k) k) *
            qHarmonicTwo q (k - 1) (r - 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  let A : ℕ → K := fun k ↦ (-1 : K) ^ (k - 1 + r) * q ^ ((k + 1).choose 2 + k) /
    (qInt q k ^ 3 * qBinom q (2 * k) k) * qHarmonicTwo q (k - 1) (r - 1)
  let B : ℕ → K := fun k ↦ (-1 : K) ^ (k - 1 + r) * q ^ (N * k + k - k.choose 2) /
    (qInt q k ^ 3 * qBinom q N k * qBinom q (N + k) k) * qHarmonicTwo q (k - 1) (r - 1)
  change _ = ∑ k ∈ Icc 1 N, A k - ∑ k ∈ Icc 1 N, B k
  conv_lhs => arg 2; arg 2; ext n; rw [mul_sum]
  have hIcc_split : ∀ g : ℕ → K, ∑ k ∈ Icc 1 N, g k = (∑ k ∈ Icc 1 (N - 1), g k) + g N := fun g ↦ by
    conv_lhs => rw [← Nat.sub_add_cancel hN, sum_Icc_succ_top (by omega : 1 ≤ N - 1 + 1)]
    rw [Nat.sub_add_cancel hN]
  rw [sum_Icc_sum_Icc_sub_one_swap, mul_sum,
    show ∑ k ∈ Icc 1 (N - 1), (-1 : K) ^ (r - 1) * ∑ n ∈ Icc (k + 1) N, (1 + q ^ n) *
        ((-1 : K) ^ k * q ^ (n * k) * qFactorial q (k - 1) ^ 2 /
            (q ^ k.choose 2 * ∏ j ∈ Icc (n - k) (n + k), qInt q j) *
          qHarmonicTwo q (k - 1) (r - 1)) =
      ∑ k ∈ Icc 1 (N - 1), A k - ∑ k ∈ Icc 1 (N - 1), B k by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun k hk ↦ outer_telescope_k_term q hq hr
      (mem_Icc.mp hk).1 (by have := (mem_Icc.mp hk).2; omega) hqInt,
    hIcc_split A, hIcc_split B, show A N = B N by
      have hself : N * N + N - N.choose 2 = (N + 1).choose 2 + N := by
        have := mul_succ_sub_choose_two N; rwa [mul_add, mul_one] at this
      dsimp only [A, B]; rw [qBinom_self, mul_one, ← two_mul, hself]]; ring

/-- Positive-index ($r \ge 1$) finite $q$-Markov--Ap\'ery identity over any field `K` and any
$q \in K$ (including $q = 0$) satisfying $[j]_q \ne 0$ for $1 \le j \le 2 N$. -/
theorem finite_qMarkovApery_of_pos (q : K) (r N : ℕ) (hr : 1 ≤ r)
    (hqInt : ∀ j ∈ Icc 1 (2 * N), qInt q j ≠ 0) :
    ∑ n ∈ Icc 1 N, (q ^ (r * n) + q ^ ((r + 1) * n)) / qInt q n ^ (2 * r + 1) =
      -∑ n ∈ Icc 1 N,
          (-1 : K) ^ (n + r) * q ^ n.choose 2 * (1 + q ^ n) ^ 2 / qBinom q (2 * n) n *
            ∑ j ∈ Icc 1 r,
              (-1 : K) ^ j * q ^ (n * j) / qInt q n ^ (2 * j + 1) *
                qHarmonicTwo q (n - 1) (r - j) +
        ∑ k ∈ Icc 1 N,
          (-1 : K) ^ (k + r) * q ^ ((k + 1).choose 2 + k) /
              (qInt q k ^ 3 * qBinom q (2 * k) k) *
            qHarmonicTwo q (k - 1) (r - 1) -
        ∑ k ∈ Icc 1 N,
          (-1 : K) ^ (k + r) * q ^ (N * k + k - k.choose 2) /
              (qInt q k ^ 3 * qBinom q N k * qBinom q (N + k) k) *
            qHarmonicTwo q (k - 1) (r - 1) := by
  by_cases hq : q = 0
  · subst hq
    have hz : ∀ a b c d : K, a = 0 → b = 0 → c = 0 → d = 0 → a = -b + c - d := by
      rintro _ _ _ _ rfl rfl rfl rfl; ring
    refine hz _ _ _ _ (sum_eq_zero fun n hn ↦ ?_) (sum_eq_zero fun k hk ↦ ?_)
      (sum_eq_zero fun k hk ↦ ?_) (sum_eq_zero fun k hk ↦ ?_)
    · have := (mem_Icc.mp hn).1
      rw [zero_pow (by positivity), zero_pow (by positivity), add_zero, zero_div]
    · have := (mem_Icc.mp hk).1
      rw [sum_eq_zero fun j hj ↦ by
        have := (mem_Icc.mp hj).1; rw [zero_pow (by positivity), mul_zero, zero_div, zero_mul],
        mul_zero]
    · have := (mem_Icc.mp hk).1
      rw [zero_pow (by omega : (k + 1).choose 2 + k ≠ 0), mul_zero, zero_div, zero_mul]
    · have hk1 := (mem_Icc.mp hk).1; have := choose_two_le_mul (mem_Icc.mp hk).2
      rw [zero_pow (by omega : N * k + k - k.choose 2 ≠ 0), mul_zero, zero_div, zero_mul]
  · let tL : ℕ → K := fun n ↦ (q ^ (r * n) + q ^ ((r + 1) * n)) / qInt q n ^ (2 * r + 1)
    let tA : ℕ → K := fun n ↦ (-1 : K) ^ (n + r) * q ^ n.choose 2 * (1 + q ^ n) ^ 2 /
      qBinom q (2 * n) n * ∑ j ∈ Icc 1 r, (-1 : K) ^ j * q ^ (n * j) / qInt q n ^ (2 * j + 1) *
        qHarmonicTwo q (n - 1) (r - j)
    let tB : ℕ → K := fun k ↦ (-1 : K) ^ (k + r) * q ^ ((k + 1).choose 2 + k) /
      (qInt q k ^ 3 * qBinom q (2 * k) k) * qHarmonicTwo q (k - 1) (r - 1)
    let tC : ℕ → K := fun k ↦ (-1 : K) ^ (k + r) * q ^ (N * k + k - k.choose 2) /
      (qInt q k ^ 3 * qBinom q N k * qBinom q (N + k) k) * qHarmonicTwo q (k - 1) (r - 1)
    change ∑ n ∈ Icc 1 N, tL n = -∑ n ∈ Icc 1 N, tA n + ∑ k ∈ Icc 1 N, tB k - ∑ k ∈ Icc 1 N, tC k
    have hsum_rescaled :
        ∑ n ∈ Icc 1 N, (-tA n - tL n) = (-∑ k ∈ Icc 1 N, tB k) - -∑ k ∈ Icc 1 N, tC k := by
      trans (-1 : K) ^ (r - 1) * ∑ n ∈ Icc 1 N, (1 + q ^ n) *
          ∑ k ∈ Icc 1 (n - 1), (-1 : K) ^ k * q ^ (n * k) * qFactorial q (k - 1) ^ 2 /
            (q ^ k.choose 2 * ∏ j ∈ Icc (n - k) (n + k), qInt q j) *
            qHarmonicTwo q (k - 1) (r - 1)
      · rw [mul_sum]; refine sum_congr rfl fun n hn ↦ ?_
        have hn1 := (mem_Icc.mp hn).1
        have hq := qHarmonicTwo_rescaled_sum_eq q n r hq hn1 hr (fun j hj ↦ hqInt j
          (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,
            (mem_Icc.mp hj).2.trans (by have := (mem_Icc.mp hn).2; omega)⟩))
        dsimp only [tA, tL]; rw [← mul_assoc, ← hq, show r + n - 1 = n - 1 + r by omega,
          neg_one_pow_sub_one_add hn1 r]; ring
      rw [outer_qInt_prod_telescope q r N hq hr hqInt]
      congr 1 <;> rw [← sum_neg_distrib] <;> refine sum_congr rfl fun k hk ↦ ?_
      · dsimp only [tB]; rw [neg_one_pow_sub_one_add (mem_Icc.mp hk).1 r]; ring
      · dsimp only [tC]; rw [neg_one_pow_sub_one_add (mem_Icc.mp hk).1 r]; ring
    calc ∑ n ∈ Icc 1 N, tL n = -(∑ n ∈ Icc 1 N, (-tA n - tL n)) - ∑ n ∈ Icc 1 N, tA n := by
          simp only [sum_sub_distrib, sum_neg_distrib]; ring
      _ = -((-∑ k ∈ Icc 1 N, tB k) - -∑ k ∈ Icc 1 N, tC k) - ∑ n ∈ Icc 1 N, tA n := by
          rw [hsum_rescaled]
      _ = _ := by ring

/-- Main finite $q$-Markov--Ap\'ery identity for all $r, N \in \mathbb{N}$ over any field `K`
and any $q \in K$ satisfying $[j]_q \ne 0$ for $1 \le j \le 2 N$. -/
theorem finite_qMarkovApery (q : K) (r N : ℕ) (hqInt : ∀ j ∈ Icc 1 (2 * N), qInt q j ≠ 0) :
    ∑ k ∈ Icc 1 N, (q ^ ((r + 1) * k) + q ^ ((r + 2) * k)) / qInt q k ^ (2 * r + 3) =
      ∑ k ∈ Icc 1 N,
        ((-1 : K) ^ (k - 1 + r) * q ^ (k + 1).choose 2) /
            (qInt q k ^ 3 * qBinom q (2 * k) k) *
          ((1 + 3 * q ^ k + q ^ (2 * k)) * qHarmonicTwo q (k - 1) r +
            (1 + q ^ k) ^ 2 *
              ∑ j ∈ Icc 1 r,
                (-1 : K) ^ j * q ^ (k * j) / qInt q k ^ (2 * j) *
                  qHarmonicTwo q (k - 1) (r - j)) -
        ∑ k ∈ Icc 1 N,
          ((-1 : K) ^ (k - 1 + r) * q ^ (N * k + k - k.choose 2)) /
              (qInt q k ^ 3 * qBinom q N k * qBinom q (N + k) k) *
            qHarmonicTwo q (k - 1) r := by
  have hpos := finite_qMarkovApery_of_pos q (r + 1) N (Nat.succ_pos r) hqInt
  change ∑ k ∈ Icc 1 N, (q ^ ((r + 1) * k) + q ^ ((r + 2) * k)) / qInt q k ^ (2 * r + 3) = _
    at hpos
  rw [hpos, ← sum_neg_distrib, ← sum_add_distrib]; congr 1
  · refine sum_congr rfl fun k hk ↦ ?_
    have hk1 := (mem_Icc.mp hk).1; have := (mem_Icc.mp hk).2
    have hqk := hqInt k (mem_Icc.mpr ⟨hk1, by omega⟩)
    rw [sum_Icc_one_succ, show (-1 : K) ^ (k + (r + 1)) = (-1 : K) ^ (k - 1 + r) by
        rw [show k + (r + 1) = (k - 1 + r) + 2 * 1 by omega, neg_one_pow_add_two_mul],
      Nat.add_sub_cancel, show ∑ j ∈ Icc 1 r, (-1 : K) ^ (j + 1) * q ^ (k * (j + 1)) /
          qInt q k ^ (2 * (j + 1) + 1) * qHarmonicTwo q (k - 1) (r + 1 - (j + 1)) =
        ∑ j ∈ Icc 1 r, -((-1 : K) ^ j * q ^ (k * j) / qInt q k ^ (2 * j) *
            qHarmonicTwo q (k - 1) (r - j)) * (q ^ k / qInt q k ^ 3) from
        sum_congr rfl fun j _ ↦ by
          rw [Nat.succ_sub_succ, pow_succ (-1 : K) j, mul_add k j 1, mul_one, pow_add,
            show 2 * (j + 1) + 1 = 2 * j + 3 by ring, pow_add]; field_simp [hqk],
      ← sum_mul, sum_neg_distrib, choose_two_succ k, pow_add, show q ^ (k * 1) = q ^ k by simp,
      show q ^ ((k.choose 2 + k) + k) = q ^ k.choose 2 * q ^ k * q ^ k by rw [pow_add, pow_add],
      show q ^ (2 * k) = q ^ k * q ^ k by rw [← pow_add, two_mul], show (-1 : K) ^ 1 = -1 by ring]
    field_simp [hqk, qBinom_ne_zero (by omega : k ≤ 2 * k) (by omega : 2 * k ≤ 2 * N) hqInt]; ring
  · exact sum_congr rfl fun k hk ↦ by
      have := (mem_Icc.mp hk).1
      rw [show k + (r + 1) = (k - 1 + r) + 2 * 1 by omega, neg_one_pow_add_two_mul,
        Nat.add_sub_cancel]

end Telescoping

section GeneratingFunction

private noncomputable def kLin {K : Type*} [Field K] (q : K) (k : ℕ) : Polynomial K :=
  Polynomial.C (qInt q k ^ 2) - Polynomial.C (q ^ k) * Polynomial.X

private noncomputable def kD {K : Type*} [Field K] (q : K) (N : ℕ) : Polynomial K :=
  ∏ k ∈ Icc 1 N, kLin q k

private noncomputable def kDwo {K : Type*} [Field K] (q : K) (N k : ℕ) : Polynomial K :=
  ∏ m ∈ (Icc 1 N).erase k, kLin q m

private noncomputable def kHarmPoly {K : Type*} [Field K] (q : K) (k : ℕ) : Polynomial K :=
  ∏ m ∈ Icc 1 (k - 1), (1 - Polynomial.C (q ^ m / qInt q m ^ 2) * Polynomial.X)

private noncomputable def kA {K : Type*} [Field K] (q : K) (k : ℕ) : K :=
  ((-1 : K) ^ (k - 1) * q ^ (k + 1).choose 2) / (qInt q k ^ 3 * qBinom q (2 * k) k)

private noncomputable def kB {K : Type*} [Field K] (q : K) (N k : ℕ) : K :=
  ((-1 : K) ^ (k - 1) * q ^ (N * k + k - k.choose 2)) /
    (qInt q k ^ 3 * qBinom q N k * qBinom q (N + k) k)

private noncomputable def kQ {K : Type*} [Field K] (q : K) (k : ℕ) : Polynomial K :=
  Polynomial.C ((1 + 3 * q ^ k + q ^ (2 * k)) * qInt q k ^ 2) -
    Polynomial.C (q ^ (2 * k)) * Polynomial.X

private lemma harmPoly_eq_sum {K : Type*} [Field K] (q : K) {k : ℕ} (hk : 1 ≤ k) :
    kHarmPoly q k = ∑ s ∈ range k,
      Polynomial.C ((-1 : K) ^ s * qHarmonicTwo q (k - 1) s) * Polynomial.X ^ s := by
  rw [show kHarmPoly q k = ∑ S ∈ (Icc 1 (k - 1)).powerset, (-1 : Polynomial K) ^ S.card *
        ∏ m ∈ S, (Polynomial.C (q ^ m / qInt q m ^ 2) * Polynomial.X) from
      (Finset.prod_sub (fun _ ↦ (1 : Polynomial K))
        (fun m ↦ Polynomial.C (q ^ m / qInt q m ^ 2) * Polynomial.X) (Icc 1 (k - 1))).trans
        (sum_congr rfl fun S _ ↦ by simp [prod_const_one]),
    powerset_card_biUnion, sum_biUnion (fun _ _ _ _ hij ↦
      disjoint_powersetCard_of_ne hij (Icc 1 (k - 1)) (Icc 1 (k - 1))),
    show (Icc 1 (k - 1)).card = k - 1 by simp, show k - 1 + 1 = k by omega]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [qHarmonicTwo_def, map_mul, map_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun S hS ↦ ?_
  have hSc : S.card = s := (mem_powersetCard.mp hS).2
  rw [hSc, show (∏ m ∈ S, (Polynomial.C (q ^ m / qInt q m ^ 2) * Polynomial.X)) =
    Polynomial.C (∏ m ∈ S, (q ^ m / qInt q m ^ 2)) * Polynomial.X ^ s by
    rw [prod_mul_distrib, map_prod, prod_const, hSc], map_pow, map_neg, map_one]; ring

private lemma coeff_harmPoly_coe {K : Type*} [Field K] (q : K) {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    PowerSeries.coeff r ((kHarmPoly q k : Polynomial K) : PowerSeries K) =
      (-1 : K) ^ r * qHarmonicTwo q (k - 1) r := by
  rw [harmPoly_eq_sum q hk, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases hrk : r < k
  · rw [sum_eq_single r (fun s _ hsr ↦ by simp [hsr.symm])
      (fun h ↦ absurd (mem_range.mpr hrk) h)]; simp
  · rw [qHarmonicTwo_eq_zero_of_lt q (by omega : k - 1 < r), mul_zero]
    exact sum_eq_zero fun s hs ↦ by simp [show r ≠ s by have := mem_range.mp hs; omega]

private lemma one_sub_C_mul_X_mul_geom {K : Type*} [CommRing K] (a : K) :
    (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun r ↦ a ^ r) = 1 := by
  ext r; rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
  cases r with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ r => simp only [PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
      Nat.succ_ne_zero, ↓reduceIte]; rw [pow_succ', sub_self]

private noncomputable def invLin {K : Type*} [Field K] (q : K) (k : ℕ) : PowerSeries K :=
  PowerSeries.C (qInt q k ^ 2)⁻¹ * PowerSeries.mk fun r ↦ (q ^ k / qInt q k ^ 2) ^ r

private lemma linFactor_mul_invLin {K : Type*} [Field K] (q : K) {k : ℕ} (hqk : qInt q k ≠ 0) :
    ((kLin q k : Polynomial K) : PowerSeries K) * invLin q k = 1 := by
  simp only [kLin, invLin, Polynomial.coe_sub, Polynomial.coe_C, Polynomial.coe_mul,
    Polynomial.coe_X]
  rw [show ((PowerSeries.C (qInt q k ^ 2) - PowerSeries.C (q ^ k) * PowerSeries.X) *
        (PowerSeries.C (qInt q k ^ 2)⁻¹ * PowerSeries.mk fun r ↦ (q ^ k / qInt q k ^ 2) ^ r)) =
      (PowerSeries.C (qInt q k ^ 2) * PowerSeries.C (qInt q k ^ 2)⁻¹ -
        (PowerSeries.C (q ^ k) * PowerSeries.C (qInt q k ^ 2)⁻¹) * PowerSeries.X) *
        PowerSeries.mk fun r ↦ (q ^ k / qInt q k ^ 2) ^ r by ring,
    ← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 hqk), map_one, ← map_mul, div_eq_mul_inv]
  exact one_sub_C_mul_X_mul_geom _

private lemma coeff_lhs_term {K : Type*} [Field K] (q : K) {k : ℕ} (hqk : qInt q k ≠ 0)
    (r : ℕ) :
    PowerSeries.coeff r (PowerSeries.C ((q ^ k + q ^ (2 * k)) / qInt q k) * invLin q k) =
      (q ^ ((r + 1) * k) + q ^ ((r + 2) * k)) / qInt q k ^ (2 * r + 3) := by
  dsimp only [invLin]; rw [← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    div_pow, ← pow_mul, ← pow_mul]; field_simp [hqk]
  rw [add_mul, ← pow_add, ← pow_add, show k + k * r = (r + 1) * k by ring,
    show 2 * k + k * r = (r + 2) * k by ring, show qInt q k ^ (2 * r + 3) =
      qInt q k ^ 3 * qInt q k ^ (2 * r) by rw [← pow_add, add_comm]]; ring

private lemma coeff_rhs1_term {K : Type*} [Field K] (q : K) {k : ℕ} (hk1 : 1 ≤ k) (r : ℕ) :
    PowerSeries.coeff r (PowerSeries.C (kA q k) *
        ((PowerSeries.C ((1 + q ^ k) ^ 2) * PowerSeries.mk (fun j ↦ (q ^ k / qInt q k ^ 2) ^ j) +
            PowerSeries.C (q ^ k)) *
          (kHarmPoly q k : PowerSeries K))) =
      kA q k * (-1 : K) ^ r *
        ((1 + 3 * q ^ k + q ^ (2 * k)) * qHarmonicTwo q (k - 1) r +
          (1 + q ^ k) ^ 2 * ∑ j ∈ Icc 1 r,
            (-1 : K) ^ j * q ^ (k * j) / qInt q k ^ (2 * j) * qHarmonicTwo q (k - 1) (r - j)) := by
  let B : PowerSeries K := PowerSeries.C ((1 + q ^ k) ^ 2) *
      PowerSeries.mk (fun j ↦ (q ^ k / qInt q k ^ 2) ^ j) + PowerSeries.C (q ^ k)
  change PowerSeries.coeff r (_ * (B * (kHarmPoly q k : PowerSeries K))) = _
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a B * PowerSeries.coeff b (kHarmPoly q k : PowerSeries K)),
    Finset.sum_range_succ', show PowerSeries.coeff 0 B = 1 + 3 * q ^ k + q ^ (2 * k) by
      simp only [B, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, pow_zero, mul_one,
        PowerSeries.coeff_zero_C, show q ^ (2 * k) = q ^ k * q ^ k by rw [← pow_add, two_mul]]
      ring,
    Nat.sub_zero, coeff_harmPoly_coe q hk1 r, show ∑ j ∈ range r, PowerSeries.coeff (j + 1) B *
        PowerSeries.coeff (r - (j + 1)) (kHarmPoly q k : PowerSeries K) =
      (1 + q ^ k) ^ 2 * (-1 : K) ^ r * ∑ j ∈ Icc 1 r, (-1 : K) ^ j * q ^ (k * j) /
        qInt q k ^ (2 * j) * qHarmonicTwo q (k - 1) (r - j) by
    rw [show Icc 1 r = Ico 1 (r + 1) by ext j; simp only [mem_Icc, mem_Ico]; omega,
      sum_Ico_eq_sum_range, show r + 1 - 1 = r by omega, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_; have := mem_range.mp hj
    rw [show PowerSeries.coeff (j + 1) B = (1 + q ^ k) ^ 2 * (q ^ (k * (j + 1)) /
        qInt q k ^ (2 * (j + 1))) by simp only [B, map_add, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_mk, PowerSeries.coeff_succ_C, add_zero, div_pow, ← pow_mul],
      coeff_harmPoly_coe q hk1 (r - (j + 1)), show 1 + j = j + 1 by ring,
      show (-1 : K) ^ (r - (j + 1)) = (-1 : K) ^ r * (-1 : K) ^ (j + 1) by
        rw [← pow_add, show r + (j + 1) = (r - (j + 1)) + 2 * (j + 1) by omega,
          neg_one_pow_add_two_mul]]; ring]
  ring

private lemma kQ_mul_invLin {K : Type*} [Field K] (q : K) {k : ℕ} (hqk : qInt q k ≠ 0) :
    ((kQ q k : Polynomial K) : PowerSeries K) * invLin q k =
      PowerSeries.C ((1 + q ^ k) ^ 2) * PowerSeries.mk (fun j ↦ (q ^ k / qInt q k ^ 2) ^ j) +
        PowerSeries.C (q ^ k) := by
  have h2k : q ^ (2 * k) = q ^ k * q ^ k := by rw [← pow_add, two_mul]
  rw [show (kQ q k : PowerSeries K) = PowerSeries.C ((1 + q ^ k) ^ 2 * qInt q k ^ 2) +
        PowerSeries.C (q ^ k) * (kLin q k : PowerSeries K) by
      simp only [kQ, kLin, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X]
      rw [show (1 + 3 * q ^ k + q ^ (2 * k)) * qInt q k ^ 2 = (1 + q ^ k) ^ 2 * qInt q k ^ 2 +
          q ^ k * qInt q k ^ 2 by rw [h2k]; ring, show PowerSeries.C (q ^ (2 * k)) =
          PowerSeries.C (q ^ k) * PowerSeries.C (q ^ k) by rw [h2k, map_mul]]
      simp only [map_add, map_mul]; ring,
    add_mul, show PowerSeries.C ((1 + q ^ k) ^ 2 * qInt q k ^ 2) * invLin q k =
      PowerSeries.C ((1 + q ^ k) ^ 2) * PowerSeries.mk (fun j ↦ (q ^ k / qInt q k ^ 2) ^ j) by
    dsimp only [invLin]; rw [← mul_assoc, ← map_mul,
      show (1 + q ^ k) ^ 2 * qInt q k ^ 2 * (qInt q k ^ 2)⁻¹ = (1 + q ^ k) ^ 2 by
        rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hqk), mul_one]],
    mul_assoc, linFactor_mul_invLin q hqk, mul_one]

private lemma qKoecher_poly_eq {K : Type*} [Field K] (q : K) (N : ℕ)
    (hqInt : ∀ j ∈ Icc 1 (2 * N), qInt q j ≠ 0) :
    (∑ k ∈ Icc 1 N, Polynomial.C ((q ^ k + q ^ (2 * k)) / qInt q k) * kDwo q N k) =
      ∑ k ∈ Icc 1 N, Polynomial.C (kA q k) * kQ q k * kHarmPoly q k * kDwo q N k -
        kD q N * ∑ k ∈ Icc 1 N, Polynomial.C (kB q N k) * kHarmPoly q k := by
  apply Polynomial.coe_injective K
  let invD : PowerSeries K := ∏ k ∈ Icc 1 N, invLin q k
  have hD_inv : (kD q N : PowerSeries K) * invD = 1 := by
    rw [kD, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, ← prod_mul_distrib]
    exact prod_eq_one fun k hk ↦ by
      rw [Polynomial.coeToPowerSeries.ringHom_apply]
      exact linFactor_mul_invLin q
        (hqInt k (mem_Icc.mpr ⟨(mem_Icc.mp hk).1, by have := (mem_Icc.mp hk).2; omega⟩))
  have hDwo_inv : ∀ k ∈ Icc 1 N, (kDwo q N k : PowerSeries K) * invD = invLin q k := fun k hk ↦ by
    dsimp only [invD]
    rw [kDwo, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod,
      ← mul_prod_erase (Icc 1 N) _ hk, ← mul_assoc, mul_comm _ (invLin q k), mul_assoc,
      ← prod_mul_distrib, prod_eq_one fun m hm ↦ by
        have hmI := mem_of_mem_erase hm; rw [Polynomial.coeToPowerSeries.ringHom_apply]
        exact linFactor_mul_invLin q
          (hqInt m (mem_Icc.mpr ⟨(mem_Icc.mp hmI).1, by have := (mem_Icc.mp hmI).2; omega⟩)),
      mul_one]
  have hmul_inv : ((∑ k ∈ Icc 1 N, Polynomial.C ((q ^ k + q ^ (2 * k)) / qInt q k) *
          kDwo q N k : Polynomial K) : PowerSeries K) * invD =
      ((∑ k ∈ Icc 1 N, Polynomial.C (kA q k) * kQ q k * kHarmPoly q k * kDwo q N k -
          kD q N * ∑ k ∈ Icc 1 N, Polynomial.C (kB q N k) * kHarmPoly q k : Polynomial K) :
        PowerSeries K) * invD := by
    calc _ = ∑ k ∈ Icc 1 N, PowerSeries.C ((q ^ k + q ^ (2 * k)) / qInt q k) * invLin q k := by
          rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, sum_mul]
          exact sum_congr rfl fun k hk ↦ by
            simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
              Polynomial.coe_C]; rw [mul_assoc, hDwo_inv k hk]
      _ = ∑ k ∈ Icc 1 N, PowerSeries.C (kA q k) *
            ((PowerSeries.C ((1 + q ^ k) ^ 2) *
                PowerSeries.mk (fun j ↦ (q ^ k / qInt q k ^ 2) ^ j) + PowerSeries.C (q ^ k)) *
              (kHarmPoly q k : PowerSeries K)) -
          ∑ k ∈ Icc 1 N, PowerSeries.C (kB q N k) * (kHarmPoly q k : PowerSeries K) := by
          ext r; rw [map_sub, map_sum, map_sum, map_sum]
          refine (sum_congr rfl fun k hk ↦ coeff_lhs_term q (hqInt k
            (mem_Icc.mpr ⟨(mem_Icc.mp hk).1, by have := (mem_Icc.mp hk).2; omega⟩)) r).trans
            ((finite_qMarkovApery q r N hqInt).trans ?_)
          congr 1
          · exact (sum_congr rfl fun k hk ↦ (coeff_rhs1_term q (mem_Icc.mp hk).1 r).trans (by
              dsimp only [kA]; rw [pow_add (-1 : K) (k - 1) r]; ring)).symm
          · exact (sum_congr rfl fun k hk ↦ by
              rw [PowerSeries.coeff_C_mul, coeff_harmPoly_coe q (mem_Icc.mp hk).1 r]
              dsimp only [kB]; rw [pow_add (-1 : K) (k - 1) r]; ring).symm
      _ = _ := by
          rw [Polynomial.coe_sub, sub_mul]; congr 1
          · rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, sum_mul]
            refine (sum_congr rfl fun k hk ↦ ?_).symm
            have hqk := hqInt k (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,
              by have := (mem_Icc.mp hk).2; omega⟩)
            simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
              Polynomial.coe_C]
            rw [mul_assoc _ (kDwo q N k : PowerSeries K), hDwo_inv k hk,
              show PowerSeries.C (kA q k) * (kQ q k : PowerSeries K) *
                (kHarmPoly q k : PowerSeries K) * invLin q k = PowerSeries.C (kA q k) *
                (((kQ q k : PowerSeries K) * invLin q k) * (kHarmPoly q k : PowerSeries K)) by
                ring, kQ_mul_invLin q hqk]
          · rw [Polynomial.coe_mul, mul_assoc, mul_comm _ invD,
              ← mul_assoc (kD q N : PowerSeries K), hD_inv, one_mul,
              ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
            exact (sum_congr rfl fun k _ ↦ by
              simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
                Polynomial.coe_C]).symm
  simpa only [mul_assoc, mul_comm invD, hD_inv, mul_one] using
    congrArg (· * (kD q N : PowerSeries K)) hmul_inv

/-- Finite $q$-Koecher--Leshchiner generating function identity over any field `K`, for all
$N \in \mathbb{N}$ and all $q, x \in K$ satisfying $[j]_q \ne 0$ ($1 \le j \le 2 N$) and
$[k]_q^2 - x^2 q^k \ne 0$ ($1 \le k \le N$). -/
theorem finite_qKoecherLeshchiner {K : Type*} [Field K] (q x : K) (N : ℕ)
    (hqInt : ∀ j ∈ Icc 1 (2 * N), qInt q j ≠ 0)
    (hx : ∀ k ∈ Icc 1 N, qInt q k ^ 2 - x ^ 2 * q ^ k ≠ 0) :
    ∑ k ∈ Icc 1 N,
        (q ^ k + q ^ (2 * k)) / (qInt q k * (qInt q k ^ 2 - x ^ 2 * q ^ k)) =
      ∑ k ∈ Icc 1 N,
          ((-1 : K) ^ (k - 1) * q ^ (k + 1).choose 2) /
              (qInt q k ^ 3 * qBinom q (2 * k) k) *
            (((1 + 3 * q ^ k + q ^ (2 * k)) * qInt q k ^ 2 - x ^ 2 * q ^ (2 * k)) /
              (qInt q k ^ 2 - x ^ 2 * q ^ k)) *
            ∏ m ∈ Icc 1 (k - 1), (1 - x ^ 2 * q ^ m / qInt q m ^ 2) -
        ∑ k ∈ Icc 1 N,
          ((-1 : K) ^ (k - 1) * q ^ (N * k + k - k.choose 2)) /
              (qInt q k ^ 3 * qBinom q N k * qBinom q (N + k) k) *
            ∏ m ∈ Icc 1 (k - 1), (1 - x ^ 2 * q ^ m / qInt q m ^ 2) := by
  have hev := congrArg (Polynomial.eval (x ^ 2)) (qKoecher_poly_eq q N hqInt)
  have hD_ev : (kD q N).eval (x ^ 2) = ∏ k ∈ Icc 1 N, (qInt q k ^ 2 - x ^ 2 * q ^ k) := by
    rw [kD, ← Polynomial.coe_evalRingHom, map_prod]
    exact prod_congr rfl fun k _ ↦ by simp [kLin, mul_comm]
  have hDwo_ev : ∀ k ∈ Icc 1 N,
      (kDwo q N k).eval (x ^ 2) = (kD q N).eval (x ^ 2) / (qInt q k ^ 2 - x ^ 2 * q ^ k) :=
    fun k hk ↦ eq_div_of_mul_eq (hx k hk) (by
      have h := congrArg (Polynomial.eval (x ^ 2)) (show kDwo q N k * kLin q k = kD q N by
        rw [kDwo, kD, mul_comm]; exact mul_prod_erase _ _ hk)
      rwa [Polynomial.eval_mul, show (kLin q k).eval (x ^ 2) = qInt q k ^ 2 - x ^ 2 * q ^ k by
        simp [kLin, mul_comm]] at h)
  have hP_ev : ∀ k : ℕ, (kHarmPoly q k).eval (x ^ 2) =
      ∏ m ∈ Icc 1 (k - 1), (1 - x ^ 2 * q ^ m / qInt q m ^ 2) := fun k ↦ by
    rw [kHarmPoly, ← Polynomial.coe_evalRingHom, map_prod]
    exact prod_congr rfl fun m _ ↦ by simp [div_eq_mul_inv]; ring
  rw [← Polynomial.coe_evalRingHom] at hev
  simp only [map_sub, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C] at hev
  refine mul_left_cancel₀ (show (kD q N).eval (x ^ 2) ≠ 0 by
    rw [hD_ev, prod_ne_zero_iff]; exact hx) ?_
  calc (kD q N).eval (x ^ 2) * ∑ k ∈ Icc 1 N,
        (q ^ k + q ^ (2 * k)) / (qInt q k * (qInt q k ^ 2 - x ^ 2 * q ^ k))
      = ∑ k ∈ Icc 1 N, (q ^ k + q ^ (2 * k)) / qInt q k * (kDwo q N k).eval (x ^ 2) := by
        rw [mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
        rw [hDwo_ev k hk]
        field_simp [hqInt k (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,
          by have := (mem_Icc.mp hk).2; omega⟩), hx k hk]
    _ = ∑ k ∈ Icc 1 N, kA q k * (kQ q k).eval (x ^ 2) * (kHarmPoly q k).eval (x ^ 2) *
          (kDwo q N k).eval (x ^ 2) -
        (kD q N).eval (x ^ 2) * ∑ k ∈ Icc 1 N, kB q N k * (kHarmPoly q k).eval (x ^ 2) := hev
    _ = (kD q N).eval (x ^ 2) * _ := by
        rw [mul_sub]; congr 1
        · rw [mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
          have hkN := (mem_Icc.mp hk).2
          have hqk := hqInt k (mem_Icc.mpr ⟨(mem_Icc.mp hk).1, by omega⟩)
          have hb2k := qBinom_ne_zero (by omega : k ≤ 2 * k) (by omega : 2 * k ≤ 2 * N) hqInt
          dsimp only [kA]
          rw [show (kQ q k).eval (x ^ 2) = (1 + 3 * q ^ k + q ^ (2 * k)) * qInt q k ^ 2 -
              x ^ 2 * q ^ (2 * k) by dsimp only [kQ]; simp [mul_comm],
            hP_ev k, hDwo_ev k hk]; field_simp [hqk, hb2k, hx k hk]
        · refine congrArg ((kD q N).eval (x ^ 2) * ·) (sum_congr rfl fun k _ ↦ ?_)
          dsimp only [kB]; rw [hP_ev k]

end GeneratingFunction

section Benchmarks

/-- Concrete rational benchmark for `Papers.arxiv_2511_18034.finite_qMarkovApery` at
$q = 1/2$, $r = 0$, and $N = 2$, verifying that both sides equal $91 / 108$. -/
theorem finite_qMarkovApery_half_zero_two :
    (∑ k ∈ Icc 1 2,
        ((1 / 2 : ℚ) ^ ((0 + 1) * k) + (1 / 2 : ℚ) ^ ((0 + 2) * k)) /
          qInt (1 / 2 : ℚ) k ^ (2 * 0 + 3)) = 91 / 108 ∧
      (∑ k ∈ Icc 1 2,
          ((-1 : ℚ) ^ (k - 1 + 0) * (1 / 2 : ℚ) ^ (k + 1).choose 2) /
              (qInt (1 / 2 : ℚ) k ^ 3 * qBinom (1 / 2 : ℚ) (2 * k) k) *
            ((1 + 3 * (1 / 2 : ℚ) ^ k + (1 / 2 : ℚ) ^ (2 * k)) *
                qHarmonicTwo (1 / 2 : ℚ) (k - 1) 0 +
              (1 + (1 / 2 : ℚ) ^ k) ^ 2 *
                ∑ j ∈ Icc 1 0,
                  (-1 : ℚ) ^ j * (1 / 2 : ℚ) ^ (k * j) / qInt (1 / 2 : ℚ) k ^ (2 * j) *
                    qHarmonicTwo (1 / 2 : ℚ) (k - 1) (0 - j)) -
          ∑ k ∈ Icc 1 2,
            ((-1 : ℚ) ^ (k - 1 + 0) * (1 / 2 : ℚ) ^ (2 * k + k - k.choose 2)) /
                (qInt (1 / 2 : ℚ) k ^ 3 * qBinom (1 / 2 : ℚ) 2 k *
                  qBinom (1 / 2 : ℚ) (2 + k) k) *
              qHarmonicTwo (1 / 2 : ℚ) (k - 1) 0) = 91 / 108 := by
  have hqInt : ∀ j ∈ Icc 1 (2 * 2), qInt (1 / 2 : ℚ) j ≠ 0 := fun j hj ↦ by
    rcases (by have := mem_Icc.mp hj; omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
      rfl | rfl | rfl | rfl <;> norm_num [qInt_succ]
  have hlhs : (∑ k ∈ Icc 1 2, ((1 / 2 : ℚ) ^ ((0 + 1) * k) + (1 / 2 : ℚ) ^ ((0 + 2) * k)) /
      qInt (1 / 2 : ℚ) k ^ (2 * 0 + 3)) = 91 / 108 := by
    rw [show Icc 1 2 = {1, 2} by decide, sum_pair (by decide)]; norm_num [qInt_succ]
  exact ⟨hlhs, (finite_qMarkovApery (1 / 2 : ℚ) 0 2 hqInt).symm.trans hlhs⟩

/-- Concrete rational benchmark for `Papers.arxiv_2511_18034.finite_qKoecherLeshchiner` at
$q = 1/2$, $x = 1/3$, and $N = 1$, verifying that both sides equal $27 / 34$. -/
theorem finite_qKoecherLeshchiner_half_third_one :
    (∑ k ∈ Icc 1 1,
        ((1 / 2 : ℚ) ^ k + (1 / 2 : ℚ) ^ (2 * k)) /
          (qInt (1 / 2 : ℚ) k * (qInt (1 / 2 : ℚ) k ^ 2 - (1 / 3 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ k))) =
        27 / 34 ∧
      (∑ k ∈ Icc 1 1,
          ((-1 : ℚ) ^ (k - 1) * (1 / 2 : ℚ) ^ (k + 1).choose 2) /
              (qInt (1 / 2 : ℚ) k ^ 3 * qBinom (1 / 2 : ℚ) (2 * k) k) *
            (((1 + 3 * (1 / 2 : ℚ) ^ k + (1 / 2 : ℚ) ^ (2 * k)) * qInt (1 / 2 : ℚ) k ^ 2 -
                (1 / 3 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ (2 * k)) /
              (qInt (1 / 2 : ℚ) k ^ 2 - (1 / 3 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ k)) *
            ∏ m ∈ Icc 1 (k - 1), (1 - (1 / 3 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ m / qInt (1 / 2 : ℚ) m ^ 2) -
        ∑ k ∈ Icc 1 1,
          ((-1 : ℚ) ^ (k - 1) * (1 / 2 : ℚ) ^ (1 * k + k - k.choose 2)) /
              (qInt (1 / 2 : ℚ) k ^ 3 * qBinom (1 / 2 : ℚ) 1 k *
                qBinom (1 / 2 : ℚ) (1 + k) k) *
            ∏ m ∈ Icc 1 (k - 1),
              (1 - (1 / 3 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ m / qInt (1 / 2 : ℚ) m ^ 2)) = 27 / 34 := by
  have hqInt : ∀ j ∈ Icc 1 (2 * 1), qInt (1 / 2 : ℚ) j ≠ 0 := fun j hj ↦ by
    rcases (by have := mem_Icc.mp hj; omega : j = 1 ∨ j = 2) with rfl | rfl <;>
      norm_num [qInt_succ]
  have hx : ∀ k ∈ Icc 1 1, qInt (1 / 2 : ℚ) k ^ 2 - (1 / 3 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ k ≠ 0 :=
    fun k hk ↦ by rw [show k = 1 by have := mem_Icc.mp hk; omega]; norm_num [qInt_succ]
  have hlhs : (∑ k ∈ Icc 1 1, ((1 / 2 : ℚ) ^ k + (1 / 2 : ℚ) ^ (2 * k)) /
      (qInt (1 / 2 : ℚ) k * (qInt (1 / 2 : ℚ) k ^ 2 - (1 / 3 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ k))) =
      27 / 34 := by rw [Icc_self, sum_singleton]; norm_num [qInt_succ]
  exact ⟨hlhs, (finite_qKoecherLeshchiner (1 / 2 : ℚ) (1 / 3 : ℚ) 1 hqInt hx).symm.trans hlhs⟩

end Benchmarks

end Papers.arxiv_2511_18034
