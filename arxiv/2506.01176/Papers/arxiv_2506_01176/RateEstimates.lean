module
/- Source paper attribution (adapted work):
Title: Finite Version of the q-Analogue of de Finetti's Theorem
Authors: Adyan Dordzhiev
Source: arXiv:2506.01176 (v1), https://arxiv.org/abs/2506.01176
Copyright: Copyright (c) 2025 Adyan Dordzhiev
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Algebraic Ratio Identities and $q^n$ Rate Bounds for Finite $q$-de Finetti

For $q \in (0, 1)$, comparing the $k$-marginal of an extreme $q$-exchangeable measure on
$\{0, 1\}^n$ with the $k$-marginal of the $q$-Bernoulli measure at parameter $x = q^{n_1}$ reduces
to controlling the weighted differences between Gaussian $q$-binomial ratios
$\binom{n - k}{n_1 - k_1}_q / \binom{n}{n_1}_q$ and finite $q$-Pochhammer symbols
$(q^{n_1}; q^{-1})_{k_1}$. This module establishes positivity of real $q$-analogues, elementary
product bounds on $(0, 1)$, exact $q$-factorial ratio factorizations covering all boundary index
regimes, uniform upper bounds of order $q^n$ with explicit constants depending only on $(q, k)$,
and matching logarithmic lower bounds of order $q^n$.

## Main declarations

- `Papers.arxiv_2506_01176.prod_one_sub_mem_Icc`, `Papers.arxiv_2506_01176.prod_one_sub_nonneg`,
  `Papers.arxiv_2506_01176.prod_one_sub_le_one`,
  `Papers.arxiv_2506_01176.one_sub_prod_one_sub_le_sum`,
  `Papers.arxiv_2506_01176.one_sub_pow_le_prod_one_sub_pow`,
  `Papers.arxiv_2506_01176.prod_one_sub_pow_pos`,
  `Papers.arxiv_2506_01176.prod_one_sub_pow_le_one`: Weierstrass product bounds on $[0, 1]$ and
  lower/upper bounds for $\prod_{i = 0}^{k - 1} (1 - q^{n - i})$.
- `Papers.arxiv_2506_01176.qPochhammer_pow_inv_eq_prod_zpow`,
  `Papers.arxiv_2506_01176.qPochhammer_pow_inv_eq_prod_sub`,
  `Papers.arxiv_2506_01176.qPochhammer_pow_inv_eq_zero_of_lt`,
  `Papers.arxiv_2506_01176.qPochhammer_pow_inv_nonneg`,
  `Papers.arxiv_2506_01176.qPochhammer_pow_inv_le_one`,
  `Papers.arxiv_2506_01176.one_sub_pow_le_qPochhammer_pow_inv`,
  `Papers.arxiv_2506_01176.qPochhammer_pow_inv_pos`:
  identities, out-of-range vanishing, and bounds for $(q^{n_1}; q^{-1})_{k_1}$.
- `Papers.arxiv_2506_01176.guardedQBinomRatio`,
  `Papers.arxiv_2506_01176.guardedQBinomRatio_eq_qPochhammer_mul_prod_div`,
  `Papers.arxiv_2506_01176.abs_guardedQBinomRatio_self_sub_qPochhammer`,
  `Papers.arxiv_2506_01176.zpow_mul_abs_guardedQBinomRatio_sub_qPochhammer`: guarded $q$-binomial
  ratio and its exact $q$-Pochhammer product representations in both the $k_1 = k$ and $k_1 < k$
  regimes.
- `Papers.arxiv_2506_01176.qRateTermConst`, `Papers.arxiv_2506_01176.qFiniteRateConst`,
  `Papers.arxiv_2506_01176.zpow_mul_abs_guardedQBinomRatio_sub_qPochhammer_le`,
  `Papers.arxiv_2506_01176.sum_qBinom_mul_zpow_abs_guardedQBinomRatio_sub_le`: explicit
  $(q, k)$-constants and uniform $O(q^n)$ upper bounds across all $n_1 \le n$.
- `Papers.arxiv_2506_01176.sum_pow_sub_eq_zpow_sub_div_mul_pow`,
  `Papers.arxiv_2506_01176.one_sub_prod_div_prod_ge_pow`,
  `Papers.arxiv_2506_01176.qSharpLowerConst`,
  `Papers.arxiv_2506_01176.qSharpLowerConst_mul_pow_le_qPochhammer_mul_div`,
  `Papers.arxiv_2506_01176.qSharpLowerConst_mul_pow_le_sum_qBinom_mul_zpow_abs`: logarithmic
  lower bound and sharpness constant of order $q^n$ when $k \le n_1 \le n$.

## Source correspondence

- `main.tex`:
  - `\label{expression2}`, `\label{expression3}`:
    `Papers.arxiv_2506_01176.guardedQBinomRatio`,
    `Papers.arxiv_2506_01176.guardedQBinomRatio_eq_qPochhammer_mul_prod_div`,
    `Papers.arxiv_2506_01176.abs_guardedQBinomRatio_self_sub_qPochhammer`.
  - `\label{express_k=k1}`:
    `Papers.arxiv_2506_01176.one_sub_prod_one_sub_le_sum`,
    `Papers.arxiv_2506_01176.one_sub_pow_le_prod_one_sub_pow`.
  - `\label{expression4}`, `\label{expression_nonneg}`:
    `Papers.arxiv_2506_01176.zpow_mul_abs_guardedQBinomRatio_sub_qPochhammer`,
    `Papers.arxiv_2506_01176.qRateTermConst`, `Papers.arxiv_2506_01176.qFiniteRateConst`,
    `Papers.arxiv_2506_01176.zpow_mul_abs_guardedQBinomRatio_sub_qPochhammer_le`,
    `Papers.arxiv_2506_01176.sum_qBinom_mul_zpow_abs_guardedQBinomRatio_sub_le`.
- `main.tex`:
  - `\label{example_lemma}`:
    `Papers.arxiv_2506_01176.sum_pow_sub_eq_zpow_sub_div_mul_pow`,
    `Papers.arxiv_2506_01176.one_sub_prod_div_prod_ge_pow`.
  - Sharpness constant and lower-bound estimate:
    `Papers.arxiv_2506_01176.qSharpLowerConst`, `Papers.arxiv_2506_01176.qSharpLowerConst_pos`,
    `Papers.arxiv_2506_01176.qSharpLowerConst_mul_pow_le_qPochhammer_mul_div`,
    `Papers.arxiv_2506_01176.qSharpLowerConst_mul_pow_le_sum_qBinom_mul_zpow_abs`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_01176

open QAnalogue

/-! ### Positivity of real $q$-analogues -/

/-- For $q \ge 0$ in $\mathbb{R}$, every $q$-integer $[n]_q$ is nonnegative. -/
theorem qInt_nonneg {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : 0 ≤ qInt q n := by
  rw [qInt_def]
  exact Finset.sum_nonneg fun i _ ↦ pow_nonneg hq i

/-- For $q > 0$ in $\mathbb{R}$ and $n > 0$, the $q$-integer $[n]_q$ is strictly positive. -/
theorem qInt_pos {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 0 < n) : 0 < qInt q n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [qInt_succ]
  exact add_pos_of_nonneg_of_pos (qInt_nonneg hq.le m) (pow_pos hq m)

/-- For $q \ge 0$ in $\mathbb{R}$, every $q$-factorial $[n]_q!$ is nonnegative. -/
theorem qFactorial_nonneg {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : 0 ≤ qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFactorial_succ]
    exact mul_nonneg ih (qInt_nonneg hq (n + 1))

/-- For $q > 0$ in $\mathbb{R}$, every $q$-factorial $[n]_q!$ is strictly positive. -/
theorem qFactorial_pos {q : ℝ} (hq : 0 < q) (n : ℕ) : 0 < qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFactorial_succ]
    exact mul_pos ih (qInt_pos hq (Nat.succ_pos n))

/-- For $q \ge 0$ in $\mathbb{R}$, every Gaussian $q$-binomial coefficient $\binom{n}{k}_q$ is
nonnegative. -/
theorem qBinom_nonneg {q : ℝ} (hq : 0 ≤ q) (n k : ℕ) : 0 ≤ qBinom q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinom_succ_succ]
      exact add_nonneg (mul_nonneg (pow_nonneg hq (k + 1)) (ih (k + 1))) (ih k)

/-- For $q > 0$ in $\mathbb{R}$ and $k \le n$, the Gaussian $q$-binomial coefficient
$\binom{n}{k}_q$ is strictly positive. -/
theorem qBinom_pos {q : ℝ} (hq : 0 < q) {n k : ℕ} (h : k ≤ n) : 0 < qBinom q n k := by
  have hfac := qBinom_mul_qFactorial q h
  have hden : 0 < qFactorial q k * qFactorial q (n - k) :=
    mul_pos (qFactorial_pos hq k) (qFactorial_pos hq (n - k))
  have hnum : 0 < qBinom q n k * (qFactorial q k * qFactorial q (n - k)) := by
    rw [hfac]
    exact qFactorial_pos hq n
  exact pos_of_mul_pos_left hnum hden.le

/-! ### Elementary product bounds on $(0, 1)$ and $(q^{n_1}; q^{-1})_{k_1}$ -/

/-- If $x_i \in [0, 1]$ for every $i \in s$, then $\prod_{i \in s} (1 - x_i) \in [0, 1]$. -/
theorem prod_one_sub_mem_Icc {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    0 ≤ ∏ i ∈ s, (1 - x i) ∧ ∏ i ∈ s, (1 - x i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hxa : 0 ≤ x a ∧ x a ≤ 1 := hx a (Finset.mem_insert_self a t)
    obtain ⟨h0, h1⟩ := ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha]
    refine ⟨mul_nonneg (sub_nonneg.mpr hxa.2) h0, ?_⟩
    calc
      (1 - x a) * ∏ i ∈ t, (1 - x i) ≤ 1 * 1 :=
        mul_le_mul (sub_le_self 1 hxa.1) h1 h0 zero_le_one
      _ = 1 := one_mul 1

/-- If $x_i \in [0, 1]$ for every $i \in s$, then $0 \le \prod_{i \in s} (1 - x_i)$. -/
theorem prod_one_sub_nonneg {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    0 ≤ ∏ i ∈ s, (1 - x i) :=
  (prod_one_sub_mem_Icc s hx).1

/-- If $x_i \in [0, 1]$ for every $i \in s$, then $\prod_{i \in s} (1 - x_i) \le 1$. -/
theorem prod_one_sub_le_one {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    ∏ i ∈ s, (1 - x i) ≤ 1 :=
  (prod_one_sub_mem_Icc s hx).2

/-- Weierstrass product inequality: for $x_i \in [0, 1]$ on a finite index set $s$,
$1 - \prod_{i \in s} (1 - x_i) \le \sum_{i \in s} x_i$. -/
theorem one_sub_prod_one_sub_le_sum {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∏ i ∈ s, (1 - x i) ≤ ∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hxa : 0 ≤ x a ∧ x a ≤ 1 := hx a (Finset.mem_insert_self a t)
    have hxt : ∀ i ∈ t, 0 ≤ x i ∧ x i ≤ 1 := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    have hpt : ∏ i ∈ t, (1 - x i) ≤ 1 := (prod_one_sub_mem_Icc t hxt).2
    have iht : 1 - ∏ i ∈ t, (1 - x i) ≤ ∑ i ∈ t, x i := ih hxt
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hmul : 0 ≤ x a * (1 - ∏ i ∈ t, (1 - x i)) :=
      mul_nonneg hxa.1 (sub_nonneg.mpr hpt)
    linarith

/-- For $q \in (0, 1)$ and $k \le n$, each factor $1 - q^{n - i}$ ($0 \le i < k$) is at least
$1 - q$, giving $(1 - q)^k \le \prod_{i = 0}^{k - 1} (1 - q^{n - i})$. -/
theorem one_sub_pow_le_prod_one_sub_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k n : ℕ}
    (hkn : k ≤ n) :
    (1 - q) ^ k ≤ ∏ i ∈ Finset.range k, (1 - q ^ (n - i)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Finset.prod_range_succ]
    have hm_le : m ≤ n := Nat.le_of_succ_le hkn
    have hpow : q ^ (n - m) ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    rw [pow_one] at hpow
    have hfac : 1 - q ≤ 1 - q ^ (n - m) := by linarith
    exact mul_le_mul (ih hm_le) hfac (sub_nonneg.mpr hq1.le)
      (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le))

/-- For $q \in (0, 1)$ and $k \le n$, the product $\prod_{i = 0}^{k - 1} (1 - q^{n - i})$ is
strictly positive. -/
theorem prod_one_sub_pow_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k n : ℕ} (hkn : k ≤ n) :
    0 < ∏ i ∈ Finset.range k, (1 - q ^ (n - i)) :=
  lt_of_lt_of_le (pow_pos (sub_pos.mpr hq1) k) (one_sub_pow_le_prod_one_sub_pow hq0 hq1 hkn)

/-- For $q \in [0, 1]$ and all $k, n \in \mathbb{N}$,
$\prod_{i = 0}^{k - 1} (1 - q^{n - i}) \le 1$. -/
theorem prod_one_sub_pow_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k n : ℕ) :
    ∏ i ∈ Finset.range k, (1 - q ^ (n - i)) ≤ 1 :=
  (prod_one_sub_mem_Icc (Finset.range k)
    (fun i _ ↦ ⟨pow_nonneg hq0 (n - i), pow_le_one₀ hq0 hq1⟩)).2

/-- For $q \ne 0$ in $\mathbb{R}$, the finite $q$-Pochhammer symbol $(q^{n_1}; q^{-1})_{k_1}$
equals $\prod_{i = 0}^{k_1 - 1} (1 - q^{n_1 - i})$ with integer exponents. -/
theorem qPochhammer_pow_inv_eq_prod_zpow {q : ℝ} (hq : q ≠ 0) (n₁ k₁ : ℕ) :
    qPochhammer (q ^ n₁) q⁻¹ k₁ = ∏ i ∈ Finset.range k₁, (1 - q ^ ((n₁ : ℤ) - i)) := by
  rw [qPochhammer_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

/-- For $q \ne 0$ in $\mathbb{R}$ and $k_1 \le n_1$, $(q^{n_1}; q^{-1})_{k_1}$ equals the natural
power product $\prod_{i = 0}^{k_1 - 1} (1 - q^{n_1 - i})$. -/
theorem qPochhammer_pow_inv_eq_prod_sub {q : ℝ} (hq : q ≠ 0) {n₁ k₁ : ℕ} (hk : k₁ ≤ n₁) :
    qPochhammer (q ^ n₁) q⁻¹ k₁ = ∏ i ∈ Finset.range k₁, (1 - q ^ (n₁ - i)) := by
  rw [qPochhammer_pow_inv_eq_prod_zpow hq]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n₁ := (Finset.mem_range.mp hi).le.trans hk
  rw [← Nat.cast_sub hi_le, zpow_natCast]

/-- For $q \ne 0$ in $\mathbb{R}$ and $n_1 < k_1$, the $i = n_1$ factor of
$(q^{n_1}; q^{-1})_{k_1}$ vanishes, so $(q^{n_1}; q^{-1})_{k_1} = 0$. -/
theorem qPochhammer_pow_inv_eq_zero_of_lt {q : ℝ} (hq : q ≠ 0) {n₁ k₁ : ℕ} (hlt : n₁ < k₁) :
    qPochhammer (q ^ n₁) q⁻¹ k₁ = 0 := by
  rw [qPochhammer_pow_inv_eq_prod_zpow hq]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hlt) ?_
  simp

/-- For $q \in (0, 1)$ and all $n_1, k_1 \in \mathbb{N}$, $(q^{n_1}; q^{-1})_{k_1} \ge 0$. -/
theorem qPochhammer_pow_inv_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n₁ k₁ : ℕ) :
    0 ≤ qPochhammer (q ^ n₁) q⁻¹ k₁ := by
  rcases le_or_gt k₁ n₁ with hle | hlt
  · rw [qPochhammer_pow_inv_eq_prod_sub hq0.ne' hle]
    exact (prod_one_sub_pow_pos hq0 hq1 hle).le
  · rw [qPochhammer_pow_inv_eq_zero_of_lt hq0.ne' hlt]

/-- For $q \in (0, 1)$ and all $n_1, k_1 \in \mathbb{N}$, $(q^{n_1}; q^{-1})_{k_1} \le 1$. -/
theorem qPochhammer_pow_inv_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n₁ k₁ : ℕ) :
    qPochhammer (q ^ n₁) q⁻¹ k₁ ≤ 1 := by
  rcases le_or_gt k₁ n₁ with hle | hlt
  · rw [qPochhammer_pow_inv_eq_prod_sub hq0.ne' hle]
    exact prod_one_sub_pow_le_one hq0.le hq1.le k₁ n₁
  · rw [qPochhammer_pow_inv_eq_zero_of_lt hq0.ne' hlt]
    exact zero_le_one

/-- For $q \in (0, 1)$ and $k \le n_1$, $(1 - q)^k \le (q^{n_1}; q^{-1})_k$. -/
theorem one_sub_pow_le_qPochhammer_pow_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n₁ k : ℕ}
    (hk : k ≤ n₁) :
    (1 - q) ^ k ≤ qPochhammer (q ^ n₁) q⁻¹ k := by
  rw [qPochhammer_pow_inv_eq_prod_sub hq0.ne' hk]
  exact one_sub_pow_le_prod_one_sub_pow hq0 hq1 hk

/-- For $q \in (0, 1)$ and $k \le n_1$, $(q^{n_1}; q^{-1})_k$ is strictly positive. -/
theorem qPochhammer_pow_inv_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n₁ k : ℕ} (hk : k ≤ n₁) :
    0 < qPochhammer (q ^ n₁) q⁻¹ k :=
  lt_of_lt_of_le (pow_pos (sub_pos.mpr hq1) k) (one_sub_pow_le_qPochhammer_pow_inv hq0 hq1 hk)

/-! ### Exact $q$-binomial ratio identities -/

/-- Guarded Gaussian $q$-binomial ratio $\binom{n - k}{n_1 - k_1}_q / \binom{n}{n_1}_q$ over
$\mathbb{R}$, returning $0$ when $n_1 < k_1$ so natural-number subtraction is never evaluated out
of range. -/
noncomputable def guardedQBinomRatio (q : ℝ) (n n₁ k k₁ : ℕ) : ℝ :=
  (if k₁ ≤ n₁ then qBinom q (n - k) (n₁ - k₁) else 0) / qBinom q n n₁

/-- Explicit unfolding of `Papers.arxiv_2506_01176.guardedQBinomRatio`. -/
lemma guardedQBinomRatio_def (q : ℝ) (n n₁ k k₁ : ℕ) :
    guardedQBinomRatio q n n₁ k k₁ =
      (if k₁ ≤ n₁ then qBinom q (n - k) (n₁ - k₁) else 0) / qBinom q n n₁ := rfl

@[simp, grind =]
lemma guardedQBinomRatio_of_lt (q : ℝ) (n k : ℕ) {n₁ k₁ : ℕ} (h : n₁ < k₁) :
    guardedQBinomRatio q n n₁ k k₁ = 0 := by
  simp [guardedQBinomRatio_def, not_le.mpr h]

/-- For $k_1 \le n_1$, `Papers.arxiv_2506_01176.guardedQBinomRatio` reduces to
$\binom{n - k}{n_1 - k_1}_q / \binom{n}{n_1}_q$. -/
lemma guardedQBinomRatio_of_le (q : ℝ) (n k : ℕ) {n₁ k₁ : ℕ} (h : k₁ ≤ n₁) :
    guardedQBinomRatio q n n₁ k k₁ = qBinom q (n - k) (n₁ - k₁) / qBinom q n n₁ := by
  simp [guardedQBinomRatio_def, h]

/-- When $n_1 < k_1$ and $q \ne 0$, both `Papers.arxiv_2506_01176.guardedQBinomRatio` and
$(q^{n_1}; q^{-1})_{k_1}$ vanish, so their difference is $0$. -/
theorem guardedQBinomRatio_sub_qPochhammer_of_lt {q : ℝ} (hq : q ≠ 0) (n k : ℕ) {n₁ k₁ : ℕ}
    (hlt : n₁ < k₁) :
    guardedQBinomRatio q n n₁ k k₁ - qPochhammer (q ^ n₁) q⁻¹ k₁ = 0 := by
  rw [guardedQBinomRatio_of_lt q n k hlt, qPochhammer_pow_inv_eq_zero_of_lt hq hlt, sub_zero]

/-- When $k_1 \le n_1$ and $n - k < n_1 - k_1$, $\binom{n - k}{n_1 - k_1}_q = 0$, so
`Papers.arxiv_2506_01176.guardedQBinomRatio` vanishes. -/
theorem guardedQBinomRatio_eq_zero_of_sub_lt (q : ℝ) {n n₁ k k₁ : ℕ} (hk₁ : k₁ ≤ n₁)
    (hsub : n - k < n₁ - k₁) :
    guardedQBinomRatio q n n₁ k k₁ = 0 := by
  rw [guardedQBinomRatio_of_le q n k hk₁, qBinom_eq_zero_of_lt q hsub, zero_div]

/-- When $n_1 \le n$, $k_1 \le k$, $k_1 \le n_1$, and $n - k < n_1 - k_1$, the index
$i = n - n_1 < k - k_1$ annihilates $\prod_{i = 0}^{k - k_1 - 1} (1 - q^{n - n_1 - i})$. -/
theorem prod_one_sub_zpow_sub_eq_zero_of_sub_lt (q : ℝ) {n n₁ k k₁ : ℕ} (hn₁ : n₁ ≤ n)
    (hk₁ : k₁ ≤ k) (hk₁n₁ : k₁ ≤ n₁) (hsub : n - k < n₁ - k₁) :
    ∏ i ∈ Finset.range (k - k₁), (1 - q ^ ((n : ℤ) - n₁ - i)) = 0 := by
  have hi_mem : n - n₁ ∈ Finset.range (k - k₁) := Finset.mem_range.mpr (by omega)
  refine Finset.prod_eq_zero hi_mem ?_
  have hexp : (n : ℤ) - n₁ - ((n - n₁ : ℕ) : ℤ) = 0 := by omega
  rw [hexp, zpow_zero, sub_self]

private lemma one_sub_pow_mul_qFactorial_add (q : ℝ) (a d : ℕ) :
    (1 - q) ^ d * qFactorial q (a + d) =
      qFactorial q a * ∏ j ∈ Finset.range d, (1 - q ^ (a + 1 + j)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hadd : a + (d + 1) = (a + d) + 1 := by omega
    rw [hadd, qFactorial_succ, pow_succ, Finset.prod_range_succ]
    calc
      (1 - q) ^ d * (1 - q) * (qFactorial q (a + d) * qInt q (a + d + 1))
        = ((1 - q) ^ d * qFactorial q (a + d)) * ((1 - q) * qInt q (a + d + 1)) := by ring
      _ = (qFactorial q a * ∏ j ∈ Finset.range d, (1 - q ^ (a + 1 + j))) *
            (1 - q ^ (a + 1 + d)) := by
          rw [ih, one_sub_mul_qInt, show a + d + 1 = a + 1 + d by omega]
      _ = qFactorial q a *
            ((∏ j ∈ Finset.range d, (1 - q ^ (a + 1 + j))) * (1 - q ^ (a + 1 + d))) := by ring

/-- Falling $q$-factorial product identity: for $d \le m$ in $\mathbb{N}$ and $q \in \mathbb{R}$,
$(1 - q)^d [m]_q! = [m - d]_q! \prod_{i = 0}^{d - 1} (1 - q^{m - i})$. -/
theorem one_sub_pow_mul_qFactorial_eq (q : ℝ) {m d : ℕ} (hd : d ≤ m) :
    (1 - q) ^ d * qFactorial q m =
      qFactorial q (m - d) * ∏ i ∈ Finset.range d, (1 - q ^ (m - i)) := by
  have hm : m - d + d = m := Nat.sub_add_cancel hd
  calc
    (1 - q) ^ d * qFactorial q m
      = (1 - q) ^ d * qFactorial q (m - d + d) := by rw [hm]
    _ = qFactorial q (m - d) * ∏ j ∈ Finset.range d, (1 - q ^ (m - d + 1 + j)) :=
        one_sub_pow_mul_qFactorial_add q (m - d) d
    _ = qFactorial q (m - d) * ∏ i ∈ Finset.range d, (1 - q ^ (m - i)) := by
        congr 1
        rw [← Finset.prod_range_reflect (fun j ↦ 1 - q ^ (m - d + 1 + j)) d]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hi_lt : i < d := Finset.mem_range.mp hi
        congr 2
        omega

/-- Master exact $q$-binomial ratio identity: for $q \in (0, 1)$, $n_1 \le n$, $k \le n$, and
$k_1 \le k$,
$\mathrm{guardedQBinomRatio}(q, n, n_1, k, k_1) =
(q^{n_1}; q^{-1})_{k_1} \prod_{i = 0}^{k - k_1 - 1} (1 - q^{n - n_1 - i}) /
\prod_{i = 0}^{k - 1} (1 - q^{n - i})$. -/
theorem guardedQBinomRatio_eq_qPochhammer_mul_prod_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {n n₁ k k₁ : ℕ} (hn₁ : n₁ ≤ n) (hk : k ≤ n) (hk₁ : k₁ ≤ k) :
    guardedQBinomRatio q n n₁ k k₁ =
      qPochhammer (q ^ n₁) q⁻¹ k₁ *
        (∏ i ∈ Finset.range (k - k₁), (1 - q ^ ((n : ℤ) - n₁ - i))) /
        ∏ i ∈ Finset.range k, (1 - q ^ (n - i)) := by
  rcases lt_or_ge n₁ k₁ with hlt | hk₁n₁
  · rw [guardedQBinomRatio_of_lt q n k hlt, qPochhammer_pow_inv_eq_zero_of_lt hq0.ne' hlt,
      zero_mul, zero_div]
  · rcases lt_or_ge (n - k) (n₁ - k₁) with hsub_lt | hsub_le
    · rw [guardedQBinomRatio_eq_zero_of_sub_lt q hk₁n₁ hsub_lt,
        prod_one_sub_zpow_sub_eq_zero_of_sub_lt q hn₁ hk₁ hk₁n₁ hsub_lt, mul_zero, zero_div]
    · have hkk₁ : k - k₁ ≤ n - n₁ := by omega
      have hprod_cast :
          ∏ i ∈ Finset.range (k - k₁), (1 - q ^ ((n : ℤ) - n₁ - i)) =
            ∏ i ∈ Finset.range (k - k₁), (1 - q ^ (n - n₁ - i)) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hi_lt : i < k - k₁ := Finset.mem_range.mp hi
        have hexp : (n : ℤ) - n₁ - i = ((n - n₁ - i : ℕ) : ℤ) := by omega
        rw [hexp, zpow_natCast]
      rw [guardedQBinomRatio_of_le q n k hk₁n₁, hprod_cast]
      have hden_qb : qBinom q n n₁ ≠ 0 := (qBinom_pos hq0 hn₁).ne'
      have hden_pr : ∏ i ∈ Finset.range k, (1 - q ^ (n - i)) ≠ 0 :=
        (prod_one_sub_pow_pos hq0 hq1 hk).ne'
      have hfn₁ : qFactorial q (n₁ - k₁) ≠ 0 := (qFactorial_pos hq0 _).ne'
      have hfnn₁ : qFactorial q (n - k - (n₁ - k₁)) ≠ 0 := (qFactorial_pos hq0 _).ne'
      have hqb1 := qBinom_mul_qFactorial q hn₁
      have hqb2 := qBinom_mul_qFactorial q hsub_le
      have hfac_n := one_sub_pow_mul_qFactorial_eq q hk
      have hfac_n₁ := one_sub_pow_mul_qFactorial_eq q hk₁n₁
      rw [← qPochhammer_pow_inv_eq_prod_sub hq0.ne' hk₁n₁] at hfac_n₁
      have hfac_nn₁ := one_sub_pow_mul_qFactorial_eq q hkk₁
      have hsub_eq : n - n₁ - (k - k₁) = n - k - (n₁ - k₁) := by omega
      rw [hsub_eq] at hfac_nn₁
      have hpow_split : (1 - q) ^ k = (1 - q) ^ k₁ * (1 - q) ^ (k - k₁) := by
        rw [← pow_add, Nat.add_sub_of_le hk₁]
      rw [div_eq_div_iff hden_qb hden_pr]
      apply mul_left_cancel₀ (mul_ne_zero hfn₁ hfnn₁)
      calc
        qFactorial q (n₁ - k₁) * qFactorial q (n - k - (n₁ - k₁)) *
            (qBinom q (n - k) (n₁ - k₁) * ∏ i ∈ Finset.range k, (1 - q ^ (n - i)))
          = (qBinom q (n - k) (n₁ - k₁) *
              (qFactorial q (n₁ - k₁) * qFactorial q (n - k - (n₁ - k₁)))) *
              ∏ i ∈ Finset.range k, (1 - q ^ (n - i)) := by ring
        _ = (1 - q) ^ k * qFactorial q n := by rw [hqb2, ← hfac_n]
        _ = (1 - q) ^ k * (qBinom q n n₁ * (qFactorial q n₁ * qFactorial q (n - n₁))) := by
            rw [← hqb1]
        _ = qBinom q n n₁ *
              (((1 - q) ^ k₁ * qFactorial q n₁) *
                ((1 - q) ^ (k - k₁) * qFactorial q (n - n₁))) := by
            rw [hpow_split]
            ring
        _ = qBinom q n n₁ *
              ((qFactorial q (n₁ - k₁) * qPochhammer (q ^ n₁) q⁻¹ k₁) *
                (qFactorial q (n - k - (n₁ - k₁)) *
                  ∏ i ∈ Finset.range (k - k₁), (1 - q ^ (n - n₁ - i)))) := by
            rw [hfac_n₁, hfac_nn₁]
        _ = qFactorial q (n₁ - k₁) * qFactorial q (n - k - (n₁ - k₁)) *
              (qPochhammer (q ^ n₁) q⁻¹ k₁ *
                (∏ i ∈ Finset.range (k - k₁), (1 - q ^ (n - n₁ - i))) * qBinom q n n₁) := by
            ring

/-- Diagonal ($k_1 = k$) exact deviation identity: for $q \in (0, 1)$, $n_1 \le n$, and
$k \le n$,
$|\mathrm{guardedQBinomRatio}(q, n, n_1, k, k) - (q^{n_1}; q^{-1})_k| =
(q^{n_1}; q^{-1})_k \frac{1 - \prod_{i = 0}^{k - 1} (1 - q^{n - i})}
{\prod_{i = 0}^{k - 1} (1 - q^{n - i})}$. -/
theorem abs_guardedQBinomRatio_self_sub_qPochhammer {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {n n₁ k : ℕ} (hn₁ : n₁ ≤ n) (hk : k ≤ n) :
    |guardedQBinomRatio q n n₁ k k - qPochhammer (q ^ n₁) q⁻¹ k| =
      qPochhammer (q ^ n₁) q⁻¹ k *
        ((1 - ∏ i ∈ Finset.range k, (1 - q ^ (n - i))) /
          ∏ i ∈ Finset.range k, (1 - q ^ (n - i))) := by
  have hrat := guardedQBinomRatio_eq_qPochhammer_mul_prod_div hq0 hq1 hn₁ hk le_rfl
  rw [Nat.sub_self, Finset.range_zero, Finset.prod_empty, mul_one] at hrat
  have hp_pos : 0 < ∏ i ∈ Finset.range k, (1 - q ^ (n - i)) := prod_one_sub_pow_pos hq0 hq1 hk
  have hp_le : ∏ i ∈ Finset.range k, (1 - q ^ (n - i)) ≤ 1 :=
    prod_one_sub_pow_le_one hq0.le hq1.le k n
  have hpoch_nn : 0 ≤ qPochhammer (q ^ n₁) q⁻¹ k := qPochhammer_pow_inv_nonneg hq0 hq1 n₁ k
  have hdiff :
      guardedQBinomRatio q n n₁ k k - qPochhammer (q ^ n₁) q⁻¹ k =
        qPochhammer (q ^ n₁) q⁻¹ k *
          ((1 - ∏ i ∈ Finset.range k, (1 - q ^ (n - i))) /
            ∏ i ∈ Finset.range k, (1 - q ^ (n - i))) := by
    rw [hrat]
    have hp_ne : ∏ i ∈ Finset.range k, (1 - q ^ (n - i)) ≠ 0 := hp_pos.ne'
    field_simp [hp_ne]
  rw [hdiff, abs_of_nonneg]
  exact mul_nonneg hpoch_nn (div_nonneg (sub_nonneg.mpr hp_le) hp_pos.le)

/-- Off-diagonal ($k_1 < k$) weighted deviation identity: for $q \in (0, 1)$, $n_1 \le n$,
$k \le n$, and $k_1 < k$, multiplying
$|\mathrm{guardedQBinomRatio}(q, n, n_1, k, k_1) - (q^{n_1}; q^{-1})_{k_1}|$ by
$q^{(n_1 - k_1)(k - k_1)}$ yields
$q^{(n_1 - k_1)(k - k_1)} (q^{n_1}; q^{-1})_{k_1}
\frac{|\prod_{i = 0}^{k - k_1 - 1} (1 - q^{n - n_1 - i}) - \prod_{i = 0}^{k - 1} (1 - q^{n - i})|}
{\prod_{i = 0}^{k - 1} (1 - q^{n - i})}$. -/
theorem zpow_mul_abs_guardedQBinomRatio_sub_qPochhammer {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {n n₁ k k₁ : ℕ} (hn₁ : n₁ ≤ n) (hk : k ≤ n) (hk₁ : k₁ < k) :
    q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) *
        |guardedQBinomRatio q n n₁ k k₁ - qPochhammer (q ^ n₁) q⁻¹ k₁| =
      q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) * qPochhammer (q ^ n₁) q⁻¹ k₁ *
        (|(∏ i ∈ Finset.range (k - k₁), (1 - q ^ ((n : ℤ) - n₁ - i))) -
            ∏ i ∈ Finset.range k, (1 - q ^ (n - i))| /
          ∏ i ∈ Finset.range k, (1 - q ^ (n - i))) := by
  have hrat := guardedQBinomRatio_eq_qPochhammer_mul_prod_div hq0 hq1 hn₁ hk hk₁.le
  have hp_pos : 0 < ∏ i ∈ Finset.range k, (1 - q ^ (n - i)) := prod_one_sub_pow_pos hq0 hq1 hk
  have hpoch_nn : 0 ≤ qPochhammer (q ^ n₁) q⁻¹ k₁ := qPochhammer_pow_inv_nonneg hq0 hq1 n₁ k₁
  have hdiff :
      guardedQBinomRatio q n n₁ k k₁ - qPochhammer (q ^ n₁) q⁻¹ k₁ =
        qPochhammer (q ^ n₁) q⁻¹ k₁ *
          (((∏ i ∈ Finset.range (k - k₁), (1 - q ^ ((n : ℤ) - n₁ - i))) -
              ∏ i ∈ Finset.range k, (1 - q ^ (n - i))) /
            ∏ i ∈ Finset.range k, (1 - q ^ (n - i))) := by
    rw [hrat]
    have hp_ne : ∏ i ∈ Finset.range k, (1 - q ^ (n - i)) ≠ 0 := hp_pos.ne'
    field_simp [hp_ne]
  rw [hdiff, abs_mul, abs_of_nonneg hpoch_nn, abs_div, abs_of_pos hp_pos, mul_assoc]

/-! ### Uniform $O(q^n)$ rate upper bounds -/

/-- Explicit $(q, k, k_1)$-term constant bounding the $k_1$-summand coefficient of $q^n$ uniformly
in $n_1 \le n$. -/
noncomputable def qRateTermConst (q : ℝ) (k k₁ : ℕ) : ℝ :=
  if k₁ = k then
    (∑ i ∈ Finset.range k, q ^ (-(i : ℤ))) / (1 - q) ^ k
  else
    max (∑ i ∈ Finset.range k, q ^ (-(i : ℤ)))
      (∑ i ∈ Finset.range (k - k₁), q ^ ((k₁ : ℤ) * ((k₁ : ℤ) - k) - i)) / (1 - q) ^ k

/-- Explicit unfolding of `Papers.arxiv_2506_01176.qRateTermConst`. -/
lemma qRateTermConst_def (q : ℝ) (k k₁ : ℕ) :
    qRateTermConst q k k₁ =
      if k₁ = k then
        (∑ i ∈ Finset.range k, q ^ (-(i : ℤ))) / (1 - q) ^ k
      else
        max (∑ i ∈ Finset.range k, q ^ (-(i : ℤ)))
          (∑ i ∈ Finset.range (k - k₁), q ^ ((k₁ : ℤ) * ((k₁ : ℤ) - k) - i)) / (1 - q) ^ k := rfl

@[simp, grind =]
lemma qRateTermConst_self (q : ℝ) (k : ℕ) :
    qRateTermConst q k k = (∑ i ∈ Finset.range k, q ^ (-(i : ℤ))) / (1 - q) ^ k := by
  simp [qRateTermConst_def]

/-- Off-diagonal evaluation of `Papers.arxiv_2506_01176.qRateTermConst` when $k_1 \ne k$. -/
lemma qRateTermConst_of_ne (q : ℝ) {k k₁ : ℕ} (h : k₁ ≠ k) :
    qRateTermConst q k k₁ =
      max (∑ i ∈ Finset.range k, q ^ (-(i : ℤ)))
        (∑ i ∈ Finset.range (k - k₁), q ^ ((k₁ : ℤ) * ((k₁ : ℤ) - k) - i)) / (1 - q) ^ k := by
  rw [qRateTermConst_def]
  split_ifs with heq
  · exact absurd heq h
  · rfl

/-- For $q \in (0, 1)$, `Papers.arxiv_2506_01176.qRateTermConst` is nonnegative for all
$k, k_1$. -/
theorem qRateTermConst_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k k₁ : ℕ) :
    0 ≤ qRateTermConst q k k₁ := by
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k, q ^ (-(i : ℤ)) :=
    Finset.sum_nonneg fun i _ ↦ zpow_nonneg hq0.le _
  have hden_pos : 0 < (1 - q) ^ k := pow_pos (sub_pos.mpr hq1) k
  rw [qRateTermConst_def]
  split_ifs
  · exact div_nonneg hsum_nn hden_pos.le
  · exact div_nonneg (le_trans hsum_nn (le_max_left _ _)) hden_pos.le

/-- Explicit constant $c_k(q) = \sum_{k_1 = 0}^k \binom{k}{k_1}_q \, c_{k, k_1}(q)$ depending only
on $q$ and $k$ for the finite $q$-de Finetti $O(q^n)$ bound. -/
noncomputable def qFiniteRateConst (q : ℝ) (k : ℕ) : ℝ :=
  ∑ k₁ ∈ Finset.range (k + 1), qBinom q k k₁ * qRateTermConst q k k₁

/-- Explicit unfolding of `Papers.arxiv_2506_01176.qFiniteRateConst`. -/
lemma qFiniteRateConst_def (q : ℝ) (k : ℕ) :
    qFiniteRateConst q k = ∑ k₁ ∈ Finset.range (k + 1), qBinom q k k₁ * qRateTermConst q k k₁ := rfl

@[simp, grind =]
lemma qFiniteRateConst_zero (q : ℝ) : qFiniteRateConst q 0 = 0 := by
  simp [qFiniteRateConst_def]

/-- For $q \in (0, 1)$ and every $k \in \mathbb{N}$, `Papers.arxiv_2506_01176.qFiniteRateConst`
is nonnegative. -/
theorem qFiniteRateConst_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    0 ≤ qFiniteRateConst q k := by
  rw [qFiniteRateConst_def]
  exact Finset.sum_nonneg fun k₁ _ ↦
    mul_nonneg (qBinom_nonneg hq0.le k k₁) (qRateTermConst_nonneg hq0 hq1 k k₁)

private lemma sum_pow_sub_eq_sum_zpow_neg_mul_pow {q : ℝ} (hq : q ≠ 0) {k n : ℕ} (hk : k ≤ n) :
    ∑ i ∈ Finset.range k, q ^ (n - i) = (∑ i ∈ Finset.range k, q ^ (-(i : ℤ))) * q ^ n := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n := (Finset.mem_range.mp hi).le.trans hk
  rw [← zpow_natCast q (n - i), ← zpow_natCast q n, ← zpow_add₀ hq, Nat.cast_sub hi_le]
  congr 1
  ring

private lemma one_sub_prod_pow_sub_div_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k n : ℕ}
    (hk : k ≤ n) :
    (1 - ∏ i ∈ Finset.range k, (1 - q ^ (n - i))) /
        (∏ i ∈ Finset.range k, (1 - q ^ (n - i))) ≤
      ((∑ i ∈ Finset.range k, q ^ (-(i : ℤ))) / (1 - q) ^ k) * q ^ n := by
  have hp_le : ∏ i ∈ Finset.range k, (1 - q ^ (n - i)) ≤ 1 :=
    prod_one_sub_pow_le_one hq0.le hq1.le k n
  have hp_low : (1 - q) ^ k ≤ ∏ i ∈ Finset.range k, (1 - q ^ (n - i)) :=
    one_sub_pow_le_prod_one_sub_pow hq0 hq1 hk
  have h1q_pos : 0 < (1 - q) ^ k := pow_pos (sub_pos.mpr hq1) k
  have hw : 1 - ∏ i ∈ Finset.range k, (1 - q ^ (n - i)) ≤ ∑ i ∈ Finset.range k, q ^ (n - i) :=
    one_sub_prod_one_sub_le_sum (Finset.range k)
      (fun i _ ↦ ⟨pow_nonneg hq0.le (n - i), pow_le_one₀ hq0.le hq1.le⟩)
  calc
    (1 - ∏ i ∈ Finset.range k, (1 - q ^ (n - i))) /
        (∏ i ∈ Finset.range k, (1 - q ^ (n - i)))
      ≤ (1 - ∏ i ∈ Finset.range k, (1 - q ^ (n - i))) / (1 - q) ^ k :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hp_le) h1q_pos hp_low
    _ ≤ (∑ i ∈ Finset.range k, q ^ (n - i)) / (1 - q) ^ k :=
        div_le_div_of_nonneg_right hw h1q_pos.le
    _ = ((∑ i ∈ Finset.range k, q ^ (-(i : ℤ))) / (1 - q) ^ k) * q ^ n := by
        rw [sum_pow_sub_eq_sum_zpow_neg_mul_pow hq0.ne' hk, mul_div_right_comm]

private lemma prod_one_sub_zpow_sub_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {n n₁ k k₁ : ℕ} (hn₁ : n₁ ≤ n) (hk₁ : k₁ ≤ k) :
    ∏ i ∈ Finset.range (k - k₁), (1 - q ^ ((n : ℤ) - n₁ - i)) ≤ 1 ∧
      1 - ∏ i ∈ Finset.range (k - k₁), (1 - q ^ ((n : ℤ) - n₁ - i)) ≤
        ∑ i ∈ Finset.range (k - k₁), q ^ ((n : ℤ) - n₁ - i) := by
  rcases le_or_gt (k - k₁) (n - n₁) with hle | hgt
  · have hmem : ∀ i ∈ Finset.range (k - k₁),
        0 ≤ q ^ ((n : ℤ) - n₁ - i) ∧ q ^ ((n : ℤ) - n₁ - i) ≤ 1 := by
      intro i hi
      have hi_lt : i < k - k₁ := Finset.mem_range.mp hi
      have hexp : (n : ℤ) - n₁ - i = ((n - n₁ - i : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast]
      exact ⟨pow_nonneg hq0.le _, pow_le_one₀ hq0.le hq1.le⟩
    exact ⟨(prod_one_sub_mem_Icc (Finset.range (k - k₁)) hmem).2,
      one_sub_prod_one_sub_le_sum (Finset.range (k - k₁)) hmem⟩
  · have hi_mem : n - n₁ ∈ Finset.range (k - k₁) := Finset.mem_range.mpr hgt
    have hexp0 : (n : ℤ) - n₁ - ((n - n₁ : ℕ) : ℤ) = 0 := by omega
    have hprod0 : ∏ i ∈ Finset.range (k - k₁), (1 - q ^ ((n : ℤ) - n₁ - i)) = 0 := by
      refine Finset.prod_eq_zero hi_mem ?_
      rw [hexp0, zpow_zero, sub_self]
    rw [hprod0, sub_zero]
    refine ⟨zero_le_one, ?_⟩
    have hsingle :
        q ^ ((n : ℤ) - n₁ - ((n - n₁ : ℕ) : ℤ)) ≤
          ∑ i ∈ Finset.range (k - k₁), q ^ ((n : ℤ) - n₁ - i) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ q ^ ((n : ℤ) - n₁ - i))
        (fun i _ ↦ zpow_nonneg hq0.le _) hi_mem
    rwa [hexp0, zpow_zero] at hsingle

/-- Termwise uniform $O(q^n)$ bound: for $q \in (0, 1)$, $n_1 \le n$, $k \le n$, and
$k_1 \le k$,
$q^{(n_1 - k_1)(k - k_1)} |\mathrm{guardedQBinomRatio}(q, n, n_1, k, k_1) -
(q^{n_1}; q^{-1})_{k_1}| \le c_{k, k_1}(q) \, q^n$. -/
theorem zpow_mul_abs_guardedQBinomRatio_sub_qPochhammer_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {n n₁ k k₁ : ℕ} (hn₁ : n₁ ≤ n) (hk : k ≤ n) (hk₁ : k₁ ≤ k) :
    q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) *
        |guardedQBinomRatio q n n₁ k k₁ - qPochhammer (q ^ n₁) q⁻¹ k₁| ≤
      qRateTermConst q k k₁ * q ^ n := by
  rcases lt_or_ge n₁ k₁ with hlt | hk₁n₁
  · rw [guardedQBinomRatio_sub_qPochhammer_of_lt hq0.ne' n k hlt, abs_zero, mul_zero]
    exact mul_nonneg (qRateTermConst_nonneg hq0 hq1 k k₁) (pow_nonneg hq0.le n)
  · rcases eq_or_lt_of_le hk₁ with rfl | hk₁_lt
    · rw [sub_self, mul_zero, zpow_zero, one_mul,
        abs_guardedQBinomRatio_self_sub_qPochhammer hq0 hq1 hn₁ hk, qRateTermConst_self]
      have hpoch_le : qPochhammer (q ^ n₁) q⁻¹ k₁ ≤ 1 := qPochhammer_pow_inv_le_one hq0 hq1 n₁ k₁
      have hdiv_nn :
          0 ≤ (1 - ∏ i ∈ Finset.range k₁, (1 - q ^ (n - i))) /
            ∏ i ∈ Finset.range k₁, (1 - q ^ (n - i)) :=
        div_nonneg (sub_nonneg.mpr (prod_one_sub_pow_le_one hq0.le hq1.le k₁ n))
          (prod_one_sub_pow_pos hq0 hq1 hk).le
      calc
        qPochhammer (q ^ n₁) q⁻¹ k₁ *
            ((1 - ∏ i ∈ Finset.range k₁, (1 - q ^ (n - i))) /
              ∏ i ∈ Finset.range k₁, (1 - q ^ (n - i)))
          ≤ 1 *
            ((1 - ∏ i ∈ Finset.range k₁, (1 - q ^ (n - i))) /
              ∏ i ∈ Finset.range k₁, (1 - q ^ (n - i))) :=
            mul_le_mul_of_nonneg_right hpoch_le hdiv_nn
        _ ≤ ((∑ i ∈ Finset.range k₁, q ^ (-(i : ℤ))) / (1 - q) ^ k₁) * q ^ n := by
            rw [one_mul]
            exact one_sub_prod_pow_sub_div_le hq0 hq1 hk
    · rw [zpow_mul_abs_guardedQBinomRatio_sub_qPochhammer hq0 hq1 hn₁ hk hk₁_lt,
        qRateTermConst_of_ne q hk₁_lt.ne]
      set P := ∏ i ∈ Finset.range k, (1 - q ^ (n - i))
      set Q := ∏ i ∈ Finset.range (k - k₁), (1 - q ^ ((n : ℤ) - n₁ - i))
      have hP_pos : 0 < P := prod_one_sub_pow_pos hq0 hq1 hk
      have hP_le : P ≤ 1 := prod_one_sub_pow_le_one hq0.le hq1.le k n
      have hP_low : (1 - q) ^ k ≤ P := one_sub_pow_le_prod_one_sub_pow hq0 hq1 hk
      have h1q_pos : 0 < (1 - q) ^ k := pow_pos (sub_pos.mpr hq1) k
      obtain ⟨hQ_le, hQ_sum⟩ := prod_one_sub_zpow_sub_bounds hq0 hq1 hn₁ hk₁
      have hpoch_nn : 0 ≤ qPochhammer (q ^ n₁) q⁻¹ k₁ := qPochhammer_pow_inv_nonneg hq0 hq1 n₁ k₁
      have hpoch_le : qPochhammer (q ^ n₁) q⁻¹ k₁ ≤ 1 := qPochhammer_pow_inv_le_one hq0 hq1 n₁ k₁
      have hz_pos : 0 < q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) := zpow_pos hq0 _
      rcases le_or_gt 0 (Q - P) with hQP | hQP
      · have hz_le : q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) ≤ 1 := by
          have hexp_nat :
              ((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁) = (((n₁ - k₁) * (k - k₁) : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_sub hk₁n₁, Nat.cast_sub hk₁]
          rw [hexp_nat, zpow_natCast]
          exact pow_le_one₀ hq0.le hq1.le
        have hw_le :
            q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) * qPochhammer (q ^ n₁) q⁻¹ k₁ ≤ 1 := by
          calc
            q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) * qPochhammer (q ^ n₁) q⁻¹ k₁
              ≤ 1 * 1 := mul_le_mul hz_le hpoch_le hpoch_nn zero_le_one
            _ = 1 := one_mul 1
        have habs_le : |Q - P| / P ≤ (1 - P) / P := by
          rw [abs_of_nonneg hQP]
          exact div_le_div_of_nonneg_right (by linarith) hP_pos.le
        calc
          q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) * qPochhammer (q ^ n₁) q⁻¹ k₁ * (|Q - P| / P)
            ≤ 1 * ((1 - P) / P) :=
              mul_le_mul hw_le habs_le (div_nonneg (abs_nonneg _) hP_pos.le) zero_le_one
          _ ≤ ((∑ i ∈ Finset.range k, q ^ (-(i : ℤ))) / (1 - q) ^ k) * q ^ n := by
              rw [one_mul]
              exact one_sub_prod_pow_sub_div_le hq0 hq1 hk
          _ ≤ (max (∑ i ∈ Finset.range k, q ^ (-(i : ℤ)))
                (∑ i ∈ Finset.range (k - k₁), q ^ ((k₁ : ℤ) * ((k₁ : ℤ) - k) - i)) /
                (1 - q) ^ k) * q ^ n := by
              gcongr
              exact le_max_left _ _
      · have habs_le : |Q - P| / P ≤ (1 - Q) / (1 - q) ^ k := by
          rw [abs_of_neg hQP, neg_sub]
          calc
            (P - Q) / P ≤ (1 - Q) / P := div_le_div_of_nonneg_right (by linarith) hP_pos.le
            _ ≤ (1 - Q) / (1 - q) ^ k :=
              div_le_div_of_nonneg_left (sub_nonneg.mpr hQ_le) h1q_pos hP_low
        have hw_le :
            q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) * qPochhammer (q ^ n₁) q⁻¹ k₁ ≤
              q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) :=
          mul_le_of_le_one_right hz_pos.le hpoch_le
        have hsum_scale :
            q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) *
                ∑ i ∈ Finset.range (k - k₁), q ^ ((n : ℤ) - n₁ - i) ≤
              (∑ i ∈ Finset.range (k - k₁), q ^ ((k₁ : ℤ) * ((k₁ : ℤ) - k) - i)) * q ^ n := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← zpow_add₀ hq0.ne', ← zpow_natCast q n, ← zpow_add₀ hq0.ne']
          have hexp_split :
              ((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁) + ((n : ℤ) - n₁ - i) =
                ((k₁ : ℤ) * ((k₁ : ℤ) - k) - i + (n : ℤ)) +
                  (((n₁ * (k - k₁ - 1) : ℕ) : ℤ)) := by
            have hk_sub : ((k - k₁ - 1 : ℕ) : ℤ) = (k : ℤ) - k₁ - 1 := by omega
            rw [Nat.cast_mul, hk_sub]
            ring
          rw [hexp_split, zpow_add₀ hq0.ne', zpow_natCast]
          exact mul_le_of_le_one_right (zpow_nonneg hq0.le _) (pow_le_one₀ hq0.le hq1.le)
        calc
          q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) * qPochhammer (q ^ n₁) q⁻¹ k₁ * (|Q - P| / P)
            ≤ q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) * ((1 - Q) / (1 - q) ^ k) :=
              mul_le_mul hw_le habs_le (div_nonneg (abs_nonneg _) hP_pos.le) hz_pos.le
          _ ≤ q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) *
                ((∑ i ∈ Finset.range (k - k₁), q ^ ((n : ℤ) - n₁ - i)) / (1 - q) ^ k) := by
              gcongr
          _ = (q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) *
                ∑ i ∈ Finset.range (k - k₁), q ^ ((n : ℤ) - n₁ - i)) / (1 - q) ^ k :=
              (mul_div_assoc _ _ _).symm
          _ ≤ ((∑ i ∈ Finset.range (k - k₁), q ^ ((k₁ : ℤ) * ((k₁ : ℤ) - k) - i)) * q ^ n) /
                (1 - q) ^ k :=
              div_le_div_of_nonneg_right hsum_scale h1q_pos.le
          _ = ((∑ i ∈ Finset.range (k - k₁), q ^ ((k₁ : ℤ) * ((k₁ : ℤ) - k) - i)) /
                (1 - q) ^ k) * q ^ n :=
              mul_div_right_comm _ _ _
          _ ≤ (max (∑ i ∈ Finset.range k, q ^ (-(i : ℤ)))
                (∑ i ∈ Finset.range (k - k₁), q ^ ((k₁ : ℤ) * ((k₁ : ℤ) - k) - i)) /
                (1 - q) ^ k) * q ^ n := by
              gcongr
              exact le_max_right _ _

/-- Summed uniform $O(q^n)$ upper bound over $0 \le k_1 \le k$: for $q \in (0, 1)$, $n_1 \le n$,
and $k \le n$, the weighted $q$-binomial sum of deviations is at most
$\mathrm{qFiniteRateConst}(q, k) \, q^n$. -/
theorem sum_qBinom_mul_zpow_abs_guardedQBinomRatio_sub_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {n n₁ k : ℕ} (hn₁ : n₁ ≤ n) (hk : k ≤ n) :
    ∑ k₁ ∈ Finset.range (k + 1),
        qBinom q k k₁ *
          (q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) *
            |guardedQBinomRatio q n n₁ k k₁ - qPochhammer (q ^ n₁) q⁻¹ k₁|) ≤
      qFiniteRateConst q k * q ^ n := by
  rw [qFiniteRateConst_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun k₁ hk₁_mem ↦ ?_
  have hk₁ : k₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁_mem)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (zpow_mul_abs_guardedQBinomRatio_sub_qPochhammer_le hq0 hq1 hn₁ hk hk₁)
    (qBinom_nonneg hq0.le k k₁)

/-! ### Sharpness lower bounds of order $q^n$ -/

private lemma sum_zpow_neg_eq_div {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, q ^ (-(i : ℤ)) = (q ^ (1 - (k : ℤ)) - q) / (1 - q) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  rw [eq_div_iff h1q]
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hq_mul : q ^ (-(m : ℤ)) * q = q ^ (1 - (m : ℤ)) := by
      nth_rw 2 [← zpow_one q]
      rw [← zpow_add₀ hq0, show -(m : ℤ) + 1 = 1 - (m : ℤ) by ring]
    have hexp_succ : (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) := by
      push_cast
      ring
    rw [hexp_succ]
    linear_combination -hq_mul

/-- Finite geometric sum identity: for $q \notin \{0, 1\}$ and $k \le n$,
$\sum_{i = 0}^{k - 1} q^{n - i} = \frac{q^{1 - k} - q}{1 - q} q^n$. -/
theorem sum_pow_sub_eq_zpow_sub_div_mul_pow {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {k n : ℕ}
    (hk : k ≤ n) :
    ∑ i ∈ Finset.range k, q ^ (n - i) = ((q ^ (1 - (k : ℤ)) - q) / (1 - q)) * q ^ n := by
  rw [sum_pow_sub_eq_sum_zpow_neg_mul_pow hq0 hk, sum_zpow_neg_eq_div hq0 hq1 k]

/-- Logarithmic product ratio lower bound: for $q \in (0, 1)$ and $k \le n$,
$\frac{q^{1 - k} - q}{1 - q} q^n \le
\frac{1 - \prod_{i = 0}^{k - 1} (1 - q^{n - i})}{\prod_{i = 0}^{k - 1} (1 - q^{n - i})}$. -/
theorem one_sub_prod_div_prod_ge_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k n : ℕ}
    (hk : k ≤ n) :
    ((q ^ (1 - (k : ℤ)) - q) / (1 - q)) * q ^ n ≤
      (1 - ∏ i ∈ Finset.range k, (1 - q ^ (n - i))) /
        ∏ i ∈ Finset.range k, (1 - q ^ (n - i)) := by
  set P := ∏ i ∈ Finset.range k, (1 - q ^ (n - i))
  set S := ∑ i ∈ Finset.range k, q ^ (n - i)
  have hP_pos : 0 < P := prod_one_sub_pow_pos hq0 hq1 hk
  have hlog_le : Real.log P ≤ -S := by
    have hfac_ne : ∀ i ∈ Finset.range k, 1 - q ^ (n - i) ≠ 0 := by
      intro i hi
      have hi_lt : i < k := Finset.mem_range.mp hi
      have hpow : q ^ (n - i) ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      rw [pow_one] at hpow
      linarith
    rw [Real.log_prod hfac_ne, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_lt : i < k := Finset.mem_range.mp hi
    have hpow : q ^ (n - i) ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    rw [pow_one] at hpow
    have hsub_pos : 0 < 1 - q ^ (n - i) := by linarith
    rw [Real.log_le_iff_le_exp hsub_pos]
    linarith [Real.add_one_le_exp (-(q ^ (n - i)))]
  have hP_le_exp : P ≤ Real.exp (-S) := by
    rw [← Real.exp_log hP_pos]
    exact Real.exp_monotone hlog_le
  have hexp_le_inv : Real.exp S ≤ 1 / P := by
    rw [le_div_iff₀ hP_pos]
    calc
      Real.exp S * P ≤ Real.exp S * Real.exp (-S) :=
        mul_le_mul_of_nonneg_left hP_le_exp (Real.exp_pos S).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hS_le_exp : S ≤ Real.exp S - 1 := by linarith [Real.add_one_le_exp S]
  have hdiv_eq : (1 - P) / P = 1 / P - 1 := by
    rw [sub_div, div_self hP_pos.ne']
  rw [← sum_pow_sub_eq_zpow_sub_div_mul_pow hq0.ne' hq1.ne hk, hdiv_eq]
  linarith

/-- Explicit lower-bound constant $\tilde{c}_k(q) = (1 - q)^k \frac{q^{1 - k} - q}{1 - q}$
demonstrating sharpness of the $q^n$ convergence rate when $k \le n_1 \le n$. -/
noncomputable def qSharpLowerConst (q : ℝ) (k : ℕ) : ℝ :=
  (1 - q) ^ k * ((q ^ (1 - (k : ℤ)) - q) / (1 - q))

/-- Explicit unfolding of `Papers.arxiv_2506_01176.qSharpLowerConst`. -/
lemma qSharpLowerConst_def (q : ℝ) (k : ℕ) :
    qSharpLowerConst q k = (1 - q) ^ k * ((q ^ (1 - (k : ℤ)) - q) / (1 - q)) := rfl

@[simp, grind =]
lemma qSharpLowerConst_zero (q : ℝ) : qSharpLowerConst q 0 = 0 := by
  simp [qSharpLowerConst_def]

/-- For $q \in (0, 1)$ and every $k \in \mathbb{N}$, `Papers.arxiv_2506_01176.qSharpLowerConst`
is nonnegative. -/
theorem qSharpLowerConst_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    0 ≤ qSharpLowerConst q k := by
  rw [qSharpLowerConst_def, ← sum_zpow_neg_eq_div hq0.ne' hq1.ne k]
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hq1.le) k)
    (Finset.sum_nonneg fun i _ ↦ zpow_nonneg hq0.le _)

/-- For $q \in (0, 1)$ and $k \ge 1$, `Papers.arxiv_2506_01176.qSharpLowerConst` is strictly
positive. -/
theorem qSharpLowerConst_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < qSharpLowerConst q k := by
  rw [qSharpLowerConst_def, ← sum_zpow_neg_eq_div hq0.ne' hq1.ne k]
  refine mul_pos (pow_pos (sub_pos.mpr hq1) k) ?_
  have h0_mem : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr hk
  have h1_le : (1 : ℝ) ≤ ∑ i ∈ Finset.range k, q ^ (-(i : ℤ)) := by
    have h0_le :
        q ^ (-((0 : ℕ) : ℤ)) ≤ ∑ i ∈ Finset.range k, q ^ (-(i : ℤ)) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ q ^ (-(i : ℤ)))
        (fun i _ ↦ zpow_nonneg hq0.le _) h0_mem
    simpa using h0_le
  linarith

/-- Sharpness lower bound on the $k_1 = k$ deviation term: for $q \in (0, 1)$, $k \le n_1$, and
$n_1 \le n$,
$\tilde{c}_k(q) \, q^n \le
(q^{n_1}; q^{-1})_k \frac{1 - \prod_{i = 0}^{k - 1} (1 - q^{n - i})}
{\prod_{i = 0}^{k - 1} (1 - q^{n - i})}$. -/
theorem qSharpLowerConst_mul_pow_le_qPochhammer_mul_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {n n₁ k : ℕ} (hk : k ≤ n₁) (hn₁ : n₁ ≤ n) :
    qSharpLowerConst q k * q ^ n ≤
      qPochhammer (q ^ n₁) q⁻¹ k *
        ((1 - ∏ i ∈ Finset.range k, (1 - q ^ (n - i))) /
          ∏ i ∈ Finset.range k, (1 - q ^ (n - i))) := by
  have hkn : k ≤ n := hk.trans hn₁
  have hpoch : (1 - q) ^ k ≤ qPochhammer (q ^ n₁) q⁻¹ k :=
    one_sub_pow_le_qPochhammer_pow_inv hq0 hq1 hk
  have hdiv :
      ((q ^ (1 - (k : ℤ)) - q) / (1 - q)) * q ^ n ≤
        (1 - ∏ i ∈ Finset.range k, (1 - q ^ (n - i))) /
          ∏ i ∈ Finset.range k, (1 - q ^ (n - i)) :=
    one_sub_prod_div_prod_ge_pow hq0 hq1 hkn
  have hgeom_nn : 0 ≤ ((q ^ (1 - (k : ℤ)) - q) / (1 - q)) * q ^ n := by
    rw [← sum_pow_sub_eq_zpow_sub_div_mul_pow hq0.ne' hq1.ne hkn]
    exact Finset.sum_nonneg fun i _ ↦ pow_nonneg hq0.le _
  rw [qSharpLowerConst_def, mul_assoc]
  exact mul_le_mul hpoch hdiv hgeom_nn (qPochhammer_pow_inv_nonneg hq0 hq1 n₁ k)

/-- Sharpness lower bound on the full weighted $q$-binomial sum: for $q \in (0, 1)$, $k \le n_1$,
and $n_1 \le n$, isolating the $k_1 = k$ summand yields $\tilde{c}_k(q) \, q^n$ as a lower bound on
$\sum_{k_1 = 0}^k \binom{k}{k_1}_q q^{(n_1 - k_1)(k - k_1)}
|\mathrm{guardedQBinomRatio}(q, n, n_1, k, k_1) - (q^{n_1}; q^{-1})_{k_1}|$. -/
theorem qSharpLowerConst_mul_pow_le_sum_qBinom_mul_zpow_abs {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {n n₁ k : ℕ} (hk : k ≤ n₁) (hn₁ : n₁ ≤ n) :
    qSharpLowerConst q k * q ^ n ≤
      ∑ k₁ ∈ Finset.range (k + 1),
        qBinom q k k₁ *
          (q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) *
            |guardedQBinomRatio q n n₁ k k₁ - qPochhammer (q ^ n₁) q⁻¹ k₁|) := by
  have hsingle :
      qBinom q k k *
          (q ^ (((n₁ : ℤ) - k) * ((k : ℤ) - k)) *
            |guardedQBinomRatio q n n₁ k k - qPochhammer (q ^ n₁) q⁻¹ k|) ≤
        ∑ k₁ ∈ Finset.range (k + 1),
          qBinom q k k₁ *
            (q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) *
              |guardedQBinomRatio q n n₁ k k₁ - qPochhammer (q ^ n₁) q⁻¹ k₁|) :=
    Finset.single_le_sum
      (f := fun k₁ : ℕ ↦
        qBinom q k k₁ *
          (q ^ (((n₁ : ℤ) - k₁) * ((k : ℤ) - k₁)) *
            |guardedQBinomRatio q n n₁ k k₁ - qPochhammer (q ^ n₁) q⁻¹ k₁|))
      (fun k₁ _ ↦ mul_nonneg (qBinom_nonneg hq0.le k k₁)
        (mul_nonneg (zpow_nonneg hq0.le _) (abs_nonneg _)))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  rw [qBinom_self, one_mul, sub_self, mul_zero, zpow_zero, one_mul,
    abs_guardedQBinomRatio_self_sub_qPochhammer hq0 hq1 hn₁ (hk.trans hn₁)] at hsingle
  exact (qSharpLowerConst_mul_pow_le_qPochhammer_mul_div hq0 hq1 hk hn₁).trans hsingle

end Papers.arxiv_2506_01176
