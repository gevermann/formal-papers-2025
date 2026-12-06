module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David G. Radcliffe, "Elementary Bounds on
   Digital Sums of Powers, Factorials, and LCMs", arXiv:2511.15850,
   https://arxiv.org/abs/2511.15850. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2511_15850.Digits

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Digital Sums of Powers in Other Bases

This module formalizes Section 4 of David G. Radcliffe, *Elementary Bounds on Digital Sums of
Powers, Factorials, and LCMs* (`arXiv:2511.15850`, 2026), establishing logarithmic lower bounds on
the number of nonzero base-$b$ digits $c_b(a^n)$ and the base-$b$ digital sum $s_b(a^n)$ for
general bases $b \ge 2$ and integers $a \ge 2$:
- the block-counting lower bound $c_b(N) \ge k$ whenever $2 \le a < b$, $a \mid b$,
  $a^{e_k} \mid N$, and $b \nmid N$ for a sequence with $a^{e_j} > b^{e_{j-1}}$;
- the logarithmic bound $c_b(N) > C \log n$ for $a^n \mid N$ and $b \nmid N$, valid for every
  constant $0 < C < (\log(\log b / \log a))^{-1}$ and sufficiently large $n$;
- the $p$-adic valuation lower bound $\nu_p(t) \ge C n$ when $a^n = b^m t$ and
  $\log a / \log b \notin \mathbb{Q}$;
- the main logarithmic bound $c_b(a^n) > C \log n$ (and hence $s_b(a^n) > C \log n$) for
  sufficiently large $n$ when $\log d / \log b \notin \mathbb{Q}$, where $d$ is the smallest
  divisor of $a$ with $\gcd(a / d, b) = 1$;
- the remark at the end of Section 4 showing that every $3^n$ ($n \ge 1$) divides a number of the
  form $10^k + 8$ ($k \ge 1$) having only two nonzero decimal digits.

## Main declarations

- `Papers.arxiv_2511_15850.multiples_of_powers`:
  block-counting lower bound $c_b(N) \ge k$ for $a^{e_k} \mid N$ and $b \nmid N$.
- `Papers.arxiv_2511_15850.multiples_powers_log_bound_of_lt`:
  explicit constant logarithmic bound $c_b(N) > C \log n$ for any
  $0 < C < (\log(\log b / \log a))^{-1}$.
- `Papers.arxiv_2511_15850.multiples_powers_log_bound`:
  existential logarithmic bound $c_b(N) > C \log n$ for $a^n \mid N$ and $b \nmid N$.
- `Papers.arxiv_2511_15850.nu_p_estimate`:
  linear lower bound $\nu_p(t) \ge C n$ when $a^n = b^m t$ and $\log a / \log b$ is irrational.
- `Papers.arxiv_2511_15850.smallestCoprimeDivisor`,
  `Papers.arxiv_2511_15850.smallestCoprimeDivisor_spec`,
  `Papers.arxiv_2511_15850.smallestCoprimeDivisor_min`,
  `Papers.arxiv_2511_15850.smallestCoprimeDivisor_eq_iff`:
  smallest divisor $d \mid a$ with $\gcd(a / d, b) = 1$ and its characterization lemmas.
- `Papers.arxiv_2511_15850.general_digit_sum`,
  `Papers.arxiv_2511_15850.general_digit_sum_digitSum`:
  logarithmic lower bounds on $c_b(a^n)$ and $s_b(a^n)$ when $\log d / \log b$ is irrational.
- `Papers.arxiv_2511_15850.exists_pow_ten_add_eight_dvd_and_digits`:
  existence of $k \ge 1$ with $3^n \mid 10^k + 8$ and $c_{10}(10^k + 8) = 2$.

## Source correspondence

- `sections/04-digital-sums-of-powers-in-other-bases.tex`:
  - `\label{thm:multiples-of-powers}`: `multiples_of_powers`.
  - `\label{thm:multiples-powers-log-bound}`: `multiples_powers_log_bound_of_lt`,
    `multiples_powers_log_bound`.
  - `\label{lem:nu-p-estimate}`: `nu_p_estimate`.
  - `\label{thm:general-digit-sum}`: `smallestCoprimeDivisor`, `general_digit_sum`,
    `general_digit_sum_digitSum`.
  - Remark at the end of Section 4: `exists_pow_ten_add_eight_dvd_and_digits`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_15850

/-! ### Block-Counting and Logarithmic Bounds for Multiples of Powers -/

private lemma exp_seq_pos_and_le {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    {e : ℕ → ℕ} (he1 : 1 ≤ e 1) (he_step : ∀ j, 2 ≤ j → b ^ e (j - 1) < a ^ e j) :
    ∀ k, 1 ≤ k → 1 ≤ e k ∧ (k ≥ 2 → e (k - 1) ≤ e k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact ⟨he1, fun h ↦ by omega⟩
  | succ k hk ih =>
    have hstep : b ^ e k < a ^ e (k + 1) := he_step (k + 1) (by omega)
    have hle : e k ≤ e (k + 1) := by
      by_contra! hlt
      have h1 : a ^ e (k + 1) ≤ a ^ e k := Nat.pow_le_pow_right (by omega) (le_of_lt hlt)
      have h2 : a ^ e k ≤ b ^ e k := Nat.pow_le_pow_left (le_of_lt hab) (e k)
      omega
    exact ⟨le_trans ih.1 hle, fun _ ↦ hle⟩

/-- **Theorem**: Let $2 \le a < b$ be integers with
$a \mid b$, and let $(e_k)$ be a sequence of positive integers with $e_1 \ge 1$ and
$a^{e_j} > b^{e_{j-1}}$ for all $j \ge 2$. If $a^{e_k} \mid N$ and $b \nmid N$ for some $k \ge 1$,
then $c_b(N) \ge k$. -/
theorem multiples_of_powers {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hdvd_ab : a ∣ b)
    {e : ℕ → ℕ} (he1 : 1 ≤ e 1) (he_step : ∀ j, 2 ≤ j → b ^ e (j - 1) < a ^ e j)
    {k N : ℕ} (hk : 1 ≤ k) (h_dvd : a ^ e k ∣ N) (h_ndvd : ¬ b ∣ N) :
    k ≤ nonzeroDigitCount b N := by
  have hseq := exp_seq_pos_and_le ha hab he1 he_step
  induction k, hk using Nat.le_induction generalizing N with
  | base =>
    have hN0 : N ≠ 0 := fun h ↦ h_ndvd (h ▸ dvd_zero b)
    exact one_le_nonzeroDigitCount (Nat.pos_of_ne_zero hN0)
  | succ k hk ih =>
    have hN0 : N ≠ 0 := fun h ↦ h_ndvd (h ▸ dvd_zero b)
    have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero hN0
    set m := e k
    have hm_pos : 1 ≤ m := (hseq k hk).1
    have hstep : b ^ m < a ^ e (k + 1) := he_step (k + 1) (by omega)
    have hm_le : m ≤ e (k + 1) := (hseq (k + 1) (by omega)).2 (by omega)
    set r := N % b ^ m
    set q := N / b ^ m
    have hdiv : r + b ^ m * q = N := Nat.mod_add_div N (b ^ m)
    have hr_lt : r < b ^ m := Nat.mod_lt N (pow_pos (by omega : 0 < b) m)
    have ha_le_N : a ^ e (k + 1) ≤ N := Nat.le_of_dvd hN_pos h_dvd
    have hq_pos : 1 ≤ q := by
      rcases eq_or_ne q 0 with hq_eq | hq_ne
      · have hr_eq_N : r = N := by
          have h1 := hdiv
          rw [hq_eq, mul_zero, add_zero] at h1
          exact h1
        exact absurd (lt_trans (hr_eq_N ▸ hr_lt) hstep) (not_lt.mpr ha_le_N)
      · exact Nat.pos_of_ne_zero hq_ne
    have ham_dvd_N : a ^ m ∣ N := dvd_trans (pow_dvd_pow a hm_le) h_dvd
    have ham_dvd_bm : a ^ m ∣ b ^ m := pow_dvd_pow_of_dvd hdvd_ab m
    have ham_dvd_r : a ^ m ∣ r := by
      have h1 : a ^ m ∣ r + b ^ m * q := hdiv.symm ▸ ham_dvd_N
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left ham_dvd_bm q)).mp h1
    have hb_dvd_bm : b ∣ b ^ m := dvd_pow_self b (by omega : m ≠ 0)
    have hnb_dvd_r : ¬ b ∣ r := by
      intro hbr
      have h1 : b ∣ r + b ^ m * q := dvd_add hbr (dvd_mul_of_dvd_left hb_dvd_bm q)
      rw [hdiv] at h1
      exact h_ndvd h1
    have ihr : k ≤ nonzeroDigitCount b r := ih ham_dvd_r hnb_dvd_r
    have hq_cnt : 1 ≤ nonzeroDigitCount b q := one_le_nonzeroDigitCount hq_pos
    have hsplit : nonzeroDigitCount b N = nonzeroDigitCount b r + nonzeroDigitCount b q := by
      rw [← hdiv]
      exact nonzeroDigitCount_add_mul_pow (by omega : 2 ≤ b) hr_lt
    omega

private noncomputable def powSeq (r : ℝ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => Nat.floor (r * (powSeq r (k + 1) : ℝ)) + 1

private lemma powSeq_step {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    let r : ℝ := Real.log b / Real.log a
    ∀ j, 2 ≤ j → b ^ powSeq r (j - 1) < a ^ powSeq r j := by
  intro r j hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos ha_gt1
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hr_pos : 0 < r := div_pos hlogb hloga
  have hnonneg : 0 ≤ r * (powSeq r (k + 1) : ℝ) := mul_nonneg (le_of_lt hr_pos) (Nat.cast_nonneg _)
  have hfloor : r * (powSeq r (k + 1) : ℝ) < (powSeq r (k + 2) : ℝ) := by
    simp only [powSeq, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hmul : (powSeq r (k + 1) : ℝ) * Real.log (b : ℝ) <
      (powSeq r (k + 2) : ℝ) * Real.log (a : ℝ) := by
    have h1 : r * (powSeq r (k + 1) : ℝ) * Real.log (a : ℝ) =
        (powSeq r (k + 1) : ℝ) * Real.log (b : ℝ) := by
      dsimp only [r]
      calc Real.log (b : ℝ) / Real.log (a : ℝ) * (powSeq _ (k + 1) : ℝ) * Real.log (a : ℝ)
          = (powSeq _ (k + 1) : ℝ) * (Real.log (b : ℝ) / Real.log (a : ℝ) * Real.log (a : ℝ)) := by
            ring
        _ = (powSeq _ (k + 1) : ℝ) * Real.log (b : ℝ) := by
            rw [div_mul_cancel₀ _ (ne_of_gt hloga)]
    linarith [mul_lt_mul_of_pos_right hfloor hloga]
  have hlog_pow : Real.log ((b : ℝ) ^ powSeq r (k + 1)) <
      Real.log ((a : ℝ) ^ powSeq r (k + 2)) := by
    rw [Real.log_pow, Real.log_pow]
    exact hmul
  have hb_pow_pos : (0 : ℝ) < (b : ℝ) ^ powSeq r (k + 1) := by positivity
  have ha_pow_pos : (0 : ℝ) < (a : ℝ) ^ powSeq r (k + 2) := by positivity
  have hcast_lt : ((b ^ powSeq r (k + 1) : ℕ) : ℝ) < ((a ^ powSeq r (k + 2) : ℕ) : ℝ) := by
    push_cast
    exact (Real.log_lt_log_iff hb_pow_pos ha_pow_pos).mp hlog_pow
  exact Nat.cast_lt.mp hcast_lt

private lemma geom_sum_mul_sub_one (r : ℝ) (k : ℕ) :
    (r - 1) * ∑ i ∈ Finset.range k, r ^ i = r ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    ring

private lemma powSeq_lt_geom {r : ℝ} (hr : 1 < r) {k : ℕ} (hk : 1 ≤ k) :
    (powSeq r k : ℝ) < r ^ k / (r - 1) := by
  have hsum_le : ∀ m, 1 ≤ m → (powSeq r m : ℝ) ≤ ∑ i ∈ Finset.range m, r ^ i := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [powSeq]
    | succ m hm ih =>
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have hnonneg : 0 ≤ r * (powSeq r (j + 1) : ℝ) := by positivity
      have hfl : (powSeq r (j + 2) : ℝ) ≤ r * (powSeq r (j + 1) : ℝ) + 1 := by
        simp only [powSeq, Nat.cast_add, Nat.cast_one]
        linarith [Nat.floor_le hnonneg]
      have hstep : r * (powSeq r (j + 1) : ℝ) + 1 ≤
          r * (∑ i ∈ Finset.range (j + 1), r ^ i) + 1 := by
        linarith [mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ r)]
      have hgeom : r * (∑ i ∈ Finset.range (j + 1), r ^ i) + 1 =
          ∑ i ∈ Finset.range (j + 2), r ^ i := by
        rw [Finset.sum_range_succ' _ (j + 1), Finset.mul_sum]
        simp [pow_succ', add_comm]
      linarith
  have hr1_pos : 0 < r - 1 := by linarith
  have hprod : (r - 1) * (powSeq r k : ℝ) < r ^ k := by
    have h1 := mul_le_mul_of_nonneg_left (hsum_le k hk) (le_of_lt hr1_pos)
    rw [geom_sum_mul_sub_one r k] at h1
    linarith
  exact (lt_div_iff₀' hr1_pos).mpr hprod

/-- **Theorem (`\label{thm:multiples-powers-log-bound}`, explicit constant form)**: Let
$2 \le a < b$ with $a \mid b$. For every $0 < C < (\log(\log b / \log a))^{-1}$, there exists
$n_0 \in \mathbb{N}$ such that for all $n \ge n_0$ and every integer $N$ with $a^n \mid N$ and
$b \nmid N$, we have $c_b(N) > C \log n$. -/
theorem multiples_powers_log_bound_of_lt {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hdvd_ab : a ∣ b)
    (C : ℝ) (hC0 : 0 < C) (hC_lt : C < (Real.log (Real.log b / Real.log a))⁻¹) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℕ, a ^ n ∣ N → ¬ b ∣ N →
      C * Real.log n < (nonzeroDigitCount b N : ℝ) := by
  set r : ℝ := Real.log b / Real.log a
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos ha_gt1
  have hlogab : Real.log (a : ℝ) < Real.log (b : ℝ) :=
    Real.log_lt_log (by positivity) (Nat.cast_lt.mpr hab)
  have hr1 : 1 < r := (one_lt_div hloga).mpr hlogab
  have hr1_pos : 0 < r - 1 := by linarith
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
  have hC_mul : C * Real.log r < 1 := by
    have h1 : Real.log r < C⁻¹ := (lt_inv_comm₀ hC0 hlogr_pos).mp hC_lt
    have h2 : C * Real.log r < C * C⁻¹ := mul_lt_mul_of_pos_left h1 hC0
    rwa [mul_inv_cancel₀ (ne_of_gt hC0)] at h2
  have halpha_pos : 0 < 1 - C * Real.log r := by linarith
  set B : ℝ := Real.exp ((Real.log r - Real.log (r - 1)) / (1 - C * Real.log r))
  refine ⟨max 1 (max (Nat.ceil (r / (r - 1))) (Nat.ceil B + 1)), fun n hn N h_dvd h_ndvd ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge_ceil1 : Nat.ceil (r / (r - 1)) ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_ge_ceil2 : Nat.ceil B + 1 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hrn_ge_r : r ≤ (r - 1) * (n : ℝ) := by
    have h1 : r / (r - 1) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn_ge_ceil1)
    exact (div_le_iff₀' hr1_pos).mp h1
  have hB_lt_n : B < (n : ℝ) := by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : (Nat.ceil B : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_ge_ceil2
    linarith
  have hlogn_gt : (Real.log r - Real.log (r - 1)) / (1 - C * Real.log r) < Real.log (n : ℝ) := by
    have h1 : Real.log B < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos _) hB_lt_n
    rwa [Real.log_exp] at h1
  set k : ℕ := Nat.floor (Real.log ((r - 1) * (n : ℝ)) / Real.log r)
  have harg_pos : 0 < (r - 1) * (n : ℝ) := mul_pos hr1_pos hn_pos
  have hk_ge1 : 1 ≤ k := by
    apply Nat.le_floor
    rw [Nat.cast_one, one_le_div hlogr_pos]
    exact Real.log_le_log (by linarith) hrn_ge_r
  have hk_le_div : (k : ℝ) ≤ Real.log ((r - 1) * (n : ℝ)) / Real.log r :=
    Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlogr_pos))
  have hrk_le : r ^ k ≤ (r - 1) * (n : ℝ) := by
    have h1 : (k : ℝ) * Real.log r ≤ Real.log ((r - 1) * (n : ℝ)) :=
      (le_div_iff₀ hlogr_pos).mp hk_le_div
    have h2 : Real.exp ((k : ℝ) * Real.log r) ≤ Real.exp (Real.log ((r - 1) * (n : ℝ))) :=
      Real.exp_le_exp.mpr h1
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Real.exp_log harg_pos] at h2
    exact h2
  have hek_lt_n : powSeq r k < n := by
    have h1 : (powSeq r k : ℝ) < r ^ k / (r - 1) := powSeq_lt_geom hr1 hk_ge1
    have h2 : r ^ k / (r - 1) ≤ (n : ℝ) := (div_le_iff₀' hr1_pos).mpr hrk_le
    exact Nat.cast_lt.mp (lt_of_lt_of_le h1 h2)
  have hk_le_cnt : k ≤ nonzeroDigitCount b N :=
    multiples_of_powers ha hab hdvd_ab (by simp [powSeq]) (powSeq_step ha hab) hk_ge1
      (dvd_trans (pow_dvd_pow a (le_of_lt hek_lt_n)) h_dvd) h_ndvd
  have hdiv_lt_k1 : Real.log ((r - 1) * (n : ℝ)) / Real.log r < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hlog_prod : Real.log ((r - 1) * (n : ℝ)) = Real.log (r - 1) + Real.log (n : ℝ) :=
    Real.log_mul (ne_of_gt hr1_pos) (ne_of_gt hn_pos)
  have h1 : (1 - C * Real.log r) * Real.log (n : ℝ) > Real.log r - Real.log (r - 1) :=
    (div_lt_iff₀' halpha_pos).mp hlogn_gt
  have h2 : C * Real.log r * Real.log (n : ℝ) <
      Real.log (r - 1) + Real.log (n : ℝ) - Real.log r := by linarith
  have h3 : C * Real.log (n : ℝ) <
      (Real.log ((r - 1) * (n : ℝ)) - Real.log r) / Real.log r := by
    rw [hlog_prod, lt_div_iff₀ hlogr_pos]
    linarith
  have h4 : (Real.log ((r - 1) * (n : ℝ)) - Real.log r) / Real.log r < (k : ℝ) := by
    rw [sub_div, div_self (ne_of_gt hlogr_pos)]
    linarith
  have hk_cast : (k : ℝ) ≤ (nonzeroDigitCount b N : ℝ) := Nat.cast_le.mpr hk_le_cnt
  linarith

/-- **Theorem**: Let $2 \le a < b$ be integers with
$a \mid b$. Then there exists $C > 0$, depending only on $a$ and $b$, such that
$c_b(N) > C \log n$ for all sufficiently large $n$ and all $N$ divisible by $a^n$ and not by $b$. -/
theorem multiples_powers_log_bound {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hdvd_ab : a ∣ b) :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℕ, a ^ n ∣ N → ¬ b ∣ N →
      C * Real.log n < (nonzeroDigitCount b N : ℝ) := by
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos ha_gt1
  have hlogab : Real.log (a : ℝ) < Real.log (b : ℝ) :=
    Real.log_lt_log (by positivity) (Nat.cast_lt.mpr hab)
  have hinv_pos : 0 < (Real.log (Real.log b / Real.log a))⁻¹ :=
    inv_pos.mpr (Real.log_pos ((one_lt_div hloga).mpr hlogab))
  obtain ⟨n₀, hn₀⟩ := multiples_powers_log_bound_of_lt ha hab hdvd_ab _ (half_pos hinv_pos)
    (half_lt_self hinv_pos)
  exact ⟨_, half_pos hinv_pos, n₀, hn₀⟩

/-! ### $p$-adic Valuation Estimate and General Base Lower Bound -/

private lemma exists_prime_padicVal_cross_lt {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hirr : Irrational (Real.log a / Real.log b)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      padicValNat q a * padicValNat p b < padicValNat p a * padicValNat q b := by
  by_contra! hall
  have heq : ∀ p q : ℕ, p.Prime → q.Prime →
      padicValNat p a * padicValNat q b = padicValNat q a * padicValNat p b := by
    intro p q hp hq
    exact le_antisymm (hall p q hp hq) (hall q p hq hp)
  obtain ⟨p₀, hp₀, hp₀_dvd⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
  obtain ⟨q₀, hq₀, hq₀_dvd⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  have : Fact p₀.Prime := ⟨hp₀⟩
  have : Fact q₀.Prime := ⟨hq₀⟩
  set u := padicValNat p₀ a
  set v := padicValNat p₀ b
  have hu_pos : 1 ≤ u := by
    dsimp only [u]
    rw [Nat.padicValNat_def]
    exact one_le_multiplicity_of_dvd (by omega : a ≠ 0) hp₀_dvd
  have hq₀_pos : 1 ≤ padicValNat q₀ b := by
    rw [Nat.padicValNat_def]
    exact one_le_multiplicity_of_dvd (by omega : b ≠ 0) hq₀_dvd
  have huv_rel : u * padicValNat q₀ b = padicValNat q₀ a * v := heq p₀ q₀ hp₀ hq₀
  have hv_pos : 1 ≤ v := by
    by_contra! hv0
    have hv_eq : v = 0 := by omega
    rw [hv_eq, mul_zero] at huv_rel
    have hprod_pos : 0 < u * padicValNat q₀ b := Nat.mul_pos (by omega) (by omega)
    omega
  have hpow_eq : a ^ v = b ^ u := by
    apply Nat.factorization_inj (pow_ne_zero v (by omega : a ≠ 0))
      (pow_ne_zero u (by omega : b ≠ 0))
    ext p
    by_cases hp : p.Prime
    · have hrel : padicValNat p a * padicValNat p₀ b = padicValNat p₀ a * padicValNat p b :=
        heq p p₀ hp hp₀
      simp only [Nat.padicValNat_def] at hrel
      rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, Nat.factorization_def a hp, Nat.factorization_def b hp]
      have hu_eq : u = multiplicity p₀ a := Nat.padicValNat_def
      have hv_eq : v = multiplicity p₀ b := Nat.padicValNat_def
      rw [hu_eq, hv_eq]
      linarith
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hlog_eq : (v : ℝ) * Real.log (a : ℝ) = (u : ℝ) * Real.log (b : ℝ) := by
    have hcast : ((a ^ v : ℕ) : ℝ) = ((b ^ u : ℕ) : ℝ) := by exact_mod_cast hpow_eq
    have hlog := congrArg Real.log hcast
    push_cast at hlog
    rwa [Real.log_pow, Real.log_pow] at hlog
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_ne : Real.log (b : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hb_gt1)
  have hv_ne : (v : ℝ) ≠ 0 := by exact_mod_cast (by omega : v ≠ 0)
  have hrat : ((u : ℚ) / (v : ℚ) : ℚ) = Real.log (a : ℝ) / Real.log (b : ℝ) := by
    push_cast
    rw [div_eq_div_iff hv_ne hlogb_ne]
    linarith
  exact hirr ⟨(u : ℚ) / (v : ℚ), hrat⟩

/-- **Lemma**: Let $a, b \ge 2$ be integers such that
$\log a / \log b$ is irrational. Then there exist a prime factor $p$ of $a$ and a constant $C > 0$
(depending only on $a$ and $b$) such that $\nu_p(t) \ge C n$ whenever $a^n = b^m t$ with
$t \ge 1$. -/
theorem nu_p_estimate {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hirr : Irrational (Real.log a / Real.log b)) :
    ∃ p : ℕ, ∃ C > 0, p.Prime ∧ p ∣ a ∧
      ∀ n m t : ℕ, 1 ≤ t → a ^ n = b ^ m * t → C * (n : ℝ) ≤ (padicValNat p t : ℝ) := by
  obtain ⟨p, q, hp, hq, hcross⟩ := exists_prime_padicVal_cross_lt ha hb hirr
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hpa_pos : 1 ≤ padicValNat p a := by
    by_contra! h0
    have : padicValNat p a = 0 := by omega
    rw [this, zero_mul] at hcross
    exact Nat.not_lt_zero _ hcross
  have hqb_pos : 1 ≤ padicValNat q b := by
    by_contra! h0
    have : padicValNat q b = 0 := by omega
    rw [this, mul_zero] at hcross
    exact Nat.not_lt_zero _ hcross
  have hp_dvd_a : p ∣ a := by
    rw [Nat.padicValNat_def] at hpa_pos
    exact Nat.multiplicity_dvd_of_ne_zero (by omega)
  set num : ℝ := (padicValNat p a : ℝ) * (padicValNat q b : ℝ) -
    (padicValNat q a : ℝ) * (padicValNat p b : ℝ)
  set den : ℝ := (padicValNat q b : ℝ)
  have hnum_pos : 0 < num := by
    dsimp only [num]
    have hlt : ((padicValNat q a * padicValNat p b : ℕ) : ℝ) <
        ((padicValNat p a * padicValNat q b : ℕ) : ℝ) := Nat.cast_lt.mpr hcross
    push_cast at hlt
    linarith
  have hden_pos : 0 < den := by
    dsimp only [den]
    exact_mod_cast (by omega : 0 < padicValNat q b)
  refine ⟨p, num / den, div_pos hnum_pos hden_pos, hp, hp_dvd_a, fun n m t ht heq ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have ht0 : t ≠ 0 := by omega
  have hbm0 : b ^ m ≠ 0 := pow_ne_zero m hb0
  have hvp : n * padicValNat p a = m * padicValNat p b + padicValNat p t := by
    simp only [Nat.padicValNat_def]
    have h1 := congrArg (multiplicity p) heq
    rw [Nat.multiplicity_pow a n, Nat.multiplicity_mul hbm0 ht0, Nat.multiplicity_pow b m] at h1
    exact h1
  have hvq : m * padicValNat q b ≤ n * padicValNat q a := by
    simp only [Nat.padicValNat_def]
    have h1 := congrArg (multiplicity q) heq
    rw [Nat.multiplicity_pow a n, Nat.multiplicity_mul hbm0 ht0, Nat.multiplicity_pow b m] at h1
    omega
  have hvp_r : (n : ℝ) * (padicValNat p a : ℝ) =
      (m : ℝ) * (padicValNat p b : ℝ) + (padicValNat p t : ℝ) := by
    exact_mod_cast hvp
  have hvq_r : (m : ℝ) * (padicValNat q b : ℝ) ≤ (n : ℝ) * (padicValNat q a : ℝ) := by
    exact_mod_cast hvq
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  have hpb_nonneg : (0 : ℝ) ≤ (padicValNat p b : ℝ) := Nat.cast_nonneg _
  have h1 : (m : ℝ) * (padicValNat q b : ℝ) * (padicValNat p b : ℝ) ≤
      (n : ℝ) * (padicValNat q a : ℝ) * (padicValNat p b : ℝ) :=
    mul_le_mul_of_nonneg_right hvq_r hpb_nonneg
  dsimp only [num, den]
  nlinarith

/-- For integers $a \ge 1$ and $b$, the smallest divisor $d$ of $a$ such that
$\gcd(a / d, b) = 1$ (returning `0` when $a = 0$). -/
noncomputable def smallestCoprimeDivisor (a b : ℕ) : ℕ :=
  if ha : 1 ≤ a then
    @Nat.find (fun d ↦ d ∣ a ∧ Nat.Coprime (a / d) b) (Classical.decPred _)
      ⟨a, dvd_rfl, by simp [Nat.div_self ha]⟩
  else 0

/-- For $a \ge 1$, `smallestCoprimeDivisor a b` divides $a$ and satisfies
$\gcd(a / \mathrm{smallestCoprimeDivisor}(a, b), b) = 1$. -/
theorem smallestCoprimeDivisor_spec {a b : ℕ} (ha : 1 ≤ a) :
    smallestCoprimeDivisor a b ∣ a ∧ Nat.Coprime (a / smallestCoprimeDivisor a b) b := by
  simp only [smallestCoprimeDivisor, dite_eq_left ha]
  exact @Nat.find_spec (fun d ↦ d ∣ a ∧ Nat.Coprime (a / d) b) (Classical.decPred _)
    ⟨a, dvd_rfl, by simp [Nat.div_self ha]⟩

/-- For $a \ge 1$ and any divisor $d' \mid a$ with $\gcd(a / d', b) = 1$,
$\mathrm{smallestCoprimeDivisor}(a, b) \le d'$. -/
theorem smallestCoprimeDivisor_min {a b d' : ℕ} (ha : 1 ≤ a)
    (hd' : d' ∣ a) (hcop : Nat.Coprime (a / d') b) :
    smallestCoprimeDivisor a b ≤ d' := by
  simp only [smallestCoprimeDivisor, dite_eq_left ha]
  exact @Nat.find_min' (fun d ↦ d ∣ a ∧ Nat.Coprime (a / d) b) (Classical.decPred _)
    ⟨a, dvd_rfl, by simp [Nat.div_self ha]⟩ d' ⟨hd', hcop⟩

/-- Characterization of `smallestCoprimeDivisor a b` for $a \ge 1$. -/
theorem smallestCoprimeDivisor_eq_iff {a b d : ℕ} (ha : 1 ≤ a) :
    smallestCoprimeDivisor a b = d ↔
      d ∣ a ∧ Nat.Coprime (a / d) b ∧ ∀ d' : ℕ, d' ∣ a → Nat.Coprime (a / d') b → d ≤ d' := by
  constructor
  · rintro rfl
    obtain ⟨hd, hcop⟩ := smallestCoprimeDivisor_spec (b := b) ha
    exact ⟨hd, hcop, fun d' hd' hcop' ↦ smallestCoprimeDivisor_min ha hd' hcop'⟩
  · rintro ⟨hd, hcop, hmin⟩
    obtain ⟨hs_dvd, hs_cop⟩ := smallestCoprimeDivisor_spec (b := b) ha
    exact Nat.le_antisymm (smallestCoprimeDivisor_min ha hd hcop) (hmin _ hs_dvd hs_cop)

private lemma smallestCoprimeDivisor_prime_dvd_and_coprime {a b : ℕ} (ha : 1 ≤ a) :
    let d := smallestCoprimeDivisor a b
    1 ≤ d ∧ (∀ p : ℕ, p.Prime → p ∣ d → p ∣ b) ∧ Nat.Coprime d (a / d) := by
  intro d
  obtain ⟨hd_dvd, hg_cop⟩ := smallestCoprimeDivisor_spec (b := b) ha
  have hd_dvd' : d ∣ a := hd_dvd
  have hd_ne0 : d ≠ 0 := fun h ↦ by
    rw [h, zero_dvd_iff] at hd_dvd'
    omega
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd_ne0
  have hprime_dvd : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ b := by
    intro p hp hpd
    by_contra hnpb
    set d' := d / p
    have hd'_dvd_d : d' ∣ d := Nat.div_dvd_of_dvd hpd
    have hd'_dvd_a : d' ∣ a := dvd_trans hd'_dvd_d hd_dvd'
    have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd_pos hpd) hp.pos
    have hdiv_eq : a / d' = (a / d) * p := by
      have ha_eq : d * (a / d) = a := Nat.mul_div_cancel' hd_dvd'
      have hd_eq : d' * p = d := Nat.div_mul_cancel hpd
      have ha_eq2 : d' * ((a / d) * p) = a := by
        calc d' * ((a / d) * p) = (d' * p) * (a / d) := by ring
          _ = d * (a / d) := by rw [hd_eq]
          _ = a := ha_eq
      conv_lhs => rw [← ha_eq2]
      exact Nat.mul_div_cancel_left _ hd'_pos
    have hcop_gp : Nat.Coprime (a / d') b := by
      rw [hdiv_eq]
      exact hg_cop.mul_left (hp.coprime_iff_not_dvd.mpr hnpb)
    have hle : d ≤ d' := smallestCoprimeDivisor_min ha hd'_dvd_a hcop_gp
    have hlt : d' < d := Nat.div_lt_self hd_pos hp.one_lt
    omega
  have hcop_dg : Nat.Coprime d (a / d) := by
    by_contra hncop
    obtain ⟨p, hp, hpd, hpg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
    have hpb : p ∣ b := hprime_dvd p hp hpd
    exact hp.not_dvd_one (hg_cop.gcd_eq_one ▸ Nat.dvd_gcd hpg hpb)
  exact ⟨hd_pos, hprime_dvd, hcop_dg⟩

/-- **Theorem**: Let $a, b \ge 2$ be integers, and let $d$ be
the smallest divisor of $a$ such that $\gcd(a / d, b) = 1$. If $\log d / \log b$ is irrational,
then there exist $C > 0$ (depending only on $a$ and $b$) and $n_0 \in \mathbb{N}$ such that
$c_b(a^n) > C \log n$ for all $n \ge n_0$. -/
theorem general_digit_sum {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hirr : Irrational (Real.log (smallestCoprimeDivisor a b) / Real.log b)) :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, C * Real.log n < (nonzeroDigitCount b (a ^ n) : ℝ) := by
  have ha1 : 1 ≤ a := by omega
  set d := smallestCoprimeDivisor a b
  set g := a / d
  obtain ⟨hd_dvd, hg_cop⟩ := smallestCoprimeDivisor_spec (b := b) ha1
  obtain ⟨hd_pos, hprime_dvd_b, hcop_dg⟩ :=
    smallestCoprimeDivisor_prime_dvd_and_coprime (b := b) ha1
  have hd_ge2 : 2 ≤ d := by
    by_contra! hlt
    have hd1 : d = 1 := by omega
    refine hirr ⟨0, ?_⟩
    simp [d, hd1]
  obtain ⟨p, C₁, hC₁, hp, hpd, hnu⟩ := nu_p_estimate hd_ge2 hb hirr
  have hpb : p ∣ b := hprime_dvd_b p hp hpd
  have hpb_lt : p < b := by
    have hle : p ≤ b := Nat.le_of_dvd (by omega : 0 < b) hpb
    by_contra! hge
    have hpeq : p = b := by omega
    subst b
    have hd_pow : d = p ^ padicValNat p d := by
      apply Nat.factorization_inj (by omega : d ≠ 0) (pow_ne_zero _ hp.ne_zero)
      ext r
      by_cases hr : r.Prime
      · by_cases hrp : r = p
        · subst r
          rw [Nat.factorization_def d hr, Nat.factorization_def (p ^ padicValNat p d) hr]
          have : Fact p.Prime := ⟨hr⟩
          rw [Nat.multiplicity_pow p (padicValNat p d), Nat.Prime.multiplicity_self, mul_one,
            Nat.padicValNat_def]
        · have hnr : ¬ r ∣ d := fun hrd ↦ hrp ((hp.eq_one_or_self_of_dvd r
            (hprime_dvd_b r hr hrd)).resolve_left hr.ne_one)
          have hnr_pow : ¬ r ∣ p ^ padicValNat p d := fun hrpow ↦
            hrp ((hp.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hrpow)).resolve_left hr.ne_one)
          rw [Nat.factorization_eq_zero_of_not_dvd hnr,
            Nat.factorization_eq_zero_of_not_dvd hnr_pow]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
    refine hirr ⟨(padicValNat p d : ℚ), ?_⟩
    have hcast : ((d : ℕ) : ℝ) = ((p ^ padicValNat p d : ℕ) : ℝ) := by exact_mod_cast hd_pow
    have hlog := congrArg Real.log hcast
    push_cast at hlog ⊢
    rw [Real.log_pow] at hlog
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hlogp_ne : Real.log (p : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hp_gt1)
    rw [hlog, mul_div_cancel_right₀ _ hlogp_ne]
  obtain ⟨C₂, hC₂, m₀, hm₀⟩ := multiples_powers_log_bound hp.two_le hpb_lt hpb
  have hnp_g : ¬ p ∣ g := fun hpg ↦
    hp.not_dvd_one (hcop_dg.gcd_eq_one ▸ Nat.dvd_gcd hpd hpg)
  have hg_ne0 : g ≠ 0 := fun hg0 ↦ hnp_g (hg0 ▸ dvd_zero p)
  have hhalf_pos : 0 < C₁ / 2 := half_pos hC₁
  set B : ℝ := Real.exp (-2 * Real.log (C₁ / 2))
  refine ⟨C₂ / 2, half_pos hC₂,
    max 1 (max (Nat.ceil ((m₀ : ℝ) / C₁)) (max (Nat.ceil (1 / C₁)) (Nat.ceil B + 1))),
    fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ceil1 : Nat.ceil ((m₀ : ℝ) / C₁) ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_ceil2 : Nat.ceil (1 / C₁) ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn_ceil3 : Nat.ceil B + 1 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hm₀_le : (m₀ : ℝ) ≤ C₁ * (n : ℝ) := by
    have h1 : (m₀ : ℝ) / C₁ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn_ceil1)
    exact (div_le_iff₀' hC₁).mp h1
  have hone_le : (1 : ℝ) ≤ C₁ * (n : ℝ) := by
    have h1 : 1 / C₁ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn_ceil2)
    exact (div_le_iff₀' hC₁).mp h1
  have hB_lt : B < (n : ℝ) := by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : (Nat.ceil B : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_ceil3
    linarith
  have hlogn_gt : -2 * Real.log (C₁ / 2) < Real.log (n : ℝ) := by
    have h1 : Real.log B < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos _) hB_lt
    rwa [Real.log_exp] at h1
  set m : ℕ := multiplicity b (a ^ n)
  set s : ℕ := a ^ n / b ^ m
  have han0 : a ^ n ≠ 0 := pow_ne_zero n (by omega : a ≠ 0)
  have hm_dvd : b ^ m ∣ a ^ n := pow_multiplicity_dvd b (a ^ n)
  have hs_eq : b ^ m * s = a ^ n := Nat.mul_div_cancel' hm_dvd
  have hnb_dvd_s : ¬ b ∣ s := by
    intro hbs
    have hsucc : b ^ (m + 1) ∣ a ^ n := by
      rw [pow_succ, ← hs_eq]
      exact mul_dvd_mul_left (b ^ m) hbs
    have hle : m + 1 ≤ m := (Nat.pow_dvd_iff_le_multiplicity (by omega : b ≠ 1) han0).mp hsucc
    omega
  have hs_ne0 : s ≠ 0 := fun hs0 ↦ by
    rw [hs0, mul_zero] at hs_eq
    exact han0 hs_eq.symm
  have ha_eq : d * g = a := Nat.mul_div_cancel' hd_dvd
  have han_decomp : d ^ n * g ^ n = a ^ n := by
    rw [← mul_pow, ha_eq]
  have hgn_dvd_s : g ^ n ∣ s := by
    have h1 : g ^ n ∣ b ^ m * s := by
      rw [hs_eq, ← han_decomp]
      exact dvd_mul_left (g ^ n) (d ^ n)
    exact (hg_cop.pow n m).dvd_of_dvd_mul_left h1
  set t : ℕ := s / g ^ n
  have ht_eq : g ^ n * t = s := Nat.mul_div_cancel' hgn_dvd_s
  have ht_ne0 : t ≠ 0 := fun ht0 ↦ hs_ne0 (by rw [← ht_eq, ht0, mul_zero])
  have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero ht_ne0
  have hdn_eq : d ^ n = b ^ m * t := by
    apply Nat.mul_right_cancel (pow_pos (Nat.pos_of_ne_zero hg_ne0) n)
    calc d ^ n * g ^ n = a ^ n := han_decomp
      _ = b ^ m * s := hs_eq.symm
      _ = b ^ m * (g ^ n * t) := by rw [ht_eq]
      _ = b ^ m * t * g ^ n := by ring
  have : Fact p.Prime := ⟨hp⟩
  have hnu_t : C₁ * (n : ℝ) ≤ (multiplicity p t : ℝ) := by
    have h1 := hnu n m t ht_pos hdn_eq
    rwa [Nat.padicValNat_def] at h1
  have hvp_gn : multiplicity p (g ^ n) = 0 :=
    multiplicity_eq_zero_of_not_dvd fun hpgn ↦ hnp_g (hp.dvd_of_dvd_pow hpgn)
  have hvp_s : multiplicity p s = multiplicity p t := by
    rw [← ht_eq, Nat.multiplicity_mul (pow_ne_zero n hg_ne0) ht_ne0, hvp_gn, zero_add]
  set k : ℕ := Nat.floor (C₁ * (n : ℝ))
  have hk_ge1 : 1 ≤ k := Nat.le_floor (by simpa using hone_le)
  have hk_m₀ : m₀ ≤ k := Nat.le_floor hm₀_le
  have hk_le_vps : k ≤ multiplicity p s := by
    have h1 : (k : ℝ) ≤ C₁ * (n : ℝ) := Nat.floor_le (by positivity)
    rw [hvp_s]
    exact Nat.cast_le.mp (le_trans h1 hnu_t)
  have hpk_dvd_s : p ^ k ∣ s := dvd_trans (pow_dvd_pow p hk_le_vps) (pow_multiplicity_dvd p s)
  have hs_bound : C₂ * Real.log (k : ℝ) < (nonzeroDigitCount b s : ℝ) :=
    hm₀ k hk_m₀ s hpk_dvd_s hnb_dvd_s
  have hhalf_lt_k : (C₁ / 2) * (n : ℝ) < (k : ℝ) := by
    have h1 : C₁ * (n : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_cast1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
    have h2 : 2 * ((C₁ / 2) * (n : ℝ)) = C₁ * (n : ℝ) := by ring
    linarith
  have hlog_k : C₂ * Real.log ((C₁ / 2) * (n : ℝ)) < C₂ * Real.log (k : ℝ) :=
    mul_lt_mul_of_pos_left (Real.log_lt_log (mul_pos hhalf_pos hn_pos) hhalf_lt_k) hC₂
  have hlog_half : Real.log ((C₁ / 2) * (n : ℝ)) = Real.log (C₁ / 2) + Real.log (n : ℝ) :=
    Real.log_mul (ne_of_gt hhalf_pos) (ne_of_gt hn_pos)
  have hfinal_lt : (C₂ / 2) * Real.log (n : ℝ) < C₂ * Real.log ((C₁ / 2) * (n : ℝ)) := by
    rw [hlog_half]
    nlinarith
  have hcnt_eq : nonzeroDigitCount b (a ^ n) = nonzeroDigitCount b s := by
    rw [← hs_eq, mul_comm]
    exact nonzeroDigitCount_mul_pow hb
  rw [hcnt_eq]
  linarith

/-- **Corollary (`\label{thm:general-digit-sum}`, digital sum form)**: Under the hypotheses of
`general_digit_sum`, there exist $C > 0$ and $n_0 \in \mathbb{N}$ such that $s_b(a^n) > C \log n$
for all $n \ge n_0$. -/
theorem general_digit_sum_digitSum {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hirr : Irrational (Real.log (smallestCoprimeDivisor a b) / Real.log b)) :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, C * Real.log n < (Nat.digitSum b (a ^ n) : ℝ) := by
  obtain ⟨C, hC, n₀, hn₀⟩ := general_digit_sum ha hb hirr
  refine ⟨C, hC, n₀, fun n hn ↦ ?_⟩
  have hle : (nonzeroDigitCount b (a ^ n) : ℝ) ≤ (Nat.digitSum b (a ^ n) : ℝ) :=
    Nat.cast_le.mpr (nonzeroDigitCount_le_digitSum b (a ^ n))
  exact lt_of_lt_of_le (hn₀ n hn) hle

/-! ### Multiples of Powers of Three of the Form $10^k + 8$ -/

private lemma ten_pow_three_pow_mod (m : ℕ) :
    10 ^ (3 ^ m) ≡ 1 [MOD 3 ^ (m + 2)] ∧ ¬ 10 ^ (3 ^ m) ≡ 1 [MOD 3 ^ (m + 3)] := by
  induction m with
  | zero =>
    constructor <;> decide
  | succ m ih =>
    set x := 10 ^ (3 ^ m)
    have hx_ge1 : 1 ≤ x := Nat.one_le_pow _ 10 (by decide)
    have hdvd1 : 3 ^ (m + 2) ∣ x - 1 :=
      (Nat.modEq_iff_dvd' hx_ge1).mp ih.1.symm
    have hndvd2 : ¬ 3 ^ (m + 3) ∣ x - 1 := fun h ↦
      ih.2 ((Nat.modEq_iff_dvd' hx_ge1).mpr h).symm
    set q := (x - 1) / 3 ^ (m + 2)
    have hq_eq : 3 ^ (m + 2) * q = x - 1 := Nat.mul_div_cancel' hdvd1
    have hnq3 : ¬ 3 ∣ q := by
      intro h3q
      apply hndvd2
      rw [← hq_eq, show m + 3 = (m + 2) + 1 by omega, pow_succ]
      exact mul_dvd_mul_left (3 ^ (m + 2)) h3q
    have hx_pow : 10 ^ (3 ^ (m + 1)) = x ^ 3 := by
      dsimp only [x]
      rw [pow_succ, pow_mul]
    have hx_pow_ge1 : 1 ≤ x ^ 3 := Nat.one_le_pow _ x (by omega)
    have hexpand : x ^ 3 - 1 = 3 ^ (m + 3) * q +
        3 ^ (m + 4) * (3 ^ (m + 1) * q ^ 2 + 3 ^ (2 * m + 2) * q ^ 3) := by
      have hx_val : (x : ℤ) = 1 + (3 ^ (m + 2) : ℤ) * (q : ℤ) := by
        zify [hx_ge1] at hq_eq ⊢
        linarith
      have hp3 : (3 ^ (m + 3) : ℤ) = 3 * (3 ^ (m + 2) : ℤ) := by
        rw [show m + 3 = (m + 2) + 1 by omega, pow_succ']
      have hp4 : (3 ^ (m + 4) : ℤ) = 9 * (3 ^ (m + 2) : ℤ) := by
        rw [show m + 4 = (m + 2) + 2 by omega, pow_add]
        push_cast
        ring
      have hpow_m1 : (3 ^ (m + 1) : ℤ) = 3 * (3 ^ m : ℤ) := by
        rw [pow_succ']
      have hsq : (3 ^ (m + 2) : ℤ) ^ 2 = (3 ^ (m + 4) : ℤ) * (3 ^ m : ℤ) := by
        norm_cast
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      have hcu : (3 ^ (m + 2) : ℤ) ^ 3 = (3 ^ (m + 4) : ℤ) * (3 ^ (2 * m + 2) : ℤ) := by
        norm_cast
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      zify [hx_pow_ge1]
      rw [hx_val]
      calc (1 + (3 ^ (m + 2) : ℤ) * (q : ℤ)) ^ 3 - 1
          = 3 * (3 ^ (m + 2) : ℤ) * (q : ℤ) +
              3 * (3 ^ (m + 2) : ℤ) ^ 2 * (q : ℤ) ^ 2 +
              (3 ^ (m + 2) : ℤ) ^ 3 * (q : ℤ) ^ 3 := by ring
        _ = (3 ^ (m + 3) : ℤ) * (q : ℤ) +
              (3 ^ (m + 4) : ℤ) * ((3 ^ (m + 1) : ℤ) * (q : ℤ) ^ 2 +
                (3 ^ (2 * m + 2) : ℤ) * (q : ℤ) ^ 3) := by
          rw [hp3, hsq, hcu, hpow_m1]
          ring
    rw [hx_pow]
    refine ⟨?_, ?_⟩
    · refine ((Nat.modEq_iff_dvd' hx_pow_ge1).mpr ?_).symm
      rw [hexpand]
      refine dvd_add (dvd_mul_right _ _) ?_
      rw [show m + 4 = (m + 3) + 1 by omega, pow_succ]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · intro hmod
      have hdvd4 : 3 ^ (m + 4) ∣ x ^ 3 - 1 :=
        (Nat.modEq_iff_dvd' hx_pow_ge1).mp hmod.symm
      rw [hexpand] at hdvd4
      have hdvd_term : 3 ^ (m + 4) ∣ 3 ^ (m + 3) * q :=
        (Nat.dvd_add_left (dvd_mul_right _ _)).mp hdvd4
      rw [show m + 4 = (m + 3) + 1 by omega, pow_succ] at hdvd_term
      exact hnq3 ((mul_dvd_mul_iff_left (pow_ne_zero (m + 3) (by decide : 3 ≠ 0))).mp hdvd_term)

private lemma ten_pow_modEq_one_gcd {M x y : ℕ} (hcop : Nat.Coprime 10 M)
    (hx : 10 ^ x ≡ 1 [MOD M]) (hy : 10 ^ y ≡ 1 [MOD M]) :
    10 ^ (Nat.gcd x y) ≡ 1 [MOD M] := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | hx0
    · simpa using hy
    · have hx_pos : 0 < x := Nat.pos_of_ne_zero hx0
      have hmod_eq : 10 ^ (y % x) ≡ 1 [MOD M] := by
        have hdiv : x * (y / x) + y % x = y := Nat.div_add_mod y x
        have h1 : 10 ^ (x * (y / x)) * 10 ^ (y % x) ≡ 1 * 1 [MOD M] := by
          rw [← pow_add, hdiv, one_mul]
          exact hy
        have h2 : 10 ^ (x * (y / x)) ≡ 1 [MOD M] := by
          rw [pow_mul]
          simpa using hx.pow (y / x)
        have h3 : 10 ^ (x * (y / x)) * 10 ^ (y % x) ≡
            10 ^ (x * (y / x)) * 1 [MOD M] :=
          h1.trans (h2.symm.mul_right 1)
        exact h3.cancel_left_of_coprime (hcop.symm.pow_right _)
      rw [Nat.gcd_rec x y]
      exact ih (y % x) (Nat.mod_lt y hx_pos) hmod_eq hx

private lemma exists_pow_ten_add_eight_dvd_succ_succ (m : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ 3 ^ (m + 2) ∣ 10 ^ k + 8 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨1, le_rfl, by decide⟩
  set M := 3 ^ (m + 2)
  set L := 3 ^ m
  have hM_eq : M = 9 * L := by
    dsimp only [M, L]
    rw [show m + 2 = 2 + m by omega, pow_add]
    norm_num
  have hM_ge27 : 27 ≤ M := by
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hL3 : 3 ≤ L := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm1
    omega
  let S := { r : Fin M // r.val % 9 = 1 }
  have hcard_S : Fintype.card S = L := by
    rw [← Fintype.card_fin L]
    symm
    refine Fintype.card_of_bijective (f := fun t : Fin L ↦
      (⟨⟨9 * t.val + 1, by have := t.isLt; omega⟩, (by omega : (9 * t.val + 1) % 9 = 1)⟩ : S))
      ⟨?_, ?_⟩
    · intro a b hab
      have hval : 9 * a.val + 1 = 9 * b.val + 1 := congrArg (fun x : S ↦ x.1.1) hab
      ext
      omega
    · intro ⟨⟨rv, hrv⟩, hr⟩
      dsimp only at hr
      have hrv_lt : rv < 9 * L := hM_eq ▸ hrv
      refine ⟨⟨rv / 9, by omega⟩, ?_⟩
      ext
      dsimp only
      omega
  let f : Fin L → S := fun j ↦
    ⟨⟨10 ^ j.val % M, Nat.mod_lt _ (by omega)⟩, by
      have h9M : 9 ∣ M := ⟨L, hM_eq⟩
      rw [Nat.mod_mod_of_dvd _ h9M]
      have hmod9 : 10 ^ j.val ≡ 1 [MOD 9] := by
        simpa using (by decide : 10 ≡ 1 [MOD 9]).pow j.val
      exact hmod9⟩
  have hf_inj : Function.Injective f := by
    suffices hle : ∀ i j : Fin L, i.val ≤ j.val → f i = f j → i = j by
      intro i j hij
      rcases le_total i.val j.val with h | h
      · exact hle i j h hij
      · exact (hle j i h hij.symm).symm
    intro i j hij hEq
    have hmod : 10 ^ i.val ≡ 10 ^ j.val [MOD M] := congrArg (fun x : S ↦ x.1.1) hEq
    have hdecomp : 10 ^ j.val = 10 ^ i.val * 10 ^ (j.val - i.val) := by
      rw [← pow_add, Nat.add_sub_of_le hij]
    rw [hdecomp] at hmod
    have hcop10M : Nat.Coprime 10 M := (by decide : Nat.Coprime 10 3).pow_right (m + 2)
    have hdiff_mod : 10 ^ (j.val - i.val) ≡ 1 [MOD M] := by
      have h1 : 10 ^ i.val * 1 ≡ 10 ^ i.val * 10 ^ (j.val - i.val) [MOD M] := by
        simpa using hmod
      exact (h1.cancel_left_of_coprime (hcop10M.symm.pow_right i.val)).symm
    set d := j.val - i.val
    have hd_lt : d < L := by have := j.isLt; omega
    have hd0 : d = 0 := by
      by_contra hd_ne
      set g := Nat.gcd d L
      have hg_dvd_L : g ∣ L := Nat.gcd_dvd_right d L
      have hg_le_d : g ≤ d := Nat.gcd_le_left L (Nat.pos_of_ne_zero hd_ne)
      have hg_lt_L : g < L := lt_of_le_of_lt hg_le_d hd_lt
      have hg_dvd_prev : g ∣ 3 ^ (m - 1) := by
        obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hg_dvd_L
        rw [hr_eq] at hg_lt_L ⊢
        have hr_lt : r < m := by
          by_contra! hge
          have : 3 ^ m ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hge
          dsimp only [L] at hg_lt_L
          omega
        exact pow_dvd_pow 3 (by omega : r ≤ m - 1)
      have hgcd_mod : 10 ^ g ≡ 1 [MOD M] :=
        ten_pow_modEq_one_gcd hcop10M hdiff_mod (ten_pow_three_pow_mod m).1
      obtain ⟨q, hq⟩ := hg_dvd_prev
      have hprev_mod : 10 ^ (3 ^ (m - 1)) ≡ 1 [MOD M] := by
        rw [hq, pow_mul]
        simpa using hgcd_mod.pow q
      have hnot := (ten_pow_three_pow_mod (m - 1)).2
      rw [show m - 1 + 3 = m + 2 by omega] at hnot
      exact hnot hprev_mod
    ext
    omega
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard_S]⟩
  have htarget_mod : (M - 8) % 9 = 1 := by
    have : M = 9 * L := hM_eq
    omega
  let target : S := ⟨⟨M - 8, by omega⟩, htarget_mod⟩
  obtain ⟨j, hj⟩ := hf_bij.2 target
  have hrem_eq : 10 ^ j.val % M = M - 8 := congrArg (fun x : S ↦ x.1.1) hj
  refine ⟨j.val, ?_, ?_⟩
  · by_contra! hj0
    have hjeq0 : j.val = 0 := by omega
    rw [hjeq0, pow_zero, Nat.mod_eq_of_lt (by omega : 1 < M)] at hrem_eq
    omega
  · have hdiv : 10 ^ j.val % M + M * (10 ^ j.val / M) = 10 ^ j.val := Nat.mod_add_div _ M
    have hmul : M * (1 + 10 ^ j.val / M) = M + M * (10 ^ j.val / M) := by ring
    refine ⟨1 + 10 ^ j.val / M, ?_⟩
    omega

/-- **Remark (Section 4)**: Every power $3^n$ ($n \ge 1$) divides a positive integer of the form
$10^k + 8$ ($k \ge 1$), which has only two nonzero decimal digits. -/
theorem exists_pow_ten_add_eight_dvd_and_digits {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ 3 ^ n ∣ 10 ^ k + 8 ∧ nonzeroDigitCount 10 (10 ^ k + 8) = 2 := by
  obtain ⟨k, hk1, hdvd⟩ : ∃ k : ℕ, 1 ≤ k ∧ 3 ^ n ∣ 10 ^ k + 8 := by
    rcases le_or_gt n 2 with hn2 | hn3
    · refine ⟨1, le_rfl, dvd_trans (pow_dvd_pow 3 hn2) (by decide)⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact exists_pow_ten_add_eight_dvd_succ_succ m
  refine ⟨k, hk1, hdvd, ?_⟩
  have h10k_ge : 10 ≤ 10 ^ k := by
    calc 10 = 10 ^ 1 := (pow_one 10).symm
      _ ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hk1
  have hsplit : 8 + 10 ^ k * 1 = 10 ^ k + 8 := by ring
  rw [← hsplit, nonzeroDigitCount_add_mul_pow (by decide : 2 ≤ 10) (by omega : 8 < 10 ^ k),
    nonzeroDigitCount_of_lt (by decide) (by decide),
    nonzeroDigitCount_of_lt (by decide) (by decide)]

end Papers.arxiv_2511_15850
