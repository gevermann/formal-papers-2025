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
public import Papers.arxiv_2511_15850.Digits

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Digital Sums of Powers of Two

This module formalizes Section 3 of David G. Radcliffe, *Elementary Bounds on Digital Sums of
Powers, Factorials, and LCMs* (`arXiv:2511.15850`, 2026), establishing lower bounds on the
nonzero decimal digit count $c_{10}(N)$ and decimal digital sum $s_{10}(N)$ for integers
divisible by large powers of $2$ and not divisible by $10$.

## Main declarations

- `Papers.arxiv_2511_15850.digit_sum_bound_two_pow`:
  if $(e_k)$ satisfies $e_1 \ge 1$ and $2^{e_j} > 10^{e_{j-1}}$ for all $j \ge 2$, and
  $2^{e_k} \mid N$ while $10 \nmid N$, then $c_{10}(N) \ge k$.
- `Papers.arxiv_2511_15850.digit_sum_bound_two_pow_le_digitSum`:
  under the same hypotheses, $s_{10}(N) \ge k$.
- `Papers.arxiv_2511_15850.even_powers_base_ten_limit`:
  if $2 \mid a$, $10 \nmid a$, and $n > 1$, then $c_{10}(a^n) \ge \log_4 n$.
- `Papers.arxiv_2511_15850.even_powers_base_ten_limit_digitSum`:
  under the same hypotheses, $s_{10}(a^n) \ge \log_4 n$.

## Source correspondence

- `sections/03-digital-sums-of-powers-of-two.tex`,
  Theorem `\label{thm:digit-sum-bound-2-to-n}`:
  `digit_sum_bound_two_pow`, `digit_sum_bound_two_pow_le_digitSum`.
- `sections/03-digital-sums-of-powers-of-two.tex`,
  Corollary `\label{even-powers-base-ten-limit}`:
  `even_powers_base_ten_limit`, `even_powers_base_ten_limit_digitSum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_15850

private lemma one_le_seq_of_step {e : ℕ → ℕ} (he1 : 1 ≤ e 1)
    (he_step : ∀ j, 2 ≤ j → 10 ^ e (j - 1) < 2 ^ e j) : ∀ {k : ℕ}, 1 ≤ k → 1 ≤ e k
  | 0, hk => by omega
  | 1, _ => he1
  | k + 2, _ => by
    have hlt := he_step (k + 2) (by omega)
    by_contra! h0
    have hez : e (k + 2) = 0 := by omega
    have hpos : 1 ≤ 10 ^ e (k + 2 - 1) := Nat.one_le_pow _ 10 (by decide)
    rw [hez, pow_zero] at hlt
    omega

private lemma seq_mono_step {e : ℕ → ℕ}
    (he_step : ∀ j, 2 ≤ j → 10 ^ e (j - 1) < 2 ^ e j) {j : ℕ} (hj : 2 ≤ j) :
    e (j - 1) ≤ e j := by
  have hlt := he_step j hj
  by_contra! hgt
  have h2_le_10 : 2 ^ e (j - 1) ≤ 10 ^ e (j - 1) :=
    Nat.pow_le_pow_left (by decide) (e (j - 1))
  have h2_lt_2 : 2 ^ e j < 2 ^ e (j - 1) :=
    Nat.pow_lt_pow_right (by decide) hgt
  omega

private lemma four_pow_seq_step (j : ℕ) (hj : 2 ≤ j) :
    10 ^ 4 ^ (j - 1 - 1) < 2 ^ 4 ^ (j - 1) := by
  have hj_eq : j - 1 = (j - 2) + 1 := by omega
  have hj_sub : j - 1 - 1 = j - 2 := by omega
  rw [hj_sub, hj_eq, pow_succ', pow_mul]
  have h24 : (2 : ℕ) ^ 4 = 16 := by decide
  rw [h24]
  exact Nat.pow_lt_pow_left (by decide : 10 < 16) (pow_ne_zero (j - 2) (by decide))

private lemma not_ten_dvd_pow {a : ℕ} (h2 : 2 ∣ a) (h10 : ¬ 10 ∣ a) (n : ℕ) :
    ¬ 10 ∣ a ^ n := by
  intro h10_pow
  have h5_pow : 5 ∣ a ^ n := dvd_trans (by decide : 5 ∣ 10) h10_pow
  have h5 : 5 ∣ a := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h5_pow
  have h25 : 2 * 5 ∣ a :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 5) h2 h5
  exact h10 (by simpa using h25)

/-- If $(e_k)$ satisfies $e_1 \ge 1$ and $2^{e_j} > 10^{e_{j-1}}$ for all $j \ge 2$, and
$N$ is divisible by $2^{e_k}$ ($k \ge 1$) but not divisible by $10$, then $c_{10}(N) \ge k$. -/
theorem digit_sum_bound_two_pow {e : ℕ → ℕ} (he1 : 1 ≤ e 1)
    (he_step : ∀ j, 2 ≤ j → 10 ^ e (j - 1) < 2 ^ e j)
    {k N : ℕ} (hk : 1 ≤ k) (h_dvd : 2 ^ e k ∣ N) (h_ndvd : ¬ 10 ∣ N) :
    k ≤ nonzeroDigitCount 10 N := by
  induction k generalizing N with
  | zero => omega
  | succ k ih =>
    have hN_ne : N ≠ 0 := by
      rintro rfl
      exact h_ndvd (dvd_zero 10)
    rcases eq_or_ne k 0 with rfl | hk0
    · exact one_le_nonzeroDigitCount (b := 10) (by omega)
    · have hk1 : 1 ≤ k := by omega
      set M := 10 ^ e k
      set q := N / M
      set r := N % M
      have hM_pos : 0 < M := pow_pos (by decide) _
      have hr_lt : r < M := Nat.mod_lt N hM_pos
      have hdiv : M * q + r = N := Nat.div_add_mod N M
      have hN_ge : 2 ^ e (k + 1) ≤ N := Nat.le_of_dvd (by omega) h_dvd
      have hM_lt : M < 2 ^ e (k + 1) := by
        simpa [M] using he_step (k + 1) (by omega)
      have hq_pos : 1 ≤ q := Nat.div_pos (by omega) hM_pos
      have he_le : e k ≤ e (k + 1) := by
        simpa using seq_mono_step he_step (j := k + 1) (by omega)
      have h2ek_dvd_N : 2 ^ e k ∣ N :=
        dvd_trans (pow_dvd_pow 2 he_le) h_dvd
      have h2ek_dvd_Mq : 2 ^ e k ∣ M * q :=
        dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) (e k)) q
      have hr_dvd : 2 ^ e k ∣ r := by
        rw [← hdiv] at h2ek_dvd_N
        exact (Nat.dvd_add_right h2ek_dvd_Mq).mp h2ek_dvd_N
      have hek_pos : 1 ≤ e k := one_le_seq_of_step he1 he_step hk1
      have h10_dvd_Mq : 10 ∣ M * q :=
        dvd_mul_of_dvd_left (dvd_pow_self 10 (by omega : e k ≠ 0)) q
      have hr_ndvd : ¬ 10 ∣ r := by
        intro hr10
        apply h_ndvd
        rw [← hdiv]
        exact dvd_add h10_dvd_Mq hr10
      have ih_r : k ≤ nonzeroDigitCount 10 r := ih hk1 hr_dvd hr_ndvd
      have hsplit : nonzeroDigitCount 10 N = nonzeroDigitCount 10 r + nonzeroDigitCount 10 q := by
        have hN_eq : r + M * q = N := by omega
        rw [← hN_eq]
        exact nonzeroDigitCount_add_mul_pow (by decide : 2 ≤ 10) hr_lt
      have hq_count : 1 ≤ nonzeroDigitCount 10 q := one_le_nonzeroDigitCount (b := 10) hq_pos
      omega

/-- Under the hypotheses of `digit_sum_bound_two_pow`, the decimal digital sum satisfies
$s_{10}(N) \ge k$. -/
theorem digit_sum_bound_two_pow_le_digitSum {e : ℕ → ℕ} (he1 : 1 ≤ e 1)
    (he_step : ∀ j, 2 ≤ j → 10 ^ e (j - 1) < 2 ^ e j)
    {k N : ℕ} (hk : 1 ≤ k) (h_dvd : 2 ^ e k ∣ N) (h_ndvd : ¬ 10 ∣ N) :
    k ≤ Nat.digitSum 10 N :=
  le_trans (digit_sum_bound_two_pow he1 he_step hk h_dvd h_ndvd)
    (nonzeroDigitCount_le_digitSum 10 N)

/-- If $a$ is a positive integer divisible by $2$ and not divisible by $10$, then
$c_{10}(a^n) \ge \log_4 n$ for all $n > 1$. -/
theorem even_powers_base_ten_limit {a n : ℕ} (h2 : 2 ∣ a) (h10 : ¬ 10 ∣ a) (hn : 1 < n) :
    Real.log n / Real.log 4 ≤ (nonzeroDigitCount 10 (a ^ n) : ℝ) := by
  let e : ℕ → ℕ := fun k ↦ 4 ^ (k - 1)
  have he1 : 1 ≤ e 1 := by simp [e]
  let k : ℕ := Nat.clog 4 n
  have hk1 : 1 ≤ k := Nat.clog_pos (by decide : 1 < 4) hn
  have hek_lt_n : e k < n :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mp (by omega : k - 1 < k)
  have h_dvd : 2 ^ e k ∣ a ^ n :=
    dvd_trans (pow_dvd_pow 2 (by omega : e k ≤ n)) (pow_dvd_pow_of_dvd h2 n)
  have h_ndvd : ¬ 10 ∣ a ^ n := not_ten_dvd_pow h2 h10 n
  have hk_le_count : k ≤ nonzeroDigitCount 10 (a ^ n) :=
    digit_sum_bound_two_pow he1 four_pow_seq_step hk1 h_dvd h_ndvd
  have hn_le_pow : n ≤ 4 ^ k := Nat.le_pow_clog (by decide : 1 < 4) n
  have hlog_le : Real.log n ≤ (k : ℝ) * Real.log 4 := by
    have hcast : (n : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast hn_le_pow
    calc Real.log n ≤ Real.log ((4 : ℝ) ^ k) := Real.log_le_log (by positivity) hcast
      _ = (k : ℝ) * Real.log 4 := Real.log_pow 4 k
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  have hdiv_le : Real.log n / Real.log 4 ≤ (k : ℝ) := (div_le_iff₀ hlog4_pos).mpr hlog_le
  have hk_cast : (k : ℝ) ≤ (nonzeroDigitCount 10 (a ^ n) : ℝ) := Nat.cast_le.mpr hk_le_count
  linarith

/-- If $a$ is a positive integer divisible by $2$ and not divisible by $10$, then
$s_{10}(a^n) \ge \log_4 n$ for all $n > 1$. -/
theorem even_powers_base_ten_limit_digitSum {a n : ℕ} (h2 : 2 ∣ a) (h10 : ¬ 10 ∣ a)
    (hn : 1 < n) :
    Real.log n / Real.log 4 ≤ (Nat.digitSum 10 (a ^ n) : ℝ) :=
  le_trans (even_powers_base_ten_limit h2 h10 hn)
    (Nat.cast_le.mpr (nonzeroDigitCount_le_digitSum 10 (a ^ n)))

end Papers.arxiv_2511_15850
