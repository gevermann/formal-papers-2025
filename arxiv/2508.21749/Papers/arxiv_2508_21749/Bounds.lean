module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Weller, Norbert Zeh, "When Many
   Trees Go to War: On Sets of Phylogenetic Trees With Almost No Common Structure",
   arXiv:2508.21749v3, https://arxiv.org/abs/2508.21749, DOI:
   https://doi.org/10.46298/dmtcs.16446. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.DoubleFactorial
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Factorial, Double-Factorial, and Logarithmic Bounds

This file formalizes the elementary counting and analytic inequalities from Section 2
(Preliminaries) of Weller and Zeh, *When Many Trees Go to War: On Sets of Phylogenetic Trees
With Almost No Common Structure* (`arXiv:2508.21749v3`), together with auxiliary base-2
logarithmic estimates used in the rooted and unrooted lower-bound arguments.

## Main declarations

- `Papers.arxiv_2508_21749.obs_double_fac_eq`:
  `(2 * k - 1)‼ = (2 * k)! / (2 ^ k * k !)` in `ℕ` and `ℝ`.
- `Papers.arxiv_2508_21749.obs_binom_bound`:
  `(a + b)! ≤ 2 ^ (a + b) * a ! * b !`.
- `Papers.arxiv_2508_21749.lem_not_quite_e`:
  `1 / Real.exp 1 < (n / (n + 1 : ℝ)) ^ n ≤ 1 / 2` for `1 ≤ n`.
- `Papers.arxiv_2508_21749.lem_fac_bound`:
  `(n / Real.exp 1) ^ n < (n ! : ℝ) < (n / 2 : ℝ) ^ n` for `6 ≤ n`.
- `Papers.arxiv_2508_21749.lem_double_fac_bound`:
  `((2 * n - 3)‼ : ℝ) > (n / 2 : ℝ) ^ n` for `5 ≤ n`.

## Source correspondence

- `main.tex` (`arXiv:2508.21749v3`):
  - Observation 1 (`obs:double-fac-eq`, `main.tex:493-495`):
    `obs_double_fac_eq`, `obs_double_fac_eq_real`.
  - Observation 2 (`obs:binom-bound`, `main.tex:504-506`): `obs_binom_bound`.
  - Lemma 3 (`lem:not-quite-e`, `main.tex:510-526`): `lem_not_quite_e`.
  - Lemma 4 (`lem:fac-bound`, `main.tex:529-548`): `lem_fac_bound`.
  - Lemma 5 (`lem:double-fac-bound`, `main.tex:551-568`): `lem_double_fac_bound`.
-/

public section

open scoped Nat

namespace Papers.arxiv_2508_21749

/-- Observation `obs:double-fac-eq` in `ℕ`: `(2 * k - 1)‼ = (2 * k)! / (2 ^ k * k !)`. -/
theorem obs_double_fac_eq (k : ℕ) : (2 * k - 1)‼ = (2 * k)! / (2 ^ k * k !) := by
  have h := Nat.factorial_two_mul k
  have hpos : 0 < 2 ^ k * k ! := by positivity
  calc
    (2 * k - 1)‼ = (2 * k - 1)‼ * (2 ^ k * k !) / (2 ^ k * k !) :=
      (Nat.mul_div_cancel _ hpos).symm
    _ = (2 * k)! / (2 ^ k * k !) := by rw [← mul_assoc, ← h]

/-- Observation `obs:double-fac-eq` in `ℝ`:
`((2 * k - 1)‼ : ℝ) = ((2 * k)! : ℝ) / (2 ^ k * (k ! : ℝ))`. -/
theorem obs_double_fac_eq_real (k : ℕ) :
    ((2 * k - 1)‼ : ℝ) = ((2 * k)! : ℝ) / (2 ^ k * (k ! : ℝ)) :=
  Nat.cast_doubleFactorial_two_mul_sub_one (K := ℝ) k

/-- Observation `obs:binom-bound`: `(a + b)! ≤ 2 ^ (a + b) * a ! * b !` for all `a, b : ℕ`. -/
theorem obs_binom_bound (a b : ℕ) : (a + b)! ≤ 2 ^ (a + b) * a ! * b ! := by
  have hch : (a + b).choose a * a ! * b ! = (a + b)! := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rwa [Nat.add_sub_cancel_left] at this
  have hle : (a + b).choose a ≤ 2 ^ (a + b) := by
    calc
      (a + b).choose a ≤ ∑ i ∈ Finset.range (a + b + 1), (a + b).choose i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (a + b) := Nat.sum_range_choose (a + b)
  calc
    (a + b)! = (a + b).choose a * a ! * b ! := hch.symm
    _ ≤ 2 ^ (a + b) * a ! * b ! := by gcongr

/-- Lemma `lem:not-quite-e`: for all `n ≥ 1`,
`1 / Real.exp 1 < ((n : ℝ) / (n + 1)) ^ n ≤ 1 / 2`. -/
theorem lem_not_quite_e {n : ℕ} (hn : 1 ≤ n) :
    1 / Real.exp 1 < ((n : ℝ) / (n + 1 : ℝ)) ^ n ∧
      ((n : ℝ) / (n + 1 : ℝ)) ^ n ≤ 1 / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnp_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hprod : ((n : ℝ) / ((n : ℝ) + 1)) ^ n * (((n : ℝ) + 1) / (n : ℝ)) ^ n = 1 := by
    rw [← mul_pow]
    have hmul : ((n : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / (n : ℝ)) = 1 := by
      field_simp
    rw [hmul, one_pow]
  have hratio_pos : (0 : ℝ) < (((n : ℝ) + 1) / (n : ℝ)) ^ n := by positivity
  constructor
  · have hadd : (1 : ℝ) + 1 / (n : ℝ) < Real.exp (1 / (n : ℝ)) := by
      have hne : (1 : ℝ) / (n : ℝ) ≠ 0 := by positivity
      linarith [Real.add_one_lt_exp hne]
    have hpow : ((1 : ℝ) + 1 / (n : ℝ)) ^ n < (Real.exp (1 / (n : ℝ))) ^ n :=
      pow_lt_pow_left₀ hadd (by positivity) (by omega)
    have hexp : (Real.exp (1 / (n : ℝ))) ^ n = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    have hinv : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp
    rw [← hinv, hexp] at hpow
    rw [one_div, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
    calc
      (1 : ℝ) = ((n : ℝ) / ((n : ℝ) + 1)) ^ n * (((n : ℝ) + 1) / (n : ℝ)) ^ n := hprod.symm
      _ < ((n : ℝ) / ((n : ℝ) + 1)) ^ n * Real.exp 1 := by gcongr
  · have hinv_ge : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have hbern : (2 : ℝ) ≤ (1 + 1 / (n : ℝ)) ^ n := by
      have h1 : (1 : ℝ) + (n : ℝ) * (1 / (n : ℝ)) ≤ (1 + 1 / (n : ℝ)) ^ n :=
        one_add_mul_le_pow (by linarith) n
      have hmul : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
      linarith
    have hinv : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp
    rw [← hinv] at hbern
    have hle : ((n : ℝ) / ((n : ℝ) + 1)) ^ n * 2 ≤
        ((n : ℝ) / ((n : ℝ) + 1)) ^ n * (((n : ℝ) + 1) / (n : ℝ)) ^ n := by
      gcongr
    linarith

/-- Lower bound of Lemma `lem:fac-bound` valid for all `n ≥ 1`:
`(n / Real.exp 1) ^ n < (n ! : ℝ)`. -/
theorem fac_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / Real.exp 1) ^ n < (n ! : ℝ) := by
  have hst := Stirling.le_factorial_stirling n
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hrad : (1 : ℝ) < 2 * Real.pi * (n : ℝ) := by nlinarith
  have hsqrt : (1 : ℝ) < Real.sqrt (2 * Real.pi * (n : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hrad
  have hpow_pos : (0 : ℝ) < ((n : ℝ) / Real.exp 1) ^ n := by positivity
  calc
    ((n : ℝ) / Real.exp 1) ^ n = 1 * ((n : ℝ) / Real.exp 1) ^ n := (one_mul _).symm
    _ < Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by gcongr
    _ ≤ (n ! : ℝ) := hst

/-- Lemma `lem:fac-bound`: for all `n ≥ 6`,
`(n / Real.exp 1) ^ n < (n ! : ℝ) < (n / 2 : ℝ) ^ n`. -/
theorem lem_fac_bound {n : ℕ} (hn : 6 ≤ n) :
    ((n : ℝ) / Real.exp 1) ^ n < (n ! : ℝ) ∧
      (n ! : ℝ) < ((n : ℝ) / 2) ^ n := by
  refine ⟨fac_lower_bound (by omega), ?_⟩
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have hnqe := (lem_not_quite_e (n := k) (by omega)).2
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hkp_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hid : ((k : ℝ) / 2) ^ k =
        (((k : ℝ) + 1) / 2) ^ k * ((k : ℝ) / ((k : ℝ) + 1)) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      ((k : ℝ) + 1) * (k ! : ℝ)
        < ((k : ℝ) + 1) * ((k : ℝ) / 2) ^ k := by gcongr
      _ = (((k : ℝ) + 1) / 2) ^ (k + 1) * (2 * ((k : ℝ) / ((k : ℝ) + 1)) ^ k) := by
          rw [hid, pow_succ']
          ring
      _ ≤ (((k : ℝ) + 1) / 2) ^ (k + 1) * (2 * (1 / 2)) := by gcongr
      _ = (((k : ℝ) + 1) / 2) ^ (k + 1) := by ring

/-- Lemma `lem:double-fac-bound`: for all `n ≥ 5`,
`((2 * n - 3)‼ : ℝ) > ((n : ℝ) / 2) ^ n`. -/
theorem lem_double_fac_bound {n : ℕ} (hn : 5 ≤ n) :
    ((n : ℝ) / 2) ^ n < ((2 * n - 3)‼ : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h7 : (2 * 5 - 3)‼ = 105 := by decide
    rw [h7]
    norm_num
  | succ k hk ih =>
    have hnqe := (lem_not_quite_e (n := k) (by omega)).1
    have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he_gt : (1 : ℝ) / 3 < 1 / Real.exp 1 := one_div_lt_one_div_of_lt (Real.exp_pos 1) hexp_lt
    have hk_ge5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
    have hprod_gt : (1 : ℝ) < ((2 * (k : ℝ) - 1) / ((k : ℝ) + 1)) *
        (2 * ((k : ℝ) / ((k : ℝ) + 1)) ^ k) := by
      have hrat : (3 : ℝ) / 2 ≤ (2 * (k : ℝ) - 1) / ((k : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h2 : (2 : ℝ) / 3 < 2 * ((k : ℝ) / ((k : ℝ) + 1)) ^ k := by linarith
      calc
        (1 : ℝ) = (3 / 2) * (2 / 3) := by norm_num
        _ < (3 / 2) * (2 * ((k : ℝ) / ((k : ℝ) + 1)) ^ k) := by gcongr
        _ ≤ ((2 * (k : ℝ) - 1) / ((k : ℝ) + 1)) * (2 * ((k : ℝ) / ((k : ℝ) + 1)) ^ k) := by
            gcongr
    have hrec : (2 * (k + 1) - 3)‼ = (2 * k - 1) * (2 * k - 3)‼ := by
      have hsub1 : 2 * (k + 1) - 3 = (2 * k - 3) + 2 := by omega
      have hsub2 : (2 * k - 3) + 2 = 2 * k - 1 := by omega
      rw [hsub1, Nat.doubleFactorial_add_two, hsub2]
    have hcast_sub : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hrec, Nat.cast_mul, hcast_sub, Nat.cast_add, Nat.cast_one]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hkp_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hid : (((k : ℝ) + 1) / 2) ^ (k + 1) *
        (((2 * (k : ℝ) - 1) / ((k : ℝ) + 1)) * (2 * ((k : ℝ) / ((k : ℝ) + 1)) ^ k)) =
        (2 * (k : ℝ) - 1) * ((k : ℝ) / 2) ^ k := by
      have hsimp : (((k : ℝ) + 1) / 2) * ((k : ℝ) / ((k : ℝ) + 1)) = (k : ℝ) / 2 := by field_simp
      calc
        (((k : ℝ) + 1) / 2) ^ (k + 1) *
            (((2 * (k : ℝ) - 1) / ((k : ℝ) + 1)) * (2 * ((k : ℝ) / ((k : ℝ) + 1)) ^ k))
          = ((((k : ℝ) + 1) / 2) * ((k : ℝ) / ((k : ℝ) + 1))) ^ k *
              (2 * (((k : ℝ) + 1) / 2) * ((2 * (k : ℝ) - 1) / ((k : ℝ) + 1))) := by
              rw [pow_succ', mul_pow]; ring
        _ = ((k : ℝ) / 2) ^ k * (2 * (k : ℝ) - 1) := by
              rw [hsimp]
              congr 1
              field_simp
        _ = (2 * (k : ℝ) - 1) * ((k : ℝ) / 2) ^ k := mul_comm _ _
    calc
      (((k : ℝ) + 1) / 2) ^ (k + 1)
        = (((k : ℝ) + 1) / 2) ^ (k + 1) * 1 := (mul_one _).symm
      _ < (((k : ℝ) + 1) / 2) ^ (k + 1) *
          (((2 * (k : ℝ) - 1) / ((k : ℝ) + 1)) * (2 * ((k : ℝ) / ((k : ℝ) + 1)) ^ k)) := by
          gcongr
      _ = (2 * (k : ℝ) - 1) * ((k : ℝ) / 2) ^ k := hid
      _ < (2 * (k : ℝ) - 1) * ((2 * k - 3)‼ : ℝ) := by
          have h2k : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
          gcongr

/-- Base-2 logarithm satisfies `Real.logb 2 x ≤ x` for all `1 ≤ x`. -/
theorem logb2_le_self {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ x := by
  have hx_pos : 0 < x := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, div_le_iff₀ hlog2]
  have hlogx2 : Real.log x = Real.log (x / 2) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    ring_nf
  have hle_half : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  nlinarith

/-- For `2 ≤ n`, `(n - 1) * (logb 2 n - logb 2 (n - 1)) < 2`. -/
theorem mul_logb2_diff_lt_two {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) - 1) * (Real.logb 2 n - Real.logb 2 ((n : ℝ) - 1)) < 2 := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : Real.logb 2 n - Real.logb 2 ((n : ℝ) - 1) =
      Real.log ((n : ℝ) / ((n : ℝ) - 1)) / Real.log 2 := by
    rw [Real.logb, Real.logb, ← sub_div, Real.log_div hn_pos.ne' hn1_pos.ne']
  rw [hsub]
  have hlog_le : Real.log ((n : ℝ) / ((n : ℝ) - 1)) ≤ 1 / ((n : ℝ) - 1) := by
    calc
      Real.log ((n : ℝ) / ((n : ℝ) - 1))
        ≤ (n : ℝ) / ((n : ℝ) - 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = 1 / ((n : ℝ) - 1) := by field_simp; ring
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  calc
    ((n : ℝ) - 1) * (Real.log ((n : ℝ) / ((n : ℝ) - 1)) / Real.log 2)
      ≤ ((n : ℝ) - 1) * ((1 / ((n : ℝ) - 1)) / Real.log 2) := by gcongr
    _ = 1 / Real.log 2 := by field_simp
    _ < 1 / ((1 : ℝ) / 2) := one_div_lt_one_div_of_lt (by norm_num) hlog2_gt
    _ = 2 := by norm_num

end Papers.arxiv_2508_21749
