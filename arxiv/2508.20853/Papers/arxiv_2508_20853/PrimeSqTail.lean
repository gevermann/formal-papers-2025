module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Ingrid Vukusic, "Bounds for
   sets of remainders", arXiv:2508.20853 (v1), https://arxiv.org/abs/2508.20853v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Prime-Square Tail Estimate (`arXiv:2508.20853`)

Formalization of the prime-square tail estimate $\sum_{p > n} p^{-2} = O(1 / (n \log n))$ from
Section 3 of Omkar Baraskar and Ingrid Vukusic, *Bounds for sets of remainders*
(`arXiv:2508.20853v1`, `main.tex`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2508_20853.summable_primeSqTail_gt`:
  summability of `1 / p ^ 2` restricted to primes `p > n`.
- `Papers.arxiv_2508_20853.exists_primeSqTail_le`:
  explicit constant `C > 0` with `∑' p > n, 1 / p ^ 2 ≤ C / (n * Real.log n)` for `n ≥ 2`.
- `Papers.arxiv_2508_20853.primeSqTail_isBigO`:
  asymptotic bound `=O[Filter.atTop]` for `∑' p > n, 1 / p ^ 2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.20853v1`), Section 3:
- `\label{lem:psquared_sum_est}` (lines 369–388): `summable_primeSqTail_gt`,
  `exists_primeSqTail_le`, `primeSqTail_isBigO` (proved via `Chebyshev.pi_le_log4_mul_div`,
  telescoping of `1 / (m + 1) ^ 2`, and `Chebyshev.pi_ge_of_four_le`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_20853

section PrimeSqTailHelpers

private lemma four_le_rpow_quarter {x : ℝ} (hx : 256 ≤ x) : (4 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
  have hpow : (4 : ℝ) ^ (4 : ℕ) ≤ x := by
    calc (4 : ℝ) ^ (4 : ℕ) = 256 := by norm_num
      _ ≤ x := hx
  have h1 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rwa [← Real.rpow_natCast (4 : ℝ) 4, ← Real.rpow_mul (by norm_num),
    show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1

private lemma rpow_quarter_mul_self {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = Real.sqrt x := by
  rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  norm_num

private lemma log_le_sqrt_of_ge_256 {x : ℝ} (hx : 256 ≤ x) : Real.log x ≤ Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have h4 : (4 : ℝ) ≤ x ^ (1 / 4 : ℝ) := four_le_rpow_quarter hx
  have hlog_eq : Real.log x = 4 * Real.log (x ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow hx_pos]; ring
  have hlog_le : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 4 : ℝ))]
  have hmul : 4 * x ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hx_pos.le _)
  have hsq : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = Real.sqrt x := rpow_quarter_mul_self hx_pos.le
  linarith

private lemma nth_prime_ge_div_sixteen (k : ℕ) :
    (1 / 16 : ℝ) * ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) ≤ (Nat.nth Nat.Prime k : ℝ) := by
  by_cases hk : k < 3000
  · have hpow : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ 12 := by
      have hk1 : k + 1 ≤ 2 ^ 12 := by omega
      exact_mod_cast hk1
    have hlog_le : Real.log ((k : ℝ) + 1) ≤ 16 := by
      have h1 : Real.log ((k : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ 12) :=
        Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at h1
      have hl2 := Real.log_two_lt_d9
      norm_num at hl2 h1
      linarith
    have hnth : ((k : ℝ) + 1) ≤ (Nat.nth Nat.Prime k : ℝ) := by
      have h := Nat.add_two_le_nth_prime k
      exact_mod_cast (by omega : k + 1 ≤ Nat.nth Nat.Prime k)
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    nlinarith
  · push Not at hk
    set K1 : ℝ := (k : ℝ) + 1
    have hK1_ge : (3001 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 3001 ≤ k + 1)
    change 3001 ≤ K1 at hK1_ge
    have hlogK1_ge : 759 / 100 ≤ Real.log K1 := by
      have h2048 : (2 : ℝ) ^ 11 ≤ K1 := by linarith
      have h1 : Real.log ((2 : ℝ) ^ 11) ≤ Real.log K1 := Real.log_le_log (by positivity) h2048
      rw [Real.log_pow] at h1
      have hl2 := Real.log_two_gt_d9
      norm_num at hl2 h1
      linarith
    set x : ℝ := (1 / 16 : ℝ) * K1 * Real.log K1
    have hx_ge : 256 ≤ x := by
      dsimp only [x]
      nlinarith
    have hx_gt1 : 1 < x := by linarith
    have hK1_le_xsq : K1 ≤ x ^ 2 := by
      have hx2 : x ^ 2 = ((K1 * Real.log K1 ^ 2) / 256) * K1 := by dsimp [x]; ring
      have hcoef : 1 ≤ (K1 * Real.log K1 ^ 2) / 256 := by nlinarith
      nlinarith
    have hlogx_ge : (1 / 2 : ℝ) * Real.log K1 ≤ Real.log x := by
      have h1 : Real.log K1 ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) hK1_le_xsq
      rw [Real.log_pow] at h1
      norm_num at h1
      linarith
    have hlogx_pos : 0 < Real.log x := by linarith
    have hpi_ub := Chebyshev.pi_le_log4_mul_div hx_gt1
    have hsqrt_le : Real.sqrt x ≤ x / Real.log x :=
      (le_div_iff₀ hlogx_pos).mpr (by
        calc Real.sqrt x * Real.log x ≤ Real.sqrt x * Real.sqrt x :=
              mul_le_mul_of_nonneg_left (log_le_sqrt_of_ge_256 hx_ge) (Real.sqrt_nonneg x)
          _ = x := Real.mul_self_sqrt (by linarith))
    have hlog_sqrt : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt (by linarith)
    have hterm1 : Real.log 4 * x / Real.log (Real.sqrt x) ≤ 3 * x / Real.log x := by
      rw [hlog_sqrt, Real.log_four_eq]
      have hcoef : 4 * Real.log 2 ≤ 3 := by linarith [Real.log_two_lt_d9]
      have hsimp : 2 * Real.log 2 * x / (Real.log x / 2) = (4 * Real.log 2) * (x / Real.log x) := by
        ring
      rw [hsimp, show 3 * x / Real.log x = 3 * (x / Real.log x) by ring]
      exact mul_le_mul_of_nonneg_right hcoef (div_nonneg (by linarith) hlogx_pos.le)
    have hpi_lt :
        (Nat.primeCounting ⌊x⌋₊ : ℝ) < (Nat.primeCounting (Nat.nth Nat.Prime k) : ℝ) := by
      have hpi_nth : Nat.primeCounting (Nat.nth Nat.Prime k) = k + 1 :=
        Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime k
      have hbound : 4 * x / Real.log x ≤ K1 / 2 := by
        rw [div_le_iff₀ hlogx_pos]
        have h1 : 4 * x = (1 / 4 : ℝ) * K1 * Real.log K1 := by dsimp [x]; ring
        nlinarith
      have hsum4 : 3 * x / Real.log x + x / Real.log x = 4 * x / Real.log x := by ring
      have hpi_real : (Nat.primeCounting ⌊x⌋₊ : ℝ) < K1 := by linarith
      simpa [hpi_nth, K1] using hpi_real
    have hpi_nat : Nat.primeCounting ⌊x⌋₊ < Nat.primeCounting (Nat.nth Nat.Prime k) := by
      exact_mod_cast hpi_lt
    have hfl_lt : ⌊x⌋₊ < Nat.nth Nat.Prime k := Nat.monotone_primeCounting.reflect_lt hpi_nat
    have hx_lt_fl : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hfl_cast : ((⌊x⌋₊ : ℝ) + 1) ≤ (Nat.nth Nat.Prime k : ℝ) := by exact_mod_cast hfl_lt
    exact (hx_lt_fl.trans_le hfl_cast).le

private lemma tsum_primeSqTail_le_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (∑' p : Nat.Primes, if n < (p : ℕ) then 1 / ((p : ℝ) ^ 2) else 0) ≤
      256 / ((n.primeCounting : ℝ) * Real.log ((n.primeCounting : ℝ) + 1) ^ 2) := by
  set K := n.primeCounting
  have hK1 : 1 ≤ K := by
    have hpi2 : Nat.primeCounting 2 = 1 := by decide
    exact hpi2 ▸ Nat.monotone_primeCounting hn
  let e : ℕ ≃ Nat.Primes :=
    { toFun := fun m ↦ ⟨Nat.nth Nat.Prime m, Nat.prime_nth_prime m⟩
      invFun := fun p ↦ Nat.count Nat.Prime (p : ℕ)
      left_inv := fun m ↦ Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime m
      right_inv := fun p ↦ Subtype.ext (Nat.nth_count p.prop) }
  rw [← e.tsum_eq]
  have hiff : ∀ m : ℕ, (n < Nat.nth Nat.Prime m ↔ K ≤ m) := fun m ↦
    (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime (a := n + 1) (b := m)).symm
  have hterm_eq : ∀ m : ℕ,
      (if n < (e m : ℕ) then 1 / ((e m : ℝ) ^ 2) else 0) =
        (if K ≤ m then 1 / ((Nat.nth Nat.Prime m : ℝ) ^ 2) else 0) := by
    intro m
    have he : (e m : ℕ) = Nat.nth Nat.Prime m := rfl
    simp only [he, hiff]
  simp_rw [hterm_eq]
  refine Real.tsum_le_of_sum_range_le (fun m ↦ by split_ifs <;> positivity) (fun N ↦ ?_)
  by_cases hNK : N ≤ K
  · have hzero : ∑ m ∈ Finset.range N,
        (if K ≤ m then 1 / ((Nat.nth Nat.Prime m : ℝ) ^ 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      simp [show ¬ K ≤ m by omega]
    rw [hzero]
    positivity
  · push Not at hNK
    have hsum_ico :
        ∑ m ∈ Finset.range N, (if K ≤ m then 1 / ((Nat.nth Nat.Prime m : ℝ) ^ 2) else 0) =
          ∑ m ∈ Finset.Ico K N, 1 / ((Nat.nth Nat.Prime m : ℝ) ^ 2) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext m; simp; omega) fun _ _ ↦ rfl
    rw [hsum_ico]
    have hlogK_pos : 0 < Real.log ((K : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < K + 1))
    have hterm_le : ∀ m ∈ Finset.Ico K N,
        1 / ((Nat.nth Nat.Prime m : ℝ) ^ 2) ≤
          (256 / Real.log ((K : ℝ) + 1) ^ 2) * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hm1 : 1 ≤ m := hK1.trans hm.1
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      have hKm : (K : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : K + 1 ≤ m + 1)
      have hlog_mono : Real.log ((K : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) :=
        Real.log_le_log (by positivity) hKm
      have hnth_ge : (1 / 16 : ℝ) * ((m : ℝ) + 1) * Real.log ((K : ℝ) + 1) ≤
          (Nat.nth Nat.Prime m : ℝ) := by
        have h1 := nth_prime_ge_div_sixteen m
        have h2 : (1 / 16 : ℝ) * ((m : ℝ) + 1) * Real.log ((K : ℝ) + 1) ≤
            (1 / 16 : ℝ) * ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlog_mono (by positivity)
        exact h2.trans h1
      have hsq_ge : ((1 / 16 : ℝ) * ((m : ℝ) + 1) * Real.log ((K : ℝ) + 1)) ^ 2 ≤
          (Nat.nth Nat.Prime m : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hnth_ge 2
      have hinv1 : 1 / ((Nat.nth Nat.Prime m : ℝ) ^ 2) ≤
          256 / (((m : ℝ) + 1) ^ 2 * Real.log ((K : ℝ) + 1) ^ 2) := by
        have hpos_lhs : 0 < ((1 / 16 : ℝ) * ((m : ℝ) + 1) * Real.log ((K : ℝ) + 1)) ^ 2 := by
          positivity
        have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hpos_lhs hsq_ge
        have heq : 1 / ((1 / 16 : ℝ) * ((m : ℝ) + 1) * Real.log ((K : ℝ) + 1)) ^ 2 =
            256 / (((m : ℝ) + 1) ^ 2 * Real.log ((K : ℝ) + 1) ^ 2) := by field_simp; ring
        linarith
      have hinv2 : 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
        have hsub : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
          field_simp; ring
        rw [hsub]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      have h1 : 256 / (((m : ℝ) + 1) ^ 2 * Real.log ((K : ℝ) + 1) ^ 2) =
          (256 / Real.log ((K : ℝ) + 1) ^ 2) * (1 / ((m : ℝ) + 1) ^ 2) := by field_simp
      have h2 := mul_le_mul_of_nonneg_left hinv2
        (by positivity : 0 ≤ 256 / Real.log ((K : ℝ) + 1) ^ 2)
      linarith
    have htele : ∑ m ∈ Finset.Ico K N, (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) =
        1 / (K : ℝ) - 1 / (N : ℝ) := by
      suffices h : ∀ b, K ≤ b →
          ∑ m ∈ Finset.Ico K b, (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) = 1 / (K : ℝ) - 1 / (b : ℝ) from
        h N hNK.le
      intro b hb
      induction b, hb using Nat.le_induction with
      | base => simp
      | succ M hKM ih =>
        rw [Finset.sum_Ico_succ_top hKM, ih]
        push_cast
        ring
    calc ∑ m ∈ Finset.Ico K N, 1 / ((Nat.nth Nat.Prime m : ℝ) ^ 2)
        ≤ ∑ m ∈ Finset.Ico K N,
            (256 / Real.log ((K : ℝ) + 1) ^ 2) * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) :=
          Finset.sum_le_sum hterm_le
      _ = (256 / Real.log ((K : ℝ) + 1) ^ 2) *
            ∑ m ∈ Finset.Ico K N, (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) := by
          rw [Finset.mul_sum]
      _ = (256 / Real.log ((K : ℝ) + 1) ^ 2) * (1 / (K : ℝ) - 1 / (N : ℝ)) := by rw [htele]
      _ ≤ (256 / Real.log ((K : ℝ) + 1) ^ 2) * (1 / (K : ℝ)) := by
          gcongr
          linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
      _ = 256 / ((K : ℝ) * Real.log ((K : ℝ) + 1) ^ 2) := by ring

private lemma primeSqTail_le_of_lt_256 {n : ℕ} (hn : 2 ≤ n) (hn256 : n < 256) :
    (∑' p : Nat.Primes, if n < (p : ℕ) then 1 / ((p : ℝ) ^ 2) else 0) ≤
      1000000 / ((n : ℝ) * Real.log (n : ℝ)) := by
  have htail := tsum_primeSqTail_le_of_two_le hn
  set K := n.primeCounting
  have hK1 : 1 ≤ K := by
    have hpi2 : Nat.primeCounting 2 = 1 := by decide
    exact hpi2 ▸ Nat.monotone_primeCounting hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hK_ge : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hlogK_ge : Real.log 2 ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hden1 : (69 / 100 : ℝ) ^ 2 ≤ (K : ℝ) * Real.log ((K : ℝ) + 1) ^ 2 := by
    have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 69 / 100) (hl2.trans hlogK_ge) 2]
  have hle1 : 256 / ((K : ℝ) * Real.log ((K : ℝ) + 1) ^ 2) ≤ 256 / (69 / 100 : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hden1
  have hlogn_le : Real.log (n : ℝ) ≤ 8 * Real.log 2 := by
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ 8 := by exact_mod_cast (by omega : n ≤ 2 ^ 8)
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hn_le
    rwa [Real.log_pow] at h1
  have hnlogn_le : (n : ℝ) * Real.log (n : ℝ) ≤ 256 * (8 * (70 / 100 : ℝ)) := by
    have hl2_hi : Real.log 2 ≤ 70 / 100 := by linarith [Real.log_two_lt_d9]
    have hn_le : (n : ℝ) ≤ 256 := by exact_mod_cast hn256.le
    nlinarith
  have hle2 : (256 / (69 / 100 : ℝ) ^ 2) ≤ 1000000 / ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [le_div_iff₀ (mul_pos (by exact_mod_cast (by omega : 0 < n)) hlogn_pos)]
    norm_num at hnlogn_le ⊢
    nlinarith
  exact htail.trans (hle1.trans hle2)

private lemma primeSqTail_le_of_ge_256 {n : ℕ} (hn256 : 256 ≤ n) :
    (∑' p : Nat.Primes, if n < (p : ℕ) then 1 / ((p : ℝ) ^ 2) else 0) ≤
      1000000 / ((n : ℝ) * Real.log (n : ℝ)) := by
  have htail := tsum_primeSqTail_le_of_two_le (n := n) (by omega)
  set K := n.primeCounting
  have hn_r : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn256
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_ge_pi := Chebyshev.pi_ge_of_four_le (n := n) (by omega)
  have hsqrt_ge : Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := log_le_sqrt_of_ge_256 hn_r
  have hquarter : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := four_le_rpow_quarter hn_r
    have hsqrt_eq : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
      (rpow_quarter_mul_self hn_pos.le).symm
    have hdiv : (n : ℝ) / Real.log (n : ℝ) ≥ Real.sqrt (n : ℝ) := by
      rw [ge_iff_le, le_div_iff₀ hlogn_pos]
      calc Real.sqrt (n : ℝ) * Real.log (n : ℝ)
          ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_ge (Real.sqrt_nonneg _)
        _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hmul : (n : ℝ) * Real.log 2 / Real.log (n : ℝ) =
        Real.log 2 * ((n : ℝ) / Real.log (n : ℝ)) := by ring
    have h1 : Real.log 2 * Real.sqrt (n : ℝ) ≤ Real.log 2 * ((n : ℝ) / Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hdiv hlog2_pos.le
    have h2 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.log 2 * Real.sqrt (n : ℝ) := by
      rw [hsqrt_eq]
      have h4l : 1 ≤ Real.log 2 * 4 := by linarith
      nlinarith [Real.rpow_nonneg hn_pos.le (1 / 4 : ℝ)]
    linarith
  have hlogK_ge : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((K : ℝ) + 1) := by
    have h1 : Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ Real.log ((K : ℝ) + 1) :=
      Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) (by linarith)
    rwa [Real.log_rpow hn_pos] at h1
  have hden : (69 / 1600 : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) ≤
      (K : ℝ) * Real.log ((K : ℝ) + 1) ^ 2 := by
    have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hK_ge2 : (69 / 100 : ℝ) * (n : ℝ) / Real.log (n : ℝ) ≤ (K : ℝ) := by
      have h1 : (69 / 100 : ℝ) * (n : ℝ) ≤ (n : ℝ) * Real.log 2 := by nlinarith
      exact (div_le_div_of_nonneg_right h1 hlogn_pos.le).trans hK_ge_pi
    have hsq : ((1 / 4 : ℝ) * Real.log (n : ℝ)) ^ 2 ≤ Real.log ((K : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlogK_ge 2
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hprod : ((69 / 100 : ℝ) * (n : ℝ) / Real.log (n : ℝ)) *
          ((1 / 4 : ℝ) * Real.log (n : ℝ)) ^ 2 ≤
        (K : ℝ) * Real.log ((K : ℝ) + 1) ^ 2 :=
      mul_le_mul hK_ge2 hsq (by positivity) hK_nn
    have hsimp : ((69 / 100 : ℝ) * (n : ℝ) / Real.log (n : ℝ)) *
          ((1 / 4 : ℝ) * Real.log (n : ℝ)) ^ 2 =
        (69 / 1600 : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) := by
      field_simp; norm_num
    linarith
  have hle1 : 256 / ((K : ℝ) * Real.log ((K : ℝ) + 1) ^ 2) ≤
      256 / ((69 / 1600 : ℝ) * ((n : ℝ) * Real.log (n : ℝ))) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  have hle2 : 256 / ((69 / 1600 : ℝ) * ((n : ℝ) * Real.log (n : ℝ))) ≤
      1000000 / ((n : ℝ) * Real.log (n : ℝ)) := by
    have heq : 256 / ((69 / 1600 : ℝ) * ((n : ℝ) * Real.log (n : ℝ))) =
        (256 / (69 / 1600 : ℝ)) / ((n : ℝ) * Real.log (n : ℝ)) := by ring
    rw [heq]
    refine div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact htail.trans (hle1.trans hle2)

end PrimeSqTailHelpers

section MainTheorems

/-- The reciprocal squares `1 / p ^ 2` restricted to primes `p > n` are summable. -/
theorem summable_primeSqTail_gt (n : ℕ) :
    Summable (fun p : Nat.Primes ↦ if n < (p : ℕ) then 1 / ((p : ℝ) ^ 2) else 0) := by
  have hsum : Summable (fun p : Nat.Primes ↦ 1 / ((p : ℝ) ^ 2)) := by
    have h := Nat.Primes.summable_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
    refine h.congr fun p ↦ ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
      Real.rpow_natCast, one_div]
  refine hsum.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · split_ifs <;> positivity
  · split_ifs
    · exact le_rfl
    · positivity

/-- There exists a positive constant `C` such that for every `n ≥ 2`, the prime-square tail
`∑' p : Nat.Primes, if n < (p : ℕ) then 1 / ((p : ℝ) ^ 2) else 0` is at most
`C / (n * Real.log n)`. -/
theorem exists_primeSqTail_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (∑' p : Nat.Primes, if n < (p : ℕ) then 1 / ((p : ℝ) ^ 2) else 0) ≤
        C / ((n : ℝ) * Real.log (n : ℝ)) := by
  refine ⟨1000000, by norm_num, fun n hn ↦ ?_⟩
  by_cases hn256 : n < 256
  · exact primeSqTail_le_of_lt_256 hn hn256
  · exact primeSqTail_le_of_ge_256 (not_lt.mp hn256)

/-- The prime-square tail `∑' p > n, 1 / p ^ 2` is `O(1 / (n * Real.log n))` as `n → ∞`. -/
theorem primeSqTail_isBigO :
    (fun n : ℕ ↦ ∑' p : Nat.Primes, if n < (p : ℕ) then 1 / ((p : ℝ) ^ 2) else 0) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / ((n : ℝ) * Real.log (n : ℝ))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_primeSqTail_le
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have htsum_nn :
      0 ≤ ∑' p : Nat.Primes, if n < (p : ℕ) then 1 / ((p : ℝ) ^ 2) else 0 :=
    tsum_nonneg fun p ↦ by split_ifs <;> positivity
  have hrhs_nn : 0 ≤ 1 / ((n : ℝ) * Real.log (n : ℝ)) := by positivity
  rw [Real.norm_of_nonneg htsum_nn, Real.norm_of_nonneg hrhs_nn, mul_one_div]
  exact hC n hn

end MainTheorems

end Papers.arxiv_2508_20853
