module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hebert Pérez-Rosés, "Asymptotic Analysis of
   Central Binomiacci Numbers", arXiv:2503.17462 (v1), https://arxiv.org/abs/2503.17462.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2503_17462.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Univariate Generating Functions of Binomiacci Rows

This module formalizes the univariate row generating functions `A_k(z) = ∑_{n ≥ 0} B_{k,n} z^n`
from Lemma 2.1 (equation (2)) of `arXiv:2503.17462v1`, both as formal power series identities and
as convergent complex-analytic series on `‖z‖ < (√5 - 1) / 2`.

## Main declarations

- `Papers.arxiv_2503_17462.fibGenSeries`, `Papers.arxiv_2503_17462.rowGenSeries`: formal
  ordinary generating series for `F_n` and row `k` of the Binomiacci table.
- `Papers.arxiv_2503_17462.rowGenSeries_eq_repaired_closedForm`: repaired formula for `A_k(X)`
  (`k ≥ 2`) with `(1 - X) ^ k` in the first denominator.
- `Papers.arxiv_2503_17462.rowGenSeries_two_ne_paper_eq_genfun1`,
  `Papers.arxiv_2503_17462.tsum_binomiacci_two_at_quarter_ne_paper_rhs`: formal and analytic
  counterexamples for the missing exponent `k` in equation (2).
- `Papers.arxiv_2503_17462.summable_norm_fibSeq_mul_pow`,
  `Papers.arxiv_2503_17462.hasSum_fibSeq_mul_pow`: absolute convergence and rational closed form
  `∑_{n ≥ 0} F_n z^n = 1 / (1 - z - z^2)` for `‖z‖ < (√5 - 1) / 2`.
- `Papers.arxiv_2503_17462.summable_norm_binomiacci_mul_pow`,
  `Papers.arxiv_2503_17462.hasSum_binomiacci_mul_pow`: absolute convergence and closed form for
  `A_k(z)` on `‖z‖ < (√5 - 1) / 2`.

## Source correspondence

Formalizes Section 2, Lemma 2.1, equation (2) of `arXiv:2503.17462v1` (`Binomiacci1A.tex`). In
equation (2) (`Binomiacci1A.tex:217`), the first term for `k ≥ 2` is printed with `(1 - z)`
instead of `(1 - z) ^ k` (while the proof at equation (4), `Binomiacci1A.tex:249`, uses
`(1 - z) ^ k`).
-/

public section

namespace Papers.arxiv_2503_17462

open scoped BigOperators

/-! ### Formal univariate generating series -/

section FormalUnivariate

/-- Formal ordinary generating series `∑_{n ≥ 0} F_n X^n` of the shifted Fibonacci sequence. -/
noncomputable def fibGenSeries (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ (fibSeq n : R)

/-- Coefficient formula for `fibGenSeries`. -/
@[simp]
theorem coeff_fibGenSeries {R : Type*} [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (fibGenSeries R) = (fibSeq n : R) := by
  rw [fibGenSeries, PowerSeries.coeff_mk]

/-- Constant coefficient of `fibGenSeries`. -/
@[simp]
theorem constantCoeff_fibGenSeries {R : Type*} [Semiring R] :
    PowerSeries.constantCoeff (fibGenSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_fibGenSeries, fibSeq_zero,
    Nat.cast_one]

private lemma coeff_X_mul_zero {R : Type*} [Ring R] (f : PowerSeries R) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]

private lemma coeff_X_mul_succ {R : Type*} [Ring R] (n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [← pow_one (PowerSeries.X : PowerSeries R), PowerSeries.coeff_X_pow_mul']
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]

private lemma coeff_X_sq_mul_zero {R : Type*} [Ring R] (f : PowerSeries R) :
    PowerSeries.coeff 0 (PowerSeries.X ^ 2 * f) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  simp only [OfNat.ofNat_ne_zero, nonpos_iff_eq_zero, ↓reduceIte]

private lemma coeff_X_sq_mul_one {R : Type*} [Ring R] (f : PowerSeries R) :
    PowerSeries.coeff 1 (PowerSeries.X ^ 2 * f) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  simp only [Nat.not_ofNat_le_one, ↓reduceIte]

private lemma coeff_X_sq_mul_add_two {R : Type*} [Ring R] (n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_X_pow_mul']
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]

/-- Functional equation `(1 - X - X^2) * fibGenSeries R = 1` over any ring `R`. -/
theorem one_sub_X_sub_X_sq_mul_fibGenSeries {R : Type*} [Ring R] :
    (1 - PowerSeries.X - PowerSeries.X ^ 2) * fibGenSeries R = 1 := by
  ext n
  rcases n with _ | _ | n
  · simp [sub_mul]
  · simp [sub_mul, coeff_X_sq_mul_one]
  · rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, coeff_X_mul_succ, coeff_X_sq_mul_add_two,
      coeff_fibGenSeries, coeff_fibGenSeries, coeff_fibGenSeries]
    have h1 : PowerSeries.coeff (n + 2) (1 : PowerSeries R) = 0 := by simp
    rw [h1, fibSeq_add_two, Nat.cast_add]
    abel

/-- Formal univariate ordinary generating series `A_k(X) = ∑_{n ≥ 0} B_{k,n} X^n` for row `k`. -/
noncomputable def rowGenSeries (R : Type*) [Semiring R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (binomiacci k n : R)

/-- Coefficient formula for `rowGenSeries`. -/
@[simp]
theorem coeff_rowGenSeries {R : Type*} [Semiring R] (k n : ℕ) :
    PowerSeries.coeff n (rowGenSeries R k) = (binomiacci k n : R) := by
  rw [rowGenSeries, PowerSeries.coeff_mk]

/-- Constant coefficient of `rowGenSeries`. -/
@[simp]
theorem constantCoeff_rowGenSeries {R : Type*} [Semiring R] (k : ℕ) :
    PowerSeries.constantCoeff (rowGenSeries R k) = (fibSeq k : R) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_rowGenSeries, binomiacci_zero_right]

/-- Row `0` generating series coincides with `fibGenSeries`. -/
theorem rowGenSeries_zero (R : Type*) [Semiring R] :
    rowGenSeries R 0 = fibGenSeries R := by
  ext n
  simp

/-- Row recurrence `(1 - X) * A_1(X) = A_0(X)` over any ring `R`. -/
theorem one_sub_X_mul_rowGenSeries_one {R : Type*} [Ring R] :
    (1 - PowerSeries.X) * rowGenSeries R 1 = rowGenSeries R 0 := by
  ext n
  rcases n with _ | n
  · simp [sub_mul]
  · rw [sub_mul, one_mul, map_sub, coeff_X_mul_succ, coeff_rowGenSeries, coeff_rowGenSeries,
      coeff_rowGenSeries, binomiacci_succ_succ, Nat.cast_add]
    abel

/-- Row recurrence `(1 - X) * A_{k+2}(X) = A_{k+1}(X) + F_k` over any ring `R`. -/
theorem one_sub_X_mul_rowGenSeries_succ_succ {R : Type*} [Ring R] (k : ℕ) :
    (1 - PowerSeries.X) * rowGenSeries R (k + 2) =
      rowGenSeries R (k + 1) + PowerSeries.C (fibSeq k : R) := by
  ext n
  rcases n with _ | n
  · rw [sub_mul, one_mul, map_sub, map_add, coeff_X_mul_zero, sub_zero, coeff_rowGenSeries,
      coeff_rowGenSeries, binomiacci_zero_right, binomiacci_zero_right]
    have hC0 : PowerSeries.coeff 0 (PowerSeries.C (fibSeq k : R)) = (fibSeq k : R) := by simp
    rw [hC0, fibSeq_add_two, Nat.cast_add]
    abel
  · rw [sub_mul, one_mul, map_sub, map_add, coeff_X_mul_succ, coeff_rowGenSeries,
      coeff_rowGenSeries, coeff_rowGenSeries]
    have hCn : PowerSeries.coeff (n + 1) (PowerSeries.C (fibSeq k : R)) = 0 := by
      rw [PowerSeries.coeff_C]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n)
    rw [hCn, add_zero, binomiacci_succ_succ, Nat.cast_add]
    abel

private lemma invOneSubPow_one_mul_one_sub_X (R : Type*) [CommRing R] :
    (PowerSeries.invOneSubPow R 1).val * (1 - PowerSeries.X) = 1 := by
  have h := (PowerSeries.invOneSubPow R 1).val_inv
  rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h

private lemma C_eq_smul_one_ps {R : Type*} [CommRing R] (a : R) :
    (PowerSeries.C a : PowerSeries R) = a • (1 : PowerSeries R) := by
  ext n
  cases n <;> simp

/-- Closed form for `A_1(X)` in `PowerSeries R`. -/
theorem rowGenSeries_one_eq {R : Type*} [CommRing R] :
    rowGenSeries R 1 = (PowerSeries.invOneSubPow R 1).val * fibGenSeries R := by
  have h := congrArg ((PowerSeries.invOneSubPow R 1).val * ·)
    (one_sub_X_mul_rowGenSeries_one (R := R))
  rw [← mul_assoc, invOneSubPow_one_mul_one_sub_X, one_mul, rowGenSeries_zero] at h
  exact h

private lemma rowGenSeries_add_two {R : Type*} [CommRing R] (m : ℕ) :
    rowGenSeries R (m + 2) =
      (PowerSeries.invOneSubPow R (m + 2)).val * fibGenSeries R +
        ∑ i ∈ Finset.range (m + 1),
          (fibSeq i : R) • (PowerSeries.invOneSubPow R (m + 1 - i)).val := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero]
    have hrec := congrArg ((PowerSeries.invOneSubPow R 1).val * ·)
      (one_sub_X_mul_rowGenSeries_succ_succ (R := R) 0)
    rw [← mul_assoc, invOneSubPow_one_mul_one_sub_X, one_mul, rowGenSeries_one_eq, mul_add,
      ← mul_assoc, ← Units.val_mul, ← PowerSeries.invOneSubPow_add, C_eq_smul_one_ps,
      mul_smul_comm, mul_one] at hrec
    exact hrec
  | succ m ih =>
    have hsum :
        (∑ i ∈ Finset.range (m + 1),
            (PowerSeries.invOneSubPow R 1).val *
              ((fibSeq i : R) • (PowerSeries.invOneSubPow R (m + 1 - i)).val)) +
          (PowerSeries.invOneSubPow R 1).val * PowerSeries.C (fibSeq (m + 1) : R) =
          ∑ i ∈ Finset.range (m + 2),
            (fibSeq i : R) • (PowerSeries.invOneSubPow R (m + 2 - i)).val := by
      rw [Finset.sum_range_succ _ (m + 1)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < m + 1 := Finset.mem_range.mp hi
        rw [mul_smul_comm, ← Units.val_mul, ← PowerSeries.invOneSubPow_add,
          show 1 + (m + 1 - i) = m + 2 - i by omega]
      · rw [C_eq_smul_one_ps, mul_smul_comm, mul_one, show m + 2 - (m + 1) = 1 by omega]
    calc rowGenSeries R (m + 1 + 2)
        = (PowerSeries.invOneSubPow R 1).val *
            ((1 - PowerSeries.X) * rowGenSeries R (m + 1 + 2)) := by
          rw [← mul_assoc, invOneSubPow_one_mul_one_sub_X, one_mul]
      _ = (PowerSeries.invOneSubPow R 1).val *
            (rowGenSeries R (m + 2) + PowerSeries.C (fibSeq (m + 1) : R)) := by
          rw [one_sub_X_mul_rowGenSeries_succ_succ]
      _ = (PowerSeries.invOneSubPow R (m + 1 + 2)).val * fibGenSeries R +
            ((∑ i ∈ Finset.range (m + 1),
                (PowerSeries.invOneSubPow R 1).val *
                  ((fibSeq i : R) • (PowerSeries.invOneSubPow R (m + 1 - i)).val)) +
              (PowerSeries.invOneSubPow R 1).val * PowerSeries.C (fibSeq (m + 1) : R)) := by
          rw [ih, mul_add, mul_add, ← mul_assoc, ← Units.val_mul, ← PowerSeries.invOneSubPow_add,
            show (1 : ℕ) + (m + 2) = m + 1 + 2 by omega, Finset.mul_sum]
          exact add_assoc _ _ _
      _ = (PowerSeries.invOneSubPow R (m + 1 + 2)).val * fibGenSeries R +
            ∑ i ∈ Finset.range (m + 1 + 1),
              (fibSeq i : R) • (PowerSeries.invOneSubPow R (m + 1 + 1 - i)).val := by
          rw [hsum]

/-- Repaired closed form for `A_k(X)` in `PowerSeries R` for `k ≥ 2`, with `(1 - X)^k` in the
denominator of the first summand. -/
theorem rowGenSeries_eq_repaired_closedForm {R : Type*} [CommRing R] (k : ℕ) (hk : 2 ≤ k) :
    rowGenSeries R k =
      (PowerSeries.invOneSubPow R k).val * fibGenSeries R +
        ∑ i ∈ Finset.range (k - 1),
          (fibSeq i : R) • (PowerSeries.invOneSubPow R (k - 1 - i)).val := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa [Nat.add_sub_cancel] using rowGenSeries_add_two (R := R) m

/-- Counterexample verifying that the un-exponentiated row-2 expression fails: the `X^1`
coefficient of `A_2(X)` is `4`, whereas `(1 - X)⁻¹ * fibGenSeries ℂ + F_0 • (1 - X)⁻¹` has `X^1`
coefficient `3`. -/
theorem rowGenSeries_two_ne_paper_eq_genfun1 :
    rowGenSeries ℂ 2 ≠
      (PowerSeries.invOneSubPow ℂ 1).val * fibGenSeries ℂ +
        (fibSeq 0 : ℂ) • (PowerSeries.invOneSubPow ℂ 1).val := by
  intro heq
  have h1 := congrArg (PowerSeries.coeff 1) heq
  have hanti : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [coeff_rowGenSeries, map_add, PowerSeries.coeff_mul, hanti,
    Finset.sum_pair (by decide : ((0 : ℕ), 1) ≠ (1, 0)), PowerSeries.coeff_smul] at h1
  simp only [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
    Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, coeff_fibGenSeries, smul_eq_mul,
    fibSeq_zero] at h1
  norm_num [binomiacci_succ_succ, binomiacci_zero_left, binomiacci_zero_right] at h1

end FormalUnivariate

/-! ### Golden-ratio bound and complex univariate generating functions -/

section AnalyticUnivariate

private lemma fibSeq_le_golden_pow (j : ℕ) :
    (fibSeq j : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ j := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hφ_sq : φ ^ 2 = φ + 1 := by
    dsimp only [φ]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have h1lt : (1 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [fibSeq_one, Nat.cast_one, pow_one]
    linarith
  | more j ih0 ih1 =>
    rw [fibSeq_add_two, Nat.cast_add]
    calc (fibSeq j : ℝ) + fibSeq (j + 1)
        ≤ φ ^ j + φ ^ (j + 1) := add_le_add ih0 ih1
      _ = φ ^ j * (1 + φ) := by rw [pow_succ]; ring
      _ = φ ^ j * φ ^ 2 := by rw [hφ_sq, add_comm]
      _ = φ ^ (j + 2) := by rw [← pow_add]

private lemma goldenInv_mul_golden :
    ((Real.sqrt 5 - 1) / 2) * ((1 + Real.sqrt 5) / 2) = 1 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma goldenInv_lt_one : (Real.sqrt 5 - 1) / 2 < 1 := by
  have : Real.sqrt 5 < 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  linarith

private lemma one_sub_z_sub_z_sq_ne_zero {z : ℂ} (hz : ‖z‖ < (Real.sqrt 5 - 1) / 2) :
    1 - z - z ^ 2 ≠ 0 := by
  have hgold_sq : ((Real.sqrt 5 - 1) / 2) ^ 2 + (Real.sqrt 5 - 1) / 2 = 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hnorm : ‖z + z ^ 2‖ < 1 := by
    calc ‖z + z ^ 2‖ ≤ ‖z‖ + ‖z ^ 2‖ := norm_add_le z (z ^ 2)
      _ = ‖z‖ + ‖z‖ ^ 2 := by rw [norm_pow]
      _ < (Real.sqrt 5 - 1) / 2 + ((Real.sqrt 5 - 1) / 2) ^ 2 := by gcongr
      _ = 1 := by linarith
  intro h0
  have heq : z + z ^ 2 = 1 := by
    have : 1 - (z + z ^ 2) = 0 := by linear_combination h0
    exact (sub_eq_zero.mp this).symm
  rw [heq, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h0
  have heq : z = 1 := (sub_eq_zero.mp h0).symm
  rw [heq, norm_one] at hz
  exact lt_irrefl 1 hz

private lemma summable_norm_mul_powerSeries {f g : PowerSeries ℂ} {z : ℂ}
    (hf : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n f * z ^ n‖)
    (hg : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n g * z ^ n‖) :
    Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n (f * g) * z ^ n‖) ∧
      ∑' n : ℕ, PowerSeries.coeff n (f * g) * z ^ n =
        (∑' n : ℕ, PowerSeries.coeff n f * z ^ n) *
          (∑' n : ℕ, PowerSeries.coeff n g * z ^ n) := by
  have hnorm := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
  have hcongr : ∀ n : ℕ,
      (∑ kl ∈ Finset.antidiagonal n,
        (PowerSeries.coeff kl.1 f * z ^ kl.1) * (PowerSeries.coeff kl.2 g * z ^ kl.2)) =
      PowerSeries.coeff n (f * g) * z ^ n := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    rw [← hadd, pow_add]
    ring
  refine ⟨hnorm.congr fun n ↦ by rw [hcongr n], ?_⟩
  rw [htsum]
  exact tsum_congr fun n ↦ (hcongr n).symm

/-- Absolute summability of `∑_{n ≥ 0} F_n z^n` on `‖z‖ < (√5 - 1) / 2`. -/
theorem summable_norm_fibSeq_mul_pow {z : ℂ} (hz : ‖z‖ < (Real.sqrt 5 - 1) / 2) :
    Summable fun n : ℕ ↦ ‖(fibSeq n : ℂ) * z ^ n‖ := by
  let r : ℝ := ((1 + Real.sqrt 5) / 2) * ‖z‖
  have hφ_pos : 0 < (1 + Real.sqrt 5) / 2 := by nlinarith [Real.sqrt_nonneg 5]
  have hr0 : 0 ≤ r := mul_nonneg hφ_pos.le (norm_nonneg z)
  have hr1 : r < 1 := by
    calc r = ((1 + Real.sqrt 5) / 2) * ‖z‖ := rfl
      _ < ((1 + Real.sqrt 5) / 2) * ((Real.sqrt 5 - 1) / 2) := mul_lt_mul_of_pos_left hz hφ_pos
      _ = 1 := by rw [mul_comm, goldenInv_mul_golden]
  refine (summable_geometric_of_lt_one hr0 hr1).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, Complex.norm_natCast, norm_pow]
  calc (fibSeq n : ℝ) * ‖z‖ ^ n ≤ ((1 + Real.sqrt 5) / 2) ^ n * ‖z‖ ^ n := by
        gcongr; exact fibSeq_le_golden_pow n
    _ = r ^ n := by dsimp only [r]; rw [mul_pow]

/-- Exact evaluation `∑_{n ≥ 0} F_n z^n = 1 / (1 - z - z^2)` for `‖z‖ < (√5 - 1) / 2`. -/
theorem hasSum_fibSeq_mul_pow {z : ℂ} (hz : ‖z‖ < (Real.sqrt 5 - 1) / 2) :
    HasSum (fun n : ℕ ↦ (fibSeq n : ℂ) * z ^ n) (1 / (1 - z - z ^ 2)) := by
  have hsn := summable_norm_fibSeq_mul_pow hz
  have hs : Summable fun n : ℕ ↦ (fibSeq n : ℂ) * z ^ n := Summable.of_norm hsn
  have hden := one_sub_z_sub_z_sq_ne_zero hz
  let p : PowerSeries ℂ := 1 - PowerSeries.X - PowerSeries.X ^ 2
  have hp_eval : ∀ n : ℕ, PowerSeries.coeff n p * z ^ n =
      if n = 0 then 1 else if n = 1 then -z else if n = 2 then -(z ^ 2) else 0 := by
    intro n
    rcases n with _ | _ | _ | n
    · simp [p]
    · simp [p, PowerSeries.coeff_X]
    · simp [p, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    · simp only [p, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      simp
  have hp_norm : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n p * z ^ n‖ := by
    refine summable_of_ne_finset_zero (s := {0, 1, 2}) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [hp_eval n, ite_eq_right_iff.mpr (fun h ↦ False.elim (hn.1 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hn.2.1 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hn.2.2 h)), norm_zero]
  have hp_sum : ∑' n : ℕ, PowerSeries.coeff n p * z ^ n = 1 - z - z ^ 2 := by
    rw [tsum_eq_sum (s := {0, 1, 2})]
    · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hp_eval 0, hp_eval 1, hp_eval 2]
      simp
      ring
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [hp_eval n, ite_eq_right_iff.mpr (fun h ↦ False.elim (hn.1 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hn.2.1 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hn.2.2 h))]
  have hfib_norm : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n (fibGenSeries ℂ) * z ^ n‖ := by
    simp only [coeff_fibGenSeries]; exact hsn
  have hprod := (summable_norm_mul_powerSeries hp_norm hfib_norm).2
  rw [one_sub_X_sub_X_sq_mul_fibGenSeries, hp_sum] at hprod
  have hone : (∑' n : ℕ, PowerSeries.coeff n (1 : PowerSeries ℂ) * z ^ n) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [hn]
  rw [hone] at hprod
  have heq_tsum : ∑' n : ℕ, (fibSeq n : ℂ) * z ^ n = 1 / (1 - z - z ^ 2) := by
    apply eq_div_of_mul_eq hden
    rw [mul_comm]
    simpa only [coeff_fibGenSeries] using hprod.symm
  exact heq_tsum ▸ hs.hasSum

private lemma hasSum_invOneSubPow_mul_pow {d : ℕ} {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n (PowerSeries.invOneSubPow ℂ d).val * z ^ n‖) ∧
      HasSum (fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.invOneSubPow ℂ d).val * z ^ n)
        (1 / (1 - z) ^ d) := by
  have h1mz : 1 - z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz
  induction d with
  | zero =>
    rw [PowerSeries.invOneSubPow_zero, Units.val_one]
    have hfn : (fun n : ℕ ↦ PowerSeries.coeff n (1 : PowerSeries ℂ) * z ^ n) =
        fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0 := by
      ext n; cases n <;> simp
    have hnorm_fn : (fun n : ℕ ↦ ‖PowerSeries.coeff n (1 : PowerSeries ℂ) * z ^ n‖) =
        fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
      ext n; cases n <;> simp
    rw [hfn, hnorm_fn, pow_zero, div_one]
    exact ⟨(hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable, hasSum_ite_eq (0 : ℕ) (1 : ℂ)⟩
  | succ d ih =>
    have h1 : Summable fun n : ℕ ↦
        ‖PowerSeries.coeff n (PowerSeries.invOneSubPow ℂ 1).val * z ^ n‖ := by
      simp only [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
        Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg z) hz
    have h1_sum : ∑' n : ℕ, PowerSeries.coeff n (PowerSeries.invOneSubPow ℂ 1).val * z ^ n =
        1 / (1 - z) := by
      simp only [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
        Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, one_div]
      exact tsum_geometric_of_norm_lt_one hz
    have hmul := summable_norm_mul_powerSeries ih.1 h1
    rw [← Units.val_mul, ← PowerSeries.invOneSubPow_add] at hmul
    refine ⟨hmul.1, ?_⟩
    have htsum : ∑' n : ℕ, PowerSeries.coeff n (PowerSeries.invOneSubPow ℂ (d + 1)).val * z ^ n =
        1 / (1 - z) ^ (d + 1) := by
      rw [hmul.2, ih.2.tsum_eq, h1_sum, pow_succ]
      field_simp [h1mz]
    exact htsum ▸ (Summable.of_norm hmul.1).hasSum

/-- Absolute summability of `∑_{n ≥ 0} B_{k,n} z^n` on `‖z‖ < (√5 - 1) / 2` for every `k : ℕ`. -/
theorem summable_norm_binomiacci_mul_pow (k : ℕ) {z : ℂ} (hz : ‖z‖ < (Real.sqrt 5 - 1) / 2) :
    Summable fun n : ℕ ↦ ‖(binomiacci k n : ℂ) * z ^ n‖ := by
  have hz1 : ‖z‖ < 1 := hz.trans goldenInv_lt_one
  have hfib_norm : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n (fibGenSeries ℂ) * z ^ n‖ := by
    simp only [coeff_fibGenSeries]; exact summable_norm_fibSeq_mul_pow hz
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · have hk : k = 0 := by omega
    subst hk
    simpa using summable_norm_fibSeq_mul_pow hz
  · have hmul := (summable_norm_mul_powerSeries (hasSum_invOneSubPow_mul_pow (d := 1) hz1).1
      hfib_norm).1
    rw [← rowGenSeries_one_eq] at hmul
    simpa [coeff_rowGenSeries] using hmul
  · have hmain := (summable_norm_mul_powerSeries (hasSum_invOneSubPow_mul_pow (d := k) hz1).1
      hfib_norm).1
    have htail_terms : ∀ i ∈ Finset.range (k - 1), Summable fun n : ℕ ↦
        ‖(fibSeq i : ℂ) * PowerSeries.coeff n (PowerSeries.invOneSubPow ℂ (k - 1 - i)).val *
          z ^ n‖ := by
      intro i _
      have hi := (hasSum_invOneSubPow_mul_pow (d := k - 1 - i) hz1).1.mul_left ‖(fibSeq i : ℂ)‖
      refine hi.congr fun n ↦ ?_
      simp only [norm_mul, mul_assoc]
    have htail : Summable fun n : ℕ ↦
        ‖PowerSeries.coeff n (∑ i ∈ Finset.range (k - 1),
          (fibSeq i : ℂ) • (PowerSeries.invOneSubPow ℂ (k - 1 - i)).val) * z ^ n‖ := by
      simp only [map_sum, PowerSeries.coeff_smul, smul_eq_mul, Finset.sum_mul]
      refine (summable_sum htail_terms).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      simpa only [mul_assoc] using norm_sum_le (Finset.range (k - 1)) fun i ↦
        (fibSeq i : ℂ) * (PowerSeries.coeff n (PowerSeries.invOneSubPow ℂ (k - 1 - i)).val * z ^ n)
    have hadd := hmain.add htail
    refine hadd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hrow : (binomiacci k n : ℂ) =
        PowerSeries.coeff n ((PowerSeries.invOneSubPow ℂ k).val * fibGenSeries ℂ) +
        PowerSeries.coeff n (∑ i ∈ Finset.range (k - 1),
          (fibSeq i : ℂ) • (PowerSeries.invOneSubPow ℂ (k - 1 - i)).val) := by
      rw [← coeff_rowGenSeries (R := ℂ) k n, rowGenSeries_eq_repaired_closedForm k hk2, map_add]
    rw [hrow, add_mul]
    exact norm_add_le _ _

/-- Closed-form analytic evaluation of the row generating function `A_k(z) = ∑_{n ≥ 0} B_{k,n} z^n`
on the disc `‖z‖ < (√5 - 1) / 2`, with `(1 - z) ^ k` in the denominator of the first summand for
`k ≥ 2`. -/
theorem hasSum_binomiacci_mul_pow (k : ℕ) {z : ℂ} (hz : ‖z‖ < (Real.sqrt 5 - 1) / 2) :
    HasSum (fun n : ℕ ↦ (binomiacci k n : ℂ) * z ^ n)
      (if k = 0 then 1 / (1 - z - z ^ 2)
       else if k = 1 then 1 / ((1 - z) * (1 - z - z ^ 2))
       else 1 / ((1 - z) ^ k * (1 - z - z ^ 2)) +
         ∑ i ∈ Finset.range (k - 1), (fibSeq i : ℂ) / (1 - z) ^ (k - 1 - i)) := by
  have hz1 : ‖z‖ < 1 := hz.trans goldenInv_lt_one
  have hfib_norm : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n (fibGenSeries ℂ) * z ^ n‖ := by
    simp only [coeff_fibGenSeries]; exact summable_norm_fibSeq_mul_pow hz
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · have hk : k = 0 := by omega
    subst hk
    simpa using hasSum_fibSeq_mul_pow hz
  · simp only [one_ne_zero, ↓reduceIte]
    have hmul := summable_norm_mul_powerSeries (hasSum_invOneSubPow_mul_pow (d := 1) hz1).1
      hfib_norm
    have h1 := (hasSum_invOneSubPow_mul_pow (d := 1) hz1).2.tsum_eq
    have h0 := (hasSum_fibSeq_mul_pow hz).tsum_eq
    have heq : ∑' n : ℕ, (binomiacci 1 n : ℂ) * z ^ n =
        1 / ((1 - z) * (1 - z - z ^ 2)) := by
      have hts := hmul.2
      rw [← rowGenSeries_one_eq] at hts
      simp only [coeff_rowGenSeries, coeff_fibGenSeries] at hts
      rw [hts, h1, h0]
      field_simp [one_sub_ne_zero_of_norm_lt_one hz1, one_sub_z_sub_z_sq_ne_zero hz]
    exact heq ▸ (Summable.of_norm (summable_norm_binomiacci_mul_pow 1 hz)).hasSum
  · have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    simp only [hk0, ↓reduceIte, hk1]
    have hmain := summable_norm_mul_powerSeries (hasSum_invOneSubPow_mul_pow (d := k) hz1).1
      hfib_norm
    have hmain_sum :
        (∑' n : ℕ, PowerSeries.coeff n ((PowerSeries.invOneSubPow ℂ k).val * fibGenSeries ℂ) *
          z ^ n) = 1 / ((1 - z) ^ k * (1 - z - z ^ 2)) := by
      rw [hmain.2, (hasSum_invOneSubPow_mul_pow (d := k) hz1).2.tsum_eq]
      simp only [coeff_fibGenSeries]
      rw [(hasSum_fibSeq_mul_pow hz).tsum_eq]
      field_simp [one_sub_ne_zero_of_norm_lt_one hz1, one_sub_z_sub_z_sq_ne_zero hz]
    have hterm_hasSum : ∀ i ∈ Finset.range (k - 1),
        HasSum (fun n : ℕ ↦
          ((fibSeq i : ℂ) * PowerSeries.coeff n (PowerSeries.invOneSubPow ℂ (k - 1 - i)).val) *
            z ^ n) ((fibSeq i : ℂ) / (1 - z) ^ (k - 1 - i)) := by
      intro i _
      have hsub := (hasSum_invOneSubPow_mul_pow (d := k - 1 - i) hz1).2.mul_left (fibSeq i : ℂ)
      convert hsub using 1
      · ext n; ring
      · rw [mul_one_div]
    have hsum_hasSum :
        HasSum (fun n : ℕ ↦
          (∑ i ∈ Finset.range (k - 1),
            (fibSeq i : ℂ) * PowerSeries.coeff n (PowerSeries.invOneSubPow ℂ (k - 1 - i)).val) *
              z ^ n)
          (∑ i ∈ Finset.range (k - 1), (fibSeq i : ℂ) / (1 - z) ^ (k - 1 - i)) := by
      simpa only [Finset.sum_mul] using hasSum_sum hterm_hasSum
    have hmain_hasSum : HasSum
        (fun n : ℕ ↦
          PowerSeries.coeff n ((PowerSeries.invOneSubPow ℂ k).val * fibGenSeries ℂ) * z ^ n)
        (1 / ((1 - z) ^ k * (1 - z - z ^ 2))) :=
      hmain_sum ▸ (Summable.of_norm hmain.1).hasSum
    have htot := hmain_hasSum.add hsum_hasSum
    refine htot.congr_fun fun n ↦ ?_
    have hrow : (binomiacci k n : ℂ) =
        PowerSeries.coeff n ((PowerSeries.invOneSubPow ℂ k).val * fibGenSeries ℂ) +
        ∑ i ∈ Finset.range (k - 1),
          (fibSeq i : ℂ) * PowerSeries.coeff n (PowerSeries.invOneSubPow ℂ (k - 1 - i)).val := by
      rw [← coeff_rowGenSeries (R := ℂ) k n, rowGenSeries_eq_repaired_closedForm k hk2, map_add,
        map_sum]
      simp
    rw [hrow, add_mul]

/-- Analytic counterexample at `z = 1 / 4`, `k = 2`: `A_2(1/4) = 388 / 99`, whereas the
un-exponentiated expression `1 / ((1 - z) * (1 - z - z^2)) + F_0 / (1 - z)` evaluates to
`108 / 33 = 36 / 11 = 324 / 99`. -/
theorem tsum_binomiacci_two_at_quarter_ne_paper_rhs :
    (∑' n : ℕ, (binomiacci 2 n : ℂ) * (1 / 4 : ℂ) ^ n) ≠
      1 / ((1 - (1 / 4 : ℂ)) * (1 - (1 / 4 : ℂ) - (1 / 4 : ℂ) ^ 2)) +
        (fibSeq 0 : ℂ) / (1 - (1 / 4 : ℂ)) := by
  have hz : ‖(1 / 4 : ℂ)‖ < (Real.sqrt 5 - 1) / 2 := by
    have hsqrt : (2 : ℝ) < Real.sqrt 5 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    linarith
  have hsum := (hasSum_binomiacci_mul_pow 2 hz).tsum_eq
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, Nat.reduceSub,
    Finset.range_one, Finset.sum_singleton, tsub_zero, pow_one, fibSeq_zero, Nat.cast_one] at hsum
  rw [hsum]
  norm_num

end AnalyticUnivariate

end Papers.arxiv_2503_17462
