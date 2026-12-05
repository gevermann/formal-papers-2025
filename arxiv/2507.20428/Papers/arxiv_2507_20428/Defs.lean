module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "A BBP-type formula for the
   remainder of the Madhava-Gregory-Leibniz series", arXiv:2507.20428,
   https://arxiv.org/abs/2507.20428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import PaperLib.Analysis.SpecialFunctions.DigammaMultiplication
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Definitions, Series Tails, and BBP Summability for `arXiv:2507.20428`

This module defines the partial sums, remainders, Pochhammer BBP components, and BBP series
terms for both the Madhava-Gregory-Leibniz series for `π / 4` and the alternating harmonic
series for `log 2`, together with tail-convergence identities, unconditional BBP summability, and
the real Gamma ratio formula for rising factorials.

## Main declarations

* `leibnizPartialSum`, `leibnizPartialSum_def`, `leibnizPartialSum_zero`,
  `leibnizPartialSum_one`, `leibnizPartialSum_succ`, `leibnizPartialSum_eq_sum_Icc`:
  partial sums `Sₙ` of the Madhava-Gregory-Leibniz series.
* `leibnizRemainder`, `leibnizRemainder_def`, `leibnizRemainder_zero`, `leibnizRemainder_one`,
  `leibnizRemainder_succ`, `tendsto_sum_leibnizRemainder`, `tendsto_sum_leibnizRemainder_shift`,
  `tendsto_sum_leibnizRemainder_half`: remainder `Rₙ = π / 4 - Sₙ` and its shifted tail limits.
* `log2PartialSum`, `log2PartialSum_def`, `log2PartialSum_one`, `log2PartialSum_eq_sum_Ico`,
  `log2PartialSum_succ`: partial sums of the alternating harmonic series for `log 2`.
* `log2Remainder`, `log2Remainder_def`, `log2Remainder_one`, `log2Remainder_succ`,
  `tendsto_sum_log2Remainder`, `tendsto_sum_log2Remainder_shift`: remainder `R'ₙ` and its tail
  convergence.
* `bbpSeriesComponent`, `bbpSeriesComponent_def`, `summable_bbpSeriesComponent`: base-16
  Pochhammer series components `S_{q,n}` and their summability.
* `leibnizBBPTerm`, `leibnizBBPTerm_def`, `leibnizBBPSum`, `leibnizBBPSum_def`,
  `summable_leibnizBBPTerm`, `leibnizBBPSum_eq_sum_components`, `leibnizBBPTerm_one`: BBP series
  terms and sums for `Rₙ`.
* `log2BBPTerm`, `log2BBPTerm_def`, `log2BBPSum`, `log2BBPSum_def`, `summable_log2BBPTerm`,
  `log2BBPSum_eq_sum_components`, `log2BBPTerm_one`: BBP series terms and sums for `R'ₙ`.
* `ascFactorial_eq_real_Gamma_div`: Gamma ratio representation `(a)_m = Γ(a + m) / Γ(a)` for
  `0 < a`.

## Source correspondence

Formalizes the definitions, notation, and series-tail preliminaries from
`BBPP_V16.tex` (`arXiv:2507.20428`):
* Section 1 (L54–58): `leibnizPartialSum`, `leibnizPartialSum_eq_sum_Icc`, `leibnizRemainder`,
  `tendsto_sum_leibnizRemainder`, `tendsto_sum_leibnizRemainder_shift`,
  `tendsto_sum_leibnizRemainder_half`.
* Section 1, Notation (L66–71): `ascFactorial_eq_real_Gamma_div`.
* Section 1, `\label{thm:main}` and Example `n = 1` (L75–87): `leibnizBBPTerm`,
  `leibnizBBPSum`, `summable_leibnizBBPTerm`, `leibnizBBPSum_eq_sum_components`,
  `leibnizBBPTerm_one`.
* Section 3, `\label{eq:sum-to-integral}` (L120–122): `bbpSeriesComponent`,
  `summable_bbpSeriesComponent`.
* Section 4, `\label{thm:log2}` and Example `n = 1` (L149–156, L176–184): `log2PartialSum`,
  `log2Remainder`, `tendsto_sum_log2Remainder`, `tendsto_sum_log2Remainder_shift`,
  `log2BBPTerm`, `log2BBPSum`, `summable_log2BBPTerm`, `log2BBPSum_eq_sum_components`,
  `log2BBPTerm_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_20428

open scoped Nat

/-! ### 1. Madhava-Gregory-Leibniz Partial Sums and Remainders -/

/-- The `n`-th partial sum `∑_{m=0}^{n-1} (-1)^m / (2m + 1)` of the Madhava-Gregory-Leibniz
series. -/
noncomputable def leibnizPartialSum (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1)

/-- Definitional unfolding of `leibnizPartialSum`. -/
theorem leibnizPartialSum_def (n : ℕ) :
    leibnizPartialSum n = ∑ m ∈ Finset.range n, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) :=
  rfl

/-- The `0`-th Leibniz partial sum is `0`. -/
@[simp]
theorem leibnizPartialSum_zero : leibnizPartialSum 0 = 0 := by
  rw [leibnizPartialSum_def, Finset.range_zero, Finset.sum_empty]

/-- The `1`-st Leibniz partial sum is `1`. -/
@[simp]
theorem leibnizPartialSum_one : leibnizPartialSum 1 = 1 := by
  rw [leibnizPartialSum_def, Finset.range_one, Finset.sum_singleton]
  norm_num

/-- Step recurrence for `leibnizPartialSum`. -/
theorem leibnizPartialSum_succ (n : ℕ) :
    leibnizPartialSum (n + 1) = leibnizPartialSum n + (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) := by
  rw [leibnizPartialSum_def, leibnizPartialSum_def, Finset.sum_range_succ]

/-- The `1`-indexed representation `∑_{j=1}^{n} (-1)^{j+1} / (2j - 1)` of `leibnizPartialSum n`.
-/
theorem leibnizPartialSum_eq_sum_Icc (n : ℕ) :
    leibnizPartialSum n = ∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (j + 1) / (2 * (j : ℝ) - 1) := by
  rw [leibnizPartialSum_def, Finset.sum_Icc_one_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hp : (-1 : ℝ) ^ (m + 1 + 1) = (-1 : ℝ) ^ m := by
    rw [add_assoc, pow_add]
    norm_num
  have hd : 2 * ((m + 1 : ℕ) : ℝ) - 1 = 2 * (m : ℝ) + 1 := by
    push_cast
    ring
  rw [hp, hd]

/-- The `n`-th remainder `π / 4 - leibnizPartialSum n` of the Madhava-Gregory-Leibniz series. -/
noncomputable def leibnizRemainder (n : ℕ) : ℝ :=
  Real.pi / 4 - leibnizPartialSum n

/-- Definitional unfolding of `leibnizRemainder`. -/
theorem leibnizRemainder_def (n : ℕ) :
    leibnizRemainder n = Real.pi / 4 - leibnizPartialSum n :=
  rfl

/-- The `0`-th Leibniz remainder is `π / 4`. -/
@[simp]
theorem leibnizRemainder_zero : leibnizRemainder 0 = Real.pi / 4 := by
  rw [leibnizRemainder_def, leibnizPartialSum_zero, sub_zero]

/-- The `1`-st Leibniz remainder is `π / 4 - 1`. -/
@[simp]
theorem leibnizRemainder_one : leibnizRemainder 1 = Real.pi / 4 - 1 := by
  rw [leibnizRemainder_def, leibnizPartialSum_one]

/-- Step recurrence for `leibnizRemainder`. -/
theorem leibnizRemainder_succ (n : ℕ) :
    leibnizRemainder (n + 1) = leibnizRemainder n - (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) := by
  rw [leibnizRemainder_def, leibnizRemainder_def, leibnizPartialSum_succ]
  ring

/-- The tail partial sums `∑_{m=n}^{n+M-1} (-1)^m / (2m + 1)` converge to `leibnizRemainder n`. -/
theorem tendsto_sum_leibnizRemainder (n : ℕ) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.Ico n (n + M), (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1))
      Filter.atTop (nhds (leibnizRemainder n)) := by
  have hpi : Filter.Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.range (n + M), (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1))
      Filter.atTop (nhds (Real.pi / 4)) := by
    have hcomp := Real.tendsto_sum_pi_div_four.comp (Filter.tendsto_add_atTop_nat n)
    refine hcomp.congr fun M ↦ ?_
    simp [add_comm n M]
  have hsub := hpi.sub_const (leibnizPartialSum n)
  rw [← leibnizRemainder_def] at hsub
  refine hsub.congr fun M ↦ ?_
  rw [← Finset.sum_range_add_sum_Ico
    (fun m : ℕ ↦ (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1)) (Nat.le_add_right n M),
    ← leibnizPartialSum_def, add_sub_cancel_left]

/-- Shifted tail partial-sum convergence: `∑_{j=0}^{M-1} (-1)^j / (2n + 2j + 1)` converges to
`(-1)^n * leibnizRemainder n`. -/
theorem tendsto_sum_leibnizRemainder_shift (n : ℕ) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j / (2 * (n : ℝ) + 2 * (j : ℝ) + 1))
      Filter.atTop (nhds ((-1 : ℝ) ^ n * leibnizRemainder n)) := by
  have hmul := (tendsto_sum_leibnizRemainder n).const_mul ((-1 : ℝ) ^ n)
  refine hmul.congr fun M ↦ ?_
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hp : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + j) = (-1 : ℝ) ^ j := by
    rw [← pow_add, show n + (n + j) = 2 * n + j by ring, pow_add, pow_mul]
    norm_num
  have hd : 2 * ((n + j : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 2 * (j : ℝ) + 1 := by
    push_cast
    ring
  rw [mul_div_assoc', hp, hd]

/-- Half-shifted alternating series convergence: `∑_{t=0}^{t_lim-1} (-1)^t / (t + (2n + 1)/2)`
converges to `2 * (-1)^n * leibnizRemainder n`. -/
theorem tendsto_sum_leibnizRemainder_half (n : ℕ) :
    Filter.Tendsto
      (fun t_lim : ℕ ↦
        ∑ t ∈ Finset.range t_lim, (-1 : ℝ) ^ t / ((t : ℝ) + (2 * (n : ℝ) + 1) / 2))
      Filter.atTop (nhds (2 * (-1 : ℝ) ^ n * leibnizRemainder n)) := by
  have hmul := (tendsto_sum_leibnizRemainder_shift n).const_mul 2
  rw [← mul_assoc] at hmul
  refine hmul.congr fun t_lim ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hd1 : 2 * (n : ℝ) + 2 * (t : ℝ) + 1 ≠ 0 := by positivity
  have hd2 : (t : ℝ) + (2 * (n : ℝ) + 1) / 2 ≠ 0 := by positivity
  field_simp
  ring

/-! ### 2. Alternating Harmonic Partial Sums and Remainders for `log 2` -/

/-- The `n`-th partial sum `∑_{m=0}^{n-2} (-1)^m / (m + 1)` of the alternating harmonic series
for `log 2` (defined as `0` for `n ≤ 1`). -/
noncomputable def log2PartialSum (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n - 1), (-1 : ℝ) ^ m / ((m : ℝ) + 1)

/-- Definitional unfolding of `log2PartialSum`. -/
theorem log2PartialSum_def (n : ℕ) :
    log2PartialSum n = ∑ m ∈ Finset.range (n - 1), (-1 : ℝ) ^ m / ((m : ℝ) + 1) :=
  rfl

/-- The `1`-st alternating harmonic partial sum is `0`. -/
@[simp]
theorem log2PartialSum_one : log2PartialSum 1 = 0 := by
  rw [log2PartialSum_def, Nat.sub_self, Finset.range_zero, Finset.sum_empty]

/-- The `1`-indexed representation `∑_{k=1}^{n-1} (-1)^{k-1} / k` of `log2PartialSum n` for
`1 ≤ n`. -/
theorem log2PartialSum_eq_sum_Ico {n : ℕ} (hn : 1 ≤ n) :
    log2PartialSum n = ∑ k ∈ Finset.Ico 1 n, (-1 : ℝ) ^ (k - 1) / (k : ℝ) := by
  rw [log2PartialSum_def]
  nth_rw 2 [← Nat.sub_add_cancel hn]
  rw [Finset.Ico_add_one_right_eq_Icc, Finset.sum_Icc_one_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Nat.add_sub_cancel]
  push_cast
  rfl

/-- Step recurrence for `log2PartialSum` when `1 ≤ n`. -/
theorem log2PartialSum_succ {n : ℕ} (hn : 1 ≤ n) :
    log2PartialSum (n + 1) = log2PartialSum n + (-1 : ℝ) ^ (n - 1) / (n : ℝ) := by
  rw [log2PartialSum_def, log2PartialSum_def, show n + 1 - 1 = (n - 1) + 1 by omega,
    Finset.sum_range_succ]
  have hd : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub hn]
    push_cast
    ring
  rw [hd]

/-- The `n`-th remainder `log 2 - log2PartialSum n` of the alternating harmonic series. -/
noncomputable def log2Remainder (n : ℕ) : ℝ :=
  Real.log 2 - log2PartialSum n

/-- Definitional unfolding of `log2Remainder`. -/
theorem log2Remainder_def (n : ℕ) :
    log2Remainder n = Real.log 2 - log2PartialSum n :=
  rfl

/-- The `1`-st alternating harmonic remainder is `log 2`. -/
@[simp]
theorem log2Remainder_one : log2Remainder 1 = Real.log 2 := by
  rw [log2Remainder_def, log2PartialSum_one, sub_zero]

/-- Step recurrence for `log2Remainder` when `1 ≤ n`. -/
theorem log2Remainder_succ {n : ℕ} (hn : 1 ≤ n) :
    log2Remainder (n + 1) = log2Remainder n - (-1 : ℝ) ^ (n - 1) / (n : ℝ) := by
  rw [log2Remainder_def, log2Remainder_def, log2PartialSum_succ hn]
  ring

/-- For `1 ≤ n`, the tail partial sums `∑_{k=n}^{n+M-1} (-1)^{k-1} / k` converge to
`log2Remainder n`. -/
theorem tendsto_sum_log2Remainder {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ k ∈ Finset.Ico n (n + M), (-1 : ℝ) ^ (k - 1) / (k : ℝ))
      Filter.atTop (nhds (log2Remainder n)) := by
  have hlog : Filter.Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.range ((n - 1) + M), (-1 : ℝ) ^ m / ((m : ℝ) + 1))
      Filter.atTop (nhds (Real.log 2)) := by
    have hcomp :=
      Real.tendsto_sum_range_alternatingHarmonic.comp (Filter.tendsto_add_atTop_nat (n - 1))
    refine hcomp.congr fun M ↦ ?_
    simp [add_comm (n - 1) M]
  have hsub := hlog.sub_const (log2PartialSum n)
  rw [← log2Remainder_def] at hsub
  refine hsub.congr fun M ↦ ?_
  rw [← Finset.sum_range_add_sum_Ico
      (fun m : ℕ ↦ (-1 : ℝ) ^ m / ((m : ℝ) + 1)) (Nat.le_add_right (n - 1) M),
    ← log2PartialSum_def, add_sub_cancel_left, Finset.sum_Ico_eq_sum_range,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : n + j - 1 = n - 1 + j := by omega
  have hd : ((n + j : ℕ) : ℝ) = ((n - 1 + j : ℕ) : ℝ) + 1 := by
    rw [show n + j = (n - 1 + j) + 1 by omega, Nat.cast_add, Nat.cast_one]
  rw [hidx, hd]

/-- For `1 ≤ n`, the shifted tail partial sums `∑_{j=0}^{M-1} (-1)^j / (n + j)` converge to
`(-1)^{n-1} * log2Remainder n`. -/
theorem tendsto_sum_log2Remainder_shift {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j / ((n : ℝ) + (j : ℝ)))
      Filter.atTop (nhds ((-1 : ℝ) ^ (n - 1) * log2Remainder n)) := by
  have hmul := (tendsto_sum_log2Remainder hn).const_mul ((-1 : ℝ) ^ (n - 1))
  refine hmul.congr fun M ↦ ?_
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hp : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n + j - 1) = (-1 : ℝ) ^ j := by
    rw [← pow_add, show (n - 1) + (n + j - 1) = 2 * (n - 1) + j by omega, pow_add, pow_mul]
    norm_num
  have hd : ((n + j : ℕ) : ℝ) = (n : ℝ) + (j : ℝ) := by
    push_cast
    ring
  rw [mul_div_assoc', hp, hd]

/-! ### 3. Base-16 Pochhammer Series Components and BBP Summability -/

/-- The base-16 Pochhammer series component `∑' k, 16^{-k} / (8k + q)_{2n}`. -/
noncomputable def bbpSeriesComponent (q n : ℕ) : ℝ :=
  ∑' k : ℕ, (1 / (16 : ℝ) ^ k) * (1 / (((8 * k + q).ascFactorial (2 * n) : ℕ) : ℝ))

/-- Definitional unfolding of `bbpSeriesComponent`. -/
theorem bbpSeriesComponent_def (q n : ℕ) :
    bbpSeriesComponent q n =
      ∑' k : ℕ, (1 / (16 : ℝ) ^ k) * (1 / (((8 * k + q).ascFactorial (2 * n) : ℕ) : ℝ)) :=
  rfl

/-- Every component series `k ↦ 16^{-k} / (8k + q)_{2n}` is unconditionally summable. -/
theorem summable_bbpSeriesComponent (q n : ℕ) :
    Summable (fun k : ℕ ↦
      (1 / (16 : ℝ) ^ k) * (1 / (((8 * k + q).ascFactorial (2 * n) : ℕ) : ℝ))) := by
  have hgeom : Summable (fun k : ℕ ↦ (1 / (16 : ℝ)) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hgeom
  rw [← one_div_pow]
  set d : ℕ := (8 * k + q).ascFactorial (2 * n)
  by_cases hd : d = 0
  · simp [hd]
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd)
    have hinv : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd1 (by positivity)
    exact mul_le_of_le_one_right (by positivity) hinv

/-- The `k`-th BBP summand inside the series representation of `leibnizRemainder n`. -/
noncomputable def leibnizBBPTerm (n k : ℕ) : ℝ :=
  (1 / (16 : ℝ) ^ k) *
    (8 / (((8 * k + 1).ascFactorial (2 * n) : ℕ) : ℝ) -
     4 / (((8 * k + 3).ascFactorial (2 * n) : ℕ) : ℝ) -
     4 / (((8 * k + 4).ascFactorial (2 * n) : ℕ) : ℝ) -
     2 / (((8 * k + 5).ascFactorial (2 * n) : ℕ) : ℝ) +
     1 / (((8 * k + 7).ascFactorial (2 * n) : ℕ) : ℝ) +
     1 / (((8 * k + 8).ascFactorial (2 * n) : ℕ) : ℝ))

/-- Definitional unfolding of `leibnizBBPTerm`. -/
theorem leibnizBBPTerm_def (n k : ℕ) :
    leibnizBBPTerm n k =
      (1 / (16 : ℝ) ^ k) *
        (8 / (((8 * k + 1).ascFactorial (2 * n) : ℕ) : ℝ) -
         4 / (((8 * k + 3).ascFactorial (2 * n) : ℕ) : ℝ) -
         4 / (((8 * k + 4).ascFactorial (2 * n) : ℕ) : ℝ) -
         2 / (((8 * k + 5).ascFactorial (2 * n) : ℕ) : ℝ) +
         1 / (((8 * k + 7).ascFactorial (2 * n) : ℕ) : ℝ) +
         1 / (((8 * k + 8).ascFactorial (2 * n) : ℕ) : ℝ)) :=
  rfl

/-- The full BBP series expression for `leibnizRemainder n`. -/
noncomputable def leibnizBBPSum (n : ℕ) : ℝ :=
  ((-1 : ℝ) ^ n * ((2 * n - 1)! : ℝ) / 16) * ∑' k : ℕ, leibnizBBPTerm n k

/-- Definitional unfolding of `leibnizBBPSum`. -/
theorem leibnizBBPSum_def (n : ℕ) :
    leibnizBBPSum n =
      ((-1 : ℝ) ^ n * ((2 * n - 1)! : ℝ) / 16) * ∑' k : ℕ, leibnizBBPTerm n k :=
  rfl

private lemma leibnizBBPTerm_eq_linear (n k : ℕ) :
    leibnizBBPTerm n k =
      8 * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 1).ascFactorial (2 * n) : ℕ) : ℝ))) -
      4 * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 3).ascFactorial (2 * n) : ℕ) : ℝ))) -
      4 * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 4).ascFactorial (2 * n) : ℕ) : ℝ))) -
      2 * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 5).ascFactorial (2 * n) : ℕ) : ℝ))) +
      1 * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 7).ascFactorial (2 * n) : ℕ) : ℝ))) +
      1 * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 8).ascFactorial (2 * n) : ℕ) : ℝ))) := by
  rw [leibnizBBPTerm_def]
  ring

/-- The Leibniz BBP series terms `leibnizBBPTerm n` are summable over `k : ℕ`. -/
theorem summable_leibnizBBPTerm (n : ℕ) : Summable (leibnizBBPTerm n) := by
  have hfn : leibnizBBPTerm n = fun k : ℕ ↦
      8 * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 1).ascFactorial (2 * n) : ℕ) : ℝ))) -
      4 * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 3).ascFactorial (2 * n) : ℕ) : ℝ))) -
      4 * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 4).ascFactorial (2 * n) : ℕ) : ℝ))) -
      2 * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 5).ascFactorial (2 * n) : ℕ) : ℝ))) +
      1 * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 7).ascFactorial (2 * n) : ℕ) : ℝ))) +
      1 * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 8).ascFactorial (2 * n) : ℕ) : ℝ))) :=
    funext (leibnizBBPTerm_eq_linear n)
  rw [hfn]
  exact ((((((summable_bbpSeriesComponent 1 n).mul_left 8).sub
    ((summable_bbpSeriesComponent 3 n).mul_left 4)).sub
    ((summable_bbpSeriesComponent 4 n).mul_left 4)).sub
    ((summable_bbpSeriesComponent 5 n).mul_left 2)).add
    ((summable_bbpSeriesComponent 7 n).mul_left 1)).add
    ((summable_bbpSeriesComponent 8 n).mul_left 1)

/-- Decomposition of `leibnizBBPSum n` into a linear combination of `bbpSeriesComponent q n`. -/
theorem leibnizBBPSum_eq_sum_components (n : ℕ) :
    leibnizBBPSum n =
      ((-1 : ℝ) ^ n * ((2 * n - 1)! : ℝ) / 16) *
        (8 * bbpSeriesComponent 1 n - 4 * bbpSeriesComponent 3 n -
         4 * bbpSeriesComponent 4 n - 2 * bbpSeriesComponent 5 n +
         bbpSeriesComponent 7 n + bbpSeriesComponent 8 n) := by
  have h1 := summable_bbpSeriesComponent 1 n |>.mul_left 8
  have h3 := summable_bbpSeriesComponent 3 n |>.mul_left 4
  have h4 := summable_bbpSeriesComponent 4 n |>.mul_left 4
  have h5 := summable_bbpSeriesComponent 5 n |>.mul_left 2
  have h7 := summable_bbpSeriesComponent 7 n |>.mul_left 1
  have h8 := summable_bbpSeriesComponent 8 n |>.mul_left 1
  rw [leibnizBBPSum_def]
  congr 1
  simp_rw [leibnizBBPTerm_eq_linear]
  rw [Summable.tsum_add ((((h1.sub h3).sub h4).sub h5).add h7) h8,
    Summable.tsum_add (((h1.sub h3).sub h4).sub h5) h7,
    Summable.tsum_sub ((h1.sub h3).sub h4) h5,
    Summable.tsum_sub (h1.sub h3) h4,
    Summable.tsum_sub h1 h3]
  simp only [tsum_mul_left, one_mul, bbpSeriesComponent_def]

private lemma cast_ascFactorial_two (k q : ℕ) :
    (((8 * k + q).ascFactorial (2 * 1) : ℕ) : ℝ) =
      (8 * (k : ℝ) + (q : ℝ)) * (8 * (k : ℝ) + ((q + 1 : ℕ) : ℝ)) := by
  simp only [mul_one, Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  push_cast
  ring

/-- Explicit quadratic-denominator expansion of `leibnizBBPTerm 1 k`. -/
theorem leibnizBBPTerm_one (k : ℕ) :
    leibnizBBPTerm 1 k =
      (1 / (16 : ℝ) ^ k) *
        (8 / ((8 * (k : ℝ) + 1) * (8 * (k : ℝ) + 2)) -
         4 / ((8 * (k : ℝ) + 3) * (8 * (k : ℝ) + 4)) -
         4 / ((8 * (k : ℝ) + 4) * (8 * (k : ℝ) + 5)) -
         2 / ((8 * (k : ℝ) + 5) * (8 * (k : ℝ) + 6)) +
         1 / ((8 * (k : ℝ) + 7) * (8 * (k : ℝ) + 8)) +
         1 / ((8 * (k : ℝ) + 8) * (8 * (k : ℝ) + 9))) := by
  rw [leibnizBBPTerm_def]
  simp only [cast_ascFactorial_two]
  norm_num

/-- The `k`-th BBP summand inside the series representation of `log2Remainder n`. -/
noncomputable def log2BBPTerm (n k : ℕ) : ℝ :=
  (1 / (16 : ℝ) ^ k) *
    (1 / (((8 * k + 1).ascFactorial (2 * n) : ℕ) : ℝ) +
     1 / (((8 * k + 2).ascFactorial (2 * n) : ℕ) : ℝ) +
     1 / (2 * (((8 * k + 3).ascFactorial (2 * n) : ℕ) : ℝ)) -
     1 / (4 * (((8 * k + 5).ascFactorial (2 * n) : ℕ) : ℝ)) -
     1 / (4 * (((8 * k + 6).ascFactorial (2 * n) : ℕ) : ℝ)) -
     1 / (8 * (((8 * k + 7).ascFactorial (2 * n) : ℕ) : ℝ)))

/-- Definitional unfolding of `log2BBPTerm`. -/
theorem log2BBPTerm_def (n k : ℕ) :
    log2BBPTerm n k =
      (1 / (16 : ℝ) ^ k) *
        (1 / (((8 * k + 1).ascFactorial (2 * n) : ℕ) : ℝ) +
         1 / (((8 * k + 2).ascFactorial (2 * n) : ℕ) : ℝ) +
         1 / (2 * (((8 * k + 3).ascFactorial (2 * n) : ℕ) : ℝ)) -
         1 / (4 * (((8 * k + 5).ascFactorial (2 * n) : ℕ) : ℝ)) -
         1 / (4 * (((8 * k + 6).ascFactorial (2 * n) : ℕ) : ℝ)) -
         1 / (8 * (((8 * k + 7).ascFactorial (2 * n) : ℕ) : ℝ))) :=
  rfl

/-- The full BBP series expression for `log2Remainder n`. -/
noncomputable def log2BBPSum (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n - 1) * ((2 * n - 1)! : ℝ) * ∑' k : ℕ, log2BBPTerm n k

/-- Definitional unfolding of `log2BBPSum`. -/
theorem log2BBPSum_def (n : ℕ) :
    log2BBPSum n =
      (-1 : ℝ) ^ (n - 1) * ((2 * n - 1)! : ℝ) * ∑' k : ℕ, log2BBPTerm n k :=
  rfl

private lemma log2BBPTerm_eq_linear (n k : ℕ) :
    log2BBPTerm n k =
      1 * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 1).ascFactorial (2 * n) : ℕ) : ℝ))) +
      1 * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 2).ascFactorial (2 * n) : ℕ) : ℝ))) +
      (1 / 2) * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 3).ascFactorial (2 * n) : ℕ) : ℝ))) -
      (1 / 4) * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 5).ascFactorial (2 * n) : ℕ) : ℝ))) -
      (1 / 4) * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 6).ascFactorial (2 * n) : ℕ) : ℝ))) -
      (1 / 8) * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 7).ascFactorial (2 * n) : ℕ) : ℝ))) := by
  rw [log2BBPTerm_def]
  simp only [one_div, mul_inv]
  ring

/-- The `log 2` BBP series terms `log2BBPTerm n` are summable over `k : ℕ`. -/
theorem summable_log2BBPTerm (n : ℕ) : Summable (log2BBPTerm n) := by
  have hfn : log2BBPTerm n = fun k : ℕ ↦
      1 * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 1).ascFactorial (2 * n) : ℕ) : ℝ))) +
      1 * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 2).ascFactorial (2 * n) : ℕ) : ℝ))) +
      (1 / 2) * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 3).ascFactorial (2 * n) : ℕ) : ℝ))) -
      (1 / 4) * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 5).ascFactorial (2 * n) : ℕ) : ℝ))) -
      (1 / 4) * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 6).ascFactorial (2 * n) : ℕ) : ℝ))) -
      (1 / 8) * ((1 / (16 : ℝ) ^ k) * (1 / (((8 * k + 7).ascFactorial (2 * n) : ℕ) : ℝ))) :=
    funext (log2BBPTerm_eq_linear n)
  rw [hfn]
  exact ((((((summable_bbpSeriesComponent 1 n).mul_left 1).add
    ((summable_bbpSeriesComponent 2 n).mul_left 1)).add
    ((summable_bbpSeriesComponent 3 n).mul_left (1 / 2))).sub
    ((summable_bbpSeriesComponent 5 n).mul_left (1 / 4))).sub
    ((summable_bbpSeriesComponent 6 n).mul_left (1 / 4))).sub
    ((summable_bbpSeriesComponent 7 n).mul_left (1 / 8))

/-- Decomposition of `log2BBPSum n` into a linear combination of `bbpSeriesComponent q n`. -/
theorem log2BBPSum_eq_sum_components (n : ℕ) :
    log2BBPSum n =
      (-1 : ℝ) ^ (n - 1) * ((2 * n - 1)! : ℝ) *
        (bbpSeriesComponent 1 n + bbpSeriesComponent 2 n +
         (1 / 2) * bbpSeriesComponent 3 n - (1 / 4) * bbpSeriesComponent 5 n -
         (1 / 4) * bbpSeriesComponent 6 n - (1 / 8) * bbpSeriesComponent 7 n) := by
  have h1 := summable_bbpSeriesComponent 1 n |>.mul_left 1
  have h2 := summable_bbpSeriesComponent 2 n |>.mul_left 1
  have h3 := summable_bbpSeriesComponent 3 n |>.mul_left (1 / 2)
  have h5 := summable_bbpSeriesComponent 5 n |>.mul_left (1 / 4)
  have h6 := summable_bbpSeriesComponent 6 n |>.mul_left (1 / 4)
  have h7 := summable_bbpSeriesComponent 7 n |>.mul_left (1 / 8)
  rw [log2BBPSum_def]
  congr 1
  simp_rw [log2BBPTerm_eq_linear]
  rw [Summable.tsum_sub ((((h1.add h2).add h3).sub h5).sub h6) h7,
    Summable.tsum_sub (((h1.add h2).add h3).sub h5) h6,
    Summable.tsum_sub ((h1.add h2).add h3) h5,
    Summable.tsum_add (h1.add h2) h3,
    Summable.tsum_add h1 h2]
  simp only [tsum_mul_left, one_mul, bbpSeriesComponent_def]

/-- Explicit quadratic-denominator expansion of `log2BBPTerm 1 k`. -/
theorem log2BBPTerm_one (k : ℕ) :
    log2BBPTerm 1 k =
      (1 / (16 : ℝ) ^ k) *
        (1 / ((8 * (k : ℝ) + 1) * (8 * (k : ℝ) + 2)) +
         1 / ((8 * (k : ℝ) + 2) * (8 * (k : ℝ) + 3)) +
         1 / (2 * ((8 * (k : ℝ) + 3) * (8 * (k : ℝ) + 4))) -
         1 / (4 * ((8 * (k : ℝ) + 5) * (8 * (k : ℝ) + 6))) -
         1 / (4 * ((8 * (k : ℝ) + 6) * (8 * (k : ℝ) + 7))) -
         1 / (8 * ((8 * (k : ℝ) + 7) * (8 * (k : ℝ) + 8)))) := by
  rw [log2BBPTerm_def]
  simp only [cast_ascFactorial_two]
  norm_num

/-! ### 4. Gamma Ratio Formula for Rising Factorials -/

/-- Rising factorial expressed as a ratio of real Gamma values: `(a)_m = Γ(a + m) / Γ(a)` for
`0 < a`. -/
theorem ascFactorial_eq_real_Gamma_div {a : ℕ} (ha : 0 < a) (m : ℕ) :
    (a.ascFactorial m : ℝ) = Real.Gamma ((a : ℝ) + m) / Real.Gamma a := by
  have hfac : (a - 1)! * a.ascFactorial m = (a + m - 1)! :=
    Nat.factorial_mul_ascFactorial' a m ha
  have hGa : Real.Gamma (a : ℝ) = ((a - 1)! : ℝ) := by
    have ha' : (a : ℝ) = ((a - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub ha]
      push_cast
      ring
    rw [ha', Real.Gamma_nat_eq_factorial]
  have hGam : Real.Gamma ((a : ℝ) + m) = ((a + m - 1)! : ℝ) := by
    have ham' : (a : ℝ) + m = ((a + m - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ a + m)]
      push_cast
      ring
    rw [ham', Real.Gamma_nat_eq_factorial]
  have hne : ((a - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hGa, hGam, eq_div_iff hne]
  exact_mod_cast (mul_comm (a.ascFactorial m) (a - 1)!).trans hfac

end Papers.arxiv_2507_20428
