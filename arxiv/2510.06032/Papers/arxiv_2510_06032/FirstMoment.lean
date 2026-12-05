module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "A Generalisation on Erdős
   Distinct Subset Sums Problem", arXiv:2510.06032, https://arxiv.org/abs/2510.06032. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06032.CoordinateMoments

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# First-Moment Lower Bound (Theorem `\ref{thm:first}`)

This module formalizes the first-moment statistical bridge argument (`main.tex:162-201`) using
$\mathbb{E}[\|X\|_1]$:

## Main declarations

* `pNormBallUnitCoeff_one`: exact unit-ball volume coefficient $C_{k,1} = 2^k / k!$.
* `sum_choose_abs_sub_half`: telescoping combinatorial identity
  $\sum_{i=0}^n \binom{n}{i} |n/2 - i| = n \binom{n-1}{\lfloor(n-1)/2\rfloor}$.
* `expectation_abs_sign_sum_eq`, `choose_mid_div_two_pow_mono`: exact formula and monotonicity in
  $n \ge 1$ for $\mathbb{E}[|\sum_{i=1}^n \epsilon_i|]$.
* `expectation_pNormVec_one_le`: non-asymptotic upper bound (`main.tex:189`) on
  $\mathbb{E}[\|X\|_1]$.
* `expectation_abs_sign_sum_asymp_le`: Wallis asymptotic upper bound
  $\mathbb{E}[|\sum_{i=1}^n \epsilon_i|] \le (1 + \varepsilon)\sqrt{n / (2\pi)}$.
* `firstMomentConst`, `first_moment_bound`, `first_moment_min_bound`: Theorem `\ref{thm:first}`
  (`main.tex:164-201`).

## Source correspondence

* `main.tex:164-201` (Theorem `\ref{thm:first}`): `pNormBallUnitCoeff_one`,
  `sum_choose_abs_sub_half`, `expectation_abs_sign_sum_eq`, `choose_mid_div_two_pow_mono`,
  `expectation_pNormVec_one_le`, `expectation_abs_sign_sum_asymp_le`, `firstMomentConst`,
  `first_moment_bound`, `first_moment_min_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_06032

open MeasureTheory Real

/-! ### $\ell^1$ Unit-Ball Volume Coefficient and First-Moment Identities -/

/-- Exact unit-ball volume coefficient for `p = 1`: $C_{k,1} = 2^k / k!$. -/
theorem pNormBallUnitCoeff_one (k : ℕ) :
    pNormBallUnitCoeff k 1 = 2 ^ k / (k.factorial : ℝ) := by
  rw [pNormBallUnitCoeff_def]
  have h1 : 1 + 1 / (1 : ℝ) = ((1 : ℕ) : ℝ) + 1 := by norm_num
  have hk : 1 + (k : ℝ) / 1 = (k : ℝ) + 1 := by ring
  rw [h1, hk, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  norm_num

private lemma sum_weighted_choose_telescoping (m k : ℕ) :
    ∑ i ∈ Finset.range (k + 1),
        (((m + 1 : ℕ) : ℝ) - 2 * (i : ℝ)) * ((m + 1).choose i : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal :
        ((m + 1).choose (k + 1) : ℝ) = (m.choose (k + 1) : ℝ) + (m.choose k : ℝ) := by
      have hnat : (m + 1).choose (k + 1) = m.choose k + m.choose (k + 1) :=
        Nat.choose_succ_succ m k
      have hreal : ((m + 1).choose (k + 1) : ℝ) = (m.choose k : ℝ) + (m.choose (k + 1) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have habs :
        ((k + 1 : ℕ) : ℝ) * ((m + 1).choose (k + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
      have hnat : (m + 1) * m.choose k = (m + 1).choose (k + 1) * (k + 1) :=
        Nat.add_one_mul_choose_eq m k
      have hreal : ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) =
          ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hstep :
        (((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) * ((m + 1).choose (k + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * ((m.choose (k + 1) : ℝ) - (m.choose k : ℝ)) := by
      calc (((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) * ((m + 1).choose (k + 1) : ℝ)
          = ((m + 1 : ℕ) : ℝ) * ((m + 1).choose (k + 1) : ℝ) -
              2 * (((k + 1 : ℕ) : ℝ) * ((m + 1).choose (k + 1) : ℝ)) := by ring
        _ = ((m + 1 : ℕ) : ℝ) * ((m.choose (k + 1) : ℝ) + (m.choose k : ℝ)) -
              2 * (((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ)) := by rw [habs, hpascal]
        _ = ((m + 1 : ℕ) : ℝ) * ((m.choose (k + 1) : ℝ) - (m.choose k : ℝ)) := by ring
    rw [hstep]
    ring

/-- Telescoping binomial identity:
$\sum_{i=0}^n \binom{n}{i} |n/2 - i| = n \binom{n-1}{\lfloor (n-1)/2 \rfloor}$ for $n \ge 1$. -/
theorem sum_choose_abs_sub_half (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |(n : ℝ) / 2 - i| =
      (n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm_sub : m + 1 - 1 = m := Nat.succ_sub_one m
  rw [hm_sub]
  let g : ℕ → ℝ := fun i ↦ ((m + 1).choose i : ℝ) * (((m + 1 : ℕ) : ℝ) / 2 - i)
  rcases Nat.even_or_odd' (m + 1) with ⟨r, hr | hr⟩
  · have hr_pos : 1 ≤ r := by omega
    have hr_div : m / 2 = r - 1 := by omega
    have hr_split : m + 1 + 1 = r + (r + 1) := by omega
    rw [hr_div, hr_split, Finset.sum_range_add]
    have hfirst :
        ∑ i ∈ Finset.range r,
            ((m + 1).choose i : ℝ) * |((m + 1 : ℕ) : ℝ) / 2 - i| =
          ∑ i ∈ Finset.range r, g i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : i < r := Finset.mem_range.mp hi
      have hnonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) / 2 - i := by
        have hle : (i : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / 2 := by
          have : 2 * i ≤ m + 1 := by omega
          have hreal : (2 : ℝ) * i ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        linarith
      rw [abs_of_nonneg hnonneg]
    have hsecond :
        ∑ j ∈ Finset.range (r + 1),
            ((m + 1).choose (r + j) : ℝ) * |((m + 1 : ℕ) : ℝ) / 2 - ((r + j : ℕ) : ℝ)| =
          ∑ i ∈ Finset.range r, g i := by
      rw [Finset.sum_range_succ']
      have hmid :
          ((m + 1).choose (r + 0) : ℝ) * |((m + 1 : ℕ) : ℝ) / 2 - ((r + 0 : ℕ) : ℝ)| = 0 := by
        have hm_r : ((m + 1 : ℕ) : ℝ) = 2 * (r : ℝ) := by exact_mod_cast hr
        simp [hm_r]
      rw [hmid, add_zero, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : i < r := Finset.mem_range.mp hi
      have hidx : r + (r - 1 - i + 1) = (m + 1) - i := by omega
      have him_le : i ≤ m + 1 := by omega
      have hchoose : (m + 1).choose ((m + 1) - i) = (m + 1).choose i := Nat.choose_symm him_le
      have hcast : (((m + 1 - i : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) - (i : ℝ) :=
        Nat.cast_sub him_le
      have hnonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) / 2 - (i : ℝ) := by
        have : 2 * i ≤ m + 1 := by omega
        have hreal : (2 : ℝ) * i ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      rw [hidx, hchoose, hcast]
      have habs : |((m + 1 : ℕ) : ℝ) / 2 - (((m + 1 : ℕ) : ℝ) - (i : ℝ))| =
          ((m + 1 : ℕ) : ℝ) / 2 - (i : ℝ) := by
        rw [show ((m + 1 : ℕ) : ℝ) / 2 - (((m + 1 : ℕ) : ℝ) - (i : ℝ)) =
            -(((m + 1 : ℕ) : ℝ) / 2 - (i : ℝ)) by ring, abs_neg, abs_of_nonneg hnonneg]
      rw [habs]
    rw [hfirst, hsecond, ← two_mul]
    have htele := sum_weighted_choose_telescoping m (r - 1)
    have hr_succ : (r - 1) + 1 = r := by omega
    rw [hr_succ] at htele
    calc 2 * ∑ i ∈ Finset.range r, g i
        = ∑ i ∈ Finset.range r,
            (((m + 1 : ℕ) : ℝ) - 2 * (i : ℝ)) * ((m + 1).choose i : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [g]
          ring
      _ = ((m + 1 : ℕ) : ℝ) * (m.choose (r - 1) : ℝ) := htele
  · have hr_div : m / 2 = r := by omega
    have hr_split : m + 1 + 1 = (r + 1) + (r + 1) := by omega
    rw [hr_div, hr_split, Finset.sum_range_add]
    have hfirst :
        ∑ i ∈ Finset.range (r + 1),
            ((m + 1).choose i : ℝ) * |((m + 1 : ℕ) : ℝ) / 2 - i| =
          ∑ i ∈ Finset.range (r + 1), g i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : i < r + 1 := Finset.mem_range.mp hi
      have hnonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) / 2 - i := by
        have : 2 * i ≤ m + 1 := by omega
        have hreal : (2 : ℝ) * i ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      rw [abs_of_nonneg hnonneg]
    have hsecond :
        ∑ j ∈ Finset.range (r + 1),
            ((m + 1).choose (r + 1 + j) : ℝ) * |((m + 1 : ℕ) : ℝ) / 2 - ((r + 1 + j : ℕ) : ℝ)| =
          ∑ i ∈ Finset.range (r + 1), g i := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : i < r + 1 := Finset.mem_range.mp hi
      have hidx : r + 1 + (r + 1 - 1 - i) = (m + 1) - i := by omega
      have him_le : i ≤ m + 1 := by omega
      have hchoose : (m + 1).choose ((m + 1) - i) = (m + 1).choose i := Nat.choose_symm him_le
      have hcast : (((m + 1 - i : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) - (i : ℝ) :=
        Nat.cast_sub him_le
      have hnonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) / 2 - (i : ℝ) := by
        have : 2 * i ≤ m + 1 := by omega
        have hreal : (2 : ℝ) * i ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      rw [hidx, hchoose, hcast]
      have habs : |((m + 1 : ℕ) : ℝ) / 2 - (((m + 1 : ℕ) : ℝ) - (i : ℝ))| =
          ((m + 1 : ℕ) : ℝ) / 2 - (i : ℝ) := by
        rw [show ((m + 1 : ℕ) : ℝ) / 2 - (((m + 1 : ℕ) : ℝ) - (i : ℝ)) =
            -(((m + 1 : ℕ) : ℝ) / 2 - (i : ℝ)) by ring, abs_neg, abs_of_nonneg hnonneg]
      rw [habs]
    rw [hfirst, hsecond, ← two_mul]
    have htele := sum_weighted_choose_telescoping m r
    calc 2 * ∑ i ∈ Finset.range (r + 1), g i
        = ∑ i ∈ Finset.range (r + 1),
            (((m + 1 : ℕ) : ℝ) - 2 * (i : ℝ)) * ((m + 1).choose i : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [g]
          ring
      _ = ((m + 1 : ℕ) : ℝ) * (m.choose r : ℝ) := htele

/-- Exact expectation formula for the centered sign sum when `1 ≤ n`:
$\mathbb{E}[|\sum_{i=1}^n \epsilon_i|] = \frac{n}{2^n} \binom{n-1}{\lfloor (n-1)/2 \rfloor}$. -/
theorem expectation_abs_sign_sum_eq (n : ℕ) (hn : 1 ≤ n) :
    ∫ ω, |∑ i : Fin n, signWeight (ω i)| ∂(uniformSignMeasure n) =
      (n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ n := by
  rw [integral_uniformSignMeasure_real]
  have hpow1 :
      ∑ ω : signSampleSpace n, |∑ i : Fin n, signWeight (ω i)| =
        ∑ ω : signSampleSpace n, |∑ i : Fin n, signWeight (ω i)| ^ (1 : ℝ) := by
    simp [Real.rpow_one]
  rw [hpow1, sum_abs_sign_sum_rpow_eq_binom n 1]
  have hrpow1 :
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * |(n : ℝ) / 2 - j| ^ (1 : ℝ) =
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * |(n : ℝ) / 2 - j| := by
    simp [Real.rpow_one]
  rw [hrpow1, sum_choose_abs_sub_half n hn, inv_pow, div_eq_inv_mul, mul_comm]

private lemma choose_mid_div_two_pow_step {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * ((k - 1).choose ((k - 1) / 2) : ℝ) / (2 : ℝ) ^ k ≤
      ((k + 1 : ℕ) : ℝ) * (k.choose (k / 2) : ℝ) / (2 : ℝ) ^ (k + 1) := by
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hidx1 : (2 * (s + 1) - 1) / 2 = s := by omega
    have hidx2 : (2 * (s + 1)) / 2 = s + 1 := by omega
    have hsub : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
    rw [hidx1, hidx2, hsub]
    have habs :
        ((2 * (s + 1) : ℕ) : ℝ) * ((2 * s + 1).choose s : ℝ) =
          ((s + 1 : ℕ) : ℝ) * ((2 * (s + 1)).choose (s + 1) : ℝ) := by
      have hnat : (2 * s + 2) * (2 * s + 1).choose s = (2 * s + 2).choose (s + 1) * (s + 1) :=
        Nat.add_one_mul_choose_eq (2 * s + 1) s
      have hnat' : (2 * (s + 1)) * (2 * s + 1).choose s =
          (s + 1) * (2 * (s + 1)).choose (s + 1) := by
        rw [show 2 * (s + 1) = 2 * s + 2 by ring, hnat, Nat.mul_comm]
      exact_mod_cast hnat'
    rw [habs, pow_succ]
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * (s + 1)) * 2 := by positivity
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have hc_nonneg : (0 : ℝ) ≤ ((2 * (s + 1)).choose (s + 1) : ℝ) := Nat.cast_nonneg _
    have hle :
        ((s + 1 : ℕ) : ℝ) * 2 ≤ ((2 * (s + 1) + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hmul :
        ((s + 1 : ℕ) : ℝ) * ((2 * (s + 1)).choose (s + 1) : ℝ) *
            ((2 : ℝ) ^ (2 * (s + 1)) * 2) =
          (((s + 1 : ℕ) : ℝ) * 2) *
            (((2 * (s + 1)).choose (s + 1) : ℝ) * (2 : ℝ) ^ (2 * (s + 1))) := by
      ring
    have hrhs :
        ((2 * (s + 1) + 1 : ℕ) : ℝ) * ((2 * (s + 1)).choose (s + 1) : ℝ) *
            (2 : ℝ) ^ (2 * (s + 1)) =
          ((2 * (s + 1) + 1 : ℕ) : ℝ) *
            (((2 * (s + 1)).choose (s + 1) : ℝ) * (2 : ℝ) ^ (2 * (s + 1))) := by
      ring
    rw [hmul, hrhs]
    exact mul_le_mul_of_nonneg_right hle (mul_nonneg hc_nonneg (by positivity))
  · have hsub : 2 * r + 1 - 1 = 2 * r := by omega
    have hidx1 : (2 * r) / 2 = r := by omega
    have hidx2 : (2 * r + 1) / 2 = r := by omega
    rw [hsub, hidx1, hidx2]
    have habs :
        ((2 * r + 1 + 1 : ℕ) : ℝ) * ((2 * r + 1).choose r : ℝ) =
          2 * (((2 * r + 1 : ℕ) : ℝ) * ((2 * r).choose r : ℝ)) := by
      have hsymm : (2 * r + 1).choose r = (2 * r + 1).choose (r + 1) := by
        simpa [show 2 * r + 1 - r = r + 1 by omega] using
          (Nat.choose_symm (by omega : r ≤ 2 * r + 1)).symm
      have hnat : (2 * r + 1) * (2 * r).choose r = (2 * r + 1).choose (r + 1) * (r + 1) :=
        Nat.add_one_mul_choose_eq (2 * r) r
      have hnat2 : (2 * r + 1 + 1) * (2 * r + 1).choose r =
          2 * ((2 * r + 1) * (2 * r).choose r) := by
        rw [hsymm, hnat]
        ring
      exact_mod_cast hnat2
    rw [habs, pow_succ]
    have heq :
        ((2 * r + 1 : ℕ) : ℝ) * ((2 * r).choose r : ℝ) / (2 : ℝ) ^ (2 * r + 1) =
          2 * (((2 * r + 1 : ℕ) : ℝ) * ((2 * r).choose r : ℝ)) /
            ((2 : ℝ) ^ (2 * r + 1) * 2) := by
      field_simp
    exact le_of_eq heq

/-- Monotonicity of $\frac{n}{2^n} \binom{n-1}{\lfloor (n-1)/2 \rfloor}$ in $n \ge 1$. -/
theorem choose_mid_div_two_pow_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (m : ℝ) * ((m - 1).choose ((m - 1) / 2) : ℝ) / (2 : ℝ) ^ m ≤
      (n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact ih.trans (choose_mid_div_two_pow_step (hm.trans hk))

/-- Non-asymptotic first-moment upper bound:
$\mathbb{E}[\|X\|_1] \le \frac{k M n}{2^n} \binom{n-1}{\lfloor (n-1)/2 \rfloor}$ for $n \ge 1$. -/
theorem expectation_pNormVec_one_le {n k M : ℕ} (hn : 1 ≤ n)
    {a : Fin n → Fin k → ℤ} (ha : IsBoundedDistinctSubsetSum M a) :
    ∫ ω, ‖pNormVec a 1 ω‖ ∂(uniformSignMeasure n) ≤
      (k : ℝ) * (M : ℝ) * (n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ n := by
  have hle := expectation_pNormVec_rpow_le (p := 1) le_rfl ha
  simp_rw [Real.rpow_one] at hle
  rw [expectation_abs_sign_sum_eq n hn] at hle
  calc ∫ ω, ‖pNormVec a 1 ω‖ ∂(uniformSignMeasure n)
      ≤ (k : ℝ) * (M : ℝ) *
          ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ n) := hle
    _ = (k : ℝ) * (M : ℝ) * (n : ℝ) *
          ((n - 1).choose ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ n := by ring

private lemma choose_mid_div_two_pow_even_le {m : ℕ} (hm : 1 ≤ m) :
    ((2 * m : ℕ) : ℝ) * ((2 * m - 1).choose ((2 * m - 1) / 2) : ℝ) / (2 : ℝ) ^ (2 * m) ≤
      Real.sqrt (((2 * m : ℕ) : ℝ) / (2 * Real.pi)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hidx : (2 * m - 1) / 2 = m - 1 := by omega
  have habs_nat : (2 * m) * (2 * m - 1).choose (m - 1) = m * (2 * m).choose m := by
    have hnat := Nat.add_one_mul_choose_eq (2 * m - 1) (m - 1)
    have h1 : 2 * m - 1 + 1 = 2 * m := by omega
    have h2 : m - 1 + 1 = m := by omega
    rw [h1, h2] at hnat
    linarith
  have habs :
      ((2 * m : ℕ) : ℝ) * ((2 * m - 1).choose (m - 1) : ℝ) =
        (m : ℝ) * ((2 * m).choose m : ℝ) := by
    exact_mod_cast habs_nat
  have hcb := Nat.two_mul_choose_le_four_pow_div_sqrt_pi_mul hm
  have h2pow : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
    rw [pow_mul]
    norm_num
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_eq : (m : ℝ) / Real.sqrt (Real.pi * m) =
      Real.sqrt (((2 * m : ℕ) : ℝ) / (2 * Real.pi)) := by
    have hratio : ((2 * m : ℕ) : ℝ) / (2 * Real.pi) = (m : ℝ) / Real.pi := by
      push_cast
      ring
    rw [hratio]
    symm
    rw [Real.sqrt_eq_iff_eq_sq (div_nonneg hm_pos.le hpi.le) (by positivity), div_pow,
      Real.sq_sqrt (mul_nonneg hpi.le hm_pos.le)]
    field_simp
  rw [hidx, habs, h2pow, ← hsqrt_eq]
  have hdiv :
      (m : ℝ) * ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m ≤
        (m : ℝ) * ((4 : ℝ) ^ m / Real.sqrt (Real.pi * m)) / (4 : ℝ) ^ m := by
    gcongr
  have h4ne : (4 : ℝ) ^ m ≠ 0 := by positivity
  have hsimp :
      (m : ℝ) * ((4 : ℝ) ^ m / Real.sqrt (Real.pi * m)) / (4 : ℝ) ^ m =
        (m : ℝ) / Real.sqrt (Real.pi * m) := by
    field_simp [h4ne]
  exact hdiv.trans_eq hsimp

/-- Asymptotic Wallis upper bound on the expected centered sign sum:
$\mathbb{E}[|\sum_{i=1}^n \epsilon_i|] \le (1 + \varepsilon)\sqrt{n / (2\pi)}$ for large $n$. -/
theorem expectation_abs_sign_sum_asymp_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∫ ω, |∑ i : Fin n, signWeight (ω i)| ∂(uniformSignMeasure n) ≤
        (1 + ε) * Real.sqrt ((n : ℝ) / (2 * Real.pi)) := by
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (by positivity : 0 < 2 * ε + ε ^ 2)
  refine ⟨max 2 (K + 1), fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left 2 (K + 1)) hn
  have hnK : K + 1 ≤ n := le_trans (le_max_right 2 (K + 1)) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [expectation_abs_sign_sum_eq n hn1]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have heven := choose_mid_div_two_pow_even_le hm
    have hsqrt_nonneg : 0 ≤ Real.sqrt (((2 * m : ℕ) : ℝ) / (2 * Real.pi)) := Real.sqrt_nonneg _
    have h1le : 1 ≤ 1 + ε := by linarith
    calc ((2 * m : ℕ) : ℝ) * ((2 * m - 1).choose ((2 * m - 1) / 2) : ℝ) / (2 : ℝ) ^ (2 * m)
        ≤ Real.sqrt (((2 * m : ℕ) : ℝ) / (2 * Real.pi)) := heven
      _ = 1 * Real.sqrt (((2 * m : ℕ) : ℝ) / (2 * Real.pi)) := (one_mul _).symm
      _ ≤ (1 + ε) * Real.sqrt (((2 * m : ℕ) : ℝ) / (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_right h1le hsqrt_nonneg
  · have hmono :
        ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 1 - 1).choose ((2 * m + 1 - 1) / 2) : ℝ) /
            (2 : ℝ) ^ (2 * m + 1) ≤
          ((2 * (m + 1) : ℕ) : ℝ) * ((2 * (m + 1) - 1).choose ((2 * (m + 1) - 1) / 2) : ℝ) /
            (2 : ℝ) ^ (2 * (m + 1)) := by
      simpa [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] using
        choose_mid_div_two_pow_mono hn1 (Nat.le_succ (2 * m + 1))
    have heven := choose_mid_div_two_pow_even_le (by omega : 1 ≤ m + 1)
    have hinv_lt : 1 / ((2 * m + 1 : ℕ) : ℝ) < 2 * ε + ε ^ 2 := by
      have hle_cast : ((K : ℝ) + 1) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hnK
      have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hdiv_le : 1 / ((2 * m + 1 : ℕ) : ℝ) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le hK_pos hle_cast
      exact hdiv_le.trans_lt hK
    have hsqrt_factor : Real.sqrt (1 + 1 / ((2 * m + 1 : ℕ) : ℝ)) ≤ 1 + ε := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith
    have hsplit :
        Real.sqrt (((2 * (m + 1) : ℕ) : ℝ) / (2 * Real.pi)) =
          Real.sqrt (1 + 1 / ((2 * m + 1 : ℕ) : ℝ)) *
            Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / (2 * Real.pi)) := by
      have hmul :
          (1 + 1 / ((2 * m + 1 : ℕ) : ℝ)) * (((2 * m + 1 : ℕ) : ℝ) / (2 * Real.pi)) =
            ((2 * (m + 1) : ℕ) : ℝ) / (2 * Real.pi) := by
        push_cast
        field_simp [hn_pos.ne']
        ring
      rw [← hmul, Real.sqrt_mul (by positivity)]
    calc ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 1 - 1).choose ((2 * m + 1 - 1) / 2) : ℝ) /
            (2 : ℝ) ^ (2 * m + 1)
        ≤ ((2 * (m + 1) : ℕ) : ℝ) * ((2 * (m + 1) - 1).choose ((2 * (m + 1) - 1) / 2) : ℝ) /
            (2 : ℝ) ^ (2 * (m + 1)) := hmono
      _ ≤ Real.sqrt (((2 * (m + 1) : ℕ) : ℝ) / (2 * Real.pi)) := heven
      _ = Real.sqrt (1 + 1 / ((2 * m + 1 : ℕ) : ℝ)) *
            Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / (2 * Real.pi)) := hsplit
      _ ≤ (1 + ε) * Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_right hsqrt_factor (Real.sqrt_nonneg _)

/-! ### Theorem `\ref{thm:first}`: First-Moment Lower Bound -/

/-- Asymptotic first-moment constant $\frac{1}{k+1} \sqrt{\frac{\pi}{2}} (k!)^{1/k}$. -/
@[expose]
noncomputable def firstMomentConst (k : ℕ) : ℝ :=
  (1 / ((k : ℝ) + 1)) * Real.sqrt (Real.pi / 2) * ((k.factorial : ℝ) ^ (1 / (k : ℝ)))

theorem firstMomentConst_def (k : ℕ) :
    firstMomentConst k =
      (1 / ((k : ℝ) + 1)) * Real.sqrt (Real.pi / 2) * ((k.factorial : ℝ) ^ (1 / (k : ℝ))) :=
  rfl

/-- Positivity of `firstMomentConst k` for every positive dimension `k > 0`. -/
theorem firstMomentConst_pos {k : ℕ} (hk : 0 < k) : 0 < firstMomentConst k := by
  rw [firstMomentConst_def]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := add_pos hk_pos zero_lt_one
  have h1 : 0 < 1 / ((k : ℝ) + 1) := div_pos one_pos hk1_pos
  have h2 : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  have h3 : 0 < (k.factorial : ℝ) ^ (1 / (k : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr k.factorial_pos) _
  exact mul_pos (mul_pos h1 h2) h3

/-- First-moment asymptotic lower bound: for fixed dimension `k > 0` and `ε > 0`, for all
sufficiently large `n`, any `M`-bounded distinct subset sum sequence in `ℤ^k` satisfies
$M \ge (1 - \varepsilon) \cdot \frac{1}{k+1}\sqrt{\frac{\pi}{2}}(k!)^{1/k}
\frac{2^{n/k}}{\sqrt{n}}$. -/
theorem first_moment_bound {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (M : ℕ) (a : Fin n → Fin k → ℤ),
      IsBoundedDistinctSubsetSum M a →
      (1 - ε) * firstMomentConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) ≤
        (M : ℝ) := by
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨0, fun n _ M _ _ ↦ ?_⟩
    have h1ε : 1 - ε ≤ 0 := sub_nonpos.mpr hε1
    have hconst : 0 ≤ firstMomentConst k := (firstMomentConst_pos hk).le
    have hpow : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n := by positivity
    have hnonpos :
        (1 - ε) * firstMomentConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1ε hconst) hpow
    exact hnonpos.trans (Nat.cast_nonneg M)
  · have hε2 : 0 < ε / 2 := by linarith
    obtain ⟨N₁, hN₁⟩ := expectation_pNormVec_rpow_ge hk (p := 1) le_rfl hε2
    obtain ⟨N₂, hN₂⟩ := expectation_abs_sign_sum_asymp_le hε2
    refine ⟨max 1 (max N₁ N₂), fun n hn M a ha ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 (max N₁ N₂)) hn
    have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 1 _)) hn
    have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 1 _)) hn
    have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlow := hN₁ n hnN₁ M a ha
    simp_rw [Real.rpow_one] at hlow
    rw [pNormBallUnitCoeff_one k] at hlow
    have hrad :
        ((2 : ℝ) ^ n / ((2 : ℝ) ^ k / (k.factorial : ℝ))) ^ (1 / (k : ℝ)) =
          (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (k.factorial : ℝ) ^ (1 / (k : ℝ)) := by
      have hrew : (2 : ℝ) ^ n / ((2 : ℝ) ^ k / (k.factorial : ℝ)) =
          ((2 : ℝ) ^ n * (k.factorial : ℝ)) / (2 : ℝ) ^ k := by
        field_simp
      rw [hrew, Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
      have h2n : ((2 : ℝ) ^ n) ^ (1 / (k : ℝ)) = (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num), mul_one_div]
      have h2k : ((2 : ℝ) ^ k) ^ (1 / (k : ℝ)) = 2 := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
          mul_one_div_cancel hk_real.ne', Real.rpow_one]
      rw [h2n, h2k]
      ring
    rw [hrad] at hlow
    have hup1 := expectation_pNormVec_one_le hn1 ha
    have hup2 := hN₂ n hnN₂
    rw [expectation_abs_sign_sum_eq n hn1] at hup2
    have hup :
        ∫ ω, ‖pNormVec a 1 ω‖ ∂(uniformSignMeasure n) ≤
          (k : ℝ) * (M : ℝ) * ((1 + ε / 2) * Real.sqrt ((n : ℝ) / (2 * Real.pi))) := by
      have hmul :
          (k : ℝ) * (M : ℝ) * ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ n) ≤
            (k : ℝ) * (M : ℝ) * ((1 + ε / 2) * Real.sqrt ((n : ℝ) / (2 * Real.pi))) :=
        mul_le_mul_of_nonneg_left hup2 (by positivity)
      calc ∫ ω, ‖pNormVec a 1 ω‖ ∂(uniformSignMeasure n)
          ≤ (k : ℝ) * (M : ℝ) * (n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ n :=
            hup1
        _ = (k : ℝ) * (M : ℝ) *
              ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ n) := by ring
        _ ≤ (k : ℝ) * (M : ℝ) * ((1 + ε / 2) * Real.sqrt ((n : ℝ) / (2 * Real.pi))) := hmul
    have hcomb := hlow.trans hup
    have hsqrt_div :
        Real.sqrt ((n : ℝ) / (2 * Real.pi)) = Real.sqrt n / Real.sqrt (2 * Real.pi) :=
      Real.sqrt_div hn_real.le (2 * Real.pi)
    rw [hsqrt_div] at hcomb
    have hsqrt_pi : (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi) = Real.sqrt (Real.pi / 2) := by
      symm
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow,
        Real.sq_sqrt (by positivity)]
      ring
    have hsqrt2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_real
    have h1pe2_pos : 0 < 1 + ε / 2 := by linarith
    have hden_pos : 0 < (k : ℝ) * (1 + ε / 2) * Real.sqrt n := by positivity
    have hmul_comb :
        ((1 - ε / 2) * ((k : ℝ) / ((k : ℝ) + 1)) *
            ((1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (k.factorial : ℝ) ^ (1 / (k : ℝ)))) *
            Real.sqrt (2 * Real.pi) ≤
          (k : ℝ) * (M : ℝ) * ((1 + ε / 2) * (Real.sqrt n / Real.sqrt (2 * Real.pi))) *
            Real.sqrt (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hcomb hsqrt2pi_pos.le
    have hM_rhs :
        (k : ℝ) * (M : ℝ) * ((1 + ε / 2) * (Real.sqrt n / Real.sqrt (2 * Real.pi))) *
            Real.sqrt (2 * Real.pi) =
          (M : ℝ) * ((k : ℝ) * (1 + ε / 2) * Real.sqrt n) := by
      field_simp [hsqrt2pi_pos.ne']
    have hM_lhs :
        ((1 - ε / 2) * ((k : ℝ) / ((k : ℝ) + 1)) *
            ((1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (k.factorial : ℝ) ^ (1 / (k : ℝ)))) *
            Real.sqrt (2 * Real.pi) / ((k : ℝ) * (1 + ε / 2) * Real.sqrt n) =
          ((1 - ε / 2) / (1 + ε / 2)) * firstMomentConst k *
            ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) := by
      rw [firstMomentConst_def, ← hsqrt_pi]
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk_real.ne', hk1_ne, h1pe2_pos.ne', hsqrtn_pos.ne']
    have hdiv_M :
        ((1 - ε / 2) / (1 + ε / 2)) * firstMomentConst k *
            ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) ≤ (M : ℝ) := by
      rw [← hM_lhs, div_le_iff₀ hden_pos, ← hM_rhs]
      exact hmul_comb
    have heps_ratio : 1 - ε ≤ (1 - ε / 2) / (1 + ε / 2) := by
      rw [le_div_iff₀ h1pe2_pos]
      nlinarith [sq_nonneg ε]
    have hscale :
        (1 - ε) * firstMomentConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) ≤
          ((1 - ε / 2) / (1 + ε / 2)) * firstMomentConst k *
            ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) := by
      have hnonneg :
          0 ≤ firstMomentConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) :=
        mul_nonneg (firstMomentConst_pos hk).le (by positivity)
      calc (1 - ε) * firstMomentConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n)
          = (1 - ε) * (firstMomentConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n)) := by
            ring
        _ ≤ ((1 - ε / 2) / (1 + ε / 2)) *
              (firstMomentConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n)) :=
            mul_le_mul_of_nonneg_right heps_ratio hnonneg
        _ = ((1 - ε / 2) / (1 + ε / 2)) * firstMomentConst k *
              ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) := by ring
    exact hscale.trans hdiv_M

/-- Minimal bound formulation of the first-moment lower bound: for fixed `k > 0` and `ε > 0`,
for all sufficiently large `n`,
$\mathrm{minDistinctSubsetSumBound}(n, k) \ge
(1 - \varepsilon) \cdot \mathrm{firstMomentConst}(k) \frac{2^{n/k}}{\sqrt{n}}$. -/
theorem first_moment_min_bound {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (1 - ε) * firstMomentConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) ≤
        (minDistinctSubsetSumBound n k : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := first_moment_bound hk hε
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨a, ha⟩ := minDistinctSubsetSumBound_spec n hk
  exact hN₀ n hn (minDistinctSubsetSumBound n k) a ha

end Papers.arxiv_2510_06032
