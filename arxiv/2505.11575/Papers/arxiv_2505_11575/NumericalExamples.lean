module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "On Some Series Involving the Central Binomial Coefficients", arXiv:2505.11575 (v1),
   https://arxiv.org/abs/2505.11575. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11575.MainSeries

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Numerical Central Binomial Series Evaluations

This module formalizes the eighteen numerical series evaluations with repeating sign patterns
$(-1)^{\lceil n / 2 \rceil}$ and $(-1)^{\lfloor n / 2 \rfloor}$ involving the central binomial
coefficients $\binom{2n}{n}$, the silver ratio $\delta = 1 + \sqrt{2}$, the golden ratio
$\alpha = (1 + \sqrt{5}) / 2$, and nested $\sqrt{17}$ radicals from Section 2 of Adegoke,
Frontczak, and Goy (`arXiv:2505.11575v1`), proved under standard Lean axioms.

The evaluations divide into three families of six series each:
1. Odd-denominator series with denominators $2^{2n}(2n + 1)$, $2^{3n}(2n + 1)$, and
   $2^{4n}(2n + 1)$, expressed in terms of $\mathrm{arccot}$, $\mathrm{arccoth}$, $\arctan$, and
   $\mathrm{artanh}$.
2. Unweighted central binomial series with denominators $2^{2n}$ (converging conditionally via
   ordered partial sums), $2^{3n}$, and $2^{4n}$.
3. Weighted central binomial series with factor $n$ and denominators $2^{2n}$ (diverging as
   ordinary partial sums while admitting exact left-hand Abel radial limits as $x \to 1^-$),
   $2^{3n}$, and $2^{4n}$.

## Main declarations

* Odd-denominator series: `hasSum_ceil_centralBinom_div_two_pow_two_mul_odd`,
  `tsum_ceil_centralBinom_div_two_pow_two_mul_odd`,
  `hasSum_floor_centralBinom_div_two_pow_two_mul_odd`,
  `tsum_floor_centralBinom_div_two_pow_two_mul_odd`,
  `hasSum_ceil_centralBinom_div_two_pow_three_mul_odd`,
  `tsum_ceil_centralBinom_div_two_pow_three_mul_odd`,
  `hasSum_floor_centralBinom_div_two_pow_three_mul_odd`,
  `tsum_floor_centralBinom_div_two_pow_three_mul_odd`,
  `hasSum_ceil_centralBinom_div_two_pow_four_mul_odd`,
  `tsum_ceil_centralBinom_div_two_pow_four_mul_odd`,
  `hasSum_floor_centralBinom_div_two_pow_four_mul_odd`,
  `tsum_floor_centralBinom_div_two_pow_four_mul_odd`.
* Unweighted series: `tendsto_sum_ceil_centralBinom_div_two_pow_two_mul`,
  `tendsto_sum_floor_centralBinom_div_two_pow_two_mul`,
  `not_summable_ceil_centralBinom_div_two_pow_two_mul`,
  `not_summable_floor_centralBinom_div_two_pow_two_mul`,
  `hasSum_ceil_centralBinom_div_two_pow_three_mul`, `tsum_ceil_centralBinom_div_two_pow_three_mul`,
  `hasSum_floor_centralBinom_div_two_pow_three_mul`,
  `tsum_floor_centralBinom_div_two_pow_three_mul`, `hasSum_ceil_centralBinom_div_two_pow_four_mul`,
  `tsum_ceil_centralBinom_div_two_pow_four_mul`, `hasSum_floor_centralBinom_div_two_pow_four_mul`,
  `tsum_floor_centralBinom_div_two_pow_four_mul`.
* Weighted series, endpoint divergence, and Abel radial limits:
  `not_tendsto_sum_Icc_ceil_mul_centralBinom_div_two_pow_two_mul`,
  `not_tendsto_sum_Icc_floor_mul_centralBinom_div_two_pow_two_mul`,
  `tendsto_abel_ceil_mul_centralBinom_div_two_pow_two_mul`,
  `tendsto_abel_ceil_mul_centralBinom_div_two_pow_two_mul_succ`,
  `tendsto_abel_floor_mul_centralBinom_div_two_pow_two_mul`,
  `tendsto_abel_floor_mul_centralBinom_div_two_pow_two_mul_succ`,
  `hasSum_ceil_mul_centralBinom_div_two_pow_three_mul`,
  `tsum_ceil_mul_centralBinom_div_two_pow_three_mul`,
  `hasSum_ceil_mul_centralBinom_div_two_pow_three_mul_succ`,
  `tsum_ceil_mul_centralBinom_div_two_pow_three_mul_succ`,
  `hasSum_floor_mul_centralBinom_div_two_pow_three_mul`,
  `tsum_floor_mul_centralBinom_div_two_pow_three_mul`,
  `hasSum_floor_mul_centralBinom_div_two_pow_three_mul_succ`,
  `tsum_floor_mul_centralBinom_div_two_pow_three_mul_succ`,
  `hasSum_ceil_mul_centralBinom_div_two_pow_four_mul`,
  `tsum_ceil_mul_centralBinom_div_two_pow_four_mul`,
  `hasSum_ceil_mul_centralBinom_div_two_pow_four_mul_succ`,
  `tsum_ceil_mul_centralBinom_div_two_pow_four_mul_succ`,
  `hasSum_floor_mul_centralBinom_div_two_pow_four_mul`,
  `tsum_floor_mul_centralBinom_div_two_pow_four_mul`,
  `hasSum_floor_mul_centralBinom_div_two_pow_four_mul_succ`,
  `tsum_floor_mul_centralBinom_div_two_pow_four_mul_succ`.

## Source correspondence

* Section 2, Example 6, p. 5 (`arXiv:2505.11575v1`):
  - First displayed block (six odd-denominator series):
    `hasSum_ceil_centralBinom_div_two_pow_two_mul_odd` through
    `tsum_floor_centralBinom_div_two_pow_four_mul_odd`.
  - Second displayed block (six unweighted series):
    `tendsto_sum_ceil_centralBinom_div_two_pow_two_mul` through
    `tsum_floor_centralBinom_div_two_pow_four_mul`.
  - Third displayed block (six weighted series):
    `not_tendsto_sum_Icc_ceil_mul_centralBinom_div_two_pow_two_mul` through
    `tsum_floor_mul_centralBinom_div_two_pow_four_mul_succ`.
-/

public section

noncomputable section

open Filter
open scoped Topology Real

namespace Papers.arxiv_2505_11575

/-! ### Private algebraic, radical, and summand-scaling helpers -/

private lemma eq_of_sq_eq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by rw [← Real.sqrt_sq ha, ← Real.sqrt_sq hb, h]
private lemma one_lt_silverRatio : 1 < silverRatio := by
  rw [silverRatio_def]; linarith [Real.sqrt_pos.mpr (zero_lt_two' ℝ)]
private lemma one_lt_sqrt_silverRatio : 1 < Real.sqrt silverRatio :=
  Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_silverRatio
private lemma two_mul_goldenRatio_eq : 2 * Real.goldenRatio = 1 + Real.sqrt 5 := by
  linarith [Real.goldenRatio_add_goldenConj, Real.goldenRatio_sub_goldenConj]
private lemma goldenRatio_cube_eq : Real.goldenRatio ^ 3 = 2 + Real.sqrt 5 := by
  calc Real.goldenRatio ^ 3
      = Real.goldenRatio * (Real.goldenRatio + 1) := by rw [← Real.goldenRatio_sq]; ring
    _ = 2 * Real.goldenRatio + 1 := by rw [mul_add, ← sq, Real.goldenRatio_sq]; ring
    _ = 2 + Real.sqrt 5 := by linarith [two_mul_goldenRatio_eq]
private lemma goldenRatio_fifth_eq : Real.goldenRatio ^ 5 = (11 + 5 * Real.sqrt 5) / 2 := by
  have hphi : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := by linarith [two_mul_goldenRatio_eq]
  calc Real.goldenRatio ^ 5
      = (2 + Real.sqrt 5) * (Real.goldenRatio + 1) := by
          rw [← goldenRatio_cube_eq, ← Real.goldenRatio_sq]; ring
    _ = (11 + 5 * Real.sqrt 5) / 2 := by
          rw [hphi]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
private lemma one_lt_sqrt_goldenRatio_cube : 1 < Real.sqrt (Real.goldenRatio ^ 3) :=
  Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (one_lt_pow₀ Real.one_lt_goldenRatio (by omega))
private lemma two_lt_sqrt_five : 2 < Real.sqrt 5 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
private lemma four_lt_sqrt_seventeen : 4 < Real.sqrt 17 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
private lemma sqrt_one_add_inv_four : Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) = Real.sqrt 5 / 2 := by
  refine eq_of_sq_eq_of_nonneg (Real.sqrt_nonneg _) (by positivity) ?_
  simp_rw [div_pow]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]; norm_num
private lemma sqrt_one_add_inv_sixteen : Real.sqrt (1 + (1 / 4 : ℝ) ^ 2) = Real.sqrt 17 / 4 := by
  refine eq_of_sq_eq_of_nonneg (Real.sqrt_nonneg _) (by positivity) ?_
  simp_rw [div_pow]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]; norm_num
private lemma odd_term_at_one (s : ℝ) (n : ℕ) :
    s * ((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * (1 : ℝ) ^ (2 * n + 1) =
      s * ((2 * n).choose n : ℝ) / (2 ^ (2 * n) * (2 * (n : ℝ) + 1)) := by
  rw [one_pow, mul_one, mul_comm (2 * (n : ℝ) + 1)]
private lemma odd_term_at_inv_sqrt_two (s : ℝ) (n : ℕ) :
    Real.sqrt 2 * (s * ((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) *
        (1 / Real.sqrt 2) ^ (2 * n + 1)) =
      s * ((2 * n).choose n : ℝ) / (2 ^ (3 * n) * (2 * (n : ℝ) + 1)) := by
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpow : (1 / Real.sqrt 2) ^ (2 * n + 1) = 1 / (2 ^ n * Real.sqrt 2) := by
    rw [one_div_pow, pow_add, pow_one, pow_mul, Real.sq_sqrt zero_le_two]
  have h2pow : (2 : ℝ) ^ (2 * n) * 2 ^ n = 2 ^ (3 * n) := by
    rw [← pow_add, show 2 * n + n = 3 * n by omega]
  rw [hpow, ← h2pow]; field_simp [hsq2_ne]
private lemma odd_term_at_half (s : ℝ) (n : ℕ) :
    2 * (s * ((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) *
        (1 / 2 : ℝ) ^ (2 * n + 1)) =
      s * ((2 * n).choose n : ℝ) / (2 ^ (4 * n) * (2 * (n : ℝ) + 1)) := by
  have hpow : (1 / 2 : ℝ) ^ (2 * n + 1) = 1 / (2 ^ (2 * n) * 2) := by
    rw [one_div_pow, pow_add, pow_one]
  have h2pow : (2 : ℝ) ^ (2 * n) * 2 ^ (2 * n) = 2 ^ (4 * n) := by
    rw [← pow_add, show 2 * n + 2 * n = 4 * n by omega]
  rw [hpow, ← h2pow]; field_simp
private lemma pow_term_at_half (a : ℝ) (n : ℕ) :
    a / 2 ^ (2 * n) * (1 / 2 : ℝ) ^ n = a / 2 ^ (3 * n) := by
  rw [one_div_pow, div_mul_div_comm, mul_one, ← pow_add, show 2 * n + n = 3 * n by omega]
private lemma pow_term_at_quarter (a : ℝ) (n : ℕ) :
    a / 2 ^ (2 * n) * (1 / 4 : ℝ) ^ n = a / 2 ^ (4 * n) := by
  rw [one_div_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, div_mul_div_comm, mul_one,
    ← pow_add, show 2 * n + 2 * n = 4 * n by omega]
private lemma odd_arg_at_one :
    (1 : ℝ) / Real.sqrt (1 + Real.sqrt (1 + (1 : ℝ) ^ 4)) = (Real.sqrt silverRatio)⁻¹ := by
  rw [show (1 : ℝ) + (1 : ℝ) ^ 4 = 2 by norm_num, ← silverRatio_def, one_div]
private lemma odd_arg_at_inv_sqrt_two :
    (1 / Real.sqrt 2) / Real.sqrt (1 + Real.sqrt (1 + (1 / Real.sqrt 2) ^ 4)) =
      (Real.sqrt (Real.goldenRatio ^ 3))⁻¹ := by
  have h4 : (1 / Real.sqrt 2) ^ 4 = (1 / 2 : ℝ) ^ 2 := by
    rw [one_div_pow, show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num
  rw [h4, sqrt_one_add_inv_four]
  have hg3_pos : 0 < Real.goldenRatio ^ 3 := pow_pos Real.goldenRatio_pos 3
  refine eq_of_sq_eq_of_nonneg (by positivity) (by positivity) ?_
  rw [div_pow, one_div_pow, Real.sq_sqrt zero_le_two,
    Real.sq_sqrt (by positivity : 0 ≤ 1 + Real.sqrt 5 / 2), inv_pow,
    Real.sq_sqrt hg3_pos.le, goldenRatio_cube_eq]
  have hne1 : (1 : ℝ) + Real.sqrt 5 / 2 ≠ 0 := by positivity
  have hne2 : (2 : ℝ) + Real.sqrt 5 ≠ 0 := by positivity
  field_simp [hne1, hne2]
private lemma odd_arg_at_half :
    (1 / 2 : ℝ) / Real.sqrt (1 + Real.sqrt (1 + (1 / 2 : ℝ) ^ 4)) =
      Real.sqrt (Real.sqrt 17 - 4) := by
  have h4 : (1 / 2 : ℝ) ^ 4 = (1 / 4 : ℝ) ^ 2 := by norm_num
  have hsub : 0 ≤ Real.sqrt 17 - 4 := sub_nonneg.mpr four_lt_sqrt_seventeen.le
  rw [h4, sqrt_one_add_inv_sixteen]
  refine eq_of_sq_eq_of_nonneg (by positivity) (Real.sqrt_nonneg _) ?_
  rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + Real.sqrt 17 / 4), Real.sq_sqrt hsub]
  have hne : (1 : ℝ) + Real.sqrt 17 / 4 ≠ 0 := by positivity
  field_simp [hne]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]
private lemma hasSum_nat_succ_of_zero_term {f : ℕ → ℝ} {S : ℝ} (hf0 : f 0 = 0)
    (h : HasSum f S) : HasSum (fun n : ℕ ↦ f (n + 1)) S := by
  refine (hasSum_nat_add_iff (f := f) 1).mpr ?_; rwa [Finset.sum_range_one, hf0, add_zero]

/-! ### First block: odd-denominator central binomial series -/

/-- Ceiling-signed odd-denominator central binomial series with $2^{2n}(2n + 1)$ in `HasSum`
form. -/
theorem hasSum_ceil_centralBinom_div_two_pow_two_mul_odd :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
          (2 ^ (2 * n) * (2 * (n : ℝ) + 1)))
      (Real.sqrt 2 * arccot (Real.sqrt silverRatio)) := by
  have h := hasSum_ceil_centralBinom_div_odd (x := 1) (by norm_num)
  rw [odd_arg_at_one, ← arccot_eq_arctan_inv (Real.sqrt_pos.mpr silverRatio_pos)] at h
  exact h.congr_fun fun n ↦ (odd_term_at_one _ n).symm

/-- `tsum` evaluation of $\sum_{n=0}^\infty \frac{(-1)^{\lceil n/2 \rceil}\binom{2n}{n}}
{2^{2n}(2n + 1)} = \sqrt{2}\,\mathrm{arccot}(\sqrt{\delta})$. -/
theorem tsum_ceil_centralBinom_div_two_pow_two_mul_odd :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (2 ^ (2 * n) * (2 * (n : ℝ) + 1))) =
      Real.sqrt 2 * arccot (Real.sqrt silverRatio) :=
  hasSum_ceil_centralBinom_div_two_pow_two_mul_odd.tsum_eq

/-- Floor-signed odd-denominator central binomial series with $2^{2n}(2n + 1)$ in `HasSum` form. -/
theorem hasSum_floor_centralBinom_div_two_pow_two_mul_odd :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
          (2 ^ (2 * n) * (2 * (n : ℝ) + 1)))
      (Real.sqrt 2 * arccoth (Real.sqrt silverRatio)) := by
  have h := hasSum_floor_centralBinom_div_odd (x := 1) (by norm_num)
  have habs : 1 < |Real.sqrt silverRatio| := by
    rw [abs_of_pos (Real.sqrt_pos.mpr silverRatio_pos)]
    exact one_lt_sqrt_silverRatio
  rw [odd_arg_at_one, ← arccoth_eq_artanh_inv habs] at h
  exact h.congr_fun fun n ↦ (odd_term_at_one _ n).symm

/-- `tsum` evaluation of $\sum_{n=0}^\infty \frac{(-1)^{\lfloor n/2 \rfloor}\binom{2n}{n}}
{2^{2n}(2n + 1)} = \sqrt{2}\,\mathrm{arccoth}(\sqrt{\delta})$. -/
theorem tsum_floor_centralBinom_div_two_pow_two_mul_odd :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (2 ^ (2 * n) * (2 * (n : ℝ) + 1))) =
      Real.sqrt 2 * arccoth (Real.sqrt silverRatio) :=
  hasSum_floor_centralBinom_div_two_pow_two_mul_odd.tsum_eq

private lemma abs_inv_sqrt_two_le_one : |(1 : ℝ) / Real.sqrt 2| ≤ 1 := by
  have hgt : 1 < Real.sqrt 2 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt zero_le_one one_lt_two
  rw [abs_of_pos (by positivity), div_le_one (by positivity)]
  exact hgt.le

/-- Ceiling-signed odd-denominator central binomial series with $2^{3n}(2n + 1)$ in `HasSum`
form. -/
theorem hasSum_ceil_centralBinom_div_two_pow_three_mul_odd :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
          (2 ^ (3 * n) * (2 * (n : ℝ) + 1)))
      (2 * arccot (Real.sqrt (Real.goldenRatio ^ 3))) := by
  have h := (hasSum_ceil_centralBinom_div_odd abs_inv_sqrt_two_le_one).mul_left (Real.sqrt 2)
  have hpos : 0 < Real.sqrt (Real.goldenRatio ^ 3) :=
    Real.sqrt_pos.mpr (pow_pos Real.goldenRatio_pos 3)
  rw [odd_arg_at_inv_sqrt_two, ← arccot_eq_arctan_inv hpos, ← mul_assoc,
    Real.mul_self_sqrt zero_le_two] at h
  exact h.congr_fun fun n ↦ (odd_term_at_inv_sqrt_two _ n).symm

/-- `tsum` evaluation of $\sum_{n=0}^\infty \frac{(-1)^{\lceil n/2 \rceil}\binom{2n}{n}}
{2^{3n}(2n + 1)} = 2\,\mathrm{arccot}(\sqrt{\alpha^3})$. -/
theorem tsum_ceil_centralBinom_div_two_pow_three_mul_odd :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (2 ^ (3 * n) * (2 * (n : ℝ) + 1))) =
      2 * arccot (Real.sqrt (Real.goldenRatio ^ 3)) :=
  hasSum_ceil_centralBinom_div_two_pow_three_mul_odd.tsum_eq

/-- Floor-signed odd-denominator central binomial series with $2^{3n}(2n + 1)$ in `HasSum` form. -/
theorem hasSum_floor_centralBinom_div_two_pow_three_mul_odd :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
          (2 ^ (3 * n) * (2 * (n : ℝ) + 1)))
      (2 * arccoth (Real.sqrt (Real.goldenRatio ^ 3))) := by
  have h := (hasSum_floor_centralBinom_div_odd abs_inv_sqrt_two_le_one).mul_left (Real.sqrt 2)
  have habs : 1 < |Real.sqrt (Real.goldenRatio ^ 3)| := by
    rw [abs_of_pos (Real.sqrt_pos.mpr (pow_pos Real.goldenRatio_pos 3))]
    exact one_lt_sqrt_goldenRatio_cube
  rw [odd_arg_at_inv_sqrt_two, ← arccoth_eq_artanh_inv habs, ← mul_assoc,
    Real.mul_self_sqrt zero_le_two] at h
  exact h.congr_fun fun n ↦ (odd_term_at_inv_sqrt_two _ n).symm

/-- `tsum` evaluation of $\sum_{n=0}^\infty \frac{(-1)^{\lfloor n/2 \rfloor}\binom{2n}{n}}
{2^{3n}(2n + 1)} = 2\,\mathrm{arccoth}(\sqrt{\alpha^3})$. -/
theorem tsum_floor_centralBinom_div_two_pow_three_mul_odd :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (2 ^ (3 * n) * (2 * (n : ℝ) + 1))) =
      2 * arccoth (Real.sqrt (Real.goldenRatio ^ 3)) :=
  hasSum_floor_centralBinom_div_two_pow_three_mul_odd.tsum_eq

/-- Ceiling-signed odd-denominator central binomial series with $2^{4n}(2n + 1)$ in `HasSum`
form. -/
theorem hasSum_ceil_centralBinom_div_two_pow_four_mul_odd :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
          (2 ^ (4 * n) * (2 * (n : ℝ) + 1)))
      (2 * Real.sqrt 2 * Real.arctan (Real.sqrt (Real.sqrt 17 - 4))) := by
  have h := (hasSum_ceil_centralBinom_div_odd (x := 1 / 2) (by norm_num)).mul_left 2
  rw [odd_arg_at_half, ← mul_assoc] at h
  exact h.congr_fun fun n ↦ (odd_term_at_half _ n).symm

/-- `tsum` evaluation of $\sum_{n=0}^\infty \frac{(-1)^{\lceil n/2 \rceil}\binom{2n}{n}}
{2^{4n}(2n + 1)} = 2\sqrt{2}\arctan\sqrt{\sqrt{17} - 4}$. -/
theorem tsum_ceil_centralBinom_div_two_pow_four_mul_odd :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (2 ^ (4 * n) * (2 * (n : ℝ) + 1))) =
      2 * Real.sqrt 2 * Real.arctan (Real.sqrt (Real.sqrt 17 - 4)) :=
  hasSum_ceil_centralBinom_div_two_pow_four_mul_odd.tsum_eq

/-- Floor-signed odd-denominator central binomial series with $2^{4n}(2n + 1)$ in `HasSum` form. -/
theorem hasSum_floor_centralBinom_div_two_pow_four_mul_odd :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
          (2 ^ (4 * n) * (2 * (n : ℝ) + 1)))
      (2 * Real.sqrt 2 * Real.artanh (Real.sqrt (Real.sqrt 17 - 4))) := by
  have h := (hasSum_floor_centralBinom_div_odd (x := 1 / 2) (by norm_num)).mul_left 2
  rw [odd_arg_at_half, ← mul_assoc] at h
  exact h.congr_fun fun n ↦ (odd_term_at_half _ n).symm

/-- `tsum` evaluation of $\sum_{n=0}^\infty \frac{(-1)^{\lfloor n/2 \rfloor}\binom{2n}{n}}
{2^{4n}(2n + 1)} = 2\sqrt{2}\,\mathrm{artanh}\sqrt{\sqrt{17} - 4}$. -/
theorem tsum_floor_centralBinom_div_two_pow_four_mul_odd :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (2 ^ (4 * n) * (2 * (n : ℝ) + 1))) =
      2 * Real.sqrt 2 * Real.artanh (Real.sqrt (Real.sqrt 17 - 4)) :=
  hasSum_floor_centralBinom_div_two_pow_four_mul_odd.tsum_eq

/-! ### Second block: unweighted central binomial series -/

private lemma unweighted_ceil_rhs_at_one :
    Real.sqrt ((Real.sqrt (1 + (1 : ℝ) ^ 2) - 1) / (1 + (1 : ℝ) ^ 2)) =
      1 / Real.sqrt (2 * silverRatio) := by
  have hs_pos : 0 < silverRatio := silverRatio_pos
  rw [show (1 : ℝ) + (1 : ℝ) ^ 2 = 2 by norm_num, ← inv_silverRatio,
    show silverRatio⁻¹ / 2 = 1 / (2 * silverRatio) by field_simp [hs_pos.ne'],
    Real.sqrt_div zero_le_one, Real.sqrt_one]

private lemma unweighted_floor_rhs_at_one :
    Real.sqrt ((Real.sqrt (1 + (1 : ℝ) ^ 2) + 1) / (1 + (1 : ℝ) ^ 2)) =
      Real.sqrt (2 * silverRatio) / 2 := by
  have hs_pos : 0 < silverRatio := silverRatio_pos
  rw [show (1 : ℝ) + (1 : ℝ) ^ 2 = 2 by norm_num, add_comm, ← silverRatio_def,
    show silverRatio / 2 = (2 * silverRatio) / 2 ^ 2 by ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq zero_le_two]

private lemma not_summable_signed_centralBinom_div_two_pow_two_mul {s : ℕ → ℝ}
    (hs : ∀ n : ℕ, |s n| = 1) :
    ¬ Summable (fun n : ℕ ↦ s n * ((2 * n).choose n : ℝ) / 2 ^ (2 * n)) := fun h ↦ by
  refine Real.not_summable_centralBinomHalf (h.abs.congr fun n ↦ ?_)
  rw [abs_div, abs_mul, hs n, one_mul, Nat.abs_cast, abs_of_pos (by positivity),
    Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, pow_mul,
    show (2 : ℝ) ^ 2 = 4 by norm_num]

/-- Conditional ordered partial-sum convergence of
$\sum_{n=0}^{N-1} \frac{(-1)^{\lceil n/2 \rceil}\binom{2n}{n}}{2^{2n}}$ to $1 / \sqrt{2\delta}$. -/
theorem tendsto_sum_ceil_centralBinom_div_two_pow_two_mul :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n))
      atTop (𝓝 (1 / Real.sqrt (2 * silverRatio))) := by
  have h := tendsto_sum_ceil_centralBinom (x := 1) (by norm_num)
  rw [unweighted_ceil_rhs_at_one] at h
  simpa only [one_pow, mul_one] using h

/-- Conditional ordered partial-sum convergence of
$\sum_{n=0}^{N-1} \frac{(-1)^{\lfloor n/2 \rfloor}\binom{2n}{n}}{2^{2n}}$ to $\sqrt{2\delta}/2$. -/
theorem tendsto_sum_floor_centralBinom_div_two_pow_two_mul :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n))
      atTop (𝓝 (Real.sqrt (2 * silverRatio) / 2)) := by
  have h := tendsto_sum_floor_centralBinom (x := 1) (by norm_num)
  rw [unweighted_floor_rhs_at_one] at h
  simpa only [one_pow, mul_one] using h

/-- The ceiling-signed unweighted central binomial series with denominator $2^{2n}$ is not
absolutely summable in $\mathbb{R}$. -/
theorem not_summable_ceil_centralBinom_div_two_pow_two_mul :
    ¬ Summable (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n)) :=
  not_summable_signed_centralBinom_div_two_pow_two_mul fun n ↦ by
    rw [neg_one_zpow_ceil_half, abs_pow, abs_neg, abs_one, one_pow]

/-- The floor-signed unweighted central binomial series with denominator $2^{2n}$ is not
absolutely summable in $\mathbb{R}$. -/
theorem not_summable_floor_centralBinom_div_two_pow_two_mul :
    ¬ Summable (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n)) :=
  not_summable_signed_centralBinom_div_two_pow_two_mul fun n ↦ by
    rw [neg_one_zpow_floor_half, abs_pow, abs_neg, abs_one, one_pow]

private lemma unweighted_ceil_rhs_at_half :
    Real.sqrt ((Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) - 1 / 2) / (1 + (1 / 2 : ℝ) ^ 2)) =
      2 / Real.sqrt (5 * Real.goldenRatio) := by
  have hg_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsub : 0 ≤ Real.sqrt 5 / 2 - 1 / 2 := by linarith [two_lt_sqrt_five]
  rw [sqrt_one_add_inv_four]
  refine eq_of_sq_eq_of_nonneg (Real.sqrt_nonneg _) (by positivity) ?_
  simp_rw [div_pow]
  rw [Real.sq_sqrt (div_nonneg hsub (by positivity)), Real.sq_sqrt (by positivity)]
  field_simp [hg_pos.ne']
  nlinarith [two_mul_goldenRatio_eq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma unweighted_floor_rhs_at_half :
    Real.sqrt ((Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) + 1 / 2) / (1 + (1 / 2 : ℝ) ^ 2)) =
      2 * Real.sqrt (5 * Real.goldenRatio) / 5 := by
  have hphi : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := by linarith [two_mul_goldenRatio_eq]
  rw [sqrt_one_add_inv_four]
  refine eq_of_sq_eq_of_nonneg (Real.sqrt_nonneg _) (by positivity) ?_
  simp_rw [div_pow, mul_pow]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hphi]
  ring

/-- Ceiling-signed unweighted central binomial series with denominator $2^{3n}$ in `HasSum`
form. -/
theorem hasSum_ceil_centralBinom_div_two_pow_three_mul :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (3 * n))
      (2 / Real.sqrt (5 * Real.goldenRatio)) := by
  have h := hasSum_ceil_centralBinom (x := 1 / 2) (by norm_num)
  rw [unweighted_ceil_rhs_at_half] at h
  exact h.congr_fun fun n ↦ (pow_term_at_half _ n).symm

/-- `tsum` evaluation of $\sum_{n=0}^\infty \frac{(-1)^{\lceil n/2 \rceil}\binom{2n}{n}}{2^{3n}}
= \frac{2}{\sqrt{5\alpha}}$. -/
theorem tsum_ceil_centralBinom_div_two_pow_three_mul :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (3 * n)) =
      2 / Real.sqrt (5 * Real.goldenRatio) :=
  hasSum_ceil_centralBinom_div_two_pow_three_mul.tsum_eq

/-- Floor-signed unweighted central binomial series with denominator $2^{3n}$ in `HasSum` form. -/
theorem hasSum_floor_centralBinom_div_two_pow_three_mul :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (3 * n))
      (2 * Real.sqrt (5 * Real.goldenRatio) / 5) := by
  have h := hasSum_floor_centralBinom (x := 1 / 2) (by norm_num)
  rw [unweighted_floor_rhs_at_half] at h
  exact h.congr_fun fun n ↦ (pow_term_at_half _ n).symm

/-- `tsum` evaluation of $\sum_{n=0}^\infty \frac{(-1)^{\lfloor n/2 \rfloor}\binom{2n}{n}}{2^{3n}}
= \frac{2\sqrt{5\alpha}}{5}$. -/
theorem tsum_floor_centralBinom_div_two_pow_three_mul :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (3 * n)) =
      2 * Real.sqrt (5 * Real.goldenRatio) / 5 :=
  hasSum_floor_centralBinom_div_two_pow_three_mul.tsum_eq

private lemma unweighted_ceil_rhs_at_quarter :
    Real.sqrt ((Real.sqrt (1 + (1 / 4 : ℝ) ^ 2) - 1 / 4) / (1 + (1 / 4 : ℝ) ^ 2)) =
      2 * Real.sqrt (Real.sqrt 17 - 1) / Real.sqrt 17 := by
  have hsub : 0 ≤ Real.sqrt 17 - 1 := by linarith [four_lt_sqrt_seventeen]
  rw [sqrt_one_add_inv_sixteen]
  refine eq_of_sq_eq_of_nonneg (Real.sqrt_nonneg _) (by positivity) ?_
  simp_rw [div_pow, mul_pow]
  rw [Real.sq_sqrt (div_nonneg (by linarith [four_lt_sqrt_seventeen]) (by positivity)),
    Real.sq_sqrt hsub, Real.sq_sqrt (by norm_num)]
  ring

private lemma unweighted_floor_rhs_at_quarter :
    Real.sqrt ((Real.sqrt (1 + (1 / 4 : ℝ) ^ 2) + 1 / 4) / (1 + (1 / 4 : ℝ) ^ 2)) =
      2 * Real.sqrt (Real.sqrt 17 + 1) / Real.sqrt 17 := by
  rw [sqrt_one_add_inv_sixteen]
  refine eq_of_sq_eq_of_nonneg (Real.sqrt_nonneg _) (by positivity) ?_
  simp_rw [div_pow, mul_pow]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity : 0 ≤ Real.sqrt 17 + 1),
    Real.sq_sqrt (by norm_num)]
  ring

/-- Ceiling-signed unweighted central binomial series with denominator $2^{4n}$ in `HasSum`
form. -/
theorem hasSum_ceil_centralBinom_div_two_pow_four_mul :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (4 * n))
      (2 * Real.sqrt (Real.sqrt 17 - 1) / Real.sqrt 17) := by
  have h := hasSum_ceil_centralBinom (x := 1 / 4) (by norm_num)
  rw [unweighted_ceil_rhs_at_quarter] at h
  exact h.congr_fun fun n ↦ (pow_term_at_quarter _ n).symm

/-- `tsum` evaluation of $\sum_{n=0}^\infty \frac{(-1)^{\lceil n/2 \rceil}\binom{2n}{n}}{2^{4n}}
= \frac{2\sqrt{\sqrt{17} - 1}}{\sqrt{17}}$. -/
theorem tsum_ceil_centralBinom_div_two_pow_four_mul :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (4 * n)) =
      2 * Real.sqrt (Real.sqrt 17 - 1) / Real.sqrt 17 :=
  hasSum_ceil_centralBinom_div_two_pow_four_mul.tsum_eq

/-- Floor-signed unweighted central binomial series with denominator $2^{4n}$ in `HasSum` form. -/
theorem hasSum_floor_centralBinom_div_two_pow_four_mul :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (4 * n))
      (2 * Real.sqrt (Real.sqrt 17 + 1) / Real.sqrt 17) := by
  have h := hasSum_floor_centralBinom (x := 1 / 4) (by norm_num)
  rw [unweighted_floor_rhs_at_quarter] at h
  exact h.congr_fun fun n ↦ (pow_term_at_quarter _ n).symm

/-- `tsum` evaluation of $\sum_{n=0}^\infty \frac{(-1)^{\lfloor n/2 \rfloor}\binom{2n}{n}}{2^{4n}}
= \frac{2\sqrt{\sqrt{17} + 1}}{\sqrt{17}}$. -/
theorem tsum_floor_centralBinom_div_two_pow_four_mul :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (4 * n)) =
      2 * Real.sqrt (Real.sqrt 17 + 1) / Real.sqrt 17 :=
  hasSum_floor_centralBinom_div_two_pow_four_mul.tsum_eq

/-! ### Third block: weighted central binomial series, endpoint divergence, and Abel limits -/

/-- Partial sums $\sum_{n=1}^N \frac{(-1)^{\lceil n/2 \rceil} n \binom{2n}{n}}{2^{2n}}$ diverge
for every candidate limit $L \in \mathbb{R}$. -/
theorem not_tendsto_sum_Icc_ceil_mul_centralBinom_div_two_pow_two_mul (L : ℝ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n))
      atTop (𝓝 L) := fun h ↦
  not_tendsto_sum_Icc_ceil_mul_centralBinom_of_abs_eq_one (x := 1) (by norm_num) L <|
    h.congr fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Partial sums $\sum_{n=1}^N \frac{(-1)^{\lfloor n/2 \rfloor} n \binom{2n}{n}}{2^{2n}}$ diverge
for every candidate limit $L \in \mathbb{R}$. -/
theorem not_tendsto_sum_Icc_floor_mul_centralBinom_div_two_pow_two_mul (L : ℝ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n))
      atTop (𝓝 L) := fun h ↦
  not_tendsto_sum_Icc_floor_mul_centralBinom_of_abs_eq_one (x := 1) (by norm_num) L <|
    h.congr fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma weighted_ceil_rhs_at_one :
    -((1 : ℝ) / 2) * (Real.sqrt (1 + (1 : ℝ) ^ 2) + 2 * 1) *
        Real.sqrt ((Real.sqrt (1 + (1 : ℝ) ^ 2) - 1) / (1 + (1 : ℝ) ^ 2) ^ 3) =
      -Real.sqrt silverRatio / 4 := by
  have hs_pos : 0 < silverRatio := silverRatio_pos
  have hsub_pos : 0 < Real.sqrt 2 - 1 := by rw [← inv_silverRatio]; positivity
  rw [show (1 : ℝ) + (1 : ℝ) ^ 2 = 2 by norm_num]
  suffices hpos : (1 / 2 : ℝ) * (Real.sqrt 2 + 2) * Real.sqrt ((Real.sqrt 2 - 1) / 2 ^ 3) =
      Real.sqrt silverRatio / 4 by linear_combination -hpos
  refine eq_of_sq_eq_of_nonneg (by positivity) (by positivity) ?_
  simp_rw [div_pow, mul_pow]
  rw [Real.sq_sqrt (div_nonneg hsub_pos.le (by norm_num)), Real.sq_sqrt hs_pos.le, silverRatio_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [show (Real.sqrt 2 + 2) ^ 2 = 6 + 4 * Real.sqrt 2 by nlinarith [h2]]; nlinarith [h2]
private lemma weighted_floor_rhs_at_one :
    ((1 : ℝ) / 2) * (Real.sqrt (1 + (1 : ℝ) ^ 2) - 2 * 1) *
        Real.sqrt ((Real.sqrt (1 + (1 : ℝ) ^ 2) + 1) / (1 + (1 : ℝ) ^ 2) ^ 3) =
      -1 / (4 * Real.sqrt silverRatio) := by
  have hs_pos : 0 < silverRatio := silverRatio_pos
  have h2_gt : Real.sqrt 2 < 2 := by
    calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
      _ = 2 := Real.sqrt_sq zero_le_two
  rw [show (1 : ℝ) + (1 : ℝ) ^ 2 = 2 by norm_num]
  suffices hpos : (1 / 2 : ℝ) * (2 - Real.sqrt 2) * Real.sqrt ((Real.sqrt 2 + 1) / 2 ^ 3) =
      1 / (4 * Real.sqrt silverRatio) by linear_combination -hpos
  refine eq_of_sq_eq_of_nonneg (by positivity) (by positivity) ?_
  simp_rw [div_pow, mul_pow]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hs_pos.le]
  field_simp [hs_pos.ne']; rw [silverRatio_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [show (2 - Real.sqrt 2) ^ 2 = 6 - 4 * Real.sqrt 2 by nlinarith [h2]]; nlinarith [h2]
private lemma continuous_weighted_ceil_rhs :
    Continuous (fun x : ℝ ↦ -(x / 2) * (Real.sqrt (1 + x ^ 2) + 2 * x) *
      Real.sqrt ((Real.sqrt (1 + x ^ 2) - x) / (1 + x ^ 2) ^ 3)) := by
  refine (((continuous_id.div_const 2).neg.mul
    ((Continuous.sqrt (by fun_prop)).add (continuous_const.mul continuous_id))).mul ?_)
  exact Continuous.sqrt (((Continuous.sqrt (by fun_prop)).sub continuous_id).div
    (by fun_prop) (fun _ ↦ by positivity))
private lemma continuous_weighted_floor_rhs :
    Continuous (fun x : ℝ ↦ (x / 2) * (Real.sqrt (1 + x ^ 2) - 2 * x) *
      Real.sqrt ((Real.sqrt (1 + x ^ 2) + x) / (1 + x ^ 2) ^ 3)) := by
  refine (((continuous_id.div_const 2).mul
    ((Continuous.sqrt (by fun_prop)).sub (continuous_const.mul continuous_id))).mul ?_)
  exact Continuous.sqrt (((Continuous.sqrt (by fun_prop)).add continuous_id).div
    (by fun_prop) (fun _ ↦ by positivity))

/-- Left-hand Abel radial limit
$\lim_{x \to 1^-} \sum_{n=0}^\infty \frac{(-1)^{\lceil n/2 \rceil} n \binom{2n}{n}}{2^{2n}} x^n =
-\frac{\sqrt{\delta}}{4}$. -/
theorem tendsto_abel_ceil_mul_centralBinom_div_two_pow_two_mul :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ,
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * x ^ n)
      (𝓝[<] (1 : ℝ)) (𝓝 (-Real.sqrt silverRatio / 4)) := by
  have hcont :=
    (continuous_weighted_ceil_rhs.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  rw [weighted_ceil_rhs_at_one] at hcont; refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with x hx
  rw [← tsum_ceil_mul_centralBinom (abs_lt.mpr hx)]; exact tsum_congr fun _ ↦ by ring

/-- Left-hand Abel radial limit
$\lim_{x \to 1^-} \sum_{n=1}^\infty \frac{(-1)^{\lceil n/2 \rceil} n \binom{2n}{n}}{2^{2n}} x^n =
-\frac{\sqrt{\delta}}{4}$ indexed from $n = 1$. -/
theorem tendsto_abel_ceil_mul_centralBinom_div_two_pow_two_mul_succ :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ,
        (-1 : ℝ) ^ (⌈((n + 1 : ℕ) : ℝ) / 2⌉ : ℤ) * (n + 1 : ℝ) *
          ((2 * (n + 1)).choose (n + 1) : ℝ) / 2 ^ (2 * (n + 1)) * x ^ (n + 1))
      (𝓝[<] (1 : ℝ)) (𝓝 (-Real.sqrt silverRatio / 4)) := by
  have hcont :=
    (continuous_weighted_ceil_rhs.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  rw [weighted_ceil_rhs_at_one] at hcont; refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with x hx
  rw [← tsum_ceil_mul_centralBinom_succ (abs_lt.mpr hx)]; exact tsum_congr fun _ ↦ by ring

/-- Left-hand Abel radial limit
$\lim_{x \to 1^-} \sum_{n=0}^\infty \frac{(-1)^{\lfloor n/2 \rfloor} n \binom{2n}{n}}{2^{2n}} x^n =
-\frac{1}{4\sqrt{\delta}}$. -/
theorem tendsto_abel_floor_mul_centralBinom_div_two_pow_two_mul :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ,
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * x ^ n)
      (𝓝[<] (1 : ℝ)) (𝓝 (-1 / (4 * Real.sqrt silverRatio))) := by
  have hcont :=
    (continuous_weighted_floor_rhs.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  rw [weighted_floor_rhs_at_one] at hcont; refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with x hx
  rw [← tsum_floor_mul_centralBinom (abs_lt.mpr hx)]; exact tsum_congr fun _ ↦ by ring

/-- Left-hand Abel radial limit
$\lim_{x \to 1^-} \sum_{n=1}^\infty \frac{(-1)^{\lfloor n/2 \rfloor} n \binom{2n}{n}}{2^{2n}} x^n =
-\frac{1}{4\sqrt{\delta}}$ indexed from $n = 1$. -/
theorem tendsto_abel_floor_mul_centralBinom_div_two_pow_two_mul_succ :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ,
        (-1 : ℝ) ^ (⌊((n + 1 : ℕ) : ℝ) / 2⌋ : ℤ) * (n + 1 : ℝ) *
          ((2 * (n + 1)).choose (n + 1) : ℝ) / 2 ^ (2 * (n + 1)) * x ^ (n + 1))
      (𝓝[<] (1 : ℝ)) (𝓝 (-1 / (4 * Real.sqrt silverRatio))) := by
  have hcont :=
    (continuous_weighted_floor_rhs.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  rw [weighted_floor_rhs_at_one] at hcont; refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with x hx
  rw [← tsum_floor_mul_centralBinom_succ (abs_lt.mpr hx)]; exact tsum_congr fun _ ↦ by ring

private lemma weighted_ceil_rhs_at_half :
    -((1 / 2 : ℝ) / 2) * (Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) + 2 * (1 / 2 : ℝ)) *
        Real.sqrt ((Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) - 1 / 2) / (1 + (1 / 2 : ℝ) ^ 2) ^ 3) =
      -Real.sqrt (5 * Real.goldenRatio ^ 5) / 25 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsub : 0 ≤ Real.sqrt 5 / 2 - 1 / 2 := by linarith [two_lt_sqrt_five]
  rw [sqrt_one_add_inv_four, goldenRatio_fifth_eq,
    show (1 : ℝ) + (1 / 2 : ℝ) ^ 2 = 5 / 4 by norm_num]
  suffices hpos : ((1 / 2 : ℝ) / 2) * (Real.sqrt 5 / 2 + 2 * (1 / 2 : ℝ)) *
        Real.sqrt ((Real.sqrt 5 / 2 - 1 / 2) / (5 / 4 : ℝ) ^ 3) =
      Real.sqrt (5 * ((11 + 5 * Real.sqrt 5) / 2)) / 25 by linear_combination -hpos
  refine eq_of_sq_eq_of_nonneg (by positivity) (by positivity) ?_
  have hsq : (Real.sqrt 5 / 2 + 2 * (1 / 2 : ℝ)) ^ 2 = (9 + 4 * Real.sqrt 5) / 4 := by
    nlinarith [h5]
  simp_rw [mul_pow, div_pow]
  rw [Real.sq_sqrt (div_nonneg hsub (by positivity)), Real.sq_sqrt (by positivity), hsq]
  nlinarith [h5]
private lemma weighted_floor_rhs_at_half :
    ((1 / 2 : ℝ) / 2) * (Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) - 2 * (1 / 2 : ℝ)) *
        Real.sqrt ((Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) + 1 / 2) / (1 + (1 / 2 : ℝ) ^ 2) ^ 3) =
      1 / (5 * Real.sqrt (5 * Real.goldenRatio ^ 5)) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsub : 0 ≤ Real.sqrt 5 / 2 - 2 * (1 / 2 : ℝ) := by linarith [two_lt_sqrt_five]
  rw [sqrt_one_add_inv_four, goldenRatio_fifth_eq,
    show (1 : ℝ) + (1 / 2 : ℝ) ^ 2 = 5 / 4 by norm_num]
  refine eq_of_sq_eq_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsub) (Real.sqrt_nonneg _))
    (by positivity) ?_
  have hsq : (Real.sqrt 5 / 2 - 2 * (1 / 2 : ℝ)) ^ 2 = (9 - 4 * Real.sqrt 5) / 4 := by
    nlinarith [h5]
  have hne : (11 : ℝ) + 5 * Real.sqrt 5 ≠ 0 := by positivity
  simp_rw [div_pow, mul_pow, div_pow]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hsq]
  have hprod : ((1 : ℝ) ^ 2 / 2 ^ 2 / 2 ^ 2 * ((9 - 4 * Real.sqrt 5) / 4) *
      ((Real.sqrt 5 / 2 + 1 / 2) / (5 ^ 3 / 4 ^ 3))) = (5 * Real.sqrt 5 - 11) / 250 := by
    nlinarith [h5]
  rw [hprod]; field_simp [hne]; nlinarith [h5]

/-- Ceiling-signed weighted central binomial series with denominator $2^{3n}$ in `HasSum` form. -/
theorem hasSum_ceil_mul_centralBinom_div_two_pow_three_mul :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) / 2 ^ (3 * n))
      (-Real.sqrt (5 * Real.goldenRatio ^ 5) / 25) := by
  have h := hasSum_ceil_mul_centralBinom (x := 1 / 2) (by norm_num)
  rw [weighted_ceil_rhs_at_half] at h
  exact h.congr_fun fun n ↦ by rw [pow_term_at_half]; ring

/-- `tsum` evaluation of $\sum_{n=0}^\infty \frac{(-1)^{\lceil n/2 \rceil} n \binom{2n}{n}}
{2^{3n}} = -\frac{\sqrt{5\alpha^5}}{25}$. -/
theorem tsum_ceil_mul_centralBinom_div_two_pow_three_mul :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) / 2 ^ (3 * n)) =
      -Real.sqrt (5 * Real.goldenRatio ^ 5) / 25 :=
  hasSum_ceil_mul_centralBinom_div_two_pow_three_mul.tsum_eq

/-- Ceiling-signed weighted central binomial series with denominator $2^{3n}$ indexed from
$n = 1$ in `HasSum` form. -/
theorem hasSum_ceil_mul_centralBinom_div_two_pow_three_mul_succ :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌈((n + 1 : ℕ) : ℝ) / 2⌉ : ℤ) * (n + 1 : ℝ) *
          ((2 * (n + 1)).choose (n + 1) : ℝ) / 2 ^ (3 * (n + 1)))
      (-Real.sqrt (5 * Real.goldenRatio ^ 5) / 25) :=
  (hasSum_nat_succ_of_zero_term (by simp)
    hasSum_ceil_mul_centralBinom_div_two_pow_three_mul).congr_fun fun _ ↦ by push_cast; rfl

/-- `tsum` evaluation of $\sum_{n=1}^\infty \frac{(-1)^{\lceil n/2 \rceil} n \binom{2n}{n}}
{2^{3n}} = -\frac{\sqrt{5\alpha^5}}{25}$ indexed from $n = 1$. -/
theorem tsum_ceil_mul_centralBinom_div_two_pow_three_mul_succ :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈((n + 1 : ℕ) : ℝ) / 2⌉ : ℤ) * (n + 1 : ℝ) *
        ((2 * (n + 1)).choose (n + 1) : ℝ) / 2 ^ (3 * (n + 1))) =
      -Real.sqrt (5 * Real.goldenRatio ^ 5) / 25 :=
  hasSum_ceil_mul_centralBinom_div_two_pow_three_mul_succ.tsum_eq

/-- Floor-signed weighted central binomial series with denominator $2^{3n}$ in `HasSum` form. -/
theorem hasSum_floor_mul_centralBinom_div_two_pow_three_mul :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) / 2 ^ (3 * n))
      (1 / (5 * Real.sqrt (5 * Real.goldenRatio ^ 5))) := by
  have h := hasSum_floor_mul_centralBinom (x := 1 / 2) (by norm_num)
  rw [weighted_floor_rhs_at_half] at h
  exact h.congr_fun fun n ↦ by rw [pow_term_at_half]; ring

/-- `tsum` evaluation of $\sum_{n=0}^\infty \frac{(-1)^{\lfloor n/2 \rfloor} n \binom{2n}{n}}
{2^{3n}} = \frac{1}{5\sqrt{5\alpha^5}}$. -/
theorem tsum_floor_mul_centralBinom_div_two_pow_three_mul :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) / 2 ^ (3 * n)) =
      1 / (5 * Real.sqrt (5 * Real.goldenRatio ^ 5)) :=
  hasSum_floor_mul_centralBinom_div_two_pow_three_mul.tsum_eq

/-- Floor-signed weighted central binomial series with denominator $2^{3n}$ indexed from $n = 1$
in `HasSum` form. -/
theorem hasSum_floor_mul_centralBinom_div_two_pow_three_mul_succ :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌊((n + 1 : ℕ) : ℝ) / 2⌋ : ℤ) * (n + 1 : ℝ) *
          ((2 * (n + 1)).choose (n + 1) : ℝ) / 2 ^ (3 * (n + 1)))
      (1 / (5 * Real.sqrt (5 * Real.goldenRatio ^ 5))) :=
  (hasSum_nat_succ_of_zero_term (by simp)
    hasSum_floor_mul_centralBinom_div_two_pow_three_mul).congr_fun fun _ ↦ by push_cast; rfl

/-- `tsum` evaluation of $\sum_{n=1}^\infty \frac{(-1)^{\lfloor n/2 \rfloor} n \binom{2n}{n}}
{2^{3n}} = \frac{1}{5\sqrt{5\alpha^5}}$ indexed from $n = 1$. -/
theorem tsum_floor_mul_centralBinom_div_two_pow_three_mul_succ :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊((n + 1 : ℕ) : ℝ) / 2⌋ : ℤ) * (n + 1 : ℝ) *
        ((2 * (n + 1)).choose (n + 1) : ℝ) / 2 ^ (3 * (n + 1))) =
      1 / (5 * Real.sqrt (5 * Real.goldenRatio ^ 5)) :=
  hasSum_floor_mul_centralBinom_div_two_pow_three_mul_succ.tsum_eq

private lemma weighted_ceil_rhs_at_quarter :
    -((1 / 4 : ℝ) / 2) * (Real.sqrt (1 + (1 / 4 : ℝ) ^ 2) + 2 * (1 / 4 : ℝ)) *
        Real.sqrt ((Real.sqrt (1 + (1 / 4 : ℝ) ^ 2) - 1 / 4) / (1 + (1 / 4 : ℝ) ^ 2) ^ 3) =
      -Real.sqrt 17 / 289 * Real.sqrt (17 * Real.sqrt 17 + 47) := by
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hsub : 0 ≤ Real.sqrt 17 / 4 - 1 / 4 := by linarith [four_lt_sqrt_seventeen]
  rw [sqrt_one_add_inv_sixteen, show (1 : ℝ) + (1 / 4 : ℝ) ^ 2 = 17 / 16 by norm_num]
  suffices hpos : ((1 / 4 : ℝ) / 2) * (Real.sqrt 17 / 4 + 2 * (1 / 4 : ℝ)) *
        Real.sqrt ((Real.sqrt 17 / 4 - 1 / 4) / (17 / 16 : ℝ) ^ 3) =
      Real.sqrt 17 / 289 * Real.sqrt (17 * Real.sqrt 17 + 47) by linear_combination -hpos
  refine eq_of_sq_eq_of_nonneg (by positivity) (by positivity) ?_
  have hsq : (Real.sqrt 17 / 4 + 2 * (1 / 4 : ℝ)) ^ 2 = (21 + 4 * Real.sqrt 17) / 16 := by
    nlinarith [h17]
  simp_rw [mul_pow, div_pow]
  rw [Real.sq_sqrt (div_nonneg hsub (by positivity)),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17), Real.sq_sqrt (by positivity), hsq]
  nlinarith [h17]
private lemma weighted_floor_rhs_at_quarter :
    ((1 / 4 : ℝ) / 2) * (Real.sqrt (1 + (1 / 4 : ℝ) ^ 2) - 2 * (1 / 4 : ℝ)) *
        Real.sqrt ((Real.sqrt (1 + (1 / 4 : ℝ) ^ 2) + 1 / 4) / (1 + (1 / 4 : ℝ) ^ 2) ^ 3) =
      Real.sqrt 17 / 289 * Real.sqrt (17 * Real.sqrt 17 - 47) := by
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hsub : 0 ≤ Real.sqrt 17 / 4 - 2 * (1 / 4 : ℝ) := by linarith [four_lt_sqrt_seventeen]
  have hrad : 0 ≤ 17 * Real.sqrt 17 - 47 := by linarith [four_lt_sqrt_seventeen]
  rw [sqrt_one_add_inv_sixteen, show (1 : ℝ) + (1 / 4 : ℝ) ^ 2 = 17 / 16 by norm_num]
  refine eq_of_sq_eq_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsub) (Real.sqrt_nonneg _))
    (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) ?_
  have hsq : (Real.sqrt 17 / 4 - 2 * (1 / 4 : ℝ)) ^ 2 = (21 - 4 * Real.sqrt 17) / 16 := by
    nlinarith [h17]
  simp_rw [mul_pow, div_pow]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17), Real.sq_sqrt hrad,
    hsq]
  nlinarith [h17]

/-- Ceiling-signed weighted central binomial series with denominator $2^{4n}$ in `HasSum` form. -/
theorem hasSum_ceil_mul_centralBinom_div_two_pow_four_mul :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) / 2 ^ (4 * n))
      (-Real.sqrt 17 / 289 * Real.sqrt (17 * Real.sqrt 17 + 47)) := by
  have h := hasSum_ceil_mul_centralBinom (x := 1 / 4) (by norm_num)
  rw [weighted_ceil_rhs_at_quarter] at h
  exact h.congr_fun fun n ↦ by rw [pow_term_at_quarter]; ring

/-- `tsum` evaluation of $\sum_{n=0}^\infty \frac{(-1)^{\lceil n/2 \rceil} n \binom{2n}{n}}
{2^{4n}} = -\frac{\sqrt{17}}{289}\sqrt{17\sqrt{17} + 47}$. -/
theorem tsum_ceil_mul_centralBinom_div_two_pow_four_mul :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) / 2 ^ (4 * n)) =
      -Real.sqrt 17 / 289 * Real.sqrt (17 * Real.sqrt 17 + 47) :=
  hasSum_ceil_mul_centralBinom_div_two_pow_four_mul.tsum_eq

/-- Ceiling-signed weighted central binomial series with denominator $2^{4n}$ indexed from
$n = 1$ in `HasSum` form. -/
theorem hasSum_ceil_mul_centralBinom_div_two_pow_four_mul_succ :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌈((n + 1 : ℕ) : ℝ) / 2⌉ : ℤ) * (n + 1 : ℝ) *
          ((2 * (n + 1)).choose (n + 1) : ℝ) / 2 ^ (4 * (n + 1)))
      (-Real.sqrt 17 / 289 * Real.sqrt (17 * Real.sqrt 17 + 47)) :=
  (hasSum_nat_succ_of_zero_term (by simp)
    hasSum_ceil_mul_centralBinom_div_two_pow_four_mul).congr_fun fun _ ↦ by push_cast; rfl

/-- `tsum` evaluation of $\sum_{n=1}^\infty \frac{(-1)^{\lceil n/2 \rceil} n \binom{2n}{n}}
{2^{4n}} = -\frac{\sqrt{17}}{289}\sqrt{17\sqrt{17} + 47}$ indexed from $n = 1$. -/
theorem tsum_ceil_mul_centralBinom_div_two_pow_four_mul_succ :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈((n + 1 : ℕ) : ℝ) / 2⌉ : ℤ) * (n + 1 : ℝ) *
        ((2 * (n + 1)).choose (n + 1) : ℝ) / 2 ^ (4 * (n + 1))) =
      -Real.sqrt 17 / 289 * Real.sqrt (17 * Real.sqrt 17 + 47) :=
  hasSum_ceil_mul_centralBinom_div_two_pow_four_mul_succ.tsum_eq

/-- Floor-signed weighted central binomial series with denominator $2^{4n}$ in `HasSum` form. -/
theorem hasSum_floor_mul_centralBinom_div_two_pow_four_mul :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) / 2 ^ (4 * n))
      (Real.sqrt 17 / 289 * Real.sqrt (17 * Real.sqrt 17 - 47)) := by
  have h := hasSum_floor_mul_centralBinom (x := 1 / 4) (by norm_num)
  rw [weighted_floor_rhs_at_quarter] at h
  exact h.congr_fun fun n ↦ by rw [pow_term_at_quarter]; ring

/-- `tsum` evaluation of $\sum_{n=0}^\infty \frac{(-1)^{\lfloor n/2 \rfloor} n \binom{2n}{n}}
{2^{4n}} = \frac{\sqrt{17}}{289}\sqrt{17\sqrt{17} - 47}$. -/
theorem tsum_floor_mul_centralBinom_div_two_pow_four_mul :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) / 2 ^ (4 * n)) =
      Real.sqrt 17 / 289 * Real.sqrt (17 * Real.sqrt 17 - 47) :=
  hasSum_floor_mul_centralBinom_div_two_pow_four_mul.tsum_eq

/-- Floor-signed weighted central binomial series with denominator $2^{4n}$ indexed from $n = 1$
in `HasSum` form. -/
theorem hasSum_floor_mul_centralBinom_div_two_pow_four_mul_succ :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌊((n + 1 : ℕ) : ℝ) / 2⌋ : ℤ) * (n + 1 : ℝ) *
          ((2 * (n + 1)).choose (n + 1) : ℝ) / 2 ^ (4 * (n + 1)))
      (Real.sqrt 17 / 289 * Real.sqrt (17 * Real.sqrt 17 - 47)) :=
  (hasSum_nat_succ_of_zero_term (by simp)
    hasSum_floor_mul_centralBinom_div_two_pow_four_mul).congr_fun fun _ ↦ by push_cast; rfl

/-- `tsum` evaluation of $\sum_{n=1}^\infty \frac{(-1)^{\lfloor n/2 \rfloor} n \binom{2n}{n}}
{2^{4n}} = \frac{\sqrt{17}}{289}\sqrt{17\sqrt{17} - 47}$ indexed from $n = 1$. -/
theorem tsum_floor_mul_centralBinom_div_two_pow_four_mul_succ :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊((n + 1 : ℕ) : ℝ) / 2⌋ : ℤ) * (n + 1 : ℝ) *
        ((2 * (n + 1)).choose (n + 1) : ℝ) / 2 ^ (4 * (n + 1))) =
      Real.sqrt 17 / 289 * Real.sqrt (17 * Real.sqrt 17 - 47) :=
  hasSum_floor_mul_centralBinom_div_two_pow_four_mul_succ.tsum_eq

end Papers.arxiv_2505_11575

end
