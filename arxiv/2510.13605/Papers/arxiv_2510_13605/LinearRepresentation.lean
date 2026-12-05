module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexsandro A. Ferreira, Gauss M. Cordeiro,
   "The generalized Marshall-Olkin Lomax distribution with applications to AIDS and COVID-19
   data", arXiv:2510.13605v1, https://arxiv.org/abs/2510.13605. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2510_13605.Model

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Linear Representation of the Generalized Marshall–Olkin Lomax Density

This module formalizes Section 3.1 (`Linear representation`) of Ferreira and Cordeiro
(`arXiv:2510.13605v1`) under standard Lean axioms, developing the generalized binomial series,
the exponentiated-G double-series and single-series expansions of the generalized Marshall–Olkin
(GMO) generator, the closed-form and series representations of the Lomax mixture weights, and
sharp convergence-domain theorems accompanied by standing-assumption divergence counterexamples:

1. **Generalized binomial expansion**: the Pochhammer product formula
   `ringChoose_eq_inv_factorial_mul_prod` for `Ring.choose (q : ℝ) j` (`1 ≤ j`), base evaluation
   `ringChoose_zero`, and power-series identities `hasSum_one_sub_rpow`, `summable_one_sub_rpow`,
   and `one_sub_rpow_eq_tsum` for `(1 - v) ^ q` on `|v| < 1`.
2. **Exponentiated-G density and unconditional double-series expansion**: the exponentiated-G
   density `expGPdf` and double-indexed weights `gmoOmega`, proving `hasSum_gmoOmega_expGPdf` and
   `gmoPdf_eq_expGPdf_zero_add_tsum` unconditionally across the entire parameter domain
   `α ∈ (0, 1]`, real `lam`, and `G x ∈ [0, 1]`.
3. **Single-series exponentiated-G coefficients and GMOL specializations**: the lower index cutoff
   `gmoDelta` and single-series coefficient `gmoRho`, with exact closed forms `gmoRho_zero` and
   `gmoRho_succ`, subtype equivalence `hasSum_gmoOmega_subtype_Ici`, single-series expansions
   `hasSum_gmoRho_expGPdf` and `gmoPdf_eq_expGPdf_zero_add_tsum_gmoRho` under the sharp condition
   `(1 - α) * G x < α ∨ lam = α`, GMOL specializations `gmolPdf_eq_lomaxPdf_add_tsum_gmoRho` and
   `gmolPdf_eq_lomaxPdf_add_tsum_binomial` on `α ∈ [1 / 2, 1]`, and the divergence counterexample
   `not_summable_gmoRho_expGPdf_quarter` at `(α, lam, τ, β, x) = (1 / 4, 1, 1, 1, 1)`.
4. **Linear Lomax mixture representation and expectation transfer**: both the closed-form mixture
   weights `gmolPhi` (convergent on the full parameter domain `α ∈ (0, 1]`) and the infinite-series
   definition `gmolPhiSeries`, proving the unconditional Lomax mixture theorems
   `hasSum_gmolPhi_lomaxPdf` and `gmolPdf_eq_lomaxPdf_add_tsum_gmolPhi`, exact agreement
   `gmolPhiSeries_eq_gmolPhi` on `1 / 2 < α ≤ 1 ∨ lam = α` with corollaries
   `hasSum_gmolPhiSeries_lomaxPdf` and `gmolPdf_eq_lomaxPdf_add_tsum_gmolPhiSeries`, sharp
   divergence `not_summable_gmolPhiSeries_term_of_le_half` and `not_summable_gmolPhiSeries_half_one`
   for `α ∈ (0, 1 / 2]` with `lam ≠ α`, dominated-convergence integral transfer theorems
   `hasSum_gmolPhi_integral_lomaxPdf_mul`, `integral_gmolPdf_mul_eq_add_tsum_gmolPhi`, and
   `integral_gmolMeasure_eq_add_tsum_gmolPhi`, and joint intended-domain non-vacuity witnesses.

## Main declarations

* `Papers.«arxiv-2510.13605».ringChoose_zero`,
  `Papers.«arxiv-2510.13605».ringChoose_eq_inv_factorial_mul_prod`,
  `Papers.«arxiv-2510.13605».hasSum_one_sub_rpow`,
  `Papers.«arxiv-2510.13605».summable_one_sub_rpow`,
  `Papers.«arxiv-2510.13605».one_sub_rpow_eq_tsum`: generalized binomial coefficients and series.
* `Papers.«arxiv-2510.13605».expGPdf`, `Papers.«arxiv-2510.13605».gmoOmega`,
  `Papers.«arxiv-2510.13605».hasSum_gmoOmega_expGPdf`,
  `Papers.«arxiv-2510.13605».gmoPdf_eq_expGPdf_zero_add_tsum`: exponentiated-G density and
  unconditional outer-inner series expansion of `gmoPdf`.
* `Papers.«arxiv-2510.13605».gmoDelta`, `Papers.«arxiv-2510.13605».gmoRho`,
  `Papers.«arxiv-2510.13605».gmoRho_zero`, `Papers.«arxiv-2510.13605».gmoRho_succ`,
  `Papers.«arxiv-2510.13605».hasSum_gmoRho_expGPdf`,
  `Papers.«arxiv-2510.13605».gmolPdf_eq_lomaxPdf_add_tsum_gmoRho`,
  `Papers.«arxiv-2510.13605».gmolPdf_eq_lomaxPdf_add_tsum_binomial`,
  `Papers.«arxiv-2510.13605».not_summable_gmoRho_expGPdf_quarter`: single-series coefficients,
  sharp convergence domain, GMOL specializations, and divergence counterexample.
* `Papers.«arxiv-2510.13605».gmolPhi`, `Papers.«arxiv-2510.13605».gmolPhiSeries`,
  `Papers.«arxiv-2510.13605».hasSum_gmolPhi_lomaxPdf`,
  `Papers.«arxiv-2510.13605».gmolPdf_eq_lomaxPdf_add_tsum_gmolPhi`,
  `Papers.«arxiv-2510.13605».gmolPhiSeries_eq_gmolPhi`,
  `Papers.«arxiv-2510.13605».gmolPdf_eq_lomaxPdf_add_tsum_gmolPhiSeries`,
  `Papers.«arxiv-2510.13605».not_summable_gmolPhiSeries_term_of_le_half`,
  `Papers.«arxiv-2510.13605».not_summable_gmolPhiSeries_half_one`,
  `Papers.«arxiv-2510.13605».integral_gmolMeasure_eq_add_tsum_gmolPhi`: closed-form and series
  Lomax mixture representations, sharp convergence domain, and expectation transfer.

## Source correspondence

Cited from `GMOL.tex` (`arXiv:2510.13605v1`, Section 3.1):
* `\label{binomialseriesGMOL}` (lines 141–145): `ringChoose_zero`,
  `ringChoose_eq_inv_factorial_mul_prod`, `hasSum_one_sub_rpow`, `summable_one_sub_rpow`,
  `one_sub_rpow_eq_tsum`.
* `\label{expGMOpdf}` and `\omega_{i,j}` display (lines 147–154): `expGPdf`, `expGPdf_def`,
  `expGPdf_apply`, `expGPdf_zero`, `gmoOmega`, `gmoOmega_def`, `gmoOmega_apply`,
  `hasSum_gmoOmega_expGPdf`, `gmoPdf_eq_expGPdf_zero_add_tsum`,
  `gmolPdf_eq_lomaxPdf_add_tsum_gmoOmega`.
* `\label{expGMOpdfend}`, `\label{expGMOLpdf}`, `\label{expGMOLpdf1}` (lines 156–168):
  `gmoDelta`, `gmoDelta_def`, `gmoDelta_zero`, `gmoDelta_one`, `gmoDelta_of_two_le`, `gmoRho`,
  `gmoRho_def`, `summable_gmoOmega_shift`, `hasSum_gmoOmega_subtype_Ici`, `hasSum_gmoOmega`,
  `gmoRho_zero`, `gmoRho_succ`, `hasSum_gmoRho_expGPdf`,
  `gmoPdf_eq_expGPdf_zero_add_tsum_gmoRho`, `gmolPdf_eq_lomaxPdf_add_tsum_gmoRho`,
  `gmolPdf_eq_lomaxPdf_add_tsum_binomial`, `not_summable_gmoRho_expGPdf_of_le`,
  `not_summable_gmoRho_expGPdf_quarter`.
* `\label{expGMOLpdffinal}` and `\varphi_k` display (lines 170–178): `gmolPhi`, `gmolPhi_def`,
  `gmolPhi_zero`, `gmolPhi_succ`, `summable_gmolPhi`, `hasSum_gmolPhi_eq_zero`,
  `abs_gmolPhi_succ_le`, `gmolPhiSeries`, `gmolPhiSeries_def`, `hasSum_gmolPhi_lomaxPdf`,
  `gmolPdf_eq_lomaxPdf_add_tsum_gmolPhi`, `summable_gmolPhiSeries_term`,
  `gmolPhiSeries_eq_gmolPhi`, `hasSum_gmolPhiSeries_lomaxPdf`,
  `gmolPdf_eq_lomaxPdf_add_tsum_gmolPhiSeries`, `not_summable_gmolPhiSeries_term_of_le_half`,
  `not_summable_gmolPhiSeries_half_one`, `hasSum_gmolPhi_integral_lomaxPdf_mul`,
  `integral_gmolPdf_mul_eq_add_tsum_gmolPhi`, `integral_gmolMeasure_eq_add_tsum_gmolPhi`,
  `gmol_linear_representation_nonvacuity`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Nat Topology

namespace Papers.arxiv_2510_13605

/-! ### 1. Generalized binomial expansion -/

section GeneralizedBinomial

/-- At index `0`, the real generalized binomial coefficient `Ring.choose q 0` equals `1`. -/
@[grind =]
theorem ringChoose_zero (q : ℝ) : Ring.choose q 0 = 1 :=
  Ring.choose_zero_right q

private lemma descPochhammer_smeval_int_eq_eval_real (q : ℝ) (j : ℕ) :
    (descPochhammer ℤ j).smeval q = (descPochhammer ℝ j).eval q := by
  rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval,
    ← descPochhammer_eval_eq_ascPochhammer]

/-- Falling-factorial product formula for the real generalized binomial coefficient
`Ring.choose q j` when `1 ≤ j`. -/
theorem ringChoose_eq_inv_factorial_mul_prod (q : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    Ring.choose q j = (j.factorial : ℝ)⁻¹ * ∏ n ∈ Finset.Icc 1 j, (q - (n : ℝ) + 1) := by
  induction j, hj using Nat.le_induction with
  | base =>
    simp
  | succ m _ ih =>
    have hrec : Ring.choose q (m + 1) =
        ((m + 1 : ℝ))⁻¹ * Ring.choose q m * (q - (m + 1 : ℝ) + 1) := by
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
        descPochhammer_smeval_int_eq_eval_real, descPochhammer_smeval_int_eq_eval_real,
        descPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
      push_cast
      ring
    rw [hrec, ih, Finset.prod_Icc_succ_top (by lia : 1 ≤ m + 1), Nat.factorial_succ,
      Nat.cast_mul, mul_inv_rev]
    push_cast
    ring

/-- Generalized binomial series `HasSum` representation for `(1 - v) ^ q` on `|v| < 1`. -/
theorem hasSum_one_sub_rpow (q : ℝ) {v : ℝ} (hv : |v| < 1) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose q j * v ^ j) ((1 - v) ^ q) := by
  have hmem : (-v : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_neg,
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hv
  have hser := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := q) |>.hasSum hmem
  rw [zero_add, ← sub_eq_add_neg] at hser
  refine hser.congr_fun fun j ↦ ?_
  rw [binomialSeries_apply, smul_eq_mul, List.ofFn_const, List.prod_replicate]
  have hpow : (-v) ^ j = (-1 : ℝ) ^ j * v ^ j := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hpow]
  ring

/-- Summability of the generalized binomial series for `(1 - v) ^ q` when `|v| < 1`. -/
theorem summable_one_sub_rpow (q : ℝ) {v : ℝ} (hv : |v| < 1) :
    Summable (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose q j * v ^ j) :=
  (hasSum_one_sub_rpow q hv).summable

/-- Generalized binomial `tsum` identity `(1 - v) ^ q = ∑' j, (-1) ^ j * Ring.choose q j * v ^ j`
for real `q` and `|v| < 1`. -/
theorem one_sub_rpow_eq_tsum (q : ℝ) {v : ℝ} (hv : |v| < 1) :
    (1 - v) ^ q = ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose q j * v ^ j :=
  (hasSum_one_sub_rpow q hv).tsum_eq.symm

end GeneralizedBinomial

/-! ### 2. Exponentiated-G density and unconditional double-series expansion -/

section DoubleSeries

/-- Exponentiated-G density `(j + 1) * g x * G x ^ j` associated with baseline cumulative
distribution `G`, baseline density `g`, and integer power parameter `j + 1`. -/
def expGPdf (G g : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ((j : ℝ) + 1) * g x * G x ^ j

/-- Function-level unfolding of `expGPdf`. -/
theorem expGPdf_def (G g : ℝ → ℝ) (j : ℕ) :
    expGPdf G g j = fun x ↦ ((j : ℝ) + 1) * g x * G x ^ j := by
  rfl

/-- Pointwise evaluation of `expGPdf`. -/
theorem expGPdf_apply (G g : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    expGPdf G g j x = ((j : ℝ) + 1) * g x * G x ^ j := by
  rfl

/-- At `j = 0`, the exponentiated-G density `expGPdf G g 0 x` reduces to `g x`. -/
@[simp, grind =]
theorem expGPdf_zero (G g : ℝ → ℝ) (x : ℝ) : expGPdf G g 0 x = g x := by
  simp [expGPdf_apply]

/-- Nonnegativity of `expGPdf G g j x` whenever `0 ≤ G x` and `0 ≤ g x`. -/
theorem expGPdf_nonneg {G g : ℝ → ℝ} {x : ℝ} (hG : 0 ≤ G x) (hg : 0 ≤ g x) (j : ℕ) :
    0 ≤ expGPdf G g j x := by
  rw [expGPdf_apply]
  exact mul_nonneg (mul_nonneg (by positivity) hg) (pow_nonneg hG j)

/-- Double-series weight `(-1) ^ j * (lam - α) * (1 - α) ^ i * Nat.choose (i + 1) j` appearing in
the exponentiated-G expansion of the GMO density. -/
def gmoOmega (α lam : ℝ) (i j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (lam - α) * (1 - α) ^ i * (Nat.choose (i + 1) j : ℝ)

/-- Function-level unfolding of `gmoOmega`. -/
theorem gmoOmega_def (α lam : ℝ) :
    gmoOmega α lam =
      fun i j ↦ (-1 : ℝ) ^ j * (lam - α) * (1 - α) ^ i * (Nat.choose (i + 1) j : ℝ) := by
  rfl

/-- Pointwise evaluation of `gmoOmega`. -/
theorem gmoOmega_apply (α lam : ℝ) (i j : ℕ) :
    gmoOmega α lam i j = (-1 : ℝ) ^ j * (lam - α) * (1 - α) ^ i * (Nat.choose (i + 1) j : ℝ) := by
  rfl

/-- Along the diagonal `lam = α`, every weight `gmoOmega α α i j` vanishes. -/
theorem gmoOmega_self (α : ℝ) (i j : ℕ) : gmoOmega α α i j = 0 := by
  simp [gmoOmega_apply]

/-- Whenever `i + 1 < j`, `gmoOmega α lam i j = 0` because `Nat.choose (i + 1) j = 0`. -/
theorem gmoOmega_of_gt (α lam : ℝ) {i j : ℕ} (hij : i + 1 < j) : gmoOmega α lam i j = 0 := by
  rw [gmoOmega_apply, Nat.choose_eq_zero_of_lt hij, Nat.cast_zero, mul_zero]

private lemma sum_alternating_choose_pow (n : ℕ) (u : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * u ^ j = (1 - u) ^ n := by
  have h := add_pow (-u) 1 n
  rw [show (-u + 1 : ℝ) = 1 - u by ring] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (-u) ^ j = (-1 : ℝ) ^ j * u ^ j := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hpow, one_pow, mul_one]
  ring

private lemma sum_alternating_choose_mul_succ_pow (i : ℕ) (u : ℝ) :
    ∑ j ∈ Finset.range (i + 2),
        (-1 : ℝ) ^ j * (Nat.choose (i + 1) j : ℝ) * ((j : ℝ) + 1) * u ^ j =
      (1 - u) ^ i * (1 - ((i : ℝ) + 2) * u) := by
  have hsplit :
      ∑ j ∈ Finset.range (i + 2),
          (-1 : ℝ) ^ j * (Nat.choose (i + 1) j : ℝ) * ((j : ℝ) + 1) * u ^ j =
        (∑ j ∈ Finset.range (i + 2), (-1 : ℝ) ^ j * (Nat.choose (i + 1) j : ℝ) * u ^ j) +
          ∑ j ∈ Finset.range (i + 2),
            (-1 : ℝ) ^ j * (Nat.choose (i + 1) j : ℝ) * (j : ℝ) * u ^ j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hfirst :
      ∑ j ∈ Finset.range (i + 2), (-1 : ℝ) ^ j * (Nat.choose (i + 1) j : ℝ) * u ^ j =
        (1 - u) ^ (i + 1) :=
    sum_alternating_choose_pow (i + 1) u
  have hsecond :
      ∑ j ∈ Finset.range (i + 2),
          (-1 : ℝ) ^ j * (Nat.choose (i + 1) j : ℝ) * (j : ℝ) * u ^ j =
        -(((i : ℝ) + 1) * u * (1 - u) ^ i) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have hcongr :
        ∑ k ∈ Finset.range (i + 1),
            (-1 : ℝ) ^ (k + 1) * (Nat.choose (i + 1) (k + 1) : ℝ) *
              ((k + 1 : ℕ) : ℝ) * u ^ (k + 1) =
          ∑ k ∈ Finset.range (i + 1),
            (-(((i : ℝ) + 1) * u)) * ((-1 : ℝ) ^ k * (i.choose k : ℝ) * u ^ k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hchoose : ((Nat.choose (i + 1) (k + 1) * (k + 1) : ℕ) : ℝ) =
          (((i + 1) * i.choose k : ℕ) : ℝ) :=
        congrArg Nat.cast (Nat.add_one_mul_choose_eq i k).symm
      push_cast at hchoose ⊢
      calc
        (-1 : ℝ) ^ (k + 1) * (Nat.choose (i + 1) (k + 1) : ℝ) * ((k : ℝ) + 1) * u ^ (k + 1)
          = (-1 : ℝ) ^ (k + 1) * ((Nat.choose (i + 1) (k + 1) : ℝ) * ((k : ℝ) + 1)) *
              (u ^ k * u) := by rw [pow_succ]; ring
        _ = (-1 : ℝ) ^ (k + 1) * (((i : ℝ) + 1) * (i.choose k : ℝ)) * (u ^ k * u) := by
            rw [hchoose]
        _ = (-(((i : ℝ) + 1) * u)) * ((-1 : ℝ) ^ k * (i.choose k : ℝ) * u ^ k) := by
            rw [pow_succ]; ring
    rw [hcongr, ← Finset.mul_sum, sum_alternating_choose_pow i u]
    ring
  rw [hsplit, hfirst, hsecond, pow_succ]
  ring

/-- Exact finite inner-sum evaluation for row `i` of the GMO double series. -/
theorem sum_gmoOmega_mul_expGPdf (α lam : ℝ) (G g : ℝ → ℝ) (i : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (i + 2), gmoOmega α lam i j * expGPdf G g j x =
      (lam - α) * g x * ((1 - α) * (1 - G x)) ^ i * (1 - ((i : ℝ) + 2) * G x) := by
  have hrewrite :
      ∑ j ∈ Finset.range (i + 2), gmoOmega α lam i j * expGPdf G g j x =
        (lam - α) * g x * (1 - α) ^ i *
          ∑ j ∈ Finset.range (i + 2),
            (-1 : ℝ) ^ j * (Nat.choose (i + 1) j : ℝ) * ((j : ℝ) + 1) * G x ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gmoOmega_apply, expGPdf_apply]
    ring
  rw [hrewrite, sum_alternating_choose_mul_succ_pow, mul_pow]
  ring

/-- Unconditional outer-series convergence of the exponentiated-G double-series representation of
`gmoPdf α lam G g x - expGPdf G g 0 x` for all `α ∈ (0, 1]`, real `lam`, and `G x ∈ [0, 1]`. -/
theorem hasSum_gmoOmega_expGPdf {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ) (G g : ℝ → ℝ) {x : ℝ}
    (hGx : G x ∈ Set.Icc 0 1) :
    HasSum (fun i : ℕ ↦ ∑ j ∈ Finset.range (i + 2), gmoOmega α lam i j * expGPdf G g j x)
      (gmoPdf α lam G g x - expGPdf G g 0 x) := by
  set u : ℝ := G x
  set r : ℝ := (1 - α) * (1 - u)
  have hr_nonneg : 0 ≤ r := mul_nonneg (sub_nonneg.mpr hα.2) (sub_nonneg.mpr hGx.2)
  have hr_lt : r < 1 := by
    have hle : r ≤ 1 - α := mul_le_of_le_one_right (sub_nonneg.mpr hα.2) (by linarith [hGx.1])
    linarith [hα.1]
  have hr_abs : |r| < 1 := by
    rw [abs_of_nonneg hr_nonneg]
    exact hr_lt
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs]
  have h1 : HasSum (fun i : ℕ ↦ (1 - 2 * u) * r ^ i) ((1 - 2 * u) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_abs_lt_one hr_abs).mul_left (1 - 2 * u)
  have h2 : HasSum (fun i : ℕ ↦ u * ((i : ℝ) * r ^ i)) (u * (r / (1 - r) ^ 2)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr_norm).mul_left u
  have hcomb := (h1.sub h2).mul_left ((lam - α) * g x)
  set d : ℝ := α + (1 - α) * u
  have hd_ne : d ≠ 0 := (gmoDistortion_denom_pos hα hGx).ne'
  have h1mr : 1 - r = d := by
    dsimp [r, d]
    ring
  have hsum_eq :
      (lam - α) * g x * ((1 - 2 * u) * (1 - r)⁻¹ - u * (r / (1 - r) ^ 2)) =
        gmoPdf α lam G g x - expGPdf G g 0 x := by
    rw [gmoPdf_apply, expGPdf_zero]
    change (lam - α) * g x * ((1 - 2 * u) * (1 - r)⁻¹ - u * (r / (1 - r) ^ 2)) =
      ((1 - α) * (1 - lam) * u ^ 2 + 2 * α * (1 - lam) * u + α * lam) * g x / d ^ 2 - g x
    rw [h1mr]
    field_simp
    dsimp [r, d]
    ring
  rw [← hsum_eq]
  refine hcomb.congr_fun fun i ↦ ?_
  rw [sum_gmoOmega_mul_expGPdf]
  dsimp [u, r]
  ring

/-- Unconditional summability of the outer index in the GMO double-series representation for all
`α ∈ (0, 1]`, real `lam`, and `G x ∈ [0, 1]`. -/
theorem summable_gmoOmega_expGPdf {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ) (G g : ℝ → ℝ) {x : ℝ}
    (hGx : G x ∈ Set.Icc 0 1) :
    Summable (fun i : ℕ ↦ ∑ j ∈ Finset.range (i + 2), gmoOmega α lam i j * expGPdf G g j x) :=
  (hasSum_gmoOmega_expGPdf hα lam G g hGx).summable

/-- Unconditional double-series identity `gmoPdf α lam G g x = expGPdf G g 0 x + ∑' i, ∑ j ∈
range (i + 2), gmoOmega α lam i j * expGPdf G g j x` for `α ∈ (0, 1]` and `G x ∈ [0, 1]`. -/
theorem gmoPdf_eq_expGPdf_zero_add_tsum {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ) (G g : ℝ → ℝ)
    {x : ℝ} (hGx : G x ∈ Set.Icc 0 1) :
    gmoPdf α lam G g x =
      expGPdf G g 0 x +
        ∑' i : ℕ, ∑ j ∈ Finset.range (i + 2), gmoOmega α lam i j * expGPdf G g j x := by
  linarith [(hasSum_gmoOmega_expGPdf hα lam G g hGx).tsum_eq]

/-- Unconditional double-series expansion of `gmolPdf α lam τ β x` across the entire parameter
domain `α ∈ (0, 1]`, real `lam`, `τ > 0`, `β > 0`, and all `x : ℝ`. -/
theorem gmolPdf_eq_lomaxPdf_add_tsum_gmoOmega {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ)
    {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (x : ℝ) :
    gmolPdf α lam τ β x =
      lomaxPdf τ β x +
        ∑' i : ℕ,
          ∑ j ∈ Finset.range (i + 2),
            gmoOmega α lam i j * expGPdf (lomaxCdf τ β) (lomaxPdf τ β) j x := by
  have hGx : lomaxCdf τ β x ∈ Set.Icc 0 1 :=
    ⟨lomaxCdf_nonneg hτ hβ x, (lomaxCdf_lt_one hτ hβ x).le⟩
  rw [gmolPdf_eq_gmoPdf, gmoPdf_eq_expGPdf_zero_add_tsum hα lam _ _ hGx, expGPdf_zero]

end DoubleSeries

/-! ### 3. Single-series coefficients `gmoRho` and exponentiated-G / GMOL expansions -/

section SingleSeries

/-- Lower summation cutoff `δ_j` for the single-series coefficient `ρ_j`: `0` for `j ≤ 1` and
`j - 1` for `j ≥ 2`. -/
def gmoDelta (j : ℕ) : ℕ :=
  if j ≤ 1 then 0 else j - 1

/-- Definitional unfolding of `gmoDelta`. -/
theorem gmoDelta_def (j : ℕ) : gmoDelta j = if j ≤ 1 then 0 else j - 1 := by
  rfl

/-- Evaluation `gmoDelta 0 = 0`. -/
@[simp, grind =]
theorem gmoDelta_zero : gmoDelta 0 = 0 := by
  rfl

/-- Evaluation `gmoDelta 1 = 0`. -/
@[simp, grind =]
theorem gmoDelta_one : gmoDelta 1 = 0 := by
  rfl

/-- For `2 ≤ j`, `gmoDelta j = j - 1`. -/
@[simp, grind =]
theorem gmoDelta_of_two_le {j : ℕ} (hj : 2 ≤ j) : gmoDelta j = j - 1 := by
  rw [gmoDelta_def, ite_eq_right (by lia)]

/-- Uniform successor evaluation `gmoDelta (j + 1) = j` for every natural number `j`. -/
theorem gmoDelta_succ (j : ℕ) : gmoDelta (j + 1) = j := by
  rw [gmoDelta_def]
  split_ifs <;> lia

/-- Single-series exponentiated-G weight `ρ_j = ∑' k, gmoOmega α lam (k + gmoDelta j) j` obtained
by reindexing `i = k + gmoDelta j` from `i = gmoDelta j` to `∞`. -/
def gmoRho (α lam : ℝ) (j : ℕ) : ℝ :=
  ∑' k : ℕ, gmoOmega α lam (k + gmoDelta j) j

/-- Definitional unfolding of `gmoRho`. -/
theorem gmoRho_def (α lam : ℝ) (j : ℕ) :
    gmoRho α lam j = ∑' k : ℕ, gmoOmega α lam (k + gmoDelta j) j := by
  rfl

/-- Along `lam = α`, every single-series coefficient `gmoRho α α j` vanishes. -/
theorem gmoRho_self (α : ℝ) (j : ℕ) : gmoRho α α j = 0 := by
  simp [gmoRho_def, gmoOmega_self]

private lemma hasSum_gmoOmega_shift_zero {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ) :
    HasSum (fun k : ℕ ↦ gmoOmega α lam (k + gmoDelta 0) 0) ((lam - α) / α) := by
  have hr : |1 - α| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hα.2)]
    linarith [hα.1]
  have hgeom := (hasSum_geometric_of_abs_lt_one hr).mul_left (lam - α)
  rw [show 1 - (1 - α) = α by ring, ← div_eq_mul_inv] at hgeom
  refine hgeom.congr_fun fun k ↦ ?_
  simp [gmoOmega_apply]

private lemma hasSum_gmoOmega_shift_succ {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ) (j : ℕ) :
    HasSum (fun k : ℕ ↦ gmoOmega α lam (k + gmoDelta (j + 1)) (j + 1))
      ((-1 : ℝ) ^ (j + 1) * (lam - α) * (1 - α) ^ j / α ^ (j + 2)) := by
  have hr : ‖1 - α‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hα.2)]
    linarith [hα.1]
  have hchoose :=
    (hasSum_choose_mul_geometric_of_norm_lt_one (j + 1) hr).mul_left
      ((-1 : ℝ) ^ (j + 1) * (lam - α) * (1 - α) ^ j)
  rw [show 1 - (1 - α) = α by ring, mul_one_div] at hchoose
  refine hchoose.congr_fun fun k ↦ ?_
  rw [gmoDelta_succ, gmoOmega_apply, pow_add, show k + j + 1 = k + (j + 1) by lia]
  ring

/-- Summability of the shifted `gmoOmega` series defining `gmoRho α lam j` for all `α ∈ (0, 1]`,
real `lam`, and `j : ℕ`. -/
theorem summable_gmoOmega_shift {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ) (j : ℕ) :
    Summable (fun k : ℕ ↦ gmoOmega α lam (k + gmoDelta j) j) := by
  rcases j with _ | j
  · exact (hasSum_gmoOmega_shift_zero hα lam).summable
  · exact (hasSum_gmoOmega_shift_succ hα lam j).summable

/-- Equivalence between the shifted index series for `gmoRho α lam j` and summation over the
subtype `{i : ℕ // gmoDelta j ≤ i}` for `α ∈ (0, 1]`. -/
theorem hasSum_gmoOmega_subtype_Ici {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ) (j : ℕ) :
    HasSum (fun i : {i : ℕ // gmoDelta j ≤ i} ↦ gmoOmega α lam i.1 j) (gmoRho α lam j) := by
  let e : ℕ ≃ {i : ℕ // gmoDelta j ≤ i} :=
    { toFun := fun k ↦ ⟨k + gmoDelta j, Nat.le_add_left _ _⟩
      invFun := fun i ↦ i.1 - gmoDelta j
      left_inv := fun k ↦ Nat.add_sub_cancel k (gmoDelta j)
      right_inv := fun i ↦ Subtype.ext (Nat.sub_add_cancel i.2) }
  rw [← e.hasSum_iff, gmoRho_def]
  exact (summable_gmoOmega_shift hα lam j).hasSum

/-- Unshifted `HasSum` over all `i : ℕ` for `gmoRho α lam j`, since `gmoOmega α lam i j = 0` for
`i < gmoDelta j`. -/
theorem hasSum_gmoOmega {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ) (j : ℕ) :
    HasSum (fun i : ℕ ↦ gmoOmega α lam i j) (gmoRho α lam j) := by
  rw [← hasSum_nat_add_iff' (gmoDelta j)]
  have hpre : ∑ i ∈ Finset.range (gmoDelta j), gmoOmega α lam i j = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ gmoOmega_of_gt α lam ?_
    rw [Finset.mem_range, gmoDelta_def] at hi
    split_ifs at hi <;> lia
  rw [hpre, sub_zero, gmoRho_def]
  exact (summable_gmoOmega_shift hα lam j).hasSum

/-- Closed-form evaluation `gmoRho α lam 0 = (lam - α) / α` for `α ∈ (0, 1]`. -/
theorem gmoRho_zero {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ) :
    gmoRho α lam 0 = (lam - α) / α := by
  rw [gmoRho_def]
  exact (hasSum_gmoOmega_shift_zero hα lam).tsum_eq

/-- Closed-form evaluation `gmoRho α lam (j + 1) = (-1) ^ (j + 1) * (lam - α) * (1 - α) ^ j /
α ^ (j + 2)` for `α ∈ (0, 1]` and all `j : ℕ`. -/
theorem gmoRho_succ {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ) (j : ℕ) :
    gmoRho α lam (j + 1) = (-1 : ℝ) ^ (j + 1) * (lam - α) * (1 - α) ^ j / α ^ (j + 2) := by
  rw [gmoRho_def]
  exact (hasSum_gmoOmega_shift_succ hα lam j).tsum_eq

private lemma hasSum_add_two_mul_pow {s : ℝ} (hs : |s| < 1) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) + 2) * s ^ k) ((2 - s) / (1 - s) ^ 2) := by
  have hs_norm : ‖s‖ < 1 := by rwa [Real.norm_eq_abs]
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hs_norm
  have h2 := (hasSum_geometric_of_abs_lt_one hs).mul_left 2
  have hs_ne : 1 - s ≠ 0 := by
    intro h0
    have : s = 1 := by linarith
    rw [this, abs_one] at hs
    exact lt_irrefl 1 hs
  have hval : s / (1 - s) ^ 2 + 2 * (1 - s)⁻¹ = (2 - s) / (1 - s) ^ 2 := by
    field_simp
    ring
  rw [← hval]
  refine (h1.add h2).congr_fun fun k ↦ ?_
  ring

/-- Single-series exponentiated-G `HasSum` expansion of `gmoPdf α lam G g x - expGPdf G g 0 x`
whenever `α ∈ (0, 1]`, `G x ∈ [0, 1]`, and `(1 - α) * G x < α ∨ lam = α`. -/
theorem hasSum_gmoRho_expGPdf {α lam : ℝ} {G g : ℝ → ℝ} {x : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hGx : G x ∈ Set.Icc 0 1) (hconv : (1 - α) * G x < α ∨ lam = α) :
    HasSum (fun j : ℕ ↦ gmoRho α lam j * expGPdf G g j x)
      (gmoPdf α lam G g x - expGPdf G g 0 x) := by
  set u : ℝ := G x
  set d : ℝ := α + (1 - α) * u
  have hd_ne : d ≠ 0 := (gmoDistortion_denom_pos hα hGx).ne'
  have hα_ne : α ≠ 0 := hα.1.ne'
  rcases hconv with hlt | hlam_eq
  · rw [← hasSum_nat_add_iff' 1]
    rw [Finset.sum_range_one, gmoRho_zero hα lam, expGPdf_zero]
    set w : ℝ := -((1 - α) * u / α)
    have hw_abs : |w| < 1 := by
      have hnonneg : 0 ≤ (1 - α) * u / α :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) hGx.1) hα.1.le
      rw [abs_neg, abs_of_nonneg hnonneg, div_lt_one hα.1]
      exact hlt
    have htail := (hasSum_add_two_mul_pow hw_abs).mul_left (-((lam - α) * u * g x / α ^ 2))
    have h1mw : 1 - w = d / α := by
      dsimp [w, d]
      field_simp
      ring
    have h2mw : 2 - w = (2 * α + (1 - α) * u) / α := by
      dsimp [w]
      field_simp
      ring
    have htarget :
        -((lam - α) * u * g x / α ^ 2) * ((2 - w) / (1 - w) ^ 2) =
          gmoPdf α lam G g x - g x - (lam - α) / α * g x := by
      rw [h1mw, h2mw, gmoPdf_apply]
      change -((lam - α) * u * g x / α ^ 2) *
          (((2 * α + (1 - α) * u) / α) / (d / α) ^ 2) =
        ((1 - α) * (1 - lam) * u ^ 2 + 2 * α * (1 - lam) * u + α * lam) * g x / d ^ 2 -
          g x - (lam - α) / α * g x
      field_simp
      dsimp [d]
      ring
    rw [← htarget]
    refine htail.congr_fun fun j ↦ ?_
    rw [gmoRho_succ hα lam j, expGPdf_apply]
    dsimp [w, u]
    have hneg_pow : (-((1 - α) * G x / α)) ^ j =
        (-1 : ℝ) ^ j * (1 - α) ^ j * G x ^ j / α ^ j := by
      rw [neg_eq_neg_one_mul, mul_pow, div_pow, mul_pow, mul_div_assoc']
      ring
    rw [hneg_pow]
    push_cast
    rw [pow_succ (-1 : ℝ) j, pow_succ (G x) j, show j + 2 = j + 1 + 1 from rfl,
      pow_succ α (j + 1), pow_succ α j]
    field_simp
    ring
  · rw [hlam_eq]
    have hzero_rhs : gmoPdf α α G g x - expGPdf G g 0 x = 0 := by
      rw [gmoPdf_apply, expGPdf_zero]
      change ((1 - α) * (1 - α) * u ^ 2 + 2 * α * (1 - α) * u + α * α) * g x / d ^ 2 - g x = 0
      field_simp
      dsimp [d]
      ring
    rw [hzero_rhs]
    simp [gmoRho_self]

/-- Single-series `tsum` expansion `gmoPdf α lam G g x = expGPdf G g 0 x + ∑' j, gmoRho α lam j *
expGPdf G g j x` under `(1 - α) * G x < α ∨ lam = α`. -/
theorem gmoPdf_eq_expGPdf_zero_add_tsum_gmoRho {α lam : ℝ} {G g : ℝ → ℝ} {x : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hGx : G x ∈ Set.Icc 0 1) (hconv : (1 - α) * G x < α ∨ lam = α) :
    gmoPdf α lam G g x = expGPdf G g 0 x + ∑' j : ℕ, gmoRho α lam j * expGPdf G g j x := by
  linarith [(hasSum_gmoRho_expGPdf (g := g) hα hGx hconv).tsum_eq]

private lemma mul_lomaxCdf_lt_alpha_of_half_le {α τ β : ℝ} (hα : α ∈ Set.Icc (1 / 2) 1)
    (hτ : 0 < τ) (hβ : 0 < β) (x : ℝ) :
    (1 - α) * lomaxCdf τ β x < α := by
  have hu_nonneg : 0 ≤ lomaxCdf τ β x := lomaxCdf_nonneg hτ hβ x
  have hu_lt : lomaxCdf τ β x < 1 := lomaxCdf_lt_one hτ hβ x
  have hle : (1 - α) * lomaxCdf τ β x ≤ (1 / 2) * lomaxCdf τ β x :=
    mul_le_mul_of_nonneg_right (by linarith [hα.1]) hu_nonneg
  linarith [hα.1]

/-- Single-series GMOL expansion on `(0, ∞)` when `α ∈ [1 / 2, 1]`, `τ > 0`, and `β > 0`. -/
theorem gmolPdf_eq_lomaxPdf_add_tsum_gmoRho {α : ℝ} (hα : α ∈ Set.Icc (1 / 2) 1) (lam : ℝ)
    {τ β x : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (hx : 0 < x) :
    gmolPdf α lam τ β x =
      τ * β ^ τ / (β + x) ^ (τ + 1) +
        ∑' j : ℕ,
          gmoRho α lam j * (((j : ℝ) + 1) * τ * β ^ τ / (β + x) ^ (τ + 1)) *
            (1 - (β * (β + x)⁻¹) ^ τ) ^ j := by
  have hα_Ioc : α ∈ Set.Ioc 0 1 := ⟨by linarith [hα.1], hα.2⟩
  have hGx : lomaxCdf τ β x ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self (lomaxCdf_mem_Ioo hτ hβ hx)
  have hconv : (1 - α) * lomaxCdf τ β x < α ∨ lam = α :=
    Or.inl (mul_lomaxCdf_lt_alpha_of_half_le hα hτ hβ x)
  rw [gmolPdf_eq_gmoPdf, gmoPdf_eq_expGPdf_zero_add_tsum_gmoRho hα_Ioc hGx hconv, expGPdf_zero,
    lomaxPdf_of_pos hx]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [expGPdf_apply, lomaxPdf_of_pos hx, lomaxCdf_of_pos hx]
  ring

/-- Binomial-expanded single-series GMOL representation on `(0, ∞)` when `α ∈ [1 / 2, 1]`,
`τ > 0`, and `β > 0`. -/
theorem gmolPdf_eq_lomaxPdf_add_tsum_binomial {α : ℝ} (hα : α ∈ Set.Icc (1 / 2) 1) (lam : ℝ)
    {τ β x : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (hx : 0 < x) :
    gmolPdf α lam τ β x =
      τ * β ^ τ / (β + x) ^ (τ + 1) +
        ∑' j : ℕ,
          gmoRho α lam j * (((j : ℝ) + 1) * τ * β ^ τ / (β + x) ^ (τ + 1)) *
            ∑ k ∈ Finset.range (j + 1),
              (-1 : ℝ) ^ k * (j.choose k : ℝ) * ((β * (β + x)⁻¹) ^ τ) ^ k := by
  rw [gmolPdf_eq_lomaxPdf_add_tsum_gmoRho hα lam hτ hβ hx]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [← sum_alternating_choose_pow j ((β * (β + x)⁻¹) ^ τ)]

/-- Sharpness of `(1 - α) * G x < α`: whenever `α ∈ (0, 1]`, `lam ≠ α`, `g x ≠ 0`, `0 ≤ G x`, and
`α ≤ (1 - α) * G x`, the single-series expansion `∑' j, gmoRho α lam j * expGPdf G g j x` fails to
be summable. -/
theorem not_summable_gmoRho_expGPdf_of_le {α lam : ℝ} {G g : ℝ → ℝ} {x : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hlam : lam ≠ α) (hg : g x ≠ 0) (hG : 0 ≤ G x)
    (hle : α ≤ (1 - α) * G x) :
    ¬ Summable (fun j : ℕ ↦ gmoRho α lam j * expGPdf G g j x) := by
  intro hsum
  have hshift : Summable (fun j : ℕ ↦ gmoRho α lam (j + 1) * expGPdf G g (j + 1) x) :=
    (_root_.summable_nat_add_iff 1).mpr hsum
  have htend : Tendsto (fun j : ℕ ↦ |gmoRho α lam (j + 1) * expGPdf G g (j + 1) x|) atTop (𝓝 0) :=
    by simpa only [Real.norm_eq_abs, norm_zero] using hshift.tendsto_atTop_zero.norm
  have hGx_pos : 0 < G x := by
    by_contra! hle0
    have h0 : G x = 0 := le_antisymm hle0 hG
    rw [h0, mul_zero] at hle
    linarith [hα.1]
  set c : ℝ := |lam - α| * G x * |g x| / α ^ 2
  have hc_pos : 0 < c :=
    div_pos (mul_pos (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hlam)) hGx_pos) (abs_pos.mpr hg))
      (sq_pos_of_pos hα.1)
  have hge : ∀ j : ℕ, c ≤ |gmoRho α lam (j + 1) * expGPdf G g (j + 1) x| := by
    intro j
    rw [gmoRho_succ hα lam j, expGPdf_apply]
    have hratio_ge : 1 ≤ (1 - α) * G x / α := (one_le_div hα.1).mpr hle
    have hpow_ge : 1 ≤ ((1 - α) * G x / α) ^ j := one_le_pow₀ hratio_ge
    have hj_ge : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    have hid :
        |(-1 : ℝ) ^ (j + 1) * (lam - α) * (1 - α) ^ j / α ^ (j + 2) *
            ((((j + 1 : ℕ) : ℝ) + 1) * g x * G x ^ (j + 1))| =
          c * ((((j + 1 : ℕ) : ℝ) + 1) * ((1 - α) * G x / α) ^ j) := by
      have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
        abs_pow, abs_of_nonneg h1mα, abs_pow, abs_of_pos hα.1,
        abs_of_pos (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) + 1),
        abs_pow, abs_of_pos hGx_pos]
      dsimp [c]
      rw [div_pow, mul_pow, pow_succ (G x) j, show j + 2 = j + 1 + 1 from rfl,
        pow_succ α (j + 1), pow_succ α j]
      have hα_ne : α ≠ 0 := hα.1.ne'
      field_simp
    rw [hid]
    exact le_mul_of_one_le_right hc_pos.le (one_le_mul_of_one_le_of_one_le hj_ge hpow_ge)
  have hle_zero : c ≤ 0 := ge_of_tendsto' htend hge
  exact hc_pos.not_ge hle_zero

/-- Concrete standing-assumption divergence counterexample at `(α, lam, τ, β, x) =
(1 / 4, 1, 1, 1, 1)`: all GMOL domain hypotheses (`α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, `β > 0`,
`x > 0`) hold, yet `fun j ↦ gmoRho (1 / 4) 1 j * expGPdf (lomaxCdf 1 1) (lomaxPdf 1 1) j 1` is not
summable. -/
theorem not_summable_gmoRho_expGPdf_quarter :
    (1 / 4 : ℝ) ∈ Set.Ioc 0 1 ∧
      (1 : ℝ) ∈ Set.Icc 0 1 ∧
      lomaxCdf 1 1 1 = 1 / 2 ∧
      ¬ Summable (fun j : ℕ ↦ gmoRho (1 / 4) 1 j * expGPdf (lomaxCdf 1 1) (lomaxPdf 1 1) j 1) := by
  have hα : (1 / 4 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hlam : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hcdf : lomaxCdf 1 1 1 = 1 / 2 := by
    rw [lomaxCdf_of_pos zero_lt_one]
    norm_num
  refine ⟨hα, hlam, hcdf, ?_⟩
  refine not_summable_gmoRho_expGPdf_of_le hα (by norm_num)
    (lomaxPdf_pos zero_lt_one zero_lt_one zero_lt_one).ne'
    (lomaxCdf_nonneg zero_lt_one zero_lt_one 1) ?_
  rw [hcdf]
  norm_num

end SingleSeries

/-! ### 4. Linear Lomax mixture representation and expectation transfer -/

section LinearMixture

/-- Closed-form Lomax mixture weights `φ_0 = -(lam - α)` and
`φ_{k+1} = α * (lam - α) * (1 - α) ^ k`, valid across the full parameter range `α ∈ (0, 1]`. -/
def gmolPhi (α lam : ℝ) : ℕ → ℝ
  | 0 => -(lam - α)
  | k + 1 => α * (lam - α) * (1 - α) ^ k

/-- Definitional unfolding of `gmolPhi`. -/
theorem gmolPhi_def (α lam : ℝ) (k : ℕ) :
    gmolPhi α lam k =
      match k with
      | 0 => -(lam - α)
      | k + 1 => α * (lam - α) * (1 - α) ^ k := by
  rfl

/-- Evaluation `gmolPhi α lam 0 = -(lam - α)`. -/
@[simp, grind =]
theorem gmolPhi_zero (α lam : ℝ) : gmolPhi α lam 0 = -(lam - α) := by
  rfl

/-- Evaluation `gmolPhi α lam (k + 1) = α * (lam - α) * (1 - α) ^ k`. -/
@[simp, grind =]
theorem gmolPhi_succ (α lam : ℝ) (k : ℕ) :
    gmolPhi α lam (k + 1) = α * (lam - α) * (1 - α) ^ k := by
  rfl

/-- Along `lam = α`, every closed-form Lomax mixture weight `gmolPhi α α k` vanishes. -/
theorem gmolPhi_self (α : ℝ) (k : ℕ) : gmolPhi α α k = 0 := by
  cases k <;> simp

/-- Geometric bound `|gmolPhi α lam (k + 1)| ≤ |lam - α| * (1 - α) ^ k` for `α ∈ (0, 1]`. -/
theorem abs_gmolPhi_succ_le {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ) (k : ℕ) :
    |gmolPhi α lam (k + 1)| ≤ |lam - α| * (1 - α) ^ k := by
  rw [gmolPhi_succ, abs_mul, abs_mul, abs_of_pos hα.1, abs_pow,
    abs_of_nonneg (sub_nonneg.mpr hα.2)]
  have hpow_nn : 0 ≤ (1 - α) ^ k := pow_nonneg (sub_nonneg.mpr hα.2) k
  calc
    α * |lam - α| * (1 - α) ^ k ≤ 1 * |lam - α| * (1 - α) ^ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα.2 (abs_nonneg _)) hpow_nn
    _ = |lam - α| * (1 - α) ^ k := by ring

/-- Exact zero-sum balance `∑' k, gmolPhi α lam k = 0` (`HasSum (gmolPhi α lam) 0`) for
`α ∈ (0, 1]`, ensuring unit total mass `1 + ∑' k, φ_k = 1` of the Lomax mixture. -/
theorem hasSum_gmolPhi_eq_zero {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ) :
    HasSum (gmolPhi α lam) 0 := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, gmolPhi_zero, sub_neg_eq_add, zero_add]
  have hr : |1 - α| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hα.2)]
    linarith [hα.1]
  have hgeom := (hasSum_geometric_of_abs_lt_one hr).mul_left (α * (lam - α))
  have hval : α * (lam - α) * (1 - (1 - α))⁻¹ = lam - α := by
    rw [show 1 - (1 - α) = α by ring]
    have hα_ne : α ≠ 0 := hα.1.ne'
    field_simp
  rw [hval] at hgeom
  exact hgeom

/-- Summability of `gmolPhi α lam` for `α ∈ (0, 1]` and all real `lam`. -/
theorem summable_gmolPhi {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ) :
    Summable (gmolPhi α lam) :=
  (hasSum_gmolPhi_eq_zero hα lam).summable

/-- Absolute summability of `(k + 1)`-weighted mixture coefficients `|gmolPhi α lam k| * (k + 1)`
for `α ∈ (0, 1]`. -/
theorem summable_abs_gmolPhi_mul_succ {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ) :
    Summable (fun k : ℕ ↦ |gmolPhi α lam k| * ((k : ℝ) + 1)) := by
  rw [← _root_.summable_nat_add_iff 1]
  have hr : |1 - α| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hα.2)]
    linarith [hα.1]
  have hdom : Summable (fun k : ℕ ↦ |lam - α| * (((k : ℝ) + 2) * (1 - α) ^ k)) :=
    (hasSum_add_two_mul_pow hr).summable.mul_left |lam - α|
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hdom
  have hle := abs_gmolPhi_succ_le hα lam k
  have hk_nonneg : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by positivity
  calc
    |gmolPhi α lam (k + 1)| * (((k + 1 : ℕ) : ℝ) + 1)
      ≤ (|lam - α| * (1 - α) ^ k) * (((k + 1 : ℕ) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hle hk_nonneg
    _ = |lam - α| * (((k : ℝ) + 2) * (1 - α) ^ k) := by
        push_cast
        ring

/-- Infinite-series representation `φ_k = ((-1) ^ k / (k + 1)) * ∑' m, (m + k + 1) *
Nat.choose (m + k) k * gmoRho α lam (m + k)` obtained by interchanging summation in the
binomial-expanded single series. -/
def gmolPhiSeries (α lam : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
    ∑' m : ℕ, (((m + k : ℕ) : ℝ) + 1) * (Nat.choose (m + k) k : ℝ) * gmoRho α lam (m + k)

/-- Definitional unfolding of `gmolPhiSeries`. -/
theorem gmolPhiSeries_def (α lam : ℝ) (k : ℕ) :
    gmolPhiSeries α lam k =
      (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
        ∑' m : ℕ, (((m + k : ℕ) : ℝ) + 1) * (Nat.choose (m + k) k : ℝ) * gmoRho α lam (m + k) := by
  rfl

/-- Unconditional closed-form Lomax mixture `HasSum` theorem on the full standing parameter range
`α ∈ (0, 1]`, real `lam`, `τ > 0`, `β > 0`, and all `x : ℝ`. -/
theorem hasSum_gmolPhi_lomaxPdf {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {lam τ β : ℝ} (hτ : 0 < τ)
    (hβ : 0 < β) (x : ℝ) :
    HasSum (fun k : ℕ ↦ gmolPhi α lam k * lomaxPdf (((k : ℝ) + 1) * τ) β x)
      (gmolPdf α lam τ β x - lomaxPdf τ β x) := by
  rcases le_or_gt x 0 with hx | hx
  · simp only [lomaxPdf_of_nonpos hx, gmolPdf_of_nonpos hx, mul_zero, sub_self]
    exact hasSum_zero
  · rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, gmolPhi_zero]
    simp only [Nat.cast_zero, zero_add, one_mul]
    set u : ℝ := lomaxCdf τ β x
    have hu : u ∈ Set.Ioo 0 1 := lomaxCdf_mem_Ioo hτ hβ hx
    set v : ℝ := 1 - u
    have hv_pos : 0 < v := sub_pos.mpr hu.2
    have hv_lt : v < 1 := by dsimp [v]; linarith [hu.1]
    set s : ℝ := (1 - α) * v
    have hs_nonneg : 0 ≤ s := mul_nonneg (sub_nonneg.mpr hα.2) hv_pos.le
    have hs_lt : s < 1 := by
      have hle : s ≤ 1 - α := mul_le_of_le_one_right (sub_nonneg.mpr hα.2) hv_lt.le
      linarith [hα.1]
    have hs_abs : |s| < 1 := by
      rw [abs_of_nonneg hs_nonneg]
      exact hs_lt
    have htail :=
      (hasSum_add_two_mul_pow hs_abs).mul_left (α * (lam - α) * v * lomaxPdf τ β x)
    set d : ℝ := α + (1 - α) * u
    have hd_ne : d ≠ 0 :=
      (gmoDistortion_denom_pos hα (Set.Ioo_subset_Icc_self hu)).ne'
    have h1ms : 1 - s = d := by
      dsimp [s, v, d]
      ring
    have htarget :
        α * (lam - α) * v * lomaxPdf τ β x * ((2 - s) / (1 - s) ^ 2) =
          gmolPdf α lam τ β x - lomaxPdf τ β x - -(lam - α) * lomaxPdf τ β x := by
      rw [h1ms, gmolPdf_eq_gmoPdf, gmoPdf_apply]
      change α * (lam - α) * v * lomaxPdf τ β x * ((2 - s) / d ^ 2) =
        ((1 - α) * (1 - lam) * u ^ 2 + 2 * α * (1 - lam) * u + α * lam) * lomaxPdf τ β x /
          d ^ 2 - lomaxPdf τ β x - -(lam - α) * lomaxPdf τ β x
      field_simp
      dsimp [s, v, d]
      ring
    rw [← htarget]
    refine htail.congr_fun fun k ↦ ?_
    rw [gmolPhi_succ, ← lomaxPdf_mul_one_sub_lomaxCdf_pow hβ τ (k + 1) x]
    dsimp [s, v, u]
    rw [mul_pow, pow_succ (1 - lomaxCdf τ β x) k]
    push_cast
    ring

/-- Unconditional closed-form Lomax mixture `tsum` representation of `gmolPdf α lam τ β x` on the
entire standing domain `α ∈ (0, 1]`, real `lam`, `τ > 0`, `β > 0`, and all `x : ℝ`. -/
theorem gmolPdf_eq_lomaxPdf_add_tsum_gmolPhi {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {lam τ β : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (x : ℝ) :
    gmolPdf α lam τ β x =
      lomaxPdf τ β x + ∑' k : ℕ, gmolPhi α lam k * lomaxPdf (((k : ℝ) + 1) * τ) β x := by
  linarith [(hasSum_gmolPhi_lomaxPdf (lam := lam) hα hτ hβ x).tsum_eq]

private lemma hasSum_gmolPhiSeries_term_of_gt_half {α : ℝ} (hα : α ∈ Set.Ioc (1 / 2) 1)
    (lam : ℝ) (k : ℕ) :
    HasSum
      (fun m : ℕ ↦ (((m + k : ℕ) : ℝ) + 1) * (Nat.choose (m + k) k : ℝ) * gmoRho α lam (m + k))
      ((-1 : ℝ) ^ k * ((k : ℝ) + 1) * gmolPhi α lam k) := by
  have hα_Ioc : α ∈ Set.Ioc 0 1 := ⟨by linarith [hα.1], hα.2⟩
  have hα_pos : 0 < α := hα_Ioc.1
  have hα_ne : α ≠ 0 := hα_pos.ne'
  set z : ℝ := -((1 - α) / α)
  have hz_abs : |z| < 1 := by
    rw [abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hα.2) hα_pos.le), div_lt_one hα_pos]
    linarith [hα.1]
  have hz_norm : ‖z‖ < 1 := by rwa [Real.norm_eq_abs]
  have h1mz : 1 - z = α⁻¹ := by
    dsimp [z]
    field_simp
    ring
  rcases k with _ | n
  · rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    simp only [Nat.add_zero, Nat.cast_zero, zero_add, Nat.choose_zero_right, Nat.cast_one,
      mul_one, one_mul, pow_zero, gmoRho_zero hα_Ioc lam, gmolPhi_zero]
    have htail := (hasSum_add_two_mul_pow hz_abs).mul_left (-((lam - α) / α ^ 2))
    have h2mz : 2 - z = (1 + α) / α := by
      dsimp [z]
      field_simp
      ring
    have hval :
        -((lam - α) / α ^ 2) * ((2 - z) / (1 - z) ^ 2) = -(lam - α) - (lam - α) / α := by
      rw [h1mz, h2mz]
      field_simp
      ring
    rw [← hval]
    refine htail.congr_fun fun m ↦ ?_
    rw [gmoRho_succ hα_Ioc lam m]
    dsimp [z]
    have hpow : (-((1 - α) / α)) ^ m = (-1 : ℝ) ^ m * (1 - α) ^ m / α ^ m := by
      rw [neg_eq_neg_one_mul, mul_pow, div_pow, mul_div_assoc']
    rw [hpow, pow_succ (-1 : ℝ) m, show m + 2 = m + 1 + 1 from rfl, pow_succ α (m + 1),
      pow_succ α m]
    push_cast
    field_simp
    ring
  · have hchoose :=
      (hasSum_choose_mul_geometric_of_norm_lt_one (n + 2) hz_norm).mul_left
        ((-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 2) * (lam - α) * (1 - α) ^ n / α ^ (n + 2))
    have hval :
        (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 2) * (lam - α) * (1 - α) ^ n / α ^ (n + 2) *
            (1 / (1 - z) ^ (n + 2 + 1)) =
          (-1 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) + 1) * gmolPhi α lam (n + 1) := by
      rw [h1mz, inv_pow, one_div, inv_inv, gmolPhi_succ, pow_succ α (n + 2)]
      push_cast
      field_simp
      ring
    rw [← hval]
    refine hchoose.congr_fun fun m ↦ ?_
    have hm_idx : m + (n + 1) = m + n + 1 := by lia
    rw [hm_idx, gmoRho_succ hα_Ioc lam (m + n)]
    have hcomb : (((m + n + 1 + 1 : ℕ) : ℝ) * (Nat.choose (m + n + 1) (n + 1) : ℝ)) =
        ((Nat.choose (m + (n + 2)) (n + 2) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
      have hnat : (m + n + 1 + 1) * Nat.choose (m + n + 1) (n + 1) =
          Nat.choose (m + n + 2) (n + 2) * (n + 2) :=
        Nat.add_one_mul_choose_eq (m + n + 1) (n + 1)
      rw [show m + (n + 2) = m + n + 2 by lia]
      exact_mod_cast hnat
    have hcomb' : (((m + n + 1 : ℕ) : ℝ) + 1) * (Nat.choose (m + n + 1) (n + 1) : ℝ) =
        (Nat.choose (m + (n + 2)) (n + 2) : ℝ) * ((n : ℝ) + 2) := by
      push_cast at hcomb ⊢
      linarith
    rw [hcomb']
    dsimp [z]
    have hpow : (-((1 - α) / α)) ^ m = (-1 : ℝ) ^ m * (1 - α) ^ m / α ^ m := by
      rw [neg_eq_neg_one_mul, mul_pow, div_pow, mul_div_assoc']
    rw [hpow, show m + n + 1 = m + (n + 1) by lia, pow_add (-1 : ℝ) m (n + 1),
      add_comm m n, pow_add (1 - α) n m,
      show n + m + 2 = (n + 2) + m by lia, pow_add α (n + 2) m]
    field_simp

/-- Summability of the series defining `gmolPhiSeries α lam k` whenever `α ∈ (1 / 2, 1]` or
`lam = α`. -/
theorem summable_gmolPhiSeries_term {α lam : ℝ} (h : α ∈ Set.Ioc (1 / 2) 1 ∨ lam = α) (k : ℕ) :
    Summable (fun m : ℕ ↦
      (((m + k : ℕ) : ℝ) + 1) * (Nat.choose (m + k) k : ℝ) * gmoRho α lam (m + k)) := by
  rcases h with hα | rfl
  · exact (hasSum_gmolPhiSeries_term_of_gt_half hα lam k).summable
  · simp [gmoRho_self]

/-- Exact agreement `gmolPhiSeries α lam k = gmolPhi α lam k` on the convergence domain
`1 / 2 < α ≤ 1` (or `lam = α`). -/
theorem gmolPhiSeries_eq_gmolPhi {α lam : ℝ} (hα : α ∈ Set.Ioc 0 1) (h : 1 / 2 < α ∨ lam = α)
    (k : ℕ) :
    gmolPhiSeries α lam k = gmolPhi α lam k := by
  rcases h with hgt | rfl
  · rw [gmolPhiSeries_def, (hasSum_gmolPhiSeries_term_of_gt_half ⟨hgt, hα.2⟩ lam k).tsum_eq]
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc
      (-1 : ℝ) ^ k / ((k : ℝ) + 1) * ((-1 : ℝ) ^ k * ((k : ℝ) + 1) * gmolPhi α lam k)
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (((k : ℝ) + 1) / ((k : ℝ) + 1)) *
            gmolPhi α lam k := by ring
      _ = gmolPhi α lam k := by rw [hsign, div_self hk_ne]; ring
  · simp [gmolPhiSeries_def, gmoRho_self, gmolPhi_self]

/-- Lomax mixture `HasSum` representation in terms of `gmolPhiSeries` when `α ∈ (0, 1]`,
`1 / 2 < α ∨ lam = α`, `τ > 0`, and `β > 0`. -/
theorem hasSum_gmolPhiSeries_lomaxPdf {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (h : 1 / 2 < α ∨ lam = α) (hτ : 0 < τ) (hβ : 0 < β) (x : ℝ) :
    HasSum (fun k : ℕ ↦ gmolPhiSeries α lam k * lomaxPdf (((k : ℝ) + 1) * τ) β x)
      (gmolPdf α lam τ β x - lomaxPdf τ β x) := by
  refine (hasSum_gmolPhi_lomaxPdf hα hτ hβ x).congr_fun fun k ↦ ?_
  rw [gmolPhiSeries_eq_gmolPhi hα h k]

/-- Lomax mixture `tsum` representation in terms of `gmolPhiSeries` when `α ∈ (0, 1]`,
`1 / 2 < α ∨ lam = α`, `τ > 0`, and `β > 0`. -/
theorem gmolPdf_eq_lomaxPdf_add_tsum_gmolPhiSeries {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (h : 1 / 2 < α ∨ lam = α) (hτ : 0 < τ) (hβ : 0 < β) (x : ℝ) :
    gmolPdf α lam τ β x =
      lomaxPdf τ β x +
        ∑' k : ℕ, gmolPhiSeries α lam k * lomaxPdf (((k : ℝ) + 1) * τ) β x := by
  linarith [(hasSum_gmolPhiSeries_lomaxPdf hα h hτ hβ x).tsum_eq]

/-- Sharp divergence of the series defining `gmolPhiSeries α lam k` for every `α ∈ (0, 1 / 2]`,
`lam ≠ α`, and `k : ℕ`. -/
theorem not_summable_gmolPhiSeries_term_of_le_half {α lam : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 2))
    (hlam : lam ≠ α) (k : ℕ) :
    ¬ Summable (fun m : ℕ ↦
      (((m + k : ℕ) : ℝ) + 1) * (Nat.choose (m + k) k : ℝ) * gmoRho α lam (m + k)) := by
  have hα_Ioc : α ∈ Set.Ioc 0 1 := ⟨hα.1, by linarith [hα.2]⟩
  intro hsum
  have hshift : Summable (fun m : ℕ ↦
      (((m + 1 + k : ℕ) : ℝ) + 1) * (Nat.choose (m + 1 + k) k : ℝ) *
        gmoRho α lam (m + 1 + k)) :=
    (_root_.summable_nat_add_iff 1).mpr hsum
  have htend : Tendsto (fun m : ℕ ↦
      |(((m + 1 + k : ℕ) : ℝ) + 1) * (Nat.choose (m + 1 + k) k : ℝ) *
        gmoRho α lam (m + 1 + k)|) atTop (𝓝 0) :=
    by simpa only [Real.norm_eq_abs, norm_zero] using hshift.tendsto_atTop_zero.norm
  set c : ℝ := |lam - α| / α ^ 2
  have hc_pos : 0 < c :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr hlam)) (sq_pos_of_pos hα.1)
  have hge : ∀ m : ℕ,
      c ≤ |(((m + 1 + k : ℕ) : ℝ) + 1) * (Nat.choose (m + 1 + k) k : ℝ) *
        gmoRho α lam (m + 1 + k)| := by
    intro m
    set j : ℕ := m + k
    have hidx : m + 1 + k = j + 1 := by dsimp [j]; lia
    rw [hidx, gmoRho_succ hα_Ioc lam j]
    have hchoose_pos : 1 ≤ Nat.choose (j + 1) k := Nat.choose_pos (by dsimp [j]; lia)
    have hchoose_ge : (1 : ℝ) ≤ (Nat.choose (j + 1) k : ℝ) := by exact_mod_cast hchoose_pos
    have hj_ge : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    have hratio_ge : 1 ≤ (1 - α) / α := (one_le_div hα.1).mpr (by linarith [hα.2])
    have hpow_ge : 1 ≤ ((1 - α) / α) ^ j := one_le_pow₀ hratio_ge
    have hid :
        |(((j + 1 : ℕ) : ℝ) + 1) * (Nat.choose (j + 1) k : ℝ) *
            ((-1 : ℝ) ^ (j + 1) * (lam - α) * (1 - α) ^ j / α ^ (j + 2))| =
          c * ((((j + 1 : ℕ) : ℝ) + 1) * (Nat.choose (j + 1) k : ℝ) *
            ((1 - α) / α) ^ j) := by
      have h1mα : 0 ≤ 1 - α := by linarith [hα.2]
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) + 1),
        abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_of_nonneg h1mα, abs_pow,
        abs_of_pos hα.1]
      dsimp [c]
      rw [div_pow, show j + 2 = j + 1 + 1 from rfl, pow_succ α (j + 1), pow_succ α j]
      have hα_ne : α ≠ 0 := hα.1.ne'
      field_simp
    rw [hid]
    exact le_mul_of_one_le_right hc_pos.le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hj_ge hchoose_ge) hpow_ge)
  exact hc_pos.not_ge (ge_of_tendsto' htend hge)

/-- Concrete standing-assumption divergence witness at `α = 1 / 2`, `lam = 1`, `k = 0`:
`α ∈ (0, 1]` and `lam ∈ [0, 1]` hold, yet the `gmolPhiSeries` summand diverges while the
closed-form Lomax mixture `hasSum_gmolPhi_lomaxPdf` remains unconditionally convergent. -/
theorem not_summable_gmolPhiSeries_half_one :
    (1 / 2 : ℝ) ∈ Set.Ioc 0 1 ∧
      (1 : ℝ) ∈ Set.Icc 0 1 ∧
      ¬ Summable (fun m : ℕ ↦
        (((m + 0 : ℕ) : ℝ) + 1) * (Nat.choose (m + 0) 0 : ℝ) * gmoRho (1 / 2) 1 (m + 0)) ∧
      ∀ {τ β : ℝ}, 0 < τ → 0 < β → ∀ x : ℝ,
        HasSum (fun k : ℕ ↦ gmolPhi (1 / 2) 1 k * lomaxPdf (((k : ℝ) + 1) * τ) β x)
          (gmolPdf (1 / 2) 1 τ β x - lomaxPdf τ β x) := by
  have hα : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨hα, ⟨zero_le_one, le_rfl⟩,
    not_summable_gmolPhiSeries_term_of_le_half ⟨by norm_num, le_rfl⟩ (by norm_num) 0,
    fun hτ hβ x ↦ hasSum_gmolPhi_lomaxPdf hα hτ hβ x⟩

private lemma one_sub_lomaxCdf_mem_Icc {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (x : ℝ) :
    1 - lomaxCdf τ β x ∈ Set.Icc 0 1 :=
  ⟨by linarith [lomaxCdf_lt_one hτ hβ x], by linarith [lomaxCdf_nonneg hτ hβ x]⟩

/-- Dominated-convergence expectation transfer for the Lomax mixture: for any measure `μ` on `ℝ`
and any `h : ℝ → ℝ` such that `fun x ↦ lomaxPdf τ β x * h x` is `μ`-integrable, the weighted
GMOL integrand `fun x ↦ gmolPdf α lam τ β x * h x` is `μ`-integrable and its `μ`-integral expands
as a convergent `gmolPhi`-weighted series of shifted Lomax integrals. -/
theorem hasSum_gmolPhi_integral_lomaxPdf_mul {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ)
    {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) {μ : Measure ℝ} {h : ℝ → ℝ}
    (hint : Integrable (fun x ↦ lomaxPdf τ β x * h x) μ) :
    Integrable (fun x ↦ gmolPdf α lam τ β x * h x) μ ∧
      HasSum
        (fun k : ℕ ↦ gmolPhi α lam k * ∫ x, lomaxPdf (((k : ℝ) + 1) * τ) β x * h x ∂μ)
        ((∫ x, gmolPdf α lam τ β x * h x ∂μ) - ∫ x, lomaxPdf τ β x * h x ∂μ) := by
  let F : ℕ → ℝ → ℝ :=
    fun k x ↦ gmolPhi α lam k * (lomaxPdf (((k : ℝ) + 1) * τ) β x * h x)
  let bound : ℕ → ℝ → ℝ :=
    fun k x ↦ (|gmolPhi α lam k| * ((k : ℝ) + 1)) * ‖lomaxPdf τ β x * h x‖
  have hF_eq : ∀ k x,
      F k x = (gmolPhi α lam k * ((k : ℝ) + 1) * (1 - lomaxCdf τ β x) ^ k) *
        (lomaxPdf τ β x * h x) := by
    intro k x
    dsimp [F]
    rw [← lomaxPdf_mul_one_sub_lomaxCdf_pow hβ τ k x]
    ring
  have hpow_le : ∀ k x, ‖(1 - lomaxCdf τ β x) ^ k‖ ≤ 1 := by
    intro k x
    have hv := one_sub_lomaxCdf_mem_Icc hτ hβ x
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hv.1]
    exact pow_le_one₀ hv.1 hv.2
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) μ := by
    intro k
    rw [funext (hF_eq k)]
    have hcont : Continuous (fun x ↦
        gmolPhi α lam k * ((k : ℝ) + 1) * (1 - lomaxCdf τ β x) ^ k) :=
      continuous_const.mul ((continuous_const.sub (continuous_lomaxCdf hτ hβ)).pow k)
    exact hcont.aestronglyMeasurable.mul hint.aestronglyMeasurable
  have hF_bound_pt : ∀ k x, ‖F k x‖ ≤ bound k x := by
    intro k x
    rw [hF_eq k, norm_mul, norm_mul, norm_mul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    dsimp only [bound]
    rw [← Real.norm_eq_abs (gmolPhi α lam k)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (hpow_le k x)) (norm_nonneg _)
  have hF_bound : ∀ k, ∀ᵐ x ∂μ, ‖F k x‖ ≤ bound k x :=
    fun k ↦ ae_of_all _ (hF_bound_pt k)
  have hsum_coeff : Summable (fun k : ℕ ↦ |gmolPhi α lam k| * ((k : ℝ) + 1)) :=
    summable_abs_gmolPhi_mul_succ hα lam
  have hbound_summable : ∀ᵐ x ∂μ, Summable (fun k ↦ bound k x) :=
    ae_of_all _ fun x ↦ hsum_coeff.mul_right ‖lomaxPdf τ β x * h x‖
  have hbound_int : Integrable (fun x ↦ ∑' k, bound k x) μ := by
    have heq : (fun x ↦ ∑' k, bound k x) =
        fun x ↦ (∑' k, |gmolPhi α lam k| * ((k : ℝ) + 1)) * ‖lomaxPdf τ β x * h x‖ := by
      ext x
      exact tsum_mul_right
    rw [heq]
    exact hint.norm.const_mul _
  have hpt : ∀ x, HasSum (fun k ↦ F k x) ((gmolPdf α lam τ β x - lomaxPdf τ β x) * h x) := by
    intro x
    have h1 := (hasSum_gmolPhi_lomaxPdf (lam := lam) hα hτ hβ x).mul_right (h x)
    refine h1.congr_fun fun k ↦ ?_
    dsimp [F]
    ring
  have hdiff_meas : AEStronglyMeasurable
      (fun x ↦ (gmolPdf α lam τ β x - lomaxPdf τ β x) * h x) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦ hF_meas k)
      (ae_of_all _ fun x ↦ (hpt x).tendsto_sum_nat)
  have hdiff_int : Integrable (fun x ↦ (gmolPdf α lam τ β x - lomaxPdf τ β x) * h x) μ := by
    refine hbound_int.mono' hdiff_meas (ae_of_all _ fun x ↦ ?_)
    have hnorm_sum : Summable (fun k ↦ ‖F k x‖) :=
      (hsum_coeff.mul_right _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hF_bound_pt k x)
    rw [← (hpt x).tsum_eq]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      (Summable.tsum_le_tsum (fun k ↦ hF_bound_pt k x) hnorm_sum (hsum_coeff.mul_right _))
  have hgmol_int : Integrable (fun x ↦ gmolPdf α lam τ β x * h x) μ := by
    have hsum_fn : (fun x ↦ gmolPdf α lam τ β x * h x) =
        (fun x ↦ (gmolPdf α lam τ β x - lomaxPdf τ β x) * h x + lomaxPdf τ β x * h x) := by
      ext x
      ring
    rw [hsum_fn]
    exact hdiff_int.add hint
  have hdom := hasSum_integral_of_dominated_convergence bound hF_meas hF_bound hbound_summable
    hbound_int (ae_of_all _ hpt)
  have hint_sub : ∫ x, (gmolPdf α lam τ β x - lomaxPdf τ β x) * h x ∂μ =
      (∫ x, gmolPdf α lam τ β x * h x ∂μ) - ∫ x, lomaxPdf τ β x * h x ∂μ := by
    have hsub_fn : (fun x ↦ (gmolPdf α lam τ β x - lomaxPdf τ β x) * h x) =
        (fun x ↦ gmolPdf α lam τ β x * h x - lomaxPdf τ β x * h x) := by
      ext x
      ring
    rw [hsub_fn, integral_sub hgmol_int hint]
  rw [hint_sub] at hdom
  refine ⟨hgmol_int, hdom.congr_fun fun k ↦ ?_⟩
  dsimp [F]
  exact (integral_const_mul (gmolPhi α lam k) _).symm

/-- Density-weighted integral expansion `∫ x, gmolPdf α lam τ β x * h x ∂μ =
∫ x, lomaxPdf τ β x * h x ∂μ + ∑' k, gmolPhi α lam k * ∫ x, lomaxPdf ((k + 1) * τ) β x * h x ∂μ`
for any `α ∈ (0, 1]`, `τ > 0`, `β > 0`, and `μ`-integrable `lomaxPdf τ β x * h x`. -/
theorem integral_gmolPdf_mul_eq_add_tsum_gmolPhi {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ)
    {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) {μ : Measure ℝ} {h : ℝ → ℝ}
    (hint : Integrable (fun x ↦ lomaxPdf τ β x * h x) μ) :
    ∫ x, gmolPdf α lam τ β x * h x ∂μ =
      (∫ x, lomaxPdf τ β x * h x ∂μ) +
        ∑' k : ℕ, gmolPhi α lam k * ∫ x, lomaxPdf (((k : ℝ) + 1) * τ) β x * h x ∂μ := by
  linarith [(hasSum_gmolPhi_integral_lomaxPdf_mul hα lam hτ hβ hint).2.tsum_eq]

/-- Measure-level expectation transfer from `lomaxMeasure` to `gmolMeasure`: whenever
`α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, `β > 0`, and `Integrable h (lomaxMeasure τ β)`, `h` is
integrable under `gmolMeasure α lam τ β` and its expectation expands over
`lomaxMeasure (((k : ℝ) + 1) * τ) β`. -/
theorem integral_gmolMeasure_eq_add_tsum_gmolPhi {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) {h : ℝ → ℝ}
    (hint : Integrable h (lomaxMeasure τ β)) :
    Integrable h (gmolMeasure α lam τ β) ∧
      ∫ x, h x ∂gmolMeasure α lam τ β =
        (∫ x, h x ∂lomaxMeasure τ β) +
          ∑' k : ℕ, gmolPhi α lam k * ∫ x, h x ∂lomaxMeasure (((k : ℝ) + 1) * τ) β := by
  have hint_vol : Integrable (fun x ↦ lomaxPdf τ β x * h x) := by
    simpa [smul_eq_mul] using (integrable_lomaxMeasure_iff hτ hβ).mp hint
  obtain ⟨hgmol_vol, hhasSum⟩ := hasSum_gmolPhi_integral_lomaxPdf_mul hα lam hτ hβ hint_vol
  have hgmol_int : Integrable h (gmolMeasure α lam τ β) :=
    (integrable_gmolMeasure_iff hα hlam hτ hβ).mpr (by simpa [smul_eq_mul] using hgmol_vol)
  refine ⟨hgmol_int, ?_⟩
  rw [integral_gmolMeasure_eq hα hlam hτ hβ h, integral_lomaxMeasure_eq hτ hβ h]
  simp only [smul_eq_mul]
  rw [integral_gmolPdf_mul_eq_add_tsum_gmolPhi hα lam hτ hβ hint_vol]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hτk : 0 < ((k : ℝ) + 1) * τ := mul_pos (by positivity) hτ
  rw [integral_lomaxMeasure_eq hτk hβ h]
  simp only [smul_eq_mul]

/-- Joint intended-domain non-vacuity witness at the non-degenerate parameter vector
`(α, lam, τ, β, x) = (3 / 5, 1 / 5, 1 / 2, 4 / 5, 1)`: simultaneously witnesses strict density
positivity and exact convergence of the double series, the `gmoRho` single series, the
`gmolPhiSeries` Lomax mixture, and the closed-form `gmolPhi` Lomax mixture. -/
theorem gmol_linear_representation_nonvacuity :
    (3 / 5 : ℝ) ∈ Set.Ioc (1 / 2) 1 ∧
      (1 / 5 : ℝ) ∈ Set.Icc 0 1 ∧
      0 < gmolPdf (3 / 5) (1 / 5) (1 / 2) (4 / 5) 1 ∧
      gmolPdf (3 / 5) (1 / 5) (1 / 2) (4 / 5) 1 =
        lomaxPdf (1 / 2) (4 / 5) 1 +
          ∑' i : ℕ,
            ∑ j ∈ Finset.range (i + 2),
              gmoOmega (3 / 5) (1 / 5) i j *
                expGPdf (lomaxCdf (1 / 2) (4 / 5)) (lomaxPdf (1 / 2) (4 / 5)) j 1 ∧
      gmolPdf (3 / 5) (1 / 5) (1 / 2) (4 / 5) 1 =
        lomaxPdf (1 / 2) (4 / 5) 1 +
          ∑' k : ℕ,
            gmolPhiSeries (3 / 5) (1 / 5) k * lomaxPdf (((k : ℝ) + 1) * (1 / 2)) (4 / 5) 1 ∧
      gmolPdf (3 / 5) (1 / 5) (1 / 2) (4 / 5) 1 =
        lomaxPdf (1 / 2) (4 / 5) 1 +
          ∑' k : ℕ,
            gmolPhi (3 / 5) (1 / 5) k * lomaxPdf (((k : ℝ) + 1) * (1 / 2)) (4 / 5) 1 := by
  have hα_half : (3 / 5 : ℝ) ∈ Set.Ioc (1 / 2) 1 := ⟨by norm_num, by norm_num⟩
  have hα : (3 / 5 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hlam : (1 / 5 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hτ : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < 4 / 5 := by norm_num
  exact ⟨hα_half, hlam,
    gmolPdf_pos hα hlam hτ hβ zero_lt_one,
    gmolPdf_eq_lomaxPdf_add_tsum_gmoOmega hα (1 / 5) hτ hβ 1,
    gmolPdf_eq_lomaxPdf_add_tsum_gmolPhiSeries hα (Or.inl hα_half.1) hτ hβ 1,
    gmolPdf_eq_lomaxPdf_add_tsum_gmolPhi hα hτ hβ 1⟩

end LinearMixture

end Papers.arxiv_2510_13605
