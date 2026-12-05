module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Christophe Vignat, "Further
   Classes of Series Involving Central Binomial Coefficients", arXiv:2511.00109,
   https://arxiv.org/abs/2511.00109v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2511_00109.IntegralReps

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Papers.arxiv_2511_00109.Basic
import Papers.arxiv_2511_00109.MissingAndPowers
import Papers.arxiv_2511_00109.SquaresAndCubes
import Papers.arxiv_2511_00109.TransformIntegrals

/-!
# Beta-Series Approaches and Shifted Odd-Product Variants

This module formalizes Section 7 of Karl Dilcher and Christophe Vignat, *Further Classes of Series
Involving Central Binomial Coefficients* (`arXiv:2511.00109v1`), developing the Euler Beta
representations of central binomial series, the geometric-series Fubini derivation of `(6.7)`,
the binomial-series derivation via Legendre's duplication formula, the shifted odd-product variants
obtained from $\binom{k - \nu - 1/2}{k}$ and their termwise derivatives, explicit evaluations at
small parameters, and the $(2k + 1)$-weighted squared-denominator series. All theorems in this
module hold under standard Lean axioms.

## Main declarations

* Euler Beta representation and geometric-series Fubini derivation (Subsection 7.1):
  `hasSum_centralBinom_div_linear_eq_gamma_beta`,
  `hasSum_centralBinom_div_linear_eq_meromorphicBetaHalf`,
  `hasSum_centralBinom_div_linear_eq_betaIntegral`,
  `tsum_centralBinom_div_linear_eq_betaIntegral`, `hasSum_inv_linear_sub_geom`,
  `hasSum_tsum_centralBinom_div_pow_eq_meromorphicBetaHalf_via_geom`,
  `hasSum_tsum_centralBinom_div_pow_eq_betaIntegral_via_geom`.
* Half-integer Beta binomial series and duplication identities (Subsection 7.2):
  `hasSum_ringChoose_sub_one_half_div`, `tsum_ringChoose_sub_one_half_div`,
  `hasSum_ringChoose_sub_one_half_div_eq_betaIntegral`,
  `gamma_nat_add_one_half_eq`, `ringChoose_natCast_sub_one_half_eq_gamma`,
  `ringChoose_natCast_sub_one_half_eq_centralBinom`,
  `hasSum_centralBinom_div_linear_eq_betaIntegral_via_choose`.
* Odd-product variants and integer/half-integer specializations (Subsection 7.3):
  `centralBinom_div_oddProd_eq_ringChoose`,
  `hasSum_centralBinom_div_add_mul_oddProd`, `tsum_centralBinom_div_add_mul_oddProd`,
  `hasSum_centralBinom_div_even_mul_oddProd`, `tsum_centralBinom_div_even_mul_oddProd`,
  `hasSum_centralBinom_div_odd_mul_oddProd`, `tsum_centralBinom_div_odd_mul_oddProd`.
* Squared-denominator odd-product variants and special evaluations (Subsection 7.4):
  `hasDerivAt_ringChoose_div_add`, `hasSum_ringChoose_div_add_sq`,
  `hasSum_centralBinom_div_add_sq_mul_oddProd`, `tsum_centralBinom_div_add_sq_mul_oddProd`,
  `hasSum_centralBinom_div_succ_sq_mul_two_mul_sub_one`,
  `tsum_centralBinom_div_succ_sq_mul_two_mul_sub_one`,
  `hasSum_centralBinom_div_succ_sq_mul_oddProd_two`,
  `tsum_centralBinom_div_succ_sq_mul_oddProd_two`.
* Weighted `(2k + 1)` squared-denominator series (Subsection 7.5):
  `ringChoose_natCast_add_one_half_eq_mul`, `ringChoose_natCast_add_one_half`,
  `gamma_neg_one_half`,
  `hasSum_centralBinom_mul_odd_div_add_sq`, `tsum_centralBinom_mul_odd_div_add_sq`,
  `hasSum_centralBinom_mul_odd_div_succ_sq`, `tsum_centralBinom_mul_odd_div_succ_sq`,
  `hasSum_centralBinom_mul_odd_div_even_sq`, `tsum_centralBinom_mul_odd_div_even_sq`.

## Source correspondence

From `further6.tex` (Section 7, `arXiv:2511.00109v1`):

* Subsection 7.1, eq. `(6.10)` and geometric-series derivation of `(6.7)`:
  `hasSum_centralBinom_div_linear_eq_gamma_beta`,
  `hasSum_centralBinom_div_linear_eq_meromorphicBetaHalf`,
  `hasSum_centralBinom_div_linear_eq_betaIntegral`,
  `tsum_centralBinom_div_linear_eq_betaIntegral`, `hasSum_inv_linear_sub_geom`,
  `hasSum_tsum_centralBinom_div_pow_eq_meromorphicBetaHalf_via_geom`,
  `hasSum_tsum_centralBinom_div_pow_eq_betaIntegral_via_geom`.
* Subsection 7.2, eqs. `(6.12)`–`(6.14)` (`(6.11)` is `TransformIntegrals.beta_eq_tsum_choose_div`):
  `hasSum_ringChoose_sub_one_half_div`, `tsum_ringChoose_sub_one_half_div`,
  `hasSum_ringChoose_sub_one_half_div_eq_betaIntegral`,
  `gamma_nat_add_one_half_eq`, `ringChoose_natCast_sub_one_half_eq_gamma`,
  `ringChoose_natCast_sub_one_half_eq_centralBinom`,
  `hasSum_centralBinom_div_linear_eq_betaIntegral_via_choose`.
* Subsection 7.3, eq. `(6.15)` and `cor:6.4` / eqs. `(6.16)`–`(6.17)`:
  `centralBinom_div_oddProd_eq_ringChoose`,
  `hasSum_centralBinom_div_add_mul_oddProd`, `tsum_centralBinom_div_add_mul_oddProd`,
  `hasSum_centralBinom_div_even_mul_oddProd`, `tsum_centralBinom_div_even_mul_oddProd`,
  `hasSum_centralBinom_div_odd_mul_oddProd`, `tsum_centralBinom_div_odd_mul_oddProd`.
* Subsection 7.4, eq. `(6.18)` and Examples 1–2 (`z = 1`, `ν = 1, 2`):
  `hasSum_centralBinom_div_add_sq_mul_oddProd`, `tsum_centralBinom_div_add_sq_mul_oddProd`,
  `hasSum_centralBinom_div_succ_sq_mul_two_mul_sub_one`,
  `tsum_centralBinom_div_succ_sq_mul_two_mul_sub_one`,
  `hasSum_centralBinom_div_succ_sq_mul_oddProd_two`,
  `tsum_centralBinom_div_succ_sq_mul_oddProd_two`.
* Subsection 7.5, `(2k + 1)` binomial series and `z = 1` evaluation:
  `ringChoose_natCast_add_one_half_eq_mul`, `ringChoose_natCast_add_one_half`,
  `gamma_neg_one_half`,
  `hasSum_centralBinom_mul_odd_div_add_sq`, `tsum_centralBinom_mul_odd_div_add_sq`,
  `hasSum_centralBinom_mul_odd_div_succ_sq`, `tsum_centralBinom_mul_odd_div_succ_sq`,
  `hasSum_centralBinom_mul_odd_div_even_sq`, `tsum_centralBinom_mul_odd_div_even_sq`.

## Formalization Notes

In Subsection 7.4 of `further6.tex` (`arXiv:2511.00109v1`), the first example (`z = 1, ν = 1`)
prints `4 log 2 / 3 - 4 / 9`, whereas evaluating `(6.18)` at `z = 1, ν = 1` yields
`-(2 / 3) * (8 / 3 - 2 log 2) = 4 log 2 / 3 - 16 / 9`
(`hasSum_centralBinom_div_succ_sq_mul_two_mul_sub_one`; see `Errata.lean` for the formal
disproof of the printed constant).
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators Nat Real

namespace Papers.arxiv_2511_00109

/-! ### Private Helpers -/

private lemma gamma_one_half_eq_sqrt_pi : Complex.Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
  rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow,
    show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
    ← Complex.ofReal_cpow Real.pi_pos.le (1 / 2 : ℝ)]

private lemma real_hasSum_of_complex' {f : ℕ → ℝ} {s : ℝ} {fc : ℕ → ℂ} {sc : ℂ}
    (hc : HasSum fc sc) (hf : ∀ k, ((f k : ℝ) : ℂ) = fc k) (hs : (s : ℂ) = sc) :
    HasSum f s := by
  refine ((Complex.reCLM.hasSum hc).congr_fun fun k ↦ ?_).trans_eq ?_
  · rw [Complex.reCLM_apply, ← hf k, Complex.ofReal_re]
  · rw [Complex.reCLM_apply, ← hs, Complex.ofReal_re]

private lemma descPochhammer_smeval_eq_prod (r : ℂ) (k : ℕ) :
    (descPochhammer ℤ k).smeval r = ∏ j ∈ Finset.range k, (r - (j : ℂ)) := by
  induction k with
  | zero => rw [descPochhammer_zero, Polynomial.smeval_one, Finset.prod_range_zero]; simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one, ih,
      Finset.prod_range_succ]

private lemma prod_range_reflect_sub (r : ℂ) (k : ℕ) :
    (∏ j ∈ Finset.range k, (r - (j : ℂ))) =
      ∏ i ∈ Finset.range k, (r - (k : ℂ) + 1 + (i : ℂ)) := by
  have h := Finset.prod_range_reflect (fun i : ℕ ↦ r - (k : ℂ) + 1 + (i : ℂ)) k
  refine (Finset.prod_congr rfl fun j hj ↦ ?_).trans h
  have hj_lt : j < k := Finset.mem_range.mp hj
  have hcast : ((k - 1 - j : ℕ) : ℂ) = (k : ℂ) - 1 - (j : ℂ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  ring

private lemma prod_range_nat_sub_half_step (n k : ℕ) :
    ((k : ℂ) - (n : ℂ) - 1 / 2) *
        (∏ i ∈ Finset.range k, ((i : ℂ) - (n : ℂ) - 1 / 2)) =
      (-(n : ℂ) - 1 / 2) *
        (∏ i ∈ Finset.range k, ((i : ℂ) - (n : ℂ) + 1 / 2)) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Finset.prod_range_succ', Finset.prod_range_succ]
    simp only [Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_one]
    have hcongr : (∏ i ∈ Finset.range m, ((i : ℂ) + 1 - (n : ℂ) - 1 / 2)) =
        ∏ i ∈ Finset.range m, ((i : ℂ) - (n : ℂ) + 1 / 2) :=
      Finset.prod_congr rfl fun i _ ↦ by ring
    rw [hcongr]
    ring

private lemma digamma_add_one_complex {w : ℂ} (hw : w ≠ 0) (hw_poles : ∀ n : ℕ, w + (n : ℂ) ≠ 0) :
    Complex.digamma (w + 1) = Complex.digamma w + w⁻¹ := by
  have hne1 : ∀ n : ℕ, (w + 1) + (n : ℂ) ≠ 0 := fun n h ↦
    hw_poles (n + 1) (by push_cast; linear_combination h)
  have hΓw : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero (fun n h ↦ hw_poles n (by
    linear_combination h))
  have hder_lhs : HasDerivAt (fun t : ℂ ↦ Complex.Gamma (t + 1))
      (Complex.Gamma (w + 1) * Complex.digamma (w + 1)) w := by
    have h1 : ∀ n : ℕ, w + 1 ≠ -(n : ℂ) := fun n h ↦ hne1 n (by linear_combination h)
    have hlin : HasDerivAt (fun t : ℂ ↦ t + 1) 1 w := (hasDerivAt_id w).add_const 1
    simpa [Function.comp_def, mul_one] using (hasDerivAt_Gamma_mul_digamma h1).comp w hlin
  have hder_rhs : HasDerivAt (fun t : ℂ ↦ t * Complex.Gamma t)
      (Complex.Gamma w + w * (Complex.Gamma w * Complex.digamma w)) w := by
    have hw_ne : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h ↦ hw_poles n (by linear_combination h)
    exact ((hasDerivAt_id w).fun_mul (hasDerivAt_Gamma_mul_digamma hw_ne)).congr_deriv
      (by dsimp; ring)
  have hev : (fun t : ℂ ↦ t * Complex.Gamma t) =ᶠ[𝓝 w] fun t : ℂ ↦ Complex.Gamma (t + 1) := by
    filter_upwards [isOpen_ne.mem_nhds hw] with t ht
    exact (Complex.Gamma_add_one t ht).symm
  have heq := (hder_lhs.congr_of_eventuallyEq hev).unique hder_rhs
  rw [Complex.Gamma_add_one w hw] at heq
  have hmul : w * Complex.Gamma w * Complex.digamma (w + 1) =
      w * Complex.Gamma w * (Complex.digamma w + w⁻¹) := by
    linear_combination heq + (mul_inv_cancel₀ hw).symm * Complex.Gamma w
  exact mul_left_cancel₀ (mul_ne_zero hw hΓw) hmul

/-! ### Subsection 7.1: Euler Beta Representation `(6.10)` and Geometric Expansion of `(6.7)` -/

/-- **Equation `(6.10)` (meromorphic Gamma-Beta ratio form)**: for all
`z ∈ ℂ \ {-1, -3, -5, ...}`,
$$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (2k + 1 + z)}
  = \frac{1}{2} \frac{\Gamma(\frac{1}{2})\,\Gamma(\frac{z+1}{2})}{\Gamma(\frac{z+2}{2})}.$$ -/
theorem hasSum_centralBinom_div_linear_eq_gamma_beta {z : ℂ}
    (hz : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z)))
      ((1 / 2 : ℂ) *
        (Complex.Gamma (1 / 2) * Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2))) := by
  have h := centralBinom_series_eq_gamma_ratio hz
  have heq :
      (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((z + 1) / 2) /
          Complex.Gamma ((z + 2) / 2) =
        (1 / 2 : ℂ) *
          (Complex.Gamma (1 / 2) * Complex.Gamma ((z + 1) / 2) /
            Complex.Gamma ((z + 2) / 2)) := by
    rw [gamma_one_half_eq_sqrt_pi]
    calc
      (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2)
        = ((1 / 2 : ℂ) * ((Real.sqrt Real.pi : ℂ) * Complex.Gamma ((z + 1) / 2))) /
            Complex.Gamma ((z + 2) / 2) := by
          congr 1; ring
      _ = (1 / 2 : ℂ) *
            ((Real.sqrt Real.pi : ℂ) * Complex.Gamma ((z + 1) / 2) /
              Complex.Gamma ((z + 2) / 2)) := by
          rw [mul_div_assoc]
  exact heq ▸ h

/-- **Equation `(6.10)` (in terms of `meromorphicBetaHalf`)**: for `z ∈ ℂ \ {-1, -3, -5, ...}`,
$$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (2k + 1 + z)}
  = \frac{1}{2} B_{\mathrm{mer}}\!\left(\frac{1}{2}, \frac{z + 1}{2}\right).$$ -/
theorem hasSum_centralBinom_div_linear_eq_meromorphicBetaHalf {z : ℂ}
    (hz : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z)))
      ((1 / 2 : ℂ) * meromorphicBetaHalf (z + 1)) := by
  refine (hasSum_centralBinom_div_linear_eq_gamma_beta hz).trans_eq ?_
  rw [meromorphicBetaHalf_def, show (z + 1 + 1) / 2 = (z + 2) / 2 by ring]

/-- **Equation `(6.10)` (`HasSum` Euler beta integral form)** on `-1 < z.re`:
$$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (2k + 1 + z)}
  = \frac{1}{2} B\left(\frac{1}{2}, \frac{z + 1}{2}\right).$$ -/
theorem hasSum_centralBinom_div_linear_eq_betaIntegral {z : ℂ} (hz : -1 < z.re) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z)))
      ((1 / 2 : ℂ) * Complex.betaIntegral (1 / 2) ((z + 1) / 2)) := by
  have hz_ne : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0 := fun k hk ↦ by
    have hr := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.one_re, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hre : 0 < ((z + 1) / 2).re := by
    rw [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
    linarith
  refine (hasSum_centralBinom_div_linear_eq_gamma_beta hz_ne).trans_eq ?_
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) hre, add_comm (1 / 2 : ℂ),
    show (z + 1) / 2 + 1 / 2 = (z + 2) / 2 by ring]

/-- `tsum` form of **Equation `(6.10)`** on `-1 < z.re`. -/
theorem tsum_centralBinom_div_linear_eq_betaIntegral {z : ℂ} (hz : -1 < z.re) :
    ∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z)) =
      (1 / 2 : ℂ) * Complex.betaIntegral (1 / 2) ((z + 1) / 2) :=
  (hasSum_centralBinom_div_linear_eq_betaIntegral hz).tsum_eq

/-- Geometric-series kernel from Subsection 7.1: for `‖z‖ < ‖2 * k + w‖`,
$$\sum_{p=0}^\infty \frac{z^p}{(2k + w)^{p+1}} = \frac{1}{2k + w - z}.$$ -/
theorem hasSum_inv_linear_sub_geom {w z : ℂ} {k : ℕ} (hk : ‖z‖ < ‖2 * (k : ℂ) + w‖) :
    HasSum (fun p : ℕ ↦ z ^ p / (2 * (k : ℂ) + w) ^ (p + 1)) (1 / (2 * (k : ℂ) + w - z)) := by
  have hden_ne : 2 * (k : ℂ) + w ≠ 0 := norm_pos_iff.mp ((norm_nonneg z).trans_lt hk)
  have hsub_ne : 2 * (k : ℂ) + w - z ≠ 0 := by
    have htri := norm_sub_norm_le (2 * (k : ℂ) + w) z
    exact norm_pos_iff.mp (by linarith)
  have hr : ‖z / (2 * (k : ℂ) + w)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]
    exact hk
  have hg := (hasSum_geometric_of_norm_lt_one hr).mul_left (1 / (2 * (k : ℂ) + w))
  refine (hg.congr_fun fun p ↦ ?_).trans_eq ?_
  · rw [div_pow, pow_succ']; field_simp [hden_ne]
  · have h1r : 1 - z / (2 * (k : ℂ) + w) ≠ 0 := by
      have heq : 1 - z / (2 * (k : ℂ) + w) = (2 * (k : ℂ) + w - z) / (2 * (k : ℂ) + w) := by
        field_simp [hden_ne]
      rw [heq]
      exact div_ne_zero hsub_ne hden_ne
    field_simp [hden_ne, hsub_ne, h1r]

private lemma summable_geom_binomial_prod {w z : ℂ}
    (hz : ∀ k : ℕ, ‖z‖ < ‖2 * (k : ℂ) + w‖) :
    Summable (Function.uncurry fun k p : ℕ ↦
      (Nat.centralBinom k : ℂ) * z ^ p / (4 ^ k * (2 * (k : ℂ) + w) ^ (p + 1))) := by
  let F : ℕ → ℕ → ℂ := fun k p ↦
    (Nat.centralBinom k : ℂ) * z ^ p / (4 ^ k * (2 * (k : ℂ) + w) ^ (p + 1))
  have hrow_hasSum (k : ℕ) :
      HasSum (fun p ↦ ‖F k p‖) (Real.centralBinomHalf k / (‖2 * (k : ℂ) + w‖ - ‖z‖)) := by
    have hk := hz k
    have hden_pos : 0 < ‖2 * (k : ℂ) + w‖ := (norm_nonneg z).trans_lt hk
    have hdiff_pos : 0 < ‖2 * (k : ℂ) + w‖ - ‖z‖ := sub_pos.mpr hk
    let r : ℝ := ‖z‖ / ‖2 * (k : ℂ) + w‖
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := (div_lt_one hden_pos).mpr hk
    have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left
      (Real.centralBinomHalf k / ‖2 * (k : ℂ) + w‖)
    refine (hg.congr_fun fun p ↦ ?_).trans_eq ?_
    · dsimp [F, r]
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_natCast,
        show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num, Real.centralBinomHalf_def, div_pow, pow_succ']
      field_simp [hden_pos.ne']
    · have h1r : 1 - r = (‖2 * (k : ℂ) + w‖ - ‖z‖) / ‖2 * (k : ℂ) + w‖ := by
        dsimp [r]; field_simp [hden_pos.ne']
      rw [h1r]
      field_simp [hden_pos.ne', hdiff_pos.ne']
  let K : ℕ := ⌈‖w‖ + ‖z‖ + 1⌉₊ + 1
  have htail_maj : Summable fun k : ℕ ↦ ((k + K : ℕ) + 1 : ℝ) ^ (-3 / 2 : ℝ) := by
    have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-3 / 2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    exact ((summable_nat_add_iff (K + 1)).mpr hp).congr fun k ↦ by push_cast; ring_nf
  have hcol_summ : Summable fun k : ℕ ↦ ∑' p : ℕ, ‖F k p‖ := by
    rw [← summable_nat_add_iff K]
    refine htail_maj.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [(hrow_hasSum (k + K)).tsum_eq]
    have hk_ge : ‖w‖ + ‖z‖ + 1 ≤ ((k + K : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans (Nat.le_add_left K k))
    have hden_ge : ((k + K : ℕ) : ℝ) + 1 ≤ ‖2 * ((k + K : ℕ) : ℂ) + w‖ - ‖z‖ := by
      have hnat : ‖2 * ((k + K : ℕ) : ℂ)‖ = 2 * ((k + K : ℕ) : ℝ) := by
        have hcast : 2 * ((k + K : ℕ) : ℂ) = (((2 * ((k + K : ℕ) : ℝ) : ℝ) : ℂ)) := by
          push_cast; ring
        rw [hcast, Complex.norm_of_nonneg (by positivity)]
      have htri := norm_sub_norm_le (2 * ((k + K : ℕ) : ℂ)) (-w)
      rw [sub_neg_eq_add, norm_neg, hnat] at htri
      linarith
    have hk1_pos : (0 : ℝ) < ((k + K : ℕ) : ℝ) + 1 := by positivity
    have hnum : Real.centralBinomHalf (k + K) ≤ 1 / Real.sqrt (((k + K : ℕ) : ℝ) + 1) :=
      (Real.centralBinomHalf_le_inv_sqrt _).trans
        (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hk1_pos) (Real.sqrt_le_sqrt (by linarith)))
    calc
      Real.centralBinomHalf (k + K) / (‖2 * ((k + K : ℕ) : ℂ) + w‖ - ‖z‖)
        ≤ (1 / Real.sqrt (((k + K : ℕ) : ℝ) + 1)) / (((k + K : ℕ) : ℝ) + 1) :=
          div_le_div₀ (by positivity) hnum hk1_pos hden_ge
      _ = ((k + K : ℕ) + 1 : ℝ) ^ (-3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, one_div, div_eq_mul_inv, ← Real.rpow_neg hk1_pos.le,
            ← Real.rpow_neg_one, ← Real.rpow_add hk1_pos]
          congr 1; ring
  refine Summable.of_norm ?_
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  exact ⟨fun k ↦ (hrow_hasSum k).summable, hcol_summ⟩

/-- **Subsection 7.1 alternative proof of `(6.7)`** via `(6.10)`, the geometric expansion
`hasSum_inv_linear_sub_geom`, and Fubini's theorem (`meromorphicBetaHalf` form). -/
theorem hasSum_tsum_centralBinom_div_pow_eq_meromorphicBetaHalf_via_geom {w z : ℂ}
    (hz : ∀ k : ℕ, ‖z‖ < ‖2 * (k : ℂ) + w‖) :
    HasSum (fun p : ℕ ↦
        (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + w) ^ (p + 1))) * z ^ p)
      ((1 / 2 : ℂ) * meromorphicBetaHalf (w - z)) := by
  let F : ℕ → ℕ → ℂ := fun k p ↦
    (Nat.centralBinom k : ℂ) * z ^ p / (4 ^ k * (2 * (k : ℂ) + w) ^ (p + 1))
  have hprod : Summable (Function.uncurry F) := summable_geom_binomial_prod hz
  have hsub_ne (k : ℕ) : 2 * (k : ℂ) + w - z ≠ 0 := by
    have htri := norm_sub_norm_le (2 * (k : ℂ) + w) z
    exact norm_pos_iff.mp (by linarith [hz k])
  have hrow_hasSum (k : ℕ) :
      HasSum (F k) ((Nat.centralBinom k : ℂ) / (4 ^ k * (2 * (k : ℂ) + w - z))) := by
    have hg := (hasSum_inv_linear_sub_geom (hz k)).mul_left ((Nat.centralBinom k : ℂ) / 4 ^ k)
    have hrhs : ((Nat.centralBinom k : ℂ) / 4 ^ k) * (1 / (2 * (k : ℂ) + w - z)) =
        (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * (k : ℂ) + w - z)) := by
      rw [div_mul_div_comm, mul_one]
    exact hrhs ▸ hg.congr_fun fun p ↦ by dsimp [F]; rw [div_mul_div_comm]
  have hrow (k : ℕ) : Summable (F k) := (hrow_hasSum k).summable
  have hcol (p : ℕ) : Summable (fun k : ℕ ↦ F k p) := hprod.prod_symm.prod_factor p
  have h2 : HasSum (fun p : ℕ ↦ ∑' k : ℕ, F k p) (∑' p : ℕ, ∑' k : ℕ, F k p) :=
    (hprod.prod_symm.hasSum.prod_fiberwise fun p ↦ (hcol p).hasSum).summable.hasSum
  have hcomm : (∑' p : ℕ, ∑' k : ℕ, F k p) = ∑' k : ℕ, ∑' p : ℕ, F k p :=
    hprod.tsum_comm' hrow hcol
  have hrow_tsum : (∑' k : ℕ, ∑' p : ℕ, F k p) =
      ∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * (k : ℂ) + w - z)) :=
    tsum_congr fun k ↦ (hrow_hasSum k).tsum_eq
  have hz_ne : ∀ k : ℕ, 2 * (k : ℂ) + 1 + (w - z - 1) ≠ 0 := fun k hk ↦
    hsub_ne k (by linear_combination hk)
  have h610 : (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * (k : ℂ) + w - z))) =
      (1 / 2 : ℂ) * meromorphicBetaHalf (w - z) := by
    have h := (hasSum_centralBinom_div_linear_eq_meromorphicBetaHalf hz_ne).tsum_eq
    rw [show (w - z - 1) + 1 = w - z by ring] at h
    refine (tsum_congr fun k ↦ ?_).trans h
    rw [show 2 * (k : ℂ) + 1 + (w - z - 1) = 2 * (k : ℂ) + w - z by ring]
  have heq : (∑' p : ℕ, ∑' k : ℕ, F k p) = (1 / 2 : ℂ) * meromorphicBetaHalf (w - z) :=
    hcomm.trans (hrow_tsum.trans h610)
  refine heq ▸ h2.congr_fun fun p ↦ ?_
  rw [← tsum_mul_right]
  exact tsum_congr fun k ↦ by dsimp [F]; ring

/-- **Subsection 7.1 alternative proof of `(6.7)`** in `Complex.betaIntegral` form on
`0 < (w - z).re`. -/
theorem hasSum_tsum_centralBinom_div_pow_eq_betaIntegral_via_geom {w z : ℂ}
    (hz : ∀ k : ℕ, ‖z‖ < ‖2 * (k : ℂ) + w‖) (hwz : 0 < (w - z).re) :
    HasSum (fun p : ℕ ↦
        (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + w) ^ (p + 1))) * z ^ p)
      ((1 / 2 : ℂ) * Complex.betaIntegral (1 / 2) ((w - z) / 2)) := by
  simpa only [meromorphicBetaHalf_eq_betaIntegral hwz] using
    hasSum_tsum_centralBinom_div_pow_eq_meromorphicBetaHalf_via_geom hz

/-! ### Subsection 7.2: Beta Binomial Series `(6.12)`–`(6.14)` and Duplication Formula -/

/-- **Equation `(6.12)`** (general domain `ℂ \ {0, -2, -4, ...}`):
$$\sum_{k=0}^\infty \binom{k - \frac{1}{2}}{k} \frac{1}{w + 2k}
  = \frac{1}{2} \frac{\Gamma(\frac{1}{2})\,\Gamma(\frac{w}{2})}{\Gamma(\frac{w+1}{2})}.$$ -/
theorem hasSum_ringChoose_sub_one_half_div {w : ℂ} (hw : ∀ k : ℕ, 2 * (k : ℂ) + w ≠ 0) :
    HasSum (fun k : ℕ ↦ Ring.choose ((k : ℂ) - 1 / 2) k / (w + 2 * k))
      ((1 / 2 : ℂ) *
        (Complex.Gamma (1 / 2) * Complex.Gamma (w / 2) / Complex.Gamma ((w + 1) / 2))) := by
  have hw2 : ∀ k : ℕ, w / 2 + (k : ℂ) ≠ 0 := fun k hk ↦ hw k (by linear_combination 2 * hk)
  have h := (beta_eq_tsum_choose_div (x := (1 / 2 : ℂ)) (y := w / 2) (by norm_num) hw2).mul_left
    (1 / 2 : ℂ)
  refine (h.congr_fun fun k ↦ ?_).trans_eq ?_
  · field_simp
  · rw [add_comm (1 / 2 : ℂ) (w / 2), show (w / 2 + 1 / 2 : ℂ) = (w + 1) / 2 by ring]

/-- `tsum` form of **Equation `(6.12)`**. -/
theorem tsum_ringChoose_sub_one_half_div {w : ℂ} (hw : ∀ k : ℕ, 2 * (k : ℂ) + w ≠ 0) :
    ∑' k : ℕ, Ring.choose ((k : ℂ) - 1 / 2) k / (w + 2 * k) =
      (1 / 2 : ℂ) *
        (Complex.Gamma (1 / 2) * Complex.Gamma (w / 2) / Complex.Gamma ((w + 1) / 2)) :=
  (hasSum_ringChoose_sub_one_half_div hw).tsum_eq

/-- **Equation `(6.12)`** in `Complex.betaIntegral` form on `0 < w.re`. -/
theorem hasSum_ringChoose_sub_one_half_div_eq_betaIntegral {w : ℂ} (hw : 0 < w.re) :
    HasSum (fun k : ℕ ↦ Ring.choose ((k : ℂ) - 1 / 2) k / (w + 2 * k))
      ((1 / 2 : ℂ) * Complex.betaIntegral (1 / 2) (w / 2)) := by
  have hw_ne : ∀ k : ℕ, 2 * (k : ℂ) + w ≠ 0 := fun k hk ↦ by
    have hr := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hw2 : 0 < (w / 2).re := by rw [Complex.div_ofNat_re]; exact half_pos hw
  refine (hasSum_ringChoose_sub_one_half_div hw_ne).trans_eq ?_
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) hw2, add_comm (1 / 2 : ℂ),
    show w / 2 + 1 / 2 = (w + 1) / 2 by ring]

/-- **Equation `(6.13)`** derived from Legendre's duplication formula `(2.1)` at `z = k + 1/2`:
$$\Gamma(k + \tfrac{1}{2}) = \frac{\Gamma(2k + 1)\sqrt{\pi}}{\Gamma(k + 1)\, 4^k}.$$ -/
theorem gamma_nat_add_one_half_eq (k : ℕ) :
    Complex.Gamma ((k : ℂ) + 1 / 2) =
      Complex.Gamma (2 * (k : ℂ) + 1) * (Real.sqrt Real.pi : ℂ) /
        (Complex.Gamma ((k : ℂ) + 1) * (4 : ℂ) ^ k) := by
  have hdup := gamma_duplication_complex ((k : ℂ) + 1 / 2)
  have h2z : 2 * ((k : ℂ) + 1 / 2) = 2 * (k : ℂ) + 1 := by ring
  have hadd : ((k : ℂ) + 1 / 2) + 1 / 2 = (k : ℂ) + 1 := by ring
  have hpi : (Real.pi : ℂ) ^ (-1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℂ))⁻¹ := by
    rw [show (-1 / 2 : ℂ) = ↑(-1 / 2 : ℝ) by norm_num,
      ← Complex.ofReal_cpow Real.pi_pos.le, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow, Complex.ofReal_inv]
  have h2pow : (2 : ℂ) ^ (2 * ((k : ℂ) + 1 / 2) - 1) = (4 : ℂ) ^ k := by
    rw [show 2 * ((k : ℂ) + 1 / 2) - 1 = ((2 * k : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast, pow_mul]
    norm_num
  have hGk1 : Complex.Gamma ((k : ℂ) + 1) ≠ 0 := by
    rw [Complex.Gamma_nat_eq_factorial]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  rw [h2pow, h2z, hadd, hpi] at hdup
  have hdup' := congrArg ((Real.sqrt Real.pi : ℂ) * ·) hdup
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul] at hdup'
  rw [eq_div_iff (mul_ne_zero hGk1 (pow_ne_zero k (by norm_num : (4 : ℂ) ≠ 0)))]
  linear_combination -hdup'

/-- First equality in **Equation `(6.14)`**:
$$\binom{k - \frac{1}{2}}{k} = \frac{\Gamma(k + \frac{1}{2})}{\Gamma(\frac{1}{2})\,\Gamma(k + 1)}.
$$ -/
theorem ringChoose_natCast_sub_one_half_eq_gamma (k : ℕ) :
    Ring.choose ((k : ℂ) - 1 / 2) k =
      Complex.Gamma ((k : ℂ) + 1 / 2) /
        (Complex.Gamma (1 / 2) * Complex.Gamma ((k : ℂ) + 1)) := by
  induction k with
  | zero =>
    have hG : Complex.Gamma (1 / 2 : ℂ) ≠ 0 := by
      rw [gamma_one_half_eq_sqrt_pi]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    simp only [Nat.cast_zero, zero_sub, zero_add, Ring.choose_zero_right, Complex.Gamma_one,
      mul_one, div_self hG]
  | succ k ih =>
    have hchoose : Ring.choose (((k + 1 : ℕ) : ℂ) - 1 / 2) (k + 1) =
        (((k : ℂ) + 1 / 2) / ((k : ℂ) + 1)) * Ring.choose ((k : ℂ) - 1 / 2) k := by
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_smeval_eq_prod,
        descPochhammer_smeval_eq_prod, prod_range_reflect_sub, prod_range_reflect_sub]
      have hprod_eq :
          (∏ i ∈ Finset.range (k + 1), ((((k + 1 : ℕ) : ℂ) - 1 / 2 - (k + 1 : ℕ) + 1 + (i : ℂ)))) =
            ((k : ℂ) + 1 / 2) *
              ∏ i ∈ Finset.range k, (((k : ℂ) - 1 / 2 - (k : ℂ) + 1 + (i : ℂ))) := by
        rw [Finset.prod_range_succ, mul_comm]
        congr 1
        · push_cast; ring
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          push_cast; ring
      rw [hprod_eq, Nat.factorial_succ]
      push_cast
      have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      simp only [smul_eq_mul]
      field_simp [hk1, hkfac]
    have hGk_ne : (k : ℂ) + 1 / 2 ≠ 0 := by
      intro h; have hr := congrArg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.zero_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk1_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hG12_ne : Complex.Gamma (1 / 2 : ℂ) ≠ 0 := by
      rw [gamma_one_half_eq_sqrt_pi]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    have hGk1_ne : Complex.Gamma ((k : ℂ) + 1) ≠ 0 := by
      rw [Complex.Gamma_nat_eq_factorial]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hchoose, ih, Nat.cast_succ, show ((k : ℂ) + 1 + 1 / 2) = ((k : ℂ) + 1 / 2) + 1 by ring,
      Complex.Gamma_add_one _ hGk_ne, Complex.Gamma_add_one _ hk1_ne]
    field_simp [hk1_ne, hG12_ne, hGk1_ne]

/-- Second equality in **Equation `(6.14)`** via `(6.13)`:
$$\binom{k - \frac{1}{2}}{k} = \frac{1}{4^k}\binom{2k}{k}.$$ -/
theorem ringChoose_natCast_sub_one_half_eq_centralBinom (k : ℕ) :
    Ring.choose ((k : ℂ) - 1 / 2) k = (Nat.centralBinom k : ℂ) / (4 : ℂ) ^ k := by
  rw [ringChoose_natCast_sub_one_half_eq_gamma, gamma_nat_add_one_half_eq,
    gamma_one_half_eq_sqrt_pi,
    show 2 * (k : ℂ) + 1 = ((2 * k : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial (2 * k), Complex.Gamma_nat_eq_factorial k]
  have hnat : Nat.centralBinom k * k.factorial * k.factorial = (2 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left k zero_lt_two)
    rwa [show 2 * k - k = k by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  have hc : (Nat.centralBinom k : ℂ) * (k.factorial : ℂ) * (k.factorial : ℂ) =
      ((2 * k).factorial : ℂ) := by exact_mod_cast hnat
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← hc]
  field_simp [hsqrt, hkfac, pow_ne_zero k (by norm_num : (4 : ℂ) ≠ 0)]

/-- Re-derivation of `(6.10)` directly from `(6.12)` and `(6.14)` without integral
representations (`0 < (z + 1).re`). -/
theorem hasSum_centralBinom_div_linear_eq_betaIntegral_via_choose {z : ℂ} (hz : -1 < z.re) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z)))
      ((1 / 2 : ℂ) * Complex.betaIntegral (1 / 2) ((z + 1) / 2)) := by
  have hz1 : 0 < (z + 1).re := by
    rw [Complex.add_re, Complex.one_re]; linarith
  refine (hasSum_ringChoose_sub_one_half_div_eq_betaIntegral hz1).congr_fun fun k ↦ ?_
  rw [ringChoose_natCast_sub_one_half_eq_centralBinom, div_div]
  congr 1; ring

/-! ### Subsection 7.3: Odd-Product Variants `(6.15)` and Corollary 6.4 (`(6.16)`–`(6.17)`) -/

private lemma ringChoose_natCast_sub_nat_add_half_succ (n k : ℕ) :
    (2 * (k : ℂ) - 2 * (n : ℂ) - 1) * Ring.choose ((k : ℂ) - ((n + 1 : ℕ) : ℂ) - 1 / 2) k =
      -(2 * (n : ℂ) + 1) * Ring.choose ((k : ℂ) - (n : ℂ) - 1 / 2) k := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_smeval_eq_prod,
    descPochhammer_smeval_eq_prod, prod_range_reflect_sub, prod_range_reflect_sub]
  have h1 : (∏ i ∈ Finset.range k, ((k : ℂ) - ((n + 1 : ℕ) : ℂ) - 1 / 2 - (k : ℂ) + 1 + (i : ℂ))) =
      ∏ i ∈ Finset.range k, ((i : ℂ) - (n : ℂ) - 1 / 2) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    push_cast; ring
  have h2 : (∏ i ∈ Finset.range k, ((k : ℂ) - (n : ℂ) - 1 / 2 - (k : ℂ) + 1 + (i : ℂ))) =
      ∏ i ∈ Finset.range k, ((i : ℂ) - (n : ℂ) + 1 / 2) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [h1, h2]
  simp only [smul_eq_mul]
  have hstep := prod_range_nat_sub_half_step n k
  linear_combination 2 * (k.factorial : ℂ)⁻¹ * hstep

/-- Closed algebraic relation between `(2k choose k) / (4^k (2k-1)⋯(2k-2ν+1))` and
`Ring.choose (k - (ν + 1/2)) k` for every `ν k : ℕ`. -/
theorem centralBinom_div_oddProd_eq_ringChoose (ν k : ℕ) :
    (Nat.centralBinom k : ℂ) /
        (4 ^ k * ∏ j ∈ Finset.range ν, (2 * (k : ℂ) - 2 * (j : ℂ) - 1)) =
      ((-1 : ℂ) ^ ν * 2 ^ ν * (ν.factorial : ℂ) / ((2 * ν).factorial : ℂ)) *
        Ring.choose ((k : ℂ) - ((ν : ℂ) + 1 / 2)) k := by
  induction ν with
  | zero =>
    simp only [Finset.prod_range_zero, mul_one, pow_zero, Nat.factorial_zero, Nat.mul_zero,
      Nat.cast_one, div_one, one_mul, Nat.cast_zero, zero_add]
    exact (ringChoose_natCast_sub_one_half_eq_centralBinom k).symm
  | succ ν ih =>
    have hfac2 : ((2 * (ν + 1)).factorial : ℂ) =
        (2 * (ν : ℂ) + 2) * (2 * (ν : ℂ) + 1) * ((2 * ν).factorial : ℂ) := by
      rw [show 2 * (ν + 1) = (2 * ν + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac1 : ((ν + 1).factorial : ℂ) = ((ν : ℂ) + 1) * (ν.factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hodd_ne : 2 * (k : ℂ) - 2 * (ν : ℂ) - 1 ≠ 0 := by
      intro h
      have hr := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.natCast_re, Complex.one_re, Complex.zero_re] at hr
      have hZ : 2 * (k : ℤ) - 2 * (ν : ℤ) - 1 = 0 := by
        exact_mod_cast (by linarith : 2 * (k : ℝ) - 2 * (ν : ℝ) - 1 = 0)
      omega
    have h2n1_ne : 2 * (ν : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * (ν : ℝ) + 1).ne'
    have h2n2_ne : 2 * (ν : ℂ) + 2 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * (ν : ℝ) + 2).ne'
    have h2fac_ne : ((2 * ν).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hstep := ringChoose_natCast_sub_nat_add_half_succ ν k
    push_cast at hstep
    rw [show (k : ℂ) - ((ν : ℂ) + 1) - 1 / 2 = (k : ℂ) - (((ν : ℂ) + 1) + 1 / 2) by ring,
      show (k : ℂ) - (ν : ℂ) - 1 / 2 = (k : ℂ) - ((ν : ℂ) + 1 / 2) by ring] at hstep
    set c₁ : ℂ := Ring.choose ((k : ℂ) - (((ν : ℂ) + 1) + 1 / 2)) k
    set c₀ : ℂ := Ring.choose ((k : ℂ) - ((ν : ℂ) + 1 / 2)) k
    have hstep_c : (2 * (k : ℂ) - 2 * (ν : ℂ) - 1) * c₁ = -(2 * (ν : ℂ) + 1) * c₀ := hstep
    have hc : c₀ / (2 * (k : ℂ) - 2 * (ν : ℂ) - 1) = -(c₁ / (2 * (ν : ℂ) + 1)) := by
      rw [← neg_div, div_eq_div_iff hodd_ne h2n1_ne]
      linear_combination hstep_c
    rw [Finset.prod_range_succ,
      show 4 ^ k * ((∏ j ∈ Finset.range ν, (2 * (k : ℂ) - 2 * (j : ℂ) - 1)) *
        (2 * (k : ℂ) - 2 * (ν : ℂ) - 1)) =
        (4 ^ k * ∏ j ∈ Finset.range ν, (2 * (k : ℂ) - 2 * (j : ℂ) - 1)) *
          (2 * (k : ℂ) - 2 * (ν : ℂ) - 1) by ring,
      ← div_div, ih, hfac2, hfac1, pow_succ, pow_succ, Nat.cast_succ]
    calc
      ((-1 : ℂ) ^ ν * 2 ^ ν * (ν.factorial : ℂ) / ((2 * ν).factorial : ℂ) * c₀) /
          (2 * (k : ℂ) - 2 * (ν : ℂ) - 1)
        = ((-1 : ℂ) ^ ν * 2 ^ ν * (ν.factorial : ℂ) / ((2 * ν).factorial : ℂ)) *
            (c₀ / (2 * (k : ℂ) - 2 * (ν : ℂ) - 1)) := by rw [mul_div_assoc]
      _ = ((-1 : ℂ) ^ ν * 2 ^ ν * (ν.factorial : ℂ) / ((2 * ν).factorial : ℂ)) *
            (-(c₁ / (2 * (ν : ℂ) + 1))) := by rw [hc]
      _ = ((-1 : ℂ) ^ ν * (-1) * (2 ^ ν * 2) * (((ν : ℂ) + 1) * (ν.factorial : ℂ)) /
            ((2 * (ν : ℂ) + 2) * (2 * (ν : ℂ) + 1) * ((2 * ν).factorial : ℂ))) * c₁ := by
          field_simp [h2n1_ne, h2n2_ne, h2fac_ne]

/-- **Equation `(6.15)` (`HasSum` form)**: for all `ν : ℕ` and `z : ℂ` away from the poles of
`Complex.Gamma z` (`∀ k : ℕ, z + k ≠ 0`),
$$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (k + z)}
    \frac{1}{(2k - 1)(2k - 3)\cdots(2k - 2\nu + 1)}
  = (-1)^\nu \frac{2^\nu \nu!}{(2\nu)!}
    \frac{\Gamma(\nu + \frac{1}{2})\,\Gamma(z)}{\Gamma(\nu + \frac{1}{2} + z)}.$$ -/
theorem hasSum_centralBinom_div_add_mul_oddProd (ν : ℕ) {z : ℂ}
    (hz : ∀ k : ℕ, z + (k : ℂ) ≠ 0) :
    HasSum
      (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) /
        (4 ^ k * (k + z) * ∏ j ∈ Finset.range ν, (2 * (k : ℂ) - 2 * (j : ℂ) - 1)))
      ((-1 : ℂ) ^ ν * 2 ^ ν * (ν.factorial : ℂ) / ((2 * ν).factorial : ℂ) *
        (Complex.Gamma ((ν : ℂ) + 1 / 2) * Complex.Gamma z /
          Complex.Gamma ((ν : ℂ) + 1 / 2 + z))) := by
  have hx_re : 0 < ((ν : ℂ) + 1 / 2).re := by
    rw [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re]
    linarith [Nat.cast_nonneg (α := ℝ) ν]
  have hbeta := (beta_eq_tsum_choose_div hx_re hz).mul_left
    ((-1 : ℂ) ^ ν * 2 ^ ν * (ν.factorial : ℂ) / ((2 * ν).factorial : ℂ))
  refine hbeta.congr_fun fun k ↦ ?_
  have hcb := centralBinom_div_oddProd_eq_ringChoose ν k
  calc
    (Nat.centralBinom k : ℂ) /
        (4 ^ k * (k + z) * ∏ j ∈ Finset.range ν, (2 * (k : ℂ) - 2 * (j : ℂ) - 1))
      = (Nat.centralBinom k : ℂ) /
          (4 ^ k * ∏ j ∈ Finset.range ν, (2 * (k : ℂ) - 2 * (j : ℂ) - 1)) / ((k : ℂ) + z) := by
        rw [div_div, mul_right_comm ((4 : ℂ) ^ k)]
    _ = ((-1 : ℂ) ^ ν * 2 ^ ν * (ν.factorial : ℂ) / ((2 * ν).factorial : ℂ) *
          Ring.choose ((k : ℂ) - ((ν : ℂ) + 1 / 2)) k) / ((k : ℂ) + z) := by
        rw [hcb]
    _ = (-1 : ℂ) ^ ν * 2 ^ ν * (ν.factorial : ℂ) / ((2 * ν).factorial : ℂ) *
          (Ring.choose ((k : ℂ) - ((ν : ℂ) + 1 / 2)) k / (z + k)) := by
        rw [add_comm z (k : ℂ), mul_div_assoc]

/-- `tsum` form of **Equation `(6.15)`**. -/
theorem tsum_centralBinom_div_add_mul_oddProd (ν : ℕ) {z : ℂ}
    (hz : ∀ k : ℕ, z + (k : ℂ) ≠ 0) :
    ∑' k : ℕ, (Nat.centralBinom k : ℂ) /
        (4 ^ k * (k + z) * ∏ j ∈ Finset.range ν, (2 * (k : ℂ) - 2 * (j : ℂ) - 1)) =
      (-1 : ℂ) ^ ν * 2 ^ ν * (ν.factorial : ℂ) / ((2 * ν).factorial : ℂ) *
        (Complex.Gamma ((ν : ℂ) + 1 / 2) * Complex.Gamma z /
          Complex.Gamma ((ν : ℂ) + 1 / 2 + z)) :=
  (hasSum_centralBinom_div_add_mul_oddProd ν hz).tsum_eq

/-- **Corollary 6.4 (`(6.16)`, `HasSum` form)**: for all `ν : ℕ` and `m ≥ 1`,
$$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (2k + 2m)}
    \frac{1}{(2k - 1)(2k - 3)\cdots(2k - 2\nu + 1)}
  = (-1)^\nu 2^{2m + \nu - 1} \frac{(m - 1)!\,(m + \nu)!}{(2m + 2\nu)!}.$$ -/
theorem hasSum_centralBinom_div_even_mul_oddProd (ν : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    HasSum
      (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) /
        (4 ^ k * (2 * (k : ℝ) + 2 * (m : ℝ)) *
          ∏ j ∈ Finset.range ν, (2 * (k : ℝ) - 2 * (j : ℝ) - 1)))
      ((-1 : ℝ) ^ ν * 2 ^ (2 * m + ν - 1) * ((m - 1).factorial : ℝ) *
        ((m + ν).factorial : ℝ) / ((2 * m + 2 * ν).factorial : ℝ)) := by
  have hz : ∀ k : ℕ, (m : ℂ) + (k : ℂ) ≠ 0 := fun k h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hr
    have hmR : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc := (hasSum_centralBinom_div_add_mul_oddProd ν hz).mul_left (1 / 2 : ℂ)
  have hrhs_c :
      (1 / 2 : ℂ) * ((-1 : ℂ) ^ ν * 2 ^ ν * (ν.factorial : ℂ) / ((2 * ν).factorial : ℂ) *
          (Complex.Gamma ((ν : ℂ) + 1 / 2) * Complex.Gamma (m : ℂ) /
            Complex.Gamma ((ν : ℂ) + 1 / 2 + (m : ℂ)))) =
        (((-1 : ℝ) ^ ν * 2 ^ (2 * m + ν - 1) * ((m - 1).factorial : ℝ) *
          ((m + ν).factorial : ℝ) / ((2 * m + 2 * ν).factorial : ℝ) : ℝ) : ℂ) := by
    rw [show (ν : ℂ) + 1 / 2 + (m : ℂ) = ((m + ν : ℕ) : ℂ) + 1 / 2 by push_cast; ring,
      Gamma_nat_add_one_half ν, Gamma_nat_add_one_half (m + ν),
      show (m : ℂ) = ((m - 1 : ℕ) : ℂ) + 1 by rw [Nat.cast_sub hm, Nat.cast_one]; ring,
      Complex.Gamma_nat_eq_factorial (m - 1)]
    have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    have hfacnu : (ν.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2nu : ((2 * ν).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfacmnu : ((m + ν).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2mnu : ((2 * (m + ν)).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4pow_mnu : (4 : ℂ) ^ (m + ν) = 2 * (2 : ℂ) ^ (2 * m + ν - 1) * (2 : ℂ) ^ ν := by
      have h1 : (4 : ℂ) ^ (m + ν) = (2 : ℂ) ^ (2 * (m + ν)) := by rw [pow_mul]; norm_num
      have h2 : 2 * (m + ν) = 1 + (2 * m + ν - 1) + ν := by omega
      rw [h1, h2, pow_add, pow_add, pow_one]
    have h4pow_nu : (4 : ℂ) ^ ν = (2 : ℂ) ^ ν * (2 : ℂ) ^ ν := by
      rw [← mul_pow]; norm_num
    push_cast
    rw [show 2 * (m + ν) = 2 * m + 2 * ν by omega] at hfac2mnu ⊢
    field_simp [hsqrt, hfacnu, hfac2nu, hfacmnu, hfac2mnu,
      pow_ne_zero ν (by norm_num : (4 : ℂ) ≠ 0),
      pow_ne_zero (m + ν) (by norm_num : (4 : ℂ) ≠ 0)]
    rw [h4pow_mnu, h4pow_nu]
    ring
  refine real_hasSum_of_complex' (hc.congr_fun fun k ↦ ?_) (fun k ↦ by push_cast; rfl) hrhs_c.symm
  rw [div_mul_div_comm, one_mul]
  congr 1; ring

/-- `tsum` form of **Corollary 6.4 (`(6.16)`)**. -/
theorem tsum_centralBinom_div_even_mul_oddProd (ν : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∑' k : ℕ, (Nat.centralBinom k : ℝ) /
        (4 ^ k * (2 * (k : ℝ) + 2 * (m : ℝ)) *
          ∏ j ∈ Finset.range ν, (2 * (k : ℝ) - 2 * (j : ℝ) - 1)) =
      (-1 : ℝ) ^ ν * 2 ^ (2 * m + ν - 1) * ((m - 1).factorial : ℝ) *
        ((m + ν).factorial : ℝ) / ((2 * m + 2 * ν).factorial : ℝ) :=
  (hasSum_centralBinom_div_even_mul_oddProd ν hm).tsum_eq

/-- **Corollary 6.4 (`(6.17)`, `HasSum` form)**: for all `ν m : ℕ`,
$$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (2k + 2m + 1)}
    \frac{1}{(2k - 1)(2k - 3)\cdots(2k - 2\nu + 1)}
  = \frac{(-1)^\nu}{2^{2m + \nu + 1}} \frac{(2m)!\,\pi}{(m + \nu)!\,m!}.$$ -/
theorem hasSum_centralBinom_div_odd_mul_oddProd (ν m : ℕ) :
    HasSum
      (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) /
        (4 ^ k * (2 * (k : ℝ) + 2 * (m : ℝ) + 1) *
          ∏ j ∈ Finset.range ν, (2 * (k : ℝ) - 2 * (j : ℝ) - 1)))
      ((-1 : ℝ) ^ ν / 2 ^ (2 * m + ν + 1) *
        (((2 * m).factorial : ℝ) * Real.pi / (((m + ν).factorial : ℝ) * (m.factorial : ℝ)))) := by
  have hz : ∀ k : ℕ, ((m : ℂ) + 1 / 2) + (k : ℂ) ≠ 0 := fun k h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
  have hc := (hasSum_centralBinom_div_add_mul_oddProd ν hz).mul_left (1 / 2 : ℂ)
  have hrhs_c :
      (1 / 2 : ℂ) * ((-1 : ℂ) ^ ν * 2 ^ ν * (ν.factorial : ℂ) / ((2 * ν).factorial : ℂ) *
          (Complex.Gamma ((ν : ℂ) + 1 / 2) * Complex.Gamma ((m : ℂ) + 1 / 2) /
            Complex.Gamma ((ν : ℂ) + 1 / 2 + ((m : ℂ) + 1 / 2)))) =
        (((-1 : ℝ) ^ ν / 2 ^ (2 * m + ν + 1) *
          (((2 * m).factorial : ℝ) * Real.pi / (((m + ν).factorial : ℝ) * (m.factorial : ℝ))) :
            ℝ) : ℂ) := by
    rw [show (ν : ℂ) + 1 / 2 + ((m : ℂ) + 1 / 2) = ((m + ν : ℕ) : ℂ) + 1 by push_cast; ring,
      Gamma_nat_add_one_half ν, Gamma_nat_add_one_half m, Complex.Gamma_nat_eq_factorial (m + ν)]
    have hpisq : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
      rw [sq]
      exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
    have h4pow_nu : (4 : ℂ) ^ ν = (2 : ℂ) ^ ν * (2 : ℂ) ^ ν := by rw [← mul_pow]; norm_num
    have h4pow_m : (4 : ℂ) ^ m = (2 : ℂ) ^ (2 * m) := by rw [pow_mul]; norm_num
    have h2pow : (2 : ℂ) ^ (2 * m + ν + 1) = 2 * (2 : ℂ) ^ (2 * m) * (2 : ℂ) ^ ν := by
      rw [show 2 * m + ν + 1 = 1 + 2 * m + ν by omega, pow_add, pow_add, pow_one]
    have hfacnu : (ν.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2nu : ((2 * ν).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfacmnu : ((m + ν).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfacm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast
    field_simp [hfacnu, hfac2nu, hfacmnu, hfacm, pow_ne_zero ν (by norm_num : (4 : ℂ) ≠ 0),
      pow_ne_zero m (by norm_num : (4 : ℂ) ≠ 0),
      pow_ne_zero (2 * m + ν + 1) (by norm_num : (2 : ℂ) ≠ 0)]
    rw [h4pow_nu, h4pow_m, h2pow, hpisq]
    ring
  refine real_hasSum_of_complex' (hc.congr_fun fun k ↦ ?_) (fun k ↦ by push_cast; rfl) hrhs_c.symm
  rw [div_mul_div_comm, one_mul]
  congr 1; ring

/-- `tsum` form of **Corollary 6.4 (`(6.17)`)**. -/
theorem tsum_centralBinom_div_odd_mul_oddProd (ν m : ℕ) :
    ∑' k : ℕ, (Nat.centralBinom k : ℝ) /
        (4 ^ k * (2 * (k : ℝ) + 2 * (m : ℝ) + 1) *
          ∏ j ∈ Finset.range ν, (2 * (k : ℝ) - 2 * (j : ℝ) - 1)) =
      (-1 : ℝ) ^ ν / 2 ^ (2 * m + ν + 1) *
        (((2 * m).factorial : ℝ) * Real.pi / (((m + ν).factorial : ℝ) * (m.factorial : ℝ))) :=
  (hasSum_centralBinom_div_odd_mul_oddProd ν m).tsum_eq

/-! ### Subsection 7.4: Equation `(6.18)` and Examples at `z = 1`, `ν = 1, 2` -/

/-- Termwise complex derivative of `y ↦ ∑' k, Ring.choose (k - x) k / (y + k)` on `0 < x.re` and
`y ∈ ℂ \ (-ℕ)`. -/
theorem hasDerivAt_ringChoose_div_add {x y₀ : ℂ} (hx : 0 < x.re)
    (hy₀ : ∀ k : ℕ, y₀ + (k : ℂ) ≠ 0) :
    HasDerivAt (fun y : ℂ ↦ ∑' k : ℕ, Ring.choose ((k : ℂ) - x) k / (y + k))
      (-∑' k : ℕ, Ring.choose ((k : ℂ) - x) k / (y₀ + k) ^ 2) y₀ := by
  obtain ⟨δ, hδ, c, hc, hbound⟩ := Complex.exists_ball_linear_lower_bound hy₀
  have hu : Summable fun k : ℕ ↦ (Real.exp (‖x‖ ^ 2) / c) * ((k : ℝ) + 1) ^ (-(1 + x.re)) := by
    have hs := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + x.re))
    refine (hs.mul_left (Real.exp (‖x‖ ^ 2) / c)).congr fun k ↦ ?_
    push_cast
    rw [Real.rpow_neg (by positivity), one_div]
  have hterm_deriv (k : ℕ) {w : ℂ} (hw : w ∈ Metric.ball y₀ δ) :
      HasDerivAt (fun z : ℂ ↦ Ring.choose ((k : ℂ) - x) k / (z + k))
        (-Ring.choose ((k : ℂ) - x) k / (w + k) ^ 2) w := by
    have hpos : 0 < c * ((k : ℝ) + 1) := by positivity
    have hne : w + (k : ℂ) ≠ 0 := norm_pos_iff.mp (hpos.trans_le (hbound w hw k))
    have hlin : HasDerivAt (fun z : ℂ ↦ z + (k : ℂ)) 1 w := (hasDerivAt_id w).add_const (k : ℂ)
    refine ((hasDerivAt_const w (Ring.choose ((k : ℂ) - x) k)).div hlin hne).congr_deriv ?_
    field_simp [hne]; ring
  have hle (k : ℕ) (w : ℂ) (hw : w ∈ Metric.ball y₀ δ) :
      ‖Ring.choose ((k : ℂ) - x) k / (w + k)‖ ≤
        (Real.exp (‖x‖ ^ 2) / c) * ((k : ℝ) + 1) ^ (-(1 + x.re)) := by
    have hnum := norm_ringChoose_natCast_sub_le hx.le le_rfl le_rfl k
    have hden := hbound w hw k
    have hpos_den : 0 < c * ((k : ℝ) + 1) := by positivity
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [norm_div]
    calc
      ‖Ring.choose ((k : ℂ) - x) k‖ / ‖w + k‖
        ≤ (Real.exp (‖x‖ ^ 2) * ((k : ℝ) + 1) ^ (-x.re)) / (c * ((k : ℝ) + 1)) :=
          div_le_div₀ (by positivity) hnum hpos_den hden
      _ = (Real.exp (‖x‖ ^ 2) / c) * ((k : ℝ) + 1) ^ (-(1 + x.re)) := by
          rw [show -(1 + x.re) = -x.re - 1 by ring, Real.rpow_sub hk1, Real.rpow_one]
          field_simp [hc.ne', hk1.ne']
  have hdiffOn : DifferentiableOn ℂ
      (fun y : ℂ ↦ ∑' k : ℕ, Ring.choose ((k : ℂ) - x) k / (y + k)) (Metric.ball y₀ δ) :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun k w hw ↦ (hterm_deriv k hw).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball hle
  have hsum := Complex.hasSum_deriv_of_summable_norm hu
    (fun k w hw ↦ (hterm_deriv k hw).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball hle (Metric.mem_ball_self hδ)
  have hsum_congr := hsum.congr_fun fun k ↦
    (hterm_deriv k (Metric.mem_ball_self hδ)).deriv.symm
  have hderivAt : HasDerivAt (fun y : ℂ ↦ ∑' k : ℕ, Ring.choose ((k : ℂ) - x) k / (y + k))
      (deriv (fun y : ℂ ↦ ∑' k : ℕ, Ring.choose ((k : ℂ) - x) k / (y + k)) y₀) y₀ :=
    (hdiffOn.differentiableAt (Metric.ball_mem_nhds y₀ hδ)).hasDerivAt
  refine hderivAt.congr_deriv ?_
  rw [← hsum_congr.tsum_eq, ← tsum_neg]
  exact tsum_congr fun k ↦ by ring

/-- Summability and `HasSum` of the squared-denominator Euler Beta series for `0 < x.re` and
`y ∈ ℂ \ (-ℕ)`. -/
theorem hasSum_ringChoose_div_add_sq {x y : ℂ} (hx : 0 < x.re) (hy : ∀ k : ℕ, y + (k : ℂ) ≠ 0) :
    Summable (fun k : ℕ ↦ Ring.choose ((k : ℂ) - x) k / (y + k) ^ 2) := by
  obtain ⟨δ, hδ, c, hc, hbound⟩ := Complex.exists_ball_linear_lower_bound hy
  have hp : Summable fun k : ℕ ↦
      (Real.exp (‖x‖ ^ 2) / c ^ 2) * ((k : ℝ) + 1) ^ (-(2 + x.re)) := by
    have hs := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 2 + x.re))
    refine (hs.mul_left (Real.exp (‖x‖ ^ 2) / c ^ 2)).congr fun k ↦ ?_
    push_cast
    rw [Real.rpow_neg (by positivity), one_div]
  refine hp.of_norm_bounded fun k ↦ ?_
  have hnum := norm_ringChoose_natCast_sub_le hx.le le_rfl le_rfl k
  have hden := hbound y (Metric.mem_ball_self hδ) k
  have hpos_den : 0 < (c * ((k : ℝ) + 1)) ^ 2 := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [norm_div, norm_pow]
  calc
    ‖Ring.choose ((k : ℂ) - x) k‖ / ‖y + k‖ ^ 2
      ≤ (Real.exp (‖x‖ ^ 2) * ((k : ℝ) + 1) ^ (-x.re)) / (c * ((k : ℝ) + 1)) ^ 2 :=
        div_le_div₀ (by positivity) hnum hpos_den (pow_le_pow_left₀ (by positivity) hden 2)
    _ = (Real.exp (‖x‖ ^ 2) / c ^ 2) * ((k : ℝ) + 1) ^ (-(2 + x.re)) := by
        rw [show -(2 + x.re) = -x.re - 2 by ring, Real.rpow_sub hk1, Real.rpow_two]
        field_simp [hc.ne', hk1.ne']

/-- **Equation `(6.18)` (`HasSum` form)**: differentiating `(6.15)` with respect to `z` gives,
for all `ν : ℕ` and `z : ℂ` with `∀ k : ℕ, z + k ≠ 0` and `∀ k : ℕ, ν + 1/2 + z + k ≠ 0`,
$$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (k + z)^2}
    \frac{1}{(2k - 1)(2k - 3)\cdots(2k - 2\nu + 1)}
  = (-1)^\nu \frac{2^\nu \nu!}{(2\nu)!}
    \frac{\Gamma(\nu + \frac{1}{2})\,\Gamma(z)}{\Gamma(\nu + \frac{1}{2} + z)}
    \left(\psi(\nu + \tfrac{1}{2} + z) - \psi(z)\right).$$ -/
theorem hasSum_centralBinom_div_add_sq_mul_oddProd (ν : ℕ) {z : ℂ}
    (hz : ∀ k : ℕ, z + (k : ℂ) ≠ 0)
    (hz_add : ∀ k : ℕ, (ν : ℂ) + 1 / 2 + z + (k : ℂ) ≠ 0) :
    HasSum
      (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) /
        (4 ^ k * (k + z) ^ 2 * ∏ j ∈ Finset.range ν, (2 * (k : ℂ) - 2 * (j : ℂ) - 1)))
      ((-1 : ℂ) ^ ν * 2 ^ ν * (ν.factorial : ℂ) / ((2 * ν).factorial : ℂ) *
        (Complex.Gamma ((ν : ℂ) + 1 / 2) * Complex.Gamma z /
          Complex.Gamma ((ν : ℂ) + 1 / 2 + z)) *
        (Complex.digamma ((ν : ℂ) + 1 / 2 + z) - Complex.digamma z)) := by
  let x : ℂ := (ν : ℂ) + 1 / 2
  have hx_re : 0 < x.re := by
    simp only [x, Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re]
    linarith [Nat.cast_nonneg (α := ℝ) ν]
  have hz_neg : ∀ n : ℕ, z ≠ -(n : ℂ) := fun n h ↦ hz n (by linear_combination h)
  have hxz_neg : ∀ n : ℕ, x + z ≠ -(n : ℂ) := fun n h ↦ hz_add n (by
    dsimp [x] at h; linear_combination h)
  have hGz := hasDerivAt_Gamma_mul_digamma hz_neg
  have hGxz := (hasDerivAt_Gamma_mul_digamma hxz_neg).comp z ((hasDerivAt_id z).const_add x)
  have hGxz_ne : Complex.Gamma (x + z) ≠ 0 := Complex.Gamma_ne_zero hxz_neg
  have hR_deriv : HasDerivAt
      (fun w : ℂ ↦ Complex.Gamma x * Complex.Gamma w / Complex.Gamma (x + w))
      (-(Complex.Gamma x * Complex.Gamma z / Complex.Gamma (x + z) *
        (Complex.digamma (x + z) - Complex.digamma z))) z := by
    have hquot := (hGz.const_mul (Complex.Gamma x)).div hGxz hGxz_ne
    refine (hquot.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp [Function.comp_def, mul_div_assoc])).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp [hGxz_ne]
    ring
  have hev : (fun w : ℂ ↦ ∑' k : ℕ, Ring.choose ((k : ℂ) - x) k / (w + k)) =ᶠ[𝓝 z]
      fun w : ℂ ↦ Complex.Gamma x * Complex.Gamma w / Complex.Gamma (x + w) := by
    filter_upwards [Complex.isOpen_forall_add_natCast_ne_zero.mem_nhds hz] with w hw
    exact tsum_choose_div_eq_Gamma_div hx_re hw
  have hL_deriv := (hasDerivAt_ringChoose_div_add hx_re hz).congr_of_eventuallyEq hev.symm
  have heq := hL_deriv.unique hR_deriv
  have hsum_sq : HasSum (fun k : ℕ ↦ Ring.choose ((k : ℂ) - x) k / (z + k) ^ 2)
      (Complex.Gamma x * Complex.Gamma z / Complex.Gamma (x + z) *
        (Complex.digamma (x + z) - Complex.digamma z)) := by
    have hval : ∑' k : ℕ, Ring.choose ((k : ℂ) - x) k / (z + k) ^ 2 =
        Complex.Gamma x * Complex.Gamma z / Complex.Gamma (x + z) *
          (Complex.digamma (x + z) - Complex.digamma z) := by
      linear_combination -heq
    exact hval ▸ (hasSum_ringChoose_div_add_sq hx_re hz).hasSum
  have hscaled := hsum_sq.mul_left
    ((-1 : ℂ) ^ ν * 2 ^ ν * (ν.factorial : ℂ) / ((2 * ν).factorial : ℂ))
  have hrhs :
      ((-1 : ℂ) ^ ν * 2 ^ ν * (ν.factorial : ℂ) / ((2 * ν).factorial : ℂ)) *
          (Complex.Gamma x * Complex.Gamma z / Complex.Gamma (x + z) *
            (Complex.digamma (x + z) - Complex.digamma z)) =
        (-1 : ℂ) ^ ν * 2 ^ ν * (ν.factorial : ℂ) / ((2 * ν).factorial : ℂ) *
          (Complex.Gamma ((ν : ℂ) + 1 / 2) * Complex.Gamma z /
            Complex.Gamma ((ν : ℂ) + 1 / 2 + z)) *
          (Complex.digamma ((ν : ℂ) + 1 / 2 + z) - Complex.digamma z) := by
    dsimp [x]; ring
  refine hrhs ▸ hscaled.congr_fun fun k ↦ ?_
  have hcb := centralBinom_div_oddProd_eq_ringChoose ν k
  calc
    (Nat.centralBinom k : ℂ) /
        (4 ^ k * (k + z) ^ 2 * ∏ j ∈ Finset.range ν, (2 * (k : ℂ) - 2 * (j : ℂ) - 1))
      = (Nat.centralBinom k : ℂ) /
          (4 ^ k * ∏ j ∈ Finset.range ν, (2 * (k : ℂ) - 2 * (j : ℂ) - 1)) /
          ((k : ℂ) + z) ^ 2 := by
        rw [div_div, mul_right_comm ((4 : ℂ) ^ k)]
    _ = ((-1 : ℂ) ^ ν * 2 ^ ν * (ν.factorial : ℂ) / ((2 * ν).factorial : ℂ) *
          Ring.choose ((k : ℂ) - ((ν : ℂ) + 1 / 2)) k) / ((k : ℂ) + z) ^ 2 := by
        rw [hcb]
    _ = (-1 : ℂ) ^ ν * 2 ^ ν * (ν.factorial : ℂ) / ((2 * ν).factorial : ℂ) *
          (Ring.choose ((k : ℂ) - x) k / (z + k) ^ 2) := by
        dsimp [x]; rw [add_comm z (k : ℂ), mul_div_assoc]

/-- `tsum` form of **Equation `(6.18)`**. -/
theorem tsum_centralBinom_div_add_sq_mul_oddProd (ν : ℕ) {z : ℂ}
    (hz : ∀ k : ℕ, z + (k : ℂ) ≠ 0)
    (hz_add : ∀ k : ℕ, (ν : ℂ) + 1 / 2 + z + (k : ℂ) ≠ 0) :
    ∑' k : ℕ, (Nat.centralBinom k : ℂ) /
        (4 ^ k * (k + z) ^ 2 * ∏ j ∈ Finset.range ν, (2 * (k : ℂ) - 2 * (j : ℂ) - 1)) =
      (-1 : ℂ) ^ ν * 2 ^ ν * (ν.factorial : ℂ) / ((2 * ν).factorial : ℂ) *
        (Complex.Gamma ((ν : ℂ) + 1 / 2) * Complex.Gamma z /
          Complex.Gamma ((ν : ℂ) + 1 / 2 + z)) *
        (Complex.digamma ((ν : ℂ) + 1 / 2 + z) - Complex.digamma z) :=
  (hasSum_centralBinom_div_add_sq_mul_oddProd ν hz hz_add).tsum_eq

/-- **Subsection 7.4 Example 1 (`z = 1`, `ν = 1`, `HasSum`)** with the corrected rational term:
$$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (k + 1)^2 (2k - 1)}
  = \frac{4\log 2}{3} - \frac{16}{9}.$$ -/
theorem hasSum_centralBinom_div_succ_sq_mul_two_mul_sub_one :
    HasSum
      (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) /
        (4 ^ k * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) - 1)))
      (4 * Real.log 2 / 3 - 16 / 9) := by
  have hz : ∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0 := fun k h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hz_add : ∀ k : ℕ, ((1 : ℕ) : ℂ) + 1 / 2 + 1 + (k : ℂ) ≠ 0 := fun k h ↦ by
    have hr := congrArg Complex.re h
    simp only [Nat.cast_one, Complex.add_re, Complex.one_re, Complex.div_ofNat_re,
      Complex.natCast_re, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc := hasSum_centralBinom_div_add_sq_mul_oddProd 1 hz hz_add
  simp only [Nat.cast_one] at hc
  have hdig1 : Complex.digamma (1 : ℂ) = -(Real.eulerMascheroniConstant : ℂ) :=
    Complex.digamma_one
  have hdig52 : Complex.digamma ((1 : ℂ) + 1 / 2 + 1) =
      8 / 3 - 2 * (Real.log 2 : ℂ) - (Real.eulerMascheroniConstant : ℂ) := by
    rw [show (1 : ℂ) + 1 / 2 + 1 = (2 : ℕ) + 1 / 2 by push_cast; ring, digamma_nat_add_one_half 2]
    have hh2 : harmonic 2 = 3 / 2 := by norm_num [harmonic_succ]
    have hh4 : harmonic 4 = 25 / 12 := by norm_num [harmonic_succ]
    rw [show 2 * 2 = 4 from rfl, hh2, hh4]
    push_cast; ring
  have hG32 : Complex.Gamma ((1 : ℂ) + 1 / 2) = (Real.sqrt Real.pi : ℂ) / 2 := by
    rw [show (1 : ℂ) + 1 / 2 = 1 / 2 + 1 by ring, Complex.Gamma_add_one _ (by norm_num),
      gamma_one_half_eq_sqrt_pi]
    ring
  have hG52 : Complex.Gamma ((1 : ℂ) + 1 / 2 + 1) = 3 * (Real.sqrt Real.pi : ℂ) / 4 := by
    rw [show (1 : ℂ) + 1 / 2 + 1 = (1 + 1 / 2 : ℂ) + 1 by ring,
      Complex.Gamma_add_one _ (by norm_num), hG32]
    ring
  have hrhs_c :
      (-1 : ℂ) ^ 1 * 2 ^ 1 * ((1 : ℕ).factorial : ℂ) / ((2 * 1).factorial : ℂ) *
          (Complex.Gamma ((1 : ℂ) + 1 / 2) * Complex.Gamma 1 /
            Complex.Gamma ((1 : ℂ) + 1 / 2 + 1)) *
          (Complex.digamma ((1 : ℂ) + 1 / 2 + 1) - Complex.digamma 1) =
        (((4 * Real.log 2 / 3 - 16 / 9 : ℝ)) : ℂ) := by
    rw [hG32, hG52, Complex.Gamma_one, hdig52, hdig1]
    have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    norm_num [Nat.factorial]
    field_simp [hsqrt]
    ring
  refine real_hasSum_of_complex' (hc.congr_fun fun k ↦ ?_) (fun k ↦ by push_cast; rfl) hrhs_c.symm
  simp only [Finset.prod_range_one, Nat.cast_zero, mul_zero, sub_zero]

/-- `tsum` form of **Subsection 7.4 Example 1**. -/
theorem tsum_centralBinom_div_succ_sq_mul_two_mul_sub_one :
    ∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) - 1)) =
      4 * Real.log 2 / 3 - 16 / 9 :=
  hasSum_centralBinom_div_succ_sq_mul_two_mul_sub_one.tsum_eq

/-- **Subsection 7.4 Example 2 (`z = 1`, `ν = 2`, `HasSum`)**:
$$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (k + 1)^2 (2k - 1)(2k - 3)}
  = \frac{92}{225} - \frac{4\log 2}{15}.$$ -/
theorem hasSum_centralBinom_div_succ_sq_mul_oddProd_two :
    HasSum
      (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) /
        (4 ^ k * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)))
      (92 / 225 - 4 * Real.log 2 / 15) := by
  have hz : ∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0 := fun k h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hz_add : ∀ k : ℕ, ((2 : ℕ) : ℂ) + 1 / 2 + 1 + (k : ℂ) ≠ 0 := fun k h ↦ by
    have hr := congrArg Complex.re h
    simp only [Nat.cast_ofNat, Complex.add_re, Complex.re_ofNat, Complex.div_ofNat_re,
      Complex.one_re, Complex.natCast_re, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc := hasSum_centralBinom_div_add_sq_mul_oddProd 2 hz hz_add
  simp only [Nat.cast_ofNat] at hc
  have hdig1 : Complex.digamma (1 : ℂ) = -(Real.eulerMascheroniConstant : ℂ) :=
    Complex.digamma_one
  have hdig72 : Complex.digamma ((2 : ℂ) + 1 / 2 + 1) =
      46 / 15 - 2 * (Real.log 2 : ℂ) - (Real.eulerMascheroniConstant : ℂ) := by
    rw [show (2 : ℂ) + 1 / 2 + 1 = (3 : ℕ) + 1 / 2 by push_cast; ring, digamma_nat_add_one_half 3]
    have hh3 : harmonic 3 = 11 / 6 := by norm_num [harmonic_succ]
    have hh6 : harmonic 6 = 49 / 20 := by norm_num [harmonic_succ]
    rw [show 2 * 3 = 6 from rfl, hh3, hh6]
    push_cast; ring
  have hG52 : Complex.Gamma ((2 : ℂ) + 1 / 2) = 3 * (Real.sqrt Real.pi : ℂ) / 4 := by
    rw [show (2 : ℂ) + 1 / 2 = ((2 : ℕ) : ℂ) + 1 / 2 by push_cast; ring, Gamma_nat_add_one_half 2]
    norm_num [Nat.factorial]
    ring
  have hG72 : Complex.Gamma ((2 : ℂ) + 1 / 2 + 1) = 15 * (Real.sqrt Real.pi : ℂ) / 8 := by
    rw [show (2 : ℂ) + 1 / 2 + 1 = ((2 : ℂ) + 1 / 2) + 1 by ring,
      Complex.Gamma_add_one _ (by norm_num), hG52]
    ring
  have hrhs_c :
      (-1 : ℂ) ^ 2 * 2 ^ 2 * ((2 : ℕ).factorial : ℂ) / ((2 * 2).factorial : ℂ) *
          (Complex.Gamma ((2 : ℂ) + 1 / 2) * Complex.Gamma 1 /
            Complex.Gamma ((2 : ℂ) + 1 / 2 + 1)) *
          (Complex.digamma ((2 : ℂ) + 1 / 2 + 1) - Complex.digamma 1) =
        (((92 / 225 - 4 * Real.log 2 / 15 : ℝ)) : ℂ) := by
    rw [hG52, hG72, Complex.Gamma_one, hdig72, hdig1]
    have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    norm_num [Nat.factorial]
    field_simp [hsqrt]
    ring
  refine real_hasSum_of_complex' (hc.congr_fun fun k ↦ ?_) (fun k ↦ by push_cast; rfl) hrhs_c.symm
  rw [Finset.prod_range_succ, Finset.prod_range_one]
  push_cast; ring

/-- `tsum` form of **Subsection 7.4 Example 2**. -/
theorem tsum_centralBinom_div_succ_sq_mul_oddProd_two :
    ∑' k : ℕ, (Nat.centralBinom k : ℝ) /
        (4 ^ k * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)) =
      92 / 225 - 4 * Real.log 2 / 15 :=
  hasSum_centralBinom_div_succ_sq_mul_oddProd_two.tsum_eq

/-! ### Subsection 7.5: `(2k + 1)` Weighted Squared-Denominator Series -/

/-- Binomial shift identity from Subsection 7.5:
$\binom{k + \frac{1}{2}}{k} = (2k + 1)\binom{k - \frac{1}{2}}{k}$. -/
theorem ringChoose_natCast_add_one_half_eq_mul (k : ℕ) :
    Ring.choose ((k : ℂ) + 1 / 2) k = (2 * (k : ℂ) + 1) * Ring.choose ((k : ℂ) - 1 / 2) k := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_smeval_eq_prod,
    descPochhammer_smeval_eq_prod, prod_range_reflect_sub, prod_range_reflect_sub]
  have hstep : ((k : ℂ) + 1 / 2) *
      (∏ i ∈ Finset.range k, ((k : ℂ) - 1 / 2 - (k : ℂ) + 1 + (i : ℂ))) =
      (1 / 2 : ℂ) * (∏ i ∈ Finset.range k, ((k : ℂ) + 1 / 2 - (k : ℂ) + 1 + (i : ℂ))) := by
    have h1 : (∏ i ∈ Finset.range k, ((k : ℂ) - 1 / 2 - (k : ℂ) + 1 + (i : ℂ))) =
        ∏ i ∈ Finset.range k, ((1 / 2 : ℂ) + (i : ℂ)) :=
      Finset.prod_congr rfl fun i _ ↦ by ring
    have h2 : (∏ i ∈ Finset.range k, ((k : ℂ) + 1 / 2 - (k : ℂ) + 1 + (i : ℂ))) =
        ∏ i ∈ Finset.range k, ((1 / 2 : ℂ) + ((i + 1 : ℕ) : ℂ)) :=
      Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
    rw [h1, h2]
    calc
      ((k : ℂ) + 1 / 2) * ∏ i ∈ Finset.range k, ((1 / 2 : ℂ) + (i : ℂ))
        = (∏ i ∈ Finset.range k, ((1 / 2 : ℂ) + (i : ℂ))) * ((1 / 2 : ℂ) + (k : ℂ)) := by ring
      _ = ∏ i ∈ Finset.range (k + 1), ((1 / 2 : ℂ) + (i : ℂ)) :=
          (Finset.prod_range_succ (fun i : ℕ ↦ (1 / 2 : ℂ) + (i : ℂ)) k).symm
      _ = (1 / 2 : ℂ) * ∏ i ∈ Finset.range k, ((1 / 2 : ℂ) + ((i + 1 : ℕ) : ℂ)) := by
          simpa [mul_comm] using
            Finset.prod_range_succ' (fun i : ℕ ↦ (1 / 2 : ℂ) + (i : ℂ)) k
  simp only [smul_eq_mul]
  have hmul : (1 / 2 : ℂ) * (k.factorial : ℂ)⁻¹ *
      (∏ i ∈ Finset.range k, ((k : ℂ) + 1 / 2 - (k : ℂ) + 1 + (i : ℂ))) =
      (2 * (k : ℂ) + 1) * ((k.factorial : ℂ)⁻¹ *
        (1 / 2 : ℂ) * (∏ i ∈ Finset.range k, ((k : ℂ) - 1 / 2 - (k : ℂ) + 1 + (i : ℂ)))) := by
    linear_combination (k.factorial : ℂ)⁻¹ * hstep.symm
  linear_combination 2 * hmul

/-- Explicit central-binomial evaluation from Subsection 7.5:
$\binom{k + \frac{1}{2}}{k} = \frac{2k + 1}{4^k}\binom{2k}{k}$. -/
theorem ringChoose_natCast_add_one_half (k : ℕ) :
    Ring.choose ((k : ℂ) + 1 / 2) k =
      (2 * (k : ℂ) + 1) / (4 : ℂ) ^ k * (Nat.centralBinom k : ℂ) := by
  rw [ringChoose_natCast_add_one_half_eq_mul, ringChoose_natCast_sub_one_half_eq_centralBinom]
  ring

/-- Evaluation $\Gamma(-\frac{1}{2}) = -2\Gamma(\frac{1}{2}) = -2\sqrt{\pi}$. -/
theorem gamma_neg_one_half : Complex.Gamma (-1 / 2 : ℂ) = -2 * Complex.Gamma (1 / 2) := by
  have h := Complex.Gamma_add_one (-1 / 2 : ℂ) (by norm_num)
  rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num] at h
  linear_combination 2 * h

/-- **Subsection 7.5 general identity (`HasSum`)**: for all `z : ℂ` with `∀ k : ℕ, z + k ≠ 0`
and `∀ k : ℕ, z - 1/2 + k ≠ 0`,
$$\sum_{k=0}^\infty \frac{\binom{2k}{k}(2k + 1)}{4^k (k + z)^2}
  = \frac{\Gamma(-\frac{1}{2})\,\Gamma(z)}{\Gamma(z - \frac{1}{2})}
    \left(\psi(z - \tfrac{1}{2}) - \psi(z)\right).$$ -/
theorem hasSum_centralBinom_mul_odd_div_add_sq {z : ℂ}
    (hz : ∀ k : ℕ, z + (k : ℂ) ≠ 0)
    (hz_half : ∀ k : ℕ, z - 1 / 2 + (k : ℂ) ≠ 0) :
    HasSum
      (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) * (2 * (k : ℂ) + 1) / (4 ^ k * ((k : ℂ) + z) ^ 2))
      (Complex.Gamma (-1 / 2) * Complex.Gamma z / Complex.Gamma (z - 1 / 2) *
        (Complex.digamma (z - 1 / 2) - Complex.digamma z)) := by
  have hw_odd : ∀ k : ℕ, 2 * (k : ℂ) + 1 + (2 * z - 1) ≠ 0 := fun k hk ↦
    hz k (by linear_combination hk / 2)
  have hw_sq : ∀ n : ℕ, (2 * z - 1) + (n : ℂ) + 1 ≠ 0 := fun n h ↦ by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact hz k (by push_cast at h ⊢; linear_combination h / 2)
    · exact hz_half (k + 1) (by push_cast at h ⊢; linear_combination h / 2)
  have hlin := (centralBinom_series_eq_gamma_ratio hw_odd).mul_left (4 : ℂ)
  have hsq := (hasSum_centralBinom_div_sq hw_sq).mul_left (4 * (1 - 2 * z))
  have hsum := hlin.add hsq
  have hz_half0 : z - 1 / 2 ≠ 0 := by simpa using hz_half 0
  have hG_step : Complex.Gamma (z + 1 / 2) = (z - 1 / 2) * Complex.Gamma (z - 1 / 2) := by
    rw [show z + 1 / 2 = (z - 1 / 2) + 1 by ring, Complex.Gamma_add_one _ hz_half0]
  have hD_step : Complex.digamma (z + 1 / 2) = Complex.digamma (z - 1 / 2) + (z - 1 / 2)⁻¹ := by
    rw [show z + 1 / 2 = (z - 1 / 2) + 1 by ring]
    exact digamma_add_one_complex hz_half0 hz_half
  have hG_half_ne : Complex.Gamma (z - 1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ hz_half k (by linear_combination hk)
  have hrhs :
      4 * ((Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma (((2 * z - 1) + 1) / 2) /
          Complex.Gamma (((2 * z - 1) + 2) / 2)) +
        4 * (1 - 2 * z) * ((Real.sqrt Real.pi : ℂ) / 4 *
          (Complex.Gamma (((2 * z - 1) + 1) / 2) / Complex.Gamma (((2 * z - 1) + 2) / 2)) *
          (Complex.digamma (((2 * z - 1) + 2) / 2) -
            Complex.digamma (((2 * z - 1) + 1) / 2))) =
        Complex.Gamma (-1 / 2) * Complex.Gamma z / Complex.Gamma (z - 1 / 2) *
          (Complex.digamma (z - 1 / 2) - Complex.digamma z) := by
    rw [show ((2 * z - 1) + 1) / 2 = z by ring, show ((2 * z - 1) + 2) / 2 = z + 1 / 2 by ring,
      hG_step, hD_step, gamma_neg_one_half, gamma_one_half_eq_sqrt_pi,
      show 1 - 2 * z = -2 * (z - 1 / 2) by ring]
    set d : ℂ := z - 1 / 2
    set G : ℂ := Complex.Gamma d
    have hd : d ≠ 0 := hz_half0
    have hG : G ≠ 0 := hG_half_ne
    field_simp [hd, hG]
    ring
  refine hrhs ▸ hsum.congr_fun fun k ↦ ?_
  have hk1 : 2 * (k : ℂ) + 1 + (2 * z - 1) = 2 * ((k : ℂ) + z) := by ring
  have hk_ne : (k : ℂ) + z ≠ 0 := by simpa [add_comm] using hz k
  rw [hk1]
  field_simp [pow_ne_zero k (by norm_num : (4 : ℂ) ≠ 0), hk_ne]
  ring

/-- `tsum` form of **Subsection 7.5 general identity**. -/
theorem tsum_centralBinom_mul_odd_div_add_sq {z : ℂ}
    (hz : ∀ k : ℕ, z + (k : ℂ) ≠ 0)
    (hz_half : ∀ k : ℕ, z - 1 / 2 + (k : ℂ) ≠ 0) :
    ∑' k : ℕ, (Nat.centralBinom k : ℂ) * (2 * (k : ℂ) + 1) / (4 ^ k * ((k : ℂ) + z) ^ 2) =
      Complex.Gamma (-1 / 2) * Complex.Gamma z / Complex.Gamma (z - 1 / 2) *
        (Complex.digamma (z - 1 / 2) - Complex.digamma z) :=
  (hasSum_centralBinom_mul_odd_div_add_sq hz hz_half).tsum_eq

/-- Real specialization of Subsection 7.5 at `z = 1` with `(k + 1)^2` denominator (`= 4 log 2`). -/
theorem hasSum_centralBinom_mul_odd_div_succ_sq :
    HasSum
      (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) * (2 * (k : ℝ) + 1) / (4 ^ k * ((k : ℝ) + 1) ^ 2))
      (4 * Real.log 2) := by
  have hz : ∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0 := fun k h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hz_half : ∀ k : ℕ, (1 : ℂ) - 1 / 2 + (k : ℂ) ≠ 0 := fun k h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
      Complex.natCast_re, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc := hasSum_centralBinom_mul_odd_div_add_sq hz hz_half
  have hrhs_c :
      Complex.Gamma (-1 / 2) * Complex.Gamma 1 / Complex.Gamma (1 - 1 / 2) *
          (Complex.digamma (1 - 1 / 2) - Complex.digamma 1) =
        (((4 * Real.log 2 : ℝ)) : ℂ) := by
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, gamma_neg_one_half, Complex.Gamma_one,
      Complex.digamma_one, show (1 / 2 : ℂ) = ((0 : ℕ) : ℂ) + 1 / 2 by norm_num,
      digamma_nat_add_one_half 0]
    have hG12 : Complex.Gamma (1 / 2 : ℂ) ≠ 0 := by
      rw [gamma_one_half_eq_sqrt_pi]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    simp only [mul_zero, harmonic_zero, Rat.cast_zero, zero_sub, Nat.cast_zero, zero_add]
    field_simp [hG12]
    push_cast; ring
  exact real_hasSum_of_complex' hc (fun k ↦ by push_cast; rfl) hrhs_c.symm

/-- `tsum` form of `hasSum_centralBinom_mul_odd_div_succ_sq`. -/
theorem tsum_centralBinom_mul_odd_div_succ_sq :
    ∑' k : ℕ, (Nat.centralBinom k : ℝ) * (2 * (k : ℝ) + 1) / (4 ^ k * ((k : ℝ) + 1) ^ 2) =
      4 * Real.log 2 :=
  hasSum_centralBinom_mul_odd_div_succ_sq.tsum_eq

/-- **Subsection 7.5 `z = 1` example** (`further6.tex` line 1190, `HasSum` form):
$$\sum_{k=0}^\infty \frac{\binom{2k}{k}(2k + 1)}{4^k (2k + 2)^2} = \log 2.$$ -/
theorem hasSum_centralBinom_mul_odd_div_even_sq :
    HasSum
      (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) * (2 * (k : ℝ) + 1) /
        (4 ^ k * (2 * (k : ℝ) + 2) ^ 2))
      (Real.log 2) := by
  have h := hasSum_centralBinom_mul_odd_div_succ_sq.mul_left (1 / 4 : ℝ)
  have heq : (1 / 4 : ℝ) * (4 * Real.log 2) = Real.log 2 := by ring
  refine heq ▸ h.congr_fun fun k ↦ ?_
  rw [div_mul_div_comm, one_mul]
  congr 1; ring

/-- `tsum` form of the **Subsection 7.5 `z = 1` example**. -/
theorem tsum_centralBinom_mul_odd_div_even_sq :
    ∑' k : ℕ, (Nat.centralBinom k : ℝ) * (2 * (k : ℝ) + 1) / (4 ^ k * (2 * (k : ℝ) + 2) ^ 2) =
      Real.log 2 :=
  hasSum_centralBinom_mul_odd_div_even_sq.tsum_eq

end Papers.arxiv_2511_00109

end
