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

public import Papers.arxiv_2511_00109.Basic
public import Papers.arxiv_2511_00109.BellPolygamma
public import Papers.arxiv_2511_00109.TransformIntegrals
public import Papers.arxiv_2511_00109.MissingAndPowers

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries

/-!
# Squared and Cubed Linear Denominators in Central Binomial Series

Formalization of Section 4 of Karl Dilcher and Christophe Vignat, *Further Classes of Series
Involving Central Binomial Coefficients* (`arXiv:2511.00109v1`), evaluating
$\sum_{k=0}^\infty \binom{2k}{k} / (4^k (2k + 1 + z)^2)$ and
$\sum_{k=0}^\infty \binom{2k}{k} / (4^k (2k + 1 + z)^3)$ via termwise differentiation, with
nonnegative and negative even integer evaluations and trigamma values, under standard Lean axioms.

## Main declarations

- **Corollary 4.1**: `summable_centralBinomHalf_div_sq`, `summable_centralBinom_div_sq`,
  `hasDerivAt_gamma_ratio_centralBinom`, `hasSum_centralBinomHalf_div_sq`,
  `tsum_centralBinomHalf_div_sq`, `hasSum_centralBinom_div_sq`, `tsum_centralBinom_div_sq`,
  `hasSum_centralBinom_div_sq_real`, `tsum_centralBinom_div_sq_real`,
  `tendsto_centralBinom_div_sq_gamma_digamma`.
- **Corollary 4.2**: `gamma_nat_div_gamma_nat_add_one_half`,
  `digamma_nat_add_one_half_sub_digamma_nat`, `hasSum_centralBinom_div_even_sq`,
  `tsum_centralBinom_div_even_sq`, `hasSum_centralBinom_div_even_sq_real`,
  `tsum_centralBinom_div_even_sq_real`, `hasSum_centralBinom_div_odd_sq`,
  `tsum_centralBinom_div_odd_sq`, `hasSum_centralBinom_div_odd_sq_real`,
  `tsum_centralBinom_div_odd_sq_real`, `tsum_centralBinom_div_two_mul_add_one_sq`,
  `tsum_centralBinom_div_two_mul_add_two_sq`, `tsum_centralBinom_div_two_mul_add_three_sq`,
  `tsum_centralBinom_div_two_mul_add_four_sq`.
- **Corollary 4.3**: `hasSum_centralBinom_div_neg_even_sq`, `tsum_centralBinom_div_neg_even_sq`,
  `hasSum_centralBinom_div_neg_even_sq_real`, `tsum_centralBinom_div_neg_even_sq_real`.
- **Corollary 4.4**: `summable_centralBinomHalf_div_cube`, `summable_centralBinom_div_cube`,
  `hasSum_centralBinomHalf_div_cube`, `tsum_centralBinomHalf_div_cube`,
  `hasSum_centralBinom_div_cube`, `tsum_centralBinom_div_cube`,
  `hasSum_centralBinom_div_cube_real`, `tsum_centralBinom_div_cube_real`,
  `tendsto_centralBinom_div_cube_gamma_polygamma`, `polygamma_one_one_half_eq`,
  `polygamma_one_one_eq`, `polygamma_one_three_halves_eq`,
  `tsum_centralBinom_div_two_mul_add_one_cube`, `tsum_centralBinom_div_two_mul_add_two_cube`.
- **Corollary 4.5**: `gamma_digamma_polygamma_ratio_neg_two_mul_eq`,
  `hasSum_centralBinom_div_neg_even_cube`, `tsum_centralBinom_div_neg_even_cube`,
  `hasSum_centralBinom_div_neg_even_cube_real`, `tsum_centralBinom_div_neg_even_cube_real`.

## Source correspondence

From `further6.tex` (Section 4, `arXiv:2511.00109v1`):

- `cor:4.1` / eq. `(4.1)`: `hasSum_centralBinomHalf_div_sq`, `hasSum_centralBinom_div_sq`,
  `_real`, `tsum_` forms, and `tendsto_centralBinom_div_sq_gamma_digamma`.
- `cor:4.2` / eqs. `(4.2)`–`(4.10)`: `(4.9)` `gamma_nat_div_gamma_nat_add_one_half`, `(4.10)`
  `digamma_nat_add_one_half_sub_digamma_nat`, `(4.2)` `hasSum_centralBinom_div_even_sq`, `(4.3)`
  `hasSum_centralBinom_div_odd_sq`, `(4.4)`–`(4.7)`
  `tsum_centralBinom_div_two_mul_add_{one,two,three,four}_sq`.
- `cor:4.3` / eqs. `(4.11)`–`(4.14)`: `hasSum_centralBinom_div_neg_even_sq`, `_real` and `tsum_`
  forms via `(4.12)` (`tendsto_centralBinom_div_sq_gamma_digamma`), `(4.13)`
  (`tendsto_digamma_div_Gamma_one_sub`), `(4.14)` (`Gamma_neg_nat_add_one_half`).
- `cor:4.4` / eqs. `(4.15)`–`(4.17)`: `(4.15)` `hasSum_centralBinomHalf_div_cube`,
  `hasSum_centralBinom_div_cube`, `_real`, `tsum_`, `tendsto_centralBinom_div_cube_gamma_polygamma`,
  trigamma evaluations, and `(4.16)`–`(4.17)`
  `tsum_centralBinom_div_two_mul_add_{one,two}_cube`.
- `cor:4.5` / eqs. `(4.18)`, `(4.22)`–`(4.24)`: `(4.22)`
  `gamma_digamma_polygamma_ratio_neg_two_mul_eq` and `(4.18)`
  `hasSum_centralBinom_div_neg_even_cube` via `(4.13)`, `(4.14)`, `(4.23)`
  (`digamma_one_half_sub_nat`), and `(4.24)`
  (`tendsto_digamma_sq_sub_polygamma_one_sub_div_Gamma`).

## Formalization Notes

In `further6.tex` (`arXiv:2511.00109v1`), eq. `(4.22)` in the proof of Corollary 4.5 omits the
regular term $(\psi(\frac{1}{2} - \mu)^2 + \psi'(\frac{1}{2} - \mu)) / \Gamma(1 - \mu)$ that
vanishes only in the limit $\mu \to m$; `gamma_digamma_polygamma_ratio_neg_two_mul_eq` records
the exact algebraic identity and `Errata.lean` (`erratum_eq_4_22_punctured_nhd_false`) proves a
counterexample in every punctured neighborhood of $m = 1$ (see `README.md#formalization-notes`).
Note also that
`(4.1)` and `(4.15)` are evaluated at nonpositive even integers `z = -2m` by taking limits as in
`cor:4.3` and `cor:4.5`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators Nat Real

namespace Papers.arxiv_2511_00109

/-! ### Private Helpers -/

private lemma half_add_one_ne_neg_nat' {z : ℂ} (hz : ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0) (n : ℕ) :
    (z + 1) / 2 ≠ -(n : ℂ) := fun h ↦ by apply hz (2 * n); push_cast; linear_combination 2 * h

private lemma half_add_two_ne_neg_nat' {z : ℂ} (hz : ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0) (n : ℕ) :
    (z + 2) / 2 ≠ -(n : ℂ) := fun h ↦ by
  apply hz (2 * n + 1); push_cast; linear_combination 2 * h

private lemma add_one_ne_neg_nat_of_re_pos {z : ℂ} (hz : ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0) :
    ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0 := fun k h ↦ by
  apply hz (2 * k); push_cast; linear_combination h

private lemma neg_two_mul_ne_neg_odd (m k : ℕ) : 2 * (k : ℂ) + 1 + (-2 * (m : ℂ)) ≠ 0 := by
  intro hk
  have hr := congrArg Complex.re hk
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.zero_re]
    at hr
  have hZ : 2 * (k : ℤ) + 1 - 2 * (m : ℤ) = 0 := by
    exact_mod_cast (by linarith : 2 * (k : ℝ) + 1 - 2 * (m : ℝ) = 0)
  omega

private lemma real_hasSum_of_complex {f : ℕ → ℝ} {s : ℝ} {fc : ℕ → ℂ} {sc : ℂ}
    (hc : HasSum fc sc) (hf : ∀ k, ((f k : ℝ) : ℂ) = fc k) (hs : (s : ℂ) = sc) :
    HasSum f s := by
  refine ((Complex.reCLM.hasSum hc).congr_fun fun k ↦ ?_).trans_eq ?_
  · rw [Complex.reCLM_apply, ← hf k, Complex.ofReal_re]
  · rw [Complex.reCLM_apply, ← hs, Complex.ofReal_re]

private lemma eventually_compl_neg_int_add_one (z₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] z₀, ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0 := by
  classical
  let K : ℕ := ⌈‖z₀‖ + 1⌉₊ + 1
  let S : Finset ℂ := ((Finset.range K).image fun n : ℕ ↦ -(n : ℂ) - 1).erase z₀
  have hcompl : (S : Set ℂ)ᶜ ∈ 𝓝 z₀ :=
    S.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp [S])
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z₀ one_pos),
    mem_nhdsWithin_of_mem_nhds hcompl, self_mem_nhdsWithin] with z hzb hzc hne n hn
  by_cases hnK : n < K
  · exact hzc (Finset.mem_coe.mpr (Finset.mem_erase.mpr
      ⟨hne, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hnK, by linear_combination -hn⟩⟩))
  · have h1 := norm_sub_norm_le z z₀
    have hdz : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hzb
    have hK1 : ‖z₀‖ + 1 ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hK2 : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_not_lt hnK
    have htri := norm_sub_norm_le ((n : ℂ) + 1) (-z)
    rw [sub_neg_eq_add, norm_neg, show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
      have : ((n : ℂ) + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_of_nonneg (by positivity)]] at htri
    exact (norm_pos_iff.mp (by linarith : 0 < ‖(n : ℂ) + 1 + z‖)) (by linear_combination hn)

private lemma two_mul_add_one_add_norm_ge {k : ℕ} {z : ℂ} (hk : ‖z‖ ≤ (k : ℝ)) :
    (k : ℝ) + 1 ≤ ‖2 * (k : ℂ) + 1 + z‖ := by
  have hnat : ‖2 * (k : ℂ) + 1‖ = 2 * (k : ℝ) + 1 := by
    have : (2 * (k : ℂ) + 1 : ℂ) = (((2 * (k : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; ring
    rw [this, Complex.norm_of_nonneg (by positivity)]
  have htri := norm_sub_norm_le (2 * (k : ℂ) + 1) (-z)
  rw [sub_neg_eq_add, norm_neg, hnat] at htri
  linarith

private lemma norm_centralBinomHalf_div_pow_le' (p : ℕ) {z : ℂ} {k : ℕ}
    (hk : ‖z‖ ≤ (k : ℝ)) :
    ‖(Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ (p + 1)‖ ≤
      ((k : ℝ) + 1) ^ (-3 / 2 : ℝ) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hden_ge := two_mul_add_one_add_norm_ge hk
  have hpow : (k : ℝ) + 1 ≤ ‖2 * (k : ℂ) + 1 + z‖ ^ (p + 1) :=
    hden_ge.trans (le_self_pow₀ ((by linarith : (1 : ℝ) ≤ (k : ℝ) + 1).trans hden_ge)
      (Nat.succ_ne_zero p))
  have hnum : ‖(Real.centralBinomHalf k : ℂ)‖ ≤ 1 / Real.sqrt ((k : ℝ) + 1) := by
    rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_centralBinomHalf]
    exact (Real.centralBinomHalf_le_inv_sqrt k).trans
      (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hk1_pos) (Real.sqrt_le_sqrt (by linarith)))
  rw [norm_div, norm_pow]
  calc ‖(Real.centralBinomHalf k : ℂ)‖ / ‖2 * (k : ℂ) + 1 + z‖ ^ (p + 1)
      ≤ (1 / Real.sqrt ((k : ℝ) + 1)) / ((k : ℝ) + 1) :=
        div_le_div₀ (by positivity) hnum hk1_pos hpow
    _ = ((k : ℝ) + 1) ^ (-3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, one_div, div_eq_mul_inv, ← Real.rpow_neg hk1_pos.le,
          ← Real.rpow_neg_one, ← Real.rpow_add hk1_pos]
        congr 1; ring

private lemma summable_succ_rpow_neg_three_halves' :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-3 / 2 : ℝ)) :=
  ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1))).congr
    fun k ↦ by push_cast; rfl

private lemma summable_centralBinomHalf_div_pow_aux (p : ℕ) (z : ℂ) :
    Summable (fun k : ℕ ↦ (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ (p + 1)) := by
  let K : ℕ := ⌈‖z‖⌉₊
  rw [← summable_nat_add_iff K]
  refine Summable.of_norm_bounded
    ((summable_nat_add_iff K).mpr summable_succ_rpow_neg_three_halves') fun k ↦ ?_
  have hk : ‖z‖ ≤ ((k + K : ℕ) : ℝ) :=
    (Nat.le_ceil ‖z‖).trans (by exact_mod_cast Nat.le_add_left K k)
  simpa [Nat.cast_add] using norm_centralBinomHalf_div_pow_le' p hk

private lemma hasDerivAt_centralBinomHalf_div_sq {z₀ : ℂ}
    (hz₀ : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z₀ ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ 2)
      (-2 * ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z₀) ^ 3) z₀ := by
  let K : ℕ := ⌈‖z₀‖ + 1⌉₊
  let tail : ℂ → ℂ := fun z ↦
    ∑' k : ℕ, (Real.centralBinomHalf (k + K) : ℂ) / (2 * ((k + K : ℕ) : ℂ) + 1 + z) ^ 2
  let pref : ℂ → ℂ := fun z ↦
    ∑ k ∈ Finset.range K, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ 2
  have hzn_ball : ∀ (k : ℕ) {z : ℂ}, z ∈ Metric.ball z₀ 1 → ‖z‖ ≤ ((k + K : ℕ) : ℝ) := by
    intro k z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have h1 := norm_sub_norm_le z z₀
    exact (by linarith : ‖z‖ ≤ ‖z₀‖ + 1).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_left K k))
  have hne_ball : ∀ (k : ℕ) {z : ℂ}, z ∈ Metric.ball z₀ 1 →
      2 * ((k + K : ℕ) : ℂ) + 1 + z ≠ 0 := fun k z hz ↦
    norm_pos_iff.mp ((by positivity : (0 : ℝ) < ((k + K : ℕ) : ℝ) + 1).trans_le
      (two_mul_add_one_add_norm_ge (hzn_ball k hz)))
  have hterm_deriv : ∀ k : ℕ, ∀ z : ℂ, (2 * (k : ℂ) + 1 + z ≠ 0) →
      HasDerivAt (fun w : ℂ ↦ (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + w) ^ 2)
        (-2 * (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ 3) z := fun k z hne ↦ by
    have hlin : HasDerivAt (fun w : ℂ ↦ 2 * (k : ℂ) + 1 + w) 1 z := by
      simpa using (hasDerivAt_id z).const_add (2 * (k : ℂ) + 1)
    have hpow : HasDerivAt (fun w : ℂ ↦ (2 * (k : ℂ) + 1 + w) ^ 2)
        (2 * (2 * (k : ℂ) + 1 + z)) z := by
      simpa [Pi.pow_def, mul_one] using hlin.pow 2
    refine ((hasDerivAt_const z (Real.centralBinomHalf k : ℂ)).div
      hpow (pow_ne_zero 2 hne)).congr_deriv ?_
    field_simp [hne]; ring
  have hbound : ∀ (k : ℕ) (z : ℂ), z ∈ Metric.ball z₀ 1 →
      ‖(Real.centralBinomHalf (k + K) : ℂ) / (2 * ((k + K : ℕ) : ℂ) + 1 + z) ^ 2‖ ≤
        (((k + K : ℕ) : ℝ) + 1) ^ (-3 / 2 : ℝ) := fun k z hz ↦ by
    simpa [Nat.cast_add] using norm_centralBinomHalf_div_pow_le' 1 (hzn_ball k hz)
  have htail_sum : HasSum (fun k : ℕ ↦ -2 * (Real.centralBinomHalf (k + K) : ℂ) /
        (2 * ((k + K : ℕ) : ℂ) + 1 + z₀) ^ 3) (deriv tail z₀) :=
    (Complex.hasSum_deriv_of_summable_norm
      ((summable_nat_add_iff K).mpr summable_succ_rpow_neg_three_halves')
      (fun k z hz ↦
        (hterm_deriv (k + K) z (hne_ball k hz)).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball hbound (Metric.mem_ball_self zero_lt_one)).congr_fun fun k ↦
      (hterm_deriv (k + K) z₀ (hne_ball k (Metric.mem_ball_self zero_lt_one))).deriv.symm
  have htail_diffAt : DifferentiableAt ℂ tail z₀ :=
    (Complex.differentiableOn_tsum_of_summable_norm
      ((summable_nat_add_iff K).mpr summable_succ_rpow_neg_three_halves')
      (fun k z hz ↦
        (hterm_deriv (k + K) z (hne_ball k hz)).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball hbound).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have htotal : HasDerivAt (fun z ↦ pref z + tail z)
      ((∑ k ∈ Finset.range K, -2 * (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z₀) ^ 3) +
        deriv tail z₀) z₀ :=
    (HasDerivAt.fun_sum fun k _ ↦ hterm_deriv k z₀ (hz₀ k)).add htail_diffAt.hasDerivAt
  have heq : (fun z : ℂ ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ 2) =
      fun z ↦ pref z + tail z := funext fun z ↦
    ((summable_centralBinomHalf_div_pow_aux 1 z).sum_add_tsum_nat_add K).symm
  have hsum_neg : Summable
      (fun k : ℕ ↦ -2 * (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z₀) ^ 3) := by
    simpa only [neg_mul, mul_div_assoc, neg_div] using
      ((summable_centralBinomHalf_div_pow_aux 2 z₀).mul_left (2 : ℂ)).neg
  have hsum_split := hsum_neg.sum_add_tsum_nat_add K
  rw [htail_sum.tsum_eq] at hsum_split
  rw [heq]
  refine htotal.congr_deriv ?_
  rw [hsum_split, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by ring

private lemma hasDerivAt_half_add (c z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (w + c) / 2) (1 / 2 : ℂ) z := by
  simpa [one_div] using ((hasDerivAt_id z).add_const c).div_const (2 : ℂ)

private lemma hasDerivAt_digamma_self {u : ℂ} (hu : ∀ n : ℕ, u + (n : ℂ) ≠ 0) :
    HasDerivAt Complex.digamma (Complex.polygamma 1 u) u := by
  have hpoly : Complex.digamma = Complex.polygamma 0 :=
    funext fun w ↦ (Complex.polygamma_zero w).symm
  rw [Complex.polygamma_one, hpoly]
  exact (Complex.differentiableAt_polygamma 0 hu).hasDerivAt

/-! ### Corollary 4.1: Squared Denominator Series -/

/-- Unconditional summability of `c_k / (2k + 1 + z)^2` for every `z : ℂ`. -/
theorem summable_centralBinomHalf_div_sq (z : ℂ) :
    Summable (fun k : ℕ ↦ (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ 2) :=
  summable_centralBinomHalf_div_pow_aux 1 z

/-- Unconditional summability of `(2k choose k) / (4^k (2k + 1 + z)^2)` for every `z : ℂ`. -/
theorem summable_centralBinom_div_sq (z : ℂ) :
    Summable (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z) ^ 2)) :=
  (summable_centralBinomHalf_div_sq z).congr fun k ↦ centralBinomHalf_div_eq_complex k _

/-- Derivative of the Gamma-ratio function appearing on the right-hand side of `(2.2)` for
`z ∈ ℂ \ {-1, -2, -3, ...}`. -/
theorem hasDerivAt_gamma_ratio_centralBinom {z : ℂ} (hz : ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0) :
    HasDerivAt
      (fun w : ℂ ↦
        (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((w + 1) / 2) / Complex.Gamma ((w + 2) / 2))
      (-((Real.sqrt Real.pi : ℂ) / 4 *
        (Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2)) *
        (Complex.digamma ((z + 2) / 2) - Complex.digamma ((z + 1) / 2)))) z := by
  have h1 := half_add_one_ne_neg_nat' hz
  have h2 := half_add_two_ne_neg_nat' hz
  have hG1 := (hasDerivAt_Gamma_mul_digamma h1).comp z (hasDerivAt_half_add 1 z)
  have hG2 := (hasDerivAt_Gamma_mul_digamma h2).comp z (hasDerivAt_half_add 2 z)
  have hG2_ne : Complex.Gamma ((z + 2) / 2) ≠ 0 := Complex.Gamma_ne_zero h2
  refine ((hG1.div hG2 hG2_ne).const_mul ((Real.sqrt Real.pi : ℂ) / 2) |>.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [Function.comp_def, mul_div_assoc])).congr_deriv ?_
  simp only [Function.comp_apply]; field_simp [hG2_ne]; ring

/-- **Corollary 4.1 (`(4.1)`, `HasSum` in `c_k` form)**: for `z ∈ ℂ \ {-1, -2, -3, ...}`,
`∑_{k=0}^∞ c_k / (2k + 1 + z)^2 = (√π / 4) (Γ((z+1)/2) / Γ((z+2)/2)) (ψ((z+2)/2) - ψ((z+1)/2))`. -/
theorem hasSum_centralBinomHalf_div_sq {z : ℂ} (hz : ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0) :
    HasSum (fun k : ℕ ↦ (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ 2)
      ((Real.sqrt Real.pi : ℂ) / 4 *
        (Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2)) *
        (Complex.digamma ((z + 2) / 2) - Complex.digamma ((z + 1) / 2))) := by
  let F : ℂ → ℂ := fun w ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + w)
  let G : ℂ → ℂ := fun w ↦
    (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((w + 1) / 2) / Complex.Gamma ((w + 2) / 2)
  have hz_odd : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0 := add_one_ne_neg_nat_of_re_pos hz
  have hev : F =ᶠ[𝓝 z] G := by
    filter_upwards [isOpen_compl_neg_odd_nat.mem_nhds hz_odd] with w hw
    exact tsum_centralBinomHalf_div_linear hw
  have hderiv_eq := ((hasDerivAt_centralBinom_series hz_odd).congr_of_eventuallyEq
    hev.symm).unique (hasDerivAt_gamma_ratio_centralBinom hz)
  have hts : (∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ 2) =
      (Real.sqrt Real.pi : ℂ) / 4 *
        (Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2)) *
        (Complex.digamma ((z + 2) / 2) - Complex.digamma ((z + 1) / 2)) := by
    linear_combination -hderiv_eq
  exact hts ▸ (summable_centralBinomHalf_div_sq z).hasSum

/-- `tsum` form of `(4.1)` in normalized `Real.centralBinomHalf` form. -/
theorem tsum_centralBinomHalf_div_sq {z : ℂ} (hz : ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0) :
    (∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ 2) =
      (Real.sqrt Real.pi : ℂ) / 4 *
        (Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2)) *
        (Complex.digamma ((z + 2) / 2) - Complex.digamma ((z + 1) / 2)) :=
  (hasSum_centralBinomHalf_div_sq hz).tsum_eq

/-- **Corollary 4.1 (`(4.1)`, `HasSum` in `Nat.centralBinom` form)** for
`z ∈ ℂ \ {-1, -2, -3, ...}`. -/
theorem hasSum_centralBinom_div_sq {z : ℂ} (hz : ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z) ^ 2))
      ((Real.sqrt Real.pi : ℂ) / 4 *
        (Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2)) *
        (Complex.digamma ((z + 2) / 2) - Complex.digamma ((z + 1) / 2))) :=
  (hasSum_centralBinomHalf_div_sq hz).congr_fun fun k ↦ (centralBinomHalf_div_eq_complex k _).symm

/-- `tsum` form of `(4.1)` in `Nat.centralBinom` form. -/
theorem tsum_centralBinom_div_sq {z : ℂ} (hz : ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0) :
    (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z) ^ 2)) =
      (Real.sqrt Real.pi : ℂ) / 4 *
        (Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2)) *
        (Complex.digamma ((z + 2) / 2) - Complex.digamma ((z + 1) / 2)) :=
  (hasSum_centralBinom_div_sq hz).tsum_eq

/-- Real `HasSum` form of `(4.1)` for `z ∈ ℝ \ {-1, -2, -3, ...}`. -/
theorem hasSum_centralBinom_div_sq_real {z : ℝ} (hz : ∀ n : ℕ, z + (n : ℝ) + 1 ≠ 0) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1 + z) ^ 2))
      (Real.sqrt Real.pi / 4 * (Real.Gamma ((z + 1) / 2) / Real.Gamma ((z + 2) / 2)) *
        (Real.digamma ((z + 2) / 2) - Real.digamma ((z + 1) / 2))) := by
  have hzc : ∀ n : ℕ, (z : ℂ) + (n : ℂ) + 1 ≠ 0 := fun n h ↦ hz n (by
    have hr := congrArg Complex.re h; simpa [Complex.add_re] using hr)
  refine real_hasSum_of_complex (hasSum_centralBinom_div_sq hzc) (fun k ↦ by push_cast; rfl) ?_
  have hG1 : ((Real.Gamma ((z + 1) / 2) : ℝ) : ℂ) = Complex.Gamma (((z : ℂ) + 1) / 2) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have hG2 : ((Real.Gamma ((z + 2) / 2) : ℝ) : ℂ) = Complex.Gamma (((z : ℂ) + 2) / 2) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have hD1 : ((Real.digamma ((z + 1) / 2) : ℝ) : ℂ) = Complex.digamma (((z : ℂ) + 1) / 2) := by
    rw [← Complex.digamma_ofReal]; push_cast; rfl
  have hD2 : ((Real.digamma ((z + 2) / 2) : ℝ) : ℂ) = Complex.digamma (((z : ℂ) + 2) / 2) := by
    rw [← Complex.digamma_ofReal]; push_cast; rfl
  push_cast; rw [hG1, hG2, hD1, hD2]

/-- Real `tsum` form of `(4.1)` for `z ∈ ℝ \ {-1, -2, -3, ...}`. -/
theorem tsum_centralBinom_div_sq_real {z : ℝ} (hz : ∀ n : ℕ, z + (n : ℝ) + 1 ≠ 0) :
    (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1 + z) ^ 2)) =
      Real.sqrt Real.pi / 4 * (Real.Gamma ((z + 1) / 2) / Real.Gamma ((z + 2) / 2)) *
        (Real.digamma ((z + 2) / 2) - Real.digamma ((z + 1) / 2)) :=
  (hasSum_centralBinom_div_sq_real hz).tsum_eq

private lemma analyticAt_centralBinom_series_sq {z₀ : ℂ}
    (hz₀ : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z₀ ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ 2)
      z₀ := by
  let F : ℂ → ℂ := fun w ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + w)
  refine (analyticOnNhd_centralBinom_series z₀ hz₀).deriv.neg.congr ?_
  filter_upwards [isOpen_compl_neg_odd_nat.mem_nhds hz₀] with w hw
  change -deriv (fun z : ℂ ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z)) w = _
  rw [(hasDerivAt_centralBinom_series hw).deriv, neg_neg]

/-- Removable-singularity limit form of `(4.1)` for all `z₀ : ℂ` avoiding `-1, -3, -5, ...`
(covering negative even integers `z₀ = -2m`, `m ≥ 1`). -/
theorem tendsto_centralBinom_div_sq_gamma_digamma {z₀ : ℂ}
    (hz₀ : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z₀ ≠ 0) :
    Tendsto
      (fun z : ℂ ↦ (Real.sqrt Real.pi : ℂ) / 4 *
        (Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2)) *
        (Complex.digamma ((z + 2) / 2) - Complex.digamma ((z + 1) / 2)))
      (𝓝[≠] z₀)
      (𝓝 (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z₀) ^ 2))) := by
  have hts : (∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z₀) ^ 2) =
      ∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z₀) ^ 2) :=
    tsum_congr fun k ↦ centralBinomHalf_div_eq_complex k _
  have hlim : Tendsto
      (fun z : ℂ ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ 2)
      (𝓝[≠] z₀)
      (𝓝 (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z₀) ^ 2))) :=
    hts ▸ (analyticAt_centralBinom_series_sq hz₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_compl_neg_int_add_one z₀] with z hz
  exact tsum_centralBinomHalf_div_sq hz

/-! ### Corollary 4.2: Nonnegative Integer Squared-Denominator Series -/

private lemma factorial_two_mul_eq_cb (m : ℕ) :
    ((2 * m).factorial : ℂ) = (Nat.centralBinom m : ℂ) * (m.factorial : ℂ) ^ 2 := by
  have hnat : Nat.centralBinom m * m.factorial * m.factorial = (2 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left m zero_lt_two)
    rwa [show 2 * m - m = m by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  have hc : (Nat.centralBinom m : ℂ) * (m.factorial : ℂ) * (m.factorial : ℂ) =
      ((2 * m).factorial : ℂ) := by exact_mod_cast hnat
  linear_combination -hc

/-- Ratio `Γ(m) / Γ(m + 1/2) = 4^m / (m * (2m choose m) * √π)` for `m ≥ 1` (`(4.9)`). -/
theorem gamma_nat_div_gamma_nat_add_one_half {m : ℕ} (hm : 1 ≤ m) :
    Complex.Gamma (m : ℂ) / Complex.Gamma ((m : ℂ) + 1 / 2) =
      4 ^ m / ((m : ℂ) * (Nat.centralBinom m : ℂ) * (Real.sqrt Real.pi : ℂ)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Gamma_nat_add_one_half q.succ, factorial_two_mul_eq_cb q.succ, Nat.succ_eq_add_one,
    show ((q + 1 : ℕ) : ℂ) = (q : ℂ) + 1 by push_cast; ring, Complex.Gamma_nat_eq_factorial,
    Nat.factorial_succ q]
  have hqfac : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hcb : (Nat.centralBinom (q + 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero _)
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  push_cast; field_simp [hqfac, hcb, hsqrt]

/-- Difference `ψ(m + 1/2) - ψ(m) = 2 H_{2m} - 2 H_m + 1/m - 2 log 2` for `m ≥ 1` (`(4.10)`). -/
theorem digamma_nat_add_one_half_sub_digamma_nat {m : ℕ} (hm : 1 ≤ m) :
    Complex.digamma ((m : ℂ) + 1 / 2) - Complex.digamma (m : ℂ) =
      2 * (harmonic (2 * m) : ℂ) - 2 * (harmonic m : ℂ) + 1 / (m : ℂ) - 2 * (Real.log 2 : ℂ) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [digamma_nat_add_one_half q.succ, Nat.succ_eq_add_one,
    show ((q + 1 : ℕ) : ℂ) = (q : ℂ) + 1 by push_cast; ring,
    Complex.digamma_nat_add_one q, harmonic_succ q]
  push_cast; field_simp; ring

/-- **Corollary 4.2 (`(4.2)`, complex `HasSum`)**: for all `m ≥ 1`,
`∑ (2k choose k) / (4^k (2k + 2m)^2) =`
`2^(2m - 1) / (m (2m choose m)) * (H_{2m} - H_m + 1/(2m) - log 2)`. -/
theorem hasSum_centralBinom_div_even_sq {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 2 * (m : ℂ)) ^ 2))
      (2 ^ (2 * m - 1) / ((m : ℂ) * (Nat.centralBinom m : ℂ)) *
        ((harmonic (2 * m) : ℂ) - (harmonic m : ℂ) + 1 / (2 * (m : ℂ)) - (Real.log 2 : ℂ))) := by
  have hz : ∀ n : ℕ, (2 * (m : ℂ) - 1) + (n : ℂ) + 1 ≠ 0 := fun n h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.one_re, Complex.zero_re] at hr
    have hmR : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := hasSum_centralBinom_div_sq hz
  rw [show (2 * (m : ℂ) - 1 + 1) / 2 = (m : ℂ) by ring,
    show (2 * (m : ℂ) - 1 + 2) / 2 = (m : ℂ) + 1 / 2 by ring,
    gamma_nat_div_gamma_nat_add_one_half hm, digamma_nat_add_one_half_sub_digamma_nat hm] at h
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcb : (Nat.centralBinom m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero m)
  have h4pow : (4 : ℂ) ^ m = 2 * (2 : ℂ) ^ (2 * m - 1) := by
    rw [show (4 : ℂ) ^ m = (2 : ℂ) ^ (2 * m) by rw [pow_mul]; norm_num]
    conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ']
  refine (h.congr_fun fun k ↦ ?_).trans_eq ?_
  · congr 2; ring
  · congr 1; rw [h4pow]; field_simp [hsqrt, hm_ne, hcb]; ring

/-- Complex `tsum` form of `(4.2)`. -/
theorem tsum_centralBinom_div_even_sq {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 2 * (m : ℂ)) ^ 2)) =
      2 ^ (2 * m - 1) / ((m : ℂ) * (Nat.centralBinom m : ℂ)) *
        ((harmonic (2 * m) : ℂ) - (harmonic m : ℂ) + 1 / (2 * (m : ℂ)) - (Real.log 2 : ℂ)) :=
  (hasSum_centralBinom_div_even_sq hm).tsum_eq

/-- Real `HasSum` form of `(4.2)` for `m ≥ 1`. -/
theorem hasSum_centralBinom_div_even_sq_real {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 2 * (m : ℝ)) ^ 2))
      (2 ^ (2 * m - 1) / ((m : ℝ) * (Nat.centralBinom m : ℝ)) *
        ((harmonic (2 * m) : ℝ) - (harmonic m : ℝ) + 1 / (2 * (m : ℝ)) - Real.log 2)) :=
  real_hasSum_of_complex (hasSum_centralBinom_div_even_sq hm)
    (fun k ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` form of `(4.2)` for `m ≥ 1`. -/
theorem tsum_centralBinom_div_even_sq_real {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 2 * (m : ℝ)) ^ 2)) =
      2 ^ (2 * m - 1) / ((m : ℝ) * (Nat.centralBinom m : ℝ)) *
        ((harmonic (2 * m) : ℝ) - (harmonic m : ℝ) + 1 / (2 * (m : ℝ)) - Real.log 2) :=
  (hasSum_centralBinom_div_even_sq_real hm).tsum_eq

/-- **Corollary 4.2 (`(4.3)`, complex `HasSum`)**: for all `m : ℕ`,
`∑ (2k choose k) / (4^k (2k + 2m + 1)^2) = π (2m choose m) / 2^(2m+1) * (H_m - H_{2m} + log 2)`.
-/
theorem hasSum_centralBinom_div_odd_sq (m : ℕ) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 2 * (m : ℂ) + 1) ^ 2))
      ((Real.pi : ℂ) * (Nat.centralBinom m : ℂ) / 2 ^ (2 * m + 1) *
        ((harmonic m : ℂ) - (harmonic (2 * m) : ℂ) + (Real.log 2 : ℂ))) := by
  have hz : ∀ n : ℕ, (2 * (m : ℂ)) + (n : ℂ) + 1 ≠ 0 := fun n h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.one_re, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  have h := hasSum_centralBinom_div_sq hz
  rw [show (2 * (m : ℂ) + 1) / 2 = (m : ℂ) + 1 / 2 by ring,
    show (2 * (m : ℂ) + 2) / 2 = (m : ℂ) + 1 by ring,
    Gamma_nat_add_one_half m, Complex.Gamma_nat_eq_factorial,
    factorial_two_mul_eq_cb m, Complex.digamma_nat_add_one m, digamma_nat_add_one_half m] at h
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hpisq : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have h4pow : (4 : ℂ) ^ m = (2 : ℂ) ^ (2 * m) := by rw [pow_mul]; norm_num
  refine (h.congr_fun fun k ↦ ?_).trans_eq ?_
  · congr 2; ring
  · congr 1
    field_simp [hfac, pow_ne_zero m (by norm_num : (4 : ℂ) ≠ 0)]
    rw [show (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) by rw [sq, hpisq], h4pow, pow_succ]
    ring

/-- Complex `tsum` form of `(4.3)`. -/
theorem tsum_centralBinom_div_odd_sq (m : ℕ) :
    (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 2 * (m : ℂ) + 1) ^ 2)) =
      (Real.pi : ℂ) * (Nat.centralBinom m : ℂ) / 2 ^ (2 * m + 1) *
        ((harmonic m : ℂ) - (harmonic (2 * m) : ℂ) + (Real.log 2 : ℂ)) :=
  (hasSum_centralBinom_div_odd_sq m).tsum_eq

/-- Real `HasSum` form of `(4.3)` for all `m : ℕ`. -/
theorem hasSum_centralBinom_div_odd_sq_real (m : ℕ) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 2 * (m : ℝ) + 1) ^ 2))
      (Real.pi * (Nat.centralBinom m : ℝ) / 2 ^ (2 * m + 1) *
        ((harmonic m : ℝ) - (harmonic (2 * m) : ℝ) + Real.log 2)) :=
  real_hasSum_of_complex (hasSum_centralBinom_div_odd_sq m)
    (fun k ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` form of `(4.3)` for all `m : ℕ`. -/
theorem tsum_centralBinom_div_odd_sq_real (m : ℕ) :
    (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 2 * (m : ℝ) + 1) ^ 2)) =
      Real.pi * (Nat.centralBinom m : ℝ) / 2 ^ (2 * m + 1) *
        ((harmonic m : ℝ) - (harmonic (2 * m) : ℝ) + Real.log 2) :=
  (hasSum_centralBinom_div_odd_sq_real m).tsum_eq

/-- Evaluation `(4.4)`: `∑ (2k choose k) / (4^k (2k + 1)^2) = π log 2 / 2`. -/
theorem tsum_centralBinom_div_two_mul_add_one_sq :
    (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) + 1) ^ 2)) =
      Real.pi * Real.log 2 / 2 := by
  have h := tsum_centralBinom_div_odd_sq_real 0
  simp only [Nat.cast_zero, mul_zero, add_zero, harmonic_zero, Rat.cast_zero, sub_zero, zero_add,
    Nat.centralBinom_zero, Nat.cast_one, mul_one, pow_one] at h
  linarith

/-- Evaluation `(4.5)`: `∑ (2k choose k) / (4^k (2k + 2)^2) = 1 - log 2`. -/
theorem tsum_centralBinom_div_two_mul_add_two_sq :
    (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) + 2) ^ 2)) = 1 - Real.log 2 := by
  have h := tsum_centralBinom_div_even_sq_real (m := 1) le_rfl
  have hh1 : harmonic 1 = 1 := by simp [harmonic_succ]
  have hh2 : harmonic 2 = 3 / 2 := by norm_num [harmonic_succ]
  have hcb : Nat.centralBinom 1 = 2 := by decide
  simp only [Nat.cast_one, mul_one, show 2 * 1 - 1 = 1 from rfl, pow_one, show 2 * 1 = 2 from rfl,
    hh1, hh2, hcb] at h
  push_cast at h; linarith

/-- Evaluation `(4.6)`: `∑ (2k choose k) / (4^k (2k + 3)^2) = π / 8 * (-1 + 2 log 2)`. -/
theorem tsum_centralBinom_div_two_mul_add_three_sq :
    (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) + 3) ^ 2)) =
      Real.pi / 8 * (-1 + 2 * Real.log 2) := by
  have h := tsum_centralBinom_div_odd_sq_real 1
  have hh1 : harmonic 1 = 1 := by simp [harmonic_succ]
  have hh2 : harmonic 2 = 3 / 2 := by norm_num [harmonic_succ]
  have hcb : Nat.centralBinom 1 = 2 := by decide
  simp only [Nat.cast_one, mul_one, show 2 * 1 + 1 = 3 from rfl, show 2 * 1 = 2 from rfl, hh1, hh2,
    hcb] at h
  rw [show (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) + 3) ^ 2)) =
      ∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) + 2 + 1) ^ 2) by
    congr 1; ext k; ring_nf, h]
  push_cast; ring

/-- Evaluation `(4.7)`: `∑ (2k choose k) / (4^k (2k + 4)^2) = 5 / 9 - 2 / 3 * log 2`. -/
theorem tsum_centralBinom_div_two_mul_add_four_sq :
    (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) + 4) ^ 2)) =
      5 / 9 - 2 / 3 * Real.log 2 := by
  have h := tsum_centralBinom_div_even_sq_real (m := 2) (by decide)
  have hh2 : harmonic 2 = 3 / 2 := by norm_num [harmonic_succ]
  have hh4 : harmonic 4 = 25 / 12 := by norm_num [harmonic_succ]
  have hcb : Nat.centralBinom 2 = 6 := by decide
  simp only [Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num, show 2 * 2 - 1 = 3 from rfl,
    show 2 * 2 = 4 from rfl, hh2, hh4, hcb] at h
  rw [h]; push_cast; ring

/-! ### Corollary 4.3: Negative Even Integer Squared-Denominator Series -/

private lemma tendsto_inv_Gamma_one_sub_at_nat {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun μ : ℂ ↦ (Complex.Gamma (1 - μ))⁻¹) (𝓝[≠] (m : ℂ)) (𝓝 0) := by
  have hc : ContinuousAt (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) (1 - (m : ℂ)) :=
    Complex.differentiable_one_div_Gamma.continuous.continuousAt
  have hlin : ContinuousAt (fun μ : ℂ ↦ 1 - μ) (m : ℂ) := continuousAt_const.sub continuousAt_id
  have h0 : (Complex.Gamma (1 - (m : ℂ)))⁻¹ = 0 := by
    rw [show 1 - (m : ℂ) = -((m - 1 : ℕ) : ℂ) by rw [Nat.cast_sub hm, Nat.cast_one]; ring,
      Complex.Gamma_neg_nat_eq_zero, inv_zero]
  rw [← h0]
  exact (hc.comp_of_eq hlin rfl).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_digamma_div_Gamma_one_sub_at_nat {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun μ : ℂ ↦ Complex.digamma (1 - μ) / Complex.Gamma (1 - μ))
      (𝓝[≠] (m : ℂ)) (𝓝 ((-1 : ℂ) ^ m * ((m - 1).factorial : ℂ))) := by
  have hmap : Tendsto (fun μ : ℂ ↦ 1 - μ) (𝓝[≠] (m : ℂ)) (𝓝[≠] (1 - (m : ℂ))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : μ ≠ (m : ℂ)) hEq
    have hEq' : 1 - μ = 1 - (m : ℂ) := hEq
    exact hμ (by linear_combination -hEq')
  exact (tendsto_digamma_div_Gamma_one_sub hm).comp hmap

private lemma tendsto_neg_two_mul (m : ℕ) :
    Tendsto (fun μ : ℂ ↦ -2 * μ) (𝓝[≠] (m : ℂ)) (𝓝[≠] (-2 * (m : ℂ))) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨(continuousAt_const.mul continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with μ (hμ : μ ≠ (m : ℂ)) hEq
  have hEq' : -2 * μ = -2 * (m : ℂ) := hEq
  exact hμ (by linear_combination -hEq' / 2)

private lemma tendsto_Gamma_one_half_sub_at_nat (m : ℕ) :
    Tendsto (fun μ : ℂ ↦ Complex.Gamma (1 / 2 - μ)) (𝓝[≠] (m : ℂ))
      (𝓝 (Complex.Gamma (1 / 2 - (m : ℂ)))) := by
  have hne : ∀ n : ℕ, (1 / 2 - (m : ℂ)) ≠ -(n : ℂ) := fun n h ↦
    neg_two_mul_ne_neg_odd m n (by linear_combination 2 * h)
  have hlin : ContinuousAt (fun μ : ℂ ↦ 1 / 2 - μ) (m : ℂ) :=
    continuousAt_const.sub continuousAt_id
  exact ((Complex.differentiableAt_Gamma _ hne).continuousAt.comp_of_eq hlin rfl).tendsto.mono_left
    nhdsWithin_le_nhds

private lemma tendsto_digamma_one_half_sub_at_nat (m : ℕ) :
    Tendsto (fun μ : ℂ ↦ Complex.digamma (1 / 2 - μ)) (𝓝[≠] (m : ℂ))
      (𝓝 (Complex.digamma (1 / 2 - (m : ℂ)))) := by
  have hne : ∀ n : ℕ, (1 / 2 - (m : ℂ)) + (n : ℂ) ≠ 0 := fun n h ↦
    neg_two_mul_ne_neg_odd m n (by linear_combination 2 * h)
  have hlin : ContinuousAt (fun μ : ℂ ↦ 1 / 2 - μ) (m : ℂ) :=
    continuousAt_const.sub continuousAt_id
  have hpoly : Complex.digamma = Complex.polygamma 0 :=
    funext fun w ↦ (Complex.polygamma_zero w).symm
  rw [hpoly]
  exact ((Complex.differentiableAt_polygamma 0 hne).continuousAt.comp_of_eq
    hlin rfl).tendsto.mono_left nhdsWithin_le_nhds

/-- **Corollary 4.3 (`(4.11)`, complex `HasSum`)**: for all `m ≥ 1`,
`∑_{k=0}^∞ (2k choose k) / (4^k (2k + 1 - 2m)^2) = 4^(m - 1) π / (m (2m choose m))`. -/
theorem hasSum_centralBinom_div_neg_even_sq {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 - 2 * (m : ℂ)) ^ 2))
      (4 ^ (m - 1) * (Real.pi : ℂ) / ((m : ℂ) * (Nat.centralBinom m : ℂ))) := by
  let z₀ : ℂ := -2 * (m : ℂ)
  have hlim_mu := ((tendsto_centralBinom_div_sq_gamma_digamma (neg_two_mul_ne_neg_odd m)).comp
    (tendsto_neg_two_mul m)).congr fun μ ↦ by
    rw [Function.comp_apply, show (-2 * μ + 1) / 2 = 1 / 2 - μ by ring,
      show (-2 * μ + 2) / 2 = 1 - μ by ring]
  have hrhs_lim : Tendsto
      (fun μ : ℂ ↦ (Real.sqrt Real.pi : ℂ) / 4 *
        (Complex.Gamma (1 / 2 - μ) / Complex.Gamma (1 - μ)) *
        (Complex.digamma (1 - μ) - Complex.digamma (1 / 2 - μ)))
      (𝓝[≠] (m : ℂ))
      (𝓝 ((Real.sqrt Real.pi : ℂ) / 4 * Complex.Gamma (1 / 2 - (m : ℂ)) *
        ((-1 : ℂ) ^ m * ((m - 1).factorial : ℂ)))) := by
    have hprod := ((tendsto_const_nhds (x := (Real.sqrt Real.pi : ℂ) / 4)).mul
      (tendsto_Gamma_one_half_sub_at_nat m)).mul
      ((tendsto_digamma_div_Gamma_one_sub_at_nat hm).sub
        ((tendsto_digamma_one_half_sub_at_nat m).mul (tendsto_inv_Gamma_one_sub_at_nat hm)))
    rw [mul_zero, sub_zero] at hprod
    exact hprod.congr fun μ ↦ by ring
  have heq := tendsto_nhds_unique hlim_mu hrhs_lim
  rw [show (1 / 2 - (m : ℂ)) = -(m : ℂ) + 1 / 2 by ring, Gamma_neg_nat_add_one_half m,
    factorial_two_mul_eq_cb m] at heq
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcb_ne : (Nat.centralBinom m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero m)
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1_fac : ((m - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpisq : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have hm_fac_rel : (m : ℂ) * ((m - 1).factorial : ℂ) = (m.factorial : ℂ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega : m ≠ 0)
  have hsign : (-1 : ℂ) ^ m * (-4 : ℂ) ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
  have h4pow : (4 : ℂ) ^ m = 4 * (4 : ℂ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hval : (Real.sqrt Real.pi : ℂ) / 4 *
      ((-4 : ℂ) ^ m * (m.factorial : ℂ) * (Real.sqrt Real.pi : ℂ) /
        ((Nat.centralBinom m : ℂ) * (m.factorial : ℂ) ^ 2)) *
      ((-1 : ℂ) ^ m * ((m - 1).factorial : ℂ)) =
      4 ^ (m - 1) * (Real.pi : ℂ) / ((m : ℂ) * (Nat.centralBinom m : ℂ)) := by
    field_simp [hfac, hcb_ne, hm1_fac, hm_ne]
    calc _ = ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) *
          ((-1 : ℂ) ^ m * (-4 : ℂ) ^ m) * ((m : ℂ) * ((m - 1).factorial : ℂ)) := by rw [sq]; ring
      _ = (Real.pi : ℂ) * (4 * (4 : ℂ) ^ (m - 1)) * (m.factorial : ℂ) := by
          rw [hpisq, hsign, h4pow, hm_fac_rel]
      _ = _ := by ring
  rw [hval] at heq
  have hsum := (summable_centralBinom_div_sq z₀).hasSum
  rw [heq] at hsum
  exact hsum.congr_fun fun k ↦ by dsimp [z₀]; congr 2; ring

/-- Complex `tsum` form of `(4.11)`. -/
theorem tsum_centralBinom_div_neg_even_sq {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 - 2 * (m : ℂ)) ^ 2)) =
      4 ^ (m - 1) * (Real.pi : ℂ) / ((m : ℂ) * (Nat.centralBinom m : ℂ)) :=
  (hasSum_centralBinom_div_neg_even_sq hm).tsum_eq

/-- Real `HasSum` form of `(4.11)` for `m ≥ 1`. -/
theorem hasSum_centralBinom_div_neg_even_sq_real {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1 - 2 * (m : ℝ)) ^ 2))
      (4 ^ (m - 1) * Real.pi / ((m : ℝ) * (Nat.centralBinom m : ℝ))) :=
  real_hasSum_of_complex (hasSum_centralBinom_div_neg_even_sq hm)
    (fun k ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` form of `(4.11)` for `m ≥ 1`. -/
theorem tsum_centralBinom_div_neg_even_sq_real {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1 - 2 * (m : ℝ)) ^ 2)) =
      4 ^ (m - 1) * Real.pi / ((m : ℝ) * (Nat.centralBinom m : ℝ)) :=
  (hasSum_centralBinom_div_neg_even_sq_real hm).tsum_eq

/-! ### Corollary 4.4: Cubed Denominator Series and Trigamma Special Values -/

/-- Unconditional summability of `c_k / (2k + 1 + z)^3` for every `z : ℂ`. -/
theorem summable_centralBinomHalf_div_cube (z : ℂ) :
    Summable (fun k : ℕ ↦ (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ 3) :=
  summable_centralBinomHalf_div_pow_aux 2 z

/-- Unconditional summability of `(2k choose k) / (4^k (2k + 1 + z)^3)` for every `z : ℂ`. -/
theorem summable_centralBinom_div_cube (z : ℂ) :
    Summable (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z) ^ 3)) :=
  (summable_centralBinomHalf_div_cube z).congr fun k ↦ centralBinomHalf_div_eq_complex k _

/-- **Corollary 4.4 (`(4.15)`, `HasSum` in `c_k` form)** for `z ∈ ℂ \ {-1, -2, -3, ...}`. -/
theorem hasSum_centralBinomHalf_div_cube {z : ℂ} (hz : ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0) :
    HasSum (fun k : ℕ ↦ (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ 3)
      ((Real.sqrt Real.pi : ℂ) / 16 *
        (Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2)) *
        ((Complex.digamma ((z + 1) / 2) - Complex.digamma ((z + 2) / 2)) ^ 2 +
          Complex.polygamma 1 ((z + 1) / 2) - Complex.polygamma 1 ((z + 2) / 2))) := by
  have hz_odd : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0 := add_one_ne_neg_nat_of_re_pos hz
  let F : ℂ → ℂ := fun w ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + w) ^ 2
  let G : ℂ → ℂ := fun w ↦
    (Real.sqrt Real.pi : ℂ) / 4 *
      (Complex.Gamma ((w + 1) / 2) / Complex.Gamma ((w + 2) / 2)) *
      (Complex.digamma ((w + 2) / 2) - Complex.digamma ((w + 1) / 2))
  have hopen : IsOpen {w : ℂ | ∀ n : ℕ, w + (n : ℂ) + 1 ≠ 0} := by
    have heq : {w : ℂ | ∀ n : ℕ, w + (n : ℂ) + 1 ≠ 0} =
        (fun w : ℂ ↦ w + 1) ⁻¹' {w : ℂ | ∀ n : ℕ, w + (n : ℂ) ≠ 0} := by
      ext w; simp [add_right_comm]
    rw [heq]
    exact Complex.isOpen_forall_add_natCast_ne_zero.preimage (continuous_id.add continuous_const)
  have hev : F =ᶠ[𝓝 z] G := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact tsum_centralBinomHalf_div_sq hw
  have h1 := half_add_one_ne_neg_nat' hz
  have h2 := half_add_two_ne_neg_nat' hz
  have h1_pos : ∀ n : ℕ, (z + 1) / 2 + (n : ℂ) ≠ 0 := fun n h ↦ h1 n (by linear_combination h)
  have h2_pos : ∀ n : ℕ, (z + 2) / 2 + (n : ℂ) ≠ 0 := fun n h ↦ h2 n (by linear_combination h)
  have hG1 := ((hasDerivAt_Gamma_mul_digamma h1).comp z
    (hasDerivAt_half_add 1 z)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hG2 := ((hasDerivAt_Gamma_mul_digamma h2).comp z
    (hasDerivAt_half_add 2 z)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hG2_ne : Complex.Gamma ((z + 2) / 2) ≠ 0 := Complex.Gamma_ne_zero h2
  have hD1 := ((hasDerivAt_digamma_self h1_pos).comp z
    (hasDerivAt_half_add 1 z)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hD2 := ((hasDerivAt_digamma_self h2_pos).comp z
    (hasDerivAt_half_add 2 z)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hG_d : HasDerivAt G
      ((Real.sqrt Real.pi : ℂ) / 4 *
          (1 / 2 * Complex.Gamma ((z + 1) / 2) *
            (Complex.digamma ((z + 1) / 2) - Complex.digamma ((z + 2) / 2)) /
              Complex.Gamma ((z + 2) / 2)) *
          (Complex.digamma ((z + 2) / 2) - Complex.digamma ((z + 1) / 2)) +
        ((Real.sqrt Real.pi : ℂ) / 4 *
          (Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2))) *
          (1 / 2 * Complex.polygamma 1 ((z + 2) / 2) -
            1 / 2 * Complex.polygamma 1 ((z + 1) / 2))) z := by
    refine (((hG1.div hG2 hG2_ne).const_mul ((Real.sqrt Real.pi : ℂ) / 4) |>.mul
      (hD2.sub hD1)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        simp [G, Function.comp_def])).congr_deriv ?_
    dsimp; field_simp [hG2_ne]
  have hderiv_eq := ((hasDerivAt_centralBinomHalf_div_sq hz_odd).congr_of_eventuallyEq
    hev.symm).unique hG_d
  have hts : (∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ 3) =
      (Real.sqrt Real.pi : ℂ) / 16 *
        (Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2)) *
        ((Complex.digamma ((z + 1) / 2) - Complex.digamma ((z + 2) / 2)) ^ 2 +
          Complex.polygamma 1 ((z + 1) / 2) - Complex.polygamma 1 ((z + 2) / 2)) := by
    linear_combination -1 / 2 * hderiv_eq
  exact hts ▸ (summable_centralBinomHalf_div_cube z).hasSum

/-- `tsum` form of `(4.15)` in normalized `Real.centralBinomHalf` form. -/
theorem tsum_centralBinomHalf_div_cube {z : ℂ} (hz : ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0) :
    (∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ 3) =
      (Real.sqrt Real.pi : ℂ) / 16 *
        (Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2)) *
        ((Complex.digamma ((z + 1) / 2) - Complex.digamma ((z + 2) / 2)) ^ 2 +
          Complex.polygamma 1 ((z + 1) / 2) - Complex.polygamma 1 ((z + 2) / 2)) :=
  (hasSum_centralBinomHalf_div_cube hz).tsum_eq

/-- **Corollary 4.4 (`(4.15)`, complex `HasSum` in `Nat.centralBinom` form)** for
`z ∈ ℂ \ {-1, -2, -3, ...}`. -/
theorem hasSum_centralBinom_div_cube {z : ℂ} (hz : ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z) ^ 3))
      ((Real.sqrt Real.pi : ℂ) / 16 *
        (Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2)) *
        ((Complex.digamma ((z + 1) / 2) - Complex.digamma ((z + 2) / 2)) ^ 2 +
          Complex.polygamma 1 ((z + 1) / 2) - Complex.polygamma 1 ((z + 2) / 2))) :=
  (hasSum_centralBinomHalf_div_cube hz).congr_fun fun k ↦ (centralBinomHalf_div_eq_complex k _).symm

/-- `tsum` form of `(4.15)` in `Nat.centralBinom` form. -/
theorem tsum_centralBinom_div_cube {z : ℂ} (hz : ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0) :
    (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z) ^ 3)) =
      (Real.sqrt Real.pi : ℂ) / 16 *
        (Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2)) *
        ((Complex.digamma ((z + 1) / 2) - Complex.digamma ((z + 2) / 2)) ^ 2 +
          Complex.polygamma 1 ((z + 1) / 2) - Complex.polygamma 1 ((z + 2) / 2)) :=
  (hasSum_centralBinom_div_cube hz).tsum_eq

/-- Real `HasSum` form of `(4.15)` for `z ∈ ℝ \ {-1, -2, -3, ...}`. -/
theorem hasSum_centralBinom_div_cube_real {z : ℝ} (hz : ∀ n : ℕ, z + (n : ℝ) + 1 ≠ 0) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1 + z) ^ 3))
      (Real.sqrt Real.pi / 16 * (Real.Gamma ((z + 1) / 2) / Real.Gamma ((z + 2) / 2)) *
        ((Real.digamma ((z + 1) / 2) - Real.digamma ((z + 2) / 2)) ^ 2 +
          Real.polygamma 1 ((z + 1) / 2) - Real.polygamma 1 ((z + 2) / 2))) := by
  have hzc : ∀ n : ℕ, (z : ℂ) + (n : ℂ) + 1 ≠ 0 := fun n h ↦ hz n (by
    have hr := congrArg Complex.re h; simpa [Complex.add_re] using hr)
  have hp1 : ∀ n : ℕ, (((z + 1) / 2 : ℝ) : ℂ) + (n : ℂ) ≠ 0 := fun n h ↦
    half_add_one_ne_neg_nat' hzc n (by push_cast at h ⊢; linear_combination h)
  have hp2 : ∀ n : ℕ, (((z + 2) / 2 : ℝ) : ℂ) + (n : ℂ) ≠ 0 := fun n h ↦
    half_add_two_ne_neg_nat' hzc n (by push_cast at h ⊢; linear_combination h)
  refine real_hasSum_of_complex (hasSum_centralBinom_div_cube hzc)
    (fun k ↦ by push_cast; rfl) ?_
  have hG1 : ((Real.Gamma ((z + 1) / 2) : ℝ) : ℂ) = Complex.Gamma (((z : ℂ) + 1) / 2) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have hG2 : ((Real.Gamma ((z + 2) / 2) : ℝ) : ℂ) = Complex.Gamma (((z : ℂ) + 2) / 2) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have hD1 : ((Real.digamma ((z + 1) / 2) : ℝ) : ℂ) = Complex.digamma (((z : ℂ) + 1) / 2) := by
    rw [← Complex.digamma_ofReal]; push_cast; rfl
  have hD2 : ((Real.digamma ((z + 2) / 2) : ℝ) : ℂ) = Complex.digamma (((z : ℂ) + 2) / 2) := by
    rw [← Complex.digamma_ofReal]; push_cast; rfl
  have hP1 : ((Real.polygamma 1 ((z + 1) / 2) : ℝ) : ℂ) =
      Complex.polygamma 1 (((z : ℂ) + 1) / 2) := by
    rw [← Complex.polygamma_ofReal 1 hp1]; push_cast; rfl
  have hP2 : ((Real.polygamma 1 ((z + 2) / 2) : ℝ) : ℂ) =
      Complex.polygamma 1 (((z : ℂ) + 2) / 2) := by
    rw [← Complex.polygamma_ofReal 1 hp2]; push_cast; rfl
  push_cast; rw [hG1, hG2, hD1, hD2, hP1, hP2]

/-- Real `tsum` form of `(4.15)` for `z ∈ ℝ \ {-1, -2, -3, ...}`. -/
theorem tsum_centralBinom_div_cube_real {z : ℝ} (hz : ∀ n : ℕ, z + (n : ℝ) + 1 ≠ 0) :
    (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1 + z) ^ 3)) =
      Real.sqrt Real.pi / 16 * (Real.Gamma ((z + 1) / 2) / Real.Gamma ((z + 2) / 2)) *
        ((Real.digamma ((z + 1) / 2) - Real.digamma ((z + 2) / 2)) ^ 2 +
          Real.polygamma 1 ((z + 1) / 2) - Real.polygamma 1 ((z + 2) / 2)) :=
  (hasSum_centralBinom_div_cube_real hz).tsum_eq

private lemma analyticAt_centralBinom_series_cube {z₀ : ℂ}
    (hz₀ : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z₀ ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ 3)
      z₀ := by
  let F : ℂ → ℂ := fun w ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + w) ^ 2
  have hneg : AnalyticAt ℂ (fun w : ℂ ↦ (-1 / 2 : ℂ) * deriv F w) z₀ :=
    analyticAt_const.mul (analyticAt_centralBinom_series_sq hz₀).deriv
  refine hneg.congr ?_
  filter_upwards [isOpen_compl_neg_odd_nat.mem_nhds hz₀] with w hw
  rw [(hasDerivAt_centralBinomHalf_div_sq hw).deriv]; ring

/-- Removable-singularity limit form of `(4.15)` for all `z₀ : ℂ` avoiding `-1, -3, -5, ...`. -/
theorem tendsto_centralBinom_div_cube_gamma_polygamma {z₀ : ℂ}
    (hz₀ : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z₀ ≠ 0) :
    Tendsto
      (fun z : ℂ ↦ (Real.sqrt Real.pi : ℂ) / 16 *
        (Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2)) *
        ((Complex.digamma ((z + 1) / 2) - Complex.digamma ((z + 2) / 2)) ^ 2 +
          Complex.polygamma 1 ((z + 1) / 2) - Complex.polygamma 1 ((z + 2) / 2)))
      (𝓝[≠] z₀)
      (𝓝 (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z₀) ^ 3))) := by
  have hts : (∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z₀) ^ 3) =
      ∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z₀) ^ 3) :=
    tsum_congr fun k ↦ centralBinomHalf_div_eq_complex k _
  have hlim : Tendsto
      (fun z : ℂ ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ 3)
      (𝓝[≠] z₀)
      (𝓝 (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z₀) ^ 3))) :=
    hts ▸ (analyticAt_centralBinom_series_cube hz₀).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_compl_neg_int_add_one z₀] with z hz
  exact tsum_centralBinomHalf_div_cube hz

/-- Trigamma value `ψ'(1 / 2) = π^2 / 2`. -/
theorem polygamma_one_one_half_eq : Real.polygamma 1 (1 / 2) = Real.pi ^ 2 / 2 :=
  Real.polygamma_one_one_half

/-- Trigamma value `ψ'(1) = π^2 / 6`. -/
theorem polygamma_one_one_eq : Real.polygamma 1 1 = Real.pi ^ 2 / 6 :=
  Real.polygamma_one_one

/-- Trigamma value `ψ'(3 / 2) = π^2 / 2 - 4`. -/
theorem polygamma_one_three_halves_eq : Real.polygamma 1 (3 / 2) = Real.pi ^ 2 / 2 - 4 := by
  have h := Real.polygamma_add_one_of_pos (m := 1) le_rfl (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.polygamma_one_one_half] at h
  linarith [show (-1 : ℝ) ^ 1 * (Nat.factorial 1 : ℝ) / (1 / 2 : ℝ) ^ 2 = -4 by norm_num]

/-- Evaluation `(4.16)`: `∑ (2k choose k) / (4^k (2k + 1)^3) = π / 48 * (π^2 + 12 log^2 2)`. -/
theorem tsum_centralBinom_div_two_mul_add_one_cube :
    (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) + 1) ^ 3)) =
      Real.pi / 48 * (Real.pi ^ 2 + 12 * Real.log 2 ^ 2) := by
  have h := tsum_centralBinom_div_cube_real (z := 0) fun n ↦ by positivity
  have hd0 : Real.digamma (1 / 2) = -2 * Real.log 2 - Real.eulerMascheroniConstant := by
    simpa [harmonic_zero] using real_digamma_nat_add_one_half 0
  have hd1 : Real.digamma 1 = -Real.eulerMascheroniConstant := by
    simpa [harmonic_zero] using real_digamma_nat_add_one 0
  have hpisq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, show ((0 : ℝ) + 2) / 2 = 1 by norm_num,
    Real.Gamma_one_half_eq, Real.Gamma_one, div_one, hd0, hd1, polygamma_one_one_half_eq,
    polygamma_one_one_eq] at h
  rw [show (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) + 1) ^ 3)) =
      ∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) + 1 + 0) ^ 3) by
    congr 1; ext k; ring_nf, h]
  calc _ = (Real.sqrt Real.pi * Real.sqrt Real.pi) / 16 *
        (4 * Real.log 2 ^ 2 + Real.pi ^ 2 / 3) := by ring
    _ = _ := by rw [hpisq]; ring

/-- Evaluation `(4.17)`:
`∑ (2k choose k) / (4^k (2k + 2)^3) = 1 - π^2 / 24 - log 2 + log^2 2 / 2`. -/
theorem tsum_centralBinom_div_two_mul_add_two_cube :
    (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) + 2) ^ 3)) =
      1 - Real.pi ^ 2 / 24 - Real.log 2 + Real.log 2 ^ 2 / 2 := by
  have h := tsum_centralBinom_div_cube_real (z := 1) fun n ↦ by positivity
  have hd1 : Real.digamma 1 = -Real.eulerMascheroniConstant := by
    simpa [harmonic_zero] using real_digamma_nat_add_one 0
  have hd32 : Real.digamma (3 / 2) = 2 - 2 * Real.log 2 - Real.eulerMascheroniConstant := by
    have hr := real_digamma_nat_add_one_half 1
    have hh1 : harmonic 1 = 1 := by simp [harmonic_succ]
    have hh2 : harmonic 2 = 3 / 2 := by norm_num [harmonic_succ]
    simp only [Nat.cast_one, Nat.mul_one, hh1, hh2] at hr
    rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hr
    push_cast at hr; linarith
  have hG32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, show ((1 : ℝ) + 2) / 2 = 3 / 2 by norm_num,
    Real.Gamma_one, hG32, hd1, hd32, polygamma_one_one_eq, polygamma_one_three_halves_eq] at h
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [show (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) + 2) ^ 3)) =
      ∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) + 1 + 1) ^ 3) by
    congr 1; ext k; ring_nf, h]
  field_simp [hpi]; ring

/-! ### Corollary 4.5: Negative Even Integer Cubed-Denominator Series -/

/-- Algebraic rewrite `(4.22)` of the right-hand side of `(4.15)` at `z = -2μ`. -/
theorem gamma_digamma_polygamma_ratio_neg_two_mul_eq (μ : ℂ) :
    (Real.sqrt Real.pi : ℂ) / 16 *
        (Complex.Gamma ((-2 * μ + 1) / 2) / Complex.Gamma ((-2 * μ + 2) / 2)) *
        ((Complex.digamma ((-2 * μ + 1) / 2) - Complex.digamma ((-2 * μ + 2) / 2)) ^ 2 +
          Complex.polygamma 1 ((-2 * μ + 1) / 2) - Complex.polygamma 1 ((-2 * μ + 2) / 2)) =
      (Real.sqrt Real.pi : ℂ) / 16 * Complex.Gamma (1 / 2 - μ) *
        (-2 * Complex.digamma (1 / 2 - μ) * (Complex.digamma (1 - μ) / Complex.Gamma (1 - μ)) +
          (Complex.digamma (1 - μ) ^ 2 - Complex.polygamma 1 (1 - μ)) / Complex.Gamma (1 - μ) +
          (Complex.digamma (1 / 2 - μ) ^ 2 + Complex.polygamma 1 (1 / 2 - μ)) /
            Complex.Gamma (1 - μ)) := by
  rw [show (-2 * μ + 1) / 2 = 1 / 2 - μ by ring, show (-2 * μ + 2) / 2 = 1 - μ by ring]; ring

/-- **Corollary 4.5 (`(4.18)`, complex `HasSum`)**: for all `m ≥ 1`,
`∑_{k=0}^∞ (2k choose k) / (4^k (2k + 1 - 2m)^3) =`
`-4^(m-1) π / (m (2m choose m)) * (H_{2m} - H_m + 1/(2m) - log 2)`. -/
theorem hasSum_centralBinom_div_neg_even_cube {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 - 2 * (m : ℂ)) ^ 3))
      (-(4 ^ (m - 1) * (Real.pi : ℂ) / ((m : ℂ) * (Nat.centralBinom m : ℂ))) *
        ((harmonic (2 * m) : ℂ) - (harmonic m : ℂ) + 1 / (2 * (m : ℂ)) - (Real.log 2 : ℂ))) := by
  let z₀ : ℂ := -2 * (m : ℂ)
  have hlim_mu := ((tendsto_centralBinom_div_cube_gamma_polygamma (neg_two_mul_ne_neg_odd m)).comp
    (tendsto_neg_two_mul m)).congr fun μ ↦ gamma_digamma_polygamma_ratio_neg_two_mul_eq μ
  have hhalf_ne : ∀ n : ℕ, (1 / 2 - (m : ℂ)) + (n : ℂ) ≠ 0 := fun n h ↦
    neg_two_mul_ne_neg_odd m n (by linear_combination 2 * h)
  have hP_half : Tendsto (fun μ : ℂ ↦ Complex.polygamma 1 (1 / 2 - μ)) (𝓝[≠] (m : ℂ))
      (𝓝 (Complex.polygamma 1 (1 / 2 - (m : ℂ)))) := by
    have hlin : ContinuousAt (fun μ : ℂ ↦ 1 / 2 - μ) (m : ℂ) :=
      continuousAt_const.sub continuousAt_id
    exact ((Complex.differentiableAt_polygamma 1 hhalf_ne).continuousAt.comp_of_eq
      hlin rfl).tendsto.mono_left nhdsWithin_le_nhds
  have hreg_div_G : Tendsto
      (fun μ : ℂ ↦ (Complex.digamma (1 / 2 - μ) ^ 2 + Complex.polygamma 1 (1 / 2 - μ)) /
        Complex.Gamma (1 - μ)) (𝓝[≠] (m : ℂ)) (𝓝 0) := by
    have h := (((tendsto_digamma_one_half_sub_at_nat m).pow 2).add hP_half).mul
      (tendsto_inv_Gamma_one_sub_at_nat hm)
    rw [mul_zero] at h
    exact h.congr fun μ ↦ (div_eq_mul_inv _ _).symm
  have hrhs_lim : Tendsto
      (fun μ : ℂ ↦ (Real.sqrt Real.pi : ℂ) / 16 * Complex.Gamma (1 / 2 - μ) *
        (-2 * Complex.digamma (1 / 2 - μ) * (Complex.digamma (1 - μ) / Complex.Gamma (1 - μ)) +
          (Complex.digamma (1 - μ) ^ 2 - Complex.polygamma 1 (1 - μ)) / Complex.Gamma (1 - μ) +
          (Complex.digamma (1 / 2 - μ) ^ 2 + Complex.polygamma 1 (1 / 2 - μ)) /
            Complex.Gamma (1 - μ)))
      (𝓝[≠] (m : ℂ))
      (𝓝 ((Real.sqrt Real.pi : ℂ) / 16 * Complex.Gamma (1 / 2 - (m : ℂ)) *
        (-2 * Complex.digamma (1 / 2 - (m : ℂ)) * ((-1 : ℂ) ^ m * ((m - 1).factorial : ℂ)) +
          (-1 : ℂ) ^ (m - 1) * 2 * ((m - 1).factorial : ℂ) *
            ((Real.eulerMascheroniConstant : ℂ) - (harmonic (m - 1) : ℂ))))) := by
    have h := ((tendsto_const_nhds (x := (Real.sqrt Real.pi : ℂ) / 16)).mul
      (tendsto_Gamma_one_half_sub_at_nat m)).mul
      (((((tendsto_const_nhds (x := (-2 : ℂ))).mul
        (tendsto_digamma_one_half_sub_at_nat m)).mul
        (tendsto_digamma_div_Gamma_one_sub_at_nat hm)).add
        (tendsto_digamma_sq_sub_polygamma_one_sub_div_Gamma hm)).add hreg_div_G)
    rwa [add_zero] at h
  have heq := tendsto_nhds_unique hlim_mu hrhs_lim
  rw [digamma_one_half_sub_nat m, show (1 / 2 + (m : ℂ)) = (m : ℂ) + 1 / 2 by ring,
    digamma_nat_add_one_half m, show (1 / 2 - (m : ℂ)) = -(m : ℂ) + 1 / 2 by ring,
    Gamma_neg_nat_add_one_half m, factorial_two_mul_eq_cb m] at heq
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcb_ne : (Nat.centralBinom m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero m)
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1_fac : ((m - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpisq : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have hm_fac_rel : (m : ℂ) * ((m - 1).factorial : ℂ) = (m.factorial : ℂ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega : m ≠ 0)
  have hharm : (harmonic (m - 1) : ℂ) = (harmonic m : ℂ) - 1 / (m : ℂ) := by
    have hh := harmonic_succ (m - 1)
    rw [Nat.sub_add_cancel hm] at hh
    have hc : (harmonic m : ℂ) = (harmonic (m - 1) : ℂ) + 1 / (m : ℂ) := by
      rw [hh]; push_cast; rw [one_div]
    linear_combination -hc
  have hsign1 : (-4 : ℂ) ^ m * (-1 : ℂ) ^ m = 4 * (4 : ℂ) ^ (m - 1) := by
    rw [← mul_pow, show (-4 : ℂ) * -1 = 4 by norm_num]
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hsign2 : (-4 : ℂ) ^ m * (-1 : ℂ) ^ (m - 1) = -(4 * (4 : ℂ) ^ (m - 1)) := by
    have hm1 : (-1 : ℂ) ^ (m - 1) = -((-1 : ℂ) ^ m) := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      ring
    rw [hm1, mul_neg, hsign1]
  rw [hharm] at heq
  have hval : (Real.sqrt Real.pi : ℂ) / 16 *
      ((-4 : ℂ) ^ m * (m.factorial : ℂ) * (Real.sqrt Real.pi : ℂ) /
        ((Nat.centralBinom m : ℂ) * (m.factorial : ℂ) ^ 2)) *
      (-2 * (2 * (harmonic (2 * m) : ℂ) - (harmonic m : ℂ) - 2 * (Real.log 2 : ℂ) -
            (Real.eulerMascheroniConstant : ℂ)) *
          ((-1 : ℂ) ^ m * ((m - 1).factorial : ℂ)) +
        (-1 : ℂ) ^ (m - 1) * 2 * ((m - 1).factorial : ℂ) *
          ((Real.eulerMascheroniConstant : ℂ) - ((harmonic m : ℂ) - 1 / (m : ℂ)))) =
      -(4 ^ (m - 1) * (Real.pi : ℂ) / ((m : ℂ) * (Nat.centralBinom m : ℂ))) *
        ((harmonic (2 * m) : ℂ) - (harmonic m : ℂ) + 1 / (2 * (m : ℂ)) - (Real.log 2 : ℂ)) := by
    have hinv_fac : ((m - 1).factorial : ℂ) / (m.factorial : ℂ) = 1 / (m : ℂ) := by
      rw [← hm_fac_rel]; field_simp [hm_ne, hm1_fac]
    calc _ = ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) /
          (16 * (Nat.centralBinom m : ℂ)) * (((m - 1).factorial : ℂ) / (m.factorial : ℂ)) *
          ((-4 : ℂ) ^ m * (-1 : ℂ) ^ m * (-2 * (2 * (harmonic (2 * m) : ℂ) -
            (harmonic m : ℂ) - 2 * (Real.log 2 : ℂ) - (Real.eulerMascheroniConstant : ℂ))) +
          (-4 : ℂ) ^ m * (-1 : ℂ) ^ (m - 1) *
            (2 * ((Real.eulerMascheroniConstant : ℂ) - ((harmonic m : ℂ) - 1 / (m : ℂ))))) := by
          field_simp [hfac, hcb_ne]
      _ = (Real.pi : ℂ) / (16 * (Nat.centralBinom m : ℂ)) * (1 / (m : ℂ)) *
          (4 * (4 : ℂ) ^ (m - 1) * (-2 * (2 * (harmonic (2 * m) : ℂ) - (harmonic m : ℂ) -
            2 * (Real.log 2 : ℂ) - (Real.eulerMascheroniConstant : ℂ))) +
          -(4 * (4 : ℂ) ^ (m - 1)) * (2 * ((Real.eulerMascheroniConstant : ℂ) -
            ((harmonic m : ℂ) - 1 / (m : ℂ))))) := by
          rw [hpisq, hinv_fac, hsign1, hsign2]
      _ = _ := by field_simp [hm_ne, hcb_ne]; ring
  rw [hval] at heq
  have hsum := (summable_centralBinom_div_cube z₀).hasSum
  rw [heq] at hsum
  exact hsum.congr_fun fun k ↦ by dsimp [z₀]; congr 2; ring

/-- Complex `tsum` form of `(4.18)`. -/
theorem tsum_centralBinom_div_neg_even_cube {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 - 2 * (m : ℂ)) ^ 3)) =
      -(4 ^ (m - 1) * (Real.pi : ℂ) / ((m : ℂ) * (Nat.centralBinom m : ℂ))) *
        ((harmonic (2 * m) : ℂ) - (harmonic m : ℂ) + 1 / (2 * (m : ℂ)) - (Real.log 2 : ℂ)) :=
  (hasSum_centralBinom_div_neg_even_cube hm).tsum_eq

/-- Real `HasSum` form of `(4.18)` for `m ≥ 1`. -/
theorem hasSum_centralBinom_div_neg_even_cube_real {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1 - 2 * (m : ℝ)) ^ 3))
      (-(4 ^ (m - 1) * Real.pi / ((m : ℝ) * (Nat.centralBinom m : ℝ))) *
        ((harmonic (2 * m) : ℝ) - (harmonic m : ℝ) + 1 / (2 * (m : ℝ)) - Real.log 2)) :=
  real_hasSum_of_complex (hasSum_centralBinom_div_neg_even_cube hm)
    (fun k ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` form of `(4.18)` for `m ≥ 1`. -/
theorem tsum_centralBinom_div_neg_even_cube_real {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1 - 2 * (m : ℝ)) ^ 3)) =
      -(4 ^ (m - 1) * Real.pi / ((m : ℝ) * (Nat.centralBinom m : ℝ))) *
        ((harmonic (2 * m) : ℝ) - (harmonic m : ℝ) + 1 / (2 * (m : ℝ)) - Real.log 2) :=
  (hasSum_centralBinom_div_neg_even_cube_real hm).tsum_eq

end Papers.arxiv_2511_00109

end
