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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2511_00109.Basic
public import Papers.arxiv_2511_00109.BellPolygamma
public import Papers.arxiv_2511_00109.LinearZeta

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries

/-!
# Higher-Power Central Binomial Series via Complete Bell Polynomials

This module formalizes the infinite series theorems of Section 5 of Karl Dilcher and Christophe
Vignat, *Further Classes of Series Involving Central Binomial Coefficients*
(`arXiv:2511.00109v1`), evaluating $\sum_{k=0}^\infty \binom{2k}{k} / (4^k (2k + 1 + z)^{p+1})$
in terms of complete exponential Bell polynomials and polygamma differences, with explicit odd-
and even-power specializations at $z = 0$ and $z = 1$, concrete degree-$3$ and degree-$4$
evaluations, and the linear-in-zeta structure and $x_1$-derivative identities from the Section 5
Remark. All proofs hold under standard Lean axioms.

## Main declarations

- **Summability and iterated differentiation**: `summable_centralBinomHalf_div_pow`,
  `summable_centralBinom_div_pow`, `summable_centralBinomHalf_div_pow_real`,
  `summable_centralBinom_div_pow_real`, `hasDerivAt_centralBinomHalf_div_pow_series`,
  `iteratedDeriv_centralBinomHalf_series`, `hasSum_centralBinom_div_pow_eq_iteratedDeriv`,
  `tsum_centralBinom_div_pow_eq_iteratedDeriv`.
- **Bell–polygamma formula (Theorem 5.1)**: `iteratedDeriv_gamma_ratio_eq_completeBellPoly`,
  `hasSum_centralBinom_div_pow_eq_completeBellPoly`, `completeBellPoly_two_gDeriv`,
  `tsum_centralBinom_div_pow_eq_completeBellPoly`,
  `tendsto_centralBinom_div_pow_completeBellPoly`.
- **Specializations at $z = 0$ and $z = 1$ & Corollaries 5.4 and 5.5**:
  `hasSum_centralBinom_div_odd_pow_eq_bell`, `tsum_centralBinom_div_odd_pow_eq_bell`,
  `hasSum_centralBinom_div_odd_pow_four`, `tsum_centralBinom_div_odd_pow_four`,
  `hasSum_centralBinom_div_odd_pow_four_real`, `tsum_centralBinom_div_odd_pow_four_real`,
  `hasSum_centralBinom_div_odd_pow_five`, `tsum_centralBinom_div_odd_pow_five`,
  `hasSum_centralBinom_div_odd_pow_five_real`, `tsum_centralBinom_div_odd_pow_five_real`,
  `hasSum_centralBinom_div_even_pow_eq_bell`, `tsum_centralBinom_div_even_pow_eq_bell`,
  `hasSum_centralBinom_div_even_pow_four`, `tsum_centralBinom_div_even_pow_four`,
  `hasSum_centralBinom_div_even_pow_four_real`, `tsum_centralBinom_div_even_pow_four_real`,
  `hasSum_centralBinom_div_even_pow_five`, `tsum_centralBinom_div_even_pow_five`,
  `hasSum_centralBinom_div_even_pow_five_real`, `tsum_centralBinom_div_even_pow_five_real`.
- **Section 5 Remark identities & small-case recoveries**:
  `tsum_centralBinom_div_odd_pow_small_cases`, `tsum_centralBinom_div_even_pow_small_cases`,
  `hasDerivAt_bellOne_rhs_replace_log_two`, `tsum_centralBinom_div_even_pow_linear_zeta_decomp`,
  `tsum_centralBinom_div_odd_pow_linear_zeta_decomp`.

## Source correspondence

From `further6.tex` (Section 5, `arXiv:2511.00109v1`):

- `thm:5.1` / eq. `(5.5)` and `(5.7)`–`(5.11)`: `hasSum_centralBinom_div_pow_eq_iteratedDeriv`,
  `iteratedDeriv_gamma_ratio_eq_completeBellPoly`, `completeBellPoly_two_gDeriv`,
  `hasSum_centralBinom_div_pow_eq_completeBellPoly`,
  `tsum_centralBinom_div_pow_eq_completeBellPoly`,
  `tendsto_centralBinom_div_pow_completeBellPoly`.
- Eq. `(5.27)` & `cor:5.4` / eqs. `(5.28)`–`(5.29)` & `(1.1)`, `(4.4)`, `(4.16)` recovery:
  `hasSum_centralBinom_div_odd_pow_eq_bell`, `tsum_centralBinom_div_odd_pow_eq_bell`,
  `tsum_centralBinom_div_odd_pow_small_cases`, `hasSum_centralBinom_div_odd_pow_four`,
  `hasSum_centralBinom_div_odd_pow_four_real`, `hasSum_centralBinom_div_odd_pow_five`,
  `hasSum_centralBinom_div_odd_pow_five_real`.
- Eq. `(5.30)` & `cor:5.5` / eqs. `(5.31)`–`(5.32)` & `(1.1)`, `(4.5)`, `(4.17)` recovery:
  `hasSum_centralBinom_div_even_pow_eq_bell`, `tsum_centralBinom_div_even_pow_eq_bell`,
  `tsum_centralBinom_div_even_pow_small_cases`, `hasSum_centralBinom_div_even_pow_four`,
  `hasSum_centralBinom_div_even_pow_four_real`, `hasSum_centralBinom_div_even_pow_five`,
  `hasSum_centralBinom_div_even_pow_five_real`.
- Section 5 Remark (`x`-derivative relation & linear-in-zeta decompositions of `(5.30)` and
  `(5.27)`): `hasDerivAt_bellOne_rhs_replace_log_two`,
  `tsum_centralBinom_div_even_pow_linear_zeta_decomp`,
  `tsum_centralBinom_div_odd_pow_linear_zeta_decomp`.

## Formalization Notes

In the Section 5 Remark of `further6.tex` (`arXiv:2511.00109v1`), the linear-in-zeta coefficients
for `(5.30)` and `(5.27)` are printed as $(j - 1)/2^j$ and $\pi/8$ rather than the true
coefficients $(1 - 2^{1-j})/j$ and $(\pi/2)(1 - 2^{1-j})/j$ established in `LinearZeta` and
propagated here in `tsum_centralBinom_div_even_pow_linear_zeta_decomp` and
`tsum_centralBinom_div_odd_pow_linear_zeta_decomp`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators Nat Real

namespace Papers.arxiv_2511_00109

/-! ### Summability and Termwise Iterated Derivatives of Central Binomial Series -/

private lemma centralBinomHalf_le_inv_sqrt_succ' (k : ℕ) :
    Real.centralBinomHalf k ≤ 1 / Real.sqrt ((k : ℝ) + 1) := by
  refine (Real.centralBinomHalf_le_inv_sqrt k).trans ?_
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hk1)
    (Real.sqrt_le_sqrt (by linarith : (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 1))

private lemma norm_centralBinomHalf_div_pow_le (p : ℕ) {z : ℂ} {k : ℕ}
    (hk : ‖z‖ ≤ (k : ℝ)) :
    ‖(Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ (p + 1)‖ ≤
      ((k : ℝ) + 1) ^ (-3 / 2 : ℝ) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hden_ge : (k : ℝ) + 1 ≤ ‖(2 * k + 1 : ℂ) + z‖ := by
    have hnorm_nat : ‖(2 * (k : ℂ) + 1 : ℂ)‖ = 2 * (k : ℝ) + 1 := by
      have hcast : (2 * (k : ℂ) + 1 : ℂ) = (((2 * (k : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hcast, Complex.norm_of_nonneg (by positivity)]
    have htri := norm_sub_norm_le (2 * (k : ℂ) + 1) (-z)
    rw [sub_neg_eq_add, norm_neg, hnorm_nat] at htri
    have hcast : (2 * k + 1 : ℂ) + z = 2 * (k : ℂ) + 1 + z := by ring
    rw [hcast]
    linarith
  have hpow_ge : (k : ℝ) + 1 ≤ ‖((2 * k + 1 : ℂ) + z) ^ (p + 1)‖ := by
    rw [norm_pow]
    have h1_le : (1 : ℝ) ≤ ‖(2 * k + 1 : ℂ) + z‖ := hk1_ge1.trans hden_ge
    exact hden_ge.trans (le_self_pow₀ h1_le (Nat.succ_ne_zero p))
  have hnum : ‖(Real.centralBinomHalf k : ℂ)‖ ≤ 1 / Real.sqrt ((k : ℝ) + 1) := by
    rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_centralBinomHalf]
    exact centralBinomHalf_le_inv_sqrt_succ' k
  rw [norm_div]
  calc ‖(Real.centralBinomHalf k : ℂ)‖ / ‖((2 * k + 1 : ℂ) + z) ^ (p + 1)‖
      ≤ (1 / Real.sqrt ((k : ℝ) + 1)) / ((k : ℝ) + 1) :=
        div_le_div₀ (by positivity) hnum hk1_pos hpow_ge
    _ = ((k : ℝ) + 1) ^ (-3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, one_div, div_eq_mul_inv, ← Real.rpow_neg hk1_pos.le,
          ← Real.rpow_neg_one, ← Real.rpow_add hk1_pos]
        congr 1
        ring

private lemma summable_succ_rpow_neg_three_halves' :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-3 / 2 : ℝ)) := by
  have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-3 / 2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  exact ((summable_nat_add_iff 1).mpr hp).congr fun k ↦ by push_cast; rfl

/-- Unconditional summability of `‖(Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ (p + 1)‖`
for every `p : ℕ` and `z : ℂ`. -/
theorem summable_norm_centralBinomHalf_div_pow (p : ℕ) (z : ℂ) :
    Summable (fun k : ℕ ↦ ‖(Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ (p + 1)‖) := by
  let K : ℕ := ⌈‖z‖⌉₊
  rw [← summable_nat_add_iff K]
  refine ((summable_nat_add_iff K).mpr summable_succ_rpow_neg_three_halves').of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hk : ‖z‖ ≤ ((k + K : ℕ) : ℝ) :=
    (Nat.le_ceil ‖z‖).trans (by exact_mod_cast Nat.le_add_left K k)
  simpa [Nat.cast_add] using norm_centralBinomHalf_div_pow_le p hk

/-- Unconditional summability of `c_k / (2k + 1 + z) ^ (p + 1)` for every `p : ℕ` and `z : ℂ`. -/
theorem summable_centralBinomHalf_div_pow (p : ℕ) (z : ℂ) :
    Summable (fun k : ℕ ↦ (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ (p + 1)) :=
  (summable_norm_centralBinomHalf_div_pow p z).of_norm

/-- Unconditional summability of `(2k choose k) / (4 ^ k * (2k + 1 + z) ^ (p + 1))` for every
`p : ℕ` and `z : ℂ`. -/
theorem summable_centralBinom_div_pow (p : ℕ) (z : ℂ) :
    Summable (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z) ^ (p + 1))) :=
  (summable_centralBinomHalf_div_pow p z).congr fun k ↦ centralBinomHalf_div_eq_complex k _

/-- Unconditional summability of `c_k / (2k + 1 + z) ^ (p + 1)` in `ℝ`. -/
theorem summable_centralBinomHalf_div_pow_real (p : ℕ) (z : ℝ) :
    Summable (fun k : ℕ ↦ Real.centralBinomHalf k / (2 * k + 1 + z) ^ (p + 1)) := by
  obtain ⟨s, hs⟩ := summable_centralBinomHalf_div_pow p (z : ℂ)
  refine (Complex.reCLM.hasSum hs).summable.congr fun k ↦ ?_
  have hk : ((Real.centralBinomHalf k / (2 * k + 1 + z) ^ (p + 1) : ℝ) : ℂ) =
      (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + (z : ℂ)) ^ (p + 1) := by
    push_cast; rfl
  rw [Complex.reCLM_apply, ← hk, Complex.ofReal_re]

/-- Unconditional summability of `(2k choose k) / (4 ^ k * (2k + 1 + z) ^ (p + 1))` in `ℝ`. -/
theorem summable_centralBinom_div_pow_real (p : ℕ) (z : ℝ) :
    Summable (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1 + z) ^ (p + 1))) :=
  (summable_centralBinomHalf_div_pow_real p z).congr fun k ↦ centralBinomHalf_div_eq_real k _

/-- Termwise derivative of `∑' k, c_k / (2k + 1 + w) ^ (p + 1)` on `ℂ \ {-1, -3, -5, ...}`. -/
theorem hasDerivAt_centralBinomHalf_div_pow_series (p : ℕ) {z₀ : ℂ}
    (hz₀ : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z₀ ≠ 0) :
    HasDerivAt
      (fun w : ℂ ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + w) ^ (p + 1))
      (-((p + 1 : ℕ) : ℂ) *
        ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z₀) ^ (p + 2)) z₀ := by
  let K : ℕ := ⌈‖z₀‖ + 1⌉₊
  let tail : ℂ → ℂ := fun z ↦
    ∑' k : ℕ, (Real.centralBinomHalf (k + K) : ℂ) / (2 * ((k + K : ℕ) : ℂ) + 1 + z) ^ (p + 1)
  let pref : ℂ → ℂ := fun z ↦
    ∑ k ∈ Finset.range K, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ (p + 1)
  have hzn_ball : ∀ (k : ℕ) (z : ℂ), z ∈ Metric.ball z₀ 1 → ‖z‖ ≤ ((k + K : ℕ) : ℝ) := by
    intro k z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have h1 : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
    have hK : ‖z₀‖ + 1 ≤ (K : ℝ) := Nat.le_ceil _
    exact (by linarith : ‖z‖ ≤ ‖z₀‖ + 1).trans (hK.trans (by exact_mod_cast Nat.le_add_left K k))
  have hne_ball : ∀ (k : ℕ) (z : ℂ), z ∈ Metric.ball z₀ 1 →
      2 * ((k + K : ℕ) : ℂ) + 1 + z ≠ 0 := by
    intro k z hz
    have hzn := hzn_ball k z hz
    have htri := norm_sub_norm_le (2 * ((k + K : ℕ) : ℂ) + 1) (-z)
    rw [sub_neg_eq_add, norm_neg] at htri
    have hnat : ‖2 * ((k + K : ℕ) : ℂ) + 1‖ = 2 * ((k + K : ℕ) : ℝ) + 1 := by
      have hcast : (2 * ((k + K : ℕ) : ℂ) + 1 : ℂ) =
          (((2 * ((k + K : ℕ) : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hcast, Complex.norm_of_nonneg (by positivity)]
    rw [hnat] at htri
    exact norm_pos_iff.mp (by linarith)
  have hterm_deriv : ∀ (k : ℕ) (z : ℂ), 2 * (k : ℂ) + 1 + z ≠ 0 →
      HasDerivAt (fun w : ℂ ↦ (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + w) ^ (p + 1))
        (-((p + 1 : ℕ) : ℂ) *
          ((Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ (p + 2))) z := by
    intro k z hne
    have hlin : HasDerivAt (fun w : ℂ ↦ 2 * (k : ℂ) + 1 + w) 1 z := by
      simpa [Pi.add_def] using (hasDerivAt_const z (2 * (k : ℂ) + 1)).add (hasDerivAt_id z)
    have hpow : HasDerivAt (fun w : ℂ ↦ (2 * (k : ℂ) + 1 + w) ^ (p + 1))
        (((p + 1 : ℕ) : ℂ) * (2 * (k : ℂ) + 1 + z) ^ p) z := by
      simpa [Pi.pow_def, mul_one] using hlin.pow (p + 1)
    have hd := (hasDerivAt_const z (Real.centralBinomHalf k : ℂ)).div hpow
      (pow_ne_zero (p + 1) hne)
    refine hd.congr_deriv ?_
    have hp1 : ((2 * (k : ℂ) + 1 + z) ^ (p + 1)) ^ 2 =
        (2 * (k : ℂ) + 1 + z) ^ p * (2 * (k : ℂ) + 1 + z) ^ (p + 2) := by
      rw [← pow_mul, ← pow_add]
      congr 1; ring
    have hpz : (2 * (k : ℂ) + 1 + z) ^ p ≠ 0 := pow_ne_zero p hne
    have hp2 : (2 * (k : ℂ) + 1 + z) ^ (p + 2) ≠ 0 := pow_ne_zero (p + 2) hne
    rw [zero_mul, zero_sub, hp1]
    field_simp [hpz, hp2]
  have htail_sum :
      HasSum
        (fun k : ℕ ↦ -((p + 1 : ℕ) : ℂ) *
          ((Real.centralBinomHalf (k + K) : ℂ) /
            (2 * ((k + K : ℕ) : ℂ) + 1 + z₀) ^ (p + 2)))
        (deriv tail z₀) := by
    have hderiv_sum := Complex.hasSum_deriv_of_summable_norm
      ((summable_nat_add_iff K).mpr summable_succ_rpow_neg_three_halves')
      (fun k z hz ↦
        (hterm_deriv (k + K) z (hne_ball k z hz)).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball
      (fun k z hz ↦ by
        simpa [Nat.cast_add] using norm_centralBinomHalf_div_pow_le p (hzn_ball k z hz))
      (Metric.mem_ball_self zero_lt_one)
    exact hderiv_sum.congr_fun fun k ↦
      (hterm_deriv (k + K) z₀ (hne_ball k z₀ (Metric.mem_ball_self zero_lt_one))).deriv.symm
  have htail_diffAt : DifferentiableAt ℂ tail z₀ := by
    have hdo := Complex.differentiableOn_tsum_of_summable_norm
      ((summable_nat_add_iff K).mpr summable_succ_rpow_neg_three_halves')
      (fun k z hz ↦
        (hterm_deriv (k + K) z (hne_ball k z hz)).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball
      (fun k z hz ↦ by
        simpa [Nat.cast_add] using norm_centralBinomHalf_div_pow_le p (hzn_ball k z hz))
    exact hdo.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hpref_deriv : HasDerivAt pref
      (∑ k ∈ Finset.range K, -((p + 1 : ℕ) : ℂ) *
        ((Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z₀) ^ (p + 2))) z₀ :=
    HasDerivAt.fun_sum fun k _ ↦ hterm_deriv k z₀ (hz₀ k)
  have htotal := hpref_deriv.add htail_diffAt.hasDerivAt
  have heq :
      (fun z : ℂ ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ (p + 1)) =
        fun z ↦ pref z + tail z := by
    ext z
    exact ((summable_centralBinomHalf_div_pow p z).sum_add_tsum_nat_add K).symm
  have hsum_scaled :
      Summable (fun k : ℕ ↦ -((p + 1 : ℕ) : ℂ) *
        ((Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z₀) ^ (p + 2))) :=
    (summable_centralBinomHalf_div_pow (p + 1) z₀).mul_left (-((p + 1 : ℕ) : ℂ))
  have hsum_split := hsum_scaled.sum_add_tsum_nat_add K
  rw [htail_sum.tsum_eq] at hsum_split
  rw [heq]
  refine htotal.congr_deriv ?_
  rw [hsum_split, tsum_mul_left]

/-- Termwise $p$-th derivative of the central binomial series on `ℂ \ {-1, -3, -5, ...}`. -/
theorem iteratedDeriv_centralBinomHalf_series (p : ℕ) {z : ℂ}
    (hz : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0) :
    iteratedDeriv p (fun w : ℂ ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + w)) z =
      (-1 : ℂ) ^ p * (p.factorial : ℂ) *
        ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ (p + 1) := by
  induction p generalizing z with
  | zero => simp
  | succ p ih =>
    have hev :
        iteratedDeriv p
          (fun w : ℂ ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + w)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (-1 : ℂ) ^ p * (p.factorial : ℂ) *
          ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + w) ^ (p + 1) := by
      filter_upwards [isOpen_compl_neg_odd_nat.mem_nhds hz] with w hw
      exact ih hw
    rw [iteratedDeriv_succ, hev.deriv_eq,
      ((hasDerivAt_centralBinomHalf_div_pow_series p hz).const_mul
        ((-1 : ℂ) ^ p * (p.factorial : ℂ))).deriv]
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    ring

/-- Evaluation of $\sum_{k=0}^\infty \binom{2k}{k} / (4^k (2k + 1 + z)^{p+1})$ on all of
`ℂ \ {-1, -3, -5, ...}` via the $p$-th derivative of the Gamma quotient. -/
theorem hasSum_centralBinom_div_pow_eq_iteratedDeriv (p : ℕ) {z : ℂ}
    (hz : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z) ^ (p + 1)))
      ((-1 : ℂ) ^ p / (p.factorial : ℂ) *
        iteratedDeriv p
          (fun w : ℂ ↦ (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((w + 1) / 2) /
            Complex.Gamma ((w + 2) / 2)) z) := by
  have hev :
      (fun w : ℂ ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + w)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((w + 1) / 2) /
          Complex.Gamma ((w + 2) / 2) := by
    filter_upwards [isOpen_compl_neg_odd_nat.mem_nhds hz] with w hw
    exact tsum_centralBinomHalf_div_linear hw
  have hiter := (hev.iteratedDeriv p).eq_of_nhds.symm.trans
    (iteratedDeriv_centralBinomHalf_series p hz)
  have hfac : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hsign : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hval : (-1 : ℂ) ^ p / (p.factorial : ℂ) *
      iteratedDeriv p
        (fun w : ℂ ↦ (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((w + 1) / 2) /
          Complex.Gamma ((w + 2) / 2)) z =
      ∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z) ^ (p + 1)) := by
    rw [hiter]
    calc (-1 : ℂ) ^ p / (p.factorial : ℂ) *
          ((-1 : ℂ) ^ p * (p.factorial : ℂ) *
            ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ (p + 1))
        = ((-1 : ℂ) ^ p * (-1 : ℂ) ^ p) * ((p.factorial : ℂ) / (p.factorial : ℂ)) *
            ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ (p + 1) := by ring
      _ = ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z) ^ (p + 1) := by
          rw [hsign, div_self hfac, mul_one, one_mul]
      _ = ∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z) ^ (p + 1)) :=
          tsum_congr fun k ↦ centralBinomHalf_div_eq_complex k _
  rw [hval]
  exact (summable_centralBinom_div_pow p z).hasSum

/-- `tsum` form of `hasSum_centralBinom_div_pow_eq_iteratedDeriv`. -/
theorem tsum_centralBinom_div_pow_eq_iteratedDeriv (p : ℕ) {z : ℂ}
    (hz : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0) :
    (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z) ^ (p + 1))) =
      (-1 : ℂ) ^ p / (p.factorial : ℂ) *
        iteratedDeriv p
          (fun w : ℂ ↦ (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((w + 1) / 2) /
            Complex.Gamma ((w + 2) / 2)) z :=
  (hasSum_centralBinom_div_pow_eq_iteratedDeriv p hz).tsum_eq

/-! ### Theorem 5.1: Complete Bell Polynomial Representation -/

private lemma isOpen_compl_neg_pos_int :
    IsOpen {w : ℂ | ∀ n : ℕ, w + (n : ℂ) + 1 ≠ 0} := by
  have heq : {w : ℂ | ∀ n : ℕ, w + (n : ℂ) + 1 ≠ 0} =
      (fun w : ℂ ↦ w + 1) ⁻¹' {u : ℂ | ∀ n : ℕ, u + (n : ℂ) ≠ 0} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact forall_congr' fun n ↦ by rw [show w + 1 + (n : ℂ) = w + (n : ℂ) + 1 by ring]
  rw [heq]
  exact Complex.isOpen_forall_add_natCast_ne_zero.preimage (continuous_id.add continuous_const)

private lemma odd_ne_zero_of_compl_neg_pos_int {z : ℂ} (hz : ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0)
    (k : ℕ) : 2 * (k : ℂ) + 1 + z ≠ 0 := by
  intro h
  apply hz (2 * k)
  push_cast
  linear_combination h

private lemma hasDerivAt_gamma_ratio_mul_gDeriv {w : ℂ}
    (hw : ∀ n : ℕ, w + (n : ℂ) + 1 ≠ 0) :
    HasDerivAt
      (fun u : ℂ ↦ (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((u + 1) / 2) /
        Complex.Gamma ((u + 2) / 2))
      (gDeriv 1 w *
        ((Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((w + 1) / 2) /
          Complex.Gamma ((w + 2) / 2))) w := by
  have hne1 : ∀ m : ℕ, (w + 1) / 2 ≠ -(m : ℂ) := fun m hm ↦ by
    apply hw (2 * m); push_cast; linear_combination 2 * hm
  have hne2 : ∀ m : ℕ, (w + 2) / 2 ≠ -(m : ℂ) := fun m hm ↦ by
    apply hw (2 * m + 1); push_cast; linear_combination 2 * hm
  have hl1 : HasDerivAt (fun u : ℂ ↦ (u + 1) / 2) (2 : ℂ)⁻¹ w := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id w).add_const (1 : ℂ)).mul_const (2 : ℂ)⁻¹
  have hl2 : HasDerivAt (fun u : ℂ ↦ (u + 2) / 2) (2 : ℂ)⁻¹ w := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id w).add_const (2 : ℂ)).mul_const (2 : ℂ)⁻¹
  have hG1_ne : Complex.Gamma ((w + 1) / 2) ≠ 0 := Complex.Gamma_ne_zero hne1
  have hG2_ne : Complex.Gamma ((w + 2) / 2) ≠ 0 := Complex.Gamma_ne_zero hne2
  have hd1 : HasDerivAt (fun u : ℂ ↦ Complex.Gamma ((u + 1) / 2))
      (Complex.Gamma ((w + 1) / 2) * ((2 : ℂ)⁻¹ * Complex.digamma ((w + 1) / 2))) w := by
    have hdiff1 : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.Gamma ((u + 1) / 2)) w :=
      (Complex.differentiableAt_Gamma _ hne1).comp w hl1.differentiableAt
    have hlog1 := hl1.logDeriv_Gamma hne1
    rw [logDeriv_apply, div_eq_iff hG1_ne] at hlog1
    rw [mul_comm] at hlog1
    exact hlog1 ▸ hdiff1.hasDerivAt
  have hd2 : HasDerivAt (fun u : ℂ ↦ Complex.Gamma ((u + 2) / 2))
      (Complex.Gamma ((w + 2) / 2) * ((2 : ℂ)⁻¹ * Complex.digamma ((w + 2) / 2))) w := by
    have hdiff2 : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.Gamma ((u + 2) / 2)) w :=
      (Complex.differentiableAt_Gamma _ hne2).comp w hl2.differentiableAt
    have hlog2 := hl2.logDeriv_Gamma hne2
    rw [logDeriv_apply, div_eq_iff hG2_ne] at hlog2
    rw [mul_comm] at hlog2
    exact hlog2 ▸ hdiff2.hasDerivAt
  have hquot := (hd1.const_mul ((Real.sqrt Real.pi : ℂ) / 2)).div hd2 hG2_ne
  refine hquot.congr_deriv ?_
  rw [gDeriv_one]
  field_simp [hG2_ne]

private lemma iteratedDeriv_gDeriv_one (j : ℕ) {z : ℂ} (hz : ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0) :
    iteratedDeriv j (gDeriv 1) z = gDeriv (j + 1) z := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    have hev : iteratedDeriv j (gDeriv 1) =ᶠ[𝓝 z] gDeriv (j + 1) := by
      filter_upwards [isOpen_compl_neg_pos_int.mem_nhds hz] with w hw
      exact ih hw
    rw [iteratedDeriv_succ, hev.deriv_eq, deriv_gDeriv j hz]

private lemma analyticAt_gamma_ratio {z : ℂ} (hz : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0) :
    AnalyticAt ℂ
      (fun w : ℂ ↦ (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((w + 1) / 2) /
        Complex.Gamma ((w + 2) / 2)) z := by
  have hev :
      (fun w : ℂ ↦ ∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + w)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((w + 1) / 2) /
          Complex.Gamma ((w + 2) / 2) := by
    filter_upwards [isOpen_compl_neg_odd_nat.mem_nhds hz] with w hw
    exact tsum_centralBinomHalf_div_linear hw
  exact (analyticOnNhd_centralBinom_series z hz).congr hev

/-- Higher derivatives of $F(w) = \frac{\sqrt{\pi}}{2} \frac{\Gamma((w+1)/2)}{\Gamma((w+2)/2)}$
away from negative integers in terms of complete exponential Bell polynomials:
$F^{(p)}(z) = F(z) B_p(g^{(1)}(z), \dots, g^{(p)}(z))$. -/
theorem iteratedDeriv_gamma_ratio_eq_completeBellPoly (p : ℕ) {z : ℂ}
    (hz : ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0) :
    iteratedDeriv p
        (fun w : ℂ ↦ (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((w + 1) / 2) /
          Complex.Gamma ((w + 2) / 2)) z =
      ((Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((z + 1) / 2) /
        Complex.Gamma ((z + 2) / 2)) *
        Combinatorics.completeBellPoly p (fun k ↦ gDeriv k z) := by
  let F : ℂ → ℂ := fun w ↦
    (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((w + 1) / 2) / Complex.Gamma ((w + 2) / 2)
  change iteratedDeriv p F z = F z * Combinatorics.completeBellPoly p (fun k ↦ gDeriv k z)
  induction p using Nat.strong_induction_on generalizing z with
  | ind p ih =>
    cases p with
    | zero => simp [Combinatorics.completeBellPoly_zero]
    | succ p =>
      have hev_deriv : deriv F =ᶠ[𝓝 z] gDeriv 1 * F := by
        filter_upwards [isOpen_compl_neg_pos_int.mem_nhds hz] with w hw
        exact (hasDerivAt_gamma_ratio_mul_gDeriv hw).deriv
      have hg_cd : ContDiffAt ℂ p (gDeriv 1) z := (analyticAt_gDeriv 1 hz).contDiffAt
      have hF_cd : ContDiffAt ℂ p F z :=
        (analyticAt_gamma_ratio (odd_ne_zero_of_compl_neg_pos_int hz)).contDiffAt
      rw [iteratedDeriv_succ', (hev_deriv.iteratedDeriv p).eq_of_nhds,
        iteratedDeriv_mul hg_cd hF_cd,
        Combinatorics.completeBellPoly_succ_eq_sum_choose p (fun k ↦ gDeriv k z), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt : p - j < p + 1 := Nat.lt_succ_of_le (Nat.sub_le p j)
      rw [iteratedDeriv_gDeriv_one j hz, ih (p - j) hlt hz]
      ring

/-- **Theorem 5.1 (`(5.5)`)** on $\mathbb{C} \setminus \mathbb{Z}_{<0}$: pointwise `HasSum`
evaluation of $\sum_{k=0}^\infty \binom{2k}{k} / (4^k (2k + 1 + z)^{p+1})$ via complete Bell
polynomials and `gDeriv`. -/
theorem hasSum_centralBinom_div_pow_eq_completeBellPoly (p : ℕ) {z : ℂ}
    (hz : ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z) ^ (p + 1)))
      ((-1 : ℂ) ^ p * (Real.sqrt Real.pi : ℂ) / (2 * (p.factorial : ℂ)) *
        (Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2)) *
        Combinatorics.completeBellPoly p (fun k ↦ gDeriv k z)) := by
  have hs := hasSum_centralBinom_div_pow_eq_iteratedDeriv p (odd_ne_zero_of_compl_neg_pos_int hz)
  rw [iteratedDeriv_gamma_ratio_eq_completeBellPoly p hz] at hs
  have hrhs :
      (-1 : ℂ) ^ p / (p.factorial : ℂ) *
          ((Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((z + 1) / 2) /
            Complex.Gamma ((z + 2) / 2) *
            Combinatorics.completeBellPoly p (fun k ↦ gDeriv k z)) =
        (-1 : ℂ) ^ p * (Real.sqrt Real.pi : ℂ) / (2 * (p.factorial : ℂ)) *
          (Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2)) *
          Combinatorics.completeBellPoly p (fun k ↦ gDeriv k z) := by
    ring
  rw [hrhs] at hs
  exact hs

/-- `tsum` form of **Theorem 5.1 (`(5.5)`)** on $\mathbb{C} \setminus \mathbb{Z}_{<0}$. -/
theorem tsum_centralBinom_div_pow_eq_completeBellPoly (p : ℕ) {z : ℂ}
    (hz : ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0) :
    (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z) ^ (p + 1))) =
      (-1 : ℂ) ^ p * (Real.sqrt Real.pi : ℂ) / (2 * (p.factorial : ℂ)) *
        (Complex.Gamma ((z + 1) / 2) / Complex.Gamma ((z + 2) / 2)) *
        Combinatorics.completeBellPoly p (fun k ↦ gDeriv k z) :=
  (hasSum_centralBinom_div_pow_eq_completeBellPoly p hz).tsum_eq

private lemma eventually_compl_neg_pos_int_nhdsNE (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, ∀ n : ℕ, w + (n : ℂ) + 1 ≠ 0 := by
  by_cases hz : ∀ n : ℕ, z + (n : ℂ) + 1 ≠ 0
  · exact mem_nhdsWithin_of_mem_nhds (isOpen_compl_neg_pos_int.mem_nhds hz)
  · push Not at hz
    obtain ⟨n₀, hn₀⟩ := hz
    have hmem : Metric.ball z 1 \ {z} ∈ 𝓝[≠] z :=
      sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds z one_pos) _
    filter_upwards [hmem] with w hw n hn
    rcases eq_or_ne n n₀ with rfl | hne
    · exact hw.2 (Set.mem_singleton_iff.mpr (by linear_combination hn - hn₀))
    · have hdiff : w - z = (((n₀ : ℝ) - (n : ℝ) : ℝ) : ℂ) := by
        have h1 : w - z = (n₀ : ℂ) - (n : ℂ) := by linear_combination hn - hn₀
        rw [h1]; push_cast; ring
      have hdist : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw.1
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs] at hdist
      have hge : (1 : ℝ) ≤ |(n₀ : ℝ) - (n : ℝ)| := by
        have hZ : (1 : ℤ) ≤ |(n₀ : ℤ) - (n : ℤ)| :=
          Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne.symm))
        exact_mod_cast hZ
      linarith

private lemma analyticOnNhd_iteratedDeriv {f : ℂ → ℂ} {s : Set ℂ}
    (hf : AnalyticOnNhd ℂ f s) (p : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv p f) s := by
  induction p with
  | zero => simpa using hf
  | succ p ih => simpa only [iteratedDeriv_succ] using ih.deriv

/-- Removable-singularity form of **Theorem 5.1 (`(5.5)`)** valid on all of
`ℂ \ {-1, -3, -5, ...}` (including negative even integers $z = -2m$ where $\Gamma((z+2)/2)$ and
$g^{(k)}(z)$ have cancelling poles). -/
theorem tendsto_centralBinom_div_pow_completeBellPoly (p : ℕ) {z : ℂ}
    (hz : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0) :
    Tendsto
      (fun w : ℂ ↦ (-1 : ℂ) ^ p * (Real.sqrt Real.pi : ℂ) / (2 * (p.factorial : ℂ)) *
        (Complex.Gamma ((w + 1) / 2) / Complex.Gamma ((w + 2) / 2)) *
        Combinatorics.completeBellPoly p (fun k ↦ gDeriv k w))
      (𝓝[≠] z)
      (𝓝 (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1 + z) ^ (p + 1)))) := by
  let F : ℂ → ℂ := fun w ↦
    (Real.sqrt Real.pi : ℂ) / 2 * Complex.Gamma ((w + 1) / 2) / Complex.Gamma ((w + 2) / 2)
  have hcont : ContinuousAt (fun w : ℂ ↦ (-1 : ℂ) ^ p / (p.factorial : ℂ) * iteratedDeriv p F w)
      z := by
    have han : AnalyticAt ℂ (iteratedDeriv p F) z := by
      have hF_an : AnalyticOnNhd ℂ F {w : ℂ | ∀ k : ℕ, 2 * (k : ℂ) + 1 + w ≠ 0} :=
        fun w hw ↦ analyticAt_gamma_ratio hw
      exact analyticOnNhd_iteratedDeriv hF_an p z hz
    exact continuousAt_const.mul han.continuousAt
  have htend :
      Tendsto (fun w : ℂ ↦ (-1 : ℂ) ^ p / (p.factorial : ℂ) * iteratedDeriv p F w)
        (𝓝[≠] z) (𝓝 ((-1 : ℂ) ^ p / (p.factorial : ℂ) * iteratedDeriv p F z)) :=
    hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({z} : Set ℂ)ᶜ))
  rw [← tsum_centralBinom_div_pow_eq_iteratedDeriv p hz] at htend
  refine htend.congr' ?_
  filter_upwards [eventually_compl_neg_pos_int_nhdsNE z] with w hw
  rw [iteratedDeriv_gamma_ratio_eq_completeBellPoly p hw]
  ring

/-- Degree-$2$ Bell–polygamma expansion $B_2(g^{(1)}(z), g^{(2)}(z))$ from Section 5:
$\frac{1}{4}(\psi(\frac{z+1}{2}) - \psi(\frac{z+2}{2}))^2 +
\frac{1}{4}(\psi'(\frac{z+1}{2}) - \psi'(\frac{z+2}{2}))$. -/
theorem completeBellPoly_two_gDeriv (z : ℂ) :
    Combinatorics.completeBellPoly 2 (fun k ↦ gDeriv k z) =
      (1 / 4 : ℂ) * (Complex.digamma ((z + 1) / 2) - Complex.digamma ((z + 2) / 2)) ^ 2 +
        (1 / 4 : ℂ) *
          (Complex.polygamma 1 ((z + 1) / 2) - Complex.polygamma 1 ((z + 2) / 2)) := by
  rw [completeBellPoly_two', gDeriv_one, gDeriv_succ 1 z]
  ring

/-! ### Odd-Denominator Specialization `z = 0` (`(5.27)`) and Corollary 5.4 -/

private lemma compl_neg_pos_int_zero : ∀ n : ℕ, (0 : ℂ) + (n : ℂ) + 1 ≠ 0 := by
  intro n h
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.zero_re, Complex.natCast_re, Complex.one_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma compl_neg_pos_int_one : ∀ n : ℕ, (1 : ℂ) + (n : ℂ) + 1 ≠ 0 := by
  intro n h
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma complex_gamma_one_half_eq_sqrt_pi :
    Complex.Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
  rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow,
    show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
    ← Complex.ofReal_cpow Real.pi_pos.le (1 / 2 : ℝ)]

private lemma hasSum_real_of_complex_centralBinom (m p : ℕ) {s : ℂ} {r : ℝ}
    (hs : HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + m) ^ p)) s)
    (hr : s.re = r) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + m) ^ p)) r := by
  have h := Complex.reCLM.hasSum hs
  rw [Complex.reCLM_apply, hr] at h
  refine h.congr_fun fun k ↦ ?_
  have hk : (((Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + m) ^ p) : ℝ) : ℂ) =
      (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + m) ^ p) := by push_cast; rfl
  simp only [Complex.reCLM_apply, ← hk, Complex.ofReal_re]

/-- **Equation `(5.27)`** (`HasSum` form, $z = 0$):
$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (2k + 1)^{p+1}} =
\frac{(-1)^p \pi}{2 p!} B_p(g^{(1)}(0), \dots, g^{(p)}(0))$. -/
theorem hasSum_centralBinom_div_odd_pow_eq_bell (p : ℕ) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ (p + 1)))
      ((-1 : ℂ) ^ p * (Real.pi : ℂ) / (2 * (p.factorial : ℂ)) *
        Combinatorics.completeBellPoly p (fun k ↦ gDeriv k 0)) := by
  have hs := hasSum_centralBinom_div_pow_eq_completeBellPoly p compl_neg_pos_int_zero
  simp only [add_zero, zero_add, show (2 : ℂ) / 2 = 1 by norm_num, Complex.Gamma_one, div_one,
    complex_gamma_one_half_eq_sqrt_pi] at hs
  have hpi : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have hrhs : (-1 : ℂ) ^ p * (Real.sqrt Real.pi : ℂ) / (2 * (p.factorial : ℂ)) *
      (Real.sqrt Real.pi : ℂ) * Combinatorics.completeBellPoly p (fun k ↦ gDeriv k 0) =
      (-1 : ℂ) ^ p * (Real.pi : ℂ) / (2 * (p.factorial : ℂ)) *
        Combinatorics.completeBellPoly p (fun k ↦ gDeriv k 0) := by
    calc (-1 : ℂ) ^ p * (Real.sqrt Real.pi : ℂ) / (2 * (p.factorial : ℂ)) *
          (Real.sqrt Real.pi : ℂ) * Combinatorics.completeBellPoly p (fun k ↦ gDeriv k 0)
        = (-1 : ℂ) ^ p * ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) /
            (2 * (p.factorial : ℂ)) *
            Combinatorics.completeBellPoly p (fun k ↦ gDeriv k 0) := by ring
      _ = _ := by rw [hpi]
  rw [hrhs] at hs
  exact hs

/-- **Equation `(5.27)`** (`tsum` form, $z = 0$). -/
theorem tsum_centralBinom_div_odd_pow_eq_bell (p : ℕ) :
    (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ (p + 1))) =
      (-1 : ℂ) ^ p * (Real.pi : ℂ) / (2 * (p.factorial : ℂ)) *
        Combinatorics.completeBellPoly p (fun k ↦ gDeriv k 0) :=
  (hasSum_centralBinom_div_odd_pow_eq_bell p).tsum_eq

/-- **Corollary 5.4, eq. `(5.28)`** (complex `HasSum` form):
$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (2k + 1)^4} =
\frac{\pi \log^3 2}{12} + \frac{\pi^3 \log 2}{48} + \frac{\pi \zeta(3)}{8}$. -/
theorem hasSum_centralBinom_div_odd_pow_four :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ 4))
      ((Real.pi : ℂ) * (Real.log 2 : ℂ) ^ 3 / 12 +
        (Real.pi : ℂ) ^ 3 * (Real.log 2 : ℂ) / 48 +
        (Real.pi : ℂ) * riemannZeta 3 / 8) := by
  simpa only [bell_gDeriv_zero_three] using hasSum_centralBinom_div_odd_pow_eq_bell 3

/-- `tsum` form of **Corollary 5.4, eq. `(5.28)`** in `ℂ`. -/
theorem tsum_centralBinom_div_odd_pow_four :
    (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ 4)) =
      (Real.pi : ℂ) * (Real.log 2 : ℂ) ^ 3 / 12 +
        (Real.pi : ℂ) ^ 3 * (Real.log 2 : ℂ) / 48 +
        (Real.pi : ℂ) * riemannZeta 3 / 8 :=
  hasSum_centralBinom_div_odd_pow_four.tsum_eq

/-- Real `HasSum` form of **Corollary 5.4, eq. `(5.28)`**. -/
theorem hasSum_centralBinom_div_odd_pow_four_real :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1) ^ 4))
      (Real.pi * Real.log 2 ^ 3 / 12 +
        Real.pi ^ 3 * Real.log 2 / 48 +
        Real.pi * (riemannZeta 3).re / 8) := by
  refine (hasSum_real_of_complex_centralBinom 1 4
    (hasSum_centralBinom_div_odd_pow_four.congr_fun fun _ ↦ by push_cast; rfl) ?_).congr_fun
    fun _ ↦ by push_cast; rfl
  have h1 : (Real.pi : ℂ) * (Real.log 2 : ℂ) ^ 3 / 12 =
      (((Real.pi * Real.log 2 ^ 3 / 12 : ℝ)) : ℂ) := by push_cast; rfl
  have h2 : (Real.pi : ℂ) ^ 3 * (Real.log 2 : ℂ) / 48 =
      (((Real.pi ^ 3 * Real.log 2 / 48 : ℝ)) : ℂ) := by push_cast; rfl
  rw [h1, h2, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re,
    Complex.div_ofNat_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

/-- Real `tsum` form of **Corollary 5.4, eq. `(5.28)`**. -/
theorem tsum_centralBinom_div_odd_pow_four_real :
    (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1) ^ 4)) =
      Real.pi * Real.log 2 ^ 3 / 12 +
        Real.pi ^ 3 * Real.log 2 / 48 +
        Real.pi * (riemannZeta 3).re / 8 :=
  hasSum_centralBinom_div_odd_pow_four_real.tsum_eq

/-- **Corollary 5.4, eq. `(5.29)`** (complex `HasSum` form):
$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (2k + 1)^5} =
\frac{\pi \log^4 2}{48} + \frac{\pi^3 \log^2 2}{96} + \frac{\pi \zeta(3) \log 2}{8} +
\frac{19 \pi^5}{11520}$. -/
theorem hasSum_centralBinom_div_odd_pow_five :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ 5))
      ((Real.pi : ℂ) * (Real.log 2 : ℂ) ^ 4 / 48 +
        (Real.pi : ℂ) ^ 3 * (Real.log 2 : ℂ) ^ 2 / 96 +
        (Real.pi : ℂ) * riemannZeta 3 * (Real.log 2 : ℂ) / 8 +
        19 * (Real.pi : ℂ) ^ 5 / 11520) := by
  simpa only [bell_gDeriv_zero_four] using hasSum_centralBinom_div_odd_pow_eq_bell 4

/-- `tsum` form of **Corollary 5.4, eq. `(5.29)`** in `ℂ`. -/
theorem tsum_centralBinom_div_odd_pow_five :
    (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ 5)) =
      (Real.pi : ℂ) * (Real.log 2 : ℂ) ^ 4 / 48 +
        (Real.pi : ℂ) ^ 3 * (Real.log 2 : ℂ) ^ 2 / 96 +
        (Real.pi : ℂ) * riemannZeta 3 * (Real.log 2 : ℂ) / 8 +
        19 * (Real.pi : ℂ) ^ 5 / 11520 :=
  hasSum_centralBinom_div_odd_pow_five.tsum_eq

/-- Real `HasSum` form of **Corollary 5.4, eq. `(5.29)`**. -/
theorem hasSum_centralBinom_div_odd_pow_five_real :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1) ^ 5))
      (Real.pi * Real.log 2 ^ 4 / 48 +
        Real.pi ^ 3 * Real.log 2 ^ 2 / 96 +
        Real.pi * (riemannZeta 3).re * Real.log 2 / 8 +
        19 * Real.pi ^ 5 / 11520) := by
  refine (hasSum_real_of_complex_centralBinom 1 5
    (hasSum_centralBinom_div_odd_pow_five.congr_fun fun _ ↦ by push_cast; rfl) ?_).congr_fun
    fun _ ↦ by push_cast; rfl
  have h1 : (Real.pi : ℂ) * (Real.log 2 : ℂ) ^ 4 / 48 =
      (((Real.pi * Real.log 2 ^ 4 / 48 : ℝ)) : ℂ) := by push_cast; rfl
  have h2 : (Real.pi : ℂ) ^ 3 * (Real.log 2 : ℂ) ^ 2 / 96 =
      (((Real.pi ^ 3 * Real.log 2 ^ 2 / 96 : ℝ)) : ℂ) := by push_cast; rfl
  have h4 : 19 * (Real.pi : ℂ) ^ 5 / 11520 =
      (((19 * Real.pi ^ 5 / 11520 : ℝ)) : ℂ) := by push_cast; rfl
  rw [h1, h2, h4, Complex.add_re, Complex.add_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- Real `tsum` form of **Corollary 5.4, eq. `(5.29)`**. -/
theorem tsum_centralBinom_div_odd_pow_five_real :
    (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1) ^ 5)) =
      Real.pi * Real.log 2 ^ 4 / 48 +
        Real.pi ^ 3 * Real.log 2 ^ 2 / 96 +
        Real.pi * (riemannZeta 3).re * Real.log 2 / 8 +
        19 * Real.pi ^ 5 / 11520 :=
  hasSum_centralBinom_div_odd_pow_five_real.tsum_eq

/-! ### Even-Denominator Specialization `z = 1` (`(5.30)`) and Corollary 5.5 -/

/-- **Equation `(5.30)`** (`HasSum` form, $z = 1$):
$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (2k + 2)^{p+1}} =
\frac{(-1)^p}{p!} B_p(g^{(1)}(1), \dots, g^{(p)}(1))$. -/
theorem hasSum_centralBinom_div_even_pow_eq_bell (p : ℕ) :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 2) ^ (p + 1)))
      ((-1 : ℂ) ^ p / (p.factorial : ℂ) *
        Combinatorics.completeBellPoly p (fun k ↦ gDeriv k 1)) := by
  have hs := hasSum_centralBinom_div_pow_eq_completeBellPoly p compl_neg_pos_int_one
  have hG32 : Complex.Gamma (((1 : ℂ) + 2) / 2) = (Real.sqrt Real.pi : ℂ) / 2 := by
    rw [show ((1 : ℂ) + 2) / 2 = (1 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num), complex_gamma_one_half_eq_sqrt_pi]
    ring
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  rw [show ((1 : ℂ) + 1) / 2 = 1 by norm_num, Complex.Gamma_one, hG32] at hs
  have hrhs : (-1 : ℂ) ^ p * (Real.sqrt Real.pi : ℂ) / (2 * (p.factorial : ℂ)) *
      (1 / ((Real.sqrt Real.pi : ℂ) / 2)) *
      Combinatorics.completeBellPoly p (fun k ↦ gDeriv k 1) =
      (-1 : ℂ) ^ p / (p.factorial : ℂ) *
        Combinatorics.completeBellPoly p (fun k ↦ gDeriv k 1) := by
    field_simp [hsqrt_ne]
  rw [hrhs] at hs
  exact hs.congr_fun fun k ↦ by congr 2; ring

/-- **Equation `(5.30)`** (`tsum` form, $z = 1$). -/
theorem tsum_centralBinom_div_even_pow_eq_bell (p : ℕ) :
    (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 2) ^ (p + 1))) =
      (-1 : ℂ) ^ p / (p.factorial : ℂ) *
        Combinatorics.completeBellPoly p (fun k ↦ gDeriv k 1) :=
  (hasSum_centralBinom_div_even_pow_eq_bell p).tsum_eq

/-- **Corollary 5.5, eq. `(5.31)`** (complex `HasSum` form):
$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (2k + 2)^4} =
(1 - \log 2 + \frac{\log^2 2}{2} - \frac{\log^3 2}{6}) -
\frac{\zeta(2)}{4}(1 - \log 2) - \frac{\zeta(3)}{4}$. -/
theorem hasSum_centralBinom_div_even_pow_four :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 2) ^ 4))
      ((1 - (Real.log 2 : ℂ) + (Real.log 2 : ℂ) ^ 2 / 2 - (Real.log 2 : ℂ) ^ 3 / 6) -
        riemannZeta 2 / 4 * (1 - (Real.log 2 : ℂ)) - riemannZeta 3 / 4) := by
  simpa only [bell_gDeriv_one_three] using hasSum_centralBinom_div_even_pow_eq_bell 3

/-- `tsum` form of **Corollary 5.5, eq. `(5.31)`** in `ℂ`. -/
theorem tsum_centralBinom_div_even_pow_four :
    (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 2) ^ 4)) =
      (1 - (Real.log 2 : ℂ) + (Real.log 2 : ℂ) ^ 2 / 2 - (Real.log 2 : ℂ) ^ 3 / 6) -
        riemannZeta 2 / 4 * (1 - (Real.log 2 : ℂ)) - riemannZeta 3 / 4 :=
  hasSum_centralBinom_div_even_pow_four.tsum_eq

/-- Real `HasSum` form of **Corollary 5.5, eq. `(5.31)`**. -/
theorem hasSum_centralBinom_div_even_pow_four_real :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 2) ^ 4))
      ((1 - Real.log 2 + Real.log 2 ^ 2 / 2 - Real.log 2 ^ 3 / 6) -
        (riemannZeta 2).re / 4 * (1 - Real.log 2) - (riemannZeta 3).re / 4) := by
  refine hasSum_real_of_complex_centralBinom 2 4 hasSum_centralBinom_div_even_pow_four ?_
  have h1 : (1 : ℂ) - (Real.log 2 : ℂ) + (Real.log 2 : ℂ) ^ 2 / 2 -
      (Real.log 2 : ℂ) ^ 3 / 6 =
      (((1 - Real.log 2 + Real.log 2 ^ 2 / 2 - Real.log 2 ^ 3 / 6 : ℝ)) : ℂ) := by
    push_cast; rfl
  have h1l : (1 : ℂ) - (Real.log 2 : ℂ) = (((1 - Real.log 2 : ℝ)) : ℂ) := by push_cast; rfl
  rw [h1, h1l, Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.div_ofNat_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]

/-- Real `tsum` form of **Corollary 5.5, eq. `(5.31)`**. -/
theorem tsum_centralBinom_div_even_pow_four_real :
    (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 2) ^ 4)) =
      (1 - Real.log 2 + Real.log 2 ^ 2 / 2 - Real.log 2 ^ 3 / 6) -
        (riemannZeta 2).re / 4 * (1 - Real.log 2) - (riemannZeta 3).re / 4 :=
  hasSum_centralBinom_div_even_pow_four_real.tsum_eq

/-- **Corollary 5.5, eq. `(5.32)`** (complex `HasSum` form):
$\sum_{k=0}^\infty \frac{\binom{2k}{k}}{4^k (2k + 2)^5} =
(1 - \log 2 + \frac{\log^2 2}{2} - \frac{\log^3 2}{6} + \frac{\log^4 2}{24}) -
\frac{\zeta(2)}{4}(1 - \log 2 + \frac{\log^2 2}{2}) - \frac{\zeta(3)}{4}(1 - \log 2) -
\frac{7\zeta(4)}{32} + \frac{\zeta(2)^2}{32}$. -/
theorem hasSum_centralBinom_div_even_pow_five :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 2) ^ 5))
      ((1 - (Real.log 2 : ℂ) + (Real.log 2 : ℂ) ^ 2 / 2 - (Real.log 2 : ℂ) ^ 3 / 6 +
          (Real.log 2 : ℂ) ^ 4 / 24) -
        riemannZeta 2 / 4 * (1 - (Real.log 2 : ℂ) + (Real.log 2 : ℂ) ^ 2 / 2) -
        riemannZeta 3 / 4 * (1 - (Real.log 2 : ℂ)) - 7 * riemannZeta 4 / 32 +
        riemannZeta 2 ^ 2 / 32) := by
  simpa only [bell_gDeriv_one_four] using hasSum_centralBinom_div_even_pow_eq_bell 4

/-- `tsum` form of **Corollary 5.5, eq. `(5.32)`** in `ℂ`. -/
theorem tsum_centralBinom_div_even_pow_five :
    (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 2) ^ 5)) =
      (1 - (Real.log 2 : ℂ) + (Real.log 2 : ℂ) ^ 2 / 2 - (Real.log 2 : ℂ) ^ 3 / 6 +
          (Real.log 2 : ℂ) ^ 4 / 24) -
        riemannZeta 2 / 4 * (1 - (Real.log 2 : ℂ) + (Real.log 2 : ℂ) ^ 2 / 2) -
        riemannZeta 3 / 4 * (1 - (Real.log 2 : ℂ)) - 7 * riemannZeta 4 / 32 +
        riemannZeta 2 ^ 2 / 32 :=
  hasSum_centralBinom_div_even_pow_five.tsum_eq

/-- Real `HasSum` form of **Corollary 5.5, eq. `(5.32)`**. -/
theorem hasSum_centralBinom_div_even_pow_five_real :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 2) ^ 5))
      ((1 - Real.log 2 + Real.log 2 ^ 2 / 2 - Real.log 2 ^ 3 / 6 + Real.log 2 ^ 4 / 24) -
        (riemannZeta 2).re / 4 * (1 - Real.log 2 + Real.log 2 ^ 2 / 2) -
        (riemannZeta 3).re / 4 * (1 - Real.log 2) - 7 * (riemannZeta 4).re / 32 +
        (riemannZeta 2).re ^ 2 / 32) := by
  refine hasSum_real_of_complex_centralBinom 2 5 hasSum_centralBinom_div_even_pow_five ?_
  have hz2_eq : riemannZeta 2 = (((Real.pi ^ 2 / 6 : ℝ)) : ℂ) := by
    rw [riemannZeta_two_eq]; push_cast; rfl
  have hz4_eq : riemannZeta 4 = (((Real.pi ^ 4 / 90 : ℝ)) : ℂ) := by
    rw [riemannZeta_four_eq]; push_cast; rfl
  have hz2_re : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by rw [hz2_eq, Complex.ofReal_re]
  have hz4_re : (riemannZeta 4).re = Real.pi ^ 4 / 90 := by rw [hz4_eq, Complex.ofReal_re]
  rw [hz2_re, hz4_re, hz2_eq, hz4_eq]
  have h1 : (1 : ℂ) - (Real.log 2 : ℂ) + (Real.log 2 : ℂ) ^ 2 / 2 -
      (Real.log 2 : ℂ) ^ 3 / 6 + (Real.log 2 : ℂ) ^ 4 / 24 =
      (((1 - Real.log 2 + Real.log 2 ^ 2 / 2 - Real.log 2 ^ 3 / 6 +
        Real.log 2 ^ 4 / 24 : ℝ)) : ℂ) := by push_cast; rfl
  have h2 : (((Real.pi ^ 2 / 6 : ℝ) : ℂ) / 4 *
      (1 - (Real.log 2 : ℂ) + (Real.log 2 : ℂ) ^ 2 / 2)) =
      ((((Real.pi ^ 2 / 6) / 4 * (1 - Real.log 2 + Real.log 2 ^ 2 / 2) : ℝ)) : ℂ) := by
    push_cast; rfl
  have h1l : (1 : ℂ) - (Real.log 2 : ℂ) = (((1 - Real.log 2 : ℝ)) : ℂ) := by push_cast; rfl
  have h4 : 7 * ((Real.pi ^ 4 / 90 : ℝ) : ℂ) / 32 =
      (((7 * (Real.pi ^ 4 / 90) / 32 : ℝ)) : ℂ) := by push_cast; rfl
  have h5 : ((Real.pi ^ 2 / 6 : ℝ) : ℂ) ^ 2 / 32 =
      ((((Real.pi ^ 2 / 6) ^ 2 / 32 : ℝ)) : ℂ) := by push_cast; rfl
  rw [h1, h2, h1l, h4, h5, Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re, Complex.mul_re,
    Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Real `tsum` form of **Corollary 5.5, eq. `(5.32)`**. -/
theorem tsum_centralBinom_div_even_pow_five_real :
    (∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 2) ^ 5)) =
      (1 - Real.log 2 + Real.log 2 ^ 2 / 2 - Real.log 2 ^ 3 / 6 + Real.log 2 ^ 4 / 24) -
        (riemannZeta 2).re / 4 * (1 - Real.log 2 + Real.log 2 ^ 2 / 2) -
        (riemannZeta 3).re / 4 * (1 - Real.log 2) - 7 * (riemannZeta 4).re / 32 +
        (riemannZeta 2).re ^ 2 / 32 :=
  hasSum_centralBinom_div_even_pow_five_real.tsum_eq

/-! ### Recovery of `(1.1)`, `(4.4)`, `(4.16)`, `(4.5)`, `(4.17)` at `p = 0, 1, 2` -/

/-- Recovery of `(1.1)`, `(4.4)`, and `(4.16)` from `(5.27)` at $p = 0, 1, 2$. -/
theorem tsum_centralBinom_div_odd_pow_small_cases :
    (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ 1)) = (Real.pi : ℂ) / 2 ∧
      (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ 2)) =
        (Real.pi : ℂ) * (Real.log 2 : ℂ) / 2 ∧
      (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ 3)) =
        (Real.pi : ℂ) / 48 * ((Real.pi : ℂ) ^ 2 + 12 * (Real.log 2 : ℂ) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [bell_gDeriv_zero_zero] using tsum_centralBinom_div_odd_pow_eq_bell 0
  · simpa only [bell_gDeriv_zero_one] using tsum_centralBinom_div_odd_pow_eq_bell 1
  · simpa only [bell_gDeriv_zero_two] using tsum_centralBinom_div_odd_pow_eq_bell 2

/-- Recovery of `(1.1)`, `(4.5)`, and `(4.17)` from `(5.30)` at $p = 0, 1, 2$. -/
theorem tsum_centralBinom_div_even_pow_small_cases :
    (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 2) ^ 1)) = 1 ∧
      (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 2) ^ 2)) = 1 - (Real.log 2 : ℂ) ∧
      (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 2) ^ 3)) =
        1 - (Real.pi : ℂ) ^ 2 / 24 - (Real.log 2 : ℂ) + (Real.log 2 : ℂ) ^ 2 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [bell_gDeriv_one_zero] using tsum_centralBinom_div_even_pow_eq_bell 0
  · simpa only [bell_gDeriv_one_one] using tsum_centralBinom_div_even_pow_eq_bell 1
  · simpa only [bell_gDeriv_one_two] using tsum_centralBinom_div_even_pow_eq_bell 2

/-! ### Section 5 Remark: `x₁`-Derivative Relation and Linear-in-Zeta Series Structure -/

/-- Derivative relation from the Section 5 Remark: replacing $\log 2$ by $x$ in the right-hand
side $\frac{(-1)^{p+1}}{(p+1)!} B_{p+1}(g^{(1)}(1), \dots, g^{(p+1)}(1))$ of `(5.30)` (where
$g^{(1)}(1) = -1 + \log 2$) and differentiating with respect to $x$ yields the negative of the
order-$p$ right-hand side. -/
theorem hasDerivAt_bellOne_rhs_replace_log_two (p : ℕ) (x : ℂ) :
    HasDerivAt
      (fun t : ℂ ↦ (-1 : ℂ) ^ (p + 1) / ((p + 1).factorial : ℂ) *
        Combinatorics.completeBellPoly (p + 1)
          (Function.update (fun k ↦ gDeriv k 1) 1 (-1 + t)))
      (-((-1 : ℂ) ^ p / (p.factorial : ℂ) *
        Combinatorics.completeBellPoly p
          (Function.update (fun k ↦ gDeriv k 1) 1 (-1 + x)))) x := by
  have hlin : HasDerivAt (fun t : ℂ ↦ -1 + t) 1 x := by
    simpa [Pi.add_def] using (hasDerivAt_const x (-1 : ℂ)).add (hasDerivAt_id x)
  have hd := (hasDerivAt_completeBellPoly_comp_x1 p (fun k ↦ gDeriv k 1) hlin).const_mul
    ((-1 : ℂ) ^ (p + 1) / ((p + 1).factorial : ℂ))
  refine hd.congr_deriv ?_
  have hp1 : ((p + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
  have hfac : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  rw [pow_succ (-1 : ℂ), Nat.factorial_succ, Nat.cast_mul]
  field_simp [hp1, hfac]

/-- Linear-in-zeta decomposition of the even-denominator infinite series `(5.30)` modulo quadratic
and higher products of zeta values (`zetaVarsIdeal ^ 2`), establishing the exact coefficient
$-(1 - 2^{1-j}) / j$ for every $2 \le j \le p$. -/
theorem tsum_centralBinom_div_even_pow_linear_zeta_decomp (p : ℕ) :
    ∃ R ∈ zetaVarsIdeal ^ 2,
      (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 2) ^ (p + 1))) =
        bellOnePartialExp p +
          (∑ j ∈ Finset.Icc 2 p,
            (-(1 - (2 : ℂ) ^ (1 - (j : ℤ))) / (j : ℂ)) *
              bellOnePartialExp (p - j) * riemannZeta j) +
          MvPolynomial.eval₂ (algebraMap ℚ ℂ)
            (fun o : Option ℕ ↦ o.elim (Real.log 2 : ℂ) (fun n : ℕ ↦ riemannZeta n)) R := by
  rw [tsum_centralBinom_div_even_pow_eq_bell p]
  exact bellOne_eval_linear_zeta_decomp p

/-- Linear-in-zeta decomposition of the odd-denominator infinite series `(5.27)` modulo quadratic
and higher products of zeta values (`zetaVarsIdeal ^ 2`), establishing the exact coefficient
$(\pi / 2)(1 - 2^{1-j}) / j$ for every $2 \le j \le p$. -/
theorem tsum_centralBinom_div_odd_pow_linear_zeta_decomp (p : ℕ) :
    ∃ R ∈ zetaVarsIdeal ^ 2,
      (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ (p + 1))) =
        ((Real.pi : ℂ) / 2) * ((Real.log 2 : ℂ) ^ p / (p.factorial : ℂ)) +
          (∑ j ∈ Finset.Icc 2 p,
            ((Real.pi : ℂ) / 2) * ((1 - (2 : ℂ) ^ (1 - (j : ℤ))) / (j : ℂ)) *
              ((Real.log 2 : ℂ) ^ (p - j) / ((p - j).factorial : ℂ)) * riemannZeta j) +
          ((Real.pi : ℂ) / 2) *
            MvPolynomial.eval₂ (algebraMap ℚ ℂ)
              (fun o : Option ℕ ↦ o.elim (Real.log 2 : ℂ) (fun n : ℕ ↦ riemannZeta n)) R := by
  rw [tsum_centralBinom_div_odd_pow_eq_bell p]
  exact bellZero_eval_linear_zeta_decomp p

end Papers.arxiv_2511_00109

end

end
