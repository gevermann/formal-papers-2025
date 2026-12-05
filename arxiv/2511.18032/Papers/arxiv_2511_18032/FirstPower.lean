module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Christophe Vignat,
"Powers of the arcsine and infinite classes of series involving central binomial coefficients",
arXiv:2511.18032 (v1), https://arxiv.org/abs/2511.18032. Original paper copyright (c) 2025
Karl Dilcher, Christophe Vignat, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.GammaBinomial

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2511_18032.DifferentialOperator
import Papers.arxiv_2511_18032.PowerSeriesTransform

/-!
# Infinite Classes of Series from the First Power of the Arcsine

This module formalizes Section 3 and the odd half-integer Gamma-binomial identity
`(4.17a)` from Dilcher and Vignat (`arXiv:2511.18032v1`). Applying the power-series shift-to-moment
transform to `Real.arcsin` and combining it with the first-power arcsine moment evaluations from
`Papers.arxiv_2511_18032.DifferentialOperator`, we establish:

1. Exact closed-form evaluations of the shifted central-binomial power series
   `∑_{k = 0}^∞ ((2k).choose k / (2k + n + 1)) * (x / 2)^{2k}` on `[-1, 1] \ {0}` for all even and
   odd integers `n ≥ 0`, extended to the endpoints `x = ±1` by uniform Weierstrass convergence.
2. Specializations at `x = 1`, yielding both the parity-split rational/`π` formulas and the unified
   Gamma-binomial identity `∑_{k = 0}^∞ (2k).choose k / (4^k * (2k + n + 1)) =
   gammaChoose n (n / 2) * π / 2^{n + 1}` for every `n : ℕ` via Legendre's duplication formula.
3. Six explicit closed-form evaluations in `π` and `√3` for `∑_{k = 0}^∞ (2k).choose k /
   (16^k * (2k + 2m + 1))` (`0 ≤ m ≤ 5`) obtained by specializing even `n` at `x = 1 / 2`.
4. Transformation identities on `(-1, 1)` relating shifted central-binomial power series to
   `√(1 - x^2)` times the series tails of `2 * arcsin x / √(1 - x^2)` and `1 / √(1 - x^2)`.

## Main declarations (in `namespace Papers.arxiv_2511_18032`)

* `hasSum_centralBinom_div_add_even`, `tsum_centralBinom_div_add_even`,
  `hasSum_centralBinom_div_add_odd`, `tsum_centralBinom_div_add_odd`: closed-form
  evaluations of `∑' k, (2k).choose k / (2k + n + 1) * (x / 2)^{2k}` for even and odd `n` on
  `|x| ≤ 1`, `x ≠ 0`.
* `hasSum_centralBinom_div_four_pow_even`, `tsum_centralBinom_div_four_pow_even`,
  `hasSum_centralBinom_div_four_pow_odd`, `tsum_centralBinom_div_four_pow_odd`,
  `hasSum_centralBinom_div_four_pow_cases`, `tsum_centralBinom_div_four_pow_cases`:
  specializations at `x = 1` by parity of `n`.
* `odd_gammaChoose_half_eq`, `hasSum_centralBinom_div_four_pow`,
  `tsum_centralBinom_div_four_pow`: odd half-integer Gamma-binomial identity via Legendre's
  duplication formula and unified `x = 1` evaluation for all `n : ℕ`.
* `hasSum_centralBinom_div_sixteen_pow_mul_add_one`,
  `tsum_centralBinom_div_sixteen_pow_mul_add_one`,
  `hasSum_centralBinom_div_sixteen_pow_mul_add_three`,
  `tsum_centralBinom_div_sixteen_pow_mul_add_three`,
  `hasSum_centralBinom_div_sixteen_pow_mul_add_five`,
  `tsum_centralBinom_div_sixteen_pow_mul_add_five`,
  `hasSum_centralBinom_div_sixteen_pow_mul_add_seven`,
  `tsum_centralBinom_div_sixteen_pow_mul_add_seven`,
  `hasSum_centralBinom_div_sixteen_pow_mul_add_nine`,
  `tsum_centralBinom_div_sixteen_pow_mul_add_nine`,
  `hasSum_centralBinom_div_sixteen_pow_mul_add_eleven`,
  `tsum_centralBinom_div_sixteen_pow_mul_add_eleven`: explicit evaluations at `x = 1 / 2`.
* `hasSum_two_mul_pow_odd_div_centralBinom_tail`,
  `hasSum_centralBinom_pow_odd_eq_sqrt_mul_tail`,
  `tsum_centralBinom_pow_odd_eq_sqrt_mul_tail`,
  `hasSum_centralBinom_mul_half_pow_tail`,
  `hasSum_centralBinom_half_pow_even_eq_sqrt_mul_tail`,
  `mul_centralBinom_tsum_half_pow_even_eq_sqrt_mul_tail`,
  `not_printed_eq_3_13_at_one_half`: tail-series transformation identities on `|x| < 1` and
  counterexample witness at `n = 1`, `x = 1 / 2` for the printed form of `(3.13)`.

## Source correspondence

* `\label{lem:3.1}` (`\label{3.1}`–`\label{3.6}`): formalized in
  `Papers.arxiv_2511_18032.DifferentialOperator` (`arcsinMoment1_eq`).
* `\label{thm:3.2}`: `hasSum_centralBinom_div_add_even`,
  `tsum_centralBinom_div_add_even`, `hasSum_centralBinom_div_add_odd`,
  `tsum_centralBinom_div_add_odd`.
* `\label{cor:3.3}` and `\label{4.17a}`:
  `hasSum_centralBinom_div_four_pow_even`, `tsum_centralBinom_div_four_pow_even`,
  `hasSum_centralBinom_div_four_pow_odd`, `tsum_centralBinom_div_four_pow_odd`,
  `hasSum_centralBinom_div_four_pow_cases`, `tsum_centralBinom_div_four_pow_cases`,
  `odd_gammaChoose_half_eq`, `hasSum_centralBinom_div_four_pow`,
  `tsum_centralBinom_div_four_pow`.
* `\label{cor:3.3a}`: `hasSum_centralBinom_div_sixteen_pow_mul_add_one` through
  `tsum_centralBinom_div_sixteen_pow_mul_add_eleven`.
* `\label{cor:3.4}` (`\label{3.12}`, repaired `\label{3.13}`):
  `hasSum_two_mul_pow_odd_div_centralBinom_tail`,
  `hasSum_centralBinom_pow_odd_eq_sqrt_mul_tail`,
  `tsum_centralBinom_pow_odd_eq_sqrt_mul_tail`,
  `hasSum_centralBinom_mul_half_pow_tail`,
  `hasSum_centralBinom_half_pow_even_eq_sqrt_mul_tail`,
  `mul_centralBinom_tsum_half_pow_even_eq_sqrt_mul_tail`,
  `not_printed_eq_3_13_at_one_half` (with `\label{3.14}`–`\label{3.16}` in
  `Papers.arxiv_2511_18032.PowerSeriesTransform`).

## Formalization Notes

* Statement discrepancy in `\label{cor:3.4}`, equation `\label{3.13}`: in the derivation of
  `\eqref{3.13}` from `\eqref{3.8}` upon substituting the odd index `2n - 1` (`n ≥ 1`), the factor
  `√(1 - x^2)` was omitted when distributing `1 - √(1 - x^2) * (1 / √(1 - x^2) - ∑_{j ≥ n} ...)`
  on the right-hand side, and the shifted index `(2n - 1) + 1 = 2n` was written as `2n + 1` in both
  the denominator `2k + 2n + 1` and exponent `(x / 2)^{2k + 2n + 1}` on the left-hand side. The
  printed equation fails at `n = 1`, `x = 1 / 2` (`not_printed_eq_3_13_at_one_half`), whereas
  restoring `2k + 2n`, `(x / 2)^{2k + 2n}`, and `√(1 - x^2)` yields the identity formalized in
  `mul_centralBinom_tsum_half_pow_even_eq_sqrt_mul_tail`.
-/

public section

namespace Papers.arxiv_2511_18032

noncomputable section

open Filter Finset Real
open scoped Topology

/-! ### Auxiliary algebraic, continuity, and uniform convergence lemmas -/

private lemma centralBinom_cast_ne_zero (m : ℕ) : ((2 * m).choose m : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.centralBinom_eq_two_mul_choose m ▸ (Nat.centralBinom_pos m).ne')

private lemma half_pow_two_mul (x : ℝ) (k : ℕ) : (x / 2) ^ (2 * k) = x ^ (2 * k) / 4 ^ k := by
  rw [div_pow, pow_mul 2 2 k]
  norm_num

private lemma summable_inv_succ_rpow_three_halves :
    Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  have hp : Summable (fun m : ℕ ↦ ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  exact ((summable_nat_add_iff 1).mpr hp).congr fun _ ↦ by rw [one_div]

private lemma centralBinom_div_add_norm_le (n k : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ‖((2 * k).choose k : ℝ) / (2 * (k : ℝ) + (n : ℝ) + 1) * (y / 2) ^ (2 * k)‖ ≤
      1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
  have hy_abs : |y| ≤ 1 := abs_le.mpr hy
  have hden_pos : (0 : ℝ) < 2 * (k : ℝ) + (n : ℝ) + 1 := by positivity
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hrew : ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + (n : ℝ) + 1) * (y / 2) ^ (2 * k) =
      centralBinomHalf k * (y ^ (2 * k) / (2 * (k : ℝ) + (n : ℝ) + 1)) := by
    rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, half_pow_two_mul]
    ring
  have hrpow : √((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hk1_pos.ne']
    norm_num
  have hle_k : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) + 1 := by push_cast; linarith
  rw [hrew, Real.norm_eq_abs, abs_mul, abs_div, Real.abs_centralBinomHalf, abs_pow,
    abs_of_pos hden_pos]
  calc centralBinomHalf k * (|y| ^ (2 * k) / (2 * (k : ℝ) + (n : ℝ) + 1))
      ≤ centralBinomHalf k * (1 / (2 * (k : ℝ) + (n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg y) hy_abs) hden_pos.le)
          (Real.centralBinomHalf_pos k).le
    _ ≤ centralBinomHalf k * (1 / (2 * (k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le h2k1_pos (by linarith))
          (Real.centralBinomHalf_pos k).le
    _ ≤ (1 / √(2 * (k : ℝ) + 1)) * (1 / (2 * (k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (Real.centralBinomHalf_le_inv_sqrt k) (by positivity)
    _ = 1 / (√(2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := one_div_mul_one_div _ _
    _ ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← hrpow]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul (Real.sqrt_le_sqrt hle_k) hle_k hk1_pos.le (Real.sqrt_nonneg _))

private lemma hasSum_centralBinom_div_add_of_lt_one (n : ℕ) {F : ℝ → ℝ} {x : ℝ}
    (hx : |x| ≤ 1) (hx0 : x ≠ 0) (hF_cont : ContinuousAt F x)
    (h_open : ∀ y : ℝ, |y| < 1 → y ≠ 0 →
      HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + (n : ℝ) + 1) *
        (y / 2) ^ (2 * k)) (F y)) :
    HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + (n : ℝ) + 1) *
      (x / 2) ^ (2 * k)) (F x) := by
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx
  let g : ℕ → ℝ → ℝ := fun k y ↦
    ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + (n : ℝ) + 1) * (y / 2) ^ (2 * k)
  let S : ℝ → ℝ := fun y ↦ ∑' k : ℕ, g k y
  have hS_cont : ContinuousOn S (Set.Icc (-1) 1) :=
    continuousOn_tsum (fun k ↦ by dsimp [g]; fun_prop) summable_inv_succ_rpow_three_halves
      (centralBinom_div_add_norm_le n)
  let seq : ℕ → ℝ := fun m ↦ (1 - 1 / ((m : ℝ) + 2)) * x
  have hseq_prop : ∀ m : ℕ, |seq m| < 1 ∧ seq m ≠ 0 := by
    intro m
    have hc_pos : 0 < 1 - 1 / ((m : ℝ) + 2) := by
      have : 1 / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hc_lt : 1 - 1 / ((m : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((m : ℝ) + 2) := by positivity
      linarith
    refine ⟨?_, mul_ne_zero hc_pos.ne' hx0⟩
    calc |seq m| = (1 - 1 / ((m : ℝ) + 2)) * |x| := by
          dsimp only [seq]; rw [abs_mul, abs_of_pos hc_pos]
      _ ≤ 1 - 1 / ((m : ℝ) + 2) := mul_le_of_le_one_right hc_pos.le hx
      _ < 1 := hc_lt
  have hseq_lim : Tendsto seq atTop (𝓝 x) := by
    have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const x
  have hseq_within : Tendsto seq atTop (𝓝[Set.Icc (-1) 1] x) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hseq_lim, Eventually.of_forall fun m ↦ abs_le.mp (hseq_prop m).1.le⟩
  have hS_seq : Tendsto (S ∘ seq) atTop (𝓝 (S x)) :=
    (hS_cont x hx_mem).tendsto.comp hseq_within
  have hF_seq : Tendsto (F ∘ seq) atTop (𝓝 (F x)) := hF_cont.tendsto.comp hseq_lim
  have hSF_eq : S ∘ seq = F ∘ seq := by
    ext m
    exact (h_open (seq m) (hseq_prop m).1 (hseq_prop m).2).tsum_eq
  have hSx : S x = F x := tendsto_nhds_unique hS_seq (hSF_eq ▸ hF_seq)
  rw [← hSx]
  exact (Summable.of_norm_bounded summable_inv_succ_rpow_three_halves
    fun k ↦ centralBinom_div_add_norm_le n k hx_mem).hasSum

private lemma hasSum_arcsin_shift (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / 4 ^ k *
        (x ^ (2 * k + 1 + n) / (2 * (k : ℝ) + (n : ℝ) + 1)))
      (Real.arcsin x * x ^ n - (n : ℝ) * arcsinMoment1 (n - 1) x) := by
  have hf : ∀ y : ℝ, |y| < 1 →
      HasSum (fun k : ℕ ↦ (((2 * k).choose k : ℝ) / 4 ^ k) *
        (y ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))) (Real.arcsin y) := by
    intro y hy
    exact (hasSum_arcsin hy.le).congr_fun fun k ↦ by push_cast; rfl
  have h := hasSum_odd_mul_pow_div_add_eq_sub_integral n hf hx
  rw [← arcsinMoment1_def] at h
  exact h.congr_fun fun k ↦ by push_cast; ring_nf

/-! ### Shifted central-binomial power series on `[-1, 1] \ {0}` -/

private lemma hasSum_centralBinom_div_add_even_of_lt_one {n : ℕ} (hn : Even n)
    {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) :
    HasSum
      (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + (n : ℝ) + 1) * (x / 2) ^ (2 * k))
      ((n.choose (n / 2) : ℝ) / (2 * x) ^ (n + 1) *
        (2 * Real.arcsin x - √(1 - x ^ 2) *
          ∑ j ∈ Finset.range (n / 2),
            (2 * x) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ)))) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 2 * m := let ⟨m, hm⟩ := hn; ⟨m, by omega⟩
  cases m with
  | zero =>
    have h := (hasSum_arcsin hx.le).mul_right x⁻¹
    have hrhs : Real.arcsin x * x⁻¹ =
        (((2 * 0).choose (2 * 0 / 2) : ℝ) / (2 * x) ^ (2 * 0 + 1) *
          (2 * Real.arcsin x - √(1 - x ^ 2) *
            ∑ j ∈ Finset.range (2 * 0 / 2),
              (2 * x) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ)))) := by
      simp
      field_simp [hx0]
    rw [hrhs] at h
    refine h.congr_fun fun k ↦ ?_
    rw [half_pow_two_mul, pow_succ x (2 * k)]
    push_cast
    field_simp [hx0]
    ring
  | succ ℓ =>
    have hshift := (hasSum_arcsin_shift (2 * (ℓ + 1)) hx).mul_right ((x ^ (2 * (ℓ + 1) + 1))⁻¹)
    have hexp_sub : 2 * (ℓ + 1) - 1 = 2 * ℓ + 1 := by omega
    have hdiv2 : 2 * (ℓ + 1) / 2 = ℓ + 1 := by omega
    have h2l2 : 2 * (ℓ + 1) = 2 * ℓ + 2 := by omega
    rw [hdiv2]
    rw [hexp_sub, arcsinMoment1_eq (2 * ℓ + 1) hx.le,
      arcsinMomentF1_two_mul_add_one, arcsinMomentG1_two_mul_add_one,
      arcsinMomentH1_two_mul_add_one] at hshift
    have hrhs : (Real.arcsin x * x ^ (2 * (ℓ + 1)) -
        ((2 * (ℓ + 1) : ℕ) : ℝ) * (1 / (((2 * ℓ + 1 : ℕ) : ℝ) + 1) *
          ((x ^ (2 * ℓ + 2) - ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / 4 ^ (ℓ + 1)) * Real.arcsin x +
            ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / (2 * 4 ^ (ℓ + 1)) *
              (∑ j ∈ Finset.range (ℓ + 1),
                (2 * x) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ))) *
              √(1 - x ^ 2) + 0))) * (x ^ (2 * (ℓ + 1) + 1))⁻¹ =
        (((2 * (ℓ + 1)).choose (ℓ + 1) : ℝ) / (2 * x) ^ (2 * (ℓ + 1) + 1) *
          (2 * Real.arcsin x - √(1 - x ^ 2) *
            ∑ j ∈ Finset.range (ℓ + 1),
              (2 * x) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ)))) := by
      have hpow2 : (2 * x) ^ (2 * (ℓ + 1) + 1) = 2 * 4 ^ (ℓ + 1) * x ^ (2 * (ℓ + 1) + 1) := by
        rw [mul_pow, pow_add 2 (2 * (ℓ + 1)) 1, pow_mul 2 2 (ℓ + 1),
          show (2 : ℝ) ^ 2 = 4 by norm_num, pow_one]
        ring
      have hxpow : x ^ (2 * (ℓ + 1) + 1) ≠ 0 := pow_ne_zero _ hx0
      have hden : (2 * (ℓ : ℝ) + 2) ≠ 0 := by positivity
      have h4 : (4 : ℝ) ^ (ℓ + 1) ≠ 0 := by positivity
      rw [hpow2, h2l2]
      push_cast
      have h2l2' : (2 * (ℓ : ℝ) + 1 + 1) = 2 * (ℓ : ℝ) + 2 := by ring
      rw [h2l2']
      field_simp [hxpow, hden, h4]
      ring
    rw [hrhs] at hshift
    refine hshift.congr_fun fun k ↦ ?_
    have hxpow : x ^ (2 * (ℓ + 1) + 1) ≠ 0 := pow_ne_zero _ hx0
    have hexp : 2 * k + 1 + 2 * (ℓ + 1) = 2 * k + (2 * (ℓ + 1) + 1) := by omega
    rw [half_pow_two_mul, hexp, pow_add x (2 * k) (2 * (ℓ + 1) + 1)]
    field_simp [hxpow]

/-- Closed-form evaluation (`HasSum` form) of the shifted central-binomial power series
`∑_{k = 0}^∞ ((2k).choose k / (2k + n + 1)) * (x / 2)^{2k}` for even `n` and `|x| ≤ 1`,
`x ≠ 0`. -/
theorem hasSum_centralBinom_div_add_even {n : ℕ} (hn : Even n)
    {x : ℝ} (hx : |x| ≤ 1) (hx0 : x ≠ 0) :
    HasSum
      (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + (n : ℝ) + 1) * (x / 2) ^ (2 * k))
      ((n.choose (n / 2) : ℝ) / (2 * x) ^ (n + 1) *
        (2 * Real.arcsin x - √(1 - x ^ 2) *
          ∑ j ∈ Finset.range (n / 2),
            (2 * x) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ)))) := by
  have h2x : (2 * x) ^ (n + 1) ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero hx0)
  refine hasSum_centralBinom_div_add_of_lt_one n hx hx0 ?_
    (fun _ hy hy0 ↦ hasSum_centralBinom_div_add_even_of_lt_one hn hy hy0)
  fun_prop (disch := assumption)

/-- Closed-form evaluation (`tsum` form) of
`∑' k, ((2k).choose k / (2k + n + 1)) * (x / 2)^{2k}` for even `n` and `|x| ≤ 1`, `x ≠ 0`. -/
theorem tsum_centralBinom_div_add_even {n : ℕ} (hn : Even n)
    {x : ℝ} (hx : |x| ≤ 1) (hx0 : x ≠ 0) :
    (∑' k : ℕ, ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + (n : ℝ) + 1) * (x / 2) ^ (2 * k)) =
      (n.choose (n / 2) : ℝ) / (2 * x) ^ (n + 1) *
        (2 * Real.arcsin x - √(1 - x ^ 2) *
          ∑ j ∈ Finset.range (n / 2),
            (2 * x) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ))) :=
  (hasSum_centralBinom_div_add_even hn hx hx0).tsum_eq

private lemma odd_succ_mul_centralBinom_succ_eq (ℓ : ℕ) :
    ((2 * ℓ + 2 : ℝ) * ((2 * ℓ + 2).choose (ℓ + 1) : ℝ)) =
      4 * (2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ) := by
  have h := congr_arg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ ℓ)
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    show 2 * (ℓ + 1) = 2 * ℓ + 2 by omega] at h
  push_cast at h
  linarith

private lemma hasSum_centralBinom_div_add_odd_of_lt_one {n : ℕ} (hn : Odd n)
    {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) :
    HasSum
      (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + (n : ℝ) + 1) * (x / 2) ^ (2 * k))
      ((2 / x) ^ (n + 1) / (((n : ℝ) + 1) * ((n + 1).choose ((n + 1) / 2) : ℝ)) *
        (1 - √(1 - x ^ 2) *
          ∑ j ∈ Finset.Icc 0 ((n - 1) / 2), ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j))) := by
  obtain ⟨ℓ, rfl⟩ := hn
  have hshift := (hasSum_arcsin_shift (2 * ℓ + 1) hx).mul_right ((x ^ (2 * ℓ + 2))⁻¹)
  have hsub : 2 * ℓ + 1 - 1 = 2 * ℓ := by omega
  have hdiv_succ : (2 * ℓ + 1 + 1) / 2 = ℓ + 1 := by omega
  have hdiv_pred : (2 * ℓ + 1 - 1) / 2 = ℓ := by omega
  rw [hdiv_succ, hdiv_pred, show 2 * ℓ + 1 + 1 = 2 * ℓ + 2 by omega,
    ← Nat.range_succ_eq_Icc_zero ℓ]
  rw [hsub, arcsinMoment1_eq (2 * ℓ) hx.le, arcsinMomentF1_two_mul,
    arcsinMomentG1_two_mul, arcsinMomentH1_two_mul] at hshift
  have hrhs : (Real.arcsin x * x ^ (2 * ℓ + 1) -
      ((2 * ℓ + 1 : ℕ) : ℝ) * (1 / (((2 * ℓ : ℕ) : ℝ) + 1) *
        (x ^ (2 * ℓ + 1) * Real.arcsin x +
          4 ^ ℓ / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
            (∑ j ∈ Finset.range (ℓ + 1), ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j)) *
            √(1 - x ^ 2) +
          -4 ^ ℓ / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ))))) * (x ^ (2 * ℓ + 2))⁻¹ =
      (2 / x) ^ (2 * ℓ + 2) /
        ((((2 * ℓ + 1 : ℕ) : ℝ) + 1) * ((2 * ℓ + 2).choose (ℓ + 1) : ℝ)) *
        (1 - √(1 - x ^ 2) *
          ∑ j ∈ Finset.range (ℓ + 1), ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j)) := by
    have hpow2 : (2 / x) ^ (2 * ℓ + 2) = 4 * 4 ^ ℓ / x ^ (2 * ℓ + 2) := by
      rw [div_pow, show 2 * ℓ + 2 = 2 * (ℓ + 1) by omega, pow_mul 2 2 (ℓ + 1)]
      norm_num
      rw [pow_succ' 4 ℓ]
    have hrel := odd_succ_mul_centralBinom_succ_eq ℓ
    have hc0 : ((2 * ℓ).choose ℓ : ℝ) ≠ 0 := centralBinom_cast_ne_zero ℓ
    have hc1 : ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) ≠ 0 := by
      simpa [Nat.mul_add] using centralBinom_cast_ne_zero (ℓ + 1)
    have hxpow : x ^ (2 * ℓ + 2) ≠ 0 := pow_ne_zero _ hx0
    have h2l1 : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
    have h2l2 : (2 * (ℓ : ℝ) + 2) ≠ 0 := by positivity
    rw [hpow2]
    push_cast
    have hcast : 2 * (ℓ : ℝ) + 1 + 1 = 2 * (ℓ : ℝ) + 2 := by ring
    rw [hcast, hrel]
    field_simp [hc0, hxpow, h2l1]
    ring
  rw [hrhs] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  have hxpow : x ^ (2 * ℓ + 2) ≠ 0 := pow_ne_zero _ hx0
  have hexp : 2 * k + 1 + (2 * ℓ + 1) = 2 * k + (2 * ℓ + 2) := by omega
  rw [half_pow_two_mul, hexp, pow_add x (2 * k) (2 * ℓ + 2)]
  field_simp [hxpow]

/-- Closed-form evaluation (`HasSum` form) of the shifted central-binomial power series
`∑_{k = 0}^∞ ((2k).choose k / (2k + n + 1)) * (x / 2)^{2k}` for odd `n` and `|x| ≤ 1`,
`x ≠ 0`. -/
theorem hasSum_centralBinom_div_add_odd {n : ℕ} (hn : Odd n)
    {x : ℝ} (hx : |x| ≤ 1) (hx0 : x ≠ 0) :
    HasSum
      (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + (n : ℝ) + 1) * (x / 2) ^ (2 * k))
      ((2 / x) ^ (n + 1) / (((n : ℝ) + 1) * ((n + 1).choose ((n + 1) / 2) : ℝ)) *
        (1 - √(1 - x ^ 2) *
          ∑ j ∈ Finset.Icc 0 ((n - 1) / 2), ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j))) := by
  refine hasSum_centralBinom_div_add_of_lt_one n hx hx0 ?_
    (fun _ hy hy0 ↦ hasSum_centralBinom_div_add_odd_of_lt_one hn hy hy0)
  fun_prop (disch := assumption)

/-- Closed-form evaluation (`tsum` form) of
`∑' k, ((2k).choose k / (2k + n + 1)) * (x / 2)^{2k}` for odd `n` and `|x| ≤ 1`, `x ≠ 0`. -/
theorem tsum_centralBinom_div_add_odd {n : ℕ} (hn : Odd n)
    {x : ℝ} (hx : |x| ≤ 1) (hx0 : x ≠ 0) :
    (∑' k : ℕ, ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + (n : ℝ) + 1) * (x / 2) ^ (2 * k)) =
      (2 / x) ^ (n + 1) / (((n : ℝ) + 1) * ((n + 1).choose ((n + 1) / 2) : ℝ)) *
        (1 - √(1 - x ^ 2) *
          ∑ j ∈ Finset.Icc 0 ((n - 1) / 2), ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j)) :=
  (hasSum_centralBinom_div_add_odd hn hx hx0).tsum_eq

/-! ### Evaluations at `x = 1` and Gamma-binomial unification -/

private lemma centralBinom_div_four_pow_term_eq (n k : ℕ) :
    ((2 * k).choose k : ℝ) / (4 ^ k * (2 * (k : ℝ) + (n : ℝ) + 1)) =
      ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + (n : ℝ) + 1) * ((1 : ℝ) / 2) ^ (2 * k) := by
  rw [half_pow_two_mul, one_pow, mul_one_div, div_div, mul_comm (4 ^ k)]

/-- Evaluation (`HasSum` form) of `∑_{k = 0}^∞ (2k).choose k / (4^k * (2k + n + 1))` for even
`n : ℕ`. -/
theorem hasSum_centralBinom_div_four_pow_even {n : ℕ} (hn : Even n) :
    HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (4 ^ k * (2 * (k : ℝ) + (n : ℝ) + 1)))
      ((n.choose (n / 2) : ℝ) * Real.pi / 2 ^ (n + 1)) := by
  have h := hasSum_centralBinom_div_add_even hn (x := 1) (by norm_num) one_ne_zero
  simp only [mul_one, Real.arcsin_one, one_pow, sub_self, Real.sqrt_zero, zero_mul, sub_zero] at h
  have hrhs : (n.choose (n / 2) : ℝ) / 2 ^ (n + 1) * (2 * (Real.pi / 2)) =
      (n.choose (n / 2) : ℝ) * Real.pi / 2 ^ (n + 1) := by ring
  rw [hrhs] at h
  exact h.congr_fun (centralBinom_div_four_pow_term_eq n)

/-- Evaluation (`tsum` form) of `∑' k, (2k).choose k / (4^k * (2k + n + 1))` for even `n : ℕ`. -/
theorem tsum_centralBinom_div_four_pow_even {n : ℕ} (hn : Even n) :
    (∑' k : ℕ, ((2 * k).choose k : ℝ) / (4 ^ k * (2 * (k : ℝ) + (n : ℝ) + 1))) =
      (n.choose (n / 2) : ℝ) * Real.pi / 2 ^ (n + 1) :=
  (hasSum_centralBinom_div_four_pow_even hn).tsum_eq

/-- Evaluation (`HasSum` form) of `∑_{k = 0}^∞ (2k).choose k / (4^k * (2k + n + 1))` for odd
`n : ℕ`. -/
theorem hasSum_centralBinom_div_four_pow_odd {n : ℕ} (hn : Odd n) :
    HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (4 ^ k * (2 * (k : ℝ) + (n : ℝ) + 1)))
      (2 ^ (n - 1) / ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ))) := by
  have h := hasSum_centralBinom_div_add_odd hn (x := 1) (by norm_num) one_ne_zero
  simp only [div_one, one_pow, sub_self, Real.sqrt_zero, zero_mul, sub_zero, mul_one] at h
  obtain ⟨ℓ, rfl⟩ := hn
  have hrhs : (2 : ℝ) ^ (2 * ℓ + 1 + 1) /
      ((((2 * ℓ + 1 : ℕ) : ℝ) + 1) * ((2 * ℓ + 1 + 1).choose ((2 * ℓ + 1 + 1) / 2) : ℝ)) =
      2 ^ (2 * ℓ + 1 - 1) /
        (((2 * ℓ + 1 : ℕ) : ℝ) * ((2 * ℓ + 1 - 1).choose ((2 * ℓ + 1 - 1) / 2) : ℝ)) := by
    have h1 : 2 * ℓ + 1 + 1 = 2 * ℓ + 2 := by omega
    have h2 : (2 * ℓ + 2) / 2 = ℓ + 1 := by omega
    have h3 : 2 * ℓ + 1 - 1 = 2 * ℓ := by omega
    have h4 : 2 * ℓ / 2 = ℓ := by omega
    rw [h1, h2, h3, h4, show (2 : ℝ) ^ (2 * ℓ + 2) = 4 * 2 ^ (2 * ℓ) by
      rw [pow_add]; norm_num; ring]
    have hrel := odd_succ_mul_centralBinom_succ_eq ℓ
    have hc0 : ((2 * ℓ).choose ℓ : ℝ) ≠ 0 := centralBinom_cast_ne_zero ℓ
    have hodd : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    have hcast : 2 * (ℓ : ℝ) + 1 + 1 = 2 * (ℓ : ℝ) + 2 := by ring
    rw [hcast, hrel]
    field_simp [hc0, hodd]
  rw [hrhs] at h
  exact h.congr_fun (centralBinom_div_four_pow_term_eq (2 * ℓ + 1))

/-- Evaluation (`tsum` form) of `∑' k, (2k).choose k / (4^k * (2k + n + 1))` for odd `n : ℕ`. -/
theorem tsum_centralBinom_div_four_pow_odd {n : ℕ} (hn : Odd n) :
    (∑' k : ℕ, ((2 * k).choose k : ℝ) / (4 ^ k * (2 * (k : ℝ) + (n : ℝ) + 1))) =
      2 ^ (n - 1) / ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ)) :=
  (hasSum_centralBinom_div_four_pow_odd hn).tsum_eq

/-- Parity-split evaluation (`HasSum` form) of `∑_{k = 0}^∞ (2k).choose k / (4^k * (2k + n + 1))`
for all `n : ℕ`. -/
theorem hasSum_centralBinom_div_four_pow_cases (n : ℕ) :
    HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (4 ^ k * (2 * (k : ℝ) + (n : ℝ) + 1)))
      (if Even n then (n.choose (n / 2) : ℝ) * Real.pi / 2 ^ (n + 1)
       else 2 ^ (n - 1) / ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ))) := by
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte]
    exact hasSum_centralBinom_div_four_pow_even hn
  · simp only [hn, ↓reduceIte]
    exact hasSum_centralBinom_div_four_pow_odd (Nat.not_even_iff_odd.mp hn)

/-- Parity-split evaluation (`tsum` form) of `∑' k, (2k).choose k / (4^k * (2k + n + 1))` for all
`n : ℕ`. -/
theorem tsum_centralBinom_div_four_pow_cases (n : ℕ) :
    (∑' k : ℕ, ((2 * k).choose k : ℝ) / (4 ^ k * (2 * (k : ℝ) + (n : ℝ) + 1))) =
      if Even n then (n.choose (n / 2) : ℝ) * Real.pi / 2 ^ (n + 1)
      else 2 ^ (n - 1) / ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ)) :=
  (hasSum_centralBinom_div_four_pow_cases n).tsum_eq

/-- For odd `n : ℕ`, the central-binomial quotient `2^n / (n * (n - 1).choose ((n - 1) / 2))`
equals the half-integer Gamma-binomial expression `gammaChoose n (n / 2) * π / 2^n`. -/
theorem odd_gammaChoose_half_eq {n : ℕ} (hn : Odd n) :
    2 ^ n / ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ)) =
      Real.gammaChoose (n : ℝ) ((n : ℝ) / 2) * Real.pi / 2 ^ n := by
  obtain ⟨ℓ, rfl⟩ := hn
  have hsub : 2 * ℓ + 1 - 1 = 2 * ℓ := by omega
  have hdiv : 2 * ℓ / 2 = ℓ := by omega
  rw [hsub, hdiv]
  have hgc_even : ((2 * ℓ).choose ℓ : ℝ) =
      Real.Gamma (2 * (ℓ : ℝ) + 1) / (Real.Gamma ((ℓ : ℝ) + 1) * Real.Gamma ((ℓ : ℝ) + 1)) := by
    rw [← Real.gammaChoose_natCast, Real.gammaChoose_def]
    have ha : ((2 * ℓ : ℕ) : ℝ) - (ℓ : ℝ) + 1 = (ℓ : ℝ) + 1 := by push_cast; ring
    rw [ha]; push_cast; rfl
  have hgc_odd : Real.gammaChoose ((2 * ℓ + 1 : ℕ) : ℝ) (((2 * ℓ + 1 : ℕ) : ℝ) / 2) =
      Real.Gamma (2 * (ℓ : ℝ) + 2) /
        (Real.Gamma ((ℓ : ℝ) + 3 / 2) * Real.Gamma ((ℓ : ℝ) + 3 / 2)) := by
    rw [Real.gammaChoose_def]
    have ha1 : ((2 * ℓ + 1 : ℕ) : ℝ) + 1 = 2 * (ℓ : ℝ) + 2 := by push_cast; ring
    have ha2 : ((2 * ℓ + 1 : ℕ) : ℝ) / 2 + 1 = (ℓ : ℝ) + 3 / 2 := by push_cast; ring
    have ha3 : ((2 * ℓ + 1 : ℕ) : ℝ) - ((2 * ℓ + 1 : ℕ) : ℝ) / 2 + 1 = (ℓ : ℝ) + 3 / 2 := by
      push_cast; ring
    rw [ha1, ha2, ha3]
  have hdup1 := Real.Gamma_mul_Gamma_add_half ((ℓ : ℝ) + 1 / 2)
  have hdup2 := Real.Gamma_mul_Gamma_add_half ((ℓ : ℝ) + 1)
  have h1_arg1 : (ℓ : ℝ) + 1 / 2 + 1 / 2 = (ℓ : ℝ) + 1 := by ring
  have h1_arg2 : 2 * ((ℓ : ℝ) + 1 / 2) = 2 * (ℓ : ℝ) + 1 := by ring
  have h1_exp : 1 - (2 * (ℓ : ℝ) + 1) = -((2 * ℓ : ℕ) : ℝ) := by push_cast; ring
  rw [h1_arg1, h1_arg2, h1_exp, Real.rpow_neg zero_le_two, Real.rpow_natCast] at hdup1
  have h2_arg1 : (ℓ : ℝ) + 1 + 1 / 2 = (ℓ : ℝ) + 3 / 2 := by ring
  have h2_arg2 : 2 * ((ℓ : ℝ) + 1) = 2 * (ℓ : ℝ) + 2 := by ring
  have h2_exp : 1 - (2 * (ℓ : ℝ) + 2) = -((2 * ℓ + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h2_arg1, h2_arg2, h2_exp, Real.rpow_neg zero_le_two, Real.rpow_natCast] at hdup2
  have hstep : Real.Gamma ((ℓ : ℝ) + 3 / 2) =
      ((ℓ : ℝ) + 1 / 2) * Real.Gamma ((ℓ : ℝ) + 1 / 2) := by
    rw [show (ℓ : ℝ) + 3 / 2 = ((ℓ : ℝ) + 1 / 2) + 1 by ring]
    exact Real.Gamma_add_one (by positivity)
  have hG_l1 : Real.Gamma ((ℓ : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG_l32 : Real.Gamma ((ℓ : ℝ) + 3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG_2l1 : Real.Gamma (2 * (ℓ : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h2_2l : (2 : ℝ) ^ (2 * ℓ) ≠ 0 := by positivity
  have h2_2l1 : (2 : ℝ) ^ (2 * ℓ + 1) ≠ 0 := by positivity
  have hodd_ne : (((2 * ℓ + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hdup1' : Real.Gamma (2 * (ℓ : ℝ) + 1) * √Real.pi =
      (2 : ℝ) ^ (2 * ℓ) * Real.Gamma ((ℓ : ℝ) + 1 / 2) * Real.Gamma ((ℓ : ℝ) + 1) := by
    calc Real.Gamma (2 * (ℓ : ℝ) + 1) * √Real.pi
        = Real.Gamma (2 * (ℓ : ℝ) + 1) * (((2 : ℝ) ^ (2 * ℓ))⁻¹ * (2 : ℝ) ^ (2 * ℓ)) *
            √Real.pi := by rw [inv_mul_cancel₀ h2_2l, mul_one]
      _ = (Real.Gamma (2 * (ℓ : ℝ) + 1) * ((2 : ℝ) ^ (2 * ℓ))⁻¹ * √Real.pi) *
            (2 : ℝ) ^ (2 * ℓ) := by ring
      _ = (2 : ℝ) ^ (2 * ℓ) * Real.Gamma ((ℓ : ℝ) + 1 / 2) * Real.Gamma ((ℓ : ℝ) + 1) := by
            rw [← hdup1]; ring
  have hdup2' : Real.Gamma (2 * (ℓ : ℝ) + 2) * √Real.pi =
      (2 : ℝ) ^ (2 * ℓ + 1) * Real.Gamma ((ℓ : ℝ) + 1) * Real.Gamma ((ℓ : ℝ) + 3 / 2) := by
    calc Real.Gamma (2 * (ℓ : ℝ) + 2) * √Real.pi
        = Real.Gamma (2 * (ℓ : ℝ) + 2) * (((2 : ℝ) ^ (2 * ℓ + 1))⁻¹ * (2 : ℝ) ^ (2 * ℓ + 1)) *
            √Real.pi := by rw [inv_mul_cancel₀ h2_2l1, mul_one]
      _ = (Real.Gamma (2 * (ℓ : ℝ) + 2) * ((2 : ℝ) ^ (2 * ℓ + 1))⁻¹ * √Real.pi) *
            (2 : ℝ) ^ (2 * ℓ + 1) := by ring
      _ = (2 : ℝ) ^ (2 * ℓ + 1) * Real.Gamma ((ℓ : ℝ) + 1) * Real.Gamma ((ℓ : ℝ) + 3 / 2) := by
            rw [← hdup2]; ring
  have hprod : (((2 * ℓ + 1 : ℕ) : ℝ)) * Real.Gamma (2 * (ℓ : ℝ) + 1) *
      Real.Gamma (2 * (ℓ : ℝ) + 2) * Real.pi =
      ((2 : ℝ) ^ (2 * ℓ + 1)) ^ 2 * (Real.Gamma ((ℓ : ℝ) + 1) * Real.Gamma ((ℓ : ℝ) + 1)) *
        (Real.Gamma ((ℓ : ℝ) + 3 / 2) * Real.Gamma ((ℓ : ℝ) + 3 / 2)) := by
    have hp2 : ((2 : ℝ) ^ (2 * ℓ + 1)) ^ 2 = 2 * (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (2 * ℓ + 1) := by
      rw [sq, pow_succ' 2 (2 * ℓ), mul_assoc]
    calc (((2 * ℓ + 1 : ℕ) : ℝ)) * Real.Gamma (2 * (ℓ : ℝ) + 1) *
          Real.Gamma (2 * (ℓ : ℝ) + 2) * Real.pi
        = (((2 * ℓ + 1 : ℕ) : ℝ)) * Real.Gamma (2 * (ℓ : ℝ) + 1) *
            Real.Gamma (2 * (ℓ : ℝ) + 2) * (√Real.pi * √Real.pi) := by
              rw [Real.mul_self_sqrt Real.pi_pos.le]
      _ = (((2 * ℓ + 1 : ℕ) : ℝ)) * (Real.Gamma (2 * (ℓ : ℝ) + 1) * √Real.pi) *
            (Real.Gamma (2 * (ℓ : ℝ) + 2) * √Real.pi) := by ring
      _ = (((2 * ℓ + 1 : ℕ) : ℝ)) *
            ((2 : ℝ) ^ (2 * ℓ) * Real.Gamma ((ℓ : ℝ) + 1 / 2) * Real.Gamma ((ℓ : ℝ) + 1)) *
            ((2 : ℝ) ^ (2 * ℓ + 1) * Real.Gamma ((ℓ : ℝ) + 1) *
              Real.Gamma ((ℓ : ℝ) + 3 / 2)) := by rw [hdup1', hdup2']
      _ = (2 * (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (2 * ℓ + 1)) *
            (Real.Gamma ((ℓ : ℝ) + 1) * Real.Gamma ((ℓ : ℝ) + 1)) *
            ((((ℓ : ℝ) + 1 / 2) * Real.Gamma ((ℓ : ℝ) + 1 / 2)) *
              Real.Gamma ((ℓ : ℝ) + 3 / 2)) := by push_cast; ring
      _ = ((2 : ℝ) ^ (2 * ℓ + 1)) ^ 2 * (Real.Gamma ((ℓ : ℝ) + 1) * Real.Gamma ((ℓ : ℝ) + 1)) *
            (Real.Gamma ((ℓ : ℝ) + 3 / 2) * Real.Gamma ((ℓ : ℝ) + 3 / 2)) := by
            rw [← hstep, ← hp2]
  have hden_l : (((2 * ℓ + 1 : ℕ) : ℝ)) * ((2 * ℓ).choose ℓ : ℝ) ≠ 0 :=
    mul_ne_zero hodd_ne (centralBinom_cast_ne_zero ℓ)
  rw [div_eq_div_iff hden_l h2_2l1, hgc_even, hgc_odd]
  have h1 : (2 : ℝ) ^ (2 * ℓ + 1) * (2 : ℝ) ^ (2 * ℓ + 1) = ((2 : ℝ) ^ (2 * ℓ + 1)) ^ 2 :=
    (sq _).symm
  have h2 : Real.Gamma (2 * (ℓ : ℝ) + 2) /
      (Real.Gamma ((ℓ : ℝ) + 3 / 2) * Real.Gamma ((ℓ : ℝ) + 3 / 2)) * Real.pi *
      (((2 * ℓ + 1 : ℕ) : ℝ) * (Real.Gamma (2 * (ℓ : ℝ) + 1) /
        (Real.Gamma ((ℓ : ℝ) + 1) * Real.Gamma ((ℓ : ℝ) + 1)))) =
      (((2 * ℓ + 1 : ℕ) : ℝ) * Real.Gamma (2 * (ℓ : ℝ) + 1) *
        Real.Gamma (2 * (ℓ : ℝ) + 2) * Real.pi) /
      ((Real.Gamma ((ℓ : ℝ) + 1) * Real.Gamma ((ℓ : ℝ) + 1)) *
        (Real.Gamma ((ℓ : ℝ) + 3 / 2) * Real.Gamma ((ℓ : ℝ) + 3 / 2))) := by ring
  rw [h1, h2, hprod, mul_assoc (((2 : ℝ) ^ (2 * ℓ + 1)) ^ 2),
    mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero hG_l1 hG_l1) (mul_ne_zero hG_l32 hG_l32))]

/-- Unified Gamma-binomial evaluation (`HasSum` form) of
`∑_{k = 0}^∞ (2k).choose k / (4^k * (2k + n + 1)) = gammaChoose n (n / 2) * π / 2^{n + 1}` for
every `n : ℕ`. -/
theorem hasSum_centralBinom_div_four_pow (n : ℕ) :
    HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (4 ^ k * (2 * (k : ℝ) + (n : ℝ) + 1)))
      (Real.gammaChoose (n : ℝ) ((n : ℝ) / 2) * Real.pi / 2 ^ (n + 1)) := by
  rcases n.even_or_odd' with ⟨ℓ, rfl | rfl⟩
  · have hev : Even (2 * ℓ) := even_two_mul ℓ
    have hdiv : ((2 * ℓ : ℕ) : ℝ) / 2 = ((2 * ℓ / 2 : ℕ) : ℝ) := by
      rw [Nat.mul_div_right ℓ zero_lt_two]
      push_cast; ring
    rw [hdiv, Real.gammaChoose_natCast]
    exact hasSum_centralBinom_div_four_pow_even hev
  · have hodd : Odd (2 * ℓ + 1) := ⟨ℓ, rfl⟩
    have h := hasSum_centralBinom_div_four_pow_odd hodd
    have hgamma := odd_gammaChoose_half_eq hodd
    have hrhs : (2 : ℝ) ^ (2 * ℓ + 1 - 1) /
        (((2 * ℓ + 1 : ℕ) : ℝ) * ((2 * ℓ + 1 - 1).choose ((2 * ℓ + 1 - 1) / 2) : ℝ)) =
        Real.gammaChoose ((2 * ℓ + 1 : ℕ) : ℝ) (((2 * ℓ + 1 : ℕ) : ℝ) / 2) * Real.pi /
          2 ^ (2 * ℓ + 1 + 1) := by
      have hp1 : (2 : ℝ) ^ (2 * ℓ + 1) = 2 * 2 ^ (2 * ℓ + 1 - 1) := by
        rw [show 2 * ℓ + 1 - 1 = 2 * ℓ by omega, pow_succ' 2 (2 * ℓ)]
      have hp2 : (2 : ℝ) ^ (2 * ℓ + 1 + 1) = 2 * 2 ^ (2 * ℓ + 1) := pow_succ' 2 (2 * ℓ + 1)
      calc (2 : ℝ) ^ (2 * ℓ + 1 - 1) /
              (((2 * ℓ + 1 : ℕ) : ℝ) * ((2 * ℓ + 1 - 1).choose ((2 * ℓ + 1 - 1) / 2) : ℝ))
          = (1 / 2 : ℝ) * ((2 * (2 : ℝ) ^ (2 * ℓ + 1 - 1)) /
              (((2 * ℓ + 1 : ℕ) : ℝ) * ((2 * ℓ + 1 - 1).choose ((2 * ℓ + 1 - 1) / 2) : ℝ))) := by
              ring
        _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * ℓ + 1) /
              (((2 * ℓ + 1 : ℕ) : ℝ) * ((2 * ℓ + 1 - 1).choose ((2 * ℓ + 1 - 1) / 2) : ℝ))) := by
              rw [hp1]
        _ = (1 / 2 : ℝ) * (Real.gammaChoose ((2 * ℓ + 1 : ℕ) : ℝ) (((2 * ℓ + 1 : ℕ) : ℝ) / 2) *
              Real.pi / 2 ^ (2 * ℓ + 1)) := by rw [hgamma]
        _ = Real.gammaChoose ((2 * ℓ + 1 : ℕ) : ℝ) (((2 * ℓ + 1 : ℕ) : ℝ) / 2) * Real.pi /
              (2 * 2 ^ (2 * ℓ + 1)) := by ring
        _ = Real.gammaChoose ((2 * ℓ + 1 : ℕ) : ℝ) (((2 * ℓ + 1 : ℕ) : ℝ) / 2) * Real.pi /
              2 ^ (2 * ℓ + 1 + 1) := by rw [hp2]
    rwa [hrhs] at h

/-- Unified Gamma-binomial evaluation (`tsum` form) of
`∑' k, (2k).choose k / (4^k * (2k + n + 1)) = gammaChoose n (n / 2) * π / 2^{n + 1}` for every
`n : ℕ`. -/
theorem tsum_centralBinom_div_four_pow (n : ℕ) :
    (∑' k : ℕ, ((2 * k).choose k : ℝ) / (4 ^ k * (2 * (k : ℝ) + (n : ℝ) + 1))) =
      Real.gammaChoose (n : ℝ) ((n : ℝ) / 2) * Real.pi / 2 ^ (n + 1) :=
  (hasSum_centralBinom_div_four_pow n).tsum_eq

/-! ### Explicit evaluations at `x = 1 / 2` -/

private lemma arcsin_one_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

private lemma sqrt_one_sub_one_half_sq : √(1 - (1 / 2 : ℝ) ^ 2) = √3 / 2 := by
  have h1 : (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 := by norm_num
  have h2 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [h1, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), h2]

private lemma hasSum_centralBinom_div_sixteen_pow_even_shift (m : ℕ) :
    HasSum
      (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (16 ^ k * (2 * (k : ℝ) + (2 * m + 1 : ℝ))))
      (((2 * m).choose m : ℝ) *
        (Real.pi / 3 - √3 / 2 *
          ∑ j ∈ Finset.range m, 1 / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ)))) := by
  have h := hasSum_centralBinom_div_add_even (even_two_mul m)
    (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h2x : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  have hdiv : 2 * m / 2 = m := Nat.mul_div_right m zero_lt_two
  rw [h2x, one_pow, div_one, arcsin_one_half, sqrt_one_sub_one_half_sq, hdiv] at h
  have hrhs : ((2 * m).choose m : ℝ) *
      (2 * (Real.pi / 6) - √3 / 2 *
        ∑ j ∈ Finset.range m, 1 ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ))) =
      ((2 * m).choose m : ℝ) *
        (Real.pi / 3 - √3 / 2 *
          ∑ j ∈ Finset.range m, 1 / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ))) := by
    simp only [one_pow]
    ring
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  have h16 : ((1 / 2 : ℝ) / 2) ^ (2 * k) = 1 / 16 ^ k := by
    rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, div_pow, one_pow, pow_mul 4 2 k]
    norm_num
  rw [h16, mul_one_div, div_div, mul_comm (16 ^ k)]
  push_cast
  ring_nf

private lemma hasSum_centralBinom_div_sixteen_pow_of_eq (m : ℕ) {c v : ℝ}
    (hc : (2 : ℝ) * (m : ℝ) + 1 = c)
    (hv : ((2 * m).choose m : ℝ) * (Real.pi / 3 - √3 / 2 *
      ∑ j ∈ Finset.range m, 1 / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ))) = v) :
    HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (16 ^ k * (2 * (k : ℝ) + c))) v := by
  have h := hasSum_centralBinom_div_sixteen_pow_even_shift m
  rw [hv] at h
  exact h.congr_fun fun k ↦ by rw [← hc]

/-- Explicit evaluation (`HasSum` form) of `∑_{k = 0}^∞ (2k).choose k / (16^k * (2k + 1)) =
π / 3`. -/
theorem hasSum_centralBinom_div_sixteen_pow_mul_add_one :
    HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (16 ^ k * (2 * (k : ℝ) + 1))) (Real.pi / 3) :=
  hasSum_centralBinom_div_sixteen_pow_of_eq 0 (by norm_num) (by norm_num [Nat.choose])

/-- Explicit evaluation (`tsum` form) of `∑' k, (2k).choose k / (16^k * (2k + 1)) = π / 3`. -/
theorem tsum_centralBinom_div_sixteen_pow_mul_add_one :
    (∑' k : ℕ, ((2 * k).choose k : ℝ) / (16 ^ k * (2 * (k : ℝ) + 1))) = Real.pi / 3 :=
  hasSum_centralBinom_div_sixteen_pow_mul_add_one.tsum_eq

/-- Explicit evaluation (`HasSum` form) of `∑_{k = 0}^∞ (2k).choose k / (16^k * (2k + 3)) =
2 * π / 3 - √3`. -/
theorem hasSum_centralBinom_div_sixteen_pow_mul_add_three :
    HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (16 ^ k * (2 * (k : ℝ) + 3)))
      (2 * Real.pi / 3 - √3) := by
  refine hasSum_centralBinom_div_sixteen_pow_of_eq 1 (by norm_num) ?_
  simp only [Finset.sum_range_one]; norm_num [Nat.choose]; ring

/-- Explicit evaluation (`tsum` form) of `∑' k, (2k).choose k / (16^k * (2k + 3)) =
2 * π / 3 - √3`. -/
theorem tsum_centralBinom_div_sixteen_pow_mul_add_three :
    (∑' k : ℕ, ((2 * k).choose k : ℝ) / (16 ^ k * (2 * (k : ℝ) + 3))) = 2 * Real.pi / 3 - √3 :=
  hasSum_centralBinom_div_sixteen_pow_mul_add_three.tsum_eq

/-- Explicit evaluation (`HasSum` form) of `∑_{k = 0}^∞ (2k).choose k / (16^k * (2k + 5)) =
2 * π - 7 * √3 / 2`. -/
theorem hasSum_centralBinom_div_sixteen_pow_mul_add_five :
    HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (16 ^ k * (2 * (k : ℝ) + 5)))
      (2 * Real.pi - 7 * √3 / 2) := by
  refine hasSum_centralBinom_div_sixteen_pow_of_eq 2 (by norm_num) ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.choose]; ring

/-- Explicit evaluation (`tsum` form) of `∑' k, (2k).choose k / (16^k * (2k + 5)) =
2 * π - 7 * √3 / 2`. -/
theorem tsum_centralBinom_div_sixteen_pow_mul_add_five :
    (∑' k : ℕ, ((2 * k).choose k : ℝ) / (16 ^ k * (2 * (k : ℝ) + 5))) = 2 * Real.pi - 7 * √3 / 2 :=
  hasSum_centralBinom_div_sixteen_pow_mul_add_five.tsum_eq

/-- Explicit evaluation (`HasSum` form) of `∑_{k = 0}^∞ (2k).choose k / (16^k * (2k + 7)) =
20 * π / 3 - 12 * √3`. -/
theorem hasSum_centralBinom_div_sixteen_pow_mul_add_seven :
    HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (16 ^ k * (2 * (k : ℝ) + 7)))
      (20 * Real.pi / 3 - 12 * √3) := by
  refine hasSum_centralBinom_div_sixteen_pow_of_eq 3 (by norm_num) ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.choose]; ring

/-- Explicit evaluation (`tsum` form) of `∑' k, (2k).choose k / (16^k * (2k + 7)) =
20 * π / 3 - 12 * √3`. -/
theorem tsum_centralBinom_div_sixteen_pow_mul_add_seven :
    (∑' k : ℕ, ((2 * k).choose k : ℝ) / (16 ^ k * (2 * (k : ℝ) + 7))) =
      20 * Real.pi / 3 - 12 * √3 :=
  hasSum_centralBinom_div_sixteen_pow_mul_add_seven.tsum_eq

/-- Explicit evaluation (`HasSum` form) of `∑_{k = 0}^∞ (2k).choose k / (16^k * (2k + 9)) =
70 * π / 3 - 169 * √3 / 4`. -/
theorem hasSum_centralBinom_div_sixteen_pow_mul_add_nine :
    HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (16 ^ k * (2 * (k : ℝ) + 9)))
      (70 * Real.pi / 3 - 169 * √3 / 4) := by
  refine hasSum_centralBinom_div_sixteen_pow_of_eq 4 (by norm_num) ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.choose]; ring

/-- Explicit evaluation (`tsum` form) of `∑' k, (2k).choose k / (16^k * (2k + 9)) =
70 * π / 3 - 169 * √3 / 4`. -/
theorem tsum_centralBinom_div_sixteen_pow_mul_add_nine :
    (∑' k : ℕ, ((2 * k).choose k : ℝ) / (16 ^ k * (2 * (k : ℝ) + 9))) =
      70 * Real.pi / 3 - 169 * √3 / 4 :=
  hasSum_centralBinom_div_sixteen_pow_mul_add_nine.tsum_eq

/-- Explicit evaluation (`HasSum` form) of `∑_{k = 0}^∞ (2k).choose k / (16^k * (2k + 11)) =
84 * π - 1523 * √3 / 10`. -/
theorem hasSum_centralBinom_div_sixteen_pow_mul_add_eleven :
    HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (16 ^ k * (2 * (k : ℝ) + 11)))
      (84 * Real.pi - 1523 * √3 / 10) := by
  refine hasSum_centralBinom_div_sixteen_pow_of_eq 5 (by norm_num) ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.choose]; ring

/-- Explicit evaluation (`tsum` form) of `∑' k, (2k).choose k / (16^k * (2k + 11)) =
84 * π - 1523 * √3 / 10`. -/
theorem tsum_centralBinom_div_sixteen_pow_mul_add_eleven :
    (∑' k : ℕ, ((2 * k).choose k : ℝ) / (16 ^ k * (2 * (k : ℝ) + 11))) =
      84 * Real.pi - 1523 * √3 / 10 :=
  hasSum_centralBinom_div_sixteen_pow_mul_add_eleven.tsum_eq

/-! ### Power-series tail transformations and counterexample witness -/

/-- Tail `HasSum` evaluation for the generating series of `2 * arcsin x / √(1 - x^2)` on
`|x| < 1`. -/
theorem hasSum_two_mul_pow_odd_div_centralBinom_tail {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    HasSum
      (fun j : ℕ ↦ (2 * x) ^ (2 * (n + j) + 1) /
        (((2 * (n + j)).choose (n + j) : ℝ) * (2 * ((n + j : ℕ) : ℝ) + 1)))
      (2 * Real.arcsin x / √(1 - x ^ 2) -
        ∑ j ∈ Finset.range n,
          (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) := by
  have hfull := hasSum_two_mul_arcsin_div_sqrt hx
  rw [← sub_add_cancel (2 * Real.arcsin x / √(1 - x ^ 2))
    (∑ j ∈ Finset.range n,
      (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1)))] at hfull
  have h := (hasSum_nat_add_iff
    (f := fun m : ℕ ↦ (2 * x) ^ (2 * m + 1) / (((2 * m).choose m : ℝ) * (2 * (m : ℝ) + 1)))
    n).mpr hfull
  exact h.congr_fun fun j ↦ by rw [Nat.add_comm n j]

/-- Odd-power central-binomial series transformation (`HasSum` form) relating
`∑_{k = 0}^∞ ((2k).choose k * x^{2k + 2n + 1}) / (4^k * (2k + 2n + 1))` to `√(1 - x^2)` times the
`j ≥ n` tail of `2 * arcsin x / √(1 - x^2)` for `|x| < 1` and `n : ℕ`. -/
theorem hasSum_centralBinom_pow_odd_eq_sqrt_mul_tail {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    HasSum
      (fun k : ℕ ↦ ((2 * k).choose k : ℝ) * x ^ (2 * k + 2 * n + 1) /
        (4 ^ k * (2 * (k : ℝ) + 2 * (n : ℝ) + 1)))
      (((2 * n).choose n : ℝ) * √(1 - x ^ 2) / 2 ^ (2 * n + 1) *
        ∑' j : ℕ, (2 * x) ^ (2 * (n + j) + 1) /
          (((2 * (n + j)).choose (n + j) : ℝ) * (2 * ((n + j : ℕ) : ℝ) + 1))) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have htail0 : (∑' j : ℕ, ((2 : ℝ) * 0) ^ (2 * (n + j) + 1) /
        (((2 * (n + j)).choose (n + j) : ℝ) * (2 * ((n + j : ℕ) : ℝ) + 1))) = 0 := by
      simp [zero_pow (Nat.succ_ne_zero _)]
    rw [htail0, mul_zero]
    exact hasSum_zero.congr_fun fun k ↦ by simp [zero_pow (Nat.succ_ne_zero _)]
  · have hev := (hasSum_centralBinom_div_add_even (even_two_mul n) hx.le hx0).mul_right
      (x ^ (2 * n + 1))
    have htail := (hasSum_two_mul_pow_odd_div_centralBinom_tail hx n).tsum_eq
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
    have hsqrt_ne : √(1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hdiv : 2 * n / 2 = n := Nat.mul_div_right n zero_lt_two
    have hsum_congr :
        (∑ j ∈ Finset.range n,
          (2 * x) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ))) =
        ∑ j ∈ Finset.range n,
          (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have hparen : 2 * Real.arcsin x - √(1 - x ^ 2) *
        (∑ j ∈ Finset.range n,
          (2 * x) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ))) =
        √(1 - x ^ 2) * ∑' j : ℕ, (2 * x) ^ (2 * (n + j) + 1) /
          (((2 * (n + j)).choose (n + j) : ℝ) * (2 * ((n + j : ℕ) : ℝ) + 1)) := by
      rw [hsum_congr, htail, mul_sub, mul_div_cancel₀ _ hsqrt_ne]
    rw [hdiv, hparen] at hev
    have hrhs : ((2 * n).choose n : ℝ) / (2 * x) ^ (2 * n + 1) *
        (√(1 - x ^ 2) * ∑' j : ℕ, (2 * x) ^ (2 * (n + j) + 1) /
          (((2 * (n + j)).choose (n + j) : ℝ) * (2 * ((n + j : ℕ) : ℝ) + 1))) *
          x ^ (2 * n + 1) =
        ((2 * n).choose n : ℝ) * √(1 - x ^ 2) / 2 ^ (2 * n + 1) *
          ∑' j : ℕ, (2 * x) ^ (2 * (n + j) + 1) /
            (((2 * (n + j)).choose (n + j) : ℝ) * (2 * ((n + j : ℕ) : ℝ) + 1)) := by
      have hxpow : x ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ hx0
      rw [mul_pow 2 x (2 * n + 1)]
      field_simp [hxpow]
    rw [hrhs] at hev
    refine hev.congr_fun fun k ↦ ?_
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hden : (2 * (k : ℝ) + 2 * (n : ℝ) + 1) ≠ 0 := by positivity
    rw [half_pow_two_mul, show 2 * k + 2 * n + 1 = 2 * k + (2 * n + 1) by omega,
      pow_add x (2 * k) (2 * n + 1)]
    push_cast
    field_simp [h4, hden]

/-- Odd-power central-binomial series transformation (`tsum` form) on `|x| < 1`. -/
theorem tsum_centralBinom_pow_odd_eq_sqrt_mul_tail {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    (∑' k : ℕ, ((2 * k).choose k : ℝ) * x ^ (2 * k + 2 * n + 1) /
        (4 ^ k * (2 * (k : ℝ) + 2 * (n : ℝ) + 1))) =
      ((2 * n).choose n : ℝ) * √(1 - x ^ 2) / 2 ^ (2 * n + 1) *
        ∑' j : ℕ, (2 * x) ^ (2 * (n + j) + 1) /
          (((2 * (n + j)).choose (n + j) : ℝ) * (2 * ((n + j : ℕ) : ℝ) + 1)) :=
  (hasSum_centralBinom_pow_odd_eq_sqrt_mul_tail hx n).tsum_eq

/-- Tail `HasSum` evaluation for the generating series of `1 / √(1 - x^2)` on `|x| < 1`. -/
theorem hasSum_centralBinom_mul_half_pow_tail {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    HasSum
      (fun j : ℕ ↦ ((2 * (n + j)).choose (n + j) : ℝ) * (x / 2) ^ (2 * (n + j)))
      (1 / √(1 - x ^ 2) -
        ∑ j ∈ Finset.range n, ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j)) := by
  have hfull := hasSum_centralBinom_mul_half_pow hx
  rw [← sub_add_cancel (1 / √(1 - x ^ 2))
    (∑ j ∈ Finset.range n, ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j))] at hfull
  have h := (hasSum_nat_add_iff
    (f := fun m : ℕ ↦ ((2 * m).choose m : ℝ) * (x / 2) ^ (2 * m)) n).mpr hfull
  exact h.congr_fun fun j ↦ by rw [Nat.add_comm n j]

/-- Even-power central-binomial series transformation (`HasSum` form) relating
`∑_{k = 0}^∞ ((2k).choose k / (2k + 2n)) * (x / 2)^{2k + 2n}` to `√(1 - x^2)` times the `j ≥ n`
tail of `1 / √(1 - x^2)` for `|x| < 1` and `1 ≤ n`. -/
theorem hasSum_centralBinom_half_pow_even_eq_sqrt_mul_tail {x : ℝ} (hx : |x| < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    HasSum
      (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + 2 * (n : ℝ)) *
        (x / 2) ^ (2 * k + 2 * n))
      (√(1 - x ^ 2) / (2 * (n : ℝ) * ((2 * n).choose n : ℝ)) *
        ∑' j : ℕ, ((2 * (n + j)).choose (n + j) : ℝ) * (x / 2) ^ (2 * (n + j))) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have htail0 : (∑' j : ℕ, ((2 * (n + j)).choose (n + j) : ℝ) *
        ((0 : ℝ) / 2) ^ (2 * (n + j))) = 0 := by
      refine (tsum_congr fun j ↦ ?_).trans tsum_zero
      have hne : 2 * (n + j) ≠ 0 := by omega
      simp [zero_pow hne]
    rw [htail0, mul_zero]
    refine hasSum_zero.congr_fun fun k ↦ ?_
    have hne : 2 * k + 2 * n ≠ 0 := by omega
    simp [zero_pow hne]
  · obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hodd_idx : Odd (2 * ℓ + 1) := ⟨ℓ, rfl⟩
    have hodd := (hasSum_centralBinom_div_add_odd hodd_idx hx.le hx0).mul_right
      ((x / 2) ^ (2 * (ℓ + 1)))
    have htail := (hasSum_centralBinom_mul_half_pow_tail hx (ℓ + 1)).tsum_eq
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
    have hsqrt_ne : √(1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hdiv_succ : (2 * ℓ + 1 + 1) / 2 = ℓ + 1 := by omega
    have hdiv_pred : (2 * ℓ + 1 - 1) / 2 = ℓ := by omega
    rw [hdiv_succ, hdiv_pred, show 2 * ℓ + 1 + 1 = 2 * (ℓ + 1) by omega,
      ← Nat.range_succ_eq_Icc_zero ℓ] at hodd
    have hparen : 1 - √(1 - x ^ 2) *
        (∑ j ∈ Finset.range (ℓ + 1), ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j)) =
        √(1 - x ^ 2) * ∑' j : ℕ,
          ((2 * (ℓ + 1 + j)).choose (ℓ + 1 + j) : ℝ) * (x / 2) ^ (2 * (ℓ + 1 + j)) := by
      rw [htail, mul_sub, mul_one_div_cancel hsqrt_ne]
    rw [hparen] at hodd
    have hrhs : (2 / x) ^ (2 * (ℓ + 1)) /
        ((((2 * ℓ + 1 : ℕ) : ℝ) + 1) * ((2 * (ℓ + 1)).choose (ℓ + 1) : ℝ)) *
        (√(1 - x ^ 2) * ∑' j : ℕ,
          ((2 * (ℓ + 1 + j)).choose (ℓ + 1 + j) : ℝ) * (x / 2) ^ (2 * (ℓ + 1 + j))) *
        (x / 2) ^ (2 * (ℓ + 1)) =
        √(1 - x ^ 2) / (2 * ((ℓ + 1 : ℕ) : ℝ) * ((2 * (ℓ + 1)).choose (ℓ + 1) : ℝ)) *
          ∑' j : ℕ,
            ((2 * (ℓ + 1 + j)).choose (ℓ + 1 + j) : ℝ) * (x / 2) ^ (2 * (ℓ + 1 + j)) := by
      have hprod_one : (2 / x) ^ (2 * (ℓ + 1)) * (x / 2) ^ (2 * (ℓ + 1)) = 1 := by
        rw [← mul_pow, div_mul_div_cancel₀ hx0, div_self two_ne_zero, one_pow]
      have hden_eq : (((2 * ℓ + 1 : ℕ) : ℝ) + 1) = 2 * ((ℓ + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hden_eq]
      calc (2 / x) ^ (2 * (ℓ + 1)) /
              (2 * ((ℓ + 1 : ℕ) : ℝ) * ((2 * (ℓ + 1)).choose (ℓ + 1) : ℝ)) *
              (√(1 - x ^ 2) * ∑' j : ℕ,
                ((2 * (ℓ + 1 + j)).choose (ℓ + 1 + j) : ℝ) * (x / 2) ^ (2 * (ℓ + 1 + j))) *
              (x / 2) ^ (2 * (ℓ + 1))
          = ((2 / x) ^ (2 * (ℓ + 1)) * (x / 2) ^ (2 * (ℓ + 1))) *
              (√(1 - x ^ 2) / (2 * ((ℓ + 1 : ℕ) : ℝ) * ((2 * (ℓ + 1)).choose (ℓ + 1) : ℝ)) *
                ∑' j : ℕ, ((2 * (ℓ + 1 + j)).choose (ℓ + 1 + j) : ℝ) *
                  (x / 2) ^ (2 * (ℓ + 1 + j))) := by ring
        _ = √(1 - x ^ 2) / (2 * ((ℓ + 1 : ℕ) : ℝ) * ((2 * (ℓ + 1)).choose (ℓ + 1) : ℝ)) *
              ∑' j : ℕ, ((2 * (ℓ + 1 + j)).choose (ℓ + 1 + j) : ℝ) *
                (x / 2) ^ (2 * (ℓ + 1 + j)) := by rw [hprod_one, one_mul]
    rw [hrhs] at hodd
    refine hodd.congr_fun fun k ↦ ?_
    rw [pow_add (x / 2) (2 * k) (2 * (ℓ + 1)), ← mul_assoc]
    congr 2
    push_cast
    ring

/-- Repaired even-power central-binomial series transformation (`tsum` form): for `|x| < 1` and
`1 ≤ n`, `2n * (2n).choose n * ∑' k, ((2k).choose k / (2k + 2n)) * (x / 2)^{2k + 2n} =
√(1 - x^2) * ∑' j, (2(n + j)).choose (n + j) * (x / 2)^{2(n + j)}`. -/
theorem mul_centralBinom_tsum_half_pow_even_eq_sqrt_mul_tail {x : ℝ} (hx : |x| < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    2 * (n : ℝ) * ((2 * n).choose n : ℝ) *
        (∑' k : ℕ, ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + 2 * (n : ℝ)) *
          (x / 2) ^ (2 * k + 2 * n)) =
      √(1 - x ^ 2) * ∑' j : ℕ, ((2 * (n + j)).choose (n + j) : ℝ) * (x / 2) ^ (2 * (n + j)) := by
  rw [(hasSum_centralBinom_half_pow_even_eq_sqrt_mul_tail hx hn).tsum_eq]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_ne : ((2 * n).choose n : ℝ) ≠ 0 := centralBinom_cast_ne_zero n
  have hprod_ne : 2 * (n : ℝ) * ((2 * n).choose n : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hn_ne) hc_ne
  field_simp [hprod_ne]

/-- Disproof of the unamended printed form of `(3.13)` at `n = 1` and `x = 1 / 2`: both series
converge, yet the left-hand side is strictly less than `5 / 48` while the right-hand side is at
least `1 / 8`. -/
theorem not_printed_eq_3_13_at_one_half :
    Summable (fun k : ℕ ↦
      ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + 2 * (1 : ℝ) + 1) *
        ((1 / 2 : ℝ) / 2) ^ (2 * k + 2 * 1 + 1)) ∧
    Summable (fun j : ℕ ↦
      ((2 * (1 + j)).choose (1 + j) : ℝ) * ((1 / 2 : ℝ) / 2) ^ (2 * (1 + j))) ∧
    2 * (1 : ℝ) * ((2 * 1).choose 1 : ℝ) *
      (∑' k : ℕ, ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + 2 * (1 : ℝ) + 1) *
        ((1 / 2 : ℝ) / 2) ^ (2 * k + 2 * 1 + 1)) ≠
      ∑' j : ℕ, ((2 * (1 + j)).choose (1 + j) : ℝ) * ((1 / 2 : ℝ) / 2) ^ (2 * (1 + j)) := by
  have hlhs_hasSum : HasSum
      (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + 2 * (1 : ℝ) + 1) *
        ((1 / 2 : ℝ) / 2) ^ (2 * k + 2 * 1 + 1))
      ((1 / 64 : ℝ) * (2 * Real.pi / 3 - √3)) := by
    have h := hasSum_centralBinom_div_sixteen_pow_mul_add_three.mul_left (1 / 64 : ℝ)
    refine h.congr_fun fun k ↦ ?_
    have hpow : ((1 / 2 : ℝ) / 2) ^ (2 * k + 2 * 1 + 1) = (1 / 64 : ℝ) / 16 ^ k := by
      rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, show 2 * k + 2 * 1 + 1 = 2 * k + 3 by omega,
        pow_add, div_pow, one_pow, pow_mul 4 2 k]
      norm_num; ring
    have h16 : (16 : ℝ) ^ k ≠ 0 := by positivity
    have hden : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    rw [hpow]; field_simp [h16, hden]; ring
  have hrhs_sum : Summable (fun j : ℕ ↦
      ((2 * (1 + j)).choose (1 + j) : ℝ) * ((1 / 2 : ℝ) / 2) ^ (2 * (1 + j))) :=
    (hasSum_centralBinom_mul_half_pow_tail (x := (1 / 2 : ℝ)) (by norm_num) 1).summable
  refine ⟨hlhs_hasSum.summable, hrhs_sum, ?_⟩
  rw [hlhs_hasSum.tsum_eq]
  have hsqrt3 : (1 : ℝ) < √3 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hlhs_lt : 2 * (1 : ℝ) * ((2 * 1).choose 1 : ℝ) *
      ((1 / 64 : ℝ) * (2 * Real.pi / 3 - √3)) < 1 / 8 := by
    norm_num [Nat.choose]; linarith [Real.pi_lt_four, hsqrt3]
  have hrhs_ge : (1 / 8 : ℝ) ≤ ∑' j : ℕ,
      ((2 * (1 + j)).choose (1 + j) : ℝ) * ((1 / 2 : ℝ) / 2) ^ (2 * (1 + j)) := by
    have h0 := hrhs_sum.le_tsum 0 (fun _ _ ↦ by positivity)
    have hval : ((2 * (1 + 0)).choose (1 + 0) : ℝ) * ((1 / 2 : ℝ) / 2) ^ (2 * (1 + 0)) =
        1 / 8 := by norm_num [Nat.choose]
    linarith
  linarith

end

end Papers.arxiv_2511_18032
