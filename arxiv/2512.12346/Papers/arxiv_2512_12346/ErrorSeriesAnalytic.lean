module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Aritram Dhar, "On
   Glaisher's Partition Theorem", arXiv:2512.12346, https://arxiv.org/abs/2512.12346. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12346.QPochhammerAnalyticEval
public import Papers.arxiv_2512_12346.ErrorSeries
public import Papers.arxiv_2512_12346.ErrorSeriesLiteral
public import Papers.arxiv_2512_12346.ModThreeAnalytic

/-!
# Analytic Open-Unit-Disk Error Series Identities and Literal Counterexample

This module connects the formal power series coefficients `glaisherE m n` and
`glaisherELiteral m n` with their complex analytic error series `errorSeries m q` and
`errorSeriesLiteral m q` on the open unit disk $\lVert q \rVert < 1$, proving:

* The analytic power-series bridges for eq. `(1.7)`, the $m = 2$ evaluation
  $\varepsilon_2(q) = 1 - q$, and the Theorem 1.5 series
  identity for $\sum_{n=0}^{\infty} E_3(n) q^n$.
* An analytic open-unit-disk disproof (`not_theorem_1_4_literal_analytic`) showing that the
  literal base-$q$ print of eq. `(1.7)` fails $\varepsilon_2^{\mathrm{lit}}(q) = 1 - q$ on
  $\lVert q \rVert < 1$.

## Main declarations

* `hasSum_glaisherE_mul_pow`, `errorSeries_eq_tsum_glaisherE`, `errorSeries_two_eq`.
* `hasSum_glaisherELiteral_mul_pow`, `errorSeriesLiteral_eq_tsum_glaisherELiteral`,
  `not_theorem_1_4_literal_analytic`.
* `hasSum_glaisherE_three_mul_pow`, `tsum_glaisherE_three_mul_pow_eq`.
-/

public section

namespace Papers.arxiv_2512_12346

open Finset Filter
open scoped Topology

/-- Analytic power-series `HasSum` evaluation of `errorSeries m q` on the open unit disk
`‖q‖ < 1` for $m \ge 2$. -/
theorem hasSum_glaisherE_mul_pow {m : ℕ} (hm : 2 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ glaisherE m n * q ^ n) (errorSeries m q) := by
  rw [errorSeries_def]
  simp_rw [glaisherE_def, errorPowerSeries_def]
  exact hasSum_coeff_tsum_error_general hm (by omega : 1 ≤ m) hq

/-- Analytic power-series evaluation $\varepsilon_m(q) = \sum_{n=0}^{\infty} E_m(n) q^n$ on
`‖q‖ < 1` for $m \ge 2$. -/
theorem errorSeries_eq_tsum_glaisherE {m : ℕ} (hm : 2 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    errorSeries m q = ∑' n : ℕ, glaisherE m n * q ^ n :=
  (hasSum_glaisherE_mul_pow hm hq).tsum_eq.symm

/-- Analytic evaluation $\varepsilon_2(q) = 1 - q$ on the open unit disk `‖q‖ < 1`. -/
theorem errorSeries_two_eq {q : ℂ} (hq : ‖q‖ < 1) : errorSeries 2 q = 1 - q := by
  rw [errorSeries_eq_tsum_glaisherE le_rfl hq, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · rw [Finset.sum_pair zero_ne_one, glaisherE_two_zero, glaisherE_two_one, pow_zero, pow_one]
    ring
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    rcases d with _ | _ | k
    · exact absurd rfl hd.1
    · exact absurd rfl hd.2
    · rw [show k + 1 + 1 = k + 2 from rfl, glaisherE_two_add_two, zero_mul]

/-- Analytic power-series evaluation of `errorSeriesLiteral m q` on $\lVert q \rVert < 1$:
$$\sum_{n=0}^{\infty} E_m^{\mathrm{lit}}(n) q^n = \varepsilon_m^{\mathrm{lit}}(q).$$ -/
theorem hasSum_glaisherELiteral_mul_pow {m : ℕ} (hm : 2 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ glaisherELiteral m n * q ^ n) (errorSeriesLiteral m q) := by
  have h := hasSum_coeff_tsum_error_general (m := m) (stepA := 1) hm le_rfl hq
  simp only [pow_one, ← errorPowerSeriesLiteral_def, ← glaisherELiteral_def,
    ← errorSeriesLiteral_def] at h
  exact h

/-- `tsum` form of the analytic evaluation of `errorSeriesLiteral m q` on $\lVert q \rVert < 1$. -/
theorem errorSeriesLiteral_eq_tsum_glaisherELiteral {m : ℕ} (hm : 2 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    errorSeriesLiteral m q = ∑' n : ℕ, glaisherELiteral m n * q ^ n :=
  (hasSum_glaisherELiteral_mul_pow hm hq).tsum_eq.symm

private theorem exists_glaisherELiteral_two_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖glaisherELiteral 2 n‖ ≤ M * (2 : ℝ) ^ n := by
  have hhalf_lt : ‖(1 / 2 : ℂ)‖ < 1 := by
    rw [one_div, norm_inv, Complex.norm_ofNat]
    norm_num
  have hs_half : Summable fun n : ℕ ↦ glaisherELiteral 2 n * (1 / 2 : ℂ) ^ n :=
    (hasSum_glaisherELiteral_mul_pow le_rfl hhalf_lt).summable
  have ht0 : Tendsto (fun n : ℕ ↦ ‖glaisherELiteral 2 n * (1 / 2 : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hs_half.tendsto_atTop_zero.norm
  rw [Metric.tendsto_atTop] at ht0
  obtain ⟨N₀, hN₀⟩ := ht0 1 zero_lt_one
  let M : ℝ := 1 + ∑ k ∈ Finset.range N₀, ‖glaisherELiteral 2 k * (1 / 2 : ℂ) ^ k‖
  have hM0 : 0 ≤ M := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hM : ∀ n : ℕ, ‖glaisherELiteral 2 n * (1 / 2 : ℂ) ^ n‖ ≤ M := fun n ↦ by
    by_cases hn : N₀ ≤ n
    · have hd := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
      have hS : 0 ≤ ∑ k ∈ Finset.range N₀, ‖glaisherELiteral 2 k * (1 / 2 : ℂ) ^ k‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith only [hd, hS]
    · have hle : ‖glaisherELiteral 2 n * (1 / 2 : ℂ) ^ n‖ ≤
          ∑ k ∈ Finset.range N₀, ‖glaisherELiteral 2 k * (1 / 2 : ℂ) ^ k‖ :=
        Finset.single_le_sum (f := fun k : ℕ ↦ ‖glaisherELiteral 2 k * (1 / 2 : ℂ) ^ k‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
      linarith only [hle]
  refine ⟨M, hM0, fun n ↦ ?_⟩
  have hn := hM n
  rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by
    rw [one_div, norm_inv, Complex.norm_ofNat, one_div]] at hn
  have hmul := mul_le_mul_of_nonneg_right hn (pow_nonneg zero_le_two n)
  rwa [mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one] at hmul

/-- Analytic counterexample to literal `v3` Theorem 1.4:
$\varepsilon_2^{\mathrm{lit}}(q)$ is not $1 - q$ on the open unit disk $\lVert q \rVert < 1$. -/
theorem not_theorem_1_4_literal_analytic :
    ¬ (∀ q : ℂ, ‖q‖ < 1 → errorSeriesLiteral 2 q = 1 - q) := by
  intro h
  obtain ⟨M, hM0, hcoeff_le⟩ := exists_glaisherELiteral_two_bound
  have hden_pos : 0 < 64 * (M + 1) := by linarith only [hM0]
  have hq_spec :
      ∃ q : ℂ, q ≠ 0 ∧ ‖q‖ < 1 ∧ (2 : ℝ) * ‖q‖ ≤ 1 / 2 ∧ 32 * M * ‖q‖ < 1 := by
    let qR : ℝ := 1 / (64 * (M + 1))
    have hqR_pos : 0 < qR := div_pos zero_lt_one hden_pos
    have hq_norm : ‖(qR : ℂ)‖ = qR := by
      rw [Complex.norm_real, Real.norm_of_nonneg hqR_pos.le]
    refine ⟨(qR : ℂ), ?_, ?_, ?_, ?_⟩
    · intro h0
      rw [h0, norm_zero] at hq_norm
      linarith only [hqR_pos, hq_norm]
    · rw [hq_norm]
      have hlt : qR ≤ 1 / 64 := by
        dsimp only [qR]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hM0])
      linarith only [hlt]
    · rw [hq_norm]
      have hle : qR ≤ 1 / 4 := by
        dsimp only [qR]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hM0])
      linarith only [hle]
    · rw [hq_norm]
      dsimp only [qR]
      rw [mul_one_div, div_lt_one hden_pos]
      linarith only [hM0]
  obtain ⟨q, hq_ne, hq_lt, h2q_le, hlt_one⟩ := hq_spec
  have hs_tail := (hasSum_nat_add_iff' 4).mpr (hasSum_glaisherELiteral_mul_pow le_rfl hq_lt)
  have hsum4 : (∑ n ∈ Finset.range 4, glaisherELiteral 2 n * q ^ n) = 1 - q - q ^ 3 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      glaisherELiteral_two_zero, glaisherELiteral_two_one, glaisherELiteral_two_two,
      glaisherELiteral_two_three]
    ring
  have htail_has : HasSum (fun k : ℕ ↦ glaisherELiteral 2 (k + 4) * q ^ (k + 4)) (q ^ 3) := by
    have heq : errorSeriesLiteral 2 q - ∑ n ∈ Finset.range 4, glaisherELiteral 2 n * q ^ n =
        q ^ 3 := by
      rw [h q hq_lt, hsum4]
      ring
    exact heq ▸ hs_tail
  have hq3_ne : q ^ 3 ≠ 0 := pow_ne_zero 3 hq_ne
  have hdiv_has : HasSum (fun k : ℕ ↦ glaisherELiteral 2 (k + 4) * q ^ (k + 1)) 1 := by
    rw [← div_self hq3_ne]
    refine (htail_has.div_const (q ^ 3)).congr_fun fun k ↦ eq_div_of_mul_eq hq3_ne ?_
    rw [mul_assoc, ← pow_add, show k + 1 + 3 = k + 4 by omega]
  have hB_sum : Summable fun k : ℕ ↦ (16 * M * ‖q‖) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (16 * M * ‖q‖)
  have hB_tsum : (∑' k : ℕ, (16 * M * ‖q‖) * (1 / 2 : ℝ) ^ k) = 32 * M * ‖q‖ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
    ring
  have h16_nn : 0 ≤ 16 * M * ‖q‖ := mul_nonneg (mul_nonneg (by norm_num) hM0) (norm_nonneg q)
  have hterm_le : ∀ k : ℕ,
      ‖glaisherELiteral 2 (k + 4) * q ^ (k + 1)‖ ≤ (16 * M * ‖q‖) * (1 / 2 : ℝ) ^ k :=
    fun k ↦ by
      rw [norm_mul, norm_pow]
      have hc := hcoeff_le (k + 4)
      have hpow_le : (2 * ‖q‖) ^ k ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_left₀ (mul_nonneg zero_le_two (norm_nonneg q)) h2q_le k
      calc ‖glaisherELiteral 2 (k + 4)‖ * ‖q‖ ^ (k + 1)
          ≤ M * (2 : ℝ) ^ (k + 4) * ‖q‖ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg q) _)
        _ = (16 * M * ‖q‖) * (2 * ‖q‖) ^ k := by
            rw [pow_add, pow_succ', mul_pow]
            norm_num
            ring
        _ ≤ (16 * M * ‖q‖) * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hpow_le h16_nn
  have hnorm_sum : Summable fun k : ℕ ↦ ‖glaisherELiteral 2 (k + 4) * q ^ (k + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hB_sum
  have h1_le : (1 : ℝ) ≤ 32 * M * ‖q‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖∑' k : ℕ, glaisherELiteral 2 (k + 4) * q ^ (k + 1)‖ := by rw [hdiv_has.tsum_eq]
      _ ≤ ∑' k : ℕ, ‖glaisherELiteral 2 (k + 4) * q ^ (k + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, (16 * M * ‖q‖) * (1 / 2 : ℝ) ^ k :=
        hnorm_sum.tsum_le_tsum hterm_le hB_sum
      _ = 32 * M * ‖q‖ := hB_tsum
  linarith only [h1_le, hlt_one]

/-- Analytic coefficient-sum bridge for Theorem 1.5: on
$\lVert q \rVert < 1$, $\sum_{n=0}^{\infty} E_3(n) q^n$ converges to $\varepsilon_3(q)$. -/
theorem hasSum_glaisherE_three_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ glaisherE 3 n * q ^ n) (errorSeries 3 q) :=
  hasSum_glaisherE_mul_pow (by omega) hq

/-- Analytic series form of Theorem 1.5: on
$\lVert q \rVert < 1$,
$$\sum_{n=0}^{\infty} E_3(n) q^n = 2 - q - 2 q^2 + \sum_{n=2}^{\infty} (-1)^n \chi_3(n - 1)
q^{\binom{n+1}{2} + 1}.$$ -/
theorem tsum_glaisherE_three_mul_pow_eq {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, glaisherE 3 n * q ^ n) =
      2 - q - 2 * q ^ 2 +
        ∑' n : {n : ℕ // 2 ≤ n}, (-1 : ℂ) ^ (n : ℕ) *
          chi 3 (((n : ℕ) : ℤ) - 1) * q ^ (((n : ℕ) + 1).choose 2 + 1) := by
  rw [(hasSum_glaisherE_three_mul_pow hq).tsum_eq, errorSeries_three_eq hq]

end Papers.arxiv_2512_12346
