module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Gomez, Cesar Guayasamin,
   "Heteroclinic Connection in a Nicholson's delayed model with Harvesting term",
   arXiv:2505.11657, https://arxiv.org/abs/2505.11657. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11657.MainHeteroclinic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Intended-Domain Parameter Witnesses and Errata Counterexample

This module provides non-vacuity verification on the numerical parameter tuple
$(\delta, H, \rho, \sigma, r) = (1, 2, 6, 0.15, 1.8)$ used in Figures 2–4 and Section 3.3 of
Adrian Gomez and Cesar Guayasamin, *Heteroclinic Connection in a Nicholson's delayed model with
Harvesting term* (`arXiv:2505.11657`), together with a genuine-domain counterexample for the
endpoint discrepancy in Lemma 3.3, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_11657.exampleSigma0`: threshold harvesting delay $\sigma_0 \in (0.15, 0.2)$
  solving $2 \sigma_0 e^{1 + \sigma_0} = 1$ for $(\delta, H) = (1, 2)$.
* `Papers.arxiv_2505_11657.exampleLam`: positive root $\lambda > 0.34$ of the characteristic
  equation $\chi_0(z) = 0$ for $(\delta, H, \rho, \sigma, r) = (1, 2, 6, 3/20, 9/5)$.
* `Papers.arxiv_2505_11657.example_nicholson_heteroclinic`: direct instantiation of
  `exists_monotone_heteroclinic_nicholson` (Theorem 1.1 `\label{uno}`) showing joint
  satisfiability of all theorem hypotheses on a concrete parameter tuple from the paper.
* `Papers.arxiv_2505_11657.example_mu_section3_3`: verification that $\mu = 6.7093$ satisfies
  $\mu - \delta - H e^{\sigma \mu} > 0$ as stated in Section 3.3.
* `Papers.arxiv_2505_11657.lemma3_3_erratum_counterexample`: genuine-domain counterexample at
  $(\delta, H, \rho, \sigma, r) = (1, 2, 6, \sigma_0, 9/5)$ satisfying every standing hypothesis
  `(A1)`–`(A2)` and $\sigma \in (0, \sigma_0]$ while violating the neighborhood inequality of
  Lemma 3.3 at the endpoint $\sigma = \sigma_0$.

## Source correspondence

* Section 3.2, Figures 2–4 and Section 3.3 numerical parameters (lines 771, 875, 1021–1040):
  `exampleSigma0`, `exampleLam`, `example_nicholson_heteroclinic`, `example_mu_section3_3`.
* Section 3.2, Lemma 3.3 `\label{lema_cond1}` endpoint counterexample (lines 637–675):
  `lemma3_3_erratum_counterexample`.

## Formalization Notes

* Section 3.2, Lemma 3.3 `\label{lema_cond1}` (lines 637–675 of `arXiv:2505.11657v1`):
  `lemma3_3_erratum_counterexample` exhibits a concrete parameter tuple
  $(\delta, H, \rho, \sigma, r) = (1, 2, 6, \sigma_0, 9/5)$ satisfying all standing assumptions
  of the paper where no $\epsilon > 0$ neighborhood of $\mu_0 = 1/\sigma_0 + \delta$ satisfies
  $\mu - \delta - H e^{\sigma_0 \mu} \ge 0$.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2505_11657

/-! ### Reproduction-to-Loss Ratio and Threshold Delay $\sigma_0$ -/

/-- The parameter tuple $(\delta, H, \rho) = (1, 2, 6)$ satisfies $1 < \rho / (\delta + H) \le e$.
-/
theorem example_ratio_bounds :
    1 < (6 : ℝ) / (1 + 2) ∧ (6 : ℝ) / (1 + 2) ≤ Real.exp 1 := by
  have h1 : (6 : ℝ) / (1 + 2) = 2 := by norm_num
  rw [h1]
  exact ⟨by norm_num, le_trans (by norm_num) Real.exp_one_gt_d9.le⟩

/-- Unique positive threshold harvesting delay $\sigma_0 > 0$ satisfying
$2 \sigma_0 e^{1 + \sigma_0} = 1$ for $(\delta, H) = (1, 2)$. -/
def exampleSigma0 : ℝ :=
  Classical.choose (existsUnique_pos_sigma0 (δ := 1) (H := 2) (by norm_num) (by norm_num))

/-- Positivity of `exampleSigma0`. -/
theorem exampleSigma0_pos : 0 < exampleSigma0 :=
  (Classical.choose_spec
    (existsUnique_pos_sigma0 (δ := 1) (H := 2) (by norm_num) (by norm_num))).1.1

/-- Defining equation $2 \sigma_0 e^{1 + \sigma_0} = 1$ for `exampleSigma0`. -/
theorem exampleSigma0_eq : 2 * exampleSigma0 * Real.exp (1 + exampleSigma0 * 1) = 1 :=
  (Classical.choose_spec
    (existsUnique_pos_sigma0 (δ := 1) (H := 2) (by norm_num) (by norm_num))).1.2

private theorem strictMonoOn_threshold_fn :
    StrictMonoOn (fun x : ℝ ↦ 2 * x * Real.exp (1 + x * 1)) (Set.Ioi 0) := by
  intro x _ y hy hxy
  have h1 : (2 : ℝ) * x < 2 * y := by linarith
  have h2 : Real.exp (1 + x * 1) ≤ Real.exp (1 + y * 1) := Real.exp_le_exp.2 (by linarith)
  calc 2 * x * Real.exp (1 + x * 1)
      < 2 * y * Real.exp (1 + x * 1) := mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
    _ ≤ 2 * y * Real.exp (1 + y * 1) :=
        mul_le_mul_of_nonneg_left h2 (mul_pos (by norm_num) hy).le

/-- Lower bound $3/20 < \sigma_0$, placing $\sigma = 0.15$ strictly inside $(0, \sigma_0)$. -/
theorem exampleSigma0_gt : (3 / 20 : ℝ) < exampleSigma0 := by
  have hexp_sub : (17 / 20 : ℝ) ≤ Real.exp (-(3 / 20 : ℝ)) := by
    have h := Real.add_one_le_exp (-(3 / 20 : ℝ))
    linarith
  have hexp_pos_bound : Real.exp (3 / 20 : ℝ) ≤ 20 / 17 := by
    rw [Real.exp_neg] at hexp_sub
    have h1 : (17 / 20 : ℝ) * Real.exp (3 / 20 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hexp_sub (Real.exp_pos (3 / 20 : ℝ)).le
      rwa [inv_mul_cancel₀ (Real.exp_pos (3 / 20 : ℝ)).ne'] at this
    linarith
  have hF_lt : 2 * (3 / 20 : ℝ) * Real.exp (1 + (3 / 20 : ℝ) * 1) < 1 := by
    have hmul : Real.exp (1 + (3 / 20 : ℝ) * 1) = Real.exp 1 * Real.exp (3 / 20 : ℝ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hmul]
    have hexp1 : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hprod : Real.exp 1 * Real.exp (3 / 20 : ℝ) < 2.7183 * (20 / 17) :=
      calc Real.exp 1 * Real.exp (3 / 20 : ℝ)
          < 2.7183 * Real.exp (3 / 20 : ℝ) := mul_lt_mul_of_pos_right hexp1 (Real.exp_pos _)
        _ ≤ 2.7183 * (20 / 17) := mul_le_mul_of_nonneg_left hexp_pos_bound (by norm_num)
    nlinarith
  have hlt_F : 2 * (3 / 20 : ℝ) * Real.exp (1 + (3 / 20 : ℝ) * 1) <
      2 * exampleSigma0 * Real.exp (1 + exampleSigma0 * 1) := by
    rw [exampleSigma0_eq]; exact hF_lt
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with heq | hgt
  · rw [heq] at hlt_F; exact lt_irrefl _ hlt_F
  · have := strictMonoOn_threshold_fn exampleSigma0_pos (by norm_num : (0 : ℝ) < 3 / 20) hgt
    linarith

/-- Upper bound $\sigma_0 < 1/5$, ensuring $0 < \sigma_0 < 9/5 = r$. -/
theorem exampleSigma0_lt : exampleSigma0 < 1 / 5 := by
  have hexp_ge : (6 / 5 : ℝ) ≤ Real.exp (1 / 5 : ℝ) := by
    have h := Real.add_one_le_exp (1 / 5 : ℝ)
    linarith
  have hexp1_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hF_gt : 1 < 2 * (1 / 5 : ℝ) * Real.exp (1 + (1 / 5 : ℝ) * 1) := by
    have hmul : Real.exp (1 + (1 / 5 : ℝ) * 1) = Real.exp 1 * Real.exp (1 / 5 : ℝ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hmul]
    have hprod : (2.7 : ℝ) * (6 / 5) < Real.exp 1 * Real.exp (1 / 5 : ℝ) :=
      mul_lt_mul hexp1_gt hexp_ge (by norm_num) (Real.exp_pos 1).le
    nlinarith
  have hgt_F : 2 * exampleSigma0 * Real.exp (1 + exampleSigma0 * 1) <
      2 * (1 / 5 : ℝ) * Real.exp (1 + (1 / 5 : ℝ) * 1) := by
    rw [exampleSigma0_eq]; exact hF_gt
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq] at hgt_F; exact lt_irrefl _ hgt_F
  · have := strictMonoOn_threshold_fn (by norm_num : (0 : ℝ) < 1 / 5) exampleSigma0_pos hlt
    linarith

/-! ### Characteristic Root $\lambda > 0.34$ and Condition (3) at $\epsilon = 0.33$ -/

/-- Unique positive root $\lambda > 0$ of $\chi_0(z) = 0$ for
$(\delta, H, \rho, \sigma, r) = (1, 2, 6, 3/20, 9/5)$. -/
def exampleLam : ℝ :=
  Classical.choose (existsUnique_pos_root_charZero_of_le_sigma0 (δ := 1) (H := 2) (ρ := 6)
    (σ := 3 / 20) (r := 9 / 5) (σ₀ := exampleSigma0) (by norm_num) (by norm_num)
    exampleSigma0_gt.le exampleSigma0_eq example_ratio_bounds.1 (by norm_num))

/-- Positivity of `exampleLam`. -/
theorem exampleLam_pos : 0 < exampleLam :=
  (Classical.choose_spec (existsUnique_pos_root_charZero_of_le_sigma0 (δ := 1) (H := 2) (ρ := 6)
    (σ := 3 / 20) (r := 9 / 5) (σ₀ := exampleSigma0) (by norm_num) (by norm_num)
    exampleSigma0_gt.le exampleSigma0_eq example_ratio_bounds.1 (by norm_num))).1.1

/-- Characteristic root identity $\chi_0(\lambda) = 0$ for `exampleLam`. -/
theorem exampleLam_root : charZero 1 2 6 (3 / 20) (9 / 5) exampleLam = 0 :=
  (Classical.choose_spec (existsUnique_pos_root_charZero_of_le_sigma0 (δ := 1) (H := 2) (ρ := 6)
    (σ := 3 / 20) (r := 9 / 5) (σ₀ := exampleSigma0) (by norm_num) (by norm_num)
    exampleSigma0_gt.le exampleSigma0_eq example_ratio_bounds.1 (by norm_num))).1.2

/-- Rigorous lower bound $34/100 < \lambda$ for the characteristic root at
$(\delta, H, \rho, \sigma, r) = (1, 2, 6, 3/20, 9/5)$. -/
theorem exampleLam_gt : (34 / 100 : ℝ) < exampleLam := by
  have hexp_sig : Real.exp (-(3 / 20 : ℝ) * (34 / 100 : ℝ)) ≤ 1000 / 1051 := by
    have h1 : (1051 / 1000 : ℝ) ≤ Real.exp (51 / 1000 : ℝ) := by
      have h := Real.add_one_le_exp (51 / 1000 : ℝ)
      linarith
    have h2 : Real.exp (-(3 / 20 : ℝ) * (34 / 100 : ℝ)) = (Real.exp (51 / 1000 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; norm_num
    rw [h2, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) h1
  have hexp_r_ub : Real.exp (612 / 1000 : ℝ) ≤ 18448 / 10000 := by
    have hb := Real.exp_bound' (x := (612 / 1000 : ℝ)) (by norm_num) (by norm_num) (n := 4)
      (by norm_num)
    have hsum : (∑ m ∈ Finset.range 4, (612 / 1000 : ℝ) ^ m / m.factorial) +
        (612 / 1000 : ℝ) ^ 4 * ((4 : ℕ) + 1) / ((4 : ℕ).factorial * (4 : ℕ)) ≤
        18448 / 10000 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    exact hb.trans hsum
  have hexp_r_lb : (10000 / 18448 : ℝ) ≤ Real.exp (-(9 / 5 : ℝ) * (34 / 100 : ℝ)) := by
    have h2 : Real.exp (-(9 / 5 : ℝ) * (34 / 100 : ℝ)) = (Real.exp (612 / 1000 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; norm_num
    rw [h2]
    have hinv := inv_anti₀ (Real.exp_pos (612 / 1000 : ℝ)) hexp_r_ub
    linarith [show (18448 / 10000 : ℝ)⁻¹ = 10000 / 18448 by norm_num]
  have hchi_pos : 0 < charZero 1 2 6 (3 / 20) (9 / 5) (34 / 100 : ℝ) := by
    rw [charZero_def]
    linarith
  have hanti := strictAntiOn_charZero_of_le_sigma0 (δ := 1) (H := 2) (ρ := 6) (σ := 3 / 20)
    (r := 9 / 5) (σ₀ := exampleSigma0) (by norm_num) (by norm_num) exampleSigma0_gt.le
    exampleSigma0_eq example_ratio_bounds.1 (by norm_num)
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with heq | hlt
  · rw [← heq, exampleLam_root] at hchi_pos; exact lt_irrefl _ hchi_pos
  · have := hanti exampleLam_pos.le (by norm_num : (0 : ℝ) ≤ 34 / 100) hlt
    linarith [exampleLam_root, hchi_pos]

/-- Verification of Theorem 1.1 hypothesis `(3)` at Figure 3's value $\epsilon = 0.33$:
$0 < \epsilon < \lambda$ and
$2 e^{-(\lambda + \epsilon)\sigma} - 6 e^{-(\lambda + \epsilon)r} \ge 0$. -/
theorem example_cond3_at_33_100 :
    (33 / 100 : ℝ) ∈ Set.Ioo 0 exampleLam ∧
      0 ≤ (2 : ℝ) * Real.exp (-(exampleLam + 33 / 100) * (3 / 20)) -
        6 * Real.exp (-(exampleLam + 33 / 100) * (9 / 5)) := by
  refine ⟨⟨by norm_num, lt_trans (by norm_num) exampleLam_gt⟩, ?_⟩
  have hdiff_gt : (2211 / 2000 : ℝ) ≤ (9 / 5 - 3 / 20 : ℝ) * (exampleLam + 33 / 100) := by
    linarith [exampleLam_gt]
  have hexp_sum : (3 : ℝ) ≤ ∑ i ∈ Finset.range 6, (2211 / 2000 : ℝ) ^ i / i.factorial := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hexp_ge3 : (3 : ℝ) ≤ Real.exp ((9 / 5 - 3 / 20 : ℝ) * (exampleLam + 33 / 100)) :=
    hexp_sum.trans ((Real.sum_le_exp_of_nonneg (by norm_num) 6).trans
      (Real.exp_le_exp.2 hdiff_gt))
  have hmul := mul_le_mul_of_nonneg_left hexp_ge3
    (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.exp_pos (-(exampleLam + 33 / 100) * (9 / 5)))).le
  have hcombine : 2 * Real.exp (-(exampleLam + 33 / 100) * (9 / 5)) *
      Real.exp ((9 / 5 - 3 / 20 : ℝ) * (exampleLam + 33 / 100)) =
      2 * Real.exp (-(exampleLam + 33 / 100) * (3 / 20)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  linarith

/-! ### Intended-Domain Non-Vacuity and Section 3.3 Parameter Verification -/

/-- Joint intended-domain non-vacuity witness for Theorem 1.1: the numerical
parameter tuple $(\delta, H, \rho, \sigma, r) = (1, 2, 6, 3/20, 9/5)$ from Section 3.3 and
Figures 2–4 satisfies every hypothesis of `exists_monotone_heteroclinic_nicholson`, yielding an
actual monotone heteroclinic solution connecting $0$ and $\ln 2 > 0$. -/
theorem example_nicholson_heteroclinic :
    0 < nicholsonEquilibrium 1 2 6 ∧
      ∃ u : ℝ → ℝ, IsNicholsonHeteroclinicSolution 1 2 6 (3 / 20) (9 / 5) u :=
  exists_monotone_heteroclinic_nicholson (δ := 1) (H := 2) (ρ := 6) (σ := 3 / 20) (r := 9 / 5)
    (σ₀ := exampleSigma0) (lam := exampleLam) (by norm_num) example_ratio_bounds.1
    example_ratio_bounds.2 (by norm_num) (by norm_num) exampleSigma0_eq exampleSigma0_gt.le
    exampleLam_pos exampleLam_root ⟨33 / 100, example_cond3_at_33_100⟩

/-- Verification of Section 3.3's numerical choice $\mu = 6.7093$:
$\mu - \delta - H e^{\sigma \mu} > 0$ holds strictly at
$(\delta, H, \sigma, \mu) = (1, 2, 3/20, 67093/10000)$. -/
theorem example_mu_section3_3 :
    0 < (67093 / 10000 : ℝ) - 1 - 2 * Real.exp ((3 / 20 : ℝ) * (67093 / 10000)) := by
  have hexp_sub : (198721 / 200000 : ℝ) ≤ Real.exp (-(1279 / 200000 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1279 / 200000 : ℝ))
    linarith
  have hexp_rem : Real.exp (1279 / 200000 : ℝ) ≤ 200000 / 198721 := by
    rw [Real.exp_neg] at hexp_sub
    have h1 : (198721 / 200000 : ℝ) * Real.exp (1279 / 200000 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hexp_sub (Real.exp_pos (1279 / 200000 : ℝ)).le
      rwa [inv_mul_cancel₀ (Real.exp_pos (1279 / 200000 : ℝ)).ne'] at this
    linarith
  have hexp_split : Real.exp ((3 / 20 : ℝ) * (67093 / 10000)) =
      Real.exp 1 * Real.exp (1279 / 200000 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hexp1 : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hprod : Real.exp 1 * Real.exp (1279 / 200000 : ℝ) ≤ 2.7183 * (200000 / 198721) :=
    mul_le_mul hexp1.le hexp_rem (Real.exp_pos _).le (by norm_num)
  linarith

/-! ### Genuine-Domain Counterexample for Lemma 3.3 at $\sigma = \sigma_0$ -/

/-- Genuine-domain counterexample for Section 3.2, Lemma 3.3: the
parameters $(\delta, H, \rho, \sigma, r) = (1, 2, 6, \sigma_0, 9/5)$ satisfy all standing
assumptions `(A1)`–`(A2)` and $\sigma \in (0, \sigma_0]$ with
$1 = \sigma_0 H e^{1 + \sigma_0 \delta}$,
yet no $\epsilon > 0$ neighborhood around $\mu_0 = 1/\sigma_0 + \delta$ satisfies
$\mu - \delta - H e^{\sigma_0 \mu} \ge 0$ on $[\mu_0 - \epsilon, \mu_0 + \epsilon]$. -/
theorem lemma3_3_erratum_counterexample :
    (0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 2 ∧ 1 < (6 : ℝ) / (1 + 2) ∧ (6 : ℝ) / (1 + 2) ≤ Real.exp 1 ∧
      exampleSigma0 ∈ Set.Ioc 0 exampleSigma0 ∧ exampleSigma0 < 9 / 5 ∧
      1 = exampleSigma0 * 2 * Real.exp (1 + exampleSigma0 * 1) ∧
      ¬ ∃ ε > 0, ∀ μ ∈ Set.Icc ((1 / exampleSigma0 + 1) - ε) ((1 / exampleSigma0 + 1) + ε),
        0 ≤ μ - 1 - 2 * Real.exp (exampleSigma0 * μ) := by
  have hσ₀' : 1 = exampleSigma0 * 2 * Real.exp (1 + exampleSigma0 * 1) := by
    rw [mul_comm exampleSigma0 2]; exact exampleSigma0_eq.symm
  refine ⟨by norm_num, by norm_num, example_ratio_bounds.1, example_ratio_bounds.2,
    ⟨exampleSigma0_pos, le_rfl⟩, lt_trans exampleSigma0_lt (by norm_num), hσ₀', ?_⟩
  exact not_exists_nhds_mu0_nonneg_at_sigma0 exampleSigma0_pos hσ₀'

end Papers.arxiv_2505_11657
