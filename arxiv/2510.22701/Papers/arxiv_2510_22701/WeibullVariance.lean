module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2510_22701.Defs
public import TauCeti.Probability.Distributions.Weibull.Basic

import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2510_22701.BulkVarianceProxy
import Papers.arxiv_2510_22701.EfronSteinResampling
import Papers.arxiv_2510_22701.ExpConcentration
import Papers.arxiv_2510_22701.ExpTailBounds
import Papers.arxiv_2510_22701.IncompleteBeta
import Papers.arxiv_2510_22701.MartingaleDecomp
import Papers.arxiv_2510_22701.MartingaleDiffBounds
import Papers.arxiv_2510_22701.VarianceProxyApprox
import Papers.arxiv_2510_22701.VarianceProxyResampling
import Papers.arxiv_2510_22701.WeibullGreedyLaw
import Papers.arxiv_2510_22701.WeibullTailVariance

/-!
# Variance Bounds and Exact Asymptotics for Weibull Total Matching Cost

Section 4 variance bounds and asymptotics for $W_{n,2}$ and $C_{n,n}^{\mathrm{Wei}}$ on
$K_{n,n}$, proved under standard Lean axioms (`arXiv:2510.22701v2`).

## Main declarations

* `Papers.arxiv_2510_22701.variance_bulkCost_le_of_lt_two`,
  `Papers.arxiv_2510_22701.variance_bulkCost_le_of_eq_two`,
  `Papers.arxiv_2510_22701.variance_bulkCost_le_of_gt_two`: Lemma 4.2.
* `Papers.arxiv_2510_22701.tendsto_variance_bulkCost_zero`: Remark on line 795.
* `Papers.arxiv_2510_22701.tendsto_variance_bulkCost_div`: Lemma 4.6 (`\label{LvarL2}`, $d > 2$;
  see `Papers.arxiv_2510_22701.WeibullCritVariance` for $d = 2$).
* `Papers.arxiv_2510_22701.variance_sum_weibullMatchedCost_le`,
  `Papers.arxiv_2510_22701.variance_totalMatchingCost_weibull_le`: three-regime
  $O((\log n)^{8(1 - 1/d)})$ variance upper bound for $1 < d \le 2$ (from Lemmas 4.2–4.3 and the
  global expensive-edge variance bound; sharp Proposition 4.1(i)–(ii) limits live in
  `WeibullNonGaussian` and `WeibullCritVariance`).
* `Papers.arxiv_2510_22701.tendsto_variance_sum_weibullMatchedCost_div`,
  `Papers.arxiv_2510_22701.tendsto_variance_totalMatchingCost_weibull_div`,
  `Papers.arxiv_2510_22701.eventually_pos_variance_totalMatchingCost_weibull`:
  Proposition 4.1(iii) (`\label{LvarC}`, $d > 2$).

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`),
Section 4: Proposition 4.1(iii), Lemma 4.2,
Remark on line 795, and Lemma 4.6.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Finite Sum Estimates and Lemma 4.2 -/

private lemma sum_Icc_tail_rpow_eq {n κ : ℕ} (p : ℝ) :
    ∑ k ∈ Finset.Icc 1 (bulkCutoff n κ), ((n - k + 1 : ℕ) : ℝ) ^ p =
      ∑ j ∈ Finset.Icc (κ + 1) n, (j : ℝ) ^ p := by
  rw [bulkCutoff_def]
  rcases lt_or_ge (n - κ) 1 with hlt | _
  · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.Icc_eq_empty_of_lt (by omega : n < κ + 1),
      Finset.sum_empty, Finset.sum_empty]
  · refine Finset.sum_bij (fun k _ ↦ n - k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega)
      (fun j hj ↦ ⟨n - j + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega),
        by rw [Finset.mem_Icc] at hj; omega⟩) fun _ _ ↦ rfl

private lemma rpow_sub_one_le_mvt {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≤ 1) {j : ℕ} (hj : 1 ≤ j) :
    ((j + 1 : ℕ) : ℝ) ^ (q - 1) ≤
      -(1 / q) * (j : ℝ) ^ q - (-(1 / q) * ((j + 1 : ℕ) : ℝ) ^ q) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ q) _
    (by exact_mod_cast Nat.lt_succ_self j : (j : ℝ) < ((j + 1 : ℕ) : ℝ))
    (fun x hx ↦ (Real.continuousAt_rpow_const x q
      (Or.inl (lt_of_lt_of_le hj_pos hx.1).ne')).continuousWithinAt)
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans hj_pos hx.1).ne'))
  rw [show ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 by push_cast; ring, div_one] at hslope
  calc ((j + 1 : ℕ) : ℝ) ^ (q - 1) ≤ c ^ (q - 1) :=
        Real.rpow_le_rpow_of_nonpos (lt_trans hj_pos hc.1) hc.2.le (sub_nonpos.mpr hq1)
    _ = (1 / q) * (q * c ^ (q - 1)) := by field_simp
    _ = -(1 / q) * (j : ℝ) ^ q - (-(1 / q) * ((j + 1 : ℕ) : ℝ) ^ q) := by rw [hslope]; ring

private lemma sum_Icc_succ_le_sub {a b : ℕ} (hab : a ≤ b) (f g : ℕ → ℝ)
    (hterm : ∀ j : ℕ, a ≤ j → j < b → f (j + 1) ≤ g j - g (j + 1)) :
    ∑ j ∈ Finset.Icc (a + 1) b, f j ≤ g a - g b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    linarith [ih fun j hj1 hj2 ↦ hterm j hj1 (by omega), hterm b hab (Nat.lt_succ_self b)]

private lemma sum_Icc_rpow_neg_le_of_lt_two {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2)
    {n κ : ℕ} (hκ : 1 ≤ κ) :
    ∑ k ∈ Finset.Icc 1 (bulkCutoff n κ), ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) ≤
      1 / (2 / d - 1) * (κ : ℝ) ^ (1 - 2 / d) := by
  have hd0 : 0 < d := by linarith
  let q : ℝ := 1 - 2 / d
  have hq_neg : q < 0 := by dsimp [q]; linarith [(one_lt_div hd0).mpr hd2]
  rw [sum_Icc_tail_rpow_eq]
  rcases lt_or_ge n (κ + 1) with hn | hn
  · rw [Finset.Icc_eq_empty_of_lt hn, Finset.sum_empty]
    exact mul_nonneg (div_nonneg zero_le_one (by dsimp [q] at hq_neg; linarith))
      (Real.rpow_nonneg (Nat.cast_nonneg κ) _)
  · have hle := sum_Icc_succ_le_sub (by omega : κ ≤ n)
      (fun j ↦ (j : ℝ) ^ (-(2 : ℝ) / d)) (fun j ↦ -(1 / q) * (j : ℝ) ^ q) fun j hj _ ↦ by
        rw [show -(2 : ℝ) / d = q - 1 by dsimp [q]; ring]
        exact rpow_sub_one_le_mvt hq_neg.ne (by linarith) (le_trans hκ hj)
    refine hle.trans ((sub_le_self _ (mul_nonneg (neg_nonneg.mpr
      (div_nonpos_of_nonneg_of_nonpos zero_le_one hq_neg.le))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _))).trans_eq (by
      rw [show -(1 / q) = 1 / (2 / d - 1) by dsimp [q]; rw [one_div, one_div, ← inv_neg, neg_sub]]))

private lemma sum_Icc_inv_le_log {n κ : ℕ} (hn : 1 ≤ n) (hκ : 1 ≤ κ) :
    ∑ k ∈ Finset.Icc 1 (bulkCutoff n κ), ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 2) ≤
      Real.log (n : ℝ) := by
  rw [sum_Icc_tail_rpow_eq]
  rcases lt_or_ge n (κ + 1) with hn_lt | _
  · rw [Finset.Icc_eq_empty_of_lt hn_lt, Finset.sum_empty]
    exact Real.log_nonneg (Nat.one_le_cast.mpr hn)
  · have hle := sum_Icc_succ_le_sub (by omega : κ ≤ n)
      (fun j ↦ (j : ℝ) ^ (-(2 : ℝ) / 2)) (fun j ↦ -Real.log (j : ℝ)) fun j hj _ ↦ by
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (le_trans hκ hj)
        have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hj_pos hj1_pos)
        rw [Real.log_div hj_pos.ne' hj1_pos.ne'] at hlog
        have hinv : ((j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 2) = 1 - (j : ℝ) / ((j + 1 : ℕ) : ℝ) := by
          rw [show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]; push_cast; field_simp; ring
        linarith
    linarith [Real.log_nonneg (Nat.one_le_cast.mpr hκ)]

private lemma sum_Icc_rpow_neg_le_of_gt_two {d : ℝ} (hd : 2 < d) (n κ : ℕ) :
    ∑ k ∈ Finset.Icc 1 (bulkCutoff n κ), ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) ≤
      1 / (1 - 2 / d) * (n : ℝ) ^ (1 - 2 / d) := by
  have hd0 : 0 < d := by linarith
  let q : ℝ := 1 - 2 / d
  have hq_pos : 0 < q := by dsimp [q]; linarith [(div_lt_one hd0).mpr hd]
  have hq_lt1 : q < 1 := by dsimp [q]; linarith [div_pos two_pos hd0]
  rw [sum_Icc_tail_rpow_eq]
  rcases Nat.eq_zero_or_pos n with rfl | _
  · rw [Finset.Icc_eq_empty_of_lt (Nat.zero_lt_succ κ), Finset.sum_empty, Nat.cast_zero,
      Real.zero_rpow hq_pos.ne', mul_zero]
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (Nat.le_add_left 1 κ))
      fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _).trans ?_
    exact (sum_Icc_succ_le_sub (Nat.zero_le n)
      (fun j ↦ (j : ℝ) ^ (-(2 : ℝ) / d)) (fun j ↦ -(1 / q) * (j : ℝ) ^ q) fun j _ _ ↦ by
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · simp only [Nat.cast_one, Nat.cast_zero, Real.one_rpow, Real.zero_rpow hq_pos.ne',
            mul_zero, sub_neg_eq_add, zero_add, mul_one]
          exact (one_le_div hq_pos).mpr hq_lt1.le
        · rw [show -(2 : ℝ) / d = q - 1 by dsimp [q]; ring]
          exact rpow_sub_one_le_mvt hq_pos.ne' hq_lt1.le hj_pos).trans_eq
      (by dsimp [q]; rw [Nat.cast_zero, Real.zero_rpow hq_pos.ne']; ring)

private lemma variance_bulkCost_le_of_sum_bound {d α C₀ B : ℝ} (hd : 0 < d) (hC₀ : 0 < C₀)
    {n κ : ℕ} (hκ_log : (Real.log (n : ℝ)) ^ 4 ≤ (κ : ℝ))
    (hdiff : ∀ (n κ k : ℕ), (Real.log (n : ℝ)) ^ 4 ≤ (κ : ℝ) → 1 ≤ k → k ≤ bulkCutoff n κ →
      Integrable (fun ω ↦ (bulkCost d α κ ω - bulkCostResampled d α κ k ω) ^ 2)
        (expResampleMeasure n) ∧
        ∫ ω, (bulkCost d α κ ω - bulkCostResampled d α κ k ω) ^ 2 ∂expResampleMeasure n ≤
          C₀ * ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d))
    (hsum : ∑ k ∈ Finset.Icc 1 (bulkCutoff n κ), ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) ≤ B) :
    Var[bulkCost (n := n) d α κ; expResampleMeasure n] ≤ (1 / 2 : ℝ) * C₀ * B := by
  have hbound := (Finset.sum_le_sum fun k hk ↦ (hdiff n κ k hκ_log (Finset.mem_Icc.mp hk).1
    (Finset.mem_Icc.mp hk).2).2).trans
    ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hsum hC₀.le))
  linarith [variance_bulkCost_le_half_sum_resampled (n := n) hd α κ]

/-- Lemma 4.2 (`\label{LvarF}`, regime $1 < d < 2$): when $\kappa_n \ge 1$ and
$\kappa_n \ge (\log n)^4$, there exists $C > 0$ depending only on $(d, \alpha)$ such that
$\mathrm{Var}(W_{n,2}) \le C \kappa_n^{1 - 2/d}$. -/
theorem variance_bulkCost_le_of_lt_two {d α : ℝ} (hd1 : 1 < d) (hd2 : d < 2)
    (hα0 : 0 < α) (hα : α < 1 / 2) :
    ∃ C > 0, ∀ (n κ : ℕ), 1 ≤ κ → (Real.log (n : ℝ)) ^ 4 ≤ (κ : ℝ) →
      Var[bulkCost (n := n) d α κ; expResampleMeasure n] ≤ C * (κ : ℝ) ^ (1 - 2 / d) := by
  have hd0 : 0 < d := by linarith
  have hβ_pos : 0 < 2 / d - 1 := by linarith [(one_lt_div hd0).mpr hd2]
  obtain ⟨C₀, hC₀_pos, hdiff⟩ := integral_bulkCost_sub_pow_le hd1 hα0 hα 2
  exact ⟨(1 / 2 : ℝ) * C₀ * (1 / (2 / d - 1)), by positivity, fun n κ hκ1 hκ_log ↦
    (variance_bulkCost_le_of_sum_bound hd0 hC₀_pos hκ_log hdiff
      (sum_Icc_rpow_neg_le_of_lt_two hd1 hd2 hκ1)).trans_eq (by ring)⟩

/-- Lemma 4.2 (`\label{LvarF}`, regime $d = 2$): when $n \ge 2$, $\kappa_n \ge 1$, and
$\kappa_n \ge (\log n)^4$, there exists $C > 0$ depending only on $\alpha$ such that
$\mathrm{Var}(W_{n,2}) \le C \log n$. -/
theorem variance_bulkCost_le_of_eq_two {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) :
    ∃ C > 0, ∀ (n κ : ℕ), 2 ≤ n → 1 ≤ κ → (Real.log (n : ℝ)) ^ 4 ≤ (κ : ℝ) →
      Var[bulkCost (n := n) 2 α κ; expResampleMeasure n] ≤ C * Real.log (n : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hdiff⟩ := integral_bulkCost_sub_pow_le one_lt_two hα0 hα 2
  exact ⟨(1 / 2 : ℝ) * C₀, by positivity, fun n κ hn2 hκ1 hκ_log ↦
    variance_bulkCost_le_of_sum_bound two_pos hC₀_pos hκ_log hdiff
      (sum_Icc_inv_le_log (by omega) hκ1)⟩

/-- Lemma 4.2 (`\label{LvarF}`, regime $d > 2$): when $\kappa_n \ge (\log n)^4$, there exists
$C > 0$ depending only on $(d, \alpha)$ such that $\mathrm{Var}(W_{n,2}) \le C n^{1 - 2/d}$. -/
theorem variance_bulkCost_le_of_gt_two {d α : ℝ} (hd : 2 < d)
    (hα0 : 0 < α) (hα : α < 1 / 2) :
    ∃ C > 0, ∀ (n κ : ℕ), (Real.log (n : ℝ)) ^ 4 ≤ (κ : ℝ) →
      Var[bulkCost (n := n) d α κ; expResampleMeasure n] ≤ C * (n : ℝ) ^ (1 - 2 / d) := by
  have hd0 : 0 < d := by linarith
  have hθ_pos : 0 < 1 - 2 / d := by linarith [(div_lt_one hd0).mpr hd]
  obtain ⟨C₀, hC₀_pos, hdiff⟩ := integral_bulkCost_sub_pow_le (by linarith : 1 < d) hα0 hα 2
  exact ⟨(1 / 2 : ℝ) * C₀ * (1 / (1 - 2 / d)), by positivity, fun n κ hκ_log ↦
    (variance_bulkCost_le_of_sum_bound hd0 hC₀_pos hκ_log hdiff
      (sum_Icc_rpow_neg_le_of_gt_two hd n κ)).trans_eq (by ring)⟩

/-- Remark on line 795: for $1 < d < 2$, $\kappa_n \to \infty$, and $\kappa_n \ge (\log n)^4$
eventually, the bulk variance $\mathrm{Var}(W_{n,2})$ vanishes as $n \to \infty$. -/
theorem tendsto_variance_bulkCost_zero {d α : ℝ} (hd1 : 1 < d) (hd2 : d < 2)
    (hα0 : 0 < α) (hα : α < 1 / 2) {κ : ℕ → ℕ}
    (hκ_top : Tendsto (fun n ↦ (κ n : ℝ)) atTop atTop)
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ)) :
    Tendsto (fun n : ℕ ↦ Var[bulkCost (n := n) d α (κ n); expResampleMeasure n]) atTop (𝓝 0) := by
  have hexp_pos : 0 < 2 / d - 1 := by linarith [(one_lt_div (by linarith : 0 < d)).mpr hd2]
  obtain ⟨C, _, hvar⟩ := variance_bulkCost_le_of_lt_two hd1 hd2 hα0 hα
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [show -(2 / d - 1) = 1 - 2 / d by ring, mul_zero] using
      ((tendsto_rpow_neg_atTop hexp_pos).comp hκ_top).const_mul C)
    (Filter.Eventually.of_forall fun n ↦ variance_nonneg _ _) ?_
  filter_upwards [hκ_top.eventually_ge_atTop 1, hκ_log] with n hκ1 hlog
  exact hvar n (κ n) (Nat.one_le_cast.mp hκ1) hlog

/-! ### Exact Bulk Variance Asymptotic for $d > 2$ (Lemma 4.6) -/

private lemma lambdaCutoff_div_tendsto_zero {α : ℝ} (hα : α < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (lambdaCutoff α n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2 + α - 1)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < (1 : ℝ) / 2 - α)).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by dsimp [Function.comp_def]; congr 1; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hr.add tendsto_one_div_atTop_nhds_zero_nat)
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [lambdaCutoff_def]
  exact (div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hnR.le).trans_eq
    (by rw [add_div, Real.rpow_sub hnR, Real.rpow_one])

lemma eventually_cutoff_bounds_var {α : ℝ} (hα : α < 1 / 2) {κ : ℕ → ℕ}
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 1 ≤ lambdaCutoff α n ∧ lambdaCutoff α n ≤ bulkCutoff n (κ n) ∧
        bulkCutoff n (κ n) ≤ n ∧ (lambdaCutoff α n : ℝ) / (n : ℝ) < 1 / 4 := by
  filter_upwards [eventually_ge_atTop 4,
    (lambdaCutoff_div_tendsto_zero hα).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hκ_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn4 hlam_q hκ_q
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_lt : (lambdaCutoff α n : ℝ) < 1 / 4 * (n : ℝ) := (div_lt_iff₀ hnR).mp hlam_q
  have hκ_lt : (κ n : ℝ) < 1 / 4 * (n : ℝ) := (div_lt_iff₀ hnR).mp hκ_q
  have hsum_le : lambdaCutoff α n + κ n ≤ n := by
    exact_mod_cast (by push_cast; linarith : ((lambdaCutoff α n + κ n : ℕ) : ℝ) ≤ (n : ℝ))
  refine ⟨by omega, ?_, by rw [bulkCutoff_def]; omega, by simp [bulkCutoff_def], hlam_q⟩
  rw [lambdaCutoff_def]
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hnR _)).ne'

private lemma tendsto_mul_exp_neg_rpow_log {d : ℝ} :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (2 / d) * Real.exp (-(3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ ((8 : ℝ) / 7)))
      atTop (𝓝 0) := by
  have h17_top : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 7)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 2,
    h17_top.eventually_ge_atTop ((4 / 3 : ℝ) * (|2 / d| + 1))] with n hn2 hbd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log _),
    show 1 / (n : ℝ) = Real.exp (-Real.log (n : ℝ)) by
      rw [one_div, Real.exp_neg, Real.exp_log hn_pos], ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h87 : (Real.log (n : ℝ)) ^ ((8 : ℝ) / 7) =
      (Real.log (n : ℝ)) ^ ((1 : ℝ) / 7) * Real.log (n : ℝ) := by
    rw [show ((8 : ℝ) / 7) = (1 : ℝ) / 7 + 1 by norm_num, Real.rpow_add hlog_pos, Real.rpow_one]
  have hmul : (|2 / d| + 1) * Real.log (n : ℝ) ≤
      (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ ((8 : ℝ) / 7) := by
    rw [h87, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (2 / d)) hlog_pos.le]

lemma measurableSet_concEvent_var {n : ℕ} (κ k : ℕ) :
    MeasurableSet (concEvent n κ k) := by
  have hm : ∀ j, Measurable (fun ω : ExpResampleSample n ↦ |expMatchedCost j ω - expMean n j|) :=
    fun j ↦ ((measurable_expMatchedCost j).sub measurable_const).norm
  have hset : concEvent n κ k = {ω | |expMatchedCost k ω - expMean n k| ≤ concRadius n κ k} ∩
      {ω | |expMatchedCost (k - 1) ω - expMean n (k - 1)| ≤ concRadius n κ (k - 1)} := by
    ext ω; simp [concEvent_def]
  exact hset ▸ (measurableSet_Iic.preimage (hm k)).inter (measurableSet_Iic.preimage (hm (k - 1)))

private lemma compl_concEvent_sum_le {n κ : ℕ} (f : ℕ → ExpResampleSample n → ℝ)
    (I : Finset ℕ) (hI : (I.card : ℝ) ≤ (n : ℝ)) {M CA : ℝ}
    (hM_pos : 0 < M) (hCA_pos : 0 < CA) (hlog : (Real.log (n : ℝ)) ^ 4 ≤ (κ : ℝ))
    (hlog_nn : 0 ≤ Real.log (n : ℝ)) (hf_nn : ∀ k ∈ I, ∀ ω, 0 ≤ f k ω)
    (hf_int : ∀ k ∈ I, Integrable (f k) (expResampleMeasure n))
    (hf2_int : ∀ k ∈ I, Integrable (fun ω ↦ (f k ω) ^ 2) (expResampleMeasure n))
    (hM : ∀ k ∈ I, ∫ ω, (f k ω) ^ 2 ∂expResampleMeasure n ≤ M)
    (hAc : ∀ k ∈ I, (expResampleMeasure n).real (concEvent n κ k)ᶜ ≤
      CA * Real.exp (-(3 / 2 : ℝ) * (κ : ℝ) ^ ((2 : ℝ) / 7))) :
    ∑ k ∈ I, ∫ ω in (concEvent n κ k)ᶜ, f k ω ∂expResampleMeasure n ≤
      (n : ℝ) * (Real.sqrt (M * CA) *
        Real.exp (-(3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ ((8 : ℝ) / 7))) := by
  have h87 : (Real.log (n : ℝ)) ^ ((8 : ℝ) / 7) ≤ (κ : ℝ) ^ ((2 : ℝ) / 7) := by
    calc (Real.log (n : ℝ)) ^ ((8 : ℝ) / 7)
        = ((Real.log (n : ℝ)) ^ (4 : ℕ)) ^ ((2 : ℝ) / 7) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_nn]; norm_num
      _ ≤ (κ : ℝ) ^ ((2 : ℝ) / 7) := Real.rpow_le_rpow (by positivity) hlog (by norm_num)
  have hsqrt_eq : Real.sqrt (M * (CA * Real.exp (-(3 / 2 : ℝ) * (κ : ℝ) ^ ((2 : ℝ) / 7)))) =
      Real.sqrt (M * CA) * Real.exp (-(3 / 4 : ℝ) * (κ : ℝ) ^ ((2 : ℝ) / 7)) := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity), ← Real.exp_half]; congr 2; ring
  have hterm : ∀ k ∈ I, ∫ ω in (concEvent n κ k)ᶜ, f k ω ∂expResampleMeasure n ≤
      Real.sqrt (M * CA) * Real.exp (-(3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ ((8 : ℝ) / 7)) := by
    intro k hk
    have h1 : (fun ω ↦ |f k ω| ^ 1) = f k :=
      funext fun ω ↦ by rw [pow_one, abs_of_nonneg (hf_nn k hk ω)]
    have h2 : (fun ω ↦ |f k ω| ^ (2 * 1)) = fun ω ↦ (f k ω) ^ 2 :=
      funext fun ω ↦ by rw [mul_one, sq_abs]
    have hCS := setIntegral_pow_le_sqrt_mul (measurableSet_concEvent_var _ _).compl hM_pos
      (by positivity : 0 < CA * Real.exp (-(3 / 2 : ℝ) * (κ : ℝ) ^ ((2 : ℝ) / 7)))
      (h1.symm ▸ hf_int k hk) (h2.symm ▸ hf2_int k hk) (by rw [h2]; exact hM k hk) (hAc k hk)
    rw [h1] at hCS
    exact hCS.trans (hsqrt_eq.symm ▸
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _))
  exact (by simpa [nsmul_eq_mul] using Finset.sum_le_sum hterm :
    ∑ k ∈ I, ∫ ω in (concEvent n κ k)ᶜ, f k ω ∂expResampleMeasure n ≤
      (I.card : ℝ) * (Real.sqrt (M * CA) *
        Real.exp (-(3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ ((8 : ℝ) / 7)))).trans
    (mul_le_mul_of_nonneg_right hI (by positivity))

lemma tendsto_head_martingaleDiff_sq {d α : ℝ} (hd1 : 1 < d)
    (hα0 : 0 < α) (hα : α < 1 / 2) {κ : ℕ → ℕ}
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.Icc 1 (lambdaCutoff α n - 1),
        ∫ ω, (martingaleDiff d α (κ n) k ω) ^ 2 ∂expResampleMeasure n) / (n : ℝ) ^ (1 - 2 / d))
      atTop (𝓝 0) := by
  have hd0 : 0 < d := by linarith
  obtain ⟨C₂, hC₂_pos, hΔ2⟩ := integral_martingaleDiff_pow_le hd1 hα0 hα 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [mul_zero] using
      (lambdaCutoff_div_tendsto_zero hα).const_mul (C₂ * (2 : ℝ) ^ (2 / d)))
    (Filter.Eventually.of_forall fun n ↦ div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
  filter_upwards [eventually_cutoff_bounds_var hα hκ_div, hκ_log] with
    n ⟨_, _, hlam_bulk, hbn, hlam_q⟩ hlog
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_lt : (lambdaCutoff α n : ℝ) < (n : ℝ) / 4 := by
    have := (div_lt_iff₀ hnR).mp hlam_q; linarith
  have hterm : ∀ k ∈ Finset.Icc 1 (lambdaCutoff α n - 1),
      ∫ ω, (martingaleDiff d α (κ n) k ω) ^ 2 ∂expResampleMeasure n ≤
        C₂ * (2 : ℝ) ^ (2 / d) * (n : ℝ) ^ (-(2 : ℝ) / d) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hkm : k ≤ bulkCutoff n (κ n) := le_trans (by omega) hlam_bulk
    have hnk_ge : (n : ℝ) / 2 ≤ ((n - k + 1 : ℕ) : ℝ) := by
      have : (k : ℝ) ≤ (lambdaCutoff α n : ℝ) := Nat.cast_le.mpr (by omega)
      rw [Nat.cast_add, Nat.cast_sub (le_trans hkm hbn), Nat.cast_one]; linarith
    have hrpow_le : ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) ≤
        (2 : ℝ) ^ (2 / d) * (n : ℝ) ^ (-(2 : ℝ) / d) := by
      calc _ ≤ ((n : ℝ) / 2) ^ (-(2 : ℝ) / d) := Real.rpow_le_rpow_of_nonpos (by positivity)
              hnk_ge (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd0.le)
        _ = (2 : ℝ) ^ (2 / d) * (n : ℝ) ^ (-(2 : ℝ) / d) := by
            rw [div_eq_inv_mul, Real.mul_rpow (by positivity) hnR.le, Real.inv_rpow (by norm_num),
              ← Real.rpow_neg (by norm_num)]; ring_nf
    exact (hΔ2 n (κ n) k hlog hk.1 hkm).2.trans
      ((mul_le_mul_of_nonneg_left hrpow_le hC₂_pos.le).trans_eq (by ring))
  have hsum : ∑ k ∈ Finset.Icc 1 (lambdaCutoff α n - 1),
        ∫ ω, (martingaleDiff d α (κ n) k ω) ^ 2 ∂expResampleMeasure n ≤
      (lambdaCutoff α n : ℝ) * (C₂ * (2 : ℝ) ^ (2 / d) * (n : ℝ) ^ (-(2 : ℝ) / d)) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
  have hrpow_div : (n : ℝ) ^ (-(2 : ℝ) / d) / (n : ℝ) ^ (1 - 2 / d) = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_sub hnR, show -(2 : ℝ) / d - (1 - 2 / d) = -1 by ring, Real.rpow_neg_one]
  refine (div_le_div_of_nonneg_right hsum (Real.rpow_nonneg hnR.le _)).trans_eq ?_
  rw [mul_div_assoc, mul_div_assoc, hrpow_div, ← div_eq_mul_inv]; ring

lemma tendsto_tailErr_zero {d α : ℝ} (hd1 : 1 < d) (hα0 : 0 < α) (hα : α < 1 / 2)
    {κ : ℕ → ℕ} (hκ_top : Tendsto (fun n ↦ (κ n : ℝ)) atTop atTop)
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      ((∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
          ∫ ω in (concEvent n (κ n) k)ᶜ, (martingaleDiff d α (κ n) k ω) ^ 2
            ∂expResampleMeasure n) +
        (∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
          ∫ ω in (concEvent n (κ n) k)ᶜ, varianceProxy d (κ n) k ω ∂expResampleMeasure n)) /
        (n : ℝ) ^ (1 - 2 / d))
      atTop (𝓝 0) := by
  have hd0 : 0 < d := by linarith
  obtain ⟨_, _, hΔ2⟩ := integral_martingaleDiff_pow_le hd1 hα0 hα 2
  obtain ⟨C₄, hC₄_pos, hΔ4⟩ := integral_martingaleDiff_pow_le hd1 hα0 hα 4
  obtain ⟨CV, hCV_pos, hV2⟩ := integral_pow_varianceProxy_le hd1 2
  obtain ⟨CA, hCA_pos, hAc⟩ := measureReal_compl_concEvent_le
  let K_tail : ℝ := Real.sqrt (C₄ * CA) + Real.sqrt (CV * CA)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [mul_zero] using (tendsto_mul_exp_neg_rpow_log (d := d)).const_mul K_tail)
    (Filter.Eventually.of_forall fun n ↦ div_nonneg (add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg (measurableSet_concEvent_var _ _).compl
        fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg (measurableSet_concEvent_var _ _).compl
        fun _ _ ↦ by rw [varianceProxy_def]; positivity))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
  filter_upwards [eventually_cutoff_bounds_var hα hκ_div, hκ_top.eventually_ge_atTop 1,
    hκ_log] with n ⟨hn2, hlam1, _, hbn, _⟩ hκ1_r hlog
  have hκ1 : 1 ≤ κ n := Nat.one_le_cast.mp hκ1_r
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
  let I := Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n))
  have hcard : (I.card : ℝ) ≤ (n : ℝ) := by
    dsimp [I]; rw [Nat.card_Icc]
    exact_mod_cast (by omega : bulkCutoff n (κ n) + 1 - lambdaCutoff α n ≤ n)
  have h4eq : ∀ k, (fun ω : ExpResampleSample n ↦ ((martingaleDiff d α (κ n) k ω) ^ 2) ^ 2) =
      fun ω ↦ (martingaleDiff d α (κ n) k ω) ^ 4 := fun _ ↦ funext fun _ ↦ by ring
  have hrpow1 : ∀ p : ℝ, p ≤ 0 → ∀ k ∈ I, ((n - k + 1 : ℕ) : ℝ) ^ (p / d) ≤ 1 := fun p hp k hk ↦
    Real.rpow_le_one_of_one_le_of_nonpos
      (Nat.one_le_cast.mpr (by have := le_trans (Finset.mem_Icc.mp hk).2 hbn; omega))
      (div_nonpos_of_nonpos_of_nonneg hp hd0.le)
  have hsum1 := compl_concEvent_sum_le (fun k ω ↦ (martingaleDiff d α (κ n) k ω) ^ 2) I hcard
    hC₄_pos hCA_pos hlog hlog_nn (fun _ _ _ ↦ sq_nonneg _)
    (fun k hk ↦ (hΔ2 n (κ n) k hlog (le_trans hlam1 (Finset.mem_Icc.mp hk).1)
      (Finset.mem_Icc.mp hk).2).1)
    (fun k hk ↦ h4eq k ▸ (hΔ4 n (κ n) k hlog (le_trans hlam1 (Finset.mem_Icc.mp hk).1)
      (Finset.mem_Icc.mp hk).2).1)
    (fun k hk ↦ by
      rw [h4eq]; have hkm := Finset.mem_Icc.mp hk
      exact (hΔ4 n (κ n) k hlog (le_trans hlam1 hkm.1) hkm.2).2.trans
        (mul_le_of_le_one_right hC₄_pos.le (hrpow1 (-4) (by norm_num) k hk)))
    (fun k hk ↦ hAc n (κ n) k hκ1 (le_trans hlam1 (Finset.mem_Icc.mp hk).1)
      (Finset.mem_Icc.mp hk).2)
  have hsum2 := compl_concEvent_sum_le (fun k ω ↦ varianceProxy d (κ n) k ω) I hcard
    hCV_pos hCA_pos hlog hlog_nn (fun _ _ ω ↦ by rw [varianceProxy_def]; positivity)
    (fun k _ ↦ integrable_varianceProxy_all n (κ n) k d)
    (fun k hk ↦ (hV2 n (κ n) k hκ1 (le_trans hlam1 (Finset.mem_Icc.mp hk).1)
      (le_trans (Finset.mem_Icc.mp hk).2 hbn)).1)
    (fun k hk ↦ by
      have hkm := Finset.mem_Icc.mp hk
      exact (hV2 n (κ n) k hκ1 (le_trans hlam1 hkm.1) (le_trans hkm.2 hbn)).2.trans
        (mul_le_of_le_one_right hCV_pos.le
          (by simpa [mul_comm] using hrpow1 (-(2 * 2)) (by norm_num) k hk)))
    (fun k hk ↦ hAc n (κ n) k hκ1 (le_trans hlam1 (Finset.mem_Icc.mp hk).1)
      (Finset.mem_Icc.mp hk).2)
  have hdiv_rpow : (n : ℝ) / (n : ℝ) ^ (1 - 2 / d) = (n : ℝ) ^ (2 / d) := by
    rw [div_eq_iff (Real.rpow_pos_of_pos hnR _).ne', ← Real.rpow_add hnR]; simp
  refine (div_le_div_of_nonneg_right (add_le_add hsum1 hsum2) (Real.rpow_nonneg hnR.le _)).trans_eq
    ?_
  dsimp [K_tail]
  rw [← mul_add, ← add_mul, mul_div_right_comm, hdiv_rpow, neg_mul]; ring

/-- Lemma 4.6 (`\label{LvarL2}`, regime $d > 2$): for $d > 2$, $0 < \alpha < 1/2$, and
$\kappa_n \to \infty$ with $(\log n)^4 \le \kappa_n$ eventually and $\kappa_n / n \to 0$,
$n^{-(1 - 2/d)} \mathrm{Var}(W_{n,2}) \to \gamma(d)$. See `WeibullCritVariance` for $d = 2$. -/
theorem tendsto_variance_bulkCost_div {d α : ℝ} (hd : 2 < d)
    (hα0 : 0 < α) (hα : α < 1 / 2) {κ : ℕ → ℕ}
    (hκ_top : Tendsto (fun n ↦ (κ n : ℝ)) atTop atTop)
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      Var[bulkCost (n := n) d α (κ n); expResampleMeasure n] / (n : ℝ) ^ (1 - 2 / d))
      atTop (𝓝 (gammaConst d)) := by
  have hd0 : 0 < d := by linarith
  have hd1 : 1 < d := by linarith
  have hsum_proxy := tendsto_sum_integral_varianceProxy hd hα0 hα hκ_top hκ_div
  obtain ⟨ε, _, hε_tend, hε_ev⟩ :=
    exists_tendsto_zero_abs_integral_indicator_martingaleDiff_sq_sub_le hd1 hα0 hκ_log hκ_div
  obtain ⟨_, _, hΔ2⟩ := integral_martingaleDiff_pow_le hd1 hα0 hα 2
  let headTerm : ℕ → ℝ := fun n ↦
    (∑ k ∈ Finset.Icc 1 (lambdaCutoff α n - 1),
      ∫ ω, (martingaleDiff d α (κ n) k ω) ^ 2 ∂expResampleMeasure n) / (n : ℝ) ^ (1 - 2 / d)
  let tailErr : ℕ → ℝ := fun n ↦
    ((∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ∫ ω in (concEvent n (κ n) k)ᶜ, (martingaleDiff d α (κ n) k ω) ^ 2
          ∂expResampleMeasure n) +
      (∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ∫ ω in (concEvent n (κ n) k)ᶜ, varianceProxy d (κ n) k ω ∂expResampleMeasure n)) /
      (n : ℝ) ^ (1 - 2 / d)
  let proxyTerm : ℕ → ℝ := fun n ↦
    (∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
      ∫ ω, varianceProxy d (κ n) k ω ∂expResampleMeasure n) / (n : ℝ) ^ (1 - 2 / d)
  have hbulk_eq_diff : ∀ᶠ n : ℕ in atTop,
      |Var[bulkCost (n := n) d α (κ n); expResampleMeasure n] / (n : ℝ) ^ (1 - 2 / d) -
        proxyTerm n| ≤ headTerm n + tailErr n + ε n * proxyTerm n := by
    filter_upwards [eventually_cutoff_bounds_var hα hκ_div, hκ_log, hε_ev] with
      n ⟨hn2, hlam1, _, _, _⟩ hlog hεk
    have hnr_pos : 0 < (n : ℝ) ^ (1 - 2 / d) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    rw [variance_bulkCost_eq_sum_martingaleDiff_sq hd0 α (κ n)]
    let I := Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n))
    have hsplit : Finset.Icc 1 (bulkCutoff n (κ n)) = Finset.Icc 1 (lambdaCutoff α n - 1) ∪ I := by
      ext k; simp only [I, Finset.mem_union, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [I, Finset.mem_Icc] at h1 h2; omega), add_div]
    have hterm_diff : ∀ k ∈ I,
        |∫ ω, (martingaleDiff d α (κ n) k ω) ^ 2 ∂expResampleMeasure n -
          ∫ ω, varianceProxy d (κ n) k ω ∂expResampleMeasure n| ≤
          ε n * ∫ ω, varianceProxy d (κ n) k ω ∂expResampleMeasure n +
            ∫ ω in (concEvent n (κ n) k)ᶜ, (martingaleDiff d α (κ n) k ω) ^ 2
              ∂expResampleMeasure n +
            ∫ ω in (concEvent n (κ n) k)ᶜ, varianceProxy d (κ n) k ω ∂expResampleMeasure n := by
      intro k hk; let A := concEvent n (κ n) k
      have hA : MeasurableSet A := measurableSet_concEvent_var (κ n) k
      have hf := integral_add_compl hA (hΔ2 n (κ n) k hlog
        (le_trans hlam1 (Finset.mem_Icc.mp hk).1) (Finset.mem_Icc.mp hk).2).1
      have hg := integral_add_compl hA (integrable_varianceProxy_all n (κ n) k d)
      have hAd := hεk k hk; rw [integral_indicator hA, integral_indicator hA] at hAd
      have hfc : 0 ≤ ∫ ω in Aᶜ, (martingaleDiff d α (κ n) k ω) ^ 2 ∂expResampleMeasure n :=
        setIntegral_nonneg hA.compl fun _ _ ↦ sq_nonneg _
      have hgc : 0 ≤ ∫ ω in Aᶜ, varianceProxy d (κ n) k ω ∂expResampleMeasure n :=
        setIntegral_nonneg hA.compl fun _ _ ↦ by rw [varianceProxy_def]; positivity
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hAd).1], by linarith [(abs_le.mp hAd).2]⟩
    have hbulk_abs : |(∑ k ∈ I, ∫ ω, (martingaleDiff d α (κ n) k ω) ^ 2 ∂expResampleMeasure n) /
          (n : ℝ) ^ (1 - 2 / d) - proxyTerm n| ≤ ε n * proxyTerm n + tailErr n := by
      rw [show proxyTerm n = (∑ k ∈ I, ∫ ω, varianceProxy d (κ n) k ω ∂expResampleMeasure n) /
          (n : ℝ) ^ (1 - 2 / d) from rfl, ← sub_div, abs_div, abs_of_pos hnr_pos,
        ← Finset.sum_sub_distrib]
      have htri := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_diff)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at htri
      exact (div_le_div_of_nonneg_right htri hnr_pos.le).trans_eq (by dsimp [tailErr]; ring)
    rw [add_sub_assoc]
    exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
        sq_nonneg _) hnr_pos.le)]
      linarith)
  have herr_tend :
      Tendsto (fun n : ℕ ↦ headTerm n + tailErr n + ε n * proxyTerm n) atTop (𝓝 0) := by
    have hεp := hε_tend.mul hsum_proxy
    have hht := (tendsto_head_martingaleDiff_sq hd1 hα0 hα hκ_log hκ_div).add
      (tendsto_tailErr_zero hd1 hα0 hα hκ_top hκ_log hκ_div)
    rw [zero_mul] at hεp; rw [add_zero] at hht; simpa only [add_zero] using hht.add hεp
  simpa using ((tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [neg_zero] using herr_tend.neg) herr_tend
    (hbulk_eq_diff.mono fun _ h ↦ (abs_le.mp h).1)
    (hbulk_eq_diff.mono fun _ h ↦ (abs_le.mp h).2)).add hsum_proxy).congr
    fun _ ↦ sub_add_cancel _ _

/-! ### Proposition 4.1: Total Weibull Matching Cost Variance -/

lemma alpha_mem_intervals {d : ℝ} (hd : 1 < d) :
    0 < 1 / (4 * (d + 1)) ∧ 1 / (4 * (d + 1)) < 1 / (2 * (d + 1)) ∧
      1 / (4 * (d + 1)) < 1 / 2 :=
  ⟨by positivity, one_div_lt_one_div_of_lt (by positivity) (by linarith),
    one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩

lemma kappaLog4_tendsto_atTop :
    Tendsto (fun n : ℕ ↦ (Nat.ceil ((Real.log (n : ℝ)) ^ 4) : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ Nat.le_ceil _)
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr fun _ ↦
        Real.rpow_natCast _ 4)

private lemma tendsto_log_rpow_div_rpow {r s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ r / (n : ℝ) ^ s) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

lemma kappaLog4_div_tendsto_zero :
    Tendsto (fun n : ℕ ↦ (Nat.ceil ((Real.log (n : ℝ)) ^ 4) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have h4 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 4 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Real.rpow_natCast, Real.rpow_one] using
      tendsto_log_rpow_div_rpow (r := (4 : ℝ)) (s := (1 : ℝ)) one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [add_zero, one_div] using h4.add tendsto_one_div_atTop_nhds_zero_nat)
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le
    (Nat.cast_nonneg n)).trans_eq (by rw [add_div, one_div])

private lemma eventually_variance_expensiveCost_kappaLog4_le {d : ℝ} (hd : 1 < d) :
    ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      Var[expensiveCost (n := n) d (Nat.ceil ((Real.log (n : ℝ)) ^ 4)); expResampleMeasure n] ≤
        K * (Real.log (n : ℝ)) ^ (8 * (1 - 1 / d)) := by
  have hd0 : 0 < d := by linarith
  obtain ⟨C₃, hC₃_pos, hexp_var⟩ := variance_expensiveCost_le hd
  refine ⟨C₃ * (2 : ℝ) ^ (2 * (1 - 1 / d)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 3, kappaLog4_tendsto_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with
    n hn3 hκ1 hlog1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hrpow_κ : (Nat.ceil ((Real.log (n : ℝ)) ^ 4) : ℝ) ^ (2 * (1 - 1 / d)) ≤
      (2 : ℝ) ^ (2 * (1 - 1 / d)) * (Real.log (n : ℝ)) ^ (8 * (1 - 1 / d)) := by
    have hκ_le : (Nat.ceil ((Real.log (n : ℝ)) ^ 4) : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ 4 := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 4),
        show (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 4 by simpa using pow_le_pow_left₀ zero_le_one hlog1 4]
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hκ_le
      (by linarith [(div_lt_one hd0).mpr hd])).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (Real.log (n : ℝ)) 4,
      ← Real.rpow_mul hlog_pos.le]; congr 2; push_cast; ring
  exact (hexp_var n _ (Nat.one_le_cast.mp hκ1)).trans
    ((mul_le_mul_of_nonneg_left hrpow_κ hC₃_pos.le).trans_eq (by ring))

/-- Three-regime variance upper bound on `expResampleMeasure n` (from Lemmas 4.2–4.3 and the
global expensive-edge variance bound): for $1 < d \le 2$, there exists $C > 0$ depending only on
$d$ such that for all $n \ge 2$,
$\mathrm{Var}(\sum_{k=1}^n \widetilde{Y}_k) \le C (\log n)^{8(1 - 1/d)}$. See
`WeibullNonGaussian` and `WeibullCritVariance` for the sharp limits in Proposition 4.1(i)–(ii). -/
theorem variance_sum_weibullMatchedCost_le {d : ℝ} (hd1 : 1 < d) (hd2 : d ≤ 2) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      Var[fun ω ↦ ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω; expResampleMeasure n] ≤
        C * (Real.log (n : ℝ)) ^ (8 * (1 - 1 / d)) := by
  have hd0 : 0 < d := by linarith
  let α : ℝ := 1 / (4 * (d + 1))
  obtain ⟨hα0, hα_cheap, hα_half⟩ := alpha_mem_intervals hd1
  let κ : ℕ → ℕ := fun n ↦ Nat.ceil ((Real.log (n : ℝ)) ^ 4)
  have hpow_top : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (8 * (1 - 1 / d))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith [(div_lt_one hd0).mpr hd1] :
      0 < 8 * (1 - 1 / d))).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨K₃, hK₃_pos, hexp_ev⟩ := eventually_variance_expensiveCost_kappaLog4_le hd1
  have hbulk_bound : ∃ C₂ > 0, ∀ᶠ n : ℕ in atTop,
      Var[bulkCost (n := n) d α (κ n); expResampleMeasure n] ≤
        C₂ * (Real.log (n : ℝ)) ^ (8 * (1 - 1 / d)) := by
    rcases lt_or_eq_of_le hd2 with hd_lt | rfl
    · have hbz := tendsto_variance_bulkCost_zero hd1 hd_lt hα0 hα_half kappaLog4_tendsto_atTop
        (Filter.Eventually.of_forall fun n ↦ Nat.le_ceil _)
      exact ⟨1, one_pos, (hbz.eventually (gt_mem_nhds one_pos)).and
        (hpow_top.eventually_ge_atTop 1) |>.mono fun n ⟨h1, h2⟩ ↦ by linarith⟩
    · obtain ⟨C₂, hC₂_pos, hbulk_eq2⟩ := variance_bulkCost_le_of_eq_two hα0 hα_half
      refine ⟨C₂, hC₂_pos, ?_⟩
      filter_upwards [eventually_ge_atTop 2, kappaLog4_tendsto_atTop.eventually_ge_atTop 1,
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with
        n hn2 hκ1 hlog1
      exact (hbulk_eq2 n (κ n) hn2 (Nat.one_le_cast.mp hκ1) (Nat.le_ceil _)).trans
        (mul_le_mul_of_nonneg_left ((Real.rpow_one _).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num))) hC₂_pos.le)
  obtain ⟨C₂, hC₂_pos, hbulk_ev⟩ := hbulk_bound
  let K_big : ℝ := (1 + Real.sqrt C₂ + Real.sqrt K₃) ^ 2
  have hev_all : ∀ᶠ n : ℕ in atTop,
      Var[fun ω ↦ ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω; expResampleMeasure n] ≤
        K_big * (Real.log (n : ℝ)) ^ (8 * (1 - 1 / d)) := by
    filter_upwards [eventually_ge_atTop 3,
      eventually_cutoff_bounds_var hα_half kappaLog4_div_tendsto_zero,
      (tendsto_variance_cheapCost_zero hd1 hd2 hα0 hα_cheap).eventually (gt_mem_nhds one_pos),
      hpow_top.eventually_ge_atTop 1, hbulk_ev, hexp_ev] with
      n hn3 ⟨_, hlam1, hlam_b, hbn, _⟩ hch hpow1 hbu hexp
    let L : ℝ := (Real.log (n : ℝ)) ^ (8 * (1 - 1 / d))
    have hL_pos : 0 < L :=
      Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) _
    have hsum_eq : (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω) =
        cheapCost (n := n) d α + bulkCost (n := n) d α (κ n) + expensiveCost (n := n) d (κ n) :=
      funext (sum_weibullMatchedCost_eq_cheap_add_bulk_add_expensive d α hlam1
        (le_trans (Nat.sub_le _ _) hlam_b) hbn)
    have h1 := (Real.sqrt_le_sqrt (by linarith :
      Var[cheapCost (n := n) d α; expResampleMeasure n] ≤ L)).trans_eq (one_mul _).symm
    have hsq_le := pow_le_pow_left₀ (by positivity)
      ((add_le_add (add_le_add h1 ((Real.sqrt_le_sqrt hbu).trans_eq (Real.sqrt_mul hC₂_pos.le _)))
        ((Real.sqrt_le_sqrt hexp).trans_eq (Real.sqrt_mul hK₃_pos.le _))).trans_eq (by ring :
        1 * Real.sqrt L + Real.sqrt C₂ * Real.sqrt L + Real.sqrt K₃ * Real.sqrt L =
          (1 + Real.sqrt C₂ + Real.sqrt K₃) * Real.sqrt L)) 2
    rw [mul_pow, Real.sq_sqrt hL_pos.le] at hsq_le
    rw [hsum_eq]; exact (variance_sum_le_sq_sum_sqrt hd0 α n (κ n)).trans hsq_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
  let ratio : ℕ → ℝ := fun n ↦
    Var[fun ω ↦ ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω; expResampleMeasure n] /
      (Real.log (n : ℝ)) ^ (8 * (1 - 1 / d))
  let C_fin : ℝ := (Finset.Ico 2 (max N 3)).sup' ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ ratio
  refine ⟨max 1 (max K_big C_fin), lt_max_of_lt_left one_pos, fun n hn2 ↦ ?_⟩
  have hL_pos : 0 < (Real.log (n : ℝ)) ^ (8 * (1 - 1 / d)) :=
    Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) _
  by_cases hnN : max N 3 ≤ n
  · exact (hN n (le_trans (le_max_left N 3) hnN)).trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left K_big C_fin) (le_max_right 1 _)) hL_pos.le)
  · have hmul := mul_le_mul_of_nonneg_right
      (Finset.le_sup' ratio (Finset.mem_Ico.mpr ⟨hn2, lt_of_not_ge hnN⟩)) hL_pos.le
    dsimp [ratio] at hmul; rw [div_mul_cancel₀ _ hL_pos.ne'] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right K_big C_fin) (le_max_right 1 _)) hL_pos.le)

/-- Three-regime variance upper bound on `bipartiteCostMeasure (weibullMeasure d 1) n`: for
$1 < d \le 2$, there exists $C > 0$ depending only on $d$ such that for all $n \ge 2$,
$\mathrm{Var}(C_{n,n}^{\mathrm{Wei}}) \le C (\log n)^{8(1 - 1/d)}$. See `WeibullNonGaussian` and
`WeibullCritVariance` for the sharp limits in Proposition 4.1(i)–(ii). -/
theorem variance_totalMatchingCost_weibull_le {d : ℝ} (hd1 : 1 < d) (hd2 : d ≤ 2) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      Var[totalMatchingCost; bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n] ≤
        C * (Real.log (n : ℝ)) ^ (8 * (1 - 1 / d)) := by
  obtain ⟨C, hC_pos, hbound⟩ := variance_sum_weibullMatchedCost_le hd1 hd2
  exact ⟨C, hC_pos, fun n hn2 ↦ by
    rw [(identDistrib_totalMatchingCost_weibullMeasure (by linarith) n).variance_eq]
    exact hbound n hn2⟩

lemma variance_add_isLittleO {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {X Y : ∀ n, Ω n → ℝ}
    {f : ℕ → ℝ} {c : ℝ}
    (hX_mem : ∀ n, MemLp (X n) 2 (μ n)) (hY_mem : ∀ n, MemLp (Y n) 2 (μ n))
    (hX_lim : Tendsto (fun n ↦ Var[X n; μ n] / f n) atTop (𝓝 c))
    (hY_lim : Tendsto (fun n ↦ Var[Y n; μ n] / f n) atTop (𝓝 0))
    (hf_pos : ∀ᶠ n in atTop, 0 < f n) :
    Tendsto (fun n ↦ Var[X n + Y n; μ n] / f n) atTop (𝓝 c) := by
  have hupper : Tendsto (fun n ↦
      2 * Real.sqrt ((Var[X n; μ n] / f n) * (Var[Y n; μ n] / f n)) +
        Var[Y n; μ n] / f n) atTop (𝓝 0) := by
    simpa [mul_zero, Real.sqrt_zero, add_zero] using
      (((hX_lim.mul hY_lim).sqrt).const_mul 2).add hY_lim
  have hdiff : Tendsto (fun n ↦ (Var[X n + Y n; μ n] - Var[X n; μ n]) / f n) atTop (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_)
    filter_upwards [hf_pos] with n hfn
    have h1 : |Var[X n + Y n; μ n] - Var[X n; μ n]| ≤
        2 * Real.sqrt (Var[X n; μ n] * Var[Y n; μ n]) + Var[Y n; μ n] := by
      rw [variance_add (hX_mem n) (hY_mem n),
        show Var[X n; μ n] + 2 * cov[X n, Y n; μ n] + Var[Y n; μ n] - Var[X n; μ n] =
          2 * cov[X n, Y n; μ n] + Var[Y n; μ n] by ring]
      calc |2 * cov[X n, Y n; μ n] + Var[Y n; μ n]|
          ≤ |2 * cov[X n, Y n; μ n]| + |Var[Y n; μ n]| := abs_add_le _ _
        _ = 2 * |cov[X n, Y n; μ n]| + Var[Y n; μ n] := by
            rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg (variance_nonneg _ _)]
        _ ≤ 2 * (Real.sqrt (Var[X n; μ n]) * Real.sqrt (Var[Y n; μ n])) + Var[Y n; μ n] := by
            linarith [abs_covariance_le_sqrt_variance_mul (hX_mem n) (hY_mem n)]
        _ = 2 * Real.sqrt (Var[X n; μ n] * Var[Y n; μ n]) + Var[Y n; μ n] := by
            rw [Real.sqrt_mul (variance_nonneg _ _)]
    change |(Var[X n + Y n; μ n] - Var[X n; μ n]) / f n| ≤ _
    rw [abs_div, abs_of_pos hfn]
    refine (div_le_div_of_nonneg_right h1 hfn.le).trans_eq ?_
    rw [add_div, mul_div_assoc, ← Real.sqrt_sq hfn.le,
      ← Real.sqrt_div (mul_nonneg (variance_nonneg _ _) (variance_nonneg _ _)), Real.sqrt_sq hfn.le]
    congr 2; field_simp
  simpa using (hX_lim.add hdiff).congr fun _ ↦ by ring

/-- Proposition 4.1(iii) on `expResampleMeasure n`: for $d > 2$,
$n^{-(1 - 2/d)} \mathrm{Var}(\sum_{k=1}^n \widetilde{Y}_k) \to \gamma(d)$. -/
theorem tendsto_variance_sum_weibullMatchedCost_div {d : ℝ} (hd : 2 < d) :
    Tendsto (fun n : ℕ ↦
      Var[fun ω ↦ ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω; expResampleMeasure n] /
        (n : ℝ) ^ (1 - 2 / d))
      atTop (𝓝 (gammaConst d)) := by
  have hd0 : 0 < d := by linarith
  have hd1 : 1 < d := by linarith
  let α : ℝ := 1 / (4 * (d + 1))
  obtain ⟨hα0, hα_cheap, hα_half⟩ := alpha_mem_intervals hd1
  let κ : ℕ → ℕ := fun n ↦ Nat.ceil ((Real.log (n : ℝ)) ^ 4)
  have hbulk := tendsto_variance_bulkCost_div hd hα0 hα_half kappaLog4_tendsto_atTop
    (Filter.Eventually.of_forall fun n ↦ Nat.le_ceil _) kappaLog4_div_tendsto_zero
  obtain ⟨K₃, _, hexp_ev⟩ := eventually_variance_expensiveCost_kappaLog4_le hd1
  have hexp_tend : Tendsto (fun n ↦
      Var[expensiveCost (n := n) d (κ n); expResampleMeasure n] / (n : ℝ) ^ (1 - 2 / d))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [mul_zero] using (tendsto_log_rpow_div_rpow (r := 8 * (1 - 1 / d))
        (by linarith [(div_lt_one hd0).mpr hd] : 0 < 1 - 2 / d)).const_mul K₃)
      (Filter.Eventually.of_forall fun n ↦
        div_nonneg (variance_nonneg _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
    filter_upwards [eventually_ge_atTop 1, hexp_ev] with n hn1 hexp
    exact (div_le_div_of_nonneg_right hexp (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans_eq
      (by rw [mul_div_assoc, one_div])
  have hf_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ (1 - 2 / d) :=
    eventually_ge_atTop 1 |>.mono fun n hn1 ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
  refine (variance_add_isLittleO (Ω := ExpResampleSample) (μ := expResampleMeasure)
    (fun n ↦ (memLp_bulkCost_p hd0 α n (κ n) 2 (by simp)).add
      (memLp_cheapCost hd0 α n 2 (by simp)))
    (fun n ↦ memLp_expensiveCost hd0 n (κ n) 2 (by simp))
    (variance_add_isLittleO (Ω := ExpResampleSample) (μ := expResampleMeasure)
      (fun n ↦ memLp_bulkCost_p hd0 α n (κ n) 2 (by simp))
      (fun n ↦ memLp_cheapCost hd0 α n 2 (by simp))
      hbulk (tendsto_variance_cheapCost_div hd1 hα0 hα_cheap) hf_pos)
    hexp_tend hf_pos).congr' ?_
  filter_upwards [eventually_cutoff_bounds_var hα_half kappaLog4_div_tendsto_zero] with
    n ⟨_, hlam1, hlam_b, hbn, _⟩
  congr 2; ext ω
  rw [sum_weibullMatchedCost_eq_cheap_add_bulk_add_expensive d α hlam1
    (le_trans (Nat.sub_le _ _) hlam_b) hbn ω]; simp only [Pi.add_apply]; ring

/-- Proposition 4.1(iii) on `bipartiteCostMeasure (weibullMeasure d 1) n`: for
$d > 2$, $n^{-(1 - 2/d)} \mathrm{Var}(C_{n,n}^{\mathrm{Wei}}) \to \gamma(d)$. -/
theorem tendsto_variance_totalMatchingCost_weibull_div {d : ℝ} (hd : 2 < d) :
    Tendsto (fun n : ℕ ↦
      Var[totalMatchingCost; bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n] /
        (n : ℝ) ^ (1 - 2 / d))
      atTop (𝓝 (gammaConst d)) := by
  refine (tendsto_variance_sum_weibullMatchedCost_div hd).congr fun n ↦ ?_
  rw [(identDistrib_totalMatchingCost_weibullMeasure (by linarith) n).variance_eq]

/-- Eventual strict positivity of $\mathrm{Var}(C_{n,n}^{\mathrm{Wei}})$ for $d > 2$, following
from `tendsto_variance_totalMatchingCost_weibull_div` and `gammaConst_pos`. -/
theorem eventually_pos_variance_totalMatchingCost_weibull {d : ℝ} (hd : 2 < d) :
    ∀ᶠ n : ℕ in atTop,
      0 < Var[totalMatchingCost;
        bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n] := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_variance_totalMatchingCost_weibull_div
    hd).eventually (lt_mem_nhds (gammaConst_pos hd))] with n hn1 hratio
  exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _)).mp hratio

end Papers.arxiv_2510_22701
