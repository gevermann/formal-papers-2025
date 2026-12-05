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

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2510_22701.BulkVarianceProxyCrit
import Papers.arxiv_2510_22701.ExpConcentration
import Papers.arxiv_2510_22701.MartingaleDecomp
import Papers.arxiv_2510_22701.MartingaleDiffBounds
import Papers.arxiv_2510_22701.VarianceProxyApprox
import Papers.arxiv_2510_22701.VarianceProxyResampling
import Papers.arxiv_2510_22701.WeibullExpensiveVariance
import Papers.arxiv_2510_22701.WeibullGreedyLaw
import Papers.arxiv_2510_22701.WeibullTailVariance
import Papers.arxiv_2510_22701.WeibullVariance

/-!
# Critical Variance Asymptotics for Weibull Total Matching Cost (d = 2)

Critical $d = 2$ logarithmic variance asymptotics for the bulk cost $W_{n,2}$ (Lemma 4.6) and
the total Weibull$(2)$ matching cost $C_{n,n}^{\mathrm{Wei}}$ on $K_{n,n}$
(Proposition 4.1(ii)), proved under standard Lean axioms (`arXiv:2510.22701v2`).

## Main declarations

* `Papers.arxiv_2510_22701.kappaLog4_log_div_tendsto_zero`,
  `Papers.arxiv_2510_22701.kappaLog4_log_sq_div_tendsto_zero`: logarithmic growth bounds for
  $\kappa_n = \lceil (\log n)^4 \rceil$.
* `Papers.arxiv_2510_22701.tendsto_variance_bulkCost_div_two`: Lemma 4.6 (`\label{LvarL2}`,
  regime $d = 2$), $\mathrm{Var}(W_{n,2}) / \log n \to 1/9$.
* `Papers.arxiv_2510_22701.tendsto_variance_sum_weibullMatchedCost_div_two`,
  `Papers.arxiv_2510_22701.tendsto_variance_totalMatchingCost_weibull_div_two`,
  `Papers.arxiv_2510_22701.eventually_pos_variance_totalMatchingCost_weibull_two`:
  Proposition 4.1(ii) (`\label{LvarC}`(ii)), $\mathrm{Var}(C_{n,n}^{\mathrm{Wei}}) / \log n \to
  1/9$ and eventual strict positivity of $\mathrm{Var}(C_{n,n}^{\mathrm{Wei}})$ for $d = 2$.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`),
Section 4: Proposition 4.1(ii) (`\label{LvarC}`(ii)) and Lemma 4.6
(`\label{LvarL2}`, regime $d = 2$).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Logarithmic Cutoff Growth Estimates -/

private lemma eventually_log_kappaLog4_bounds :
    ∀ᶠ n : ℕ in atTop,
      0 ≤ Real.log (Nat.ceil ((Real.log (n : ℝ)) ^ 4) : ℝ) ∧
        Real.log (Nat.ceil ((Real.log (n : ℝ)) ^ 4) : ℝ) ≤
          Real.log 2 + 4 * Real.log (Real.log (n : ℝ)) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog_top.eventually_ge_atTop 1] with n hlog1
  have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hpow1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 4 := one_le_pow₀ h1
  have hceil_ge1 : (1 : ℝ) ≤ (Nat.ceil ((Real.log (n : ℝ)) ^ 4) : ℝ) :=
    hpow1.trans (Nat.le_ceil _)
  have hceil_le : (Nat.ceil ((Real.log (n : ℝ)) ^ 4) : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ 4 := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 4), hpow1]
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  refine ⟨Real.log_nonneg hceil_ge1, ?_⟩
  refine (Real.log_le_log (by linarith) hceil_le).trans_eq ?_
  rw [Real.log_mul (by norm_num) (pow_pos hlog_pos 4).ne', Real.log_pow]
  norm_num

private lemma tendsto_log_log_rpow_div_log {r : ℝ} :
    Tendsto (fun n : ℕ ↦ (Real.log (Real.log (n : ℝ))) ^ r / Real.log (n : ℝ)) atTop (𝓝 0) :=
  (((isLittleO_log_rpow_rpow_atTop r one_pos).tendsto_div_nhds_zero).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr fun n ↦ by
      simp only [Function.comp_apply, Real.rpow_one]

/-- Logarithmic ratio $\log \lceil (\log n)^4 \rceil / \log n \to 0$ as $n \to \infty$. -/
theorem kappaLog4_log_div_tendsto_zero :
    Tendsto (fun n : ℕ ↦
      Real.log (Nat.ceil ((Real.log (n : ℝ)) ^ 4) : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 0) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_inv : Tendsto (fun n : ℕ ↦ Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have h_ll : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_log_log_rpow_div_log (r := 1)).congr fun n ↦ by rw [Real.rpow_one]
  have h_up : Tendsto (fun n : ℕ ↦
      (Real.log 2 + 4 * Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have h := h_inv.add (h_ll.const_mul 4)
    rw [mul_zero, add_zero] at h
    exact h.congr fun n ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_up ?_ ?_
  · filter_upwards [eventually_log_kappaLog4_bounds, hlog_top.eventually_ge_atTop 1] with
      n ⟨h0, _⟩ h1
    exact div_nonneg h0 (by linarith)
  · filter_upwards [eventually_log_kappaLog4_bounds, hlog_top.eventually_ge_atTop 1] with
      n ⟨_, hle⟩ h1
    exact div_le_div_of_nonneg_right hle (by linarith)

/-- Squared logarithmic ratio $(\log \lceil (\log n)^4 \rceil)^2 / \log n \to 0$ as $n \to \infty$.
-/
theorem kappaLog4_log_sq_div_tendsto_zero :
    Tendsto (fun n : ℕ ↦
      (Real.log (Nat.ceil ((Real.log (n : ℝ)) ^ 4) : ℝ)) ^ 2 / Real.log (n : ℝ))
      atTop (𝓝 0) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_inv : Tendsto (fun n : ℕ ↦ (2 * (Real.log 2) ^ 2) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have h_ll2 :
      Tendsto (fun n : ℕ ↦ (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_log_log_rpow_div_log (r := 2)).congr fun n ↦ by rw [Real.rpow_two]
  have h_up : Tendsto (fun n : ℕ ↦
      (2 * (Real.log 2) ^ 2 + 32 * (Real.log (Real.log (n : ℝ))) ^ 2) / Real.log (n : ℝ))
      atTop (𝓝 0) := by
    have h := h_inv.add (h_ll2.const_mul 32)
    rw [mul_zero, add_zero] at h
    exact h.congr fun n ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_up ?_ ?_
  · filter_upwards [hlog_top.eventually_ge_atTop 1] with n h1
    exact div_nonneg (sq_nonneg _) (by linarith)
  · filter_upwards [eventually_log_kappaLog4_bounds, hlog_top.eventually_ge_atTop 1] with
      n ⟨h0, hle⟩ h1
    have hsq1 : (Real.log (Nat.ceil ((Real.log (n : ℝ)) ^ 4) : ℝ)) ^ 2 ≤
        (Real.log 2 + 4 * Real.log (Real.log (n : ℝ))) ^ 2 := pow_le_pow_left₀ h0 hle 2
    have hsq2 : (Real.log 2 + 4 * Real.log (Real.log (n : ℝ))) ^ 2 ≤
        2 * (Real.log 2) ^ 2 + 32 * (Real.log (Real.log (n : ℝ))) ^ 2 := by
      nlinarith [sq_nonneg (Real.log 2 - 4 * Real.log (Real.log (n : ℝ)))]
    exact div_le_div_of_nonneg_right (hsq1.trans hsq2) (by linarith)

/-! ### Critical Bulk Variance Asymptotic for d = 2 (Lemma 4.6) -/

/-- Lemma 4.6 (`\label{LvarL2}`, regime $d = 2$): for $0 < \alpha < 1/2$ and
$\kappa_n \to \infty$ with $(\log n)^4 \le \kappa_n$ eventually, $\kappa_n / n \to 0$, and
$\log \kappa_n / \log n \to 0$, we have $\mathrm{Var}(W_{n,2}) / \log n \to 1/9$. -/
theorem tendsto_variance_bulkCost_div_two {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2)
    {κ : ℕ → ℕ} (hκ_top : Tendsto (fun n ↦ (κ n : ℝ)) atTop atTop)
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hκ_log_div : Tendsto (fun n ↦ Real.log (κ n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      Var[bulkCost (n := n) 2 α (κ n); expResampleMeasure n] / Real.log (n : ℝ))
      atTop (𝓝 (1 / 9)) := by
  have hd0 : (0 : ℝ) < 2 := two_pos
  have hd1 : (1 : ℝ) < 2 := one_lt_two
  have hsum_proxy := tendsto_sum_integral_varianceProxy_two hα0 hα hκ_top hκ_div hκ_log_div
  obtain ⟨ε, _, hε_tend, hε_ev⟩ :=
    exists_tendsto_zero_abs_integral_indicator_martingaleDiff_sq_sub_le hd1 hα0 hκ_log hκ_div
  obtain ⟨_, _, hΔ2⟩ := integral_martingaleDiff_pow_le hd1 hα0 hα 2
  let headTerm : ℕ → ℝ := fun n ↦
    (∑ k ∈ Finset.Icc 1 (lambdaCutoff α n - 1),
      ∫ ω, (martingaleDiff 2 α (κ n) k ω) ^ 2 ∂expResampleMeasure n) / Real.log (n : ℝ)
  let tailErr : ℕ → ℝ := fun n ↦
    ((∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ∫ ω in (concEvent n (κ n) k)ᶜ, (martingaleDiff 2 α (κ n) k ω) ^ 2
          ∂expResampleMeasure n) +
      (∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ∫ ω in (concEvent n (κ n) k)ᶜ, varianceProxy 2 (κ n) k ω ∂expResampleMeasure n)) /
      Real.log (n : ℝ)
  let proxyTerm : ℕ → ℝ := fun n ↦
    (∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
      ∫ ω, varianceProxy 2 (κ n) k ω ∂expResampleMeasure n) / Real.log (n : ℝ)
  have hbulk_eq_diff : ∀ᶠ n : ℕ in atTop,
      |Var[bulkCost (n := n) 2 α (κ n); expResampleMeasure n] / Real.log (n : ℝ) -
        proxyTerm n| ≤ headTerm n + tailErr n + ε n * proxyTerm n := by
    filter_upwards [eventually_cutoff_bounds_var hα hκ_div, hκ_log, hε_ev] with
      n ⟨hn2, hlam1, _, _, _⟩ hlog hεk
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [variance_bulkCost_eq_sum_martingaleDiff_sq hd0 α (κ n)]
    let I := Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n))
    have hsplit : Finset.Icc 1 (bulkCutoff n (κ n)) = Finset.Icc 1 (lambdaCutoff α n - 1) ∪ I := by
      ext k; simp only [I, Finset.mem_union, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [I, Finset.mem_Icc] at h1 h2; omega), add_div]
    have hterm_diff : ∀ k ∈ I,
        |∫ ω, (martingaleDiff 2 α (κ n) k ω) ^ 2 ∂expResampleMeasure n -
          ∫ ω, varianceProxy 2 (κ n) k ω ∂expResampleMeasure n| ≤
          ε n * ∫ ω, varianceProxy 2 (κ n) k ω ∂expResampleMeasure n +
            ∫ ω in (concEvent n (κ n) k)ᶜ, (martingaleDiff 2 α (κ n) k ω) ^ 2
              ∂expResampleMeasure n +
            ∫ ω in (concEvent n (κ n) k)ᶜ, varianceProxy 2 (κ n) k ω ∂expResampleMeasure n := by
      intro k hk; let A := concEvent n (κ n) k
      have hA : MeasurableSet A := measurableSet_concEvent_var (κ n) k
      have hf := integral_add_compl hA (hΔ2 n (κ n) k hlog
        (le_trans hlam1 (Finset.mem_Icc.mp hk).1) (Finset.mem_Icc.mp hk).2).1
      have hg := integral_add_compl hA (integrable_varianceProxy_all n (κ n) k 2)
      have hAd := hεk k hk; rw [integral_indicator hA, integral_indicator hA] at hAd
      have hfc : 0 ≤ ∫ ω in Aᶜ, (martingaleDiff 2 α (κ n) k ω) ^ 2 ∂expResampleMeasure n :=
        setIntegral_nonneg hA.compl fun _ _ ↦ sq_nonneg _
      have hgc : 0 ≤ ∫ ω in Aᶜ, varianceProxy 2 (κ n) k ω ∂expResampleMeasure n :=
        setIntegral_nonneg hA.compl fun _ _ ↦ by rw [varianceProxy_def]; positivity
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hAd).1], by linarith [(abs_le.mp hAd).2]⟩
    have hbulk_abs : |(∑ k ∈ I, ∫ ω, (martingaleDiff 2 α (κ n) k ω) ^ 2 ∂expResampleMeasure n) /
          Real.log (n : ℝ) - proxyTerm n| ≤ ε n * proxyTerm n + tailErr n := by
      rw [show proxyTerm n = (∑ k ∈ I, ∫ ω, varianceProxy 2 (κ n) k ω ∂expResampleMeasure n) /
          Real.log (n : ℝ) from rfl, ← sub_div, abs_div, abs_of_pos hlog_pos,
        ← Finset.sum_sub_distrib]
      have htri := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_diff)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at htri
      exact (div_le_div_of_nonneg_right htri hlog_pos.le).trans_eq (by dsimp [tailErr]; ring)
    rw [add_sub_assoc]
    exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
        sq_nonneg _) hlog_pos.le)]
      linarith)
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hhead_num : Tendsto (fun n : ℕ ↦
      ∑ k ∈ Finset.Icc 1 (lambdaCutoff α n - 1),
        ∫ ω, (martingaleDiff 2 α (κ n) k ω) ^ 2 ∂expResampleMeasure n) atTop (𝓝 0) :=
    (tendsto_head_martingaleDiff_sq hd1 hα0 hα hκ_log hκ_div).congr fun n ↦ by
      rw [show (1 : ℝ) - 2 / 2 = 0 by norm_num, Real.rpow_zero, div_one]
  have htail_num : Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ∫ ω in (concEvent n (κ n) k)ᶜ, (martingaleDiff 2 α (κ n) k ω) ^ 2
          ∂expResampleMeasure n) +
      (∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ∫ ω in (concEvent n (κ n) k)ᶜ, varianceProxy 2 (κ n) k ω ∂expResampleMeasure n))
      atTop (𝓝 0) :=
    (tendsto_tailErr_zero hd1 hα0 hα hκ_top hκ_log hκ_div).congr fun n ↦ by
      rw [show (1 : ℝ) - 2 / 2 = 0 by norm_num, Real.rpow_zero, div_one]
  have herr_tend :
      Tendsto (fun n : ℕ ↦ headTerm n + tailErr n + ε n * proxyTerm n) atTop (𝓝 0) := by
    have hεp := hε_tend.mul hsum_proxy
    have hht := (hhead_num.div_atTop hlog_top).add (htail_num.div_atTop hlog_top)
    rw [zero_mul] at hεp; rw [add_zero] at hht; simpa only [add_zero] using hht.add hεp
  simpa using ((tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [neg_zero] using herr_tend.neg) herr_tend
    (hbulk_eq_diff.mono fun _ h ↦ (abs_le.mp h).1)
    (hbulk_eq_diff.mono fun _ h ↦ (abs_le.mp h).2)).add hsum_proxy).congr
    fun _ ↦ sub_add_cancel _ _

/-! ### Proposition 4.1(ii): Total Weibull$(2)$ Matching Cost Variance -/

/-- Proposition 4.1(ii) (`\label{LvarC}`(ii)) on `expResampleMeasure n`: for $d = 2$,
$\mathrm{Var}(\sum_{k=1}^n \widetilde{Y}_k) / \log n \to 1/9$. -/
theorem tendsto_variance_sum_weibullMatchedCost_div_two :
    Tendsto (fun n : ℕ ↦
      Var[fun ω ↦ ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost 2 k ω; expResampleMeasure n] /
        Real.log (n : ℝ))
      atTop (𝓝 (1 / 9)) := by
  have hd0 : (0 : ℝ) < 2 := two_pos
  have hd1 : (1 : ℝ) < 2 := one_lt_two
  let α : ℝ := 1 / (4 * (2 + 1))
  obtain ⟨hα0, hα_cheap, hα_half⟩ := alpha_mem_intervals hd1
  let κ : ℕ → ℕ := fun n ↦ Nat.ceil ((Real.log (n : ℝ)) ^ 4)
  have hbulk := tendsto_variance_bulkCost_div_two hα0 hα_half kappaLog4_tendsto_atTop
    (Filter.Eventually.of_forall fun n ↦ Nat.le_ceil _) kappaLog4_div_tendsto_zero
    kappaLog4_log_div_tendsto_zero
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hcheap_tend : Tendsto (fun n : ℕ ↦
      Var[cheapCost (n := n) 2 α; expResampleMeasure n] / Real.log (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_variance_cheapCost_zero hd1 le_rfl hα0 hα_cheap).div_atTop hlog_top
  have hexp_tend : Tendsto (fun n : ℕ ↦
      Var[expensiveCost (n := n) 2 (κ n); expResampleMeasure n] / Real.log (n : ℝ))
      atTop (𝓝 0) :=
    tendsto_variance_expensiveCost_div_log_zero kappaLog4_tendsto_atTop kappaLog4_div_tendsto_zero
      kappaLog4_log_sq_div_tendsto_zero
  have hf_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) :=
    eventually_ge_atTop 2 |>.mono fun n hn2 ↦ Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  refine (variance_add_isLittleO (Ω := ExpResampleSample) (μ := expResampleMeasure)
    (fun n ↦ (memLp_bulkCost_p hd0 α n (κ n) 2 (by simp)).add
      (memLp_cheapCost hd0 α n 2 (by simp)))
    (fun n ↦ memLp_expensiveCost hd0 n (κ n) 2 (by simp))
    (variance_add_isLittleO (Ω := ExpResampleSample) (μ := expResampleMeasure)
      (fun n ↦ memLp_bulkCost_p hd0 α n (κ n) 2 (by simp))
      (fun n ↦ memLp_cheapCost hd0 α n 2 (by simp))
      hbulk hcheap_tend hf_pos)
    hexp_tend hf_pos).congr' ?_
  filter_upwards [eventually_cutoff_bounds_var hα_half kappaLog4_div_tendsto_zero] with
    n ⟨_, hlam1, hlam_b, hbn, _⟩
  congr 2; ext ω
  rw [sum_weibullMatchedCost_eq_cheap_add_bulk_add_expensive 2 α hlam1
    (le_trans (Nat.sub_le _ _) hlam_b) hbn ω]; simp only [Pi.add_apply]; ring

/-- Proposition 4.1(ii) (`\label{LvarC}`(ii)) on `bipartiteCostMeasure (weibullMeasure 2 1) n`:
$\mathrm{Var}(C_{n,n}^{\mathrm{Wei}}) / \log n \to 1/9$ for Weibull$(2)$ edge costs. -/
theorem tendsto_variance_totalMatchingCost_weibull_div_two :
    Tendsto (fun n : ℕ ↦
      Var[totalMatchingCost; bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n] /
        Real.log (n : ℝ))
      atTop (𝓝 (1 / 9)) := by
  refine tendsto_variance_sum_weibullMatchedCost_div_two.congr fun n ↦ ?_
  rw [(identDistrib_totalMatchingCost_weibullMeasure two_pos n).variance_eq]

/-- Eventual strict positivity of $\mathrm{Var}(C_{n,n}^{\mathrm{Wei}})$ for $d = 2$, following
from `tendsto_variance_totalMatchingCost_weibull_div_two`. -/
theorem eventually_pos_variance_totalMatchingCost_weibull_two :
    ∀ᶠ n : ℕ in atTop,
      0 < Var[totalMatchingCost; bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n]
        := by
  filter_upwards [eventually_ge_atTop 2,
    tendsto_variance_totalMatchingCost_weibull_div_two.eventually
      (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 9))] with n hn2 hratio
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact (div_pos_iff_of_pos_right hlog_pos).mp hratio

end Papers.arxiv_2510_22701
