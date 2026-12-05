/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19428.SamplingMixtures
public import Papers.arxiv_2504_19428.SingleFounderUncond

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Single-Founder Feller Diffusion: Sampling Distributions and Past Population

Formalizes finite i.i.d. sample ancestor distributions (both conditioned on $X(t) = x$ and
unconditioned), Gauss hypergeometric and logarithmic sample MRCA closed forms, and the
intermediate-time population size density conditioned on $X(t) = x$ for the single-founder Feller
diffusion in Burden and Griffiths, *The Feller diffusion conditioned on a single ancestral founder*
(`arXiv:2504.19428`), proved under standard Lean axioms in `Papers.«arxiv-2504.19428»`.

## Main declarations

* Finite i.i.d. sample ancestor distributions conditioned on $X(t) = x$:
  `Papers.«arxiv-2504.19428».singleFounderSampleAncestorProb`,
  `Papers.«arxiv-2504.19428».theorem_AnSample`,
  `Papers.«arxiv-2504.19428».singleFounderSampleAncestorProb_nonneg`,
  `Papers.«arxiv-2504.19428».sum_singleFounderSampleAncestorProb`.
* Unconditioned finite i.i.d. sample ancestor and MRCA distributions:
  `Papers.«arxiv-2504.19428».singleFounderUncondSampleAncestorProb`,
  `Papers.«arxiv-2504.19428».summable_singleFounderUncondSampleAncestorProb`,
  `Papers.«arxiv-2504.19428».theorem_uncondSample_series`,
  `Papers.«arxiv-2504.19428».theorem_uncondSample_mrca_cdf`,
  `Papers.«arxiv-2504.19428».theorem_uncondSample_mrca_two`,
  `Papers.«arxiv-2504.19428».singleFounderUncondSampleAncestorProb_mrca_self`,
  `Papers.«arxiv-2504.19428».tendsto_uncondSample_mrca_nhdsLT`,
  `Papers.«arxiv-2504.19428».tendsto_uncondSample_mrca_two_nhdsGT_zero`.
* Intermediate population size density conditioned on $X(t) = x$:
  `Papers.«arxiv-2504.19428».singleFounderPastPopnDensity`,
  `Papers.«arxiv-2504.19428».theorem_pastPopn`,
  `Papers.«arxiv-2504.19428».integral_singleFounderPastPopnDensity_eq_one`.

## Source correspondence

* Section 3.3 (`\label{theorem:AnSample}`):
  `singleFounderSampleAncestorProb`, `theorem_AnSample`,
  `singleFounderSampleAncestorProb_nonneg`, `sum_singleFounderSampleAncestorProb`.
* Section 3.3 (unlabeled theorem, `\label{sampledAncestors}`, `\label{MRCAnEquals2}`):
  `singleFounderUncondSampleAncestorProb`, `theorem_uncondSample_series`,
  `theorem_uncondSample_mrca_cdf`, `theorem_uncondSample_mrca_two`,
  `singleFounderUncondSampleAncestorProb_mrca_self`,
  `tendsto_uncondSample_mrca_nhdsLT`, `tendsto_uncondSample_mrca_two_nhdsGT_zero`.
* Section 3.4 (`\label{theorem:pastPopn}`):
  `singleFounderPastPopnDensity`, `theorem_pastPopn`,
  `integral_singleFounderPastPopnDensity_eq_one`.

-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set TauCeti Topology
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_2504_19428

/-! ### Finite-Sample Ancestor Distributions Conditioned on $X(t) = x$ -/

/-- Probability $\mathbb{P}(A_n(s) = k \mid T_1 = t, X(t) = x)$ that a finite i.i.d. sample of size
$n$ from a single-founder Feller population of size $x$ has $k$ ancestors at time $t - s$. -/
def singleFounderSampleAncestorProb (α t x s : ℝ) (n k : ℕ) : ℝ :=
  ∑' l : ℕ, samplingAncestorProb n l k * singleFounderAncestorProb α t x s l

/-- Definitional unfolding of `singleFounderSampleAncestorProb`. -/
theorem singleFounderSampleAncestorProb_def (α t x s : ℝ) (n k : ℕ) :
    singleFounderSampleAncestorProb α t x s n k =
      ∑' l : ℕ, samplingAncestorProb n l k * singleFounderAncestorProb α t x s l := (rfl)

/-- Kummer confluent hypergeometric closed form for `singleFounderSampleAncestorProb`: for
$\alpha \in \mathbb{R}$, $x \ge 0$, $0 < s \le t$, and $1 \le k \le n$,
$$\mathbb{P}(A_n(s) = k \mid T_1 = t, X(t) = x) =
\frac{n_{[k]}}{n_{(k)} (k - 1)!} (x\,\eta)^{k - 1} e^{-x\,\eta}\,
{}_1F_1(k + 1;\, k + n;\, x\,\eta),$$
where $\eta = \eta(s, t; \alpha)$ (`singleFounderEta α s t`). -/
theorem theorem_AnSample (α : ℝ) {t x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (hst : s ≤ t)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    singleFounderSampleAncestorProb α t x s n k =
      (n.descFactorial k : ℝ) / ((ascPochhammer ℝ k).eval (n : ℝ) * ((k - 1)! : ℝ)) *
        (x * singleFounderEta α s t) ^ (k - 1) * Real.exp (-(x * singleFounderEta α s t)) *
        Real.kummerM (k + 1 : ℝ) (k + n : ℝ) (x * singleFounderEta α s t) := by
  let y : ℝ≥0 := (x * singleFounderEta α s t).toNNReal
  have hy : (y : ℝ) = x * singleFounderEta α s t :=
    Real.coe_toNNReal _ (mul_nonneg hx (singleFounderEta_nonneg α hs hst))
  rw [singleFounderSampleAncestorProb_def, ← hy]
  simp_rw [singleFounderAncestorProb_def, ← hy]
  exact tsum_samplingAncestorProb_shiftedPoisson hk1 hkn (y : ℝ)

/-- Nonnegativity of `singleFounderSampleAncestorProb` for $x \ge 0$ and $0 < s \le t$. -/
theorem singleFounderSampleAncestorProb_nonneg (α : ℝ) {t x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s)
    (hst : s ≤ t) (n k : ℕ) : 0 ≤ singleFounderSampleAncestorProb α t x s n k := by
  rw [singleFounderSampleAncestorProb_def]
  exact tsum_nonneg fun l ↦ mul_nonneg (samplingAncestorProb_nonneg n l k)
    (singleFounderAncestorProb_nonneg α hx hs hst l)

/-- Normalization of `singleFounderSampleAncestorProb`: for $x \ge 0$, $0 < s \le t$, and $n \ge 1$,
the sample ancestor probabilities over $k \in \{1, \ldots, n\}$ sum to $1$. -/
theorem sum_singleFounderSampleAncestorProb (α : ℝ) {t x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s)
    (hst : s ≤ t) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, singleFounderSampleAncestorProb α t x s n k = 1 := by
  simp_rw [singleFounderSampleAncestorProb_def]
  rw [← Summable.tsum_finsetSum fun k hk ↦ ?_]
  · have hsum_l : ∀ l : ℕ,
        ∑ k ∈ Finset.Icc 1 n, samplingAncestorProb n l k * singleFounderAncestorProb α t x s l =
          singleFounderAncestorProb α t x s l := fun l ↦ by
      rw [← Finset.sum_mul]
      cases l with
      | zero => simp
      | succ m =>
        have hsum_eq : ∑ k ∈ Finset.Icc 1 n, samplingAncestorProb n (m + 1) k =
            ∑ k ∈ Finset.Icc 1 (min (m + 1) n), samplingAncestorProb n (m + 1) k := by
          symm
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right _ _))
            fun k hk hnot ↦ ?_
          rw [Finset.mem_Icc] at hk hnot; exact samplingAncestorProb_eq_zero_of_not_mem (by omega)
        rw [hsum_eq, sum_samplingAncestorProb hn (Nat.succ_le_succ (Nat.zero_le m)), one_mul]
    simp_rw [hsum_l]; exact (hasSum_singleFounderAncestorProb α hx hs hst).tsum_eq
  · rw [Finset.mem_Icc] at hk
    simp_rw [singleFounderAncestorProb_def]
    exact (hasSum_samplingAncestorProb_shiftedPoisson hk.1 hk.2
      (x * singleFounderEta α s t)).summable

/-! ### Unconditioned Finite-Sample Ancestor and MRCA Distributions -/

/-- Unconditioned probability $\mathbb{P}(A_n(s) = k \mid T_1 = t)$ that a finite i.i.d. sample of
size $n$ has $k$ ancestors at time $t - s$ in a single-founder Feller diffusion conditioned only
on non-extinction. -/
def singleFounderUncondSampleAncestorProb (α t s : ℝ) (n k : ℕ) : ℝ :=
  ∑' l : ℕ, samplingAncestorProb n l k * singleFounderUncondAncestorProb α t s l

/-- Definitional unfolding of `singleFounderUncondSampleAncestorProb`. -/
theorem singleFounderUncondSampleAncestorProb_def (α t s : ℝ) (n k : ℕ) :
    singleFounderUncondSampleAncestorProb α t s n k =
      ∑' l : ℕ, samplingAncestorProb n l k * singleFounderUncondAncestorProb α t s l := (rfl)

/-- Summability of the geometric mixture defining `singleFounderUncondSampleAncestorProb` for
$0 < s \le t$ and $1 \le k \le n$. -/
theorem summable_singleFounderUncondSampleAncestorProb (α : ℝ) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Summable (fun l : ℕ ↦ samplingAncestorProb n l k * singleFounderUncondAncestorProb α t s l) :=
  by
    have hr0 : 0 < fellerBeta α s / fellerBeta α t :=
      div_pos (fellerBeta_pos α hs) (fellerBeta_pos α (lt_of_lt_of_le hs hst))
    have hr1 : fellerBeta α s / fellerBeta α t ≤ 1 := by
      rcases hst.eq_or_lt with rfl | hlt
      · rw [div_self (fellerBeta_ne_zero α hs)]
      · exact (fellerBeta_div_fellerBeta_lt_one α hs hlt).le
    simp_rw [singleFounderUncondAncestorProb_def]
    exact summable_samplingAncestorProb_geom hr0 hr1 hk1 hkn

/-- Explicit shifted series representation of `singleFounderUncondSampleAncestorProb` over
$l = j + k \ge k$ for $0 < s \le t$ and $1 \le k \le n$. -/
theorem theorem_uncondSample_series (α : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    HasSum
      (fun j : ℕ ↦
        (((j + k).choose k : ℝ) * (n ! : ℝ) / ((ascPochhammer ℝ n).eval ((j + k : ℕ) : ℝ)) *
          ((n - 1).choose (k - 1) : ℝ)) *
          ((fellerBeta α s / fellerBeta α t) *
            (1 - fellerBeta α s / fellerBeta α t) ^ (j + k - 1)))
      (singleFounderUncondSampleAncestorProb α t s n k) := by
  have hsum := (summable_singleFounderUncondSampleAncestorProb α hs hst hk1 hkn).hasSum
  rw [← singleFounderUncondSampleAncestorProb_def, ← hasSum_nat_add_iff' k] at hsum
  have hzero : ∑ l ∈ Finset.range k,
      samplingAncestorProb n l k * singleFounderUncondAncestorProb α t s l = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      rw [samplingAncestorProb_eq_zero_of_not_mem (by rw [Finset.mem_range] at hl; omega), zero_mul]
  rw [hzero, sub_zero] at hsum
  refine hsum.congr_fun fun j ↦ ?_
  rw [samplingAncestorProb_of_mem hk1 (by omega) hkn,
    singleFounderUncondAncestorProb_of_pos α t s (by omega)]

/-- Gauss hypergeometric CDF of the sample MRCA time $T_2^{(n)}$ without conditioning on $X(t)$:
for $0 < s \le t$ and $n \ge 1$,
$$\mathbb{P}(A_n(s) = 1 \mid T_1 = t) = \frac{\beta(s; \alpha)}{\beta(t; \alpha)}\,
{}_2F_1\!\left(2, 1;\, n + 1;\, 1 - \frac{\beta(s; \alpha)}{\beta(t; \alpha)}\right).$$ -/
theorem theorem_uncondSample_mrca_cdf (α : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    {n : ℕ} (hn : 1 ≤ n) :
    singleFounderUncondSampleAncestorProb α t s n 1 =
      (fellerBeta α s / fellerBeta α t) *
        ordinaryHypergeometric (2 : ℝ) (1 : ℝ) ((n + 1 : ℕ) : ℝ)
          (1 - fellerBeta α s / fellerBeta α t) := by
  have hr0 : 0 < fellerBeta α s / fellerBeta α t :=
    div_pos (fellerBeta_pos α hs) (fellerBeta_pos α (lt_of_lt_of_le hs hst))
  have hr1 : fellerBeta α s / fellerBeta α t ≤ 1 := by
    rcases hst.eq_or_lt with rfl | hlt
    · rw [div_self (fellerBeta_ne_zero α hs)]
    · exact (fellerBeta_div_fellerBeta_lt_one α hs hlt).le
  rw [singleFounderUncondSampleAncestorProb_def]
  simp_rw [singleFounderUncondAncestorProb_def]
  exact tsum_samplingAncestorProb_geom_one_ite hn hr0 hr1

/-- Logarithmic closed form for the sample MRCA CDF with sample size $n = 2$: for $0 < s < t$,
$$\mathbb{P}(A_2(s) = 1 \mid T_1 = t) =
\frac{2\beta(s; \alpha)}{\beta(s; \alpha) - \beta(t; \alpha)} +
\frac{2\beta(s; \alpha)\,\beta(t; \alpha)}{(\beta(s; \alpha) - \beta(t; \alpha))^2}
\log\frac{\beta(t; \alpha)}{\beta(s; \alpha)}.$$ -/
theorem theorem_uncondSample_mrca_two (α : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    singleFounderUncondSampleAncestorProb α t s 2 1 =
      2 * fellerBeta α s / (fellerBeta α s - fellerBeta α t) +
        2 * fellerBeta α s * fellerBeta α t / (fellerBeta α s - fellerBeta α t) ^ 2 *
          Real.log (fellerBeta α t / fellerBeta α s) := by
  have hsum := summable_singleFounderUncondSampleAncestorProb α hs hst.le (n := 2) (k := 1)
    le_rfl (by norm_num)
  rw [singleFounderUncondSampleAncestorProb_def, hsum.tsum_eq_zero_add]
  simp only [singleFounderUncondAncestorProb_zero, mul_zero, zero_add]
  rw [show (fun l : ℕ ↦ samplingAncestorProb 2 (l + 1) 1 *
        singleFounderUncondAncestorProb α t s (l + 1)) =
      fun l : ℕ ↦ samplingAncestorProb 2 (l + 1) 1 *
        ((fellerBeta α s / fellerBeta α t) * (1 - fellerBeta α s / fellerBeta α t) ^ l) by
    ext l
    rw [singleFounderUncondAncestorProb_of_pos α t s (Nat.succ_le_succ (Nat.zero_le l)),
      Nat.succ_sub_one]]
  exact samplingAncestorProb_geom_two_ratio (fellerBeta_pos α hs)
    (strictMonoOn_fellerBeta α hs (lt_trans hs hst) hst)

/-- Endpoint value of the sample MRCA CDF at $s = t$: for $t > 0$ and $n \ge 1$,
$\mathbb{P}(A_n(t) = 1 \mid T_1 = t) = 1$. -/
theorem singleFounderUncondSampleAncestorProb_mrca_self (α : ℝ) {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) : singleFounderUncondSampleAncestorProb α t t n 1 = 1 := by
  rw [theorem_uncondSample_mrca_cdf α ht le_rfl hn, div_self (fellerBeta_ne_zero α ht)]; simp

/-- Right-endpoint limit of the sample MRCA CDF: for any $\alpha \in \mathbb{R}$, $t > 0$, and
$n \ge 1$, $\lim_{s \to t^-} \mathbb{P}(A_n(s) = 1 \mid T_1 = t) = 1$. -/
theorem tendsto_uncondSample_mrca_nhdsLT (α : ℝ) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun s ↦ singleFounderUncondSampleAncestorProb α t s n 1) (𝓝[<] t) (𝓝 1) := by
  have hr_tend : Tendsto (fun s ↦ fellerBeta α s / fellerBeta α t) (𝓝[<] t) (𝓝 1) := by
    have h := (((continuousOn_fellerBeta α).continuousAt (isOpen_Ioi.mem_nhds ht)).tendsto.div_const
      (fellerBeta α t)).mono_left (nhdsWithin_le_nhds (s := Set.Iio t))
    rwa [div_self (fellerBeta_ne_zero α ht)] at h
  have hF_cont : ContinuousAt
      (ordinaryHypergeometric (2 : ℝ) (1 : ℝ) ((n + 1 : ℕ) : ℝ) : ℝ → ℝ) 0 :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (2 : ℝ) (1 : ℝ) ((n + 1 : ℕ) : ℝ) 0
      (by simp [Metric.mem_ball])).continuousAt
  have h1r : Tendsto (fun s ↦ 1 - fellerBeta α s / fellerBeta α t) (𝓝[<] t) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_tend
  have hprod : Tendsto (fun s ↦ (fellerBeta α s / fellerBeta α t) *
      ordinaryHypergeometric (2 : ℝ) (1 : ℝ) ((n + 1 : ℕ) : ℝ)
        (1 - fellerBeta α s / fellerBeta α t)) (𝓝[<] t) (𝓝 1) := by
    simpa using hr_tend.mul (hF_cont.tendsto.comp h1r)
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  exact (theorem_uncondSample_mrca_cdf α hs.1 hs.2.le hn).symm

/-- Left-endpoint limit of the $n = 2$ sample MRCA CDF: for any $\alpha \in \mathbb{R}$ and
$t > 0$, $\lim_{s \to 0^+} \mathbb{P}(A_2(s) = 1 \mid T_1 = t) = 0$. -/
theorem tendsto_uncondSample_mrca_two_nhdsGT_zero (α : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s ↦ singleFounderUncondSampleAncestorProb α t s 2 1) (𝓝[>] 0) (𝓝 0) := by
  have hβt := fellerBeta_pos α ht
  have hr_tend : Tendsto (fun s ↦ fellerBeta α s / fellerBeta α t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_fellerBeta_nhdsGT_zero α).mono_right nhdsWithin_le_nhds).div_const
      (fellerBeta α t)
  have hsub_tend : Tendsto (fun s ↦ fellerBeta α s / fellerBeta α t - 1) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa using hr_tend.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hterm1 : Tendsto (fun s ↦ 2 * (fellerBeta α s / fellerBeta α t) /
      (fellerBeta α s / fellerBeta α t - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Pi.div_def] using (hr_tend.const_mul 2).div hsub_tend (by norm_num : (-1 : ℝ) ≠ 0)
  have hmul_log : Tendsto (fun s ↦ (fellerBeta α s / fellerBeta α t) *
      Real.log (fellerBeta α s / fellerBeta α t)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_mul_log.tendsto 0).comp hr_tend
  have hterm2 : Tendsto (fun s ↦ -(2 / (fellerBeta α s / fellerBeta α t - 1) ^ 2 *
      ((fellerBeta α s / fellerBeta α t) * Real.log (fellerBeta α s / fellerBeta α t))))
      (𝓝[>] 0) (𝓝 0) := by
    have hden : Tendsto (fun s ↦ (fellerBeta α s / fellerBeta α t - 1) ^ 2) (𝓝[>] 0) (𝓝 1) := by
      simpa using hsub_tend.pow 2
    simpa using (((tendsto_const_nhds (x := (2 : ℝ))).div hden one_ne_zero).mul hmul_log).neg
  have hsum : Tendsto (fun s ↦ 2 * (fellerBeta α s / fellerBeta α t) /
      (fellerBeta α s / fellerBeta α t - 1) +
      -(2 / (fellerBeta α s / fellerBeta α t - 1) ^ 2 *
        ((fellerBeta α s / fellerBeta α t) * Real.log (fellerBeta α s / fellerBeta α t))))
      (𝓝[>] 0) (𝓝 0) := by simpa using hterm1.add hterm2
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  rw [theorem_uncondSample_mrca_two α hs.1 hs.2]
  have hβs := fellerBeta_pos α hs.1
  have hsub_ne : fellerBeta α s - fellerBeta α t ≠ 0 :=
    sub_ne_zero.mpr (strictMonoOn_fellerBeta α hs.1 ht hs.2).ne
  have hr_sub_ne : fellerBeta α s / fellerBeta α t - 1 ≠ 0 :=
    sub_ne_zero.mpr (fellerBeta_div_fellerBeta_lt_one α hs.1 hs.2).ne
  rw [show Real.log (fellerBeta α t / fellerBeta α s) =
      -Real.log (fellerBeta α s / fellerBeta α t) by rw [← Real.log_inv, inv_div]]
  field_simp [hβs.ne', hβt.ne', hsub_ne, hr_sub_ne]

/-! ### Intermediate Population Size Density Conditioned on $X(t) = x$ -/

/-- Density of the intermediate population size $X(t - s)$ at time $t - s$ ($0 < s < t$) for a
single-founder Feller diffusion conditioned on $X(t) = x > 0$, supported on $z > 0$. -/
def singleFounderPastPopnDensity (α t x s z : ℝ) : ℝ :=
  if 0 < z then
    (fellerMu |α| (t - s) / fellerBeta |α| (t - s)) *
      (fellerBeta |α| t / fellerMu |α| t) *
      Real.exp (-z / fellerBeta |α| (t - s)) *
      Real.exp (x / fellerBeta |α| t) *
      fellerRegularDensity |α| z x s
  else 0

/-- Definitional unfolding of `singleFounderPastPopnDensity`. -/
theorem singleFounderPastPopnDensity_def (α t x s z : ℝ) :
    singleFounderPastPopnDensity α t x s z =
      if 0 < z then
        (fellerMu |α| (t - s) / fellerBeta |α| (t - s)) *
          (fellerBeta |α| t / fellerMu |α| t) *
          Real.exp (-z / fellerBeta |α| (t - s)) *
          Real.exp (x / fellerBeta |α| t) *
          fellerRegularDensity |α| z x s
      else 0 := (rfl)

@[simp, grind =]
theorem singleFounderPastPopnDensity_of_pos (α t x s : ℝ) {z : ℝ} (hz : 0 < z) :
    singleFounderPastPopnDensity α t x s z =
      (fellerMu |α| (t - s) / fellerBeta |α| (t - s)) *
        (fellerBeta |α| t / fellerMu |α| t) *
        Real.exp (-z / fellerBeta |α| (t - s)) *
        Real.exp (x / fellerBeta |α| t) *
        fellerRegularDensity |α| z x s := by simp [singleFounderPastPopnDensity_def, hz]

/-- `singleFounderPastPopnDensity` vanishes on $z \le 0$. -/
theorem singleFounderPastPopnDensity_of_nonpos (α t x s : ℝ) {z : ℝ} (hz : z ≤ 0) :
    singleFounderPastPopnDensity α t x s z = 0 := by
  simp [singleFounderPastPopnDensity_def, not_lt.mpr hz]

/-- Nonnegativity of `singleFounderPastPopnDensity` for $0 < s < t$. -/
theorem singleFounderPastPopnDensity_nonneg (α : ℝ) {t s : ℝ} (x z : ℝ) (hs : 0 < s)
    (hst : s < t) : 0 ≤ singleFounderPastPopnDensity α t x s z := by
  rw [singleFounderPastPopnDensity_def]; split_ifs with hz
  · have hts : 0 < t - s := sub_pos.mpr hst
    have h1 := fellerMu_pos |α| hts; have h2 := fellerBeta_pos |α| hts
    have h3 := fellerBeta_pos |α| (lt_trans hs hst); have h4 := fellerMu_pos |α| (lt_trans hs hst)
    have h5 := fellerRegularDensity_nonneg |α| hz.le x hs; positivity
  · exact le_rfl

/-- Small-initial-population limit for the intermediate population size density conditioned on a
single founder and $X(t) = x > 0$: for $\alpha \in \mathbb{R}$, $x > 0$, $0 < s < t$, and $z > 0$,
$$\lim_{x_0 \to 0^+} \frac{f(x_0, z; t - s)\,f(z, x; s)}{f(x_0, x; t)} =
f_{X(t - s) \mid T_1 = t, X(t) = x}(z).$$ -/
theorem theorem_pastPopn (α : ℝ) {x s t z : ℝ} (hx : 0 < x) (hs : 0 < s) (hst : s < t)
    (hz : 0 < z) :
    Tendsto
      (fun x₀ ↦ fellerRegularDensity α x₀ z (t - s) * fellerRegularDensity α z x s /
        fellerRegularDensity α x₀ x t)
      (𝓝[>] 0) (𝓝 (singleFounderPastPopnDensity α t x s z)) := by
  rw [singleFounderPastPopnDensity_of_pos α t x s hz]
  exact tendsto_pastPopnDensity α hs hst hz hx

private lemma lintegral_pastPopn_term (α : ℝ) {x s t : ℝ} (hx : 0 < x) (hs : 0 < s) (hst : s < t)
    (k : ℕ) :
    ∫⁻ z in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (((fellerBeta |α| t / fellerMu |α| t) * Real.exp (x / fellerBeta |α| t)) *
          ((fellerMu |α| (t - s) / fellerBeta |α| (t - s) *
            Real.exp (-z / fellerBeta |α| (t - s))) * fellerTerm |α| k z x s)) =
      ENNReal.ofReal (singleFounderAncestorProb α t x s k) := by
  have ht : 0 < t := lt_trans hs hst
  have hts : 0 < t - s := sub_pos.mpr hst
  have hμts := fellerMu_pos |α| hts; have hβts := fellerBeta_pos |α| hts
  have hμt := fellerMu_pos |α| ht; have hβt := fellerBeta_pos |α| ht
  set c : ℝ := (fellerBeta |α| t / fellerMu |α| t) * Real.exp (x / fellerBeta |α| t)
  have hc : 0 < c := by positivity
  cases k with
  | zero => simp [fellerTerm_zero_index, singleFounderAncestorProb_zero]
  | succ m =>
    have hk : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hbase : IntegrableOn (fun z : ℝ ↦
        (c * (fellerMu |α| (t - s) / fellerBeta |α| (t - s)) *
          (fellerMu |α| s ^ (m + 1) / ((m + 1)! : ℝ)) *
          (x ^ m * Real.exp (-x / fellerBeta |α| s) /
            (fellerBeta |α| s ^ (m + 1) * (m ! : ℝ)))) *
          (z ^ (m + 1) * Real.exp (-(fellerU |α| t s * z)))) (Set.Ioi 0) :=
      (integrableOn_pow_mul_exp_neg_Ioi (m + 1) (fellerU_pos |α| hs hst)).const_mul _
    have heqOn : Set.EqOn
        (fun z : ℝ ↦
          (c * (fellerMu |α| (t - s) / fellerBeta |α| (t - s)) *
            (fellerMu |α| s ^ (m + 1) / ((m + 1)! : ℝ)) *
            (x ^ m * Real.exp (-x / fellerBeta |α| s) /
              (fellerBeta |α| s ^ (m + 1) * (m ! : ℝ)))) *
            (z ^ (m + 1) * Real.exp (-(fellerU |α| t s * z))))
        (fun z : ℝ ↦ c * ((fellerMu |α| (t - s) / fellerBeta |α| (t - s) *
          Real.exp (-z / fellerBeta |α| (t - s))) * fellerTerm |α| (m + 1) z x s)) (Set.Ioi 0) :=
      fun z _ ↦ by
        dsimp only; rw [fellerTerm_apply |α| hk z hx.le s, Nat.add_sub_cancel]
        have hexp : Real.exp (-z / fellerBeta |α| (t - s)) * Real.exp (-z * fellerMu |α| s) =
            Real.exp (-(fellerU |α| t s * z)) := by
          rw [← Real.exp_add, fellerU_def]; congr 1; field_simp [hβts.ne']; ring
        rw [← hexp, mul_pow]; ring
    rw [← ofReal_integral_eq_lintegral_ofReal (hbase.congr_fun heqOn measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun z hz ↦
        mul_nonneg hc.le (mul_nonneg (by positivity)
          (fellerTerm_nonneg |α| (m + 1) (Set.mem_Ioi.mp hz).le x hs)))),
      integral_const_mul, integral_exp_mul_fellerTerm |α| hs hst hx hk,
      singleFounderAncestorProb_of_pos α t x s hk]
    congr 1
    have hexp : Real.exp (x / fellerBeta |α| t) * Real.exp (-x / fellerBeta |α| s) =
        Real.exp (-(x * singleFounderEta α s t)) := by
      rw [← Real.exp_add, singleFounderEta_def]; congr 1; ring
    dsimp only [c]
    rw [show x / fellerBeta |α| s - x / fellerBeta |α| t = x * singleFounderEta α s t by
        rw [singleFounderEta_def]; ring]
    calc
      fellerBeta |α| t / fellerMu |α| t * Real.exp (x / fellerBeta |α| t) *
          (fellerMu |α| t / fellerBeta |α| t *
            ((x * singleFounderEta α s t) ^ (m + 1 - 1) / ((m + 1 - 1)! : ℝ)) *
            Real.exp (-x / fellerBeta |α| s))
        = (fellerBeta |α| t / fellerMu |α| t * (fellerMu |α| t / fellerBeta |α| t)) *
            ((x * singleFounderEta α s t) ^ (m + 1 - 1) / ((m + 1 - 1)! : ℝ)) *
            (Real.exp (x / fellerBeta |α| t) * Real.exp (-x / fellerBeta |α| s)) := by ring
      _ = _ := by rw [hexp]; field_simp [hμt.ne', hβt.ne']

/-- Normalization of `singleFounderPastPopnDensity`: for any $\alpha \in \mathbb{R}$, $x > 0$, and
$0 < s < t$, $\int_0^\infty f_{X(t - s) \mid T_1 = t, X(t) = x}(z)\,dz = 1$. -/
theorem integral_singleFounderPastPopnDensity_eq_one (α : ℝ) {x s t : ℝ} (hx : 0 < x)
    (hs : 0 < s) (hst : s < t) :
    ∫ z in Set.Ioi (0 : ℝ), singleFounderPastPopnDensity α t x s z = 1 := by
  have ht : 0 < t := lt_trans hs hst
  have hts : 0 < t - s := sub_pos.mpr hst
  have hμts := fellerMu_pos |α| hts; have hβts := fellerBeta_pos |α| hts
  have hμt := fellerMu_pos |α| ht; have hβt := fellerBeta_pos |α| ht
  let c : ℝ := (fellerBeta |α| t / fellerMu |α| t) * Real.exp (x / fellerBeta |α| t)
  have hc : 0 < c := by positivity
  have hm_term : ∀ k : ℕ, Measurable (fun z : ℝ ↦ fellerTerm |α| k z x s) := fun k ↦ by
    by_cases hk : 0 < k
    · rw [show (fun z : ℝ ↦ fellerTerm |α| k z x s) = fun z ↦
          (z * fellerMu |α| s) ^ k / (k ! : ℝ) * Real.exp (-z * fellerMu |α| s) *
            (x ^ (k - 1) * Real.exp (-x / fellerBeta |α| s) /
              (fellerBeta |α| s ^ k * ((k - 1)! : ℝ))) by
        ext z; rw [fellerTerm_def]; simp [hk, hx.le]]
      exact (((measurable_id.mul measurable_const).pow_const k).div_const _ |>.mul
        (Real.measurable_exp.comp (measurable_id.neg.mul measurable_const))).mul measurable_const
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [show (fun z : ℝ ↦ fellerTerm |α| 0 z x s) = fun _ ↦ 0 by
        ext z; exact fellerTerm_zero_index |α| z x s]
      exact measurable_const
  have hlint : ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (singleFounderPastPopnDensity α t x s z) =
      1 := by
    have hpt : ∀ z ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (singleFounderPastPopnDensity α t x s z) =
          ∑' k : ℕ, ENNReal.ofReal (c * ((fellerMu |α| (t - s) / fellerBeta |α| (t - s) *
            Real.exp (-z / fellerBeta |α| (t - s))) * fellerTerm |α| k z x s)) := by
      intro z hz
      rw [singleFounderPastPopnDensity_of_pos α t x s (Set.mem_Ioi.mp hz), fellerRegularDensity_def,
        show fellerMu |α| (t - s) / fellerBeta |α| (t - s) * (fellerBeta |α| t / fellerMu |α| t) *
            Real.exp (-z / fellerBeta |α| (t - s)) * Real.exp (x / fellerBeta |α| t) *
            ∑' k : ℕ, fellerTerm |α| k z x s =
          ∑' k : ℕ, c * ((fellerMu |α| (t - s) / fellerBeta |α| (t - s) *
            Real.exp (-z / fellerBeta |α| (t - s))) * fellerTerm |α| k z x s) by
          rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by dsimp only [c]; ring]
      exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hc.le (mul_nonneg (by positivity)
        (fellerTerm_nonneg |α| k (Set.mem_Ioi.mp hz).le x hs)))
        (((summable_fellerTerm |α| (Set.mem_Ioi.mp hz).le x hs).mul_left _).mul_left _)
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
      lintegral_tsum (f := fun k z ↦ ENNReal.ofReal (c * ((fellerMu |α| (t - s) /
        fellerBeta |α| (t - s) * Real.exp (-z / fellerBeta |α| (t - s))) *
          fellerTerm |α| k z x s))) fun k ↦ (ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((measurable_const.mul
          (Real.measurable_exp.comp (measurable_id.neg.div_const _))).mul
            (hm_term k)))).aemeasurable]
    have hterm : ∀ k : ℕ,
        ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (c * ((fellerMu |α| (t - s) /
          fellerBeta |α| (t - s) * Real.exp (-z / fellerBeta |α| (t - s))) *
            fellerTerm |α| k z x s)) = ENNReal.ofReal (singleFounderAncestorProb α t x s k) :=
      fun k ↦ lintegral_pastPopn_term α hx hs hst k
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ singleFounderAncestorProb_nonneg α hx.le hs hst.le k)
        (hasSum_singleFounderAncestorProb α hx.le hs hst.le).summable,
      (hasSum_singleFounderAncestorProb α hx.le hs hst.le).tsum_eq, ENNReal.ofReal_one]
  have hm_past : Measurable (singleFounderPastPopnDensity α t x s) := by
    have hEq : singleFounderPastPopnDensity α t x s =
        (Set.Ioi (0 : ℝ)).indicator fun z ↦
          (fellerMu |α| (t - s) / fellerBeta |α| (t - s)) * (fellerBeta |α| t / fellerMu |α| t) *
            Real.exp (-z / fellerBeta |α| (t - s)) * Real.exp (x / fellerBeta |α| t) *
            fellerRegularDensity |α| z x s := by
      ext z
      by_cases hz : 0 < z
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hz),
          singleFounderPastPopnDensity_of_pos α t x s hz]
      · rw [Set.indicator_of_notMem (show z ∉ Set.Ioi (0 : ℝ) from hz),
          singleFounderPastPopnDensity_of_nonpos α t x s (not_lt.mp hz)]
    rw [hEq]
    exact ((((measurable_const.mul (Real.measurable_exp.comp
      (measurable_id.neg.div_const _))).mul measurable_const).mul
        ((measurable_fellerRegularDensity_joint |α| s).comp
          (measurable_id.prodMk measurable_const)))).indicator measurableSet_Ioi
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun z ↦ singleFounderPastPopnDensity_nonneg α x z hs hst)
    hm_past.aestronglyMeasurable, hlint, ENNReal.toReal_one]

end Papers.arxiv_2504_19428

end
