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

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2510_22701.Defs
public import Papers.arxiv_2510_22701.WeibullBulkCLT
public import TauCeti.Probability.Distributions.Weibull.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2510_22701.WeibullCritVariance
import Papers.arxiv_2510_22701.WeibullExpensiveVariance
import Papers.arxiv_2510_22701.WeibullGreedyLaw
import Papers.arxiv_2510_22701.WeibullTailVariance
import Papers.arxiv_2510_22701.WeibullTypicalMoments
import Papers.arxiv_2510_22701.WeibullVariance

/-!
# Weibull Law of Large Numbers and Central Limit Theorem

Unconditional formalization of the weak law of large numbers (Theorem 5.1, for
$d > 1$), the central limit theorem (Theorem 5.2, for both $d > 2$ and the
critical dimension $d = 2$), and the critical Weibull$(2)$ Gaussian fluctuation theorem
(Theorem 1.5) for the total Weibull$(d)$ bipartite matching cost
$C_{n,n}^{\mathrm{Wei}}$ on $K_{n,n}$, together with the bulk central limit theorem
(`Papers.arxiv_2510_22701.WeibullBulkCLT`, Theorem 5.3), under standard Lean
axioms (`arXiv:2510.22701v2`).

## Main declarations

* `Papers.arxiv_2510_22701.tendstoInProb_sum_weibullMatchedCost`,
  `tendstoInProb_totalMatchingCost_weibull`: **Theorem 5.1**, convergence in probability
  $C_{n,n}^{\mathrm{Wei}} / n^{1 - 1/d} \stackrel{\mathbb{P}}{\to} \pi / (d \sin(\pi / d))$ for
  $d > 1$.
* `Papers.arxiv_2510_22701.tendstoInDistribution_sum_weibullMatchedCost`,
  `Papers.arxiv_2510_22701.tendstoInDistribution_totalMatchingCost_weibull`,
  `Papers.arxiv_2510_22701.tendstoInDistribution_totalMatchingCost_weibull_gaussianReal`:
  **Theorem 5.2** (`\label{Tclt}`, regime $d > 2$), central limit theorem
  $(C_{n,n}^{\mathrm{Wei}} - \mathbb{E} C_{n,n}^{\mathrm{Wei}}) /
  \sqrt{\mathrm{Var}(C_{n,n}^{\mathrm{Wei}})} \stackrel{d}{\to} \mathcal{N}(0, 1)$ for $d > 2$.
* `Papers.arxiv_2510_22701.tendstoInDistribution_sum_weibullMatchedCost_two`,
  `Papers.arxiv_2510_22701.tendstoInDistribution_totalMatchingCost_weibull_two`,
  `Papers.arxiv_2510_22701.tendstoInDistribution_totalMatchingCost_weibull_gaussianReal_two`:
  **Theorem 5.2** (`\label{Tclt}`, critical regime $d = 2$), central limit theorem
  $(C_{n,n}^{\mathrm{Wei}} - \mathbb{E} C_{n,n}^{\mathrm{Wei}}) /
  \sqrt{\mathrm{Var}(C_{n,n}^{\mathrm{Wei}})} \stackrel{d}{\to} \mathcal{N}(0, 1)$ for $d = 2$.
* `Papers.arxiv_2510_22701.totalMatchingCost_critical_gaussian_fluctuations_weibull`:
  **Theorem 1.5**, logarithmic variance limit
  $\mathrm{Var}(C_{n,n}^{\mathrm{Wei}}) / \log n \to 1/9$ and central limit theorem for
  Weibull$(2)$ edge costs.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`),
Section 1 (Theorem 1.5, lines 444–453) and Section 5:
Theorem 5.1, Theorem 5.2 (`\label{Tclt}`, regimes $d > 2$ and $d = 2$), and
equations `\label{clt1}`, `\label{clt4}`. Theorem 5.3 is
exported via `Papers.arxiv_2510_22701.WeibullBulkCLT`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Auxiliary Chebyshev and Cutoff Helpers -/

private lemma measureReal_abs_sub_integral_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c ≤ |X ω - ∫ ω', X ω' ∂μ|} ≤ Var[X; μ] / c ^ 2 := by
  have hmeas := ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg c))
    (meas_ge_le_variance_div_sq hX hc)
  simpa only [Measure.real] using hmeas

private lemma tendsto_log_rpow_div_rpow {r s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ r / (n : ℝ) ^ s) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

private lemma tendsto_ceil_log4_div_rpow {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ (Nat.ceil ((Real.log (n : ℝ)) ^ 4) : ℝ) / (n : ℝ) ^ s)
      atTop (𝓝 0) := by
  have h4 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 4 / (n : ℝ) ^ s) atTop (𝓝 0) := by
    simpa [Real.rpow_natCast] using tendsto_log_rpow_div_rpow (r := (4 : ℝ)) hs
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ s) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop).congr fun n ↦ by
      rw [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg n), one_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using h4.add h1)
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hnr : 0 ≤ (n : ℝ) ^ s := Real.rpow_nonneg (Nat.cast_nonneg n) _
  exact (div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hnr).trans_eq
    (add_div _ _ _)

private lemma eventually_lambda_bulk_bounds {α : ℝ} (hα : α < 1 / 2) {κ : ℕ → ℕ}
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ lambdaCutoff α n ∧ lambdaCutoff α n ≤ bulkCutoff n (κ n) ∧ bulkCutoff n (κ n) ≤ n := by
  have hlam_div : Tendsto (fun n ↦ (lambdaCutoff α n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hr0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((1 : ℝ) / 2 - α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < (1 : ℝ) / 2 - α)).comp
        tendsto_natCast_atTop_atTop
    have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2 + α - 1)) atTop (𝓝 0) :=
      hr0.congr fun n ↦ by congr 1; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hr.add tendsto_one_div_atTop_nhds_zero_nat)
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [lambdaCutoff_def]
    exact (div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hnR.le).trans_eq
      (by rw [add_div, Real.rpow_sub hnR, Real.rpow_one])
  filter_upwards [eventually_ge_atTop 4,
    hlam_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hκ_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn4 hlam_q hκ_q
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_lt : (lambdaCutoff α n : ℝ) < 1 / 4 * (n : ℝ) := (div_lt_iff₀ hnR).mp hlam_q
  have hκ_lt : (κ n : ℝ) < 1 / 4 * (n : ℝ) := (div_lt_iff₀ hnR).mp hκ_q
  have hsum_le : lambdaCutoff α n + κ n ≤ n := by
    exact_mod_cast (by push_cast; linarith : ((lambdaCutoff α n + κ n : ℕ) : ℝ) ≤ (n : ℝ))
  refine ⟨?_, by rw [bulkCutoff_def]; omega, by simp [bulkCutoff_def]⟩
  rw [lambdaCutoff_def]
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hnR _)).ne'

/-! ### Theorem 5.1: Weibull Law of Large Numbers -/

/-- **Theorem 5.1** (`\label{TC}`, Weibull LLN, resampled process form): for $d > 1$,
$n^{-(1 - 1/d)} \sum_{k=1}^n \widetilde{Y}_k \stackrel{\mathbb{P}}{\to}
\frac{\pi}{d \sin(\pi/d)}$. -/
theorem tendstoInProb_sum_weibullMatchedCost {d : ℝ} (hd : 1 < d) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ (expResampleMeasure n).real {ω | ε ≤
      |(∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω) / (n : ℝ) ^ (1 - 1 / d) -
        Real.pi / (d * Real.sin (Real.pi / d))|}) atTop (𝓝 0) := by
  have hd0 : 0 < d := by linarith
  have h1d : 0 < 1 - 1 / d := by linarith [(div_lt_one hd0).mpr hd]
  let S : (n : ℕ) → ExpResampleSample n → ℝ := fun n ω ↦
    ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω
  have hvar_zero : Tendsto (fun n : ℕ ↦
      Var[S n; expResampleMeasure n] / ((n : ℝ) ^ (1 - 1 / d)) ^ 2) atTop (𝓝 0) := by
    rcases le_or_gt d 2 with hd2 | hd2
    · obtain ⟨C, _, hvar_le⟩ := variance_sum_weibullMatchedCost_le hd hd2
      have hlog_div : Tendsto (fun n : ℕ ↦
          C * ((Real.log (n : ℝ)) ^ (8 * (1 - 1 / d)) / (n : ℝ) ^ (2 * (1 - 1 / d))))
          atTop (𝓝 0) := by
        simpa [mul_zero] using
          (tendsto_log_rpow_div_rpow (r := 8 * (1 - 1 / d))
            (by positivity : 0 < 2 * (1 - 1 / d))).const_mul C
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_div
        (Filter.Eventually.of_forall fun n ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ?_
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have hpow2 : ((n : ℝ) ^ (1 - 1 / d)) ^ 2 = (n : ℝ) ^ (2 * (1 - 1 / d)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg n)]; congr 1; ring
      rw [hpow2]
      exact (div_le_div_of_nonneg_right (hvar_le n hn2)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans_eq (mul_div_assoc _ _ _)
    · have hvar2 := tendsto_variance_sum_weibullMatchedCost_div hd2
      have hmul := hvar2.mul tendsto_one_div_atTop_nhds_zero_nat
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hpow : (n : ℝ) ^ (1 - 2 / d) * (n : ℝ) = ((n : ℝ) ^ (1 - 1 / d)) ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnr.le, ← Real.rpow_add_one hnr.ne']
        congr 1; ring
      dsimp only [S]
      rw [div_mul_div_comm, mul_one, hpow]
  have hmean := tendsto_integral_sum_weibullMatchedCost hd
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hcheb_bound : Tendsto (fun n : ℕ ↦
      Var[S n; expResampleMeasure n] / ((n : ℝ) ^ (1 - 1 / d)) ^ 2 / (ε / 2) ^ 2) atTop (𝓝 0) := by
    simpa [zero_div] using hvar_zero.div_const ((ε / 2) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcheb_bound
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_iff_norm_sub_tendsto_zero.mp hmean).eventually (gt_mem_nhds hε2)] with n hn1 hmean_lt
  have hnr : 0 < (n : ℝ) ^ (1 - 1 / d) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
  have hS_mem : MemLp (S n) 2 (expResampleMeasure n) :=
    memLp_finsetSum _ fun k _ ↦ memLp_weibullMatchedCost hd0 n k 2 (by simp)
  have hsub : {ω | ε ≤ |S n ω / (n : ℝ) ^ (1 - 1 / d) -
        Real.pi / (d * Real.sin (Real.pi / d))|} ⊆
      {ω | (ε / 2) * (n : ℝ) ^ (1 - 1 / d) ≤ |S n ω - ∫ ω', S n ω' ∂expResampleMeasure n|} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    have htri : ε ≤ |S n ω / (n : ℝ) ^ (1 - 1 / d) -
          (∫ ω', S n ω' ∂expResampleMeasure n) / (n : ℝ) ^ (1 - 1 / d)| +
        |(∫ ω', S n ω' ∂expResampleMeasure n) / (n : ℝ) ^ (1 - 1 / d) -
          Real.pi / (d * Real.sin (Real.pi / d))| :=
      hω.trans (abs_sub_le _ _ _)
    rw [Real.norm_eq_abs] at hmean_lt
    have h1 : ε / 2 ≤ |S n ω / (n : ℝ) ^ (1 - 1 / d) -
        (∫ ω', S n ω' ∂expResampleMeasure n) / (n : ℝ) ^ (1 - 1 / d)| := by linarith
    rw [← sub_div, abs_div, abs_of_pos hnr, le_div_iff₀ hnr] at h1
    exact h1
  have hle := (measureReal_mono hsub).trans
    (measureReal_abs_sub_integral_ge_le hS_mem (mul_pos hε2 hnr))
  exact hle.trans_eq (by rw [mul_pow, mul_comm ((ε / 2) ^ 2), ← div_div])

/-- **Theorem 5.1** (`\label{TC}`, Weibull LLN): for $d > 1$,
$C_{n,n}^{\mathrm{Wei}} / n^{1 - 1/d} \stackrel{\mathbb{P}}{\to} \frac{\pi}{d \sin(\pi/d)}$ under
`bipartiteCostMeasure (weibullMeasure d 1) n`. -/
theorem tendstoInProb_totalMatchingCost_weibull {d : ℝ} (hd : 1 < d) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n).real {ω | ε ≤
        |totalMatchingCost ω / (n : ℝ) ^ (1 - 1 / d) -
          Real.pi / (d * Real.sin (Real.pi / d))|}) atTop (𝓝 0) := by
  intro ε hε
  refine (tendstoInProb_sum_weibullMatchedCost hd ε hε).congr fun n ↦ ?_
  let f : ℝ → ℝ := fun x ↦ |x / (n : ℝ) ^ (1 - 1 / d) - Real.pi / (d * Real.sin (Real.pi / d))|
  have hf_meas : Measurable f := ((measurable_id.div_const _).sub measurable_const).norm
  have hid := (identDistrib_totalMatchingCost_weibullMeasure (zero_lt_one.trans hd) n).comp hf_meas
  have heq :
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n)
          {ω | ε ≤ |totalMatchingCost ω / (n : ℝ) ^ (1 - 1 / d) -
            Real.pi / (d * Real.sin (Real.pi / d))|} =
        (expResampleMeasure n)
          {ω | ε ≤ |(∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω) / (n : ℝ) ^ (1 - 1 / d) -
            Real.pi / (d * Real.sin (Real.pi / d))|} := by
    change (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n)
        ((f ∘ totalMatchingCost) ⁻¹' Set.Ici ε) =
      (expResampleMeasure n)
        ((f ∘ fun ω ↦ ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω) ⁻¹' Set.Ici ε)
    rw [← Measure.map_apply₀ hid.aemeasurable_fst measurableSet_Ici.nullMeasurableSet,
      ← Measure.map_apply₀ hid.aemeasurable_snd measurableSet_Ici.nullMeasurableSet,
      hid.map_eq]
  simp only [Measure.real, heq]

/-! ### Theorem 5.2: Weibull Central Limit Theorem -/

/-- **Theorem 5.2** (`\label{Tclt}`, Weibull CLT, resampled process form): for $d > 2$ and any
standard normal random variable `Z` (`HasLaw Z (gaussianReal 0 1) P'`), the standardized sum
$(\sum_{k=1}^n \widetilde{Y}_k - \mathbb{E}[\sum_{k=1}^n \widetilde{Y}_k]) /
\sqrt{\mathrm{Var}(\sum_{k=1}^n \widetilde{Y}_k)}$ converges in distribution to `Z`. -/
theorem tendstoInDistribution_sum_weibullMatchedCost {d : ℝ} (hd : 2 < d)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦
        ((∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω) -
            ∫ ω', (∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω') ∂expResampleMeasure n) /
          Real.sqrt (Var[fun ω' ↦ ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω';
            expResampleMeasure n]))
      atTop Z expResampleMeasure P' := by
  have hd0 : 0 < d := by linarith
  have hd1 : 1 < d := by linarith
  let α : ℝ := 1 / (4 * (d + 1))
  have hα0 : 0 < α := by positivity
  have hα_cheap : α < 1 / (2 * (d + 1)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hα_half : α < 1 / 2 := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  let κ : ℕ → ℕ := fun n ↦ Nat.ceil ((Real.log (n : ℝ)) ^ 4)
  have hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ) :=
    Filter.Eventually.of_forall fun n ↦ Nat.le_ceil _
  have hκ_lil : Tendsto (fun n : ℕ ↦ (κ n : ℝ) / (n : ℝ) ^ ((d - 2) / (2 * (d - 1))))
      atTop (𝓝 0) :=
    tendsto_ceil_log4_div_rpow (div_pos (by linarith) (by linarith))
  have hκ_div : Tendsto (fun n : ℕ ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_ceil_log4_div_rpow one_pos
  let P : (n : ℕ) → Measure (ExpResampleSample n) := expResampleMeasure
  let S : (n : ℕ) → ExpResampleSample n → ℝ := fun n ω ↦
    ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω
  let vTot : ℕ → ℝ := fun n ↦ Var[S n; P n]
  let τ : ℕ → ℝ := fun n ↦ Real.sqrt (vTot n)
  let vBulk : ℕ → ℝ := fun n ↦ Var[bulkCost (n := n) d α (κ n); P n]
  let σ : ℕ → ℝ := fun n ↦ Real.sqrt (vBulk n)
  have hbulk_clt := tendstoInDistribution_bulkCost hd hα0 hα_half hκ_log hκ_lil hZ
  have hvar_ratio : Tendsto (fun n : ℕ ↦ vBulk n / vTot n) atTop (𝓝 1) := by
    refine (tendsto_variance_bulkCost_div_variance_weibull hd hα0 hα_half hκ_log hκ_lil).congr
      fun n ↦ ?_
    dsimp [vBulk, vTot, S, P]
    rw [(identDistrib_totalMatchingCost_weibullMeasure hd0 n).variance_eq]
  have hσ_ratio : Tendsto (fun n : ℕ ↦ σ n / τ n) atTop (𝓝 1) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (vBulk n / vTot n)) atTop (𝓝 (Real.sqrt 1)) :=
      (Real.continuous_sqrt.continuousAt).tendsto.comp hvar_ratio
    rw [Real.sqrt_one] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_div (variance_nonneg _ _) (vTot n)
  have hgam := gammaConst_pos hd
  have hvTot_div := tendsto_variance_sum_weibullMatchedCost_div hd
  have hvTot_ev : ∀ᶠ n : ℕ in atTop,
      0 < vTot n ∧ (gammaConst d / 2) * (n : ℝ) ^ (1 - 2 / d) ≤ vTot n := by
    filter_upwards [eventually_ge_atTop 1,
      hvTot_div.eventually (Ici_mem_nhds (by linarith : gammaConst d / 2 < gammaConst d))] with
      n hn1 hratio
    have hnr : 0 < (n : ℝ) ^ (1 - 2 / d) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
    have hge : (gammaConst d / 2) * (n : ℝ) ^ (1 - 2 / d) ≤ vTot n := (le_div_iff₀ hnr).mp hratio
    exact ⟨lt_of_lt_of_le (by positivity) hge, hge⟩
  have hvBulk_ev : ∀ᶠ n : ℕ in atTop, 0 < vBulk n := by
    filter_upwards [hvTot_ev, hvar_ratio.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))]
      with n ⟨htot, _⟩ hrat
    by_contra! hle
    have h0 : vBulk n ≤ 0 := hle
    have : vBulk n / vTot n ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 htot.le
    linarith
  have hscaled_prod := hbulk_clt.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun n (_ : ExpResampleSample n) ↦ σ n / τ n) (c := (1 : ℝ))
    (g := fun p : ℝ × ℝ ↦ p.1 * p.2) (continuous_fst.mul continuous_snd)
    (fun _ ↦ aemeasurable_const) fun ε hε ↦ by
      refine tendsto_const_nhds.congr'
        ((hσ_ratio.eventually (Metric.ball_mem_nhds 1 hε)).mono fun n hn ↦ ?_)
      have hemp : {ω : ExpResampleSample n | ε ≤ dist (σ n / τ n) 1} = ∅ := by
        ext _; simp [not_le_of_gt hn]
      dsimp only
      rw [hemp, measureReal_empty]
  let X : (n : ℕ) → ExpResampleSample n → ℝ := fun n ω ↦
    (bulkCost (n := n) d α (κ n) ω - ∫ ω', bulkCost (n := n) d α (κ n) ω' ∂P n) / τ n
  have hmeas_bulk : ∀ n, Measurable (bulkCost (n := n) d α (κ n)) := fun n ↦ by
    rw [show bulkCost (n := n) d α (κ n) = fun ω ↦
        ∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)), weibullMatchedCost d k ω
      from funext (bulkCost_def d α (κ n))]
    exact Finset.measurable_sum _ fun k _ ↦ measurable_weibullMatchedCost d k
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦
    ((hmeas_bulk n).sub measurable_const).div_const _
  have hX_clt : TendstoInDistribution X atTop Z P P' := by
    refine ⟨fun n ↦ (hX_meas n).aemeasurable, hZ.aemeasurable, ?_⟩
    have hZ1 : (fun ω' ↦ Z ω' * 1) = Z := funext fun ω' ↦ mul_one (Z ω')
    have hev : ∀ᶠ n : ℕ in atTop,
        (fun ω ↦ ((bulkCost (n := n) d α (κ n) ω -
            ∫ ω', bulkCost (n := n) d α (κ n) ω' ∂P n) / σ n) * (σ n / τ n)) = X n := by
      filter_upwards [hvBulk_ev] with n hbv
      have hσ_pos : 0 < σ n := Real.sqrt_pos.mpr hbv
      ext ω; dsimp [X]; field_simp [hσ_pos.ne']
    rw [hZ1] at hscaled_prod
    exact hscaled_prod.tendsto.congr'
      (hev.mono fun n hn ↦ Subtype.ext (by dsimp only; rw [hn]))
  let Y : (n : ℕ) → ExpResampleSample n → ℝ := fun n ω ↦
    (S n ω - ∫ ω', S n ω' ∂P n) / τ n
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦
    ((Finset.measurable_sum _ fun k _ ↦ measurable_weibullMatchedCost d k).sub
      measurable_const).div_const _
  have hexp_var : Tendsto (fun n : ℕ ↦
      Var[expensiveCost (n := n) d (κ n); P n] / (n : ℝ) ^ (1 - 2 / d)) atTop (𝓝 0) := by
    obtain ⟨C₃, _, hexp_le⟩ := variance_expensiveCost_le hd1
    have h12d : 0 < 1 - 2 / d := by linarith [(div_lt_one hd0).mpr hd]
    have hlog_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hκ_top : Tendsto (fun n : ℕ ↦ (κ n : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ Nat.le_ceil _)
        (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4)).comp hlog_top).congr
          fun _ ↦ Real.rpow_natCast _ 4)
    let K := C₃ * (2 : ℝ) ^ (2 * (1 - 1 / d))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [mul_zero] using
        (tendsto_log_rpow_div_rpow (r := 8 * (1 - 1 / d)) h12d).const_mul K)
      (Filter.Eventually.of_forall fun n ↦
        div_nonneg (variance_nonneg _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
    filter_upwards [eventually_ge_atTop 3, hκ_top.eventually_ge_atTop 1,
      hlog_top.eventually_ge_atTop 1] with n hn3 hκ1 hlog1
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hκ_le : (κ n : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ 4 := by
      have : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 4 := by simpa using pow_le_pow_left₀ zero_le_one hlog1 4
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 4)]
    have hrpow_κ : (κ n : ℝ) ^ (2 * (1 - 1 / d)) ≤
        (2 : ℝ) ^ (2 * (1 - 1 / d)) * (Real.log (n : ℝ)) ^ (8 * (1 - 1 / d)) := by
      refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hκ_le
        (by linarith [(div_lt_one hd0).mpr hd1])).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (Real.log (n : ℝ)) 4,
        ← Real.rpow_mul hlog_pos.le]; congr 2; push_cast; ring
    have hvar := (hexp_le n (κ n) (Nat.one_le_cast.mp hκ1)).trans
      (mul_le_mul_of_nonneg_left hrpow_κ (by positivity))
    exact (div_le_div_of_nonneg_right hvar (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans_eq
      (by dsimp [K]; rw [one_div]; ring)
  have hcheap_var := tendsto_variance_cheapCost_div hd1 hα0 hα_cheap
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hX_clt
    (fun n ↦ (hY_meas n).aemeasurable) fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  let M : ℝ := (2 / gammaConst d) / (ε / 2) ^ 2
  have hupper : Tendsto (fun n : ℕ ↦
      M * (Var[cheapCost (n := n) d α; P n] / (n : ℝ) ^ (1 - 2 / d) +
        Var[expensiveCost (n := n) d (κ n); P n] / (n : ℝ) ^ (1 - 2 / d))) atTop (𝓝 0) := by
    simpa [mul_zero, add_zero] using (hcheap_var.add hexp_var).const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hvTot_ev, eventually_lambda_bulk_bounds hα_half hκ_div,
    eventually_ge_atTop 1] with n ⟨hvTot_pos, hvTot_lb⟩ ⟨hlam1, hlam_b, hbn⟩ hn1
  have hτ_pos : 0 < τ n := Real.sqrt_pos.mpr hvTot_pos
  have hnr : 0 < (n : ℝ) ^ (1 - 2 / d) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
  have h1 := (memLp_cheapCost hd0 α n 2 (by simp)).integrable one_le_two
  have h2 := (memLp_bulkCost_p hd0 α n (κ n) 2 (by simp)).integrable one_le_two
  have h3 := (memLp_expensiveCost hd0 n (κ n) 2 (by simp)).integrable one_le_two
  have hsplit : ∀ ω, S n ω = cheapCost d α ω + bulkCost d α (κ n) ω + expensiveCost d (κ n) ω :=
    sum_weibullMatchedCost_eq_cheap_add_bulk_add_expensive d α hlam1
      (le_trans (Nat.sub_le _ _) hlam_b) hbn
  have hmean_split : ∫ ω', S n ω' ∂P n =
      (∫ ω', cheapCost d α ω' ∂P n) + (∫ ω', bulkCost d α (κ n) ω' ∂P n) +
        (∫ ω', expensiveCost d (κ n) ω' ∂P n) := by
    simp_rw [hsplit]
    dsimp only [P]
    exact (integral_add (h1.add h2) h3).trans (congrArg (· + _) (integral_add h1 h2))
  have hdiff_eq : ∀ ω, dist (Y n ω) (X n ω) =
      |((cheapCost d α ω - ∫ ω', cheapCost d α ω' ∂P n) +
        (expensiveCost d (κ n) ω - ∫ ω', expensiveCost d (κ n) ω' ∂P n)) / τ n| := fun ω ↦ by
    rw [Real.dist_eq]
    dsimp [Y, X]; rw [hsplit ω, hmean_split]; congr 1; ring
  have hsub : {ω | ε ≤ dist (Y n ω) (X n ω)} ⊆
      {ω | (ε / 2) * τ n ≤ |cheapCost d α ω - ∫ ω', cheapCost d α ω' ∂P n|} ∪
        {ω | (ε / 2) * τ n ≤ |expensiveCost d (κ n) ω - ∫ ω', expensiveCost d (κ n) ω' ∂P n|} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    rw [hdiff_eq ω, abs_div, abs_of_pos hτ_pos, le_div_iff₀ hτ_pos] at hω
    by_contra! hboth
    have htri := abs_add_le
      (cheapCost d α ω - ∫ ω', cheapCost d α ω' ∂P n)
      (expensiveCost d (κ n) ω - ∫ ω', expensiveCost d (κ n) ω' ∂P n)
    linarith
  have hcheb1 := measureReal_abs_sub_integral_ge_le (memLp_cheapCost hd0 α n 2 (by simp))
    (mul_pos hε2 hτ_pos)
  have hcheb3 := measureReal_abs_sub_integral_ge_le (memLp_expensiveCost hd0 n (κ n) 2 (by simp))
    (mul_pos hε2 hτ_pos)
  have hden : ((ε / 2) * τ n) ^ 2 = (ε / 2) ^ 2 * vTot n := by
    rw [mul_pow, Real.sq_sqrt hvTot_pos.le]
  have hinv : 1 / ((ε / 2) ^ 2 * vTot n) ≤ M / (n : ℝ) ^ (1 - 2 / d) := by
    have hdiv := one_div_le_one_div_of_le (by positivity) hvTot_lb
    calc 1 / ((ε / 2) ^ 2 * vTot n)
        = (1 / (ε / 2) ^ 2) * (1 / vTot n) := by ring
      _ ≤ (1 / (ε / 2) ^ 2) * (1 / ((gammaConst d / 2) * (n : ℝ) ^ (1 - 2 / d))) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = M / (n : ℝ) ^ (1 - 2 / d) := by dsimp [M]; ring
  rw [hden] at hcheb1 hcheb3
  have hb1 : Var[cheapCost (n := n) d α; P n] / ((ε / 2) ^ 2 * vTot n) ≤
      M * (Var[cheapCost (n := n) d α; P n] / (n : ℝ) ^ (1 - 2 / d)) := by
    rw [div_eq_mul_inv, ← one_div]
    exact (mul_le_mul_of_nonneg_left hinv (variance_nonneg _ _)).trans_eq (by ring)
  have hb3 : Var[expensiveCost (n := n) d (κ n); P n] / ((ε / 2) ^ 2 * vTot n) ≤
      M * (Var[expensiveCost (n := n) d (κ n); P n] / (n : ℝ) ^ (1 - 2 / d)) := by
    rw [div_eq_mul_inv, ← one_div]
    exact (mul_le_mul_of_nonneg_left hinv (variance_nonneg _ _)).trans_eq (by ring)
  calc (P n).real {ω | ε ≤ dist (Y n ω) (X n ω)}
      ≤ (P n).real ({ω | (ε / 2) * τ n ≤ |cheapCost d α ω - ∫ ω', cheapCost d α ω' ∂P n|} ∪
          {ω | (ε / 2) * τ n ≤
            |expensiveCost d (κ n) ω - ∫ ω', expensiveCost d (κ n) ω' ∂P n|}) :=
        measureReal_mono hsub
    _ ≤ (P n).real {ω | (ε / 2) * τ n ≤ |cheapCost d α ω - ∫ ω', cheapCost d α ω' ∂P n|} +
          (P n).real {ω | (ε / 2) * τ n ≤
            |expensiveCost d (κ n) ω - ∫ ω', expensiveCost d (κ n) ω' ∂P n|} :=
        measureReal_union_le _ _
    _ ≤ M * (Var[cheapCost (n := n) d α; P n] / (n : ℝ) ^ (1 - 2 / d)) +
          M * (Var[expensiveCost (n := n) d (κ n); P n] / (n : ℝ) ^ (1 - 2 / d)) :=
        add_le_add (hcheb1.trans hb1) (hcheb3.trans hb3)
    _ = M * (Var[cheapCost (n := n) d α; P n] / (n : ℝ) ^ (1 - 2 / d) +
          Var[expensiveCost (n := n) d (κ n); P n] / (n : ℝ) ^ (1 - 2 / d)) := by ring

/-- **Theorem 5.2** (`\label{Tclt}`, Weibull CLT): for $d > 2$ and any standard normal random
variable `Z` (`HasLaw Z (gaussianReal 0 1) P'`),
$(C_{n,n}^{\mathrm{Wei}} - \mathbb{E} C_{n,n}^{\mathrm{Wei}}) /
\sqrt{\mathrm{Var}(C_{n,n}^{\mathrm{Wei}})} \stackrel{d}{\to} Z$. -/
theorem tendstoInDistribution_totalMatchingCost_weibull {d : ℝ} (hd : 2 < d)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    have : ∀ n, IsProbabilityMeasure
        (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) := fun n ↦ by
      have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by linarith : 0 < d) one_pos
      infer_instance
    TendstoInDistribution
      (fun n ω ↦
        (totalMatchingCost ω -
            ∫ ω', totalMatchingCost ω'
              ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) /
          Real.sqrt (Var[totalMatchingCost;
            bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n]))
      atTop Z (fun n ↦ bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) P' := by
  intro _
  have hd0 : 0 < d := by linarith
  have hsum := tendstoInDistribution_sum_weibullMatchedCost hd hZ
  have hid : ∀ n, IdentDistrib
      (fun ω ↦
        (totalMatchingCost ω -
            ∫ ω', totalMatchingCost ω'
              ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) /
          Real.sqrt (Var[totalMatchingCost;
            bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n]))
      (fun ω' ↦
        ((∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω') -
            ∫ ω'', (∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω'') ∂expResampleMeasure n) /
          Real.sqrt (Var[fun ω'' ↦ ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω'';
            expResampleMeasure n]))
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) (expResampleMeasure n) := by
    intro n
    have hid0 := identDistrib_totalMatchingCost_weibullMeasure hd0 n
    rw [hid0.integral_eq, hid0.variance_eq]
    exact hid0.comp ((measurable_id.sub measurable_const).div_const _)
  refine ⟨fun n ↦ (hid n).aemeasurable_fst, hZ.aemeasurable, ?_⟩
  exact hsum.tendsto.congr fun n ↦ Subtype.ext (((hid n).map_eq).symm)

/-- Canonical `gaussianReal 0 1` specialization of
`tendstoInDistribution_totalMatchingCost_weibull` (**Theorem 5.2**). -/
theorem tendstoInDistribution_totalMatchingCost_weibull_gaussianReal {d : ℝ} (hd : 2 < d) :
    have : ∀ n, IsProbabilityMeasure
        (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) := fun n ↦ by
      have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by linarith : 0 < d) one_pos
      infer_instance
    TendstoInDistribution
      (fun n ω ↦
        (totalMatchingCost ω -
            ∫ ω', totalMatchingCost ω'
              ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) /
          Real.sqrt (Var[totalMatchingCost;
            bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n]))
      atTop (id : ℝ → ℝ)
      (fun n ↦ bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n)
      (gaussianReal 0 1) :=
  tendstoInDistribution_totalMatchingCost_weibull hd (HasLaw.id (μ := gaussianReal 0 1))

/-! ### Theorem 5.2 (`\label{Tclt}`, Critical Regime $d = 2$) and Theorem 1.5
-/

/-- **Theorem 5.2** (`\label{Tclt}`, critical regime $d = 2$, resampled process form): for
$d = 2$ and any standard normal random variable `Z` (`HasLaw Z (gaussianReal 0 1) P'`), the
standardized sum $(\sum_{k=1}^n \widetilde{Y}_k - \mathbb{E}[\sum_{k=1}^n \widetilde{Y}_k]) /
\sqrt{\mathrm{Var}(\sum_{k=1}^n \widetilde{Y}_k)}$ converges in distribution to `Z`. -/
theorem tendstoInDistribution_sum_weibullMatchedCost_two
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦
        ((∑ k ∈ Finset.Icc 1 n, weibullMatchedCost 2 k ω) -
            ∫ ω', (∑ k ∈ Finset.Icc 1 n, weibullMatchedCost 2 k ω') ∂expResampleMeasure n) /
          Real.sqrt (Var[fun ω' ↦ ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost 2 k ω';
            expResampleMeasure n]))
      atTop Z expResampleMeasure P' := by
  have hd0 : (0 : ℝ) < 2 := two_pos
  have hd1 : (1 : ℝ) < 2 := one_lt_two
  let α : ℝ := 1 / (4 * (2 + 1))
  obtain ⟨hα0, hα_cheap, hα_half⟩ := alpha_mem_intervals hd1
  let κ : ℕ → ℕ := fun n ↦ Nat.ceil ((Real.log (n : ℝ)) ^ 4)
  have hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ) :=
    Filter.Eventually.of_forall fun n ↦ Nat.le_ceil _
  have hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    kappaLog4_div_tendsto_zero
  let P : (n : ℕ) → Measure (ExpResampleSample n) := expResampleMeasure
  let S : (n : ℕ) → ExpResampleSample n → ℝ := fun n ω ↦
    ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost 2 k ω
  let vTot : ℕ → ℝ := fun n ↦ Var[S n; P n]
  let τ : ℕ → ℝ := fun n ↦ Real.sqrt (vTot n)
  let vBulk : ℕ → ℝ := fun n ↦ Var[bulkCost (n := n) 2 α (κ n); P n]
  let σ : ℕ → ℝ := fun n ↦ Real.sqrt (vBulk n)
  have hbulk_clt := tendstoInDistribution_bulkCost_two hα0 hα_half hκ_log
    kappaLog4_log_div_tendsto_zero hZ
  have hvar_ratio : Tendsto (fun n : ℕ ↦ vBulk n / vTot n) atTop (𝓝 1) := by
    refine (tendsto_variance_bulkCost_div_variance_weibull_two hα0 hα_half hκ_log
      kappaLog4_log_div_tendsto_zero).congr fun n ↦ ?_
    dsimp [vBulk, vTot, S, P]
    rw [(identDistrib_totalMatchingCost_weibullMeasure zero_lt_two n).variance_eq]
  have hσ_ratio : Tendsto (fun n : ℕ ↦ σ n / τ n) atTop (𝓝 1) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (vBulk n / vTot n)) atTop (𝓝 (Real.sqrt 1)) :=
      (Real.continuous_sqrt.continuousAt).tendsto.comp hvar_ratio
    rw [Real.sqrt_one] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_div (variance_nonneg _ _) (vTot n)
  have hvTot_div := tendsto_variance_sum_weibullMatchedCost_div_two
  have hvTot_ev : ∀ᶠ n : ℕ in atTop,
      0 < vTot n ∧ (1 / 18 : ℝ) * Real.log (n : ℝ) ≤ vTot n := by
    filter_upwards [eventually_ge_atTop 2,
      hvTot_div.eventually (Ici_mem_nhds (by norm_num : (1 / 18 : ℝ) < 1 / 9))] with n hn2 hratio
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hge : (1 / 18 : ℝ) * Real.log (n : ℝ) ≤ vTot n := (le_div_iff₀ hlog_pos).mp hratio
    exact ⟨lt_of_lt_of_le (by positivity) hge, hge⟩
  have hvBulk_ev : ∀ᶠ n : ℕ in atTop, 0 < vBulk n := by
    filter_upwards [hvTot_ev,
      hvar_ratio.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with
      n ⟨htot, _⟩ hrat
    by_contra! hle
    have h0 : vBulk n ≤ 0 := hle
    have : vBulk n / vTot n ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 htot.le
    linarith
  have hscaled_prod := hbulk_clt.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun n (_ : ExpResampleSample n) ↦ σ n / τ n) (c := (1 : ℝ))
    (g := fun p : ℝ × ℝ ↦ p.1 * p.2) (continuous_fst.mul continuous_snd)
    (fun _ ↦ aemeasurable_const) fun ε hε ↦ by
      refine tendsto_const_nhds.congr'
        ((hσ_ratio.eventually (Metric.ball_mem_nhds 1 hε)).mono fun n hn ↦ ?_)
      have hemp : {ω : ExpResampleSample n | ε ≤ dist (σ n / τ n) 1} = ∅ := by
        ext _; simp [not_le_of_gt hn]
      dsimp only
      rw [hemp, measureReal_empty]
  let X : (n : ℕ) → ExpResampleSample n → ℝ := fun n ω ↦
    (bulkCost (n := n) 2 α (κ n) ω - ∫ ω', bulkCost (n := n) 2 α (κ n) ω' ∂P n) / τ n
  have hmeas_bulk : ∀ n, Measurable (bulkCost (n := n) 2 α (κ n)) := fun n ↦ by
    rw [show bulkCost (n := n) 2 α (κ n) = fun ω ↦
        ∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)), weibullMatchedCost 2 k ω
      from funext (bulkCost_def 2 α (κ n))]
    exact Finset.measurable_sum _ fun k _ ↦ measurable_weibullMatchedCost 2 k
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦
    ((hmeas_bulk n).sub measurable_const).div_const _
  have hX_clt : TendstoInDistribution X atTop Z P P' := by
    refine ⟨fun n ↦ (hX_meas n).aemeasurable, hZ.aemeasurable, ?_⟩
    have hZ1 : (fun ω' ↦ Z ω' * 1) = Z := funext fun ω' ↦ mul_one (Z ω')
    have hev : ∀ᶠ n : ℕ in atTop,
        (fun ω ↦ ((bulkCost (n := n) 2 α (κ n) ω -
            ∫ ω', bulkCost (n := n) 2 α (κ n) ω' ∂P n) / σ n) * (σ n / τ n)) = X n := by
      filter_upwards [hvBulk_ev] with n hbv
      have hσ_pos : 0 < σ n := Real.sqrt_pos.mpr hbv
      ext ω; dsimp [X]; field_simp [hσ_pos.ne']
    rw [hZ1] at hscaled_prod
    exact hscaled_prod.tendsto.congr'
      (hev.mono fun n hn ↦ Subtype.ext (by dsimp only; rw [hn]))
  let Y : (n : ℕ) → ExpResampleSample n → ℝ := fun n ω ↦
    (S n ω - ∫ ω', S n ω' ∂P n) / τ n
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦
    ((Finset.measurable_sum _ fun k _ ↦ measurable_weibullMatchedCost 2 k).sub
      measurable_const).div_const _
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hcheap_var : Tendsto (fun n : ℕ ↦
      Var[cheapCost (n := n) 2 α; P n] / Real.log (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_variance_cheapCost_zero hd1 le_rfl hα0 hα_cheap).div_atTop hlog_top
  have hexp_var : Tendsto (fun n : ℕ ↦
      Var[expensiveCost (n := n) 2 (κ n); P n] / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_variance_expensiveCost_div_log_zero kappaLog4_tendsto_atTop kappaLog4_div_tendsto_zero
      kappaLog4_log_sq_div_tendsto_zero
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hX_clt
    (fun n ↦ (hY_meas n).aemeasurable) fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  let M : ℝ := 18 / (ε / 2) ^ 2
  have hupper : Tendsto (fun n : ℕ ↦
      M * (Var[cheapCost (n := n) 2 α; P n] / Real.log (n : ℝ) +
        Var[expensiveCost (n := n) 2 (κ n); P n] / Real.log (n : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero, add_zero] using (hcheap_var.add hexp_var).const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hvTot_ev, eventually_lambda_bulk_bounds hα_half hκ_div,
    eventually_ge_atTop 2] with n ⟨hvTot_pos, hvTot_lb⟩ ⟨hlam1, hlam_b, hbn⟩ hn2
  have hτ_pos : 0 < τ n := Real.sqrt_pos.mpr hvTot_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 := (memLp_cheapCost hd0 α n 2 (by simp)).integrable one_le_two
  have h2 := (memLp_bulkCost_p hd0 α n (κ n) 2 (by simp)).integrable one_le_two
  have h3 := (memLp_expensiveCost hd0 n (κ n) 2 (by simp)).integrable one_le_two
  have hsplit : ∀ ω, S n ω = cheapCost 2 α ω + bulkCost 2 α (κ n) ω + expensiveCost 2 (κ n) ω :=
    sum_weibullMatchedCost_eq_cheap_add_bulk_add_expensive 2 α hlam1
      (le_trans (Nat.sub_le _ _) hlam_b) hbn
  have hmean_split : ∫ ω', S n ω' ∂P n =
      (∫ ω', cheapCost 2 α ω' ∂P n) + (∫ ω', bulkCost 2 α (κ n) ω' ∂P n) +
        (∫ ω', expensiveCost 2 (κ n) ω' ∂P n) := by
    simp_rw [hsplit]
    dsimp only [P]
    exact (integral_add (h1.add h2) h3).trans (congrArg (· + _) (integral_add h1 h2))
  have hdiff_eq : ∀ ω, dist (Y n ω) (X n ω) =
      |((cheapCost 2 α ω - ∫ ω', cheapCost 2 α ω' ∂P n) +
        (expensiveCost 2 (κ n) ω - ∫ ω', expensiveCost 2 (κ n) ω' ∂P n)) / τ n| := fun ω ↦ by
    rw [Real.dist_eq]
    dsimp [Y, X]; rw [hsplit ω, hmean_split]; congr 1; ring
  have hsub : {ω | ε ≤ dist (Y n ω) (X n ω)} ⊆
      {ω | (ε / 2) * τ n ≤ |cheapCost 2 α ω - ∫ ω', cheapCost 2 α ω' ∂P n|} ∪
        {ω | (ε / 2) * τ n ≤ |expensiveCost 2 (κ n) ω - ∫ ω', expensiveCost 2 (κ n) ω' ∂P n|} :=
    by
      intro ω hω
      simp only [mem_ofPred_eq, mem_union] at hω ⊢
      rw [hdiff_eq ω, abs_div, abs_of_pos hτ_pos, le_div_iff₀ hτ_pos] at hω
      by_contra! hboth
      have htri := abs_add_le
        (cheapCost 2 α ω - ∫ ω', cheapCost 2 α ω' ∂P n)
        (expensiveCost 2 (κ n) ω - ∫ ω', expensiveCost 2 (κ n) ω' ∂P n)
      have hsum_eps : (ε / 2) * τ n + (ε / 2) * τ n = ε * τ n := by ring
      exact lt_irrefl (ε * τ n)
        ((hω.trans_lt (htri.trans_lt (add_lt_add hboth.1 hboth.2))).trans_eq hsum_eps)
  have hcheb1 := measureReal_abs_sub_integral_ge_le (memLp_cheapCost hd0 α n 2 (by simp))
    (mul_pos hε2 hτ_pos)
  have hcheb3 := measureReal_abs_sub_integral_ge_le (memLp_expensiveCost hd0 n (κ n) 2 (by simp))
    (mul_pos hε2 hτ_pos)
  have hden : ((ε / 2) * τ n) ^ 2 = (ε / 2) ^ 2 * vTot n := by
    rw [mul_pow, Real.sq_sqrt hvTot_pos.le]
  have hinv : 1 / ((ε / 2) ^ 2 * vTot n) ≤ M / Real.log (n : ℝ) := by
    have hdiv := one_div_le_one_div_of_le (by positivity) hvTot_lb
    calc 1 / ((ε / 2) ^ 2 * vTot n)
        = (1 / (ε / 2) ^ 2) * (1 / vTot n) := by ring
      _ ≤ (1 / (ε / 2) ^ 2) * (1 / ((1 / 18 : ℝ) * Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = M / Real.log (n : ℝ) := by dsimp [M]; ring
  rw [hden] at hcheb1 hcheb3
  have hb1 : Var[cheapCost (n := n) 2 α; P n] / ((ε / 2) ^ 2 * vTot n) ≤
      M * (Var[cheapCost (n := n) 2 α; P n] / Real.log (n : ℝ)) := by
    rw [div_eq_mul_inv, ← one_div]
    exact (mul_le_mul_of_nonneg_left hinv (variance_nonneg _ _)).trans_eq (by ring)
  have hb3 : Var[expensiveCost (n := n) 2 (κ n); P n] / ((ε / 2) ^ 2 * vTot n) ≤
      M * (Var[expensiveCost (n := n) 2 (κ n); P n] / Real.log (n : ℝ)) := by
    rw [div_eq_mul_inv, ← one_div]
    exact (mul_le_mul_of_nonneg_left hinv (variance_nonneg _ _)).trans_eq (by ring)
  calc (P n).real {ω | ε ≤ dist (Y n ω) (X n ω)}
      ≤ (P n).real ({ω | (ε / 2) * τ n ≤ |cheapCost 2 α ω - ∫ ω', cheapCost 2 α ω' ∂P n|} ∪
          {ω | (ε / 2) * τ n ≤
            |expensiveCost 2 (κ n) ω - ∫ ω', expensiveCost 2 (κ n) ω' ∂P n|}) :=
        measureReal_mono hsub
    _ ≤ (P n).real {ω | (ε / 2) * τ n ≤ |cheapCost 2 α ω - ∫ ω', cheapCost 2 α ω' ∂P n|} +
          (P n).real {ω | (ε / 2) * τ n ≤
            |expensiveCost 2 (κ n) ω - ∫ ω', expensiveCost 2 (κ n) ω' ∂P n|} :=
        measureReal_union_le _ _
    _ ≤ M * (Var[cheapCost (n := n) 2 α; P n] / Real.log (n : ℝ)) +
          M * (Var[expensiveCost (n := n) 2 (κ n); P n] / Real.log (n : ℝ)) :=
        add_le_add (hcheb1.trans hb1) (hcheb3.trans hb3)
    _ = M * (Var[cheapCost (n := n) 2 α; P n] / Real.log (n : ℝ) +
          Var[expensiveCost (n := n) 2 (κ n); P n] / Real.log (n : ℝ)) := by ring

/-- **Theorem 5.2** (`\label{Tclt}`, critical regime $d = 2$): for Weibull$(2)$ edge costs and
any standard normal random variable `Z` (`HasLaw Z (gaussianReal 0 1) P'`),
$(C_{n,n}^{\mathrm{Wei}} - \mathbb{E} C_{n,n}^{\mathrm{Wei}}) /
\sqrt{\mathrm{Var}(C_{n,n}^{\mathrm{Wei}})} \stackrel{d}{\to} Z$. -/
theorem tendstoInDistribution_totalMatchingCost_weibull_two
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    have : ∀ n, IsProbabilityMeasure
        (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n) := fun n ↦ by
      have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure zero_lt_two one_pos
      infer_instance
    TendstoInDistribution
      (fun n ω ↦
        (totalMatchingCost ω -
            ∫ ω', totalMatchingCost ω'
              ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n) /
          Real.sqrt (Var[totalMatchingCost;
            bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n]))
      atTop Z (fun n ↦ bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n) P' := by
  intro _
  have hsum := tendstoInDistribution_sum_weibullMatchedCost_two hZ
  have hid : ∀ n, IdentDistrib
      (fun ω ↦
        (totalMatchingCost ω -
            ∫ ω', totalMatchingCost ω'
              ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n) /
          Real.sqrt (Var[totalMatchingCost;
            bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n]))
      (fun ω' ↦
        ((∑ k ∈ Finset.Icc 1 n, weibullMatchedCost 2 k ω') -
            ∫ ω'', (∑ k ∈ Finset.Icc 1 n, weibullMatchedCost 2 k ω'') ∂expResampleMeasure n) /
          Real.sqrt (Var[fun ω'' ↦ ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost 2 k ω'';
            expResampleMeasure n]))
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n) (expResampleMeasure n) := by
    intro n
    have hid0 := identDistrib_totalMatchingCost_weibullMeasure zero_lt_two n
    rw [hid0.integral_eq, hid0.variance_eq]
    exact hid0.comp ((measurable_id.sub measurable_const).div_const _)
  refine ⟨fun n ↦ (hid n).aemeasurable_fst, hZ.aemeasurable, ?_⟩
  exact hsum.tendsto.congr fun n ↦ Subtype.ext (((hid n).map_eq).symm)

/-- Canonical `gaussianReal 0 1` specialization of
`tendstoInDistribution_totalMatchingCost_weibull_two` (**Theorem 5.2**, critical
regime $d = 2$). -/
theorem tendstoInDistribution_totalMatchingCost_weibull_gaussianReal_two :
    have : ∀ n, IsProbabilityMeasure
        (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n) := fun n ↦ by
      have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure zero_lt_two one_pos
      infer_instance
    TendstoInDistribution
      (fun n ω ↦
        (totalMatchingCost ω -
            ∫ ω', totalMatchingCost ω'
              ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n) /
          Real.sqrt (Var[totalMatchingCost;
            bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n]))
      atTop (id : ℝ → ℝ)
      (fun n ↦ bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n)
      (gaussianReal 0 1) :=
  tendstoInDistribution_totalMatchingCost_weibull_two (HasLaw.id (μ := gaussianReal 0 1))

/-- **Theorem 1.5** (`\label{Tclt3}`, Gaussian fluctuations at criticality): for Weibull$(2)$ edge
costs, $\mathrm{Var}(C_{n,n}^{\mathrm{Wei}}) / \log n \to 1/9$ and
$(C_{n,n}^{\mathrm{Wei}} - \mathbb{E} C_{n,n}^{\mathrm{Wei}}) /
\sqrt{\mathrm{Var}(C_{n,n}^{\mathrm{Wei}})} \stackrel{d}{\to} \mathcal{N}(0, 1)$. -/
theorem totalMatchingCost_critical_gaussian_fluctuations_weibull
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let μ := fun n ↦ bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n
    have : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ by
      have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure zero_lt_two one_pos
      infer_instance
    Tendsto (fun n : ℕ ↦ Var[totalMatchingCost; μ n] / Real.log (n : ℝ)) atTop (𝓝 (1 / 9)) ∧
      TendstoInDistribution
        (fun n ω ↦
          (totalMatchingCost ω - ∫ ω', totalMatchingCost ω' ∂μ n) /
            Real.sqrt (Var[totalMatchingCost; μ n]))
        atTop Z μ P' :=
  ⟨tendsto_variance_totalMatchingCost_weibull_div_two,
    tendstoInDistribution_totalMatchingCost_weibull_two hZ⟩

end Papers.arxiv_2510_22701
