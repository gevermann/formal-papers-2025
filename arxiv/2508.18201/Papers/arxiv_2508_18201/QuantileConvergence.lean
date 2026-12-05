module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braghadeesh Lakshminarayanan, Cristian R.
   Rojas, "On Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven Parameter
   Estimation", arXiv:2508.18201 (v1), https://arxiv.org/abs/2508.18201. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2508_18201.ProblemSetup

import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.StrongLaw

/-!
# Empirical Quantile Counting Equivalences, Hoeffding Tail Bounds, and Almost-Sure Convergence

This module formalizes Section 3.2.1 (`Almost sure convergence of empirical quantiles`) and
Appendix A.1 (`Proof of Lemma 1`) of Braghadeesh Lakshminarayanan and Cristian R. Rojas, *"On
Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven Parameter Estimation"*
(`arXiv:2508.18201v1`), under standard Lean axioms:

1. **Order-Statistic Counting and Indicator-Sum Equivalences**: `sum_indicator_Iic_eq_card`,
   `sum_indicator_Ici_eq_card`, `sampleOrderStat_le_iff_card`,
   `sampleOrderStat_le_iff_sum_indicator`, `le_sampleOrderStat_iff_card`, and
   `le_sampleOrderStat_iff_sum_indicator`.
2. **Tail Union Bound and Finite-Sample Hoeffding Exponential Tail Bounds**:
   `measure_iUnion_abs_sub_gt_le`, `measureReal_sampleQuantile_sub_gt_le_exp`,
   `measureReal_sampleQuantile_sub_gt_le_exp_of_le_cdf`, and
   `measureReal_sampleQuantile_sub_lt_neg_le_exp`.
3. **Connected-Support Quantile Uniqueness and Strong Consistency of Sample Quantiles**:
   `hasStrictQuantileAt_of_isPreconnected_support`, `hasStrictQuantileAt_of_isConnected_support`,
   `hasStrictQuantileAt_of_strictMono_cdf`, `hasStrictQuantileAt_of_hasDerivAt_pos`,
   `tendsto_sampleQuantile_ae`, `tendsto_sampleQuantile_ae_of_isConnected_support`,
   `tendsto_firstStageCompression_ae`, and
   `tendsto_firstStageCompression_ae_of_isConnected_support`.

## Main declarations

- `Papers.«arxiv-2508.18201».sampleOrderStat_le_iff_card`,
  `Papers.«arxiv-2508.18201».sampleOrderStat_le_iff_sum_indicator`,
  `Papers.«arxiv-2508.18201».le_sampleOrderStat_iff_card`,
  `Papers.«arxiv-2508.18201».le_sampleOrderStat_iff_sum_indicator`
- `Papers.«arxiv-2508.18201».measure_iUnion_abs_sub_gt_le`,
  `Papers.«arxiv-2508.18201».measureReal_sampleQuantile_sub_gt_le_exp`,
  `Papers.«arxiv-2508.18201».measureReal_sampleQuantile_sub_lt_neg_le_exp`
- `Papers.«arxiv-2508.18201».hasStrictQuantileAt_of_isPreconnected_support`,
  `Papers.«arxiv-2508.18201».hasStrictQuantileAt_of_isConnected_support`,
  `Papers.«arxiv-2508.18201».tendsto_sampleQuantile_ae`,
  `Papers.«arxiv-2508.18201».tendsto_sampleQuantile_ae_of_isConnected_support`,
  `Papers.«arxiv-2508.18201».tendsto_firstStageCompression_ae`,
  `Papers.«arxiv-2508.18201».tendsto_firstStageCompression_ae_of_isConnected_support`

## Source correspondence

- Section 3.2.1 & Appendix A.1 (`\label{subsec: Quantile a.s. convergence}`,
  `\label{lemma: quantile convergence}`, `\label{appendix: proof_lemma_1}`): `\label{eq: Am_c}`
  (`measure_iUnion_abs_sub_gt_le`), `\label{eq: observe_quantile_charac}`
  (`sampleOrderStat_le_iff_card`, `sampleOrderStat_le_iff_sum_indicator`,
  `le_sampleOrderStat_iff_card`, `le_sampleOrderStat_iff_sum_indicator`), Hoeffding bounds
  (`measureReal_sampleQuantile_sub_gt_le_exp`, `measureReal_sampleQuantile_sub_lt_neg_le_exp`),
  `\label{lemma: quantile convergence}` (`tendsto_sampleQuantile_ae`,
  `tendsto_sampleQuantile_ae_of_isConnected_support`, `tendsto_firstStageCompression_ae`,
  `tendsto_firstStageCompression_ae_of_isConnected_support`).

## Formalization notes

See `README.md#formalization-notes` (Item 1): in Lemma 1 (`main_rough.tex` lines 932–934), the
statement cites only Assumptions 1–2 (`continuous pdf and cdf`) and $\gamma \in [0, 1]$, whereas
Appendix A.1 (line 1589) explicitly invokes Assumption 6 (connected support) and requires
$\gamma \in (0, 1)$ (a bimodal continuous-pdf counterexample at $\gamma = 1 / 2$ is proved in
`Papers.«arxiv-2508.18201».EmpiricalQuantileClt`). In Appendix A.1 (line 1589), the displayed
lower-tail Hoeffding bound has a typographical sign $q^{(\theta)}(\gamma) + \varepsilon$ in place
of $q^{(\theta)}(\gamma) - \varepsilon$; `measureReal_sampleQuantile_sub_lt_neg_le_exp` formalizes
the exact lower-tail Hoeffding bound.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2508_18201

/-! ### Section 3.2.1 & Appendix A.1: Order-Statistic Counting Equivalences -/

/-- The sum of indicators $\sum_{j \in \mathrm{Fin}\, N} \mathbf{1}_{(-\infty, x]}(y_j)$ equals the
cardinality of $\{j \in \mathrm{Fin}\, N : y_j \le x\}$ cast to `ℝ`. -/
theorem sum_indicator_Iic_eq_card {N : ℕ} (y : Fin N → ℝ) (x : ℝ) :
    (∑ j : Fin N, (Set.Iic x).indicator (1 : ℝ → ℝ) (y j)) = (#{j : Fin N | y j ≤ x} : ℝ) := by
  have h_ind : ∀ j : Fin N,
      (Set.Iic x).indicator (1 : ℝ → ℝ) (y j) = if y j ≤ x then (1 : ℝ) else 0 :=
    fun j ↦ by simp [Set.indicator]
  simp_rw [h_ind, Finset.sum_boole]

/-- The sum of indicators $\sum_{j \in \mathrm{Fin}\, N} \mathbf{1}_{[x, \infty)}(y_j)$ equals the
cardinality of $\{j \in \mathrm{Fin}\, N : x \le y_j\}$ cast to `ℝ`. -/
theorem sum_indicator_Ici_eq_card {N : ℕ} (y : Fin N → ℝ) (x : ℝ) :
    (∑ j : Fin N, (Set.Ici x).indicator (1 : ℝ → ℝ) (y j)) = (#{j : Fin N | x ≤ y j} : ℝ) := by
  have h_ind : ∀ j : Fin N,
      (Set.Ici x).indicator (1 : ℝ → ℝ) (y j) = if x ≤ y j then (1 : ℝ) else 0 :=
    fun j ↦ by simp [Set.indicator]
  simp_rw [h_ind, Finset.sum_boole]

/-- **Upper counting characterization of `1`-indexed sample order statistics.** For
$1 \le l \le N$, $y_{(l)} \le x$ if and only if at least $l$ sample entries satisfy $y_j \le x$. -/
theorem sampleOrderStat_le_iff_card {N : ℕ} (y : Fin N → ℝ) {l : ℕ}
    (hl : 0 < l ∧ l ≤ N) (x : ℝ) : sampleOrderStat y l ≤ x ↔ l ≤ #{j : Fin N | y j ≤ x} := by
  rw [sampleOrderStat_of_mem y hl, TauCeti.orderStatistic_le_iff]
  change l - 1 < #{j : Fin N | y j ≤ x} ↔ l ≤ #{j : Fin N | y j ≤ x}
  omega

/-- **Upper indicator-sum characterization of `1`-indexed sample order statistics.** For
$1 \le l \le N$, $y_{(l)} \le x$ if and only if
$\sum_{j=1}^N \mathbf{1}\{y_j \le x\} \ge l$. -/
theorem sampleOrderStat_le_iff_sum_indicator {N : ℕ} (y : Fin N → ℝ) {l : ℕ}
    (hl : 0 < l ∧ l ≤ N) (x : ℝ) :
    sampleOrderStat y l ≤ x ↔
      (l : ℝ) ≤ ∑ j : Fin N, (Set.Iic x).indicator (1 : ℝ → ℝ) (y j) := by
  rw [sampleOrderStat_le_iff_card y hl x, sum_indicator_Iic_eq_card, Nat.cast_le]

/-- **Lower counting characterization of `1`-indexed sample order statistics.** For
$1 \le l \le N$, $x \le y_{(l)}$ if and only if at least $N - l + 1$ sample entries satisfy
$x \le y_j$. -/
theorem le_sampleOrderStat_iff_card {N : ℕ} (y : Fin N → ℝ) {l : ℕ}
    (hl : 0 < l ∧ l ≤ N) (x : ℝ) :
    x ≤ sampleOrderStat y l ↔ N - l + 1 ≤ #{j : Fin N | x ≤ y j} := by
  rw [sampleOrderStat_of_mem y hl, ← not_lt, TauCeti.orderStatistic_lt_iff, not_lt]
  change #{j : Fin N | y j < x} ≤ l - 1 ↔ N - l + 1 ≤ #{j : Fin N | x ≤ y j}
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (fun j : Fin N ↦ x ≤ y j)
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- **Lower indicator-sum characterization of `1`-indexed sample order statistics.** For
$1 \le l \le N$, $x \le y_{(l)}$ if and only if
$\sum_{j=1}^N \mathbf{1}\{y_j \ge x\} \ge N - l + 1$. -/
theorem le_sampleOrderStat_iff_sum_indicator {N : ℕ} (y : Fin N → ℝ) {l : ℕ}
    (hl : 0 < l ∧ l ≤ N) (x : ℝ) :
    x ≤ sampleOrderStat y l ↔
      ((N - l + 1 : ℕ) : ℝ) ≤ ∑ j : Fin N, (Set.Ici x).indicator (1 : ℝ → ℝ) (y j) := by
  rw [le_sampleOrderStat_iff_card y hl x, sum_indicator_Ici_eq_card, Nat.cast_le]

/-! ### Appendix A.1: Tail Union Bound and Hoeffding Exponential Tail Bounds -/

/-- Decomposition of the two-sided deviation event $\{|W_N - q| > \varepsilon\}$ into the upper
and lower one-sided deviation events $\{W_N - q > \varepsilon\} \cup \{W_N - q < -\varepsilon\}$. -/
theorem setOf_abs_sub_gt_eq_union {Ω : Type*} (W : Ω → ℝ) (q ε : ℝ) :
    {ω : Ω | |W ω - q| > ε} = {ω : Ω | W ω - q > ε} ∪ {ω : Ω | W ω - q < -ε} := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, gt_iff_lt, lt_abs, lt_neg]

/-- **Tail union bound for two-sided deviation events.** For any sequence of real random variables
$W_N$, target $q \in \mathbb{R}$, threshold $\varepsilon \in \mathbb{R}$, and starting index
$k \in \mathbb{N}$,
$\mathbb{P}(\bigcup_{N \ge k} \{|W_N - q| > \varepsilon\}) \le
\sum_{N=0}^\infty (\mathbb{P}(W_{N+k} - q > \varepsilon) +
\mathbb{P}(W_{N+k} - q < -\varepsilon))$. -/
theorem measure_iUnion_abs_sub_gt_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : ℕ → Ω → ℝ) (q ε : ℝ) (k : ℕ) :
    P (⋃ N ≥ k, {ω | |W N ω - q| > ε}) ≤
      ∑' N : ℕ, (P {ω | W (N + k) ω - q > ε} + P {ω | W (N + k) ω - q < -ε}) := by
  have h_eq : (⋃ N ≥ k, {ω | |W N ω - q| > ε}) = ⋃ N : ℕ, {ω | |W (N + k) ω - q| > ε} := by
    ext ω
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨N, hNk, hω⟩ ↦ ⟨N - k, by rwa [Nat.sub_add_cancel hNk]⟩,
      fun ⟨N, hω⟩ ↦ ⟨N + k, Nat.le_add_left k N, hω⟩⟩
  rw [h_eq]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun N ↦ ?_)
  rw [setOf_abs_sub_gt_eq_union]
  exact measure_union_le _ _

/-- The expectation of the sublevel indicator $\mathbf{1}_{(-\infty, x]}(Y)$ under `P` equals
`cdf (P.map Y) x`. -/
private theorem integral_indicator_Iic_eq_cdf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (x : ℝ) :
    (∫ ω, (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω) ∂P) = cdf (P.map Y) x := by
  have h_meas : Measurable ((Set.Iic x).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by simp [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ]⟩
  rw [← integral_map hY h_meas.aestronglyMeasurable]
  change (∫ u, (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) u ∂(P.map Y)) = cdf (P.map Y) x
  rw [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one, cdf_eq_real]

/-- The Hoeffding sub-Gaussian variance parameter $((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0)` equals
`1 / 4` when cast to `ℝ`. -/
private theorem coe_hoeffding_param : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by
  push_cast; simp; norm_num

/-- **Finite-sample Hoeffding upper-tail bound for sample quantiles (exact empirical-rank form).**
For i.i.d. real random variables `Y : ℕ → Ω → ℝ` under a probability measure `P`, if
$0 < \lfloor \gamma N \rfloor_+ \le N$ and
$\lfloor \gamma N \rfloor_+ / N \le F_{Y_0}(q + \varepsilon)$, then
$\mathbb{P}(y_{(\lfloor \gamma N \rfloor)} - q > \varepsilon) \le
\exp(-2 N (F_{Y_0}(q + \varepsilon) - \lfloor \gamma N \rfloor_+ / N)^2)$. -/
theorem measureReal_sampleQuantile_sub_gt_le_exp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    {N : ℕ} {γ q ε : ℝ} (hl_pos : 0 < ⌊γ * (N : ℝ)⌋₊) (hl_le : ⌊γ * (N : ℝ)⌋₊ ≤ N)
    (h_cdf : (⌊γ * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) ≤ cdf (P.map (Y 0)) (q + ε)) :
    P.real {ω | sampleQuantile (fun j : Fin N ↦ Y j ω) γ - q > ε} ≤
      Real.exp (-2 * (N : ℝ) *
        (cdf (P.map (Y 0)) (q + ε) - (⌊γ * (N : ℝ)⌋₊ : ℝ) / (N : ℝ)) ^ 2) := by
  let l := ⌊γ * (N : ℝ)⌋₊
  let F_val := cdf (P.map (Y 0)) (q + ε)
  let g : ℝ → ℝ := (Set.Iic (q + ε)).indicator (1 : ℝ → ℝ)
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Iic
  let Z : ℕ → Ω → ℝ := fun j ω ↦ g (Y j ω)
  let X : ℕ → Ω → ℝ := fun j ω ↦ F_val - Z j ω
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hl_pos hl_le)
  have hZ_int : ∀ j, P[Z j] = F_val := fun j ↦ by
    rw [integral_indicator_Iic_eq_cdf P (h_ident j).aemeasurable_fst (q + ε), (h_ident j).map_eq]
  have hX_indep : iIndepFun X P :=
    h_indep.comp (fun _ u ↦ F_val - g u) (fun _ ↦ measurable_const.sub hg_meas)
  let c : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
  have hX_subG : ∀ i < N, HasSubgaussianMGF (X i) c P := by
    intro i _
    have hZi_meas : AEMeasurable (Z i) P :=
      hg_meas.comp_aemeasurable (h_ident i).aemeasurable_fst
    have hZi_mem : ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (0 : ℝ) 1 :=
      ae_of_all _ fun ω ↦ ⟨Set.indicator_apply_nonneg fun _ ↦ zero_le_one,
        Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) (Y i ω)⟩
    have h_neg := (hasSubgaussianMGF_of_mem_Icc hZi_meas hZi_mem).neg
    have h_eq : -(fun ω ↦ Z i ω - P[Z i]) = X i := by ext ω; simp [X, hZ_int i]
    rwa [h_eq] at h_neg
  have h_sub : {ω | sampleQuantile (fun j : Fin N ↦ Y j ω) γ - q > ε} ⊆
      {ω | (N : ℝ) * (F_val - (l : ℝ) / (N : ℝ)) ≤ ∑ i ∈ Finset.range N, X i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sampleQuantile_apply, gt_iff_lt] at hω
    have hnot : ¬(sampleOrderStat (fun j : Fin N ↦ Y j ω) l ≤ q + ε) := by linarith
    rw [sampleOrderStat_le_iff_sum_indicator _ ⟨hl_pos, hl_le⟩, not_le] at hnot
    have hsum_Z : (∑ j : Fin N, Z j ω) = ∑ i ∈ Finset.range N, Z i ω :=
      Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω) N
    have hsum_X : (∑ i ∈ Finset.range N, X i ω) =
        (N : ℝ) * F_val - ∑ i ∈ Finset.range N, Z i ω := by simp [X, Finset.sum_sub_distrib]
    simp only [Set.mem_ofPred_eq]
    rw [hsum_X, ← hsum_Z, mul_sub, mul_div_cancel₀ _ hN_pos.ne']
    linarith
  have h_eps_nonneg : 0 ≤ (N : ℝ) * (F_val - (l : ℝ) / (N : ℝ)) :=
    mul_nonneg hN_pos.le (sub_nonneg.mpr h_cdf)
  refine (measureReal_mono h_sub).trans ?_
  refine (HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    hX_indep hX_subG h_eps_nonneg).trans_eq ?_
  have h_alg : ∀ a b : ℝ, -((N : ℝ) * (a - b / (N : ℝ))) ^ 2 / (2 * (N : ℝ) * (c : ℝ)) =
      -2 * (N : ℝ) * (a - b / (N : ℝ)) ^ 2 := fun a b ↦ by
    rw [coe_hoeffding_param]; field_simp [hN_pos.ne']; ring
  exact congrArg Real.exp (h_alg F_val (l : ℝ))

/-- **Finite-sample Hoeffding upper-tail bound for sample quantiles (level-$\gamma$ form).**
Under the hypotheses of `measureReal_sampleQuantile_sub_gt_le_exp`, if $0 \le \gamma \le
F_{Y_0}(q + \varepsilon)$, then
$\mathbb{P}(y_{(\lfloor \gamma N \rfloor)} - q > \varepsilon) \le
\exp(-2 N (F_{Y_0}(q + \varepsilon) - \gamma)^2)$. -/
theorem measureReal_sampleQuantile_sub_gt_le_exp_of_le_cdf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    {N : ℕ} {γ q ε : ℝ} (hγ0 : 0 ≤ γ)
    (hl_pos : 0 < ⌊γ * (N : ℝ)⌋₊) (hl_le : ⌊γ * (N : ℝ)⌋₊ ≤ N)
    (h_cdf : γ ≤ cdf (P.map (Y 0)) (q + ε)) :
    P.real {ω | sampleQuantile (fun j : Fin N ↦ Y j ω) γ - q > ε} ≤
      Real.exp (-2 * (N : ℝ) * (cdf (P.map (Y 0)) (q + ε) - γ) ^ 2) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hl_pos hl_le)
  have h_floor_le : (⌊γ * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) ≤ γ :=
    (div_le_iff₀ hN_pos).mpr (Nat.floor_le (mul_nonneg hγ0 hN_pos.le))
  refine (measureReal_sampleQuantile_sub_gt_le_exp P h_indep h_ident hl_pos hl_le
    (h_floor_le.trans h_cdf)).trans ?_
  rw [Real.exp_le_exp]
  have h_sq : (cdf (P.map (Y 0)) (q + ε) - γ) ^ 2 ≤
      (cdf (P.map (Y 0)) (q + ε) - (⌊γ * (N : ℝ)⌋₊ : ℝ) / (N : ℝ)) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (sub_nonneg.mpr h_cdf),
        abs_of_nonneg (sub_nonneg.mpr (h_floor_le.trans h_cdf))]
      linarith)
  nlinarith

/-- **Finite-sample Hoeffding lower-tail bound for sample quantiles.**
For i.i.d. real random variables `Y : ℕ → Ω → ℝ` under a probability measure `P`, if
$0 < \lfloor \gamma N \rfloor_+ \le N$ and
$F_{Y_0}(q - \varepsilon) \le \lfloor \gamma N \rfloor_+ / N$, then
$\mathbb{P}(y_{(\lfloor \gamma N \rfloor)} - q < -\varepsilon) \le
\exp(-2 N (\lfloor \gamma N \rfloor_+ / N - F_{Y_0}(q - \varepsilon))^2)$. -/
theorem measureReal_sampleQuantile_sub_lt_neg_le_exp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    {N : ℕ} {γ q ε : ℝ} (hl_pos : 0 < ⌊γ * (N : ℝ)⌋₊) (hl_le : ⌊γ * (N : ℝ)⌋₊ ≤ N)
    (h_cdf : cdf (P.map (Y 0)) (q - ε) ≤ (⌊γ * (N : ℝ)⌋₊ : ℝ) / (N : ℝ)) :
    P.real {ω | sampleQuantile (fun j : Fin N ↦ Y j ω) γ - q < -ε} ≤
      Real.exp (-2 * (N : ℝ) *
        ((⌊γ * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) - cdf (P.map (Y 0)) (q - ε)) ^ 2) := by
  let l := ⌊γ * (N : ℝ)⌋₊
  let F_val := cdf (P.map (Y 0)) (q - ε)
  let g : ℝ → ℝ := (Set.Iic (q - ε)).indicator (1 : ℝ → ℝ)
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Iic
  let Z : ℕ → Ω → ℝ := fun j ω ↦ g (Y j ω)
  let X : ℕ → Ω → ℝ := fun j ω ↦ Z j ω - F_val
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hl_pos hl_le)
  have hZ_int : ∀ j, P[Z j] = F_val := fun j ↦ by
    rw [integral_indicator_Iic_eq_cdf P (h_ident j).aemeasurable_fst (q - ε), (h_ident j).map_eq]
  have hX_indep : iIndepFun X P :=
    h_indep.comp (fun _ u ↦ g u - F_val) (fun _ ↦ hg_meas.sub measurable_const)
  let c : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
  have hX_subG : ∀ i < N, HasSubgaussianMGF (X i) c P := by
    intro i _
    have hZi_meas : AEMeasurable (Z i) P :=
      hg_meas.comp_aemeasurable (h_ident i).aemeasurable_fst
    have hZi_mem : ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (0 : ℝ) 1 :=
      ae_of_all _ fun ω ↦ ⟨Set.indicator_apply_nonneg fun _ ↦ zero_le_one,
        Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) (Y i ω)⟩
    have h_sub := hasSubgaussianMGF_of_mem_Icc hZi_meas hZi_mem
    have h_eq : (fun ω ↦ Z i ω - P[Z i]) = X i := by ext ω; simp [X, hZ_int i]
    rwa [h_eq] at h_sub
  have h_sub : {ω | sampleQuantile (fun j : Fin N ↦ Y j ω) γ - q < -ε} ⊆
      {ω | (N : ℝ) * ((l : ℝ) / (N : ℝ) - F_val) ≤ ∑ i ∈ Finset.range N, X i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sampleQuantile_apply] at hω ⊢
    have hle : sampleOrderStat (fun j : Fin N ↦ Y j ω) l ≤ q - ε := by linarith
    rw [sampleOrderStat_le_iff_sum_indicator _ ⟨hl_pos, hl_le⟩] at hle
    have hsum_Z : (∑ j : Fin N, Z j ω) = ∑ i ∈ Finset.range N, Z i ω :=
      Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω) N
    have hsum_X : (∑ i ∈ Finset.range N, X i ω) =
        (∑ i ∈ Finset.range N, Z i ω) - (N : ℝ) * F_val := by simp [X, Finset.sum_sub_distrib]
    rw [hsum_X, ← hsum_Z, mul_sub, mul_div_cancel₀ _ hN_pos.ne']
    linarith
  have h_eps_nonneg : 0 ≤ (N : ℝ) * ((l : ℝ) / (N : ℝ) - F_val) :=
    mul_nonneg hN_pos.le (sub_nonneg.mpr h_cdf)
  refine (measureReal_mono h_sub).trans ?_
  refine (HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    hX_indep hX_subG h_eps_nonneg).trans_eq ?_
  have h_alg : ∀ a b : ℝ, -((N : ℝ) * (b / (N : ℝ) - a)) ^ 2 / (2 * (N : ℝ) * (c : ℝ)) =
      -2 * (N : ℝ) * (b / (N : ℝ) - a) ^ 2 := fun a b ↦ by
    rw [coe_hoeffding_param]; field_simp [hN_pos.ne']; ring
  exact congrArg Real.exp (h_alg F_val (l : ℝ))

/-! ### Section 3.2.1: Strict Quantile Sufficient Conditions and Almost-Sure Convergence -/

/-- For any measure `μ`, any interior level $\gamma \in (0, 1)$, and any $\varepsilon > 0$, the
lower strict inequality $F_\mu(q_\mu(\gamma) - \varepsilon) < \gamma$ holds unconditionally from
the infimum characterization of the quantile. -/
theorem cdf_populationQuantile_sub_lt (μ : Measure ℝ) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1)
    {ε : ℝ} (hε : 0 < ε) : cdf μ (populationQuantile μ γ - ε) < γ :=
  (lt_populationQuantile_iff μ hγ.1 hγ.2).mp (by linarith)

/-- If a probability measure `μ` on `ℝ` has preconnected topological support, then
`HasStrictQuantileAt μ γ` holds at every interior quantile level $\gamma \in (0, 1)$. -/
theorem hasStrictQuantileAt_of_isPreconnected_support (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hconn : IsPreconnected (Measure.support μ)) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    HasStrictQuantileAt μ γ := by
  intro ε hε
  refine ⟨cdf_populationQuantile_sub_lt μ hγ hε, ?_⟩
  let q := populationQuantile μ γ
  rcases (cdf_le_one μ (q + ε)).eq_or_lt with h1 | hlt1
  · exact hγ.2.trans_eq h1.symm
  · have hs : (Measure.support μ).OrdConnected := isPreconnected_iff_ordConnected.mp hconn
    have hq : q ∈ Measure.support μ := hs.quantile_mem μ.support_mem_ae hγ.1 hγ.2
    have h_pos_real : 0 < μ.real (Set.Ioi (q + ε)) := by
      rw [μ.measureReal_Ioi_eq_one_sub_cdf]; linarith
    have h_pos : 0 < μ (Set.Ioi (q + ε)) :=
      pos_iff_ne_zero.mpr fun h0 ↦ h_pos_real.ne' (by simp [Measure.real, h0])
    obtain ⟨b, hb_gt, hb_supp⟩ := Measure.nonempty_inter_support_of_pos h_pos
    have hqe : q + ε ∈ Measure.support μ := hs.out hq hb_supp ⟨by linarith, le_of_lt hb_gt⟩
    exact (μ.le_cdf_quantile hγ.2).trans_lt
      (μ.strictMonoOn_cdf_of_subset_support hs Subset.rfl hq hqe (by linarith))

/-- If a probability measure `μ` on `ℝ` has connected topological support, then
`HasStrictQuantileAt μ γ` holds at every interior quantile level $\gamma \in (0, 1)$. -/
theorem hasStrictQuantileAt_of_isConnected_support (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hconn : IsConnected (Measure.support μ)) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    HasStrictQuantileAt μ γ :=
  hasStrictQuantileAt_of_isPreconnected_support μ hconn.isPreconnected hγ

/-- If `cdf μ` is strictly monotone on `ℝ`, then `HasStrictQuantileAt μ γ` holds at every
interior quantile level $\gamma \in (0, 1)$. -/
theorem hasStrictQuantileAt_of_strictMono_cdf (μ : Measure ℝ)
    (hmono : StrictMono (cdf μ)) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) : HasStrictQuantileAt μ γ := by
  intro ε hε
  refine ⟨cdf_populationQuantile_sub_lt μ hγ hε, ?_⟩
  rw [populationQuantile_def]
  exact (μ.le_cdf_quantile hγ.2).trans_lt (hmono (by linarith))

/-- If `cdf μ` has a strictly positive derivative `f_q > 0` at `q` with `cdf μ q = γ` and
$\gamma \in (0, 1)$, then `q` is the unique $\gamma$-quantile (`populationQuantile μ γ = q`). -/
theorem populationQuantile_eq_of_hasDerivAt_pos (μ : Measure ℝ) {γ q f_q : ℝ}
    (hγ : γ ∈ Set.Ioo 0 1) (hderiv : HasDerivAt (cdf μ) f_q q)
    (hf : 0 < f_q) (hq : cdf μ q = γ) : populationQuantile μ γ = q := by
  refine le_antisymm ((populationQuantile_le_iff μ hγ.1 hγ.2).mpr hq.symm.le) ?_
  by_contra hlt
  push Not at hlt
  have h_ne : 𝓝[<] q ≤ 𝓝[≠] q := nhdsWithin_mono q fun _ hx ↦ ne_of_lt hx
  have h_lim : Tendsto (slope (cdf μ) q) (𝓝[<] q) (𝓝 f_q) := hderiv.tendsto_slope.mono_left h_ne
  have h_ev : ∀ᶠ x in 𝓝[<] q, 0 < slope (cdf μ) q x := h_lim.eventually (eventually_gt_nhds hf)
  obtain ⟨x, hx_pos, hx_lt⟩ := (h_ev.and (Ioo_mem_nhdsLT hlt)).exists
  rw [slope_def_field] at hx_pos
  have h_num_neg : cdf μ x - cdf μ q < 0 :=
    (div_pos_iff.mp hx_pos).resolve_left (fun ⟨_, hden⟩ ↦ not_lt_of_gt hx_lt.2 (by linarith)) |>.1
  have h_cdf_lt : cdf μ x < γ := by linarith
  have h_q_lt : x < populationQuantile μ γ := (lt_populationQuantile_iff μ hγ.1 hγ.2).mpr h_cdf_lt
  linarith [hx_lt.1]

/-- If `cdf μ` has a strictly positive derivative `f_q > 0` at `q` with `cdf μ q = γ` and
$\gamma \in (0, 1)$, then `HasStrictQuantileAt μ γ` holds. -/
theorem hasStrictQuantileAt_of_hasDerivAt_pos (μ : Measure ℝ) {γ q f_q : ℝ}
    (hγ : γ ∈ Set.Ioo 0 1) (hderiv : HasDerivAt (cdf μ) f_q q)
    (hf : 0 < f_q) (hq : cdf μ q = γ) : HasStrictQuantileAt μ γ := by
  have hq_eq : populationQuantile μ γ = q :=
    populationQuantile_eq_of_hasDerivAt_pos μ hγ hderiv hf hq
  intro ε hε
  refine ⟨cdf_populationQuantile_sub_lt μ hγ hε, ?_⟩
  rw [hq_eq]
  have h_ne : 𝓝[>] q ≤ 𝓝[≠] q := nhdsWithin_mono q fun _ hx ↦ ne_of_gt hx
  have h_lim : Tendsto (slope (cdf μ) q) (𝓝[>] q) (𝓝 f_q) := hderiv.tendsto_slope.mono_left h_ne
  have h_ev : ∀ᶠ x in 𝓝[>] q, 0 < slope (cdf μ) q x := h_lim.eventually (eventually_gt_nhds hf)
  obtain ⟨x, hx_pos, hx_mem⟩ := (h_ev.and (Ioo_mem_nhdsGT (by linarith : q < q + ε))).exists
  rw [slope_def_field] at hx_pos
  have h_num_pos : 0 < cdf μ x - cdf μ q :=
    (div_pos_iff.mp hx_pos).resolve_right (fun ⟨_, hden⟩ ↦ not_lt_of_gt hx_mem.1 (by linarith)) |>.1
  have h_lt : γ < cdf μ x := by linarith
  exact h_lt.trans_le (monotone_cdf μ hx_mem.2.le)

/-- **Strong consistency of sample quantiles under pairwise independence.**
For any pairwise independent, identically distributed sequence of real random variables
`Y : ℕ → Ω → ℝ` under a probability measure `P` and any interior quantile level
$\gamma \in (0, 1)$ satisfying `HasStrictQuantileAt (P.map (Y 0)) γ`,
$y_{(\lfloor \gamma N \rfloor)} \xrightarrow{\mathrm{a.s.}} q(\gamma)$ as $N \to \infty$. -/
theorem tendsto_sampleQuantile_ae_of_pairwise_indepFun {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (h_indep : Pairwise (fun i j ↦ Y i ⟂ᵢ[P] Y j))
    (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1)
    (h_strict : HasStrictQuantileAt (P.map (Y 0)) γ) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ sampleQuantile (fun j : Fin N ↦ Y j ω) γ) atTop
      (𝓝 (populationQuantile (P.map (Y 0)) γ)) := by
  let μ := P.map (Y 0)
  let q := populationQuantile μ γ
  have h_slln : ∀ x : ℝ, ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ (∑ i ∈ Finset.range N,
        (Set.Iic x).indicator (1 : ℝ → ℝ) (Y i ω)) / (N : ℝ)) atTop (𝓝 (cdf μ x)) := by
    intro x
    let g : ℝ → ℝ := (Set.Iic x).indicator (1 : ℝ → ℝ)
    have hg : Measurable g := measurable_const.indicator measurableSet_Iic
    let Z : ℕ → Ω → ℝ := fun j ω ↦ g (Y j ω)
    have hZ0_int : Integrable (Z 0) P :=
      Integrable.of_mem_Icc 0 1 (hg.comp_aemeasurable (h_ident 0).aemeasurable_fst)
        (ae_of_all _ fun ω ↦ ⟨Set.indicator_apply_nonneg fun _ ↦ zero_le_one,
          Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) (Y 0 ω)⟩)
    have hZ_indep : Pairwise (fun i j ↦ Z i ⟂ᵢ[P] Z j) := fun i j hij ↦ (h_indep hij).comp hg hg
    have hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P := fun j ↦ (h_ident j).comp hg
    have h_mean : P[Z 0] = cdf μ x :=
      integral_indicator_Iic_eq_cdf P (h_ident 0).aemeasurable_fst x
    simpa [Z, g, h_mean] using strong_law_ae_real Z hZ0_int hZ_indep hZ_ident
  have h_rat : ∀ᵐ ω ∂P, ∀ r : {r : ℚ // 0 < r},
      Tendsto (fun N : ℕ ↦ (∑ i ∈ Finset.range N,
        (Set.Iic (q - (r.1 : ℝ))).indicator (1 : ℝ → ℝ) (Y i ω)) / (N : ℝ))
        atTop (𝓝 (cdf μ (q - (r.1 : ℝ)))) ∧
      Tendsto (fun N : ℕ ↦ (∑ i ∈ Finset.range N,
        (Set.Iic (q + (r.1 : ℝ))).indicator (1 : ℝ → ℝ) (Y i ω)) / (N : ℝ))
        atTop (𝓝 (cdf μ (q + (r.1 : ℝ)))) :=
    ae_all_iff.mpr fun r ↦ (h_slln (q - (r.1 : ℝ))).and (h_slln (q + (r.1 : ℝ)))
  have h_floor_tendsto : Tendsto (fun N : ℕ ↦ (⌊γ * (N : ℝ)⌋₊ : ℝ) / (N : ℝ)) atTop (𝓝 γ) :=
    tendsto_floor_div_natCast hγ.1.le
  have h_floor_mem := eventually_floor_mem_of_mem_Ioo hγ
  filter_upwards [h_rat] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn hε
  obtain ⟨h_tend_sub, h_tend_add⟩ := hω ⟨r, Rat.cast_pos.mp hr0⟩
  obtain ⟨h_cdf_sub, h_cdf_add⟩ := h_strict (r : ℝ) hr0
  have h_ev_sub : ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ Finset.range N, (Set.Iic (q - (r : ℝ))).indicator (1 : ℝ → ℝ) (Y i ω)) / (N : ℝ) <
        (⌊γ * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) :=
    Tendsto.eventually_lt h_tend_sub h_floor_tendsto h_cdf_sub
  have h_ev_add : ∀ᶠ N : ℕ in atTop,
      (⌊γ * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) <
        (∑ i ∈ Finset.range N,
          (Set.Iic (q + (r : ℝ))).indicator (1 : ℝ → ℝ) (Y i ω)) / (N : ℝ) :=
    Tendsto.eventually_lt h_floor_tendsto h_tend_add h_cdf_add
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h_floor_mem.and (h_ev_sub.and h_ev_add))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hl_mem, hlt_sub, hlt_add⟩ := hN₀ N hN
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hl_mem.1 hl_mem.2)
  have h_sum_sub : (∑ j : Fin N, (Set.Iic (q - (r : ℝ))).indicator (1 : ℝ → ℝ) (Y j ω)) <
      (⌊γ * (N : ℝ)⌋₊ : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun i ↦ (Set.Iic (q - (r : ℝ))).indicator (1 : ℝ → ℝ) (Y i ω))]
    exact (div_lt_div_iff_of_pos_right hN_pos).mp hlt_sub
  have h_sum_add : (⌊γ * (N : ℝ)⌋₊ : ℝ) ≤
      ∑ j : Fin N, (Set.Iic (q + (r : ℝ))).indicator (1 : ℝ → ℝ) (Y j ω) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun i ↦ (Set.Iic (q + (r : ℝ))).indicator (1 : ℝ → ℝ) (Y i ω))]
    exact ((div_lt_div_iff_of_pos_right hN_pos).mp hlt_add).le
  have h_gt : q - (r : ℝ) < sampleQuantile (fun j : Fin N ↦ Y j ω) γ := by
    rw [sampleQuantile_apply]
    exact lt_of_not_ge ((sampleOrderStat_le_iff_sum_indicator _ hl_mem _).not.mpr h_sum_sub.not_ge)
  have h_le : sampleQuantile (fun j : Fin N ↦ Y j ω) γ ≤ q + (r : ℝ) :=
    (sampleOrderStat_le_iff_sum_indicator _ hl_mem _).mpr h_sum_add
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Strong consistency of sample quantiles for i.i.d. observations.**
For i.i.d. observations `Y : ℕ → Ω → ℝ` under `P` and any interior quantile level
$\gamma \in (0, 1)$ satisfying `HasStrictQuantileAt (P.map (Y 0)) γ`,
$y_{(\lfloor \gamma N \rfloor)} \xrightarrow{\mathrm{a.s.}} q(\gamma)$ as $N \to \infty$. -/
theorem tendsto_sampleQuantile_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (h_strict : HasStrictQuantileAt (P.map (Y 0)) γ) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ sampleQuantile (fun j : Fin N ↦ Y j ω) γ) atTop
      (𝓝 (populationQuantile (P.map (Y 0)) γ)) :=
  tendsto_sampleQuantile_ae_of_pairwise_indepFun P
    (fun _ _ hij ↦ h_indep.indepFun hij) h_ident hγ h_strict

/-- **Strong consistency of sample quantiles under connected support.**
For i.i.d. real observations `Y : ℕ → Ω → ℝ` under a probability measure `P` whose common marginal
`P.map (Y 0)` has connected topological support, the empirical quantile at every interior level
$\gamma \in (0, 1)$ converges almost surely to `populationQuantile (P.map (Y 0)) γ` as
$N \to \infty$. -/
theorem tendsto_sampleQuantile_ae_of_isConnected_support {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hconn : IsConnected (Measure.support (P.map (Y 0)))) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ sampleQuantile (fun j : Fin N ↦ Y j ω) γ) atTop
      (𝓝 (populationQuantile (P.map (Y 0)) γ)) := by
  have : IsProbabilityMeasure (P.map (Y 0)) :=
    ⟨by simp [Measure.map_apply_of_aemeasurable (h_ident 0).aemeasurable_fst MeasurableSet.univ]⟩
  exact tendsto_sampleQuantile_ae P h_indep h_ident hγ
    (hasStrictQuantileAt_of_isConnected_support (P.map (Y 0)) hconn hγ)

/-- **Almost sure convergence of the first-stage quantile compression vector (pairwise independent
form).** If `HasStrictQuantileAt (P.map (Y 0)) (quantileLevel n k)` holds for every
`k : Fin n`, then $\boldsymbol{h}_N(\boldsymbol{y}_N) \xrightarrow{\mathrm{a.s.}}
\boldsymbol{h}(\boldsymbol{\gamma}_n)$ in `EuclideanSpace ℝ (Fin n)`. -/
theorem tendsto_firstStageCompression_ae_of_pairwise_indepFun {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (n : ℕ)
    (h_indep : Pairwise (fun i j ↦ Y i ⟂ᵢ[P] Y j))
    (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (h_strict : ∀ k : Fin n, HasStrictQuantileAt (P.map (Y 0)) (quantileLevel n k)) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ firstStageCompression n (fun j : Fin N ↦ Y j ω)) atTop
      (𝓝 (targetQuantileVec n (P.map (Y 0)))) := by
  have h_all : ∀ᵐ ω ∂P, ∀ k : Fin n,
      Tendsto (fun N ↦ sampleQuantile (fun j : Fin N ↦ Y j ω) (quantileLevel n k)) atTop
        (𝓝 (populationQuantile (P.map (Y 0)) (quantileLevel n k))) :=
    ae_all_iff.mpr fun k ↦
      tendsto_sampleQuantile_ae_of_pairwise_indepFun P h_indep h_ident
        (quantileLevel_mem_Ioo n k) (h_strict k)
  filter_upwards [h_all] with ω hω
  exact ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.tendsto _).comp
    (tendsto_pi_nhds.mpr hω)

/-- **Almost sure convergence of the first-stage quantile compression vector.**
For i.i.d. observations `Y : ℕ → Ω → ℝ` under `P`, if `HasStrictQuantileAt (P.map (Y 0))
(quantileLevel n k)` holds for every `k : Fin n`, then
$\boldsymbol{h}_N(\boldsymbol{y}_N) \xrightarrow{\mathrm{a.s.}}
\boldsymbol{h}(\boldsymbol{\gamma}_n)$ in `EuclideanSpace ℝ (Fin n)`. -/
theorem tendsto_firstStageCompression_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (n : ℕ)
    (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (h_strict : ∀ k : Fin n, HasStrictQuantileAt (P.map (Y 0)) (quantileLevel n k)) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ firstStageCompression n (fun j : Fin N ↦ Y j ω)) atTop
      (𝓝 (targetQuantileVec n (P.map (Y 0)))) :=
  tendsto_firstStageCompression_ae_of_pairwise_indepFun P n
    (fun _ _ hij ↦ h_indep.indepFun hij) h_ident h_strict

/-- **Almost sure convergence of the first-stage quantile compression vector under connected
support.** For i.i.d. real observations `Y : ℕ → Ω → ℝ` under a probability measure `P` whose
common marginal `P.map (Y 0)` has connected topological support, `firstStageCompression n`
converges almost surely to `targetQuantileVec n (P.map (Y 0))` in `EuclideanSpace ℝ (Fin n)`. -/
theorem tendsto_firstStageCompression_ae_of_isConnected_support {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (n : ℕ)
    (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (hconn : IsConnected (Measure.support (P.map (Y 0)))) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ firstStageCompression n (fun j : Fin N ↦ Y j ω)) atTop
      (𝓝 (targetQuantileVec n (P.map (Y 0)))) := by
  have : IsProbabilityMeasure (P.map (Y 0)) :=
    ⟨by simp [Measure.map_apply_of_aemeasurable (h_ident 0).aemeasurable_fst MeasurableSet.univ]⟩
  exact tendsto_firstStageCompression_ae P n h_indep h_ident fun k ↦
    hasStrictQuantileAt_of_isConnected_support (P.map (Y 0)) hconn (quantileLevel_mem_Ioo n k)

/-! ### Section 3.3 Preliminaries: Empirical CDF, Exact Moments, and Quantile Variance -/

/-- Empirical cumulative distribution function
$F_N^{(\theta)}(x) = \frac{1}{N} \sum_{i=1}^N \mathbf{1}\{y_i \le x\}$ of `y : Fin N → ℝ`. -/
def tsEmpiricalCdf {N : ℕ} (y : Fin N → ℝ) (x : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (Set.Iic x).indicator (1 : ℝ → ℝ) (y i)
/-- Function-level unfolding of `tsEmpiricalCdf`. -/
theorem tsEmpiricalCdf_def {N : ℕ} (y : Fin N → ℝ) :
    tsEmpiricalCdf y =
      fun x : ℝ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (Set.Iic x).indicator (1 : ℝ → ℝ) (y i) := rfl
/-- Pointwise evaluation of `tsEmpiricalCdf`. -/
@[simp, grind =]
theorem tsEmpiricalCdf_apply {N : ℕ} (y : Fin N → ℝ) (x : ℝ) :
    tsEmpiricalCdf y x =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (Set.Iic x).indicator (1 : ℝ → ℝ) (y i) := rfl
/-- On an empty sample (`N = 0`), `tsEmpiricalCdf` evaluates to `0`. -/
theorem tsEmpiricalCdf_zero (y : Fin 0 → ℝ) (x : ℝ) : tsEmpiricalCdf y x = 0 := by
  simp [tsEmpiricalCdf]
/-- For `[NeZero N]`, `tsEmpiricalCdf y x` coincides with `empiricalCdfOfFintype y x`. -/
theorem tsEmpiricalCdf_eq_empiricalCdfOfFintype {N : ℕ} [NeZero N] (y : Fin N → ℝ) (x : ℝ) :
    tsEmpiricalCdf y x = empiricalCdfOfFintype y x := by
  rw [empiricalCdfOfFintype_apply, Fintype.card_fin, tsEmpiricalCdf_apply]
/-- Expression of `tsEmpiricalCdf` in terms of the count of observations at most `x`. -/
theorem tsEmpiricalCdf_eq_card_div {N : ℕ} (y : Fin N → ℝ) (x : ℝ) :
    tsEmpiricalCdf y x = (#{i : Fin N | y i ≤ x} : ℝ) / (N : ℝ) := by
  rw [tsEmpiricalCdf_apply, sum_indicator_Iic_eq_card, inv_mul_eq_div]
/-- `tsEmpiricalCdf` is nonnegative everywhere. -/
theorem tsEmpiricalCdf_nonneg {N : ℕ} (y : Fin N → ℝ) (x : ℝ) : 0 ≤ tsEmpiricalCdf y x := by
  rw [tsEmpiricalCdf_eq_card_div]; positivity
/-- `tsEmpiricalCdf` is bounded above by `1` everywhere. -/
theorem tsEmpiricalCdf_le_one {N : ℕ} (y : Fin N → ℝ) (x : ℝ) : tsEmpiricalCdf y x ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [tsEmpiricalCdf]
  · have : NeZero N := ⟨hN⟩
    rw [tsEmpiricalCdf_eq_empiricalCdfOfFintype]; exact empiricalCdfOfFintype_le_one y x
/-- `tsEmpiricalCdf y` is monotone nondecreasing on `ℝ`. -/
theorem monotone_tsEmpiricalCdf {N : ℕ} (y : Fin N → ℝ) : Monotone (tsEmpiricalCdf y) := by
  rcases eq_or_ne N 0 with rfl | hN
  · intro _ _ _; simp [tsEmpiricalCdf]
  · have : NeZero N := ⟨hN⟩
    intro a b hab
    rw [tsEmpiricalCdf_eq_empiricalCdfOfFintype, tsEmpiricalCdf_eq_empiricalCdfOfFintype]
    exact monotone_empiricalCdfOfFintype y hab
/-- Evaluating `tsEmpiricalCdf` at `x : ℝ` is Borel measurable in `y : Fin N → ℝ`. -/
@[fun_prop]
theorem measurable_tsEmpiricalCdf {N : ℕ} (x : ℝ) :
    Measurable (fun y : Fin N → ℝ ↦ tsEmpiricalCdf y x) := by
  simp_rw [tsEmpiricalCdf_apply]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i))
/-- Characterization of `1`-indexed sample order statistics via `tsEmpiricalCdf`. -/
theorem sampleOrderStat_le_iff_tsEmpiricalCdf {N : ℕ} (y : Fin N → ℝ) {l : ℕ}
    (hl : 0 < l ∧ l ≤ N) (x : ℝ) :
    sampleOrderStat y l ≤ x ↔ (l : ℝ) / (N : ℝ) ≤ tsEmpiricalCdf y x := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hl.1 hl.2)
  rw [sampleOrderStat_le_iff_sum_indicator y hl x, tsEmpiricalCdf_apply, div_eq_inv_mul,
    mul_le_mul_iff_right₀ (inv_pos.mpr hN_pos)]
/-- Characterization of the empirical $\gamma$-quantile via `tsEmpiricalCdf`. -/
theorem sampleQuantile_le_iff_tsEmpiricalCdf {N : ℕ} (y : Fin N → ℝ) {γ : ℝ}
    (hl : 0 < ⌊γ * (N : ℝ)⌋₊ ∧ ⌊γ * (N : ℝ)⌋₊ ≤ N) (x : ℝ) :
    sampleQuantile y γ ≤ x ↔ (⌊γ * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) ≤ tsEmpiricalCdf y x :=
  sampleOrderStat_le_iff_tsEmpiricalCdf y hl x
/-- Exact finite-sample unbiasedness of `tsEmpiricalCdf`: $\mathbb{E}[F_N(x)] = F_{Y_0}(x)$. -/
theorem integral_tsEmpiricalCdf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j, Measurable (Y j)) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (N : ℕ) [NeZero N] (x : ℝ) :
    (∫ ω, tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) x ∂P) = cdf (P.map (Y 0)) x := by
  have : IsProbabilityMeasure (P.map (Y 0)) :=
    ⟨by simp [Measure.map_apply_of_aemeasurable (hY 0).aemeasurable MeasurableSet.univ]⟩
  simp_rw [tsEmpiricalCdf_eq_empiricalCdfOfFintype]
  exact integral_empiricalCdfOfFintype (Q := P.map (Y 0)) (fun j : Fin N ↦ hY j)
    (fun j : Fin N ↦ (h_ident j).map_eq) x
/-- Exact finite-sample covariance of `tsEmpiricalCdf`:
$\mathrm{Cov}(F_N(s), F_N(t)) = (F_{Y_0}(\min(s, t)) - F_{Y_0}(s) F_{Y_0}(t)) / N$. -/
theorem covariance_tsEmpiricalCdf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j, Measurable (Y j)) (h_indep : Pairwise (fun i j ↦ Y i ⟂ᵢ[P] Y j))
    (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P) (N : ℕ) [NeZero N] (s t : ℝ) :
    cov[fun ω ↦ tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) s,
        fun ω ↦ tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) t; P] =
      (cdf (P.map (Y 0)) (min s t) - cdf (P.map (Y 0)) s * cdf (P.map (Y 0)) t) / (N : ℝ) := by
  have : IsProbabilityMeasure (P.map (Y 0)) :=
    ⟨by simp [Measure.map_apply_of_aemeasurable (hY 0).aemeasurable MeasurableSet.univ]⟩
  simp_rw [tsEmpiricalCdf_eq_empiricalCdfOfFintype]
  simpa only [Fintype.card_fin] using
    covariance_empiricalCdfOfFintype (Q := P.map (Y 0)) (fun j : Fin N ↦ hY j)
      (fun j : Fin N ↦ (h_ident j).map_eq) (fun i j hij ↦ h_indep (Fin.val_ne_of_ne hij)) s t
/-- Exact finite-sample variance of `tsEmpiricalCdf`:
$\mathrm{Var}(F_N(x)) = F_{Y_0}(x)(1 - F_{Y_0}(x)) / N$. -/
theorem variance_tsEmpiricalCdf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j, Measurable (Y j)) (h_indep : Pairwise (fun i j ↦ Y i ⟂ᵢ[P] Y j))
    (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P) (N : ℕ) [NeZero N] (x : ℝ) :
    Var[fun ω ↦ tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) x; P] =
      cdf (P.map (Y 0)) x * (1 - cdf (P.map (Y 0)) x) / (N : ℝ) := by
  have : IsProbabilityMeasure (P.map (Y 0)) :=
    ⟨by simp [Measure.map_apply_of_aemeasurable (hY 0).aemeasurable MeasurableSet.univ]⟩
  simp_rw [tsEmpiricalCdf_eq_empiricalCdfOfFintype]
  simpa only [Fintype.card_fin] using
    variance_empiricalCdfOfFintype (Q := P.map (Y 0)) (fun j : Fin N ↦ hY j)
      (fun j : Fin N ↦ (h_ident j).map_eq) (fun i j hij ↦ h_indep (Fin.val_ne_of_ne hij)) x

/-- Asymptotic variance $\frac{\gamma(1 - \gamma)}{f_q^2}$ of the sample $\gamma$-quantile. -/
def quantileAsymptoticVar (γ f_q : ℝ) : ℝ := γ * (1 - γ) / f_q ^ 2
/-- Function-level unfolding of `quantileAsymptoticVar`. -/
theorem quantileAsymptoticVar_def :
    quantileAsymptoticVar = fun γ f_q : ℝ ↦ γ * (1 - γ) / f_q ^ 2 := rfl
/-- Pointwise evaluation of `quantileAsymptoticVar`. -/
@[simp, grind =]
theorem quantileAsymptoticVar_apply (γ f_q : ℝ) :
    quantileAsymptoticVar γ f_q = γ * (1 - γ) / f_q ^ 2 := rfl
/-- For $\gamma \in [0, 1]$, `quantileAsymptoticVar γ f_q` is nonnegative. -/
theorem quantileAsymptoticVar_nonneg {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1) (f_q : ℝ) :
    0 ≤ quantileAsymptoticVar γ f_q :=
  div_nonneg (mul_nonneg hγ.1 (sub_nonneg.mpr hγ.2)) (sq_nonneg f_q)
/-- For $\gamma \in (0, 1)$ and $f_q \ne 0$, `quantileAsymptoticVar γ f_q` is strictly positive. -/
theorem quantileAsymptoticVar_pos {γ f_q : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hf_q : f_q ≠ 0) :
    0 < quantileAsymptoticVar γ f_q :=
  div_pos (mul_pos hγ.1 (sub_pos.mpr hγ.2)) (sq_pos_of_ne_zero hf_q)
/-- Nonnegative-real packaging `ℝ≥0` of `quantileAsymptoticVar γ f_q`. -/
def quantileAsymptoticNNVar (γ f_q : ℝ) : ℝ≥0 :=
  ⟨max 0 (quantileAsymptoticVar γ f_q), le_max_left _ _⟩
/-- Unfolding of `quantileAsymptoticNNVar`. -/
theorem quantileAsymptoticNNVar_def (γ f_q : ℝ) :
    quantileAsymptoticNNVar γ f_q = ⟨max 0 (quantileAsymptoticVar γ f_q), le_max_left _ _⟩ := rfl
/-- For $\gamma \in [0, 1]$, `quantileAsymptoticNNVar γ f_q` coerces to
`quantileAsymptoticVar γ f_q`. -/
@[simp]
theorem coe_quantileAsymptoticNNVar_of_mem_Icc {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1) (f_q : ℝ) :
    (quantileAsymptoticNNVar γ f_q : ℝ) = quantileAsymptoticVar γ f_q :=
  max_eq_right (quantileAsymptoticVar_nonneg hγ f_q)
/-- For $\gamma \in (0, 1)$ and $f_q \ne 0$, `quantileAsymptoticNNVar γ f_q` is strictly
positive. -/
theorem quantileAsymptoticNNVar_pos {γ f_q : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hf_q : f_q ≠ 0) :
    0 < quantileAsymptoticNNVar γ f_q := by
  rw [← NNReal.coe_pos, coe_quantileAsymptoticNNVar_of_mem_Icc ⟨hγ.1.le, hγ.2.le⟩]
  exact quantileAsymptoticVar_pos hγ hf_q

end Papers.arxiv_2508_18201

end
