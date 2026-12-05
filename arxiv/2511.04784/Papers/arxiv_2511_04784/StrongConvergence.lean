module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Maleki Almani, "Insights into
   Tail-Based and Order Statistics", arXiv:2511.04784, https://arxiv.org/abs/2511.04784.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2511_04784.Defs

import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi

/-!
# Strong Convergence of Empirical Quantiles, Tail Means, and Quantile Contributions

Almost-sure and in-probability limit theorems for sample quantiles, upper order-statistic tail
means, empirical indicator tail means, and sample quantile contributions of independent and
identically distributed real random variables for Hamidreza Maleki Almani, *Insights into
Tail-Based and Order Statistics* (`arXiv:2511.04784`), proved in Lean with standard Lean axioms.

Rather than requiring an everywhere-existing locally bounded Lebesgue density or strict monotonicity
of the cumulative distribution function at the $p$-quantile, we establish:
1. A distribution-free plateau quantile bracket showing that for every Borel probability measure
   $\mu$ on $\mathbb{R}$ and every $p \in (0, 1)$, the empirical $p$-quantile $Q_n(p)$ almost surely
   eventually lies in $(\mu.\mathrm{quantile}(p) - \varepsilon, \mu.\mathrm{upperQuantile}(p) +
   \varepsilon)$, yielding almost-sure and in-measure convergence to $\mu.\mathrm{quantile}(p)$
   whenever the $p$-level plateau is a singleton.
2. Asymptotic almost-sure equivalence $|U_n(p) - V_n(p)| \to 0$ between the empirical indicator tail
   mean $U_n(p)$ and the population-threshold tail mean $V_n(p)$ for every atomless Borel
   probability measure $\mu$ on $\mathbb{R}$ (`NullSingletonClass μ`), even when $\mu$ has a flat
   zero-density plateau at level $p$ or lacks a finite global mean.
3. Strong consistency of $U_n(p)$ and the order-statistic tail mean toward `tailMoment μ
   (μ.quantile p)` under upper-tail integrability `IntegrableOn id (Set.Ici (μ.quantile p)) μ`,
   strong consistency of the quantile contribution $\Lambda_n(p)$ toward `tailMoment μ
   (μ.quantile p) / ∫ x, x ∂μ` when $\mathbb{E}[X_1] \ne 0$, and an explicit evaluation on
   heavy-tailed Pareto i.i.d. sequences recovering the $(1 - p)^{(r - 1) / r}$ power law.

## Main declarations

* `Papers.«arxiv-2511.04784».eventually_sampleQuantile_mem_Ioo_ae`,
  `Papers.«arxiv-2511.04784».ae_forall_eventually_sampleQuantile_mem_Ioo`,
  `Papers.«arxiv-2511.04784».quantile_eq_upperQuantile_of_lt_cdf_add`,
  `Papers.«arxiv-2511.04784».tendsto_sampleQuantile_ae_of_quantile_eq_upperQuantile`,
  `Papers.«arxiv-2511.04784».tendsto_sampleQuantile_ae`,
  `Papers.«arxiv-2511.04784».tendstoInMeasure_sampleQuantile_of_quantile_eq_upperQuantile`,
  `Papers.«arxiv-2511.04784».tendstoInMeasure_sampleQuantile`: general plateau bracketing and
  almost-sure / in-probability convergence of `sampleQuantile`.
* `Papers.«arxiv-2511.04784».tendsto_abs_empiricalTailMean_sub_populationTailMean_ae`,
  `Papers.«arxiv-2511.04784».tendsto_empiricalTailMean_sub_populationTailMean_ae`: almost-sure
  asymptotic equivalence of `empiricalTailMean` and `populationTailMean` for atomless laws.
* `Papers.«arxiv-2511.04784».tendsto_populationTailMean_ae`,
  `Papers.«arxiv-2511.04784».tendsto_empiricalTailMean_ae`,
  `Papers.«arxiv-2511.04784».tendsto_empiricalTailMean_ae_of_integrable`,
  `Papers.«arxiv-2511.04784».ae_forall_orderStatTailMean_eq_empiricalTailMean`,
  `Papers.«arxiv-2511.04784».tendsto_orderStatTailMean_ae`,
  `Papers.«arxiv-2511.04784».tendsto_orderStatTailMean_ae_of_integrable`,
  `Papers.«arxiv-2511.04784».tendstoInMeasure_empiricalTailMean`,
  `Papers.«arxiv-2511.04784».tendstoInMeasure_orderStatTailMean`: strong law and convergence in
  measure for empirical and order-statistic tail means.
* `Papers.«arxiv-2511.04784».tendsto_sampleMean_ae`,
  `Papers.«arxiv-2511.04784».tendstoInMeasure_sampleMean`,
  `Papers.«arxiv-2511.04784».ae_forall_quantileContribution_eq_empiricalTailMean_div_sampleMean`,
  `Papers.«arxiv-2511.04784».tendsto_empiricalTailMean_div_sampleMean_ae`,
  `Papers.«arxiv-2511.04784».tendsto_quantileContribution_ae`,
  `Papers.«arxiv-2511.04784».tendstoInMeasure_quantileContribution`: strong consistency and
  convergence in measure of `quantileContribution`.
* `Papers.«arxiv-2511.04784».quantile_paretoMeasure`,
  `Papers.«arxiv-2511.04784».tailMoment_quantile_paretoMeasure`,
  `Papers.«arxiv-2511.04784».tendsto_quantileContribution_paretoMeasure_infinitePi_ae`: closed-form
  heavy-tailed Pareto quantile contribution limit $(1 - p)^{(r - 1) / r}$ on the canonical countable
  product space.

## Source correspondence

From `Ptail.tex` (`arXiv:2511.04784`, Section 4, lines 572–685):
* Equation `(4.2)` `\eqref{eq: Qnq}`: `eventually_sampleQuantile_mem_Ioo_ae`,
  `tendsto_sampleQuantile_ae_of_quantile_eq_upperQuantile`, `tendsto_sampleQuantile_ae`,
  `tendstoInMeasure_sampleQuantile`.
* Lemma 4.1 (`\label{lmm: topfrac}`): `tendsto_populationTailMean_ae`,
  `tendsto_empiricalTailMean_ae`, `tendsto_orderStatTailMean_ae`.
* Corollary 4.2 (`\label{cor: UVas}`): `tendsto_abs_empiricalTailMean_sub_populationTailMean_ae`,
  `tendsto_empiricalTailMean_sub_populationTailMean_ae`.
* Equation `(4.6)` `\eqref{eq: LQn}` and Theorem 4.3 (`\label{thm: LambdaConverg}`):
  `ae_forall_quantileContribution_eq_empiricalTailMean_div_sampleMean`,
  `tendsto_empiricalTailMean_div_sampleMean_ae`, `tendsto_quantileContribution_ae`,
  `tendstoInMeasure_quantileContribution`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2511_04784

/-! ### 1. Strong Law Helpers and General Plateau Quantile Bracketing -/

private lemma strong_law_comp_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f μ) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ ↦ (∑ i : Fin n, f (X i ω)) / (n : ℝ))
      Filter.atTop (nhds (∫ x, f x ∂μ)) := by
  let Y : ℕ → Ω → ℝ := fun i ↦ f ∘ X i
  have hY_int : Integrable (Y 0) P := (hlaw 0).integrable_comp hf_int
  have hY_indep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (Y i) (Y j) P :=
    fun _ _ hij ↦ (hindep.indepFun hij).comp hf_meas hf_meas
  have hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) P P :=
    fun i ↦ ((hlaw i).identDistrib (hlaw 0)).comp hf_meas
  have hslln := ProbabilityTheory.strong_law_ae_real Y hY_int hY_indep hY_ident
  have hmean : P[Y 0] = ∫ x, f x ∂μ := (hlaw 0).integral_comp hf_int.aestronglyMeasurable
  rw [hmean] at hslln
  refine hslln.mono fun ω hω ↦ hω.congr fun n ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (X i ω)) n]
  rfl

private lemma strong_law_indicator_Iic_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) (t : ℝ) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ (∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω)) / (n : ℝ))
      Filter.atTop (nhds (ProbabilityTheory.cdf μ t)) := by
  have hint : Integrable ((Set.Iic t).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hmeas : Measurable ((Set.Iic t).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  have hint_eq : ∫ x, (Set.Iic t).indicator (1 : ℝ → ℝ) x ∂μ = ProbabilityTheory.cdf μ t := by
    rw [integral_indicator_one measurableSet_Iic, ← ProbabilityTheory.cdf_eq_real]
  simpa only [hint_eq] using strong_law_comp_ae hindep hlaw hmeas hint

private lemma sum_indicator_Iic_eq_card_filter {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    (∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i)) =
      ((Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card : ℝ) := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : x i ≤ t <;> simp [hi]

private lemma aemeasurable_prefix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) (n : ℕ) :
    AEMeasurable (fun ω (i : Fin n) ↦ X i ω) P :=
  AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable

/-- Distribution-free plateau bracket for empirical quantiles: for any Borel probability measure
$\mu$ on $\mathbb{R}$, any interior quantile level $p \in (0, 1)$, any $\varepsilon > 0$, and any
i.i.d. sequence $(X_i)_{i \in \mathbb{N}}$ with common law $\mu$, the sample $p$-quantile almost
surely eventually lies in $(\mu.\mathrm{quantile}(p) - \varepsilon, \mu.\mathrm{upperQuantile}(p) +
\varepsilon)$. -/
theorem eventually_sampleQuantile_mem_Ioo_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in Filter.atTop,
      μ.quantile p - ε < sampleQuantile p (fun i : Fin n ↦ X i ω) ∧
        sampleQuantile p (fun i : Fin n ↦ X i ω) < μ.upperQuantile p + ε := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let a : ℝ := μ.quantile p - ε
  let b : ℝ := μ.upperQuantile p + ε / 2
  have ha_cdf : ProbabilityTheory.cdf μ a < p :=
    (μ.lt_quantile_iff hp.1 hp.2).mp (by dsimp [a]; linarith)
  have hb_cdf : p < ProbabilityTheory.cdf μ b :=
    μ.lt_cdf_of_upperQuantile_lt hp.2 (by dsimp [b]; linarith)
  filter_upwards [strong_law_indicator_Iic_ae hindep hlaw a,
    strong_law_indicator_Iic_ae hindep hlaw b] with ω hω_a hω_b
  filter_upwards [eventually_ge_atTop 1,
    hω_a.eventually (Iio_mem_nhds ha_cdf),
    hω_b.eventually (Ioi_mem_nhds hb_cdf)] with n hn1 hna hnb
  let _ : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let k : Fin n := ⟨⌈(n : ℝ) * p⌉₊ - 1, ceil_mul_sub_one_lt hp.1 hp.2.le⟩
  have hk1 : 1 ≤ ⌈(n : ℝ) * p⌉₊ := one_le_ceil_mul hp.1
  rw [sampleQuantile_eq_orderStatistic hp.1 hp.2.le]
  refine ⟨?_, ?_⟩
  · rw [sum_indicator_Iic_eq_card_filter, div_lt_iff₀ hn_pos, mul_comm p] at hna
    have hcard_lt : (Finset.univ.filter fun i : Fin n ↦ X i ω ≤ a).card < ⌈(n : ℝ) * p⌉₊ := by
      exact_mod_cast hna.trans_le (Nat.le_ceil ((n : ℝ) * p))
    have hnot_lt : ¬ (k : ℕ) < (Finset.univ.filter fun i : Fin n ↦ X i ω ≤ a).card := by
      change ¬ ⌈(n : ℝ) * p⌉₊ - 1 < _; omega
    exact not_le.mp fun hle ↦ hnot_lt ((TauCeti.orderStatistic_le_iff k _ a).mp hle)
  · rw [sum_indicator_Iic_eq_card_filter, lt_div_iff₀ hn_pos, mul_comm p] at hnb
    have hceil_le : ⌈(n : ℝ) * p⌉₊ ≤ (Finset.univ.filter fun i : Fin n ↦ X i ω ≤ b).card :=
      Nat.ceil_le.mpr hnb.le
    have hk_lt : (k : ℕ) < (Finset.univ.filter fun i : Fin n ↦ X i ω ≤ b).card := by
      change ⌈(n : ℝ) * p⌉₊ - 1 < _; omega
    have hle_b : TauCeti.orderStatistic k (fun i : Fin n ↦ X i ω) ≤ b :=
      (TauCeti.orderStatistic_le_iff k _ b).mpr hk_lt
    exact hle_b.trans_lt (by dsimp [b]; linarith)

/-- Uniform-in-$\varepsilon$ almost-sure plateau bracket: on a single full-measure event, for every
$\varepsilon > 0$ the empirical $p$-quantile eventually lies in
$(\mu.\mathrm{quantile}(p) - \varepsilon, \mu.\mathrm{upperQuantile}(p) + \varepsilon)$. -/
theorem ae_forall_eventually_sampleQuantile_mem_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      μ.quantile p - ε < sampleQuantile p (fun i : Fin n ↦ X i ω) ∧
        sampleQuantile p (fun i : Fin n ↦ X i ω) < μ.upperQuantile p + ε := by
  have hseq : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in Filter.atTop,
      μ.quantile p - 1 / ((k : ℝ) + 1) < sampleQuantile p (fun i : Fin n ↦ X i ω) ∧
        sampleQuantile p (fun i : Fin n ↦ X i ω) < μ.upperQuantile p + 1 / ((k : ℝ) + 1) :=
    fun k ↦ eventually_sampleQuantile_mem_Ioo_ae hp hindep hlaw (by positivity)
  filter_upwards [ae_all_iff.mpr hseq] with ω hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk_lt : 1 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
    linarith
  exact (hω k).mono fun n hn ↦ ⟨by linarith [hn.1], by linarith [hn.2]⟩

/-- If the cumulative distribution function strictly exceeds $p \in (0, 1)$ at every point strictly
to the right of $\mu.\mathrm{quantile}(p)$, then the lower and upper $p$-quantiles coincide. -/
theorem quantile_eq_upperQuantile_of_lt_cdf_add {μ : Measure ℝ} {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε)) :
    μ.quantile p = μ.upperQuantile p :=
  le_antisymm (μ.quantile_le_upperQuantile hp.1 hp.2)
    (le_of_forall_pos_le_add fun ε hε ↦ μ.upperQuantile_le_of_lt_cdf hp.1 (huniq ε hε))

/-- Almost-sure convergence of the empirical $p$-quantile to $\mu.\mathrm{quantile}(p)$ whenever the
lower and upper $p$-quantiles of $\mu$ coincide (no continuity of `cdf μ` at $q_p$ required). -/
theorem tendsto_sampleQuantile_ae_of_quantile_eq_upperQuantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hq : μ.quantile p = μ.upperQuantile p) {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ ↦ sampleQuantile p (fun i : Fin n ↦ X i ω))
      Filter.atTop (nhds (μ.quantile p)) := by
  filter_upwards [ae_forall_eventually_sampleQuantile_mem_Ioo hp hindep hlaw] with ω hω
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · exact (hω (μ.quantile p - a) (sub_pos.mpr ha)).mono fun _ hn ↦ by linarith [hn.1]
  · exact (hω (b - μ.quantile p) (sub_pos.mpr hb)).mono fun _ hn ↦ by linarith [hn.2, hq]

/-- Almost-sure convergence of the empirical $p$-quantile to $\mu.\mathrm{quantile}(p)$ when
`cdf μ` strictly exceeds $p$ immediately to the right of $\mu.\mathrm{quantile}(p)$. -/
theorem tendsto_sampleQuantile_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ ↦ sampleQuantile p (fun i : Fin n ↦ X i ω))
      Filter.atTop (nhds (μ.quantile p)) :=
  tendsto_sampleQuantile_ae_of_quantile_eq_upperQuantile hp
    (quantile_eq_upperQuantile_of_lt_cdf_add hp huniq) hindep hlaw

/-- Convergence in probability (`TendstoInMeasure`) of the empirical $p$-quantile to
$\mu.\mathrm{quantile}(p)$ whenever $\mu.\mathrm{quantile}(p) = \mu.\mathrm{upperQuantile}(p)$. -/
theorem tendstoInMeasure_sampleQuantile_of_quantile_eq_upperQuantile {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : μ.quantile p = μ.upperQuantile p)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ sampleQuantile p (fun i : Fin n ↦ X i ω))
      Filter.atTop (fun _ ↦ μ.quantile p) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine MeasureTheory.tendstoInMeasure_of_tendsto_ae
    (fun n ↦ ((measurable_sampleQuantile p).comp_aemeasurable
      (aemeasurable_prefix hlaw n)).aestronglyMeasurable)
    (tendsto_sampleQuantile_ae_of_quantile_eq_upperQuantile hp hq hindep hlaw)

/-- Convergence in probability (`TendstoInMeasure`) of the empirical $p$-quantile to
$\mu.\mathrm{quantile}(p)$ when `cdf μ` strictly exceeds $p$ immediately to the right of
$\mu.\mathrm{quantile}(p)$. -/
theorem tendstoInMeasure_sampleQuantile {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ sampleQuantile p (fun i : Fin n ↦ X i ω))
      Filter.atTop (fun _ ↦ μ.quantile p) :=
  tendstoInMeasure_sampleQuantile_of_quantile_eq_upperQuantile hp
    (quantile_eq_upperQuantile_of_lt_cdf_add hp huniq) hindep hlaw

/-! ### 2. Asymptotic Equivalence of Empirical and Population Tail Means -/

private lemma abs_indicator_Ici_sub_le_indicator_Ioo {q_lo q_hi Q δ : ℝ} (hq : q_lo ≤ q_hi)
    (hδ : 0 < δ) (hlo : q_lo - δ < Q) (hhi : Q < q_hi + δ) (x : ℝ) :
    |(Set.Ici Q).indicator id x - (Set.Ici q_lo).indicator id x| ≤
      (Set.Ioo (q_lo - δ) (q_hi + δ)).indicator (fun t ↦ |t|) x := by
  by_cases hxQ : Q ≤ x
  · by_cases hxq : q_lo ≤ x
    · rw [indicator_of_mem (mem_Ici.mpr hxQ), indicator_of_mem (mem_Ici.mpr hxq), sub_self,
        abs_zero]
      exact Set.indicator_apply_nonneg fun _ ↦ abs_nonneg _
    · have hx_lt : x < q_lo := not_le.mp hxq
      have hmem : x ∈ Set.Ioo (q_lo - δ) (q_hi + δ) := ⟨by linarith, by linarith⟩
      simp [hxQ, hxq, hmem]
  · by_cases hxq : q_lo ≤ x
    · have hx_lt : x < Q := not_le.mp hxQ
      have hmem : x ∈ Set.Ioo (q_lo - δ) (q_hi + δ) := ⟨by linarith, by linarith⟩
      simp [hxQ, hxq, hmem]
    · rw [indicator_of_notMem (by simpa using hxQ), indicator_of_notMem (by simpa using hxq),
        sub_self, abs_zero]
      exact Set.indicator_apply_nonneg fun _ ↦ abs_nonneg _

private lemma abs_empiricalTailMean_sub_populationTailMean_le {n : ℕ} {p q_lo q_hi δ : ℝ}
    {x : Fin n → ℝ} (hq : q_lo ≤ q_hi) (hδ : 0 < δ) (hlo : q_lo - δ < sampleQuantile p x)
    (hhi : sampleQuantile p x < q_hi + δ) :
    |empiricalTailMean p x - populationTailMean q_lo x| ≤
      (∑ i : Fin n, (Set.Ioo (q_lo - δ) (q_hi + δ)).indicator (fun t ↦ |t|) (x i)) / (n : ℝ) := by
  have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  rw [empiricalTailMean_apply, populationTailMean_apply, ← sub_div, ← Finset.sum_sub_distrib,
    abs_div, hn_abs]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ abs_indicator_Ici_sub_le_indicator_Ioo hq hδ hlo hhi (x i))

private lemma norm_indicator_Ioo_abs_le (a b x : ℝ) :
    ‖(Set.Ioo a b).indicator (fun t ↦ |t|) x‖ ≤ max |a| |b| := by
  by_cases hx : x ∈ Set.Ioo a b
  · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_abs]
    rcases le_or_gt 0 x with hx0 | hx0
    · exact (abs_of_nonneg hx0).trans_le
        ((hx.2.le.trans (le_abs_self b)).trans (le_max_right |a| |b|))
    · rw [abs_of_neg hx0]
      have hna : -x ≤ |a| := (neg_le_neg hx.1.le).trans (neg_le_abs a)
      exact hna.trans (le_max_left |a| |b|)
  · rw [indicator_of_notMem hx, norm_zero]
    exact (abs_nonneg a).trans (le_max_left |a| |b|)

private lemma integrable_indicator_Ioo_abs {μ : Measure ℝ} [IsFiniteMeasure μ] (a b : ℝ) :
    Integrable ((Set.Ioo a b).indicator (fun t : ℝ ↦ |t|)) μ :=
  (integrable_const (max |a| |b|)).mono'
    (continuous_abs.measurable.indicator measurableSet_Ioo).aestronglyMeasurable
    (Eventually.of_forall (norm_indicator_Ioo_abs_le a b))

private lemma measure_Icc_quantile_upperQuantile_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    μ (Set.Icc (μ.quantile p) (μ.upperQuantile p)) = 0 := by
  have hqp : ProbabilityTheory.cdf μ (μ.quantile p) = p := μ.cdf_quantile_of_noAtoms hp.1 hp.2
  have hIoo : μ (Set.Ioo (μ.quantile p) (μ.upperQuantile p)) = 0 := by
    refine μ.measure_Ioo_eq_zero_of_cdf_eq fun z hz ↦ ?_
    have hge : p ≤ ProbabilityTheory.cdf μ z := (μ.quantile_le_iff hp.1 hp.2).mp hz.1.le
    have hle : ProbabilityTheory.cdf μ z ≤ p :=
      le_of_not_gt fun hgt ↦ (μ.upperQuantile_le_of_lt_cdf hp.1 hgt).not_gt hz.2
    exact (le_antisymm hle hge).trans hqp.symm
  have hsub : Set.Icc (μ.quantile p) (μ.upperQuantile p) ⊆
      Set.Ioo (μ.quantile p) (μ.upperQuantile p) ∪ ({μ.quantile p} ∪ {μ.upperQuantile p}) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨hgt, hlt⟩
  exact measure_mono_null hsub
    (measure_union_null hIoo (measure_union_null (measure_singleton _) (measure_singleton _)))

private lemma tendsto_integral_indicator_Ioo_abs (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Filter.Tendsto
      (fun k : ℕ ↦ ∫ x,
        (Set.Ioo (μ.quantile p - 1 / ((k : ℝ) + 1))
          (μ.upperQuantile p + 1 / ((k : ℝ) + 1))).indicator (fun t ↦ |t|) x ∂μ)
      Filter.atTop (nhds 0) := by
  let q_lo : ℝ := μ.quantile p
  let q_hi : ℝ := μ.upperQuantile p
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let F : ℕ → ℝ → ℝ := fun k x ↦ (Set.Ioo (q_lo - δ k) (q_hi + δ k)).indicator (fun t ↦ |t|) x
  let B : ℝ := max |q_lo - 1| |q_hi + 1|
  have hae_notMem : ∀ᵐ x ∂μ, x ∉ Set.Icc q_lo q_hi := by
    have hset : {x : ℝ | ¬ x ∉ Set.Icc q_lo q_hi} = Set.Icc q_lo q_hi := by ext x; simp
    rw [ae_iff, hset]
    exact measure_Icc_quantile_upperQuantile_eq_zero μ hp
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ∫ x, F k x ∂μ) Filter.atTop
      (nhds (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun k ↦ (continuous_abs.measurable.indicator measurableSet_Ioo).aestronglyMeasurable)
      (integrable_const B) (fun k ↦ Eventually.of_forall fun x ↦ ?_) (hae_notMem.mono fun x hx ↦ ?_)
    · have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hδ_le : δ k ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      by_cases hmem : x ∈ Set.Ioo (q_lo - δ k) (q_hi + δ k)
      · have hmem1 : x ∈ Set.Ioo (q_lo - 1) (q_hi + 1) :=
          ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        simpa [F, B, indicator_of_mem hmem, indicator_of_mem hmem1] using
          norm_indicator_Ioo_abs_le (q_lo - 1) (q_hi + 1) x
      · simp [F, B, indicator_of_notMem hmem, (abs_nonneg (q_lo - 1)).trans (le_max_left _ _)]
    · refine tendsto_const_nhds.congr' ?_
      rcases lt_or_ge x q_lo with hlt | hge
      · obtain ⟨K, hK⟩ := exists_nat_gt (1 / (q_lo - x))
        filter_upwards [eventually_ge_atTop K] with k hk
        have hδ_lt : δ k < q_lo - x := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < (K : ℝ) * (q_lo - x) := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hK
          have h2 : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
          nlinarith [sub_pos.mpr hlt]
        have hnot : x ∉ Set.Ioo (q_lo - δ k) (q_hi + δ k) := fun hm ↦ by linarith [hm.1]
        exact (indicator_of_notMem hnot _).symm
      · have hgt : q_hi < x := lt_of_not_ge fun hle ↦ hx ⟨hge, hle⟩
        obtain ⟨K, hK⟩ := exists_nat_gt (1 / (x - q_hi))
        filter_upwards [eventually_ge_atTop K] with k hk
        have hδ_lt : δ k < x - q_hi := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < (K : ℝ) * (x - q_hi) := (div_lt_iff₀ (sub_pos.mpr hgt)).mp hK
          have h2 : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
          nlinarith [sub_pos.mpr hgt]
        have hnot : x ∉ Set.Ioo (q_lo - δ k) (q_hi + δ k) := fun hm ↦ by linarith [hm.2]
        exact (indicator_of_notMem hnot _).symm
  simpa only [integral_zero] using hlim

/-- Asymptotic almost-sure equivalence of the empirical indicator tail mean and the population
tail mean: for any atomless Borel probability measure $\mu$ on $\mathbb{R}$ and any $p \in (0, 1)$,
$|U_n(p) - V_n(p)| \to 0$ almost surely as $n \to \infty$, without requiring bounded densities,
strict quantile uniqueness, or a finite global mean. -/
theorem tendsto_abs_empiricalTailMean_sub_populationTailMean_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ |empiricalTailMean p (fun i : Fin n ↦ X i ω) -
        populationTailMean (μ.quantile p) (fun i : Fin n ↦ X i ω)|)
      Filter.atTop (nhds 0) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let q_lo : ℝ := μ.quantile p
  let q_hi : ℝ := μ.upperQuantile p
  have hq : q_lo ≤ q_hi := μ.quantile_le_upperQuantile hp.1 hp.2
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let F : ℕ → ℝ → ℝ := fun k x ↦ (Set.Ioo (q_lo - δ k) (q_hi + δ k)).indicator (fun t ↦ |t|) x
  let I : ℕ → ℝ := fun k ↦ ∫ x, F k x ∂μ
  have hI_lim : Filter.Tendsto I Filter.atTop (nhds 0) :=
    tendsto_integral_indicator_Ioo_abs μ hp
  have hbrack : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in Filter.atTop,
      q_lo - δ k < sampleQuantile p (fun i : Fin n ↦ X i ω) ∧
        sampleQuantile p (fun i : Fin n ↦ X i ω) < q_hi + δ k :=
    fun k ↦ eventually_sampleQuantile_mem_Ioo_ae hp hindep hlaw (by dsimp [δ]; positivity)
  have hslln : ∀ k : ℕ, ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ (∑ i : Fin n, F k (X i ω)) / (n : ℝ)) Filter.atTop (nhds (I k)) :=
    fun k ↦ strong_law_comp_ae hindep hlaw
      (continuous_abs.measurable.indicator measurableSet_Ioo)
      (integrable_indicator_Ioo_abs (q_lo - δ k) (q_hi + δ k))
  filter_upwards [ae_all_iff.mpr hbrack, ae_all_iff.mpr hslln] with ω hω_brack hω_slln
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le (abs_nonneg _),
    fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := (hI_lim.eventually (Iio_mem_nhds (half_pos hε))).exists
  have hk_lt : I k < ε := by linarith
  have hδ_pos : 0 < δ k := by dsimp [δ]; positivity
  filter_upwards [hω_brack k, (hω_slln k).eventually (Iio_mem_nhds hk_lt)] with n hn_brack hn_slln
  exact (abs_empiricalTailMean_sub_populationTailMean_le hq hδ_pos hn_brack.1 hn_brack.2).trans_lt
    hn_slln

/-- Signed almost-sure difference form of the equivalence between `empiricalTailMean` and
`populationTailMean` for atomless Borel probability laws. -/
theorem tendsto_empiricalTailMean_sub_populationTailMean_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ empiricalTailMean p (fun i : Fin n ↦ X i ω) -
        populationTailMean (μ.quantile p) (fun i : Fin n ↦ X i ω))
      Filter.atTop (nhds 0) := by
  filter_upwards [tendsto_abs_empiricalTailMean_sub_populationTailMean_ae hp hindep hlaw] with ω hω
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hω)

/-! ### 3. Strong Consistency of Empirical and Order-Statistic Tail Means -/

/-- Strong law of large numbers for `populationTailMean` above any fixed threshold $q \in
\mathbb{R}$ under upper-tail integrability `IntegrableOn id (Set.Ici q) μ`. -/
theorem tendsto_populationTailMean_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {q : ℝ} (hq : IntegrableOn id (Set.Ici q) μ)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ populationTailMean q (fun i : Fin n ↦ X i ω))
      Filter.atTop (nhds (tailMoment μ q)) := by
  have hint : Integrable ((Set.Ici q).indicator id) μ :=
    (integrable_indicator_iff measurableSet_Ici).mpr hq
  have hslln := strong_law_comp_ae hindep hlaw (measurable_id.indicator measurableSet_Ici) hint
  rw [← tailMoment_apply] at hslln
  exact hslln.mono fun ω hω ↦ hω.congr fun n ↦ (populationTailMean_apply q _).symm

/-- Strong consistency of the empirical indicator tail mean: for an atomless Borel probability
measure $\mu$ on $\mathbb{R}$, $p \in (0, 1)$, and upper-tail integrability
`IntegrableOn id (Set.Ici (μ.quantile p)) μ`, `empiricalTailMean p` converges almost surely to
`tailMoment μ (μ.quantile p)`. -/
theorem tendsto_empiricalTailMean_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h1 : IntegrableOn id (Set.Ici (μ.quantile p)) μ)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ empiricalTailMean p (fun i : Fin n ↦ X i ω))
      Filter.atTop (nhds (tailMoment μ (μ.quantile p))) := by
  filter_upwards [tendsto_empiricalTailMean_sub_populationTailMean_ae hp hindep hlaw,
    tendsto_populationTailMean_ae h1 hindep hlaw] with ω hω_diff hω_pop
  simpa only [zero_add, sub_add_cancel] using hω_diff.add hω_pop

/-- Specialization of `tendsto_empiricalTailMean_ae` under global first-moment integrability
`Integrable id μ`. -/
theorem tendsto_empiricalTailMean_ae_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h1 : Integrable id μ)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ empiricalTailMean p (fun i : Fin n ↦ X i ω))
      Filter.atTop (nhds (tailMoment μ (μ.quantile p))) :=
  tendsto_empiricalTailMean_ae hp h1.integrableOn hindep hlaw

/-- Under an atomless i.i.d. sequence and $p \in (0, 1]$, on a single full-measure event
`orderStatTailMean p` and `empiricalTailMean p` agree simultaneously for every sample size
$n \ge 1$. -/
theorem ae_forall_orderStatTailMean_eq_empiricalTailMean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
      orderStatTailMean p (fun i : Fin n ↦ X i ω) =
        empiricalTailMean p (fun i : Fin n ↦ X i ω) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine ae_all_iff.mpr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · exact Eventually.of_forall fun _ h1 ↦ absurd h1 (by omega)
  · let _ : NeZero n := ⟨hn⟩
    have hindep_n : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ X i) P :=
      hindep.precomp Fin.val_injective
    have hlaw_n : ∀ i : Fin n, ProbabilityTheory.HasLaw (X i) μ P := fun i ↦ hlaw i
    exact (orderStatTailMean_ae_eq_empiricalTailMean hp0 hp1 hindep_n hlaw_n).mono
      fun _ hω _ ↦ hω

/-- Strong consistency of the normalized upper order-statistic tail mean: for an atomless Borel
probability measure $\mu$ on $\mathbb{R}$, $p \in (0, 1)$, and
`IntegrableOn id (Set.Ici (μ.quantile p)) μ`, `orderStatTailMean p` converges almost surely to
`tailMoment μ (μ.quantile p)`. -/
theorem tendsto_orderStatTailMean_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h1 : IntegrableOn id (Set.Ici (μ.quantile p)) μ)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω))
      Filter.atTop (nhds (tailMoment μ (μ.quantile p))) := by
  filter_upwards [tendsto_empiricalTailMean_ae hp h1 hindep hlaw,
    ae_forall_orderStatTailMean_eq_empiricalTailMean hp.1 hp.2.le hindep hlaw] with ω hω_emp hω_eq
  refine hω_emp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  exact (hω_eq n hn1).symm

/-- Specialization of `tendsto_orderStatTailMean_ae` under global first-moment integrability
`Integrable id μ`. -/
theorem tendsto_orderStatTailMean_ae_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h1 : Integrable id μ)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω))
      Filter.atTop (nhds (tailMoment μ (μ.quantile p))) :=
  tendsto_orderStatTailMean_ae hp h1.integrableOn hindep hlaw

/-- Convergence in probability (`TendstoInMeasure`) of `empiricalTailMean p` to
`tailMoment μ (μ.quantile p)` for atomless Borel probability laws. -/
theorem tendstoInMeasure_empiricalTailMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h1 : IntegrableOn id (Set.Ici (μ.quantile p)) μ)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ empiricalTailMean p (fun i : Fin n ↦ X i ω))
      Filter.atTop (fun _ ↦ tailMoment μ (μ.quantile p)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact MeasureTheory.tendstoInMeasure_of_tendsto_ae
    (fun n ↦ ((measurable_empiricalTailMean p).comp_aemeasurable
      (aemeasurable_prefix hlaw n)).aestronglyMeasurable)
    (tendsto_empiricalTailMean_ae hp h1 hindep hlaw)

/-- Convergence in probability (`TendstoInMeasure`) of `orderStatTailMean p` to
`tailMoment μ (μ.quantile p)` for atomless Borel probability laws. -/
theorem tendstoInMeasure_orderStatTailMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h1 : IntegrableOn id (Set.Ici (μ.quantile p)) μ)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω))
      Filter.atTop (fun _ ↦ tailMoment μ (μ.quantile p)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact MeasureTheory.tendstoInMeasure_of_tendsto_ae
    (fun n ↦ ((measurable_orderStatTailMean p).comp_aemeasurable
      (aemeasurable_prefix hlaw n)).aestronglyMeasurable)
    (tendsto_orderStatTailMean_ae hp h1 hindep hlaw)

/-! ### 4. Strong Consistency of Sample Quantile Contributions -/

/-- Strong law of large numbers for `ProbabilityTheory.sampleMean` along prefixes of an i.i.d.
sequence with integrable law $\mu$. -/
theorem tendsto_sampleMean_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} (h1 : Integrable id μ)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω))
      Filter.atTop (nhds (∫ x, x ∂μ)) := by
  have hslln := strong_law_comp_ae hindep hlaw measurable_id h1
  refine hslln.mono fun ω hω ↦ hω.congr fun n ↦ ?_
  rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
  rfl

/-- Convergence in probability (`TendstoInMeasure`) of `ProbabilityTheory.sampleMean` to
$\int x \, d\mu(x)$. -/
theorem tendstoInMeasure_sampleMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} (h1 : Integrable id μ)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω))
      Filter.atTop (fun _ ↦ ∫ x, x ∂μ) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hmeas : ∀ n : ℕ, Measurable (ProbabilityTheory.sampleMean (ι := Fin n)) := fun n ↦ by
    have heq : (ProbabilityTheory.sampleMean (ι := Fin n)) =
        fun x : Fin n → ℝ ↦ (∑ i : Fin n, x i) / (n : ℝ) :=
      funext fun x ↦ by rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
    rw [heq]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const _
  exact MeasureTheory.tendstoInMeasure_of_tendsto_ae
    (fun n ↦ ((hmeas n).comp_aemeasurable (aemeasurable_prefix hlaw n)).aestronglyMeasurable)
    (tendsto_sampleMean_ae h1 hindep hlaw)

/-- Under an atomless i.i.d. sequence and $p \in (0, 1]$, on a single full-measure event
`quantileContribution p` equals `empiricalTailMean p / sampleMean` simultaneously for every sample
size $n \ge 1$. -/
theorem ae_forall_quantileContribution_eq_empiricalTailMean_div_sampleMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
      quantileContribution p (fun i : Fin n ↦ X i ω) =
        empiricalTailMean p (fun i : Fin n ↦ X i ω) /
          ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω) := by
  filter_upwards [ae_forall_orderStatTailMean_eq_empiricalTailMean hp0 hp1 hindep hlaw] with ω hω
    n hn1
  let _ : NeZero n := ⟨by omega⟩
  rw [quantileContribution_eq_orderStatTailMean_div_sampleMean, hω n hn1]

/-- Strong consistency of the empirical indicator ratio `empiricalTailMean p / sampleMean` toward
`tailMoment μ (μ.quantile p) / ∫ x, x ∂μ` when $\int x \, d\mu(x) \ne 0$. -/
theorem tendsto_empiricalTailMean_div_sampleMean_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h1 : Integrable id μ) (hmean : ∫ x, x ∂μ ≠ 0)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ empiricalTailMean p (fun i : Fin n ↦ X i ω) /
        ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω))
      Filter.atTop (nhds (tailMoment μ (μ.quantile p) / ∫ x, x ∂μ)) := by
  filter_upwards [tendsto_empiricalTailMean_ae hp h1.integrableOn hindep hlaw,
    tendsto_sampleMean_ae h1 hindep hlaw] with ω hω_num hω_den
  exact hω_num.div hω_den hmean

/-- Strong consistency of the sample quantile contribution: for an atomless Borel probability
measure $\mu$ on $\mathbb{R}$ with finite nonzero mean $\int x \, d\mu(x) \ne 0$ and any
$p \in (0, 1)$, $\Lambda_n(p) \to a_{q_p} / \int x \, d\mu(x)$ almost surely as $n \to \infty$. -/
theorem tendsto_quantileContribution_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h1 : Integrable id μ) (hmean : ∫ x, x ∂μ ≠ 0)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ quantileContribution p (fun i : Fin n ↦ X i ω))
      Filter.atTop (nhds (tailMoment μ (μ.quantile p) / ∫ x, x ∂μ)) := by
  filter_upwards [tendsto_orderStatTailMean_ae hp h1.integrableOn hindep hlaw,
    tendsto_sampleMean_ae h1 hindep hlaw] with ω hω_num hω_den
  refine (hω_num.div hω_den hmean).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  let _ : NeZero n := ⟨by omega⟩
  exact (quantileContribution_eq_orderStatTailMean_div_sampleMean p _).symm

/-- Convergence in probability (`TendstoInMeasure`) of `quantileContribution p` to
`tailMoment μ (μ.quantile p) / ∫ x, x ∂μ` when $\int x \, d\mu(x) \ne 0$. -/
theorem tendstoInMeasure_quantileContribution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h1 : Integrable id μ) (hmean : ∫ x, x ∂μ ≠ 0)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ quantileContribution p (fun i : Fin n ↦ X i ω))
      Filter.atTop (fun _ ↦ tailMoment μ (μ.quantile p) / ∫ x, x ∂μ) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact MeasureTheory.tendstoInMeasure_of_tendsto_ae
    (fun n ↦ ((measurable_quantileContribution p).comp_aemeasurable
      (aemeasurable_prefix hlaw n)).aestronglyMeasurable)
    (tendsto_quantileContribution_ae hp h1 hmean hindep hlaw)

/-! ### 5. Heavy-Tailed Pareto Benchmark and Power-Law Quantile Contribution -/

private lemma nullSingletonClass_paretoMeasure (t r : ℝ) :
    NullSingletonClass (ProbabilityTheory.paretoMeasure t r) :=
  ⟨fun x ↦ by
    rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩

/-- Exact interior $p$-quantile of a Pareto probability measure with threshold $t > 0$ and shape
$r > 0$: $(\mathrm{paretoMeasure}\, t\, r).\mathrm{quantile}(p) = t (1 - p)^{-1 / r}$ for
$p \in (0, 1)$. -/
theorem quantile_paretoMeasure {t r p : ℝ} (ht : 0 < t) (hr : 0 < r) (hp : p ∈ Set.Ioo 0 1) :
    (ProbabilityTheory.paretoMeasure t r).quantile p = t * (1 - p) ^ (-(1 / r)) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure t r) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure ht hr
  let _ : NullSingletonClass (ProbabilityTheory.paretoMeasure t r) :=
    nullSingletonClass_paretoMeasure t r
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have h1p_lt : 1 - p < 1 := by linarith [hp.1]
  have hrpow_gt : 1 < (1 - p) ^ (-(1 / r)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg h1p_pos h1p_lt (neg_neg_of_pos (div_pos one_pos hr))
  have hqp_ge : t ≤ t * (1 - p) ^ (-(1 / r)) := le_mul_of_one_le_right ht.le hrpow_gt.le
  have hmono : StrictMonoOn (ProbabilityTheory.cdf (ProbabilityTheory.paretoMeasure t r))
      (Set.Ici t) := by
    intro a ha b hb hab
    have ha0 : 0 < a := ht.trans_le ha
    have hb0 : 0 < b := ht.trans_le hb
    rw [TauCeti.Probability.cdf_paretoMeasure_eq ht hr a, ite_eq_right (not_lt.mpr ha),
      TauCeti.Probability.cdf_paretoMeasure_eq ht hr b, ite_eq_right (not_lt.mpr hb)]
    have hdiv_lt : t / b < t / a := div_lt_div_of_pos_left ht ha0 hab
    have hrpow_lt : (t / b) ^ r < (t / a) ^ r :=
      Real.rpow_lt_rpow (div_nonneg ht.le hb0.le) hdiv_lt hr
    linarith
  rw [Measure.quantile_eq_iff_of_ae_mem_of_strictMonoOn (ProbabilityTheory.paretoMeasure t r)
    ordConnected_Ici (TauCeti.Probability.ae_paretoMeasure_mem_Ici t r)
    (Measure.continuous_cdf_of_noAtoms _) hmono hp]
  refine ⟨hqp_ge, ?_⟩
  rw [TauCeti.Probability.cdf_paretoMeasure_eq ht hr _, ite_eq_right (not_lt.mpr hqp_ge)]
  have hdiv : t / (t * (1 - p) ^ (-(1 / r))) = ((1 - p) ^ (-(1 / r)))⁻¹ := by
    field_simp [ht.ne', (Real.rpow_pos_of_pos h1p_pos _).ne']
  rw [hdiv, ← Real.rpow_neg h1p_pos.le, neg_neg, ← Real.rpow_mul h1p_pos.le,
    one_div_mul_cancel hr.ne', Real.rpow_one]
  ring

/-- Exact upper truncated first moment at the $p$-quantile of a heavy-tailed Pareto law with
threshold $t > 0$ and shape $r > 1$:
$a_{q_p} = \frac{r t}{r - 1} (1 - p)^{(r - 1) / r}$. -/
theorem tailMoment_quantile_paretoMeasure {t r p : ℝ} (ht : 0 < t) (hr : 1 < r)
    (hp : p ∈ Set.Ioo 0 1) :
    tailMoment (ProbabilityTheory.paretoMeasure t r)
        ((ProbabilityTheory.paretoMeasure t r).quantile p) =
      (r * t / (r - 1)) * (1 - p) ^ ((r - 1) / r) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have h1p_lt : 1 - p < 1 := by linarith [hp.1]
  let q_p : ℝ := t * (1 - p) ^ (-(1 / r))
  have hrpow_gt : 1 < (1 - p) ^ (-(1 / r)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg h1p_pos h1p_lt (neg_neg_of_pos (div_pos one_pos hr0))
  have hqp_ge : t ≤ q_p := le_mul_of_one_le_right ht.le hrpow_gt.le
  have hqp_pos : 0 < q_p := ht.trans_le hqp_ge
  rw [quantile_paretoMeasure ht hr0 hp, tailMoment_apply,
    TauCeti.Probability.integral_paretoMeasure_eq ht.le hr0.le]
  change (∫ x, ProbabilityTheory.paretoPDFReal t r x * (Set.Ici q_p).indicator id x) = _
  have hfun : (fun x : ℝ ↦ ProbabilityTheory.paretoPDFReal t r x * (Set.Ici q_p).indicator id x) =
      (Set.Ici q_p).indicator (fun y ↦ (r * t ^ r) * y ^ (-r)) := by
    ext x
    by_cases hx : q_p ≤ x
    · have htx : t ≤ x := hqp_ge.trans hx
      have hx0 : 0 < x := ht.trans_le htx
      have hpdf : ProbabilityTheory.paretoPDFReal t r x = r * t ^ r * x ^ (-(r + 1)) := by
        have hnonneg : 0 ≤ r * t ^ r * x ^ (-(r + 1)) :=
          mul_nonneg (mul_nonneg hr0.le (Real.rpow_nonneg ht.le r)) (Real.rpow_nonneg hx0.le _)
        exact (ENNReal.ofReal_eq_ofReal_iff
          (ProbabilityTheory.paretoPDFReal_nonneg ht.le hr0.le x) hnonneg).mp
          (ProbabilityTheory.paretoPDF_of_le htx)
      rw [indicator_of_mem (mem_Ici.mpr hx), indicator_of_mem (mem_Ici.mpr hx), id_eq,
        hpdf, mul_assoc]
      congr 1
      rw [show x ^ (-(r + 1)) * x = x ^ (-(r + 1)) * x ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hx0]
      congr 1
      ring
    · simp [hx]
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hqp_pos]
  have hexp : -r + 1 = 1 - r := by ring
  rw [hexp]
  have hqp_pow : q_p ^ (1 - r) = t ^ (1 - r) * (1 - p) ^ ((r - 1) / r) := by
    dsimp [q_p]
    rw [Real.mul_rpow ht.le (Real.rpow_nonneg h1p_pos.le _), ← Real.rpow_mul h1p_pos.le]
    congr 2
    field_simp [hr0.ne']
    ring
  have ht_pow : t ^ r * t ^ (1 - r) = t := by
    rw [← Real.rpow_add ht]
    simp
  have hr1_ne : r - 1 ≠ 0 := by linarith
  have h1r_ne : 1 - r ≠ 0 := by linarith
  rw [hqp_pow]
  have hrew : r * t ^ r * (-(t ^ (1 - r) * (1 - p) ^ ((r - 1) / r)) / (1 - r)) =
      (r * (t ^ r * t ^ (1 - r)) / (r - 1)) * (1 - p) ^ ((r - 1) / r) := by
    field_simp [hr1_ne, h1r_ne]
    ring
  rw [hrew, ht_pow]

/-- Concrete heavy-tailed strong convergence law on the canonical infinite Pareto product space:
for any threshold $t > 0$, shape $r > 1$ (including infinite-variance heavy-tailed regimes
$1 < r \le 2$ as well as $r > 2$), and quantile level $p \in (0, 1)$, the coordinate projections on
$\Omega = \mathbb{N} \to \mathbb{R}$ under $\bigotimes_{i \in \mathbb{N}} \mathrm{Pareto}(t, r)$
satisfy all hypotheses of `tendsto_quantileContribution_ae`, with
$\Lambda_n(p) \to (1 - p)^{(r - 1) / r}$ almost surely. -/
theorem tendsto_quantileContribution_paretoMeasure_infinitePi_ae {t r p : ℝ} (ht : 0 < t)
    (hr : 1 < r) (hp : p ∈ Set.Ioo 0 1) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.paretoMeasure t r),
      Filter.Tendsto (fun n : ℕ ↦ quantileContribution p (fun i : Fin n ↦ ω i))
        Filter.atTop (nhds ((1 - p) ^ ((r - 1) / r))) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  let μ : Measure ℝ := ProbabilityTheory.paretoMeasure t r
  let _ : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasure_paretoMeasure ht hr0
  let _ : NullSingletonClass μ := nullSingletonClass_paretoMeasure t r
  have hindep : ProbabilityTheory.iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i)
      (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)
  have hlaw : ∀ i : ℕ, ProbabilityTheory.HasLaw (fun ω : ℕ → ℝ ↦ ω i) μ
      (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have h1 : Integrable id μ :=
    (TauCeti.Probability.integrable_id_paretoMeasure_iff ht hr0).mpr hr
  have hmean_eq : ∫ x, x ∂μ = r * t / (r - 1) :=
    TauCeti.Probability.integral_id_paretoMeasure ht hr
  have hmean_pos : 0 < r * t / (r - 1) := div_pos (mul_pos hr0 ht) (sub_pos.mpr hr)
  have hmean_ne : ∫ x, x ∂μ ≠ 0 := hmean_eq ▸ hmean_pos.ne'
  have hratio : tailMoment μ (μ.quantile p) / ∫ x, x ∂μ = (1 - p) ^ ((r - 1) / r) := by
    rw [tailMoment_quantile_paretoMeasure ht hr hp, hmean_eq,
      mul_div_cancel_left₀ _ hmean_pos.ne']
  simpa only [hratio] using tendsto_quantileContribution_ae hp h1 hmean_ne hindep hlaw

end Papers.arxiv_2511_04784
