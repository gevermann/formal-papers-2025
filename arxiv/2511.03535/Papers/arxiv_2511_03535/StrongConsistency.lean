module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Asymptotics of the maximum
   likelihood estimator of the location parameter of Pearson Type VII distribution",
   arXiv:2511.03535, https://arxiv.org/abs/2511.03535v2, DOI:
   https://doi.org/10.1007/s13171-026-00438-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2511_03535.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.StrongLaw

/-!
# Strong Consistency of the Pearson Type VII Location MLE

Formalizes Section 2 and the strong consistency theorem for the location maximum likelihood
estimator of the Pearson Type VII distribution with shape parameter `m > 1 / 2`:

1. Almost sure coercive lower bound for the empirical negative log-likelihood `L_n(t)`.
2. Almost sure uniform boundedness of the empirical Fréchet mean set `C_{Q_n(ω)}`.
3. Almost sure simultaneous pointwise convergence `L_n(t) → F_m(t)` for all `t ∈ ℝ`.
4. Almost sure uniform convergence of `L_n` to `F_m` on every compact subset `K ⊆ ℝ`.
5. Strict monotonicity of `F_m` on `[0, ∞)` and strict antitonicity on `(-∞, 0]`, giving
   `C_{ν_m} = {0}`.
6. Stability of near-minimizers for continuous coercive functions on `ℝ`.
7. Almost sure eventual confinement `C_{Q_n(ω)} ⊆ [-ε, ε]` for every `ε > 0`.
8. Strong consistency `θhat_n → θ` almost surely for arbitrary location `θ ∈ ℝ`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2511_03535

/-! ### 1. Coercive Lower Bound and Boundedness of Empirical Minimizers -/

section LowerBoundAndBoundedness

private lemma indicator_Icc_le_log_one_add_sq (x t : ℝ) :
    ((1 / 2) * Real.log (1 + t ^ 2) - Real.log 2) *
        (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x ≤
      Real.log (1 + (x - t) ^ 2) := by
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem hx, mul_one]
    have hsub := log_one_add_sq_add_ge (x - t) (-x)
    have hsum : x - t + -x = -t := by ring
    rw [hsum, neg_sq, neg_sq] at hsub
    have hxsq : x ^ 2 ≤ 1 := by
      have habs : |x| ≤ 1 := abs_le.mpr hx
      nlinarith [sq_abs x, abs_nonneg x]
    have hlogx : Real.log (1 + x ^ 2) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  · rw [indicator_of_notMem hx, mul_zero]
    exact Real.log_nonneg (by nlinarith [sq_nonneg (x - t)])

private lemma empNegLogLik_ge_indicator_avg {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    ((1 / 2) * Real.log (1 + t ^ 2) - Real.log 2) *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (X i ω)) ≤
      empNegLogLik X n t ω := by
  rw [empNegLogLik_apply]
  have hmul : ((1 / 2) * Real.log (1 + t ^ 2) - Real.log 2) *
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (X i ω)) =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (((1 / 2) * Real.log (1 + t ^ 2) - Real.log 2) *
          (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (X i ω)) := by
    rw [← Finset.mul_sum]; ring
  rw [hmul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  exact indicator_Icc_le_log_one_add_sq (X i ω) t

private lemma strong_law_indicator_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (X i ω))
      atTop (𝓝 ((pearsonVIIMeasure m 0 1).real (Icc (-1 : ℝ) 1))) := by
  let g : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Icc
  let Y : ℕ → Ω → ℝ := fun i ω ↦ g (X i ω)
  have hY_int : Integrable (Y 0) P := by
    refine Integrable.of_bound (hg_meas.comp (hX 0)).aestronglyMeasurable 1 ?_
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases h : X 0 ω ∈ Icc (-1 : ℝ) 1
    · simp [Y, g, indicator_of_mem h]
    · simp [Y, g, indicator_of_notMem h]
  have hY_ind : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) Y) := fun i j hij ↦
    (hInd.indepFun hij).comp hg_meas hg_meas
  have hY_id : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    (identDistrib_of_map_eq hX hlaw i 0).comp hg_meas
  have hExp : ∫ ω, Y 0 ω ∂P = (pearsonVIIMeasure m 0 1).real (Icc (-1 : ℝ) 1) := by
    have hmap : ∫ ω, g (X 0 ω) ∂P = ∫ x, g x ∂(P.map (X 0)) :=
      (integral_map (hX 0).aemeasurable hg_meas.aestronglyMeasurable).symm
    rw [show (∫ ω, Y 0 ω ∂P) = ∫ ω, g (X 0 ω) ∂P from rfl, hmap, hlaw 0]
    simp [g, integral_indicator_const _ measurableSet_Icc]
  have hslln := ProbabilityTheory.strong_law_ae_real Y hY_int hY_ind hY_id
  rw [hExp] at hslln
  filter_upwards [hslln] with ω hω
  convert hω using 1
  ext n
  simp [Y, g, div_eq_inv_mul]

/-- Explicit-constant version of the coercive lower bound for `empNegLogLik`, with constant
`c = ν_m([-1, 1]) > 0` depending only on `m`. -/
theorem empNegLogLik_lower_bound_ae_explicit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n > N, ∀ t : ℝ, 2 ≤ |t| →
      ((pearsonVIIMeasure m 0 1).real (Icc (-1 : ℝ) 1) / 4) *
        (Real.log (1 + t ^ 2) - 2 * Real.log 2) ≤ empNegLogLik X n t ω := by
  set c : ℝ := (pearsonVIIMeasure m 0 1).real (Icc (-1 : ℝ) 1)
  have hc : 0 < c := pearsonVIIMeasure_Icc_pos hm (by norm_num)
  filter_upwards [strong_law_indicator_Icc hX hInd hlaw] with ω hω
  have hev : ∀ᶠ n : ℕ in atTop, c / 2 <
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (X i ω) :=
    hω.eventually (lt_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn t ht ↦ ?_⟩
  have havg : c / 2 ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (X i ω) := (hN n hn.le).le
  have hlog_nonneg : 0 ≤ (1 / 2) * Real.log (1 + t ^ 2) - Real.log 2 := by
    have h4 : (4 : ℝ) ≤ 1 + t ^ 2 := by
      have : (4 : ℝ) ≤ t ^ 2 := by nlinarith [sq_abs t]
      linarith
    have hlog4 : 2 * Real.log 2 ≤ Real.log (1 + t ^ 2) := by
      have h2sq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [← h2sq]
      exact Real.log_le_log (by norm_num) h4
    linarith
  have h1 : (c / 4) * (Real.log (1 + t ^ 2) - 2 * Real.log 2) =
      ((1 / 2) * Real.log (1 + t ^ 2) - Real.log 2) * (c / 2) := by ring
  rw [h1]
  exact (mul_le_mul_of_nonneg_left havg hlog_nonneg).trans (empNegLogLik_ge_indicator_avg X n t ω)

/-- There exists a positive constant `c` depending only on `m` such that almost surely,
eventually for all `|t| ≥ 2`, `(c / 4) * (log(1 + t^2) - 2 log 2) ≤ L_n(t)`. -/
theorem empNegLogLik_lower_bound_ae.{u} {m : ℝ} (hm : 1 / 2 < m) :
    ∃ c > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
      ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n > N, ∀ t : ℝ, 2 ≤ |t| →
        (c / 4) * (Real.log (1 + t ^ 2) - 2 * Real.log 2) ≤ empNegLogLik X n t ω :=
  ⟨(pearsonVIIMeasure m 0 1).real (Icc (-1 : ℝ) 1),
    pearsonVIIMeasure_Icc_pos hm (by norm_num),
    fun hX hInd hlaw ↦ empNegLogLik_lower_bound_ae_explicit hm hX hInd hlaw⟩

private lemma empNegLogLik_tendsto_expectedLoss_ae_pointwise
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) (t : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empNegLogLik X n t ω) atTop (𝓝 (expectedLoss m t)) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + (x - t) ^ 2)
  have hg_cont : Continuous g :=
    Continuous.log (by fun_prop) fun x ↦ (by positivity : (0 : ℝ) < 1 + (x - t) ^ 2).ne'
  have hg_meas : Measurable g := hg_cont.measurable
  let Y : ℕ → Ω → ℝ := fun i ω ↦ g (X i ω)
  have hY_int : Integrable (Y 0) P := by
    have hint : Integrable g (P.map (X 0)) := by
      rw [hlaw 0]
      exact integrable_log_one_add_sq_pearsonVIIMeasure hm t
    exact hint.comp_measurable (hX 0)
  have hY_ind : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) Y) := fun i j hij ↦
    (hInd.indepFun hij).comp hg_meas hg_meas
  have hY_id : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    (identDistrib_of_map_eq hX hlaw i 0).comp hg_meas
  have hExp : ∫ ω, Y 0 ω ∂P = expectedLoss m t := by
    have hmap : ∫ ω, g (X 0 ω) ∂P = ∫ x, g x ∂(P.map (X 0)) :=
      (integral_map (hX 0).aemeasurable hg_cont.aestronglyMeasurable).symm
    rw [show (∫ ω, Y 0 ω ∂P) = ∫ ω, g (X 0 ω) ∂P from rfl, hmap, hlaw 0, expectedLoss_apply]
  have hslln := ProbabilityTheory.strong_law_ae_real Y hY_int hY_ind hY_id
  rw [hExp] at hslln
  filter_upwards [hslln] with ω hω
  convert hω using 1
  ext n
  simp [empNegLogLik_apply, Y, g, div_eq_inv_mul]

/-- Uniform boundedness of empirical Fréchet mean sets with an explicit radius depending only
on `m`. -/
theorem frechetMeanSet_subset_Icc_ae_explicit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    let c : ℝ := (pearsonVIIMeasure m 0 1).real (Icc (-1 : ℝ) 1)
    let r : ℝ := max 2 (Real.sqrt (Real.exp (2 * Real.log 2 + 4 * (1 + expectedLoss m 0) / c)))
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n > N, frechetMeanSet (fun t ↦ empNegLogLik X n t ω) ⊆ Icc (-r) r := by
  intro c r
  have hc : 0 < c := pearsonVIIMeasure_Icc_pos hm (by norm_num)
  have hlow := empNegLogLik_lower_bound_ae_explicit hm hX hInd hlaw
  have hzero := empNegLogLik_tendsto_expectedLoss_ae_pointwise hm hX hInd hlaw 0
  filter_upwards [hlow, hzero] with ω ⟨N₁, hN₁⟩ h0
  have hev0 : ∀ᶠ n : ℕ in atTop, empNegLogLik X n 0 ω < 1 + expectedLoss m 0 :=
    h0.eventually (gt_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev0
  obtain ⟨N₂, hN₂⟩ := hev0
  refine ⟨max N₁ N₂, fun n hn t ht ↦ ?_⟩
  have hn1 : N₁ < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hn)
  rw [mem_Icc, ← abs_le]
  by_cases ht2 : |t| < 2
  · exact ht2.le.trans (le_max_left _ _)
  · push Not at ht2
    have hlt_n := hN₁ n hn1 t ht2
    have hmin : empNegLogLik X n t ω ≤ empNegLogLik X n 0 ω := (mem_frechetMeanSet_iff.mp ht) 0
    have hbd0 : empNegLogLik X n 0 ω ≤ 1 + expectedLoss m 0 := (hN₂ n hn2).le
    have hlog_le : Real.log (1 + t ^ 2) ≤
        2 * Real.log 2 + 4 * (1 + expectedLoss m 0) / c := by
      have h1 : (c / 4) * (Real.log (1 + t ^ 2) - 2 * Real.log 2) ≤ 1 + expectedLoss m 0 :=
        hlt_n.trans (hmin.trans hbd0)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 / c by positivity)
      have hcancel : (4 / c) * ((c / 4) * (Real.log (1 + t ^ 2) - 2 * Real.log 2)) =
          Real.log (1 + t ^ 2) - 2 * Real.log 2 := by field_simp [hc.ne']
      rw [hcancel] at h2
      have hmul : (4 / c) * (1 + expectedLoss m 0) = 4 * (1 + expectedLoss m 0) / c := by ring
      linarith
    have hexp : 1 + t ^ 2 ≤ Real.exp (2 * Real.log 2 + 4 * (1 + expectedLoss m 0) / c) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 1 + t ^ 2)]
      exact Real.exp_le_exp.mpr hlog_le
    have habs : |t| ≤ Real.sqrt (Real.exp (2 * Real.log 2 + 4 * (1 + expectedLoss m 0) / c)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    exact habs.trans (le_max_right _ _)

/-- There exists a positive constant `r` depending only on `m` such that almost surely,
eventually every empirical minimizer lies in `[-r, r]`. -/
theorem frechetMeanSet_subset_Icc_ae.{u} {m : ℝ} (hm : 1 / 2 < m) :
    ∃ r > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
      ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n > N, frechetMeanSet (fun t ↦ empNegLogLik X n t ω) ⊆ Icc (-r) r := by
  let c : ℝ := (pearsonVIIMeasure m 0 1).real (Icc (-1 : ℝ) 1)
  let r : ℝ := max 2 (Real.sqrt (Real.exp (2 * Real.log 2 + 4 * (1 + expectedLoss m 0) / c)))
  refine ⟨r, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _), ?_⟩
  intro Ω _ P _ X hX hInd hlaw
  exact frechetMeanSet_subset_Icc_ae_explicit hm hX hInd hlaw

end LowerBoundAndBoundedness

/-! ### 2. Almost Sure Pointwise and Compact-Uniform Convergence -/

section UniformLLN

/-- Almost sure simultaneous pointwise convergence `L_n(t) → F_m(t)` for every `t ∈ ℝ`. -/
theorem empNegLogLik_tendsto_expectedLoss_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, Tendsto (fun n ↦ empNegLogLik X n t ω) atTop (𝓝 (expectedLoss m t)) := by
  have hQ : ∀ᵐ ω ∂P, ∀ q : ℚ,
      Tendsto (fun n ↦ empNegLogLik X n (q : ℝ) ω) atTop (𝓝 (expectedLoss m (q : ℝ))) :=
    ae_all_iff.mpr fun q ↦ empNegLogLik_tendsto_expectedLoss_ae_pointwise hm hX hInd hlaw (q : ℝ)
  filter_upwards [hQ] with ω hω t
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show t - ε / 3 < t + ε / 3 by linarith)
  have htq : |t - (q : ℝ)| < ε / 3 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hω q) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : |empNegLogLik X n t ω - empNegLogLik X n (q : ℝ) ω| ≤ |t - (q : ℝ)| :=
    abs_empNegLogLik_sub_le X n t (q : ℝ) ω
  have h2 : |empNegLogLik X n (q : ℝ) ω - expectedLoss m (q : ℝ)| < ε / 3 := by
    simpa [Real.dist_eq] using hN n hn
  have h3 : |expectedLoss m (q : ℝ) - expectedLoss m t| ≤ |t - (q : ℝ)| := by
    rw [abs_sub_comm]
    exact abs_expectedLoss_sub_le m t (q : ℝ)
  have htri1 := abs_sub_le (empNegLogLik X n t ω) (empNegLogLik X n (q : ℝ) ω) (expectedLoss m t)
  have htri2 := abs_sub_le (empNegLogLik X n (q : ℝ) ω) (expectedLoss m (q : ℝ)) (expectedLoss m t)
  linarith

/-- Almost sure uniform convergence of `L_n` to `F_m` on every compact subset `K ⊆ ℝ`. -/
theorem empNegLogLik_tendsto_uniform_compact_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P, ∀ K : Set ℝ, IsCompact K → ∀ ε > 0,
      ∃ N : ℕ, ∀ n > N, ∀ t ∈ K, |empNegLogLik X n t ω - expectedLoss m t| ≤ ε := by
  filter_upwards [empNegLogLik_tendsto_expectedLoss_ae hm hX hInd hlaw] with ω hω K hK ε hε
  obtain ⟨s, -, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
    (c := fun u : ℝ ↦ Metric.ball u (ε / 4))
    (fun u _ ↦ Metric.isOpen_ball)
    (fun t ht ↦ Set.mem_biUnion ht (Metric.mem_ball_self (by positivity)))
  have hconv : ∀ u : ℝ, ∃ N : ℕ, ∀ n ≥ N, |empNegLogLik X n u ω - expectedLoss m u| < ε / 4 :=
    fun u ↦ by
      simpa [Real.dist_eq] using Metric.tendsto_atTop.mp (hω u) (ε / 4) (by positivity)
  choose N_of hN_of using hconv
  refine ⟨hs_fin.toFinset.sup N_of, fun n hn t ht ↦ ?_⟩
  have ht' : t ∈ ⋃ u ∈ s, Metric.ball u (ε / 4) := hs_cov ht
  rw [Set.mem_iUnion₂] at ht'
  obtain ⟨u, hu_s, htu⟩ := ht'
  have hdist : |t - u| < ε / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using htu
  have hn_u : N_of u ≤ n :=
    (Finset.le_sup (f := N_of) (hs_fin.mem_toFinset.mpr hu_s)).trans hn.le
  have h1 : |empNegLogLik X n t ω - empNegLogLik X n u ω| ≤ |t - u| :=
    abs_empNegLogLik_sub_le X n t u ω
  have h2 : |empNegLogLik X n u ω - expectedLoss m u| < ε / 4 := hN_of u n hn_u
  have h3 : |expectedLoss m u - expectedLoss m t| ≤ |t - u| := by
    rw [abs_sub_comm]
    exact abs_expectedLoss_sub_le m t u
  have htri1 := abs_sub_le (empNegLogLik X n t ω) (empNegLogLik X n u ω) (expectedLoss m t)
  have htri2 := abs_sub_le (empNegLogLik X n u ω) (expectedLoss m u) (expectedLoss m t)
  linarith

/-- Supremum formulation of the uniform law of large numbers on nonempty compact sets. -/
theorem empNegLogLik_tendsto_sSup_compact_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P, ∀ K : Set ℝ, IsCompact K → K.Nonempty →
      Tendsto (fun n ↦ sSup ((fun t ↦ |empNegLogLik X n t ω - expectedLoss m t|) '' K))
        atTop (𝓝 0) := by
  filter_upwards [empNegLogLik_tendsto_uniform_compact_ae hm hX hInd hlaw] with ω hω K hK hKne
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hω K hK (ε / 2) (by positivity)
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hS_ne : ((fun t ↦ |empNegLogLik X n t ω - expectedLoss m t|) '' K).Nonempty :=
    hKne.image _
  have hS_le : sSup ((fun t ↦ |empNegLogLik X n t ω - expectedLoss m t|) '' K) ≤ ε / 2 :=
    csSup_le hS_ne fun y hy ↦ by
      obtain ⟨t, ht, rfl⟩ := hy
      exact hN n (by omega) t ht
  have hS_bdd : BddAbove ((fun t ↦ |empNegLogLik X n t ω - expectedLoss m t|) '' K) :=
    ⟨ε / 2, fun y hy ↦ by
      obtain ⟨t, ht, rfl⟩ := hy
      exact hN n (by omega) t ht⟩
  have hS_nonneg : 0 ≤ sSup ((fun t ↦ |empNegLogLik X n t ω - expectedLoss m t|) '' K) := by
    obtain ⟨t₀, ht₀⟩ := hKne
    exact (abs_nonneg _).trans (le_csSup hS_bdd ⟨t₀, ht₀, rfl⟩)
  rw [abs_of_nonneg hS_nonneg]
  linarith

end UniformLLN

/-! ### 3. Uniqueness and Strict Monotonicity of the Expected Loss -/

section ExpectedLossMinimum

private lemma integrable_score_shifted {m : ℝ} (hm : 1 / 2 < m) (t : ℝ) :
    Integrable (fun x : ℝ ↦ (x / (1 + x ^ 2)) * (1 + (x + t) ^ 2) ^ (-m)) := by
  have hpdf : Integrable (fun x : ℝ ↦ pearsonVIIPDFReal m (-t) 1 x) :=
    integrable_pearsonVIIPDFReal m (-t) 1
  have hc : 0 < pearsonVIIConst m := pearsonVIIConst_pos hm
  have hrpow : Integrable (fun x : ℝ ↦ (1 + (x + t) ^ 2) ^ (-m)) := by
    have hmul := hpdf.const_mul (pearsonVIIConst m)⁻¹
    refine hmul.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [pearsonVIIPDFReal_of_pos hm zero_lt_one, div_one, div_one, sub_neg_eq_add,
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hcont : Continuous (fun x : ℝ ↦ (x / (1 + x ^ 2)) * (1 + (x + t) ^ 2) ^ (-m)) := by
    refine Continuous.mul ?_ ?_
    · exact continuous_id.div (by fun_prop) fun x ↦ by positivity
    · exact Continuous.rpow (by fun_prop) continuous_const fun x ↦ Or.inl (by positivity)
  refine (hrpow.const_mul (1 / 2 : ℝ)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  have hbound : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
    simpa [scoreKernel_apply] using abs_scoreKernel_le x 0
  exact mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg (by positivity) _)

private lemma expectedScore_eq_const_mul_setIntegral {m : ℝ} (hm : 1 / 2 < m) (t : ℝ) :
    expectedScore m t = pearsonVIIConst m *
      ∫ x in Ioi (0 : ℝ),
        (x / (1 + x ^ 2)) * ((1 + (x + t) ^ 2) ^ (-m) - (1 + (x - t) ^ 2) ^ (-m)) := by
  rw [expectedScore_apply, integral_pearsonVIIMeasure_eq]
  have hstep1 : ∫ x, pearsonVIIPDFReal m 0 1 x • scoreKernel x t =
      pearsonVIIConst m *
        ∫ x, ((x - t) / (1 + (x - t) ^ 2)) * (1 + x ^ 2) ^ (-m) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, pearsonVIIPDFReal_of_pos hm zero_lt_one, sub_zero, div_one, div_one,
      scoreKernel_apply]
    ring
  rw [hstep1]
  congr 1
  have hshift : ∫ x : ℝ, ((x - t) / (1 + (x - t) ^ 2)) * (1 + x ^ 2) ^ (-m) =
      ∫ x : ℝ, (x / (1 + x ^ 2)) * (1 + (x + t) ^ 2) ^ (-m) := by
    have h := integral_add_right_eq_self (μ := volume)
      (fun x : ℝ ↦ ((x - t) / (1 + (x - t) ^ 2)) * (1 + x ^ 2) ^ (-m)) t
    simpa [add_sub_cancel_right] using h.symm
  rw [hshift]
  set f : ℝ → ℝ := fun x ↦ (x / (1 + x ^ 2)) * (1 + (x + t) ^ 2) ^ (-m)
  have hf_int : Integrable f := integrable_score_shifted hm t
  have hsplit : ∫ x : ℝ, f x = (∫ x in Ioi (0 : ℝ), f x) + ∫ x in (Ioi (0 : ℝ))ᶜ, f x :=
    (integral_add_compl measurableSet_Ioi hf_int).symm
  rw [hsplit]
  have hneg : ∫ x in (Ioi (0 : ℝ))ᶜ, f x = ∫ x in Ioi (0 : ℝ), f (-x) := by
    rw [compl_Ioi]
    simpa only [neg_zero] using (integral_comp_neg_Ioi (c := (0 : ℝ)) (f := f)).symm
  have hpos_int : IntegrableOn f (Ioi (0 : ℝ)) := hf_int.integrableOn
  have hneg_int : IntegrableOn (fun x ↦ f (-x)) (Ioi (0 : ℝ)) := by
    have hf_neg : Integrable (fun x ↦ f (-x)) := hf_int.comp_neg
    exact hf_neg.integrableOn
  rw [hneg, ← integral_add hpos_int hneg_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp only [f]
  have hsq1 : (-x) ^ 2 = x ^ 2 := by ring
  have hsq2 : (-x + t) ^ 2 = (x - t) ^ 2 := by ring
  rw [hsq1, hsq2]
  ring

/-- For `t > 0`, the expected score `G_m(t)` is strictly negative. -/
theorem expectedScore_neg_of_pos {m t : ℝ} (hm : 1 / 2 < m) (ht : 0 < t) :
    expectedScore m t < 0 := by
  rw [expectedScore_eq_const_mul_setIntegral hm t]
  have hc : 0 < pearsonVIIConst m := pearsonVIIConst_pos hm
  suffices h : 0 < ∫ x in Ioi (0 : ℝ),
      (x / (1 + x ^ 2)) * ((1 + (x - t) ^ 2) ^ (-m) - (1 + (x + t) ^ 2) ^ (-m)) by
    have hneg : ∫ x in Ioi (0 : ℝ),
        (x / (1 + x ^ 2)) * ((1 + (x + t) ^ 2) ^ (-m) - (1 + (x - t) ^ 2) ^ (-m)) =
        -(∫ x in Ioi (0 : ℝ),
          (x / (1 + x ^ 2)) * ((1 + (x - t) ^ 2) ^ (-m) - (1 + (x + t) ^ 2) ^ (-m))) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
    rw [hneg]
    nlinarith
  set ψ : ℝ → ℝ := fun x ↦
    (x / (1 + x ^ 2)) * ((1 + (x - t) ^ 2) ^ (-m) - (1 + (x + t) ^ 2) ^ (-m))
  have hψ_int : IntegrableOn ψ (Ioi (0 : ℝ)) := by
    have h1 := (integrable_score_shifted hm (-t)).integrableOn (s := Ioi (0 : ℝ))
    have h2 := (integrable_score_shifted hm t).integrableOn (s := Ioi (0 : ℝ))
    refine (h1.sub h2).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply, ψ]
    have hsub : x + -t = x - t := by ring
    rw [hsub]
    ring
  have hψ_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < ψ x := fun x hx ↦ by
    have hx' : 0 < x := hx
    have hlt_base : 1 + (x - t) ^ 2 < 1 + (x + t) ^ 2 := by nlinarith
    have hrpow : (1 + (x + t) ^ 2) ^ (-m) < (1 + (x - t) ^ 2) ^ (-m) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_lt_rpow (by positivity) hlt_base (by linarith))
    exact mul_pos (div_pos hx' (by positivity)) (sub_pos.mpr hrpow)
  have hψ_nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] ψ :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ (hψ_pos x hx).le)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hψ_nonneg hψ_int]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support ψ ∩ Ioi (0 : ℝ) := fun x hx ↦
    ⟨(hψ_pos x hx).ne', hx⟩
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- For `t < 0`, the expected score `G_m(t)` is strictly positive. -/
theorem expectedScore_pos_of_neg {m t : ℝ} (hm : 1 / 2 < m) (ht : t < 0) :
    0 < expectedScore m t := by
  have h := expectedScore_neg_of_pos hm (neg_pos.mpr ht)
  rw [expectedScore_neg] at h
  linarith

/-- The expected loss `F_m` is strictly increasing on `[0, ∞)`. -/
theorem expectedLoss_strictMonoOn_Ici {m : ℝ} (hm : 1 / 2 < m) :
    StrictMonoOn (expectedLoss m) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_expectedLoss hm t).continuousAt).continuousOn
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hasDerivAt_expectedLoss hm t).deriv]
    linarith [expectedScore_neg_of_pos hm ht]

/-- The expected loss `F_m` is strictly decreasing on `(-∞, 0]`. -/
theorem expectedLoss_strictAntiOn_Iic {m : ℝ} (hm : 1 / 2 < m) :
    StrictAntiOn (expectedLoss m) (Iic 0) := by
  intro a ha b hb hab
  have h := expectedLoss_strictMonoOn_Ici hm
    (show (0 : ℝ) ≤ -b by linarith [mem_Iic.mp hb])
    (show (0 : ℝ) ≤ -a by linarith [mem_Iic.mp ha])
    (by linarith)
  rwa [expectedLoss_neg, expectedLoss_neg] at h

/-- The population Fréchet mean set `C_{ν_m}` is the singleton `{0}`. -/
theorem frechetMeanSet_expectedLoss_eq_singleton {m : ℝ} (hm : 1 / 2 < m) :
    frechetMeanSet (expectedLoss m) = {0} := by
  ext t
  rw [mem_frechetMeanSet_iff, Set.mem_singleton_iff]
  constructor
  · intro ht
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exfalso
      have := expectedLoss_strictAntiOn_Iic hm hlt.le le_rfl hlt
      linarith [ht 0]
    · rfl
    · exfalso
      have := expectedLoss_strictMonoOn_Ici hm le_rfl hgt.le hgt
      linarith [ht 0]
  · rintro rfl s
    rcases le_total s 0 with hs | hs
    · exact (expectedLoss_strictAntiOn_Iic hm).antitoneOn hs le_rfl hs
    · exact (expectedLoss_strictMonoOn_Ici hm).monotoneOn le_rfl hs hs

/-- Coercivity of `expectedLoss m`: `F_m(t) → +∞` as `|t| → ∞`. -/
theorem expectedLoss_tendsto_atTop_cocompact {m : ℝ} (hm : 1 / 2 < m) :
    Tendsto (expectedLoss m) (cocompact ℝ) atTop := by
  have : IsProbabilityMeasure (pearsonVIIMeasure m 0 1) :=
    isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
  have hlower : ∀ t : ℝ, (1 / 2) * Real.log (1 + t ^ 2) - expectedLoss m 0 ≤ expectedLoss m t := by
    intro t
    have hpt : ∀ x : ℝ, (1 / 2) * Real.log (1 + t ^ 2) ≤
        Real.log (1 + (x - t) ^ 2) + Real.log (1 + (x - 0) ^ 2) := fun x ↦ by
      have h := log_one_add_sq_add_ge (x - t) (-x)
      have hsum : x - t + -x = -t := by ring
      rw [hsum, neg_sq, neg_sq] at h
      simpa using h
    have hint := integral_mono (integrable_const ((1 / 2) * Real.log (1 + t ^ 2)))
      ((integrable_log_one_add_sq_pearsonVIIMeasure hm t).add
        (integrable_log_one_add_sq_pearsonVIIMeasure hm 0))
      (fun x ↦ hpt x)
    rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at hint
    have hadd := integral_add (integrable_log_one_add_sq_pearsonVIIMeasure hm t)
      (integrable_log_one_add_sq_pearsonVIIMeasure hm 0)
    have hpi : ∫ x, ((fun x ↦ Real.log (1 + (x - t) ^ 2)) +
        fun x ↦ Real.log (1 + (x - 0) ^ 2)) x ∂pearsonVIIMeasure m 0 1 =
        expectedLoss m t + expectedLoss m 0 := by
      simpa [Pi.add_apply, expectedLoss_apply] using hadd
    rw [hpi] at hint
    linarith
  rw [Filter.tendsto_atTop]
  intro M
  rw [Filter.hasBasis_cocompact.eventually_iff]
  let R : ℝ := Real.sqrt (Real.exp (2 * (M + expectedLoss m 0)))
  refine ⟨Icc (-R) R, isCompact_Icc, fun t ht ↦ ?_⟩
  have hgt : R < |t| := by
    by_contra hle
    exact ht (abs_le.mp (not_lt.mp hle))
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hsq : Real.exp (2 * (M + expectedLoss m 0)) ≤ t ^ 2 := by
    have h1 : R ^ 2 ≤ |t| ^ 2 := by nlinarith [abs_nonneg t]
    rw [Real.sq_sqrt (Real.exp_pos _).le, sq_abs] at h1
    exact h1
  have hlog : 2 * (M + expectedLoss m 0) ≤ Real.log (1 + t ^ 2) := by
    rw [← Real.log_exp (2 * (M + expectedLoss m 0))]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  linarith [hlower t]

end ExpectedLossMinimum

/-! ### 4. Stability of Near-Minimizers for Continuous Coercive Functions -/

section MinimizerStability

private lemma exists_radius_of_tendsto_cocompact {φ : ℝ → ℝ}
    (hcoerc : Tendsto φ (cocompact ℝ) atTop) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℝ, R < |z| → M < φ z := by
  have hev : ∀ᶠ z : ℝ in cocompact ℝ, M + 1 ≤ φ z :=
    (Filter.tendsto_atTop.mp hcoerc) (M + 1)
  rw [Filter.hasBasis_cocompact.eventually_iff] at hev
  obtain ⟨K, hK, hK_ge⟩ := hev
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hz ↦ ?_⟩
  have hzK : z ∉ K := fun hz' ↦ by
    have hball : z ∈ Metric.closedBall (0 : ℝ) R₀ := hR₀ hz'
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    linarith [le_max_left R₀ 1]
  linarith [hK_ge hzK]

/-- A continuous coercive function on `ℝ` attains its global minimum. -/
theorem frechetMeanSet_nonempty_of_continuous_coercive {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hcoerc : Tendsto φ (cocompact ℝ) atTop) :
    (frechetMeanSet φ).Nonempty := by
  obtain ⟨R, hR, hR_gt⟩ := exists_radius_of_tendsto_cocompact hcoerc (φ 0)
  obtain ⟨x₀, -, hmin⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
    ⟨0, by constructor <;> linarith⟩ hcont.continuousOn
  refine ⟨x₀, mem_frechetMeanSet_iff.mpr fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (-R) R
  · exact hmin ht
  · have hgt : R < |t| := by
      by_contra hle
      exact ht (abs_le.mp (not_lt.mp hle))
    exact (hmin ⟨by linarith, by linarith⟩).trans (hR_gt t hgt).le

/-- Stability of near-minimizers for continuous coercive functions on `ℝ`: for every `ε > 0`,
there exists `δ > 0` such that any `δ`-approximate minimizer lies within distance `< ε` of
`frechetMeanSet φ`. -/
theorem exists_delta_infDist_lt_of_continuous_coercive {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hcoerc : Tendsto φ (cocompact ℝ) atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ℝ, (∀ t : ℝ, φ x ≤ φ t + δ) →
      Metric.infDist x (frechetMeanSet φ) < ε := by
  by_contra hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, ∃ x : ℝ, (∀ t : ℝ, φ x ≤ φ t + 1 / (n + 1 : ℝ)) ∧
      ε ≤ Metric.infDist x (frechetMeanSet φ) := fun n ↦
    hnot (1 / (n + 1 : ℝ)) (by positivity)
  choose x hx_le hx_dist using hseq
  obtain ⟨R, hR, hR_gt⟩ := exists_radius_of_tendsto_cocompact hcoerc (φ 0 + 1)
  have hx_mem : ∀ n : ℕ, x n ∈ Icc (-R) R := fun n ↦ by
    have hle1 : φ (x n) ≤ φ 0 + 1 := by
      have h1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith [hx_le n 0]
    by_contra hnotmem
    have hgt : R < |x n| := by
      by_contra hle
      exact hnotmem (abs_le.mp (not_lt.mp hle))
    linarith [hR_gt (x n) hgt]
  obtain ⟨z, -, k, hk_mono, hk_tendsto⟩ := isCompact_Icc.tendsto_subseq hx_mem
  have hz_min : z ∈ frechetMeanSet φ := by
    rw [mem_frechetMeanSet_iff]
    intro t
    have hφ_lim : Tendsto (fun j ↦ φ (x (k j))) atTop (𝓝 (φ z)) :=
      (hcont.tendsto z).comp hk_tendsto
    have hinv_lim : Tendsto (fun j ↦ φ t + 1 / ((k j : ℝ) + 1)) atTop (𝓝 (φ t + 0)) := by
      refine tendsto_const_nhds.add ?_
      have hk_top : Tendsto (fun j : ℕ ↦ (k j : ℝ) + 1) atTop atTop :=
        ((tendsto_natCast_atTop_atTop.comp hk_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop hk_top
    rw [add_zero] at hinv_lim
    exact le_of_tendsto_of_tendsto hφ_lim hinv_lim
      (Eventually.of_forall fun j ↦ by simpa [Nat.cast_add, Nat.cast_one] using hx_le (k j) t)
  have hdist_lim : Tendsto (fun j ↦ dist (x (k j)) z) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hk_tendsto
  obtain ⟨j, hj⟩ := (hdist_lim.eventually (gt_mem_nhds hε)).exists
  have hle_dist : Metric.infDist (x (k j)) (frechetMeanSet φ) ≤ dist (x (k j)) z :=
    Metric.infDist_le_dist_of_mem hz_min
  linarith [hx_dist (k j)]

/-- Equivalent `sInf (Set.range φ)` formulation of stability of near-minimizers for continuous
coercive functions on `ℝ`. -/
theorem exists_delta_infDist_lt_of_continuous_coercive_sInf {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hcoerc : Tendsto φ (cocompact ℝ) atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ℝ, φ x ≤ sInf (Set.range φ) + δ →
      Metric.infDist x (frechetMeanSet φ) < ε := by
  obtain ⟨x₀, hx₀⟩ := frechetMeanSet_nonempty_of_continuous_coercive hcont hcoerc
  have hsInf_le : ∀ t : ℝ, sInf (Set.range φ) ≤ φ t := fun t ↦
    csInf_le ⟨φ x₀, by rintro _ ⟨s, rfl⟩; exact mem_frechetMeanSet_iff.mp hx₀ s⟩ ⟨t, rfl⟩
  obtain ⟨δ, hδ, hstab⟩ := exists_delta_infDist_lt_of_continuous_coercive hcont hcoerc hε
  exact ⟨δ, hδ, fun x hx ↦ hstab x fun t ↦ by linarith [hsInf_le t]⟩

end MinimizerStability

/-! ### 5. Eventual Confinement of Minimizers and Strong Consistency -/

section MainConsistency

/-- Eventual confinement of the empirical Fréchet mean set: almost surely, for every `ε > 0`,
eventually `C_{Q_n(ω)} ⊆ [-ε, ε]`. -/
theorem frechetMeanSet_subset_Icc_eps_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∃ N : ℕ, ∀ n > N,
      frechetMeanSet (fun t ↦ empNegLogLik X n t ω) ⊆ Icc (-ε) ε := by
  obtain ⟨r, hr, hbdd_all⟩ := frechetMeanSet_subset_Icc_ae hm
  have hbdd := hbdd_all hX hInd hlaw
  have hunif := empNegLogLik_tendsto_uniform_compact_ae hm hX hInd hlaw
  have hcont : Continuous (expectedLoss m) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_expectedLoss hm t).continuousAt
  have hcoerc : Tendsto (expectedLoss m) (cocompact ℝ) atTop :=
    expectedLoss_tendsto_atTop_cocompact hm
  have hmin0 : (0 : ℝ) ∈ frechetMeanSet (expectedLoss m) := by
    rw [frechetMeanSet_expectedLoss_eq_singleton hm]; rfl
  filter_upwards [hbdd, hunif] with ω ⟨N₁, hN₁⟩ hω_unif ε hε
  obtain ⟨δ, hδ, hstab⟩ := exists_delta_infDist_lt_of_continuous_coercive hcont hcoerc hε
  obtain ⟨N₂, hN₂⟩ := hω_unif (Icc (-r) r) isCompact_Icc (δ / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn t ht ↦ ?_⟩
  have hn1 : N₁ < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 : N₂ < n := lt_of_le_of_lt (le_max_right _ _) hn
  have htK : t ∈ Icc (-r) r := hN₁ n hn1 ht
  have h0K : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
  have h_ut := (abs_sub_le_iff.mp (hN₂ n hn2 t htK)).2
  have h_u0 := (abs_sub_le_iff.mp (hN₂ n hn2 0 h0K)).1
  have h_min : empNegLogLik X n t ω ≤ empNegLogLik X n 0 ω := (mem_frechetMeanSet_iff.mp ht) 0
  have happrox : ∀ s : ℝ, expectedLoss m t ≤ expectedLoss m s + δ := fun s ↦ by
    have h0s : expectedLoss m 0 ≤ expectedLoss m s := (mem_frechetMeanSet_iff.mp hmin0) s
    linarith
  have hdist : Metric.infDist t (frechetMeanSet (expectedLoss m)) < ε := hstab t happrox
  rw [frechetMeanSet_expectedLoss_eq_singleton hm, Metric.infDist_singleton, Real.dist_eq,
    sub_zero] at hdist
  exact abs_le.mp hdist.le

/-- Strong consistency of the Pearson Type VII location maximum likelihood estimator:
for any `m > 1 / 2`, any location `θ ∈ ℝ`, and any measurable location MLE family `θhat`,
`θhat_n(X_1, ..., X_n) → θ` almost surely. -/
theorem mle_strong_consistency
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m θ : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hMLE : IsLocationMLEFamily m θhat)
    (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m θ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ mleEval θhat X n ω) atTop (𝓝 θ) := by
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - θ
  have hY : ∀ i, Measurable (Y i) := fun i ↦ (hX i).sub_const θ
  have hIndY : iIndepFun Y P := iIndepFun_sub_const hInd θ
  have hlawY : ∀ i, P.map (Y i) = pearsonVIIMeasure m 0 1 :=
    hasLaw_sub_of_pearsonVIIMeasure hX hlaw
  have hMLE' : IsLocationMLEFamily m (shiftEstimator θ θhat) :=
    isLocationMLEFamily_shift hMLE
  filter_upwards [frechetMeanSet_subset_Icc_eps_ae hm hY hIndY hlawY] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hω (ε / 2) (by positivity)
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hmem : mleEval (shiftEstimator θ θhat) Y n ω ∈
      frechetMeanSet (fun t ↦ empNegLogLik Y n t ω) :=
    mleEval_mem_frechetMeanSet hm (by omega)
      ((isLocationMLEFamily_iff.mp hMLE') n (by omega)) Y ω
  have hIcc : mleEval (shiftEstimator θ θhat) Y n ω ∈ Icc (-(ε / 2)) (ε / 2) :=
    hN n (by omega) hmem
  rw [mleEval_shiftEstimator] at hIcc
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_le.mpr hIcc) (by linarith)

end MainConsistency

end Papers.arxiv_2511_03535

end
