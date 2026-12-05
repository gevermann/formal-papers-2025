module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavlina K. Jordanova and Evelina Veleva,
"IAPO estimators in Exponentiated Fréchet case", arXiv:2506.12743 (v1),
https://arxiv.org/abs/2506.12743v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2506_12743.ExponentiatedFrechet
public import Papers.arxiv_2506_12743.IapoEstimators

/-!
# Population Fisher Identities and Strong Consistency of Exponentiated Fréchet IAPO Estimators

This module connects the four-parameter location–scale Exponentiated Fréchet distribution
`Papers.arxiv_2506_12743.expFrechetMeasure` with the empirical asymmetric fences, outside-value
frequencies, and IAPO / IAPO-NM estimators from Sections 3–5 of Pavlina K. Jordanova and
Evelina Veleva, *"IAPO estimators in Exponentiated Fréchet case"* (`arXiv:2506.12743v1`):

1. **Order-statistic empirical CDF, IAPO-NM characterization, population Fisher identities, and
   median boundary**: almost-sure identity `F_n(X_{i:n}) = i / n` for independent Exponentiated
   Fréchet samples; equivalence of `Papers.arxiv_2506_12743.IsIapoNmSolution` with matching
   population asymmetric right outside probabilities across all location–scale parameters `(m, σ)`;
   exact population Fisher-consistency and `p`-level independence of the IAPO `α` quotient and
   two-fence `λ` equation on `(0, 1 / 2]` together with uniqueness of the positive population root;
   uninformative `p = 1 / 2` boundary limits; and permutation symmetry of IAPO estimators in `(p₁,
   p₂)`.
2. **Almost-sure strong consistency in the Exponentiated Fréchet model**: Glivenko–Cantelli
   almost-sure convergence of empirical asymmetric right and left `p`-fences and outside-value
   frequencies for pairwise independent `Exp-Fr(α, lam; m, σ)` observations, headline five-part
   almost-sure solvability and strong consistency of `iapoLambda`, `iapoAlpha`, `iapoTailIndex`,
   and `iapoQuantile`, and canonical countable-product specialization on `Measure.infinitePi`.
3. **Simulation-grid specialization and joint benchmark witness**: countable-product specialization
   on `Exp-Fr(α, lam; 0, 1)` at the simulation grid `(p₁, p₂) = (1 / 5, 1 / 3)` and a concrete
   joint non-vacuity benchmark at `(α, lam, m, σ) = (1 / 2, 13 / 10, 0, 1)`.

## Main declarations

* `Papers.arxiv_2506_12743.ae_empiricalCdfOfFintype_orderStatistic_expFrechetMeasure`: almost-sure
  identity `F_n(X_{i:n}) = (i + 1) / n` (0-indexed) for independent `Exp-Fr(α, lam; m, σ)` samples.
* `Papers.arxiv_2506_12743.isIapoNmSolution_iff_asymRightOutsideProb_expFrechetMeasure`:
  population outside-probability characterization of the location–scale-free IAPO-NM equations.
* `Papers.arxiv_2506_12743.population_iapoAlpha_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.population_iapoKernelRatio_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.population_iapoRpow_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.eq_of_population_iapoKernelRatio_expFrechetMeasure`: population Fisher
  identities, `p`-level independence of the `α` formula, and uniqueness of the positive root `lam`.
* `Papers.arxiv_2506_12743.asymRightOutsideProb_expFrechetMeasure_one_half`,
  `Papers.arxiv_2506_12743.tendsto_asymRightOutsideProb_expFrechetMeasure_one_half`:
  parameter-free `1 / 2` boundary value and left-hand limit of `asymRightOutsideProb` as `p → (1 /
  2)⁻`.
* `Papers.arxiv_2506_12743.ae_tendsto_empiricalAsymRightFence_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.ae_tendsto_empiricalAsymRightOutsideFreq_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.ae_tendsto_iapoEstimators_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.ae_tendsto_iapoEstimators_infinitePi_expFrechetMeasure`: almost-sure
  strong consistency of empirical fences, outside frequencies, and all four IAPO estimators.
* `Papers.arxiv_2506_12743.ae_tendsto_iapoEstimators_simulation_grid`,
  `Papers.arxiv_2506_12743.simulation_benchmark_expFrechetMeasure_half_thirteenTenths`:
  simulation-grid `(1 / 5, 1 / 3)` consistency and joint concrete benchmark at `(α, lam) = (1 / 2,
  13 / 10)`.

## Source correspondence

From `AMEE2025ArXiv.tex` (`arXiv:2506.12743v1`, Sections 3–5,
lines 135–280):

* Empirical CDF at order statistics in the Exponentiated Fréchet model (Section 3, lines 136, 147):
  `Papers.arxiv_2506_12743.ae_empiricalCdfOfFintype_orderStatistic_expFrechetMeasure`.
* `\label{thesystem}` population outside-probability characterization (Section 3, lines 177–186):
  `Papers.arxiv_2506_12743.isIapoNmSolution_iff_asymRightOutsideProb_expFrechetMeasure`.
* `\label{System}`, population Fisher identities,
  `p₁`-choice independence, and `(p₁, p₂)` symmetry (Section 3, lines 188–218; Section 4,
  line 225):
  `Papers.arxiv_2506_12743.population_iapoAlpha_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.population_iapoKernelRatio_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.population_iapoRpow_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.eq_of_population_iapoKernelRatio_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.isIapoSolution_comm`,
  `Papers.arxiv_2506_12743.iapoLambda_comm_of_outsideFreq_lt`,
  `Papers.arxiv_2506_12743.IsIapoSolution.iapoAlpha_comm`.
* Uninformative `p = 1 / 2` median boundary limit (Section 4, line 230):
  `Papers.arxiv_2506_12743.tendsto_asymRightFence_expFrechetMeasure_one_half`,
  `Papers.arxiv_2506_12743.asymRightOutsideProb_expFrechetMeasure_one_half`,
  `Papers.arxiv_2506_12743.tendsto_asymRightOutsideProb_expFrechetMeasure_one_half`.
* Strong consistency of empirical fences, outside frequencies, and IAPO estimators, simulation
  grid `(1 / 5, 1 / 3)`, and `(α, λ) = (0.5, 1.3)` benchmark (Section 4, lines 223–273; Section 5,
  lines 275–280):
  `Papers.arxiv_2506_12743.ae_tendsto_empiricalAsymRightFence_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.ae_tendsto_empiricalAsymLeftFence_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.ae_tendsto_empiricalAsymRightOutsideFreq_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.ae_tendsto_empiricalAsymLeftOutsideFreq_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.ae_tendsto_iapoEstimators_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.ae_tendsto_iapoEstimators_infinitePi_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.ae_tendsto_iapoEstimators_simulation_grid`,
  `Papers.arxiv_2506_12743.simulation_benchmark_expFrechetMeasure_half_thirteenTenths`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2506_12743

open ProbabilityTheory

/-! ### 1. Population Fisher Identities, IAPO-NM Bridge, and Median Boundary -/

section PopulationIdentities

private lemma one_sub_exp_neg_rpow_mem_Ioo_of_pos {z : ℝ} (hz : 0 < z) (lam : ℝ) :
    1 - Real.exp (-(z ^ (-lam))) ∈ Set.Ioo 0 1 :=
  ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.rpow_pos_of_pos hz (-lam)))),
    sub_lt_self 1 (Real.exp_pos _)⟩

/-- For mutually independent observations `Y : Fin n → Ω → ℝ` (`[NeZero n]`) on a probability space
with common marginal law `expFrechetMeasure α lam m σ`, the empirical cumulative distribution
function evaluated at each order statistic almost surely equals `(i + 1) / n`. -/
theorem ae_empiricalCdfOfFintype_orderStatistic_expFrechetMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} [NeZero n] {Y : Fin n → Ω → ℝ} {α lam m σ : ℝ}
    (hindep : iIndepFun Y P)
    (hmap : ∀ i, P.map (Y i) = expFrechetMeasure α lam m σ) :
    ∀ᵐ ω ∂P, ∀ i : Fin n,
      empiricalCdfOfFintype (fun j ↦ Y j ω) (TauCeti.orderStatistic i (fun j ↦ Y j ω)) =
        (((i : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ) := by
  have hY : ∀ i, AEMeasurable (Y i) P := fun i ↦ by
    by_contra hnot
    have hdirac := Measure.map_of_not_aemeasurable_of_ne_zero hnot (IsProbabilityMeasure.ne_zero P)
    have hsing : (P.map (Y i)) {Classical.ofNonempty} = 1 := by
      rw [hdirac, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl,
        Pi.one_apply]
    rw [hmap i, measure_singleton] at hsing
    exact zero_ne_one hsing
  let _ : ∀ i, NullSingletonClass (P.map (Y i)) := fun i ↦ by
    rw [hmap i]
    infer_instance
  exact ae_empiricalCdfOfFintype_orderStatistic_of_iIndepFun_of_noAtoms hindep hY

/-- Population outside-probability characterization of `IsIapoNmSolution`: for any `0 < σ`, `m : ℝ`,
and `p₁, p₂ ∈ Set.Ioc 0 (1 / 2)`, `(α, lam)` solves the location–scale-free IAPO-NM equations on a
nonempty sample `x` if and only if `0 < α`, `0 < lam`, and the sample right outside frequencies at
`p₁` and `p₂` match `asymRightOutsideProb (expFrechetMeasure α lam m σ)`. -/
theorem isIapoNmSolution_iff_asymRightOutsideProb_expFrechetMeasure
    {n : ℕ} [NeZero n] (x : Fin n → ℝ) {p₁ p₂ α lam σ : ℝ} (hσ : 0 < σ) (m : ℝ)
    (hp₁ : p₁ ∈ Set.Ioc 0 (1 / 2)) (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2)) :
    IsIapoNmSolution x p₁ p₂ α lam ↔
      0 < α ∧ 0 < lam ∧
        empiricalAsymRightOutsideFreq x p₁ =
          asymRightOutsideProb (expFrechetMeasure α lam m σ) p₁ ∧
        empiricalAsymRightOutsideFreq x p₂ =
          asymRightOutsideProb (expFrechetMeasure α lam m σ) p₂ := by
  rw [isIapoNmSolution_iff]
  refine and_congr_right fun hα ↦ and_congr_right fun hlam ↦ ?_
  rw [asymRightOutsideProb_expFrechetMeasure hα hlam hσ m hp₁,
    asymRightOutsideProb_expFrechetMeasure hα hlam hσ m hp₂]

/-- Population Fisher-consistency and `p`-choice independence of the IAPO exponent formula: for
`0 < α`, `0 < lam`, `0 < σ`, `m : ℝ`, and every `p ∈ Set.Ioc 0 (1 / 2)`, the population analogue of
the IAPO `α` estimator recovers `α` identically without dependence on `p`. -/
theorem population_iapoAlpha_expFrechetMeasure {α lam σ p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    Real.log (asymRightOutsideProb (expFrechetMeasure α lam m σ) p) /
      Real.log (1 - Real.exp (-(((asymRightFence (expFrechetMeasure α lam m σ) p - m) / σ) ^
        (-lam)))) = α := by
  have hz : 0 < (asymRightFence (expFrechetMeasure α lam m σ) p - m) / σ :=
    div_pos (sub_pos.mpr (lt_asymRightFence_expFrechetMeasure hα hlam hσ m hp)) hσ
  have hu := one_sub_exp_neg_rpow_mem_Ioo_of_pos hz lam
  rw [asymRightOutsideProb_expFrechetMeasure_eq_rpow_sub_div hα hlam hσ m hp,
    Real.log_rpow hu.1, mul_div_cancel_right₀ _ (Real.log_neg hu.1 hu.2).ne]

/-- Population Fisher identity for `iapoKernelRatio`: for `0 < α`, `0 < lam`, `0 < σ`, `m : ℝ`, and
`p₁, p₂ ∈ Set.Ioc 0 (1 / 2)`, evaluating `iapoKernelRatio` at the standardized theoretical right
fences and true shape `lam` yields the population log-base outside-probability ratio. -/
theorem population_iapoKernelRatio_expFrechetMeasure {α lam σ p₁ p₂ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ)
    (hp₁ : p₁ ∈ Set.Ioc 0 (1 / 2)) (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2)) :
    iapoKernelRatio ((asymRightFence (expFrechetMeasure α lam m σ) p₁ - m) / σ)
      ((asymRightFence (expFrechetMeasure α lam m σ) p₂ - m) / σ) lam =
      Real.logb (asymRightOutsideProb (expFrechetMeasure α lam m σ) p₂)
        (asymRightOutsideProb (expFrechetMeasure α lam m σ) p₁) := by
  have hz₁ : 0 < (asymRightFence (expFrechetMeasure α lam m σ) p₁ - m) / σ :=
    div_pos (sub_pos.mpr (lt_asymRightFence_expFrechetMeasure hα hlam hσ m hp₁)) hσ
  have hz₂ : 0 < (asymRightFence (expFrechetMeasure α lam m σ) p₂ - m) / σ :=
    div_pos (sub_pos.mpr (lt_asymRightFence_expFrechetMeasure hα hlam hσ m hp₂)) hσ
  have hu₁ := one_sub_exp_neg_rpow_mem_Ioo_of_pos hz₁ lam
  have hu₂ := one_sub_exp_neg_rpow_mem_Ioo_of_pos hz₂ lam
  rw [← Real.log_div_log,
    asymRightOutsideProb_expFrechetMeasure_eq_rpow_sub_div hα hlam hσ m hp₁,
    asymRightOutsideProb_expFrechetMeasure_eq_rpow_sub_div hα hlam hσ m hp₂,
    Real.log_rpow hu₁.1, Real.log_rpow hu₂.1, mul_div_mul_left _ _ hα.ne', iapoKernelRatio_def]

/-- Population power-form Fisher identity for the decoupled IAPO `λ` equation on
`p₁, p₂ ∈ Set.Ioc 0 (1 / 2)`. -/
theorem population_iapoRpow_expFrechetMeasure {α lam σ p₁ p₂ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ)
    (hp₁ : p₁ ∈ Set.Ioc 0 (1 / 2)) (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2)) :
    (1 - Real.exp (-(((asymRightFence (expFrechetMeasure α lam m σ) p₂ - m) / σ) ^ (-lam)))) ^
      Real.logb (asymRightOutsideProb (expFrechetMeasure α lam m σ) p₂)
        (asymRightOutsideProb (expFrechetMeasure α lam m σ) p₁) =
      1 - Real.exp (-(((asymRightFence (expFrechetMeasure α lam m σ) p₁ - m) / σ) ^ (-lam))) := by
  have hz₁ : 0 < (asymRightFence (expFrechetMeasure α lam m σ) p₁ - m) / σ :=
    div_pos (sub_pos.mpr (lt_asymRightFence_expFrechetMeasure hα hlam hσ m hp₁)) hσ
  have hz₂ : 0 < (asymRightFence (expFrechetMeasure α lam m σ) p₂ - m) / σ :=
    div_pos (sub_pos.mpr (lt_asymRightFence_expFrechetMeasure hα hlam hσ m hp₂)) hσ
  have hu₁ := one_sub_exp_neg_rpow_mem_Ioo_of_pos hz₁ lam
  have hu₂ := one_sub_exp_neg_rpow_mem_Ioo_of_pos hz₂ lam
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos hu₂.1 _) hu₁.1
  rw [Real.log_rpow hu₂.1, ← population_iapoKernelRatio_expFrechetMeasure hα hlam hσ m hp₁ hp₂,
    iapoKernelRatio_def, div_mul_cancel₀ _ (Real.log_neg hu₂.1 hu₂.2).ne]

/-- Global uniqueness of the positive population root: for `0 < α`, `0 < lam`, `0 < σ`, `m : ℝ`,
and `0 < p₁ < p₂ ≤ 1 / 2`, `lam` is the unique positive root `lam' > 0` of the population
`iapoKernelRatio` equation. -/
theorem eq_of_population_iapoKernelRatio_expFrechetMeasure {α lam lam' σ p₁ p₂ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hlam' : 0 < lam') (hσ : 0 < σ) (m : ℝ)
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ ≤ 1 / 2)
    (heq : iapoKernelRatio ((asymRightFence (expFrechetMeasure α lam m σ) p₁ - m) / σ)
      ((asymRightFence (expFrechetMeasure α lam m σ) p₂ - m) / σ) lam' =
      Real.logb (asymRightOutsideProb (expFrechetMeasure α lam m σ) p₂)
        (asymRightOutsideProb (expFrechetMeasure α lam m σ) p₁)) :
    lam' = lam := by
  let μ := expFrechetMeasure α lam m σ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_expFrechetMeasure hα hlam hσ m
  have hp₁_Ioc : p₁ ∈ Set.Ioc 0 (1 / 2) := ⟨hp₁, hp₁₂.le.trans hp₂⟩
  have hp₂_Ioc : p₂ ∈ Set.Ioc 0 (1 / 2) := ⟨hp₁.trans hp₁₂, hp₂⟩
  have hz₂ : 0 < (asymRightFence μ p₂ - m) / σ :=
    div_pos (sub_pos.mpr (lt_asymRightFence_expFrechetMeasure hα hlam hσ m hp₂_Ioc)) hσ
  have hz : (asymRightFence μ p₂ - m) / σ < (asymRightFence μ p₁ - m) / σ :=
    div_lt_div_of_pos_right
      (sub_lt_sub_right (strictAntiOn_asymRightFence μ hp₁_Ioc hp₂_Ioc hp₁₂) m) hσ
  exact (strictMonoOn_iapoKernelRatio hz₂ hz).injOn hlam' hlam
    (heq.trans (population_iapoKernelRatio_expFrechetMeasure hα hlam hσ m hp₁_Ioc hp₂_Ioc).symm)

/-- As `p → (1 / 2)⁻`, the theoretical asymmetric right `p`-fence of `expFrechetMeasure α lam m σ`
(`0 < α`, `0 < lam`, `0 < σ`) converges to the population median. -/
theorem tendsto_asymRightFence_expFrechetMeasure_one_half {α lam σ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) :
    Tendsto (asymRightFence (expFrechetMeasure α lam m σ)) (𝓝[≤] (1 / 2))
      (𝓝 ((expFrechetMeasure α lam m σ).quantile (1 / 2))) := by
  let μ := expFrechetMeasure α lam m σ
  have h1p : (1 / 2 : ℝ) ^ (1 / α) ∈ Set.Ioo 0 1 :=
    ⟨Real.rpow_pos_of_pos (by norm_num) _,
      Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.mpr hα)⟩
  have hsub_pos : 0 < 1 - (1 / 2 : ℝ) ^ (1 / α) := sub_pos.mpr h1p.2
  have hnlog_pos : 0 < -Real.log (1 - (1 / 2 : ℝ) ^ (1 / α)) :=
    neg_pos.mpr (Real.log_neg hsub_pos (sub_lt_self 1 h1p.1))
  have hq_cont : ContinuousAt
      (fun p : ℝ ↦ m + σ * (-Real.log (1 - p ^ (1 / α))) ^ (-1 / lam)) (1 / 2) := by
    have hpow : ContinuousAt (fun p : ℝ ↦ p ^ (1 / α)) (1 / 2) :=
      continuousAt_id.rpow_const (Or.inl (by norm_num))
    have hnlog : ContinuousAt (fun p : ℝ ↦ -Real.log (1 - p ^ (1 / α))) (1 / 2) :=
      ((continuousAt_const.sub hpow).log hsub_pos.ne').neg
    exact continuousAt_const.add ((hnlog.rpow_const (Or.inl hnlog_pos.ne')).const_mul σ)
  have hq_lim : Tendsto (fun p : ℝ ↦ μ.quantile (1 - p)) (𝓝 (1 / 2))
      (𝓝 (μ.quantile (1 / 2))) := by
    have hmed := quantile_expFrechetMeasure hα hlam hσ m (p := 1 / 2) ⟨by norm_num, by norm_num⟩
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12] at hmed
    refine (hq_cont.tendsto.congr' ?_).trans (le_of_eq (by rw [hmed]))
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with p hp
    have h1p_mem : 1 - p ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
    rw [quantile_expFrechetMeasure hα hlam hσ m h1p_mem, sub_sub_cancel]
  have hcoef : Tendsto (fun p : ℝ ↦ 2 * ((1 - p) / p)) (𝓝 (1 / 2)) (𝓝 2) := by
    have hc : ContinuousAt (fun p : ℝ ↦ 2 * ((1 - p) / p)) (1 / 2) :=
      continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).div continuousAt_id
        (by norm_num))
    have hval : (2 : ℝ) * ((1 - 1 / 2) / (1 / 2)) = 2 := by norm_num
    have hct := hc.tendsto
    rwa [hval] at hct
  have hfull : Tendsto (asymRightFence μ) (𝓝 (1 / 2)) (𝓝 (μ.quantile (1 / 2))) := by
    have hlim :=
      hq_lim.add (hcoef.mul (hq_lim.sub (tendsto_const_nhds (x := μ.quantile (1 / 2)))))
    simpa only [sub_self, mul_zero, add_zero, ← asymRightFence_def] using hlim
  exact hfull.mono_left nhdsWithin_le_nhds

/-- At `p = 1 / 2`, the probability for asymmetric right outside values of any valid
`expFrechetMeasure α lam m σ` (`0 < α`, `0 < lam`, `0 < σ`) equals `1 / 2`, independent of
`(α, lam, m, σ)`. -/
theorem asymRightOutsideProb_expFrechetMeasure_one_half {α lam σ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) :
    asymRightOutsideProb (expFrechetMeasure α lam m σ) (1 / 2) = 1 / 2 := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam hσ m
  exact asymRightOutsideProb_one_half _ (continuous_cdf_expFrechetMeasure hα hlam hσ m)

/-- Uninformative boundary limit: as `p → (1 / 2)⁻`, `asymRightOutsideProb` for
`expFrechetMeasure α lam m σ` (`0 < α`, `0 < lam`, `0 < σ`) converges to `1 / 2`. -/
theorem tendsto_asymRightOutsideProb_expFrechetMeasure_one_half {α lam σ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) :
    Tendsto (asymRightOutsideProb (expFrechetMeasure α lam m σ)) (𝓝[≤] (1 / 2)) (𝓝 (1 / 2)) := by
  let _ : IsProbabilityMeasure (expFrechetMeasure α lam m σ) :=
    isProbabilityMeasure_expFrechetMeasure hα hlam hσ m
  have hrf : Tendsto (asymRightFence (expFrechetMeasure α lam m σ)) (𝓝[≤] (1 / 2))
      (𝓝 (asymRightFence (expFrechetMeasure α lam m σ) (1 / 2))) := by
    simpa only [asymRightFence_one_half] using
      tendsto_asymRightFence_expFrechetMeasure_one_half hα hlam hσ m
  have hlim : Tendsto
      (fun p ↦ 1 - cdf (expFrechetMeasure α lam m σ)
        (asymRightFence (expFrechetMeasure α lam m σ) p)) (𝓝[≤] (1 / 2))
      (𝓝 (1 - cdf (expFrechetMeasure α lam m σ)
        (asymRightFence (expFrechetMeasure α lam m σ) (1 / 2)))) :=
    tendsto_const_nhds.sub (((continuous_cdf_expFrechetMeasure hα hlam hσ m).tendsto _).comp hrf)
  simp_rw [← asymRightOutsideProb_eq_one_sub_cdf] at hlim
  rwa [asymRightOutsideProb_expFrechetMeasure_one_half hα hlam hσ m] at hlim

/-- Permutation symmetry of `IsIapoSolution` in the pair of levels `(p₁, p₂)`. -/
theorem isIapoSolution_comm {n : ℕ} [NeZero n] {x : Fin n → ℝ} {m σ p₁ p₂ α lam : ℝ} :
    IsIapoSolution x m σ p₁ p₂ α lam ↔ IsIapoSolution x m σ p₂ p₁ α lam := by
  rw [isIapoSolution_iff, isIapoSolution_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_comm

/-- Under the non-degeneracy conditions for `(p₁, p₂)`, `iapoLambda` is invariant under swapping the
two probability levels `(p₁, p₂)` and `(p₂, p₁)`. -/
theorem iapoLambda_comm_of_outsideFreq_lt {n : ℕ} [NeZero n] {x : Fin n → ℝ} {m σ p₁ p₂ : ℝ}
    (hσ : 0 < σ) (hm : m < empiricalAsymRightFence x p₂) (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2))
    (hq₁ : 0 < empiricalAsymRightOutsideFreq x p₁)
    (hq₁₂ : empiricalAsymRightOutsideFreq x p₁ < empiricalAsymRightOutsideFreq x p₂) :
    iapoLambda x m σ p₂ p₁ = iapoLambda x m σ p₁ p₂ := by
  have hz₂ : 0 < (empiricalAsymRightFence x p₂ - m) / σ := div_pos (sub_pos.mpr hm) hσ
  have hz₁ : 0 < (empiricalAsymRightFence x p₁ - m) / σ :=
    div_pos (sub_pos.mpr (hm.trans (empiricalAsymRightFence_lt_of_outsideFreq_lt hq₁₂))) hσ
  have hq₂_lt_one : empiricalAsymRightOutsideFreq x p₂ < 1 :=
    (empiricalAsymRightOutsideFreq_le_one_half x hp₂).trans_lt (by norm_num)
  have hlq₁_ne : Real.log (empiricalAsymRightOutsideFreq x p₁) ≠ 0 :=
    (Real.log_neg hq₁ (hq₁₂.trans hq₂_lt_one)).ne
  have hlq₂_ne : Real.log (empiricalAsymRightOutsideFreq x p₂) ≠ 0 :=
    (Real.log_neg (hq₁.trans hq₁₂) hq₂_lt_one).ne
  let F : (ℝ → Prop) → ℝ := fun P ↦
    @dite ℝ (∃ lam : ℝ, P lam) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)
  have hpred : (fun lam : ℝ ↦ 0 < lam ∧
      (1 - Real.exp (-(((empiricalAsymRightFence x p₁ - m) / σ) ^ (-lam)))) ^
        iapoLogRatio x p₂ p₁ =
        1 - Real.exp (-(((empiricalAsymRightFence x p₂ - m) / σ) ^ (-lam)))) =
      (fun lam : ℝ ↦ 0 < lam ∧
      (1 - Real.exp (-(((empiricalAsymRightFence x p₂ - m) / σ) ^ (-lam)))) ^
        iapoLogRatio x p₁ p₂ =
        1 - Real.exp (-(((empiricalAsymRightFence x p₁ - m) / σ) ^ (-lam)))) := by
    ext lam
    refine and_congr_right fun _ ↦ ?_
    have hu₁ := one_sub_exp_neg_rpow_mem_Ioo_of_pos hz₁ lam
    have hu₂ := one_sub_exp_neg_rpow_mem_Ioo_of_pos hz₂ lam
    rw [← Real.log_injOn_pos.eq_iff (Real.rpow_pos_of_pos hu₁.1 _) hu₂.1,
      ← Real.log_injOn_pos.eq_iff (Real.rpow_pos_of_pos hu₂.1 _) hu₁.1,
      Real.log_rpow hu₁.1, Real.log_rpow hu₂.1, iapoLogRatio_eq_div, iapoLogRatio_eq_div]
    constructor <;> intro h <;> field_simp [hlq₁_ne, hlq₂_ne] at h ⊢ <;> linarith
  rw [iapoLambda_def, iapoLambda_def]; exact congrArg F hpred

/-- Whenever `IsIapoSolution x m σ p₁ p₂ α lam` holds under the non-degeneracy conditions on
`(p₁, p₂)`, evaluating `iapoAlpha` in the swapped order `(p₂, p₁)` also recovers `α`. -/
theorem IsIapoSolution.iapoAlpha_comm {n : ℕ} [NeZero n] {x : Fin n → ℝ} {m σ p₁ p₂ α lam : ℝ}
    (hσ : 0 < σ) (hm : m < empiricalAsymRightFence x p₂) (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2))
    (hq₁ : 0 < empiricalAsymRightOutsideFreq x p₁)
    (hq₁₂ : empiricalAsymRightOutsideFreq x p₁ < empiricalAsymRightOutsideFreq x p₂)
    (hsol : IsIapoSolution x m σ p₁ p₂ α lam) :
    iapoAlpha x m σ p₂ p₁ = α := by
  have hlam_eq : iapoLambda x m σ p₂ p₁ = lam :=
    (iapoLambda_comm_of_outsideFreq_lt hσ hm hp₂ hq₁ hq₁₂).trans
      (hsol.iapoLambda_eq hσ hm hp₂ hq₁ hq₁₂)
  obtain ⟨_, _, _, hlog₂⟩ := (isIapoSolution_iff_log_eq hσ hm hq₁ hq₁₂).mp hsol
  have hz₂ : 0 < (empiricalAsymRightFence x p₂ - m) / σ := div_pos (sub_pos.mpr hm) hσ
  have hu₂ := one_sub_exp_neg_rpow_mem_Ioo_of_pos hz₂ lam
  rw [iapoAlpha_def, hlam_eq, hlog₂, mul_div_cancel_right₀ _ (Real.log_neg hu₂.1 hu₂.2).ne]

end PopulationIdentities

/-! ### 2. Almost-Sure Strong Consistency in the Exponentiated Fréchet Model -/

section StrongConsistency

/-- Almost-sure convergence of empirical asymmetric right `p`-fences for pairwise independent
observations with marginal law `expFrechetMeasure α lam m σ` (`0 < α`, `0 < lam`, `0 < σ`) at
`p ∈ Set.Ioc 0 (1 / 2)`. -/
theorem ae_tendsto_empiricalAsymRightFence_expFrechetMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α lam m σ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, P.map (X i) = expFrechetMeasure α lam m σ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ empiricalAsymRightFence (fun j : Fin (n + 1) ↦ X j ω) p)
      atTop (𝓝 (asymRightFence (expFrechetMeasure α lam m σ) p)) := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam hσ m
  exact ae_tendsto_empiricalAsymRightFence (continuous_cdf_expFrechetMeasure hα hlam hσ m)
    isOpen_Ioi ordConnected_Ioi (ae_gt_expFrechetMeasure α lam m σ)
    (strictMonoOn_cdf_expFrechetMeasure hα hlam hσ m) hX hmap hindep hp

/-- Almost-sure convergence of empirical asymmetric left `p`-fences for pairwise independent
observations with marginal law `expFrechetMeasure α lam m σ` (`0 < α`, `0 < lam`, `0 < σ`) at
`p ∈ Set.Ioc 0 (1 / 2)`. -/
theorem ae_tendsto_empiricalAsymLeftFence_expFrechetMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α lam m σ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, P.map (X i) = expFrechetMeasure α lam m σ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ empiricalAsymLeftFence (fun j : Fin (n + 1) ↦ X j ω) p)
      atTop (𝓝 (asymLeftFence (expFrechetMeasure α lam m σ) p)) := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam hσ m
  exact ae_tendsto_empiricalAsymLeftFence (continuous_cdf_expFrechetMeasure hα hlam hσ m)
    isOpen_Ioi ordConnected_Ioi (ae_gt_expFrechetMeasure α lam m σ)
    (strictMonoOn_cdf_expFrechetMeasure hα hlam hσ m) hX hmap hindep hp

/-- Almost-sure convergence of empirical asymmetric right `p`-outside relative frequencies for
pairwise independent observations with marginal law `expFrechetMeasure α lam m σ` (`0 < α`,
`0 < lam`, `0 < σ`) at `p ∈ Set.Ioc 0 (1 / 2)`. -/
theorem ae_tendsto_empiricalAsymRightOutsideFreq_expFrechetMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α lam m σ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, P.map (X i) = expFrechetMeasure α lam m σ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ empiricalAsymRightOutsideFreq (fun j : Fin (n + 1) ↦ X j ω) p)
      atTop (𝓝 (asymRightOutsideProb (expFrechetMeasure α lam m σ) p)) := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam hσ m
  exact ae_tendsto_empiricalAsymRightOutsideFreq (continuous_cdf_expFrechetMeasure hα hlam hσ m)
    isOpen_Ioi ordConnected_Ioi (ae_gt_expFrechetMeasure α lam m σ)
    (strictMonoOn_cdf_expFrechetMeasure hα hlam hσ m) hX hmap hindep hp

/-- Almost-sure convergence of empirical asymmetric left `p`-outside relative frequencies for
pairwise independent observations with marginal law `expFrechetMeasure α lam m σ` (`0 < α`,
`0 < lam`, `0 < σ`) at `p ∈ Set.Ioc 0 (1 / 2)`. -/
theorem ae_tendsto_empiricalAsymLeftOutsideFreq_expFrechetMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α lam m σ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, P.map (X i) = expFrechetMeasure α lam m σ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ empiricalAsymLeftOutsideFreq (fun j : Fin (n + 1) ↦ X j ω) p)
      atTop (𝓝 (asymLeftOutsideProb (expFrechetMeasure α lam m σ) p)) := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam hσ m
  exact ae_tendsto_empiricalAsymLeftOutsideFreq (continuous_cdf_expFrechetMeasure hα hlam hσ m)
    isOpen_Ioi ordConnected_Ioi (ae_gt_expFrechetMeasure α lam m σ)
    (strictMonoOn_cdf_expFrechetMeasure hα hlam hσ m) hX hmap hindep hp

/-- Headline strong consistency theorem for IAPO estimators in the Exponentiated Fréchet model: for
pairwise independent measurable observations `X : ℕ → Ω → ℝ` with common marginal law
`expFrechetMeasure α lam m σ` (`0 < α`, `0 < lam`, `0 < σ`) and any levels `0 < p₁ < p₂ ≤ 1 / 2`,
almost surely `(iapoAlpha, iapoLambda)` eventually solves the IAPO system and `iapoLambda → lam`,
`iapoAlpha → α`, `iapoTailIndex → α * lam`, and `iapoQuantile · p → quantile p` for all
`p ∈ Set.Ioo 0 1`. -/
theorem ae_tendsto_iapoEstimators_expFrechetMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α lam m σ p₁ p₂ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ)
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ ≤ 1 / 2)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, P.map (X i) = expFrechetMeasure α lam m σ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) :
    ∀ᵐ ω ∂P,
      (∀ᶠ n : ℕ in atTop, IsIapoSolution (fun j : Fin (n + 1) ↦ X j ω) m σ p₁ p₂
          (iapoAlpha (fun j : Fin (n + 1) ↦ X j ω) m σ p₁ p₂)
          (iapoLambda (fun j : Fin (n + 1) ↦ X j ω) m σ p₁ p₂)) ∧
        Tendsto (fun n : ℕ ↦ iapoLambda (fun j : Fin (n + 1) ↦ X j ω) m σ p₁ p₂)
          atTop (𝓝 lam) ∧
        Tendsto (fun n : ℕ ↦ iapoAlpha (fun j : Fin (n + 1) ↦ X j ω) m σ p₁ p₂)
          atTop (𝓝 α) ∧
        Tendsto (fun n : ℕ ↦ iapoTailIndex (fun j : Fin (n + 1) ↦ X j ω) m σ p₁ p₂)
          atTop (𝓝 (α * lam)) ∧
        ∀ p ∈ Set.Ioo 0 1,
          Tendsto (fun n : ℕ ↦ iapoQuantile (fun j : Fin (n + 1) ↦ X j ω) m σ p₁ p₂ p)
            atTop (𝓝 ((expFrechetMeasure α lam m σ).quantile p)) := by
  let Q := expFrechetMeasure α lam m σ
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_expFrechetMeasure hα hlam hσ m
  have hp₁_Ioc : p₁ ∈ Set.Ioc 0 (1 / 2) := ⟨hp₁, hp₁₂.le.trans hp₂⟩
  have hp₂_Ioc : p₂ ∈ Set.Ioc 0 (1 / 2) := ⟨hp₁.trans hp₁₂, hp₂⟩
  have hm : m < asymRightFence Q p₂ := lt_asymRightFence_expFrechetMeasure hα hlam hσ m hp₂_Ioc
  have hr : asymRightFence Q p₂ < asymRightFence Q p₁ :=
    strictAntiOn_asymRightFence Q hp₁_Ioc hp₂_Ioc hp₁₂
  filter_upwards [
    ae_tendsto_empiricalAsymRightFence_expFrechetMeasure hα hlam hσ hX hmap hindep hp₁_Ioc,
    ae_tendsto_empiricalAsymRightFence_expFrechetMeasure hα hlam hσ hX hmap hindep hp₂_Ioc,
    ae_tendsto_empiricalAsymRightOutsideFreq_expFrechetMeasure hα hlam hσ hX hmap hindep hp₁_Ioc,
    ae_tendsto_empiricalAsymRightOutsideFreq_expFrechetMeasure hα hlam hσ hX hmap hindep hp₂_Ioc]
    with ω hr₁ hr₂ hq₁ hq₂
  rw [asymRightOutsideProb_expFrechetMeasure_eq_rpow_sub_div hα hlam hσ m hp₁_Ioc] at hq₁
  rw [asymRightOutsideProb_expFrechetMeasure_eq_rpow_sub_div hα hlam hσ m hp₂_Ioc] at hq₂
  obtain ⟨hsol, hlam_lim, hα_lim, htail_lim, hquant_lim⟩ :=
    tendsto_iapoEstimators_of_tendsto hα hlam hσ hp₂_Ioc hm hr hr₁ hr₂ hq₁ hq₂
  refine ⟨hsol, hlam_lim, hα_lim, htail_lim, fun p hp ↦ ?_⟩
  rw [quantile_expFrechetMeasure hα hlam hσ m hp]
  exact hquant_lim p hp

/-- Canonical countable-product strong consistency of all four IAPO estimators on
`Measure.infinitePi (fun _ : ℕ ↦ expFrechetMeasure α lam m σ)` for `0 < α`, `0 < lam`, `0 < σ`,
`m : ℝ`, and `0 < p₁ < p₂ ≤ 1 / 2`. -/
theorem ae_tendsto_iapoEstimators_infinitePi_expFrechetMeasure
    {α lam σ p₁ p₂ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ)
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ ≤ 1 / 2) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ expFrechetMeasure α lam m σ),
      (∀ᶠ n : ℕ in atTop, IsIapoSolution (fun j : Fin (n + 1) ↦ x j) m σ p₁ p₂
          (iapoAlpha (fun j : Fin (n + 1) ↦ x j) m σ p₁ p₂)
          (iapoLambda (fun j : Fin (n + 1) ↦ x j) m σ p₁ p₂)) ∧
        Tendsto (fun n : ℕ ↦ iapoLambda (fun j : Fin (n + 1) ↦ x j) m σ p₁ p₂)
          atTop (𝓝 lam) ∧
        Tendsto (fun n : ℕ ↦ iapoAlpha (fun j : Fin (n + 1) ↦ x j) m σ p₁ p₂)
          atTop (𝓝 α) ∧
        Tendsto (fun n : ℕ ↦ iapoTailIndex (fun j : Fin (n + 1) ↦ x j) m σ p₁ p₂)
          atTop (𝓝 (α * lam)) ∧
        ∀ p ∈ Set.Ioo 0 1,
          Tendsto (fun n : ℕ ↦ iapoQuantile (fun j : Fin (n + 1) ↦ x j) m σ p₁ p₂ p)
            atTop (𝓝 ((expFrechetMeasure α lam m σ).quantile p)) := by
  let _ : IsProbabilityMeasure (expFrechetMeasure α lam m σ) :=
    isProbabilityMeasure_expFrechetMeasure hα hlam hσ m
  exact ae_tendsto_iapoEstimators_expFrechetMeasure hα hlam hσ hp₁ hp₁₂ hp₂
    (fun i ↦ measurable_pi_apply i)
    (fun i ↦ (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ expFrechetMeasure α lam m σ) i).map_eq)
    (fun _ _ hij ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ expFrechetMeasure α lam m σ)
      (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) (fun _ ↦ measurable_id)).indepFun hij)

end StrongConsistency

/-! ### 3. Simulation-Grid Specialization `(1 / 5, 1 / 3)` and Joint Benchmark Witness -/

section SimulationBenchmark

/-- Countable-product strong consistency of the IAPO estimators for standard
`expFrechetMeasure α lam 0 1` (`0 < α`, `0 < lam`) at the simulation grid
`(p₁, p₂) = (1 / 5, 1 / 3)`. -/
theorem ae_tendsto_iapoEstimators_simulation_grid {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ expFrechetMeasure α lam 0 1),
      (∀ᶠ n : ℕ in atTop, IsIapoSolution (fun j : Fin (n + 1) ↦ x j) 0 1 (1 / 5) (1 / 3)
          (iapoAlpha (fun j : Fin (n + 1) ↦ x j) 0 1 (1 / 5) (1 / 3))
          (iapoLambda (fun j : Fin (n + 1) ↦ x j) 0 1 (1 / 5) (1 / 3))) ∧
        Tendsto (fun n : ℕ ↦ iapoLambda (fun j : Fin (n + 1) ↦ x j) 0 1 (1 / 5) (1 / 3))
          atTop (𝓝 lam) ∧
        Tendsto (fun n : ℕ ↦ iapoAlpha (fun j : Fin (n + 1) ↦ x j) 0 1 (1 / 5) (1 / 3))
          atTop (𝓝 α) ∧
        Tendsto (fun n : ℕ ↦ iapoTailIndex (fun j : Fin (n + 1) ↦ x j) 0 1 (1 / 5) (1 / 3))
          atTop (𝓝 (α * lam)) ∧
        ∀ p ∈ Set.Ioo 0 1,
          Tendsto (fun n : ℕ ↦ iapoQuantile (fun j : Fin (n + 1) ↦ x j) 0 1 (1 / 5) (1 / 3) p)
            atTop (𝓝 ((expFrechetMeasure α lam 0 1).quantile p)) :=
  ae_tendsto_iapoEstimators_infinitePi_expFrechetMeasure hα hlam one_pos 0
    (by norm_num) (by norm_num) (by norm_num)

/-- Concrete joint benchmark at `(α, lam, m, σ) = (1 / 2, 13 / 10, 0, 1)` and grid
`(p₁, p₂) = (1 / 5, 1 / 3)`: `expFrechetMeasure (1 / 2) (13 / 10) 0 1` is a probability measure
whose right tail is regularly varying with index `-(13 / 20)`, its theoretical asymmetric right
fences and outside probabilities are strictly ordered inside `(0, ∞)` and `(0, 1 / 2)`, and there
exists a strictly positive realization `x : ℕ → ℝ` along which `(iapoAlpha, iapoLambda)` eventually
solves the IAPO equations and `(iapoLambda, iapoAlpha, iapoTailIndex)` converges to
`(13 / 10, 1 / 2, 13 / 20)`. -/
theorem simulation_benchmark_expFrechetMeasure_half_thirteenTenths :
    IsProbabilityMeasure (expFrechetMeasure (1 / 2) (13 / 10) 0 1) ∧
      Asymptotics.IsRegularlyVarying
        (fun x ↦ 1 - cdf (expFrechetMeasure (1 / 2) (13 / 10) 0 1) x) (-(13 / 20)) ∧
      0 < asymRightFence (expFrechetMeasure (1 / 2) (13 / 10) 0 1) (1 / 3) ∧
      asymRightFence (expFrechetMeasure (1 / 2) (13 / 10) 0 1) (1 / 3) <
        asymRightFence (expFrechetMeasure (1 / 2) (13 / 10) 0 1) (1 / 5) ∧
      0 < asymRightOutsideProb (expFrechetMeasure (1 / 2) (13 / 10) 0 1) (1 / 5) ∧
      asymRightOutsideProb (expFrechetMeasure (1 / 2) (13 / 10) 0 1) (1 / 5) <
        asymRightOutsideProb (expFrechetMeasure (1 / 2) (13 / 10) 0 1) (1 / 3) ∧
      asymRightOutsideProb (expFrechetMeasure (1 / 2) (13 / 10) 0 1) (1 / 3) < 1 / 2 ∧
      ∃ x : ℕ → ℝ, (∀ n, 0 < x n) ∧
        (∀ᶠ n : ℕ in atTop, IsIapoSolution (fun j : Fin (n + 1) ↦ x j) 0 1 (1 / 5) (1 / 3)
          (iapoAlpha (fun j : Fin (n + 1) ↦ x j) 0 1 (1 / 5) (1 / 3))
          (iapoLambda (fun j : Fin (n + 1) ↦ x j) 0 1 (1 / 5) (1 / 3))) ∧
        Tendsto (fun n : ℕ ↦ iapoLambda (fun j : Fin (n + 1) ↦ x j) 0 1 (1 / 5) (1 / 3))
          atTop (𝓝 (13 / 10)) ∧
        Tendsto (fun n : ℕ ↦ iapoAlpha (fun j : Fin (n + 1) ↦ x j) 0 1 (1 / 5) (1 / 3))
          atTop (𝓝 (1 / 2)) ∧
        Tendsto (fun n : ℕ ↦ iapoTailIndex (fun j : Fin (n + 1) ↦ x j) 0 1 (1 / 5) (1 / 3))
          atTop (𝓝 (13 / 20)) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hlam : (0 : ℝ) < 13 / 10 := by norm_num
  let Q := expFrechetMeasure (1 / 2) (13 / 10) 0 1
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_expFrechetMeasure hα hlam one_pos 0
  have hprod : (1 / 2 : ℝ) * (13 / 10) = 13 / 20 := by norm_num
  have hrv : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf Q x) (-(13 / 20)) := by
    rw [← hprod]
    exact isRegularlyVarying_one_sub_cdf_expFrechetMeasure hα hlam one_pos 0
  have hpos_ae : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ n : ℕ, 0 < x n :=
    ae_all_iff.mpr fun n ↦
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) n).quasiMeasurePreserving.ae
        (ae_gt_expFrechetMeasure (1 / 2) (13 / 10) 0 1)
  refine ⟨inferInstance, hrv,
    asymRightFence_expFrechetMeasure_zero_one_pos hα hlam ⟨by norm_num, by norm_num⟩,
    strictAntiOn_asymRightFence Q ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num),
    asymRightOutsideProb_expFrechetMeasure_pos hα hlam one_pos 0 (1 / 5),
    strictMonoOn_asymRightOutsideProb_expFrechetMeasure hα hlam one_pos 0
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num),
    asymRightOutsideProb_expFrechetMeasure_lt_one_half hα hlam one_pos 0
      ⟨by norm_num, by norm_num⟩,
    (hpos_ae.and (ae_tendsto_iapoEstimators_simulation_grid hα hlam)).exists.imp ?_⟩
  rintro x ⟨hx_pos, hsol, hlam_lim, hα_lim, htail_lim, -⟩
  rw [hprod] at htail_lim
  exact ⟨hx_pos, hsol, hlam_lim, hα_lim, htail_lim⟩

end SimulationBenchmark

end Papers.arxiv_2506_12743
