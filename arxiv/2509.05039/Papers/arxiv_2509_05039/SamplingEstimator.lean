module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Christian Rohde, "Numerical
   approximations to statistical conservation laws for scalar hyperbolic equations",
   arXiv:2509.05039, https://arxiv.org/abs/2509.05039. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.Regression
public import Mathlib.Probability.StrongLaw
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Independence.InfinitePi

import TauCeti.Probability.Density

/-!
# Sampling-Based Drift Estimator and Backward Euler Characteristic Scheme

Formalization of the first half of Section 4 (, lines 436–494) of Qian Huang
and Christian Rohde, *Numerical approximations to statistical conservation laws for scalar
hyperbolic equations* (`arXiv:2509.05039`, `SPP_scalar.tex`).

## Main declarations

* **Uniform box kernel & Nadaraya–Watson estimator**:
  * `Papers.arxiv_2509_05039.uniformBoxKernel`, `uniformBoxKernel_def`,
    `uniformBoxKernel_apply`, `uniformBoxKernel_nonneg`, `measurable_uniformBoxKernel`,
    `uniformBoxKernel_eq_indicator`: uniform box kernel
    $K_h(z) = h^{-1} \mathbf{1}_{|z| \le h / 2}$.
  * `Papers.arxiv_2509_05039.samplingDriftEstimator`, `samplingDriftEstimator_def`,
    `samplingDriftEstimator_apply`, `samplingDriftEstimator_of_denom_eq_zero`,
    `samplingDriftEstimator_of_denom_ne_zero`, `samplingDriftEstimator_eq_nadarayaWatsonEstimator`,
    `samplingDriftEstimator_eq_nadarayaWatsonEstimator_mul`, `abs_samplingDriftEstimator_le`,
    `abs_samplingDriftEstimator_le_iSup`: sampling drift estimator $\hat{m}_N$, identification
    with `ProbabilityTheory.nadarayaWatsonEstimator`, and
    supremum bounds.
* **Fixed-bandwidth LLN bias convergence & witness (`lines 489–493`)**:
  * `Papers.arxiv_2509_05039.tendsto_samplingDriftEstimator_ae`: almost-sure convergence of
    $\hat{m}_N(t, x, v)$ as $N \to \infty$ at fixed bandwidth $h_v > 0$.
  * `Papers.arxiv_2509_05039.samplingDriftEstimator_limit_eq_integral_density`,
    `Papers.arxiv_2509_05039.tendsto_samplingDriftEstimator_ae_of_density`: joint-density and
    marginal integral representation (`line 491`).
  * `Papers.arxiv_2509_05039.samplingDriftEstimator_bias_witness`: fixed-bandwidth bias witness
    on `Uniform(-1, 1)` with $W = U^2$ at $v = 0$.
* **Algorithm 1 Euler backward characteristic discretization**:
  * `Papers.arxiv_2509_05039.scleEstimatorFromSamples`,
    `Papers.arxiv_2509_05039.scleBackwardEulerStep`,
    `Papers.arxiv_2509_05039.scleBackwardEulerState`,
    `Papers.arxiv_2509_05039.scleEulerApproxCDF`, with exact time-step invariants and one-step
    characteristic consistency bounds.

## Source correspondence

* `SPP_scalar.tex`, Section 4 (, lines 436–494):
  , , , and fixed-$h_v$ LLN bias
  formula (`lines 489–493`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_05039

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal NNReal ProbabilityTheory

/-! ### 1. Uniform box kernel (`eq:kerconst`) and sampling drift estimator (`eq:estimator`) -/

section UniformBoxKernel

/-- Uniform box kernel $K_h(z) = h^{-1} \mathbf{1}_{|z| \le h / 2}$ (`eq:kerconst`). -/
@[expose] def uniformBoxKernel (h z : ℝ) : ℝ := if |z| ≤ h / 2 then h⁻¹ else 0

lemma uniformBoxKernel_def (h : ℝ) :
    uniformBoxKernel h = fun z ↦ if |z| ≤ h / 2 then h⁻¹ else 0 := rfl

@[grind =]
lemma uniformBoxKernel_apply (h z : ℝ) :
    uniformBoxKernel h z = if |z| ≤ h / 2 then h⁻¹ else 0 := rfl

/-- Nonnegativity of `uniformBoxKernel` for every bandwidth `h : ℝ` and argument `z : ℝ`. -/
lemma uniformBoxKernel_nonneg (h z : ℝ) : 0 ≤ uniformBoxKernel h z := by
  rw [uniformBoxKernel_apply]; split_ifs with hz
  · rcases lt_or_ge 0 h with hh | hh
    · positivity
    · have hz0 := abs_nonneg z; simp [show h = 0 by linarith]
  · exact le_rfl

/-- Measurability of `uniformBoxKernel h`. -/
lemma measurable_uniformBoxKernel (h : ℝ) : Measurable (uniformBoxKernel h) :=
  measurable_const.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const

/-- Indicator representation of `uniformBoxKernel`. -/
lemma uniformBoxKernel_eq_indicator (h z : ℝ) :
    uniformBoxKernel h z = (Set.Icc (-(h / 2)) (h / 2)).indicator (fun _ ↦ h⁻¹) z := by
  rw [uniformBoxKernel_apply, Set.indicator_apply]
  by_cases hz : |z| ≤ h / 2
  · have hz' : z ∈ Set.Icc (-(h / 2)) (h / 2) := abs_le.mp hz; simp [hz, hz']
  · have hz' : z ∉ Set.Icc (-(h / 2)) (h / 2) := fun hm ↦ hz (abs_le.mpr hm); simp [hz, hz']

private lemma uniformBoxKernel_one_div_eq_mul {h u : ℝ} (hh : 0 < h) :
    uniformBoxKernel 1 (|u| / h) = h * uniformBoxKernel h u := by
  rw [uniformBoxKernel_apply, uniformBoxKernel_apply]
  by_cases hu : |u| ≤ h / 2
  · have hu' : |(|u| / h)| ≤ 2⁻¹ := by
      rw [abs_of_nonneg (div_nonneg (abs_nonneg u) hh.le), div_le_iff₀ hh]; linarith
    simp [hu, hu', hh.ne']
  · have hu' : ¬ |(|u| / h)| ≤ 2⁻¹ := by
      rw [abs_of_nonneg (div_nonneg (abs_nonneg u) hh.le), div_le_iff₀ hh]; linarith
    simp [hu, hu']

end UniformBoxKernel

section SamplingDriftEstimator

/-- Sampling-based Nadaraya–Watson drift estimator $\hat{m}_N(t, x, v)$ (`eq:estimator`) with
uniform box kernel `uniformBoxKernel h`, defaulting to `0` when the kernel denominator vanishes. -/
@[expose] def samplingDriftEstimator {N : ℕ} (ε h : ℝ) (uSamples lapSamples : Fin N → ℝ)
    (v : ℝ) : ℝ :=
  if (∑ i : Fin N, uniformBoxKernel h (uSamples i - v)) ≠ 0 then
    (ε * ∑ i : Fin N, lapSamples i * uniformBoxKernel h (uSamples i - v)) /
      (∑ i : Fin N, uniformBoxKernel h (uSamples i - v))
  else 0

lemma samplingDriftEstimator_def {N : ℕ} (ε h : ℝ) (uSamples lapSamples : Fin N → ℝ) :
    samplingDriftEstimator ε h uSamples lapSamples = fun v ↦
      if (∑ i : Fin N, uniformBoxKernel h (uSamples i - v)) ≠ 0 then
        (ε * ∑ i : Fin N, lapSamples i * uniformBoxKernel h (uSamples i - v)) /
          (∑ i : Fin N, uniformBoxKernel h (uSamples i - v))
      else 0 := rfl

lemma samplingDriftEstimator_apply {N : ℕ} (ε h : ℝ) (uSamples lapSamples : Fin N → ℝ) (v : ℝ) :
    samplingDriftEstimator ε h uSamples lapSamples v =
      if (∑ i : Fin N, uniformBoxKernel h (uSamples i - v)) ≠ 0 then
        (ε * ∑ i : Fin N, lapSamples i * uniformBoxKernel h (uSamples i - v)) /
          (∑ i : Fin N, uniformBoxKernel h (uSamples i - v))
      else 0 := rfl

/-- When the kernel denominator vanishes, `samplingDriftEstimator` evaluates to `0`. -/
lemma samplingDriftEstimator_of_denom_eq_zero {N : ℕ} (ε h : ℝ) (uSamples lapSamples : Fin N → ℝ)
    {v : ℝ} (h0 : ∑ i : Fin N, uniformBoxKernel h (uSamples i - v) = 0) :
    samplingDriftEstimator ε h uSamples lapSamples v = 0 := by
  rw [samplingDriftEstimator_apply, ite_eq_right_iff]; exact fun hne ↦ absurd h0 hne

/-- When the kernel denominator is nonzero, `samplingDriftEstimator` equals the normalized ratio. -/
lemma samplingDriftEstimator_of_denom_ne_zero {N : ℕ} (ε h : ℝ) (uSamples lapSamples : Fin N → ℝ)
    {v : ℝ} (hne : ∑ i : Fin N, uniformBoxKernel h (uSamples i - v) ≠ 0) :
    samplingDriftEstimator ε h uSamples lapSamples v =
      (ε * ∑ i : Fin N, lapSamples i * uniformBoxKernel h (uSamples i - v)) /
        (∑ i : Fin N, uniformBoxKernel h (uSamples i - v)) := by
  rw [samplingDriftEstimator_apply, ite_eq_left_iff]; exact fun hnot ↦ absurd hne hnot

private lemma nadarayaWatsonDenom_uniformBoxKernel_eq {N : ℕ} {h : ℝ} (hh : 0 < h)
    (uSamples : Fin N → ℝ) (v : ℝ) :
    nadarayaWatsonDenom (uniformBoxKernel 1) h uSamples v =
      h * ∑ i : Fin N, uniformBoxKernel h (uSamples i - v) := by
  rw [nadarayaWatsonDenom_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Real.dist_eq, abs_sub_comm, uniformBoxKernel_one_div_eq_mul hh]

/-- Exact identification of `samplingDriftEstimator` with
`ProbabilityTheory.nadarayaWatsonEstimator` for `0 < h`:
$\hat{m}_N = \varepsilon \, \hat{m}_{K_1, h}(u, \Delta_x u; v)$. -/
theorem samplingDriftEstimator_eq_nadarayaWatsonEstimator {N : ℕ} (ε : ℝ) {h : ℝ} (hh : 0 < h)
    (uSamples lapSamples : Fin N → ℝ) (v : ℝ) :
    samplingDriftEstimator ε h uSamples lapSamples v =
      ε * nadarayaWatsonEstimator (uniformBoxKernel 1) h uSamples lapSamples v := by
  rw [nadarayaWatsonEstimator_eq_ite, nadarayaWatsonDenom_uniformBoxKernel_eq hh uSamples v]
  by_cases h0 : ∑ i : Fin N, uniformBoxKernel h (uSamples i - v) = 0
  · rw [samplingDriftEstimator_of_denom_eq_zero _ _ _ _ h0, h0, mul_zero,
      ite_eq_left_iff.mpr fun _ ↦ absurd rfl (by assumption), mul_zero]
  · have hmul0 : h * ∑ i : Fin N, uniformBoxKernel h (uSamples i - v) ≠ 0 := mul_ne_zero hh.ne' h0
    rw [samplingDriftEstimator_of_denom_ne_zero _ _ _ _ h0,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq hmul0]
    have hnum : (∑ i : Fin N, uniformBoxKernel 1 (dist v (uSamples i) / h) * lapSamples i) =
        h * ∑ i : Fin N, lapSamples i * uniformBoxKernel h (uSamples i - v) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.dist_eq, abs_sub_comm, uniformBoxKernel_one_div_eq_mul hh]; ring
    rw [hnum]; field_simp [hh.ne', h0]

/-- Identification of `samplingDriftEstimator` with `ProbabilityTheory.nadarayaWatsonEstimator`
applied directly to the $\varepsilon$-scaled responses `fun i ↦ ε * lapSamples i`. -/
theorem samplingDriftEstimator_eq_nadarayaWatsonEstimator_mul {N : ℕ} (ε : ℝ) {h : ℝ} (hh : 0 < h)
    (uSamples lapSamples : Fin N → ℝ) (v : ℝ) :
    samplingDriftEstimator ε h uSamples lapSamples v =
      nadarayaWatsonEstimator (uniformBoxKernel 1) h uSamples (fun i ↦ ε * lapSamples i) v := by
  rw [samplingDriftEstimator_eq_nadarayaWatsonEstimator ε hh uSamples lapSamples v,
    nadarayaWatsonEstimator_eq_ite, nadarayaWatsonEstimator_eq_ite]
  split_ifs
  · ring
  · rw [mul_div_assoc', Finset.mul_sum]
    exact congrArg (· / _) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Pointwise bound on `samplingDriftEstimator` by `|ε| * M` whenever `0 ≤ M` and
`|lapSamples i| ≤ M` for all `i`, proved via `nadarayaWatsonEstimator_le` and
`le_nadarayaWatsonEstimator`. -/
theorem abs_samplingDriftEstimator_le {N : ℕ} (ε h : ℝ) (uSamples lapSamples : Fin N → ℝ)
    (v : ℝ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, |lapSamples i| ≤ M) :
    |samplingDriftEstimator ε h uSamples lapSamples v| ≤ |ε| * M := by
  rcases le_or_gt h 0 with hh | hh
  · have h0 : ∑ i : Fin N, uniformBoxKernel h (uSamples i - v) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [uniformBoxKernel_apply]; split_ifs
        · have hz0 := abs_nonneg (uSamples i - v); simp [show h = 0 by linarith]
        · rfl
    rw [samplingDriftEstimator_of_denom_eq_zero _ _ _ _ h0, abs_zero]
    exact mul_nonneg (abs_nonneg ε) hM0
  · rw [samplingDriftEstimator_eq_nadarayaWatsonEstimator ε hh, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε)
    by_cases hdenom : nadarayaWatsonDenom (uniformBoxKernel 1) h uSamples v = 0
    · rwa [nadarayaWatsonEstimator_of_denom_eq_zero _ hdenom, abs_zero]
    · exact abs_le.mpr
        ⟨le_nadarayaWatsonEstimator hdenom (uniformBoxKernel_nonneg 1)
            (fun i ↦ (abs_le.mp (hM i)).1),
          nadarayaWatsonEstimator_le hdenom (uniformBoxKernel_nonneg 1)
            (fun i ↦ (abs_le.mp (hM i)).2)⟩

/-- Supremum bound `|samplingDriftEstimator ε h uSamples lapSamples v| ≤ |ε| * ⨆ i, |lapSamples i|`
for nonempty sample size `[NeZero N]`. -/
theorem abs_samplingDriftEstimator_le_iSup {N : ℕ} [NeZero N] (ε h : ℝ)
    (uSamples lapSamples : Fin N → ℝ) (v : ℝ) :
    |samplingDriftEstimator ε h uSamples lapSamples v| ≤ |ε| * ⨆ i : Fin N, |lapSamples i| := by
  have hbdd : BddAbove (Set.range fun i : Fin N ↦ |lapSamples i|) :=
    (Set.finite_range _).bddAbove
  exact abs_samplingDriftEstimator_le ε h uSamples lapSamples v
    ((abs_nonneg (lapSamples 0)).trans (le_ciSup hbdd 0)) fun i ↦ le_ciSup hbdd i

end SamplingDriftEstimator

/-! ### 2. Fixed-bandwidth LLN bias convergence (`lines 489–493`) and witness -/

section FixedBandwidthLLN

private lemma abs_sub_le_iff_mem_Icc (x v h_v : ℝ) :
    |x - v| ≤ h_v / 2 ↔ x ∈ Set.Icc (v - h_v / 2) (v + h_v / 2) := by
  rw [Set.mem_Icc, abs_le]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma integrable_window_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U W : Ω → ℝ} (hU : AEMeasurable U μ) (hintW : Integrable W μ) (v h_v : ℝ) :
    Integrable (fun ω ↦ if |U ω - v| ≤ h_v / 2 then W ω else 0) μ := by
  have hg : Measurable (fun p : ℝ × ℝ ↦ if |p.1 - v| ≤ h_v / 2 then p.2 else 0) :=
    measurable_snd.ite
      (measurableSet_le (continuous_fst.sub continuous_const).abs.measurable measurable_const)
      measurable_const
  refine hintW.mono (hg.aestronglyMeasurable.comp_aemeasurable
    (hU.prodMk hintW.1.aemeasurable)) (Eventually.of_forall fun ω ↦ ?_)
  split_ifs <;> simp

private lemma integral_window_one_eq_measureReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} (hU : AEMeasurable U μ) (v h_v : ℝ) :
    ∫ ω, (if |U ω - v| ≤ h_v / 2 then (1 : ℝ) else 0) ∂μ =
      (μ {ω | |U ω - v| ≤ h_v / 2}).toReal := by
  let A : Set ℝ := Set.Icc (v - h_v / 2) (v + h_v / 2)
  have hA : MeasurableSet A := measurableSet_Icc
  have hpre : U ⁻¹' A = {ω | |U ω - v| ≤ h_v / 2} := by
    ext ω; exact (abs_sub_le_iff_mem_Icc (U ω) v h_v).symm
  have hind : (fun ω ↦ if |U ω - v| ≤ h_v / 2 then (1 : ℝ) else 0) =
      fun ω ↦ A.indicator (1 : ℝ → ℝ) (U ω) := by
    ext ω; rw [Set.indicator_apply, Pi.one_apply]
    by_cases hω : |U ω - v| ≤ h_v / 2
    · have hm : U ω ∈ A := (abs_sub_le_iff_mem_Icc (U ω) v h_v).mp hω; simp [hω, hm]
    · have hnm : U ω ∉ A := fun hm ↦ hω ((abs_sub_le_iff_mem_Icc (U ω) v h_v).mpr hm)
      simp [hω, hnm]
  rw [hind, ← integral_map (f := A.indicator (1 : ℝ → ℝ)) hU
      ((measurable_const : Measurable (fun _ : ℝ ↦ (1 : ℝ))).indicator hA).aestronglyMeasurable,
    integral_indicator_one hA, measureReal_def, Measure.map_apply_of_aemeasurable hU hA, hpre]

/-- Almost-sure convergence of the fixed-bandwidth sampling drift estimator (`lines 489–493`) for
i.i.d. pairs `(U i, W i)` via `ProbabilityTheory.strong_law_ae`. -/
theorem tendsto_samplingDriftEstimator_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (U W : ℕ → Ω → ℝ)
    (hpair_indep : Pairwise fun i j ↦ (fun ω ↦ (U i ω, W i ω)) ⟂ᵢ[μ] (fun ω ↦ (U j ω, W j ω)))
    (hpair_ident : ∀ i, IdentDistrib (fun ω ↦ (U i ω, W i ω)) (fun ω ↦ (U 0 ω, W 0 ω)) μ μ)
    (hintW : Integrable (W 0) μ) {ε h_v v : ℝ} (hh : 0 < h_v)
    (hpos : 0 < (μ {ω | |U 0 ω - v| ≤ h_v / 2}).toReal) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun N : ℕ ↦ samplingDriftEstimator (N := N) ε h_v (fun i ↦ U i ω) (fun i ↦ W i ω) v)
      atTop
      (𝓝 (ε * (∫ ω, (if |U 0 ω - v| ≤ h_v / 2 then W 0 ω else 0) ∂μ) /
        (μ {ω | |U 0 ω - v| ≤ h_v / 2}).toReal)) := by
  let φ : ℝ × ℝ → ℝ := fun p ↦ if |p.1 - v| ≤ h_v / 2 then p.2 else 0
  let ψ : ℝ × ℝ → ℝ := fun p ↦ if |p.1 - v| ≤ h_v / 2 then (1 : ℝ) else 0
  have hS : MeasurableSet {p : ℝ × ℝ | |p.1 - v| ≤ h_v / 2} :=
    measurableSet_le (continuous_fst.sub continuous_const).abs.measurable measurable_const
  have hφ : Measurable φ := measurable_snd.ite hS measurable_const
  have hψ : Measurable ψ := measurable_const.ite hS measurable_const
  have hU0 : AEMeasurable (U 0) μ :=
    measurable_fst.comp_aemeasurable (hpair_ident 0).aemeasurable_fst
  let Y : ℕ → Ω → ℝ := fun i ω ↦ φ (U i ω, W i ω)
  let Z : ℕ → Ω → ℝ := fun i ω ↦ ψ (U i ω, W i ω)
  have hZ_int : Integrable (Z 0) μ :=
    Integrable.of_bound (hψ.comp_aemeasurable (hpair_ident 0).aemeasurable_fst).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by dsimp only [Z, ψ]; split_ifs <;> norm_num)
  have hY_lln := strong_law_ae Y (integrable_window_mul hU0 hintW v h_v)
    (fun i j hij ↦ (hpair_indep hij).comp hφ hφ) (fun i ↦ (hpair_ident i).comp hφ)
  have hZ_lln := strong_law_ae Z hZ_int
    (fun i j hij ↦ (hpair_indep hij).comp hψ hψ) (fun i ↦ (hpair_ident i).comp hψ)
  filter_upwards [hY_lln, hZ_lln] with ω hYω hZω
  rw [integral_window_one_eq_measureReal hU0 v h_v] at hZω
  refine ((hYω.const_mul ε).div hZω hpos.ne').congr' ?_
  filter_upwards [hZω.eventually (lt_mem_nhds hpos), eventually_gt_atTop 0] with N hZN hN0
  have hZ_sum_pos : 0 < ∑ i : Fin N, Z i ω := by
    have hsum := pos_of_mul_pos_right (by simpa only [smul_eq_mul] using hZN)
      (inv_nonneg.mpr (Nat.cast_nonneg N))
    rwa [← Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω) N] at hsum
  have hdenom_eq :
      (∑ i : Fin N, uniformBoxKernel h_v (U i ω - v)) = h_v⁻¹ * ∑ i : Fin N, Z i ω := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Z, ψ]; rw [uniformBoxKernel_apply]; split_ifs <;> simp
  have hnum_eq : (∑ i : Fin N, W i ω * uniformBoxKernel h_v (U i ω - v)) =
      h_v⁻¹ * ∑ i : Fin N, Y i ω := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Y, φ]; rw [uniformBoxKernel_apply]; split_ifs <;> ring
  have hdenom_ne : ∑ i : Fin N, uniformBoxKernel h_v (U i ω - v) ≠ 0 :=
    hdenom_eq ▸ mul_ne_zero (inv_ne_zero hh.ne') hZ_sum_pos.ne'
  change ε * ((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, Y i ω) /
      ((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, Z i ω) = _
  rw [samplingDriftEstimator_of_denom_ne_zero _ _ _ _ hdenom_ne, hnum_eq, hdenom_eq,
    smul_eq_mul, smul_eq_mul, Fin.sum_univ_eq_sum_range (fun i ↦ Y i ω) N,
    Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω) N]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  field_simp [hh.ne', hN_ne, hZ_sum_pos.ne']

/-- Joint-density and marginal-density integral representation (`line 491`) of the fixed-bandwidth
LLN limit when `(W₀, U₀)` has joint density `𝔭 : ℝ × ℝ → ℝ` and `U₀` has marginal density `f`. -/
theorem samplingDriftEstimator_limit_eq_integral_density {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (U₀ W₀ : Ω → ℝ) (𝔭 : ℝ × ℝ → ℝ) (f : ℝ → ℝ)
    (hW₀ : Integrable W₀ μ) (h𝔭_meas : AEMeasurable 𝔭 volume) (h𝔭_nn : 0 ≤ᵐ[volume] 𝔭)
    (h𝔭 : HasLaw (fun ω ↦ (W₀ ω, U₀ ω)) (volume.withDensity fun p ↦ ENNReal.ofReal (𝔭 p)) μ)
    (hf_meas : AEMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f)
    (hf : HasLaw U₀ (volume.withDensity fun v' ↦ ENNReal.ofReal (f v')) μ)
    {ε h_v v : ℝ} (hh : 0 < h_v) :
    ε * (∫ ω, (if |U₀ ω - v| ≤ h_v / 2 then W₀ ω else 0) ∂μ) /
        (μ {ω | |U₀ ω - v| ≤ h_v / 2}).toReal =
      ε * (∫ v' in (v - h_v / 2)..(v + h_v / 2), ∫ a, a * 𝔭 (a, v')) /
        (∫ v' in (v - h_v / 2)..(v + h_v / 2), f v') := by
  have hU₀ : AEMeasurable U₀ μ := hf.aemeasurable
  let a₀ : ℝ := v - h_v / 2; let b₀ : ℝ := v + h_v / 2
  have ha₀b₀ : a₀ ≤ b₀ := by dsimp [a₀, b₀]; linarith
  have hnum_eq : ∫ ω, (if |U₀ ω - v| ≤ h_v / 2 then W₀ ω else 0) ∂μ =
      ∫ v' in a₀..b₀, ∫ a, a * 𝔭 (a, v') := by
    let G : ℝ × ℝ → ℝ := fun p ↦ if |p.2 - v| ≤ h_v / 2 then p.1 else 0
    have hG_meas : Measurable G := measurable_fst.ite
      (measurableSet_le (continuous_snd.sub continuous_const).abs.measurable measurable_const)
      measurable_const
    have hmap_int : Integrable G (volume.withDensity fun p ↦ ENNReal.ofReal (𝔭 p)) :=
      h𝔭.map_eq ▸ (integrable_map_measure hG_meas.aestronglyMeasurable h𝔭.aemeasurable).mpr
        (integrable_window_mul hU₀ hW₀ v h_v)
    have h𝔭_int : Integrable (fun p : ℝ × ℝ ↦ 𝔭 p * G p) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (TauCeti.Probability.integrable_withDensity_ofReal_iff h𝔭_meas h𝔭_nn).mp hmap_int
    calc
      ∫ ω, (if |U₀ ω - v| ≤ h_v / 2 then W₀ ω else 0) ∂μ
        = ∫ p, G p ∂(Measure.map (fun ω ↦ (W₀ ω, U₀ ω)) μ) :=
          (integral_map h𝔭.aemeasurable hG_meas.aestronglyMeasurable).symm
      _ = ∫ p, 𝔭 p * G p ∂(volume.prod volume) := by
          rw [h𝔭.map_eq, TauCeti.Probability.integral_withDensity_ofReal h𝔭_meas h𝔭_nn,
            Measure.volume_eq_prod]; rfl
      _ = ∫ v' : ℝ, ∫ a : ℝ, 𝔭 (a, v') * G (a, v') := integral_prod_symm _ h𝔭_int
      _ = ∫ v' : ℝ, (Set.Icc a₀ b₀).indicator (fun v'' ↦ ∫ a : ℝ, a * 𝔭 (a, v'')) v' := by
          refine integral_congr_ae (Eventually.of_forall fun v' ↦ ?_)
          by_cases hv' : v' ∈ Set.Icc a₀ b₀
          · have hv'_abs : |v' - v| ≤ h_v / 2 := (abs_sub_le_iff_mem_Icc v' v h_v).mpr hv'
            rw [Set.indicator_of_mem hv']
            exact integral_congr_ae (Eventually.of_forall fun a ↦ by
              dsimp only [G]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hv'_abs hnot, mul_comm])
          · have hv'_nabs : ¬ |v' - v| ≤ h_v / 2 :=
              fun habs ↦ hv' ((abs_sub_le_iff_mem_Icc v' v h_v).mp habs)
            rw [Set.indicator_of_notMem hv']; simp [G, hv'_nabs]
      _ = ∫ v' in a₀..b₀, ∫ a, a * 𝔭 (a, v') := by
          rw [integral_indicator measurableSet_Icc, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
            ← intervalIntegral.integral_of_le ha₀b₀]
  have hden_eq : (μ {ω | |U₀ ω - v| ≤ h_v / 2}).toReal = ∫ v' in a₀..b₀, f v' := by
    have hpre : U₀ ⁻¹' Set.Icc a₀ b₀ = {ω | |U₀ ω - v| ≤ h_v / 2} := by
      ext ω; exact (abs_sub_le_iff_mem_Icc (U₀ ω) v h_v).symm
    rw [← hpre, ← Measure.map_apply_of_aemeasurable hU₀ measurableSet_Icc, hf.map_eq,
      ← measureReal_def, TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_restrict_of_ae hf_nn) measurableSet_Icc hf_meas.restrict,
      setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le ha₀b₀]
  rw [hnum_eq, hden_eq]

/-- Almost-sure convergence of `samplingDriftEstimator` to the joint-density integral ratio
(`line 491`) at fixed bandwidth `h_v > 0`. -/
theorem tendsto_samplingDriftEstimator_ae_of_density {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (U W : ℕ → Ω → ℝ) (𝔭 : ℝ × ℝ → ℝ) (f : ℝ → ℝ)
    (hpair_indep : Pairwise fun i j ↦ (fun ω ↦ (U i ω, W i ω)) ⟂ᵢ[μ] (fun ω ↦ (U j ω, W j ω)))
    (hpair_ident : ∀ i, IdentDistrib (fun ω ↦ (U i ω, W i ω)) (fun ω ↦ (U 0 ω, W 0 ω)) μ μ)
    (hintW : Integrable (W 0) μ) (h𝔭_meas : AEMeasurable 𝔭 volume) (h𝔭_nn : 0 ≤ᵐ[volume] 𝔭)
    (h𝔭 : HasLaw (fun ω ↦ (W 0 ω, U 0 ω)) (volume.withDensity fun p ↦ ENNReal.ofReal (𝔭 p)) μ)
    (hf_meas : AEMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f)
    (hf : HasLaw (U 0) (volume.withDensity fun v' ↦ ENNReal.ofReal (f v')) μ)
    {ε h_v v : ℝ} (hh : 0 < h_v)
    (hpos : 0 < (μ {ω | |U 0 ω - v| ≤ h_v / 2}).toReal) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun N : ℕ ↦ samplingDriftEstimator (N := N) ε h_v (fun i ↦ U i ω) (fun i ↦ W i ω) v)
      atTop
      (𝓝 (ε * (∫ v' in (v - h_v / 2)..(v + h_v / 2), ∫ a, a * 𝔭 (a, v')) /
        (∫ v' in (v - h_v / 2)..(v + h_v / 2), f v'))) := by
  rw [← samplingDriftEstimator_limit_eq_integral_density (U 0) (W 0) 𝔭 f hintW
    h𝔭_meas h𝔭_nn h𝔭 hf_meas hf_nn hf hh]
  exact tendsto_samplingDriftEstimator_ae U W hpair_indep hpair_ident hintW hh hpos

/-- Concrete fixed-bandwidth bias witness: for i.i.d. $U_i \sim \mathrm{Uniform}(-1, 1)$ and
$W_i = U_i^2$, at $v = 0$ and any $\varepsilon > 0$, $h_v > 0$, the estimator converges a.s.
to $\varepsilon \cdot \min(h_v / 2, 1)^2 / 3 > 0 = \varepsilon \mathbb{E}[W \mid U = 0]$. -/
theorem samplingDriftEstimator_bias_witness {ε h_v : ℝ} (hε : 0 < ε) (hh : 0 < h_v) :
    let Q : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Q
    let L : ℝ := ε * ((min (h_v / 2) 1) ^ 2 / 3)
    0 < L ∧
      (∀ᵐ ω ∂μ, Tendsto
        (fun N : ℕ ↦
          samplingDriftEstimator (N := N) ε h_v (fun i ↦ ω i) (fun i ↦ (ω i) ^ 2) 0)
        atTop (𝓝 L)) := by
  intro Q μ L
  have hQ_prob : IsProbabilityMeasure Q :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  let r : ℝ := min (h_v / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos hh) zero_lt_one
  let U : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  let W : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ (ω i) ^ 2
  have heval : ∀ i : ℕ, MeasurePreserving (U i) μ Q := fun i ↦
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i
  have hmp : Measurable (fun x : ℝ ↦ (x, x ^ 2)) := measurable_id.prodMk (measurable_id.pow_const 2)
  have hQ_int : Integrable (fun x : ℝ ↦ x ^ 2) Q :=
    TauCeti.Probability.integrable_uniformMeasure
      ((continuous_pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  let S : Set ℝ := Set.Icc (-(h_v / 2)) (h_v / 2)
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hsub1 : Set.Ioo (-r) r ⊆ S ∩ Set.Ioc (-1) 1 := fun x hx ↦
    ⟨⟨by linarith [hx.1, min_le_left (h_v / 2) 1], by linarith [hx.2, min_le_left (h_v / 2) 1]⟩,
      ⟨by linarith [hx.1, min_le_right (h_v / 2) 1], by linarith [hx.2, min_le_right (h_v / 2) 1]⟩⟩
  have hsub2 : S ∩ Set.Ioc (-1) 1 ⊆ Set.Icc (-r) r := fun x hx ↦ ⟨by
    rcases le_total (h_v / 2) 1 with hle | hle
    · linarith [hx.1.1, show r = h_v / 2 from min_eq_left hle]
    · linarith [hx.2.1, show r = 1 from min_eq_right hle], le_min hx.1.2 hx.2.2⟩
  have hae_Ioc : (S ∩ Set.Ioc (-1) 1 : Set ℝ) =ᵐ[volume] Set.Ioc (-r) r := by
    filter_upwards [Ioo_ae_eq_Icc (a := -r) (b := r),
      Ioc_ae_eq_Icc (a := -r) (b := r)] with x hx1 hx2
    exact ⟨fun hx ↦ hx2.mpr (hsub2 hx),
      fun hx ↦ hsub1 (hx1.mpr (hx2.mp hx))⟩
  have hQ_mass : Q.real S = r := by
    have hvol : volume (S ∩ Set.Ioc (-1) 1) = ENNReal.ofReal (2 * r) := by
      rw [measure_congr hae_Ioc, Real.volume_Ioc]; ring_nf
    rw [measureReal_def, TauCeti.Probability.uniformMeasure_apply, hvol]
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hr_pos.le]; ring
  have hpre : U 0 ⁻¹' S = {ω | |U 0 ω - 0| ≤ h_v / 2} := by
    ext ω; simpa [S, Set.mem_Icc, sub_zero] using (abs_sub_le_iff_mem_Icc (U 0 ω) 0 h_v).symm
  have hμ_mass : (μ {ω | |U 0 ω - 0| ≤ h_v / 2}).toReal = r := by
    rw [← hpre, ← Measure.map_apply (measurable_pi_apply 0) hS_meas, (heval 0).map_eq,
      ← measureReal_def, hQ_mass]
  have hnum_eq : ∫ ω, (if |U 0 ω - 0| ≤ h_v / 2 then W 0 ω else 0) ∂μ = r ^ 3 / 3 := by
    have hfn : (fun ω ↦ if |U 0 ω - 0| ≤ h_v / 2 then W 0 ω else 0) =
        fun ω ↦ S.indicator (fun x : ℝ ↦ x ^ 2) (U 0 ω) := by
      ext ω; rw [Set.indicator_apply]
      by_cases hω : |ω 0| ≤ h_v / 2
      · have hmem : ω 0 ∈ S := by
          simpa only [S, zero_sub, zero_add] using
            (abs_sub_le_iff_mem_Icc (ω 0) 0 h_v).mp (by simpa only [sub_zero] using hω)
        simp [W, U, hω, hmem]
      · have hnmem : ω 0 ∉ S := fun hmem ↦ hω <| by
          simpa only [sub_zero] using (abs_sub_le_iff_mem_Icc (ω 0) 0 h_v).mpr
            (by simpa only [zero_sub, zero_add] using hmem)
        simp [W, U, hω, hnmem]
    rw [hfn, ← integral_map (measurable_pi_apply 0).aemeasurable
      ((continuous_pow 2).measurable.indicator hS_meas).aestronglyMeasurable, (heval 0).map_eq]
    dsimp only [Q]
    rw [TauCeti.Probability.uniformMeasure_eq_smul, integral_smul_measure,
      ENNReal.toReal_inv, show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), smul_eq_mul,
      setIntegral_indicator hS_meas, Set.inter_comm (Set.Ioc (-1) 1) S,
      setIntegral_congr_set hae_Ioc, ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    simp only [integral_pow]; ring
  have hlim_eq : ε * (∫ ω, (if |U 0 ω - 0| ≤ h_v / 2 then W 0 ω else 0) ∂μ) /
      (μ {ω | |U 0 ω - 0| ≤ h_v / 2}).toReal = L := by
    rw [hnum_eq, hμ_mass]; dsimp [L, r]; field_simp [hr_pos.ne']
  exact ⟨by dsimp [L, r]; positivity, hlim_eq ▸ tendsto_samplingDriftEstimator_ae U W
    (fun i j hij ↦
      ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)).indepFun hij).comp hmp hmp)
    (fun i ↦ (Measure.identDistrib_eval_infinitePi Q i 0).comp hmp)
    (((heval 0).integrable_comp hQ_int.aestronglyMeasurable).2 hQ_int)
    (ε := ε) (v := 0) hh (hμ_mass.symm ▸ hr_pos)⟩

end FixedBandwidthLLN

/-! ### 3. Algorithm 1: backward Euler characteristic discretization -/

section AlgorithmSCLE

/-- Drift estimator `samplingDriftEstimator` evaluated at spatial-value realizations `uSamples`
and Laplacian realizations `lapSamples` ( Step 7, ). -/
@[expose] def scleEstimatorFromSamples {X : Type*} {N : ℕ} (ε h_v : ℝ)
    (uSamples lapSamples : ℝ → X → Fin N → ℝ) (t : ℝ) (p : X × ℝ) : ℝ :=
  samplingDriftEstimator ε h_v (uSamples t p.1) (lapSamples t p.1) p.2

lemma scleEstimatorFromSamples_def {X : Type*} {N : ℕ} (ε h_v : ℝ)
    (uSamples lapSamples : ℝ → X → Fin N → ℝ) :
    scleEstimatorFromSamples ε h_v uSamples lapSamples =
      fun t p ↦ samplingDriftEstimator ε h_v (uSamples t p.1) (lapSamples t p.1) p.2 := rfl

@[grind =]
lemma scleEstimatorFromSamples_apply {X : Type*} {N : ℕ} (ε h_v : ℝ)
    (uSamples lapSamples : ℝ → X → Fin N → ℝ) (t : ℝ) (p : X × ℝ) :
    scleEstimatorFromSamples ε h_v uSamples lapSamples t p =
      samplingDriftEstimator ε h_v (uSamples t p.1) (lapSamples t p.1) p.2 := rfl

/-- Single backward Euler step `(τ, p) ↦ (τ - Δt, p - Δt • (g'(p.2), mHat τ p))` for tracing the
approximating characteristic ODE  ( Step 8). -/
@[expose] def scleBackwardEulerStep {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → X) (mHat : ℝ → X × ℝ → ℝ) (Δt : ℝ) (s : ℝ × (X × ℝ)) : ℝ × (X × ℝ) :=
  (s.1 - Δt, s.2 - Δt • (deriv g s.2.2, mHat s.1 s.2))

lemma scleBackwardEulerStep_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → X) (mHat : ℝ → X × ℝ → ℝ) (Δt : ℝ) :
    scleBackwardEulerStep g mHat Δt =
      fun s ↦ (s.1 - Δt, s.2 - Δt • (deriv g s.2.2, mHat s.1 s.2)) := rfl

@[grind =]
lemma scleBackwardEulerStep_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → X) (mHat : ℝ → X × ℝ → ℝ) (Δt : ℝ) (τ : ℝ) (p : X × ℝ) :
    scleBackwardEulerStep g mHat Δt (τ, p) =
      (τ - Δt, p - Δt • (deriv g p.2, mHat τ p)) := rfl

/-- Iterated `k`-step backward Euler characteristic state `(τ_k, ψ_k)` starting from `(t, (x, v))`
with step size `Δt`. -/
@[expose] def scleBackwardEulerState {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → X) (mHat : ℝ → X × ℝ → ℝ) (Δt : ℝ) (k : ℕ) (t : ℝ) (p : X × ℝ) : ℝ × (X × ℝ) :=
  (scleBackwardEulerStep g mHat Δt)^[k] (t, p)

lemma scleBackwardEulerState_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → X) (mHat : ℝ → X × ℝ → ℝ) (Δt : ℝ) (k : ℕ) :
    scleBackwardEulerState g mHat Δt k =
      fun t p ↦ (scleBackwardEulerStep g mHat Δt)^[k] (t, p) := rfl

@[simp, grind =]
lemma scleBackwardEulerState_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → X) (mHat : ℝ → X × ℝ → ℝ) (Δt t : ℝ) (p : X × ℝ) :
    scleBackwardEulerState g mHat Δt 0 t p = (t, p) := rfl

lemma scleBackwardEulerState_succ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → X) (mHat : ℝ → X × ℝ → ℝ) (Δt : ℝ) (k : ℕ) (t : ℝ) (p : X × ℝ) :
    scleBackwardEulerState g mHat Δt (k + 1) t p =
      scleBackwardEulerStep g mHat Δt (scleBackwardEulerState g mHat Δt k t p) :=
  Function.iterate_succ_apply' _ k (t, p)

/-- Exact time coordinate of `scleBackwardEulerState`: after `k` steps of size `Δt` from `t`,
the time coordinate equals `t - k * Δt`. -/
lemma scleBackwardEulerState_fst {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → X) (mHat : ℝ → X × ℝ → ℝ) (Δt : ℝ) (k : ℕ) (t : ℝ) (p : X × ℝ) :
    (scleBackwardEulerState g mHat Δt k t p).1 = t - (k : ℝ) * Δt := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [scleBackwardEulerState_succ, scleBackwardEulerStep_def]
    simp only [ih, Nat.cast_add, Nat.cast_one]; ring

/-- Algorithm 1 discrete CDF approximation at
`(t, x, v)` using `n` backward Euler steps of size `t / n` (`n ≥ 1`). -/
@[expose] def scleEulerApproxCDF {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → X) (mHat : ℝ → X × ℝ → ℝ) (G : X × ℝ → ℝ) (n : ℕ) (t : ℝ) (x : X) (v : ℝ) : ℝ :=
  if n = 0 then G (x, v)
  else G (scleBackwardEulerState g mHat (t / n) n t (x, v)).2

lemma scleEulerApproxCDF_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → X) (mHat : ℝ → X × ℝ → ℝ) (G : X × ℝ → ℝ) (n : ℕ) :
    scleEulerApproxCDF g mHat G n = fun t x v ↦
      if n = 0 then G (x, v)
      else G (scleBackwardEulerState g mHat (t / n) n t (x, v)).2 := rfl

lemma scleEulerApproxCDF_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → X) (mHat : ℝ → X × ℝ → ℝ) (G : X × ℝ → ℝ) {n : ℕ} (hn : n ≠ 0)
    (t : ℝ) (x : X) (v : ℝ) :
    scleEulerApproxCDF g mHat G n t x v =
      G (scleBackwardEulerState g mHat (t / n) n t (x, v)).2 := by
  simp [scleEulerApproxCDF_def, hn]

/-- At initial time `t = 0`, `scleEulerApproxCDF` recovers the initial datum `G(x, v)`. -/
@[simp]
lemma scleEulerApproxCDF_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → X) (mHat : ℝ → X × ℝ → ℝ) (G : X × ℝ → ℝ) (n : ℕ) (x : X) (v : ℝ) :
    scleEulerApproxCDF g mHat G n 0 x v = G (x, v) := by
  by_cases hn : n = 0
  · simp [scleEulerApproxCDF_def, hn]
  · rw [scleEulerApproxCDF_apply g mHat G hn, zero_div]
    have hstep : ∀ k : ℕ, scleBackwardEulerState g mHat 0 k 0 (x, v) = (0, (x, v)) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [scleBackwardEulerState_succ, ih]; simp [scleBackwardEulerStep_apply]
    rw [hstep n]

/-- For `n ≠ 0`, `n` backward Euler steps of size `t / n` land exactly at initial time `τ = 0`. -/
lemma scleBackwardEulerState_time_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → X) (mHat : ℝ → X × ℝ → ℝ) {n : ℕ} (hn : n ≠ 0) (t : ℝ) (p : X × ℝ) :
    (scleBackwardEulerState g mHat (t / n) n t p).1 = 0 := by
  rw [scleBackwardEulerState_fst, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn), sub_self]

/-- One-step local truncation bound comparing one backward Euler step against an exact
characteristic solution $\psi$ of  on $[t - \Delta t, t]$. -/
theorem norm_scleBackwardEulerStep_sub_characteristic_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : ℝ → X} {mHat : ℝ → X × ℝ → ℝ} {ψ : ℝ → X × ℝ} {t Δt M : ℝ}
    (hΔt : 0 ≤ Δt)
    (hψ_cont : ContinuousOn ψ (Icc (t - Δt) t))
    (hψ_deriv : ∀ τ ∈ Ioo (t - Δt) t, HasDerivAt ψ (deriv g (ψ τ).2, mHat τ (ψ τ)) τ)
    (hvel : ∀ τ ∈ Ioo (t - Δt) t,
      ‖(deriv g (ψ τ).2, mHat τ (ψ τ)) - (deriv g (ψ t).2, mHat t (ψ t))‖ ≤ M) :
    ‖(scleBackwardEulerStep g mHat Δt (t, ψ t)).2 - ψ (t - Δt)‖ ≤ M * Δt := by
  rcases eq_or_lt_of_le hΔt with rfl | hΔt_pos
  · simp [scleBackwardEulerStep_apply]
  let vel : X × ℝ := (deriv g (ψ t).2, mHat t (ψ t))
  let φ : ℝ → X × ℝ := fun τ ↦ ψ τ - (τ - t) • vel
  have hφ_cont : ContinuousOn φ (Icc (t - Δt) t) :=
    hψ_cont.sub (((continuous_id.sub continuous_const).smul continuous_const).continuousOn)
  have hφ_deriv : ∀ τ ∈ Ioo (t - Δt) t,
      HasDerivWithinAt φ ((deriv g (ψ τ).2, mHat τ (ψ τ)) - vel) (Ioo (t - Δt) t) τ := by
    intro τ hτ
    have hlin : HasDerivAt (fun s : ℝ ↦ (s - t) • vel) ((1 : ℝ) • vel) τ :=
      ((hasDerivAt_id τ).sub_const t).smul_const vel
    simpa [φ, one_smul] using ((hψ_deriv τ hτ).fun_sub hlin).hasDerivWithinAt
  have h_oo : ∀ a b, a ∈ Ioo (t - Δt) t → b ∈ Ioo (t - Δt) t → a ≤ b →
      ‖φ b - φ a‖ ≤ M * (b - a) := by
    intro a b ha hb hab
    have hdiff := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv
      (fun τ hτ ↦ hvel τ hτ) (convex_Ioo (t - Δt) t) ha hb
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hdiff
  have h_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖φ (t - ε) - φ (t - Δt + ε)‖ ≤ M * (Δt - 2 * ε) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hΔt_pos)] with ε hε
    have ha : t - Δt + ε ∈ Ioo (t - Δt) t := ⟨by linarith [hε.1], by linarith [hε.2]⟩
    have hb : t - ε ∈ Ioo (t - Δt) t := ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have h := h_oo _ _ ha hb (by linarith [hε.2])
    exact h.trans_eq (by ring)
  have hlim_l : Tendsto (fun ε : ℝ ↦ ‖φ (t - ε) - φ (t - Δt + ε)‖) (𝓝[>] 0)
      (𝓝 ‖φ t - φ (t - Δt)‖) := by
    have h1 : Tendsto (fun ε : ℝ ↦ φ (t - ε)) (𝓝[>] 0) (𝓝 (φ t)) := by
      refine (hφ_cont t ⟨by linarith, le_rfl⟩).tendsto.comp ?_
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have htc : Continuous (fun ε : ℝ ↦ t - ε) := continuous_const.sub continuous_id
        simpa using (htc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hΔt_pos] with ε hε
        exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have h2 : Tendsto (fun ε : ℝ ↦ φ (t - Δt + ε)) (𝓝[>] 0) (𝓝 (φ (t - Δt))) := by
      refine (hφ_cont (t - Δt) ⟨le_rfl, by linarith⟩).tendsto.comp ?_
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have htc : Continuous (fun ε : ℝ ↦ t - Δt + ε) := continuous_const.add continuous_id
        simpa using (htc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hΔt_pos] with ε hε
        exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
    exact (h1.sub h2).norm
  have hlim_r : Tendsto (fun ε : ℝ ↦ M * (Δt - 2 * ε)) (𝓝[>] 0) (𝓝 (M * Δt)) := by
    have htc : Continuous (fun ε : ℝ ↦ M * (Δt - 2 * ε)) :=
      continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))
    simpa only [mul_zero, sub_zero] using
      (htc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hle := le_of_tendsto_of_tendsto hlim_l hlim_r h_ev
  have hφ_eq : φ t - φ (t - Δt) = (scleBackwardEulerStep g mHat Δt (t, ψ t)).2 - ψ (t - Δt) := by
    dsimp only [φ, vel]
    rw [scleBackwardEulerStep_apply]
    ext <;> simp <;> abel
  rwa [hφ_eq] at hle

end AlgorithmSCLE

end Papers.arxiv_2509_05039

end
