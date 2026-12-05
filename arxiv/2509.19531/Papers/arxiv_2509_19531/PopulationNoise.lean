module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeff Moehlis, Michael Zimet, and Faranak Rajabi, "Nearly Optimal Chaotic Desynchronization of
Neural Oscillators", arXiv:2509.19531 (v1), https://arxiv.org/abs/2509.19531v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2509_19531/README.md.
-/

public import PaperLib.Optimization.Control.DirectTranscription
public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2509_19531.HodgkinHuxley

/-!
# Gaussian Population Noise Ensemble and Table I Control Energy Statistics

Formalization under standard Lean axioms of the intrinsic Gaussian white-noise realization model
(`η_i = √(2D) N(0, 1)`) for the all-to-all electrotonically coupled Reduced Hodgkin–Huxley (RHH)
neural population and the 100-run horizon-`[0, 350]` control energy statistics (Table I) from Jeff
Moehlis, Michael Zimet, and Faranak Rajabi, *Nearly Optimal Chaotic Desynchronization of Neural
Oscillators* (`arXiv:2509.19531v1`, Section IV).

## Main declarations

- **Intrinsic Gaussian noise law and independent ensemble moment laws**:
  - `rhhNoiseLaw`, `rhhNoiseLaw_def`, `isProbabilityMeasure_rhhNoiseLaw`,
    `integral_id_rhhNoiseLaw`, `variance_id_rhhNoiseLaw`.
  - `hasLaw_sqrt_two_mul_gaussian`, `memLp_two_of_hasLaw_rhhNoiseLaw`,
    `integral_eq_zero_of_hasLaw_rhhNoiseLaw`, `variance_eq_of_hasLaw_rhhNoiseLaw`.
  - `variance_meanVoltage_of_indep`, `variance_meanVoltage_of_indep_hundred`,
    `integral_voltageVariance_of_indep`, `integral_voltageVariance_pos_of_indep`,
    `exists_indep_rhhNoise_hundred`.
- **Empirical sample statistics and Table I control energy comparisons**:
  - `sampleMean` (reusing `ProbabilityTheory.sampleMean`), `sampleVariance` (reusing
    `ProbabilityTheory.unbiasedSampleVariance`), `sampleStd` (reusing
    `ProbabilityTheory.unbiasedSampleStdDev`), together with `sampleMean_def`,
    `sampleVariance_def`, `sampleStd_def`, `sampleMean_const`, `sampleVariance_nonneg`,
    `sampleStd_nonneg`, `sampleVariance_const`, `sampleStd_const`, `sampleVariance_eq_zero_iff`,
    `sampleMean_add_const`, `sampleVariance_add_const`, and `sampleStd_smul`.
  - Table I constants `tableOneOptMean`, `tableOneOptStd`, `tableOneU1Mean`, `tableOneU1Std`,
    `tableOneU2Mean`, and `tableOneU2Std`.
  - `tableOne_mean_ordering`, `tableOne_u1_relativeExcessPercent_bounds`,
    `tableOne_u2_relativeExcessPercent_bounds`,
    `tableOne_u2_relativeExcessPercent_rounding_lt_claimed`, and
    `tableOne_u2_relativeExcessPercent_ne_claimed`.
- **Fixed-waveform multi-run event-triggered control energy laws**:
  - `sampleMean_eventTriggered_energy`, `sampleStd_eventTriggered_energy`,
    `relativeExcessPercent_eventTriggered_mean_eq_triggerCount`, and
    `exists_fixedWaveform_hundred_run_benchmark`.

## Source correspondence

- `\label{pop}` and `\label{eq:Vndot_pop}` (`cdc25.tex`, Section IV, lines 253–261):
  `rhhNoiseLaw`, `hasLaw_sqrt_two_mul_gaussian`, `integral_eq_zero_of_hasLaw_rhhNoiseLaw`,
  `variance_eq_of_hasLaw_rhhNoiseLaw`, `variance_meanVoltage_of_indep`,
  `variance_meanVoltage_of_indep_hundred`, `integral_voltageVariance_of_indep`,
  `integral_voltageVariance_pos_of_indep`, and `exists_indep_rhhNoise_hundred`.
- `\label{table:2}` (`cdc25.tex`, Section IV, Table I, lines 300–319):
  `sampleMean`, `sampleVariance`, `sampleStd`, `tableOneOptMean`, `tableOneOptStd`,
  `tableOneU1Mean`, `tableOneU1Std`, `tableOneU2Mean`, `tableOneU2Std`,
  `tableOne_mean_ordering`, `tableOne_u1_relativeExcessPercent_bounds`,
  `tableOne_u2_relativeExcessPercent_bounds`,
  `tableOne_u2_relativeExcessPercent_rounding_lt_claimed`,
  `tableOne_u2_relativeExcessPercent_ne_claimed`, `sampleMean_eventTriggered_energy`,
  `sampleStd_eventTriggered_energy`, `relativeExcessPercent_eventTriggered_mean_eq_triggerCount`,
  and `exists_fixedWaveform_hundred_run_benchmark`.

## Formalization Notes

- **Section IV text vs. Table I (`cdc25.tex`, line 304 vs. line 313, `arXiv:2509.19531v1`)**:
  The prose at `cdc25.tex:304` states that using $u_2^*(t)$ requires approximately $5.8\%$ more
  average energy than $u^*(t)$, whereas the reported Table I mean energies at `cdc25.tex:313`
  ($83.02$ vs. $78.63$) yield a relative excess of
  $100 \times (83.02 - 78.63) / 78.63 = 43900 / 7863 \approx 5.5831\%$. Even allowing full
  $\pm 0.005$ two-decimal rounding tolerance on both reported Table I means, the relative excess
  remains strictly below $5.65\%$ (`tableOne_u2_relativeExcessPercent_rounding_lt_claimed`,
  `tableOne_u2_relativeExcessPercent_ne_claimed`).
-/

@[expose] public section

namespace Papers.arxiv_2509_19531

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

/-! ### Intrinsic Gaussian noise law and independent ensemble moments -/

/-- Zero-mean Gaussian intrinsic noise distribution `N(0, 2D)` (`gaussianReal 0 (2 * D)`) modeling
per-neuron noise realizations `η_i = √(2D) N(0, 1)` in the coupled RHH population. -/
noncomputable def rhhNoiseLaw (D : ℝ≥0) : Measure ℝ := gaussianReal 0 (2 * D)

theorem rhhNoiseLaw_def (D : ℝ≥0) : rhhNoiseLaw D = gaussianReal 0 (2 * D) := rfl

/-- `rhhNoiseLaw D` is a probability measure on `ℝ` for every noise intensity `D : ℝ≥0`. -/
instance isProbabilityMeasure_rhhNoiseLaw (D : ℝ≥0) : IsProbabilityMeasure (rhhNoiseLaw D) := by
  rw [rhhNoiseLaw_def]; infer_instance

/-- The expectation of the identity map under `rhhNoiseLaw D` is `0`. -/
@[simp, grind =]
theorem integral_id_rhhNoiseLaw (D : ℝ≥0) : ∫ x, x ∂rhhNoiseLaw D = 0 := by
  simp [rhhNoiseLaw_def]

/-- The variance of the identity map under `rhhNoiseLaw D` is `2 * D`. -/
@[simp, grind =]
theorem variance_id_rhhNoiseLaw (D : ℝ≥0) : Var[id; rhhNoiseLaw D] = 2 * (D : ℝ) := by
  simp [rhhNoiseLaw_def]

/-- Scaling a standard normal variable `Z ~ N(0, 1)` by `√(2D)` yields a random variable with law
`rhhNoiseLaw D = N(0, 2D)`. -/
theorem hasLaw_sqrt_two_mul_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (D : ℝ≥0) (hZ : HasLaw Z (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ Real.sqrt (2 * (D : ℝ)) * Z ω) (rhhNoiseLaw D) P := by
  have hmul := gaussianReal_const_mul hZ (Real.sqrt (2 * (D : ℝ)))
  have hvar : NNReal.mk (Real.sqrt (2 * (D : ℝ)) ^ 2) (sq_nonneg _) * 1 = 2 * D := by
    ext
    simp only [NNReal.coe_mul, mul_one, NNReal.coe_mk, NNReal.coe_ofNat]
    exact Real.sq_sqrt (by positivity)
  rwa [mul_zero, hvar, ← rhhNoiseLaw_def] at hmul

/-- Any random variable `η` with law `rhhNoiseLaw D` belongs to `L^2(P)`. -/
theorem memLp_two_of_hasLaw_rhhNoiseLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℝ} {D : ℝ≥0} (hη : HasLaw η (rhhNoiseLaw D) P) :
    MemLp η 2 P := by
  refine hη.memLp ?_
  rw [rhhNoiseLaw_def]
  exact memLp_id_gaussianReal' 2 (by simp)

/-- Any random variable `η` with law `rhhNoiseLaw D` has zero mean (`∫ ω, η ω ∂P = 0`). -/
theorem integral_eq_zero_of_hasLaw_rhhNoiseLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℝ} {D : ℝ≥0} (hη : HasLaw η (rhhNoiseLaw D) P) :
    ∫ ω, η ω ∂P = 0 := by
  rw [hη.integral_eq, integral_id_rhhNoiseLaw]

/-- Any random variable `η` with law `rhhNoiseLaw D` has variance `2 * D`. -/
theorem variance_eq_of_hasLaw_rhhNoiseLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℝ} {D : ℝ≥0} (hη : HasLaw η (rhhNoiseLaw D) P) :
    Var[η; P] = 2 * (D : ℝ) := by
  rw [hη.variance_eq, variance_id_rhhNoiseLaw]

/-- Ensemble mean-noise variance scaling: for `0 < N` mutually independent neuron noise variables
`η_i` each distributed as `rhhNoiseLaw D`, the empirical mean `meanVoltage (fun i ↦ η i ω)` has
variance `2 * D / N`. -/
theorem variance_meanVoltage_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {D : ℝ≥0} {η : Fin N → Ω → ℝ} (hN : 0 < N) (hindep : iIndepFun η P)
    (hlaw : ∀ i : Fin N, HasLaw (η i) (rhhNoiseLaw D) P) :
    Var[fun ω ↦ meanVoltage (fun i ↦ η i ω); P] = 2 * (D : ℝ) / (N : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hfn : (fun ω ↦ meanVoltage (fun i ↦ η i ω)) =
      fun ω ↦ (N : ℝ)⁻¹ * (∑ i : Fin N, η i) ω := by
    ext ω; rw [meanVoltage_def]; simp
  rw [hfn, variance_const_mul,
    IndepFun.variance_sum (fun i _ ↦ memLp_two_of_hasLaw_rhhNoiseLaw (hlaw i))
      (fun i _ j _ hij ↦ hindep.indepFun hij)]
  simp only [variance_eq_of_hasLaw_rhhNoiseLaw (hlaw _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN']

/-- Specialization of `variance_meanVoltage_of_indep` to `N = 100` neurons and noise intensity
`D = 2`: the population mean noise has variance `1 / 25`. -/
theorem variance_meanVoltage_of_indep_hundred {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Fin 100 → Ω → ℝ} (hindep : iIndepFun η P)
    (hlaw : ∀ i : Fin 100, HasLaw (η i) (rhhNoiseLaw 2) P) :
    Var[fun ω ↦ meanVoltage (fun i ↦ η i ω); P] = 1 / 25 := by
  rw [variance_meanVoltage_of_indep (by decide : 0 < 100) hindep hlaw]; norm_num

private lemma voltageVariance_eq_sub_sq_meanVoltage {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    voltageVariance v = (N : ℝ)⁻¹ * (∑ i : Fin N, (v i) ^ 2) - (meanVoltage v) ^ 2 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum : ∑ i : Fin N, v i = (N : ℝ) * meanVoltage v := by
    rw [meanVoltage_def, ← mul_assoc, mul_inv_cancel₀ hN', one_mul]
  have hexp : ∑ i : Fin N, (v i - meanVoltage v) ^ 2 =
      (∑ i : Fin N, (v i) ^ 2) - 2 * meanVoltage v * (∑ i : Fin N, v i) +
        (N : ℝ) * (meanVoltage v) ^ 2 := by
    have hpt : ∀ i : Fin N, (v i - meanVoltage v) ^ 2 =
        (v i) ^ 2 - 2 * meanVoltage v * v i + (meanVoltage v) ^ 2 := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [voltageVariance_def, hexp, hsum]; field_simp [hN']; ring

/-- Expected empirical dispersion of independent Gaussian population noise: for `0 < N` independent
variables `η_i ~ rhhNoiseLaw D`, the expected population dispersion `∫ voltageVariance (η · ω) ∂P`
equals `((N - 1) / N) * (2 * D)`. -/
theorem integral_voltageVariance_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {D : ℝ≥0} {η : Fin N → Ω → ℝ} (hN : 0 < N) (hindep : iIndepFun η P)
    (hlaw : ∀ i : Fin N, HasLaw (η i) (rhhNoiseLaw D) P) :
    (∫ ω, voltageVariance (fun i ↦ η i ω) ∂P) = ((N : ℝ) - 1) / (N : ℝ) * (2 * (D : ℝ)) := by
  have : IsProbabilityMeasure P := (hlaw ⟨0, hN⟩).isProbabilityMeasure
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hLp : ∀ i : Fin N, MemLp (η i) 2 P := fun i ↦ memLp_two_of_hasLaw_rhhNoiseLaw (hlaw i)
  have hsq_eq : ∀ i : Fin N, (∫ ω, (η i ω) ^ 2 ∂P) = 2 * (D : ℝ) := fun i ↦ by
    rw [← variance_of_integral_eq_zero (hlaw i).aemeasurable
      (integral_eq_zero_of_hasLaw_rhhNoiseLaw (hlaw i)),
      variance_eq_of_hasLaw_rhhNoiseLaw (hlaw i)]
  let M : Ω → ℝ := fun ω ↦ meanVoltage (fun i ↦ η i ω)
  have hM_eq : M = fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, η i ω := by
    ext ω; exact meanVoltage_def (fun i ↦ η i ω)
  have hMLp : MemLp M 2 P := by
    rw [hM_eq]; exact (memLp_finsetSum Finset.univ fun i _ ↦ hLp i).const_mul (N : ℝ)⁻¹
  have hMint : ∫ ω, M ω ∂P = 0 := by
    simp_rw [M, meanVoltage_def, integral_const_mul]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ (hLp i).integrable one_le_two]
    simp [integral_eq_zero_of_hasLaw_rhhNoiseLaw (hlaw _)]
  have hMsq_int : (∫ ω, (M ω) ^ 2 ∂P) = 2 * (D : ℝ) / (N : ℝ) := by
    rw [← variance_of_integral_eq_zero hMLp.aemeasurable hMint]
    exact variance_meanVoltage_of_indep hN hindep hlaw
  have hsum_int : Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (η i ω) ^ 2) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hLp i).integrable_sq).const_mul (N : ℝ)⁻¹
  simp_rw [voltageVariance_eq_sub_sq_meanVoltage hN]
  rw [integral_sub hsum_int hMLp.integrable_sq, integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ (hLp i).integrable_sq]
  simp only [hsq_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (N : ℝ)⁻¹ * ((N : ℝ) * (2 * (D : ℝ))) - ∫ ω, (M ω) ^ 2 ∂P = _
  rw [hMsq_int]; field_simp [hN']

/-- Desynchronizing effect of intrinsic noise: for `2 ≤ N` neurons and `0 < D`, independent
`rhhNoiseLaw D` realizations have strictly positive expected empirical voltage variance. -/
theorem integral_voltageVariance_pos_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {D : ℝ≥0} {η : Fin N → Ω → ℝ} (hN : 2 ≤ N) (hD : 0 < D) (hindep : iIndepFun η P)
    (hlaw : ∀ i : Fin N, HasLaw (η i) (rhhNoiseLaw D) P) :
    0 < ∫ ω, voltageVariance (fun i ↦ η i ω) ∂P := by
  rw [integral_voltageVariance_of_indep (by omega) hindep hlaw]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  exact mul_pos (div_pos (by linarith) (by linarith)) (mul_pos two_pos (NNReal.coe_pos.mpr hD))

/-- Concrete intended-domain probability space witness for the `100`-neuron Gaussian noise ensemble
(`D = 2`) on `Measure.pi (fun _ : Fin 100 ↦ gaussianReal 0 1)`, constructing an explicit `iIndepFun`
family `η_i(ω) = √(2D) ω_i` with `HasLaw (η i) (rhhNoiseLaw 2)`, mean-voltage variance `1 / 25`,
and expected population voltage variance `99 / 25`. -/
theorem exists_indep_rhhNoise_hundred :
    ∃ η : Fin 100 → (Fin 100 → ℝ) → ℝ,
      iIndepFun η (Measure.pi (fun _ : Fin 100 ↦ gaussianReal 0 1)) ∧
        (∀ i : Fin 100,
          HasLaw (η i) (rhhNoiseLaw ⟨2, by norm_num⟩)
            (Measure.pi (fun _ : Fin 100 ↦ gaussianReal 0 1))) ∧
        Var[fun ω ↦ meanVoltage (fun i ↦ η i ω);
          Measure.pi (fun _ : Fin 100 ↦ gaussianReal 0 1)] = 1 / 25 ∧
        (∫ ω, voltageVariance (fun i ↦ η i ω)
          ∂Measure.pi (fun _ : Fin 100 ↦ gaussianReal 0 1)) = 99 / 25 := by
  let D₀ : ℝ≥0 := 2
  let μ : Fin 100 → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let η : Fin 100 → (Fin 100 → ℝ) → ℝ := fun i ω ↦ Real.sqrt (2 * (D₀ : ℝ)) * ω i
  have hindep : iIndepFun η (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ (x : ℝ) ↦ Real.sqrt (2 * (D₀ : ℝ)) * x) fun _ ↦ by fun_prop
  have hlaw : ∀ i : Fin 100, HasLaw (η i) (rhhNoiseLaw D₀) (Measure.pi μ) := fun i ↦
    hasLaw_sqrt_two_mul_gaussian D₀ (measurePreserving_eval μ i).hasLaw
  refine ⟨η, hindep, hlaw, ?_, ?_⟩
  · rw [variance_meanVoltage_of_indep (by decide : 0 < 100) hindep hlaw]; norm_num [D₀]
  · rw [integral_voltageVariance_of_indep (by decide : 0 < 100) hindep hlaw]; norm_num [D₀]

/-! ### Empirical sample energy statistics and Table I comparisons -/

/-- Sample mean `M⁻¹ * ∑ k, x k` of an `M`-run empirical sample `x : Fin M → ℝ`, reusing
`ProbabilityTheory.sampleMean`. -/
noncomputable abbrev sampleMean {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean x

theorem sampleMean_def {M : ℕ} (x : Fin M → ℝ) :
    sampleMean x = (M : ℝ)⁻¹ * ∑ k : Fin M, x k := by
  rw [sampleMean, ProbabilityTheory.sampleMean_apply, Fintype.card_fin, div_eq_inv_mul]

/-- Unbiased sample variance `((M - 1) : ℝ)⁻¹ * ∑ k, (x k - sampleMean x) ^ 2` of
`x : Fin M → ℝ` (totalized to `0` when `M ≤ 1`), reusing
`ProbabilityTheory.unbiasedSampleVariance`. -/
noncomputable abbrev sampleVariance {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  ProbabilityTheory.unbiasedSampleVariance x

theorem sampleVariance_def {M : ℕ} (x : Fin M → ℝ) :
    sampleVariance x = ((M - 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin M, (x k - sampleMean x) ^ 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [sampleVariance]
  · rw [sampleVariance, ProbabilityTheory.unbiasedSampleVariance_def, Fintype.card_fin,
      Nat.cast_sub hM, Nat.cast_one, div_eq_inv_mul]

/-- Sample standard deviation `√(sampleVariance x)` of an `M`-run empirical sample `x`, reusing
`ProbabilityTheory.unbiasedSampleStdDev`. -/
noncomputable abbrev sampleStd {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  ProbabilityTheory.unbiasedSampleStdDev x

theorem sampleStd_def {M : ℕ} (x : Fin M → ℝ) : sampleStd x = Real.sqrt (sampleVariance x) :=
  rfl

/-- For a nonempty sample (`0 < M`), the sample mean of a constant vector `fun _ ↦ c` is `c`. -/
theorem sampleMean_const {M : ℕ} (hM : 0 < M) (c : ℝ) :
    sampleMean (fun _ : Fin M ↦ c) = c := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  exact ProbabilityTheory.sampleMean_const c

/-- Unbiased sample variance is always nonnegative. -/
theorem sampleVariance_nonneg {M : ℕ} (x : Fin M → ℝ) : 0 ≤ sampleVariance x :=
  ProbabilityTheory.unbiasedSampleVariance_nonneg x

/-- Sample standard deviation is always nonnegative. -/
theorem sampleStd_nonneg {M : ℕ} (x : Fin M → ℝ) : 0 ≤ sampleStd x :=
  ProbabilityTheory.unbiasedSampleStdDev_nonneg x

/-- The sample variance of any constant vector `fun _ ↦ c` vanishes. -/
theorem sampleVariance_const {M : ℕ} (c : ℝ) : sampleVariance (fun _ : Fin M ↦ c) = 0 :=
  ProbabilityTheory.unbiasedSampleVariance_const c

/-- The sample standard deviation of any constant vector `fun _ ↦ c` vanishes. -/
@[simp]
theorem sampleStd_const {M : ℕ} (c : ℝ) : sampleStd (fun _ : Fin M ↦ c) = 0 := by
  simp [sampleStd_def]

/-- For sample size `1 < M`, the unbiased sample variance vanishes if and only if all sample
entries coincide. -/
theorem sampleVariance_eq_zero_iff {M : ℕ} (hM : 1 < M) (x : Fin M → ℝ) :
    sampleVariance x = 0 ↔ ∀ i j : Fin M, x i = x j := by
  have hcard : 2 ≤ Fintype.card (Fin M) := by rw [Fintype.card_fin]; exact hM
  exact ProbabilityTheory.unbiasedSampleVariance_eq_zero_iff hcard x

/-- Adding a constant `c` to every entry of a nonempty sample (`0 < M`) shifts `sampleMean` by
`c`. -/
theorem sampleMean_add_const {M : ℕ} (hM : 0 < M) (x : Fin M → ℝ) (c : ℝ) :
    sampleMean (fun k ↦ x k + c) = sampleMean x + c := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  exact ProbabilityTheory.sampleMean_add_const x c

/-- Unbiased sample variance is invariant under uniform additive shifts `x k + c`. -/
theorem sampleVariance_add_const {M : ℕ} (x : Fin M → ℝ) (c : ℝ) :
    sampleVariance (fun k ↦ x k + c) = sampleVariance x :=
  ProbabilityTheory.unbiasedSampleVariance_add_const x c

/-- Scaling a sample vector `x` by `a : ℝ` scales its sample standard deviation by `|a|`. -/
@[simp, grind =]
theorem sampleStd_smul {M : ℕ} (a : ℝ) (x : Fin M → ℝ) :
    sampleStd (a • x) = |a| * sampleStd x :=
  ProbabilityTheory.unbiasedSampleStdDev_const_mul a x

/-- Empirical mean control energy `78.63` for the optimal stimulus `u^*(t)`. -/
noncomputable def tableOneOptMean : ℝ := 7863 / 100
/-- Empirical energy standard deviation `10.84` for the optimal stimulus `u^*(t)`. -/
noncomputable def tableOneOptStd : ℝ := 1084 / 100
/-- Empirical mean control energy `99.49` for the first approximation `u_1^*(t)`. -/
noncomputable def tableOneU1Mean : ℝ := 9949 / 100
/-- Empirical energy standard deviation `12.26` for the first approximation `u_1^*(t)`. -/
noncomputable def tableOneU1Std : ℝ := 1226 / 100
/-- Empirical mean control energy `83.02` for the second approximation `u_2^*(t)`. -/
noncomputable def tableOneU2Mean : ℝ := 8302 / 100
/-- Empirical energy standard deviation `11.95` for the second approximation `u_2^*(t)`. -/
noncomputable def tableOneU2Std : ℝ := 1195 / 100

/-- Mean energy ordering: `u^*(t)` uses strictly less average energy than `u_2^*(t)`, which in
turn uses strictly less average energy than `u_1^*(t)`. -/
theorem tableOne_mean_ordering :
    tableOneOptMean < tableOneU2Mean ∧ tableOneU2Mean < tableOneU1Mean := by
  norm_num [tableOneOptMean, tableOneU2Mean, tableOneU1Mean]

/-- Relative excess energy bounds for `u_1^*(t)` over `u^*(t)` (`≈ 26.53%`, strictly between
`26.5%` and `26.6%`). -/
theorem tableOne_u1_relativeExcessPercent_bounds :
    26.5 < relativeExcessPercent tableOneU1Mean tableOneOptMean ∧
      relativeExcessPercent tableOneU1Mean tableOneOptMean < 26.6 := by
  simp only [relativeExcessPercent_apply]
  norm_num [tableOneU1Mean, tableOneOptMean]

/-- Relative excess energy bounds for `u_2^*(t)` over `u^*(t)`: from the reported means `78.63`
and `83.02`, `(83.02 - 78.63) / 78.63 ≈ 5.58%` lies strictly in `(5.5%, 5.6%)`, while `u_2^*`
still achieves nearly optimal energy far below `u_1^*`. -/
theorem tableOne_u2_relativeExcessPercent_bounds :
    5.5 < relativeExcessPercent tableOneU2Mean tableOneOptMean ∧
      relativeExcessPercent tableOneU2Mean tableOneOptMean < 5.6 ∧
      relativeExcessPercent tableOneU2Mean tableOneOptMean <
        relativeExcessPercent tableOneU1Mean tableOneOptMean := by
  simp only [relativeExcessPercent_apply]
  norm_num [tableOneU2Mean, tableOneU1Mean, tableOneOptMean]

/-- Even allowing full `±0.005` two-decimal rounding uncertainty around the reported mean control
energies `78.63` and `83.02`, the relative excess percentage stays strictly below `5.65` and
cannot equal the prose figure `5.8`. -/
theorem tableOne_u2_relativeExcessPercent_rounding_lt_claimed
    {mOpt mU2 : ℝ} (hOpt : |mOpt - tableOneOptMean| ≤ 1 / 200)
    (hU2 : |mU2 - tableOneU2Mean| ≤ 1 / 200) :
    relativeExcessPercent mU2 mOpt < 5.65 ∧ relativeExcessPercent mU2 mOpt ≠ 5.8 := by
  obtain ⟨hOpt_lo, _⟩ := abs_le.mp hOpt
  obtain ⟨_, hU2_hi⟩ := abs_le.mp hU2
  have hmOpt_pos : 0 < mOpt := by norm_num [tableOneOptMean] at hOpt_lo ⊢; linarith
  have hlt : relativeExcessPercent mU2 mOpt < 5.65 := by
    rw [relativeExcessPercent_lt_iff hmOpt_pos]
    norm_num [tableOneOptMean, tableOneU2Mean] at hOpt_lo hU2_hi ⊢
    linarith
  exact ⟨hlt, by linarith⟩

/-- At the exact reported mean control energies `83.02` and `78.63`, the relative excess percentage
is strictly different from the prose value `5.8`. -/
theorem tableOne_u2_relativeExcessPercent_ne_claimed :
    relativeExcessPercent tableOneU2Mean tableOneOptMean ≠ 5.8 :=
  (tableOne_u2_relativeExcessPercent_rounding_lt_claimed
    (by norm_num) (by norm_num)).2

/-! ### Fixed-waveform multi-run event-triggered energy statistics -/

/-- Across `M` simulation runs using a fixed single-cycle waveform `w` of duration `0 < T` and
separated schedules `τ k` inside `[0, T_sim]`, the sample mean of the total horizon control
energies equals the sample mean of the trigger counts `(τ k).length` multiplied by the single-cycle
pulse energy `∫ s in 0..T, (w s) ^ 2`. -/
theorem sampleMean_eventTriggered_energy {M : ℕ} {T T_sim : ℝ} (hT : 0 < T)
    (w : ℝ → ℝ) (hw : IntervalIntegrable (fun s ↦ (w s) ^ 2) volume 0 T)
    (τ : Fin M → List ℝ) (hsep : ∀ k, IsSeparatedTriggerSchedule T (τ k))
    (hwin : ∀ k, ∀ t₀ ∈ τ k, 0 ≤ t₀ ∧ t₀ + T ≤ T_sim) :
    sampleMean (fun k : Fin M ↦
      ∫ t in (0 : ℝ)..T_sim, (eventTriggeredSignal T w (τ k) t) ^ 2) =
      sampleMean (fun k : Fin M ↦ ((τ k).length : ℝ)) *
        ∫ s in (0 : ℝ)..T, (w s) ^ 2 := by
  have hrun : (fun k : Fin M ↦
      ∫ t in (0 : ℝ)..T_sim, (eventTriggeredSignal T w (τ k) t) ^ 2) =
      fun k : Fin M ↦ (∫ s in (0 : ℝ)..T, (w s) ^ 2) * ((τ k).length : ℝ) := by
    ext k
    rw [integral_eventTriggeredSignal_sq hT hw (hsep k) (hwin k), mul_comm]
  rw [hrun, sampleMean, ProbabilityTheory.sampleMean_const_mul, mul_comm]

/-- Across `M` simulation runs using a fixed single-cycle waveform `w` of duration `0 < T` and
separated schedules `τ k` inside `[0, T_sim]`, the unbiased sample standard deviation of the total
horizon control energies equals the unbiased sample standard deviation of the trigger counts
`(τ k).length` multiplied by the single-cycle pulse energy `∫ s in 0..T, (w s) ^ 2`. -/
theorem sampleStd_eventTriggered_energy {M : ℕ} {T T_sim : ℝ} (hT : 0 < T)
    (w : ℝ → ℝ) (hw : IntervalIntegrable (fun s ↦ (w s) ^ 2) volume 0 T)
    (τ : Fin M → List ℝ) (hsep : ∀ k, IsSeparatedTriggerSchedule T (τ k))
    (hwin : ∀ k, ∀ t₀ ∈ τ k, 0 ≤ t₀ ∧ t₀ + T ≤ T_sim) :
    sampleStd (fun k : Fin M ↦
      ∫ t in (0 : ℝ)..T_sim, (eventTriggeredSignal T w (τ k) t) ^ 2) =
      sampleStd (fun k : Fin M ↦ ((τ k).length : ℝ)) *
        ∫ s in (0 : ℝ)..T, (w s) ^ 2 := by
  have hrun : (fun k : Fin M ↦
      ∫ t in (0 : ℝ)..T_sim, (eventTriggeredSignal T w (τ k) t) ^ 2) =
      fun k : Fin M ↦ (∫ s in (0 : ℝ)..T, (w s) ^ 2) * ((τ k).length : ℝ) := by
    ext k
    rw [integral_eventTriggeredSignal_sq hT hw (hsep k) (hwin k), mul_comm]
  have hE_nonneg : 0 ≤ ∫ s in (0 : ℝ)..T, (w s) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  rw [hrun, sampleStd, ProbabilityTheory.unbiasedSampleStdDev_const_mul,
    abs_of_nonneg hE_nonneg, mul_comm]

/-- When two fixed single-cycle waveforms `w₁` and `w₂` have equal strictly positive single-cycle
energy on `[0, T]`, the relative excess percentage of mean horizon energy across `M` runs equals
the relative excess percentage of mean trigger counts. -/
theorem relativeExcessPercent_eventTriggered_mean_eq_triggerCount
    {M : ℕ} {T T_sim : ℝ} (hT : 0 < T) (w₁ w₂ : ℝ → ℝ)
    (hw₁ : IntervalIntegrable (fun s ↦ (w₁ s) ^ 2) volume 0 T)
    (hw₂ : IntervalIntegrable (fun s ↦ (w₂ s) ^ 2) volume 0 T)
    (hE_eq : (∫ s in (0 : ℝ)..T, (w₂ s) ^ 2) = ∫ s in (0 : ℝ)..T, (w₁ s) ^ 2)
    (hE_pos : 0 < ∫ s in (0 : ℝ)..T, (w₁ s) ^ 2)
    (τ₁ τ₂ : Fin M → List ℝ)
    (hsep₁ : ∀ k, IsSeparatedTriggerSchedule T (τ₁ k))
    (hwin₁ : ∀ k, ∀ t₀ ∈ τ₁ k, 0 ≤ t₀ ∧ t₀ + T ≤ T_sim)
    (hsep₂ : ∀ k, IsSeparatedTriggerSchedule T (τ₂ k))
    (hwin₂ : ∀ k, ∀ t₀ ∈ τ₂ k, 0 ≤ t₀ ∧ t₀ + T ≤ T_sim) :
    relativeExcessPercent
      (sampleMean (fun k ↦
        ∫ t in (0 : ℝ)..T_sim, (eventTriggeredSignal T w₂ (τ₂ k) t) ^ 2))
      (sampleMean (fun k ↦
        ∫ t in (0 : ℝ)..T_sim, (eventTriggeredSignal T w₁ (τ₁ k) t) ^ 2)) =
      relativeExcessPercent
        (sampleMean (fun k ↦ ((τ₂ k).length : ℝ)))
        (sampleMean (fun k ↦ ((τ₁ k).length : ℝ))) := by
  rw [sampleMean_eventTriggered_energy hT w₂ hw₂ τ₂ hsep₂ hwin₂,
    sampleMean_eventTriggered_energy hT w₁ hw₁ τ₁ hsep₁ hwin₁, hE_eq]
  set E : ℝ := ∫ s in (0 : ℝ)..T, (w₁ s) ^ 2
  set m₁ : ℝ := sampleMean (fun k ↦ ((τ₁ k).length : ℝ))
  set m₂ : ℝ := sampleMean (fun k ↦ ((τ₂ k).length : ℝ))
  simp only [relativeExcessPercent_apply]
  rw [show 100 * (m₂ * E - m₁ * E) = 100 * (m₂ - m₁) * E by ring]
  exact mul_div_mul_right (100 * (m₂ - m₁)) m₁ hE_pos.ne'

/-- Concrete non-degenerate `100`-run intended-domain benchmark over `[0, 350]` ms with
`T = rhhNaturalPeriod`, using a single fixed non-constant continuous waveform
`w(s) = cos(2π s / rhhNaturalPeriod)` and genuinely varying separated trigger schedules (`5` cycles
for `k < 50` and `7` cycles for `k ≥ 50`). -/
theorem exists_fixedWaveform_hundred_run_benchmark :
    ∃ (w : ℝ → ℝ) (τ : Fin 100 → List ℝ),
      Continuous w ∧
      (∃ s₁ s₂ : ℝ, w s₁ ≠ w s₂) ∧
      (∀ k : Fin 100, IsSeparatedTriggerSchedule rhhNaturalPeriod (τ k) ∧
        ∀ t₀ ∈ τ k, 0 ≤ t₀ ∧ t₀ + rhhNaturalPeriod ≤ 350) ∧
      0 < (∫ s in (0 : ℝ)..rhhNaturalPeriod, (w s) ^ 2) ∧
      0 < sampleMean (fun k : Fin 100 ↦
        ∫ t in (0 : ℝ)..350, (eventTriggeredSignal rhhNaturalPeriod w (τ k) t) ^ 2) ∧
      0 < sampleStd (fun k : Fin 100 ↦
        ∫ t in (0 : ℝ)..350, (eventTriggeredSignal rhhNaturalPeriod w (τ k) t) ^ 2) ∧
      sampleMean (fun k : Fin 100 ↦
        ∫ t in (0 : ℝ)..350, (eventTriggeredSignal rhhNaturalPeriod w (τ k) t) ^ 2) =
        sampleMean (fun k : Fin 100 ↦ ((τ k).length : ℝ)) *
          ∫ s in (0 : ℝ)..rhhNaturalPeriod, (w s) ^ 2 ∧
      sampleStd (fun k : Fin 100 ↦
        ∫ t in (0 : ℝ)..350, (eventTriggeredSignal rhhNaturalPeriod w (τ k) t) ^ 2) =
        sampleStd (fun k : Fin 100 ↦ ((τ k).length : ℝ)) *
          ∫ s in (0 : ℝ)..rhhNaturalPeriod, (w s) ^ 2 := by
  let w : ℝ → ℝ := fun s ↦ Real.cos (2 * Real.pi * s / rhhNaturalPeriod)
  let τ₁ : List ℝ := [10, 60, 120, 200, 300]
  let τ₂ : List ℝ := [10, 50, 90, 140, 190, 250, 310]
  let τ : Fin 100 → List ℝ := fun k ↦ if (k : ℕ) < 50 then τ₁ else τ₂
  have hT : 0 < rhhNaturalPeriod := by rw [rhhNaturalPeriod_def]; norm_num
  have hw_cont : Continuous w := by fun_prop
  have hw_nonconst : ∃ s₁ s₂ : ℝ, w s₁ ≠ w s₂ := by
    refine ⟨0, rhhNaturalPeriod / 2, ?_⟩
    have harg : 2 * Real.pi * (rhhNaturalPeriod / 2) / rhhNaturalPeriod = Real.pi := by
      field_simp [hT.ne']
    simp only [w, mul_zero, zero_div, Real.cos_zero, harg, Real.cos_pi]
    norm_num
  have hsep₁ : IsSeparatedTriggerSchedule rhhNaturalPeriod τ₁ := by
    repeat' refine List.IsChain.cons_cons (by rw [rhhNaturalPeriod_def]; norm_num) ?_
    exact List.IsChain.singleton _
  have hwin₁ : ∀ t₀ ∈ τ₁, 0 ≤ t₀ ∧ t₀ + rhhNaturalPeriod ≤ 350 := by
    intro t₀ ht₀
    simp only [τ₁, List.mem_cons, List.not_mem_nil, or_false] at ht₀
    rcases ht₀ with rfl | rfl | rfl | rfl | rfl <;> rw [rhhNaturalPeriod_def] <;> norm_num
  have hsep₂ : IsSeparatedTriggerSchedule rhhNaturalPeriod τ₂ := by
    repeat' refine List.IsChain.cons_cons (by rw [rhhNaturalPeriod_def]; norm_num) ?_
    exact List.IsChain.singleton _
  have hwin₂ : ∀ t₀ ∈ τ₂, 0 ≤ t₀ ∧ t₀ + rhhNaturalPeriod ≤ 350 := by
    intro t₀ ht₀
    simp only [τ₂, List.mem_cons, List.not_mem_nil, or_false] at ht₀
    rcases ht₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [rhhNaturalPeriod_def] <;> norm_num
  have hsep : ∀ k : Fin 100, IsSeparatedTriggerSchedule rhhNaturalPeriod (τ k) := fun k ↦ by
    dsimp only [τ]; split_ifs <;> assumption
  have hwin : ∀ k : Fin 100, ∀ t₀ ∈ τ k, 0 ≤ t₀ ∧ t₀ + rhhNaturalPeriod ≤ 350 := fun k ↦ by
    dsimp only [τ]; split_ifs <;> assumption
  have hw_int : IntervalIntegrable (fun s ↦ (w s) ^ 2) volume 0 rhhNaturalPeriod :=
    (hw_cont.pow 2).intervalIntegrable 0 rhhNaturalPeriod
  have hE_pos : 0 < ∫ s in (0 : ℝ)..rhhNaturalPeriod, (w s) ^ 2 := by
    refine intervalIntegral.integral_pos hT (hw_cont.pow 2).continuousOn
      (fun _ _ ↦ sq_nonneg _) ⟨0, ⟨le_rfl, hT.le⟩, ?_⟩
    simp [w]
  have hmean_eq := sampleMean_eventTriggered_energy hT w hw_int τ hsep hwin
  have hstd_eq := sampleStd_eventTriggered_energy hT w hw_int τ hsep hwin
  have hm_pos : 0 < sampleMean (fun k : Fin 100 ↦ ((τ k).length : ℝ)) := by
    rw [sampleMean_def]
    refine mul_pos (by norm_num) (Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty)
    dsimp only [τ]; split_ifs <;> norm_num [τ₁, τ₂]
  have hs_pos : 0 < sampleStd (fun k : Fin 100 ↦ ((τ k).length : ℝ)) := by
    rw [sampleStd_def, Real.sqrt_pos]
    refine lt_of_le_of_ne (sampleVariance_nonneg _) fun h0 ↦ ?_
    have heq := (sampleVariance_eq_zero_iff (by decide : 1 < 100) _).mp h0.symm
      ⟨0, by decide⟩ ⟨50, by decide⟩
    norm_num [τ, τ₁, τ₂] at heq
  exact ⟨w, τ, hw_cont, hw_nonconst, fun k ↦ ⟨hsep k, hwin k⟩, hE_pos,
    hmean_eq ▸ mul_pos hm_pos hE_pos, hstd_eq ▸ mul_pos hs_pos hE_pos, hmean_eq, hstd_eq⟩

end Papers.arxiv_2509_19531
