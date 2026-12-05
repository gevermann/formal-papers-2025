module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred J. Hickernell, Nathan Kirk, Aleksei G.
   Sorokin, "Quasi-Monte Carlo Methods: What, Why, and How?", arXiv:2502.03644,
   https://arxiv.org/abs/2502.03644. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.EmpiricalProcess.UniformCubeDiscrepancy
public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.MeasureTheory.Function.Jacobian
public import Papers.arxiv_2502_03644.DigitalNet
public import Papers.arxiv_2502_03644.Keister
public import Papers.arxiv_2502_03644.Lattice

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stopping Criteria, Structured Gram Matrices, Variable Transformations, and CDF Representations

Formalization of Sections 6 ("Stopping Criteria"), 7.1 ("Variable Transformations"), and 8
("Beyond Computing Expectations") of Fred J. Hickernell, Nathan Kirk, and Aleksei G. Sorokin,
*Quasi-Monte Carlo Methods: What, Why, and How?* (`arXiv:2502.03644`) under standard Lean axioms.

## Main declarations

* **Stopping criteria & replicated qMC**: `gaussianCIHalfWidth`, `gaussianCIWidth`,
  `gaussianCIWidth_lt_of_gt_sq`, `gaussianCIWidth_lt_iff_gt_sq`,
  `gaussianCIHalfWidth_lt_half_of_gt_sq`, `gaussianCIHalfWidth_lt_of_gt_sq`,
  `gaussianReal_ci_coverage`, `hasLaw_gaussianReal_ci_coverage`,
  `integral_mcSampleBesselVariance_uniformCubeSeqMeasure`, `replicatedCubatureMean`,
  `replicatedSampleVariance`, `integral_replicatedCubatureMean`,
  `variance_replicatedCubatureMean`, `meanSquaredError_replicatedCubatureMean`,
  `integral_replicatedSampleVariance`.
* **Structured Gram matrices**: `gramMatrix`, `gramMatrix_isSymm_of_symm`,
  `gramMatrix_shiftedLattice_eq_circulant`, `gramMatrix_digitallyShiftedNet_eq_xor`,
  `gramMatrix_digitallyShiftedNet_isSymm`, `gramMatrix_digitallyShiftedNet_blockToeplitz`,
  `gramMatrix_digitallyShiftedNet_recursive_blockToeplitz`.
* **Variable transformations & importance sampling**: `transformedIntegrand`,
  `map_uniformCubeMeasure_eq_withDensity`, `integral_variableTransformation_eq`,
  `integrableOn_variableTransformation_iff`, `transformedIntegrand_eq_const_of_prop`,
  `variance_transformedIntegrand_eq_zero_of_prop`, `transformedIntegrand_eq_comp_of_eq`,
  `integral_eq_integral_comp_of_measurePreserving`.
* **Distribution function representation**: `sublevelIndicator`, `memLp_sublevelIndicator`,
  `integrable_sublevelIndicator`, `cdf_eq_integral_indicator_uniformCubeMeasure`,
  `cdf_map_uniformCubeMeasure_eq_integral`,
  `cdf_map_uniformCubeMeasure_eq_uniformCubeExpectation`,
  `integral_cubatureMean_sublevelIndicator`, `hasDerivAt_cdf_integral_of_density`.

## Source correspondence

`HickernellMCQMC2024_QMCTutorialarxiv.tex` (`arXiv:2502.03644`):
* Section 6 (`\label{sec:stop}`, `\eqref{eq:sc_clt_iid_n}`): Gaussian confidence interval width
  and coverage, Bessel sample variance unbiasedness, replicated qMC moments, and circulant /
  recursive block-Toeplitz Gram matrices for shifted lattices and digitally shifted digital nets.
* Section 7.1 (Variable Transformations): pushforward density, change-of-variables importance
  sampling identity, zero-variance optimal density $\nu \propto g\lambda$, and pushforward
  simplification.
* Section 8: integral representation of
  $F(y) = \mathbb{P}(f(\boldsymbol{X}) \le y)$ and density derivative $\varrho(y) = F'(y)$.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set PaperLib
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2502_03644

/-! ### 1. Stopping Criteria: Gaussian Confidence Intervals, Bessel Variance & Replicated qMC -/

/-- Half-width $Z^{1-\alpha/2} \sigma / \sqrt{n}$ of the two-sided level-$(1-\alpha)$ Gaussian
confidence interval for a sample mean of $n$ observations with standard deviation $\sigma$. -/
noncomputable def gaussianCIHalfWidth (α σ : ℝ) (n : ℕ) : ℝ :=
  stdNormalQuantile (1 - α / 2) * σ / √(n : ℝ)

theorem gaussianCIHalfWidth_def :
    gaussianCIHalfWidth = fun α σ (n : ℕ) ↦ stdNormalQuantile (1 - α / 2) * σ / √(n : ℝ) := by rfl

@[simp, grind =] theorem gaussianCIHalfWidth_apply (α σ : ℝ) (n : ℕ) :
    gaussianCIHalfWidth α σ n = stdNormalQuantile (1 - α / 2) * σ / √(n : ℝ) := by rfl

/-- Total width $2 Z^{1-\alpha/2} \sigma / \sqrt{n}$ of the level-$(1-\alpha)$ Gaussian CI. -/
noncomputable def gaussianCIWidth (α σ : ℝ) (n : ℕ) : ℝ :=
  2 * gaussianCIHalfWidth α σ n

theorem gaussianCIWidth_def (α σ : ℝ) (n : ℕ) :
    gaussianCIWidth α σ n = 2 * gaussianCIHalfWidth α σ n := by rfl

@[simp, grind =] theorem gaussianCIWidth_apply (α σ : ℝ) (n : ℕ) :
    gaussianCIWidth α σ n = 2 * (stdNormalQuantile (1 - α / 2) * σ / √(n : ℝ)) := by rfl

/-- Expression of `gaussianCIHalfWidth` via the upper normal quantile $Z^{1-\alpha/2}$. -/
theorem gaussianCIHalfWidth_eq_upperQuantile (α σ : ℝ) (n : ℕ) :
    gaussianCIHalfWidth α σ n = stdNormalUpperQuantile (α / 2) * σ / √(n : ℝ) := by
  rw [gaussianCIHalfWidth_apply, stdNormalUpperQuantile_apply]

/-- For $0 < \alpha < 1$, the upper standard normal quantile $Z^{1-\alpha/2}$ is positive. -/
theorem stdNormalQuantile_one_sub_half_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < stdNormalQuantile (1 - α / 2) := by
  rw [← stdNormalQuantile_one_half]
  exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩
    (by linarith)

/-- For $0 < \alpha < 1$, $\sigma > 0$, and $n \ge 1$, `gaussianCIHalfWidth α σ n` is positive. -/
theorem gaussianCIHalfWidth_pos {α σ : ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hσ : 0 < σ) (hn : 1 ≤ n) :
    0 < gaussianCIHalfWidth α σ n := by
  rw [gaussianCIHalfWidth_apply]
  have hz : 0 < stdNormalQuantile (1 - α / 2) := stdNormalQuantile_one_sub_half_pos hα0 hα1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  positivity

/-- CLT sample-size threshold: if $n > (2 Z^{1-\alpha/2} \sigma / \varepsilon)^2$, then the
confidence-interval width satisfies $2 Z^{1-\alpha/2} \sigma / \sqrt{n} < \varepsilon$. -/
theorem gaussianCIWidth_lt_of_gt_sq {α σ ε : ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hσ : 0 < σ) (hε : 0 < ε)
    (hn : (2 * stdNormalQuantile (1 - α / 2) * σ / ε) ^ 2 < (n : ℝ)) :
    gaussianCIWidth α σ n < ε := by
  have hz : 0 < stdNormalQuantile (1 - α / 2) := stdNormalQuantile_one_sub_half_pos hα0 hα1
  have hsqrt_gt : 2 * stdNormalQuantile (1 - α / 2) * σ / ε < √(n : ℝ) :=
    Real.lt_sqrt_of_sq_lt hn
  have hsqrt_pos : 0 < √(n : ℝ) := lt_trans (by positivity) hsqrt_gt
  rw [gaussianCIWidth_apply, ← mul_div_assoc, ← mul_assoc, div_lt_iff₀ hsqrt_pos]
  exact ((div_lt_iff₀ hε).mp hsqrt_gt).trans_eq (mul_comm _ _)

/-- Exact equivalence for $n \ge 1$ between $n > (2 Z^{1-\alpha/2} \sigma / \varepsilon)^2$ and
`gaussianCIWidth α σ n < ε`. -/
theorem gaussianCIWidth_lt_iff_gt_sq {α σ ε : ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hσ : 0 < σ) (hε : 0 < ε) (hn : 1 ≤ n) :
    gaussianCIWidth α σ n < ε ↔ (2 * stdNormalQuantile (1 - α / 2) * σ / ε) ^ 2 < (n : ℝ) := by
  refine ⟨fun hw ↦ ?_, gaussianCIWidth_lt_of_gt_sq hα0 hα1 hσ hε⟩
  have hz : 0 < stdNormalQuantile (1 - α / 2) := stdNormalQuantile_one_sub_half_pos hα0 hα1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlt : 2 * stdNormalQuantile (1 - α / 2) * σ / ε < √(n : ℝ) := by
    rw [gaussianCIWidth_apply, ← mul_div_assoc, ← mul_assoc, div_lt_iff₀ hsqrt_pos] at hw
    rw [div_lt_iff₀ hε]; linarith
  have hsq : (2 * stdNormalQuantile (1 - α / 2) * σ / ε) ^ 2 < (√(n : ℝ)) ^ 2 :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  rwa [Real.sq_sqrt hn_pos.le] at hsq

/-- Under $n > (2 Z^{1-\alpha/2} \sigma / \varepsilon)^2$, the half-width is below
$\varepsilon / 2$. -/
theorem gaussianCIHalfWidth_lt_half_of_gt_sq {α σ ε : ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hσ : 0 < σ) (hε : 0 < ε)
    (hn : (2 * stdNormalQuantile (1 - α / 2) * σ / ε) ^ 2 < (n : ℝ)) :
    gaussianCIHalfWidth α σ n < ε / 2 := by
  have hw := gaussianCIWidth_lt_of_gt_sq hα0 hα1 hσ hε hn
  rw [gaussianCIWidth_def] at hw; linarith

/-- Under $n > (2 Z^{1-\alpha/2} \sigma / \varepsilon)^2$, the half-width is below
$\varepsilon$. -/
theorem gaussianCIHalfWidth_lt_of_gt_sq {α σ ε : ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hσ : 0 < σ) (hε : 0 < ε)
    (hn : (2 * stdNormalQuantile (1 - α / 2) * σ / ε) ^ 2 < (n : ℝ)) :
    gaussianCIHalfWidth α σ n < ε :=
  (gaussianCIHalfWidth_lt_half_of_gt_sq hα0 hα1 hσ hε hn).trans (by linarith)

/-- Exact coverage of the symmetric Gaussian confidence interval: for $\sigma > 0$, $n \ge 1$, and
$0 < \alpha < 1$, a $\mathcal{N}(\mu, \sigma^2 / n)$ variable falls in
$[\mu - Z^{1-\alpha/2}\sigma/\sqrt{n}, \mu + Z^{1-\alpha/2}\sigma/\sqrt{n}]$ with probability
$1 - \alpha$. -/
theorem gaussianReal_ci_coverage (μ : ℝ) {α σ : ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hσ : 0 < σ) (hn : 1 ≤ n) :
    (gaussianReal μ ⟨σ ^ 2 / (n : ℝ), by positivity⟩).real
      (Set.Icc (μ - gaussianCIHalfWidth α σ n) (μ + gaussianCIHalfWidth α σ n)) = 1 - α := by
  let v : ℝ≥0 := ⟨σ ^ 2 / (n : ℝ), by positivity⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hv_pos : (0 : ℝ) < (v : ℝ) := div_pos (sq_pos_of_pos hσ) hn_pos
  have hv : v ≠ 0 := fun h0 ↦ by have : (v : ℝ) = 0 := congrArg NNReal.toReal h0; linarith
  have hw_pos : 0 < gaussianCIHalfWidth α σ n := gaussianCIHalfWidth_pos hα0 hα1 hσ hn
  have hsqrt_v : √(v : ℝ) = σ / √(n : ℝ) := by
    change √(σ ^ 2 / (n : ℝ)) = σ / √(n : ℝ)
    rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have hsd_ne : σ / √(n : ℝ) ≠ 0 := div_ne_zero hσ.ne' (Real.sqrt_pos.mpr hn_pos).ne'
  have hright : ((μ + gaussianCIHalfWidth α σ n) - μ) / √(v : ℝ) =
      stdNormalQuantile (1 - α / 2) := by
    rw [add_sub_cancel_left, hsqrt_v, gaussianCIHalfWidth_apply, mul_div_assoc,
      mul_div_cancel_right₀ _ hsd_ne]
  have hleft : ((μ - gaussianCIHalfWidth α σ n) - μ) / √(v : ℝ) =
      -stdNormalQuantile (1 - α / 2) := by
    rw [sub_sub_cancel_left, hsqrt_v, gaussianCIHalfWidth_apply, neg_div, mul_div_assoc,
      mul_div_cancel_right₀ _ hsd_ne]
  rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one μ hv (by linarith)
    Set.Ioo_subset_Icc_self Subset.rfl, hright, hleft,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    cdf_gaussianReal_stdNormalQuantile (by linarith) (by linarith)]
  ring

/-- Random-variable coverage form: if $\hat{\mu} \sim \mathcal{N}(\mu, \sigma^2 / n)$, then
$\mathbb{P}(\mu \in [\hat{\mu} - Z^{1-\alpha/2}\sigma/\sqrt{n},
\hat{\mu} + Z^{1-\alpha/2}\sigma/\sqrt{n}]) = 1 - \alpha$. -/
theorem hasLaw_gaussianReal_ci_coverage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ α σ : ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hσ : 0 < σ) (hn : 1 ≤ n)
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2 / (n : ℝ), by positivity⟩) P) :
    P.real {ω | μ ∈ Set.Icc (X ω - gaussianCIHalfWidth α σ n)
      (X ω + gaussianCIHalfWidth α σ n)} = 1 - α := by
  have hset : {ω | μ ∈ Set.Icc (X ω - gaussianCIHalfWidth α σ n)
      (X ω + gaussianCIHalfWidth α σ n)} =
      X ⁻¹' Set.Icc (μ - gaussianCIHalfWidth α σ n) (μ + gaussianCIHalfWidth α σ n) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Icc,
    hX.map_eq, ← measureReal_def]
  exact gaussianReal_ci_coverage μ hα0 hα1 hσ hn

private lemma covariance_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₁ X₂ Y₁ Y₂ : Ω → ℝ} (hX : X₁ =ᵐ[μ] X₂) (hY : Y₁ =ᵐ[μ] Y₂) :
    cov[X₁, Y₁; μ] = cov[X₂, Y₂; μ] := by
  rw [covariance, covariance, integral_congr_ae hX, integral_congr_ae hY]
  exact integral_congr_ae (by filter_upwards [hX, hY] with _ h1 h2; rw [h1, h2])

private lemma integral_eval_infinitePi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (hF : Integrable F μ) (k : ℕ) :
    ∫ ω : ℕ → Ω, F (ω k) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) = ∫ x, F x ∂μ := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k
  have haesm : AEStronglyMeasurable F
      (Measure.map (fun ω : ℕ → Ω ↦ ω k) (Measure.infinitePi fun _ : ℕ ↦ μ)) :=
    hmp.map_eq.symm ▸ hF.aestronglyMeasurable
  conv_rhs => rw [← hmp.map_eq]
  exact (integral_map hmp.measurable.aemeasurable haesm).symm

private lemma variance_eval_infinitePi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (hF : MemLp F 2 μ) (k : ℕ) :
    variance (fun ω : ℕ → Ω ↦ F (ω k)) (Measure.infinitePi fun _ : ℕ ↦ μ) = variance F μ := by
  let g := hF.aemeasurable.mk F
  have hg_meas : Measurable g := hF.aemeasurable.measurable_mk
  have hF_ae : F =ᵐ[μ] g := hF.aemeasurable.ae_eq_mk
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k
  have hobs_ae : (fun ω : ℕ → Ω ↦ F (ω k)) =ᵐ[Measure.infinitePi fun _ : ℕ ↦ μ]
      fun ω ↦ g (ω k) := hmp.quasiMeasurePreserving.ae_eq_comp hF_ae
  rw [variance_congr hobs_ae, variance_congr hF_ae]
  conv_rhs => rw [← hmp.map_eq]
  rw [variance_map hg_meas.aemeasurable hmp.measurable.aemeasurable]
  rfl

private lemma covariance_eval_infinitePi_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (hF : MemLp F 2 μ) {i j : ℕ} (hij : i ≠ j) :
    cov[fun ω : ℕ → Ω ↦ F (ω i), fun ω : ℕ → Ω ↦ F (ω j);
      Measure.infinitePi fun _ : ℕ ↦ μ] = 0 := by
  let g := hF.aemeasurable.mk F
  have hg_meas : Measurable g := hF.aemeasurable.measurable_mk
  have hF_ae : F =ᵐ[μ] g := hF.aemeasurable.ae_eq_mk
  have hobs_ae : ∀ k : ℕ, (fun ω : ℕ → Ω ↦ F (ω k)) =ᵐ[Measure.infinitePi fun _ : ℕ ↦ μ]
      fun ω ↦ g (ω k) := fun k ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k).quasiMeasurePreserving.ae_eq_comp hF_ae
  have hgL2 : ∀ k : ℕ, MemLp (fun ω : ℕ → Ω ↦ g (ω k)) 2 (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    fun k ↦ (hF.ae_eq hF_ae).comp_measurePreserving
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k)
  rw [covariance_congr_ae (hobs_ae i) (hobs_ae j)]
  exact (((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)).indepFun hij).comp
    hg_meas hg_meas).covariance_eq_zero (hgL2 i) (hgL2 j)

/-- Unbiasedness of the Bessel-corrected sample variance
$S^2 = (n_0 - 1)^{-1} \sum_{i=0}^{n_0-1} (f(\boldsymbol{x}_i) - \hat{\mu})^2$ for $n_0 \ge 2$
i.i.d. uniform nodes in $[0, 1]^d$. -/
theorem integral_mcSampleBesselVariance_uniformCubeSeqMeasure {d n₀ : ℕ} (hn₀ : 2 ≤ n₀)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (uniformCubeMeasure d)) :
    ∫ ω, mcSampleBesselVariance n₀ (fun i ↦ f (ω i)) ∂uniformCubeSeqMeasure d =
      variance f (uniformCubeMeasure d) := by
  rw [uniformCubeSeqMeasure_def]
  exact integral_mcSampleBesselVariance_eq hn₀
    (fun i _ ↦ hf.comp_measurePreserving (measurePreserving_eval_infinitePi _ i))
    (fun i _ ↦ integral_eval_infinitePi (hf.integrable one_le_two) i)
    (fun i _ ↦ variance_eval_infinitePi hf i)
    (fun i _ j _ hij ↦ covariance_eval_infinitePi_eq_zero hf hij)

/-- Replicated randomized qMC estimator
$\hat{\mu}_{nR} = R^{-1} \sum_{r=0}^{R-1} \hat{\mu}^{(r)}$ averaging $R$ independent
$n$-node cubature sample means. -/
noncomputable def replicatedCubatureMean {d : ℕ} (R n : ℕ) (f : (Fin d → ℝ) → ℝ)
    (X : ℕ → ℕ → Fin d → ℝ) : ℝ :=
  mcSampleMean R fun r ↦ cubatureMean n f (X r)

theorem replicatedCubatureMean_def {d : ℕ} (R n : ℕ) (f : (Fin d → ℝ) → ℝ)
    (X : ℕ → ℕ → Fin d → ℝ) :
    replicatedCubatureMean R n f X = mcSampleMean R (fun r ↦ cubatureMean n f (X r)) := by rfl

@[simp, grind =] theorem replicatedCubatureMean_apply {d : ℕ} (R n : ℕ) (f : (Fin d → ℝ) → ℝ)
    (X : ℕ → ℕ → Fin d → ℝ) :
    replicatedCubatureMean R n f X =
      (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X r i) := by
  simp only [replicatedCubatureMean_def, mcSampleMean_apply, cubatureMean_apply]

/-- Bessel-corrected between-replication sample variance
$S^2 = (R - 1)^{-1} \sum_{r=0}^{R-1} (\hat{\mu}^{(r)} - \hat{\mu}_{nR})^2$ for $R$ replicated
$n$-node randomized qMC estimators. -/
noncomputable def replicatedSampleVariance {d : ℕ} (R n : ℕ) (f : (Fin d → ℝ) → ℝ)
    (X : ℕ → ℕ → Fin d → ℝ) : ℝ :=
  mcSampleBesselVariance R fun r ↦ cubatureMean n f (X r)

theorem replicatedSampleVariance_def {d : ℕ} (R n : ℕ) (f : (Fin d → ℝ) → ℝ)
    (X : ℕ → ℕ → Fin d → ℝ) :
    replicatedSampleVariance R n f X =
      mcSampleBesselVariance R (fun r ↦ cubatureMean n f (X r)) := by rfl

@[simp, grind =] theorem replicatedSampleVariance_apply {d : ℕ} (R n : ℕ) (f : (Fin d → ℝ) → ℝ)
    (X : ℕ → ℕ → Fin d → ℝ) :
    replicatedSampleVariance R n f X = ((R : ℝ) - 1)⁻¹ * ∑ r ∈ Finset.range R,
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X r i) -
        (R : ℝ)⁻¹ * ∑ s ∈ Finset.range R, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X s i)) ^ 2 := by
  simp only [replicatedSampleVariance_def, mcSampleBesselVariance_apply, mcSampleMean_apply,
    cubatureMean_apply]

theorem replicatedSampleVariance_nonneg {d : ℕ} (R n : ℕ) (f : (Fin d → ℝ) → ℝ)
    (X : ℕ → ℕ → Fin d → ℝ) : 0 ≤ replicatedSampleVariance R n f X :=
  mcSampleBesselVariance_nonneg R _

/-- Unbiasedness of `replicatedCubatureMean` across $R \ge 1$ i.i.d. replications of an unbiased
$n$-node randomized cubature rule. -/
theorem integral_replicatedCubatureMean {d R n : ℕ} (hR : 1 ≤ R)
    {μ_rep : Measure (ℕ → Fin d → ℝ)} [IsProbabilityMeasure μ_rep]
    {f : (Fin d → ℝ) → ℝ} {μ : ℝ} (hint : Integrable (cubatureMean n f) μ_rep)
    (hmean : ∫ ω, cubatureMean n f ω ∂μ_rep = μ) :
    ∫ X, replicatedCubatureMean R n f X ∂(Measure.infinitePi fun _ : ℕ ↦ μ_rep) = μ := by
  simp_rw [replicatedCubatureMean_def]
  exact integral_mcSampleMean_eq hR
    (fun r _ ↦ (measurePreserving_eval_infinitePi _ r).integrable_comp_of_integrable hint)
    (fun r _ ↦ (integral_eval_infinitePi hint r).trans hmean)

/-- Variance of `replicatedCubatureMean` across $R \ge 1$ i.i.d. replications:
$\mathrm{Var}(\hat{\mu}_{nR}) = \mathrm{Var}(\hat{\mu}^{(1)}) / R$. -/
theorem variance_replicatedCubatureMean {d R n : ℕ} (hR : 1 ≤ R)
    {μ_rep : Measure (ℕ → Fin d → ℝ)} [IsProbabilityMeasure μ_rep]
    {f : (Fin d → ℝ) → ℝ} (hL2 : MemLp (cubatureMean n f) 2 μ_rep) :
    variance (fun X ↦ replicatedCubatureMean R n f X) (Measure.infinitePi fun _ : ℕ ↦ μ_rep) =
      variance (cubatureMean n f) μ_rep / (R : ℝ) := by
  simp_rw [replicatedCubatureMean_def]
  exact variance_mcSampleMean_of_cov_eq_zero hR
    (fun r _ ↦ hL2.comp_measurePreserving (measurePreserving_eval_infinitePi _ r))
    (fun r _ ↦ variance_eval_infinitePi hL2 r)
    (fun i _ j _ hij ↦ covariance_eval_infinitePi_eq_zero hL2 hij)

/-- Mean squared error of `replicatedCubatureMean` across $R \ge 1$ i.i.d. unbiased replications:
$\mathrm{MSE}(\hat{\mu}_{nR}, \mu) = \mathrm{Var}(\hat{\mu}^{(1)}) / R$. -/
theorem meanSquaredError_replicatedCubatureMean {d R n : ℕ} (hR : 1 ≤ R)
    {μ_rep : Measure (ℕ → Fin d → ℝ)} [IsProbabilityMeasure μ_rep]
    {f : (Fin d → ℝ) → ℝ} {μ : ℝ} (hL2 : MemLp (cubatureMean n f) 2 μ_rep)
    (hmean : ∫ ω, cubatureMean n f ω ∂μ_rep = μ) :
    meanSquaredError (fun X ↦ replicatedCubatureMean R n f X) μ
      (Measure.infinitePi fun _ : ℕ ↦ μ_rep) =
      variance (cubatureMean n f) μ_rep / (R : ℝ) := by
  have hmem : MemLp (fun X ↦ replicatedCubatureMean R n f X) 2
      (Measure.infinitePi fun _ : ℕ ↦ μ_rep) := by
    simp_rw [replicatedCubatureMean_def]
    exact memLp_mcSampleMean fun r _ ↦
      hL2.comp_measurePreserving (measurePreserving_eval_infinitePi _ r)
  rw [meanSquaredError_eq_variance_add_estimatorBias_sq hmem,
    variance_replicatedCubatureMean hR hL2, estimatorBias_apply,
    integral_replicatedCubatureMean hR (hL2.integrable one_le_two) hmean, sub_self, sq, mul_zero,
    add_zero]

/-- Unbiasedness of `replicatedSampleVariance` for $\mathrm{Var}(\hat{\mu}^{(1)})$ across
$R \ge 2$ i.i.d. replications. -/
theorem integral_replicatedSampleVariance {d R n : ℕ} (hR : 2 ≤ R)
    {μ_rep : Measure (ℕ → Fin d → ℝ)} [IsProbabilityMeasure μ_rep]
    {f : (Fin d → ℝ) → ℝ} (hL2 : MemLp (cubatureMean n f) 2 μ_rep) :
    ∫ X, replicatedSampleVariance R n f X ∂(Measure.infinitePi fun _ : ℕ ↦ μ_rep) =
      variance (cubatureMean n f) μ_rep := by
  simp_rw [replicatedSampleVariance_def]
  exact integral_mcSampleBesselVariance_eq hR
    (fun r _ ↦ hL2.comp_measurePreserving (measurePreserving_eval_infinitePi _ r))
    (fun r _ ↦ integral_eval_infinitePi (hL2.integrable one_le_two) r)
    (fun r _ ↦ variance_eval_infinitePi hL2 r)
    (fun i _ j _ hij ↦ covariance_eval_infinitePi_eq_zero hL2 hij)

/-! ### 2. Structured Gram Matrices for Fast Bayesian Cubature -/

/-- The $n \times n$ Gram matrix $\mathsf{K} = (K(\boldsymbol{x}_i, \boldsymbol{x}_j))_{i,j}$
of a kernel $K : X \to X \to \mathbb{R}$ evaluated at a node set $P : \mathrm{Fin}\,n \to X$. -/
def gramMatrix {X : Type*} {n : ℕ} (K : X → X → ℝ) (P : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ K (P i) (P j)

theorem gramMatrix_def {X : Type*} {n : ℕ} (K : X → X → ℝ) (P : Fin n → X) :
    gramMatrix K P = Matrix.of fun i j ↦ K (P i) (P j) := by rfl

@[simp, grind =] theorem gramMatrix_apply {X : Type*} {n : ℕ} (K : X → X → ℝ)
    (P : Fin n → X) (i j : Fin n) : gramMatrix K P i j = K (P i) (P j) := by rfl

/-- The Gram matrix of a symmetric kernel is symmetric. -/
theorem gramMatrix_isSymm_of_symm {X : Type*} {n : ℕ} {K : X → X → ℝ}
    (hK : ∀ x y, K x y = K y x) (P : Fin n → X) : (gramMatrix K P).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, hK]

/-- Circulant Gram matrix theorem: pairing a shifted rank-$1$ lattice with a shift-invariant
kernel $K^{\mathrm{shift}}(\boldsymbol{t}, \boldsymbol{x}) =
\widetilde{K}(\boldsymbol{t} - \boldsymbol{x} \bmod \boldsymbol{1})$ yields a circulant Gram
matrix independent of the shift $\boldsymbol{\Delta}$. -/
theorem gramMatrix_shiftedLattice_eq_circulant {d n : ℕ} (hn : 1 ≤ n)
    (K_tilde : (Fin d → ℝ) → ℝ) (h : Fin d → ℤ) (Δ : Fin d → ℝ) :
    gramMatrix (fun t x ↦ K_tilde (modOneSub t x))
      (fun i : Fin n ↦ modOneAdd (latticeNode n h i.val) Δ) =
      Matrix.circulant fun k : Fin n ↦ K_tilde (latticeNode n h k.val) := by
  ext i j
  simp only [gramMatrix_apply, Matrix.circulant_apply, modOneSub_modOneAdd_right,
    latticeNode_sub hn h i.val j.val]
  congr 2
  have hj_mod : j.val % n = j.val := Nat.mod_eq_of_lt j.isLt
  have hsub_val : (i - j).val = (n - j.val + i.val) % n := rfl
  rw [hj_mod, hsub_val, show i.val + n - j.val = n - j.val + i.val by omega]

private lemma binaryDigitXor_cancel_shift {M₁ M₂ : ℕ} {x y Δ : ℝ}
    (hx : IsDyadicBounded M₁ x) (hy : IsDyadicBounded M₂ y) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) :
    binaryDigitXor (binaryDigitXor x Δ) (binaryDigitXor y Δ) = binaryDigitXor x y := by
  conv_lhs => rw [binaryDigitXor_def]
  conv_rhs => rw [binaryDigitXor_def]
  congr 1; funext a
  rw [realDigit_binaryDigitXor_of_isDyadicBounded hx hΔ a,
    realDigit_binaryDigitXor_of_isDyadicBounded hy hΔ a]
  have hmod : ((QMC.realDigit 2 x a + QMC.realDigit 2 Δ a) % 2 +
      (QMC.realDigit 2 y a + QMC.realDigit 2 Δ a) % 2) % 2 =
      (QMC.realDigit 2 x a + QMC.realDigit 2 y a) % 2 := by omega
  rw [hmod]

/-- Dyadic-XOR Gram matrix theorem: pairing a digitally shifted base-$2$ digital net with a
digitally-shift-invariant kernel $K^{\mathrm{dig}}(\boldsymbol{t}, \boldsymbol{x}) =
\widetilde{K}(\boldsymbol{t} \oplus \boldsymbol{x})$ yields entries
$\mathsf{K}_{ij} = \widetilde{K}(\boldsymbol{x}_{i \oplus j}^{\mathrm{dig}})$, independent of the
digital shift $\boldsymbol{\Delta} \in [0, 1)^d$. -/
theorem gramMatrix_digitallyShiftedNet_eq_xor {d m : ℕ} {C : Fin d → ℕ → ℕ → ZMod 2}
    (hC : IsFinColSupported C) (K_tilde : (Fin d → ℝ) → ℝ)
    {Δ : Fin d → ℝ} (hΔ : Δ ∈ MeasureTheory.unitCube d) (i j : Fin (2 ^ m)) :
    gramMatrix (fun t x ↦ K_tilde (binaryDigitXorVec t x))
      (fun k : Fin (2 ^ m) ↦ binaryDigitXorVec (digitalNetPrefix C m k) Δ) i j =
      K_tilde (digitalSeq C (i.val ^^^ j.val)) := by
  simp only [gramMatrix_apply, digitalNetPrefix_apply]; congr 1
  obtain ⟨M₁, hM₁⟩ := exists_isDyadicBounded_digitalSeq hC i.val
  obtain ⟨M₂, hM₂⟩ := exists_isDyadicBounded_digitalSeq hC j.val
  rw [digitalSeq_xor hC i.val j.val]
  ext c; simp only [binaryDigitXorVec_apply]
  exact binaryDigitXor_cancel_shift (hM₁ c) (hM₂ c) (MeasureTheory.mem_unitCube.mp hΔ c)

/-- Symmetry of the Gram matrix of a digitally shifted digital net paired with any
digitally-shift-invariant kernel. -/
theorem gramMatrix_digitallyShiftedNet_isSymm {d m : ℕ} {C : Fin d → ℕ → ℕ → ZMod 2}
    (hC : IsFinColSupported C) (K_tilde : (Fin d → ℝ) → ℝ)
    {Δ : Fin d → ℝ} (hΔ : Δ ∈ MeasureTheory.unitCube d) :
    (gramMatrix (fun t x ↦ K_tilde (binaryDigitXorVec t x))
      (fun k : Fin (2 ^ m) ↦ binaryDigitXorVec (digitalNetPrefix C m k) Δ)).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, gramMatrix_digitallyShiftedNet_eq_xor hC K_tilde hΔ j i,
    gramMatrix_digitallyShiftedNet_eq_xor hC K_tilde hΔ i j, Nat.xor_comm]

private lemma add_two_pow_eq_xor_of_mul_two_pow_add {k c a : ℕ} (ha : a < 2 ^ k) :
    c * 2 ^ (k + 1) + a + 2 ^ k = (c * 2 ^ (k + 1) + a) ^^^ 2 ^ k := by
  refine QMC.nat_eq_of_digit_eq (b := 2) (by omega) fun r ↦ ?_
  rw [digit_two_xor, digit_two_two_pow]
  by_cases hr : r < k
  · have hdiv : (c * 2 ^ (k + 1) + a + 2 ^ k) / 2 ^ r =
        (c * 2 ^ (k + 1) + a) / 2 ^ r + 2 ^ (k - r) := by
      rw [Nat.add_div_of_dvd_left (Nat.pow_dvd_pow 2 hr.le), Nat.pow_div hr.le (by omega)]
    have heven : 2 ∣ 2 ^ (k - r) := dvd_pow_self 2 (by omega)
    simp only [QMC.digit_def, hdiv, hr.ne, ite_false, add_zero, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd heven, Nat.mod_mod]
  · by_cases hreq : r = k
    · subst r
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      have hdiv_lhs : (c * 2 ^ (k + 1) + a + 2 ^ k) / 2 ^ k = 2 * c + 1 := by
        rw [show c * 2 ^ (k + 1) + a + 2 ^ k = 2 ^ k * (2 * c + 1) + a by rw [hpow]; ring,
          Nat.mul_add_div (by positivity), Nat.div_eq_of_lt ha, add_zero]
      have hdiv_rhs : (c * 2 ^ (k + 1) + a) / 2 ^ k = 2 * c := by
        rw [show c * 2 ^ (k + 1) + a = 2 ^ k * (2 * c) + a by rw [hpow]; ring,
          Nat.mul_add_div (by positivity), Nat.div_eq_of_lt ha, add_zero]
      simp only [QMC.digit_def, hdiv_lhs, hdiv_rhs, ite_true]; omega
    · let q := r - (k + 1)
      have hpow_r : 2 ^ r = 2 ^ (k + 1) * 2 ^ q := by
        rw [← pow_add, show k + 1 + q = r by omega]
      have hc_div : c = 2 ^ q * (c / 2 ^ q) + c % 2 ^ q := (Nat.div_add_mod c (2 ^ q)).symm
      have hrem_lt : c % 2 ^ q * 2 ^ (k + 1) + (a + 2 ^ k) < 2 ^ r := by
        have hcq : c % 2 ^ q + 1 ≤ 2 ^ q := Nat.mod_lt c (by positivity)
        have ha2 : a + 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ']; omega
        rw [hpow_r]; nlinarith
      have hmul_split : c * 2 ^ (k + 1) = 2 ^ r * (c / 2 ^ q) + c % 2 ^ q * 2 ^ (k + 1) := by
        calc c * 2 ^ (k + 1) = (2 ^ q * (c / 2 ^ q) + c % 2 ^ q) * 2 ^ (k + 1) := by rw [← hc_div]
          _ = (2 ^ (k + 1) * 2 ^ q) * (c / 2 ^ q) + c % 2 ^ q * 2 ^ (k + 1) := by ring
          _ = 2 ^ r * (c / 2 ^ q) + c % 2 ^ q * 2 ^ (k + 1) := by rw [hpow_r]
      have hdiv_lhs : (c * 2 ^ (k + 1) + a + 2 ^ k) / 2 ^ r = c / 2 ^ q := by
        rw [show c * 2 ^ (k + 1) + a + 2 ^ k =
            2 ^ r * (c / 2 ^ q) + (c % 2 ^ q * 2 ^ (k + 1) + (a + 2 ^ k)) by linarith,
          Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem_lt, add_zero]
      have hdiv_rhs : (c * 2 ^ (k + 1) + a) / 2 ^ r = c / 2 ^ q := by
        have hrem_lt' : c % 2 ^ q * 2 ^ (k + 1) + a < 2 ^ r :=
          lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right a (2 ^ k)) _) hrem_lt
        rw [show c * 2 ^ (k + 1) + a =
            2 ^ r * (c / 2 ^ q) + (c % 2 ^ q * 2 ^ (k + 1) + a) by linarith,
          Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem_lt', add_zero]
      simp [QMC.digit_def, hdiv_lhs, hdiv_rhs, hreq]

/-- Recursive $2 \times 2$ block-Toeplitz structure of the Gram matrix of a digitally shifted
digital net paired with a digitally-shift-invariant kernel: in the $2^{m+1} \times 2^{m+1}$ Gram
matrix, the bottom-right $2^m \times 2^m$ block equals the top-left $2^m \times 2^m$ block (which
coincides with the $2^m \times 2^m$ level-$m$ Gram matrix), and the bottom-left block equals the
top-right block. -/
theorem gramMatrix_digitallyShiftedNet_blockToeplitz {d m : ℕ} {C : Fin d → ℕ → ℕ → ZMod 2}
    (hC : IsFinColSupported C) (K_tilde : (Fin d → ℝ) → ℝ)
    {Δ : Fin d → ℝ} (hΔ : Δ ∈ MeasureTheory.unitCube d) (a b : Fin (2 ^ m)) :
    let G := gramMatrix (fun t x ↦ K_tilde (binaryDigitXorVec t x))
      (fun k : Fin (2 ^ (m + 1)) ↦ binaryDigitXorVec (digitalNetPrefix C (m + 1) k) Δ)
    let lo : Fin (2 ^ m) → Fin (2 ^ (m + 1)) :=
      fun u ↦ ⟨u.val, lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ m))⟩
    let hi : Fin (2 ^ m) → Fin (2 ^ (m + 1)) :=
      fun u ↦ ⟨u.val + 2 ^ m, by have := u.isLt; rw [pow_succ']; omega⟩
    G (hi a) (hi b) = G (lo a) (lo b) ∧
      G (hi a) (lo b) = G (lo a) (hi b) ∧
      G (lo a) (lo b) = gramMatrix (fun t x ↦ K_tilde (binaryDigitXorVec t x))
        (fun k : Fin (2 ^ m) ↦ binaryDigitXorVec (digitalNetPrefix C m k) Δ) a b := by
  dsimp only
  have ha : a.val + 2 ^ m = a.val ^^^ 2 ^ m := by
    simpa using add_two_pow_eq_xor_of_mul_two_pow_add (c := 0) a.isLt
  have hb : b.val + 2 ^ m = b.val ^^^ 2 ^ m := by
    simpa using add_two_pow_eq_xor_of_mul_two_pow_add (c := 0) b.isLt
  refine ⟨?_, ?_, ?_⟩
  · rw [gramMatrix_digitallyShiftedNet_eq_xor hC K_tilde hΔ,
      gramMatrix_digitallyShiftedNet_eq_xor hC K_tilde hΔ]
    dsimp only; rw [ha, hb]; congr 2
    rw [Nat.xor_assoc, Nat.xor_comm (2 ^ m), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · rw [gramMatrix_digitallyShiftedNet_eq_xor hC K_tilde hΔ,
      gramMatrix_digitallyShiftedNet_eq_xor hC K_tilde hΔ]
    dsimp only; rw [ha, hb]; congr 2
    rw [Nat.xor_assoc, Nat.xor_comm (2 ^ m) b.val]
  · rw [gramMatrix_digitallyShiftedNet_eq_xor hC K_tilde hΔ,
      gramMatrix_digitallyShiftedNet_eq_xor hC K_tilde hΔ]

/-- Multi-scale recursive block-Toeplitz structure: at every dyadic scale $k$ and every
$2^{k+1}$-aligned block $(c, r)$ inside $\mathrm{Fin}(2^m)$, the diagonal $2^k \times 2^k$
sub-blocks coincide and the off-diagonal $2^k \times 2^k$ sub-blocks coincide. -/
theorem gramMatrix_digitallyShiftedNet_recursive_blockToeplitz {d m k c r : ℕ}
    {C : Fin d → ℕ → ℕ → ZMod 2} (hC : IsFinColSupported C) (K_tilde : (Fin d → ℝ) → ℝ)
    {Δ : Fin d → ℝ} (hΔ : Δ ∈ MeasureTheory.unitCube d)
    (hc : c * 2 ^ (k + 1) + 2 ^ (k + 1) ≤ 2 ^ m)
    (hr : r * 2 ^ (k + 1) + 2 ^ (k + 1) ≤ 2 ^ m) (a b : Fin (2 ^ k)) :
    let G := gramMatrix (fun t x ↦ K_tilde (binaryDigitXorVec t x))
      (fun idx : Fin (2 ^ m) ↦ binaryDigitXorVec (digitalNetPrefix C m idx) Δ)
    let i₀ : Fin (2 ^ m) := ⟨c * 2 ^ (k + 1) + a.val, by
      have ha : a.val < 2 ^ (k + 1) := by have := a.isLt; rw [pow_succ']; omega
      omega⟩
    let i₁ : Fin (2 ^ m) := ⟨c * 2 ^ (k + 1) + a.val + 2 ^ k, by
      have ha : a.val + 2 ^ k < 2 ^ (k + 1) := by have := a.isLt; rw [pow_succ']; omega
      omega⟩
    let j₀ : Fin (2 ^ m) := ⟨r * 2 ^ (k + 1) + b.val, by
      have hb : b.val < 2 ^ (k + 1) := by have := b.isLt; rw [pow_succ']; omega
      omega⟩
    let j₁ : Fin (2 ^ m) := ⟨r * 2 ^ (k + 1) + b.val + 2 ^ k, by
      have hb : b.val + 2 ^ k < 2 ^ (k + 1) := by have := b.isLt; rw [pow_succ']; omega
      omega⟩
    G i₁ j₁ = G i₀ j₀ ∧ G i₁ j₀ = G i₀ j₁ := by
  dsimp only
  have ha := add_two_pow_eq_xor_of_mul_two_pow_add (c := c) a.isLt
  have hb := add_two_pow_eq_xor_of_mul_two_pow_add (c := r) b.isLt
  refine ⟨?_, ?_⟩
  · rw [gramMatrix_digitallyShiftedNet_eq_xor hC K_tilde hΔ,
      gramMatrix_digitallyShiftedNet_eq_xor hC K_tilde hΔ]
    dsimp only; rw [ha, hb]; congr 2
    rw [Nat.xor_assoc, Nat.xor_comm (2 ^ k), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · rw [gramMatrix_digitallyShiftedNet_eq_xor hC K_tilde hΔ,
      gramMatrix_digitallyShiftedNet_eq_xor hC K_tilde hΔ]
    dsimp only; rw [ha, hb]; congr 2
    rw [Nat.xor_assoc, Nat.xor_comm (2 ^ k)]

/-! ### 3. Variable Transformations and Importance Sampling (Section 7.1) -/

/-- Transformed unit-cube integrand
$f(\boldsymbol{x}) = g(\boldsymbol{\Psi}(\boldsymbol{x})) \cdot
\lambda(\boldsymbol{\Psi}(\boldsymbol{x})) / \nu(\boldsymbol{\Psi}(\boldsymbol{x}))$ under a
variable transformation $\boldsymbol{\Psi}$ with proposal density $\nu$. -/
noncomputable def transformedIntegrand {d : ℕ} (g lam ν : (Fin d → ℝ) → ℝ)
    (Ψ : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  g (Ψ x) * (lam (Ψ x) / ν (Ψ x))

theorem transformedIntegrand_def {d : ℕ} (g lam ν : (Fin d → ℝ) → ℝ)
    (Ψ : (Fin d → ℝ) → (Fin d → ℝ)) :
    transformedIntegrand g lam ν Ψ = fun x ↦ g (Ψ x) * (lam (Ψ x) / ν (Ψ x)) := by rfl

@[simp, grind =] theorem transformedIntegrand_apply {d : ℕ} (g lam ν : (Fin d → ℝ) → ℝ)
    (Ψ : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    transformedIntegrand g lam ν Ψ x = g (Ψ x) * (lam (Ψ x) / ν (Ψ x)) := by rfl

private lemma abs_det_smul_eq_transformedIntegrand {d : ℕ}
    {Ψ : (Fin d → ℝ) → (Fin d → ℝ)} {Ψ' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {ν g lam : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hdet : |(Ψ' x).det| ≠ 0) (hν : ν (Ψ x) = |(Ψ' x).det|⁻¹) :
    |(Ψ' x).det| • (g (Ψ x) * lam (Ψ x)) = transformedIntegrand g lam ν Ψ x := by
  have hν_ne : ν (Ψ x) ≠ 0 := by rw [hν]; exact inv_ne_zero hdet
  rw [smul_eq_mul, transformedIntegrand_apply, mul_div_assoc', eq_div_iff hν_ne, hν]
  calc |(Ψ' x).det| * (g (Ψ x) * lam (Ψ x)) * |(Ψ' x).det|⁻¹
      = (|(Ψ' x).det| * |(Ψ' x).det|⁻¹) * (g (Ψ x) * lam (Ψ x)) := by ring
    _ = g (Ψ x) * lam (Ψ x) := by rw [mul_inv_cancel₀ hdet, one_mul]

/-- Pushforward density formula: if $\boldsymbol{\Psi}$ is injective and differentiable on
$[0, 1]^d$ with nonzero Jacobian determinant and
$\nu(\boldsymbol{\Psi}(\boldsymbol{x})) = |\det J_{\boldsymbol{\Psi}}(\boldsymbol{x})|^{-1}$,
then $\boldsymbol{\Psi}_*\mathcal{U}[0, 1]^d$ has Lebesgue density $\nu$ on
$\boldsymbol{\Psi}([0, 1]^d)$. -/
theorem map_uniformCubeMeasure_eq_withDensity {d : ℕ}
    {Ψ : (Fin d → ℝ) → (Fin d → ℝ)}
    {Ψ' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {ν : (Fin d → ℝ) → ℝ}
    (hΨ' : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, HasFDerivWithinAt Ψ (Ψ' x) (Set.Icc 0 1) x)
    (hΨ_inj : Set.InjOn Ψ (Set.Icc (0 : Fin d → ℝ) 1))
    (hdet : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, |(Ψ' x).det| ≠ 0)
    (hν : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ν (Ψ x) = |(Ψ' x).det|⁻¹) :
    Measure.map Ψ (uniformCubeMeasure d) =
      (volume.restrict (Ψ '' Set.Icc (0 : Fin d → ℝ) 1)).withDensity
        fun t ↦ ENNReal.ofReal (ν t) := by
  classical
  have hΨ_cont : ContinuousOn Ψ (Set.Icc (0 : Fin d → ℝ) 1) :=
    fun x hx ↦ (hΨ' x hx).continuousWithinAt
  let s : Set (Fin d → ℝ) := Set.Icc (0 : Fin d → ℝ) 1
  let u : (Fin d → ℝ) → (Fin d → ℝ) := s.piecewise Ψ 0
  have hu_meas : Measurable u :=
    hΨ_cont.measurable_piecewise continuous_zero.continuousOn measurableSet_Icc
  have hu_ae : Ψ =ᵐ[uniformCubeMeasure d] u := by
    rw [uniformCubeMeasure_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact (Set.piecewise_eq_of_mem s Ψ 0 hx).symm
  rw [Measure.map_congr hu_ae]
  ext A hA
  rw [Measure.map_apply hu_meas hA, withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_Icc hΨ' hΨ_inj,
    uniformCubeMeasure_eq_restrict_Icc]
  have hcongr : ∀ x ∈ s,
      ENNReal.ofReal |(Ψ' x).det| * A.indicator (fun t ↦ ENNReal.ofReal (ν t)) (Ψ x) =
        (u ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    intro x hx
    have hux : u x = Ψ x := Set.piecewise_eq_of_mem s Ψ 0 hx
    by_cases hxA : Ψ x ∈ A
    · rw [Set.indicator_of_mem hxA,
        Set.indicator_of_mem (show x ∈ u ⁻¹' A by simp [hux, hxA]), hν x hx,
        ← ENNReal.ofReal_mul (abs_nonneg _), mul_inv_cancel₀ (hdet x hx), ENNReal.ofReal_one]
    · rw [Set.indicator_of_notMem hxA,
        Set.indicator_of_notMem (show x ∉ u ⁻¹' A by simp [hux, hxA]), mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Icc hcongr, lintegral_indicator (hu_meas hA),
    setLIntegral_one]

/-- Change-of-variables / importance sampling identity:
$\int_{\boldsymbol{\Psi}([0,1]^d)} g(\boldsymbol{t})\,\lambda(\boldsymbol{t})\,\mathrm{d}
\boldsymbol{t} = \int g(\boldsymbol{\Psi}(\boldsymbol{x}))\,
\frac{\lambda(\boldsymbol{\Psi}(\boldsymbol{x}))}{\nu(\boldsymbol{\Psi}(\boldsymbol{x}))}\,
\mathrm{d}\mathcal{U}[0,1]^d(\boldsymbol{x})$. -/
theorem integral_variableTransformation_eq {d : ℕ}
    {Ψ : (Fin d → ℝ) → (Fin d → ℝ)}
    {Ψ' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {ν : (Fin d → ℝ) → ℝ}
    (hΨ' : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, HasFDerivWithinAt Ψ (Ψ' x) (Set.Icc 0 1) x)
    (hΨ_inj : Set.InjOn Ψ (Set.Icc (0 : Fin d → ℝ) 1))
    (hdet : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, |(Ψ' x).det| ≠ 0)
    (hν : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ν (Ψ x) = |(Ψ' x).det|⁻¹)
    (g lam : (Fin d → ℝ) → ℝ) :
    ∫ t in Ψ '' Set.Icc (0 : Fin d → ℝ) 1, g t * lam t =
      ∫ x, transformedIntegrand g lam ν Ψ x ∂uniformCubeMeasure d := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_Icc hΨ' hΨ_inj,
    uniformCubeMeasure_eq_restrict_Icc]
  exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦
    abs_det_smul_eq_transformedIntegrand (hdet x hx) (hν x hx)

/-- Integrability equivalence for the change-of-variables importance sampling identity. -/
theorem integrableOn_variableTransformation_iff {d : ℕ}
    {Ψ : (Fin d → ℝ) → (Fin d → ℝ)}
    {Ψ' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {ν : (Fin d → ℝ) → ℝ}
    (hΨ' : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, HasFDerivWithinAt Ψ (Ψ' x) (Set.Icc 0 1) x)
    (hΨ_inj : Set.InjOn Ψ (Set.Icc (0 : Fin d → ℝ) 1))
    (hdet : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, |(Ψ' x).det| ≠ 0)
    (hν : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ν (Ψ x) = |(Ψ' x).det|⁻¹)
    (g lam : (Fin d → ℝ) → ℝ) :
    IntegrableOn (fun t ↦ g t * lam t) (Ψ '' Set.Icc (0 : Fin d → ℝ) 1) volume ↔
      Integrable (transformedIntegrand g lam ν Ψ) (uniformCubeMeasure d) := by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_Icc hΨ' hΨ_inj,
    uniformCubeMeasure_eq_restrict_Icc, IntegrableOn]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact abs_det_smul_eq_transformedIntegrand (hdet x hx) (hν x hx)

/-- Optimal importance sampling density $\nu \propto g \lambda$: if $\nu = c \cdot (g \lambda)$
with $c \neq 0$ and $(g \lambda) \circ \boldsymbol{\Psi}$ is nowhere zero, then
`transformedIntegrand g lam ν Ψ` is constantly equal to $c^{-1}$. -/
theorem transformedIntegrand_eq_const_of_prop {d : ℕ}
    {g lam ν : (Fin d → ℝ) → ℝ} {Ψ : (Fin d → ℝ) → (Fin d → ℝ)} {c : ℝ}
    (hc : c ≠ 0) (hν : ∀ t, ν t = c * (g t * lam t)) (hgl : ∀ x, g (Ψ x) * lam (Ψ x) ≠ 0) :
    transformedIntegrand g lam ν Ψ = fun _ ↦ c⁻¹ := by
  ext x; rw [transformedIntegrand_apply, hν (Ψ x)]
  have hne := hgl x; field_simp [hc, hne]; exact div_self hne

/-- Zero-variance optimality of proportional importance sampling $\nu \propto g \lambda$. -/
theorem variance_transformedIntegrand_eq_zero_of_prop {d : ℕ}
    {g lam ν : (Fin d → ℝ) → ℝ} {Ψ : (Fin d → ℝ) → (Fin d → ℝ)} {c : ℝ}
    (hc : c ≠ 0) (hν : ∀ t, ν t = c * (g t * lam t)) (hgl : ∀ x, g (Ψ x) * lam (Ψ x) ≠ 0) :
    variance (transformedIntegrand g lam ν Ψ) (uniformCubeMeasure d) = 0 := by
  rw [transformedIntegrand_eq_const_of_prop hc hν hgl, variance_eq_integral aemeasurable_const]
  simp

/-- Simplification when $\nu = \lambda$: `transformedIntegrand g lam lam Ψ x = g (Ψ x)` wherever
$\lambda(\boldsymbol{\Psi}(x)) \neq 0$. -/
theorem transformedIntegrand_eq_comp_of_eq {d : ℕ}
    {g lam : (Fin d → ℝ) → ℝ} {Ψ : (Fin d → ℝ) → (Fin d → ℝ)} {x : Fin d → ℝ}
    (hlam : lam (Ψ x) ≠ 0) : transformedIntegrand g lam lam Ψ x = g (Ψ x) := by
  rw [transformedIntegrand_apply, div_self hlam, mul_one]

/-- Measure-theoretic change-of-variables simplification: if
$\boldsymbol{\Psi}_*\mathcal{U}[0, 1]^d = \mu_{\boldsymbol{T}}$, then
$\int g(\boldsymbol{t})\,\mathrm{d}\mu_{\boldsymbol{T}}(\boldsymbol{t}) =
\int g(\boldsymbol{\Psi}(\boldsymbol{x}))\,\mathrm{d}\mathcal{U}[0, 1]^d(\boldsymbol{x})$. -/
theorem integral_eq_integral_comp_of_measurePreserving {d : ℕ}
    {μ_T : Measure (Fin d → ℝ)} {Ψ : (Fin d → ℝ) → (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
    (hΨ : MeasurePreserving Ψ (uniformCubeMeasure d) μ_T) (hg : AEStronglyMeasurable g μ_T) :
    ∫ t, g t ∂μ_T = ∫ x, g (Ψ x) ∂uniformCubeMeasure d := by
  have haesm : AEStronglyMeasurable g (Measure.map Ψ (uniformCubeMeasure d)) :=
    hΨ.map_eq.symm ▸ hg
  rw [← hΨ.map_eq, integral_map hΨ.measurable.aemeasurable haesm]

/-! ### 4. Distribution Function Integral Representation -/

/-- The sublevel-set indicator $\mathbf{1}_{(-\infty, y]}(f(\boldsymbol{x}))$ representing the
event $f(\boldsymbol{x}) \le y$ on $\mathbb{R}^d$. -/
noncomputable def sublevelIndicator {d : ℕ} (f : (Fin d → ℝ) → ℝ) (y : ℝ) : (Fin d → ℝ) → ℝ :=
  fun x ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) (f x)

theorem sublevelIndicator_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (y : ℝ) :
    sublevelIndicator f y = fun x ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) (f x) := by rfl

@[simp, grind =] theorem sublevelIndicator_apply {d : ℕ} (f : (Fin d → ℝ) → ℝ) (y : ℝ)
    (x : Fin d → ℝ) : sublevelIndicator f y x = (Set.Iic y).indicator (1 : ℝ → ℝ) (f x) := by rfl

private lemma setOf_le_eq_preimage_Iic {d : ℕ} (f : (Fin d → ℝ) → ℝ) (y : ℝ) :
    {x : Fin d → ℝ | f x ≤ y} = f ⁻¹' Set.Iic y := by ext x; simp

/-- Equivalent set-indicator representation of `sublevelIndicator f y`. -/
theorem sublevelIndicator_eq_indicator {d : ℕ} (f : (Fin d → ℝ) → ℝ) (y : ℝ) :
    sublevelIndicator f y = {x | f x ≤ y}.indicator (1 : (Fin d → ℝ) → ℝ) := by
  ext x
  by_cases hx : f x ≤ y
  · rw [sublevelIndicator_apply, Set.indicator_of_mem (show f x ∈ Set.Iic y from hx),
      Set.indicator_of_mem (show x ∈ {x | f x ≤ y} from hx)]; rfl
  · rw [sublevelIndicator_apply, Set.indicator_of_notMem (show f x ∉ Set.Iic y from hx),
      Set.indicator_of_notMem (show x ∉ {x | f x ≤ y} from hx)]

/-- For measurable $f$, `sublevelIndicator f y` belongs to $L^2(\mathcal{U}[0, 1]^d)$. -/
theorem memLp_sublevelIndicator {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) (y : ℝ) :
    MemLp (sublevelIndicator f y) 2 (uniformCubeMeasure d) := by
  rw [sublevelIndicator_eq_indicator, setOf_le_eq_preimage_Iic]
  exact (memLp_const (1 : ℝ)).indicator (hf measurableSet_Iic).nullMeasurableSet

/-- For measurable $f$, `sublevelIndicator f y` is integrable under $\mathcal{U}[0, 1]^d$. -/
theorem integrable_sublevelIndicator {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) (y : ℝ) :
    Integrable (sublevelIndicator f y) (uniformCubeMeasure d) :=
  (memLp_sublevelIndicator hf y).integrable one_le_two

/-- Integral representation of sublevel probabilities:
$\mathbb{P}(f(\boldsymbol{X}) \le y) =
\int_{[0, 1]^d} \mathbf{1}_{(-\infty, y]}(f(\boldsymbol{x}))\,\mathrm{d}\boldsymbol{x}$. -/
theorem cdf_eq_integral_indicator_uniformCubeMeasure {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Measurable f) (y : ℝ) :
    (uniformCubeMeasure d).real {x | f x ≤ y} =
      ∫ x in Set.Icc (0 : Fin d → ℝ) 1, sublevelIndicator f y x := by
  rw [← uniformCubeMeasure_eq_restrict_Icc, sublevelIndicator_eq_indicator,
    setOf_le_eq_preimage_Iic, integral_indicator_one (hf measurableSet_Iic)]

/-- Pushforward CDF integral representation:
$F(y) = \mathrm{cdf}(f_*\mathcal{U}[0, 1]^d)(y) =
\int_{[0, 1]^d} \mathbf{1}_{(-\infty, y]}(f(\boldsymbol{x}))\,\mathrm{d}\boldsymbol{x}$. -/
theorem cdf_map_uniformCubeMeasure_eq_integral {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Measurable f) (y : ℝ) :
    ProbabilityTheory.cdf (Measure.map f (uniformCubeMeasure d)) y =
      ∫ x in Set.Icc (0 : Fin d → ℝ) 1, sublevelIndicator f y x := by
  have : IsProbabilityMeasure (Measure.map f (uniformCubeMeasure d)) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, Measure.map_apply hf measurableSet_Iic,
    ← measureReal_def, ← setOf_le_eq_preimage_Iic]
  exact cdf_eq_integral_indicator_uniformCubeMeasure hf y

/-- Expectation form of the pushforward CDF under $\mathcal{U}[0, 1]^d$. -/
theorem cdf_map_uniformCubeMeasure_eq_uniformCubeExpectation {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Measurable f) (y : ℝ) :
    ProbabilityTheory.cdf (Measure.map f (uniformCubeMeasure d)) y =
      ∫ x, sublevelIndicator f y x ∂uniformCubeMeasure d := by
  rw [cdf_map_uniformCubeMeasure_eq_integral hf y, uniformCubeMeasure_eq_restrict_Icc]

/-- Unbiasedness of the $n$-node i.i.d. empirical CDF cubature estimator for
$F(y) = \mathbb{P}(f(\boldsymbol{X}) \le y)$ when $n \ge 1$. -/
theorem integral_cubatureMean_sublevelIndicator {d n : ℕ} (hn : 1 ≤ n)
    {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) (y : ℝ) :
    ∫ ω, cubatureMean n (sublevelIndicator f y) ω ∂uniformCubeSeqMeasure d =
      ProbabilityTheory.cdf (Measure.map f (uniformCubeMeasure d)) y := by
  rw [cdf_map_uniformCubeMeasure_eq_uniformCubeExpectation hf y]
  exact integral_cubatureMean_uniformCubeSeqMeasure hn (integrable_sublevelIndicator hf y)

/-- Density-derivative identity $\varrho(y) = F'(y)$: when the pushforward law of
$Y = f(\boldsymbol{X})$ has nonnegative Lebesgue density $\varrho$ continuous at $y$, the
derivative of the integral representation of $F$ at $y$ equals $\varrho(y)$. -/
theorem hasDerivAt_cdf_integral_of_density {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Measurable f) {ϱ : ℝ → ℝ}
    (hlaw : Measure.map f (uniformCubeMeasure d) =
      volume.withDensity fun t ↦ ENNReal.ofReal (ϱ t))
    (hϱm : AEMeasurable ϱ volume) (hϱnn : 0 ≤ᵐ[volume] ϱ) {y : ℝ} (hϱc : ContinuousAt ϱ y) :
    HasDerivAt (fun t ↦ ∫ x in Set.Icc (0 : Fin d → ℝ) 1, sublevelIndicator f t x) (ϱ y) y := by
  have : IsProbabilityMeasure (Measure.map f (uniformCubeMeasure d)) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have heq : (fun t ↦ ∫ x in Set.Icc (0 : Fin d → ℝ) 1, sublevelIndicator f t x) =
      ProbabilityTheory.cdf (Measure.map f (uniformCubeMeasure d)) :=
    funext fun t ↦ (cdf_map_uniformCubeMeasure_eq_integral hf t).symm
  rw [heq]
  exact TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hlaw hϱm hϱnn hϱc

end Papers.arxiv_2502_03644
