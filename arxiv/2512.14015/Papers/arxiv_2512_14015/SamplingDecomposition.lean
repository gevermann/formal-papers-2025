module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Limin Xu, Zhen Huang, Zhennan Zhou, "Frozen
   Gaussian sampling algorithms for simulating Markovian open quantum systems in the
   semiclassical regime", arXiv:2512.14015 (v1), https://arxiv.org/abs/2512.14015v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2512_14015.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Bounds
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Initial Gaussian Decomposition, Monte Carlo Variance, and Single-Packet Observables

This module formalizes the probabilistic and analytic foundation of the Frozen Gaussian Sampling
(FGS) algorithm from Section 4 of Xu, Huang, and Zhou (`arXiv:2512.14015v1`), developed under
standard Lean axioms.

## Main results

* `Papers.arxiv_2512_14015.initialWignerPDF_eq_integral_convolution` and
  `initialWignerPDF_eq_expectation`: exact convolution decomposition of the initial Gaussian
  Wigner density into `ε`-scaled wavepackets weighted by `N(z₀, (1 - ε) S₀)`.
* `Papers.arxiv_2512_14015.integral_mul_samplingPDF_eq` and `fgs_observable_expectation_eq`:
  expectation representation of FGS observables via Fubini exchange.
* `Papers.arxiv_2512_14015.monteCarloRMSE_eq_sqrt_variance_div`, `variance_le_integral_sq_sub`,
  and `monteCarloRMSE_le_of_sq_sub_bound`: Monte Carlo RMSE identity and minimum second-moment
  variance bound.
* `Papers.arxiv_2512_14015.integral_norm_sq_sub_samplingMeasure`,
  `integral_norm_pow_four_sub_samplingMeasure_le`, and `MemLp` bounds for `samplingMeasure`.
* `Papers.arxiv_2512_14015.packetObservable_affine`, `packetObservable_coord`,
  `packetObservable_quadratic`, `opNorm_toEuclideanCLM_sqrt_sub_le`, and
  `abs_packetObservable_sub_le_of_lipschitz`: exact single-packet observable formulas for affine
  and quadratic observables, spectral Lipschitz continuity of `CFC.sqrt`, and the Lipschitz
  coupling bound.
-/

public section

namespace Papers.arxiv_2512_14015

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder NNReal ENNReal

/-! ### Initial Gaussian convolution decomposition -/

private theorem integral_multivariateGaussianPDFReal_eq_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m : EuclideanSpace ℝ ι) {T : Matrix ι ι ℝ} (hT : T.PosDef) :
    ∫ x, TauCeti.Probability.multivariateGaussianPDFReal m T x = 1 := by
  have h1 : ∫ x, (1 : ℝ) ∂(multivariateGaussian m T) = 1 := by simp
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hT m] at h1
  simp_rw [TauCeti.Probability.multivariateGaussianPDF_def] at h1
  rw [TauCeti.Probability.integral_withDensity_ofReal
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal m T).aemeasurable
    (Filter.Eventually.of_forall
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m T))] at h1
  simpa [smul_eq_mul] using h1

private theorem quadForm_complete_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (z₀ y z : EuclideanSpace ℝ ι) :
    ε⁻¹ * inner ℝ (y - z) (S₀⁻¹.toEuclideanLin (y - z)) +
        (1 - ε)⁻¹ * inner ℝ (z - z₀) (S₀⁻¹.toEuclideanLin (z - z₀)) =
      inner ℝ (y - z₀) (S₀⁻¹.toEuclideanLin (y - z₀)) +
        (ε * (1 - ε))⁻¹ *
          inner ℝ (z - ((1 - ε) • y + ε • z₀))
            (S₀⁻¹.toEuclideanLin (z - ((1 - ε) • y + ε • z₀))) := by
  set m : EuclideanSpace ℝ ι := (1 - ε) • y + ε • z₀
  set u : EuclideanSpace ℝ ι := y - z₀
  set w : EuclideanSpace ℝ ι := z - m
  have hyz : y - z = ε • u - w := by simp only [u, w, m]; ext i; simp; ring
  have hzz₀ : z - z₀ = (1 - ε) • u + w := by simp only [u, w, m]; ext i; simp; ring
  have hsym : inner ℝ w (S₀⁻¹.toEuclideanLin u) = inner ℝ u (S₀⁻¹.toEuclideanLin w) := by
    rw [real_inner_comm]
    change inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) S₀⁻¹ u) w =
      inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) S₀⁻¹ w)
    rw [← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
      hS₀.inv.isHermitian.eq]
  rw [hyz, hzz₀]
  simp only [map_sub, map_add, map_smul, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hsym]
  have hε_ne : ε ≠ 0 := hε₀.ne'
  have h1ε_ne : 1 - ε ≠ 0 := sub_ne_zero.mpr hε₁.ne'
  field_simp [hε_ne, h1ε_ne]; ring

private theorem mul_epsilonScaledKernel_samplingPDF_eq {n : ℕ} {ε : ℝ}
    {z₀ y z : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hS₀ : S₀.PosDef) :
    epsilonScaledKernel ε S₀ z y * samplingPDF ε z₀ S₀ z =
      initialWignerPDF z₀ S₀ y *
        TauCeti.Probability.multivariateGaussianPDFReal
          ((1 - ε) • y + ε • z₀) ((ε * (1 - ε)) • S₀) z := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have hprod : 0 < ε * (1 - ε) := mul_pos hε₀ h1ε
  have hdet_pos : 0 < S₀.det := hS₀.det_pos
  have hdet_smul : ∀ {c : ℝ}, 0 < c →
      ((c • S₀).det) ^ (-(1 : ℝ) / 2) =
        c ^ (-(Fintype.card (Fin n ⊕ Fin n) : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2) := fun {c} hc ↦ by
    rw [Matrix.det_smul, Real.mul_rpow (pow_nonneg hc.le _) hdet_pos.le,
      ← Real.rpow_natCast c, ← Real.rpow_mul hc.le]
    congr 2; ring
  have hinv_smul : ∀ {c : ℝ}, 0 < c → (c • S₀)⁻¹ = c⁻¹ • S₀⁻¹ := fun {c} hc ↦ by
    have : Invertible c := invertibleOfNonzero hc.ne'
    rw [Matrix.inv_smul S₀ c hdet_pos.ne'.isUnit, invOf_eq_inv]
  simp only [epsilonScaledKernel_apply, samplingPDF_apply, initialWignerPDF_apply,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  rw [hdet_smul hε₀, hdet_smul h1ε, hdet_smul hprod,
    hinv_smul hε₀, hinv_smul h1ε, hinv_smul hprod]
  have hpow : (ε * (1 - ε)) ^ (-(Fintype.card (Fin n ⊕ Fin n) : ℝ) / 2) =
      ε ^ (-(Fintype.card (Fin n ⊕ Fin n) : ℝ) / 2) *
        (1 - ε) ^ (-(Fintype.card (Fin n ⊕ Fin n) : ℝ) / 2) :=
    Real.mul_rpow hε₀.le h1ε.le
  have hquad := quadForm_complete_square hS₀ hε₀ hε₁ z₀ y z
  have hexp :
      Real.exp (-inner ℝ (y - z) ((ε⁻¹ • S₀⁻¹).toEuclideanLin (y - z)) / 2) *
          Real.exp (-inner ℝ (z - z₀) (((1 - ε)⁻¹ • S₀⁻¹).toEuclideanLin (z - z₀)) / 2) =
        Real.exp (-inner ℝ (y - z₀) (S₀⁻¹.toEuclideanLin (y - z₀)) / 2) *
          Real.exp (-inner ℝ (z - ((1 - ε) • y + ε • z₀))
            (((ε * (1 - ε))⁻¹ • S₀⁻¹).toEuclideanLin (z - ((1 - ε) • y + ε • z₀))) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    simp only [map_smul, LinearMap.smul_apply, inner_smul_right]; linarith
  rw [hpow]
  calc _ = ((2 * Real.pi) ^ (-(Fintype.card (Fin n ⊕ Fin n) : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2)) *
        ((2 * Real.pi) ^ (-(Fintype.card (Fin n ⊕ Fin n) : ℝ) / 2) *
          (ε ^ (-(Fintype.card (Fin n ⊕ Fin n) : ℝ) / 2) *
            (1 - ε) ^ (-(Fintype.card (Fin n ⊕ Fin n) : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2))) *
        (Real.exp (-inner ℝ (y - z) ((ε⁻¹ • S₀⁻¹).toEuclideanLin (y - z)) / 2) *
          Real.exp (-inner ℝ (z - z₀) (((1 - ε)⁻¹ • S₀⁻¹).toEuclideanLin (z - z₀)) / 2)) := by ring
    _ = _ := by rw [hexp]; ring

/-- Lebesgue integral against `samplingPDF` equals expectation under `samplingMeasure`. -/
theorem integral_mul_samplingPDF_eq {n : ℕ} {ε : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hε₁ : ε < 1) (hS₀ : S₀.PosDef) :
    ∫ z, f z * samplingPDF ε z₀ S₀ z = ∫ z, f z ∂(samplingMeasure ε z₀ S₀) := by
  rw [samplingMeasure_def,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (hS₀.smul (sub_pos.mpr hε₁)) z₀]
  simp_rw [TauCeti.Probability.multivariateGaussianPDF_def]
  rw [TauCeti.Probability.integral_withDensity_ofReal
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal z₀ ((1 - ε) • S₀)).aemeasurable
    (Filter.Eventually.of_forall
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg z₀ ((1 - ε) • S₀)))]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
    simp [samplingPDF_apply, smul_eq_mul, mul_comm])

/-- Exact Gaussian convolution decomposition of the initial Wigner density
(`eq: Gaussian initial value`, `eq:epsilon_scaled_kernel`, `eq:initial_Gaussian_distribution`). -/
theorem initialWignerPDF_eq_integral_convolution {n : ℕ} {ε : ℝ}
    {z₀ y : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hS₀ : S₀.PosDef) :
    initialWignerPDF z₀ S₀ y = ∫ z, epsilonScaledKernel ε S₀ z y * samplingPDF ε z₀ S₀ z := by
  have hcongr :
      (fun z ↦ epsilonScaledKernel ε S₀ z y * samplingPDF ε z₀ S₀ z) =
        fun z ↦ initialWignerPDF z₀ S₀ y *
          TauCeti.Probability.multivariateGaussianPDFReal
            ((1 - ε) • y + ε • z₀) ((ε * (1 - ε)) • S₀) z :=
    funext fun _ ↦ mul_epsilonScaledKernel_samplingPDF_eq hε₀ hε₁ hS₀
  rw [hcongr, MeasureTheory.integral_const_mul,
    integral_multivariateGaussianPDFReal_eq_one _ (hS₀.smul (mul_pos hε₀ (sub_pos.mpr hε₁))),
    mul_one]

/-- Expectation form of the initial Gaussian Wigner decomposition. -/
theorem initialWignerPDF_eq_expectation {n : ℕ} {ε : ℝ}
    {z₀ y : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hS₀ : S₀.PosDef) :
    initialWignerPDF z₀ S₀ y =
      ∫ z, epsilonScaledKernel ε S₀ z y ∂(samplingMeasure ε z₀ S₀) := by
  rw [← integral_mul_samplingPDF_eq hε₁ hS₀,
    initialWignerPDF_eq_integral_convolution hε₀ hε₁ hS₀]

/-! ### Expectation representation and Fubini swap (`eq:fgs_integral_expectation`) -/

/-- Fubini swap expressing the phase-space observable of a mixture of Gaussian wavepackets as the
expectation of single-packet observables (`eq:fgs_integral_expectation`). -/
theorem fgs_observable_expectation_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {ε : ℝ}
    {c : Ω → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {S : Ω → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {a : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hε : 0 < ε) (hS : ∀ ω, (S ω).PosDef)
    (hint : Integrable
      (fun p : Ω × EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
        a p.2 * TauCeti.Probability.multivariateGaussianPDFReal (c p.1) (ε • S p.1) p.2)
      (μ.prod volume)) :
    ∫ y, a y * (∫ ω, TauCeti.Probability.multivariateGaussianPDFReal (c ω) (ε • S ω) y ∂μ) =
      ∫ ω, packetObservable ε (c ω) (S ω) a ∂μ := by
  calc
    ∫ y, a y * (∫ ω, TauCeti.Probability.multivariateGaussianPDFReal (c ω) (ε • S ω) y ∂μ)
      = ∫ y, (∫ ω, a y * TauCeti.Probability.multivariateGaussianPDFReal (c ω) (ε • S ω) y ∂μ) :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦
            (MeasureTheory.integral_const_mul (a y) _).symm)
    _ = ∫ ω, (∫ y, a y * TauCeti.Probability.multivariateGaussianPDFReal (c ω) (ε • S ω) y) ∂μ :=
          (MeasureTheory.integral_integral_swap hint).symm
    _ = ∫ ω, packetObservable ε (c ω) (S ω) a ∂μ :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
            (packetObservable_eq_integral_pdf hε (hS ω)).symm)

/-! ### Monte Carlo RMSE identity and minimum second-moment bound -/

/-- Exact Monte Carlo RMSE formula `E_a = √(Var[f] / M)` (`eq:rmse_error_definition`). -/
theorem monteCarloRMSE_eq_sqrt_variance_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    monteCarloRMSE μ M f = Real.sqrt (variance f μ / M) := by
  set π : Measure (Fin M → Ω) := Measure.pi (fun _ : Fin M ↦ μ)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hmp : ∀ j : Fin M, MeasurePreserving (fun z : Fin M → Ω ↦ z j) π μ :=
    fun j ↦ MeasureTheory.measurePreserving_eval (fun _ : Fin M ↦ μ) j
  have hcomp_int : ∀ j : Fin M, Integrable (fun z : Fin M → Ω ↦ f (z j)) π :=
    fun j ↦ (hmp j).integrable_comp_of_integrable (hf.integrable one_le_two)
  have hterm : ∀ j : Fin M, ∫ z, f (z j) ∂π = ∫ w, f w ∂μ := fun j ↦ by
    have h := MeasureTheory.integral_map (hmp j).measurable.aemeasurable
      (by rw [(hmp j).map_eq]; exact hf.aestronglyMeasurable)
    rw [(hmp j).map_eq] at h
    exact h.symm
  have hmean : ∫ z, sampleMeanEstimator M f z ∂π = ∫ w, f w ∂μ := by
    simp only [sampleMeanEstimator_def]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hcomp_int j]
    simp_rw [hterm]
    simp [Finset.sum_const, nsmul_eq_mul, hM_ne]
  have hae : AEMeasurable (sampleMeanEstimator M f) π := by
    rw [sampleMeanEstimator_def]
    refine AEMeasurable.const_mul (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ ?_) _
    exact (hf.aestronglyMeasurable.comp_measurePreserving (hmp j)).aemeasurable
  have hvar :
      ∫ z, (∫ w, f w ∂μ - sampleMeanEstimator M f z) ^ 2 ∂π = variance f μ / M := by
    have hsym :
        ∫ z, (∫ w, f w ∂μ - sampleMeanEstimator M f z) ^ 2 ∂π =
          ∫ z, (sampleMeanEstimator M f z - ∫ z', sampleMeanEstimator M f z' ∂π) ^ 2 ∂π := by
      rw [hmean]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    rw [hsym, ← variance_eq_integral hae, sampleMeanEstimator_def, variance_const_mul]
    have hfun : (fun z : Fin M → Ω ↦ ∑ j : Fin M, f (z j)) =
        ∑ j : Fin M, fun z : Fin M → Ω ↦ f (z j) := by ext z; simp
    rw [hfun, variance_sum_pi (fun _ : Fin M ↦ hf)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hM_ne]
  rw [monteCarloRMSE_def, hvar]

/-- Minimum second-moment bound `Var[f] ≤ E[(f - c)²]` (`eq:var_bound_by_mean_traj`). -/
theorem variance_le_integral_sq_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (c : ℝ) :
    variance f μ ≤ ∫ z, (f z - c) ^ 2 ∂μ := by
  rw [← variance_sub_const hf c]
  exact variance_le_expectation_sq (hf.sub aestronglyMeasurable_const)

/-- Upper bound on Monte Carlo RMSE from a second-moment bound around any reference value `c`. -/
theorem monteCarloRMSE_le_of_sq_sub_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) {c B : ℝ}
    (hB : ∫ z, (f z - c) ^ 2 ∂μ ≤ B) :
    monteCarloRMSE μ M f ≤ Real.sqrt (B / M) := by
  rw [monteCarloRMSE_eq_sqrt_variance_div hM hf]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    ((variance_le_integral_sq_sub hf.aestronglyMeasurable c).trans hB) (Nat.cast_nonneg M))

/-! ### Gaussian second and fourth moment bounds and `MemLp` helpers -/

/-- Exact second moment `E[‖z - m‖²] = tr(S)` for a multivariate Gaussian `N(m, S)`. -/
theorem integral_norm_sq_sub_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∫ z, ‖z - m‖ ^ 2 ∂(multivariateGaussian m S) = S.trace := by
  have hnorm : ∀ z : EuclideanSpace ℝ ι, ‖z - m‖ ^ 2 = ∑ i : ι, (z i - m i) ^ 2 := fun z ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  have hint_coord : ∀ i : ι,
      Integrable (fun z : EuclideanSpace ℝ ι ↦ (z i - m i) ^ 2) (multivariateGaussian m S) := by
    intro i
    have hmem : MemLp (fun x : ℝ ↦ x - m i) 2 (gaussianReal (m i) (S i i).toNNReal) :=
      (memLp_id_gaussianReal 2).sub (memLp_const (m i))
    have hint' : Integrable (fun x : ℝ ↦ (x - m i) ^ 2) (gaussianReal (m i) (S i i).toNNReal) := by
      simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    exact (measurePreserving_eval_multivariateGaussian (μ := m) hS).integrable_comp_of_integrable
      hint'
  rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
  have hterm : ∀ i : ι, ∫ z, (z i - m i) ^ 2 ∂(multivariateGaussian m S) = S i i := by
    intro i
    have hmp := measurePreserving_eval_multivariateGaussian (μ := m) hS (i := i)
    have hmean : ∫ z, z i ∂(multivariateGaussian m S) = m i := by
      have h := MeasureTheory.integral_map (μ := multivariateGaussian m S)
        hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact aestronglyMeasurable_id)
      rw [hmp.map_eq] at h
      exact h.symm.trans (by simp [integral_id_gaussianReal])
    have hae : AEMeasurable (fun z : EuclideanSpace ℝ ι ↦ z i) (multivariateGaussian m S) :=
      (EuclideanSpace.proj i).continuous.measurable.aemeasurable
    rw [← hmean, ← variance_eq_integral hae, variance_eval_multivariateGaussian hS i]
  simp_rw [hterm]; rfl

/-- Fourth-moment bound `E[‖z - m‖⁴] ≤ 3 * |ι| * tr(S)²` for a multivariate Gaussian `N(m, S)`. -/
theorem integral_norm_pow_four_sub_multivariateGaussian_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∫ z, ‖z - m‖ ^ 4 ∂(multivariateGaussian m S) ≤
      3 * (Fintype.card ι : ℝ) * S.trace ^ 2 := by
  have hint4 : Integrable (fun z : EuclideanSpace ℝ ι ↦ ‖z - m‖ ^ 4) (multivariateGaussian m S) :=
    ((IsGaussian.memLp_id (multivariateGaussian m S) 4 (by norm_num)).sub
      (memLp_const m)).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  have hint_coord : ∀ i : ι,
      Integrable (fun z : EuclideanSpace ℝ ι ↦ (z i - m i) ^ 4) (multivariateGaussian m S) := by
    intro i
    have hmem : MemLp (fun x : ℝ ↦ x - m i) 4 (gaussianReal (m i) (S i i).toNNReal) :=
      (memLp_id_gaussianReal 4).sub (memLp_const (m i))
    have hint' : Integrable (fun x : ℝ ↦ (x - m i) ^ 4) (gaussianReal (m i) (S i i).toNNReal) := by
      simpa [Real.norm_eq_abs, abs_pow, Even.pow_abs (by decide : Even 4)] using
        hmem.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
    exact (measurePreserving_eval_multivariateGaussian (μ := m) hS).integrable_comp_of_integrable
      hint'
  have hpw : ∀ z : EuclideanSpace ℝ ι,
      ‖z - m‖ ^ 4 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (z i - m i) ^ 4 := fun z ↦ by
    have h2 : ‖z - m‖ ^ 2 = ∑ i : ι, (z i - m i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [show ‖z - m‖ ^ 4 = (∑ i : ι, (z i - m i) ^ 2) ^ 2 by rw [← h2]; ring]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
      (f := fun i ↦ (z i - m i) ^ 2)
    have hpow4 : ∀ i : ι, ((z i - m i) ^ 2) ^ 2 = (z i - m i) ^ 4 := fun i ↦ by ring
    simpa [Finset.card_univ, hpow4] using hcs
  have hle1 :
      ∫ z, ‖z - m‖ ^ 4 ∂(multivariateGaussian m S) ≤
        (Fintype.card ι : ℝ) * ∑ i : ι, ∫ z, (z i - m i) ^ 4 ∂(multivariateGaussian m S) := by
    have h := MeasureTheory.integral_mono hint4
      ((MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i).const_mul _) hpw
    rwa [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_coord i] at h
  have hterm : ∀ i : ι, ∫ z, (z i - m i) ^ 4 ∂(multivariateGaussian m S) = 3 * (S i i) ^ 2 := by
    intro i
    have hmp := measurePreserving_eval_multivariateGaussian (μ := m) hS (i := i)
    have hpush : ∫ z, (z i - m i) ^ 4 ∂(multivariateGaussian m S) =
        ∫ x, (x - m i) ^ 4 ∂(gaussianReal (m i) (S i i).toNNReal) := by
      have hcont : Continuous (fun x : ℝ ↦ (x - m i) ^ 4) :=
        (continuous_id.sub continuous_const).pow 4
      have h := MeasureTheory.integral_map (μ := multivariateGaussian m S)
        hmp.measurable.aemeasurable hcont.aestronglyMeasurable
      rw [hmp.map_eq] at h
      exact h.symm
    rw [hpush]
    have hcm := TauCeti.Probability.centralMoment_id_two_mul_gaussianReal (m i) (S i i).toNNReal 2
    have hcm_eq : centralMoment id (2 * 2) (gaussianReal (m i) (S i i).toNNReal) =
        ∫ x, (x - m i) ^ 4 ∂(gaussianReal (m i) (S i i).toNNReal) := by
      simp [centralMoment, integral_id_gaussianReal]
    rw [← hcm_eq, hcm, Real.coe_toNNReal (S i i) hS.diag_nonneg]
    norm_num [Nat.doubleFactorial]; ring
  simp_rw [hterm] at hle1
  have hsum_sq : ∑ i : ι, (S i i) ^ 2 ≤ S.trace ^ 2 := by
    change ∑ i : ι, (S i i) ^ 2 ≤ (∑ i : ι, S i i) ^ 2
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hS.diag_nonneg
  calc
    ∫ z, ‖z - m‖ ^ 4 ∂(multivariateGaussian m S)
      ≤ (Fintype.card ι : ℝ) * ∑ i : ι, 3 * (S i i) ^ 2 := hle1
    _ = 3 * (Fintype.card ι : ℝ) * ∑ i : ι, (S i i) ^ 2 := by rw [← Finset.mul_sum]; ring
    _ ≤ 3 * (Fintype.card ι : ℝ) * S.trace ^ 2 := by gcongr

/-- Exact second moment of the initial displacement under `samplingMeasure ε z₀ S₀`. -/
theorem integral_norm_sq_sub_samplingMeasure {n : ℕ} {ε : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hε₁ : ε ≤ 1) (hS₀ : S₀.PosSemidef) :
    ∫ z, ‖z - z₀‖ ^ 2 ∂(samplingMeasure ε z₀ S₀) = (1 - ε) * S₀.trace := by
  rw [samplingMeasure_def,
    integral_norm_sq_sub_multivariateGaussian z₀ (hS₀.smul (sub_nonneg.mpr hε₁)),
    Matrix.trace_smul, smul_eq_mul]

/-- Fourth-moment bound for the initial displacement under `samplingMeasure ε z₀ S₀`. -/
theorem integral_norm_pow_four_sub_samplingMeasure_le {n : ℕ} {ε : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hε₁ : ε ≤ 1) (hS₀ : S₀.PosSemidef) :
    ∫ z, ‖z - z₀‖ ^ 4 ∂(samplingMeasure ε z₀ S₀) ≤
      3 * (Fintype.card (Fin n ⊕ Fin n) : ℝ) * (1 - ε) ^ 2 * S₀.trace ^ 2 := by
  rw [samplingMeasure_def]
  have h := integral_norm_pow_four_sub_multivariateGaussian_le z₀ (hS₀.smul (sub_nonneg.mpr hε₁))
  simpa [Matrix.trace_smul, smul_eq_mul, mul_pow, mul_assoc] using h

/-- All finite `L^p` moments of the identity exist under `samplingMeasure`. -/
theorem memLp_id_samplingMeasure {n : ℕ} (ε : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp id p (samplingMeasure ε z₀ S₀) := by
  rw [samplingMeasure_def]
  exact IsGaussian.memLp_id (multivariateGaussian z₀ ((1 - ε) • S₀)) p hp

/-- Squared initial displacement is integrable under `samplingMeasure`. -/
theorem integrable_norm_sq_sub_samplingMeasure {n : ℕ} (ε : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Integrable (fun z ↦ ‖z - z₀‖ ^ 2) (samplingMeasure ε z₀ S₀) := by
  rw [samplingMeasure_def]
  exact ((IsGaussian.memLp_id _ 2 (by norm_num)).sub (memLp_const z₀)).integrable_norm_pow
    (by norm_num : (2 : ℕ) ≠ 0)

/-- Fourth power of initial displacement is integrable under `samplingMeasure`. -/
theorem integrable_norm_pow_four_sub_samplingMeasure {n : ℕ} (ε : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Integrable (fun z ↦ ‖z - z₀‖ ^ 4) (samplingMeasure ε z₀ S₀) := by
  rw [samplingMeasure_def]
  exact ((IsGaussian.memLp_id _ 4 (by norm_num)).sub (memLp_const z₀)).integrable_norm_pow
    (by norm_num : (4 : ℕ) ≠ 0)

/-- Any measurable function with at most quadratic growth in `‖z - z₀‖` belongs to `L²` under
`samplingMeasure`. -/
theorem memLp_two_of_quadratic_bound_samplingMeasure {n : ℕ} {ε : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hf : AEStronglyMeasurable f (samplingMeasure ε z₀ S₀))
    {C₀ C₁ C₂ : ℝ} (hbound : ∀ z, ‖f z‖ ≤ C₀ + C₁ * ‖z - z₀‖ + C₂ * ‖z - z₀‖ ^ 2) :
    MemLp f 2 (samplingMeasure ε z₀ S₀) := by
  rw [samplingMeasure_def] at hf ⊢
  set μ := multivariateGaussian z₀ ((1 - ε) • S₀)
  have hmem2 : MemLp (fun z ↦ ‖z - z₀‖) 2 μ :=
    ((IsGaussian.memLp_id μ 2 (by norm_num)).sub (memLp_const z₀)).norm
  have hmem4 : MemLp (fun z ↦ ‖z - z₀‖ ^ 2) 2 μ := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ ‖z - z₀‖ ^ 2) :=
      ((continuous_id.sub continuous_const).norm).pow 2
    rw [MeasureTheory.memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    have h4 : Integrable (fun z ↦ ‖z - z₀‖ ^ 4) μ := by
      simpa [samplingMeasure_def] using integrable_norm_pow_four_sub_samplingMeasure ε z₀ S₀
    simpa [← pow_mul] using h4
  have hdom : MemLp (fun z ↦ |C₀| + |C₁| * ‖z - z₀‖ + |C₂| * ‖z - z₀‖ ^ 2) 2 μ :=
    ((memLp_const |C₀|).add (hmem2.const_mul |C₁|)).add (hmem4.const_mul |C₂|)
  refine hdom.mono' hf (Filter.Eventually.of_forall fun z ↦ ?_)
  have h1 : C₀ ≤ |C₀| := le_abs_self C₀
  have h2 : C₁ * ‖z - z₀‖ ≤ |C₁| * ‖z - z₀‖ :=
    mul_le_mul_of_nonneg_right (le_abs_self C₁) (norm_nonneg _)
  have h3 : C₂ * ‖z - z₀‖ ^ 2 ≤ |C₂| * ‖z - z₀‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self C₂) (sq_nonneg _)
  linarith [hbound z]

/-- Any measurable function with at most linear growth in `‖z - z₀‖` belongs to `L²` under
`samplingMeasure`. -/
theorem memLp_two_of_linear_bound_samplingMeasure {n : ℕ} {ε : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hf : AEStronglyMeasurable f (samplingMeasure ε z₀ S₀))
    {C₀ C₁ : ℝ} (hbound : ∀ z, ‖f z‖ ≤ C₀ + C₁ * ‖z - z₀‖) :
    MemLp f 2 (samplingMeasure ε z₀ S₀) :=
  memLp_two_of_quadratic_bound_samplingMeasure hf (C₀ := C₀) (C₁ := C₁) (C₂ := 0) fun z ↦ by
    simpa using hbound z

/-- Any globally Lipschitz observable belongs to `L²` under `samplingMeasure`. -/
theorem memLp_two_of_lipschitz_samplingMeasure {n : ℕ} {ε : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hf : LipschitzWith L f) :
    MemLp f 2 (samplingMeasure ε z₀ S₀) := by
  refine memLp_two_of_linear_bound_samplingMeasure hf.continuous.aestronglyMeasurable
    (C₀ := ‖f z₀‖) (C₁ := (L : ℝ)) fun z ↦ ?_
  have hdist : ‖f z - f z₀‖ ≤ (L : ℝ) * ‖z - z₀‖ := by
    simpa [dist_eq_norm] using hf.dist_le_mul z z₀
  calc ‖f z‖ = ‖f z₀ + (f z - f z₀)‖ := by ring_nf
    _ ≤ ‖f z₀‖ + ‖f z - f z₀‖ := norm_add_le _ _
    _ ≤ ‖f z₀‖ + (L : ℝ) * ‖z - z₀‖ := by linarith

/-! ### Single-packet observable formulas and spectral square-root Lipschitz bound -/

/-- Exact single-packet expectation of an affine observable `y ↦ ⟪c, y⟫ + d`. -/
theorem packetObservable_affine {n : ℕ} (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (d : ℝ) :
    packetObservable ε z S (fun y ↦ inner ℝ c y + d) = inner ℝ c z + d := by
  rw [packetObservable_def, wavepacketMeasure_def]
  set μ := multivariateGaussian z (ε • S)
  let L : EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] ℝ := innerSL ℝ c
  have hL_int : Integrable (fun y ↦ inner ℝ c y) μ :=
    L.integrable_comp (IsGaussian.integrable_id (μ := μ))
  have hL : ∫ y, inner ℝ c y ∂μ = inner ℝ c (∫ y, y ∂μ) :=
    L.integral_comp_id_comm (IsGaussian.integrable_id (μ := μ))
  rw [MeasureTheory.integral_add hL_int (integrable_const d), MeasureTheory.integral_const,
    hL, integral_id_multivariateGaussian]
  simp

/-- Exact single-packet expectation of a phase-space coordinate observable `y ↦ y i`. -/
theorem packetObservable_coord {n : ℕ} (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (i : Fin n ⊕ Fin n) :
    packetObservable ε z S (fun y ↦ y i) = z i := by
  simpa [EuclideanSpace.inner_single_left] using
    packetObservable_affine ε z S (EuclideanSpace.single i 1) 0

private theorem integrable_quadForm_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsGaussian μ]
    (Q : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    Integrable (fun y ↦ inner ℝ (y - v) (Q.toEuclideanLin (y - v))) μ := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) Q
  have hcont : Continuous (fun y : EuclideanSpace ℝ ι ↦ inner ℝ (y - v) (T (y - v))) :=
    (continuous_id.sub continuous_const).inner
      (T.continuous.comp (continuous_id.sub continuous_const))
  have hmem : MemLp (fun y : EuclideanSpace ℝ ι ↦ y - v) 2 μ :=
    (IsGaussian.memLp_two_id (μ := μ)).sub (memLp_const v)
  refine Integrable.mono'
    ((hmem.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul ‖T‖)
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  calc ‖inner ℝ (y - v) (Q.toEuclideanLin (y - v))‖
      ≤ ‖y - v‖ * ‖T (y - v)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖y - v‖ * (‖T‖ * ‖y - v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T _) (norm_nonneg _)
    _ = ‖T‖ * ‖y - v‖ ^ 2 := by ring

/-- Exact single-packet expectation of a quadratic observable
`y ↦ ⟪y, Q y⟫ + ⟪b, y⟫ + c`, exhibiting the covariance trace shift `ε * tr(Q S)`. -/
theorem packetObservable_quadratic {n : ℕ} {ε : ℝ}
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hε : 0 ≤ ε) (hS : S.PosSemidef)
    (Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (c : ℝ) :
    packetObservable ε z S (fun y ↦ inner ℝ y (Q.toEuclideanLin y) + inner ℝ b y + c) =
      inner ℝ z (Q.toEuclideanLin z) + inner ℝ b z + c + ε * (Q * S).trace := by
  set μ := multivariateGaussian z (ε • S)
  have hεS : (ε • S).PosSemidef := hS.smul hε
  have hcoord_sub_mem : ∀ i : Fin n ⊕ Fin n,
      MemLp (fun y : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ y i - z i) 2 μ := fun i ↦
    (IsGaussian.memLp_dual μ (EuclideanSpace.proj i) 2 (by norm_num)).sub (memLp_const (z i))
  have hquad_int : Integrable (fun y ↦ inner ℝ y (Q.toEuclideanLin y)) μ := by
    simpa using integrable_quadForm_gaussian (μ := μ) Q 0
  have haff_int : Integrable (fun y ↦ inner ℝ b y + c) μ :=
    ((innerSL ℝ b).integrable_comp (IsGaussian.integrable_id (μ := μ))).add (integrable_const c)
  rw [packetObservable_def, wavepacketMeasure_def]
  have hsplit : (fun y ↦ inner ℝ y (Q.toEuclideanLin y) + inner ℝ b y + c) =
      fun y ↦ inner ℝ y (Q.toEuclideanLin y) + (inner ℝ b y + c) := by funext y; ring
  have haff : ∫ y, (inner ℝ b y + c) ∂μ = inner ℝ b z + c := by
    simpa [packetObservable_def, wavepacketMeasure_def] using packetObservable_affine ε z S b c
  rw [hsplit, MeasureTheory.integral_add hquad_int haff_int, haff]
  have hexpand : ∀ y : EuclideanSpace ℝ (Fin n ⊕ Fin n),
      inner ℝ y (Q.toEuclideanLin y) =
        inner ℝ z (Q.toEuclideanLin z) + inner ℝ z (Q.toEuclideanLin (y - z)) +
          inner ℝ (y - z) (Q.toEuclideanLin z) + inner ℝ (y - z) (Q.toEuclideanLin (y - z)) := by
    intro y; conv_lhs => rw [show y = z + (y - z) by abel]
    simp only [map_add, inner_add_left, inner_add_right]; ring
  have hquad_eq : ∫ y, inner ℝ y (Q.toEuclideanLin y) ∂μ =
      ∫ y, (inner ℝ z (Q.toEuclideanLin z) + inner ℝ z (Q.toEuclideanLin (y - z)) +
        inner ℝ (y - z) (Q.toEuclideanLin z) + inner ℝ (y - z) (Q.toEuclideanLin (y - z))) ∂μ :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hexpand)
  rw [hquad_eq]
  have hsub_int : Integrable (fun y : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ y - z) μ :=
    (IsGaussian.integrable_id (μ := μ)).sub (integrable_const z)
  let L1 : EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] ℝ :=
    (innerSL ℝ z).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) Q)
  let L2 : EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] ℝ := innerSL ℝ (Q.toEuclideanLin z)
  have hL2 : (fun y ↦ inner ℝ (y - z) (Q.toEuclideanLin z)) = fun y ↦ L2 (y - z) :=
    funext fun _ ↦ real_inner_comm _ _
  have hL1_int : Integrable (fun y ↦ inner ℝ z (Q.toEuclideanLin (y - z))) μ :=
    L1.integrable_comp hsub_int
  have hL2_int : Integrable (fun y ↦ inner ℝ (y - z) (Q.toEuclideanLin z)) μ := by
    rw [hL2]; exact L2.integrable_comp hsub_int
  have h12_int : Integrable
      (fun y ↦ inner ℝ z (Q.toEuclideanLin z) + inner ℝ z (Q.toEuclideanLin (y - z))) μ :=
    (integrable_const _).add hL1_int
  have h123_int : Integrable
      (fun y ↦ inner ℝ z (Q.toEuclideanLin z) + inner ℝ z (Q.toEuclideanLin (y - z)) +
        inner ℝ (y - z) (Q.toEuclideanLin z)) μ :=
    h12_int.add hL2_int
  rw [MeasureTheory.integral_add h123_int (integrable_quadForm_gaussian (μ := μ) Q z),
      MeasureTheory.integral_add h12_int hL2_int,
      MeasureTheory.integral_add (integrable_const _) hL1_int,
      MeasureTheory.integral_const]
  have hzero_sub : ∫ y, (y - z) ∂μ = 0 := by
    rw [MeasureTheory.integral_sub (IsGaussian.integrable_fun_id (μ := μ)) (integrable_const z),
      integral_id_multivariateGaussian, MeasureTheory.integral_const]; simp
  have hlin1 : ∫ y, inner ℝ z (Q.toEuclideanLin (y - z)) ∂μ = 0 := by
    change ∫ y, L1 (y - z) ∂μ = 0
    rw [L1.integral_comp_comm hsub_int, hzero_sub, map_zero]
  have hlin2 : ∫ y, inner ℝ (y - z) (Q.toEuclideanLin z) ∂μ = 0 := by
    rw [hL2, L2.integral_comp_comm hsub_int, hzero_sub, map_zero]
  have hcov : ∫ y, inner ℝ (y - z) (Q.toEuclideanLin (y - z)) ∂μ = ε * (Q * S).trace := by
    have hcoord_form : ∀ y : EuclideanSpace ℝ (Fin n ⊕ Fin n),
        inner ℝ (y - z) (Q.toEuclideanLin (y - z)) =
          ∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n, Q i j * ((y i - z i) * (y j - z j)) := by
      intro y
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) Q (y - z)) i * (y - z) i = _
      rw [Matrix.toEuclideanCLM_apply_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [PiLp.sub_apply]; ring
    simp_rw [hcoord_form]
    have hprod_int : ∀ i j : Fin n ⊕ Fin n,
        Integrable (fun y : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
          Q i j * ((y i - z i) * (y j - z j))) μ :=
      fun i j ↦ ((hcoord_sub_mem i).integrable_mul (hcoord_sub_mem j)).const_mul (Q i j)
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hprod_int i j]
    have hterm : ∀ i : Fin n ⊕ Fin n,
        ∫ y, (∑ j : Fin n ⊕ Fin n, Q i j * ((y i - z i) * (y j - z j))) ∂μ =
          ε * ∑ j : Fin n ⊕ Fin n, Q i j * S j i := by
      intro i
      rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hprod_int i j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MeasureTheory.integral_const_mul]
      have hmi : ∫ y, y i ∂μ = z i := by
        simpa only [packetObservable_def, wavepacketMeasure_def] using
          packetObservable_coord ε z S i
      have hmj : ∫ y, y j ∂μ = z j := by
        simpa only [packetObservable_def, wavepacketMeasure_def] using
          packetObservable_coord ε z S j
      have hcov_ij : ∫ y, (y i - z i) * (y j - z j) ∂μ = (ε • S) i j := by
        rw [← hmi, ← hmj]
        exact covariance_eval_multivariateGaussian hεS i j
      have hSsym : S i j = S j i := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hS.isHermitian.eq j) i
      rw [hcov_ij, Matrix.smul_apply, smul_eq_mul, hSsym]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    rfl
  rw [hlin1, hlin2, hcov]; simp; ring

/-- Positive-scalar homogeneity of the matrix square root `CFC.sqrt (ε • S) = √ε • CFC.sqrt S`. -/
theorem cfcSqrt_smul_eq {n : ℕ}
    {ε : ℝ} {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hε : 0 ≤ ε) (hS : S.PosSemidef) :
    CFC.sqrt (ε • S) = Real.sqrt ε • CFC.sqrt S := by
  have hεS : 0 ≤ ε • S := (hS.smul hε).nonneg
  have hrhs : 0 ≤ Real.sqrt ε • CFC.sqrt S :=
    ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).smul (Real.sqrt_nonneg ε)).nonneg
  rw [CFC.sqrt_eq_iff (ε • S) (Real.sqrt ε • CFC.sqrt S) hεS hrhs,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hε,
    CFC.sqrt_mul_sqrt_self S hS.nonneg]

private theorem isSelfAdjoint_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) S) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', Matrix.adjoint_toEuclideanCLM, hS.eq]

private theorem nonneg_toEuclideanCLM_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    0 ≤ Matrix.toEuclideanCLM (𝕜 := ℝ) S := by
  have hsa := isSelfAdjoint_toEuclideanCLM hS.isHermitian
  have hlo : (Matrix.toEuclideanCLM (𝕜 := ℝ) S).LowerFormBoundOn ⊤ 0 := by
    rw [ContinuousLinearMap.lowerFormBoundOn_iff]
    intro x _
    simp only [zero_mul, RCLike.re_to_real]
    rw [real_inner_comm]
    have hinner : inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) S x) =
        star x.ofLp ⬝ᵥ S *ᵥ x.ofLp := by
      rw [PiLp.inner_apply]
      simp [dotProduct, Matrix.mulVec, mul_comm]
    rw [hinner]
    exact hS.dotProduct_mulVec_nonneg x.ofLp
  simpa using (ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn hsa (a := 0)).mpr hlo

private theorem opNorm_sub_le_of_sq_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {R₁ R₂ S₁ S₂ : E →L[ℝ] E} {cMin : ℝ}
    (hcMin : 0 < cMin) (hR₁0 : 0 ≤ R₁) (hR₂0 : 0 ≤ R₂) (hS₁0 : 0 ≤ S₁) (hS₂0 : 0 ≤ S₂)
    (hR₁ : R₁ ∘L R₁ = S₁) (hR₂ : R₂ ∘L R₂ = S₂)
    (h1 : cMin • (1 : E →L[ℝ] E) ≤ S₁) (h2 : cMin • (1 : E →L[ℝ] E) ≤ S₂) :
    ‖R₁ - R₂‖ ≤ (2 * Real.sqrt cMin)⁻¹ * ‖S₁ - S₂‖ := by
  have heq₁ : R₁ = CFC.sqrt S₁ := (ContinuousLinearMap.eq_cfcSqrt_iff hS₁0).mpr ⟨hR₁0, hR₁⟩
  have heq₂ : R₂ = CFC.sqrt S₂ := (ContinuousLinearMap.eq_cfcSqrt_iff hS₂0).mpr ⟨hR₂0, hR₂⟩
  rw [heq₁, heq₂]
  exact ContinuousLinearMap.norm_cfcSqrt_sub_le hcMin h1 h2

private theorem opNorm_sub_le_of_sq_eq_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {R₁ R₂ S₁ S₂ : E →L[ℝ] E}
    (hR₁0 : 0 ≤ R₁) (hR₂0 : 0 ≤ R₂) (hS₁0 : 0 ≤ S₁) (hS₂0 : 0 ≤ S₂)
    (hR₁ : R₁ ∘L R₁ = S₁) (hR₂ : R₂ ∘L R₂ = S₂) :
    ‖R₁ - R₂‖ ≤ 2 * Real.sqrt ‖S₁ - S₂‖ := by
  have heq₁ : R₁ = CFC.sqrt S₁ := (ContinuousLinearMap.eq_cfcSqrt_iff hS₁0).mpr ⟨hR₁0, hR₁⟩
  have heq₂ : R₂ = CFC.sqrt S₂ := (ContinuousLinearMap.eq_cfcSqrt_iff hS₂0).mpr ⟨hR₂0, hR₂⟩
  rw [heq₁, heq₂]
  exact ContinuousLinearMap.norm_cfcSqrt_sub_le_of_nonneg hS₁0 hS₂0

/-- Operator-norm Lipschitz bound for the matrix square root on uniformly positive definite
real symmetric matrices. -/
theorem opNorm_toEuclideanCLM_sqrt_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ : Matrix ι ι ℝ} {cMin : ℝ} (hcMin : 0 < cMin)
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hlo₁ : ∀ v : EuclideanSpace ℝ ι,
      cMin * ‖v‖ ^ 2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) S₁ v))
    (hlo₂ : ∀ v : EuclideanSpace ℝ ι,
      cMin * ‖v‖ ^ 2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) S₂ v)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁ - CFC.sqrt S₂)‖ ≤
      (2 * Real.sqrt cMin)⁻¹ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S₁ - S₂)‖ := by
  have h1 : cMin • (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) ≤
      Matrix.toEuclideanCLM (𝕜 := ℝ) S₁ := by
    rw [ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn
        (isSelfAdjoint_toEuclideanCLM hS₁.isHermitian),
      ContinuousLinearMap.lowerFormBoundOn_iff]
    intro v _; simpa [real_inner_comm] using hlo₁ v
  have h2 : cMin • (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) ≤
      Matrix.toEuclideanCLM (𝕜 := ℝ) S₂ := by
    rw [ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn
        (isSelfAdjoint_toEuclideanCLM hS₂.isHermitian),
      ContinuousLinearMap.lowerFormBoundOn_iff]
    intro v _; simpa [real_inner_comm] using hlo₂ v
  have hsq₁ : Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁) ∘L
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁) = Matrix.toEuclideanCLM (𝕜 := ℝ) S₁ := by
    rw [← ContinuousLinearMap.mul_def, ← map_mul, CFC.sqrt_mul_sqrt_self S₁ hS₁.nonneg]
  have hsq₂ : Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₂) ∘L
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₂) = Matrix.toEuclideanCLM (𝕜 := ℝ) S₂ := by
    rw [← ContinuousLinearMap.mul_def, ← map_mul, CFC.sqrt_mul_sqrt_self S₂ hS₂.nonneg]
  rw [map_sub, map_sub]
  exact opNorm_sub_le_of_sq_eq hcMin
    (nonneg_toEuclideanCLM_of_posSemidef (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₁)))
    (nonneg_toEuclideanCLM_of_posSemidef (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₂)))
    (nonneg_toEuclideanCLM_of_posSemidef hS₁) (nonneg_toEuclideanCLM_of_posSemidef hS₂)
    hsq₁ hsq₂ h1 h2

/-- Operator-norm Hölder-`1/2` bound for the matrix square root on positive semidefinite
matrices. -/
theorem opNorm_toEuclideanCLM_sqrt_sub_le_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁ - CFC.sqrt S₂)‖ ≤
      2 * Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S₁ - S₂)‖ := by
  have hsq₁ : Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁) ∘L
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁) = Matrix.toEuclideanCLM (𝕜 := ℝ) S₁ := by
    rw [← ContinuousLinearMap.mul_def, ← map_mul, CFC.sqrt_mul_sqrt_self S₁ hS₁.nonneg]
  have hsq₂ : Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₂) ∘L
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₂) = Matrix.toEuclideanCLM (𝕜 := ℝ) S₂ := by
    rw [← ContinuousLinearMap.mul_def, ← map_mul, CFC.sqrt_mul_sqrt_self S₂ hS₂.nonneg]
  rw [map_sub, map_sub]
  exact opNorm_sub_le_of_sq_eq_nonneg
    (nonneg_toEuclideanCLM_of_posSemidef (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₁)))
    (nonneg_toEuclideanCLM_of_posSemidef (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₂)))
    (nonneg_toEuclideanCLM_of_posSemidef hS₁) (nonneg_toEuclideanCLM_of_posSemidef hS₂)
    hsq₁ hsq₂

/-- Coupling bound for single-packet expectations of a globally Lipschitz observable `a` with
respect to both the packet center `z` and the covariance square root `√S`. -/
theorem abs_packetObservable_sub_le_of_lipschitz {n : ℕ} {ε : ℝ}
    {z₁ z₂ : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {S₁ S₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {L_a : ℝ≥0} {a : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hε : 0 ≤ ε) (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (ha : LipschitzWith L_a a) :
    |packetObservable ε z₁ S₁ a - packetObservable ε z₂ S₂ a| ≤
      (L_a : ℝ) * ‖z₁ - z₂‖ +
        (L_a : ℝ) * Real.sqrt ε *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁ - CFC.sqrt S₂)‖ *
          (∫ g : EuclideanSpace ℝ (Fin n ⊕ Fin n),
            ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin n ⊕ Fin n)))) := by
  set γ : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    stdGaussian (EuclideanSpace ℝ (Fin n ⊕ Fin n))
  let φ₁ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    fun g ↦ z₁ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ε • S₁)) g
  let φ₂ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    fun g ↦ z₂ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ε • S₂)) g
  have hint_norm : Integrable (fun g : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ ‖g‖) γ :=
    (IsGaussian.integrable_id (μ := γ)).norm
  have hint_comp : ∀ (z : EuclideanSpace ℝ (Fin n ⊕ Fin n))
      (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
      Integrable (fun g ↦ a (z + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ε • S)) g)) γ := by
    intro z S
    set T := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ε • S))
    refine Integrable.mono' ((integrable_const ‖a z‖).add (hint_norm.const_mul ((L_a : ℝ) * ‖T‖)))
      (ha.continuous.comp (continuous_const.add T.continuous)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g ↦ ?_)
    have hdist : ‖a (z + T g) - a z‖ ≤ (L_a : ℝ) * ‖T g‖ := by
      simpa [dist_eq_norm, add_sub_cancel_left] using ha.dist_le_mul (z + T g) z
    have hT := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T g) (NNReal.coe_nonneg L_a)
    calc ‖a (z + T g)‖ = ‖a z + (a (z + T g) - a z)‖ := by ring_nf
      _ ≤ ‖a z‖ + ‖a (z + T g) - a z‖ := norm_add_le _ _
      _ ≤ ‖a z‖ + (L_a : ℝ) * ‖T‖ * ‖g‖ := by linarith
  have hobs : ∀ (z : EuclideanSpace ℝ (Fin n ⊕ Fin n))
      (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
      packetObservable ε z S a =
        ∫ g, a (z + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ε • S)) g) ∂γ := fun z S ↦ by
    rw [packetObservable_def, wavepacketMeasure_def, multivariateGaussian]
    exact MeasureTheory.integral_map
      (continuous_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) _).continuous).measurable.aemeasurable
      ha.continuous.aestronglyMeasurable
  rw [hobs z₁ S₁, hobs z₂ S₂, ← MeasureTheory.integral_sub (hint_comp z₁ S₁) (hint_comp z₂ S₂)]
  have hpw : ∀ g : EuclideanSpace ℝ (Fin n ⊕ Fin n),
      ‖a (φ₁ g) - a (φ₂ g)‖ ≤
        (L_a : ℝ) * ‖z₁ - z₂‖ +
          (L_a : ℝ) * Real.sqrt ε *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁ - CFC.sqrt S₂)‖ * ‖g‖ := fun g ↦ by
    have hlip : ‖a (φ₁ g) - a (φ₂ g)‖ ≤ (L_a : ℝ) * ‖φ₁ g - φ₂ g‖ := by
      simpa [dist_eq_norm] using ha.dist_le_mul (φ₁ g) (φ₂ g)
    have hdiff : φ₁ g - φ₂ g =
        (z₁ - z₂) + Real.sqrt ε •
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁ - CFC.sqrt S₂) g) := by
      simp only [φ₁, φ₂, cfcSqrt_smul_eq hε hS₁, cfcSqrt_smul_eq hε hS₂,
        map_smul, map_sub, smul_apply, sub_apply]
      module
    have htri : ‖φ₁ g - φ₂ g‖ ≤
        ‖z₁ - z₂‖ + Real.sqrt ε *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁ - CFC.sqrt S₂)‖ * ‖g‖ := by
      rw [hdiff]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ε)]
      have hop := mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.le_opNorm
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁ - CFC.sqrt S₂)) g)
        (Real.sqrt_nonneg ε)
      linarith
    have := mul_le_mul_of_nonneg_left htri (NNReal.coe_nonneg L_a)
    linarith
  have hnorm_le :
      |∫ g, (a (φ₁ g) - a (φ₂ g)) ∂γ| ≤
        ∫ g, ((L_a : ℝ) * ‖z₁ - z₂‖ +
          (L_a : ℝ) * Real.sqrt ε *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁ - CFC.sqrt S₂)‖ * ‖g‖) ∂γ := by
    calc |∫ g, (a (φ₁ g) - a (φ₂ g)) ∂γ|
        = ‖∫ g, (a (φ₁ g) - a (φ₂ g)) ∂γ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ g, ‖a (φ₁ g) - a (φ₂ g)‖ ∂γ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ _ := MeasureTheory.integral_mono
          ((hint_comp z₁ S₁).sub (hint_comp z₂ S₂)).norm
          ((integrable_const _).add (hint_norm.const_mul _)) hpw
  refine hnorm_le.trans_eq ?_
  rw [MeasureTheory.integral_add (integrable_const _) (hint_norm.const_mul _),
    MeasureTheory.integral_const, MeasureTheory.integral_const_mul]
  simp

end Papers.arxiv_2512_14015
