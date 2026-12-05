module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bruni Bruno, P. Massa, E. Perracchione,
   M. Trombini, "Greedy techniques for inverse problems", arXiv:2512.04046,
   https://arxiv.org/abs/2512.04046v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# STIX Solar Hard X-Ray Fourier Imaging, Fibonacci Nodes, and Evaluation Metrics

This module formalizes the mathematical models, forward operators, frequency sampling geometry,
prototypical solar flare photon-flux sources, and quantitative visibility-fitting metrics for the
Spectrometer/Telescope for Imaging X-rays (STIX) solar flare imaging problem.

In hard X-ray solar flare imaging, an incident photon-flux distribution $x \in L^1(\mathbb{R}^2)$ is
observed indirectly through finitely many two-dimensional Fourier visibilities
$y(\xi_i) = (\mathcal{F} x)(\xi_i)$ sampled at frequency nodes $\Xi = \{\xi_i\}_{i=1}^N \subset
\mathbb{R}^2$. On any finite-dimensional real inner-product space $V$, the $L^1$ Fourier transform
$\mathcal{F} \colon L^1(V; \mathbb{C}) \to C_b(V; \mathbb{C})$ is a bounded linear operator of
operator norm equal to $1$ and is unconditionally injective under standard Lean axioms, so its
specialization to $\mathbb{R}^2$ (and its restriction to real-valued photon-flux distributions
$L^1(\mathbb{R}^2; \mathbb{R})$) satisfies the standing injective bounded forward-operator
hypothesis of the inverse problem $A x = y$.

## Main declarations

* `Papers.arxiv_2512_04046.injective_lp_fourierTransformCLM`,
  `Papers.arxiv_2512_04046.norm_lp_fourierTransformCLM_eq_one`: unconditional injectivity and
  exact unit operator norm of `Real.Lp.fourierTransformCLM V ℂ` on any finite-dimensional real
  inner-product space `V`.
* `Papers.arxiv_2512_04046.stixFourierCLM`,
  `Papers.arxiv_2512_04046.stixFourierRealScalarsCLM`,
  `Papers.arxiv_2512_04046.stixRealFluxFourierCLM`: the two-dimensional STIX Fourier forward
  operators on complex and real-valued $L^1(\mathbb{R}^2)$ photon-flux spaces, together with
  `injective_stixFourierCLM`, `injective_stixRealFluxFourierCLM`, `norm_stixFourierCLM_le_one`,
  `norm_stixFourierCLM_eq_one`, and `norm_stixRealFluxFourierCLM_eq_one`.
* `Papers.arxiv_2512_04046.singleGaussianFlux`,
  `Papers.arxiv_2512_04046.doubleGaussianFlux`,
  `Papers.arxiv_2512_04046.singleGaussianFluxLp`,
  `Papers.arxiv_2512_04046.doubleGaussianFluxLp`: single- and double-Gaussian two-dimensional
  solar flare photon-flux morphologies, their $L^1(\mathbb{R}^2)$ integrability and exact $L^1$
  norms, and the closed-form Fourier visibility formulas `fourier_singleGaussianFlux_zero` and
  `fourier_singleGaussianFlux`.
* `Papers.arxiv_2512_04046.goldenRatioVal`,
  `Papers.arxiv_2512_04046.fibonacciNode`,
  `Papers.arxiv_2512_04046.fibonacciFinset`: planar Fibonacci frequency nodes on a disk of radius
  `R`, exact radial norm identities (`norm_sq_fibonacciNode`, `norm_fibonacciNode_le`),
  unconditional injectivity (`injective_fibonacciNode`), and exact cardinality
  (`card_fibonacciFinset`, `card_fibonacciFinset_400`).
* `Papers.arxiv_2512_04046.chiSquaredMetric`,
  `Papers.arxiv_2512_04046.rmseMetric`,
  `Papers.arxiv_2512_04046.mreMetric`: the $\chi^2$, root mean squared error ($\mathrm{RMSE}$),
  and mean relative error ($\mathrm{MRE}$) visibility-fitting metrics, their nonnegativity,
  guarded exact-fit characterizations, uniform residual propagation bounds, and STIX $L^1$
  reconstruction error bounds.

## Source correspondence

* `mainArxive.tex` (`arXiv:2512.04046v1`):
  * Lines 436–439: STIX two-dimensional Fourier forward operator
    $\mathcal{F} \colon L_1(\mathbb{R}^2) \to L_\infty(\mathbb{R}^2) \cap C(\mathbb{R}^2)$
    (`stixFourierCLM`, `stixRealFluxFourierCLM`, `injective_stixFourierCLM`,
    `injective_stixRealFluxFourierCLM`, `norm_stixFourierCLM_eq_one`).
  * Lines 440–460: planar Fibonacci frequency nodes
    $\Xi = \{\xi_i\}_{i=1}^N$ with $N = 400$ (`fibonacciNode`, `fibonacciFinset`,
    `injective_fibonacciNode`, `card_fibonacciFinset`, `card_fibonacciFinset_400`).
  * Lines 462–478: single- and double-Gaussian solar flare source
    morphologies (`singleGaussianFlux`, `doubleGaussianFlux`, `fourier_singleGaussianFlux_zero`,
    `fourier_singleGaussianFlux`).
  * Lines 544–633: quantitative visibility-fitting metrics $\chi^2$,
    $\mathrm{RMSE}$, and $\mathrm{MRE}$ (`chiSquaredMetric`, `rmseMetric`, `mreMetric` and their
    analytic properties).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_04046

open MeasureTheory BoundedContinuousFunction
open scoped FourierTransform RealInnerProductSpace ComplexConjugate ENNReal

/-! ### 1. Unconditional Injectivity and Norm of the STIX 2D Fourier Forward Operator -/

section GeneralFourierL1

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

private lemma integrable_exp_inner_mul_ofReal {g : V → ℝ} (hg : Integrable g volume) (t : V) :
    Integrable (fun v : V ↦ Complex.exp (↑⟪v, t⟫ * Complex.I) * (g v : ℂ)) volume := by
  have hmeas : AEStronglyMeasurable
      (fun v : V ↦ Complex.exp (↑⟪v, t⟫ * Complex.I) * (g v : ℂ)) volume := by
    refine AEStronglyMeasurable.mul ?_ (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.1)
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).aestronglyMeasurable
  refine hg.norm.mono' hmeas (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

private lemma ae_eq_zero_of_real_charIntegral_eq_zero {g : V → ℝ} (hg : Integrable g volume)
    (hchar : ∀ t : V, ∫ v : V, Complex.exp (↑⟪v, t⟫ * Complex.I) * (g v : ℂ) = 0) :
    g =ᵐ[volume] 0 := by
  let gPos : V → ℝ := fun v ↦ max (g v) 0
  let gNeg : V → ℝ := fun v ↦ max (-g v) 0
  have hgPos : Integrable gPos volume := hg.pos_part
  have hgNeg : Integrable gNeg volume := hg.neg_part
  let fPos : V → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (gPos v)
  let fNeg : V → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (gNeg v)
  let μPos : Measure V := volume.withDensity fPos
  let μNeg : Measure V := volume.withDensity fNeg
  have hfinPos : IsFiniteMeasure μPos := isFiniteMeasure_withDensity_ofReal hgPos.2
  have hfinNeg : IsFiniteMeasure μNeg := isFiniteMeasure_withDensity_ofReal hgNeg.2
  have hfPos_meas : AEMeasurable fPos volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hgPos.1.aemeasurable
  have hfNeg_meas : AEMeasurable fNeg volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hgNeg.1.aemeasurable
  have hchar_eq : charFun μPos = charFun μNeg := by
    ext t
    have hPos_int : charFun μPos t =
        ∫ v : V, Complex.exp (↑⟪v, t⟫ * Complex.I) * (gPos v : ℂ) := by
      rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul₀ hfPos_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp only [fPos]
      rw [ENNReal.toReal_ofReal (le_max_right _ _), Complex.real_smul, mul_comm]
    have hNeg_int : charFun μNeg t =
        ∫ v : V, Complex.exp (↑⟪v, t⟫ * Complex.I) * (gNeg v : ℂ) := by
      rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul₀ hfNeg_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp only [fNeg]
      rw [ENNReal.toReal_ofReal (le_max_right _ _), Complex.real_smul, mul_comm]
    rw [hPos_int, hNeg_int, ← sub_eq_zero,
      ← integral_sub (integrable_exp_inner_mul_ofReal hgPos t)
        (integrable_exp_inner_mul_ofReal hgNeg t)]
    have hdiff : (fun v : V ↦ Complex.exp (↑⟪v, t⟫ * Complex.I) * (gPos v : ℂ) -
        Complex.exp (↑⟪v, t⟫ * Complex.I) * (gNeg v : ℂ)) =
        fun v : V ↦ Complex.exp (↑⟪v, t⟫ * Complex.I) * (g v : ℂ) := by
      ext v
      have hgv : gPos v - gNeg v = g v := by
        dsimp [gPos, gNeg]
        rcases le_total 0 (g v) with h | h
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
      rw [← mul_sub, ← Complex.ofReal_sub, hgv]
    rw [hdiff, hchar t]
  have hμ_eq : μPos = μNeg := Measure.ext_of_charFun hchar_eq
  have hfPos_lt : ∫⁻ v, fPos v ∂volume ≠ ∞ :=
    ((lintegral_mono fun v ↦ Real.ofReal_le_eNorm (gPos v)).trans_lt hgPos.2).ne
  have hae : fPos =ᵐ[volume] fNeg :=
    (withDensity_eq_iff hfPos_meas hfNeg_meas hfPos_lt).mp hμ_eq
  filter_upwards [hae] with v hv
  change g v = 0
  have htoReal : gPos v = gNeg v := by
    dsimp only [fPos, fNeg] at hv
    have h1 := congrArg ENNReal.toReal hv
    rwa [ENNReal.toReal_ofReal (le_max_right _ _),
      ENNReal.toReal_ofReal (le_max_right _ _)] at h1
  dsimp only [gPos, gNeg] at htoReal
  rcases le_total 0 (g v) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)] at htoReal
    exact htoReal
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)] at htoReal
    exact neg_eq_zero.mp htoReal.symm

private lemma integrable_exp_inner_mul_complex {f : V → ℂ} (hf : Integrable f volume) (t : V) :
    Integrable (fun v : V ↦ Complex.exp (↑⟪v, t⟫ * Complex.I) * f v) volume := by
  have hmeas : AEStronglyMeasurable
      (fun v : V ↦ Complex.exp (↑⟪v, t⟫ * Complex.I) * f v) volume := by
    refine AEStronglyMeasurable.mul ?_ hf.1
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).aestronglyMeasurable
  refine hf.norm.mono' hmeas (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma ae_eq_zero_of_fourier_eq_zero {f : V → ℂ} (hf : Integrable f volume)
    (hF : 𝓕 f = 0) : f =ᵐ[volume] 0 := by
  have hf_char : ∀ t : V, ∫ v : V, Complex.exp (↑⟪v, t⟫ * Complex.I) * f v = 0 := by
    intro t
    let w : V := -(2 * Real.pi)⁻¹ • t
    have hw : 𝓕 f w = 0 := by simp [hF]
    rw [Real.fourier_eq'] at hw
    rw [← hw]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    have hinner : -2 * Real.pi * ⟪v, w⟫ = ⟪v, t⟫ := by
      simp only [w, inner_smul_right]
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      field_simp [hpi]
    rw [hinner, smul_eq_mul]
  have hf_conj : ∀ t : V, ∫ v : V, Complex.exp (↑⟪v, t⟫ * Complex.I) * conj (f v) = 0 := by
    intro t
    have hneg := congrArg conj (hf_char (-t))
    rw [map_zero, ← integral_conj] at hneg
    rw [← hneg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [map_mul, ← Complex.exp_conj]
    congr 2
    simp only [inner_neg_right, Complex.ofReal_neg, map_mul, map_neg, Complex.conj_ofReal,
      Complex.conj_I, mul_neg]
    ring
  have hconj_int : Integrable (fun v : V ↦ conj (f v)) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  have hre_int : Integrable (fun v : V ↦ (f v).re) volume := Complex.reCLM.integrable_comp hf
  have him_int : Integrable (fun v : V ↦ (f v).im) volume := Complex.imCLM.integrable_comp hf
  have hre_char : ∀ t : V, ∫ v : V, Complex.exp (↑⟪v, t⟫ * Complex.I) * ((f v).re : ℂ) = 0 := by
    intro t
    have hfun : (fun v : V ↦ Complex.exp (↑⟪v, t⟫ * Complex.I) * ((f v).re : ℂ)) =
        fun v : V ↦ (2⁻¹ : ℂ) * (Complex.exp (↑⟪v, t⟫ * Complex.I) * f v +
          Complex.exp (↑⟪v, t⟫ * Complex.I) * conj (f v)) := by
      ext v
      rw [← mul_add, mul_left_comm]
      congr 1
      (apply Complex.ext <;> simp); ring
    rw [hfun, integral_const_mul,
      integral_add (integrable_exp_inner_mul_complex hf t)
        (integrable_exp_inner_mul_complex hconj_int t),
      hf_char t, hf_conj t, add_zero, mul_zero]
  have him_char : ∀ t : V, ∫ v : V, Complex.exp (↑⟪v, t⟫ * Complex.I) * ((f v).im : ℂ) = 0 := by
    intro t
    have hfun : (fun v : V ↦ Complex.exp (↑⟪v, t⟫ * Complex.I) * ((f v).im : ℂ)) =
        fun v : V ↦ (-(2⁻¹ : ℂ) * Complex.I) * (Complex.exp (↑⟪v, t⟫ * Complex.I) * f v -
          Complex.exp (↑⟪v, t⟫ * Complex.I) * conj (f v)) := by
      ext v
      rw [← mul_sub, mul_left_comm]
      congr 1
      (apply Complex.ext <;> simp); ring
    rw [hfun, integral_const_mul,
      integral_sub (integrable_exp_inner_mul_complex hf t)
        (integrable_exp_inner_mul_complex hconj_int t),
      hf_char t, hf_conj t, sub_zero, mul_zero]
  have hre_zero := ae_eq_zero_of_real_charIntegral_eq_zero hre_int hre_char
  have him_zero := ae_eq_zero_of_real_charIntegral_eq_zero him_int him_char
  filter_upwards [hre_zero, him_zero] with v hvre hvim
  exact Complex.ext hvre hvim

/-- On any finite-dimensional real inner-product space `V`, the continuous linear $L^1$ Fourier
transform `Real.Lp.fourierTransformCLM V ℂ : Lp ℂ 1 →L[ℂ] (V →ᵇ ℂ)` is unconditionally
injective. -/
theorem injective_lp_fourierTransformCLM :
    Function.Injective (Real.Lp.fourierTransformCLM V ℂ) := by
  intro f₁ f₂ h
  rw [← sub_eq_zero, ← map_sub] at h
  have hF : 𝓕 ((f₁ - f₂ : Lp (α := V) ℂ 1) : V → ℂ) = 0 := by
    ext w
    exact DFunLike.congr_fun h w
  have hae := ae_eq_zero_of_fourier_eq_zero (L1.integrable_coeFn (f₁ - f₂)) hF
  have hsub : f₁ - f₂ = 0 := by
    apply Lp.ext
    exact hae.trans (Lp.coeFn_zero ℂ 1 (volume : Measure V)).symm
  exact sub_eq_zero.mp hsub

/-- On any finite-dimensional real inner-product space `V`, the operator norm of the $L^1$ Fourier
transform `Real.Lp.fourierTransformCLM V ℂ` is at most `1`. -/
theorem norm_lp_fourierTransformCLM_le_one :
    ‖Real.Lp.fourierTransformCLM V ℂ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg f)]
  intro w
  rw [Real.Lp.fourierTransformCLM_apply, Real.Lp.fourierTransform_apply]
  exact (Real.norm_fourier_le_integral_norm (f : V → ℂ) w).trans_eq
    (L1.norm_eq_integral_norm f).symm

/-- On any finite-dimensional real inner-product space `V`, the operator norm of the $L^1$ Fourier
transform `Real.Lp.fourierTransformCLM V ℂ` is equal to `1`. -/
theorem norm_lp_fourierTransformCLM_eq_one :
    ‖Real.Lp.fourierTransformCLM V ℂ‖ = 1 := by
  refine le_antisymm norm_lp_fourierTransformCLM_le_one ?_
  let g : V → ℂ := fun v ↦ Complex.exp (-(Real.pi : ℂ) * ‖v‖ ^ 2)
  have hg_int : Integrable g volume := by
    refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V)
      (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) 0 0).congr
      (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [g, zero_mul, add_zero]
  have hg_mem : MemLp g 1 volume := memLp_one_iff_integrable.mpr hg_int
  let f : Lp (α := V) ℂ 1 := hg_mem.toLp g
  have hf_norm : ‖f‖ = 1 := by
    rw [L1.norm_eq_integral_norm]
    have hae : (fun v : V ↦ ‖(f : V → ℂ) v‖) =ᵐ[volume]
        fun v : V ↦ Real.exp (-Real.pi * ‖v‖ ^ 2) := by
      filter_upwards [hg_mem.coeFn_toLp] with v hv
      rw [hv]
      dsimp [g]
      have hcast : -(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2 = ((-Real.pi * ‖v‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.norm_exp_ofReal]
    rw [integral_congr_ae hae, GaussianFourier.integral_rexp_neg_mul_sq_norm Real.pi_pos,
      div_self Real.pi_ne_zero, Real.one_rpow]
  have hf_zero : (Real.Lp.fourierTransformCLM V ℂ f) 0 = 1 := by
    rw [Real.Lp.fourierTransformCLM_apply]
    have hcoe := congrFun (Real.fourierTransform_toLp hg_mem) 0
    change (Real.Lp.fourierTransform f : V → ℂ) 0 = 1
    rw [hcoe]
    dsimp [g]
    rw [fourier_gaussian_innerProductSpace (V := V) (b := (Real.pi : ℂ))
      (by simpa using Real.pi_pos) 0]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp [hpi]
  calc
    (1 : ℝ) = ‖(Real.Lp.fourierTransformCLM V ℂ f) 0‖ := by rw [hf_zero, norm_one]
    _ ≤ ‖Real.Lp.fourierTransformCLM V ℂ f‖ := BoundedContinuousFunction.norm_coe_le_norm _ 0
    _ ≤ ‖Real.Lp.fourierTransformCLM V ℂ‖ * ‖f‖ :=
      ContinuousLinearMap.le_opNorm (Real.Lp.fourierTransformCLM V ℂ) f
    _ = ‖Real.Lp.fourierTransformCLM V ℂ‖ := by rw [hf_norm, mul_one]

end GeneralFourierL1

/-- The STIX two-dimensional Fourier forward operator mapping complex-valued integrable spatial
distributions in $L^1(\mathbb{R}^2; \mathbb{C})$ to bounded continuous Fourier visibilities in
$C_b(\mathbb{R}^2; \mathbb{C})$. -/
def stixFourierCLM :
    Lp (α := EuclideanSpace ℝ (Fin 2)) ℂ 1 →L[ℂ] (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) :=
  Real.Lp.fourierTransformCLM (EuclideanSpace ℝ (Fin 2)) ℂ

/-- Unfolding identity for `stixFourierCLM`. -/
theorem stixFourierCLM_def :
    stixFourierCLM = Real.Lp.fourierTransformCLM (EuclideanSpace ℝ (Fin 2)) ℂ := by
  rfl

/-- Pointwise evaluation of `stixFourierCLM` at a spatial frequency `ξ`. -/
@[simp, grind =]
theorem stixFourierCLM_apply (f : Lp (α := EuclideanSpace ℝ (Fin 2)) ℂ 1)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    stixFourierCLM f ξ = 𝓕 (f : EuclideanSpace ℝ (Fin 2) → ℂ) ξ := by
  rfl

/-- The STIX two-dimensional Fourier forward operator viewed as a continuous `ℝ`-linear map on
$L^1(\mathbb{R}^2; \mathbb{C})$. -/
def stixFourierRealScalarsCLM :
    Lp (α := EuclideanSpace ℝ (Fin 2)) ℂ 1 →L[ℝ] (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) :=
  stixFourierCLM.restrictScalars ℝ

/-- Unfolding identity for `stixFourierRealScalarsCLM`. -/
theorem stixFourierRealScalarsCLM_def :
    stixFourierRealScalarsCLM = stixFourierCLM.restrictScalars ℝ := by
  rfl

/-- Pointwise evaluation of `stixFourierRealScalarsCLM` agrees with `stixFourierCLM`. -/
@[simp, grind =]
theorem stixFourierRealScalarsCLM_apply (f : Lp (α := EuclideanSpace ℝ (Fin 2)) ℂ 1) :
    stixFourierRealScalarsCLM f = stixFourierCLM f := by
  rfl

/-- The real-flux STIX two-dimensional Fourier forward operator mapping real-valued photon-flux
distributions in $L^1(\mathbb{R}^2; \mathbb{R})$ to bounded continuous complex visibilities in
$C_b(\mathbb{R}^2; \mathbb{C})$. -/
def stixRealFluxFourierCLM :
    Lp (α := EuclideanSpace ℝ (Fin 2)) ℝ 1 →L[ℝ] (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) :=
  stixFourierRealScalarsCLM.comp
    (Complex.ofRealCLM.compLpL 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))

/-- Unfolding identity for `stixRealFluxFourierCLM`. -/
theorem stixRealFluxFourierCLM_def :
    stixRealFluxFourierCLM =
      stixFourierRealScalarsCLM.comp
        (Complex.ofRealCLM.compLpL 1 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
  rfl

/-- Application of `stixRealFluxFourierCLM` factors through the isometric $L^1$ embedding of real
functions into complex functions. -/
@[simp, grind =]
theorem stixRealFluxFourierCLM_apply (f : Lp (α := EuclideanSpace ℝ (Fin 2)) ℝ 1) :
    stixRealFluxFourierCLM f = stixFourierCLM (Complex.ofRealCLM.compLp f) := by
  rfl

/-- Pointwise Fourier integral formula for `stixRealFluxFourierCLM` applied to an $L^1$ equivalence
class `hf.toLp g` of a real-valued photon-flux distribution `g`. -/
theorem stixRealFluxFourierCLM_toLp {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : MemLp g 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    stixRealFluxFourierCLM (hg.toLp g) ξ =
      𝓕 (fun u : EuclideanSpace ℝ (Fin 2) ↦ (g u : ℂ)) ξ := by
  rw [stixRealFluxFourierCLM_apply, stixFourierCLM_apply]
  refine Real.fourier_congr_ae ?_ ξ
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (hg.toLp g), hg.coeFn_toLp] with u hu1 hu2
  rw [hu1, Complex.ofRealCLM_apply, hu2]

/-- The STIX Fourier forward operator `stixFourierCLM` is unconditionally injective on
$L^1(\mathbb{R}^2; \mathbb{C})$. -/
theorem injective_stixFourierCLM : Function.Injective stixFourierCLM :=
  injective_lp_fourierTransformCLM

/-- The `ℝ`-linear STIX Fourier forward operator `stixFourierRealScalarsCLM` is unconditionally
injective on $L^1(\mathbb{R}^2; \mathbb{C})$. -/
theorem injective_stixFourierRealScalarsCLM : Function.Injective stixFourierRealScalarsCLM :=
  injective_lp_fourierTransformCLM

/-- The real-flux STIX Fourier forward operator `stixRealFluxFourierCLM` is unconditionally
injective on $L^1(\mathbb{R}^2; \mathbb{R})$. -/
theorem injective_stixRealFluxFourierCLM : Function.Injective stixRealFluxFourierCLM := by
  intro f₁ f₂ h
  have hC : Complex.ofRealCLM.compLp f₁ = Complex.ofRealCLM.compLp f₂ :=
    injective_stixFourierCLM h
  apply Lp.ext
  have hC_ae : (Complex.ofRealCLM.compLp f₁ : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      (Complex.ofRealCLM.compLp f₂ : EuclideanSpace ℝ (Fin 2) → ℂ) := by
    rw [hC]
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f₁, Complex.ofRealCLM.coeFn_compLp f₂,
    hC_ae] with u hu1 hu2 huC
  apply Complex.ofReal_injective
  rw [← Complex.ofRealCLM_apply, ← hu1, huC, hu2, Complex.ofRealCLM_apply]

/-- The operator norm of `stixFourierCLM` is bounded above by `1`. -/
theorem norm_stixFourierCLM_le_one : ‖stixFourierCLM‖ ≤ 1 :=
  norm_lp_fourierTransformCLM_le_one

/-- The operator norm of `stixFourierCLM` is equal to `1`. -/
theorem norm_stixFourierCLM_eq_one : ‖stixFourierCLM‖ = 1 :=
  norm_lp_fourierTransformCLM_eq_one

/-- The operator norm of `stixRealFluxFourierCLM` is bounded above by `1`. -/
theorem norm_stixRealFluxFourierCLM_le_one : ‖stixRealFluxFourierCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, stixRealFluxFourierCLM_apply]
  have h1 : ‖stixFourierCLM (Complex.ofRealCLM.compLp f)‖ ≤
      ‖stixFourierCLM‖ * ‖Complex.ofRealCLM.compLp f‖ :=
    ContinuousLinearMap.le_opNorm stixFourierCLM _
  have h2 : ‖Complex.ofRealCLM.compLp f‖ ≤ ‖f‖ := by
    rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with u hu
    rw [hu, Complex.ofRealCLM_apply, Complex.norm_real]
  calc
    ‖stixFourierCLM (Complex.ofRealCLM.compLp f)‖ ≤
        ‖stixFourierCLM‖ * ‖Complex.ofRealCLM.compLp f‖ := h1
    _ ≤ 1 * ‖f‖ := mul_le_mul norm_stixFourierCLM_le_one h2 (norm_nonneg _) zero_le_one
    _ = ‖f‖ := one_mul _

/-- The operator norm of `stixRealFluxFourierCLM` is equal to `1`. -/
theorem norm_stixRealFluxFourierCLM_eq_one : ‖stixRealFluxFourierCLM‖ = 1 := by
  refine le_antisymm norm_stixRealFluxFourierCLM_le_one ?_
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ Real.exp (-Real.pi * ‖v‖ ^ 2)
  have hgC : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-(Real.pi : ℂ) * ‖v‖ ^ 2)) volume := by
    refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin 2)) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) 0 0).congr
      (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [zero_mul, add_zero]
  have hg_int : Integrable g volume := by
    have hre := Complex.reCLM.integrable_comp hgC
    refine hre.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp [Function.comp, g]
    have hcast : -(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2 = ((-Real.pi * ‖v‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.exp_ofReal_re]
  have hg_mem : MemLp g 1 volume := memLp_one_iff_integrable.mpr hg_int
  let f : Lp (α := EuclideanSpace ℝ (Fin 2)) ℝ 1 := hg_mem.toLp g
  have hf_norm : ‖f‖ = 1 := by
    rw [L1.norm_eq_integral_norm]
    have hae : (fun v ↦ ‖(f : EuclideanSpace ℝ (Fin 2) → ℝ) v‖) =ᵐ[volume] g := by
      filter_upwards [hg_mem.coeFn_toLp] with v hv
      rw [hv, Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [integral_congr_ae hae, GaussianFourier.integral_rexp_neg_mul_sq_norm Real.pi_pos,
      div_self Real.pi_ne_zero, Real.one_rpow]
  have hf_zero : stixRealFluxFourierCLM f 0 = 1 := by
    rw [stixRealFluxFourierCLM_toLp hg_mem 0]
    have hfun : (fun u : EuclideanSpace ℝ (Fin 2) ↦ (g u : ℂ)) =
        fun u ↦ Complex.exp (-(Real.pi : ℂ) * ‖u‖ ^ 2) := by
      ext u
      dsimp [g]
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hfun, fourier_gaussian_innerProductSpace (b := (Real.pi : ℂ))
      (by simpa using Real.pi_pos) 0]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp [hpi]
  calc
    (1 : ℝ) = ‖stixRealFluxFourierCLM f 0‖ := by rw [hf_zero, norm_one]
    _ ≤ ‖stixRealFluxFourierCLM f‖ := BoundedContinuousFunction.norm_coe_le_norm _ 0
    _ ≤ ‖stixRealFluxFourierCLM‖ * ‖f‖ :=
      ContinuousLinearMap.le_opNorm stixRealFluxFourierCLM f
    _ = ‖stixRealFluxFourierCLM‖ := by rw [hf_norm, mul_one]

/-! ### 2. Prototypical Solar Flare Photon-Flux Morphologies and Exact Visibilities -/

/-- Two-dimensional single-Gaussian solar flare photon-flux source centered at `center` with
peak amplitude `amp` and spatial width parameter `width`, given by
$u \mapsto a \exp(-\pi w \lVert u - c \rVert^2)$. -/
def singleGaussianFlux (amp width : ℝ) (center u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  amp * Real.exp (-Real.pi * width * ‖u - center‖ ^ 2)

/-- Function-level unfolding identity for `singleGaussianFlux`. -/
theorem singleGaussianFlux_def (amp width : ℝ) (center : EuclideanSpace ℝ (Fin 2)) :
    singleGaussianFlux amp width center =
      fun u ↦ amp * Real.exp (-Real.pi * width * ‖u - center‖ ^ 2) := by
  rfl

/-- Pointwise evaluation of `singleGaussianFlux`. -/
@[simp, grind =]
theorem singleGaussianFlux_apply (amp width : ℝ) (center u : EuclideanSpace ℝ (Fin 2)) :
    singleGaussianFlux amp width center u =
      amp * Real.exp (-Real.pi * width * ‖u - center‖ ^ 2) := by
  rfl

/-- Two-dimensional double-Gaussian solar flare photon-flux source formed as the superposition of
two Gaussian components. -/
def doubleGaussianFlux (a₁ w₁ : ℝ) (c₁ : EuclideanSpace ℝ (Fin 2))
    (a₂ w₂ : ℝ) (c₂ u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  singleGaussianFlux a₁ w₁ c₁ u + singleGaussianFlux a₂ w₂ c₂ u

/-- Function-level unfolding identity for `doubleGaussianFlux`. -/
theorem doubleGaussianFlux_def (a₁ w₁ : ℝ) (c₁ : EuclideanSpace ℝ (Fin 2))
    (a₂ w₂ : ℝ) (c₂ : EuclideanSpace ℝ (Fin 2)) :
    doubleGaussianFlux a₁ w₁ c₁ a₂ w₂ c₂ =
      fun u ↦ singleGaussianFlux a₁ w₁ c₁ u + singleGaussianFlux a₂ w₂ c₂ u := by
  rfl

/-- Pointwise evaluation of `doubleGaussianFlux`. -/
@[simp, grind =]
theorem doubleGaussianFlux_apply (a₁ w₁ : ℝ) (c₁ : EuclideanSpace ℝ (Fin 2))
    (a₂ w₂ : ℝ) (c₂ u : EuclideanSpace ℝ (Fin 2)) :
    doubleGaussianFlux a₁ w₁ c₁ a₂ w₂ c₂ u =
      singleGaussianFlux a₁ w₁ c₁ u + singleGaussianFlux a₂ w₂ c₂ u := by
  rfl

/-- A single-Gaussian photon-flux source with nonnegative amplitude is pointwise nonnegative. -/
theorem singleGaussianFlux_nonneg {amp : ℝ} (hamp : 0 ≤ amp) (width : ℝ)
    (center u : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ singleGaussianFlux amp width center u :=
  mul_nonneg hamp (Real.exp_nonneg _)

/-- A double-Gaussian photon-flux source with nonnegative component amplitudes is pointwise
nonnegative. -/
theorem doubleGaussianFlux_nonneg {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (w₁ : ℝ) (c₁ : EuclideanSpace ℝ (Fin 2)) (w₂ : ℝ) (c₂ u : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ doubleGaussianFlux a₁ w₁ c₁ a₂ w₂ c₂ u :=
  add_nonneg (singleGaussianFlux_nonneg ha₁ w₁ c₁ u) (singleGaussianFlux_nonneg ha₂ w₂ c₂ u)

/-- For `0 < width`, `singleGaussianFlux amp width center` is Lebesgue integrable on
$\mathbb{R}^2$. -/
theorem integrable_singleGaussianFlux {width : ℝ} (hw : 0 < width) (amp : ℝ)
    (center : EuclideanSpace ℝ (Fin 2)) :
    Integrable (singleGaussianFlux amp width center) volume := by
  have hb : 0 < ((Real.pi * width : ℝ) : ℂ).re := by
    simpa using mul_pos Real.pi_pos hw
  have hC := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin 2)) (b := ((Real.pi * width : ℝ) : ℂ)) hb 0 0
  have hre : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-Real.pi * width * ‖v‖ ^ 2)) volume := by
    refine (Complex.reCLM.integrable_comp hC).congr (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp [Function.comp]
    have hcast :
        -((Real.pi * width : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
            0 * ↑⟪(0 : EuclideanSpace ℝ (Fin 2)), v⟫ =
          ((-Real.pi * width * ‖v‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.exp_ofReal_re]
  exact (hre.comp_sub_right center).const_mul amp

/-- For `0 < width`, `singleGaussianFlux amp width center` belongs to $L^1(\mathbb{R}^2)$. -/
theorem memLp_singleGaussianFlux_one {width : ℝ} (hw : 0 < width) (amp : ℝ)
    (center : EuclideanSpace ℝ (Fin 2)) :
    MemLp (singleGaussianFlux amp width center) 1 volume :=
  memLp_one_iff_integrable.mpr (integrable_singleGaussianFlux hw amp center)

/-- For `0 < w₁` and `0 < w₂`, `doubleGaussianFlux a₁ w₁ c₁ a₂ w₂ c₂` is Lebesgue integrable on
$\mathbb{R}^2$. -/
theorem integrable_doubleGaussianFlux {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (a₁ : ℝ) (c₁ : EuclideanSpace ℝ (Fin 2)) (a₂ : ℝ) (c₂ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (doubleGaussianFlux a₁ w₁ c₁ a₂ w₂ c₂) volume :=
  (integrable_singleGaussianFlux hw₁ a₁ c₁).add (integrable_singleGaussianFlux hw₂ a₂ c₂)

/-- For `0 < w₁` and `0 < w₂`, `doubleGaussianFlux a₁ w₁ c₁ a₂ w₂ c₂` belongs to
$L^1(\mathbb{R}^2)$. -/
theorem memLp_doubleGaussianFlux_one {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (a₁ : ℝ) (c₁ : EuclideanSpace ℝ (Fin 2)) (a₂ : ℝ) (c₂ : EuclideanSpace ℝ (Fin 2)) :
    MemLp (doubleGaussianFlux a₁ w₁ c₁ a₂ w₂ c₂) 1 volume :=
  memLp_one_iff_integrable.mpr (integrable_doubleGaussianFlux hw₁ hw₂ a₁ c₁ a₂ c₂)

/-- Exact total photon-flux integral of `singleGaussianFlux amp width center` over $\mathbb{R}^2$
for `0 < width`. -/
theorem integral_singleGaussianFlux {width : ℝ} (hw : 0 < width) (amp : ℝ)
    (center : EuclideanSpace ℝ (Fin 2)) :
    ∫ u, singleGaussianFlux amp width center u = amp / width := by
  simp only [singleGaussianFlux_apply]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun v : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-Real.pi * width * ‖v‖ ^ 2)) center]
  have hexp : (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-Real.pi * width * ‖v‖ ^ 2)) =
      fun v ↦ Real.exp (-(Real.pi * width) * ‖v‖ ^ 2) := by
    ext v; ring_nf
  rw [hexp, GaussianFourier.integral_rexp_neg_mul_sq_norm (mul_pos Real.pi_pos hw)]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [hfin]
  norm_num
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hw_ne : width ≠ 0 := hw.ne'
  field_simp [hpi, hw_ne]

/-- The $L^1(\mathbb{R}^2; \mathbb{R})$ element representing a single-Gaussian solar flare source
with `0 < width`. -/
def singleGaussianFluxLp (amp : ℝ) {width : ℝ} (hw : 0 < width)
    (center : EuclideanSpace ℝ (Fin 2)) :
    Lp (α := EuclideanSpace ℝ (Fin 2)) ℝ 1 :=
  (memLp_singleGaussianFlux_one hw amp center).toLp (singleGaussianFlux amp width center)

/-- The $L^1(\mathbb{R}^2; \mathbb{R})$ element representing a double-Gaussian solar flare source
with `0 < w₁` and `0 < w₂`. -/
def doubleGaussianFluxLp (a₁ : ℝ) {w₁ : ℝ} (hw₁ : 0 < w₁) (c₁ : EuclideanSpace ℝ (Fin 2))
    (a₂ : ℝ) {w₂ : ℝ} (hw₂ : 0 < w₂) (c₂ : EuclideanSpace ℝ (Fin 2)) :
    Lp (α := EuclideanSpace ℝ (Fin 2)) ℝ 1 :=
  (memLp_doubleGaussianFlux_one hw₁ hw₂ a₁ c₁ a₂ c₂).toLp
    (doubleGaussianFlux a₁ w₁ c₁ a₂ w₂ c₂)

/-- Exact $L^1(\mathbb{R}^2)$ norm of `singleGaussianFluxLp amp hw center`:
$\lVert f \rVert_{L^1} = |a| / w$. -/
theorem norm_singleGaussianFluxLp (amp : ℝ) {width : ℝ} (hw : 0 < width)
    (center : EuclideanSpace ℝ (Fin 2)) :
    ‖singleGaussianFluxLp amp hw center‖ = |amp| / width := by
  rw [singleGaussianFluxLp, L1.norm_eq_integral_norm]
  have hae : (fun u ↦ ‖((memLp_singleGaussianFlux_one hw amp center).toLp
      (singleGaussianFlux amp width center) : EuclideanSpace ℝ (Fin 2) → ℝ) u‖) =ᵐ[volume]
      singleGaussianFlux |amp| width center := by
    filter_upwards [(memLp_singleGaussianFlux_one hw amp center).coeFn_toLp] with u hu
    rw [hu, singleGaussianFlux_apply, singleGaussianFlux_apply, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [integral_congr_ae hae, integral_singleGaussianFlux hw |amp| center]

/-- When `0 < amp` and `0 < width`, the $L^1(\mathbb{R}^2)$ norm of `singleGaussianFluxLp` is
strictly positive. -/
theorem norm_singleGaussianFluxLp_pos {amp width : ℝ} (hamp : 0 < amp) (hw : 0 < width)
    (center : EuclideanSpace ℝ (Fin 2)) :
    0 < ‖singleGaussianFluxLp amp hw center‖ := by
  rw [norm_singleGaussianFluxLp amp hw center, abs_of_pos hamp]
  exact div_pos hamp hw

/-- Exact $L^1(\mathbb{R}^2)$ norm of `doubleGaussianFluxLp` for nonnegative component amplitudes
`0 ≤ a₁` and `0 ≤ a₂`. -/
theorem norm_doubleGaussianFluxLp_of_nonneg {a₁ a₂ w₁ w₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖doubleGaussianFluxLp a₁ hw₁ c₁ a₂ hw₂ c₂‖ = a₁ / w₁ + a₂ / w₂ := by
  rw [doubleGaussianFluxLp, L1.norm_eq_integral_norm]
  have hae : (fun u ↦ ‖((memLp_doubleGaussianFlux_one hw₁ hw₂ a₁ c₁ a₂ c₂).toLp
      (doubleGaussianFlux a₁ w₁ c₁ a₂ w₂ c₂) : EuclideanSpace ℝ (Fin 2) → ℝ) u‖) =ᵐ[volume]
      doubleGaussianFlux a₁ w₁ c₁ a₂ w₂ c₂ := by
    filter_upwards [(memLp_doubleGaussianFlux_one hw₁ hw₂ a₁ c₁ a₂ c₂).coeFn_toLp] with u hu
    rw [hu, Real.norm_of_nonneg (doubleGaussianFlux_nonneg ha₁ ha₂ w₁ c₁ w₂ c₂ u)]
  rw [integral_congr_ae hae, doubleGaussianFlux_def,
    integral_add (integrable_singleGaussianFlux hw₁ a₁ c₁)
      (integrable_singleGaussianFlux hw₂ a₂ c₂),
    integral_singleGaussianFlux hw₁ a₁ c₁, integral_singleGaussianFlux hw₂ a₂ c₂]

/-- When `0 < a₁`, `0 ≤ a₂`, `0 < w₁`, and `0 < w₂`, the $L^1(\mathbb{R}^2)$ norm of
`doubleGaussianFluxLp` is strictly positive. -/
theorem norm_doubleGaussianFluxLp_pos {a₁ a₂ w₁ w₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) :
    0 < ‖doubleGaussianFluxLp a₁ hw₁ c₁ a₂ hw₂ c₂‖ := by
  rw [norm_doubleGaussianFluxLp_of_nonneg ha₁.le ha₂ hw₁ hw₂ c₁ c₂]
  exact add_pos_of_pos_of_nonneg (div_pos ha₁ hw₁) (div_nonneg ha₂ hw₂.le)

/-- Exact two-dimensional Fourier visibility of a centered single-Gaussian solar flare source
(`center = 0`, `0 < width`):
$\mathcal{F}(a e^{-\pi w \lVert \cdot \rVert^2})(\xi) = (a / w) e^{-\pi \lVert \xi \rVert^2 / w}$.
In particular, its Fourier visibilities are purely real and strictly positive when `0 < amp`. -/
theorem fourier_singleGaussianFlux_zero (amp : ℝ) {width : ℝ} (hw : 0 < width)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (fun u : EuclideanSpace ℝ (Fin 2) ↦ (singleGaussianFlux amp width 0 u : ℂ)) ξ =
      ((amp / width : ℝ) : ℂ) * Complex.exp (-Real.pi / width * ‖ξ‖ ^ 2) := by
  have hfun : (fun u : EuclideanSpace ℝ (Fin 2) ↦ (singleGaussianFlux amp width 0 u : ℂ)) =
      (amp : ℂ) • fun u : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-((Real.pi * width : ℝ) : ℂ) * ‖u‖ ^ 2) := by
    ext u
    simp only [singleGaussianFlux_apply, sub_zero, Complex.ofReal_mul, Complex.ofReal_exp,
      Pi.smul_apply, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [hfun]
  have hsmul : 𝓕 ((amp : ℂ) • fun u : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-((Real.pi * width : ℝ) : ℂ) * ‖u‖ ^ 2)) ξ =
      (amp : ℂ) * 𝓕 (fun u : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-((Real.pi * width : ℝ) : ℂ) * ‖u‖ ^ 2)) ξ := by
    have h := congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume
      (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun u : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-((Real.pi * width : ℝ) : ℂ) * ‖u‖ ^ 2)) (amp : ℂ)) ξ
    simpa [Real.fourier_eq, VectorFourier.fourierIntegral] using h
  rw [hsmul, fourier_gaussian_innerProductSpace (b := ((Real.pi * width : ℝ) : ℂ))
    (by simpa using mul_pos Real.pi_pos hw) ξ]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [hfin]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hwC : (width : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have hexp_exp : ((2 : ℕ) : ℂ) / 2 = 1 := by norm_num
  rw [hexp_exp, Complex.cpow_one]
  push_cast
  rw [← mul_assoc]
  congr 1
  · field_simp [hpi, hwC]
  · congr 1
    field_simp [hpi, hwC]

/-- Exact two-dimensional Fourier visibility of a general shifted single-Gaussian solar flare
source centered at `center` with `0 < width`, acquiring the spatial phase factor
$\exp(-2\pi i \langle c, \xi \rangle)$. -/
theorem fourier_singleGaussianFlux (amp : ℝ) {width : ℝ} (hw : 0 < width)
    (center ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (fun u : EuclideanSpace ℝ (Fin 2) ↦ (singleGaussianFlux amp width center u : ℂ)) ξ =
      Complex.exp (↑(-2 * Real.pi * ⟪center, ξ⟫) * Complex.I) *
        (((amp / width : ℝ) : ℂ) * Complex.exp (-Real.pi / width * ‖ξ‖ ^ 2)) := by
  have hshift : (fun u : EuclideanSpace ℝ (Fin 2) ↦ (singleGaussianFlux amp width center u : ℂ)) =
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ (singleGaussianFlux amp width 0 u : ℂ)) ∘
        fun u ↦ u + (-center) := by
    ext u
    simp [Function.comp, singleGaussianFlux_apply, sub_eq_add_neg]
  rw [hshift]
  have hcomp := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ (EuclideanSpace ℝ (Fin 2)))
    (fun u : EuclideanSpace ℝ (Fin 2) ↦ (singleGaussianFlux amp width 0 u : ℂ)) (-center)) ξ
  change VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ (EuclideanSpace ℝ (Fin 2)))
      ((fun u ↦ (singleGaussianFlux amp width 0 u : ℂ)) ∘ fun u ↦ u + -center) ξ = _
  rw [hcomp]
  change (Real.fourierChar (innerₗ (EuclideanSpace ℝ (Fin 2)) (-center) ξ)) •
      𝓕 (fun u : EuclideanSpace ℝ (Fin 2) ↦ (singleGaussianFlux amp width 0 u : ℂ)) ξ = _
  rw [fourier_singleGaussianFlux_zero amp hw ξ, Circle.smul_def, smul_eq_mul,
    Real.fourierChar_apply]
  congr 2
  simp

/-- Evaluation of `stixRealFluxFourierCLM` on `singleGaussianFluxLp amp hw 0` yields the exact
Gaussian visibility profile. -/
theorem stixRealFluxFourierCLM_singleGaussianFluxLp_zero (amp : ℝ) {width : ℝ} (hw : 0 < width)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    stixRealFluxFourierCLM (singleGaussianFluxLp amp hw 0) ξ =
      ((amp / width : ℝ) : ℂ) * Complex.exp (-Real.pi / width * ‖ξ‖ ^ 2) := by
  rw [singleGaussianFluxLp, stixRealFluxFourierCLM_toLp (memLp_singleGaussianFlux_one hw amp 0) ξ,
    fourier_singleGaussianFlux_zero amp hw ξ]

/-- Every Fourier visibility of a centered single-Gaussian flare source with nonzero amplitude is
strictly nonzero at all spatial frequencies $\xi \in \mathbb{R}^2$. -/
theorem stixRealFluxFourierCLM_singleGaussianFluxLp_zero_ne_zero {amp width : ℝ}
    (hamp : amp ≠ 0) (hw : 0 < width) (ξ : EuclideanSpace ℝ (Fin 2)) :
    stixRealFluxFourierCLM (singleGaussianFluxLp amp hw 0) ξ ≠ 0 := by
  rw [stixRealFluxFourierCLM_singleGaussianFluxLp_zero amp hw ξ]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hamp hw.ne'))
    (Complex.exp_ne_zero _)

/-- Exact two-dimensional Fourier visibility of a general shifted double-Gaussian solar flare
source `doubleGaussianFlux a₁ w₁ c₁ a₂ w₂ c₂` (`0 < w₁`, `0 < w₂`), obtained by linearity from
`fourier_singleGaussianFlux`. -/
theorem fourier_doubleGaussianFlux (a₁ : ℝ) {w₁ : ℝ} (hw₁ : 0 < w₁)
    (c₁ : EuclideanSpace ℝ (Fin 2)) (a₂ : ℝ) {w₂ : ℝ} (hw₂ : 0 < w₂)
    (c₂ ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (doubleGaussianFlux a₁ w₁ c₁ a₂ w₂ c₂ u : ℂ)) ξ =
      Complex.exp (↑(-2 * Real.pi * ⟪c₁, ξ⟫) * Complex.I) *
          (((a₁ / w₁ : ℝ) : ℂ) * Complex.exp (-Real.pi / w₁ * ‖ξ‖ ^ 2)) +
        Complex.exp (↑(-2 * Real.pi * ⟪c₂, ξ⟫) * Complex.I) *
          (((a₂ / w₂ : ℝ) : ℂ) * Complex.exp (-Real.pi / w₂ * ‖ξ‖ ^ 2)) := by
  have hfun : (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (doubleGaussianFlux a₁ w₁ c₁ a₂ w₂ c₂ u : ℂ)) =
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ (singleGaussianFlux a₁ w₁ c₁ u : ℂ)) +
        fun u : EuclideanSpace ℝ (Fin 2) ↦ (singleGaussianFlux a₂ w₂ c₂ u : ℂ) := by
    ext u
    simp only [doubleGaussianFlux_apply, Complex.ofReal_add, Pi.add_apply]
  have hint₁ : Integrable
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ (singleGaussianFlux a₁ w₁ c₁ u : ℂ)) volume :=
    (integrable_singleGaussianFlux hw₁ a₁ c₁).ofReal
  have hint₂ : Integrable
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ (singleGaussianFlux a₂ w₂ c₂ u : ℂ)) volume :=
    (integrable_singleGaussianFlux hw₂ a₂ c₂).ofReal
  rw [hfun]
  have hadd := congrFun (VectorFourier.fourierIntegral_add
    (L := innerₗ (EuclideanSpace ℝ (Fin 2)))
    Real.continuous_fourierChar continuous_inner hint₁ hint₂) ξ
  change VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ (EuclideanSpace ℝ (Fin 2)))
      ((fun u : EuclideanSpace ℝ (Fin 2) ↦ (singleGaussianFlux a₁ w₁ c₁ u : ℂ)) +
        fun u : EuclideanSpace ℝ (Fin 2) ↦ (singleGaussianFlux a₂ w₂ c₂ u : ℂ)) ξ = _
  rw [hadd, Pi.add_apply]
  change 𝓕 (fun u : EuclideanSpace ℝ (Fin 2) ↦ (singleGaussianFlux a₁ w₁ c₁ u : ℂ)) ξ +
      𝓕 (fun u : EuclideanSpace ℝ (Fin 2) ↦ (singleGaussianFlux a₂ w₂ c₂ u : ℂ)) ξ = _
  rw [fourier_singleGaussianFlux a₁ hw₁ c₁ ξ, fourier_singleGaussianFlux a₂ hw₂ c₂ ξ]

/-- Evaluation of `stixRealFluxFourierCLM` on `doubleGaussianFluxLp a₁ hw₁ c₁ a₂ hw₂ c₂` yields
the exact closed-form double-Gaussian visibility sum. -/
theorem stixRealFluxFourierCLM_doubleGaussianFluxLp (a₁ : ℝ) {w₁ : ℝ} (hw₁ : 0 < w₁)
    (c₁ : EuclideanSpace ℝ (Fin 2)) (a₂ : ℝ) {w₂ : ℝ} (hw₂ : 0 < w₂)
    (c₂ ξ : EuclideanSpace ℝ (Fin 2)) :
    stixRealFluxFourierCLM (doubleGaussianFluxLp a₁ hw₁ c₁ a₂ hw₂ c₂) ξ =
      Complex.exp (↑(-2 * Real.pi * ⟪c₁, ξ⟫) * Complex.I) *
          (((a₁ / w₁ : ℝ) : ℂ) * Complex.exp (-Real.pi / w₁ * ‖ξ‖ ^ 2)) +
        Complex.exp (↑(-2 * Real.pi * ⟪c₂, ξ⟫) * Complex.I) *
          (((a₂ / w₂ : ℝ) : ℂ) * Complex.exp (-Real.pi / w₂ * ‖ξ‖ ^ 2)) := by
  rw [doubleGaussianFluxLp,
    stixRealFluxFourierCLM_toLp (memLp_doubleGaussianFlux_one hw₁ hw₂ a₁ c₁ a₂ c₂) ξ,
    fourier_doubleGaussianFlux a₁ hw₁ c₁ a₂ hw₂ c₂ ξ]

/-! ### 3. Planar Fibonacci Frequency Nodes -/

/-- The golden ratio $\varphi = (1 + \sqrt{5}) / 2$ governing the azimuthal golden-angle increment
of planar Fibonacci frequency nodes. -/
def goldenRatioVal : ℝ :=
  (1 + Real.sqrt 5) / 2

/-- Unfolding identity for `goldenRatioVal`. -/
theorem goldenRatioVal_def : goldenRatioVal = (1 + Real.sqrt 5) / 2 := by
  rfl

/-- Compatibility between `goldenRatioVal` and `Real.goldenRatio`. -/
theorem goldenRatioVal_eq_goldenRatio : goldenRatioVal = Real.goldenRatio := by
  rfl

/-- Strict positivity of `goldenRatioVal`. -/
theorem goldenRatioVal_pos : 0 < goldenRatioVal :=
  Real.goldenRatio_pos

/-- The golden ratio satisfies `1 < goldenRatioVal`. -/
theorem one_lt_goldenRatioVal : 1 < goldenRatioVal :=
  Real.one_lt_goldenRatio

/-- Defining quadratic identity `goldenRatioVal ^ 2 = goldenRatioVal + 1`. -/
theorem goldenRatioVal_sq : goldenRatioVal ^ 2 = goldenRatioVal + 1 :=
  Real.goldenRatio_sq

/-- The `i`-th planar Fibonacci frequency node on the disk of radius `R` among `N` total nodes,
given in polar coordinates by radius $R \sqrt{(i + 1) / N}$ and golden-angle azimuth
$2\pi (i + 1) / \varphi^2$. -/
def fibonacciNode (R : ℝ) (N : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![R * Real.sqrt (((i : ℝ) + 1) / (N : ℝ)) *
        Real.cos (2 * Real.pi * ((i : ℝ) + 1) / goldenRatioVal ^ 2),
      R * Real.sqrt (((i : ℝ) + 1) / (N : ℝ)) *
        Real.sin (2 * Real.pi * ((i : ℝ) + 1) / goldenRatioVal ^ 2)]

/-- Unfolding identity for `fibonacciNode`. -/
theorem fibonacciNode_def (R : ℝ) (N : ℕ) (i : Fin N) :
    fibonacciNode R N i =
      WithLp.toLp 2
        ![R * Real.sqrt (((i : ℝ) + 1) / (N : ℝ)) *
            Real.cos (2 * Real.pi * ((i : ℝ) + 1) / goldenRatioVal ^ 2),
          R * Real.sqrt (((i : ℝ) + 1) / (N : ℝ)) *
            Real.sin (2 * Real.pi * ((i : ℝ) + 1) / goldenRatioVal ^ 2)] := by
  rfl

/-- First Cartesian coordinate of `fibonacciNode R N i`. -/
@[simp, grind =]
theorem fibonacciNode_apply_zero (R : ℝ) (N : ℕ) (i : Fin N) :
    fibonacciNode R N i 0 =
      R * Real.sqrt (((i : ℝ) + 1) / (N : ℝ)) *
        Real.cos (2 * Real.pi * ((i : ℝ) + 1) / goldenRatioVal ^ 2) := by
  rfl

/-- Second Cartesian coordinate of `fibonacciNode R N i`. -/
@[simp, grind =]
theorem fibonacciNode_apply_one (R : ℝ) (N : ℕ) (i : Fin N) :
    fibonacciNode R N i 1 =
      R * Real.sqrt (((i : ℝ) + 1) / (N : ℝ)) *
        Real.sin (2 * Real.pi * ((i : ℝ) + 1) / goldenRatioVal ^ 2) := by
  rfl

/-- Exact squared Euclidean norm of `fibonacciNode R N i`:
$\lVert \xi_i \rVert^2 = R^2 (i + 1) / N$. -/
@[simp]
theorem norm_sq_fibonacciNode (R : ℝ) (N : ℕ) (i : Fin N) :
    ‖fibonacciNode R N i‖ ^ 2 = R ^ 2 * (((i : ℝ) + 1) / (N : ℝ)) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, fibonacciNode_apply_zero,
    fibonacciNode_apply_one]
  set r := Real.sqrt (((i : ℝ) + 1) / (N : ℝ))
  set θ := 2 * Real.pi * ((i : ℝ) + 1) / goldenRatioVal ^ 2
  have htrig : (R * r * Real.cos θ) ^ 2 + (R * r * Real.sin θ) ^ 2 =
      R ^ 2 * r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
  rw [htrig, Real.cos_sq_add_sin_sq, mul_one]
  congr 1
  exact Real.sq_sqrt (by positivity)

/-- Exact Euclidean norm of `fibonacciNode R N i`. -/
theorem norm_fibonacciNode (R : ℝ) (N : ℕ) (i : Fin N) :
    ‖fibonacciNode R N i‖ = |R| * Real.sqrt (((i : ℝ) + 1) / (N : ℝ)) := by
  have hrhs_nonneg : 0 ≤ |R| * Real.sqrt (((i : ℝ) + 1) / (N : ℝ)) := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) hrhs_nonneg, norm_sq_fibonacciNode, mul_pow, sq_abs,
    Real.sq_sqrt (by positivity)]

/-- Every planar Fibonacci node on a disk of nonnegative radius `R` lies within Euclidean distance
`R` of the origin. -/
theorem norm_fibonacciNode_le {R : ℝ} (hR : 0 ≤ R) (N : ℕ) (i : Fin N) :
    ‖fibonacciNode R N i‖ ≤ R := by
  rw [← sq_le_sq₀ (norm_nonneg _) hR, norm_sq_fibonacciNode]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hi_le : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hdiv_le : ((i : ℝ) + 1) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hi_le
  calc
    R ^ 2 * (((i : ℝ) + 1) / (N : ℝ)) ≤ R ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hdiv_le (sq_nonneg R)
    _ = R ^ 2 := mul_one _

/-- For `R ≠ 0`, every planar Fibonacci node is strictly separated from the origin. -/
theorem norm_fibonacciNode_pos {R : ℝ} (hR : R ≠ 0) (N : ℕ) (i : Fin N) :
    0 < ‖fibonacciNode R N i‖ := by
  rw [norm_fibonacciNode]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  exact mul_pos (abs_pos.mpr hR) (Real.sqrt_pos.mpr (div_pos (by positivity) hN_pos))

/-- For any nonzero radius `R ≠ 0` and any node count `N : ℕ`, the planar Fibonacci node map
`fibonacciNode R N : Fin N → EuclideanSpace ℝ (Fin 2)` is unconditionally injective. -/
theorem injective_fibonacciNode {R : ℝ} (hR : R ≠ 0) (N : ℕ) :
    Function.Injective (fibonacciNode R N) := by
  intro i j hij
  have hsq : ‖fibonacciNode R N i‖ ^ 2 = ‖fibonacciNode R N j‖ ^ 2 :=
    congrArg (fun v ↦ ‖v‖ ^ 2) hij
  rw [norm_sq_fibonacciNode, norm_sq_fibonacciNode] at hsq
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  have hdiv : ((i : ℝ) + 1) / (N : ℝ) = ((j : ℝ) + 1) / (N : ℝ) :=
    mul_left_cancel₀ hR2 hsq
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt i.isLt).ne'
  have hadd : (i : ℝ) + 1 = (j : ℝ) + 1 := (div_left_inj₀ hN_ne).mp hdiv
  have hcast : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := add_right_cancel hadd
  exact Fin.ext (Nat.cast_injective hcast)

/-- The finite set $\Xi = \{\xi_i\}_{i=1}^N \subset \mathbb{R}^2$ of planar Fibonacci frequency
nodes on the disk of radius `R`. -/
def fibonacciFinset (R : ℝ) (N : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image (fibonacciNode R N)

/-- Unfolding identity for `fibonacciFinset`. -/
theorem fibonacciFinset_def (R : ℝ) (N : ℕ) :
    fibonacciFinset R N = Finset.univ.image (fibonacciNode R N) := by
  rfl

/-- Membership characterization for `fibonacciFinset R N`. -/
@[simp, grind =]
theorem mem_fibonacciFinset (R : ℝ) (N : ℕ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ξ ∈ fibonacciFinset R N ↔ ∃ i : Fin N, fibonacciNode R N i = ξ := by
  simp [fibonacciFinset]

/-- For `R ≠ 0`, `fibonacciFinset R N` has exact cardinality `N` (zero node collisions). -/
theorem card_fibonacciFinset {R : ℝ} (hR : R ≠ 0) (N : ℕ) :
    (fibonacciFinset R N).card = N := by
  rw [fibonacciFinset, Finset.card_image_of_injective _ (injective_fibonacciNode hR N),
    Finset.card_fin]

/-- The 400-node STIX Fibonacci sampling set on the unit frequency disk has exact cardinality
`400`. -/
@[simp]
theorem card_fibonacciFinset_400 : (fibonacciFinset 1 400).card = 400 :=
  card_fibonacciFinset one_ne_zero 400

/-- Every node in `fibonacciFinset R N` with `0 ≤ R` lies inside the closed Euclidean disk of
radius `R` centered at the origin. -/
theorem fibonacciFinset_subset_closedBall {R : ℝ} (hR : 0 ≤ R) (N : ℕ) :
    (fibonacciFinset R N : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 R := by
  intro ξ hξ
  rcases (mem_fibonacciFinset R N ξ).mp hξ with ⟨i, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_fibonacciNode_le hR N i

/-! ### 4. Quantitative Visibility-Fitting Metrics ($\chi^2$, $\mathrm{RMSE}$, $\mathrm{MRE}$) -/

section Metrics

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F]

/-- The $\chi^2$ visibility-fitting metric
$\chi^2(y, y_{\mathrm{pred}}, \sigma) = \frac{1}{N} \sum_{i \in \iota}
\frac{\lVert y_i - y_{\mathrm{pred}, i} \rVert}{\sigma_i^2}$
weighting pointwise visibility residuals by squared measurement uncertainties $\sigma_i^2$. -/
def chiSquaredMetric (y yPred : ι → F) (σ : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖y i - yPred i‖ / (σ i) ^ 2

/-- Unfolding identity for `chiSquaredMetric`. -/
theorem chiSquaredMetric_def (y yPred : ι → F) (σ : ι → ℝ) :
    chiSquaredMetric y yPred σ = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖y i - yPred i‖ / (σ i) ^ 2 := by
  rfl

/-- The root mean squared error ($\mathrm{RMSE}$) visibility-fitting metric
$\mathrm{RMSE}(y, y_{\mathrm{pred}}) =
\sqrt{\frac{1}{N} \sum_{i \in \iota} \lVert y_i - y_{\mathrm{pred}, i} \rVert^2}$. -/
def rmseMetric (y yPred : ι → F) : ℝ :=
  Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖y i - yPred i‖ ^ 2)

/-- Unfolding identity for `rmseMetric`. -/
theorem rmseMetric_def (y yPred : ι → F) :
    rmseMetric y yPred = Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖y i - yPred i‖ ^ 2) := by
  rfl

/-- The mean relative error ($\mathrm{MRE}$) visibility-fitting metric
$\mathrm{MRE}(y, y_{\mathrm{pred}}) = \frac{1}{N} \sum_{i \in \iota}
\frac{\lVert y_i - y_{\mathrm{pred}, i} \rVert}{\lVert y_i \rVert}$. -/
def mreMetric (y yPred : ι → F) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖y i - yPred i‖ / ‖y i‖

/-- Unfolding identity for `mreMetric`. -/
theorem mreMetric_def (y yPred : ι → F) :
    mreMetric y yPred = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖y i - yPred i‖ / ‖y i‖ := by
  rfl

/-- Zero self-residual identity for `chiSquaredMetric`. -/
@[simp]
theorem chiSquaredMetric_self (y : ι → F) (σ : ι → ℝ) :
    chiSquaredMetric y y σ = 0 := by
  simp [chiSquaredMetric]

/-- Zero self-residual identity for `rmseMetric`. -/
@[simp]
theorem rmseMetric_self (y : ι → F) :
    rmseMetric y y = 0 := by
  simp [rmseMetric]

/-- Zero self-residual identity for `mreMetric`. -/
@[simp]
theorem mreMetric_self (y : ι → F) :
    mreMetric y y = 0 := by
  simp [mreMetric]

/-- Symmetry of `chiSquaredMetric` in `y` and `yPred`. -/
theorem chiSquaredMetric_comm (y yPred : ι → F) (σ : ι → ℝ) :
    chiSquaredMetric y yPred σ = chiSquaredMetric yPred y σ := by
  simp only [chiSquaredMetric, norm_sub_rev]

/-- Symmetry of `rmseMetric` in `y` and `yPred`. -/
theorem rmseMetric_comm (y yPred : ι → F) :
    rmseMetric y yPred = rmseMetric yPred y := by
  simp only [rmseMetric, norm_sub_rev]

/-- Nonnegativity of `chiSquaredMetric`. -/
theorem chiSquaredMetric_nonneg (y yPred : ι → F) (σ : ι → ℝ) :
    0 ≤ chiSquaredMetric y yPred σ := by
  unfold chiSquaredMetric
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (norm_nonneg _) (sq_nonneg _))

/-- Nonnegativity of `rmseMetric`. -/
theorem rmseMetric_nonneg (y yPred : ι → F) :
    0 ≤ rmseMetric y yPred :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `mreMetric`. -/
theorem mreMetric_nonneg (y yPred : ι → F) :
    0 ≤ mreMetric y yPred := by
  unfold mreMetric
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))

/-- On a nonempty node index type with nonzero uncertainties `∀ i, σ i ≠ 0`, `chiSquaredMetric`
vanishes if and only if the predicted and reference visibilities coincide identically. -/
theorem chiSquaredMetric_eq_zero_iff [Nonempty ι] {y yPred : ι → F} {σ : ι → ℝ}
    (hσ : ∀ i, σ i ≠ 0) :
    chiSquaredMetric y yPred σ = 0 ↔ y = yPred := by
  constructor
  · intro h
    unfold chiSquaredMetric at h
    have hcard : (Fintype.card ι : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hsum : ∑ i, ‖y i - yPred i‖ / (σ i) ^ 2 = 0 :=
      (mul_eq_zero.mp h).resolve_left hcard
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ div_nonneg (norm_nonneg _) (sq_nonneg _))).mp hsum
    ext i
    have hi := hall i (Finset.mem_univ i)
    have hσ2 : (σ i) ^ 2 ≠ 0 := pow_ne_zero 2 (hσ i)
    have hnorm : ‖y i - yPred i‖ = 0 := (div_eq_zero_iff.mp hi).resolve_right hσ2
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl
    exact chiSquaredMetric_self y σ

/-- On a nonempty node index type, `rmseMetric` vanishes if and only if the predicted and
reference visibilities coincide identically. -/
theorem rmseMetric_eq_zero_iff [Nonempty ι] {y yPred : ι → F} :
    rmseMetric y yPred = 0 ↔ y = yPred := by
  constructor
  · intro h
    unfold rmseMetric at h
    have hnonneg : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖y i - yPred i‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have hprod : (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖y i - yPred i‖ ^ 2 = 0 :=
      (Real.sqrt_eq_zero hnonneg).mp h
    have hcard : (Fintype.card ι : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hsum : ∑ i, ‖y i - yPred i‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hprod).resolve_left hcard
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hsum
    ext i
    have hi := sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
    exact sub_eq_zero.mp (norm_eq_zero.mp hi)
  · rintro rfl
    exact rmseMetric_self y

/-- On a nonempty node index type with nonzero reference visibilities `∀ i, y i ≠ 0`, `mreMetric`
vanishes if and only if the predicted and reference visibilities coincide identically. -/
theorem mreMetric_eq_zero_iff [Nonempty ι] {y yPred : ι → F} (hy : ∀ i, y i ≠ 0) :
    mreMetric y yPred = 0 ↔ y = yPred := by
  constructor
  · intro h
    unfold mreMetric at h
    have hcard : (Fintype.card ι : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hsum : ∑ i, ‖y i - yPred i‖ / ‖y i‖ = 0 :=
      (mul_eq_zero.mp h).resolve_left hcard
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsum
    ext i
    have hi := hall i (Finset.mem_univ i)
    have hyn : ‖y i‖ ≠ 0 := norm_ne_zero_iff.mpr (hy i)
    have hnorm : ‖y i - yPred i‖ = 0 := (div_eq_zero_iff.mp hi).resolve_right hyn
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl
    exact mreMetric_self y

/-- Uniform pointwise residual control `∀ i, ‖y i - yPred i‖ ≤ τ` with `0 ≤ τ` propagates directly
to `rmseMetric y yPred ≤ τ`. -/
theorem rmseMetric_le_of_forall_norm_sub_le {y yPred : ι → F} {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ i, ‖y i - yPred i‖ ≤ τ) :
    rmseMetric y yPred ≤ τ := by
  unfold rmseMetric
  refine Real.sqrt_le_left hτ |>.mpr ?_
  by_cases hcard : Fintype.card ι = 0
  · simp only [hcard, CharP.cast_eq_zero, inv_zero, zero_mul]
    exact sq_nonneg τ
  · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hsum : ∑ i : ι, ‖y i - yPred i‖ ^ 2 ≤ ∑ _i : ι, τ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    calc
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖y i - yPred i‖ ^ 2 ≤
          (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * τ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
      _ = τ ^ 2 := inv_mul_cancel_left₀ hpos.ne' (τ ^ 2)

/-- Uniform pointwise residual control `∀ i, ‖y i - yPred i‖ ≤ τ` bounds `chiSquaredMetric` by `τ`
times the mean inverse-variance weight. -/
theorem chiSquaredMetric_le_of_forall_norm_sub_le {y yPred : ι → F} {σ : ι → ℝ} {τ : ℝ}
    (h : ∀ i, ‖y i - yPred i‖ ≤ τ) :
    chiSquaredMetric y yPred σ ≤ τ * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, 1 / (σ i) ^ 2) := by
  unfold chiSquaredMetric
  rw [mul_left_comm, Finset.mul_sum Finset.univ _ τ]
  apply mul_le_mul_of_nonneg_left
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (h i) (sq_nonneg (σ i))
  · positivity

/-- Uniform pointwise residual control `∀ i, ‖y i - yPred i‖ ≤ τ` bounds `mreMetric` by `τ` times
the mean inverse reference-visibility amplitude. -/
theorem mreMetric_le_of_forall_norm_sub_le {y yPred : ι → F} {τ : ℝ}
    (h : ∀ i, ‖y i - yPred i‖ ≤ τ) :
    mreMetric y yPred ≤ τ * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, 1 / ‖y i‖) := by
  unfold mreMetric
  rw [mul_left_comm, Finset.mul_sum Finset.univ _ τ]
  apply mul_le_mul_of_nonneg_left
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (h i) (norm_nonneg (y i))
  · positivity

end Metrics

/-! ### 5. End-to-End STIX Visibility Error Bounds on Frequency Grids -/

/-- Pointwise STIX visibility residual bound: for any true and reconstructed real photon-flux
distributions $x, x_{\mathrm{recon}} \in L^1(\mathbb{R}^2; \mathbb{R})$ and any spatial frequency
$\xi \in \mathbb{R}^2$, the visibility discrepancy is bounded by the $L^1$ reconstruction error
$\lVert x - x_{\mathrm{recon}} \rVert_{L^1}$. -/
theorem norm_stixRealFluxFourierCLM_sub_le
    (x xRecon : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖stixRealFluxFourierCLM x ξ - stixRealFluxFourierCLM xRecon ξ‖ ≤ ‖x - xRecon‖ := by
  change ‖(stixRealFluxFourierCLM x - stixRealFluxFourierCLM xRecon) ξ‖ ≤ ‖x - xRecon‖
  rw [← map_sub]
  calc
    ‖stixRealFluxFourierCLM (x - xRecon) ξ‖ ≤ ‖stixRealFluxFourierCLM (x - xRecon)‖ :=
      BoundedContinuousFunction.norm_coe_le_norm _ ξ
    _ ≤ ‖stixRealFluxFourierCLM‖ * ‖x - xRecon‖ :=
      ContinuousLinearMap.le_opNorm stixRealFluxFourierCLM (x - xRecon)
    _ ≤ 1 * ‖x - xRecon‖ :=
      mul_le_mul_of_nonneg_right norm_stixRealFluxFourierCLM_le_one (norm_nonneg _)
    _ = ‖x - xRecon‖ := one_mul _

/-- For any finite frequency grid $\Xi = \{\xi_i\}_{i \in \iota} \subset \mathbb{R}^2$ (such as
planar Fibonacci nodes), the visibility $\mathrm{RMSE}$ between a true photon-flux source `x` and a
reconstructed flux `xRecon` is bounded directly by $\lVert x - x_{\mathrm{recon}} \rVert_{L^1}$. -/
theorem rmseMetric_stixRealFluxFourierCLM_le {ι : Type*} [Fintype ι]
    (x xRecon : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (ξ : ι → EuclideanSpace ℝ (Fin 2)) :
    rmseMetric (fun i ↦ stixRealFluxFourierCLM x (ξ i))
      (fun i ↦ stixRealFluxFourierCLM xRecon (ξ i)) ≤ ‖x - xRecon‖ :=
  rmseMetric_le_of_forall_norm_sub_le (norm_nonneg (x - xRecon)) fun i ↦
    norm_stixRealFluxFourierCLM_sub_le x xRecon (ξ i)

/-- On any positive-count Fibonacci frequency grid `fibonacciNode R N` (`0 < N`) and centered
single-Gaussian solar flare ground truth with nonzero amplitude, the $\mathrm{MRE}$ visibility
metric vanishes if and only if the predicted visibilities match the exact STIX visibilities at
every Fibonacci frequency node. -/
theorem mreMetric_stix_singleGaussian_fibonacci_eq_zero_iff {amp width : ℝ} (hamp : amp ≠ 0)
    (hw : 0 < width) (R : ℝ) {N : ℕ} [NeZero N] (yPred : Fin N → ℂ) :
    mreMetric
        (fun i : Fin N ↦
          stixRealFluxFourierCLM (singleGaussianFluxLp amp hw 0) (fibonacciNode R N i))
        yPred = 0 ↔
      (fun i : Fin N ↦
        stixRealFluxFourierCLM (singleGaussianFluxLp amp hw 0) (fibonacciNode R N i)) = yPred :=
  mreMetric_eq_zero_iff fun i ↦
    stixRealFluxFourierCLM_singleGaussianFluxLp_zero_ne_zero hamp hw (fibonacciNode R N i)

end Papers.arxiv_2512_04046
