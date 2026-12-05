module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Gao, Kui Wang, "An isoperimetric
   inequality for lower order Neumann eigenvalues in Gauss space", arXiv:2503.15813,
   https://arxiv.org/abs/2503.15813. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_15813/README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainLipschitz
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.LocallyAEConst
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Gaussian Measure and Weighted Sobolev Space $H^1(\Omega, d\gamma_m)$

This module sets up the $m$-dimensional standard Gaussian measure $d\gamma_m$, the weighted
Sobolev Hilbert space $H^1(\Omega, d\gamma_m)$ on an open subset $\Omega \subseteq \mathbb{R}^m$,
constancy of zero-gradient Sobolev functions on connected domains, Rellich–Kondrachov compactness
on bounded Lipschitz domains, and the topological identity
$\mathrm{interior}(\overline{\Omega}) = \Omega$.

## Main declarations

* `Papers.arxiv_2503_15813.gaussianMeasure`, `Papers.arxiv_2503_15813.gaussianDensityReal`:
  standard Gaussian probability measure $d\gamma_m = (2\pi)^{-m/2} e^{-\|x\|^2/2}\,dx$ on
  `EuclideanSpace ℝ (Fin m)`.
* `Papers.arxiv_2503_15813.GaussianH1`, `Papers.arxiv_2503_15813.GaussianH1.valueL`,
  `Papers.arxiv_2503_15813.GaussianH1.gradientL`,
  `Papers.arxiv_2503_15813.GaussianH1.denseRange_valueL`,
  `Papers.arxiv_2503_15813.GaussianH1.exists_value_ae_eq_const_of_gradient_eq_zero`: weighted
  Gaussian Sobolev Hilbert space $H^1(\Omega, d\gamma_m)$ with dense inclusion into
  $L^2(\Omega, d\gamma_m)$ and constancy of zero-gradient elements on connected domains.
* `Papers.arxiv_2503_15813.isCompactOperator_valueL_of_isBounded`: Rellich–Kondrachov
  compactness of $H^1(\Omega, d\gamma_m) \hookrightarrow L^2(\Omega, d\gamma_m)$ on bounded
  Lipschitz domains ($1 \le m$).
* `Papers.arxiv_2503_15813.interior_closure_eq_of_isLipschitzDomain`: every Lipschitz domain
  satisfies $\mathrm{interior}(\overline{\Omega}) = \Omega$.

## Source correspondence

* `main.tex` (`arXiv:2503.15813`), Section 1, eqs. `(1.3)`–`(1.4)`.

## Formalization Notes

* `main.tex` lines 206–210 asserts compact resolvent and discrete eigenvalues
  $0 = \mu_0(\Omega) < \mu_1(\Omega) \le \cdots \to +\infty$ for every connected Lipschitz domain
  $\Omega \subset \mathbb{R}^m$ without assuming boundedness; this holds unconditionally when
  $\Omega$ is bounded (`isCompactOperator_valueL_of_isBounded`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.PDE
  TauCeti.Probability TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2503_15813

/-! ### 1. Standard Gaussian Measure and Density -/

section GaussianMeasure

/-- The $m$-dimensional standard Gaussian probability measure
$d\gamma_m = (2\pi)^{-m/2} e^{-\|x\|^2/2}\,dx$ on `EuclideanSpace ℝ (Fin m)`. -/
@[expose] def gaussianMeasure (m : ℕ) : Measure (EuclideanSpace ℝ (Fin m)) :=
  stdGaussian (EuclideanSpace ℝ (Fin m))

/-- Definitional unfolding of `gaussianMeasure`. -/
theorem gaussianMeasure_def (m : ℕ) :
    gaussianMeasure m = stdGaussian (EuclideanSpace ℝ (Fin m)) := rfl

/-- The pointwise Lebesgue density $(2\pi)^{-m/2} e^{-\|x\|^2/2}$ of `gaussianMeasure m`. -/
@[expose] def gaussianDensityReal (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)

/-- Definitional unfolding of `gaussianDensityReal`. -/
theorem gaussianDensityReal_def (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    gaussianDensityReal m x = (2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := rfl

/-- `gaussianDensityReal` is strictly positive everywhere. -/
theorem gaussianDensityReal_pos (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    0 < gaussianDensityReal m x := by
  rw [gaussianDensityReal_def]
  positivity

/-- Uniform upper bound `gaussianDensityReal m x ≤ (2π)^(-m/2)` on all of `ℝ^m`. -/
theorem gaussianDensityReal_le (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    gaussianDensityReal m x ≤ (2 * Real.pi) ^ (-(m : ℝ) / 2) := by
  rw [gaussianDensityReal_def]
  have hexp : Real.exp (-‖x‖ ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖x‖])
  calc
    (2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
      ≤ (2 * Real.pi) ^ (-(m : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (2 * Real.pi) ^ (-(m : ℝ) / 2) := mul_one _

/-- Lower bound on `gaussianDensityReal m x` on balls of radius `R`. -/
theorem gaussianDensityReal_ge_of_norm_le (m : ℕ) {R : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ ≤ R) :
    (2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-R ^ 2 / 2) ≤ gaussianDensityReal m x := by
  rw [gaussianDensityReal_def]
  have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
  gcongr

/-- `gaussianDensityReal` is even under negation. -/
@[simp]
theorem gaussianDensityReal_neg (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    gaussianDensityReal m (-x) = gaussianDensityReal m x := by
  simp [gaussianDensityReal_def]

/-- `gaussianDensityReal m` is continuous. -/
@[fun_prop]
theorem continuous_gaussianDensityReal (m : ℕ) : Continuous (gaussianDensityReal m) := by
  unfold gaussianDensityReal
  fun_prop

/-- `gaussianDensityReal m` is measurable. -/
@[fun_prop]
theorem measurable_gaussianDensityReal (m : ℕ) : Measurable (gaussianDensityReal m) :=
  (continuous_gaussianDensityReal m).measurable

/-- `gaussianMeasure m` equals Lebesgue measure weighted by
`ENNReal.ofReal ∘ gaussianDensityReal m`. -/
theorem gaussianMeasure_eq_withDensity (m : ℕ) :
    gaussianMeasure m =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianDensityReal m x)) := by
  rw [gaussianMeasure_def, stdGaussian_eq_withDensity]
  simp [gaussianDensityReal_def]

/-- `gaussianMeasure m` is a probability measure. -/
instance instIsProbabilityMeasureGaussianMeasure (m : ℕ) :
    IsProbabilityMeasure (gaussianMeasure m) := by
  rw [gaussianMeasure_def]
  infer_instance

/-- `gaussianMeasure m` is positive on every nonempty open set. -/
instance instIsOpenPosMeasureGaussianMeasure (m : ℕ) :
    (gaussianMeasure m).IsOpenPosMeasure where
  open_pos U hU := fun ⟨x, hx⟩ ↦ by
    have hsupp : (gaussianMeasure m).support = Set.univ := by
      rw [gaussianMeasure_def]
      exact support_stdGaussian (EuclideanSpace ℝ (Fin m))
    exact ((Measure.mem_support_iff_forall x).mp (by simp [hsupp]) U (hU.mem_nhds hx)).ne'

/-- `gaussianMeasure m` is invariant under negation `x ↦ -x`. -/
theorem gaussianMeasure_neg_map (m : ℕ) :
    (gaussianMeasure m).map (fun x : EuclideanSpace ℝ (Fin m) ↦ -x) = gaussianMeasure m := by
  let negIso : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.neg ℝ
  change (gaussianMeasure m).map negIso = gaussianMeasure m
  rw [gaussianMeasure_def]
  exact stdGaussian_map negIso

/-- `gaussianMeasure m` is absolutely continuous with respect to Lebesgue `volume`. -/
theorem gaussianMeasure_absolutelyContinuous_volume (m : ℕ) :
    gaussianMeasure m ≪ volume := by
  rw [gaussianMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

/-- Lebesgue `volume` is absolutely continuous with respect to `gaussianMeasure m`. -/
theorem volume_absolutelyContinuous_gaussianMeasure (m : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin m))) ≪ gaussianMeasure m := by
  rw [gaussianMeasure_eq_withDensity]
  refine withDensity_absolutelyContinuous'
    (measurable_gaussianDensityReal m).ennreal_ofReal.aemeasurable ?_
  filter_upwards with x
  exact (ENNReal.ofReal_pos.mpr (gaussianDensityReal_pos m x)).ne'

end GaussianMeasure

/-! ### 2. Weighted Gaussian Sobolev Space $H^1(\Omega, d\gamma_m)$ -/

section GaussianSobolevSpace

private def testValWeight (m : ℕ) {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (φ : 𝓓(Ω, ℝ)) (v : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x v / gaussianDensityReal m x

private def testGradWeight (m : ℕ) {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (φ : 𝓓(Ω, ℝ)) (v : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ((φ : EuclideanSpace ℝ (Fin m) → ℝ) x / gaussianDensityReal m x) • v

private lemma memLp_testValWeight (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (φ : 𝓓(Ω, ℝ)) (v : EuclideanSpace ℝ (Fin m)) :
    MemLp (testValWeight m φ v) 2
      ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  have hld : ∀ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x v =
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x v := fun x ↦
    (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  have hcont_ld : Continuous (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x v) := by
    simpa only [hld] using (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcont : Continuous (testValWeight m φ v) :=
    hcont_ld.div (continuous_gaussianDensityReal m) fun x ↦ (gaussianDensityReal_pos m x).ne'
  have hsupp : HasCompactSupport (testValWeight m φ v) := by
    refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact
      fun x hx ↦ ?_
    by_contra hx_not
    have hev : (φ : EuclideanSpace ℝ (Fin m) → ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 hx_not
    have hzero : lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x v = 0 := by
      rw [hev.lineDeriv_eq]
      simp [lineDeriv]
    simp [testValWeight, hzero] at hx
  exact hcont.memLp_of_hasCompactSupport hsupp

private lemma memLp_testGradWeight (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (φ : 𝓓(Ω, ℝ)) (v : EuclideanSpace ℝ (Fin m)) :
    MemLp (testGradWeight m φ v) 2
      ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  have hcont : Continuous (testGradWeight m φ v) :=
    ((φ.continuous.div (continuous_gaussianDensityReal m)
      fun x ↦ (gaussianDensityReal_pos m x).ne').smul continuous_const)
  have hsupp : HasCompactSupport (testGradWeight m φ v) := by
    refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact
      fun x hx ↦ ?_
    simp only [Function.mem_support, ne_eq, smul_eq_zero, div_eq_zero_iff, not_or,
      testGradWeight] at hx
    exact subset_tsupport _ hx.1.1
  exact hcont.memLp_of_hasCompactSupport hsupp

private noncomputable def compactTestPairCLM (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (φ : 𝓓(Ω, ℝ)) (v : EuclideanSpace ℝ (Fin m)) :
    Sobolev1JetLp (gaussianMeasure m) Ω 2 →L[ℝ] ℝ :=
  ((innerSL ℝ ((memLp_testValWeight m Ω φ v).toLp _)).comp Sobolev1JetLp.valueL) +
    ((innerSL ℝ ((memLp_testGradWeight m Ω φ v).toLp _)).comp Sobolev1JetLp.gradientL)

private lemma compactTestPairCLM_apply (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (φ : 𝓓(Ω, ℝ)) (v : EuclideanSpace ℝ (Fin m)) (J : Sobolev1JetLp (gaussianMeasure m) Ω 2) :
    compactTestPairCLM m Ω φ v J =
      ∫ x in Ω, (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x v * Sobolev1JetLp.value J x +
        φ x * Sobolev1JetLp.candidateWeakFDeriv J x v) := by
  classical
  let μ := (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have h1 := memLp_testValWeight m Ω φ v
  have h2 : MemLp (testGradWeight m φ v) 2 μ := memLp_testGradWeight m Ω φ v
  have hμ_eq : μ = (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))).withDensity
      (fun x ↦ ENNReal.ofReal (gaussianDensityReal m x)) := by
    dsimp only [μ]
    rw [gaussianMeasure_eq_withDensity, restrict_withDensity Ω.isOpen.measurableSet]
  have hint1 : Integrable (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x v *
      Sobolev1JetLp.value J x) (volume.restrict Ω) := by
    have hmul : Integrable (fun x ↦ testValWeight m φ v x * Sobolev1JetLp.value J x) μ :=
      h1.integrable_mul (Lp.memLp (Sobolev1JetLp.value J))
    rw [hμ_eq, integrable_withDensity_iff (measurable_gaussianDensityReal m).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hmul
    refine hmul.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (gaussianDensityReal_pos m x).le]
    dsimp only [testValWeight]
    have hpos := (gaussianDensityReal_pos m x).ne'
    field_simp [hpos]
  have hint2 : Integrable (fun x ↦ φ x * Sobolev1JetLp.candidateWeakFDeriv J x v)
      (volume.restrict Ω) := by
    have hmul : Integrable (fun x ↦ ⟪testGradWeight m φ v x, Sobolev1JetLp.gradient J x⟫_ℝ) μ := by
      refine (L2.integrable_inner (h2.toLp (testGradWeight m φ v))
        (Sobolev1JetLp.gradient J)).congr ?_
      filter_upwards [h2.coeFn_toLp] with x hx
      rw [hx]
    rw [hμ_eq, integrable_withDensity_iff (measurable_gaussianDensityReal m).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hmul
    refine hmul.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (gaussianDensityReal_pos m x).le]
    dsimp only [testGradWeight]
    rw [real_inner_smul_left, Sobolev1JetLp.candidateWeakFDeriv_apply]
    have hpos := (gaussianDensityReal_pos m x).ne'
    field_simp [hpos]
  have hval1 : ((innerSL ℝ (h1.toLp (testValWeight m φ v))).comp Sobolev1JetLp.valueL) J =
      ∫ x in Ω, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x v *
        Sobolev1JetLp.value J x := by
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Sobolev1JetLp.valueL_apply,
      L2.inner_def]
    have hcongr : (fun x ↦ ⟪(h1.toLp (testValWeight m φ v)) x, Sobolev1JetLp.value J x⟫_ℝ) =ᵐ[μ]
        fun x ↦ testValWeight m φ v x * Sobolev1JetLp.value J x := by
      filter_upwards [h1.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hcongr, hμ_eq,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianDensityReal m).ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (gaussianDensityReal_pos m x).le, smul_eq_mul]
    dsimp only [testValWeight]
    rw [← mul_assoc, mul_div_cancel₀ _ (gaussianDensityReal_pos m x).ne']
  have hval2 : ((innerSL ℝ (h2.toLp (testGradWeight m φ v))).comp Sobolev1JetLp.gradientL) J =
      ∫ x in Ω, φ x * Sobolev1JetLp.candidateWeakFDeriv J x v := by
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Sobolev1JetLp.gradientL_apply,
      L2.inner_def]
    have hcongr :
        (fun x ↦ ⟪(h2.toLp (testGradWeight m φ v)) x, Sobolev1JetLp.gradient J x⟫_ℝ) =ᵐ[μ]
          fun x ↦ ⟪testGradWeight m φ v x, Sobolev1JetLp.gradient J x⟫_ℝ := by
      filter_upwards [h2.coeFn_toLp] with x hx
      rw [hx]
    rw [integral_congr_ae hcongr, hμ_eq,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianDensityReal m).ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (gaussianDensityReal_pos m x).le, smul_eq_mul]
    dsimp only [testGradWeight]
    rw [real_inner_smul_left, Sobolev1JetLp.candidateWeakFDeriv_apply]
    have hpos := (gaussianDensityReal_pos m x).ne'
    field_simp [hpos]
  rw [compactTestPairCLM, add_apply, hval1, hval2, ← integral_add hint1 hint2]

private lemma locallyIntegrableOn_volume_of_memLp_gaussian (m : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin m) → F}
    (hf : MemLp f 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    LocallyIntegrableOn f (Ω : Set (EuclideanSpace ℝ (Fin m))) volume := by
  rw [MeasureTheory.locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro K hKΩ hK
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let c : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-R ^ 2 / 2)
  have hc_pos : 0 < c := by positivity
  have hle_KΩ : volume.restrict K ≤ volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))) :=
    Measure.restrict_mono hKΩ le_rfl
  have hac_K : volume.restrict K ≪
      (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m))) :=
    (Measure.absolutelyContinuous_of_le hle_KΩ).trans
      ((volume_absolutelyContinuous_gaussianMeasure m).restrict _)
  have hsq_int : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) K volume := by
    have h2 : Integrable (fun x ↦ ‖f x‖ ^ 2)
        ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
    have hK_int : Integrable (fun x ↦ ‖f x‖ ^ 2)
        ((volume.restrict K).withDensity
          (fun x ↦ ENNReal.ofReal (gaussianDensityReal m x))) := by
      rw [← restrict_withDensity hK.measurableSet, ← gaussianMeasure_eq_withDensity]
      exact h2.mono_measure (Measure.restrict_mono hKΩ le_rfl)
    rw [integrable_withDensity_iff (measurable_gaussianDensityReal m).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hK_int
    refine (hK_int.const_mul c⁻¹).mono'
      ((hf.aestronglyMeasurable.mono_ac hac_K).norm.pow 2) ?_
    rw [ae_restrict_iff' hK.measurableSet]
    filter_upwards with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), ENNReal.toReal_ofReal
      (gaussianDensityReal_pos m x).le]
    have hdens : c ≤ gaussianDensityReal m x := gaussianDensityReal_ge_of_norm_le m (hR x hx)
    calc
      ‖f x‖ ^ 2 = c⁻¹ * (c * ‖f x‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      _ ≤ c⁻¹ * (gaussianDensityReal m x * ‖f x‖ ^ 2) := by gcongr
      _ = c⁻¹ * (‖f x‖ ^ 2 * gaussianDensityReal m x) := by ring
  have hmeas : AEStronglyMeasurable f (volume.restrict K) :=
    hf.aestronglyMeasurable.mono_ac hac_K
  exact (hsq_int.add (integrableOn_const (C := (1 : ℝ)) hK.measure_lt_top.ne)).mono' hmeas <|
    Eventually.of_forall fun x ↦ by
      change ‖f x‖ ≤ ‖f x‖ ^ 2 + 1
      nlinarith [sq_nonneg (‖f x‖ - 1), norm_nonneg (f x)]

/-- The closed submodule of $L^2(\Omega, d\gamma_m; \mathbb{R} \times \mathbb{R}^m)$ consisting
of Sobolev jets $(u, \nabla u)$ whose Lebesgue weak derivative on $\Omega$ is $\nabla u$. -/
def gaussianH1Submodule (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    ClosedSubmodule ℝ (Sobolev1JetLp (gaussianMeasure m) Ω 2) :=
  ⨅ (φ : 𝓓(Ω, ℝ)) (v : EuclideanSpace ℝ (Fin m)),
    (⊥ : ClosedSubmodule ℝ ℝ).comap (compactTestPairCLM m Ω φ v)

/-- Membership in `gaussianH1Submodule m Ω` is equivalent to `HasWeakFDerivOn volume Ω`. -/
theorem mem_gaussianH1Submodule_iff (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (J : Sobolev1JetLp (gaussianMeasure m) Ω 2) :
    J ∈ gaussianH1Submodule m Ω ↔
      HasWeakFDerivOn volume Ω (Sobolev1JetLp.value J) (Sobolev1JetLp.candidateWeakFDeriv J) := by
  simp only [gaussianH1Submodule, ClosedSubmodule.mem_iInf, ClosedSubmodule.mem_comap,
    ClosedSubmodule.mem_bot, compactTestPairCLM_apply]
  rw [hasWeakFDerivOn_iff]
  constructor
  · intro h v
    rw [hasWeakLineDerivOn_iff_testFunction]
    have hgrad_loc : LocallyIntegrableOn (fun x ↦ Sobolev1JetLp.candidateWeakFDeriv J x v)
        (Ω : Set (EuclideanSpace ℝ (Fin m))) volume := by
      have hmem : MemLp (fun x ↦ Sobolev1JetLp.candidateWeakFDeriv J x v) 2
          ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
        simpa only [Sobolev1JetLp.candidateWeakFDeriv_apply] using
          (Lp.memLp (Sobolev1JetLp.gradient J)).const_inner v
      exact locallyIntegrableOn_volume_of_memLp_gaussian m Ω hmem
    refine ⟨inferInstance,
      locallyIntegrableOn_volume_of_memLp_gaussian m Ω (Lp.memLp (Sobolev1JetLp.value J)),
      hgrad_loc, fun φ ↦ ?_⟩
    have h0 := h φ v
    have h1 : Integrable (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x v *
        Sobolev1JetLp.value J x) (volume.restrict Ω) := by
      have hloc := locallyIntegrableOn_volume_of_memLp_gaussian m Ω
        (Lp.memLp (Sobolev1JetLp.value J))
      exact ((integrable_lineDeriv_smul_of_locallyIntegrableOn (μ := volume) hloc φ v).congr
        (Eventually.of_forall fun x ↦
          smul_eq_mul (a := lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x v)
            (b := Sobolev1JetLp.value J x))).integrableOn.mono_set (subset_univ _)
    have h2 : Integrable (fun x ↦ φ x * Sobolev1JetLp.candidateWeakFDeriv J x v)
        (volume.restrict Ω) :=
      ((φ.integrable_smul (μ := volume) hgrad_loc).congr
        (Eventually.of_forall fun x ↦
          smul_eq_mul (a := (φ : EuclideanSpace ℝ (Fin m) → ℝ) x)
            (b := Sobolev1JetLp.candidateWeakFDeriv J x v))).integrableOn.mono_set (subset_univ _)
    rw [integral_add h1 h2] at h0
    have hleft : ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x v •
        Sobolev1JetLp.value J x =
        ∫ x in Ω, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x v *
          Sobolev1JetLp.value J x := by
      rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦
        smul_eq_mul (a := lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x v)
          (b := Sobolev1JetLp.value J x))
    have hright : ∫ x, (φ : EuclideanSpace ℝ (Fin m) → ℝ) x •
        Sobolev1JetLp.candidateWeakFDeriv J x v =
        ∫ x in Ω, φ x * Sobolev1JetLp.candidateWeakFDeriv J x v := by
      rw [← setIntegral_smul_eq_integral_smul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦
        smul_eq_mul (a := (φ : EuclideanSpace ℝ (Fin m) → ℝ) x)
          (b := Sobolev1JetLp.candidateWeakFDeriv J x v))
    rw [hleft, hright]
    linarith
  · intro h φ v
    have hv := hasWeakLineDerivOn_iff_testFunction.mp (h v)
    have h1 : Integrable (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x v *
        Sobolev1JetLp.value J x) (volume.restrict Ω) :=
      ((integrable_lineDeriv_smul_of_locallyIntegrableOn (μ := volume) hv.2.1 φ v).congr
        (Eventually.of_forall fun x ↦
          smul_eq_mul (a := lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x v)
            (b := Sobolev1JetLp.value J x))).integrableOn.mono_set (subset_univ _)
    have h2 : Integrable (fun x ↦ φ x * Sobolev1JetLp.candidateWeakFDeriv J x v)
        (volume.restrict Ω) :=
      ((φ.integrable_smul (μ := volume) hv.2.2.1).congr
        (Eventually.of_forall fun x ↦
          smul_eq_mul (a := (φ : EuclideanSpace ℝ (Fin m) → ℝ) x)
            (b := Sobolev1JetLp.candidateWeakFDeriv J x v))).integrableOn.mono_set (subset_univ _)
    have hleft : ∫ x in Ω, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x v *
        Sobolev1JetLp.value J x =
        ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x v •
          Sobolev1JetLp.value J x := by
      rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦
        smul_eq_mul (a := lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x v)
          (b := Sobolev1JetLp.value J x))
    have hright : ∫ x in Ω, φ x * Sobolev1JetLp.candidateWeakFDeriv J x v =
        ∫ x, (φ : EuclideanSpace ℝ (Fin m) → ℝ) x •
          Sobolev1JetLp.candidateWeakFDeriv J x v := by
      rw [← setIntegral_smul_eq_integral_smul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦
        smul_eq_mul (a := (φ : EuclideanSpace ℝ (Fin m) → ℝ) x)
          (b := Sobolev1JetLp.candidateWeakFDeriv J x v))
    rw [integral_add h1 h2, hleft, hright, hv.2.2.2 φ, neg_add_cancel]

/-- The weighted Gaussian Sobolev space $H^1(\Omega, d\gamma_m)$, a real Hilbert space
consisting of $L^2(\Omega, d\gamma_m)$ functions whose distributional gradient lies in
$L^2(\Omega, d\gamma_m; \mathbb{R}^m)$. -/
abbrev GaussianH1 (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :=
  (gaussianH1Submodule m Ω).toSubmodule

/-- `GaussianH1 m Ω` is a complete Hilbert space. -/
instance instCompleteSpaceGaussianH1 (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    CompleteSpace (GaussianH1 m Ω) :=
  (gaussianH1Submodule m Ω).isClosed.completeSpace_coe

/-- Continuous linear value projection $H^1(\Omega, d\gamma_m) \to L^2(\Omega, d\gamma_m)$. -/
@[expose] def GaussianH1.valueL (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    GaussianH1 m Ω →L[ℝ]
      Lp ℝ 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
  Sobolev1JetLp.valueL.comp (gaussianH1Submodule m Ω).toSubmodule.subtypeL

/-- The $L^2(\Omega, d\gamma_m)$ value component of $u \in H^1(\Omega, d\gamma_m)$. -/
@[expose] def GaussianH1.value {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u : GaussianH1 m Ω) :
    Lp ℝ 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
  GaussianH1.valueL m Ω u

@[simp]
theorem GaussianH1.valueL_apply {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u : GaussianH1 m Ω) : GaussianH1.valueL m Ω u = GaussianH1.value u := rfl

/-- Continuous linear weak-gradient projection
$H^1(\Omega, d\gamma_m) \to L^2(\Omega, d\gamma_m; \mathbb{R}^m)$. -/
@[expose] def GaussianH1.gradientL (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    GaussianH1 m Ω →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin m)) 2
        ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
  Sobolev1JetLp.gradientL.comp (gaussianH1Submodule m Ω).toSubmodule.subtypeL

/-- The $L^2(\Omega, d\gamma_m; \mathbb{R}^m)$ weak-gradient component of
$u \in H^1(\Omega, d\gamma_m)$. -/
@[expose] def GaussianH1.gradient {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u : GaussianH1 m Ω) :
    Lp (EuclideanSpace ℝ (Fin m)) 2
      ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
  GaussianH1.gradientL m Ω u

@[simp]
theorem GaussianH1.gradientL_apply {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u : GaussianH1 m Ω) : GaussianH1.gradientL m Ω u = GaussianH1.gradient u := rfl

/-- Weak derivative relation satisfied by any element of `GaussianH1 m Ω`. -/
theorem GaussianH1.hasWeakFDerivOn {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u : GaussianH1 m Ω) :
    HasWeakFDerivOn volume Ω (GaussianH1.value u)
      (fun x ↦ innerSL ℝ (GaussianH1.gradient u x)) := by
  have h := (mem_gaussianH1Submodule_iff m Ω u.1).mp u.2
  have hval : GaussianH1.value u = Sobolev1JetLp.value u.1 := by
    rw [GaussianH1.value, GaussianH1.valueL]
    exact Sobolev1JetLp.valueL_apply u.1
  have hgrad : GaussianH1.gradient u = Sobolev1JetLp.gradient u.1 := by
    rw [GaussianH1.gradient, GaussianH1.gradientL]
    exact Sobolev1JetLp.gradientL_apply u.1
  rw [hval]
  refine h.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
  ext w
  rw [Sobolev1JetLp.candidateWeakFDeriv_apply, hgrad, innerSL_apply_apply, real_inner_comm]

private theorem memLp_pair_gaussian {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u : Lp ℝ 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2
      ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    MemLp (fun x ↦ WithLp.toLp 2 (u x, g x)) 2
      ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  apply MemLp.of_fst_of_snd_prodLp
  exact ⟨by simpa only [WithLp.toLp_fst] using Lp.memLp u,
    by simpa only [WithLp.toLp_snd] using Lp.memLp g⟩

/-- Construct an element of `GaussianH1 m Ω` from $L^2(\Omega, d\gamma_m)$ value and
weak gradient. -/
def GaussianH1.mk {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u : Lp ℝ 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2
      ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (h : HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x))) : GaussianH1 m Ω :=
  let hmem := memLp_pair_gaussian u g
  let J : Sobolev1JetLp (gaussianMeasure m) Ω 2 :=
    hmem.toLp (fun x ↦ WithLp.toLp 2 (u x, g x))
  ⟨J,
    (mem_gaussianH1Submodule_iff m Ω J).mpr (by
      have hval : Sobolev1JetLp.value J = u := by
        apply Lp.ext
        filter_upwards [Sobolev1JetLp.value_apply_ae J, hmem.coeFn_toLp] with x h1 h2
        rw [h1, h2, WithLp.toLp_fst]
      have hgrad : Sobolev1JetLp.gradient J = g := by
        apply Lp.ext
        filter_upwards [Sobolev1JetLp.gradient_apply_ae J, hmem.coeFn_toLp] with x h1 h2
        rw [h1, h2, WithLp.toLp_snd]
      rw [hval]
      refine h.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
      ext w
      rw [Sobolev1JetLp.candidateWeakFDeriv_apply, hgrad, innerSL_apply_apply, real_inner_comm])⟩

@[simp]
theorem GaussianH1.value_mk {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u : Lp ℝ 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2
      ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (h : HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x))) :
    GaussianH1.value (GaussianH1.mk u g h) = u := by
  apply Lp.ext
  have hmem := memLp_pair_gaussian u g
  have hval : GaussianH1.value (GaussianH1.mk u g h) =
      Sobolev1JetLp.value (GaussianH1.mk u g h).1 := by
    rw [GaussianH1.value, GaussianH1.valueL]
    exact Sobolev1JetLp.valueL_apply _
  rw [hval]
  filter_upwards [Sobolev1JetLp.value_apply_ae (GaussianH1.mk u g h).1,
    hmem.coeFn_toLp] with x h1 h2
  rw [h1]
  change WithLp.fst ((hmem.toLp (fun y ↦ WithLp.toLp 2 (u y, g y))) x) = u x
  rw [h2, WithLp.toLp_fst]

@[simp]
theorem GaussianH1.gradient_mk {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u : Lp ℝ 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2
      ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (h : HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x))) :
    GaussianH1.gradient (GaussianH1.mk u g h) = g := by
  apply Lp.ext
  have hmem := memLp_pair_gaussian u g
  have hgrad : GaussianH1.gradient (GaussianH1.mk u g h) =
      Sobolev1JetLp.gradient (GaussianH1.mk u g h).1 := by
    rw [GaussianH1.gradient, GaussianH1.gradientL]
    exact Sobolev1JetLp.gradientL_apply _
  rw [hgrad]
  filter_upwards [Sobolev1JetLp.gradient_apply_ae (GaussianH1.mk u g h).1,
    hmem.coeFn_toLp] with x h1 h2
  rw [h1]
  change WithLp.snd ((hmem.toLp (fun y ↦ WithLp.toLp 2 (u y, g y))) x) = g x
  rw [h2, WithLp.toLp_snd]

/-- Squared norm on `GaussianH1 m Ω` equals `‖value u‖^2 + ‖gradient u‖^2`. -/
theorem GaussianH1.norm_sq_eq {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u : GaussianH1 m Ω) :
    ‖u‖ ^ 2 = ‖GaussianH1.value u‖ ^ 2 + ‖GaussianH1.gradient u‖ ^ 2 := by
  have h := Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.1
  have hval : GaussianH1.value u = Sobolev1JetLp.value u.1 := by
    rw [GaussianH1.value, GaussianH1.valueL]
    exact Sobolev1JetLp.valueL_apply u.1
  have hgrad : GaussianH1.gradient u = Sobolev1JetLp.gradient u.1 := by
    rw [GaussianH1.gradient, GaussianH1.gradientL]
    exact Sobolev1JetLp.gradientL_apply u.1
  rw [hval, hgrad]
  exact h

/-- Inner product on `GaussianH1 m Ω` equals `⟪gradient u, gradient v⟫ + ⟪value u, value v⟫`. -/
theorem GaussianH1.inner_eq {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u v : GaussianH1 m Ω) :
    ⟪u, v⟫_ℝ = ⟪GaussianH1.gradient u, GaussianH1.gradient v⟫_ℝ +
      ⟪GaussianH1.value u, GaussianH1.value v⟫_ℝ := by
  have hadd := GaussianH1.norm_sq_eq (u + v)
  have hu := GaussianH1.norm_sq_eq u
  have hv := GaussianH1.norm_sq_eq v
  have hval : GaussianH1.value (u + v) = GaussianH1.value u + GaussianH1.value v := by
    rw [← GaussianH1.valueL_apply, map_add, GaussianH1.valueL_apply, GaussianH1.valueL_apply]
  have hgrad : GaussianH1.gradient (u + v) =
      GaussianH1.gradient u + GaussianH1.gradient v := by
    rw [← GaussianH1.gradientL_apply, map_add, GaussianH1.gradientL_apply,
      GaussianH1.gradientL_apply]
  rw [hval, hgrad, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real] at hadd
  linarith

/-- Two elements of `GaussianH1 m Ω` with equal value components are equal. -/
@[ext]
theorem GaussianH1.ext_value {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {u v : GaussianH1 m Ω} (h : GaussianH1.value u = GaussianH1.value v) : u = v := by
  apply Subtype.ext
  have hval_u : GaussianH1.value u = Sobolev1JetLp.value u.1 := by
    rw [GaussianH1.value, GaussianH1.valueL]
    exact Sobolev1JetLp.valueL_apply u.1
  have hval_v : GaussianH1.value v = Sobolev1JetLp.value v.1 := by
    rw [GaussianH1.value, GaussianH1.valueL]
    exact Sobolev1JetLp.valueL_apply v.1
  have hgrad_u : GaussianH1.gradient u = Sobolev1JetLp.gradient u.1 := by
    rw [GaussianH1.gradient, GaussianH1.gradientL]
    exact Sobolev1JetLp.gradientL_apply u.1
  have hgrad_v : GaussianH1.gradient v = Sobolev1JetLp.gradient v.1 := by
    rw [GaussianH1.gradient, GaussianH1.gradientL]
    exact Sobolev1JetLp.gradientL_apply v.1
  apply Sobolev1JetLp.ext (by rwa [← hval_u, ← hval_v])
  rw [← hgrad_u, ← hgrad_v]
  apply Lp.ext
  have hderiv :
      (fun x ↦ innerSL ℝ (GaussianH1.gradient u x)) =ᵐ[volume.restrict Ω]
        fun x ↦ innerSL ℝ (GaussianH1.gradient v x) :=
    (GaussianH1.hasWeakFDerivOn u).ae_eq (by simpa only [h] using GaussianH1.hasWeakFDerivOn v)
  have hgrad_vol : GaussianH1.gradient u =ᵐ[volume.restrict Ω] GaussianH1.gradient v := by
    filter_upwards [hderiv] with x hx
    exact innerSL_inj.mp hx
  exact (gaussianMeasure_absolutelyContinuous_volume m).restrict Ω hgrad_vol

/-- `GaussianH1.valueL m Ω` is injective. -/
theorem GaussianH1.valueL_injective (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    Function.Injective (GaussianH1.valueL m Ω) :=
  fun _ _ h ↦ GaussianH1.ext_value h

/-- Construct a `GaussianH1 m Ω` element from functions in $L^2(\Omega, d\gamma_m)$ with a
Lebesgue weak Fréchet derivative on $\Omega$. -/
theorem GaussianH1.exists_value_gradient_ae_eq_of_hasWeakFDerivOn {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {u : EuclideanSpace ℝ (Fin m) → ℝ}
    {D : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    (hu : MemLp u 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (hD : MemLp D 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (h : HasWeakFDerivOn volume Ω u D) :
    ∃ v : GaussianH1 m Ω,
      GaussianH1.value v =ᵐ[(gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] u ∧
      GaussianH1.gradient v =ᵐ[(gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
        fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (D x) := by
  let μ := (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  let gFun : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (D x)
  have hg : MemLp gFun 2 μ :=
    hD.of_le ((InnerProductSpace.toDual ℝ _).symm.continuous.comp_aestronglyMeasurable
      hD.aestronglyMeasurable) (ae_of_all _ fun x ↦ by simp [gFun])
  have hvol : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))) ≪ μ :=
    (volume_absolutelyContinuous_gaussianMeasure m).restrict _
  have hw : HasWeakFDerivOn volume Ω (hu.toLp u) (fun x ↦ innerSL ℝ (hg.toLp gFun x)) := by
    refine (h.congr_ae (hvol hu.coeFn_toLp.symm)).congr_ae_deriv ?_
    filter_upwards [hvol hg.coeFn_toLp] with x hx
    ext w
    rw [hx, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
  exact ⟨GaussianH1.mk (hu.toLp u) (hg.toLp gFun) hw,
    by rw [GaussianH1.value_mk]; exact hu.coeFn_toLp,
    by rw [GaussianH1.gradient_mk]; exact hg.coeFn_toLp⟩

/-- Embed a constant function into `GaussianH1 m Ω` (valid on every open set $\Omega$ since
$\gamma_m$ is a probability measure). -/
def GaussianH1.const {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))} (c : ℝ) :
    GaussianH1 m Ω :=
  GaussianH1.mk
    (Lp.const 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) c) 0 <| by
      have hconst : HasWeakFDerivOn volume Ω (fun _ : EuclideanSpace ℝ (Fin m) ↦ c) 0 :=
        hasWeakFDerivOn_iff.2 fun _ ↦ hasWeakLineDerivOn_const c
      have hvol : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))) ≪
          (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m))) :=
        (volume_absolutelyContinuous_gaussianMeasure m).restrict _
      refine (hconst.congr_ae (hvol (Lp.coeFn_const 2 _ c).symm)).congr_ae_deriv ?_
      filter_upwards [hvol (Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2 _)] with x hx
      rw [hx, Pi.zero_apply, Pi.zero_apply, map_zero]

@[simp]
theorem GaussianH1.value_const {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))} (c : ℝ) :
    GaussianH1.value (GaussianH1.const c : GaussianH1 m Ω) =
      Lp.const 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) c :=
  GaussianH1.value_mk _ _ _

@[simp]
theorem GaussianH1.gradient_const {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))} (c : ℝ) :
    GaussianH1.gradient (GaussianH1.const c : GaussianH1 m Ω) = 0 :=
  GaussianH1.gradient_mk _ _ _

/-- Embed a compactly supported smooth test function $\varphi \in \mathcal{D}(\Omega, \mathbb{R})$
into `GaussianH1 m Ω`. -/
def GaussianH1.ofTestFunction {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (φ : 𝓓(Ω, ℝ)) : GaussianH1 m Ω :=
  let μ := (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  let hv : MemLp (φ : EuclideanSpace ℝ (Fin m) → ℝ) 2 μ :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  let hg : MemLp (∇ (φ : EuclideanSpace ℝ (Fin m) → ℝ)) 2 μ :=
    (φ.contDiff.continuous_gradient (by simp)).memLp_of_hasCompactSupport
      φ.hasCompactSupport.gradient
  GaussianH1.mk (hv.toLp φ) (hg.toLp (∇ (φ : EuclideanSpace ℝ (Fin m) → ℝ))) (by
    have hvol : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))) ≪ μ :=
      (volume_absolutelyContinuous_gaussianMeasure m).restrict _
    refine ((hasWeakFDerivOn_testFunction (μ := volume) φ).congr_ae
      (hvol hv.coeFn_toLp.symm)).congr_ae_deriv ?_
    filter_upwards [hvol hg.coeFn_toLp] with x hx
    rw [hx])

theorem GaussianH1.value_ofTestFunction_ae {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (φ : 𝓓(Ω, ℝ)) :
    GaussianH1.value (GaussianH1.ofTestFunction φ) =ᵐ[(gaussianMeasure m).restrict
      (Ω : Set (EuclideanSpace ℝ (Fin m)))] φ := by
  rw [GaussianH1.ofTestFunction, GaussianH1.value_mk]
  exact (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).coeFn_toLp

/-- `GaussianH1.valueL m Ω` has dense range in $L^2(\Omega, d\gamma_m)$. -/
theorem GaussianH1.denseRange_valueL (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    DenseRange (GaussianH1.valueL m Ω) := by
  let μ := (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  change Dense (((LinearMap.range (GaussianH1.valueL m Ω : GaussianH1 m Ω →ₗ[ℝ] _)) :
    Submodule ℝ (Lp ℝ 2 μ)) : Set (Lp ℝ 2 μ))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  let fDens : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ gaussianDensityReal m x * f x
  have hfDens_loc :
      LocallyIntegrableOn fDens (Ω : Set (EuclideanSpace ℝ (Fin m))) volume := by
    rw [MeasureTheory.locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
    intro K hKΩ hK
    have hfK : IntegrableOn f K volume :=
      (locallyIntegrableOn_volume_of_memLp_gaussian m Ω (Lp.memLp f)).integrableOn_compact_subset
        hKΩ hK
    refine (hfK.norm.const_mul ((2 * Real.pi) ^ (-(m : ℝ) / 2))).mono'
      ((continuous_gaussianDensityReal m).aestronglyMeasurable.mul hfK.aestronglyMeasurable) ?_
    filter_upwards with x
    dsimp only [fDens]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianDensityReal_pos m x), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (gaussianDensityReal_le m x) (abs_nonneg (f x))
  have hzero : fDens =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    refine IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero Ω.isOpen hfDens_loc
      fun g hg hgs hgt ↦ ?_
    let φ : 𝓓(Ω, ℝ) :=
      { toFun := g
        contDiff' := hg
        hasCompactSupport' := hgs
        tsupport_subset' := hgt }
    have hinner : ⟪GaussianH1.valueL m Ω (GaussianH1.ofTestFunction φ), f⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ f).mp hf _ ⟨GaussianH1.ofTestFunction φ, rfl⟩
    rw [GaussianH1.valueL_apply, L2.inner_def] at hinner
    have h1 : (fun x ↦ ⟪GaussianH1.value (GaussianH1.ofTestFunction φ) x, f x⟫_ℝ) =ᵐ[μ]
        fun x ↦ g x * f x := by
      filter_upwards [GaussianH1.value_ofTestFunction_ae φ] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
      rfl
    rw [integral_congr_ae h1] at hinner
    have hμ : μ = (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))).withDensity
        (fun x ↦ ENNReal.ofReal (gaussianDensityReal m x)) := by
      dsimp only [μ]
      rw [gaussianMeasure_eq_withDensity, restrict_withDensity Ω.isOpen.measurableSet]
    have hinner' : ∫ x, (fun x ↦ g x * f x) x ∂
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))).withDensity
          (fun x ↦ ENNReal.ofReal (gaussianDensityReal m x)) = 0 :=
      (congrArg (fun ν ↦ ∫ x, g x * f x ∂ν) hμ.symm).trans hinner
    rw [integral_withDensity_eq_integral_toReal_smul (g := fun x ↦ g x * f x)
      (measurable_gaussianDensityReal m).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hinner'
    have hfull : ∫ x, g x • fDens x = 0 := by
      have hind : (Ω : Set (EuclideanSpace ℝ (Fin m))).indicator (fun x ↦ g x • fDens x) =
          fun x ↦ g x • fDens x :=
        Set.indicator_eq_self.2 ((Function.support_smul_subset_left g fDens).trans
          ((subset_tsupport g).trans hgt))
      calc
        ∫ x, g x • fDens x
          = ∫ x, (Ω : Set (EuclideanSpace ℝ (Fin m))).indicator (fun x ↦ g x • fDens x) x := by
              rw [hind]
        _ = ∫ x in Ω, g x • fDens x := integral_indicator Ω.isOpen.measurableSet
        _ = ∫ x in Ω, (ENNReal.ofReal (gaussianDensityReal m x)).toReal • (g x * f x) := by
              refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
              rw [ENNReal.toReal_ofReal (gaussianDensityReal_pos m x).le, smul_eq_mul, smul_eq_mul]
              dsimp only [fDens]
              ring
        _ = 0 := hinner'
    exact hfull
  apply Lp.ext
  have hf_vol :
      f =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
        (0 : EuclideanSpace ℝ (Fin m) → ℝ) := by
    filter_upwards [hzero] with x hx
    exact (mul_eq_zero.1 hx).resolve_left (gaussianDensityReal_pos m x).ne'
  exact Filter.EventuallyEq.trans
    ((gaussianMeasure_absolutelyContinuous_volume m).restrict _ hf_vol)
    (Lp.coeFn_zero ℝ 2 μ).symm

end GaussianSobolevSpace

/-! ### 3. Connectedness Constancy, Rellich–Kondrachov Compactness, and Boundary Regularity -/

section ConnectedAndCompact

/-- On a connected open set $\Omega \subseteq \mathbb{R}^m$, any function in
$H^1(\Omega, d\gamma_m)$ with vanishing weak gradient is almost everywhere constant. -/
theorem GaussianH1.exists_value_ae_eq_const_of_gradient_eq_zero {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {u : GaussianH1 m Ω} (hu : GaussianH1.gradient u = 0) :
    ∃ c : ℝ, u = GaussianH1.const c := by
  let μ := (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have hlocal : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      ∃ c : ℝ, ∃ U ∈ 𝓝 x,
        ∀ᵐ y ∂(gaussianMeasure m).restrict U, GaussianH1.value u y = c := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
    let B : Opens (EuclideanSpace ℝ (Fin m)) := ⟨ball x r, isOpen_ball⟩
    have hle_gB : (gaussianMeasure m).restrict (ball x r) ≤ μ :=
      Measure.restrict_mono hball le_rfl
    have hac_B : volume.restrict (ball x r) ≪ (gaussianMeasure m).restrict (ball x r) :=
      (volume_absolutelyContinuous_gaussianMeasure m).restrict _
    have hu_mem : MemLp (GaussianH1.value u) 2 (volume.restrict (B : Set _)) := by
      have h2 : Integrable (fun y ↦ ‖GaussianH1.value u y‖ ^ 2)
          (volume.restrict (B : Set _)) := by
        obtain ⟨R, hR⟩ := (isBounded_ball (x := x) (r := r)).exists_norm_le
        let c₀ : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-R ^ 2 / 2)
        have hc₀ : 0 < c₀ := by positivity
        have hg2 : Integrable (fun y ↦ ‖GaussianH1.value u y‖ ^ 2)
            ((volume.restrict (ball x r)).withDensity
              (fun y ↦ ENNReal.ofReal (gaussianDensityReal m y))) := by
          rw [← restrict_withDensity measurableSet_ball, ← gaussianMeasure_eq_withDensity]
          exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
            (Lp.memLp (GaussianH1.value u))).mono_measure hle_gB
        rw [integrable_withDensity_iff (measurable_gaussianDensityReal m).ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hg2
        refine (hg2.const_mul c₀⁻¹).mono'
          ((((Lp.aestronglyMeasurable _).mono_measure hle_gB).mono_ac hac_B).norm.pow 2) ?_
        rw [ae_restrict_iff' measurableSet_ball]
        filter_upwards with y hy
        rw [Real.norm_of_nonneg (sq_nonneg _),
          ENNReal.toReal_ofReal (gaussianDensityReal_pos m y).le]
        have hdens : c₀ ≤ gaussianDensityReal m y :=
          gaussianDensityReal_ge_of_norm_le m (hR y hy)
        calc
          ‖GaussianH1.value u y‖ ^ 2 = c₀⁻¹ * (c₀ * ‖GaussianH1.value u y‖ ^ 2) := by
            field_simp [hc₀.ne']
          _ ≤ c₀⁻¹ * (gaussianDensityReal m y * ‖GaussianH1.value u y‖ ^ 2) := by gcongr
          _ = c₀⁻¹ * (‖GaussianH1.value u y‖ ^ 2 * gaussianDensityReal m y) := by ring
      exact (memLp_two_iff_integrable_sq_norm
        (((Lp.aestronglyMeasurable _).mono_measure hle_gB).mono_ac hac_B)).2 h2
    have hgrad_zero :
        GaussianH1.gradient u =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin m)))]
          (0 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) := by
      have hae : (GaussianH1.gradient u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) =ᵐ[
          μ] (0 : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) :=
        Lp.ext_iff.1 hu
      have hae' :
          (GaussianH1.gradient u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) =ᵐ[μ] 0 :=
        hae.trans (Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2 μ)
      exact hac_B (MeasureTheory.ae_mono hle_gB hae')
    let uB_val := hu_mem.toLp (GaussianH1.value u)
    let uB_zero : Lp (EuclideanSpace ℝ (Fin m)) 2
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin m)))) := 0
    have hweak : HasWeakFDerivOn volume B uB_val
        (fun y ↦ innerSL ℝ (uB_zero y)) := by
      have h1 : HasWeakFDerivOn volume B (GaussianH1.value u)
          (fun y ↦ innerSL ℝ (GaussianH1.gradient u y)) :=
        (GaussianH1.hasWeakFDerivOn u).mono hball
      have hzeroB :
          (uB_zero : Lp (EuclideanSpace ℝ (Fin m)) 2
            (volume.restrict (B : Set (EuclideanSpace ℝ (Fin m))))) =ᵐ[
            volume.restrict (B : Set (EuclideanSpace ℝ (Fin m)))]
            (0 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :=
        Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2
          (volume.restrict (B : Set (EuclideanSpace ℝ (Fin m))))
      refine (h1.congr_ae hu_mem.coeFn_toLp.symm).congr_ae_deriv ?_
      filter_upwards [hgrad_zero, hzeroB] with y hy1 hy2
      rw [hy1, hy2]
    let uB : W1p volume B 2 := W1p.mk uB_val uB_zero hweak
    have huB_grad : W1p.gradient uB = 0 := W1p.gradient_mk uB_val uB_zero hweak
    obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero
      (convex_ball x r).isPreconnected huB_grad
    refine ⟨c, ball x r, ball_mem_nhds x hr, ?_⟩
    have hae_vol : GaussianH1.value u =ᵐ[volume.restrict (B : Set _)] fun _ ↦ c := by
      have hv : W1p.value uB = uB_val := W1p.value_mk uB_val uB_zero hweak
      have hv_ae : W1p.value uB =ᵐ[volume.restrict (B : Set _)] GaussianH1.value u := by
        rw [hv]
        exact hu_mem.coeFn_toLp
      exact hv_ae.symm.trans hc
    exact (gaussianMeasure_absolutelyContinuous_volume m).restrict _ hae_vol
  obtain ⟨c, hc⟩ := hconn.exists_ae_eq_const_of_forall_nhds
    (HereditarilyLindelofSpace.isLindelof _) hlocal
  refine ⟨c, GaussianH1.ext_value (Lp.ext ?_)⟩
  filter_upwards [hc, Lp.coeFn_const 2 μ c] with y hy1 hy2
  rw [GaussianH1.value_const, hy1, hy2, Function.const_apply]

private lemma memLp_vol_of_memLp_gaussian {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {F : Type*} [NormedAddCommGroup F]
    (f : Lp F 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  let μ := (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have hμ_eq : μ = (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))).withDensity
      (fun x ↦ ENNReal.ofReal (gaussianDensityReal m x)) := by
    dsimp only [μ]
    rw [gaussianMeasure_eq_withDensity, restrict_withDensity Ω.isOpen.measurableSet]
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  let c₀ : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-R ^ 2 / 2)
  have hc₀ : 0 < c₀ := by positivity
  have h2 : Integrable (fun x ↦ ‖f x‖ ^ 2)
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))).withDensity
        (fun x ↦ ENNReal.ofReal (gaussianDensityReal m x))) := by
    rw [← hμ_eq]
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  rw [integrable_withDensity_iff (measurable_gaussianDensityReal m).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h2
  have hvol_int : Integrable (fun x ↦ ‖f x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
    refine (h2.const_mul c₀⁻¹).mono' (((Lp.aestronglyMeasurable f).mono_ac
      ((volume_absolutelyContinuous_gaussianMeasure m).restrict _)).norm.pow 2) ?_
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]
    filter_upwards with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), ENNReal.toReal_ofReal (gaussianDensityReal_pos m x).le]
    have hdens : c₀ ≤ gaussianDensityReal m x := gaussianDensityReal_ge_of_norm_le m (hR x hx)
    calc
      ‖f x‖ ^ 2 = c₀⁻¹ * (c₀ * ‖f x‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul]
      _ ≤ c₀⁻¹ * (gaussianDensityReal m x * ‖f x‖ ^ 2) := by gcongr
      _ = c₀⁻¹ * (‖f x‖ ^ 2 * gaussianDensityReal m x) := by ring
  exact (memLp_two_iff_integrable_sq_norm ((Lp.aestronglyMeasurable f).mono_ac
    ((volume_absolutelyContinuous_gaussianMeasure m).restrict _))).2 hvol_int

private lemma integrable_density_mul_of_integrable_gaussian {m : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : Integrable g ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    Integrable (fun x ↦ g x * (ENNReal.ofReal (gaussianDensityReal m x)).toReal)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  have h1 : Integrable g ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))).withDensity
      (fun x ↦ ENNReal.ofReal (gaussianDensityReal m x))) := by
    rwa [← restrict_withDensity Ω.isOpen.measurableSet, ← gaussianMeasure_eq_withDensity]
  exact (integrable_withDensity_iff (measurable_gaussianDensityReal m).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).1 h1

private lemma integral_gaussian_eq_integral_density_mul {m : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ x, g x ∂(gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m))) =
      ∫ x in Ω, (ENNReal.ofReal (gaussianDensityReal m x)).toReal • g x := by
  conv_lhs =>
    rw [gaussianMeasure_eq_withDensity, restrict_withDensity Ω.isOpen.measurableSet]
  exact integral_withDensity_eq_integral_toReal_smul (g := g)
    (measurable_gaussianDensityReal m).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)

private noncomputable def gaussianToVolW1pFun (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (u : GaussianH1 m Ω) : W1p volume Ω 2 :=
  W1p.mk (memLp_vol_of_memLp_gaussian Ω hb (GaussianH1.value u)).toLp
    (memLp_vol_of_memLp_gaussian Ω hb (GaussianH1.gradient u)).toLp <| by
      have h1 := GaussianH1.hasWeakFDerivOn u
      refine (h1.congr_ae
        (memLp_vol_of_memLp_gaussian Ω hb (GaussianH1.value u)).coeFn_toLp.symm).congr_ae_deriv ?_
      filter_upwards [(memLp_vol_of_memLp_gaussian Ω hb (GaussianH1.gradient u)).coeFn_toLp]
        with x hx
      rw [hx]

private lemma gaussianToVolW1pFun_value_ae {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (u : GaussianH1 m Ω) :
    W1p.value (gaussianToVolW1pFun m Ω hb u) =ᵐ[volume.restrict (Ω : Set _)]
      GaussianH1.value u := by
  have hval : W1p.value (gaussianToVolW1pFun m Ω hb u) =
      (memLp_vol_of_memLp_gaussian Ω hb (GaussianH1.value u)).toLp (GaussianH1.value u) :=
    W1p.value_mk _ _ _
  rw [hval]
  exact MemLp.coeFn_toLp _

private lemma gaussianToVolW1pFun_gradient_eq {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (u : GaussianH1 m Ω) :
    W1p.gradient (gaussianToVolW1pFun m Ω hb u) =
      (memLp_vol_of_memLp_gaussian Ω hb (GaussianH1.gradient u)).toLp
        (GaussianH1.gradient u) :=
  W1p.gradient_mk _ _ _

private noncomputable def gaussianToVolW1pLM (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    GaussianH1 m Ω →ₗ[ℝ] W1p volume Ω 2 where
  toFun := gaussianToVolW1pFun m Ω hb
  map_add' := fun u v ↦ by
    apply W1p.ext_value
    apply Lp.ext
    have hadd : W1p.value (gaussianToVolW1pFun m Ω hb u + gaussianToVolW1pFun m Ω hb v) =
        W1p.value (gaussianToVolW1pFun m Ω hb u) +
          W1p.value (gaussianToVolW1pFun m Ω hb v) := by
      rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
    have hval_add : GaussianH1.value (u + v) = GaussianH1.value u + GaussianH1.value v := by
      rw [← GaussianH1.valueL_apply, map_add, GaussianH1.valueL_apply,
        GaussianH1.valueL_apply]
    have hval_add_ae :
        GaussianH1.value (u + v) =ᵐ[(gaussianMeasure m).restrict (Ω : Set _)]
          fun x ↦ GaussianH1.value u x + GaussianH1.value v x := by
      rw [hval_add]
      exact Lp.coeFn_add (GaussianH1.value u) (GaussianH1.value v)
    rw [hadd]
    filter_upwards [gaussianToVolW1pFun_value_ae Ω hb (u + v),
      Lp.coeFn_add (W1p.value (gaussianToVolW1pFun m Ω hb u))
        (W1p.value (gaussianToVolW1pFun m Ω hb v)),
      gaussianToVolW1pFun_value_ae Ω hb u,
      gaussianToVolW1pFun_value_ae Ω hb v,
      (volume_absolutelyContinuous_gaussianMeasure m).restrict _ hval_add_ae]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5]
  map_smul' := fun r u ↦ by
    apply W1p.ext_value
    apply Lp.ext
    have hsmul : W1p.value (r • gaussianToVolW1pFun m Ω hb u) =
        r • W1p.value (gaussianToVolW1pFun m Ω hb u) := by
      rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
    have hval_smul : GaussianH1.value (r • u) = r • GaussianH1.value u := by
      rw [← GaussianH1.valueL_apply, map_smul, GaussianH1.valueL_apply]
    have hval_smul_ae :
        GaussianH1.value (r • u) =ᵐ[(gaussianMeasure m).restrict (Ω : Set _)]
          fun x ↦ r • GaussianH1.value u x := by
      rw [hval_smul]
      exact Lp.coeFn_smul r (GaussianH1.value u)
    rw [RingHom.id_apply, hsmul]
    filter_upwards [gaussianToVolW1pFun_value_ae Ω hb (r • u),
      Lp.coeFn_smul r (W1p.value (gaussianToVolW1pFun m Ω hb u)),
      gaussianToVolW1pFun_value_ae Ω hb u,
      (volume_absolutelyContinuous_gaussianMeasure m).restrict _ hval_smul_ae]
      with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4]

private lemma norm_toLp_memLp_vol_of_memLp_gaussian_le {m : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {F : Type*} [NormedAddCommGroup F]
    (f : Lp F 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    ‖(memLp_vol_of_memLp_gaussian Ω hb f).toLp f‖ ≤
      Real.sqrt ((2 * Real.pi) ^ (-(m : ℝ) / 2) *
        Real.exp (-(Classical.choose hb.exists_norm_le) ^ 2 / 2))⁻¹ * ‖f‖ := by
  let R : ℝ := Classical.choose hb.exists_norm_le
  have hR : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖x‖ ≤ R :=
    Classical.choose_spec hb.exists_norm_le
  let c₀ : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-R ^ 2 / 2)
  have hc₀ : 0 < c₀ := by positivity
  change ‖(memLp_vol_of_memLp_gaussian Ω hb f).toLp f‖ ≤ Real.sqrt c₀⁻¹ * ‖f‖
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg f),
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul,
    integral_gaussian_eq_integral_density_mul]
  have hcongr : (fun x ↦ ‖(memLp_vol_of_memLp_gaussian Ω hb f).toLp f x‖ ^ 2) =ᵐ[
      volume.restrict (Ω : Set _)] fun x ↦ ‖f x‖ ^ 2 := by
    filter_upwards [(memLp_vol_of_memLp_gaussian Ω hb f).coeFn_toLp] with x hx
    rw [hx]
  rw [integral_congr_ae hcongr]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) ?_ ?_
  · have h2 : Integrable (fun x ↦ ‖f x‖ ^ 2)
        ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
    refine ((integrable_density_mul_of_integrable_gaussian Ω h2).const_mul c₀⁻¹).congr
      (Eventually.of_forall fun x ↦ ?_)
    change c₀⁻¹ * (‖f x‖ ^ 2 * (ENNReal.ofReal (gaussianDensityReal m x)).toReal) =
      (ENNReal.ofReal (gaussianDensityReal m x)).toReal • (c₀⁻¹ * ‖f x‖ ^ 2)
    rw [smul_eq_mul]
    ring
  · refine (ae_restrict_iff' Ω.isOpen.measurableSet).mpr (Eventually.of_forall fun x hx ↦ ?_)
    change ‖f x‖ ^ 2 ≤ (ENNReal.ofReal (gaussianDensityReal m x)).toReal • (c₀⁻¹ * ‖f x‖ ^ 2)
    rw [ENNReal.toReal_ofReal (gaussianDensityReal_pos m x).le, smul_eq_mul]
    have hdens : c₀ ≤ gaussianDensityReal m x := gaussianDensityReal_ge_of_norm_le m (hR x hx)
    calc
      ‖f x‖ ^ 2 = c₀⁻¹ * (c₀ * ‖f x‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul]
      _ ≤ c₀⁻¹ * (gaussianDensityReal m x * ‖f x‖ ^ 2) := by gcongr
      _ = gaussianDensityReal m x * (c₀⁻¹ * ‖f x‖ ^ 2) := by ring

private lemma norm_gaussianToVolW1pLM_le (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (u : GaussianH1 m Ω) :
    ‖gaussianToVolW1pLM m Ω hb u‖ ≤
      Real.sqrt ((2 * Real.pi) ^ (-(m : ℝ) / 2) *
        Real.exp (-(Classical.choose hb.exists_norm_le) ^ 2 / 2))⁻¹ * ‖u‖ := by
  let R : ℝ := Classical.choose hb.exists_norm_le
  let c₀ : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-R ^ 2 / 2)
  change ‖gaussianToVolW1pFun m Ω hb u‖ ≤ Real.sqrt c₀⁻¹ * ‖u‖
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
    (norm_nonneg _)), mul_pow, Real.sq_sqrt (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have hval : W1p.value (gaussianToVolW1pFun m Ω hb u) =
      (memLp_vol_of_memLp_gaussian Ω hb (GaussianH1.value u)).toLp (GaussianH1.value u) :=
    W1p.value_mk _ _ _
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hval,
    gaussianToVolW1pFun_gradient_eq, GaussianH1.norm_sq_eq]
  have hv : ‖(memLp_vol_of_memLp_gaussian Ω hb (GaussianH1.value u)).toLp
      (GaussianH1.value u)‖ ≤ Real.sqrt c₀⁻¹ * ‖GaussianH1.value u‖ :=
    norm_toLp_memLp_vol_of_memLp_gaussian_le Ω hb (GaussianH1.value u)
  have hg : ‖(memLp_vol_of_memLp_gaussian Ω hb (GaussianH1.gradient u)).toLp
      (GaussianH1.gradient u)‖ ≤ Real.sqrt c₀⁻¹ * ‖GaussianH1.gradient u‖ :=
    norm_toLp_memLp_vol_of_memLp_gaussian_le Ω hb (GaussianH1.gradient u)
  have hv2 : ‖(memLp_vol_of_memLp_gaussian Ω hb (GaussianH1.value u)).toLp _‖ ^ 2 ≤
      c₀⁻¹ * ‖GaussianH1.value u‖ ^ 2 := by
    calc
      ‖(memLp_vol_of_memLp_gaussian Ω hb (GaussianH1.value u)).toLp _‖ ^ 2
        ≤ (Real.sqrt c₀⁻¹ * ‖GaussianH1.value u‖) ^ 2 := by gcongr
      _ = c₀⁻¹ * ‖GaussianH1.value u‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hg2 : ‖(memLp_vol_of_memLp_gaussian Ω hb (GaussianH1.gradient u)).toLp _‖ ^ 2 ≤
      c₀⁻¹ * ‖GaussianH1.gradient u‖ ^ 2 := by
    calc
      ‖(memLp_vol_of_memLp_gaussian Ω hb (GaussianH1.gradient u)).toLp _‖ ^ 2
        ≤ (Real.sqrt c₀⁻¹ * ‖GaussianH1.gradient u‖) ^ 2 := by gcongr
      _ = c₀⁻¹ * ‖GaussianH1.gradient u‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith

private noncomputable def gaussianToVolW1pL (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    GaussianH1 m Ω →L[ℝ] W1p volume Ω 2 :=
  (gaussianToVolW1pLM m Ω hb).mkContinuous
    (Real.sqrt ((2 * Real.pi) ^ (-(m : ℝ) / 2) *
      Real.exp (-(Classical.choose hb.exists_norm_le) ^ 2 / 2))⁻¹)
    (norm_gaussianToVolW1pLM_le m Ω hb)

private lemma gaussianToVolW1pL_value_ae {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (u : GaussianH1 m Ω) :
    W1p.value (gaussianToVolW1pL m Ω hb u) =ᵐ[volume.restrict (Ω : Set _)]
      GaussianH1.value u := by
  change W1p.value (gaussianToVolW1pFun m Ω hb u) =ᵐ[volume.restrict (Ω : Set _)]
    GaussianH1.value u
  exact gaussianToVolW1pFun_value_ae Ω hb u

private lemma memLp_gaussian_of_memLp_vol {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    MemLp f 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  let c₁ : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2)
  have h2 : Integrable (fun x ↦ ‖f x‖ ^ 2) (volume.restrict (Ω : Set _)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hμ_int : Integrable (fun x ↦ ‖f x‖ ^ 2)
      ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
    rw [gaussianMeasure_eq_withDensity, restrict_withDensity Ω.isOpen.measurableSet,
      integrable_withDensity_iff (measurable_gaussianDensityReal m).ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (h2.const_mul c₁).mono'
      (((Lp.aestronglyMeasurable f).norm.pow 2).mul
        (measurable_gaussianDensityReal m).ennreal_ofReal.ennreal_toReal.aestronglyMeasurable) ?_
    filter_upwards with x
    change ‖‖f x‖ ^ 2 * (ENNReal.ofReal (gaussianDensityReal m x)).toReal‖ ≤ c₁ * (‖f x‖ ^ 2)
    rw [ENNReal.toReal_ofReal (gaussianDensityReal_pos m x).le, Real.norm_of_nonneg
      (mul_nonneg (sq_nonneg _) (gaussianDensityReal_pos m x).le), mul_comm c₁]
    exact mul_le_mul_of_nonneg_left (gaussianDensityReal_le m x) (sq_nonneg ‖f x‖)
  exact (memLp_two_iff_integrable_sq_norm ((Lp.aestronglyMeasurable f).mono_ac
    ((gaussianMeasure_absolutelyContinuous_volume m).restrict _))).2 hμ_int

private noncomputable def volL2ToGaussianL2LM (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) →ₗ[ℝ]
      Lp ℝ 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) where
  toFun := fun f ↦ (memLp_gaussian_of_memLp_vol Ω f).toLp f
  map_add' := fun f g ↦ by
    apply Lp.ext
    filter_upwards [(memLp_gaussian_of_memLp_vol Ω (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_gaussian_of_memLp_vol Ω f).toLp f)
        ((memLp_gaussian_of_memLp_vol Ω g).toLp g),
      (memLp_gaussian_of_memLp_vol Ω f).coeFn_toLp,
      (memLp_gaussian_of_memLp_vol Ω g).coeFn_toLp,
      (gaussianMeasure_absolutelyContinuous_volume m).restrict _ (Lp.coeFn_add f g)]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
  map_smul' := fun r f ↦ by
    apply Lp.ext
    rw [RingHom.id_apply]
    filter_upwards [(memLp_gaussian_of_memLp_vol Ω (r • f)).coeFn_toLp,
      Lp.coeFn_smul r ((memLp_gaussian_of_memLp_vol Ω f).toLp f),
      (memLp_gaussian_of_memLp_vol Ω f).coeFn_toLp,
      (gaussianMeasure_absolutelyContinuous_volume m).restrict _ (Lp.coeFn_smul r f)]
      with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]

private lemma norm_volL2ToGaussianL2LM_le (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    ‖volL2ToGaussianL2LM m Ω f‖ ≤ Real.sqrt ((2 * Real.pi) ^ (-(m : ℝ) / 2)) * ‖f‖ := by
  let c₁ : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2)
  have hc₁ : 0 < c₁ := by positivity
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg f),
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul,
    integral_gaussian_eq_integral_density_mul]
  have hae : (volL2ToGaussianL2LM m Ω f : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[
      (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] f :=
    (memLp_gaussian_of_memLp_vol Ω f).coeFn_toLp
  have hae_vol : (volL2ToGaussianL2LM m Ω f : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] f :=
    ((volume_absolutelyContinuous_gaussianMeasure m).restrict
      (Ω : Set (EuclideanSpace ℝ (Fin m)))).ae_eq hae
  have hcongr : (fun x ↦ (ENNReal.ofReal (gaussianDensityReal m x)).toReal •
      ‖volL2ToGaussianL2LM m Ω f x‖ ^ 2) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ (ENNReal.ofReal (gaussianDensityReal m x)).toReal • ‖f x‖ ^ 2 := by
    filter_upwards [hae_vol] with x hx
    rw [hx]
  rw [integral_congr_ae hcongr]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ mul_nonneg
    (ENNReal.toReal_nonneg) (sq_nonneg _))
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1
      (Lp.memLp f)).const_mul c₁) (ae_of_all _ fun x ↦ ?_)
  change (ENNReal.ofReal (gaussianDensityReal m x)).toReal • ‖f x‖ ^ 2 ≤ c₁ * ‖f x‖ ^ 2
  rw [ENNReal.toReal_ofReal (gaussianDensityReal_pos m x).le, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (gaussianDensityReal_le m x) (sq_nonneg _)

private noncomputable def volL2ToGaussianL2L (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) →L[ℝ]
      Lp ℝ 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
  (volL2ToGaussianL2LM m Ω).mkContinuous (Real.sqrt ((2 * Real.pi) ^ (-(m : ℝ) / 2)))
    (norm_volL2ToGaussianL2LM_le m Ω)

private lemma volL2ToGaussianL2L_ae {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    volL2ToGaussianL2L m Ω f =ᵐ[
      (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] f :=
  (memLp_gaussian_of_memLp_vol Ω f).coeFn_toLp

/-- **Rellich–Kondrachov compactness in Gauss space**: for any bounded Lipschitz domain
$\Omega \subseteq \mathbb{R}^m$ ($1 \le m$), the value inclusion
`GaussianH1 m Ω →L[ℝ] Lp ℝ 2 ((gaussianMeasure m).restrict Ω)` is a compact operator. -/
theorem isCompactOperator_valueL_of_isBounded {m : ℕ} (hm : 1 ≤ m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin m))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (m - 1))))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    IsCompactOperator (GaussianH1.valueL m Ω) := by
  let eLin : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))) :=
    splitFirstCoordEquiv hm
  let e : EuclideanSpace ℝ (Fin m) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))) :=
    eLin.toAffineIsometryEquiv
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))) :=
    ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin m))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hb' : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))) :=
    e.isometry.lipschitzWith.isBounded_image hb
  obtain ⟨L, hLip'⟩ := ((Set.isLipschitzDomain_image_iff e).2 hLip).exists_isLipschitzDomainWith
    (Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb'.closure.subset frontier_subset_closure))
  let valΩ' : W1p volume Ω' 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))))) :=
    W1p.valueL
  have hcomp_Ω' : IsCompactOperator valΩ' :=
    W1p.isCompactOperator_valueL_of_isLipschitzDomainWith hLip' hb'
  have hUV : (Ω : Set (EuclideanSpace ℝ (Fin m))) = e ⁻¹' (Ω' : Set _) :=
    (e.preimage_image (Ω : Set _)).symm
  have hVU : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))) =
      e.symm ⁻¹' (Ω : Set _) :=
    e.image_eq_preimage_symm (Ω : Set _)
  let compE : W1p volume Ω 2 →L[ℝ] W1p volume Ω' 2 :=
    W1p.compAffineIsometryEquivL (p := 2) (U := Ω') (V := Ω) e.symm hVU
  have hmp : MeasurePreserving eLin (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))))) :=
    hUV ▸ eLin.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  have hmp_inv : MeasurePreserving eLin.symm
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
    hVU ▸ eLin.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  let precompE :
      Lp ℝ 2 (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))))) →L[ℝ]
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
    (Lp.compMeasurePreservingₗᵢ ℝ eLin hmp).toContinuousLinearMap
  have hfactor : GaussianH1.valueL m Ω =
      (volL2ToGaussianL2L m Ω).comp
        (precompE.comp (valΩ'.comp (compE.comp (gaussianToVolW1pL m Ω hb)))) := by
    ext1 u
    change GaussianH1.value u =
      volL2ToGaussianL2L m Ω
        (precompE (valΩ' (compE (gaussianToVolW1pL m Ω hb u))))
    apply Lp.ext
    have hcomp_ae : W1p.value (compE (gaussianToVolW1pL m Ω hb u)) =ᵐ[
        volume.restrict (Ω' : Set _)] fun y ↦ GaussianH1.value u (eLin.symm y) := by
      have h1 : W1p.value (compE (gaussianToVolW1pL m Ω hb u)) =ᵐ[
          volume.restrict (Ω' : Set _)]
          fun y ↦ W1p.value (gaussianToVolW1pL m Ω hb u) (e.symm y) :=
        W1p.value_compAffineIsometryEquivL_ae e.symm hVU (gaussianToVolW1pL m Ω hb u)
      filter_upwards [h1,
        hmp_inv.quasiMeasurePreserving.ae
          (gaussianToVolW1pL_value_ae Ω hb u)] with y hy1 hy2
      exact hy1.trans hy2
    have hpre_ae : precompE (valΩ' (compE (gaussianToVolW1pL m Ω hb u))) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] GaussianH1.value u := by
      have hval : valΩ' (compE (gaussianToVolW1pL m Ω hb u)) =
          W1p.value (compE (gaussianToVolW1pL m Ω hb u)) :=
        W1p.valueL_apply _
      rw [hval]
      filter_upwards [
        Lp.coeFn_compMeasurePreserving (W1p.value (compE (gaussianToVolW1pL m Ω hb u))) hmp,
        hmp.quasiMeasurePreserving.ae hcomp_ae] with x h1 h2
      exact (h1.trans h2).trans (congrArg _ (eLin.symm_apply_apply x))
    filter_upwards [volL2ToGaussianL2L_ae Ω _,
      ((gaussianMeasure_absolutelyContinuous_volume m).restrict
        (Ω : Set (EuclideanSpace ℝ (Fin m)))).ae_eq hpre_ae] with x h1 h2
    exact (h1.trans h2).symm
  rw [hfactor]
  exact ((hcomp_Ω'.comp_clm
    (compE.comp (gaussianToVolW1pL m Ω hb))).clm_comp precompE).clm_comp
    (volL2ToGaussianL2L m Ω)

/-- Every open ball `ball c r` ($r > 0$) in `ℝ^m` ($1 \le m$) is a Lipschitz domain. -/
theorem isLipschitzDomain_ball {m : ℕ} (hm : 1 ≤ m)
    (c : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    (ball c r).IsLipschitzDomain (EuclideanSpace ℝ (Fin (m - 1))) := by
  let e := (splitFirstCoordEquiv hm).toAffineIsometryEquiv
  rw [← Set.isLipschitzDomain_image_iff e]
  have himg : e '' ball c r = ball (e c) r := by
    ext y
    simp only [mem_image, mem_ball]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (e.dist_map x c).trans_lt hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [← e.dist_map (e.symm y) c, e.apply_symm_apply]
      exact hy
  rw [himg]
  exact (isLipschitzDomainWith_ball (e c) hr zero_lt_one).isLipschitzDomain

/-- Every Lipschitz domain $\Omega \subseteq \mathbb{R}^m$ ($1 \le m$) satisfies
$\mathrm{interior}(\overline{\Omega}) = \Omega$. -/
theorem interior_closure_eq_of_isLipschitzDomain {m : ℕ} (hm : 1 ≤ m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin m))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (m - 1)))) :
    interior (closure (Ω : Set (EuclideanSpace ℝ (Fin m)))) = Ω := by
  refine subset_antisymm ?_ (interior_maximal subset_closure Ω.isOpen)
  let e : EuclideanSpace ℝ (Fin m) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))) :=
    (splitFirstCoordEquiv hm).toAffineIsometryEquiv
  let Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))) := e '' Ω
  intro x hx
  have hx' : e x ∈ interior (closure Ω') := by
    change e.toHomeomorph x ∈
      interior (closure (e.toHomeomorph '' (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    rw [← e.toHomeomorph.image_closure, ← e.toHomeomorph.image_interior]
    exact mem_image_of_mem e.toHomeomorph hx
  rw [← e.injective.mem_set_image]
  change e x ∈ Ω'
  rcases (closure_eq_interior_union_frontier Ω' ▸ interior_subset hx' :
      e x ∈ interior Ω' ∪ frontier Ω') with hxint | hxfr
  · exact interior_subset hxint
  · exfalso
    obtain ⟨e₀, γ, K, h₀, r₀, hc₀, hxC⟩ :=
      (Set.isLipschitzDomain_iff_exists_mem_normalCylinder.1
        ((Set.isLipschitzDomain_image_iff e).2 hLip)) (e x) hxfr
    obtain ⟨e₁, γ, h, r, hc, he₁⟩ := hc₀.exists_isLipschitzChart_eq_zero hxC
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior (e x) hx'
    let ε : ℝ := min (min h r) δ / 2
    have hε : 0 < ε := lt_min (lt_min hc.height_pos hc.radius_pos) hδ |> half_pos
    let z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))) := WithLp.toLp 2 (-ε, 0)
    have hzC : z ∈ normalCylinder h r := by
      rw [mem_normalCylinder]
      refine ⟨?_, ?_, ?_⟩
      · have : ε < h := (half_lt_self (lt_min (lt_min hc.height_pos hc.radius_pos) hδ)).trans_le
          ((min_le_left _ _).trans (min_le_left _ _))
        change -h < -ε
        linarith
      · have : ε < h := (half_lt_self (lt_min (lt_min hc.height_pos hc.radius_pos) hδ)).trans_le
          ((min_le_left _ _).trans (min_le_left _ _))
        change -ε < h
        linarith
      · simpa [z] using hc.radius_pos
    have hz_ball : e₁.symm z ∈ ball (e x) δ := by
      rw [mem_ball, ← e₁.dist_map (e₁.symm z) (e x), e₁.apply_symm_apply, he₁,
        dist_zero_right]
      have hz_norm : ‖z‖ = ε := by
        rw [← Real.sqrt_sq (norm_nonneg z), WithLp.prod_norm_sq_eq_of_L2]
        have hz_sq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = ε ^ 2 := by
          simp only [z, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, neg_sq,
            norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        rw [hz_sq]
        exact Real.sqrt_sq hε.le
      rw [hz_norm]
      exact (half_lt_self (lt_min (lt_min hc.height_pos hc.radius_pos) hδ)).trans_le
        (min_le_right _ _)
    have hz_cl : z ∈ e₁ '' closure Ω' ∩ normalCylinder h r :=
      ⟨⟨e₁.symm z, interior_subset (hball hz_ball), e₁.apply_symm_apply z⟩, hzC⟩
    have hle : γ 0 ≤ -ε := by
      have h1 := (hc.image_closure_inter_normalCylinder.subset hz_cl).1
      simpa [z] using h1
    have hγ0 : γ 0 = 0 := by
      have h1 := hc.fst_apply_eq_of_mem_frontier hxfr
        (he₁ ▸ zero_mem_normalCylinder hc.height_pos hc.radius_pos)
      simpa [he₁] using h1.symm
    linarith

/-- The standard Gaussian measure of any nonempty open set is positive. -/
theorem gaussianMeasure_restrict_pos_of_nonempty {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) :
    0 < (gaussianMeasure m (Ω : Set (EuclideanSpace ℝ (Fin m)))).toReal := by
  have hpos : 0 < gaussianMeasure m (Ω : Set (EuclideanSpace ℝ (Fin m))) :=
    Ω.isOpen.measure_pos (gaussianMeasure m) hne
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-- The squared $L^2(\Omega, d\gamma_m)$ norm of the constant function `1` equals
`gaussianMeasure m Ω`. -/
theorem norm_value_const_one_sq {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    ‖GaussianH1.value (GaussianH1.const (1 : ℝ) : GaussianH1 m Ω)‖ ^ 2 =
      (gaussianMeasure m (Ω : Set (EuclideanSpace ℝ (Fin m)))).toReal := by
  let μ := (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  rw [GaussianH1.value_const, ← Lp.integral_norm_sq_eq_norm_sq]
  have hcongr : (fun x ↦ ‖(Lp.const 2 μ (1 : ℝ)) x‖ ^ 2) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx
    rw [hx, Function.const_apply, norm_one, one_pow]
  rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, mul_one,
    Measure.real_def, Measure.restrict_apply_univ]

/-- On a nonempty open set, the constant function `1` has positive `L²(Ω, dγ_m)` norm. -/
theorem norm_value_const_one_pos {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) :
    0 < ‖GaussianH1.value (GaussianH1.const (1 : ℝ) : GaussianH1 m Ω)‖ := by
  have hsq : 0 < ‖GaussianH1.value (GaussianH1.const (1 : ℝ) : GaussianH1 m Ω)‖ ^ 2 := by
    rw [norm_value_const_one_sq Ω]
    exact gaussianMeasure_restrict_pos_of_nonempty hne
  exact sq_pos_iff.1 hsq |> fun h ↦ lt_of_le_of_ne (norm_nonneg _) h.symm

end ConnectedAndCompact

end Papers.arxiv_2503_15813

end
