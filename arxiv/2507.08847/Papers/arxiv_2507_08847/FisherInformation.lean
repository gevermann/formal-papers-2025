module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel R. de Andrade Silva, "From
   Controllability to Information: A Unified Analysis via Gramian, Minimum Energy, Fisher
   Information Matrix and Entropy", arXiv:2507.08847, https://arxiv.org/abs/2507.08847. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
public import PaperLib.Statistics.Estimation.JamesStein.GaussianScore
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2507_08847.ControllabilityGramian
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fisher Information Matrix, Cramér–Rao Bound, and Control–Estimation Duality

This module formalizes Section 5 of Gabriel R. de Andrade Silva, *From Controllability to
Information: A Unified Analysis via Gramian, Minimum Energy, Fisher Information Matrix and Entropy*
(`arXiv:2507.08847v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_08847.gaussianLocationFamily`,
  `Papers.arxiv_2507_08847.gaussianLocationScoreOpCov`,
  `Papers.arxiv_2507_08847.hasLinearScoreOpAt_gaussianLocationFamily`,
  `Papers.arxiv_2507_08847.fisherMatrix_gaussianLocationScoreOpCov`: differentiable in quadratic
  mean score operator and exact Fisher Information Matrix $I(\theta) = \Sigma^{-1}$ for the
  multivariate Gaussian location model $y \sim \mathcal{N}(\theta, \Sigma)$.
- `deriv_log_multivariateGaussianPDFReal_dir`,
  `secondDeriv_log_multivariateGaussianPDFReal_dir`,
  `neg_integral_secondDeriv_log_multivariateGaussianPDFReal_eq_fisherMatrix`:
  first and second directional derivatives of the Gaussian log-density and the negative expected
  Hessian identity $-E[\nabla_\theta^2 \log p(y \mid \theta)] = I(\theta)$.
- `Papers.arxiv_2507_08847.cramerRao_multivariate_unbiased`,
  `Papers.arxiv_2507_08847.cramerRao_gaussianLocation`,
  `Papers.arxiv_2507_08847.cramerRao_gaussianLocation_id_eq`: multivariate Cramér–Rao bound for
  unbiased estimators and exact attainment by the canonical estimator $T(y) = y$ under the
  Gaussian location model.
- `Papers.arxiv_2507_08847.fisherMatrix_linearGaussianModel`: Fisher Information Matrix
  $I(\theta) = M^T \Sigma^{-1} M$ for the linear-Gaussian observation model
  $y \sim \mathcal{N}(M\theta, \Sigma)$.
- `Papers.arxiv_2507_08847.det_mul_det_inv_eq_one`,
  `Papers.arxiv_2507_08847.det_mul_det_smul_inv`,
  `Papers.arxiv_2507_08847.dampedOscillatorFIM`,
  `Papers.arxiv_2507_08847.det_dampedOscillatorFIM`,
  `Papers.arxiv_2507_08847.det_dampedOscillatorGramian_mul_det_fim`,
  `Papers.arxiv_2507_08847.undampedOscillatorFIM`,
  `Papers.arxiv_2507_08847.det_undampedOscillatorFIM`: control–estimation duality
  $\det(W_c) \cdot \det(I) = 1$, proportional scaling $\det(W_c) \cdot \det(I) = \kappa^{-n}$,
  and exact harmonic oscillator FIM formulas.
- `Papers.arxiv_2507_08847.det_undampedOscillatorFIM_lt_damped_iff`,
  `Papers.arxiv_2507_08847.counterexample_section5_3_undamped_det_gt_damped`: sharp threshold
  $4\zeta\omega_n > 1$ for the damped-vs-undamped FIM determinant comparison and concrete
  counterexample at $(\omega_n, \zeta) = (1, 1/8)$ to the unqualified Section 5.3 claim.

## Source correspondence

- Section 5.1, Equation (21): `gaussianLocationFamily`, `hasLinearScoreOpAt_gaussianLocationFamily`,
  `fisherMatrix_gaussianLocationScoreOpCov`, `deriv_log_multivariateGaussianPDFReal_dir`,
  `secondDeriv_log_multivariateGaussianPDFReal_dir`,
  `neg_integral_secondDeriv_log_multivariateGaussianPDFReal_eq_fisherMatrix`,
  `cramerRao_multivariate_unbiased`, `cramerRao_gaussianLocation`,
  `cramerRao_gaussianLocation_id_eq`, and `fisherMatrix_linearGaussianModel`.
- Section 5.2: `det_mul_det_inv_eq_one` and `det_mul_det_smul_inv`.
- Section 5.3: `dampedOscillatorFIM`, `dampedOscillatorFIM_eq_inv_gramian`,
  `det_dampedOscillatorFIM`, `det_dampedOscillatorGramian_mul_det_fim`,
  `det_dampedOscillatorFIM_strictMono_zeta`, `det_dampedOscillatorFIM_strictMono_omega`,
  `undampedOscillatorFIM`, `det_undampedOscillatorFIM`,
  `det_undampedOscillatorFIM_lt_damped_iff`, and
  `counterexample_section5_3_undamped_det_gt_damped`.

## Formalization Notes

- Section 5.3 states without qualification that for the same natural frequency $\omega_n > 0$,
  $\det(W_c(\zeta = 0)) > \det(W_c(\zeta > 0))$ (equivalently
  $\det(I(\zeta = 0)) < \det(I(\zeta > 0))$) for all $\zeta > 0$. Because
  $\det(I(\zeta = 0)) = \omega_n^2$ and $\det(I(\zeta > 0)) = 16\zeta^2\omega_n^4$, this
  inequality holds if and only if $4\zeta\omega_n > 1$ and reverses whenever
  $0 < 4\zeta\omega_n < 1$ (e.g., $\omega_n = 1$, $\zeta = 1/8$). Formalized in
  `det_undampedOscillatorFIM_lt_damped_iff` and
  `counterexample_section5_3_undamped_det_gt_damped`.
-/

namespace Papers.arxiv_2507_08847

open scoped Matrix MatrixOrder ENNReal NNReal InnerProductSpace MeasureTheory

public section

section FisherInformation

/-- The $n$-dimensional multivariate Gaussian location model
$P(\theta) = \mathcal{N}(\theta, \Sigma)$ on $\mathbb{R}^n$ indexed by $\theta \in \mathbb{R}^n$. -/
noncomputable def gaussianLocationFamily {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (θ : ι → ℝ) : MeasureTheory.Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian ((EuclideanSpace.equiv ι ℝ).symm θ) S

/-- Unfolding lemma for `gaussianLocationFamily`. -/
theorem gaussianLocationFamily_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (θ : ι → ℝ) :
    gaussianLocationFamily S θ =
      ProbabilityTheory.multivariateGaussian ((EuclideanSpace.equiv ι ℝ).symm θ) S := by
  unfold gaussianLocationFamily
  rfl

private lemma dqmRemainderSq_map_equiv {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (e : 𝒳 ≃ᵐ 𝒴) (P Q : MeasureTheory.Measure 𝒳)
    [MeasureTheory.IsFiniteMeasure P] [MeasureTheory.IsFiniteMeasure Q]
    (hQP : Q ≪ P) (t : ℝ) (g : MeasureTheory.Lp ℝ 2 P)
    (g' : MeasureTheory.Lp ℝ 2 (P.map e)) (hg : ∀ᵐ x ∂P, g' (e x) = g x) :
    MeasureTheory.dqmRemainderSq (P.map e) (Q.map e) t g' =
      MeasureTheory.dqmRemainderSq P Q t g := by
  rw [MeasureTheory.dqmRemainderSq_def, MeasureTheory.dqmRemainderSq_def]
  have hsum : P.map e + Q.map e = (P + Q).map e :=
    (MeasureTheory.Measure.map_add P Q e.measurable).symm
  rw [hsum, MeasureTheory.integral_map_equiv e]
  have hrnP : (fun x ↦ ((P.map e).rnDeriv ((P + Q).map e) (e x)).toReal) =ᵐ[P + Q]
      fun x ↦ (P.rnDeriv (P + Q) x).toReal := by
    filter_upwards [e.measurableEmbedding.rnDeriv_map P (P + Q)] with x hx
    rw [hx]
  have hrnQ : (fun x ↦ ((Q.map e).rnDeriv ((P + Q).map e) (e x)).toReal) =ᵐ[P + Q]
      fun x ↦ (Q.rnDeriv (P + Q) x).toReal := by
    filter_upwards [e.measurableEmbedding.rnDeriv_map Q (P + Q)] with x hx
    rw [hx]
  have hgPQ : ∀ᵐ x ∂(P + Q), g' (e x) = g x :=
    MeasureTheory.ae_add_measure_iff.mpr ⟨hg, hQP hg⟩
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hrnP, hrnQ, hgPQ] with x hxP hxQ hxg
  rw [hxP, hxQ, hxg]

private lemma ac_multivariateGaussian_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) :
    ProbabilityTheory.multivariateGaussian m₁ (1 : Matrix ι ι ℝ) ≪
      ProbabilityTheory.multivariateGaussian m₂ (1 : Matrix ι ι ℝ) := by
  have h1 : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity h1 m₁,
    TauCeti.Probability.multivariateGaussian_eq_withDensity h1 m₂]
  refine MeasureTheory.withDensity_absolutelyContinuous _ _ |>.trans ?_
  refine MeasureTheory.Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [MeasureTheory.withDensity_apply _ hs,
    MeasureTheory.lintegral_eq_zero_iff
      (TauCeti.Probability.measurable_multivariateGaussianPDF m₂ (1 : Matrix ι ι ℝ))] at h0
  have hpos : ∀ x : EuclideanSpace ℝ ι,
      TauCeti.Probability.multivariateGaussianPDF m₂ (1 : Matrix ι ι ℝ) x ≠ 0 := by
    intro x
    rw [TauCeti.Probability.multivariateGaussianPDF_def, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact TauCeti.Probability.multivariateGaussianPDFReal_pos h1.det_pos m₂ x
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff] at h0
  simp only [Pi.zero_apply] at h0
  have huniv : {x : EuclideanSpace ℝ ι |
      ¬TauCeti.Probability.multivariateGaussianPDF m₂ (1 : Matrix ι ι ℝ) x = 0} = Set.univ := by
    ext x
    exact iff_of_true (hpos x) trivial
  rw [huniv, MeasureTheory.Measure.restrict_apply_univ] at h0
  exact h0

private lemma aestronglyMeasurable_pullback {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (e : 𝒳 ≃ᵐ 𝒴) (P : MeasureTheory.Measure 𝒳) (u : MeasureTheory.Lp ℝ 2 P) :
    MeasureTheory.AEStronglyMeasurable (fun y ↦ u (e.symm y)) (P.map e) := by
  have hmap : (P.map e).map e.symm = P := by
    rw [MeasureTheory.Measure.map_map e.symm.measurable e.measurable]
    simp
  have hu : MeasureTheory.AEStronglyMeasurable (u : 𝒳 → ℝ) ((P.map e).map e.symm) := by
    rw [hmap]
    exact MeasureTheory.Lp.aestronglyMeasurable u
  exact hu.comp_measurable e.symm.measurable

private lemma memLp_pullback {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (e : 𝒳 ≃ᵐ 𝒴) (P : MeasureTheory.Measure 𝒳) (u : MeasureTheory.Lp ℝ 2 P) :
    MeasureTheory.MemLp (fun y ↦ u (e.symm y)) 2 (P.map e) := by
  refine (MeasureTheory.memLp_map_measure_iff
    (aestronglyMeasurable_pullback e P u) e.measurable.aemeasurable).mpr ?_
  have hcomp : (fun y ↦ u (e.symm y)) ∘ e = fun x ↦ u x := by
    ext x
    simp
  simpa [hcomp] using MeasureTheory.Lp.memLp u

private noncomputable def pushLp {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (e : 𝒳 ≃ᵐ 𝒴) (P : MeasureTheory.Measure 𝒳) :
    MeasureTheory.Lp ℝ 2 P →L[ℝ] MeasureTheory.Lp ℝ 2 (P.map e) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_pullback e P u).toLp (fun y ↦ u (e.symm y))
      map_add' := fun u v ↦ by
        apply MeasureTheory.Lp.ext
        have h1 := MeasureTheory.MemLp.coeFn_toLp (memLp_pullback e P (u + v))
        have h2 := MeasureTheory.MemLp.coeFn_toLp (memLp_pullback e P u)
        have h3 := MeasureTheory.MemLp.coeFn_toLp (memLp_pullback e P v)
        have haddMap : ∀ᵐ y ∂P.map e, (u + v) (e.symm y) = u (e.symm y) + v (e.symm y) := by
          rw [e.measurableEmbedding.ae_map_iff]
          filter_upwards [MeasureTheory.Lp.coeFn_add u v] with x hx
          simpa using hx
        filter_upwards [h1, h2, h3,
          MeasureTheory.Lp.coeFn_add
            ((memLp_pullback e P u).toLp (fun y ↦ u (e.symm y)))
            ((memLp_pullback e P v).toLp (fun y ↦ v (e.symm y))),
          haddMap] with y hy1 hy2 hy3 hy4 hy5
        rw [hy1, hy4, Pi.add_apply, hy2, hy3, hy5]
      map_smul' := fun c u ↦ by
        apply MeasureTheory.Lp.ext
        have h1 := MeasureTheory.MemLp.coeFn_toLp (memLp_pullback e P (c • u))
        have h2 := MeasureTheory.MemLp.coeFn_toLp (memLp_pullback e P u)
        have hsmulMap : ∀ᵐ y ∂P.map e, (c • u) (e.symm y) = c • u (e.symm y) := by
          rw [e.measurableEmbedding.ae_map_iff]
          filter_upwards [MeasureTheory.Lp.coeFn_smul c u] with x hx
          simpa using hx
        filter_upwards [h1, h2,
          MeasureTheory.Lp.coeFn_smul c ((memLp_pullback e P u).toLp (fun y ↦ u (e.symm y))),
          hsmulMap] with y hy1 hy2 hy3 hy4
        simp [hy1, hy3, hy2, hy4] }
    1
    (fun u ↦ by
      rw [one_mul]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hcoe := MeasureTheory.MemLp.coeFn_toLp (memLp_pullback e P u)
      have heLp : MeasureTheory.eLpNorm (fun y ↦ u (e.symm y)) 2 (P.map e) =
          MeasureTheory.eLpNorm u 2 P := by
        rw [MeasureTheory.eLpNorm_map_measure
          (aestronglyMeasurable_pullback e P u) e.measurable.aemeasurable]
        have hcomp : (fun y ↦ u (e.symm y)) ∘ e = fun x ↦ u x := by
          ext x
          simp
        simp [hcomp]
      rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def,
        MeasureTheory.eLpNorm_congr_ae hcoe, heLp])

private lemma pushLp_ae_eq {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (e : 𝒳 ≃ᵐ 𝒴) (P : MeasureTheory.Measure 𝒳) (u : MeasureTheory.Lp ℝ 2 P) :
    ∀ᵐ x ∂P, (pushLp e P u) (e x) = u x := by
  have hcoe := MeasureTheory.MemLp.coeFn_toLp (memLp_pullback e P u)
  have hcomp : ∀ᵐ x ∂P, (pushLp e P u) (e x) = u (e.symm (e x)) :=
    e.measurableEmbedding.ae_map_iff.mp hcoe
  filter_upwards [hcomp] with x hx
  simpa using hx

private lemma inner_pushLp {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (e : 𝒳 ≃ᵐ 𝒴) (P : MeasureTheory.Measure 𝒳) (u v : MeasureTheory.Lp ℝ 2 P) :
    ⟪pushLp e P u, pushLp e P v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, MeasureTheory.integral_map_equiv e]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [pushLp_ae_eq e P u, pushLp_ae_eq e P v] with x hxu hxv
  simp [hxu, hxv]

private noncomputable def castLp {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P Q : MeasureTheory.Measure 𝒳} (h : P = Q) :
    MeasureTheory.Lp ℝ 2 P →L[ℝ] MeasureTheory.Lp ℝ 2 Q where
  toLinearMap :=
    { toFun := fun u ↦ h ▸ u
      map_add' := fun u v ↦ by subst h; rfl
      map_smul' := fun c u ↦ by subst h; rfl }
  cont := by subst h; exact continuous_id

private lemma isUnit_cfcSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsUnit (CFC.sqrt S).det := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  refine isUnit_iff_ne_zero.mpr fun h ↦ ?_
  have hp := hS.det_pos
  rw [← hsq, Matrix.det_mul, h, mul_zero] at hp
  exact lt_irrefl 0 hp

private noncomputable def whiteningEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι where
  toLinearEquiv :=
    { toLinearMap := ((CFC.sqrt S)⁻¹).toEuclideanLin
      invFun := (CFC.sqrt S).toEuclideanLin
      left_inv := fun x ↦ by
        have hu := isUnit_cfcSqrt hS
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hu]
      right_inv := fun x ↦ by
        have hu := isUnit_cfcSqrt hS
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hu] }
  continuous_toFun := ((CFC.sqrt S)⁻¹).toEuclideanLin.continuous_of_finiteDimensional
  continuous_invFun := (CFC.sqrt S).toEuclideanLin.continuous_of_finiteDimensional

private lemma gaussianLocationFamily_eq_map_std {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (η : ι → ℝ) :
    gaussianLocationFamily S η =
      (ProbabilityTheory.multivariateGaussian
        ((EuclideanSpace.equiv ι ℝ).symm ((CFC.sqrt S)⁻¹ *ᵥ η)) (1 : Matrix ι ι ℝ)).map
        (whiteningEquiv hS).toHomeomorph.toMeasurableEquiv.symm := by
  let e := (whiteningEquiv hS).toHomeomorph.toMeasurableEquiv
  have hmap := ProbabilityTheory.map_inv_cfcSqrt_multivariateGaussian hS
    ((EuclideanSpace.equiv ι ℝ).symm η)
  have hmean : ((CFC.sqrt S)⁻¹).toEuclideanLin ((EuclideanSpace.equiv ι ℝ).symm η) =
      (EuclideanSpace.equiv ι ℝ).symm ((CFC.sqrt S)⁻¹ *ᵥ η) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hmean] at hmap
  have hmap' : (gaussianLocationFamily S η).map e =
      ProbabilityTheory.multivariateGaussian
        ((EuclideanSpace.equiv ι ℝ).symm ((CFC.sqrt S)⁻¹ *ᵥ η)) (1 : Matrix ι ι ℝ) := by
    simpa [gaussianLocationFamily_def, e, whiteningEquiv] using hmap
  rw [← hmap', MeasureTheory.Measure.map_map e.symm.measurable e.measurable]
  simp

/-- The $L^2$ score operator $v \mapsto \langle \Sigma^{-1} v, y - \theta \rangle$ of the
multivariate Gaussian location model $y \sim \mathcal{N}(\theta, \Sigma)$. -/
noncomputable def gaussianLocationScoreOpCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (θ : ι → ℝ) :
    (ι → ℝ) →L[ℝ] MeasureTheory.Lp ℝ 2 (gaussianLocationFamily S θ) :=
  let e := (whiteningEquiv hS).toHomeomorph.toMeasurableEquiv
  let Q₀ := ProbabilityTheory.multivariateGaussian
    ((EuclideanSpace.equiv ι ℝ).symm ((CFC.sqrt S)⁻¹ *ᵥ θ)) (1 : Matrix ι ι ℝ)
  let baseOp := (PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp
    ((EuclideanSpace.equiv ι ℝ).symm ((CFC.sqrt S)⁻¹ *ᵥ θ))).comp
    (Matrix.mulVecLin ((CFC.sqrt S)⁻¹)).toContinuousLinearMap
  (castLp (gaussianLocationFamily_eq_map_std hS θ).symm).comp
    ((pushLp e.symm Q₀).comp baseOp)

/-- **Differentiability in quadratic mean of the multivariate Gaussian location family**:
for any symmetric positive definite covariance matrix $\Sigma$,
$P(\theta) = \mathcal{N}(\theta, \Sigma)$ admits the continuous linear score operator
`gaussianLocationScoreOpCov hS θ` at every $\theta \in \mathbb{R}^n$. -/
theorem hasLinearScoreOpAt_gaussianLocationFamily {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (θ : ι → ℝ) :
    InformationTheory.HasLinearScoreOpAt (gaussianLocationFamily S) θ
      (gaussianLocationScoreOpCov hS θ) := by
  rw [InformationTheory.hasLinearScoreOpAt_iff]
  intro v
  let e := (whiteningEquiv hS).toHomeomorph.toMeasurableEquiv
  let R := (CFC.sqrt S)⁻¹
  let Q : (ι → ℝ) → MeasureTheory.Measure (EuclideanSpace ℝ ι) :=
    fun η ↦ ProbabilityTheory.multivariateGaussian
      ((EuclideanSpace.equiv ι ℝ).symm (R *ᵥ η)) (1 : Matrix ι ι ℝ)
  let baseOp := (PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp
    ((EuclideanSpace.equiv ι ℝ).symm (R *ᵥ θ))).comp
    (Matrix.mulVecLin R).toContinuousLinearMap
  have hbaseLin : InformationTheory.HasLinearScoreOpAt Q θ baseOp := by
    have h1 := PaperLib.ProbabilityTheory.hasLinearScoreOpAt_multivariateGaussian_one_coord
      ((EuclideanSpace.equiv ι ℝ).symm (R *ᵥ θ))
    exact h1.comp_continuousLinearMap (A := (Matrix.mulVecLin R).toContinuousLinearMap)
  have hbaseDir := (InformationTheory.hasLinearScoreOpAt_iff.mp hbaseLin) v
  rw [InformationTheory.hasDirectionalScoreAt_iff] at hbaseDir ⊢
  have hprob : ∀ η : ι → ℝ, MeasureTheory.IsProbabilityMeasure (gaussianLocationFamily S η) := by
    intro η
    rw [gaussianLocationFamily_eq_map_std hS η]
    infer_instance
  refine ⟨hprob θ, Filter.Eventually.of_forall fun t ↦ hprob (θ + t • v), ?_⟩
  refine hbaseDir.2.2.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
  have hP0 : (Q θ).map e.symm = gaussianLocationFamily S θ :=
    (gaussianLocationFamily_eq_map_std hS θ).symm
  have hPt : (Q (θ + t • v)).map e.symm = gaussianLocationFamily S (θ + t • v) :=
    (gaussianLocationFamily_eq_map_std hS (θ + t • v)).symm
  have hrem := dqmRemainderSq_map_equiv e.symm (Q θ) (Q (θ + t • v))
    (ac_multivariateGaussian_one _ _) t (baseOp v) (pushLp e.symm (Q θ) (baseOp v))
    (pushLp_ae_eq e.symm (Q θ) (baseOp v))
  congr 1
  rw [← hrem]
  have hcongrRem :
      ∀ (M₀ M₁ : MeasureTheory.Measure (EuclideanSpace ℝ ι))
        [MeasureTheory.IsProbabilityMeasure M₀] [MeasureTheory.IsProbabilityMeasure M₁]
        (h0 : (Q θ).map e.symm = M₀) (h1 : (Q (θ + t • v)).map e.symm = M₁),
      MeasureTheory.dqmRemainderSq ((Q θ).map e.symm) ((Q (θ + t • v)).map e.symm) t
          (pushLp e.symm (Q θ) (baseOp v)) =
        MeasureTheory.dqmRemainderSq M₀ M₁ t (castLp h0 (pushLp e.symm (Q θ) (baseOp v))) := by
    rintro _ _ _ _ rfl rfl
    rfl
  exact hcongrRem _ _ hP0 hPt

/-- **Exact Fisher Information Matrix of a Multivariate Gaussian Location Model**:
for $y \sim \mathcal{N}(\theta, \Sigma)$ with $\Sigma \succ 0$, the Fisher Information Matrix is
$I(\theta) = \Sigma^{-1}$. -/
theorem fisherMatrix_gaussianLocationScoreOpCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (θ : ι → ℝ) :
    InformationTheory.fisherMatrix (gaussianLocationScoreOpCov hS θ) = S⁻¹ := by
  let e := (whiteningEquiv hS).toHomeomorph.toMeasurableEquiv
  let R := (CFC.sqrt S)⁻¹
  let Q₀ := ProbabilityTheory.multivariateGaussian
    ((EuclideanSpace.equiv ι ℝ).symm (R *ᵥ θ)) (1 : Matrix ι ι ℝ)
  let baseOp := (PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp
    ((EuclideanSpace.equiv ι ℝ).symm (R *ᵥ θ))).comp
    (Matrix.mulVecLin R).toContinuousLinearMap
  have hP0 : (Q₀.map e.symm) = gaussianLocationFamily S θ :=
    (gaussianLocationFamily_eq_map_std hS θ).symm
  have hfimEq : InformationTheory.fisherMatrix (gaussianLocationScoreOpCov hS θ) =
      InformationTheory.fisherMatrix baseOp := by
    ext i j
    rw [InformationTheory.fisherMatrix_apply, InformationTheory.fisherMatrix_apply]
    have hinner : ∀ (M : MeasureTheory.Measure (EuclideanSpace ℝ ι)) (h : Q₀.map e.symm = M)
        (u w : MeasureTheory.Lp ℝ 2 Q₀),
        ⟪(castLp h) (pushLp e.symm Q₀ u), (castLp h) (pushLp e.symm Q₀ w)⟫_ℝ =
          ⟪u, w⟫_ℝ := by
      rintro _ rfl u w
      exact inner_pushLp e.symm Q₀ u w
    exact hinner _ hP0 (baseOp (Pi.single i 1)) (baseOp (Pi.single j 1))
  rw [hfimEq]
  dsimp [baseOp]
  rw [InformationTheory.fisherMatrix_comp_mulVecLin,
    PaperLib.ProbabilityTheory.fisherMatrix_gaussianLocationCoordScoreOp, Matrix.mul_one]
  dsimp [R]
  rw [(ProbabilityTheory.isSymm_inv_cfcSqrt hS).eq]
  conv_rhs => rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, Matrix.mul_inv_rev]

private lemma isSymm_inv_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    S⁻¹.IsSymm := by
  have hR : ((CFC.sqrt S)⁻¹).IsSymm := ProbabilityTheory.isSymm_inv_cfcSqrt hS
  have hSinv : S⁻¹ = (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, Matrix.mul_inv_rev]
  rw [Matrix.IsSymm, hSinv, Matrix.transpose_mul, hR.eq]

private lemma inner_toEuclideanLin_comm_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪v, A.toEuclideanLin u⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  calc (A *ᵥ v.ofLp) ⬝ᵥ u.ofLp
      = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := dotProduct_comm _ _
    _ = (u.ofLp ᵥ* A) ⬝ᵥ v.ofLp := Matrix.dotProduct_mulVec _ _ _
    _ = (Aᵀ *ᵥ u.ofLp) ⬝ᵥ v.ofLp := by rw [Matrix.mulVec_transpose]
    _ = (A *ᵥ u.ofLp) ⬝ᵥ v.ofLp := by rw [hA.eq]

private lemma log_multivariateGaussianPDFReal_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m y : EuclideanSpace ℝ ι) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S y) =
      Real.log ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) -
        ⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫_ℝ / 2 := by
  have hC : 0 < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    exact mul_pos (Real.rpow_pos_of_pos h2pi _) (Real.rpow_pos_of_pos hS.det_pos _)
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Real.log_mul hC.ne' (Real.exp_ne_zero _),
    Real.log_exp]
  ring

/-- **First directional derivative of the Gaussian log-density**: for $\Sigma \succ 0$, fixed
observation $y$, mean $\theta$, and direction $v$, the directional derivative of
$t \mapsto \log p(y \mid \theta + t v)$ at $t = 0$ equals
$\langle v, \Sigma^{-1}(y - \theta) \rangle$. -/
theorem deriv_log_multivariateGaussianPDFReal_dir {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (y : EuclideanSpace ℝ ι) (θ v : ι → ℝ) :
    deriv (fun t : ℝ ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal
      ((EuclideanSpace.equiv ι ℝ).symm (θ + t • v)) S y)) 0 =
      ⟪(EuclideanSpace.equiv ι ℝ).symm v,
        S⁻¹.toEuclideanLin (y - (EuclideanSpace.equiv ι ℝ).symm θ)⟫_ℝ := by
  let m₀ : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm θ
  let v' : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm v
  let d : EuclideanSpace ℝ ι := y - m₀
  let c₀ : ℝ := Real.log ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) -
    ⟪d, S⁻¹.toEuclideanLin d⟫_ℝ / 2
  let c₁ : ℝ := ⟪v', S⁻¹.toEuclideanLin d⟫_ℝ
  let c₂ : ℝ := ⟪v', S⁻¹.toEuclideanLin v'⟫_ℝ / 2
  have hfun : (fun t : ℝ ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal
      ((EuclideanSpace.equiv ι ℝ).symm (θ + t • v)) S y)) =
      fun t : ℝ ↦ c₀ + c₁ * t - c₂ * t ^ 2 := by
    ext t
    rw [log_multivariateGaussianPDFReal_eq hS]
    have hsub : y - (EuclideanSpace.equiv ι ℝ).symm (θ + t • v) = d - t • v' := by
      simp [d, m₀, v', map_add, map_smul, sub_add_eq_sub_sub]
    rw [hsub, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have hcomm : ⟪d, S⁻¹.toEuclideanLin v'⟫_ℝ = ⟪v', S⁻¹.toEuclideanLin d⟫_ℝ :=
      inner_toEuclideanLin_comm_of_isSymm (isSymm_inv_of_posDef hS) d v'
    rw [hcomm]
    dsimp only [c₀, c₁, c₂]
    ring
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t - c₂ * t ^ 2)
      (0 + c₁ * 1 - c₂ * (2 * (0 : ℝ) ^ 1)) 0 := by
    refine ((hasDerivAt_const 0 c₀).add ((hasDerivAt_id 0).const_mul c₁)).sub ?_
    exact ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c₂)
  have h0 : deriv (fun t : ℝ ↦ c₀ + c₁ * t - c₂ * t ^ 2) 0 = c₁ := by
    rw [hd.deriv]
    ring
  exact h0

/-- **Second directional derivative of the Gaussian log-density**: for $\Sigma \succ 0$, fixed
observation $y$, mean $\theta$, and directions $w, v$, the second directional derivative
$\partial_s \partial_t \log p(y \mid \theta + s w + t v)\big|_{s=t=0}$ is constant in $y$ and
equals $-v^T \Sigma^{-1} w$. -/
theorem secondDeriv_log_multivariateGaussianPDFReal_dir {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (y : EuclideanSpace ℝ ι) (θ w v : ι → ℝ) :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal
      ((EuclideanSpace.equiv ι ℝ).symm (θ + s • w + t • v)) S y)) 0) 0 =
      -(v ⬝ᵥ (S⁻¹ *ᵥ w)) := by
  let m₀ : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm θ
  let v' : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm v
  let w' : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm w
  have hfun : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ Real.log
      (TauCeti.Probability.multivariateGaussianPDFReal
        ((EuclideanSpace.equiv ι ℝ).symm (θ + s • w + t • v)) S y)) 0) =
      fun s : ℝ ↦ ⟪v', S⁻¹.toEuclideanLin (y - m₀)⟫_ℝ - ⟪v', S⁻¹.toEuclideanLin w'⟫_ℝ * s := by
    ext s
    rw [deriv_log_multivariateGaussianPDFReal_dir hS y (θ + s • w) v]
    have hsub : y - (EuclideanSpace.equiv ι ℝ).symm (θ + s • w) = (y - m₀) - s • w' := by
      simp [m₀, w', map_add, map_smul, sub_add_eq_sub_sub]
    rw [hsub, map_sub, map_smul, inner_sub_right, inner_smul_right]
    ring
  rw [hfun]
  have hd : HasDerivAt
      (fun s : ℝ ↦ ⟪v', S⁻¹.toEuclideanLin (y - m₀)⟫_ℝ - ⟪v', S⁻¹.toEuclideanLin w'⟫_ℝ * s)
      (0 - ⟪v', S⁻¹.toEuclideanLin w'⟫_ℝ * 1) 0 :=
    (hasDerivAt_const 0 _).sub ((hasDerivAt_id 0).const_mul _)
  rw [hd.deriv]
  have hdot : ⟪v', S⁻¹.toEuclideanLin w'⟫_ℝ = v ⬝ᵥ (S⁻¹ *ᵥ w) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    change (S⁻¹ *ᵥ w) ⬝ᵥ v = v ⬝ᵥ (S⁻¹ *ᵥ w)
    exact dotProduct_comm _ _
  linarith

/-- **Negative expected Hessian identity for the multivariate Gaussian location model**:
the negative expectation of the second partial derivatives of $\log p(y \mid \theta)$ under
$y \sim \mathcal{N}(\theta, \Sigma)$ equals the Fisher Information Matrix entry
$I(\theta)_{ij} = (\Sigma^{-1})_{ij}$. -/
theorem neg_integral_secondDeriv_log_multivariateGaussianPDFReal_eq_fisherMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (θ : ι → ℝ) (i j : ι) :
    -(∫ y, deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ Real.log
        (TauCeti.Probability.multivariateGaussianPDFReal
          ((EuclideanSpace.equiv ι ℝ).symm
            (θ + s • Pi.single i 1 + t • Pi.single j 1)) S y)) 0) 0
        ∂(gaussianLocationFamily S θ)) =
      InformationTheory.fisherMatrix (gaussianLocationScoreOpCov hS θ) i j := by
  have hprob : MeasureTheory.IsProbabilityMeasure (gaussianLocationFamily S θ) := by
    rw [gaussianLocationFamily_eq_map_std hS θ]
    infer_instance
  simp_rw [secondDeriv_log_multivariateGaussianPDFReal_dir hS _ θ (Pi.single i 1) (Pi.single j 1)]
  rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul, neg_neg,
    fisherMatrix_gaussianLocationScoreOpCov hS θ]
  have hsymm := isSymm_inv_of_posDef hS
  have hmul : S⁻¹ *ᵥ Pi.single i (1 : ℝ) = fun k ↦ S⁻¹ k i := by
    ext k
    simp [Matrix.mulVec_single]
  rw [hmul, single_dotProduct, one_mul]
  exact hsymm.apply i j

/-- **Multivariate Cramér–Rao lower bound for unbiased estimators**: for a regular statistical
model with positive definite Fisher Information Matrix $I = \mathrm{fisherMatrix}(S)$ and any
square-integrable estimator $T$ satisfying the unbiasedness covariance identity
$w^T v = \mathbb{E}[(w^T(T - \mathbb{E}[T])) \cdot S(v)]$, the directional variance satisfies
$w^T I^{-1} w \le \mathbb{E}[(w^T(T - \mathbb{E}[T]))^2]$. -/
theorem cramerRao_multivariate_unbiased {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    [Fintype ι] [DecidableEq ι]
    {S : (ι → ℝ) →L[ℝ] MeasureTheory.Lp ℝ 2 μ}
    (hS : (InformationTheory.fisherMatrix S).PosDef)
    {T : Ω → (ι → ℝ)} (hT : ∀ a : ι, MeasureTheory.MemLp (fun x ↦ T x a) 2 μ)
    (hcov : ∀ v w : ι → ℝ,
      w ⬝ᵥ v = ∫ x, (w ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂μ)) * (S v) x ∂μ)
    (w : ι → ℝ) :
    w ⬝ᵥ ((InformationTheory.fisherMatrix S)⁻¹ *ᵥ w) ≤
      ∫ x, (w ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂μ)) ^ 2 ∂μ := by
  have hcr := InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral hS hT
    (J := (1 : Matrix ι ι ℝ))
    (fun v w ↦ by simpa [Matrix.one_mulVec] using hcov v w) w
  simpa [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] using hcr

/-- **Cramér–Rao lower bound for the multivariate Gaussian location model**: under
$y \sim \mathcal{N}(\theta, \Sigma)$ with $\Sigma \succ 0$, every square-integrable unbiased
estimator $T$ satisfies $w^T \Sigma w \le \mathbb{E}[(w^T (T(y) - \mathbb{E}[T]))^2]$. -/
theorem cramerRao_gaussianLocation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (θ : ι → ℝ)
    {T : EuclideanSpace ℝ ι → (ι → ℝ)}
    (hT : ∀ a : ι, MeasureTheory.MemLp (fun y ↦ T y a) 2 (gaussianLocationFamily S θ))
    (hcov : ∀ v w : ι → ℝ,
      w ⬝ᵥ v = ∫ y,
        (w ⬝ᵥ (T y - fun a ↦ ∫ z, T z a ∂(gaussianLocationFamily S θ))) *
          (gaussianLocationScoreOpCov hS θ v) y ∂(gaussianLocationFamily S θ))
    (w : ι → ℝ) :
    w ⬝ᵥ (S *ᵥ w) ≤
      ∫ y, (w ⬝ᵥ (T y - fun a ↦ ∫ z, T z a ∂(gaussianLocationFamily S θ))) ^ 2
        ∂(gaussianLocationFamily S θ) := by
  have : MeasureTheory.IsProbabilityMeasure (gaussianLocationFamily S θ) := by
    rw [gaussianLocationFamily_eq_map_std hS θ]
    infer_instance
  have hI : InformationTheory.fisherMatrix (gaussianLocationScoreOpCov hS θ) = S⁻¹ :=
    fisherMatrix_gaussianLocationScoreOpCov hS θ
  have hI_pos : (InformationTheory.fisherMatrix (gaussianLocationScoreOpCov hS θ)).PosDef := by
    rw [hI]
    exact hS.inv
  have hcr := cramerRao_multivariate_unbiased hI_pos hT hcov w
  have hinv_inv : S⁻¹⁻¹ = S := by
    have hu : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
    exact Matrix.nonsing_inv_nonsing_inv S hu
  rwa [hI, hinv_inv] at hcr

private lemma dotProduct_sub_whitened {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (θ w : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    w ⬝ᵥ (fun a ↦ ((whiteningEquiv hS).toHomeomorph.toMeasurableEquiv.symm z) a - θ a) =
      PaperLib.ProbabilityTheory.gaussianLocationScoreFun
        ((EuclideanSpace.equiv ι ℝ).symm ((CFC.sqrt S)⁻¹ *ᵥ θ))
        ((EuclideanSpace.equiv ι ℝ).symm (CFC.sqrt S *ᵥ w)) z := by
  let A := CFC.sqrt S
  let R := (CFC.sqrt S)⁻¹
  have hu := isUnit_cfcSqrt hS
  have hAsymm : Aᵀ = A := by
    have hR := ProbabilityTheory.isSymm_inv_cfcSqrt hS
    calc Aᵀ = (A⁻¹⁻¹)ᵀ := by rw [Matrix.nonsing_inv_nonsing_inv A hu]
      _ = ((A⁻¹)ᵀ)⁻¹ := Matrix.transpose_nonsing_inv A⁻¹
      _ = A⁻¹⁻¹ := by rw [hR.eq]
      _ = A := Matrix.nonsing_inv_nonsing_inv A hu
  have hAR : A * R = 1 := Matrix.mul_nonsing_inv A hu
  have hθ : A *ᵥ (R *ᵥ θ) = θ := by
    rw [Matrix.mulVec_mulVec, hAR, Matrix.one_mulVec]
  have hsub : (fun a ↦ ((whiteningEquiv hS).toHomeomorph.toMeasurableEquiv.symm z) a - θ a) =
      A *ᵥ (fun b ↦ z b - (R *ᵥ θ) b) := by
    ext a
    have he : ((whiteningEquiv hS).toHomeomorph.toMeasurableEquiv.symm z) a = (A *ᵥ z.ofLp) a :=
      rfl
    rw [he, ← congr_fun hθ a]
    change (A *ᵥ z.ofLp) a - (A *ᵥ (R *ᵥ θ)) a = (A *ᵥ (z.ofLp - R *ᵥ θ)) a
    rw [Matrix.mulVec_sub, Pi.sub_apply]
  rw [hsub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsymm,
    PaperLib.ProbabilityTheory.gaussianLocationScoreFun_apply,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  change (A *ᵥ w) ⬝ᵥ (fun b ↦ z b - (R *ᵥ θ) b) = (fun b ↦ z b - (R *ᵥ θ) b) ⬝ᵥ (A *ᵥ w)
  exact dotProduct_comm _ _

/-- **Exact Cramér–Rao attainment for the canonical Gaussian mean estimator**: under
$y \sim \mathcal{N}(\theta, \Sigma)$ with $\Sigma \succ 0$, the identity estimator
$T(y) = y$ is unbiased, square-integrable, satisfies the unbiasedness covariance condition, and
attains the multivariate Cramér–Rao lower bound with exact equality
$\mathbb{E}[(w^T(y - \theta))^2] = w^T \Sigma w$. -/
theorem cramerRao_gaussianLocation_id_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (θ : ι → ℝ) :
    (∀ a : ι, ∫ y, y a ∂(gaussianLocationFamily S θ) = θ a) ∧
    (∀ a : ι, MeasureTheory.MemLp (fun y : EuclideanSpace ℝ ι ↦ y a) 2
      (gaussianLocationFamily S θ)) ∧
    (∀ v w : ι → ℝ,
      w ⬝ᵥ v = ∫ y,
        (w ⬝ᵥ (fun a ↦ y a - θ a)) *
          (gaussianLocationScoreOpCov hS θ v) y ∂(gaussianLocationFamily S θ)) ∧
    (∀ w : ι → ℝ,
      ∫ y, (w ⬝ᵥ (fun a ↦ y a - θ a)) ^ 2 ∂(gaussianLocationFamily S θ) =
        w ⬝ᵥ (S *ᵥ w)) := by
  let e := (whiteningEquiv hS).toHomeomorph.toMeasurableEquiv
  let A := CFC.sqrt S
  let R := (CFC.sqrt S)⁻¹
  let m₀ : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm (R *ᵥ θ)
  let Q₀ := ProbabilityTheory.multivariateGaussian m₀ (1 : Matrix ι ι ℝ)
  have hu := isUnit_cfcSqrt hS
  have hAsymm : Aᵀ = A := by
    have hR := ProbabilityTheory.isSymm_inv_cfcSqrt hS
    calc Aᵀ = (A⁻¹⁻¹)ᵀ := by rw [Matrix.nonsing_inv_nonsing_inv A hu]
      _ = ((A⁻¹)ᵀ)⁻¹ := Matrix.transpose_nonsing_inv A⁻¹
      _ = A⁻¹⁻¹ := by rw [hR.eq]
      _ = A := Matrix.nonsing_inv_nonsing_inv A hu
  have hP0 : Q₀.map e.symm = gaussianLocationFamily S θ :=
    (gaussianLocationFamily_eq_map_std hS θ).symm
  have hprob : MeasureTheory.IsProbabilityMeasure (gaussianLocationFamily S θ) := by
    rw [← hP0]
    infer_instance
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    rw [gaussianLocationFamily_def, TauCeti.Probability.integral_eval_multivariateGaussian]
    rfl
  · intro a
    have hsub_lp : MeasureTheory.MemLp (fun y : EuclideanSpace ℝ ι ↦ y a - θ a) 2
        (gaussianLocationFamily S θ) := by
      rw [← hP0]
      have hmeas : MeasureTheory.AEStronglyMeasurable
          (fun y : EuclideanSpace ℝ ι ↦ y a - θ a) (Q₀.map e.symm) :=
        ((EuclideanSpace.proj a).continuous.sub continuous_const).aestronglyMeasurable
      refine (MeasureTheory.memLp_map_measure_iff hmeas e.symm.measurable.aemeasurable).mpr ?_
      have hcomp : (fun y : EuclideanSpace ℝ ι ↦ y a - θ a) ∘ e.symm =
          PaperLib.ProbabilityTheory.gaussianLocationScoreFun m₀
            ((EuclideanSpace.equiv ι ℝ).symm (A *ᵥ Pi.single a 1)) := by
        ext z
        have hdot := dotProduct_sub_whitened hS θ (Pi.single a 1) z
        simpa [e, A, m₀, single_dotProduct] using hdot
      rw [hcomp]
      exact PaperLib.ProbabilityTheory.memLp_gaussianLocationScoreFun m₀ _
    have heq : (fun y : EuclideanSpace ℝ ι ↦ y a) =
        (fun y : EuclideanSpace ℝ ι ↦ y a - θ a) + fun _ ↦ θ a := by
      ext y
      simp
    rw [heq]
    exact hsub_lp.add (MeasureTheory.memLp_const (θ a))
  · intro v w
    let baseOp := (PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp m₀).comp
      (Matrix.mulVecLin R).toContinuousLinearMap
    have hint_eq : ∀ (M : MeasureTheory.Measure (EuclideanSpace ℝ ι)) (h : Q₀.map e.symm = M),
        ∫ y, (w ⬝ᵥ (fun a ↦ y a - θ a)) *
            ((castLp h) (pushLp e.symm Q₀ (baseOp v))) y ∂M =
          ∫ z, PaperLib.ProbabilityTheory.gaussianLocationScoreFun m₀
              ((EuclideanSpace.equiv ι ℝ).symm (A *ᵥ w)) z *
              (PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp m₀ (R *ᵥ v)) z ∂Q₀ := by
      rintro _ rfl
      rw [MeasureTheory.integral_map_equiv e.symm]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [pushLp_ae_eq e.symm Q₀ (baseOp v)] with z hz
      rw [dotProduct_sub_whitened hS θ w z]
      change PaperLib.ProbabilityTheory.gaussianLocationScoreFun m₀
          ((EuclideanSpace.equiv ι ℝ).symm (A *ᵥ w)) z * (pushLp e.symm Q₀ (baseOp v)) (e.symm z) =
        _
      rw [hz]
      rfl
    rw [show gaussianLocationScoreOpCov hS θ v =
        (castLp hP0) (pushLp e.symm Q₀ (baseOp v)) from rfl, hint_eq _ hP0]
    have hcongr :
        ∫ z, PaperLib.ProbabilityTheory.gaussianLocationScoreFun m₀
            ((EuclideanSpace.equiv ι ℝ).symm (A *ᵥ w)) z *
            (PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp m₀ (R *ᵥ v)) z ∂Q₀ =
          ⟪PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp m₀ (A *ᵥ w),
            PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp m₀ (R *ᵥ v)⟫_ℝ := by
      rw [MeasureTheory.L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards
        [PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp_ae_eq m₀ (A *ᵥ w)] with z hz
      rw [hz, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hcongr, PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp_apply,
      PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp_apply,
      PaperLib.ProbabilityTheory.inner_gaussianLocationScoreOp,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    change w ⬝ᵥ v = (R *ᵥ v) ⬝ᵥ (A *ᵥ w)
    calc w ⬝ᵥ v
        = w ⬝ᵥ ((A * R) *ᵥ v) := by
            rw [Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]
      _ = w ⬝ᵥ (A *ᵥ (R *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
      _ = (Aᵀ *ᵥ w) ⬝ᵥ (R *ᵥ v) := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (A *ᵥ w) ⬝ᵥ (R *ᵥ v) := by rw [hAsymm]
      _ = (R *ᵥ v) ⬝ᵥ (A *ᵥ w) := dotProduct_comm _ _
  · intro w
    rw [← hP0, MeasureTheory.integral_map_equiv e.symm]
    have hcongr :
        ∫ z, (w ⬝ᵥ (fun a ↦ (e.symm z) a - θ a)) ^ 2 ∂Q₀ =
          ⟪PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp m₀ (A *ᵥ w),
            PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp m₀ (A *ᵥ w)⟫_ℝ := by
      rw [MeasureTheory.L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards
        [PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp_ae_eq m₀ (A *ᵥ w)] with z hz
      rw [dotProduct_sub_whitened hS θ w z, ← hz, RCLike.inner_apply, conj_trivial, sq]
    rw [hcongr, PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp_apply,
      PaperLib.ProbabilityTheory.inner_gaussianLocationScoreOp,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    change (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (S *ᵥ w)
    calc (A *ᵥ w) ⬝ᵥ (A *ᵥ w)
        = (Aᵀ *ᵥ w) ⬝ᵥ (A *ᵥ w) := by rw [hAsymm]
      _ = (w ᵥ* A) ⬝ᵥ (A *ᵥ w) := by rw [Matrix.mulVec_transpose]
      _ = w ⬝ᵥ (A *ᵥ (A *ᵥ w)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = w ⬝ᵥ ((A * A) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
      _ = w ⬝ᵥ (S *ᵥ w) := by rw [CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]

/-- **Fisher Information Matrix for a Linear-Gaussian Observation Model**:
for $y \sim \mathcal{N}(M \theta, \Sigma)$ with $\Sigma \succ 0$, the Fisher Information Matrix
with respect to $\theta \in \mathbb{R}^p$ is $I(\theta) = M^T \Sigma^{-1} M$. -/
theorem fisherMatrix_linearGaussianModel {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (M : Matrix ι κ ℝ) (θ : κ → ℝ) :
    InformationTheory.fisherMatrix
        ((gaussianLocationScoreOpCov hS (M *ᵥ θ)).comp
          (Matrix.mulVecLin M).toContinuousLinearMap) =
      Mᵀ * S⁻¹ * M := by
  rw [InformationTheory.fisherMatrix_comp_mulVecLin, fisherMatrix_gaussianLocationScoreOpCov hS]

section DualityAndOscillatorFIM

/-- **Control–Estimation Duality (Exact Inverse Case)**: if $W_c \succ 0$ and $I = W_c^{-1}$,
then $\det(W_c) \cdot \det(I) = 1$. -/
theorem det_mul_det_inv_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W_c : Matrix ι ι ℝ} (hW : W_c.PosDef) :
    W_c.det * W_c⁻¹.det = 1 := by
  have hunit : IsUnit W_c.det := (Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit
  rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hunit, Matrix.det_one]

/-- **Control–Estimation Duality (Proportional Scaling Case)**: if $W_c \succ 0$ and
$I = (\kappa W_c)^{-1}$ for $\kappa \neq 0$, then $\det(W_c) \cdot \det(I) = \kappa^{-n}$,
capturing the duality relation $\det(W_c) \propto |I^{-1}|$. -/
theorem det_mul_det_smul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W_c : Matrix ι ι ℝ} (hW : W_c.PosDef) {κ : ℝ} (hκ : κ ≠ 0) :
    W_c.det * (κ • W_c)⁻¹.det = κ⁻¹ ^ Fintype.card ι := by
  have hunitW : IsUnit W_c.det := (Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit
  have hsmulDet : (κ • W_c).det = κ ^ Fintype.card ι * W_c.det := Matrix.det_smul W_c κ
  have hunitSmul : IsUnit (κ • W_c).det := by
    rw [hsmulDet]
    exact (IsUnit.mk0 κ hκ).pow _ |>.mul hunitW
  have hdetInv : (κ • W_c)⁻¹.det = ((κ • W_c).det)⁻¹ := by
    apply mul_left_cancel₀ hunitSmul.ne_zero
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hunitSmul, Matrix.det_one,
      mul_inv_cancel₀ hunitSmul.ne_zero]
  rw [hdetInv, hsmulDet, mul_inv, inv_pow]
  field_simp [hunitW.ne_zero, pow_ne_zero (Fintype.card ι) hκ]

/-- Dual Fisher Information Matrix
$I = W_c^{-1} = \begin{bmatrix} 4\zeta\omega_n^3 & 0 \\ 0 & 4\zeta\omega_n \end{bmatrix}$
associated with the damped harmonic oscillator ($\zeta > 0$). -/
noncomputable def dampedOscillatorFIM (ω_n ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then 4 * ζ * ω_n ^ 3 else 4 * ζ * ω_n) else 0

@[simp]
lemma dampedOscillatorFIM_zero_zero (ω_n ζ : ℝ) :
    dampedOscillatorFIM ω_n ζ 0 0 = 4 * ζ * ω_n ^ 3 := by
  unfold dampedOscillatorFIM; rfl

@[simp]
lemma dampedOscillatorFIM_zero_one (ω_n ζ : ℝ) :
    dampedOscillatorFIM ω_n ζ 0 1 = 0 := by
  unfold dampedOscillatorFIM; rfl

@[simp]
lemma dampedOscillatorFIM_one_zero (ω_n ζ : ℝ) :
    dampedOscillatorFIM ω_n ζ 1 0 = 0 := by
  unfold dampedOscillatorFIM; rfl

@[simp]
lemma dampedOscillatorFIM_one_one (ω_n ζ : ℝ) :
    dampedOscillatorFIM ω_n ζ 1 1 = 4 * ζ * ω_n := by
  unfold dampedOscillatorFIM; rfl

/-- For $\omega_n \neq 0$ and $\zeta \neq 0$, `dampedOscillatorFIM ω_n ζ` equals the inverse
controllability Gramian $W_c^{-1}$. -/
theorem dampedOscillatorFIM_eq_inv_gramian {ω_n ζ : ℝ} (hω : ω_n ≠ 0) (hζ : ζ ≠ 0) :
    dampedOscillatorFIM ω_n ζ = (dampedOscillatorGramian ω_n ζ)⁻¹ := by
  rw [inv_dampedOscillatorGramian hω hζ]
  rfl

/-- Exact determinant of the damped oscillator dual FIM:
$\det(I) = 16 \zeta^2 \omega_n^4$. -/
theorem det_dampedOscillatorFIM (ω_n ζ : ℝ) :
    (dampedOscillatorFIM ω_n ζ).det = 16 * ζ ^ 2 * ω_n ^ 4 := by
  rw [Matrix.det_fin_two]
  simp only [dampedOscillatorFIM_zero_zero, dampedOscillatorFIM_one_one,
    dampedOscillatorFIM_zero_one, dampedOscillatorFIM_one_zero, mul_zero, sub_zero]
  ring

/-- Control–estimation duality identity for the damped harmonic oscillator:
$\det(W_c) \cdot \det(I) = 1$ for all $\omega_n \neq 0$ and $\zeta \neq 0$. -/
theorem det_dampedOscillatorGramian_mul_det_fim {ω_n ζ : ℝ} (hω : ω_n ≠ 0) (hζ : ζ ≠ 0) :
    (dampedOscillatorGramian ω_n ζ).det * (dampedOscillatorFIM ω_n ζ).det = 1 := by
  rw [det_dampedOscillatorGramian, det_dampedOscillatorFIM]
  have hζ2 : ζ ^ 2 ≠ 0 := pow_ne_zero 2 hζ
  have hω4 : ω_n ^ 4 ≠ 0 := pow_ne_zero 4 hω
  field_simp [hζ2, hω4]

/-- For fixed $\omega_n > 0$, $\det(I)$ is strictly increasing in $\zeta > 0$: higher damping
yields greater state-estimation information. -/
theorem det_dampedOscillatorFIM_strictMono_zeta {ω_n ζ₁ ζ₂ : ℝ}
    (hω : 0 < ω_n) (hζ₁ : 0 < ζ₁) (hζ : ζ₁ < ζ₂) :
    (dampedOscillatorFIM ω_n ζ₁).det < (dampedOscillatorFIM ω_n ζ₂).det := by
  rw [det_dampedOscillatorFIM, det_dampedOscillatorFIM]
  have hζ₂ : 0 < ζ₂ := hζ₁.trans hζ
  have hsq : ζ₁ ^ 2 < ζ₂ ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos hζ₁, abs_of_pos hζ₂]
    exact hζ)
  have hω4 : 0 < ω_n ^ 4 := pow_pos hω 4
  nlinarith

/-- For fixed $\zeta > 0$, $\det(I)$ is strictly increasing in $\omega_n > 0$. -/
theorem det_dampedOscillatorFIM_strictMono_omega {ω₁ ω₂ ζ : ℝ}
    (hζ : 0 < ζ) (hω₁ : 0 < ω₁) (hω : ω₁ < ω₂) :
    (dampedOscillatorFIM ω₁ ζ).det < (dampedOscillatorFIM ω₂ ζ).det := by
  rw [det_dampedOscillatorFIM, det_dampedOscillatorFIM]
  have hpow : ω₁ ^ 4 < ω₂ ^ 4 := pow_lt_pow_left₀ hω hω₁.le (by decide)
  have hζ2 : 0 < ζ ^ 2 := sq_pos_of_ne_zero hζ.ne'
  nlinarith

/-- Dual Fisher Information Matrix
$I(\zeta = 0) = W_c(\zeta = 0)^{-1} = \begin{bmatrix} \omega_n^2 & 0 \\ 0 & 1 \end{bmatrix}$
for the undamped harmonic oscillator. -/
noncomputable def undampedOscillatorFIM (ω_n : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then ω_n ^ 2 else 1) else 0

@[simp]
lemma undampedOscillatorFIM_zero_zero (ω_n : ℝ) :
    undampedOscillatorFIM ω_n 0 0 = ω_n ^ 2 := by
  unfold undampedOscillatorFIM; rfl

@[simp]
lemma undampedOscillatorFIM_zero_one (ω_n : ℝ) :
    undampedOscillatorFIM ω_n 0 1 = 0 := by
  unfold undampedOscillatorFIM; rfl

@[simp]
lemma undampedOscillatorFIM_one_zero (ω_n : ℝ) :
    undampedOscillatorFIM ω_n 1 0 = 0 := by
  unfold undampedOscillatorFIM; rfl

@[simp]
lemma undampedOscillatorFIM_one_one (ω_n : ℝ) :
    undampedOscillatorFIM ω_n 1 1 = 1 := by
  unfold undampedOscillatorFIM; rfl

/-- Exact determinant of the undamped oscillator dual FIM: $\det(I(\zeta = 0)) = \omega_n^2$. -/
theorem det_undampedOscillatorFIM (ω_n : ℝ) :
    (undampedOscillatorFIM ω_n).det = ω_n ^ 2 := by
  rw [Matrix.det_fin_two]
  simp

/-- **Sharp damped-vs-undamped FIM determinant comparison**: for $\omega_n > 0$ and $\zeta > 0$,
the undamped FIM determinant $\omega_n^2$ is strictly smaller than the damped FIM determinant
$16\zeta^2\omega_n^4$ if and only if $4\zeta\omega_n > 1$. -/
theorem det_undampedOscillatorFIM_lt_damped_iff {ω_n ζ : ℝ} (hω : 0 < ω_n) (hζ : 0 < ζ) :
    (undampedOscillatorFIM ω_n).det < (dampedOscillatorFIM ω_n ζ).det ↔ 1 < 4 * ζ * ω_n := by
  rw [det_undampedOscillatorFIM, det_dampedOscillatorFIM]
  have hfact : 16 * ζ ^ 2 * ω_n ^ 4 - ω_n ^ 2 =
      ω_n ^ 2 * (4 * ζ * ω_n - 1) * (4 * ζ * ω_n + 1) := by ring
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have hpos2 : 0 < 4 * ζ * ω_n + 1 := by positivity
    have hprod : ω_n ^ 2 * (4 * ζ * ω_n - 1) * (4 * ζ * ω_n + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ω_n) (by linarith)) hpos2.le
    linarith
  · intro hgt
    have hpos1 : 0 < 4 * ζ * ω_n - 1 := by linarith
    have hpos2 : 0 < 4 * ζ * ω_n + 1 := by positivity
    have hprod : 0 < ω_n ^ 2 * (4 * ζ * ω_n - 1) * (4 * ζ * ω_n + 1) :=
      mul_pos (mul_pos (sq_pos_of_ne_zero hω.ne') hpos1) hpos2
    linarith

/-- **Concrete underdamped counterexample to the unqualified damped-vs-undamped comparison**:
at $\omega_n = 1 > 0$ and $\zeta = 1/8 > 0$, one has $\det(W_c(\zeta = 0)) = 1 < 4 =
\det(W_c(1, 1/8))$ and $\det(I(1, 1/8)) = 1/4 < 1 = \det(I(\zeta = 0))$. -/
theorem counterexample_section5_3_undamped_det_gt_damped :
    (undampedOscillatorGramian 1).det < (dampedOscillatorGramian 1 (1 / 8)).det ∧
    (dampedOscillatorFIM 1 (1 / 8)).det < (undampedOscillatorFIM 1).det := by
  rw [det_undampedOscillatorGramian, det_dampedOscillatorGramian, det_dampedOscillatorFIM,
    det_undampedOscillatorFIM]
  norm_num

end DualityAndOscillatorFIM

end FisherInformation

end

end Papers.arxiv_2507_08847
