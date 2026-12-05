module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carfagnini, "A note on small
   probabilities for spherical random fields at a critical regime", arXiv:2508.08562 (v1),
   https://arxiv.org/abs/2508.08562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2508_08562.Defs
public import Papers.arxiv_2508_08562.KernelIntegrals
public import Papers.arxiv_2508_08562.SphericalHarmonics

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Moments.Variance

/-!
# Spectral-Band and Tangent-Gradient Projections for Isotropic Spherical Gaussian Fields

Defines the degree-$\ell$ spectral-band projections $T_\ell(x)$ and directional tangent-gradient
projections $\partial_v T_\ell(x)$ ($v \perp x$) of an isotropic spherical Gaussian field $T$,
and proves Lipschitz continuity of finite spectral sums, exact covariance and cross-covariance
formulas, $L^2(\mathbb{P})$ Karhunen–Loève convergence, joint Gaussianity, and mutual
independence across harmonic degrees $\ell \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2508_08562.sphericalLayerProj`,
  `Papers.arxiv_2508_08562.tangentGradProj`:
  spectral-band and directional tangent-gradient projections.
* `Papers.arxiv_2508_08562.exists_lipschitz_sum_sphericalLayerProj`,
  `Papers.arxiv_2508_08562.continuous_sphericalLayerProj`:
  global Lipschitz continuity and sample-path continuity of finite spectral sums.
* `Papers.arxiv_2508_08562.integral_sphericalLayerProj_mul_right`,
  `Papers.arxiv_2508_08562.integral_sphericalLayerProj_mul`,
  `Papers.arxiv_2508_08562.integral_sphericalLayerProj_mul_tangentGradProj`,
  `Papers.arxiv_2508_08562.integral_tangentGradProj_mul`:
  exact spectral-band and tangent-gradient covariances.
* `Papers.arxiv_2508_08562.tendsto_l2_sum_sphericalLayerProj`,
  `Papers.arxiv_2508_08562.isGaussianProcess_sphericalLayerProj_and_tangentGradProj`,
  `Papers.arxiv_2508_08562.iIndepFun_sphericalLayerProj_and_tangentGradProj`,
  `Papers.arxiv_2508_08562.iIndepFun_sphericalLayerProj`,
  `Papers.arxiv_2508_08562.iIndepFun_tangentGradProj`:
  $L^2(\mathbb{P})$ convergence, joint Gaussianity, and mutual independence across
  harmonic degrees.

## Source correspondence

* `Final_Paper.tex` (Section 2.2, lines 200–213):
  - Equation `\label{field}`: `sphericalLayerProj`, `tendsto_l2_sum_sphericalLayerProj`,
    `iIndepFun_sphericalLayerProj`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2508_08562

open scoped Papers.arxiv_2508_08562

private lemma compactSpace_sphere2_proj : CompactSpace Sphere2 :=
  isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)

private def baseSpherePt : Sphere2 := ⟨WithLp.toLp 2 ![1, 0, 0], by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]⟩

private def layerKernel (ℓ : ℕ) (x : Sphere2) : C(Sphere2, ℝ) :=
  ⟨fun z ↦ ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
      (Polynomial.legendre ℓ).eval (@inner ℝ _ _ x.1 z.1),
    continuous_const.mul ((continuous_legendrePoly ℓ).comp
      (continuous_const.inner continuous_subtype_val))⟩

private def tangentGradKernel (ℓ : ℕ) (v x : Sphere2) : C(Sphere2, ℝ) :=
  ⟨fun z ↦ ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
      deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) (@inner ℝ _ _ x.1 z.1) *
      @inner ℝ _ _ v.1 z.1,
    (continuous_const.mul ((continuous_deriv_legendrePoly ℓ).comp
      (continuous_const.inner continuous_subtype_val))).mul
      (continuous_const.inner continuous_subtype_val)⟩

private lemma layerKernel_apply (ℓ : ℕ) (x z : Sphere2) :
    layerKernel ℓ x z =
      ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (@inner ℝ _ _ x.1 z.1) := rfl

private lemma tangentGradKernel_apply (ℓ : ℕ) (v x z : Sphere2) :
    tangentGradKernel ℓ v x z =
      ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) (@inner ℝ _ _ x.1 z.1) *
        @inner ℝ _ _ v.1 z.1 := rfl

/-- Degree-$\ell$ spectral-band projection $T_\ell(x)$ of a spherical random field $T$. -/
def sphericalLayerProj {Ω : Type*} (T : Sphere2 → Ω → ℝ) (ℓ : ℕ) (x : Sphere2) (ω : Ω) : ℝ :=
  sphericalKernelIntegral T (layerKernel ℓ x) ω

/-- Definitional unfolding of `sphericalLayerProj`. -/
theorem sphericalLayerProj_def {Ω : Type*} (T : Sphere2 → Ω → ℝ) (ℓ : ℕ) (x : Sphere2)
    (ω : Ω) :
    sphericalLayerProj T ℓ x ω =
      ∫ z : Sphere2, T z ω * (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (@inner ℝ _ _ x.1 z.1)) ∂μS2 := by
  rw [sphericalLayerProj, sphericalKernelIntegral_def]; rfl

/-- Directional tangent-gradient projection $\partial_v T_\ell(x)$ along $v \perp x$. -/
def tangentGradProj {Ω : Type*} (T : Sphere2 → Ω → ℝ) (ℓ : ℕ) (v x : Sphere2) (ω : Ω) : ℝ :=
  sphericalKernelIntegral T (tangentGradKernel ℓ v x) ω

/-- Definitional unfolding of `tangentGradProj`. -/
theorem tangentGradProj_def {Ω : Type*} (T : Sphere2 → Ω → ℝ) (ℓ : ℕ) (v x : Sphere2)
    (ω : Ω) :
    tangentGradProj T ℓ v x ω =
      ∫ z : Sphere2, T z ω * (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) (@inner ℝ _ _ x.1 z.1) *
        @inner ℝ _ _ v.1 z.1) ∂μS2 := by
  rw [tangentGradProj, sphericalKernelIntegral_def]; rfl

private lemma sphericalLayerProj_eq_kernel {Ω : Type*} (T : Sphere2 → Ω → ℝ) (ℓ : ℕ)
    (x : Sphere2) : sphericalLayerProj T ℓ x = sphericalKernelIntegral T (layerKernel ℓ x) := rfl

private lemma tangentGradProj_eq_kernel {Ω : Type*} (T : Sphere2 → Ω → ℝ) (ℓ : ℕ)
    (v x : Sphere2) :
    tangentGradProj T ℓ v x = sphericalKernelIntegral T (tangentGradKernel ℓ v x) := rfl

/-- Any finite sum of degree-$\ell$ projections $x \mapsto \sum_{\ell \in S} T_\ell(x)(\omega)$
is globally Lipschitz on $\mathbb{S}^2$ whenever $z \mapsto T(z, \omega)$ is continuous. -/
theorem exists_lipschitz_sum_sphericalLayerProj {Ω : Type*} {T : Sphere2 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (fun z : Sphere2 ↦ T z ω)) (S : Finset ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x : Sphere2 ↦ ∑ ℓ ∈ S, sphericalLayerProj T ℓ x ω) := by
  have : CompactSpace Sphere2 := compactSpace_sphere2_proj
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hM_nn : 0 ≤ M := (norm_nonneg (T baseSpherePt ω)).trans (hM baseSpherePt (Set.mem_univ _))
  let c : ℕ → ℝ := fun ℓ ↦
    M * (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2))
  have hlayer (ℓ : ℕ) (x y : Sphere2) :
      |sphericalLayerProj T ℓ x ω - sphericalLayerProj T ℓ y ω| ≤
        (4 * Real.pi) * c ℓ * dist x y := by
    let k (u z : Sphere2) : ℝ :=
      ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) * (Polynomial.legendre ℓ).eval (@inner ℝ _ _ u.1 z.1)
    have hint (u : Sphere2) : Integrable (fun z : Sphere2 ↦ T z ω * k u z) μS2 :=
      (hcont.mul (continuous_const.mul ((continuous_legendrePoly ℓ).comp
        (continuous_const.inner continuous_subtype_val)))).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    rw [sphericalLayerProj_def, sphericalLayerProj_def, ← integral_sub (hint x) (hint y)]
    have hpt (z : Sphere2) : |T z ω * k x z - T z ω * k y z| ≤ c ℓ * dist x y := by
      have hT_le : |T z ω| ≤ M := by simpa [Real.norm_eq_abs] using hM z (Set.mem_univ z)
      have hmvt : |(Polynomial.legendre ℓ).eval (@inner ℝ _ _ x.1 z.1) -
          (Polynomial.legendre ℓ).eval (@inner ℝ _ _ y.1 z.1)| ≤
          ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) *
            |@inner ℝ _ _ x.1 z.1 - @inner ℝ _ _ y.1 z.1| := by
        simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
          (f := fun t : ℝ ↦ (Polynomial.legendre ℓ).eval t) (s := Set.Icc (-1 : ℝ) 1)
          (fun t _ ↦ (Polynomial.legendre ℓ).differentiable t)
          (fun t ht ↦ by
            simpa [Real.norm_eq_abs] using Polynomial.abs_deriv_legendre_eval_le ht)
          (convex_Icc (-1 : ℝ) 1) (inner_mem_Icc_sphere2 y z) (inner_mem_Icc_sphere2 x z)
      have hinn : |@inner ℝ _ _ x.1 z.1 - @inner ℝ _ _ y.1 z.1| ≤ dist x y := by
        rw [← inner_sub_left]
        calc |@inner ℝ _ _ (x.1 - y.1) z.1|
            ≤ ‖x.1 - y.1‖ * ‖z.1‖ := abs_real_inner_le_norm _ _
          _ = dist x y := by rw [mem_sphere_zero_iff_norm.mp z.2, mul_one, ← dist_eq_norm]; rfl
      have hker : |k x z - k y z| ≤
          (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2)) * dist x y := by
        simp only [k, ← mul_sub, abs_mul,
          abs_of_nonneg (show 0 ≤ (2 * (ℓ : ℝ) + 1) / (4 * Real.pi) by positivity)]
        calc ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
              |(Polynomial.legendre ℓ).eval (@inner ℝ _ _ x.1 z.1) -
                (Polynomial.legendre ℓ).eval (@inner ℝ _ _ y.1 z.1)|
            ≤ ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
                (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) * dist x y) := by
              gcongr
              exact hmvt.trans (by gcongr)
          _ = (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2)) *
                dist x y := by ring
      calc |T z ω * k x z - T z ω * k y z|
          = |T z ω| * |k x z - k y z| := by rw [← mul_sub, abs_mul]
        _ ≤ M * ((((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
            ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2)) * dist x y) :=
          mul_le_mul hT_le hker (abs_nonneg _) hM_nn
        _ = c ℓ * dist x y := by dsimp [c]; ring
    calc |∫ z : Sphere2, (T z ω * k x z - T z ω * k y z) ∂μS2|
        ≤ ∫ z : Sphere2, |T z ω * k x z - T z ω * k y z| ∂μS2 := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Sphere2, c ℓ * dist x y ∂μS2 :=
          integral_mono ((hint x).sub (hint y)).abs (integrable_const _) hpt
      _ = (4 * Real.pi) * c ℓ * dist x y := by rw [integral_const, μS2_real_univ, smul_eq_mul]; ring
  refine ⟨(∑ ℓ ∈ S, (4 * Real.pi) * c ℓ).toNNReal, LipschitzWith.of_dist_le' fun x y ↦ ?_⟩
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ ℓ ∈ S, |sphericalLayerProj T ℓ x ω - sphericalLayerProj T ℓ y ω|
      ≤ ∑ ℓ ∈ S, (4 * Real.pi) * c ℓ * dist x y := Finset.sum_le_sum fun ℓ _ ↦ hlayer ℓ x y
    _ = (∑ ℓ ∈ S, (4 * Real.pi) * c ℓ) * dist x y := (Finset.sum_mul S _ _).symm

/-- Continuity of $x \mapsto T_\ell(x)(\omega)$ on $\mathbb{S}^2$ for continuous sample paths. -/
@[fun_prop]
theorem continuous_sphericalLayerProj {Ω : Type*} {T : Sphere2 → Ω → ℝ} (ℓ : ℕ) {ω : Ω}
    (hcont : Continuous (fun z : Sphere2 ↦ T z ω)) :
    Continuous (fun x : Sphere2 ↦ sphericalLayerProj T ℓ x ω) := by
  obtain ⟨K, hK⟩ := exists_lipschitz_sum_sphericalLayerProj hcont {ℓ}
  simpa using hK.continuous

/-- Measurability of the spectral-band projection $T_\ell(x)$. -/
theorem measurable_sphericalLayerProj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (ℓ : ℕ) (x : Sphere2) :
    Measurable (sphericalLayerProj T ℓ x) :=
  measurable_sphericalKernelIntegral hT (layerKernel ℓ x)

/-- Measurability of the tangent-gradient projection $\partial_v T_\ell(x)$. -/
theorem measurable_tangentGradProj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (ℓ : ℕ) (v x : Sphere2) :
    Measurable (tangentGradProj T ℓ v x) :=
  measurable_sphericalKernelIntegral hT (tangentGradKernel ℓ v x)

/-- Square-integrability of $T_\ell(x)$ in $L^2(\mathbb{P})$. -/
theorem memLp_two_sphericalLayerProj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (ℓ : ℕ) (x : Sphere2) :
    MemLp (sphericalLayerProj T ℓ x) 2 P :=
  memLp_two_sphericalKernelIntegral hT (layerKernel ℓ x)

/-- Square-integrability of $\partial_v T_\ell(x)$ in $L^2(\mathbb{P})$. -/
theorem memLp_two_tangentGradProj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (ℓ : ℕ) (v x : Sphere2) :
    MemLp (tangentGradProj T ℓ v x) 2 P :=
  memLp_two_sphericalKernelIntegral hT (tangentGradKernel ℓ v x)

/-- Zero expectation of $T_\ell(x)$. -/
theorem integral_sphericalLayerProj_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (ℓ : ℕ) (x : Sphere2) :
    ∫ ω, sphericalLayerProj T ℓ x ω ∂P = 0 :=
  integral_sphericalKernelIntegral_eq_zero hT (layerKernel ℓ x)

/-- Zero expectation of $\partial_v T_\ell(x)$. -/
theorem integral_tangentGradProj_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (ℓ : ℕ) (v x : Sphere2) :
    ∫ ω, tangentGradProj T ℓ v x ω ∂P = 0 :=
  integral_sphericalKernelIntegral_eq_zero hT (tangentGradKernel ℓ v x)

private lemma tsum_lintegral_enorm_ne_top_of_bound
    {g : ℕ → Sphere2 → ℝ} {u : ℕ → ℝ} (hu_nn : ∀ ℓ, 0 ≤ u ℓ) (hu_sum : Summable u)
    (hbd : ∀ ℓ z, ‖g ℓ z‖ ≤ u ℓ) :
    ∑' ℓ : ℕ, ∫⁻ z : Sphere2, ‖g ℓ z‖ₑ ∂μS2 ≠ ∞ := by
  have hle (ℓ : ℕ) : ∫⁻ z : Sphere2, ‖g ℓ z‖ₑ ∂μS2 ≤
      ENNReal.ofReal (u ℓ) * ENNReal.ofReal (4 * Real.pi) := by
    calc ∫⁻ z : Sphere2, ‖g ℓ z‖ₑ ∂μS2
        ≤ ∫⁻ _ : Sphere2, ENNReal.ofReal (u ℓ) ∂μS2 :=
          lintegral_mono fun z ↦ by
            rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal (hbd ℓ z)
      _ = ENNReal.ofReal (u ℓ) * ENNReal.ofReal (4 * Real.pi) := by rw [lintegral_const, μS2_univ]
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hu_nn hu_sum]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private lemma integral_sphericalKernelIntegral_mul_eq_tsum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (K₁ K₂ : C(Sphere2, ℝ)) :
    ∫ ω, sphericalKernelIntegral T K₁ ω * sphericalKernelIntegral T K₂ ω ∂P =
      ∑' ℓ : ℕ, C ℓ * ∫ z : Sphere2, K₁ z * (∫ w : Sphere2, K₂ w *
        (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
          (Polynomial.legendre ℓ).eval (@inner ℝ _ _ z.1 w.1)) ∂μS2) ∂μS2 := by
  have : CompactSpace Sphere2 := compactSpace_sphere2_proj
  let f : ℕ → Sphere2 → Sphere2 → ℝ := fun ℓ z w ↦ K₁ z * K₂ w *
    (C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
      (Polynomial.legendre ℓ).eval (@inner ℝ _ _ z.1 w.1))
  let u : ℕ → ℝ := fun ℓ ↦ ‖K₁‖ * ‖K₂‖ * (C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)))
  have hu_nn (ℓ : ℕ) : 0 ≤ u ℓ :=
    mul_nonneg (mul_nonneg (norm_nonneg K₁) (norm_nonneg K₂))
      (mul_nonneg (hT.spectrum_nonneg ℓ) (by positivity))
  have hu_sum : Summable u := hT.spectrum_summable.mul_left (‖K₁‖ * ‖K₂‖)
  have hf_bd (ℓ : ℕ) (z w : Sphere2) : ‖f ℓ z w‖ ≤ u ℓ := by
    have hK1 := ContinuousMap.norm_coe_le_norm K₁ z
    have hK2 := ContinuousMap.norm_coe_le_norm K₂ w
    have hP := Polynomial.abs_legendre_eval_le_one ℓ (inner_mem_Icc_sphere2 z w)
    have hw0 : 0 ≤ C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) :=
      mul_nonneg (hT.spectrum_nonneg ℓ) (by positivity)
    simp only [Real.norm_eq_abs] at hK1 hK2 ⊢
    dsimp [f]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0]
    calc |K₁ z| * |K₂ w| * (C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
          |(Polynomial.legendre ℓ).eval (@inner ℝ _ _ z.1 w.1)|)
        ≤ (‖K₁‖ * ‖K₂‖) * (C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) * 1) := by gcongr
      _ = u ℓ := by dsimp [u]; ring
  have hf_cont (ℓ : ℕ) (z : Sphere2) : Continuous (f ℓ z) :=
    (continuous_const.mul K₂.continuous).mul (continuous_const.mul
      ((continuous_legendrePoly ℓ).comp (continuous_const.inner continuous_subtype_val)))
  have hinner (z : Sphere2) : ∫ w : Sphere2, K₁ z * K₂ w * (∫ ω, T z ω * T w ω ∂P) ∂μS2 =
      ∑' ℓ : ℕ, ∫ w : Sphere2, f ℓ z w ∂μS2 := by
    rw [show (fun w : Sphere2 ↦ K₁ z * K₂ w * (∫ ω, T z ω * T w ω ∂P)) =
        fun w ↦ ∑' ℓ : ℕ, f ℓ z w from funext fun w ↦ by
      rw [hT.covariance_eq z w, ← tsum_mul_left]]
    exact MeasureTheory.integral_tsum (fun ℓ ↦ (hf_cont ℓ z).aestronglyMeasurable)
      (tsum_lintegral_enorm_ne_top_of_bound hu_nn hu_sum fun ℓ w ↦ hf_bd ℓ z w)
  let g : ℕ → Sphere2 → ℝ := fun ℓ z ↦ ∫ w : Sphere2, f ℓ z w ∂μS2
  have hg_cont (ℓ : ℕ) : Continuous (g ℓ) := continuous_iff_continuousAt.mpr fun _ ↦
    continuousAt_of_dominated (bound := fun _ ↦ u ℓ)
      (Filter.Eventually.of_forall fun z ↦ (hf_cont ℓ z).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ Filter.Eventually.of_forall fun w ↦ hf_bd ℓ z w)
      (integrable_const _) (Filter.Eventually.of_forall fun w ↦
        ((K₁.continuous.mul continuous_const).mul (continuous_const.mul
          ((continuous_legendrePoly ℓ).comp
            (continuous_subtype_val.inner continuous_const)))).continuousAt)
  have hg_bd (ℓ : ℕ) (z : Sphere2) : ‖g ℓ z‖ ≤ (4 * Real.pi) * u ℓ := by
    rw [Real.norm_eq_abs]
    calc |∫ w : Sphere2, f ℓ z w ∂μS2|
        ≤ ∫ w : Sphere2, |f ℓ z w| ∂μS2 := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Sphere2, u ℓ ∂μS2 := integral_mono
          ((hf_cont ℓ z).integrable_of_hasCompactSupport (.of_compactSpace _)).abs
          (integrable_const _) fun w ↦ by simpa [Real.norm_eq_abs] using hf_bd ℓ z w
      _ = (4 * Real.pi) * u ℓ := by rw [integral_const, μS2_real_univ, smul_eq_mul]
  rw [integral_sphericalKernelIntegral_mul hT K₁ K₂]
  simp_rw [hinner]
  rw [MeasureTheory.integral_tsum (fun ℓ ↦ (hg_cont ℓ).aestronglyMeasurable)
    (tsum_lintegral_enorm_ne_top_of_bound (fun ℓ ↦ mul_nonneg (by positivity) (hu_nn ℓ))
      (hu_sum.mul_left _) hg_bd)]
  refine tsum_congr fun ℓ ↦ ?_
  have hfact (z : Sphere2) : g ℓ z = C ℓ * (K₁ z * ∫ w : Sphere2, K₂ w *
      (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (@inner ℝ _ _ z.1 w.1)) ∂μS2) := by
    dsimp [g, f]
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by ring)
  simp_rw [hfact, integral_const_mul]

private lemma integral_sphericalKernelIntegral_mul_right_eq_tsum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (K : C(Sphere2, ℝ)) (y : Sphere2) :
    ∫ ω, sphericalKernelIntegral T K ω * T y ω ∂P =
      ∑' ℓ : ℕ, C ℓ * ∫ z : Sphere2, K z * (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (@inner ℝ _ _ z.1 y.1)) ∂μS2 := by
  let f : ℕ → Sphere2 → ℝ := fun ℓ z ↦ K z * (C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
    (Polynomial.legendre ℓ).eval (@inner ℝ _ _ z.1 y.1))
  let u : ℕ → ℝ := fun ℓ ↦ ‖K‖ * (C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)))
  have hu_nn (ℓ : ℕ) : 0 ≤ u ℓ :=
    mul_nonneg (norm_nonneg K) (mul_nonneg (hT.spectrum_nonneg ℓ) (by positivity))
  have hf_bd (ℓ : ℕ) (z : Sphere2) : ‖f ℓ z‖ ≤ u ℓ := by
    have hK := ContinuousMap.norm_coe_le_norm K z
    have hP := Polynomial.abs_legendre_eval_le_one ℓ (inner_mem_Icc_sphere2 z y)
    have hw0 : 0 ≤ C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) :=
      mul_nonneg (hT.spectrum_nonneg ℓ) (by positivity)
    simp only [Real.norm_eq_abs] at hK ⊢
    dsimp [f]
    rw [abs_mul, abs_mul, abs_of_nonneg hw0]
    calc |K z| * (C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
          |(Polynomial.legendre ℓ).eval (@inner ℝ _ _ z.1 y.1)|)
        ≤ ‖K‖ * (C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) * 1) := by gcongr
      _ = u ℓ := by dsimp [u]; ring
  have hf_cont (ℓ : ℕ) : Continuous (f ℓ) := K.continuous.mul (continuous_const.mul
    ((continuous_legendrePoly ℓ).comp (continuous_subtype_val.inner continuous_const)))
  rw [integral_sphericalKernelIntegral_mul_right hT K y,
    show (fun z : Sphere2 ↦ K z * (∫ ω, T z ω * T y ω ∂P)) = fun z ↦ ∑' ℓ : ℕ, f ℓ z from
      funext fun z ↦ by rw [hT.covariance_eq z y, ← tsum_mul_left],
    MeasureTheory.integral_tsum (fun ℓ ↦ (hf_cont ℓ).aestronglyMeasurable)
      (tsum_lintegral_enorm_ne_top_of_bound hu_nn (hT.spectrum_summable.mul_left ‖K‖) hf_bd)]
  refine tsum_congr fun ℓ ↦ ?_
  rw [← integral_const_mul]; congr 1 with z; dsimp [f]; ring

private lemma integral_sphericalKernelIntegral_mul_of_legendre_orth
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (K₁ K₂ : C(Sphere2, ℝ)) (ℓ₂ : ℕ)
    (hK₂ : ∀ (ℓ : ℕ) (z : Sphere2), ∫ w : Sphere2, K₂ w * (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (@inner ℝ _ _ z.1 w.1)) ∂μS2 =
      if ℓ = ℓ₂ then K₂ z else 0) :
    ∫ ω, sphericalKernelIntegral T K₁ ω * sphericalKernelIntegral T K₂ ω ∂P =
      C ℓ₂ * ∫ z : Sphere2, K₁ z * K₂ z ∂μS2 := by
  rw [integral_sphericalKernelIntegral_mul_eq_tsum hT K₁ K₂]
  simp_rw [hK₂]
  rw [show (∑' ℓ : ℕ, C ℓ * ∫ z : Sphere2, K₁ z * (if ℓ = ℓ₂ then K₂ z else 0) ∂μS2) =
      ∑' ℓ : ℕ, if ℓ = ℓ₂ then C ℓ₂ * ∫ z : Sphere2, K₁ z * K₂ z ∂μS2 else 0 from
    tsum_congr fun ℓ ↦ by by_cases h : ℓ = ℓ₂ <;> simp [h], tsum_ite_eq]

private lemma integral_layerKernel_mul_legendreKernel (ℓ₁ ℓ : ℕ) (x z : Sphere2) :
    ∫ w : Sphere2, layerKernel ℓ₁ x w * (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (@inner ℝ _ _ z.1 w.1)) ∂μS2 =
      if ℓ = ℓ₁ then layerKernel ℓ₁ x z else 0 := by
  have h := integral_legendreKernel_mul ℓ₁ ℓ x z
  simp only [eq_comm (a := ℓ₁) (b := ℓ)] at h
  simp_rw [layerKernel_apply]
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
    dsimp only; rw [real_inner_comm z.1 w.1])

private lemma integral_tangentGradKernel_mul_legendreKernel {x v : Sphere2}
    (hxv : @inner ℝ _ _ x.1 v.1 = 0) (ℓ₂ ℓ : ℕ) (z : Sphere2) :
    ∫ w : Sphere2, tangentGradKernel ℓ₂ v x w * (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (@inner ℝ _ _ z.1 w.1)) ∂μS2 =
      if ℓ = ℓ₂ then tangentGradKernel ℓ₂ v x z else 0 := by
  have h := integral_legendrePoly_mul_deriv_legendrePoly (ℓ₁ := ℓ) (ℓ₂ := ℓ₂) hxv z
  simp_rw [tangentGradKernel_apply]
  by_cases hℓ : ℓ = ℓ₂
  · subst hℓ
    simp only [↓reduceIte, real_inner_comm z.1 x.1] at h ⊢
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by dsimp only; rw [mul_comm])
  · simp only [hℓ, ↓reduceIte] at h ⊢
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by dsimp only; rw [mul_comm])

/-- Covariance between the degree-$\ell$ projection $T_\ell(x)$ and the field evaluation $T(y)$. -/
theorem integral_sphericalLayerProj_mul_right
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (ℓ : ℕ) (x y : Sphere2) :
    ∫ ω, sphericalLayerProj T ℓ x ω * T y ω ∂P =
      C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (@inner ℝ _ _ x.1 y.1) := by
  rw [sphericalLayerProj_eq_kernel, integral_sphericalKernelIntegral_mul_right_eq_tsum hT]
  simp_rw [show ∀ (ℓ' : ℕ) (z : Sphere2),
      layerKernel ℓ x z * (((2 * (ℓ' : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ').eval (@inner ℝ _ _ z.1 y.1)) =
      layerKernel ℓ x z * (((2 * (ℓ' : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ').eval (@inner ℝ _ _ y.1 z.1)) from
    fun _ z ↦ by rw [real_inner_comm z.1 y.1], integral_layerKernel_mul_legendreKernel,
    mul_ite, mul_zero, tsum_ite_eq, layerKernel_apply, mul_assoc]

/-- Covariance and orthogonality of spectral-band projections $T_{\ell_1}(x)$ and
$T_{\ell_2}(y)$. -/
theorem integral_sphericalLayerProj_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (ℓ₁ ℓ₂ : ℕ) (x y : Sphere2) :
    ∫ ω, sphericalLayerProj T ℓ₁ x ω * sphericalLayerProj T ℓ₂ y ω ∂P =
      if ℓ₁ = ℓ₂ then
        C ℓ₁ * ((2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi)) *
          (Polynomial.legendre ℓ₁).eval (@inner ℝ _ _ x.1 y.1)
      else 0 := by
  simp_rw [sphericalLayerProj_eq_kernel]
  rw [integral_sphericalKernelIntegral_mul_of_legendre_orth hT (layerKernel ℓ₁ x) (layerKernel ℓ₂ y)
    ℓ₂ (fun ℓ z ↦ integral_layerKernel_mul_legendreKernel ℓ₂ ℓ y z),
    show ∫ z : Sphere2, layerKernel ℓ₁ x z * layerKernel ℓ₂ y z ∂μS2 =
      if ℓ₁ = ℓ₂ then
        ((2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi)) *
          (Polynomial.legendre ℓ₁).eval (@inner ℝ _ _ x.1 y.1)
      else 0 by
    rw [← integral_legendreKernel_mul ℓ₁ ℓ₂ x y]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      simp [layerKernel_apply, real_inner_comm z.1 y.1])]
  split_ifs with h <;> simp [h, mul_assoc]

/-- Cross-covariance between $T_{\ell_1}(y)$ and the tangent-gradient projection
$\partial_v T_{\ell_2}(x)$ for $v \perp x$. -/
theorem integral_sphericalLayerProj_mul_tangentGradProj
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (ℓ₁ ℓ₂ : ℕ) (y : Sphere2) {x v : Sphere2} (hxv : @inner ℝ _ _ x.1 v.1 = 0) :
    ∫ ω, sphericalLayerProj T ℓ₁ y ω * tangentGradProj T ℓ₂ v x ω ∂P =
      if ℓ₁ = ℓ₂ then
        C ℓ₁ * (((2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi)) *
          deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ₁).eval s) (@inner ℝ _ _ y.1 x.1) *
          @inner ℝ _ _ v.1 y.1)
      else 0 := by
  simp_rw [sphericalLayerProj_eq_kernel, tangentGradProj_eq_kernel]
  rw [integral_sphericalKernelIntegral_mul_of_legendre_orth hT (layerKernel ℓ₁ y)
    (tangentGradKernel ℓ₂ v x) ℓ₂ (integral_tangentGradKernel_mul_legendreKernel hxv ℓ₂),
    show ∫ z : Sphere2, layerKernel ℓ₁ y z * tangentGradKernel ℓ₂ v x z ∂μS2 = _ from
      integral_legendrePoly_mul_deriv_legendrePoly hxv y]
  split_ifs with h <;> simp [h]

/-- Covariance and orthogonality of tangent-gradient projections $\partial_{v_1} T_{\ell_1}(x)$ and
$\partial_{v_2} T_{\ell_2}(x)$ at $v_1, v_2 \perp x$. -/
theorem integral_tangentGradProj_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (ℓ₁ ℓ₂ : ℕ) {x v₁ v₂ : Sphere2} (hx₁ : @inner ℝ _ _ x.1 v₁.1 = 0)
    (hx₂ : @inner ℝ _ _ x.1 v₂.1 = 0) :
    ∫ ω, tangentGradProj T ℓ₁ v₁ x ω * tangentGradProj T ℓ₂ v₂ x ω ∂P =
      if ℓ₁ = ℓ₂ then
        C ℓ₁ * (((2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi)) *
          ((ℓ₁ : ℝ) * ((ℓ₁ : ℝ) + 1) / 2) * @inner ℝ _ _ v₁.1 v₂.1)
      else 0 := by
  simp_rw [tangentGradProj_eq_kernel]
  rw [integral_sphericalKernelIntegral_mul_of_legendre_orth hT (tangentGradKernel ℓ₁ v₁ x)
    (tangentGradKernel ℓ₂ v₂ x) ℓ₂ (integral_tangentGradKernel_mul_legendreKernel hx₂ ℓ₂),
    show ∫ z : Sphere2, tangentGradKernel ℓ₁ v₁ x z * tangentGradKernel ℓ₂ v₂ x z ∂μS2 = _ from
      integral_deriv_legendrePoly_mul_deriv_legendrePoly hx₁ hx₂]
  split_ifs with h <;> simp [h]

private lemma memLp_finset_sum_proj {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      convert (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) using 1
      ext ω; exact Finset.sum_insert ha

/-- $L^2(\mathbb{P})$ Karhunen–Loève convergence of the spectral-band partial sums
$\sum_{\ell < L} T_\ell(x) \to T(x)$ at every $x \in \mathbb{S}^2$. -/
theorem tendsto_l2_sum_sphericalLayerProj
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (x : Sphere2) :
    Tendsto (fun L : ℕ ↦ ∫ ω, (T x ω - ∑ ℓ ∈ Finset.range L, sphericalLayerProj T ℓ x ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun ℓ ↦ C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi))
  let S : ℕ → Ω → ℝ := fun L ω ↦ ∑ ℓ ∈ Finset.range L, sphericalLayerProj T ℓ x ω
  have hS_mem (L : ℕ) : MemLp (S L) 2 P :=
    memLp_finset_sum_proj (Finset.range L) fun ℓ _ ↦ memLp_two_sphericalLayerProj hT ℓ x
  have heq (L : ℕ) :
      ∫ ω, (T x ω - S L ω) ^ 2 ∂P = (∑' ℓ : ℕ, a ℓ) - ∑ ℓ ∈ Finset.range L, a ℓ := by
    have h1 : Integrable (fun ω ↦ T x ω * T x ω) P :=
      (hT.memLp_two x).integrable_mul (hT.memLp_two x)
    have h2 : Integrable (fun ω ↦ 2 * (S L ω * T x ω)) P :=
      ((hS_mem L).integrable_mul (hT.memLp_two x)).const_mul 2
    have h12 : Integrable (fun ω ↦ T x ω * T x ω - 2 * (S L ω * T x ω)) P := h1.sub h2
    have hSS_int : Integrable (fun ω ↦ S L ω * S L ω) P := (hS_mem L).integrable_mul (hS_mem L)
    have hST : ∫ ω, S L ω * T x ω ∂P = ∑ ℓ ∈ Finset.range L, a ℓ := by
      have hint_ℓ (ℓ : ℕ) : Integrable (fun ω ↦ sphericalLayerProj T ℓ x ω * T x ω) P :=
        (memLp_two_sphericalLayerProj hT ℓ x).integrable_mul (hT.memLp_two x)
      rw [show (fun ω ↦ S L ω * T x ω) =
          fun ω ↦ ∑ ℓ ∈ Finset.range L, sphericalLayerProj T ℓ x ω * T x ω from funext fun ω ↦ by
        dsimp [S]; rw [Finset.sum_mul]]
      rw [integral_finsetSum (Finset.range L) fun ℓ _ ↦ hint_ℓ ℓ]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have h := integral_sphericalLayerProj_mul_right hT ℓ x x
      rw [inner_self_sphere2, Polynomial.legendre_eval_one, mul_one] at h
      exact h
    have hSS : ∫ ω, S L ω * S L ω ∂P = ∑ ℓ ∈ Finset.range L, a ℓ := by
      have hint_ℓ₂ (ℓ₁ ℓ₂ : ℕ) :
          Integrable (fun ω ↦ sphericalLayerProj T ℓ₁ x ω * sphericalLayerProj T ℓ₂ x ω) P :=
        (memLp_two_sphericalLayerProj hT ℓ₁ x).integrable_mul (memLp_two_sphericalLayerProj hT ℓ₂ x)
      rw [show (fun ω ↦ S L ω * S L ω) = fun ω ↦
          ∑ ℓ₁ ∈ Finset.range L, ∑ ℓ₂ ∈ Finset.range L,
            sphericalLayerProj T ℓ₁ x ω * sphericalLayerProj T ℓ₂ x ω from funext fun ω ↦ by
        dsimp [S]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _]
      rw [integral_finsetSum (Finset.range L) fun ℓ₁ _ ↦
        integrable_finsetSum (Finset.range L) fun ℓ₂ _ ↦ hint_ℓ₂ ℓ₁ ℓ₂]
      refine Finset.sum_congr rfl fun ℓ₁ hℓ₁ ↦ ?_
      rw [integral_finsetSum (Finset.range L) fun ℓ₂ _ ↦ hint_ℓ₂ ℓ₁ ℓ₂]
      simp_rw [integral_sphericalLayerProj_mul hT _ _ x x, inner_self_sphere2,
        Polynomial.legendre_eval_one, mul_one]
      simp [a, Finset.mem_range.mp hℓ₁]
    rw [show (fun ω ↦ (T x ω - S L ω) ^ 2) = fun ω ↦
        (T x ω * T x ω - 2 * (S L ω * T x ω)) + S L ω * S L ω from funext fun ω ↦ by ring,
      integral_add h12 hSS_int, integral_sub h1 h2, integral_const_mul,
      show ∫ ω, T x ω * T x ω ∂P = ∑' ℓ : ℕ, a ℓ from by
        have h := hT.covariance_eq x x
        simp only [inner_self_sphere2] at h
        simp_rw [Polynomial.legendre_eval_one, mul_one] at h
        exact h,
      hST, hSS]
    ring
  rw [show (fun L : ℕ ↦ ∫ ω, (T x ω - ∑ ℓ ∈ Finset.range L, sphericalLayerProj T ℓ x ω) ^ 2 ∂P) =
      fun L ↦ (∑' ℓ : ℕ, a ℓ) - ∑ ℓ ∈ Finset.range L, a ℓ from funext heq]
  simpa [a] using (tendsto_const_nhds (x := ∑' ℓ : ℕ, a ℓ)).sub
    hT.spectrum_summable.hasSum.tendsto_sum_nat

/-- Joint Gaussianity of the field $T$, all spectral-band projections $T_\ell(x)$, and all
tangent-gradient projections $\partial_v T_\ell(x)$. -/
theorem isGaussianProcess_sphericalLayerProj_and_tangentGradProj
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C) :
    IsGaussianProcess (Sum.elim T (Sum.elim
      (fun p : ℕ × Sphere2 ↦ sphericalLayerProj T p.1 p.2)
      (fun q : ℕ × Sphere2 × Sphere2 ↦ tangentGradProj T q.1 q.2.1 q.2.2))) P := by
  let f : Sphere2 ⊕ (ℕ × Sphere2) ⊕ (ℕ × Sphere2 × Sphere2) → Sphere2 ⊕ C(Sphere2, ℝ) :=
    Sum.elim Sum.inl (Sum.elim (fun p ↦ Sum.inr (layerKernel p.1 p.2))
      (fun q ↦ Sum.inr (tangentGradKernel q.1 q.2.1 q.2.2)))
  rw [show Sum.elim T (Sum.elim
        (fun p : ℕ × Sphere2 ↦ sphericalLayerProj T p.1 p.2)
        (fun q : ℕ × Sphere2 × Sphere2 ↦ tangentGradProj T q.1 q.2.1 q.2.2)) =
      (Sum.elim T (fun K : C(Sphere2, ℝ) ↦ sphericalKernelIntegral T K)) ∘ f from by
    ext u ω; rcases u with x | p | q <;> rfl]
  exact (isGaussianProcess_fieldOrKernel hT).comp_right f

/-- Mutual independence across harmonic degrees $\ell \in \mathbb{N}$ of the joint family of
spectral-band projections $\{T_\ell(d_i)\}_{i \in \iota_1}$ and tangent-gradient projections
$\{\partial_{v_j} T_\ell(x)\}_{j \in \iota_2}$ at $x \in \mathbb{S}^2$ with $v_j \perp x$. -/
theorem iIndepFun_sphericalLayerProj_and_tangentGradProj
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (d : ι₁ → Sphere2) (x : Sphere2) (v : ι₂ → Sphere2)
    (hv : ∀ j : ι₂, @inner ℝ _ _ x.1 (v j).1 = 0) :
    iIndepFun (fun (ℓ : ℕ) ω (u : ι₁ ⊕ ι₂) ↦ Sum.elim
      (fun i ↦ sphericalLayerProj T ℓ (d i) ω)
      (fun j ↦ tangentGradProj T ℓ (v j) x ω) u) P := by
  let X : ℕ → ι₁ ⊕ ι₂ → Ω → ℝ := fun ℓ u ω ↦ Sum.elim
    (fun i ↦ sphericalLayerProj T ℓ (d i) ω) (fun j ↦ tangentGradProj T ℓ (v j) x ω) u
  let g : ((_ : ℕ) × (ι₁ ⊕ ι₂)) → Sphere2 ⊕ (ℕ × Sphere2) ⊕ (ℕ × Sphere2 × Sphere2) :=
    fun ⟨ℓ, u⟩ ↦ Sum.elim (fun i ↦ Sum.inr (Sum.inl (ℓ, d i)))
      (fun j ↦ Sum.inr (Sum.inr (ℓ, v j, x))) u
  have hX_gp : IsGaussianProcess (fun (p : (_ : ℕ) × (ι₁ ⊕ ι₂)) ω ↦ X p.1 p.2 ω) P := by
    rw [show (fun (p : (_ : ℕ) × (ι₁ ⊕ ι₂)) ω ↦ X p.1 p.2 ω) =
        (Sum.elim T (Sum.elim
          (fun p : ℕ × Sphere2 ↦ sphericalLayerProj T p.1 p.2)
          (fun q : ℕ × Sphere2 × Sphere2 ↦ tangentGradProj T q.1 q.2.1 q.2.2))) ∘ g from by
      ext ⟨ℓ, u⟩ ω; cases u <;> rfl]
    exact (isGaussianProcess_sphericalLayerProj_and_tangentGradProj hT).comp_right g
  have hX_meas (ℓ : ℕ) (u : ι₁ ⊕ ι₂) : Measurable (X ℓ u) :=
    Sum.rec (fun i ↦ measurable_sphericalLayerProj hT ℓ (d i))
      (fun j ↦ measurable_tangentGradProj hT ℓ (v j) x) u
  have hX_mem (ℓ : ℕ) (u : ι₁ ⊕ ι₂) : MemLp (X ℓ u) 2 P :=
    Sum.rec (fun i ↦ memLp_two_sphericalLayerProj hT ℓ (d i))
      (fun j ↦ memLp_two_tangentGradProj hT ℓ (v j) x) u
  have hX_mean (ℓ : ℕ) (u : ι₁ ⊕ ι₂) : ∫ ω, X ℓ u ω ∂P = 0 :=
    Sum.rec (fun i ↦ integral_sphericalLayerProj_eq_zero hT ℓ (d i))
      (fun j ↦ integral_tangentGradProj_eq_zero hT ℓ (v j) x) u
  refine hX_gp.iIndepFun_of_covariance_eq_zero (fun ℓ u ↦ (hX_meas ℓ u).aemeasurable)
    fun ℓ₁ ℓ₂ hne u₁ u₂ ↦ ?_
  rw [ProbabilityTheory.covariance_eq_sub (hX_mem ℓ₁ u₁) (hX_mem ℓ₂ u₂),
    hX_mean ℓ₁ u₁, hX_mean ℓ₂ u₂, zero_mul, sub_zero]
  rcases u₁ with i₁ | j₁ <;> rcases u₂ with i₂ | j₂
  · simp [X, integral_sphericalLayerProj_mul hT ℓ₁ ℓ₂ (d i₁) (d i₂), hne]
  · simp [X, integral_sphericalLayerProj_mul_tangentGradProj hT ℓ₁ ℓ₂ (d i₁) (hv j₂), hne]
  · simpa [X, mul_comm, hne.symm] using
      integral_sphericalLayerProj_mul_tangentGradProj hT ℓ₂ ℓ₁ (d i₂) (hv j₁)
  · simp [X, integral_tangentGradProj_mul hT ℓ₁ ℓ₂ (hv j₁) (hv j₂), hne]

/-- Mutual independence of the spectral-band processes $\{T_\ell(d_i)\}_{i \in \iota}$ across
harmonic degrees $\ell \in \mathbb{N}$. -/
theorem iIndepFun_sphericalLayerProj
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (d : ι → Sphere2) :
    iIndepFun (fun (ℓ : ℕ) ω (i : ι) ↦ sphericalLayerProj T ℓ (d i) ω) P :=
  (iIndepFun_sphericalLayerProj_and_tangentGradProj hT d baseSpherePt Empty.elim
    fun j ↦ j.elim).comp (fun _ f i ↦ f (Sum.inl i))
    (fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

/-- Mutual independence of the tangent-gradient projections
$\{\partial_{v_j} T_\ell(x)\}_{j \in \iota}$ across harmonic degrees $\ell \in \mathbb{N}$. -/
theorem iIndepFun_tangentGradProj
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (x : Sphere2) (v : ι → Sphere2) (hv : ∀ j : ι, @inner ℝ _ _ x.1 (v j).1 = 0) :
    iIndepFun (fun (ℓ : ℕ) ω (j : ι) ↦ tangentGradProj T ℓ (v j) x ω) P :=
  (iIndepFun_sphericalLayerProj_and_tangentGradProj hT Empty.elim x v hv).comp
    (fun _ f j ↦ f (Sum.inr j)) (fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

end Papers.arxiv_2508_08562
