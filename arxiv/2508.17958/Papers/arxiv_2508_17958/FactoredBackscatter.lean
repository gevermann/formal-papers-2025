module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelo Passariello, "Stochastic Backscatter
   Model for Unstructured Solvers", arXiv:2508.17958 (v1), https://arxiv.org/abs/2508.17958.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17958.Correlation
public import Papers.arxiv_2508_17958.Defs
public import Papers.arxiv_2508_17958.FactoredGreen
public import Papers.arxiv_2508_17958.SphericalFourier
public import Papers.arxiv_2508_17958.WhiteNoise

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Kok Covariance Analysis, Divergent Fourier Integral, and Non-Vacuous Witnesses

Formalization of the exact Kok (2017) spatial and space-time factored covariance and its
`O(‖x - y‖³)` isotropic Gaussian expansion, `L¹` non-integrability of `(1 + b² ‖κ‖²)⁻¹`,
iterated spherical integral convergence, and unconditional joint-hypothesis witnesses for
*Stochastic Backscatter Model for Unstructured Solvers* (`arXiv:2508.17958v1`), under standard
Lean axioms.

## Main declarations

- `factoredDifferentialSpatial_covariance`, `factoredDifferential_covariance`,
  `factoredDifferentialSpatial_covariance_sub_gaussian_isBigO`,
  `factoredDifferential_covariance_sub_gaussian_isBigO`: exact Kok (2017) covariances and
  `O(‖x - y‖³)` isotropic Gaussian approximation.
- `not_integrable_cexp_div_one_add_sq_norm`, `tendsto_spherical_integral_screenedGreen_invFourier`,
  `tendsto_spherical_radial_polar_screenedGreen_invFourier`,
  `smoothedDifferentialSpatial_covariance_nonvacuous`,
  `factoredDifferentialSpatial_covariance_nonvacuous`,
  `smoothedDifferential_covariance_nonvacuous`, `factoredDifferential_covariance_nonvacuous`:
  `L¹` divergence of `(1 + b² ‖κ‖²)⁻¹`, iterated spherical convergence, and non-vacuous
  joint-hypothesis witnesses.

## Source correspondence

Compiled source `template_Article.tex` (`arXiv:2508.17958v1`):

- Eq. (8) (`eq:green`, line 73) & Eq. (20) (`eq:green2`, line 135):
  `not_integrable_cexp_div_one_add_sq_norm`, `tendsto_spherical_integral_screenedGreen_invFourier`,
  `tendsto_spherical_radial_polar_screenedGreen_invFourier`.
- Eq. (34) (line 213): `factoredDifferentialSpatial_covariance`, `factoredDifferential_covariance`,
  `factoredDifferentialSpatial_covariance_sub_gaussian_isBigO`,
  `factoredDifferential_covariance_sub_gaussian_isBigO`.
- Non-vacuous joint-hypothesis witnesses: `smoothedDifferentialSpatial_covariance_nonvacuous`,
  `factoredDifferentialSpatial_covariance_nonvacuous`,
  `smoothedDifferential_covariance_nonvacuous`, `factoredDifferential_covariance_nonvacuous`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17958

open Asymptotics Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Factored Covariance and Kok (2017) `O(‖x - y‖³)` Expansion -/

section FactoredCovariance

private lemma factoredGreen1D_neg (b x : ℝ) : factoredGreen1D b (-x) = factoredGreen1D b x := by
  simp [factoredGreen1D_def]

private lemma factoredGreen_neg (b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    factoredGreen b (-x) = factoredGreen b x := by
  simp [factoredGreen_def, factoredGreen1D_neg]

private lemma rpow_three_halves_sq {b : ℝ} (hb : 0 < b) :
    (8 * b ^ (3 / 2 : ℝ)) * (8 * b ^ (3 / 2 : ℝ)) = 64 * b ^ 3 := by
  have hpow : b ^ (3 / 2 : ℝ) * b ^ (3 / 2 : ℝ) = b ^ 3 := by
    rw [← Real.rpow_add hb, show (3 / 2 : ℝ) + (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  calc (8 * b ^ (3 / 2 : ℝ)) * (8 * b ^ (3 / 2 : ℝ))
      = 64 * (b ^ (3 / 2 : ℝ) * b ^ (3 / 2 : ℝ)) := by ring
    _ = 64 * b ^ 3 := by rw [hpow]

private lemma integral_factoredGreen_mul_eq_selfConv (b : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    (∫ x' : EuclideanSpace ℝ (Fin 3), factoredGreen b (x - x') * factoredGreen b (y - x')) =
      ∫ r' : EuclideanSpace ℝ (Fin 3), factoredGreen b ((x - y) - r') * factoredGreen b r' := by
  rw [← integral_add_right_eq_self
    (fun x' : EuclideanSpace ℝ (Fin 3) ↦ factoredGreen b (x - x') * factoredGreen b (y - x')) y]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r' ↦ ?_)
  dsimp only
  have h1 : x - (r' + y) = (x - y) - r' := by abel
  have h2 : y - (r' + y) = -r' := by abel
  rw [h1, h2, factoredGreen_neg]

/-- Spatial covariance of the factored stochastic differentials equals Kok's (2017) correlation
kernel `kokApproxCorrelation b (x - y)`. -/
theorem factoredDifferentialSpatial_covariance
    {Ω : Type*} [MeasurableSpace Ω] {V : SpatialNoiseH →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hV : ProbabilityTheory.IsIsonormalProcess V P) {b : ℝ} (hb : 0 < b)
    (i j : Fin 3) (x y : EuclideanSpace ℝ (Fin 3)) :
    ∫ ω, factoredDifferentialSpatial V b hb i x ω *
        factoredDifferentialSpatial V b hb j y ω ∂P =
      if i = j then kokApproxCorrelation b (x - y) else 0 := by
  simp_rw [factoredDifferentialSpatial_apply]
  rw [hV.integral_mul (factoredSpatialKernel b hb i x) (factoredSpatialKernel b hb j y),
    PiLp.inner_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Finset.sum_eq_single i]
    · rw [L2.inner_def]
      have hae : (fun x' : EuclideanSpace ℝ (Fin 3) ↦
            inner ℝ (factoredSpatialKernel b hb i x i x')
              (factoredSpatialKernel b hb i y i x')) =ᵐ[volume]
          fun x' ↦ (64 * b ^ 3) * (factoredGreen b (x - x') * factoredGreen b (y - x')) := by
        filter_upwards [coeFn_factoredSpatialKernel_self b hb i x,
          coeFn_factoredSpatialKernel_self b hb i y] with x' hx' hy'
        rw [hx', hy', RCLike.inner_apply, starRingEnd_apply, star_trivial]
        calc (8 * b ^ (3 / 2 : ℝ) * factoredGreen b (y - x')) *
              (8 * b ^ (3 / 2 : ℝ) * factoredGreen b (x - x'))
            = ((8 * b ^ (3 / 2 : ℝ)) * (8 * b ^ (3 / 2 : ℝ))) *
                (factoredGreen b (x - x') * factoredGreen b (y - x')) := by ring
          _ = 64 * b ^ 3 * (factoredGreen b (x - x') * factoredGreen b (y - x')) := by
              rw [rpow_three_halves_sq hb]
      rw [integral_congr_ae hae, integral_const_mul,
        integral_factoredGreen_mul_eq_selfConv b x y,
        factoredGreen_self_convolution_scaled hb (x - y)]
    · intro k _ hki; simp [factoredSpatialKernel_apply, hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = i
    · have hkj : k ≠ j := fun h ↦ hij (hki ▸ h)
      simp [factoredSpatialKernel_apply, hkj]
    · simp [factoredSpatialKernel_apply, hki]

/-- Space-time covariance of the factored stochastic differentials tested against `ψ₁, ψ₂`. -/
theorem factoredDifferential_covariance
    {Ω : Type*} [MeasurableSpace Ω] {V : SpaceTimeNoiseH →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hV : ProbabilityTheory.IsIsonormalProcess V P) {b : ℝ} (hb : 0 < b)
    (i j : Fin 3) (x y : EuclideanSpace ℝ (Fin 3))
    (ψ₁ ψ₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ ω, factoredDifferential V b hb i x ψ₁ ω *
        factoredDifferential V b hb j y ψ₂ ω ∂P =
      if i = j then (∫ t : ℝ, ψ₁ t * ψ₂ t) * kokApproxCorrelation b (x - y) else 0 := by
  simp_rw [factoredDifferential_apply]
  rw [hV.integral_mul (factoredTimeTestKernel b hb i x ψ₁) (factoredTimeTestKernel b hb j y ψ₂),
    PiLp.inner_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Finset.sum_eq_single i]
    · rw [L2.inner_def]
      have hae : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
            inner ℝ (factoredTimeTestKernel b hb i x ψ₁ i p)
              (factoredTimeTestKernel b hb i y ψ₂ i p)) =ᵐ[volume]
          fun p ↦ (64 * b ^ 3) *
            ((factoredGreen b (x - p.1) * factoredGreen b (y - p.1)) * (ψ₁ p.2 * ψ₂ p.2)) := by
        filter_upwards [coeFn_factoredTimeTestKernel_self b hb i x ψ₁,
          coeFn_factoredTimeTestKernel_self b hb i y ψ₂] with p hp₁ hp₂
        rw [hp₁, hp₂, RCLike.inner_apply, starRingEnd_apply, star_trivial]
        calc (8 * b ^ (3 / 2 : ℝ) * factoredGreen b (y - p.1) * ψ₂ p.2) *
              (8 * b ^ (3 / 2 : ℝ) * factoredGreen b (x - p.1) * ψ₁ p.2)
            = ((8 * b ^ (3 / 2 : ℝ)) * (8 * b ^ (3 / 2 : ℝ))) *
                ((factoredGreen b (x - p.1) * factoredGreen b (y - p.1)) * (ψ₁ p.2 * ψ₂ p.2)) :=
              by ring
          _ = 64 * b ^ 3 *
                ((factoredGreen b (x - p.1) * factoredGreen b (y - p.1)) * (ψ₁ p.2 * ψ₂ p.2)) :=
              by rw [rpow_three_halves_sq hb]
      rw [integral_congr_ae hae, integral_const_mul, Measure.volume_eq_prod,
        integral_prod_mul (fun x' ↦ factoredGreen b (x - x') * factoredGreen b (y - x'))
          (fun t ↦ ψ₁ t * ψ₂ t),
        integral_factoredGreen_mul_eq_selfConv b x y]
      calc 64 * b ^ 3 *
            ((∫ r', factoredGreen b ((x - y) - r') * factoredGreen b r') *
              ∫ t : ℝ, ψ₁ t * ψ₂ t)
          = (∫ t : ℝ, ψ₁ t * ψ₂ t) *
              (64 * b ^ 3 * ∫ r', factoredGreen b ((x - y) - r') * factoredGreen b r') := by ring
        _ = (∫ t : ℝ, ψ₁ t * ψ₂ t) * kokApproxCorrelation b (x - y) := by
            rw [factoredGreen_self_convolution_scaled hb (x - y)]
    · intro k _ hki; simp [factoredTimeTestKernel_apply, hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = i
    · have hkj : k ≠ j := fun h ↦ hij (hki ▸ h)
      simp [factoredTimeTestKernel_apply, hkj]
    · simp [factoredTimeTestKernel_apply, hki]

/-- Short-range `O(‖x - y‖³)` approximation of the spatial factored covariance by the isotropic
Gaussian correlation kernel. -/
theorem factoredDifferentialSpatial_covariance_sub_gaussian_isBigO
    {Ω : Type*} [MeasurableSpace Ω] {V : SpatialNoiseH →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hV : ProbabilityTheory.IsIsonormalProcess V P) {b : ℝ} (hb : 0 < b)
    (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (∫ ω, factoredDifferentialSpatial V b hb i x ω *
          factoredDifferentialSpatial V b hb i y ω ∂P) -
        gaussianCorrelation b (x - y)) =O[𝓝 y]
      fun x ↦ ‖x - y‖ ^ 3 := by
  have hsub : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ x - y) (𝓝 y)
      (𝓝 (0 : EuclideanSpace ℝ (Fin 3))) := tendsto_sub_nhds_zero_iff.mpr tendsto_id
  have hcomp := (kokApproxCorrelation_sub_gaussianCorrelation_isBigO hb).comp_tendsto hsub
  refine hcomp.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only [Function.comp_apply]
  rw [factoredDifferentialSpatial_covariance hV hb i i x y]
  simp only [↓reduceIte]

/-- Short-range `O(‖x - y‖³)` approximation of the space-time factored covariance by the
isotropic Gaussian correlation kernel. -/
theorem factoredDifferential_covariance_sub_gaussian_isBigO
    {Ω : Type*} [MeasurableSpace Ω] {V : SpaceTimeNoiseH →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hV : ProbabilityTheory.IsIsonormalProcess V P) {b : ℝ} (hb : 0 < b)
    (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3))
    (ψ₁ ψ₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (∫ ω, factoredDifferential V b hb i x ψ₁ ω *
          factoredDifferential V b hb i y ψ₂ ω ∂P) -
        (∫ t : ℝ, ψ₁ t * ψ₂ t) * gaussianCorrelation b (x - y)) =O[𝓝 y]
      fun x ↦ ‖x - y‖ ^ 3 := by
  have hsub : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ x - y) (𝓝 y)
      (𝓝 (0 : EuclideanSpace ℝ (Fin 3))) := tendsto_sub_nhds_zero_iff.mpr tendsto_id
  have hcomp := ((kokApproxCorrelation_sub_gaussianCorrelation_isBigO hb).comp_tendsto
    hsub).const_mul_left (∫ t : ℝ, ψ₁ t * ψ₂ t)
  refine hcomp.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only [Function.comp_apply]
  rw [factoredDifferential_covariance hV hb i i x y ψ₁ ψ₂]
  simp only [↓reduceIte]
  ring

end FactoredCovariance

/-! ### 2. Non-Integrability, Spherical Convergence, and Non-Vacuous Witnesses -/

section NonIntegrabilityAndWitnesses

/-- The 3D inverse Fourier integrand `κ ↦ exp (i ⟪κ, x⟫) / (1 + b² ‖κ‖²)` is not Lebesgue
integrable on `ℝ³` for `b ≠ 0`. -/
theorem not_integrable_cexp_div_one_add_sq_norm {b : ℝ} (hb : b ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ¬ Integrable (fun κ : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)) / ((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ)) volume := by
  intro hint
  let f : ℝ → ℝ := fun r ↦ (1 + b ^ 2 * r ^ 2)⁻¹
  have hnorm : Integrable (fun κ : EuclideanSpace ℝ (Fin 3) ↦ f ‖κ‖) volume := by
    refine hint.norm.congr (Filter.Eventually.of_forall fun κ ↦ ?_)
    dsimp only [f]
    rw [norm_div,
      show Complex.I * (⟪κ, x⟫_ℝ : ℂ) = ((⟪κ, x⟫_ℝ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), one_div]
  rw [MeasureTheory.integrable_fun_norm_addHaar
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
    finrank_euclideanSpace_fin] at hnorm
  simp_rw [smul_eq_mul, f] at hnorm
  have hIoi1 : IntegrableOn (fun r : ℝ ↦ r ^ 2 * (1 + b ^ 2 * r ^ 2)⁻¹) (Set.Ioi 1) volume :=
    hnorm.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 + b ^ 2)⁻¹) (Set.Ioi 1) volume := by
    refine hIoi1.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
    have hr0 : 0 < r := zero_lt_one.trans hr
    rw [Real.norm_of_nonneg (by positivity)]
    have hden : 1 + b ^ 2 * r ^ 2 ≤ (1 + b ^ 2) * r ^ 2 := by
      have hr2 : 1 ≤ r ^ 2 := by nlinarith
      nlinarith [sq_nonneg b]
    calc (1 + b ^ 2)⁻¹ = r ^ 2 * ((1 + b ^ 2) * r ^ 2)⁻¹ := by
          field_simp [hr0.ne', show (1 + b ^ 2 : ℝ) ≠ 0 by positivity]
      _ ≤ r ^ 2 * (1 + b ^ 2 * r ^ 2)⁻¹ := by gcongr
  rw [integrableOn_const_iff] at hconst_int
  rcases hconst_int with h0 | htop
  · rw [eNorm_eq_zero] at h0
    have hne : (1 + b ^ 2 : ℝ) ≠ 0 := by positivity
    exact absurd h0 (inv_ne_zero hne)
  · have hvol : (volume : Measure ℝ) (Set.Ioi 1) = ⊤ := Real.volume_Ioi
    rw [hvol] at htop
    exact lt_irrefl ⊤ htop

/-- Convergence of the iterated spherical-coordinate inverse Fourier integral (`Eq. (20)`) to
`screenedGreen b x` as `R → ∞` for `x ≠ 0`. -/
theorem tendsto_spherical_integral_screenedGreen_invFourier {b : ℝ} (hb : 0 < b)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    Tendsto
      (fun R : ℝ ↦ ((2 * Real.pi)⁻¹ ^ 3 : ℂ) *
        ∫ _ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi, ∫ r in (0 : ℝ)..R,
          (Complex.exp (Complex.I * (r : ℂ) * (‖x‖ : ℂ) * (Real.cos θ : ℂ)) /
            ((1 + b ^ 2 * r ^ 2 : ℝ) : ℂ)) * ((r ^ 2 * Real.sin θ : ℝ) : ℂ))
      atTop (𝓝 (screenedGreen b x : ℂ)) := by
  refine (tendsto_ball_integral_screenedGreen_invFourier hb hx).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  let w : ℝ → ℝ := fun r ↦ (1 + b ^ 2 * r ^ 2)⁻¹
  have hw : ContinuousOn w (Set.Icc 0 R) :=
    (Continuous.inv₀ (by fun_prop) fun r ↦ by positivity).continuousOn
  have hball :
      (∫ κ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)) / ((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ)) =
      ∫ κ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)) * (w ‖κ‖ : ℂ) :=
    setIntegral_congr_fun measurableSet_ball fun κ _ ↦ by simp [w, div_eq_mul_inv]
  have hsph :
      (∫ _ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi, ∫ r in (0 : ℝ)..R,
        (Complex.exp (Complex.I * (r : ℂ) * (‖x‖ : ℂ) * (Real.cos θ : ℂ)) /
          ((1 + b ^ 2 * r ^ 2 : ℝ) : ℂ)) * ((r ^ 2 * Real.sin θ : ℝ) : ℂ)) =
      ∫ _ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi, ∫ r in (0 : ℝ)..R,
        Complex.exp (Complex.I * (r : ℂ) * (‖x‖ : ℂ) * (Real.cos θ : ℂ)) *
          (w r : ℂ) * ((r ^ 2 * Real.sin θ : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp [w, div_eq_mul_inv]
  rw [hball, hsph, integral_ball_exp_inner_mul_radial hR hx hw,
    integral_spherical_three_exp_inner_mul_radial hR hx hw]

/-- Convergence of the iterated spherical-coordinate inverse Fourier integral (`Eq. (20)`)
in outer-azimuthal, middle-radial, inner-polar order `(φ, r, θ)` to `screenedGreen b x`
as `R → ∞` for `x ≠ 0`. -/
theorem tendsto_spherical_radial_polar_screenedGreen_invFourier {b : ℝ} (hb : 0 < b)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    Tendsto
      (fun R : ℝ ↦ ((2 * Real.pi)⁻¹ ^ 3 : ℂ) *
        ∫ _ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi,
          (Complex.exp (Complex.I * (r : ℂ) * (‖x‖ : ℂ) * (Real.cos θ : ℂ)) /
            ((1 + b ^ 2 * r ^ 2 : ℝ) : ℂ)) * ((r ^ 2 * Real.sin θ : ℝ) : ℂ))
      atTop (𝓝 (screenedGreen b x : ℂ)) := by
  refine (tendsto_spherical_integral_screenedGreen_invFourier hb hx).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  congr 1
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
  rw [Set.uIoc_of_le Real.pi_pos.le, Set.uIoc_of_le hR]
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      (Complex.exp (Complex.I * (p.2 : ℂ) * (‖x‖ : ℂ) * (Real.cos p.1 : ℂ)) /
        ((1 + b ^ 2 * p.2 ^ 2 : ℝ) : ℂ)) * ((p.2 ^ 2 * Real.sin p.1 : ℝ) : ℂ)) := by
    refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_) (by fun_prop)
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- Non-vacuous joint-hypothesis witness for `smoothedDifferentialSpatial_covariance`. -/
theorem smoothedDifferentialSpatial_covariance_nonvacuous :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (V : SpatialNoiseH →ₗ[ℝ] (Ω → ℝ)) (b : ℝ) (x y : EuclideanSpace ℝ (Fin 3))
      (hb : 0 < b),
      x ≠ y ∧ ProbabilityTheory.IsIsonormalProcess V P ∧
        ∀ i j : Fin 3,
          ∫ ω, smoothedDifferentialSpatial V b hb i x ω *
              smoothedDifferentialSpatial V b hb j y ω ∂P =
            if i = j then (8 / Real.pi) * Real.exp (-‖x - y‖ / b) else 0 := by
  obtain ⟨Ω, hnt, hm, P, V, hV⟩ := exists_isIsonormalProcess_spatialNoiseH
  let x : EuclideanSpace ℝ (Fin 3) := 0
  let y : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hxy : x ≠ y := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h
    simp [x, y] at h0
  exact ⟨Ω, hnt, hm, P, V, 1, x, y, zero_lt_one, hxy, hV,
    fun i j ↦ smoothedDifferentialSpatial_covariance hV zero_lt_one i j x y⟩

/-- Non-vacuous joint-hypothesis witness for `factoredDifferentialSpatial_covariance`. -/
theorem factoredDifferentialSpatial_covariance_nonvacuous :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (V : SpatialNoiseH →ₗ[ℝ] (Ω → ℝ)) (b : ℝ) (x y : EuclideanSpace ℝ (Fin 3))
      (hb : 0 < b),
      x ≠ y ∧ ProbabilityTheory.IsIsonormalProcess V P ∧
        ∀ i j : Fin 3,
          ∫ ω, factoredDifferentialSpatial V b hb i x ω *
              factoredDifferentialSpatial V b hb j y ω ∂P =
            if i = j then kokApproxCorrelation b (x - y) else 0 := by
  obtain ⟨Ω, hnt, hm, P, V, hV⟩ := exists_isIsonormalProcess_spatialNoiseH
  let x : EuclideanSpace ℝ (Fin 3) := 0
  let y : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hxy : x ≠ y := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h
    simp [x, y] at h0
  exact ⟨Ω, hnt, hm, P, V, 1, x, y, zero_lt_one, hxy, hV,
    fun i j ↦ factoredDifferentialSpatial_covariance hV zero_lt_one i j x y⟩

private lemma unitIndicatorLp_props :
    let ψ : Lp ℝ 2 (volume : Measure ℝ) :=
      indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)) (by simp) (1 : ℝ)
    ψ ≠ 0 ∧ (∫ t : ℝ, ψ t * ψ t) = 1 := by
  intro ψ
  have hint : (∫ t : ℝ, ψ t * ψ t) = 1 := by
    have hae : (fun t : ℝ ↦ ψ t * ψ t) =ᵐ[volume]
        (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
        (hs := measurableSet_Ioc (a := (0 : ℝ)) (b := 1)) (hμs := by simp) (c := (1 : ℝ))] with t ht
      rw [ht]
      by_cases hmem : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp [hmem]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, setIntegral_const,
      Real.volume_real_Ioc_of_le zero_le_one]
    norm_num
  refine ⟨fun h0 ↦ ?_, hint⟩
  rw [h0] at hint
  simp at hint

/-- Non-vacuous joint-hypothesis witness for `smoothedDifferential_covariance`. -/
theorem smoothedDifferential_covariance_nonvacuous :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (V : SpaceTimeNoiseH →ₗ[ℝ] (Ω → ℝ)) (b : ℝ) (x y : EuclideanSpace ℝ (Fin 3))
      (ψ : Lp ℝ 2 (volume : Measure ℝ)) (hb : 0 < b),
      x ≠ y ∧ ψ ≠ 0 ∧ (∫ t : ℝ, ψ t * ψ t) = 1 ∧
        ProbabilityTheory.IsIsonormalProcess V P ∧
        ∀ i j : Fin 3,
          ∫ ω, smoothedDifferential V b hb i x ψ ω *
              smoothedDifferential V b hb j y ψ ω ∂P =
            if i = j then (8 / Real.pi) * (∫ t : ℝ, ψ t * ψ t) * Real.exp (-‖x -
              y‖ / b) else 0 := by
  obtain ⟨Ω, hnt, hm, P, V, hV⟩ := exists_isIsonormalProcess_spaceTimeNoiseH
  let x : EuclideanSpace ℝ (Fin 3) := 0
  let y : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let ψ : Lp ℝ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)) (by simp) (1 : ℝ)
  have hxy : x ≠ y := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h
    simp [x, y] at h0
  obtain ⟨hψ0, hψ1⟩ := unitIndicatorLp_props
  exact ⟨Ω, hnt, hm, P, V, 1, x, y, ψ, zero_lt_one, hxy, hψ0, hψ1, hV,
    fun i j ↦ smoothedDifferential_covariance hV zero_lt_one i j x y ψ ψ⟩

/-- Non-vacuous joint-hypothesis witness for `factoredDifferential_covariance`. -/
theorem factoredDifferential_covariance_nonvacuous :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (V : SpaceTimeNoiseH →ₗ[ℝ] (Ω → ℝ)) (b : ℝ) (x y : EuclideanSpace ℝ (Fin 3))
      (ψ : Lp ℝ 2 (volume : Measure ℝ)) (hb : 0 < b),
      x ≠ y ∧ ψ ≠ 0 ∧ (∫ t : ℝ, ψ t * ψ t) = 1 ∧
        ProbabilityTheory.IsIsonormalProcess V P ∧
        ∀ i j : Fin 3,
          ∫ ω, factoredDifferential V b hb i x ψ ω *
              factoredDifferential V b hb j y ψ ω ∂P =
            if i = j then (∫ t : ℝ, ψ t * ψ t) * kokApproxCorrelation b (x - y) else 0 := by
  obtain ⟨Ω, hnt, hm, P, V, hV⟩ := exists_isIsonormalProcess_spaceTimeNoiseH
  let x : EuclideanSpace ℝ (Fin 3) := 0
  let y : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let ψ : Lp ℝ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)) (by simp) (1 : ℝ)
  have hxy : x ≠ y := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h
    simp [x, y] at h0
  obtain ⟨hψ0, hψ1⟩ := unitIndicatorLp_props
  exact ⟨Ω, hnt, hm, P, V, 1, x, y, ψ, zero_lt_one, hxy, hψ0, hψ1, hV,
    fun i j ↦ factoredDifferential_covariance hV zero_lt_one i j x y ψ ψ⟩

end NonIntegrabilityAndWitnesses

end Papers.arxiv_2508_17958

end
