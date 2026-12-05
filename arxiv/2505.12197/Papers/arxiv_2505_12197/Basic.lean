module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Marco Marin, Emeric Roulley,
   "Filamentation near monotone zonal vortex caps", arXiv:2505.12197,
   https://arxiv.org/abs/2505.12197. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_12197/README.md.
-/

public import PaperLib.Geometry.Sphere.ColatitudeChart
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Barotropic Euler Equations and Vortex Caps on the Rotating Unit Sphere

Canonical sphere geometry, surface measure, spherical coordinates, Green kernel, stream function,
global Biot–Savart velocity operator, zonal vortex cap profiles, general Lagrangian barotropic
Euler solutions, and vortex cap solutions on the uniformly rotating unit `2`-sphere `𝕊² ⊂ ℝ³`.

## Main declarations

* `Papers.arxiv_2505_12197.UnitSphere2`: the unit sphere
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
* `Papers.arxiv_2505_12197.sphereSurfaceMeasure`: classical surface measure `σ` on `𝕊²` with
  total mass `4π` (`sphereSurfaceMeasure_univ`), orthogonal invariance
  (`linearIsometryEquiv_measurePreserving`), and 1D zonal integration (`integral_zonal_coordThree`).
* `Papers.arxiv_2505_12197.sphereChart1`: colatitude-longitude parametrization
  `ψ₁(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)` built on `Geometry.Sphere.colatUnitRadial`.
* `Papers.arxiv_2505_12197.absVorticity`, `Papers.arxiv_2505_12197.greenKernel`,
  `Papers.arxiv_2505_12197.streamFunction`, `Papers.arxiv_2505_12197.biotSavartSphere`,
  `Papers.arxiv_2505_12197.SatisfiesGaussConstraint`:
  barotropic model definitions (`\eqref{def abso-vort}`, `\eqref{Green kernel}`,
  `\eqref{Gauss constraint}`).
* `Papers.arxiv_2505_12197.ZonalVortexCap`, `Papers.arxiv_2505_12197.ZonalVortexCap.profile`,
  `Papers.arxiv_2505_12197.ZonalVortexCap.IsMonotone`,
  `Papers.arxiv_2505_12197.ZonalVortexCap.satisfiesGaussConstraint`: zonal vortex cap partitions
  (`\eqref{Gausszonal}`, `\eqref{monotone cond}`).
* `Papers.arxiv_2505_12197.BarotropicSolution`, `Papers.arxiv_2505_12197.VortexCapSolution`,
  `Papers.arxiv_2505_12197.VortexCapSolution.sphereSurfaceMeasure_region`,
  `Papers.arxiv_2505_12197.VortexCapSolution.satisfiesGaussConstraint_absVort`,
  `Papers.arxiv_2505_12197.IsL1LyapunovStable`:
  general Lagrangian solutions and vortex cap solutions, Remark 1.1 conservation
  laws, and Caprino–Marchioro `L¹`-stability predicate.

## Source correspondence

* `main.tex` (`arXiv:2505.12197`):
  - Section 1.1 (`\eqref{def abso-vort}`, `\eqref{barotropic model}`, `\eqref{Green kernel}`,
    `\eqref{Gauss constraint}`, `\eqref{x3cost}`, `\eqref{def metric}`, `\eqref{Laplacian sphere}`).
  - Section 1.2 (`\label{sec VC}`, Definition `\label{vcap}`, Remark 1.1, `\eqref{Gausszonal}`).
  - Section 1.3 (`\eqref{monotone cond}`, Theorem `\label{thm stab CM}`).

## Formalization Notes

See `Papers/arxiv_2505_12197/README.md` (`## Formalization Notes`) for the `μ ≠ 0` domain
restriction in Theorem 1.1, Lemma 3.1, and Proposition 3.3.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2505_12197

open MeasureTheory Metric Set
open scoped ENNReal Real InnerProductSpace

/-! ### 1. Unit 2-Sphere, Surface Measure, and Spherical Coordinates -/

/-- The unit `2`-sphere `𝕊² = {x ∈ ℝ³ | ‖x‖ = 1}` in `EuclideanSpace ℝ (Fin 3)`. -/
abbrev UnitSphere2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The North Pole `N = (0, 0, 1)` on `UnitSphere2`. -/
def northPole : UnitSphere2 :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]⟩

/-- The South Pole `S = (0, 0, -1)` on `UnitSphere2`. -/
def southPole : UnitSphere2 :=
  ⟨WithLp.toLp 2 ![0, 0, -1], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]⟩

@[simp] theorem northPole_coe_apply (i : Fin 3) :
    (northPole : EuclideanSpace ℝ (Fin 3)) i = (![0, 0, 1] : Fin 3 → ℝ) i := rfl

@[simp] theorem southPole_coe_apply (i : Fin 3) :
    (southPole : EuclideanSpace ℝ (Fin 3)) i = (![0, 0, -1] : Fin 3 → ℝ) i := rfl

/-- Classical Riemannian surface measure `σ` on `UnitSphere2`, given by Mathlib's spherical
surface measure `(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere`. -/
def sphereSurfaceMeasure : Measure UnitSphere2 :=
  (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

theorem sphereSurfaceMeasure_def :
    sphereSurfaceMeasure = (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := rfl

/-- Total surface area of `UnitSphere2` is `4π`. -/
theorem sphereSurfaceMeasure_univ :
    sphereSurfaceMeasure Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [sphereSurfaceMeasure_def, TauCeti.toSphere_volume_apply_univ]
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by simp
  rw [hfin]
  have hgamma : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    have h1 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpi : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    have h1 : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [h1, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hgamma, hpi]
  congr 1
  have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hsqrt]
  ring

instance instIsFiniteMeasureSphereSurface : IsFiniteMeasure sphereSurfaceMeasure where
  measure_univ_lt_top := by
    rw [sphereSurfaceMeasure_univ]
    exact ENNReal.ofReal_lt_top

/-- Relation between `sphereSurfaceMeasure` and `TauCeti.Probability.uniformSphereMeasure`. -/
theorem sphereSurfaceMeasure_eq_smul_uniform :
    sphereSurfaceMeasure =
      ENNReal.ofReal (4 * Real.pi) •
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  rw [TauCeti.Probability.uniformSphereMeasure_def, ← sphereSurfaceMeasure_def,
    sphereSurfaceMeasure_univ, smul_smul, ENNReal.mul_inv_cancel, one_smul]
  · simp [Real.pi_pos]
  · exact ENNReal.ofReal_ne_top

/-- Every linear isometric equivalence of `ℝ³` restricts to a `sphereSurfaceMeasure`-preserving
map on `UnitSphere2`. -/
theorem linearIsometryEquiv_measurePreserving
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    MeasurePreserving
      (Subtype.map (R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        fun x hx ↦ by simpa using hx)
      sphereSurfaceMeasure sphereSurfaceMeasure := by
  have h1 := R.map_uniformSphereMeasure
  refine ⟨(R.continuous.subtype_map _).measurable, ?_⟩
  rw [sphereSurfaceMeasure_eq_smul_uniform,
    Measure.map_smul _ (R.continuous.subtype_map _).measurable.aemeasurable, h1]

private lemma betaPDFReal_one_one (x : ℝ) :
    ProbabilityTheory.betaPDFReal 1 1 x = Set.indicator (Ioo 0 1) 1 x := by
  rw [ProbabilityTheory.betaPDFReal, ProbabilityTheory.beta]
  have hb : Real.Gamma 1 * Real.Gamma 1 / Real.Gamma (1 + 1) = 1 := by
    norm_num [Real.Gamma_one, Real.Gamma_two]
  rw [hb]
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · simp only [mem_Ioo] at hx
    simp [hx]
  · simp only [mem_Ioo] at hx
    simp [hx]

/-- For a measurable function `g : ℝ → ℝ` on `[-1, 1]`, the surface integral of `x ↦ g (x 2)`
over `UnitSphere2` equals `2π ∫ z in (-1)..1, g z`. -/
theorem integral_zonal_coordThree {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ x : UnitSphere2, g ((x : EuclideanSpace ℝ (Fin 3)) 2) ∂sphereSurfaceMeasure =
      2 * Real.pi * ∫ z in (-1 : ℝ)..1, g z := by
  rw [sphereSurfaceMeasure_eq_smul_uniform, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  have hmeas_eval : Measurable (fun x : UnitSphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2) := by
    fun_prop
  have hmap := TauCeti.Probability.map_eval_uniformSphereMeasure (ι := Fin 3) 2
  have hcard : (((Fintype.card (Fin 3) : ℝ) - 1) / 2) = 1 := by simp; norm_num
  rw [hcard] at hmap
  have h_eval :
      ∫ x : UnitSphere2, g ((x : EuclideanSpace ℝ (Fin 3)) 2)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      ∫ y : ℝ, g y
        ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
          (fun x : UnitSphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2)) := by
    rw [integral_map hmeas_eval.aemeasurable hg.aestronglyMeasurable]
  rw [h_eval, hmap, integral_map (by fun_prop) hg.aestronglyMeasurable]
  rw [ProbabilityTheory.betaMeasure]
  have h_eq :
      (∫ x : ℝ, g (-1 + 2 * x) ∂(volume.withDensity (ProbabilityTheory.betaPDF 1 1))) =
      ∫ x in Ioo (0 : ℝ) 1, g (-1 + 2 * x) := by
    have hnonneg : ∀ x, 0 ≤ ProbabilityTheory.betaPDFReal 1 1 x := fun x ↦ by
      rw [betaPDFReal_one_one]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hpdf : ProbabilityTheory.betaPDF 1 1 =
        fun x ↦ ((ProbabilityTheory.betaPDFReal 1 1 x).toNNReal : ℝ≥0∞) := by
      ext x
      rw [ProbabilityTheory.betaPDF, ENNReal.ofReal_eq_coe_nnreal (hnonneg x)]
      congr 1
      exact (Real.toNNReal_of_nonneg (hnonneg x)).symm
    rw [hpdf, integral_withDensity_eq_integral_smul
      (ProbabilityTheory.measurable_betaPDFReal 1 1).real_toNNReal]
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hnonneg x), smul_eq_mul, betaPDFReal_one_one]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · simp [hx]
    · simp [hx]
  rw [h_eq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, smul_eq_mul]
  have hsub : ∫ x in (0 : ℝ)..1, g (-1 + 2 * x) = (1 / 2 : ℝ) * ∫ z in (-1 : ℝ)..1, g z := by
    have hcomp := intervalIntegral.integral_comp_mul_add (f := g) (a := (0 : ℝ)) (b := 1)
      (c := (2 : ℝ)) (d := (-1 : ℝ)) two_ne_zero
    have ha : (2 : ℝ) * 0 + -1 = -1 := by norm_num
    have hb : (2 : ℝ) * 1 + -1 = 1 := by norm_num
    rw [ha, hb, smul_eq_mul] at hcomp
    have hfun : (fun x : ℝ ↦ g (2 * x + -1)) = (fun x : ℝ ↦ g (-1 + 2 * x)) := by
      ext x; ring_nf
    rw [hfun] at hcomp
    linarith
  rw [hsub]
  ring

/-- Pushforward of `sphereSurfaceMeasure` under the vertical coordinate `x ↦ x₃` is
`(2π) · volume.restrict (-1, 1)` (Archimedes' hat-box theorem on `𝕊²`). -/
theorem map_coordThree_sphereSurfaceMeasure :
    sphereSurfaceMeasure.map (fun x : UnitSphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2) =
      ENNReal.ofReal (2 * Real.pi) • volume.restrict (Ioo (-1 : ℝ) 1) := by
  have hmeas_eval : Measurable (fun x : UnitSphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2) := by
    fun_prop
  refine Measure.ext fun s hs ↦ ?_
  have hfin1 :
      sphereSurfaceMeasure.map (fun x : UnitSphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2) s ≠ ⊤ :=
    measure_ne_top _ _
  have hfin2 : (ENNReal.ofReal (2 * Real.pi) • volume.restrict (Ioo (-1 : ℝ) 1)) s ≠ ⊤ := by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt ?_)
    exact lt_of_le_of_lt (measure_mono Set.inter_subset_right)
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin2, Measure.map_apply hmeas_eval hs,
    ← mul_one (sphereSurfaceMeasure ((fun x : UnitSphere2 ↦
      (x : EuclideanSpace ℝ (Fin 3)) 2) ⁻¹' s)).toReal,
    ← smul_eq_mul, ← Measure.real_def, ← integral_indicator_const (1 : ℝ) (hmeas_eval hs)]
  have hcomp :
      ((fun x : UnitSphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2) ⁻¹' s).indicator
        (fun _ : UnitSphere2 ↦ (1 : ℝ)) =
      fun x : UnitSphere2 ↦ s.indicator (fun _ : ℝ ↦ (1 : ℝ))
        ((x : EuclideanSpace ℝ (Fin 3)) 2) := by
    ext x; rfl
  rw [hcomp, integral_zonal_coordThree (measurable_const.indicator hs),
    intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo,
    integral_indicator_const (1 : ℝ) hs, Measure.real_def, smul_eq_mul, mul_one, smul_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Integrability criterion for zonal functions `x ↦ g (x₃)` on `UnitSphere2`. -/
theorem integrable_zonal_coordThree {g : ℝ → ℝ} (hg : Measurable g)
    (hint : IntervalIntegrable g volume (-1) 1) :
    Integrable (fun x : UnitSphere2 ↦ g ((x : EuclideanSpace ℝ (Fin 3)) 2))
      sphereSurfaceMeasure := by
  have hmeas_eval : Measurable (fun x : UnitSphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2) := by
    fun_prop
  change Integrable (g ∘ fun x : UnitSphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2)
    sphereSurfaceMeasure
  rw [← integrable_map_measure hg.aestronglyMeasurable hmeas_eval.aemeasurable,
    map_coordThree_sphereSurfaceMeasure]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  exact hint.1.congr_set_ae Ioo_ae_eq_Ioc

/-- Local coordinate chart `ψ₁(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)` mapping colatitude `θ`
and longitude `φ` onto `UnitSphere2` (`\eqref{x3cost}`). -/
def sphereChart1 (θ φ : ℝ) : UnitSphere2 :=
  ⟨(WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ) : EuclideanSpace ℝ (Fin 3)), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Geometry.Sphere.colatUnitRadial_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_one]
    congr 1
    have hsc1 := Real.sin_sq_add_cos_sq φ
    have hsc2 := Real.sin_sq_add_cos_sq θ
    calc
      (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + Real.cos θ ^ 2
        = Real.sin θ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + Real.cos θ ^ 2 := by ring
      _ = Real.sin θ ^ 2 + Real.cos θ ^ 2 := by rw [hsc1, mul_one]
      _ = 1 := hsc2⟩

@[simp] theorem sphereChart1_coe_zero (θ φ : ℝ) :
    (sphereChart1 θ φ : EuclideanSpace ℝ (Fin 3)) 0 = Real.sin θ * Real.cos φ := rfl

@[simp] theorem sphereChart1_coe_one (θ φ : ℝ) :
    (sphereChart1 θ φ : EuclideanSpace ℝ (Fin 3)) 1 = Real.sin θ * Real.sin φ := rfl

@[simp] theorem sphereChart1_coe_two (θ φ : ℝ) :
    (sphereChart1 θ φ : EuclideanSpace ℝ (Fin 3)) 2 = Real.cos θ := rfl

@[simp] theorem sphereChart1_zero_phi (φ : ℝ) : sphereChart1 0 φ = northPole := by
  ext i
  fin_cases i <;> simp

@[simp] theorem sphereChart1_pi_phi (φ : ℝ) : sphereChart1 Real.pi φ = southPole := by
  ext i
  fin_cases i <;> simp

/-- Orthonormal tangent vector `e_θ` in `EuclideanSpace ℝ (Fin 3)` at `(θ, φ)`. -/
def unitVecTheta (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Geometry.Sphere.colatUnitTheta θ φ)

theorem unitVecTheta_def (θ φ : ℝ) :
    unitVecTheta θ φ = WithLp.toLp 2 (Geometry.Sphere.colatUnitTheta θ φ) := rfl

/-- Orthonormal tangent vector `e_φ` in `EuclideanSpace ℝ (Fin 3)` at `φ`. -/
def unitVecPhi (φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Geometry.Sphere.colatUnitPhi φ)

theorem unitVecPhi_def (φ : ℝ) :
    unitVecPhi φ = WithLp.toLp 2 (Geometry.Sphere.colatUnitPhi φ) := rfl

theorem unitVecTheta_norm (θ φ : ℝ) : ‖unitVecTheta θ φ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [unitVecTheta, WithLp.ofLp_toLp, Geometry.Sphere.colatUnitTheta_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_one]
  congr 1
  have hsc1 := Real.sin_sq_add_cos_sq φ
  have hsc2 := Real.sin_sq_add_cos_sq θ
  calc
    (Real.cos θ * Real.cos φ) ^ 2 + (Real.cos θ * Real.sin φ) ^ 2 + (-Real.sin θ) ^ 2
      = Real.cos θ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + Real.sin θ ^ 2 := by ring
    _ = Real.sin θ ^ 2 + Real.cos θ ^ 2 := by rw [hsc1]; ring
    _ = 1 := hsc2

theorem unitVecPhi_norm (φ : ℝ) : ‖unitVecPhi φ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [unitVecPhi, WithLp.ofLp_toLp, Geometry.Sphere.colatUnitPhi_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_one]
  congr 1
  change (-Real.sin φ) ^ 2 + (Real.cos φ) ^ 2 + (0 : ℝ) ^ 2 = 1
  have hsc := Real.sin_sq_add_cos_sq φ
  linarith [sq (-Real.sin φ), sq (Real.sin φ)]

theorem continuous_unitVecTheta_theta (φ : ℝ) :
    Continuous (fun θ ↦ unitVecTheta θ φ) := by
  have hpi : Continuous (fun θ ↦ Geometry.Sphere.colatUnitTheta θ φ) := by
    rw [continuous_pi_iff]
    intro i; fin_cases i <;> simp only [Geometry.Sphere.colatUnitTheta_def] <;> fun_prop
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp hpi

theorem continuous_unitVecPhi : Continuous unitVecPhi := by
  have hpi : Continuous Geometry.Sphere.colatUnitPhi := by
    rw [continuous_pi_iff]
    intro i; fin_cases i <;> simp only [Geometry.Sphere.colatUnitPhi_def] <;> fun_prop
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp hpi

theorem inner_unitVecTheta_unitVecPhi (θ φ : ℝ) :
    ⟪unitVecTheta θ φ, unitVecPhi φ⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [unitVecTheta, unitVecPhi, dotProduct_comm]

theorem inner_sphereChart1_unitVecTheta (θ φ : ℝ) :
    ⟪(sphereChart1 θ φ : EuclideanSpace ℝ (Fin 3)), unitVecTheta θ φ⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hrad : (sphereChart1 θ φ : EuclideanSpace ℝ (Fin 3)).ofLp =
      Geometry.Sphere.colatUnitRadial θ φ := rfl
  rw [hrad]
  simp [unitVecTheta, dotProduct_comm]

theorem inner_sphereChart1_unitVecPhi (θ φ : ℝ) :
    ⟪(sphereChart1 θ φ : EuclideanSpace ℝ (Fin 3)), unitVecPhi φ⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hrad : (sphereChart1 θ φ : EuclideanSpace ℝ (Fin 3)).ofLp =
      Geometry.Sphere.colatUnitRadial θ φ := rfl
  rw [hrad]
  simp [unitVecPhi, dotProduct_comm]

/-! ### 2. Barotropic Model, Green Kernel, and Stream Function -/

/-- Absolute vorticity `ζ(x) = ω(x) - 2γ x₃` on the rotating unit sphere
(`\eqref{def abso-vort}`). -/
def absVorticity (γ : ℝ) (ω : UnitSphere2 → ℝ) (x : UnitSphere2) : ℝ :=
  ω x - 2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2

theorem absVorticity_def (γ : ℝ) (ω : UnitSphere2 → ℝ) (x : UnitSphere2) :
    absVorticity γ ω x = ω x - 2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2 := rfl

@[simp] theorem absVorticity_sub (γ : ℝ) (ω₁ ω₂ : UnitSphere2 → ℝ) (x : UnitSphere2) :
    absVorticity γ ω₁ x - absVorticity γ ω₂ x = ω₁ x - ω₂ x := by
  simp [absVorticity_def]

/-- Spherical Green kernel `G(x, y) = (2π)⁻¹ log(‖x - y‖ / 2) - (4π)⁻¹ log 2`
(`\eqref{Green kernel}`). -/
def greenKernel (x y : UnitSphere2) : ℝ :=
  (1 / (2 * Real.pi)) *
    Real.log (‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ / 2) -
    Real.log 2 / (4 * Real.pi)

theorem greenKernel_def (x y : UnitSphere2) :
    greenKernel x y =
      (1 / (2 * Real.pi)) *
        Real.log (‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ / 2) -
        Real.log 2 / (4 * Real.pi) := rfl

theorem greenKernel_symm (x y : UnitSphere2) : greenKernel x y = greenKernel y x := by
  simp only [greenKernel_def, norm_sub_rev]

/-- Stream function `G[ω](x) = ∫_{𝕊²} G(x, y) ω(y) dσ(y)` (`\eqref{Green kernel}`). -/
def streamFunction (ω : UnitSphere2 → ℝ) (x : UnitSphere2) : ℝ :=
  ∫ y : UnitSphere2, greenKernel x y * ω y ∂sphereSurfaceMeasure

theorem streamFunction_def (ω : UnitSphere2 → ℝ) (x : UnitSphere2) :
    streamFunction ω x = ∫ y : UnitSphere2, greenKernel x y * ω y ∂sphereSurfaceMeasure := rfl

/-- Global chart-free Biot–Savart velocity operator on `𝕊²`,
`u(x) = ∇^⊥ G[ω](x) = -(2π)⁻¹ ∫_{𝕊²} (ω(y) / ‖x - y‖²) (x × y) dσ(y)`, agreeing with
`orthoGradChart (streamFunction ω)` away from the poles and well-defined everywhere on `𝕊²`
(including the north and south poles). -/
def biotSavartSphere (ω : UnitSphere2 → ℝ) (x : UnitSphere2) : EuclideanSpace ℝ (Fin 3) :=
  -(1 / (2 * Real.pi)) •
    ∫ y : UnitSphere2,
      (ω y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) •
        WithLp.toLp 2
          (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
            (y : EuclideanSpace ℝ (Fin 3)).ofLp)
      ∂sphereSurfaceMeasure

theorem biotSavartSphere_def (ω : UnitSphere2 → ℝ) (x : UnitSphere2) :
    biotSavartSphere ω x =
      -(1 / (2 * Real.pi)) •
        ∫ y : UnitSphere2,
          (ω y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) •
            WithLp.toLp 2
              (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
                (y : EuclideanSpace ℝ (Fin 3)).ofLp)
          ∂sphereSurfaceMeasure := rfl

/-- Gauss zero-mean constraint `∫_{𝕊²} f(x) dσ(x) = 0` (`\eqref{Gauss constraint}`). -/
def SatisfiesGaussConstraint (f : UnitSphere2 → ℝ) : Prop :=
  ∫ x : UnitSphere2, f x ∂sphereSurfaceMeasure = 0

/-- Orthogonal spherical gradient `∇^⊥ f(θ, φ) = -(sin θ)⁻¹ ∂_φ f e_θ + ∂_θ f e_φ` in the
colatitude-longitude chart (`\eqref{barotropic model}`). -/
def orthoGradChart (f : ℝ → ℝ → ℝ) (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (-((Real.sin θ)⁻¹ * deriv (fun φ' ↦ f θ φ') φ)) • unitVecTheta θ φ +
    deriv (fun θ' ↦ f θ' φ) θ • unitVecPhi φ

theorem orthoGradChart_def (f : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    orthoGradChart f θ φ =
      (-((Real.sin θ)⁻¹ * deriv (fun φ' ↦ f θ φ') φ)) • unitVecTheta θ φ +
        deriv (fun θ' ↦ f θ' φ) θ • unitVecPhi φ := rfl

/-- Spherical Laplace–Beltrami operator `Δ f(θ, φ)` in colatitude-longitude coordinates
(`\eqref{Laplacian sphere}`). -/
def sphereLaplacianChart (f : ℝ → ℝ → ℝ) (θ φ : ℝ) : ℝ :=
  Geometry.Sphere.colatLaplacian f θ φ

theorem sphereLaplacianChart_def (f : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    sphereLaplacianChart f θ φ = Geometry.Sphere.colatLaplacian f θ φ := rfl

/-! ### 3. Zonal Vortex Caps and Monotonicity -/

/-- A zonal vortex cap partition `0 = θ₀ < θ₁ < ... < θ_N = π` (`N ≥ 2`) with region vorticities
`ω₁, ..., ω_N` satisfying the Gauss constraint (`\eqref{Gausszonal}`). -/
structure ZonalVortexCap where
  /-- Number of zonal strips `N ≥ 2`. -/
  numZones : ℕ
  /-- At least two zones (`N ∈ ℕ \ {0, 1}`). -/
  two_le_numZones : 2 ≤ numZones
  /-- Colatitude partition nodes `θ₀, θ₁, ..., θ_N`. -/
  theta : Fin (numZones + 1) → ℝ
  /-- North pole boundary condition `θ₀ = 0`. -/
  theta_zero : theta 0 = 0
  /-- South pole boundary condition `θ_N = π`. -/
  theta_last : theta (Fin.last numZones) = Real.pi
  /-- Strict ordering `θ₀ < θ₁ < ... < θ_N`. -/
  strictMono_theta : StrictMono theta
  /-- Constant absolute vorticity values `ω₁, ..., ω_N` on each zone. -/
  omega : Fin numZones → ℝ
  /-- Gauss zero-mean constraint `∑_{k=1}^N ω_k (cos θ_k - cos θ_{k-1}) = 0`. -/
  gauss_constraint :
    ∑ k : Fin numZones,
      omega k * (Real.cos (theta k.succ) - Real.cos (theta k.castSucc)) = 0

namespace ZonalVortexCap

/-- Zonal cap profile `ζ_⋆(θ)` evaluated at colatitude `θ ∈ [0, π]` (`\eqref{Gausszonal}`). -/
def profileTheta (cap : ZonalVortexCap) (θ : ℝ) : ℝ :=
  ∑ k : Fin cap.numZones,
    if k.1 + 1 = cap.numZones then
      Set.indicator (Set.Icc (cap.theta k.castSucc) (cap.theta k.succ)) (fun _ ↦ cap.omega k) θ
    else
      Set.indicator (Set.Ico (cap.theta k.castSucc) (cap.theta k.succ)) (fun _ ↦ cap.omega k) θ

theorem profileTheta_def (cap : ZonalVortexCap) (θ : ℝ) :
    cap.profileTheta θ =
      ∑ k : Fin cap.numZones,
        if k.1 + 1 = cap.numZones then
          Set.indicator (Set.Icc (cap.theta k.castSucc) (cap.theta k.succ))
            (fun _ ↦ cap.omega k) θ
        else
          Set.indicator (Set.Ico (cap.theta k.castSucc) (cap.theta k.succ))
            (fun _ ↦ cap.omega k) θ :=
  rfl

/-- Zonal cap absolute vorticity `ζ_⋆(x)` on `UnitSphere2` via `x₃ = cos θ`. -/
def profile (cap : ZonalVortexCap) (x : UnitSphere2) : ℝ :=
  ∑ k : Fin cap.numZones,
    if k.1 + 1 = cap.numZones then
      Set.indicator (Set.Icc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)))
        (fun _ ↦ cap.omega k) ((x : EuclideanSpace ℝ (Fin 3)) 2)
    else
      Set.indicator (Set.Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)))
        (fun _ ↦ cap.omega k) ((x : EuclideanSpace ℝ (Fin 3)) 2)

theorem profile_def (cap : ZonalVortexCap) (x : UnitSphere2) :
    cap.profile x =
      ∑ k : Fin cap.numZones,
        if k.1 + 1 = cap.numZones then
          Set.indicator (Set.Icc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)))
            (fun _ ↦ cap.omega k) ((x : EuclideanSpace ℝ (Fin 3)) 2)
        else
          Set.indicator (Set.Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)))
            (fun _ ↦ cap.omega k) ((x : EuclideanSpace ℝ (Fin 3)) 2) :=
  rfl

/-- Strict monotonicity condition `\eqref{monotone cond}` ensuring `ω_⋆(θ) = ζ_⋆(θ) + 2γ cos θ`
and `ζ_⋆(θ)` are monotone on `[0, π]`: `ω₁ < ... < ω_N` when `γ ≤ 0`, or `ω₁ > ... > ω_N` when
`γ ≥ 0` (so at `γ = 0`, either strictly increasing or strictly decreasing zone profiles qualify). -/
def IsMonotone (cap : ZonalVortexCap) (γ : ℝ) : Prop :=
  (γ ≤ 0 ∧ StrictMono cap.omega) ∨ (0 ≤ γ ∧ StrictAnti cap.omega)

lemma strictMono_or_strictAnti_of_isMonotone {cap : ZonalVortexCap} {γ : ℝ}
    (hm : cap.IsMonotone γ) : StrictMono cap.omega ∨ StrictAnti cap.omega :=
  hm.imp And.right And.right

lemma theta_pos_of_ne_zero (cap : ZonalVortexCap) {i : Fin (cap.numZones + 1)} (hi : i ≠ 0) :
    0 < cap.theta i := by
  rw [← cap.theta_zero]
  exact cap.strictMono_theta (Fin.pos_iff_ne_zero.mpr hi)

lemma theta_lt_pi_of_ne_last (cap : ZonalVortexCap) {i : Fin (cap.numZones + 1)}
    (hi : i ≠ Fin.last cap.numZones) :
    cap.theta i < Real.pi := by
  rw [← cap.theta_last]
  exact cap.strictMono_theta (Fin.lt_last_iff_ne_last.mpr hi)

lemma cos_diff_pos (cap : ZonalVortexCap) (k : Fin cap.numZones) :
    0 < Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ) := by
  have h1 : 0 ≤ cap.theta k.castSucc := by
    rw [← cap.theta_zero]
    exact cap.strictMono_theta.monotone (Fin.zero_le _)
  have h2 : cap.theta k.succ ≤ Real.pi := by
    rw [← cap.theta_last]
    exact cap.strictMono_theta.monotone (Fin.le_last _)
  have hlt : cap.theta k.castSucc < cap.theta k.succ :=
    cap.strictMono_theta (Fin.castSucc_lt_succ (i := k))
  exact sub_pos.mpr (Real.strictAntiOn_cos ⟨h1, le_trans hlt.le h2⟩ ⟨le_trans h1 hlt.le, h2⟩ hlt)

/-- A zonal vortex cap satisfies the Gauss zero-mean constraint `\eqref{Gauss constraint}`
on `UnitSphere2`. -/
theorem satisfiesGaussConstraint (cap : ZonalVortexCap) :
    SatisfiesGaussConstraint cap.profile := by
  dsimp only [SatisfiesGaussConstraint]
  let g : ℝ → ℝ := fun z ↦
    ∑ k : Fin cap.numZones,
      if k.1 + 1 = cap.numZones then
        Set.indicator (Set.Icc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)))
          (fun _ ↦ cap.omega k) z
      else
        Set.indicator (Set.Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)))
          (fun _ ↦ cap.omega k) z
  have hg_meas : Measurable g := by
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    split_ifs
    · exact measurable_const.indicator measurableSet_Icc
    · exact measurable_const.indicator measurableSet_Ioc
  have hprof_eq : cap.profile = fun x : UnitSphere2 ↦ g ((x : EuclideanSpace ℝ (Fin 3)) 2) := by
    ext x; rfl
  rw [hprof_eq, integral_zonal_coordThree hg_meas]
  have hint_sum :
      (∫ z in (-1 : ℝ)..1, g z) =
      ∑ k : Fin cap.numZones,
        cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    let term : Fin cap.numZones → ℝ → ℝ := fun k z ↦
      if k.1 + 1 = cap.numZones then
        Set.indicator (Set.Icc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)))
          (fun _ ↦ cap.omega k) z
      else
        Set.indicator (Set.Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)))
          (fun _ ↦ cap.omega k) z
    have hterm_int :
        ∀ k : Fin cap.numZones, Integrable (term k) (volume.restrict (Ioc (-1) 1)) := by
      intro k
      dsimp only [term]
      split_ifs
      · exact (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
          measurableSet_Icc
      · exact (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
          measurableSet_Ioc
    have hsum_integrable : ∀ s : Finset (Fin cap.numZones),
        Integrable (fun z ↦ ∑ j ∈ s, term j z) (volume.restrict (Ioc (-1) 1)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hjs ih =>
        simp only [Finset.sum_insert hjs]
        exact (hterm_int j).add ih
    have hsum_int : ∀ s : Finset (Fin cap.numZones),
        (∫ z in Ioc (-1 : ℝ) 1, ∑ k ∈ s, term k z) =
        ∑ k ∈ s, ∫ z in Ioc (-1 : ℝ) 1, term k z := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hks ih =>
        simp only [Finset.sum_insert hks]
        rw [MeasureTheory.integral_add (hterm_int k) (hsum_integrable s), ih]
    change (∫ z in Ioc (-1 : ℝ) 1, ∑ k : Fin cap.numZones, term k z) = _
    rw [hsum_int]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlt := cap.cos_diff_pos k
    have hsub_ioc :
        Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)) ⊆
        Ioc (-1 : ℝ) 1 :=
      Ioc_subset_Ioc (Real.neg_one_le_cos _) (Real.cos_le_one _)
    have hvol_ioc :
        (volume.restrict (Ioc (-1 : ℝ) 1)).real
          (Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc))) =
        Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ) := by
      rw [Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr hsub_ioc, Real.volume_Ioc, ENNReal.toReal_ofReal hlt.le]
    dsimp only [term]
    split_ifs
    · rw [MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.setIntegral_const, hvol_ioc, smul_eq_mul, mul_comm]
    · rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.setIntegral_const, hvol_ioc, smul_eq_mul, mul_comm]
  have hneg :
      (∑ k : Fin cap.numZones,
        cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ))) =
      -∑ k : Fin cap.numZones,
        cap.omega k * (Real.cos (cap.theta k.succ) - Real.cos (cap.theta k.castSucc)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hint_sum, hneg, cap.gauss_constraint]
  ring

end ZonalVortexCap

/-! ### 4. General Barotropic Euler Solutions and Vortex Cap Solutions -/

/-- A general Lagrangian weak solution `t ↦ ζ(t, ·)` of the barotropic Euler equations
`\eqref{barotropic model}` on the rotating unit sphere with rotation speed `γ`, global Biot–Savart
velocity `u = ∇^⊥ G[ω]`, and measure-preserving Lagrangian flow map `φ(t, ·)`. -/
structure BarotropicSolution (γ : ℝ) where
  /-- Initial absolute vorticity `ζ₀ : 𝕊² → ℝ`. -/
  absVort0 : UnitSphere2 → ℝ
  /-- Measurability of the initial absolute vorticity. -/
  measurable_absVort0 : Measurable absVort0
  /-- Gauss zero-mean constraint `∫_{𝕊²} ζ₀(x) dσ(x) = 0` (`\eqref{Gauss constraint}`). -/
  gauss_initial : SatisfiesGaussConstraint absVort0
  /-- Lagrangian flow map `φ(t, x)` on `UnitSphere2`. -/
  flow : ℝ → UnitSphere2 → UnitSphere2
  /-- Initial condition `φ(0, x) = x`. -/
  flow_zero : ∀ x : UnitSphere2, flow 0 x = x
  /-- Joint continuity of the flow map on `[0, ∞) × 𝕊²`. -/
  continuousOn_flow : ContinuousOn (Function.uncurry flow) (Set.Ici (0 : ℝ) ×ˢ Set.univ)
  /-- Flow map is measure-preserving at every `t ≥ 0`. -/
  measurePreserving_flow : ∀ t ≥ 0,
    MeasurePreserving (flow t) sphereSurfaceMeasure sphereSurfaceMeasure
  /-- Flow map is a bijection at every `t ≥ 0`. -/
  bijective_flow : ∀ t ≥ 0, Function.Bijective (flow t)
  /-- Absolute vorticity `ζ(t, x)` at time `t`. -/
  absVort : ℝ → UnitSphere2 → ℝ
  /-- Measurability of `ζ(t, ·)` for `t ≥ 0`. -/
  measurable_absVort : ∀ t ≥ 0, Measurable (absVort t)
  /-- Lagrangian transport identity `ζ(t, φ(t, x)) = ζ₀(x)` (`\eqref{barotropic model}`). -/
  absVort_flow_eq : ∀ t ≥ 0, ∀ x : UnitSphere2, absVort t (flow t x) = absVort0 x
  /-- Flow trajectory ODE `∂_t φ(t, x) = u(t, φ(t, x))` with global Biot–Savart velocity
  `u(t, x) = ∇^⊥ G[ω(t)](x)`. -/
  hasDerivAt_flow : ∀ t ≥ 0, ∀ x : UnitSphere2,
    HasDerivAt (fun s ↦ (flow s x : EuclideanSpace ℝ (Fin 3)))
      (biotSavartSphere
        (fun y ↦ absVort t y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2) (flow t x)) t

namespace BarotropicSolution

/-- Relative vorticity `ω(t, x) = ζ(t, x) + 2γ x₃` (`\eqref{def abso-vort}`). -/
def vort {γ : ℝ} (sol : BarotropicSolution γ) (t : ℝ) (x : UnitSphere2) : ℝ :=
  sol.absVort t x + 2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2

theorem vort_def {γ : ℝ} (sol : BarotropicSolution γ) (t : ℝ) (x : UnitSphere2) :
    sol.vort t x = sol.absVort t x + 2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2 := rfl

/-- Initial relative vorticity `ω₀(x) = ζ₀(x) + 2γ x₃`. -/
def vort0 {γ : ℝ} (sol : BarotropicSolution γ) (x : UnitSphere2) : ℝ :=
  sol.absVort0 x + 2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2

theorem vort0_def {γ : ℝ} (sol : BarotropicSolution γ) (x : UnitSphere2) :
    sol.vort0 x = sol.absVort0 x + 2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2 := rfl

/-- Biot–Savart velocity field `u(t, x) = ∇^⊥ G[ω(t)](x)`. -/
def velocity {γ : ℝ} (sol : BarotropicSolution γ) (t : ℝ) (x : UnitSphere2) :
    EuclideanSpace ℝ (Fin 3) :=
  biotSavartSphere (sol.vort t) x

theorem velocity_def {γ : ℝ} (sol : BarotropicSolution γ) (t : ℝ) (x : UnitSphere2) :
    sol.velocity t x = biotSavartSphere (sol.vort t) x := rfl

@[simp] theorem absVort_zero {γ : ℝ} (sol : BarotropicSolution γ) (x : UnitSphere2) :
    sol.absVort 0 x = sol.absVort0 x := by
  simpa [sol.flow_zero] using sol.absVort_flow_eq 0 le_rfl x

@[simp] theorem vort_zero {γ : ℝ} (sol : BarotropicSolution γ) (x : UnitSphere2) :
    sol.vort 0 x = sol.vort0 x := by
  simp [vort_def, vort0_def]

/-- `L^p` norm conservation `‖ζ(t, ·)‖_{L^p} = ‖ζ₀‖_{L^p}` for all `p ∈ [0, ∞]` and `t ≥ 0`. -/
theorem eLpNorm_absVort_eq {γ : ℝ} (sol : BarotropicSolution γ) (p : ℝ≥0∞)
    {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (sol.absVort t) p sphereSurfaceMeasure =
      eLpNorm sol.absVort0 p sphereSurfaceMeasure := by
  have hcomp : sol.absVort t ∘ sol.flow t = sol.absVort0 := by
    ext x; exact sol.absVort_flow_eq t ht x
  rw [← hcomp]
  exact (MeasureTheory.eLpNorm_comp_measurePreserving
    (sol.measurable_absVort t ht).aestronglyMeasurable (sol.measurePreserving_flow t ht)).symm

/-- Measurability of relative vorticity `ω(t, ·)` for `t ≥ 0`. -/
theorem measurable_vort {γ : ℝ} (sol : BarotropicSolution γ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (sol.vort t) :=
  (sol.measurable_absVort t ht).add (by fun_prop)

/-- Measurability of initial relative vorticity `ω₀`. -/
theorem measurable_vort0 {γ : ℝ} (sol : BarotropicSolution γ) :
    Measurable sol.vort0 :=
  sol.measurable_absVort0.add (by fun_prop)

end BarotropicSolution

/-- A vortex cap solution `t ↦ ζ(t, ·)` of the barotropic Euler equations `\eqref{barotropic model}`
with Lagrangian flow map `φ : ℝ → UnitSphere2 → UnitSphere2`, global Biot–Savart velocity
`u = ∇^⊥ G[ω]`, and measure-preserving patch evolution `A_k(t) = φ(t, A_k)`
(`Definition \ref{vcap}`). -/
structure VortexCapSolution (γ : ℝ) where
  /-- Number of vortex cap regions `N ≥ 2`. -/
  numRegions : ℕ
  /-- At least two regions (`N ∈ ℕ \ {0, 1}`). -/
  two_le_numRegions : 2 ≤ numRegions
  /-- Initial measurable regions `A₁, ..., A_N` partitioning `UnitSphere2`. -/
  region0 : Fin numRegions → Set UnitSphere2
  /-- Each initial region is measurable. -/
  measurableSet_region0 : ∀ k, MeasurableSet (region0 k)
  /-- Each initial region has strictly positive surface measure. -/
  pos_measure_region0 : ∀ k, 0 < sphereSurfaceMeasure (region0 k)
  /-- Pairwise disjointness of initial regions. -/
  disjoint_region0 : Pairwise fun i j ↦ Disjoint (region0 i) (region0 j)
  /-- Covering of `UnitSphere2` by initial regions. -/
  iUnion_region0 : (⋃ k, region0 k) = Set.univ
  /-- Constant absolute vorticity values `ω₁, ..., ω_N` on each region. -/
  omega : Fin numRegions → ℝ
  /-- Adjacent regions carry distinct absolute vorticities. -/
  adj_ne : ∀ (k : ℕ) (hk : k + 1 < numRegions),
    omega ⟨k, Nat.lt_of_succ_lt hk⟩ ≠ omega ⟨k + 1, hk⟩
  /-- Gauss constraint `∑_{k=1}^N ω_k σ(A_k) = 0` (`\eqref{Gauss initial}`). -/
  gauss_initial :
    ∑ k : Fin numRegions, omega k * (sphereSurfaceMeasure (region0 k)).toReal = 0
  /-- Lagrangian flow map `φ(t, x)` on `UnitSphere2`. -/
  flow : ℝ → UnitSphere2 → UnitSphere2
  /-- Initial condition `φ(0, x) = x`. -/
  flow_zero : ∀ x : UnitSphere2, flow 0 x = x
  /-- Joint continuity of the flow map on `[0, ∞) × 𝕊²`. -/
  continuousOn_flow : ContinuousOn (Function.uncurry flow) (Set.Ici (0 : ℝ) ×ˢ Set.univ)
  /-- Flow map is measure-preserving at every `t ≥ 0` (`Remark 1.1`). -/
  measurePreserving_flow : ∀ t ≥ 0,
    MeasurePreserving (flow t) sphereSurfaceMeasure sphereSurfaceMeasure
  /-- Evolved regions remain measurable at every `t ≥ 0`. -/
  measurableSet_region : ∀ t ≥ 0, ∀ k, MeasurableSet (flow t '' region0 k)
  /-- Flow map is a bijection at every `t ≥ 0`. -/
  bijective_flow : ∀ t ≥ 0, Function.Bijective (flow t)
  /-- Flow trajectory ODE `∂_t φ(t, x) = u(t, φ(t, x))` with global Biot–Savart velocity
  `u(t, x) = ∇^⊥ G[ω(t)](x)`. -/
  hasDerivAt_flow : ∀ t ≥ 0, ∀ x : UnitSphere2,
    HasDerivAt (fun s ↦ (flow s x : EuclideanSpace ℝ (Fin 3)))
      (biotSavartSphere
        (fun y ↦ ∑ k : Fin numRegions,
          Set.indicator (flow t '' region0 k) (fun _ ↦ omega k) y +
          2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2)
        (flow t x)) t

namespace VortexCapSolution

/-- Evolved region `A_k(t) = φ(t, A_k)` at time `t ≥ 0`. -/
def region {γ : ℝ} (sol : VortexCapSolution γ) (t : ℝ) (k : Fin sol.numRegions) :
    Set UnitSphere2 :=
  sol.flow t '' sol.region0 k

theorem region_def {γ : ℝ} (sol : VortexCapSolution γ) (t : ℝ) (k : Fin sol.numRegions) :
    sol.region t k = sol.flow t '' sol.region0 k := rfl

/-- Absolute vorticity `ζ(t, x) = ∑_{k=1}^N ω_k 1_{A_k(t)}(x)` (`Definition \ref{vcap}`). -/
def absVort {γ : ℝ} (sol : VortexCapSolution γ) (t : ℝ) (x : UnitSphere2) : ℝ :=
  ∑ k : Fin sol.numRegions, Set.indicator (sol.region t k) (fun _ ↦ sol.omega k) x

theorem absVort_def {γ : ℝ} (sol : VortexCapSolution γ) (t : ℝ) (x : UnitSphere2) :
    sol.absVort t x =
      ∑ k : Fin sol.numRegions, Set.indicator (sol.region t k) (fun _ ↦ sol.omega k) x := rfl

/-- Relative vorticity `ω(t, x) = ζ(t, x) + 2γ x₃` (`\eqref{def abso-vort}`). -/
def vort {γ : ℝ} (sol : VortexCapSolution γ) (t : ℝ) (x : UnitSphere2) : ℝ :=
  sol.absVort t x + 2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2

theorem vort_def {γ : ℝ} (sol : VortexCapSolution γ) (t : ℝ) (x : UnitSphere2) :
    sol.vort t x = sol.absVort t x + 2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2 := rfl

/-- Global Biot–Savart velocity field `u(t, x) = ∇^⊥ G[ω(t)](x)`. -/
def velocity {γ : ℝ} (sol : VortexCapSolution γ) (t : ℝ) (x : UnitSphere2) :
    EuclideanSpace ℝ (Fin 3) :=
  biotSavartSphere (sol.vort t) x

theorem velocity_def {γ : ℝ} (sol : VortexCapSolution γ) (t : ℝ) (x : UnitSphere2) :
    sol.velocity t x = biotSavartSphere (sol.vort t) x := rfl

/-- Initial absolute vorticity `ζ₀ = ζ(0, ·)`. -/
def absVort0 {γ : ℝ} (sol : VortexCapSolution γ) : UnitSphere2 → ℝ :=
  sol.absVort 0

theorem absVort0_def {γ : ℝ} (sol : VortexCapSolution γ) :
    sol.absVort0 = sol.absVort 0 := rfl

/-- Initial relative vorticity `ω₀ = ω(0, ·)`. -/
def vort0 {γ : ℝ} (sol : VortexCapSolution γ) : UnitSphere2 → ℝ :=
  sol.vort 0

theorem vort0_def {γ : ℝ} (sol : VortexCapSolution γ) :
    sol.vort0 = sol.vort 0 := rfl

/-- Measurability of `sol.absVort t` for `t ≥ 0`. -/
theorem measurable_absVort {γ : ℝ} (sol : VortexCapSolution γ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (sol.absVort t) := by
  unfold absVort region
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact measurable_const.indicator (sol.measurableSet_region t ht k)

/-- Area conservation `σ(A_k(t)) = σ(A_k)` along the measure-preserving flow (`Remark 1.1`). -/
theorem sphereSurfaceMeasure_region {γ : ℝ} (sol : VortexCapSolution γ) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin sol.numRegions) :
    sphereSurfaceMeasure (sol.region t k) = sphereSurfaceMeasure (sol.region0 k) := by
  have hpre : sol.flow t ⁻¹' sol.region t k = sol.region0 k :=
    Set.preimage_image_eq (sol.region0 k) (sol.bijective_flow t ht).1
  rw [← hpre]
  exact ((sol.measurePreserving_flow t ht).measure_preimage
    (sol.measurableSet_region t ht k).nullMeasurableSet).symm

/-- Preservation of the Gauss zero-mean constraint `∫_{𝕊²} ζ(t, x) dσ(x) = 0` for all `t ≥ 0`
(`Remark 1.1`). -/
theorem satisfiesGaussConstraint_absVort {γ : ℝ} (sol : VortexCapSolution γ)
    {t : ℝ} (ht : 0 ≤ t) :
    SatisfiesGaussConstraint (sol.absVort t) := by
  dsimp only [SatisfiesGaussConstraint, absVort]
  let term : Fin sol.numRegions → UnitSphere2 → ℝ := fun k x ↦
    Set.indicator (sol.region t k) (fun _ ↦ sol.omega k) x
  have hterm_int : ∀ k : Fin sol.numRegions, Integrable (term k) sphereSurfaceMeasure := fun k ↦
    (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
      (sol.measurableSet_region t ht k)
  have hsum_integrable : ∀ s : Finset (Fin sol.numRegions),
      Integrable (fun x ↦ ∑ j ∈ s, term j x) sphereSurfaceMeasure := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hjs ih =>
      simp only [Finset.sum_insert hjs]
      exact (hterm_int j).add ih
  have hsum_int : ∀ s : Finset (Fin sol.numRegions),
      (∫ x : UnitSphere2, ∑ k ∈ s, term k x ∂sphereSurfaceMeasure) =
      ∑ k ∈ s, ∫ x : UnitSphere2, term k x ∂sphereSurfaceMeasure := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
      simp only [Finset.sum_insert hks]
      rw [MeasureTheory.integral_add (hterm_int k) (hsum_integrable s), ih]
  change (∫ x : UnitSphere2, ∑ k : Fin sol.numRegions, term k x ∂sphereSurfaceMeasure) = 0
  rw [hsum_int]
  have hterm : ∀ k : Fin sol.numRegions,
      (∫ x : UnitSphere2, term k x ∂sphereSurfaceMeasure) =
      sol.omega k * (sphereSurfaceMeasure (sol.region0 k)).toReal := by
    intro k
    dsimp only [term]
    rw [VortexCapSolution.region_def,
      MeasureTheory.integral_indicator (sol.measurableSet_region t ht k),
      MeasureTheory.setIntegral_const, Measure.real_def,
      ← VortexCapSolution.region_def, sol.sphereSurfaceMeasure_region ht k, smul_eq_mul, mul_comm]
  simp_rw [hterm]
  exact sol.gauss_initial

/-- Lagrangian transport identity `ζ(t, φ(t, x)) = ζ₀(x)` (`Remark 1.1`). -/
theorem absVort_flow_eq {γ : ℝ} (sol : VortexCapSolution γ) {t : ℝ} (ht : 0 ≤ t)
    (x : UnitSphere2) :
    sol.absVort t (sol.flow t x) = sol.absVort0 x := by
  simp only [absVort0, absVort, region]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmem : sol.flow t x ∈ sol.flow t '' sol.region0 k ↔ x ∈ sol.region0 k :=
    (sol.bijective_flow t ht).1.mem_set_image
  have h0 : sol.flow 0 '' sol.region0 k = sol.region0 k := by
    ext y; simp [sol.flow_zero]
  rw [h0]
  by_cases hx : x ∈ sol.region0 k
  · simp [hmem.mpr hx, hx]
  · simp [mt hmem.mp hx, hx]

/-- `L^∞` norm preservation `‖ζ(t, ·)‖_{L^∞} = ‖ζ₀‖_{L^∞}` along the Lagrangian flow
(`\eqref{bound AV}`). -/
theorem eLpNorm_top_absVort_eq {γ : ℝ} (sol : VortexCapSolution γ) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (sol.absVort t) ∞ sphereSurfaceMeasure =
      eLpNorm sol.absVort0 ∞ sphereSurfaceMeasure := by
  have hmp := sol.measurePreserving_flow t ht
  have hcomp : sol.absVort t ∘ sol.flow t = sol.absVort0 := by
    ext x; exact sol.absVort_flow_eq ht x
  rw [← hcomp]
  exact (MeasureTheory.eLpNorm_comp_measurePreserving
    (sol.measurable_absVort ht).aestronglyMeasurable hmp).symm

/-- Every `VortexCapSolution γ` defines a general `BarotropicSolution γ`. -/
def toBarotropicSolution {γ : ℝ} (sol : VortexCapSolution γ) : BarotropicSolution γ where
  absVort0 := sol.absVort0
  measurable_absVort0 := sol.measurable_absVort le_rfl
  gauss_initial := sol.satisfiesGaussConstraint_absVort le_rfl
  flow := sol.flow
  flow_zero := sol.flow_zero
  continuousOn_flow := sol.continuousOn_flow
  measurePreserving_flow := sol.measurePreserving_flow
  bijective_flow := sol.bijective_flow
  absVort := sol.absVort
  measurable_absVort := fun _ ht ↦ sol.measurable_absVort ht
  absVort_flow_eq := fun _ ht ↦ sol.absVort_flow_eq ht
  hasDerivAt_flow := sol.hasDerivAt_flow

end VortexCapSolution

/-- Nonlinear `L¹`-Lyapunov stability of a monotone zonal cap `ζ_⋆` for vortex cap solutions
of the barotropic model (`Theorem \ref{thm stab CM}`, Caprino–Marchioro 1988, Thm. 1.1). -/
def IsL1LyapunovStable (γ : ℝ) (cap : ZonalVortexCap) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ sol : VortexCapSolution γ,
    (∫ x : UnitSphere2, |sol.absVort0 x - cap.profile x| ∂sphereSurfaceMeasure) < δ →
    ∀ t ≥ 0, (∫ x : UnitSphere2, |sol.absVort t x - cap.profile x| ∂sphereSurfaceMeasure) < ε

end Papers.arxiv_2505_12197
