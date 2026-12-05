module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C Fetecau, Hansol Park, Vishnu
   Vaidya, "Global energy minimizers for a diffusion-aggregation model on sphere",
   arXiv:2509.23227, https://arxiv.org/abs/2509.23227, DOI:
   https://doi.org/10.1088/1361-6544/ae6961. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalZonal
public import Papers.arxiv_2509_23227.Defs
public import TauCeti.Geometry.Sphere.LinearIsometry

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Spherical Surface Measure, Orthogonal Invariance, Zonal Integration, and Moments

This module establishes the measure-theoretic, geometric, and zonal-integration foundations on
the unit sphere $\mathbb{S}^d \subset \mathbb{R}^{d+1}$ for the nonlinear diffusion-aggregation
free energy model under standard Lean axioms.

## Main declarations

* **Surface measure & area bridges**: `instIsFiniteMeasureSphereMeasure`,
  `instIsOpenPosMeasureSphereMeasure`, `sphereMeasure_univ`, `sphereMeasure_real_univ`,
  `euclideanHausdorffMeasure_restrict_unitSphere`, `sphereSurfaceArea_eq_mul_unitBallVolume`,
  `roundSphereVolume_eq_sphereSurfaceArea`, `roundSphereVolume_one`, `roundSphereVolume_two`,
  `roundSphereVolume_eq_mul_integral_sin_pow`, `roundSphereVolume_eq_unitBallVolume_mul_Gamma`,
  `sphereMeasure_singleton`, `nullSingletonClass_sphereMeasure`.
* **Colatitude, caps & orthogonal invariance**: `inner_mem_Icc_unitSphere`,
  `colatitude_mem_Icc`, `cos_colatitude`, `norm_sub_sq_unitSphere`,
  `colatitude_le_iff_mem_closedSphericalCap`, `map_unitSphereEquiv_sphereMeasure`,
  `integral_comp_unitSphereEquiv`, `exists_linearIsometryEquiv_apply_eq`.
* **Zonal integration & spherical moments**: `integral_zonal_sphereMeasure`,
  `integral_zonal_cap_sphereMeasure`, `centerOfMass_zonal_eq_smul`,
  `integral_coe_sphereMeasure`, `integral_cos_mul_sin_pow`, `integral_cos_sq_mul_sin_pow`,
  `integral_inner_sq_sphereMeasure`, `centerOfMass_inner_eq_smul`.

## Source correspondence

* `arXiv:2509.23227`, `main.tex`:
  - `\label{eqn:cm}`, `\label{eqn:rho-uni}`: `centerOfMass_zonal_eq_smul`,
    `integral_coe_sphereMeasure`, `centerOfMass_uniformDensity`, `isProbDensity_uniformDensity`
  - `\label{eqn:cossin-rel}`: `integral_cos_sq_mul_sin_pow`, `integral_inner_sq_sphereMeasure`
  - Appendix spherical surface area and zonal integration identities:
    `roundSphereVolume_eq_mul_integral_sin_pow`, `roundSphereVolume_eq_unitBallVolume_mul_Gamma`,
    `integral_zonal_sphereMeasure`, `integral_zonal_cap_sphereMeasure`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_23227

open MeasureTheory Metric Set Filter
open scoped ENNReal Pointwise RealInnerProductSpace Topology

/-! ### Surface measure instances, total area, and Gamma-function identities -/

/-- The canonical surface measure $\mathrm{d}S$ on $\mathbb{S}^d$ is a finite measure. -/
instance instIsFiniteMeasureSphereMeasure (d : ℕ) : IsFiniteMeasure (sphereMeasure d) := by
  rw [sphereMeasure_def]; infer_instance

/-- The canonical surface measure $\mathrm{d}S$ assigns positive mass to nonempty open sets. -/
instance instIsOpenPosMeasureSphereMeasure (d : ℕ) : (sphereMeasure d).IsOpenPosMeasure := by
  rw [sphereMeasure_def]; infer_instance

/-- Extended-nonnegative total surface area of $\mathbb{S}^d$ under `sphereMeasure d`. -/
theorem sphereMeasure_univ (d : ℕ) :
    sphereMeasure d Set.univ = ENNReal.ofReal (TauCeti.roundSphereVolume d) := by
  rw [sphereMeasure_def, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    Nat.cast_add, Nat.cast_one, ← TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]

/-- Real-valued total surface area of $\mathbb{S}^d$ under `sphereMeasure d`. -/
theorem sphereMeasure_real_univ (d : ℕ) :
    (sphereMeasure d).real Set.univ = TauCeti.roundSphereVolume d := by
  rw [Measure.real, sphereMeasure_univ,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos d).le]

/-- Restricting $d$-dimensional Euclidean Hausdorff measure on $\mathbb{R}^{d+1}$ to the unit
sphere $\mathbb{S}^d$ agrees with the ambient pushforward of `sphereMeasure d`. -/
theorem euclideanHausdorffMeasure_restrict_unitSphere (d : ℕ) :
    (μHE[d] : Measure (AmbientSpace d)).restrict (Metric.sphere 0 1) =
      (sphereMeasure d).map (↑) := by
  have h := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := AmbientSpace d)
  rwa [finrank_euclideanSpace_fin, Nat.add_sub_cancel, ← sphereMeasure_def] at h

/-- For $d \ge 1$, the surface area of $\mathbb{S}^{d-1} \subset \mathbb{R}^d$ equals $d w_d$,
where $w_d$ is the Lebesgue volume of the unit ball in $\mathbb{R}^d$. -/
theorem sphereSurfaceArea_eq_mul_unitBallVolume {d : ℕ} (hd : 1 ≤ d) :
    MvPolynomial.sphereSurfaceArea d = (d : ℝ) * Metric.unitBallVolume d := by
  have hhalf : (0 : ℝ) < (d : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hd) two_pos
  have hG : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hhalf).ne'
  rw [MvPolynomial.sphereSurfaceArea_def, Metric.unitBallVolume_def, Real.Gamma_add_one hhalf.ne']
  field_simp [hG]

/-- Identification of `TauCeti.roundSphereVolume d` ($|\mathbb{S}^d|$) with
`MvPolynomial.sphereSurfaceArea (d + 1)`. -/
theorem roundSphereVolume_eq_sphereSurfaceArea (d : ℕ) :
    TauCeti.roundSphereVolume d = MvPolynomial.sphereSurfaceArea (d + 1) := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, MvPolynomial.sphereSurfaceArea_def,
    Nat.cast_add, Nat.cast_one]

/-- The surface measure `sphereMeasure d` equals $|\mathbb{S}^d|$ times the uniform probability
measure on $\mathbb{S}^d$. -/
theorem sphereMeasure_eq_smul_uniformSphereMeasure (d : ℕ) :
    sphereMeasure d =
      ENNReal.ofReal (TauCeti.roundSphereVolume d) •
        TauCeti.Probability.uniformSphereMeasure (AmbientSpace d) := by
  rw [sphereMeasure_def, roundSphereVolume_eq_sphereSurfaceArea]
  exact MvPolynomial.toSphere_eq_smul_uniformSphereMeasure (by omega : 1 ≤ d + 1)

/-- Circumference of the unit circle: $|\mathbb{S}^1| = 2\pi$. -/
theorem roundSphereVolume_one : TauCeti.roundSphereVolume 1 = 2 * Real.pi := by
  rw [roundSphereVolume_eq_sphereSurfaceArea, MvPolynomial.sphereSurfaceArea_two]

/-- Surface area of the two-dimensional unit sphere: $|\mathbb{S}^2| = 4\pi$. -/
theorem roundSphereVolume_two : TauCeti.roundSphereVolume 2 = 4 * Real.pi := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hpi : Real.pi ^ (((2 : ℕ) + 1 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' Real.pi_pos.le (by norm_num)]; congr 1; norm_num
  have hG : Real.Gamma (((2 : ℕ) + 1 : ℝ) / 2) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show (((2 : ℕ) + 1 : ℝ) / 2) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [hpi, hG]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

/-- For $d \ge 1$, every singleton on $\mathbb{S}^d$ has zero surface measure. -/
theorem sphereMeasure_singleton {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) :
    sphereMeasure d {x₀} = 0 := by
  rw [sphereMeasure_def, Measure.toSphere_apply' volume (measurableSet_singleton x₀)]
  let K : Submodule ℝ (AmbientSpace d) := ℝ ∙ (x₀ : AmbientSpace d)
  have hK : K ≠ ⊤ := fun htop ↦ by
    have hfin := congrArg (fun S : Submodule ℝ (AmbientSpace d) ↦ Module.finrank ℝ S) htop
    have h1 : Module.finrank ℝ K = 1 :=
      finrank_span_singleton (ne_zero_of_mem_sphere one_ne_zero x₀)
    rw [h1, finrank_top, finrank_euclideanSpace_fin] at hfin; omega
  have hsub : Ioo (0 : ℝ) 1 • (((↑) : UnitSphere d → AmbientSpace d) '' {x₀}) ⊆ K := by
    rintro _ ⟨r, -, _, ⟨z, hz, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff.mp hz]
    exact Submodule.smul_mem K r (Submodule.mem_span_singleton_self _)
  rw [measure_mono_null hsub (Measure.addHaar_submodule volume K hK), mul_zero]

/-- For $d \ge 1$, `sphereMeasure d` assigns zero mass to every singleton. -/
theorem nullSingletonClass_sphereMeasure {d : ℕ} (hd : 1 ≤ d) :
    NullSingletonClass (sphereMeasure d) :=
  ⟨sphereMeasure_singleton hd⟩

/-! ### Colatitude, chordal distance, spherical caps, and orthogonal invariance -/

/-- The inner product of any two points on $\mathbb{S}^d$ lies in $[-1, 1]$. -/
theorem inner_mem_Icc_unitSphere {d : ℕ} (x y : UnitSphere d) :
    ⟪(x : AmbientSpace d), (y : AmbientSpace d)⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm (x : AmbientSpace d) (y : AmbientSpace d)
  rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at h
  exact abs_le.mp h

/-- The colatitude angle $\theta_x = \arccos\langle x_0, x\rangle$ lies in $[0, \pi]$. -/
theorem colatitude_mem_Icc {d : ℕ} (x₀ x : UnitSphere d) :
    colatitude x₀ x ∈ Set.Icc 0 Real.pi := by
  rw [colatitude_def]; exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- At the pole $x_0$ itself, the colatitude vanishes. -/
theorem colatitude_self {d : ℕ} (x₀ : UnitSphere d) : colatitude x₀ x₀ = 0 := by
  rw [colatitude_def, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, Real.arccos_one]

/-- Symmetry of the colatitude angle in its two spherical arguments. -/
theorem colatitude_comm {d : ℕ} (x₀ x : UnitSphere d) : colatitude x₀ x = colatitude x x₀ := by
  rw [colatitude_def, colatitude_def, real_inner_comm]

/-- Cosine of the colatitude recovers the Euclidean inner product $\langle x_0, x\rangle$. -/
theorem cos_colatitude {d : ℕ} (x₀ x : UnitSphere d) :
    Real.cos (colatitude x₀ x) = ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
  rw [colatitude_def]
  exact Real.cos_arccos (inner_mem_Icc_unitSphere x₀ x).1 (inner_mem_Icc_unitSphere x₀ x).2

/-- Squared Euclidean chordal distance $\|x - y\|^2 = 2 - 2\langle x, y\rangle$ on
$\mathbb{S}^d$. -/
theorem norm_sub_sq_unitSphere {d : ℕ} (x y : UnitSphere d) :
    ‖(x : AmbientSpace d) - (y : AmbientSpace d)‖ ^ 2 =
      2 - 2 * ⟪(x : AmbientSpace d), (y : AmbientSpace d)⟫ := by
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y]; ring

/-- For $\phi \in [0, \pi]$, the geodesic cap condition $\theta_x \le \phi$ is equivalent to
membership in `Metric.closedSphericalCap x₀ (Real.cos φ)`. -/
theorem colatitude_le_iff_mem_closedSphericalCap {d : ℕ} (x₀ x : UnitSphere d) {φ : ℝ}
    (hφ : φ ∈ Set.Icc 0 Real.pi) :
    colatitude x₀ x ≤ φ ↔ x ∈ Metric.closedSphericalCap (x₀ : AmbientSpace d) (Real.cos φ) := by
  rw [Metric.mem_closedSphericalCap, real_inner_comm, ← cos_colatitude x₀ x]
  exact (Real.strictAntiOn_cos.le_iff_ge hφ (colatitude_mem_Icc x₀ x)).symm

/-- Every linear isometric equivalence of $\mathbb{R}^{d+1}$ preserves `colatitude` on
$\mathbb{S}^d$. -/
theorem colatitude_unitSphereEquiv {d : ℕ} (R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d)
    (x₀ x : UnitSphere d) :
    colatitude (R.unitSphereEquiv x₀) (R.unitSphereEquiv x) = colatitude x₀ x := by
  rw [colatitude_def, colatitude_def, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
    LinearIsometryEquiv.coe_unitSphereEquiv_apply, R.inner_map_map]

/-- Orthogonal invariance of `sphereMeasure d` under any linear isometric equivalence of
$\mathbb{R}^{d+1}$. -/
theorem map_unitSphereEquiv_sphereMeasure {d : ℕ} (R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d) :
    (sphereMeasure d).map R.unitSphereEquiv = sphereMeasure d := by
  have hfun : (R.unitSphereEquiv : UnitSphere d → UnitSphere d) =
      Subtype.map R (fun x hx ↦ by simpa using hx) := by
    ext1 x; apply Subtype.ext; rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, Subtype.map_coe]
  rw [sphereMeasure_def, hfun, R.map_toSphere, R.measurePreserving.map_eq]

private lemma measurableEmbedding_unitSphereEquiv {d : ℕ}
    (R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d) :
    MeasurableEmbedding R.unitSphereEquiv := by
  have hfun : (R.unitSphereEquiv : UnitSphere d → UnitSphere d) =
      R.unitSphereIsometryEquiv.toHomeomorph := by ext1 x; apply Subtype.ext; simp
  rw [hfun]; exact R.unitSphereIsometryEquiv.toHomeomorph.measurableEmbedding

/-- Orthogonal invariance of Bochner integration on $\mathbb{S}^d$. -/
theorem integral_comp_unitSphereEquiv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d) (f : UnitSphere d → E) :
    ∫ x, f (R.unitSphereEquiv x) ∂sphereMeasure d = ∫ x, f x ∂sphereMeasure d := by
  rw [← (measurableEmbedding_unitSphereEquiv R).integral_map, map_unitSphereEquiv_sphereMeasure]

/-- Orthogonal invariance of lower Lebesgue integration on $\mathbb{S}^d$. -/
theorem lintegral_comp_unitSphereEquiv {d : ℕ} (R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d)
    (f : UnitSphere d → ℝ≥0∞) :
    ∫⁻ x, f (R.unitSphereEquiv x) ∂sphereMeasure d = ∫⁻ x, f x ∂sphereMeasure d := by
  rw [← (measurableEmbedding_unitSphereEquiv R).lintegral_map, map_unitSphereEquiv_sphereMeasure]

/-- Orthogonal invariance of integrability on $\mathbb{S}^d$. -/
theorem integrable_comp_unitSphereEquiv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d) {f : UnitSphere d → E} :
    Integrable (fun x ↦ f (R.unitSphereEquiv x)) (sphereMeasure d) ↔
      Integrable f (sphereMeasure d) :=
  ((measurableEmbedding_unitSphereEquiv R).integrable_map_iff (g := f)
    (μ := sphereMeasure d)).symm.trans (by rw [map_unitSphereEquiv_sphereMeasure])

/-- Equivariance of `centerOfMass` under orthogonal transformations of $\mathbb{R}^{d+1}$. -/
theorem centerOfMass_comp_unitSphereEquiv {d : ℕ} (R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d)
    (ρ : UnitSphere d → ℝ) :
    centerOfMass d (fun x ↦ ρ (R.unitSphereEquiv x)) = R.symm (centerOfMass d ρ) := by
  rw [centerOfMass_def, centerOfMass_def, ← integral_comp_unitSphereEquiv R.symm]
  have happ (y : UnitSphere d) : R.unitSphereEquiv (R.symm.unitSphereEquiv y) = y := by
    apply Subtype.ext; simp
  simp_rw [happ, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  simpa only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, map_smul] using
    R.symm.toContinuousLinearEquiv.integral_comp_comm (μ := sphereMeasure d)
      (fun y : UnitSphere d ↦ ρ y • (y : AmbientSpace d))

/-- Transitivity of the orthogonal group $O(d+1)$ on the unit sphere $\mathbb{S}^d$. -/
theorem exists_linearIsometryEquiv_apply_eq {d : ℕ} (u v : UnitSphere d) :
    ∃ R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d, R.unitSphereEquiv u = v :=
  MulAction.exists_smul_eq (AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d) u v

/-! ### Zonal and cap-zonal integration formulas -/

/-- Any continuous profile $g : [-1, 1] \to \mathbb{R}$ defines an integrable zonal function on
$\mathbb{S}^d$. -/
theorem integrable_zonal_sphereMeasure {d : ℕ} (x₀ : UnitSphere d) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    Integrable (fun x : UnitSphere d ↦ g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫)
      (sphereMeasure d) :=
  (hg.comp_continuous (continuous_const.inner continuous_subtype_val)
    fun x ↦ inner_mem_Icc_unitSphere x₀ x).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Polar colatitude integration for continuous zonal profiles on $\mathbb{S}^d$ ($d \ge 1$):
$\int_{\mathbb{S}^d} g(\langle x_0, x\rangle)\,\mathrm{d}S(x)
= d w_d \int_0^\pi g(\cos\theta)\sin^{d-1}\theta\,\mathrm{d}\theta$. -/
theorem integral_zonal_sphereMeasure {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    ∫ x, g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∂sphereMeasure d =
      (d : ℝ) * Metric.unitBallVolume d *
        ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ ^ (d - 1) := by
  rw [sphereMeasure_def, MvPolynomial.integral_zonal_toSphere (n := d + 1) (by omega) x₀
    (MvPolynomial.aestronglyMeasurable_map_inner_of_continuousOn x₀ hg),
    Nat.add_sub_cancel, show d + 1 - 2 = d - 1 by omega,
    sphereSurfaceArea_eq_mul_unitBallVolume hd]

/-- Surface area $|\mathbb{S}^d| = d w_d \int_0^\pi \sin^{d-1}\theta\,\mathrm{d}\theta$
($d \ge 1$). -/
theorem roundSphereVolume_eq_mul_integral_sin_pow {d : ℕ} (hd : 1 ≤ d) :
    TauCeti.roundSphereVolume d =
      (d : ℝ) * Metric.unitBallVolume d * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) := by
  let e₀ : UnitSphere d := ⟨EuclideanSpace.single 0 1, by simp⟩
  simpa only [integral_const, sphereMeasure_real_univ, smul_eq_mul, mul_one, one_mul] using
    integral_zonal_sphereMeasure hd e₀ (g := fun _ ↦ (1 : ℝ)) continuousOn_const

/-- Gamma formula $|\mathbb{S}^d| = d w_d \sqrt{\pi}\,\Gamma(d / 2) / \Gamma((d + 1) / 2)$
($d \ge 1$). -/
theorem roundSphereVolume_eq_unitBallVolume_mul_Gamma {d : ℕ} (hd : 1 ≤ d) :
    TauCeti.roundSphereVolume d =
      (d : ℝ) * Metric.unitBallVolume d * Real.sqrt Real.pi *
        Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) := by
  have hG : Real.Gamma ((d : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr hd) two_pos)).ne'
  have hG1 : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi : Real.pi ^ ((d : ℝ) / 2) * Real.sqrt Real.pi = Real.pi ^ (((d : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; ring
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, ← hpi,
    ← sphereSurfaceArea_eq_mul_unitBallVolume hd, MvPolynomial.sphereSurfaceArea_def]
  field_simp [hG, hG1]

/-- Gamma-function evaluation of $\int_0^\pi \sin^{d-1}\theta\,\mathrm{d}\theta$ for $d \ge 1$. -/
theorem integral_sin_pow_eq_sqrt_pi_mul_Gamma {d : ℕ} (hd : 1 ≤ d) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) =
      Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) := by
  have hd_ne : (d : ℝ) * Metric.unitBallVolume d ≠ 0 :=
    mul_ne_zero (Nat.cast_pos.mpr hd).ne' (Metric.unitBallVolume_ne_zero d)
  have h := (roundSphereVolume_eq_mul_integral_sin_pow hd).symm.trans
    (roundSphereVolume_eq_unitBallVolume_mul_Gamma hd)
  apply mul_left_cancel₀ hd_ne
  rw [h]; ring

private lemma capZonal_eq_indicator_inner {d : ℕ} (x₀ x : UnitSphere d) {φ : ℝ}
    (hφ : φ ∈ Set.Icc 0 Real.pi) (h : ℝ → ℝ) :
    (if colatitude x₀ x ≤ φ then h (Real.cos (colatitude x₀ x)) else 0) =
      (Set.Icc (Real.cos φ) 1).indicator h ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
  have hle : colatitude x₀ x ≤ φ ↔
      ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∈ Set.Icc (Real.cos φ) 1 := by
    rw [colatitude_le_iff_mem_closedSphericalCap x₀ x hφ, Metric.mem_closedSphericalCap,
      real_inner_comm]
    exact ⟨fun hc ↦ ⟨hc, (inner_mem_Icc_unitSphere x₀ x).2⟩, fun hc ↦ hc.1⟩
  split_ifs with hx
  · rw [indicator_of_mem (hle.mp hx), cos_colatitude]
  · rw [indicator_of_notMem (hx ∘ hle.mpr)]

/-- Any continuous profile $h : [\cos\phi, 1] \to \mathbb{R}$ ($\phi \in [0, \pi]$) defines an
integrable cap-supported zonal function on $\mathbb{S}^d$. -/
theorem integrable_zonal_cap_sphereMeasure {d : ℕ} (x₀ : UnitSphere d) {φ : ℝ}
    (hφ : φ ∈ Set.Icc 0 Real.pi) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc (Real.cos φ) 1)) :
    Integrable
      (fun x : UnitSphere d ↦ if colatitude x₀ x ≤ φ then h (Real.cos (colatitude x₀ x)) else 0)
      (sphereMeasure d) := by
  let S : Set (UnitSphere d) := Metric.closedSphericalCap (x₀ : AmbientSpace d) (Real.cos φ)
  have hS_meas : MeasurableSet S := (Metric.isClosed_closedSphericalCap _ _).measurableSet
  have hfun : (fun x : UnitSphere d ↦
      if colatitude x₀ x ≤ φ then h (Real.cos (colatitude x₀ x)) else 0) =
      S.indicator (fun x : UnitSphere d ↦ h ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) := by
    ext x; split_ifs with hx
    · rw [indicator_of_mem ((colatitude_le_iff_mem_closedSphericalCap x₀ x hφ).mp hx),
        cos_colatitude]
    · rw [indicator_of_notMem (hx ∘ (colatitude_le_iff_mem_closedSphericalCap x₀ x hφ).mpr)]
  rw [hfun, integrable_indicator_iff hS_meas]
  have hcont : ContinuousOn
      (fun x : UnitSphere d ↦ h ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) S :=
    hh.comp (continuous_const.inner continuous_subtype_val).continuousOn fun x hx ↦
      ⟨by simpa only [S, Metric.mem_closedSphericalCap, real_inner_comm (x : AmbientSpace d)]
          using hx, (inner_mem_Icc_unitSphere x₀ x).2⟩
  obtain ⟨C, hC⟩ := (Metric.isCompact_closedSphericalCap _ _).exists_bound_of_continuousOn hcont
  refine Integrable.mono' (integrable_const (max C 0)) (hcont.aestronglyMeasurable hS_meas) ?_
  filter_upwards [ae_restrict_mem hS_meas] with x hx
  exact (hC x hx).trans (le_max_left _ _)

/-- Polar colatitude integration formula for cap-supported zonal functions on $\mathbb{S}^d$
($d \ge 1$, $\phi \in [0, \pi]$):
$\int_{\{\theta_x \le \phi\}} h(\cos\theta_x)\,\mathrm{d}S(x)
= d w_d \int_0^\phi h(\cos\theta)\sin^{d-1}\theta\,\mathrm{d}\theta$. -/
theorem integral_zonal_cap_sphereMeasure {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) {φ : ℝ}
    (hφ : φ ∈ Set.Icc 0 Real.pi) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (Real.cos φ) 1)) :
    ∫ x, (if colatitude x₀ x ≤ φ then h (Real.cos (colatitude x₀ x)) else 0) ∂sphereMeasure d =
      (d : ℝ) * Metric.unitBallVolume d *
        ∫ θ in (0 : ℝ)..φ, h (Real.cos θ) * Real.sin θ ^ (d - 1) := by
  let g : ℝ → ℝ := (Set.Icc (Real.cos φ) 1).indicator h
  simp_rw [capZonal_eq_indicator_inner x₀ _ hφ h]
  have hg_meas : AEStronglyMeasurable g
      ((TauCeti.Probability.uniformSphereMeasure (AmbientSpace d)).map
        (fun η : UnitSphere d ↦ ⟪(x₀ : AmbientSpace d), (η : AmbientSpace d)⟫)) :=
    (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
      (hh.aestronglyMeasurable measurableSet_Icc)
  rw [sphereMeasure_def, MvPolynomial.integral_zonal_toSphere (n := d + 1) (by omega) x₀ hg_meas,
    Nat.add_sub_cancel, show d + 1 - 2 = d - 1 by omega,
    sphereSurfaceArea_eq_mul_unitBallVolume hd]
  congr 1
  have hcos_mem : ∀ θ ∈ Set.Icc 0 φ, Real.cos θ ∈ Set.Icc (Real.cos φ) 1 := fun θ hθ ↦
    ⟨Real.strictAntiOn_cos.antitoneOn ⟨hθ.1, hθ.2.trans hφ.2⟩ hφ hθ.2, Real.cos_le_one θ⟩
  have hcont_left : ContinuousOn
      (fun θ : ℝ ↦ h (Real.cos θ) * Real.sin θ ^ (d - 1)) (Set.Icc 0 φ) :=
    (hh.comp Real.continuous_cos.continuousOn hcos_mem).mul
      (Real.continuous_sin.pow (d - 1)).continuousOn
  have heq_left : Set.EqOn (fun θ : ℝ ↦ g (Real.cos θ) * Real.sin θ ^ (d - 1))
      (fun θ : ℝ ↦ h (Real.cos θ) * Real.sin θ ^ (d - 1)) (Set.uIcc 0 φ) := by
    rw [Set.uIcc_of_le hφ.1]; intro θ hθ; dsimp only [g]; rw [indicator_of_mem (hcos_mem θ hθ)]
  have hint_left : IntervalIntegrable
      (fun θ : ℝ ↦ g (Real.cos θ) * Real.sin θ ^ (d - 1)) volume 0 φ :=
    (hcont_left.intervalIntegrable_of_Icc hφ.1).congr
      (fun θ hθ ↦ (heq_left (Set.uIoc_subset_uIcc hθ)).symm)
  have hzero_right : ∀ θ ∈ Set.Ioc φ Real.pi, g (Real.cos θ) * Real.sin θ ^ (d - 1) = 0 := by
    intro θ hθ
    have hlt : Real.cos θ < Real.cos φ :=
      Real.strictAntiOn_cos hφ ⟨hφ.1.trans hθ.1.le, hθ.2⟩ hθ.1
    dsimp only [g]
    rw [indicator_of_notMem (fun hc : Real.cos θ ∈ Set.Icc (Real.cos φ) 1 ↦
      not_le_of_gt hlt hc.1), zero_mul]
  have hint_right : IntervalIntegrable
      (fun θ : ℝ ↦ g (Real.cos θ) * Real.sin θ ^ (d - 1)) volume φ Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hφ.2).mpr <|
      integrableOn_zero.congr_fun (fun θ hθ ↦ (hzero_right θ hθ).symm) measurableSet_Ioc
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right,
    intervalIntegral.integral_congr heq_left, intervalIntegral.integral_of_le hφ.2,
    setIntegral_eq_zero_of_forall_eq_zero hzero_right, add_zero]

/-- Real surface area of the closed spherical cap of geodesic radius $\phi \in [0, \pi]$ on
$\mathbb{S}^d$ ($d \ge 1$). -/
theorem sphereMeasure_real_closedSphericalCap {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) {φ : ℝ}
    (hφ : φ ∈ Set.Icc 0 Real.pi) :
    (sphereMeasure d).real (Metric.closedSphericalCap (x₀ : AmbientSpace d) (Real.cos φ)) =
      (d : ℝ) * Metric.unitBallVolume d * ∫ θ in (0 : ℝ)..φ, Real.sin θ ^ (d - 1) := by
  rw [← integral_indicator_one (Metric.isClosed_closedSphericalCap _ _).measurableSet]
  have h := integral_zonal_cap_sphereMeasure hd x₀ hφ (h := fun _ ↦ (1 : ℝ)) continuousOn_const
  simp only [one_mul] at h; rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; split_ifs with hx
  · rw [indicator_of_mem ((colatitude_le_iff_mem_closedSphericalCap x₀ x hφ).mp hx), Pi.one_apply]
  · rw [indicator_of_notMem (hx ∘ (colatitude_le_iff_mem_closedSphericalCap x₀ x hφ).mpr)]

/-! ### Center of mass of zonal profiles and spherical moments -/

/-- The center of mass of any integrable zonal function $f(x) = g(\langle x_0, x\rangle)$ on
$\mathbb{S}^d$ points along the pole $x_0$, with scalar moment
$\int_{\mathbb{S}^d} \langle x_0, x\rangle f(x)\,\mathrm{d}S(x)$. -/
theorem centerOfMass_zonal_eq_smul {d : ℕ} (x₀ : UnitSphere d)
    {f : UnitSphere d → ℝ} {g : ℝ → ℝ} (hf : Integrable f (sphereMeasure d))
    (hfg : ∀ x, f x = g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) :
    centerOfMass d f =
      (∫ x, ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ * f x ∂sphereMeasure d) •
        (x₀ : AmbientSpace d) := by
  let K : Submodule ℝ (AmbientSpace d) := ℝ ∙ (x₀ : AmbientSpace d)
  let R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d := K.reflection
  have hRx₀ : R (x₀ : AmbientSpace d) = (x₀ : AmbientSpace d) :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have hfR : ∀ x : UnitSphere d, f (R.symm.unitSphereEquiv x) = f x := fun x ↦ by
    have hinner_R : ⟪(x₀ : AmbientSpace d), R (x : AmbientSpace d)⟫ =
        ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ :=
      (congrArg (⟪·, R (x : AmbientSpace d)⟫) hRx₀.symm).trans (R.inner_map_map _ _)
    rw [hfg (R.symm.unitSphereEquiv x), hfg x, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    change g ⟪(x₀ : AmbientSpace d), K.reflection.symm (x : AmbientSpace d)⟫ = _
    rw [Submodule.reflection_symm]; exact congrArg g hinner_R
  have hcm_fix : K.reflection (centerOfMass d f) = centerOfMass d f := by
    have hcomp := centerOfMass_comp_unitSphereEquiv R.symm f
    rwa [LinearIsometryEquiv.symm_symm, show (fun x ↦ f (R.symm.unitSphereEquiv x)) = f from
      funext hfR, eq_comm] at hcomp
  have hproj : K.starProjection (centerOfMass d f) = centerOfMass d f := by
    rw [Submodule.reflection_apply] at hcm_fix
    have hadd : (2 : ℝ) • K.starProjection (centerOfMass d f) = (2 : ℝ) • centerOfMass d f := by
      rw [two_smul ℝ, two_smul ℝ]; simpa only [two_smul] using sub_eq_iff_eq_add.mp hcm_fix
    exact smul_right_injective (AmbientSpace d) (two_ne_zero : (2 : ℝ) ≠ 0) hadd
  have hsmul_int : Integrable (fun x : UnitSphere d ↦ f x • (x : AmbientSpace d))
      (sphereMeasure d) :=
    hf.norm.mono' (hf.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by rw [norm_smul, norm_eq_of_mem_sphere x, mul_one])
  have hclm := (innerSL ℝ (x₀ : AmbientSpace d)).integral_comp_comm hsmul_int
  rw [innerSL_apply_apply] at hclm
  rw [← hproj, Submodule.starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere x₀),
    centerOfMass_def, ← hclm]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [innerSL_apply_apply, real_inner_smul_right, mul_comm]

/-- First vector moment on $\mathbb{S}^d$: $\int_{\mathbb{S}^d} x\,\mathrm{d}S(x) = 0$. -/
theorem integral_coe_sphereMeasure (d : ℕ) :
    ∫ x : UnitSphere d, (x : AmbientSpace d) ∂sphereMeasure d = 0 := by
  rw [sphereMeasure_eq_smul_uniformSphereMeasure, integral_smul_measure,
    TauCeti.Probability.integral_coe_uniformSphereMeasure, smul_zero]

/-- Every linear observable $\langle v, x\rangle$ has mean zero over $\mathbb{S}^d$. -/
theorem integral_inner_sphereMeasure (d : ℕ) (v : AmbientSpace d) :
    ∫ x : UnitSphere d, ⟪v, (x : AmbientSpace d)⟫ ∂sphereMeasure d = 0 := by
  have hint : Integrable (fun x : UnitSphere d ↦ (x : AmbientSpace d)) (sphereMeasure d) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (.of_compactSpace _)
  simpa only [innerSL_apply_apply, integral_coe_sphereMeasure, inner_zero_right] using
    (innerSL ℝ v).integral_comp_comm hint

/-- The uniform density $\rho_{\mathrm{uni}}$ is a valid probability density on $\mathbb{S}^d$. -/
theorem isProbDensity_uniformDensity (d : ℕ) : IsProbDensity d (uniformDensity d) := by
  rw [isProbDensity_iff, uniformDensity_def]
  have hpos := TauCeti.roundSphereVolume_pos d
  refine ⟨integrable_const _, ae_of_all _ fun _ ↦ (div_pos one_pos hpos).le, ?_⟩
  rw [integral_const, sphereMeasure_real_univ, smul_eq_mul, mul_one_div_cancel hpos.ne']

/-- The center of mass of `uniformDensity d` is the origin. -/
theorem centerOfMass_uniformDensity (d : ℕ) : centerOfMass d (uniformDensity d) = 0 := by
  rw [centerOfMass_def, uniformDensity_def, integral_smul, integral_coe_sphereMeasure, smul_zero]

/-- Reflection antisymmetry around $\theta = \pi / 2$ annihilates
$\int_0^\pi \cos\theta \sin^k\theta\,\mathrm{d}\theta$ for every $k \in \mathbb{N}$. -/
theorem integral_cos_mul_sin_pow (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin θ ^ k = 0 := by
  have hsym := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ Real.cos θ * Real.sin θ ^ k) Real.pi (a := 0) (b := Real.pi)
  simp only [sub_self, sub_zero, Real.cos_pi_sub, Real.sin_pi_sub, neg_mul,
    intervalIntegral.integral_neg] at hsym
  linarith

/-- Trigonometric second-moment reduction on $[0, \pi]$ for $d \ge 1$:
$\int_0^\pi \cos^2\theta \sin^{d-1}\theta\,\mathrm{d}\theta
= \frac{1}{d+1} \int_0^\pi \sin^{d-1}\theta\,\mathrm{d}\theta$. -/
theorem integral_cos_sq_mul_sin_pow {d : ℕ} (hd : 1 ≤ d) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * Real.sin θ ^ (d - 1) =
      (1 / ((d : ℝ) + 1)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) := by
  set n : ℕ := d - 1
  have hfun : (fun θ : ℝ ↦ Real.cos θ ^ 2 * Real.sin θ ^ n) =
      fun θ : ℝ ↦ Real.sin θ ^ n - Real.sin θ ^ (n + 2) := by ext θ; rw [Real.cos_sq']; ring
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ n) volume 0 Real.pi :=
    (Real.continuous_sin.pow n).intervalIntegrable 0 Real.pi
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ (n + 2)) volume 0 Real.pi :=
    (Real.continuous_sin.pow (n + 2)).intervalIntegrable 0 Real.pi
  rw [hfun, intervalIntegral.integral_sub hint1 hint2, integral_sin_pow]
  simp only [Real.sin_zero, Real.sin_pi, zero_pow (Nat.succ_ne_zero n), zero_mul, sub_self,
    zero_div, zero_add]
  have hcast : ((n : ℝ) + 2) = (d : ℝ) + 1 := by
    dsimp only [n]; rw [Nat.cast_sub hd, Nat.cast_one]; ring
  rw [show (n : ℝ) + 1 = ((n : ℝ) + 2) - 1 by ring, hcast]
  field_simp [(by positivity : (d : ℝ) + 1 ≠ 0)]; ring

private def normalizeToSphere {d : ℕ} {v : AmbientSpace d} (hv : v ≠ 0) : UnitSphere d :=
  ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

private lemma smul_normalizeToSphere {d : ℕ} {v : AmbientSpace d} (hv : v ≠ 0) :
    v = ‖v‖ • (normalizeToSphere hv : AmbientSpace d) :=
  (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v).symm

/-- Second spherical moment of a linear observable on $\mathbb{S}^d$ ($d \ge 1$): for every
$v \in \mathbb{R}^{d+1}$,
$\int_{\mathbb{S}^d} \langle v, x\rangle^2\,\mathrm{d}S(x)
= \frac{|\mathbb{S}^d|}{d+1}\|v\|^2$. -/
theorem integral_inner_sq_sphereMeasure {d : ℕ} (hd : 1 ≤ d) (v : AmbientSpace d) :
    ∫ x : UnitSphere d, ⟪v, (x : AmbientSpace d)⟫ ^ 2 ∂sphereMeasure d =
      (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) * ‖v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · let x₀ := normalizeToSphere hv
    have hv_eq := smul_normalizeToSphere hv
    have hfun : (fun x : UnitSphere d ↦ ⟪v, (x : AmbientSpace d)⟫ ^ 2) = fun x : UnitSphere d ↦
        ‖v‖ ^ 2 * (fun t : ℝ ↦ t ^ 2) ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
      ext x; conv_lhs => rw [hv_eq]; rw [real_inner_smul_left]; ring
    rw [hfun, integral_const_mul,
      integral_zonal_sphereMeasure hd x₀ (continuous_pow 2).continuousOn,
      integral_cos_sq_mul_sin_pow hd, roundSphereVolume_eq_mul_integral_sin_pow hd]; ring

/-- Vector-valued second moment (center of mass of $\langle v, x\rangle$) on $\mathbb{S}^d$
($d \ge 1$):
$\int_{\mathbb{S}^d} \langle v, x\rangle x\,\mathrm{d}S(x) = \frac{|\mathbb{S}^d|}{d+1} v$. -/
theorem centerOfMass_inner_eq_smul {d : ℕ} (hd : 1 ≤ d) (v : AmbientSpace d) :
    centerOfMass d (fun x ↦ ⟪v, (x : AmbientSpace d)⟫) =
      (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) • v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [centerOfMass_def]
  · let x₀ := normalizeToSphere hv
    have hv_eq := smul_normalizeToSphere hv
    have hint : Integrable (fun x : UnitSphere d ↦ ⟪v, (x : AmbientSpace d)⟫) (sphereMeasure d) :=
      (continuous_const.inner continuous_subtype_val).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hzonal : ∀ x : UnitSphere d, ⟪v, (x : AmbientSpace d)⟫ =
        (fun t : ℝ ↦ ‖v‖ * t) ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := fun x ↦ by
      conv_lhs => rw [hv_eq]; rw [real_inner_smul_left]
    rw [centerOfMass_zonal_eq_smul x₀ hint hzonal]
    have hmul : (fun x : UnitSphere d ↦
        ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ * ⟪v, (x : AmbientSpace d)⟫) =
        fun x : UnitSphere d ↦ ‖v‖ * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ^ 2 := by
      ext x; rw [hzonal x]; ring
    rw [hmul, integral_const_mul, integral_inner_sq_sphereMeasure hd (x₀ : AmbientSpace d),
      norm_eq_of_mem_sphere x₀, one_pow, mul_one, mul_comm ‖v‖, ← smul_smul, ← hv_eq]

end Papers.arxiv_2509_23227
