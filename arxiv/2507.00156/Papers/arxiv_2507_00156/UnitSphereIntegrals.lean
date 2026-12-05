module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Siebor and Svetlana Tlupova,
   "Localized evaluation and fast summation in the extrapolated regularization method for
   integrals in Stokes flow", arXiv:2507.00156 (v1), https://arxiv.org/abs/2507.00156v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2507_00156.StokesRegularization
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.NumericalAnalysis.Approximation.SphericalQuadrature.Octahedral
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Weakly Singular Stokeslet and Stresslet Integrals on the Unit Sphere

This module establishes the integrability and exact surface-integral evaluations of the weakly
singular three-dimensional Stokeslet and stresslet kernels on the unit sphere $S^2$ at an
arbitrary boundary point $u \in S^2$ under standard Lean axioms. Using the signed-coordinate
law `(z₀ + 1) / 2 ∼ Uniform(0, 1)` on $S^2$ together with Householder reflections and signed
coordinate symmetries, we prove that the normal contraction of the Stokeslet integrates to zero
and the normal contraction of the stresslet integrates to $4 \pi \delta_{ij}$ under the canonical
spherical surface measure.

## Main declarations

* `Papers.arxiv_2507_00156.unitSphere_stokeslet_normal_sum`,
  `Papers.arxiv_2507_00156.unitSphere_stresslet_normal_sum`: pointwise normal contractions of
  `stokesletKernel` and `stressletKernel` on $S^2$.
* `Papers.arxiv_2507_00156.integrable_toSphere_iff_uniformSphereMeasure`,
  `Papers.arxiv_2507_00156.integral_toSphere_eq_four_pi_uniformSphereMeasure`: normalization
  bridges between `volume.toSphere` and `TauCeti.Probability.uniformSphereMeasure` on $S^2$.
* `Papers.arxiv_2507_00156.integrable_and_integral_inv_norm_unitSphere`,
  `Papers.arxiv_2507_00156.integrable_unitSphere_stokesletKernel`,
  `Papers.arxiv_2507_00156.integrable_unitSphere_stokeslet_normal`,
  `Papers.arxiv_2507_00156.integrable_unitSphere_stresslet_normal`: weakly singular $L^1(S^2)$
  integrability at every boundary point $u \in S^2$.
* `Papers.arxiv_2507_00156.integral_unitSphere_stokeslet_normal`,
  `Papers.arxiv_2507_00156.integral_unitSphere_stresslet_normal`: exact boundary Gauss-law
  evaluations on $S^2$ under `TauCeti.Probability.uniformSphereMeasure`.

## Source correspondence

* `\label{Stokeslet}`, `\label{Stokes_DL1}` —
  `unitSphere_stokeslet_normal_sum`, `unitSphere_stresslet_normal_sum`,
  `integrable_and_integral_inv_norm_unitSphere`, `integrable_unitSphere_stokesletKernel`,
  `integrable_unitSphere_stokeslet_normal`, `integrable_unitSphere_stresslet_normal`,
  `integral_unitSphere_stokeslet_normal`, `integral_unitSphere_stresslet_normal`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00156

open InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace

private abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Pointwise normal contractions on the unit sphere -/

private lemma unitSphere_sum_sub_mul (u z : Metric.sphere (0 : Vec3) 1) :
    ∑ j : Fin 3, (u.1 j - z.1 j) * z.1 j = -‖(u : Vec3) - (z : Vec3)‖ ^ 2 / 2 := by
  have hsq := @norm_sub_sq ℝ Vec3 _ _ _ (u : Vec3) (z : Vec3)
  rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere z] at hsq
  simp only [RCLike.re_to_real] at hsq
  have hznorm : ∑ j : Fin 3, z.1 j ^ 2 = 1 := by
    simpa [norm_eq_of_mem_sphere z] using (EuclideanSpace.real_norm_sq_eq (z : Vec3)).symm
  have hin : ∑ j : Fin 3, u.1 j * z.1 j = ⟪(u : Vec3), (z : Vec3)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  have hsplit : ∑ j : Fin 3, (u.1 j - z.1 j) * z.1 j =
      (∑ j : Fin 3, u.1 j * z.1 j) - ∑ j : Fin 3, z.1 j ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, hin, hznorm]
  linarith

/-- Pointwise contraction $\sum_j S_{ij}(u, z) z_j = \frac{3 z_i - u_i}{2 \|u - z\|}$ of the
Stokeslet kernel with the outward unit normal on $S^2$. -/
theorem unitSphere_stokeslet_normal_sum
    (u z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (i : Fin 3) :
    ∑ j : Fin 3, stokesletKernel (u : EuclideanSpace ℝ (Fin 3))
        (z : EuclideanSpace ℝ (Fin 3)) i j * z.1 j =
      (3 * z.1 i - u.1 i) /
        (2 * ‖(u : EuclideanSpace ℝ (Fin 3)) - (z : EuclideanSpace ℝ (Fin 3))‖) := by
  rcases eq_or_ne (u : Vec3) (z : Vec3) with huz | huz
  · simp [huz]
  · have hr : ‖(u : Vec3) - (z : Vec3)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr huz)
    simp only [stokesletKernel_def, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin 3, (if i = j then (1 : ℝ) else 0) / ‖(u : Vec3) - (z : Vec3)‖ * z.1 j =
        z.1 i / ‖(u : Vec3) - (z : Vec3)‖ := by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      simp [div_eq_mul_inv, mul_comm]
    have h2 : ∑ j : Fin 3,
        (u.1 i - z.1 i) * (u.1 j - z.1 j) / ‖(u : Vec3) - (z : Vec3)‖ ^ 3 * z.1 j =
        (u.1 i - z.1 i) * (∑ j : Fin 3, (u.1 j - z.1 j) * z.1 j) /
          ‖(u : Vec3) - (z : Vec3)‖ ^ 3 := by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, unitSphere_sum_sub_mul u z]
    field_simp
    ring

/-- Pointwise contraction $\sum_k T_{ijk}(u, z) z_k = \frac{3 (u_i - z_i)(u_j - z_j)}{\|u - z\|^3}$
of the stresslet kernel with the outward unit normal on $S^2$. -/
theorem unitSphere_stresslet_normal_sum
    (u z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (i j : Fin 3) :
    ∑ k : Fin 3, stressletKernel (u : EuclideanSpace ℝ (Fin 3))
        (z : EuclideanSpace ℝ (Fin 3)) i j k * z.1 k =
      3 * (u.1 i - z.1 i) * (u.1 j - z.1 j) /
        ‖(u : EuclideanSpace ℝ (Fin 3)) - (z : EuclideanSpace ℝ (Fin 3))‖ ^ 3 := by
  rcases eq_or_ne (u : Vec3) (z : Vec3) with huz | huz
  · simp [huz]
  · have hr : ‖(u : Vec3) - (z : Vec3)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr huz)
    simp only [stressletKernel_def]
    have h1 : ∑ k : Fin 3,
        -6 * (u.1 i - z.1 i) * (u.1 j - z.1 j) * (u.1 k - z.1 k) /
          ‖(u : Vec3) - (z : Vec3)‖ ^ 5 * z.1 k =
        -6 * (u.1 i - z.1 i) * (u.1 j - z.1 j) *
          (∑ k : Fin 3, (u.1 k - z.1 k) * z.1 k) / ‖(u : Vec3) - (z : Vec3)‖ ^ 5 := by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, unitSphere_sum_sub_mul u z]
    field_simp
    ring

/-! ### Section 2: Normalization and orthogonal symmetry of spherical surface integrals -/

private lemma toSphere_eq_smul_uniformSphereMeasure :
    (volume : Measure Vec3).toSphere =
      (volume : Measure Vec3).toSphere Set.univ •
        TauCeti.Probability.uniformSphereMeasure Vec3 := by
  have h0 : (volume : Measure Vec3).toSphere Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  have htop : (volume : Measure Vec3).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
  rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul, ENNReal.mul_inv_cancel h0 htop,
    one_smul]

/-- Integrability under `volume.toSphere` on $S^2$ is equivalent to integrability under
`TauCeti.Probability.uniformSphereMeasure`. -/
theorem integrable_toSphere_iff_uniformSphereMeasure
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} :
    Integrable g (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ↔
      Integrable g (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  have h0 : (volume : Measure Vec3).toSphere Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  have htop : (volume : Measure Vec3).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
  rw [toSphere_eq_smul_uniformSphereMeasure]
  exact integrable_smul_measure h0 htop

/-- Integration against `volume.toSphere` on $S^2$ equals $4 \pi$ times expectation against
`TauCeti.Probability.uniformSphereMeasure`. -/
theorem integral_toSphere_eq_four_pi_uniformSphereMeasure
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :
    ∫ z, g z ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      4 * Real.pi *
        ∫ z, g z ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  rw [toSphere_eq_smul_uniformSphereMeasure, integral_smul_measure, ← Measure.real_def,
    EuclideanGeometry.toSphere_volume_finThree_real_univ, smul_eq_mul]

private def sphereIsometryMap (L : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    Metric.sphere (0 : Vec3) 1 → Metric.sphere (0 : Vec3) 1 :=
  Subtype.map L fun _ hx ↦ by
    rw [mem_sphere_zero_iff_norm, L.norm_map]
    exact mem_sphere_zero_iff_norm.mp hx

@[simp]
private lemma coe_sphereIsometryMap (L : Vec3 ≃ₗᵢ[ℝ] Vec3) (z : Metric.sphere (0 : Vec3) 1) :
    (sphereIsometryMap L z : Vec3) = L (z : Vec3) := rfl

private lemma measurable_sphereIsometryMap (L : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    Measurable (sphereIsometryMap L) :=
  L.continuous.measurable.subtype_map _

private lemma map_sphereIsometryMap_uniformSphereMeasure (L : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    (TauCeti.Probability.uniformSphereMeasure Vec3).map (sphereIsometryMap L) =
      TauCeti.Probability.uniformSphereMeasure Vec3 :=
  L.map_uniformSphereMeasure

private lemma integral_uniformSphereMeasure_comp_isometry (L : Vec3 ≃ₗᵢ[ℝ] Vec3)
    {g : Metric.sphere (0 : Vec3) 1 → ℝ}
    (hg : AEStronglyMeasurable g (TauCeti.Probability.uniformSphereMeasure Vec3)) :
    ∫ z, g (sphereIsometryMap L z) ∂TauCeti.Probability.uniformSphereMeasure Vec3 =
      ∫ z, g z ∂TauCeti.Probability.uniformSphereMeasure Vec3 := by
  have hg' : AEStronglyMeasurable g
      ((TauCeti.Probability.uniformSphereMeasure Vec3).map (sphereIsometryMap L)) := by
    rwa [map_sphereIsometryMap_uniformSphereMeasure]
  rw [← integral_map (measurable_sphereIsometryMap L).aemeasurable hg',
    map_sphereIsometryMap_uniformSphereMeasure]

private lemma integral_uniformSphereMeasure_eq_zero_of_neg_isometry (L : Vec3 ≃ₗᵢ[ℝ] Vec3)
    {g : Metric.sphere (0 : Vec3) 1 → ℝ}
    (hg : AEStronglyMeasurable g (TauCeti.Probability.uniformSphereMeasure Vec3))
    (hneg : ∀ z : Metric.sphere (0 : Vec3) 1, g (sphereIsometryMap L z) = -g z) :
    ∫ z, g z ∂TauCeti.Probability.uniformSphereMeasure Vec3 = 0 := by
  have h := integral_uniformSphereMeasure_comp_isometry L hg
  simp_rw [hneg] at h
  rw [integral_neg] at h
  linarith

/-! ### Section 3: Polar Beta-coordinate reduction and weakly singular $L^1(S^2)$ bounds -/

private lemma integrable_and_integral_one_sub_rpow_uniformMeasure {p : ℝ} (hp : -1 < p) :
    Integrable (fun s : ℝ ↦ (1 - s) ^ p) (TauCeti.Probability.uniformMeasure 0 1) ∧
      ∫ s, (1 - s) ^ p ∂TauCeti.Probability.uniformMeasure 0 1 = 1 / (p + 1) := by
  have hii : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ p) volume 0 1 := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0) hp).comp_sub_left 1
  have hion : IntegrableOn (fun s : ℝ ↦ (1 - s) ^ p) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hii
  refine ⟨TauCeti.Probability.integrable_uniformMeasure hion, ?_⟩
  rw [TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul,
    intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ p) 1, sub_self, sub_zero,
    integral_rpow (Or.inl hp), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]

private def unitPole : Vec3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private lemma unitPole_apply (k : Fin 3) : unitPole k = if k = 0 then 1 else 0 := by
  simp [unitPole, PiLp.single_apply]

@[simp]
private lemma unitPole_zero : unitPole 0 = 1 := by
  simp [unitPole]

private lemma unitPole_of_ne_zero {k : Fin 3} (hk : k ≠ 0) : unitPole k = 0 := by
  simp [unitPole_apply, hk]

private lemma norm_unitPole : ‖unitPole‖ = 1 := by
  simp [unitPole]

private abbrev unitPoleSphere : Metric.sphere (0 : Vec3) 1 :=
  ⟨unitPole, by simp [unitPole]⟩

private def poleReflection (u : Metric.sphere (0 : Vec3) 1) : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  Submodule.reflection (ℝ ∙ (unitPole - (u : Vec3)))ᗮ

private lemma poleReflection_unitPole (u : Metric.sphere (0 : Vec3) 1) :
    poleReflection u unitPole = (u : Vec3) :=
  Submodule.reflection_sub (by rw [norm_unitPole, norm_eq_of_mem_sphere u])

private lemma norm_sub_poleReflection (u z : Metric.sphere (0 : Vec3) 1) :
    ‖(u : Vec3) - poleReflection u (z : Vec3)‖ = ‖unitPole - (z : Vec3)‖ := by
  rw [← poleReflection_unitPole u, ← map_sub, (poleReflection u).norm_map]

private lemma measurable_sphere_coord (i : Fin 3) :
    Measurable fun z : Metric.sphere (0 : Vec3) 1 ↦ z.1 i :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_subtype_val).measurable

private lemma measurable_sphere_norm_sub (v : Vec3) :
    Measurable fun z : Metric.sphere (0 : Vec3) 1 ↦ ‖v - (z : Vec3)‖ :=
  (continuous_const.sub continuous_subtype_val).norm.measurable

private def poleCoord (z : Metric.sphere (0 : Vec3) 1) : ℝ := (z.1 0 + 1) / 2

private lemma measurable_poleCoord : Measurable poleCoord :=
  ((measurable_sphere_coord 0).add measurable_const).div_const 2

private lemma map_poleCoord_uniformSphereMeasure :
    (TauCeti.Probability.uniformSphereMeasure Vec3).map poleCoord =
      TauCeti.Probability.uniformMeasure 0 1 := by
  have hcard : (((Fintype.card (Fin 3) : ℝ) - 1) / 2) = 1 := by norm_num
  change (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
      (fun u ↦ (u.val (0 : Fin 3) + 1) / 2) = TauCeti.Probability.uniformMeasure 0 1
  rw [TauCeti.Probability.map_add_one_div_two_eval_uniformSphereMeasure, hcard,
    TauCeti.Probability.betaMeasure_one_one]

private lemma integral_poleCoord_comp {G : ℝ → ℝ} (hG : Measurable G) :
    ∫ z : Metric.sphere (0 : Vec3) 1, G (poleCoord z)
      ∂TauCeti.Probability.uniformSphereMeasure Vec3 =
    ∫ s, G s ∂TauCeti.Probability.uniformMeasure 0 1 := by
  rw [← map_poleCoord_uniformSphereMeasure,
    integral_map measurable_poleCoord.aemeasurable hG.aestronglyMeasurable]

private lemma norm_unitPole_sub_sq (z : Metric.sphere (0 : Vec3) 1) :
    ‖unitPole - (z : Vec3)‖ ^ 2 = 4 * (1 - poleCoord z) := by
  have h := @norm_sub_sq ℝ Vec3 _ _ _ unitPole (z : Vec3)
  have hin : ⟪unitPole, (z : Vec3)⟫_ℝ = z.1 0 := by
    simp [unitPole, EuclideanSpace.inner_single_left]
  rw [norm_unitPole, norm_eq_of_mem_sphere z, hin] at h
  simp only [RCLike.re_to_real] at h
  dsimp [poleCoord]
  linarith

private lemma sub_poleCoord_nonneg (z : Metric.sphere (0 : Vec3) 1) :
    0 ≤ 1 - poleCoord z := by
  have h := sq_nonneg ‖unitPole - (z : Vec3)‖
  rw [norm_unitPole_sub_sq] at h
  linarith

private lemma norm_unitPole_sub_eq (z : Metric.sphere (0 : Vec3) 1) :
    ‖unitPole - (z : Vec3)‖ = 2 * Real.sqrt (1 - poleCoord z) := by
  have hfour : (4 : ℝ) = 2 ^ 2 := by norm_num
  calc ‖unitPole - (z : Vec3)‖
      = Real.sqrt (‖unitPole - (z : Vec3)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (4 * (1 - poleCoord z)) := by rw [norm_unitPole_sub_sq]
    _ = Real.sqrt 4 * Real.sqrt (1 - poleCoord z) := Real.sqrt_mul (by positivity) _
    _ = 2 * Real.sqrt (1 - poleCoord z) := by rw [hfour, Real.sqrt_sq two_pos.le]

private lemma integrable_and_integral_inv_norm_unitPole :
    Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦ ‖unitPole - (z : Vec3)‖⁻¹)
        (TauCeti.Probability.uniformSphereMeasure Vec3) ∧
      ∫ z : Metric.sphere (0 : Vec3) 1, ‖unitPole - (z : Vec3)‖⁻¹
        ∂TauCeti.Probability.uniformSphereMeasure Vec3 = 1 := by
  let G : ℝ → ℝ := fun s ↦ (1 / 2) * (1 - s) ^ (-1 / 2 : ℝ)
  have hG_meas : Measurable G :=
    measurable_const.mul ((measurable_const.sub measurable_id).pow_const _)
  obtain ⟨hI, hval⟩ := integrable_and_integral_one_sub_rpow_uniformMeasure
    (by norm_num : -1 < (-1 / 2 : ℝ))
  have hG_int : Integrable G (TauCeti.Probability.uniformMeasure 0 1) := hI.const_mul (1 / 2)
  have hcomp : (fun z : Metric.sphere (0 : Vec3) 1 ↦ ‖unitPole - (z : Vec3)‖⁻¹) =
      fun z ↦ G (poleCoord z) := funext fun z ↦ by
    dsimp [G]
    rw [norm_unitPole_sub_eq z, Real.sqrt_eq_rpow, mul_inv,
      ← Real.rpow_neg (sub_poleCoord_nonneg z)]
    norm_num
  have hint_sph : Integrable (G ∘ poleCoord) (TauCeti.Probability.uniformSphereMeasure Vec3) := by
    rw [← map_poleCoord_uniformSphereMeasure] at hG_int
    exact (integrable_map_measure hG_meas.aestronglyMeasurable
      measurable_poleCoord.aemeasurable).mp hG_int
  refine ⟨hcomp ▸ hint_sph, ?_⟩
  rw [hcomp, integral_poleCoord_comp hG_meas]
  dsimp [G]
  rw [integral_const_mul, hval]
  norm_num

/-- For every $u \in S^2$, the weakly singular Coulomb potential $z \mapsto \|u - z\|^{-1}$ is
integrable under `TauCeti.Probability.uniformSphereMeasure` with unit expectation. -/
theorem integrable_and_integral_inv_norm_unitSphere
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Integrable (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ‖(u : EuclideanSpace ℝ (Fin 3)) - (z : EuclideanSpace ℝ (Fin 3))‖⁻¹)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ∧
    ∫ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖(u : EuclideanSpace ℝ (Fin 3)) - (z : EuclideanSpace ℝ (Fin 3))‖⁻¹
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 := by
  let φ_u : Metric.sphere (0 : Vec3) 1 → ℝ := fun z ↦ ‖(u : Vec3) - (z : Vec3)‖⁻¹
  have hφ_meas : Measurable φ_u := (measurable_sphere_norm_sub (u : Vec3)).inv
  have hpt : ∀ z : Metric.sphere (0 : Vec3) 1,
      φ_u (sphereIsometryMap (poleReflection u) z) = ‖unitPole - (z : Vec3)‖⁻¹ := fun z ↦ by
    dsimp [φ_u]
    rw [norm_sub_poleReflection u z]
  have hcomp : φ_u ∘ sphereIsometryMap (poleReflection u) =
      fun z : Metric.sphere (0 : Vec3) 1 ↦ ‖unitPole - (z : Vec3)‖⁻¹ :=
    funext hpt
  obtain ⟨hint0, hval0⟩ := integrable_and_integral_inv_norm_unitPole
  have hint_u : Integrable φ_u (TauCeti.Probability.uniformSphereMeasure Vec3) := by
    rw [← map_sphereIsometryMap_uniformSphereMeasure (poleReflection u)]
    exact (integrable_map_measure hφ_meas.aestronglyMeasurable
      (measurable_sphereIsometryMap (poleReflection u)).aemeasurable).mpr (hcomp.symm ▸ hint0)
  refine ⟨hint_u, ?_⟩
  rw [← integral_uniformSphereMeasure_comp_isometry (poleReflection u) hφ_meas.aestronglyMeasurable]
  simp_rw [hpt]
  exact hval0

/-- Each component $z \mapsto S_{ij}(u, z)$ of the Stokeslet kernel on $S^2$ is integrable under
`TauCeti.Probability.uniformSphereMeasure`. -/
theorem integrable_unitSphere_stokesletKernel
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (i j : Fin 3) :
    Integrable (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        stokesletKernel (u : EuclideanSpace ℝ (Fin 3)) (z : EuclideanSpace ℝ (Fin 3)) i j)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  have hmeas : Measurable (fun z : Metric.sphere (0 : Vec3) 1 ↦
      stokesletKernel (u : Vec3) (z : Vec3) i j) := by
    simp only [stokesletKernel_def]
    exact (measurable_const.div (measurable_sphere_norm_sub (u : Vec3))).add
      (((measurable_const.sub (measurable_sphere_coord i)).mul
        (measurable_const.sub (measurable_sphere_coord j))).div
        ((measurable_sphere_norm_sub (u : Vec3)).pow_const 3))
  refine ((integrable_and_integral_inv_norm_unitSphere u).1.const_mul 2).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_stokesletKernel_le (u : Vec3) (z : Vec3) i j).trans_eq (div_eq_mul_inv _ _)

/-- The normal contraction $z \mapsto \frac{3 z_i - u_i}{2 \|u - z\|}$ of the Stokeslet kernel on
$S^2$ is integrable under `TauCeti.Probability.uniformSphereMeasure`. -/
theorem integrable_unitSphere_stokeslet_normal
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (i : Fin 3) :
    Integrable (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (3 * z.1 i - u.1 i) /
          (2 * ‖(u : EuclideanSpace ℝ (Fin 3)) - (z : EuclideanSpace ℝ (Fin 3))‖))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  have hmeas : Measurable (fun z : Metric.sphere (0 : Vec3) 1 ↦
      (3 * z.1 i - u.1 i) / (2 * ‖(u : Vec3) - (z : Vec3)‖)) :=
    ((measurable_const.mul (measurable_sphere_coord i)).sub measurable_const).div
      (measurable_const.mul (measurable_sphere_norm_sub (u : Vec3)))
  refine ((integrable_and_integral_inv_norm_unitSphere u).1.const_mul 2).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases eq_or_ne ‖(u : Vec3) - (z : Vec3)‖ 0 with hr | hr
  · simp [hr]
  · have hr_pos : 0 < ‖(u : Vec3) - (z : Vec3)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
    have hzi : |z.1 i| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_of_mem_sphere z] using PiLp.norm_apply_le (z : Vec3) i
    have hui : |u.1 i| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_of_mem_sphere u] using PiLp.norm_apply_le (u : Vec3) i
    have hnum : |3 * z.1 i - u.1 i| ≤ 4 := by
      have h3 : |3 * z.1 i| ≤ 3 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith
      exact (abs_sub _ _).trans (by linarith)
    rw [abs_div, abs_of_pos (mul_pos two_pos hr_pos)]
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp; ring)

/-- The normal contraction $z \mapsto \frac{3 (u_i - z_i)(u_j - z_j)}{\|u - z\|^3}$ of the
stresslet kernel on $S^2$ is integrable under `TauCeti.Probability.uniformSphereMeasure`. -/
theorem integrable_unitSphere_stresslet_normal
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (i j : Fin 3) :
    Integrable (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        3 * (u.1 i - z.1 i) * (u.1 j - z.1 j) /
          ‖(u : EuclideanSpace ℝ (Fin 3)) - (z : EuclideanSpace ℝ (Fin 3))‖ ^ 3)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  have hmeas : Measurable (fun z : Metric.sphere (0 : Vec3) 1 ↦
      3 * (u.1 i - z.1 i) * (u.1 j - z.1 j) / ‖(u : Vec3) - (z : Vec3)‖ ^ 3) :=
    (((measurable_const.mul (measurable_const.sub (measurable_sphere_coord i))).mul
      (measurable_const.sub (measurable_sphere_coord j))).div
      ((measurable_sphere_norm_sub (u : Vec3)).pow_const 3))
  refine ((integrable_and_integral_inv_norm_unitSphere u).1.const_mul 3).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases eq_or_ne ‖(u : Vec3) - (z : Vec3)‖ 0 with hr | hr
  · simp [hr]
  · have hr_pos : 0 < ‖(u : Vec3) - (z : Vec3)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
    have hci : |u.1 i - z.1 i| ≤ ‖(u : Vec3) - (z : Vec3)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((u : Vec3) - (z : Vec3)) i
    have hcj : |u.1 j - z.1 j| ≤ ‖(u : Vec3) - (z : Vec3)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((u : Vec3) - (z : Vec3)) j
    have hprod : |u.1 i - z.1 i| * |u.1 j - z.1 j| ≤
        ‖(u : Vec3) - (z : Vec3)‖ * ‖(u : Vec3) - (z : Vec3)‖ :=
      mul_le_mul hci hcj (abs_nonneg _) hr_pos.le
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (pow_pos hr_pos 3)]
    have hnum : 3 * |u.1 i - z.1 i| * |u.1 j - z.1 j| ≤
        3 * ‖(u : Vec3) - (z : Vec3)‖ ^ 2 := by nlinarith
    exact (div_le_div_of_nonneg_right hnum (pow_nonneg hr_pos.le 3)).trans_eq (by field_simp)

/-! ### Section 4: Exact Gauss-law evaluations on the unit sphere -/

private def flipCoord (m : Fin 3) : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toFun v := WithLp.toLp 2 fun k ↦ if k = m then -v k else v k
  invFun v := WithLp.toLp 2 fun k ↦ if k = m then -v k else v k
  map_add' v w := by ext k; dsimp; split_ifs <;> ring
  map_smul' c v := by ext k; dsimp; split_ifs <;> ring
  left_inv v := by ext k; dsimp; split_ifs <;> simp
  right_inv v := by ext k; dsimp; split_ifs <;> simp
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp
    split_ifs <;> simp

private lemma flipCoord_apply (m : Fin 3) (v : Vec3) (k : Fin 3) :
    flipCoord m v k = if k = m then -v k else v k := rfl

@[simp]
private lemma flipCoord_apply_self (m : Fin 3) (v : Vec3) :
    flipCoord m v m = -v m := by
  simp [flipCoord_apply]

private lemma flipCoord_apply_of_ne {m k : Fin 3} (hkm : k ≠ m) (v : Vec3) :
    flipCoord m v k = v k := by
  simp [flipCoord_apply, hkm]

private lemma flipCoord_unitPole {m : Fin 3} (hm : m ≠ 0) :
    flipCoord m unitPole = unitPole := by
  ext k
  simp only [flipCoord_apply, unitPole_apply]
  split_ifs with hkm hk0
  · exact (hm (hkm ▸ hk0)).elim
  · simp
  · rfl
  · rfl

private lemma norm_unitPole_sub_flipCoord {m : Fin 3} (hm : m ≠ 0) (v : Vec3) :
    ‖unitPole - flipCoord m v‖ = ‖unitPole - v‖ := by
  rw [← flipCoord_unitPole hm, ← map_sub, (flipCoord m).norm_map, flipCoord_unitPole hm]

private lemma integral_unitPole_stokeslet_normal (i : Fin 3) :
    ∫ z : Metric.sphere (0 : Vec3) 1,
      (3 * z.1 i - unitPole i) / (2 * ‖unitPole - (z : Vec3)‖)
      ∂TauCeti.Probability.uniformSphereMeasure Vec3 = 0 := by
  by_cases hi : i = 0
  · subst hi
    let G : ℝ → ℝ := fun s ↦ (1 / 2) * (1 - s) ^ (-1 / 2 : ℝ) - (3 / 2) * (1 - s) ^ (1 / 2 : ℝ)
    have hG_meas : Measurable G :=
      (measurable_const.mul ((measurable_const.sub measurable_id).pow_const _)).sub
        (measurable_const.mul ((measurable_const.sub measurable_id).pow_const _))
    obtain ⟨hI1, hval1⟩ := integrable_and_integral_one_sub_rpow_uniformMeasure
      (by norm_num : -1 < (-1 / 2 : ℝ))
    obtain ⟨hI2, hval2⟩ := integrable_and_integral_one_sub_rpow_uniformMeasure
      (by norm_num : -1 < (1 / 2 : ℝ))
    have hcomp : (fun z : Metric.sphere (0 : Vec3) 1 ↦
        (3 * z.1 0 - unitPole 0) / (2 * ‖unitPole - (z : Vec3)‖)) =
        fun z ↦ G (poleCoord z) := funext fun z ↦ by
      let t := 1 - poleCoord z
      have ht : 0 ≤ t := sub_poleCoord_nonneg z
      let r := Real.sqrt t
      have hr2 : r ^ 2 = t := Real.sq_sqrt ht
      have hz0 : z.1 0 = 1 - 2 * r ^ 2 := by dsimp [t, poleCoord] at hr2; linarith
      have hr_half : t ^ (1 / 2 : ℝ) = r := (Real.sqrt_eq_rpow t).symm
      have hr_neg : t ^ (-1 / 2 : ℝ) = r⁻¹ := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht, hr_half]
      change (3 * z.1 0 - unitPole 0) / (2 * ‖unitPole - (z : Vec3)‖) =
        (1 / 2) * t ^ (-1 / 2 : ℝ) - (3 / 2) * t ^ (1 / 2 : ℝ)
      rw [hz0, unitPole_zero, norm_unitPole_sub_eq z, hr_half, hr_neg]
      change (3 * (1 - 2 * r ^ 2) - 1) / (2 * (2 * r)) = (1 / 2) * r⁻¹ - (3 / 2) * r
      rcases eq_or_ne r 0 with hr0 | hr0
      · simp [hr0]
      · field_simp; ring
    rw [hcomp, integral_poleCoord_comp hG_meas]
    dsimp [G]
    rw [integral_sub (hI1.const_mul _) (hI2.const_mul _), integral_const_mul, integral_const_mul,
      hval1, hval2]
    norm_num
  · refine integral_uniformSphereMeasure_eq_zero_of_neg_isometry (flipCoord i)
      (integrable_unitSphere_stokeslet_normal unitPoleSphere i).aestronglyMeasurable fun z ↦ ?_
    dsimp only
    rw [coe_sphereIsometryMap, norm_unitPole_sub_flipCoord hi, flipCoord_apply_self,
      unitPole_of_ne_zero hi]
    ring

private lemma integral_unitPole_stresslet_normal (i j : Fin 3) :
    ∫ z : Metric.sphere (0 : Vec3) 1,
      3 * (unitPole i - z.1 i) * (unitPole j - z.1 j) / ‖unitPole - (z : Vec3)‖ ^ 3
      ∂TauCeti.Probability.uniformSphereMeasure Vec3 = if i = j then 1 else 0 := by
  let K : Fin 3 → Fin 3 → Metric.sphere (0 : Vec3) 1 → ℝ := fun a b z ↦
    3 * (unitPole a - z.1 a) * (unitPole b - z.1 b) / ‖unitPole - (z : Vec3)‖ ^ 3
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have h00 : ∫ z, K 0 0 z ∂TauCeti.Probability.uniformSphereMeasure Vec3 = 1 := by
      let G : ℝ → ℝ := fun s ↦ (3 / 2) * (1 - s) ^ (1 / 2 : ℝ)
      have hG_meas : Measurable G :=
        measurable_const.mul ((measurable_const.sub measurable_id).pow_const _)
      obtain ⟨_, hval⟩ := integrable_and_integral_one_sub_rpow_uniformMeasure
        (by norm_num : -1 < (1 / 2 : ℝ))
      have hcomp : K 0 0 = fun z ↦ G (poleCoord z) := funext fun z ↦ by
        let t := 1 - poleCoord z
        have ht : 0 ≤ t := sub_poleCoord_nonneg z
        let r := Real.sqrt t
        have hr2 : r ^ 2 = t := Real.sq_sqrt ht
        have hsub0 : unitPole 0 - z.1 0 = 2 * r ^ 2 := by
          rw [unitPole_zero]; dsimp [t, poleCoord] at hr2; linarith
        have hr_half : t ^ (1 / 2 : ℝ) = r := (Real.sqrt_eq_rpow t).symm
        change 3 * (unitPole 0 - z.1 0) * (unitPole 0 - z.1 0) / ‖unitPole - (z : Vec3)‖ ^ 3 =
          (3 / 2) * t ^ (1 / 2 : ℝ)
        rw [hsub0, norm_unitPole_sub_eq z, hr_half]
        change 3 * (2 * r ^ 2) * (2 * r ^ 2) / (2 * r) ^ 3 = (3 / 2) * r
        rcases eq_or_ne r 0 with hr0 | hr0
        · simp [hr0]
        · field_simp
      rw [hcomp, integral_poleCoord_comp hG_meas]
      dsimp [G]
      rw [integral_const_mul, hval]
      norm_num
    have h12_eq : ∫ z, K 1 1 z ∂TauCeti.Probability.uniformSphereMeasure Vec3 =
        ∫ z, K 2 2 z ∂TauCeti.Probability.uniformSphereMeasure Vec3 := by
      let S : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 3) 2)
      have hSp : S unitPole = unitPole := by
        ext k
        fin_cases k <;> simp [S, unitPole_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
          Equiv.piCongrLeft', Equiv.swap_apply_def]
      rw [← integral_uniformSphereMeasure_comp_isometry S
        (integrable_unitSphere_stresslet_normal unitPoleSphere 1 1).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp [K]
      have hn : ‖unitPole - S (z : Vec3)‖ = ‖unitPole - (z : Vec3)‖ := by
        rw [← hSp, ← map_sub, S.norm_map, hSp]
      have hc1 : (S (z : Vec3)) 1 = z.1 2 := by
        simp [S, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
      rw [hn, hc1, unitPole_of_ne_zero (by decide : (1 : Fin 3) ≠ 0),
        unitPole_of_ne_zero (by decide : (2 : Fin 3) ≠ 0)]
    have htrace : (∑ m : Fin 3, ∫ z, K m m z ∂TauCeti.Probability.uniformSphereMeasure Vec3) =
        3 := by
      rw [← integral_finsetSum Finset.univ fun m _ ↦
        integrable_unitSphere_stresslet_normal unitPoleSphere m m]
      have hsum : (fun z : Metric.sphere (0 : Vec3) 1 ↦ ∑ m : Fin 3, K m m z) =
          fun z : Metric.sphere (0 : Vec3) 1 ↦ 3 * ‖unitPole - (z : Vec3)‖⁻¹ := funext fun z ↦ by
        dsimp [K]
        rcases eq_or_ne ‖unitPole - (z : Vec3)‖ 0 with hr | hr
        · simp [hr]
        · have hsq : ∑ m : Fin 3, (unitPole m - z.1 m) * (unitPole m - z.1 m) =
              ‖unitPole - (z : Vec3)‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp [PiLp.sub_apply, sq]
          have hpull : ∑ m : Fin 3, 3 * (unitPole m - z.1 m) * (unitPole m - z.1 m) /
                ‖unitPole - (z : Vec3)‖ ^ 3 =
              3 * (∑ m : Fin 3, (unitPole m - z.1 m) * (unitPole m - z.1 m)) /
                ‖unitPole - (z : Vec3)‖ ^ 3 := by
            rw [Finset.mul_sum, Finset.sum_div]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
          rw [hpull, hsq]
          field_simp
      rw [hsum, integral_const_mul, integrable_and_integral_inv_norm_unitPole.2, mul_one]
    rw [Fin.sum_univ_three] at htrace
    have h11 : ∫ z, K 1 1 z ∂TauCeti.Probability.uniformSphereMeasure Vec3 = 1 := by linarith
    have h22 : ∫ z, K 2 2 z ∂TauCeti.Probability.uniformSphereMeasure Vec3 = 1 := by linarith
    fin_cases i
    · exact h00
    · exact h11
    · exact h22
  · simp only [hij, ↓reduceIte]
    let m : Fin 3 := if i = 0 then j else i
    have hm0 : m ≠ 0 := by
      dsimp [m]
      split_ifs with hi0
      · rintro rfl; exact hij hi0
      · exact hi0
    refine integral_uniformSphereMeasure_eq_zero_of_neg_isometry (flipCoord m)
      (integrable_unitSphere_stresslet_normal unitPoleSphere i j).aestronglyMeasurable fun z ↦ ?_
    rw [coe_sphereIsometryMap, norm_unitPole_sub_flipCoord hm0]
    by_cases hi0 : i = 0
    · have hm_eq : m = j := by simp [m, hi0]
      rw [hm_eq] at hm0 ⊢
      rw [flipCoord_apply_of_ne hij (z : Vec3), flipCoord_apply_self j (z : Vec3),
        unitPole_of_ne_zero hm0]
      ring
    · have hm_eq : m = i := by simp [m, hi0]
      rw [hm_eq, flipCoord_apply_self i (z : Vec3),
        flipCoord_apply_of_ne (Ne.symm hij) (z : Vec3), unitPole_of_ne_zero hi0]
      ring

private lemma linearIsometryEquiv_apply_eq_sum (R : Vec3 ≃ₗᵢ[ℝ] Vec3) (x : Vec3) (i : Fin 3) :
    (R x) i = ∑ m : Fin 3, (R.symm (EuclideanSpace.single i 1)) m * x m := by
  have h1 : (R x) i = ⟪EuclideanSpace.single i (1 : ℝ), R x⟫_ℝ := by
    simp [EuclideanSpace.inner_single_left]
  have h2 : ⟪EuclideanSpace.single i (1 : ℝ), R x⟫_ℝ =
      ⟪R.symm (EuclideanSpace.single i (1 : ℝ)), x⟫_ℝ := by
    symm
    rw [← R.inner_map_map, R.apply_symm_apply]
  rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [mul_comm]

/-- The normal contraction of the Stokeslet kernel integrates to zero on $S^2$ at every boundary
point $u \in S^2$. -/
theorem integral_unitSphere_stokeslet_normal
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (i : Fin 3) :
    ∫ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (3 * z.1 i - u.1 i) /
        (2 * ‖(u : EuclideanSpace ℝ (Fin 3)) - (z : EuclideanSpace ℝ (Fin 3))‖)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 0 := by
  let R := poleReflection u
  let a := R.symm (EuclideanSpace.single i 1)
  rw [← integral_uniformSphereMeasure_comp_isometry R
    (integrable_unitSphere_stokeslet_normal u i).aestronglyMeasurable]
  have hpt : (fun z : Metric.sphere (0 : Vec3) 1 ↦
        (3 * (sphereIsometryMap R z).1 i - u.1 i) /
          (2 * ‖(u : Vec3) - (sphereIsometryMap R z : Vec3)‖)) =
      fun z : Metric.sphere (0 : Vec3) 1 ↦
        ∑ m : Fin 3, a m * ((3 * z.1 m - unitPole m) / (2 * ‖unitPole - (z : Vec3)‖)) :=
    funext fun z ↦ by
      rw [coe_sphereIsometryMap, norm_sub_poleReflection u z]
      have hnum : 3 * (R (z : Vec3)) i - u.1 i =
          (R ((3 : ℝ) • (z : Vec3) - unitPole)) i := by
        rw [map_sub, map_smul, poleReflection_unitPole u]
        rfl
      rw [hnum, linearIsometryEquiv_apply_eq_sum R ((3 : ℝ) • (z : Vec3) - unitPole) i,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [a, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  rw [hpt, integral_finsetSum Finset.univ fun m _ ↦
    (integrable_unitSphere_stokeslet_normal unitPoleSphere m).const_mul _]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [integral_const_mul, integral_unitPole_stokeslet_normal m, mul_zero]

/-- The normal contraction of the stresslet kernel integrates to $\delta_{ij}$ under
`TauCeti.Probability.uniformSphereMeasure` on $S^2$ at every boundary point $u \in S^2$. -/
theorem integral_unitSphere_stresslet_normal
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (i j : Fin 3) :
    ∫ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      3 * (u.1 i - z.1 i) * (u.1 j - z.1 j) /
        ‖(u : EuclideanSpace ℝ (Fin 3)) - (z : EuclideanSpace ℝ (Fin 3))‖ ^ 3
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
    if i = j then 1 else 0 := by
  let R := poleReflection u
  let a₁ := R.symm (EuclideanSpace.single i 1)
  let a₂ := R.symm (EuclideanSpace.single j 1)
  rw [← integral_uniformSphereMeasure_comp_isometry R
    (integrable_unitSphere_stresslet_normal u i j).aestronglyMeasurable]
  have hpt : (fun z : Metric.sphere (0 : Vec3) 1 ↦
        3 * (u.1 i - (sphereIsometryMap R z).1 i) * (u.1 j - (sphereIsometryMap R z).1 j) /
          ‖(u : Vec3) - (sphereIsometryMap R z : Vec3)‖ ^ 3) =
      fun z : Metric.sphere (0 : Vec3) 1 ↦
        ∑ m : Fin 3, ∑ n : Fin 3, (a₁ m * a₂ n) *
          (3 * (unitPole m - z.1 m) * (unitPole n - z.1 n) / ‖unitPole - (z : Vec3)‖ ^ 3) :=
    funext fun z ↦ by
      rw [coe_sphereIsometryMap, norm_sub_poleReflection u z]
      have hci : u.1 i - (R (z : Vec3)) i = (R (unitPole - (z : Vec3))) i := by
        rw [map_sub, poleReflection_unitPole u]
        rfl
      have hcj : u.1 j - (R (z : Vec3)) j = (R (unitPole - (z : Vec3))) j := by
        rw [map_sub, poleReflection_unitPole u]
        rfl
      rw [hci, hcj, linearIsometryEquiv_apply_eq_sum R (unitPole - (z : Vec3)) i,
        linearIsometryEquiv_apply_eq_sum R (unitPole - (z : Vec3)) j]
      simp only [a₁, a₂, PiLp.sub_apply]
      calc 3 * (∑ m : Fin 3, a₁ m * (unitPole m - z.1 m)) *
              (∑ n : Fin 3, a₂ n * (unitPole n - z.1 n)) / ‖unitPole - (z : Vec3)‖ ^ 3
          = (∑ m : Fin 3, 3 * a₁ m * (unitPole m - z.1 m)) *
              (∑ n : Fin 3, a₂ n * (unitPole n - z.1 n)) / ‖unitPole - (z : Vec3)‖ ^ 3 := by
            congr 2
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
        _ = ∑ m : Fin 3, ∑ n : Fin 3, (a₁ m * a₂ n) *
              (3 * (unitPole m - z.1 m) * (unitPole n - z.1 n) /
                ‖unitPole - (z : Vec3)‖ ^ 3) := by
            rw [Finset.sum_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_div]
            exact Finset.sum_congr rfl fun n _ ↦ by ring
  have horth : ∑ m : Fin 3, a₁ m * a₂ m = if i = j then 1 else 0 := by
    have hin : ∑ m : Fin 3, a₁ m * a₂ m = ⟪a₁, a₂⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [mul_comm]
    rw [hin]
    dsimp [a₁, a₂]
    rw [R.symm.inner_map_map]
    simp [EuclideanSpace.inner_single_left, PiLp.single_apply]
  rw [hpt, integral_finsetSum Finset.univ fun m _ ↦
    integrable_finsetSum _ fun n _ ↦
      (integrable_unitSphere_stresslet_normal unitPoleSphere m n).const_mul _]
  have hinner (m : Fin 3) : (∫ z : Metric.sphere (0 : Vec3) 1,
        (∑ n : Fin 3, (a₁ m * a₂ n) *
          (3 * (unitPole m - z.1 m) * (unitPole n - z.1 n) / ‖unitPole - (z : Vec3)‖ ^ 3))
        ∂TauCeti.Probability.uniformSphereMeasure Vec3) = a₁ m * a₂ m := by
    rw [integral_finsetSum Finset.univ fun n _ ↦
      (integrable_unitSphere_stresslet_normal unitPoleSphere m n).const_mul _]
    rw [Finset.sum_eq_single m]
    · rw [integral_const_mul, integral_unitPole_stresslet_normal m m]
      simp
    · intro n _ hnm
      rw [integral_const_mul, integral_unitPole_stresslet_normal m n]
      simp [Ne.symm hnm]
    · intro hm
      exact (hm (Finset.mem_univ m)).elim
  simp_rw [hinner]
  exact horth

end Papers.arxiv_2507_00156

end
