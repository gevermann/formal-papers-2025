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

import PaperLib.Analysis.StokesOseenExterior.TranslatingSphere.Uniqueness
import PaperLib.NumericalAnalysis.Approximation.SphericalQuadrature.Octahedral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Papers.arxiv_2507_00156.UnitSphereIntegrals

/-!
# Sphere Gauss-Law Identities and Unconditional Singularity Subtraction Equivalence

This module proves the unconditional Gauss-law identities on three-dimensional spheres across the
interior, boundary, and exterior, and deduces that singularity subtraction leaves the Stokes
single- and double-layer integrals unchanged at every target point $y \in \mathbb{R}^3$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_00156.sphereSurfaceMeasure`,
  `Papers.arxiv_2507_00156.sphereOutwardNormal`,
  `Papers.arxiv_2507_00156.sphereSurfaceMeasure_real_univ`: canonical $S^2$ surface area
  measure and outward unit normal on `Metric.sphere x_c a`.
* `Papers.arxiv_2507_00156.stokesSingleLayer_sphere_normal_eq_zero`,
  `Papers.arxiv_2507_00156.stokesDoubleLayer_sphere_const_eq_chi`: unconditional Gauss-law sphere
  identities across $\mathbb{R}^3$ via `TauCeti.PDE.setIntegral_annulus_pointwiseDiv_three`,
  $R \to \infty$ asymptotics, and weakly singular spherical Beta-coordinate integration.
* `Papers.arxiv_2507_00156.stokesSingleLayerSubtracted_sphere_eq`,
  `Papers.arxiv_2507_00156.stokesDoubleLayerSubtracted_sphere_eq`: exact equivalence between
  unsubtracted and singularity-subtracted layer integrals on three-dimensional spheres for all
  $y \in \mathbb{R}^3$.

## Source correspondence

* `\label{Stokes_SL1}`, `\label{Stokes_DL1}` — `sphereSurfaceMeasure`, `sphereOutwardNormal`,
  `stokesSingleLayer_sphere_normal_eq_zero`, `stokesDoubleLayer_sphere_const_eq_chi`,
  `stokesSingleLayerSubtracted_sphere_eq`, `stokesDoubleLayerSubtracted_sphere_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00156

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

private abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Canonical surface area measure $a^2 \, (\iota_{x_c, a})_* \sigma_{S^2}$ on
`Metric.sphere x_c a`. -/
def sphereSurfaceMeasure (x_c : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 3)) :=
  ENNReal.ofReal (a ^ 2) •
    ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        x_c + a • (z : EuclideanSpace ℝ (Fin 3))))

theorem sphereSurfaceMeasure_def (x_c : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    sphereSurfaceMeasure x_c a =
      ENNReal.ofReal (a ^ 2) •
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map
          (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            x_c + a • (z : EuclideanSpace ℝ (Fin 3)))) := by
  rw [sphereSurfaceMeasure]

/-- Outward radial unit normal field $n(x) = a^{-1} (x - x_c)$ of `Metric.sphere x_c a`. -/
def sphereOutwardNormal (x_c : EuclideanSpace ℝ (Fin 3)) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  a⁻¹ • (x - x_c)

theorem sphereOutwardNormal_def (x_c : EuclideanSpace ℝ (Fin 3)) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sphereOutwardNormal x_c a x = a⁻¹ • (x - x_c) := by
  rw [sphereOutwardNormal]

@[simp, grind =]
theorem sphereOutwardNormal_apply (x_c : EuclideanSpace ℝ (Fin 3)) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    sphereOutwardNormal x_c a x i = a⁻¹ * (x i - x_c i) := by
  rw [sphereOutwardNormal_def]; rfl

/-- The outward radial normal field has unit Euclidean norm on `Metric.sphere x_c a`. -/
theorem norm_sphereOutwardNormal {x_c x : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (ha : 0 < a)
    (hx : x ∈ Metric.sphere x_c a) : ‖sphereOutwardNormal x_c a x‖ = 1 := by
  rw [mem_sphere, dist_eq_norm] at hx
  rw [sphereOutwardNormal_def, norm_smul, hx, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
    inv_mul_cancel₀ ha.ne']

private abbrev sphereParam (x_c : Vec3) (a : ℝ) (z : Metric.sphere (0 : Vec3) 1) : Vec3 :=
  x_c + a • (z : Vec3)

private lemma continuous_sphereParam (x_c : Vec3) (a : ℝ) :
    Continuous (sphereParam x_c a) :=
  continuous_const.add ((continuous_const (y := a)).smul continuous_subtype_val)

private lemma sphereParam_mem_sphere (x_c : Vec3) {a : ℝ} (ha : 0 ≤ a)
    (z : Metric.sphere (0 : Vec3) 1) :
    sphereParam x_c a z ∈ Metric.sphere x_c a := by
  rw [mem_sphere, dist_eq_norm]
  simp [sphereParam, norm_smul, norm_eq_of_mem_sphere z, Real.norm_of_nonneg ha]

private lemma integral_sphereSurfaceMeasure_of_integrable {x_c y : Vec3} {a : ℝ} (ha : 0 ≤ a)
    {g : Vec3 → ℝ} (hg : ContinuousOn g (Metric.sphere x_c a \ {y}))
    (hint : Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦ g (x_c + a • (z : Vec3)))
      (volume : Measure Vec3).toSphere) :
    Integrable g (sphereSurfaceMeasure x_c a) ∧
      ∫ x, g x ∂(sphereSurfaceMeasure x_c a) =
        a ^ 2 * ∫ (z : Metric.sphere (0 : Vec3) 1),
          g (x_c + a • (z : Vec3)) ∂(volume : Measure Vec3).toSphere := by
  classical
  let μ₀ := (volume : Measure Vec3).toSphere
  let φ := sphereParam x_c a
  have hφ_cont : Continuous φ := continuous_sphereParam x_c a
  have hφ_mem : ∀ z : Metric.sphere (0 : Vec3) 1, φ z ∈ Metric.sphere x_c a :=
    sphereParam_mem_sphere x_c ha
  let S' : Set Vec3 := Metric.sphere x_c a \ {y}
  have hS'_meas : MeasurableSet S' :=
    isClosed_sphere.measurableSet.diff (measurableSet_singleton y)
  let h₁ : Vec3 → ℝ := S'.piecewise g (fun _ ↦ 0)
  have hh₁_meas : Measurable h₁ := hg.measurable_piecewise continuousOn_const hS'_meas
  let g₀ : Vec3 → ℝ := ({y} : Set Vec3).piecewise (fun _ ↦ g y) h₁
  have hg₀_meas : Measurable g₀ :=
    Measurable.piecewise (measurableSet_singleton y) measurable_const hh₁_meas
  have hg₀_eq : ∀ x ∈ Metric.sphere x_c a, g₀ x = g x := fun x hx ↦ by
    dsimp only [g₀, h₁]
    by_cases hxy : x = y
    · subst hxy; exact Set.piecewise_eq_of_mem _ _ _ (mem_singleton x)
    · rw [Set.piecewise_eq_of_notMem _ _ _ (mem_singleton_iff.not.mpr hxy)]
      exact Set.piecewise_eq_of_mem _ _ _ ⟨hx, hxy⟩
  have hpre : φ ⁻¹' (Metric.sphere x_c a)ᶜ = ∅ :=
    eq_empty_of_forall_notMem fun z hz ↦ hz (hφ_mem z)
  have hnull : (μ₀.map φ) (Metric.sphere x_c a)ᶜ = 0 := by
    rw [Measure.map_apply hφ_cont.measurable isClosed_sphere.measurableSet.compl, hpre,
      measure_empty]
  have hae_map : g =ᵐ[μ₀.map φ] g₀ := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    exact (hg₀_eq x (by simpa using hx)).symm
  have hae_smul : g =ᵐ[sphereSurfaceMeasure x_c a] g₀ :=
    Measure.ae_smul_measure hae_map (ENNReal.ofReal (a ^ 2))
  have hcomp_eq : g₀ ∘ φ = fun z ↦ g (φ z) := funext fun z ↦ hg₀_eq (φ z) (hφ_mem z)
  have hint_map : Integrable g₀ (μ₀.map φ) :=
    (integrable_map_measure hg₀_meas.aestronglyMeasurable hφ_cont.measurable.aemeasurable).mpr
      (hcomp_eq.symm ▸ hint)
  refine ⟨(hint_map.smul_measure ENNReal.ofReal_ne_top).congr hae_smul.symm, ?_⟩
  rw [integral_congr_ae hae_smul, sphereSurfaceMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg a), smul_eq_mul,
    integral_map hφ_cont.measurable.aemeasurable hg₀_meas.aestronglyMeasurable]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun z ↦ hg₀_eq (φ z) (hφ_mem z))

private lemma integral_sphereSurfaceMeasure_of_continuousOn {x_c : Vec3} {a : ℝ} (ha : 0 ≤ a)
    {g : Vec3 → ℝ} (hg : ContinuousOn g (Metric.sphere x_c a)) :
    Integrable g (sphereSurfaceMeasure x_c a) ∧
      ∫ x, g x ∂(sphereSurfaceMeasure x_c a) =
        a ^ 2 * ∫ (z : Metric.sphere (0 : Vec3) 1),
          g (x_c + a • (z : Vec3)) ∂(volume : Measure Vec3).toSphere :=
  integral_sphereSurfaceMeasure_of_integrable (y := x_c) ha (hg.mono sdiff_subset)
    ((hg.comp_continuous (continuous_sphereParam x_c a)
      (sphereParam_mem_sphere x_c ha)).integrable_of_hasCompactSupport (.of_compactSpace _))

/-- Total surface area $4 \pi a^2$ of `Metric.sphere x_c a` under `sphereSurfaceMeasure`. -/
@[simp]
theorem sphereSurfaceMeasure_real_univ (x_c : EuclideanSpace ℝ (Fin 3)) {a : ℝ} (ha : 0 ≤ a) :
    (sphereSurfaceMeasure x_c a).real Set.univ = 4 * Real.pi * a ^ 2 := by
  have h := (integral_sphereSurfaceMeasure_of_continuousOn ha
    (continuousOn_const (s := Metric.sphere x_c a) (c := (1 : ℝ)))).2
  simp only [integral_const, smul_eq_mul, mul_one,
    EuclideanGeometry.toSphere_volume_finThree_real_univ] at h
  linarith

private lemma sphere_flux_eq_zero_of_div_zero_ball {a R₁ : ℝ} (ha : 0 < a) (haR : a < R₁)
    {W : Vec3 → Vec3} (hW : ContDiffOn ℝ 1 W (Metric.ball 0 R₁))
    (hdiv : ∀ x ∈ Metric.ball (0 : Vec3) R₁, TauCeti.PDE.pointwiseDiv W x = 0) :
    ∫ (z : Metric.sphere (0 : Vec3) 1),
        ⟪W (a • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere = 0 := by
  let R₀ : ℝ := (a + R₁) / 2
  let ε : ℝ := (R₀ - a) / 2
  have haR₀ : a < R₀ := by dsimp [R₀]; linarith
  have hR₀R₁ : R₀ < R₁ := by dsimp [R₀]; linarith
  have hε : 0 < ε := by dsimp [ε]; linarith
  let χ : Vec3 → ℝ := fun x ↦ Real.smoothTransition ((R₀ - ‖x‖) / ε)
  have hχ_one : ∀ x : Vec3, ‖x‖ < (a + R₀) / 2 → χ x = 1 := fun x hx ↦
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).mpr (by dsimp [ε]; linarith))
  have hχ_zero : ∀ x : Vec3, R₀ < ‖x‖ → χ x = 0 := fun x hx ↦
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  let Z : Vec3 → Vec3 := fun x ↦ χ x • W x
  have hZ_cd : ContDiff ℝ 1 Z := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hx1 : ‖x‖ < (a + R₀) / 2
    · have hmem : Metric.ball (0 : Vec3) ((a + R₀) / 2) ∈ 𝓝 x :=
        isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx1)
      have hW_at : ContDiffAt ℝ 1 W x := hW.contDiffAt
        (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))
      refine hW_at.congr_of_eventuallyEq ?_
      filter_upwards [hmem] with y hy
      rw [mem_ball_zero_iff] at hy; dsimp only [Z]; rw [hχ_one y hy, one_smul]
    · by_cases hx2 : R₀ < ‖x‖
      · have hmem : {y : Vec3 | R₀ < ‖y‖} ∈ 𝓝 x :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds hx2
        refine (contDiffAt_const (c := (0 : Vec3))).congr_of_eventuallyEq ?_
        filter_upwards [hmem] with y hy
        dsimp only [Z]; rw [hχ_zero y hy, zero_smul]
      · have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
        have hχ_at : ContDiffAt ℝ 1 χ x :=
          (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).contDiffAt.comp x
            (((contDiffAt_const (c := R₀)).sub (contDiffAt_norm ℝ hx0)).div_const ε)
        have hW_at : ContDiffAt ℝ 1 W x := hW.contDiffAt
          (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))
        exact hχ_at.smul hW_at
  have hZ_eq_W : ∀ x : Vec3, ‖x‖ ≤ a → Z x = W x ∧ TauCeti.PDE.pointwiseDiv Z x = 0 := by
    intro x hxa
    have hlt : ‖x‖ < (a + R₀) / 2 := by linarith
    have hmem : Metric.ball (0 : Vec3) ((a + R₀) / 2) ∈ 𝓝 x :=
      isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)
    have hev : Z =ᶠ[𝓝 x] W := by
      filter_upwards [hmem] with y hy
      rw [mem_ball_zero_iff] at hy; dsimp only [Z]; rw [hχ_one y hy, one_smul]
    refine ⟨by dsimp only [Z]; rw [hχ_one x hlt, one_smul], ?_⟩
    rw [TauCeti.PDE.pointwiseDiv_apply, hev.fderiv_eq, ← TauCeti.PDE.pointwiseDiv_apply]
    exact hdiv x (by rw [mem_ball_zero_iff]; linarith)
  let F : ℝ → ℝ := fun r ↦
    r ^ 2 * ∫ (z : Metric.sphere (0 : Vec3) 1),
      ⟪Z (r • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere
  have hF_const : ∀ r ∈ Ioo (0 : ℝ) a, F r = F a := fun r hr ↦ by
    have hann := TauCeti.PDE.setIntegral_annulus_pointwiseDiv_three
      (a := r / 2) (r₁ := r) (R := a) (half_pos hr.1) (half_lt_self hr.1) hr.2.le
      hZ_cd.contDiffOn
    have hzero : (∫ x in {x : Vec3 | r ≤ ‖x‖ ∧ ‖x‖ ≤ a}, TauCeti.PDE.pointwiseDiv Z x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ (hZ_eq_W x hx.2).2
    rw [hzero] at hann; dsimp only [F]; linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec3) a).exists_bound_of_continuousOn
    hZ_cd.continuous.continuousOn
  have hF_tendsto : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hbd : Tendsto (fun r : ℝ ↦ r ^ 2 * (4 * Real.pi * M)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((continuous_pow 2).tendsto 0).mono_left nhdsWithin_le_nhds).mul_const
        (4 * Real.pi * M)
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [Ioo_mem_nhdsGT ha] with r hr
    have hpt : ∀ z : Metric.sphere (0 : Vec3) 1,
        ‖⟪Z (r • (z : Vec3)), (z : Vec3)⟫_ℝ‖ ≤ M := fun z ↦ by
      have hmem : r • (z : Vec3) ∈ Metric.closedBall (0 : Vec3) a := by
        rw [mem_closedBall, dist_zero_right, norm_smul, norm_eq_of_mem_sphere z, mul_one,
          Real.norm_of_nonneg hr.1.le]
        exact hr.2.le
      exact (abs_real_inner_le_norm _ _).trans
        (by rw [norm_eq_of_mem_sphere z, mul_one]; exact hM _ hmem)
    have hint := (norm_integral_le_of_norm_le_const (ae_of_all _ hpt)).trans_eq
      (by rw [EuclideanGeometry.toSphere_volume_finThree_real_univ, mul_comm M])
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hr.1), ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hint (sq_nonneg r)
  have hFa_zero : F a = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT ha) fun r hr ↦
      (hF_const r hr).symm)) hF_tendsto
  have hFa_eq : F a = a ^ 2 * ∫ (z : Metric.sphere (0 : Vec3) 1),
      ⟪W (a • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere := by
    dsimp only [F]; congr 1
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hnorm : ‖a • (z : Vec3)‖ ≤ a := by
      rw [norm_smul, norm_eq_of_mem_sphere z, mul_one, Real.norm_of_nonneg ha.le]
    dsimp only; rw [(hZ_eq_W _ hnorm).1]
  rw [hFa_eq, mul_eq_zero, sq_eq_zero_iff] at hFa_zero
  exact hFa_zero.resolve_left ha.ne'

private lemma sphere_flux_eq_of_div_zero_exterior {a : ℝ} (ha : 0 < a) {y₀ : Vec3}
    (hy₀ : ‖y₀‖ < a) {W : Vec3 → Vec3} (hW : ContDiffOn ℝ 1 W ({y₀}ᶜ))
    (hdiv : ∀ x : Vec3, x ≠ y₀ → TauCeti.PDE.pointwiseDiv W x = 0) {L : ℝ}
    (htend : Tendsto (fun R : ℝ ↦ R ^ 2 * ∫ (z : Metric.sphere (0 : Vec3) 1),
      ⟪W (R • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere) atTop (𝓝 L)) :
    a ^ 2 * (∫ (z : Metric.sphere (0 : Vec3) 1),
      ⟪W (a • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere) = L := by
  let r₀ : ℝ := max (a / 2) ((‖y₀‖ + a) / 2)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (half_pos ha) (le_max_left _ _)
  have hr₀_lt_a : r₀ < a := max_lt (half_lt_self ha) (by linarith)
  have hsub : {x : Vec3 | r₀ < ‖x‖} ⊆ {y₀}ᶜ := fun x hx ↦
    mem_compl_singleton_iff.mpr fun hxy ↦ by
      rw [hxy] at hx; have : (‖y₀‖ + a) / 2 ≤ r₀ := le_max_right _ _
      linarith [mem_ofPred_eq.mp hx]
  have hconst : ∀ R : ℝ, a ≤ R →
      R ^ 2 * (∫ (z : Metric.sphere (0 : Vec3) 1),
        ⟪W (R • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere) =
      a ^ 2 * (∫ (z : Metric.sphere (0 : Vec3) 1),
        ⟪W (a • (z : Vec3)), (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere) := fun R haR ↦ by
    have hann := TauCeti.PDE.setIntegral_annulus_pointwiseDiv_three hr₀_pos hr₀_lt_a haR
      (hW.mono hsub)
    have hzero : (∫ x in {x : Vec3 | a ≤ ‖x‖ ∧ ‖x‖ ≤ R}, TauCeti.PDE.pointwiseDiv W x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
        hdiv x (mem_compl_singleton_iff.mp (hsub (hr₀_lt_a.trans_le hx.1)))
    rw [hzero] at hann; linarith
  exact (tendsto_nhds_unique
    (htend.congr' (Filter.Eventually.mono (eventually_ge_atTop a) fun R hR ↦ hconst R hR))
    tendsto_const_nhds).symm

private lemma integral_sphere_coord_eq_zero (i : Fin 3) :
    ∫ (z : Metric.sphere (0 : Vec3) 1), z.1 i ∂(volume : Measure Vec3).toSphere = 0 := by
  have h := EuclideanGeometry.integral_monomial_toSphere_eq_zero_of_odd (n := 3)
    (fun j ↦ if j = i then 1 else 0) ⟨i, by simp⟩
  refine Eq.trans ?_ h
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [hji])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp

private lemma integral_sphere_coord_mul_eq (i j : Fin 3) :
    ∫ (z : Metric.sphere (0 : Vec3) 1), z.1 i * z.1 j ∂(volume : Measure Vec3).toSphere =
      if i = j then 4 * Real.pi / 3 else 0 := by
  split_ifs with hij
  · subst hij; simpa [sq] using EuclideanGeometry.integral_coord_sq_toSphere_finThree i
  · have h := EuclideanGeometry.integral_monomial_toSphere_eq_zero_of_odd (n := 3)
      (fun k ↦ if k = i then 1 else if k = j then 1 else 0) ⟨i, by simp⟩
    refine Eq.trans ?_ h
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hprod : ∏ k : Fin 3, z.1 k ^ (if k = i then 1 else if k = j then 1 else 0) =
        z.1 i * z.1 j := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      have hrest : ∀ k ∈ (Finset.univ.erase i).erase j,
          z.1 k ^ (if k = i then 1 else if k = j then 1 else 0) = 1 := fun k hk ↦ by
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hki, hkj]
      rw [Finset.prod_eq_one hrest]
      simp [Ne.symm hij]
    exact hprod.symm

private lemma integral_sphere_coord_mul_inner (v : Vec3) (i : Fin 3) :
    ∫ (z : Metric.sphere (0 : Vec3) 1),
        z.1 i * ⟪v, (z : Vec3)⟫_ℝ ∂(volume : Measure Vec3).toSphere =
      (4 * Real.pi / 3) * v i := by
  have heq : (fun z : Metric.sphere (0 : Vec3) 1 ↦ z.1 i * ⟪v, (z : Vec3)⟫_ℝ) =
      fun z ↦ ∑ j : Fin 3, v j * (z.1 i * z.1 j) := funext fun z ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp; ring
  rw [heq, integral_finsetSum _ fun j _ ↦ (continuous_const.mul
    (((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).mul
      ((PiLp.continuous_apply 2 _ j).comp
        continuous_subtype_val))).integrable_of_hasCompactSupport (.of_compactSpace _)]
  simp_rw [integral_const_mul, integral_sphere_coord_mul_eq]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp; ring

private lemma sphere_far_geom {y₀ : Vec3} {R : ℝ} (hR : 2 * (‖y₀‖ + 1) < R)
    (z : Metric.sphere (0 : Vec3) 1) :
    0 < R ∧
    ‖(z : Vec3)‖ = 1 ∧
    R • (z : Vec3) ∈ ({y₀}ᶜ : Set Vec3) ∧
    |‖y₀ - R • (z : Vec3)‖ - R| ≤ ‖y₀‖ ∧
    R / 2 ≤ ‖y₀ - R • (z : Vec3)‖ ∧
    ‖y₀ - R • (z : Vec3)‖ ≤ 2 * R ∧
    0 < ‖y₀ - R • (z : Vec3)‖ ∧
    (∑ j : Fin 3, z.1 j ^ 2) = 1 ∧
    (∑ j : Fin 3, z.1 j * y₀ j) = ⟪y₀, (z : Vec3)⟫_ℝ := by
  have hR_pos : 0 < R := by linarith [norm_nonneg y₀]
  have hz1 : ‖(z : Vec3)‖ = 1 := norm_eq_of_mem_sphere z
  have hRz : ‖R • (z : Vec3)‖ = R := by
    rw [norm_smul, hz1, mul_one, Real.norm_of_nonneg hR_pos.le]
  have hmem : R • (z : Vec3) ∈ ({y₀}ᶜ : Set Vec3) := fun h ↦ by
    rw [h] at hRz; linarith [norm_nonneg y₀]
  have hdiff : |‖y₀ - R • (z : Vec3)‖ - R| ≤ ‖y₀‖ := by
    have h := abs_norm_sub_norm_le (y₀ - R • (z : Vec3)) (-(R • (z : Vec3)))
    simpa [norm_neg, hRz] using h
  have hlo : R / 2 ≤ ‖y₀ - R • (z : Vec3)‖ := by linarith [(abs_le.mp hdiff).1]
  have hhi : ‖y₀ - R • (z : Vec3)‖ ≤ 2 * R := by linarith [(abs_le.mp hdiff).2, norm_nonneg y₀]
  have hzn : ∑ j : Fin 3, z.1 j ^ 2 = 1 := by
    simpa [hz1] using (EuclideanSpace.real_norm_sq_eq (z : Vec3)).symm
  have hs : ∑ j : Fin 3, z.1 j * y₀ j = ⟪y₀, (z : Vec3)⟫_ℝ := by
    rw [real_inner_comm (z : Vec3) y₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [mul_comm]
  exact ⟨hR_pos, hz1, hmem, hdiff, hlo, hhi, by linarith, hzn, hs⟩

private lemma tendsto_stokeslet_far_sphere_flux (y₀ : Vec3) (i : Fin 3) :
    Tendsto (fun R : ℝ ↦ R ^ 2 * ∫ (z : Metric.sphere (0 : Vec3) 1),
      ⟪WithLp.toLp 2 (fun j ↦ stokesletKernel y₀ (R • (z : Vec3)) i j), (z : Vec3)⟫_ℝ
      ∂(volume : Measure Vec3).toSphere) atTop (𝓝 0) := by
  let P : ℝ → Metric.sphere (0 : Vec3) 1 → ℝ := fun R z ↦
    2 * R * z.1 i + 3 * (z.1 i * ⟪y₀, (z : Vec3)⟫_ℝ) - y₀ i
  have hP_int_zero : ∀ R : ℝ,
      (∫ (z : Metric.sphere (0 : Vec3) 1), P R z ∂(volume : Measure Vec3).toSphere) = 0 := by
    intro R
    have hc1 : Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦ 2 * R * z.1 i)
        (volume : Measure Vec3).toSphere :=
      (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp
        continuous_subtype_val)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hc2 : Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦ 3 * (z.1 i * ⟪y₀, (z : Vec3)⟫_ℝ))
        (volume : Measure Vec3).toSphere :=
      (continuous_const.mul
        (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_subtype_val).mul
          (continuous_const.inner continuous_subtype_val))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hsplit : (fun z : Metric.sphere (0 : Vec3) 1 ↦ P R z) =
        fun z : Metric.sphere (0 : Vec3) 1 ↦
          (2 * R * z.1 i + 3 * (z.1 i * ⟪y₀, (z : Vec3)⟫_ℝ)) - y₀ i := rfl
    have hsub_eq : (∫ (z : Metric.sphere (0 : Vec3) 1),
          ((2 * R * z.1 i + 3 * (z.1 i * ⟪y₀, (z : Vec3)⟫_ℝ)) - y₀ i)
          ∂(volume : Measure Vec3).toSphere) =
        (∫ (z : Metric.sphere (0 : Vec3) 1),
          (2 * R * z.1 i + 3 * (z.1 i * ⟪y₀, (z : Vec3)⟫_ℝ))
          ∂(volume : Measure Vec3).toSphere) -
        (∫ (_ : Metric.sphere (0 : Vec3) 1), y₀ i ∂(volume : Measure Vec3).toSphere) :=
      integral_sub (hc1.add hc2) (integrable_const _)
    rw [hsplit, hsub_eq, integral_add hc1 hc2, integral_const_mul, integral_const_mul,
      integral_const, integral_sphere_coord_eq_zero, integral_sphere_coord_mul_inner,
      EuclideanGeometry.toSphere_volume_finThree_real_univ, smul_eq_mul]
    ring
  let C : ℝ := 8 * (32 * ‖y₀‖ ^ 2 + 1)
  have hbd_lim : Tendsto (fun R : ℝ ↦ 4 * Real.pi * (C / R)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := C)).div_atTop tendsto_id |>.const_mul (4 * Real.pi)
    simpa [mul_zero] using h
  have hK_cont : ContinuousOn (fun x : Vec3 ↦
      WithLp.toLp 2 fun j ↦ stokesletKernel y₀ x i j) ({y₀}ᶜ) :=
    (contDiffOn_stokesletKernel_source y₀ i).continuousOn
  refine squeeze_zero_norm' ?_ hbd_lim
  filter_upwards [eventually_gt_atTop (2 * (‖y₀‖ + 1))] with R hR
  have hφ_cont : Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦ R • (z : Vec3)) :=
    (continuous_const (y := R)).smul continuous_subtype_val
  have hW_int : Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦
      R ^ 2 * ⟪WithLp.toLp 2 (fun j ↦ stokesletKernel y₀ (R • (z : Vec3)) i j), (z : Vec3)⟫_ℝ)
      (volume : Measure Vec3).toSphere :=
    (continuous_const.mul ((hK_cont.comp_continuous hφ_cont fun z ↦
      (sphere_far_geom hR z).2.2.1).inner continuous_subtype_val)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hP_int : Integrable (P R) (volume : Measure Vec3).toSphere :=
    (((continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp
        continuous_subtype_val)).add
      (continuous_const.mul
        (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_subtype_val).mul
          (continuous_const.inner continuous_subtype_val)))).sub
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hrew : R ^ 2 * (∫ (z : Metric.sphere (0 : Vec3) 1),
        ⟪WithLp.toLp 2 (fun j ↦ stokesletKernel y₀ (R • (z : Vec3)) i j), (z : Vec3)⟫_ℝ
        ∂(volume : Measure Vec3).toSphere) =
      ∫ (z : Metric.sphere (0 : Vec3) 1),
        (R ^ 2 * ⟪WithLp.toLp 2 (fun j ↦ stokesletKernel y₀ (R • (z : Vec3)) i j), (z : Vec3)⟫_ℝ -
          P R z) ∂(volume : Measure Vec3).toSphere := by
    rw [integral_sub hW_int hP_int, hP_int_zero R, sub_zero, integral_const_mul]
  rw [hrew]
  have hpt : ∀ z : Metric.sphere (0 : Vec3) 1,
      ‖R ^ 2 * ⟪WithLp.toLp 2 (fun j ↦ stokesletKernel y₀ (R • (z : Vec3)) i j), (z : Vec3)⟫_ℝ -
        P R z‖ ≤ C / R := by
    intro z
    obtain ⟨hR_pos, hz1, _, hρ_diff, hρ_lo, hρ_hi, hρ_pos, hznorm, hs_eq⟩ := sphere_far_geom hR z
    set ρ : ℝ := ‖y₀ - R • (z : Vec3)‖
    set s : ℝ := ⟪y₀, (z : Vec3)⟫_ℝ
    have hρ_sq : ρ ^ 2 = R ^ 2 - 2 * R * s + ‖y₀‖ ^ 2 := by
      have h := @norm_sub_sq ℝ Vec3 _ _ _ y₀ (R • (z : Vec3))
      have hRz : ‖R • (z : Vec3)‖ = R := by
        rw [norm_smul, hz1, mul_one, Real.norm_of_nonneg hR_pos.le]
      rw [real_inner_smul_right, hRz] at h
      simp only [RCLike.re_to_real] at h
      dsimp only [ρ, s]; linarith
    have hzi : |z.1 i| ≤ 1 := by
      simpa [Real.norm_eq_abs, hz1] using PiLp.norm_apply_le (z : Vec3) i
    have hs : |s| ≤ ‖y₀‖ := by simpa [s, hz1] using abs_real_inner_le_norm y₀ (z : Vec3)
    have hy₀i : |y₀ i| ≤ ‖y₀‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y₀ i
    have hin : ⟪WithLp.toLp 2 (fun j ↦ stokesletKernel y₀ (R • (z : Vec3)) i j), (z : Vec3)⟫_ℝ =
        z.1 i / ρ + (y₀ i - R * z.1 i) * (s - R) / ρ ^ 3 := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, stokesletKernel_def, ρ]
      have hsum1 : ∑ j : Fin 3, ((if i = j then (1 : ℝ) else 0) / ρ) * z.1 j = z.1 i / ρ := by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
          (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
        simp [div_eq_mul_inv, mul_comm]
      have hsum2 : ∑ j : Fin 3,
          ((y₀ i - (R • (z : Vec3)) i) * (y₀ j - (R • (z : Vec3)) j) / ρ ^ 3) * z.1 j =
          (y₀ i - R * z.1 i) * ((∑ j : Fin 3, z.1 j * y₀ j) - R * ∑ j : Fin 3, z.1 j ^ 2) /
            ρ ^ 3 := by
        simp only [PiLp.smul_apply, smul_eq_mul]
        have hstep : ∑ j : Fin 3,
              ((y₀ i - R * z.1 i) * (y₀ j - R * z.1 j) / ρ ^ 3) * z.1 j =
            (y₀ i - R * z.1 i) *
              (∑ j : Fin 3, (z.1 j * y₀ j - R * z.1 j ^ 2)) / ρ ^ 3 := by
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hadd_split : ∑ j : Fin 3, ((if i = j then (1 : ℝ) else 0) / ρ +
            (y₀ i - (R • (z : Vec3)) i) * (y₀ j - (R • (z : Vec3)) j) / ρ ^ 3) * z.1 j =
          (∑ j : Fin 3, ((if i = j then (1 : ℝ) else 0) / ρ) * z.1 j) +
          (∑ j : Fin 3,
            ((y₀ i - (R • (z : Vec3)) i) * (y₀ j - (R • (z : Vec3)) j) / ρ ^ 3) * z.1 j) := by
        simp_rw [add_mul]; exact Finset.sum_add_distrib
      rw [hadd_split, hsum1, hsum2, hznorm, hs_eq, mul_one]
    rw [Real.norm_eq_abs, hin]; dsimp only [P]
    have hnum_eq : R ^ 2 * (z.1 i / ρ + (y₀ i - R * z.1 i) * (s - R) / ρ ^ 3) -
        (2 * R * z.1 i + 3 * (z.1 i * s) - y₀ i) =
        (R ^ 2 * (R - ρ - s) * (z.1 i * (R - ρ) - y₀ i) +
          ρ * (y₀ i * ‖y₀‖ ^ 2 - 3 * s * z.1 i * ‖y₀‖ ^ 2 - 2 * R * z.1 i * ‖y₀‖ ^ 2 -
            2 * R * s * y₀ i + 6 * R * s ^ 2 * z.1 i) +
          (ρ * y₀ i - 3 * ρ * s * z.1 i - 2 * R * ρ * z.1 i) *
            (ρ ^ 2 - (R ^ 2 - 2 * R * s + ‖y₀‖ ^ 2))) / ρ ^ 3 := by
      have hρ0 : ρ ≠ 0 := hρ_pos.ne'
      field_simp; ring
    have hvan : ρ ^ 2 - (R ^ 2 - 2 * R * s + ‖y₀‖ ^ 2) = 0 := by linarith [hρ_sq]
    rw [hvan, mul_zero, add_zero] at hnum_eq
    rw [hnum_eq, abs_div, abs_of_pos (pow_pos hρ_pos 3)]
    have hy₀_le_R : ‖y₀‖ ≤ R := by linarith
    have hterm1 : |R ^ 2 * (R - ρ - s) * (z.1 i * (R - ρ) - y₀ i)| ≤ 4 * ‖y₀‖ ^ 2 * R ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hR_pos)]
      have h1 : |R - ρ - s| ≤ 2 * ‖y₀‖ := by
        calc |R - ρ - s| ≤ |R - ρ| + |s| := abs_sub _ _
          _ = |ρ - R| + |s| := by rw [abs_sub_comm]
          _ ≤ ‖y₀‖ + ‖y₀‖ := add_le_add hρ_diff hs
          _ = 2 * ‖y₀‖ := by ring
      have h2 : |z.1 i * (R - ρ) - y₀ i| ≤ 2 * ‖y₀‖ := by
        calc |z.1 i * (R - ρ) - y₀ i| ≤ |z.1 i * (R - ρ)| + |y₀ i| := abs_sub _ _
          _ = |z.1 i| * |ρ - R| + |y₀ i| := by rw [abs_mul, abs_sub_comm]
          _ ≤ 1 * ‖y₀‖ + ‖y₀‖ := by gcongr
          _ = 2 * ‖y₀‖ := by ring
      have h12 : |R - ρ - s| * |z.1 i * (R - ρ) - y₀ i| ≤ 4 * ‖y₀‖ ^ 2 :=
        (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      calc R ^ 2 * |R - ρ - s| * |z.1 i * (R - ρ) - y₀ i|
          = R ^ 2 * (|R - ρ - s| * |z.1 i * (R - ρ) - y₀ i|) := by ring
        _ ≤ R ^ 2 * (4 * ‖y₀‖ ^ 2) := mul_le_mul_of_nonneg_left h12 (sq_nonneg R)
        _ = 4 * ‖y₀‖ ^ 2 * R ^ 2 := by ring
    have hterm2 : |ρ * (y₀ i * ‖y₀‖ ^ 2 - 3 * s * z.1 i * ‖y₀‖ ^ 2 - 2 * R * z.1 i * ‖y₀‖ ^ 2 -
          2 * R * s * y₀ i + 6 * R * s ^ 2 * z.1 i)| ≤ 28 * ‖y₀‖ ^ 2 * R ^ 2 := by
      rw [abs_mul, abs_of_pos hρ_pos]
      have ha : |y₀ i * ‖y₀‖ ^ 2| ≤ ‖y₀‖ ^ 2 * R := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖y₀‖)]
        calc |y₀ i| * ‖y₀‖ ^ 2 ≤ ‖y₀‖ * ‖y₀‖ ^ 2 := mul_le_mul_of_nonneg_right hy₀i (sq_nonneg _)
          _ ≤ R * ‖y₀‖ ^ 2 := mul_le_mul_of_nonneg_right hy₀_le_R (sq_nonneg _)
          _ = ‖y₀‖ ^ 2 * R := by ring
      have hb : |3 * s * z.1 i * ‖y₀‖ ^ 2| ≤ 3 * ‖y₀‖ ^ 2 * R := by
        rw [abs_mul, abs_mul, abs_mul, show |(3 : ℝ)| = 3 by norm_num,
          abs_of_nonneg (sq_nonneg ‖y₀‖)]
        have hsz : |s| * |z.1 i| ≤ ‖y₀‖ :=
          (mul_le_mul hs hzi (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
        calc 3 * |s| * |z.1 i| * ‖y₀‖ ^ 2 = 3 * (|s| * |z.1 i|) * ‖y₀‖ ^ 2 := by ring
          _ ≤ 3 * ‖y₀‖ * ‖y₀‖ ^ 2 := by gcongr
          _ ≤ 3 * R * ‖y₀‖ ^ 2 := by gcongr
          _ = 3 * ‖y₀‖ ^ 2 * R := by ring
      have hc : |2 * R * z.1 i * ‖y₀‖ ^ 2| ≤ 2 * ‖y₀‖ ^ 2 * R := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hR_pos,
          abs_of_nonneg (sq_nonneg ‖y₀‖)]
        calc 2 * R * |z.1 i| * ‖y₀‖ ^ 2 ≤ 2 * R * 1 * ‖y₀‖ ^ 2 := by gcongr
          _ = 2 * ‖y₀‖ ^ 2 * R := by ring
      have hd : |2 * R * s * y₀ i| ≤ 2 * ‖y₀‖ ^ 2 * R := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hR_pos]
        have hsy : |s| * |y₀ i| ≤ ‖y₀‖ * ‖y₀‖ :=
          mul_le_mul hs hy₀i (abs_nonneg _) (norm_nonneg _)
        calc 2 * R * |s| * |y₀ i| = 2 * R * (|s| * |y₀ i|) := by ring
          _ ≤ 2 * R * (‖y₀‖ * ‖y₀‖) := by gcongr
          _ = 2 * ‖y₀‖ ^ 2 * R := by ring
      have he : |6 * R * s ^ 2 * z.1 i| ≤ 6 * ‖y₀‖ ^ 2 * R := by
        rw [abs_mul, abs_mul, abs_mul, show |(6 : ℝ)| = 6 by norm_num, abs_of_pos hR_pos,
          abs_pow]
        have hs2 : |s| ^ 2 ≤ ‖y₀‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
        calc 6 * R * |s| ^ 2 * |z.1 i| ≤ 6 * R * ‖y₀‖ ^ 2 * 1 := by gcongr
          _ = 6 * ‖y₀‖ ^ 2 * R := by ring
      have hpar : |y₀ i * ‖y₀‖ ^ 2 - 3 * s * z.1 i * ‖y₀‖ ^ 2 - 2 * R * z.1 i * ‖y₀‖ ^ 2 -
            2 * R * s * y₀ i + 6 * R * s ^ 2 * z.1 i| ≤ 14 * ‖y₀‖ ^ 2 * R := by
        have h1 := abs_add_le
          (y₀ i * ‖y₀‖ ^ 2 - 3 * s * z.1 i * ‖y₀‖ ^ 2 - 2 * R * z.1 i * ‖y₀‖ ^ 2 -
            2 * R * s * y₀ i) (6 * R * s ^ 2 * z.1 i)
        have h2 := abs_sub
          (y₀ i * ‖y₀‖ ^ 2 - 3 * s * z.1 i * ‖y₀‖ ^ 2 - 2 * R * z.1 i * ‖y₀‖ ^ 2)
          (2 * R * s * y₀ i)
        have h3 := abs_sub (y₀ i * ‖y₀‖ ^ 2 - 3 * s * z.1 i * ‖y₀‖ ^ 2) (2 * R * z.1 i * ‖y₀‖ ^ 2)
        have h4 := abs_sub (y₀ i * ‖y₀‖ ^ 2) (3 * s * z.1 i * ‖y₀‖ ^ 2)
        linarith
      calc ρ * |y₀ i * ‖y₀‖ ^ 2 - 3 * s * z.1 i * ‖y₀‖ ^ 2 - 2 * R * z.1 i * ‖y₀‖ ^ 2 -
              2 * R * s * y₀ i + 6 * R * s ^ 2 * z.1 i|
          ≤ (2 * R) * (14 * ‖y₀‖ ^ 2 * R) := mul_le_mul hρ_hi hpar (abs_nonneg _) (by positivity)
        _ = 28 * ‖y₀‖ ^ 2 * R ^ 2 := by ring
    have hnum_bd : |R ^ 2 * (R - ρ - s) * (z.1 i * (R - ρ) - y₀ i) +
          ρ * (y₀ i * ‖y₀‖ ^ 2 - 3 * s * z.1 i * ‖y₀‖ ^ 2 - 2 * R * z.1 i * ‖y₀‖ ^ 2 -
            2 * R * s * y₀ i + 6 * R * s ^ 2 * z.1 i)| ≤ 32 * ‖y₀‖ ^ 2 * R ^ 2 :=
      (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
    have hpow_lo : R ^ 3 / 8 ≤ ρ ^ 3 :=
      (show R ^ 3 / 8 = (R / 2) ^ 3 by ring) ▸ pow_le_pow_left₀ (by positivity) hρ_lo 3
    refine (div_le_div₀ (by positivity) hnum_bd (by positivity) hpow_lo).trans ?_
    have hR3 : R ^ 3 ≠ 0 := pow_ne_zero 3 hR_pos.ne'
    have hR0 : R ≠ 0 := hR_pos.ne'
    calc 32 * ‖y₀‖ ^ 2 * R ^ 2 / (R ^ 3 / 8) = (8 * (32 * ‖y₀‖ ^ 2)) / R := by field_simp
      _ ≤ C / R := by gcongr; dsimp [C]; linarith
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ hpt)).trans_eq
    (by rw [EuclideanGeometry.toSphere_volume_finThree_real_univ, mul_comm])

private lemma tendsto_stresslet_far_sphere_flux (y₀ : Vec3) (i j : Fin 3) :
    Tendsto (fun R : ℝ ↦ R ^ 2 * ∫ (z : Metric.sphere (0 : Vec3) 1),
      ⟪WithLp.toLp 2 (fun k ↦ stressletKernel y₀ (R • (z : Vec3)) i j k), (z : Vec3)⟫_ℝ
      ∂(volume : Measure Vec3).toSphere) atTop (𝓝 (if i = j then 8 * Real.pi else 0)) := by
  have hmain : Tendsto (fun R : ℝ ↦ R ^ 2 * ∫ (z : Metric.sphere (0 : Vec3) 1),
        ⟪WithLp.toLp 2 (fun k ↦ stressletKernel y₀ (R • (z : Vec3)) i j k), (z : Vec3)⟫_ℝ
        ∂(volume : Measure Vec3).toSphere) atTop
      (𝓝 (6 * ∫ (z : Metric.sphere (0 : Vec3) 1),
        z.1 i * z.1 j ∂(volume : Measure Vec3).toSphere)) := by
    let C : ℝ := 32 * (216 * ‖y₀‖ + 12 * ‖y₀‖ ^ 2 + 1)
    have hbd_lim : Tendsto (fun R : ℝ ↦ 4 * Real.pi * (C / R)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := C)).div_atTop tendsto_id |>.const_mul (4 * Real.pi)
      simpa [mul_zero] using h
    have hK_cont : ContinuousOn (fun x : Vec3 ↦
        WithLp.toLp 2 fun k ↦ stressletKernel y₀ x i j k) ({y₀}ᶜ) :=
      (contDiffOn_stressletKernel_source y₀ i j).continuousOn
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ hbd_lim
    filter_upwards [eventually_gt_atTop (2 * (‖y₀‖ + 1))] with R hR
    have hφ_cont : Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦ R • (z : Vec3)) :=
      (continuous_const (y := R)).smul continuous_subtype_val
    have hW_int : Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦
        R ^ 2 * ⟪WithLp.toLp 2 (fun k ↦ stressletKernel y₀ (R • (z : Vec3)) i j k), (z : Vec3)⟫_ℝ)
        (volume : Measure Vec3).toSphere :=
      (continuous_const.mul ((hK_cont.comp_continuous hφ_cont fun z ↦
        (sphere_far_geom hR z).2.2.1).inner continuous_subtype_val)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hL_int : Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦ 6 * (z.1 i * z.1 j))
        (volume : Measure Vec3).toSphere :=
      (continuous_const.mul (((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).mul
        ((PiLp.continuous_apply 2 _ j).comp
          continuous_subtype_val))).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hsub_int : R ^ 2 * (∫ (z : Metric.sphere (0 : Vec3) 1),
          ⟪WithLp.toLp 2 (fun k ↦ stressletKernel y₀ (R • (z : Vec3)) i j k), (z : Vec3)⟫_ℝ
          ∂(volume : Measure Vec3).toSphere) -
        6 * ∫ (z : Metric.sphere (0 : Vec3) 1), z.1 i * z.1 j ∂(volume : Measure Vec3).toSphere =
        ∫ (z : Metric.sphere (0 : Vec3) 1),
          (R ^ 2 *
            ⟪WithLp.toLp 2 (fun k ↦ stressletKernel y₀ (R • (z : Vec3)) i j k), (z : Vec3)⟫_ℝ -
            6 * (z.1 i * z.1 j)) ∂(volume : Measure Vec3).toSphere := by
      rw [← integral_const_mul (R ^ 2), ← integral_const_mul 6, ← integral_sub hW_int hL_int]
    rw [norm_norm, hsub_int]
    have hpt : ∀ z : Metric.sphere (0 : Vec3) 1,
        ‖R ^ 2 * ⟪WithLp.toLp 2 (fun k ↦ stressletKernel y₀ (R • (z : Vec3)) i j k), (z : Vec3)⟫_ℝ -
          6 * (z.1 i * z.1 j)‖ ≤ C / R := by
      intro z
      obtain ⟨hR_pos, hz1, _, hρ_diff, hρ_lo, hρ_hi, hρ_pos, hznorm, hs_eq⟩ := sphere_far_geom hR z
      set ρ : ℝ := ‖y₀ - R • (z : Vec3)‖
      set s : ℝ := ⟪y₀, (z : Vec3)⟫_ℝ
      have hzi : |z.1 i| ≤ 1 := by
        simpa [Real.norm_eq_abs, hz1] using PiLp.norm_apply_le (z : Vec3) i
      have hzj : |z.1 j| ≤ 1 := by
        simpa [Real.norm_eq_abs, hz1] using PiLp.norm_apply_le (z : Vec3) j
      have hs : |s| ≤ ‖y₀‖ := by simpa [s, hz1] using abs_real_inner_le_norm y₀ (z : Vec3)
      have hy₀i : |y₀ i| ≤ ‖y₀‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y₀ i
      have hy₀j : |y₀ j| ≤ ‖y₀‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y₀ j
      have hin : ⟪WithLp.toLp 2 (fun k ↦ stressletKernel y₀ (R • (z : Vec3)) i j k), (z : Vec3)⟫_ℝ =
          -6 * (y₀ i - R * z.1 i) * (y₀ j - R * z.1 j) * (s - R) / ρ ^ 5 := by
        rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [star_trivial, stressletKernel_def, ρ]
        have hstep : ∑ k : Fin 3,
              (-6 * (y₀ i - (R • (z : Vec3)) i) * (y₀ j - (R • (z : Vec3)) j) *
                (y₀ k - (R • (z : Vec3)) k) / ρ ^ 5) * z.1 k =
            -6 * (y₀ i - R * z.1 i) * (y₀ j - R * z.1 j) *
              (∑ k : Fin 3, (z.1 k * y₀ k - R * z.1 k ^ 2)) / ρ ^ 5 := by
          simp only [PiLp.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, hs_eq, hznorm, mul_one]
      rw [Real.norm_eq_abs, hin]
      have hsplit2 : R ^ 2 * (-6 * (y₀ i - R * z.1 i) * (y₀ j - R * z.1 j) * (s - R) / ρ ^ 5) -
          6 * (z.1 i * z.1 j) =
          (6 * z.1 i * z.1 j * (R ^ 5 - ρ ^ 5) +
           6 * R ^ 2 * (-(y₀ i * z.1 j + z.1 i * y₀ j) * R * (R - s) +
             y₀ i * y₀ j * (R - s) - s * R ^ 2 * (z.1 i * z.1 j))) / ρ ^ 5 := by
        have hρ0 : ρ ≠ 0 := hρ_pos.ne'; field_simp; ring
      rw [hsplit2, abs_div, abs_of_pos (pow_pos hρ_pos 5)]
      have hpoly5 : |R ^ 5 - ρ ^ 5| ≤ 31 * ‖y₀‖ * R ^ 4 := by
        have hfac : R ^ 5 - ρ ^ 5 =
            (R - ρ) * (R ^ 4 + R ^ 3 * ρ + R ^ 2 * ρ ^ 2 + R * ρ ^ 3 + ρ ^ 4) := by ring
        have hsum4 : 0 ≤ R ^ 4 + R ^ 3 * ρ + R ^ 2 * ρ ^ 2 + R * ρ ^ 3 + ρ ^ 4 := by positivity
        have hsum4_le : R ^ 4 + R ^ 3 * ρ + R ^ 2 * ρ ^ 2 + R * ρ ^ 3 + ρ ^ 4 ≤ 31 * R ^ 4 := by
          have h1 : ρ ^ 2 ≤ 4 * R ^ 2 := by nlinarith
          have h2 : ρ ^ 3 ≤ 8 * R ^ 3 := by nlinarith
          have h3 : ρ ^ 4 ≤ 16 * R ^ 4 := by nlinarith
          nlinarith
        rw [hfac, abs_mul, abs_of_nonneg hsum4, abs_sub_comm R ρ]
        exact (mul_le_mul hρ_diff hsum4_le hsum4 (norm_nonneg _)).trans_eq (by ring)
      have hzz : |z.1 i| * |z.1 j| ≤ 1 := by
        simpa using mul_le_mul hzi hzj (abs_nonneg _) zero_le_one
      have h1 : |6 * z.1 i * z.1 j * (R ^ 5 - ρ ^ 5)| ≤ 186 * ‖y₀‖ * R ^ 4 := by
        rw [abs_mul, abs_mul, abs_mul, show |(6 : ℝ)| = 6 by norm_num]
        exact (mul_le_mul (by linarith : 6 * |z.1 i| * |z.1 j| ≤ 6) hpoly5 (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      have hRs : |R - s| ≤ 2 * R := by
        have hsR : |s| ≤ R := le_trans hs (by linarith [norm_nonneg y₀])
        exact (abs_sub _ _).trans (by rw [abs_of_pos hR_pos]; linarith)
      have h2 : |6 * R ^ 2 * (-(y₀ i * z.1 j + z.1 i * y₀ j) * R * (R - s) +
          y₀ i * y₀ j * (R - s) - s * R ^ 2 * (z.1 i * z.1 j))| ≤
          (30 * ‖y₀‖ + 12 * ‖y₀‖ ^ 2) * R ^ 4 := by
        rw [abs_mul, abs_mul, show |(6 : ℝ)| = 6 by norm_num, abs_of_pos (sq_pos_of_pos hR_pos)]
        have ha : |-(y₀ i * z.1 j + z.1 i * y₀ j) * R * (R - s)| ≤ 4 * ‖y₀‖ * R ^ 2 := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos hR_pos]
          have hyz1 : |y₀ i * z.1 j| ≤ ‖y₀‖ := by
            rw [abs_mul]
            exact (mul_le_mul hy₀i hzj (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
          have hyz2 : |z.1 i * y₀ j| ≤ ‖y₀‖ := by
            rw [abs_mul]
            exact (mul_le_mul hzi hy₀j (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          have hyz : |y₀ i * z.1 j + z.1 i * y₀ j| ≤ 2 * ‖y₀‖ :=
            (abs_add_le _ _).trans ((add_le_add hyz1 hyz2).trans_eq (by ring))
          calc |y₀ i * z.1 j + z.1 i * y₀ j| * R * |R - s|
              ≤ (2 * ‖y₀‖) * R * (2 * R) := by gcongr
            _ = 4 * ‖y₀‖ * R ^ 2 := by ring
        have hb : |y₀ i * y₀ j * (R - s)| ≤ 2 * ‖y₀‖ ^ 2 * R ^ 2 := by
          rw [abs_mul, abs_mul]
          have hij : |y₀ i| * |y₀ j| ≤ ‖y₀‖ * ‖y₀‖ :=
            mul_le_mul hy₀i hy₀j (abs_nonneg _) (norm_nonneg _)
          have hRge : 1 ≤ R := by linarith [norm_nonneg y₀]
          calc |y₀ i| * |y₀ j| * |R - s| ≤ (‖y₀‖ * ‖y₀‖) * (2 * R) := by gcongr
            _ ≤ (‖y₀‖ * ‖y₀‖) * (2 * R * R) := by
              have h1R : 2 * R ≤ 2 * R * R := by nlinarith
              exact mul_le_mul_of_nonneg_left h1R (by positivity)
            _ = 2 * ‖y₀‖ ^ 2 * R ^ 2 := by ring
        have hc : |s * R ^ 2 * (z.1 i * z.1 j)| ≤ ‖y₀‖ * R ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hR_pos), abs_mul]
          exact (mul_le_mul (mul_le_mul_of_nonneg_right hs (sq_nonneg R)) hzz
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)).trans_eq (by ring)
        have hsum_par : |-(y₀ i * z.1 j + z.1 i * y₀ j) * R * (R - s) +
            y₀ i * y₀ j * (R - s) - s * R ^ 2 * (z.1 i * z.1 j)| ≤
            (5 * ‖y₀‖ + 2 * ‖y₀‖ ^ 2) * R ^ 2 :=
          (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc).trans_eq
            (by ring))
        exact (mul_le_mul_of_nonneg_left hsum_par (by positivity)).trans_eq (by ring)
      have hnum_bd : |6 * z.1 i * z.1 j * (R ^ 5 - ρ ^ 5) +
          6 * R ^ 2 * (-(y₀ i * z.1 j + z.1 i * y₀ j) * R * (R - s) +
            y₀ i * y₀ j * (R - s) - s * R ^ 2 * (z.1 i * z.1 j))| ≤
          (216 * ‖y₀‖ + 12 * ‖y₀‖ ^ 2) * R ^ 4 :=
        (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      have hpow_lo : R ^ 5 / 32 ≤ ρ ^ 5 :=
        (show R ^ 5 / 32 = (R / 2) ^ 5 by ring) ▸ pow_le_pow_left₀ (by positivity) hρ_lo 5
      refine (div_le_div₀ (by positivity) hnum_bd (by positivity) hpow_lo).trans ?_
      have hR5 : R ^ 5 ≠ 0 := pow_ne_zero 5 hR_pos.ne'
      have hR0 : R ≠ 0 := hR_pos.ne'
      have hC_bd : 32 * (216 * ‖y₀‖ + 12 * ‖y₀‖ ^ 2) ≤ C := by dsimp [C]; linarith
      calc (216 * ‖y₀‖ + 12 * ‖y₀‖ ^ 2) * R ^ 4 / (R ^ 5 / 32)
          = (32 * (216 * ‖y₀‖ + 12 * ‖y₀‖ ^ 2)) / R := by field_simp
        _ ≤ C / R := by gcongr
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ hpt)).trans_eq
      (by rw [EuclideanGeometry.toSphere_volume_finThree_real_univ, mul_comm])
  refine hmain.trans_eq ?_; congr 1; rw [integral_sphere_coord_mul_eq]; split_ifs <;> ring

private lemma continuousOn_sphere_stokesletKernel {x_c y : Vec3} {a : ℝ}
    (hy : y ∉ Metric.sphere x_c a) (i j : Fin 3) :
    ContinuousOn (fun x : Vec3 ↦ stokesletKernel y x i j) (Metric.sphere x_c a) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp_continuousOn
    (contDiffOn_stokesletKernel_source y i).continuousOn).mono fun _ hx hxy ↦ hy (hxy ▸ hx)

private lemma continuousOn_sphere_stressletKernel {x_c y : Vec3} {a : ℝ}
    (hy : y ∉ Metric.sphere x_c a) (i j k : Fin 3) :
    ContinuousOn (fun x : Vec3 ↦ stressletKernel y x i j k) (Metric.sphere x_c a) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).comp_continuousOn
    (contDiffOn_stressletKernel_source y i j).continuousOn).mono fun _ hx hxy ↦ hy (hxy ▸ hx)

private lemma continuousOn_sphere_outwardNormal (x_c : Vec3) (a : ℝ) (j : Fin 3) :
    ContinuousOn (fun x : Vec3 ↦ sphereOutwardNormal x_c a x j) (Metric.sphere x_c a) :=
  (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp
    (continuous_id.sub continuous_const))).continuousOn

private lemma continuousOn_puncturedSphere_stokesletKernel (x_c y : Vec3) (a : ℝ) (i j : Fin 3) :
    ContinuousOn (fun x : Vec3 ↦ stokesletKernel y x i j) (Metric.sphere x_c a \ {y}) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp_continuousOn
    (contDiffOn_stokesletKernel_source y i).continuousOn).mono fun _ hx ↦ hx.2

private lemma continuousOn_puncturedSphere_stressletKernel (x_c y : Vec3) (a : ℝ)
    (i j k : Fin 3) :
    ContinuousOn (fun x : Vec3 ↦ stressletKernel y x i j k) (Metric.sphere x_c a \ {y}) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).comp_continuousOn
    (contDiffOn_stressletKernel_source y i j).continuousOn).mono fun _ hx ↦ hx.2

private def toUnitSphere {x_c y : Vec3} {a : ℝ} (ha : 0 < a)
    (hy : y ∈ Metric.sphere x_c a) : Metric.sphere (0 : Vec3) 1 :=
  ⟨a⁻¹ • (y - x_c), by
    have hn : ‖y - x_c‖ = a := by simpa [mem_sphere, dist_eq_norm] using hy
    rw [mem_sphere_zero_iff_norm, norm_smul, hn,
      Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne']⟩

private lemma eq_center_add_smul_toUnitSphere {x_c y : Vec3} {a : ℝ} (ha : 0 < a)
    (hy : y ∈ Metric.sphere x_c a) :
    y = x_c + a • (toUnitSphere ha hy : Vec3) := by
  simp [toUnitSphere, smul_smul, mul_inv_cancel₀ ha.ne']

private lemma sphereOutwardNormal_center_add_smul (x_c v : Vec3) {a : ℝ} (ha : 0 < a)
    (k : Fin 3) :
    sphereOutwardNormal x_c a (x_c + a • v) k = v k := by
  simp only [sphereOutwardNormal_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have ha0 : a ≠ 0 := ha.ne'
  field_simp
  ring

private lemma stokesletKernel_affine {x_c v w : Vec3} {a : ℝ} (ha : 0 < a) (i j : Fin 3) :
    stokesletKernel (x_c + a • v) (x_c + a • w) i j = a⁻¹ * stokesletKernel v w i j := by
  have hnorm : ‖(x_c + a • v) - (x_c + a • w)‖ = a * ‖v - w‖ := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ha.le]
  have hcoord (m : Fin 3) : (x_c + a • v) m - (x_c + a • w) m = a * (v m - w m) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rcases eq_or_ne v w with rfl | hvw
  · simp
  · have hr : ‖v - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvw)
    have ha0 : a ≠ 0 := ha.ne'
    rw [stokesletKernel_def, stokesletKernel_def, hnorm, hcoord i, hcoord j]
    field_simp

private lemma stressletKernel_affine {x_c v w : Vec3} {a : ℝ} (ha : 0 < a) (i j k : Fin 3) :
    stressletKernel (x_c + a • v) (x_c + a • w) i j k = (a ^ 2)⁻¹ * stressletKernel v w i j k := by
  have hnorm : ‖(x_c + a • v) - (x_c + a • w)‖ = a * ‖v - w‖ := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ha.le]
  have hcoord (m : Fin 3) : (x_c + a • v) m - (x_c + a • w) m = a * (v m - w m) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rcases eq_or_ne v w with rfl | hvw
  · simp
  · have hr : ‖v - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvw)
    have ha0 : a ≠ 0 := ha.ne'
    rw [stressletKernel_def, stressletKernel_def, hnorm, hcoord i, hcoord j, hcoord k]
    field_simp

private lemma continuous_sphereParam_comp_apply {x_c : Vec3} {a : ℝ} (ha : 0 ≤ a)
    {g : Vec3 → Vec3} (hg : ContinuousOn g (Metric.sphere x_c a)) (j : Fin 3) :
    Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦ g (sphereParam x_c a z) j) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp
    (hg.comp_continuous (continuous_sphereParam x_c a) (sphereParam_mem_sphere x_c ha))

private lemma integrable_sphereSurfaceMeasure_stokeslet_mul {x_c : Vec3} {a : ℝ} (ha : 0 < a)
    {f : Vec3 → Vec3} (hf : ContinuousOn f (Metric.sphere x_c a)) (y : Vec3) (i : Fin 3) :
    Integrable (fun x : Vec3 ↦ ∑ j : Fin 3, stokesletKernel y x i j * f x j)
      (sphereSurfaceMeasure x_c a) := by
  by_cases hy : y ∈ Metric.sphere x_c a
  · let u := toUnitSphere ha hy
    have hy_eq : y = x_c + a • (u : Vec3) := eq_center_add_smul_toUnitSphere ha hy
    have hg_cont : ContinuousOn (fun x : Vec3 ↦ ∑ j : Fin 3, stokesletKernel y x i j * f x j)
        (Metric.sphere x_c a \ {y}) :=
      continuousOn_finsetSum Finset.univ fun j _ ↦
        (continuousOn_puncturedSphere_stokesletKernel x_c y a i j).mul
          (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp_continuousOn hf).mono
            sdiff_subset)
    refine (integral_sphereSurfaceMeasure_of_integrable ha.le hg_cont ?_).1
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hfj_cont := continuous_sphereParam_comp_apply ha.le hf j
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hfj_cont.continuousOn
    have hS_int : Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦
        stokesletKernel (u : Vec3) (z : Vec3) i j) (volume : Measure Vec3).toSphere :=
      integrable_toSphere_iff_uniformSphereMeasure.mpr (integrable_unitSphere_stokesletKernel u i j)
    have hterm_eq : (fun z : Metric.sphere (0 : Vec3) 1 ↦
        stokesletKernel y (x_c + a • (z : Vec3)) i j * f (x_c + a • (z : Vec3)) j) =
        fun z : Metric.sphere (0 : Vec3) 1 ↦
          (a⁻¹ * f (sphereParam x_c a z) j) *
            stokesletKernel (u : Vec3) (z : Vec3) i j := funext fun z ↦ by
      rw [hy_eq, stokesletKernel_affine ha i j]; dsimp [sphereParam]; ring
    rw [hterm_eq]
    exact hS_int.bdd_mul (continuous_const.mul hfj_cont).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
        exact mul_le_mul_of_nonneg_left (hM z (mem_univ z)) (inv_nonneg.mpr ha.le))
  · exact (integral_sphereSurfaceMeasure_of_continuousOn ha.le
      (continuousOn_finsetSum Finset.univ fun j _ ↦
        (continuousOn_sphere_stokesletKernel hy i j).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp_continuousOn hf))).1

private lemma integrable_sphereSurfaceMeasure_stresslet_mul {x_c : Vec3} {a : ℝ} (ha : 0 < a)
    {q : Vec3 → Vec3} (hq : ContinuousOn q (Metric.sphere x_c a)) (y : Vec3) (i : Fin 3) :
    Integrable (fun x : Vec3 ↦
      ∑ j : Fin 3, ∑ k : Fin 3,
        stressletKernel y x i j k * q x j * sphereOutwardNormal x_c a x k)
      (sphereSurfaceMeasure x_c a) := by
  by_cases hy : y ∈ Metric.sphere x_c a
  · let u := toUnitSphere ha hy
    have hy_eq : y = x_c + a • (u : Vec3) := eq_center_add_smul_toUnitSphere ha hy
    have hg_cont : ContinuousOn (fun x : Vec3 ↦
        ∑ j : Fin 3, ∑ k : Fin 3,
          stressletKernel y x i j k * q x j * sphereOutwardNormal x_c a x k)
        (Metric.sphere x_c a \ {y}) :=
      continuousOn_finsetSum Finset.univ fun j _ ↦
        continuousOn_finsetSum Finset.univ fun k _ ↦
          ((continuousOn_puncturedSphere_stressletKernel x_c y a i j k).mul
            (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp_continuousOn hq).mono
              sdiff_subset)).mul
            ((continuousOn_sphere_outwardNormal x_c a k).mono sdiff_subset)
    refine (integral_sphereSurfaceMeasure_of_integrable ha.le hg_cont ?_).1
    have hrew : (fun z : Metric.sphere (0 : Vec3) 1 ↦
        ∑ j : Fin 3, ∑ k : Fin 3,
          stressletKernel y (x_c + a • (z : Vec3)) i j k * q (x_c + a • (z : Vec3)) j *
            sphereOutwardNormal x_c a (x_c + a • (z : Vec3)) k) =
        fun z : Metric.sphere (0 : Vec3) 1 ↦
          ∑ j : Fin 3, ((a ^ 2)⁻¹ * q (sphereParam x_c a z) j) *
            (3 * (u.1 i - z.1 i) * (u.1 j - z.1 j) / ‖(u : Vec3) - (z : Vec3)‖ ^ 3) :=
      funext fun z ↦ by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← unitSphere_stresslet_normal_sum u z i j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hy_eq, stressletKernel_affine ha i j k,
          sphereOutwardNormal_center_add_smul x_c (z : Vec3) ha k]
        dsimp [sphereParam]; ring
    rw [hrew]
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hqj_cont := continuous_sphereParam_comp_apply ha.le hq j
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hqj_cont.continuousOn
    have hT_int : Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦
        3 * (u.1 i - z.1 i) * (u.1 j - z.1 j) / ‖(u : Vec3) - (z : Vec3)‖ ^ 3)
        (volume : Measure Vec3).toSphere :=
      integrable_toSphere_iff_uniformSphereMeasure.mpr
        (integrable_unitSphere_stresslet_normal u i j)
    exact hT_int.bdd_mul (continuous_const.mul hqj_cont).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg a))]
        exact mul_le_mul_of_nonneg_left (hM z (mem_univ z)) (inv_nonneg.mpr (sq_nonneg a)))
  · exact (integral_sphereSurfaceMeasure_of_continuousOn ha.le
      (continuousOn_finsetSum Finset.univ fun j _ ↦
        continuousOn_finsetSum Finset.univ fun k _ ↦
          ((continuousOn_sphere_stressletKernel hy i j k).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp_continuousOn hq)).mul
            (continuousOn_sphere_outwardNormal x_c a k))).1

/-- **Unconditional single-layer Gauss-law identity on spheres**: the Stokes single-layer potential
of the outward unit normal vanishes identically on $\mathbb{R}^3$. -/
theorem stokesSingleLayer_sphere_normal_eq_zero (x_c : EuclideanSpace ℝ (Fin 3)) {a : ℝ}
    (ha : 0 < a) (y : EuclideanSpace ℝ (Fin 3)) :
    stokesSingleLayer (sphereSurfaceMeasure x_c a) (sphereOutwardNormal x_c a) y = 0 := by
  by_cases hy : y ∈ Metric.sphere x_c a
  · let u := toUnitSphere ha hy
    have hy_eq : y = x_c + a • (u : Vec3) := eq_center_add_smul_toUnitSphere ha hy
    ext i
    rw [stokesSingleLayer_apply, PiLp.zero_apply]
    have hg_cont : ContinuousOn (fun x : Vec3 ↦
        ∑ j : Fin 3, stokesletKernel y x i j * sphereOutwardNormal x_c a x j)
        (Metric.sphere x_c a \ {y}) :=
      continuousOn_finsetSum Finset.univ fun j _ ↦
        (continuousOn_puncturedSphere_stokesletKernel x_c y a i j).mul
          ((continuousOn_sphere_outwardNormal x_c a j).mono sdiff_subset)
    have hpull : (fun z : Metric.sphere (0 : Vec3) 1 ↦
        ∑ j : Fin 3, stokesletKernel y (x_c + a • (z : Vec3)) i j *
          sphereOutwardNormal x_c a (x_c + a • (z : Vec3)) j) =
        fun z : Metric.sphere (0 : Vec3) 1 ↦
          a⁻¹ * ((3 * z.1 i - u.1 i) / (2 * ‖(u : Vec3) - (z : Vec3)‖)) := funext fun z ↦ by
      rw [← unitSphere_stokeslet_normal_sum u z i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hy_eq, stokesletKernel_affine ha i j,
        sphereOutwardNormal_center_add_smul x_c (z : Vec3) ha j]
      ring
    have hint_pull : Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦
        ∑ j : Fin 3, stokesletKernel y (x_c + a • (z : Vec3)) i j *
          sphereOutwardNormal x_c a (x_c + a • (z : Vec3)) j) (volume : Measure Vec3).toSphere := by
      rw [hpull]
      exact (integrable_toSphere_iff_uniformSphereMeasure.mpr
        (integrable_unitSphere_stokeslet_normal u i)).const_mul _
    rw [(integral_sphereSurfaceMeasure_of_integrable ha.le hg_cont hint_pull).2, hpull,
      integral_const_mul, integral_toSphere_eq_four_pi_uniformSphereMeasure,
      integral_unitSphere_stokeslet_normal u i, mul_zero, mul_zero, mul_zero, mul_zero]
  · let y₀ : Vec3 := y - x_c
    have hy₀_ne : ‖y₀‖ ≠ a := by simpa [y₀, mem_sphere, dist_eq_norm] using hy
    ext i
    rw [stokesSingleLayer_apply, PiLp.zero_apply]
    have hg_cont : ContinuousOn (fun x : Vec3 ↦
        ∑ j : Fin 3, stokesletKernel y x i j * sphereOutwardNormal x_c a x j)
        (Metric.sphere x_c a) :=
      continuousOn_finsetSum Finset.univ fun j _ ↦
        (continuousOn_sphere_stokesletKernel hy i j).mul
          (continuousOn_sphere_outwardNormal x_c a j)
    rw [(integral_sphereSurfaceMeasure_of_continuousOn ha.le hg_cont).2]
    have hrew : (∫ (z : Metric.sphere (0 : Vec3) 1),
        (∑ j : Fin 3, stokesletKernel y (x_c + a • (z : Vec3)) i j *
          sphereOutwardNormal x_c a (x_c + a • (z : Vec3)) j) ∂(volume : Measure Vec3).toSphere) =
        ∫ (z : Metric.sphere (0 : Vec3) 1),
          ⟪WithLp.toLp 2 (fun j ↦ stokesletKernel y₀ (a • (z : Vec3)) i j), (z : Vec3)⟫_ℝ
          ∂(volume : Measure Vec3).toSphere := by
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hker : stokesletKernel y (x_c + a • (z : Vec3)) i j =
          stokesletKernel y₀ (a • (z : Vec3)) i j := by
        rw [← stokesletKernel_add_right y₀ (a • (z : Vec3)) x_c i j]
        simp [y₀, add_comm]
      rw [hker, sphereOutwardNormal_center_add_smul x_c (z : Vec3) ha j]; simp [mul_comm]
    rw [hrew]
    suffices hflux : a ^ 2 * ∫ (z : Metric.sphere (0 : Vec3) 1),
        ⟪WithLp.toLp 2 (fun j ↦ stokesletKernel y₀ (a • (z : Vec3)) i j), (z : Vec3)⟫_ℝ
        ∂(volume : Measure Vec3).toSphere = 0 by
      rw [(mul_eq_zero.mp hflux).resolve_left (pow_ne_zero 2 ha.ne'), mul_zero, mul_zero]
    rcases lt_or_gt_of_ne hy₀_ne with hlt | hgt
    · exact sphere_flux_eq_of_div_zero_exterior ha hlt
        ((contDiffOn_stokesletKernel_source y₀ i).of_le (by simp))
        (fun x hx ↦ pointwiseDiv_stokesletKernel_source hx i)
        (tendsto_stokeslet_far_sphere_flux y₀ i)
    · have hball_sub : Metric.ball (0 : Vec3) ‖y₀‖ ⊆ {y₀}ᶜ := fun x hx hxy ↦ by
        rw [hxy, mem_ball_zero_iff] at hx; exact lt_irrefl _ hx
      rw [sphere_flux_eq_zero_of_div_zero_ball ha hgt
        (((contDiffOn_stokesletKernel_source y₀ i).of_le (by simp)).mono hball_sub)
        (fun x hx ↦ pointwiseDiv_stokesletKernel_source
          (mem_compl_singleton_iff.mp (hball_sub hx)) i), mul_zero]

/-- **Unconditional double-layer Gauss-law identity on spheres**: the Stokes double-layer potential
of a constant vector `q₀` equals `domainJumpChi (Metric.ball x_c a) y • q₀` on $\mathbb{R}^3$. -/
theorem stokesDoubleLayer_sphere_const_eq_chi (x_c : EuclideanSpace ℝ (Fin 3)) {a : ℝ}
    (ha : 0 < a) (q₀ y : EuclideanSpace ℝ (Fin 3)) :
    stokesDoubleLayer (sphereSurfaceMeasure x_c a) (sphereOutwardNormal x_c a)
        (fun _ ↦ q₀) y =
      domainJumpChi (Metric.ball x_c a) y • q₀ := by
  by_cases hy : y ∈ Metric.sphere x_c a
  · have hy_norm : ‖y - x_c‖ = a := by simpa [mem_sphere, dist_eq_norm] using hy
    let u := toUnitSphere ha hy
    have hy_eq : y = x_c + a • (u : Vec3) := eq_center_add_smul_toUnitSphere ha hy
    ext i
    rw [stokesDoubleLayer_apply, PiLp.smul_apply, smul_eq_mul, domainJumpChi_ball_of_eq ha hy_norm]
    have hg_cont : ContinuousOn (fun x : Vec3 ↦
        ∑ j : Fin 3, ∑ k : Fin 3,
          stressletKernel y x i j k * q₀ j * sphereOutwardNormal x_c a x k)
        (Metric.sphere x_c a \ {y}) :=
      continuousOn_finsetSum Finset.univ fun j _ ↦
        continuousOn_finsetSum Finset.univ fun k _ ↦
          ((continuousOn_puncturedSphere_stressletKernel x_c y a i j k).mul continuousOn_const).mul
            ((continuousOn_sphere_outwardNormal x_c a k).mono sdiff_subset)
    have hpull : (fun z : Metric.sphere (0 : Vec3) 1 ↦
        ∑ j : Fin 3, ∑ k : Fin 3,
          stressletKernel y (x_c + a • (z : Vec3)) i j k * q₀ j *
            sphereOutwardNormal x_c a (x_c + a • (z : Vec3)) k) =
        fun z : Metric.sphere (0 : Vec3) 1 ↦ ∑ j : Fin 3, ((a ^ 2)⁻¹ * q₀ j) *
          (3 * (u.1 i - z.1 i) * (u.1 j - z.1 j) / ‖(u : Vec3) - (z : Vec3)‖ ^ 3) :=
      funext fun z ↦ by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← unitSphere_stresslet_normal_sum u z i j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hy_eq, stressletKernel_affine ha i j k,
          sphereOutwardNormal_center_add_smul x_c (z : Vec3) ha k]
        ring
    have hT_int (j : Fin 3) : Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦
        3 * (u.1 i - z.1 i) * (u.1 j - z.1 j) / ‖(u : Vec3) - (z : Vec3)‖ ^ 3)
        (volume : Measure Vec3).toSphere :=
      integrable_toSphere_iff_uniformSphereMeasure.mpr
        (integrable_unitSphere_stresslet_normal u i j)
    have hint_pull : Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦
        ∑ j : Fin 3, ∑ k : Fin 3,
          stressletKernel y (x_c + a • (z : Vec3)) i j k * q₀ j *
            sphereOutwardNormal x_c a (x_c + a • (z : Vec3)) k)
        (volume : Measure Vec3).toSphere := by
      rw [hpull]
      exact integrable_finsetSum Finset.univ fun j _ ↦ (hT_int j).const_mul _
    rw [(integral_sphereSurfaceMeasure_of_integrable ha.le hg_cont hint_pull).2, hpull,
      integral_finsetSum Finset.univ fun j _ ↦ (hT_int j).const_mul _]
    have hsum_eval : (∑ j : Fin 3, ∫ z : Metric.sphere (0 : Vec3) 1,
          ((a ^ 2)⁻¹ * q₀ j) *
            (3 * (u.1 i - z.1 i) * (u.1 j - z.1 j) / ‖(u : Vec3) - (z : Vec3)‖ ^ 3)
          ∂(volume : Measure Vec3).toSphere) =
        (a ^ 2)⁻¹ * (4 * Real.pi * q₀ i) := by
      rw [Finset.sum_eq_single i]
      · rw [integral_const_mul, integral_toSphere_eq_four_pi_uniformSphereMeasure,
          integral_unitSphere_stresslet_normal u i i]
        simp
        ring
      · intro j _ hji
        rw [integral_const_mul, integral_toSphere_eq_four_pi_uniformSphereMeasure,
          integral_unitSphere_stresslet_normal u i j]
        simp [Ne.symm hji]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hsum_eval]
    have ha0 : a ≠ 0 := ha.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  · let y₀ : Vec3 := y - x_c
    have hy₀_ne : ‖y₀‖ ≠ a := by simpa [y₀, mem_sphere, dist_eq_norm] using hy
    ext i
    rw [stokesDoubleLayer_apply, PiLp.smul_apply, smul_eq_mul]
    have hg_cont : ContinuousOn (fun x : Vec3 ↦
        ∑ j : Fin 3, ∑ k : Fin 3,
          stressletKernel y x i j k * q₀ j * sphereOutwardNormal x_c a x k)
        (Metric.sphere x_c a) :=
      continuousOn_finsetSum Finset.univ fun j _ ↦
        continuousOn_finsetSum Finset.univ fun k _ ↦
          ((continuousOn_sphere_stressletKernel hy i j k).mul continuousOn_const).mul
            (continuousOn_sphere_outwardNormal x_c a k)
    rw [(integral_sphereSurfaceMeasure_of_continuousOn ha.le hg_cont).2]
    have hrew : (∫ (z : Metric.sphere (0 : Vec3) 1),
        (∑ j : Fin 3, ∑ k : Fin 3,
          stressletKernel y (x_c + a • (z : Vec3)) i j k * q₀ j *
            sphereOutwardNormal x_c a (x_c + a • (z : Vec3)) k)
        ∂(volume : Measure Vec3).toSphere) =
        ∑ j : Fin 3, q₀ j * ∫ (z : Metric.sphere (0 : Vec3) 1),
          ⟪WithLp.toLp 2 (fun k ↦ stressletKernel y₀ (a • (z : Vec3)) i j k), (z : Vec3)⟫_ℝ
          ∂(volume : Measure Vec3).toSphere := by
      have hsum_pt : ∀ z : Metric.sphere (0 : Vec3) 1,
          (∑ j : Fin 3, ∑ k : Fin 3,
            stressletKernel y (x_c + a • (z : Vec3)) i j k * q₀ j *
              sphereOutwardNormal x_c a (x_c + a • (z : Vec3)) k) =
          ∑ j : Fin 3, q₀ j *
            ⟪WithLp.toLp 2 (fun k ↦ stressletKernel y₀ (a • (z : Vec3)) i j k), (z : Vec3)⟫_ℝ := by
        intro z
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hker : stressletKernel y (x_c + a • (z : Vec3)) i j k =
            stressletKernel y₀ (a • (z : Vec3)) i j k := by
          rw [← stressletKernel_add_right y₀ (a • (z : Vec3)) x_c i j k]
          simp [y₀, add_comm]
        rw [hker, sphereOutwardNormal_center_add_smul x_c (z : Vec3) ha k]; simp; ring
      simp_rw [hsum_pt]
      have hφ_mem : ∀ z : Metric.sphere (0 : Vec3) 1, a • (z : Vec3) ∈ ({y₀}ᶜ : Set Vec3) :=
        fun z h ↦ by
          have hn : ‖a • (z : Vec3)‖ = a := by
            rw [norm_smul, norm_eq_of_mem_sphere z, mul_one, Real.norm_of_nonneg ha.le]
          have h' : a • (z : Vec3) = y₀ := by simpa [mem_compl_singleton_iff] using h
          exact hy₀_ne (h' ▸ hn)
      rw [integral_finsetSum _ fun j _ ↦ ?_]
      · exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      · have hK_cont : ContinuousOn (fun x : Vec3 ↦
            WithLp.toLp 2 fun k ↦ stressletKernel y₀ x i j k) ({y₀}ᶜ) :=
          (contDiffOn_stressletKernel_source y₀ i j).continuousOn
        have hφ_cont : Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦ a • (z : Vec3)) :=
          (continuous_const (y := a)).smul continuous_subtype_val
        exact (continuous_const.mul ((hK_cont.comp_continuous hφ_cont hφ_mem).inner
          continuous_subtype_val)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hrew, Finset.mul_sum]
    rcases lt_or_gt_of_ne hy₀_ne with hlt | hgt
    · rw [domainJumpChi_ball_of_lt hlt, one_mul]
      let J : Fin 3 → ℝ := fun j ↦ ∫ (z : Metric.sphere (0 : Vec3) 1),
        ⟪WithLp.toLp 2 (fun k ↦ stressletKernel y₀ (a • (z : Vec3)) i j k), (z : Vec3)⟫_ℝ
        ∂(volume : Measure Vec3).toSphere
      have hflux : ∀ j : Fin 3, a ^ 2 * J j = if i = j then 8 * Real.pi else 0 := fun j ↦
        sphere_flux_eq_of_div_zero_exterior ha hlt
          ((contDiffOn_stressletKernel_source y₀ i j).of_le (by simp))
          (fun x hx ↦ pointwiseDiv_stressletKernel_source hx i j)
          (tendsto_stresslet_far_sphere_flux y₀ i j)
      have hsum_flux : (∑ j : Fin 3, a ^ 2 * (q₀ j * J j)) = 8 * Real.pi * q₀ i := by
        rw [Finset.sum_eq_single i]
        · calc a ^ 2 * (q₀ i * J i) = q₀ i * (a ^ 2 * J i) := by ring
            _ = 8 * Real.pi * q₀ i := by rw [hflux i]; simp; ring
        · intro j _ hji
          calc a ^ 2 * (q₀ j * J j) = q₀ j * (a ^ 2 * J j) := by ring
            _ = 0 := by rw [hflux j]; simp [Ne.symm hji]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      change 1 / (8 * Real.pi) * ∑ j : Fin 3, a ^ 2 * (q₀ j * J j) = q₀ i
      rw [hsum_flux]
      field_simp [Real.pi_ne_zero]
    · rw [domainJumpChi_ball_of_gt ha hgt, zero_mul]
      have hball_sub : Metric.ball (0 : Vec3) ‖y₀‖ ⊆ {y₀}ᶜ := fun x hx hxy ↦ by
        rw [hxy, mem_ball_zero_iff] at hx; exact lt_irrefl _ hx
      have hflux : ∀ j : Fin 3, ∫ (z : Metric.sphere (0 : Vec3) 1),
          ⟪WithLp.toLp 2 (fun k ↦ stressletKernel y₀ (a • (z : Vec3)) i j k), (z : Vec3)⟫_ℝ
          ∂(volume : Measure Vec3).toSphere = 0 := fun j ↦
        sphere_flux_eq_zero_of_div_zero_ball ha hgt
          (((contDiffOn_stressletKernel_source y₀ i j).of_le (by simp)).mono hball_sub)
          (fun x hx ↦ pointwiseDiv_stressletKernel_source
            (mem_compl_singleton_iff.mp (hball_sub hx)) i j)
      simp [hflux]

/-- **Unconditional single-layer singularity subtraction equivalence on spheres**: subtracting the
normal component at `x₀` leaves the Stokes single-layer integral unchanged on $\mathbb{R}^3$. -/
theorem stokesSingleLayerSubtracted_sphere_eq (x_c : EuclideanSpace ℝ (Fin 3)) {a : ℝ}
    (ha : 0 < a) {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn f (Metric.sphere x_c a)) (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    stokesSingleLayerSubtracted (sphereSurfaceMeasure x_c a) (sphereOutwardNormal x_c a) f x₀ y =
      stokesSingleLayer (sphereSurfaceMeasure x_c a) f y := by
  ext i
  rw [stokesSingleLayerSubtracted_apply, stokesSingleLayer_apply]
  have hn_fun : sphereOutwardNormal x_c a = fun x : Vec3 ↦ a⁻¹ • (x - x_c) :=
    funext (sphereOutwardNormal_def x_c a)
  have hn_cont : ContinuousOn (sphereOutwardNormal x_c a) (Metric.sphere x_c a) := by
    rw [hn_fun]
    exact ((continuous_const (y := a⁻¹)).smul (continuous_id.sub continuous_const)).continuousOn
  have hint1 : Integrable (fun x : Vec3 ↦ ∑ j : Fin 3, stokesletKernel y x i j * f x j)
      (sphereSurfaceMeasure x_c a) :=
    integrable_sphereSurfaceMeasure_stokeslet_mul ha hf y i
  have hint2 : Integrable (fun x : Vec3 ↦
      ⟪f x₀, sphereOutwardNormal x_c a x₀⟫_ℝ *
        ∑ j : Fin 3, stokesletKernel y x i j * sphereOutwardNormal x_c a x j)
      (sphereSurfaceMeasure x_c a) :=
    (integrable_sphereSurfaceMeasure_stokeslet_mul ha hn_cont y i).const_mul _
  have hpt : (fun x : Vec3 ↦ ∑ j : Fin 3,
      stokesletKernel y x i j * (f x j - ⟪f x₀, sphereOutwardNormal x_c a x₀⟫_ℝ *
        sphereOutwardNormal x_c a x j)) =
      fun x : Vec3 ↦ (∑ j : Fin 3, stokesletKernel y x i j * f x j) -
        ⟪f x₀, sphereOutwardNormal x_c a x₀⟫_ℝ *
          (∑ j : Fin 3, stokesletKernel y x i j * sphereOutwardNormal x_c a x j) := by
    funext x; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hzero := congrArg (fun v : Vec3 ↦ v i) (stokesSingleLayer_sphere_normal_eq_zero x_c ha y)
  rw [stokesSingleLayer_apply, PiLp.zero_apply] at hzero
  have hint_zero : (∫ x, ∑ j : Fin 3, stokesletKernel y x i j * sphereOutwardNormal x_c a x j
      ∂sphereSurfaceMeasure x_c a) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (by positivity)
  rw [hpt, integral_sub hint1 hint2, integral_const_mul, hint_zero, mul_zero, sub_zero]

/-- **Unconditional double-layer singularity subtraction equivalence on spheres**: subtracting
`q x₀` and adding the jump term reproduces the Stokes double-layer integral on $\mathbb{R}^3$. -/
theorem stokesDoubleLayerSubtracted_sphere_eq (x_c : EuclideanSpace ℝ (Fin 3)) {a : ℝ}
    (ha : 0 < a) {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hq : ContinuousOn q (Metric.sphere x_c a)) (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    stokesDoubleLayerSubtracted (sphereSurfaceMeasure x_c a) (Metric.ball x_c a)
        (sphereOutwardNormal x_c a) q x₀ y =
      stokesDoubleLayer (sphereSurfaceMeasure x_c a) (sphereOutwardNormal x_c a) q y := by
  ext i
  rw [stokesDoubleLayerSubtracted_apply, stokesDoubleLayer_apply]
  have hint1 : Integrable (fun x : Vec3 ↦
      ∑ j : Fin 3, ∑ k : Fin 3, stressletKernel y x i j k * q x j * sphereOutwardNormal x_c a x k)
      (sphereSurfaceMeasure x_c a) :=
    integrable_sphereSurfaceMeasure_stresslet_mul ha hq y i
  have hint2 : Integrable (fun x : Vec3 ↦
      ∑ j : Fin 3, ∑ k : Fin 3,
        stressletKernel y x i j k * q x₀ j * sphereOutwardNormal x_c a x k)
      (sphereSurfaceMeasure x_c a) :=
    integrable_sphereSurfaceMeasure_stresslet_mul ha (continuousOn_const (c := q x₀)) y i
  have hpt : (fun x : Vec3 ↦ ∑ j : Fin 3, ∑ k : Fin 3,
      stressletKernel y x i j k * (q x j - q x₀ j) * sphereOutwardNormal x_c a x k) =
      fun x : Vec3 ↦
        (∑ j : Fin 3, ∑ k : Fin 3,
          stressletKernel y x i j k * q x j * sphereOutwardNormal x_c a x k) -
        (∑ j : Fin 3, ∑ k : Fin 3,
          stressletKernel y x i j k * q x₀ j * sphereOutwardNormal x_c a x k) := by
    funext x; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hconst := congrArg (fun v : Vec3 ↦ v i)
    (stokesDoubleLayer_sphere_const_eq_chi x_c ha (q x₀) y)
  rw [stokesDoubleLayer_apply, PiLp.smul_apply, smul_eq_mul] at hconst
  rw [hpt, integral_sub hint1 hint2, mul_sub]; linarith

end Papers.arxiv_2507_00156

end
