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

public import Papers.arxiv_2507_00156.EndToEndKITC
public import Papers.arxiv_2507_00156.SpheroidBenchmark

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Two Nearly Touching Viscous Drops, Hybrid KITC Operator, and Benchmark Witnesses

This module formalizes the two nearly touching viscous drops boundary integral benchmark and joint
intended-domain non-vacuity witnesses of Siebor and Tlupova (`arXiv:2507.00156v1`) in Lean with
standard axioms: the two-surface interfacial Stokes integral equation with variable surface
tension, matched-viscosity and self/cross-surface singularity-subtraction reductions, the full
four-integral hybrid operator combining fifth-order on-surface localized KITC (`δ = 3 h`) on the
self-surface with three-parameter extrapolated localized KITC on the cross-surface, fifth-order
grid-refinement error transfer and empirical convergence order recovery, and unconditional
intended-domain witnesses on a concrete three-dimensional unit-sphere octree for both near-surface
extrapolated evaluation and on-surface self-evaluation.

## Main declarations

* `Papers.arxiv_2507_00156.SphereDrop`,
  `Papers.arxiv_2507_00156.dropShiftEps`,
  `Papers.arxiv_2507_00156.dropOne`, `Papers.arxiv_2507_00156.dropTwo`,
  `Papers.arxiv_2507_00156.dropSeparationGap`,
  `Papers.arxiv_2507_00156.dropSurfaceTension`,
  `Papers.arxiv_2507_00156.surfaceGradient`,
  `Papers.arxiv_2507_00156.interfacialForceJump`,
  `Papers.arxiv_2507_00156.viscosityRatio`: spherical fluid drop geometry, $< 10^{-7}$ separation
  gap attainment, variable surface tension, tangential surface gradient, and nonvanishing
  interfacial force jump.
* `Papers.arxiv_2507_00156.twoDropBieRhs`,
  `Papers.arxiv_2507_00156.IsTwoDropBieSolution`,
  `Papers.arxiv_2507_00156.selfSurface_stokesLayer_eq_subtracted`,
  `Papers.arxiv_2507_00156.crossSurface_stokesLayer_eq_subtracted`,
  `Papers.arxiv_2507_00156.hybridTwoDropOperator`,
  `Papers.arxiv_2507_00156.norm_hybridTwoDropOperator_sub_twoDropBieRhs_le`: two-surface Stokes
  BIE, matched-viscosity reduction, self- and cross-surface singularity-subtraction identities,
  four-integral localized KITC hybrid operator, and end-to-end error bound against `twoDropBieRhs`.
* `Papers.arxiv_2507_00156.gridRefinementError`,
  `Papers.arxiv_2507_00156.empiricalOrder`,
  `Papers.arxiv_2507_00156.discreteMaxError_gridRefinementError_le`,
  `Papers.arxiv_2507_00156.discreteRmsL2Error_gridRefinementError_le`: grid-refinement error
  transfer and empirical convergence order recovery.
* `Papers.arxiv_2507_00156.sphereOctreeWitness`,
  `Papers.arxiv_2507_00156.sphereOctreeWitness_benchmark_valid`,
  `Papers.arxiv_2507_00156.sphereOctreeWitness_onSurface_valid`: concrete 3D unit-sphere octree
  non-vacuity witnesses for near-surface extrapolated KITC and on-surface fifth-order sharp KITC.

## Source correspondence

* Sec. 4.3, `\label{error_h}` — `SphereDrop`, `dropShiftEps`, `dropOne`,
  `dropTwo`, `dropSeparationGap`, `dropSurfaceTension`, `surfaceGradient`, `interfacialForceJump`,
  `viscosityRatio`, `twoDropBieRhs`, `IsTwoDropBieSolution`,
  `selfSurface_stokesLayer_eq_subtracted`, `crossSurface_stokesLayer_eq_subtracted`,
  `hybridTwoDropOperator`, `norm_hybridTwoDropOperator_sub_twoDropBieRhs_le`,
  `gridRefinementError`, `empiricalOrder`, `sphereOctreeWitness`,
  `sphereOctreeWitness_benchmark_valid`, `sphereOctreeWitness_onSurface_valid`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_00156

open InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient RealInnerProductSpace

private abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Two Nearly Touching Drops in Stokes Flow -/

/-- Spherical fluid drop parameterized by its center and radius. -/
@[ext]
structure SphereDrop where
  /-- Drop center in $\mathbb{R}^3$. -/
  center : EuclideanSpace ℝ (Fin 3)
  /-- Drop radius. -/
  radius : ℝ

/-- Boundary sphere $\partial\Omega = \{\mathbf{x} \mid \|\mathbf{x} - \mathbf{x}_c\| = a\}$. -/
def SphereDrop.surface (D : SphereDrop) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.sphere D.center D.radius

/-- Open interior ball $\Omega = \{\mathbf{x} \mid \|\mathbf{x} - \mathbf{x}_c\| < a\}$. -/
def SphereDrop.interiorBall (D : SphereDrop) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.ball D.center D.radius

/-- Closed spherical drop region $\{\mathbf{x} \mid \|\mathbf{x} - \mathbf{x}_c\| \le a\}$. -/
def SphereDrop.closedRegion (D : SphereDrop) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.closedBall D.center D.radius

/-- Surface area measure on `D.surface`. -/
def SphereDrop.measure (D : SphereDrop) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  sphereSurfaceMeasure D.center D.radius

/-- Outward unit normal field on `D.surface`. -/
def SphereDrop.normal (D : SphereDrop) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  sphereOutwardNormal D.center D.radius x

/-- Constant mean curvature $H = 1 / a$ of a sphere of radius $a$. -/
def SphereDrop.meanCurvature (D : SphereDrop) : ℝ := 1 / D.radius

theorem SphereDrop.surface_def (D : SphereDrop) :
    D.surface = Metric.sphere D.center D.radius := rfl

theorem SphereDrop.interiorBall_def (D : SphereDrop) :
    D.interiorBall = Metric.ball D.center D.radius := rfl

theorem SphereDrop.closedRegion_def (D : SphereDrop) :
    D.closedRegion = Metric.closedBall D.center D.radius := rfl

theorem SphereDrop.measure_def (D : SphereDrop) :
    D.measure = sphereSurfaceMeasure D.center D.radius := rfl

theorem SphereDrop.normal_def (D : SphereDrop) (x : EuclideanSpace ℝ (Fin 3)) :
    D.normal x = sphereOutwardNormal D.center D.radius x := rfl

theorem SphereDrop.meanCurvature_def (D : SphereDrop) :
    D.meanCurvature = 1 / D.radius := rfl

/-- Small transverse offset $\epsilon = 1 / 16^3$ separating the two nearly touching unit drops. -/
def dropShiftEps : ℝ := 1 / 16 ^ 3

theorem dropShiftEps_def : dropShiftEps = 1 / 16 ^ 3 := rfl

/-- Strict positivity of the transverse offset `dropShiftEps`. -/
theorem dropShiftEps_pos : 0 < dropShiftEps := by rw [dropShiftEps_def]; norm_num

/-- First unit sphere drop centered at $(0, 0, 0)$. -/
def dropOne : SphereDrop := ⟨0, 1⟩

theorem dropOne_def : dropOne = ⟨0, 1⟩ := rfl

/-- Second unit sphere drop centered at $(2, 0, \epsilon)$ with $\epsilon = 1 / 16^3$. -/
def dropTwo : SphereDrop := ⟨WithLp.toLp 2 ![2, 0, dropShiftEps], 1⟩

theorem dropTwo_def : dropTwo = ⟨WithLp.toLp 2 ![2, 0, dropShiftEps], 1⟩ := rfl

/-- Minimum surface-to-surface separation gap $\|c_2 - c_1\| - 2$ between `dropOne` and `dropTwo`.
-/
def dropSeparationGap : ℝ := ‖dropTwo.center - dropOne.center‖ - 2

theorem dropSeparationGap_def :
    dropSeparationGap = ‖dropTwo.center - dropOne.center‖ - 2 := rfl

/-- Exact center-to-center Euclidean distance $\sqrt{4 + \epsilon^2}$ between `dropOne` and
`dropTwo`. -/
theorem norm_dropTwo_center_sub_dropOne_center :
    ‖dropTwo.center - dropOne.center‖ = Real.sqrt (4 + dropShiftEps ^ 2) := by
  have hsq : ‖dropTwo.center - dropOne.center‖ ^ 2 = (Real.sqrt (4 + dropShiftEps ^ 2)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    simp [dropTwo_def, dropOne_def]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq

/-- Strict positivity and quadratic upper bound $0 < \mathrm{gap} < \epsilon^2 / 4$ for
`dropSeparationGap`. -/
theorem dropSeparationGap_bounds :
    0 < dropSeparationGap ∧ dropSeparationGap < dropShiftEps ^ 2 / 4 := by
  rw [dropSeparationGap_def, norm_dropTwo_center_sub_dropOne_center]
  have heps : 0 < dropShiftEps := dropShiftEps_pos
  have hlo : (2 : ℝ) < Real.sqrt (4 + dropShiftEps ^ 2) := by
    have h4 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [sq_pos_of_pos heps])
  have hhi : Real.sqrt (4 + dropShiftEps ^ 2) < 2 + dropShiftEps ^ 2 / 4 := by
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    nlinarith [sq_pos_of_pos heps]
  exact ⟨sub_pos.mpr hlo, by linarith⟩

/-- The surface-to-surface gap between `dropOne` and `dropTwo` is strictly below $10^{-7}$. -/
theorem dropSeparationGap_lt_ten_pow_neg_seven :
    dropSeparationGap < (10 : ℝ) ^ (-7 : ℤ) := by
  refine lt_trans dropSeparationGap_bounds.2 ?_
  rw [dropShiftEps_def]
  norm_num

/-- Two closed spherical drops are disjoint whenever their center distance exceeds the sum of their
radii. -/
theorem disjoint_closedRegion_of_centers_gt {D₁ D₂ : SphereDrop}
    (hsep : D₁.radius + D₂.radius < ‖D₂.center - D₁.center‖) :
    Disjoint D₁.closedRegion D₂.closedRegion := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [SphereDrop.closedRegion_def, mem_closedBall, dist_eq_norm] at hx₁ hx₂
  have htri : ‖D₂.center - D₁.center‖ ≤ ‖x - D₁.center‖ + ‖x - D₂.center‖ := by
    calc ‖D₂.center - D₁.center‖ = ‖(x - D₁.center) - (x - D₂.center)‖ := by congr 1; abel
      _ ≤ ‖x - D₁.center‖ + ‖x - D₂.center‖ := norm_sub_le _ _
  linarith

/-- The closed regions of `dropOne` and `dropTwo` are disjoint. -/
theorem disjoint_dropOne_dropTwo_closedRegion :
    Disjoint dropOne.closedRegion dropTwo.closedRegion :=
  disjoint_closedRegion_of_centers_gt (by
    have hgap : 0 < dropSeparationGap := dropSeparationGap_bounds.1
    rw [dropSeparationGap_def] at hgap
    change dropOne.radius + dropTwo.radius < ‖dropTwo.center - dropOne.center‖
    have hr₁ : dropOne.radius = 1 := rfl
    have hr₂ : dropTwo.radius = 1 := rfl
    linarith)

/-- Lower bound on pairwise distance between boundary points on two spherical drops. -/
theorem separation_le_norm_sub_of_mem_surfaces {D₁ D₂ : SphereDrop}
    {x₁ x₂ : EuclideanSpace ℝ (Fin 3)} (hx₁ : x₁ ∈ D₁.surface) (hx₂ : x₂ ∈ D₂.surface) :
    ‖D₂.center - D₁.center‖ - (D₁.radius + D₂.radius) ≤ ‖x₁ - x₂‖ := by
  rw [SphereDrop.surface_def, mem_sphere, dist_eq_norm] at hx₁ hx₂
  have htri : ‖D₂.center - D₁.center‖ ≤ ‖x₁ - D₁.center‖ + ‖x₁ - x₂‖ + ‖x₂ - D₂.center‖ := by
    calc ‖D₂.center - D₁.center‖
        = ‖(x₁ - D₁.center) - (x₁ - x₂) - (x₂ - D₂.center)‖ := by congr 1; abel
      _ ≤ ‖(x₁ - D₁.center) - (x₁ - x₂)‖ + ‖x₂ - D₂.center‖ := norm_sub_le _ _
      _ ≤ ‖x₁ - D₁.center‖ + ‖x₁ - x₂‖ + ‖x₂ - D₂.center‖ := by
        gcongr; exact norm_sub_le _ _
  linarith

/-- Every pair of points on `dropOne.surface` and `dropTwo.surface` is separated by at least
`dropSeparationGap`. -/
theorem dropSeparationGap_le_norm_sub {x₁ x₂ : EuclideanSpace ℝ (Fin 3)}
    (hx₁ : x₁ ∈ dropOne.surface) (hx₂ : x₂ ∈ dropTwo.surface) :
    dropSeparationGap ≤ ‖x₁ - x₂‖ := by
  have h := separation_le_norm_sub_of_mem_surfaces hx₁ hx₂
  simpa [dropSeparationGap_def, dropOne_def, dropTwo_def, one_add_one_eq_two] using h

/-- Exact attainment of `dropSeparationGap` along the line of centers connecting `dropOne` and
`dropTwo`. -/
theorem dropSeparationGap_attained :
    let u : EuclideanSpace ℝ (Fin 3) :=
      (‖dropTwo.center - dropOne.center‖⁻¹) • (dropTwo.center - dropOne.center)
    let x₁ := dropOne.center + u
    let x₂ := dropTwo.center - u
    x₁ ∈ dropOne.surface ∧ x₂ ∈ dropTwo.surface ∧ ‖x₁ - x₂‖ = dropSeparationGap := by
  intro u x₁ x₂
  have hpos : 0 < ‖dropTwo.center - dropOne.center‖ := by
    have := dropSeparationGap_bounds.1; rw [dropSeparationGap_def] at this; linarith
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [SphereDrop.surface_def, mem_sphere, dist_eq_norm]
    simpa [x₁, dropOne_def] using hu
  · rw [SphereDrop.surface_def, mem_sphere, dist_eq_norm]
    simpa [x₂, dropTwo_def, sub_eq_add_neg, norm_neg] using hu
  · have hx : x₁ - x₂ =
        (1 - 2 / ‖dropTwo.center - dropOne.center‖) • (dropOne.center - dropTwo.center) := by
      dsimp only [x₁, x₂, u]
      have hneg : dropTwo.center - dropOne.center = -(dropOne.center - dropTwo.center) := by abel
      rw [hneg, smul_neg, sub_smul, one_smul, div_eq_mul_inv]
      module
    have hcoeff : 0 ≤ ‖dropTwo.center - dropOne.center‖ - 2 := dropSeparationGap_bounds.1.le
    have h1 : 0 ≤ 1 - 2 / ‖dropTwo.center - dropOne.center‖ := by
      rw [sub_nonneg, div_le_one hpos]; linarith
    have hrev : ‖dropOne.center - dropTwo.center‖ = ‖dropTwo.center - dropOne.center‖ :=
      norm_sub_rev _ _
    rw [hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1, hrev,
      dropSeparationGap_def, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']

/-- Variable surface tension $\gamma(x) = 1 + (x_0 - x_c)^2$. -/
def dropSurfaceTension (x_c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 + (x 0 - x_c) ^ 2

theorem dropSurfaceTension_def (x_c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    dropSurfaceTension x_c x = 1 + (x 0 - x_c) ^ 2 := rfl

/-- Uniform lower bound $1 \le \gamma(x)$ for `dropSurfaceTension`. -/
theorem dropSurfaceTension_pos (x_c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    1 ≤ dropSurfaceTension x_c x := by
  rw [dropSurfaceTension_def]; linarith [sq_nonneg (x 0 - x_c)]

/-- Tangential surface gradient $\nabla_S \gamma = \nabla \gamma - \langle \nabla \gamma,
\mathbf{n} \rangle \mathbf{n}$. -/
def surfaceGradient (γ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∇ γ x - inner ℝ (∇ γ x) (n x) • n x

theorem surfaceGradient_def (γ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    surfaceGradient γ n x = ∇ γ x - inner ℝ (∇ γ x) (n x) • n x := rfl

/-- Orthogonality $\langle \nabla_S \gamma(x), \mathbf{n}(x) \rangle = 0$ whenever
$\|\mathbf{n}(x)\| = 1$. -/
theorem inner_surfaceGradient_normal_eq_zero (γ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hn : ‖n x‖ = 1) :
    inner ℝ (surfaceGradient γ n x) (n x) = 0 := by
  rw [surfaceGradient_def, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hn,
    one_pow, mul_one, conj_trivial, sub_self]

/-- Exact ambient gradient $\nabla \gamma(x) = (2 (x_0 - x_c), 0, 0)$ of `dropSurfaceTension`. -/
theorem gradient_dropSurfaceTension (x_c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ (dropSurfaceTension x_c) x = WithLp.toLp 2 ![2 * (x 0 - x_c), 0, 0] := by
  let p₀ : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hd : HasFDerivAt (dropSurfaceTension x_c) ((2 * (p₀ x - x_c)) • p₀) x := by
    have hsub : HasFDerivAt (fun y : Vec3 ↦ p₀ y - x_c) p₀ x :=
      (p₀.hasFDerivAt.sub (hasFDerivAt_const x_c x)).congr_fderiv (by ext w; simp)
    have hsq := (hasFDerivAt_const (1 : ℝ) x).add (hsub.pow 2)
    refine hsq.congr_fderiv ?_
    ext v; simp [pow_one, mul_comm]
  refine (hasGradientAt_iff_hasFDerivAt.mpr (hd.congr_fderiv ?_)).gradient
  ext v
  simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Fin.succ_zero_eq_one, Function.comp_apply,
    star_trivial, p₀, PiLp.proj_apply]
  ring

/-- `dropSurfaceTension x_c` is $C^\infty$-smooth on $\mathbb{R}^3$. -/
theorem contDiff_dropSurfaceTension (x_c : ℝ) : ContDiff ℝ ⊤ (dropSurfaceTension x_c) := by
  let p₀ : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hfun : dropSurfaceTension x_c = fun y : Vec3 ↦ 1 + (p₀ y - x_c) ^ 2 := rfl
  rw [hfun]
  exact contDiff_const.add ((p₀.contDiff.sub contDiff_const).pow 2)

/-- Interfacial force discontinuity $[f] = 2 \gamma H \mathbf{n} - \nabla_S \gamma$. -/
def interfacialForceJump (D : SphereDrop) (γ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (2 * γ x * D.meanCurvature) • D.normal x - surfaceGradient γ D.normal x

theorem interfacialForceJump_def (D : SphereDrop) (γ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    interfacialForceJump D γ x =
      (2 * γ x * D.meanCurvature) • D.normal x - surfaceGradient γ D.normal x := rfl

/-- Normal component $\langle [f](x), \mathbf{n}(x) \rangle = 2 \gamma(x) H$ of
`interfacialForceJump` on `D.surface`. -/
theorem inner_interfacialForceJump_normal {D : SphereDrop} (hD : 0 < D.radius)
    (γ : EuclideanSpace ℝ (Fin 3) → ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ D.surface) :
    inner ℝ (interfacialForceJump D γ x) (D.normal x) = 2 * γ x * D.meanCurvature := by
  have hn : ‖D.normal x‖ = 1 := norm_sphereOutwardNormal hD hx
  rw [interfacialForceJump_def, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hn,
    one_pow, mul_one, conj_trivial, inner_surfaceGradient_normal_eq_zero γ D.normal hn, sub_zero]

/-- `interfacialForceJump D (dropSurfaceTension x_c)` is continuous on `D.surface`. -/
theorem continuousOn_interfacialForceJump_dropSurfaceTension (D : SphereDrop) (x_c : ℝ) :
    ContinuousOn (interfacialForceJump D (dropSurfaceTension x_c)) D.surface := by
  have hn_eq : D.normal = fun x : Vec3 ↦ D.radius⁻¹ • (x - D.center) := funext fun x ↦ by
    rw [SphereDrop.normal_def, sphereOutwardNormal_def]
  have hn_cont : Continuous D.normal := by
    rw [hn_eq]
    exact Continuous.smul (continuous_const (y := D.radius⁻¹))
      ((continuous_id (X := Vec3)).sub (continuous_const (y := D.center)))
  have hgrad : ∇ (dropSurfaceTension x_c) = fun x : Vec3 ↦
      WithLp.toLp 2 ![2 * (x 0 - x_c), 0, 0] := funext (gradient_dropSurfaceTension x_c)
  have hgrad_cont : Continuous (∇ (dropSurfaceTension x_c)) := by
    rw [hgrad]
    have heq : (fun x : Vec3 ↦ WithLp.toLp 2 ![2 * (x 0 - x_c), 0, 0]) =
        fun x ↦ (2 * (x 0 - x_c)) • WithLp.toLp 2 ![(1 : ℝ), 0, 0] := by
      ext x i; fin_cases i <;> simp
    rw [heq]
    have hcoeff : Continuous fun x : Vec3 ↦ 2 * (x 0 - x_c) :=
      continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.sub continuous_const)
    exact hcoeff.smul (continuous_const (y := (WithLp.toLp 2 ![(1 : ℝ), 0, 0] : Vec3)))
  have hsurf_cont : Continuous (surfaceGradient (dropSurfaceTension x_c) D.normal) := by
    change Continuous fun x : Vec3 ↦ ∇ (dropSurfaceTension x_c) x -
      inner ℝ (∇ (dropSurfaceTension x_c) x) (D.normal x) • D.normal x
    have hinner : Continuous fun x : Vec3 ↦ inner ℝ (∇ (dropSurfaceTension x_c) x) (D.normal x) :=
      Continuous.inner (𝕜 := ℝ) (E := Vec3) hgrad_cont hn_cont
    exact hgrad_cont.sub (hinner.smul hn_cont)
  exact (((continuous_const.mul (contDiff_dropSurfaceTension x_c).continuous).mul
    continuous_const).smul hn_cont).sub hsurf_cont |>.continuousOn

/-- Nonvanishing of `interfacialForceJump` on `dropOne.surface` for `dropSurfaceTension 0`. -/
theorem interfacialForceJump_dropOne_ne_zero {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ dropOne.surface) :
    interfacialForceJump dropOne (dropSurfaceTension 0) x ≠ 0 := by
  intro h0
  have hin := inner_interfacialForceJump_normal (D := dropOne) (by simp [dropOne_def])
    (dropSurfaceTension 0) hx
  rw [h0, inner_zero_left] at hin
  have hγ := dropSurfaceTension_pos 0 x
  have hcurv : dropOne.meanCurvature = 1 := by simp [SphereDrop.meanCurvature_def, dropOne_def]
  rw [hcurv, mul_one] at hin
  linarith

/-- Nonvanishing of `interfacialForceJump` on `dropTwo.surface` for `dropSurfaceTension 2`. -/
theorem interfacialForceJump_dropTwo_ne_zero {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ dropTwo.surface) :
    interfacialForceJump dropTwo (dropSurfaceTension 2) x ≠ 0 := by
  intro h0
  have hin := inner_interfacialForceJump_normal (D := dropTwo) (by simp [dropTwo_def])
    (dropSurfaceTension 2) hx
  rw [h0, inner_zero_left] at hin
  have hγ := dropSurfaceTension_pos 2 x
  have hcurv : dropTwo.meanCurvature = 1 := by simp [SphereDrop.meanCurvature_def, dropTwo_def]
  rw [hcurv, mul_one] at hin
  linarith

/-- Viscosity ratio $\lambda = \mu_{\mathrm{in}} / \mu_{\mathrm{out}}$. -/
def viscosityRatio (μIn μOut : ℝ) : ℝ := μIn / μOut

theorem viscosityRatio_def (μIn μOut : ℝ) : viscosityRatio μIn μOut = μIn / μOut := rfl

/-- Right-hand side of the two-surface interfacial Stokes boundary integral equation. -/
def twoDropBieRhs (μ₀ : ℝ) (D : Fin 2 → SphereDrop) (μ : Fin 2 → ℝ)
    (γ : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    -(1 / (4 * Real.pi * μ₀)) * ∑ m : Fin 2,
      ∫ x, (∑ j : Fin 3, stokesletKernel x₀ x i j *
        interfacialForceJump (D m) (γ m) x j) ∂(D m).measure +
      ∑ m : Fin 2, ((viscosityRatio (μ m) μ₀ - 1) / (4 * Real.pi)) *
        ∫ x, (∑ j : Fin 3, ∑ k : Fin 3,
          stressletKernel x₀ x i j k * u x j * (D m).normal x k) ∂(D m).measure

theorem twoDropBieRhs_def (μ₀ : ℝ) (D : Fin 2 → SphereDrop) (μ : Fin 2 → ℝ)
    (γ : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    twoDropBieRhs μ₀ D μ γ u x₀ = WithLp.toLp 2 fun i ↦
      -(1 / (4 * Real.pi * μ₀)) * ∑ m : Fin 2,
        ∫ x, (∑ j : Fin 3, stokesletKernel x₀ x i j *
          interfacialForceJump (D m) (γ m) x j) ∂(D m).measure +
        ∑ m : Fin 2, ((viscosityRatio (μ m) μ₀ - 1) / (4 * Real.pi)) *
          ∫ x, (∑ j : Fin 3, ∑ k : Fin 3,
            stressletKernel x₀ x i j k * u x j * (D m).normal x k) ∂(D m).measure := rfl

/-- Predicate asserting that `u` satisfies the two-surface interfacial Stokes BIE on `(D b).surface`
for `b ∈ {0, 1}`. -/
def IsTwoDropBieSolution (μ₀ : ℝ) (D : Fin 2 → SphereDrop) (μ : Fin 2 → ℝ)
    (γ : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ b : Fin 2, ∀ x₀ ∈ (D b).surface,
    (viscosityRatio (μ b) μ₀ + 1) • u x₀ = twoDropBieRhs μ₀ D μ γ u x₀

theorem isTwoDropBieSolution_iff (μ₀ : ℝ) (D : Fin 2 → SphereDrop) (μ : Fin 2 → ℝ)
    (γ : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsTwoDropBieSolution μ₀ D μ γ u ↔
      ∀ b : Fin 2, ∀ x₀ ∈ (D b).surface,
        (viscosityRatio (μ b) μ₀ + 1) • u x₀ = twoDropBieRhs μ₀ D μ γ u x₀ := Iff.rfl

/-- Exact algebraic bridge rewriting `twoDropBieRhs` in terms of `stokesSingleLayer` and
`stokesDoubleLayer` and decomposing the `Fin 2` sum into self-surface (`b`) and cross-surface
(`1 - b`) terms. -/
theorem twoDropBieRhs_eq_stokesLayer_self_add_cross {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0)
    (D : Fin 2 → SphereDrop) (μ : Fin 2 → ℝ)
    (γ : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (b : Fin 2) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    twoDropBieRhs μ₀ D μ γ u x₀ =
      (-(2 / μ₀) • stokesSingleLayer (D b).measure (interfacialForceJump (D b) (γ b)) x₀ +
        (-(2 / μ₀) • stokesSingleLayer (D (1 - b)).measure
          (interfacialForceJump (D (1 - b)) (γ (1 - b))) x₀)) +
      ((2 * (viscosityRatio (μ b) μ₀ - 1)) •
          stokesDoubleLayer (D b).measure (D b).normal u x₀ +
        (2 * (viscosityRatio (μ (1 - b)) μ₀ - 1)) •
          stokesDoubleLayer (D (1 - b)).measure (D (1 - b)).normal u x₀) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  ext i
  rw [twoDropBieRhs_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    stokesSingleLayer_apply, stokesDoubleLayer_apply]
  have hswap : ∀ (F : Fin 2 → ℝ), F 0 + F 1 = F b + F (1 - b) := fun F ↦ by
    fin_cases b <;> simp [add_comm]
  rw [Fin.sum_univ_two, Fin.sum_univ_two,
    hswap (fun m ↦ ∫ x, ∑ j : Fin 3, stokesletKernel x₀ x i j *
      interfacialForceJump (D m) (γ m) x j ∂(D m).measure),
    hswap (fun m ↦ ((viscosityRatio (μ m) μ₀ - 1) / (4 * Real.pi)) *
      ∫ x, ∑ j : Fin 3, ∑ k : Fin 3,
        stressletKernel x₀ x i j k * u x j * (D m).normal x k ∂(D m).measure)]
  field_simp [hμ₀, hpi]; ring

/-- Matched-viscosity reduction: when `μ m = μ₀` (`0 < μ₀`), both viscosity ratios equal `1`,
eliminating the double-layer stresslet integrals identically and simplifying `IsTwoDropBieSolution`
to the direct single-layer superposition. -/
theorem isTwoDropBieSolution_matched_viscosity {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (D : Fin 2 → SphereDrop) (μ : Fin 2 → ℝ) (hmatched : ∀ m : Fin 2, μ m = μ₀)
    (γ : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsTwoDropBieSolution μ₀ D μ γ u ↔
      ∀ b : Fin 2, ∀ x₀ ∈ (D b).surface,
        u x₀ = -(1 / μ₀) • ∑ m : Fin 2,
          stokesSingleLayer (D m).measure (interfacialForceJump (D m) (γ m)) x₀ := by
  have hlam : ∀ m : Fin 2, viscosityRatio (μ m) μ₀ = 1 := fun m ↦ by
    rw [viscosityRatio_def, hmatched m, div_self hμ₀.ne']
  simp only [isTwoDropBieSolution_iff]
  refine forall₂_congr fun b x₀ ↦ forall_congr' fun _ ↦ ?_
  rw [twoDropBieRhs_eq_stokesLayer_self_add_cross hμ₀.ne' D μ γ u b x₀, hlam b, hlam (1 - b)]
  simp only [sub_self, mul_zero, zero_smul, add_zero, one_add_one_eq_two]
  have hsum : stokesSingleLayer (D b).measure (interfacialForceJump (D b) (γ b)) x₀ +
      stokesSingleLayer (D (1 - b)).measure (interfacialForceJump (D (1 - b)) (γ (1 - b))) x₀ =
      ∑ m : Fin 2, stokesSingleLayer (D m).measure (interfacialForceJump (D m) (γ m)) x₀ := by
    rw [Fin.sum_univ_two]; fin_cases b <;> simp [add_comm]
  rw [← smul_add, hsum]
  have h12 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  have h12μ : (1 / 2 : ℝ) * -(2 / μ₀) = -(1 / μ₀) := by ring
  have h2μ : (2 : ℝ) * -(1 / μ₀) = -(2 / μ₀) := by ring
  constructor
  · intro h
    have h' := congrArg ((1 / 2 : ℝ) • ·) h
    rw [smul_smul, h12, one_smul] at h'
    rw [h', smul_smul, h12μ]
  · intro h
    have h' := congrArg ((2 : ℝ) • ·) h
    rw [h', smul_smul, h2μ]

/-- Self-surface singularity-subtraction equivalence on a sphere drop: at any boundary point
`x₀ ∈ D.surface`, `domainJumpChi D.interiorBall x₀ = 1 / 2` and the subtracted single- and
double-layer integrals at `y = x₀` coincide identically with the unsubtracted surface integrals. -/
theorem selfSurface_stokesLayer_eq_subtracted {D : SphereDrop} (hD : 0 < D.radius)
    {f q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn f D.surface) (hq : ContinuousOn q D.surface)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ D.surface) :
    domainJumpChi D.interiorBall x₀ = 1 / 2 ∧
      stokesSingleLayerSubtracted D.measure D.normal f x₀ x₀ =
        stokesSingleLayer D.measure f x₀ ∧
      stokesDoubleLayerSubtracted D.measure D.interiorBall D.normal q x₀ x₀ =
        stokesDoubleLayer D.measure D.normal q x₀ := by
  have hx₀_eq : ‖x₀ - D.center‖ = D.radius := by
    rwa [SphereDrop.surface_def, mem_sphere, dist_eq_norm] at hx₀
  have hm : D.measure = sphereSurfaceMeasure D.center D.radius := SphereDrop.measure_def D
  have hb : D.interiorBall = Metric.ball D.center D.radius := SphereDrop.interiorBall_def D
  have hn : D.normal = sphereOutwardNormal D.center D.radius := funext (SphereDrop.normal_def D)
  have hs : D.surface = Metric.sphere D.center D.radius := SphereDrop.surface_def D
  refine ⟨?_, ?_, ?_⟩
  · rw [hb]; exact domainJumpChi_ball_of_eq hD hx₀_eq
  · rw [hm, hn]; exact stokesSingleLayerSubtracted_sphere_eq D.center hD (hs ▸ hf) x₀ x₀
  · rw [hm, hb, hn]; exact stokesDoubleLayerSubtracted_sphere_eq D.center hD (hs ▸ hq) x₀ x₀

/-- Cross-surface singularity-subtraction equivalence on strictly separated drops: for `b ≠ m` and
`x₀ ∈ (D b).surface`, `x₀ ∉ (D m).surface`, and the cross-surface single- and double-layer integrals
equal their subtracted counterparts unconditionally. -/
theorem crossSurface_stokesLayer_eq_subtracted {D : Fin 2 → SphereDrop}
    (hD_pos : ∀ m : Fin 2, 0 < (D m).radius)
    (hsep : (D 0).radius + (D 1).radius < ‖(D 1).center - (D 0).center‖)
    {b m : Fin 2} (hbm : b ≠ m) {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ (D b).surface)
    {f q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn f (D m).surface) (hq : ContinuousOn q (D m).surface)
    (x₀' : EuclideanSpace ℝ (Fin 3)) :
    x₀ ∉ (D m).surface ∧
      stokesSingleLayerSubtracted (D m).measure (D m).normal f x₀' x₀ =
        stokesSingleLayer (D m).measure f x₀ ∧
      stokesDoubleLayerSubtracted (D m).measure (D m).interiorBall (D m).normal q x₀' x₀ =
        stokesDoubleLayer (D m).measure (D m).normal q x₀ := by
  have hx₀_not : x₀ ∉ (D m).surface := fun hxm ↦ by
    have hdisj : Disjoint (D b).closedRegion (D m).closedRegion := by
      fin_cases b <;> fin_cases m
      · exact (hbm rfl).elim
      · exact disjoint_closedRegion_of_centers_gt hsep
      · exact (disjoint_closedRegion_of_centers_gt hsep).symm
      · exact (hbm rfl).elim
    have h1 : x₀ ∈ (D b).closedRegion := by
      rw [SphereDrop.surface_def, mem_sphere] at hx₀
      rw [SphereDrop.closedRegion_def, mem_closedBall]; exact hx₀.le
    have h2 : x₀ ∈ (D m).closedRegion := by
      rw [SphereDrop.surface_def, mem_sphere] at hxm
      rw [SphereDrop.closedRegion_def, mem_closedBall]; exact hxm.le
    exact Set.disjoint_left.mp hdisj h1 h2
  refine ⟨hx₀_not, ?_, ?_⟩
  · have hm : (D m).measure = sphereSurfaceMeasure (D m).center (D m).radius :=
      SphereDrop.measure_def (D m)
    have hn : (D m).normal = sphereOutwardNormal (D m).center (D m).radius :=
      funext (SphereDrop.normal_def (D m))
    have hs : (D m).surface = Metric.sphere (D m).center (D m).radius :=
      SphereDrop.surface_def (D m)
    rw [hm, hn]
    exact stokesSingleLayerSubtracted_sphere_eq (D m).center (hD_pos m) (hs ▸ hf) x₀' x₀
  · have hm : (D m).measure = sphereSurfaceMeasure (D m).center (D m).radius :=
      SphereDrop.measure_def (D m)
    have hb : (D m).interiorBall = Metric.ball (D m).center (D m).radius :=
      SphereDrop.interiorBall_def (D m)
    have hn : (D m).normal = sphereOutwardNormal (D m).center (D m).radius :=
      funext (SphereDrop.normal_def (D m))
    have hs : (D m).surface = Metric.sphere (D m).center (D m).radius :=
      SphereDrop.surface_def (D m)
    rw [hm, hb, hn]
    exact stokesDoubleLayerSubtracted_sphere_eq (D m).center (hD_pos m) (hs ▸ hq) x₀' x₀

/-- Full four-integral hybrid discrete two-drop BIE right-hand-side operator combining fifth-order
on-surface localized KITC (`locSharpKitcSingleLayer` and `locSharpKitcDoubleLayer` with `δ = 3 h`
and `b = 0`) on the self-surface `b` with three-parameter extrapolated localized KITC
(`locExtrapKitcSingleLayer` and `locExtrapKitcDoubleLayer` with `θ = 0.6` and
`defaultExtrapRatios`) on the cross-surface `1 - b`. -/
def hybridTwoDropOperator (μ₀ : ℝ) (D : Fin 2 → SphereDrop) (μ : Fin 2 → ℝ)
    (γ : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) (p : ℕ) (h : ℝ)
    (T : Fin 2 → OctreeCluster) (w : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (b : Fin 2) (x₀ xCross : EuclideanSpace ℝ (Fin 3)) (bSigned : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let selfSL := locSharpKitcSingleLayer optimalMacTheta p (3 * h)
    (T b) (w b) (D b).normal (interfacialForceJump (D b) (γ b)) x₀ x₀
  let selfDL := locSharpKitcDoubleLayer optimalMacTheta p (3 * h)
    (T b) (D b).interiorBall (w b) (D b).normal u x₀ 0 x₀
  let crossSL := locExtrapKitcSingleLayer optimalMacTheta p bSigned h
    defaultExtrapRatios (T (1 - b)) (w (1 - b)) (D (1 - b)).normal
    (interfacialForceJump (D (1 - b)) (γ (1 - b))) xCross x₀
  let crossDL := locExtrapKitcDoubleLayer optimalMacTheta p bSigned h
    defaultExtrapRatios (T (1 - b)) (D (1 - b)).interiorBall (w (1 - b))
    (D (1 - b)).normal u xCross x₀
  (-(2 / μ₀) • (selfSL + crossSL)) +
    ((2 * (viscosityRatio (μ b) μ₀ - 1)) • selfDL +
      (2 * (viscosityRatio (μ (1 - b)) μ₀ - 1)) • crossDL)

theorem hybridTwoDropOperator_def (μ₀ : ℝ) (D : Fin 2 → SphereDrop) (μ : Fin 2 → ℝ)
    (γ : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) (p : ℕ) (h : ℝ)
    (T : Fin 2 → OctreeCluster) (w : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (b : Fin 2) (x₀ xCross : EuclideanSpace ℝ (Fin 3)) (bSigned : ℝ) :
    hybridTwoDropOperator μ₀ D μ γ p h T w u b x₀ xCross bSigned =
      (-(2 / μ₀) •
          (locSharpKitcSingleLayer optimalMacTheta p (3 * h)
              (T b) (w b) (D b).normal (interfacialForceJump (D b) (γ b)) x₀ x₀ +
            locExtrapKitcSingleLayer optimalMacTheta p bSigned h defaultExtrapRatios
              (T (1 - b)) (w (1 - b)) (D (1 - b)).normal
              (interfacialForceJump (D (1 - b)) (γ (1 - b))) xCross x₀)) +
        ((2 * (viscosityRatio (μ b) μ₀ - 1)) •
            locSharpKitcDoubleLayer optimalMacTheta p (3 * h)
              (T b) (D b).interiorBall (w b) (D b).normal u x₀ 0 x₀ +
          (2 * (viscosityRatio (μ (1 - b)) μ₀ - 1)) •
            locExtrapKitcDoubleLayer optimalMacTheta p bSigned h defaultExtrapRatios
              (T (1 - b)) (D (1 - b)).interiorBall (w (1 - b)) (D (1 - b)).normal u
              xCross x₀) := rfl

/-- Matched-viscosity reduction of `hybridTwoDropOperator`: when `μ m = μ₀` (`μ₀ ≠ 0`), both
self-surface and cross-surface localized KITC stresslet evaluators vanish identically. -/
theorem hybridTwoDropOperator_matched_viscosity {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0)
    (D : Fin 2 → SphereDrop) (μ : Fin 2 → ℝ) (hmatched : ∀ m : Fin 2, μ m = μ₀)
    (γ : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) (p : ℕ) (h : ℝ)
    (T : Fin 2 → OctreeCluster) (w : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (b : Fin 2) (x₀ xCross : EuclideanSpace ℝ (Fin 3)) (bSigned : ℝ) :
    hybridTwoDropOperator μ₀ D μ γ p h T w u b x₀ xCross bSigned =
      -(2 / μ₀) •
        (locSharpKitcSingleLayer optimalMacTheta p (3 * h)
            (T b) (w b) (D b).normal (interfacialForceJump (D b) (γ b)) x₀ x₀ +
          locExtrapKitcSingleLayer optimalMacTheta p bSigned h defaultExtrapRatios
            (T (1 - b)) (w (1 - b)) (D (1 - b)).normal
            (interfacialForceJump (D (1 - b)) (γ (1 - b))) xCross x₀) := by
  rw [hybridTwoDropOperator_def, viscosityRatio_def, viscosityRatio_def, hmatched b,
    hmatched (1 - b), div_self hμ₀, sub_self, mul_zero, zero_smul, zero_smul, add_zero, add_zero]

/-- **End-to-end error decomposition for `hybridTwoDropOperator` against `twoDropBieRhs`.**
Bounds the discrepancy between the four-integral localized KITC hybrid operator and the exact
continuous two-surface Stokes BIE right-hand side by the weighted sum of the four KITC far-field
interpolation and regularized/extrapolated quadrature errors across the self-surface `b` and
cross-surface `1 - b`. -/
theorem norm_hybridTwoDropOperator_sub_twoDropBieRhs_le {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0)
    {D : Fin 2 → SphereDrop} (hD : ∀ m, 0 < (D m).radius)
    (μ : Fin 2 → ℝ) (γ : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : ∀ m, ContinuousOn (interfacialForceJump (D m) (γ m)) (D m).surface)
    (p : ℕ) {h : ℝ} (hh : 0 < h)
    {T : Fin 2 → OctreeCluster} (hT : ∀ m, (T m).IsOctreePartition)
    (w : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ m, ContinuousOn u (D m).surface)
    (b : Fin 2) (x₀ xCross : EuclideanSpace ℝ (Fin 3)) (bSigned : ℝ)
    (hxCross : x₀ = xCross + bSigned • (D (1 - b)).normal xCross)
    (hfarSelf : ∀ bc ∈ (T b).farClusters optimalMacTheta x₀, ∀ x ∈ bc.2,
      6 * (3 * h) < ‖x₀ - x‖)
    (hfarCross : ∀ bc ∈ (T (1 - b)).farClusters optimalMacTheta x₀, ∀ x ∈ bc.2,
      6 * (defaultExtrapRatios 2 * h) < ‖x₀ - x‖) :
    let fSelf := interfacialForceJump (D b) (γ b)
    let fCross := interfacialForceJump (D (1 - b)) (γ (1 - b))
    ‖hybridTwoDropOperator μ₀ D μ γ p h T w u b x₀ xCross bSigned -
        twoDropBieRhs μ₀ D μ γ u x₀‖ ≤
      |2 / μ₀| *
        ((‖kitcFarSingleLayerSum optimalMacTheta p (T b) (w b) (D b).normal fSelf x₀ x₀ -
              exactFarClusterSingleLayerSum optimalMacTheta (T b) (w b)
                (D b).normal fSelf x₀ x₀‖ +
            ‖locSharpRegSingleLayerSum (3 * h) (T b).allPoints (w b)
                (D b).normal fSelf x₀ x₀ -
              stokesSingleLayerSubtracted (D b).measure (D b).normal fSelf x₀ x₀‖) +
          (‖kitcFarSingleLayerSum optimalMacTheta p (T (1 - b)) (w (1 - b))
                (D (1 - b)).normal fCross xCross x₀ -
              exactFarClusterSingleLayerSum optimalMacTheta (T (1 - b)) (w (1 - b))
                (D (1 - b)).normal fCross xCross x₀‖ +
            ‖extrapolate3 bSigned h defaultExtrapRatios
                (fun m ↦ locRegSingleLayerSum (defaultExtrapRatios m * h)
                  (T (1 - b)).allPoints (w (1 - b)) (D (1 - b)).normal fCross xCross x₀) -
              stokesSingleLayerSubtracted (D (1 - b)).measure
                (D (1 - b)).normal fCross xCross x₀‖)) +
      |2 * (viscosityRatio (μ b) μ₀ - 1)| *
        (‖kitcFarDoubleLayerSum optimalMacTheta p (T b) (D b).interiorBall (w b)
              (D b).normal u x₀ x₀ -
            exactFarClusterDoubleLayerSum optimalMacTheta (T b) (D b).interiorBall (w b)
              (D b).normal u x₀ x₀‖ +
          ‖locSharpRegDoubleLayerSum (3 * h) (T b).allPoints (D b).interiorBall (w b)
              (D b).normal u x₀ 0 x₀ -
            stokesDoubleLayerSubtracted (D b).measure (D b).interiorBall
              (D b).normal u x₀ x₀‖) +
      |2 * (viscosityRatio (μ (1 - b)) μ₀ - 1)| *
        (‖kitcFarDoubleLayerSum optimalMacTheta p (T (1 - b)) (D (1 - b)).interiorBall
              (w (1 - b)) (D (1 - b)).normal u xCross x₀ -
            exactFarClusterDoubleLayerSum optimalMacTheta (T (1 - b))
              (D (1 - b)).interiorBall (w (1 - b)) (D (1 - b)).normal u xCross x₀‖ +
          ‖extrapolate3 bSigned h defaultExtrapRatios
              (fun m ↦ locRegDoubleLayerSum (defaultExtrapRatios m * h)
                (T (1 - b)).allPoints (D (1 - b)).interiorBall (w (1 - b))
                (D (1 - b)).normal u xCross bSigned x₀) -
            stokesDoubleLayerSubtracted (D (1 - b)).measure (D (1 - b)).interiorBall
              (D (1 - b)).normal u xCross x₀‖) := by
  intro fSelf fCross
  have h3h : 0 < 3 * h := by positivity
  have hρ0 : 0 < defaultExtrapRatios 0 := by rw [defaultExtrapRatios_zero]; norm_num
  have hρ01 : defaultExtrapRatios 0 < defaultExtrapRatios 1 := by
    rw [defaultExtrapRatios_zero, defaultExtrapRatios_one]; norm_num
  have hρ12 : defaultExtrapRatios 1 < defaultExtrapRatios 2 := by
    rw [defaultExtrapRatios_one, defaultExtrapRatios_two]; norm_num
  have hxSelf : x₀ = x₀ + (0 : ℝ) • sphereOutwardNormal (D b).center (D b).radius x₀ := by simp
  have hSelfSL := norm_locSharpKitcSingleLayer_sub_sphere_le optimalMacTheta p h3h (hT b) (w b)
    (hD b) (hf b) x₀ x₀ hfarSelf
  have hCrossSL := norm_locExtrapKitcSingleLayer_sub_sphere_le optimalMacTheta p bSigned hh hρ0
    hρ01 hρ12 (hT (1 - b)) (w (1 - b)) (hD (1 - b)) (hf (1 - b)) xCross x₀ hfarCross
  have hSelfDL := norm_locSharpKitcDoubleLayer_sub_sphere_le optimalMacTheta p 0 h3h (hT b) (w b)
    (hD b) (hu b) x₀ hxSelf hfarSelf
  have hCrossDL := norm_locExtrapKitcDoubleLayer_sub_sphere_le optimalMacTheta p bSigned hh hρ0
    hρ01 hρ12 (hT (1 - b)) (w (1 - b)) (hD (1 - b)) (hu (1 - b)) xCross hxCross hfarCross
  let dSelfSL := locSharpKitcSingleLayer optimalMacTheta p (3 * h) (T b) (w b)
      (D b).normal fSelf x₀ x₀ - stokesSingleLayer (D b).measure fSelf x₀
  let dCrossSL := locExtrapKitcSingleLayer optimalMacTheta p bSigned h defaultExtrapRatios
      (T (1 - b)) (w (1 - b)) (D (1 - b)).normal fCross xCross x₀ -
      stokesSingleLayer (D (1 - b)).measure fCross x₀
  let dSelfDL := locSharpKitcDoubleLayer optimalMacTheta p (3 * h) (T b) (D b).interiorBall
      (w b) (D b).normal u x₀ 0 x₀ - stokesDoubleLayer (D b).measure (D b).normal u x₀
  let dCrossDL := locExtrapKitcDoubleLayer optimalMacTheta p bSigned h defaultExtrapRatios
      (T (1 - b)) (D (1 - b)).interiorBall (w (1 - b)) (D (1 - b)).normal u xCross x₀ -
      stokesDoubleLayer (D (1 - b)).measure (D (1 - b)).normal u x₀
  have hsplit : hybridTwoDropOperator μ₀ D μ γ p h T w u b x₀ xCross bSigned -
      twoDropBieRhs μ₀ D μ γ u x₀ =
      (-(2 / μ₀) • (dSelfSL + dCrossSL)) +
        ((2 * (viscosityRatio (μ b) μ₀ - 1)) • dSelfDL +
          (2 * (viscosityRatio (μ (1 - b)) μ₀ - 1)) • dCrossDL) := by
    rw [hybridTwoDropOperator_def, twoDropBieRhs_eq_stokesLayer_self_add_cross hμ₀ D μ γ u b x₀]
    dsimp only [dSelfSL, dCrossSL, dSelfDL, dCrossDL, fSelf, fCross]
    module
  rw [hsplit]
  calc ‖(-(2 / μ₀) • (dSelfSL + dCrossSL)) +
          ((2 * (viscosityRatio (μ b) μ₀ - 1)) • dSelfDL +
            (2 * (viscosityRatio (μ (1 - b)) μ₀ - 1)) • dCrossDL)‖
      ≤ ‖-(2 / μ₀) • (dSelfSL + dCrossSL)‖ +
          ‖(2 * (viscosityRatio (μ b) μ₀ - 1)) • dSelfDL +
            (2 * (viscosityRatio (μ (1 - b)) μ₀ - 1)) • dCrossDL‖ := norm_add_le _ _
    _ ≤ |2 / μ₀| * (‖dSelfSL‖ + ‖dCrossSL‖) +
          (|2 * (viscosityRatio (μ b) μ₀ - 1)| * ‖dSelfDL‖ +
            |2 * (viscosityRatio (μ (1 - b)) μ₀ - 1)| * ‖dCrossDL‖) := by
        refine add_le_add ?_ ((norm_add_le _ _).trans ?_)
        · rw [norm_smul, norm_neg, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
        · simp only [norm_smul, Real.norm_eq_abs]; exact le_rfl
    _ = |2 / μ₀| * (‖dSelfSL‖ + ‖dCrossSL‖) +
          |2 * (viscosityRatio (μ b) μ₀ - 1)| * ‖dSelfDL‖ +
          |2 * (viscosityRatio (μ (1 - b)) μ₀ - 1)| * ‖dCrossDL‖ := by ring
    _ ≤ _ := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left (add_le_add hSelfSL hCrossSL) (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_left hSelfDL (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_left hCrossDL (abs_nonneg _)

/-- Grid-refinement difference $e_h(x) = u_h(x) - u_{h/2}(x)$. -/
def gridRefinementError (u_h u_half : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  u_h x - u_half x

theorem gridRefinementError_def (u_h u_half : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    gridRefinementError u_h u_half x = u_h x - u_half x := rfl

/-- Empirical order of convergence $\log_2(\|e_{2h}\| / \|e_h\|) =
\ln(\mathrm{errCoarse} / \mathrm{errFine}) / \ln 2$. -/
def empiricalOrder (errCoarse errFine : ℝ) : ℝ :=
  Real.log (errCoarse / errFine) / Real.log 2

theorem empiricalOrder_def (errCoarse errFine : ℝ) :
    empiricalOrder errCoarse errFine = Real.log (errCoarse / errFine) / Real.log 2 := rfl

/-- Exact recovery of exponent $q$ by `empiricalOrder` on pure power-law errors $C h^q$. -/
theorem empiricalOrder_exact_power {C h : ℝ} (hC : 0 < C) (hh : 0 < h) (q : ℝ) :
    empiricalOrder (C * (2 * h) ^ q) (C * h ^ q) = q := by
  have hrat : (C * (2 * h) ^ q) / (C * h ^ q) = (2 : ℝ) ^ q := by
    rw [Real.mul_rpow (by norm_num) hh.le]
    have hhq : h ^ q ≠ 0 := (Real.rpow_pos_of_pos hh q).ne'
    field_simp [hC.ne', hhq]
  rw [empiricalOrder_def, hrat, Real.log_rpow (by norm_num), mul_div_cancel_right₀ _
    (Real.log_pos (by norm_num)).ne']

/-- Fifth-order grid-refinement error transfer for `discreteMaxError`: if $\|u_h - u\|_\infty \le
C h^5$ and $\|u_{h/2} - u\|_\infty \le C (h/2)^5$, then $\|u_h - u_{h/2}\|_\infty \le
\frac{33}{32} C h^5$. -/
theorem discreteMaxError_gridRefinementError_le (Y : Finset (EuclideanSpace ℝ (Fin 3)))
    (hY : Y.Nonempty) (u_h u_half u_exact : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {C h : ℝ}
    (hh1 : discreteMaxError Y hY (fun x ↦ u_h x - u_exact x) ≤ C * h ^ 5)
    (hh2 : discreteMaxError Y hY (fun x ↦ u_half x - u_exact x) ≤ C * (h / 2) ^ 5) :
    discreteMaxError Y hY (gridRefinementError u_h u_half) ≤ (33 / 32 : ℝ) * C * h ^ 5 := by
  have hrew : gridRefinementError u_h u_half =
      fun x ↦ (u_h x - u_exact x) + (u_exact x - u_half x) := funext fun x ↦ by
    rw [gridRefinementError_def]; abel
  have hneg : discreteMaxError Y hY (fun x ↦ u_exact x - u_half x) =
      discreteMaxError Y hY (fun x ↦ u_half x - u_exact x) := by
    simp only [discreteMaxError_def, ← norm_neg (u_half _ - u_exact _), neg_sub]
  rw [hrew]
  calc discreteMaxError Y hY (fun x ↦ (u_h x - u_exact x) + (u_exact x - u_half x))
      ≤ discreteMaxError Y hY (fun x ↦ u_h x - u_exact x) +
          discreteMaxError Y hY (fun x ↦ u_exact x - u_half x) :=
        discreteMaxError_add_le Y hY _ _
    _ ≤ C * h ^ 5 + C * (h / 2) ^ 5 := by rw [hneg]; exact add_le_add hh1 hh2
    _ = (33 / 32 : ℝ) * C * h ^ 5 := by ring

/-- Fifth-order grid-refinement error transfer for `discreteRmsL2Error`. -/
theorem discreteRmsL2Error_gridRefinementError_le (Y : Finset (EuclideanSpace ℝ (Fin 3)))
    (u_h u_half u_exact : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {C h : ℝ}
    (hh1 : discreteRmsL2Error Y (fun x ↦ u_h x - u_exact x) ≤ C * h ^ 5)
    (hh2 : discreteRmsL2Error Y (fun x ↦ u_half x - u_exact x) ≤ C * (h / 2) ^ 5) :
    discreteRmsL2Error Y (gridRefinementError u_h u_half) ≤ (33 / 32 : ℝ) * C * h ^ 5 := by
  have hrew : gridRefinementError u_h u_half =
      fun x ↦ (u_h x - u_exact x) + (u_exact x - u_half x) := funext fun x ↦ by
    rw [gridRefinementError_def]; abel
  have hneg : discreteRmsL2Error Y (fun x ↦ u_exact x - u_half x) =
      discreteRmsL2Error Y (fun x ↦ u_half x - u_exact x) := by
    simp only [discreteRmsL2Error_def, ← norm_neg (u_half _ - u_exact _), neg_sub]
  rw [hrew]
  calc discreteRmsL2Error Y (fun x ↦ (u_h x - u_exact x) + (u_exact x - u_half x))
      ≤ discreteRmsL2Error Y (fun x ↦ u_h x - u_exact x) +
          discreteRmsL2Error Y (fun x ↦ u_exact x - u_half x) :=
        discreteRmsL2Error_add_le Y _ _
    _ ≤ C * h ^ 5 + C * (h / 2) ^ 5 := by rw [hneg]; exact add_le_add hh1 hh2
    _ = (33 / 32 : ℝ) * C * h ^ 5 := by ring

/-! ### Section 2: Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Canonical sphere point in octant `o : Fin 3 → Bool` with coordinates $\pm 1 / \sqrt{3}$. -/
def sphereOctantPoint (o : Fin 3 → Bool) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun d ↦ if o d then 1 / Real.sqrt 3 else -(1 / Real.sqrt 3)

theorem sphereOctantPoint_def (o : Fin 3 → Bool) :
    sphereOctantPoint o =
      WithLp.toLp 2 fun d ↦ if o d then 1 / Real.sqrt 3 else -(1 / Real.sqrt 3) := rfl

@[simp, grind =]
theorem sphereOctantPoint_apply (o : Fin 3 → Bool) (d : Fin 3) :
    sphereOctantPoint o d = if o d then 1 / Real.sqrt 3 else -(1 / Real.sqrt 3) := rfl

/-- Every octant sample `sphereOctantPoint o` lies on the unit sphere `dropOne.surface`. -/
theorem sphereOctantPoint_mem_dropOne_surface (o : Fin 3 → Bool) :
    sphereOctantPoint o ∈ dropOne.surface := by
  rw [SphereDrop.surface_def, mem_sphere, dist_eq_norm, dropOne_def, sub_zero]
  have hsq : ‖sphereOctantPoint o‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hc : ∀ d : Fin 3, sphereOctantPoint o d ^ 2 = (1 / 3 : ℝ) := fun d ↦ by
      rw [sphereOctantPoint_apply]
      cases o d <;> simp
    simp only [hc]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- `sphereOctantPoint o` belongs to its corresponding octant subbox
`unitCubeBox3.octantChild o`. -/
theorem sphereOctantPoint_mem_octantChild (o : Fin 3 → Bool) :
    sphereOctantPoint o ∈ (unitCubeBox3.octantChild o).memSet := by
  rw [AxisBox3.mem_memSet_iff]
  intro d
  have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hinv_pos : 0 < 1 / Real.sqrt 3 := by positivity
  have hinv_le : 1 / Real.sqrt 3 ≤ 1 := (div_le_one (by positivity)).mpr hs3
  rw [AxisBox3.octantChild_lower, AxisBox3.octantChild_upper, unitCubeBox3_center,
    PiLp.zero_apply, unitCubeBox3_def, sphereOctantPoint_apply]
  cases ho : o d <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

/-- Distinct octant indices yield distinct points `sphereOctantPoint o`. -/
theorem injective_sphereOctantPoint : Function.Injective sphereOctantPoint := by
  intro o₁ o₂ h; funext d
  have hd := congr_arg (fun v : Vec3 ↦ v d) h
  rw [sphereOctantPoint_apply, sphereOctantPoint_apply] at hd
  have hpos : (0 : ℝ) < (Real.sqrt 3)⁻¹ := by positivity
  cases ho₁ : o₁ d <;> cases ho₂ : o₂ d <;> simp [ho₁, ho₂] at hd ⊢ <;> linarith

/-- Concrete two-level octree witness on `unitCubeBox3` subdividing into the eight octants
`unitCubeBox3.octantChild o`, each leaf holding the sphere point `sphereOctantPoint o`. -/
def sphereOctreeWitness : OctreeCluster :=
  OctreeCluster.node unitCubeBox3 fun o ↦
    OctreeCluster.leaf (unitCubeBox3.octantChild o) {sphereOctantPoint o}

theorem sphereOctreeWitness_def :
    sphereOctreeWitness = OctreeCluster.node unitCubeBox3 fun o ↦
      OctreeCluster.leaf (unitCubeBox3.octantChild o) {sphereOctantPoint o} := rfl

/-- `sphereOctreeWitness` is a valid octree partition satisfying `HasBoundedLeaves` under
`optimalLeafCap 0`, with all source points lying on `dropOne.surface`. -/
theorem sphereOctreeWitness_valid :
    sphereOctreeWitness.IsOctreePartition ∧
      sphereOctreeWitness.HasBoundedLeaves (optimalLeafCap 0) ∧
      ∀ x ∈ sphereOctreeWitness.allPoints, x ∈ dropOne.surface := by
  classical
  rw [sphereOctreeWitness_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [OctreeCluster.isOctreePartition_node]
    refine ⟨isNonDegenerate_unitCubeBox3, fun _ ↦ OctreeCluster.box_leaf _ _, ?_, fun o ↦ ?_⟩
    · intro o₁ o₂ hne
      simp only [OctreeCluster.allPoints_leaf, Finset.disjoint_singleton]
      exact fun h ↦ hne (injective_sphereOctantPoint h)
    · rw [OctreeCluster.isOctreePartition_leaf]
      exact ⟨isNonDegenerate_unitCubeBox3.octantChild o, fun x hx ↦
        Finset.mem_singleton.mp hx ▸ sphereOctantPoint_mem_octantChild o⟩
  · rw [OctreeCluster.hasBoundedLeaves_node]
    intro o; rw [OctreeCluster.hasBoundedLeaves_leaf, Finset.card_singleton, optimalLeafCap_zero]
    omega
  · intro x hx
    rw [OctreeCluster.allPoints_node] at hx
    rcases Finset.mem_biUnion.mp hx with ⟨o, _, hxo⟩
    rw [OctreeCluster.allPoints_leaf, Finset.mem_singleton] at hxo
    exact hxo ▸ sphereOctantPoint_mem_dropOne_surface o

/-- Near-surface exterior evaluation target `(5/4, 0, 0)` at signed distance `b = 1/4` from
`x₀ = (1, 0, 0)` along `dropOne.normal x₀`. -/
def nearSphereTarget : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(5 / 4 : ℝ), 0, 0]

theorem nearSphereTarget_def : nearSphereTarget = WithLp.toLp 2 ![(5 / 4 : ℝ), 0, 0] := rfl

private lemma list_sum_eq_zero_of_forall_eq_zero :
    ∀ (l : List ℝ), (∀ r ∈ l, r = 0) → l.sum = 0
  | [], _ => rfl
  | a :: l, h => by
    rw [List.sum_cons, h a List.mem_cons_self, zero_add]
    exact list_sum_eq_zero_of_forall_eq_zero l fun b hb ↦ h b (List.mem_cons_of_mem a hb)

private lemma farClusters_sphereOctreeWitness_ne_nil {θ : ℝ} {y : Vec3}
    (hroot : ¬ macAccepted θ y unitCubeBox3) {o₀ : Fin 3 → Bool}
    (ho₀ : macAccepted θ y (unitCubeBox3.octantChild o₀)) :
    sphereOctreeWitness.farClusters θ y ≠ [] := by
  intro hemp
  let pF := sphereOctantPoint o₀
  let φ : Vec3 → ℝ := fun x ↦ if x = pF then 1 else 0
  have hsum := sphereOctreeWitness.sum_allPoints_eq_farClusters_add_nearLeaves θ
    y φ sphereOctreeWitness_valid.1
  rw [hemp, List.map_nil, List.sum_nil, zero_add] at hsum
  have hpF_mem : pF ∈ sphereOctreeWitness.allPoints := by
    rw [sphereOctreeWitness_def, OctreeCluster.allPoints_node]
    exact Finset.mem_biUnion.mpr ⟨o₀, Finset.mem_univ _, by simp [pF]⟩
  have hlhs : 1 ≤ ∑ x ∈ sphereOctreeWitness.allPoints, φ x := by
    have hge := Finset.single_le_sum (f := φ) (fun x _ ↦ by dsimp [φ]; split_ifs <;> norm_num)
      hpF_mem
    simpa [φ] using hge
  have hrhs_mem : ∀ r ∈ (sphereOctreeWitness.nearLeaves θ y).map
      (fun bc ↦ ∑ x ∈ bc.2, φ x), r = 0 := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨bc, hbc, rfl⟩
    rw [sphereOctreeWitness_def, OctreeCluster.nearLeaves_node, ite_eq_right hroot] at hbc
    rcases List.mem_flatMap.mp hbc with ⟨o, _, hbco⟩
    rw [OctreeCluster.nearLeaves_leaf] at hbco
    split_ifs at hbco with hmac_o
    · simp at hbco
    · rw [List.mem_singleton.mp hbco]
      have hne : o ≠ o₀ := fun heq ↦ hmac_o (heq ▸ ho₀)
      have hpne : pF ≠ sphereOctantPoint o :=
        fun hpeq ↦ hne (injective_sphereOctantPoint hpeq.symm)
      simp [φ, hpne]
  have hrhs : ((sphereOctreeWitness.nearLeaves θ y).map fun bc ↦ ∑ x ∈ bc.2, φ x).sum = 0 :=
    list_sum_eq_zero_of_forall_eq_zero _ hrhs_mem
  linarith

private lemma nearLeaves_sphereOctreeWitness_ne_nil {θ : ℝ} {y : Vec3}
    (hroot : ¬ macAccepted θ y unitCubeBox3) {o₀ : Fin 3 → Bool}
    (ho₀ : ¬ macAccepted θ y (unitCubeBox3.octantChild o₀)) :
    sphereOctreeWitness.nearLeaves θ y ≠ [] := by
  intro hemp
  let pT := sphereOctantPoint o₀
  let φ : Vec3 → ℝ := fun x ↦ if x = pT then 1 else 0
  have hsum := sphereOctreeWitness.sum_allPoints_eq_farClusters_add_nearLeaves θ
    y φ sphereOctreeWitness_valid.1
  rw [hemp, List.map_nil, List.sum_nil, add_zero] at hsum
  have hpT_mem : pT ∈ sphereOctreeWitness.allPoints := by
    rw [sphereOctreeWitness_def, OctreeCluster.allPoints_node]
    exact Finset.mem_biUnion.mpr ⟨o₀, Finset.mem_univ _, by simp [pT]⟩
  have hlhs : 1 ≤ ∑ x ∈ sphereOctreeWitness.allPoints, φ x := by
    have hge := Finset.single_le_sum (f := φ) (fun x _ ↦ by dsimp [φ]; split_ifs <;> norm_num)
      hpT_mem
    simpa [φ] using hge
  have hrhs_mem : ∀ r ∈ (sphereOctreeWitness.farClusters θ y).map
      (fun bc ↦ ∑ x ∈ bc.2, φ x), r = 0 := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨bc, hbc, rfl⟩
    rw [sphereOctreeWitness_def, OctreeCluster.farClusters_node, ite_eq_right hroot] at hbc
    rcases List.mem_flatMap.mp hbc with ⟨o, _, hbco⟩
    rw [OctreeCluster.farClusters_leaf] at hbco
    split_ifs at hbco with hmac_o
    · rw [List.mem_singleton.mp hbco]
      have hne : o ≠ o₀ := fun heq ↦ ho₀ (heq ▸ hmac_o)
      have hpne : pT ≠ sphereOctantPoint o :=
        fun hpeq ↦ hne (injective_sphereOctantPoint hpeq.symm)
      simp [φ, hpne]
    · simp at hbco
  have hrhs : ((sphereOctreeWitness.farClusters θ y).map fun bc ↦ ∑ x ∈ bc.2, φ x).sum = 0 :=
    list_sum_eq_zero_of_forall_eq_zero _ hrhs_mem
  linarith

private lemma axialTarget_sphereOctreeWitness_mac {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 5 / 4) :
    let y : Vec3 := WithLp.toLp 2 ![c, 0, 0]
    sphereOctreeWitness.farClusters optimalMacTheta y ≠ [] ∧
      sphereOctreeWitness.nearLeaves optimalMacTheta y ≠ [] ∧
      ∀ bc ∈ sphereOctreeWitness.farClusters optimalMacTheta y, ∀ x ∈ bc.2, 1 < ‖y - x‖ := by
  intro y
  have hθ : optimalMacTheta = 3 / 5 := optimalMacTheta_def
  have hroot : ¬ macAccepted optimalMacTheta y unitCubeBox3 := by
    intro hmac
    have hrad := radius_le_mul_norm_of_macAccepted hmac
    rw [unitCubeBox3_radius, unitCubeBox3_center, sub_zero, hθ] at hrad
    have hsq : (Real.sqrt 3) ^ 2 ≤ ((3 / 5 : ℝ) * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hrad 2
    have hynorm : ‖y‖ ^ 2 = c ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [y]
    rw [Real.sq_sqrt (by norm_num), mul_pow, hynorm] at hsq
    nlinarith
  have hchild_false :
      macAccepted optimalMacTheta y (unitCubeBox3.octantChild (fun _ ↦ false)) := by
    have hrad : (unitCubeBox3.octantChild (fun _ ↦ false)).radius = Real.sqrt 3 / 2 := by
      rw [AxisBox3.radius_octantChild, unitCubeBox3_radius]
    have hdist_sq : ‖y - (unitCubeBox3.octantChild (fun _ ↦ false)).center‖ ^ 2 =
        (c + 1 / 2) ^ 2 + 1 / 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [PiLp.sub_apply, y, unitCubeBox3_def]
      ring
    have hdist_gt : (3 / 2 : ℝ) < ‖y - (unitCubeBox3.octantChild (fun _ ↦ false)).center‖ := by
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      rw [hdist_sq]; nlinarith
    have hrad_lt : (unitCubeBox3.octantChild (fun _ ↦ false)).radius < 9 / 10 := by
      rw [hrad]
      have h3 : Real.sqrt 3 < 9 / 5 := (Real.sqrt_lt' (by positivity)).mpr (by norm_num)
      linarith
    have hdist_pos : 0 < ‖y - (unitCubeBox3.octantChild (fun _ ↦ false)).center‖ :=
      lt_trans (by norm_num) hdist_gt
    rw [macAccepted_iff, div_le_iff₀ hdist_pos, hθ]
    exact ⟨hdist_pos, by nlinarith⟩
  have hchild_o0_true : ∀ o : Fin 3 → Bool, o 0 = true →
      ¬ macAccepted optimalMacTheta y (unitCubeBox3.octantChild o) := by
    intro o ho0 hmac
    have hrad := radius_le_mul_norm_of_macAccepted hmac
    rw [AxisBox3.radius_octantChild, unitCubeBox3_radius] at hrad
    have hdist_sq : ‖y - (unitCubeBox3.octantChild o).center‖ ^ 2 = (c - 1 / 2) ^ 2 + 1 / 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      cases ho1 : o 1 <;> cases ho2 : o 2 <;>
        simp [PiLp.sub_apply, y, unitCubeBox3_def, ho0, ho1, ho2] <;> ring
    have hsq : (Real.sqrt 3 / 2) ^ 2 ≤
        (optimalMacTheta * ‖y - (unitCubeBox3.octantChild o).center‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hrad 2
    rw [div_pow, Real.sq_sqrt (by norm_num), mul_pow, hdist_sq, hθ] at hsq
    nlinarith
  refine ⟨farClusters_sphereOctreeWitness_ne_nil hroot hchild_false,
    nearLeaves_sphereOctreeWitness_ne_nil hroot (hchild_o0_true (fun _ ↦ true) rfl), ?_⟩
  intro bc hbc x hx
  rw [sphereOctreeWitness_def, OctreeCluster.farClusters_node, ite_eq_right hroot] at hbc
  rcases List.mem_flatMap.mp hbc with ⟨o, _, hbco⟩
  rw [OctreeCluster.farClusters_leaf] at hbco
  split_ifs at hbco with hmac_o
  · rw [List.mem_singleton.mp hbco] at hx
    rw [Finset.mem_singleton.mp hx]
    have ho0_false : o 0 = false := by
      by_contra ho0_not
      exact hchild_o0_true o (Bool.eq_true_of_not_eq_false ho0_not) hmac_o
    have hcoord0 : 1 < y 0 - sphereOctantPoint o 0 := by
      rw [sphereOctantPoint_apply, ho0_false]
      simp only [y, Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte]
      have : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
      linarith
    have hle_norm : |y 0 - sphereOctantPoint o 0| ≤ ‖y - sphereOctantPoint o‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using
        PiLp.norm_apply_le (y - sphereOctantPoint o) 0
    linarith [le_trans (le_abs_self _) hle_norm]
  · simp at hbco

/-- **Joint intended-domain near-surface non-vacuity theorem.**
On the concrete 3D sphere `dropOne` and octree `sphereOctreeWitness`, at `nearSphereTarget =
(5/4, 0, 0)` with optimal MAC threshold `3/5`, grid spacing `1/64`, ratios `(3, 4, 5)`, degree `6`,
Beale–Ying–Wilson quadrature weights, and smooth density `interfacialForceJump dropOne
(dropSurfaceTension 0)`:
1. Both `farClusters` and `nearLeaves` are nonempty;
2. Every point in every MAC-accepted far cluster satisfies the strict $6 \rho_2 h$ far-field gap;
3. Both `norm_locExtrapKitcSingleLayer_sub_sphere_le` and
   `norm_locExtrapKitcDoubleLayer_sub_sphere_le` instantiate unconditionally. -/
theorem sphereOctreeWitness_benchmark_valid :
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
    let b : ℝ := 1 / 4
    let θ : ℝ := optimalMacTheta
    let h : ℝ := dyadicGridSpacing 0
    let ρ : Fin 3 → ℝ := defaultExtrapRatios
    let p : ℕ := optimalInterpDeg 0
    let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      ∑ i : Fin 3, surfaceQuadWeight defaultApertureAngle h i (dropOne.normal x)
    let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      interfacialForceJump dropOne (dropSurfaceTension 0)
    x₀ ∈ dropOne.surface ∧
      nearSphereTarget = x₀ + b • dropOne.normal x₀ ∧
      nearSphereTarget ∉ dropOne.surface ∧
      (sphereOctreeWitness.farClusters θ nearSphereTarget) ≠ [] ∧
      (sphereOctreeWitness.nearLeaves θ nearSphereTarget) ≠ [] ∧
      (∀ bc ∈ sphereOctreeWitness.farClusters θ nearSphereTarget, ∀ x ∈ bc.2,
        6 * (ρ 2 * h) < ‖nearSphereTarget - x‖) ∧
      (‖locExtrapKitcSingleLayer θ p b h ρ sphereOctreeWitness w dropOne.normal f x₀
            nearSphereTarget -
          stokesSingleLayer dropOne.measure f nearSphereTarget‖ ≤
        ‖kitcFarSingleLayerSum θ p sphereOctreeWitness w dropOne.normal f x₀ nearSphereTarget -
            exactFarClusterSingleLayerSum θ sphereOctreeWitness w dropOne.normal f x₀
              nearSphereTarget‖ +
          ‖extrapolate3 b h ρ
              (fun m ↦ locRegSingleLayerSum (ρ m * h) sphereOctreeWitness.allPoints w
                dropOne.normal f x₀ nearSphereTarget) -
            stokesSingleLayerSubtracted dropOne.measure dropOne.normal f x₀
              nearSphereTarget‖) ∧
      (‖locExtrapKitcDoubleLayer θ p b h ρ sphereOctreeWitness dropOne.interiorBall w
            dropOne.normal f x₀ nearSphereTarget -
          stokesDoubleLayer dropOne.measure dropOne.normal f nearSphereTarget‖ ≤
        ‖kitcFarDoubleLayerSum θ p sphereOctreeWitness dropOne.interiorBall w dropOne.normal f x₀
              nearSphereTarget -
            exactFarClusterDoubleLayerSum θ sphereOctreeWitness dropOne.interiorBall w
              dropOne.normal f x₀ nearSphereTarget‖ +
          ‖extrapolate3 b h ρ
              (fun m ↦ locRegDoubleLayerSum (ρ m * h) sphereOctreeWitness.allPoints
                dropOne.interiorBall w dropOne.normal f x₀ b nearSphereTarget) -
            stokesDoubleLayerSubtracted dropOne.measure dropOne.interiorBall dropOne.normal f x₀
              nearSphereTarget‖) := by
  intro x₀ b θ h ρ p w f
  have hx₀ : x₀ ∈ dropOne.surface := by
    rw [SphereDrop.surface_def, mem_sphere, dist_eq_norm, dropOne_def, sub_zero]
    have hsq : ‖x₀‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [x₀]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hy_eq : nearSphereTarget = x₀ + b • dropOne.normal x₀ := by
    ext d; fin_cases d <;> simp [nearSphereTarget_def, x₀, b, SphereDrop.normal_def, dropOne_def]
    norm_num
  have hy_not : nearSphereTarget ∉ dropOne.surface := by
    rw [SphereDrop.surface_def, mem_sphere, dist_eq_norm]
    intro heq
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) heq
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq
    simp [nearSphereTarget_def, dropOne_def] at hsq
    norm_num at hsq
  obtain ⟨hfar_ne, hnear_ne, hgap1⟩ :=
    axialTarget_sphereOctreeWitness_mac (c := 5 / 4) (by norm_num) le_rfl
  have hfar_gap : ∀ bc ∈ sphereOctreeWitness.farClusters θ nearSphereTarget, ∀ x ∈ bc.2,
      6 * (ρ 2 * h) < ‖nearSphereTarget - x‖ := fun bc hbc x hx ↦ by
    have hval : 6 * (ρ 2 * h) = 15 / 32 := by
      dsimp only [ρ, h]; rw [defaultExtrapRatios_two, dyadicGridSpacing_zero]; norm_num
    rw [hval, nearSphereTarget_def]
    rw [nearSphereTarget_def] at hbc
    linarith [hgap1 bc hbc x hx]
  have hρ0 : 0 < ρ 0 := by dsimp [ρ]; rw [defaultExtrapRatios_zero]; norm_num
  have hρ01 : ρ 0 < ρ 1 := by
    dsimp [ρ]; rw [defaultExtrapRatios_zero, defaultExtrapRatios_one]; norm_num
  have hρ12 : ρ 1 < ρ 2 := by
    dsimp [ρ]; rw [defaultExtrapRatios_one, defaultExtrapRatios_two]; norm_num
  have hf_cont : ContinuousOn f (Metric.sphere dropOne.center dropOne.radius) :=
    continuousOn_interfacialForceJump_dropSurfaceTension dropOne 0
  have hS := norm_locExtrapKitcSingleLayer_sub_sphere_le θ p b (dyadicGridSpacing_pos 0) hρ0 hρ01
    hρ12 sphereOctreeWitness_valid.1 w (by simp [dropOne_def]) hf_cont x₀ nearSphereTarget hfar_gap
  have hD := norm_locExtrapKitcDoubleLayer_sub_sphere_le θ p b (dyadicGridSpacing_pos 0) hρ0 hρ01
    hρ12 sphereOctreeWitness_valid.1 w (by simp [dropOne_def]) hf_cont x₀ hy_eq hfar_gap
  exact ⟨hx₀, hy_eq, hy_not, hfar_ne, hnear_ne, hfar_gap, hS, hD⟩

/-- **Joint intended-domain on-surface non-vacuity theorem.**
On the concrete 3D sphere `dropOne` and octree `sphereOctreeWitness`, at the on-surface target
`x₀ = (1, 0, 0) ∈ dropOne.surface` with optimal MAC threshold `3/5`, grid spacing `1/64`, fifth-
order smoothing width `δ = 3 * h`, degree `6`, Beale–Ying–Wilson quadrature weights, and smooth
density `interfacialForceJump dropOne (dropSurfaceTension 0)`:
1. `x₀ ∈ dropOne.surface`;
2. Both `farClusters` and `nearLeaves` at `x₀` are nonempty;
3. Every point in every MAC-accepted far cluster satisfies the strict $6 \delta$ far-field gap;
4. Both `norm_locSharpKitcSingleLayer_sub_sphere_le` and
   `norm_locSharpKitcDoubleLayer_sub_sphere_le` (with `b = 0`) instantiate unconditionally at
   `x₀`. -/
theorem sphereOctreeWitness_onSurface_valid :
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
    let θ : ℝ := optimalMacTheta
    let h : ℝ := dyadicGridSpacing 0
    let δ : ℝ := 3 * h
    let p : ℕ := optimalInterpDeg 0
    let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      ∑ i : Fin 3, surfaceQuadWeight defaultApertureAngle h i (dropOne.normal x)
    let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      interfacialForceJump dropOne (dropSurfaceTension 0)
    x₀ ∈ dropOne.surface ∧
      (sphereOctreeWitness.farClusters θ x₀) ≠ [] ∧
      (sphereOctreeWitness.nearLeaves θ x₀) ≠ [] ∧
      (∀ bc ∈ sphereOctreeWitness.farClusters θ x₀, ∀ x ∈ bc.2, 6 * δ < ‖x₀ - x‖) ∧
      (‖locSharpKitcSingleLayer θ p δ sphereOctreeWitness w dropOne.normal f x₀ x₀ -
          stokesSingleLayer dropOne.measure f x₀‖ ≤
        ‖kitcFarSingleLayerSum θ p sphereOctreeWitness w dropOne.normal f x₀ x₀ -
            exactFarClusterSingleLayerSum θ sphereOctreeWitness w dropOne.normal f x₀ x₀‖ +
          ‖locSharpRegSingleLayerSum δ sphereOctreeWitness.allPoints w dropOne.normal f x₀ x₀ -
            stokesSingleLayerSubtracted dropOne.measure dropOne.normal f x₀ x₀‖) ∧
      (‖locSharpKitcDoubleLayer θ p δ sphereOctreeWitness dropOne.interiorBall w
            dropOne.normal f x₀ 0 x₀ -
          stokesDoubleLayer dropOne.measure dropOne.normal f x₀‖ ≤
        ‖kitcFarDoubleLayerSum θ p sphereOctreeWitness dropOne.interiorBall w dropOne.normal f
              x₀ x₀ -
            exactFarClusterDoubleLayerSum θ sphereOctreeWitness dropOne.interiorBall w
              dropOne.normal f x₀ x₀‖ +
          ‖locSharpRegDoubleLayerSum δ sphereOctreeWitness.allPoints dropOne.interiorBall w
              dropOne.normal f x₀ 0 x₀ -
            stokesDoubleLayerSubtracted dropOne.measure dropOne.interiorBall dropOne.normal f
              x₀ x₀‖) := by
  intro x₀ θ h δ p w f
  have hx₀ : x₀ ∈ dropOne.surface := by
    rw [SphereDrop.surface_def, mem_sphere, dist_eq_norm, dropOne_def, sub_zero]
    have hsq : ‖x₀‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [x₀]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  obtain ⟨hfar_ne, hnear_ne, hgap1⟩ :=
    axialTarget_sphereOctreeWitness_mac (c := 1) le_rfl (by norm_num)
  have hfar_gap : ∀ bc ∈ sphereOctreeWitness.farClusters θ x₀, ∀ x ∈ bc.2,
      6 * δ < ‖x₀ - x‖ := fun bc hbc x hx ↦ by
    have hval : 6 * δ = 9 / 32 := by dsimp only [δ, h]; rw [dyadicGridSpacing_zero]; norm_num
    rw [hval]; linarith [hgap1 bc hbc x hx]
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (dyadicGridSpacing_pos 0)
  have hf_cont : ContinuousOn f (Metric.sphere dropOne.center dropOne.radius) :=
    continuousOn_interfacialForceJump_dropSurfaceTension dropOne 0
  have hx_self : x₀ = x₀ + (0 : ℝ) • sphereOutwardNormal dropOne.center dropOne.radius x₀ := by
    simp
  have hS := norm_locSharpKitcSingleLayer_sub_sphere_le θ p hδ_pos sphereOctreeWitness_valid.1 w
    (by simp [dropOne_def]) hf_cont x₀ x₀ hfar_gap
  have hD := norm_locSharpKitcDoubleLayer_sub_sphere_le θ p 0 hδ_pos sphereOctreeWitness_valid.1 w
    (by simp [dropOne_def]) hf_cont x₀ hx_self hfar_gap
  exact ⟨hx₀, hfar_ne, hnear_ne, hfar_gap, hS, hD⟩

end Papers.arxiv_2507_00156

end
