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

public import Papers.arxiv_2505_12197.BiotSavart

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Chart Flow ODEs, Zonal Stream Derivative, and Global Zonal Biot–Savart Velocity

Chart partial derivatives of `sphereChart1`, co-latitudinal and longitudinal trajectory ODEs
(`Proposition \ref{prop dtTP}`), the explicit angular stream-function derivative
(`Lemma \ref{lem zonal}`, `\eqref{deriv Gzetastar}`), zonal angular velocity (`\eqref{phidot-dG}`),
continuity of the zonal angular velocity on `(0, π)`, global Biot–Savart evaluation for zonal
vortex caps and poles, and the uniform sine lower bound (`\eqref{LB sinus}`).

## Main declarations

* `Papers.arxiv_2505_12197.hasDerivAt_sphereChart1_theta`,
  `Papers.arxiv_2505_12197.hasDerivAt_sphereChart1_phi`,
  `Papers.arxiv_2505_12197.hasDerivAt_chartCurve`: chart partial and curve derivatives of `ψ₁`.
* `Papers.arxiv_2505_12197.chartDeriv_eq_inner_frame`,
  `Papers.arxiv_2505_12197.hasDerivAt_colatFlow_and_lonFlow_barotropic`,
  `Papers.arxiv_2505_12197.hasDerivAt_colatFlow_and_lonFlow`,
  `Papers.arxiv_2505_12197.hasDerivAt_colatFlow_and_lonFlow_orthoGrad`: co-latitudinal and
  longitudinal flow ODEs (`Proposition \ref{prop dtTP}`).
* `Papers.arxiv_2505_12197.zonalChartVelocity`,
  `Papers.arxiv_2505_12197.measurable_zonalCapProfile`,
  `Papers.arxiv_2505_12197.zonalCapProfile_bdd`,
  `Papers.arxiv_2505_12197.zonalAngularVel`,
  `Papers.arxiv_2505_12197.continuousOn_zonalAngularVel`: zonal profile regularity, chart
  velocity, and zonal angular velocity (`\eqref{phidot-dG}`).
* `Papers.arxiv_2505_12197.streamFunction_zonalCapProfile_chart`,
  `Papers.arxiv_2505_12197.deriv_streamFunction_zonalVortexCap`,
  `Papers.arxiv_2505_12197.zonalChartVelocity_eq`,
  `Papers.arxiv_2505_12197.zonalBiotSavart_eq`: explicit angular stream derivative
  (`Lemma \ref{lem zonal}`) and global Biot–Savart representation of the zonal velocity field.
* `Papers.arxiv_2505_12197.biotSavartSphere_zonal_northPole`,
  `Papers.arxiv_2505_12197.biotSavartSphere_zonal_southPole`: vanishing of the global
  Biot–Savart velocity of any zonal vorticity at the north and south poles.
* `Papers.arxiv_2505_12197.sin_ge_min_endpoints`: uniform positive lower bound for `sin θ` on
  compact subintervals `[θ_min, θ_max] ⊂ (0, π)` (`\eqref{LB sinus}`).

## Source correspondence

* `main.tex` (`arXiv:2505.12197`):
  - Section 2.1: Lemma 2.2 (`\label{lem zonal}`, `\eqref{deriv Gzetastar}`).
  - Section 3.1.1: Proposition 3.1 and eq. `\eqref{phidot-dG}`.
  - Section 3.1.2: eq. `\eqref{LB sinus}`.

## Formalization Notes

None in this module; see `Papers/arxiv_2505_12197/README.md` (`## Formalization Notes`).

## Axioms

All results in this module rely solely on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_12197

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology InnerProductSpace

/-! ### 1. Chart Derivatives and Co-Latitudinal / Longitudinal Flow ODEs -/

/-- Partial derivative of `θ' ↦ sphereChart1 θ' φ` equals the tangent unit vector `e_θ(θ, φ)`. -/
lemma hasDerivAt_sphereChart1_theta (θ φ : ℝ) :
    HasDerivAt (fun θ' ↦ (sphereChart1 θ' φ : EuclideanSpace ℝ (Fin 3))) (unitVecTheta θ φ) θ := by
  have hpi :
      HasDerivAt (fun θ' ↦ Geometry.Sphere.colatUnitRadial θ' φ)
        (Geometry.Sphere.colatUnitTheta θ φ) θ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun θ' ↦ Real.sin θ' * Real.cos φ) (Real.cos θ * Real.cos φ) θ
      exact (Real.hasDerivAt_sin θ).mul_const _
    · change HasDerivAt (fun θ' ↦ Real.sin θ' * Real.sin φ) (Real.cos θ * Real.sin φ) θ
      exact (Real.hasDerivAt_sin θ).mul_const _
    · change HasDerivAt (fun θ' ↦ Real.cos θ') (-Real.sin θ) θ
      exact Real.hasDerivAt_cos θ
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    θ hpi)

/-- Partial derivative of `φ' ↦ sphereChart1 θ φ'` equals `sin θ • e_φ(φ)`. -/
lemma hasDerivAt_sphereChart1_phi (θ φ : ℝ) :
    HasDerivAt (fun φ' ↦ (sphereChart1 θ φ' : EuclideanSpace ℝ (Fin 3)))
      (Real.sin θ • unitVecPhi φ) φ := by
  have hpi :
      HasDerivAt (fun φ' ↦ Geometry.Sphere.colatUnitRadial θ φ')
        (Real.sin θ • Geometry.Sphere.colatUnitPhi φ) φ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun φ' ↦ Real.sin θ * Real.cos φ') (Real.sin θ * (-Real.sin φ)) φ
      exact (Real.hasDerivAt_cos φ).const_mul _
    · change HasDerivAt (fun φ' ↦ Real.sin θ * Real.sin φ') (Real.sin θ * Real.cos φ) φ
      exact (Real.hasDerivAt_sin φ).const_mul _
    · change HasDerivAt (fun _ : ℝ ↦ Real.cos θ) (Real.sin θ * 0) φ
      simpa using hasDerivAt_const φ (Real.cos θ)
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    φ hpi)

/-- Chain-rule derivative of a curve `s ↦ sphereChart1 (Θ s) (Φ s)` in `(θ, φ)` coordinates:
`∂_s ψ₁(Θ(s), Φ(s)) = Θ'(s) e_θ(ψ₁(Θ(s), Φ(s))) + sin(Θ(s)) Φ'(s) e_φ(ψ₁(Θ(s), Φ(s)))`. -/
theorem hasDerivAt_chartCurve {Θ Φ : ℝ → ℝ} {dΘ dΦ t : ℝ}
    (hΘ : HasDerivAt Θ dΘ t) (hΦ : HasDerivAt Φ dΦ t) :
    HasDerivAt (fun s ↦ (sphereChart1 (Θ s) (Φ s) : EuclideanSpace ℝ (Fin 3)))
      (dΘ • unitVecTheta (Θ t) (Φ t) + (Real.sin (Θ t) * dΦ) • unitVecPhi (Φ t)) t := by
  have hpi :
      HasDerivAt (fun s ↦ Geometry.Sphere.colatUnitRadial (Θ s) (Φ s))
        (dΘ • Geometry.Sphere.colatUnitTheta (Θ t) (Φ t) +
          (Real.sin (Θ t) * dΦ) • Geometry.Sphere.colatUnitPhi (Φ t)) t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have h0 :
          HasDerivAt (fun s ↦ Real.sin (Θ s) * Real.cos (Φ s))
            ((Real.cos (Θ t) * dΘ) * Real.cos (Φ t) +
              Real.sin (Θ t) * (-Real.sin (Φ t) * dΦ)) t :=
        ((Real.hasDerivAt_sin (Θ t)).comp t hΘ).mul ((Real.hasDerivAt_cos (Φ t)).comp t hΦ)
      refine h0.congr_deriv ?_
      simp [Geometry.Sphere.colatUnitTheta_def, Geometry.Sphere.unitTangentPhi_def]
      ring
    · have h1 :
          HasDerivAt (fun s ↦ Real.sin (Θ s) * Real.sin (Φ s))
            ((Real.cos (Θ t) * dΘ) * Real.sin (Φ t) +
              Real.sin (Θ t) * (Real.cos (Φ t) * dΦ)) t :=
        ((Real.hasDerivAt_sin (Θ t)).comp t hΘ).mul ((Real.hasDerivAt_sin (Φ t)).comp t hΦ)
      refine h1.congr_deriv ?_
      simp [Geometry.Sphere.colatUnitTheta_def, Geometry.Sphere.unitTangentPhi_def]
      ring
    · have h2 : HasDerivAt (fun s ↦ Real.cos (Θ s)) (-Real.sin (Θ t) * dΘ) t :=
        (Real.hasDerivAt_cos (Θ t)).comp t hΘ
      refine h2.congr_deriv ?_
      simp [Geometry.Sphere.colatUnitTheta_def, Geometry.Sphere.unitTangentPhi_def]
      ring
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    t hpi

/-- Component extraction along the orthonormal tangent frame `(e_θ, e_φ)`: if
`dΘ • e_θ + (sin θ * dΦ) • e_φ = u` with `sin θ ≠ 0`, then `dΘ = ⟪u, e_θ⟫` and
`dΦ = (sin θ)⁻¹ * ⟪u, e_φ⟫`. -/
lemma chartDeriv_eq_inner_frame {θ φ dΘ dΦ : ℝ} (hsin : Real.sin θ ≠ 0)
    {u : EuclideanSpace ℝ (Fin 3)}
    (hu : dΘ • unitVecTheta θ φ + (Real.sin θ * dΦ) • unitVecPhi φ = u) :
    dΘ = ⟪u, unitVecTheta θ φ⟫_ℝ ∧
    dΦ = (Real.sin θ)⁻¹ * ⟪u, unitVecPhi φ⟫_ℝ := by
  constructor
  · rw [← hu, inner_add_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, unitVecTheta_norm,
      real_inner_comm, inner_unitVecTheta_unitVecPhi]
    simp
  · have hinner : ⟪u, unitVecPhi φ⟫_ℝ = Real.sin θ * dΦ := by
      rw [← hu, inner_add_left, inner_smul_left, inner_smul_left,
        inner_unitVecTheta_unitVecPhi, real_inner_self_eq_norm_sq, unitVecPhi_norm]
      simp
    rw [hinner, inv_mul_cancel_left₀ hsin]

/-- Co-latitudinal and longitudinal flow ODEs for general Lagrangian barotropic Euler solutions:
along any chart lift `φ(s, x) = ψ₁(Θ(s), Φ(s))` with `sin(Θ(t)) ≠ 0`,
`Θ'(t) = ⟪u(t, φ(t, x)), e_θ(φ(t, x))⟫` and `Φ'(t) = (sin Θ(t))⁻¹ ⟪u(t, φ(t, x)), e_φ(φ(t, x))⟫`. -/
theorem hasDerivAt_colatFlow_and_lonFlow_barotropic {γ : ℝ} (sol : BarotropicSolution γ)
    {x : UnitSphere2} {Θ Φ : ℝ → ℝ} {dΘ dΦ t : ℝ} (ht : 0 ≤ t)
    (hlift : ∀ s, sol.flow s x = sphereChart1 (Θ s) (Φ s))
    (hΘ : HasDerivAt Θ dΘ t) (hΦ : HasDerivAt Φ dΦ t) (hsin : Real.sin (Θ t) ≠ 0) :
    dΘ = ⟪sol.velocity t (sol.flow t x), unitVecTheta (Θ t) (Φ t)⟫_ℝ ∧
    dΦ = (Real.sin (Θ t))⁻¹ * ⟪sol.velocity t (sol.flow t x), unitVecPhi (Φ t)⟫_ℝ := by
  have hcurve := hasDerivAt_chartCurve hΘ hΦ
  have hflow_deriv :
      HasDerivAt (fun s ↦ (sphereChart1 (Θ s) (Φ s) : EuclideanSpace ℝ (Fin 3)))
        (sol.velocity t (sol.flow t x)) t :=
    (sol.hasDerivAt_flow t ht x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ congrArg Subtype.val (hlift s).symm)
  rw [hlift t] at hflow_deriv ⊢
  exact chartDeriv_eq_inner_frame hsin (hcurve.unique hflow_deriv)

/-- Co-latitudinal and longitudinal flow ODEs for vortex cap solutions: along any chart
lift `φ(s, x) = ψ₁(Θ(s), Φ(s))` with `sin(Θ(t)) ≠ 0`,
`Θ'(t) = ⟪u(t, φ(t, x)), e_θ(φ(t, x))⟫` and `Φ'(t) = (sin Θ(t))⁻¹ ⟪u(t, φ(t, x)), e_φ(φ(t, x))⟫`. -/
theorem hasDerivAt_colatFlow_and_lonFlow {γ : ℝ} (sol : VortexCapSolution γ) {x : UnitSphere2}
    {Θ Φ : ℝ → ℝ} {dΘ dΦ t : ℝ} (ht : 0 ≤ t)
    (hlift : ∀ s, sol.flow s x = sphereChart1 (Θ s) (Φ s))
    (hΘ : HasDerivAt Θ dΘ t) (hΦ : HasDerivAt Φ dΦ t) (hsin : Real.sin (Θ t) ≠ 0) :
    dΘ = ⟪sol.velocity t (sol.flow t x), unitVecTheta (Θ t) (Φ t)⟫_ℝ ∧
    dΦ = (Real.sin (Θ t))⁻¹ * ⟪sol.velocity t (sol.flow t x), unitVecPhi (Φ t)⟫_ℝ :=
  hasDerivAt_colatFlow_and_lonFlow_barotropic sol.toBarotropicSolution ht hlift hΘ hΦ hsin

private lemma abs_coordThree_le_one_sphere (y : UnitSphere2) :
    |(y : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 := by
  have h := PiLp.norm_apply_le (y : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)
  rw [Real.norm_eq_abs] at h
  have hy1 : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  linarith

private lemma eLpNorm_vort_vortexCap_ne_top {γ : ℝ} (sol : VortexCapSolution γ)
    {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (sol.vort t) ∞ sphereSurfaceMeasure ≠ ⊤ := by
  let M_sol : ℝ := (∑ k : Fin sol.numRegions, |sol.omega k|) + 2 * |γ|
  have hvort_meas : Measurable (sol.vort t) :=
    (sol.measurable_absVort ht).add (by fun_prop)
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M_sol)) ?_
  rw [eLpNorm_exponent_top hvort_meas.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, VortexCapSolution.vort_def]
  have habs_le : |sol.absVort t y| ≤ ∑ k : Fin sol.numRegions, |sol.omega k| := by
    rw [VortexCapSolution.absVort_def]
    calc
      |∑ k : Fin sol.numRegions, Set.indicator (sol.region t k) (fun _ ↦ sol.omega k) y|
        ≤ ∑ k : Fin sol.numRegions, |Set.indicator (sol.region t k) (fun _ ↦ sol.omega k) y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin sol.numRegions, |sol.omega k| :=
          Finset.sum_le_sum fun k _ ↦ by by_cases hy : y ∈ sol.region t k <;> simp [hy]
  have hy3 : |(y : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 := abs_coordThree_le_one_sphere y
  calc
    |sol.absVort t y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2|
      ≤ |sol.absVort t y| + |2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2| := abs_add_le _ _
    _ = |sol.absVort t y| + 2 * |γ| * |(y : EuclideanSpace ℝ (Fin 3)) 2| := by
        rw [abs_mul, abs_mul, abs_two]
    _ ≤ M_sol := by dsimp only [M_sol]; nlinarith [abs_nonneg γ]

/-- Explicit stream-function form of the chart trajectory ODEs for vortex cap solutions:
`∂_t Θ(t, x) = -(sin Θ(t))⁻¹ ∂_φ G[ω]` and `∂_t Φ(t, x) = (sin Θ(t))⁻¹ ∂_θ G[ω]`. -/
theorem hasDerivAt_colatFlow_and_lonFlow_orthoGrad {γ : ℝ} (sol : VortexCapSolution γ)
    {x : UnitSphere2} {Θ Φ : ℝ → ℝ} {dΘ dΦ t : ℝ} (ht : 0 ≤ t)
    (hlift : ∀ s, sol.flow s x = sphereChart1 (Θ s) (Φ s))
    (hΘ : HasDerivAt Θ dΘ t) (hΦ : HasDerivAt Φ dΦ t)
    (hΘ_mem : Θ t ∈ Ioo (0 : ℝ) Real.pi) :
    dΘ = -(Real.sin (Θ t))⁻¹ *
      deriv (fun φ' ↦ streamFunction (sol.vort t) (sphereChart1 (Θ t) φ')) (Φ t) ∧
    dΦ = (Real.sin (Θ t))⁻¹ *
      deriv (fun θ' ↦ streamFunction (sol.vort t) (sphereChart1 θ' (Φ t))) (Θ t) := by
  have hsin : Real.sin (Θ t) ≠ 0 := (Real.sin_pos_of_mem_Ioo hΘ_mem).ne'
  obtain ⟨hd1, hd2⟩ := hasDerivAt_colatFlow_and_lonFlow sol ht hlift hΘ hΦ hsin
  have hvort_meas : Measurable (sol.vort t) :=
    (sol.measurable_absVort ht).add (by fun_prop)
  have hvel_chart :
      sol.velocity t (sphereChart1 (Θ t) (Φ t)) =
        orthoGradChart (fun θ' φ' ↦ streamFunction (sol.vort t) (sphereChart1 θ' φ'))
          (Θ t) (Φ t) := by
    rw [VortexCapSolution.velocity_def]
    exact biotSavartSphere_eq_orthoGradChart hvort_meas
      (eLpNorm_vort_vortexCap_ne_top sol ht) hΘ_mem (Φ t)
  rw [hlift t, hvel_chart, orthoGradChart_def] at hd1 hd2
  refine ⟨?_, ?_⟩
  · rw [hd1, inner_add_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, unitVecTheta_norm,
      real_inner_comm, inner_unitVecTheta_unitVecPhi]
    simp
  · rw [hd2, inner_add_left, inner_smul_left, inner_smul_left,
      inner_unitVecTheta_unitVecPhi, real_inner_self_eq_norm_sq,
      unitVecPhi_norm]
    simp

/-! ### 2. Zonal Vortex Cap Regularity, Angular Velocity, and Stream Derivative -/

/-- Zonal stationary velocity field `u_⋆ = ∇^⊥ G[ω_⋆]` in colatitude-longitude coordinates. -/
@[expose] def zonalChartVelocity (γ : ℝ) (cap : ZonalVortexCap) (θ φ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  orthoGradChart
    (fun θ' φ' ↦
      streamFunction
        (fun y ↦ cap.profile y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2)
        (sphereChart1 θ' φ'))
    θ φ

/-- Unfolding identity for `zonalChartVelocity`. -/
theorem zonalChartVelocity_def (γ : ℝ) (cap : ZonalVortexCap) (θ φ : ℝ) :
    zonalChartVelocity γ cap θ φ =
      orthoGradChart
        (fun θ' φ' ↦
          streamFunction
            (fun y ↦ cap.profile y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2)
            (sphereChart1 θ' φ'))
        θ φ := rfl

/-- Measurability of the zonal vortex cap profile `cap.profile` on `UnitSphere2`. -/
lemma measurable_zonalCapProfile (cap : ZonalVortexCap) : Measurable cap.profile := by
  rw [funext cap.profile_def]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  split_ifs
  · exact measurable_const.indicator (measurableSet_Icc.preimage (by fun_prop))
  · exact measurable_const.indicator (measurableSet_Ioc.preimage (by fun_prop))

/-- Pointwise uniform bound `|cap.profile x| ≤ ∑ k, |cap.omega k|` on `UnitSphere2`. -/
lemma zonalCapProfile_bdd (cap : ZonalVortexCap) (x : UnitSphere2) :
    |cap.profile x| ≤ ∑ k : Fin cap.numZones, |cap.omega k| := by
  rw [ZonalVortexCap.profile_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  split_ifs
  · by_cases hy : (x : EuclideanSpace ℝ (Fin 3)) 2 ∈
        Icc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)) <;> simp [hy]
  · by_cases hy : (x : EuclideanSpace ℝ (Fin 3)) 2 ∈
        Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)) <;> simp [hy]

private lemma eLpNorm_zonalCapProfile_ne_top (cap : ZonalVortexCap) :
    eLpNorm cap.profile ∞ sphereSurfaceMeasure ≠ ⊤ := by
  let M_cap : ℝ := ∑ k : Fin cap.numZones, |cap.omega k|
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M_cap)) ?_
  rw [eLpNorm_exponent_top (measurable_zonalCapProfile cap).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun y ↦ by
    simpa [Real.norm_eq_abs] using zonalCapProfile_bdd cap y)

/-- Zonal longitudinal angular velocity `Φ̇_⋆(θ) = (sin θ)⁻¹ ∂_θ G[ζ_⋆](θ) + γ`. -/
@[expose] def zonalAngularVel (γ : ℝ) (cap : ZonalVortexCap) (θ : ℝ) : ℝ :=
  (Real.sin θ)⁻¹ * zonalStreamDeriv cap θ + γ

/-- Unfolding identity for `zonalAngularVel`. -/
theorem zonalAngularVel_def (γ : ℝ) (cap : ZonalVortexCap) (θ : ℝ) :
    zonalAngularVel γ cap θ = (Real.sin θ)⁻¹ * zonalStreamDeriv cap θ + γ := rfl

/-- Continuity of the zonal angular velocity `zonalAngularVel γ cap` on `(0, π)`. -/
theorem continuousOn_zonalAngularVel (γ : ℝ) (cap : ZonalVortexCap) :
    ContinuousOn (zonalAngularVel γ cap) (Set.Ioo (0 : ℝ) Real.pi) := by
  rw [funext (zonalAngularVel_def γ cap)]
  refine (ContinuousOn.mul ?_ (continuousOn_zonalStreamDeriv cap)).add continuousOn_const
  exact Real.continuous_sin.continuousOn.inv₀ fun θ hθ ↦ (Real.sin_pos_of_mem_Ioo hθ).ne'

private def rotZ (α : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y ↦ WithLp.toLp 2 ![
        Real.cos α * y 0 - Real.sin α * y 1,
        Real.sin α * y 0 + Real.cos α * y 1,
        y 2]
      map_add' := fun y z ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c y ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hinner : ∀ y z : EuclideanSpace ℝ (Fin 3), ⟪f y, f z⟫_ℝ = ⟪y, z⟫_ℝ := by
    intro y z
    rw [eucl3_inner, eucl3_inner]
    change (Real.cos α * y 0 - Real.sin α * y 1) * (Real.cos α * z 0 - Real.sin α * z 1) +
        (Real.sin α * y 0 + Real.cos α * y 1) * (Real.sin α * z 0 + Real.cos α * z 1) +
        y 2 * z 2 =
      y 0 * z 0 + y 1 * z 1 + y 2 * z 2
    linear_combination (Real.sin_sq_add_cos_sq α) * (y 0 * z 0 + y 1 * z 1)
  (f.isometryOfInner hinner).toLinearIsometryEquiv rfl

private lemma rotZ_sphereChart1 (θ φ : ℝ) :
    rotZ (-φ) (sphereChart1 θ φ : EuclideanSpace ℝ (Fin 3)) =
      (sphereChart1 θ 0 : EuclideanSpace ℝ (Fin 3)) := by
  ext i
  fin_cases i
  · change Real.cos (-φ) * (Real.sin θ * Real.cos φ) -
      Real.sin (-φ) * (Real.sin θ * Real.sin φ) = Real.sin θ * Real.cos 0
    rw [Real.cos_neg, Real.sin_neg, Real.cos_zero]
    linear_combination (Real.sin θ) * (Real.sin_sq_add_cos_sq φ)
  · change Real.sin (-φ) * (Real.sin θ * Real.cos φ) +
      Real.cos (-φ) * (Real.sin θ * Real.sin φ) = Real.sin θ * Real.sin 0
    rw [Real.cos_neg, Real.sin_neg, Real.sin_zero]
    ring
  · rfl

private lemma rotZ_coordThree (α : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    (rotZ α y) 2 = y 2 := rfl

private def rotSphereEquiv (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    UnitSphere2 ≃ᵐ UnitSphere2 where
  toEquiv :=
    { toFun := Subtype.map R fun _ hy ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hy ⊢; simpa using hy
      invFun := Subtype.map R.symm fun _ hy ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hy ⊢; simpa using hy
      left_inv := fun y ↦ Subtype.ext (R.symm_apply_apply y)
      right_inv := fun y ↦ Subtype.ext (R.apply_symm_apply y) }
  measurable_toFun := (R.continuous.subtype_map fun _ hy ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hy ⊢; simpa using hy).measurable
  measurable_invFun := (R.symm.continuous.subtype_map fun _ hy ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hy ⊢; simpa using hy).measurable

/-- Longitudinal independence of `streamFunction cap.profile (sphereChart1 θ φ)`. -/
lemma streamFunction_zonalCapProfile_chart (cap : ZonalVortexCap) (θ φ : ℝ) :
    streamFunction cap.profile (sphereChart1 θ φ) =
      streamFunction cap.profile (sphereChart1 θ 0) := by
  let R := (rotZ (-φ)).symm
  let eR := rotSphereEquiv R
  have hmp : MeasurePreserving eR sphereSurfaceMeasure sphereSurfaceMeasure :=
    linearIsometryEquiv_measurePreserving R
  rw [streamFunction_def, streamFunction_def, ← hmp.integral_comp eR.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  have hrot0 : R (sphereChart1 θ 0 : EuclideanSpace ℝ (Fin 3)) =
      (sphereChart1 θ φ : EuclideanSpace ℝ (Fin 3)) :=
    (rotZ (-φ)).symm_apply_eq.mpr (rotZ_sphereChart1 θ φ).symm
  have hdist :
      ‖(sphereChart1 θ φ : EuclideanSpace ℝ (Fin 3)) -
        ((eR y : UnitSphere2) : EuclideanSpace ℝ (Fin 3))‖ =
      ‖(sphereChart1 θ 0 : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ := by
    change ‖(sphereChart1 θ φ : EuclideanSpace ℝ (Fin 3)) - R y‖ =
      ‖(sphereChart1 θ 0 : EuclideanSpace ℝ (Fin 3)) - y‖
    rw [← hrot0, ← map_sub, R.norm_map]
  have hprof : cap.profile (eR y) = cap.profile y := by
    have hz3 :
        ((eR y : UnitSphere2) : EuclideanSpace ℝ (Fin 3)) 2 =
        (y : EuclideanSpace ℝ (Fin 3)) 2 := by
      have happ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2)
        ((rotZ (-φ)).apply_symm_apply (y : EuclideanSpace ℝ (Fin 3)))
      change ((rotZ (-φ)).symm (y : EuclideanSpace ℝ (Fin 3))) 2 =
        (y : EuclideanSpace ℝ (Fin 3)) 2
      rw [← rotZ_coordThree (-φ)]
      exact happ
    rw [ZonalVortexCap.profile_def, ZonalVortexCap.profile_def, hz3]
  rw [greenKernel_def, greenKernel_def, hdist, hprof]

private lemma hasDerivAt_arctan_halfTan {A B α : ℝ} (hB : 0 ≤ B) (hBA : B < A)
    (hα1 : -Real.pi < α) (hα2 : α < Real.pi) :
    let D := Real.sqrt (A ^ 2 - B ^ 2)
    let c := (A + B) / D
    HasDerivAt (fun t ↦ (2 / D) * Real.arctan (c * Real.tan (t / 2)))
      (1 / (A - B * Real.cos α)) α := by
  have hAB_pos : 0 < A - B := sub_pos.mpr hBA
  have hAB_sum : 0 < A + B := by linarith
  have hD_sq_pos : 0 < A ^ 2 - B ^ 2 := by nlinarith
  let D := Real.sqrt (A ^ 2 - B ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hD_sq_pos
  have hD_sq : D ^ 2 = A ^ 2 - B ^ 2 := Real.sq_sqrt hD_sq_pos.le
  let c := (A + B) / D
  have hhalf : α / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hcos_ne : Real.cos (α / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hhalf).ne'
  have ht1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) α := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id α).mul_const (2 : ℝ)⁻¹
  have ht2 : HasDerivAt (fun t : ℝ ↦ Real.tan (t / 2)) ((1 / Real.cos (α / 2) ^ 2) * (1 / 2)) α :=
    HasDerivAt.comp (h₂ := Real.tan) α (Real.hasDerivAt_tan hcos_ne) ht1
  have ht3 : HasDerivAt (fun t : ℝ ↦ c * Real.tan (t / 2))
      (c * ((1 / Real.cos (α / 2) ^ 2) * (1 / 2))) α :=
    ht2.const_mul c
  have ht4 := ((Real.hasDerivAt_arctan (c * Real.tan (α / 2))).comp α ht3).const_mul (2 / D)
  refine ht4.congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]
  have hcos_double : Real.cos α = 2 * Real.cos (α / 2) ^ 2 - 1 := by
    conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul]
  have hsin_sq : Real.sin (α / 2) ^ 2 = 1 - Real.cos (α / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hden_pos : 0 < A - B * Real.cos α := by
    nlinarith [Real.cos_le_one α]
  dsimp only [c]
  rw [hcos_double]
  have h1 :
      1 + ((A + B) / D * (Real.sin (α / 2) / Real.cos (α / 2))) ^ 2 =
      ((A + B) * (A - B * (2 * Real.cos (α / 2) ^ 2 - 1))) / (D ^ 2 * Real.cos (α / 2) ^ 2) := by
    field_simp [hD_pos.ne', hcos_ne]
    calc
      D ^ 2 * Real.cos (α / 2) ^ 2 + (A + B) ^ 2 * Real.sin (α / 2) ^ 2
        = (A ^ 2 - B ^ 2) * Real.cos (α / 2) ^ 2 +
            (A + B) ^ 2 * (1 - Real.cos (α / 2) ^ 2) := by rw [hD_sq, hsin_sq]
      _ = (A + B) * (A - B * (2 * Real.cos (α / 2) ^ 2 - 1)) := by ring
  rw [h1]
  have hden2 : A - B * (2 * Real.cos (α / 2) ^ 2 - 1) ≠ 0 := by
    rw [← hcos_double]
    exact hden_pos.ne'
  field_simp [hD_pos.ne', hcos_ne, hAB_sum.ne', hden2]

private lemma integral_inv_sub_mul_cos {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) :
    ∫ α in (-Real.pi)..Real.pi, 1 / (A - B * Real.cos α) =
      2 * Real.pi / Real.sqrt (A ^ 2 - B ^ 2) := by
  have hAB_pos : 0 < A - B := sub_pos.mpr hBA
  have hAB_sum : 0 < A + B := by linarith
  have hD_sq_pos : 0 < A ^ 2 - B ^ 2 := by nlinarith
  let D := Real.sqrt (A ^ 2 - B ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hD_sq_pos
  let c := (A + B) / D
  have hc_pos : 0 < c := div_pos hAB_sum hD_pos
  let F : ℝ → ℝ := fun t ↦ (2 / D) * Real.arctan (c * Real.tan (t / 2))
  let g : ℝ → ℝ := fun α ↦ 1 / (A - B * Real.cos α)
  have hg_pos : ∀ α : ℝ, 0 < A - B * Real.cos α := fun α ↦ by
    nlinarith [Real.cos_le_one α]
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop (disch := exact fun α ↦ (hg_pos α).ne')
  have happrox : ∀ ε ∈ Ioo (0 : ℝ) (Real.pi / 2),
      (∫ α in (-Real.pi)..Real.pi,
        Set.indicator (Ioc (-Real.pi + ε) (Real.pi - ε)) g α) =
      (4 / D) * Real.arctan (c * Real.tan ((Real.pi - ε) / 2)) := by
    intro ε hε
    have ha_gt : -Real.pi < -Real.pi + ε := by linarith [hε.1]
    have hb_lt : Real.pi - ε < Real.pi := by linarith [hε.1]
    have hab : -Real.pi + ε ≤ Real.pi - ε := by linarith [hε.2]
    have hsub : Ioc (-Real.pi + ε) (Real.pi - ε) ⊆ Ioc (-Real.pi) Real.pi :=
      Ioc_subset_Ioc ha_gt.le hb_lt.le
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub,
      ← intervalIntegral.integral_of_le hab]
    have hF_cont : ContinuousOn F (Icc (-Real.pi + ε) (Real.pi - ε)) := by
      intro t ht
      exact (hasDerivAt_arctan_halfTan hB hBA (lt_of_lt_of_le ha_gt ht.1)
        (lt_of_le_of_lt ht.2 hb_lt)).continuousAt.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont
      (fun t ht ↦ hasDerivAt_arctan_halfTan hB hBA (lt_trans ha_gt ht.1) (lt_trans ht.2 hb_lt))
      (hg_cont.intervalIntegrable _ _)
    rw [hftc]
    dsimp only [F]
    have hneg_arg : (-Real.pi + ε) / 2 = -((Real.pi - ε) / 2) := by ring
    rw [hneg_arg, Real.tan_neg, mul_neg, Real.arctan_neg]
    ring
  have hlhs_tendsto :
      Tendsto
        (fun ε : ℝ ↦
          ∫ α in (-Real.pi)..Real.pi,
            Set.indicator (Ioc (-Real.pi + ε) (Real.pi - ε)) g α)
        (𝓝[>] 0) (𝓝 (∫ α in (-Real.pi)..Real.pi, g α)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 1 / (A - B))
      (Eventually.of_forall fun ε ↦
        (hg_cont.measurable.indicator measurableSet_Ioc).aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun α _ ↦ ?_)
      intervalIntegrable_const ?_
    · rw [Real.norm_eq_abs]
      by_cases hmem : α ∈ Ioc (-Real.pi + ε) (Real.pi - ε)
      · rw [Set.indicator_of_mem hmem]
        dsimp only [g]
        rw [abs_of_pos (one_div_pos.mpr (hg_pos α))]
        exact one_div_le_one_div_of_le hAB_pos (by nlinarith [Real.cos_le_one α])
      · rw [Set.indicator_of_notMem hmem, abs_zero]
        positivity
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with α hα_ne hα
      rw [mem_compl_iff, mem_singleton_iff] at hα_ne
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hα
      have hα_lt : α < Real.pi := lt_of_le_of_ne hα.2 hα_ne
      have hev :
          (fun ε : ℝ ↦ Set.indicator (Ioc (-Real.pi + ε) (Real.pi - ε)) g α) =ᶠ[𝓝[>] 0]
          fun _ ↦ g α := by
        have hnhds : Ioo (0 : ℝ) (min (α + Real.pi) (Real.pi - α)) ∈ 𝓝[>] (0 : ℝ) :=
          Ioo_mem_nhdsGT (lt_min (by linarith [hα.1]) (by linarith))
        filter_upwards [hnhds] with ε hε
        have h1 : -Real.pi + ε < α := by
          have : ε < α + Real.pi := lt_of_lt_of_le hε.2 (min_le_left _ _)
          linarith
        have h2 : α ≤ Real.pi - ε := by
          have : ε < Real.pi - α := lt_of_lt_of_le hε.2 (min_le_right _ _)
          linarith
        exact Set.indicator_of_mem (show α ∈ Ioc (-Real.pi + ε) (Real.pi - ε) from ⟨h1, h2⟩) g
      exact tendsto_const_nhds.congr' hev.symm
  have htan_tendsto :
      Tendsto (fun ε : ℝ ↦ c * Real.tan ((Real.pi - ε) / 2)) (𝓝[>] 0) atTop := by
    have hrew : (fun ε : ℝ ↦ c * Real.tan ((Real.pi - ε) / 2)) =
        fun ε : ℝ ↦ c * Real.cos (ε / 2) * (Real.sin (ε / 2))⁻¹ := by
      ext ε
      have harg : (Real.pi - ε) / 2 = Real.pi / 2 - ε / 2 := by ring
      rw [harg, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
        div_eq_mul_inv]
      ring
    rw [hrew]
    have hnum : Tendsto (fun ε : ℝ ↦ c * Real.cos (ε / 2)) (𝓝[>] 0) (𝓝 c) := by
      have h0 : ContinuousAt (fun ε : ℝ ↦ c * Real.cos (ε / 2)) 0 := by fun_prop
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun ε : ℝ ↦ Real.sin (ε / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : ContinuousAt (fun ε : ℝ ↦ Real.sin (ε / 2)) 0 := by fun_prop
        simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
        exact Real.sin_pos_of_pos_of_lt_pi (half_pos hε.1) (by linarith [hε.2, Real.pi_pos])
    exact hnum.pos_mul_atTop hc_pos (tendsto_inv_nhdsGT_zero.comp hden)
  have hrhs_tendsto :
      Tendsto (fun ε : ℝ ↦ (4 / D) * Real.arctan (c * Real.tan ((Real.pi - ε) / 2)))
        (𝓝[>] 0) (𝓝 ((4 / D) * (Real.pi / 2))) :=
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htan_tendsto).const_mul (4 / D)
  have hcongr_ev :
      (fun ε : ℝ ↦
        ∫ α in (-Real.pi)..Real.pi,
          Set.indicator (Ioc (-Real.pi + ε) (Real.pi - ε)) g α) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ (4 / D) * Real.arctan (c * Real.tan ((Real.pi - ε) / 2)) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε
    exact happrox ε hε
  have heq_lim := tendsto_nhds_unique (hlhs_tendsto.congr' hcongr_ev) hrhs_tendsto
  rw [heq_lim]
  dsimp only [D]
  ring

private lemma zonal_circle_kernel_avg {θ z : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (hz : z ∈ Ioo (-1 : ℝ) 1) (hne : z ≠ Real.cos θ) :
    (2 * Real.pi)⁻¹ *
      ∫ α in (-Real.pi)..Real.pi,
        (-Real.cos θ * (Real.sqrt (1 - z ^ 2) * Real.cos α) + Real.sin θ * z) /
          (2 * (1 - Real.sin θ * (Real.sqrt (1 - z ^ 2) * Real.cos α) - Real.cos θ * z)) =
      if Real.cos θ < z then (Real.cos θ + 1) / (2 * Real.sin θ)
      else (Real.cos θ - 1) / (2 * Real.sin θ) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  have hz_sq : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  let r : ℝ := Real.sqrt (1 - z ^ 2)
  have hr_sq : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hz_sq.le
  let A : ℝ := 1 - Real.cos θ * z
  let B : ℝ := Real.sin θ * r
  have hB_nonneg : 0 ≤ B := by dsimp only [B, r]; positivity
  have hAB_diff_sq : A ^ 2 - B ^ 2 = (z - Real.cos θ) ^ 2 := by
    dsimp only [A, B]
    have hsc := Real.sin_sq_add_cos_sq θ
    calc
      (1 - Real.cos θ * z) ^ 2 - (Real.sin θ * r) ^ 2
        = (1 - Real.cos θ * z) ^ 2 - (1 - Real.cos θ ^ 2) * (1 - z ^ 2) := by
            rw [mul_pow, hr_sq]
            linear_combination -(1 - z ^ 2) * hsc
      _ = (z - Real.cos θ) ^ 2 := by ring
  have hA_pos : 0 < A := by
    dsimp only [A]
    have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    nlinarith [hz.1, hz.2]
  have hBA : B < A := by
    have hsq_lt : B ^ 2 < A ^ 2 := by
      have hpos : 0 < (z - Real.cos θ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      linarith
    nlinarith [sq_nonneg (A - B)]
  have hsqrt_eq : Real.sqrt (A ^ 2 - B ^ 2) = |z - Real.cos θ| := by
    rw [hAB_diff_sq, Real.sqrt_sq_eq_abs]
  have hsplit : ∀ α : ℝ,
      (-Real.cos θ * (r * Real.cos α) + Real.sin θ * z) /
        (2 * (1 - Real.sin θ * (r * Real.cos α) - Real.cos θ * z)) =
      Real.cos θ / (2 * Real.sin θ) +
        ((z - Real.cos θ) / (2 * Real.sin θ)) * (1 / (A - B * Real.cos α)) := by
    intro α
    have hden_pos : 0 < A - B * Real.cos α := by nlinarith [Real.cos_le_one α]
    have hden_eq : 1 - Real.sin θ * (r * Real.cos α) - Real.cos θ * z = A - B * Real.cos α := by
      dsimp only [A, B]; ring
    rw [hden_eq, div_mul_div_comm, mul_one,
      div_add_div _ _ (mul_ne_zero two_ne_zero hsin_ne)
        (mul_ne_zero (mul_ne_zero two_ne_zero hsin_ne) hden_pos.ne'),
      div_eq_div_iff (mul_ne_zero two_ne_zero hden_pos.ne')
        (mul_ne_zero (mul_ne_zero two_ne_zero hsin_ne)
          (mul_ne_zero (mul_ne_zero two_ne_zero hsin_ne) hden_pos.ne'))]
    dsimp only [A, B]
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination
      4 * Real.sin θ * z * (1 - Real.cos θ * z - Real.sin θ * r * Real.cos α) * hsc
  rw [funext hsplit]
  have hg_cont : Continuous (fun α : ℝ ↦ 1 / (A - B * Real.cos α)) := by
    fun_prop (disch := exact fun α ↦ (by nlinarith [Real.cos_le_one α] : A - B * Real.cos α ≠ 0))
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (hg_cont.intervalIntegrable _ _ |>.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_inv_sub_mul_cos hB_nonneg hBA, hsqrt_eq]
  have hlen : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [hlen, smul_eq_mul]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  by_cases hlt : Real.cos θ < z
  · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hlt nh), abs_of_pos (sub_pos.mpr hlt)]
    have hz_ne : z - Real.cos θ ≠ 0 := (sub_pos.mpr hlt).ne'
    field_simp [hpi_ne, hsin_ne, hz_ne]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
    have hgt : z < Real.cos θ := lt_of_le_of_ne (not_lt.mp hlt) hne
    rw [abs_of_neg (sub_neg.mpr hgt)]
    have hz_ne : z - Real.cos θ ≠ 0 := (sub_neg.mpr hgt).ne
    field_simp [hpi_ne, hsin_ne, hz_ne]
    ring

private lemma exists_cos_sin_of_sq_add_sq_eq_one {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ φ₀ : ℝ, Real.cos φ₀ = a ∧ Real.sin φ₀ = b := by
  have ha_le : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg (a - 1)]
  have ha_ge : -1 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg (a + 1)]
  let θ₀ := Real.arccos a
  have hcos : Real.cos θ₀ = a := Real.cos_arccos ha_ge ha_le
  have hsin_sq : Real.sin θ₀ ^ 2 = b ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq θ₀
    rw [hcos] at hsc
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hpos | hneg
  · exact ⟨θ₀, hcos, hpos⟩
  · exact ⟨-θ₀, by rw [Real.cos_neg, hcos], by rw [Real.sin_neg, hneg, neg_neg]⟩

/-- Explicit angular derivative `∂_θ G[ζ_⋆](θ) = zonalStreamDeriv cap θ` for a zonal vortex cap. -/
theorem deriv_streamFunction_zonalVortexCap (cap : ZonalVortexCap)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) (φ : ℝ) :
    deriv (fun θ' ↦ streamFunction cap.profile (sphereChart1 θ' φ)) θ =
      zonalStreamDeriv cap θ := by
  have hfun_eq :
      (fun θ' ↦ streamFunction cap.profile (sphereChart1 θ' φ)) =
      fun θ' ↦ streamFunction cap.profile (sphereChart1 θ' 0) := by
    ext θ'; exact streamFunction_zonalCapProfile_chart cap θ' φ
  rw [hfun_eq]
  let M_cap : ℝ := ∑ k : Fin cap.numZones, |cap.omega k|
  have htop : eLpNorm cap.profile ∞ sphereSurfaceMeasure ≠ ⊤ :=
    eLpNorm_zonalCapProfile_ne_top cap
  have hd := hasDerivAt_streamFunction_curve (measurable_zonalCapProfile cap) htop
    (fun θ' ↦ hasDerivAt_sphereChart1_theta θ' 0)
    (continuous_unitVecTheta_theta 0)
    (fun θ' ↦ (unitVecTheta_norm θ' 0).le) θ
  rw [hd.deriv]
  let x : UnitSphere2 := sphereChart1 θ 0
  let v : EuclideanSpace ℝ (Fin 3) := unitVecTheta θ 0
  let K : UnitSphere2 → ℝ := fun y ↦
    ⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ /
      ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2
  have hK_bound : ∀ y : UnitSphere2, y ≠ x →
      |K y| ≤ 1 / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ := by
    intro y hy
    have hd_pos : 0 < ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hy (Subtype.ext h.symm)))
    dsimp only [K]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hd_pos)]
    have hcs : |⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ| ≤
        ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ := by
      simpa [v, unitVecTheta_norm] using
        abs_real_inner_le_norm ((x : EuclideanSpace ℝ (Fin 3)) - y) v
    calc
      |⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ| /
          ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2
        ≤ ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ /
            ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 :=
          div_le_div_of_nonneg_right hcs (sq_nonneg _)
      _ = 1 / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ := by
          field_simp [hd_pos.ne']
  have hK_formula : ∀ y : UnitSphere2,
      K y = (-Real.cos θ * (y : EuclideanSpace ℝ (Fin 3)) 0 +
          Real.sin θ * (y : EuclideanSpace ℝ (Fin 3)) 2) /
        (2 * (1 - Real.sin θ * (y : EuclideanSpace ℝ (Fin 3)) 0 -
          Real.cos θ * (y : EuclideanSpace ℝ (Fin 3)) 2)) := by
    intro y
    dsimp only [K, x, v]
    have hy_sq := unitSphere2_coord_sq_sum y
    have hsc := Real.sin_sq_add_cos_sq θ
    have hnum :
        ⟪(sphereChart1 θ 0 : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)),
          unitVecTheta θ 0⟫_ℝ =
        -Real.cos θ * (y : EuclideanSpace ℝ (Fin 3)) 0 +
          Real.sin θ * (y : EuclideanSpace ℝ (Fin 3)) 2 := by
      rw [eucl3_inner]
      simp only [PiLp.sub_apply, sphereChart1_coe_zero, sphereChart1_coe_one, sphereChart1_coe_two,
        Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
      have hv0 : (unitVecTheta θ 0) 0 = Real.cos θ := by
        rw [unitVecTheta_def]; simp [Geometry.Sphere.colatUnitTheta_def]
      have hv1 : (unitVecTheta θ 0) 1 = 0 := by
        rw [unitVecTheta_def]; simp [Geometry.Sphere.colatUnitTheta_def]
      have hv2 : (unitVecTheta θ 0) 2 = -Real.sin θ := by
        rw [unitVecTheta_def]; simp [Geometry.Sphere.colatUnitTheta_def]
      rw [hv0, hv1, hv2]
      ring
    have hden :
        ‖(sphereChart1 θ 0 : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
        2 * (1 - Real.sin θ * (y : EuclideanSpace ℝ (Fin 3)) 0 -
          Real.cos θ * (y : EuclideanSpace ℝ (Fin 3)) 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
        sphereChart1_coe_zero, sphereChart1_coe_one, sphereChart1_coe_two,
        Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
      linear_combination hy_sq + hsc
    rw [hnum, hden]
  let avgK : UnitSphere2 → ℝ := fun y ↦
    (2 * Real.pi)⁻¹ *
      ∫ α in (-Real.pi)..Real.pi, K (rotSphereEquiv (rotZ α) y)
  have hrot_eq : ∀ α : ℝ,
      (∫ y : UnitSphere2, K y * cap.profile y ∂sphereSurfaceMeasure) =
      ∫ y : UnitSphere2, K (rotSphereEquiv (rotZ α) y) * cap.profile y ∂sphereSurfaceMeasure := by
    intro α
    let eR := rotSphereEquiv (rotZ α)
    have hmp : MeasurePreserving eR sphereSurfaceMeasure sphereSurfaceMeasure :=
      linearIsometryEquiv_measurePreserving (rotZ α)
    rw [← hmp.integral_comp eR.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply]
    have hprof : cap.profile (eR y) = cap.profile y := by
      have hz3 : ((eR y : UnitSphere2) : EuclideanSpace ℝ (Fin 3)) 2 =
          (y : EuclideanSpace ℝ (Fin 3)) 2 := rfl
      rw [ZonalVortexCap.profile_def, ZonalVortexCap.profile_def, hz3]
    rw [hprof]
  have havg_eq :
      (∫ y : UnitSphere2, K y * cap.profile y ∂sphereSurfaceMeasure) =
      ∫ y : UnitSphere2, avgK y * cap.profile y ∂sphereSurfaceMeasure := by
    let μ_α : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
    have hvol_ioc : volume.real (Ioc (-Real.pi) Real.pi) = 2 * Real.pi := by
      rw [Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring
    have hconst_int :
        (2 * Real.pi) * (∫ y : UnitSphere2, K y * cap.profile y ∂sphereSurfaceMeasure) =
        ∫ α : ℝ, ∫ y : UnitSphere2,
          K (rotSphereEquiv (rotZ α) y) * cap.profile y ∂sphereSurfaceMeasure ∂μ_α := by
      have h1 :
          (∫ α in Ioc (-Real.pi) Real.pi,
            ∫ y : UnitSphere2,
              K (rotSphereEquiv (rotZ α) y) * cap.profile y ∂sphereSurfaceMeasure) =
          ∫ _ in Ioc (-Real.pi) Real.pi,
            ∫ y : UnitSphere2, K y * cap.profile y ∂sphereSurfaceMeasure :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun α _ ↦ (hrot_eq α).symm
      change (2 * Real.pi) * (∫ y : UnitSphere2, K y * cap.profile y ∂sphereSurfaceMeasure) =
        ∫ α in Ioc (-Real.pi) Real.pi,
          ∫ y : UnitSphere2, K (rotSphereEquiv (rotZ α) y) * cap.profile y ∂sphereSurfaceMeasure
      rw [h1, MeasureTheory.setIntegral_const, hvol_ioc, smul_eq_mul]
    have hm1 : Measurable fun p : ℝ × UnitSphere2 ↦
        (rotSphereEquiv (rotZ p.1) p.2 : EuclideanSpace ℝ (Fin 3)) := by
      have hpi : Measurable fun p : ℝ × UnitSphere2 ↦
          (rotSphereEquiv (rotZ p.1) p.2 : EuclideanSpace ℝ (Fin 3)).ofLp := by
        rw [measurable_pi_iff]
        intro i; fin_cases i
        · change Measurable fun p : ℝ × UnitSphere2 ↦
            Real.cos p.1 * (p.2 : EuclideanSpace ℝ (Fin 3)) 0 -
            Real.sin p.1 * (p.2 : EuclideanSpace ℝ (Fin 3)) 1
          fun_prop
        · change Measurable fun p : ℝ × UnitSphere2 ↦
            Real.sin p.1 * (p.2 : EuclideanSpace ℝ (Fin 3)) 0 +
            Real.cos p.1 * (p.2 : EuclideanSpace ℝ (Fin 3)) 1
          fun_prop
        · change Measurable fun p : ℝ × UnitSphere2 ↦ (p.2 : EuclideanSpace ℝ (Fin 3)) 2
          fun_prop
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.measurable.comp hpi
    have hmK : Measurable fun p : ℝ × UnitSphere2 ↦ K (rotSphereEquiv (rotZ p.1) p.2) := by
      have hK_eucl : Measurable fun z : EuclideanSpace ℝ (Fin 3) ↦
          ⟪(x : EuclideanSpace ℝ (Fin 3)) - z, v⟫_ℝ /
            ‖(x : EuclideanSpace ℝ (Fin 3)) - z‖ ^ 2 :=
        (((continuous_const.sub continuous_id).inner continuous_const).measurable).div
          (((continuous_const.sub continuous_id).norm.pow 2).measurable)
      exact hK_eucl.comp hm1
    have hprod_meas :
        Measurable
          (Function.uncurry fun (α : ℝ) (y : UnitSphere2) ↦
            K (rotSphereEquiv (rotZ α) y) * cap.profile y) :=
      hmK.mul ((measurable_zonalCapProfile cap).comp measurable_snd)
    have hslice_int : ∀ α : ℝ,
        Integrable (fun y : UnitSphere2 ↦ K (rotSphereEquiv (rotZ α) y) * cap.profile y)
          sphereSurfaceMeasure := by
      intro α
      let eR := rotSphereEquiv (rotZ α)
      have hmp : MeasurePreserving eR sphereSurfaceMeasure sphereSurfaceMeasure :=
        linearIsometryEquiv_measurePreserving (rotZ α)
      refine Integrable.mono' ((hmp.integrable_comp_emb eR.measurableEmbedding).mpr
          (integrable_inv_norm x) |>.const_mul M_cap)
        ((hmK.comp (measurable_const.prodMk measurable_id)).mul
          (measurable_zonalCapProfile cap)).aestronglyMeasurable ?_
      filter_upwards [compl_mem_ae_iff.mpr
        (hmp.measure_preimage (MeasurableSet.singleton x).nullMeasurableSet ▸
          sphereSurfaceMeasure_singleton x)] with y hy
      rw [mem_compl_iff, mem_preimage, mem_singleton_iff] at hy
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |K (eR y)| * |cap.profile y|
          ≤ (1 / ‖(x : EuclideanSpace ℝ (Fin 3)) - (eR y : EuclideanSpace ℝ (Fin 3))‖) * M_cap :=
            mul_le_mul (hK_bound (eR y) hy) (zonalCapProfile_bdd cap y)
              (abs_nonneg _) (by positivity)
        _ = M_cap * (1 / ‖(x : EuclideanSpace ℝ (Fin 3)) - (eR y : EuclideanSpace ℝ (Fin 3))‖) :=
            mul_comm _ _
    have hprod_int :
        Integrable
          (Function.uncurry fun (α : ℝ) (y : UnitSphere2) ↦
            K (rotSphereEquiv (rotZ α) y) * cap.profile y)
          (μ_α.prod sphereSurfaceMeasure) := by
      rw [integrable_prod_iff hprod_meas.aestronglyMeasurable]
      refine ⟨Eventually.of_forall hslice_int, ?_⟩
      refine Integrable.of_bound
        (MeasureTheory.StronglyMeasurable.integral_prod_right'
          hprod_meas.norm.stronglyMeasurable).aestronglyMeasurable
        (M_cap * (4 * Real.pi * Real.sqrt 2))
        (Eventually.of_forall fun α ↦ ?_)
      let eR := rotSphereEquiv (rotZ α)
      have hmp : MeasurePreserving eR sphereSurfaceMeasure sphereSurfaceMeasure :=
        linearIsometryEquiv_measurePreserving (rotZ α)
      have h1 :
          ‖∫ y : UnitSphere2,
            ‖Function.uncurry (fun α y ↦ K (rotSphereEquiv (rotZ α) y) * cap.profile y) (α, y)‖
            ∂sphereSurfaceMeasure‖ ≤
          ∫ y : UnitSphere2,
            M_cap * (1 / ‖(x : EuclideanSpace ℝ (Fin 3)) - (eR y : EuclideanSpace ℝ (Fin 3))‖)
            ∂sphereSurfaceMeasure := by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        refine integral_mono_ae (hslice_int α).norm
          ((hmp.integrable_comp_emb eR.measurableEmbedding).mpr
            (integrable_inv_norm x) |>.const_mul M_cap) ?_
        filter_upwards [compl_mem_ae_iff.mpr
          (hmp.measure_preimage (MeasurableSet.singleton x).nullMeasurableSet ▸
            sphereSurfaceMeasure_singleton x)] with y hy
        rw [mem_compl_iff, mem_preimage, mem_singleton_iff] at hy
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_mul, mul_comm M_cap]
        exact mul_le_mul (hK_bound (eR y) hy) (zonalCapProfile_bdd cap y)
          (abs_nonneg _) (by positivity)
      refine h1.trans ?_
      rw [integral_const_mul, hmp.integral_comp eR.measurableEmbedding
        (fun y : UnitSphere2 ↦
          1 / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖)]
      exact mul_le_mul_of_nonneg_left (integral_inv_norm_le x)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hswap := MeasureTheory.integral_integral_swap hprod_int
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi_ne) ?_
    rw [hconst_int, hswap]
    calc
      (∫ y : UnitSphere2,
          ∫ α : ℝ, K (rotSphereEquiv (rotZ α) y) * cap.profile y ∂μ_α
          ∂sphereSurfaceMeasure)
        = ∫ y : UnitSphere2,
            (∫ α in (-Real.pi)..Real.pi, K (rotSphereEquiv (rotZ α) y) * cap.profile y)
            ∂sphereSurfaceMeasure :=
          integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
            dsimp only; symm; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])])
      _ = 2 * Real.pi * ∫ y : UnitSphere2, avgK y * cap.profile y ∂sphereSurfaceMeasure := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only [avgK]
          rw [intervalIntegral.integral_mul_const]
          field_simp [hpi_ne]
  let stepFn : ℝ → ℝ := fun z ↦
    if Real.cos θ < z then (Real.cos θ + 1) / (2 * Real.sin θ)
    else (Real.cos θ - 1) / (2 * Real.sin θ)
  have havg_ae : ∀ᵐ y ∂sphereSurfaceMeasure,
      avgK y = stepFn ((y : EuclideanSpace ℝ (Fin 3)) 2) := by
    have hmeas_z : Measurable fun y : UnitSphere2 ↦ (y : EuclideanSpace ℝ (Fin 3)) 2 := by fun_prop
    have hnull_set :
        sphereSurfaceMeasure
          ((fun y : UnitSphere2 ↦ (y : EuclideanSpace ℝ (Fin 3)) 2) ⁻¹'
            ({-1, 1, Real.cos θ} : Set ℝ)) = 0 := by
      rw [← Measure.map_apply hmeas_z (by measurability),
        map_coordThree_sphereSurfaceMeasure, smul_apply, smul_eq_mul]
      have hfin_set : ({-1, 1, Real.cos θ} : Set ℝ).Finite :=
        (Set.finite_singleton _).insert _ |>.insert _
      have hzero_vol : volume.restrict (Ioo (-1 : ℝ) 1) {-1, 1, Real.cos θ} = 0 :=
        hfin_set.measure_zero (volume.restrict (Ioo (-1 : ℝ) 1))
      rw [hzero_vol, mul_zero]
    filter_upwards [compl_mem_ae_iff.mpr hnull_set] with y hy
    simp only [mem_compl_iff, mem_preimage, mem_insert_iff, mem_singleton_iff, not_or] at hy
    set z : ℝ := (y : EuclideanSpace ℝ (Fin 3)) 2
    have hy_sq := unitSphere2_coord_sq_sum y
    have hz_sq_le : z ^ 2 ≤ 1 := by
      dsimp only [z]
      nlinarith [sq_nonneg ((y : EuclideanSpace ℝ (Fin 3)) 0),
        sq_nonneg ((y : EuclideanSpace ℝ (Fin 3)) 1)]
    have hz_mem : z ∈ Ioo (-1 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne (by nlinarith [sq_nonneg (z + 1)]) (Ne.symm hy.1),
        lt_of_le_of_ne (by nlinarith [sq_nonneg (z - 1)]) hy.2.1⟩
    have hz_pos : 0 < 1 - z ^ 2 := by nlinarith [hz_mem.1, hz_mem.2]
    let r : ℝ := Real.sqrt (1 - z ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hz_pos
    have hr_sq : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hz_pos.le
    have hab : ((y : EuclideanSpace ℝ (Fin 3)) 0 / r) ^ 2 +
        ((y : EuclideanSpace ℝ (Fin 3)) 1 / r) ^ 2 = 1 := by
      field_simp [hr_pos.ne']
      dsimp only [z] at hr_sq
      linarith
    obtain ⟨φ₀, hcosφ, hsinφ⟩ := exists_cos_sin_of_sq_add_sq_eq_one hab
    have hy0 : (y : EuclideanSpace ℝ (Fin 3)) 0 = r * Real.cos φ₀ := by
      rw [hcosφ]; field_simp [hr_pos.ne']
    have hy1 : (y : EuclideanSpace ℝ (Fin 3)) 1 = r * Real.sin φ₀ := by
      rw [hsinφ]; field_simp [hr_pos.ne']
    let h_per : ℝ → ℝ := fun t ↦
      (-Real.cos θ * (r * Real.cos t) + Real.sin θ * z) /
        (2 * (1 - Real.sin θ * (r * Real.cos t) - Real.cos θ * z))
    have hper : Function.Periodic h_per (2 * Real.pi) := by
      intro t
      dsimp only [h_per]
      rw [Real.cos_add_two_pi]
    have hrot_integrand : ∀ α : ℝ,
        K (rotSphereEquiv (rotZ α) y) = h_per (α + φ₀) := by
      intro α
      rw [hK_formula]
      have hx0 : ((rotSphereEquiv (rotZ α) y : UnitSphere2) : EuclideanSpace ℝ (Fin 3)) 0 =
          r * Real.cos (α + φ₀) := by
        change Real.cos α * (y : EuclideanSpace ℝ (Fin 3)) 0 -
          Real.sin α * (y : EuclideanSpace ℝ (Fin 3)) 1 = r * Real.cos (α + φ₀)
        rw [hy0, hy1, Real.cos_add]
        ring
      have hx2 : ((rotSphereEquiv (rotZ α) y : UnitSphere2) : EuclideanSpace ℝ (Fin 3)) 2 = z := rfl
      rw [hx0, hx2]
    have hshift :
        (∫ α in (-Real.pi)..Real.pi, h_per (α + φ₀)) =
        ∫ α in (-Real.pi)..Real.pi, h_per α := by
      have h1 := intervalIntegral.integral_comp_add_right h_per φ₀ (a := -Real.pi) (b := Real.pi)
      have h2 := hper.intervalIntegral_add_eq (-Real.pi) (-Real.pi + φ₀)
      have ha : -Real.pi + φ₀ + 2 * Real.pi = Real.pi + φ₀ := by ring
      have hb : -Real.pi + 2 * Real.pi = Real.pi := by ring
      rw [ha, hb] at h2
      linarith
    dsimp only [avgK, stepFn]
    simp_rw [hrot_integrand]
    rw [hshift]
    exact zonal_circle_kernel_avg hθ hz_mem hy.2.2
  rw [havg_eq]
  have hcongr_step :
      (∫ y : UnitSphere2, avgK y * cap.profile y ∂sphereSurfaceMeasure) =
      ∫ y : UnitSphere2, stepFn ((y : EuclideanSpace ℝ (Fin 3)) 2) * cap.profile y
        ∂sphereSurfaceMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [havg_ae] with y hy
    rw [hy]
  rw [hcongr_step]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  have hstep_split :
      (∫ y : UnitSphere2, stepFn ((y : EuclideanSpace ℝ (Fin 3)) 2) * cap.profile y
        ∂sphereSurfaceMeasure) =
      (Real.sin θ)⁻¹ *
        ∫ y : UnitSphere2,
          Set.indicator {y : UnitSphere2 | Real.cos θ < (y : EuclideanSpace ℝ (Fin 3)) 2}
            cap.profile y ∂sphereSurfaceMeasure := by
    have hprof_int : Integrable cap.profile sphereSurfaceMeasure :=
      Integrable.of_bound (measurable_zonalCapProfile cap).aestronglyMeasurable M_cap
        (Filter.Eventually.of_forall fun y ↦ by
          simpa [Real.norm_eq_abs] using zonalCapProfile_bdd cap y)
    have hset_meas : MeasurableSet
        {y : UnitSphere2 | Real.cos θ < (y : EuclideanSpace ℝ (Fin 3)) 2} :=
      (isOpen_lt continuous_const (by fun_prop)).measurableSet
    have hpt : ∀ y : UnitSphere2,
        stepFn ((y : EuclideanSpace ℝ (Fin 3)) 2) * cap.profile y =
        ((Real.cos θ - 1) / (2 * Real.sin θ)) * cap.profile y +
          (Real.sin θ)⁻¹ *
            Set.indicator {y : UnitSphere2 | Real.cos θ < (y : EuclideanSpace ℝ (Fin 3)) 2}
              cap.profile y := by
      intro y
      dsimp only [stepFn]
      by_cases hy : Real.cos θ < (y : EuclideanSpace ℝ (Fin 3)) 2
      · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hy nh), Set.indicator_of_mem hy]
        field_simp [hsin_ne]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy), Set.indicator_of_notMem hy]
        ring
    simp_rw [hpt]
    rw [integral_add (hprof_int.const_mul _) ((hprof_int.indicator hset_meas).const_mul _),
      integral_const_mul, integral_const_mul]
    have hgauss : (∫ y : UnitSphere2, cap.profile y ∂sphereSurfaceMeasure) = 0 :=
      cap.satisfiesGaussConstraint
    rw [hgauss, mul_zero, zero_add]
  rw [hstep_split]
  let g_prof : ℝ → ℝ := fun z ↦
    ∑ k : Fin cap.numZones,
      if k.1 + 1 = cap.numZones then
        Set.indicator (Set.Icc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)))
          (fun _ ↦ cap.omega k) z
      else
        Set.indicator (Set.Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)))
          (fun _ ↦ cap.omega k) z
  let g_ind : ℝ → ℝ := fun z ↦
    Set.indicator (Ioi (Real.cos θ)) g_prof z
  have hg_ind_meas : Measurable g_ind := by
    refine Measurable.indicator ?_ measurableSet_Ioi
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    split_ifs
    · exact measurable_const.indicator measurableSet_Icc
    · exact measurable_const.indicator measurableSet_Ioc
  have hind_eq :
      Set.indicator {y : UnitSphere2 | Real.cos θ < (y : EuclideanSpace ℝ (Fin 3)) 2}
        cap.profile =
      fun y : UnitSphere2 ↦ g_ind ((y : EuclideanSpace ℝ (Fin 3)) 2) := by
    ext y
    dsimp only [g_ind, g_prof]
    by_cases hy : Real.cos θ < (y : EuclideanSpace ℝ (Fin 3)) 2
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show _ ∈ Ioi _ from hy),
        ZonalVortexCap.profile_def]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show _ ∉ Ioi _ from hy)]
  rw [hind_eq, integral_zonal_coordThree hg_ind_meas]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hcancel :
      (1 / (2 * Real.pi)) * ((Real.sin θ)⁻¹ * (2 * Real.pi * ∫ z in (-1 : ℝ)..1, g_ind z)) =
      (Real.sin θ)⁻¹ * ∫ z in (-1 : ℝ)..1, g_ind z := by
    field_simp [hpi_ne, hsin_ne]
  rw [hcancel, zonalStreamDeriv_def, div_eq_inv_mul]
  congr 1
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let term : Fin cap.numZones → ℝ → ℝ := fun k z ↦
    Set.indicator (Ioi (Real.cos θ))
      (if k.1 + 1 = cap.numZones then
        Set.indicator (Set.Icc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)))
          (fun _ ↦ cap.omega k)
      else
        Set.indicator (Set.Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)))
          (fun _ ↦ cap.omega k)) z
  have hterm_int :
      ∀ k : Fin cap.numZones, Integrable (term k) (volume.restrict (Ioc (-1) 1)) := by
    intro k; dsimp only [term]
    refine Integrable.indicator ?_ measurableSet_Ioi
    split_ifs
    · exact (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator measurableSet_Icc
    · exact (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator measurableSet_Ioc
  have hg_ind_sum :
      (∫ z in Ioc (-1 : ℝ) 1, g_ind z) =
      ∑ k : Fin cap.numZones, ∫ z in Ioc (-1 : ℝ) 1, term k z := by
    have hfun : g_ind = fun z ↦ ∑ k : Fin cap.numZones, term k z := by
      ext z
      by_cases hz : z ∈ Ioi (Real.cos θ)
      · simp only [g_ind, g_prof, term, Set.indicator_of_mem hz]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> rfl
      · simp only [g_ind, g_prof, term, Set.indicator_of_notMem hz, Finset.sum_const_zero]
    rw [hfun]
    have hsum : ∀ s : Finset (Fin cap.numZones),
        Integrable (fun z ↦ ∑ k ∈ s, term k z) (volume.restrict (Ioc (-1) 1)) ∧
        (∫ z in Ioc (-1 : ℝ) 1, ∑ k ∈ s, term k z) = ∑ k ∈ s, ∫ z in Ioc (-1 : ℝ) 1, term k z :=
      fun s ↦ Finset.induction_on s (by simp) fun k s hks ih ↦ by
        simp only [Finset.sum_insert hks]
        exact ⟨(hterm_int k).add ih.1, by rw [MeasureTheory.integral_add (hterm_int k) ih.1, ih.2]⟩
    exact (hsum Finset.univ).2
  rw [hg_ind_sum, zonalFlux_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h0_le : 0 ≤ cap.theta k.castSucc := by
    rw [← cap.theta_zero]; exact cap.strictMono_theta.monotone (Fin.zero_le _)
  have h_le_pi : cap.theta k.succ ≤ Real.pi := by
    rw [← cap.theta_last]; exact cap.strictMono_theta.monotone (Fin.le_last _)
  have hlt_k : cap.theta k.castSucc < cap.theta k.succ :=
    cap.strictMono_theta (Fin.castSucc_lt_succ (i := k))
  have hterm_val :
      (∫ z in Ioc (-1 : ℝ) 1, term k z) =
      (volume.restrict (Ioc (-1) 1)).real
        (Ioi (Real.cos θ) ∩
          Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc))) *
        cap.omega k := by
    dsimp only [term]
    split_ifs
    · have hae :
          Set.indicator (Ioi (Real.cos θ))
            (Set.indicator (Set.Icc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)))
              (fun _ ↦ cap.omega k)) =ᵐ[volume.restrict (Ioc (-1) 1)]
          Set.indicator (Ioi (Real.cos θ) ∩
            Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)))
            (fun _ ↦ cap.omega k) := by
        filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr
          (measure_singleton (Real.cos (cap.theta k.succ))))] with z hz
        rw [mem_singleton_iff] at hz
        by_cases h1 : z ∈ Ioi (Real.cos θ)
        · rw [Set.indicator_of_mem h1]
          by_cases h2 : z ∈ Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc))
          · rw [Set.indicator_of_mem (Set.mem_inter h1 h2),
              Set.indicator_of_mem (Ioc_subset_Icc_self h2)]
          · rw [Set.indicator_of_notMem (fun h ↦ h2 (Set.mem_of_mem_inter_right h)),
              Set.indicator_of_notMem]
            exact fun hcc ↦ h2 ⟨lt_of_le_of_ne hcc.1 (Ne.symm hz), hcc.2⟩
        · rw [Set.indicator_of_notMem h1,
            Set.indicator_of_notMem (fun h ↦ h1 (Set.mem_of_mem_inter_left h))]
      rw [MeasureTheory.integral_congr_ae hae,
        MeasureTheory.integral_indicator (measurableSet_Ioi.inter measurableSet_Ioc),
        MeasureTheory.setIntegral_const, smul_eq_mul]
    · have heq_ind :
          Set.indicator (Ioi (Real.cos θ))
            (Set.indicator (Set.Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)))
              (fun _ ↦ cap.omega k)) =
          Set.indicator (Ioi (Real.cos θ) ∩
            Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)))
            (fun _ ↦ cap.omega k) := by ext z; rw [Set.indicator_indicator]
      rw [heq_ind, MeasureTheory.integral_indicator (measurableSet_Ioi.inter measurableSet_Ioc),
        MeasureTheory.setIntegral_const, smul_eq_mul]
  rw [hterm_val]
  by_cases h1 : cap.theta k.succ ≤ θ
  · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd h1 nh)]
    have hcos_le : Real.cos θ ≤ Real.cos (cap.theta k.succ) :=
      Real.strictAntiOn_cos.antitoneOn ⟨le_trans h0_le hlt_k.le, h_le_pi⟩ ⟨hθ.1.le, hθ.2.le⟩ h1
    have hinter :
        Ioi (Real.cos θ) ∩ Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)) =
        Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)) := by
      ext z; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      exact ⟨fun ⟨_, h2, h3⟩ ↦ ⟨h2, h3⟩, fun ⟨h2, h3⟩ ↦ ⟨lt_of_le_of_lt hcos_le h2, h2, h3⟩⟩
    have hsub_ioc :
        Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)) ⊆ Ioc (-1 : ℝ) 1 :=
      Ioc_subset_Ioc (Real.neg_one_le_cos _) (Real.cos_le_one _)
    rw [hinter, Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub_ioc, Real.volume_Ioc,
      ENNReal.toReal_ofReal (cap.cos_diff_pos k).le, mul_comm]
  · push Not at h1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt h1))]
    by_cases h2 : cap.theta k.castSucc ≤ θ
    · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd h2 nh)]
      have hcos_gt : Real.cos (cap.theta k.succ) < Real.cos θ :=
        Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨le_trans h0_le hlt_k.le, h_le_pi⟩ h1
      have hcos_le : Real.cos θ ≤ Real.cos (cap.theta k.castSucc) :=
        Real.strictAntiOn_cos.antitoneOn ⟨h0_le, le_trans hlt_k.le h_le_pi⟩ ⟨hθ.1.le, hθ.2.le⟩ h2
      have hinter :
          Ioi (Real.cos θ) ∩ Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)) =
          Ioc (Real.cos θ) (Real.cos (cap.theta k.castSucc)) := by
        ext z
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, lt_trans hcos_gt h1, h3⟩⟩
      have hsub_ioc : Ioc (Real.cos θ) (Real.cos (cap.theta k.castSucc)) ⊆ Ioc (-1 : ℝ) 1 :=
        Ioc_subset_Ioc (Real.neg_one_le_cos _) (Real.cos_le_one _)
      rw [hinter, Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr hsub_ioc, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hcos_le), mul_comm]
    · push Not at h2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt h2))]
      have hcos_gt : Real.cos (cap.theta k.castSucc) < Real.cos θ :=
        Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨h0_le, le_trans hlt_k.le h_le_pi⟩ h2
      have hinter :
          Ioi (Real.cos θ) ∩ Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc)) =
          ∅ := by
        ext z; simp only [mem_inter_iff, mem_Ioi, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
        intro hgt _ hlt; linarith
      rw [hinter, Measure.real_def, measure_empty, ENNReal.toReal_zero, zero_mul]

/-- Zonal chart velocity formula `u_⋆(ψ₁(θ, φ)) = (sin θ · Φ̇_⋆(θ)) e_φ(φ)`. -/
theorem zonalChartVelocity_eq {γ : ℝ} {cap : ZonalVortexCap}
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) (φ : ℝ) :
    zonalChartVelocity γ cap θ φ =
      (Real.sin θ * zonalAngularVel γ cap θ) • unitVecPhi φ := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  let M_cap : ℝ := ∑ k : Fin cap.numZones, |cap.omega k|
  have hstream : ∀ θ' φ',
      streamFunction
        (fun y : UnitSphere2 ↦ cap.profile y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2)
        (sphereChart1 θ' φ') =
      streamFunction cap.profile (sphereChart1 θ' 0) - γ * Real.cos θ' := by
    intro θ' φ'
    have hint : Integrable (fun y : UnitSphere2 ↦ greenKernel (sphereChart1 θ' φ') y *
        cap.profile y) sphereSurfaceMeasure :=
      ((integrable_greenKernel (sphereChart1 θ' φ')).bdd_mul (c := M_cap)
        (measurable_zonalCapProfile cap).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦
          by simpa [Real.norm_eq_abs] using zonalCapProfile_bdd cap y)).congr
        (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
    rw [streamFunction_vorticity_eq hint, streamFunction_zonalCapProfile_chart cap θ' φ']; rfl
  rw [zonalChartVelocity_def, orthoGradChart_def]
  have hphi_const : (fun φ' ↦ streamFunction
        (fun y : UnitSphere2 ↦ cap.profile y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2)
        (sphereChart1 θ φ')) =
      fun _ ↦ streamFunction cap.profile (sphereChart1 θ 0) - γ * Real.cos θ :=
    funext fun φ' ↦ hstream θ φ'
  have htheta_eq : (fun θ' ↦ streamFunction
        (fun y : UnitSphere2 ↦ cap.profile y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2)
        (sphereChart1 θ' φ)) =
      fun θ' ↦ streamFunction cap.profile (sphereChart1 θ' 0) - γ * Real.cos θ' :=
    funext fun θ' ↦ hstream θ' φ
  rw [hphi_const, htheta_eq, deriv_const']
  have hd_stream : DifferentiableAt ℝ (fun θ' ↦ streamFunction cap.profile (sphereChart1 θ' 0)) θ :=
    (hasDerivAt_streamFunction_curve (measurable_zonalCapProfile cap)
      (eLpNorm_zonalCapProfile_ne_top cap) (fun θ' ↦ hasDerivAt_sphereChart1_theta θ' 0)
      (continuous_unitVecTheta_theta 0) (fun θ' ↦ (unitVecTheta_norm θ' 0).le) θ).differentiableAt
  have hd_cos : DifferentiableAt ℝ (fun θ' ↦ γ * Real.cos θ') θ :=
    (Real.differentiableAt_cos).const_mul γ
  rw [deriv_fun_sub hd_stream hd_cos, deriv_streamFunction_zonalVortexCap cap hθ 0,
    deriv_const_mul_field, Real.deriv_cos, zonalAngularVel_def]
  have hcoeff : zonalStreamDeriv cap θ - γ * -Real.sin θ =
      Real.sin θ * ((Real.sin θ)⁻¹ * zonalStreamDeriv cap θ + γ) := by
    field_simp [hsin]; ring
  rw [hcoeff]; simp

/-! ### 3. Global Biot–Savart Evaluation for Zonal Caps, Poles, and Sine Lower Bound -/

/-- Global Biot–Savart velocity of a zonal vortex cap relative vorticity away from the poles:
`biotSavartSphere (ζ_⋆ + 2γ y₃) (ψ₁(θ, φ)) = (sin θ · Φ̇_⋆(θ)) e_φ(φ)`. -/
theorem zonalBiotSavart_eq {γ : ℝ} {cap : ZonalVortexCap} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (φ : ℝ) :
    biotSavartSphere
        (fun y : UnitSphere2 ↦ cap.profile y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2)
        (sphereChart1 θ φ) =
      (Real.sin θ * zonalAngularVel γ cap θ) • unitVecPhi φ := by
  let ω : UnitSphere2 → ℝ := fun y ↦ cap.profile y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2
  have hω_meas : Measurable ω := (measurable_zonalCapProfile cap).add (by fun_prop)
  have hω_top : eLpNorm ω ∞ sphereSurfaceMeasure ≠ ⊤ := by
    let M_cap : ℝ := (∑ k : Fin cap.numZones, |cap.omega k|) + 2 * |γ|
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M_cap)) ?_
    rw [eLpNorm_exponent_top hω_meas.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [ω, M_cap]
    have hy3 : |(y : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 := abs_coordThree_le_one_sphere y
    calc
      |cap.profile y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2|
        ≤ |cap.profile y| + |2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2| := abs_add_le _ _
      _ = |cap.profile y| + 2 * |γ| * |(y : EuclideanSpace ℝ (Fin 3)) 2| := by
          rw [abs_mul, abs_mul, abs_two]
      _ ≤ (∑ k : Fin cap.numZones, |cap.omega k|) + 2 * |γ| := by
          nlinarith [zonalCapProfile_bdd cap y, abs_nonneg γ]
  rw [biotSavartSphere_eq_orthoGradChart hω_meas hω_top hθ φ, ← zonalChartVelocity_def,
    zonalChartVelocity_eq hθ φ]

private lemma biotSavartSphere_zonal_pole (g : ℝ → ℝ) (p : UnitSphere2)
    (hp0 : (p : EuclideanSpace ℝ (Fin 3)) 0 = 0)
    (hp1 : (p : EuclideanSpace ℝ (Fin 3)) 1 = 0) :
    biotSavartSphere (fun y : UnitSphere2 ↦ g ((y : EuclideanSpace ℝ (Fin 3)) 2)) p = 0 := by
  let F : UnitSphere2 → EuclideanSpace ℝ (Fin 3) := fun y ↦
    (g ((y : EuclideanSpace ℝ (Fin 3)) 2) /
      ‖(p : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) •
        WithLp.toLp 2
          (crossProduct (p : EuclideanSpace ℝ (Fin 3)).ofLp
            (y : EuclideanSpace ℝ (Fin 3)).ofLp)
  rw [biotSavartSphere_def]
  change -(1 / (2 * Real.pi)) • ∫ y : UnitSphere2, F y ∂sphereSurfaceMeasure = 0
  let eJ := rotSphereEquiv reflXY
  have hmp : MeasurePreserving eJ sphereSurfaceMeasure sphereSurfaceMeasure :=
    linearIsometryEquiv_measurePreserving reflXY
  have hRp : reflXY (p : EuclideanSpace ℝ (Fin 3)) = (p : EuclideanSpace ℝ (Fin 3)) := by
    ext i; rw [reflXY_apply]; fin_cases i <;> simp [hp0, hp1]
  have hneg : ∀ y : UnitSphere2, F (eJ y) = -F y := by
    intro y
    have hdist : ‖(p : EuclideanSpace ℝ (Fin 3)) -
        ((eJ y : UnitSphere2) : EuclideanSpace ℝ (Fin 3))‖ =
        ‖(p : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ := by
      change ‖(p : EuclideanSpace ℝ (Fin 3)) - reflXY (y : EuclideanSpace ℝ (Fin 3))‖ = _
      conv_lhs => rw [← hRp, ← map_sub, reflXY.norm_map]
    have hy2 : ((eJ y : UnitSphere2) : EuclideanSpace ℝ (Fin 3)) 2 =
        (y : EuclideanSpace ℝ (Fin 3)) 2 := by
      change (reflXY (y : EuclideanSpace ℝ (Fin 3))) 2 = _; rw [reflXY_apply]; rfl
    have hcross : WithLp.toLp 2 (crossProduct (p : EuclideanSpace ℝ (Fin 3)).ofLp
          ((eJ y : UnitSphere2) : EuclideanSpace ℝ (Fin 3)).ofLp) =
        -(WithLp.toLp 2 (crossProduct (p : EuclideanSpace ℝ (Fin 3)).ofLp
          (y : EuclideanSpace ℝ (Fin 3)).ofLp)) := by
      ext i; rw [PiLp.neg_apply]
      change crossProduct (p : EuclideanSpace ℝ (Fin 3)).ofLp
          (reflXY (y : EuclideanSpace ℝ (Fin 3))).ofLp i =
        -(crossProduct (p : EuclideanSpace ℝ (Fin 3)).ofLp
          (y : EuclideanSpace ℝ (Fin 3)).ofLp i)
      rw [reflXY_apply]
      fin_cases i <;>
        simp [crossProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          hp0, hp1]
    dsimp only [F]; rw [hy2, hdist, hcross, smul_neg]
  have hself : (∫ y : UnitSphere2, F y ∂sphereSurfaceMeasure) =
      -(∫ y : UnitSphere2, F y ∂sphereSurfaceMeasure) := by
    calc
      ∫ y : UnitSphere2, F y ∂sphereSurfaceMeasure
        = ∫ y : UnitSphere2, F (eJ y) ∂sphereSurfaceMeasure := (hmp.integral_comp' F).symm
      _ = ∫ y : UnitSphere2, -F y ∂sphereSurfaceMeasure :=
          integral_congr_ae (Filter.Eventually.of_forall hneg)
      _ = -(∫ y : UnitSphere2, F y ∂sphereSurfaceMeasure) := integral_neg F
  have hzero : (∫ y : UnitSphere2, F y ∂sphereSurfaceMeasure) = 0 := by
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hself
    simp only [PiLp.neg_apply, PiLp.zero_apply] at hi ⊢; linarith
  rw [hzero, smul_zero]

/-- The global Biot–Savart velocity of any zonal function `y ↦ g (y₃)` vanishes at `northPole`. -/
theorem biotSavartSphere_zonal_northPole (g : ℝ → ℝ) :
    biotSavartSphere (fun y : UnitSphere2 ↦ g ((y : EuclideanSpace ℝ (Fin 3)) 2)) northPole = 0 :=
  biotSavartSphere_zonal_pole g northPole rfl rfl

/-- The global Biot–Savart velocity of any zonal function `y ↦ g (y₃)` vanishes at `southPole`. -/
theorem biotSavartSphere_zonal_southPole (g : ℝ → ℝ) :
    biotSavartSphere (fun y : UnitSphere2 ↦ g ((y : EuclideanSpace ℝ (Fin 3)) 2)) southPole = 0 :=
  biotSavartSphere_zonal_pole g southPole rfl rfl

/-- Uniform positive lower bound `min(sin θ_min, sin θ_max) ≤ sin θ` on
`[θ_min, θ_max] ⊂ (0, π)`. -/
lemma sin_ge_min_endpoints {θ_min θ_max θ : ℝ}
    (hmin : 0 < θ_min) (hmax : θ_max < Real.pi) (hθ : θ ∈ Icc θ_min θ_max) :
    min (Real.sin θ_min) (Real.sin θ_max) ≤ Real.sin θ := by
  have hpi := Real.pi_pos
  rcases le_total θ (Real.pi / 2) with hle | hge
  · calc
      min (Real.sin θ_min) (Real.sin θ_max) ≤ Real.sin θ_min := min_le_left _ _
      _ ≤ Real.sin θ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle hθ.1
  · calc
      min (Real.sin θ_min) (Real.sin θ_max) ≤ Real.sin θ_max := min_le_right _ _
      _ = Real.sin (Real.pi - θ_max) := (Real.sin_pi_sub θ_max).symm
      _ ≤ Real.sin (Real.pi - θ) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hθ.2])
      _ = Real.sin θ := Real.sin_pi_sub θ

end Papers.arxiv_2505_12197
