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

public import Papers.arxiv_2505_12197.VelocityEstimates
public import Papers.arxiv_2505_12197.AngleLift

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Unconditional Flow Confinement Near Monotone Zonal Vortex Caps

Unconditional proof of uniform co-latitudinal and longitudinal trajectory confinement near a
monotone zonal vortex cap (`Proposition \ref{prop confinement}`), deriving pole avoidance,
continuous polar-angle lifting, and uniqueness of the lifted angle directly from the Lagrangian
flow ODE and the unconditional velocity perturbation estimates.

## Main declarations

* `Papers.arxiv_2505_12197.flow_confinement`: unconditional uniform co-latitudinal and
  longitudinal trajectory confinement on `[0, T]` with derived pole avoidance and continuous angle
  lift (`Proposition \ref{prop confinement}`).
* `Papers.arxiv_2505_12197.flow_confinement_unique_lift`: convenience corollary asserting that
  any continuous angle lift starting at `φ_x` agrees with the confined lift from `flow_confinement`
  on `[0, T]` and satisfies the same longitudinal confinement estimate.

## Source correspondence

* `main.tex` (`arXiv:2505.12197`):
  - Section 3.1.2: Proposition 3.2.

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

/-! ### 1. Sphere Chart Reconstruction and Flow Derivative Identities -/

private lemma sphereChart1_arccos_of_polar {y : UnitSphere2} {φ : ℝ}
    (hpol : horizComplex y = ↑‖horizComplex y‖ * Complex.exp (↑φ * Complex.I)) :
    y = sphereChart1 (Real.arccos ((y : EuclideanSpace ℝ (Fin 3)) 2)) φ := by
  have hy_sq := unitSphere2_coord_sq_sum y
  have hz_le : (y : EuclideanSpace ℝ (Fin 3)) 2 ≤ 1 := by
    nlinarith [sq_nonneg ((y : EuclideanSpace ℝ (Fin 3)) 0),
      sq_nonneg ((y : EuclideanSpace ℝ (Fin 3)) 1),
      sq_nonneg ((y : EuclideanSpace ℝ (Fin 3)) 2 - 1)]
  have hz_ge : -1 ≤ (y : EuclideanSpace ℝ (Fin 3)) 2 := by
    nlinarith [sq_nonneg ((y : EuclideanSpace ℝ (Fin 3)) 0),
      sq_nonneg ((y : EuclideanSpace ℝ (Fin 3)) 1),
      sq_nonneg ((y : EuclideanSpace ℝ (Fin 3)) 2 + 1)]
  have hhc :
      horizComplex y =
        horizComplex (sphereChart1 (Real.arccos ((y : EuclideanSpace ℝ (Fin 3)) 2)) φ) := by
    rw [hpol, norm_horizComplex_eq_sin_arccos, horizComplex_sphereChart1]
  apply Subtype.ext; ext i; fin_cases i
  · exact congrArg Complex.re hhc
  · exact congrArg Complex.im hhc
  · simp [sphereChart1_coe_two, Real.cos_arccos hz_ge hz_le]

private lemma inner_velocity_flow_eq_zero {γ : ℝ} (sol : VortexCapSolution γ)
    {x : UnitSphere2} {s : ℝ} (hs : 0 ≤ s) :
    ⟪sol.velocity s (sol.flow s x), (sol.flow s x : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
  have hflow :
      HasDerivAt (fun r ↦ (sol.flow r x : EuclideanSpace ℝ (Fin 3)))
        (sol.velocity s (sol.flow s x)) s := sol.hasDerivAt_flow s hs x
  have hinner := hflow.inner ℝ hflow
  have hconst :
      (fun r ↦ ⟪(sol.flow r x : EuclideanSpace ℝ (Fin 3)),
        (sol.flow r x : EuclideanSpace ℝ (Fin 3))⟫_ℝ) = fun _ ↦ (1 : ℝ) := by
    ext r
    have hr : ‖(sol.flow r x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
    rw [real_inner_self_eq_norm_sq, hr, one_pow]
  have hzero :
      HasDerivAt
        (fun r ↦ ⟪(sol.flow r x : EuclideanSpace ℝ (Fin 3)),
          (sol.flow r x : EuclideanSpace ℝ (Fin 3))⟫_ℝ) 0 s := by
    rw [hconst]; exact hasDerivAt_const s (1 : ℝ)
  have heq := hinner.unique hzero
  rw [real_inner_comm (sol.flow s x : EuclideanSpace ℝ (Fin 3))] at heq
  rw [real_inner_comm]; linarith

private lemma neg_coordTwo_div_sin_eq_inner_unitVecTheta {θ φ : ℝ} (hsin : Real.sin θ ≠ 0)
    {u : EuclideanSpace ℝ (Fin 3)}
    (htan : ⟪u, (sphereChart1 θ φ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0) :
    -u 2 / Real.sin θ = ⟪u, unitVecTheta θ φ⟫_ℝ := by
  rw [eucl3_inner] at htan
  simp only [sphereChart1_coe_zero, sphereChart1_coe_one, sphereChart1_coe_two] at htan
  rw [eucl3_inner]
  have hv0 : (unitVecTheta θ φ) 0 = Real.cos θ * Real.cos φ := by
    rw [unitVecTheta_def]; simp [Geometry.Sphere.colatUnitTheta_def]
  have hv1 : (unitVecTheta θ φ) 1 = Real.cos θ * Real.sin φ := by
    rw [unitVecTheta_def]; simp [Geometry.Sphere.colatUnitTheta_def]
  have hv2 : (unitVecTheta θ φ) 2 = -Real.sin θ := by
    rw [unitVecTheta_def]; simp [Geometry.Sphere.colatUnitTheta_def]
  rw [hv0, hv1, hv2, div_eq_iff hsin]
  linear_combination -Real.cos θ * htan + u 2 * Real.sin_sq_add_cos_sq θ

private lemma hasDerivAt_colat_of_mem_Ioo {γ : ℝ} (sol : VortexCapSolution γ)
    {x : UnitSphere2} {s : ℝ} (hs : 0 ≤ s)
    (hmem : Real.arccos ((sol.flow s x : EuclideanSpace ℝ (Fin 3)) 2) ∈ Ioo (0 : ℝ) Real.pi) :
    ∃ φ : ℝ,
      sol.flow s x =
        sphereChart1 (Real.arccos ((sol.flow s x : EuclideanSpace ℝ (Fin 3)) 2)) φ ∧
      HasDerivAt (fun r ↦ Real.arccos ((sol.flow r x : EuclideanSpace ℝ (Fin 3)) 2))
        ⟪sol.velocity s (sol.flow s x),
          unitVecTheta (Real.arccos ((sol.flow s x : EuclideanSpace ℝ (Fin 3)) 2)) φ⟫_ℝ s := by
  set θ : ℝ := Real.arccos ((sol.flow s x : EuclideanSpace ℝ (Fin 3)) 2)
  set φ : ℝ := Complex.arg (horizComplex (sol.flow s x))
  have hy : sol.flow s x = sphereChart1 θ φ :=
    sphereChart1_arccos_of_polar (Complex.norm_mul_exp_arg_mul_I _).symm
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hmem
  have h1sub : 1 - ((sol.flow s x : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 = Real.sin θ ^ 2 := by
    rw [hy, sphereChart1_coe_two]; linarith [Real.sin_sq_add_cos_sq θ]
  have h1sub_pos : 0 < 1 - ((sol.flow s x : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 := by
    rw [h1sub]; exact sq_pos_of_pos hsin_pos
  have hz_ne_neg1 : (sol.flow s x : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1 := fun h ↦ by
    rw [h] at h1sub_pos; norm_num at h1sub_pos
  have hz_ne_one : (sol.flow s x : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := fun h ↦ by
    rw [h] at h1sub_pos; norm_num at h1sub_pos
  have hcoord2 :
      HasDerivAt (fun r ↦ (sol.flow r x : EuclideanSpace ℝ (Fin 3)) 2)
        ((sol.velocity s (sol.flow s x)) 2) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
      (sol.hasDerivAt_flow s hs x)
  have harccos :=
    HasDerivAt.comp (h₂ := Real.arccos) s (Real.hasDerivAt_arccos hz_ne_neg1 hz_ne_one) hcoord2
  have htan :
      ⟪sol.velocity s (sol.flow s x), (sphereChart1 θ φ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
    rw [← hy]; exact inner_velocity_flow_eq_zero sol hs
  refine ⟨φ, hy, harccos.congr_deriv ?_⟩
  rw [h1sub, Real.sqrt_sq hsin_pos.le,
    show -(1 / Real.sin θ) * (sol.velocity s (sol.flow s x)) 2 =
      -(sol.velocity s (sol.flow s x)) 2 / Real.sin θ by ring]
  exact neg_coordTwo_div_sin_eq_inner_unitVecTheta hsin_pos.ne' htan

private lemma continuous_horizComplex : Continuous horizComplex := by
  have hrew : horizComplex = fun y : UnitSphere2 ↦
      (↑((y : EuclideanSpace ℝ (Fin 3)) 0) : ℂ) +
        (↑((y : EuclideanSpace ℝ (Fin 3)) 1) : ℂ) * Complex.I := by
    ext y; apply Complex.ext <;> simp
  rw [hrew]; fun_prop

private lemma hasDerivAt_horizComplex_flow {γ : ℝ} (sol : VortexCapSolution γ)
    {x : UnitSphere2} {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun r ↦ horizComplex (sol.flow r x))
      ⟨(sol.velocity s (sol.flow s x)) 0, (sol.velocity s (sol.flow s x)) 1⟩ s := by
  have hc0 :
      HasDerivAt (fun r ↦ ((sol.flow r x : EuclideanSpace ℝ (Fin 3)) 0 : ℂ))
        ((sol.velocity s (sol.flow s x)) 0 : ℂ) s :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
        (sol.hasDerivAt_flow s hs x))
  have hc1 :
      HasDerivAt (fun r ↦ ((sol.flow r x : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I)
        (((sol.velocity s (sol.flow s x)) 1 : ℂ) * Complex.I) s :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
        (sol.hasDerivAt_flow s hs x))).mul_const Complex.I
  have hsum :
      HasDerivAt
        (fun r ↦ ((sol.flow r x : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
          ((sol.flow r x : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I)
        (((sol.velocity s (sol.flow s x)) 0 : ℂ) +
          ((sol.velocity s (sol.flow s x)) 1 : ℂ) * Complex.I) s := hc0.add hc1
  have hfun :
      (fun r ↦ ((sol.flow r x : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
        ((sol.flow r x : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I) =
      fun r ↦ horizComplex (sol.flow r x) := by ext r; apply Complex.ext <;> simp
  rw [hfun] at hsum
  exact hsum.congr_deriv (Complex.ext (by simp) (by simp))

private lemma im_div_horizComplex_eq {θ φ : ℝ} (hsin : Real.sin θ ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ((⟨v 0, v 1⟩ : ℂ) / horizComplex (sphereChart1 θ φ)).im =
      (Real.sin θ)⁻¹ * ⟪v, unitVecPhi φ⟫_ℝ := by
  rw [Complex.div_im, Complex.normSq_apply, horizComplex_re, horizComplex_im,
    sphereChart1_coe_zero, sphereChart1_coe_one, eucl3_inner]
  have hv0 : (unitVecPhi φ) 0 = -Real.sin φ := by
    rw [unitVecPhi_def]; simp [Geometry.Sphere.unitTangentPhi_def]
  have hv1 : (unitVecPhi φ) 1 = Real.cos φ := by
    rw [unitVecPhi_def]; simp [Geometry.Sphere.unitTangentPhi_def]
  have hv2 : (unitVecPhi φ) 2 = 0 := by
    rw [unitVecPhi_def]; simp [Geometry.Sphere.unitTangentPhi_def]
  rw [hv0, hv1, hv2, show Real.sin θ * Real.cos φ * (Real.sin θ * Real.cos φ) +
      Real.sin θ * Real.sin φ * (Real.sin θ * Real.sin φ) = Real.sin θ ^ 2 by
    linear_combination Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq φ]
  field_simp [hsin]; ring

/-! ### 2. Auxiliary `L^∞` and Zonal Angular Velocity Lipschitz Estimates -/

private lemma eLpNorm_absVort_sub_profile_toReal_le {γ : ℝ} {cap : ZonalVortexCap}
    (sol : VortexCapSolution γ) {M : ℝ} (hM : 0 ≤ M)
    (hinit_bdd : ∀ x : UnitSphere2, |sol.absVort0 x| ≤ M) {s : ℝ} (hs : 0 ≤ s) :
    (eLpNorm (fun y : UnitSphere2 ↦ sol.absVort s y - cap.profile y) ∞
      sphereSurfaceMeasure).toReal ≤ M + ∑ k : Fin cap.numZones, |cap.omega k| := by
  set M_cap : ℝ := ∑ k : Fin cap.numZones, |cap.omega k|
  have hM_cap : 0 ≤ M_cap := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have htop :
      eLpNorm (fun y ↦ sol.absVort s y - cap.profile y) ∞ sphereSurfaceMeasure ≤
        ENNReal.ofReal (M + M_cap) := by
    rw [eLpNorm_exponent_top]
    · refine eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs]
      obtain ⟨y₀, hy₀⟩ := (sol.bijective_flow s hs).2 y
      have hsol_y : |sol.absVort s y| ≤ M := by
        rw [← hy₀, sol.absVort_flow_eq hs y₀]; exact hinit_bdd y₀
      linarith [abs_sub (sol.absVort s y) (cap.profile y), zonalCapProfile_bdd cap y]
    · exact ((sol.measurable_absVort hs).sub
        (measurable_zonalCapProfile cap)).aestronglyMeasurable
  have htop_ne :
      eLpNorm (fun y ↦ sol.absVort s y - cap.profile y) ∞ sphereSurfaceMeasure ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M + M_cap)) htop
  exact ((ENNReal.toReal_le_toReal htop_ne
    (ENNReal.ofReal_ne_top (r := M + M_cap))).mpr htop).trans
    (by simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ M + M_cap)])

private lemma abs_zonalAngularVel_sub_le {γ : ℝ} {cap : ZonalVortexCap}
    {m B_star : ℝ} {M_star : NNReal} (hm_pos : 0 < m) (hB_nonneg : 0 ≤ B_star)
    {θ₁ θ₂ : ℝ} (hsin₁ : m / 2 ≤ Real.sin θ₁) (hsin₂ : m ≤ Real.sin θ₂)
    (hlip : |zonalStreamDeriv cap θ₁ - zonalStreamDeriv cap θ₂| ≤ (M_star : ℝ) * |θ₁ - θ₂|)
    (hB : |zonalStreamDeriv cap θ₂| ≤ B_star) :
    |zonalAngularVel γ cap θ₁ - zonalAngularVel γ cap θ₂| ≤
      ((2 / m) * (M_star : ℝ) + B_star * (4 / m ^ 2) + 1) * |θ₁ - θ₂| := by
  have hsin₁_pos : 0 < Real.sin θ₁ := lt_of_lt_of_le (half_pos hm_pos) hsin₁
  have hsin₂_pos : 0 < Real.sin θ₂ := lt_of_lt_of_le hm_pos hsin₂
  have hsplit :
      zonalAngularVel γ cap θ₁ - zonalAngularVel γ cap θ₂ =
        (zonalStreamDeriv cap θ₁ - zonalStreamDeriv cap θ₂) / Real.sin θ₁ +
        zonalStreamDeriv cap θ₂ *
          ((Real.sin θ₂ - Real.sin θ₁) / (Real.sin θ₁ * Real.sin θ₂)) := by
    rw [zonalAngularVel_def, zonalAngularVel_def]
    field_simp [hsin₁_pos.ne', hsin₂_pos.ne']; ring
  rw [hsplit]
  have ha :
      |(zonalStreamDeriv cap θ₁ - zonalStreamDeriv cap θ₂) / Real.sin θ₁| ≤
        ((2 / m) * (M_star : ℝ)) * |θ₁ - θ₂| := by
    rw [abs_div, abs_of_pos hsin₁_pos]
    have hinv_le : 1 / Real.sin θ₁ ≤ 2 / m := by rw [div_le_div_iff₀ hsin₁_pos hm_pos]; linarith
    calc
      |zonalStreamDeriv cap θ₁ - zonalStreamDeriv cap θ₂| / Real.sin θ₁
        = (1 / Real.sin θ₁) * |zonalStreamDeriv cap θ₁ - zonalStreamDeriv cap θ₂| := by ring
      _ ≤ (2 / m) * ((M_star : ℝ) * |θ₁ - θ₂|) :=
          mul_le_mul hinv_le hlip (abs_nonneg _) (by positivity)
      _ = ((2 / m) * (M_star : ℝ)) * |θ₁ - θ₂| := by ring
  have hb :
      |zonalStreamDeriv cap θ₂ *
          ((Real.sin θ₂ - Real.sin θ₁) / (Real.sin θ₁ * Real.sin θ₂))| ≤
        (B_star * (4 / m ^ 2)) * |θ₁ - θ₂| := by
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hsin₁_pos hsin₂_pos)]
    have hsin_lip : |Real.sin θ₂ - Real.sin θ₁| ≤ |θ₁ - θ₂| := by
      have h := Real.lipschitzWith_sin.dist_le_mul θ₂ θ₁
      rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_comm θ₂ θ₁] at h
    have hden : m ^ 2 / 2 ≤ Real.sin θ₁ * Real.sin θ₂ := by nlinarith
    have hfrac :
        |Real.sin θ₂ - Real.sin θ₁| / (Real.sin θ₁ * Real.sin θ₂) ≤
          (4 / m ^ 2) * |θ₁ - θ₂| := by
      calc
        |Real.sin θ₂ - Real.sin θ₁| / (Real.sin θ₁ * Real.sin θ₂)
          ≤ |θ₁ - θ₂| / (Real.sin θ₁ * Real.sin θ₂) :=
            div_le_div_of_nonneg_right hsin_lip (mul_pos hsin₁_pos hsin₂_pos).le
        _ ≤ |θ₁ - θ₂| / (m ^ 2 / 2) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
        _ = (2 / m ^ 2) * |θ₁ - θ₂| := by field_simp [hm_pos.ne']
        _ ≤ (4 / m ^ 2) * |θ₁ - θ₂| :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg m)) (abs_nonneg _)
    calc
      |zonalStreamDeriv cap θ₂| * (|Real.sin θ₂ - Real.sin θ₁| / (Real.sin θ₁ * Real.sin θ₂))
        ≤ B_star * ((4 / m ^ 2) * |θ₁ - θ₂|) :=
          mul_le_mul hB hfrac (by positivity) hB_nonneg
      _ = (B_star * (4 / m ^ 2)) * |θ₁ - θ₂| := by ring
  calc
    |(zonalStreamDeriv cap θ₁ - zonalStreamDeriv cap θ₂) / Real.sin θ₁ +
        zonalStreamDeriv cap θ₂ *
          ((Real.sin θ₂ - Real.sin θ₁) / (Real.sin θ₁ * Real.sin θ₂))|
      ≤ |(zonalStreamDeriv cap θ₁ - zonalStreamDeriv cap θ₂) / Real.sin θ₁| +
          |zonalStreamDeriv cap θ₂ *
            ((Real.sin θ₂ - Real.sin θ₁) / (Real.sin θ₁ * Real.sin θ₂))| := abs_add_le _ _
    _ ≤ ((2 / m) * (M_star : ℝ)) * |θ₁ - θ₂| + (B_star * (4 / m ^ 2)) * |θ₁ - θ₂| :=
        add_le_add ha hb
    _ ≤ ((2 / m) * (M_star : ℝ) + B_star * (4 / m ^ 2) + 1) * |θ₁ - θ₂| := by
        nlinarith [abs_nonneg (θ₁ - θ₂)]

/-! ### 3. Unconditional Flow Confinement (`Proposition \ref{prop confinement}`) -/

/-- Unconditional uniform co-latitudinal and longitudinal trajectory confinement near a monotone
zonal vortex cap (`Proposition \ref{prop confinement}`), deriving pole avoidance and a continuous
angle lift directly from the Lagrangian flow. -/
theorem flow_confinement {γ : ℝ} {cap : ZonalVortexCap}
    (hmono : cap.IsMonotone γ)
    {M : ℝ} (hM : 1 ≤ M) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {θ_min θ_max : ℝ} (hmin : 0 < θ_min) (hminmax : θ_min < θ_max) (hmax : θ_max < Real.pi) :
    ∃ ξ₀ > 0, ∀ {T : ℝ}, T₀ ≤ T → ∀ {ξ : ℝ}, 0 < ξ → ξ ≤ ξ₀ →
      ∃ δ₂ > 0, ∀ sol : VortexCapSolution γ,
        (∫ x : UnitSphere2, |sol.absVort0 x - cap.profile x| ∂sphereSurfaceMeasure) < δ₂ →
        (∀ x : UnitSphere2, |sol.absVort0 x| ≤ M) →
        ∀ {x : UnitSphere2} {θ_x φ_x : ℝ},
          x = sphereChart1 θ_x φ_x →
          θ_x ∈ Set.Icc θ_min θ_max →
          ∃ Φ : ℝ → ℝ,
            ContinuousOn Φ (Set.Icc (0 : ℝ) T) ∧
            Φ 0 = φ_x ∧
            (∀ t ∈ Set.Icc (0 : ℝ) T,
              Real.arccos ((sol.flow t x : EuclideanSpace ℝ (Fin 3)) 2) ∈
                Set.Ioo (0 : ℝ) Real.pi) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) T,
              sol.flow t x = sphereChart1
                (Real.arccos ((sol.flow t x : EuclideanSpace ℝ (Fin 3)) 2)) (Φ t)) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) T,
              |Real.arccos ((sol.flow t x : EuclideanSpace ℝ (Fin 3)) 2) - θ_x| ≤ ξ ∧
              |Φ t - (zonalAngularVel γ cap θ_x * t + φ_x)| ≤
                ξ / (min (Real.sin θ_min) (Real.sin θ_max)) ^ 2) := by
  let m : ℝ := min (Real.sin θ_min) (Real.sin θ_max)
  have hm_pos : 0 < m :=
    lt_min (Real.sin_pos_of_pos_of_lt_pi hmin (lt_trans hminmax hmax))
      (Real.sin_pos_of_pos_of_lt_pi (lt_trans hmin hminmax) hmax)
  let θ_lo : ℝ := θ_min / 2
  let θ_hi : ℝ := (θ_max + Real.pi) / 2
  have hlo_pos : 0 < θ_lo := half_pos hmin
  have hhi_lt_pi : θ_hi < Real.pi := by dsimp only [θ_hi]; linarith
  have hlo_le_hi : θ_lo ≤ θ_hi := by dsimp only [θ_lo, θ_hi]; linarith
  obtain ⟨M_star, hM_star⟩ :=
    exists_lipschitzOnWith_zonalStreamDeriv cap hlo_pos hlo_le_hi hhi_lt_pi
  have hB_above : BddAbove ((fun θ ↦ |zonalStreamDeriv cap θ|) '' Icc θ_lo θ_hi) :=
    (isCompact_Icc.image_of_continuousOn
      (continuous_abs.comp_continuousOn
        ((continuousOn_zonalStreamDeriv cap).mono
          (fun θ hθ ↦ ⟨lt_of_lt_of_le hlo_pos hθ.1, lt_of_le_of_lt hθ.2 hhi_lt_pi⟩)))).bddAbove
  let B_star : ℝ := max 0 (sSup ((fun θ ↦ |zonalStreamDeriv cap θ|) '' Icc θ_lo θ_hi))
  have hB_star_bdd : ∀ θ ∈ Icc θ_lo θ_hi, |zonalStreamDeriv cap θ| ≤ B_star := fun θ hθ ↦
    le_trans (le_csSup hB_above ⟨θ, hθ, rfl⟩) (le_max_right _ _)
  let ξ₀ : ℝ := min (min (θ_min / 2) ((Real.pi - θ_max) / 2)) (m / 2)
  have hξ₀_pos : 0 < ξ₀ :=
    lt_min (lt_min (half_pos hmin) (half_pos (sub_pos.mpr hmax))) (half_pos hm_pos)
  refine ⟨ξ₀, hξ₀_pos, fun {T} hT_ge {ξ} hξ hξ_le ↦ ?_⟩
  have hT : 0 < T := lt_of_lt_of_le hT₀ hT_ge
  let M_cap : ℝ := ∑ k : Fin cap.numZones, |cap.omega k|
  have hM_cap_nonneg : 0 ≤ M_cap := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let S_bound : ℝ := Real.sqrt (M + M_cap) + 1
  have hS_pos : 0 < S_bound := by positivity
  let L_ang : ℝ := (2 / m) * (M_star : ℝ) + B_star * (4 / m ^ 2) + 1
  have hL_pos : 0 < L_ang := by have : 0 ≤ B_star := le_max_left _ _; positivity
  let ε_vel : ℝ := min (ξ / (2 * T * S_bound))
    (min ((ξ / m ^ 2) / (2 * T * (2 / m) * S_bound))
      ((ξ / m ^ 2) / (2 * T * L_ang * T * S_bound)))
  have hε_vel_pos : 0 < ε_vel :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε1 : ε_vel ≤ ξ / (2 * T * S_bound) := min_le_left _ _
  have hε2 : ε_vel ≤ (ξ / m ^ 2) / (2 * T * (2 / m) * S_bound) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hε3 : ε_vel ≤ (ξ / m ^ 2) / (2 * T * L_ang * T * S_bound) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := velocity_diff_chart_norm_le_vortexCap hmono hε_vel_pos
  refine ⟨δ₂, hδ₂_pos, fun sol hinit hinit_bdd {x θ_x φ_x} hx hθ_x ↦ ?_⟩
  have hvel_bound : ∀ s ∈ Icc (0 : ℝ) T, ∀ θ ∈ Ioo (0 : ℝ) Real.pi, ∀ φ : ℝ,
      ‖sol.velocity s (sphereChart1 θ φ) - zonalChartVelocity γ cap θ φ‖ ≤ ε_vel * S_bound := by
    intro s hs θ hθ φ
    have hLinf := eLpNorm_absVort_sub_profile_toReal_le (cap := cap) sol (by linarith)
      hinit_bdd hs.1
    calc
      ‖sol.velocity s (sphereChart1 θ φ) - zonalChartVelocity γ cap θ φ‖
        ≤ ε_vel * Real.sqrt
            (eLpNorm (fun y ↦ sol.absVort s y - cap.profile y) ∞
              sphereSurfaceMeasure).toReal := hδ₂ sol hinit s hs.1 θ hθ φ
      _ ≤ ε_vel * Real.sqrt (M + M_cap) := by gcongr
      _ ≤ ε_vel * S_bound := by dsimp only [S_bound]; nlinarith
  set Θ : ℝ → ℝ := fun r ↦ Real.arccos ((sol.flow r x : EuclideanSpace ℝ (Fin 3)) 2)
  have hflow_cont : ContinuousOn (fun r ↦ sol.flow r x) (Icc (0 : ℝ) T) :=
    sol.continuousOn_flow.comp (continuousOn_id.prodMk continuousOn_const)
      fun r hr ↦ ⟨hr.1, Set.mem_univ _⟩
  have hΘ_cont : ContinuousOn Θ (Icc (0 : ℝ) T) :=
    Real.continuous_arccos.comp_continuousOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn
        (continuous_subtype_val.comp_continuousOn hflow_cont))
  have hΘ0 : Θ 0 = θ_x := by
    dsimp only [Θ]
    rw [sol.flow_zero, hx, sphereChart1_coe_two,
      Real.arccos_cos (by linarith [hθ_x.1]) (by linarith [hθ_x.2])]
  have hclose_mem : ∀ {θ : ℝ}, |θ - θ_x| ≤ ξ → θ ∈ Icc θ_lo θ_hi := fun hθ ↦ by
    have hab := abs_le.mp (le_trans hθ hξ_le)
    have hξ₀_1 : ξ₀ ≤ θ_min / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hξ₀_2 : ξ₀ ≤ (Real.pi - θ_max) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    exact ⟨by dsimp only [θ_lo]; linarith [hθ_x.1, hab.1],
      by dsimp only [θ_hi]; linarith [hθ_x.2, hab.2]⟩
  have hext_open : ∀ {θ : ℝ}, θ ∈ Icc θ_lo θ_hi → θ ∈ Ioo (0 : ℝ) Real.pi := fun hθ ↦
    ⟨lt_of_lt_of_le hlo_pos hθ.1, lt_of_le_of_lt hθ.2 hhi_lt_pi⟩
  have hderiv_Θ_bound : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) T → Θ s ∈ Ioo (0 : ℝ) Real.pi →
      ∃ dΘ : ℝ, HasDerivAt Θ dΘ s ∧ ‖dΘ‖ ≤ ε_vel * S_bound := by
    intro s hs hmem
    obtain ⟨φ, hy, hder⟩ := hasDerivAt_colat_of_mem_Ioo sol hs.1 hmem
    refine ⟨⟪sol.velocity s (sol.flow s x), unitVecTheta (Θ s) φ⟫_ℝ, hder, ?_⟩
    rw [Real.norm_eq_abs, hy]
    have horth : ⟪zonalChartVelocity γ cap (Θ s) φ, unitVecTheta (Θ s) φ⟫_ℝ = 0 := by
      rw [zonalChartVelocity_eq hmem φ, inner_smul_left, real_inner_comm,
        inner_unitVecTheta_unitVecPhi]; simp
    rw [show ⟪sol.velocity s (sphereChart1 (Θ s) φ), unitVecTheta (Θ s) φ⟫_ℝ =
        ⟪sol.velocity s (sphereChart1 (Θ s) φ) - zonalChartVelocity γ cap (Θ s) φ,
          unitVecTheta (Θ s) φ⟫_ℝ by rw [inner_sub_left, horth, sub_zero]]
    exact (abs_real_inner_le_norm _ _).trans
      (by rw [unitVecTheta_norm, mul_one]; exact hvel_bound s hs (Θ s) hmem φ)
  have hε1_mul : T * (ε_vel * S_bound) ≤ ξ / 2 := by
    have hmul : ε_vel * (2 * T * S_bound) ≤ ξ := (le_div_iff₀ (by positivity)).mp hε1
    linarith [show 2 * (T * (ε_vel * S_bound)) = ε_vel * (2 * T * S_bound) by ring]
  -- Exit-time bootstrap showing `|Θ s - θ_x| < ξ` on all of `[0, T]`
  have hcolat_lt : ∀ s ∈ Icc (0 : ℝ) T, |Θ s - θ_x| < ξ := by
    let E : Set ℝ := Icc (0 : ℝ) T ∩ (fun s ↦ |Θ s - θ_x|) ⁻¹' Ici ξ
    have hE_empty : E = ∅ := by
      by_contra hE_ne
      have hE_nonempty : E.Nonempty := Set.nonempty_iff_ne_empty.mpr hE_ne
      have hdiff_cont : ContinuousOn (fun s ↦ |Θ s - θ_x|) (Icc (0 : ℝ) T) :=
        (hΘ_cont.sub continuousOn_const).abs
      have hE_closed : IsClosed E :=
        hdiff_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hE_bdd : BddBelow E := ⟨0, fun s hs ↦ hs.1.1⟩
      set tStar : ℝ := sInf E
      have htStar_mem : tStar ∈ E := hE_closed.csInf_mem hE_nonempty hE_bdd
      have htStar_Icc : tStar ∈ Icc (0 : ℝ) T := htStar_mem.1
      have htStar_ge : ξ ≤ |Θ tStar - θ_x| := htStar_mem.2
      have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_Icc.1 fun h0 ↦ by
        have : |Θ tStar - θ_x| = 0 := by rw [← h0, hΘ0, sub_self, abs_zero]
        linarith
      have hIco_lt : ∀ s ∈ Ico (0 : ℝ) tStar, |Θ s - θ_x| < ξ := fun s hs ↦ by
        by_contra hnot; push Not at hnot
        exact not_lt_of_ge (csInf_le hE_bdd ⟨⟨hs.1, le_trans hs.2.le htStar_Icc.2⟩, hnot⟩) hs.2
      have htStar_le : |Θ tStar - θ_x| ≤ ξ := by
        have hcl : tStar ∈ closure (Ico (0 : ℝ) tStar) := by
          rw [closure_Ico htStar_pos.ne]; exact right_mem_Icc.mpr htStar_pos.le
        have : (𝓝[Ico (0 : ℝ) tStar] tStar).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
        have h1 : ContinuousWithinAt (fun s ↦ |Θ s - θ_x|) (Ico (0 : ℝ) tStar) tStar :=
          ((hdiff_cont.mono (Icc_subset_Icc_right htStar_Icc.2)) tStar
            (right_mem_Icc.mpr htStar_pos.le)).mono Ico_subset_Icc_self
        exact le_of_tendsto h1
          (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hIco_lt s hs).le)
      have hIcc_le : ∀ s ∈ Icc (0 : ℝ) tStar, |Θ s - θ_x| ≤ ξ := fun s hs ↦
        (eq_or_lt_of_le hs.2).elim (fun h ↦ h ▸ htStar_le) (fun hlt ↦ (hIco_lt s ⟨hs.1, hlt⟩).le)
      have hderiv_sub : ∀ s ∈ Icc (0 : ℝ) tStar,
          ∃ dΘ : ℝ, HasDerivWithinAt Θ dΘ (Icc (0 : ℝ) tStar) s ∧ ‖dΘ‖ ≤ ε_vel * S_bound := by
        intro s hs
        obtain ⟨dΘ, hdΘ, hbd⟩ := hderiv_Θ_bound
          (Icc_subset_Icc_right htStar_Icc.2 hs) (hext_open (hclose_mem (hIcc_le s hs)))
        exact ⟨dΘ, hdΘ.hasDerivWithinAt, hbd⟩
      choose dΘ hdΘ hdΘ_bd using hderiv_sub
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Θ) (f' := fun s ↦ if hs : s ∈ Icc (0 : ℝ) tStar then dΘ s hs else 0)
        (fun s hs ↦ by simp only [hs, ↓reduceDIte]; exact hdΘ s hs)
        (fun s hs ↦ by simp only [hs, ↓reduceDIte]; exact hdΘ_bd s hs)
        (convex_Icc (0 : ℝ) tStar) (left_mem_Icc.mpr htStar_pos.le)
        (right_mem_Icc.mpr htStar_pos.le)
      rw [hΘ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos htStar_pos] at hmvt
      have hle_half : |Θ tStar - θ_x| ≤ ξ / 2 :=
        hmvt.trans ((mul_le_mul_of_nonneg_left htStar_Icc.2 (by positivity)).trans
          (by linarith [hε1_mul]))
      linarith
    intro s hs
    by_contra hnot; push Not at hnot
    have hsE : s ∈ E := ⟨hs, hnot⟩
    rw [hE_empty] at hsE; exact hsE
  have hcolat : ∀ s ∈ Icc (0 : ℝ) T, |Θ s - θ_x| ≤ ξ := fun s hs ↦ (hcolat_lt s hs).le
  have hΘ_ext : ∀ s ∈ Icc (0 : ℝ) T, Θ s ∈ Icc θ_lo θ_hi := fun s hs ↦ hclose_mem (hcolat s hs)
  have hΘ_open : ∀ s ∈ Icc (0 : ℝ) T, Θ s ∈ Ioo (0 : ℝ) Real.pi := fun s hs ↦
    hext_open (hΘ_ext s hs)
  have hcolat_T : ∀ s ∈ Icc (0 : ℝ) T, |Θ s - θ_x| ≤ T * (ε_vel * S_bound) := by
    have hderiv_all : ∀ s ∈ Icc (0 : ℝ) T,
        ∃ dΘ : ℝ, HasDerivWithinAt Θ dΘ (Icc (0 : ℝ) T) s ∧ ‖dΘ‖ ≤ ε_vel * S_bound := by
      intro s hs
      obtain ⟨dΘ, hdΘ, hbd⟩ := hderiv_Θ_bound hs (hΘ_open s hs)
      exact ⟨dΘ, hdΘ.hasDerivWithinAt, hbd⟩
    choose dΘ hdΘ hdΘ_bd using hderiv_all
    intro s hs
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Θ) (f' := fun r ↦ if hr : r ∈ Icc (0 : ℝ) T then dΘ r hr else 0)
      (fun r hr ↦ by simp only [hr, ↓reduceDIte]; exact hdΘ r hr)
      (fun r hr ↦ by simp only [hr, ↓reduceDIte]; exact hdΘ_bd r hr)
      (convex_Icc (0 : ℝ) T) (left_mem_Icc.mpr hT.le) hs
    rw [hΘ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1] at hmvt
    exact hmvt.trans (by nlinarith [hs.2, mul_nonneg hε_vel_pos.le hS_pos.le])
  -- Continuous angle lift and longitudinal MVT bound
  set w : ℝ → ℂ := fun s ↦ horizComplex (sol.flow s x)
  have hw_cont : ContinuousOn w (Icc (0 : ℝ) T) :=
    continuous_horizComplex.comp_continuousOn hflow_cont
  have hw_ne : ∀ s ∈ Icc (0 : ℝ) T, w s ≠ 0 := fun s hs ↦ by
    rw [← norm_pos_iff]; dsimp only [w]; rw [norm_horizComplex_eq_sin_arccos]
    exact Real.sin_pos_of_mem_Ioo (hΘ_open s hs)
  have hw0 : w 0 = ↑‖w 0‖ * Complex.exp (↑φ_x * Complex.I) := by
    dsimp only [w]
    rw [norm_horizComplex_eq_sin_arccos, sol.flow_zero, hx, sphereChart1_coe_two,
      Real.arccos_cos (by linarith [hθ_x.1]) (by linarith [hθ_x.2]), horizComplex_sphereChart1]
  obtain ⟨Φ, hΦ_cont, hΦ0, hΦ_pol⟩ := exists_continuous_angleLift hT.le hw_cont hw_ne hw0
  have hΦ_lift : ∀ s ∈ Icc (0 : ℝ) T, sol.flow s x = sphereChart1 (Θ s) (Φ s) := fun s hs ↦
    sphereChart1_arccos_of_polar (hΦ_pol s hs)
  have hθ_x_ext : θ_x ∈ Icc θ_lo θ_hi :=
    ⟨by dsimp only [θ_lo]; linarith [hθ_x.1], by dsimp only [θ_hi]; linarith [hθ_x.2]⟩
  have hsin_x_ge : m ≤ Real.sin θ_x := sin_ge_min_endpoints hmin hmax hθ_x
  let dΦ : ℝ → ℝ := fun s ↦
    (Real.sin (Θ s))⁻¹ * ⟪sol.velocity s (sphereChart1 (Θ s) (Φ s)), unitVecPhi (Φ s)⟫_ℝ
  have hΦ_deriv : ∀ s ∈ Icc (0 : ℝ) T, HasDerivWithinAt Φ (dΦ s) (Icc (0 : ℝ) T) s := by
    intro s hs
    refine (hasDerivWithinAt_angleLift hw_ne hΦ_cont hΦ_pol hs
      (hasDerivAt_horizComplex_flow sol hs.1)).congr_deriv ?_
    dsimp only [w, dΦ]; rw [hΦ_lift s hs]
    exact im_div_horizComplex_eq (Real.sin_pos_of_mem_Ioo (hΘ_open s hs)).ne' _
  have hdΦ_bound : ∀ s ∈ Icc (0 : ℝ) T,
      |dΦ s - zonalAngularVel γ cap θ_x| ≤ (ξ / m ^ 2) / T := by
    intro s hs
    have hΘs_le_ξ₀ : |Θ s - θ_x| ≤ ξ₀ := le_trans (hcolat s hs) hξ_le
    have hsin_s_ge : m / 2 ≤ Real.sin (Θ s) := by
      have hlip := Real.lipschitzWith_sin.dist_le_mul (Θ s) θ_x
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hlip
      have hab := abs_le.mp hlip
      have hξ₀_3 : ξ₀ ≤ m / 2 := min_le_right _ _
      linarith [hab.1]
    have hsin_s_pos : 0 < Real.sin (Θ s) := lt_of_lt_of_le (half_pos hm_pos) hsin_s_ge
    have hvel_ang :
        zonalAngularVel γ cap (Θ s) =
          (Real.sin (Θ s))⁻¹ *
            ⟪zonalChartVelocity γ cap (Θ s) (Φ s), unitVecPhi (Φ s)⟫_ℝ := by
      rw [zonalChartVelocity_eq (hΘ_open s hs) (Φ s), inner_smul_left,
        real_inner_self_eq_norm_sq, unitVecPhi_norm]
      simp [inv_mul_cancel_left₀ hsin_s_pos.ne']
    have hterm1 : |dΦ s - zonalAngularVel γ cap (Θ s)| ≤ (2 / m) * (ε_vel * S_bound) := by
      dsimp only [dΦ]
      rw [hvel_ang, ← mul_sub, ← inner_sub_left, abs_mul, abs_of_pos (inv_pos.mpr hsin_s_pos)]
      have hcs :
          |⟪sol.velocity s (sphereChart1 (Θ s) (Φ s)) - zonalChartVelocity γ cap (Θ s) (Φ s),
              unitVecPhi (Φ s)⟫_ℝ| ≤ ε_vel * S_bound :=
        (abs_real_inner_le_norm _ _).trans
          (by rw [unitVecPhi_norm, mul_one]; exact hvel_bound s hs (Θ s) (hΘ_open s hs) (Φ s))
      have hinv_le : (Real.sin (Θ s))⁻¹ ≤ 2 / m := by
        rw [inv_eq_one_div, div_le_div_iff₀ hsin_s_pos hm_pos]; linarith
      exact mul_le_mul hinv_le hcs (abs_nonneg _) (by positivity)
    have hterm2 :
        |zonalAngularVel γ cap (Θ s) - zonalAngularVel γ cap θ_x| ≤ L_ang * |Θ s - θ_x| := by
      have hlip := hM_star.dist_le_mul (Θ s) (hΘ_ext s hs) θ_x hθ_x_ext
      rw [Real.dist_eq, Real.dist_eq] at hlip
      exact abs_zonalAngularVel_sub_le hm_pos (le_max_left _ _) hsin_s_ge hsin_x_ge hlip
        (hB_star_bdd θ_x hθ_x_ext)
    have hb1 : (2 / m) * (ε_vel * S_bound) ≤ ((ξ / m ^ 2) / T) / 2 := by
      have hmul : ε_vel * (2 * T * (2 / m) * S_bound) ≤ ξ / m ^ 2 :=
        (le_div_iff₀ (by positivity)).mp hε2
      rw [le_div_iff₀ zero_lt_two, le_div_iff₀ hT]
      linarith [show 2 * T * (2 / m) * S_bound * ε_vel =
        ε_vel * (2 * T * (2 / m) * S_bound) by ring]
    have hb2 : L_ang * |Θ s - θ_x| ≤ ((ξ / m ^ 2) / T) / 2 := by
      have hmul : ε_vel * (2 * T * L_ang * T * S_bound) ≤ ξ / m ^ 2 :=
        (le_div_iff₀ (by positivity)).mp hε3
      refine (mul_le_mul_of_nonneg_left (hcolat_T s hs) hL_pos.le).trans ?_
      rw [le_div_iff₀ zero_lt_two, le_div_iff₀ hT]
      linarith [show 2 * T * (L_ang * (T * (ε_vel * S_bound))) =
        ε_vel * (2 * T * L_ang * T * S_bound) by ring]
    calc
      |dΦ s - zonalAngularVel γ cap θ_x|
        = |(dΦ s - zonalAngularVel γ cap (Θ s)) +
            (zonalAngularVel γ cap (Θ s) - zonalAngularVel γ cap θ_x)| := by ring_nf
      _ ≤ |dΦ s - zonalAngularVel γ cap (Θ s)| +
            |zonalAngularVel γ cap (Θ s) - zonalAngularVel γ cap θ_x| := abs_add_le _ _
      _ ≤ ((ξ / m ^ 2) / T) / 2 + ((ξ / m ^ 2) / T) / 2 :=
            add_le_add (le_trans hterm1 hb1) (le_trans hterm2 hb2)
      _ = (ξ / m ^ 2) / T := add_halves _
  let g : ℝ → ℝ := fun s ↦ Φ s - (zonalAngularVel γ cap θ_x * s + φ_x)
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (dΦ s - zonalAngularVel γ cap θ_x) (Icc (0 : ℝ) T) s := fun s hs ↦
    (hΦ_deriv s hs).sub
      (by simpa using ((hasDerivAt_id s).const_mul (zonalAngularVel γ cap θ_x)).add_const φ_x
        : HasDerivAt (fun r : ℝ ↦ zonalAngularVel γ cap θ_x * r + φ_x)
            (zonalAngularVel γ cap θ_x) s).hasDerivWithinAt
  refine ⟨Φ, hΦ_cont, hΦ0, hΘ_open, hΦ_lift, fun t ht ↦ ⟨hcolat t ht, ?_⟩⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv
    (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hdΦ_bound s hs)
    (convex_Icc (0 : ℝ) T) (left_mem_Icc.mpr hT.le) ht
  have hg0 : g 0 = 0 := by simp [g, hΦ0]
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmvt
  calc
    |Φ t - (zonalAngularVel γ cap θ_x * t + φ_x)|
      ≤ ((ξ / m ^ 2) / T) * t := hmvt
    _ ≤ ((ξ / m ^ 2) / T) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    _ = ξ / m ^ 2 := div_mul_cancel₀ _ hT.ne'

/-- Uniqueness corollary for `flow_confinement`: any continuous angle lift `Φ` on `[0, T]` with
initial value `Φ 0 = φ_x` representing `sol.flow t x` agrees with the confined lift from
`flow_confinement` (via `angleLift_unique`) and satisfies the same longitudinal confinement
bound. -/
theorem flow_confinement_unique_lift {γ : ℝ} {cap : ZonalVortexCap}
    (hmono : cap.IsMonotone γ)
    {M : ℝ} (hM : 1 ≤ M) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {θ_min θ_max : ℝ} (hmin : 0 < θ_min) (hminmax : θ_min < θ_max) (hmax : θ_max < Real.pi) :
    ∃ ξ₀ > 0, ∀ {T : ℝ}, T₀ ≤ T → ∀ {ξ : ℝ}, 0 < ξ → ξ ≤ ξ₀ →
      ∃ δ₂ > 0, ∀ sol : VortexCapSolution γ,
        (∫ x : UnitSphere2, |sol.absVort0 x - cap.profile x| ∂sphereSurfaceMeasure) < δ₂ →
        (∀ x : UnitSphere2, |sol.absVort0 x| ≤ M) →
        ∀ {x : UnitSphere2} {θ_x φ_x : ℝ},
          x = sphereChart1 θ_x φ_x →
          θ_x ∈ Set.Icc θ_min θ_max →
          ∃ Φ₀ : ℝ → ℝ,
            ContinuousOn Φ₀ (Set.Icc (0 : ℝ) T) ∧
            Φ₀ 0 = φ_x ∧
            (∀ t ∈ Set.Icc (0 : ℝ) T,
              Real.arccos ((sol.flow t x : EuclideanSpace ℝ (Fin 3)) 2) ∈
                Set.Ioo (0 : ℝ) Real.pi) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) T,
              sol.flow t x = sphereChart1
                (Real.arccos ((sol.flow t x : EuclideanSpace ℝ (Fin 3)) 2)) (Φ₀ t)) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) T,
              |Real.arccos ((sol.flow t x : EuclideanSpace ℝ (Fin 3)) 2) - θ_x| ≤ ξ ∧
              |Φ₀ t - (zonalAngularVel γ cap θ_x * t + φ_x)| ≤
                ξ / (min (Real.sin θ_min) (Real.sin θ_max)) ^ 2) ∧
            (∀ Φ : ℝ → ℝ,
              ContinuousOn Φ (Set.Icc (0 : ℝ) T) →
              Φ 0 = φ_x →
              (∀ t ∈ Set.Icc (0 : ℝ) T,
                sol.flow t x = sphereChart1
                  (Real.arccos ((sol.flow t x : EuclideanSpace ℝ (Fin 3)) 2)) (Φ t)) →
              (∀ t ∈ Set.Icc (0 : ℝ) T, Φ t = Φ₀ t) ∧
              (∀ t ∈ Set.Icc (0 : ℝ) T,
                |Φ t - (zonalAngularVel γ cap θ_x * t + φ_x)| ≤
                  ξ / (min (Real.sin θ_min) (Real.sin θ_max)) ^ 2)) := by
  obtain ⟨ξ₀, hξ₀_pos, hconf⟩ := flow_confinement hmono hM hT₀ hmin hminmax hmax
  refine ⟨ξ₀, hξ₀_pos, fun {T} hT {ξ} hξ hξ_le ↦ ?_⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hconf hT hξ hξ_le
  refine ⟨δ₂, hδ₂_pos, fun sol hinit hbdd {x θ_x φ_x} hx hθ_x ↦ ?_⟩
  obtain ⟨Φ₀, hΦ₀_cont, hΦ₀_0, hpole, hlift₀, hbound⟩ := hδ₂ sol hinit hbdd hx hθ_x
  refine ⟨Φ₀, hΦ₀_cont, hΦ₀_0, hpole, hlift₀, hbound, fun Φ hΦ_cont hΦ0 hlift ↦ ?_⟩
  have hw_ne : ∀ t ∈ Icc (0 : ℝ) T, horizComplex (sol.flow t x) ≠ 0 := fun t ht ↦ by
    rw [← norm_pos_iff, norm_horizComplex_eq_sin_arccos]
    exact Real.sin_pos_of_mem_Ioo (hpole t ht)
  have hpol_of_lift :
      ∀ {Ψ : ℝ → ℝ},
        (∀ t ∈ Icc (0 : ℝ) T,
          sol.flow t x = sphereChart1
            (Real.arccos ((sol.flow t x : EuclideanSpace ℝ (Fin 3)) 2)) (Ψ t)) →
        ∀ t ∈ Icc (0 : ℝ) T,
          horizComplex (sol.flow t x) =
            ↑‖horizComplex (sol.flow t x)‖ * Complex.exp (↑(Ψ t) * Complex.I) := by
    intro Ψ hΨ t ht
    rw [norm_horizComplex_eq_sin_arccos]
    conv_lhs => rw [hΨ t ht]
    exact horizComplex_sphereChart1 _ _
  have heq : ∀ t ∈ Icc (0 : ℝ) T, Φ t = Φ₀ t :=
    angleLift_unique hw_ne hΦ_cont hΦ₀_cont (hΦ0.trans hΦ₀_0.symm)
      (hpol_of_lift hlift) (hpol_of_lift hlift₀)
  exact ⟨heq, fun t ht ↦ by rw [heq t ht]; exact (hbound t ht).2⟩

end Papers.arxiv_2505_12197
