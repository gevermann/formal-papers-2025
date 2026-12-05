module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Pedrini, Epifanio G. Virga, "Surface
   Nematic Uniformity", arXiv:2505.06037 (v1), https://arxiv.org/abs/2505.06037v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06037.AnalyticCharacterization
public import Papers.arxiv_2505_06037.ClairautGeodesics
public import Papers.arxiv_2505_06037.IsometricInvariance
public import Papers.arxiv_2505_06037.Pseudosphere
public import Papers.arxiv_2505_06037.UniformGeodesics
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Geodesics, Duality, Rim Defect Angle, and Meridian Limit on the Pseudosphere

This module formalizes the second half of Section 5 (`\label{sec:pseudosphere}`, lines 637–849)
and Appendix B (`\label{sec:ancillary}`, lines 938–980) of Pedrini and Virga, *Surface Nematic
Uniformity* (`arXiv:2505.06037v1`):

1. **Geodesic coordinates and Jacobian invertibility (Eqs. 64–66)**: the coordinate change
   `(u, v) = (u₀(φ) + ρ(φ) cos ϑ, ρ(φ) sin ϑ)` (`geodesicCoordU`, `geodesicCoordV`), the
   admissible interval `arcsin(1 / ρ) < ϑ < π - arcsin(1 / ρ)` for `v > 1`, the 2×2 Jacobian
   determinant `geodesicCoordJacobian u₀' ρ ρ' ϑ = ρ (u₀' cos ϑ + ρ')`, and its non-vanishing
   equivalence `u₀' cos ϑ + ρ' ≠ 0` when `ρ ≠ 0`.
2. **Velocity and surface gradient in geodesic coordinates (Eqs. B4–B7 & Eq. 71)**: curve velocity
   `p'(t)` along `pseudosphereR (u(t)) (v(t))`, specialization at `φ'(t) = 0` recovering the unit
   tangent `t = -sin ϑ e_u + cos ϑ e_v`, the 2×2 linear system for `(ψ_u, ψ_v)` and its unique
   solution, specialization to `ψ(φ, ϑ) = ϑ` yielding `psGradTheta`, and direct local inverse-chart
   bridges `psGradTheta_eq_psGrad_chart` and `psGradGeodesicTangent_eq_psGrad_chart`.
3. **Uniform geodesic criterion on the pseudosphere (Eqs. 70–74)**: the surface gradient
   `psGradGeodesicTangent` of `t`, verification that `t_⊥ · (∇_s t) t = 0` (every family is a
   geodesic congruence) and `t_⊥ · (∇_s t) t_⊥ = -(u₀' + ρ' cos ϑ) / (u₀' cos ϑ + ρ')`, the exact
   uniformity equivalences `u₀' = -ρ'` (left) and `u₀' = ρ'` (right), and integration on a
   connected open interval `I` to `u₀(φ) = ±ρ(φ) + m`.
4. **Right/left uniform families, duality, rim defect angle `ϑ₀`, and asymptotic meridian limit**:
   circle tangency `(u - m)² + v² = 2 sgn ρ (u - m)` at `(m, 0)`, unique right (`m_right = u₀ - ρ`)
   and left (`m_left = u₀ + ρ`) uniform family membership for every semicircular geodesic with
   `1 < ρ` (`m_right < m_left`), reconstructed uniform director fields `n = ±(cos α t - sin α t_⊥)`
   with splay `S = cos α` and bend `-b_⊥ = -sin α`, the rim defect angle
   `rimDefectAngle = arccos((4π² - 1) / (4π² + 1))` minimizing `ϑ(v)` along `u = 2π` at `v = 1`
   (together with the counterexample `rightUniformZeroSeam_mismatch_counterexample`), the
   separating meridian limit `ρ → +∞` as `u → m±` (line 765), and the asymptotic meridian limits
   `m → -∞` and `m → +∞` (line 848).

## Main declarations

* `Papers.arxiv_2505_06037.geodesicCoordU`,
  `Papers.arxiv_2505_06037.geodesicCoordV`,
  `Papers.arxiv_2505_06037.geodesicCoordJacobian`,
  `Papers.arxiv_2505_06037.geodesicCoordJacobianMatrix`,
  `Papers.arxiv_2505_06037.det_geodesicCoordJacobianMatrix`,
  `Papers.arxiv_2505_06037.geodesicCoordJacobian_ne_zero_iff`,
  `Papers.arxiv_2505_06037.geodesicCoordV_gt_one_iff`.
* `Papers.arxiv_2505_06037.deriv_comp_pseudosphereR_geodesicCoords`,
  `Papers.arxiv_2505_06037.deriv_comp_pseudosphereR_geodesicCoords_const_phi`,
  `Papers.arxiv_2505_06037.geodesicCoordGradSystem_iff`,
  `Papers.arxiv_2505_06037.psGradTheta`,
  `Papers.arxiv_2505_06037.psGradTheta_eq_of_gradSystem`,
  `Papers.arxiv_2505_06037.psGradTheta_eq_psGrad_chart`.
* `Papers.arxiv_2505_06037.psGradGeodesicTangent`,
  `Papers.arxiv_2505_06037.psGradGeodesicTangent_eq_psGrad_chart`,
  `Papers.arxiv_2505_06037.dotProduct_conormal_psGradGeodesicTangent_tangent`,
  `Papers.arxiv_2505_06037.dotProduct_conormal_psGradGeodesicTangent_conormal`,
  `Papers.arxiv_2505_06037.pseudosphere_uniformity_iff_left`,
  `Papers.arxiv_2505_06037.pseudosphere_uniformity_iff_right`,
  `Papers.arxiv_2505_06037.deriv_eq_smul_iff_exists_add_const`.
* `Papers.arxiv_2505_06037.uniformCircle_eq_iff_tangent_line`,
  `Papers.arxiv_2505_06037.existsUnique_right_left_uniform_family`,
  `Papers.arxiv_2505_06037.right_uniform_family_realizes_semicircle`,
  `Papers.arxiv_2505_06037.left_uniform_family_realizes_semicircle`,
  `Papers.arxiv_2505_06037.pseudosphere_uniform_director_splay_bend`,
  `Papers.arxiv_2505_06037.rimDefectAngle`,
  `Papers.arxiv_2505_06037.rightUniformZeroSeamRadius`,
  `Papers.arxiv_2505_06037.rightUniformZeroSeamAngle`,
  `Papers.arxiv_2505_06037.rimDefectAngle_le_rightUniformZeroSeamAngle`,
  `Papers.arxiv_2505_06037.rightUniformZeroSeam_mismatch_counterexample`,
  `Papers.arxiv_2505_06037.rightUniformRadius`,
  `Papers.arxiv_2505_06037.leftUniformRadius`,
  `Papers.arxiv_2505_06037.tendsto_rightUniform_cos_sin_atBot`,
  `Papers.arxiv_2505_06037.tendsto_leftUniform_cos_sin_atTop`,
  `Papers.arxiv_2505_06037.tendsto_rightUniform_separating_meridian`,
  `Papers.arxiv_2505_06037.tendsto_leftUniform_separating_meridian`.

## Source correspondence

* `Surface_uniformity.tex` `\label{sec:pseudosphere}` (lines 637–849) and `\label{sec:ancillary}`
  (lines 938–980):
  - `\label{eq:pseudosphere_geodesic_coordinates}`: `geodesicCoordU`, `geodesicCoordV`.
  - `\label{eq:pseudosphere_admissible_interval}`: `geodesicCoordV_gt_one_iff`.
  - `\label{eq:pseudosphere_invertibility}`: `geodesicCoordJacobian`,
    `geodesicCoordJacobianMatrix`, `det_geodesicCoordJacobianMatrix`,
    `geodesicCoordJacobian_ne_zero_iff`.
  - `\label{eq:curve_dot}`: `deriv_comp_pseudosphereR_geodesicCoords`.
  - `\label{eq:pseudosphere_t}`, `\label{eq:pseudosphere_tperp}`:
    `deriv_comp_pseudosphereR_geodesicCoords_const_phi`.
  - `\label{eq:gradient_identity}`,
    `\label{eq:psi_gradient_solution}`: `geodesicCoordGradSystem_iff`.
  - `\label{eq:pseudosphere_nablas_t}`: `psGradGeodesicTangent`,
    `psGradGeodesicTangent_eq_psGrad_chart`.
  - `\label{eq:pseudosphere_nablas_theta}`: `psGradTheta`, `psGradTheta_eq_of_gradSystem`,
    `psGradTheta_eq_psGrad_chart`.
  - `\label{eq:pseudosphere_uniformity_condition}`:
    `dotProduct_conormal_psGradGeodesicTangent_tangent`,
    `dotProduct_conormal_psGradGeodesicTangent_conormal`.
  - `\label{eq:pseudosphere_uniformity_equation}`: `pseudosphere_uniformity_iff_left`,
    `pseudosphere_uniformity_iff_right`.
  - `\label{eq:pseudosphere_uniformity_solution}`: `deriv_eq_smul_iff_exists_add_const`.
  - Right/left uniform duality and director reconstruction (lines 732–764):
    `uniformCircle_eq_iff_tangent_line`, `existsUnique_right_left_uniform_family`,
    `right_uniform_family_realizes_semicircle`, `left_uniform_family_realizes_semicircle`,
    `pseudosphere_uniform_director_splay_bend`.
  - Separating meridian limit (`ρ → +∞`, line 765):
    `tendsto_rightUniform_separating_meridian`, `tendsto_leftUniform_separating_meridian`.
  - `\label{eq:pseudosphere_theta_0}`: `rimDefectAngle`, `rightUniformZeroSeamRadius`,
    `rightUniformZeroSeamAngle`, `rimDefectAngle_le_rightUniformZeroSeamAngle`,
    `rightUniformZeroSeam_mismatch_counterexample`.
  - Asymptotic meridian limit (line 848): `rightUniformRadius`, `leftUniformRadius`,
    `tendsto_rightUniform_cos_sin_atBot`, `tendsto_leftUniform_cos_sin_atTop`.

## Formalization notes

* `Surface_uniformity.tex` `\label{sec:pseudosphere}` (lines 842–846): the paper asserts that
  for `m = 0` the maximum angular
  mismatch of directors along the singular meridian (`u = 0` identified with `u = 2π`, `1 ≤ v`)
  is attained on the bounding rim `v = 1` and equals `ϑ₀ = rimDefectAngle`. Because
  `n(0⁺, v) · n(2π⁻, v) = -cos ϑ(v)` with `ϑ(1) = ϑ₀ < π / 2` and `ϑ(2π) = π / 2`, the oriented
  vector mismatch at `v = 1` is `π - ϑ₀ > ϑ₀`, while the headless director mismatch `arccos |cos ϑ|`
  is `ϑ₀` at `v = 1` and strictly exceeds `ϑ₀` inside the pseudosphere at `v = 2π` (`π / 2 > ϑ₀`)
  (`rightUniformZeroSeam_mismatch_counterexample`).
* The reconstructed director field theorem `pseudosphere_uniform_director_splay_bend` uses the
  repaired curl sign `-b_⊥ = curl_s n · ν = -sin α` established in `UniformGeodesics.lean`
  (`duality_splay_and_bend`).
-/

public section

open Matrix TangentialCalculus Filter
open scoped Matrix Topology

noncomputable section

namespace Papers.arxiv_2505_06037

/-! ### 1. Geodesic coordinates and Jacobian invertibility (Eqs. 64–66) -/

section GeodesicCoordinates

/-- First coordinate `u(φ, ϑ) = u₀(φ) + ρ(φ) cos ϑ` of the geodesic coordinate transformation on
Beltrami's pseudosphere (Eq. 64a). -/
def geodesicCoordU (u₀ ρ : ℝ → ℝ) (φ θ : ℝ) : ℝ :=
  u₀ φ + ρ φ * Real.cos θ

/-- Second coordinate `v(φ, ϑ) = ρ(φ) sin ϑ` of the geodesic coordinate transformation on
Beltrami's pseudosphere (Eq. 64b). -/
def geodesicCoordV (ρ : ℝ → ℝ) (φ θ : ℝ) : ℝ :=
  ρ φ * Real.sin θ

theorem geodesicCoordU_def (u₀ ρ : ℝ → ℝ) (φ θ : ℝ) :
    geodesicCoordU u₀ ρ φ θ = u₀ φ + ρ φ * Real.cos θ := by rfl

theorem geodesicCoordV_def (ρ : ℝ → ℝ) (φ θ : ℝ) :
    geodesicCoordV ρ φ θ = ρ φ * Real.sin θ := by rfl

@[simp]
theorem geodesicCoordU_apply (u₀ ρ : ℝ → ℝ) (φ θ : ℝ) :
    geodesicCoordU u₀ ρ φ θ = u₀ φ + ρ φ * Real.cos θ := by rfl

@[simp]
theorem geodesicCoordV_apply (ρ : ℝ → ℝ) (φ θ : ℝ) :
    geodesicCoordV ρ φ θ = ρ φ * Real.sin θ := by rfl

/-- Admissible angular interval `arcsin(1 / ρ) < ϑ < π - arcsin(1 / ρ)` ensuring
`v = ρ sin ϑ > 1` for `1 < ρ` and `0 ≤ ϑ ≤ π` (Eq. 65). -/
theorem geodesicCoordV_gt_one_iff {ρ : ℝ → ℝ} {φ θ : ℝ} (hρ : 1 < ρ φ)
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    1 < geodesicCoordV ρ φ θ ↔
      Real.arcsin (1 / ρ φ) < θ ∧ θ < Real.pi - Real.arcsin (1 / ρ φ) := by
  have hρ_pos : 0 < ρ φ := by linarith
  have hinv_pos : 0 < 1 / ρ φ := div_pos one_pos hρ_pos
  have hinv_mem : 1 / ρ φ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith, (div_le_one hρ_pos).mpr hρ.le⟩
  have harc_pos : 0 < Real.arcsin (1 / ρ φ) := Real.arcsin_pos.mpr hinv_pos
  rw [geodesicCoordV_apply, ← div_lt_iff₀' hρ_pos]
  by_cases hhalf : θ ≤ Real.pi / 2
  · have hθ_mem : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], hhalf⟩
    rw [← Real.arcsin_lt_iff_lt_sin hinv_mem hθ_mem]
    exact ⟨fun h ↦ ⟨h, by linarith⟩, fun h ↦ h.1⟩
  · push Not at hhalf
    set ψ := Real.pi - θ
    have hψ_mem : ψ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by dsimp [ψ]; linarith [Real.pi_pos], by dsimp [ψ]; linarith⟩
    rw [(Real.sin_pi_sub θ).symm, ← Real.arcsin_lt_iff_lt_sin hinv_mem hψ_mem]
    dsimp [ψ]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ by linarith⟩

/-- Jacobian determinant `J = ρ (u₀' cos ϑ + ρ')` of the geodesic coordinate transformation
`(φ, ϑ) ↦ (u₀(φ) + ρ(φ) cos ϑ, ρ(φ) sin ϑ)`. -/
def geodesicCoordJacobian (u₀' ρ ρ' θ : ℝ) : ℝ :=
  ρ * (u₀' * Real.cos θ + ρ')

theorem geodesicCoordJacobian_def (u₀' ρ ρ' θ : ℝ) :
    geodesicCoordJacobian u₀' ρ ρ' θ = ρ * (u₀' * Real.cos θ + ρ') := by rfl

@[simp]
theorem geodesicCoordJacobian_apply (u₀' ρ ρ' θ : ℝ) :
    geodesicCoordJacobian u₀' ρ ρ' θ = ρ * (u₀' * Real.cos θ + ρ') := by rfl

/-- The 2×2 Jacobian matrix `∂(u, v) / ∂(φ, ϑ)` of the geodesic coordinate map. -/
def geodesicCoordJacobianMatrix (u₀ ρ : ℝ → ℝ) (φ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![deriv (fun s ↦ geodesicCoordU u₀ ρ s θ) φ, deriv (fun t ↦ geodesicCoordU u₀ ρ φ t) θ;
     deriv (fun s ↦ geodesicCoordV ρ s θ) φ, deriv (fun t ↦ geodesicCoordV ρ φ t) θ]

theorem deriv_phi_geodesicCoordU {u₀ ρ : ℝ → ℝ} {φ θ : ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ φ) (hρ : DifferentiableAt ℝ ρ φ) :
    deriv (fun s ↦ geodesicCoordU u₀ ρ s θ) φ = deriv u₀ φ + deriv ρ φ * Real.cos θ := by
  have hd : HasDerivAt (fun s ↦ u₀ s + ρ s * Real.cos θ)
      (deriv u₀ φ + deriv ρ φ * Real.cos θ) φ :=
    hu₀.hasDerivAt.add (hρ.hasDerivAt.mul_const (Real.cos θ))
  simpa [geodesicCoordU_def] using hd.deriv

theorem deriv_theta_geodesicCoordU (u₀ ρ : ℝ → ℝ) (φ θ : ℝ) :
    deriv (fun t ↦ geodesicCoordU u₀ ρ φ t) θ = -(ρ φ * Real.sin θ) := by
  have hd : HasDerivAt (fun t ↦ u₀ φ + ρ φ * Real.cos t) (0 + ρ φ * (-Real.sin θ)) θ :=
    (hasDerivAt_const θ (u₀ φ)).add ((Real.hasDerivAt_cos θ).const_mul (ρ φ))
  have heq : deriv (fun t ↦ geodesicCoordU u₀ ρ φ t) θ = 0 + ρ φ * (-Real.sin θ) := hd.deriv
  linarith

theorem deriv_phi_geodesicCoordV {ρ : ℝ → ℝ} {φ θ : ℝ} (hρ : DifferentiableAt ℝ ρ φ) :
    deriv (fun s ↦ geodesicCoordV ρ s θ) φ = deriv ρ φ * Real.sin θ := by
  have hd : HasDerivAt (fun s ↦ ρ s * Real.sin θ) (deriv ρ φ * Real.sin θ) φ :=
    hρ.hasDerivAt.mul_const (Real.sin θ)
  simp [hd.deriv]

theorem deriv_theta_geodesicCoordV (ρ : ℝ → ℝ) (φ θ : ℝ) :
    deriv (fun t ↦ geodesicCoordV ρ φ t) θ = ρ φ * Real.cos θ := by
  have hd : HasDerivAt (fun t ↦ ρ φ * Real.sin t) (ρ φ * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (ρ φ)
  simp [hd.deriv]

/-- The determinant of the 2×2 Jacobian matrix of `(φ, ϑ) ↦ (geodesicCoordU u₀ ρ φ ϑ,
geodesicCoordV ρ φ ϑ)` equals `geodesicCoordJacobian (deriv u₀ φ) (ρ φ) (deriv ρ φ) ϑ`. -/
theorem det_geodesicCoordJacobianMatrix {u₀ ρ : ℝ → ℝ} {φ θ : ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ φ) (hρ : DifferentiableAt ℝ ρ φ) :
    (geodesicCoordJacobianMatrix u₀ ρ φ θ).det =
      geodesicCoordJacobian (deriv u₀ φ) (ρ φ) (deriv ρ φ) θ := by
  rw [geodesicCoordJacobianMatrix, Matrix.det_fin_two_of,
    deriv_phi_geodesicCoordU hu₀ hρ, deriv_theta_geodesicCoordU,
    deriv_phi_geodesicCoordV hρ, deriv_theta_geodesicCoordV, geodesicCoordJacobian_apply]
  have hsc := Real.sin_sq_add_cos_sq θ
  linear_combination ρ φ * deriv ρ φ * hsc

/-- Local invertibility criterion (Eq. 66): when `ρ φ ≠ 0`, the geodesic coordinate Jacobian is
nonzero if and only if `u₀'(φ) cos ϑ + ρ'(φ) ≠ 0`. -/
theorem geodesicCoordJacobian_ne_zero_iff {u₀ ρ : ℝ → ℝ} {φ θ : ℝ} (hρ : ρ φ ≠ 0) :
    geodesicCoordJacobian (deriv u₀ φ) (ρ φ) (deriv ρ φ) θ ≠ 0 ↔
      deriv u₀ φ * Real.cos θ + deriv ρ φ ≠ 0 := by
  rw [geodesicCoordJacobian_apply, mul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hρ, h⟩⟩

end GeodesicCoordinates

/-! ### 2. Appendix B: Velocity and surface gradient in geodesic coordinates (Eqs. B4–B7, 71) -/

section GeodesicCoordinateCalculus

private lemma hasDerivAt_geodesicCoordU_curve {u₀ ρ φ θ : ℝ → ℝ} {t : ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ (φ t)) (hρ : DifferentiableAt ℝ ρ (φ t))
    (hφ : DifferentiableAt ℝ φ t) (hθ : DifferentiableAt ℝ θ t) :
    HasDerivAt (fun τ ↦ geodesicCoordU u₀ ρ (φ τ) (θ τ))
      ((deriv u₀ (φ t) + deriv ρ (φ t) * Real.cos (θ t)) * deriv φ t -
        ρ (φ t) * Real.sin (θ t) * deriv θ t) t := by
  have hu₀_c : HasDerivAt (fun τ ↦ u₀ (φ τ)) (deriv u₀ (φ t) * deriv φ t) t :=
    hu₀.hasDerivAt.comp t hφ.hasDerivAt
  have hρ_c : HasDerivAt (fun τ ↦ ρ (φ τ)) (deriv ρ (φ t) * deriv φ t) t :=
    hρ.hasDerivAt.comp t hφ.hasDerivAt
  have hcos_c : HasDerivAt (fun τ ↦ Real.cos (θ τ)) (-Real.sin (θ t) * deriv θ t) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ.hasDerivAt
  have hd := hu₀_c.add (hρ_c.mul hcos_c)
  have hfun : (fun τ ↦ geodesicCoordU u₀ ρ (φ τ) (θ τ)) =
      fun τ ↦ u₀ (φ τ) + ρ (φ τ) * Real.cos (θ τ) :=
    funext fun τ ↦ geodesicCoordU_def u₀ ρ (φ τ) (θ τ)
  rw [hfun]
  convert hd using 1
  ring

private lemma hasDerivAt_geodesicCoordV_curve {ρ φ θ : ℝ → ℝ} {t : ℝ}
    (hρ : DifferentiableAt ℝ ρ (φ t)) (hφ : DifferentiableAt ℝ φ t)
    (hθ : DifferentiableAt ℝ θ t) :
    HasDerivAt (fun τ ↦ geodesicCoordV ρ (φ τ) (θ τ))
      (deriv ρ (φ t) * Real.sin (θ t) * deriv φ t +
        ρ (φ t) * Real.cos (θ t) * deriv θ t) t := by
  have hρ_c : HasDerivAt (fun τ ↦ ρ (φ τ)) (deriv ρ (φ t) * deriv φ t) t :=
    hρ.hasDerivAt.comp t hφ.hasDerivAt
  have hsin_c : HasDerivAt (fun τ ↦ Real.sin (θ τ)) (Real.cos (θ t) * deriv θ t) t :=
    (Real.hasDerivAt_sin (θ t)).comp t hθ.hasDerivAt
  have hd := hρ_c.mul hsin_c
  have hfun : (fun τ ↦ geodesicCoordV ρ (φ τ) (θ τ)) =
      fun τ ↦ ρ (φ τ) * Real.sin (θ τ) :=
    funext fun τ ↦ geodesicCoordV_def ρ (φ τ) (θ τ)
  rw [hfun]
  convert hd using 1
  ring

/-- Velocity vector along a curve `t ↦ pseudosphereR (u(t)) (v(t))` expressed in geodesic
coordinates `(φ(t), ϑ(t))` (Eq. B4). -/
theorem deriv_comp_pseudosphereR_geodesicCoords
    {u₀ ρ φ θ : ℝ → ℝ} {t : ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ (φ t)) (hρ : DifferentiableAt ℝ ρ (φ t))
    (hφ : DifferentiableAt ℝ φ t) (hθ : DifferentiableAt ℝ θ t)
    (hv1 : 1 < geodesicCoordV ρ (φ t) (θ t)) :
    let u : ℝ → ℝ := fun τ ↦ geodesicCoordU u₀ ρ (φ τ) (θ τ)
    let v : ℝ → ℝ := fun τ ↦ geodesicCoordV ρ (φ τ) (θ τ)
    deriv (fun τ ↦ pseudosphereR (u τ) (v τ)) t =
      (1 / (ρ (φ t) * Real.sin (θ t))) •
        (((deriv u₀ (φ t) + deriv ρ (φ t) * Real.cos (θ t)) * deriv φ t -
            ρ (φ t) * Real.sin (θ t) * deriv θ t) • psEu (u t) +
          (deriv ρ (φ t) * Real.sin (θ t) * deriv φ t +
            ρ (φ t) * Real.cos (θ t) * deriv θ t) • psEv (u t) (v t)) := by
  intro u v
  have hdu := hasDerivAt_geodesicCoordU_curve hu₀ hρ hφ hθ
  have hdv := hasDerivAt_geodesicCoordV_curve hρ hφ hθ
  have hv_ne : ρ (φ t) * Real.sin (θ t) ≠ 0 := by
    have hv' : 1 < ρ (φ t) * Real.sin (θ t) := hv1
    linarith
  rw [deriv_comp_pseudosphereR hdu.differentiableAt hdv.differentiableAt hv1,
    hdu.deriv, hdv.deriv]
  change (((deriv u₀ (φ t) + deriv ρ (φ t) * Real.cos (θ t)) * deriv φ t -
      ρ (φ t) * Real.sin (θ t) * deriv θ t) / (ρ (φ t) * Real.sin (θ t))) • psEu (u t) +
    ((deriv ρ (φ t) * Real.sin (θ t) * deriv φ t +
      ρ (φ t) * Real.cos (θ t) * deriv θ t) / (ρ (φ t) * Real.sin (θ t))) • psEv (u t) (v t) = _
  rw [smul_add, smul_smul, smul_smul]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- Specializing Eq. B4 to `φ'(t) = 0` yields `(ϑ'(t) / sin ϑ) • (-sin ϑ e_u + cos ϑ e_v)`,
confirming that `t = -sin ϑ e_u + cos ϑ e_v` is the unit tangent vector along a geodesic
`φ = const` (Eq. 68). -/
theorem deriv_comp_pseudosphereR_geodesicCoords_const_phi
    {u₀ ρ φ θ : ℝ → ℝ} {t : ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ (φ t)) (hρ : DifferentiableAt ℝ ρ (φ t))
    (hφ : DifferentiableAt ℝ φ t) (hθ : DifferentiableAt ℝ θ t)
    (hv1 : 1 < geodesicCoordV ρ (φ t) (θ t)) (hφ0 : deriv φ t = 0) :
    let u : ℝ → ℝ := fun τ ↦ geodesicCoordU u₀ ρ (φ τ) (θ τ)
    let v : ℝ → ℝ := fun τ ↦ geodesicCoordV ρ (φ τ) (θ τ)
    deriv (fun τ ↦ pseudosphereR (u τ) (v τ)) t =
      (deriv θ t / Real.sin (θ t)) •
        (-Real.sin (θ t) • psEu (u t) + Real.cos (θ t) • psEv (u t) (v t)) := by
  intro u v
  have hv_ne : ρ (φ t) * Real.sin (θ t) ≠ 0 := by
    have hv' : 1 < ρ (φ t) * Real.sin (θ t) := hv1
    linarith
  obtain ⟨hρ_ne, hsin_ne⟩ := mul_ne_zero_iff.mp hv_ne
  rw [deriv_comp_pseudosphereR_geodesicCoords hu₀ hρ hφ hθ hv1, hφ0]
  simp only [mul_zero, zero_sub, zero_add, smul_add, smul_smul]
  congr 1
  · congr 1
    field_simp [hρ_ne, hsin_ne]
  · congr 1
    field_simp [hρ_ne, hsin_ne]

/-- Curve chain-rule pairing `∇_s ψ · p'(t) = ψ_φ φ'(t) + ψ_ϑ ϑ'(t)` (Eq. B5) when `(ψ_u, ψ_v)`
solves the geodesic coordinate gradient system (Eq. B6). -/
theorem dotProduct_grad_curve_eq_of_gradSystem
    {u v u₀' ρ ρ' θ ψ_u ψ_v ψ_φ ψ_ϑ φ' ϑ' : ℝ}
    (hv : 1 < v) (hsin : Real.sin θ ≠ 0) (hρ : ρ ≠ 0)
    (heq1 : (1 / (ρ * Real.sin θ)) * (u₀' + ρ' * Real.cos θ) * ψ_u + (ρ' / ρ) * ψ_v = ψ_φ)
    (heq2 : -ψ_u + (Real.cos θ / Real.sin θ) * ψ_v = ψ_ϑ) :
    dotProduct (ψ_u • psEu u + ψ_v • psEv u v)
      ((1 / (ρ * Real.sin θ)) •
        (((u₀' + ρ' * Real.cos θ) * φ' - ρ * Real.sin θ * ϑ') • psEu u +
          (ρ' * Real.sin θ * φ' + ρ * Real.cos θ * ϑ') • psEv u v)) =
      ψ_φ * φ' + ψ_ϑ * ϑ' := by
  have hf := isOrientedSurfaceFrame_psFrame u hv
  simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁,
    mul_one, mul_zero, add_zero, zero_add]
  have h1' : (1 / (ρ * Real.sin θ)) * (u₀' + ρ' * Real.cos θ) * ψ_u + (ρ' / ρ) * ψ_v - ψ_φ = 0 :=
    sub_eq_zero.mpr heq1
  have h2' : -ψ_u + (Real.cos θ / Real.sin θ) * ψ_v - ψ_ϑ = 0 :=
    sub_eq_zero.mpr heq2
  field_simp [hsin, hρ] at h1' h2' ⊢
  linear_combination φ' * h1' + ρ * ϑ' * h2'

/-- Equivalence between the 2×2 linear system for `(ψ_u, ψ_v)` in geodesic coordinates (Eq. B6)
and its explicit solution (Eq. B7) when `sin ϑ ≠ 0`, `ρ ≠ 0`, and `u₀' cos ϑ + ρ' ≠ 0`. -/
theorem geodesicCoordGradSystem_iff
    {u₀' ρ ρ' θ ψ_u ψ_v ψ_φ ψ_ϑ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hρ : ρ ≠ 0) (hjac : u₀' * Real.cos θ + ρ' ≠ 0) :
    ((1 / (ρ * Real.sin θ)) * (u₀' + ρ' * Real.cos θ) * ψ_u + (ρ' / ρ) * ψ_v = ψ_φ ∧
        -ψ_u + (Real.cos θ / Real.sin θ) * ψ_v = ψ_ϑ) ↔
      (ψ_u = (Real.sin θ / (u₀' * Real.cos θ + ρ')) *
          (ρ * Real.cos θ * ψ_φ - ρ' * Real.sin θ * ψ_ϑ) ∧
        ψ_v = (Real.sin θ / (u₀' * Real.cos θ + ρ')) *
          (ρ * Real.sin θ * ψ_φ + (u₀' + ρ' * Real.cos θ) * ψ_ϑ)) := by
  have hsc := Real.sin_sq_add_cos_sq θ
  constructor
  · rintro ⟨h1, h2⟩
    field_simp [hsin, hρ] at h1 h2
    refine ⟨?_, ?_⟩
    · field_simp [hjac]
      linear_combination Real.cos θ * h1 - (ρ' * Real.sin θ) * h2 - (ρ' * ψ_u) * hsc
    · field_simp [hjac]
      linear_combination Real.sin θ * h1 + (u₀' + ρ' * Real.cos θ) * h2 - (ρ' * ψ_v) * hsc
  · rintro ⟨hu, hv⟩
    rw [hu, hv]
    refine ⟨?_, ?_⟩
    · field_simp [hsin, hρ, hjac]
      linear_combination ρ' * ψ_φ * ρ * hsc
    · field_simp [hsin, hjac]
      linear_combination ρ' * ψ_ϑ * hsc

/-- Surface gradient `∇_s ϑ` of the angular geodesic coordinate `ϑ` (Eq. 71):
`∇_s ϑ = (sin ϑ / (u₀' cos ϑ + ρ')) (-ρ' sin ϑ e_u + (u₀' + ρ' cos ϑ) e_v)`. -/
def psGradTheta (u v u₀' ρ' θ : ℝ) : Fin 3 → ℝ :=
  (Real.sin θ / (u₀' * Real.cos θ + ρ')) •
    (-(ρ' * Real.sin θ) • psEu u + (u₀' + ρ' * Real.cos θ) • psEv u v)

theorem psGradTheta_def (u v u₀' ρ' θ : ℝ) :
    psGradTheta u v u₀' ρ' θ =
      (Real.sin θ / (u₀' * Real.cos θ + ρ')) •
        (-(ρ' * Real.sin θ) • psEu u + (u₀' + ρ' * Real.cos θ) • psEv u v) := by rfl

@[simp]
theorem psGradTheta_apply (u v u₀' ρ' θ : ℝ) (i : Fin 3) :
    psGradTheta u v u₀' ρ' θ i =
      (Real.sin θ / (u₀' * Real.cos θ + ρ')) *
        (-(ρ' * Real.sin θ) * psEu u i + (u₀' + ρ' * Real.cos θ) * psEv u v i) := by rfl

/-- Specializing the gradient solution (Eq. B7) to `ψ(φ, ϑ) = ϑ` (`ψ_φ = 0`, `ψ_ϑ = 1`) recovers
`psGradTheta` (Eq. 71). -/
theorem psGradTheta_eq_of_gradSystem {u v u₀' ρ ρ' θ ψ_u ψ_v : ℝ}
    (hsin : Real.sin θ ≠ 0) (hρ : ρ ≠ 0) (hjac : u₀' * Real.cos θ + ρ' ≠ 0)
    (heq1 : (1 / (ρ * Real.sin θ)) * (u₀' + ρ' * Real.cos θ) * ψ_u + (ρ' / ρ) * ψ_v = 0)
    (heq2 : -ψ_u + (Real.cos θ / Real.sin θ) * ψ_v = 1) :
    ψ_u • psEu u + ψ_v • psEv u v = psGradTheta u v u₀' ρ' θ := by
  obtain ⟨hu, hv⟩ := (geodesicCoordGradSystem_iff hsin hρ hjac).mp ⟨heq1, heq2⟩
  rw [hu, hv, psGradTheta_def, smul_add, smul_smul, smul_smul]
  congr 1
  · congr 1; ring
  · congr 1; ring

private lemma deriv_chart_theta_u_v {u₀ ρ : ℝ → ℝ} {φChart θChart : ℝ → ℝ → ℝ} {u v : ℝ}
    (hv : 1 < v)
    (hφ_u : DifferentiableAt ℝ (fun s ↦ φChart s v) u)
    (hφ_v : DifferentiableAt ℝ (fun t ↦ φChart u t) v)
    (hθ_u : DifferentiableAt ℝ (fun s ↦ θChart s v) u)
    (hθ_v : DifferentiableAt ℝ (fun t ↦ θChart u t) v)
    (hu₀ : DifferentiableAt ℝ u₀ (φChart u v))
    (hρ : DifferentiableAt ℝ ρ (φChart u v))
    (hU_u : (fun s ↦ geodesicCoordU u₀ ρ (φChart s v) (θChart s v)) =ᶠ[𝓝 u] fun s ↦ s)
    (hV_u : (fun s ↦ geodesicCoordV ρ (φChart s v) (θChart s v)) =ᶠ[𝓝 u] fun _ ↦ v)
    (hU_v : (fun t ↦ geodesicCoordU u₀ ρ (φChart u t) (θChart u t)) =ᶠ[𝓝 v] fun _ ↦ u)
    (hV_v : (fun t ↦ geodesicCoordV ρ (φChart u t) (θChart u t)) =ᶠ[𝓝 v] fun t ↦ t)
    (hjac : deriv u₀ (φChart u v) * Real.cos (θChart u v) + deriv ρ (φChart u v) ≠ 0) :
    let φ := φChart u v
    let θ := θChart u v
    let u₀' := deriv u₀ φ
    let ρ' := deriv ρ φ
    v * deriv (fun s ↦ θChart s v) u =
        (Real.sin θ / (u₀' * Real.cos θ + ρ')) * -(ρ' * Real.sin θ) ∧
      v * deriv (fun t ↦ θChart u t) v =
        (Real.sin θ / (u₀' * Real.cos θ + ρ')) * (u₀' + ρ' * Real.cos θ) := by
  intro φ θ u₀' ρ'
  have hv_eq : ρ φ * Real.sin θ = v := hV_u.self_of_nhds
  have hρ_ne : ρ φ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hv_eq
    linarith
  have hdU_u := hasDerivAt_geodesicCoordU_curve
    (φ := fun s ↦ φChart s v) (θ := fun s ↦ θChart s v) hu₀ hρ hφ_u hθ_u
  have hdV_u := hasDerivAt_geodesicCoordV_curve
    (φ := fun s ↦ φChart s v) (θ := fun s ↦ θChart s v) hρ hφ_u hθ_u
  have hdU_v := hasDerivAt_geodesicCoordU_curve
    (φ := fun t ↦ φChart u t) (θ := fun t ↦ θChart u t) hu₀ hρ hφ_v hθ_v
  have hdV_v := hasDerivAt_geodesicCoordV_curve
    (φ := fun t ↦ φChart u t) (θ := fun t ↦ θChart u t) hρ hφ_v hθ_v
  have eqU_u : (u₀' + ρ' * Real.cos θ) * deriv (fun s ↦ φChart s v) u -
      ρ φ * Real.sin θ * deriv (fun s ↦ θChart s v) u = 1 := by
    have h1 := hdU_u.deriv
    rw [hU_u.deriv_eq, deriv_id''] at h1
    exact h1.symm
  have eqV_u : ρ' * Real.sin θ * deriv (fun s ↦ φChart s v) u +
      ρ φ * Real.cos θ * deriv (fun s ↦ θChart s v) u = 0 := by
    have h1 := hdV_u.deriv
    rw [hV_u.deriv_eq, deriv_const] at h1
    exact h1.symm
  have eqU_v : (u₀' + ρ' * Real.cos θ) * deriv (fun t ↦ φChart u t) v -
      ρ φ * Real.sin θ * deriv (fun t ↦ θChart u t) v = 0 := by
    have h1 := hdU_v.deriv
    rw [hU_v.deriv_eq, deriv_const] at h1
    exact h1.symm
  have eqV_v : ρ' * Real.sin θ * deriv (fun t ↦ φChart u t) v +
      ρ φ * Real.cos θ * deriv (fun t ↦ θChart u t) v = 1 := by
    have h1 := hdV_v.deriv
    rw [hV_v.deriv_eq, deriv_id''] at h1
    exact h1.symm
  have hsc := Real.sin_sq_add_cos_sq θ
  have hθu_eq : ρ φ * (u₀' * Real.cos θ + ρ') * deriv (fun s ↦ θChart s v) u =
      -(ρ' * Real.sin θ) := by
    linear_combination -(ρ' * Real.sin θ) * eqU_u + (u₀' + ρ' * Real.cos θ) * eqV_u -
      ρ' * ρ φ * deriv (fun s ↦ θChart s v) u * hsc
  have hθv_eq : ρ φ * (u₀' * Real.cos θ + ρ') * deriv (fun t ↦ θChart u t) v =
      u₀' + ρ' * Real.cos θ := by
    linear_combination -(ρ' * Real.sin θ) * eqU_v + (u₀' + ρ' * Real.cos θ) * eqV_v -
      ρ' * ρ φ * deriv (fun t ↦ θChart u t) v * hsc
  have hjac' : u₀' * Real.cos θ + ρ' ≠ 0 := hjac
  refine ⟨?_, ?_⟩
  · have hm : ρ φ * ((u₀' * Real.cos θ + ρ') * (v * deriv (fun s ↦ θChart s v) u)) =
        ρ φ * (Real.sin θ * -(ρ' * Real.sin θ)) := by
      calc ρ φ * ((u₀' * Real.cos θ + ρ') * (v * deriv (fun s ↦ θChart s v) u))
          = v * (ρ φ * (u₀' * Real.cos θ + ρ') * deriv (fun s ↦ θChart s v) u) := by ring
        _ = v * -(ρ' * Real.sin θ) := by rw [hθu_eq]
        _ = (ρ φ * Real.sin θ) * -(ρ' * Real.sin θ) := by rw [hv_eq]
        _ = ρ φ * (Real.sin θ * -(ρ' * Real.sin θ)) := by ring
    have hm' := mul_left_cancel₀ hρ_ne hm
    rw [div_mul_eq_mul_div, eq_div_iff hjac']
    linear_combination hm'
  · have hm : ρ φ * ((u₀' * Real.cos θ + ρ') * (v * deriv (fun t ↦ θChart u t) v)) =
        ρ φ * (Real.sin θ * (u₀' + ρ' * Real.cos θ)) := by
      calc ρ φ * ((u₀' * Real.cos θ + ρ') * (v * deriv (fun t ↦ θChart u t) v))
          = v * (ρ φ * (u₀' * Real.cos θ + ρ') * deriv (fun t ↦ θChart u t) v) := by ring
        _ = v * (u₀' + ρ' * Real.cos θ) := by rw [hθv_eq]
        _ = (ρ φ * Real.sin θ) * (u₀' + ρ' * Real.cos θ) := by rw [hv_eq]
        _ = ρ φ * (Real.sin θ * (u₀' + ρ' * Real.cos θ)) := by ring
    have hm' := mul_left_cancel₀ hρ_ne hm
    rw [div_mul_eq_mul_div, eq_div_iff hjac']
    linear_combination hm'

/-- Chart bridge for Eq. (71): for any local smooth inverse `(φChart, θChart)` of the geodesic
coordinates `(geodesicCoordU u₀ ρ, geodesicCoordV ρ)` at `(u, v)` (`1 < v`), the pseudosphere
chart gradient `(v ∂_u ϑ) e_u + (v ∂_v ϑ) e_v` equals `psGradTheta`. -/
theorem psGradTheta_eq_psGrad_chart {u₀ ρ : ℝ → ℝ} {φChart θChart : ℝ → ℝ → ℝ} {u v : ℝ}
    (hv : 1 < v)
    (hφ_u : DifferentiableAt ℝ (fun s ↦ φChart s v) u)
    (hφ_v : DifferentiableAt ℝ (fun t ↦ φChart u t) v)
    (hθ_u : DifferentiableAt ℝ (fun s ↦ θChart s v) u)
    (hθ_v : DifferentiableAt ℝ (fun t ↦ θChart u t) v)
    (hu₀ : DifferentiableAt ℝ u₀ (φChart u v))
    (hρ : DifferentiableAt ℝ ρ (φChart u v))
    (hU_u : (fun s ↦ geodesicCoordU u₀ ρ (φChart s v) (θChart s v)) =ᶠ[𝓝 u] fun s ↦ s)
    (hV_u : (fun s ↦ geodesicCoordV ρ (φChart s v) (θChart s v)) =ᶠ[𝓝 u] fun _ ↦ v)
    (hU_v : (fun t ↦ geodesicCoordU u₀ ρ (φChart u t) (θChart u t)) =ᶠ[𝓝 v] fun _ ↦ u)
    (hV_v : (fun t ↦ geodesicCoordV ρ (φChart u t) (θChart u t)) =ᶠ[𝓝 v] fun t ↦ t)
    (hjac : deriv u₀ (φChart u v) * Real.cos (θChart u v) + deriv ρ (φChart u v) ≠ 0) :
    (∀ i : Fin 3,
      psGrad u v (fun s t _ ↦ θChart s t) i =
        psGradTheta u v (deriv u₀ (φChart u v)) (deriv ρ (φChart u v)) (θChart u v)) ∧
      (v * deriv (fun s ↦ θChart s v) u) • psEu u +
        (v * deriv (fun t ↦ θChart u t) v) • psEv u v =
          psGradTheta u v (deriv u₀ (φChart u v)) (deriv ρ (φChart u v)) (θChart u v) := by
  obtain ⟨htu, htv⟩ :=
    deriv_chart_theta_u_v hv hφ_u hφ_v hθ_u hθ_v hu₀ hρ hU_u hV_u hU_v hV_v hjac
  have hvec : (v * deriv (fun s ↦ θChart s v) u) • psEu u +
      (v * deriv (fun t ↦ θChart u t) v) • psEv u v =
        psGradTheta u v (deriv u₀ (φChart u v)) (deriv ρ (φChart u v)) (θChart u v) := by
    rw [htu, htv, psGradTheta_def, smul_add, smul_smul, smul_smul]
  refine ⟨fun i ↦ ?_, hvec⟩
  rw [← hvec]
  ext j
  simp only [psGrad_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdu : deriv (fun s ↦ (fun _ : Fin 3 ↦ θChart s v)) u i =
      deriv (fun s ↦ θChart s v) u := by
    have hd : HasDerivAt (fun s ↦ fun _ : Fin 3 ↦ θChart s v)
        (fun _ : Fin 3 ↦ deriv (fun s ↦ θChart s v) u) u :=
      hasDerivAt_pi.mpr fun _ ↦ hθ_u.hasDerivAt
    rw [hd.deriv]
  have hdv : deriv (fun t ↦ (fun _ : Fin 3 ↦ θChart u t)) v i =
      deriv (fun t ↦ θChart u t) v := by
    have hd : HasDerivAt (fun t ↦ fun _ : Fin 3 ↦ θChart u t)
        (fun _ : Fin 3 ↦ deriv (fun t ↦ θChart u t) v) v :=
      hasDerivAt_pi.mpr fun _ ↦ hθ_v.hasDerivAt
    rw [hd.deriv]
  rw [hdu, hdv]
  ring

end GeodesicCoordinateCalculus

/-! ### 3. Uniform geodesic criterion on the pseudosphere (Eqs. 70–74) -/

section PseudosphereUniformityCriterion

private lemma differentiableAt_psEu_chart (u : ℝ) : DifferentiableAt ℝ psEu u := by
  rw [show psEu = fun t ↦ ![-Real.sin t, Real.cos t, 0] from funext psEu_def,
    differentiableAt_pi]
  intro i; fin_cases i
  · exact Real.differentiable_sin.differentiableAt.neg
  · exact Real.differentiable_cos.differentiableAt
  · exact differentiableAt_const (0 : ℝ)

private lemma differentiableAt_u_psEv_chart (u v : ℝ) :
    DifferentiableAt ℝ (fun s ↦ psEv s v) u := by
  rw [show (fun s ↦ psEv s v) =
      fun s ↦ ![-(Real.cos s / v), -(Real.sin s / v), Real.sqrt (v ^ 2 - 1) / v] from
    funext fun s ↦ psEv_def s v, differentiableAt_pi]
  intro i; fin_cases i
  · exact (Real.differentiable_cos.differentiableAt.div_const v).neg
  · exact (Real.differentiable_sin.differentiableAt.div_const v).neg
  · exact differentiableAt_const _

private lemma differentiableAt_v_psEv_chart (u : ℝ) {v : ℝ} (hv : 1 < v) :
    DifferentiableAt ℝ (fun t ↦ psEv u t) v := by
  have hv_ne : v ≠ 0 := by linarith
  have hvsq : v ^ 2 - 1 ≠ 0 := by nlinarith
  have hid : DifferentiableAt ℝ (fun t : ℝ ↦ t) v := differentiableAt_id
  have hsqrt : DifferentiableAt ℝ (fun t : ℝ ↦ Real.sqrt (t ^ 2 - 1)) v :=
    ((Real.hasDerivAt_sqrt hvsq).comp v
      ((hid.pow 2).sub (differentiableAt_const 1)).hasDerivAt).differentiableAt
  rw [show (fun t ↦ psEv u t) =
      fun t ↦ ![-(Real.cos u / t), -(Real.sin u / t), Real.sqrt (t ^ 2 - 1) / t] from
    funext fun t ↦ psEv_def u t, differentiableAt_pi]
  intro i; fin_cases i
  · exact ((differentiableAt_const (Real.cos u)).fun_div hid hv_ne).neg
  · exact ((differentiableAt_const (Real.sin u)).fun_div hid hv_ne).neg
  · exact hsqrt.fun_div hid hv_ne

/-- Surface gradient `∇_s t = -sin ϑ ∇_s e_u + cos ϑ ∇_s e_v + t_⊥ ⊗ ∇_s ϑ` of the geodesic
tangent congruence `t = -sin ϑ e_u + cos ϑ e_v` on the pseudosphere (Eq. 70). -/
def psGradGeodesicTangent (u v u₀' ρ' θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -Real.sin θ • psGrad u v (fun s _ ↦ psEu s) +
    Real.cos θ • psGrad u v psEv +
    Matrix.vecMulVec (-Real.cos θ • psEu u - Real.sin θ • psEv u v)
      (psGradTheta u v u₀' ρ' θ)

theorem psGradGeodesicTangent_def (u v u₀' ρ' θ : ℝ) :
    psGradGeodesicTangent u v u₀' ρ' θ =
      -Real.sin θ • psGrad u v (fun s _ ↦ psEu s) +
        Real.cos θ • psGrad u v psEv +
        Matrix.vecMulVec (-Real.cos θ • psEu u - Real.sin θ • psEv u v)
          (psGradTheta u v u₀' ρ' θ) := by rfl

/-- Chart bridge for Eq. (70): for any local smooth inverse `(φChart, θChart)` of
`(geodesicCoordU u₀ ρ, geodesicCoordV ρ)` at `(u, v)` (`1 < v`), the pseudosphere chart gradient
`psGrad u v` of `(s, t) ↦ -sin (θChart s t) e_u(s) + cos (θChart s t) e_v(s, t)` equals
`psGradGeodesicTangent`. -/
theorem psGradGeodesicTangent_eq_psGrad_chart {u₀ ρ : ℝ → ℝ} {φChart θChart : ℝ → ℝ → ℝ}
    {u v : ℝ} (hv : 1 < v)
    (hφ_u : DifferentiableAt ℝ (fun s ↦ φChart s v) u)
    (hφ_v : DifferentiableAt ℝ (fun t ↦ φChart u t) v)
    (hθ_u : DifferentiableAt ℝ (fun s ↦ θChart s v) u)
    (hθ_v : DifferentiableAt ℝ (fun t ↦ θChart u t) v)
    (hu₀ : DifferentiableAt ℝ u₀ (φChart u v))
    (hρ : DifferentiableAt ℝ ρ (φChart u v))
    (hU_u : (fun s ↦ geodesicCoordU u₀ ρ (φChart s v) (θChart s v)) =ᶠ[𝓝 u] fun s ↦ s)
    (hV_u : (fun s ↦ geodesicCoordV ρ (φChart s v) (θChart s v)) =ᶠ[𝓝 u] fun _ ↦ v)
    (hU_v : (fun t ↦ geodesicCoordU u₀ ρ (φChart u t) (θChart u t)) =ᶠ[𝓝 v] fun _ ↦ u)
    (hV_v : (fun t ↦ geodesicCoordV ρ (φChart u t) (θChart u t)) =ᶠ[𝓝 v] fun t ↦ t)
    (hjac : deriv u₀ (φChart u v) * Real.cos (θChart u v) + deriv ρ (φChart u v) ≠ 0) :
    psGrad u v (fun s t ↦ -Real.sin (θChart s t) • psEu s + Real.cos (θChart s t) • psEv s t) =
      psGradGeodesicTangent u v (deriv u₀ (φChart u v)) (deriv ρ (φChart u v)) (θChart u v) := by
  have hgradθ := (psGradTheta_eq_psGrad_chart hv hφ_u hφ_v hθ_u hθ_v hu₀ hρ
    hU_u hV_u hU_v hV_v hjac).2
  set θ := θChart u v
  set θu := deriv (fun s ↦ θChart s v) u
  set θv := deriv (fun t ↦ θChart u t) v
  have hdu : deriv (fun s ↦ -Real.sin (θChart s v) • psEu s +
        Real.cos (θChart s v) • psEv s v) u =
      (-Real.sin θ • deriv psEu u + Real.cos θ • deriv (fun s ↦ psEv s v) u) +
        θu • (-Real.cos θ • psEu u - Real.sin θ • psEv u v) := by
    have hs1 : HasDerivAt (fun s ↦ -Real.sin (θChart s v)) (-Real.cos θ * θu) u := by
      convert (hθ_u.hasDerivAt.sin).neg using 1
      ring
    have hc1 : HasDerivAt (fun s ↦ Real.cos (θChart s v)) (-Real.sin θ * θu) u := by
      convert hθ_u.hasDerivAt.cos using 1
    have ht1 := hs1.smul (differentiableAt_psEu_chart u).hasDerivAt
    have ht2 := hc1.smul (differentiableAt_u_psEv_chart u v).hasDerivAt
    change deriv (((fun s ↦ -Real.sin (θChart s v)) • psEu) +
      ((fun s ↦ Real.cos (θChart s v)) • fun s ↦ psEv s v)) u = _
    rw [(ht1.add ht2).deriv]
    module
  have hdv : deriv (fun t ↦ -Real.sin (θChart u t) • psEu u +
        Real.cos (θChart u t) • psEv u t) v =
      Real.cos θ • deriv (fun t ↦ psEv u t) v +
        θv • (-Real.cos θ • psEu u - Real.sin θ • psEv u v) := by
    have hs2 : HasDerivAt (fun t ↦ -Real.sin (θChart u t)) (-Real.cos θ * θv) v := by
      convert (hθ_v.hasDerivAt.sin).neg using 1
      ring
    have hc2 : HasDerivAt (fun t ↦ Real.cos (θChart u t)) (-Real.sin θ * θv) v := by
      convert hθ_v.hasDerivAt.cos using 1
    have ht1 := hs2.smul (hasDerivAt_const v (psEu u))
    have ht2 := hc2.smul (differentiableAt_v_psEv_chart u hv).hasDerivAt
    change deriv (((fun t ↦ -Real.sin (θChart u t)) • fun _ ↦ psEu u) +
      ((fun t ↦ Real.cos (θChart u t)) • fun t ↦ psEv u t)) v = _
    rw [(ht1.add ht2).deriv]
    module
  have h0 : deriv (fun _ : ℝ ↦ psEu u) v = 0 := deriv_const v (psEu u)
  rw [psGradGeodesicTangent_def, ← hgradθ]
  ext i j
  simp only [psGrad_apply, hdu, hdv, h0, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]
  ring

private lemma psGradGeodesicTangent_eq_gliding {u v u₀' ρ' θ : ℝ} (hv : 1 < v) :
    let t_perp := -Real.cos θ • psEu u - Real.sin θ • psEv u v
    let c_hat := psEu u + psGradTheta u v u₀' ρ' θ
    let d_hat₁ := (Real.sqrt (v ^ 2 - 1) * Real.sin θ) • psEu u +
      (Real.cos θ / Real.sqrt (v ^ 2 - 1)) • psEv u v
    psGradGeodesicTangent u v u₀' ρ' θ =
      Matrix.vecMulVec t_perp c_hat + Matrix.vecMulVec (psNormal u v) d_hat₁ := by
  intro t_perp c_hat d_hat₁
  rw [psGradGeodesicTangent_def, psGrad_psEu u hv, psGrad_psEv u hv]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, t_perp, c_hat, d_hat₁]
  ring

/-- Geodesic congruence property on the pseudosphere: for any smooth family `(u₀(φ), ρ(φ))` with
`u₀' cos ϑ + ρ' ≠ 0`, `t_⊥ · (∇_s t) t = 0`, i.e. the integral curves of `t` are geodesics. -/
theorem dotProduct_conormal_psGradGeodesicTangent_tangent
    {u v u₀' ρ' θ : ℝ} (hv : 1 < v) (hjac : u₀' * Real.cos θ + ρ' ≠ 0) :
    let t := -Real.sin θ • psEu u + Real.cos θ • psEv u v
    let t_perp := -Real.cos θ • psEu u - Real.sin θ • psEv u v
    dotProduct t_perp (psGradGeodesicTangent u v u₀' ρ' θ *ᵥ t) = 0 := by
  intro t t_perp
  have hf := isOrientedSurfaceFrame_psFrame u hv
  have hsc := Real.sin_sq_add_cos_sq θ
  have hcs := Real.cos_sq_add_sin_sq θ
  rw [psGradGeodesicTangent_eq_gliding hv, add_mulVec, vecMulVec_mulVec_real,
    vecMulVec_mulVec_real, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  have htp_norm : dotProduct t_perp t_perp = 1 := by
    simp only [t_perp, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hf.unit_e₁.dotProduct_self,
      hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁]
    linear_combination hcs
  have htp_nu : dotProduct t_perp (psNormal u v) = 0 := by
    simp only [t_perp, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      show dotProduct (psEu u) (psNormal u v) = 0 by rw [dotProduct_comm]; exact hf.orth_ν_e₁,
      show dotProduct (psEv u v) (psNormal u v) = 0 by rw [dotProduct_comm]; exact hf.orth_ν_e₂,
      mul_zero, sub_zero]
  have hc_t : dotProduct (psEu u + psGradTheta u v u₀' ρ' θ) t = 0 := by
    simp only [t, psGradTheta_def, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁]
    field_simp [hjac]
    linear_combination Real.sin θ * ρ' * hsc
  rw [htp_norm, htp_nu, hc_t]
  ring

/-- Explicit formula for the geodesic uniformity invariant on Beltrami's pseudosphere (Eq. 72):
`t_⊥ · (∇_s t) t_⊥ = -(u₀' + ρ' cos ϑ) / (u₀' cos ϑ + ρ')`. -/
theorem dotProduct_conormal_psGradGeodesicTangent_conormal
    {u v u₀' ρ' θ : ℝ} (hv : 1 < v) (hjac : u₀' * Real.cos θ + ρ' ≠ 0) :
    let t_perp := -Real.cos θ • psEu u - Real.sin θ • psEv u v
    dotProduct t_perp (psGradGeodesicTangent u v u₀' ρ' θ *ᵥ t_perp) =
      -(u₀' + ρ' * Real.cos θ) / (u₀' * Real.cos θ + ρ') := by
  intro t_perp
  have hf := isOrientedSurfaceFrame_psFrame u hv
  have hsc := Real.sin_sq_add_cos_sq θ
  have hcs := Real.cos_sq_add_sin_sq θ
  have hjac' : Real.cos θ * u₀' + ρ' ≠ 0 := by rwa [mul_comm]
  rw [psGradGeodesicTangent_eq_gliding hv, add_mulVec, vecMulVec_mulVec_real,
    vecMulVec_mulVec_real, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  have htp_norm : dotProduct t_perp t_perp = 1 := by
    simp only [t_perp, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hf.unit_e₁.dotProduct_self,
      hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁]
    linear_combination hcs
  have htp_nu : dotProduct t_perp (psNormal u v) = 0 := by
    simp only [t_perp, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      show dotProduct (psEu u) (psNormal u v) = 0 by rw [dotProduct_comm]; exact hf.orth_ν_e₁,
      show dotProduct (psEv u v) (psNormal u v) = 0 by rw [dotProduct_comm]; exact hf.orth_ν_e₂,
      mul_zero, sub_zero]
  have hc_tp : dotProduct (psEu u + psGradTheta u v u₀' ρ' θ) t_perp =
      -(u₀' + ρ' * Real.cos θ) / (u₀' * Real.cos θ + ρ') := by
    simp only [t_perp, psGradTheta_def, add_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁]
    field_simp [hjac, hjac']
    linear_combination -(u₀' * hsc)
  rw [htp_norm, htp_nu, hc_tp, mul_one, mul_zero, add_zero]

/-- Left uniform geodesic equivalence (Eq. 73, `+1` sign): when `sin ϑ ≠ 0` and
`u₀' cos ϑ + ρ' ≠ 0`, `-(u₀' + ρ' cos ϑ) / (u₀' cos ϑ + ρ') = 1 ↔ u₀' = -ρ'`. -/
theorem pseudosphere_uniformity_iff_left {u₀' ρ' θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hjac : u₀' * Real.cos θ + ρ' ≠ 0) :
    -(u₀' + ρ' * Real.cos θ) / (u₀' * Real.cos θ + ρ') = 1 ↔ u₀' = -ρ' := by
  have hcos_ne : 1 + Real.cos θ ≠ 0 := by
    intro h0
    have hcos : Real.cos θ = -1 := by linarith
    have hsc := Real.sin_sq_add_cos_sq θ
    have hsin2 : Real.sin θ ^ 2 = 0 := by linear_combination hsc - (Real.cos θ - 1) * h0
    exact hsin (sq_eq_zero_iff.mp hsin2)
  rw [div_eq_iff hjac, one_mul]
  constructor
  · intro h
    have hfac : (u₀' + ρ') * (1 + Real.cos θ) = 0 := by linear_combination -h
    have hsum : u₀' + ρ' = 0 := (mul_eq_zero.mp hfac).resolve_right hcos_ne
    linarith
  · intro h
    rw [h]
    ring

/-- Right uniform geodesic equivalence (Eq. 73, `-1` sign): when `sin ϑ ≠ 0` and
`u₀' cos ϑ + ρ' ≠ 0`, `-(u₀' + ρ' cos ϑ) / (u₀' cos ϑ + ρ') = -1 ↔ u₀' = ρ'`. -/
theorem pseudosphere_uniformity_iff_right {u₀' ρ' θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hjac : u₀' * Real.cos θ + ρ' ≠ 0) :
    -(u₀' + ρ' * Real.cos θ) / (u₀' * Real.cos θ + ρ') = -1 ↔ u₀' = ρ' := by
  have hcos_ne : 1 - Real.cos θ ≠ 0 := by
    intro h0
    have hcos : Real.cos θ = 1 := by linarith
    have hsc := Real.sin_sq_add_cos_sq θ
    have hsin2 : Real.sin θ ^ 2 = 0 := by linear_combination hsc + (Real.cos θ + 1) * h0
    exact hsin (sq_eq_zero_iff.mp hsin2)
  rw [div_eq_iff hjac]
  constructor
  · intro h
    have hfac : (u₀' - ρ') * (1 - Real.cos θ) = 0 := by linear_combination -h
    have hdiff : u₀' - ρ' = 0 := (mul_eq_zero.mp hfac).resolve_right hcos_ne
    linarith
  · intro h
    rw [h]
    ring

/-- Integration of `u₀'(φ) = sgn * ρ'(φ)` on a connected open interval `I` yields
`u₀(φ) = sgn * ρ(φ) + m` for a constant `m ∈ ℝ` (Eq. 74). -/
theorem deriv_eq_smul_iff_exists_add_const {I : Set ℝ} (hI : IsOpen I)
    (hI_conn : IsPreconnected I) {u₀ ρ : ℝ → ℝ}
    (hu₀ : ∀ φ ∈ I, DifferentiableAt ℝ u₀ φ)
    (hρ : ∀ φ ∈ I, DifferentiableAt ℝ ρ φ) (sgn : ℝ) :
    (∀ φ ∈ I, deriv u₀ φ = sgn * deriv ρ φ) ↔
      ∃ m : ℝ, ∀ φ ∈ I, u₀ φ = sgn * ρ φ + m := by
  constructor
  · intro hder
    rcases I.eq_empty_or_nonempty with rfl | ⟨φ₀, hφ₀⟩
    · exact ⟨0, by simp⟩
    let g : ℝ → ℝ := fun τ ↦ u₀ τ - sgn * ρ τ
    have hg_hd : ∀ φ ∈ I, HasDerivAt g 0 φ := by
      intro φ hφ
      have h1 := (hu₀ φ hφ).hasDerivAt.sub ((hρ φ hφ).hasDerivAt.const_mul sgn)
      convert h1 using 1
      rw [hder φ hφ]
      ring
    refine ⟨g φ₀, fun φ hφ ↦ ?_⟩
    have hconst : g φ = g φ₀ :=
      hI.is_const_of_deriv_eq_zero hI_conn
        (fun τ hτ ↦ (hg_hd τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ (hg_hd τ hτ).deriv) hφ hφ₀
    dsimp [g] at hconst ⊢
    linarith
  · rintro ⟨m, hm⟩ φ hφ
    have hev : u₀ =ᶠ[nhds φ] fun τ ↦ sgn * ρ τ + m :=
      Filter.eventually_of_mem (hI.mem_nhds hφ) hm
    have hd : HasDerivAt (fun τ ↦ sgn * ρ τ + m) (sgn * deriv ρ φ) φ := by
      simpa using ((hρ φ hφ).hasDerivAt.const_mul sgn).add_const m
    rw [hev.deriv_eq, hd.deriv]

end PseudosphereUniformityCriterion

/-! ### 4. Right/left uniform families, duality, rim defect angle `ϑ₀`, and meridian limit -/

section RightLeftFamiliesAndAsymptotics

/-- Circle tangency identity: for `sgn ∈ {1, -1}`, the circle `(u - (sgn * ρ + m))² + v² = ρ²`
is equivalent to `(u - m)² + v² = 2 * sgn * ρ * (u - m)`, showing every right (`sgn = 1`) and
left (`sgn = -1`) circle is tangent to the separating meridian `u = m` at `(m, 0)`. -/
theorem uniformCircle_eq_iff_tangent_line {u v ρ m sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) :
    (u - (sgn * ρ + m)) ^ 2 + v ^ 2 = ρ ^ 2 ↔
      (u - m) ^ 2 + v ^ 2 = 2 * sgn * ρ * (u - m) := by
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  constructor
  · intro h
    linear_combination h - ρ ^ 2 * hsgn_sq
  · intro h
    linear_combination h + ρ ^ 2 * hsgn_sq

/-- Every right or left uniform circle `(u - (sgn * ρ + m))² + v² = ρ²` (`sgn ∈ {1, -1}`) meets
the separating meridian `u = m` exclusively at `(m, 0)`. -/
theorem uniformCircle_mem_meridian_iff {v ρ m sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    (m - (sgn * ρ + m)) ^ 2 + v ^ 2 = ρ ^ 2 ↔ v = 0 := by
  rw [uniformCircle_eq_iff_tangent_line hsgn]
  simp

/-- **Unique Right/Left Duality Theorem on the Pseudosphere**: any semicircular geodesic
`(u - u₀)² + v² = ρ²` with `1 < ρ` belongs to a unique right uniform family (`u₀ = ρ + m_right`,
`m_right = u₀ - ρ`) and a unique left uniform family (`u₀ = -ρ + m_left`, `m_left = u₀ + ρ`),
with `m_right < m_left`. -/
theorem existsUnique_right_left_uniform_family (u₀ ρ : ℝ) (hρ : 1 < ρ) :
    (∃! m_right : ℝ, u₀ = ρ + m_right) ∧
      (∃! m_left : ℝ, u₀ = -ρ + m_left) ∧
      u₀ - ρ < u₀ + ρ := by
  refine ⟨⟨u₀ - ρ, by ring, fun m hm ↦ by linarith⟩,
    ⟨u₀ + ρ, by ring, fun m hm ↦ by linarith⟩, by linarith⟩

/-- Explicit realization of a semicircle `(u₀, ρ)` (`1 < ρ`) inside its right uniform family
`φ ↦ (φ + (u₀ - ρ), φ)` (`u₀'(φ) = ρ'(φ) = 1`), where `t_⊥ · (∇_s t) t_⊥ = -1`. -/
theorem right_uniform_family_realizes_semicircle {u₀ ρ θ : ℝ}
    (hadm : 1 < ρ * Real.sin θ) (hsin : Real.sin θ ≠ 0) :
    let u₀_fn : ℝ → ℝ := fun φ ↦ φ + (u₀ - ρ)
    let ρ_fn : ℝ → ℝ := fun φ ↦ φ
    let u := geodesicCoordU u₀_fn ρ_fn ρ θ
    let v := geodesicCoordV ρ_fn ρ θ
    let t_perp := -Real.cos θ • psEu u - Real.sin θ • psEv u v
    u₀_fn ρ = u₀ ∧ ρ_fn ρ = ρ ∧
      (1 + Real.cos θ ≠ 0 →
        dotProduct t_perp
          (psGradGeodesicTangent u v (deriv u₀_fn ρ) (deriv ρ_fn ρ) θ *ᵥ t_perp) = -1) := by
  intro u₀_fn ρ_fn u v t_perp
  have hdu₀ : deriv u₀_fn ρ = 1 :=
    ((hasDerivAt_id' ρ).add_const (u₀ - ρ)).deriv
  have hdρ : deriv ρ_fn ρ = 1 := deriv_id ρ
  refine ⟨by dsimp [u₀_fn]; ring, rfl, fun hjac0 ↦ ?_⟩
  have hv1 : 1 < v := hadm
  have hjac : deriv u₀_fn ρ * Real.cos θ + deriv ρ_fn ρ ≠ 0 := by
    rw [hdu₀, hdρ, one_mul, add_comm]
    exact hjac0
  rw [dotProduct_conormal_psGradGeodesicTangent_conormal hv1 hjac,
    (pseudosphere_uniformity_iff_right hsin hjac).mpr (by rw [hdu₀, hdρ])]

/-- Explicit realization of a semicircle `(u₀, ρ)` (`1 < ρ`) inside its left uniform family
`φ ↦ (-φ + (u₀ + ρ), φ)` (`u₀'(φ) = -ρ'(φ) = -1`), where `t_⊥ · (∇_s t) t_⊥ = 1`. -/
theorem left_uniform_family_realizes_semicircle {u₀ ρ θ : ℝ}
    (hadm : 1 < ρ * Real.sin θ) (hsin : Real.sin θ ≠ 0) :
    let u₀_fn : ℝ → ℝ := fun φ ↦ -φ + (u₀ + ρ)
    let ρ_fn : ℝ → ℝ := fun φ ↦ φ
    let u := geodesicCoordU u₀_fn ρ_fn ρ θ
    let v := geodesicCoordV ρ_fn ρ θ
    let t_perp := -Real.cos θ • psEu u - Real.sin θ • psEv u v
    u₀_fn ρ = u₀ ∧ ρ_fn ρ = ρ ∧
      (1 - Real.cos θ ≠ 0 →
        dotProduct t_perp
          (psGradGeodesicTangent u v (deriv u₀_fn ρ) (deriv ρ_fn ρ) θ *ᵥ t_perp) = 1) := by
  intro u₀_fn ρ_fn u v t_perp
  have hdu₀ : deriv u₀_fn ρ = -1 :=
    ((hasDerivAt_id' ρ).neg.add_const (u₀ + ρ)).deriv
  have hdρ : deriv ρ_fn ρ = 1 := deriv_id ρ
  refine ⟨by dsimp [u₀_fn]; ring, rfl, fun hjac0 ↦ ?_⟩
  have hv1 : 1 < v := hadm
  have hjac : deriv u₀_fn ρ * Real.cos θ + deriv ρ_fn ρ ≠ 0 := by
    rw [hdu₀, hdρ, neg_one_mul, neg_add_eq_sub]
    exact hjac0
  rw [dotProduct_conormal_psGradGeodesicTangent_conormal hv1 hjac,
    (pseudosphere_uniformity_iff_left hsin hjac).mpr (by rw [hdu₀, hdρ])]

/-- **Reconstructed Uniform Director Field on the Pseudosphere**: for either uniform geodesic
family (`sgn = 1` or `sgn = -1`, with `ĉ = sgn • t_perp`) on `{v > 1}` and any constant angle
`α : ℝ`, the reconstructed field `n = sgn • (cos α t - sin α t_perp)` forms an oriented surface
frame with `psNormal u v`, has constant splay `div_s n = cos α`, and has constant bend
`-b_⊥ = curl_s n · ν = -sin α`. -/
theorem pseudosphere_uniform_director_splay_bend
    {t t_perp n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {d_hat₁ d_hat₂ : Fin 3 → ℝ} {u v θ sgn α : ℝ}
    (hv : 1 < v) (hsgn : sgn = 1 ∨ sgn = -1)
    (ht_x : t (pseudosphereR u v) = -Real.sin θ • psEu u + Real.cos θ • psEv u v)
    (htp_x : t_perp (pseudosphereR u v) = -Real.cos θ • psEu u - Real.sin θ • psEv u v)
    (hν_x : νField (pseudosphereR u v) = psNormal u v)
    (hg : HasGlidingLaws t t_perp νField (sgn • t_perp (pseudosphereR u v))
      d_hat₁ d_hat₂ (pseudosphereR u v))
    (ht_diff : DifferentiableAt ℝ t (pseudosphereR u v))
    (htp_diff : DifferentiableAt ℝ t_perp (pseudosphereR u v))
    (hn_eq : n =ᶠ[𝓝 (pseudosphereR u v)]
      fun y ↦ sgn • (Real.cos α • t y - Real.sin α • t_perp y))
    (hnp_eq : n_perp =ᶠ[𝓝 (pseudosphereR u v)]
      fun y ↦ sgn • (Real.sin α • t y + Real.cos α • t_perp y)) :
    IsOrientedSurfaceFrame (n (pseudosphereR u v)) (n_perp (pseudosphereR u v))
        (psNormal u v) ∧
      divs (psNormal u v) n (pseudosphereR u v) = Real.cos α ∧
      dotProduct (curls (psNormal u v) n (pseudosphereR u v)) (psNormal u v) =
        -Real.sin α := by
  have hf_ps := isOrientedSurfaceFrame_psFrame u hv
  have hsc := Real.sin_sq_add_cos_sq θ
  have hcs := Real.cos_sq_add_sin_sq θ
  have hf_t : IsOrientedSurfaceFrame (t (pseudosphereR u v)) (t_perp (pseudosphereR u v))
      (νField (pseudosphereR u v)) := by
    rw [ht_x, htp_x, hν_x]
    refine ⟨?_, ?_, hf_ps.unit_ν, ?_, ?_⟩
    · rw [isUnitNormal_def]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, hf_ps.unit_e₁.dotProduct_self,
        hf_ps.unit_e₂.dotProduct_self, hf_ps.orth_e₁_e₂, hf_ps.orth_e₂_e₁]
      linear_combination hsc
    · rw [isUnitNormal_def]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, hf_ps.unit_e₁.dotProduct_self,
        hf_ps.unit_e₂.dotProduct_self, hf_ps.orth_e₁_e₂, hf_ps.orth_e₂_e₁]
      linear_combination hcs
    · simp only [add_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, hf_ps.unit_e₁.dotProduct_self,
        hf_ps.unit_e₂.dotProduct_self, hf_ps.orth_e₁_e₂, hf_ps.orth_e₂_e₁]
      ring
    · have hc21 : crossProduct (psEv u v) (psEu u) = -psNormal u v := by
        rw [← cross_anticomm, hf_ps.cross_e₁_e₂]
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, cross_self, smul_zero, zero_add, add_zero, hf_ps.cross_e₁_e₂,
        hc21, smul_neg]
      ext i
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination psNormal u v i * hcs
  obtain ⟨hf_n, _, _⟩ := hasGlidingLaws_duality hf_t hg ht_diff htp_diff hsgn hn_eq hnp_eq
  obtain ⟨hdivs, _, hcurls, _⟩ := duality_splay_and_bend hf_t hg ht_diff htp_diff hsgn hn_eq hnp_eq
  rw [hν_x] at hf_n hdivs hcurls
  exact ⟨hf_n, hdivs, hcurls⟩

/-- **Rim defect angle** `ϑ₀ = arccos((4π² - 1) / (4π² + 1))` minimizing `ϑ(v)` along the
singular meridian `u = 2π` (`1 ≤ v`) for the `m = 0` right uniform family (Eq. 75; equals the
headless director mismatch `arccos |n(0⁺, 1) · n(2π⁻, 1)|` at the rim `v = 1`, though not the
global maximum mismatch along the seam). -/
def rimDefectAngle : ℝ :=
  Real.arccos ((4 * Real.pi ^ 2 - 1) / (4 * Real.pi ^ 2 + 1))

theorem rimDefectAngle_def :
    rimDefectAngle = Real.arccos ((4 * Real.pi ^ 2 - 1) / (4 * Real.pi ^ 2 + 1)) := by rfl

/-- Radius `ρ(v) = (4π² + v²) / (4π)` of the unique `m = 0` right uniform circle
`(u - ρ)² + v² = ρ²` passing through `(2π, v)`. -/
def rightUniformZeroSeamRadius (v : ℝ) : ℝ :=
  (4 * Real.pi ^ 2 + v ^ 2) / (4 * Real.pi)

/-- Angular coordinate `ϑ(v) = arccos((4π² - v²) / (4π² + v²))` where the `m = 0` right uniform
circle crosses the seam `u = 2π` at height `v`. -/
def rightUniformZeroSeamAngle (v : ℝ) : ℝ :=
  Real.arccos ((4 * Real.pi ^ 2 - v ^ 2) / (4 * Real.pi ^ 2 + v ^ 2))

private lemma four_pi_sq_pos : 0 < 4 * Real.pi ^ 2 := by
  have hpi := Real.pi_pos
  positivity

private lemma zeroSeam_cos_mem_Ioo {v : ℝ} (hv : 1 ≤ v) :
    (4 * Real.pi ^ 2 - v ^ 2) / (4 * Real.pi ^ 2 + v ^ 2) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h4pi : 0 < 4 * Real.pi ^ 2 := four_pi_sq_pos
  have hvsq : 0 < v ^ 2 := by nlinarith
  have hden : 0 < 4 * Real.pi ^ 2 + v ^ 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]; linarith
  · rw [div_lt_one hden]; linarith

/-- Geometric parameterization and rim minimum property of `ϑ(v)` along `u = 2π` (`1 ≤ v`,
Eq. 75):
1. `ρ = rightUniformZeroSeamRadius v > 1` is the unique radius with `(2π - ρ)² + v² = ρ²`.
2. `ϑ(v) = rightUniformZeroSeamAngle v ∈ (0, π)` satisfies `ρ + ρ cos ϑ(v) = 2π` and
   `ρ sin ϑ(v) = v`.
3. `rimDefectAngle ≤ ϑ(v)` for all `1 ≤ v` (equivalently `π - ϑ(v) ≤ π - rimDefectAngle`), with
   equality at the bounding rim `v = 1`; thus `ϑ₀` minimizes `ϑ(v)` rather than maximizing the
   headless mismatch `arccos |cos ϑ(v)|`. -/
theorem rimDefectAngle_le_rightUniformZeroSeamAngle {v : ℝ} (hv : 1 ≤ v) :
    let ρ := rightUniformZeroSeamRadius v
    let θ := rightUniformZeroSeamAngle v
    1 < ρ ∧ (2 * Real.pi - ρ) ^ 2 + v ^ 2 = ρ ^ 2 ∧
      (∀ r : ℝ, (2 * Real.pi - r) ^ 2 + v ^ 2 = r ^ 2 ↔ r = ρ) ∧
      θ ∈ Set.Ioo 0 Real.pi ∧
      ρ + ρ * Real.cos θ = 2 * Real.pi ∧
      ρ * Real.sin θ = v ∧
      rimDefectAngle ≤ θ ∧
      Real.pi - θ ≤ Real.pi - rimDefectAngle := by
  intro ρ θ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ge : 2 ≤ Real.pi := Real.two_le_pi
  have h4pi : 0 < 4 * Real.pi ^ 2 := four_pi_sq_pos
  have hv_pos : 0 < v := by linarith
  have hvsq : 1 ≤ v ^ 2 := by nlinarith
  have hden : 0 < 4 * Real.pi ^ 2 + v ^ 2 := by linarith
  have hρ_gt : 1 < ρ := by
    dsimp [ρ, rightUniformZeroSeamRadius]
    rw [one_lt_div (by positivity)]
    nlinarith
  have hcirc : (2 * Real.pi - ρ) ^ 2 + v ^ 2 = ρ ^ 2 := by
    dsimp [ρ, rightUniformZeroSeamRadius]
    field_simp [hpi.ne']
    ring
  have huniq : ∀ r : ℝ, (2 * Real.pi - r) ^ 2 + v ^ 2 = r ^ 2 ↔ r = ρ := by
    intro r
    dsimp [ρ, rightUniformZeroSeamRadius]
    constructor
    · intro hr
      have hlin : 4 * Real.pi * r = 4 * Real.pi ^ 2 + v ^ 2 := by linear_combination -hr
      field_simp [hpi.ne']
      linarith
    · intro hr
      rw [hr]
      field_simp [hpi.ne']
      ring
  have hmem := zeroSeam_cos_mem_Ioo hv
  have hθ_mem : θ ∈ Set.Ioo 0 Real.pi :=
    ⟨Real.arccos_pos.mpr hmem.2, Real.arccos_lt_pi.mpr hmem.1⟩
  have hcos_θ : Real.cos θ = (4 * Real.pi ^ 2 - v ^ 2) / (4 * Real.pi ^ 2 + v ^ 2) :=
    Real.cos_arccos hmem.1.le hmem.2.le
  have hsin_θ : Real.sin θ = (4 * Real.pi * v) / (4 * Real.pi ^ 2 + v ^ 2) := by
    dsimp [θ, rightUniformZeroSeamAngle]
    rw [Real.sin_arccos]
    have hdiff : 1 - ((4 * Real.pi ^ 2 - v ^ 2) / (4 * Real.pi ^ 2 + v ^ 2)) ^ 2 =
        ((4 * Real.pi * v) / (4 * Real.pi ^ 2 + v ^ 2)) ^ 2 := by
      field_simp [hden.ne']
      ring
    rw [hdiff, Real.sqrt_sq (by positivity)]
  have hu_eq : ρ + ρ * Real.cos θ = 2 * Real.pi := by
    rw [hcos_θ]
    dsimp [ρ, rightUniformZeroSeamRadius]
    field_simp [hpi.ne', hden.ne']
    ring
  have hv_eq : ρ * Real.sin θ = v := by
    rw [hsin_θ]
    dsimp [ρ, rightUniformZeroSeamRadius]
    field_simp [hpi.ne', hden.ne']
  have hle_ratio :
      (4 * Real.pi ^ 2 - v ^ 2) / (4 * Real.pi ^ 2 + v ^ 2) ≤
        (4 * Real.pi ^ 2 - 1) / (4 * Real.pi ^ 2 + 1) := by
    rw [div_le_div_iff₀ hden (by linarith)]
    nlinarith
  have hle_angle : rimDefectAngle ≤ θ :=
    Real.arccos_le_arccos hle_ratio
  exact ⟨hρ_gt, hcirc, huniq, hθ_mem, hu_eq, hv_eq, hle_angle, by linarith⟩

/-- **Source Discrepancy Counterexample (`Surface_uniformity.tex`, Section 5, lines 842–846)**:
along the `m = 0` singular seam `u = 0 ≡ 2π` (`1 ≤ v`),
the left/right reconstructed directors satisfy `n0 v · n2pi v = -cos ϑ(v)`. At the rim `v = 1`,
`ϑ(1) = rimDefectAngle < π / 2`, so the oriented mismatch is `π - rimDefectAngle > rimDefectAngle`
and the headless mismatch is `rimDefectAngle`; at `v = 2π > 1`, `ϑ(2π) = π / 2` gives headless
mismatch `arccos |n0(2π) · n2pi(2π)| = π / 2 > rimDefectAngle`. -/
theorem rightUniformZeroSeam_mismatch_counterexample (α : ℝ) :
    let n0 : ℝ → Fin 3 → ℝ := fun v ↦
      Real.cos α • psGeodesicTangent 0 v Real.pi - Real.sin α • psGeodesicNormal 0 v Real.pi
    let n2pi : ℝ → Fin 3 → ℝ := fun v ↦
      Real.cos α • psGeodesicTangent (2 * Real.pi) v (rightUniformZeroSeamAngle v) -
        Real.sin α • psGeodesicNormal (2 * Real.pi) v (rightUniformZeroSeamAngle v)
    (∀ v : ℝ, 1 ≤ v →
      pseudosphereR 0 v = pseudosphereR (2 * Real.pi) v ∧
      dotProduct (n0 v) (n2pi v) = -Real.cos (rightUniformZeroSeamAngle v)) ∧
    Real.arccos (dotProduct (n0 1) (n2pi 1)) = Real.pi - rimDefectAngle ∧
    rimDefectAngle < Real.pi - rimDefectAngle ∧
    Real.arccos |dotProduct (n0 1) (n2pi 1)| = rimDefectAngle ∧
    1 < 2 * Real.pi ∧
    Real.arccos |dotProduct (n0 (2 * Real.pi)) (n2pi (2 * Real.pi))| = Real.pi / 2 ∧
    rimDefectAngle < Real.pi / 2 := by
  intro n0 n2pi
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hden1 : 0 < 4 * Real.pi ^ 2 + 1 := by positivity
  have hcos_pos : 0 < (4 * Real.pi ^ 2 - 1) / (4 * Real.pi ^ 2 + 1) := by
    exact div_pos (by nlinarith) hden1
  have hmem1 := zeroSeam_cos_mem_Ioo (le_rfl : (1 : ℝ) ≤ 1)
  norm_num at hmem1
  have hcos_rim : Real.cos rimDefectAngle = (4 * Real.pi ^ 2 - 1) / (4 * Real.pi ^ 2 + 1) :=
    Real.cos_arccos hmem1.1.le hmem1.2.le
  have hrim_lt_half : rimDefectAngle < Real.pi / 2 := by
    rw [rimDefectAngle_def, ← Real.arccos_zero]
    exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨hmem1.1.le, hmem1.2.le⟩ hcos_pos
  have hrim_pos : 0 < rimDefectAngle := Real.arccos_pos.mpr hmem1.2
  have hdot : ∀ v : ℝ, 1 ≤ v →
      pseudosphereR 0 v = pseudosphereR (2 * Real.pi) v ∧
      dotProduct (n0 v) (n2pi v) = -Real.cos (rightUniformZeroSeamAngle v) := by
    intro v hv
    have hvsq : 0 ≤ v ^ 2 - 1 := by nlinarith
    have heu : psEu (2 * Real.pi) = psEu 0 := by
      simp only [psEu_def, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
    have hev : psEv (2 * Real.pi) v = psEv 0 v := by
      simp only [psEv_def, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
    have h11 : dotProduct (psEu 0) (psEu 0) = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    have h12 : dotProduct (psEu 0) (psEv 0 v) = 0 := by
      simp [dotProduct, Fin.sum_univ_three]
    have h21 : dotProduct (psEv 0 v) (psEu 0) = 0 := by rw [dotProduct_comm, h12]
    have h22 : dotProduct (psEv 0 v) (psEv 0 v) = 1 := by
      simp only [psEv_def, Real.cos_zero, Real.sin_zero, zero_div, neg_zero, dotProduct,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hv_ne : v ≠ 0 := by linarith
      field_simp [hv_ne]
      rw [Real.sq_sqrt hvsq]
      ring
    refine ⟨by simp [pseudosphereR_def], ?_⟩
    simp only [n0, n2pi, psGeodesicTangent_def, psGeodesicNormal_def, heu, hev, Real.sin_pi,
      Real.cos_pi, neg_smul, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
      neg_dotProduct, dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      h11, h12, h21, h22]
    linear_combination -Real.cos (rightUniformZeroSeamAngle v) * Real.sin_sq_add_cos_sq α
  have hdot1 : dotProduct (n0 1) (n2pi 1) = -Real.cos rimDefectAngle := by
    rw [(hdot 1 le_rfl).2]
    congr 2
    rw [rightUniformZeroSeamAngle, rimDefectAngle_def]
    norm_num
  have h1_lt_2pi : 1 < 2 * Real.pi := by linarith
  have h2pi_ang : rightUniformZeroSeamAngle (2 * Real.pi) = Real.pi / 2 := by
    have hz :
        (4 * Real.pi ^ 2 - (2 * Real.pi) ^ 2) / (4 * Real.pi ^ 2 + (2 * Real.pi) ^ 2) = 0 := by
      ring
    rw [rightUniformZeroSeamAngle, hz, Real.arccos_zero]
  have hdot2pi : dotProduct (n0 (2 * Real.pi)) (n2pi (2 * Real.pi)) = 0 := by
    rw [(hdot (2 * Real.pi) h1_lt_2pi.le).2, h2pi_ang, Real.cos_pi_div_two, neg_zero]
  refine ⟨hdot, ?_, by linarith, ?_, h1_lt_2pi, ?_, hrim_lt_half⟩
  · rw [hdot1, ← Real.cos_pi_sub, Real.arccos_cos (by linarith) (by linarith)]
  · rw [hdot1, abs_neg, abs_of_pos (by rw [hcos_rim]; exact hcos_pos),
      Real.arccos_cos hrim_pos.le (by linarith)]
  · rw [hdot2pi, abs_zero, Real.arccos_zero]

/-- Radius `ρ_right(u, v, m) = ((u - m)² + v²) / (2 (u - m))` of the right uniform circle
`(u - (ρ + m))² + v² = ρ²` passing through `(u, v)` (`m < u`). -/
def rightUniformRadius (u v m : ℝ) : ℝ :=
  ((u - m) ^ 2 + v ^ 2) / (2 * (u - m))

/-- Radius `ρ_left(u, v, m) = ((m - u)² + v²) / (2 (m - u))` of the left uniform circle
`(u - (-ρ + m))² + v² = ρ²` passing through `(u, v)` (`u < m`). -/
def leftUniformRadius (u v m : ℝ) : ℝ :=
  ((m - u) ^ 2 + v ^ 2) / (2 * (m - u))

/-- Exact trigonometric coordinates `(cos ϑ, sin ϑ)` along the right uniform circle passing
through `(u, v)` (`1 < v`, `m < u`). -/
theorem rightUniform_circle_coords {u v m : ℝ} (hv : 1 < v) (hm : m < u) :
    let ρ := rightUniformRadius u v m
    let c := ((u - m) ^ 2 - v ^ 2) / ((u - m) ^ 2 + v ^ 2)
    let s := (2 * (u - m) * v) / ((u - m) ^ 2 + v ^ 2)
    1 < ρ ∧ (u - (ρ + m)) ^ 2 + v ^ 2 = ρ ^ 2 ∧
      c ^ 2 + s ^ 2 = 1 ∧ (ρ + m) + ρ * c = u ∧ ρ * s = v := by
  intro ρ c s
  have hxm : 0 < u - m := by linarith
  have hv_pos : 0 < v := by linarith
  have hden : 0 < (u - m) ^ 2 + v ^ 2 := by positivity
  have hρ_gt : 1 < ρ := by
    dsimp [ρ, rightUniformRadius]
    rw [one_lt_div (by positivity)]
    nlinarith [sq_nonneg (u - m - 1)]
  have hcirc : (u - (ρ + m)) ^ 2 + v ^ 2 = ρ ^ 2 := by
    dsimp [ρ, rightUniformRadius]
    field_simp [hxm.ne']
    ring
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hden.ne']
    ring
  have hu : (ρ + m) + ρ * c = u := by
    dsimp [ρ, c, rightUniformRadius]
    field_simp [hxm.ne', hden.ne']
    ring
  have hv_eq : ρ * s = v := by
    dsimp [ρ, s, rightUniformRadius]
    field_simp [hxm.ne', hden.ne']
  exact ⟨hρ_gt, hcirc, hcs, hu, hv_eq⟩

/-- Exact trigonometric coordinates `(cos ϑ, sin ϑ)` along the left uniform circle passing
through `(u, v)` (`1 < v`, `u < m`). -/
theorem leftUniform_circle_coords {u v m : ℝ} (hv : 1 < v) (hm : u < m) :
    let ρ := leftUniformRadius u v m
    let c := -(((m - u) ^ 2 - v ^ 2) / ((m - u) ^ 2 + v ^ 2))
    let s := (2 * (m - u) * v) / ((m - u) ^ 2 + v ^ 2)
    1 < ρ ∧ (u - (-ρ + m)) ^ 2 + v ^ 2 = ρ ^ 2 ∧
      c ^ 2 + s ^ 2 = 1 ∧ (-ρ + m) + ρ * c = u ∧ ρ * s = v := by
  intro ρ c s
  have hmx : 0 < m - u := by linarith
  have hv_pos : 0 < v := by linarith
  have hden : 0 < (m - u) ^ 2 + v ^ 2 := by positivity
  have hρ_gt : 1 < ρ := by
    dsimp [ρ, leftUniformRadius]
    rw [one_lt_div (by positivity)]
    nlinarith [sq_nonneg (m - u - 1)]
  have hcirc : (u - (-ρ + m)) ^ 2 + v ^ 2 = ρ ^ 2 := by
    dsimp [ρ, leftUniformRadius]
    field_simp [hmx.ne']
    ring
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hden.ne']
    ring
  have hu : (-ρ + m) + ρ * c = u := by
    dsimp [ρ, c, leftUniformRadius]
    field_simp [hmx.ne', hden.ne']
    ring
  have hv_eq : ρ * s = v := by
    dsimp [ρ, s, leftUniformRadius]
    field_simp [hmx.ne', hden.ne']
  exact ⟨hρ_gt, hcirc, hcs, hu, hv_eq⟩

private lemma tendsto_one_sub_two_vsq_div (v : ℝ) :
    Tendsto (fun X : ℝ ↦ (X ^ 2 - v ^ 2) / (X ^ 2 + v ^ 2)) atTop (𝓝 1) := by
  have hX2 : Tendsto (fun X : ℝ ↦ X ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hden : Tendsto (fun X : ℝ ↦ X ^ 2 + v ^ 2) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (v ^ 2) hX2
  have hinv : Tendsto (fun X : ℝ ↦ (2 * v ^ 2) / (X ^ 2 + v ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hsub : Tendsto (fun X : ℝ ↦ 1 - (2 * v ^ 2) / (X ^ 2 + v ^ 2)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hinv
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [hden.eventually_gt_atTop 0] with X hX
  field_simp [hX.ne']
  ring

private lemma tendsto_two_X_v_div {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun X : ℝ ↦ (2 * X * v) / (X ^ 2 + v ^ 2)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun X : ℝ ↦ (2 * v) / X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hzero : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hinv ?_ ?_
  · filter_upwards [eventually_gt_atTop (|v| + 1)] with X hX
    have hX_pos : 0 < X := by linarith [abs_nonneg v]
    positivity
  · filter_upwards [eventually_gt_atTop (|v| + 1)] with X hX
    have hX_pos : 0 < X := by linarith [abs_nonneg v]
    have hden_pos : 0 < X ^ 2 + v ^ 2 := by positivity
    rw [div_le_div_iff₀ hden_pos hX_pos]
    nlinarith [sq_nonneg v]

/-- **Asymptotic Meridian Limit for Right Uniform Geodesics (`m → -∞`, line 848)**: for any
fixed `(u, v)` with `1 < v`, along the right uniform circles passing through `(u, v)`,
`cos ϑ(m) → 1` and `sin ϑ(m) → 0` as `m → -∞` (so the tangent vector
`-sin ϑ e_u + cos ϑ e_v → e_v` approaches upward meridians). -/
theorem tendsto_rightUniform_cos_sin_atBot (u : ℝ) {v : ℝ} (hv : 1 < v) :
    Tendsto (fun m : ℝ ↦ ((u - m) ^ 2 - v ^ 2) / ((u - m) ^ 2 + v ^ 2)) atBot (𝓝 1) ∧
      Tendsto (fun m : ℝ ↦ (2 * (u - m) * v) / ((u - m) ^ 2 + v ^ 2)) atBot (𝓝 0) := by
  have hv_pos : 0 < v := by linarith
  have hX : Tendsto (fun m : ℝ ↦ u - m) atBot atTop :=
    Filter.tendsto_atTop_add_const_left atBot u Filter.tendsto_neg_atBot_atTop
  refine ⟨(tendsto_one_sub_two_vsq_div v).comp hX, ?_⟩
  exact (tendsto_two_X_v_div hv_pos.le).comp hX

/-- **Asymptotic Meridian Limit for Left Uniform Geodesics (`m → +∞`, line 848)**: for any
fixed `(u, v)` with `1 < v`, along the left uniform circles passing through `(u, v)`,
`cos ϑ(m) → -1` and `sin ϑ(m) → 0` as `m → +∞` (so the tangent vector
`-sin ϑ e_u + cos ϑ e_v → -e_v` approaches downward meridians). -/
theorem tendsto_leftUniform_cos_sin_atTop (u : ℝ) {v : ℝ} (hv : 1 < v) :
    Tendsto (fun m : ℝ ↦ -(((m - u) ^ 2 - v ^ 2) / ((m - u) ^ 2 + v ^ 2))) atTop (𝓝 (-1)) ∧
      Tendsto (fun m : ℝ ↦ (2 * (m - u) * v) / ((m - u) ^ 2 + v ^ 2)) atTop (𝓝 0) := by
  have hv_pos : 0 < v := by linarith
  have hY : Tendsto (fun m : ℝ ↦ m - u) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (-u) tendsto_id
  refine ⟨((tendsto_one_sub_two_vsq_div v).comp hY).neg, ?_⟩
  exact (tendsto_two_X_v_div hv_pos.le).comp hY

/-- **Separating meridian limit (`ρ → +∞`, Section 5, line 765)**: for fixed `m : ℝ` and `1 < v`,
as `u → m⁺` along right uniform geodesics (`m < u`), `rightUniformRadius u v m → +∞`,
`cos ϑ(u) → -1`, and `sin ϑ(u) → 0`. -/
theorem tendsto_rightUniform_separating_meridian (m : ℝ) {v : ℝ} (hv : 1 < v) :
    Tendsto (fun u : ℝ ↦ rightUniformRadius u v m) (𝓝[>] m) atTop ∧
      Tendsto (fun u : ℝ ↦ ((u - m) ^ 2 - v ^ 2) / ((u - m) ^ 2 + v ^ 2))
        (𝓝[>] m) (𝓝 (-1)) ∧
      Tendsto (fun u : ℝ ↦ (2 * (u - m) * v) / ((u - m) ^ 2 + v ^ 2)) (𝓝[>] m) (𝓝 0) := by
  have hv_pos : 0 < v := by linarith
  have hd_t : Tendsto (fun u : ℝ ↦ u - m) (𝓝[>] m) (𝓝[>] 0) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ u - m) m := (continuousAt_id.sub continuousAt_const)
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu; exact sub_pos.mpr hu
  have hd_nhds : Tendsto (fun u : ℝ ↦ u - m) (𝓝[>] m) (𝓝 0) := hd_t.mono_right nhdsWithin_le_nhds
  have hden : Tendsto (fun u : ℝ ↦ (u - m) ^ 2 + v ^ 2) (𝓝[>] m) (𝓝 (v ^ 2)) := by
    simpa using (hd_nhds.pow 2).add_const (v ^ 2)
  have hrad : Tendsto (fun u : ℝ ↦ rightUniformRadius u v m) (𝓝[>] m) atTop := by
    have hd2 : Tendsto (fun u : ℝ ↦ 2 * (u - m)) (𝓝[>] m) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using hd_nhds.const_mul 2)
        (by filter_upwards [self_mem_nhdsWithin] with u hu; exact mul_pos two_pos (sub_pos.mpr hu))
    have hinv : Tendsto (fun u : ℝ ↦ (2 * (u - m))⁻¹) (𝓝[>] m) atTop :=
      tendsto_inv_nhdsGT_zero.comp hd2
    have hmul : Tendsto (fun u : ℝ ↦ ((u - m) ^ 2 + v ^ 2) * (2 * (u - m))⁻¹)
        (𝓝[>] m) atTop :=
      Filter.Tendsto.pos_mul_atTop (by positivity : 0 < v ^ 2) hden hinv
    simpa only [rightUniformRadius, div_eq_mul_inv] using hmul
  refine ⟨hrad, ?_, ?_⟩
  · have hnum : Tendsto (fun u : ℝ ↦ (u - m) ^ 2 - v ^ 2) (𝓝[>] m) (𝓝 (-(v ^ 2))) := by
      simpa using (hd_nhds.pow 2).sub_const (v ^ 2)
    have hq : Tendsto (fun u : ℝ ↦ ((u - m) ^ 2 - v ^ 2) / ((u - m) ^ 2 + v ^ 2))
        (𝓝[>] m) (𝓝 (-(v ^ 2) / v ^ 2)) := hnum.div hden (pow_ne_zero 2 hv_pos.ne')
    simpa [neg_div, div_self (pow_ne_zero 2 hv_pos.ne')] using hq
  · have hnum : Tendsto (fun u : ℝ ↦ 2 * (u - m) * v) (𝓝[>] m) (𝓝 0) := by
      simpa using (hd_nhds.const_mul 2).mul_const v
    have hq : Tendsto (fun u : ℝ ↦ (2 * (u - m) * v) / ((u - m) ^ 2 + v ^ 2))
        (𝓝[>] m) (𝓝 (0 / v ^ 2)) := hnum.div hden (pow_ne_zero 2 hv_pos.ne')
    simpa using hq

/-- **Separating meridian limit (`ρ → +∞`, Section 5, line 765)**: for fixed `m : ℝ` and `1 < v`,
as `u → m⁻` along left uniform geodesics (`u < m`), `leftUniformRadius u v m → +∞`,
`cos ϑ(u) → 1`, and `sin ϑ(u) → 0`. -/
theorem tendsto_leftUniform_separating_meridian (m : ℝ) {v : ℝ} (hv : 1 < v) :
    Tendsto (fun u : ℝ ↦ leftUniformRadius u v m) (𝓝[<] m) atTop ∧
      Tendsto (fun u : ℝ ↦ -(((m - u) ^ 2 - v ^ 2) / ((m - u) ^ 2 + v ^ 2)))
        (𝓝[<] m) (𝓝 1) ∧
      Tendsto (fun u : ℝ ↦ (2 * (m - u) * v) / ((m - u) ^ 2 + v ^ 2)) (𝓝[<] m) (𝓝 0) := by
  have hv_pos : 0 < v := by linarith
  have hd_t : Tendsto (fun u : ℝ ↦ m - u) (𝓝[<] m) (𝓝[>] 0) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ m - u) m := (continuousAt_const.sub continuousAt_id)
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu; exact sub_pos.mpr hu
  have hd_nhds : Tendsto (fun u : ℝ ↦ m - u) (𝓝[<] m) (𝓝 0) := hd_t.mono_right nhdsWithin_le_nhds
  have hden : Tendsto (fun u : ℝ ↦ (m - u) ^ 2 + v ^ 2) (𝓝[<] m) (𝓝 (v ^ 2)) := by
    simpa using (hd_nhds.pow 2).add_const (v ^ 2)
  have hrad : Tendsto (fun u : ℝ ↦ leftUniformRadius u v m) (𝓝[<] m) atTop := by
    have hd2 : Tendsto (fun u : ℝ ↦ 2 * (m - u)) (𝓝[<] m) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using hd_nhds.const_mul 2)
        (by filter_upwards [self_mem_nhdsWithin] with u hu; exact mul_pos two_pos (sub_pos.mpr hu))
    have hinv : Tendsto (fun u : ℝ ↦ (2 * (m - u))⁻¹) (𝓝[<] m) atTop :=
      tendsto_inv_nhdsGT_zero.comp hd2
    have hmul : Tendsto (fun u : ℝ ↦ ((m - u) ^ 2 + v ^ 2) * (2 * (m - u))⁻¹)
        (𝓝[<] m) atTop :=
      Filter.Tendsto.pos_mul_atTop (by positivity : 0 < v ^ 2) hden hinv
    simpa only [leftUniformRadius, div_eq_mul_inv] using hmul
  refine ⟨hrad, ?_, ?_⟩
  · have hnum : Tendsto (fun u : ℝ ↦ (m - u) ^ 2 - v ^ 2) (𝓝[<] m) (𝓝 (-(v ^ 2))) := by
      simpa using (hd_nhds.pow 2).sub_const (v ^ 2)
    have hq := (hnum.div hden (pow_ne_zero 2 hv_pos.ne')).neg
    simpa [neg_div, div_self (pow_ne_zero 2 hv_pos.ne')] using hq
  · have hnum : Tendsto (fun u : ℝ ↦ 2 * (m - u) * v) (𝓝[<] m) (𝓝 0) := by
      simpa using (hd_nhds.const_mul 2).mul_const v
    have hq : Tendsto (fun u : ℝ ↦ (2 * (m - u) * v) / ((m - u) ^ 2 + v ^ 2))
        (𝓝[<] m) (𝓝 (0 / v ^ 2)) := hnum.div hden (pow_ne_zero 2 hv_pos.ne')
    simpa using hq

end RightLeftFamiliesAndAsymptotics

end Papers.arxiv_2505_06037
