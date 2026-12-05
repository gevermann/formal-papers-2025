module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil Beri, John Palastro, Qian Qian, Kyle
   Miller, Brandon Russell, Alexander Thomas, "Photon Phase-Space Dynamics in a Plasma Wakefield
   Accelerator", arXiv:2512.08295 (v1), https://arxiv.org/abs/2512.08295v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08295.LinearTrajectories
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Self-Similar Solutions to the Linearized Photon Kinetic Theory

Formalizes Section 4 ("Self-Similar Solutions to the Linear Theory") of Beri et al., "Photon
Phase-Space Dynamics in a Plasma Wakefield Accelerator" (`arXiv:2512.08295v1`), covering the
similarity transformation to scaled phase-space coordinates `(χ_1, χ_2)`, the autonomous
scaled ray ODEs in logarithmic shift `θ`, exact closed-form elliptical trajectories and
periodicity, the Courant–Snyder (Twiss) quadratic invariant, photon emittance, principal-axis
diagonalization at skew angle `-π/4` and eccentricity `√(6 / 7)`, the polar phase-space angular
velocity and its extrema at `φ = ±π/4`, the uniquely matched pulse duration `τ` and initial chirp
`b_0`, vanishing of the oscillatory moment coefficients, and the stationary self-similar
phase-space density in scaled coordinates, its physical-coordinate `(Δξ, Δk)`
pullback, Jacobian pushforward identity, 2D Gaussian normalization, and conserved total photon
number.

## Main declarations

- `Papers.arxiv_2512_08295.scaledChi1` / `scaledChi2` / `scaledCoordMap` /
  `scaledCoordLinearEquiv`: Similarity transformation `(Δξ, Δk) ↦ (χ_1, χ_2)`
  with constant Jacobian determinant `A_d / k_{δ0}` and inverse Jacobian `k_{δ0} / A_d`.
- `Papers.arxiv_2512_08295.IsScaledWakeRayTheta` / `chiTraj1` / `chiTraj2` / `chiTrajTheta1` /
  `chiTrajTheta2`: Autonomous scaled ray equations, exact elliptical
  trajectories, and `4π` / `2π`-quadratic periodicity in `√7 θ`.
- `Papers.arxiv_2512_08295.courantSnyderForm` / `photonEmittance` / `ellipseSemiMajor` /
  `ellipseSemiMinor` / `ellipseEccentricity`: Courant–Snyder (Twiss) quadratic invariant,
  principal-axis diagonalization at `-π/4`, area `π ε_γ`, and eccentricity
  `√(6 / 7)`.
- `Papers.arxiv_2512_08295.scaledAngularVelocity`: Polar phase-space angular velocity
  `dφ/dθ = -2 - (3 / 2) sin(2 φ)` and sharp bounds
  `1/2 ≤ |dφ/dθ| ≤ 7/2`.
- `Papers.arxiv_2512_08295.selfSimilarTau` / `selfSimilarChirp` / `pulseMatching_unique`:
  Unique pulse duration `τ` and initial chirp `b_0`
  producing stationary self-similar evolution.
- `Papers.arxiv_2512_08295.selfSimilarDensity` / `selfSimilarDensityPullback` /
  `integral_selfSimilarDensity_mul_eq_physical` /
  `selfSimilarDensity_prefactor_eq_gaussian_normalization` / `selfSimilarDensity_integral`:
  Exact pushforward self-similar density in `(χ_1, χ_2)` coordinates, its
  physical-coordinate `(Δξ, Δk)` pullback, Jacobian pushforward bridge, 2D Gaussian normalization
  from Eq. `(25)`, and conserved `dχ_1 dχ_2` photon-number integral.

## Source correspondence

- `scaledChi1`, `scaledChi2`, `scaledCoordMap`, `scaledCoordLinearEquiv`,
  `scaledCoordMap_jacobian_det`, `scaledCoordMap_inv_jacobian_det`: Section 4.
- `IsScaledWakeRayTheta`, `linWakeRayTheta_iff_scaledWakeRayTheta`,
  `linWakeRayKDelta_iff_scaledWakeRayTheta`: Section 4.
- `chiTraj1`, `chiTraj2`, `chiTrajTheta1`, `chiTrajTheta2`, `chiTrajTheta_hasDerivAt`,
  `chiTrajTheta_periodic`, `chiTraj_quadratic_periodic`: Section 4.
- `courantSnyderForm`, `photonEmittance`, `courantSnyderForm_principal_axes`,
  `courantSnyderForm_diag`, `courantSnyderForm_chiTraj`, `courantSnyderForm_eq_canonical_ellipse`,
  `ellipse_area`, `ellipse_eccentricity_formula`, `ellipse_radius_bounds`:
  Section 4.
- `scaledAngularVelocity`, `scaledAngularVelocity_eq`, `abs_scaledAngularVelocity_bounds`,
  `hasDerivAt_polarAngle_eq_scaledAngularVelocity`,
  `hasDerivAt_arctan_div_eq_scaledAngularVelocity`,
  `hasDerivAt_arctan_cochart_eq_scaledAngularVelocity`: Section 4.
- `selfSimilarVarChi`, `selfSimilarCovarChi`, `selfSimilarTau`, `selfSimilarChirp`,
  `pulseMatching_moments`, `pulseMatching_unique`, `selfSimilar_moment_coeffs`,
  `selfSimilar_moment_fractions`:
  Section 4.
- `selfSimilarDensity`, `selfSimilarDensityPullback`,
  `selfSimilarDensity_eq_jacobian_mul_pullback`,
  `selfSimilarDensityPullback_eq_jacobian_mul_density`,
  `selfSimilarDensity_prefactor_eq_gaussian_normalization`,
  `selfSimilarDensity_eq_courantSnyder`, `selfSimilarDensityPullback_eq_courantSnyder`,
  `selfSimilarDensity_invariant_along_traj`, `selfSimilarDensityPullback_invariant_along_traj`,
  `selfSimilarDensityPullback_eq_initial`, `selfSimilarDensity_mul_jacobian_eq_initial`,
  `selfSimilarDensityPullback_eq_pullback_initial`,
  `selfSimilarDensity_mul_jacobian_eq_pullback_initial`,
  `integral_selfSimilarDensity_mul_eq_physical`,
  `integral_selfSimilarDensity_mul_eq_initial_pullback`,
  `selfSimilarDensity_integral`, `selfSimilarDensity_integral_eq_initial`,
  `selfSimilarDensityPullback_integral`:
  Section 4 ( and comparison with , ).
-/

namespace Papers.arxiv_2512_08295

public section

private theorem sqrt7_ne : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
private theorem sqrt7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
private theorem sqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
private theorem sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem sqrt_div_mul_self {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * Real.sqrt (b / a) = 1 := by
  rw [← Real.sqrt_mul (div_pos ha hb).le, div_mul_div_cancel₀ hb.ne', div_self ha.ne',
    Real.sqrt_one]

private theorem rpow7_quarter_sq : ((7 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 7 := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 7),
    show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

private theorem rpow7_neg_quarter_sq : ((7 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = 1 / Real.sqrt 7 := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 7),
    show (-(1 / 4 : ℝ)) * ((2 : ℕ) : ℝ) = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 7), ← Real.sqrt_eq_rpow, one_div]

/-! ### Scaled Phase-Space Coordinates and Equations of Motion -/

/-- First scaled phase-space coordinate `χ_1 = √(k_δ / k_{δ0}) A_d Δξ`. -/
noncomputable def scaledChi1 (Ad kδ0 kδ Δξ : ℝ) : ℝ :=
  Real.sqrt (kδ / kδ0) * Ad * Δξ

/-- Second scaled phase-space coordinate `χ_2 = √(k_{δ0} / k_δ) (Δk / k_{δ0})`. -/
noncomputable def scaledChi2 (kδ0 kδ Δk : ℝ) : ℝ :=
  Real.sqrt (kδ0 / kδ) * (Δk / kδ0)

theorem scaledChi1_def (Ad kδ0 kδ Δξ : ℝ) :
    scaledChi1 Ad kδ0 kδ Δξ = Real.sqrt (kδ / kδ0) * Ad * Δξ := by rfl

theorem scaledChi2_def (kδ0 kδ Δk : ℝ) :
    scaledChi2 kδ0 kδ Δk = Real.sqrt (kδ0 / kδ) * (Δk / kδ0) := by rfl

@[simp]
theorem scaledChi1_self {kδ0 : ℝ} (hk0 : 0 < kδ0) (Ad Δξ : ℝ) :
    scaledChi1 Ad kδ0 kδ0 Δξ = Ad * Δξ := by
  rw [scaledChi1_def, div_self hk0.ne', Real.sqrt_one, one_mul]

@[simp]
theorem scaledChi2_self {kδ0 : ℝ} (hk0 : 0 < kδ0) (Δk : ℝ) :
    scaledChi2 kδ0 kδ0 Δk = Δk / kδ0 := by
  rw [scaledChi2_def, div_self hk0.ne', Real.sqrt_one, one_mul]

/-- Phase-space area scaling `χ_1 χ_2 = (A_d / k_{δ0}) Δξ Δk` for `k_{δ0}, k_δ > 0`. -/
theorem scaledChi1_mul_scaledChi2 {kδ0 kδ : ℝ} (hk0 : 0 < kδ0) (hk : 0 < kδ)
    (Ad Δξ Δk : ℝ) :
    scaledChi1 Ad kδ0 kδ Δξ * scaledChi2 kδ0 kδ Δk = (Ad / kδ0) * (Δξ * Δk) := by
  rw [scaledChi1_def, scaledChi2_def]
  calc _ = (Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ)) * ((Ad / kδ0) * (Δξ * Δk)) := by ring
    _ = (Ad / kδ0) * (Δξ * Δk) := by rw [sqrt_div_mul_self hk hk0, one_mul]

/-- Inverse spatial coordinate `Δξ = √(k_{δ0} / k_δ) (χ_1 / A_d)`. -/
noncomputable def unscaledDeltaXi (Ad kδ0 kδ χ1 : ℝ) : ℝ :=
  Real.sqrt (kδ0 / kδ) * (χ1 / Ad)

/-- Inverse wavenumber coordinate `Δk = k_{δ0} √(k_δ / k_{δ0}) χ_2`. -/
noncomputable def unscaledDeltaK (kδ0 kδ χ2 : ℝ) : ℝ :=
  kδ0 * Real.sqrt (kδ / kδ0) * χ2

theorem unscaledDeltaXi_def (Ad kδ0 kδ χ1 : ℝ) :
    unscaledDeltaXi Ad kδ0 kδ χ1 = Real.sqrt (kδ0 / kδ) * (χ1 / Ad) := by rfl

theorem unscaledDeltaK_def (kδ0 kδ χ2 : ℝ) :
    unscaledDeltaK kδ0 kδ χ2 = kδ0 * Real.sqrt (kδ / kδ0) * χ2 := by rfl

/-- Right-inverse identity `scaledChi1 Ad kδ0 kδ (unscaledDeltaXi Ad kδ0 kδ χ1) = χ1`. -/
theorem scaledChi1_unscaledDeltaXi {Ad kδ0 kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hk : 0 < kδ) (χ1 : ℝ) :
    scaledChi1 Ad kδ0 kδ (unscaledDeltaXi Ad kδ0 kδ χ1) = χ1 := by
  rw [scaledChi1_def, unscaledDeltaXi_def]
  calc _ = (Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ)) * (Ad * (χ1 / Ad)) := by ring
    _ = χ1 := by rw [sqrt_div_mul_self hk hk0, one_mul, mul_div_cancel₀ _ hAd]

/-- Left-inverse identity `unscaledDeltaXi Ad kδ0 kδ (scaledChi1 Ad kδ0 kδ Δξ) = Δξ`. -/
theorem unscaledDeltaXi_scaledChi1 {Ad kδ0 kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hk : 0 < kδ) (Δξ : ℝ) :
    unscaledDeltaXi Ad kδ0 kδ (scaledChi1 Ad kδ0 kδ Δξ) = Δξ := by
  rw [unscaledDeltaXi_def, scaledChi1_def]
  calc _ = (Real.sqrt (kδ0 / kδ) * Real.sqrt (kδ / kδ0)) * (Ad * Δξ / Ad) := by ring
    _ = Δξ := by rw [sqrt_div_mul_self hk0 hk, one_mul, mul_div_cancel_left₀ _ hAd]

/-- Right-inverse identity `scaledChi2 kδ0 kδ (unscaledDeltaK kδ0 kδ χ2) = χ2`. -/
theorem scaledChi2_unscaledDeltaK {kδ0 kδ : ℝ} (hk0 : 0 < kδ0) (hk : 0 < kδ) (χ2 : ℝ) :
    scaledChi2 kδ0 kδ (unscaledDeltaK kδ0 kδ χ2) = χ2 := by
  rw [scaledChi2_def, unscaledDeltaK_def]
  calc _ = (Real.sqrt (kδ0 / kδ) * Real.sqrt (kδ / kδ0)) * (kδ0 * χ2 / kδ0) := by ring
    _ = χ2 := by rw [sqrt_div_mul_self hk0 hk, one_mul, mul_div_cancel_left₀ _ hk0.ne']

/-- Left-inverse identity `unscaledDeltaK kδ0 kδ (scaledChi2 kδ0 kδ Δk) = Δk`. -/
theorem unscaledDeltaK_scaledChi2 {kδ0 kδ : ℝ} (hk0 : 0 < kδ0) (hk : 0 < kδ) (Δk : ℝ) :
    unscaledDeltaK kδ0 kδ (scaledChi2 kδ0 kδ Δk) = Δk := by
  rw [unscaledDeltaK_def, scaledChi2_def]
  calc _ = (Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ)) * (kδ0 * (Δk / kδ0)) := by ring
    _ = Δk := by rw [sqrt_div_mul_self hk hk0, one_mul, mul_div_cancel₀ _ hk0.ne']

/-- Similarity coordinate transformation `(Δξ, Δk) ↦ (χ_1, χ_2)` on `ℝ × ℝ`. -/
noncomputable def scaledCoordMap (Ad kδ0 kδ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (scaledChi1 Ad kδ0 kδ p.1, scaledChi2 kδ0 kδ p.2)

/-- Definitional expansion of `scaledCoordMap`. -/
theorem scaledCoordMap_def (Ad kδ0 kδ : ℝ) (p : ℝ × ℝ) :
    scaledCoordMap Ad kδ0 kδ p = (scaledChi1 Ad kδ0 kδ p.1, scaledChi2 kδ0 kδ p.2) := by rfl

/-- Linear equivalence `(Δξ, Δk) ≃ (χ_1, χ_2)` for `A_d ≠ 0`, `k_{δ0} > 0`, `k_δ > 0`. -/
noncomputable def scaledCoordLinearEquiv {Ad kδ0 kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hk : 0 < kδ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun := scaledCoordMap Ad kδ0 kδ
  invFun p := (unscaledDeltaXi Ad kδ0 kδ p.1, unscaledDeltaK kδ0 kδ p.2)
  left_inv p := by
    ext <;> simp [scaledCoordMap, unscaledDeltaXi_scaledChi1 hAd hk0 hk,
      unscaledDeltaK_scaledChi2 hk0 hk]
  right_inv p := by
    ext <;> simp [scaledCoordMap, scaledChi1_unscaledDeltaXi hAd hk0 hk,
      scaledChi2_unscaledDeltaK hk0 hk]
  map_add' p q := by ext <;> simp [scaledCoordMap, scaledChi1_def, scaledChi2_def] <;> ring
  map_smul' c p := by ext <;> simp [scaledCoordMap, scaledChi1_def, scaledChi2_def] <;> ring

/-- Jacobian determinant `A_d / k_{δ0}` of `(Δξ, Δk) ↦ (χ_1, χ_2)`. -/
theorem scaledCoordMap_jacobian_det {kδ0 kδ : ℝ} (hk0 : 0 < kδ0) (hk : 0 < kδ) (Ad : ℝ) :
    scaledChi1 Ad kδ0 kδ 1 * scaledChi2 kδ0 kδ 1 = Ad / kδ0 := by
  simpa using scaledChi1_mul_scaledChi2 hk0 hk Ad 1 1

/-- Inverse Jacobian determinant `k_{δ0} / A_d` of `(χ_1, χ_2) ↦ (Δξ, Δk)`. -/
theorem scaledCoordMap_inv_jacobian_det {Ad kδ0 kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hk : 0 < kδ) :
    unscaledDeltaXi Ad kδ0 kδ 1 * unscaledDeltaK kδ0 kδ 1 = kδ0 / Ad := by
  rw [unscaledDeltaXi_def, unscaledDeltaK_def]
  calc _ = (Real.sqrt (kδ0 / kδ) * Real.sqrt (kδ / kδ0)) * (kδ0 / Ad) := by
            field_simp [hAd]
    _ = kδ0 / Ad := by rw [sqrt_div_mul_self hk0 hk, one_mul]

/-- Autonomous scaled ODE system in logarithmic shift `θ`:
`dχ_1/dθ = (3/2) χ_1 + 2 χ_2` and `dχ_2/dθ = -2 χ_1 - (3/2) χ_2`. -/
def IsScaledWakeRayTheta (χ1 χ2 : ℝ → ℝ) : Prop :=
  ∀ θ,
    HasDerivAt χ1 ((3 / 2 : ℝ) * χ1 θ + 2 * χ2 θ) θ ∧
    HasDerivAt χ2 (-2 * χ1 θ - (3 / 2 : ℝ) * χ2 θ) θ

theorem isScaledWakeRayTheta_iff (χ1 χ2 : ℝ → ℝ) :
    IsScaledWakeRayTheta χ1 χ2 ↔
      ∀ θ,
        HasDerivAt χ1 ((3 / 2 : ℝ) * χ1 θ + 2 * χ2 θ) θ ∧
        HasDerivAt χ2 (-2 * χ1 θ - (3 / 2 : ℝ) * χ2 θ) θ := Iff.rfl

/-- Equivalence between the constant-coefficient `θ`-system and
`IsScaledWakeRayTheta` via `χ_1(θ) = e^{θ/2} A_d x_1(θ)` and
`χ_2(θ) = e^{θ/2} x_2(θ)`. -/
theorem linWakeRayTheta_iff_scaledWakeRayTheta {Ad : ℝ} (hAd : Ad ≠ 0) {x1 x2 : ℝ → ℝ} :
    (∀ θ,
        HasDerivAt x1 (x1 θ + (2 / Ad) * x2 θ) θ ∧
        HasDerivAt x2 (-2 * Ad * x1 θ - 2 * x2 θ) θ) ↔
      IsScaledWakeRayTheta (fun θ ↦ Real.exp (θ / 2) * Ad * x1 θ)
        (fun θ ↦ Real.exp (θ / 2) * x2 θ) := by
  have hexp (θ : ℝ) :
      HasDerivAt (fun t ↦ Real.exp (t / 2)) ((1 / 2 : ℝ) * Real.exp (θ / 2)) θ :=
    ((hasDerivAt_id θ).div_const 2).exp.congr_deriv (by simp [div_eq_mul_inv]; ring)
  have hexp_neg (θ : ℝ) :
      HasDerivAt (fun t ↦ Real.exp (-(t / 2))) (-(1 / 2 : ℝ) * Real.exp (-(θ / 2))) θ :=
    (((hasDerivAt_id θ).div_const 2).neg.exp).congr_deriv (by simp [div_eq_mul_inv]; ring)
  constructor
  · intro h θ
    obtain ⟨hx1, hx2⟩ := h θ
    refine ⟨(((hexp θ).mul_const Ad).mul hx1).congr_deriv ?_,
      ((hexp θ).mul hx2).congr_deriv (by ring)⟩
    field_simp [hAd]; ring
  · intro h θ
    obtain ⟨hχ1, hχ2⟩ := h θ
    have hfun1 :
        (fun t ↦ (Real.exp (-(t / 2)) / Ad) * (Real.exp (t / 2) * Ad * x1 t)) = x1 := by
      ext t; have hp := (Real.exp_pos (t / 2)).ne'; rw [Real.exp_neg]; field_simp [hAd, hp]
    have hfun2 : (fun t ↦ Real.exp (-(t / 2)) * (Real.exp (t / 2) * x2 t)) = x2 := by
      ext t; have hp := (Real.exp_pos (t / 2)).ne'; rw [Real.exp_neg]; field_simp [hp]
    have h1 := (((hexp_neg θ).div_const Ad).mul hχ1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simpa [Pi.mul_apply] using (congrFun hfun1 t).symm)
    have h2 := ((hexp_neg θ).mul hχ2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simpa [Pi.mul_apply] using (congrFun hfun2 t).symm)
    have hprod : Real.exp (-(θ / 2)) * Real.exp (θ / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    refine ⟨h1.congr_deriv ?_, h2.congr_deriv ?_⟩
    · calc _ = (Real.exp (-(θ / 2)) * Real.exp (θ / 2)) * (x1 θ + (2 / Ad) * x2 θ) := by
            field_simp [hAd]; ring
          _ = _ := by rw [hprod, one_mul]
    · calc _ = (Real.exp (-(θ / 2)) * Real.exp (θ / 2)) * (-2 * Ad * x1 θ - 2 * x2 θ) := by ring
          _ = _ := by rw [hprod, one_mul]

/-- Equivalence between the `k_δ`-system on `(0, ∞)` and
`IsScaledWakeRayTheta` under `k_δ = k_{δ0} e^θ`. -/
theorem linWakeRayKDelta_iff_scaledWakeRayTheta {Ad kδ0 : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    {Δξ Δk : ℝ → ℝ} :
    (∀ kδ, 0 < kδ →
        HasDerivAt Δξ ((1 / kδ) * Δξ kδ + (2 / (Ad * kδ ^ 2)) * Δk kδ) kδ ∧
        HasDerivAt Δk (-2 * Ad * Δξ kδ - (1 / kδ) * Δk kδ) kδ) ↔
      IsScaledWakeRayTheta
        (fun θ ↦ scaledChi1 Ad kδ0 (kδ0 * Real.exp θ) (Δξ (kδ0 * Real.exp θ)))
        (fun θ ↦ scaledChi2 kδ0 (kδ0 * Real.exp θ) (Δk (kδ0 * Real.exp θ))) := by
  have hχ1 : (fun θ ↦ scaledChi1 Ad kδ0 (kδ0 * Real.exp θ) (Δξ (kδ0 * Real.exp θ))) =
      fun θ ↦ Real.exp (θ / 2) * Ad * Δξ (kδ0 * Real.exp θ) := by
    ext θ; rw [scaledChi1_def, mul_div_cancel_left₀ _ hk0.ne']
    rw [show Real.exp θ = (Real.exp (θ / 2)) ^ 2 by rw [sq, ← Real.exp_add, add_halves],
      Real.sqrt_sq (Real.exp_pos _).le]
  have hχ2 : (fun θ ↦ scaledChi2 kδ0 (kδ0 * Real.exp θ) (Δk (kδ0 * Real.exp θ))) =
      fun θ ↦ Real.exp (θ / 2) * (Δk (kδ0 * Real.exp θ) / (kδ0 * Real.exp θ)) := by
    ext θ; rw [scaledChi2_def]
    have hinv : kδ0 / (kδ0 * Real.exp θ) = (Real.exp (-(θ / 2))) ^ 2 := by
      rw [sq, ← Real.exp_add, show -(θ / 2) + -(θ / 2) = -θ by ring, Real.exp_neg]
      field_simp [hk0.ne']
    rw [hinv, Real.sqrt_sq (Real.exp_pos _).le, Real.exp_neg,
      show Real.exp θ = Real.exp (θ / 2) * Real.exp (θ / 2) by rw [← Real.exp_add, add_halves]]
    field_simp [hk0.ne', (Real.exp_pos (θ / 2)).ne']
  rw [hχ1, hχ2, ← linWakeRayTheta_iff_scaledWakeRayTheta hAd]
  constructor
  · intro hkd θ
    have hp := mul_pos hk0 (Real.exp_pos θ)
    obtain ⟨hξ, hk⟩ := hkd (kδ0 * Real.exp θ) hp
    have harg : HasDerivAt (fun t ↦ kδ0 * Real.exp t) (kδ0 * Real.exp θ) θ := by
      simpa using (Real.hasDerivAt_exp θ).const_mul kδ0
    refine ⟨(hξ.comp θ harg).congr_deriv ?_, ((hk.comp θ harg).div harg hp.ne').congr_deriv ?_⟩
    · field_simp [hAd, hp.ne']
    · dsimp only [Function.comp_apply]; field_simp [hp.ne']; ring
  · intro hth kδ hkpos
    have hk_eq : kδ0 * Real.exp (logShift kδ0 kδ) = kδ := by
      rw [logShift_def, Real.exp_log (div_pos hkpos hk0)]; field_simp [hk0.ne']
    obtain ⟨hx1, hx2⟩ := hth (logShift kδ0 kδ)
    have hlog := hasDerivAt_logShift hk0 hkpos
    have hf1 : ((fun θ ↦ Δξ (kδ0 * Real.exp θ)) ∘ logShift kδ0) =ᶠ[nhds kδ] Δξ := by
      filter_upwards [eventually_gt_nhds hkpos] with s hs
      simp only [Function.comp_apply, logShift_def, Real.exp_log (div_pos hs hk0)]
      field_simp [hk0.ne']
    have hf2 :
        (((fun θ ↦ Δk (kδ0 * Real.exp θ) / (kδ0 * Real.exp θ)) ∘ logShift kδ0) * id)
          =ᶠ[nhds kδ] Δk := by
      filter_upwards [eventually_gt_nhds hkpos] with s hs
      have hse : kδ0 * Real.exp (logShift kδ0 s) = s := by
        rw [logShift_def, Real.exp_log (div_pos hs hk0)]; field_simp [hk0.ne']
      simp only [Pi.mul_apply, Function.comp_apply, id_eq, hse, div_mul_cancel₀ _ hs.ne']
    refine ⟨((hx1.comp kδ hlog).congr_of_eventuallyEq hf1.symm).congr_deriv ?_,
      (((hx2.comp kδ hlog).mul (hasDerivAt_id kδ)).congr_of_eventuallyEq hf2.symm).congr_deriv ?_⟩
    · rw [hk_eq]; field_simp [hAd, hkpos.ne']
    · dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]; rw [hk_eq]
      field_simp [hkpos.ne']; ring

/-! ### Closed-Form Scaled Trajectories and Periodicity -/

/-- Exact closed-form first scaled trajectory `χ_1(k_δ) = R cos(Θ)`. -/
noncomputable def chiTraj1 (Ad kδ0 Δξ0 Δk0 kδ : ℝ) : ℝ :=
  Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) * Real.cos (oscillationPhase Ad kδ0 Δξ0 Δk0 kδ)

/-- Exact closed-form second scaled trajectory `χ_2(k_δ) = -R sin(Θ + ψ)`. -/
noncomputable def chiTraj2 (Ad kδ0 Δξ0 Δk0 kδ : ℝ) : ℝ :=
  -Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) *
    Real.sin (oscillationPhase Ad kδ0 Δξ0 Δk0 kδ + phaseOffset)

/-- Closed-form first scaled trajectory parameterized by logarithmic shift `θ`. -/
noncomputable def chiTrajTheta1 (Ad kδ0 Δξ0 Δk0 θ : ℝ) : ℝ :=
  Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) *
    Real.cos ((Real.sqrt 7 / 2) * θ - initialPhase Ad kδ0 Δξ0 Δk0)

/-- Closed-form second scaled trajectory parameterized by logarithmic shift `θ`. -/
noncomputable def chiTrajTheta2 (Ad kδ0 Δξ0 Δk0 θ : ℝ) : ℝ :=
  -Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) *
    Real.sin ((Real.sqrt 7 / 2) * θ - initialPhase Ad kδ0 Δξ0 Δk0 + phaseOffset)

theorem chiTraj1_def (Ad kδ0 Δξ0 Δk0 kδ : ℝ) :
    chiTraj1 Ad kδ0 Δξ0 Δk0 kδ =
      Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) *
        Real.cos (oscillationPhase Ad kδ0 Δξ0 Δk0 kδ) := by rfl

theorem chiTraj2_def (Ad kδ0 Δξ0 Δk0 kδ : ℝ) :
    chiTraj2 Ad kδ0 Δξ0 Δk0 kδ =
      -Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) *
        Real.sin (oscillationPhase Ad kδ0 Δξ0 Δk0 kδ + phaseOffset) := by rfl

theorem chiTrajTheta1_def (Ad kδ0 Δξ0 Δk0 θ : ℝ) :
    chiTrajTheta1 Ad kδ0 Δξ0 Δk0 θ =
      Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) *
        Real.cos ((Real.sqrt 7 / 2) * θ - initialPhase Ad kδ0 Δξ0 Δk0) := by rfl

theorem chiTrajTheta2_def (Ad kδ0 Δξ0 Δk0 θ : ℝ) :
    chiTrajTheta2 Ad kδ0 Δξ0 Δk0 θ =
      -Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) *
        Real.sin ((Real.sqrt 7 / 2) * θ - initialPhase Ad kδ0 Δξ0 Δk0 + phaseOffset) := by rfl

/-- Logarithmic-shift reparameterization of `chiTraj1`. -/
theorem chiTraj1_eq_chiTrajTheta1 (Ad kδ0 Δξ0 Δk0 kδ : ℝ) :
    chiTraj1 Ad kδ0 Δξ0 Δk0 kδ = chiTrajTheta1 Ad kδ0 Δξ0 Δk0 (logShift kδ0 kδ) := by
  rw [chiTraj1_def, chiTrajTheta1_def, oscillationPhase_def]

/-- Logarithmic-shift reparameterization of `chiTraj2`. -/
theorem chiTraj2_eq_chiTrajTheta2 (Ad kδ0 Δξ0 Δk0 kδ : ℝ) :
    chiTraj2 Ad kδ0 Δξ0 Δk0 kδ = chiTrajTheta2 Ad kδ0 Δξ0 Δk0 (logShift kδ0 kδ) := by
  rw [chiTraj2_def, chiTrajTheta2_def, oscillationPhase_def]

/-- Rescaled linearized position trajectory `scaledChi1` equals `chiTraj1`. -/
theorem chiTraj1_eq_scaledChi1 {Ad kδ0 kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hk : 0 < kδ)
    (Δξ0 Δk0 : ℝ) :
    scaledChi1 Ad kδ0 kδ (linDeltaXi Ad kδ0 Δξ0 Δk0 kδ) = chiTraj1 Ad kδ0 Δξ0 Δk0 kδ := by
  rw [scaledChi1_def, linDeltaXi_def, chiTraj1_def]
  calc _ = (Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ)) *
        (Ad * (Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) / Ad) *
          Real.cos (oscillationPhase Ad kδ0 Δξ0 Δk0 kδ)) := by ring
    _ = _ := by rw [sqrt_div_mul_self hk hk0, one_mul, mul_div_cancel₀ _ hAd]

/-- Rescaled linearized wavenumber trajectory `scaledChi2` equals `chiTraj2`. -/
theorem chiTraj2_eq_scaledChi2 {kδ0 kδ : ℝ} (hk0 : 0 < kδ0) (hk : 0 < kδ) (Ad Δξ0 Δk0 : ℝ) :
    scaledChi2 kδ0 kδ (linDeltaK Ad kδ0 Δξ0 Δk0 kδ) = chiTraj2 Ad kδ0 Δξ0 Δk0 kδ := by
  rw [scaledChi2_def, linDeltaK_def, chiTraj2_def]
  calc _ = (Real.sqrt (kδ0 / kδ) * Real.sqrt (kδ / kδ0)) *
        (-(kδ0 / kδ0) * Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) *
          Real.sin (oscillationPhase Ad kδ0 Δξ0 Δk0 kδ + phaseOffset)) := by ring
    _ = _ := by rw [sqrt_div_mul_self hk0 hk, div_self hk0.ne', one_mul]; ring

@[simp]
theorem chiTrajTheta1_zero (Ad kδ0 Δξ0 Δk0 : ℝ) :
    chiTrajTheta1 Ad kδ0 Δξ0 Δk0 0 = Ad * Δξ0 := by
  rw [chiTrajTheta1_def]
  simp only [mul_zero, zero_sub, Real.cos_neg]
  exact sqrt_amplitudeSq_mul_cos_initialPhase Ad kδ0 Δξ0 Δk0

@[simp]
theorem chiTrajTheta2_zero (Ad kδ0 Δξ0 Δk0 : ℝ) :
    chiTrajTheta2 Ad kδ0 Δξ0 Δk0 0 = Δk0 / kδ0 := by
  rw [chiTrajTheta2_def, show (Real.sqrt 7 / 2) * (0 : ℝ) -
      initialPhase Ad kδ0 Δξ0 Δk0 + phaseOffset =
      -(initialPhase Ad kδ0 Δξ0 Δk0 - phaseOffset) by ring,
    Real.sin_neg, Real.sin_sub, cos_phaseOffset, sin_phaseOffset]
  set R := Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0)
  set φ := initialPhase Ad kδ0 Δξ0 Δk0
  rw [show -R * -(Real.sin φ * (Real.sqrt 7 / 4) - Real.cos φ * (3 / 4)) =
      (R * Real.sin φ) * (Real.sqrt 7 / 4) - (R * Real.cos φ) * (3 / 4) by ring,
    sqrt_amplitudeSq_mul_cos_initialPhase, sqrt_amplitudeSq_mul_sin_initialPhase]
  field_simp [sqrt7_ne]; ring

@[simp]
theorem chiTraj1_self {kδ0 : ℝ} (hk0 : kδ0 ≠ 0) (Ad Δξ0 Δk0 : ℝ) :
    chiTraj1 Ad kδ0 Δξ0 Δk0 kδ0 = Ad * Δξ0 := by
  rw [chiTraj1_eq_chiTrajTheta1, logShift_self hk0, chiTrajTheta1_zero]

@[simp]
theorem chiTraj2_self {kδ0 : ℝ} (hk0 : kδ0 ≠ 0) (Ad Δξ0 Δk0 : ℝ) :
    chiTraj2 Ad kδ0 Δξ0 Δk0 kδ0 = Δk0 / kδ0 := by
  rw [chiTraj2_eq_chiTrajTheta2, logShift_self hk0, chiTrajTheta2_zero]

/-- Exact derivatives of `(chiTrajTheta1, chiTrajTheta2)` verifying . -/
theorem chiTrajTheta_hasDerivAt (Ad kδ0 Δξ0 Δk0 θ : ℝ) :
    HasDerivAt (chiTrajTheta1 Ad kδ0 Δξ0 Δk0)
      ((3 / 2 : ℝ) * chiTrajTheta1 Ad kδ0 Δξ0 Δk0 θ +
        2 * chiTrajTheta2 Ad kδ0 Δξ0 Δk0 θ) θ ∧
    HasDerivAt (chiTrajTheta2 Ad kδ0 Δξ0 Δk0)
      (-2 * chiTrajTheta1 Ad kδ0 Δξ0 Δk0 θ -
        (3 / 2 : ℝ) * chiTrajTheta2 Ad kδ0 Δξ0 Δk0 θ) θ := by
  set R := Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0)
  set Θ : ℝ → ℝ := fun t ↦ (Real.sqrt 7 / 2) * t - initialPhase Ad kδ0 Δξ0 Δk0
  have hΘ : HasDerivAt Θ (Real.sqrt 7 / 2) θ := by
    simpa [Θ] using ((hasDerivAt_id θ).const_mul (Real.sqrt 7 / 2)).sub_const
      (initialPhase Ad kδ0 Δξ0 Δk0)
  have hcos : HasDerivAt (chiTrajTheta1 Ad kδ0 Δξ0 Δk0)
      (R * (-Real.sin (Θ θ) * (Real.sqrt 7 / 2))) θ :=
    ((Real.hasDerivAt_cos (Θ θ)).comp θ hΘ).const_mul R
  have hsin : HasDerivAt (chiTrajTheta2 Ad kδ0 Δξ0 Δk0)
      (-R * (Real.cos (Θ θ + phaseOffset) * (Real.sqrt 7 / 2))) θ :=
    ((Real.hasDerivAt_sin (Θ θ + phaseOffset)).comp θ (hΘ.add_const phaseOffset)).const_mul (-R)
  refine ⟨hcos.congr_deriv ?_, hsin.congr_deriv ?_⟩
  · rw [chiTrajTheta1_def, chiTrajTheta2_def]
    change _ = (3 / 2 : ℝ) * (R * Real.cos (Θ θ)) + 2 * (-R * Real.sin (Θ θ + phaseOffset))
    rw [Real.sin_add, sin_phaseOffset, cos_phaseOffset]; ring
  · rw [chiTrajTheta1_def, chiTrajTheta2_def]
    change _ = -2 * (R * Real.cos (Θ θ)) - (3 / 2 : ℝ) * (-R * Real.sin (Θ θ + phaseOffset))
    rw [Real.sin_add, Real.cos_add, sin_phaseOffset, cos_phaseOffset]
    ring_nf; rw [sqrt7_sq]; ring

/-- Closed-form `θ`-trajectories `(chiTrajTheta1, chiTrajTheta2)` solve `IsScaledWakeRayTheta`. -/
theorem chiTrajTheta_isScaledWakeRayTheta (Ad kδ0 Δξ0 Δk0 : ℝ) :
    IsScaledWakeRayTheta (chiTrajTheta1 Ad kδ0 Δξ0 Δk0) (chiTrajTheta2 Ad kδ0 Δξ0 Δk0) :=
  fun θ ↦ chiTrajTheta_hasDerivAt Ad kδ0 Δξ0 Δk0 θ

/-- Closed-form `k_δ`-trajectories composed with `k_{δ0} exp(θ)` solve `IsScaledWakeRayTheta`. -/
theorem chiTraj_isScaledWakeRayTheta {kδ0 : ℝ} (hk0 : 0 < kδ0) (Ad Δξ0 Δk0 : ℝ) :
    IsScaledWakeRayTheta
      (fun θ ↦ chiTraj1 Ad kδ0 Δξ0 Δk0 (kδ0 * Real.exp θ))
      (fun θ ↦ chiTraj2 Ad kδ0 Δξ0 Δk0 (kδ0 * Real.exp θ)) := by
  have h1 : (fun θ ↦ chiTraj1 Ad kδ0 Δξ0 Δk0 (kδ0 * Real.exp θ)) =
      chiTrajTheta1 Ad kδ0 Δξ0 Δk0 := by
    ext θ; rw [chiTraj1_eq_chiTrajTheta1, logShift_def, mul_div_cancel_left₀ _ hk0.ne',
      Real.log_exp]
  have h2 : (fun θ ↦ chiTraj2 Ad kδ0 Δξ0 Δk0 (kδ0 * Real.exp θ)) =
      chiTrajTheta2 Ad kδ0 Δξ0 Δk0 := by
    ext θ; rw [chiTraj2_eq_chiTrajTheta2, logShift_def, mul_div_cancel_left₀ _ hk0.ne',
      Real.log_exp]
  rw [h1, h2]
  exact chiTrajTheta_isScaledWakeRayTheta Ad kδ0 Δξ0 Δk0

/-- Rescaled linearized trajectories `(linDeltaXi, linDeltaK)` satisfy `IsScaledWakeRayTheta`. -/
theorem linDelta_isScaledWakeRayTheta {Ad kδ0 : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (Δξ0 Δk0 : ℝ) :
    IsScaledWakeRayTheta
      (fun θ ↦ scaledChi1 Ad kδ0 (kδ0 * Real.exp θ)
        (linDeltaXi Ad kδ0 Δξ0 Δk0 (kδ0 * Real.exp θ)))
      (fun θ ↦ scaledChi2 kδ0 (kδ0 * Real.exp θ)
        (linDeltaK Ad kδ0 Δξ0 Δk0 (kδ0 * Real.exp θ))) := by
  simp_rw [fun θ ↦ chiTraj1_eq_scaledChi1 hAd hk0 (mul_pos hk0 (Real.exp_pos θ)) Δξ0 Δk0,
    fun θ ↦ chiTraj2_eq_scaledChi2 hk0 (mul_pos hk0 (Real.exp_pos θ)) Ad Δξ0 Δk0]
  exact chiTraj_isScaledWakeRayTheta hk0 Ad Δξ0 Δk0

/-- Half-period anti-symmetry of `chiTrajTheta1` under shifting `√7 θ` by `2π`. -/
theorem chiTrajTheta1_add_halfPeriod (Ad kδ0 Δξ0 Δk0 θ : ℝ) :
    chiTrajTheta1 Ad kδ0 Δξ0 Δk0 (θ + 2 * Real.pi / Real.sqrt 7) =
      -chiTrajTheta1 Ad kδ0 Δξ0 Δk0 θ := by
  rw [chiTrajTheta1_def, chiTrajTheta1_def, show (Real.sqrt 7 / 2) *
      (θ + 2 * Real.pi / Real.sqrt 7) - initialPhase Ad kδ0 Δξ0 Δk0 =
      ((Real.sqrt 7 / 2) * θ - initialPhase Ad kδ0 Δξ0 Δk0) + Real.pi by
    field_simp [sqrt7_ne]; ring, Real.cos_add_pi]
  ring

/-- Half-period anti-symmetry of `chiTrajTheta2` under shifting `√7 θ` by `2π`. -/
theorem chiTrajTheta2_add_halfPeriod (Ad kδ0 Δξ0 Δk0 θ : ℝ) :
    chiTrajTheta2 Ad kδ0 Δξ0 Δk0 (θ + 2 * Real.pi / Real.sqrt 7) =
      -chiTrajTheta2 Ad kδ0 Δξ0 Δk0 θ := by
  rw [chiTrajTheta2_def, chiTrajTheta2_def, show (Real.sqrt 7 / 2) *
      (θ + 2 * Real.pi / Real.sqrt 7) - initialPhase Ad kδ0 Δξ0 Δk0 + phaseOffset =
      ((Real.sqrt 7 / 2) * θ - initialPhase Ad kδ0 Δξ0 Δk0 + phaseOffset) + Real.pi by
    field_simp [sqrt7_ne]; ring, Real.sin_add_pi]
  ring

/-- Full `4π`-periodicity of `(chiTrajTheta1, chiTrajTheta2)` in `√7 θ`. -/
theorem chiTrajTheta_periodic (Ad kδ0 Δξ0 Δk0 θ : ℝ) :
    chiTrajTheta1 Ad kδ0 Δξ0 Δk0 (θ + 4 * Real.pi / Real.sqrt 7) =
      chiTrajTheta1 Ad kδ0 Δξ0 Δk0 θ ∧
    chiTrajTheta2 Ad kδ0 Δξ0 Δk0 (θ + 4 * Real.pi / Real.sqrt 7) =
      chiTrajTheta2 Ad kδ0 Δξ0 Δk0 θ := by
  rw [show θ + 4 * Real.pi / Real.sqrt 7 =
      (θ + 2 * Real.pi / Real.sqrt 7) + 2 * Real.pi / Real.sqrt 7 by ring,
    chiTrajTheta1_add_halfPeriod, chiTrajTheta1_add_halfPeriod,
    chiTrajTheta2_add_halfPeriod, chiTrajTheta2_add_halfPeriod]
  exact ⟨neg_neg _, neg_neg _⟩

/-- Quadratic moments `χ_1^2`, `χ_2^2`, and `χ_1 χ_2` are `2π`-periodic in `√7 θ`. -/
theorem chiTrajTheta_quadratic_periodic (Ad kδ0 Δξ0 Δk0 θ : ℝ) :
    chiTrajTheta1 Ad kδ0 Δξ0 Δk0 (θ + 2 * Real.pi / Real.sqrt 7) ^ 2 =
      chiTrajTheta1 Ad kδ0 Δξ0 Δk0 θ ^ 2 ∧
    chiTrajTheta2 Ad kδ0 Δξ0 Δk0 (θ + 2 * Real.pi / Real.sqrt 7) ^ 2 =
      chiTrajTheta2 Ad kδ0 Δξ0 Δk0 θ ^ 2 ∧
    chiTrajTheta1 Ad kδ0 Δξ0 Δk0 (θ + 2 * Real.pi / Real.sqrt 7) *
        chiTrajTheta2 Ad kδ0 Δξ0 Δk0 (θ + 2 * Real.pi / Real.sqrt 7) =
      chiTrajTheta1 Ad kδ0 Δξ0 Δk0 θ * chiTrajTheta2 Ad kδ0 Δξ0 Δk0 θ := by
  rw [chiTrajTheta1_add_halfPeriod, chiTrajTheta2_add_halfPeriod]
  exact ⟨by ring, by ring, by ring⟩

/-- Quadratic moments in `k_δ` are invariant under multiplying `k_δ` by `exp(2π / √7)`. -/
theorem chiTraj_quadratic_periodic {kδ0 kδ : ℝ} (hk0 : 0 < kδ0) (hk : 0 < kδ)
    (Ad Δξ0 Δk0 : ℝ) :
    let factor := Real.exp (2 * Real.pi / Real.sqrt 7)
    chiTraj1 Ad kδ0 Δξ0 Δk0 (kδ * factor) ^ 2 = chiTraj1 Ad kδ0 Δξ0 Δk0 kδ ^ 2 ∧
    chiTraj2 Ad kδ0 Δξ0 Δk0 (kδ * factor) ^ 2 = chiTraj2 Ad kδ0 Δξ0 Δk0 kδ ^ 2 ∧
    chiTraj1 Ad kδ0 Δξ0 Δk0 (kδ * factor) * chiTraj2 Ad kδ0 Δξ0 Δk0 (kδ * factor) =
      chiTraj1 Ad kδ0 Δξ0 Δk0 kδ * chiTraj2 Ad kδ0 Δξ0 Δk0 kδ := by
  intro factor
  have hlog : logShift kδ0 (kδ * factor) = logShift kδ0 kδ + 2 * Real.pi / Real.sqrt 7 := by
    rw [logShift_def, logShift_def, mul_div_right_comm,
      Real.log_mul (div_pos hk hk0).ne' (Real.exp_pos _).ne', Real.log_exp]
  simp only [chiTraj1_eq_chiTrajTheta1, chiTraj2_eq_chiTrajTheta2, hlog]
  exact chiTrajTheta_quadratic_periodic Ad kδ0 Δξ0 Δk0 (logShift kδ0 kδ)

/-- Constant-amplitude bounds `|χ_1| ≤ R` and `|χ_2| ≤ R` for scaled trajectories. -/
theorem abs_chiTraj_le (Ad kδ0 Δξ0 Δk0 kδ : ℝ) :
    |chiTraj1 Ad kδ0 Δξ0 Δk0 kδ| ≤ Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) ∧
    |chiTraj2 Ad kδ0 Δξ0 Δk0 kδ| ≤ Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) := by
  refine ⟨?_, ?_⟩
  · rw [chiTraj1_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
  · rw [chiTraj2_def, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

/-! ### Courant–Snyder Invariant, Emittance, and Ellipse Geometry -/

/-- Courant–Snyder (Twiss) quadratic form `(4/√7) χ_1^2 + (6/√7) χ_1 χ_2 + (4/√7) χ_2^2`. -/
noncomputable def courantSnyderForm (χ1 χ2 : ℝ) : ℝ :=
  (4 / Real.sqrt 7) * χ1 ^ 2 + (6 / Real.sqrt 7) * χ1 * χ2 + (4 / Real.sqrt 7) * χ2 ^ 2

/-- Photon phase-space emittance `ε_γ = (√7 / 4) R^2`. -/
noncomputable def photonEmittance (Ad kδ0 Δξ0 Δk0 : ℝ) : ℝ :=
  (Real.sqrt 7 / 4) * amplitudeSq Ad kδ0 Δξ0 Δk0

/-- Ellipse semi-major axis `a = 7^{1/4} √ε_γ`. -/
noncomputable def ellipseSemiMajor (εγ : ℝ) : ℝ :=
  (7 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt εγ

/-- Ellipse semi-minor axis `b = 7^{-1/4} √ε_γ`. -/
noncomputable def ellipseSemiMinor (εγ : ℝ) : ℝ :=
  (7 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt εγ

/-- Eccentricity `e = √(6 / 7)` of the scaled phase-space ellipse. -/
noncomputable def ellipseEccentricity : ℝ :=
  Real.sqrt (6 / 7)

theorem courantSnyderForm_def (χ1 χ2 : ℝ) :
    courantSnyderForm χ1 χ2 =
      (4 / Real.sqrt 7) * χ1 ^ 2 + (6 / Real.sqrt 7) * χ1 * χ2 +
        (4 / Real.sqrt 7) * χ2 ^ 2 := by rfl

theorem photonEmittance_def (Ad kδ0 Δξ0 Δk0 : ℝ) :
    photonEmittance Ad kδ0 Δξ0 Δk0 = (Real.sqrt 7 / 4) * amplitudeSq Ad kδ0 Δξ0 Δk0 := by rfl

theorem ellipseSemiMajor_def (εγ : ℝ) :
    ellipseSemiMajor εγ = (7 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt εγ := by rfl

theorem ellipseSemiMinor_def (εγ : ℝ) :
    ellipseSemiMinor εγ = (7 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt εγ := by rfl

theorem ellipseEccentricity_def : ellipseEccentricity = Real.sqrt (6 / 7) := by rfl

/-- Twiss determinant identity `(4/√7)(4/√7) - (3/√7)^2 = 1`. -/
theorem twiss_det_identity :
    (4 / Real.sqrt 7) * (4 / Real.sqrt 7) - (3 / Real.sqrt 7) ^ 2 = 1 := by
  field_simp [sqrt7_ne]; rw [sqrt7_sq]; ring

/-- Nonnegativity of photon phase-space emittance `ε_γ ≥ 0`. -/
theorem photonEmittance_nonneg (Ad kδ0 Δξ0 Δk0 : ℝ) :
    0 ≤ photonEmittance Ad kδ0 Δξ0 Δk0 :=
  mul_nonneg (by positivity) (amplitudeSq_nonneg Ad kδ0 Δξ0 Δk0)

/-- Photon emittance vanishes iff `(Δξ_0, Δk_0) = (0, 0)` (assuming `A_d ≠ 0`, `k_{δ0} ≠ 0`). -/
theorem photonEmittance_eq_zero_iff {Ad kδ0 Δξ0 Δk0 : ℝ} (hAd : Ad ≠ 0) (hk0 : kδ0 ≠ 0) :
    photonEmittance Ad kδ0 Δξ0 Δk0 = 0 ↔ Δξ0 = 0 ∧ Δk0 = 0 := by
  rw [photonEmittance_def, mul_eq_zero]
  simp [show Real.sqrt 7 / 4 ≠ 0 by positivity, amplitudeSq_eq_zero_iff hAd hk0]

/-- Principal-axis identity in rotated coordinates `u = (χ_1 - χ_2)/√2` and
`v = (χ_1 + χ_2)/√2` (skewed by `-π / 4`). -/
theorem courantSnyderForm_principal_axes (χ1 χ2 : ℝ) :
    let u := (χ1 - χ2) / Real.sqrt 2
    let v := (χ1 + χ2) / Real.sqrt 2
    courantSnyderForm χ1 χ2 = (1 / Real.sqrt 7) * u ^ 2 + Real.sqrt 7 * v ^ 2 := by
  intro u v
  rw [courantSnyderForm_def]
  dsimp only [u, v]
  field_simp [sqrt2_ne, sqrt7_ne]
  rw [sqrt2_sq, sqrt7_sq]; ring

/-- Orthogonal rotation by skew angle `-π / 4` diagonalizes `courantSnyderForm`. -/
theorem courantSnyderForm_diag (u v : ℝ) :
    let χ1 := Real.cos (-Real.pi / 4) * u - Real.sin (-Real.pi / 4) * v
    let χ2 := Real.sin (-Real.pi / 4) * u + Real.cos (-Real.pi / 4) * v
    courantSnyderForm χ1 χ2 = (1 / Real.sqrt 7) * u ^ 2 + Real.sqrt 7 * v ^ 2 := by
  intro χ1 χ2
  have hcos : Real.cos (-Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [neg_div, Real.cos_neg, Real.cos_pi_div_four]
  have hsin : Real.sin (-Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_four]
  have hu : (χ1 - χ2) / Real.sqrt 2 = u := by
    dsimp only [χ1, χ2]; rw [hcos, hsin]; field_simp [sqrt2_ne]; ring
  have hv : (χ1 + χ2) / Real.sqrt 2 = v := by
    dsimp only [χ1, χ2]; rw [hcos, hsin]; field_simp [sqrt2_ne]; ring
  rw [courantSnyderForm_principal_axes χ1 χ2, hu, hv]

/-- Nonnegativity of the Courant–Snyder quadratic form. -/
theorem courantSnyderForm_nonneg (χ1 χ2 : ℝ) : 0 ≤ courantSnyderForm χ1 χ2 := by
  rw [courantSnyderForm_principal_axes]; positivity

/-- Positive definiteness: `courantSnyderForm χ1 χ2 = 0` iff `(χ_1, χ_2) = (0, 0)`. -/
theorem courantSnyderForm_eq_zero_iff (χ1 χ2 : ℝ) :
    courantSnyderForm χ1 χ2 = 0 ↔ χ1 = 0 ∧ χ2 = 0 := by
  rw [courantSnyderForm_principal_axes]
  have h7 : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro h
    have h1_nonneg : 0 ≤ (1 / Real.sqrt 7) * ((χ1 - χ2) / Real.sqrt 2) ^ 2 := by positivity
    have h2_nonneg : 0 ≤ Real.sqrt 7 * ((χ1 + χ2) / Real.sqrt 2) ^ 2 := by positivity
    have h1 : (1 / Real.sqrt 7) * ((χ1 - χ2) / Real.sqrt 2) ^ 2 = 0 := by linarith
    have h2 : Real.sqrt 7 * ((χ1 + χ2) / Real.sqrt 2) ^ 2 = 0 := by linarith
    have hu0 : χ1 - χ2 = 0 :=
      (div_eq_zero_iff.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left
        (by positivity)))).resolve_right sqrt2_ne
    have hv0 : χ1 + χ2 = 0 :=
      (div_eq_zero_iff.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left
        h7.ne'))).resolve_right sqrt2_ne
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- Initial value of `courantSnyderForm` at `(A_d Δξ_0, Δk_0 / k_{δ0})` equals `ε_γ`. -/
theorem courantSnyderForm_initial (Ad kδ0 Δξ0 Δk0 : ℝ) :
    courantSnyderForm (Ad * Δξ0) (Δk0 / kδ0) = photonEmittance Ad kδ0 Δξ0 Δk0 := by
  rw [courantSnyderForm_def, photonEmittance_def, amplitudeSq_def]
  field_simp [sqrt7_ne]; rw [sqrt7_sq]; ring

/-- Constancy of the Courant–Snyder form along any `IsScaledWakeRayTheta`. -/
theorem courantSnyderForm_const_along_ray {χ1 χ2 : ℝ → ℝ} (hray : IsScaledWakeRayTheta χ1 χ2) :
    (∀ θ, HasDerivAt (fun t ↦ courantSnyderForm (χ1 t) (χ2 t)) 0 θ) ∧
    (∀ θ, courantSnyderForm (χ1 θ) (χ2 θ) = courantSnyderForm (χ1 0) (χ2 0)) := by
  have hderiv : ∀ θ, HasDerivAt (fun t ↦ courantSnyderForm (χ1 t) (χ2 t)) 0 θ := by
    intro θ
    obtain ⟨h1, h2⟩ := hray θ
    have hfun : (fun t ↦ courantSnyderForm (χ1 t) (χ2 t)) = fun t ↦
        (4 / Real.sqrt 7) * (χ1 t * χ1 t) + (6 / Real.sqrt 7) * (χ1 t * χ2 t) +
          (4 / Real.sqrt 7) * (χ2 t * χ2 t) := by
      ext t; rw [courantSnyderForm_def]; ring
    rw [hfun]
    exact ((((h1.mul h1).const_mul (4 / Real.sqrt 7)).add
      ((h1.mul h2).const_mul (6 / Real.sqrt 7))).add
      ((h2.mul h2).const_mul (4 / Real.sqrt 7))).congr_deriv (by ring)
  refine ⟨hderiv, fun θ ↦ IsOpen.is_const_of_deriv_eq_zero isOpen_univ isPreconnected_univ
    (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ (hderiv t).deriv) (Set.mem_univ θ) (Set.mem_univ 0)⟩

/-- Courant–Snyder ellipse invariant  along closed-form `θ`-trajectories. -/
theorem courantSnyderForm_chiTrajTheta (Ad kδ0 Δξ0 Δk0 θ : ℝ) :
    courantSnyderForm (chiTrajTheta1 Ad kδ0 Δξ0 Δk0 θ) (chiTrajTheta2 Ad kδ0 Δξ0 Δk0 θ) =
      photonEmittance Ad kδ0 Δξ0 Δk0 := by
  rw [(courantSnyderForm_const_along_ray (chiTrajTheta_isScaledWakeRayTheta Ad kδ0 Δξ0 Δk0)).2 θ,
    chiTrajTheta1_zero, chiTrajTheta2_zero, courantSnyderForm_initial]

/-- Courant–Snyder ellipse invariant  along closed-form `k_δ`-trajectories. -/
theorem courantSnyderForm_chiTraj (Ad kδ0 Δξ0 Δk0 kδ : ℝ) :
    courantSnyderForm (chiTraj1 Ad kδ0 Δξ0 Δk0 kδ) (chiTraj2 Ad kδ0 Δξ0 Δk0 kδ) =
      photonEmittance Ad kδ0 Δξ0 Δk0 := by
  rw [chiTraj1_eq_chiTrajTheta1, chiTraj2_eq_chiTrajTheta2]
  exact courantSnyderForm_chiTrajTheta Ad kδ0 Δξ0 Δk0 (logShift kδ0 kδ)

/-- Squared ellipse semi-major axis `a^2 = √7 ε_γ` for `0 ≤ ε_γ`. -/
theorem ellipseSemiMajor_sq {εγ : ℝ} (hε : 0 ≤ εγ) :
    ellipseSemiMajor εγ ^ 2 = Real.sqrt 7 * εγ := by
  rw [ellipseSemiMajor_def, mul_pow, rpow7_quarter_sq, Real.sq_sqrt hε]

/-- Squared ellipse semi-minor axis `b^2 = ε_γ / √7` for `0 ≤ ε_γ`. -/
theorem ellipseSemiMinor_sq {εγ : ℝ} (hε : 0 ≤ εγ) :
    ellipseSemiMinor εγ ^ 2 = εγ / Real.sqrt 7 := by
  rw [ellipseSemiMinor_def, mul_pow, rpow7_neg_quarter_sq, Real.sq_sqrt hε]; ring

/-- Canonical ellipse equation `u^2 / a^2 + v^2 / b^2 = 1` in principal axes skewed by `-π/4`. -/
theorem courantSnyderForm_eq_canonical_ellipse {εγ : ℝ} (hε : 0 < εγ) (u v : ℝ) :
    let χ1 := Real.cos (-Real.pi / 4) * u - Real.sin (-Real.pi / 4) * v
    let χ2 := Real.sin (-Real.pi / 4) * u + Real.cos (-Real.pi / 4) * v
    courantSnyderForm χ1 χ2 = εγ ↔
      u ^ 2 / ellipseSemiMajor εγ ^ 2 + v ^ 2 / ellipseSemiMinor εγ ^ 2 = 1 := by
  intro χ1 χ2
  rw [courantSnyderForm_diag u v, ellipseSemiMajor_sq hε.le, ellipseSemiMinor_sq hε.le]
  have hlhs : u ^ 2 / (Real.sqrt 7 * εγ) + v ^ 2 / (εγ / Real.sqrt 7) =
      ((1 / Real.sqrt 7) * u ^ 2 + Real.sqrt 7 * v ^ 2) / εγ := by
    field_simp [hε.ne', sqrt7_ne]
  rw [hlhs, div_eq_one_iff_eq hε.ne']

/-- Area of the scaled phase-space ellipse equals `π a b = π ε_γ`. -/
theorem ellipse_area {εγ : ℝ} (hε : 0 ≤ εγ) :
    Real.pi * ellipseSemiMajor εγ * ellipseSemiMinor εγ = Real.pi * εγ := by
  rw [ellipseSemiMajor_def, ellipseSemiMinor_def]
  have hrpow : (7 : ℝ) ^ (1 / 4 : ℝ) * (7 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  calc _ = Real.pi * ((7 : ℝ) ^ (1 / 4 : ℝ) * (7 : ℝ) ^ (-(1 / 4 : ℝ))) *
        (Real.sqrt εγ * Real.sqrt εγ) := by ring
    _ = Real.pi * εγ := by rw [hrpow, mul_one, Real.mul_self_sqrt hε]

/-- Eccentricity `√(1 - b^2/a^2) = √(2 sin|ψ| / (1 + sin|ψ|)) = √(6 / 7)`. -/
theorem ellipse_eccentricity_formula {εγ : ℝ} (hε : 0 < εγ) :
    Real.sqrt (1 - ellipseSemiMinor εγ ^ 2 / ellipseSemiMajor εγ ^ 2) = ellipseEccentricity ∧
    Real.sqrt (2 * Real.sin |phaseOffset| / (1 + Real.sin |phaseOffset|)) =
      ellipseEccentricity := by
  have hψpos : 0 < phaseOffset := by rw [phaseOffset_def, Real.arctan_pos]; positivity
  refine ⟨?_, by rw [abs_of_pos hψpos, sin_phaseOffset, ellipseEccentricity_def]; norm_num⟩
  rw [ellipseSemiMinor_sq hε.le, ellipseSemiMajor_sq hε.le, ellipseEccentricity_def]
  congr 1; field_simp [hε.ne', sqrt7_ne]; rw [sqrt7_sq]; ring

/-- Sharp radial bounds `ε_γ / √7 ≤ χ_1^2 + χ_2^2 ≤ √7 ε_γ` on the Courant–Snyder ellipse,
attained at co-vertices (`χ_2 = χ_1`) and major vertices (`χ_2 = -χ_1`). -/
theorem ellipse_radius_bounds {χ1 χ2 εγ : ℝ} (hcs : courantSnyderForm χ1 χ2 = εγ) :
    (εγ / Real.sqrt 7 ≤ χ1 ^ 2 + χ2 ^ 2) ∧
    (χ1 ^ 2 + χ2 ^ 2 ≤ Real.sqrt 7 * εγ) ∧
    (χ1 ^ 2 + χ2 ^ 2 = εγ / Real.sqrt 7 ↔ χ2 = χ1) ∧
    (χ1 ^ 2 + χ2 ^ 2 = Real.sqrt 7 * εγ ↔ χ2 = -χ1) := by
  rw [← hcs, courantSnyderForm_principal_axes]
  set u := (χ1 - χ2) / Real.sqrt 2
  set v := (χ1 + χ2) / Real.sqrt 2
  have hsum : χ1 ^ 2 + χ2 ^ 2 = u ^ 2 + v ^ 2 := by
    dsimp only [u, v]; field_simp [sqrt2_ne]; rw [sqrt2_sq]; ring
  have hdiv : ((1 / Real.sqrt 7) * u ^ 2 + Real.sqrt 7 * v ^ 2) / Real.sqrt 7 =
      (1 / 7 : ℝ) * u ^ 2 + v ^ 2 := by
    field_simp [sqrt7_ne]; rw [sqrt7_sq]; ring
  have hmul : Real.sqrt 7 * ((1 / Real.sqrt 7) * u ^ 2 + Real.sqrt 7 * v ^ 2) =
      u ^ 2 + 7 * v ^ 2 := by
    field_simp [sqrt7_ne]; rw [sqrt7_sq]; ring
  rw [hsum, hdiv, hmul]
  refine ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg v], ?_, ?_⟩
  · constructor <;> intro h
    · have hu_sq : u ^ 2 = 0 := by linarith
      have hu0 : χ1 - χ2 = 0 :=
        (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hu_sq)).resolve_right sqrt2_ne
      linarith
    · subst h; simp [u]
  · constructor <;> intro h
    · have hv_sq : v ^ 2 = 0 := by linarith
      have hv0 : χ1 + χ2 = 0 :=
        (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hv_sq)).resolve_right sqrt2_ne
      linarith
    · subst h; simp [v]

/-! ### Polar Phase-Space Angular Velocity -/

/-- Polar phase-space angular velocity `dφ/dθ`. -/
noncomputable def scaledAngularVelocity (φ : ℝ) : ℝ :=
  -(Real.sqrt 7 / 2) * (1 + Real.sin phaseOffset * Real.sin (2 * φ)) / Real.cos phaseOffset

theorem scaledAngularVelocity_def (φ : ℝ) :
    scaledAngularVelocity φ =
      -(Real.sqrt 7 / 2) * (1 + Real.sin phaseOffset * Real.sin (2 * φ)) /
        Real.cos phaseOffset := by rfl

/-- Simplified exact form `dφ/dθ = -2 - (3 / 2) sin(2 φ)`. -/
theorem scaledAngularVelocity_eq (φ : ℝ) :
    scaledAngularVelocity φ = -2 - (3 / 2 : ℝ) * Real.sin (2 * φ) := by
  rw [scaledAngularVelocity_def, sin_phaseOffset, cos_phaseOffset]
  field_simp [sqrt7_ne]; ring

/-- Polar angular velocity `dφ/dθ` is strictly negative for all `φ`. -/
theorem scaledAngularVelocity_neg (φ : ℝ) : scaledAngularVelocity φ < 0 := by
  rw [scaledAngularVelocity_eq]; linarith [Real.neg_one_le_sin (2 * φ)]

/-- Sharp bounds `1/2 ≤ |dφ/dθ| ≤ 7/2`. -/
theorem abs_scaledAngularVelocity_bounds (φ : ℝ) :
    (1 / 2 : ℝ) ≤ |scaledAngularVelocity φ| ∧ |scaledAngularVelocity φ| ≤ 7 / 2 := by
  rw [abs_of_neg (scaledAngularVelocity_neg φ), scaledAngularVelocity_eq]
  exact ⟨by linarith [Real.neg_one_le_sin (2 * φ), Real.sin_le_one (2 * φ)],
    by linarith [Real.neg_one_le_sin (2 * φ), Real.sin_le_one (2 * φ)]⟩

@[simp]
theorem scaledAngularVelocity_neg_pi_div_four :
    scaledAngularVelocity (-Real.pi / 4) = -(1 / 2 : ℝ) := by
  rw [scaledAngularVelocity_eq, show 2 * (-Real.pi / 4) = -(Real.pi / 2) by ring,
    Real.sin_neg, Real.sin_pi_div_two]
  norm_num

@[simp]
theorem scaledAngularVelocity_pi_div_four :
    scaledAngularVelocity (Real.pi / 4) = -(7 / 2 : ℝ) := by
  rw [scaledAngularVelocity_eq, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    Real.sin_pi_div_two]
  norm_num

/-- Minimum angular speed `|dφ/dθ| = 1/2` holds iff `sin(2 φ) = -1`. -/
theorem abs_scaledAngularVelocity_eq_min_iff (φ : ℝ) :
    |scaledAngularVelocity φ| = 1 / 2 ↔ Real.sin (2 * φ) = -1 := by
  rw [abs_of_neg (scaledAngularVelocity_neg φ), scaledAngularVelocity_eq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Maximum angular speed `|dφ/dθ| = 7/2` holds iff `sin(2 φ) = 1`. -/
theorem abs_scaledAngularVelocity_eq_max_iff (φ : ℝ) :
    |scaledAngularVelocity φ| = 7 / 2 ↔ Real.sin (2 * φ) = 1 := by
  rw [abs_of_neg (scaledAngularVelocity_neg φ), scaledAngularVelocity_eq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Algebraic angular-velocity identity along `(χ_1, χ_2) = r (cos φ, sin φ)`. -/
theorem scaledWakeRay_angularRatio {χ1 χ2 r φ : ℝ} (hr : r ≠ 0)
    (h1 : χ1 = r * Real.cos φ) (h2 : χ2 = r * Real.sin φ) :
    (χ1 * (-2 * χ1 - (3 / 2 : ℝ) * χ2) - χ2 * ((3 / 2 : ℝ) * χ1 + 2 * χ2)) /
      (χ1 ^ 2 + χ2 ^ 2) = scaledAngularVelocity φ := by
  rw [h1, h2, scaledAngularVelocity_eq, Real.sin_two_mul]
  have hsc := Real.cos_sq_add_sin_sq φ
  calc _ = (r ^ 2 * (-2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) - 3 * Real.sin φ * Real.cos φ)) /
        (r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2)) := by ring
    _ = -2 - (3 / 2 : ℝ) * (2 * Real.sin φ * Real.cos φ) := by
      rw [hsc, mul_one]; field_simp [pow_ne_zero 2 hr]

/-- Polar-coordinate derivative `dφ/dθ = scaledAngularVelocity (φ θ)` for any differentiable
polar parameterization `(r, φ)` of an `IsScaledWakeRayTheta` solution. -/
theorem hasDerivAt_polarAngle_eq_scaledAngularVelocity {χ1 χ2 r φ : ℝ → ℝ} {θ dr dφ : ℝ}
    (hray : IsScaledWakeRayTheta χ1 χ2) (hr_ne : r θ ≠ 0)
    (hr : HasDerivAt r dr θ) (hφ : HasDerivAt φ dφ θ)
    (h1 : ∀ t, χ1 t = r t * Real.cos (φ t)) (h2 : ∀ t, χ2 t = r t * Real.sin (φ t)) :
    dφ = scaledAngularVelocity (φ θ) := by
  obtain ⟨hχ1, hχ2⟩ := hray θ
  have hd1 := (hr.mul ((Real.hasDerivAt_cos (φ θ)).comp θ hφ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall h1)
  have hd2 := (hr.mul ((Real.hasDerivAt_sin (φ θ)).comp θ hφ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall h2)
  have heq1 := hχ1.unique hd1
  have heq2 := hχ2.unique hd2
  simp only [Function.comp_apply] at heq1 heq2
  have hsc := Real.cos_sq_add_sin_sq (φ θ)
  have hnum : χ1 θ * (-2 * χ1 θ - (3 / 2 : ℝ) * χ2 θ) -
      χ2 θ * ((3 / 2 : ℝ) * χ1 θ + 2 * χ2 θ) = r θ ^ 2 * dφ := by
    rw [heq1, heq2, h1 θ, h2 θ]
    calc _ = r θ ^ 2 * (Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2) * dφ := by ring
      _ = r θ ^ 2 * dφ := by rw [hsc, mul_one]
  have hden : χ1 θ ^ 2 + χ2 θ ^ 2 = r θ ^ 2 := by
    rw [h1 θ, h2 θ]
    calc _ = r θ ^ 2 * (Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2) := by ring
      _ = r θ ^ 2 := by rw [hsc, mul_one]
  have hr := scaledWakeRay_angularRatio hr_ne (h1 θ) (h2 θ)
  rwa [hnum, hden, mul_div_cancel_left₀ _ (pow_ne_zero 2 hr_ne)] at hr

/-- Explicit angular-velocity derivative  for `φ = arctan(χ_2 / χ_1)`
on `{χ_1 ≠ 0}`. -/
theorem hasDerivAt_arctan_div_eq_scaledAngularVelocity {χ1 χ2 : ℝ → ℝ} {θ : ℝ}
    (hray : IsScaledWakeRayTheta χ1 χ2) (h1 : χ1 θ ≠ 0) :
    HasDerivAt (fun t ↦ Real.arctan (χ2 t / χ1 t))
      (scaledAngularVelocity (Real.arctan (χ2 θ / χ1 θ))) θ := by
  obtain ⟨hχ1, hχ2⟩ := hray θ
  have hd : HasDerivAt (fun t ↦ Real.arctan (χ2 t / χ1 t))
      (1 / (1 + (χ2 θ / χ1 θ) ^ 2) *
        (((-2 * χ1 θ - (3 / 2 : ℝ) * χ2 θ) * χ1 θ -
          χ2 θ * ((3 / 2 : ℝ) * χ1 θ + 2 * χ2 θ)) / χ1 θ ^ 2)) θ := by
    have hcomp := (Real.hasDerivAt_arctan (χ2 θ / χ1 θ)).comp θ (hχ2.div hχ1 h1)
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ rfl)
  refine hd.congr_deriv ?_
  have hden : χ1 θ ^ 2 + χ2 θ ^ 2 ≠ 0 := by positivity
  have hsin : Real.sin (2 * Real.arctan (χ2 θ / χ1 θ)) =
      2 * χ1 θ * χ2 θ / (χ1 θ ^ 2 + χ2 θ ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    calc _ = 2 * (χ2 θ / χ1 θ) / Real.sqrt (1 + (χ2 θ / χ1 θ) ^ 2) ^ 2 := by ring
      _ = 2 * (χ2 θ / χ1 θ) / (1 + (χ2 θ / χ1 θ) ^ 2) := by
        rw [Real.sq_sqrt (by positivity)]
      _ = _ := by field_simp [h1, hden]
  rw [scaledAngularVelocity_eq, hsin]; field_simp [h1, hden]; ring

/-- Complementary polar chart `φ = π/2 - arctan(χ_1 / χ_2)` on `{χ_2 ≠ 0}`. -/
theorem hasDerivAt_arctan_cochart_eq_scaledAngularVelocity {χ1 χ2 : ℝ → ℝ} {θ : ℝ}
    (hray : IsScaledWakeRayTheta χ1 χ2) (h2 : χ2 θ ≠ 0) :
    let φ : ℝ → ℝ := fun t ↦ Real.pi / 2 - Real.arctan (χ1 t / χ2 t)
    χ2 θ * Real.cos (φ θ) = χ1 θ * Real.sin (φ θ) ∧
    HasDerivAt φ (scaledAngularVelocity (φ θ)) θ := by
  intro φ
  obtain ⟨hχ1, hχ2⟩ := hray θ
  have hden : χ1 θ ^ 2 + χ2 θ ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · dsimp only [φ]
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan]
    field_simp [h2]
  · have hd : HasDerivAt φ
        (0 - 1 / (1 + (χ1 θ / χ2 θ) ^ 2) *
          (((3 / 2 : ℝ) * χ1 θ + 2 * χ2 θ) * χ2 θ -
            χ1 θ * (-2 * χ1 θ - (3 / 2 : ℝ) * χ2 θ)) / χ2 θ ^ 2) θ := by
      have hcomp := (hasDerivAt_const θ (Real.pi / 2)).sub
        ((Real.hasDerivAt_arctan (χ1 θ / χ2 θ)).comp θ (hχ1.div hχ2 h2))
      exact (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ rfl)).congr_deriv
        (by ring)
    refine hd.congr_deriv ?_
    have hsin : Real.sin (2 * φ θ) = 2 * χ1 θ * χ2 θ / (χ1 θ ^ 2 + χ2 θ ^ 2) := by
      dsimp only [φ]
      rw [show 2 * (Real.pi / 2 - Real.arctan (χ1 θ / χ2 θ)) =
          Real.pi - 2 * Real.arctan (χ1 θ / χ2 θ) by ring, Real.sin_pi_sub,
        Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      calc _ = 2 * (χ1 θ / χ2 θ) / Real.sqrt (1 + (χ1 θ / χ2 θ) ^ 2) ^ 2 := by ring
        _ = 2 * (χ1 θ / χ2 θ) / (1 + (χ1 θ / χ2 θ) ^ 2) := by
          rw [Real.sq_sqrt (by positivity)]
        _ = _ := by field_simp [h2, hden]; ring
    rw [scaledAngularVelocity_eq, hsin]; field_simp [h2, hden]; ring

/-! ### Matched Self-Similar Moments, Pulse Parameters, and Stationary Density -/

/-- Self-similar scaled variance `⟨χ_1^2⟩ = ⟨χ_2^2⟩ = 2 A_d / (√7 k_{δ0})`. -/
noncomputable def selfSimilarVarChi (Ad kδ0 : ℝ) : ℝ :=
  2 * Ad / (Real.sqrt 7 * kδ0)

/-- Self-similar scaled covariance `⟨χ_1 χ_2⟩ = -3 A_d / (2 √7 k_{δ0})`. -/
noncomputable def selfSimilarCovarChi (Ad kδ0 : ℝ) : ℝ :=
  -(3 * Ad) / (2 * Real.sqrt 7 * kδ0)

/-- Matched initial pulse duration `τ = 4 / (7^{1/4} √(A_d k_{δ0}))`. -/
noncomputable def selfSimilarTau (Ad kδ0 : ℝ) : ℝ :=
  4 / ((7 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Ad * kδ0))

/-- Matched initial chirp `b_0 = -(3/4) A_d k_{δ0}`. -/
noncomputable def selfSimilarChirp (Ad kδ0 : ℝ) : ℝ :=
  -(3 / 4 : ℝ) * Ad * kδ0

/-- Self-similar unscaled spatial variance `⟨Δξ^2⟩ = 2 / (√7 A_d k_δ)`. -/
noncomputable def selfSimilarVarXi (Ad kδ : ℝ) : ℝ :=
  2 / (Real.sqrt 7 * Ad * kδ)

/-- Self-similar unscaled wavenumber variance `⟨Δk^2⟩ = 2 A_d k_δ / √7`. -/
noncomputable def selfSimilarVarK (Ad kδ : ℝ) : ℝ :=
  2 * Ad * kδ / Real.sqrt 7

/-- Self-similar unscaled covariance `⟨Δξ Δk⟩ = -3 / (2 √7)`. -/
noncomputable def selfSimilarCovarXiK : ℝ :=
  -(3 : ℝ) / (2 * Real.sqrt 7)

/-- Stationary self-similar phase-space density in scaled `(χ_1, χ_2)` coordinates, equal to the
Jacobian-transformed pushforward `(k_{δ0} / A_d) N(Δξ, Δk)`. -/
noncomputable def selfSimilarDensity (E0 τ hbar Ad kδ0 χ1 χ2 : ℝ) : ℝ :=
  (Real.sqrt Real.pi * E0 ^ 2 * τ / (4 * hbar * Ad)) *
    Real.exp (-(4 * kδ0 / (Real.sqrt 7 * Ad)) * (χ1 ^ 2 + (3 / 2 : ℝ) * χ1 * χ2 + χ2 ^ 2))

/-- Physical-coordinate `(Δξ, Δk)` pullback of the self-similar phase-space density, carrying
prefactor denominator `4 ℏ k_{δ0}` matching . -/
noncomputable def selfSimilarDensityPullback (E0 τ hbar Ad kδ0 χ1 χ2 : ℝ) : ℝ :=
  (Real.sqrt Real.pi * E0 ^ 2 * τ / (4 * hbar * kδ0)) *
    Real.exp (-(4 * kδ0 / (Real.sqrt 7 * Ad)) * (χ1 ^ 2 + (3 / 2 : ℝ) * χ1 * χ2 + χ2 ^ 2))

/-- Initial chirped Gaussian phase-space density  at `k_δ = k_{δ0}`. -/
noncomputable def matchedInitialGaussianDensity (E0 τ b0 hbar kδ0 Δξ0 Δk0 : ℝ) : ℝ :=
  (Real.sqrt Real.pi * E0 ^ 2 * τ / (4 * hbar * kδ0)) *
    Real.exp (-(Δξ0 ^ 2 / (τ / 2) ^ 2) - (Δk0 - b0 * Δξ0) ^ 2 / (2 / τ) ^ 2)

theorem selfSimilarVarChi_def (Ad kδ0 : ℝ) :
    selfSimilarVarChi Ad kδ0 = 2 * Ad / (Real.sqrt 7 * kδ0) := by rfl

theorem selfSimilarCovarChi_def (Ad kδ0 : ℝ) :
    selfSimilarCovarChi Ad kδ0 = -(3 * Ad) / (2 * Real.sqrt 7 * kδ0) := by rfl

theorem selfSimilarTau_def (Ad kδ0 : ℝ) :
    selfSimilarTau Ad kδ0 = 4 / ((7 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Ad * kδ0)) := by rfl

theorem selfSimilarChirp_def (Ad kδ0 : ℝ) :
    selfSimilarChirp Ad kδ0 = -(3 / 4 : ℝ) * Ad * kδ0 := by rfl

theorem selfSimilarVarXi_def (Ad kδ : ℝ) :
    selfSimilarVarXi Ad kδ = 2 / (Real.sqrt 7 * Ad * kδ) := by rfl

theorem selfSimilarVarK_def (Ad kδ : ℝ) :
    selfSimilarVarK Ad kδ = 2 * Ad * kδ / Real.sqrt 7 := by rfl

theorem selfSimilarCovarXiK_def :
    selfSimilarCovarXiK = -(3 : ℝ) / (2 * Real.sqrt 7) := by rfl

theorem selfSimilarDensity_def (E0 τ hbar Ad kδ0 χ1 χ2 : ℝ) :
    selfSimilarDensity E0 τ hbar Ad kδ0 χ1 χ2 =
      (Real.sqrt Real.pi * E0 ^ 2 * τ / (4 * hbar * Ad)) *
        Real.exp (-(4 * kδ0 / (Real.sqrt 7 * Ad)) *
          (χ1 ^ 2 + (3 / 2 : ℝ) * χ1 * χ2 + χ2 ^ 2)) := by rfl

theorem selfSimilarDensityPullback_def (E0 τ hbar Ad kδ0 χ1 χ2 : ℝ) :
    selfSimilarDensityPullback E0 τ hbar Ad kδ0 χ1 χ2 =
      (Real.sqrt Real.pi * E0 ^ 2 * τ / (4 * hbar * kδ0)) *
        Real.exp (-(4 * kδ0 / (Real.sqrt 7 * Ad)) *
          (χ1 ^ 2 + (3 / 2 : ℝ) * χ1 * χ2 + χ2 ^ 2)) := by rfl

theorem matchedInitialGaussianDensity_def (E0 τ b0 hbar kδ0 Δξ0 Δk0 : ℝ) :
    matchedInitialGaussianDensity E0 τ b0 hbar kδ0 Δξ0 Δk0 =
      (Real.sqrt Real.pi * E0 ^ 2 * τ / (4 * hbar * kδ0)) *
        Real.exp (-(Δξ0 ^ 2 / (τ / 2) ^ 2) - (Δk0 - b0 * Δξ0) ^ 2 / (2 / τ) ^ 2) := by rfl

/-- Positivity of matched pulse duration `τ > 0` for `A_d > 0` and `k_{δ0} > 0`. -/
theorem selfSimilarTau_pos {Ad kδ0 : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0) :
    0 < selfSimilarTau Ad kδ0 := by
  rw [selfSimilarTau_def]
  have h1 : 0 < (7 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : 0 < Real.sqrt (Ad * kδ0) := Real.sqrt_pos.mpr (mul_pos hAd hk0)
  positivity

/-- Squared matched pulse duration `τ^2 = 16 / (√7 A_d k_{δ0})`. -/
theorem selfSimilarTau_sq {Ad kδ0 : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0) :
    selfSimilarTau Ad kδ0 ^ 2 = 16 / (Real.sqrt 7 * (Ad * kδ0)) := by
  rw [selfSimilarTau_def, div_pow, mul_pow, rpow7_quarter_sq,
    Real.sq_sqrt (mul_pos hAd hk0).le]
  ring

/-- Fourth power of matched pulse duration `τ^4 = 256 / (7 (A_d k_{δ0})^2)`. -/
theorem selfSimilarTau_rpow4 {Ad kδ0 : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0) :
    selfSimilarTau Ad kδ0 ^ 4 = 256 / (7 * (Ad * kδ0) ^ 2) := by
  rw [show selfSimilarTau Ad kδ0 ^ 4 = (selfSimilarTau Ad kδ0 ^ 2) ^ 2 by ring,
    selfSimilarTau_sq hAd hk0, div_pow, mul_pow, sqrt7_sq]
  ring

/-- Generalized scaled variance determinant `⟨χ_1^2⟩ ⟨χ_2^2⟩ - ⟨χ_1 χ_2⟩^2 = (A_d / k_{δ0})^2 / 4`.
-/
theorem selfSimilarVarChi_det {kδ0 : ℝ} (hk0 : kδ0 ≠ 0) (Ad : ℝ) :
    selfSimilarVarChi Ad kδ0 ^ 2 - selfSimilarCovarChi Ad kδ0 ^ 2 = (Ad / kδ0) ^ 2 / 4 := by
  rw [selfSimilarVarChi_def, selfSimilarCovarChi_def]
  field_simp [hk0, sqrt7_ne]; rw [sqrt7_sq]; ring

/-- Unscaled generalized variance `|Σ| = ⟨Δξ^2⟩ ⟨Δk^2⟩ - ⟨Δξ Δk⟩^2 = 1 / 4`. -/
theorem selfSimilarUnscaled_det {Ad kδ : ℝ} (hAd : Ad ≠ 0) (hk : kδ ≠ 0) :
    selfSimilarVarXi Ad kδ * selfSimilarVarK Ad kδ - selfSimilarCovarXiK ^ 2 = 1 / 4 := by
  rw [selfSimilarVarXi_def, selfSimilarVarK_def, selfSimilarCovarXiK_def]
  field_simp [hAd, hk, sqrt7_ne]; rw [sqrt7_sq]; ring

/-- Conversion between unscaled and scaled matched second moments. -/
theorem selfSimilarMoments_scaled {Ad kδ0 kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hk : 0 < kδ) :
    (Real.sqrt (kδ / kδ0) * Ad) ^ 2 * selfSimilarVarXi Ad kδ = selfSimilarVarChi Ad kδ0 ∧
    (Real.sqrt (kδ0 / kδ) / kδ0) ^ 2 * selfSimilarVarK Ad kδ = selfSimilarVarChi Ad kδ0 ∧
    (Ad / kδ0) * selfSimilarCovarXiK = selfSimilarCovarChi Ad kδ0 := by
  rw [selfSimilarVarXi_def, selfSimilarVarK_def, selfSimilarCovarXiK_def,
    selfSimilarVarChi_def, selfSimilarCovarChi_def]
  refine ⟨?_, ?_, by field_simp [hk0.ne', sqrt7_ne]⟩
  · rw [mul_pow, Real.sq_sqrt (div_pos hk hk0).le]; field_simp [hAd, hk0.ne', hk.ne', sqrt7_ne]
  · rw [div_pow, Real.sq_sqrt (div_pos hk0 hk).le]; field_simp [hk0.ne', hk.ne', sqrt7_ne]

/-- Matched `(τ, b_0)` equates the initial Gaussian moments to the self-similar scaled moments. -/
theorem pulseMatching_moments {Ad kδ0 : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0) :
    let τ := selfSimilarTau Ad kδ0
    let b0 := selfSimilarChirp Ad kδ0
    Ad ^ 2 * (τ ^ 2 / 8) = selfSimilarVarChi Ad kδ0 ∧
    (1 / kδ0 ^ 2) * (2 / τ ^ 2 + b0 ^ 2 * τ ^ 2 / 8) = selfSimilarVarChi Ad kδ0 ∧
    (Ad / kδ0) * (b0 * τ ^ 2 / 8) = selfSimilarCovarChi Ad kδ0 := by
  intro τ b0
  dsimp only [τ, b0]
  rw [selfSimilarTau_sq hAd hk0, selfSimilarChirp_def,
    selfSimilarVarChi_def, selfSimilarCovarChi_def]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hAd.ne', hk0.ne', sqrt7_ne]; ring
  · field_simp [hAd.ne', hk0.ne', sqrt7_ne]; ring_nf; rw [sqrt7_sq]; ring
  · field_simp [hAd.ne', hk0.ne', sqrt7_ne]; ring

/-- Uniqueness of matched `(τ, b_0)`. -/
theorem pulseMatching_unique {Ad kδ0 τ b0 : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0) (hτ : 0 < τ)
    (hvar : Ad ^ 2 * (τ ^ 2 / 8) = selfSimilarVarChi Ad kδ0)
    (hcov : (Ad / kδ0) * (b0 * τ ^ 2 / 8) = selfSimilarCovarChi Ad kδ0) :
    τ = selfSimilarTau Ad kδ0 ∧ b0 = selfSimilarChirp Ad kδ0 := by
  rw [selfSimilarVarChi_def] at hvar; rw [selfSimilarCovarChi_def] at hcov
  have hτ_sq : τ ^ 2 = 16 / (Real.sqrt 7 * (Ad * kδ0)) := by
    apply mul_right_cancel₀ (by positivity : Ad ^ 2 / 8 ≠ 0)
    calc τ ^ 2 * (Ad ^ 2 / 8) = Ad ^ 2 * (τ ^ 2 / 8) := by ring
      _ = 2 * Ad / (Real.sqrt 7 * kδ0) := hvar
      _ = _ := by field_simp [hAd.ne', hk0.ne', sqrt7_ne]; ring
  have hτ_eq := (sq_eq_sq₀ hτ.le (selfSimilarTau_pos hAd hk0).le).mp
    (hτ_sq.trans (selfSimilarTau_sq hAd hk0).symm)
  refine ⟨hτ_eq, ?_⟩
  rw [selfSimilarChirp_def]
  apply mul_right_cancel₀ (by positivity : Ad * τ ^ 2 / (8 * kδ0) ≠ 0)
  calc b0 * (Ad * τ ^ 2 / (8 * kδ0)) = (Ad / kδ0) * (b0 * τ ^ 2 / 8) := by ring
    _ = -(3 * Ad) / (2 * Real.sqrt 7 * kδ0) := hcov
    _ = _ := by rw [hτ_sq]; field_simp [hAd.ne', hk0.ne', sqrt7_ne]; ring

/-- Vanishing of oscillatory moment coefficients `C_2 = C_3 = C_4 = C_5 = 0` and `C_1 = 256` at
matched `(τ, b_0)`. -/
theorem selfSimilar_moment_coeffs {Ad kδ0 : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0) :
    let τ := selfSimilarTau Ad kδ0
    let b0 := selfSimilarChirp Ad kδ0
    128 + 4 * τ ^ 4 * (2 * b0 ^ 2 + 3 * Ad * kδ0 * b0 + 2 * Ad ^ 2 * kδ0 ^ 2) = 256 ∧
    Real.sqrt 7 * τ ^ 4 * (4 * Ad * kδ0 * b0 + 3 * Ad ^ 2 * kδ0 ^ 2) = 0 ∧
    128 + τ ^ 4 * (8 * b0 ^ 2 + 12 * Ad * kδ0 * b0 + Ad ^ 2 * kδ0 ^ 2) = 0 ∧
    Real.sqrt 7 * (48 + τ ^ 4 * (3 * b0 ^ 2 + 4 * Ad * kδ0 * b0)) = 0 ∧
    16 + τ ^ 4 * (b0 ^ 2 + 12 * Ad * kδ0 * b0 + 8 * Ad ^ 2 * kδ0 ^ 2) = 0 := by
  intro τ b0
  dsimp only [τ, b0]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [selfSimilarTau_rpow4 hAd hk0, selfSimilarChirp_def]; field_simp [hAd.ne', hk0.ne']; ring)

/-- Moment fractions reduce to the exact self-similar moments when `C_1 = 256` and
`C_2 = C_3 = C_4 = C_5 = 0`. -/
theorem selfSimilar_moment_fractions {Ad kδ0 : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0) (kδ : ℝ) :
    let τ := selfSimilarTau Ad kδ0
    256 / (56 * τ ^ 2 * Ad ^ 2 * kδ0 ^ 2) * (kδ0 / kδ) = selfSimilarVarXi Ad kδ ∧
    256 / (56 * τ ^ 2) * (kδ / kδ0) = selfSimilarVarK Ad kδ ∧
    (-(3 / 4 : ℝ) * 256) / (56 * Ad * kδ0 * τ ^ 2) = selfSimilarCovarXiK := by
  intro τ
  rw [selfSimilarVarXi_def, selfSimilarVarK_def, selfSimilarCovarXiK_def, selfSimilarTau_sq hAd hk0]
  refine ⟨?_, ?_, ?_⟩
  · by_cases hk : kδ = 0
    · simp [hk]
    · field_simp [hAd.ne', hk0.ne', hk, sqrt7_ne]; ring_nf; rw [sqrt7_sq]; ring
  · field_simp [hAd.ne', hk0.ne', sqrt7_ne]; ring_nf; rw [sqrt7_sq]; ring
  · field_simp [hAd.ne', hk0.ne', sqrt7_ne]; ring_nf; rw [sqrt7_sq]; ring

/-- Pushforward relation `N_χ(χ_1, χ_2) = (k_{δ0} / A_d) N(Δξ, Δk)` under . -/
theorem selfSimilarDensity_eq_jacobian_mul_pullback {Ad kδ0 : ℝ} (hAd : Ad ≠ 0)
    (hk0 : kδ0 ≠ 0) (E0 τ hbar χ1 χ2 : ℝ) :
    selfSimilarDensity E0 τ hbar Ad kδ0 χ1 χ2 =
      (kδ0 / Ad) * selfSimilarDensityPullback E0 τ hbar Ad kδ0 χ1 χ2 := by
  rw [selfSimilarDensity_def, selfSimilarDensityPullback_def]
  by_cases hh : hbar = 0
  · simp [hh]
  · field_simp [hAd, hk0, hh]

/-- Pullback relation `N(Δξ, Δk) = (A_d / k_{δ0}) N_χ(χ_1, χ_2)` under . -/
theorem selfSimilarDensityPullback_eq_jacobian_mul_density {Ad kδ0 : ℝ} (hAd : Ad ≠ 0)
    (hk0 : kδ0 ≠ 0) (E0 τ hbar χ1 χ2 : ℝ) :
    selfSimilarDensityPullback E0 τ hbar Ad kδ0 χ1 χ2 =
      (Ad / kδ0) * selfSimilarDensity E0 τ hbar Ad kδ0 χ1 χ2 := by
  rw [selfSimilarDensityPullback_def, selfSimilarDensity_def]
  by_cases hh : hbar = 0
  · simp [hh]
  · field_simp [hAd, hk0, hh]

/-- The prefactor of  equals the 2D Gaussian normalization
`N_tot / (2 π √(det Σ_χ))` determined by the scaled second moments . -/
theorem selfSimilarDensity_prefactor_eq_gaussian_normalization {Ad kδ0 : ℝ}
    (hAd : 0 < Ad) (hk0 : 0 < kδ0) (E0 τ hbar : ℝ) :
    (Real.pi * Real.sqrt Real.pi * E0 ^ 2 * τ / (4 * hbar * kδ0)) /
        (2 * Real.pi *
          Real.sqrt (selfSimilarVarChi Ad kδ0 ^ 2 - selfSimilarCovarChi Ad kδ0 ^ 2)) =
      Real.sqrt Real.pi * E0 ^ 2 * τ / (4 * hbar * Ad) := by
  rw [selfSimilarVarChi_det hk0.ne' Ad,
    show (Ad / kδ0) ^ 2 / 4 = (Ad / (2 * kδ0)) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  by_cases hh : hbar = 0
  · simp [hh]
  · have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hAd.ne', hk0.ne', hpi, hh]

/-- Expresses `selfSimilarDensity` via `courantSnyderForm χ1 χ2`. -/
theorem selfSimilarDensity_eq_courantSnyder (E0 τ hbar Ad kδ0 χ1 χ2 : ℝ) :
    selfSimilarDensity E0 τ hbar Ad kδ0 χ1 χ2 =
      (Real.sqrt Real.pi * E0 ^ 2 * τ / (4 * hbar * Ad)) *
        Real.exp (-(kδ0 / Ad) * courantSnyderForm χ1 χ2) := by
  rw [selfSimilarDensity_def, courantSnyderForm_def]; congr 2; ring

/-- Expresses `selfSimilarDensityPullback` via `courantSnyderForm χ1 χ2`. -/
theorem selfSimilarDensityPullback_eq_courantSnyder (E0 τ hbar Ad kδ0 χ1 χ2 : ℝ) :
    selfSimilarDensityPullback E0 τ hbar Ad kδ0 χ1 χ2 =
      (Real.sqrt Real.pi * E0 ^ 2 * τ / (4 * hbar * kδ0)) *
        Real.exp (-(kδ0 / Ad) * courantSnyderForm χ1 χ2) := by
  rw [selfSimilarDensityPullback_def, courantSnyderForm_def]; congr 2; ring

/-- Invariance of `selfSimilarDensity` along every scaled trajectory (`k_δ`-independence of
). -/
theorem selfSimilarDensity_invariant_along_traj
    (E0 τ hbar Ad kδ0 Δξ0 Δk0 kδ : ℝ) :
    selfSimilarDensity E0 τ hbar Ad kδ0
        (chiTraj1 Ad kδ0 Δξ0 Δk0 kδ) (chiTraj2 Ad kδ0 Δξ0 Δk0 kδ) =
      selfSimilarDensity E0 τ hbar Ad kδ0 (Ad * Δξ0) (Δk0 / kδ0) := by
  rw [selfSimilarDensity_eq_courantSnyder, selfSimilarDensity_eq_courantSnyder,
    courantSnyderForm_chiTraj, courantSnyderForm_initial]

/-- Invariance of `selfSimilarDensityPullback` along every scaled trajectory. -/
theorem selfSimilarDensityPullback_invariant_along_traj
    (E0 τ hbar Ad kδ0 Δξ0 Δk0 kδ : ℝ) :
    selfSimilarDensityPullback E0 τ hbar Ad kδ0
        (chiTraj1 Ad kδ0 Δξ0 Δk0 kδ) (chiTraj2 Ad kδ0 Δξ0 Δk0 kδ) =
      selfSimilarDensityPullback E0 τ hbar Ad kδ0 (Ad * Δξ0) (Δk0 / kδ0) := by
  rw [selfSimilarDensityPullback_eq_courantSnyder, selfSimilarDensityPullback_eq_courantSnyder,
    courantSnyderForm_chiTraj, courantSnyderForm_initial]

/-- At `k_δ = k_{δ0}` and matched `(τ, b_0)`, `selfSimilarDensityPullback` equals
`matchedInitialGaussianDensity`. -/
theorem selfSimilarDensityPullback_eq_initial {Ad kδ0 : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0)
    (E0 hbar Δξ0 Δk0 : ℝ) :
    let τ := selfSimilarTau Ad kδ0
    let b0 := selfSimilarChirp Ad kδ0
    selfSimilarDensityPullback E0 τ hbar Ad kδ0 (Ad * Δξ0) (Δk0 / kδ0) =
      matchedInitialGaussianDensity E0 τ b0 hbar kδ0 Δξ0 Δk0 := by
  intro τ b0
  dsimp only [τ, b0]
  rw [selfSimilarDensityPullback_def, matchedInitialGaussianDensity_def]
  have hτ_ne := (selfSimilarTau_pos hAd hk0).ne'
  congr 2
  rw [show Δξ0 ^ 2 / (selfSimilarTau Ad kδ0 / 2) ^ 2 =
        (4 / selfSimilarTau Ad kδ0 ^ 2) * Δξ0 ^ 2 by field_simp [hτ_ne]; ring,
    show (Δk0 - selfSimilarChirp Ad kδ0 * Δξ0) ^ 2 / (2 / selfSimilarTau Ad kδ0) ^ 2 =
        (selfSimilarTau Ad kδ0 ^ 2 / 4) * (Δk0 - selfSimilarChirp Ad kδ0 * Δξ0) ^ 2 by
      field_simp [hτ_ne]; ring,
    selfSimilarTau_sq hAd hk0, selfSimilarChirp_def]
  field_simp [hAd.ne', hk0.ne', sqrt7_ne]; ring_nf; rw [sqrt7_sq]; ring

/-- At `k_δ = k_{δ0}` and matched `(τ, b_0)`, `(A_d / k_{δ0}) N_χ(A_d Δξ_0, Δk_0 / k_{δ0})`
equals `matchedInitialGaussianDensity`. -/
theorem selfSimilarDensity_mul_jacobian_eq_initial {Ad kδ0 : ℝ} (hAd : 0 < Ad)
    (hk0 : 0 < kδ0) (E0 hbar Δξ0 Δk0 : ℝ) :
    let τ := selfSimilarTau Ad kδ0
    let b0 := selfSimilarChirp Ad kδ0
    (Ad / kδ0) * selfSimilarDensity E0 τ hbar Ad kδ0 (Ad * Δξ0) (Δk0 / kδ0) =
      matchedInitialGaussianDensity E0 τ b0 hbar kδ0 Δξ0 Δk0 := by
  intro τ b0
  rw [← selfSimilarDensityPullback_eq_jacobian_mul_density hAd.ne' hk0.ne']
  exact selfSimilarDensityPullback_eq_initial hAd hk0 E0 hbar Δξ0 Δk0

/-- Method-of-characteristics identity: `selfSimilarDensityPullback` in `(Δξ, Δk)` equals
`matchedInitialGaussianDensity` pulled back by `linInvFlowMap`. -/
theorem selfSimilarDensityPullback_eq_pullback_initial {Ad kδ0 kδ : ℝ} (hAd : 0 < Ad)
    (hk0 : 0 < kδ0) (hk : 0 < kδ) (E0 hbar Δξ Δk : ℝ) :
    let τ := selfSimilarTau Ad kδ0
    let b0 := selfSimilarChirp Ad kδ0
    let p0 := linInvFlowMap Ad kδ0 kδ (Δξ, Δk)
    selfSimilarDensityPullback E0 τ hbar Ad kδ0
        (scaledChi1 Ad kδ0 kδ Δξ) (scaledChi2 kδ0 kδ Δk) =
      matchedInitialGaussianDensity E0 τ b0 hbar kδ0 p0.1 p0.2 := by
  intro τ b0 p0
  have hflow := linFlowMap_linInvFlowMap hAd.ne' hk0 hk (Δξ, Δk)
  rw [linFlowMap_def, Prod.ext_iff] at hflow
  dsimp only at hflow
  rw [show scaledChi1 Ad kδ0 kδ Δξ = chiTraj1 Ad kδ0 p0.1 p0.2 kδ by
        rw [← hflow.1, chiTraj1_eq_scaledChi1 hAd.ne' hk0 hk],
    show scaledChi2 kδ0 kδ Δk = chiTraj2 Ad kδ0 p0.1 p0.2 kδ by
        rw [← hflow.2, chiTraj2_eq_scaledChi2 hk0 hk],
    selfSimilarDensityPullback_invariant_along_traj,
    selfSimilarDensityPullback_eq_initial hAd hk0]

/-- Method-of-characteristics identity for `selfSimilarDensity`: `(A_d / k_{δ0}) N_χ(χ_1, χ_2)`
equals `matchedInitialGaussianDensity` pulled back by `linInvFlowMap`. -/
theorem selfSimilarDensity_mul_jacobian_eq_pullback_initial {Ad kδ0 kδ : ℝ} (hAd : 0 < Ad)
    (hk0 : 0 < kδ0) (hk : 0 < kδ) (E0 hbar Δξ Δk : ℝ) :
    let τ := selfSimilarTau Ad kδ0
    let b0 := selfSimilarChirp Ad kδ0
    let p0 := linInvFlowMap Ad kδ0 kδ (Δξ, Δk)
    (Ad / kδ0) * selfSimilarDensity E0 τ hbar Ad kδ0
        (scaledChi1 Ad kδ0 kδ Δξ) (scaledChi2 kδ0 kδ Δk) =
      matchedInitialGaussianDensity E0 τ b0 hbar kδ0 p0.1 p0.2 := by
  intro τ b0 p0
  rw [← selfSimilarDensityPullback_eq_jacobian_mul_density hAd.ne' hk0.ne']
  exact selfSimilarDensityPullback_eq_pullback_initial hAd hk0 hk E0 hbar Δξ Δk

/-- Jacobian pushforward integral bridge between `selfSimilarDensity` in
`(χ_1, χ_2)` coordinates and `selfSimilarDensityPullback` in physical `(Δξ, Δk)` coordinates. -/
theorem integral_selfSimilarDensity_mul_eq_physical {Ad kδ0 kδ τ : ℝ} (hAd : 0 < Ad)
    (hk0 : 0 < kδ0) (hk : 0 < kδ) (E0 hbar : ℝ) (g : ℝ → ℝ → ℝ) :
    (∫ χ1 : ℝ, ∫ χ2 : ℝ, selfSimilarDensity E0 τ hbar Ad kδ0 χ1 χ2 * g χ1 χ2) =
      ∫ Δξ : ℝ, ∫ Δk : ℝ,
        selfSimilarDensityPullback E0 τ hbar Ad kδ0
          (scaledChi1 Ad kδ0 kδ Δξ) (scaledChi2 kδ0 kδ Δk) *
          g (scaledChi1 Ad kδ0 kδ Δξ) (scaledChi2 kδ0 kδ Δk) := by
  let a1 : ℝ := Real.sqrt (kδ / kδ0) * Ad
  let a2 : ℝ := Real.sqrt (kδ0 / kδ) / kδ0
  have ha1 : 0 < a1 := mul_pos (Real.sqrt_pos.mpr (div_pos hk hk0)) hAd
  have ha2 : 0 < a2 := div_pos (Real.sqrt_pos.mpr (div_pos hk0 hk)) hk0
  have hχ1 (Δξ : ℝ) : scaledChi1 Ad kδ0 kδ Δξ = a1 * Δξ := rfl
  have hχ2 (Δk : ℝ) : scaledChi2 kδ0 kδ Δk = a2 * Δk := by
    rw [scaledChi2_def]; dsimp only [a2]; ring
  let F : ℝ → ℝ → ℝ := fun χ1 χ2 ↦ selfSimilarDensity E0 τ hbar Ad kδ0 χ1 χ2 * g χ1 χ2
  have hrhs_rew (Δξ Δk : ℝ) :
      selfSimilarDensityPullback E0 τ hbar Ad kδ0
          (scaledChi1 Ad kδ0 kδ Δξ) (scaledChi2 kδ0 kδ Δk) *
          g (scaledChi1 Ad kδ0 kδ Δξ) (scaledChi2 kδ0 kδ Δk) =
        (Ad / kδ0) * F (a1 * Δξ) (a2 * Δk) := by
    rw [hχ1, hχ2, selfSimilarDensityPullback_eq_jacobian_mul_density hAd.ne' hk0.ne', mul_assoc]
  have hinner (Δξ : ℝ) :
      (∫ Δk : ℝ, F (a1 * Δξ) (a2 * Δk)) = a2⁻¹ * ∫ χ2 : ℝ, F (a1 * Δξ) χ2 := by
    have h := MeasureTheory.Measure.integral_comp_mul_left (fun χ2 : ℝ ↦ F (a1 * Δξ) χ2) a2
    rwa [abs_of_pos (inv_pos.mpr ha2), smul_eq_mul] at h
  have houter :
      (∫ Δξ : ℝ, ∫ χ2 : ℝ, F (a1 * Δξ) χ2) = a1⁻¹ * ∫ χ1 : ℝ, ∫ χ2 : ℝ, F χ1 χ2 := by
    have h := MeasureTheory.Measure.integral_comp_mul_left (fun χ1 : ℝ ↦ ∫ χ2 : ℝ, F χ1 χ2) a1
    rwa [abs_of_pos (inv_pos.mpr ha1), smul_eq_mul] at h
  have hjac : Ad / kδ0 * a2⁻¹ * a1⁻¹ = 1 := by
    dsimp only [a1, a2]
    rw [mul_inv, inv_div]
    calc _ = (Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ))⁻¹ *
              ((Ad / kδ0) * (kδ0 / Ad)) := by ring
      _ = 1 := by
        rw [sqrt_div_mul_self hk hk0, inv_one, one_mul]
        field_simp [hAd.ne', hk0.ne']
  simp_rw [hrhs_rew, MeasureTheory.integral_const_mul, hinner, MeasureTheory.integral_const_mul]
  rw [houter, ← mul_assoc, ← mul_assoc, hjac, one_mul]

/-- Pushforward integral identity linking `selfSimilarDensity` in `(χ_1, χ_2)`
coordinates at matched `(τ, b_0)` to `matchedInitialGaussianDensity` pulled back by
`linInvFlowMap`. -/
theorem integral_selfSimilarDensity_mul_eq_initial_pullback {Ad kδ0 kδ : ℝ} (hAd : 0 < Ad)
    (hk0 : 0 < kδ0) (hk : 0 < kδ) (E0 hbar : ℝ) (g : ℝ → ℝ → ℝ) :
    let τ := selfSimilarTau Ad kδ0
    let b0 := selfSimilarChirp Ad kδ0
    (∫ χ1 : ℝ, ∫ χ2 : ℝ, selfSimilarDensity E0 τ hbar Ad kδ0 χ1 χ2 * g χ1 χ2) =
      ∫ Δξ : ℝ, ∫ Δk : ℝ,
        matchedInitialGaussianDensity E0 τ b0 hbar kδ0
          (linInvFlowMap Ad kδ0 kδ (Δξ, Δk)).1 (linInvFlowMap Ad kδ0 kδ (Δξ, Δk)).2 *
          g (scaledChi1 Ad kδ0 kδ Δξ) (scaledChi2 kδ0 kδ Δk) := by
  dsimp only
  rw [integral_selfSimilarDensity_mul_eq_physical hAd hk0 hk E0 hbar g]
  simp_rw [selfSimilarDensityPullback_eq_pullback_initial hAd hk0 hk E0 hbar]

/-- Conserved total photon-number integral `∬ N_χ dχ_2 dχ_1 = π^{3/2} |E_0|^2 τ / (4 ℏ k_{δ0})`
of `selfSimilarDensity` in scaled `(χ_1, χ_2)` coordinates. -/
theorem selfSimilarDensity_integral {Ad kδ0 τ : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0)
    (E0 hbar : ℝ) :
    ∫ χ1 : ℝ, ∫ χ2 : ℝ, selfSimilarDensity E0 τ hbar Ad kδ0 χ1 χ2 =
      Real.pi * Real.sqrt Real.pi * E0 ^ 2 * τ / (4 * hbar * kδ0) := by
  set α : ℝ := 4 * kδ0 / (Real.sqrt 7 * Ad)
  set β : ℝ := Real.sqrt 7 * kδ0 / (4 * Ad)
  have h7 : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hβ : 0 < β := by positivity
  have hsplit (χ1 χ2 : ℝ) :
      selfSimilarDensity E0 τ hbar Ad kδ0 χ1 χ2 =
        (Real.sqrt Real.pi * E0 ^ 2 * τ / (4 * hbar * Ad)) *
          (Real.exp (-β * χ1 ^ 2) * Real.exp (-α * (χ2 + (3 / 4 : ℝ) * χ1) ^ 2)) := by
    rw [selfSimilarDensity_def, ← Real.exp_add]; congr 2
    dsimp only [α, β]; field_simp [hAd.ne', sqrt7_ne]; ring_nf; rw [sqrt7_sq]; ring
  simp_rw [hsplit, MeasureTheory.integral_const_mul]
  have hinner (χ1 : ℝ) :
      (∫ χ2 : ℝ, Real.exp (-α * (χ2 + (3 / 4 : ℝ) * χ1) ^ 2)) = Real.sqrt (Real.pi / α) := by
    rw [MeasureTheory.integral_add_right_eq_self (fun u : ℝ ↦ Real.exp (-α * u ^ 2))
      ((3 / 4 : ℝ) * χ1), integral_gaussian]
  simp_rw [hinner, MeasureTheory.integral_mul_const]
  rw [integral_gaussian, ← Real.sqrt_mul (by positivity)]
  have hprod : Real.pi / β * (Real.pi / α) = (Real.pi * Ad / kδ0) ^ 2 := by
    dsimp only [α, β]; field_simp [hAd.ne', hk0.ne', h7.ne']
  rw [hprod, Real.sqrt_sq (by positivity)]
  by_cases hh : hbar = 0
  · simp [hh]
  · field_simp [hAd.ne', hk0.ne', hh]

/-- Conserved total photon-number integral of `matchedInitialGaussianDensity`. -/
theorem matchedInitialGaussianDensity_integral {τ : ℝ} (hτ : 0 < τ)
    (E0 b0 hbar kδ0 : ℝ) :
    ∫ Δξ0 : ℝ, ∫ Δk0 : ℝ, matchedInitialGaussianDensity E0 τ b0 hbar kδ0 Δξ0 Δk0 =
      Real.pi * Real.sqrt Real.pi * E0 ^ 2 * τ / (4 * hbar * kδ0) := by
  set pref := Real.sqrt Real.pi * E0 ^ 2 * τ / (4 * hbar * kδ0)
  have hrewrite (Δξ0 Δk0 : ℝ) :
      matchedInitialGaussianDensity E0 τ b0 hbar kδ0 Δξ0 Δk0 =
        pref * (Real.exp (-(4 / τ ^ 2) * Δξ0 ^ 2) *
          Real.exp (-(τ ^ 2 / 4) * (Δk0 - b0 * Δξ0) ^ 2)) := by
    rw [matchedInitialGaussianDensity_def, ← Real.exp_add]; congr 2
    field_simp [hτ.ne']; ring
  simp_rw [hrewrite, MeasureTheory.integral_const_mul]
  have hinner (Δξ0 : ℝ) :
      (∫ Δk0 : ℝ, Real.exp (-(τ ^ 2 / 4) * (Δk0 - b0 * Δξ0) ^ 2)) =
        2 * Real.sqrt Real.pi / τ := by
    rw [MeasureTheory.integral_sub_right_eq_self
      (fun u : ℝ ↦ Real.exp (-(τ ^ 2 / 4) * u ^ 2)) (b0 * Δξ0), integral_gaussian]
    rw [show Real.pi / (τ ^ 2 / 4) = (2 * Real.sqrt Real.pi / τ) ^ 2 by
      field_simp [hτ.ne']; rw [Real.sq_sqrt Real.pi_pos.le]; ring, Real.sqrt_sq (by positivity)]
  simp_rw [hinner, MeasureTheory.integral_mul_const]
  rw [integral_gaussian, show Real.pi / (4 / τ ^ 2) = (Real.sqrt Real.pi * τ / 2) ^ 2 by
    field_simp [hτ.ne']; rw [Real.sq_sqrt Real.pi_pos.le]; ring, Real.sqrt_sq (by positivity)]
  dsimp only [pref]; field_simp [hτ.ne']; rw [Real.sq_sqrt Real.pi_pos.le]; ring

/-- Conservation of total photon number: the `dχ_2 dχ_1` integral of `selfSimilarDensity` equals
the `dΔk_0 dΔξ_0` integral of `matchedInitialGaussianDensity`. -/
theorem selfSimilarDensity_integral_eq_initial {Ad kδ0 τ : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0)
    (hτ : 0 < τ) (E0 b0 hbar : ℝ) :
    (∫ χ1 : ℝ, ∫ χ2 : ℝ, selfSimilarDensity E0 τ hbar Ad kδ0 χ1 χ2) =
      ∫ Δξ0 : ℝ, ∫ Δk0 : ℝ, matchedInitialGaussianDensity E0 τ b0 hbar kδ0 Δξ0 Δk0 := by
  rw [selfSimilarDensity_integral hAd hk0 E0 hbar,
    matchedInitialGaussianDensity_integral hτ E0 b0 hbar kδ0]

/-- Conserved total photon-number integral of `selfSimilarDensityPullback` in physical
`(Δξ, Δk)` coordinates. -/
theorem selfSimilarDensityPullback_integral {Ad kδ0 kδ τ : ℝ} (hAd : 0 < Ad) (hk0 : 0 < kδ0)
    (hk : 0 < kδ) (E0 hbar : ℝ) :
    ∫ Δξ : ℝ, ∫ Δk : ℝ,
        selfSimilarDensityPullback E0 τ hbar Ad kδ0
          (scaledChi1 Ad kδ0 kδ Δξ) (scaledChi2 kδ0 kδ Δk) =
      Real.pi * Real.sqrt Real.pi * E0 ^ 2 * τ / (4 * hbar * kδ0) := by
  have h := integral_selfSimilarDensity_mul_eq_physical (τ := τ) hAd hk0 hk E0 hbar (fun _ _ ↦ 1)
  simp only [mul_one] at h
  rw [← h, selfSimilarDensity_integral hAd hk0 E0 hbar]

end

end Papers.arxiv_2512_08295
