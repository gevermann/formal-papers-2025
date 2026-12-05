module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Mestre, Adrian Agustin,
   "Beamfocusing Capabilities of a Uniform Linear Array in the Holographic Regime",
   arXiv:2502.07318 (v1), https://arxiv.org/abs/2502.07318. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-! # Continuous-Aperture Holographic Moments and Quadric Scaling

This module formalizes the continuous-aperture holographic integral quantities
`\chi_k` and `\bar{\chi}_k`, their closed-form interval integral representations on
`[-L, L]`, the holographic beamfocusing quadric parameters `(\mathfrak{m}, \mathcal{M})`,
positivity of the transverse curvature `\gamma_1 > 0` via Cauchy--Schwarz inequalities,
and the dimensionless scaling invariance in `(\varrho, \theta, L/\lambda)` from
`arXiv:2502.07318v1`.

## Main declarations

- `holoSignedOffset`, `holoInvDist2`, `holoInvDist3`, `holoInvDist4`, `holoInvDist6`:
  closed-form continuous-aperture moments `\bar{\chi}_k` and `\chi_2, \chi_3, \chi_4, \chi_6`.
- `holoSignedOffset_eq_integral`, `holoInvDist2_eq_integral`, `holoInvDist3_eq_integral`,
  `holoInvDist4_eq_integral`, `holoInvDist6_eq_integral`: exact interval integral identities
  on `[-L, L]` for `0 < L` and `z_0 \neq 0`.
- `holoDrift2`, `holoDrift`, `holoTransverseCurvature`, `holoPlaneAMatrix`,
  `holoPlaneBMatrix`, `holoPlaneMatrix`, `holoQuadricMatrix`: holographic quadric vector and
  block-diagonal curvature matrices.
- `holoEllipsoidMu`, `holoEllipsoidSemiAxis`, `holoEllipsoidVolume`: holographic
  beamfocusing ellipsoid level parameter, semi-axes, and enclosed volume.
- `holoInvDist2_pos`, `holoInvDist4_pos`, `holoInvDist6_pos`, `holoTransverseCurvature_pos`:
  strict positivity of the even inverse-distance moments and transverse curvature `\gamma_1`.
- `dimlessChi2`, `dimlessChi3`, `dimlessChi4`, `dimlessChi6`, `dimlessChiBar`,
  `dimlessGamma1`, `dimlessDrift2`, `dimlessPlaneMatrix`, `dimlessEllipsoidMu`,
  `dimlessEllipsoidSemiAxis`, `dimlessEllipsoidVolume` and their `*_eq` scaling theorems.

## Source correspondence

- `arXiv:2502.07318v1`, Section III, Eqs. (20)–(22), and Remark 2.
-/

@[expose] public section

namespace Papers.arxiv_2502_07318

/-! ### Continuous-Aperture Holographic Quantities -/

/-- Continuous-aperture signed offset moment `\bar{\chi}_k` for aperture half-length `L`
and receiver `yz`-coordinates `(y₀, z₀)`. -/
noncomputable def holoSignedOffset (L y₀ z₀ : ℝ) (k : ℕ) : ℝ :=
  (((L + y₀) ^ 2 + z₀ ^ 2) ^ (-(((k : ℝ) - 1) / 2)) -
    ((L - y₀) ^ 2 + z₀ ^ 2) ^ (-(((k : ℝ) - 1) / 2))) / (2 * L * ((k : ℝ) - 1))

theorem holoSignedOffset_def (L y₀ z₀ : ℝ) (k : ℕ) :
    holoSignedOffset L y₀ z₀ k =
      (((L + y₀) ^ 2 + z₀ ^ 2) ^ (-(((k : ℝ) - 1) / 2)) -
        ((L - y₀) ^ 2 + z₀ ^ 2) ^ (-(((k : ℝ) - 1) / 2))) /
        (2 * L * ((k : ℝ) - 1)) := rfl

@[simp] theorem holoSignedOffset_zero_left (y₀ z₀ : ℝ) (k : ℕ) :
    holoSignedOffset 0 y₀ z₀ k = 0 := by simp [holoSignedOffset_def]

@[simp] theorem holoSignedOffset_broadside (L z₀ : ℝ) (k : ℕ) :
    holoSignedOffset L 0 z₀ k = 0 := by simp [holoSignedOffset_def]

@[simp] theorem holoSignedOffset_one (L y₀ z₀ : ℝ) :
    holoSignedOffset L y₀ z₀ 1 = 0 := by simp [holoSignedOffset_def]

/-- Continuous-aperture second inverse-distance moment `\chi_2` for aperture half-length `L`
and receiver `yz`-coordinates `(y₀, z₀)`. -/
noncomputable def holoInvDist2 (L y₀ z₀ : ℝ) : ℝ :=
  (2 * L * z₀)⁻¹ * (Real.arctan ((L - y₀) / z₀) + Real.arctan ((L + y₀) / z₀))

theorem holoInvDist2_def (L y₀ z₀ : ℝ) :
    holoInvDist2 L y₀ z₀ =
      (2 * L * z₀)⁻¹ * (Real.arctan ((L - y₀) / z₀) + Real.arctan ((L + y₀) / z₀)) := rfl

@[simp] theorem holoInvDist2_zero_left (y₀ z₀ : ℝ) : holoInvDist2 0 y₀ z₀ = 0 := by
  simp [holoInvDist2_def]

@[simp] theorem holoInvDist2_zero_right (L y₀ : ℝ) : holoInvDist2 L y₀ 0 = 0 := by
  simp [holoInvDist2_def]

/-- Continuous-aperture third inverse-distance moment `\chi_3` for aperture half-length `L`
and receiver `yz`-coordinates `(y₀, z₀)`. -/
noncomputable def holoInvDist3 (L y₀ z₀ : ℝ) : ℝ :=
  (2 * L * z₀ ^ 2)⁻¹ * ((L - y₀) / Real.sqrt ((L - y₀) ^ 2 + z₀ ^ 2) +
    (L + y₀) / Real.sqrt ((y₀ + L) ^ 2 + z₀ ^ 2))

theorem holoInvDist3_def (L y₀ z₀ : ℝ) :
    holoInvDist3 L y₀ z₀ = (2 * L * z₀ ^ 2)⁻¹ *
      ((L - y₀) / Real.sqrt ((L - y₀) ^ 2 + z₀ ^ 2) +
        (L + y₀) / Real.sqrt ((y₀ + L) ^ 2 + z₀ ^ 2)) := rfl

@[simp] theorem holoInvDist3_zero_left (y₀ z₀ : ℝ) : holoInvDist3 0 y₀ z₀ = 0 := by
  simp [holoInvDist3_def]

@[simp] theorem holoInvDist3_zero_right (L y₀ : ℝ) : holoInvDist3 L y₀ 0 = 0 := by
  simp [holoInvDist3_def]

/-- Continuous-aperture fourth inverse-distance moment `\chi_4` for aperture half-length `L`
and receiver `yz`-coordinates `(y₀, z₀)`. -/
noncomputable def holoInvDist4 (L y₀ z₀ : ℝ) : ℝ :=
  (4 * L * z₀ ^ 2)⁻¹ *
    ((L - y₀) / ((L - y₀) ^ 2 + z₀ ^ 2) + (L + y₀) / ((L + y₀) ^ 2 + z₀ ^ 2)) +
    holoInvDist2 L y₀ z₀ / (2 * z₀ ^ 2)

theorem holoInvDist4_def (L y₀ z₀ : ℝ) :
    holoInvDist4 L y₀ z₀ = (4 * L * z₀ ^ 2)⁻¹ *
      ((L - y₀) / ((L - y₀) ^ 2 + z₀ ^ 2) + (L + y₀) / ((L + y₀) ^ 2 + z₀ ^ 2)) +
      holoInvDist2 L y₀ z₀ / (2 * z₀ ^ 2) := rfl

@[simp] theorem holoInvDist4_zero_left (y₀ z₀ : ℝ) : holoInvDist4 0 y₀ z₀ = 0 := by
  simp [holoInvDist4_def]

@[simp] theorem holoInvDist4_zero_right (L y₀ : ℝ) : holoInvDist4 L y₀ 0 = 0 := by
  simp [holoInvDist4_def]

/-- Continuous-aperture sixth inverse-distance moment `\chi_6` for aperture half-length `L`
and receiver `yz`-coordinates `(y₀, z₀)`. -/
noncomputable def holoInvDist6 (L y₀ z₀ : ℝ) : ℝ :=
  -(8 * L * z₀ ^ 4)⁻¹ *
    ((L - y₀) ^ 3 / ((L - y₀) ^ 2 + z₀ ^ 2) ^ 2 +
      (L + y₀) ^ 3 / ((L + y₀) ^ 2 + z₀ ^ 2) ^ 2) +
    5 * holoInvDist4 L y₀ z₀ / (4 * z₀ ^ 2) - holoInvDist2 L y₀ z₀ / (4 * z₀ ^ 4)

theorem holoInvDist6_def (L y₀ z₀ : ℝ) :
    holoInvDist6 L y₀ z₀ = -(8 * L * z₀ ^ 4)⁻¹ *
      ((L - y₀) ^ 3 / ((L - y₀) ^ 2 + z₀ ^ 2) ^ 2 +
        (L + y₀) ^ 3 / ((L + y₀) ^ 2 + z₀ ^ 2) ^ 2) +
      5 * holoInvDist4 L y₀ z₀ / (4 * z₀ ^ 2) - holoInvDist2 L y₀ z₀ / (4 * z₀ ^ 4) := rfl

@[simp] theorem holoInvDist6_zero_left (y₀ z₀ : ℝ) : holoInvDist6 0 y₀ z₀ = 0 := by
  simp [holoInvDist6_def]

@[simp] theorem holoInvDist6_zero_right (L y₀ : ℝ) : holoInvDist6 L y₀ 0 = 0 := by
  simp [holoInvDist6_def]

/-! ### Closed-Form Interval Integral Identities -/

private lemma quadDist_pos (y y₀ z₀ : ℝ) (hz₀ : z₀ ≠ 0) :
    0 < (y - y₀) ^ 2 + z₀ ^ 2 := by positivity

private lemma hasDerivAt_quadDist (y y₀ z₀ : ℝ) :
    HasDerivAt (fun t : ℝ => (t - y₀) ^ 2 + z₀ ^ 2) (2 * (y - y₀)) y := by
  simpa using (((hasDerivAt_id y).sub_const y₀).pow 2).add_const (z₀ ^ 2)

private lemma continuous_quadDist_rpow (y₀ z₀ p : ℝ) (hz₀ : z₀ ≠ 0) :
    Continuous (fun y : ℝ => ((y - y₀) ^ 2 + z₀ ^ 2) ^ p) :=
  Continuous.rpow (by fun_prop) continuous_const fun y =>
    Or.inl (quadDist_pos y y₀ z₀ hz₀).ne'

private lemma intervalIntegrable_quadDist_zpow (L y₀ z₀ : ℝ) (n : ℤ) (hz₀ : z₀ ≠ 0) :
    IntervalIntegrable (fun y : ℝ => ((y - y₀) ^ 2 + z₀ ^ 2) ^ n)
      MeasureTheory.volume (-L) L :=
  (Continuous.zpow₀ (by fun_prop) n fun y =>
    Or.inl (quadDist_pos y y₀ z₀ hz₀).ne').intervalIntegrable (-L) L

private lemma quadDist_rpow_sq (y y₀ z₀ p : ℝ) (hz₀ : z₀ ≠ 0) :
    (((y - y₀) ^ 2 + z₀ ^ 2) ^ p) ^ 2 = ((y - y₀) ^ 2 + z₀ ^ 2) ^ (p * 2) := by
  rw [← Real.rpow_two, ← Real.rpow_mul (quadDist_pos y y₀ z₀ hz₀).le]

private lemma quadDist_rpow_mul (y y₀ z₀ p q : ℝ) (hz₀ : z₀ ≠ 0) :
    ((y - y₀) ^ 2 + z₀ ^ 2) ^ p * ((y - y₀) ^ 2 + z₀ ^ 2) ^ q =
      ((y - y₀) ^ 2 + z₀ ^ 2) ^ (p + q) :=
  (Real.rpow_add (quadDist_pos y y₀ z₀ hz₀) p q).symm

/-- Closed-form interval integral identity for `\bar{\chi}_k` when `0 < L`, `z₀ ≠ 0`,
and `2 ≤ k`. -/
theorem holoSignedOffset_eq_integral (L y₀ z₀ : ℝ) (k : ℕ)
    (hL : 0 < L) (hz₀ : z₀ ≠ 0) (hk : 2 ≤ k) :
    holoSignedOffset L y₀ z₀ k =
      (2 * L)⁻¹ *
        ∫ y in -L..L, (y - y₀) * ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-(((k : ℝ) + 1) / 2)) := by
  let p : ℝ := -(((k : ℝ) - 1) / 2)
  have hk_cast : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hp1 : p - 1 = -(((k : ℝ) + 1) / 2) := by dsimp [p]; ring
  let F : ℝ → ℝ := fun t => -(((k : ℝ) - 1)⁻¹) * ((t - y₀) ^ 2 + z₀ ^ 2) ^ p
  have hderiv : ∀ y ∈ Set.uIcc (-L) L,
      HasDerivAt F ((y - y₀) * ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-(((k : ℝ) + 1) / 2))) y := by
    intro y _
    convert ((hasDerivAt_quadDist y y₀ z₀).rpow_const
      (Or.inl (quadDist_pos y y₀ z₀ hz₀).ne')).const_mul (-(((k : ℝ) - 1)⁻¹)) using 1
    rw [hp1]; dsimp [p]; field_simp [hk1]
  have hint : IntervalIntegrable
      (fun y : ℝ => (y - y₀) * ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-(((k : ℝ) + 1) / 2)))
      MeasureTheory.volume (-L) L :=
    ((continuous_id.sub continuous_const).mul
      (continuous_quadDist_rpow y₀ z₀ (-(((k : ℝ) + 1) / 2)) hz₀)).intervalIntegrable (-L) L
  rw [holoSignedOffset_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F, p]; rw [show (-L - y₀) ^ 2 + z₀ ^ 2 = (L + y₀) ^ 2 + z₀ ^ 2 by ring]
  have h2L : (2 : ℝ) * L ≠ 0 := by positivity
  field_simp [h2L, hk1]; ring

/-- Closed-form interval integral identity for `\chi_2` when `0 < L` and `z₀ ≠ 0`. -/
theorem holoInvDist2_eq_integral (L y₀ z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    holoInvDist2 L y₀ z₀ = (2 * L)⁻¹ * ∫ y in -L..L, ((y - y₀) ^ 2 + z₀ ^ 2)⁻¹ := by
  let F : ℝ → ℝ := fun t => z₀⁻¹ * Real.arctan ((t - y₀) / z₀)
  have hderiv : ∀ y ∈ Set.uIcc (-L) L, HasDerivAt F (((y - y₀) ^ 2 + z₀ ^ 2)⁻¹) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => (t - y₀) / z₀) z₀⁻¹ y := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id y).sub_const y₀).mul_const z₀⁻¹
    convert (h1.arctan.const_mul z₀⁻¹) using 1
    have hd := (quadDist_pos y y₀ z₀ hz₀).ne'
    field_simp [hz₀, hd]; ring
  have hint : IntervalIntegrable (fun y : ℝ => ((y - y₀) ^ 2 + z₀ ^ 2)⁻¹)
      MeasureTheory.volume (-L) L := by
    simpa using intervalIntegrable_quadDist_zpow L y₀ z₀ (-1) hz₀
  rw [holoInvDist2_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]; rw [show (-L - y₀) / z₀ = -((L + y₀) / z₀) by ring, Real.arctan_neg]
  have h2L : (2 : ℝ) * L ≠ 0 := by positivity
  field_simp [h2L, hz₀]; ring

/-- Closed-form interval integral identity for `\chi_3` when `0 < L` and `z₀ ≠ 0`. -/
theorem holoInvDist3_eq_integral (L y₀ z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    holoInvDist3 L y₀ z₀ =
      (2 * L)⁻¹ * ∫ y in -L..L, ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-(3 / 2 : ℝ)) := by
  let F : ℝ → ℝ := fun t => z₀ ^ (-2 : ℤ) * ((t - y₀) * ((t - y₀) ^ 2 + z₀ ^ 2) ^ (-(1 / 2 : ℝ)))
  have hderiv : ∀ y ∈ Set.uIcc (-L) L,
      HasDerivAt F (((y - y₀) ^ 2 + z₀ ^ 2) ^ (-(3 / 2 : ℝ))) y := by
    intro y _
    have hy_pos := quadDist_pos y y₀ z₀ hz₀
    have h1 : HasDerivAt (fun t : ℝ => t - y₀) 1 y := by
      simpa using (hasDerivAt_id y).sub_const y₀
    have h2 : HasDerivAt (fun t : ℝ => ((t - y₀) ^ 2 + z₀ ^ 2) ^ (-(1 / 2 : ℝ)))
        (2 * (y - y₀) * (-(1 / 2 : ℝ)) * ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-(1 / 2 : ℝ) - 1)) y :=
      (hasDerivAt_quadDist y y₀ z₀).rpow_const (Or.inl hy_pos.ne')
    convert (h1.mul h2).const_mul (z₀ ^ (-2 : ℤ)) using 1
    have hpow : ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-(1 / 2 : ℝ)) =
        ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-(3 / 2 : ℝ)) * ((y - y₀) ^ 2 + z₀ ^ 2) := by
      conv_rhs => rhs; rw [← Real.rpow_one ((y - y₀) ^ 2 + z₀ ^ 2)]
      rw [← Real.rpow_add hy_pos]; norm_num
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, one_mul, hpow]
    norm_num; field_simp [hz₀]; ring
  have hint : IntervalIntegrable (fun y : ℝ => ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-(3 / 2 : ℝ)))
      MeasureTheory.volume (-L) L :=
    (continuous_quadDist_rpow y₀ z₀ (-(3 / 2 : ℝ)) hz₀).intervalIntegrable (-L) L
  rw [holoInvDist3_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  rw [Real.rpow_neg (quadDist_pos L y₀ z₀ hz₀).le, ← Real.sqrt_eq_rpow,
    show (-L - y₀) ^ 2 + z₀ ^ 2 = (y₀ + L) ^ 2 + z₀ ^ 2 by ring,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  have h2L : (2 : ℝ) * L ≠ 0 := by positivity
  norm_num; field_simp [h2L, hz₀]; ring

/-- Closed-form interval integral identity for `\chi_4` when `0 < L` and `z₀ ≠ 0`. -/
theorem holoInvDist4_eq_integral (L y₀ z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    holoInvDist4 L y₀ z₀ =
      (2 * L)⁻¹ * ∫ y in -L..L, ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-2 : ℤ) := by
  let H : ℝ → ℝ := fun t => (2 * z₀ ^ 2)⁻¹ * ((t - y₀) / ((t - y₀) ^ 2 + z₀ ^ 2))
  let H' : ℝ → ℝ := fun y => (2 * z₀ ^ 2)⁻¹ *
    ((1 * ((y - y₀) ^ 2 + z₀ ^ 2) - (y - y₀) * (2 * (y - y₀))) / ((y - y₀) ^ 2 + z₀ ^ 2) ^ 2)
  have hderiv : ∀ y ∈ Set.uIcc (-L) L, HasDerivAt H (H' y) y := fun y _ =>
    (((hasDerivAt_id y).sub_const y₀).div (hasDerivAt_quadDist y y₀ z₀)
      (quadDist_pos y y₀ z₀ hz₀).ne').const_mul (2 * z₀ ^ 2)⁻¹
  have hintH' : IntervalIntegrable H' MeasureTheory.volume (-L) L :=
    (continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun y =>
      pow_ne_zero 2 (quadDist_pos y y₀ z₀ hz₀).ne')).intervalIntegrable (-L) L
  have hintInv : IntervalIntegrable (fun y : ℝ => ((y - y₀) ^ 2 + z₀ ^ 2)⁻¹)
      MeasureTheory.volume (-L) L := by
    simpa using intervalIntegrable_quadDist_zpow L y₀ z₀ (-1) hz₀
  have hftc : ∫ y in -L..L, H' y = (2 * z₀ ^ 2)⁻¹ *
      ((L - y₀) / ((L - y₀) ^ 2 + z₀ ^ 2) + (L + y₀) / ((L + y₀) ^ 2 + z₀ ^ 2)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintH']
    dsimp [H]; rw [show (-L - y₀) ^ 2 + z₀ ^ 2 = (L + y₀) ^ 2 + z₀ ^ 2 by ring]; ring
  have hint_eq : ∫ y in -L..L, ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-2 : ℤ) =
      (∫ y in -L..L, H' y) + (2 * z₀ ^ 2)⁻¹ * (∫ y in -L..L, ((y - y₀) ^ 2 + z₀ ^ 2)⁻¹) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hintH' (hintInv.const_mul _)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hd := (quadDist_pos y y₀ z₀ hz₀).ne'
    dsimp [H']; rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    field_simp [hd, hz₀]; ring
  rw [holoInvDist4_def, hint_eq, hftc, holoInvDist2_eq_integral L y₀ z₀ hL hz₀]; ring

/-- Closed-form interval integral identity for `\chi_6` when `0 < L` and `z₀ ≠ 0`. -/
theorem holoInvDist6_eq_integral (L y₀ z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    holoInvDist6 L y₀ z₀ =
      (2 * L)⁻¹ * ∫ y in -L..L, ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-3 : ℤ) := by
  let K : ℝ → ℝ := fun t => -(4 * z₀ ^ 4)⁻¹ * ((t - y₀) ^ 3 / ((t - y₀) ^ 2 + z₀ ^ 2) ^ 2)
  let K' : ℝ → ℝ := fun y => -(4 * z₀ ^ 4)⁻¹ *
    ((3 * (y - y₀) ^ 2 * 1 * ((y - y₀) ^ 2 + z₀ ^ 2) ^ 2 -
      (y - y₀) ^ 3 * (2 * ((y - y₀) ^ 2 + z₀ ^ 2) * (2 * (y - y₀)))) /
      (((y - y₀) ^ 2 + z₀ ^ 2) ^ 2) ^ 2)
  have hderiv : ∀ y ∈ Set.uIcc (-L) L, HasDerivAt K (K' y) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => t - y₀) 1 y := by
      simpa using (hasDerivAt_id y).sub_const y₀
    have hK1 : HasDerivAt (fun t : ℝ => (t - y₀) ^ 3) (3 * (y - y₀) ^ 2 * 1) y := by
      convert (h1.mul (h1.mul h1)) using 1
      · ext t; dsimp; ring
      · dsimp; ring
    have hK2 : HasDerivAt (fun t : ℝ => ((t - y₀) ^ 2 + z₀ ^ 2) ^ 2)
        (2 * ((y - y₀) ^ 2 + z₀ ^ 2) * (2 * (y - y₀))) y := by
      convert ((hasDerivAt_quadDist y y₀ z₀).mul (hasDerivAt_quadDist y y₀ z₀)) using 1
      · ext t; dsimp; ring
      · ring
    exact (hK1.div hK2 (pow_ne_zero 2 (quadDist_pos y y₀ z₀ hz₀).ne')).const_mul
      (-(4 * z₀ ^ 4)⁻¹)
  have hintK' : IntervalIntegrable K' MeasureTheory.volume (-L) L :=
    (continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun y =>
      pow_ne_zero 2 (pow_ne_zero 2 (quadDist_pos y y₀ z₀ hz₀).ne'))).intervalIntegrable (-L) L
  have hint2 := intervalIntegrable_quadDist_zpow L y₀ z₀ (-2) hz₀
  have hint1 : IntervalIntegrable (fun y : ℝ => ((y - y₀) ^ 2 + z₀ ^ 2)⁻¹)
      MeasureTheory.volume (-L) L := by
    simpa using intervalIntegrable_quadDist_zpow L y₀ z₀ (-1) hz₀
  have hftc : ∫ y in -L..L, K' y = -(4 * z₀ ^ 4)⁻¹ *
      ((L - y₀) ^ 3 / ((L - y₀) ^ 2 + z₀ ^ 2) ^ 2 +
        (L + y₀) ^ 3 / ((L + y₀) ^ 2 + z₀ ^ 2) ^ 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintK']
    dsimp [K]; rw [show (-L - y₀) ^ 2 + z₀ ^ 2 = (L + y₀) ^ 2 + z₀ ^ 2 by ring]; ring
  have hint_eq : ∫ y in -L..L, ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-3 : ℤ) = (∫ y in -L..L, K' y) +
      (5 / (4 * z₀ ^ 2)) * (∫ y in -L..L, ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-2 : ℤ)) -
      (1 / (4 * z₀ ^ 4)) * (∫ y in -L..L, ((y - y₀) ^ 2 + z₀ ^ 2)⁻¹) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hintK' (hint2.const_mul _),
      ← intervalIntegral.integral_sub (hintK'.add (hint2.const_mul _)) (hint1.const_mul _)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hd := (quadDist_pos y y₀ z₀ hz₀).ne'
    dsimp [K']
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    field_simp [hd, hz₀]; ring
  rw [holoInvDist6_def, hint_eq, hftc, holoInvDist4_eq_integral L y₀ z₀ hL hz₀,
    holoInvDist2_eq_integral L y₀ z₀ hL hz₀]; ring

/-! ### Holographic Quadric Parameters and Ellipsoid Geometry -/

/-- Holographic `yz`-plane drift vector
`\mathfrak{m}_2 = \chi_2^{-1} [-\bar{\chi}_3, \chi_4 z_0]^T`. -/
noncomputable def holoDrift2 (L y₀ z₀ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (holoInvDist2 L y₀ z₀)⁻¹ •
    WithLp.toLp 2 (Fin.cases (-holoSignedOffset L y₀ z₀ 3)
      (fun _ => holoInvDist4 L y₀ z₀ * z₀))

theorem holoDrift2_def (L y₀ z₀ : ℝ) :
    holoDrift2 L y₀ z₀ = (holoInvDist2 L y₀ z₀)⁻¹ •
      WithLp.toLp 2 (Fin.cases (-holoSignedOffset L y₀ z₀ 3)
        (fun _ => holoInvDist4 L y₀ z₀ * z₀)) := rfl

@[simp] theorem holoDrift2_apply (L y₀ z₀ : ℝ) (i : Fin 2) :
    holoDrift2 L y₀ z₀ i = if i = 0 then -holoSignedOffset L y₀ z₀ 3 / holoInvDist2 L y₀ z₀
      else holoInvDist4 L y₀ z₀ * z₀ / holoInvDist2 L y₀ z₀ := by
  rw [holoDrift2_def]
  induction i using Fin.cases with
  | zero => simp [div_eq_inv_mul]
  | succ j =>
    change (holoInvDist2 L y₀ z₀)⁻¹ * (holoInvDist4 L y₀ z₀ * z₀) = _
    simp [div_eq_inv_mul]

/-- Full 3D holographic drift vector `\mathfrak{m} = [0, \mathfrak{m}_2^T]^T`. -/
noncomputable def holoDrift (L y₀ z₀ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Fin.cases (0 : ℝ) (fun j => holoDrift2 L y₀ z₀ j))

theorem holoDrift_def (L y₀ z₀ : ℝ) :
    holoDrift L y₀ z₀ = WithLp.toLp 2 (Fin.cases (0 : ℝ) (fun j => holoDrift2 L y₀ z₀ j)) := rfl

@[simp] theorem holoDrift_apply_zero (L y₀ z₀ : ℝ) : holoDrift L y₀ z₀ 0 = 0 := rfl

@[simp] theorem holoDrift_apply_succ (L y₀ z₀ : ℝ) (j : Fin 2) :
    holoDrift L y₀ z₀ j.succ = holoDrift2 L y₀ z₀ j := rfl

/-- Transverse (`x`-axis) curvature `\gamma_1` in the holographic regime. -/
noncomputable def holoTransverseCurvature (L y₀ z₀ : ℝ) : ℝ :=
  (3 * holoInvDist2 L y₀ z₀ * holoInvDist4 L y₀ z₀ -
    holoSignedOffset L y₀ z₀ 3 ^ 2 - z₀ ^ 2 * holoInvDist4 L y₀ z₀ ^ 2) /
    holoInvDist2 L y₀ z₀ ^ 2

theorem holoTransverseCurvature_def (L y₀ z₀ : ℝ) :
    holoTransverseCurvature L y₀ z₀ =
      (3 * holoInvDist2 L y₀ z₀ * holoInvDist4 L y₀ z₀ -
        holoSignedOffset L y₀ z₀ 3 ^ 2 - z₀ ^ 2 * holoInvDist4 L y₀ z₀ ^ 2) /
        holoInvDist2 L y₀ z₀ ^ 2 := rfl

@[simp] theorem holoTransverseCurvature_zero_left (y₀ z₀ : ℝ) :
    holoTransverseCurvature 0 y₀ z₀ = 0 := by simp [holoTransverseCurvature_def]

@[simp] theorem holoTransverseCurvature_zero_right (L y₀ : ℝ) :
    holoTransverseCurvature L y₀ 0 = 0 := by simp [holoTransverseCurvature_def]

/-- Wavelength-independent `2 × 2` holographic curvature matrix `\mathcal{A}_{\mathrm{holo}}`
on the `yz`-plane. -/
noncomputable def holoPlaneAMatrix (L y₀ z₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let χ₂ := holoInvDist2 L y₀ z₀; let χ₄ := holoInvDist4 L y₀ z₀
  let χ₆ := holoInvDist6 L y₀ z₀; let χb₃ := holoSignedOffset L y₀ z₀ 3
  let χb₅ := holoSignedOffset L y₀ z₀ 5
  Matrix.of fun i j : Fin 2 =>
    if i = 0 then
      if j = 0 then ((3 * χ₆ * z₀ ^ 2 - 2 * χ₄) * χ₂ - χb₃ ^ 2) / χ₂ ^ 2
      else ((3 * χ₂ * χb₅ + χ₄ * χb₃) * z₀) / χ₂ ^ 2
    else
      if j = 0 then ((3 * χ₂ * χb₅ + χ₄ * χb₃) * z₀) / χ₂ ^ 2
      else (χ₂ * χ₄ - z₀ ^ 2 * (χ₄ ^ 2 + 3 * χ₂ * χ₆)) / χ₂ ^ 2

theorem holoPlaneAMatrix_def (L y₀ z₀ : ℝ) :
    holoPlaneAMatrix L y₀ z₀ =
      let χ₂ := holoInvDist2 L y₀ z₀; let χ₄ := holoInvDist4 L y₀ z₀
      let χ₆ := holoInvDist6 L y₀ z₀; let χb₃ := holoSignedOffset L y₀ z₀ 3
      let χb₅ := holoSignedOffset L y₀ z₀ 5
      Matrix.of fun i j : Fin 2 =>
        if i = 0 then
          if j = 0 then ((3 * χ₆ * z₀ ^ 2 - 2 * χ₄) * χ₂ - χb₃ ^ 2) / χ₂ ^ 2
          else ((3 * χ₂ * χb₅ + χ₄ * χb₃) * z₀) / χ₂ ^ 2
        else
          if j = 0 then ((3 * χ₂ * χb₅ + χ₄ * χb₃) * z₀) / χ₂ ^ 2
          else (χ₂ * χ₄ - z₀ ^ 2 * (χ₄ ^ 2 + 3 * χ₂ * χ₆)) / χ₂ ^ 2 := rfl

@[simp] theorem holoPlaneAMatrix_apply (L y₀ z₀ : ℝ) (i j : Fin 2) :
    holoPlaneAMatrix L y₀ z₀ i j =
      let χ₂ := holoInvDist2 L y₀ z₀; let χ₄ := holoInvDist4 L y₀ z₀
      let χ₆ := holoInvDist6 L y₀ z₀; let χb₃ := holoSignedOffset L y₀ z₀ 3
      let χb₅ := holoSignedOffset L y₀ z₀ 5
      if i = 0 then
        if j = 0 then ((3 * χ₆ * z₀ ^ 2 - 2 * χ₄) * χ₂ - χb₃ ^ 2) / χ₂ ^ 2
        else ((3 * χ₂ * χb₅ + χ₄ * χb₃) * z₀) / χ₂ ^ 2
      else
        if j = 0 then ((3 * χ₂ * χb₅ + χ₄ * χb₃) * z₀) / χ₂ ^ 2
        else (χ₂ * χ₄ - z₀ ^ 2 * (χ₄ ^ 2 + 3 * χ₂ * χ₆)) / χ₂ ^ 2 := rfl

theorem holoPlaneAMatrix_isHermitian (L y₀ z₀ : ℝ) :
    (holoPlaneAMatrix L y₀ z₀).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Wavelength-weighted `2 × 2` holographic curvature matrix `\mathcal{B}_{\mathrm{holo}}`
on the `yz`-plane. -/
noncomputable def holoPlaneBMatrix (L y₀ z₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let χ₂ := holoInvDist2 L y₀ z₀; let χ₃ := holoInvDist3 L y₀ z₀
  let χ₄ := holoInvDist4 L y₀ z₀; let χb₂ := holoSignedOffset L y₀ z₀ 2
  let χb₃ := holoSignedOffset L y₀ z₀ 3
  Matrix.of fun i j : Fin 2 =>
    if i = 0 then
      if j = 0 then (χ₂ ^ 2 - z₀ ^ 2 * χ₂ * χ₄ - χb₂ ^ 2) / χ₂ ^ 2
      else ((χb₂ * χ₃ - χ₂ * χb₃) * z₀) / χ₂ ^ 2
    else
      if j = 0 then ((χb₂ * χ₃ - χ₂ * χb₃) * z₀) / χ₂ ^ 2
      else ((χ₂ * χ₄ - χ₃ ^ 2) * z₀ ^ 2) / χ₂ ^ 2

theorem holoPlaneBMatrix_def (L y₀ z₀ : ℝ) :
    holoPlaneBMatrix L y₀ z₀ =
      let χ₂ := holoInvDist2 L y₀ z₀; let χ₃ := holoInvDist3 L y₀ z₀
      let χ₄ := holoInvDist4 L y₀ z₀; let χb₂ := holoSignedOffset L y₀ z₀ 2
      let χb₃ := holoSignedOffset L y₀ z₀ 3
      Matrix.of fun i j : Fin 2 =>
        if i = 0 then
          if j = 0 then (χ₂ ^ 2 - z₀ ^ 2 * χ₂ * χ₄ - χb₂ ^ 2) / χ₂ ^ 2
          else ((χb₂ * χ₃ - χ₂ * χb₃) * z₀) / χ₂ ^ 2
        else
          if j = 0 then ((χb₂ * χ₃ - χ₂ * χb₃) * z₀) / χ₂ ^ 2
          else ((χ₂ * χ₄ - χ₃ ^ 2) * z₀ ^ 2) / χ₂ ^ 2 := rfl

@[simp] theorem holoPlaneBMatrix_apply (L y₀ z₀ : ℝ) (i j : Fin 2) :
    holoPlaneBMatrix L y₀ z₀ i j =
      let χ₂ := holoInvDist2 L y₀ z₀; let χ₃ := holoInvDist3 L y₀ z₀
      let χ₄ := holoInvDist4 L y₀ z₀; let χb₂ := holoSignedOffset L y₀ z₀ 2
      let χb₃ := holoSignedOffset L y₀ z₀ 3
      if i = 0 then
        if j = 0 then (χ₂ ^ 2 - z₀ ^ 2 * χ₂ * χ₄ - χb₂ ^ 2) / χ₂ ^ 2
        else ((χb₂ * χ₃ - χ₂ * χb₃) * z₀) / χ₂ ^ 2
      else
        if j = 0 then ((χb₂ * χ₃ - χ₂ * χb₃) * z₀) / χ₂ ^ 2
        else ((χ₂ * χ₄ - χ₃ ^ 2) * z₀ ^ 2) / χ₂ ^ 2 := rfl

theorem holoPlaneBMatrix_isHermitian (L y₀ z₀ : ℝ) :
    (holoPlaneBMatrix L y₀ z₀).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Total `2 × 2` holographic curvature matrix
`\mathcal{M}_2 = \mathcal{A}_{\mathrm{holo}} + (2\pi / \lambda)^2 \mathcal{B}_{\mathrm{holo}}`
on the `yz`-plane. -/
noncomputable def holoPlaneMatrix (L lam y₀ z₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  holoPlaneAMatrix L y₀ z₀ + (2 * Real.pi / lam) ^ 2 • holoPlaneBMatrix L y₀ z₀

theorem holoPlaneMatrix_def (L lam y₀ z₀ : ℝ) :
    holoPlaneMatrix L lam y₀ z₀ =
      holoPlaneAMatrix L y₀ z₀ + (2 * Real.pi / lam) ^ 2 • holoPlaneBMatrix L y₀ z₀ := rfl

@[simp] theorem holoPlaneMatrix_apply (L lam y₀ z₀ : ℝ) (i j : Fin 2) :
    holoPlaneMatrix L lam y₀ z₀ i j =
      holoPlaneAMatrix L y₀ z₀ i j + (2 * Real.pi / lam) ^ 2 * holoPlaneBMatrix L y₀ z₀ i j :=
  rfl

theorem holoPlaneMatrix_isHermitian (L lam y₀ z₀ : ℝ) :
    (holoPlaneMatrix L lam y₀ z₀).IsHermitian :=
  (holoPlaneAMatrix_isHermitian L y₀ z₀).add
    ((holoPlaneBMatrix_isHermitian L y₀ z₀).smul (IsSelfAdjoint.all _))

/-- Full `3 × 3` block-diagonal holographic quadric matrix
`\mathcal{M} = \mathrm{diag}(\gamma_1, \mathcal{M}_2)`. -/
noncomputable def holoQuadricMatrix (L lam y₀ z₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (Fin.cases (Fin.cases (holoTransverseCurvature L y₀ z₀) (fun _ => 0))
    (fun i => Fin.cases 0 (fun j => holoPlaneMatrix L lam y₀ z₀ i j)))

theorem holoQuadricMatrix_def (L lam y₀ z₀ : ℝ) :
    holoQuadricMatrix L lam y₀ z₀ =
      Matrix.of (Fin.cases (Fin.cases (holoTransverseCurvature L y₀ z₀) (fun _ => 0))
        (fun i => Fin.cases 0 (fun j => holoPlaneMatrix L lam y₀ z₀ i j))) := rfl

@[simp] theorem holoQuadricMatrix_apply_zero_zero (L lam y₀ z₀ : ℝ) :
    holoQuadricMatrix L lam y₀ z₀ 0 0 = holoTransverseCurvature L y₀ z₀ := rfl

@[simp] theorem holoQuadricMatrix_apply_zero_succ (L lam y₀ z₀ : ℝ) (j : Fin 2) :
    holoQuadricMatrix L lam y₀ z₀ 0 j.succ = 0 := rfl

@[simp] theorem holoQuadricMatrix_apply_succ_zero (L lam y₀ z₀ : ℝ) (i : Fin 2) :
    holoQuadricMatrix L lam y₀ z₀ i.succ 0 = 0 := rfl

@[simp] theorem holoQuadricMatrix_apply_succ_succ (L lam y₀ z₀ : ℝ) (i j : Fin 2) :
    holoQuadricMatrix L lam y₀ z₀ i.succ j.succ = holoPlaneMatrix L lam y₀ z₀ i j := rfl

theorem holoQuadricMatrix_isHermitian (L lam y₀ z₀ : ℝ) :
    (holoQuadricMatrix L lam y₀ z₀).IsHermitian := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases
  · simp
  · simp
  · simp
  · simpa using (holoPlaneMatrix_isHermitian L lam y₀ z₀).apply _ _

theorem holoQuadricMatrix_det (L lam y₀ z₀ : ℝ) :
    (holoQuadricMatrix L lam y₀ z₀).det =
      holoTransverseCurvature L y₀ z₀ * (holoPlaneMatrix L lam y₀ z₀).det := by
  have hsub : (holoQuadricMatrix L lam y₀ z₀).submatrix Fin.succ Fin.succ =
      holoPlaneMatrix L lam y₀ z₀ := by ext i j; rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_three, Fin.succAbove_zero, hsub,
    show holoQuadricMatrix L lam y₀ z₀ 0 0 = holoTransverseCurvature L y₀ z₀ from rfl,
    show holoQuadricMatrix L lam y₀ z₀ 0 1 = 0 from rfl,
    show holoQuadricMatrix L lam y₀ z₀ 0 2 = 0 from rfl]
  simp only [Fin.val_zero, pow_zero]
  ring

/-- Holographic ellipsoid level parameter
`\mu = 1 - \kappa + \mathfrak{m}_2^T \mathcal{M}_2^{-1} \mathfrak{m}_2`. -/
noncomputable def holoEllipsoidMu (L lam y₀ z₀ kappa : ℝ) : ℝ :=
  1 - kappa + dotProduct ⇑(holoDrift2 L y₀ z₀)
    (Matrix.mulVec (holoPlaneMatrix L lam y₀ z₀)⁻¹ ⇑(holoDrift2 L y₀ z₀))

theorem holoEllipsoidMu_def (L lam y₀ z₀ kappa : ℝ) :
    holoEllipsoidMu L lam y₀ z₀ kappa = 1 - kappa + dotProduct ⇑(holoDrift2 L y₀ z₀)
      (Matrix.mulVec (holoPlaneMatrix L lam y₀ z₀)⁻¹ ⇑(holoDrift2 L y₀ z₀)) := rfl

@[simp] theorem holoEllipsoidMu_one (L lam y₀ z₀ : ℝ) :
    holoEllipsoidMu L lam y₀ z₀ 1 = dotProduct ⇑(holoDrift2 L y₀ z₀)
      (Matrix.mulVec (holoPlaneMatrix L lam y₀ z₀)⁻¹ ⇑(holoDrift2 L y₀ z₀)) := by
  simp [holoEllipsoidMu_def]

/-- Holographic ellipsoid semi-axes `l_k = \sqrt{\mu / \gamma_k}` for `k \in \mathrm{Fin}\ 3`,
where `\gamma_0 = \gamma_1` and `\gamma_1, \gamma_2` are the eigenvalues of `\mathcal{M}_2`. -/
noncomputable def holoEllipsoidSemiAxis (L lam y₀ z₀ kappa : ℝ) (k : Fin 3) : ℝ :=
  let μ := holoEllipsoidMu L lam y₀ z₀ kappa
  Fin.cases (Real.sqrt (μ / holoTransverseCurvature L y₀ z₀))
    (fun j => Real.sqrt (μ / (holoPlaneMatrix_isHermitian L lam y₀ z₀).eigenvalues j)) k

theorem holoEllipsoidSemiAxis_def (L lam y₀ z₀ kappa : ℝ) (k : Fin 3) :
    holoEllipsoidSemiAxis L lam y₀ z₀ kappa k =
      let μ := holoEllipsoidMu L lam y₀ z₀ kappa
      Fin.cases (Real.sqrt (μ / holoTransverseCurvature L y₀ z₀))
        (fun j => Real.sqrt (μ / (holoPlaneMatrix_isHermitian L lam y₀ z₀).eigenvalues j)) k := rfl

@[simp] theorem holoEllipsoidSemiAxis_zero (L lam y₀ z₀ kappa : ℝ) :
    holoEllipsoidSemiAxis L lam y₀ z₀ kappa 0 =
      Real.sqrt (holoEllipsoidMu L lam y₀ z₀ kappa / holoTransverseCurvature L y₀ z₀) := rfl

@[simp] theorem holoEllipsoidSemiAxis_succ (L lam y₀ z₀ kappa : ℝ) (j : Fin 2) :
    holoEllipsoidSemiAxis L lam y₀ z₀ kappa j.succ =
      Real.sqrt (holoEllipsoidMu L lam y₀ z₀ kappa /
        (holoPlaneMatrix_isHermitian L lam y₀ z₀).eigenvalues j) := rfl

/-- Holographic beamfocusing ellipsoid volume
`\mathcal{V} = \frac{4\pi}{3} \sqrt{\mu^3 / (\gamma_1 \det \mathcal{M}_2)}`. -/
noncomputable def holoEllipsoidVolume (L lam y₀ z₀ kappa : ℝ) : ℝ :=
  (4 * Real.pi / 3) * Real.sqrt (holoEllipsoidMu L lam y₀ z₀ kappa ^ 3 /
    (holoTransverseCurvature L y₀ z₀ * (holoPlaneMatrix L lam y₀ z₀).det))

theorem holoEllipsoidVolume_def (L lam y₀ z₀ kappa : ℝ) :
    holoEllipsoidVolume L lam y₀ z₀ kappa =
      (4 * Real.pi / 3) * Real.sqrt (holoEllipsoidMu L lam y₀ z₀ kappa ^ 3 /
        (holoTransverseCurvature L y₀ z₀ * (holoPlaneMatrix L lam y₀ z₀).det)) := rfl

@[simp] theorem holoEllipsoidVolume_zero_left (lam y₀ z₀ kappa : ℝ) :
    holoEllipsoidVolume 0 lam y₀ z₀ kappa = 0 := by simp [holoEllipsoidVolume_def]

/-! ### Positivity and Cauchy--Schwarz Inequalities -/

private lemma quadDist_le_on_Icc {L y₀ z₀ y : ℝ} (hy : y ∈ Set.Icc (-L) L) :
    (y - y₀) ^ 2 + z₀ ^ 2 ≤ (L + |y₀|) ^ 2 + z₀ ^ 2 := by
  have habs_sub : |y - y₀| ≤ L + |y₀| := by linarith [abs_sub y y₀, abs_le.mpr hy]
  have hsq : (y - y₀) ^ 2 ≤ (L + |y₀|) ^ 2 := by
    rw [← sq_abs (y - y₀)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_sub 2
  linarith

private lemma integral_quadDist_zpow_neg_pos (L y₀ z₀ : ℝ) (n : ℕ)
    (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    0 < ∫ y in -L..L, ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-(n : ℤ)) := by
  let M : ℝ := (L + |y₀|) ^ 2 + z₀ ^ 2
  have hM : 0 < M := by positivity
  have hmono : ∫ _ in -L..L, (M ^ n)⁻¹ ≤
      ∫ y in -L..L, ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-(n : ℤ)) := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (intervalIntegrable_quadDist_zpow L y₀ z₀ (-(n : ℤ)) hz₀) fun y hy => ?_
    rw [zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos (quadDist_pos y y₀ z₀ hz₀) n)
      (pow_le_pow_left₀ (quadDist_pos y y₀ z₀ hz₀).le (quadDist_le_on_Icc hy) n)
  have hconst : ∫ _ in -L..L, (M ^ n)⁻¹ = (2 * L) * (M ^ n)⁻¹ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hpos : 0 < (2 * L) * (M ^ n)⁻¹ := by positivity
  linarith

/-- Strict positivity of `\chi_2` for `0 < L` and `z₀ ≠ 0`. -/
theorem holoInvDist2_pos (L y₀ z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    0 < holoInvDist2 L y₀ z₀ := by
  rw [holoInvDist2_eq_integral L y₀ z₀ hL hz₀]
  have hint := integral_quadDist_zpow_neg_pos L y₀ z₀ 1 hL hz₀
  simp only [Nat.cast_one, Int.reduceNeg, zpow_neg_one] at hint; positivity

/-- Strict positivity of `\chi_4` for `0 < L` and `z₀ ≠ 0`. -/
theorem holoInvDist4_pos (L y₀ z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    0 < holoInvDist4 L y₀ z₀ := by
  rw [holoInvDist4_eq_integral L y₀ z₀ hL hz₀]
  have hint := integral_quadDist_zpow_neg_pos L y₀ z₀ 2 hL hz₀
  simp only [Nat.cast_ofNat] at hint; positivity

/-- Strict positivity of `\chi_6` for `0 < L` and `z₀ ≠ 0`. -/
theorem holoInvDist6_pos (L y₀ z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    0 < holoInvDist6 L y₀ z₀ := by
  rw [holoInvDist6_eq_integral L y₀ z₀ hL hz₀]
  have hint := integral_quadDist_zpow_neg_pos L y₀ z₀ 3 hL hz₀
  simp only [Nat.cast_ofNat] at hint; positivity

private lemma sq_integral_mul_le_integral_sq_mul_integral_sq (a b : ℝ) (hab : a ≤ b)
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ y in a..b, f y * g y) ^ 2 ≤ (∫ y in a..b, f y ^ 2) * (∫ y in a..b, g y ^ 2) := by
  let A : ℝ := ∫ y in a..b, f y ^ 2
  let B : ℝ := ∫ y in a..b, f y * g y
  let C : ℝ := ∫ y in a..b, g y ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun y _ => sq_nonneg (f y)
  have hf2 : IntervalIntegrable (fun y => f y ^ 2) MeasureTheory.volume a b :=
    (hf.pow 2).intervalIntegrable a b
  have hfg : IntervalIntegrable (fun y => f y * g y) MeasureTheory.volume a b :=
    (hf.mul hg).intervalIntegrable a b
  have hg2 : IntervalIntegrable (fun y => g y ^ 2) MeasureTheory.volume a b :=
    (hg.pow 2).intervalIntegrable a b
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    intro t
    have hnonneg : 0 ≤ ∫ y in a..b, (t * f y + g y) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun y _ => sq_nonneg _
    have hexpand : ∫ y in a..b, (t * f y + g y) ^ 2 = t ^ 2 * A + 2 * t * B + C := by
      have hcongr : ∫ y in a..b, (t * f y + g y) ^ 2 =
          ∫ y in a..b, (t ^ 2 * f y ^ 2 + (2 * t * (f y * g y) + g y ^ 2)) :=
        intervalIntegral.integral_congr fun y _ => by ring
      rw [hcongr, intervalIntegral.integral_add (hf2.const_mul _) ((hfg.const_mul _).add hg2),
        intervalIntegral.integral_add (hfg.const_mul _) hg2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    linarith
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hB
      have ht := hquad (-(C + 1) / (2 * B))
      have hcancel : (-(C + 1) / (2 * B)) ^ 2 * A + 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
        rw [hA0]; field_simp [hB]; ring
      linarith
    rw [show ∫ y in a..b, f y ^ 2 = 0 from hA0, show ∫ y in a..b, f y * g y = 0 from hB0]
    norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have ht := hquad (-B / A)
    have hsimp : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at ht
    rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private lemma scaled_sq_integral_mul_le {L : ℝ} (hL : 0 < L)
    {f g F2 G2 FG : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hF2 : ∀ y, f y ^ 2 = F2 y) (hG2 : ∀ y, g y ^ 2 = G2 y) (hFG : ∀ y, f y * g y = FG y) :
    ((2 * L)⁻¹ * ∫ y in -L..L, FG y) ^ 2 ≤
      ((2 * L)⁻¹ * ∫ y in -L..L, F2 y) * ((2 * L)⁻¹ * ∫ y in -L..L, G2 y) := by
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq (-L) L (by linarith) f g hf hg
  simp_rw [hF2, hG2, hFG] at hcs
  calc ((2 * L)⁻¹ * ∫ y in -L..L, FG y) ^ 2
      = (2 * L)⁻¹ ^ 2 * (∫ y in -L..L, FG y) ^ 2 := by ring
    _ ≤ (2 * L)⁻¹ ^ 2 * ((∫ y in -L..L, F2 y) * (∫ y in -L..L, G2 y)) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = ((2 * L)⁻¹ * ∫ y in -L..L, F2 y) * ((2 * L)⁻¹ * ∫ y in -L..L, G2 y) := by ring

/-- Cauchy--Schwarz moment inequality `\chi_3^2 \le \chi_2 \chi_4`. -/
theorem holoInvDist2_mul_holoInvDist4_ge (L y₀ z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    holoInvDist3 L y₀ z₀ ^ 2 ≤ holoInvDist2 L y₀ z₀ * holoInvDist4 L y₀ z₀ := by
  rw [holoInvDist2_eq_integral L y₀ z₀ hL hz₀, holoInvDist3_eq_integral L y₀ z₀ hL hz₀,
    holoInvDist4_eq_integral L y₀ z₀ hL hz₀]
  refine scaled_sq_integral_mul_le hL (continuous_quadDist_rpow y₀ z₀ (-(1 / 2 : ℝ)) hz₀)
    (continuous_quadDist_rpow y₀ z₀ (-1 : ℝ) hz₀) (fun y => ?_) (fun y => ?_) (fun y => ?_)
  · rw [quadDist_rpow_sq y y₀ z₀ _ hz₀, show -(1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]
  · rw [quadDist_rpow_sq y y₀ z₀ _ hz₀, show (-1 : ℝ) * 2 = (-2 : ℤ) by norm_num,
      Real.rpow_intCast]
  · rw [quadDist_rpow_mul y y₀ z₀ _ _ hz₀,
      show -(1 / 2 : ℝ) + (-1 : ℝ) = -(3 / 2 : ℝ) by norm_num]

/-- Cauchy--Schwarz moment inequality `\chi_4^2 \le \chi_2 \chi_6`. -/
theorem holoInvDist2_mul_holoInvDist6_ge (L y₀ z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    holoInvDist4 L y₀ z₀ ^ 2 ≤ holoInvDist2 L y₀ z₀ * holoInvDist6 L y₀ z₀ := by
  rw [holoInvDist2_eq_integral L y₀ z₀ hL hz₀, holoInvDist4_eq_integral L y₀ z₀ hL hz₀,
    holoInvDist6_eq_integral L y₀ z₀ hL hz₀]
  refine scaled_sq_integral_mul_le hL (continuous_quadDist_rpow y₀ z₀ (-(1 / 2 : ℝ)) hz₀)
    (continuous_quadDist_rpow y₀ z₀ (-(3 / 2 : ℝ)) hz₀) (fun y => ?_) (fun y => ?_) (fun y => ?_)
  · rw [quadDist_rpow_sq y y₀ z₀ _ hz₀, show -(1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]
  · rw [quadDist_rpow_sq y y₀ z₀ _ hz₀, show -(3 / 2 : ℝ) * 2 = (-3 : ℤ) by norm_num,
      Real.rpow_intCast]
  · rw [quadDist_rpow_mul y y₀ z₀ _ _ hz₀,
      show -(1 / 2 : ℝ) + -(3 / 2 : ℝ) = (-2 : ℤ) by norm_num, Real.rpow_intCast]

/-- Cauchy--Schwarz moment inequality `\bar{\chi}_3^2 \le \chi_2 (\chi_4 - z_0^2 \chi_6)`. -/
theorem holoInvDist2_mul_sub_ge_holoSignedOffset_sq (L y₀ z₀ : ℝ)
    (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    holoSignedOffset L y₀ z₀ 3 ^ 2 ≤
      holoInvDist2 L y₀ z₀ * (holoInvDist4 L y₀ z₀ - z₀ ^ 2 * holoInvDist6 L y₀ z₀) := by
  rw [holoSignedOffset_eq_integral L y₀ z₀ 3 hL hz₀ (by decide),
    holoInvDist2_eq_integral L y₀ z₀ hL hz₀, holoInvDist4_eq_integral L y₀ z₀ hL hz₀,
    holoInvDist6_eq_integral L y₀ z₀ hL hz₀]
  have hint2 := intervalIntegrable_quadDist_zpow L y₀ z₀ (-2) hz₀
  have hint3 := intervalIntegrable_quadDist_zpow L y₀ z₀ (-3) hz₀
  have hsub : (2 * L)⁻¹ * (∫ y in -L..L, ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-2 : ℤ)) -
      z₀ ^ 2 * ((2 * L)⁻¹ * (∫ y in -L..L, ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-3 : ℤ))) =
      (2 * L)⁻¹ * ∫ y in -L..L, (((y - y₀) ^ 2 + z₀ ^ 2) ^ (-2 : ℤ) -
        z₀ ^ 2 * ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-3 : ℤ)) := by
    rw [intervalIntegral.integral_sub hint2 (hint3.const_mul _),
      intervalIntegral.integral_const_mul]; ring
  rw [hsub]
  refine scaled_sq_integral_mul_le hL
    (f := fun y => ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-(1 / 2 : ℝ)))
    (g := fun y => (y - y₀) * ((y - y₀) ^ 2 + z₀ ^ 2) ^ (-(3 / 2 : ℝ)))
    (continuous_quadDist_rpow y₀ z₀ (-(1 / 2 : ℝ)) hz₀)
    ((continuous_id.sub continuous_const).mul (continuous_quadDist_rpow y₀ z₀ (-(3 / 2 : ℝ)) hz₀))
    (fun y => ?_) (fun y => ?_) (fun y => ?_)
  · rw [quadDist_rpow_sq y y₀ z₀ _ hz₀, show -(1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]
  · have hy := quadDist_pos y y₀ z₀ hz₀
    rw [mul_pow, quadDist_rpow_sq y y₀ z₀ _ hz₀,
      show -(3 / 2 : ℝ) * 2 = (-3 : ℤ) by norm_num, Real.rpow_intCast,
      show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    field_simp [hy.ne']; ring
  · rw [mul_left_comm, quadDist_rpow_mul y y₀ z₀ _ _ hz₀,
      show -(1 / 2 : ℝ) + -(3 / 2 : ℝ) = -((((3 : ℕ) : ℝ) + 1) / 2) by norm_num]

/-- Strict positivity of the transverse curvature `\gamma_1` when `0 < L` and `z₀ ≠ 0`. -/
theorem holoTransverseCurvature_pos (L y₀ z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    0 < holoTransverseCurvature L y₀ z₀ := by
  rw [holoTransverseCurvature_def]
  have h2 := holoInvDist2_pos L y₀ z₀ hL hz₀
  have h4 := holoInvDist4_pos L y₀ z₀ hL hz₀
  have hcs1 := holoInvDist2_mul_holoInvDist6_ge L y₀ z₀ hL hz₀
  have hcs2 := holoInvDist2_mul_sub_ge_holoSignedOffset_sq L y₀ z₀ hL hz₀
  have hz_cs1 := mul_le_mul_of_nonneg_left hcs1 (sq_nonneg z₀)
  have hnum : 2 * holoInvDist2 L y₀ z₀ * holoInvDist4 L y₀ z₀ ≤
      3 * holoInvDist2 L y₀ z₀ * holoInvDist4 L y₀ z₀ -
        holoSignedOffset L y₀ z₀ 3 ^ 2 - z₀ ^ 2 * holoInvDist4 L y₀ z₀ ^ 2 := by linarith
  have h24 : 0 < 2 * holoInvDist2 L y₀ z₀ * holoInvDist4 L y₀ z₀ := by positivity
  exact div_pos (by linarith) (sq_pos_of_pos h2)

/-! ### Dimensionless Parameterization and Scaling Invariance (Remark 2) -/

/-- Dimensionless signed offset moment `\tilde{\bar{\chi}}_k(\varrho, \theta)`. -/
noncomputable def dimlessChiBar (ϱ θ : ℝ) (k : ℕ) : ℝ :=
  ((ϱ ^ 2 + 2 * ϱ * Real.sin θ + 1) ^ (-(((k : ℝ) - 1) / 2)) -
    (ϱ ^ 2 - 2 * ϱ * Real.sin θ + 1) ^ (-(((k : ℝ) - 1) / 2))) /
    (2 * ϱ * ((k : ℝ) - 1))

theorem dimlessChiBar_def (ϱ θ : ℝ) (k : ℕ) :
    dimlessChiBar ϱ θ k = ((ϱ ^ 2 + 2 * ϱ * Real.sin θ + 1) ^ (-(((k : ℝ) - 1) / 2)) -
      (ϱ ^ 2 - 2 * ϱ * Real.sin θ + 1) ^ (-(((k : ℝ) - 1) / 2))) /
      (2 * ϱ * ((k : ℝ) - 1)) := rfl

@[simp] theorem dimlessChiBar_zero_left (θ : ℝ) (k : ℕ) : dimlessChiBar 0 θ k = 0 := by
  simp [dimlessChiBar_def]

@[simp] theorem dimlessChiBar_broadside (ϱ : ℝ) (k : ℕ) : dimlessChiBar ϱ 0 k = 0 := by
  simp [dimlessChiBar_def]

@[simp] theorem dimlessChiBar_one (ϱ θ : ℝ) : dimlessChiBar ϱ θ 1 = 0 := by
  simp [dimlessChiBar_def]

/-- Dimensionless second inverse-distance moment `\tilde{\chi}_2(\varrho, \theta) = D^2 \chi_2`. -/
noncomputable def dimlessChi2 (ϱ θ : ℝ) : ℝ :=
  (2 * ϱ * Real.cos θ)⁻¹ *
    (Real.arctan ((ϱ - Real.sin θ) / Real.cos θ) +
      Real.arctan ((ϱ + Real.sin θ) / Real.cos θ))

theorem dimlessChi2_def (ϱ θ : ℝ) :
    dimlessChi2 ϱ θ = (2 * ϱ * Real.cos θ)⁻¹ *
      (Real.arctan ((ϱ - Real.sin θ) / Real.cos θ) +
        Real.arctan ((ϱ + Real.sin θ) / Real.cos θ)) := rfl

@[simp] theorem dimlessChi2_zero_left (θ : ℝ) : dimlessChi2 0 θ = 0 := by simp [dimlessChi2_def]

/-- Dimensionless third inverse-distance moment `\tilde{\chi}_3(\varrho, \theta) = D^3 \chi_3`. -/
noncomputable def dimlessChi3 (ϱ θ : ℝ) : ℝ :=
  (2 * ϱ * Real.cos θ ^ 2)⁻¹ *
    ((ϱ - Real.sin θ) / Real.sqrt (ϱ ^ 2 - 2 * ϱ * Real.sin θ + 1) +
      (ϱ + Real.sin θ) / Real.sqrt (ϱ ^ 2 + 2 * ϱ * Real.sin θ + 1))

theorem dimlessChi3_def (ϱ θ : ℝ) :
    dimlessChi3 ϱ θ = (2 * ϱ * Real.cos θ ^ 2)⁻¹ *
      ((ϱ - Real.sin θ) / Real.sqrt (ϱ ^ 2 - 2 * ϱ * Real.sin θ + 1) +
        (ϱ + Real.sin θ) / Real.sqrt (ϱ ^ 2 + 2 * ϱ * Real.sin θ + 1)) := rfl

@[simp] theorem dimlessChi3_zero_left (θ : ℝ) : dimlessChi3 0 θ = 0 := by simp [dimlessChi3_def]

/-- Dimensionless fourth inverse-distance moment `\tilde{\chi}_4(\varrho, \theta) = D^4 \chi_4`. -/
noncomputable def dimlessChi4 (ϱ θ : ℝ) : ℝ :=
  (4 * ϱ * Real.cos θ ^ 2)⁻¹ *
    ((ϱ - Real.sin θ) / (ϱ ^ 2 - 2 * ϱ * Real.sin θ + 1) +
      (ϱ + Real.sin θ) / (ϱ ^ 2 + 2 * ϱ * Real.sin θ + 1)) +
    dimlessChi2 ϱ θ / (2 * Real.cos θ ^ 2)

theorem dimlessChi4_def (ϱ θ : ℝ) :
    dimlessChi4 ϱ θ = (4 * ϱ * Real.cos θ ^ 2)⁻¹ *
      ((ϱ - Real.sin θ) / (ϱ ^ 2 - 2 * ϱ * Real.sin θ + 1) +
        (ϱ + Real.sin θ) / (ϱ ^ 2 + 2 * ϱ * Real.sin θ + 1)) +
      dimlessChi2 ϱ θ / (2 * Real.cos θ ^ 2) := rfl

@[simp] theorem dimlessChi4_zero_left (θ : ℝ) : dimlessChi4 0 θ = 0 := by simp [dimlessChi4_def]

/-- Dimensionless sixth inverse-distance moment `\tilde{\chi}_6(\varrho, \theta) = D^6 \chi_6`. -/
noncomputable def dimlessChi6 (ϱ θ : ℝ) : ℝ :=
  -(8 * ϱ * Real.cos θ ^ 4)⁻¹ *
    ((ϱ - Real.sin θ) ^ 3 / (ϱ ^ 2 - 2 * ϱ * Real.sin θ + 1) ^ 2 +
      (ϱ + Real.sin θ) ^ 3 / (ϱ ^ 2 + 2 * ϱ * Real.sin θ + 1) ^ 2) +
    5 * dimlessChi4 ϱ θ / (4 * Real.cos θ ^ 2) - dimlessChi2 ϱ θ / (4 * Real.cos θ ^ 4)

theorem dimlessChi6_def (ϱ θ : ℝ) :
    dimlessChi6 ϱ θ = -(8 * ϱ * Real.cos θ ^ 4)⁻¹ *
      ((ϱ - Real.sin θ) ^ 3 / (ϱ ^ 2 - 2 * ϱ * Real.sin θ + 1) ^ 2 +
        (ϱ + Real.sin θ) ^ 3 / (ϱ ^ 2 + 2 * ϱ * Real.sin θ + 1) ^ 2) +
      5 * dimlessChi4 ϱ θ / (4 * Real.cos θ ^ 2) - dimlessChi2 ϱ θ / (4 * Real.cos θ ^ 4) := rfl

@[simp] theorem dimlessChi6_zero_left (θ : ℝ) : dimlessChi6 0 θ = 0 := by simp [dimlessChi6_def]

/-- Dimensionless transverse curvature `\tilde{\gamma}_1(\varrho, \theta) = D^2 \gamma_1`. -/
noncomputable def dimlessGamma1 (ϱ θ : ℝ) : ℝ :=
  (3 * dimlessChi2 ϱ θ * dimlessChi4 ϱ θ -
    dimlessChiBar ϱ θ 3 ^ 2 - Real.cos θ ^ 2 * dimlessChi4 ϱ θ ^ 2) / dimlessChi2 ϱ θ ^ 2

theorem dimlessGamma1_def (ϱ θ : ℝ) :
    dimlessGamma1 ϱ θ = (3 * dimlessChi2 ϱ θ * dimlessChi4 ϱ θ -
      dimlessChiBar ϱ θ 3 ^ 2 - Real.cos θ ^ 2 * dimlessChi4 ϱ θ ^ 2) /
      dimlessChi2 ϱ θ ^ 2 := rfl

@[simp] theorem dimlessGamma1_zero_left (θ : ℝ) : dimlessGamma1 0 θ = 0 := by
  simp [dimlessGamma1_def]

/-- Dimensionless `yz`-plane drift vector
`\tilde{\mathfrak{m}}_2(\varrho, \theta) = D \mathfrak{m}_2`. -/
noncomputable def dimlessDrift2 (ϱ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (dimlessChi2 ϱ θ)⁻¹ •
    WithLp.toLp 2 (Fin.cases (-dimlessChiBar ϱ θ 3) (fun _ => dimlessChi4 ϱ θ * Real.cos θ))

theorem dimlessDrift2_def (ϱ θ : ℝ) :
    dimlessDrift2 ϱ θ = (dimlessChi2 ϱ θ)⁻¹ •
      WithLp.toLp 2 (Fin.cases (-dimlessChiBar ϱ θ 3)
        (fun _ => dimlessChi4 ϱ θ * Real.cos θ)) := rfl

@[simp] theorem dimlessDrift2_apply (ϱ θ : ℝ) (i : Fin 2) :
    dimlessDrift2 ϱ θ i = if i = 0 then -dimlessChiBar ϱ θ 3 / dimlessChi2 ϱ θ
      else dimlessChi4 ϱ θ * Real.cos θ / dimlessChi2 ϱ θ := by
  rw [dimlessDrift2_def]
  induction i using Fin.cases with
  | zero => simp [div_eq_inv_mul]
  | succ j =>
    change (dimlessChi2 ϱ θ)⁻¹ * (dimlessChi4 ϱ θ * Real.cos θ) = _
    simp [div_eq_inv_mul]

/-- Dimensionless `2 × 2` holographic curvature matrix
`\tilde{\mathcal{M}}_2(\varrho, \theta, L/\lambda) = D^2 \mathcal{M}_2`. -/
noncomputable def dimlessPlaneMatrix (ϱ θ ratioLam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let χ₂ := dimlessChi2 ϱ θ; let χ₃ := dimlessChi3 ϱ θ
  let χ₄ := dimlessChi4 ϱ θ; let χ₆ := dimlessChi6 ϱ θ
  let χb₂ := dimlessChiBar ϱ θ 2; let χb₃ := dimlessChiBar ϱ θ 3
  let χb₅ := dimlessChiBar ϱ θ 5; let c := Real.cos θ
  let w := (2 * Real.pi * ratioLam / ϱ) ^ 2
  Matrix.of fun i j : Fin 2 =>
    if i = 0 then
      if j = 0 then ((3 * χ₆ * c ^ 2 - 2 * χ₄) * χ₂ - χb₃ ^ 2) / χ₂ ^ 2 +
        w * ((χ₂ ^ 2 - c ^ 2 * χ₂ * χ₄ - χb₂ ^ 2) / χ₂ ^ 2)
      else ((3 * χ₂ * χb₅ + χ₄ * χb₃) * c) / χ₂ ^ 2 +
        w * (((χb₂ * χ₃ - χ₂ * χb₃) * c) / χ₂ ^ 2)
    else
      if j = 0 then ((3 * χ₂ * χb₅ + χ₄ * χb₃) * c) / χ₂ ^ 2 +
        w * (((χb₂ * χ₃ - χ₂ * χb₃) * c) / χ₂ ^ 2)
      else (χ₂ * χ₄ - c ^ 2 * (χ₄ ^ 2 + 3 * χ₂ * χ₆)) / χ₂ ^ 2 +
        w * (((χ₂ * χ₄ - χ₃ ^ 2) * c ^ 2) / χ₂ ^ 2)

theorem dimlessPlaneMatrix_def (ϱ θ ratioLam : ℝ) :
    dimlessPlaneMatrix ϱ θ ratioLam =
      let χ₂ := dimlessChi2 ϱ θ; let χ₃ := dimlessChi3 ϱ θ
      let χ₄ := dimlessChi4 ϱ θ; let χ₆ := dimlessChi6 ϱ θ
      let χb₂ := dimlessChiBar ϱ θ 2; let χb₃ := dimlessChiBar ϱ θ 3
      let χb₅ := dimlessChiBar ϱ θ 5; let c := Real.cos θ
      let w := (2 * Real.pi * ratioLam / ϱ) ^ 2
      Matrix.of fun i j : Fin 2 =>
        if i = 0 then
          if j = 0 then ((3 * χ₆ * c ^ 2 - 2 * χ₄) * χ₂ - χb₃ ^ 2) / χ₂ ^ 2 +
            w * ((χ₂ ^ 2 - c ^ 2 * χ₂ * χ₄ - χb₂ ^ 2) / χ₂ ^ 2)
          else ((3 * χ₂ * χb₅ + χ₄ * χb₃) * c) / χ₂ ^ 2 +
            w * (((χb₂ * χ₃ - χ₂ * χb₃) * c) / χ₂ ^ 2)
        else
          if j = 0 then ((3 * χ₂ * χb₅ + χ₄ * χb₃) * c) / χ₂ ^ 2 +
            w * (((χb₂ * χ₃ - χ₂ * χb₃) * c) / χ₂ ^ 2)
          else (χ₂ * χ₄ - c ^ 2 * (χ₄ ^ 2 + 3 * χ₂ * χ₆)) / χ₂ ^ 2 +
            w * (((χ₂ * χ₄ - χ₃ ^ 2) * c ^ 2) / χ₂ ^ 2) := rfl

@[simp] theorem dimlessPlaneMatrix_apply (ϱ θ ratioLam : ℝ) (i j : Fin 2) :
    dimlessPlaneMatrix ϱ θ ratioLam i j =
      let χ₂ := dimlessChi2 ϱ θ; let χ₃ := dimlessChi3 ϱ θ
      let χ₄ := dimlessChi4 ϱ θ; let χ₆ := dimlessChi6 ϱ θ
      let χb₂ := dimlessChiBar ϱ θ 2; let χb₃ := dimlessChiBar ϱ θ 3
      let χb₅ := dimlessChiBar ϱ θ 5; let c := Real.cos θ
      let w := (2 * Real.pi * ratioLam / ϱ) ^ 2
      if i = 0 then
        if j = 0 then ((3 * χ₆ * c ^ 2 - 2 * χ₄) * χ₂ - χb₃ ^ 2) / χ₂ ^ 2 +
          w * ((χ₂ ^ 2 - c ^ 2 * χ₂ * χ₄ - χb₂ ^ 2) / χ₂ ^ 2)
        else ((3 * χ₂ * χb₅ + χ₄ * χb₃) * c) / χ₂ ^ 2 +
          w * (((χb₂ * χ₃ - χ₂ * χb₃) * c) / χ₂ ^ 2)
      else
        if j = 0 then ((3 * χ₂ * χb₅ + χ₄ * χb₃) * c) / χ₂ ^ 2 +
          w * (((χb₂ * χ₃ - χ₂ * χb₃) * c) / χ₂ ^ 2)
        else (χ₂ * χ₄ - c ^ 2 * (χ₄ ^ 2 + 3 * χ₂ * χ₆)) / χ₂ ^ 2 +
          w * (((χ₂ * χ₄ - χ₃ ^ 2) * c ^ 2) / χ₂ ^ 2) := rfl

theorem dimlessPlaneMatrix_isHermitian (ϱ θ ratioLam : ℝ) :
    (dimlessPlaneMatrix ϱ θ ratioLam).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Dimensionless ellipsoid level parameter
`\tilde{\mu}(\varrho, \theta, L/\lambda, \kappa)`. -/
noncomputable def dimlessEllipsoidMu (ϱ θ ratioLam kappa : ℝ) : ℝ :=
  1 - kappa + dotProduct ⇑(dimlessDrift2 ϱ θ)
    (Matrix.mulVec (dimlessPlaneMatrix ϱ θ ratioLam)⁻¹ ⇑(dimlessDrift2 ϱ θ))

theorem dimlessEllipsoidMu_def (ϱ θ ratioLam kappa : ℝ) :
    dimlessEllipsoidMu ϱ θ ratioLam kappa = 1 - kappa + dotProduct ⇑(dimlessDrift2 ϱ θ)
      (Matrix.mulVec (dimlessPlaneMatrix ϱ θ ratioLam)⁻¹ ⇑(dimlessDrift2 ϱ θ)) := rfl

@[simp] theorem dimlessEllipsoidMu_one (ϱ θ ratioLam : ℝ) :
    dimlessEllipsoidMu ϱ θ ratioLam 1 = dotProduct ⇑(dimlessDrift2 ϱ θ)
      (Matrix.mulVec (dimlessPlaneMatrix ϱ θ ratioLam)⁻¹ ⇑(dimlessDrift2 ϱ θ)) := by
  simp [dimlessEllipsoidMu_def]

/-- Dimensionless ellipsoid semi-axes `l_k / D` for `k \in \mathrm{Fin}\ 3`. -/
noncomputable def dimlessEllipsoidSemiAxis (ϱ θ ratioLam kappa : ℝ) (k : Fin 3) : ℝ :=
  let μ := dimlessEllipsoidMu ϱ θ ratioLam kappa
  Fin.cases (Real.sqrt (μ / dimlessGamma1 ϱ θ))
    (fun j => Real.sqrt (μ / (dimlessPlaneMatrix_isHermitian ϱ θ ratioLam).eigenvalues j)) k

theorem dimlessEllipsoidSemiAxis_def (ϱ θ ratioLam kappa : ℝ) (k : Fin 3) :
    dimlessEllipsoidSemiAxis ϱ θ ratioLam kappa k =
      let μ := dimlessEllipsoidMu ϱ θ ratioLam kappa
      Fin.cases (Real.sqrt (μ / dimlessGamma1 ϱ θ))
        (fun j => Real.sqrt (μ / (dimlessPlaneMatrix_isHermitian ϱ θ ratioLam).eigenvalues j))
        k := rfl

@[simp] theorem dimlessEllipsoidSemiAxis_zero (ϱ θ ratioLam kappa : ℝ) :
    dimlessEllipsoidSemiAxis ϱ θ ratioLam kappa 0 =
      Real.sqrt (dimlessEllipsoidMu ϱ θ ratioLam kappa / dimlessGamma1 ϱ θ) := rfl

@[simp] theorem dimlessEllipsoidSemiAxis_succ (ϱ θ ratioLam kappa : ℝ) (j : Fin 2) :
    dimlessEllipsoidSemiAxis ϱ θ ratioLam kappa j.succ =
      Real.sqrt (dimlessEllipsoidMu ϱ θ ratioLam kappa /
        (dimlessPlaneMatrix_isHermitian ϱ θ ratioLam).eigenvalues j) := rfl

/-- Dimensionless ellipsoid volume
`\tilde{\mathcal{V}}(\varrho, \theta, L/\lambda, \kappa) = \mathcal{V} / D^3`. -/
noncomputable def dimlessEllipsoidVolume (ϱ θ ratioLam kappa : ℝ) : ℝ :=
  (4 * Real.pi / 3) * Real.sqrt (dimlessEllipsoidMu ϱ θ ratioLam kappa ^ 3 /
    (dimlessGamma1 ϱ θ * (dimlessPlaneMatrix ϱ θ ratioLam).det))

theorem dimlessEllipsoidVolume_def (ϱ θ ratioLam kappa : ℝ) :
    dimlessEllipsoidVolume ϱ θ ratioLam kappa =
      (4 * Real.pi / 3) * Real.sqrt (dimlessEllipsoidMu ϱ θ ratioLam kappa ^ 3 /
        (dimlessGamma1 ϱ θ * (dimlessPlaneMatrix ϱ θ ratioLam).det)) := rfl

@[simp] theorem dimlessEllipsoidVolume_zero_left (θ ratioLam kappa : ℝ) :
    dimlessEllipsoidVolume 0 θ ratioLam kappa = 0 := by simp [dimlessEllipsoidVolume_def]

/-! ### Dimensionless Bridge and Scaling Theorems -/

private lemma trig_quad_plus (ϱ θ : ℝ) :
    (ϱ + Real.sin θ) ^ 2 + Real.cos θ ^ 2 = ϱ ^ 2 + 2 * ϱ * Real.sin θ + 1 := by
  linear_combination Real.sin_sq_add_cos_sq θ

private lemma trig_quad_minus (ϱ θ : ℝ) :
    (ϱ - Real.sin θ) ^ 2 + Real.cos θ ^ 2 = ϱ ^ 2 - 2 * ϱ * Real.sin θ + 1 := by
  linear_combination Real.sin_sq_add_cos_sq θ

private lemma trig_quad_plus_comm (ϱ θ : ℝ) :
    (Real.sin θ + ϱ) ^ 2 + Real.cos θ ^ 2 = ϱ ^ 2 + 2 * ϱ * Real.sin θ + 1 := by
  linear_combination Real.sin_sq_add_cos_sq θ

private lemma dimlessChiBar_eq_holo (ϱ θ : ℝ) (k : ℕ) :
    dimlessChiBar ϱ θ k = holoSignedOffset ϱ (Real.sin θ) (Real.cos θ) k := by
  rw [dimlessChiBar_def, holoSignedOffset_def, trig_quad_plus, trig_quad_minus]

private lemma dimlessChi2_eq_holo (ϱ θ : ℝ) :
    dimlessChi2 ϱ θ = holoInvDist2 ϱ (Real.sin θ) (Real.cos θ) := rfl

private lemma dimlessChi3_eq_holo (ϱ θ : ℝ) :
    dimlessChi3 ϱ θ = holoInvDist3 ϱ (Real.sin θ) (Real.cos θ) := by
  rw [dimlessChi3_def, holoInvDist3_def, trig_quad_minus, trig_quad_plus_comm]

private lemma dimlessChi4_eq_holo (ϱ θ : ℝ) :
    dimlessChi4 ϱ θ = holoInvDist4 ϱ (Real.sin θ) (Real.cos θ) := by
  rw [dimlessChi4_def, holoInvDist4_def, trig_quad_minus, trig_quad_plus, dimlessChi2_eq_holo]

private lemma dimlessChi6_eq_holo (ϱ θ : ℝ) :
    dimlessChi6 ϱ θ = holoInvDist6 ϱ (Real.sin θ) (Real.cos θ) := by
  rw [dimlessChi6_def, holoInvDist6_def, trig_quad_minus, trig_quad_plus,
    dimlessChi4_eq_holo, dimlessChi2_eq_holo]

private lemma dimlessGamma1_eq_holo (ϱ θ : ℝ) :
    dimlessGamma1 ϱ θ = holoTransverseCurvature ϱ (Real.sin θ) (Real.cos θ) := by
  rw [dimlessGamma1_def, holoTransverseCurvature_def, dimlessChi2_eq_holo,
    dimlessChi4_eq_holo, dimlessChiBar_eq_holo]

private lemma dimlessDrift2_eq_holo (ϱ θ : ℝ) :
    dimlessDrift2 ϱ θ = holoDrift2 ϱ (Real.sin θ) (Real.cos θ) := by
  ext i; simp [dimlessChiBar_eq_holo, dimlessChi2_eq_holo, dimlessChi4_eq_holo]

private lemma dimlessPlaneMatrix_eq_holo (ϱ θ ratioLam : ℝ) :
    dimlessPlaneMatrix ϱ θ ratioLam =
      holoPlaneMatrix ϱ (ϱ / ratioLam) (Real.sin θ) (Real.cos θ) := by
  ext i j
  have hpi : 2 * Real.pi / (ϱ / ratioLam) = 2 * Real.pi * ratioLam / ϱ := by
    rw [div_div_eq_mul_div, mul_assoc]
  simp only [dimlessPlaneMatrix_apply, holoPlaneMatrix_apply, holoPlaneAMatrix_apply,
    holoPlaneBMatrix_apply, dimlessChi2_eq_holo, dimlessChi3_eq_holo, dimlessChi4_eq_holo,
    dimlessChi6_eq_holo, dimlessChiBar_eq_holo, hpi]
  split_ifs <;> rfl

private lemma holoSignedOffset_smul {D : ℝ} (hD : 0 < D) (L y₀ z₀ : ℝ) (k : ℕ) :
    holoSignedOffset (D * L) (D * y₀) (D * z₀) k =
      D ^ (-(k : ℝ)) * holoSignedOffset L y₀ z₀ k := by
  rw [holoSignedOffset_def, holoSignedOffset_def,
    show (D * L + D * y₀) ^ 2 + (D * z₀) ^ 2 = D ^ 2 * ((L + y₀) ^ 2 + z₀ ^ 2) by ring,
    show (D * L - D * y₀) ^ 2 + (D * z₀) ^ 2 = D ^ 2 * ((L - y₀) ^ 2 + z₀ ^ 2) by ring,
    Real.mul_rpow (sq_nonneg D) (by positivity), Real.mul_rpow (sq_nonneg D) (by positivity)]
  have hDrpow : (D ^ 2) ^ (-(((k : ℝ) - 1) / 2)) = D * D ^ (-(k : ℝ)) := by
    rw [← Real.rpow_natCast D 2, ← Real.rpow_mul hD.le,
      show ((2 : ℕ) : ℝ) * -(((k : ℝ) - 1) / 2) = 1 + -(k : ℝ) by norm_num; ring,
      Real.rpow_add hD, Real.rpow_one]
  rw [hDrpow]; field_simp [hD.ne']

private lemma holoInvDist2_smul {D : ℝ} (hD : 0 < D) (L y₀ z₀ : ℝ) :
    holoInvDist2 (D * L) (D * y₀) (D * z₀) = D ^ (-2 : ℤ) * holoInvDist2 L y₀ z₀ := by
  rw [holoInvDist2_def, holoInvDist2_def,
    show (D * L - D * y₀) / (D * z₀) = (L - y₀) / z₀ by
      rw [← mul_sub, mul_div_mul_left _ _ hD.ne'],
    show (D * L + D * y₀) / (D * z₀) = (L + y₀) / z₀ by
      rw [← mul_add, mul_div_mul_left _ _ hD.ne']]
  norm_num; ring

private lemma holoInvDist3_smul {D : ℝ} (hD : 0 < D) (L y₀ z₀ : ℝ) :
    holoInvDist3 (D * L) (D * y₀) (D * z₀) = D ^ (-3 : ℤ) * holoInvDist3 L y₀ z₀ := by
  rw [holoInvDist3_def, holoInvDist3_def]
  have hs1 : Real.sqrt ((D * L - D * y₀) ^ 2 + (D * z₀) ^ 2) =
      D * Real.sqrt ((L - y₀) ^ 2 + z₀ ^ 2) := by
    rw [show (D * L - D * y₀) ^ 2 + (D * z₀) ^ 2 = D ^ 2 * ((L - y₀) ^ 2 + z₀ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD.le]
  have hs2 : Real.sqrt ((D * y₀ + D * L) ^ 2 + (D * z₀) ^ 2) =
      D * Real.sqrt ((y₀ + L) ^ 2 + z₀ ^ 2) := by
    rw [show (D * y₀ + D * L) ^ 2 + (D * z₀) ^ 2 = D ^ 2 * ((y₀ + L) ^ 2 + z₀ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD.le]
  rw [hs1, hs2, ← mul_sub, ← mul_add, mul_div_mul_left _ _ hD.ne', mul_div_mul_left _ _ hD.ne']
  norm_num; ring

private lemma quadDist_frac_smul {D : ℝ} (hD : 0 < D) (a b : ℝ) (m n : ℕ) :
    (D * a) ^ m / ((D * a) ^ 2 + (D * b) ^ 2) ^ n =
      D ^ ((m : ℤ) - 2 * n) * (a ^ m / (a ^ 2 + b ^ 2) ^ n) := by
  have hsq : ((D * a) ^ 2 + (D * b) ^ 2) ^ n = D ^ (2 * n) * (a ^ 2 + b ^ 2) ^ n := by
    rw [show (D * a) ^ 2 + (D * b) ^ 2 = D ^ 2 * (a ^ 2 + b ^ 2) by ring, mul_pow, ← pow_mul]
  rw [mul_pow, hsq, zpow_sub₀ hD.ne', zpow_natCast,
    show (2 : ℤ) * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  ring

private lemma holoInvDist4_smul {D : ℝ} (hD : 0 < D) (L y₀ z₀ : ℝ) :
    holoInvDist4 (D * L) (D * y₀) (D * z₀) = D ^ (-4 : ℤ) * holoInvDist4 L y₀ z₀ := by
  rw [holoInvDist4_def, holoInvDist4_def, holoInvDist2_smul hD]
  have h1 := quadDist_frac_smul hD (L - y₀) z₀ 1 1
  have h2 := quadDist_frac_smul hD (L + y₀) z₀ 1 1
  simp only [mul_sub, mul_add, pow_one] at h1 h2
  rw [h1, h2]; norm_num; ring

private lemma holoInvDist6_smul {D : ℝ} (hD : 0 < D) (L y₀ z₀ : ℝ) :
    holoInvDist6 (D * L) (D * y₀) (D * z₀) = D ^ (-6 : ℤ) * holoInvDist6 L y₀ z₀ := by
  rw [holoInvDist6_def, holoInvDist6_def, holoInvDist4_smul hD, holoInvDist2_smul hD]
  have h1 := quadDist_frac_smul hD (L - y₀) z₀ 3 2
  have h2 := quadDist_frac_smul hD (L + y₀) z₀ 3 2
  simp only [mul_sub, mul_add] at h1 h2
  rw [h1, h2]; norm_num; ring

private lemma pow_mul_zpow_neg_cancel {D : ℝ} (hD : 0 < D) (n : ℕ) (x : ℝ) :
    D ^ n * (D ^ (-(n : ℤ)) * x) = x := by
  rw [zpow_neg, zpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hD.ne'), one_mul]

/-- Remark 2 scaling for `\bar{\chi}_k`:
`D^k \bar{\chi}_k = \tilde{\bar{\chi}}_k(\varrho, \theta)`. -/
theorem dimlessChiBar_eq (L D y₀ z₀ ϱ θ : ℝ) (k : ℕ)
    (hD : 0 < D) (hy₀ : y₀ = D * Real.sin θ) (hz₀ : z₀ = D * Real.cos θ) (hϱ : ϱ = L / D) :
    D ^ k * holoSignedOffset L y₀ z₀ k = dimlessChiBar ϱ θ k := by
  have hL : L = D * ϱ := by rw [hϱ]; field_simp [hD.ne']
  rw [hL, hy₀, hz₀, holoSignedOffset_smul hD, dimlessChiBar_eq_holo, ← Real.rpow_natCast D k,
    ← mul_assoc, ← Real.rpow_add hD, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Remark 2 scaling for `\chi_2`: `D^2 \chi_2 = \tilde{\chi}_2(\varrho, \theta)`. -/
theorem dimlessChi2_eq (L D y₀ z₀ ϱ θ : ℝ)
    (hD : 0 < D) (hy₀ : y₀ = D * Real.sin θ) (hz₀ : z₀ = D * Real.cos θ) (hϱ : ϱ = L / D) :
    D ^ 2 * holoInvDist2 L y₀ z₀ = dimlessChi2 ϱ θ := by
  have hL : L = D * ϱ := by rw [hϱ]; field_simp [hD.ne']
  rw [hL, hy₀, hz₀, holoInvDist2_smul hD, dimlessChi2_eq_holo]
  exact pow_mul_zpow_neg_cancel hD 2 _

/-- Remark 2 scaling for `\chi_3`: `D^3 \chi_3 = \tilde{\chi}_3(\varrho, \theta)`. -/
theorem dimlessChi3_eq (L D y₀ z₀ ϱ θ : ℝ)
    (hD : 0 < D) (hy₀ : y₀ = D * Real.sin θ) (hz₀ : z₀ = D * Real.cos θ) (hϱ : ϱ = L / D) :
    D ^ 3 * holoInvDist3 L y₀ z₀ = dimlessChi3 ϱ θ := by
  have hL : L = D * ϱ := by rw [hϱ]; field_simp [hD.ne']
  rw [hL, hy₀, hz₀, holoInvDist3_smul hD, dimlessChi3_eq_holo]
  exact pow_mul_zpow_neg_cancel hD 3 _

/-- Remark 2 scaling for `\chi_4`: `D^4 \chi_4 = \tilde{\chi}_4(\varrho, \theta)`. -/
theorem dimlessChi4_eq (L D y₀ z₀ ϱ θ : ℝ)
    (hD : 0 < D) (hy₀ : y₀ = D * Real.sin θ) (hz₀ : z₀ = D * Real.cos θ) (hϱ : ϱ = L / D) :
    D ^ 4 * holoInvDist4 L y₀ z₀ = dimlessChi4 ϱ θ := by
  have hL : L = D * ϱ := by rw [hϱ]; field_simp [hD.ne']
  rw [hL, hy₀, hz₀, holoInvDist4_smul hD, dimlessChi4_eq_holo]
  exact pow_mul_zpow_neg_cancel hD 4 _

/-- Remark 2 scaling for `\chi_6`: `D^6 \chi_6 = \tilde{\chi}_6(\varrho, \theta)`. -/
theorem dimlessChi6_eq (L D y₀ z₀ ϱ θ : ℝ)
    (hD : 0 < D) (hy₀ : y₀ = D * Real.sin θ) (hz₀ : z₀ = D * Real.cos θ) (hϱ : ϱ = L / D) :
    D ^ 6 * holoInvDist6 L y₀ z₀ = dimlessChi6 ϱ θ := by
  have hL : L = D * ϱ := by rw [hϱ]; field_simp [hD.ne']
  rw [hL, hy₀, hz₀, holoInvDist6_smul hD, dimlessChi6_eq_holo]
  exact pow_mul_zpow_neg_cancel hD 6 _

/-- Remark 2 scaling for `\gamma_1`: `D^2 \gamma_1 = \tilde{\gamma}_1(\varrho, \theta)`. -/
theorem dimlessGamma1_eq (L D y₀ z₀ ϱ θ : ℝ)
    (hD : 0 < D) (hy₀ : y₀ = D * Real.sin θ) (hz₀ : z₀ = D * Real.cos θ) (hϱ : ϱ = L / D) :
    D ^ 2 * holoTransverseCurvature L y₀ z₀ = dimlessGamma1 ϱ θ := by
  have hL : L = D * ϱ := by rw [hϱ]; field_simp [hD.ne']
  rw [hL, hy₀, hz₀, holoTransverseCurvature_def, holoInvDist2_smul hD, holoInvDist4_smul hD,
    holoSignedOffset_smul hD, dimlessGamma1_eq_holo, holoTransverseCurvature_def]
  norm_num; field_simp [hD.ne']

private lemma holoDrift2_smul {D : ℝ} (hD : 0 < D) (L y₀ z₀ : ℝ) :
    holoDrift2 (D * L) (D * y₀) (D * z₀) = D⁻¹ • holoDrift2 L y₀ z₀ := by
  ext i
  simp only [holoDrift2_apply, PiLp.smul_apply, smul_eq_mul,
    holoSignedOffset_smul hD, holoInvDist4_smul hD, holoInvDist2_smul hD]
  split_ifs <;> · norm_num; field_simp [hD.ne']

/-- Remark 2 scaling for `\mathfrak{m}_2`:
`D \cdot \mathfrak{m}_2 = \tilde{\mathfrak{m}}_2(\varrho, \theta)`. -/
theorem dimlessDrift2_eq (L D y₀ z₀ ϱ θ : ℝ)
    (hD : 0 < D) (hy₀ : y₀ = D * Real.sin θ) (hz₀ : z₀ = D * Real.cos θ) (hϱ : ϱ = L / D) :
    D • holoDrift2 L y₀ z₀ = dimlessDrift2 ϱ θ := by
  have hL : L = D * ϱ := by rw [hϱ]; field_simp [hD.ne']
  rw [hL, hy₀, hz₀, holoDrift2_smul hD, smul_smul, mul_inv_cancel₀ hD.ne', one_smul,
    dimlessDrift2_eq_holo]

private lemma holoPlaneAMatrix_smul {D : ℝ} (hD : 0 < D) (L y₀ z₀ : ℝ) :
    holoPlaneAMatrix (D * L) (D * y₀) (D * z₀) = D ^ (-2 : ℤ) • holoPlaneAMatrix L y₀ z₀ := by
  ext i j
  simp only [holoPlaneAMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    holoInvDist6_smul hD, holoInvDist4_smul hD, holoInvDist2_smul hD, holoSignedOffset_smul hD]
  split_ifs <;> · norm_num; field_simp [hD.ne']

private lemma holoPlaneBMatrix_smul {D : ℝ} (hD : 0 < D) (L y₀ z₀ : ℝ) :
    holoPlaneBMatrix (D * L) (D * y₀) (D * z₀) = holoPlaneBMatrix L y₀ z₀ := by
  ext i j
  simp only [holoPlaneBMatrix_apply,
    holoInvDist2_smul hD, holoInvDist3_smul hD, holoInvDist4_smul hD, holoSignedOffset_smul hD]
  split_ifs <;> · norm_num; field_simp [hD.ne']

private lemma holoPlaneMatrix_smul {D : ℝ} (hD : 0 < D) (L lam y₀ z₀ : ℝ) :
    holoPlaneMatrix (D * L) (D * lam) (D * y₀) (D * z₀) =
      D ^ (-2 : ℤ) • holoPlaneMatrix L lam y₀ z₀ := by
  ext i j
  simp only [holoPlaneMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hA := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j)
    (holoPlaneAMatrix_smul hD L y₀ z₀)
  have hB := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j)
    (holoPlaneBMatrix_smul hD L y₀ z₀)
  simp only [Matrix.smul_apply, smul_eq_mul] at hA hB
  have hpi : (2 * Real.pi / (D * lam)) ^ 2 = D ^ (-2 : ℤ) * (2 * Real.pi / lam) ^ 2 := by
    norm_num; field_simp [hD.ne']
  rw [hA, hB, hpi]; ring

/-- Remark 2 scaling for `\mathcal{M}_2`:
`D^2 \cdot \mathcal{M}_2 = \tilde{\mathcal{M}}_2(\varrho, \theta, L/\lambda)`. -/
theorem dimlessPlaneMatrix_eq (L D lam y₀ z₀ ϱ θ ratioLam : ℝ)
    (hL : 0 < L) (hD : 0 < D) (hy₀ : y₀ = D * Real.sin θ) (hz₀ : z₀ = D * Real.cos θ)
    (hϱ : ϱ = L / D) (hratio : ratioLam = L / lam) :
    D ^ 2 • holoPlaneMatrix L lam y₀ z₀ = dimlessPlaneMatrix ϱ θ ratioLam := by
  have hL_eq : L = D * ϱ := by rw [hϱ]; field_simp [hD.ne']
  have hlam_eq : lam = D * (ϱ / ratioLam) := by rw [hϱ, hratio]; field_simp [hL.ne', hD.ne']
  rw [hL_eq, hlam_eq, hy₀, hz₀, holoPlaneMatrix_smul hD, smul_smul,
    show D ^ 2 * D ^ (-2 : ℤ) = 1 by norm_num; exact mul_inv_cancel₀ (pow_ne_zero 2 hD.ne'),
    one_smul, dimlessPlaneMatrix_eq_holo]

private lemma inv_smul_matrix_fin2 {c : ℝ} (hc : c ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Matrix.det_smul, Fintype.card_fin,
    Matrix.adjugate_smul, Fintype.card_fin]
  simp only [Nat.reduceSub, pow_one, smul_smul, Ring.inverse_eq_inv]
  congr 1; field_simp [hc]

/-- Remark 2 invariance of `\mu`:
`\mu(L, \lambda, y_0, z_0, \kappa) = \tilde{\mu}(\varrho, \theta, L/\lambda, \kappa)`. -/
theorem dimlessEllipsoidMu_eq (L D lam y₀ z₀ ϱ θ ratioLam kappa : ℝ)
    (hL : 0 < L) (hD : 0 < D) (hy₀ : y₀ = D * Real.sin θ) (hz₀ : z₀ = D * Real.cos θ)
    (hϱ : ϱ = L / D) (hratio : ratioLam = L / lam) :
    holoEllipsoidMu L lam y₀ z₀ kappa = dimlessEllipsoidMu ϱ θ ratioLam kappa := by
  have hM : holoPlaneMatrix L lam y₀ z₀ = D ^ (-2 : ℤ) • dimlessPlaneMatrix ϱ θ ratioLam := by
    rw [← dimlessPlaneMatrix_eq L D lam y₀ z₀ ϱ θ ratioLam hL hD hy₀ hz₀ hϱ hratio, smul_smul]
    norm_num; rw [inv_mul_cancel₀ (pow_ne_zero 2 hD.ne'), one_smul]
  have hm : holoDrift2 L y₀ z₀ = D⁻¹ • dimlessDrift2 ϱ θ := by
    rw [← dimlessDrift2_eq L D y₀ z₀ ϱ θ hD hy₀ hz₀ hϱ, smul_smul, inv_mul_cancel₀ hD.ne',
      one_smul]
  rw [holoEllipsoidMu_def, dimlessEllipsoidMu_def, hM, hm,
    inv_smul_matrix_fin2 (zpow_ne_zero (-2) hD.ne')]
  have hcoe : (⇑(D⁻¹ • dimlessDrift2 ϱ θ) : Fin 2 → ℝ) = D⁻¹ • ⇑(dimlessDrift2 ϱ θ) := rfl
  simp only [hcoe, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  have hscale : D⁻¹ * ((D ^ (-2 : ℤ))⁻¹ * D⁻¹) = 1 := by norm_num; field_simp [hD.ne']
  calc 1 - kappa + D⁻¹ * ((D ^ (-2 : ℤ))⁻¹ * (D⁻¹ *
        dotProduct ⇑(dimlessDrift2 ϱ θ)
          (Matrix.mulVec (dimlessPlaneMatrix ϱ θ ratioLam)⁻¹ ⇑(dimlessDrift2 ϱ θ))))
      = 1 - kappa + (D⁻¹ * ((D ^ (-2 : ℤ))⁻¹ * D⁻¹)) *
          dotProduct ⇑(dimlessDrift2 ϱ θ)
            (Matrix.mulVec (dimlessPlaneMatrix ϱ θ ratioLam)⁻¹ ⇑(dimlessDrift2 ϱ θ)) := by ring
    _ = 1 - kappa + dotProduct ⇑(dimlessDrift2 ϱ θ)
          (Matrix.mulVec (dimlessPlaneMatrix ϱ θ ratioLam)⁻¹ ⇑(dimlessDrift2 ϱ θ)) := by
        rw [hscale, one_mul]

private lemma eigenvalues_smul_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hcA : (c • A).IsHermitian) (i : n) :
    hcA.eigenvalues i = c * hA.eigenvalues i := by
  classical
  have hspec : c • A = _root_.Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (Matrix.diagonal (c • hA.eigenvalues)) := by
    conv_lhs => rw [hA.spectral_theorem, ← map_smul]
    congr 1; ext a b; by_cases hab : a = b <;> simp [hab, smul_eq_mul]
  have hcp : (c • A).charpoly = ∏ j, (Polynomial.X - Polynomial.C (c * hA.eigenvalues j)) := by
    conv_lhs => rw [hspec, _root_.Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm,
      ← mul_assoc, _root_.Unitary.coe_star_mul_self, one_mul, Matrix.charpoly_diagonal]
    rfl
  have hroots : (c • A).charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ fun j => c * hA.eigenvalues j) Finset.univ.val := by
    rw [hcp, Polynomial.roots_prod]
    · simp [-map_mul]
    · exact Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.X_sub_C_ne_zero _
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm
  have huniv : (Finset.univ : Finset (Fin (Fintype.card n))).val =
      Multiset.map e (Finset.univ : Finset n).val := by
    simp [congrArg Finset.val (Finset.map_univ_equiv e).symm]
  have hroots0 : (c • A).charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ fun j => c * hA.eigenvalues₀ j) Finset.univ.val := by
    rw [hroots, huniv, Multiset.map_map]
    rfl
  have hsort : ((c • A).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
      List.ofFn (fun j => c * hA.eigenvalues₀ j) := by
    rw [hroots0, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn]
    simp only [Function.comp_def, RCLike.ofReal_re, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    have hant : Antitone (fun j => c * hA.eigenvalues₀ j) :=
      fun _ _ h => mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone h) hc
    exact hant.sortedGE_ofFn
  have heq0 : hcA.eigenvalues₀ = fun j => c * hA.eigenvalues₀ j := by
    rw [← List.ofFn_inj, ← hcA.sort_roots_charpoly_eq_eigenvalues₀, hsort]
  exact congrFun heq0 (e i)

/-- Remark 2 scaling for the ellipsoid semi-axes `l_k / D`. -/
theorem dimlessEllipsoidSemiAxis_eq (L D lam y₀ z₀ ϱ θ ratioLam kappa : ℝ) (k : Fin 3)
    (hL : 0 < L) (hD : 0 < D) (hy₀ : y₀ = D * Real.sin θ) (hz₀ : z₀ = D * Real.cos θ)
    (hϱ : ϱ = L / D) (hratio : ratioLam = L / lam) :
    holoEllipsoidSemiAxis L lam y₀ z₀ kappa k / D =
      dimlessEllipsoidSemiAxis ϱ θ ratioLam kappa k := by
  have hmu := dimlessEllipsoidMu_eq L D lam y₀ z₀ ϱ θ ratioLam kappa hL hD hy₀ hz₀ hϱ hratio
  have hg1 := dimlessGamma1_eq L D y₀ z₀ ϱ θ hD hy₀ hz₀ hϱ
  have hM := dimlessPlaneMatrix_eq L D lam y₀ z₀ ϱ θ ratioLam hL hD hy₀ hz₀ hϱ hratio
  induction k using Fin.cases with
  | zero =>
    simp only [holoEllipsoidSemiAxis_zero, dimlessEllipsoidSemiAxis_zero]
    rw [hmu, ← hg1, show dimlessEllipsoidMu ϱ θ ratioLam kappa / holoTransverseCurvature L y₀ z₀ =
      D ^ 2 * (dimlessEllipsoidMu ϱ θ ratioLam kappa /
        (D ^ 2 * holoTransverseCurvature L y₀ z₀)) by field_simp [hD.ne'],
      Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD.le, mul_div_cancel_left₀ _ hD.ne']
  | succ j =>
    simp only [holoEllipsoidSemiAxis_succ, dimlessEllipsoidSemiAxis_succ]
    rw [hmu]
    have heig : (dimlessPlaneMatrix_isHermitian ϱ θ ratioLam).eigenvalues j =
        D ^ 2 * (holoPlaneMatrix_isHermitian L lam y₀ z₀).eigenvalues j := by
      have h1 := eigenvalues_smul_of_nonneg (holoPlaneMatrix_isHermitian L lam y₀ z₀)
        (sq_nonneg D)
        ((holoPlaneMatrix_isHermitian L lam y₀ z₀).smul (IsSelfAdjoint.all _)) j
      have h2 := (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff
        (dimlessPlaneMatrix_isHermitian ϱ θ ratioLam)
        ((holoPlaneMatrix_isHermitian L lam y₀ z₀).smul
          (IsSelfAdjoint.all _))).mpr (congrArg _ hM.symm)
      rw [congrFun h2 j, h1]
    rw [heig, show dimlessEllipsoidMu ϱ θ ratioLam kappa /
        (holoPlaneMatrix_isHermitian L lam y₀ z₀).eigenvalues j =
      D ^ 2 * (dimlessEllipsoidMu ϱ θ ratioLam kappa /
        (D ^ 2 * (holoPlaneMatrix_isHermitian L lam y₀ z₀).eigenvalues j)) by field_simp [hD.ne'],
      Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD.le, mul_div_cancel_left₀ _ hD.ne']

/-- Remark 2 scaling for the ellipsoid volume `\mathcal{V} / D^3`. -/
theorem dimlessEllipsoidVolume_eq (L D lam y₀ z₀ ϱ θ ratioLam kappa : ℝ)
    (hL : 0 < L) (hD : 0 < D) (hy₀ : y₀ = D * Real.sin θ) (hz₀ : z₀ = D * Real.cos θ)
    (hϱ : ϱ = L / D) (hratio : ratioLam = L / lam) :
    holoEllipsoidVolume L lam y₀ z₀ kappa / D ^ 3 =
      dimlessEllipsoidVolume ϱ θ ratioLam kappa := by
  have hmu := dimlessEllipsoidMu_eq L D lam y₀ z₀ ϱ θ ratioLam kappa hL hD hy₀ hz₀ hϱ hratio
  have hg1 := dimlessGamma1_eq L D y₀ z₀ ϱ θ hD hy₀ hz₀ hϱ
  have hM := dimlessPlaneMatrix_eq L D lam y₀ z₀ ϱ θ ratioLam hL hD hy₀ hz₀ hϱ hratio
  have hdet : (dimlessPlaneMatrix ϱ θ ratioLam).det =
      D ^ 4 * (holoPlaneMatrix L lam y₀ z₀).det := by
    rw [← hM, Matrix.det_smul, Fintype.card_fin]; ring
  rw [holoEllipsoidVolume_def, dimlessEllipsoidVolume_def, hmu, ← hg1, hdet,
    show dimlessEllipsoidMu ϱ θ ratioLam kappa ^ 3 /
        (holoTransverseCurvature L y₀ z₀ * (holoPlaneMatrix L lam y₀ z₀).det) =
      (D ^ 3) ^ 2 * (dimlessEllipsoidMu ϱ θ ratioLam kappa ^ 3 /
        (D ^ 2 * holoTransverseCurvature L y₀ z₀ *
          (D ^ 4 * (holoPlaneMatrix L lam y₀ z₀).det))) by field_simp [hD.ne'],
    Real.sqrt_mul (sq_nonneg (D ^ 3)), Real.sqrt_sq (pow_pos hD 3).le]
  have hD3 : D ^ 3 ≠ 0 := pow_ne_zero 3 hD.ne'
  field_simp [hD3]

/-- Positivity of the dimensionless transverse curvature `\tilde{\gamma}_1(\varrho, \theta)`
for `0 < \varrho` and `\theta \in (-\pi/2, \pi/2)`. -/
theorem dimlessGamma1_pos (ϱ θ : ℝ)
    (hϱ : 0 < ϱ) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < dimlessGamma1 ϱ θ := by
  rw [dimlessGamma1_eq_holo]
  exact holoTransverseCurvature_pos ϱ (Real.sin θ) (Real.cos θ) hϱ
    (Real.cos_pos_of_mem_Ioo hθ).ne'

/-- Equivalence of positive definiteness between the `3 × 3` holographic quadric matrix
`\mathcal{M}` and the `2 × 2` dimensionless plane matrix `\tilde{\mathcal{M}}_2`. -/
theorem holoQuadricMatrix_posDef_iff (L D lam y₀ z₀ ϱ θ ratioLam : ℝ)
    (hL : 0 < L) (hD : 0 < D) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hy₀ : y₀ = D * Real.sin θ) (hz₀ : z₀ = D * Real.cos θ)
    (hϱ : ϱ = L / D) (hratio : ratioLam = L / lam) :
    (holoQuadricMatrix L lam y₀ z₀).PosDef ↔ (dimlessPlaneMatrix ϱ θ ratioLam).PosDef := by
  have hz₀_ne : z₀ ≠ 0 := by rw [hz₀]; exact mul_ne_zero hD.ne' (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hγ := holoTransverseCurvature_pos L y₀ z₀ hL hz₀_ne
  have hM := dimlessPlaneMatrix_eq L D lam y₀ z₀ ϱ θ ratioLam hL hD hy₀ hz₀ hϱ hratio
  have hdot1 : ∀ x : Fin 2 → ℝ,
      dotProduct (star (Fin.cases 0 x : Fin 3 → ℝ))
        (Matrix.mulVec (holoQuadricMatrix L lam y₀ z₀) (Fin.cases 0 x)) =
      dotProduct (star x) (Matrix.mulVec (holoPlaneMatrix L lam y₀ z₀) x) := by
    intro x
    rw [dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    rw [show (1 : Fin 3) = Fin.succ 0 from rfl, show (2 : Fin 3) = Fin.succ 1 from rfl]
    simp only [Fin.cases_zero, Fin.cases_succ, holoQuadricMatrix_apply_zero_zero,
      holoQuadricMatrix_apply_zero_succ, holoQuadricMatrix_apply_succ_zero,
      holoQuadricMatrix_apply_succ_succ, star_trivial]
    ring
  have hdot2 : ∀ x : Fin 3 → ℝ,
      dotProduct (star x) (Matrix.mulVec (holoQuadricMatrix L lam y₀ z₀) x) =
      holoTransverseCurvature L y₀ z₀ * x 0 ^ 2 +
        dotProduct (star (fun j : Fin 2 => x j.succ))
          (Matrix.mulVec (holoPlaneMatrix L lam y₀ z₀) (fun j : Fin 2 => x j.succ)) := by
    intro x
    rw [dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    rw [show (1 : Fin 3) = Fin.succ 0 from rfl, show (2 : Fin 3) = Fin.succ 1 from rfl]
    simp only [holoQuadricMatrix_apply_zero_zero, holoQuadricMatrix_apply_zero_succ,
      holoQuadricMatrix_apply_succ_zero, holoQuadricMatrix_apply_succ_succ, star_trivial]
    ring
  have hquad_iff : (holoQuadricMatrix L lam y₀ z₀).PosDef ↔
      (holoPlaneMatrix L lam y₀ z₀).PosDef := by
    constructor
    · intro hP
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (holoPlaneMatrix_isHermitian L lam y₀ z₀) fun x hx => ?_
      have hx3 : (Fin.cases 0 x : Fin 3 → ℝ) ≠ 0 :=
        fun h0 => hx (funext fun j => congrFun h0 j.succ)
      have hpos := hP.dotProduct_mulVec_pos hx3
      rwa [hdot1 x] at hpos
    · intro hP
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (holoQuadricMatrix_isHermitian L lam y₀ z₀) fun x hx => ?_
      rw [hdot2 x]
      let x2 : Fin 2 → ℝ := fun j => x j.succ
      by_cases hx2 : x2 = 0
      · have hx0 : x 0 ≠ 0 := by
          intro h0; apply hx; ext i
          induction i using Fin.cases with
          | zero => exact h0
          | succ j => exact congrFun hx2 j
        have hpos1 : 0 < holoTransverseCurvature L y₀ z₀ * x 0 ^ 2 :=
          mul_pos hγ (sq_pos_of_ne_zero hx0)
        have hzero2 :
            dotProduct (star x2) (Matrix.mulVec (holoPlaneMatrix L lam y₀ z₀) x2) = 0 := by
          simp [x2, hx2]
        linarith
      · have hpos2 := hP.dotProduct_mulVec_pos hx2
        have hnonneg1 : 0 ≤ holoTransverseCurvature L y₀ z₀ * x 0 ^ 2 :=
          mul_nonneg hγ.le (sq_nonneg _)
        linarith
  rw [hquad_iff, ← hM]
  constructor
  · intro hP
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      ((holoPlaneMatrix_isHermitian L lam y₀ z₀).smul (IsSelfAdjoint.all (D ^ 2))) fun x hx => ?_
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
      mul_pos (sq_pos_of_pos hD) (hP.dotProduct_mulVec_pos hx)
  · intro hP
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (holoPlaneMatrix_isHermitian L lam y₀ z₀) fun x hx => ?_
    have hpos := hP.dotProduct_mulVec_pos hx
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hpos
    exact pos_of_mul_pos_right hpos (sq_nonneg D)

end Papers.arxiv_2502_07318
