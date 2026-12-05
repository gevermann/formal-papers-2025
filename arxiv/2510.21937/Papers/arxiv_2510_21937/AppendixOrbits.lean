module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandra Celletti, Christoph Lhotka,
   Giuseppe Pucacco, "The dynamics around the collinear points of the elliptic three-body
   problem: A normal form approach", arXiv:2510.21937, https://arxiv.org/abs/2510.21937v1, DOI:
   https://doi.org/10.1016/j.physd.2024.134302. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21937.HaloBifurcation
public import Papers.arxiv_2510_21937.TimeReversalSymmetry
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Earth–Moon L₁ Normal-Form Series, Generating Functions, and Approximate Orbits

This module formalizes the Earth–Moon `L₁` (`μ = 0.012150586`) order-4 (`N = 2`) normal-form
series, generating functions, and approximate synodic Cartesian orbit expansions from Sections 3, 5,
and the Appendix of Celletti, Lhotka, and Pucacco (`arXiv:2510.21937v1`), under standard Lean
axioms.

## Main declarations

- `earthMoonOmegaY`, `earthMoonOmegaZ`, `earthMoonOmegaY_strictMono_sq`,
  `earthMoonOmegaZ_strictMono_sq`, `earthMoonOmegaZ_lt_earthMoonOmegaY`, `earthMoonCMCoeffs`,
  `earthMoonCMCoeffsHalfTau`: Earth–Moon `L₁` frequencies, monotonicity in `e²`,
  ordering `Ω_z < Ω_y` for `|e| ≤ 1`, and coefficient bundles.
- `earthMoonChi1`, `earthMoonChi2`, `earthMoonChi1_ecc_zero_indep_f`,
  `earthMoonChi2_ecc_zero_indep_f`, `earthMoonChi1_dep_f_of_ecc_ne_zero`,
  `earthMoonChi2_dep_f_of_ecc_ne_zero`: generating functions,
  `f`-independence at `e = 0`, and `f`-dependence for `e ≠ 0`.
- `earthMoonApproxX`, `earthMoonApproxY`, `earthMoonApproxZ`, `earthMoonApproxPos`: approximate
  synodic coordinates `(X, Y, Z)`.
- `earthMoonApproxPos_equilibrium`, `earthMoonApproxPos_ecc_zero_indep_f`,
  `earthMoonApproxZ_planar`, `earthMoonApproxX_vertical_circ`, `earthMoonApproxY_vertical_circ`,
  `earthMoonApproxX_vertical_circ_nonconst`, `earthMoonApproxY_vertical_circ_nonconst`,
  `earthMoonApproxPos_add_pi_thetaZ`, `earthMoonApproxPos_halo_north_south_Z_reflection`,
  `earthMoonApproxPos_planar_parity`, `earthMoonApproxPos_planar_initial_conditions`,
  `earthMoonApproxPos_planar_periodic_of_commensurable`,
  `earthMoonApproxPos_vertical_periodic_of_commensurable`,
  `earthMoonApproxPos_halo_periodic_of_commensurable`,
  `earthMoonApproxX_vertical_not_periodic_of_irrational`,
  `earthMoonApproxX_planar_not_periodic_of_irrational`,
  `earthMoonApproxPos_planar_sqrt_two_not_periodic`: equilibrium collapse, circular
  `f`-independence, planar invariance, vertical Lyapunov horizontal coupling, halo `Z`-reflection,
  perpendicular crossing symmetry (`IsSymmetricPlanarIC`), rational commensurability periodicity,
  and irrational non-periodicity when `e ≠ 0`.

## Source correspondence

- `\label{omyz}` (`E_HALO_v15_C.tex`, lines 844–848); `\label{calfas}` (`lines 1204–1218`);
  `\label{chi1}`, `\label{chi2}` (`lines 1221–1255`); `\label{xf}`–`\label{zf}` (`lines
  1256–1319`); and Sections 3, 5.2–5.4, 6 (`lines 725–733, 871–997, 1103–1105`).

## Formalization Notes

- On line 1208, `τ = -0.23307061 - 0.002303888 e²` records the `CPS` cosine
  coefficient (`2τ` relative to `\label{nfcm22}`); `earthMoonCMCoeffs` matches lines 1204–1218
  verbatim, while `earthMoonCMCoeffsHalfTau` divides `τ` by `2` to match `\label{nfcm22}` and
  `\label{bif}` (`E₁ ≈ 0.30698`).
- In `\label{chi2}` (lines 1234–1252), `J_3` denotes `J_z`; in `\label{xf}` (line 1276), `J2` is
  a typographical notation for `J_y`.
-/

public section

namespace Papers.arxiv_2510_21937

open Set

/-! ### 1. Earth–Moon `L₁` normal-form frequencies and coefficient series -/

/-- Earth–Moon `L₁` horizontal normal-mode frequency `Ω_y(e)` (`\label{omyz}`, line 845). -/
def earthMoonOmegaY (e : ℝ) : ℝ :=
  2.33439 + 0.356732 * e ^ 2 + 0.200957 * e ^ 4 + 0.139319 * e ^ 6 + 0.106541 * e ^ 8

theorem earthMoonOmegaY_def : earthMoonOmegaY = fun e : ℝ ↦
    2.33439 + 0.356732 * e ^ 2 + 0.200957 * e ^ 4 + 0.139319 * e ^ 6 + 0.106541 * e ^ 8 := by rfl

@[simp] theorem earthMoonOmegaY_apply (e : ℝ) : earthMoonOmegaY e =
    2.33439 + 0.356732 * e ^ 2 + 0.200957 * e ^ 4 + 0.139319 * e ^ 6 + 0.106541 * e ^ 8 := by rfl

/-- Earth–Moon `L₁` vertical normal-mode frequency `Ω_z(e)` (`\label{omyz}`, lines 846–847). -/
def earthMoonOmegaZ (e : ℝ) : ℝ :=
  2.26883 + 0.360261 * e ^ 2 + 0.201856 * e ^ 4 + 0.139720 * e ^ 6 + 0.106766 * e ^ 8

theorem earthMoonOmegaZ_def : earthMoonOmegaZ = fun e : ℝ ↦
    2.26883 + 0.360261 * e ^ 2 + 0.201856 * e ^ 4 + 0.139720 * e ^ 6 + 0.106766 * e ^ 8 := by rfl

@[simp] theorem earthMoonOmegaZ_apply (e : ℝ) : earthMoonOmegaZ e =
    2.26883 + 0.360261 * e ^ 2 + 0.201856 * e ^ 4 + 0.139720 * e ^ 6 + 0.106766 * e ^ 8 := by rfl

/-- Strict positivity of `earthMoonOmegaY e` for all `e : ℝ`. -/
theorem earthMoonOmegaY_pos (e : ℝ) : 0 < earthMoonOmegaY e := by
  simp only [earthMoonOmegaY_apply]; positivity

/-- Strict positivity of `earthMoonOmegaZ e` for all `e : ℝ`. -/
theorem earthMoonOmegaZ_pos (e : ℝ) : 0 < earthMoonOmegaZ e := by
  simp only [earthMoonOmegaZ_apply]; positivity

/-- Evenness `Ω_y(-e) = Ω_y(e)`. -/
theorem earthMoonOmegaY_neg (e : ℝ) : earthMoonOmegaY (-e) = earthMoonOmegaY e := by
  simp only [earthMoonOmegaY_apply]; ring

/-- Evenness `Ω_z(-e) = Ω_z(e)`. -/
theorem earthMoonOmegaZ_neg (e : ℝ) : earthMoonOmegaZ (-e) = earthMoonOmegaZ e := by
  simp only [earthMoonOmegaZ_apply]; ring

private lemma even_poly8_strictMono_sq {c₀ c₂ c₄ c₆ c₈ e₁ e₂ : ℝ}
    (hc₂ : 0 < c₂) (hc₄ : 0 < c₄) (hc₆ : 0 < c₆) (hc₈ : 0 < c₈) (hsq : e₁ ^ 2 < e₂ ^ 2) :
    c₀ + c₂ * e₁ ^ 2 + c₄ * e₁ ^ 4 + c₆ * e₁ ^ 6 + c₈ * e₁ ^ 8 <
      c₀ + c₂ * e₂ ^ 2 + c₄ * e₂ ^ 4 + c₆ * e₂ ^ 6 + c₈ * e₂ ^ 8 := by
  have h0 : 0 ≤ e₁ ^ 2 := sq_nonneg e₁
  have h4 : e₁ ^ 4 < e₂ ^ 4 := by
    simpa only [show e₁ ^ 4 = (e₁ ^ 2) ^ 2 by ring, show e₂ ^ 4 = (e₂ ^ 2) ^ 2 by ring] using
      pow_lt_pow_left₀ hsq h0 (by norm_num)
  have h6 : e₁ ^ 6 < e₂ ^ 6 := by
    simpa only [show e₁ ^ 6 = (e₁ ^ 2) ^ 3 by ring, show e₂ ^ 6 = (e₂ ^ 2) ^ 3 by ring] using
      pow_lt_pow_left₀ hsq h0 (by norm_num)
  have h8 : e₁ ^ 8 < e₂ ^ 8 := by
    simpa only [show e₁ ^ 8 = (e₁ ^ 2) ^ 4 by ring, show e₂ ^ 8 = (e₂ ^ 2) ^ 4 by ring] using
      pow_lt_pow_left₀ hsq h0 (by norm_num)
  nlinarith

/-- Strict monotonicity of `earthMoonOmegaY` in `e²`. -/
theorem earthMoonOmegaY_strictMono_sq {e₁ e₂ : ℝ} (hsq : e₁ ^ 2 < e₂ ^ 2) :
    earthMoonOmegaY e₁ < earthMoonOmegaY e₂ :=
  even_poly8_strictMono_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsq

/-- Strict monotonicity of `earthMoonOmegaZ` in `e²`. -/
theorem earthMoonOmegaZ_strictMono_sq {e₁ e₂ : ℝ} (hsq : e₁ ^ 2 < e₂ ^ 2) :
    earthMoonOmegaZ e₁ < earthMoonOmegaZ e₂ :=
  even_poly8_strictMono_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsq

/-- Strict monotonicity of `earthMoonOmegaY` on `[0, ∞)`. -/
theorem earthMoonOmegaY_lt_of_lt {e₁ e₂ : ℝ} (h₁ : 0 ≤ e₁) (h₁₂ : e₁ < e₂) :
    earthMoonOmegaY e₁ < earthMoonOmegaY e₂ :=
  earthMoonOmegaY_strictMono_sq (pow_lt_pow_left₀ h₁₂ h₁ (by norm_num))

/-- Strict monotonicity of `earthMoonOmegaZ` on `[0, ∞)`. -/
theorem earthMoonOmegaZ_lt_of_lt {e₁ e₂ : ℝ} (h₁ : 0 ≤ e₁) (h₁₂ : e₁ < e₂) :
    earthMoonOmegaZ e₁ < earthMoonOmegaZ e₂ :=
  earthMoonOmegaZ_strictMono_sq (pow_lt_pow_left₀ h₁₂ h₁ (by norm_num))

/-- Ordering `Ω_z(e) < Ω_y(e)` across all eccentricities `|e| ≤ 1`. -/
theorem earthMoonOmegaZ_lt_earthMoonOmegaY {e : ℝ} (he : |e| ≤ 1) :
    earthMoonOmegaZ e < earthMoonOmegaY e := by
  have hb := abs_le.mp he
  have h0 : 0 ≤ e ^ 2 := sq_nonneg e
  have h2 : e ^ 2 ≤ 1 := by nlinarith
  have h4 : e ^ 4 ≤ 1 := by nlinarith
  have h6 : e ^ 6 ≤ 1 := by nlinarith
  have h8 : e ^ 8 ≤ 1 := by nlinarith
  simp only [earthMoonOmegaY_apply, earthMoonOmegaZ_apply]; linarith

/-- Earth–Moon `L₁` normal-form coefficients (`\label{calfas}`, lines 1204–1218 verbatim). -/
def earthMoonCMCoeffs (e : ℝ) : CMNormalFormCoeffs where
  Ωy := earthMoonOmegaY e
  Ωz := earthMoonOmegaZ e
  α := -0.162101380 - 0.005834207 * e ^ 2
  β := -0.144882524 - 0.006620655 * e ^ 2
  σ := -0.072614915 - 0.009081915 * e ^ 2
  τ := -0.23307061 - 0.002303888 * e ^ 2
  α₁ := -0.01326986
  β₁ := -0.008427193
  σ₁ := -0.00294965
  σ₂ := -0.0023065
  τ₁ := -0.03174666
  τ₂ := -0.02757057

theorem earthMoonCMCoeffs_def : earthMoonCMCoeffs = fun e : ℝ ↦
    ⟨earthMoonOmegaY e, earthMoonOmegaZ e, -0.162101380 - 0.005834207 * e ^ 2,
      -0.144882524 - 0.006620655 * e ^ 2, -0.072614915 - 0.009081915 * e ^ 2,
      -0.23307061 - 0.002303888 * e ^ 2, -0.01326986, -0.008427193, -0.00294965, -0.0023065,
      -0.03174666, -0.02757057⟩ := by rfl

@[simp] theorem earthMoonCMCoeffs_apply (e : ℝ) : earthMoonCMCoeffs e =
    ⟨2.33439 + 0.356732 * e ^ 2 + 0.200957 * e ^ 4 + 0.139319 * e ^ 6 + 0.106541 * e ^ 8,
      2.26883 + 0.360261 * e ^ 2 + 0.201856 * e ^ 4 + 0.139720 * e ^ 6 + 0.106766 * e ^ 8,
      -0.162101380 - 0.005834207 * e ^ 2, -0.144882524 - 0.006620655 * e ^ 2,
      -0.072614915 - 0.009081915 * e ^ 2, -0.23307061 - 0.002303888 * e ^ 2,
      -0.01326986, -0.008427193, -0.00294965, -0.0023065, -0.03174666, -0.02757057⟩ := by rfl

/-- Earth–Moon `L₁` normal-form coefficients under the `CPS` convention where line 1208's
`-0.23307061 - 0.002303888 * e ^ 2` is the `2τ` coefficient multiplying `J_y J_z cos(2 Δθ)`. -/
noncomputable def earthMoonCMCoeffsHalfTau (e : ℝ) : CMNormalFormCoeffs :=
  { earthMoonCMCoeffs e with τ := (-0.23307061 - 0.002303888 * e ^ 2) / 2 }

theorem earthMoonCMCoeffsHalfTau_def : earthMoonCMCoeffsHalfTau = fun e : ℝ ↦
    { earthMoonCMCoeffs e with τ := (-0.23307061 - 0.002303888 * e ^ 2) / 2 } := by rfl

@[simp] theorem earthMoonCMCoeffsHalfTau_apply (e : ℝ) : earthMoonCMCoeffsHalfTau e =
    ⟨2.33439 + 0.356732 * e ^ 2 + 0.200957 * e ^ 4 + 0.139319 * e ^ 6 + 0.106541 * e ^ 8,
      2.26883 + 0.360261 * e ^ 2 + 0.201856 * e ^ 4 + 0.139720 * e ^ 6 + 0.106766 * e ^ 8,
      -0.162101380 - 0.005834207 * e ^ 2, -0.144882524 - 0.006620655 * e ^ 2,
      -0.072614915 - 0.009081915 * e ^ 2, (-0.23307061 - 0.002303888 * e ^ 2) / 2,
      -0.01326986, -0.008427193, -0.00294965, -0.0023065, -0.03174666, -0.02757057⟩ := by rfl

/-- Relation `2 τ_{half} = τ_{verbatim}` linking `earthMoonCMCoeffsHalfTau` and
`earthMoonCMCoeffs`. -/
theorem earthMoonCMCoeffsHalfTau_tau_bridge (e : ℝ) :
    2 * (earthMoonCMCoeffsHalfTau e).τ = (earthMoonCMCoeffs e).τ := by
  simp only [earthMoonCMCoeffsHalfTau_apply, earthMoonCMCoeffs_apply]; ring

/-- On `earthMoonCMCoeffsHalfTau e` for `|e| ≤ 1`, the halo denominators are nonzero and `0 < E₁`.
-/
theorem earthMoonCMCoeffsHalfTau_halo_nondeg {e : ℝ} (he : |e| ≤ 1) :
    let c := earthMoonCMCoeffsHalfTau e
    c.α + c.β - c.σ + 2 * c.τ ≠ 0 ∧ 0 < c.σ - 2 * (c.α + c.τ) ∧
      0 < haloBifurcationEnergyPlanar c := by
  have hdet := sub_pos.mpr (earthMoonOmegaZ_lt_earthMoonOmegaY he)
  have hOz := earthMoonOmegaZ_pos e
  have hb := abs_le.mp he
  have h0 : 0 ≤ e ^ 2 := sq_nonneg e
  have h2 : e ^ 2 ≤ 1 := by nlinarith
  have hc : (earthMoonCMCoeffsHalfTau e).α + (earthMoonCMCoeffsHalfTau e).β -
      (earthMoonCMCoeffsHalfTau e).σ + 2 * (earthMoonCMCoeffsHalfTau e).τ < 0 ∧
      0 < (earthMoonCMCoeffsHalfTau e).σ -
        2 * ((earthMoonCMCoeffsHalfTau e).α + (earthMoonCMCoeffsHalfTau e).τ) := by
    simp only [earthMoonCMCoeffsHalfTau_apply]; constructor <;> linarith
  refine ⟨hc.1.ne, hc.2, ?_⟩
  rw [haloBifurcationEnergyPlanar_apply]
  exact div_pos (mul_pos hOz hdet) hc.2

/-! ### 2. Generating functions `\label{chi1}` and `\label{chi2}` -/

/-- First center-manifold generating function `χ₁(e, J_y, J_z, θ_y, θ_z, f)` (`\label{chi1}`,
lines 1222–1230; writing `J_y^(3/2)` as `J_y * √J_y`). -/
noncomputable def earthMoonChi1 (e Jy Jz θy θz f : ℝ) : ℝ :=
  0.12676787 * (Jy * Real.sqrt Jy) * Real.sin θy + 0.25911415 * Real.sqrt Jy * Jz * Real.sin θy -
    0.052629037 * (Jy * Real.sqrt Jy) * Real.sin (3 * θy) +
    0.13726658 * Real.sqrt Jy * Jz * Real.sin (θy - 2 * θz) -
    0.044009618 * Real.sqrt Jy * Jz * Real.sin (θy + 2 * θz) +
    0.11318452 * e * Jy * Real.sin (2 * θy - f) + 0.082529208 * e * Jz * Real.sin (2 * θz - f) +
    0.83480871 * e * Jy * Real.sin f + 0.91403775 * e * Jz * Real.sin f +
    0.17488611 * e * Jy * Real.sin (2 * θy + f) + 0.12918669 * e * Jz * Real.sin (2 * θz + f)

theorem earthMoonChi1_def : earthMoonChi1 = fun e Jy Jz θy θz f : ℝ ↦
    0.12676787 * (Jy * Real.sqrt Jy) * Real.sin θy + 0.25911415 * Real.sqrt Jy * Jz * Real.sin θy -
      0.052629037 * (Jy * Real.sqrt Jy) * Real.sin (3 * θy) +
      0.13726658 * Real.sqrt Jy * Jz * Real.sin (θy - 2 * θz) -
      0.044009618 * Real.sqrt Jy * Jz * Real.sin (θy + 2 * θz) +
      0.11318452 * e * Jy * Real.sin (2 * θy - f) + 0.082529208 * e * Jz * Real.sin (2 * θz - f) +
      0.83480871 * e * Jy * Real.sin f + 0.91403775 * e * Jz * Real.sin f +
      0.17488611 * e * Jy * Real.sin (2 * θy + f) +
      0.12918669 * e * Jz * Real.sin (2 * θz + f) := by rfl

@[simp] theorem earthMoonChi1_apply (e Jy Jz θy θz f : ℝ) : earthMoonChi1 e Jy Jz θy θz f =
    0.12676787 * (Jy * Real.sqrt Jy) * Real.sin θy + 0.25911415 * Real.sqrt Jy * Jz * Real.sin θy -
      0.052629037 * (Jy * Real.sqrt Jy) * Real.sin (3 * θy) +
      0.13726658 * Real.sqrt Jy * Jz * Real.sin (θy - 2 * θz) -
      0.044009618 * Real.sqrt Jy * Jz * Real.sin (θy + 2 * θz) +
      0.11318452 * e * Jy * Real.sin (2 * θy - f) + 0.082529208 * e * Jz * Real.sin (2 * θz - f) +
      0.83480871 * e * Jy * Real.sin f + 0.91403775 * e * Jz * Real.sin f +
      0.17488611 * e * Jy * Real.sin (2 * θy + f) +
      0.12918669 * e * Jz * Real.sin (2 * θz + f) := by rfl

/-- Second center-manifold generating function `χ₂(e, J_y, J_z, θ_y, θ_z, f)` (`\label{chi2}`,
lines 1232–1253; `J_3` in lines 1234–1252 denotes `J_z`). -/
noncomputable def earthMoonChi2 (e Jy Jz θy θz f : ℝ) : ℝ :=
  -0.086929879 * e ^ 2 * Jy * Real.sin (2 * θy) + 0.073423235 * Jy ^ 2 * Real.sin (2 * θy) +
    0.082212129 * Jy * Jz * Real.sin (2 * θy) - 0.026324747 * Jy ^ 2 * Real.sin (4 * θy) -
    0.079393462 * e ^ 2 * Jz * Real.sin (2 * θz) + 0.04150184 * Jy * Jz * Real.sin (2 * θz) +
    0.051258579 * Jz ^ 2 * Real.sin (2 * θz) - 0.0096648435 * Jz ^ 2 * Real.sin (4 * θz) -
    0.033571224 * Jy * Jz * Real.sin (2 * θy + 2 * θz) -
    0.075207468 * e ^ 2 * Jy * Real.sin (2 * θy - 2 * f) -
    0.061131682 * e ^ 2 * Jz * Real.sin (2 * θz - 2 * f) -
    0.012948487 * e * (Jy * Real.sqrt Jy) * Real.sin (θy - f) -
    0.0096070536 * e * Real.sqrt Jy * Jz * Real.sin (θy - f) +
    0.038170957 * e * (Jy * Real.sqrt Jy) * Real.sin (3 * θy - f) +
    0.11871541 * e * Real.sqrt Jy * Jz * Real.sin (θy - 2 * θz - f) +
    0.033351938 * e * Real.sqrt Jy * Jz * Real.sin (θy + 2 * θz - f) -
    0.17836577 * e ^ 2 * Jy * Real.sin (2 * f) - 0.18013036 * e ^ 2 * Jz * Real.sin (2 * f) +
    0.085110721 * e * (Jy * Real.sqrt Jy) * Real.sin (θy + f) +
    0.19449047 * e * Real.sqrt Jy * Jz * Real.sin (θy + f) -
    0.035544223 * e * (Jy * Real.sqrt Jy) * Real.sin (3 * θy + f) -
    0.00060004321 * e * Real.sqrt Jy * Jz * Real.sin (θy - 2 * θz + f) -
    0.02959452 * e * Real.sqrt Jy * Jz * Real.sin (θy + 2 * θz + f) +
    0.035853824 * e ^ 2 * Jy * Real.sin (2 * θy + 2 * f) +
    0.015525144 * e ^ 2 * Jz * Real.sin (2 * θz + 2 * f)

theorem earthMoonChi2_def : earthMoonChi2 = fun e Jy Jz θy θz f : ℝ ↦
    -0.086929879 * e ^ 2 * Jy * Real.sin (2 * θy) + 0.073423235 * Jy ^ 2 * Real.sin (2 * θy) +
      0.082212129 * Jy * Jz * Real.sin (2 * θy) - 0.026324747 * Jy ^ 2 * Real.sin (4 * θy) -
      0.079393462 * e ^ 2 * Jz * Real.sin (2 * θz) + 0.04150184 * Jy * Jz * Real.sin (2 * θz) +
      0.051258579 * Jz ^ 2 * Real.sin (2 * θz) - 0.0096648435 * Jz ^ 2 * Real.sin (4 * θz) -
      0.033571224 * Jy * Jz * Real.sin (2 * θy + 2 * θz) -
      0.075207468 * e ^ 2 * Jy * Real.sin (2 * θy - 2 * f) -
      0.061131682 * e ^ 2 * Jz * Real.sin (2 * θz - 2 * f) -
      0.012948487 * e * (Jy * Real.sqrt Jy) * Real.sin (θy - f) -
      0.0096070536 * e * Real.sqrt Jy * Jz * Real.sin (θy - f) +
      0.038170957 * e * (Jy * Real.sqrt Jy) * Real.sin (3 * θy - f) +
      0.11871541 * e * Real.sqrt Jy * Jz * Real.sin (θy - 2 * θz - f) +
      0.033351938 * e * Real.sqrt Jy * Jz * Real.sin (θy + 2 * θz - f) -
      0.17836577 * e ^ 2 * Jy * Real.sin (2 * f) - 0.18013036 * e ^ 2 * Jz * Real.sin (2 * f) +
      0.085110721 * e * (Jy * Real.sqrt Jy) * Real.sin (θy + f) +
      0.19449047 * e * Real.sqrt Jy * Jz * Real.sin (θy + f) -
      0.035544223 * e * (Jy * Real.sqrt Jy) * Real.sin (3 * θy + f) -
      0.00060004321 * e * Real.sqrt Jy * Jz * Real.sin (θy - 2 * θz + f) -
      0.02959452 * e * Real.sqrt Jy * Jz * Real.sin (θy + 2 * θz + f) +
      0.035853824 * e ^ 2 * Jy * Real.sin (2 * θy + 2 * f) +
      0.015525144 * e ^ 2 * Jz * Real.sin (2 * θz + 2 * f) := by rfl

@[simp] theorem earthMoonChi2_apply (e Jy Jz θy θz f : ℝ) : earthMoonChi2 e Jy Jz θy θz f =
    -0.086929879 * e ^ 2 * Jy * Real.sin (2 * θy) + 0.073423235 * Jy ^ 2 * Real.sin (2 * θy) +
      0.082212129 * Jy * Jz * Real.sin (2 * θy) - 0.026324747 * Jy ^ 2 * Real.sin (4 * θy) -
      0.079393462 * e ^ 2 * Jz * Real.sin (2 * θz) + 0.04150184 * Jy * Jz * Real.sin (2 * θz) +
      0.051258579 * Jz ^ 2 * Real.sin (2 * θz) - 0.0096648435 * Jz ^ 2 * Real.sin (4 * θz) -
      0.033571224 * Jy * Jz * Real.sin (2 * θy + 2 * θz) -
      0.075207468 * e ^ 2 * Jy * Real.sin (2 * θy - 2 * f) -
      0.061131682 * e ^ 2 * Jz * Real.sin (2 * θz - 2 * f) -
      0.012948487 * e * (Jy * Real.sqrt Jy) * Real.sin (θy - f) -
      0.0096070536 * e * Real.sqrt Jy * Jz * Real.sin (θy - f) +
      0.038170957 * e * (Jy * Real.sqrt Jy) * Real.sin (3 * θy - f) +
      0.11871541 * e * Real.sqrt Jy * Jz * Real.sin (θy - 2 * θz - f) +
      0.033351938 * e * Real.sqrt Jy * Jz * Real.sin (θy + 2 * θz - f) -
      0.17836577 * e ^ 2 * Jy * Real.sin (2 * f) - 0.18013036 * e ^ 2 * Jz * Real.sin (2 * f) +
      0.085110721 * e * (Jy * Real.sqrt Jy) * Real.sin (θy + f) +
      0.19449047 * e * Real.sqrt Jy * Jz * Real.sin (θy + f) -
      0.035544223 * e * (Jy * Real.sqrt Jy) * Real.sin (3 * θy + f) -
      0.00060004321 * e * Real.sqrt Jy * Jz * Real.sin (θy - 2 * θz + f) -
      0.02959452 * e * Real.sqrt Jy * Jz * Real.sin (θy + 2 * θz + f) +
      0.035853824 * e ^ 2 * Jy * Real.sin (2 * θy + 2 * f) +
      0.015525144 * e ^ 2 * Jz * Real.sin (2 * θz + 2 * f) := by rfl

/-- At zero eccentricity (`e = 0`), `earthMoonChi1` is independent of `f` (line 1254). -/
theorem earthMoonChi1_ecc_zero_indep_f (Jy Jz θy θz f₁ f₂ : ℝ) :
    earthMoonChi1 0 Jy Jz θy θz f₁ = earthMoonChi1 0 Jy Jz θy θz f₂ := by
  simp only [earthMoonChi1_apply, mul_zero, zero_mul, add_zero]

/-- At zero eccentricity (`e = 0`), `earthMoonChi2` is independent of `f` (line 1254). -/
theorem earthMoonChi2_ecc_zero_indep_f (Jy Jz θy θz f₁ f₂ : ℝ) :
    earthMoonChi2 0 Jy Jz θy θz f₁ = earthMoonChi2 0 Jy Jz θy θz f₂ := by
  simp only [earthMoonChi2_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_mul, sub_zero, add_zero]

/-- For every nonzero eccentricity `e ≠ 0`, `earthMoonChi1` depends nontrivially on `f`. -/
theorem earthMoonChi1_dep_f_of_ecc_ne_zero {e : ℝ} (he : e ≠ 0) :
    ∃ Jy Jz θy θz f₁ f₂ : ℝ, earthMoonChi1 e Jy Jz θy θz f₁ ≠ earthMoonChi1 e Jy Jz θy θz f₂ := by
  refine ⟨0, 1, 0, 0, 0, Real.pi / 2, ?_⟩
  simp only [earthMoonChi1_apply, Real.sqrt_zero, mul_zero, zero_mul, Real.sin_zero, sub_zero,
    add_zero, mul_one, zero_sub, zero_add, Real.sin_neg, Real.sin_pi_div_two]
  intro h
  exact he ((mul_eq_zero.mp (by linarith : (0.960695232 : ℝ) * e = 0)).resolve_left (by norm_num))

/-- For every nonzero eccentricity `e ≠ 0`, `earthMoonChi2` depends nontrivially on `f`. -/
theorem earthMoonChi2_dep_f_of_ecc_ne_zero {e : ℝ} (he : e ≠ 0) :
    ∃ Jy Jz θy θz f₁ f₂ : ℝ, earthMoonChi2 e Jy Jz θy θz f₁ ≠ earthMoonChi2 e Jy Jz θy θz f₂ := by
  refine ⟨0, 1, 0, 0, 0, Real.pi / 4, ?_⟩
  simp only [earthMoonChi2_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.sqrt_zero, mul_zero, zero_mul, zero_add, zero_sub, sub_zero, add_zero, mul_one,
    Real.sin_zero, Real.sin_neg]
  rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  intro h
  have hnz : (-0.103473534 : ℝ) * e ^ 2 = 0 := by linarith
  exact he (sq_eq_zero_iff.mp ((mul_eq_zero.mp hnz).resolve_left (by norm_num)))

/-! ### 3. Approximate synodic Cartesian orbit series `\label{xf}`, `\label{zf}` -/

/-- Approximate synodic `X` coordinate (`\label{xf}`, lines 1267–1283; `J2` on line 1276 is
`J_y`). -/
noncomputable def earthMoonApproxX (e Jy Jz θy θz f : ℝ) : ℝ :=
  -0.83691513 - 0.028066789 * Jy - 0.028684328 * Jz -
    0.042530591 * Real.sqrt Jy * Real.cos θy + 0.011616838 * e ^ 2 * Real.sqrt Jy * Real.cos θy -
    0.0072538664 * (Jy * Real.sqrt Jy) * Real.cos θy -
    0.0080462385 * Real.sqrt Jy * Jz * Real.cos θy + 0.011473421 * Jy * Real.cos (2 * θy) +
    0.0030761579 * (Jy * Real.sqrt Jy) * Real.cos (3 * θy) +
    0.0012147932 * Real.sqrt Jy * Jz * Real.cos (θy - 2 * θz) +
    0.012054911 * Jz * Real.cos (2 * θz) +
    0.002869961 * Real.sqrt Jy * Jz * Real.cos (θy + 2 * θz) -
    0.0004757866 * e ^ 2 * Real.sqrt Jy * Real.cos (θy - 2 * f) +
    0.0038943343 * e * Real.sqrt Jy * Real.cos (θy - f) -
    0.0082945643 * e * Jy * Real.cos (2 * θy - f) - 0.009169466 * e * Jz * Real.cos (2 * θz - f) -
    0.0083767837 * e * Jy * Real.cos f - 0.010112763 * e * Jz * Real.cos f -
    0.037106626 * e * Real.sqrt Jy * Real.cos (θy + f) +
    0.013195973 * e * Jy * Real.cos (2 * θy + f) + 0.015384742 * e * Jz * Real.cos (2 * θz + f) -
    0.0082310824 * e ^ 2 * Real.sqrt Jy * Real.cos (θy + 2 * f)

theorem earthMoonApproxX_def : earthMoonApproxX = fun e Jy Jz θy θz f : ℝ ↦
    -0.83691513 - 0.028066789 * Jy - 0.028684328 * Jz -
      0.042530591 * Real.sqrt Jy * Real.cos θy + 0.011616838 * e ^ 2 * Real.sqrt Jy * Real.cos θy -
      0.0072538664 * (Jy * Real.sqrt Jy) * Real.cos θy -
      0.0080462385 * Real.sqrt Jy * Jz * Real.cos θy + 0.011473421 * Jy * Real.cos (2 * θy) +
      0.0030761579 * (Jy * Real.sqrt Jy) * Real.cos (3 * θy) +
      0.0012147932 * Real.sqrt Jy * Jz * Real.cos (θy - 2 * θz) +
      0.012054911 * Jz * Real.cos (2 * θz) +
      0.002869961 * Real.sqrt Jy * Jz * Real.cos (θy + 2 * θz) -
      0.0004757866 * e ^ 2 * Real.sqrt Jy * Real.cos (θy - 2 * f) +
      0.0038943343 * e * Real.sqrt Jy * Real.cos (θy - f) -
      0.0082945643 * e * Jy * Real.cos (2 * θy - f) -
      0.009169466 * e * Jz * Real.cos (2 * θz - f) - 0.0083767837 * e * Jy * Real.cos f -
      0.010112763 * e * Jz * Real.cos f - 0.037106626 * e * Real.sqrt Jy * Real.cos (θy + f) +
      0.013195973 * e * Jy * Real.cos (2 * θy + f) + 0.015384742 * e * Jz * Real.cos (2 * θz + f) -
      0.0082310824 * e ^ 2 * Real.sqrt Jy * Real.cos (θy + 2 * f) := by rfl

@[simp] theorem earthMoonApproxX_apply (e Jy Jz θy θz f : ℝ) : earthMoonApproxX e Jy Jz θy θz f =
    -0.83691513 - 0.028066789 * Jy - 0.028684328 * Jz -
      0.042530591 * Real.sqrt Jy * Real.cos θy + 0.011616838 * e ^ 2 * Real.sqrt Jy * Real.cos θy -
      0.0072538664 * (Jy * Real.sqrt Jy) * Real.cos θy -
      0.0080462385 * Real.sqrt Jy * Jz * Real.cos θy + 0.011473421 * Jy * Real.cos (2 * θy) +
      0.0030761579 * (Jy * Real.sqrt Jy) * Real.cos (3 * θy) +
      0.0012147932 * Real.sqrt Jy * Jz * Real.cos (θy - 2 * θz) +
      0.012054911 * Jz * Real.cos (2 * θz) +
      0.002869961 * Real.sqrt Jy * Jz * Real.cos (θy + 2 * θz) -
      0.0004757866 * e ^ 2 * Real.sqrt Jy * Real.cos (θy - 2 * f) +
      0.0038943343 * e * Real.sqrt Jy * Real.cos (θy - f) -
      0.0082945643 * e * Jy * Real.cos (2 * θy - f) -
      0.009169466 * e * Jz * Real.cos (2 * θz - f) - 0.0083767837 * e * Jy * Real.cos f -
      0.010112763 * e * Jz * Real.cos f - 0.037106626 * e * Real.sqrt Jy * Real.cos (θy + f) +
      0.013195973 * e * Jy * Real.cos (2 * θy + f) + 0.015384742 * e * Jz * Real.cos (2 * θz + f) -
      0.0082310824 * e ^ 2 * Real.sqrt Jy * Real.cos (θy + 2 * f) := by rfl

/-- Approximate synodic `Y` coordinate (`\label{yf}`, lines 1285–1300). -/
noncomputable def earthMoonApproxY (e Jy Jz θy θz f : ℝ) : ℝ :=
  0.15253593 * Real.sqrt Jy * Real.sin θy - 0.038529801 * e ^ 2 * Real.sqrt Jy * Real.sin θy +
    0.011312977 * (Jy * Real.sqrt Jy) * Real.sin θy +
    0.0030420108 * Real.sqrt Jy * Jz * Real.sin θy + 0.011580803 * Jy * Real.cos θy * Real.sin θy +
    0.0040746736 * (Jy * Real.sqrt Jy) * Real.sin (3 * θy) -
    0.0079110266 * Real.sqrt Jy * Jz * Real.sin (θy - 2 * θz) -
    0.01330702 * Jz * Real.cos θz * Real.sin θz +
    0.001691008 * Real.sqrt Jy * Jz * Real.sin (θy + 2 * θz) +
    0.018042238 * e ^ 2 * Real.sqrt Jy * Real.sin (θy - 2 * f) -
    0.049106567 * e * Real.sqrt Jy * Real.sin (θy - f) -
    0.0039015441 * e * Jy * Real.sin (2 * θy - f) + 0.004349965 * e * Jz * Real.sin (2 * θz - f) +
    0.0079996739 * e * Jy * Real.sin f + 0.0064257087 * e * Jz * Real.sin f +
    0.091803411 * e * Real.sqrt Jy * Real.sin (θy + f) +
    0.010214749 * e * Jy * Real.sin (2 * θy + f) - 0.011359961 * e * Jz * Real.sin (2 * θz + f) +
    0.006618954 * e ^ 2 * Real.sqrt Jy * Real.sin (θy + 2 * f)

theorem earthMoonApproxY_def : earthMoonApproxY = fun e Jy Jz θy θz f : ℝ ↦
    0.15253593 * Real.sqrt Jy * Real.sin θy - 0.038529801 * e ^ 2 * Real.sqrt Jy * Real.sin θy +
      0.011312977 * (Jy * Real.sqrt Jy) * Real.sin θy +
      0.0030420108 * Real.sqrt Jy * Jz * Real.sin θy +
      0.011580803 * Jy * Real.cos θy * Real.sin θy +
      0.0040746736 * (Jy * Real.sqrt Jy) * Real.sin (3 * θy) -
      0.0079110266 * Real.sqrt Jy * Jz * Real.sin (θy - 2 * θz) -
      0.01330702 * Jz * Real.cos θz * Real.sin θz +
      0.001691008 * Real.sqrt Jy * Jz * Real.sin (θy + 2 * θz) +
      0.018042238 * e ^ 2 * Real.sqrt Jy * Real.sin (θy - 2 * f) -
      0.049106567 * e * Real.sqrt Jy * Real.sin (θy - f) -
      0.0039015441 * e * Jy * Real.sin (2 * θy - f) +
      0.004349965 * e * Jz * Real.sin (2 * θz - f) + 0.0079996739 * e * Jy * Real.sin f +
      0.0064257087 * e * Jz * Real.sin f + 0.091803411 * e * Real.sqrt Jy * Real.sin (θy + f) +
      0.010214749 * e * Jy * Real.sin (2 * θy + f) -
      0.011359961 * e * Jz * Real.sin (2 * θz + f) +
      0.006618954 * e ^ 2 * Real.sqrt Jy * Real.sin (θy + 2 * f) := by rfl

@[simp] theorem earthMoonApproxY_apply (e Jy Jz θy θz f : ℝ) : earthMoonApproxY e Jy Jz θy θz f =
    0.15253593 * Real.sqrt Jy * Real.sin θy - 0.038529801 * e ^ 2 * Real.sqrt Jy * Real.sin θy +
      0.011312977 * (Jy * Real.sqrt Jy) * Real.sin θy +
      0.0030420108 * Real.sqrt Jy * Jz * Real.sin θy +
      0.011580803 * Jy * Real.cos θy * Real.sin θy +
      0.0040746736 * (Jy * Real.sqrt Jy) * Real.sin (3 * θy) -
      0.0079110266 * Real.sqrt Jy * Jz * Real.sin (θy - 2 * θz) -
      0.01330702 * Jz * Real.cos θz * Real.sin θz +
      0.001691008 * Real.sqrt Jy * Jz * Real.sin (θy + 2 * θz) +
      0.018042238 * e ^ 2 * Real.sqrt Jy * Real.sin (θy - 2 * f) -
      0.049106567 * e * Real.sqrt Jy * Real.sin (θy - f) -
      0.0039015441 * e * Jy * Real.sin (2 * θy - f) +
      0.004349965 * e * Jz * Real.sin (2 * θz - f) + 0.0079996739 * e * Jy * Real.sin f +
      0.0064257087 * e * Jz * Real.sin f + 0.091803411 * e * Real.sqrt Jy * Real.sin (θy + f) +
      0.010214749 * e * Jy * Real.sin (2 * θy + f) -
      0.011359961 * e * Jz * Real.sin (2 * θz + f) +
      0.006618954 * e ^ 2 * Real.sqrt Jy * Real.sin (θy + 2 * f) := by rfl

/-- Approximate synodic `Z` coordinate (`\label{zf}`, lines 1302–1318). -/
noncomputable def earthMoonApproxZ (e Jy Jz θy θz f : ℝ) : ℝ :=
  -0.037811696 * Real.sqrt Jy * Real.sqrt Jz * Real.sin (θy - θz) -
    0.005705595 * Jy * Real.sqrt Jz * Real.sin (2 * θy - θz) -
    0.14171043 * Real.sqrt Jz * Real.sin θz + 0.039184292 * e ^ 2 * Real.sqrt Jz * Real.sin θz -
    0.0013614348 * Jy * Real.sqrt Jz * Real.sin θz -
    0.0068725065 * (Jz * Real.sqrt Jz) * Real.sin θz -
    0.0027392183 * (Jz * Real.sqrt Jz) * Real.sin (3 * θz) -
    0.012122967 * Real.sqrt Jy * Real.sqrt Jz * Real.sin (θy + θz) -
    0.0051006101 * Jy * Real.sqrt Jz * Real.sin (2 * θy + θz) -
    0.019654877 * e ^ 2 * Real.sqrt Jz * Real.sin (θz - 2 * f) -
    0.019284097 * e * Real.sqrt Jy * Real.sqrt Jz * Real.sin (θy - θz - f) +
    0.053069093 * e * Real.sqrt Jz * Real.sin (θz - f) +
    0.0081153711 * e * Real.sqrt Jy * Real.sqrt Jz * Real.sin (θy + θz - f) -
    0.018253022 * e * Real.sqrt Jy * Real.sqrt Jz * Real.sin (θy - θz + f) -
    0.083071445 * e * Real.sqrt Jz * Real.sin (θz + f) -
    0.020585513 * e * Real.sqrt Jy * Real.sqrt Jz * Real.sin (θy + θz + f) -
    0.0049915983 * e ^ 2 * Real.sqrt Jz * Real.sin (θz + 2 * f)

theorem earthMoonApproxZ_def : earthMoonApproxZ = fun e Jy Jz θy θz f : ℝ ↦
    -0.037811696 * Real.sqrt Jy * Real.sqrt Jz * Real.sin (θy - θz) -
      0.005705595 * Jy * Real.sqrt Jz * Real.sin (2 * θy - θz) -
      0.14171043 * Real.sqrt Jz * Real.sin θz + 0.039184292 * e ^ 2 * Real.sqrt Jz * Real.sin θz -
      0.0013614348 * Jy * Real.sqrt Jz * Real.sin θz -
      0.0068725065 * (Jz * Real.sqrt Jz) * Real.sin θz -
      0.0027392183 * (Jz * Real.sqrt Jz) * Real.sin (3 * θz) -
      0.012122967 * Real.sqrt Jy * Real.sqrt Jz * Real.sin (θy + θz) -
      0.0051006101 * Jy * Real.sqrt Jz * Real.sin (2 * θy + θz) -
      0.019654877 * e ^ 2 * Real.sqrt Jz * Real.sin (θz - 2 * f) -
      0.019284097 * e * Real.sqrt Jy * Real.sqrt Jz * Real.sin (θy - θz - f) +
      0.053069093 * e * Real.sqrt Jz * Real.sin (θz - f) +
      0.0081153711 * e * Real.sqrt Jy * Real.sqrt Jz * Real.sin (θy + θz - f) -
      0.018253022 * e * Real.sqrt Jy * Real.sqrt Jz * Real.sin (θy - θz + f) -
      0.083071445 * e * Real.sqrt Jz * Real.sin (θz + f) -
      0.020585513 * e * Real.sqrt Jy * Real.sqrt Jz * Real.sin (θy + θz + f) -
      0.0049915983 * e ^ 2 * Real.sqrt Jz * Real.sin (θz + 2 * f) := by rfl

@[simp] theorem earthMoonApproxZ_apply (e Jy Jz θy θz f : ℝ) : earthMoonApproxZ e Jy Jz θy θz f =
    -0.037811696 * Real.sqrt Jy * Real.sqrt Jz * Real.sin (θy - θz) -
      0.005705595 * Jy * Real.sqrt Jz * Real.sin (2 * θy - θz) -
      0.14171043 * Real.sqrt Jz * Real.sin θz + 0.039184292 * e ^ 2 * Real.sqrt Jz * Real.sin θz -
      0.0013614348 * Jy * Real.sqrt Jz * Real.sin θz -
      0.0068725065 * (Jz * Real.sqrt Jz) * Real.sin θz -
      0.0027392183 * (Jz * Real.sqrt Jz) * Real.sin (3 * θz) -
      0.012122967 * Real.sqrt Jy * Real.sqrt Jz * Real.sin (θy + θz) -
      0.0051006101 * Jy * Real.sqrt Jz * Real.sin (2 * θy + θz) -
      0.019654877 * e ^ 2 * Real.sqrt Jz * Real.sin (θz - 2 * f) -
      0.019284097 * e * Real.sqrt Jy * Real.sqrt Jz * Real.sin (θy - θz - f) +
      0.053069093 * e * Real.sqrt Jz * Real.sin (θz - f) +
      0.0081153711 * e * Real.sqrt Jy * Real.sqrt Jz * Real.sin (θy + θz - f) -
      0.018253022 * e * Real.sqrt Jy * Real.sqrt Jz * Real.sin (θy - θz + f) -
      0.083071445 * e * Real.sqrt Jz * Real.sin (θz + f) -
      0.020585513 * e * Real.sqrt Jy * Real.sqrt Jz * Real.sin (θy + θz + f) -
      0.0049915983 * e ^ 2 * Real.sqrt Jz * Real.sin (θz + 2 * f) := by rfl

/-- Approximate synodic 3D position vector `(X, Y, Z) : V3` from `\label{xf}`–`\label{zf}`. -/
noncomputable def earthMoonApproxPos (e Jy Jz θy θz f : ℝ) : V3 :=
  !₂[earthMoonApproxX e Jy Jz θy θz f, earthMoonApproxY e Jy Jz θy θz f,
    earthMoonApproxZ e Jy Jz θy θz f]

theorem earthMoonApproxPos_def : earthMoonApproxPos = fun e Jy Jz θy θz f : ℝ ↦
    !₂[earthMoonApproxX e Jy Jz θy θz f, earthMoonApproxY e Jy Jz θy θz f,
      earthMoonApproxZ e Jy Jz θy θz f] := by rfl

theorem earthMoonApproxPos_eq (e Jy Jz θy θz f : ℝ) : earthMoonApproxPos e Jy Jz θy θz f =
    !₂[earthMoonApproxX e Jy Jz θy θz f, earthMoonApproxY e Jy Jz θy θz f,
      earthMoonApproxZ e Jy Jz θy θz f] := by rfl

/-! ### 4. Structural properties, symmetries, and periodicity vs. non-periodicity -/

/-- Collapse to the Earth–Moon `L₁` equilibrium position `(-0.83691513, 0, 0)` when
`J_y = 0, J_z = 0`. -/
@[simp] theorem earthMoonApproxPos_equilibrium (e θy θz f : ℝ) :
    earthMoonApproxPos e 0 0 θy θz f = !₂[-0.83691513, 0, 0] := by
  rw [earthMoonApproxPos_eq]
  simp only [earthMoonApproxX_apply, earthMoonApproxY_apply, earthMoonApproxZ_apply,
    Real.sqrt_zero, mul_zero, zero_mul, sub_zero, add_zero]

/-- In the circular problem (`e = 0`), `earthMoonApproxPos` is independent of the true anomaly `f`.
-/
theorem earthMoonApproxPos_ecc_zero_indep_f (Jy Jz θy θz f₁ f₂ : ℝ) :
    earthMoonApproxPos 0 Jy Jz θy θz f₁ = earthMoonApproxPos 0 Jy Jz θy θz f₂ := by
  rw [earthMoonApproxPos_eq, earthMoonApproxPos_eq]
  simp only [earthMoonApproxX_apply, earthMoonApproxY_apply, earthMoonApproxZ_apply, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, sub_zero, add_zero]

/-- Planar Lyapunov invariance: when `J_z = 0`, `Z = 0` identically (`Section 5.2`, line 880). -/
theorem earthMoonApproxZ_planar (e Jy θy θz f : ℝ) :
    earthMoonApproxZ e Jy 0 θy θz f = 0 := by
  simp only [earthMoonApproxZ_apply, Real.sqrt_zero, mul_zero, zero_mul, sub_zero, add_zero]

/-- Coordinate form of `earthMoonApproxZ_planar` on `earthMoonApproxPos`. -/
@[simp] theorem earthMoonApproxPos_planar_z_eq_zero (e Jy θy θz f : ℝ) :
    (earthMoonApproxPos e Jy 0 θy θz f) 2 = 0 := by
  rw [earthMoonApproxPos_eq]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, earthMoonApproxZ_planar]

/-- On the planar Lyapunov manifold `J_z = 0`, `earthMoonApproxPos` is independent of `θ_z`. -/
theorem earthMoonApproxPos_planar_indep_thetaZ (e Jy θy θz₁ θz₂ f : ℝ) :
    earthMoonApproxPos e Jy 0 θy θz₁ f = earthMoonApproxPos e Jy 0 θy θz₂ f := by
  rw [earthMoonApproxPos_eq, earthMoonApproxPos_eq]
  simp only [earthMoonApproxX_apply, earthMoonApproxY_apply, earthMoonApproxZ_planar, mul_zero,
    zero_mul, sub_zero, add_zero]

/-- Exact circular vertical Lyapunov (`e = 0, J_y = 0`) horizontal `X` formula (`Section 5.3`). -/
theorem earthMoonApproxX_vertical_circ (Jz θy θz f : ℝ) : earthMoonApproxX 0 0 Jz θy θz f =
    -0.83691513 - 0.028684328 * Jz + 0.012054911 * Jz * Real.cos (2 * θz) := by
  simp only [earthMoonApproxX_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.sqrt_zero, mul_zero, zero_mul, sub_zero, add_zero]

/-- Exact circular vertical Lyapunov (`e = 0, J_y = 0`) horizontal `Y` formula (`Section 5.3`). -/
theorem earthMoonApproxY_vertical_circ (Jz θy θz f : ℝ) : earthMoonApproxY 0 0 Jz θy θz f =
    -0.01330702 * Jz * Real.cos θz * Real.sin θz := by
  simp only [earthMoonApproxY_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.sqrt_zero, mul_zero, zero_mul, sub_zero, add_zero, zero_sub]; ring

/-- Non-constancy of `X` along circular vertical Lyapunov orbits (`J_y = 0, J_z > 0`, line 942). -/
theorem earthMoonApproxX_vertical_circ_nonconst {Jz : ℝ} (hJz : 0 < Jz) :
    earthMoonApproxX 0 0 Jz 0 0 0 ≠ earthMoonApproxX 0 0 Jz 0 (Real.pi / 2) 0 := by
  rw [earthMoonApproxX_vertical_circ, earthMoonApproxX_vertical_circ, mul_zero, Real.cos_zero,
    show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  intro h
  exact hJz.ne' ((mul_eq_zero.mp (by linarith : (0.024109822 : ℝ) * Jz = 0)).resolve_left
    (by norm_num))

/-- Non-constancy of `Y` along circular vertical Lyapunov orbits (`J_y = 0, J_z > 0`, line 942). -/
theorem earthMoonApproxY_vertical_circ_nonconst {Jz : ℝ} (hJz : 0 < Jz) :
    earthMoonApproxY 0 0 Jz 0 (Real.pi / 4) 0 ≠ 0 := by
  rw [earthMoonApproxY_vertical_circ, Real.cos_pi_div_four, Real.sin_pi_div_four,
    show -0.01330702 * Jz * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = -0.00665351 * Jz by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]]
  exact mul_ne_zero (by norm_num) hJz.ne'

private lemma sin_sub_pi (x : ℝ) : Real.sin (x - Real.pi) = -Real.sin x := by
  rw [sub_eq_add_neg, Real.sin_add, Real.sin_neg, Real.cos_neg, Real.sin_pi, Real.cos_pi]; ring

private lemma cos_two_pi_shift (a : ℝ) : Real.cos (a + 2 * Real.pi) = Real.cos a := by
  simpa only [one_mul, Int.cast_one] using Real.cos_add_int_mul_two_pi a 1

private lemma sin_two_pi_shift (a : ℝ) : Real.sin (a + 2 * Real.pi) = Real.sin a := by
  simpa only [one_mul, Int.cast_one] using Real.sin_add_int_mul_two_pi a 1

private lemma cos_sub_two_add_pi (a b : ℝ) :
    Real.cos (a - 2 * (b + Real.pi)) = Real.cos (a - 2 * b) := by
  rw [show a - 2 * (b + Real.pi) = (a - 2 * b) + (-1 : ℤ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi]

private lemma cos_two_add_pi (b : ℝ) : Real.cos (2 * (b + Real.pi)) = Real.cos (2 * b) := by
  rw [show 2 * (b + Real.pi) = 2 * b + 2 * Real.pi by ring, cos_two_pi_shift]

private lemma cos_add_two_add_pi (a b : ℝ) :
    Real.cos (a + 2 * (b + Real.pi)) = Real.cos (a + 2 * b) := by
  rw [show a + 2 * (b + Real.pi) = (a + 2 * b) + 2 * Real.pi by ring, cos_two_pi_shift]

private lemma cos_two_add_pi_sub (b c : ℝ) :
    Real.cos (2 * (b + Real.pi) - c) = Real.cos (2 * b - c) := by
  rw [show 2 * (b + Real.pi) - c = (2 * b - c) + 2 * Real.pi by ring, cos_two_pi_shift]

private lemma cos_two_add_pi_add (b c : ℝ) :
    Real.cos (2 * (b + Real.pi) + c) = Real.cos (2 * b + c) := by
  rw [show 2 * (b + Real.pi) + c = (2 * b + c) + 2 * Real.pi by ring, cos_two_pi_shift]

private lemma sin_sub_two_add_pi (a b : ℝ) :
    Real.sin (a - 2 * (b + Real.pi)) = Real.sin (a - 2 * b) := by
  rw [show a - 2 * (b + Real.pi) = (a - 2 * b) + (-1 : ℤ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_int_mul_two_pi]

private lemma sin_add_two_add_pi (a b : ℝ) :
    Real.sin (a + 2 * (b + Real.pi)) = Real.sin (a + 2 * b) := by
  rw [show a + 2 * (b + Real.pi) = (a + 2 * b) + 2 * Real.pi by ring, sin_two_pi_shift]

private lemma sin_two_add_pi_sub (b c : ℝ) :
    Real.sin (2 * (b + Real.pi) - c) = Real.sin (2 * b - c) := by
  rw [show 2 * (b + Real.pi) - c = (2 * b - c) + 2 * Real.pi by ring, sin_two_pi_shift]

private lemma sin_two_add_pi_add (b c : ℝ) :
    Real.sin (2 * (b + Real.pi) + c) = Real.sin (2 * b + c) := by
  rw [show 2 * (b + Real.pi) + c = (2 * b + c) + 2 * Real.pi by ring, sin_two_pi_shift]

private lemma sin_three_add_pi (b : ℝ) : Real.sin (3 * (b + Real.pi)) = -Real.sin (3 * b) := by
  rw [show 3 * (b + Real.pi) = (3 * b + Real.pi) + 2 * Real.pi by ring, sin_two_pi_shift,
    Real.sin_add_pi]

private lemma sin_sub_add_pi (a b : ℝ) : Real.sin (a - (b + Real.pi)) = -Real.sin (a - b) := by
  rw [show a - (b + Real.pi) = (a - b) - Real.pi by ring, sin_sub_pi]

private lemma sin_add_add_pi (a b : ℝ) : Real.sin (a + (b + Real.pi)) = -Real.sin (a + b) := by
  rw [show a + (b + Real.pi) = (a + b) + Real.pi by ring, Real.sin_add_pi]

private lemma sin_add_pi_sub (a c : ℝ) : Real.sin (a + Real.pi - c) = -Real.sin (a - c) := by
  rw [show a + Real.pi - c = (a - c) + Real.pi by ring, Real.sin_add_pi]

private lemma sin_add_pi_add (a c : ℝ) : Real.sin (a + Real.pi + c) = -Real.sin (a + c) := by
  rw [show a + Real.pi + c = (a + c) + Real.pi by ring, Real.sin_add_pi]

private lemma sin_sub_add_pi_sub (a b c : ℝ) :
    Real.sin (a - (b + Real.pi) - c) = -Real.sin (a - b - c) := by
  rw [show a - (b + Real.pi) - c = (a - b - c) - Real.pi by ring, sin_sub_pi]

private lemma sin_add_add_pi_sub (a b c : ℝ) :
    Real.sin (a + (b + Real.pi) - c) = -Real.sin (a + b - c) := by
  rw [show a + (b + Real.pi) - c = (a + b - c) + Real.pi by ring, Real.sin_add_pi]

private lemma sin_sub_add_pi_add (a b c : ℝ) :
    Real.sin (a - (b + Real.pi) + c) = -Real.sin (a - b + c) := by
  rw [show a - (b + Real.pi) + c = (a - b + c) - Real.pi by ring, sin_sub_pi]

private lemma sin_add_add_pi_add (a b c : ℝ) :
    Real.sin (a + (b + Real.pi) + c) = -Real.sin (a + b + c) := by
  rw [show a + (b + Real.pi) + c = (a + b + c) + Real.pi by ring, Real.sin_add_pi]

/-- Vertical reflection symmetry of the full 3D series under `θ_z ↦ θ_z + π`: `X` and `Y` are
invariant while `Z` changes sign (`(X, Y, Z) ↦ (X, Y, -Z)`). -/
theorem earthMoonApproxPos_add_pi_thetaZ (e Jy Jz θy θz f : ℝ) :
    earthMoonApproxPos e Jy Jz θy (θz + Real.pi) f =
      !₂[earthMoonApproxX e Jy Jz θy θz f, earthMoonApproxY e Jy Jz θy θz f,
        -earthMoonApproxZ e Jy Jz θy θz f] := by
  rw [earthMoonApproxPos_eq, v3_ext_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  refine ⟨?_, ?_, ?_⟩
  · simp only [earthMoonApproxX_apply, cos_sub_two_add_pi, cos_two_add_pi, cos_add_two_add_pi,
      cos_two_add_pi_sub, cos_two_add_pi_add]
  · simp only [earthMoonApproxY_apply, Real.cos_add_pi, Real.sin_add_pi, sin_sub_two_add_pi,
      sin_add_two_add_pi, sin_two_add_pi_sub, sin_two_add_pi_add]; ring
  · simp only [earthMoonApproxZ_apply, Real.sin_add_pi, sin_three_add_pi, sin_sub_add_pi,
      sin_add_add_pi, sin_add_pi_sub, sin_add_pi_add, sin_sub_add_pi_sub, sin_add_add_pi_sub,
      sin_sub_add_pi_add, sin_add_add_pi_add]; ring

/-- Northern vs. southern halo `Z`-reflection symmetry (line 995): substituting `θ_y = ν ± π/2`,
`θ_z = ν` relates the two halo branches via `(X, Y, -Z)` under a half-period phase shift
`ν ↦ ν + π`. -/
theorem earthMoonApproxPos_halo_north_south_Z_reflection (e Jy Jz ν f : ℝ) :
    earthMoonApproxPos e Jy Jz ((ν + Real.pi) - Real.pi / 2) (ν + Real.pi) f =
      !₂[earthMoonApproxX e Jy Jz (ν + Real.pi / 2) ν f,
        earthMoonApproxY e Jy Jz (ν + Real.pi / 2) ν f,
        -earthMoonApproxZ e Jy Jz (ν + Real.pi / 2) ν f] := by
  rw [show (ν + Real.pi) - Real.pi / 2 = ν + Real.pi / 2 by ring]
  exact earthMoonApproxPos_add_pi_thetaZ e Jy Jz (ν + Real.pi / 2) ν f

private lemma cos_neg_add (a b : ℝ) : Real.cos (-a + -b) = Real.cos (a + b) := by
  rw [show -a + -b = -(a + b) by ring, Real.cos_neg]

private lemma cos_neg_sub (a b : ℝ) : Real.cos (-a - -b) = Real.cos (a - b) := by
  rw [show -a - -b = -(a - b) by ring, Real.cos_neg]

private lemma sin_neg_add (a b : ℝ) : Real.sin (-a + -b) = -Real.sin (a + b) := by
  rw [show -a + -b = -(a + b) by ring, Real.sin_neg]

private lemma sin_neg_sub (a b : ℝ) : Real.sin (-a - -b) = -Real.sin (a - b) := by
  rw [show -a - -b = -(a - b) by ring, Real.sin_neg]

private lemma sin_neg_sub_sub (a b c : ℝ) : Real.sin (-a - -b - -c) = -Real.sin (a - b - c) := by
  rw [show -a - -b - -c = -(a - b - c) by ring, Real.sin_neg]

private lemma sin_neg_add_sub (a b c : ℝ) : Real.sin (-a + -b - -c) = -Real.sin (a + b - c) := by
  rw [show -a + -b - -c = -(a + b - c) by ring, Real.sin_neg]

private lemma sin_neg_sub_add (a b c : ℝ) : Real.sin (-a - -b + -c) = -Real.sin (a - b + c) := by
  rw [show -a - -b + -c = -(a - b + c) by ring, Real.sin_neg]

private lemma sin_neg_add_add (a b c : ℝ) : Real.sin (-a + -b + -c) = -Real.sin (a + b + c) := by
  rw [show -a + -b + -c = -(a + b + c) by ring, Real.sin_neg]

/-- Full time-reversal parity of `earthMoonApproxPos` under `(θ_y, θ_z, f) ↦ (-θ_y, -θ_z, -f)`:
`X` is even while `Y` and `Z` are odd. -/
theorem earthMoonApproxPos_neg_angles_neg_f (e Jy Jz θy θz f : ℝ) :
    earthMoonApproxPos e Jy Jz (-θy) (-θz) (-f) =
      !₂[earthMoonApproxX e Jy Jz θy θz f, -earthMoonApproxY e Jy Jz θy θz f,
        -earthMoonApproxZ e Jy Jz θy θz f] := by
  rw [earthMoonApproxPos_eq, v3_ext_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  refine ⟨?_, ?_, ?_⟩
  · simp only [earthMoonApproxX_apply, mul_neg, Real.cos_neg, cos_neg_sub, cos_neg_add]
  · simp only [earthMoonApproxY_apply, mul_neg, Real.cos_neg, Real.sin_neg, sin_neg_sub,
      sin_neg_add]; ring
  · simp only [earthMoonApproxZ_apply, mul_neg, Real.sin_neg, sin_neg_sub, sin_neg_add,
      sin_neg_sub_sub, sin_neg_add_sub, sin_neg_sub_add, sin_neg_add_add]; ring

/-- Even/odd parity `X(-f) = X(f)`, `Y(-f) = -Y(f)`, `Z(f) = 0` along any planar Lyapunov curve
`f ↦ earthMoonApproxPos e J_y 0 (κ_y f) 0 f`. -/
theorem earthMoonApproxPos_planar_parity (e Jy κy f : ℝ) :
    let pos : ℝ → V3 := fun s ↦ earthMoonApproxPos e Jy 0 (κy * s) 0 s
    (pos (-f)) 0 = (pos f) 0 ∧ (pos (-f)) 1 = -(pos f) 1 ∧ (pos f) 2 = 0 := by
  intro pos
  have hneg := earthMoonApproxPos_neg_angles_neg_f e Jy 0 (κy * f) 0 f
  rw [neg_zero] at hneg
  dsimp only [pos]
  rw [show κy * -f = -(κy * f) by ring, hneg]
  simp only [earthMoonApproxPos_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, earthMoonApproxZ_planar, and_self]

/-- Smoothness (`DifferentiableAt ℝ`) of the planar Lyapunov approximate trajectory `pos(f)`. -/
theorem differentiableAt_earthMoonApproxPos_planar (e Jy κy f : ℝ) :
    DifferentiableAt ℝ (fun s ↦ earthMoonApproxPos e Jy 0 (κy * s) 0 s) f := by
  have hx : DifferentiableAt ℝ (fun s ↦ earthMoonApproxX e Jy 0 (κy * s) 0 s) f := by
    simp only [earthMoonApproxX_def]; fun_prop
  have hy : DifferentiableAt ℝ (fun s ↦ earthMoonApproxY e Jy 0 (κy * s) 0 s) f := by
    simp only [earthMoonApproxY_def]; fun_prop
  have hz : DifferentiableAt ℝ (fun s ↦ earthMoonApproxZ e Jy 0 (κy * s) 0 s) f := by
    simp only [earthMoonApproxZ_planar]; fun_prop
  have hpi : DifferentiableAt ℝ (fun s ↦ ![earthMoonApproxX e Jy 0 (κy * s) 0 s,
      earthMoonApproxY e Jy 0 (κy * s) 0 s, earthMoonApproxZ e Jy 0 (κy * s) 0 s]) f := by
    rw [differentiableAt_pi]; intro i; fin_cases i <;> assumption
  let toV3 : (Fin 3 → ℝ) →L[ℝ] V3 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  exact toV3.differentiableAt.comp f hpi

/-- Perpendicular crossing symmetry at `f = 0` (`\label{err2b}`, Section 6): for any planar
Lyapunov orbit `pos(f) = earthMoonApproxPos e J_y 0 (κ_y f) 0 f`, we have
`Y(0) = Z(0) = X'(0) = Z'(0) = 0`, matching `IsSymmetricPlanarIC (pos 0, deriv pos 0)`. -/
theorem earthMoonApproxPos_planar_initial_conditions (e Jy κy : ℝ) :
    let pos : ℝ → V3 := fun s ↦ earthMoonApproxPos e Jy 0 (κy * s) 0 s
    (pos 0) 1 = 0 ∧ (pos 0) 2 = 0 ∧ deriv pos 0 0 = 0 ∧ deriv pos 0 2 = 0 ∧
      IsSymmetricPlanarIC (pos 0, deriv pos 0) := by
  intro pos
  have hy0 : (pos 0) 1 = 0 := by
    have h := (earthMoonApproxPos_planar_parity e Jy κy 0).2.1
    rw [neg_zero] at h; linarith
  have hz0 : (pos 0) 2 = 0 := (earthMoonApproxPos_planar_parity e Jy κy 0).2.2
  have hdiff : DifferentiableAt ℝ pos 0 := differentiableAt_earthMoonApproxPos_planar e Jy κy 0
  have hdiffX : DifferentiableAt ℝ (fun s ↦ (pos s) 0) 0 :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).differentiableAt.comp 0 hdiff
  have hx' : deriv pos 0 0 = 0 := by
    rw [deriv_v3_apply hdiff 0]
    have hd1 : HasDerivAt (fun s ↦ (pos s) 0) (deriv (fun s ↦ (pos s) 0) 0) 0 := hdiffX.hasDerivAt
    have hneg0 : HasDerivAt (fun s : ℝ ↦ -s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have hd2 : HasDerivAt (fun s ↦ (pos (-s)) 0) (-deriv (fun s ↦ (pos s) 0) 0) 0 := by
      have hcomp := hd1.comp_of_eq 0 hneg0 (neg_zero : (-0 : ℝ) = 0).symm
      simpa only [Function.comp_def, mul_neg_one] using hcomp
    have heq : (fun s ↦ (pos (-s)) 0) = fun s ↦ (pos s) 0 :=
      funext fun s ↦ (earthMoonApproxPos_planar_parity e Jy κy s).1
    rw [heq] at hd2
    linarith [hd1.unique hd2]
  have hz' : deriv pos 0 2 = 0 := by
    rw [deriv_v3_apply hdiff 2,
      show (fun s ↦ (pos s) 2) = fun _ ↦ (0 : ℝ) from
        funext fun s ↦ (earthMoonApproxPos_planar_parity e Jy κy s).2.2,
      deriv_const]
  exact ⟨hy0, hz0, hx', hz', by simp only [isSymmetricPlanarIC_iff, hy0, hz0, hx', hz', and_self]⟩

private lemma two_mul_add_int_two_pi (x : ℝ) (k : ℤ) :
    2 * (x + (k : ℝ) * (2 * Real.pi)) = 2 * x + ((2 * k : ℤ) : ℝ) * (2 * Real.pi) := by
  push_cast; ring

private lemma three_mul_add_int_two_pi (x : ℝ) (k : ℤ) :
    3 * (x + (k : ℝ) * (2 * Real.pi)) = 3 * x + ((3 * k : ℤ) : ℝ) * (2 * Real.pi) := by
  push_cast; ring

private lemma add_int_two_pi_add (x y : ℝ) (k₁ k₂ : ℤ) :
    (x + (k₁ : ℝ) * (2 * Real.pi)) + (y + (k₂ : ℝ) * (2 * Real.pi)) =
      (x + y) + ((k₁ + k₂ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring

private lemma add_int_two_pi_sub (x y : ℝ) (k₁ k₂ : ℤ) :
    (x + (k₁ : ℝ) * (2 * Real.pi)) - (y + (k₂ : ℝ) * (2 * Real.pi)) =
      (x - y) + ((k₁ - k₂ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring

/-- Integer `2π`-shift invariance of `earthMoonApproxPos` in all three angular arguments
`(θ_y, θ_z, f)`. -/
theorem earthMoonApproxPos_add_int_mul_two_pi (e Jy Jz θy θz f : ℝ) (ky kz kf : ℤ) :
    earthMoonApproxPos e Jy Jz (θy + (ky : ℝ) * (2 * Real.pi))
      (θz + (kz : ℝ) * (2 * Real.pi)) (f + (kf : ℝ) * (2 * Real.pi)) =
      earthMoonApproxPos e Jy Jz θy θz f := by
  rw [earthMoonApproxPos_eq, earthMoonApproxPos_eq, v3_ext_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  refine ⟨?_, ?_, ?_⟩
  · simp only [earthMoonApproxX_apply, two_mul_add_int_two_pi, three_mul_add_int_two_pi,
      add_int_two_pi_add, add_int_two_pi_sub, Real.cos_add_int_mul_two_pi]
  · simp only [earthMoonApproxY_apply, two_mul_add_int_two_pi, three_mul_add_int_two_pi,
      add_int_two_pi_add, add_int_two_pi_sub, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]
  · simp only [earthMoonApproxZ_apply, two_mul_add_int_two_pi, three_mul_add_int_two_pi,
      add_int_two_pi_add, add_int_two_pi_sub, Real.sin_add_int_mul_two_pi]

private lemma commensurable_mul_shift {ω : ℝ} {m : ℤ} {n : ℕ} (hn : n ≠ 0)
    (hω : ω = (m : ℝ) / (n : ℝ)) (f : ℝ) :
    ω * (f + 2 * Real.pi * (n : ℝ)) = ω * f + (m : ℝ) * (2 * Real.pi) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [hω]; field_simp [hn']

/-- Exact `2π n`-periodicity of planar Lyapunov approximate orbits (`J_z = 0`) when `κ_y = m / n`
(`lines 732–733, 901–907`). -/
theorem earthMoonApproxPos_planar_periodic_of_commensurable {e Jy κy : ℝ} {m : ℤ} {n : ℕ}
    (hn : n ≠ 0) (hκ : κy = (m : ℝ) / (n : ℝ)) :
    Function.Periodic (fun f ↦ earthMoonApproxPos e Jy 0 (κy * f) 0 f) (2 * Real.pi * (n : ℝ)) := by
  intro f
  have h1 := commensurable_mul_shift hn hκ f
  have h2 : (0 : ℝ) = 0 + ((0 : ℤ) : ℝ) * (2 * Real.pi) := by simp
  have h3 : f + 2 * Real.pi * (n : ℝ) = f + ((n : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  dsimp only
  calc
    earthMoonApproxPos e Jy 0 (κy * (f + 2 * Real.pi * (n : ℝ))) 0 (f + 2 * Real.pi * (n : ℝ))
      = earthMoonApproxPos e Jy 0 (κy * f + (m : ℝ) * (2 * Real.pi))
          (0 + ((0 : ℤ) : ℝ) * (2 * Real.pi)) (f + ((n : ℤ) : ℝ) * (2 * Real.pi)) := by
        rw [h1, h3]; nth_rw 2 [h2]
    _ = earthMoonApproxPos e Jy 0 (κy * f) 0 f :=
        earthMoonApproxPos_add_int_mul_two_pi e Jy 0 (κy * f) 0 f m 0 n

/-- Exact `2π n`-periodicity of vertical Lyapunov approximate orbits (`J_y = 0`) when
`κ_z = m / n`. -/
theorem earthMoonApproxPos_vertical_periodic_of_commensurable {e Jz κz : ℝ} {m : ℤ} {n : ℕ}
    (hn : n ≠ 0) (hκ : κz = (m : ℝ) / (n : ℝ)) :
    Function.Periodic (fun f ↦ earthMoonApproxPos e 0 Jz 0 (κz * f) f) (2 * Real.pi * (n : ℝ)) := by
  intro f
  have h1 : (0 : ℝ) = 0 + ((0 : ℤ) : ℝ) * (2 * Real.pi) := by simp
  have h2 := commensurable_mul_shift hn hκ f
  have h3 : f + 2 * Real.pi * (n : ℝ) = f + ((n : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  dsimp only
  calc
    earthMoonApproxPos e 0 Jz 0 (κz * (f + 2 * Real.pi * (n : ℝ))) (f + 2 * Real.pi * (n : ℝ))
      = earthMoonApproxPos e 0 Jz (0 + ((0 : ℤ) : ℝ) * (2 * Real.pi))
          (κz * f + (m : ℝ) * (2 * Real.pi)) (f + ((n : ℤ) : ℝ) * (2 * Real.pi)) := by
        rw [h2, h3]; nth_rw 2 [h1]
    _ = earthMoonApproxPos e 0 Jz 0 (κz * f) f :=
        earthMoonApproxPos_add_int_mul_two_pi e 0 Jz 0 (κz * f) f 0 m n

/-- Exact `2π n`-periodicity of northern/southern halo approximate orbits (`θ_y = Ω_H f + ψ`,
`θ_z = Ω_H f`, e.g. `ψ = ±π/2`) when `Ω_H = m / n`. -/
theorem earthMoonApproxPos_halo_periodic_of_commensurable {e Jy Jz ΩH ψ : ℝ} {m : ℤ} {n : ℕ}
    (hn : n ≠ 0) (hΩ : ΩH = (m : ℝ) / (n : ℝ)) :
    Function.Periodic (fun f ↦ earthMoonApproxPos e Jy Jz (ΩH * f + ψ) (ΩH * f) f)
      (2 * Real.pi * (n : ℝ)) := by
  intro f
  have h2 := commensurable_mul_shift hn hΩ f
  have h1 : ΩH * (f + 2 * Real.pi * (n : ℝ)) + ψ = (ΩH * f + ψ) + (m : ℝ) * (2 * Real.pi) := by
    rw [h2]; ring
  have h3 : f + 2 * Real.pi * (n : ℝ) = f + ((n : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  dsimp only
  rw [h1, h2, h3]
  exact earthMoonApproxPos_add_int_mul_two_pi e Jy Jz (ΩH * f + ψ) (ΩH * f) f m m n

private lemma intervalIntegrable_sum_fn {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, intervalIntegrable_const]
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, intervalIntegral.integral_zero]
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hs := intervalIntegrable_sum_fn s f a b fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hs,
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma abs_integral_cos_mul_le (μ L : ℝ) (hμ : μ ≠ 0) :
    |∫ x in (0 : ℝ)..L, Real.cos (μ * x)| ≤ 1 / |μ| := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun y : ℝ ↦ Real.sin (μ * y) / μ) (Real.cos (μ * x)) x := fun x _ ↦ by
    have hs := (Real.hasDerivAt_sin (μ * x)).scomp x ((hasDerivAt_id x).const_mul μ)
    refine (hs.div_const μ).congr_deriv ?_
    simp only [smul_eq_mul, mul_one]
    field_simp [hμ]
  have hint : IntervalIntegrable (fun x ↦ Real.cos (μ * x)) MeasureTheory.volume 0 L :=
    (Continuous.comp Real.continuous_cos (continuous_const.mul continuous_id)).intervalIntegrable
      0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, mul_zero, Real.sin_zero, zero_div,
    sub_zero, abs_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg μ)

private lemma integral_cos_prod_bound {n : ℕ} (A ω : Fin n → ℝ) (i₀ : Fin n) (L : ℝ)
    (hω0 : ∀ i, ω i ≠ 0) (hω_abs : ∀ i j, i ≠ j → |ω i| ≠ |ω j|)
    (hsum : ∀ x : ℝ, (∑ i, A i * Real.cos (ω i * x)) = 0) :
    |A i₀ / 2| * |L| ≤ |A i₀ / 2| / |2 * ω i₀| +
      ∑ j ∈ Finset.univ.erase i₀, |A j / 2| * (1 / |ω i₀ - ω j| + 1 / |ω i₀ + ω j|) := by
  have h2ω : 2 * ω i₀ ≠ 0 := mul_ne_zero two_ne_zero (hω0 i₀)
  have hsub_ne : ∀ j ∈ Finset.univ.erase i₀, ω i₀ - ω j ≠ 0 := fun j hj h ↦
    hω_abs i₀ j (Finset.ne_of_mem_erase hj).symm (by rw [sub_eq_zero.mp h])
  have hadd_ne : ∀ j ∈ Finset.univ.erase i₀, ω i₀ + ω j ≠ 0 := fun j hj h ↦
    hω_abs i₀ j (Finset.ne_of_mem_erase hj).symm (by rw [show ω i₀ = -ω j by linarith, abs_neg])
  have hint_cos (μ : ℝ) : IntervalIntegrable (fun x ↦ Real.cos (μ * x)) MeasureTheory.volume 0 L :=
    (Continuous.comp Real.continuous_cos (continuous_const.mul continuous_id)).intervalIntegrable
      0 L
  have hsplit : ∀ x : ℝ, A i₀ / 2 + (A i₀ / 2 * Real.cos ((2 * ω i₀) * x) +
      ∑ j ∈ Finset.univ.erase i₀,
        (A j / 2 * Real.cos ((ω i₀ - ω j) * x) + A j / 2 * Real.cos ((ω i₀ + ω j) * x))) = 0 := by
    intro x
    have hx := congrArg (Real.cos (ω i₀ * x) * ·) (hsum x)
    rw [Finset.mul_sum, mul_zero] at hx
    have h0 : ∑ j, A j * (Real.cos (ω i₀ * x) * Real.cos (ω j * x)) = 0 := by
      simpa only [mul_left_comm] using hx
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h0
    have hdiag : A i₀ * (Real.cos (ω i₀ * x) * Real.cos (ω i₀ * x)) =
        A i₀ / 2 + A i₀ / 2 * Real.cos ((2 * ω i₀) * x) := by
      have hsq := Real.two_mul_cos_mul_cos (ω i₀ * x) (ω i₀ * x)
      rw [sub_self, Real.cos_zero, show ω i₀ * x + ω i₀ * x = (2 * ω i₀) * x by ring] at hsq
      linear_combination (A i₀ / 2) * hsq
    have hoff : ∀ j ∈ Finset.univ.erase i₀, A j * (Real.cos (ω i₀ * x) * Real.cos (ω j * x)) =
        A j / 2 * Real.cos ((ω i₀ - ω j) * x) + A j / 2 * Real.cos ((ω i₀ + ω j) * x) := by
      intro j _
      have hm := Real.two_mul_cos_mul_cos (ω i₀ * x) (ω j * x)
      rw [show ω i₀ * x - ω j * x = (ω i₀ - ω j) * x by ring,
        show ω i₀ * x + ω j * x = (ω i₀ + ω j) * x by ring] at hm
      linear_combination (A j / 2) * hm
    rw [hdiag, Finset.sum_congr rfl hoff] at h0
    linarith
  have hint_sum : ∫ x in (0 : ℝ)..L, (A i₀ / 2 + (A i₀ / 2 * Real.cos ((2 * ω i₀) * x) +
      ∑ j ∈ Finset.univ.erase i₀, (A j / 2 * Real.cos ((ω i₀ - ω j) * x) +
        A j / 2 * Real.cos ((ω i₀ + ω j) * x)))) = 0 := by
    simp only [hsplit, intervalIntegral.integral_zero]
  have hint_tail : IntervalIntegrable (fun x ↦ ∑ j ∈ Finset.univ.erase i₀,
      (A j / 2 * Real.cos ((ω i₀ - ω j) * x) + A j / 2 * Real.cos ((ω i₀ + ω j) * x)))
      MeasureTheory.volume 0 L :=
    intervalIntegrable_sum_fn _ _ 0 L fun j _ ↦
      ((hint_cos _).const_mul _).add ((hint_cos _).const_mul _)
  have hint_tail_eq := intervalIntegral_sum (Finset.univ.erase i₀)
    (fun j x ↦ A j / 2 * Real.cos ((ω i₀ - ω j) * x) + A j / 2 * Real.cos ((ω i₀ + ω j) * x))
    0 L fun j _ ↦ ((hint_cos _).const_mul _).add ((hint_cos _).const_mul _)
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (((hint_cos _).const_mul _).add hint_tail),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm L _,
    intervalIntegral.integral_add ((hint_cos _).const_mul _) hint_tail,
    intervalIntegral.integral_const_mul, hint_tail_eq] at hint_sum
  have hsum_congr : ∑ j ∈ Finset.univ.erase i₀,
      ∫ x in (0 : ℝ)..L, (A j / 2 * Real.cos ((ω i₀ - ω j) * x) +
        A j / 2 * Real.cos ((ω i₀ + ω j) * x)) =
      ∑ j ∈ Finset.univ.erase i₀, (A j / 2 * (∫ x in (0 : ℝ)..L, Real.cos ((ω i₀ - ω j) * x)) +
        A j / 2 * (∫ x in (0 : ℝ)..L, Real.cos ((ω i₀ + ω j) * x))) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [intervalIntegral.integral_add ((hint_cos _).const_mul _) ((hint_cos _).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsum_congr] at hint_sum
  set I0 : ℝ := ∫ x in (0 : ℝ)..L, Real.cos ((2 * ω i₀) * x)
  set Isub : Fin n → ℝ := fun j ↦ ∫ x in (0 : ℝ)..L, Real.cos ((ω i₀ - ω j) * x)
  set Iadd : Fin n → ℝ := fun j ↦ ∫ x in (0 : ℝ)..L, Real.cos ((ω i₀ + ω j) * x)
  have hval : A i₀ / 2 * L = -(A i₀ / 2 * I0 +
      ∑ j ∈ Finset.univ.erase i₀, (A j / 2 * Isub j + A j / 2 * Iadd j)) := by linarith
  rw [← abs_mul, hval, abs_neg]
  calc
    |A i₀ / 2 * I0 + ∑ j ∈ Finset.univ.erase i₀, (A j / 2 * Isub j + A j / 2 * Iadd j)|
      ≤ |A i₀ / 2 * I0| +
          |∑ j ∈ Finset.univ.erase i₀, (A j / 2 * Isub j + A j / 2 * Iadd j)| := abs_add_le _ _
    _ ≤ |A i₀ / 2 * I0| +
          ∑ j ∈ Finset.univ.erase i₀, |A j / 2 * Isub j + A j / 2 * Iadd j| :=
        add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ |A i₀ / 2| / |2 * ω i₀| +
          ∑ j ∈ Finset.univ.erase i₀, |A j / 2| * (1 / |ω i₀ - ω j| + 1 / |ω i₀ + ω j|) := by
        refine add_le_add ?_ (Finset.sum_le_sum fun j hj ↦ ?_)
        · rw [abs_mul, div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [one_div] using abs_integral_cos_mul_le (2 * ω i₀) L h2ω) (abs_nonneg _)
        · calc
            |A j / 2 * Isub j + A j / 2 * Iadd j|
              ≤ |A j / 2 * Isub j| + |A j / 2 * Iadd j| := abs_add_le _ _
            _ = |A j / 2| * |Isub j| + |A j / 2| * |Iadd j| := by rw [abs_mul, abs_mul]
            _ ≤ |A j / 2| * (1 / |ω i₀ - ω j|) + |A j / 2| * (1 / |ω i₀ + ω j|) := add_le_add
                (mul_le_mul_of_nonneg_left (abs_integral_cos_mul_le _ L (hsub_ne j hj))
                  (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (abs_integral_cos_mul_le _ L (hadd_ne j hj))
                  (abs_nonneg _))
            _ = |A j / 2| * (1 / |ω i₀ - ω j| + 1 / |ω i₀ + ω j|) := by ring

private lemma cos_lin_indep_coeff {n : ℕ} (A ω : Fin n → ℝ) (hω0 : ∀ i, ω i ≠ 0)
    (hω_abs : ∀ i j, i ≠ j → |ω i| ≠ |ω j|)
    (hsum : ∀ x : ℝ, (∑ i, A i * Real.cos (ω i * x)) = 0) (i₀ : Fin n) : A i₀ = 0 := by
  by_contra hA
  have hA2 : 0 < |A i₀ / 2| := abs_pos.mpr (div_ne_zero hA two_ne_zero)
  set C : ℝ := |A i₀ / 2| / |2 * ω i₀| +
    ∑ j ∈ Finset.univ.erase i₀, |A j / 2| * (1 / |ω i₀ - ω j| + 1 / |ω i₀ + ω j|)
  have hC : 0 ≤ C := by positivity
  set L : ℝ := (C + 1) / |A i₀ / 2|
  have hL : 0 < L := div_pos (by linarith) hA2
  have hb := integral_cos_prod_bound A ω i₀ L hω0 hω_abs hsum
  rw [abs_of_pos hL, mul_div_cancel₀ (C + 1) hA2.ne'] at hb
  linarith

private lemma irrational_pair_abs_ne {κ : ℝ} (hκ : Irrational κ) {a₁ b₁ a₂ b₂ : ℤ}
    (hne₁ : (a₁, b₁) ≠ (a₂, b₂)) (hne₂ : (a₁, b₁) ≠ (-a₂, -b₂)) :
    |(a₁ : ℝ) * κ + b₁| ≠ |(a₂ : ℝ) * κ + b₂| := by
  intro habs
  rcases abs_eq_abs.mp habs with h | h
  · have hda : a₁ - a₂ ≠ 0 ∨ b₁ - b₂ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne₁ (Prod.ext (sub_eq_zero.mp hall.1) (sub_eq_zero.mp hall.2))
    rcases eq_or_ne (a₁ - a₂) 0 with ha | ha
    · have hb : b₁ - b₂ ≠ 0 := hda.resolve_left (not_not.mpr ha)
      have hsub : ((a₁ - a₂ : ℤ) : ℝ) * κ + (b₁ - b₂ : ℤ) = 0 := by push_cast; linarith
      rw [ha, Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at hsub
      exact hb hsub
    · exact hκ.ne_rational (b₂ - b₁) (a₁ - a₂)
        (by rw [eq_div_iff (Int.cast_ne_zero.mpr ha)]; push_cast; linarith)
  · have hda : a₁ + a₂ ≠ 0 ∨ b₁ + b₂ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne₂ (Prod.ext (eq_neg_of_add_eq_zero_left hall.1) (eq_neg_of_add_eq_zero_left hall.2))
    rcases eq_or_ne (a₁ + a₂) 0 with ha | ha
    · have hb : b₁ + b₂ ≠ 0 := hda.resolve_left (not_not.mpr ha)
      have hadd : ((a₁ + a₂ : ℤ) : ℝ) * κ + (b₁ + b₂ : ℤ) = 0 := by push_cast; linarith
      rw [ha, Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at hadd
      exact hb hadd
    · exact hκ.ne_rational (-(b₁ + b₂)) (a₁ + a₂)
        (by rw [eq_div_iff (Int.cast_ne_zero.mpr ha)]; push_cast; linarith)

private lemma irrational_pair_ne_zero {κ : ℝ} (hκ : Irrational κ) {a b : ℤ}
    (hab : a ≠ 0 ∨ b ≠ 0) : (a : ℝ) * κ + b ≠ 0 := by
  intro h
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h
    exact (hab.resolve_left (by simp)) h
  · exact hκ.ne_rational (-b) a (by rw [eq_div_iff (Int.cast_ne_zero.mpr ha)]; push_cast; linarith)

private lemma rat_of_cos_two_mul_and_cos {κ T : ℝ} (hT : T ≠ 0)
    (hc0 : Real.cos (2 * κ * T) = 1) (hc1 : Real.cos T = 1) :
    ∃ k m : ℤ, m ≠ 0 ∧ κ = (k : ℝ) / ((2 * m : ℤ) : ℝ) := by
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (2 * κ * T)).mp hc0
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff T).mp hc1
  have hm0 : m ≠ 0 := by rintro rfl; simp only [Int.cast_zero, zero_mul] at hm; exact hT hm.symm
  have h2pi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  refine ⟨k, m, hm0, ?_⟩
  rw [Int.cast_mul, Int.cast_ofNat, eq_div_iff (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hm0))]
  have hkm : (2 * κ * (m : ℝ)) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) := by
    calc (2 * κ * (m : ℝ)) * (2 * Real.pi) = 2 * κ * ((m : ℝ) * (2 * Real.pi)) := by ring
      _ = 2 * κ * T := by rw [hm]
      _ = (k : ℝ) * (2 * Real.pi) := hk.symm
  have hdiv := mul_right_cancel₀ h2pi hkm
  linarith

private lemma cos_period_trig (μ T f : ℝ) :
    (Real.cos (μ * (f + T)) + Real.cos (μ * (-f + T))) / 2 - Real.cos (μ * f) =
      (Real.cos (μ * T) - 1) * Real.cos (μ * f) := by
  rw [show μ * (f + T) = μ * T + μ * f by ring, show μ * (-f + T) = μ * T - μ * f by ring,
    Real.cos_add, Real.cos_sub]
  ring

/-- Incommensurability non-periodicity for vertical Lyapunov orbits (`lines 726–732`):
when `e ≠ 0` and `κ_z` is irrational, `f ↦ earthMoonApproxX e 0 1 0 (κ_z * f) f` has no nonzero
period `T ≠ 0`. -/
theorem earthMoonApproxX_vertical_not_periodic_of_irrational {e κz T : ℝ} (he : e ≠ 0)
    (hκ : Irrational κz) (hT : T ≠ 0) :
    ¬ Function.Periodic (fun f ↦ earthMoonApproxX e 0 1 0 (κz * f) f) T := by
  intro hper
  let g : ℝ → ℝ := fun f ↦ earthMoonApproxX e 0 1 0 (κz * f) f
  have hg_ev : ∀ f : ℝ, g (-f) = g f := fun f ↦ by
    simp only [g, earthMoonApproxX_apply, Real.sqrt_zero, mul_zero, zero_mul, sub_zero, add_zero,
      mul_neg, Real.cos_neg, cos_neg_sub, cos_neg_add]
  let ω : Fin 4 → ℝ := ![2 * κz, 2 * κz - 1, 1, 2 * κz + 1]
  let A : Fin 4 → ℝ := ![0.012054911 * (Real.cos (ω 0 * T) - 1),
    -0.009169466 * e * (Real.cos (ω 1 * T) - 1), -0.010112763 * e * (Real.cos (ω 2 * T) - 1),
    0.015384742 * e * (Real.cos (ω 3 * T) - 1)]
  have hω0v : ω 0 = 2 * κz := rfl; have hω1v : ω 1 = 2 * κz - 1 := rfl
  have hω2v : ω 2 = 1 := rfl; have hω3v : ω 3 = 2 * κz + 1 := rfl
  have hg_eq (s : ℝ) : g s = -0.83691513 - 0.028684328 + 0.012054911 * Real.cos (ω 0 * s) -
      0.009169466 * e * Real.cos (ω 1 * s) - 0.010112763 * e * Real.cos (ω 2 * s) +
      0.015384742 * e * Real.cos (ω 3 * s) := by
    simp only [g, earthMoonApproxX_apply, Real.sqrt_zero, mul_zero, zero_mul, sub_zero, add_zero,
      mul_one]
    rw [hω0v, hω1v, hω2v, hω3v, show 2 * (κz * s) = 2 * κz * s by ring,
      show 2 * κz * s - s = (2 * κz - 1) * s by ring, show 1 * s = s by ring,
      show 2 * κz * s + s = (2 * κz + 1) * s by ring]
  have hsum : ∀ f : ℝ, (∑ i, A i * Real.cos (ω i * f)) = 0 := fun f ↦ by
    have h1 : g (f + T) = g f := hper f
    have h2 : g (-f + T) = g f := (hper (-f)).trans (hg_ev f)
    have hcomb : (g (f + T) + g (-f + T)) / 2 - g f = 0 := by linarith
    rw [hg_eq (f + T), hg_eq (-f + T), hg_eq f] at hcomb
    have hA0 : A 0 = 0.012054911 * (Real.cos (ω 0 * T) - 1) := rfl
    have hA1 : A 1 = -0.009169466 * e * (Real.cos (ω 1 * T) - 1) := rfl
    have hA2 : A 2 = -0.010112763 * e * (Real.cos (ω 2 * T) - 1) := rfl
    have hA3 : A 3 = 0.015384742 * e * (Real.cos (ω 3 * T) - 1) := rfl
    rw [Fin.sum_univ_four, hA0, hA1, hA2, hA3]
    linear_combination hcomb - 0.012054911 * cos_period_trig (ω 0) T f +
      0.009169466 * e * cos_period_trig (ω 1) T f +
      0.010112763 * e * cos_period_trig (ω 2) T f -
      0.015384742 * e * cos_period_trig (ω 3) T f
  let ab : Fin 4 → ℤ × ℤ := ![(2, 0), (2, -1), (0, 1), (2, 1)]
  have hω_eq : ∀ i, ω i = (ab i).1 * κz + (ab i).2 := fun i ↦ by
    fin_cases i <;> simp [ω, ab, sub_eq_add_neg]
  have hdec : ∀ i j : Fin 4, i ≠ j → ab i ≠ ab j ∧ (ab i).1 + (ab j).1 ≠ 0 := by decide
  have hω0 : ∀ i, ω i ≠ 0 := fun i ↦ by
    rw [hω_eq i]; exact irrational_pair_ne_zero hκ (by fin_cases i <;> simp [ab])
  have hω_abs : ∀ i j, i ≠ j → |ω i| ≠ |ω j| := fun i j hij ↦ by
    rw [hω_eq i, hω_eq j]
    exact irrational_pair_abs_ne hκ (hdec i j hij).1 fun heq ↦
      (hdec i j hij).2 (by have := congrArg Prod.fst heq; dsimp at this; omega)
  have hA0 := cos_lin_indep_coeff A ω hω0 hω_abs hsum 0
  have hA2 := cos_lin_indep_coeff A ω hω0 hω_abs hsum 2
  have hA0' : A 0 = 0.012054911 * (Real.cos (2 * κz * T) - 1) := rfl
  have hA2' : A 2 = -0.010112763 * e * (Real.cos T - 1) := by dsimp [A]; rw [hω2v, one_mul]
  rw [hA0'] at hA0; rw [hA2'] at hA2
  obtain ⟨k, m, _, hrat⟩ := rat_of_cos_two_mul_and_cos hT
    (sub_eq_zero.mp ((mul_eq_zero.mp hA0).resolve_left (by norm_num)))
    (sub_eq_zero.mp ((mul_eq_zero.mp hA2).resolve_left (mul_ne_zero (by norm_num) he)))
  exact hκ.ne_rational k (2 * m) hrat

/-- Incommensurability non-periodicity for planar Lyapunov orbits (`lines 726–732`):
when `e ≠ 0` and `κ_y` is irrational, `f ↦ earthMoonApproxX e 1 0 (κ_y * f) 0 f` has no nonzero
period `T ≠ 0`. -/
theorem earthMoonApproxX_planar_not_periodic_of_irrational {e κy T : ℝ} (he : e ≠ 0)
    (hκ : Irrational κy) (hT : T ≠ 0) :
    ¬ Function.Periodic (fun f ↦ earthMoonApproxX e 1 0 (κy * f) 0 f) T := by
  intro hper
  let g : ℝ → ℝ := fun f ↦ earthMoonApproxX e 1 0 (κy * f) 0 f
  have hg_ev : ∀ f : ℝ, g (-f) = g f := fun f ↦ (earthMoonApproxPos_planar_parity e 1 κy f).1
  let ω : Fin 10 → ℝ :=
    ![κy, 2 * κy, 3 * κy, κy - 2, κy - 1, 2 * κy - 1, 1, κy + 1, 2 * κy + 1, κy + 2]
  let c₀ : ℝ := -0.042530591 + 0.011616838 * e ^ 2 - 0.0072538664
  let A : Fin 10 → ℝ :=
    ![c₀ * (Real.cos (ω 0 * T) - 1), 0.011473421 * (Real.cos (ω 1 * T) - 1),
      0.0030761579 * (Real.cos (ω 2 * T) - 1), -0.0004757866 * e ^ 2 * (Real.cos (ω 3 * T) - 1),
      0.0038943343 * e * (Real.cos (ω 4 * T) - 1), -0.0082945643 * e * (Real.cos (ω 5 * T) - 1),
      -0.0083767837 * e * (Real.cos (ω 6 * T) - 1), -0.037106626 * e * (Real.cos (ω 7 * T) - 1),
      0.013195973 * e * (Real.cos (ω 8 * T) - 1),
      -0.0082310824 * e ^ 2 * (Real.cos (ω 9 * T) - 1)]
  have hω0v : ω 0 = κy := rfl; have hω1v : ω 1 = 2 * κy := rfl
  have hω2v : ω 2 = 3 * κy := rfl; have hω3v : ω 3 = κy - 2 := rfl
  have hω4v : ω 4 = κy - 1 := rfl; have hω5v : ω 5 = 2 * κy - 1 := rfl
  have hω6v : ω 6 = 1 := rfl; have hω7v : ω 7 = κy + 1 := rfl
  have hω8v : ω 8 = 2 * κy + 1 := rfl; have hω9v : ω 9 = κy + 2 := rfl
  have hg_eq (s : ℝ) : g s = -0.83691513 - 0.028066789 +
      c₀ * Real.cos (ω 0 * s) + 0.011473421 * Real.cos (ω 1 * s) +
      0.0030761579 * Real.cos (ω 2 * s) - 0.0004757866 * e ^ 2 * Real.cos (ω 3 * s) +
      0.0038943343 * e * Real.cos (ω 4 * s) - 0.0082945643 * e * Real.cos (ω 5 * s) -
      0.0083767837 * e * Real.cos (ω 6 * s) - 0.037106626 * e * Real.cos (ω 7 * s) +
      0.013195973 * e * Real.cos (ω 8 * s) - 0.0082310824 * e ^ 2 * Real.cos (ω 9 * s) := by
    simp only [g, earthMoonApproxX_apply, Real.sqrt_one, mul_one, mul_zero, zero_mul, sub_zero,
      add_zero, c₀]
    rw [hω0v, hω1v, hω2v, hω3v, hω4v, hω5v, hω6v, hω7v, hω8v, hω9v,
      show 2 * (κy * s) = 2 * κy * s by ring, show 3 * (κy * s) = 3 * κy * s by ring,
      show κy * s - 2 * s = (κy - 2) * s by ring, show κy * s - s = (κy - 1) * s by ring,
      show 2 * κy * s - s = (2 * κy - 1) * s by ring, show 1 * s = s by ring,
      show κy * s + s = (κy + 1) * s by ring, show 2 * κy * s + s = (2 * κy + 1) * s by ring,
      show κy * s + 2 * s = (κy + 2) * s by ring]
    ring
  have hsum : ∀ f : ℝ, (∑ i, A i * Real.cos (ω i * f)) = 0 := fun f ↦ by
    have h1 : g (f + T) = g f := hper f
    have h2 : g (-f + T) = g f := (hper (-f)).trans (hg_ev f)
    have hcomb : (g (f + T) + g (-f + T)) / 2 - g f = 0 := by linarith
    rw [hg_eq (f + T), hg_eq (-f + T), hg_eq f] at hcomb
    have hsum10 : (∑ i : Fin 10, A i * Real.cos (ω i * f)) =
        A 0 * Real.cos (ω 0 * f) + A 1 * Real.cos (ω 1 * f) + A 2 * Real.cos (ω 2 * f) +
        A 3 * Real.cos (ω 3 * f) + A 4 * Real.cos (ω 4 * f) + A 5 * Real.cos (ω 5 * f) +
        A 6 * Real.cos (ω 6 * f) + A 7 * Real.cos (ω 7 * f) + A 8 * Real.cos (ω 8 * f) +
        A 9 * Real.cos (ω 9 * f) := by
      rw [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    have hA0 : A 0 = c₀ * (Real.cos (ω 0 * T) - 1) := rfl
    have hA1 : A 1 = 0.011473421 * (Real.cos (ω 1 * T) - 1) := rfl
    have hA2 : A 2 = 0.0030761579 * (Real.cos (ω 2 * T) - 1) := rfl
    have hA3 : A 3 = -0.0004757866 * e ^ 2 * (Real.cos (ω 3 * T) - 1) := rfl
    have hA4 : A 4 = 0.0038943343 * e * (Real.cos (ω 4 * T) - 1) := rfl
    have hA5 : A 5 = -0.0082945643 * e * (Real.cos (ω 5 * T) - 1) := rfl
    have hA6 : A 6 = -0.0083767837 * e * (Real.cos (ω 6 * T) - 1) := rfl
    have hA7 : A 7 = -0.037106626 * e * (Real.cos (ω 7 * T) - 1) := rfl
    have hA8 : A 8 = 0.013195973 * e * (Real.cos (ω 8 * T) - 1) := rfl
    have hA9 : A 9 = -0.0082310824 * e ^ 2 * (Real.cos (ω 9 * T) - 1) := rfl
    rw [hsum10, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9]
    linear_combination hcomb - c₀ * cos_period_trig (ω 0) T f -
      0.011473421 * cos_period_trig (ω 1) T f -
      0.0030761579 * cos_period_trig (ω 2) T f +
      0.0004757866 * e ^ 2 * cos_period_trig (ω 3) T f -
      0.0038943343 * e * cos_period_trig (ω 4) T f +
      0.0082945643 * e * cos_period_trig (ω 5) T f +
      0.0083767837 * e * cos_period_trig (ω 6) T f +
      0.037106626 * e * cos_period_trig (ω 7) T f -
      0.013195973 * e * cos_period_trig (ω 8) T f +
      0.0082310824 * e ^ 2 * cos_period_trig (ω 9) T f
  let ab : Fin 10 → ℤ × ℤ :=
    ![(1, 0), (2, 0), (3, 0), (1, -2), (1, -1), (2, -1), (0, 1), (1, 1), (2, 1), (1, 2)]
  have hω_eq : ∀ i, ω i = (ab i).1 * κy + (ab i).2 := fun i ↦ by
    fin_cases i <;> simp [ω, ab] <;> ring
  have hdec : ∀ i j : Fin 10, i ≠ j → ab i ≠ ab j ∧ (ab i).1 + (ab j).1 ≠ 0 := by decide
  have hω0 : ∀ i, ω i ≠ 0 := fun i ↦ by
    rw [hω_eq i]; exact irrational_pair_ne_zero hκ (by fin_cases i <;> simp [ab])
  have hω_abs : ∀ i j, i ≠ j → |ω i| ≠ |ω j| := fun i j hij ↦ by
    rw [hω_eq i, hω_eq j]
    exact irrational_pair_abs_ne hκ (hdec i j hij).1 fun heq ↦
      (hdec i j hij).2 (by have := congrArg Prod.fst heq; dsimp at this; omega)
  have hA1 := cos_lin_indep_coeff A ω hω0 hω_abs hsum 1
  have hA6 := cos_lin_indep_coeff A ω hω0 hω_abs hsum 6
  have hA1' : A 1 = 0.011473421 * (Real.cos (2 * κy * T) - 1) := rfl
  have hA6' : A 6 = -0.0083767837 * e * (Real.cos T - 1) := by dsimp [A]; rw [hω6v, one_mul]
  rw [hA1'] at hA1; rw [hA6'] at hA6
  obtain ⟨k, m, _, hrat⟩ := rat_of_cos_two_mul_and_cos hT
    (sub_eq_zero.mp ((mul_eq_zero.mp hA1).resolve_left (by norm_num)))
    (sub_eq_zero.mp ((mul_eq_zero.mp hA6).resolve_left (mul_ne_zero (by norm_num) he)))
  exact hκ.ne_rational k (2 * m) hrat

/-- Specialization of `earthMoonApproxX_vertical_not_periodic_of_irrational` to the normal-form
period `2π / κ_z`. -/
theorem earthMoonApproxX_vertical_not_periodic_nfPeriod_of_irrational {e κz : ℝ} (he : e ≠ 0)
    (hκ : Irrational κz) :
    ¬ Function.Periodic (fun f ↦ earthMoonApproxX e 0 1 0 (κz * f) f) (2 * Real.pi / κz) :=
  earthMoonApproxX_vertical_not_periodic_of_irrational he hκ
    (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hκ.ne_zero)

/-- Specialization of `earthMoonApproxX_planar_not_periodic_of_irrational` to the normal-form
period `2π / κ_y`. -/
theorem earthMoonApproxX_planar_not_periodic_nfPeriod_of_irrational {e κy : ℝ} (he : e ≠ 0)
    (hκ : Irrational κy) :
    ¬ Function.Periodic (fun f ↦ earthMoonApproxX e 1 0 (κy * f) 0 f) (2 * Real.pi / κy) :=
  earthMoonApproxX_planar_not_periodic_of_irrational he hκ
    (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hκ.ne_zero)

/-- Concrete irrational-frequency witness (`κ_y = √2`): for every `e ≠ 0`, the planar trajectory
`f ↦ earthMoonApproxPos e 1 0 (√2 * f) 0 f` is not periodic with period `2π / √2`. -/
theorem earthMoonApproxPos_planar_sqrt_two_not_periodic {e : ℝ} (he : e ≠ 0) :
    ¬ Function.Periodic (fun f ↦ earthMoonApproxPos e 1 0 (Real.sqrt 2 * f) 0 f)
      (2 * Real.pi / Real.sqrt 2) := by
  intro hper
  apply earthMoonApproxX_planar_not_periodic_nfPeriod_of_irrational he irrational_sqrt_two
  intro f
  have h := congrArg (fun v : V3 ↦ v 0) (hper f)
  simpa only [earthMoonApproxPos_eq, Matrix.cons_val_zero] using h

end Papers.arxiv_2510_21937
