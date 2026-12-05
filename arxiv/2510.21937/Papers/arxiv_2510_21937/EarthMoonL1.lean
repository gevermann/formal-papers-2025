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

public import Papers.arxiv_2510_21937.CollinearPoints
public import Papers.arxiv_2510_21937.QuadraticHamiltonian
public import Papers.arxiv_2510_21937.HaloBifurcation
public import Papers.arxiv_2510_21937.AppendixOrbits
public import Papers.arxiv_2510_21937.HomologicalAlgebra
public import Papers.arxiv_2510_21937.CenterManifoldNormalForm

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Earth–Moon `L₁` Case Study: Spectral Enclosures, Non-Resonance, and Orbit Families

This module formalizes Section 5 of Celletti, Lhotka, and Pucacco (`arXiv:2510.21937v1`),
applying the collinear equilibrium, linear symplectic diagonalization, homological splitting,
center-manifold normal-form, and synodic orbit theories to the Earth–Moon `L₁` libration point
(`μ = 0.012150586`, `e = 0.0549`) under standard Lean axioms.

## Main declarations

- `earthMoonMu`, `earthMoonEcc`, `earthMoonTestEcc`, `collinearDist_L₁_earthMoonMu_mem_Ioo`,
  `earthMoon_c₂_mem_Ioo`, `earthMoon_linear_spectrum`: Earth–Moon mass ratio and eccentricity
  parameters, rigorous bracketing of `γ₁ = collinearDist .L₁ earthMoonMu`, `c₂`, `λ_x`, `ω_y`,
  `ω_z`, and `δ = ω_y - ω_z`, and five-digit consistency with `\label{omyz}` at `e = 0`.
- `nonResonantUpTo_six_of_mem_Ioo`, `earthMoon_L₁_nonResonantUpTo_six`,
  `earthMoon_L₁_homological_decomp`, `earthMoon_L₁_pro_cm`, `earthMoon_L₁_quadHamiltonian0_diag`:
  unconditional non-resonance of `ω_z(c₂)` up to polynomial order `6` (`N = 4` / `2N = 4` degree
  `6`), instantiation of `homological_decomp` and `pro_cm_collinear`, and `Sp(6, ℝ)` linear normal
  form at `L₁`.
- `kappaYLinear`, `earthMoon_planar_2_1_N1_testEcc`, `earthMoon_planar_2_1_N2_testEcc`,
  `earthMoon_planar_testEcc_unit_action`, `earthMoon_planar_2_1_N2_ecc`,
  `earthMoon_planar_2_1_periodic`: Section 5.2 planar Lyapunov `2:1` (`κ_y = 2`) existence,
  uniqueness, action enclosures, and `2π`-periodic synodic orbits.
- `kappaZLinear`, `earthMoon_vertical_2_1_N1_testEcc`, `earthMoon_vertical_3_2_N1_testEcc`,
  `earthMoon_vertical_2_1_N2_testEcc`, `earthMoon_vertical_3_2_N2_testEcc`,
  `earthMoon_vertical_N2_ecc`, `earthMoon_vertical_periodic_and_coupled`: Section 5.3 vertical
  Lyapunov `2:1` (`2π`) and `3:2` (`4π`) roots, periodicity, and horizontal `(X, Y)` coupling.
- `earthMoon_haloBifurcationEnergy_circular`, `earthMoon_haloBifurcationEnergy_ecc`,
  `earthMoon_haloBifurcationEnergy_verbatim_tau_erratum`, `earthMoon_halo_physical_admissibility`:
  Section 5.4 bifurcation energy `E₁` enclosures, circular vs. elliptic comparison, verbatim-`τ`
  erratum comparison, and joint admissibility of northern/southern Earth–Moon `L₁` halo orbits.

## Source correspondence

- Section 5 (`\label{sec:EMC}`,
  `E_HALO_v15_C.tex`, lines 831–1011).

## Formalization Notes

- Using verbatim line 1208 `τ` (`earthMoonCMCoeffs`) instead of the `CPS` convention
  (`earthMoonCMCoeffsHalfTau`) yields `E₁ < 0.21` rather than `≈ 0.30698`
  (`earthMoon_haloBifurcationEnergy_verbatim_tau_erratum`).
-/

public section

namespace Papers.arxiv_2510_21937

open Set

/-! ### 1. Earth–Moon constants, `L₁` collinear root, and linear spectrum (Section 5.1) -/

/-- Earth–Moon mass ratio `μ = 0.012150586` (`E_HALO_v15_C.tex`, line 833). -/
def earthMoonMu : ℝ := 0.012150586

theorem earthMoonMu_def : earthMoonMu = 0.012150586 := by rfl

theorem earthMoonMu_eq_rat : earthMoonMu = 12150586 / 1000000000 := by
  rw [earthMoonMu_def]; norm_num

/-- Physical Earth–Moon eccentricity `e = 0.0549` (`E_HALO_v15_C.tex`, lines 912, 969, 1197). -/
def earthMoonEcc : ℝ := 0.0549

theorem earthMoonEcc_def : earthMoonEcc = 0.0549 := by rfl

/-- Magnified test eccentricity `e = 0.2` used in Sections 5.2–5.3 (`lines 886, 912, 955`). -/
def earthMoonTestEcc : ℝ := 0.2

theorem earthMoonTestEcc_def : earthMoonTestEcc = 0.2 := by rfl

/-- Basic parameter bounds `0 < earthMoonMu < 1 / 2`, `|earthMoonEcc| < 1`, and
`|earthMoonTestEcc| < 1`. -/
theorem earthMoon_params_valid :
    0 < earthMoonMu ∧ earthMoonMu < 1 / 2 ∧ earthMoonMu < 1 ∧
      0 < earthMoonEcc ∧ |earthMoonEcc| < 1 ∧
      0 < earthMoonTestEcc ∧ |earthMoonTestEcc| < 1 := by
  rw [earthMoonMu_def, earthMoonEcc_def, earthMoonTestEcc_def]
  norm_num

/-- Tight interval enclosure `collinearDist .L₁ earthMoonMu ∈ (0.150934290, 0.150934291)` proved
from `eulerQuintic₁` sign changes and strict monotonicity. -/
theorem collinearDist_L₁_earthMoonMu_tight_mem_Ioo :
    collinearDist .L₁ earthMoonMu ∈ Set.Ioo (0.150934290 : ℝ) 0.150934291 := by
  have hμ := earthMoon_params_valid
  refine collinearDist_L₁_mem_Ioo_of_lt_pos hμ.1 hμ.2.2.1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · rw [earthMoonMu_def, eulerQuintic₁_apply]; norm_num
  · rw [earthMoonMu_def, eulerQuintic₁_apply]; norm_num

/-- Coarse interval enclosure `collinearDist .L₁ earthMoonMu ∈ (0.150934, 0.150935)`. -/
theorem collinearDist_L₁_earthMoonMu_mem_Ioo :
    collinearDist .L₁ earthMoonMu ∈ Set.Ioo (0.150934 : ℝ) 0.150935 := by
  have h := collinearDist_L₁_earthMoonMu_tight_mem_Ioo
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The Earth–Moon `L₁` collinear equilibrium avoids both primaries and is a critical point of the
ERTBP potential for all eccentricities `e` and true anomalies `f`. -/
theorem earthMoon_L₁_equilibrium_valid (e f : ℝ) :
    distPrimary₁ earthMoonMu (collinearPos .L₁ earthMoonMu) ≠ 0 ∧
      distPrimary₂ earthMoonMu (collinearPos .L₁ earthMoonMu) ≠ 0 ∧
      ertbpPotentialGrad e earthMoonMu (collinearPos .L₁ earthMoonMu) f = 0 :=
  have hμ := earthMoon_params_valid
  ⟨(collinearPos_mem_collisionless hμ.1 hμ.2.2.1 .L₁).1,
   (collinearPos_mem_collisionless hμ.1 hμ.2.2.1 .L₁).2,
   ertbpPotentialGrad_collinearPos hμ.1 hμ.2.2.1 .L₁ e f⟩

/-- Tight interval enclosure `5.1475944 < collinearCoeff .L₁ earthMoonMu 2 < 5.1475947`. -/
theorem earthMoon_c₂_tight_mem_Ioo :
    collinearCoeff .L₁ earthMoonMu 2 ∈ Set.Ioo (5.1475944 : ℝ) 5.1475947 := by
  have hγ := collinearDist_L₁_earthMoonMu_tight_mem_Ioo
  set γ := collinearDist .L₁ earthMoonMu
  have hγ0 : 0 < γ := by linarith [hγ.1]
  have h1γ : 0 < 1 - γ := by linarith [hγ.2]
  have hinv_γ_lo : 1 / (0.150934291 : ℝ) ^ 3 < 1 / γ ^ 3 :=
    one_div_lt_one_div_of_lt (pow_pos hγ0 3) (pow_lt_pow_left₀ hγ.2 hγ0.le (by norm_num))
  have hinv_γ_hi : 1 / γ ^ 3 < 1 / (0.150934290 : ℝ) ^ 3 :=
    one_div_lt_one_div_of_lt (by norm_num) (pow_lt_pow_left₀ hγ.1 (by norm_num) (by norm_num))
  have hinv_1γ_lo : 1 / (1 - 0.150934290 : ℝ) ^ 3 < 1 / (1 - γ) ^ 3 :=
    one_div_lt_one_div_of_lt (pow_pos h1γ 3)
      (pow_lt_pow_left₀ (by linarith [hγ.1]) h1γ.le (by norm_num))
  have hinv_1γ_hi : 1 / (1 - γ) ^ 3 < 1 / (1 - 0.150934291 : ℝ) ^ 3 :=
    one_div_lt_one_div_of_lt (by norm_num)
      (pow_lt_pow_left₀ (by linarith [hγ.2]) (by norm_num) (by norm_num))
  have hformula : collinearCoeff .L₁ earthMoonMu 2 =
      earthMoonMu * (1 / γ ^ 3) + (1 - earthMoonMu) * (1 / (1 - γ) ^ 3) := by
    rw [collinearCoeff_apply]; dsimp only
    change (1 / γ ^ 3) * (earthMoonMu + (-1) ^ 2 * ((1 - earthMoonMu) * γ ^ (2 + 1) /
      (1 - γ) ^ (2 + 1))) = _
    field_simp [hγ0.ne', h1γ.ne']; ring
  have hμ := earthMoon_params_valid
  have h1μ : 0 < 1 - earthMoonMu := by linarith [hμ.2.2.1]
  have hlo : (5.1475944 : ℝ) <
      earthMoonMu * (1 / (0.150934291 : ℝ) ^ 3) +
        (1 - earthMoonMu) * (1 / (1 - 0.150934290 : ℝ) ^ 3) := by
    rw [earthMoonMu_def]; norm_num
  have hhi : earthMoonMu * (1 / (0.150934290 : ℝ) ^ 3) +
      (1 - earthMoonMu) * (1 / (1 - 0.150934291 : ℝ) ^ 3) < (5.1475947 : ℝ) := by
    rw [earthMoonMu_def]; norm_num
  rw [hformula]
  exact ⟨lt_trans hlo (add_lt_add (mul_lt_mul_of_pos_left hinv_γ_lo hμ.1)
    (mul_lt_mul_of_pos_left hinv_1γ_lo h1μ)), lt_trans (add_lt_add
    (mul_lt_mul_of_pos_left hinv_γ_hi hμ.1) (mul_lt_mul_of_pos_left hinv_1γ_hi h1μ)) hhi⟩

/-- Interval enclosure `5.147 < collinearCoeff .L₁ earthMoonMu 2 < 5.148` and `1 < c₂`. -/
theorem earthMoon_c₂_mem_Ioo :
    collinearCoeff .L₁ earthMoonMu 2 ∈ Set.Ioo (5.147 : ℝ) 5.148 ∧
      1 < collinearCoeff .L₁ earthMoonMu 2 := by
  have hc := earthMoon_c₂_tight_mem_Ioo
  exact ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, by linarith [hc.1]⟩

private theorem earthMoon_disc_mem_Ioo :
    let c₂ := collinearCoeff .L₁ earthMoonMu 2
    Real.sqrt (9 * c₂ ^ 2 - 8 * c₂) ∈ Set.Ioo (14.046309 : ℝ) 14.0463102 := by
  have hc := earthMoon_c₂_tight_mem_Ioo
  set c₂ := collinearCoeff .L₁ earthMoonMu 2
  have hdisc_lo : (14.046309 : ℝ) ^ 2 < 9 * c₂ ^ 2 - 8 * c₂ := by
    have hdiff : (9 * c₂ ^ 2 - 8 * c₂) - (9 * (5.1475944 : ℝ) ^ 2 - 8 * 5.1475944) =
        (c₂ - 5.1475944) * (9 * c₂ + 9 * 5.1475944 - 8) := by ring
    have hpos : 0 < (c₂ - 5.1475944) * (9 * c₂ + 9 * 5.1475944 - 8) :=
      mul_pos (by linarith [hc.1]) (by linarith [hc.1])
    linarith [(by norm_num : (14.046309 : ℝ) ^ 2 < 9 * 5.1475944 ^ 2 - 8 * 5.1475944)]
  have hdisc_hi : 9 * c₂ ^ 2 - 8 * c₂ < (14.0463102 : ℝ) ^ 2 := by
    have hdiff : (9 * (5.1475947 : ℝ) ^ 2 - 8 * 5.1475947) - (9 * c₂ ^ 2 - 8 * c₂) =
        (5.1475947 - c₂) * (9 * c₂ + 9 * 5.1475947 - 8) := by ring
    have hpos : 0 < (5.1475947 - c₂) * (9 * c₂ + 9 * 5.1475947 - 8) :=
      mul_pos (by linarith [hc.2]) (by linarith [hc.1])
    linarith [(by norm_num : 9 * (5.1475947 : ℝ) ^ 2 - 8 * 5.1475947 < 14.0463102 ^ 2)]
  exact ⟨Real.lt_sqrt_of_sq_lt hdisc_lo, (Real.sqrt_lt' (by norm_num)).mpr hdisc_hi⟩

/-- Tight rigorous enclosures for `λ_x`, `ω_y`, `ω_z`, and `δ = ω_y - ω_z` around Earth–Moon
`L₁`, together with five-digit agreement with `\label{omyz}` at `e = 0`. -/
theorem earthMoon_linear_spectrum :
    let c₂ := collinearCoeff .L₁ earthMoonMu 2
    lambdaX c₂ ∈ Set.Ioo (2.93205 : ℝ) 2.93206 ∧
      omegaY c₂ ∈ Set.Ioo (2.3343857 : ℝ) 2.3343862 ∧
      omegaZ c₂ ∈ Set.Ioo (2.2688310 : ℝ) 2.2688312 ∧
      detuning c₂ ∈ Set.Ioo (0.06555 : ℝ) 0.06556 ∧
      0 < detuning c₂ ∧
      |earthMoonOmegaY 0 - omegaY c₂| < 1e-5 ∧
      |earthMoonOmegaZ 0 - omegaZ c₂| < 1e-5 := by
  have hc := earthMoon_c₂_tight_mem_Ioo
  have hs := earthMoon_disc_mem_Ioo
  set c₂ := collinearCoeff .L₁ earthMoonMu 2
  have hlam : lambdaX c₂ ∈ Set.Ioo (2.93205 : ℝ) 2.93206 := by
    rw [lambdaX_apply, eta₂_apply]
    refine ⟨Real.lt_sqrt_of_sq_lt ?_, (Real.sqrt_lt' (by norm_num)).mpr ?_⟩
    · linarith [hc.1, hs.1, (by norm_num : (2.93205 : ℝ) ^ 2 < (5.1475944 - 2 + 14.046309) / 2)]
    · linarith [hc.2, hs.2, (by norm_num : (5.1475947 - 2 + 14.0463102) / 2 < (2.93206 : ℝ) ^ 2)]
  have hwy : omegaY c₂ ∈ Set.Ioo (2.3343857 : ℝ) 2.3343862 := by
    rw [omegaY_apply, eta₁_apply]
    refine ⟨Real.lt_sqrt_of_sq_lt ?_, (Real.sqrt_lt' (by norm_num)).mpr ?_⟩
    · linarith [hc.2, hs.1,
        (by norm_num : (2.3343857 : ℝ) ^ 2 < -(5.1475947 - 2 - 14.046309) / 2)]
    · linarith [hc.1, hs.2,
        (by norm_num : -(5.1475944 - 2 - 14.0463102) / 2 < (2.3343862 : ℝ) ^ 2)]
  have hwz : omegaZ c₂ ∈ Set.Ioo (2.2688310 : ℝ) 2.2688312 := by
    rw [omegaZ_apply]
    refine ⟨Real.lt_sqrt_of_sq_lt ?_, (Real.sqrt_lt' (by norm_num)).mpr ?_⟩
    · linarith [hc.1, (by norm_num : (2.2688310 : ℝ) ^ 2 < 5.1475944)]
    · linarith [hc.2, (by norm_num : (5.1475947 : ℝ) < 2.2688312 ^ 2)]
  have hdet : detuning c₂ ∈ Set.Ioo (0.06555 : ℝ) 0.06556 := by
    rw [detuning_apply]
    exact ⟨by linarith [hwy.1, hwz.2], by linarith [hwy.2, hwz.1]⟩
  have hdiffY : |earthMoonOmegaY 0 - omegaY c₂| < 1e-5 := by
    rw [earthMoonOmegaY_apply, abs_lt]
    exact ⟨by linarith [hwy.2], by linarith [hwy.1]⟩
  have hdiffZ : |earthMoonOmegaZ 0 - omegaZ c₂| < 1e-5 := by
    rw [earthMoonOmegaZ_apply, abs_lt]
    exact ⟨by linarith [hwz.2], by linarith [hwz.1]⟩
  exact ⟨hlam, hwy, hwz, hdet, by linarith [hdet.1], hdiffY, hdiffZ⟩

/-- Coarse linear-spectrum bounds matching Section 5.1: `2.931 < λ_x < 2.933`,
`2.33438 < ω_y < 2.33440`, `2.2688 < ω_z < 2.2689`, and `0.065 < δ < 0.066`. -/
theorem earthMoon_linear_spectrum_coarse :
    let c₂ := collinearCoeff .L₁ earthMoonMu 2
    lambdaX c₂ ∈ Set.Ioo (2.931 : ℝ) 2.933 ∧
      omegaY c₂ ∈ Set.Ioo (2.33438 : ℝ) 2.33440 ∧
      omegaZ c₂ ∈ Set.Ioo (2.2688 : ℝ) 2.2689 ∧
      detuning c₂ ∈ Set.Ioo (0.065 : ℝ) 0.066 := by
  have h := earthMoon_linear_spectrum
  exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
    ⟨by linarith [h.2.1.1], by linarith [h.2.1.2]⟩,
    ⟨by linarith [h.2.2.1.1], by linarith [h.2.2.1.2]⟩,
    ⟨by linarith [h.2.2.2.1.1], by linarith [h.2.2.2.1.2]⟩⟩

/-- Order-8 Earth–Moon normal-mode frequency enclosures (`\label{omyz}`, lines 844–848) at
`e = 0.0549` and `e = 0.2`, together with `0 < Ω_z < Ω_y` and strict increase with `e`. -/
theorem earthMoon_ecc_freqs_summary :
    earthMoonOmegaY earthMoonEcc ∈ Set.Ioo (2.3354 : ℝ) 2.3355 ∧
      earthMoonOmegaZ earthMoonEcc ∈ Set.Ioo (2.2699 : ℝ) 2.2700 ∧
      earthMoonOmegaY earthMoonTestEcc ∈ Set.Ioo (2.3489 : ℝ) 2.3490 ∧
      earthMoonOmegaZ earthMoonTestEcc ∈ Set.Ioo (2.2835 : ℝ) 2.2836 ∧
      earthMoonOmegaZ earthMoonEcc < earthMoonOmegaY earthMoonEcc ∧
      earthMoonOmegaY 0 < earthMoonOmegaY earthMoonEcc ∧
      earthMoonOmegaY earthMoonEcc < earthMoonOmegaY earthMoonTestEcc ∧
      earthMoonOmegaZ 0 < earthMoonOmegaZ earthMoonEcc ∧
      earthMoonOmegaZ earthMoonEcc < earthMoonOmegaZ earthMoonTestEcc := by
  obtain ⟨_, _, _, he0, he_abs, _, _⟩ := earthMoon_params_valid
  have hy1 : earthMoonOmegaY earthMoonEcc ∈ Set.Ioo (2.3354 : ℝ) 2.3355 := by
    simp only [earthMoonOmegaY_apply, earthMoonEcc_def]; constructor <;> norm_num
  have hz1 : earthMoonOmegaZ earthMoonEcc ∈ Set.Ioo (2.2699 : ℝ) 2.2700 := by
    simp only [earthMoonOmegaZ_apply, earthMoonEcc_def]; constructor <;> norm_num
  have hy2 : earthMoonOmegaY earthMoonTestEcc ∈ Set.Ioo (2.3489 : ℝ) 2.3490 := by
    simp only [earthMoonOmegaY_apply, earthMoonTestEcc_def]; constructor <;> norm_num
  have hz2 : earthMoonOmegaZ earthMoonTestEcc ∈ Set.Ioo (2.2835 : ℝ) 2.2836 := by
    simp only [earthMoonOmegaZ_apply, earthMoonTestEcc_def]; constructor <;> norm_num
  have he_lt : earthMoonEcc < earthMoonTestEcc := by
    rw [earthMoonEcc_def, earthMoonTestEcc_def]; norm_num
  exact ⟨hy1, hz1, hy2, hz2,
    earthMoonOmegaZ_lt_earthMoonOmegaY he_abs.le,
    earthMoonOmegaY_lt_of_lt le_rfl he0,
    earthMoonOmegaY_lt_of_lt he0.le he_lt,
    earthMoonOmegaZ_lt_of_lt le_rfl he0,
    earthMoonOmegaZ_lt_of_lt he0.le he_lt⟩

/-! ### 2. Unconditional non-resonance `NonResonantUpTo ... 6` and homological splitting -/

private lemma int_bounds_lt {a b : ℤ} {x : ℝ} (ha : (a : ℝ) < x) (hb : x < (b : ℝ))
    (m : ℤ) (hm : (m : ℝ) = x) : a < m ∧ m < b := by
  have ha' : (a : ℝ) < (m : ℝ) := hm ▸ ha
  have hb' : (m : ℝ) < (b : ℝ) := hm ▸ hb
  exact ⟨Int.cast_lt.mp ha', Int.cast_lt.mp hb'⟩

private lemma nonResonant_pos_case {ωz : ℝ} (hlo : 2.26 < ωz) (hhi : ωz < 2.29)
    {k : ℤ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) (m : ℤ) :
    (k : ℝ) * ωz + (m : ℝ) ≠ 0 := by
  intro h
  have hm : (m : ℝ) = -(k : ℝ) * ωz := by linarith
  interval_cases k
  · have hlt := int_bounds_lt (a := -3) (b := -2) (by push_cast; linarith)
      (by push_cast; linarith) m hm; omega
  · have hlt := int_bounds_lt (a := -5) (b := -4) (by push_cast; linarith)
      (by push_cast; linarith) m hm; omega
  · have hlt := int_bounds_lt (a := -7) (b := -6) (by push_cast; linarith)
      (by push_cast; linarith) m hm; omega
  · have hlt := int_bounds_lt (a := -10) (b := -9) (by push_cast; linarith)
      (by push_cast; linarith) m hm; omega
  · have hlt := int_bounds_lt (a := -12) (b := -11) (by push_cast; linarith)
      (by push_cast; linarith) m hm; omega
  · have hlt := int_bounds_lt (a := -14) (b := -13) (by push_cast; linarith)
      (by push_cast; linarith) m hm; omega

/-- Any vertical frequency `ω_z ∈ (2.26, 2.29)` avoids every integer resonance `k ω_z + m = 0`
for `1 ≤ |k| ≤ 6` (`NonResonantUpTo ωz 6`). -/
theorem nonResonantUpTo_six_of_mem_Ioo {ωz : ℝ} (hlo : 2.26 < ωz) (hhi : ωz < 2.29) :
    NonResonantUpTo ωz 6 := by
  rw [nonResonantUpTo_iff]
  intro k m hk0 hk6 h
  have hk_abs : |k| ≤ (6 : ℤ) := by exact_mod_cast hk6
  rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
  · have h1 : 1 ≤ -k := by omega
    have h6 : -k ≤ 6 := by rw [abs_of_neg hk_neg] at hk_abs; omega
    have hneg : ((-k : ℤ) : ℝ) * ωz + ((-m : ℤ) : ℝ) = 0 := by push_cast; linarith
    exact nonResonant_pos_case hlo hhi h1 h6 (-m) hneg
  · have h1 : 1 ≤ k := by omega
    have h6 : k ≤ 6 := by rw [abs_of_pos hk_pos] at hk_abs; omega
    exact nonResonant_pos_case hlo hhi h1 h6 m h

/-- Unconditional order-6 vertical non-resonance of the Earth–Moon `L₁` equilibrium (`ω_z ≈
2.268831`, covering center-manifold normalization up to `N = 2`, polynomial degree `6`). -/
theorem earthMoon_L₁_nonResonantUpTo_six :
    NonResonantUpTo (omegaZ (collinearCoeff .L₁ earthMoonMu 2)) 6 :=
  have hwz := earthMoon_linear_spectrum.2.2.1
  nonResonantUpTo_six_of_mem_Ioo (by linarith [hwz.1]) (by linarith [hwz.2])

/-- Unconditional order-6 homological splitting (`HomologicalAlgebra.homological_decomp`) at the
Earth–Moon `L₁` libration point: every `TrigPhasePoly` of total degree `≤ 6` decomposes into an
angle-independent `1:1`-resonant even-degree normal-form term `homKernel F` plus a homological
coboundary. -/
theorem earthMoon_L₁_homological_decomp {F : TrigPhasePoly} (hdeg : F.totalDegree ≤ 6) :
    let lamx := lambdaX (collinearCoeff .L₁ earthMoonMu 2)
    let omz := omegaZ (collinearCoeff .L₁ earthMoonMu 2)
    F = homKernel F + homologicalOp lamx omz (homGenerator lamx omz F) ∧
      IsAngleIndependent (homKernel F) ∧
      DependsOnlyOnProdQ1P1 (homKernel F) ∧
      HasResonantBalance (homKernel F) ∧
      HasEvenPhaseDegree (homKernel F) ∧
      homologicalOp lamx omz (homKernel F) = 0 ∧
      (homKernel F).totalDegree ≤ F.totalDegree ∧
      (homGenerator lamx omz F).totalDegree ≤ F.totalDegree := by
  have hc₂ := earthMoon_c₂_mem_Ioo.2
  have hlam : lambdaX (collinearCoeff .L₁ earthMoonMu 2) ≠ 0 :=
    (lambdaX_pos_of_one_lt hc₂).ne'
  exact homological_decomp hlam earthMoon_L₁_nonResonantUpTo_six hdeg

/-- Unconditional Earth–Moon `L₁` center-manifold normal-form normalization
to book-keeping order `N = 4` (polynomial degree `6`, matching `N = 2` in `2N = 4`): proved using
`earthMoon_L₁_nonResonantUpTo_six` and `pro_cm_collinear`. -/
theorem earthMoon_L₁_pro_cm {P : ℕ → TrigPhasePoly} (hP : ∀ n, (P n).totalDegree ≤ n + 2) :
    let c₂ := collinearCoeff .L₁ earthMoonMu 2
    let H := bookkeepingCollinearSeries (lambdaX c₂) (omegaZ c₂) (detuning c₂) P
    let χ := nfGenerator (lambdaX c₂) (omegaZ c₂) H
    let K' := extLieTransform χ 4 H
    PowerSeries.coeff 0 K' = H0Res (lambdaX c₂) (omegaZ c₂) ∧
      (∀ n, 1 ≤ n → n ≤ 4 →
        let Kn := PowerSeries.coeff n K'
        Kn.totalDegree ≤ n + 2 ∧ IsAngleIndependent Kn ∧ DependsOnlyOnProdQ1P1 Kn ∧
          HasResonantBalance Kn ∧ HasEvenPhaseDegree Kn ∧
          homologicalOp (lambdaX c₂) (omegaZ c₂) Kn = 0 ∧
          trigPoisson Kn (H0Res (lambdaX c₂) (omegaZ c₂)) = 0) ∧
      extLieInverse χ 4 (truncNormalForm 4 K' + remainderSeries 4 K') = H := by
  have hμ := earthMoon_params_valid
  exact pro_cm_collinear hμ.1 hμ.2.2.1 .L₁ 4 hP earthMoon_L₁_nonResonantUpTo_six

/-- Disproof of the literal `L₁` energy-shift display (`E_HALO_v15_C.tex`, line 331) at zero
local energy `(q, p) = (0, 0)` and `e = 0`: for every `0 < μ < 1`, the true circular synodic
Hamiltonian `ertbpHamiltonian 0 μ 0 (localToSynodicPhase .L₁ μ (0, 0))` equals
`-effectivePotentialW μ (collinearPos .L₁ μ)` and differs from line 331's expression by the omitted
barycentric offset `-(1 / 2) * μ * (1 - μ)`. -/
theorem effectivePotentialW_collinearPos_L₁_displayed_ne {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    let γ₁ := collinearDist .L₁ μ
    ertbpHamiltonian 0 μ 0 (localToSynodicPhase .L₁ μ (0, 0)) ≠
      -(1 / 2 : ℝ) * (1 - γ₁ - μ) ^ 2 - μ / γ₁ - (1 - μ) / (1 - γ₁) := by
  have hlocal : localCollinearHamiltonian .L₁ 0 μ 0 0 0 = 0 := by
    simp [localCollinearHamiltonian_apply, legendreT_apply]
  have hham := ertbpHamiltonian_zero_ecc_localToSynodicPhase hμ₀ hμ₁ .L₁ 0
    (by simpa using collinearConvRadius_pos hμ₀ hμ₁ .L₁ : ‖(0 : V3)‖ < collinearConvRadius .L₁ μ) 0
  rw [hlocal, mul_zero, zero_sub, effectivePotentialW_collinearPos_L₁ hμ₀ hμ₁] at hham
  have hoff : 0 < (1 / 2 : ℝ) * μ * (1 - μ) := by
    have : 0 < 1 - μ := sub_pos.mpr hμ₁
    positivity
  rw [hham]
  intro heq
  linarith

/-- Real `Sp(6, ℝ)` linear symplectic diagonalization of `quadHamiltonian0` around Earth–Moon
`L₁`. -/
theorem earthMoon_L₁_quadHamiltonian0_diag (qtilde ptilde : EuclideanSpace ℝ (Fin 3)) :
    let c₂ := collinearCoeff .L₁ earthMoonMu 2
    let ξ : Fin 3 ⊕ Fin 3 → ℝ :=
      Matrix.mulVec (spatialDiagMatrix c₂) (Sum.elim qtilde.ofLp ptilde.ofLp)
    spatialDiagMatrix c₂ ∈ Matrix.symplecticGroup (Fin 3) ℝ ∧
      quadHamiltonian0 c₂ (WithLp.toLp 2 (ξ ∘ Sum.inl)) (WithLp.toLp 2 (ξ ∘ Sum.inr)) =
        lambdaX c₂ * qtilde 0 * ptilde 0 + (omegaY c₂ / 2) * (qtilde 1 ^ 2 + ptilde 1 ^ 2) +
          (omegaZ c₂ / 2) * (qtilde 2 ^ 2 + ptilde 2 ^ 2) :=
  have hc₂ := earthMoon_c₂_mem_Ioo.2
  ⟨spatialDiagMatrix_mem_symplecticGroup hc₂,
    quadHamiltonian0_comp_spatialDiagMatrix hc₂ qtilde ptilde⟩

/-! ### 3. Section 5.2: Planar Lyapunov `2:1` orbits -/

/-- First-order (`N = 1`, `K₂`-only) planar Lyapunov nonlinear frequency `Ω_y + 2 α J_y`
corresponding to `cmHamiltonianN1` on `J_z = 0`. -/
def kappaYLinear (c : CMNormalFormCoeffs) (Jy : ℝ) : ℝ := c.Ωy + 2 * c.α * Jy

theorem kappaYLinear_def (c : CMNormalFormCoeffs) :
    kappaYLinear c = fun Jy ↦ c.Ωy + 2 * c.α * Jy := by rfl

@[simp]
theorem kappaYLinear_apply (c : CMNormalFormCoeffs) (Jy : ℝ) :
    kappaYLinear c Jy = c.Ωy + 2 * c.α * Jy := by rfl

/-- On the planar Lyapunov manifold `J_z = 0`, `θ_y'` under `cmHamiltonianN1` equals
`kappaYLinear c Jy`. -/
theorem kappaYLinear_eq_cmHamiltonianN1_thetaY (c : CMNormalFormCoeffs) (θy θz Jy : ℝ) :
    ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (cmHamiltonianN1 c) (!₂[θy, θz], !₂[Jy, 0])).1 0 = kappaYLinear c Jy := by
  rw [hamiltonianVectorField_cmHamiltonianN1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, kappaYLinear_apply]
  ring

/-- `kappaYLinear` equals `kappaY` with cubic coefficient `α₁ = 0`. -/
theorem kappaYLinear_eq_kappaY_zero_cubic (c : CMNormalFormCoeffs) (Jy : ℝ) :
    kappaYLinear c Jy = kappaY { c with α₁ := 0 } Jy := by
  simp only [kappaYLinear_apply, kappaY_apply]; ring

private theorem quad_strictAntiOn_nonneg {c₀ c₁ c₂ : ℝ} (hc₁ : c₁ < 0) (hc₂ : c₂ ≤ 0) :
    StrictAntiOn (fun J : ℝ ↦ c₀ + c₁ * J + c₂ * J ^ 2) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  have hdiff : (c₀ + c₁ * x + c₂ * x ^ 2) - (c₀ + c₁ * y + c₂ * y ^ 2) =
      (y - x) * (-c₁ + (-c₂) * (x + y)) := by ring
  have h1 : 0 < y - x := sub_pos.mpr hxy
  have h2 : 0 < -c₁ + (-c₂) * (x + y) := by nlinarith
  linarith [mul_pos h1 h2]

private theorem existsUnique_quad_root_simple {c₀ c₁ c₂ a b R t : ℝ} (hc₁ : c₁ < 0)
    (hc₂ : c₂ ≤ 0) (ha0 : 0 ≤ a) (hab : a < b) (hbR : b ≤ R)
    (ha : t < c₀ + c₁ * a + c₂ * a ^ 2) (hb : c₀ + c₁ * b + c₂ * b ^ 2 < t) :
    (∃! J ∈ Set.Icc (0 : ℝ) R, c₀ + c₁ * J + c₂ * J ^ 2 = t) ∧
      ∃ J ∈ Set.Ioo a b, c₀ + c₁ * J + c₂ * J ^ 2 = t := by
  let f : ℝ → ℝ := fun J ↦ c₀ + c₁ * J + c₂ * J ^ 2
  have hcont : ContinuousOn f (Set.Icc a b) := by dsimp [f]; fun_prop
  obtain ⟨J, hJIcc, hJt⟩ := intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
  have hJa : a < J := lt_of_le_of_ne hJIcc.1 (by rintro rfl; linarith)
  have hJb : J < b := lt_of_le_of_ne hJIcc.2 (by rintro rfl; linarith)
  have hJR : J ∈ Set.Icc (0 : ℝ) R := ⟨by linarith, by linarith⟩
  have hanti := quad_strictAntiOn_nonneg (c₀ := c₀) hc₁ hc₂
  exact ⟨⟨J, ⟨hJR, hJt⟩, fun J' ⟨hJ'R, hJ't⟩ ↦ hanti.injOn hJ'R.1 hJR.1 (hJ't.trans hJt.symm)⟩,
    J, ⟨hJa, hJb⟩, hJt⟩

/-- Section 5.2 (`e = 0.2`, first-order `N = 1` resonance `\kappa_y = 2:1`): there exists a unique
action `Jy ∈ [0, 3]` with `kappaYLinear (earthMoonCMCoeffsHalfTau 0.2) Jy = 2`, given in closed
form by `(2 - Ω_y(0.2)) / (2 α(0.2)) ∈ (1.0749, 1.0750)` (matching line 912's `1.075`), and the
residual of `kappaYLinear` at `1.075` is `< 0.0001`. -/
theorem earthMoon_planar_2_1_N1_testEcc :
    let c := earthMoonCMCoeffsHalfTau earthMoonTestEcc
    (∃! Jy ∈ Set.Icc (0 : ℝ) 3, kappaYLinear c Jy = 2) ∧
      (2 - c.Ωy) / (2 * c.α) ∈ Set.Ioo (1.0749 : ℝ) 1.0750 ∧
      |(2 - c.Ωy) / (2 * c.α) - 1.075| < 0.0002 ∧
      |kappaYLinear c 1.075 - 2| < 0.0001 := by
  dsimp only
  set c := earthMoonCMCoeffsHalfTau earthMoonTestEcc
  have h2α : 2 * c.α < 0 := by
    simp only [c, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]; norm_num
  have hlo : (1.0749 : ℝ) < (2 - c.Ωy) / (2 * c.α) := by
    rw [lt_div_iff_of_neg h2α]
    simp only [c, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]; norm_num
  have hhi : (2 - c.Ωy) / (2 * c.α) < 1.0750 := by
    rw [div_lt_iff_of_neg h2α]
    simp only [c, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]; norm_num
  have hres : |kappaYLinear c 1.075 - 2| < 0.0001 := by
    simp only [c, kappaYLinear_apply, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]
    norm_num
  have hroot : kappaYLinear c ((2 - c.Ωy) / (2 * c.α)) = 2 := by
    rw [kappaYLinear_apply, mul_div_cancel₀ _ h2α.ne]; ring
  refine ⟨⟨(2 - c.Ωy) / (2 * c.α), ⟨⟨by linarith, by linarith⟩, hroot⟩, fun J' ⟨_, hJ'⟩ ↦ ?_⟩,
    ⟨hlo, hhi⟩, by rw [abs_lt]; constructor <;> linarith, hres⟩
  rw [kappaYLinear_apply] at hJ'
  rw [eq_div_iff h2α.ne]; linarith

/-- Section 5.2 (`e = 0.2`, `N = 2` cubic frequency `kappaY = 2`): unique root on `[0, 3]` lies in
`(0.961, 0.962)`. -/
theorem earthMoon_planar_2_1_N2_testEcc :
    let c := earthMoonCMCoeffsHalfTau earthMoonTestEcc
    (∃! Jy ∈ Set.Icc (0 : ℝ) 3, kappaY c Jy = 2) ∧
      ∃ Jy ∈ Set.Ioo (0.961 : ℝ) 0.962, kappaY c Jy = 2 := by
  dsimp only
  set c := earthMoonCMCoeffsHalfTau earthMoonTestEcc
  have hc1 : 2 * c.α < 0 := by
    simp only [c, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]; norm_num
  have hc2 : 3 * c.α₁ ≤ 0 := by
    simp only [c, earthMoonCMCoeffsHalfTau_apply]; norm_num
  have ha : (2 : ℝ) < kappaY c 0.961 := by
    simp only [c, kappaY_apply, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]; norm_num
  have hb : kappaY c 0.962 < 2 := by
    simp only [c, kappaY_apply, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]; norm_num
  rw [kappaY_apply] at ha hb
  simpa only [kappaY_apply] using existsUnique_quad_root_simple (a := 0.961) (b := 0.962) (R := 3)
    hc1 hc2 (by norm_num) (by norm_num) (by norm_num) ha hb

/-- Section 5.2 unit-action test (`e = 0.2`, `J_y = 1`, line 886): `Z = 0` identically,
perpendicular crossing symmetry `IsSymmetricPlanarIC` holds at `f = 0`, and
`κ_y ∈ (1.98, 1.99)`. -/
theorem earthMoon_planar_testEcc_unit_action :
    let c := earthMoonCMCoeffsHalfTau earthMoonTestEcc
    let κy := kappaY c 1
    let pos : ℝ → V3 := fun s ↦ earthMoonApproxPos earthMoonTestEcc 1 0 (κy * s) 0 s
    κy ∈ Set.Ioo (1.98 : ℝ) 1.99 ∧
      (∀ s : ℝ, (pos s) 2 = 0) ∧
      IsSymmetricPlanarIC (pos 0, deriv pos 0) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, fun s ↦ earthMoonApproxPos_planar_z_eq_zero _ _ _ _ _,
    (earthMoonApproxPos_planar_initial_conditions _ _ _).2.2.2.2⟩
  all_goals
    simp only [kappaY_apply, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]
    norm_num

/-- Section 5.2 (`e = 0.0549`, actual Earth–Moon `2:1` planar Lyapunov orbit): `kappaY` has a
unique root `Jy ∈ [0, 3]` with `kappaY (earthMoonCMCoeffsHalfTau 0.0549) Jy = 2`, satisfying
`Jy ∈ (0.9287, 0.9288)` (`|Jy - 0.9287| < 0.0001`, matching line 913's `0.9287`), the residual at
`0.9287` is `< 0.00002`, and `cmHamiltonianN2` leaves `J_y, J_z = 0` invariant with `θ_y' = 2`. -/
theorem earthMoon_planar_2_1_N2_ecc :
    let c := earthMoonCMCoeffsHalfTau earthMoonEcc
    (∃! Jy ∈ Set.Icc (0 : ℝ) 3, kappaY c Jy = 2) ∧
      (∃ Jy ∈ Set.Ioo (0.9287 : ℝ) 0.9288, kappaY c Jy = 2 ∧
        |Jy - 0.9287| < 0.0001 ∧
        ∀ θy θz : ℝ,
          let X :=
            (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
              (cmHamiltonianN2 c) (!₂[θy, θz], !₂[Jy, 0])
          X.2 0 = 0 ∧ X.2 1 = 0 ∧ X.1 0 = 2) ∧
      |kappaY c 0.9287 - 2| < 0.00002 := by
  dsimp only
  set c := earthMoonCMCoeffsHalfTau earthMoonEcc
  have hc1 : 2 * c.α < 0 := by
    simp only [c, earthMoonCMCoeffsHalfTau_apply, earthMoonEcc_def]; norm_num
  have hc2 : 3 * c.α₁ ≤ 0 := by
    simp only [c, earthMoonCMCoeffsHalfTau_apply]; norm_num
  have ha : (2 : ℝ) < kappaY c 0.9287 := by
    simp only [c, kappaY_apply, earthMoonCMCoeffsHalfTau_apply, earthMoonEcc_def]; norm_num
  have hb : kappaY c 0.9288 < 2 := by
    simp only [c, kappaY_apply, earthMoonCMCoeffsHalfTau_apply, earthMoonEcc_def]; norm_num
  rw [kappaY_apply] at ha hb
  obtain ⟨huniq, Jy, hJyIoo, hJy0⟩ := existsUnique_quad_root_simple (a := 0.9287) (b := 0.9288)
    (R := 3) hc1 hc2 (by norm_num) (by norm_num) (by norm_num) ha hb
  rw [← kappaY_apply c Jy] at hJy0
  have hres : |kappaY c 0.9287 - 2| < 0.00002 := by
    simp only [c, kappaY_apply, earthMoonCMCoeffsHalfTau_apply, earthMoonEcc_def]; norm_num
  refine ⟨by simpa only [kappaY_apply] using huniq, ⟨Jy, hJyIoo, hJy0, ?_, fun θy θz ↦ ?_⟩, hres⟩
  · rw [abs_lt]; exact ⟨by linarith [hJyIoo.1], by linarith [hJyIoo.2]⟩
  · have hm := planarLyapunov_normalMode_cmHamiltonianN2 c θy θz Jy
    exact ⟨hm.1, hm.2.1, hm.2.2.trans hJy0⟩

/-- Exact `2π`-periodicity and perpendicular crossing symmetry of the `2:1` (`κ_y = 2`) Earth–Moon
planar Lyapunov approximate synodic orbit (`Section 5.2`, `lines 901–928`). -/
theorem earthMoon_planar_2_1_periodic :
    ∃ Jy ∈ Set.Ioo (0.9287 : ℝ) 0.9288,
      kappaY (earthMoonCMCoeffsHalfTau earthMoonEcc) Jy = 2 ∧
      Function.Periodic (fun f ↦ earthMoonApproxPos earthMoonEcc Jy 0 (2 * f) 0 f)
        (2 * Real.pi) ∧
      (∀ f : ℝ, (earthMoonApproxPos earthMoonEcc Jy 0 (2 * f) 0 f) 2 = 0) ∧
      IsSymmetricPlanarIC
        (earthMoonApproxPos earthMoonEcc Jy 0 0 0 0,
         deriv (fun s ↦ earthMoonApproxPos earthMoonEcc Jy 0 (2 * s) 0 s) 0) := by
  obtain ⟨_, ⟨Jy, hJyIoo, hJy0, _⟩, _⟩ := earthMoon_planar_2_1_N2_ecc
  have hper := earthMoonApproxPos_planar_periodic_of_commensurable (e := earthMoonEcc) (Jy := Jy)
    (κy := 2) (m := 2) (n := 1) one_ne_zero (by norm_num)
  have hic := (earthMoonApproxPos_planar_initial_conditions earthMoonEcc Jy 2).2.2.2.2
  dsimp only at hic
  rw [mul_zero] at hic
  exact ⟨Jy, hJyIoo, hJy0, by simpa only [Nat.cast_one, mul_one] using hper,
    fun f ↦ earthMoonApproxPos_planar_z_eq_zero earthMoonEcc Jy (2 * f) 0 f, hic⟩

/-! ### 4. Section 5.3: Vertical Lyapunov `2:1` and `3:2` orbits -/

/-- First-order (`N = 1`, `K₂`-only) vertical Lyapunov nonlinear frequency `Ω_z + 2 β J_z`
corresponding to `cmHamiltonianN1` on `J_y = 0`. -/
def kappaZLinear (c : CMNormalFormCoeffs) (Jz : ℝ) : ℝ := c.Ωz + 2 * c.β * Jz

theorem kappaZLinear_def (c : CMNormalFormCoeffs) :
    kappaZLinear c = fun Jz ↦ c.Ωz + 2 * c.β * Jz := by rfl

@[simp]
theorem kappaZLinear_apply (c : CMNormalFormCoeffs) (Jz : ℝ) :
    kappaZLinear c Jz = c.Ωz + 2 * c.β * Jz := by rfl

/-- On the vertical Lyapunov manifold `J_y = 0`, `θ_z'` under `cmHamiltonianN1` equals
`kappaZLinear c Jz`. -/
theorem kappaZLinear_eq_cmHamiltonianN1_thetaZ (c : CMNormalFormCoeffs) (θy θz Jz : ℝ) :
    ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (cmHamiltonianN1 c) (!₂[θy, θz], !₂[0, Jz])).1 1 = kappaZLinear c Jz := by
  rw [hamiltonianVectorField_cmHamiltonianN1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, kappaZLinear_apply]
  ring

/-- `kappaZLinear` equals `kappaZ` with cubic coefficient `β₁ = 0`. -/
theorem kappaZLinear_eq_kappaZ_zero_cubic (c : CMNormalFormCoeffs) (Jz : ℝ) :
    kappaZLinear c Jz = kappaZ { c with β₁ := 0 } Jz := by
  simp only [kappaZLinear_apply, kappaZ_apply]; ring

/-- Both `earthMoonCMCoeffs e` and `earthMoonCMCoeffsHalfTau e` share identical `kappaY` and
`kappaZ` frequency polynomials. -/
theorem kappa_halfTau_eq (e J : ℝ) :
    kappaY (earthMoonCMCoeffsHalfTau e) J = kappaY (earthMoonCMCoeffs e) J ∧
      kappaZ (earthMoonCMCoeffsHalfTau e) J = kappaZ (earthMoonCMCoeffs e) J ∧
      kappaYLinear (earthMoonCMCoeffsHalfTau e) J = kappaYLinear (earthMoonCMCoeffs e) J ∧
      kappaZLinear (earthMoonCMCoeffsHalfTau e) J = kappaZLinear (earthMoonCMCoeffs e) J := by
  simp only [kappaY_apply, kappaZ_apply, kappaYLinear_apply, kappaZLinear_apply,
    earthMoonCMCoeffsHalfTau_apply, earthMoonCMCoeffs_apply, and_self]

/-- Section 5.3 (`e = 0.2`, `N = 1` linear `2:1` vertical Lyapunov `κ_z = 2`): unique root on
`[0, 4]` lies in `(0.9768, 0.9769)` (within `0.001` of Figure 4's `0.9775`). -/
theorem earthMoon_vertical_2_1_N1_testEcc :
    let c := earthMoonCMCoeffsHalfTau earthMoonTestEcc
    (∃! Jz ∈ Set.Icc (0 : ℝ) 4, kappaZLinear c Jz = 2) ∧
      (2 - c.Ωz) / (2 * c.β) ∈ Set.Ioo (0.9768 : ℝ) 0.9769 ∧
      |(2 - c.Ωz) / (2 * c.β) - 0.9775| < 0.001 := by
  dsimp only
  set c := earthMoonCMCoeffsHalfTau earthMoonTestEcc
  have h2β : 2 * c.β < 0 := by
    simp only [c, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]; norm_num
  have hlo : (0.9768 : ℝ) < (2 - c.Ωz) / (2 * c.β) := by
    rw [lt_div_iff_of_neg h2β]
    simp only [c, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]; norm_num
  have hhi : (2 - c.Ωz) / (2 * c.β) < 0.9769 := by
    rw [div_lt_iff_of_neg h2β]
    simp only [c, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]; norm_num
  have hroot : kappaZLinear c ((2 - c.Ωz) / (2 * c.β)) = 2 := by
    rw [kappaZLinear_apply, mul_div_cancel₀ _ h2β.ne]; ring
  refine ⟨⟨(2 - c.Ωz) / (2 * c.β), ⟨⟨by linarith, by linarith⟩, hroot⟩, fun J' ⟨_, hJ'⟩ ↦ ?_⟩,
    ⟨hlo, hhi⟩, by rw [abs_lt]; constructor <;> linarith⟩
  rw [kappaZLinear_apply] at hJ'
  rw [eq_div_iff h2β.ne]; linarith

/-- Section 5.3 (`e = 0.2`, `N = 1` linear `3:2` vertical Lyapunov `κ_z = 3/2`): unique root on
`[0, 4]` lies in `(2.6992, 2.6993)` (within `0.004` of Figure 5's `2.7030`). -/
theorem earthMoon_vertical_3_2_N1_testEcc :
    let c := earthMoonCMCoeffsHalfTau earthMoonTestEcc
    (∃! Jz ∈ Set.Icc (0 : ℝ) 4, kappaZLinear c Jz = 3 / 2) ∧
      (3 / 2 - c.Ωz) / (2 * c.β) ∈ Set.Ioo (2.6992 : ℝ) 2.6993 ∧
      |(3 / 2 - c.Ωz) / (2 * c.β) - 2.7030| < 0.004 := by
  dsimp only
  set c := earthMoonCMCoeffsHalfTau earthMoonTestEcc
  have h2β : 2 * c.β < 0 := by
    simp only [c, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]; norm_num
  have hlo : (2.6992 : ℝ) < (3 / 2 - c.Ωz) / (2 * c.β) := by
    rw [lt_div_iff_of_neg h2β]
    simp only [c, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]; norm_num
  have hhi : (3 / 2 - c.Ωz) / (2 * c.β) < 2.6993 := by
    rw [div_lt_iff_of_neg h2β]
    simp only [c, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]; norm_num
  have hroot : kappaZLinear c ((3 / 2 - c.Ωz) / (2 * c.β)) = 3 / 2 := by
    rw [kappaZLinear_apply, mul_div_cancel₀ _ h2β.ne]; ring
  refine ⟨⟨(3 / 2 - c.Ωz) / (2 * c.β), ⟨⟨by linarith, by linarith⟩, hroot⟩, fun J' ⟨_, hJ'⟩ ↦ ?_⟩,
    ⟨hlo, hhi⟩, by rw [abs_lt]; constructor <;> linarith⟩
  rw [kappaZLinear_apply] at hJ'
  rw [eq_div_iff h2β.ne]; linarith

/-- Section 5.3 (`e = 0.2`, `N = 2` cubic `2:1` vertical Lyapunov `kappaZ = 2`): unique root on
`[0, 4]` lies in `(0.905, 0.906)`. -/
theorem earthMoon_vertical_2_1_N2_testEcc :
    let c := earthMoonCMCoeffsHalfTau earthMoonTestEcc
    (∃! Jz ∈ Set.Icc (0 : ℝ) 4, kappaZ c Jz = 2) ∧
      ∃ Jz ∈ Set.Ioo (0.905 : ℝ) 0.906, kappaZ c Jz = 2 := by
  dsimp only
  set c := earthMoonCMCoeffsHalfTau earthMoonTestEcc
  have hc1 : 2 * c.β < 0 := by
    simp only [c, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]; norm_num
  have hc2 : 3 * c.β₁ ≤ 0 := by
    simp only [c, earthMoonCMCoeffsHalfTau_apply]; norm_num
  have ha : (2 : ℝ) < kappaZ c 0.905 := by
    simp only [c, kappaZ_apply, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]; norm_num
  have hb : kappaZ c 0.906 < 2 := by
    simp only [c, kappaZ_apply, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]; norm_num
  rw [kappaZ_apply] at ha hb
  simpa only [kappaZ_apply] using existsUnique_quad_root_simple (a := 0.905) (b := 0.906) (R := 4)
    hc1 hc2 (by norm_num) (by norm_num) (by norm_num) ha hb

/-- Section 5.3 (`e = 0.2`, `N = 2` cubic `3:2` vertical Lyapunov `kappaZ = 3/2`): unique root on
`[0, 4]` lies in `(2.255, 2.256)`. -/
theorem earthMoon_vertical_3_2_N2_testEcc :
    let c := earthMoonCMCoeffsHalfTau earthMoonTestEcc
    (∃! Jz ∈ Set.Icc (0 : ℝ) 4, kappaZ c Jz = 3 / 2) ∧
      ∃ Jz ∈ Set.Ioo (2.255 : ℝ) 2.256, kappaZ c Jz = 3 / 2 := by
  dsimp only
  set c := earthMoonCMCoeffsHalfTau earthMoonTestEcc
  have hc1 : 2 * c.β < 0 := by
    simp only [c, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]; norm_num
  have hc2 : 3 * c.β₁ ≤ 0 := by
    simp only [c, earthMoonCMCoeffsHalfTau_apply]; norm_num
  have ha : (3 / 2 : ℝ) < kappaZ c 2.255 := by
    simp only [c, kappaZ_apply, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]; norm_num
  have hb : kappaZ c 2.256 < 3 / 2 := by
    simp only [c, kappaZ_apply, earthMoonCMCoeffsHalfTau_apply, earthMoonTestEcc_def]; norm_num
  rw [kappaZ_apply] at ha hb
  simpa only [kappaZ_apply] using existsUnique_quad_root_simple (a := 2.255) (b := 2.256) (R := 4)
    hc1 hc2 (by norm_num) (by norm_num) (by norm_num) ha hb

/-- Physical Earth–Moon (`e = 0.0549`) `N = 2` vertical Lyapunov `2:1` and `3:2` unique roots on
`[0, 4]`. -/
theorem earthMoon_vertical_N2_ecc :
    let c := earthMoonCMCoeffsHalfTau earthMoonEcc
    (∃! Jz ∈ Set.Icc (0 : ℝ) 4, kappaZ c Jz = 2) ∧
      (∃ Jz ∈ Set.Ioo (0.865 : ℝ) 0.866, kappaZ c Jz = 2) ∧
      (∃! Jz ∈ Set.Icc (0 : ℝ) 4, kappaZ c Jz = 3 / 2) ∧
      (∃ Jz ∈ Set.Ioo (2.224 : ℝ) 2.225, kappaZ c Jz = 3 / 2) := by
  dsimp only
  set c := earthMoonCMCoeffsHalfTau earthMoonEcc
  have hc1 : 2 * c.β < 0 := by
    simp only [c, earthMoonCMCoeffsHalfTau_apply, earthMoonEcc_def]; norm_num
  have hc2 : 3 * c.β₁ ≤ 0 := by
    simp only [c, earthMoonCMCoeffsHalfTau_apply]; norm_num
  have h2a : (2 : ℝ) < kappaZ c 0.865 := by
    simp only [c, kappaZ_apply, earthMoonCMCoeffsHalfTau_apply, earthMoonEcc_def]; norm_num
  have h2b : kappaZ c 0.866 < 2 := by
    simp only [c, kappaZ_apply, earthMoonCMCoeffsHalfTau_apply, earthMoonEcc_def]; norm_num
  have h3a : (3 / 2 : ℝ) < kappaZ c 2.224 := by
    simp only [c, kappaZ_apply, earthMoonCMCoeffsHalfTau_apply, earthMoonEcc_def]; norm_num
  have h3b : kappaZ c 2.225 < 3 / 2 := by
    simp only [c, kappaZ_apply, earthMoonCMCoeffsHalfTau_apply, earthMoonEcc_def]; norm_num
  rw [kappaZ_apply] at h2a h2b h3a h3b
  have r2 := existsUnique_quad_root_simple (a := 0.865) (b := 0.866) (R := 4)
    hc1 hc2 (by norm_num) (by norm_num) (by norm_num) h2a h2b
  have r3 := existsUnique_quad_root_simple (a := 2.224) (b := 2.225) (R := 4)
    hc1 hc2 (by norm_num) (by norm_num) (by norm_num) h3a h3b
  simp only [kappaZ_apply]
  exact ⟨r2.1, r2.2, r3.1, r3.2⟩

/-- Periodicity (`2π` for `2:1`, `4π` for `3:2`), `N = 2` vertical normal-mode invariance, and
horizontal `(X, Y)` non-constancy (`line 942`) along Earth–Moon vertical Lyapunov orbits. -/
theorem earthMoon_vertical_periodic_and_coupled :
    let c := earthMoonCMCoeffsHalfTau earthMoonTestEcc
    (∃ Jz₁ ∈ Set.Ioo (0.905 : ℝ) 0.906, kappaZ c Jz₁ = 2 ∧
      Function.Periodic (fun f ↦ earthMoonApproxPos earthMoonTestEcc 0 Jz₁ 0 (2 * f) f)
        (2 * Real.pi) ∧
      (∀ θy θz : ℝ,
        let X :=
          (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
            (cmHamiltonianN2 c) (!₂[θy, θz], !₂[0, Jz₁])
        X.2 0 = 0 ∧ X.2 1 = 0 ∧ X.1 1 = 2) ∧
      earthMoonApproxX 0 0 Jz₁ 0 0 0 ≠ earthMoonApproxX 0 0 Jz₁ 0 (Real.pi / 2) 0 ∧
      earthMoonApproxY 0 0 Jz₁ 0 (Real.pi / 4) 0 ≠ 0) ∧
    (∃ Jz₂ ∈ Set.Ioo (2.255 : ℝ) 2.256, kappaZ c Jz₂ = 3 / 2 ∧
      Function.Periodic (fun f ↦ earthMoonApproxPos earthMoonTestEcc 0 Jz₂ 0 ((3 / 2) * f) f)
        (4 * Real.pi) ∧
      (∀ θy θz : ℝ,
        let X :=
          (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
            (cmHamiltonianN2 c) (!₂[θy, θz], !₂[0, Jz₂])
        X.2 0 = 0 ∧ X.2 1 = 0 ∧ X.1 1 = 3 / 2) ∧
      earthMoonApproxX 0 0 Jz₂ 0 0 0 ≠ earthMoonApproxX 0 0 Jz₂ 0 (Real.pi / 2) 0 ∧
      earthMoonApproxY 0 0 Jz₂ 0 (Real.pi / 4) 0 ≠ 0) := by
  dsimp only
  obtain ⟨_, Jz₁, h1, hk1⟩ := earthMoon_vertical_2_1_N2_testEcc
  obtain ⟨_, Jz₂, h2, hk2⟩ := earthMoon_vertical_3_2_N2_testEcc
  have h1pos : 0 < Jz₁ := by linarith [h1.1]
  have h2pos : 0 < Jz₂ := by linarith [h2.1]
  have hp1 : Function.Periodic (fun f ↦ earthMoonApproxPos earthMoonTestEcc 0 Jz₁ 0 (2 * f) f)
      (2 * Real.pi) := by
    simpa only [Nat.cast_one, mul_one] using
      earthMoonApproxPos_vertical_periodic_of_commensurable (e := earthMoonTestEcc) (Jz := Jz₁)
        (κz := 2) (m := 2) (n := 1) one_ne_zero (by norm_num)
  have hp2 : Function.Periodic
      (fun f ↦ earthMoonApproxPos earthMoonTestEcc 0 Jz₂ 0 ((3 / 2) * f) f) (4 * Real.pi) := by
    have h4 : 2 * Real.pi * ((2 : ℕ) : ℝ) = 4 * Real.pi := by norm_num; ring
    simpa only [h4] using
      earthMoonApproxPos_vertical_periodic_of_commensurable (e := earthMoonTestEcc) (Jz := Jz₂)
        (κz := 3 / 2) (m := 3) (n := 2) (by norm_num) (by norm_num)
  refine ⟨⟨Jz₁, h1, hk1, hp1, fun θy θz ↦ ?_,
    earthMoonApproxX_vertical_circ_nonconst h1pos,
    earthMoonApproxY_vertical_circ_nonconst h1pos⟩,
    ⟨Jz₂, h2, hk2, hp2, fun θy θz ↦ ?_,
    earthMoonApproxX_vertical_circ_nonconst h2pos,
    earthMoonApproxY_vertical_circ_nonconst h2pos⟩⟩
  · have hm := verticalLyapunov_normalMode_cmHamiltonianN2
      (earthMoonCMCoeffsHalfTau earthMoonTestEcc) θy θz Jz₁
    exact ⟨hm.1, hm.2.1, hm.2.2.trans hk1⟩
  · have hm := verticalLyapunov_normalMode_cmHamiltonianN2
      (earthMoonCMCoeffsHalfTau earthMoonTestEcc) θy θz Jz₂
    exact ⟨hm.1, hm.2.1, hm.2.2.trans hk2⟩

/-! ### 5. Section 5.4: Halo bifurcation energy `E₁` and physical admissibility -/

/-- Circular (`e = 0`) Earth–Moon `L₁` halo bifurcation energy `E₁`: both using `\label{omyz}`
rounded frequencies (`∈ (0.30690, 0.30691)`) and exact unrounded collinear frequencies
(`ω_y(c₂), ω_z(c₂)`, giving `E₁ ∈ (0.30688, 0.30689)` matching line 972's `0.30688`). -/
theorem earthMoon_haloBifurcationEnergy_circular :
    let c₀ := earthMoonCMCoeffsHalfTau 0
    let c₂ := collinearCoeff .L₁ earthMoonMu 2
    let cExact := { c₀ with Ωy := omegaY c₂, Ωz := omegaZ c₂ }
    haloBifurcationEnergyPlanar c₀ ∈ Set.Ioo (0.30690 : ℝ) 0.30691 ∧
      haloBifurcationEnergyPlanar cExact ∈ Set.Ioo (0.30688 : ℝ) 0.30689 := by
  dsimp only
  have hround : haloBifurcationEnergyPlanar (earthMoonCMCoeffsHalfTau 0) ∈
      Set.Ioo (0.30690 : ℝ) 0.30691 := by
    simp only [haloBifurcationEnergyPlanar_apply, earthMoonCMCoeffsHalfTau_apply]
    constructor <;> norm_num
  refine ⟨hround, ?_⟩
  have hspec := earthMoon_linear_spectrum
  set c₂ := collinearCoeff .L₁ earthMoonMu 2
  set ωy := omegaY c₂; set ωz := omegaZ c₂
  have hwy := hspec.2.1; have hwz := hspec.2.2.1
  have hden_eq : ({ earthMoonCMCoeffsHalfTau 0 with Ωy := ωy, Ωz := ωz }.σ -
      2 * ({ earthMoonCMCoeffsHalfTau 0 with Ωy := ωy, Ωz := ωz }.α +
        { earthMoonCMCoeffsHalfTau 0 with Ωy := ωy, Ωz := ωz }.τ)) =
      (-0.072614915 : ℝ) - 2 * (-0.162101380 + (-0.23307061) / 2) := by
    simp only [earthMoonCMCoeffsHalfTau_apply]; norm_num
  have hden_pos : (0 : ℝ) < (-0.072614915 : ℝ) - 2 * (-0.162101380 + (-0.23307061) / 2) := by
    norm_num
  have hnum_lo : (2.2688310 : ℝ) * (2.3343857 - 2.2688312) < ωz * (ωy - ωz) := by
    have h1 : (0 : ℝ) < 2.3343857 - 2.2688312 := by norm_num
    have h2 : (2.3343857 - 2.2688312 : ℝ) < ωy - ωz := by linarith [hwy.1, hwz.2]
    nlinarith [hwz.1]
  have hnum_hi : ωz * (ωy - ωz) < (2.2688312 : ℝ) * (2.3343862 - 2.2688310) := by
    have h1 : 0 < ωy - ωz := by linarith [hwy.1, hwz.2]
    have h2 : ωy - ωz < (2.3343862 - 2.2688310 : ℝ) := by linarith [hwy.2, hwz.1]
    nlinarith [hwz.2]
  rw [haloBifurcationEnergyPlanar_apply]; dsimp only; rw [hden_eq]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]
    linarith [hnum_lo, (by norm_num :
      (0.30688 : ℝ) * ((-0.072614915 : ℝ) - 2 * (-0.162101380 + (-0.23307061) / 2)) <
        2.2688310 * (2.3343857 - 2.2688312))]
  · rw [div_lt_iff₀ hden_pos]
    linarith [hnum_hi, (by norm_num :
      (2.2688312 : ℝ) * (2.3343862 - 2.2688310) <
        0.30689 * ((-0.072614915 : ℝ) - 2 * (-0.162101380 + (-0.23307061) / 2)))]

/-- Elliptic (`e = 0.0549`) Earth–Moon `L₁` halo bifurcation energy `E₁`:
`E₁(0.0549) ∈ (0.30699, 0.30700)` (within `0.00002` of line 972's `0.30688 + 0.03221 e²`), and
`0.306870 < E₁(0) < E₁(0.0549)` (exceeding circular `CPS` benchmark `0.306870`). -/
theorem earthMoon_haloBifurcationEnergy_ecc :
    let E0 := haloBifurcationEnergyPlanar (earthMoonCMCoeffsHalfTau 0)
    let Ee := haloBifurcationEnergyPlanar (earthMoonCMCoeffsHalfTau earthMoonEcc)
    Ee ∈ Set.Ioo (0.30699 : ℝ) 0.30700 ∧ 0.306870 < E0 ∧ E0 < Ee ∧
      |Ee - (0.30688 + 0.03221 * earthMoonEcc ^ 2)| < 0.00002 := by
  dsimp only
  have h0 := earthMoon_haloBifurcationEnergy_circular.1
  have he : haloBifurcationEnergyPlanar (earthMoonCMCoeffsHalfTau earthMoonEcc) ∈
      Set.Ioo (0.30699 : ℝ) 0.30700 := by
    simp only [haloBifurcationEnergyPlanar_apply, earthMoonCMCoeffsHalfTau_apply,
      earthMoonEcc_def]
    constructor <;> norm_num
  have happrox : |haloBifurcationEnergyPlanar (earthMoonCMCoeffsHalfTau earthMoonEcc) -
      (0.30688 + 0.03221 * earthMoonEcc ^ 2)| < 0.00002 := by
    simp only [haloBifurcationEnergyPlanar_apply, earthMoonCMCoeffsHalfTau_apply,
      earthMoonEcc_def]
    norm_num
  exact ⟨he, by linarith [h0.1], by linarith [h0.2, he.1], happrox⟩

/-- Concrete erratum comparison (`Section 5.4`, `\label{frL6num}` line 1208): substituting
verbatim `earthMoonCMCoeffs 0.0549` (without halving `τ`) into `haloBifurcationEnergyPlanar`
yields `E₁ < 0.21`, confirming that line 1208 uses the `CPS` `2τ` normalization. -/
theorem earthMoon_haloBifurcationEnergy_verbatim_tau_erratum :
    haloBifurcationEnergyPlanar (earthMoonCMCoeffs earthMoonEcc) < 0.21 ∧
      0.207 < haloBifurcationEnergyPlanar (earthMoonCMCoeffs earthMoonEcc) := by
  simp only [haloBifurcationEnergyPlanar_apply, earthMoonCMCoeffs_apply, earthMoonEcc_def]
  constructor <;> norm_num

/-- Joint physical admissibility and non-vacuity check on Earth–Moon `L₁` (`e = 0.0549`) at
total action `ℰ = 0.5 > ℰ₁`: `0 < ℰ₁ < 0.5`, `0 < ℛ_{eq} < 0.5`, positive actions
`J_{y,H}, J_{z,H} > 0`, nonzero halo frequency `Ω_H > 0`, `CPS` scaling identity, exact northern
(`ψ = π/2`) and southern (`ψ = -π/2`) integral curves of `cmHamiltonianN1`, and `Z`-reflection of
the synodic halo trajectories. -/
theorem earthMoon_halo_physical_admissibility :
    let c := earthMoonCMCoeffsHalfTau earthMoonEcc
    let ℰ : ℝ := 0.5
    haloBifurcationActionPlanar c ∈ Set.Ioo (0 : ℝ) ℰ ∧
      haloReq c ℰ ∈ Set.Ioo (0 : ℝ) ℰ ∧
      0 < ℰ - haloReq c ℰ ∧
      c.α + c.β - c.σ + 2 * c.τ ≠ 0 ∧
      haloFreqUnnormalized c ℰ ∈ Set.Ioo (2.264 : ℝ) 2.266 ∧
      haloFreqCpsFormula c.Ωz (c.α / c.Ωz) (c.β / c.Ωz) (c.σ / c.Ωz) (c.τ / c.Ωz)
        ((c.Ωy - c.Ωz) / c.Ωz) ℰ = haloFreqUnnormalized c ℰ ∧
      (∀ (ψ : ℝ), ψ = Real.pi / 2 ∨ ψ = -Real.pi / 2 →
        let γ : ℝ → PhaseSpace2 := fun f ↦
          (!₂[haloFreqUnnormalized c ℰ * f + ψ, haloFreqUnnormalized c ℰ * f],
           !₂[haloReq c ℰ, ℰ - haloReq c ℰ])
        ∀ f : ℝ, HasDerivAt γ
          ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
            (cmHamiltonianN1 c) (γ f)) f) ∧
      (∀ f : ℝ,
        earthMoonApproxPos earthMoonEcc (haloReq c ℰ) (ℰ - haloReq c ℰ)
            ((haloFreqUnnormalized c ℰ * f + Real.pi) - Real.pi / 2)
            (haloFreqUnnormalized c ℰ * f + Real.pi) f =
          !₂[earthMoonApproxX earthMoonEcc (haloReq c ℰ) (ℰ - haloReq c ℰ)
                (haloFreqUnnormalized c ℰ * f + Real.pi / 2) (haloFreqUnnormalized c ℰ * f) f,
              earthMoonApproxY earthMoonEcc (haloReq c ℰ) (ℰ - haloReq c ℰ)
                (haloFreqUnnormalized c ℰ * f + Real.pi / 2) (haloFreqUnnormalized c ℰ * f) f,
              -earthMoonApproxZ earthMoonEcc (haloReq c ℰ) (ℰ - haloReq c ℰ)
                (haloFreqUnnormalized c ℰ * f + Real.pi / 2)
                (haloFreqUnnormalized c ℰ * f) f]) := by
  dsimp only
  set c := earthMoonCMCoeffsHalfTau earthMoonEcc
  obtain ⟨_, _, _, _, he_abs, _, _⟩ := earthMoon_params_valid
  have hnondeg := earthMoonCMCoeffsHalfTau_halo_nondeg he_abs.le
  have hden : c.α + c.β - c.σ + 2 * c.τ ≠ 0 := hnondeg.1
  have hE1 : haloBifurcationActionPlanar c ∈ Set.Ioo (0 : ℝ) 0.5 := by
    simp only [c, haloBifurcationActionPlanar_apply, earthMoonCMCoeffsHalfTau_apply,
      earthMoonEcc_def]
    constructor <;> norm_num
  have hReq : haloReq c 0.5 ∈ Set.Ioo (0 : ℝ) 0.5 := by
    simp only [c, haloReq_apply, earthMoonCMCoeffsHalfTau_apply, earthMoonEcc_def]
    constructor <;> norm_num
  have hOmH : haloFreqUnnormalized c 0.5 ∈ Set.Ioo (2.264 : ℝ) 2.266 := by
    simp only [c, haloFreqUnnormalized_apply, earthMoonCMCoeffsHalfTau_apply, earthMoonEcc_def]
    constructor <;> norm_num
  have hOz : c.Ωz ≠ 0 := by
    simp only [c, earthMoonCMCoeffsHalfTau_apply, earthMoonEcc_def]
    norm_num
  refine ⟨hE1, hReq, by linarith [hReq.2], hden, hOmH, haloFreq_cps_bridge c 0.5 hOz, ?_, ?_⟩
  · intro ψ hψ f
    have hd := (hasDerivAt_haloOrbit_cmHamiltonianN1 c 0 0.5 hψ hden).1 f
    simpa only [zero_add] using hd
  · intro f
    exact earthMoonApproxPos_halo_north_south_Z_reflection earthMoonEcc (haloReq c 0.5)
      (0.5 - haloReq c 0.5) (haloFreqUnnormalized c 0.5 * f) f

end Papers.arxiv_2510_21937
