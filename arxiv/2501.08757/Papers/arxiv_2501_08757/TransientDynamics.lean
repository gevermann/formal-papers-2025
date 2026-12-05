

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fasma Diele, Andrew L. Krause, Deborah
   Lacitignola, Carmela Marangi, Angela Monti, Edgardo Villar-Sepúlveda, "Transient Instability
   and Patterns of Reactivity in Diffusive-Chemotaxis Soil Carbon Dynamics", arXiv:2501.08757,
   https://arxiv.org/abs/2501.08757, DOI: https://doi.org/10.1007/s11538-025-01543-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08757.LinearStability

import PaperLib.Analysis.Matrix.TransientGrowth.Planar

/-!
# Spatial Reactivity, Hermitian Dispersion, and Return-Time Optimization

This module formalizes Subsection 3.2 (`\label{sec:react_in}`) and the optimal-return-time
wavenumber selection of Subsection 4.2 (`\label{tab:k2_cases_clean}`) for the linearized mode
Jacobian `ChemotaxisPDE.modeJacobian`:

- Semigroup amplification envelope `amplificationEnvelope` (`ρ_k(t) = ‖exp (t • J_k)‖`), asymptotic
  Lyapunov exponent `α(J_k)`, right-hand initial slopes equal to reactivity `r(J_k)`, two-sided
  envelope bracket `e^{t α(J_k)} ≤ ρ_k(t) ≤ e^{t r(J_k)}`, and reactivity characterization
  `J_k.IsReactive ↔ ∃ t > 0, 1 < ρ_k(t)`.
- Homogeneous Jacobian reactivity criterion `\label{prop:J*reactive}` and entry sign consequences.
- Hermitian dispersion quadratic `\tilde{h}(k²)` (`\label{eq:charpol2}`), mode reactivity
  equivalence `J_k.IsReactive ↔ \tilde{h}(k²) < 0`, exact reactive wavenumber bands for Case 1
  (`ã < 0`) and Case 2 (`0 ≤ ã` and `J₀.IsReactive`, including the balanced degenerate case
  `ã = 0`), the impossibility of Case 3 under `|β ℓ(u₀)| ≤ 2 √(D_u D_v)` and non-reactive
  trace-negative `J₀`, and the sharp reactivity equivalence `\label{prop_15}`.
- Global dispersion-minimum selection `optimalReturnTimeWavenumber` over the reactive set
  (`\label{tab:k2_cases_clean}`), extending cleanly to the balanced boundary `ã = 0`.

## Main declarations

- `Papers.arxiv_2501_08757.ChemotaxisPDE.amplificationEnvelope`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.tendsto_inv_mul_log_amplificationEnvelope_atTop`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.tendsto_amplificationEnvelope_sub_one_div_nhdsGT`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.tendsto_inv_mul_log_amplificationEnvelope_nhdsGT`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.amplificationEnvelope_bracket`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.isReactive_modeJacobian_iff_exists_one_lt`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.reactivity_modeJacobian_eq`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.isReactive_reactJacobian_iff`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.reactJacobian_param_identity`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.reactJacobian_diag_nonpos_of_not_isReactive`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.dispersionA_neg_of_not_isReactive`.
- `Papers.arxiv_2501_08757.ChemotaxisPDE.hermitianDispersion`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.hermitianDispersionQuadCoeff`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.hermitianDispersionLinCoeff`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.hermitianDispersionConstCoeff`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.hermitianDispersionDisc`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.hermitianRootLower`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.hermitianRootUpper`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.hermitianRootLinear`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.det_hermitianPart_modeJacobian_eq`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.isReactive_modeJacobian_iff_hermitianDispersion_neg`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.exists_reactive_mode_of_case1`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.exists_reactive_mode_of_case2`,
  `ChemotaxisPDE.not_isReactive_modeJacobian_of_not_isReactive_reactJacobian`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.exists_reactive_mode_iff`.
- `Papers.arxiv_2501_08757.ChemotaxisPDE.optimalReturnTimeWavenumber`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.optimalReturnTimeWavenumber_min_dispersionPoly`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.optimalReturnTimeWavenumber_min_of_isReactive`.

## Source correspondence

- `main_arxiv.tex`:
  - Section `\label{Sec_characterizing}`, Subsection `\label{sec:react_in}`
    (`\label{prop:J*reactive}`, `\label{eq:charpol2}`, `\label{eq_range_wave_react}`,
    `\label{prop_15}`): `amplificationEnvelope`, `isReactive_reactJacobian_iff`,
    `hermitianDispersion`, `hermitianDispersionDisc`, `hermitianRootLower`, `hermitianRootUpper`,
    `exists_reactive_mode_of_case1`, `exists_reactive_mode_of_case2`,
    `not_isReactive_modeJacobian_of_not_isReactive_reactJacobian`, `exists_reactive_mode_iff`.
  - Section 4.2, `\label{tab:k2_cases_clean}`: `optimalReturnTimeWavenumber`,
    `optimalReturnTimeWavenumber_min_dispersionPoly`.
-/

@[expose] public section

noncomputable section

open Matrix Filter Set NormedSpace
open scoped Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2501_08757

namespace ChemotaxisPDE

/-! ### 1. Amplification Envelope and Reactivity of `J₀` and `J_k` -/

section AmplificationEnvelope

/-- Semigroup amplification envelope `ρ_k(t) = ‖exp (t • J_k)‖` in the Euclidean `ℓ²` operator
norm. -/
def amplificationEnvelope (P : ChemotaxisPDE) (u₀ v₀ k2 t : ℝ) : ℝ :=
  ‖NormedSpace.exp (t • P.modeJacobian u₀ v₀ k2)‖

theorem amplificationEnvelope_def (P : ChemotaxisPDE) (u₀ v₀ k2 t : ℝ) :
    P.amplificationEnvelope u₀ v₀ k2 t = ‖NormedSpace.exp (t • P.modeJacobian u₀ v₀ k2)‖ := by
  rfl

@[simp]
theorem amplificationEnvelope_zero (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.amplificationEnvelope u₀ v₀ k2 0 = 1 := by
  have hb :=
    Matrix.exp_smul_spectralAbscissa_le_exp_smul_reactivity (P.modeJacobian u₀ v₀ k2) le_rfl
  rw [zero_mul, zero_mul, Real.exp_zero] at hb
  exact le_antisymm hb.2 hb.1

theorem amplificationEnvelope_nonneg (P : ChemotaxisPDE) (u₀ v₀ k2 t : ℝ) :
    0 ≤ P.amplificationEnvelope u₀ v₀ k2 t := norm_nonneg _

/-- Asymptotic Lyapunov exponent equals `α(J_k)`:
`t⁻¹ * log ρ_k(t) → α(J_k)` as `t → +∞`. -/
theorem tendsto_inv_mul_log_amplificationEnvelope_atTop (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (P.amplificationEnvelope u₀ v₀ k2 t)) atTop
      (𝓝 (P.modeJacobian u₀ v₀ k2).spectralAbscissa) :=
  Matrix.tendsto_inv_mul_log_l2_opNorm_exp_atTop (P.modeJacobian u₀ v₀ k2)

/-- Right-hand initial slope equals reactivity:
`(ρ_k(t) - 1) / t → r(J_k)` as `t → 0⁺`. -/
theorem tendsto_amplificationEnvelope_sub_one_div_nhdsGT (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    Tendsto (fun t : ℝ ↦ (P.amplificationEnvelope u₀ v₀ k2 t - 1) / t) (𝓝[>] 0)
      (𝓝 (P.modeJacobian u₀ v₀ k2).reactivity) :=
  Matrix.tendsto_l2_opNorm_exp_sub_one_div_nhdsGT (P.modeJacobian u₀ v₀ k2)

/-- Right-hand logarithmic slope equals reactivity:
`t⁻¹ * log ρ_k(t) → r(J_k)` as `t → 0⁺`. -/
theorem tendsto_inv_mul_log_amplificationEnvelope_nhdsGT (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (P.amplificationEnvelope u₀ v₀ k2 t)) (𝓝[>] 0)
      (𝓝 (P.modeJacobian u₀ v₀ k2).reactivity) :=
  Matrix.tendsto_inv_mul_log_l2_opNorm_exp_nhdsGT (P.modeJacobian u₀ v₀ k2)

/-- Two-sided envelope bracket `e^{t α(J_k)} ≤ ρ_k(t) ≤ e^{t r(J_k)}` for `t ≥ 0`. -/
theorem amplificationEnvelope_bracket (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t * (P.modeJacobian u₀ v₀ k2).spectralAbscissa) ≤
        P.amplificationEnvelope u₀ v₀ k2 t ∧
      P.amplificationEnvelope u₀ v₀ k2 t ≤
        Real.exp (t * (P.modeJacobian u₀ v₀ k2).reactivity) :=
  Matrix.exp_smul_spectralAbscissa_le_exp_smul_reactivity (P.modeJacobian u₀ v₀ k2) ht

/-- Transient growth characterization: `J_k` is reactive iff `∃ t > 0, 1 < ρ_k(t)`. -/
theorem isReactive_modeJacobian_iff_exists_one_lt (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    (P.modeJacobian u₀ v₀ k2).IsReactive ↔
      ∃ t : ℝ, 0 < t ∧ 1 < P.amplificationEnvelope u₀ v₀ k2 t :=
  Matrix.isReactive_iff_exists_one_lt_l2_opNorm_exp (P.modeJacobian u₀ v₀ k2)

/-- Closed-form reactivity formula for `J_k` via `Matrix.reactivity_finTwo_real`. -/
theorem reactivity_modeJacobian_eq (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    (P.modeJacobian u₀ v₀ k2).reactivity =
      ((P.modeJacobian u₀ v₀ k2 0 0 + P.modeJacobian u₀ v₀ k2 1 1) +
        Real.sqrt ((P.modeJacobian u₀ v₀ k2 0 0 - P.modeJacobian u₀ v₀ k2 1 1) ^ 2 +
          (P.modeJacobian u₀ v₀ k2 0 1 + P.modeJacobian u₀ v₀ k2 1 0) ^ 2)) / 2 :=
  Matrix.reactivity_finTwo_real (P.modeJacobian u₀ v₀ k2)

/-- **Reactivity of the homogeneous Jacobian `J₀`**:
when `J₀.trace ≤ 0` (in particular under `IsHomogStable`), `J₀` is reactive iff
`f_u g_v - (f_v + g_u)² / 4 < 0`. -/
theorem isReactive_reactJacobian_iff {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (htr : (P.reactJacobian u₀ v₀).trace ≤ 0) :
    (P.reactJacobian u₀ v₀).IsReactive ↔
      P.reactJacobian u₀ v₀ 0 0 * P.reactJacobian u₀ v₀ 1 1 -
        (P.reactJacobian u₀ v₀ 0 1 + P.reactJacobian u₀ v₀ 1 0) ^ 2 / 4 < 0 :=
  Matrix.isReactive_finTwo_real_iff_det_lt_of_trace_nonpos htr

/-- Determinant–off-diagonal identity for the `2 × 2` reaction Jacobian `J₀`:
`4 det(J₀) - (f_v - g_u)² = 4 f_u g_v - (f_v + g_u)²`. -/
theorem reactJacobian_param_identity (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    4 * (P.reactJacobian u₀ v₀).det -
        (P.reactJacobian u₀ v₀ 0 1 - P.reactJacobian u₀ v₀ 1 0) ^ 2 =
      4 * (P.reactJacobian u₀ v₀ 0 0 * P.reactJacobian u₀ v₀ 1 1) -
        (P.reactJacobian u₀ v₀ 0 1 + P.reactJacobian u₀ v₀ 1 0) ^ 2 := by
  rw [Matrix.det_fin_two]
  ring

/-- When `J₀` has negative trace and is not reactive, its diagonal entries `f_u, g_v` are both
nonpositive (including the boundary case `f_u g_v = 0` with `f_v + g_u = 0`). -/
theorem reactJacobian_diag_nonpos_of_not_isReactive {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (htr : (P.reactJacobian u₀ v₀).trace < 0)
    (hnr : ¬ (P.reactJacobian u₀ v₀).IsReactive) :
    P.reactJacobian u₀ v₀ 0 0 ≤ 0 ∧ P.reactJacobian u₀ v₀ 1 1 ≤ 0 := by
  rw [isReactive_reactJacobian_iff htr.le, not_lt] at hnr
  rw [Matrix.trace_fin_two] at htr
  have hprod : 0 ≤ P.reactJacobian u₀ v₀ 0 0 * P.reactJacobian u₀ v₀ 1 1 := by
    nlinarith [sq_nonneg (P.reactJacobian u₀ v₀ 0 1 + P.reactJacobian u₀ v₀ 1 0)]
  refine ⟨?_, ?_⟩
  · by_contra! hfu
    have hgv : P.reactJacobian u₀ v₀ 1 1 < 0 := by linarith
    have : P.reactJacobian u₀ v₀ 0 0 * P.reactJacobian u₀ v₀ 1 1 < 0 :=
      mul_neg_of_pos_of_neg hfu hgv
    linarith
  · by_contra! hgv
    have hfu : P.reactJacobian u₀ v₀ 0 0 < 0 := by linarith
    have : P.reactJacobian u₀ v₀ 0 0 * P.reactJacobian u₀ v₀ 1 1 < 0 :=
      mul_neg_of_neg_of_pos hfu hgv
    linarith

/-- Under `HasPosDiff`, negative trace of `J₀`, and non-reactivity of `J₀`, `A = D_u g_v + D_v f_u`
is strictly negative. -/
theorem dispersionA_neg_of_not_isReactive {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (hdiff : P.HasPosDiff) (htr : (P.reactJacobian u₀ v₀).trace < 0)
    (hnr : ¬ (P.reactJacobian u₀ v₀).IsReactive) :
    P.dispersionA u₀ v₀ < 0 := by
  obtain ⟨hDu, hDv⟩ := (hasPosDiff_iff).mp hdiff
  obtain ⟨hfu, hgv⟩ := reactJacobian_diag_nonpos_of_not_isReactive htr hnr
  rw [Matrix.trace_fin_two] at htr
  rw [dispersionA_def]
  rcases lt_or_eq_of_le hgv with hgv_lt | hgv_eq
  · have h1 : P.Du * P.reactJacobian u₀ v₀ 1 1 < 0 := mul_neg_of_pos_of_neg hDu hgv_lt
    have h2 : P.Dv * P.reactJacobian u₀ v₀ 0 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hDv.le hfu
    linarith
  · have hfu_lt : P.reactJacobian u₀ v₀ 0 0 < 0 := by linarith
    have h1 : P.Du * P.reactJacobian u₀ v₀ 1 1 = 0 := by rw [hgv_eq, mul_zero]
    have h2 : P.Dv * P.reactJacobian u₀ v₀ 0 0 < 0 := mul_neg_of_pos_of_neg hDv hfu_lt
    linarith

end AmplificationEnvelope

/-! ### 2. Hermitian Dispersion Quadratic and Reactivity Classification (`\label{prop_15}`) -/

section HermitianDispersion

/-- Hermitian dispersion polynomial `\tilde{h}(k²)` of the linearized mode Jacobian `J_k`. -/
def hermitianDispersion (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : ℝ :=
  P.dispersionPoly u₀ v₀ k2 -
    ((P.reactJacobian u₀ v₀ 0 1 - P.reactJacobian u₀ v₀ 1 0 +
      P.beta * P.ell u₀ * k2) / 2) ^ 2

theorem hermitianDispersion_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.hermitianDispersion u₀ v₀ k2 =
      P.dispersionPoly u₀ v₀ k2 -
        ((P.reactJacobian u₀ v₀ 0 1 - P.reactJacobian u₀ v₀ 1 0 +
          P.beta * P.ell u₀ * k2) / 2) ^ 2 := by rfl

/-- Leading `k⁴` coefficient of `\tilde{h}(k²)`: `D_u D_v - β² ℓ(u₀)² / 4`. -/
def hermitianDispersionQuadCoeff (P : ChemotaxisPDE) (u₀ : ℝ) : ℝ :=
  P.Du * P.Dv - (P.beta * P.ell u₀) ^ 2 / 4

theorem hermitianDispersionQuadCoeff_def (P : ChemotaxisPDE) (u₀ : ℝ) :
    P.hermitianDispersionQuadCoeff u₀ = P.Du * P.Dv - (P.beta * P.ell u₀) ^ 2 / 4 := by rfl

/-- Linear `-k²` coefficient of `\tilde{h}(k²)`: `A + (f_v + g_u) β ℓ(u₀) / 2`. -/
def hermitianDispersionLinCoeff (P : ChemotaxisPDE) (u₀ v₀ : ℝ) : ℝ :=
  P.dispersionA u₀ v₀ +
    (P.reactJacobian u₀ v₀ 0 1 + P.reactJacobian u₀ v₀ 1 0) * (P.beta * P.ell u₀) / 2

theorem hermitianDispersionLinCoeff_def (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.hermitianDispersionLinCoeff u₀ v₀ =
      P.dispersionA u₀ v₀ +
        (P.reactJacobian u₀ v₀ 0 1 + P.reactJacobian u₀ v₀ 1 0) * (P.beta * P.ell u₀) / 2 := by
  rfl

/-- Constant term `\tilde{h}(0)` of `\tilde{h}(k²)`: `f_u g_v - (f_v + g_u)² / 4`. -/
def hermitianDispersionConstCoeff (P : ChemotaxisPDE) (u₀ v₀ : ℝ) : ℝ :=
  P.reactJacobian u₀ v₀ 0 0 * P.reactJacobian u₀ v₀ 1 1 -
    (P.reactJacobian u₀ v₀ 0 1 + P.reactJacobian u₀ v₀ 1 0) ^ 2 / 4

theorem hermitianDispersionConstCoeff_def (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.hermitianDispersionConstCoeff u₀ v₀ =
      P.reactJacobian u₀ v₀ 0 0 * P.reactJacobian u₀ v₀ 1 1 -
        (P.reactJacobian u₀ v₀ 0 1 + P.reactJacobian u₀ v₀ 1 0) ^ 2 / 4 := by rfl

/-- Discriminant `\tilde{Δ}` of the quadratic Hermitian dispersion polynomial `\tilde{h}(k²)`. -/
def hermitianDispersionDisc (P : ChemotaxisPDE) (u₀ v₀ : ℝ) : ℝ :=
  P.hermitianDispersionLinCoeff u₀ v₀ ^ 2 -
    4 * P.hermitianDispersionQuadCoeff u₀ * P.hermitianDispersionConstCoeff u₀ v₀

theorem hermitianDispersionDisc_def (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.hermitianDispersionDisc u₀ v₀ =
      P.hermitianDispersionLinCoeff u₀ v₀ ^ 2 -
        4 * P.hermitianDispersionQuadCoeff u₀ * P.hermitianDispersionConstCoeff u₀ v₀ := by rfl

/-- Lower Hermitian dispersion root formula `\tilde{k}_m`. -/
def hermitianRootLower (P : ChemotaxisPDE) (u₀ v₀ : ℝ) : ℝ :=
  (P.hermitianDispersionLinCoeff u₀ v₀ - Real.sqrt (P.hermitianDispersionDisc u₀ v₀)) /
    (2 * P.hermitianDispersionQuadCoeff u₀)

theorem hermitianRootLower_def (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.hermitianRootLower u₀ v₀ =
      (P.hermitianDispersionLinCoeff u₀ v₀ - Real.sqrt (P.hermitianDispersionDisc u₀ v₀)) /
        (2 * P.hermitianDispersionQuadCoeff u₀) := by rfl

/-- Upper Hermitian dispersion root formula `\tilde{k}_p`. -/
def hermitianRootUpper (P : ChemotaxisPDE) (u₀ v₀ : ℝ) : ℝ :=
  (P.hermitianDispersionLinCoeff u₀ v₀ + Real.sqrt (P.hermitianDispersionDisc u₀ v₀)) /
    (2 * P.hermitianDispersionQuadCoeff u₀)

theorem hermitianRootUpper_def (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.hermitianRootUpper u₀ v₀ =
      (P.hermitianDispersionLinCoeff u₀ v₀ + Real.sqrt (P.hermitianDispersionDisc u₀ v₀)) /
        (2 * P.hermitianDispersionQuadCoeff u₀) := by rfl

/-- Degenerate-quadratic Hermitian root `C̃ / B̃` when `ã = 0` (`D_u D_v = β² ℓ(u₀)² / 4`) and
`B̃ ≠ 0`. -/
def hermitianRootLinear (P : ChemotaxisPDE) (u₀ v₀ : ℝ) : ℝ :=
  P.hermitianDispersionConstCoeff u₀ v₀ / P.hermitianDispersionLinCoeff u₀ v₀

theorem hermitianRootLinear_def (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.hermitianRootLinear u₀ v₀ =
      P.hermitianDispersionConstCoeff u₀ v₀ / P.hermitianDispersionLinCoeff u₀ v₀ := by rfl

/-- Determinant of the Hermitian part `H(J_k) = (J_k + J_kᵀ)/2` equals `\tilde{h}(k²)`. -/
theorem det_hermitianPart_modeJacobian_eq (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    ((1 / 2 : ℝ) • (P.modeJacobian u₀ v₀ k2 + (P.modeJacobian u₀ v₀ k2)ᵀ)).det =
      P.hermitianDispersion u₀ v₀ k2 := by
  rw [Matrix.det_fin_two, hermitianDispersion_def, dispersionPoly_def, dispersionA_def,
    Matrix.det_fin_two]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
    modeJacobian_zero_zero, modeJacobian_zero_one, modeJacobian_one_zero, modeJacobian_one_one]
  ring

/-- Expanded quadratic expression for `\tilde{h}(k²)` in powers of `k²`. -/
theorem hermitianDispersion_eq_quadratic (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.hermitianDispersion u₀ v₀ k2 =
      P.hermitianDispersionQuadCoeff u₀ * k2 ^ 2 -
        P.hermitianDispersionLinCoeff u₀ v₀ * k2 +
        P.hermitianDispersionConstCoeff u₀ v₀ := by
  rw [hermitianDispersion_def, dispersionPoly_def, hermitianDispersionQuadCoeff_def,
    hermitianDispersionLinCoeff_def, hermitianDispersionConstCoeff_def, dispersionA_def,
    Matrix.det_fin_two]
  ring

theorem hermitianDispersion_zero (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.hermitianDispersion u₀ v₀ 0 = P.hermitianDispersionConstCoeff u₀ v₀ := by
  rw [hermitianDispersion_eq_quadratic]
  ring

theorem hermitianDispersion_le_dispersionPoly (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.hermitianDispersion u₀ v₀ k2 ≤ P.dispersionPoly u₀ v₀ k2 := by
  rw [hermitianDispersion_def]
  linarith [sq_nonneg ((P.reactJacobian u₀ v₀ 0 1 - P.reactJacobian u₀ v₀ 1 0 +
    P.beta * P.ell u₀ * k2) / 2)]

/-- Mode reactivity equivalence: when `J₀.trace ≤ 0` and `D_u, D_v, k2 ≥ 0`,
`J_k` is reactive iff `\tilde{h}(k²) < 0`. -/
theorem isReactive_modeJacobian_iff_hermitianDispersion_neg {P : ChemotaxisPDE}
    {u₀ v₀ k2 : ℝ} (htr : (P.reactJacobian u₀ v₀).trace ≤ 0)
    (hDu : 0 ≤ P.Du) (hDv : 0 ≤ P.Dv) (hk : 0 ≤ k2) :
    (P.modeJacobian u₀ v₀ k2).IsReactive ↔ P.hermitianDispersion u₀ v₀ k2 < 0 := by
  have htr_k : (P.modeJacobian u₀ v₀ k2).trace ≤ 0 := by
    rw [modeJacobian_trace]
    rw [Matrix.trace_fin_two] at htr
    nlinarith [mul_nonneg hk (add_nonneg hDu hDv)]
  rw [Matrix.isReactive_finTwo_real_iff_det_lt_of_trace_nonpos htr_k,
    hermitianDispersion_eq_quadratic, hermitianDispersionQuadCoeff_def,
    hermitianDispersionLinCoeff_def, hermitianDispersionConstCoeff_def, dispersionA_def]
  simp only [modeJacobian_zero_zero, modeJacobian_zero_one, modeJacobian_one_zero,
    modeJacobian_one_one]
  constructor <;> intro h <;> linarith

theorem hermitianRootUpper_le_lower_of_quad_neg {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (hquad : P.hermitianDispersionQuadCoeff u₀ < 0) :
    P.hermitianRootUpper u₀ v₀ ≤ P.hermitianRootLower u₀ v₀ := by
  rw [hermitianRootUpper_def, hermitianRootLower_def]
  have hden : 2 * P.hermitianDispersionQuadCoeff u₀ < 0 := by linarith
  have hs : 0 ≤ Real.sqrt (P.hermitianDispersionDisc u₀ v₀) := Real.sqrt_nonneg _
  rw [div_le_iff_of_neg hden, div_mul_cancel₀ _ hden.ne]
  linarith

theorem hermitianDispersion_eq_factor {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hquad : P.hermitianDispersionQuadCoeff u₀ ≠ 0)
    (hdisc : 0 ≤ P.hermitianDispersionDisc u₀ v₀) :
    P.hermitianDispersion u₀ v₀ k2 =
      P.hermitianDispersionQuadCoeff u₀ *
        (k2 - P.hermitianRootLower u₀ v₀) *
        (k2 - P.hermitianRootUpper u₀ v₀) := by
  set a := P.hermitianDispersionQuadCoeff u₀
  set B := P.hermitianDispersionLinCoeff u₀ v₀
  set c := P.hermitianDispersionConstCoeff u₀ v₀
  set D := P.hermitianDispersionDisc u₀ v₀
  have hD : D = B ^ 2 - 4 * a * c := hermitianDispersionDisc_def P u₀ v₀
  have hs : Real.sqrt D ^ 2 = D := Real.sq_sqrt hdisc
  rw [hermitianDispersion_eq_quadratic, hermitianRootLower_def, hermitianRootUpper_def]
  change a * k2 ^ 2 - B * k2 + c =
    a * (k2 - (B - Real.sqrt D) / (2 * a)) * (k2 - (B + Real.sqrt D) / (2 * a))
  have h1 : a * (k2 - (B - Real.sqrt D) / (2 * a)) * (k2 - (B + Real.sqrt D) / (2 * a)) =
      a * k2 ^ 2 - B * k2 + (B ^ 2 - Real.sqrt D ^ 2) / (4 * a) := by
    field_simp [hquad]
    ring
  rw [h1, hs, hD]
  field_simp [hquad]
  ring

/-- Chemotaxis-dominated regime (`ã < 0`) with negative discriminant (`\tilde{Δ} < 0`):
`\tilde{h}(k²) < 0` for all `k² ∈ ℝ`. -/
theorem hermitianDispersion_neg_of_case1_disc_neg {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (hquad : P.hermitianDispersionQuadCoeff u₀ < 0)
    (hdisc : P.hermitianDispersionDisc u₀ v₀ < 0) (k2 : ℝ) :
    P.hermitianDispersion u₀ v₀ k2 < 0 := by
  set a := P.hermitianDispersionQuadCoeff u₀
  set B := P.hermitianDispersionLinCoeff u₀ v₀
  set c := P.hermitianDispersionConstCoeff u₀ v₀
  rw [hermitianDispersion_eq_quadratic]
  change a * k2 ^ 2 - B * k2 + c < 0
  have hid : 4 * a * (a * k2 ^ 2 - B * k2 + c) =
      (2 * a * k2 - B) ^ 2 - (B ^ 2 - 4 * a * c) := by ring
  have hD : B ^ 2 - 4 * a * c = P.hermitianDispersionDisc u₀ v₀ :=
    (hermitianDispersionDisc_def P u₀ v₀).symm
  have hpos : 0 < 4 * a * (a * k2 ^ 2 - B * k2 + c) := by
    rw [hid, hD]
    linarith [sq_nonneg (2 * a * k2 - B)]
  nlinarith

/-- Chemotaxis-dominated regime (`ã < 0`) with nonnegative discriminant (`0 ≤ \tilde{Δ}`):
exact reactive set `\tilde{h}(k²) < 0 ↔ k² < \tilde{k}_p ∨ \tilde{k}_m < k²`
(with `\tilde{k}_p ≤ \tilde{k}_m`). -/
theorem hermitianDispersion_neg_iff_of_case1_disc_nonneg {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hquad : P.hermitianDispersionQuadCoeff u₀ < 0)
    (hdisc : 0 ≤ P.hermitianDispersionDisc u₀ v₀) :
    P.hermitianDispersion u₀ v₀ k2 < 0 ↔
      k2 < P.hermitianRootUpper u₀ v₀ ∨ P.hermitianRootLower u₀ v₀ < k2 := by
  rw [hermitianDispersion_eq_factor hquad.ne hdisc]
  have hord : P.hermitianRootUpper u₀ v₀ ≤ P.hermitianRootLower u₀ v₀ :=
    hermitianRootUpper_le_lower_of_quad_neg hquad
  have hmul : P.hermitianDispersionQuadCoeff u₀ * (k2 - P.hermitianRootLower u₀ v₀) *
      (k2 - P.hermitianRootUpper u₀ v₀) < 0 ↔
      0 < (k2 - P.hermitianRootLower u₀ v₀) * (k2 - P.hermitianRootUpper u₀ v₀) := by
    rw [mul_assoc]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos hquad h⟩
  rw [hmul, mul_pos_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · right; linarith
    · left; linarith
  · rintro (hlt | hgt)
    · right; exact ⟨by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith⟩

/-- Positive-wavenumber reactive set when `ã < 0`, `0 ≤ \tilde{Δ}`, and `k² > 0`:
`\tilde{h}(k²) < 0 ↔ k² ∈ Ioo 0 \tilde{k}_p ∨ \tilde{k}_m < k²`. -/
theorem hermitianDispersion_neg_pos_iff_of_case1_both_pos {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hquad : P.hermitianDispersionQuadCoeff u₀ < 0)
    (hdisc : 0 ≤ P.hermitianDispersionDisc u₀ v₀) (hk2 : 0 < k2) :
    P.hermitianDispersion u₀ v₀ k2 < 0 ↔
      k2 ∈ Set.Ioo 0 (P.hermitianRootUpper u₀ v₀) ∨ P.hermitianRootLower u₀ v₀ < k2 := by
  rw [hermitianDispersion_neg_iff_of_case1_disc_nonneg hquad hdisc, Set.mem_Ioo]
  exact ⟨fun h ↦ h.imp (fun hlt ↦ ⟨hk2, hlt⟩) id, fun h ↦ h.imp (fun ⟨_, hlt⟩ ↦ hlt) id⟩

/-- Positive-wavenumber reactive set when `ã < 0`, `0 ≤ \tilde{Δ}`, and `\tilde{k}_p ≤ 0`:
for `k² > 0`, `\tilde{h}(k²) < 0 ↔ \tilde{k}_m < k²`. -/
theorem hermitianDispersion_neg_pos_iff_of_case1_kp_nonpos_km_pos {P : ChemotaxisPDE}
    {u₀ v₀ k2 : ℝ} (hquad : P.hermitianDispersionQuadCoeff u₀ < 0)
    (hdisc : 0 ≤ P.hermitianDispersionDisc u₀ v₀)
    (hkp : P.hermitianRootUpper u₀ v₀ ≤ 0) (hk2 : 0 < k2) :
    P.hermitianDispersion u₀ v₀ k2 < 0 ↔ P.hermitianRootLower u₀ v₀ < k2 := by
  rw [hermitianDispersion_neg_iff_of_case1_disc_nonneg hquad hdisc]
  exact or_iff_right (by linarith)

/-- Positive-wavenumber reactivity when `ã < 0`, `0 ≤ \tilde{Δ}`, and `\tilde{k}_m ≤ 0`:
`\tilde{h}(k²) < 0` for every `k² > 0`. -/
theorem hermitianDispersion_neg_of_case1_km_nonpos {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hquad : P.hermitianDispersionQuadCoeff u₀ < 0)
    (hdisc : 0 ≤ P.hermitianDispersionDisc u₀ v₀)
    (hkm : P.hermitianRootLower u₀ v₀ ≤ 0) (hk2 : 0 < k2) :
    P.hermitianDispersion u₀ v₀ k2 < 0 := by
  rw [hermitianDispersion_neg_iff_of_case1_disc_nonneg hquad hdisc]
  exact Or.inr (hkm.trans_lt hk2)

/-- Existence of a reactive mode in the chemotaxis-dominated regime (`ã < 0`):
if `0 ≤ D_u`, `0 ≤ D_v`, `J₀.trace ≤ 0`, and `2 √(D_u D_v) < |β ℓ(u₀)|`, then `∃ k > 0, J_k` is
reactive. -/
theorem exists_reactive_mode_of_case1 {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (htr : (P.reactJacobian u₀ v₀).trace ≤ 0) (hDu : 0 ≤ P.Du) (hDv : 0 ≤ P.Dv)
    (hcase1 : 2 * Real.sqrt (P.Du * P.Dv) < |P.beta * P.ell u₀|) :
    ∃ k : ℝ, 0 < k ∧ (P.modeJacobian u₀ v₀ (k ^ 2)).IsReactive := by
  have hsq : (2 * Real.sqrt (P.Du * P.Dv)) ^ 2 < |P.beta * P.ell u₀| ^ 2 :=
    pow_lt_pow_left₀ hcase1 (by positivity) (by norm_num)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hDu hDv), sq_abs] at hsq
  have hquad : P.hermitianDispersionQuadCoeff u₀ < 0 := by
    rw [hermitianDispersionQuadCoeff_def]; linarith
  by_cases hdisc : P.hermitianDispersionDisc u₀ v₀ < 0
  · refine ⟨1, one_pos, ?_⟩
    rw [isReactive_modeJacobian_iff_hermitianDispersion_neg htr hDu hDv (sq_nonneg 1)]
    exact hermitianDispersion_neg_of_case1_disc_neg hquad hdisc _
  · have hdisc_nn : 0 ≤ P.hermitianDispersionDisc u₀ v₀ := not_lt.mp hdisc
    set k2 : ℝ := max 1 (P.hermitianRootLower u₀ v₀ + 1)
    have hk2_pos : 0 < k2 := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hgt : P.hermitianRootLower u₀ v₀ < k2 :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    refine ⟨Real.sqrt k2, Real.sqrt_pos.mpr hk2_pos, ?_⟩
    rw [Real.sq_sqrt hk2_pos.le,
      isReactive_modeJacobian_iff_hermitianDispersion_neg htr hDu hDv hk2_pos.le,
      hermitianDispersion_neg_iff_of_case1_disc_nonneg hquad hdisc_nn]
    exact Or.inr hgt

/-- Exact reactive band when `ã > 0`, `J₀.trace ≤ 0`, and `J₀` is reactive: we have
`\tilde{Δ} > 0`, `\tilde{k}_m < 0 < \tilde{k}_p`, and
`\tilde{h}(k²) < 0 ↔ k² ∈ Ioo \tilde{k}_m \tilde{k}_p`. -/
theorem hermitianDispersion_neg_iff_of_case2 {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (htr : (P.reactJacobian u₀ v₀).trace ≤ 0)
    (hquad : 0 < P.hermitianDispersionQuadCoeff u₀)
    (hj0 : (P.reactJacobian u₀ v₀).IsReactive) :
    0 < P.hermitianDispersionDisc u₀ v₀ ∧
      P.hermitianRootLower u₀ v₀ < 0 ∧
      0 < P.hermitianRootUpper u₀ v₀ ∧
      (P.hermitianDispersion u₀ v₀ k2 < 0 ↔
        k2 ∈ Set.Ioo (P.hermitianRootLower u₀ v₀) (P.hermitianRootUpper u₀ v₀)) := by
  have hc_neg : P.hermitianDispersionConstCoeff u₀ v₀ < 0 := by
    rw [hermitianDispersionConstCoeff_def]
    exact (isReactive_reactJacobian_iff htr).mp hj0
  have hdisc : 0 < P.hermitianDispersionDisc u₀ v₀ := by
    rw [hermitianDispersionDisc_def]
    have hneg : 4 * P.hermitianDispersionQuadCoeff u₀ *
        P.hermitianDispersionConstCoeff u₀ v₀ < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hc_neg
    linarith [sq_nonneg (P.hermitianDispersionLinCoeff u₀ v₀)]
  have hs_sq : Real.sqrt (P.hermitianDispersionDisc u₀ v₀) ^ 2 = P.hermitianDispersionDisc u₀ v₀ :=
    Real.sq_sqrt hdisc.le
  have hs_gt : |P.hermitianDispersionLinCoeff u₀ v₀| <
      Real.sqrt (P.hermitianDispersionDisc u₀ v₀) := by
    have hD_gt : P.hermitianDispersionLinCoeff u₀ v₀ ^ 2 < P.hermitianDispersionDisc u₀ v₀ := by
      rw [hermitianDispersionDisc_def]
      nlinarith
    have hsq : |P.hermitianDispersionLinCoeff u₀ v₀| ^ 2 <
        Real.sqrt (P.hermitianDispersionDisc u₀ v₀) ^ 2 := by
      rw [sq_abs, hs_sq]; exact hD_gt
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
  have hk_m_neg : P.hermitianRootLower u₀ v₀ < 0 := by
    rw [hermitianRootLower_def]
    exact div_neg_of_neg_of_pos (by linarith [le_abs_self (P.hermitianDispersionLinCoeff u₀ v₀)])
      (by linarith)
  have hk_p_pos : 0 < P.hermitianRootUpper u₀ v₀ := by
    rw [hermitianRootUpper_def]
    exact div_pos (by linarith [neg_le_abs (P.hermitianDispersionLinCoeff u₀ v₀)]) (by linarith)
  refine ⟨hdisc, hk_m_neg, hk_p_pos, ?_⟩
  rw [hermitianDispersion_eq_factor hquad.ne' hdisc.le, mul_assoc]
  have hpos_mul : P.hermitianDispersionQuadCoeff u₀ *
      ((k2 - P.hermitianRootLower u₀ v₀) * (k2 - P.hermitianRootUpper u₀ v₀)) < 0 ↔
      (k2 - P.hermitianRootLower u₀ v₀) * (k2 - P.hermitianRootUpper u₀ v₀) < 0 :=
    ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hquad h⟩
  rw [hpos_mul, mul_neg_iff, Set.mem_Ioo]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by linarith, by linarith⟩
    · exact absurd (by linarith : P.hermitianRootUpper u₀ v₀ < P.hermitianRootLower u₀ v₀)
        (hk_m_neg.trans hk_p_pos).not_gt
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨by linarith, by linarith⟩

/-- Positive-wavenumber reactive band when `ã > 0`, `J₀.trace ≤ 0`, and `J₀` is reactive:
for `k² > 0`, `\tilde{h}(k²) < 0 ↔ k² ∈ Ioo 0 \tilde{k}_p`. -/
theorem hermitianDispersion_neg_pos_iff_of_case2 {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (htr : (P.reactJacobian u₀ v₀).trace ≤ 0)
    (hquad : 0 < P.hermitianDispersionQuadCoeff u₀)
    (hj0 : (P.reactJacobian u₀ v₀).IsReactive) (hk2 : 0 < k2) :
    P.hermitianDispersion u₀ v₀ k2 < 0 ↔ k2 ∈ Set.Ioo 0 (P.hermitianRootUpper u₀ v₀) := by
  obtain ⟨_, hm_neg, _, hiff⟩ := hermitianDispersion_neg_iff_of_case2 htr hquad hj0 (k2 := k2)
  rw [hiff, Set.mem_Ioo, Set.mem_Ioo]
  exact ⟨fun ⟨_, h2⟩ ↦ ⟨hk2, h2⟩, fun ⟨_, h2⟩ ↦ ⟨hm_neg.trans hk2, h2⟩⟩

/-- Degenerate quadratic boundary (`ã = 0`, `J₀` reactive): `\tilde{h}(k²)` is linear
`-B̃ k² + C̃` with `C̃ < 0`, strictly negative on `[0, ∞)` if `0 ≤ B̃` and nonpositive on
`[0, C̃ / B̃]` if `B̃ < 0`. -/
theorem hermitianDispersion_neg_of_quad_zero_case2 {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (htr : (P.reactJacobian u₀ v₀).trace ≤ 0)
    (hquad : P.hermitianDispersionQuadCoeff u₀ = 0)
    (hj0 : (P.reactJacobian u₀ v₀).IsReactive) (hk2 : 0 ≤ k2) :
    (0 ≤ P.hermitianDispersionLinCoeff u₀ v₀ → P.hermitianDispersion u₀ v₀ k2 < 0) ∧
      (P.hermitianDispersionLinCoeff u₀ v₀ < 0 →
        0 < P.hermitianRootLinear u₀ v₀ ∧
        (P.hermitianDispersion u₀ v₀ k2 ≤ 0 ↔ k2 ≤ P.hermitianRootLinear u₀ v₀)) := by
  have hc_neg : P.hermitianDispersionConstCoeff u₀ v₀ < 0 := by
    rw [hermitianDispersionConstCoeff_def]
    exact (isReactive_reactJacobian_iff htr).mp hj0
  have hlin : P.hermitianDispersion u₀ v₀ k2 =
      -P.hermitianDispersionLinCoeff u₀ v₀ * k2 + P.hermitianDispersionConstCoeff u₀ v₀ := by
    rw [hermitianDispersion_eq_quadratic, hquad]
    ring
  refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
  · rw [hlin]
    nlinarith
  · have hpos : 0 < P.hermitianRootLinear u₀ v₀ := by
      rw [hermitianRootLinear_def]
      exact div_pos_of_neg_of_neg hc_neg hB
    refine ⟨hpos, ?_⟩
    rw [hlin, hermitianRootLinear_def]
    constructor
    · intro hle
      have hmul : (-P.hermitianDispersionLinCoeff u₀ v₀) * k2 ≤
          -P.hermitianDispersionConstCoeff u₀ v₀ := by linarith
      exact (le_div_iff₀' (neg_pos.mpr hB)).mpr hmul |>.trans_eq (neg_div_neg_eq _ _)
    · intro hle
      rw [← neg_div_neg_eq] at hle
      have hmul := (le_div_iff₀' (neg_pos.mpr hB)).mp hle
      linarith

/-- Existence of a positive-wavenumber reactive mode when `J₀` is reactive:
if `0 ≤ D_u`, `0 ≤ D_v`, `J₀.trace ≤ 0`, and `J₀` is reactive, then `∃ k > 0, J_k` is reactive
(including the boundary `|β ℓ(u₀)| = 2 √(D_u D_v)`). -/
theorem exists_reactive_mode_of_case2 {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (htr : (P.reactJacobian u₀ v₀).trace ≤ 0) (hDu : 0 ≤ P.Du) (hDv : 0 ≤ P.Dv)
    (hj0 : (P.reactJacobian u₀ v₀).IsReactive) :
    ∃ k : ℝ, 0 < k ∧ (P.modeJacobian u₀ v₀ (k ^ 2)).IsReactive := by
  have hc_neg : P.hermitianDispersionConstCoeff u₀ v₀ < 0 := by
    rw [hermitianDispersionConstCoeff_def]
    exact (isReactive_reactJacobian_iff htr).mp hj0
  have hcont : Continuous fun k2 : ℝ ↦ P.hermitianDispersion u₀ v₀ k2 := by
    have heq : (fun k2 : ℝ ↦ P.hermitianDispersion u₀ v₀ k2) =
        fun k2 ↦ P.hermitianDispersionQuadCoeff u₀ * k2 ^ 2 -
          P.hermitianDispersionLinCoeff u₀ v₀ * k2 +
          P.hermitianDispersionConstCoeff u₀ v₀ :=
      funext (P.hermitianDispersion_eq_quadratic u₀ v₀)
    rw [heq]
    exact ((continuous_const.mul (continuous_pow 2)).sub
      (continuous_const.mul continuous_id)).add continuous_const
  have h0 : P.hermitianDispersion u₀ v₀ 0 < 0 := by
    simpa [hermitianDispersion_zero] using hc_neg
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), P.hermitianDispersion u₀ v₀ x < 0 :=
    hcont.continuousAt.eventually (Iio_mem_nhds h0)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  set k2 : ℝ := δ / 2
  have hk2_pos : 0 < k2 := half_pos hδ_pos
  have hk2_neg : P.hermitianDispersion u₀ v₀ k2 < 0 :=
    hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hk2_pos]; dsimp only [k2]; linarith)
  refine ⟨Real.sqrt k2, Real.sqrt_pos.mpr hk2_pos, ?_⟩
  rwa [Real.sq_sqrt hk2_pos.le,
    isReactive_modeJacobian_iff_hermitianDispersion_neg htr hDu hDv hk2_pos.le]

/-- **Non-reactive mode exclusion**: whenever `0 ≤ D_u`, `0 ≤ D_v`, `J₀.trace < 0`, `J₀` is not
reactive, and `|β ℓ(u₀)| ≤ 2 √(D_u D_v)`, we have `A + (f_v + g_u) β ℓ(u₀) / 2 ≤ 0` and
`0 ≤ \tilde{h}(k²)` for every `k² ≥ 0`. Consequently no mode `J_k` (`k² ≥ 0`) can be reactive. -/
theorem not_isReactive_modeJacobian_of_not_isReactive_reactJacobian {P : ChemotaxisPDE}
    {u₀ v₀ : ℝ} (hDu : 0 ≤ P.Du) (hDv : 0 ≤ P.Dv)
    (htr : (P.reactJacobian u₀ v₀).trace < 0)
    (hnr : ¬ (P.reactJacobian u₀ v₀).IsReactive)
    (hcase : |P.beta * P.ell u₀| ≤ 2 * Real.sqrt (P.Du * P.Dv)) :
    P.hermitianDispersionLinCoeff u₀ v₀ ≤ 0 ∧
      (∀ k2 : ℝ, 0 ≤ k2 → 0 ≤ P.hermitianDispersion u₀ v₀ k2) ∧
      (∀ k2 : ℝ, 0 ≤ k2 → ¬ (P.modeJacobian u₀ v₀ k2).IsReactive) := by
  have hc_nn : 0 ≤ P.hermitianDispersionConstCoeff u₀ v₀ := by
    rw [hermitianDispersionConstCoeff_def, ← not_lt]
    intro hlt
    exact hnr ((isReactive_reactJacobian_iff htr.le).mpr hlt)
  obtain ⟨hfu, hgv⟩ := reactJacobian_diag_nonpos_of_not_isReactive htr hnr
  have hquad_nn : 0 ≤ P.hermitianDispersionQuadCoeff u₀ := by
    rw [hermitianDispersionQuadCoeff_def]
    have hsq : (P.beta * P.ell u₀) ^ 2 ≤ (2 * Real.sqrt (P.Du * P.Dv)) ^ 2 := by
      rw [← sq_abs (P.beta * P.ell u₀)]
      exact pow_le_pow_left₀ (abs_nonneg _) hcase 2
    have hrhs : (2 * Real.sqrt (P.Du * P.Dv)) ^ 2 = 4 * (P.Du * P.Dv) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hDu hDv)]
      ring
    rw [hrhs] at hsq
    linarith
  have hfg_bound : |P.reactJacobian u₀ v₀ 0 1 + P.reactJacobian u₀ v₀ 1 0| ≤
      2 * Real.sqrt (P.reactJacobian u₀ v₀ 0 0 * P.reactJacobian u₀ v₀ 1 1) := by
    rw [hermitianDispersionConstCoeff_def] at hc_nn
    have hprod : 0 ≤ P.reactJacobian u₀ v₀ 0 0 * P.reactJacobian u₀ v₀ 1 1 := by
      nlinarith [sq_nonneg (P.reactJacobian u₀ v₀ 0 1 + P.reactJacobian u₀ v₀ 1 0)]
    have hsq : (P.reactJacobian u₀ v₀ 0 1 + P.reactJacobian u₀ v₀ 1 0) ^ 2 ≤
        (2 * Real.sqrt (P.reactJacobian u₀ v₀ 0 0 * P.reactJacobian u₀ v₀ 1 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hprod]
      linarith
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])
  have hamgm : 2 * Real.sqrt (P.Du * P.Dv *
      (P.reactJacobian u₀ v₀ 0 0 * P.reactJacobian u₀ v₀ 1 1)) ≤ -P.dispersionA u₀ v₀ := by
    set x := P.Du * (-P.reactJacobian u₀ v₀ 1 1)
    set y := P.Dv * (-P.reactJacobian u₀ v₀ 0 0)
    have hx : 0 ≤ x := mul_nonneg hDu (neg_nonneg.mpr hgv)
    have hy : 0 ≤ y := mul_nonneg hDv (neg_nonneg.mpr hfu)
    have hxy : x * y = P.Du * P.Dv *
        (P.reactJacobian u₀ v₀ 0 0 * P.reactJacobian u₀ v₀ 1 1) := by
      dsimp only [x, y]; ring
    have hsum : x + y = -P.dispersionA u₀ v₀ := by
      dsimp only [x, y]; rw [dispersionA_def]; ring
    have h2 : (2 * Real.sqrt (x * y)) ^ 2 ≤ (x + y) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hx hy)]
      nlinarith [sq_nonneg (x - y)]
    rw [← hxy, ← hsum]
    exact (sq_le_sq₀ (by positivity) (add_nonneg hx hy)).mp h2
  have hB_le : P.hermitianDispersionLinCoeff u₀ v₀ ≤ 0 := by
    rw [hermitianDispersionLinCoeff_def]
    have hcross : |P.reactJacobian u₀ v₀ 0 1 + P.reactJacobian u₀ v₀ 1 0| *
        |P.beta * P.ell u₀| / 2 ≤ -P.dispersionA u₀ v₀ := by
      have hmul := mul_le_mul hfg_bound hcase (abs_nonneg _) (by positivity)
      calc |P.reactJacobian u₀ v₀ 0 1 + P.reactJacobian u₀ v₀ 1 0| * |P.beta * P.ell u₀| / 2
        _ ≤ (2 * Real.sqrt (P.reactJacobian u₀ v₀ 0 0 * P.reactJacobian u₀ v₀ 1 1)) *
            (2 * Real.sqrt (P.Du * P.Dv)) / 2 := by linarith
        _ = 2 * (Real.sqrt (P.Du * P.Dv) *
              Real.sqrt (P.reactJacobian u₀ v₀ 0 0 * P.reactJacobian u₀ v₀ 1 1)) := by ring
        _ = 2 * Real.sqrt (P.Du * P.Dv *
              (P.reactJacobian u₀ v₀ 0 0 * P.reactJacobian u₀ v₀ 1 1)) := by
            rw [← Real.sqrt_mul (mul_nonneg hDu hDv)]
        _ ≤ -P.dispersionA u₀ v₀ := hamgm
    have hle_abs : (P.reactJacobian u₀ v₀ 0 1 + P.reactJacobian u₀ v₀ 1 0) *
        (P.beta * P.ell u₀) / 2 ≤
        |P.reactJacobian u₀ v₀ 0 1 + P.reactJacobian u₀ v₀ 1 0| * |P.beta * P.ell u₀| / 2 := by
      rw [← abs_mul]
      linarith [le_abs_self ((P.reactJacobian u₀ v₀ 0 1 + P.reactJacobian u₀ v₀ 1 0) *
        (P.beta * P.ell u₀))]
    linarith
  refine ⟨hB_le, fun k2 hk2 ↦ ?_, fun k2 hk2 ↦ ?_⟩
  · rw [hermitianDispersion_eq_quadratic]
    nlinarith [mul_nonneg hquad_nn (sq_nonneg k2), mul_nonpos_of_nonpos_of_nonneg hB_le hk2]
  · rw [isReactive_modeJacobian_iff_hermitianDispersion_neg htr.le hDu hDv hk2, not_lt,
      hermitianDispersion_eq_quadratic]
    nlinarith [mul_nonneg hquad_nn (sq_nonneg k2), mul_nonpos_of_nonpos_of_nonneg hB_le hk2]

/-- **Sharp spatial reactivity equivalence**:
under `0 ≤ D_u`, `0 ≤ D_v`, and `J₀.trace < 0`, a positive wavenumber `k > 0` makes `J_k` reactive
iff either `2 √(D_u D_v) < |β ℓ(u₀)|` or `J₀` is reactive. -/
theorem exists_reactive_mode_iff {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (hDu : 0 ≤ P.Du) (hDv : 0 ≤ P.Dv) (htr : (P.reactJacobian u₀ v₀).trace < 0) :
    (∃ k : ℝ, 0 < k ∧ (P.modeJacobian u₀ v₀ (k ^ 2)).IsReactive) ↔
      2 * Real.sqrt (P.Du * P.Dv) < |P.beta * P.ell u₀| ∨
        (P.reactJacobian u₀ v₀).IsReactive := by
  constructor
  · rintro ⟨k, _, hk⟩
    by_contra! hnot
    exact (not_isReactive_modeJacobian_of_not_isReactive_reactJacobian hDu hDv htr hnot.2
      hnot.1).2.2 (k ^ 2) (sq_nonneg k) hk
  · rintro (hcase1 | hcase2)
    · exact exists_reactive_mode_of_case1 htr.le hDu hDv hcase1
    · exact exists_reactive_mode_of_case2 htr.le hDu hDv hcase2

end HermitianDispersion

/-! ### 3. Optimal Return-Time Wavenumber Minimization (`\label{tab:k2_cases_clean}`) -/

section OptimalWavenumber

/-- Optimal squared wavenumber minimizing `h(k²)` over the reactive set across all realized
reactive regimes (`ã < 0`, or `0 ≤ ã` with `J₀` reactive, including the degenerate boundary
`ã = 0`). -/
def optimalReturnTimeWavenumber (P : ChemotaxisPDE) (u₀ v₀ : ℝ) : ℝ :=
  let a := P.hermitianDispersionQuadCoeff u₀
  let kmin := P.dispersionVertex u₀ v₀
  let kp := P.hermitianRootUpper u₀ v₀
  let km := P.hermitianRootLower u₀ v₀
  if a < 0 then
    if P.hermitianDispersionDisc u₀ v₀ < 0 then max 0 kmin
    else if 0 < kp ∧ 0 < km then
      if kp ≤ kmin ∧ kmin ≤ km then
        if |kmin - kp| < |kmin - km| then kp else km
      else max 0 kmin
    else if kp ≤ 0 ∧ 0 < km then max kmin km
    else max 0 kmin
  else if a = 0 then
    if 0 ≤ P.hermitianDispersionLinCoeff u₀ v₀ then max 0 kmin
    else max 0 (min kmin (P.hermitianRootLinear u₀ v₀))
  else
    max 0 (min kmin kp)

theorem optimalReturnTimeWavenumber_def (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.optimalReturnTimeWavenumber u₀ v₀ =
      let a := P.hermitianDispersionQuadCoeff u₀
      let kmin := P.dispersionVertex u₀ v₀
      let kp := P.hermitianRootUpper u₀ v₀
      let km := P.hermitianRootLower u₀ v₀
      if a < 0 then
        if P.hermitianDispersionDisc u₀ v₀ < 0 then max 0 kmin
        else if 0 < kp ∧ 0 < km then
          if kp ≤ kmin ∧ kmin ≤ km then
            if |kmin - kp| < |kmin - km| then kp else km
          else max 0 kmin
        else if kp ≤ 0 ∧ 0 < km then max kmin km
        else max 0 kmin
      else if a = 0 then
        if 0 ≤ P.hermitianDispersionLinCoeff u₀ v₀ then max 0 kmin
        else max 0 (min kmin (P.hermitianRootLinear u₀ v₀))
      else
        max 0 (min kmin kp) := by rfl

private lemma hermitianDispersion_nonpos_of_case1_root {P : ChemotaxisPDE} {u₀ v₀ x : ℝ}
    (hquad : P.hermitianDispersionQuadCoeff u₀ < 0)
    (hdisc : 0 ≤ P.hermitianDispersionDisc u₀ v₀)
    (hx : x ≤ P.hermitianRootUpper u₀ v₀ ∨ P.hermitianRootLower u₀ v₀ ≤ x) :
    P.hermitianDispersion u₀ v₀ x ≤ 0 := by
  rw [hermitianDispersion_eq_factor hquad.ne hdisc, mul_assoc]
  refine mul_nonpos_of_nonpos_of_nonneg hquad.le ?_
  have hord : P.hermitianRootUpper u₀ v₀ ≤ P.hermitianRootLower u₀ v₀ :=
    hermitianRootUpper_le_lower_of_quad_neg hquad
  rcases hx with hle | hge
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · exact mul_nonneg (by linarith) (by linarith)

/-- Feasibility and global optimality of `optimalReturnTimeWavenumber`
across all realized reactive regimes (`ã < 0`, or `0 ≤ ã ∧ J₀.IsReactive`):
`0 ≤ k_*²`, `\tilde{h}(k_*²) ≤ 0`, and `h(k_*²) ≤ h(k²)` for every
nonnegative `k² ≥ 0` satisfying `\tilde{h}(k²) < 0`. -/
theorem optimalReturnTimeWavenumber_min_dispersionPoly {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (hdiff : P.HasPosDiff) (htr : (P.reactJacobian u₀ v₀).trace ≤ 0)
    (hcase : P.hermitianDispersionQuadCoeff u₀ < 0 ∨
      (0 ≤ P.hermitianDispersionQuadCoeff u₀ ∧ (P.reactJacobian u₀ v₀).IsReactive)) :
    0 ≤ P.optimalReturnTimeWavenumber u₀ v₀ ∧
      P.hermitianDispersion u₀ v₀ (P.optimalReturnTimeWavenumber u₀ v₀) ≤ 0 ∧
      (∀ k2 : ℝ, 0 ≤ k2 → P.hermitianDispersion u₀ v₀ k2 < 0 →
        P.dispersionPoly u₀ v₀ (P.optimalReturnTimeWavenumber u₀ v₀) ≤
          P.dispersionPoly u₀ v₀ k2) := by
  obtain ⟨hDu, hDv⟩ := (hasPosDiff_iff).mp hdiff
  rw [optimalReturnTimeWavenumber_def]
  dsimp only
  set a := P.hermitianDispersionQuadCoeff u₀
  set kmin := P.dispersionVertex u₀ v₀
  set kp := P.hermitianRootUpper u₀ v₀
  set km := P.hermitianRootLower u₀ v₀
  rcases hcase with ha_neg | ⟨ha_nn, hj0⟩
  · rw [ite_eq_left ha_neg]
    by_cases hdisc : P.hermitianDispersionDisc u₀ v₀ < 0
    · rw [ite_eq_left hdisc]
      exact ⟨le_max_left _ _,
        (hermitianDispersion_neg_of_case1_disc_neg ha_neg hdisc _).le,
        fun k2 hk2 _ ↦ dispersionPoly_max_zero_vertex_le hdiff hk2⟩
    · rw [ite_eq_right hdisc]
      have hdisc_nn : 0 ≤ P.hermitianDispersionDisc u₀ v₀ := not_lt.mp hdisc
      have hord : kp ≤ km := hermitianRootUpper_le_lower_of_quad_neg ha_neg
      by_cases h1 : 0 < kp ∧ 0 < km
      · rw [ite_eq_left h1]
        by_cases hmid : kp ≤ kmin ∧ kmin ≤ km
        · rw [ite_eq_left hmid]
          have hcmp : ∀ x y : ℝ, P.dispersionPoly u₀ v₀ x ≤ P.dispersionPoly u₀ v₀ y ↔
              |kmin - x| ≤ |kmin - y| := fun x y ↦ by
            rw [dispersionPoly_eq_vertex_add hdiff x, dispersionPoly_eq_vertex_add hdiff y]
            have hsq : (x - kmin) ^ 2 ≤ (y - kmin) ^ 2 ↔ |kmin - x| ≤ |kmin - y| := by
              rw [show (x - kmin) ^ 2 = (kmin - x) ^ 2 by ring,
                show (y - kmin) ^ 2 = (kmin - y) ^ 2 by ring,
                ← sq_abs (kmin - x), ← sq_abs (kmin - y)]
              exact sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)
            constructor
            · intro h; exact hsq.mp (by nlinarith [mul_pos hDu hDv])
            · intro h; have := hsq.mpr h; nlinarith [mul_pos hDu hDv]
          have hchoose : P.dispersionPoly u₀ v₀
              (if |kmin - kp| < |kmin - km| then kp else km) ≤
              min (P.dispersionPoly u₀ v₀ kp) (P.dispersionPoly u₀ v₀ km) := by
            split_ifs with hc
            · exact le_min le_rfl ((hcmp kp km).mpr hc.le)
            · exact le_min ((hcmp km kp).mpr (not_lt.mp hc)) le_rfl
          refine ⟨?_, ?_, fun k2 _ hk2 ↦ ?_⟩
          · split_ifs <;> linarith [h1.1, h1.2]
          · split_ifs
            · exact hermitianDispersion_nonpos_of_case1_root ha_neg hdisc_nn (Or.inl le_rfl)
            · exact hermitianDispersion_nonpos_of_case1_root ha_neg hdisc_nn (Or.inr le_rfl)
          · rcases (hermitianDispersion_neg_iff_of_case1_disc_nonneg ha_neg hdisc_nn).mp hk2 with
              hlt | hgt
            · exact hchoose.trans ((min_le_left _ _).trans
                ((dispersionPoly_strictAntiOn_Iic hdiff).antitoneOn
                  (hlt.le.trans hmid.1) hmid.1 hlt.le))
            · exact hchoose.trans ((min_le_right _ _).trans
                ((dispersionPoly_strictMonoOn_Ici hdiff).monotoneOn
                  hmid.2 (hmid.2.trans hgt.le) hgt.le))
        · rw [ite_eq_right hmid]
          have hmem : max 0 kmin ≤ kp ∨ km ≤ max 0 kmin := by
            by_cases hk0 : kmin ≤ 0
            · left; rw [max_eq_left hk0]; exact h1.1.le
            · rw [max_eq_right (not_le.mp hk0).le]
              rw [not_and_or, not_le, not_le] at hmid
              exact hmid.imp (fun hlt ↦ hlt.le) (fun hgt ↦ hgt.le)
          exact ⟨le_max_left _ _,
            hermitianDispersion_nonpos_of_case1_root ha_neg hdisc_nn hmem,
            fun k2 hk2 _ ↦ dispersionPoly_max_zero_vertex_le hdiff hk2⟩
      · rw [ite_eq_right h1]
        by_cases h2 : kp ≤ 0 ∧ 0 < km
        · rw [ite_eq_left h2]
          refine ⟨le_trans h2.2.le (le_max_right _ _),
            hermitianDispersion_nonpos_of_case1_root ha_neg hdisc_nn (Or.inr (le_max_right _ _)),
            fun k2 hk2_nn hk2 ↦ ?_⟩
          have hk2_ge : km ≤ k2 := by
            rcases (hermitianDispersion_neg_iff_of_case1_disc_nonneg ha_neg hdisc_nn).mp hk2 with
              hlt | hgt
            · change k2 < kp at hlt; linarith [h2.1]
            · exact hgt.le
          rcases le_total kmin km with hle | hge
          · rw [max_eq_right hle]
            exact (dispersionPoly_strictMonoOn_Ici hdiff).monotoneOn hle (hle.trans hk2_ge) hk2_ge
          · rw [max_eq_left hge]
            exact dispersionPoly_vertex_le hdiff k2
        · rw [ite_eq_right h2]
          have hkm_nonpos : km ≤ 0 := by
            by_contra! hkm_pos
            by_cases hkp_pos : 0 < kp
            · exact h1 ⟨hkp_pos, hkm_pos⟩
            · exact h2 ⟨not_lt.mp hkp_pos, hkm_pos⟩
          have hmax_ge : km ≤ max 0 kmin := hkm_nonpos.trans (le_max_left _ _)
          exact ⟨le_max_left _ _,
            hermitianDispersion_nonpos_of_case1_root ha_neg hdisc_nn (Or.inr hmax_ge),
            fun k2 hk2 _ ↦ dispersionPoly_max_zero_vertex_le hdiff hk2⟩
  · rw [ite_eq_right ha_nn.not_gt]
    rcases eq_or_lt_of_le ha_nn with ha_zero | ha_pos
    · rw [ite_eq_left ha_zero.symm]
      by_cases hB : 0 ≤ P.hermitianDispersionLinCoeff u₀ v₀
      · rw [ite_eq_left hB]
        exact ⟨le_max_left _ _,
          ((hermitianDispersion_neg_of_quad_zero_case2 htr ha_zero.symm hj0
            (le_max_left _ _)).1 hB).le,
          fun k2 hk2 _ ↦ dispersionPoly_max_zero_vertex_le hdiff hk2⟩
      · rw [ite_eq_right hB]
        have hB_lt : P.hermitianDispersionLinCoeff u₀ v₀ < 0 := lt_of_not_ge hB
        set kl := P.hermitianRootLinear u₀ v₀
        have hkl_pos := (hermitianDispersion_neg_of_quad_zero_case2 htr ha_zero.symm hj0
          le_rfl).2 hB_lt |>.1
        have hmem : P.hermitianDispersion u₀ v₀ (max 0 (min kmin kl)) ≤ 0 := by
          rw [(hermitianDispersion_neg_of_quad_zero_case2 htr ha_zero.symm hj0
            (le_max_left _ _)).2 hB_lt |>.2]
          exact max_le hkl_pos.le (min_le_right _ _)
        refine ⟨le_max_left _ _, hmem, fun k2 hk2 hk2_disp ↦ ?_⟩
        have hk2_kl : k2 ≤ kl :=
          ((hermitianDispersion_neg_of_quad_zero_case2 htr ha_zero.symm hj0 hk2).2 hB_lt).2.mp
            hk2_disp.le
        rcases le_total kmin kl with hle | hgt
        · rw [min_eq_left hle]
          exact dispersionPoly_max_zero_vertex_le hdiff hk2
        · rw [min_eq_right hgt, max_eq_right hkl_pos.le]
          exact (dispersionPoly_strictAntiOn_Iic hdiff).antitoneOn (hk2_kl.trans hgt) hgt hk2_kl
    · rw [ite_eq_right ha_pos.ne']
      obtain ⟨hdisc, hk_m_neg, hk_p_pos, _⟩ :=
        hermitianDispersion_neg_iff_of_case2 htr ha_pos hj0 (k2 := 0)
      have hk_le_kp : ∀ k2 : ℝ, P.hermitianDispersion u₀ v₀ k2 ≤ 0 → k2 ≤ kp := fun k2 hk2 ↦ by
        rw [hermitianDispersion_eq_factor ha_pos.ne' hdisc.le, mul_assoc] at hk2
        have hprod : (k2 - km) * (k2 - kp) ≤ 0 := by nlinarith [ha_pos]
        rcases mul_nonpos_iff.mp hprod with ⟨_, h2⟩ | ⟨_, _⟩
        · exact sub_nonpos.mp h2
        · linarith [hk_m_neg, hk_p_pos]
      have hk_mem : P.hermitianDispersion u₀ v₀ (max 0 (min kmin kp)) ≤ 0 := by
        rw [hermitianDispersion_eq_factor ha_pos.ne' hdisc.le, mul_assoc]
        refine mul_nonpos_of_nonneg_of_nonpos ha_pos.le ?_
        have hlo : km ≤ max 0 (min kmin kp) := hk_m_neg.le.trans (le_max_left _ _)
        have hhi : max 0 (min kmin kp) ≤ kp := max_le hk_p_pos.le (min_le_right _ _)
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) (sub_nonpos.mpr hhi)
      refine ⟨le_max_left _ _, hk_mem, fun k2 hk2 hk2_disp ↦ ?_⟩
      have hk2_kp : k2 ≤ kp := hk_le_kp k2 hk2_disp.le
      rcases le_total kmin kp with hle | hgt
      · rw [min_eq_left hle]
        exact dispersionPoly_max_zero_vertex_le hdiff hk2
      · rw [min_eq_right hgt, max_eq_right hk_p_pos.le]
        exact (dispersionPoly_strictAntiOn_Iic hdiff).antitoneOn (hk2_kp.trans hgt) hgt hk2_kp

/-- Reactivity-indexed variant of `optimalReturnTimeWavenumber_min_dispersionPoly`:
for every `k² ≥ 0` with `J_k` reactive, `h(k_*²) ≤ h(k²)`. -/
theorem optimalReturnTimeWavenumber_min_of_isReactive {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (hdiff : P.HasPosDiff) (htr : (P.reactJacobian u₀ v₀).trace ≤ 0)
    (hcase : P.hermitianDispersionQuadCoeff u₀ < 0 ∨
      (0 ≤ P.hermitianDispersionQuadCoeff u₀ ∧ (P.reactJacobian u₀ v₀).IsReactive))
    {k2 : ℝ} (hk : 0 ≤ k2) (hre : (P.modeJacobian u₀ v₀ k2).IsReactive) :
    P.dispersionPoly u₀ v₀ (P.optimalReturnTimeWavenumber u₀ v₀) ≤
      P.dispersionPoly u₀ v₀ k2 := by
  obtain ⟨hDu, hDv⟩ := (hasPosDiff_iff).mp hdiff
  have hdisp := (isReactive_modeJacobian_iff_hermitianDispersion_neg htr hDu.le hDv.le hk).mp hre
  exact (optimalReturnTimeWavenumber_min_dispersionPoly hdiff htr hcase).2.2 k2 hk hdisp

end OptimalWavenumber

end ChemotaxisPDE

end Papers.arxiv_2501_08757

end
