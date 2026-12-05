module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Movable
   Signals with Dual-Polarized Fixed Intelligent Surfaces: Beyond Diagonal Reflection Matrices",
   arXiv:2512.03872 (v2), https://arxiv.org/abs/2512.03872. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2512_03872.OppositePolarization
public import Papers.arxiv_2512_03872.SamePolarization

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Asymptotic Performance Gains over Diagonal RIS

This module formalizes Section V ("Gain over Diagonal RIS") of Nerini and Clerckx
(`arXiv:2512.03872v2`), deriving the exact asymptotic power gains
$G^{\mathrm{X}} = \lim_{N \to +\infty} \bar{P}_R^{\mathrm{X}} / \bar{P}_R^{\mathrm{DRIS}}$
for $\mathrm{X} \in \{\mathrm{BDRIS}, \mathrm{DFIS}, \mathrm{BDFIS}\}$ in both same-polarization
and opposite-polarization dual-polarized systems, together with their monotonicity, boundary
values at $\chi = 1$, and divergence as $\chi \to 0^+$.

## Main declarations

- `samePolBdrisGain`, `samePolDfisGain`, `samePolBdfisGain`: closed-form asymptotic gains `1`, `4`,
  and `4` when transmitter and receiver have the same polarization.
- `tendsto_samePol_bdris_gain`, `tendsto_samePol_dfis_gain`, `tendsto_samePol_bdfis_gain`:
  asymptotic convergence as `M → ∞` (`N = 2 * M → ∞`) under same polarization.
- `oppoPolBdrisGain`, `oppoPolDfisGain`, `oppoPolBdfisGain`: closed-form asymptotic gains
  `(1 + χ)^2 / (4 * χ)`, `4`, and `(1 + χ + 2 * √χ)^2 / (4 * χ)` under opposite polarization.
- `tendsto_oppoPol_bdris_gain`, `tendsto_oppoPol_dfis_gain`, `tendsto_oppoPol_bdfis_gain`:
  asymptotic convergence as `M → ∞` (`N = 2 * M → ∞`) under opposite polarization.
- `oppoPolBdrisGain_strictAntiOn`, `oppoPolBdrisGain_one`,
  `tendsto_oppoPolBdrisGain_nhdsWithin_zero`: monotonicity, unit limit at `χ = 1`, and divergence
  as `χ → 0⁺` for BD-RIS under opposite polarization.
- `oppoPolBdfisGain_strictAntiOn`, `oppoPolBdfisGain_one`,
  `tendsto_oppoPolBdfisGain_nhdsWithin_zero`: monotonicity, fourfold limit at `χ = 1`, and
  divergence as `χ → 0⁺` for BD-FIS under opposite polarization.
- `oppoPolBdrisGain_lt_oppoPolBdfisGain`, `oppoPolDfisGain_lt_oppoPolBdfisGain`,
  `four_le_oppoPolBdfisGain`: comparative gain bounds confirming at least a fourfold gain for
  movable signals with FIS and strict superiority of BD-FIS under opposite polarization.

## Source correspondence

- `main.tex` (`arXiv:2512.03872v2`), Section V ("Gain over Diagonal
  RIS", lines 425–440) and Section I (lines 80–82).
-/

public section

namespace Papers.arxiv_2512_03872

open Filter Topology

/-! ### Auxiliary large-`N` convergence lemmas -/

private lemma tendsto_inv_natCast_atTop_nhds_zero :
    Tendsto (fun M : ℕ ↦ ((M : ℝ))⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_sqrt_pi_div_sqrt_natCast :
    Tendsto (fun M : ℕ ↦ Real.sqrt Real.pi / Real.sqrt (M : ℝ)) atTop (nhds 0) := by
  have hsqrt : Tendsto (fun M : ℕ ↦ Real.sqrt (M : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun M : ℕ ↦ (Real.sqrt (M : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  simpa [div_eq_mul_inv] using hinv.const_mul (Real.sqrt Real.pi)

private lemma tendsto_subleading_denom :
    Tendsto (fun M : ℕ ↦ (1 : ℝ) + Real.sqrt Real.pi / Real.sqrt (M : ℝ) + ((M : ℝ))⁻¹)
      atTop (nhds 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_sqrt_pi_div_sqrt_natCast
  simpa using h.add tendsto_inv_natCast_atTop_nhds_zero

private lemma subleading_denom_pos {M : ℕ} (hM : 1 ≤ M) :
    0 < (1 : ℝ) + Real.sqrt Real.pi / Real.sqrt (M : ℝ) + ((M : ℝ))⁻¹ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

private lemma simplified_ris_factor_eq {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ) ^ 2 + Real.sqrt (Real.pi * (M : ℝ)) * (M : ℝ) + (M : ℝ) =
      (M : ℝ) ^ 2 * ((1 : ℝ) + Real.sqrt Real.pi / Real.sqrt (M : ℝ) + ((M : ℝ))⁻¹) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hs_ne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
  have hsqrt : Real.sqrt (Real.pi * (M : ℝ)) = Real.sqrt Real.pi * Real.sqrt (M : ℝ) :=
    Real.sqrt_mul Real.pi_nonneg (M : ℝ)
  have hsq : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt hM_pos.le
  have h1 : Real.sqrt (M : ℝ) = (M : ℝ) * (Real.sqrt (M : ℝ))⁻¹ := by
    calc
      Real.sqrt (M : ℝ) = (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) * (Real.sqrt (M : ℝ))⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hs_ne, mul_one]
      _ = (M : ℝ) * (Real.sqrt (M : ℝ))⁻¹ := by rw [← sq, hsq]
  have h2 : (M : ℝ) = (M : ℝ) ^ 2 * ((M : ℝ))⁻¹ := by
    rw [sq, mul_assoc, mul_inv_cancel₀ hM_ne, mul_one]
  rw [hsqrt]
  calc
    (M : ℝ) ^ 2 + Real.sqrt Real.pi * Real.sqrt (M : ℝ) * (M : ℝ) + (M : ℝ)
      = (M : ℝ) ^ 2 + Real.sqrt Real.pi * ((M : ℝ) * (Real.sqrt (M : ℝ))⁻¹) * (M : ℝ) +
          (M : ℝ) ^ 2 * ((M : ℝ))⁻¹ := by rw [← h1, ← h2]
    _ = (M : ℝ) ^ 2 * ((1 : ℝ) + Real.sqrt Real.pi / Real.sqrt (M : ℝ) + ((M : ℝ))⁻¹) := by
        rw [div_eq_mul_inv]
        ring

/-! ### Same polarization asymptotic gains -/

/-- Asymptotic gain `G^{BDRIS} = 1` of BD-RIS over D-RIS when Tx and Rx have the same
polarization. -/
@[expose] def samePolBdrisGain : ℝ := 1

theorem samePolBdrisGain_def : samePolBdrisGain = 1 := rfl

/-- Asymptotic gain `G^{DFIS} = 4` of movable signals with D-FIS over D-RIS when Tx and Rx have
the same polarization. -/
@[expose] def samePolDfisGain : ℝ := 4

theorem samePolDfisGain_def : samePolDfisGain = 4 := rfl

/-- Asymptotic gain `G^{BDFIS} = 4` of movable signals with BD-FIS over D-RIS when Tx and Rx have
the same polarization. -/
@[expose] def samePolBdfisGain : ℝ := 4

theorem samePolBdfisGain_def : samePolBdfisGain = 4 := rfl

private lemma samePolDrisAvgPower_pos {M : ℕ} (hM : 1 ≤ M) {χ : ℝ} (hχ : 0 ≤ χ) :
    0 < samePolDrisAvgPower M χ := by
  rw [samePolDrisAvgPower_eq_simplified]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- Under same Tx/Rx polarization (`0 ≤ χ`),
`lim_{M → ∞} \bar{P}_R^{BDRIS} / \bar{P}_R^{DRIS} = 1`. -/
theorem tendsto_samePol_bdris_gain {χ : ℝ} (hχ : 0 ≤ χ) :
    Tendsto (fun M : ℕ ↦ samePolBdrisAvgPower M χ / samePolDrisAvgPower M χ)
      atTop (nhds samePolBdrisGain) := by
  rw [samePolBdrisGain_def]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  rw [samePolBdrisAvgPower_eq_samePolDrisAvgPower,
    div_self (samePolDrisAvgPower_pos hM hχ).ne']

/-- Under same Tx/Rx polarization (`0 ≤ χ`), `lim_{M → ∞} P_R^{DFIS} / \bar{P}_R^{DRIS} = 4`. -/
theorem tendsto_samePol_dfis_gain {χ : ℝ} (hχ : 0 ≤ χ) :
    Tendsto (fun M : ℕ ↦ samePolDfisPower M χ / samePolDrisAvgPower M χ)
      atTop (nhds samePolDfisGain) := by
  rw [samePolDfisGain_def]
  have hlim : Tendsto
      (fun M : ℕ ↦
        (4 : ℝ) / ((1 : ℝ) + Real.sqrt Real.pi / Real.sqrt (M : ℝ) + ((M : ℝ))⁻¹))
      atTop (nhds 4) := by
    convert (tendsto_const_nhds (x := (4 : ℝ))).div tendsto_subleading_denom one_ne_zero using 1
    norm_num
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hχ1 : (1 + χ) ^ 2 ≠ 0 := by positivity
  rw [samePolDfisPower_def, samePolDrisAvgPower_eq_simplified, simplified_ris_factor_eq hM]
  have hnum : (1 + χ) ^ 2 * (2 * (M : ℝ)) ^ 2 = (1 + χ) ^ 2 * (M : ℝ) ^ 2 * 4 := by ring
  rw [hnum, ← mul_assoc]
  exact (mul_div_mul_left 4
    ((1 : ℝ) + Real.sqrt Real.pi / Real.sqrt (M : ℝ) + ((M : ℝ))⁻¹)
    (mul_ne_zero hχ1 (pow_ne_zero 2 hM_pos.ne'))).symm

/-- Under same Tx/Rx polarization (`0 ≤ χ`), `lim_{M → ∞} P_R^{BDFIS} / \bar{P}_R^{DRIS} = 4`. -/
theorem tendsto_samePol_bdfis_gain {χ : ℝ} (hχ : 0 ≤ χ) :
    Tendsto (fun M : ℕ ↦ samePolDfisPower M χ / samePolDrisAvgPower M χ)
      atTop (nhds samePolBdfisGain) := by
  rw [samePolBdfisGain_def, ← samePolDfisGain_def]
  exact tendsto_samePol_dfis_gain hχ

/-! ### Opposite polarization asymptotic gains -/

/-- Closed-form asymptotic gain `G^{BDRIS}(χ) = (1 + χ)^2 / (4 χ)` of BD-RIS over D-RIS when
Tx and Rx have opposite polarization. -/
@[expose] noncomputable def oppoPolBdrisGain (χ : ℝ) : ℝ :=
  (1 + χ) ^ 2 / (4 * χ)

theorem oppoPolBdrisGain_def (χ : ℝ) :
    oppoPolBdrisGain χ = (1 + χ) ^ 2 / (4 * χ) := rfl

/-- Closed-form asymptotic gain `G^{DFIS} = 4` of movable signals with D-FIS over D-RIS when Tx
and Rx have opposite polarization. -/
@[expose] def oppoPolDfisGain : ℝ := 4

theorem oppoPolDfisGain_def : oppoPolDfisGain = 4 := rfl

/-- Closed-form asymptotic gain `G^{BDFIS}(χ) = (1 + χ + 2 √χ)^2 / (4 χ)` of movable signals
with BD-FIS over D-RIS when Tx and Rx have opposite polarization. -/
@[expose] noncomputable def oppoPolBdfisGain (χ : ℝ) : ℝ :=
  (1 + χ + 2 * Real.sqrt χ) ^ 2 / (4 * χ)

theorem oppoPolBdfisGain_def (χ : ℝ) :
    oppoPolBdfisGain χ = (1 + χ + 2 * Real.sqrt χ) ^ 2 / (4 * χ) := rfl

/-- Under opposite Tx/Rx polarizations (`0 < χ`),
`lim_{M → ∞} \bar{P}_R^{BDRIS} / \bar{P}_R^{DRIS} = (1 + χ)^2 / (4 χ)`. -/
theorem tendsto_oppoPol_bdris_gain {χ : ℝ} (hχ : 0 < χ) :
    Tendsto (fun M : ℕ ↦ oppoPolBdrisAvgPower M χ / oppoPolDrisAvgPower M χ)
      atTop (nhds (oppoPolBdrisGain χ)) := by
  rw [oppoPolBdrisGain_def]
  have hnum_lim : Tendsto
      (fun M : ℕ ↦
        (1 + χ) ^ 2 +
          2 * (1 + χ) * Real.sqrt (Real.pi * χ) / Real.sqrt (M : ℝ) +
          4 * χ * ((M : ℝ))⁻¹)
      atTop (nhds ((1 + χ) ^ 2)) := by
    have hsqrt : Tendsto (fun M : ℕ ↦ 2 * (1 + χ) * Real.sqrt (Real.pi * χ) / Real.sqrt (M : ℝ))
        atTop (nhds 0) := by
      have hinv : Tendsto (fun M : ℕ ↦ (Real.sqrt (M : ℝ))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using hinv.const_mul (2 * (1 + χ) * Real.sqrt (Real.pi * χ))
    have hinv : Tendsto (fun M : ℕ ↦ 4 * χ * ((M : ℝ))⁻¹) atTop (nhds 0) := by
      simpa using tendsto_inv_natCast_atTop_nhds_zero.const_mul (4 * χ)
    have h1 := (tendsto_const_nhds (x := (1 + χ) ^ 2)).add hsqrt
    simpa using h1.add hinv
  have hden_lim : Tendsto
      (fun M : ℕ ↦
        4 * χ * ((1 : ℝ) + Real.sqrt Real.pi / Real.sqrt (M : ℝ) + ((M : ℝ))⁻¹))
      atTop (nhds (4 * χ)) := by
    simpa using tendsto_subleading_denom.const_mul (4 * χ)
  have hlim : Tendsto
      (fun M : ℕ ↦
        ((1 + χ) ^ 2 +
            2 * (1 + χ) * Real.sqrt (Real.pi * χ) / Real.sqrt (M : ℝ) +
            4 * χ * ((M : ℝ))⁻¹) /
          (4 * χ * ((1 : ℝ) + Real.sqrt Real.pi / Real.sqrt (M : ℝ) + ((M : ℝ))⁻¹)))
      atTop (nhds ((1 + χ) ^ 2 / (4 * χ))) :=
    hnum_lim.div hden_lim (by positivity : 4 * χ ≠ 0)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hs_ne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
  rw [oppoPolBdrisAvgPower_eq_simplified, oppoPolDrisAvgPower_eq_simplified,
    simplified_ris_factor_eq hM]
  have hsqrt : Real.sqrt (Real.pi * χ * (M : ℝ)) =
      Real.sqrt (Real.pi * χ) * Real.sqrt (M : ℝ) :=
    Real.sqrt_mul (by positivity) (M : ℝ)
  have hsq : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt hM_pos.le
  have h1 : Real.sqrt (M : ℝ) = (M : ℝ) * (Real.sqrt (M : ℝ))⁻¹ := by
    calc
      Real.sqrt (M : ℝ) = (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) * (Real.sqrt (M : ℝ))⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hs_ne, mul_one]
      _ = (M : ℝ) * (Real.sqrt (M : ℝ))⁻¹ := by rw [← sq, hsq]
  have h2 : (M : ℝ) = (M : ℝ) ^ 2 * ((M : ℝ))⁻¹ := by
    rw [sq, mul_assoc, mul_inv_cancel₀ hM_ne, mul_one]
  have hnum_eq :
      (1 + χ) ^ 2 * (M : ℝ) ^ 2 +
          2 * (1 + χ) * Real.sqrt (Real.pi * χ * (M : ℝ)) * (M : ℝ) +
          4 * χ * (M : ℝ) =
        (M : ℝ) ^ 2 *
          ((1 + χ) ^ 2 +
            2 * (1 + χ) * Real.sqrt (Real.pi * χ) / Real.sqrt (M : ℝ) +
            4 * χ * ((M : ℝ))⁻¹) := by
    rw [hsqrt]
    calc
      (1 + χ) ^ 2 * (M : ℝ) ^ 2 +
          2 * (1 + χ) * (Real.sqrt (Real.pi * χ) * Real.sqrt (M : ℝ)) * (M : ℝ) +
          4 * χ * (M : ℝ)
        = (1 + χ) ^ 2 * (M : ℝ) ^ 2 +
            2 * (1 + χ) * (Real.sqrt (Real.pi * χ) * ((M : ℝ) * (Real.sqrt (M : ℝ))⁻¹)) * (M : ℝ) +
            4 * χ * ((M : ℝ) ^ 2 * ((M : ℝ))⁻¹) := by rw [← h1, ← h2]
      _ = (M : ℝ) ^ 2 *
            ((1 + χ) ^ 2 +
              2 * (1 + χ) * Real.sqrt (Real.pi * χ) / Real.sqrt (M : ℝ) +
              4 * χ * ((M : ℝ))⁻¹) := by
          rw [div_eq_mul_inv]
          ring
  rw [hnum_eq, ← mul_assoc, mul_comm (4 * χ) ((M : ℝ) ^ 2), mul_assoc ((M : ℝ) ^ 2)]
  exact (mul_div_mul_left _ _ (pow_ne_zero 2 hM_ne)).symm

/-- Under opposite Tx/Rx polarizations (`0 < χ`),
`lim_{M → ∞} P_R^{DFIS} / \bar{P}_R^{DRIS} = 4`. -/
theorem tendsto_oppoPol_dfis_gain {χ : ℝ} (hχ : 0 < χ) :
    Tendsto (fun M : ℕ ↦ oppoPolDfisPower M χ / oppoPolDrisAvgPower M χ)
      atTop (nhds oppoPolDfisGain) := by
  rw [oppoPolDfisGain_def]
  have hlim : Tendsto
      (fun M : ℕ ↦
        (4 : ℝ) / ((1 : ℝ) + Real.sqrt Real.pi / Real.sqrt (M : ℝ) + ((M : ℝ))⁻¹))
      atTop (nhds 4) := by
    convert (tendsto_const_nhds (x := (4 : ℝ))).div tendsto_subleading_denom one_ne_zero using 1
    norm_num
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [oppoPolDfisPower_def, oppoPolDrisAvgPower_eq_simplified, simplified_ris_factor_eq hM]
  have hnum : 4 * χ * (2 * (M : ℝ)) ^ 2 = 4 * χ * (M : ℝ) ^ 2 * 4 := by ring
  rw [hnum, ← mul_assoc]
  exact (mul_div_mul_left 4
    ((1 : ℝ) + Real.sqrt Real.pi / Real.sqrt (M : ℝ) + ((M : ℝ))⁻¹)
    (mul_ne_zero (by positivity) (pow_ne_zero 2 hM_pos.ne'))).symm

/-- Under opposite Tx/Rx polarizations (`0 < χ`),
`lim_{M → ∞} P_R^{BDFIS} / \bar{P}_R^{DRIS} = (1 + χ + 2 √χ)^2 / (4 χ)`. -/
theorem tendsto_oppoPol_bdfis_gain {χ : ℝ} (hχ : 0 < χ) :
    Tendsto (fun M : ℕ ↦ oppoPolBdfisPower M χ / oppoPolDrisAvgPower M χ)
      atTop (nhds (oppoPolBdfisGain χ)) := by
  rw [oppoPolBdfisGain_def]
  have hlim : Tendsto
      (fun M : ℕ ↦
        ((1 + χ + 2 * Real.sqrt χ) ^ 2 / (4 * χ)) /
          ((1 : ℝ) + Real.sqrt Real.pi / Real.sqrt (M : ℝ) + ((M : ℝ))⁻¹))
      atTop (nhds ((1 + χ + 2 * Real.sqrt χ) ^ 2 / (4 * χ))) := by
    convert (tendsto_const_nhds (x := (1 + χ + 2 * Real.sqrt χ) ^ 2 / (4 * χ))).div
      tendsto_subleading_denom one_ne_zero using 1
    norm_num
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  rw [oppoPolBdfisPower_def, oppoPolDrisAvgPower_eq_simplified, simplified_ris_factor_eq hM]
  field_simp [hχ.ne', hM_ne, (subleading_denom_pos hM).ne']
  norm_num

/-! ### Monotonicity, boundary values at `χ = 1`, and divergence as `χ → 0⁺` -/

/-- At `χ = 1` (equal cross-polar power), the BD-RIS gain over D-RIS equals `1`. -/
@[simp]
theorem oppoPolBdrisGain_one : oppoPolBdrisGain 1 = 1 := by
  rw [oppoPolBdrisGain_def]
  norm_num

/-- At `χ = 1` (equal cross-polar power), the BD-FIS gain over D-RIS equals `4`. -/
@[simp]
theorem oppoPolBdfisGain_one : oppoPolBdfisGain 1 = 4 := by
  rw [oppoPolBdfisGain_def, Real.sqrt_one]
  norm_num

/-- Under opposite polarization, `G^{BDRIS}(χ)` is strictly decreasing on `(0, 1]`. -/
theorem oppoPolBdrisGain_strictAntiOn : StrictAntiOn oppoPolBdrisGain (Set.Ioc 0 1) := by
  intro χ₁ hχ₁ χ₂ hχ₂ hlt
  rw [oppoPolBdrisGain_def, oppoPolBdrisGain_def, div_lt_div_iff₀ (by linarith [hχ₂.1])
    (by linarith [hχ₁.1])]
  have hprod : χ₁ * χ₂ < 1 := by nlinarith [hχ₁.1, hχ₂.2]
  nlinarith [hχ₁.1, hχ₂.1]

/-- Under opposite polarization, `G^{BDFIS}(χ)` is strictly decreasing on `(0, 1]`. -/
theorem oppoPolBdfisGain_strictAntiOn : StrictAntiOn oppoPolBdfisGain (Set.Ioc 0 1) := by
  intro χ₁ hχ₁ χ₂ hχ₂ hlt
  rw [oppoPolBdfisGain_def, oppoPolBdfisGain_def]
  set s₁ : ℝ := Real.sqrt χ₁
  set s₂ : ℝ := Real.sqrt χ₂
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hχ₁.1
  have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr hχ₂.1
  have hs_lt : s₁ < s₂ := Real.sqrt_lt_sqrt hχ₁.1.le hlt
  have hs₂_le : s₂ ≤ 1 := Real.sqrt_le_one.mpr hχ₂.2
  have hs_prod : s₁ * s₂ < 1 := by nlinarith
  have hχ₁_eq : χ₁ = s₁ ^ 2 := (Real.sq_sqrt hχ₁.1.le).symm
  have hχ₂_eq : χ₂ = s₂ ^ 2 := (Real.sq_sqrt hχ₂.1.le).symm
  rw [hχ₁_eq, hχ₂_eq]
  have hbase : (1 + s₂ ^ 2 + 2 * s₂) / (2 * s₂) < (1 + s₁ ^ 2 + 2 * s₁) / (2 * s₁) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hnonneg : 0 ≤ (1 + s₂ ^ 2 + 2 * s₂) / (2 * s₂) := by positivity
  calc
    (1 + s₂ ^ 2 + 2 * s₂) ^ 2 / (4 * s₂ ^ 2)
      = ((1 + s₂ ^ 2 + 2 * s₂) / (2 * s₂)) ^ 2 := by ring
    _ < ((1 + s₁ ^ 2 + 2 * s₁) / (2 * s₁)) ^ 2 := pow_lt_pow_left₀ hbase hnonneg two_ne_zero
    _ = (1 + s₁ ^ 2 + 2 * s₁) ^ 2 / (4 * s₁ ^ 2) := by ring

/-- Under opposite polarization, `G^{BDRIS}(χ)` tends to `+∞` as `χ → 0⁺`. -/
theorem tendsto_oppoPolBdrisGain_nhdsWithin_zero :
    Tendsto oppoPolBdrisGain (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have h0 : Tendsto (fun χ : ℝ ↦ 4 * χ) (nhds 0) (nhds 0) := by
    simpa using ((tendsto_id (x := nhds (0 : ℝ))).const_mul (4 : ℝ))
  have h4 : Tendsto (fun χ : ℝ ↦ 4 * χ) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with χ (hχ : 0 < χ)
    exact mul_pos (by norm_num) hχ
  have hinv : Tendsto (fun χ : ℝ ↦ (4 * χ)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero.comp h4
  refine tendsto_atTop_mono' _ ?_ hinv
  filter_upwards [self_mem_nhdsWithin] with χ (hχ : 0 < χ)
  rw [oppoPolBdrisGain_def, div_eq_mul_inv]
  have hsq : 1 ≤ (1 + χ) ^ 2 := by nlinarith
  exact le_mul_of_one_le_left (inv_nonneg.mpr (by positivity)) hsq

/-- Under opposite polarization, `G^{BDFIS}(χ)` strictly dominates `G^{BDRIS}(χ)` for all
`χ > 0`. -/
theorem oppoPolBdrisGain_lt_oppoPolBdfisGain {χ : ℝ} (hχ : 0 < χ) :
    oppoPolBdrisGain χ < oppoPolBdfisGain χ := by
  rw [oppoPolBdrisGain_def, oppoPolBdfisGain_def]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  have hs : 0 < Real.sqrt χ := Real.sqrt_pos.mpr hχ
  nlinarith

/-- Under opposite polarization, `G^{BDFIS}(χ)` tends to `+∞` as `χ → 0⁺`. -/
theorem tendsto_oppoPolBdfisGain_nhdsWithin_zero :
    Tendsto oppoPolBdfisGain (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_oppoPolBdrisGain_nhdsWithin_zero
  filter_upwards [self_mem_nhdsWithin] with χ (hχ : 0 < χ)
  exact (oppoPolBdrisGain_lt_oppoPolBdfisGain hχ).le

/-- Under opposite polarization, `G^{BDFIS}(χ)` achieves at least the fourfold gain of D-FIS
for all `0 < χ ≤ 1`. -/
theorem four_le_oppoPolBdfisGain {χ : ℝ} (hχ0 : 0 < χ) (hχ1 : χ ≤ 1) :
    oppoPolDfisGain ≤ oppoPolBdfisGain χ := by
  rw [oppoPolDfisGain_def, ← oppoPolBdfisGain_one]
  by_cases h1 : χ = 1
  · subst h1
    exact le_rfl
  · exact (oppoPolBdfisGain_strictAntiOn ⟨hχ0, hχ1⟩ ⟨zero_lt_one, le_rfl⟩
      (lt_of_le_of_ne hχ1 h1)).le

/-- Under opposite polarization, `G^{BDFIS}(χ) > G^{DFIS} = 4` strictly for all `0 < χ < 1`. -/
theorem oppoPolDfisGain_lt_oppoPolBdfisGain {χ : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) :
    oppoPolDfisGain < oppoPolBdfisGain χ := by
  rw [oppoPolDfisGain_def, ← oppoPolBdfisGain_one]
  exact oppoPolBdfisGain_strictAntiOn ⟨hχ0, hχ1.le⟩ ⟨zero_lt_one, le_rfl⟩ hχ1

end Papers.arxiv_2512_03872

end
