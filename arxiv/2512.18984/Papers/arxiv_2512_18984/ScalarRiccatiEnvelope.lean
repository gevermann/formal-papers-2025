module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amlan Sinha, Ryne Beeson, "Bi-Level Optimal
   Control Framework For Missed-Thrust-Design With First-Order Bounds On Maximum
   Missed-Thrust-Duration", arXiv:2512.18984, https://arxiv.org/abs/2512.18984v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18984.RemainderAndLinearBound
public import PaperLib.Analysis.ODE.RiccatiComparison
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Scalar Riccati Envelope, Maximum Missed-Thrust Duration, and Sensitivity

Formalizes the scalar Riccati error envelope (Lemma 3), the closed-form maximum allowable
missed-thrust duration `maxMissedThrustDuration` (Theorem 1 formula, inversion, and uniqueness),
and the §5.6 monotonicity and sensitivity properties from `arXiv:2512.18984v1` (Section 4.2,
Section 4.3.3, and Section 5.6); the Banach-space norm comparison, non-autonomous certificate
bootstrap, and Errata 3 counterexamples live in
`Papers.arxiv_2512_18984.NonlinearDurationCertificate`:

* **Closed-form Riccati envelope (`lem:lemma_3`)**: `riccatiDisc`, `riccatiRootPos`,
  `riccatiRootNeg`, `riccatiComplexFreq`, `riccatiComplexPhase`, `riccatiEnvelope`,
  `riccatiBlowUpTime`, exact algebraic bridges to `ODE.constRiccatiSol` and
  `ODE.constRiccatiZeroDiscSol`, Riccati ODE verification (`riccatiEnvelope_solves_ode`),
  nonnegativity, and strict monotonicity on `[0, riccatiBlowUpTime)`.
* **Closed-form certificate duration (`thm:maximum_missed_thrust_duration`)**:
  `maxMissedThrustDuration`, positivity and strict sub-blow-up bound
  (`maxMissedThrustDuration_pos_lt_blowUpTime`), inversion identity
  (`riccatiEnvelope_maxMissedThrustDuration`), and uniqueness (`existsUnique_riccatiEnvelope_eq`).
* **§5.6 monotonicity & sensitivity**: `maxMissedThrustDuration_strictMono_delta`,
  `maxMissedThrustDuration_anti_fmax`, `maxMissedThrustDuration_strictAnti_fmax`,
  `safeRadius_mono_eps`, `maxMissedThrustDuration_mono_eps`, and
  `maxMissedThrustDuration_lt_controlLimit`.

## Main declarations

* `Papers.arxiv_2512_18984.riccatiDisc`, `Papers.arxiv_2512_18984.riccatiRootPos`,
  `Papers.arxiv_2512_18984.riccatiRootNeg`, `Papers.arxiv_2512_18984.riccatiComplexFreq`,
  `Papers.arxiv_2512_18984.riccatiComplexPhase`, `Papers.arxiv_2512_18984.riccatiEnvelope`,
  `Papers.arxiv_2512_18984.riccatiBlowUpTime`,
  `Papers.arxiv_2512_18984.riccatiEnvelope_posDisc_eq_constRiccatiSol`,
  `Papers.arxiv_2512_18984.riccatiEnvelope_zeroDisc_eq_constRiccatiZeroDiscSol`,
  `Papers.arxiv_2512_18984.riccatiEnvelope_solves_ode`,
  `Papers.arxiv_2512_18984.strictMonoOn_riccatiEnvelope`.
* `Papers.arxiv_2512_18984.maxMissedThrustDuration`,
  `Papers.arxiv_2512_18984.maxMissedThrustDuration_pos_lt_blowUpTime`,
  `Papers.arxiv_2512_18984.riccatiEnvelope_maxMissedThrustDuration`,
  `Papers.arxiv_2512_18984.existsUnique_riccatiEnvelope_eq`.
* `Papers.arxiv_2512_18984.maxMissedThrustDuration_strictMono_delta`,
  `Papers.arxiv_2512_18984.maxMissedThrustDuration_anti_fmax`,
  `Papers.arxiv_2512_18984.maxMissedThrustDuration_strictAnti_fmax`,
  `Papers.arxiv_2512_18984.safeRadius_mono_eps`,
  `Papers.arxiv_2512_18984.maxMissedThrustDuration_mono_eps`,
  `Papers.arxiv_2512_18984.maxMissedThrustDuration_lt_controlLimit`.

## Source correspondence

* `sections/theoretical_results.tex`: Section `subsec:theoretical bounds on maximum missed
  thrust duration:main theorem` (`thm:maximum_missed_thrust_duration`, Eq. `eq:Tmax-real`–
  `eq:Tmax-complex`), Section `subsubsec:theoretical bounds on maximum missed thrust
  duration:scalar envelope for the total error norm` (`lem:lemma_3`, Eq. `eq:riccati`–
  `eq:lemma_3_case_3`).
* `sections/experimental_results.tex`: §5.6 certificate sensitivity and monotonicity analysis.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2512_18984

section RiccatiEnvelope

/-- Discriminant `Δ = α² - 2 H fmax` of `(H / 2) r² + α r + fmax = 0`. -/
def riccatiDisc (α H fmax : ℝ) : ℝ :=
  α ^ 2 - 2 * H * fmax

/-- Definitional characterization of `riccatiDisc`. -/
theorem riccatiDisc_def (α H fmax : ℝ) :
    riccatiDisc α H fmax = α ^ 2 - 2 * H * fmax :=
  rfl

/-- Larger real root `r₁ = (-α + √Δ) / H` of `(H / 2) r² + α r + fmax = 0`. -/
noncomputable def riccatiRootPos (α H fmax : ℝ) : ℝ :=
  (-α + Real.sqrt (riccatiDisc α H fmax)) / H

/-- Definitional characterization of `riccatiRootPos`. -/
theorem riccatiRootPos_def (α H fmax : ℝ) :
    riccatiRootPos α H fmax = (-α + Real.sqrt (riccatiDisc α H fmax)) / H :=
  rfl

/-- Smaller real root `r₂ = (-α - √Δ) / H` of `(H / 2) r² + α r + fmax = 0`. -/
noncomputable def riccatiRootNeg (α H fmax : ℝ) : ℝ :=
  (-α - Real.sqrt (riccatiDisc α H fmax)) / H

/-- Definitional characterization of `riccatiRootNeg`. -/
theorem riccatiRootNeg_def (α H fmax : ℝ) :
    riccatiRootNeg α H fmax = (-α - Real.sqrt (riccatiDisc α H fmax)) / H :=
  rfl

/-- Complex-root frequency parameter `γ = √(2 H fmax - α²) / H` in the regime `Δ < 0`. -/
noncomputable def riccatiComplexFreq (α H fmax : ℝ) : ℝ :=
  Real.sqrt (2 * H * fmax - α ^ 2) / H

/-- Definitional characterization of `riccatiComplexFreq`. -/
theorem riccatiComplexFreq_def (α H fmax : ℝ) :
    riccatiComplexFreq α H fmax = Real.sqrt (2 * H * fmax - α ^ 2) / H :=
  rfl

/-- Phase shift `φ = arctan (α / (γ H))` for the `Δ < 0` scalar Riccati envelope. -/
noncomputable def riccatiComplexPhase (α H fmax : ℝ) : ℝ :=
  Real.arctan (α / (riccatiComplexFreq α H fmax * H))

/-- Definitional characterization of `riccatiComplexPhase`. -/
theorem riccatiComplexPhase_def (α H fmax : ℝ) :
    riccatiComplexPhase α H fmax = Real.arctan (α / (riccatiComplexFreq α H fmax * H)) :=
  rfl

/-- Closed-form scalar Riccati envelope `ρ̄(s)` solving `ρ̄' = fmax + α ρ̄ + (H / 2) ρ̄²` with
`ρ̄(0) = 0` as a function of elapsed time `s = t - τ₁` (`lem:lemma_3` repaired). -/
noncomputable def riccatiEnvelope (α H fmax s : ℝ) : ℝ :=
  let Δ := riccatiDisc α H fmax
  if 0 < Δ then
    let r₁ := riccatiRootPos α H fmax
    let r₂ := riccatiRootNeg α H fmax
    r₁ * (1 - Real.exp ((H / 2) * (r₁ - r₂) * s)) /
      (1 - (r₁ / r₂) * Real.exp ((H / 2) * (r₁ - r₂) * s))
  else if Δ = 0 then
    (α ^ 2 * s) / (2 * H * (1 - (α / 2) * s))
  else
    let γ := riccatiComplexFreq α H fmax
    let φ := riccatiComplexPhase α H fmax
    (-(α / H)) + γ * Real.tan ((H / 2) * γ * s + φ)

/-- Definitional characterization of `riccatiEnvelope`. -/
theorem riccatiEnvelope_def (α H fmax s : ℝ) :
    riccatiEnvelope α H fmax s =
      let Δ := riccatiDisc α H fmax
      if 0 < Δ then
        let r₁ := riccatiRootPos α H fmax
        let r₂ := riccatiRootNeg α H fmax
        r₁ * (1 - Real.exp ((H / 2) * (r₁ - r₂) * s)) /
          (1 - (r₁ / r₂) * Real.exp ((H / 2) * (r₁ - r₂) * s))
      else if Δ = 0 then
        (α ^ 2 * s) / (2 * H * (1 - (α / 2) * s))
      else
        let γ := riccatiComplexFreq α H fmax
        let φ := riccatiComplexPhase α H fmax
        (-(α / H)) + γ * Real.tan ((H / 2) * γ * s + φ) :=
  rfl

/-- Finite blow-up time `T_∞ > 0` of `riccatiEnvelope α H fmax` in all three discriminant
regimes. -/
noncomputable def riccatiBlowUpTime (α H fmax : ℝ) : ℝ :=
  let Δ := riccatiDisc α H fmax
  if 0 < Δ then
    Real.log (riccatiRootNeg α H fmax / riccatiRootPos α H fmax) / Real.sqrt Δ
  else if Δ = 0 then
    2 / α
  else
    (Real.pi / 2 - riccatiComplexPhase α H fmax) / ((H / 2) * riccatiComplexFreq α H fmax)

/-- Definitional characterization of `riccatiBlowUpTime`. -/
theorem riccatiBlowUpTime_def (α H fmax : ℝ) :
    riccatiBlowUpTime α H fmax =
      let Δ := riccatiDisc α H fmax
      if 0 < Δ then
        Real.log (riccatiRootNeg α H fmax / riccatiRootPos α H fmax) / Real.sqrt Δ
      else if Δ = 0 then
        2 / α
      else
        (Real.pi / 2 - riccatiComplexPhase α H fmax) /
          ((H / 2) * riccatiComplexFreq α H fmax) :=
  rfl

/-- Closed-form envelope evaluation in the positive-discriminant regime `0 < riccatiDisc α H fmax`.
-/
theorem riccatiEnvelope_of_posDisc {α H fmax s : ℝ} (hΔ : 0 < riccatiDisc α H fmax) :
    riccatiEnvelope α H fmax s =
      riccatiRootPos α H fmax *
          (1 - Real.exp ((H / 2) * (riccatiRootPos α H fmax - riccatiRootNeg α H fmax) * s)) /
        (1 - (riccatiRootPos α H fmax / riccatiRootNeg α H fmax) *
          Real.exp ((H / 2) * (riccatiRootPos α H fmax - riccatiRootNeg α H fmax) * s)) := by
  rw [riccatiEnvelope_def, ite_eq_left_iff.mpr fun h ↦ (h hΔ).elim]

/-- Closed-form envelope evaluation in the zero-discriminant regime `riccatiDisc α H fmax = 0`. -/
theorem riccatiEnvelope_of_zeroDisc {α H fmax s : ℝ}
    (hΔ : riccatiDisc α H fmax = 0) :
    riccatiEnvelope α H fmax s = (α ^ 2 * s) / (2 * H * (1 - (α / 2) * s)) := by
  rw [riccatiEnvelope_def, ite_eq_right_iff.mpr (fun h ↦ by linarith),
    ite_eq_left_iff.mpr fun h ↦ (h hΔ).elim]

/-- Closed-form envelope evaluation in the negative-discriminant regime `riccatiDisc α H fmax < 0`.
-/
theorem riccatiEnvelope_of_negDisc {α H fmax s : ℝ}
    (hΔ : riccatiDisc α H fmax < 0) :
    riccatiEnvelope α H fmax s =
      (-(α / H)) + riccatiComplexFreq α H fmax *
        Real.tan ((H / 2) * riccatiComplexFreq α H fmax * s + riccatiComplexPhase α H fmax) := by
  rw [riccatiEnvelope_def, ite_eq_right_iff.mpr (fun h ↦ (hΔ.trans h).false.elim),
    ite_eq_right_iff.mpr (fun h ↦ (hΔ.ne h).elim)]

/-- Blow-up time formula in the positive-discriminant regime `0 < riccatiDisc α H fmax`. -/
theorem riccatiBlowUpTime_of_posDisc {α H fmax : ℝ} (hΔ : 0 < riccatiDisc α H fmax) :
    riccatiBlowUpTime α H fmax =
      Real.log (riccatiRootNeg α H fmax / riccatiRootPos α H fmax) /
        Real.sqrt (riccatiDisc α H fmax) := by
  rw [riccatiBlowUpTime_def, ite_eq_left_iff.mpr fun h ↦ (h hΔ).elim]

/-- Blow-up time formula in the zero-discriminant regime `riccatiDisc α H fmax = 0`. -/
theorem riccatiBlowUpTime_of_zeroDisc {α H fmax : ℝ}
    (hΔ : riccatiDisc α H fmax = 0) :
    riccatiBlowUpTime α H fmax = 2 / α := by
  rw [riccatiBlowUpTime_def, ite_eq_right_iff.mpr (fun h ↦ by linarith),
    ite_eq_left_iff.mpr fun h ↦ (h hΔ).elim]

/-- Blow-up time formula in the negative-discriminant regime `riccatiDisc α H fmax < 0`. -/
theorem riccatiBlowUpTime_of_negDisc {α H fmax : ℝ}
    (hΔ : riccatiDisc α H fmax < 0) :
    riccatiBlowUpTime α H fmax =
      (Real.pi / 2 - riccatiComplexPhase α H fmax) /
        ((H / 2) * riccatiComplexFreq α H fmax) := by
  rw [riccatiBlowUpTime_def, ite_eq_right_iff.mpr (fun h ↦ (hΔ.trans h).false.elim),
    ite_eq_right_iff.mpr (fun h ↦ (hΔ.ne h).elim)]

/-- Ordering and negativity `riccatiRootNeg < riccatiRootPos < 0` in the positive-discriminant
regime `0 < riccatiDisc α H fmax`. -/
theorem riccatiRoots_neg_of_posDisc {α H fmax : ℝ} (hα : 0 ≤ α) (hH : 0 < H)
    (hfmax : 0 < fmax) (hΔ : 0 < riccatiDisc α H fmax) :
    riccatiRootNeg α H fmax < riccatiRootPos α H fmax ∧ riccatiRootPos α H fmax < 0 := by
  have hd_pos : 0 < Real.sqrt (riccatiDisc α H fmax) := Real.sqrt_pos.mpr hΔ
  have hΔ_lt : riccatiDisc α H fmax < α ^ 2 := by
    rw [riccatiDisc_def]
    nlinarith [mul_pos hH hfmax]
  have hd_lt : Real.sqrt (riccatiDisc α H fmax) < α :=
    calc
      Real.sqrt (riccatiDisc α H fmax) < Real.sqrt (α ^ 2) := Real.sqrt_lt_sqrt hΔ.le hΔ_lt
      _ = α := Real.sqrt_sq hα
  rw [riccatiRootNeg_def, riccatiRootPos_def]
  exact ⟨div_lt_div_of_pos_right (by linarith) hH, div_neg_of_neg_of_pos (by linarith) hH⟩

/-- Root separation identity `(H / 2) * (riccatiRootPos - riccatiRootNeg) = √Δ`. -/
theorem riccatiRoot_sub_eq {α H fmax : ℝ} (hH : H ≠ 0) :
    (H / 2) * (riccatiRootPos α H fmax - riccatiRootNeg α H fmax) =
      Real.sqrt (riccatiDisc α H fmax) := by
  rw [riccatiRootPos_def, riccatiRootNeg_def]
  field_simp [hH]
  ring

private lemma riccatiDisc_zero_pos_alpha {α H fmax : ℝ} (hα : 0 ≤ α) (hH : 0 < H)
    (hfmax : 0 < fmax) (hΔ : riccatiDisc α H fmax = 0) : 0 < α := by
  rw [riccatiDisc_def] at hΔ
  rcases eq_or_lt_of_le hα with rfl | hpos
  · exfalso; nlinarith [mul_pos hH hfmax]
  · exact hpos

/-- Positivity of `riccatiComplexFreq α H fmax` when `riccatiDisc α H fmax < 0` and `0 < H`. -/
theorem riccatiComplexFreq_pos {α H fmax : ℝ} (hH : 0 < H)
    (hΔ : riccatiDisc α H fmax < 0) :
    0 < riccatiComplexFreq α H fmax := by
  rw [riccatiDisc_def] at hΔ
  rw [riccatiComplexFreq_def]
  exact div_pos (Real.sqrt_pos.mpr (by linarith)) hH

private lemma riccatiComplexFreq_mul_sq {α H fmax : ℝ} (hH : 0 < H)
    (hΔ : riccatiDisc α H fmax < 0) :
    (riccatiComplexFreq α H fmax * H) ^ 2 = 2 * H * fmax - α ^ 2 := by
  rw [riccatiDisc_def] at hΔ
  rw [riccatiComplexFreq_def, div_mul_cancel₀ _ hH.ne', Real.sq_sqrt (by linarith)]

/-- Half-open range bound `0 ≤ riccatiComplexPhase α H fmax < π / 2` in the negative-discriminant
regime. -/
theorem riccatiComplexPhase_mem_Ico {α H fmax : ℝ} (hα : 0 ≤ α) (hH : 0 < H)
    (hΔ : riccatiDisc α H fmax < 0) :
    0 ≤ riccatiComplexPhase α H fmax ∧ riccatiComplexPhase α H fmax < Real.pi / 2 := by
  have hγ : 0 < riccatiComplexFreq α H fmax := riccatiComplexFreq_pos hH hΔ
  have harg : 0 ≤ α / (riccatiComplexFreq α H fmax * H) :=
    div_nonneg hα (mul_pos hγ hH).le
  rw [riccatiComplexPhase_def]
  exact ⟨Real.arctan_nonneg.mpr harg, Real.arctan_lt_pi_div_two _⟩

/-- Positivity of the blow-up time `riccatiBlowUpTime α H fmax` in all three discriminant
regimes (`0 ≤ α`, `0 < H`, `0 < fmax`). -/
theorem riccatiBlowUpTime_pos {α H fmax : ℝ} (hα : 0 ≤ α) (hH : 0 < H) (hfmax : 0 < fmax) :
    0 < riccatiBlowUpTime α H fmax := by
  rcases lt_trichotomy (riccatiDisc α H fmax) 0 with hΔ_lt | hΔ_eq | hΔ_gt
  · rw [riccatiBlowUpTime_of_negDisc hΔ_lt]
    have hγ := riccatiComplexFreq_pos hH hΔ_lt
    have hφ := riccatiComplexPhase_mem_Ico hα hH hΔ_lt
    exact div_pos (sub_pos.mpr hφ.2) (mul_pos (half_pos hH) hγ)
  · rw [riccatiBlowUpTime_of_zeroDisc hΔ_eq]
    exact div_pos two_pos (riccatiDisc_zero_pos_alpha hα hH hfmax hΔ_eq)
  · rw [riccatiBlowUpTime_of_posDisc hΔ_gt]
    have hroots := riccatiRoots_neg_of_posDisc hα hH hfmax hΔ_gt
    have hratio : 1 < riccatiRootNeg α H fmax / riccatiRootPos α H fmax := by
      rw [one_lt_div_iff]
      exact Or.inr ⟨hroots.2, by linarith⟩
    exact div_pos (Real.log_pos hratio) (Real.sqrt_pos.mpr hΔ_gt)

/-- Initial condition `riccatiEnvelope α H fmax 0 = 0` for `0 < H`. -/
theorem riccatiEnvelope_zero {α H fmax : ℝ} (hH : 0 < H) :
    riccatiEnvelope α H fmax 0 = 0 := by
  rcases lt_trichotomy (riccatiDisc α H fmax) 0 with hΔ_lt | hΔ_eq | hΔ_gt
  · rw [riccatiEnvelope_of_negDisc hΔ_lt, mul_zero, zero_add]
    have hγ := riccatiComplexFreq_pos hH hΔ_lt
    rw [riccatiComplexPhase_def, Real.tan_arctan]
    field_simp [hH.ne', hγ.ne']
    ring
  · rw [riccatiEnvelope_of_zeroDisc hΔ_eq, mul_zero, zero_div]
  · rw [riccatiEnvelope_of_posDisc hΔ_gt, mul_zero, Real.exp_zero, sub_self, mul_zero, zero_div]

/-- Exact algebraic bridge (`Δ > 0`) identifying `riccatiEnvelope α H fmax s` with
`ODE.constRiccatiSol (Real.sqrt H) (-α) fmax 0 s`. -/
theorem riccatiEnvelope_posDisc_eq_constRiccatiSol {α H fmax : ℝ} (hα : 0 ≤ α) (hH : 0 < H)
    (hfmax : 0 < fmax) (hΔ : 0 < riccatiDisc α H fmax) (s : ℝ) :
    riccatiEnvelope α H fmax s = ODE.constRiccatiSol (Real.sqrt H) (-α) fmax 0 s := by
  have hsqH : (Real.sqrt H) ^ 2 = H := Real.sq_sqrt hH.le
  have hdisc : ODE.constRiccatiDisc (Real.sqrt H) (-α) fmax = riccatiDisc α H fmax := by
    rw [ODE.constRiccatiDisc_def, riccatiDisc_def, hsqH]
    ring
  set d := Real.sqrt (riccatiDisc α H fmax)
  set r₁ := riccatiRootPos α H fmax
  set r₂ := riccatiRootNeg α H fmax
  have hsub : (H / 2) * (r₁ - r₂) = d := riccatiRoot_sub_eq hH.ne'
  have hroots := riccatiRoots_neg_of_posDisc hα hH hfmax hΔ
  have hr₁_ne : r₁ ≠ 0 := hroots.2.ne
  have hr₂_ne : r₂ ≠ 0 := (hroots.1.trans hroots.2).ne
  have hαmd : α - d = -(H * r₁) := by
    dsimp [r₁]; rw [riccatiRootPos_def]; field_simp [hH.ne']; ring
  have hαpd : α + d = -(H * r₂) := by
    dsimp [r₂]; rw [riccatiRootNeg_def]; field_simp [hH.ne']; ring
  have hexp : Real.exp (d * s) ≠ 0 := (Real.exp_pos _).ne'
  rw [riccatiEnvelope_of_posDisc hΔ, hsub, ODE.constRiccatiSol_def, ODE.constRiccatiDenom_def,
    ODE.constRiccatiNuNeg_def, ODE.constRiccatiNuPos_def, hdisc, hsqH]
  simp only [zero_mul, zero_div, add_zero, neg_neg]
  change r₁ * (1 - Real.exp (d * s)) / (1 - r₁ / r₂ * Real.exp (d * s)) =
    2 / H * (((α - d) / 2 * ((α + d) / 2) * Real.exp (-d * s) - (α + d) / 2 * ((α - d) / 2)) /
      ((α - d) / 2 - (α + d) / 2 * Real.exp (-d * s)))
  rw [hαmd, hαpd, neg_mul, Real.exp_neg]
  by_cases hden1 : 1 - r₁ / r₂ * Real.exp (d * s) = 0
  · have hden2 : -(H * r₁) / 2 - -(H * r₂) / 2 * (Real.exp (d * s))⁻¹ = 0 := by
      have hmul : r₁ = r₂ * (Real.exp (d * s))⁻¹ := by
        have h1 : 1 = r₁ / r₂ * Real.exp (d * s) := by linarith
        field_simp [hr₂_ne, hexp] at h1 ⊢
        linarith
      rw [hmul]; ring
    rw [hden1, hden2, div_zero, div_zero, mul_zero]
  · have hden2 : -(H * r₁) / 2 - -(H * r₂) / 2 * (Real.exp (d * s))⁻¹ ≠ 0 := by
      intro hzero
      apply hden1
      field_simp [hH.ne', hr₂_ne, hexp] at hzero ⊢
      have hmul : r₂ - r₁ * Real.exp (d * s) = 0 := mul_left_cancel₀ hH.ne' (by linarith)
      linarith
    field_simp [hH.ne', hr₁_ne, hr₂_ne, hexp, hden1, hden2]
    ring

/-- Exact algebraic bridge (`Δ = 0`) identifying `riccatiEnvelope α H fmax s` with
`ODE.constRiccatiZeroDiscSol (Real.sqrt H) (-α) 0 s` wherever `1 - (α / 2) * s ≠ 0`. -/
theorem riccatiEnvelope_zeroDisc_eq_constRiccatiZeroDiscSol {α H fmax s : ℝ} (hH : 0 < H)
    (hΔ : riccatiDisc α H fmax = 0) (hs : 1 - (α / 2) * s ≠ 0) :
    riccatiEnvelope α H fmax s = ODE.constRiccatiZeroDiscSol (Real.sqrt H) (-α) 0 s := by
  have hsqH : (Real.sqrt H) ^ 2 = H := Real.sq_sqrt hH.le
  have hden_eq : 1 - H / 2 * (0 - -α / H) * s = 1 - (α / 2) * s := by
    field_simp [hH.ne']; ring
  have h2 : 2 - α * s ≠ 0 := fun h ↦ hs (by linarith)
  rw [riccatiEnvelope_of_zeroDisc hΔ, ODE.constRiccatiZeroDiscSol_def, hsqH, hden_eq]
  field_simp [hH.ne', hs, h2]
  ring

private lemma exp_lt_rootRatio_of_lt_blowUpTime {α H fmax s : ℝ} (hα : 0 ≤ α) (hH : 0 < H)
    (hfmax : 0 < fmax) (hΔ : 0 < riccatiDisc α H fmax)
    (hs : s < riccatiBlowUpTime α H fmax) :
    Real.exp (Real.sqrt (riccatiDisc α H fmax) * s) <
      riccatiRootNeg α H fmax / riccatiRootPos α H fmax := by
  have hroots := riccatiRoots_neg_of_posDisc hα hH hfmax hΔ
  have hd_pos : 0 < Real.sqrt (riccatiDisc α H fmax) := Real.sqrt_pos.mpr hΔ
  rw [riccatiBlowUpTime_of_posDisc hΔ] at hs
  have hratio_pos : 0 < riccatiRootNeg α H fmax / riccatiRootPos α H fmax :=
    div_pos_of_neg_of_neg (hroots.1.trans hroots.2) hroots.2
  calc Real.exp (Real.sqrt (riccatiDisc α H fmax) * s)
      < Real.exp (Real.log (riccatiRootNeg α H fmax / riccatiRootPos α H fmax)) :=
        Real.exp_lt_exp.mpr ((lt_div_iff₀' hd_pos).mp hs)
    _ = riccatiRootNeg α H fmax / riccatiRootPos α H fmax := Real.exp_log hratio_pos

private lemma half_alpha_mul_lt_one_of_zeroDisc {α H fmax s : ℝ} (hα : 0 ≤ α) (hH : 0 < H)
    (hfmax : 0 < fmax) (hΔ : riccatiDisc α H fmax = 0)
    (hs : s < riccatiBlowUpTime α H fmax) : (α / 2) * s < 1 := by
  have hα_pos := riccatiDisc_zero_pos_alpha hα hH hfmax hΔ
  rw [riccatiBlowUpTime_of_zeroDisc hΔ] at hs
  have h1 := mul_lt_mul_of_pos_left hs (half_pos hα_pos)
  have h2 : (α / 2) * (2 / α) = 1 := by field_simp [hα_pos.ne']
  linarith

private lemma constRiccatiDenom_ne_zero_of_lt_blowUpTime {α H fmax s : ℝ} (hα : 0 ≤ α)
    (hH : 0 < H) (hfmax : 0 < fmax) (hΔ : 0 < riccatiDisc α H fmax)
    (hs : s ∈ Ico 0 (riccatiBlowUpTime α H fmax)) :
    ODE.constRiccatiDenom (Real.sqrt H) (-α) fmax 0 s ≠ 0 := by
  have hsqH : (Real.sqrt H) ^ 2 = H := Real.sq_sqrt hH.le
  have hdisc : ODE.constRiccatiDisc (Real.sqrt H) (-α) fmax = riccatiDisc α H fmax := by
    rw [ODE.constRiccatiDisc_def, riccatiDisc_def, hsqH]; ring
  set d := Real.sqrt (riccatiDisc α H fmax)
  have hΔ_lt : riccatiDisc α H fmax < α ^ 2 := by
    rw [riccatiDisc_def]; nlinarith [mul_pos hH hfmax]
  have hd_lt : d < α :=
    calc d < Real.sqrt (α ^ 2) := Real.sqrt_lt_sqrt hΔ.le hΔ_lt
      _ = α := Real.sqrt_sq hα
  have hexp_lt := exp_lt_rootRatio_of_lt_blowUpTime hα hH hfmax hΔ hs.2
  have hα_sub : 0 < α - d := sub_pos.mpr hd_lt
  have hne : -α + Real.sqrt (riccatiDisc α H fmax) ≠ 0 := by change -α + d ≠ 0; linarith
  have hratio_eq : riccatiRootNeg α H fmax / riccatiRootPos α H fmax = (α + d) / (α - d) := by
    rw [riccatiRootNeg_def, riccatiRootPos_def]; field_simp [hH.ne', hα_sub.ne', hne]; ring
  have hmul : (α - d) * Real.exp (d * s) < α + d :=
    (lt_div_iff₀' hα_sub).mp (hratio_eq ▸ hexp_lt)
  have hmul' : α - d < (α + d) * Real.exp (-d * s) := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
    exact hmul
  rw [ODE.constRiccatiDenom_def, ODE.constRiccatiNuNeg_def, ODE.constRiccatiNuPos_def, hdisc]
  simp only [zero_mul, zero_div, add_zero, neg_neg]
  intro heq; linarith

/-- The scalar envelope `riccatiEnvelope α H fmax` solves the Riccati equation
`ρ̄' = fmax + α ρ̄ + (H / 2) ρ̄²` on `[0, riccatiBlowUpTime α H fmax)`. -/
theorem riccatiEnvelope_solves_ode {α H fmax : ℝ} (hα : 0 ≤ α) (hH : 0 < H) (hfmax : 0 < fmax) :
    ODE.IsRiccatiSolOn (fun _ ↦ fmax) (fun _ ↦ α) (fun _ ↦ H / 2)
      (riccatiEnvelope α H fmax) (Ico 0 (riccatiBlowUpTime α H fmax)) := by
  have hσ : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr hH).ne'
  have hsqH : (Real.sqrt H) ^ 2 = H := Real.sq_sqrt hH.le
  rcases lt_trichotomy (riccatiDisc α H fmax) 0 with hΔ_lt | hΔ_eq | hΔ_gt
  · have hγ := riccatiComplexFreq_pos hH hΔ_lt
    have hφ := riccatiComplexPhase_mem_Ico hα hH hΔ_lt
    have hγ_sq := riccatiComplexFreq_mul_sq hH hΔ_lt
    rw [ODE.isRiccatiSolOn_iff]
    intro s hs
    rw [riccatiBlowUpTime_of_negDisc hΔ_lt] at hs
    have hθ_hi : (H / 2) * riccatiComplexFreq α H fmax * s + riccatiComplexPhase α H fmax <
        Real.pi / 2 := by
      have hmul := (lt_div_iff₀ (mul_pos (half_pos hH) hγ)).mp hs.2; linarith
    have hθ_lo : 0 ≤ (H / 2) * riccatiComplexFreq α H fmax * s + riccatiComplexPhase α H fmax :=
      by linarith [hφ.1, mul_nonneg (mul_nonneg (half_pos hH).le hγ.le) hs.1]
    have hcos_ne : Real.cos
        ((H / 2) * riccatiComplexFreq α H fmax * s + riccatiComplexPhase α H fmax) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_hi⟩).ne'
    have hlin : HasDerivAt
        (fun t ↦ (H / 2) * riccatiComplexFreq α H fmax * t + riccatiComplexPhase α H fmax)
        ((H / 2) * riccatiComplexFreq α H fmax) s := by
      simpa using ((hasDerivAt_id' s).const_mul
        ((H / 2) * riccatiComplexFreq α H fmax)).add_const (riccatiComplexPhase α H fmax)
    have htan := ((Real.hasDerivAt_tan hcos_ne).comp s hlin).const_mul
      (riccatiComplexFreq α H fmax) |>.const_add (-(α / H))
    have hfn : riccatiEnvelope α H fmax = fun t ↦ -(α / H) + riccatiComplexFreq α H fmax *
        Real.tan ((H / 2) * riccatiComplexFreq α H fmax * t + riccatiComplexPhase α H fmax) :=
      funext fun _ ↦ riccatiEnvelope_of_negDisc hΔ_lt
    rw [hfn]
    refine htan.hasDerivWithinAt.congr_deriv ?_
    set θ := (H / 2) * riccatiComplexFreq α H fmax * s + riccatiComplexPhase α H fmax
    set γ := riccatiComplexFreq α H fmax
    have htrig : 1 / (Real.cos θ) ^ 2 = 1 + (Real.tan θ) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_ne),
        Real.cos_sq_add_sin_sq]
    change γ * (1 / Real.cos θ ^ 2 * ((H / 2) * γ)) =
      fmax + α * (-(α / H) + γ * Real.tan θ) + (H / 2) * (-(α / H) + γ * Real.tan θ) ^ 2
    have hγ_eq : (H / 2) * γ ^ 2 = fmax - α ^ 2 / (2 * H) := by
      have h1 : γ ^ 2 = (2 * H * fmax - α ^ 2) / H ^ 2 := by rw [← hγ_sq]; field_simp [hH.ne']
      rw [h1]; field_simp [hH.ne']
    rw [htrig]
    calc γ * ((1 + Real.tan θ ^ 2) * ((H / 2) * γ))
        = (H / 2) * γ ^ 2 + (H / 2) * (γ * Real.tan θ) ^ 2 := by ring
      _ = (fmax - α ^ 2 / (2 * H)) + (H / 2) * (γ * Real.tan θ) ^ 2 := by rw [hγ_eq]
      _ = fmax + α * (-(α / H) + γ * Real.tan θ) +
          (H / 2) * (-(α / H) + γ * Real.tan θ) ^ 2 := by field_simp [hH.ne']; ring
  · have hdisc : ODE.constRiccatiDisc (Real.sqrt H) (-α) fmax = 0 := by
      rw [ODE.constRiccatiDisc_def, hsqH]; rw [riccatiDisc_def] at hΔ_eq; linarith
    have hode := ODE.isRiccatiSolOn_constRiccatiZeroDiscSol (κ := -α) (u := 0) hσ hdisc
    have hlt_one : ∀ s ∈ Ico 0 (riccatiBlowUpTime α H fmax), (α / 2) * s < 1 := fun _ hs ↦
      half_alpha_mul_lt_one_of_zeroDisc hα hH hfmax hΔ_eq hs.2
    have hsub : Ico 0 (riccatiBlowUpTime α H fmax) ⊆
        {t : ℝ | 1 - ((Real.sqrt H) ^ 2 / 2) * (0 - (-α) / (Real.sqrt H) ^ 2) * t ≠ 0} :=
      fun s hs ↦ by
        change 1 - (Real.sqrt H) ^ 2 / 2 * (0 - -α / (Real.sqrt H) ^ 2) * s ≠ 0
        rw [hsqH, show (H / 2) * (0 - -α / H) * s = (α / 2) * s by field_simp [hH.ne']; ring]
        exact (sub_pos.mpr (hlt_one s hs)).ne'
    refine (hode.mono hsub).congr (fun _ _ ↦ rfl) (fun _ _ ↦ by ring) (fun _ _ ↦ by rw [hsqH])
      fun s hs ↦ (riccatiEnvelope_zeroDisc_eq_constRiccatiZeroDiscSol hH hΔ_eq
        (sub_pos.mpr (hlt_one s hs)).ne').symm
  · have hdisc : ODE.constRiccatiDisc (Real.sqrt H) (-α) fmax = riccatiDisc α H fmax := by
      rw [ODE.constRiccatiDisc_def, riccatiDisc_def, hsqH]; ring
    have hode := ODE.isRiccatiSolOn_constRiccatiSol (u := 0) hσ (hdisc.symm ▸ hΔ_gt)
      (fun s hs ↦ constRiccatiDenom_ne_zero_of_lt_blowUpTime hα hH hfmax hΔ_gt hs)
    exact hode.congr (fun _ _ ↦ rfl) (fun _ _ ↦ by ring) (fun _ _ ↦ by rw [hsqH])
      fun s _ ↦ (riccatiEnvelope_posDisc_eq_constRiccatiSol hα hH hfmax hΔ_gt s).symm

/-- Nonnegativity of `riccatiEnvelope α H fmax` on `[0, riccatiBlowUpTime α H fmax)`. -/
theorem riccatiEnvelope_nonneg {α H fmax : ℝ} (hα : 0 ≤ α) (hH : 0 < H) (hfmax : 0 < fmax)
    {s : ℝ} (hs : s ∈ Ico 0 (riccatiBlowUpTime α H fmax)) :
    0 ≤ riccatiEnvelope α H fmax s := by
  rcases lt_trichotomy (riccatiDisc α H fmax) 0 with hΔ_lt | hΔ_eq | hΔ_gt
  · rw [riccatiEnvelope_of_negDisc hΔ_lt]
    rw [riccatiBlowUpTime_of_negDisc hΔ_lt] at hs
    have hγ := riccatiComplexFreq_pos hH hΔ_lt
    have hφ := riccatiComplexPhase_mem_Ico hα hH hΔ_lt
    have hθ_lo : riccatiComplexPhase α H fmax ≤
        (H / 2) * riccatiComplexFreq α H fmax * s + riccatiComplexPhase α H fmax := by
      linarith [mul_nonneg (mul_nonneg (half_pos hH).le hγ.le) hs.1]
    have hθ_hi : (H / 2) * riccatiComplexFreq α H fmax * s + riccatiComplexPhase α H fmax <
        Real.pi / 2 := by
      have := (lt_div_iff₀ (mul_pos (half_pos hH) hγ)).mp hs.2; linarith
    have htan_mono := Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩
      ⟨by linarith [Real.pi_pos, hφ.1, hθ_lo], hθ_hi⟩ hθ_lo
    have htan_phi : riccatiComplexFreq α H fmax * Real.tan (riccatiComplexPhase α H fmax) =
        α / H := by rw [riccatiComplexPhase_def, Real.tan_arctan]; field_simp [hH.ne', hγ.ne']
    have hmul := mul_le_mul_of_nonneg_left htan_mono hγ.le
    linarith
  · rw [riccatiEnvelope_of_zeroDisc hΔ_eq]
    have hden_pos : 0 < 1 - (α / 2) * s :=
      sub_pos.mpr (half_alpha_mul_lt_one_of_zeroDisc hα hH hfmax hΔ_eq hs.2)
    exact div_nonneg (mul_nonneg (sq_nonneg α) hs.1) (mul_pos (mul_pos two_pos hH) hden_pos).le
  · rw [riccatiEnvelope_of_posDisc hΔ_gt, riccatiRoot_sub_eq hH.ne']
    have hroots := riccatiRoots_neg_of_posDisc hα hH hfmax hΔ_gt
    set d := Real.sqrt (riccatiDisc α H fmax)
    have hexp_ge : 1 ≤ Real.exp (d * s) :=
      Real.one_le_exp (mul_nonneg (Real.sqrt_pos.mpr hΔ_gt).le hs.1)
    have hnum_nn : 0 ≤ riccatiRootPos α H fmax * (1 - Real.exp (d * s)) :=
      mul_nonneg_of_nonpos_of_nonpos hroots.2.le (sub_nonpos.mpr hexp_ge)
    have hlt_exp := exp_lt_rootRatio_of_lt_blowUpTime hα hH hfmax hΔ_gt hs.2
    have hden_pos : 0 < 1 - (riccatiRootPos α H fmax / riccatiRootNeg α H fmax) *
        Real.exp (d * s) := by
      have hr_pos : 0 < riccatiRootPos α H fmax / riccatiRootNeg α H fmax :=
        div_pos_of_neg_of_neg hroots.2 (hroots.1.trans hroots.2)
      have hmul := mul_lt_mul_of_pos_left hlt_exp hr_pos
      have hcancel : riccatiRootPos α H fmax / riccatiRootNeg α H fmax *
          (riccatiRootNeg α H fmax / riccatiRootPos α H fmax) = 1 := by
        field_simp [hroots.2.ne, (hroots.1.trans hroots.2).ne]
      linarith
    exact div_nonneg hnum_nn hden_pos.le

/-- Strict monotonicity of `riccatiEnvelope α H fmax` on `[0, riccatiBlowUpTime α H fmax)`. -/
theorem strictMonoOn_riccatiEnvelope {α H fmax : ℝ} (hα : 0 ≤ α) (hH : 0 < H)
    (hfmax : 0 < fmax) :
    StrictMonoOn (riccatiEnvelope α H fmax) (Ico 0 (riccatiBlowUpTime α H fmax)) := by
  have hode := riccatiEnvelope_solves_ode hα hH hfmax
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 (riccatiBlowUpTime α H fmax))
    hode.continuousOn ?_
  intro s hs
  rw [interior_Ico] at hs
  have hs_mem : s ∈ Ico 0 (riccatiBlowUpTime α H fmax) := Ioo_subset_Ico_self hs
  have hd_within := (ODE.isRiccatiSolOn_iff.mp hode) s hs_mem
  have hd : HasDerivAt (riccatiEnvelope α H fmax)
      (fmax + α * riccatiEnvelope α H fmax s + (H / 2) * (riccatiEnvelope α H fmax s) ^ 2) s :=
    hd_within.hasDerivAt (Ico_mem_nhds hs.1 hs.2)
  rw [hd.deriv]
  have hnn := riccatiEnvelope_nonneg hα hH hfmax hs_mem
  nlinarith

end RiccatiEnvelope

section MaxMissedThrustDuration

/-- Closed-form maximum missed-thrust duration certificate `δτ_max`
(`thm:maximum_missed_thrust_duration`, Eq. `eq:Tmax-real`–`eq:Tmax-complex` with the corrected
`(2 / (H * γ))` factor in Case `(iii)`). -/
noncomputable def maxMissedThrustDuration (α H fmax δ : ℝ) : ℝ :=
  let Δ := riccatiDisc α H fmax
  if 0 < Δ then
    let r₁ := riccatiRootPos α H fmax
    let r₂ := riccatiRootNeg α H fmax
    (2 / (H * (r₁ - r₂))) * Real.log (r₂ * (δ - r₁) / (r₁ * (δ - r₂)))
  else if Δ = 0 then
    δ / ((α / 2) * δ + α ^ 2 / (2 * H))
  else
    let γ := riccatiComplexFreq α H fmax
    let φ := riccatiComplexPhase α H fmax
    (2 / (H * γ)) * (Real.arctan ((δ + α / H) / γ) - φ)

/-- Definitional characterization of `maxMissedThrustDuration`. -/
theorem maxMissedThrustDuration_def (α H fmax δ : ℝ) :
    maxMissedThrustDuration α H fmax δ =
      let Δ := riccatiDisc α H fmax
      if 0 < Δ then
        let r₁ := riccatiRootPos α H fmax
        let r₂ := riccatiRootNeg α H fmax
        (2 / (H * (r₁ - r₂))) * Real.log (r₂ * (δ - r₁) / (r₁ * (δ - r₂)))
      else if Δ = 0 then
        δ / ((α / 2) * δ + α ^ 2 / (2 * H))
      else
        let γ := riccatiComplexFreq α H fmax
        let φ := riccatiComplexPhase α H fmax
        (2 / (H * γ)) * (Real.arctan ((δ + α / H) / γ) - φ) :=
  rfl

/-- Closed-form duration formula in the positive-discriminant regime `0 < riccatiDisc α H fmax`.
-/
theorem maxMissedThrustDuration_of_posDisc {α H fmax δ : ℝ}
    (hΔ : 0 < riccatiDisc α H fmax) :
    maxMissedThrustDuration α H fmax δ =
      (2 / (H * (riccatiRootPos α H fmax - riccatiRootNeg α H fmax))) *
        Real.log (riccatiRootNeg α H fmax * (δ - riccatiRootPos α H fmax) /
          (riccatiRootPos α H fmax * (δ - riccatiRootNeg α H fmax))) := by
  rw [maxMissedThrustDuration_def, ite_eq_left_iff.mpr fun h ↦ (h hΔ).elim]

/-- Closed-form duration formula in the zero-discriminant regime `riccatiDisc α H fmax = 0`. -/
theorem maxMissedThrustDuration_of_zeroDisc {α H fmax δ : ℝ}
    (hΔ : riccatiDisc α H fmax = 0) :
    maxMissedThrustDuration α H fmax δ = δ / ((α / 2) * δ + α ^ 2 / (2 * H)) := by
  rw [maxMissedThrustDuration_def, ite_eq_right_iff.mpr (fun h ↦ by linarith),
    ite_eq_left_iff.mpr fun h ↦ (h hΔ).elim]

/-- Closed-form duration formula in the negative-discriminant regime `riccatiDisc α H fmax < 0`.
-/
theorem maxMissedThrustDuration_of_negDisc {α H fmax δ : ℝ}
    (hΔ : riccatiDisc α H fmax < 0) :
    maxMissedThrustDuration α H fmax δ =
      (2 / (H * riccatiComplexFreq α H fmax)) *
        (Real.arctan ((δ + α / H) / riccatiComplexFreq α H fmax) -
          riccatiComplexPhase α H fmax) := by
  rw [maxMissedThrustDuration_def, ite_eq_right_iff.mpr (fun h ↦ (hΔ.trans h).false.elim),
    ite_eq_right_iff.mpr (fun h ↦ (hΔ.ne h).elim)]

/-- For `0 ≤ α`, `0 < H`, `0 < fmax`, `0 < δ`, the certified duration `maxMissedThrustDuration`
satisfies `0 < δτ_max < riccatiBlowUpTime α H fmax`. -/
theorem maxMissedThrustDuration_pos_lt_blowUpTime {α H fmax δ : ℝ} (hα : 0 ≤ α) (hH : 0 < H)
    (hfmax : 0 < fmax) (hδ : 0 < δ) :
    0 < maxMissedThrustDuration α H fmax δ ∧
      maxMissedThrustDuration α H fmax δ < riccatiBlowUpTime α H fmax := by
  rcases lt_trichotomy (riccatiDisc α H fmax) 0 with hΔ_lt | hΔ_eq | hΔ_gt
  · rw [maxMissedThrustDuration_of_negDisc hΔ_lt, riccatiBlowUpTime_of_negDisc hΔ_lt]
    have hγ := riccatiComplexFreq_pos hH hΔ_lt
    have hφ := riccatiComplexPhase_mem_Ico hα hH hΔ_lt
    have harg_lt : α / (riccatiComplexFreq α H fmax * H) <
        (δ + α / H) / riccatiComplexFreq α H fmax := by
      have heq : α / (riccatiComplexFreq α H fmax * H) =
          (α / H) / riccatiComplexFreq α H fmax := by field_simp [hH.ne', hγ.ne']
      rw [heq]
      exact div_lt_div_of_pos_right (by linarith) hγ
    have hφ_lt : riccatiComplexPhase α H fmax <
        Real.arctan ((δ + α / H) / riccatiComplexFreq α H fmax) := by
      rw [riccatiComplexPhase_def]
      exact Real.arctan_lt_arctan_iff.mpr harg_lt
    have harctan_lt : Real.arctan ((δ + α / H) / riccatiComplexFreq α H fmax) < Real.pi / 2 :=
      Real.arctan_lt_pi_div_two _
    have hc_eq : 2 / (H * riccatiComplexFreq α H fmax) =
        ((H / 2) * riccatiComplexFreq α H fmax)⁻¹ := by
      field_simp [hH.ne', hγ.ne']
    rw [hc_eq, ← div_eq_inv_mul]
    exact ⟨div_pos (sub_pos.mpr hφ_lt) (mul_pos (half_pos hH) hγ),
      div_lt_div_of_pos_right (sub_lt_sub_right harctan_lt _) (mul_pos (half_pos hH) hγ)⟩
  · rw [maxMissedThrustDuration_of_zeroDisc hΔ_eq, riccatiBlowUpTime_of_zeroDisc hΔ_eq]
    have hα_pos := riccatiDisc_zero_pos_alpha hα hH hfmax hΔ_eq
    have hden_pos : 0 < (α / 2) * δ + α ^ 2 / (2 * H) := by positivity
    refine ⟨div_pos hδ hden_pos, ?_⟩
    rw [div_lt_div_iff₀ hden_pos hα_pos]
    nlinarith [div_pos (sq_pos_of_pos hα_pos) (mul_pos two_pos hH)]
  · rw [maxMissedThrustDuration_of_posDisc hΔ_gt, riccatiBlowUpTime_of_posDisc hΔ_gt]
    set r₁ := riccatiRootPos α H fmax
    set r₂ := riccatiRootNeg α H fmax
    set d := Real.sqrt (riccatiDisc α H fmax)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hΔ_gt
    have hroots := riccatiRoots_neg_of_posDisc hα hH hfmax hΔ_gt
    have hr₁ : r₁ < 0 := hroots.2
    have hr₂₁ : r₂ < r₁ := hroots.1
    have hsub_eq : 2 / (H * (r₁ - r₂)) = 1 / d := by
      have h1 := riccatiRoot_sub_eq (α := α) (H := H) (fmax := fmax) hH.ne'
      change (H / 2) * (r₁ - r₂) = d at h1
      have hr_diff : r₁ - r₂ ≠ 0 := (sub_pos.mpr hr₂₁).ne'
      field_simp [hH.ne', hd_pos.ne', hr_diff]
      linarith
    have hden_neg : r₁ * (δ - r₂) < 0 := mul_neg_of_neg_of_pos hr₁ (by linarith)
    have hratio_gt : 1 < r₂ * (δ - r₁) / (r₁ * (δ - r₂)) := by
      rw [one_lt_div_iff]
      exact Or.inr ⟨hden_neg, by nlinarith⟩
    have hratio_lt : r₂ * (δ - r₁) / (r₁ * (δ - r₂)) < r₂ / r₁ := by
      have h1 : (δ - r₁) / (δ - r₂) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have h2 : 0 < r₂ / r₁ := div_pos_of_neg_of_neg (hr₂₁.trans hr₁) hr₁
      have hδr₂ : δ - r₂ ≠ 0 := by linarith
      have heq : r₂ * (δ - r₁) / (r₁ * (δ - r₂)) = (r₂ / r₁) * ((δ - r₁) / (δ - r₂)) := by
        field_simp [hr₁.ne, hδr₂]
      rw [heq]
      nlinarith
    rw [hsub_eq, one_div_mul_eq_div]
    exact ⟨div_pos (Real.log_pos hratio_gt) hd_pos,
      div_lt_div_of_pos_right (Real.log_lt_log (lt_trans one_pos hratio_gt) hratio_lt) hd_pos⟩

/-- Inversion identity (`thm:maximum_missed_thrust_duration`): evaluating the scalar Riccati
envelope at `maxMissedThrustDuration α H fmax δ` recovers `δ`. -/
theorem riccatiEnvelope_maxMissedThrustDuration {α H fmax δ : ℝ} (hα : 0 ≤ α) (hH : 0 < H)
    (hfmax : 0 < fmax) (hδ : 0 < δ) :
    riccatiEnvelope α H fmax (maxMissedThrustDuration α H fmax δ) = δ := by
  rcases lt_trichotomy (riccatiDisc α H fmax) 0 with hΔ_lt | hΔ_eq | hΔ_gt
  · rw [riccatiEnvelope_of_negDisc hΔ_lt, maxMissedThrustDuration_of_negDisc hΔ_lt]
    have hγ := riccatiComplexFreq_pos hH hΔ_lt
    have harg : (H / 2) * riccatiComplexFreq α H fmax *
        ((2 / (H * riccatiComplexFreq α H fmax)) *
          (Real.arctan ((δ + α / H) / riccatiComplexFreq α H fmax) -
            riccatiComplexPhase α H fmax)) + riccatiComplexPhase α H fmax =
        Real.arctan ((δ + α / H) / riccatiComplexFreq α H fmax) := by
      field_simp [hH.ne', hγ.ne']
      ring
    rw [harg, Real.tan_arctan]
    field_simp [hH.ne', hγ.ne']
    ring
  · rw [riccatiEnvelope_of_zeroDisc hΔ_eq, maxMissedThrustDuration_of_zeroDisc hΔ_eq]
    have hα_pos := riccatiDisc_zero_pos_alpha hα hH hfmax hΔ_eq
    have hden_pos : 0 < (α / 2) * δ + α ^ 2 / (2 * H) := by positivity
    field_simp [hH.ne', hα_pos.ne', hden_pos.ne']
    ring
  · rw [riccatiEnvelope_of_posDisc hΔ_gt, maxMissedThrustDuration_of_posDisc hΔ_gt]
    set r₁ := riccatiRootPos α H fmax
    set r₂ := riccatiRootNeg α H fmax
    have hroots := riccatiRoots_neg_of_posDisc hα hH hfmax hΔ_gt
    have hr₂₁ : r₂ < r₁ := hroots.1
    have hr₁ : r₁ < 0 := hroots.2
    have hr₂ : r₂ < 0 := hr₂₁.trans hr₁
    have hdiff : r₁ - r₂ ≠ 0 := (sub_pos.mpr hr₂₁).ne'
    have harg_eq : (H / 2) * (r₁ - r₂) * ((2 / (H * (r₁ - r₂))) *
        Real.log (r₂ * (δ - r₁) / (r₁ * (δ - r₂)))) =
        Real.log (r₂ * (δ - r₁) / (r₁ * (δ - r₂))) := by
      field_simp [hH.ne', hdiff]
    have hratio_pos : 0 < r₂ * (δ - r₁) / (r₁ * (δ - r₂)) :=
      div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hr₂ (by linarith))
        (mul_neg_of_neg_of_pos hr₁ (by linarith))
    rw [harg_eq, Real.exp_log hratio_pos]
    have hδr₂ : δ - r₂ ≠ 0 := by linarith
    have hden_ne : 1 - (r₁ / r₂) * (r₂ * (δ - r₁) / (r₁ * (δ - r₂))) ≠ 0 := by
      have heq : 1 - (r₁ / r₂) * (r₂ * (δ - r₁) / (r₁ * (δ - r₂))) = (r₁ - r₂) / (δ - r₂) := by
        field_simp [hr₁.ne, hr₂.ne, hδr₂]
        ring
      rw [heq]
      exact div_ne_zero hdiff hδr₂
    field_simp [hr₁.ne, hr₂.ne, hδr₂, hdiff]
    ring

/-- Uniqueness on `[0, riccatiBlowUpTime α H fmax)`: `maxMissedThrustDuration α H fmax δ` is the
unique `τ > 0` below blow-up achieving `riccatiEnvelope α H fmax τ = δ`. -/
theorem existsUnique_riccatiEnvelope_eq {α H fmax δ : ℝ} (hα : 0 ≤ α) (hH : 0 < H)
    (hfmax : 0 < fmax) (hδ : 0 < δ) :
    ∃! τ : ℝ, 0 < τ ∧ τ < riccatiBlowUpTime α H fmax ∧ riccatiEnvelope α H fmax τ = δ := by
  refine ⟨maxMissedThrustDuration α H fmax δ,
    ⟨(maxMissedThrustDuration_pos_lt_blowUpTime hα hH hfmax hδ).1,
     (maxMissedThrustDuration_pos_lt_blowUpTime hα hH hfmax hδ).2,
     riccatiEnvelope_maxMissedThrustDuration hα hH hfmax hδ⟩, ?_⟩
  rintro τ ⟨hτ0, hτbu, hτeq⟩
  have hmono := strictMonoOn_riccatiEnvelope hα hH hfmax
  have hm := maxMissedThrustDuration_pos_lt_blowUpTime hα hH hfmax hδ
  exact hmono.injOn ⟨hτ0.le, hτbu⟩ ⟨hm.1.le, hm.2⟩
    (hτeq.trans (riccatiEnvelope_maxMissedThrustDuration hα hH hfmax hδ).symm)

end MaxMissedThrustDuration

section SensitivityAndMonotonicity

/-- **§5.6 strict monotonicity in safe radius `δ`**: for fixed `α, H, fmax`, larger `δ` gives
strictly larger certified duration `maxMissedThrustDuration α H fmax δ`. -/
theorem maxMissedThrustDuration_strictMono_delta {α H fmax δ₁ δ₂ : ℝ} (hα : 0 ≤ α)
    (hH : 0 < H) (hfmax : 0 < fmax) (hδ₁ : 0 < δ₁) (h₁₂ : δ₁ < δ₂) :
    maxMissedThrustDuration α H fmax δ₁ < maxMissedThrustDuration α H fmax δ₂ := by
  have hm₁ := maxMissedThrustDuration_pos_lt_blowUpTime hα hH hfmax hδ₁
  have hm₂ := maxMissedThrustDuration_pos_lt_blowUpTime hα hH hfmax (hδ₁.trans h₁₂)
  have hmono := strictMonoOn_riccatiEnvelope hα hH hfmax
  by_contra! hle
  have hval := hmono.monotoneOn ⟨hm₂.1.le, hm₂.2⟩ ⟨hm₁.1.le, hm₁.2⟩ hle
  rw [riccatiEnvelope_maxMissedThrustDuration hα hH hfmax (hδ₁.trans h₁₂),
    riccatiEnvelope_maxMissedThrustDuration hα hH hfmax hδ₁] at hval
  linarith

/-- **§5.6 anti-monotonicity in maximum forcing `fmax`**: larger worst-case forcing `fmax`
yields smaller or equal certified duration `maxMissedThrustDuration`. -/
theorem maxMissedThrustDuration_anti_fmax {α H fmax₁ fmax₂ δ : ℝ} (hα : 0 ≤ α) (hH : 0 < H)
    (hf₁ : 0 < fmax₁) (hf₁₂ : fmax₁ ≤ fmax₂) (hδ : 0 < δ) :
    maxMissedThrustDuration α H fmax₂ δ ≤ maxMissedThrustDuration α H fmax₁ δ := by
  have hf₂ : 0 < fmax₂ := hf₁.trans_le hf₁₂
  have hm₁ := maxMissedThrustDuration_pos_lt_blowUpTime hα hH hf₁ hδ
  have hm₂ := maxMissedThrustDuration_pos_lt_blowUpTime hα hH hf₂ hδ
  set T₁ := maxMissedThrustDuration α H fmax₁ δ
  set T₂ := maxMissedThrustDuration α H fmax₂ δ
  by_contra! hlt
  have hσ : (Real.sqrt H) ^ 2 = H := Real.sq_sqrt hH.le
  have hode₁ := (riccatiEnvelope_solves_ode hα hH hf₁).mono (Icc_subset_Ico_right hm₁.2)
  have hode₂ := (riccatiEnvelope_solves_ode hα hH hf₂).mono
    (Icc_subset_Ico_right (hlt.trans hm₂.2))
  have hcmp : riccatiEnvelope α H fmax₁ T₁ ≤ riccatiEnvelope α H fmax₂ T₁ := by
    refine ODE.riccati_comparison_le_const (σ := Real.sqrt H) (κ := -α) hm₁.1.le ?_ ?_
      continuousOn_const ?_ (fun _ _ ↦ hf₁₂) (right_mem_Icc.mpr hm₁.1.le)
    · simpa [neg_neg, hσ] using hode₁
    · simpa [neg_neg, hσ] using hode₂
    · rw [riccatiEnvelope_zero hH, riccatiEnvelope_zero hH]
  have hstrict := (strictMonoOn_riccatiEnvelope hα hH hf₂) ⟨hm₁.1.le, hlt.trans hm₂.2⟩
    ⟨hm₂.1.le, hm₂.2⟩ hlt
  rw [riccatiEnvelope_maxMissedThrustDuration hα hH hf₁ hδ] at hcmp
  rw [riccatiEnvelope_maxMissedThrustDuration hα hH hf₂ hδ] at hstrict
  linarith

/-- **§5.6 strict anti-monotonicity in maximum forcing `fmax`**: strictly larger forcing `fmax`
strictly shrinks `maxMissedThrustDuration`. -/
theorem maxMissedThrustDuration_strictAnti_fmax {α H fmax₁ fmax₂ δ : ℝ} (hα : 0 ≤ α)
    (hH : 0 < H) (hf₁ : 0 < fmax₁) (hf₁₂ : fmax₁ < fmax₂) (hδ : 0 < δ) :
    maxMissedThrustDuration α H fmax₂ δ < maxMissedThrustDuration α H fmax₁ δ := by
  have hle := maxMissedThrustDuration_anti_fmax hα hH hf₁ hf₁₂.le hδ
  refine lt_of_le_of_ne hle ?_
  intro heq
  set T₁ := maxMissedThrustDuration α H fmax₁ δ
  have hm₁ := maxMissedThrustDuration_pos_lt_blowUpTime hα hH hf₁ hδ
  have hf₂ : 0 < fmax₂ := hf₁.trans hf₁₂
  have hm₂ := maxMissedThrustDuration_pos_lt_blowUpTime hα hH hf₂ hδ
  have hσ : (Real.sqrt H) ^ 2 = H := Real.sq_sqrt hH.le
  have hode₁ := (riccatiEnvelope_solves_ode hα hH hf₁).mono (Icc_subset_Ico_right hm₁.2)
  have hT₁_lt : T₁ < riccatiBlowUpTime α H fmax₂ := by rw [← heq]; exact hm₂.2
  have hode₂ := (riccatiEnvelope_solves_ode hα hH hf₂).mono (Icc_subset_Ico_right hT₁_lt)
  have hlt : riccatiEnvelope α H fmax₁ T₁ < riccatiEnvelope α H fmax₂ T₁ := by
    refine ODE.riccati_comparison_lt_of_forcing_lt (σ := Real.sqrt H) (κ := -α) hm₁.1.le ?_ ?_
      continuousOn_const continuousOn_const ?_ (fun _ _ ↦ hf₁₂.le)
      (right_mem_Icc.mpr hm₁.1.le) ⟨le_rfl, hm₁.1⟩ hf₁₂
    · simpa [neg_neg, hσ] using hode₁
    · simpa [neg_neg, hσ] using hode₂
    · rw [riccatiEnvelope_zero hH, riccatiEnvelope_zero hH]
  rw [riccatiEnvelope_maxMissedThrustDuration hα hH hf₁ hδ, ← heq,
    riccatiEnvelope_maxMissedThrustDuration hα hH hf₂ hδ] at hlt
  exact lt_irrefl δ hlt

/-- Monotonicity of `safeRadius ε α H fmin` with respect to the tolerance parameter `ε > 0`. -/
theorem safeRadius_mono_eps {ε₁ ε₂ α H fmin : ℝ} (hε₁ : 0 < ε₁) (h₁₂ : ε₁ ≤ ε₂)
    (hα : 0 ≤ α) (hH : 0 < H) (hfmin : 0 < fmin) :
    safeRadius ε₁ α H fmin ≤ safeRadius ε₂ α H fmin := by
  have hε₂ : 0 < ε₂ := hε₁.trans_le h₁₂
  set δ₁ := safeRadius ε₁ α H fmin
  set δ₂ := safeRadius ε₂ α H fmin
  have hδ₁_pos : 0 < δ₁ := safeRadius_pos hε₁ hα hH hfmin
  have hδ₂_pos : 0 < δ₂ := safeRadius_pos hε₂ hα hH hfmin
  have hq₁ : (H / 2) * δ₁ ^ 2 + ε₁ * α * δ₁ - ε₁ * fmin = 0 :=
    safeRadius_quad_eq hε₁ hα hH hfmin
  have hq₂ : (H / 2) * δ₂ ^ 2 + ε₂ * α * δ₂ - ε₂ * fmin = 0 :=
    safeRadius_quad_eq hε₂ hα hH hfmin
  by_contra! hlt
  have hfmin_lt₁ : α * δ₁ < fmin := by
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · simpa using hfmin
    · rw [← lt_div_iff₀' hα_pos]
      change safeRadius ε₁ α H fmin < fmin / α
      rw [safeRadius_eq_hat (α := α) hε₁ hH hfmin]
      exact safeRadiusHat_lt_div hε₁ hα_pos hH hfmin
  have hlhs : (H / 2) * δ₂ ^ 2 + ε₂ * α * δ₂ - ε₂ * fmin <
      (H / 2) * δ₁ ^ 2 + ε₂ * α * δ₁ - ε₂ * fmin := by
    have hsq_lt : δ₂ ^ 2 < δ₁ ^ 2 := by nlinarith [hδ₁_pos, hδ₂_pos, hlt]
    have hlin_le : ε₂ * α * δ₂ ≤ ε₂ * α * δ₁ :=
      mul_le_mul_of_nonneg_left hlt.le (mul_nonneg hε₂.le hα)
    have hquad_lt : (H / 2) * δ₂ ^ 2 < (H / 2) * δ₁ ^ 2 :=
      mul_lt_mul_of_pos_left hsq_lt (half_pos hH)
    linarith
  have hε_le : (H / 2) * δ₁ ^ 2 + ε₂ * α * δ₁ - ε₂ * fmin ≤
      (H / 2) * δ₁ ^ 2 + ε₁ * α * δ₁ - ε₁ * fmin := by
    have : (ε₂ - ε₁) * (α * δ₁ - fmin) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁₂) (sub_nonpos.mpr hfmin_lt₁.le)
    linarith
  linarith

/-- **§5.6 monotonicity in tolerance `ε`**: larger relative tolerance `ε` yields larger or equal
certified missed-thrust duration `maxMissedThrustDuration α H fmax (safeRadius ε α H fmin)`. -/
theorem maxMissedThrustDuration_mono_eps {ε₁ ε₂ α H fmin fmax : ℝ} (hε₁ : 0 < ε₁)
    (h₁₂ : ε₁ ≤ ε₂) (hα : 0 ≤ α) (hH : 0 < H) (hfmin : 0 < fmin) (hfmax : 0 < fmax) :
    maxMissedThrustDuration α H fmax (safeRadius ε₁ α H fmin) ≤
      maxMissedThrustDuration α H fmax (safeRadius ε₂ α H fmin) := by
  have hmono := safeRadius_mono_eps hε₁ h₁₂ hα hH hfmin
  rcases eq_or_lt_of_le hmono with heq | hlt
  · rw [heq]
  · exact (maxMissedThrustDuration_strictMono_delta hα hH hfmax
      (safeRadius_pos hε₁ hα hH hfmin) hlt).le

/-- **§5.6 control-saturation upper bound**: for `α > 0`, the certified duration at
`safeRadius ε α H fmin` is strictly bounded above by the control-saturation duration
`maxMissedThrustDuration α H fmax (fmin / α)`. -/
theorem maxMissedThrustDuration_lt_controlLimit {ε α H fmin fmax : ℝ} (hε : 0 < ε)
    (hα : 0 < α) (hH : 0 < H) (hfmin : 0 < fmin) (hfmax : 0 < fmax) :
    maxMissedThrustDuration α H fmax (safeRadius ε α H fmin) <
      maxMissedThrustDuration α H fmax (fmin / α) := by
  refine maxMissedThrustDuration_strictMono_delta hα.le hH hfmax
    (safeRadius_pos hε hα.le hH hfmin) ?_
  rw [safeRadius_eq_hat hε hH hfmin]
  exact safeRadiusHat_lt_div hε hα hH hfmin

end SensitivityAndMonotonicity

end Papers.arxiv_2512_18984
