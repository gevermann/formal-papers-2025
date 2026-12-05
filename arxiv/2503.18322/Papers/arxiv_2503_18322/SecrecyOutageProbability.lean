module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osamah S. Badarneh, Hugerles S. Silva,
   Meysam Ghanbari, Yazan H. Al-Badarneh, Tamer M. Khattab, Mazen O. Hasna, Khalid A. Qaraqe,
   "Secrecy Analysis of Pinching-Antenna Systems", arXiv:2503.18322 (v2),
   https://arxiv.org/abs/2503.18322. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18322.SystemModel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Secrecy Outage Probability for Pinching-Antenna Wiretap Systems

This module formalizes Section III.C of Badarneh et al.,
*Secrecy Analysis of Pinching-Antenna Systems* (`arXiv:2503.18322v2`),
covering the secrecy outage probability (SOP) under a passive eavesdropper, its
support reduction, its boundary regimes, its repaired interior closed-form
expression, and explicit counterexamples refuting the raw printed formula in
equation (19) (`\label{sop3}`).

## Main declarations

* `Papers.«arxiv-2503.18322».sopThreshold`, `sopAffine`: target secrecy rate
  threshold `Ψ = exp(R_s)` and affine SNR transformation `γ_E ↦ Ψ γ_E + Ψ - 1`.
* `Papers.«arxiv-2503.18322».secrecyOutageProb`, `secrecyOutageProb_nonneg`,
  `secrecyOutageProb_le_one`, `secrecyOutageProb_eq_setIntegral_Ioo`,
  `secrecyOutageProb_eq_setIntegral_y`: secrecy outage probability definition,
  probability bounds, support restriction to `(snrMin_E, snrMax_E)`, and smooth
  longitudinal integral representation.
* `Papers.«arxiv-2503.18322».secrecyOutageProb_eq_zero_of_upper_le_snrMin`,
  `secrecyOutageProb_eq_one_of_snrMax_le_lower`,
  `secrecyOutageProb_eq_one_sub_integral_of_interior`: exact evaluation in the
  low-eavesdropper, high-eavesdropper, and interior support regimes.
* `Papers.«arxiv-2503.18322».paperRawSopEq19`,
  `secrecyOutageProb_add_paperRawSopEq19_of_interior`,
  `errata_sop_formula_counterexample_interior`,
  `errata_sop_formula_counterexample_high_eve`: formalization of the printed
  closed-form expression and explicit parameter counterexamples demonstrating
  both the sign/complement error in the interior regime and the support-clipping
  failure in the high-eavesdropper regime.

## Source correspondence

* `PinchingSecrecy.tex`, Section III.C, equations (16)–(19) (`\label{sop}`,
  `\label{sop1}`, `\label{sop2}`, `\label{sop3}`). See `README.md`
  (`## Formalization Notes`) for details on the repaired equations (18)–(19).
-/

public section

namespace Papers.arxiv_2503_18322

open MeasureTheory Real

/-! ### 1. Secrecy Rate Threshold and Affine SNR Transformation -/

/-- Secrecy rate SNR threshold `Ψ = exp(R_s)` (`PinchingSecrecy.tex`, Section III.C). -/
noncomputable def sopThreshold (R_s : ℝ) : ℝ :=
  Real.exp R_s

/-- Affine SNR threshold map `γ_E ↦ Ψ γ_E + Ψ - 1` (`PinchingSecrecy.tex`, eq. (16)). -/
def sopAffine (Ψ γ_E : ℝ) : ℝ :=
  Ψ * γ_E + Ψ - 1

theorem sopThreshold_def (R_s : ℝ) : sopThreshold R_s = Real.exp R_s := by
  simp [sopThreshold]

theorem sopAffine_def (Ψ γ_E : ℝ) : sopAffine Ψ γ_E = Ψ * γ_E + Ψ - 1 := by
  simp [sopAffine]

theorem sopThreshold_pos (R_s : ℝ) : 0 < sopThreshold R_s :=
  Real.exp_pos R_s

theorem one_le_sopThreshold {R_s : ℝ} (hR : 0 ≤ R_s) : 1 ≤ sopThreshold R_s :=
  Real.one_le_exp hR

@[simp]
theorem sopThreshold_zero : sopThreshold 0 = 1 :=
  Real.exp_zero

@[simp]
theorem sopAffine_one (γ_E : ℝ) : sopAffine 1 γ_E = γ_E := by
  simp [sopAffine]

theorem monotone_sopAffine {Ψ : ℝ} (hΨ : 0 ≤ Ψ) : Monotone (sopAffine Ψ) := by
  intro γ₁ γ₂ hle
  simp only [sopAffine]
  nlinarith

theorem strictMono_sopAffine {Ψ : ℝ} (hΨ : 0 < Ψ) : StrictMono (sopAffine Ψ) := by
  intro γ₁ γ₂ hlt
  simp only [sopAffine]
  nlinarith

theorem sopAffine_pos {Ψ γ_E : ℝ} (hΨ : 1 ≤ Ψ) (hγ : 0 < γ_E) : 0 < sopAffine Ψ γ_E := by
  simp only [sopAffine]
  nlinarith

theorem sopAffine_mem_Icc_of_endpoints {Ψ γLo γHi γMin γMax γ_E : ℝ} (hΨ : 0 ≤ Ψ)
    (hγ : γ_E ∈ Set.Icc γLo γHi)
    (hlo : γMin ≤ sopAffine Ψ γLo) (hup : sopAffine Ψ γHi ≤ γMax) :
    sopAffine Ψ γ_E ∈ Set.Icc γMin γMax :=
  ⟨le_trans hlo (monotone_sopAffine hΨ hγ.1), le_trans (monotone_sopAffine hΨ hγ.2) hup⟩

/-! ### 2. Secrecy Outage Probability Definition, Bounds, and Support Reduction -/

/-- Secrecy outage probability `P^{SOP} = ∫₀^∞ F_{Γ_M}(Ψ γ_E + Ψ - 1) f_{Γ_E}(γ_E) dγ_E`
(`PinchingSecrecy.tex`, eq. (16), `\label{sop}`). -/
noncomputable def secrecyOutageProb (η γBar_M γBar_E h D_yM D_yE R_s : ℝ) : ℝ :=
  let Ψ := sopThreshold R_s
  ∫ γ_E in Set.Ioi 0,
    snrCdf η γBar_M h D_yM (sopAffine Ψ γ_E) * snrPdf η γBar_E h D_yE γ_E

theorem secrecyOutageProb_def (η γBar_M γBar_E h D_yM D_yE R_s : ℝ) :
    secrecyOutageProb η γBar_M γBar_E h D_yM D_yE R_s =
      ∫ γ_E in Set.Ioi 0,
        snrCdf η γBar_M h D_yM (sopAffine (sopThreshold R_s) γ_E) *
          snrPdf η γBar_E h D_yE γ_E := by
  simp [secrecyOutageProb]

/-- Nonnegativity `0 ≤ P^{SOP}` of the secrecy outage probability. -/
theorem secrecyOutageProb_nonneg {η γBar_M γBar_E h D_yM D_yE : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hγE : 0 < γBar_E)
    (hh : 0 < h) (hDM : 0 < D_yM) (hDE : 0 < D_yE) (R_s : ℝ) :
    0 ≤ secrecyOutageProb η γBar_M γBar_E h D_yM D_yE R_s := by
  rw [secrecyOutageProb_def]
  refine integral_nonneg fun γ_E ↦ ?_
  exact mul_nonneg
    (snrCdf_nonneg hη hγM hh hDM (sopAffine (sopThreshold R_s) γ_E))
    (snrPdf_nonneg (h := h) hη hγE hDE γ_E)

/-- Upper probability bound `P^{SOP} ≤ 1` of the secrecy outage probability. -/
theorem secrecyOutageProb_le_one {η γBar_M γBar_E h D_yM D_yE : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hγE : 0 < γBar_E)
    (hh : 0 < h) (hDM : 0 < D_yM) (hDE : 0 < D_yE) (R_s : ℝ) :
    secrecyOutageProb η γBar_M γBar_E h D_yM D_yE R_s ≤ 1 := by
  rw [secrecyOutageProb_def]
  have hint_pdf : IntegrableOn (snrPdf η γBar_E h D_yE) (Set.Ioi 0) :=
    integrableOn_Ioi_snrPdf hη hγE hh hDE
  have hmeas_cdf : Measurable (fun γ_E : ℝ ↦
      snrCdf η γBar_M h D_yM (sopAffine (sopThreshold R_s) γ_E)) :=
    (monotone_snrCdf hη hγM hh hDM).measurable.comp
      (monotone_sopAffine (sopThreshold_pos R_s).le).measurable
  have hint_prod : IntegrableOn
      (fun γ_E ↦ snrCdf η γBar_M h D_yM (sopAffine (sopThreshold R_s) γ_E) *
        snrPdf η γBar_E h D_yE γ_E) (Set.Ioi 0) := by
    refine hint_pdf.mono'
      (hmeas_cdf.mul (measurable_snrPdf η γBar_E h D_yE)).aestronglyMeasurable ?_
    filter_upwards with γ_E
    have hc0 := snrCdf_nonneg hη hγM hh hDM (sopAffine (sopThreshold R_s) γ_E)
    have hc1 := snrCdf_le_one (η := η) (γBar := γBar_M) (h := h) hDM
      (sopAffine (sopThreshold R_s) γ_E)
    have hp0 := snrPdf_nonneg (h := h) hη hγE hDE γ_E
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc0 hp0)]
    exact mul_le_of_le_one_left hp0 hc1
  calc
    ∫ γ_E in Set.Ioi 0,
        snrCdf η γBar_M h D_yM (sopAffine (sopThreshold R_s) γ_E) *
          snrPdf η γBar_E h D_yE γ_E
      ≤ ∫ γ_E in Set.Ioi 0, snrPdf η γBar_E h D_yE γ_E := by
        refine setIntegral_mono_on hint_prod hint_pdf measurableSet_Ioi fun γ_E _ ↦ ?_
        exact mul_le_of_le_one_left (snrPdf_nonneg (h := h) hη hγE hDE γ_E)
          (snrCdf_le_one hDM (sopAffine (sopThreshold R_s) γ_E))
    _ = 1 := integral_snrPdf_eq_one hη hγE hh hDE

/-- Restriction of the SOP integral from `(0, ∞)` to the eavesdropper SNR support
`(snrMin_E, snrMax_E)` (`PinchingSecrecy.tex`, eq. (17), `\label{sop1}`). -/
theorem secrecyOutageProb_eq_setIntegral_Ioo {η γBar_M γBar_E h D_yM D_yE : ℝ}
    (hη : 0 < η) (hγE : 0 < γBar_E) (hh : 0 < h) (R_s : ℝ) :
    secrecyOutageProb η γBar_M γBar_E h D_yM D_yE R_s =
      ∫ γ_E in Set.Ioo (snrMin η γBar_E h D_yE) (snrMax η γBar_E h),
        snrCdf η γBar_M h D_yM (sopAffine (sopThreshold R_s) γ_E) *
          snrPdf η γBar_E h D_yE γ_E := by
  rw [secrecyOutageProb_def]
  exact setIntegral_Ioi_mul_snrPdf (D_y := D_yE) hη hγE hh
    (fun γ_E ↦ snrCdf η γBar_M h D_yM (sopAffine (sopThreshold R_s) γ_E))

/-- Smooth longitudinal coordinate representation of `secrecyOutageProb` over
`y_E ∈ (0, D_{y_E} / 2)`. -/
theorem secrecyOutageProb_eq_setIntegral_y {η γBar_M γBar_E h D_yM D_yE : ℝ}
    (hη : 0 < η) (hγE : 0 < γBar_E) (hh : 0 < h) (hDE : 0 < D_yE) (R_s : ℝ) :
    secrecyOutageProb η γBar_M γBar_E h D_yM D_yE R_s =
      (2 / D_yE) * ∫ y_E in Set.Ioo 0 (D_yE / 2),
        snrCdf η γBar_M h D_yM (sopAffine (sopThreshold R_s) (alignedSnr η γBar_E h y_E)) := by
  rw [secrecyOutageProb_eq_setIntegral_Ioo hη hγE hh R_s]
  exact setIntegral_Ioo_mul_snrPdf hη hγE hh hDE
    (fun γ_E ↦ snrCdf η γBar_M h D_yM (sopAffine (sopThreshold R_s) γ_E))

/-! ### 3. Boundary Regimes and Repaired Interior Closed-Form Formula -/

/-- Low-eavesdropper boundary regime: if `Ψ · snrMax_E + Ψ - 1 ≤ snrMin_M`, then
`F_{Γ_M}(Ψ γ_E + Ψ - 1) = 0` throughout `(snrMin_E, snrMax_E)` and `P^{SOP} = 0`. -/
theorem secrecyOutageProb_eq_zero_of_upper_le_snrMin {η γBar_M γBar_E h D_yM D_yE R_s : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hγE : 0 < γBar_E) (hh : 0 < h) (hDM : 0 < D_yM)
    (hR : 0 ≤ R_s)
    (hup : sopAffine (sopThreshold R_s) (snrMax η γBar_E h) ≤ snrMin η γBar_M h D_yM) :
    secrecyOutageProb η γBar_M γBar_E h D_yM D_yE R_s = 0 := by
  rw [secrecyOutageProb_eq_setIntegral_Ioo hη hγE hh R_s]
  have hΨ : 0 ≤ sopThreshold R_s := le_trans zero_le_one (one_le_sopThreshold hR)
  have hzero : ∫ γ_E in Set.Ioo (snrMin η γBar_E h D_yE) (snrMax η γBar_E h),
      snrCdf η γBar_M h D_yM (sopAffine (sopThreshold R_s) γ_E) *
        snrPdf η γBar_E h D_yE γ_E =
      ∫ _ in Set.Ioo (snrMin η γBar_E h D_yE) (snrMax η γBar_E h), (0 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun γ_E hγ ↦ ?_
    have hle : sopAffine (sopThreshold R_s) γ_E ≤ snrMin η γBar_M h D_yM :=
      le_trans (monotone_sopAffine hΨ hγ.2.le) hup
    rw [snrCdf_of_le_snrMin hη hγM hh hDM hle, zero_mul]
  rw [hzero, integral_zero]

/-- High-eavesdropper boundary regime: if `snrMax_M ≤ Ψ · snrMin_E + Ψ - 1`, then
`F_{Γ_M}(Ψ γ_E + Ψ - 1) = 1` throughout `(snrMin_E, snrMax_E)` and `P^{SOP} = 1`. -/
theorem secrecyOutageProb_eq_one_of_snrMax_le_lower {η γBar_M γBar_E h D_yM D_yE R_s : ℝ}
    (hη : 0 < η) (hγE : 0 < γBar_E) (hh : 0 < h) (hDE : 0 < D_yE)
    (hR : 0 ≤ R_s)
    (hlo : snrMax η γBar_M h ≤ sopAffine (sopThreshold R_s) (snrMin η γBar_E h D_yE)) :
    secrecyOutageProb η γBar_M γBar_E h D_yM D_yE R_s = 1 := by
  rw [secrecyOutageProb_eq_setIntegral_Ioo hη hγE hh R_s]
  have hΨ : 0 ≤ sopThreshold R_s := le_trans zero_le_one (one_le_sopThreshold hR)
  have hone : ∫ γ_E in Set.Ioo (snrMin η γBar_E h D_yE) (snrMax η γBar_E h),
      snrCdf η γBar_M h D_yM (sopAffine (sopThreshold R_s) γ_E) *
        snrPdf η γBar_E h D_yE γ_E =
      ∫ γ_E in Set.Ioo (snrMin η γBar_E h D_yE) (snrMax η γBar_E h),
        (1 : ℝ) * snrPdf η γBar_E h D_yE γ_E := by
    refine setIntegral_congr_fun measurableSet_Ioo fun γ_E hγ ↦ ?_
    have hge : snrMax η γBar_M h ≤ sopAffine (sopThreshold R_s) γ_E :=
      le_trans hlo (monotone_sopAffine hΨ hγ.1.le)
    rw [snrCdf_of_ge_snrMax hge]
  rw [hone, ← setIntegral_Ioi_mul_snrPdf (D_y := D_yE) hη hγE hh (fun _ ↦ (1 : ℝ))]
  simpa only [one_mul] using integral_snrPdf_eq_one hη hγE hh hDE

/-- Repaired interior closed-form formula for `P^{SOP}` when
`sopAffine Ψ γ_E ∈ [snrMin_M, snrMax_M]` across `[snrMin_E, snrMax_E]`
(repairing `PinchingSecrecy.tex`, eqs. (18)–(19), `\label{sop2}`, `\label{sop3}`). -/
theorem secrecyOutageProb_eq_one_sub_integral_of_interior {η γBar_M γBar_E h D_yM D_yE R_s : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hγE : 0 < γBar_E) (hh : 0 < h)
    (hDM : 0 < D_yM) (hDE : 0 < D_yE) (hR : 0 ≤ R_s)
    (hlo : snrMin η γBar_M h D_yM ≤ sopAffine (sopThreshold R_s) (snrMin η γBar_E h D_yE))
    (hup : sopAffine (sopThreshold R_s) (snrMax η γBar_E h) ≤ snrMax η γBar_M h) :
    secrecyOutageProb η γBar_M γBar_E h D_yM D_yE R_s =
      1 - (2 * η * γBar_E / (D_yM * D_yE)) *
        ∫ γ_E in Set.Ioo (snrMin η γBar_E h D_yE) (snrMax η γBar_E h),
          Real.sqrt (η * γBar_M / sopAffine (sopThreshold R_s) γ_E - h ^ 2) /
            (γ_E ^ 2 * Real.sqrt (η * γBar_E / γ_E - h ^ 2)) := by
  rw [secrecyOutageProb_eq_setIntegral_Ioo hη hγE hh R_s]
  let I_E := Set.Ioo (snrMin η γBar_E h D_yE) (snrMax η γBar_E h)
  let Ψ := sopThreshold R_s
  have hΨ : 0 ≤ Ψ := le_trans zero_le_one (one_le_sopThreshold hR)
  let rem : ℝ → ℝ := fun γ_E ↦
    ((2 / D_yM) * Real.sqrt (η * γBar_M / sopAffine Ψ γ_E - h ^ 2)) *
      snrPdf η γBar_E h D_yE γ_E
  have hpoint : ∀ γ_E ∈ I_E,
      snrCdf η γBar_M h D_yM (sopAffine Ψ γ_E) * snrPdf η γBar_E h D_yE γ_E =
        snrPdf η γBar_E h D_yE γ_E - rem γ_E := by
    intro γ_E hγ
    have hmemM := sopAffine_mem_Icc_of_endpoints hΨ ⟨hγ.1.le, hγ.2.le⟩ hlo hup
    rw [snrCdf_of_mem_Icc hη hγM hh hDM hmemM.1 hmemM.2]
    dsimp [rem]
    ring
  have hint_pdf : IntegrableOn (snrPdf η γBar_E h D_yE) I_E :=
    integrableOn_Ioo_snrPdf hη hγE hh hDE
  have hint_rem : IntegrableOn rem I_E := by
    have hmeas_fac : Measurable
        (fun γ_E : ℝ ↦ (2 / D_yM) * Real.sqrt (η * γBar_M / sopAffine Ψ γ_E - h ^ 2)) := by
      unfold sopAffine
      fun_prop
    refine hint_pdf.mono'
      (hmeas_fac.mul (measurable_snrPdf η γBar_E h D_yE)).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with γ_E hγ
    have hmemM := sopAffine_mem_Icc_of_endpoints hΨ ⟨hγ.1.le, hγ.2.le⟩ hlo hup
    have haff_pos : 0 < sopAffine Ψ γ_E := lt_of_lt_of_le (snrMin_pos hη hγM hh) hmemM.1
    have hrad_le : η * γBar_M / sopAffine Ψ γ_E - h ^ 2 ≤ (D_yM / 2) ^ 2 := by
      have hmin_le : η * γBar_M / sopAffine Ψ γ_E ≤ h ^ 2 + D_yM ^ 2 / 4 := by
        rw [div_le_iff₀ haff_pos]
        have h1 := hmemM.1
        rw [snrMin_def, div_le_iff₀ (by positivity : 0 < h ^ 2 + D_yM ^ 2 / 4)] at h1
        linarith
      linarith
    have hsqrt_le : Real.sqrt (η * γBar_M / sopAffine Ψ γ_E - h ^ 2) ≤ D_yM / 2 := by
      calc
        Real.sqrt (η * γBar_M / sopAffine Ψ γ_E - h ^ 2)
          ≤ Real.sqrt ((D_yM / 2) ^ 2) := Real.sqrt_le_sqrt hrad_le
        _ = D_yM / 2 := Real.sqrt_sq (by positivity)
    have hfac_nonneg : 0 ≤ (2 / D_yM) * Real.sqrt (η * γBar_M / sopAffine Ψ γ_E - h ^ 2) := by
      positivity
    have hfac_le_one : (2 / D_yM) * Real.sqrt (η * γBar_M / sopAffine Ψ γ_E - h ^ 2) ≤ 1 := by
      calc
        (2 / D_yM) * Real.sqrt (η * γBar_M / sopAffine Ψ γ_E - h ^ 2)
          ≤ (2 / D_yM) * (D_yM / 2) := by gcongr
        _ = 1 := by field_simp [hDM.ne']
    have hp0 := snrPdf_nonneg (h := h) hη hγE hDE γ_E
    dsimp [rem]
    rw [abs_of_nonneg (mul_nonneg hfac_nonneg hp0)]
    exact mul_le_of_le_one_left hp0 hfac_le_one
  have hpdf_one : ∫ γ_E in I_E, snrPdf η γBar_E h D_yE γ_E = 1 := by
    have h1 := setIntegral_Ioi_mul_snrPdf (D_y := D_yE) hη hγE hh (fun _ ↦ (1 : ℝ))
    simp only [one_mul] at h1
    rw [← h1]
    exact integral_snrPdf_eq_one hη hγE hh hDE
  have hrem_eq : ∫ γ_E in I_E, rem γ_E =
      (2 * η * γBar_E / (D_yM * D_yE)) *
        ∫ γ_E in I_E,
          Real.sqrt (η * γBar_M / sopAffine Ψ γ_E - h ^ 2) /
            (γ_E ^ 2 * Real.sqrt (η * γBar_E / γ_E - h ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun γ_E hγ ↦ ?_
    dsimp [rem]
    rw [snrPdf_of_mem_Icc hγ.1.le hγ.2.le]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hpoint, integral_sub hint_pdf hint_rem,
    hpdf_one, hrem_eq]

/-! ### 4. Erratum Analysis and Counterexamples to Raw Equation (19) -/

/-- Raw printed closed-form SOP formula from `PinchingSecrecy.tex`, eq. (19) (`\label{sop3}`),
which drops the leading `1 -` and reverses the sign in the interior regime. -/
noncomputable def paperRawSopEq19 (η γBar_M γBar_E h D_yM D_yE R_s : ℝ) : ℝ :=
  (2 * η * γBar_E / (D_yM * D_yE)) *
    ∫ γ_E in Set.Ioo (snrMin η γBar_E h D_yE) (snrMax η γBar_E h),
      Real.sqrt (η * γBar_M / sopAffine (sopThreshold R_s) γ_E - h ^ 2) /
        (γ_E ^ 2 * Real.sqrt (η * γBar_E / γ_E - h ^ 2))

theorem paperRawSopEq19_def (η γBar_M γBar_E h D_yM D_yE R_s : ℝ) :
    paperRawSopEq19 η γBar_M γBar_E h D_yM D_yE R_s =
      (2 * η * γBar_E / (D_yM * D_yE)) *
        ∫ γ_E in Set.Ioo (snrMin η γBar_E h D_yE) (snrMax η γBar_E h),
          Real.sqrt (η * γBar_M / sopAffine (sopThreshold R_s) γ_E - h ^ 2) /
            (γ_E ^ 2 * Real.sqrt (η * γBar_E / γ_E - h ^ 2)) := by
  simp [paperRawSopEq19]

/-- In the interior support regime, the raw formula in equation (19) equals `1 - P^{SOP}`
rather than `P^{SOP}`. -/
theorem secrecyOutageProb_add_paperRawSopEq19_of_interior {η γBar_M γBar_E h D_yM D_yE R_s : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hγE : 0 < γBar_E) (hh : 0 < h)
    (hDM : 0 < D_yM) (hDE : 0 < D_yE) (hR : 0 ≤ R_s)
    (hlo : snrMin η γBar_M h D_yM ≤ sopAffine (sopThreshold R_s) (snrMin η γBar_E h D_yE))
    (hup : sopAffine (sopThreshold R_s) (snrMax η γBar_E h) ≤ snrMax η γBar_M h) :
    secrecyOutageProb η γBar_M γBar_E h D_yM D_yE R_s +
      paperRawSopEq19 η γBar_M γBar_E h D_yM D_yE R_s = 1 := by
  rw [secrecyOutageProb_eq_one_sub_integral_of_interior hη hγM hγE hh hDM hDE hR hlo hup,
    paperRawSopEq19_def]
  ring

private theorem secrecyOutageProb_unit_zero_rate {D_yM : ℝ} (hDM : 2 ≤ D_yM) :
    secrecyOutageProb 1 1 1 1 D_yM 2 0 = 1 - 1 / D_yM := by
  have hDM_pos : 0 < D_yM := by linarith
  rw [secrecyOutageProb_eq_setIntegral_y zero_lt_one zero_lt_one zero_lt_one two_pos 0]
  have hhalf : (2 : ℝ) / 2 = 1 := by norm_num
  rw [hhalf, one_mul]
  have hmin_le : snrMin 1 1 1 D_yM ≤ snrMin 1 1 1 2 := by
    rw [snrMin_def, snrMin_def]
    gcongr
  have hcongr : ∫ y_E in Set.Ioo (0 : ℝ) 1,
      snrCdf 1 1 1 D_yM (sopAffine (sopThreshold 0) (alignedSnr 1 1 1 y_E)) =
      ∫ y_E in Set.Ioo (0 : ℝ) 1, (1 - (2 / D_yM) * y_E) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    rw [sopThreshold_zero, sopAffine_one]
    have hlow : snrMin 1 1 1 D_yM ≤ alignedSnr 1 1 1 y := by
      refine le_trans hmin_le ?_
      rw [snrMin_def, alignedSnr_def]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith [hy.1, hy.2]
    have hhigh : alignedSnr 1 1 1 y ≤ snrMax 1 1 1 := by
      rw [alignedSnr_def, snrMax_def]
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      nlinarith [hy.1]
    rw [snrCdf_of_mem_Icc zero_lt_one zero_lt_one zero_lt_one hDM_pos hlow hhigh]
    have hrad : 1 * 1 / alignedSnr 1 1 1 y - 1 ^ 2 = y ^ 2 := by
      rw [alignedSnr_def]
      have hden : y ^ 2 + 1 ^ 2 ≠ 0 := by positivity
      field_simp [hden]
      ring
    rw [hrad, Real.sqrt_sq hy.1.le]
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_const (by simp)
  have hint_lin : IntegrableOn (fun y_E : ℝ ↦ (2 / D_yM) * y_E) (Set.Ioo (0 : ℝ) 1) :=
    ((continuous_const.mul continuous_id).integrableOn_Ioc).mono_set Set.Ioo_subset_Ioc_self
  have hy_int : ∫ y_E in Set.Ioo (0 : ℝ) 1, y_E = 1 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_id]
    norm_num
  rw [hcongr, integral_sub hint_const hint_lin, integral_const_mul, hy_int,
    integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal zero_le_one, smul_eq_mul]
  field_simp [hDM_pos.ne']

/-- Interior-regime counterexample to `PinchingSecrecy.tex`, eq. (19) (`\label{sop3}`):
at `(η, γ̄_M, γ̄_E, h, D_{y_M}, D_{y_E}, R_s) = (1, 1, 1, 1, 2, 2, 0)` both `P^{SOP}` and
`paperRawSopEq19` equal `1 / 2`, whereas at `(1, 1, 1, 1, 4, 2, 0)` we have
`P^{SOP} = 3 / 4` while `paperRawSopEq19 = 1 / 4 ≠ 3 / 4`. -/
theorem errata_sop_formula_counterexample_interior :
    secrecyOutageProb 1 1 1 1 2 2 0 = 1 / 2 ∧
      paperRawSopEq19 1 1 1 1 2 2 0 = 1 / 2 ∧
      secrecyOutageProb 1 1 1 1 4 2 0 = 3 / 4 ∧
      paperRawSopEq19 1 1 1 1 4 2 0 = 1 / 4 ∧
      paperRawSopEq19 1 1 1 1 4 2 0 ≠ secrecyOutageProb 1 1 1 1 4 2 0 := by
  have hsop2 : secrecyOutageProb 1 1 1 1 2 2 0 = 1 / 2 := by
    rw [secrecyOutageProb_unit_zero_rate le_rfl]
    norm_num
  have hsum2 : secrecyOutageProb 1 1 1 1 2 2 0 + paperRawSopEq19 1 1 1 1 2 2 0 = 1 := by
    refine secrecyOutageProb_add_paperRawSopEq19_of_interior
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one two_pos two_pos le_rfl ?_ ?_
    · rw [sopThreshold_zero, sopAffine_one]
    · rw [sopThreshold_zero, sopAffine_one]
  have hsop4 : secrecyOutageProb 1 1 1 1 4 2 0 = 3 / 4 := by
    rw [secrecyOutageProb_unit_zero_rate (by norm_num)]
    norm_num
  have hsum4 : secrecyOutageProb 1 1 1 1 4 2 0 + paperRawSopEq19 1 1 1 1 4 2 0 = 1 := by
    refine secrecyOutageProb_add_paperRawSopEq19_of_interior
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one (by norm_num) two_pos le_rfl ?_ ?_
    · rw [sopThreshold_zero, sopAffine_one, snrMin_def, snrMin_def]
      norm_num
    · rw [sopThreshold_zero, sopAffine_one]
  refine ⟨hsop2, by linarith, hsop4, by linarith, ?_⟩
  linarith

/-- High-eavesdropper counterexample to `PinchingSecrecy.tex`, eq. (19) (`\label{sop3}`):
at `(η, γ̄_M, γ̄_E, h, D_{y_M}, D_{y_E}, R_s) = (1, 1, 4, 1, 2, 2, 0)` we have
`snrMax_M = 1 ≤ 2 = snrMin_E`, so `P^{SOP} = 1`, whereas `paperRawSopEq19` evaluates
the square root of a negative radicand as `0`. -/
theorem errata_sop_formula_counterexample_high_eve :
    secrecyOutageProb 1 1 4 1 2 2 0 = 1 ∧
      paperRawSopEq19 1 1 4 1 2 2 0 = 0 ∧
      paperRawSopEq19 1 1 4 1 2 2 0 ≠ secrecyOutageProb 1 1 4 1 2 2 0 := by
  have hsop : secrecyOutageProb 1 1 4 1 2 2 0 = 1 := by
    refine secrecyOutageProb_eq_one_of_snrMax_le_lower
      zero_lt_one (by norm_num) zero_lt_one two_pos le_rfl ?_
    rw [sopThreshold_zero, sopAffine_one, snrMax_def, snrMin_def]
    norm_num
  have hraw : paperRawSopEq19 1 1 4 1 2 2 0 = 0 := by
    rw [paperRawSopEq19_def]
    have hzero : ∫ γ_E in Set.Ioo (snrMin 1 4 1 2) (snrMax 1 4 1),
        Real.sqrt (1 * 1 / sopAffine (sopThreshold 0) γ_E - 1 ^ 2) /
          (γ_E ^ 2 * Real.sqrt (1 * 4 / γ_E - 1 ^ 2)) =
        ∫ _ in Set.Ioo (snrMin 1 4 1 2) (snrMax 1 4 1), (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun γ_E hγ ↦ ?_
      rw [sopThreshold_zero, sopAffine_one]
      have hmin : (2 : ℝ) < γ_E := by
        have h1 := hγ.1
        rw [snrMin_def] at h1
        linarith [show (1 * 4 / (1 ^ 2 + 2 ^ 2 / 4) : ℝ) = 2 by norm_num]
      have hnonpos : 1 * 1 / γ_E - 1 ^ 2 ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ (by linarith)]
        linarith
      rw [Real.sqrt_eq_zero_of_nonpos hnonpos, zero_div]
    rw [hzero, integral_zero, mul_zero]
  refine ⟨hsop, hraw, ?_⟩
  linarith

end Papers.arxiv_2503_18322
