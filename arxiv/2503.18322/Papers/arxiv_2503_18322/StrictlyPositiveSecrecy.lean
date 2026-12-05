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

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Strictly Positive Secrecy Capacity (SPSC) for Pinching-Antenna Systems

This module formalizes Section III.B and the symmetric benchmark in Section IV of Badarneh et al.,
*Secrecy Analysis of Pinching-Antenna Systems* (`arXiv:2503.18322v2`), covering the
strictly positive secrecy capacity probability `𝒫^{SPSC}`, its restriction to the main-channel
SNR support `(snrMin_M, snrMax_M)`, the three-case overlap decomposition against the
eavesdropper's SNR CDF, the repaired closed-form integral and CDF representations, the symmetric
`1 / 2` benchmark, and an explicit counterexample to the un-repaired formula.

## Main declarations

* `Papers.«arxiv-2503.18322».strictlyPositiveSecrecyProb`: integral definition of
  `𝒫^{SPSC} = ∫₀^∞ f_{Γ_M}(γ_M) F_{Γ_E}(γ_M) dγ_M`.
* `Papers.«arxiv-2503.18322».strictlyPositiveSecrecyProb_nonneg`,
  `strictlyPositiveSecrecyProb_le_one`, `strictlyPositiveSecrecyProb_eq_setIntegral_Ioo`:
  probability bounds in `[0, 1]` and restriction to `(snrMin_M, snrMax_M)`.
* `Papers.«arxiv-2503.18322».spscLower₁`, `spscUpper₁`, `spscLower₂`, `spscUpper₂`:
  Case 1 and Case 2 overlap interval endpoints `γ_{L₁}, γ_{U₁}, γ_{L₂}, γ_{U₂}`.
* `Papers.«arxiv-2503.18322».strictlyPositiveSecrecyProb_eq_closedForm_integral`,
  `strictlyPositiveSecrecyProb_eq_cdf_form`: repaired closed-form integral and CDF expressions
  for `𝒫^{SPSC}`.
* `Papers.«arxiv-2503.18322».strictlyPositiveSecrecyProb_eq_half_of_symmetric`: exact symmetric
  benchmark `𝒫^{SPSC} = 1 / 2` when `γ̄_M = γ̄_E` and `D_{y_M} = D_{y_E}`.
* `Papers.«arxiv-2503.18322».paperRawSpscEq15`, `errata_spsc_formula_counterexample`: explicit
  demonstration that the un-repaired formula yields `-(1 / 2)` at `(η, γ̄, h, D_y) = (1, 1, 1, 2)`
  whereas the true SPSC equals `1 / 2`.

## Source correspondence

* `PinchingSecrecy.tex`, Section III.B, equations (12)–(15) (`\label{spsc}`, `\label{solint}`,
  `\label{solint1}`), and Section IV symmetric SPSC observation. See `README.md`
  (`## Formalization Notes`) for details on the repaired equations (14)–(15).
-/

public section

namespace Papers.arxiv_2503_18322

open MeasureTheory Real

/-! ### 1. Definition, Probability Bounds, and Support Restriction -/

/-- Probability of strictly positive secrecy capacity
`𝒫^{SPSC} = ∫₀^∞ f_{Γ_M}(γ_M) F_{Γ_E}(γ_M) dγ_M` (`PinchingSecrecy.tex`, eq. (12)). -/
noncomputable def strictlyPositiveSecrecyProb (η γBar_M γBar_E h D_yM D_yE : ℝ) : ℝ :=
  ∫ γ_M in Set.Ioi 0, snrPdf η γBar_M h D_yM γ_M * snrCdf η γBar_E h D_yE γ_M

/-- Definitional unfolding of `strictlyPositiveSecrecyProb`. -/
theorem strictlyPositiveSecrecyProb_def (η γBar_M γBar_E h D_yM D_yE : ℝ) :
    strictlyPositiveSecrecyProb η γBar_M γBar_E h D_yM D_yE =
      ∫ γ_M in Set.Ioi 0, snrPdf η γBar_M h D_yM γ_M * snrCdf η γBar_E h D_yE γ_M := by
  simp [strictlyPositiveSecrecyProb]

/-- Non-negativity `0 ≤ 𝒫^{SPSC}` for positive waveguide and SNR parameters. -/
theorem strictlyPositiveSecrecyProb_nonneg {η γBar_M γBar_E h D_yM D_yE : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hγE : 0 < γBar_E)
    (hh : 0 < h) (hDM : 0 < D_yM) (hDE : 0 < D_yE) :
    0 ≤ strictlyPositiveSecrecyProb η γBar_M γBar_E h D_yM D_yE := by
  rw [strictlyPositiveSecrecyProb_def]
  refine setIntegral_nonneg measurableSet_Ioi fun γ_M _ ↦ ?_
  exact mul_nonneg (snrPdf_nonneg hη hγM hDM γ_M) (snrCdf_nonneg hη hγE hh hDE γ_M)

/-- Upper bound `𝒫^{SPSC} ≤ 1` for positive waveguide and SNR parameters. -/
theorem strictlyPositiveSecrecyProb_le_one {η γBar_M γBar_E h D_yM D_yE : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hγE : 0 < γBar_E)
    (hh : 0 < h) (hDM : 0 < D_yM) (hDE : 0 < D_yE) :
    strictlyPositiveSecrecyProb η γBar_M γBar_E h D_yM D_yE ≤ 1 := by
  rw [strictlyPositiveSecrecyProb_def]
  have hint_pdf : IntegrableOn (snrPdf η γBar_M h D_yM) (Set.Ioi 0) :=
    integrableOn_Ioi_snrPdf hη hγM hh hDM
  have hmeas_cdf : AEStronglyMeasurable (snrCdf η γBar_E h D_yE)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (monotone_snrCdf hη hγE hh hDE).measurable.aestronglyMeasurable
  have hbnd : ∀ᵐ γ_M ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ‖snrCdf η γBar_E h D_yE γ_M‖ ≤ 1 := by
    refine Filter.Eventually.of_forall fun γ_M ↦ ?_
    rw [Real.norm_of_nonneg (snrCdf_nonneg hη hγE hh hDE γ_M)]
    exact snrCdf_le_one hDE γ_M
  have hint_prod : IntegrableOn
      (fun γ_M ↦ snrPdf η γBar_M h D_yM γ_M * snrCdf η γBar_E h D_yE γ_M) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_pdf.bdd_mul hmeas_cdf hbnd)
      (fun γ_M _ ↦ mul_comm _ _) measurableSet_Ioi
  calc
    ∫ γ_M in Set.Ioi 0, snrPdf η γBar_M h D_yM γ_M * snrCdf η γBar_E h D_yE γ_M
      ≤ ∫ γ_M in Set.Ioi 0, snrPdf η γBar_M h D_yM γ_M := by
        refine setIntegral_mono_on hint_prod hint_pdf measurableSet_Ioi fun γ_M _ ↦ ?_
        exact mul_le_of_le_one_right (snrPdf_nonneg hη hγM hDM γ_M) (snrCdf_le_one hDE γ_M)
    _ = 1 := integral_snrPdf_eq_one hη hγM hh hDM

/-- Restriction of the SPSC integral from `(0, ∞)` to the main-channel SNR support
`(snrMin_M, snrMax_M)` (`PinchingSecrecy.tex`, eq. (13), `\label{spsc}`). -/
theorem strictlyPositiveSecrecyProb_eq_setIntegral_Ioo {η γBar_M γBar_E h : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hh : 0 < h) (D_yM D_yE : ℝ) :
    strictlyPositiveSecrecyProb η γBar_M γBar_E h D_yM D_yE =
      ∫ γ_M in Set.Ioo (snrMin η γBar_M h D_yM) (snrMax η γBar_M h),
        snrPdf η γBar_M h D_yM γ_M * snrCdf η γBar_E h D_yE γ_M := by
  rw [strictlyPositiveSecrecyProb_def]
  have h1 : (fun γ_M ↦ snrPdf η γBar_M h D_yM γ_M * snrCdf η γBar_E h D_yE γ_M) =
      fun γ_M ↦ snrCdf η γBar_E h D_yE γ_M * snrPdf η γBar_M h D_yM γ_M := by
    ext γ_M
    ring
  rw [h1, setIntegral_Ioi_mul_snrPdf (D_y := D_yM) hη hγM hh (snrCdf η γBar_E h D_yE)]

/-! ### 2. Case 1 and Case 2 Overlap Interval Endpoints -/

/-- Lower integration limit `γ_{L₁} = max(snrMin_M, snrMax_E)` for Case 1
(`γ_M ≥ snrMax_E`). -/
noncomputable def spscLower₁ (η γBar_M γBar_E h D_yM : ℝ) : ℝ :=
  max (snrMin η γBar_M h D_yM) (snrMax η γBar_E h)

/-- Upper integration limit `γ_{U₁} = snrMax_M` for Case 1 (`γ_M ≥ snrMax_E`). -/
noncomputable def spscUpper₁ (η γBar_M h : ℝ) : ℝ :=
  snrMax η γBar_M h

/-- Lower integration limit `γ_{L₂} = max(snrMin_M, snrMin_E)` for Case 2
(`snrMin_E ≤ γ_M ≤ snrMax_E`). -/
noncomputable def spscLower₂ (η γBar_M γBar_E h D_yM D_yE : ℝ) : ℝ :=
  max (snrMin η γBar_M h D_yM) (snrMin η γBar_E h D_yE)

/-- Upper integration limit `γ_{U₂} = min(snrMax_M, snrMax_E)` for Case 2
(`snrMin_E ≤ γ_M ≤ snrMax_E`). -/
noncomputable def spscUpper₂ (η γBar_M γBar_E h : ℝ) : ℝ :=
  min (snrMax η γBar_M h) (snrMax η γBar_E h)

/-- Definitional unfolding of `spscLower₁`. -/
theorem spscLower₁_def (η γBar_M γBar_E h D_yM : ℝ) :
    spscLower₁ η γBar_M γBar_E h D_yM = max (snrMin η γBar_M h D_yM) (snrMax η γBar_E h) := by
  simp [spscLower₁]

/-- Definitional unfolding of `spscUpper₁`. -/
theorem spscUpper₁_def (η γBar_M h : ℝ) :
    spscUpper₁ η γBar_M h = snrMax η γBar_M h := by
  simp [spscUpper₁]

/-- Definitional unfolding of `spscLower₂`. -/
theorem spscLower₂_def (η γBar_M γBar_E h D_yM D_yE : ℝ) :
    spscLower₂ η γBar_M γBar_E h D_yM D_yE =
      max (snrMin η γBar_M h D_yM) (snrMin η γBar_E h D_yE) := by
  simp [spscLower₂]

/-- Definitional unfolding of `spscUpper₂`. -/
theorem spscUpper₂_def (η γBar_M γBar_E h : ℝ) :
    spscUpper₂ η γBar_M γBar_E h = min (snrMax η γBar_M h) (snrMax η γBar_E h) := by
  simp [spscUpper₂]

/-! ### 3. Three-Case Overlap Decomposition and Repaired Closed-Form Expressions -/

private theorem snrCdf_ae_eq_indicator_sum {η γBar_M γBar_E h D_yM D_yE : ℝ}
    (hη : 0 < η) (hγE : 0 < γBar_E) (hh : 0 < h) (hDE : 0 < D_yE) :
    ∀ᵐ γ_M ∂volume, γ_M ∈ Set.Ioo (snrMin η γBar_M h D_yM) (snrMax η γBar_M h) →
      snrCdf η γBar_E h D_yE γ_M =
        (Set.Ioo (spscLower₁ η γBar_M γBar_E h D_yM) (spscUpper₁ η γBar_M h)).indicator
          (fun _ : ℝ ↦ (1 : ℝ)) γ_M +
        (Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE) (spscUpper₂ η γBar_M γBar_E h)).indicator
          (fun γ : ℝ ↦ 1 - (2 / D_yE) * Real.sqrt (η * γBar_E / γ - h ^ 2)) γ_M := by
  have hae_minE : ∀ᵐ γ_M ∂volume, γ_M ≠ snrMin η γBar_E h D_yE :=
    ae_iff.mpr (by simp [ne_eq, Decidable.not_not])
  have hae_maxE : ∀ᵐ γ_M ∂volume, γ_M ≠ snrMax η γBar_E h :=
    ae_iff.mpr (by simp [ne_eq, Decidable.not_not])
  filter_upwards [hae_minE, hae_maxE] with γ_M hne_minE hne_maxE hmemM
  have hlt_E : snrMin η γBar_E h D_yE < snrMax η γBar_E h :=
    snrMin_lt_snrMax hη hγE hh hDE
  rcases lt_or_gt_of_ne hne_maxE with hlt_maxE | hgt_maxE
  · rcases lt_or_gt_of_ne hne_minE with hlt_minE | hgt_minE
    · have h1 : γ_M ∉ Set.Ioo (spscLower₁ η γBar_M γBar_E h D_yM) (spscUpper₁ η γBar_M h) := by
        simp only [spscLower₁, Set.mem_Ioo, max_lt_iff, not_and]
        intro _ hgt
        linarith
      have h2 : γ_M ∉ Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE)
          (spscUpper₂ η γBar_M γBar_E h) := by
        simp only [spscLower₂, Set.mem_Ioo, max_lt_iff, not_and]
        intro _ hgt
        linarith
      rw [snrCdf_of_le_snrMin hη hγE hh hDE hlt_minE.le,
        Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
    · have h1 : γ_M ∉ Set.Ioo (spscLower₁ η γBar_M γBar_E h D_yM) (spscUpper₁ η γBar_M h) := by
        simp only [spscLower₁, Set.mem_Ioo, max_lt_iff, not_and]
        intro _ hgt
        linarith
      have h2 : γ_M ∈ Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE)
          (spscUpper₂ η γBar_M γBar_E h) := by
        simp only [spscLower₂, spscUpper₂, Set.mem_Ioo, max_lt_iff, lt_min_iff]
        exact ⟨⟨hmemM.1, hgt_minE⟩, ⟨hmemM.2, hlt_maxE⟩⟩
      rw [snrCdf_of_mem_Icc hη hγE hh hDE hgt_minE.le hlt_maxE.le,
        Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add]
  · have h1 : γ_M ∈ Set.Ioo (spscLower₁ η γBar_M γBar_E h D_yM) (spscUpper₁ η γBar_M h) := by
      simp only [spscLower₁, spscUpper₁, Set.mem_Ioo, max_lt_iff]
      exact ⟨⟨hmemM.1, hgt_maxE⟩, hmemM.2⟩
    have h2 : γ_M ∉ Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE)
        (spscUpper₂ η γBar_M γBar_E h) := by
      simp only [spscUpper₂, Set.mem_Ioo, lt_min_iff, not_and]
      intro _ _ hlt
      linarith
    rw [snrCdf_of_ge_snrMax hgt_maxE.le,
      Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]

private theorem strictlyPositiveSecrecyProb_eq_three_integrals
    {η γBar_M γBar_E h D_yM D_yE : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hγE : 0 < γBar_E)
    (hh : 0 < h) (hDM : 0 < D_yM) (hDE : 0 < D_yE) :
    strictlyPositiveSecrecyProb η γBar_M γBar_E h D_yM D_yE =
      (∫ γ_M in Set.Ioo (spscLower₁ η γBar_M γBar_E h D_yM) (spscUpper₁ η γBar_M h),
        snrPdf η γBar_M h D_yM γ_M) +
      (∫ γ_M in Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE) (spscUpper₂ η γBar_M γBar_E h),
        snrPdf η γBar_M h D_yM γ_M) -
      (∫ γ_M in Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE) (spscUpper₂ η γBar_M γBar_E h),
        snrPdf η γBar_M h D_yM γ_M *
          ((2 / D_yE) * Real.sqrt (η * γBar_E / γ_M - h ^ 2))) := by
  let sM := Set.Ioo (snrMin η γBar_M h D_yM) (snrMax η γBar_M h)
  let s₁ := Set.Ioo (spscLower₁ η γBar_M γBar_E h D_yM) (spscUpper₁ η γBar_M h)
  let s₂ := Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE) (spscUpper₂ η γBar_M γBar_E h)
  let tail : ℝ → ℝ := fun γ_M ↦
    snrPdf η γBar_M h D_yM γ_M * ((2 / D_yE) * Real.sqrt (η * γBar_E / γ_M - h ^ 2))
  have hs₁_sub : s₁ ⊆ sM :=
    Set.Ioo_subset_Ioo (le_max_left _ _) le_rfl
  have hs₂_sub : s₂ ⊆ sM :=
    Set.Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hint_pdf : IntegrableOn (snrPdf η γBar_M h D_yM) sM :=
    integrableOn_Ioo_snrPdf hη hγM hh hDM
  have hint_ind₁ : IntegrableOn (s₁.indicator (snrPdf η γBar_M h D_yM)) sM :=
    hint_pdf.indicator measurableSet_Ioo
  have hint_ind₂ : IntegrableOn (s₂.indicator (snrPdf η γBar_M h D_yM)) sM :=
    hint_pdf.indicator measurableSet_Ioo
  have hint_tail_sM : IntegrableOn tail sM := by
    have hmeas : AEStronglyMeasurable
        (fun γ_M : ℝ ↦ (2 / D_yE) * Real.sqrt (η * γBar_E / γ_M - h ^ 2))
        (volume.restrict sM) := by
      have hm : Measurable (fun γ_M : ℝ ↦ (2 / D_yE) * Real.sqrt (η * γBar_E / γ_M - h ^ 2)) := by
        fun_prop
      exact hm.aestronglyMeasurable
    have ha_pos : 0 < snrMin η γBar_M h D_yM := snrMin_pos hη hγM hh
    let C : ℝ := (2 / D_yE) * Real.sqrt (η * γBar_E / snrMin η γBar_M h D_yM)
    have hbnd : ∀ᵐ γ_M ∂volume.restrict sM,
        ‖(2 / D_yE) * Real.sqrt (η * γBar_E / γ_M - h ^ 2)‖ ≤ C := by
      refine (ae_restrict_mem measurableSet_Ioo).mono fun γ_M hγ ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
      have hdiv : η * γBar_E / γ_M ≤ η * γBar_E / snrMin η γBar_M h D_yM :=
        div_le_div_of_nonneg_left (mul_nonneg hη.le hγE.le) ha_pos hγ.1.le
      have hsqrt : Real.sqrt (η * γBar_E / γ_M - h ^ 2) ≤
          Real.sqrt (η * γBar_E / snrMin η γBar_M h D_yM) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg h])
      exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
    exact IntegrableOn.congr_fun (hint_pdf.bdd_mul hmeas hbnd)
      (fun γ_M _ ↦ mul_comm _ _) measurableSet_Ioo
  have hint_ind_tail : IntegrableOn (s₂.indicator tail) sM :=
    hint_tail_sM.indicator measurableSet_Ioo
  rw [strictlyPositiveSecrecyProb_eq_setIntegral_Ioo hη hγM hh D_yM D_yE]
  have hae : ∀ᵐ γ_M ∂volume, γ_M ∈ sM →
      snrPdf η γBar_M h D_yM γ_M * snrCdf η γBar_E h D_yE γ_M =
        (s₁.indicator (snrPdf η γBar_M h D_yM) +
          s₂.indicator (snrPdf η γBar_M h D_yM)) γ_M -
          s₂.indicator tail γ_M := by
    filter_upwards [snrCdf_ae_eq_indicator_sum (D_yM := D_yM) hη hγE hh hDE] with γ_M hcdf hγ
    rw [hcdf hγ]
    simp only [s₁, s₂, tail, Pi.add_apply, Set.indicator_apply]
    split_ifs <;> ring
  rw [setIntegral_congr_ae measurableSet_Ioo hae]
  change ∫ γ_M in sM,
    ((s₁.indicator (snrPdf η γBar_M h D_yM) +
      s₂.indicator (snrPdf η γBar_M h D_yM)) γ_M -
      s₂.indicator tail γ_M) = _
  rw [integral_sub (hint_ind₁.add hint_ind₂) hint_ind_tail]
  simp only [Pi.add_apply]
  rw [integral_add hint_ind₁ hint_ind₂,
    setIntegral_indicator measurableSet_Ioo,
    setIntegral_indicator measurableSet_Ioo,
    setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr hs₁_sub,
    Set.inter_eq_right.mpr hs₂_sub]

/-- Repaired closed-form integral formula for `𝒫^{SPSC}` (`PinchingSecrecy.tex`, eq. (14)),
correcting both the Case 1 prefactor `η γ̄_M / D_{y_M}` and the missing Case 2 leading `1` term. -/
theorem strictlyPositiveSecrecyProb_eq_closedForm_integral
    {η γBar_M γBar_E h D_yM D_yE : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hγE : 0 < γBar_E)
    (hh : 0 < h) (hDM : 0 < D_yM) (hDE : 0 < D_yE) :
    strictlyPositiveSecrecyProb η γBar_M γBar_E h D_yM D_yE =
      (η * γBar_M / D_yM) *
        (∫ γ_M in Set.Ioo (spscLower₁ η γBar_M γBar_E h D_yM) (spscUpper₁ η γBar_M h),
          1 / (γ_M ^ 2 * Real.sqrt (η * γBar_M / γ_M - h ^ 2))) +
      (η * γBar_M / D_yM) *
        (∫ γ_M in Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE) (spscUpper₂ η γBar_M γBar_E h),
          1 / (γ_M ^ 2 * Real.sqrt (η * γBar_M / γ_M - h ^ 2))) -
      (2 * η * γBar_M / (D_yM * D_yE)) *
        (∫ γ_M in Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE) (spscUpper₂ η γBar_M γBar_E h),
          Real.sqrt (η * γBar_E / γ_M - h ^ 2) /
            (γ_M ^ 2 * Real.sqrt (η * γBar_M / γ_M - h ^ 2))) := by
  rw [strictlyPositiveSecrecyProb_eq_three_integrals hη hγM hγE hh hDM hDE]
  have hs₁_sub : Set.Ioo (spscLower₁ η γBar_M γBar_E h D_yM) (spscUpper₁ η γBar_M h) ⊆
      Set.Ioo (snrMin η γBar_M h D_yM) (snrMax η γBar_M h) :=
    Set.Ioo_subset_Ioo (le_max_left _ _) le_rfl
  have hs₂_sub : Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE) (spscUpper₂ η γBar_M γBar_E h) ⊆
      Set.Ioo (snrMin η γBar_M h D_yM) (snrMax η γBar_M h) :=
    Set.Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hint₁ : ∫ γ_M in Set.Ioo (spscLower₁ η γBar_M γBar_E h D_yM) (spscUpper₁ η γBar_M h),
      snrPdf η γBar_M h D_yM γ_M =
      (η * γBar_M / D_yM) *
        ∫ γ_M in Set.Ioo (spscLower₁ η γBar_M γBar_E h D_yM) (spscUpper₁ η γBar_M h),
          1 / (γ_M ^ 2 * Real.sqrt (η * γBar_M / γ_M - h ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun γ_M hγ ↦ ?_
    have hmem := hs₁_sub hγ
    rw [snrPdf_of_mem_Icc hmem.1.le hmem.2.le]
    ring
  have hint₂ : ∫ γ_M in Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE)
      (spscUpper₂ η γBar_M γBar_E h), snrPdf η γBar_M h D_yM γ_M =
      (η * γBar_M / D_yM) *
        ∫ γ_M in Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE) (spscUpper₂ η γBar_M γBar_E h),
          1 / (γ_M ^ 2 * Real.sqrt (η * γBar_M / γ_M - h ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun γ_M hγ ↦ ?_
    have hmem := hs₂_sub hγ
    rw [snrPdf_of_mem_Icc hmem.1.le hmem.2.le]
    ring
  have hint₃ : ∫ γ_M in Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE)
      (spscUpper₂ η γBar_M γBar_E h),
      snrPdf η γBar_M h D_yM γ_M * ((2 / D_yE) * Real.sqrt (η * γBar_E / γ_M - h ^ 2)) =
      (2 * η * γBar_M / (D_yM * D_yE)) *
        ∫ γ_M in Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE) (spscUpper₂ η γBar_M γBar_E h),
          Real.sqrt (η * γBar_E / γ_M - h ^ 2) /
            (γ_M ^ 2 * Real.sqrt (η * γBar_M / γ_M - h ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun γ_M hγ ↦ ?_
    have hmem := hs₂_sub hγ
    rw [snrPdf_of_mem_Icc hmem.1.le hmem.2.le]
    ring
  rw [hint₁, hint₂, hint₃]

/-- Repaired CDF representation for `𝒫^{SPSC}` (`PinchingSecrecy.tex`, eq. (15),
`\label{solint1}`), including both the Case 1 and Case 2 main-channel CDF differences. -/
theorem strictlyPositiveSecrecyProb_eq_cdf_form
    {η γBar_M γBar_E h D_yM D_yE : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hγE : 0 < γBar_E)
    (hh : 0 < h) (hDM : 0 < D_yM) (hDE : 0 < D_yE) :
    strictlyPositiveSecrecyProb η γBar_M γBar_E h D_yM D_yE =
      (snrCdf η γBar_M h D_yM
          (max (spscLower₁ η γBar_M γBar_E h D_yM) (spscUpper₁ η γBar_M h)) -
        snrCdf η γBar_M h D_yM (spscLower₁ η γBar_M γBar_E h D_yM)) +
      (snrCdf η γBar_M h D_yM
          (max (spscLower₂ η γBar_M γBar_E h D_yM D_yE) (spscUpper₂ η γBar_M γBar_E h)) -
        snrCdf η γBar_M h D_yM (spscLower₂ η γBar_M γBar_E h D_yM D_yE)) -
      (2 * η * γBar_M / (D_yM * D_yE)) *
        (∫ γ_M in Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE) (spscUpper₂ η γBar_M γBar_E h),
          Real.sqrt (η * γBar_E / γ_M - h ^ 2) /
            (γ_M ^ 2 * Real.sqrt (η * γBar_M / γ_M - h ^ 2))) := by
  rw [strictlyPositiveSecrecyProb_eq_three_integrals hη hγM hγE hh hDM hDE,
    setIntegral_Ioo_snrPdf hη hγM hh hDM,
    setIntegral_Ioo_snrPdf hη hγM hh hDM]
  have hs₂_sub : Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE) (spscUpper₂ η γBar_M γBar_E h) ⊆
      Set.Ioo (snrMin η γBar_M h D_yM) (snrMax η γBar_M h) :=
    Set.Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hint₃ : ∫ γ_M in Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE)
      (spscUpper₂ η γBar_M γBar_E h),
      snrPdf η γBar_M h D_yM γ_M * ((2 / D_yE) * Real.sqrt (η * γBar_E / γ_M - h ^ 2)) =
      (2 * η * γBar_M / (D_yM * D_yE)) *
        ∫ γ_M in Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE) (spscUpper₂ η γBar_M γBar_E h),
          Real.sqrt (η * γBar_E / γ_M - h ^ 2) /
            (γ_M ^ 2 * Real.sqrt (η * γBar_M / γ_M - h ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun γ_M hγ ↦ ?_
    have hmem := hs₂_sub hγ
    rw [snrPdf_of_mem_Icc hmem.1.le hmem.2.le]
    ring
  rw [hint₃]

/-! ### 4. Symmetric `1 / 2` Benchmark and Erratum Counterexample -/

/-- Exact symmetric SPSC benchmark (`PinchingSecrecy.tex`, Section IV): when the main
destination and eavesdropper share identical average SNR `γ̄_M = γ̄_E = γ̄` and identical
lateral region width `D_{y_M} = D_{y_E} = D_y`, `𝒫^{SPSC} = 1 / 2`. -/
theorem strictlyPositiveSecrecyProb_eq_half_of_symmetric {η γBar h D_y : ℝ}
    (hη : 0 < η) (hγ : 0 < γBar) (hh : 0 < h) (hD : 0 < D_y) :
    strictlyPositiveSecrecyProb η γBar γBar h D_y D_y = 1 / 2 := by
  rw [strictlyPositiveSecrecyProb_eq_setIntegral_Ioo hη hγ hh D_y D_y]
  have hcomm : (fun γ ↦ snrPdf η γBar h D_y γ * snrCdf η γBar h D_y γ) =
      fun γ ↦ snrCdf η γBar h D_y γ * snrPdf η γBar h D_y γ := by
    ext γ
    ring
  rw [hcomm, setIntegral_Ioo_mul_snrPdf hη hγ hh hD (snrCdf η γBar h D_y)]
  have hcongr : ∫ y in Set.Ioo 0 (D_y / 2), snrCdf η γBar h D_y (alignedSnr η γBar h y) =
      ∫ y in Set.Ioo 0 (D_y / 2), (1 - (2 / D_y) * y) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hmem := alignedSnr_mem_Ioo hη hγ hh hy.1 hy.2
    rw [snrCdf_of_mem_Icc hη hγ hh hD hmem.1.le hmem.2.le]
    have hrad : η * γBar / alignedSnr η γBar h y - h ^ 2 = y ^ 2 := by
      rw [alignedSnr_def]
      have hden : y ^ 2 + h ^ 2 ≠ 0 := by positivity
      field_simp [hη.ne', hγ.ne', hden]
      ring
    rw [hrad, Real.sqrt_sq hy.1.le]
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (D_y / 2) :=
    continuous_const.intervalIntegrable 0 (D_y / 2)
  have hint_lin : IntervalIntegrable (fun y : ℝ ↦ (2 / D_y) * y) volume 0 (D_y / 2) :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 (D_y / 2)
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ D_y / 2),
    intervalIntegral.integral_sub hint_const hint_lin,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [sub_zero, smul_eq_mul, mul_one]
  field_simp [hD.ne']
  ring

/-- Verbatim right-hand side of eq. (15) (`\label{solint1}`) in `PinchingSecrecy.tex`,
omitting the Case 2 leading `F_{Γ_M}(max γ_{L₂} γ_{U₂}) - F_{Γ_M}(γ_{L₂})` difference. -/
noncomputable def paperRawSpscEq15 (η γBar_M γBar_E h D_yM D_yE : ℝ) : ℝ :=
  (snrCdf η γBar_M h D_yM
      (max (spscLower₁ η γBar_M γBar_E h D_yM) (spscUpper₁ η γBar_M h)) -
    snrCdf η γBar_M h D_yM (spscLower₁ η γBar_M γBar_E h D_yM)) -
  (2 * η * γBar_M / (D_yM * D_yE)) *
    (∫ γ_M in Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE) (spscUpper₂ η γBar_M γBar_E h),
      Real.sqrt (η * γBar_E / γ_M - h ^ 2) /
        (γ_M ^ 2 * Real.sqrt (η * γBar_M / γ_M - h ^ 2)))

/-- Definitional unfolding of `paperRawSpscEq15`. -/
theorem paperRawSpscEq15_def (η γBar_M γBar_E h D_yM D_yE : ℝ) :
    paperRawSpscEq15 η γBar_M γBar_E h D_yM D_yE =
      (snrCdf η γBar_M h D_yM
          (max (spscLower₁ η γBar_M γBar_E h D_yM) (spscUpper₁ η γBar_M h)) -
        snrCdf η γBar_M h D_yM (spscLower₁ η γBar_M γBar_E h D_yM)) -
      (2 * η * γBar_M / (D_yM * D_yE)) *
        (∫ γ_M in Set.Ioo (spscLower₂ η γBar_M γBar_E h D_yM D_yE) (spscUpper₂ η γBar_M γBar_E h),
          Real.sqrt (η * γBar_E / γ_M - h ^ 2) /
            (γ_M ^ 2 * Real.sqrt (η * γBar_M / γ_M - h ^ 2))) := by
  simp [paperRawSpscEq15]

/-- Exact discrepancy between the true SPSC and `paperRawSpscEq15`. -/
theorem strictlyPositiveSecrecyProb_eq_paperRawSpscEq15_add
    {η γBar_M γBar_E h D_yM D_yE : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hγE : 0 < γBar_E)
    (hh : 0 < h) (hDM : 0 < D_yM) (hDE : 0 < D_yE) :
    strictlyPositiveSecrecyProb η γBar_M γBar_E h D_yM D_yE =
      paperRawSpscEq15 η γBar_M γBar_E h D_yM D_yE +
        (snrCdf η γBar_M h D_yM
            (max (spscLower₂ η γBar_M γBar_E h D_yM D_yE) (spscUpper₂ η γBar_M γBar_E h)) -
          snrCdf η γBar_M h D_yM (spscLower₂ η γBar_M γBar_E h D_yM D_yE)) := by
  rw [strictlyPositiveSecrecyProb_eq_cdf_form hη hγM hγE hh hDM hDE, paperRawSpscEq15_def]
  ring

/-- Counterexample showing that `paperRawSpscEq15` yields the unphysical negative value
`-(1 / 2)` for symmetric parameters `(η, γ̄_M, γ̄_E, h, D_{y_M}, D_{y_E}) = (1, 1, 1, 1, 2, 2)`,
whereas the true probability `strictlyPositiveSecrecyProb` equals `1 / 2`. -/
theorem errata_spsc_formula_counterexample :
    paperRawSpscEq15 1 1 1 1 2 2 = -(1 / 2) ∧
      strictlyPositiveSecrecyProb 1 1 1 1 2 2 = 1 / 2 := by
  have htrue : strictlyPositiveSecrecyProb 1 1 1 1 2 2 = 1 / 2 :=
    strictlyPositiveSecrecyProb_eq_half_of_symmetric
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrel := strictlyPositiveSecrecyProb_eq_paperRawSpscEq15_add
    (η := 1) (γBar_M := 1) (γBar_E := 1) (h := 1) (D_yM := 2) (D_yE := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmin : snrMin 1 1 1 2 = 1 / 2 := by
    rw [snrMin_def]
    norm_num
  have hmax : snrMax 1 1 1 = 1 := by
    rw [snrMax_def]
    norm_num
  have hL₂ : spscLower₂ 1 1 1 1 2 2 = 1 / 2 := by
    rw [spscLower₂_def, hmin]
    norm_num
  have hU₂ : spscUpper₂ 1 1 1 1 = 1 := by
    rw [spscUpper₂_def, hmax]
    norm_num
  have hcdf_max : snrCdf 1 1 1 2 1 = 1 :=
    snrCdf_of_ge_snrMax (by rw [hmax])
  have hcdf_min : snrCdf 1 1 1 2 (1 / 2) = 0 :=
    snrCdf_of_le_snrMin (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hmin])
  rw [htrue, hL₂, hU₂] at hrel
  have hmax_val : max ((1 : ℝ) / 2) 1 = 1 := by norm_num
  rw [hmax_val, hcdf_max, hcdf_min] at hrel
  refine ⟨by linarith, htrue⟩

end Papers.arxiv_2503_18322
