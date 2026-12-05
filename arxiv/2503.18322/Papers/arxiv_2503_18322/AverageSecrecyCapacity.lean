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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2503_18322.SystemModel

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Instantaneous and Average Secrecy Capacity

This module formalizes Section III.A (`sec3`, Subsection A) of Badarneh et al.,
*Secrecy Analysis of Pinching-Antenna Systems* (`arXiv:2503.18322v2`),
covering the instantaneous wiretap secrecy capacity `𝒞_s(γ_M, γ_E)`, the
double-integral definition of average secrecy capacity `𝒞_s^{ASC}`, its reduction to an
iterated integral over `(0, ∞)` and `(0, γ_M)`, its support-restricted iterated integral
over the pinching-antenna SNR intervals, its closed-form double-integral evaluation,
and basic nonnegativity, upper-bound, and zero-secrecy properties.

## Main declarations

* `Papers.«arxiv-2503.18322».instSecrecyCapacity`: instantaneous wiretap secrecy
  capacity `𝒞_s(γ_M, γ_E) = max(log₂(1 + γ_M) - log₂(1 + γ_E), 0)` (`PinchingSecrecy.tex`,
  eq. (7)).
* `Papers.«arxiv-2503.18322».avgSecrecyCapacity`: average secrecy capacity `𝒞_s^{ASC}`
  defined as the product expectation over `(0, ∞) × (0, ∞)` (`PinchingSecrecy.tex`,
  eq. (8), `\label{secrecy}`).
* `Papers.«arxiv-2503.18322».avgSecrecyCapacity_eq_iterated`: reduction to the iterated
  integral over `γ_M ∈ (0, ∞)` and `γ_E ∈ (0, γ_M)` (`PinchingSecrecy.tex`, eq. (9),
  `\label{secrecy1}`).
* `Papers.«arxiv-2503.18322».avgSecrecyCapacity_eq_support_iterated`: support-restricted
  iterated integral over `(γ_{M,min}, γ_{M,max})` and
  `(γ_{E,min}, min(γ_M, γ_{E,max}))` (`PinchingSecrecy.tex`, eq. (10), `\label{finASC}`).
* `Papers.«arxiv-2503.18322».avgSecrecyCapacity_eq_closed_form`: explicit closed-form
  double integral (`PinchingSecrecy.tex`, eq. (11), `\label{finASC1}`).
* `Papers.«arxiv-2503.18322».avgSecrecyCapacity_nonneg`,
  `Papers.«arxiv-2503.18322».avgSecrecyCapacity_le_logb_one_add_snrMax`,
  `Papers.«arxiv-2503.18322».avgSecrecyCapacity_eq_zero_of_snrMax_le_snrMin`: qualitative
  bounds and vanishing criterion when the eavesdropper support dominates the main user.

## Source correspondence

* `PinchingSecrecy.tex`, Section III.A, equations (7)–(11) (`\label{secrecy}`,
  `\label{secrecy1}`, `\label{finASC}`, `\label{finASC1}`).
-/

public section

namespace Papers.arxiv_2503_18322

open MeasureTheory Real

/-! ### 1. Instantaneous Secrecy Capacity -/

/-- Instantaneous wiretap secrecy capacity `𝒞_s(γ_M, γ_E)` in bps/Hz for legitimate SNR
`γ_M` and eavesdropper SNR `γ_E` (`PinchingSecrecy.tex`, eq. (7)). -/
noncomputable def instSecrecyCapacity (γ_M γ_E : ℝ) : ℝ :=
  if γ_E < γ_M then Real.logb 2 (1 + γ_M) - Real.logb 2 (1 + γ_E) else 0

theorem instSecrecyCapacity_def (γ_M γ_E : ℝ) :
    instSecrecyCapacity γ_M γ_E =
      if γ_E < γ_M then Real.logb 2 (1 + γ_M) - Real.logb 2 (1 + γ_E) else 0 := by
  simp [instSecrecyCapacity]

theorem instSecrecyCapacity_of_lt {γ_M γ_E : ℝ} (h : γ_E < γ_M) :
    instSecrecyCapacity γ_M γ_E = Real.logb 2 (1 + γ_M) - Real.logb 2 (1 + γ_E) := by
  simp [instSecrecyCapacity, h]

theorem instSecrecyCapacity_eq_zero_of_le {γ_M γ_E : ℝ} (h : γ_M ≤ γ_E) :
    instSecrecyCapacity γ_M γ_E = 0 := by
  simp [instSecrecyCapacity, not_lt.mpr h]

/-- For `γ_M > -1` and `γ_E > -1`, `instSecrecyCapacity γ_M γ_E` equals
`max (log₂(1 + γ_M) - log₂(1 + γ_E)) 0`. -/
theorem instSecrecyCapacity_eq_max {γ_M γ_E : ℝ} (hM : -1 < γ_M) (hE : -1 < γ_E) :
    instSecrecyCapacity γ_M γ_E =
      max (Real.logb 2 (1 + γ_M) - Real.logb 2 (1 + γ_E)) 0 := by
  rcases lt_or_ge γ_E γ_M with hlt | hle
  · rw [instSecrecyCapacity_of_lt hlt, max_eq_left]
    have hlog : Real.logb 2 (1 + γ_E) < Real.logb 2 (1 + γ_M) :=
      Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)
    linarith
  · rw [instSecrecyCapacity_eq_zero_of_le hle, max_eq_right]
    have hlog : Real.logb 2 (1 + γ_M) ≤ Real.logb 2 (1 + γ_E) :=
      (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).mpr (by linarith)
    linarith

/-- Nonnegativity of instantaneous secrecy capacity for `γ_M > -1` and `γ_E > -1`. -/
theorem instSecrecyCapacity_nonneg {γ_M γ_E : ℝ} (hM : -1 < γ_M) (hE : -1 < γ_E) :
    0 ≤ instSecrecyCapacity γ_M γ_E := by
  rw [instSecrecyCapacity_eq_max hM hE]
  exact le_max_right _ _

/-- Upper bound `𝒞_s(γ_M, γ_E) ≤ log₂(1 + γ_M)` for nonnegative SNRs `γ_M, γ_E ≥ 0`. -/
theorem instSecrecyCapacity_le_logb {γ_M γ_E : ℝ} (hM : 0 ≤ γ_M) (hE : 0 ≤ γ_E) :
    instSecrecyCapacity γ_M γ_E ≤ Real.logb 2 (1 + γ_M) := by
  rcases lt_or_ge γ_E γ_M with hlt | hle
  · rw [instSecrecyCapacity_of_lt hlt]
    have hlogE : 0 ≤ Real.logb 2 (1 + γ_E) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  · rw [instSecrecyCapacity_eq_zero_of_le hle]
    exact Real.logb_nonneg (by norm_num) (by linarith)

/-- Natural-logarithm form of `instSecrecyCapacity` using `log₂(x) = ln(x) / ln(2)`. -/
theorem instSecrecyCapacity_eq_div_log {γ_M γ_E : ℝ} (hM : -1 < γ_M) (hE : -1 < γ_E) :
    instSecrecyCapacity γ_M γ_E =
      if γ_E < γ_M then (Real.log (1 + γ_M) - Real.log (1 + γ_E)) / Real.log 2 else 0 := by
  have _ := hM
  have _ := hE
  simp only [instSecrecyCapacity, Real.logb]
  split_ifs with hlt
  · ring
  · rfl

/-- Joint Borel measurability of `instSecrecyCapacity`. -/
theorem measurable_instSecrecyCapacity :
    Measurable (Function.uncurry instSecrecyCapacity) := by
  have heq : Function.uncurry instSecrecyCapacity = fun p : ℝ × ℝ ↦
      if p.2 < p.1 then Real.log (1 + p.1) / Real.log 2 - Real.log (1 + p.2) / Real.log 2
      else 0 := by
    ext p
    simp [Function.uncurry, instSecrecyCapacity, Real.logb]
  rw [heq]
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
  fun_prop

/-! ### 2. Average Secrecy Capacity and Integral Reductions -/

/-- Average secrecy capacity `𝒞_s^{ASC}` in bps/Hz over independent pinching-antenna
SNR distributions (`PinchingSecrecy.tex`, eq. (8), `\label{secrecy}`). -/
noncomputable def avgSecrecyCapacity (η γBar_M γBar_E h D_yM D_yE : ℝ) : ℝ :=
  ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
    instSecrecyCapacity p.1 p.2 *
      (snrPdf η γBar_M h D_yM p.1 * snrPdf η γBar_E h D_yE p.2)

theorem avgSecrecyCapacity_def (η γBar_M γBar_E h D_yM D_yE : ℝ) :
    avgSecrecyCapacity η γBar_M γBar_E h D_yM D_yE =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        instSecrecyCapacity p.1 p.2 *
          (snrPdf η γBar_M h D_yM p.1 * snrPdf η γBar_E h D_yE p.2) := by
  simp [avgSecrecyCapacity]

private theorem integrableOn_prod_secrecy_integrand {η γBar_M γBar_E h D_yM D_yE : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hγE : 0 < γBar_E)
    (hh : 0 < h) (hDM : 0 < D_yM) (hDE : 0 < D_yE) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦
        instSecrecyCapacity p.1 p.2 *
          (snrPdf η γBar_M h D_yM p.1 * snrPdf η γBar_E h D_yE p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) volume := by
  let C := Real.logb 2 (1 + snrMax η γBar_M h)
  have hdom_M : IntegrableOn (fun γ_M ↦ C * snrPdf η γBar_M h D_yM γ_M) (Set.Ioi 0) volume :=
    (integrableOn_Ioi_snrPdf hη hγM hh hDM).const_mul C
  have hdom_E : IntegrableOn (snrPdf η γBar_E h D_yE) (Set.Ioi 0) volume :=
    integrableOn_Ioi_snrPdf hη hγE hh hDE
  have hdom : IntegrableOn
      (fun p : ℝ × ℝ ↦ (C * snrPdf η γBar_M h D_yM p.1) * snrPdf η γBar_E h D_yE p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hdom_M.mul_prod hdom_E
  rw [Measure.volume_eq_prod]
  refine hdom.mono' ?_ ?_
  · have hmeas : Measurable (fun p : ℝ × ℝ ↦
        instSecrecyCapacity p.1 p.2 *
          (snrPdf η γBar_M h D_yM p.1 * snrPdf η γBar_E h D_yE p.2)) :=
      (measurable_instSecrecyCapacity.comp measurable_id).mul
        ((measurable_snrPdf η γBar_M h D_yM |>.comp measurable_fst).mul
          (measurable_snrPdf η γBar_E h D_yE |>.comp measurable_snd))
    exact hmeas.aestronglyMeasurable
  · refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp ↦ ?_
    have hp1 : 0 < p.1 := Set.mem_Ioi.mp hp.1
    have hp2 : 0 < p.2 := Set.mem_Ioi.mp hp.2
    have hcs_nonneg : 0 ≤ instSecrecyCapacity p.1 p.2 :=
      instSecrecyCapacity_nonneg (by linarith) (by linarith)
    have hfM_nonneg : 0 ≤ snrPdf η γBar_M h D_yM p.1 := snrPdf_nonneg hη hγM hDM p.1
    have hfE_nonneg : 0 ≤ snrPdf η γBar_E h D_yE p.2 := snrPdf_nonneg hη hγE hDE p.2
    rw [Real.norm_of_nonneg (mul_nonneg hcs_nonneg (mul_nonneg hfM_nonneg hfE_nonneg))]
    rcases le_or_gt p.1 (snrMax η γBar_M h) with hle | hgt
    · have hcs_le : instSecrecyCapacity p.1 p.2 ≤ C := by
        calc
          instSecrecyCapacity p.1 p.2 ≤ Real.logb 2 (1 + p.1) :=
            instSecrecyCapacity_le_logb hp1.le hp2.le
          _ ≤ Real.logb 2 (1 + snrMax η γBar_M h) :=
            (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).mpr (by linarith)
      calc
        instSecrecyCapacity p.1 p.2 *
            (snrPdf η γBar_M h D_yM p.1 * snrPdf η γBar_E h D_yE p.2) ≤
          C * (snrPdf η γBar_M h D_yM p.1 * snrPdf η γBar_E h D_yE p.2) :=
            mul_le_mul_of_nonneg_right hcs_le (mul_nonneg hfM_nonneg hfE_nonneg)
        _ = (C * snrPdf η γBar_M h D_yM p.1) * snrPdf η γBar_E h D_yE p.2 := by ring
    · have hnot : ¬ (snrMin η γBar_M h D_yM ≤ p.1 ∧ p.1 ≤ snrMax η γBar_M h) :=
        fun hmem ↦ not_le.mpr hgt hmem.2
      simp [snrPdf_of_notMem_Icc hnot]

private theorem inner_setIntegral_Ioi_eq_Ioo (η γBar_E h D_yE γ_M : ℝ) :
    ∫ γ_E in Set.Ioi (0 : ℝ),
        instSecrecyCapacity γ_M γ_E * snrPdf η γBar_E h D_yE γ_E =
      (1 / Real.log 2) *
        ∫ γ_E in Set.Ioo (0 : ℝ) γ_M,
          (Real.log (1 + γ_M) - Real.log (1 + γ_E)) * snrPdf η γBar_E h D_yE γ_E := by
  have hind : ∫ γ_E in Set.Ioi (0 : ℝ),
        instSecrecyCapacity γ_M γ_E * snrPdf η γBar_E h D_yE γ_E =
      ∫ γ_E in Set.Ioo (0 : ℝ) γ_M,
        (Real.logb 2 (1 + γ_M) - Real.logb 2 (1 + γ_E)) * snrPdf η γBar_E h D_yE γ_E := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    congr 1
    ext γ_E
    simp only [Set.indicator_apply, Set.mem_Ioi, Set.mem_Ioo]
    by_cases h0 : 0 < γ_E
    · by_cases hlt : γ_E < γ_M
      · simp [h0, hlt, instSecrecyCapacity_of_lt hlt]
      · simp [h0, hlt, instSecrecyCapacity_eq_zero_of_le (not_lt.mp hlt)]
    · simp [h0]
  rw [hind, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun γ_E _ ↦ ?_
  simp only [Real.logb]
  ring

/-- Iterated-integral representation of average secrecy capacity over `γ_M ∈ (0, ∞)` and
`γ_E ∈ (0, γ_M)` (`PinchingSecrecy.tex`, eq. (9), `\label{secrecy1}`). -/
theorem avgSecrecyCapacity_eq_iterated {η γBar_M γBar_E h D_yM D_yE : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hγE : 0 < γBar_E)
    (hh : 0 < h) (hDM : 0 < D_yM) (hDE : 0 < D_yE) :
    avgSecrecyCapacity η γBar_M γBar_E h D_yM D_yE =
      (1 / Real.log 2) *
        ∫ γ_M in Set.Ioi (0 : ℝ),
          snrPdf η γBar_M h D_yM γ_M *
            ∫ γ_E in Set.Ioo (0 : ℝ) γ_M,
              (Real.log (1 + γ_M) - Real.log (1 + γ_E)) * snrPdf η γBar_E h D_yE γ_E := by
  have hint := integrableOn_prod_secrecy_integrand hη hγM hγE hh hDM hDE
  rw [avgSecrecyCapacity_def]
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun γ_M _ ↦ ?_
  have hinner_mul : ∫ γ_E in Set.Ioi (0 : ℝ),
        instSecrecyCapacity γ_M γ_E *
          (snrPdf η γBar_M h D_yM γ_M * snrPdf η γBar_E h D_yE γ_E) =
      snrPdf η γBar_M h D_yM γ_M *
        ∫ γ_E in Set.Ioi (0 : ℝ),
          instSecrecyCapacity γ_M γ_E * snrPdf η γBar_E h D_yE γ_E := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ_E _ ↦ ?_
    ring
  rw [hinner_mul, inner_setIntegral_Ioi_eq_Ioo]
  ring

private theorem inner_setIntegral_Ioo_eq_support {η γBar_E h D_yE : ℝ}
    (hη : 0 < η) (hγE : 0 < γBar_E) (hh : 0 < h) (γ_M : ℝ) :
    ∫ γ_E in Set.Ioo (0 : ℝ) γ_M,
        (Real.log (1 + γ_M) - Real.log (1 + γ_E)) * snrPdf η γBar_E h D_yE γ_E =
      ∫ γ_E in Set.Ioo (snrMin η γBar_E h D_yE) (min γ_M (snrMax η γBar_E h)),
        (Real.log (1 + γ_M) - Real.log (1 + γ_E)) * snrPdf η γBar_E h D_yE γ_E := by
  let aE := snrMin η γBar_E h D_yE
  let bE := snrMax η γBar_E h
  have haE_pos : 0 < aE := snrMin_pos hη hγE hh
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  have hae1 : ∀ᵐ γ_E ∂volume, γ_E ≠ aE :=
    ae_iff.mpr (by simp [ne_eq, Decidable.not_not])
  have hae2 : ∀ᵐ γ_E ∂volume, γ_E ≠ bE :=
    ae_iff.mpr (by simp [ne_eq, Decidable.not_not])
  filter_upwards [hae1, hae2] with γ_E hne1 hne2
  simp only [Set.indicator_apply, Set.mem_Ioo, lt_min_iff]
  by_cases hmem : aE ≤ γ_E ∧ γ_E ≤ bE
  · have hgt_a : aE < γ_E := lt_of_le_of_ne hmem.1 hne1.symm
    have hlt_b : γ_E < bE := lt_of_le_of_ne hmem.2 hne2
    have hpos : 0 < γ_E := lt_trans haE_pos hgt_a
    by_cases hlt_M : γ_E < γ_M
    · simp [aE, bE, hpos, hlt_M, hgt_a, hlt_b]
    · simp [hlt_M]
  · have hzero : snrPdf η γBar_E h D_yE γ_E = 0 := snrPdf_of_notMem_Icc hmem
    simp [hzero]

/-- Support-restricted iterated-integral representation of average secrecy capacity
(`PinchingSecrecy.tex`, eq. (10), `\label{finASC}`). -/
theorem avgSecrecyCapacity_eq_support_iterated {η γBar_M γBar_E h D_yM D_yE : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hγE : 0 < γBar_E)
    (hh : 0 < h) (hDM : 0 < D_yM) (hDE : 0 < D_yE) :
    avgSecrecyCapacity η γBar_M γBar_E h D_yM D_yE =
      (1 / Real.log 2) *
        ∫ γ_M in Set.Ioo (snrMin η γBar_M h D_yM) (snrMax η γBar_M h),
          snrPdf η γBar_M h D_yM γ_M *
            ∫ γ_E in Set.Ioo (snrMin η γBar_E h D_yE) (min γ_M (snrMax η γBar_E h)),
              (Real.log (1 + γ_M) - Real.log (1 + γ_E)) * snrPdf η γBar_E h D_yE γ_E := by
  rw [avgSecrecyCapacity_eq_iterated hη hγM hγE hh hDM hDE]
  congr 1
  let g : ℝ → ℝ := fun γ_M ↦
    ∫ γ_E in Set.Ioo (0 : ℝ) γ_M,
      (Real.log (1 + γ_M) - Real.log (1 + γ_E)) * snrPdf η γBar_E h D_yE γ_E
  have hcomm1 : ∫ γ_M in Set.Ioi (0 : ℝ), snrPdf η γBar_M h D_yM γ_M * g γ_M =
      ∫ γ_M in Set.Ioi (0 : ℝ), g γ_M * snrPdf η γBar_M h D_yM γ_M :=
    setIntegral_congr_fun measurableSet_Ioi fun γ_M _ ↦ mul_comm _ _
  rw [hcomm1, setIntegral_Ioi_mul_snrPdf hη hγM hh g]
  refine setIntegral_congr_fun measurableSet_Ioo fun γ_M _ ↦ ?_
  rw [mul_comm (g γ_M)]
  dsimp [g]
  rw [inner_setIntegral_Ioo_eq_support hη hγE hh γ_M]

/-- Closed-form double-integral expression for average secrecy capacity obtained by
substituting the pinching-antenna SNR PDFs (`PinchingSecrecy.tex`, eq. (11),
`\label{finASC1}`). -/
theorem avgSecrecyCapacity_eq_closed_form {η γBar_M γBar_E h D_yM D_yE : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hγE : 0 < γBar_E)
    (hh : 0 < h) (hDM : 0 < D_yM) (hDE : 0 < D_yE) :
    avgSecrecyCapacity η γBar_M γBar_E h D_yM D_yE =
      (η ^ 2 * γBar_M * γBar_E / (D_yM * D_yE * Real.log 2)) *
        ∫ γ_M in Set.Ioo (snrMin η γBar_M h D_yM) (snrMax η γBar_M h),
          (1 / (γ_M ^ 2 * Real.sqrt (η * γBar_M / γ_M - h ^ 2))) *
            ∫ γ_E in Set.Ioo (snrMin η γBar_E h D_yE) (min γ_M (snrMax η γBar_E h)),
              (Real.log (1 + γ_M) - Real.log (1 + γ_E)) /
                (γ_E ^ 2 * Real.sqrt (η * γBar_E / γ_E - h ^ 2)) := by
  rw [avgSecrecyCapacity_eq_support_iterated hη hγM hγE hh hDM hDE]
  let cM := (1 / D_yM) * (η * γBar_M)
  let cE := (1 / D_yE) * (η * γBar_E)
  have houter :
      ∫ γ_M in Set.Ioo (snrMin η γBar_M h D_yM) (snrMax η γBar_M h),
        snrPdf η γBar_M h D_yM γ_M *
          ∫ γ_E in Set.Ioo (snrMin η γBar_E h D_yE) (min γ_M (snrMax η γBar_E h)),
            (Real.log (1 + γ_M) - Real.log (1 + γ_E)) * snrPdf η γBar_E h D_yE γ_E =
      (cM * cE) *
        ∫ γ_M in Set.Ioo (snrMin η γBar_M h D_yM) (snrMax η γBar_M h),
          (1 / (γ_M ^ 2 * Real.sqrt (η * γBar_M / γ_M - h ^ 2))) *
            ∫ γ_E in Set.Ioo (snrMin η γBar_E h D_yE) (min γ_M (snrMax η γBar_E h)),
              (Real.log (1 + γ_M) - Real.log (1 + γ_E)) /
                (γ_E ^ 2 * Real.sqrt (η * γBar_E / γ_E - h ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun γ_M hγM_mem ↦ ?_
    rw [snrPdf_of_mem_Icc hγM_mem.1.le hγM_mem.2.le]
    have hinner :
        ∫ γ_E in Set.Ioo (snrMin η γBar_E h D_yE) (min γ_M (snrMax η γBar_E h)),
          (Real.log (1 + γ_M) - Real.log (1 + γ_E)) * snrPdf η γBar_E h D_yE γ_E =
        cE *
          ∫ γ_E in Set.Ioo (snrMin η γBar_E h D_yE) (min γ_M (snrMax η γBar_E h)),
            (Real.log (1 + γ_M) - Real.log (1 + γ_E)) /
              (γ_E ^ 2 * Real.sqrt (η * γBar_E / γ_E - h ^ 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun γ_E hγE_mem ↦ ?_
      have hγE_le : γ_E ≤ snrMax η γBar_E h := le_trans hγE_mem.2.le (min_le_right _ _)
      rw [snrPdf_of_mem_Icc hγE_mem.1.le hγE_le]
      dsimp [cE]
      ring
    rw [hinner]
    dsimp [cM, cE]
    ring
  rw [houter]
  dsimp [cM, cE]
  ring

/-! ### 3. Qualitative Bounds and Zero-Secrecy Regime -/

/-- Nonnegativity of average secrecy capacity under positive system parameters. -/
theorem avgSecrecyCapacity_nonneg {η γBar_M γBar_E h D_yM D_yE : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hγE : 0 < γBar_E)
    (hh : 0 < h) (hDM : 0 < D_yM) (hDE : 0 < D_yE) :
    0 ≤ avgSecrecyCapacity η γBar_M γBar_E h D_yM D_yE := by
  rw [avgSecrecyCapacity_eq_iterated hη hγM hγE hh hDM hDE]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine mul_nonneg (by positivity) ?_
  refine setIntegral_nonneg measurableSet_Ioi fun γ_M hγM_pos ↦ ?_
  refine mul_nonneg (snrPdf_nonneg hη hγM hDM γ_M) ?_
  refine setIntegral_nonneg measurableSet_Ioo fun γ_E hγE_mem ↦ ?_
  have hlog_le : Real.log (1 + γ_E) ≤ Real.log (1 + γ_M) :=
    Real.log_le_log (by linarith [hγE_mem.1]) (by linarith [hγE_mem.2])
  exact mul_nonneg (by linarith) (snrPdf_nonneg hη hγE hDE γ_E)

/-- Average secrecy capacity is bounded above by the peak main-user capacity
`log₂(1 + γ_{M,max})`. -/
theorem avgSecrecyCapacity_le_logb_one_add_snrMax {η γBar_M γBar_E h D_yM D_yE : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hγE : 0 < γBar_E)
    (hh : 0 < h) (hDM : 0 < D_yM) (hDE : 0 < D_yE) :
    avgSecrecyCapacity η γBar_M γBar_E h D_yM D_yE ≤
      Real.logb 2 (1 + snrMax η γBar_M h) := by
  let C := Real.logb 2 (1 + snrMax η γBar_M h)
  have hdom_M : IntegrableOn (fun γ_M ↦ C * snrPdf η γBar_M h D_yM γ_M) (Set.Ioi 0) volume :=
    (integrableOn_Ioi_snrPdf hη hγM hh hDM).const_mul C
  have hdom_E : IntegrableOn (snrPdf η γBar_E h D_yE) (Set.Ioi 0) volume :=
    integrableOn_Ioi_snrPdf hη hγE hh hDE
  have hdom : IntegrableOn
      (fun p : ℝ × ℝ ↦ (C * snrPdf η γBar_M h D_yM p.1) * snrPdf η γBar_E h D_yE p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hdom_M.mul_prod hdom_E
  have hint := integrableOn_prod_secrecy_integrand hη hγM hγE hh hDM hDE
  rw [avgSecrecyCapacity_def]
  rw [Measure.volume_eq_prod] at hint ⊢
  have hmono :
      (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        instSecrecyCapacity p.1 p.2 *
          (snrPdf η γBar_M h D_yM p.1 * snrPdf η γBar_E h D_yE p.2) ∂volume.prod volume) ≤
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        (C * snrPdf η γBar_M h D_yM p.1) * snrPdf η γBar_E h D_yE p.2 ∂volume.prod volume := by
    refine setIntegral_mono_on hint hdom (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp ↦ ?_
    have hp1 : 0 < p.1 := Set.mem_Ioi.mp hp.1
    have hp2 : 0 < p.2 := Set.mem_Ioi.mp hp.2
    have hfM_nonneg : 0 ≤ snrPdf η γBar_M h D_yM p.1 := snrPdf_nonneg hη hγM hDM p.1
    have hfE_nonneg : 0 ≤ snrPdf η γBar_E h D_yE p.2 := snrPdf_nonneg hη hγE hDE p.2
    rcases le_or_gt p.1 (snrMax η γBar_M h) with hle | hgt
    · have hcs_le : instSecrecyCapacity p.1 p.2 ≤ C := by
        calc
          instSecrecyCapacity p.1 p.2 ≤ Real.logb 2 (1 + p.1) :=
            instSecrecyCapacity_le_logb hp1.le hp2.le
          _ ≤ Real.logb 2 (1 + snrMax η γBar_M h) :=
            (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).mpr (by linarith)
      calc
        instSecrecyCapacity p.1 p.2 *
            (snrPdf η γBar_M h D_yM p.1 * snrPdf η γBar_E h D_yE p.2) ≤
          C * (snrPdf η γBar_M h D_yM p.1 * snrPdf η γBar_E h D_yE p.2) :=
            mul_le_mul_of_nonneg_right hcs_le (mul_nonneg hfM_nonneg hfE_nonneg)
        _ = (C * snrPdf η γBar_M h D_yM p.1) * snrPdf η γBar_E h D_yE p.2 := by ring
    · have hnot : ¬ (snrMin η γBar_M h D_yM ≤ p.1 ∧ p.1 ≤ snrMax η γBar_M h) :=
        fun hmem ↦ not_le.mpr hgt hmem.2
      simp [snrPdf_of_notMem_Icc hnot]
  rw [setIntegral_prod_mul (fun γ_M ↦ C * snrPdf η γBar_M h D_yM γ_M) (snrPdf η γBar_E h D_yE),
    integral_const_mul, integral_snrPdf_eq_one hη hγM hh hDM,
    integral_snrPdf_eq_one hη hγE hh hDE] at hmono
  simpa [C] using hmono

/-- When the maximum legitimate SNR does not exceed the minimum eavesdropper SNR
(`γ_{M,max} ≤ γ_{E,min}`), the average secrecy capacity vanishes identically. -/
theorem avgSecrecyCapacity_eq_zero_of_snrMax_le_snrMin {η γBar_M γBar_E h D_yM D_yE : ℝ}
    (hη : 0 < η) (hγM : 0 < γBar_M) (hγE : 0 < γBar_E)
    (hh : 0 < h) (hDM : 0 < D_yM) (hDE : 0 < D_yE)
    (hle : snrMax η γBar_M h ≤ snrMin η γBar_E h D_yE) :
    avgSecrecyCapacity η γBar_M γBar_E h D_yM D_yE = 0 := by
  rw [avgSecrecyCapacity_eq_support_iterated hη hγM hγE hh hDM hDE]
  have hzero :
      ∫ γ_M in Set.Ioo (snrMin η γBar_M h D_yM) (snrMax η γBar_M h),
        snrPdf η γBar_M h D_yM γ_M *
          ∫ γ_E in Set.Ioo (snrMin η γBar_E h D_yE) (min γ_M (snrMax η γBar_E h)),
            (Real.log (1 + γ_M) - Real.log (1 + γ_E)) * snrPdf η γBar_E h D_yE γ_E = 0 := by
    have hcongr :
        ∫ γ_M in Set.Ioo (snrMin η γBar_M h D_yM) (snrMax η γBar_M h),
          snrPdf η γBar_M h D_yM γ_M *
            ∫ γ_E in Set.Ioo (snrMin η γBar_E h D_yE) (min γ_M (snrMax η γBar_E h)),
              (Real.log (1 + γ_M) - Real.log (1 + γ_E)) * snrPdf η γBar_E h D_yE γ_E =
        ∫ _ in Set.Ioo (snrMin η γBar_M h D_yM) (snrMax η γBar_M h), (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun γ_M hγM_mem ↦ ?_
      have hmin_le : min γ_M (snrMax η γBar_E h) ≤ snrMin η γBar_E h D_yE :=
        le_trans (min_le_left _ _) (le_trans hγM_mem.2.le hle)
      rw [Set.Ioo_eq_empty_of_le hmin_le, setIntegral_empty, mul_zero]
    rw [hcongr, integral_zero]
  rw [hzero, mul_zero]

end Papers.arxiv_2503_18322
