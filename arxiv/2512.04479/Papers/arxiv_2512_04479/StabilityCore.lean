module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479
   (v2), https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.CrackRegularity
public import Papers.arxiv_2512_04479.CriterionOneApproximation
public import Papers.arxiv_2512_04479.HardyApproximation
public import Papers.arxiv_2512_04479.SobolevCompactness

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Clopen
import Papers.arxiv_2512_04479.StabilityGluing
import TauCeti.Analysis.Sobolev.Wkp.Interval

/-!
# Necessary and Sufficient Conditions for Local Stability (Criteria 1 and 2)

Necessary and sufficient second-order stability conditions for equilibria of the regularized
inverse-deformation fracture energy $E^*_\varepsilon$, both in the absence of irreversibility
(Section 4.2 Criterion 1, Theorem 4.1 `\label{c1th}`) and in the presence of irreversibility
(Section 4.3 Criterion 2, Theorem 4.2 `\label{stabth}`, and Corollary 4.1 `\label{cor1}`), proved
under standard Lean axioms via Fréchet Taylor expansion, Hardy-cutoff approximation, Sobolev
compactness, crack-face jump estimates, and component-wise `H²` restriction.

## Main results

* `Papers.arxiv_2512_04479.secondVariation_nonneg_of_isUnrestrictedLocalMin`,
  `Papers.arxiv_2512_04479.isUnrestrictedLocalMin_of_pos_secondVariation`.
* `Papers.arxiv_2512_04479.secondVariation_nonneg_of_isLocallyStable`,
  `Papers.arxiv_2512_04479.isLocallyStable_of_pos_secondVariation_reduced`,
  `Papers.arxiv_2512_04479.isLocallyStable_of_pos_secondVariation_admissible`.
* `Papers.arxiv_2512_04479.exists_finite_goodSet_partition`,
  `Papers.arxiv_2512_04479.isLocallyStable_of_component_pos_secondVariation`.

## Source correspondence

* `1D_Dissipation.tex`:
  * Section 4.2 Criterion 1, Theorem 4.1:
    `secondVariation_nonneg_of_isUnrestrictedLocalMin`,
    `isUnrestrictedLocalMin_of_pos_secondVariation`.
  * Section 4.3 Criterion 2, Theorem 4.2:
    `secondVariation_nonneg_of_isLocallyStable`,
    `isLocallyStable_of_pos_secondVariation_reduced`,
    `isLocallyStable_of_pos_secondVariation_admissible`.
  * Section 4.3 Criterion 2, Corollary 4.1: `exists_finite_goodSet_partition`,
    `isLocallyStable_of_component_pos_secondVariation`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology

namespace Papers.arxiv_2512_04479

section StabilityCore

variable {lam : ℝ}

private lemma admissible_ball_of_strain_zero_nhd (hlam : 0 < lam) {h φ : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) (hφ_test : φ ∈ testSubmodule hlam)
    {U_B : Set ℝ} (hUB_open : IsOpen U_B) (hB_UB : brokenSet hlam h ⊆ U_B)
    (hφ_str : ∀ y ∈ U_B ∩ Icc 0 lam, invDefStrain hlam φ y = 0) :
    ∃ α₀ > (0 : ℝ), ∀ α : ℝ, |α| ≤ α₀ → h + α • φ ∈ admissibleSet hlam := by
  obtain ⟨hh0, hhl, hh_str⟩ := (mem_admissibleSet_iff hlam h).1 hh
  let K_good : Set ℝ := Icc 0 lam \ U_B
  have hKg_comp : IsCompact K_good :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.sdiff hUB_open) sdiff_subset
  have hKg_pos : ∀ y ∈ K_good, 0 < invDefStrain hlam h y := fun y hy ↦
    lt_of_le_of_ne (hh_str y hy.1) fun h0 ↦
      hy.2 (hB_UB ((mem_brokenSet_iff hlam h y).2 ⟨hy.1, h0.symm⟩))
  obtain ⟨m_str, hm_str⟩ : ∃ m > (0 : ℝ), ∀ y ∈ K_good, m ≤ invDefStrain hlam h y := by
    rcases K_good.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, zero_lt_one, fun y hy ↦ by simp [hemp] at hy⟩
    · obtain ⟨y₀, hy₀, hmin_y⟩ := hKg_comp.exists_isMinOn hne
        (continuous_invDefStrain hlam h).continuousOn
      exact ⟨invDefStrain hlam h y₀, hKg_pos y₀ hy₀, fun y hy ↦ hmin_y hy⟩
  let M_φ : ℝ := ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam‖ * ‖φ‖ + 1
  have hMφ_pos : 0 < M_φ := by dsimp [M_φ]; positivity
  let α₀ : ℝ := m_str / M_φ
  have hα₀_pos : 0 < α₀ := div_pos hm_str.1 hMφ_pos
  refine ⟨α₀, hα₀_pos, fun α hα ↦ ?_⟩
  have hstr_α : ∀ y ∈ Icc 0 lam, 0 ≤ invDefStrain hlam (h + α • φ) y := by
    intro y hy
    rw [invDefStrain_add, invDefStrain_smul]
    by_cases hyU : y ∈ U_B
    · rw [hφ_str y ⟨hyU, hy⟩, mul_zero, add_zero]; exact hh_str y hy
    · have h1 : m_str ≤ invDefStrain hlam h y := hm_str.2 y ⟨hy, hyU⟩
      have h2 : |invDefStrain hlam φ y| ≤ M_φ := by
        have := Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam φ y
        dsimp [M_φ]; linarith
      have h3 : |α * invDefStrain hlam φ y| ≤ m_str := by
        rw [abs_mul]
        calc |α| * |invDefStrain hlam φ y| ≤ α₀ * M_φ :=
              mul_le_mul hα h2 (abs_nonneg _) hα₀_pos.le
          _ = m_str := div_mul_cancel₀ _ hMφ_pos.ne'
      linarith [(abs_le.1 h3).1]
  obtain ⟨hφ0_end, hφl_end⟩ := (mem_testSubmodule_iff hlam φ).1 hφ_test
  exact (mem_admissibleSet_iff hlam (h + α • φ)).2
    ⟨by rw [invDefVal_add, invDefVal_smul, hh0, hφ0_end]; ring,
     by rw [invDefVal_add, invDefVal_smul, hhl, hφl_end]; ring, hstr_α⟩

private lemma secondVariation_nonneg_along_admissible_ray {ε : ℝ} {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h φ : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {U : Set (BarH2 lam)} (hUo : IsOpen U) (hhU : h ∈ U)
    {α₀ : ℝ} (hα₀_pos : 0 < α₀)
    (hadm : ∀ α : ℝ, |α| ≤ α₀ → h + α • φ ∈ admissibleSet hlam)
    (hmin : ∀ α : ℝ, 0 < α → α ≤ α₀ → h + α • φ ∈ U →
      invEnergy ε W_star hlam h ≤ invEnergy ε W_star hlam (h + α • φ)) :
    0 ≤ secondVariation ε W_star hlam h φ := by
  obtain ⟨_, heq_var⟩ := (isEquilibrium_def ε W_star hlam h).1 heq
  have hfv0 : firstVariation ε W_star hlam h φ = 0 := by
    have hpos1 := heq_var (h + α₀ • φ) (hadm α₀ (by rw [abs_of_pos hα₀_pos]))
    have hpos2 := heq_var (h + (-α₀) • φ) (hadm (-α₀) (by rw [abs_neg, abs_of_pos hα₀_pos]))
    rw [add_sub_cancel_left, firstVariation_smul_right] at hpos1 hpos2
    nlinarith
  obtain ⟨r_U, hrU_pos, hball_U⟩ := Metric.isOpen_iff.1 hUo h hhU
  by_contra hneg; push Not at hneg
  let δ_t : ℝ := (-secondVariation ε W_star hlam h φ) / (4 * (‖φ‖ ^ 2 + 1))
  have hδt_pos : 0 < δ_t := div_pos (neg_pos.2 hneg) (by positivity)
  obtain ⟨r_t, hrt_pos, htay⟩ := invEnergy_second_order_taylor ε hWs hlam h hδt_pos
  let α : ℝ := min (α₀ / 2) (min (r_U / (2 * (‖φ‖ + 1))) (r_t / (2 * (‖φ‖ + 1))))
  have hα_pos : 0 < α := lt_min (half_pos hα₀_pos)
    (lt_min (div_pos hrU_pos (by positivity)) (div_pos hrt_pos (by positivity)))
  have hα_norm : ‖α • φ‖ < min r_U r_t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
    have hdiv : ∀ x : ℝ, 0 < x → α ≤ x / (2 * (‖φ‖ + 1)) → α * ‖φ‖ < x := fun x hx hle ↦ by
      have h1 : α * ‖φ‖ ≤ x / (2 * (‖φ‖ + 1)) * ‖φ‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      have h2 : x / (2 * (‖φ‖ + 1)) * ‖φ‖ < x := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg φ]
      linarith
    exact lt_min (hdiv r_U hrU_pos ((min_le_right _ _).trans (min_le_left _ _)))
      (hdiv r_t hrt_pos ((min_le_right _ _).trans (min_le_right _ _)))
  have hmemU : h + α • φ ∈ U := hball_U (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hα_norm.trans_le (min_le_left _ _))
  have he_ge := hmin α hα_pos ((min_le_left _ _).trans (half_lt_self hα₀_pos).le) hmemU
  have ht_le := htay (α • φ) (hα_norm.trans_le (min_le_right _ _)).le
  rw [firstVariation_smul_right, hfv0, mul_zero, secondVariation_smul_right] at ht_le
  have hδ_bound : δ_t * ‖α • φ‖ ^ 2 ≤ (-secondVariation ε W_star hlam h φ) / 4 * α ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow]
    dsimp [δ_t]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg α, sq_nonneg ‖φ‖, neg_pos.2 hneg]
  have h1 := (abs_le.1 ht_le).2
  nlinarith [sq_pos_of_pos hα_pos]

private lemma secondVariation_nonneg_of_approx {ε : ℝ} {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h η : BarH2 lam}
    (happrox : ∀ γ > (0 : ℝ), ∃ φ : BarH2 lam,
      ‖φ - η‖ ≤ γ ∧ 0 ≤ secondVariation ε W_star hlam h φ) :
    0 ≤ secondVariation ε W_star hlam h η := by
  by_contra hneg; push Not at hneg
  obtain ⟨K_sv, hKsv_pos, hbilin_le⟩ := exists_secondVariationBilin_bound hWs hlam h
  let γ : ℝ := min 1 ((-secondVariation ε W_star hlam h η) / (4 * K_sv * (2 * ‖η‖ + 1) + 1))
  have hγ_pos : 0 < γ := lt_min zero_lt_one (div_pos (neg_pos.2 hneg) (by positivity))
  obtain ⟨φ, hφ_close, hφ_sv⟩ := happrox γ hγ_pos
  have hdiff_eq : secondVariation ε W_star hlam h φ - secondVariation ε W_star hlam h η =
      2 * secondVariationBilin ε W_star hlam h η (φ - η) +
        secondVariationBilin ε W_star hlam h (φ - η) (φ - η) := by
    have hsplit : φ = η + (φ - η) := by abel
    conv_lhs => rw [hsplit]
    rw [secondVariation_add ε hWs hlam h η (φ - η), secondVariationBilin_self]; ring
  have hφ_sub_le : ‖φ - η‖ ≤ 1 := hφ_close.trans (min_le_left _ _)
  have hdiff_abs : |secondVariation ε W_star hlam h φ - secondVariation ε W_star hlam h η| ≤
      (-secondVariation ε W_star hlam h η) / 2 := by
    rw [hdiff_eq]
    have h1 : |2 * secondVariationBilin ε W_star hlam h η (φ - η) +
          secondVariationBilin ε W_star hlam h (φ - η) (φ - η)| ≤
        2 * (K_sv * ‖η‖ * ‖φ - η‖) + K_sv * ‖φ - η‖ * ‖φ - η‖ :=
      (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact mul_le_mul_of_nonneg_left (hbilin_le η (φ - η)) (by norm_num))
        (hbilin_le (φ - η) (φ - η)))
    have h2 : K_sv * ‖φ - η‖ * ‖φ - η‖ ≤ K_sv * 1 * ‖φ - η‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ_sub_le hKsv_pos.le) (norm_nonneg _)
    have h3 : K_sv * (2 * ‖η‖ + 1) * ‖φ - η‖ ≤ (-secondVariation ε W_star hlam h η) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left (hφ_close.trans (min_le_right _ _))
        (by positivity : 0 ≤ K_sv * (2 * ‖η‖ + 1))
      rw [mul_div_assoc', le_div_iff₀ (by positivity)] at hmul
      have hA_nn : 0 ≤ K_sv * (2 * ‖η‖ + 1) := by positivity
      have hsv_pos : 0 < -secondVariation ε W_star hlam h η := neg_pos.2 hneg
      nlinarith
    linarith
  linarith [(abs_le.1 hdiff_abs).2]

/-- **Theorem 4.2 (`\label{stabth}`, Criterion 2 necessary stability condition)**: if
`h ∈ BarH2 lam` is a locally stable equilibrium (`IsLocallyStable` and `IsEquilibrium`), then the
second variation is nonnegative for every admissible variation `η ∈ admissibleVariations hlam h`
satisfying `η' = 0` on `brokenSet hlam h`. -/
theorem secondVariation_nonneg_of_isLocallyStable {ε : ℝ} {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (hstab : IsLocallyStable ε W_star hlam h) (heq : IsEquilibrium ε W_star hlam h)
    {η : BarH2 lam} (hη : η ∈ admissibleVariations hlam h)
    (hη' : ∀ y ∈ brokenSet hlam h, invDefStrain hlam η y = 0) :
    0 ≤ secondVariation ε W_star hlam h η := by
  have hη_red : η ∈ reducedVariations hlam h :=
    mem_reducedVariations_of_strain_zero hlam h hη hη'
  obtain ⟨hh, U, hUo, _, hhU, hmin⟩ := (isLocallyStable_def ε W_star hlam h).1 hstab
  refine secondVariation_nonneg_of_approx hWs hlam fun γ hγ ↦ ?_
  obtain ⟨φ, hφ_red, hφ_close, U_B, hUB_open, hB_UB, hφ0⟩ :=
    exists_supported_goodSet_approx hlam hh hη_red hγ
  have hφ_test : φ ∈ testSubmodule hlam :=
    ((mem_admissibleVariations_iff hlam h φ).1
      ((mem_reducedVariations_iff hlam h φ).1 hφ_red).1).1
  obtain ⟨α₀, hα₀, hadm⟩ := admissible_ball_of_strain_zero_nhd hlam hh hφ_test hUB_open hB_UB
    fun y hy ↦ (hφ0 y hy).2
  refine ⟨φ, hφ_close, secondVariation_nonneg_along_admissible_ray hWs hlam heq hUo hhU hα₀ hadm
    fun α hα_pos hα_le hmemU ↦ ?_⟩
  have hα_abs : |α| ≤ α₀ := by rw [abs_of_pos hα_pos]; exact hα_le
  have hcr : crackSet hlam h ⊆ crackSet hlam (h + α • φ) := fun x hx ↦ by
    obtain ⟨y, hyB, rfl⟩ := (mem_crackSet_iff hlam h x).1 hx
    obtain ⟨hyIcc, hyH0⟩ := (mem_brokenSet_iff hlam h y).1 hyB
    refine (mem_crackSet_iff hlam (h + α • φ) _).2 ⟨y,
      (mem_brokenSet_iff hlam (h + α • φ) y).2 ⟨hyIcc, ?_⟩, ?_⟩
    · rw [invDefStrain_add, invDefStrain_smul, hyH0, (hφ0 y ⟨hB_UB hyB, hyIcc⟩).2]; ring
    · rw [invDefVal_add, invDefVal_smul, (hφ0 y ⟨hB_UB hyB, hyIcc⟩).1]; ring
  exact hmin (h + α • φ) ⟨hmemU, hadm α hα_abs⟩ hcr

/-- **Theorem 4.1 (`\label{c1th}`, Criterion 1 necessary stability condition)**: every unrestricted
local minimizer `h` on `admissibleSet hlam` satisfying `IsEquilibrium` has nonnegative second
variation along all Criterion 1 admissible variations `η ∈ admissibleVariationsOne hlam h`
satisfying `η' = 0` on `brokenSet hlam h`. -/
theorem secondVariation_nonneg_of_isUnrestrictedLocalMin {ε : ℝ} {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (hmin_u : IsUnrestrictedLocalMin ε W_star hlam h) (heq : IsEquilibrium ε W_star hlam h)
    {η : BarH2 lam} (hη : η ∈ admissibleVariationsOne hlam h)
    (hη' : ∀ y ∈ brokenSet hlam h, invDefStrain hlam η y = 0) :
    0 ≤ secondVariation ε W_star hlam h η := by
  obtain ⟨hh, U, hUo, _, hhU, hmin⟩ := (isUnrestrictedLocalMin_def ε W_star hlam h).1 hmin_u
  have hη_test : η ∈ testSubmodule hlam := ((mem_admissibleVariationsOne_iff hlam h η).1 hη).1
  refine secondVariation_nonneg_of_approx hWs hlam fun γ hγ ↦ ?_
  obtain ⟨φ, hφ_test, hφ_close, U_B, hUB_open, hB_UB, hφ0⟩ :=
    exists_supported_strain_goodSet_approx hlam hh hη_test hη' hγ
  obtain ⟨α₀, hα₀, hadm⟩ := admissible_ball_of_strain_zero_nhd hlam hh hφ_test hUB_open hB_UB hφ0
  exact ⟨φ, hφ_close, secondVariation_nonneg_along_admissible_ray hWs hlam heq hUo hhU hα₀ hadm
    fun α hα_pos hα_le hmemU ↦
      hmin (h + α • φ) ⟨hmemU, hadm α (by rw [abs_of_pos hα_pos]; exact hα_le)⟩⟩

theorem broken_component_endpoints (hlam : 0 < lam) (h : BarH2 lam)
    {y₀ : ℝ} (hy₀ : y₀ ∈ brokenSet hlam h) :
    ∃ a b : ℝ, a ∈ Icc 0 y₀ ∧ b ∈ Icc y₀ lam ∧ Icc a b ⊆ brokenSet hlam h ∧
      (∀ l ∈ Icc 0 y₀, Icc l y₀ ⊆ brokenSet hlam h → a ≤ l) ∧
      (∀ r ∈ Icc y₀ lam, Icc y₀ r ⊆ brokenSet hlam h → r ≤ b) ∧
      (a = 0 ∨ a ∈ crackFaces hlam h) ∧ (b = lam ∨ b ∈ crackFaces hlam h) := by
  have hy₀_mem := (mem_brokenSet_iff hlam h y₀).1 hy₀
  let L : Set ℝ := {l ∈ Icc 0 y₀ | Icc l y₀ ⊆ brokenSet hlam h}
  let R : Set ℝ := {r ∈ Icc y₀ lam | Icc y₀ r ⊆ brokenSet hlam h}
  have hy₀L : y₀ ∈ L := ⟨⟨hy₀_mem.1.1, le_rfl⟩, by simp [Icc_self, hy₀]⟩
  have hy₀R : y₀ ∈ R := ⟨⟨le_rfl, hy₀_mem.1.2⟩, by simp [Icc_self, hy₀]⟩
  have hbddL : BddBelow L := ⟨0, fun _ hl ↦ hl.1.1⟩
  have hbddR : BddAbove R := ⟨lam, fun _ hr ↦ hr.1.2⟩
  let a := sInf L
  let b := sSup R
  have ha_le : a ≤ y₀ := csInf_le hbddL hy₀L
  have ha_ge : 0 ≤ a := le_csInf ⟨y₀, hy₀L⟩ fun _ hl ↦ hl.1.1
  have hb_ge : y₀ ≤ b := le_csSup hbddR hy₀R
  have hb_le : b ≤ lam := csSup_le ⟨y₀, hy₀R⟩ fun _ hr ↦ hr.1.2
  have ha_Icc : Icc a y₀ ⊆ brokenSet hlam h := by
    rcases eq_or_lt_of_le ha_le with heq | hlt
    · rw [heq, Icc_self]; exact singleton_subset_iff.2 hy₀
    · have hIoc : Ioc a y₀ ⊆ brokenSet hlam h := fun z hz ↦
        let ⟨_, hlL, hlz⟩ := (csInf_lt_iff hbddL ⟨y₀, hy₀L⟩).1 hz.1; hlL.2 ⟨hlz.le, hz.2⟩
      rw [← closure_Ioc hlt.ne]
      exact (closure_mono hIoc).trans (isClosed_brokenSet hlam h).closure_eq.subset
  have hb_Icc : Icc y₀ b ⊆ brokenSet hlam h := by
    rcases eq_or_lt_of_le hb_ge with heq | hlt
    · rw [← heq, Icc_self]; exact singleton_subset_iff.2 hy₀
    · have hIco : Ico y₀ b ⊆ brokenSet hlam h := fun z hz ↦
        let ⟨_, hrR, hzr⟩ := (lt_csSup_iff hbddR ⟨y₀, hy₀R⟩).1 hz.2; hrR.2 ⟨hz.1, hzr.le⟩
      rw [← closure_Ico hlt.ne]
      exact (closure_mono hIco).trans (isClosed_brokenSet hlam h).closure_eq.subset
  have hab_Icc : Icc a b ⊆ brokenSet hlam h := fun y hy ↦
    (le_or_gt y y₀).elim (fun hle ↦ ha_Icc ⟨hy.1, hle⟩) fun hgt ↦ hb_Icc ⟨hgt.le, hy.2⟩
  have ha_end : a = 0 ∨ a ∈ crackFaces hlam h := by
    rcases eq_or_lt_of_le ha_ge with heq | hgt
    · exact Or.inl heq.symm
    · have ha_m := (mem_brokenSet_iff hlam h a).1 (ha_Icc ⟨le_rfl, ha_le⟩)
      refine Or.inr ((mem_crackFaces_iff hlam h a).2 ⟨ha_m.1, ha_m.2, fun ⟨α, hα, hall⟩ ↦ ?_⟩)
      have ha₁_lt : max 0 (a - α) < a := max_lt hgt (by linarith)
      refine ha₁_lt.not_ge (csInf_le hbddL
        ⟨⟨le_max_left _ _, ha₁_lt.le.trans ha_le⟩, fun y hy ↦ ?_⟩)
      rcases lt_or_ge y a with hylt | hyge
      · have hyIcc : y ∈ Icc 0 lam := ⟨(le_max_left _ _).trans hy.1, hy.2.trans hy₀_mem.1.2⟩
        exact (mem_brokenSet_iff hlam h y).2
          ⟨hyIcc, hall y ⟨⟨(le_max_right _ _).trans hy.1, by linarith⟩, hyIcc⟩⟩
      · exact ha_Icc ⟨hyge, hy.2⟩
  have hb_end : b = lam ∨ b ∈ crackFaces hlam h := by
    rcases eq_or_lt_of_le hb_le with heq | hlt
    · exact Or.inl heq
    · have hb_m := (mem_brokenSet_iff hlam h b).1 (hb_Icc ⟨hb_ge, le_rfl⟩)
      refine Or.inr ((mem_crackFaces_iff hlam h b).2 ⟨hb_m.1, hb_m.2, fun ⟨α, hα, hall⟩ ↦ ?_⟩)
      have hb₁_gt : b < min lam (b + α) := lt_min hlt (by linarith)
      refine hb₁_gt.not_ge (le_csSup hbddR
        ⟨⟨hb_ge.trans hb₁_gt.le, min_le_left _ _⟩, fun y hy ↦ ?_⟩)
      rcases le_or_gt y b with hyle | hygt
      · exact hb_Icc ⟨hy.1, hyle⟩
      · have hyIcc : y ∈ Icc 0 lam := ⟨hy₀_mem.1.1.trans hy.1, hy.2.trans (min_le_left _ _)⟩
        exact (mem_brokenSet_iff hlam h y).2
          ⟨hyIcc, hall y ⟨⟨by linarith, hy.2.trans (min_le_right _ _)⟩, hyIcc⟩⟩
  exact ⟨a, b, ⟨ha_ge, ha_le⟩, ⟨hb_ge, hb_le⟩, hab_Icc,
    fun l hl1 hl2 ↦ csInf_le hbddL ⟨hl1, hl2⟩, fun r hr1 hr2 ↦ le_csSup hbddR ⟨hr1, hr2⟩,
    ha_end, hb_end⟩

theorem brokenSet_subset_closure_interior (hlam : 0 < lam) {h : BarH2 lam}
    (hnd : HasNondegenerateCracks hlam h) :
    brokenSet hlam h ⊆ closure (interior (brokenSet hlam h)) := by
  intro y hy
  obtain ⟨hyIcc, hy0⟩ := (mem_brokenSet_iff hlam h y).1 hy
  by_cases hyC : y ∈ crackFaces hlam h
  · obtain ⟨α, hα, _, hor⟩ := (hasNondegenerateCracks_def hlam h).1 hnd y hyC
    rcases hor with ⟨hBR, _⟩ | ⟨hBL, _⟩
    · have hsub : Ioo y (y + α) ⊆ interior (brokenSet hlam h) :=
        isOpen_Ioo.subset_interior_iff.2 (Ioo_subset_Ico_self.trans hBR)
      exact closure_mono hsub (closure_Ioo (by linarith : y ≠ y + α) ▸
        left_mem_Icc.2 (by linarith))
    · have hsub : Ioo (y - α) y ⊆ interior (brokenSet hlam h) :=
        isOpen_Ioo.subset_interior_iff.2 (Ioo_subset_Ioc_self.trans hBL)
      exact closure_mono hsub (closure_Ioo (by linarith : y - α ≠ y) ▸
        right_mem_Icc.2 (by linarith))
  · have hnot : ¬ ¬ ∃ α > 0,
        ∀ z ∈ Icc (y - α) (y + α) ∩ Icc 0 lam, invDefStrain hlam h z = 0 :=
      fun hno ↦ hyC ((mem_crackFaces_iff hlam h y).2 ⟨hyIcc, hy0, hno⟩)
    obtain ⟨α, hα, hall⟩ := not_not.1 hnot
    let a := max 0 (y - α)
    let b := min lam (y + α)
    have hab : a < b := max_lt (lt_min hlam (by linarith [hyIcc.1]))
      (lt_min (by linarith [hyIcc.2]) (by linarith))
    have hsub : Ioo a b ⊆ interior (brokenSet hlam h) :=
      isOpen_Ioo.subset_interior_iff.2 fun z hz ↦ by
        have hzIcc : z ∈ Icc 0 lam :=
          ⟨(le_max_left 0 _).trans hz.1.le, hz.2.le.trans (min_le_left lam _)⟩
        exact (mem_brokenSet_iff hlam h z).2 ⟨hzIcc, hall z
          ⟨⟨(le_max_right _ _).trans hz.1.le, hz.2.le.trans (min_le_right _ _)⟩, hzIcc⟩⟩
    exact closure_mono hsub (closure_Ioo hab.ne ▸
      ⟨max_le hyIcc.1 (by linarith), le_min hyIcc.2 (by linarith)⟩)

private lemma hasDerivAt_invDefStrain_on_Ioo {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) {y : ℝ} (hy : y ∈ Ioo 0 lam) :
    HasDerivAt (invDefStrain hlam h) (iteratedDeriv 2 (invDefVal hlam h) y) y := by
  have hc2_Ioo : ContDiffOn ℝ 2 (invDefVal hlam h) (Ioo 0 lam) :=
    (contDiffOn_two_Icc_of_isMeasureEquilibrium hε hWs hlam hm).mono Ioo_subset_Icc_self
  have hc1_d : ContDiffOn ℝ 1 (deriv (invDefVal hlam h)) (Ioo 0 lam) :=
    hc2_Ioo.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl
  have hc1_strain : ContDiffOn ℝ 1 (invDefStrain hlam h) (Ioo 0 lam) :=
    hc1_d.congr fun t ht ↦ (hasDerivAt_invDefVal hlam h ht).deriv.symm
  have hnhds : deriv (invDefVal hlam h) =ᶠ[𝓝 y] invDefStrain hlam h :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
      (hasDerivAt_invDefVal hlam h ht).deriv
  have hd_strain : DifferentiableAt ℝ (invDefStrain hlam h) y :=
    (hc1_strain.contDiffAt (Ioo_mem_nhds hy.1 hy.2)).differentiableAt one_ne_zero
  have heq_d2 : iteratedDeriv 2 (invDefVal hlam h) y = deriv (invDefStrain hlam h) y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hnhds.deriv_eq]
  rw [heq_d2]
  exact hd_strain.hasDerivAt

private lemma good_second_deriv_props {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) {a b : ℝ}
    (hGL : Ioo a b ⊆ goodSet hlam h) :
    ContinuousOn (iteratedDeriv 2 (invDefVal hlam h)) (Ioo 0 lam) ∧
      ∀ t ∈ Ioo a b, HasDerivAt (iteratedDeriv 2 (invDefVal hlam h))
        (iteratedDeriv 3 (invDefVal hlam h) t) t := by
  have heq : deriv (deriv (invDefVal hlam h)) = iteratedDeriv 2 (invDefVal hlam h) := by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hc2_Ioo : ContDiffOn ℝ 2 (invDefVal hlam h) (Ioo 0 lam) :=
    (contDiffOn_two_Icc_of_isMeasureEquilibrium hε hWs hlam hm).mono Ioo_subset_Icc_self
  have hK₂_cont : ContinuousOn (iteratedDeriv 2 (invDefVal hlam h)) (Ioo 0 lam) := by
    have hcd0 : ContDiffOn ℝ 0 (deriv (deriv (invDefVal hlam h))) (Ioo 0 lam) :=
      (hc2_Ioo.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl).deriv_of_isOpen isOpen_Ioo (m := 0)
        le_rfl
    exact heq ▸ hcd0.continuousOn
  have hc4 := contDiffOn_four_goodSet_of_isMeasureEquilibrium hε hWs hlam hm hGL isOpen_Ioo
    isPreconnected_Ioo
  have hcd2 : ContDiffOn ℝ 2 (iteratedDeriv 2 (invDefVal hlam h)) (Ioo a b) :=
    heq ▸ ((hc4.deriv_of_isOpen isOpen_Ioo (m := 3) le_rfl).deriv_of_isOpen isOpen_Ioo
      (m := 2) le_rfl)
  refine ⟨hK₂_cont, fun t ht ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ (iteratedDeriv 2 (invDefVal hlam h)) t :=
    (hcd2.contDiffAt (Ioo_mem_nhds ht.1 ht.2)).differentiableAt (by norm_num)
  have h3 : iteratedDeriv 3 (invDefVal hlam h) t =
      deriv (iteratedDeriv 2 (invDefVal hlam h)) t := by rw [iteratedDeriv_succ]
  rw [h3]
  exact hdiff.hasDerivAt

private lemma power_bound_left (m : ℕ) {f f' : ℝ → ℝ} {a₀ δ k : ℝ} (hδ : 0 ≤ δ)
    (hf : ContinuousOn f (Icc (a₀ - δ) a₀)) (hfa : f a₀ = 0)
    (hd : ∀ t ∈ Ioo (a₀ - δ) a₀, HasDerivAt f (f' t) t)
    (hbnd : ∀ t ∈ Ioo (a₀ - δ) a₀, f' t ≤ -((m + 1 : ℝ) * k) * (a₀ - t) ^ m) :
    ∀ t ∈ Icc (a₀ - δ) a₀, k * (a₀ - t) ^ (m + 1) ≤ f t := by
  let φ : ℝ → ℝ := fun t ↦ f t - k * (a₀ - t) ^ (m + 1)
  have hcont : ContinuousOn φ (Icc (a₀ - δ) a₀) :=
    hf.sub (continuous_const.mul ((continuous_const.sub continuous_id).pow (m + 1))).continuousOn
  have hdφ : ∀ t ∈ Ioo (a₀ - δ) a₀,
      HasDerivAt φ (f' t + ((m + 1 : ℝ) * k) * (a₀ - t) ^ m) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ a₀ - s) (-1) t := (hasDerivAt_id t).const_sub a₀
    have hq : HasDerivAt (fun s : ℝ ↦ k * (a₀ - s) ^ (m + 1))
        (-(((m + 1 : ℝ) * k) * (a₀ - t) ^ m)) t := by
      refine (((hasDerivAt_pow (m + 1) (a₀ - t)).comp t hlin).const_mul k).congr_deriv ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
    exact ((hd t ht).sub hq).congr_deriv (by ring)
  have hanti : AntitoneOn φ (Icc (a₀ - δ) a₀) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont
      (fun t ht ↦ by
        rw [interior_Icc] at ht; exact (hdφ t ht).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [interior_Icc] at ht; rw [(hdφ t ht).deriv]; linarith [hbnd t ht]
  intro t ht
  have h1 := hanti ht (right_mem_Icc.2 (by linarith)) ht.2
  dsimp [φ] at h1
  rw [hfa, sub_self, zero_pow (Nat.succ_ne_zero m), mul_zero, sub_zero] at h1
  linarith

private lemma power_bound_right (m : ℕ) {f f' : ℝ → ℝ} {b₀ δ k : ℝ} (hδ : 0 ≤ δ)
    (hf : ContinuousOn f (Icc b₀ (b₀ + δ))) (hfb : f b₀ = 0)
    (hd : ∀ t ∈ Ioo b₀ (b₀ + δ), HasDerivAt f (f' t) t)
    (hbnd : ∀ t ∈ Ioo b₀ (b₀ + δ), ((m + 1 : ℝ) * k) * (t - b₀) ^ m ≤ f' t) :
    ∀ t ∈ Icc b₀ (b₀ + δ), k * (t - b₀) ^ (m + 1) ≤ f t := by
  let φ : ℝ → ℝ := fun t ↦ f t - k * (t - b₀) ^ (m + 1)
  have hcont : ContinuousOn φ (Icc b₀ (b₀ + δ)) :=
    hf.sub (continuous_const.mul ((continuous_id.sub continuous_const).pow (m + 1))).continuousOn
  have hdφ : ∀ t ∈ Ioo b₀ (b₀ + δ),
      HasDerivAt φ (f' t - ((m + 1 : ℝ) * k) * (t - b₀) ^ m) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ s - b₀) 1 t := (hasDerivAt_id t).sub_const b₀
    have hq : HasDerivAt (fun s : ℝ ↦ k * (s - b₀) ^ (m + 1))
        (((m + 1 : ℝ) * k) * (t - b₀) ^ m) t := by
      refine (((hasDerivAt_pow (m + 1) (t - b₀)).comp t hlin).const_mul k).congr_deriv ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
    exact ((hd t ht).sub hq).congr_deriv (by ring)
  have hmono : MonotoneOn φ (Icc b₀ (b₀ + δ)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
      (fun t ht ↦ by
        rw [interior_Icc] at ht; exact (hdφ t ht).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [interior_Icc] at ht; rw [(hdφ t ht).deriv]; linarith [hbnd t ht]
  intro t ht
  have h1 := hmono (left_mem_Icc.2 (by linarith)) ht ht.1
  dsimp [φ] at h1
  rw [hfb, sub_self, zero_pow (Nat.succ_ne_zero m), mul_zero, sub_zero] at h1
  linarith

theorem left_good_cubic_bound {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) (hnd : HasNondegenerateCracks hlam h)
    {a₀ α : ℝ} (ha : a₀ ∈ crackFaces hlam h) (hα : 0 < α)
    (hIoo : Ioo (a₀ - α) (a₀ + α) ⊆ Icc 0 lam)
    (hBR : Ico a₀ (a₀ + α) ⊆ brokenSet hlam h) (hGL : Ioo (a₀ - α) a₀ ⊆ goodSet hlam h) :
    ∃ c₃ > (0 : ℝ), ∃ δ > (0 : ℝ), δ < α ∧ Icc (a₀ - δ) a₀ ⊆ Ioo 0 lam ∧
      invDefVal hlam h (a₀ - δ) < invDefVal hlam h a₀ ∧
      ∀ t ∈ Icc (a₀ - δ) a₀,
        (c₃ / 4) * (a₀ - t) ^ 2 ≤ invDefStrain hlam h t ∧
          invDefVal hlam h a₀ - invDefVal hlam h t ≤ (c₃ / 3) * (a₀ - t) ^ 3 := by
  have ha_Ioo : a₀ ∈ Ioo 0 lam := crackFaces_subset_Ioo hlam hnd ha
  let c₃ : ℝ := (ε ^ 2)⁻¹ * (invStress W_star 0 - duBoisReymondConst W_star hlam h μ)
  have hc3_pos : 0 < c₃ := mul_pos (inv_pos.2 (sq_pos_of_pos hε))
    (sub_pos.2 (duBoisReymondConst_lt_invStress_zero hε hWs hlam hm hnd ⟨a₀, ha⟩))
  obtain ⟨-, hlim, -, -⟩ :=
    tendsto_iteratedDeriv_three_and_measureDensity_of_right_broken hε hWs hlam hm ha hα hBR hGL
  obtain ⟨l, hl_lt, hl_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    (hlim (Ioo_mem_nhds (by linarith : c₃ / 2 < c₃) (by linarith : c₃ < 2 * c₃)))
  let δ : ℝ := min (α / 2) ((a₀ - l) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hα) (half_pos (sub_pos.2 hl_lt))
  have hδ_lt : δ < α := (min_le_left _ _).trans_lt (half_lt_self hα)
  have hl_lt_δ : l < a₀ - δ := by have : δ ≤ (a₀ - l) / 2 := min_le_right _ _; linarith
  have hIcc_Ioo : Icc (a₀ - δ) a₀ ⊆ Ioo 0 lam := fun t ht ↦ by
    have hmid : a₀ - (α + δ) / 2 ∈ Ioo (a₀ - α) (a₀ + α) := ⟨by linarith, by linarith⟩
    exact ⟨(lt_of_le_of_lt (hIoo hmid).1 (by linarith)).trans_le ht.1, ht.2.trans_lt ha_Ioo.2⟩
  let K₂ : ℝ → ℝ := iteratedDeriv 2 (invDefVal hlam h)
  let K₃ : ℝ → ℝ := iteratedDeriv 3 (invDefVal hlam h)
  obtain ⟨hK₂_cont, hK₂_deriv⟩ := good_second_deriv_props hε hWs hlam hm hGL
  have hK₂_a0 : K₂ a₀ = 0 := by
    dsimp [K₂]; rw [iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam h ha_Ioo]
    exact iteratedDerivWithin_two_eq_zero_of_mem_brokenSet hε hWs hlam hm.isEquilibrium
      (crackFaces_subset_brokenSet hlam h ha)
  have hK₂_bnd : ∀ s ∈ Ioo (a₀ - δ) a₀,
      -(2 * c₃) * (a₀ - s) ≤ K₂ s ∧ K₂ s ≤ -(c₃ / 2) * (a₀ - s) := fun s hs ↦ by
    have hsub_s : Icc s a₀ ⊆ Ioo 0 lam := fun t ht ↦ hIcc_Ioo ⟨hs.1.le.trans ht.1, ht.2⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope K₂ K₃ hs.2
      (hK₂_cont.mono hsub_s) fun t ht ↦ hK₂_deriv t ⟨by linarith [hs.1, ht.1], ht.2⟩
    have hK₃_mem := hl_sub ⟨hl_lt_δ.trans (hs.1.trans hξ.1), hξ.2⟩
    rw [hK₂_a0, zero_sub] at hslope
    have has_pos : 0 < a₀ - s := sub_pos.2 hs.2
    have hmul : -K₂ s = K₃ ξ * (a₀ - s) := by rw [hslope, div_mul_cancel₀ _ has_pos.ne']
    have h1 := mul_le_mul_of_nonneg_right hK₃_mem.1.le has_pos.le
    have h2 := mul_le_mul_of_nonneg_right hK₃_mem.2.le has_pos.le
    exact ⟨by linarith, by linarith⟩
  have ha_str : invDefStrain hlam h a₀ = 0 := ((mem_crackFaces_iff hlam h a₀).1 ha).2.1
  have hstr_lo : ∀ t ∈ Icc (a₀ - δ) a₀, (c₃ / 4) * (a₀ - t) ^ 2 ≤ invDefStrain hlam h t :=
    power_bound_left 1 hδ_pos.le (continuous_invDefStrain hlam h).continuousOn ha_str
      (fun t ht ↦ hasDerivAt_invDefStrain_on_Ioo hε hWs hlam hm (hIcc_Ioo (Ioo_subset_Icc_self ht)))
      fun t ht ↦ by rw [pow_one]; linarith [(hK₂_bnd t ht).2]
  have hstr_hi : ∀ t ∈ Icc (a₀ - δ) a₀, invDefStrain hlam h t ≤ c₃ * (a₀ - t) ^ 2 := fun t ht ↦ by
    have h1 := power_bound_left 1 (k := -c₃) hδ_pos.le
      (continuous_invDefStrain hlam h).neg.continuousOn (by simp [ha_str])
      (fun s hs ↦
        (hasDerivAt_invDefStrain_on_Ioo hε hWs hlam hm (hIcc_Ioo (Ioo_subset_Icc_self hs))).neg)
      (fun s hs ↦ by push_cast; linarith [(hK₂_bnd s hs).1]) t ht
    simp only [Pi.neg_apply] at h1; norm_num at h1; linarith
  have hcub : ∀ t ∈ Icc (a₀ - δ) a₀,
      invDefVal hlam h a₀ - invDefVal hlam h t ≤ (c₃ / 3) * (a₀ - t) ^ 3 := fun t ht ↦ by
    have h1 := power_bound_left 2 (k := -c₃ / 3) hδ_pos.le
      ((continuous_invDefVal hlam h).sub continuous_const).continuousOn (sub_self _)
      (fun s hs ↦ (hasDerivAt_invDefVal hlam h
        (hIcc_Ioo (Ioo_subset_Icc_self hs))).sub_const _)
      (fun s hs ↦ by push_cast; linarith [hstr_hi s (Ioo_subset_Icc_self hs)]) t ht
    simp only [Pi.sub_apply] at h1; norm_num at h1; linarith
  have ha_mem : a₀ ∈ Icc (a₀ - δ) a₀ := right_mem_Icc.2 (by linarith)
  have hval_lt : invDefVal hlam h (a₀ - δ) < invDefVal hlam h a₀ := by
    have hleft_mem : a₀ - δ ∈ Icc (a₀ - δ) a₀ := left_mem_Icc.2 (by linarith)
    have hftc := integral_invDefStrain_eq_sub hlam h (Ioo_subset_Icc_self (hIcc_Ioo hleft_mem))
      (Ioo_subset_Icc_self (hIcc_Ioo ha_mem))
    have hpos_pt : 0 < invDefStrain hlam h (a₀ - δ) := by
      have h1 := hstr_lo (a₀ - δ) hleft_mem
      have hpos' : 0 < (c₃ / 4) * (a₀ - (a₀ - δ)) ^ 2 := by rw [sub_sub_cancel]; positivity
      linarith
    have hh_str := ((mem_admissibleSet_iff hlam h).1
      ((isMeasureEquilibrium_def ε W_star hlam h μ).1 hm).1).2.2
    have hint_pos : 0 < ∫ t in (a₀ - δ)..a₀, invDefStrain hlam h t :=
      intervalIntegral.integral_pos (by linarith) (continuous_invDefStrain hlam h).continuousOn
        (fun t ht ↦ hh_str t (Ioo_subset_Icc_self (hIcc_Ioo (Ioc_subset_Icc_self ht))))
        ⟨a₀ - δ, hleft_mem, hpos_pt⟩
    linarith
  exact ⟨c₃, hc3_pos, δ, hδ_pos, hδ_lt, hIcc_Ioo, hval_lt, fun t ht ↦ ⟨hstr_lo t ht, hcub t ht⟩⟩

theorem right_good_cubic_bound {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) (hnd : HasNondegenerateCracks hlam h)
    {b₀ α : ℝ} (hb : b₀ ∈ crackFaces hlam h) (hα : 0 < α)
    (hIoo : Ioo (b₀ - α) (b₀ + α) ⊆ Icc 0 lam)
    (hBL : Ioc (b₀ - α) b₀ ⊆ brokenSet hlam h) (hGR : Ioo b₀ (b₀ + α) ⊆ goodSet hlam h) :
    ∃ c₃ > (0 : ℝ), ∃ δ > (0 : ℝ), δ < α ∧ Icc b₀ (b₀ + δ) ⊆ Ioo 0 lam ∧
      invDefVal hlam h b₀ < invDefVal hlam h (b₀ + δ) ∧
      ∀ t ∈ Icc b₀ (b₀ + δ),
        (c₃ / 4) * (t - b₀) ^ 2 ≤ invDefStrain hlam h t ∧
          invDefVal hlam h t - invDefVal hlam h b₀ ≤ (c₃ / 3) * (t - b₀) ^ 3 := by
  have hb_Ioo : b₀ ∈ Ioo 0 lam := crackFaces_subset_Ioo hlam hnd hb
  let c₃ : ℝ := (ε ^ 2)⁻¹ * (invStress W_star 0 - duBoisReymondConst W_star hlam h μ)
  have hc3_pos : 0 < c₃ := mul_pos (inv_pos.2 (sq_pos_of_pos hε))
    (sub_pos.2 (duBoisReymondConst_lt_invStress_zero hε hWs hlam hm hnd ⟨b₀, hb⟩))
  obtain ⟨hlim, -, -, -⟩ :=
    tendsto_iteratedDeriv_three_and_measureDensity_of_left_broken hε hWs hlam hm hb hα hBL hGR
  obtain ⟨u, hu_gt, hu_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hlim (Ioo_mem_nhds (by linarith : c₃ / 2 < c₃) (by linarith : c₃ < 2 * c₃)))
  let δ : ℝ := min (α / 2) ((u - b₀) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hα) (half_pos (sub_pos.2 hu_gt))
  have hδ_lt : δ < α := (min_le_left _ _).trans_lt (half_lt_self hα)
  have hδ_lt_u : b₀ + δ < u := by have : δ ≤ (u - b₀) / 2 := min_le_right _ _; linarith
  have hIcc_Ioo : Icc b₀ (b₀ + δ) ⊆ Ioo 0 lam := fun t ht ↦ by
    have hmid : b₀ + (α + δ) / 2 ∈ Ioo (b₀ - α) (b₀ + α) := ⟨by linarith, by linarith⟩
    exact ⟨hb_Ioo.1.trans_le ht.1, ht.2.trans_lt (lt_of_lt_of_le (by linarith) (hIoo hmid).2)⟩
  let K₂ : ℝ → ℝ := iteratedDeriv 2 (invDefVal hlam h)
  let K₃ : ℝ → ℝ := iteratedDeriv 3 (invDefVal hlam h)
  obtain ⟨hK₂_cont, hK₂_deriv⟩ := good_second_deriv_props hε hWs hlam hm hGR
  have hK₂_b0 : K₂ b₀ = 0 := by
    dsimp [K₂]; rw [iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam h hb_Ioo]
    exact iteratedDerivWithin_two_eq_zero_of_mem_brokenSet hε hWs hlam hm.isEquilibrium
      (crackFaces_subset_brokenSet hlam h hb)
  have hK₂_bnd : ∀ s ∈ Ioo b₀ (b₀ + δ),
      (c₃ / 2) * (s - b₀) ≤ K₂ s ∧ K₂ s ≤ (2 * c₃) * (s - b₀) := fun s hs ↦ by
    have hsub_s : Icc b₀ s ⊆ Ioo 0 lam := fun t ht ↦ hIcc_Ioo ⟨ht.1, ht.2.trans hs.2.le⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope K₂ K₃ hs.1
      (hK₂_cont.mono hsub_s) fun t ht ↦ hK₂_deriv t ⟨ht.1, ht.2.trans (hs.2.trans (by linarith))⟩
    have hK₃_mem := hu_sub ⟨hξ.1, (hξ.2.trans hs.2).trans hδ_lt_u⟩
    rw [hK₂_b0, sub_zero] at hslope
    have hsb_pos : 0 < s - b₀ := sub_pos.2 hs.1
    have hmul : K₂ s = K₃ ξ * (s - b₀) := by rw [hslope, div_mul_cancel₀ _ hsb_pos.ne']
    have h1 := mul_le_mul_of_nonneg_right hK₃_mem.1.le hsb_pos.le
    have h2 := mul_le_mul_of_nonneg_right hK₃_mem.2.le hsb_pos.le
    exact ⟨by linarith, by linarith⟩
  have hb_str : invDefStrain hlam h b₀ = 0 := ((mem_crackFaces_iff hlam h b₀).1 hb).2.1
  have hstr_lo : ∀ t ∈ Icc b₀ (b₀ + δ), (c₃ / 4) * (t - b₀) ^ 2 ≤ invDefStrain hlam h t :=
    power_bound_right 1 hδ_pos.le (continuous_invDefStrain hlam h).continuousOn hb_str
      (fun t ht ↦ hasDerivAt_invDefStrain_on_Ioo hε hWs hlam hm (hIcc_Ioo (Ioo_subset_Icc_self ht)))
      fun t ht ↦ by rw [pow_one]; linarith [(hK₂_bnd t ht).1]
  have hstr_hi : ∀ t ∈ Icc b₀ (b₀ + δ), invDefStrain hlam h t ≤ c₃ * (t - b₀) ^ 2 := fun t ht ↦ by
    have h1 := power_bound_right 1 (k := -c₃) hδ_pos.le
      (continuous_invDefStrain hlam h).neg.continuousOn (by simp [hb_str])
      (fun s hs ↦
        (hasDerivAt_invDefStrain_on_Ioo hε hWs hlam hm (hIcc_Ioo (Ioo_subset_Icc_self hs))).neg)
      (fun s hs ↦ by push_cast; linarith [(hK₂_bnd s hs).2]) t ht
    simp only [Pi.neg_apply] at h1; norm_num at h1; linarith
  have hcub : ∀ t ∈ Icc b₀ (b₀ + δ),
      invDefVal hlam h t - invDefVal hlam h b₀ ≤ (c₃ / 3) * (t - b₀) ^ 3 := fun t ht ↦ by
    have h1 := power_bound_right 2 (k := -c₃ / 3) hδ_pos.le
      (continuous_const.sub (continuous_invDefVal hlam h)).continuousOn (sub_self _)
      (fun s hs ↦ (hasDerivAt_invDefVal hlam h
        (hIcc_Ioo (Ioo_subset_Icc_self hs))).const_sub _)
      (fun s hs ↦ by push_cast; linarith [hstr_hi s (Ioo_subset_Icc_self hs)]) t ht
    simp only [Pi.sub_apply] at h1; norm_num at h1; linarith
  have hb_mem : b₀ ∈ Icc b₀ (b₀ + δ) := left_mem_Icc.2 (by linarith)
  have hval_lt : invDefVal hlam h b₀ < invDefVal hlam h (b₀ + δ) := by
    have hright_mem : b₀ + δ ∈ Icc b₀ (b₀ + δ) := right_mem_Icc.2 (by linarith)
    have hftc := integral_invDefStrain_eq_sub hlam h (Ioo_subset_Icc_self (hIcc_Ioo hb_mem))
      (Ioo_subset_Icc_self (hIcc_Ioo hright_mem))
    have hpos_pt : 0 < invDefStrain hlam h (b₀ + δ) := by
      have h1 := hstr_lo (b₀ + δ) hright_mem
      have hpos' : 0 < (c₃ / 4) * ((b₀ + δ) - b₀) ^ 2 := by rw [add_sub_cancel_left]; positivity
      linarith
    have hh_str := ((mem_admissibleSet_iff hlam h).1
      ((isMeasureEquilibrium_def ε W_star hlam h μ).1 hm).1).2.2
    have hint_pos : 0 < ∫ t in b₀..(b₀ + δ), invDefStrain hlam h t :=
      intervalIntegral.integral_pos (by linarith) (continuous_invDefStrain hlam h).continuousOn
        (fun t ht ↦ hh_str t (Ioo_subset_Icc_self (hIcc_Ioo (Ioc_subset_Icc_self ht))))
        ⟨b₀ + δ, hright_mem, hpos_pt⟩
    linarith
  exact ⟨c₃, hc3_pos, δ, hδ_pos, hδ_lt, hIcc_Ioo, hval_lt, fun t ht ↦ ⟨hstr_lo t ht, hcub t ht⟩⟩


private lemma brokenSet_strain_limit_zero {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) (heq : IsEquilibrium ε W_star hlam h)
    (hnd : HasNondegenerateCracks hlam h) {u : ℕ → BarH2 lam} {w : BarH2 lam}
    (hu_test : ∀ k, u k ∈ testSubmodule hlam)
    (hu_fv_lim : Tendsto (fun k ↦ firstVariation ε W_star hlam h (u k)) atTop (𝓝 0))
    (hstr_unif : TendstoUniformlyOn (fun k ↦ invDefStrain hlam (u k)) (invDefStrain hlam w)
      atTop (Icc 0 lam))
    (hw_nonneg_B : ∀ y ∈ brokenSet hlam h, 0 ≤ invDefStrain hlam w y) :
    ∀ y ∈ brokenSet hlam h, invDefStrain hlam w y = 0 := by
  rcases (brokenSet hlam h).eq_empty_or_nonempty with hemp | hB_ne
  · intro y hy; rw [hemp] at hy; exact False.elim hy
  · have hcf : (crackFaces hlam h).Nonempty := by
      by_contra hno
      rw [Set.not_nonempty_iff_eq_empty, crackFaces_eq_brokenSet_inter_closure_goodSet] at hno
      have hdisj : Disjoint (brokenSet hlam h) (closure (goodSet hlam h)) :=
        Set.disjoint_iff_inter_eq_empty.2 hno
      have hcov : Icc 0 lam ⊆ brokenSet hlam h ∪ closure (goodSet hlam h) := fun y hy ↦ by
        by_cases hyB : y ∈ brokenSet hlam h
        · exact Or.inl hyB
        · exact Or.inr (subset_closure ((mem_goodSet_iff hlam h y).2
            ⟨hy, fun h0 ↦ hyB ((mem_brokenSet_iff hlam h y).2 ⟨hy, h0⟩)⟩))
      rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_Icc).1
          isPreconnected_Icc (brokenSet hlam h) (closure (goodSet hlam h))
          (isClosed_brokenSet hlam h) isClosed_closure hcov hdisj with hsubB | hsubG
      · exact brokenSet_ne_Icc_of_mem_admissibleSet hlam hh
          (Subset.antisymm (brokenSet_subset_Icc hlam h) hsubB)
      · obtain ⟨y_b, hy_b⟩ := hB_ne
        have hy_int : y_b ∈ brokenSet hlam h ∩ closure (goodSet hlam h) :=
          ⟨hy_b, hsubG (brokenSet_subset_Icc hlam h hy_b)⟩
        rwa [hno] at hy_int
    obtain ⟨μ, hm⟩ := (isEquilibrium_iff_exists_measureEquilibrium ε hWs hlam h).1 heq
    have hC_pos : 0 < invStress W_star 0 - duBoisReymondConst W_star hlam h μ :=
      sub_pos.2 (duBoisReymondConst_lt_invStress_zero hε hWs hlam hm hnd hcf)
    have hint_zero : Tendsto (fun k ↦ ∫ y in brokenSet hlam h, invDefStrain hlam (u k) y)
        atTop (𝓝 0) := by
      have heq_f : (fun k ↦ ∫ y in brokenSet hlam h, invDefStrain hlam (u k) y) = fun k ↦
          (invStress W_star 0 - duBoisReymondConst W_star hlam h μ)⁻¹ *
            firstVariation ε W_star hlam h (u k) := by
        ext k
        rw [firstVariation_eq_sub_duBoisReymondConst_mul_integral_brokenSet hε hWs hlam hm hnd
          (hu_test k), inv_mul_cancel_left₀ hC_pos.ne']
      rw [heq_f]
      simpa using hu_fv_lim.const_mul (invStress W_star 0 - duBoisReymondConst W_star hlam h μ)⁻¹
    have hint_w : Tendsto (fun k ↦ ∫ y in brokenSet hlam h, invDefStrain hlam (u k) y)
        atTop (𝓝 (∫ y in brokenSet hlam h, invDefStrain hlam w y)) := by
      rw [Metric.tendsto_atTop]; intro η hη
      rw [Metric.tendstoUniformlyOn_iff] at hstr_unif
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hstr_unif (η / (lam + 1)) (div_pos hη (by positivity)))
      refine ⟨N, fun k hk ↦ ?_⟩
      have hi_k : IntegrableOn (invDefStrain hlam (u k)) (brokenSet hlam h) volume :=
        (continuous_invDefStrain hlam _).continuousOn.integrableOn_Icc.mono_set
          (brokenSet_subset_Icc hlam h)
      have hi_w : IntegrableOn (invDefStrain hlam w) (brokenSet hlam h) volume :=
        (continuous_invDefStrain hlam w).continuousOn.integrableOn_Icc.mono_set
          (brokenSet_subset_Icc hlam h)
      rw [Real.dist_eq, ← MeasureTheory.integral_sub hi_k hi_w]
      have hmono : ∫ y in brokenSet hlam h, ‖invDefStrain hlam (u k) y - invDefStrain hlam w y‖ ≤
          ∫ _ in brokenSet hlam h, (η / (lam + 1)) := by
        refine setIntegral_mono_on (hi_k.sub hi_w).norm
          (integrableOn_const (hs := (isCompact_brokenSet hlam h).measure_lt_top.ne) :
            IntegrableOn (fun _ : ℝ ↦ η / (lam + 1)) (brokenSet hlam h) volume)
          (measurableSet_brokenSet hlam h) fun y hy ↦ ?_
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact (Real.dist_eq _ _ ▸ hN k hk y (brokenSet_subset_Icc hlam h hy)).le
      have hnorm : |∫ y in brokenSet hlam h, (invDefStrain hlam (u k) y - invDefStrain hlam w y)| ≤
          ∫ y in brokenSet hlam h, ‖invDefStrain hlam (u k) y - invDefStrain hlam w y‖ :=
        Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      have hvol : volume.real (brokenSet hlam h) ≤ lam := by
        simpa [Real.volume_real_Icc_of_le hlam.le] using
          MeasureTheory.measureReal_mono (μ := volume) (brokenSet_subset_Icc hlam h)
            isCompact_Icc.measure_lt_top.ne
      rw [setIntegral_const, smul_eq_mul] at hmono
      have hmul : volume.real (brokenSet hlam h) * (η / (lam + 1)) ≤ lam * (η / (lam + 1)) :=
        mul_le_mul_of_nonneg_right hvol (by positivity)
      have hlt_η : lam * (η / (lam + 1)) < η := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    have hB_int_zero : ∫ y in brokenSet hlam h, invDefStrain hlam w y = 0 :=
      tendsto_nhds_unique hint_w hint_zero
    have hw_int_zero : ∀ y ∈ interior (brokenSet hlam h), invDefStrain hlam w y = 0 := by
      intro y hy; by_contra hne
      have hpos_y : 0 < invDefStrain hlam w y :=
        lt_of_le_of_ne (hw_nonneg_B y (interior_subset hy)) (Ne.symm hne)
      obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
      have hab : y - r₀ / 2 < y + r₀ / 2 := by linarith
      have hsub : Icc (y - r₀ / 2) (y + r₀ / 2) ⊆ brokenSet hlam h := fun z hz ↦
        interior_subset (hr₀_ball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hz.1], by linarith [hz.2]⟩))
      have hint_pos : 0 < ∫ t in (y - r₀ / 2)..(y + r₀ / 2), invDefStrain hlam w t :=
        intervalIntegral.integral_pos hab (continuous_invDefStrain hlam w).continuousOn
          (fun t ht ↦ hw_nonneg_B t (hsub (Ioc_subset_Icc_self ht)))
          ⟨y, ⟨by linarith, by linarith⟩, hpos_y⟩
      have hint_mono : ∫ t in Ioc (y - r₀ / 2) (y + r₀ / 2), invDefStrain hlam w t ≤
          ∫ t in brokenSet hlam h, invDefStrain hlam w t :=
        setIntegral_mono_set
          ((continuous_invDefStrain hlam w).continuousOn.integrableOn_Icc.mono_set
            (brokenSet_subset_Icc hlam h))
          (ae_restrict_of_forall_mem (measurableSet_brokenSet hlam h) hw_nonneg_B)
          (Eventually.of_forall fun _ hx ↦ hsub (Ioc_subset_Icc_self hx))
      rw [intervalIntegral.integral_of_le hab.le] at hint_pos; linarith
    intro y hy
    exact (EqOn.closure hw_int_zero (continuous_invDefStrain hlam w) continuous_const)
      (brokenSet_subset_closure_interior hlam hnd hy)

private lemma crack_tail_algebra {c C r d v : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hr : 0 < r)
    (hd : 0 ≤ d) (hquad : (c / 4) * d ^ 2 ≤ C * r) (hcub : r * v ≤ (c / 3) * d ^ 3) :
    v + C * d ≤ ((7 * C / 3) * (Real.sqrt (4 * C / c) + 1)) * Real.sqrt r := by
  have hsq_le : d ^ 2 ≤ (4 * C / c) * r := by
    rw [show (4 * C / c) * r = (C * r) / (c / 4) by field_simp [hc.ne'],
      le_div_iff₀ (by positivity)]
    linarith
  have hd_le : d ≤ (Real.sqrt (4 * C / c) + 1) * Real.sqrt r := by
    have h1 : d ≤ Real.sqrt ((4 * C / c) * r) := by
      rw [← Real.sqrt_sq hd]; exact Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_mul (by positivity)] at h1; linarith [Real.sqrt_nonneg r]
  have hv_le : v ≤ (4 * C / 3) * d := by
    have hmul : r * v ≤ r * ((4 * C / 3) * d) := by
      calc r * v ≤ (c / 3) * d ^ 3 := hcub
        _ = (c / 3) * d ^ 2 * d := by ring
        _ ≤ (c / 3) * ((4 * C / c) * r) * d := by gcongr
        _ = r * ((4 * C / 3) * d) := by field_simp [hc.ne']
    exact le_of_mul_le_mul_left hmul hr
  calc v + C * d ≤ (4 * C / 3) * d + C * d := add_le_add hv_le le_rfl
    _ = (7 * C / 3) * d := by ring
    _ ≤ (7 * C / 3) * ((Real.sqrt (4 * C / c) + 1) * Real.sqrt r) :=
        mul_le_mul_of_nonneg_left hd_le (by positivity)
    _ = ((7 * C / 3) * (Real.sqrt (4 * C / c) + 1)) * Real.sqrt r := by ring

theorem crack_tail_tendsto {r d v h_val h_str : ℕ → ℝ} {C_val C_str c δ gap : ℝ}
    (hc : 0 < c) (hC_str : 0 ≤ C_str) (hgap : 0 < gap)
    (hr_pos : ∀ k, 0 < r k) (hr_lim : Tendsto r atTop (𝓝 0))
    (hd_le_δ : ∀ k, 0 < d k → h_val k < gap → d k ≤ δ)
    (h_val_eq : ∀ k, h_val k = r k * v k)
    (h_val_bd : ∀ k, 0 < d k → h_val k ≤ C_val * r k)
    (h_str_bd : ∀ k, 0 < d k → h_str k ≤ C_str * r k)
    (hv_nn : ∀ k, 0 < d k → 0 ≤ v k)
    (hcub : ∀ k, 0 < d k → d k ≤ δ → (c / 4) * d k ^ 2 ≤ h_str k ∧ h_val k ≤ (c / 3) * d k ^ 3) :
    Tendsto (fun k ↦ if 0 < d k then |v k| + C_str * d k else 0) atTop (𝓝 0) := by
  let M : ℝ := Real.sqrt (4 * C_str / c) + 1
  have hev_gap : ∀ᶠ k in atTop, C_val * r k < gap :=
    (by simpa using hr_lim.const_mul C_val : Tendsto (fun k ↦ C_val * r k) atTop (𝓝 0)).eventually
      (Iio_mem_nhds hgap)
  have hev_bd : ∀ᶠ k in atTop,
      (if 0 < d k then |v k| + C_str * d k else 0) ≤ ((7 * C_str / 3) * M) * Real.sqrt (r k) := by
    filter_upwards [hev_gap] with k hk_gap
    split_ifs with hdk
    · obtain ⟨hq, hc3⟩ := hcub k hdk (hd_le_δ k hdk ((h_val_bd k hdk).trans_lt hk_gap))
      rw [abs_of_nonneg (hv_nn k hdk)]
      exact crack_tail_algebra hc hC_str (hr_pos k) hdk.le
        (hq.trans (h_str_bd k hdk)) (by rw [← h_val_eq k]; exact hc3)
    · positivity
  have hzero : Tendsto (fun k ↦ ((7 * C_str / 3) * M) * Real.sqrt (r k)) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hr_lim).const_mul
      ((7 * C_str / 3) * M)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun k ↦ by split_ifs <;> positivity) hev_bd

private lemma crackFace_limit_zero {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) (heq : IsEquilibrium ε W_star hlam h)
    (hnd : HasNondegenerateCracks hlam h) {g u : ℕ → BarH2 lam} {r : ℕ → ℝ} {w : BarH2 lam}
    (hr_pos : ∀ k, 0 < r k) (hr_lim : Tendsto r atTop (𝓝 0))
    (hu_norm : ∀ k, ‖u k‖ = 1) (hg_eq : ∀ k, g k = h + r k • u k)
    (hg_cr : ∀ k, crackSet hlam h ⊆ crackSet hlam (g k))
    (hval_unif : TendstoUniformlyOn (fun k ↦ invDefVal hlam (u k)) (invDefVal hlam w)
      atTop (Icc 0 lam))
    (hstr_unif : TendstoUniformlyOn (fun k ↦ invDefStrain hlam (u k)) (invDefStrain hlam w)
      atTop (Icc 0 lam))
    (hw_A : ∀ y ∈ brokenSet hlam h, invDefStrain hlam w y = 0) :
    ∀ y_c ∈ crackFaces hlam h, invDefVal hlam w y_c = 0 := by
  classical
  have hh_str := ((mem_admissibleSet_iff hlam h).1 hh).2.2
  intro y_c hy_c
  let x_c : ℝ := invDefVal hlam h y_c
  obtain ⟨a₀, b₀, haIcc, hbIcc, habSub, haMin, hbMax, haEnd, hbEnd⟩ :=
    broken_component_endpoints hlam h (crackFaces_subset_brokenSet hlam h hy_c)
  have hconst_ab : ∀ z ∈ Icc a₀ b₀, invDefVal hlam h z = x_c := fun z hz ↦ by
    have hzIcc : z ∈ Icc 0 lam := brokenSet_subset_Icc hlam h (habSub hz)
    have hycIcc : y_c ∈ Icc 0 lam :=
      ((mem_brokenSet_iff hlam h y_c).1 (crackFaces_subset_brokenSet hlam h hy_c)).1
    have hftc := integral_invDefStrain_eq_sub hlam h hzIcc hycIcc
    have hint0 : ∫ t in z..y_c, invDefStrain hlam h t = 0 := by
      rw [intervalIntegral.integral_congr fun t ht ↦ by
        have ht_ab : t ∈ Icc a₀ b₀ := by
          rcases le_total z y_c with hle | hle
          · rw [uIcc_of_le hle] at ht; exact ⟨hz.1.trans ht.1, ht.2.trans hbIcc.1⟩
          · rw [uIcc_of_ge hle] at ht; exact ⟨haIcc.2.trans ht.1, ht.2.trans hz.2⟩
        exact ((mem_brokenSet_iff hlam h t).1 (habSub ht_ab)).2,
        intervalIntegral.integral_zero]
    dsimp [x_c]; linarith
  have ha0_val : invDefVal hlam h a₀ = x_c := hconst_ab a₀ (left_mem_Icc.2 (haIcc.2.trans hbIcc.1))
  have hb0_val : invDefVal hlam h b₀ = x_c :=
    hconst_ab b₀ (right_mem_Icc.2 (haIcc.2.trans hbIcc.1))
  obtain ⟨μ, hm⟩ := (isEquilibrium_iff_exists_measureEquilibrium ε hWs hlam h).1 heq
  have hx_cr : x_c ∈ crackSet hlam h :=
    (mem_crackSet_iff hlam h x_c).2 ⟨y_c, crackFaces_subset_brokenSet hlam h hy_c, rfl⟩
  have hz_ex : ∀ k, ∃ z ∈ brokenSet hlam (g k), invDefVal hlam (g k) z = x_c :=
    fun k ↦ (mem_crackSet_iff hlam (g k) x_c).1 (hg_cr k hx_cr)
  choose z hzB hzVal using hz_ex
  have hzIcc : ∀ k, z k ∈ Icc 0 lam := fun k ↦ ((mem_brokenSet_iff hlam _ _).1 (hzB k)).1
  have hzStr : ∀ k, invDefStrain hlam (g k) (z k) = 0 :=
    fun k ↦ ((mem_brokenSet_iff hlam _ _).1 (hzB k)).2
  let C_val : ℝ := ‖(TauCeti.W1p.intervalRepresentativeL (p := 2) hlam).comp
    (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := ⟨Ioo 0 lam, isOpen_Ioo⟩) (p := 2) 1)‖
  let C_str : ℝ := ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam‖
  have hval_bd : ∀ k y, |invDefVal hlam (u k) y| ≤ C_val := fun k y ↦ by
    have h1 := norm_invDefVal_le hlam (u k) y; rw [hu_norm k, mul_one] at h1
    exact Real.norm_eq_abs _ ▸ h1
  have hstr_bd : ∀ k y, |invDefStrain hlam (u k) y| ≤ C_str := fun k y ↦ by
    have h1 := norm_invDefStrain_le hlam (u k) y; rw [hu_norm k, mul_one] at h1
    exact Real.norm_eq_abs _ ▸ h1
  have hCstr_nn : 0 ≤ C_str := norm_nonneg _
  have hmono_h : MonotoneOn (invDefVal hlam h) (Icc 0 lam) := fun x hx y hy hxy ↦ by
    have hftc := integral_invDefStrain_eq_sub hlam h hx hy
    have hnn := intervalIntegral.integral_nonneg (μ := volume) hxy fun t ht ↦
      hh_str t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
    linarith
  have hdiff_zk : ∀ k c, invDefVal hlam h c = x_c →
      invDefVal hlam h c - invDefVal hlam h (z k) = r k * invDefVal hlam (u k) (z k) :=
    fun k c hc ↦ by
      have hv := hzVal k; rw [hg_eq k, invDefVal_add, invDefVal_smul, ← hc] at hv; linarith
  have hstr_zk : ∀ k, invDefStrain hlam h (z k) = -r k * invDefStrain hlam (u k) (z k) :=
    fun k ↦ by have hs := hzStr k; rw [hg_eq k, invDefStrain_add, invDefStrain_smul] at hs; linarith
  have hstr_rk_bd : ∀ k, invDefStrain hlam h (z k) ≤ C_str * r k := fun k ↦ by
    rw [hstr_zk k, show -r k * invDefStrain hlam (u k) (z k) =
      r k * (-invDefStrain hlam (u k) (z k)) by ring, mul_comm]
    exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (hstr_bd k (z k))) (hr_pos k).le
  have hL_lim : Tendsto (fun k ↦ if z k < a₀ then
      |invDefVal hlam (u k) (z k)| + C_str * (a₀ - z k) else 0) atTop (𝓝 0) := by
    by_cases ha0 : a₀ = 0
    · exact tendsto_const_nhds.congr fun k ↦
        (ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.2 (ha0 ▸ (hzIcc k).1))).symm
    · have ha_face : a₀ ∈ crackFaces hlam h := haEnd.resolve_left ha0
      obtain ⟨α, hα, hIoo, hor⟩ := (hasNondegenerateCracks_def hlam h).1 hnd a₀ ha_face
      have hor' : Ico a₀ (a₀ + α) ⊆ brokenSet hlam h ∧ Ioo (a₀ - α) a₀ ⊆ goodSet hlam h := by
        rcases hor with hR | ⟨hBL, _⟩
        · exact hR
        · have ha' : a₀ - α / 2 ∈ Icc 0 y_c :=
            ⟨(hIoo ⟨by linarith, by linarith⟩).1, by linarith [haIcc.2]⟩
          have hsub' : Icc (a₀ - α / 2) y_c ⊆ brokenSet hlam h := fun t ht ↦ by
            rcases le_or_gt t a₀ with hle | hgt
            · exact hBL ⟨by linarith [ht.1], hle⟩
            · exact habSub ⟨hgt.le, ht.2.trans hbIcc.1⟩
          exact False.elim (by linarith [haMin (a₀ - α / 2) ha' hsub'])
      obtain ⟨c_L, hcL_pos, δ_L, hδL_pos, _, hIcc_Ioo_L, hval_lt_L, hcub_L⟩ :=
        left_good_cubic_bound hε hWs hlam hm hnd ha_face hα hIoo hor'.1 hor'.2
      have ha₀_Icc : a₀ ∈ Icc 0 lam :=
        brokenSet_subset_Icc hlam h (habSub (left_mem_Icc.2 (haIcc.2.trans hbIcc.1)))
      have hres := crack_tail_tendsto (C_val := C_val) (C_str := C_str) (c := c_L) (δ := δ_L)
        (gap := invDefVal hlam h a₀ - invDefVal hlam h (a₀ - δ_L))
        (r := r) (d := fun k ↦ a₀ - z k) (v := fun k ↦ invDefVal hlam (u k) (z k))
        (h_val := fun k ↦ invDefVal hlam h a₀ - invDefVal hlam h (z k))
        (h_str := fun k ↦ invDefStrain hlam h (z k))
        hcL_pos hCstr_nn (sub_pos.2 hval_lt_L) hr_pos hr_lim
        (fun k _ hk_lt ↦ by
          by_contra hgt; push Not at hgt
          have hle := hmono_h (hzIcc k)
            (Ioo_subset_Icc_self (hIcc_Ioo_L (left_mem_Icc.2 (by linarith)))) (by linarith)
          linarith)
        (fun k ↦ hdiff_zk k a₀ ha0_val)
        (fun k _ ↦ by
          rw [hdiff_zk k a₀ ha0_val, mul_comm]
          exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hval_bd k (z k))) (hr_pos k).le)
        (fun k _ ↦ hstr_rk_bd k)
        (fun k hdk ↦ nonneg_of_mul_nonneg_right
          (hdiff_zk k a₀ ha0_val ▸ sub_nonneg.2 (hmono_h (hzIcc k) ha₀_Icc (sub_pos.1 hdk).le))
          (hr_pos k))
        (fun k hdk hdle ↦ hcub_L (z k) ⟨by linarith, by linarith⟩)
      exact hres.congr fun k ↦ by simp only [sub_pos]
  have hR_lim : Tendsto (fun k ↦ if b₀ < z k then
      |invDefVal hlam (u k) (z k)| + C_str * (z k - b₀) else 0) atTop (𝓝 0) := by
    by_cases hbl : b₀ = lam
    · exact tendsto_const_nhds.congr fun k ↦
        (ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.2 (hbl ▸ (hzIcc k).2))).symm
    · have hb_face : b₀ ∈ crackFaces hlam h := hbEnd.resolve_left hbl
      obtain ⟨α, hα, hIoo, hor⟩ := (hasNondegenerateCracks_def hlam h).1 hnd b₀ hb_face
      have hor' : Ioc (b₀ - α) b₀ ⊆ brokenSet hlam h ∧ Ioo b₀ (b₀ + α) ⊆ goodSet hlam h := by
        rcases hor with ⟨hBR, _⟩ | hL
        · have hb' : b₀ + α / 2 ∈ Icc y_c lam :=
            ⟨by linarith [hbIcc.1], (hIoo ⟨by linarith, by linarith⟩).2⟩
          have hsub' : Icc y_c (b₀ + α / 2) ⊆ brokenSet hlam h := fun t ht ↦ by
            rcases le_or_gt t b₀ with hle | hgt
            · exact habSub ⟨haIcc.2.trans ht.1, hle⟩
            · exact hBR ⟨hgt.le, by linarith [ht.2]⟩
          exact False.elim (by linarith [hbMax (b₀ + α / 2) hb' hsub'])
        · exact hL
      obtain ⟨c_R, hcR_pos, δ_R, hδR_pos, _, hIcc_Ioo_R, hval_lt_R, hcub_R⟩ :=
        right_good_cubic_bound hε hWs hlam hm hnd hb_face hα hIoo hor'.1 hor'.2
      have hb₀_Icc : b₀ ∈ Icc 0 lam :=
        brokenSet_subset_Icc hlam h (habSub (right_mem_Icc.2 (haIcc.2.trans hbIcc.1)))
      have hres := crack_tail_tendsto (C_val := C_val) (C_str := C_str) (c := c_R) (δ := δ_R)
        (gap := invDefVal hlam h (b₀ + δ_R) - invDefVal hlam h b₀)
        (r := r) (d := fun k ↦ z k - b₀) (v := fun k ↦ -invDefVal hlam (u k) (z k))
        (h_val := fun k ↦ invDefVal hlam h (z k) - invDefVal hlam h b₀)
        (h_str := fun k ↦ invDefStrain hlam h (z k))
        hcR_pos hCstr_nn (sub_pos.2 hval_lt_R) hr_pos hr_lim
        (fun k _ hk_lt ↦ by
          by_contra hgt; push Not at hgt
          have hle := hmono_h
            (Ioo_subset_Icc_self (hIcc_Ioo_R (right_mem_Icc.2 (by linarith)))) (hzIcc k)
            (by linarith)
          linarith)
        (fun k ↦ by linarith [hdiff_zk k b₀ hb0_val])
        (fun k _ ↦ by
          rw [show invDefVal hlam h (z k) - invDefVal hlam h b₀ =
            r k * (-invDefVal hlam (u k) (z k)) by linarith [hdiff_zk k b₀ hb0_val], mul_comm]
          exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (hval_bd k (z k))) (hr_pos k).le)
        (fun k _ ↦ hstr_rk_bd k)
        (fun k hdk ↦ by
          have hle := hmono_h hb₀_Icc (hzIcc k) (sub_pos.1 hdk).le
          exact nonneg_of_mul_nonneg_right (by linarith [hdiff_zk k b₀ hb0_val]) (hr_pos k))
        (fun k hdk hdle ↦ hcub_R (z k) ⟨by linarith, by linarith⟩)
      exact hres.congr fun k ↦ by simp only [sub_pos, abs_neg]
  have hlim_yc : Tendsto (fun k ↦ invDefVal hlam (u k) y_c) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    rw [Metric.tendstoUniformlyOn_iff] at hstr_unif
    have hev_str : ∀ᶠ k in atTop, ∀ t ∈ Icc a₀ b₀,
        |invDefStrain hlam (u k) t| ≤ η / (3 * (lam + 1)) := by
      filter_upwards [hstr_unif (η / (3 * (lam + 1))) (div_pos hη (by positivity))] with k hk t ht
      have ht_B := habSub ht
      have hd := hk t (brokenSet_subset_Icc hlam h ht_B)
      rw [hw_A t ht_B, Real.dist_eq, zero_sub, abs_neg] at hd; exact hd.le
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hev_str.and
      ((hL_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 3))).and
       (hR_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 3)))))
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨hk_str, hk_L, hk_R⟩ := hN k hk
    have hstep_bd : ∀ x ∈ Icc 0 lam, ∀ y ∈ Icc 0 lam,
        |invDefVal hlam (u k) y - invDefVal hlam (u k) x| ≤ C_str * |y - x| := fun x hx y hy ↦ by
      have hftc := integral_invDefStrain_eq_sub hlam (u k) hx hy
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y)
        (f := invDefStrain hlam (u k)) (C := C_str) fun t _ ↦ Real.norm_eq_abs _ ▸ hstr_bd k t
      rwa [hftc, Real.norm_eq_abs] at hnorm
    have hosc : ∀ y₁ ∈ Icc a₀ b₀, ∀ y₂ ∈ Icc a₀ b₀,
        |invDefVal hlam (u k) y₁ - invDefVal hlam (u k) y₂| ≤ η / 3 := fun y₁ hy₁ y₂ hy₂ ↦ by
      have hy₁Icc := brokenSet_subset_Icc hlam h (habSub hy₁)
      have hy₂Icc := brokenSet_subset_Icc hlam h (habSub hy₂)
      have hftc := integral_invDefStrain_eq_sub hlam (u k) hy₂Icc hy₁Icc
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := y₂) (b := y₁)
        (f := invDefStrain hlam (u k)) (C := η / (3 * (lam + 1))) fun t ht ↦ by
          have ht_ab : t ∈ Icc a₀ b₀ := by
            rcases le_total y₂ y₁ with hle | hle
            · rw [uIoc_of_le hle] at ht; exact ⟨hy₂.1.trans ht.1.le, ht.2.trans hy₁.2⟩
            · rw [uIoc_of_ge hle] at ht; exact ⟨hy₁.1.trans ht.1.le, ht.2.trans hy₂.2⟩
          exact Real.norm_eq_abs _ ▸ hk_str t ht_ab
      rw [hftc, Real.norm_eq_abs] at hnorm
      have hdiff_le : |y₁ - y₂| ≤ lam := by
        rw [abs_sub_le_iff]; constructor <;> linarith [hy₁Icc.1, hy₁Icc.2, hy₂Icc.1, hy₂Icc.2]
      calc |invDefVal hlam (u k) y₁ - invDefVal hlam (u k) y₂|
          ≤ (η / (3 * (lam + 1))) * |y₁ - y₂| := hnorm
        _ ≤ (η / (3 * (lam + 1))) * lam := mul_le_mul_of_nonneg_left hdiff_le (by positivity)
        _ ≤ η / 3 := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have hyc_ab : y_c ∈ Icc a₀ b₀ := ⟨haIcc.2, hbIcc.1⟩
    rw [Real.dist_eq, sub_zero]
    rcases lt_or_ge (z k) a₀ with hlt | hge
    · have ha0_ab : a₀ ∈ Icc a₀ b₀ := left_mem_Icc.2 (haIcc.2.trans hbIcc.1)
      have hstep := hstep_bd (z k) (hzIcc k) a₀ (brokenSet_subset_Icc hlam h (habSub ha0_ab))
      rw [abs_of_pos (sub_pos.2 hlt)] at hstep
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hlt hc] at hk_L
      have h1 := abs_sub_le (invDefVal hlam (u k) y_c) (invDefVal hlam (u k) a₀) 0
      have h2 := abs_sub_le (invDefVal hlam (u k) a₀) (invDefVal hlam (u k) (z k)) 0
      simp only [sub_zero] at h1 h2
      linarith [hosc y_c hyc_ab a₀ ha0_ab]
    · rcases lt_or_ge b₀ (z k) with hgt | hle
      · have hb0_ab : b₀ ∈ Icc a₀ b₀ := right_mem_Icc.2 (haIcc.2.trans hbIcc.1)
        have hstep := hstep_bd b₀ (brokenSet_subset_Icc hlam h (habSub hb0_ab)) (z k) (hzIcc k)
        rw [abs_of_pos (sub_pos.2 hgt)] at hstep
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd hgt hc] at hk_R
        have h1 := abs_sub_le (invDefVal hlam (u k) y_c) (invDefVal hlam (u k) b₀) 0
        have h2 := abs_sub_le (invDefVal hlam (u k) b₀) (invDefVal hlam (u k) (z k)) 0
        simp only [sub_zero] at h1 h2
        rw [abs_sub_comm (invDefVal hlam (u k) b₀)] at h2
        linarith [hosc y_c hyc_ab b₀ hb0_ab]
      · have hzk_ab : z k ∈ Icc a₀ b₀ := ⟨hge, hle⟩
        have hzk0 : invDefVal hlam (u k) (z k) = 0 :=
          (mul_eq_zero.1 (by simpa [sub_self] using (hdiff_zk k (z k)
            (hconst_ab (z k) hzk_ab)).symm)).resolve_left (hr_pos k).ne'
        have h1 := hosc y_c hyc_ab (z k) hzk_ab
        rw [hzk0, sub_zero] at h1; linarith
  exact tendsto_nhds_unique
    (hval_unif.tendsto_at
      ((mem_brokenSet_iff hlam h y_c).1 (crackFaces_subset_brokenSet hlam h hy_c)).1) hlim_yc

private lemma exists_critical_direction_of_energy_drop {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) (hnd : HasNondegenerateCracks hlam h)
    {g : ℕ → BarH2 lam}
    (hg_mem : ∀ k : ℕ, g k ∈ Metric.ball h (1 / (k + 1 : ℝ)) ∩ admissibleSet hlam)
    (hg_lt : ∀ k : ℕ, invEnergy ε W_star hlam (g k) < invEnergy ε W_star hlam h) :
    ∃ (w : BarH2 lam) (φ : ℕ → ℕ) (r : ℕ → ℝ) (w_seq : ℕ → BarH2 lam),
      StrictMono φ ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ k, ‖w_seq k‖ = 1) ∧ (∀ k, g k = h + r k • w_seq k) ∧
      TendstoUniformlyOn (fun k ↦ invDefVal hlam (w_seq (φ k))) (invDefVal hlam w) atTop
        (Icc 0 lam) ∧
      TendstoUniformlyOn (fun k ↦ invDefStrain hlam (w_seq (φ k))) (invDefStrain hlam w) atTop
        (Icc 0 lam) ∧
      w ∈ testSubmodule hlam ∧
      (∀ y ∈ brokenSet hlam h, 0 ≤ invDefStrain hlam w y) ∧
      (∀ y ∈ brokenSet hlam h, invDefStrain hlam w y = 0) ∧
      w ≠ 0 ∧ secondVariation ε W_star hlam h w ≤ 0 := by
  obtain ⟨hh, heq_var⟩ := (isEquilibrium_def ε W_star hlam h).1 heq
  let r : ℕ → ℝ := fun k ↦ ‖g k - h‖
  have hr_pos : ∀ k, 0 < r k := fun k ↦ norm_pos_iff.2 fun h0 ↦ by
    have hgh : g k = h := sub_eq_zero.1 h0; exact (hgh ▸ hg_lt k).false
  have hr_lt : ∀ k, r k < 1 / (k + 1 : ℝ) := fun k ↦ by
    simpa [r, Metric.mem_ball, dist_eq_norm] using (hg_mem k).1
  have hr_lim : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hr_pos k).le) (fun k ↦ (hr_lt k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let w_seq : ℕ → BarH2 lam := fun k ↦ (r k)⁻¹ • (g k - h)
  have hw_norm : ∀ k, ‖w_seq k‖ = 1 := fun k ↦ by
    dsimp [w_seq, r]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hr_pos k), inv_mul_cancel₀ (hr_pos k).ne']
  have hw_test : ∀ k, w_seq k ∈ testSubmodule hlam := fun k ↦
    Submodule.smul_mem _ _ (sub_mem_testSubmodule_of_mem_admissibleSet hlam (hg_mem k).2 hh)
  have hg_eq : ∀ k, g k = h + r k • w_seq k := fun k ↦ by
    dsimp [w_seq]; rw [smul_inv_smul₀ (hr_pos k).ne', add_sub_cancel]
  have hw_nonneg_B : ∀ k, ∀ y ∈ brokenSet hlam h, 0 ≤ invDefStrain hlam (w_seq k) y :=
    fun k y hy ↦ by
      obtain ⟨hyIcc, hy0⟩ := (mem_brokenSet_iff hlam h y).1 hy
      have hgk_str := ((mem_admissibleSet_iff hlam (g k)).1 (hg_mem k).2).2.2 y hyIcc
      dsimp [w_seq]; rw [invDefStrain_smul, invDefStrain_sub, hy0, sub_zero]
      exact mul_nonneg (inv_nonneg.2 (hr_pos k).le) hgk_str
  obtain ⟨w, φ, hφ, hcurv_weak, hval_unif, hstr_unif⟩ :=
    tendsto_subseq_barH2_compactness hlam w_seq (M := 1) fun k ↦ (hw_norm k).le
  have hw_test_lim : w ∈ testSubmodule hlam := by
    rw [mem_testSubmodule_iff]
    refine ⟨tendsto_nhds_unique (hval_unif.tendsto_at (left_mem_Icc.2 hlam.le))
        (tendsto_const_nhds.congr fun k ↦
          ((mem_testSubmodule_iff hlam _).1 (hw_test (φ k))).1.symm),
      tendsto_nhds_unique (hval_unif.tendsto_at (right_mem_Icc.2 hlam.le))
        (tendsto_const_nhds.congr fun k ↦
          ((mem_testSubmodule_iff hlam _).1 (hw_test (φ k))).2.symm)⟩
  have hw_nonneg_B_lim : ∀ y ∈ brokenSet hlam h, 0 ≤ invDefStrain hlam w y := fun y hy ↦
    ge_of_tendsto (hstr_unif.tendsto_at ((mem_brokenSet_iff hlam h y).1 hy).1)
      (Eventually.of_forall fun k ↦ hw_nonneg_B (φ k) y hy)
  have hw_fv_nonneg : ∀ k, 0 ≤ firstVariation ε W_star hlam h (w_seq k) := fun k ↦ by
    have h0 := heq_var (g k) (hg_mem k).2
    have hsub : g k - h = r k • w_seq k := by dsimp [w_seq]; rw [smul_inv_smul₀ (hr_pos k).ne']
    rw [hsub, firstVariation_smul_right] at h0; exact nonneg_of_mul_nonneg_right h0 (hr_pos k)
  have htay_ineq : ∀ δ' > (0 : ℝ), ∀ᶠ k in atTop, r k * firstVariation ε W_star hlam h (w_seq k) +
      (1 / 2) * r k ^ 2 * secondVariation ε W_star hlam h (w_seq k) ≤ δ' * r k ^ 2 :=
    fun δ' hδ' ↦ by
      obtain ⟨r_t, hrt_pos, htay⟩ := invEnergy_second_order_taylor ε hWs hlam h hδ'
      have hev_r : ∀ᶠ k in atTop, r k ≤ r_t := by
        filter_upwards [eventually_atTop.2 (Metric.tendsto_atTop.1 hr_lim r_t hrt_pos)] with k hk
        rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos k)] at hk; exact hk.le
      filter_upwards [hev_r] with k hk
      have h1 := (abs_le.1 (htay (g k - h) hk)).1
      have hsub : g k - h = r k • w_seq k := by dsimp [w_seq]; rw [smul_inv_smul₀ (hr_pos k).ne']
      rw [add_sub_cancel, hsub, firstVariation_smul_right, secondVariation_smul_right,
        norm_smul, Real.norm_eq_abs, abs_of_pos (hr_pos k), hw_norm k, mul_one] at h1
      linarith [hg_lt k]
  have hw_sv_le : ∀ δ > (0 : ℝ), ∀ᶠ k in atTop,
      secondVariation ε W_star hlam h (w_seq (φ k)) ≤ δ := fun δ hδ ↦ by
    filter_upwards [hφ.tendsto_atTop.eventually (htay_ineq (δ / 2) (half_pos hδ))] with k hk
    have hfv : 0 ≤ r (φ k) * firstVariation ε W_star hlam h (w_seq (φ k)) :=
      mul_nonneg (hr_pos (φ k)).le (hw_fv_nonneg (φ k))
    have hpos_r2 : 0 < (1 / 2 : ℝ) * r (φ k) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (hr_pos _))
    exact le_of_mul_le_mul_left (by linarith : (1 / 2 * r (φ k) ^ 2) *
      secondVariation ε W_star hlam h (w_seq (φ k)) ≤ (1 / 2 * r (φ k) ^ 2) * δ) hpos_r2
  have hw_fv_lim : Tendsto (fun k ↦ firstVariation ε W_star hlam h (w_seq (φ k))) atTop (𝓝 0) := by
    obtain ⟨K_sv, _, hbilin_le⟩ := exists_secondVariationBilin_bound hWs hlam h
    have hev_bd : ∀ᶠ k in atTop,
        firstVariation ε W_star hlam h (w_seq (φ k)) ≤ (1 + K_sv / 2) * r (φ k) := by
      filter_upwards [hφ.tendsto_atTop.eventually (htay_ineq 1 zero_lt_one)] with k hk
      have hsv_ge : -K_sv ≤ secondVariation ε W_star hlam h (w_seq (φ k)) := by
        have h1 := hbilin_le (w_seq (φ k)) (w_seq (φ k))
        rw [secondVariationBilin_self, hw_norm (φ k), mul_one, mul_one] at h1
        exact (abs_le.1 h1).1
      have hmul : (1 / 2) * r (φ k) ^ 2 * (-K_sv) ≤
          (1 / 2) * r (φ k) ^ 2 * secondVariation ε W_star hlam h (w_seq (φ k)) :=
        mul_le_mul_of_nonneg_left hsv_ge (by positivity)
      exact le_of_mul_le_mul_left (by linarith : r (φ k) *
        firstVariation ε W_star hlam h (w_seq (φ k)) ≤ r (φ k) * ((1 + K_sv / 2) * r (φ k)))
        (hr_pos (φ k))
    have hzero : Tendsto (fun k ↦ (1 + K_sv / 2) * r (φ k)) atTop (𝓝 0) := by
      simpa using (hr_lim.comp hφ.tendsto_atTop).const_mul (1 + K_sv / 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun k ↦ hw_fv_nonneg (φ k)) hev_bd
  have hw_ne_zero : w ≠ 0 := by
    intro hw0
    let C_P : ℝ := 2 * lam + 2 * lam ^ 2 + 1
    have hCP_pos : 0 < C_P := by dsimp [C_P]; positivity
    let c_curv : ℝ := ε ^ 2 / C_P ^ 2
    have hc_pos : 0 < c_curv := by dsimp [c_curv]; positivity
    have hcurv_lo : ∀ k, c_curv ≤
        ε ^ 2 * ∫ y in (0 : ℝ)..lam, invDefCurv (w_seq (φ k)) y ^ 2 := fun k ↦ by
      have hp := poincare_barH2_test hlam (hw_test (φ k)); rw [hw_norm (φ k)] at hp
      change 1 ≤ C_P * Real.sqrt (∫ y in Ioo 0 lam, invDefCurv (w_seq (φ k)) y ^ 2) at hp
      have hnn : 0 ≤ ∫ y in Ioo 0 lam, invDefCurv (w_seq (φ k)) y ^ 2 :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
      have hsq := pow_le_pow_left₀ zero_le_one hp 2
      rw [mul_pow, Real.sq_sqrt hnn, one_pow] at hsq
      have hdiv : 1 / C_P ^ 2 ≤ ∫ y in Ioo 0 lam, invDefCurv (w_seq (φ k)) y ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hCP_pos)]; linarith
      rw [intervalIntegral.integral_of_le hlam.le, integral_Ioc_eq_integral_Ioo]
      calc c_curv = ε ^ 2 * (1 / C_P ^ 2) := by dsimp [c_curv]; ring
        _ ≤ ε ^ 2 * ∫ y in Ioo 0 lam, invDefCurv (w_seq (φ k)) y ^ 2 :=
            mul_le_mul_of_nonneg_left hdiv (sq_nonneg ε)
    obtain ⟨M_mod, hM_mod⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := lam)).exists_bound_of_continuousOn
      ((continuous_invModulus hWs).comp (continuous_invDefStrain hlam h)).continuousOn
    let δ₀ : ℝ := c_curv / 4
    have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
    let η_sq : ℝ := δ₀ / (lam * (|M_mod| + 1))
    have hη_pos : 0 < Real.sqrt η_sq := Real.sqrt_pos.2 (div_pos hδ₀_pos (by positivity))
    rw [Metric.tendstoUniformlyOn_iff] at hstr_unif
    have hzero_str : ∀ y, invDefStrain hlam w y = 0 := fun y ↦ by
      rw [hw0, invDefStrain_def, map_zero]; rfl
    have hev_str : ∀ᶠ k in atTop, ∀ y ∈ Icc 0 lam,
        |invDefStrain hlam (w_seq (φ k)) y| ≤ Real.sqrt η_sq := by
      filter_upwards [hstr_unif (Real.sqrt η_sq) hη_pos] with k hk y hy
      have hd := hk y hy; rw [hzero_str y, Real.dist_eq, zero_sub, abs_neg] at hd; exact hd.le
    obtain ⟨k, hk1, hk2⟩ := (hev_str.and (hw_sv_le δ₀ hδ₀_pos)).exists
    have hmod_bd : |∫ y in (0 : ℝ)..lam, invModulus W_star (invDefStrain hlam h y) *
        invDefStrain hlam (w_seq (φ k)) y ^ 2| ≤ δ₀ := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := lam)
        (f := fun y ↦ invModulus W_star (invDefStrain hlam h y) *
          invDefStrain hlam (w_seq (φ k)) y ^ 2) (C := |M_mod| * η_sq) fun y hy ↦ by
        rw [uIoc_of_le hlam.le] at hy
        have hyIcc : y ∈ Icc 0 lam := Ioc_subset_Icc_self hy
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        have hsq : |invDefStrain hlam (w_seq (φ k)) y| ^ 2 ≤ η_sq :=
          (pow_le_pow_left₀ (abs_nonneg _) (hk1 y hyIcc) 2).trans_eq
            (Real.sq_sqrt (div_pos hδ₀_pos (by positivity)).le)
        exact mul_le_mul ((hM_mod y hyIcc).trans (le_abs_self M_mod)) hsq
          (sq_nonneg _) (abs_nonneg _)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hlam] at hnorm
      have hle_δ : (|M_mod| * η_sq) * lam ≤ δ₀ := by
        dsimp [η_sq]
        rw [show (|M_mod| * (δ₀ / (lam * (|M_mod| + 1)))) * lam =
          δ₀ * (|M_mod| / (|M_mod| + 1)) by field_simp [hlam.ne']]
        exact mul_le_of_le_one_right hδ₀_pos.le ((div_le_one (by positivity)).2 (by linarith))
      exact hnorm.trans hle_δ
    have hsv_split : secondVariation ε W_star hlam h (w_seq (φ k)) =
        ε ^ 2 * (∫ y in (0 : ℝ)..lam, invDefCurv (w_seq (φ k)) y ^ 2) +
          ∫ y in (0 : ℝ)..lam, invModulus W_star (invDefStrain hlam h y) *
            invDefStrain hlam (w_seq (φ k)) y ^ 2 := by
      rw [secondVariation_def, intervalIntegral.integral_add
        ((intervalIntegrable_invDefCurv_sq hlam _).const_mul _)
        (Continuous.intervalIntegrable (u := fun y ↦ invModulus W_star (invDefStrain hlam h y) *
          invDefStrain hlam (w_seq (φ k)) y ^ 2)
          (((continuous_invModulus hWs).comp (continuous_invDefStrain hlam h)).mul
            ((continuous_invDefStrain hlam (w_seq (φ k))).pow 2)) 0 lam),
        intervalIntegral.integral_const_mul]
    have hlow := hcurv_lo k; have hmod_neg := (abs_le.1 hmod_bd).1
    dsimp [δ₀] at hmod_neg hk2; linarith
  have hw_A : ∀ y ∈ brokenSet hlam h, invDefStrain hlam w y = 0 :=
    brokenSet_strain_limit_zero hε hWs hlam hh heq hnd (fun k ↦ hw_test (φ k)) hw_fv_lim
      hstr_unif hw_nonneg_B_lim
  have hle_w := secondVariation_le_of_tendsto_compact_le hWs hlam h hcurv_weak hstr_unif hw_sv_le
  exact ⟨w, φ, r, w_seq, hφ, hr_pos, hr_lim, hw_norm, hg_eq, hval_unif, hstr_unif,
    hw_test_lim, hw_nonneg_B_lim, hw_A, hw_ne_zero, hle_w⟩

/-- **Theorem 4.1 (`\label{c1th}`, Criterion 1 sufficient stability condition)**: if `h` is an
equilibrium (`IsEquilibrium`) with nondegenerate cracks (`HasNondegenerateCracks`) and strictly
positive second variation on all nonzero Criterion 1 variations `η ∈ admissibleVariationsOne hlam h`
satisfying `η' = 0` on `brokenSet hlam h`, then `h` is an unrestricted local minimizer
(`IsUnrestrictedLocalMin`). -/
theorem isUnrestrictedLocalMin_of_pos_secondVariation {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) (hnd : HasNondegenerateCracks hlam h)
    (hpos : ∀ η ∈ admissibleVariationsOne hlam h,
      (∀ y ∈ brokenSet hlam h, invDefStrain hlam η y = 0) →
      η ≠ 0 → 0 < secondVariation ε W_star hlam h η) :
    IsUnrestrictedLocalMin ε W_star hlam h := by
  classical
  by_contra hnot; rw [isUnrestrictedLocalMin_def] at hnot; push Not at hnot
  obtain ⟨hh, _⟩ := (isEquilibrium_def ε W_star hlam h).1 heq
  have hfail : ∀ k : ℕ, ∃ g ∈ Metric.ball h (1 / (k + 1 : ℝ)) ∩ admissibleSet hlam,
      invEnergy ε W_star hlam g < invEnergy ε W_star hlam h :=
    fun k ↦ hnot hh (Metric.ball h (1 / (k + 1 : ℝ))) Metric.isOpen_ball (convex_ball h _)
      (Metric.mem_ball_self (by positivity))
  choose g hg_mem hg_lt using hfail
  obtain ⟨w, _, _, _, _, _, _, _, _, _, _, hw_test, hw_nonneg_B, hw_A, hw_ne, hsv_le⟩ :=
    exists_critical_direction_of_energy_drop hε hWs hlam heq hnd hg_mem hg_lt
  have hw_adm1 : w ∈ admissibleVariationsOne hlam h :=
    (mem_admissibleVariationsOne_iff hlam h w).2 ⟨hw_test, hw_nonneg_B⟩
  have hpos_w := hpos w hw_adm1 hw_A hw_ne
  linarith

/-- **Theorem 4.2 (`\label{stabth}`, sufficient stability condition in `S_h`)**: if `h` is an
equilibrium (`IsEquilibrium`) with nondegenerate cracks (`HasNondegenerateCracks`) and strictly
positive second variation on `reducedVariations hlam h \ {0}`, then `h` is locally stable under
irreversibility (`IsLocallyStable`). -/
theorem isLocallyStable_of_pos_secondVariation_reduced {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) (hnd : HasNondegenerateCracks hlam h)
    (hpos : ∀ η ∈ reducedVariations hlam h, η ≠ 0 →
      0 < secondVariation ε W_star hlam h η) :
    IsLocallyStable ε W_star hlam h := by
  classical
  obtain ⟨hh, _⟩ := (isEquilibrium_def ε W_star hlam h).1 heq
  by_contra hnot; rw [isLocallyStable_def] at hnot; push Not at hnot
  have hfail : ∀ k : ℕ, ∃ g ∈ Metric.ball h (1 / (k + 1 : ℝ)) ∩ admissibleSet hlam,
      crackSet hlam h ⊆ crackSet hlam g ∧ invEnergy ε W_star hlam g < invEnergy ε W_star hlam h :=
    fun k ↦ hnot hh (Metric.ball h (1 / (k + 1 : ℝ))) Metric.isOpen_ball (convex_ball h _)
      (Metric.mem_ball_self (by positivity))
  choose g hg_mem hg_cr hg_lt using hfail
  obtain ⟨w, φ, r, w_seq, hφ, hr_pos, hr_lim, hw_norm, hg_eq, hval_unif, hstr_unif,
    hw_test, hw_nonneg_B, hw_A, hw_ne, hsv_le⟩ :=
    exists_critical_direction_of_energy_drop hε hWs hlam heq hnd hg_mem hg_lt
  have hw_B : ∀ y_c ∈ crackFaces hlam h, invDefVal hlam w y_c = 0 :=
    crackFace_limit_zero hε hWs hlam hh heq hnd (fun k ↦ hr_pos (φ k))
      (hr_lim.comp hφ.tendsto_atTop) (fun k ↦ hw_norm (φ k)) (fun k ↦ hg_eq (φ k))
      (fun k ↦ hg_cr (φ k)) hval_unif hstr_unif hw_A
  have hw_adm : w ∈ admissibleVariations hlam h := by
    rw [mem_admissibleVariations_iff]; exact ⟨hw_test, hw_nonneg_B, hw_B⟩
  have hpos_w := hpos w (mem_reducedVariations_of_strain_zero hlam h hw_adm hw_A) hw_ne
  linarith

/-- **Theorem 4.2 (`\label{stabth}`, sufficient stability condition in `V_h`)**: under
`HasNondegenerateCracks`, `admissibleVariations hlam h = reducedVariations hlam h`, so strict
positivity of the second variation on `admissibleVariations hlam h \ {0}` implies local
stability. -/
theorem isLocallyStable_of_pos_secondVariation_admissible {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) (hnd : HasNondegenerateCracks hlam h)
    (hpos : ∀ η ∈ admissibleVariations hlam h, η ≠ 0 →
      0 < secondVariation ε W_star hlam h η) :
    IsLocallyStable ε W_star hlam h :=
  isLocallyStable_of_pos_secondVariation_reduced hε hWs hlam heq hnd fun η hη hne ↦
    hpos η ((admissibleVariations_eq_reducedVariations hlam hnd).symm ▸ hη) hne

/-- **Finite unbroken-component decomposition of `goodSet`**: under `HasNondegenerateCracks`,
`(0, lam) ∩ goodSet hlam h` is a nonempty finite disjoint union of open intervals `(r i, s i)`
whose endpoints lie in `{0, lam} ∪ crackFaces hlam h`. -/
theorem exists_finite_goodSet_partition (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) (hnd : HasNondegenerateCracks hlam h) :
    ∃ (N : ℕ) (r s : Fin N → ℝ), 0 < N ∧ (∀ i, r i < s i) ∧
      (Pairwise fun i j ↦ Disjoint (Ioo (r i) (s i)) (Ioo (r j) (s j))) ∧
      (∀ i, Ioo (r i) (s i) ⊆ goodSet hlam h) ∧
      (∀ i, (r i = 0 ∨ r i ∈ crackFaces hlam h) ∧ (s i = lam ∨ s i ∈ crackFaces hlam h)) ∧
      (⋃ i, Ioo (r i) (s i)) = Ioo 0 lam ∩ goodSet hlam h := by
  classical
  let F : Finset ℝ := (finite_crackFaces_of_hasNondegenerateCracks hlam hnd).toFinset ∪ {0, lam}
  let IsMaxComp : ℝ × ℝ → Prop := fun p ↦
    p.1 < p.2 ∧ Ioo p.1 p.2 ⊆ Ioo 0 lam \ brokenSet hlam h ∧
      ∀ a' b' : ℝ, Ioo a' b' ⊆ Ioo 0 lam \ brokenSet hlam h →
        ¬ Disjoint (Ioo p.1 p.2) (Ioo a' b') → Ioo a' b' ⊆ Ioo p.1 p.2
  let S : Finset (ℝ × ℝ) := (F ×ˢ F).filter IsMaxComp
  let N : ℕ := S.card; let e : ↥S ≃ Fin N := S.equivFin
  let r : Fin N → ℝ := fun i ↦ (e.symm i).1.1; let s : Fin N → ℝ := fun i ↦ (e.symm i).1.2
  have hgood_eq : Ioo 0 lam \ brokenSet hlam h = Ioo 0 lam ∩ goodSet hlam h := by
    ext y; simp only [Set.mem_sdiff, mem_inter_iff, goodSet_def]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Ioo_subset_Icc_self h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hcomp_mem : ∀ y₀ ∈ Ioo 0 lam \ brokenSet hlam h, ∃ p ∈ S, y₀ ∈ Ioo p.1 p.2 := by
    intro y₀ hy₀
    obtain ⟨a, b, hay₀, hy₀b, hsub_ab, ha_end, hb_end, hmax⟩ := open_good_component hlam h hy₀
    have hab : a < b := hay₀.trans hy₀b
    have hsub_good : Ioo a b ⊆ goodSet hlam h := fun z hz ↦ (hgood_eq ▸ hsub_ab hz).2
    have haF : a ∈ F := by
      rcases ha_end with rfl | haB
      · simp [F]
      · simp [F, crackFaces_eq_brokenSet_inter_closure_goodSet, haB,
          closure_mono hsub_good (closure_Ioo hab.ne ▸ left_mem_Icc.2 hab.le)]
    have hbF : b ∈ F := by
      rcases hb_end with rfl | hbB
      · simp [F]
      · simp [F, crackFaces_eq_brokenSet_inter_closure_goodSet, hbB,
          closure_mono hsub_good (closure_Ioo hab.ne ▸ right_mem_Icc.2 hab.le)]
    exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨haF, hbF⟩, hab, hsub_ab, hmax⟩,
      hay₀, hy₀b⟩
  have hN_pos : 0 < N := by
    obtain ⟨y₀, hy₀⟩ := goodSet_nonempty_of_mem_admissibleSet hlam hh
    obtain ⟨_, hy₀ne⟩ := (mem_goodSet_iff hlam h y₀).1 hy₀
    have hcl : y₀ ∈ closure (Ioo 0 lam) := by rwa [closure_Ioo hlam.ne]
    obtain ⟨y₁, hy₁ne, hy₁Ioo⟩ :=
      mem_closure_iff.1 hcl _ (isOpen_ne.preimage (continuous_invDefStrain hlam h)) hy₀ne
    obtain ⟨p, hp, _⟩ := hcomp_mem y₁
      ⟨hy₁Ioo, fun hy₁B ↦ hy₁ne ((mem_brokenSet_iff hlam h y₁).1 hy₁B).2⟩
    exact Finset.card_pos.2 ⟨p, hp⟩
  have hIoo_sub_le : ∀ {a b c d : ℝ}, a < b → Ioo a b ⊆ Ioo c d → c ≤ a ∧ b ≤ d := by
    intro a b c d hab hsub
    refine ⟨le_of_not_gt fun hca ↦ ?_, le_of_not_gt fun hbd ↦ ?_⟩
    · have hm : (a + min b c) / 2 ∈ Ioo a b :=
        ⟨by linarith [lt_min hab hca], by linarith [min_le_left b c]⟩
      linarith [(hsub hm).1, min_le_right b c]
    · have hm : (max a d + b) / 2 ∈ Ioo a b :=
        ⟨by linarith [le_max_left a d], by linarith [max_lt hab hbd]⟩
      linarith [(hsub hm).2, le_max_right a d]
  have hrs : ∀ i, r i < s i := fun i ↦ (Finset.mem_filter.1 (e.symm i).2).2.1
  have hdisj : Pairwise fun i j ↦ Disjoint (Ioo (r i) (s i)) (Ioo (r j) (s j)) := by
    intro i j hij; by_contra hndisj
    have h1 := (Finset.mem_filter.1 (e.symm i).2).2
    have h2 := (Finset.mem_filter.1 (e.symm j).2).2
    have hle1 := hIoo_sub_le (hrs i) (h2.2.2 _ _ h1.2.1 (by rwa [disjoint_comm]))
    have hle2 := hIoo_sub_le (hrs j) (h1.2.2 _ _ h2.2.1 hndisj)
    exact hij (e.symm.injective (Subtype.ext
      (Prod.ext (le_antisymm hle2.1 hle1.1) (le_antisymm hle1.2 hle2.2))))
  have hsub : ∀ i, Ioo (r i) (s i) ⊆ goodSet hlam h := fun i y hy ↦
    (hgood_eq ▸ ((Finset.mem_filter.1 (e.symm i).2).2.2.1 hy)).2
  have hend : ∀ i, (r i = 0 ∨ r i ∈ crackFaces hlam h) ∧
      (s i = lam ∨ s i ∈ crackFaces hlam h) := fun i ↦ by
    have hmem := Finset.mem_filter.1 (e.symm i).2
    have hprod := Finset.mem_product.1 hmem.1
    obtain ⟨h0_le, hs_le⟩ := hIoo_sub_le (hrs i) fun y hy ↦ (hmem.2.2.1 hy).1
    have hr_lt_lam : r i < lam := (hrs i).trans_le hs_le
    have hs_pos : 0 < s i := h0_le.trans_lt (hrs i)
    simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Set.Finite.mem_toFinset] at hprod
    refine ⟨?_, ?_⟩
    · rcases hprod.1 with hcf | hr0 | hrl
      · exact Or.inr hcf
      · exact Or.inl hr0
      · dsimp [r] at hr_lt_lam; linarith
    · rcases hprod.2 with hcf | hs0 | hsl
      · exact Or.inr hcf
      · dsimp [s] at hs_pos; linarith
      · exact Or.inl hsl
  have hunion : (⋃ i, Ioo (r i) (s i)) = Ioo 0 lam ∩ goodSet hlam h := by
    rw [← hgood_eq]; ext y; simp only [mem_iUnion]; constructor
    · rintro ⟨i, hy⟩; exact (Finset.mem_filter.1 (e.symm i).2).2.2.1 hy
    · intro hy; obtain ⟨p, hp, hyp⟩ := hcomp_mem y hy
      refine ⟨e ⟨p, hp⟩, ?_⟩; simpa [r, s] using hyp
  exact ⟨N, r, s, hN_pos, hrs, hdisj, hsub, hend, hunion⟩

/-- **Corollary 4.1 (`\label{cor1}`, component-wise stability criterion)**: if `(0, lam) ∩ goodSet`
decomposes into finitely many disjoint open intervals `(r i, s i)` with endpoints in
`{0, lam} ∪ crackFaces hlam h`, and `secondVariation` is strictly positive on nonzero variations
in `reducedVariations hlam h` supported on each `(r i, s i)`, then `h` is locally stable. -/
theorem isLocallyStable_of_component_pos_secondVariation {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) (hnd : HasNondegenerateCracks hlam h)
    {N : ℕ} (r s : Fin N → ℝ) (hrs : ∀ i, r i < s i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Ioo (r i) (s i)) (Ioo (r j) (s j)))
    (hsub : ∀ i, Ioo (r i) (s i) ⊆ goodSet hlam h)
    (hend : ∀ i, (r i = 0 ∨ r i ∈ crackFaces hlam h) ∧
      (s i = lam ∨ s i ∈ crackFaces hlam h))
    (hunion : (⋃ i, Ioo (r i) (s i)) = Ioo 0 lam ∩ goodSet hlam h)
    (hpos : ∀ i, ∀ ηi ∈ reducedVariations hlam h,
      (∀ y ∈ Icc 0 lam, y ∉ Ioo (r i) (s i) → invDefVal hlam ηi y = 0) →
      ηi ≠ 0 → 0 < secondVariation ε W_star hlam h ηi) :
    IsLocallyStable ε W_star hlam h := by
  refine isLocallyStable_of_pos_secondVariation_reduced hε hWs hlam heq hnd fun η hη hη_ne ↦ ?_
  obtain ⟨hη_adm, hη_strB, hη_valB⟩ := (mem_reducedVariations_iff hlam h η).1 hη
  obtain ⟨hη0, hηl⟩ := (mem_testSubmodule_iff hlam η).1
    ((mem_admissibleVariations_iff hlam h η).1 hη_adm).1
  have hsub_Ioo : ∀ i, Ioo (r i) (s i) ⊆ Ioo 0 lam := fun i y hy ↦ (hunion ▸ mem_iUnion.2 ⟨i, hy⟩).1
  have hex_restr : ∀ i : Fin N, ∃ ηi : BarH2 lam,
      (∀ y ∈ Icc (r i) (s i), invDefVal hlam ηi y = invDefVal hlam η y ∧
        invDefStrain hlam ηi y = invDefStrain hlam η y) ∧
      (∀ y ∈ Icc 0 lam, y ∉ Ioo (r i) (s i) → invDefVal hlam ηi y = 0) ∧
      (∀ y ∈ Icc 0 lam, y ∉ Icc (r i) (s i) → invDefStrain hlam ηi y = 0) ∧
      invDefCurv ηi =ᵐ[volume.restrict (Ioo 0 lam)]
        fun y ↦ if y ∈ Ioo (r i) (s i) then invDefCurv η y else 0 := fun i ↦
    exists_barH2_restrict_open_interval hlam (hrs i) (hsub_Ioo i) η
      ((hend i).1.elim (· ▸ hη0) fun hrC ↦ hη_valB (r i) (crackFaces_subset_brokenSet hlam h hrC))
      ((hend i).2.elim (· ▸ hηl) fun hsC ↦ hη_valB (s i) (crackFaces_subset_brokenSet hlam h hsC))
      ((hend i).1.elim Or.inl fun hrC ↦
        Or.inr (hη_strB (r i) (crackFaces_subset_brokenSet hlam h hrC)))
      ((hend i).2.elim Or.inl fun hsC ↦
        Or.inr (hη_strB (s i) (crackFaces_subset_brokenSet hlam h hsC)))
  choose ηi hηi_in hηi_out_val hηi_out_str hηi_curv using hex_restr
  have hηi_red : ∀ i, ηi i ∈ reducedVariations hlam h := fun i ↦ by
    have htest : ηi i ∈ testSubmodule hlam := (mem_testSubmodule_iff hlam _).2
      ⟨hηi_out_val i 0 (left_mem_Icc.2 hlam.le) fun h0 ↦ lt_irrefl 0 (hsub_Ioo i h0).1,
       hηi_out_val i lam (right_mem_Icc.2 hlam.le) fun hl ↦ lt_irrefl lam (hsub_Ioo i hl).2⟩
    have hstrB : ∀ y ∈ brokenSet hlam h, invDefStrain hlam (ηi i) y = 0 := fun y hy ↦ by
      by_cases hy_rs : y ∈ Icc (r i) (s i)
      · rw [(hηi_in i y hy_rs).2, hη_strB y hy]
      · exact hηi_out_str i y ((mem_brokenSet_iff hlam h y).1 hy).1 hy_rs
    have hvalB : ∀ y ∈ brokenSet hlam h, invDefVal hlam (ηi i) y = 0 := fun y hy ↦
      hηi_out_val i y ((mem_brokenSet_iff hlam h y).1 hy).1 fun hyIoo ↦
        disjoint_left.mp (disjoint_brokenSet_goodSet hlam h) hy (hsub i hyIoo)
    rw [mem_reducedVariations_iff, mem_admissibleVariations_iff]
    exact ⟨⟨htest, fun y hy ↦ (hstrB y hy).ge,
      fun y_c hy_c ↦ hvalB y_c (crackFaces_subset_brokenSet hlam h hy_c)⟩, hstrB, hvalB⟩
  have hηi_sv_nn : ∀ i, 0 ≤ secondVariation ε W_star hlam h (ηi i) := fun i ↦ by
    by_cases hi0 : ηi i = 0
    · rw [hi0, show (0 : BarH2 lam) = (0 : ℝ) • 0 by simp, secondVariation_smul_right]; norm_num
    · exact (hpos i (ηi i) (hηi_red i) (hηi_out_val i) hi0).le
  have hex_nz : ∃ i₀ : Fin N, ηi i₀ ≠ 0 := by
    by_contra hno; push Not at hno
    refine hη_ne (invDefVal_injective hlam fun y hy ↦ ?_)
    have h0_val : invDefVal hlam (0 : BarH2 lam) y = 0 := by
      rw [show (0 : BarH2 lam) = (0 : ℝ) • 0 by simp, invDefVal_smul, zero_mul]
    rw [h0_val]
    rcases eq_or_lt_of_le hy.1 with rfl | hy_gt
    · exact hη0
    · rcases eq_or_lt_of_le hy.2 with hy_lam | hy_lt
      · exact hy_lam ▸ hηl
      · by_cases hyB : y ∈ brokenSet hlam h
        · exact hη_valB y hyB
        · have hyG : y ∈ Ioo 0 lam ∩ goodSet hlam h :=
            ⟨⟨hy_gt, hy_lt⟩, (mem_goodSet_iff hlam h y).2
              ⟨hy, fun h0 ↦ hyB ((mem_brokenSet_iff hlam h y).2 ⟨hy, h0⟩)⟩⟩
          obtain ⟨i, hi⟩ := mem_iUnion.1 (hunion ▸ hyG)
          rw [← (hηi_in i y (Ioo_subset_Icc_self hi)).1, hno i]; exact h0_val
  obtain ⟨i₀, hi₀_ne⟩ := hex_nz
  have hsum_pos : 0 < ∑ i : Fin N, secondVariation ε W_star hlam h (ηi i) := by
    have h1 := hpos i₀ (ηi i₀) (hηi_red i₀) (hηi_out_val i₀) hi₀_ne
    have h2 := Finset.single_le_sum (fun j _ ↦ hηi_sv_nn j) (Finset.mem_univ i₀)
    linarith
  let F_η : ℝ → ℝ := fun y ↦ ε ^ 2 * invDefCurv η y ^ 2 +
    invModulus W_star (invDefStrain hlam h y) * invDefStrain hlam η y ^ 2
  have hint_F : Integrable F_η (volume.restrict (Ioo 0 lam)) :=
    ((memLp_invDefCurv η).integrable_sq.const_mul (ε ^ 2)).add
      ((((continuous_invModulus hWs).comp (continuous_invDefStrain hlam h)).mul
        ((continuous_invDefStrain hlam η).pow 2)).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self)
  have hsv_i : ∀ i : Fin N, secondVariation ε W_star hlam h (ηi i) =
      ∫ y in Ioo 0 lam, (Ioo (r i) (s i)).indicator F_η y := fun i ↦ by
    rw [secondVariation_def, intervalIntegral.integral_of_le hlam.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hηi_curv i, ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (Measure.ae_ne volume (r i)),
      ae_restrict_of_ae (Measure.ae_ne volume (s i))] with y hyc hyIoo hner hnes
    by_cases hyG : y ∈ Ioo (r i) (s i)
    · dsimp [F_η]
      rw [hyc, ite_eq_left_iff.mpr fun hc ↦ absurd hyG hc,
        (hηi_in i y (Ioo_subset_Icc_self hyG)).2, indicator_of_mem hyG]
    · have hnot_Icc : y ∉ Icc (r i) (s i) := fun hc ↦
        hyG ⟨lt_of_le_of_ne hc.1 hner.symm, lt_of_le_of_ne hc.2 hnes⟩
      dsimp [F_η]
      rw [hyc, ite_eq_right_iff.mpr fun hc ↦ absurd hc hyG,
        hηi_out_str i y (Ioo_subset_Icc_self hyIoo) hnot_Icc, indicator_of_notMem hyG]
      ring
  have hsum_eq : ∑ i : Fin N, secondVariation ε W_star hlam h (ηi i) =
      ∫ y in Ioo 0 lam, ∑ i : Fin N, (Ioo (r i) (s i)).indicator F_η y := by
    simp_rw [hsv_i]
    exact (MeasureTheory.integral_finsetSum Finset.univ
      fun i _ ↦ hint_F.indicator measurableSet_Ioo).symm
  have hpt_le : ∀ᵐ y ∂volume.restrict (Ioo 0 lam),
      (∑ i : Fin N, (Ioo (r i) (s i)).indicator F_η y) ≤ F_η y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hyIoo
    by_cases hex : ∃ i₀ : Fin N, y ∈ Ioo (r i₀) (s i₀)
    · obtain ⟨i₁, hi₁⟩ := hex
      rw [Finset.sum_eq_single i₁ (fun j _ hj ↦
          indicator_of_notMem (disjoint_right.1 (hdisj hj) hi₁) F_η)
          (fun hm ↦ False.elim (hm (Finset.mem_univ i₁))), indicator_of_mem hi₁]
    · push Not at hex
      have hnot_G : y ∉ goodSet hlam h := fun hyG ↦
        let ⟨i, hi⟩ := mem_iUnion.1 (hunion ▸ ⟨hyIoo, hyG⟩); hex i hi
      have hyB : y ∈ brokenSet hlam h := by
        by_contra hnotB
        exact hnot_G ((mem_goodSet_iff hlam h y).2 ⟨Ioo_subset_Icc_self hyIoo,
          fun h0 ↦ hnotB ((mem_brokenSet_iff hlam h y).2 ⟨Ioo_subset_Icc_self hyIoo, h0⟩)⟩)
      rw [Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (hex i) F_η]
      dsimp [F_η]; rw [hη_strB y hyB, zero_pow (by norm_num), mul_zero, add_zero]; positivity
  have hsum_le : ∑ i : Fin N, secondVariation ε W_star hlam h (ηi i) ≤
      secondVariation ε W_star hlam h η := by
    rw [hsum_eq, secondVariation_def, intervalIntegral.integral_of_le hlam.le,
      integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.integral_mono_ae
      (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hint_F.indicator measurableSet_Ioo)
      hint_F hpt_le
  linarith

end StabilityCore

end Papers.arxiv_2512_04479

end
