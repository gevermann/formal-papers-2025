module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Clarkson, Konstantin Avrachenkov,
   Eitan Altman, "Queues with inspection cost: To see or not to see?", arXiv:2503.13232 (v1),
   https://arxiv.org/abs/2503.13232, DOI: https://doi.org/10.1007/s11134-025-09940-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.PopulationGame
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2503_13232.ThresholdCrossing

/-!
# Canonical Equivalence Bridges, Sensitivity Summary, and Non-Vacuity Witnesses

Provides canonical order/game-theoretic equivalence bridges (`naorThreshold_isGreatest`,
`isNashEquilibrium_iff_forall_strategy`, `isNashEquilibrium_iff_popGame`, and
`isNashEquilibrium_iff_isNashEquilibriumOn_stdSimplex`), the Section 5.4 (`sec:summarySW`)
comparative-statics summary (`socialWelfare_sensitivity_summary`), and unconditional non-degenerate
rational witnesses verifying the joint hypotheses of every regime-restricted theorem in
`Papers.arxiv_2503_13232`.

## Main declarations

- `naorThreshold_isGreatest`: `IsGreatest {q : ℕ | (q : ℝ) < R * μ / c_w} (naorThreshold mu R c_w)`
  (`\eqref{eqn:ne_def}`).
- `isNashEquilibrium_iff_forall_strategy`: equivalence between `IsNashEquilibrium` and expected
  payoff maximization over all valid mixed strategies `IsValidStrategy` (`Section 4`,
  `sec:find_eq`).
- `strategyVec`, `strategyVec_mem_scaledSimplex_iff`, `strategyToSimplex`, `queuePopGame`,
  `isNashEquilibrium_iff_popGame`: canonical carrier equivalence bridging `IsNashEquilibrium` to
  `GameTheory.PopulationGame.IsNashEquilibrium` on `GameTheory.scaledSimplex (Fin 3) 1`.
- `queueSymmPayoff`, `isNashEquilibrium_iff_isNashEquilibriumOn_stdSimplex`: canonical 2-player
  symmetric mixed-strategy game bridge onto `GameTheory.IsNashEquilibriumOn` over
  `Convexity.StdSimplex ℝ (Fin 3)`.
- `socialWelfare_sensitivity_summary`: unified Section 5.4 (`sec:summarySW`) sensitivity comparison
  between increasing `R` and decreasing `C_I` across Green, Blue, Cyan, and balking regions.
- `nonvacuity_lemma1_condExpectedQueueGe_mono`, `nonvacuity_lemma2_and_corollary3`,
  `nonvacuity_proposition7_and_proposition8`, `nonvacuity_scenario1_some_inspect_equilibrium`,
  `nonvacuity_corollary9_scenario2_noBalk`, `nonvacuity_proposition10_scenario3_no_blind_join`,
  `nonvacuity_socialWelfare_regions_and_theorem12`, `nonvacuity_lemma11_and_lemma13`,
  `nonvacuity_brown_equilibrium`, `nonvacuity_theorem12_balking`,
  `nonvacuity_socialWelfare_sensitivity_summary`: explicit joint-hypothesis non-vacuity witnesses.

## Source correspondence

- `PriceofInfo.tex`, Section 2 (`\eqref{eqn:ne_def}`), Section 4
  (`sec:find_eq`), and Section 5.4 (`sec:summarySW`).

## Formalization Notes

- None in this module.
-/

public section

namespace Papers.arxiv_2503_13232

noncomputable section

/-- Naor's optimal threshold `n_e` is the greatest natural number strictly below `R * μ / c_w`
(`\eqref{eqn:ne_def}`). -/
theorem naorThreshold_isGreatest {mu R c_w : ℝ} (hcw : 0 < c_w) (hR : c_w < R * mu) :
    IsGreatest {q : ℕ | (q : ℝ) < R * mu / c_w} (naorThreshold mu R c_w) := by
  have hn1 : 1 ≤ naorThreshold mu R c_w := one_le_naorThreshold hcw hR
  obtain ⟨hlt, hle⟩ := (naorThreshold_eq_iff hcw hn1).1 rfl
  refine ⟨(lt_div_iff₀ hcw).2 hlt, fun q hq ↦ ?_⟩
  have hq_mul : (q : ℝ) * c_w < R * mu := (lt_div_iff₀ hcw).1 hq
  have hlt_cast : (q : ℝ) < ((naorThreshold mu R c_w + 1 : ℕ) : ℝ) := by
    by_contra hge
    have hle_cast : ((naorThreshold mu R c_w + 1 : ℕ) : ℝ) ≤ (q : ℝ) := not_lt.mp hge
    have hmul_le := mul_le_mul_of_nonneg_right hle_cast hcw.le
    linarith
  exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt_cast)

/-- Best-response characterization of symmetric Nash equilibrium (`Section 4`, `sec:find_eq`):
`(P_I, P_J)` is a Nash equilibrium iff it is a valid mixed strategy maximizing expected payoff
`p_I * U_I(P_I, P_J) + p_J * U_J(P_I, P_J)` over all valid mixed strategies `(p_I, p_J)`. -/
theorem isNashEquilibrium_iff_forall_strategy {lam mu R c_w C_I P_I P_J : ℝ} :
    IsNashEquilibrium lam mu R c_w C_I P_I P_J ↔
      IsValidStrategy P_I P_J ∧
        ∀ p_I p_J : ℝ, IsValidStrategy p_I p_J →
          p_I * utilityInspect lam mu R c_w C_I P_I P_J +
            p_J * utilityJoin lam mu R c_w P_I P_J ≤
          P_I * utilityInspect lam mu R c_w C_I P_I P_J +
            P_J * utilityJoin lam mu R c_w P_I P_J := by
  rw [isNashEquilibrium_def]
  set UI := utilityInspect lam mu R c_w C_I P_I P_J
  set UJ := utilityJoin lam mu R c_w P_I P_J
  constructor
  · rintro ⟨hs, hI, hJ, hB⟩
    refine ⟨hs, fun p_I p_J hp_s ↦ ?_⟩
    have hs_raw := isValidStrategy_iff.mp hs
    have hp_raw := isValidStrategy_iff.mp hp_s
    set M := max (max UI UJ) 0
    have hUI_M : UI ≤ M := le_trans (le_max_left UI UJ) (le_max_left _ 0)
    have hUJ_M : UJ ≤ M := le_trans (le_max_right UI UJ) (le_max_left _ 0)
    have h0_M : 0 ≤ M := le_max_right _ 0
    have hp_le : p_I * UI + p_J * UJ ≤ M := by
      have h1 : p_I * UI ≤ p_I * M := mul_le_mul_of_nonneg_left hUI_M hp_raw.1
      have h2 : p_J * UJ ≤ p_J * M := mul_le_mul_of_nonneg_left hUJ_M hp_raw.2.1
      have h3 : (1 - p_I - p_J) * 0 ≤ (1 - p_I - p_J) * M :=
        mul_le_mul_of_nonneg_left h0_M (by linarith [hp_raw.2.2])
      linarith
    have hPI_eq : P_I * (M - UI) = 0 := by
      rcases eq_or_lt_of_le hs_raw.1 with h0 | hpos
      · rw [← h0, zero_mul]
      · obtain ⟨hJI, h0I⟩ := hI hpos
        have hM : M = UI := le_antisymm (max_le (max_le le_rfl hJI) h0I) hUI_M
        rw [hM, sub_self, mul_zero]
    have hPJ_eq : P_J * (M - UJ) = 0 := by
      rcases eq_or_lt_of_le hs_raw.2.1 with h0 | hpos
      · rw [← h0, zero_mul]
      · obtain ⟨hIJ, h0J⟩ := hJ hpos
        have hM : M = UJ := le_antisymm (max_le (max_le hIJ le_rfl) h0J) hUJ_M
        rw [hM, sub_self, mul_zero]
    have hPB_eq : balkProb P_I P_J * (M - 0) = 0 := by
      have hPB_nn : 0 ≤ balkProb P_I P_J := by rw [balkProb_apply]; linarith [hs_raw.2.2]
      rcases eq_or_lt_of_le hPB_nn with h0 | hpos
      · rw [← h0, zero_mul]
      · obtain ⟨hI0, hJ0⟩ := hB hpos
        have hM : M = 0 := max_eq_right (max_le hI0 hJ0)
        rw [hM, sub_self, mul_zero]
    rw [balkProb_apply] at hPB_eq
    have hP_eq : P_I * UI + P_J * UJ = M := by linarith
    linarith
  · rintro ⟨hs, hmax⟩
    have hs_raw := isValidStrategy_iff.mp hs
    refine ⟨hs, fun hPI ↦ ?_, fun hPJ ↦ ?_, fun hB ↦ ?_⟩
    · have h1 := hmax 0 (P_I + P_J)
        (isValidStrategy_iff.mpr ⟨le_rfl, by linarith, by linarith⟩)
      have h2 := hmax 0 P_J
        (isValidStrategy_iff.mpr ⟨le_rfl, hs_raw.2.1, by linarith⟩)
      have hJI : P_I * (UJ - UI) ≤ 0 := by linarith
      have h0I : 0 ≤ P_I * UI := by linarith
      exact ⟨sub_nonpos.mp (nonpos_of_mul_nonpos_right hJI hPI),
        nonneg_of_mul_nonneg_right h0I hPI⟩
    · have h1 := hmax (P_I + P_J) 0
        (isValidStrategy_iff.mpr ⟨by linarith, le_rfl, by linarith⟩)
      have h2 := hmax P_I 0
        (isValidStrategy_iff.mpr ⟨hs_raw.1, le_rfl, by linarith⟩)
      have hIJ : P_J * (UI - UJ) ≤ 0 := by linarith
      have h0J : 0 ≤ P_J * UJ := by linarith
      exact ⟨sub_nonpos.mp (nonpos_of_mul_nonpos_right hIJ hPJ),
        nonneg_of_mul_nonneg_right h0J hPJ⟩
    · rw [balkProb_apply] at hB
      have h1 := hmax (1 - P_J) P_J
        (isValidStrategy_iff.mpr ⟨by linarith, hs_raw.2.1, by linarith⟩)
      have h2 := hmax P_I (1 - P_I)
        (isValidStrategy_iff.mpr ⟨hs_raw.1, by linarith, by linarith⟩)
      have hI0 : (1 - P_I - P_J) * UI ≤ 0 := by linarith
      have hJ0 : (1 - P_I - P_J) * UJ ≤ 0 := by linarith
      exact ⟨nonpos_of_mul_nonpos_right hI0 hB, nonpos_of_mul_nonpos_right hJ0 hB⟩

/-- Section 5.4 (`sec:summarySW`) comparative-statics summary: for equal marginal step `δ > 0`,
increasing `R` dominates in Green (`P_J^* = 1`), decreasing `C_I` dominates in Blue (`P_I^* = 1`)
and strictly exceeds unit rate in Cyan (`P_B^* = 0, P_I^*, P_J^* < 1`), and `SW = 0` when
`P_B^* > 0`. -/
theorem socialWelfare_sensitivity_summary {lam mu R c_w C_I δ : ℝ}
    (hp : IsValidParams lam mu R c_w C_I) (hδ : 0 < δ) :
    (c_w / (mu - lam) < R → costNoInspect1 lam mu R c_w ≤ C_I →
      socialWelfare lam mu (R + δ) c_w C_I - socialWelfare lam mu R c_w C_I = δ) ∧
    (0 < C_I → δ ≤ C_I →
      (∀ r : ℝ, R ≤ r → r ≤ R + δ → C_I ≤ costAllInspect lam mu r c_w) →
      socialWelfare lam mu (R + δ) c_w C_I - socialWelfare lam mu R c_w C_I < δ ∧
      socialWelfare lam mu R c_w (C_I - δ) - socialWelfare lam mu R c_w C_I = δ) ∧
    (costAllInspect12 lam mu R c_w < C_I →
      C_I < costNoInspect1 lam mu (R + δ) c_w →
      0 ≤ utilityInspect lam mu R c_w C_I
        (1 - noBalkEquilJoinProb lam mu R c_w C_I) (noBalkEquilJoinProb lam mu R c_w C_I) →
      naorThreshold mu (R + δ) c_w = naorThreshold mu R c_w →
      δ ≤ C_I →
      socialWelfare lam mu (R + δ) c_w C_I - socialWelfare lam mu R c_w C_I < δ ∧
      δ < socialWelfare lam mu R c_w (C_I - δ) - socialWelfare lam mu R c_w C_I) ∧
    (0 < balkProb (equilStrategy lam mu R c_w C_I).1 (equilStrategy lam mu R c_w C_I).2 →
      socialWelfare lam mu R c_w C_I = 0) := by
  have hb := hp.toBase
  obtain ⟨hlam, hlmu, hcw, hmu, hR_gt, _, _⟩ := baseParams_props hb
  refine ⟨fun hS1 hCI ↦ ?_, fun hCI_pos hδ_le hBlue_seg ↦ ?_,
    fun hCI_lo hCI_hi' hUI_nn hn_eq hδ_le ↦ ?_, fun hB ↦ ?_⟩
  · have h := (socialWelfare_green_region hp hS1 hCI).2.1 (R + δ) (lt_add_of_pos_right R hδ)
    linarith
  · have hCI_R : C_I ≤ costAllInspect lam mu R c_w := hBlue_seg R le_rfl (by linarith)
    have hB := socialWelfare_blue_region hp hCI_R
    have h1 := hB.2.1 (C_I - δ) (sub_nonneg.mpr hδ_le) (by linarith)
    obtain ⟨_, hsw_R, _, hlt1⟩ := hB.2.2 hCI_pos (R + δ) (lt_add_of_pos_right R hδ) hBlue_seg
    have hmul : (1 - trafficIntensity lam mu ^ naorThreshold mu R c_w) /
        (1 - trafficIntensity lam mu ^ (naorThreshold mu R c_w + 1)) * (R + δ - R) <
        1 * δ := by
      have hsub : R + δ - R = δ := by ring
      rw [hsub]
      exact mul_lt_mul_of_pos_right hlt1 hδ
    exact ⟨by linarith, by linarith⟩
  · have hanti1 := costNoInspect1_strictAntiOn hlam hlmu hcw hR_gt (lt_trans hR_gt (by linarith))
      (lt_add_of_pos_right R hδ)
    have hCI_hi : C_I < costNoInspect1 lam mu R c_w := lt_trans hCI_hi' hanti1
    have h12 := (theorem12_cyan_inc_reward_no_threshold_cross hp hCI_lo hCI_hi hCI_hi'
      hUI_nn (lt_add_of_pos_right R hδ) hn_eq).2
    have hCI_dec := socialWelfare_cyan_decreasing_CI hp hCI_lo hCI_hi hUI_nn
      (sub_nonneg.mpr hδ_le) (by linarith)
    exact ⟨by linarith, by linarith⟩
  · exact (socialWelfare_eq_of_isNashEquilibrium hp (equilStrategy_spec hp)).2.2.2.1 hB

/-- Non-vacuity witness for `lemma1_condExpectedQueueGe_mono` (`0 < P_I + P_J` and strict
increase). -/
theorem nonvacuity_lemma1_condExpectedQueueGe_mono :
    ∃ lam mu R c_w P_I P_J P_I' P_J' : ℝ,
      IsValidBaseParams lam mu R c_w ∧
      IsValidStrategy P_I P_J ∧ IsValidStrategy P_I' P_J' ∧
      0 < P_I + P_J ∧
      belowTrafficIntensity lam mu P_I P_J ≤ belowTrafficIntensity lam mu P_I' P_J' ∧
      aboveTrafficIntensity lam mu P_J ≤ aboveTrafficIntensity lam mu P_J' ∧
      condExpectedQueueGe lam mu R c_w P_I P_J < condExpectedQueueGe lam mu R c_w P_I' P_J' := by
  refine ⟨1 / 2, 1, 3 / 2, 1, 1 / 2, 0, 1 / 2, 1 / 4, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · exact isValidBaseParams_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact isValidStrategy_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  · exact isValidStrategy_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  · simp only [belowTrafficIntensity_apply]; norm_num
  · simp only [aboveTrafficIntensity_apply]; norm_num
  · have hb : IsValidBaseParams (1 / 2) 1 (3 / 2) 1 :=
      isValidBaseParams_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    have hs1 : IsValidStrategy (1 / 2) 0 :=
      isValidStrategy_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩
    have hs2 : IsValidStrategy (1 / 2) (1 / 4) :=
      isValidStrategy_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩
    rw [condExpectedQueueGe_eq hb hs1 (by norm_num), condExpectedQueueGe_eq hb hs2 (by norm_num)]
    simp only [aboveTrafficIntensity_apply]
    norm_num

private lemma unitBase_valid {R : ℝ} (hR : 1 < R) : IsValidBaseParams (1 / 2) 1 R 1 :=
  isValidBaseParams_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by simpa using hR⟩

private lemma unitParams_valid {R C_I : ℝ} (hR : 1 < R) (hCI : 0 ≤ C_I) :
    IsValidParams (1 / 2) 1 R 1 C_I :=
  isValidParams_iff.mpr ⟨unitBase_valid hR, hCI⟩

private lemma naorThreshold_unit_eq (R : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hlt : (n : ℝ) < R) (hle : R ≤ ((n + 1 : ℕ) : ℝ)) : naorThreshold 1 R 1 = n :=
  (naorThreshold_eq_iff one_pos hn).2 ⟨by simpa using hlt, by simpa using hle⟩

private lemma cyan_five_halves_UI_nonneg :
    0 ≤ utilityInspect (1 / 2) 1 (5 / 2) 1 (1 / 8)
      (1 - noBalkEquilJoinProb (1 / 2) 1 (5 / 2) 1 (1 / 8))
      (noBalkEquilJoinProb (1 / 2) 1 (5 / 2) 1 (1 / 8)) := by
  have hb := unitBase_valid (R := 5 / 2) (by norm_num)
  have hp := unitParams_valid (R := 5 / 2) (C_I := 1 / 8) (by norm_num) (by norm_num)
  have hn := naorThreshold_unit_eq (5 / 2) 2 (by omega) (by norm_num) (by push_cast; norm_num)
  have hCI_lo : costAllInspect12 (1 / 2) 1 (5 / 2) 1 < 1 / 8 := by
    rw [costAllInspect12_def, hn, trafficIntensity_apply]; norm_num
  have hCI_hi : (1 / 8 : ℝ) < costNoInspect1 (1 / 2) 1 (5 / 2) 1 := by
    rw [costNoInspect1_def, hn, trafficIntensity_apply]; norm_num
  obtain ⟨_, _, hPJ_pos, hPJ_lt1⟩ := noBalkEquilJoinProb_bounds hp
  set PJ := noBalkEquilJoinProb (1 / 2) 1 (5 / 2) 1 (1 / 8)
  have hs : IsValidStrategy (1 - PJ) PJ :=
    isValidStrategy_iff.mpr ⟨by linarith [hPJ_lt1 hCI_hi], (hPJ_pos hCI_lo).le, by linarith⟩
  have hUJ := (lemma5_scenario1_iff hb).2 (scenario1_iff.mpr (by norm_num)) (1 - PJ) PJ hs
  have hUD := (utilityDiff_noBalk_eq_zero_iff hp (hPJ_pos hCI_lo).le
    (hPJ_lt1 hCI_hi).le).2 rfl
  rw [utilityDiff_def] at hUD; linarith

/-- Non-vacuity witness for `scenario1_some_inspect_equilibrium`. -/
theorem nonvacuity_scenario1_some_inspect_equilibrium :
    ∃ lam mu R c_w C_I : ℝ,
      IsValidParams lam mu R c_w C_I ∧
      Scenario1 lam mu R c_w ∧
      costAllInspect12 lam mu R c_w < C_I ∧
      C_I < costNoInspect1 lam mu R c_w := by
  have hn := naorThreshold_unit_eq 3 2 (by omega) (by norm_num) (by push_cast; norm_num)
  refine ⟨1 / 2, 1, 3, 1, 1 / 8, unitParams_valid (by norm_num) (by norm_num),
    scenario1_iff.mpr (by norm_num), ?_, ?_⟩
  · rw [costAllInspect12_def, hn, trafficIntensity_apply]; norm_num
  · rw [costNoInspect1_def, hn, trafficIntensity_apply]; norm_num

/-- Non-vacuity witness for `corollary9_scenario2_noBalk`. -/
theorem nonvacuity_corollary9_scenario2_noBalk :
    ∃ lam mu R c_w C_I : ℝ,
      IsValidParams lam mu R c_w C_I ∧
      Scenario2 lam mu R c_w ∧
      costAllInspect12 lam mu R c_w < C_I ∧
      C_I < costNoBalkBound lam mu R c_w := by
  have hn : naorThreshold (4 / 5) (5 / 2) 1 = 1 :=
    (naorThreshold_eq_iff (mu := 4 / 5) (R := 5 / 2) (c_w := 1) (n := 1)
      (by norm_num) (by norm_num)).2 ⟨by norm_num, by push_cast; norm_num⟩
  refine ⟨1 / 2, 4 / 5, 5 / 2, 1, 1 / 4, isValidParams_iff.mpr
    ⟨isValidBaseParams_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩,
    scenario2_iff.mpr ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [costAllInspect12_def, hn, trafficIntensity_apply]; norm_num
  · rw [costNoBalkBound_def, hn, trafficIntensity_apply]; norm_num

/-- Non-vacuity witness for `proposition10_scenario3_no_blind_join` (interior Pink region). -/
theorem nonvacuity_proposition10_scenario3_no_blind_join :
    ∃ lam mu R c_w C_I : ℝ,
      IsValidParams lam mu R c_w C_I ∧
      Scenario3 lam mu R c_w ∧
      costAllInspect3 lam mu R c_w < C_I ∧
      C_I ≤ costNoBlindJoin3 mu R c_w := by
  refine ⟨1 / 2, 1, 5 / 4, 1, 17 / 96, unitParams_valid (by norm_num) (by norm_num),
    scenario3_iff.mpr ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [costAllInspect3_apply]; norm_num
  · rw [costNoBlindJoin3_apply]; norm_num

/-- Non-vacuity witnesses for `socialWelfare_green_region`, `socialWelfare_blue_region`,
`socialWelfare_cyan_decreasing_CI`, and `theorem12_cyan_inc_reward_no_threshold_cross`. -/
theorem nonvacuity_socialWelfare_regions_and_theorem12 :
    (∃ lam mu R c_w C_I : ℝ, IsValidParams lam mu R c_w C_I ∧
      c_w / (mu - lam) < R ∧ costNoInspect1 lam mu R c_w ≤ C_I) ∧
    (∃ lam mu R R' c_w C_I : ℝ, IsValidParams lam mu R c_w C_I ∧ 0 < C_I ∧ R < R' ∧
      ∀ r : ℝ, R ≤ r → r ≤ R' → C_I ≤ costAllInspect lam mu r c_w) ∧
    (∃ lam mu R R' c_w C_I C_I' : ℝ,
      IsValidParams lam mu R c_w C_I ∧
      costAllInspect12 lam mu R c_w < C_I ∧
      C_I < costNoInspect1 lam mu R c_w ∧
      C_I < costNoInspect1 lam mu R' c_w ∧
      0 ≤ utilityInspect lam mu R c_w C_I
        (1 - noBalkEquilJoinProb lam mu R c_w C_I) (noBalkEquilJoinProb lam mu R c_w C_I) ∧
      R < R' ∧ naorThreshold mu R' c_w = naorThreshold mu R c_w ∧
      0 ≤ C_I' ∧ C_I' < C_I) := by
  have hn3 := naorThreshold_unit_eq 3 2 (by omega) (by norm_num) (by push_cast; norm_num)
  have hn52 := naorThreshold_unit_eq (5 / 2) 2 (by omega) (by norm_num) (by push_cast; norm_num)
  have hn114 := naorThreshold_unit_eq (11 / 4) 2 (by omega) (by norm_num) (by push_cast; norm_num)
  refine ⟨⟨1 / 2, 1, 3, 1, 1 / 2, unitParams_valid (by norm_num) (by norm_num), by norm_num, ?_⟩,
    ⟨1 / 2, 1, 5 / 2, 11 / 4, 1, 1 / 30, unitParams_valid (by norm_num) (by norm_num),
      by norm_num, by norm_num, fun r hr1 hr2 ↦ ?_⟩,
    ⟨1 / 2, 1, 5 / 2, 11 / 4, 1, 1 / 8, 1 / 12, unitParams_valid (by norm_num) (by norm_num),
      ?_, ?_, ?_, cyan_five_halves_UI_nonneg, by norm_num, by rw [hn52, hn114],
      by norm_num, by norm_num⟩⟩
  · rw [costNoInspect1_def, hn3, trafficIntensity_apply]; norm_num
  · have hnot3 : ¬ r ≤ 1 * (2 / 1 - 1 / (1 + 1 / 2)) := by linarith
    have hnr := naorThreshold_unit_eq r 2 (by omega) (by push_cast; linarith)
      (by push_cast; linarith)
    rw [costAllInspect_def, ite_eq_right hnot3, costAllInspect12_def, hnr, trafficIntensity_apply]
    norm_num; linarith
  · rw [costAllInspect12_def, hn52, trafficIntensity_apply]; norm_num
  · rw [costNoInspect1_def, hn52, trafficIntensity_apply]; norm_num
  · rw [costNoInspect1_def, hn114, trafficIntensity_apply]; norm_num

/-- Non-vacuity witness for `lemma2_utilityJoin_mono`, `lemma2_utilityInspect_mono`, and all
three parts of `corollary3` (`corollary3_utilityDiff_mono_a`, `corollary3_utilityDiff_mono_b`,
`corollary3_utilityDiff_mono_c`) on a strictly interior strategy with
`R * μ < (n_e + 1) * c_w`. -/
theorem nonvacuity_lemma2_and_corollary3 :
    ∃ lam mu R c_w C_I P_I P_J x : ℝ,
      IsValidParams lam mu R c_w C_I ∧
      0 < C_I ∧
      IsValidStrategy P_I P_J ∧
      0 < P_I ∧
      0 < P_J ∧
      0 < balkProb P_I P_J ∧
      0 < x ∧
      IsValidStrategy P_I (P_J + x) ∧
      IsValidStrategy (P_I + x) P_J ∧
      IsValidStrategy (P_I - x) (P_J + x) ∧
      R * mu < ((naorThreshold mu R c_w + 1 : ℕ) : ℝ) * c_w := by
  have hs : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → IsValidStrategy a b :=
    fun a b ha hb hab ↦ isValidStrategy_iff.mpr ⟨ha, hb, hab⟩
  refine ⟨1 / 2, 1, 3 / 2, 1, 1 / 8, 1 / 4, 1 / 4, 1 / 8,
    unitParams_valid (by norm_num) (by norm_num), by norm_num, hs _ _ (by norm_num) (by norm_num)
      (by norm_num), by norm_num, by norm_num, by rw [balkProb_apply]; norm_num, by norm_num,
    hs _ _ (by norm_num) (by norm_num) (by norm_num),
    hs _ _ (by norm_num) (by norm_num) (by norm_num),
    hs _ _ (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [naorThreshold_unit_eq (3 / 2) 1 le_rfl (by norm_num) (by push_cast; norm_num)]
  push_cast; norm_num

/-- Non-vacuity witnesses for `proposition7_no_inspect_equilibrium` (Scenario 1 Green and
Scenario 2/3 Yellow) and `proposition8_all_inspect_equilibrium` (Scenario 3 Blue and
Scenario 1/2 Blue). -/
theorem nonvacuity_proposition7_and_proposition8 :
    (∃ lam mu R c_w C_I : ℝ,
      IsValidParams lam mu R c_w C_I ∧
      Scenario1 lam mu R c_w ∧
      costNoInspect lam mu R c_w < C_I) ∧
    (∃ lam mu R c_w C_I : ℝ,
      IsValidParams lam mu R c_w C_I ∧
      R ≤ c_w / (mu - lam) ∧
      0 < blindJoinEquilNoInspect lam mu R c_w ∧
      blindJoinEquilNoInspect lam mu R c_w < 1 ∧
      costNoInspect lam mu R c_w < C_I) ∧
    (∃ lam mu R c_w C_I : ℝ,
      IsValidParams lam mu R c_w C_I ∧
      Scenario3 lam mu R c_w ∧
      0 < C_I ∧
      C_I < costAllInspect lam mu R c_w) ∧
    (∃ lam mu R c_w C_I : ℝ,
      IsValidParams lam mu R c_w C_I ∧
      c_w * (2 / mu - 1 / (mu + lam)) < R ∧
      0 < C_I ∧
      C_I < costAllInspect lam mu R c_w) := by
  refine ⟨⟨1 / 2, 1, 3, 1, 1 / 2, unitParams_valid (by norm_num) (by norm_num),
      scenario1_iff.mpr (by norm_num), ?_⟩,
    ⟨1 / 2, 1, 3 / 2, 1, 1, unitParams_valid (by norm_num) (by norm_num), by norm_num, ?_, ?_, ?_⟩,
    ⟨1 / 2, 1, 5 / 4, 1, 1 / 12, unitParams_valid (by norm_num) (by norm_num),
      scenario3_iff.mpr ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩,
    ⟨1 / 2, 1, 5 / 2, 1, 1 / 30, unitParams_valid (by norm_num) (by norm_num),
      by norm_num, by norm_num, ?_⟩⟩
  · have hn := naorThreshold_unit_eq 3 2 (by omega) (by norm_num) (by push_cast; norm_num)
    rw [costNoInspect_def, ite_eq_right (by norm_num), costNoInspect1_def, hn,
      trafficIntensity_apply]; norm_num
  · rw [blindJoinEquilNoInspect_apply]; norm_num
  · rw [blindJoinEquilNoInspect_apply]; norm_num
  · have hn := naorThreshold_unit_eq (3 / 2) 1 le_rfl (by norm_num) (by push_cast; norm_num)
    rw [costNoInspect_def, ite_eq_left (by norm_num), costNoInspect23_def, hn]; norm_num
  · rw [costAllInspect_def, ite_eq_left (by norm_num), costAllInspect3_apply]; norm_num
  · have hn := naorThreshold_unit_eq (5 / 2) 2 (by omega) (by norm_num) (by push_cast; norm_num)
    rw [costAllInspect_def, ite_eq_right (by norm_num), costAllInspect12_def, hn,
      trafficIntensity_apply]; norm_num

/-- Non-vacuity witnesses for `lemma11_gen_quad` and `lemma13_equil_prob_cross_threshold`
(`x = 3, λ = 1/2, μ = 1, c_w = 1, C_I = 16/3379`, where `equilStrategy = (15/16, 1/16)`). -/
theorem nonvacuity_lemma11_and_lemma13 :
    (∃ a b c δ_a δ_b : ℝ,
      0 < a ∧ 0 < b ∧ c < 0 ∧ 0 ≤ δ_a ∧ 0 ≤ δ_b ∧ 0 < δ_a + δ_b) ∧
    (∃ (lam mu c_w C_I : ℝ) (x : ℕ),
      2 ≤ x ∧
      IsValidParams lam mu ((x : ℝ) * c_w / mu) c_w C_I ∧
      let q := equilStrategy lam mu ((x : ℝ) * c_w / mu) c_w C_I
      balkProb q.1 q.2 = 0 ∧ q.1 < 1 ∧ q.2 < 1) := by
  refine ⟨⟨1, 1, -1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩, ⟨1 / 2, 1, 1, 16 / 3379, 3, by omega, by norm_num, ?_⟩⟩
  rw [show ((3 : ℕ) : ℝ) * 1 / 1 = 3 by norm_num]
  have hb := unitBase_valid (R := 3) (by norm_num)
  have hp := unitParams_valid (R := 3) (C_I := 16 / 3379) (by norm_num) (by norm_num)
  have hn := naorThreshold_unit_eq 3 2 (by omega) (by norm_num) (by push_cast; norm_num)
  have hs : IsValidStrategy (15 / 16) (1 / 16) :=
    isValidStrategy_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hUD0 : utilityDiff (1 / 2) 1 3 1 (16 / 3379) (1 - 1 / 16) (1 / 16) = 0 := by
    rw [utilityDiff_noBalk_eq_quad hb (by norm_num) (by norm_num), hn,
      noBalkQuadCoeffA_def, noBalkQuadCoeffB_def, hn, trafficIntensity_apply]; norm_num
  have hUI_eq_UJ : utilityInspect (1 / 2) 1 3 1 (16 / 3379) (15 / 16) (1 / 16) =
      utilityJoin (1 / 2) 1 3 1 (15 / 16) (1 / 16) := by
    rw [utilityDiff_def] at hUD0
    rw [show (15 / 16 : ℝ) = 1 - 1 / 16 by norm_num]
    linarith
  have hUJ_pos : 0 < utilityJoin (1 / 2) 1 3 1 (15 / 16) (1 / 16) :=
    (lemma5_scenario1_iff hb).2 (scenario1_iff.mpr (by norm_num)) (15 / 16) (1 / 16) hs
  have heq : IsNashEquilibrium (1 / 2) 1 3 1 (16 / 3379) (15 / 16) (1 / 16) :=
    (isNashEquilibrium_def (1 / 2) 1 3 1 (16 / 3379) (15 / 16) (1 / 16)).mpr
      ⟨hs, fun _ ↦ ⟨hUI_eq_UJ.ge, by linarith⟩, fun _ ↦ ⟨hUI_eq_UJ.le, hUJ_pos.le⟩,
        fun hB ↦ by rw [balkProb_apply] at hB; norm_num at hB⟩
  rw [equilStrategy_eq_of_isNashEquilibrium hp heq]
  dsimp only; rw [balkProb_apply]; norm_num

/-- Mixed-strategy probability vector `(P_I, P_J, 1 - P_I - P_J) : Fin 3 → ℝ` indexing
`0 = Inspect`, `1 = Join`, and `2 = Balk`. -/
def strategyVec (P_I P_J : ℝ) : Fin 3 → ℝ :=
  ![P_I, P_J, balkProb P_I P_J]

theorem strategyVec_def (P_I P_J : ℝ) :
    strategyVec P_I P_J = ![P_I, P_J, balkProb P_I P_J] := by
  dsimp only [strategyVec]

@[simp]
theorem strategyVec_zero (P_I P_J : ℝ) : strategyVec P_I P_J 0 = P_I := by
  dsimp only [strategyVec]; rfl

@[simp]
theorem strategyVec_one (P_I P_J : ℝ) : strategyVec P_I P_J 1 = P_J := by
  dsimp only [strategyVec]; rfl

theorem strategyVec_two (P_I P_J : ℝ) : strategyVec P_I P_J 2 = balkProb P_I P_J := by
  dsimp only [strategyVec]; rfl

@[simp]
theorem strategyVec_two_apply (P_I P_J : ℝ) : strategyVec P_I P_J 2 = 1 - P_I - P_J := by
  dsimp only [strategyVec]; simp

private lemma forall_fin_three_iff {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ match i with
    | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2⟩

/-- A strategy pair `(P_I, P_J)` satisfies `IsValidStrategy` if and only if its 3-action
probability vector lies in `GameTheory.scaledSimplex (Fin 3) 1`. -/
theorem strategyVec_mem_scaledSimplex_iff {P_I P_J : ℝ} :
    strategyVec P_I P_J ∈ GameTheory.scaledSimplex (Fin 3) 1 ↔ IsValidStrategy P_I P_J := by
  rw [GameTheory.mem_scaledSimplex_iff, forall_fin_three_iff, Fin.sum_univ_three,
    isValidStrategy_iff]
  simp only [strategyVec_zero, strategyVec_one, strategyVec_two_apply]
  exact ⟨fun ⟨⟨h0, h1, h2⟩, _⟩ ↦ ⟨h0, h1, by linarith⟩,
    fun ⟨h0, h1, hsum⟩ ↦ ⟨⟨h0, h1, by linarith⟩, by ring⟩⟩

/-- Canonical embedding of a valid mixed strategy `(P_I, P_J)` into `Convexity.StdSimplex ℝ (Fin 3)`
(`0 = Inspect`, `1 = Join`, `2 = Balk`). -/
def strategyToSimplex {P_I P_J : ℝ} (hs : IsValidStrategy P_I P_J) :
    Convexity.StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm (strategyVec P_I P_J)
  nonneg := fun i ↦ by
    change 0 ≤ strategyVec P_I P_J i
    exact (GameTheory.mem_scaledSimplex_iff.mp (strategyVec_mem_scaledSimplex_iff.mpr hs)).1 i
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change ∑ i : Fin 3, strategyVec P_I P_J i = 1
    exact (GameTheory.mem_scaledSimplex_iff.mp (strategyVec_mem_scaledSimplex_iff.mpr hs)).2

@[simp]
theorem weights_strategyToSimplex {P_I P_J : ℝ} (hs : IsValidStrategy P_I P_J) :
    ⇑(strategyToSimplex hs).weights = strategyVec P_I P_J := by
  dsimp only [strategyToSimplex]; rfl

private lemma isValidStrategy_of_mem_scaledSimplex {σ : Fin 3 → ℝ}
    (hσ : σ ∈ GameTheory.scaledSimplex (Fin 3) 1) : IsValidStrategy (σ 0) (σ 1) := by
  rw [GameTheory.mem_scaledSimplex_iff, forall_fin_three_iff, Fin.sum_univ_three] at hσ
  exact isValidStrategy_iff.mpr ⟨hσ.1.1, hσ.1.2.1, by linarith [hσ.1.2.2, hσ.2]⟩

/-- Canonical single-population game formulation (`GameTheory.PopulationGame`) of the strategic
M/M/1 inspection-cost queue with unit customer arrival mass and 3 pure actions (`0 = Inspect`,
`1 = Join`, `2 = Balk`). -/
def queuePopGame {lam mu R c_w C_I : ℝ} (hp : IsValidBaseParams lam mu R c_w) :
    GameTheory.PopulationGame Unit (fun _ ↦ Fin 3) where
  mass := fun _ ↦ 1
  mass_nonneg := fun _ ↦ zero_le_one
  payoff := fun _ χ ↦
    ![utilityInspect lam mu R c_w C_I (χ () 0) (χ () 1),
      utilityJoin lam mu R c_w (χ () 0) (χ () 1), 0]
  continuousOn_payoff := by
    intro _
    set S : Set (∀ _ : Unit, Fin 3 → ℝ) :=
      Set.univ.pi fun _ : Unit ↦ GameTheory.scaledSimplex (Fin 3) 1
    have hproj : Continuous (fun χ : ∀ _ : Unit, Fin 3 → ℝ ↦ (χ () 0, χ () 1)) :=
      ((continuous_apply 0).comp (continuous_apply ())).prodMk
        ((continuous_apply 1).comp (continuous_apply ()))
    have hmaps : Set.MapsTo (fun χ : ∀ _ : Unit, Fin 3 → ℝ ↦ (χ () 0, χ () 1))
        S {q : ℝ × ℝ | IsValidStrategy q.1 q.2} :=
      fun χ hχ ↦ isValidStrategy_of_mem_scaledSimplex (hχ () (Set.mem_univ ()))
    have hUI : ContinuousOn (fun χ ↦ utilityInspect lam mu R c_w C_I (χ () 0) (χ () 1)) S :=
      (continuousOn_utilityInspect_valid (C_I := C_I) hp).comp hproj.continuousOn hmaps
    have hUJ : ContinuousOn (fun χ ↦ utilityJoin lam mu R c_w (χ () 0) (χ () 1)) S :=
      (continuousOn_utilityJoin_valid hp).comp hproj.continuousOn hmaps
    exact continuousOn_pi.mpr fun a ↦ match a with
      | ⟨0, _⟩ => hUI | ⟨1, _⟩ => hUJ | ⟨2, _⟩ => continuousOn_const

@[simp]
theorem queuePopGame_mass {lam mu R c_w C_I : ℝ} (hp : IsValidBaseParams lam mu R c_w)
    (ρ : Unit) : (queuePopGame (C_I := C_I) hp).mass ρ = 1 := by
  dsimp only [queuePopGame]

@[simp]
theorem queuePopGame_payoff {lam mu R c_w C_I : ℝ} (hp : IsValidBaseParams lam mu R c_w)
    (ρ : Unit) (χ : ∀ _ : Unit, Fin 3 → ℝ) :
    (queuePopGame (C_I := C_I) hp).payoff ρ χ =
      ![utilityInspect lam mu R c_w C_I (χ () 0) (χ () 1),
        utilityJoin lam mu R c_w (χ () 0) (χ () 1), 0] := by
  dsimp only [queuePopGame]

@[simp]
theorem queuePopGame_stateSet {lam mu R c_w C_I : ℝ} (hp : IsValidBaseParams lam mu R c_w)
    (ρ : Unit) :
    (queuePopGame (C_I := C_I) hp).stateSet ρ = GameTheory.scaledSimplex (Fin 3) 1 := by
  rw [GameTheory.PopulationGame.stateSet_def, queuePopGame_mass]

/-- Canonical equivalence between symmetric queue Nash equilibrium `IsNashEquilibrium` and
population-game Nash equilibrium `(queuePopGame hp).IsNashEquilibrium`. -/
theorem isNashEquilibrium_iff_popGame {lam mu R c_w C_I P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) :
    IsNashEquilibrium lam mu R c_w C_I P_I P_J ↔
      (queuePopGame (C_I := C_I) hp).IsNashEquilibrium (fun _ ↦ strategyVec P_I P_J) := by
  rw [isNashEquilibrium_iff_forall_strategy, GameTheory.PopulationGame.isNashEquilibrium_iff,
    GameTheory.PopulationGame.mem_socialStateSet_iff]
  simp only [Unique.forall_iff, GameTheory.PopulationGame.mem_bestResp_iff,
    queuePopGame_stateSet, strategyVec_mem_scaledSimplex_iff, queuePopGame_payoff,
    strategyVec_zero, strategyVec_one]
  set UI := utilityInspect lam mu R c_w C_I P_I P_J
  set UJ := utilityJoin lam mu R c_w P_I P_J
  have hsum : ∀ σ : Fin 3 → ℝ, ∑ a : Fin 3, σ a * ![UI, UJ, 0] a = σ 0 * UI + σ 1 * UJ :=
    fun σ ↦ by rw [Fin.sum_univ_three]; simp
  constructor
  · rintro ⟨hs, hmax⟩
    refine ⟨hs, hs, fun σ' hσ' ↦ ?_⟩
    have hdiff : ∑ a : Fin 3, (strategyVec P_I P_J a - σ' a) * ![UI, UJ, 0] a =
        (P_I * UI + P_J * UJ) - (σ' 0 * UI + σ' 1 * UJ) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, hsum]; simp
    rw [hdiff, sub_nonneg]
    exact hmax (σ' 0) (σ' 1) (isValidStrategy_of_mem_scaledSimplex hσ')
  · rintro ⟨hs, _, hbr⟩
    refine ⟨hs, fun p_I p_J hp_s ↦ ?_⟩
    have hineq := hbr (strategyVec p_I p_J) (strategyVec_mem_scaledSimplex_iff.mpr hp_s)
    have hdiff : ∑ a : Fin 3, (strategyVec P_I P_J a - strategyVec p_I p_J a) * ![UI, UJ, 0] a =
        (P_I * UI + P_J * UJ) - (p_I * UI + p_J * UJ) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, hsum]; simp
    rw [hdiff, sub_nonneg] at hineq
    exact hineq

/-- Two-player symmetric mixed-strategy payoff function on `(Fin 3 → ℝ)` against the opponent's
strategy `χ (1 - i)`. -/
def queueSymmPayoff (lam mu R c_w C_I : ℝ) (i : Fin 2) (χ : Fin 2 → Fin 3 → ℝ) : ℝ :=
  χ i 0 * utilityInspect lam mu R c_w C_I (χ (1 - i) 0) (χ (1 - i) 1) +
    χ i 1 * utilityJoin lam mu R c_w (χ (1 - i) 0) (χ (1 - i) 1)

theorem queueSymmPayoff_def (lam mu R c_w C_I : ℝ) (i : Fin 2) (χ : Fin 2 → Fin 3 → ℝ) :
    queueSymmPayoff lam mu R c_w C_I i χ =
      χ i 0 * utilityInspect lam mu R c_w C_I (χ (1 - i) 0) (χ (1 - i) 1) +
        χ i 1 * utilityJoin lam mu R c_w (χ (1 - i) 0) (χ (1 - i) 1) := by
  dsimp only [queueSymmPayoff]

@[simp]
theorem queueSymmPayoff_apply (lam mu R c_w C_I : ℝ) (i : Fin 2) (χ : Fin 2 → Fin 3 → ℝ) :
    queueSymmPayoff lam mu R c_w C_I i χ =
      χ i 0 * utilityInspect lam mu R c_w C_I (χ (1 - i) 0) (χ (1 - i) 1) +
        χ i 1 * utilityJoin lam mu R c_w (χ (1 - i) 0) (χ (1 - i) 1) := by
  dsimp only [queueSymmPayoff]

/-- Canonical equivalence between `IsNashEquilibrium` and constrained Nash equilibrium
`GameTheory.IsNashEquilibriumOn` over the image of `Convexity.StdSimplex ℝ (Fin 3)` in a
2-player symmetric mixed-strategy game. -/
theorem isNashEquilibrium_iff_isNashEquilibriumOn_stdSimplex
    {lam mu R c_w C_I P_I P_J : ℝ} :
    IsNashEquilibrium lam mu R c_w C_I P_I P_J ↔
      GameTheory.IsNashEquilibriumOn
        (fun _ : Fin 2 ↦
          Set.range (fun t : Convexity.StdSimplex ℝ (Fin 3) ↦ (t.weights : Fin 3 → ℝ)))
        (queueSymmPayoff lam mu R c_w C_I)
        (fun _ ↦ strategyVec P_I P_J) := by
  rw [isNashEquilibrium_iff_forall_strategy, GameTheory.isNashEquilibriumOn_iff]
  set S : Set (Fin 3 → ℝ) :=
    Set.range (fun t : Convexity.StdSimplex ℝ (Fin 3) ↦ (t.weights : Fin 3 → ℝ))
  have hS_iff : ∀ s : Fin 3 → ℝ, s ∈ S ↔ s ∈ GameTheory.scaledSimplex (Fin 3) 1 := fun s ↦ by
    rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff, GameTheory.mem_scaledSimplex_iff]
  have hself_mem : strategyVec P_I P_J ∈ S ↔ IsValidStrategy P_I P_J := by
    rw [hS_iff, strategyVec_mem_scaledSimplex_iff]
  have hupd_payoff : ∀ (i : Fin 2) (y : Fin 3 → ℝ),
      queueSymmPayoff lam mu R c_w C_I i
        (Function.update (fun _ : Fin 2 ↦ strategyVec P_I P_J) i y) =
      y 0 * utilityInspect lam mu R c_w C_I P_I P_J +
        y 1 * utilityJoin lam mu R c_w P_I P_J := by
    intro i y
    rw [queueSymmPayoff_apply, Function.update_self]
    have hne : (1 - i : Fin 2) ≠ i := by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> decide
    rw [Function.update_of_ne hne, strategyVec_zero, strategyVec_one]
  have hdiag_payoff : ∀ i : Fin 2,
      queueSymmPayoff lam mu R c_w C_I i (fun _ : Fin 2 ↦ strategyVec P_I P_J) =
      P_I * utilityInspect lam mu R c_w C_I P_I P_J +
        P_J * utilityJoin lam mu R c_w P_I P_J :=
    fun _ ↦ by simp only [queueSymmPayoff_apply, strategyVec_zero, strategyVec_one]
  simp only [hself_mem, forall_const, hupd_payoff, hdiag_payoff]
  refine and_congr_right fun _ ↦
    ⟨fun h y hy ↦ h (y 0) (y 1) (isValidStrategy_of_mem_scaledSimplex ((hS_iff y).1 hy)),
     fun h p_I p_J hp_s ↦ ?_⟩
  have hmem : strategyVec p_I p_J ∈ S := (hS_iff _).2 (strategyVec_mem_scaledSimplex_iff.mpr hp_s)
  simpa only [strategyVec_zero, strategyVec_one] using h (strategyVec p_I p_J) hmem

/-- Non-vacuity witness for interior three-strategy ("Brown") equilibria
(`brown_equilibrium_payoffs_zero`): `λ = 1/2, μ = 1, R = 79/63, c_w = 1, C_I = 16/81`
(`n_e = 1`) achieves the interior equilibrium `(1/4, 1/4)` with `P_B^* = 1/2 > 0`. -/
theorem nonvacuity_brown_equilibrium :
    ∃ lam mu R c_w C_I : ℝ,
      IsValidParams lam mu R c_w C_I ∧
      let q := equilStrategy lam mu R c_w C_I
      0 < q.1 ∧ 0 < q.2 ∧ 0 < balkProb q.1 q.2 := by
  have hb : IsValidBaseParams (1 / 2) 1 (79 / 63) 1 := unitBase_valid (by norm_num)
  have hp : IsValidParams (1 / 2) 1 (79 / 63) 1 (16 / 81) :=
    unitParams_valid (by norm_num) (by norm_num)
  have hn := naorThreshold_unit_eq (79 / 63) 1 le_rfl (by norm_num) (by push_cast; norm_num)
  have hs : IsValidStrategy (1 / 4) (1 / 4) :=
    isValidStrategy_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hUI : utilityInspect (1 / 2) 1 (79 / 63) 1 (16 / 81) (1 / 4) (1 / 4) = 0 := by
    rw [utilityInspect_of_threshold_one hb hs hn, trafficIntensity_apply]; norm_num
  have hUJ : utilityJoin (1 / 2) 1 (79 / 63) 1 (1 / 4) (1 / 4) = 0 := by
    rw [utilityJoin_of_threshold_one hb hs hn, trafficIntensity_apply]; norm_num
  have hB : 0 < balkProb (1 / 4) (1 / 4) := by rw [balkProb_apply]; norm_num
  have heq := (brown_equilibrium_payoffs_zero (by norm_num) (by norm_num) hB).2 ⟨hs, hUI, hUJ⟩
  refine ⟨1 / 2, 1, 79 / 63, 1, 16 / 81, hp, ?_⟩
  rw [equilStrategy_eq_of_isNashEquilibrium hp heq]
  exact ⟨by norm_num, by norm_num, hB⟩

/-- Non-vacuity witness for the positive-balking branch of
`theorem12_inc_reward_no_threshold_cross`: `λ = 1/2, μ = 1, R = 3/2, R' = 7/4, c_w = 1, C_I = 1`
(`n_e = 1` for both, Yellow equilibrium `(0, 2/3)` with `P_B^* = 1/3 > 0`). -/
theorem nonvacuity_theorem12_balking :
    ∃ lam mu R R' c_w C_I : ℝ,
      IsValidParams lam mu R c_w C_I ∧
      R < R' ∧
      naorThreshold mu R' c_w = naorThreshold mu R c_w ∧
      0 < balkProb (equilStrategy lam mu R c_w C_I).1 (equilStrategy lam mu R c_w C_I).2 := by
  have hp : IsValidParams (1 / 2) 1 (3 / 2) 1 1 := unitParams_valid (by norm_num) (by norm_num)
  have hn := naorThreshold_unit_eq (3 / 2) 1 le_rfl (by norm_num) (by push_cast; norm_num)
  have hn' := naorThreshold_unit_eq (7 / 4) 1 le_rfl (by norm_num) (by push_cast; norm_num)
  have hno : costNoInspect (1 / 2) 1 (3 / 2) 1 ≤ 1 := by
    rw [costNoInspect_def, ite_eq_left (by norm_num), costNoInspect23_def, hn]; norm_num
  have heq := (proposition7_no_inspect_equilibrium hp).2.1 hno |>.2 (by norm_num)
  refine ⟨1 / 2, 1, 3 / 2, 7 / 4, 1, 1, hp, by norm_num, by rw [hn, hn'], ?_⟩
  rw [equilStrategy_eq_of_isNashEquilibrium hp heq]
  dsimp only; rw [balkProb_apply, blindJoinEquilNoInspect_apply]; norm_num

/-- Non-vacuity witnesses for all four regime branches of `socialWelfare_sensitivity_summary`
(Green, Blue segment, Cyan fixed-threshold step, and positive-balking regime) with explicit
single-step `δ > 0`. -/
theorem nonvacuity_socialWelfare_sensitivity_summary :
    (∃ lam mu R c_w C_I δ : ℝ,
      IsValidParams lam mu R c_w C_I ∧ 0 < δ ∧
      c_w / (mu - lam) < R ∧ costNoInspect1 lam mu R c_w ≤ C_I) ∧
    (∃ lam mu R c_w C_I δ : ℝ,
      IsValidParams lam mu R c_w C_I ∧ 0 < δ ∧
      0 < C_I ∧ δ ≤ C_I ∧
      ∀ r : ℝ, R ≤ r → r ≤ R + δ → C_I ≤ costAllInspect lam mu r c_w) ∧
    (∃ lam mu R c_w C_I δ : ℝ,
      IsValidParams lam mu R c_w C_I ∧ 0 < δ ∧
      costAllInspect12 lam mu R c_w < C_I ∧
      C_I < costNoInspect1 lam mu (R + δ) c_w ∧
      0 ≤ utilityInspect lam mu R c_w C_I
        (1 - noBalkEquilJoinProb lam mu R c_w C_I) (noBalkEquilJoinProb lam mu R c_w C_I) ∧
      naorThreshold mu (R + δ) c_w = naorThreshold mu R c_w ∧
      δ ≤ C_I) ∧
    (∃ lam mu R c_w C_I δ : ℝ,
      IsValidParams lam mu R c_w C_I ∧ 0 < δ ∧
      0 < balkProb (equilStrategy lam mu R c_w C_I).1 (equilStrategy lam mu R c_w C_I).2) := by
  have hn2 := naorThreshold_unit_eq (5 / 2) 2 (by omega) (by norm_num) (by push_cast; norm_num)
  have hn2' := naorThreshold_unit_eq (5 / 2 + 1 / 16) 2 (by omega)
    (by norm_num) (by push_cast; norm_num)
  refine ⟨⟨1 / 2, 1, 3, 1, 1 / 2, 1 / 4, unitParams_valid (by norm_num) (by norm_num),
      by norm_num, by norm_num, ?_⟩,
    ⟨1 / 2, 1, 5 / 2, 1, 1 / 30, 1 / 64, unitParams_valid (by norm_num) (by norm_num),
      by norm_num, by norm_num, by norm_num, fun r hr1 hr2 ↦ ?_⟩,
    ⟨1 / 2, 1, 5 / 2, 1, 1 / 8, 1 / 16, unitParams_valid (by norm_num) (by norm_num),
      by norm_num, ?_, ?_, cyan_five_halves_UI_nonneg, by rw [hn2, hn2'], by norm_num⟩, ?_⟩
  · have hn := naorThreshold_unit_eq 3 2 (by omega) (by norm_num) (by push_cast; norm_num)
    rw [costNoInspect1_def, hn, trafficIntensity_apply]; norm_num
  · have hnot3 : ¬ r ≤ 1 * (2 / 1 - 1 / (1 + 1 / 2)) := by linarith
    have hnr := naorThreshold_unit_eq r 2 (by omega) (by push_cast; linarith)
      (by push_cast; linarith)
    rw [costAllInspect_def, ite_eq_right hnot3, costAllInspect12_def, hnr, trafficIntensity_apply]
    norm_num; linarith
  · rw [costAllInspect12_def, hn2, trafficIntensity_apply]; norm_num
  · rw [costNoInspect1_def, hn2', trafficIntensity_apply]; norm_num
  · obtain ⟨lam, mu, R, c_w, C_I, hp, _, _, hB⟩ := nonvacuity_brown_equilibrium
    exact ⟨lam, mu, R, c_w, C_I, 1, hp, one_pos, hB⟩

end

end Papers.arxiv_2503_13232
