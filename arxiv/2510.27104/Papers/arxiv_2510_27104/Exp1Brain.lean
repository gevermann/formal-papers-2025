module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Mastrianni, Rucha Deshpande, Frank
   W. Samuelson, Yee Lam Elim Thompson, "A Quantitative Framework to Predict Wait-Time Impacts
   Due to AI-Triage Devices in a Multi-AI, Multi-Disease Workflow", arXiv:2510.27104 (v1),
   https://arxiv.org/abs/2510.27104. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27104.BrainParams

/-!
# Experiment 1: 1-AI (AI-LVO) and 2-Disease (LVO, SDH) Brain Workflow (§4.1.1, §5.1)

Formalization under standard Lean axioms of Experiment 1 (1-AI LVO + untriaged SDH across CTA and
NCCT brain scans, §4.1.1 & §5.1) of Michelle Mastrianni, Rucha Deshpande, Frank W. Samuelson, and
Yee Lam Elim Thompson, *A Quantitative Framework to Predict Wait-Time Impacts Due to AI-Triage
Devices in a Multi-AI, Multi-Disease Workflow* (`arXiv:2510.27104v1`).

## Main declarations

- `exp1Workflow`, `exp1RocWorkflow`, `exp1DefaultWorkflow`: Experiment 1 workflow constructors
  and default OpenFDA instantiation.
- `exp1_probs_and_routing`, `exp1Default_probs`, `exp1_prio_eq_hier`: exact priority-class
  probabilities, disease conditional routing, and priority-hierarchical equivalence (§4.1.1, §5.1).
- `exp1_roc_tradeoff`, `exp1_roc_traffic_mono_and_diverge`, `exp1_high_fpr_endpoint`,
  `exp1_one_fifth_vs_high_fpr`: interior ROC trade-off ($-\Delta W_{\mathrm{LVO}} >
  \Delta W_{\mathrm{SDH}} > 0$), traffic-intensity monotonicity and divergence to $\pm\infty$ as
  $\rho \to 1^-$ across all disciplines, high-FPR (`u = 1`) `< 50`-min SDH delay, and `FPR = 0.2`
  vs. `u = 1` operating-point comparison (§5.1 lines 323–335).
- `exp1_roc_ratio_eq_five_fourths`, `exp1_roc_ratio_dominance_and_high_traffic_limit`: constant
  $5 / 4 = 1.25$ ratio at $\rho = 0.8$, strict preemptive magnitude dominance across all
  $\rho \in (0, 1)$, and $\rho \to 1^-$ ratio convergence to `1` (§5.1 line 336).

## Source correspondence

Anchored to `main.tex` (`arXiv:2510.27104v1`):
- §4.1.1 (`\label{ExpScenarios:subsubsec:exp1}`, lines 239–242): 1-AI, 2-disease workflow.
- §5.1 (lines 321–337, Fig. 6): protocol equivalence, LVO savings exceeding SDH delay, divergence
  as $\rho \to 1^-$, `FPR = 0.2` vs. high-FPR SDH delay and discipline gap, and $1 / \rho$ ratio.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2510_27104

/-! ### 1. Experiment 1 workflows, probabilities, and protocol equivalence -/

/-- Experiment 1 workflow (`0` = LVO in CTA with `(seLvo, spLvo)`, `1` = untriaged SDH in NCCT
with inactive `(0, 1)`, §4.1.1). -/
noncomputable def exp1Workflow (seLvo spLvo : ℝ) (hse : seLvo ∈ Set.Icc 0 1)
    (hsp : spLvo ∈ Set.Icc 0 1) : TriageWorkflow BrainGroup 2 where
  groupOf := ![.cta, .ncct]
  groupProb := brainGroupProb
  isProbDist_groupProb := isProbDist_brainGroupProb
  prevalence := ![lvoPrev, sdhPrev]
  prevalence_nonneg j := by
    rw [lvoPrev_def, sdhPrev_def]
    fin_cases j <;> norm_num
  sum_prevalence_le_one _ S _ := by
    rw [lvoPrev_def, sdhPrev_def]
    have hsub : ∑ j ∈ S, (![125 / 1000, 21 / 100] : Fin 2 → ℝ) j ≤
        ∑ j : Fin 2, (![125 / 1000, 21 / 100] : Fin 2 → ℝ) j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun j _ _ ↦ by fin_cases j <;> norm_num
    refine hsub.trans ?_
    norm_num [Fin.sum_univ_two]
  sens := ![seLvo, 0]
  sens_mem_Icc i := by fin_cases i <;> [exact hse; norm_num]
  spec := ![spLvo, 1]
  spec_mem_Icc i := by fin_cases i <;> [exact hsp; norm_num]

/-- Experiment 1 workflow parameterized along the calibrated OpenFDA AI-LVO binormal ROC curve
at false-positive rate `u ∈ [0, 1]`. -/
noncomputable def exp1RocWorkflow (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
    TriageWorkflow BrainGroup 2 :=
  exp1Workflow (lvoRocCurve u) (1 - u)
    (lvoRocCurve_def u ▸ binormalRocCurve_mem_Icc lvoBinormalSep u)
    ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- Default Experiment 1 workflow at OpenFDA average AI-LVO performance `(0.9236, 0.9143)`. -/
noncomputable def exp1DefaultWorkflow : TriageWorkflow BrainGroup 2 :=
  exp1Workflow fdaLvoSens fdaLvoSpec fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc

private lemma exp1_pos_params (seLvo spLvo : ℝ) (hse : seLvo ∈ Set.Icc 0 1)
    (hsp : spLvo ∈ Set.Icc 0 1) (j : Fin 2) :
    0 < (exp1Workflow seLvo spLvo hse hsp).groupProb
        ((exp1Workflow seLvo spLvo hse hsp).groupOf j) ∧
      0 < (exp1Workflow seLvo spLvo hse hsp).prevalence j := by
  fin_cases j
  · refine ⟨?_, ?_⟩
    · change 0 < brainGroupProb .cta; rw [brainGroupProb_cta]; norm_num
    · change 0 < lvoPrev; rw [lvoPrev_def]; norm_num
  · refine ⟨?_, ?_⟩
    · change 0 < brainGroupProb .ncct; rw [brainGroupProb_ncct]; norm_num
    · change 0 < sdhPrev; rw [sdhPrev_def]; norm_num

/-- Exact priority-class probabilities and conditional disease routing in Experiment 1 (§4.1.1). -/
theorem exp1_probs_and_routing (seLvo spLvo : ℝ)
    (hse : seLvo ∈ Set.Icc 0 1) (hsp : spLvo ∈ Set.Icc 0 1) :
    let W := exp1Workflow seLvo spLvo hse hsp
    W.triagePosProb 0 = (3 / 10) * ((1 / 8) * seLvo + (7 / 8) * (1 - spLvo)) ∧
      W.triagePosProb 1 = 0 ∧
      W.IsInactiveAI 1 ∧
      (W.caseMeasure[|W.diseasedEvent 0]).real (W.triagePosEvent 0) = seLvo ∧
      (W.caseMeasure[|W.diseasedEvent 0]).real (W.triagePosEvent 1) = 0 ∧
      (W.caseMeasure[|W.diseasedEvent 0]).real W.triageNegEvent = 1 - seLvo ∧
      (W.caseMeasure[|W.diseasedEvent 1]).real (W.triagePosEvent 0) = 0 ∧
      (W.caseMeasure[|W.diseasedEvent 1]).real (W.triagePosEvent 1) = 0 ∧
      (W.caseMeasure[|W.diseasedEvent 1]).real W.triageNegEvent = 1 := by
  dsimp only
  set W := exp1Workflow seLvo spLvo hse hsp
  have hinact1 : W.IsInactiveAI 1 := by simp [W, exp1Workflow]
  have hp1 : W.triagePosProb 1 = 0 := W.triagePosProb_eq_zero_of_isInactiveAI hinact1
  have hgd_cta : W.groupDiseases .cta = {0} := by
    ext k; fin_cases k <;> simp [W, exp1Workflow]
  have hgd_ncct : W.groupDiseases .ncct = {1} := by
    ext k; fin_cases k <;> simp [W, exp1Workflow]
  have hlt0 : (W.groupDiseases (W.groupOf 0)).filter (· < 0) = ∅ := by ext k; simp
  have hgt0 : (W.groupDiseases (W.groupOf 0)).filter (0 < ·) = ∅ := by
    change (W.groupDiseases .cta).filter (0 < ·) = ∅
    rw [hgd_cta]; ext k; simp
  have hp0 : W.triagePosProb 0 = (3 / 10) * ((1 / 8) * seLvo + (7 / 8) * (1 - spLvo)) := by
    rw [W.triagePosProb_eq 0, hlt0, hgt0]
    change brainGroupProb .cta * (0 + 0 + lvoPrev * 1 * seLvo +
      (1 - ∑ j ∈ W.groupDiseases .cta, W.prevalence j) * 1 * (1 - spLvo)) = _
    rw [hgd_cta, Finset.sum_singleton]
    change brainGroupProb .cta * (0 + 0 + lvoPrev * 1 * seLvo +
      (1 - lvoPrev) * 1 * (1 - spLvo)) = _
    rw [brainGroupProb_cta, lvoPrev_def]; ring
  obtain ⟨hg0, hπ0⟩ := exp1_pos_params seLvo spLvo hse hsp 0
  obtain ⟨hg1, hπ1⟩ := exp1_pos_params seLvo spLvo hse hsp 1
  have hc00 : (W.caseMeasure[|W.diseasedEvent 0]).real (W.triagePosEvent 0) = seLvo := by
    rw [W.cond_triagePos_diseased_self hg0 hπ0, hlt0, Finset.prod_empty, mul_one]; rfl
  have hc01 : (W.caseMeasure[|W.diseasedEvent 0]).real (W.triagePosEvent 1) = 0 :=
    W.cond_triagePos_diseased_of_ne_group (by simp [W, exp1Workflow])
  have hc0n : (W.caseMeasure[|W.diseasedEvent 0]).real W.triageNegEvent = 1 - seLvo := by
    have her0 : (W.groupDiseases (W.groupOf 0)).erase 0 = ∅ := by
      change (W.groupDiseases .cta).erase 0 = ∅; rw [hgd_cta]; simp
    rw [W.cond_triageNeg_diseased_eq hg0 hπ0, her0, Finset.prod_empty, mul_one]; rfl
  have hc10 : (W.caseMeasure[|W.diseasedEvent 1]).real (W.triagePosEvent 0) = 0 :=
    W.cond_triagePos_diseased_of_ne_group (by simp [W, exp1Workflow])
  have hc11 : (W.caseMeasure[|W.diseasedEvent 1]).real (W.triagePosEvent 1) = 0 :=
    W.cond_triagePos_eq_zero_of_triagePosProb_eq_zero hp1 _
  have hc1n : (W.caseMeasure[|W.diseasedEvent 1]).real W.triageNegEvent = 1 := by
    have her1 : (W.groupDiseases (W.groupOf 1)).erase 1 = ∅ := by
      change (W.groupDiseases .ncct).erase 1 = ∅; rw [hgd_ncct]; simp
    rw [W.cond_triageNeg_diseased_eq hg1 hπ1, her1, Finset.prod_empty]
    norm_num [W, exp1Workflow]
  exact ⟨hp0, hp1, hinact1, hc00, hc01, hc0n, hc10, hc11, hc1n⟩

/-- Exact priority-class probabilities, CTA disease set, and conditional LVO/ND posteriors on
`exp1DefaultWorkflow`. -/
theorem exp1Default_probs :
    exp1DefaultWorkflow.groupOf 0 = .cta ∧
      exp1DefaultWorkflow.groupProb .cta = 3 / 10 ∧
      exp1DefaultWorkflow.groupDiseases .cta = {0} ∧
      exp1DefaultWorkflow.prevalence 0 = 1 / 8 ∧
      exp1DefaultWorkflow.nonDiseasedGroupFrac .cta = 7 / 8 ∧
      exp1DefaultWorkflow.triagePosProb 0 = 228525 / 4000000 ∧
      exp1DefaultWorkflow.triagePosProb 1 = 0 ∧
      exp1DefaultWorkflow.allPosProb = 228525 / 4000000 ∧
      (exp1DefaultWorkflow.caseMeasure[|exp1DefaultWorkflow.triagePosEvent 0]).real
        (exp1DefaultWorkflow.diseasedEvent 0) = 9236 / 15235 ∧
      (exp1DefaultWorkflow.caseMeasure[|exp1DefaultWorkflow.triagePosEvent 0]).real
        exp1DefaultWorkflow.nonDiseasedEvent = 5999 / 15235 := by
  obtain ⟨hp0, hp1, -⟩ := exp1_probs_and_routing fdaLvoSens fdaLvoSpec fdaLvoSens_mem_Icc
    fdaLvoSpec_mem_Icc
  have hW : exp1Workflow fdaLvoSens fdaLvoSpec fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc =
      exp1DefaultWorkflow := rfl
  rw [hW] at hp0 hp1
  have hgd : exp1DefaultWorkflow.groupDiseases .cta = {0} := by
    ext k; fin_cases k <;> simp [exp1DefaultWorkflow, exp1Workflow]
  have hp0_val : exp1DefaultWorkflow.triagePosProb 0 = 228525 / 4000000 := by
    rw [hp0, fdaLvoSens_def, fdaLvoSpec_def]; norm_num
  have hall_val : exp1DefaultWorkflow.allPosProb = 228525 / 4000000 := by
    rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_two, hp0_val, hp1, add_zero]
  have hlt : (exp1DefaultWorkflow.groupDiseases (exp1DefaultWorkflow.groupOf 0)).filter
      (· < 0) = ∅ := by ext k; simp
  have hnd : exp1DefaultWorkflow.nonDiseasedGroupFrac .cta = 7 / 8 := by
    rw [TriageWorkflow.nonDiseasedGroupFrac_def, hgd, Finset.sum_singleton]
    change 1 - lvoPrev = 7 / 8
    rw [lvoPrev_def]; norm_num
  have hc_dis : (exp1DefaultWorkflow.caseMeasure[|exp1DefaultWorkflow.triagePosEvent 0]).real
      (exp1DefaultWorkflow.diseasedEvent 0) = 9236 / 15235 := by
    rw [exp1DefaultWorkflow.cond_diseased_triagePos_self 0, hlt, Finset.prod_empty, hp0_val]
    change (228525 / 4000000 : ℝ)⁻¹ * brainGroupProb .cta * lvoPrev * fdaLvoSens * 1 =
      9236 / 15235
    rw [brainGroupProb_cta, lvoPrev_def, fdaLvoSens_def]; norm_num
  have hc_nd : (exp1DefaultWorkflow.caseMeasure[|exp1DefaultWorkflow.triagePosEvent 0]).real
      exp1DefaultWorkflow.nonDiseasedEvent = 5999 / 15235 := by
    rw [exp1DefaultWorkflow.cond_nonDiseased_triagePos_eq 0, hlt, Finset.prod_empty, hp0_val]
    change (228525 / 4000000 : ℝ)⁻¹ * brainGroupProb .cta *
      exp1DefaultWorkflow.nonDiseasedGroupFrac .cta * (1 - fdaLvoSpec) * 1 = 5999 / 15235
    rw [hnd, brainGroupProb_cta, fdaLvoSpec_def]; norm_num
  exact ⟨rfl, brainGroupProb_cta, hgd, lvoPrev_def.trans (by norm_num), hnd, hp0_val, hp1,
    hall_val, hc_dis, hc_nd⟩

/-- Experiment 1 protocol equivalence (§5.1 line 323): with only AI-LVO active, priority and
hierarchical protocols produce identical disease wait-times for both preemptive and non-preemptive
disciplines. -/
theorem exp1_prio_eq_hier (seLvo spLvo : ℝ) (hse : seLvo ∈ Set.Icc 0 1)
    (hsp : spLvo ∈ Set.Icc 0 1) (lam : ℝ) (j : Fin 2) :
    let W := exp1Workflow seLvo spLvo hse hsp
    W.preempHierDiseasedWait brainReadTime lam j =
        W.preempPrioDiseasedWait (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam j ∧
      W.nonPreempHierDiseasedWait (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam j =
        W.nonPreempPrioDiseasedWait (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam j := by
  dsimp only
  obtain ⟨hp0, hp1, hinact1, -⟩ := exp1_probs_and_routing seLvo spLvo hse hsp
  have hact : ∀ k : Fin 2, k ≠ 0 → (exp1Workflow seLvo spLvo hse hsp).IsInactiveAI k := by
    intro k hk; fin_cases k <;> [exact absurd rfl hk; exact hinact1]
  have hall_lt : (exp1Workflow seLvo spLvo hse hsp).allPosProb < 1 := by
    rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_two, hp0, hp1]
    linarith [hse.2, hsp.1]
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  exact ⟨(exp1Workflow seLvo spLvo hse hsp).preempHier_eq_preempPrio_of_single_active hact hS
      hall_lt j,
    (exp1Workflow seLvo spLvo hse hsp).nonPreempHier_eq_nonPreempPrio_of_single_active hact _ _
      lam j⟩

/-! ### 2. Experiment 1 wait-time trade-offs, monotonicity, and discipline ratios (§5.1) -/

private lemma single_hier_waitDiff_alg (S p se ρ : ℝ) (h1ρ : 1 - ρ ≠ 0) (h1p : 1 - p * ρ ≠ 0) :
    (S * (1 / (1 - p * ρ) - 1) - S * ρ / (1 - ρ)) * se +
      ((S * (p * ρ) / (1 - p * ρ) + S * ρ) / (1 - ρ) - S * ρ / (1 - ρ)) * (1 - se) =
      -(S * ρ * (se - p)) / ((1 - p * ρ) * (1 - ρ)) := by
  field_simp [h1ρ, h1p]; ring

private lemma neg_only_waitDiff_alg (S p ρ : ℝ) (h1ρ : 1 - ρ ≠ 0) (h1p : 1 - p * ρ ≠ 0) :
    (S * (p * ρ) / (1 - p * ρ) + S * ρ) / (1 - ρ) - S * ρ / (1 - ρ) =
      S * ρ * p / ((1 - p * ρ) * (1 - ρ)) := by
  field_simp [h1ρ, h1p]; ring

private lemma rho_div_one_sub_mul_one_sub_strictMono {a r₁ r₂ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr1 : 0 ≤ r₁) (hlt : r₁ < r₂) (hr2 : r₂ < 1) :
    r₁ / ((1 - a * r₁) * (1 - r₁)) < r₂ / ((1 - a * r₂) * (1 - r₂)) := by
  have hd1 : 0 < (1 - a * r₁) * (1 - r₁) := mul_pos (by nlinarith) (by linarith)
  have hd2 : 0 < (1 - a * r₂) * (1 - r₂) := mul_pos (by nlinarith) (by linarith)
  rw [div_lt_div_iff₀ hd1 hd2]
  have hid : r₂ * ((1 - a * r₁) * (1 - r₁)) - r₁ * ((1 - a * r₂) * (1 - r₂)) =
      (r₂ - r₁) * (1 - a * r₁ * r₂) := by ring
  have hpos : 0 < (r₂ - r₁) * (1 - a * r₁ * r₂) :=
    mul_pos (sub_pos.mpr hlt) (by nlinarith)
  linarith

private lemma exp1_preemp_waitDiff_formulas (seLvo spLvo : ℝ)
    (hse : seLvo ∈ Set.Icc 0 1) (hsp : spLvo ∈ Set.Icc 0 1)
    {lam : ℝ} (hlam : 0 < lam) (hρ : lam * brainReadTime < 1)
    (hp0_pos : 0 < (exp1Workflow seLvo spLvo hse hsp).triagePosProb 0) :
    let W := exp1Workflow seLvo spLvo hse hsp
    let p₀ := W.triagePosProb 0
    let ρ := lam * brainReadTime
    W.preempHierWaitDiff brainReadTime lam 0 =
        -(brainReadTime * ρ * (seLvo - p₀)) / ((1 - p₀ * ρ) * (1 - ρ)) ∧
      W.preempHierWaitDiff brainReadTime lam 1 =
        brainReadTime * ρ * p₀ / ((1 - p₀ * ρ) * (1 - ρ)) := by
  dsimp only
  set W := exp1Workflow seLvo spLvo hse hsp
  obtain ⟨hp0_eq, hp1, -, hc00, hc01, hc0n, hc10, hc11, hc1n⟩ :=
    exp1_probs_and_routing seLvo spLvo hse hsp
  have hW : exp1Workflow seLvo spLvo hse hsp = W := rfl
  rw [hW] at hp0_eq hp1 hc00 hc01 hc0n hc10 hc11 hc1n
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  obtain ⟨hg0, hπ0⟩ := exp1_pos_params seLvo spLvo hse hsp 0
  obtain ⟨hg1, hπ1⟩ := exp1_pos_params seLvo spLvo hse hsp 1
  have hH0 : W.triageSetPosProb (Finset.univ.filter (· < (0 : Fin 2))) = 0 := by
    rw [W.triageSetPosProb_eq_sum]; simp
  have hL0 : W.triageSetPosProb (Finset.univ.filter (· ≤ (0 : Fin 2))) = W.triagePosProb 0 := by
    have hf : Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} := by ext k; fin_cases k <;> simp
    rw [W.triageSetPosProb_eq_sum, hf, Finset.sum_singleton]
  have hall : W.allPosProb = W.triagePosProb 0 := by
    rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_two, hp1, add_zero]
  have hw0 := W.preempHierPosWait_eq_closed hS hlam hρ hp0_pos
  dsimp only at hw0
  rw [hH0, hL0, zero_mul, sub_zero, one_mul] at hw0
  have hfifo := (W.fifoMeanWait_const hS lam).2
  have hp0_lt1 : W.triagePosProb 0 < 1 := by rw [hp0_eq]; linarith [hse.2, hsp.1]
  have h1ρ : 1 - lam * brainReadTime ≠ 0 := by linarith
  have h1p : 1 - W.triagePosProb 0 * (lam * brainReadTime) ≠ 0 := by
    have : 0 ≤ lam * brainReadTime := (mul_pos hlam hS).le
    have : 0 ≤ W.triagePosProb 0 := hp0_pos.le
    nlinarith
  constructor
  · rw [TriageWorkflow.preempHierWaitDiff_def, TriageWorkflow.preempHierDiseasedWait_def,
      W.diseasedMeanWait_sub_const _ _ _ hg0 hπ0, Fin.sum_univ_two, hc00, hc01, hc0n, mul_zero,
      add_zero, hw0, TriageWorkflow.preempHierNegWait_def, hall, preempModel1PosWait_def, hfifo]
    exact single_hier_waitDiff_alg brainReadTime (W.triagePosProb 0) seLvo
      (lam * brainReadTime) h1ρ h1p
  · rw [TriageWorkflow.preempHierWaitDiff_def, TriageWorkflow.preempHierDiseasedWait_def,
      W.diseasedMeanWait_sub_const _ _ _ hg1 hπ1, Fin.sum_univ_two, hc10, hc11, hc1n, mul_zero,
      mul_zero, add_zero, zero_add, mul_one, TriageWorkflow.preempHierNegWait_def, hall,
      preempModel1PosWait_def, hfifo]
    exact neg_only_waitDiff_alg brainReadTime (W.triagePosProb 0) (lam * brainReadTime) h1ρ h1p

/-- Experiment 1 ROC and traffic-intensity trade-off theorem (§5.1 line 323): for every interior
operating point $u \in (0, 1)$ along the OpenFDA AI-LVO binormal ROC curve and every arrival rate
$\lambda > 0$ with $\rho = 30 \lambda < 1$, LVO achieves strict net wait-time savings
($\Delta W_{\mathrm{LVO}} < 0$), SDH incurs strict wait-time delay ($\Delta W_{\mathrm{SDH}} > 0$),
and LVO time saved strictly exceeds SDH delay ($-\Delta W_{\mathrm{LVO}} > \Delta W_{\mathrm{SDH}}$)
under both preemptive and non-preemptive disciplines. -/
theorem exp1_roc_tradeoff {u : ℝ} (hu : u ∈ Set.Ioo 0 1)
    {lam : ℝ} (hlam : 0 < lam) (hρ : lam * brainReadTime < 1) :
    let W := exp1RocWorkflow u ⟨hu.1.le, hu.2.le⟩
    W.preempHierWaitDiff brainReadTime lam 0 < 0 ∧
      0 < W.preempHierWaitDiff brainReadTime lam 1 ∧
      W.preempHierWaitDiff brainReadTime lam 1 <
        -W.preempHierWaitDiff brainReadTime lam 0 ∧
      W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 0 < 0 ∧
      0 < W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 1 ∧
      W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 1 <
        -W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 0 := by
  dsimp only
  have hse_gt_u : u < lvoRocCurve u := (fda_binormal_calibration.2.2.2.2.2.2 u hu).1
  have hse_Icc : lvoRocCurve u ∈ Set.Icc 0 1 :=
    lvoRocCurve_def u ▸ binormalRocCurve_mem_Icc lvoBinormalSep u
  have hsp_Icc : 1 - u ∈ Set.Icc 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  obtain ⟨hp0_eq, -⟩ := exp1_probs_and_routing (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc
  set W := exp1RocWorkflow u ⟨hu.1.le, hu.2.le⟩
  have hp0_pos : 0 < W.triagePosProb 0 := by
    change 0 < (exp1Workflow (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc).triagePosProb 0
    rw [hp0_eq]; linarith [hu.1]
  have hp0_lt1 : W.triagePosProb 0 < 1 := by
    change (exp1Workflow (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc).triagePosProb 0 < 1
    rw [hp0_eq]; linarith [hse_Icc.2, hu.2]
  have hse_gt_2p : 2 * W.triagePosProb 0 < lvoRocCurve u := by
    change 2 * (exp1Workflow (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc).triagePosProb 0 < _
    rw [hp0_eq]; linarith [hu.1]
  obtain ⟨hd0, hd1⟩ :=
    exp1_preemp_waitDiff_formulas (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc hlam hρ hp0_pos
  change W.preempHierWaitDiff _ _ 0 = _ at hd0
  change W.preempHierWaitDiff _ _ 1 = _ at hd1
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hρpos : 0 < lam * brainReadTime := mul_pos hlam hS
  have hden : 0 < (1 - W.triagePosProb 0 * (lam * brainReadTime)) * (1 - lam * brainReadTime) :=
    mul_pos (by nlinarith) (by linarith)
  have hp_sdh : 0 < W.preempHierWaitDiff brainReadTime lam 1 := by
    rw [hd1]; exact div_pos (mul_pos (mul_pos hS hρpos) hp0_pos) hden
  have hp_cmp : W.preempHierWaitDiff brainReadTime lam 1 <
      -W.preempHierWaitDiff brainReadTime lam 0 := by
    rw [hd1, hd0, neg_div, neg_neg]
    refine div_lt_div_of_pos_right ?_ hden
    exact mul_lt_mul_of_pos_left
      (by change W.triagePosProb 0 < lvoRocCurve u - W.triagePosProb 0; linarith)
      (mul_pos hS hρpos)
  have hp_lvo : W.preempHierWaitDiff brainReadTime lam 0 < 0 := by linarith
  obtain ⟨hg0, hπ0⟩ := exp1_pos_params (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc 0
  obtain ⟨hg1, hπ1⟩ := exp1_pos_params (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc 1
  have hsc0 := W.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg0 hπ0
  have hsc1 := W.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg1 hπ1
  refine ⟨hp_lvo, hp_sdh, hp_cmp, ?_, ?_, ?_⟩
  · rw [hsc0]; exact mul_neg_of_pos_of_neg hρpos hp_lvo
  · rw [hsc1]; exact mul_pos hρpos hp_sdh
  · rw [hsc0, hsc1]; nlinarith

/-- Experiment 1 traffic-intensity monotonicity and divergence (§5.1 line 323, Fig. 6 left): for
every interior operating point $u \in (0, 1)$ along the AI-LVO binormal ROC curve, LVO wait-time
savings ($-\Delta W_{\mathrm{LVO}}$) and SDH wait-time delay ($\Delta W_{\mathrm{SDH}}$) are both
strictly increasing in $\rho \in (0, 1)$ and diverge to $\pm \infty$ as $\rho \to 1^-$ under both
preemptive and non-preemptive disciplines. -/
theorem exp1_roc_traffic_mono_and_diverge {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    let W := exp1RocWorkflow u ⟨hu.1.le, hu.2.le⟩
    StrictAntiOn (fun ρ ↦ W.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 0) (Set.Ioo 0 1) ∧
      StrictMonoOn (fun ρ ↦ W.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 1)
        (Set.Ioo 0 1) ∧
      StrictAntiOn (fun ρ ↦
        W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          (ρ / brainReadTime) 0) (Set.Ioo 0 1) ∧
      StrictMonoOn (fun ρ ↦
        W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          (ρ / brainReadTime) 1) (Set.Ioo 0 1) ∧
      Tendsto (fun ρ ↦ W.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 0)
        (𝓝[<] 1) atBot ∧
      Tendsto (fun ρ ↦ W.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 1)
        (𝓝[<] 1) atTop := by
  dsimp only
  have hse_gt_u : u < lvoRocCurve u := (fda_binormal_calibration.2.2.2.2.2.2 u hu).1
  have hse_Icc : lvoRocCurve u ∈ Set.Icc 0 1 :=
    lvoRocCurve_def u ▸ binormalRocCurve_mem_Icc lvoBinormalSep u
  have hsp_Icc : 1 - u ∈ Set.Icc 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  obtain ⟨hp0_eq, -⟩ := exp1_probs_and_routing (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc
  set W := exp1RocWorkflow u ⟨hu.1.le, hu.2.le⟩
  have hW : exp1Workflow (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc = W := rfl
  have hp0_pos : 0 < W.triagePosProb 0 := by
    change 0 < (exp1Workflow (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc).triagePosProb 0
    rw [hp0_eq]; linarith [hu.1]
  have hp0_lt1 : W.triagePosProb 0 < 1 := by
    change (exp1Workflow (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc).triagePosProb 0 < 1
    rw [hp0_eq]; linarith [hse_Icc.2, hu.2]
  have hse_gt_p : 0 < lvoRocCurve u - W.triagePosProb 0 := by
    change 0 < lvoRocCurve u -
        (exp1Workflow (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc).triagePosProb 0
    rw [hp0_eq]; linarith [hu.1]
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hform : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      W.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 0 =
        -(brainReadTime * (lvoRocCurve u - W.triagePosProb 0)) *
          (ρ / ((1 - W.triagePosProb 0 * ρ) * (1 - ρ))) ∧
      W.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 1 =
        (brainReadTime * W.triagePosProb 0) *
          (ρ / ((1 - W.triagePosProb 0 * ρ) * (1 - ρ))) := by
    intro ρ hρ
    have hlam : 0 < ρ / brainReadTime := div_pos hρ.1 hS
    have hmul : (ρ / brainReadTime) * brainReadTime = ρ := div_mul_cancel₀ ρ hS.ne'
    obtain ⟨hd0, hd1⟩ := exp1_preemp_waitDiff_formulas (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc
      hlam (hmul.trans_lt hρ.2) hp0_pos
    change W.preempHierWaitDiff _ _ 0 = _ at hd0
    change W.preempHierWaitDiff _ _ 1 = _ at hd1
    rw [hW, hmul] at hd0 hd1
    exact ⟨by rw [hd0]; ring, by rw [hd1]; ring⟩
  have hanti_p : StrictAntiOn (fun ρ ↦ W.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 0)
      (Set.Ioo 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    rw [(hform r₁ hr₁).1, (hform r₂ hr₂).1]
    have hc : 0 < brainReadTime * (lvoRocCurve u - W.triagePosProb 0) := mul_pos hS hse_gt_p
    have hf := rho_div_one_sub_mul_one_sub_strictMono hp0_pos.le hp0_lt1 hr₁.1.le hlt hr₂.2
    nlinarith
  have hmono_p : StrictMonoOn (fun ρ ↦ W.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 1)
      (Set.Ioo 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    rw [(hform r₁ hr₁).2, (hform r₂ hr₂).2]
    have hc : 0 < brainReadTime * W.triagePosProb 0 := mul_pos hS hp0_pos
    have hf := rho_div_one_sub_mul_one_sub_strictMono hp0_pos.le hp0_lt1 hr₁.1.le hlt hr₂.2
    nlinarith
  obtain ⟨hg0, hπ0⟩ := exp1_pos_params (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc 0
  obtain ⟨hg1, hπ1⟩ := exp1_pos_params (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc 1
  have hanti_np : StrictAntiOn (fun ρ ↦
      W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        (ρ / brainReadTime) 0) (Set.Ioo 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    have h1 := W.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS (div_pos hr₁.1 hS)
      ((div_mul_cancel₀ r₁ hS.ne').trans_lt hr₁.2) hg0 hπ0
    have h2 := W.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS (div_pos hr₂.1 hS)
      ((div_mul_cancel₀ r₂ hS.ne').trans_lt hr₂.2) hg0 hπ0
    rw [div_mul_cancel₀ _ hS.ne'] at h1 h2
    rw [h1, h2]
    have hp1_neg : W.preempHierWaitDiff brainReadTime (r₁ / brainReadTime) 0 < 0 :=
      (exp1_roc_tradeoff hu (div_pos hr₁.1 hS)
        ((div_mul_cancel₀ r₁ hS.ne').trans_lt hr₁.2)).1
    have hdec := hanti_p hr₁ hr₂ hlt
    nlinarith [hr₂.1]
  have hmono_np : StrictMonoOn (fun ρ ↦
      W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        (ρ / brainReadTime) 1) (Set.Ioo 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    have h1 := W.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS (div_pos hr₁.1 hS)
      ((div_mul_cancel₀ r₁ hS.ne').trans_lt hr₁.2) hg1 hπ1
    have h2 := W.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS (div_pos hr₂.1 hS)
      ((div_mul_cancel₀ r₂ hS.ne').trans_lt hr₂.2) hg1 hπ1
    rw [div_mul_cancel₀ _ hS.ne'] at h1 h2
    rw [h1, h2]
    have hp1_pos' : 0 < W.preempHierWaitDiff brainReadTime (r₁ / brainReadTime) 1 :=
      (exp1_roc_tradeoff hu (div_pos hr₁.1 hS)
        ((div_mul_cancel₀ r₁ hS.ne').trans_lt hr₁.2)).2.1
    have hinc := hmono_p hr₁ hr₂ hlt
    nlinarith [hr₂.1]
  have ht_inv : Tendsto (fun ρ : ℝ ↦ (1 - ρ)⁻¹) (𝓝[<] 1) atTop := by
    have hsub : Tendsto (fun ρ : ℝ ↦ 1 - ρ) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have h : ContinuousAt (fun ρ : ℝ ↦ 1 - ρ) 1 := continuousAt_const.sub continuousAt_id
        simpa using h.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with ρ hρ; exact sub_pos.mpr hρ⟩
    exact tendsto_inv_nhdsGT_zero.comp hsub
  have ht_base : Tendsto (fun ρ : ℝ ↦ ρ / (1 - W.triagePosProb 0 * ρ))
      (𝓝[<] 1) (𝓝 (1 / (1 - W.triagePosProb 0))) := by
    have hne0 : 1 - W.triagePosProb 0 * 1 ≠ 0 := by linarith
    have hcont : ContinuousAt (fun ρ : ℝ ↦ ρ / (1 - W.triagePosProb 0 * ρ)) 1 :=
      continuousAt_id.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hne0
    simpa only [mul_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht_frac : Tendsto (fun ρ : ℝ ↦ ρ / ((1 - W.triagePosProb 0 * ρ) * (1 - ρ)))
      (𝓝[<] 1) atTop := by
    have hmul := ht_base.pos_mul_atTop (div_pos zero_lt_one (sub_pos.mpr hp0_lt1)) ht_inv
    refine hmul.congr fun ρ ↦ ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv]
  have ht_top : Tendsto (fun ρ ↦ W.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 1)
      (𝓝[<] 1) atTop := by
    have h1 := ht_frac.const_mul_atTop (mul_pos hS hp0_pos)
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    exact (hform ρ hρ).2.symm
  have ht_bot : Tendsto (fun ρ ↦ W.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 0)
      (𝓝[<] 1) atBot := by
    have hneg : Tendsto (fun ρ : ℝ ↦ -(brainReadTime * (lvoRocCurve u - W.triagePosProb 0) *
        (ρ / ((1 - W.triagePosProb 0 * ρ) * (1 - ρ))))) (𝓝[<] 1) atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (ht_frac.const_mul_atTop (mul_pos hS hse_gt_p))
    refine hneg.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    rw [(hform ρ hρ).1, neg_mul]
  exact ⟨hanti_p, hmono_p, hanti_np, hmono_np, ht_bot, ht_top⟩

/-- Experiment 1 high-FPR (`u = 1`) endpoint at $\rho = 0.8$ (§5.1 line 334):
$\Delta W_{\mathrm{LVO}} = -2100 / 19 \approx -110.53$ min and
$\Delta W_{\mathrm{SDH}} = 900 / 19 \approx 47.37 < 50$ min (and non-preemptive
$720 / 19 \approx 37.89 < 50$ min). -/
theorem exp1_high_fpr_endpoint :
    let W := exp1RocWorkflow 1 ⟨zero_le_one, le_rfl⟩
    W.preempHierWaitDiff brainReadTime defaultArrivalRate 0 = -2100 / 19 ∧
      W.preempHierWaitDiff brainReadTime defaultArrivalRate 1 = 900 / 19 ∧
      W.preempHierWaitDiff brainReadTime defaultArrivalRate 1 < 50 ∧
      W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        defaultArrivalRate 1 = 720 / 19 := by
  dsimp only
  have hroc1 : lvoRocCurve 1 = 1 := (lvoRocCurve_def 1).trans (binormalRocCurve_one lvoBinormalSep)
  have hse_Icc : lvoRocCurve 1 ∈ Set.Icc 0 1 :=
    lvoRocCurve_def 1 ▸ binormalRocCurve_mem_Icc lvoBinormalSep 1
  have hsp_Icc : 1 - (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  set W := exp1RocWorkflow 1 ⟨zero_le_one, le_rfl⟩
  have hW : exp1Workflow (lvoRocCurve 1) (1 - 1) hse_Icc hsp_Icc = W := rfl
  obtain ⟨hp0_eq, -⟩ := exp1_probs_and_routing (lvoRocCurve 1) (1 - 1) hse_Icc hsp_Icc
  have hp0_val : W.triagePosProb 0 = 3 / 10 := by
    change (exp1Workflow (lvoRocCurve 1) (1 - 1) hse_Icc hsp_Icc).triagePosProb 0 = 3 / 10
    rw [hp0_eq, hroc1]; norm_num
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hlam : (0 : ℝ) < defaultArrivalRate := by rw [defaultArrivalRate_def]; norm_num
  have hρ : defaultArrivalRate * brainReadTime < 1 := by
    rw [defaultArrivalRate_def, brainReadTime_def]; norm_num
  obtain ⟨hd0, hd1⟩ := exp1_preemp_waitDiff_formulas (lvoRocCurve 1) (1 - 1) hse_Icc hsp_Icc
    hlam hρ (by change 0 < W.triagePosProb 0; rw [hp0_val]; norm_num)
  change W.preempHierWaitDiff _ _ 0 = _ at hd0
  change W.preempHierWaitDiff _ _ 1 = _ at hd1
  rw [hW] at hd0 hd1
  have h0_eq : W.preempHierWaitDiff brainReadTime defaultArrivalRate 0 = -2100 / 19 := by
    rw [hd0, hp0_val, hroc1, brainReadTime_def, defaultArrivalRate_def]; norm_num
  have h1_eq : W.preempHierWaitDiff brainReadTime defaultArrivalRate 1 = 900 / 19 := by
    rw [hd1, hp0_val, brainReadTime_def, defaultArrivalRate_def]; norm_num
  obtain ⟨hg1, hπ1⟩ := exp1_pos_params (lvoRocCurve 1) (1 - 1) hse_Icc hsp_Icc 1
  have hnp1 : W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
      defaultArrivalRate 1 = 720 / 19 := by
    rw [W.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg1 hπ1, h1_eq,
      brainReadTime_def, defaultArrivalRate_def]
    norm_num
  exact ⟨h0_eq, h1_eq, by linarith, hnp1⟩

/-- Experiment 1 operating-point comparison at `FPR = 0.2` (`u = 1 / 5`) vs. high FPR `u = 1`
at $\rho = 0.8$ (§5.1 lines 334–335, Fig. 6 right): at $u = 1 / 5$, SDH average delay stays below
`15` minutes in both preemptive and non-preemptive disciplines, LVO achieves strictly greater
wait-time savings than at $u = 1$, and the preemptive-vs-non-preemptive savings difference
$\Delta W_{\mathrm{LVO}}^{\mathrm{NP}} - \Delta W_{\mathrm{LVO}}^{\mathrm{P}}$ lies in `(20, 25)`
minutes (`~25` min in §5.1). -/
theorem exp1_one_fifth_vs_high_fpr :
    let W5 := exp1RocWorkflow (1 / 5) (by norm_num)
    let W1 := exp1RocWorkflow 1 ⟨zero_le_one, le_rfl⟩
    W5.preempHierWaitDiff brainReadTime defaultArrivalRate 1 < 15 ∧
      W5.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        defaultArrivalRate 1 < 15 ∧
      W5.preempHierWaitDiff brainReadTime defaultArrivalRate 0 <
        W1.preempHierWaitDiff brainReadTime defaultArrivalRate 0 ∧
      20 < W5.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          defaultArrivalRate 0 -
        W5.preempHierWaitDiff brainReadTime defaultArrivalRate 0 ∧
      W5.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          defaultArrivalRate 0 -
        W5.preempHierWaitDiff brainReadTime defaultArrivalRate 0 < 25 := by
  dsimp only
  have hs_gt : (97 / 100 : ℝ) < lvoRocCurve (1 / 5) := lvoRocCurve_one_fifth_gt
  have hs_le : lvoRocCurve (1 / 5) ≤ 1 :=
    (lvoRocCurve_def _).trans_le (binormalRocCurve_mem_Icc lvoBinormalSep _).2
  have hse5 : lvoRocCurve (1 / 5) ∈ Set.Icc 0 1 :=
    lvoRocCurve_def _ ▸ binormalRocCurve_mem_Icc lvoBinormalSep _
  have hsp5 : 1 - (1 / 5 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  set W5 := exp1RocWorkflow (1 / 5) (by norm_num)
  have hW5 : exp1Workflow (lvoRocCurve (1 / 5)) (1 - 1 / 5) hse5 hsp5 = W5 := rfl
  obtain ⟨hp0_eq, -⟩ := exp1_probs_and_routing (lvoRocCurve (1 / 5)) (1 - 1 / 5) hse5 hsp5
  rw [hW5] at hp0_eq
  have hp0_eq' : W5.triagePosProb 0 = (3 / 10) * ((1 / 8) * lvoRocCurve (1 / 5) + 7 / 40) := by
    rw [hp0_eq]; ring
  have hp0_pos : 0 < W5.triagePosProb 0 := by rw [hp0_eq']; linarith [hs_gt]
  have hp0_lo : (88875 / 1000000 : ℝ) < W5.triagePosProb 0 := by rw [hp0_eq']; linarith [hs_gt]
  have hp0_hi : W5.triagePosProb 0 ≤ 9 / 100 := by rw [hp0_eq']; linarith [hs_le]
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hlam : (0 : ℝ) < defaultArrivalRate := by rw [defaultArrivalRate_def]; norm_num
  have hρ_eq : defaultArrivalRate * brainReadTime = 4 / 5 := by
    rw [defaultArrivalRate_def, brainReadTime_def]; norm_num
  have hρ : defaultArrivalRate * brainReadTime < 1 := by linarith
  obtain ⟨hd0, hd1⟩ := exp1_preemp_waitDiff_formulas (lvoRocCurve (1 / 5)) (1 - 1 / 5)
    hse5 hsp5 hlam hρ (by rwa [hW5])
  change W5.preempHierWaitDiff _ _ 0 = _ at hd0
  change W5.preempHierWaitDiff _ _ 1 = _ at hd1
  rw [hW5, hρ_eq] at hd0 hd1
  have hden_pos : 0 < (1 - W5.triagePosProb 0 * (4 / 5)) * (1 - 4 / 5) := by nlinarith
  have hp_sdh_lt : W5.preempHierWaitDiff brainReadTime defaultArrivalRate 1 < 15 := by
    rw [hd1, brainReadTime_def, div_lt_iff₀ hden_pos]
    nlinarith [hp0_hi]
  obtain ⟨hg0, hπ0⟩ := exp1_pos_params (lvoRocCurve (1 / 5)) (1 - 1 / 5) hse5 hsp5 0
  obtain ⟨hg1, hπ1⟩ := exp1_pos_params (lvoRocCurve (1 / 5)) (1 - 1 / 5) hse5 hsp5 1
  rw [hW5] at hg0 hπ0 hg1 hπ1
  have hnp_sdh_eq : W5.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
      defaultArrivalRate 1 =
      (4 / 5) * W5.preempHierWaitDiff brainReadTime defaultArrivalRate 1 := by
    rw [W5.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg1 hπ1, hρ_eq]
  have hnp_sdh_lt : W5.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
      defaultArrivalRate 1 < 15 := by
    rw [hnp_sdh_eq]
    have h0 : 0 ≤ W5.preempHierWaitDiff brainReadTime defaultArrivalRate 1 := by
      rw [hd1, brainReadTime_def]; exact div_nonneg (by nlinarith) hden_pos.le
    linarith
  have hw1_eq : (exp1RocWorkflow 1 ⟨zero_le_one, le_rfl⟩).preempHierWaitDiff brainReadTime
      defaultArrivalRate 0 = -2100 / 19 := exp1_high_fpr_endpoint.1
  have hlt_u1 : W5.preempHierWaitDiff brainReadTime defaultArrivalRate 0 <
      (exp1RocWorkflow 1 ⟨zero_le_one, le_rfl⟩).preempHierWaitDiff brainReadTime
        defaultArrivalRate 0 := by
    rw [hd0, hw1_eq, brainReadTime_def, div_lt_iff₀ hden_pos]
    linarith [hs_gt, hp0_eq']
  have hneg_125 : -125 < W5.preempHierWaitDiff brainReadTime defaultArrivalRate 0 := by
    rw [hd0, brainReadTime_def, lt_div_iff₀ hden_pos]
    linarith [hs_le, hp0_pos]
  have hnp_lvo_eq : W5.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
      defaultArrivalRate 0 - W5.preempHierWaitDiff brainReadTime defaultArrivalRate 0 =
      -(1 / 5) * W5.preempHierWaitDiff brainReadTime defaultArrivalRate 0 := by
    rw [W5.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg0 hπ0, hρ_eq]
    ring
  have hlt_neg100 : W5.preempHierWaitDiff brainReadTime defaultArrivalRate 0 < -100 :=
    hlt_u1.trans (by rw [hw1_eq]; norm_num)
  refine ⟨hp_sdh_lt, hnp_sdh_lt, hlt_u1, ?_, ?_⟩ <;> [rw [hnp_lvo_eq]; rw [hnp_lvo_eq]] <;> linarith

/-- Experiment 1 constant `1.25 = 5 / 4` ratio along the ROC curve at $\rho = 0.8$ (§5.1 line 336):
for every interior operating point $u \in (0, 1)$ on the AI-LVO binormal ROC curve, both LVO and
SDH have preemptive-to-non-preemptive wait-time difference ratio identically equal to `5 / 4`. -/
theorem exp1_roc_ratio_eq_five_fourths {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    let W := exp1RocWorkflow u ⟨hu.1.le, hu.2.le⟩
    W.preempHierWaitDiff brainReadTime defaultArrivalRate 0 /
        W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          defaultArrivalRate 0 = 5 / 4 ∧
      W.preempHierWaitDiff brainReadTime defaultArrivalRate 1 /
        W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          defaultArrivalRate 1 = 5 / 4 := by
  dsimp only
  have hlam : (0 : ℝ) < defaultArrivalRate := by rw [defaultArrivalRate_def]; norm_num
  have hρ_eq : defaultArrivalRate * brainReadTime = 4 / 5 := by
    rw [defaultArrivalRate_def, brainReadTime_def]; norm_num
  have hρ : defaultArrivalRate * brainReadTime < 1 := by linarith
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  obtain ⟨-, -, -, hnp0, hnp1, -⟩ := exp1_roc_tradeoff hu hlam hρ
  set W := exp1RocWorkflow u ⟨hu.1.le, hu.2.le⟩
  have hse_Icc : lvoRocCurve u ∈ Set.Icc 0 1 :=
    lvoRocCurve_def u ▸ binormalRocCurve_mem_Icc lvoBinormalSep u
  have hsp_Icc : 1 - u ∈ Set.Icc 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  obtain ⟨hg0, hπ0⟩ := exp1_pos_params (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc 0
  obtain ⟨hg1, hπ1⟩ := exp1_pos_params (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc 1
  rw [W.preempHierWaitDiff_div_nonPreempHierWaitDiff hS hlam hρ hg0 hπ0 hnp0.ne,
    W.preempHierWaitDiff_div_nonPreempHierWaitDiff hS hlam hρ hg1 hπ1 hnp1.ne', hρ_eq]
  norm_num

/-- Experiment 1 strict preemptive magnitude dominance across all $\rho \in (0, 1)$ and high-traffic
$\rho \to 1^-$ ratio convergence to `1` (§5.1 line 336, Fig. 6 bottom-left): for every interior
operating point $u \in (0, 1)$ on the AI-LVO binormal ROC curve and every condition $j \in \{0, 1\}$
(LVO and SDH), $|\Delta W_j^{\mathrm{NP}}| < |\Delta W_j^{\mathrm{P}}|$ holds for all $\lambda > 0$
with $30 \lambda < 1$, and parameterizing $\lambda(\rho) = \rho / \mathrm{brainReadTime}$ yields
$\Delta W_j^{\mathrm{P}} / \Delta W_j^{\mathrm{NP}} \to 1$ as $\rho \to 1^-$ under both hierarchical
and priority protocols. -/
theorem exp1_roc_ratio_dominance_and_high_traffic_limit {u : ℝ} (hu : u ∈ Set.Ioo 0 1)
    (j : Fin 2) :
    let W := exp1RocWorkflow u ⟨hu.1.le, hu.2.le⟩
    (∀ {lam : ℝ}, 0 < lam → lam * brainReadTime < 1 →
      |W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam j| <
        |W.preempHierWaitDiff brainReadTime lam j| ∧
      |W.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam j| <
        |W.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam j|) ∧
      Tendsto
        (fun ρ : ℝ ↦
          W.preempHierWaitDiff brainReadTime (ρ / brainReadTime) j /
            W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
              (ρ / brainReadTime) j)
        (𝓝[<] 1) (𝓝 1) ∧
      Tendsto
        (fun ρ : ℝ ↦
          W.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
              (ρ / brainReadTime) j /
            W.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
              (ρ / brainReadTime) j)
        (𝓝[<] 1) (𝓝 1) := by
  dsimp only
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hse_Icc : lvoRocCurve u ∈ Set.Icc 0 1 :=
    lvoRocCurve_def u ▸ binormalRocCurve_mem_Icc lvoBinormalSep u
  have hsp_Icc : 1 - u ∈ Set.Icc 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  set W := exp1RocWorkflow u ⟨hu.1.le, hu.2.le⟩
  obtain ⟨hg, hπ⟩ := exp1_pos_params (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc j
  have heq : ∀ lam : ℝ,
      W.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam j =
        W.preempHierWaitDiff brainReadTime lam j ∧
      W.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam j =
        W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam j := by
    intro lam
    obtain ⟨h1, h2⟩ := exp1_prio_eq_hier (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc lam j
    have hW : exp1Workflow (lvoRocCurve u) (1 - u) hse_Icc hsp_Icc = W := rfl
    rw [hW] at h1 h2
    exact ⟨by rw [TriageWorkflow.preempPrioWaitDiff_def, TriageWorkflow.preempHierWaitDiff_def,
      ← h1], by rw [TriageWorkflow.nonPreempPrioWaitDiff_def,
      TriageWorkflow.nonPreempHierWaitDiff_def, ← h2]⟩
  have hdom : ∀ {lam : ℝ}, 0 < lam → lam * brainReadTime < 1 →
      |W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam j| <
        |W.preempHierWaitDiff brainReadTime lam j| ∧
      |W.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam j| <
        |W.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam j| := by
    intro lam hlam hρ
    obtain ⟨hp0, hp1, -⟩ := exp1_roc_tradeoff hu hlam hρ
    have hp_ne : W.preempHierWaitDiff brainReadTime lam j ≠ 0 := by
      fin_cases j <;> [exact hp0.ne; exact hp1.ne']
    have hlt := W.abs_nonPreempHierWaitDiff_lt_abs_preempHierWaitDiff hS hlam hρ hg hπ hp_ne
    exact ⟨hlt, by rwa [(heq lam).1, (heq lam).2]⟩
  have hne_ev : ∀ᶠ ρ in 𝓝[<] 1,
      W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        (ρ / brainReadTime) j ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    have hlam : 0 < ρ / brainReadTime := div_pos hρ.1 hS
    have hmul : (ρ / brainReadTime) * brainReadTime < 1 := by
      rw [div_mul_cancel₀ ρ hS.ne']; exact hρ.2
    obtain ⟨-, -, -, hnp0, hnp1, -⟩ := exp1_roc_tradeoff hu hlam hmul
    fin_cases j <;> [exact hnp0.ne; exact hnp1.ne']
  have ht_hier :=
    W.tendsto_preempHierWaitDiff_div_nonPreempHierWaitDiff_nhdsLT_one hS hg hπ hne_ev
  refine ⟨hdom, ht_hier, ?_⟩
  simp_rw [(heq _).1, (heq _).2]
  exact ht_hier

end Papers.arxiv_2510_27104
