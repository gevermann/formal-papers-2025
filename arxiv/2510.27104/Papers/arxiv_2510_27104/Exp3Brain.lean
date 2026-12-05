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

public import Papers.arxiv_2510_27104.Exp2TrafficBrain

/-!
# Experiment 3: 2-AI (AI-LVO, AI-SDH) and 3-Disease (LVO, untriaged SAH, SDH) Brain Workflow

Formalization under standard Lean axioms of Experiment 3 (3-disease LVO/SAH/SDH brain workflow
with untriaged SAH in NCCT, §4.1.3 & §5.3) of Michelle Mastrianni, Rucha Deshpande, Frank W.
Samuelson, and Yee Lam Elim Thompson, *A Quantitative Framework to Predict Wait-Time Impacts Due to
AI-Triage Devices in a Multi-AI, Multi-Disease Workflow* (`arXiv:2510.27104v1`).

## Main declarations

- `exp3Workflow`, `exp3DefaultWorkflow`, `exp3LvoRocWorkflow`, `exp3SdhRocWorkflow`,
  `exp3LvoRoc`, `exp3SdhRoc`: Experiment 3 3-disease workflow constructors (`LVO > SAH > SDH` with
  untriaged SAH in NCCT, §4.1.3).
- `exp3_pos_params`, `exp3_sah_cond_routing`, `exp3_lvo_sdh_routing`, `exp3_lvo_sdh_eq_exp2`,
  `exp3_sah_waitDiff_formulas`: parameter positivity, exact SAH false-positive routing by AI-SDH
  ($1 - \mathrm{Sp}_{\mathrm{SDH}}$), LVO/SDH routing, invariance of LVO and SDH wait-time
  differences from Experiment 2 across all four regimes, and closed-form SAH wait-time formulas.
- `exp3_default_tradeoff`, `exp3_default_traffic_mono_and_diverge`: default trade-off
  ($\Delta W_{\mathrm{LVO}} < 0$, $\Delta W_{\mathrm{SDH}} < 0$, $\Delta W_{\mathrm{SAH}} > 0$
  across all $\rho \in (0, 1)$ and all four regimes), strict traffic-intensity monotonicity of
  LVO/SDH savings and SAH delay on $(0, 1)$, and $\rho \to 1^-$ divergence to $\mp\infty$
  (§5.3 line 366, Fig. 7 right).

## Source correspondence

Anchored to `main.tex` (`arXiv:2510.27104v1`):
- §4.1.3 (`\label{subsec:workflows}`, line 248): 2-AI, 3-disease workflow (`LVO > SAH > SDH`).
- §5.3 (lines 364–367, Fig. 7 right): SAH delay vs. LVO/SDH savings, accidental FP prioritization
  of SAH by AI-SDH, and traffic-intensity monotonicity and divergence.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2510_27104

/-! ### 1. Experiment 3 workflows, routing, and Experiment 2 invariance (§4.1.3, §5.3) -/

/-- Experiment 3 workflow (`0` = LVO in CTA with `(seLvo, spLvo)`, `1` = untriaged SAH in NCCT
with inactive `(0, 1)`, `2` = SDH in NCCT with `(seSdh, spSdh)`, ranked `LVO > SAH > SDH`,
§4.1.3 line 248). -/
noncomputable def exp3Workflow (seLvo spLvo seSdh spSdh : ℝ)
    (hseL : seLvo ∈ Set.Icc 0 1) (hspL : spLvo ∈ Set.Icc 0 1)
    (hseS : seSdh ∈ Set.Icc 0 1) (hspS : spSdh ∈ Set.Icc 0 1) :
    TriageWorkflow BrainGroup 3 where
  groupOf := ![.cta, .ncct, .ncct]
  groupProb := brainGroupProb
  isProbDist_groupProb := isProbDist_brainGroupProb
  prevalence := ![lvoPrev, sahPrev, sdhPrev]
  prevalence_nonneg j := by
    rw [lvoPrev_def, sahPrev_def, sdhPrev_def]
    fin_cases j <;> norm_num
  sum_prevalence_le_one _ S _ := by
    rw [lvoPrev_def, sahPrev_def, sdhPrev_def]
    have hsub : ∑ j ∈ S, (![125 / 1000, 53 / 1000, 21 / 100] : Fin 3 → ℝ) j ≤
        ∑ j : Fin 3, (![125 / 1000, 53 / 1000, 21 / 100] : Fin 3 → ℝ) j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun j _ _ ↦ by fin_cases j <;> norm_num
    exact hsub.trans (by norm_num [Fin.sum_univ_three])
  sens := ![seLvo, 0, seSdh]
  sens_mem_Icc i := by fin_cases i <;> [exact hseL; norm_num; exact hseS]
  spec := ![spLvo, 1, spSdh]
  spec_mem_Icc i := by fin_cases i <;> [exact hspL; norm_num; exact hspS]

/-- Default Experiment 3 workflow at OpenFDA average AI-LVO and AI-SDH operating points. -/
noncomputable def exp3DefaultWorkflow : TriageWorkflow BrainGroup 3 :=
  exp3Workflow fdaLvoSens fdaLvoSpec fdaSdhSens fdaSdhSpec
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc

theorem exp3DefaultWorkflow_eq :
    exp3DefaultWorkflow = exp3Workflow fdaLvoSens fdaLvoSpec fdaSdhSens fdaSdhSpec
      fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc := by rfl

/-- Experiment 3 workflow sweeping AI-LVO along its calibrated OpenFDA binormal ROC curve at
false-positive rate `u ∈ [0, 1]` while fixing AI-SDH at its default OpenFDA operating point. -/
noncomputable def exp3LvoRocWorkflow (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
    TriageWorkflow BrainGroup 3 :=
  exp3Workflow (lvoRocCurve u) (1 - u) fdaSdhSens fdaSdhSpec
    (lvoRocCurve_def u ▸ binormalRocCurve_mem_Icc lvoBinormalSep u)
    ⟨by linarith [hu.2], by linarith [hu.1]⟩ fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc

theorem exp3LvoRocWorkflow_eq (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
    exp3LvoRocWorkflow u hu =
      exp3Workflow (lvoRocCurve u) (1 - u) fdaSdhSens fdaSdhSpec
        (lvoRocCurve_def u ▸ binormalRocCurve_mem_Icc lvoBinormalSep u)
        ⟨by linarith [hu.2], by linarith [hu.1]⟩ fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc := by rfl

/-- Clamped AI-LVO ROC workflow in Experiment 3 agreeing with `exp3LvoRocWorkflow` on `[0, 1]`. -/
noncomputable def exp3LvoRoc (u : ℝ) : TriageWorkflow BrainGroup 3 :=
  exp3LvoRocWorkflow (max 0 (min 1 u)) ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 u)⟩

theorem exp3LvoRoc_eq {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    exp3LvoRoc u = exp3LvoRocWorkflow u hu := by
  have hcl : max 0 (min 1 u) = u := by
    rw [min_eq_right hu.2, max_eq_right hu.1]
  simp only [exp3LvoRoc, exp3LvoRocWorkflow, hcl]

/-- Experiment 3 workflow sweeping AI-SDH along its calibrated OpenFDA binormal ROC curve at
false-positive rate `u ∈ [0, 1]` while fixing AI-LVO at its default OpenFDA operating point
(§5.3 line 375, Fig. 9 right). -/
noncomputable def exp3SdhRocWorkflow (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
    TriageWorkflow BrainGroup 3 :=
  exp3Workflow fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc
    (sdhRocCurve_def u ▸ binormalRocCurve_mem_Icc sdhBinormalSep u)
    ⟨by linarith [hu.2], by linarith [hu.1]⟩

theorem exp3SdhRocWorkflow_eq (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
    exp3SdhRocWorkflow u hu =
      exp3Workflow fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
        fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc
        (sdhRocCurve_def u ▸ binormalRocCurve_mem_Icc sdhBinormalSep u)
        ⟨by linarith [hu.2], by linarith [hu.1]⟩ := by rfl

/-- Clamped AI-SDH ROC workflow in Experiment 3 agreeing with `exp3SdhRocWorkflow` on `[0, 1]`. -/
noncomputable def exp3SdhRoc (u : ℝ) : TriageWorkflow BrainGroup 3 :=
  exp3SdhRocWorkflow (max 0 (min 1 u)) ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 u)⟩

theorem exp3SdhRoc_eq {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    exp3SdhRoc u = exp3SdhRocWorkflow u hu := by
  have hcl : max 0 (min 1 u) = u := by
    rw [min_eq_right hu.2, max_eq_right hu.1]
  simp only [exp3SdhRoc, exp3SdhRocWorkflow, hcl]

/-- Positivity of image-group probabilities and within-group prevalences in `exp3Workflow`. -/
theorem exp3_pos_params (seLvo spLvo seSdh spSdh : ℝ)
    (hseL : seLvo ∈ Set.Icc 0 1) (hspL : spLvo ∈ Set.Icc 0 1)
    (hseS : seSdh ∈ Set.Icc 0 1) (hspS : spSdh ∈ Set.Icc 0 1) (j : Fin 3) :
    0 < (exp3Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS).groupProb
        ((exp3Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS).groupOf j) ∧
      0 < (exp3Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS).prevalence j := by
  fin_cases j
  · refine ⟨?_, ?_⟩
    · change 0 < brainGroupProb .cta; rw [brainGroupProb_cta]; norm_num
    · change 0 < lvoPrev; rw [lvoPrev_def]; norm_num
  · refine ⟨?_, ?_⟩
    · change 0 < brainGroupProb .ncct; rw [brainGroupProb_ncct]; norm_num
    · change 0 < sahPrev; rw [sahPrev_def]; norm_num
  · refine ⟨?_, ?_⟩
    · change 0 < brainGroupProb .ncct; rw [brainGroupProb_ncct]; norm_num
    · change 0 < sdhPrev; rw [sdhPrev_def]; norm_num

/-- Exact priority-class probabilities and conditional routing of untriaged SAH (`1`) in
Experiment 3 (§4.1.3 line 248, §5.3 line 377): AI-SDH (`2`) accidentally prioritizes SAH NCCT
scans with probability $1 - \mathrm{Sp}_{\mathrm{SDH}}$, while the remaining
$\mathrm{Sp}_{\mathrm{SDH}}$ fraction enters the AI-negative queue $a^-$. -/
theorem exp3_sah_cond_routing (seLvo spLvo seSdh spSdh : ℝ)
    (hseL : seLvo ∈ Set.Icc 0 1) (hspL : spLvo ∈ Set.Icc 0 1)
    (hseS : seSdh ∈ Set.Icc 0 1) (hspS : spSdh ∈ Set.Icc 0 1) :
    let W := exp3Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS
    W.triagePosProb 0 = (3 / 10) * ((1 / 8) * seLvo + (7 / 8) * (1 - spLvo)) ∧
      W.triagePosProb 1 = 0 ∧
      W.triagePosProb 2 = (7 / 10) * ((21 / 100) * seSdh + (79 / 100) * (1 - spSdh)) ∧
      (W.caseMeasure[|W.diseasedEvent 1]).real (W.triagePosEvent 0) = 0 ∧
      (W.caseMeasure[|W.diseasedEvent 1]).real (W.triagePosEvent 1) = 0 ∧
      (W.caseMeasure[|W.diseasedEvent 1]).real (W.triagePosEvent 2) = 1 - spSdh ∧
      (W.caseMeasure[|W.diseasedEvent 1]).real W.triageNegEvent = spSdh := by
  dsimp only
  set W := exp3Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS
  have hinact1 : W.IsInactiveAI 1 := by simp [W, exp3Workflow]
  have hp1 : W.triagePosProb 1 = 0 := W.triagePosProb_eq_zero_of_isInactiveAI hinact1
  have hgd_cta : W.groupDiseases .cta = {0} := by ext k; fin_cases k <;> simp [W, exp3Workflow]
  have hgd_ncct : W.groupDiseases .ncct = {1, 2} := by ext k; fin_cases k <;> simp [W, exp3Workflow]
  have hlt0 : (W.groupDiseases (W.groupOf 0)).filter (· < 0) = ∅ := by ext k; simp
  have hgt0 : (W.groupDiseases (W.groupOf 0)).filter (0 < ·) = ∅ := by
    change (W.groupDiseases .cta).filter (0 < ·) = ∅; rw [hgd_cta]; ext k; simp
  have hp0 : W.triagePosProb 0 = (3 / 10) * ((1 / 8) * seLvo + (7 / 8) * (1 - spLvo)) := by
    rw [W.triagePosProb_eq 0, hlt0, hgt0]
    change brainGroupProb .cta * (0 + 0 + lvoPrev * 1 * seLvo +
      (1 - ∑ j ∈ W.groupDiseases .cta, W.prevalence j) * 1 * (1 - spLvo)) = _
    rw [hgd_cta, Finset.sum_singleton]
    change brainGroupProb .cta * (0 + 0 + lvoPrev * 1 * seLvo +
      (1 - lvoPrev) * 1 * (1 - spLvo)) = _
    rw [brainGroupProb_cta, lvoPrev_def]; ring
  have hlt2 : (W.groupDiseases (W.groupOf 2)).filter (· < 2) = {1} := by
    change (W.groupDiseases .ncct).filter (· < 2) = {1}
    rw [hgd_ncct]; ext k; fin_cases k <;> simp
  have hgt2 : (W.groupDiseases (W.groupOf 2)).filter (2 < ·) = ∅ := by
    change (W.groupDiseases .ncct).filter (2 < ·) = ∅
    rw [hgd_ncct]; ext k; fin_cases k <;> simp
  have hf21 : (W.groupDiseases (W.groupOf 2)).filter (fun j ↦ j < 2 ∧ j ≠ 1) = ∅ := by
    change (W.groupDiseases .ncct).filter (fun j ↦ j < 2 ∧ j ≠ 1) = ∅
    rw [hgd_ncct]; ext k; fin_cases k <;> simp
  have hp2 : W.triagePosProb 2 = (7 / 10) * ((21 / 100) * seSdh + (79 / 100) * (1 - spSdh)) := by
    rw [W.triagePosProb_eq 2, hlt2, hgt2, Finset.sum_singleton, Finset.sum_empty, hf21,
      Finset.prod_empty, Finset.prod_singleton]
    change brainGroupProb .ncct * (sahPrev * ((1 - 0) * 1 * (1 - spSdh)) + 0 +
      sdhPrev * 1 * seSdh +
      (1 - ∑ j ∈ W.groupDiseases .ncct, W.prevalence j) * 1 * (1 - spSdh)) = _
    rw [hgd_ncct, Finset.sum_pair (by decide)]
    change brainGroupProb .ncct * (sahPrev * ((1 - 0) * 1 * (1 - spSdh)) + 0 +
      sdhPrev * 1 * seSdh + (1 - (sahPrev + sdhPrev)) * 1 * (1 - spSdh)) = _
    rw [brainGroupProb_ncct, sahPrev_def, sdhPrev_def]; ring
  obtain ⟨hg1, hπ1⟩ := exp3_pos_params seLvo spLvo seSdh spSdh hseL hspL hseS hspS 1
  have hc10 : (W.caseMeasure[|W.diseasedEvent 1]).real (W.triagePosEvent 0) = 0 :=
    W.cond_triagePos_diseased_of_ne_group (by simp [W, exp3Workflow])
  have hc11 : (W.caseMeasure[|W.diseasedEvent 1]).real (W.triagePosEvent 1) = 0 :=
    W.cond_triagePos_eq_zero_of_triagePosProb_eq_zero hp1 _
  have hc12 : (W.caseMeasure[|W.diseasedEvent 1]).real (W.triagePosEvent 2) = 1 - spSdh := by
    rw [W.cond_triagePos_diseased_of_gt (i := 2) (j := 1) rfl (by decide) hg1 hπ1, hf21,
      Finset.prod_empty]
    norm_num [W, exp3Workflow]
  have hc1n : (W.caseMeasure[|W.diseasedEvent 1]).real W.triageNegEvent = spSdh := by
    have her : (W.groupDiseases (W.groupOf 1)).erase 1 = {2} := by
      change (W.groupDiseases .ncct).erase 1 = {2}
      rw [hgd_ncct]; ext k; fin_cases k <;> simp
    rw [W.cond_triageNeg_diseased_eq hg1 hπ1, her, Finset.prod_singleton]
    norm_num [W, exp3Workflow]
  exact ⟨hp0, hp1, hp2, hc10, hc11, hc12, hc1n⟩

/-- Exact conditional priority-class routing of LVO (`0`) and SDH (`2`) in Experiment 3 (§4.1.3). -/
theorem exp3_lvo_sdh_routing (seLvo spLvo seSdh spSdh : ℝ)
    (hseL : seLvo ∈ Set.Icc 0 1) (hspL : spLvo ∈ Set.Icc 0 1)
    (hseS : seSdh ∈ Set.Icc 0 1) (hspS : spSdh ∈ Set.Icc 0 1) :
    let W := exp3Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS
    (W.caseMeasure[|W.diseasedEvent 0]).real (W.triagePosEvent 0) = seLvo ∧
      (W.caseMeasure[|W.diseasedEvent 0]).real (W.triagePosEvent 1) = 0 ∧
      (W.caseMeasure[|W.diseasedEvent 0]).real (W.triagePosEvent 2) = 0 ∧
      (W.caseMeasure[|W.diseasedEvent 0]).real W.triageNegEvent = 1 - seLvo ∧
      (W.caseMeasure[|W.diseasedEvent 2]).real (W.triagePosEvent 0) = 0 ∧
      (W.caseMeasure[|W.diseasedEvent 2]).real (W.triagePosEvent 1) = 0 ∧
      (W.caseMeasure[|W.diseasedEvent 2]).real (W.triagePosEvent 2) = seSdh ∧
      (W.caseMeasure[|W.diseasedEvent 2]).real W.triageNegEvent = 1 - seSdh := by
  dsimp only
  set W := exp3Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS
  obtain ⟨-, hp1, -⟩ := exp3_sah_cond_routing seLvo spLvo seSdh spSdh hseL hspL hseS hspS
  have hW : exp3Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS = W := rfl
  rw [hW] at hp1
  have hgd_cta : W.groupDiseases .cta = {0} := by ext k; fin_cases k <;> simp [W, exp3Workflow]
  have hgd_ncct : W.groupDiseases .ncct = {1, 2} := by ext k; fin_cases k <;> simp [W, exp3Workflow]
  obtain ⟨hg0, hπ0⟩ := exp3_pos_params seLvo spLvo seSdh spSdh hseL hspL hseS hspS 0
  obtain ⟨hg2, hπ2⟩ := exp3_pos_params seLvo spLvo seSdh spSdh hseL hspL hseS hspS 2
  have hlt0 : (W.groupDiseases (W.groupOf 0)).filter (· < 0) = ∅ := by ext k; simp
  have her0 : (W.groupDiseases (W.groupOf 0)).erase 0 = ∅ := by
    change (W.groupDiseases .cta).erase 0 = ∅; rw [hgd_cta]; simp
  have hlt2 : (W.groupDiseases (W.groupOf 2)).filter (· < 2) = {1} := by
    change (W.groupDiseases .ncct).filter (· < 2) = {1}
    rw [hgd_ncct]; ext k; fin_cases k <;> simp
  have her2 : (W.groupDiseases (W.groupOf 2)).erase 2 = {1} := by
    change (W.groupDiseases .ncct).erase 2 = {1}
    rw [hgd_ncct]; ext k; fin_cases k <;> simp
  refine ⟨?_, W.cond_triagePos_eq_zero_of_triagePosProb_eq_zero hp1 _,
    W.cond_triagePos_diseased_of_ne_group (by simp [W, exp3Workflow]), ?_,
    W.cond_triagePos_diseased_of_ne_group (by simp [W, exp3Workflow]),
    W.cond_triagePos_eq_zero_of_triagePosProb_eq_zero hp1 _, ?_, ?_⟩
  · rw [W.cond_triagePos_diseased_self hg0 hπ0, hlt0, Finset.prod_empty, mul_one]; rfl
  · rw [W.cond_triageNeg_diseased_eq hg0 hπ0, her0, Finset.prod_empty, mul_one]; rfl
  · rw [W.cond_triagePos_diseased_self hg2 hπ2, hlt2, Finset.prod_singleton]
    norm_num [W, exp3Workflow]
  · rw [W.cond_triageNeg_diseased_eq hg2 hπ2, her2, Finset.prod_singleton]
    norm_num [W, exp3Workflow]

/-- Invariance of LVO and SDH wait-time differences between Experiments 2 and 3 across all four
workflow regimes (§5.3 line 366): under uniform reading time `brainReadTime`, introducing untriaged
SAH into NCCT leaves preemptive and non-preemptive wait-time differences for LVO and SDH
unchanged. -/
theorem exp3_lvo_sdh_eq_exp2 (seLvo spLvo seSdh spSdh : ℝ)
    (hseL : seLvo ∈ Set.Icc 0 1) (hspL : spLvo ∈ Set.Icc 0 1)
    (hseS : seSdh ∈ Set.Icc 0 1) (hspS : spSdh ∈ Set.Icc 0 1)
    (hall2 : (exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS).allPosProb < 1)
    {lam : ℝ} (hlam : 0 < lam) (hρ : lam * brainReadTime < 1) :
    let W3 := exp3Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS
    let W2 := exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS
    W3.preempHierWaitDiff brainReadTime lam 0 = W2.preempHierWaitDiff brainReadTime lam 0 ∧
      W3.preempHierWaitDiff brainReadTime lam 2 = W2.preempHierWaitDiff brainReadTime lam 1 ∧
      W3.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 0 =
        W2.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 0 ∧
      W3.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 2 =
        W2.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 1 ∧
      W3.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 0 =
        W2.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 0 ∧
      W3.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 2 =
        W2.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 1 ∧
      W3.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 0 =
        W2.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 0 ∧
      W3.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 2 =
        W2.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 1 := by
  dsimp only
  set W3 := exp3Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS
  set W2 := exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS
  obtain ⟨hp30, hp31, hp32, -⟩ := exp3_sah_cond_routing seLvo spLvo seSdh spSdh hseL hspL hseS hspS
  obtain ⟨hc300, hc301, hc302, hc30n, hc320, hc321, hc322, hc32n⟩ :=
    exp3_lvo_sdh_routing seLvo spLvo seSdh spSdh hseL hspL hseS hspS
  obtain ⟨hp20_eq, hp21_eq, hc200, hc201, hc20n, hc210, hc211, hc21n⟩ :=
    exp2_probs_and_routing seLvo spLvo seSdh spSdh hseL hspL hseS hspS
  have hW3 : exp3Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS = W3 := rfl
  have hW2 : exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS = W2 := rfl
  rw [hW3] at hp30 hp31 hp32 hc300 hc301 hc302 hc30n hc320 hc321 hc322 hc32n
  rw [hW2] at hp20_eq hp21_eq hc200 hc201 hc20n hc210 hc211 hc21n
  have hp20 : W2.triagePosProb 0 = W3.triagePosProb 0 := hp20_eq.trans hp30.symm
  have hp21 : W2.triagePosProb 1 = W3.triagePosProb 2 := hp21_eq.trans hp32.symm
  have hall_eq : W3.allPosProb = W2.allPosProb := by
    rw [TriageWorkflow.allPosProb_def, TriageWorkflow.allPosProb_def, Fin.sum_univ_three,
      Fin.sum_univ_two, hp31, hp20, hp21, add_zero]
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hfifo3 := (W3.fifoMeanWait_const hS lam).2
  have hfifo2 := (W2.fifoMeanWait_const hS lam).2
  have hneg_eq : W3.preempHierNegWait brainReadTime lam =
      W2.preempHierNegWait brainReadTime lam := by
    rw [TriageWorkflow.preempHierNegWait_def, TriageWorkflow.preempHierNegWait_def, hall_eq]
  have hw0_eq : W3.preempHierPosWait brainReadTime lam 0 =
      W2.preempHierPosWait brainReadTime lam 0 := by
    have h3H : W3.triageSetPosProb (Finset.univ.filter (· < (0 : Fin 3))) = 0 := by
      rw [W3.triageSetPosProb_eq_sum]; simp
    have h2H : W2.triageSetPosProb (Finset.univ.filter (· < (0 : Fin 2))) = 0 := by
      rw [W2.triageSetPosProb_eq_sum]; simp
    have h3L : W3.triageSetPosProb (Finset.univ.filter (· ≤ (0 : Fin 3))) = W3.triagePosProb 0 := by
      have hf : Finset.univ.filter (· ≤ (0 : Fin 3)) = {0} := by ext k; fin_cases k <;> simp
      rw [W3.triageSetPosProb_eq_sum, hf, Finset.sum_singleton]
    have h2L : W2.triageSetPosProb (Finset.univ.filter (· ≤ (0 : Fin 2))) = W2.triagePosProb 0 := by
      have hf : Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} := by ext k; fin_cases k <;> simp
      rw [W2.triageSetPosProb_eq_sum, hf, Finset.sum_singleton]
    rw [TriageWorkflow.preempHierPosWait_def, TriageWorkflow.preempHierPosWait_def, h3H, h2H, h3L,
      h2L, hp20]
  have hw2_eq : W3.preempHierPosWait brainReadTime lam 2 =
      W2.preempHierPosWait brainReadTime lam 1 := by
    have h3H : W3.triageSetPosProb (Finset.univ.filter (· < (2 : Fin 3))) = W3.triagePosProb 0 := by
      have hf : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by ext k; fin_cases k <;> simp
      rw [W3.triageSetPosProb_eq_sum, hf, Finset.sum_pair (by decide), hp31, add_zero]
    have h2H : W2.triageSetPosProb (Finset.univ.filter (· < (1 : Fin 2))) = W2.triagePosProb 0 := by
      have hf : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by ext k; fin_cases k <;> simp
      rw [W2.triageSetPosProb_eq_sum, hf, Finset.sum_singleton]
    have h3L : W3.triageSetPosProb (Finset.univ.filter (· ≤ (2 : Fin 3))) = W3.allPosProb := by
      have hf : Finset.univ.filter (· ≤ (2 : Fin 3)) = Finset.univ := by
        ext k; fin_cases k <;> simp
      rw [W3.triageSetPosProb_eq_sum, hf, ← TriageWorkflow.allPosProb_def]
    have h2L : W2.triageSetPosProb (Finset.univ.filter (· ≤ (1 : Fin 2))) = W2.allPosProb := by
      have hf : Finset.univ.filter (· ≤ (1 : Fin 2)) = Finset.univ := by
        ext k; fin_cases k <;> simp
      rw [W2.triageSetPosProb_eq_sum, hf, ← TriageWorkflow.allPosProb_def]
    rw [TriageWorkflow.preempHierPosWait_def, TriageWorkflow.preempHierPosWait_def, h3H, h2H, h3L,
      h2L, hp20, hp21, hall_eq]
  have hall3 : W3.allPosProb < 1 := hall_eq ▸ hall2
  have hp_pos_eq :
      W3.preempPrioPosWait (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam =
        W2.preempPrioPosWait (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam := by
    rcases eq_or_lt_of_le W2.allPosProb_nonneg with h0 | hpos2
    · have h03 : W3.allPosProb = 0 := hall_eq.trans h0.symm
      have hpz3 : ∀ i : Fin 3, W3.triagePosProb i = 0 := fun i ↦
        le_antisymm (by
          have := Finset.single_le_sum (fun m _ ↦ W3.triagePosProb_nonneg m) (Finset.mem_univ i)
          rw [← TriageWorkflow.allPosProb_def, h03] at this; exact this) (W3.triagePosProb_nonneg i)
      have hpz2 : ∀ i : Fin 2, W2.triagePosProb i = 0 := fun i ↦
        le_antisymm (by
          have := Finset.single_le_sum (fun m _ ↦ W2.triagePosProb_nonneg m) (Finset.mem_univ i)
          rw [← TriageWorkflow.allPosProb_def, ← h0] at this; exact this)
          (W2.triagePosProb_nonneg i)
      simp [TriageWorkflow.preempPrioPosWait_def, TriageWorkflow.allPosTraffic_def,
        TriageWorkflow.classPosTraffic_def, TriageWorkflow.classPosArrRate_def, hpz3, hpz2]
    · rw [preempPrioPosWait_const W3 hS lam (hall_eq ▸ hpos2),
        preempPrioPosWait_const W2 hS lam hpos2, hall_eq]
  have hh0 : W3.preempHierWaitDiff brainReadTime lam 0 =
      W2.preempHierWaitDiff brainReadTime lam 0 := by
    simp [TriageWorkflow.preempHierWaitDiff_def, TriageWorkflow.preempHierDiseasedWait_def,
      W3.diseasedMeanWait_eq, W2.diseasedMeanWait_eq, Fin.sum_univ_three, Fin.sum_univ_two,
      hc300, hc301, hc302, hc30n, hc200, hc201, hc20n, hw0_eq, hneg_eq, hfifo3, hfifo2]
  have hh2 : W3.preempHierWaitDiff brainReadTime lam 2 =
      W2.preempHierWaitDiff brainReadTime lam 1 := by
    simp [TriageWorkflow.preempHierWaitDiff_def, TriageWorkflow.preempHierDiseasedWait_def,
      W3.diseasedMeanWait_eq, W2.diseasedMeanWait_eq, Fin.sum_univ_three, Fin.sum_univ_two,
      hc320, hc321, hc322, hc32n, hc210, hc211, hc21n, hw2_eq, hneg_eq, hfifo3, hfifo2]
  have hp0 : W3.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 0 =
      W2.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 0 := by
    simp [TriageWorkflow.preempPrioWaitDiff_def, TriageWorkflow.preempPrioDiseasedWait_def,
      W3.diseasedMeanWait_eq, W2.diseasedMeanWait_eq, Fin.sum_univ_three, Fin.sum_univ_two,
      hc300, hc301, hc302, hc30n, hc200, hc201, hc20n, hp_pos_eq,
      preempPrioNegWait_const W3 hS lam hall3, preempPrioNegWait_const W2 hS lam hall2,
      hneg_eq, hfifo3, hfifo2]
  have hp2 : W3.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 2 =
      W2.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 1 := by
    simp [TriageWorkflow.preempPrioWaitDiff_def, TriageWorkflow.preempPrioDiseasedWait_def,
      W3.diseasedMeanWait_eq, W2.diseasedMeanWait_eq, Fin.sum_univ_three, Fin.sum_univ_two,
      hc320, hc321, hc322, hc32n, hc210, hc211, hc21n, hp_pos_eq,
      preempPrioNegWait_const W3 hS lam hall3, preempPrioNegWait_const W2 hS lam hall2,
      hneg_eq, hfifo3, hfifo2]
  obtain ⟨hg30, hπ30⟩ := exp3_pos_params seLvo spLvo seSdh spSdh hseL hspL hseS hspS 0
  obtain ⟨hg32, hπ32⟩ := exp3_pos_params seLvo spLvo seSdh spSdh hseL hspL hseS hspS 2
  obtain ⟨hg20, hπ20⟩ := exp2_pos_params seLvo spLvo seSdh spSdh hseL hspL hseS hspS 0
  obtain ⟨hg21, hπ21⟩ := exp2_pos_params seLvo spLvo seSdh spSdh hseL hspL hseS hspS 1
  refine ⟨hh0, hh2, hp0, hp2, ?_, ?_, ?_, ?_⟩
  · rw [W3.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg30 hπ30,
      W2.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg20 hπ20, hh0]
  · rw [W3.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg32 hπ32,
      W2.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg21 hπ21, hh2]
  · rw [W3.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS hlam hρ hall3 hg30 hπ30,
      W2.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS hlam hρ hall2 hg20 hπ20, hp0]
  · rw [W3.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS hlam hρ hall3 hg32 hπ32,
      W2.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS hlam hρ hall2 hg21 hπ21, hp2]

private lemma sah_prio_alg (S pall u ρ : ℝ) (h1ρ : 1 - ρ ≠ 0) (h1pall : 1 - pall * ρ ≠ 0) :
    (S * (pall * ρ) / (1 - pall * ρ) - S * ρ / (1 - ρ)) * u +
      ((S * (pall * ρ) / (1 - pall * ρ) + S * ρ) / (1 - ρ) - S * ρ / (1 - ρ)) * (1 - u) =
      -(S * ρ * (u - pall)) / ((1 - pall * ρ) * (1 - ρ)) := by
  field_simp [h1ρ, h1pall]; ring

private lemma sah_hier_alg (S p₀ pall u ρ : ℝ) (h1ρ : 1 - ρ ≠ 0)
    (h1p0 : 1 - p₀ * ρ ≠ 0) (h1pall' : 1 - ρ * pall ≠ 0) :
    (S * (1 / ((1 - p₀ * ρ) * (1 - pall * ρ)) - 1) - S * ρ / (1 - ρ)) * u +
      ((S * (pall * ρ) / (1 - pall * ρ) + S * ρ) / (1 - ρ) - S * ρ / (1 - ρ)) * (1 - u) =
      S * ρ * (pall + u * (p₀ - 1) - p₀ * pall * ρ) /
        ((1 - p₀ * ρ) * (1 - pall * ρ) * (1 - ρ)) := by
  field_simp [h1ρ, h1p0, h1pall']; ring

/-- Exact closed-form Experiment 3 preemptive priority and hierarchical wait-time differences for
untriaged SAH (`1`). -/
theorem exp3_sah_waitDiff_formulas (seLvo spLvo seSdh spSdh : ℝ)
    (hseL : seLvo ∈ Set.Icc 0 1) (hspL : spLvo ∈ Set.Icc 0 1)
    (hseS : seSdh ∈ Set.Icc 0 1) (hspS : spSdh ∈ Set.Icc 0 1)
    (hp2_pos : 0 < (exp3Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS).triagePosProb 2)
    (hall : (exp3Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS).allPosProb < 1)
    {lam : ℝ} (hlam : 0 < lam) (hρ : lam * brainReadTime < 1) :
    let W := exp3Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS
    let p₀ := W.triagePosProb 0
    let pall := W.allPosProb
    let ρ := lam * brainReadTime
    W.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 1 =
        -(brainReadTime * ρ * ((1 - spSdh) - pall)) / ((1 - pall * ρ) * (1 - ρ)) ∧
      W.preempHierWaitDiff brainReadTime lam 1 =
        brainReadTime * ρ * (pall + (1 - spSdh) * (p₀ - 1) - p₀ * pall * ρ) /
          ((1 - p₀ * ρ) * (1 - pall * ρ) * (1 - ρ)) := by
  dsimp only
  set W := exp3Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS
  obtain ⟨hp0, hp1, hp2, hc10, hc11, hc12, hc1n⟩ :=
    exp3_sah_cond_routing seLvo spLvo seSdh spSdh hseL hspL hseS hspS
  have hW : exp3Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS = W := rfl
  rw [hW] at hp0 hp1 hp2 hc10 hc11 hc12 hc1n
  obtain ⟨hg1, hπ1⟩ := exp3_pos_params seLvo spLvo seSdh spSdh hseL hspL hseS hspS 1
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hfifo := (W.fifoMeanWait_const hS lam).2
  have hall_pos : 0 < W.allPosProb := by
    rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_three]
    linarith [W.triagePosProb_nonneg 0, W.triagePosProb_nonneg 1]
  have hprio_pos := preempPrioPosWait_const W hS lam hall_pos
  have hprio_neg := preempPrioNegWait_const W hS lam hall
  have hH2 : W.triageSetPosProb (Finset.univ.filter (· < (2 : Fin 3))) = W.triagePosProb 0 := by
    have hf : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by ext k; fin_cases k <;> simp
    rw [W.triageSetPosProb_eq_sum, hf, Finset.sum_pair (by decide), hp1, add_zero]
  have hL2 : W.triageSetPosProb (Finset.univ.filter (· ≤ (2 : Fin 3))) = W.allPosProb := by
    have hf : Finset.univ.filter (· ≤ (2 : Fin 3)) = Finset.univ := by ext k; fin_cases k <;> simp
    rw [W.triageSetPosProb_eq_sum, hf, ← TriageWorkflow.allPosProb_def]
  have hw2 := W.preempHierPosWait_eq_closed hS hlam hρ hp2_pos
  dsimp only at hw2
  rw [hH2, hL2] at hw2
  have h1ρ : 1 - lam * brainReadTime ≠ 0 := by linarith
  have h1p0 : 1 - W.triagePosProb 0 * (lam * brainReadTime) ≠ 0 := by
    have hp0_le : W.triagePosProb 0 ≤ W.allPosProb := by
      rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_three]
      linarith [W.triagePosProb_nonneg 1, W.triagePosProb_nonneg 2]
    have hρpos : 0 < lam * brainReadTime := mul_pos hlam hS
    nlinarith
  have h1pall : 1 - W.allPosProb * (lam * brainReadTime) ≠ 0 := by
    have hρpos : 0 < lam * brainReadTime := mul_pos hlam hS
    nlinarith
  have h1pall' : 1 - (lam * brainReadTime) * W.allPosProb ≠ 0 := by nlinarith
  have h1_sub : spSdh = 1 - (1 - spSdh) := by ring
  constructor
  · rw [TriageWorkflow.preempPrioWaitDiff_def, TriageWorkflow.preempPrioDiseasedWait_def,
      W.diseasedMeanWait_sub_const _ _ _ hg1 hπ1, Fin.sum_univ_three, hc10, hc11, hc12, hc1n]
    simp only [mul_zero, zero_add]
    rw [hprio_pos, hprio_neg, TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def, hfifo]
    nth_rw 2 [h1_sub]
    exact sah_prio_alg brainReadTime W.allPosProb (1 - spSdh) (lam * brainReadTime) h1ρ h1pall
  · rw [TriageWorkflow.preempHierWaitDiff_def, TriageWorkflow.preempHierDiseasedWait_def,
      W.diseasedMeanWait_sub_const _ _ _ hg1 hπ1, Fin.sum_univ_three, hc10, hc11, hc12, hc1n]
    simp only [mul_zero, zero_add]
    rw [hw2, TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def, hfifo]
    nth_rw 2 [h1_sub]
    exact sah_hier_alg brainReadTime (W.triagePosProb 0) W.allPosProb (1 - spSdh)
      (lam * brainReadTime) h1ρ h1p0 h1pall'

/-! ### 2. Experiment 3 default trade-off and traffic-intensity monotonicity (§5.3 line 366) -/

/-- Experiment 3 default trade-off theorem (§5.3 line 366, Fig. 7 right): at the OpenFDA average
AI-LVO and AI-SDH operating points, LVO (`0`) and SDH (`2`) achieve strict wait-time savings
($\Delta W < 0$) while untriaged SAH (`1`) incurs strict wait-time delay ($\Delta W > 0$) across
all arrival rates $\lambda > 0$ with $\rho = 30 \lambda < 1$, under all four workflow regimes. -/
theorem exp3_default_tradeoff {lam : ℝ} (hlam : 0 < lam) (hρ : lam * brainReadTime < 1) :
    exp3DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 0 <
        0 ∧
      0 < exp3DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 1 ∧
      exp3DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 2 <
        0 ∧
      exp3DefaultWorkflow.preempHierWaitDiff brainReadTime lam 0 < 0 ∧
      0 < exp3DefaultWorkflow.preempHierWaitDiff brainReadTime lam 1 ∧
      exp3DefaultWorkflow.preempHierWaitDiff brainReadTime lam 2 < 0 ∧
      exp3DefaultWorkflow.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 0 < 0 ∧
      0 < exp3DefaultWorkflow.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 1 ∧
      exp3DefaultWorkflow.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 2 < 0 ∧
      exp3DefaultWorkflow.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 0 < 0 ∧
      0 < exp3DefaultWorkflow.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 1 ∧
      exp3DefaultWorkflow.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 2 < 0 := by
  obtain ⟨hp0, hp1, hp2, -⟩ := exp3_sah_cond_routing fdaLvoSens fdaLvoSpec fdaSdhSens fdaSdhSpec
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc
  rw [← exp3DefaultWorkflow_eq] at hp0 hp1 hp2
  have hp0_val : exp3DefaultWorkflow.triagePosProb 0 = 228525 / 4000000 := by
    rw [hp0, fdaLvoSens_def, fdaLvoSpec_def]; norm_num
  have hp2_val : exp3DefaultWorkflow.triagePosProb 2 = 347907 / 2000000 := by
    rw [hp2, fdaSdhSens_def, fdaSdhSpec_def]; norm_num
  have hall3_val : exp3DefaultWorkflow.allPosProb = 924339 / 4000000 := by
    rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_three, hp0_val, hp1, hp2_val]; norm_num
  have hall3_lt1 : exp3DefaultWorkflow.allPosProb < 1 := by rw [hall3_val]; norm_num
  have hall2_lt1 : exp2DefaultWorkflow.allPosProb < 1 := by
    rw [exp2Default_probs.2.2.2.2.2]; norm_num
  obtain ⟨heq_h0, heq_h2, heq_p0, heq_p2, heq_nph0, heq_nph2, heq_npp0, heq_npp2⟩ :=
    exp3_lvo_sdh_eq_exp2 fdaLvoSens fdaLvoSpec fdaSdhSens fdaSdhSpec
      fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc
      (exp2DefaultWorkflow_eq ▸ hall2_lt1) hlam hρ
  rw [← exp2DefaultWorkflow_eq] at heq_h0 heq_h2 heq_p0 heq_p2 heq_nph0 heq_nph2 heq_npp0 heq_npp2
  rw [← exp3DefaultWorkflow_eq] at heq_h0 heq_h2 heq_p0 heq_p2 heq_nph0 heq_nph2 heq_npp0 heq_npp2
  obtain ⟨hpp2_0, hpp2_1, hph2_0, hph2_1, hnpp2_0, hnpp2_1, hnph2_0, hnph2_1⟩ :=
    exp2_default_both_save hlam hρ
  obtain ⟨hsah_p, hsah_h⟩ := exp3_sah_waitDiff_formulas fdaLvoSens fdaLvoSpec fdaSdhSens fdaSdhSpec
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc
    (by rw [← exp3DefaultWorkflow_eq, hp2_val]; norm_num)
    (exp3DefaultWorkflow_eq ▸ hall3_lt1) hlam hρ
  rw [← exp3DefaultWorkflow_eq] at hsah_p hsah_h
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hρpos : 0 < lam * brainReadTime := mul_pos hlam hS
  have h1ρ : 0 < 1 - lam * brainReadTime := by linarith
  have h1p0 : 0 < 1 - exp3DefaultWorkflow.triagePosProb 0 * (lam * brainReadTime) := by
    rw [hp0_val]; linarith
  have h1pall : 0 < 1 - exp3DefaultWorkflow.allPosProb * (lam * brainReadTime) := by
    rw [hall3_val]; linarith
  have hp_sah : 0 < exp3DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) lam 1 := by
    rw [hsah_p]
    refine div_pos ?_ (mul_pos h1pall h1ρ)
    rw [hall3_val]
    have hlin : 0 < (924339 / 4000000 : ℝ) - (1 - fdaSdhSpec) := by
      rw [fdaSdhSpec_def]; norm_num
    have hmul := mul_pos (mul_pos hS hρpos) hlin
    linarith
  have hh_sah : 0 < exp3DefaultWorkflow.preempHierWaitDiff brainReadTime lam 1 := by
    rw [hsah_h]
    refine div_pos ?_ (mul_pos (mul_pos h1p0 h1pall) h1ρ)
    rw [hp0_val, hall3_val]
    have hlin : 0 < (924339 / 4000000 : ℝ) + (1 - fdaSdhSpec) * (228525 / 4000000 - 1) -
        (228525 / 4000000) * (924339 / 4000000) * (lam * brainReadTime) := by
      rw [fdaSdhSpec_def]; linarith
    exact mul_pos (mul_pos hS hρpos) hlin
  obtain ⟨hg1, hπ1⟩ := exp3_pos_params fdaLvoSens fdaLvoSpec fdaSdhSens fdaSdhSpec
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc 1
  rw [exp3DefaultWorkflow.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS hlam hρ hall3_lt1
      hg1 hπ1,
    exp3DefaultWorkflow.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg1 hπ1]
  exact ⟨heq_p0.trans_lt hpp2_0, hp_sah, heq_p2.trans_lt hpp2_1,
    heq_h0.trans_lt hph2_0, hh_sah, heq_h2.trans_lt hph2_1,
    heq_npp0.trans_lt hnpp2_0, mul_pos hρpos hp_sah, heq_npp2.trans_lt hnpp2_1,
    heq_nph0.trans_lt hnph2_0, mul_pos hρpos hh_sah, heq_nph2.trans_lt hnph2_1⟩

/-- Experiment 3 default-point traffic-intensity monotonicity and divergence (§5.3 line 366,
Fig. 7 right): at OpenFDA average AI-LVO and AI-SDH operating points, LVO (`0`) and SDH (`2`)
wait-time savings ($-\Delta W$) strictly increase and diverge to $-\infty$ as $\rho \to 1^-$,
while untriaged SAH (`1`) wait-time delay ($\Delta W_{\mathrm{SAH}}$) strictly increases on
`(0, 1)` and diverges to $+\infty$ as $\rho \to 1^-$ across all four workflow regimes. -/
theorem exp3_default_traffic_mono_and_diverge :
    StrictAntiOn (fun ρ ↦
        exp3DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime)
          (fun _ ↦ brainReadTime) (ρ / brainReadTime) 0) (Set.Ioo 0 1) ∧
      StrictMonoOn (fun ρ ↦
        exp3DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime)
          (fun _ ↦ brainReadTime) (ρ / brainReadTime) 1) (Set.Ioo 0 1) ∧
      StrictAntiOn (fun ρ ↦
        exp3DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime)
          (fun _ ↦ brainReadTime) (ρ / brainReadTime) 2) (Set.Ioo 0 1) ∧
      StrictAntiOn (fun ρ ↦
        exp3DefaultWorkflow.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 0)
        (Set.Ioo 0 1) ∧
      StrictMonoOn (fun ρ ↦
        exp3DefaultWorkflow.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 1)
        (Set.Ioo 0 1) ∧
      StrictAntiOn (fun ρ ↦
        exp3DefaultWorkflow.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 2)
        (Set.Ioo 0 1) ∧
      StrictAntiOn (fun ρ ↦
        exp3DefaultWorkflow.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime)
          (fun _ ↦ brainReadTime) (ρ / brainReadTime) 0) (Set.Ioo 0 1) ∧
      StrictMonoOn (fun ρ ↦
        exp3DefaultWorkflow.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime)
          (fun _ ↦ brainReadTime) (ρ / brainReadTime) 1) (Set.Ioo 0 1) ∧
      StrictAntiOn (fun ρ ↦
        exp3DefaultWorkflow.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime)
          (fun _ ↦ brainReadTime) (ρ / brainReadTime) 2) (Set.Ioo 0 1) ∧
      StrictAntiOn (fun ρ ↦
        exp3DefaultWorkflow.nonPreempHierWaitDiff (fun _ ↦ brainReadTime)
          (fun _ ↦ brainReadTime) (ρ / brainReadTime) 0) (Set.Ioo 0 1) ∧
      StrictMonoOn (fun ρ ↦
        exp3DefaultWorkflow.nonPreempHierWaitDiff (fun _ ↦ brainReadTime)
          (fun _ ↦ brainReadTime) (ρ / brainReadTime) 1) (Set.Ioo 0 1) ∧
      StrictAntiOn (fun ρ ↦
        exp3DefaultWorkflow.nonPreempHierWaitDiff (fun _ ↦ brainReadTime)
          (fun _ ↦ brainReadTime) (ρ / brainReadTime) 2) (Set.Ioo 0 1) ∧
      Tendsto (fun ρ ↦ exp3DefaultWorkflow.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 0)
        (𝓝[<] 1) atBot ∧
      Tendsto (fun ρ ↦ exp3DefaultWorkflow.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 1)
        (𝓝[<] 1) atTop ∧
      Tendsto (fun ρ ↦ exp3DefaultWorkflow.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 2)
        (𝓝[<] 1) atBot := by
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hall2_lt1 : exp2DefaultWorkflow.allPosProb < 1 := by
    rw [exp2Default_probs.2.2.2.2.2]; norm_num
  have heq_all : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      exp3DefaultWorkflow.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 0 =
        exp2DefaultWorkflow.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 0 ∧
      exp3DefaultWorkflow.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 2 =
        exp2DefaultWorkflow.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 1 ∧
      exp3DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          (ρ / brainReadTime) 0 =
        exp2DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          (ρ / brainReadTime) 0 ∧
      exp3DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          (ρ / brainReadTime) 2 =
        exp2DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          (ρ / brainReadTime) 1 ∧
      exp3DefaultWorkflow.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          (ρ / brainReadTime) 0 =
        exp2DefaultWorkflow.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          (ρ / brainReadTime) 0 ∧
      exp3DefaultWorkflow.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          (ρ / brainReadTime) 2 =
        exp2DefaultWorkflow.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          (ρ / brainReadTime) 1 ∧
      exp3DefaultWorkflow.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          (ρ / brainReadTime) 0 =
        exp2DefaultWorkflow.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          (ρ / brainReadTime) 0 ∧
      exp3DefaultWorkflow.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          (ρ / brainReadTime) 2 =
        exp2DefaultWorkflow.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          (ρ / brainReadTime) 1 := by
    intro ρ hρ
    have hlam : 0 < ρ / brainReadTime := div_pos hρ.1 hS
    have hmul : (ρ / brainReadTime) * brainReadTime < 1 := by
      rw [div_mul_cancel₀ ρ hS.ne']; exact hρ.2
    simpa only [← exp2DefaultWorkflow_eq, ← exp3DefaultWorkflow_eq] using
      exp3_lvo_sdh_eq_exp2 fdaLvoSens fdaLvoSpec fdaSdhSens fdaSdhSpec
        fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc
        (exp2DefaultWorkflow_eq ▸ hall2_lt1) hlam hmul
  obtain ⟨hpp2_0, hpp2_1, hph2_0, hph2_1, hnpp2_0, hnpp2_1, hnph2_0, hnph2_1, hbot2_0, hbot2_1⟩ :=
    exp2_default_traffic_mono_and_diverge
  obtain ⟨hp0, hp1, hp2, -⟩ := exp3_sah_cond_routing fdaLvoSens fdaLvoSpec fdaSdhSens fdaSdhSpec
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc
  rw [← exp3DefaultWorkflow_eq] at hp0 hp1 hp2
  have hp0_val : exp3DefaultWorkflow.triagePosProb 0 = 228525 / 4000000 := by
    rw [hp0, fdaLvoSens_def, fdaLvoSpec_def]; norm_num
  have hp2_val : exp3DefaultWorkflow.triagePosProb 2 = 347907 / 2000000 := by
    rw [hp2, fdaSdhSens_def, fdaSdhSpec_def]; norm_num
  have hall3_val : exp3DefaultWorkflow.allPosProb = 924339 / 4000000 := by
    rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_three, hp0_val, hp1, hp2_val]; norm_num
  have hall3_lt1 : exp3DefaultWorkflow.allPosProb < 1 := by rw [hall3_val]; norm_num
  have hsah_forms : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      exp3DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          (ρ / brainReadTime) 1 =
        (brainReadTime * (924339 / 4000000 - (1 - fdaSdhSpec))) *
          (ρ / ((1 - (924339 / 4000000) * ρ) * (1 - ρ))) ∧
      exp3DefaultWorkflow.preempHierWaitDiff brainReadTime (ρ / brainReadTime) 1 =
        brainReadTime *
          (((270621237 / 1600000000 - (8449382799 / 640000000000) * ρ) /
              (1 - (924339 / 4000000) * ρ)) *
            (1 / (1 - (228525 / 4000000) * ρ)) * (ρ / (1 - ρ))) := by
    intro ρ hρ
    have hlam : 0 < ρ / brainReadTime := div_pos hρ.1 hS
    have hmul : (ρ / brainReadTime) * brainReadTime = ρ := div_mul_cancel₀ ρ hS.ne'
    obtain ⟨hs_p, hs_h⟩ := exp3_sah_waitDiff_formulas fdaLvoSens fdaLvoSpec fdaSdhSens fdaSdhSpec
      fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc
      (by rw [← exp3DefaultWorkflow_eq, hp2_val]; norm_num)
      (exp3DefaultWorkflow_eq ▸ hall3_lt1) hlam (hmul.trans_lt hρ.2)
    change exp3DefaultWorkflow.preempPrioWaitDiff _ _ _ 1 = _ at hs_p
    change exp3DefaultWorkflow.preempHierWaitDiff _ _ 1 = _ at hs_h
    rw [← exp3DefaultWorkflow_eq, hmul, hall3_val] at hs_p
    rw [← exp3DefaultWorkflow_eq, hmul, hp0_val, hall3_val] at hs_h
    refine ⟨by rw [hs_p]; ring, ?_⟩
    rw [hs_h, fdaSdhSpec_def]
    have h1a : 1 - (924339 / 4000000 : ℝ) * ρ ≠ 0 := by nlinarith [hρ.1, hρ.2]
    have h1b : 1 - (228525 / 4000000 : ℝ) * ρ ≠ 0 := by nlinarith [hρ.1, hρ.2]
    have h1c : 1 - ρ ≠ 0 := by linarith [hρ.2]
    field_simp [h1a, h1b, h1c]
    ring
  have hpp_sah : StrictMonoOn (fun ρ ↦ exp3DefaultWorkflow.preempPrioWaitDiff
      (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) (ρ / brainReadTime) 1) (Set.Ioo 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    rw [(hsah_forms r₁ hr₁).1, (hsah_forms r₂ hr₂).1]
    have hc : 0 < brainReadTime * (924339 / 4000000 - (1 - fdaSdhSpec)) := by
      rw [brainReadTime_def, fdaSdhSpec_def]; norm_num
    have hd1 : 0 < (1 - (924339 / 4000000 : ℝ) * r₁) * (1 - r₁) := by nlinarith [hr₁.1, hr₁.2]
    have hd2 : 0 < (1 - (924339 / 4000000 : ℝ) * r₂) * (1 - r₂) := by nlinarith [hr₂.1, hr₂.2]
    have hf : r₁ / ((1 - (924339 / 4000000 : ℝ) * r₁) * (1 - r₁)) <
        r₂ / ((1 - (924339 / 4000000 : ℝ) * r₂) * (1 - r₂)) := by
      rw [div_lt_div_iff₀ hd1 hd2]
      have hpos : 0 < (r₂ - r₁) * (1 - (924339 / 4000000 : ℝ) * r₁ * r₂) :=
        mul_pos (sub_pos.mpr hlt) (by nlinarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2])
      linarith [show r₂ * ((1 - (924339 / 4000000 : ℝ) * r₁) * (1 - r₁)) -
          r₁ * ((1 - (924339 / 4000000 : ℝ) * r₂) * (1 - r₂)) =
        (r₂ - r₁) * (1 - (924339 / 4000000 : ℝ) * r₁ * r₂) by ring]
    exact mul_lt_mul_of_pos_left hf hc
  have hph_sah : StrictMonoOn (fun ρ ↦ exp3DefaultWorkflow.preempHierWaitDiff brainReadTime
      (ρ / brainReadTime) 1) (Set.Ioo 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    rw [(hsah_forms r₁ hr₁).2, (hsah_forms r₂ hr₂).2]
    have hf1_pos : 0 < (270621237 / 1600000000 - (8449382799 / 640000000000 : ℝ) * r₁) /
        (1 - (924339 / 4000000) * r₁) :=
      div_pos (by linarith [hr₁.2]) (by linarith [hr₁.2])
    have hf1_lt : (270621237 / 1600000000 - (8449382799 / 640000000000 : ℝ) * r₁) /
          (1 - (924339 / 4000000) * r₁) <
        (270621237 / 1600000000 - (8449382799 / 640000000000 : ℝ) * r₂) /
          (1 - (924339 / 4000000) * r₂) := by
      rw [div_lt_div_iff₀ (by linarith [hr₁.2]) (by linarith [hr₂.2])]
      nlinarith [hlt]
    have hf2_pos : (0 : ℝ) < 1 / (1 - (228525 / 4000000) * r₁) :=
      div_pos zero_lt_one (by linarith [hr₁.2])
    have hf2_lt : (1 : ℝ) / (1 - (228525 / 4000000) * r₁) <
        1 / (1 - (228525 / 4000000) * r₂) :=
      one_div_lt_one_div_of_lt (by linarith [hr₂.2]) (by nlinarith [hlt])
    have hf3_pos : (0 : ℝ) < r₁ / (1 - r₁) := div_pos hr₁.1 (sub_pos.mpr hr₁.2)
    have hf3_lt : r₁ / (1 - r₁) < r₂ / (1 - r₂) := by
      rw [div_lt_div_iff₀ (sub_pos.mpr hr₁.2) (sub_pos.mpr hr₂.2)]
      nlinarith [hlt]
    have hf12_pos : 0 < ((270621237 / 1600000000 - (8449382799 / 640000000000 : ℝ) * r₂) /
          (1 - (924339 / 4000000) * r₂)) * (1 / (1 - (228525 / 4000000) * r₁)) :=
      mul_pos (hf1_pos.trans hf1_lt) hf2_pos
    have hf12_lt : ((270621237 / 1600000000 - (8449382799 / 640000000000 : ℝ) * r₁) /
          (1 - (924339 / 4000000) * r₁)) * (1 / (1 - (228525 / 4000000) * r₁)) <
        ((270621237 / 1600000000 - (8449382799 / 640000000000 : ℝ) * r₂) /
          (1 - (924339 / 4000000) * r₂)) * (1 / (1 - (228525 / 4000000) * r₂)) :=
      mul_lt_mul'' hf1_lt hf2_lt hf1_pos.le hf2_pos.le
    exact mul_lt_mul_of_pos_left
      (mul_lt_mul'' hf12_lt hf3_lt (mul_pos hf1_pos hf2_pos).le hf3_pos.le) hS
  obtain ⟨hg1, hπ1⟩ := exp3_pos_params fdaLvoSens fdaLvoSpec fdaSdhSens fdaSdhSpec
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc 1
  have hnpp_sah : StrictMonoOn (fun ρ ↦ exp3DefaultWorkflow.nonPreempPrioWaitDiff
      (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) (ρ / brainReadTime) 1) (Set.Ioo 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    have h1 := exp3DefaultWorkflow.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS
      (div_pos hr₁.1 hS) ((div_mul_cancel₀ r₁ hS.ne').trans_lt hr₁.2) hall3_lt1 hg1 hπ1
    have h2 := exp3DefaultWorkflow.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS
      (div_pos hr₂.1 hS) ((div_mul_cancel₀ r₂ hS.ne').trans_lt hr₂.2) hall3_lt1 hg1 hπ1
    rw [div_mul_cancel₀ _ hS.ne'] at h1 h2; rw [h1, h2]
    have hp_pos := (exp3_default_tradeoff (div_pos hr₁.1 hS)
      ((div_mul_cancel₀ r₁ hS.ne').trans_lt hr₁.2)).2.1
    exact mul_lt_mul'' hlt (hpp_sah hr₁ hr₂ hlt) hr₁.1.le hp_pos.le
  have hnph_sah : StrictMonoOn (fun ρ ↦ exp3DefaultWorkflow.nonPreempHierWaitDiff
      (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) (ρ / brainReadTime) 1) (Set.Ioo 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    have h1 := exp3DefaultWorkflow.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS
      (div_pos hr₁.1 hS) ((div_mul_cancel₀ r₁ hS.ne').trans_lt hr₁.2) hg1 hπ1
    have h2 := exp3DefaultWorkflow.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS
      (div_pos hr₂.1 hS) ((div_mul_cancel₀ r₂ hS.ne').trans_lt hr₂.2) hg1 hπ1
    rw [div_mul_cancel₀ _ hS.ne'] at h1 h2; rw [h1, h2]
    have hp_pos := (exp3_default_tradeoff (div_pos hr₁.1 hS)
      ((div_mul_cancel₀ r₁ hS.ne').trans_lt hr₁.2)).2.2.2.2.1
    exact mul_lt_mul'' hlt (hph_sah hr₁ hr₂ hlt) hr₁.1.le hp_pos.le
  have ht_inv : Tendsto (fun ρ : ℝ ↦ (1 - ρ)⁻¹) (𝓝[<] 1) atTop := by
    have hsub : Tendsto (fun ρ : ℝ ↦ 1 - ρ) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have h : ContinuousAt (fun ρ : ℝ ↦ 1 - ρ) 1 := continuousAt_const.sub continuousAt_id
        simpa using h.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with ρ hρ; exact sub_pos.mpr hρ⟩
    exact tendsto_inv_nhdsGT_zero.comp hsub
  have ht_sah : Tendsto (fun ρ ↦ exp3DefaultWorkflow.preempHierWaitDiff brainReadTime
      (ρ / brainReadTime) 1) (𝓝[<] 1) atTop := by
    have ht_lin : Tendsto (fun ρ : ℝ ↦
        brainReadTime * ρ * (270621237 / 1600000000 - (8449382799 / 640000000000 : ℝ) * ρ) /
          ((1 - (228525 / 4000000 : ℝ) * ρ) * (1 - (924339 / 4000000 : ℝ) * ρ)))
        (𝓝[<] 1)
        (𝓝 (brainReadTime * (270621237 / 1600000000 - 8449382799 / 640000000000) /
          ((1 - 228525 / 4000000) * (1 - 924339 / 4000000)))) := by
      have hden_ne : (1 - (228525 / 4000000 : ℝ) * 1) * (1 - (924339 / 4000000 : ℝ) * 1) ≠ 0 := by
        norm_num
      have hcont : ContinuousAt (fun ρ : ℝ ↦
          brainReadTime * ρ * (270621237 / 1600000000 - (8449382799 / 640000000000 : ℝ) * ρ) /
            ((1 - (228525 / 4000000 : ℝ) * ρ) * (1 - (924339 / 4000000 : ℝ) * ρ))) 1 := by
        fun_prop (disch := assumption)
      simpa only [mul_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_pos : 0 < brainReadTime * (270621237 / 1600000000 - 8449382799 / 640000000000) /
        ((1 - 228525 / 4000000) * (1 - 924339 / 4000000)) := by
      rw [brainReadTime_def]; norm_num
    refine (ht_lin.pos_mul_atTop hlim_pos ht_inv).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    rw [(hsah_forms ρ hρ).2]
    have h1a : 1 - (924339 / 4000000 : ℝ) * ρ ≠ 0 := by linarith [hρ.2]
    have h1b : 1 - (228525 / 4000000 : ℝ) * ρ ≠ 0 := by linarith [hρ.2]
    have h1c : 1 - ρ ≠ 0 := by linarith [hρ.2]
    field_simp [h1a, h1b, h1c]
  refine ⟨fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_, hpp_sah, fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_,
    fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_, hph_sah, fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_,
    fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_, hnpp_sah, fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_,
    fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_, hnph_sah, fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_, ?_, ht_sah, ?_⟩
  · dsimp only; rw [(heq_all r₁ hr₁).2.2.1, (heq_all r₂ hr₂).2.2.1]; exact hpp2_0 hr₁ hr₂ hlt
  · dsimp only; rw [(heq_all r₁ hr₁).2.2.2.1, (heq_all r₂ hr₂).2.2.2.1]; exact hpp2_1 hr₁ hr₂ hlt
  · dsimp only; rw [(heq_all r₁ hr₁).1, (heq_all r₂ hr₂).1]; exact hph2_0 hr₁ hr₂ hlt
  · dsimp only; rw [(heq_all r₁ hr₁).2.1, (heq_all r₂ hr₂).2.1]; exact hph2_1 hr₁ hr₂ hlt
  · dsimp only
    rw [(heq_all r₁ hr₁).2.2.2.2.2.2.1, (heq_all r₂ hr₂).2.2.2.2.2.2.1]
    exact hnpp2_0 hr₁ hr₂ hlt
  · dsimp only
    rw [(heq_all r₁ hr₁).2.2.2.2.2.2.2, (heq_all r₂ hr₂).2.2.2.2.2.2.2]
    exact hnpp2_1 hr₁ hr₂ hlt
  · dsimp only; rw [(heq_all r₁ hr₁).2.2.2.2.1, (heq_all r₂ hr₂).2.2.2.2.1]
    exact hnph2_0 hr₁ hr₂ hlt
  · dsimp only; rw [(heq_all r₁ hr₁).2.2.2.2.2.1, (heq_all r₂ hr₂).2.2.2.2.2.1]
    exact hnph2_1 hr₁ hr₂ hlt
  · refine hbot2_0.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    exact (heq_all ρ hρ).1.symm
  · refine hbot2_1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    exact (heq_all ρ hρ).2.1.symm

end Papers.arxiv_2510_27104
