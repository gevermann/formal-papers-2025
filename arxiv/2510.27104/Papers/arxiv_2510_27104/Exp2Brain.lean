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
# Experiment 2: 2-AI (AI-LVO, AI-SDH) and 2-Disease (LVO, SDH) Brain Workflow (§4.1.2, §5.2)

Formalization under standard Lean axioms of Experiment 2 (2-AI LVO + SDH across CTA and NCCT
brain scans, §4.1.2 & §5.2) of Michelle Mastrianni, Rucha Deshpande, Frank W. Samuelson, and Yee
Lam Elim Thompson, *A Quantitative Framework to Predict Wait-Time Impacts Due to AI-Triage Devices
in a Multi-AI, Multi-Disease Workflow* (`arXiv:2510.27104v1`).

## Main declarations

- `exp2Workflow`, `exp2DefaultWorkflow`, `exp2LvoRocWorkflow`, `exp2SdhRocWorkflow`,
  `exp2LvoRoc`, `exp2SdhRoc`: Experiment 2 workflow constructors, default OpenFDA instantiation,
  and clamped binormal ROC parameterizations.
- `exp2_probs_and_routing`, `exp2Default_probs`: priority-class probabilities and conditional
  disease routing (§4.1.2).
- `exp2_preemp_waitDiff_formulas`, `exp2_hier_vs_prio_tradeoff`, `exp2_default_both_save`:
  closed-form preemptive wait-time differences, strict hierarchical-vs-priority trade-off, and
  joint wait-time savings at default FDA operating points across all four regimes (§5.2 line 340).

## Source correspondence

Anchored to `main.tex` (`arXiv:2510.27104v1`):
- §4.1.2 (`\label{ExpScenarios:subsubsec:exp2}`, lines 243–246): 2-AI, 2-disease workflow.
- §5.2 (`\label{results:subsubsec:exp2}`, lines 338–363, Fig. 7 left & Fig. 8): joint FDA savings
  and hierarchical-vs-priority trade-off.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2510_27104

/-! ### 1. Experiment 2 workflows, probabilities, and shared queueing algebra -/

/-- Experiment 2 workflow (`0` = LVO in CTA with `(seLvo, spLvo)`, `1` = SDH in NCCT with
`(seSdh, spSdh)`, §4.1.2). -/
noncomputable def exp2Workflow (seLvo spLvo seSdh spSdh : ℝ)
    (hseL : seLvo ∈ Set.Icc 0 1) (hspL : spLvo ∈ Set.Icc 0 1)
    (hseS : seSdh ∈ Set.Icc 0 1) (hspS : spSdh ∈ Set.Icc 0 1) :
    TriageWorkflow BrainGroup 2 where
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
  sens := ![seLvo, seSdh]
  sens_mem_Icc i := by fin_cases i <;> [exact hseL; exact hseS]
  spec := ![spLvo, spSdh]
  spec_mem_Icc i := by fin_cases i <;> [exact hspL; exact hspS]

/-- Default Experiment 2 workflow at OpenFDA average AI-LVO and AI-SDH operating points. -/
noncomputable def exp2DefaultWorkflow : TriageWorkflow BrainGroup 2 :=
  exp2Workflow fdaLvoSens fdaLvoSpec fdaSdhSens fdaSdhSpec
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc

theorem exp2DefaultWorkflow_eq :
    exp2DefaultWorkflow = exp2Workflow fdaLvoSens fdaLvoSpec fdaSdhSens fdaSdhSpec
      fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc := by rfl

/-- Experiment 2 workflow sweeping AI-LVO along its calibrated OpenFDA binormal ROC curve at
`u ∈ [0, 1]` while fixing AI-SDH at its default OpenFDA operating point (§5.2 line 360). -/
noncomputable def exp2LvoRocWorkflow (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
    TriageWorkflow BrainGroup 2 :=
  exp2Workflow (lvoRocCurve u) (1 - u) fdaSdhSens fdaSdhSpec
    (lvoRocCurve_def u ▸ binormalRocCurve_mem_Icc lvoBinormalSep u)
    ⟨by linarith [hu.2], by linarith [hu.1]⟩ fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc

theorem exp2LvoRocWorkflow_eq (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
    exp2LvoRocWorkflow u hu =
      exp2Workflow (lvoRocCurve u) (1 - u) fdaSdhSens fdaSdhSpec
        (lvoRocCurve_def u ▸ binormalRocCurve_mem_Icc lvoBinormalSep u)
        ⟨by linarith [hu.2], by linarith [hu.1]⟩ fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc := by rfl

/-- Experiment 2 workflow sweeping AI-SDH along its calibrated OpenFDA binormal ROC curve at
`u ∈ [0, 1]` while fixing AI-LVO at its default OpenFDA operating point (§5.2 line 362). -/
noncomputable def exp2SdhRocWorkflow (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
    TriageWorkflow BrainGroup 2 :=
  exp2Workflow fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc
    (sdhRocCurve_def u ▸ binormalRocCurve_mem_Icc sdhBinormalSep u)
    ⟨by linarith [hu.2], by linarith [hu.1]⟩

theorem exp2SdhRocWorkflow_eq (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
    exp2SdhRocWorkflow u hu =
      exp2Workflow fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
        fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc
        (sdhRocCurve_def u ▸ binormalRocCurve_mem_Icc sdhBinormalSep u)
        ⟨by linarith [hu.2], by linarith [hu.1]⟩ := by rfl

/-- Clamped AI-LVO ROC workflow on `ℝ` agreeing with `exp2LvoRocWorkflow` on `[0, 1]`. -/
noncomputable def exp2LvoRoc (u : ℝ) : TriageWorkflow BrainGroup 2 :=
  exp2LvoRocWorkflow (max 0 (min 1 u)) ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 u)⟩

theorem exp2LvoRoc_eq {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    exp2LvoRoc u = exp2LvoRocWorkflow u hu := by
  have hcl : max 0 (min 1 u) = u := by
    rw [min_eq_right hu.2, max_eq_right hu.1]
  simp only [exp2LvoRoc, exp2LvoRocWorkflow, hcl]

/-- Clamped AI-SDH ROC workflow on `ℝ` agreeing with `exp2SdhRocWorkflow` on `[0, 1]`. -/
noncomputable def exp2SdhRoc (u : ℝ) : TriageWorkflow BrainGroup 2 :=
  exp2SdhRocWorkflow (max 0 (min 1 u)) ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 u)⟩

theorem exp2SdhRoc_eq {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    exp2SdhRoc u = exp2SdhRocWorkflow u hu := by
  have hcl : max 0 (min 1 u) = u := by
    rw [min_eq_right hu.2, max_eq_right hu.1]
  simp only [exp2SdhRoc, exp2SdhRocWorkflow, hcl]

/-- Positivity of image-group probabilities and within-group prevalences in `exp2Workflow`. -/
theorem exp2_pos_params (seLvo spLvo seSdh spSdh : ℝ)
    (hseL : seLvo ∈ Set.Icc 0 1) (hspL : spLvo ∈ Set.Icc 0 1)
    (hseS : seSdh ∈ Set.Icc 0 1) (hspS : spSdh ∈ Set.Icc 0 1) (j : Fin 2) :
    0 < (exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS).groupProb
        ((exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS).groupOf j) ∧
      0 < (exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS).prevalence j := by
  fin_cases j
  · refine ⟨?_, ?_⟩
    · change 0 < brainGroupProb .cta; rw [brainGroupProb_cta]; norm_num
    · change 0 < lvoPrev; rw [lvoPrev_def]; norm_num
  · refine ⟨?_, ?_⟩
    · change 0 < brainGroupProb .ncct; rw [brainGroupProb_ncct]; norm_num
    · change 0 < sdhPrev; rw [sdhPrev_def]; norm_num

/-- Exact priority-class probabilities and conditional disease routing in Experiment 2 (§4.1.2). -/
theorem exp2_probs_and_routing (seLvo spLvo seSdh spSdh : ℝ)
    (hseL : seLvo ∈ Set.Icc 0 1) (hspL : spLvo ∈ Set.Icc 0 1)
    (hseS : seSdh ∈ Set.Icc 0 1) (hspS : spSdh ∈ Set.Icc 0 1) :
    let W := exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS
    W.triagePosProb 0 = (3 / 10) * ((1 / 8) * seLvo + (7 / 8) * (1 - spLvo)) ∧
      W.triagePosProb 1 = (7 / 10) * ((21 / 100) * seSdh + (79 / 100) * (1 - spSdh)) ∧
      (W.caseMeasure[|W.diseasedEvent 0]).real (W.triagePosEvent 0) = seLvo ∧
      (W.caseMeasure[|W.diseasedEvent 0]).real (W.triagePosEvent 1) = 0 ∧
      (W.caseMeasure[|W.diseasedEvent 0]).real W.triageNegEvent = 1 - seLvo ∧
      (W.caseMeasure[|W.diseasedEvent 1]).real (W.triagePosEvent 0) = 0 ∧
      (W.caseMeasure[|W.diseasedEvent 1]).real (W.triagePosEvent 1) = seSdh ∧
      (W.caseMeasure[|W.diseasedEvent 1]).real W.triageNegEvent = 1 - seSdh := by
  dsimp only
  set W := exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS
  have hgd_cta : W.groupDiseases .cta = {0} := by ext k; fin_cases k <;> simp [W, exp2Workflow]
  have hgd_ncct : W.groupDiseases .ncct = {1} := by ext k; fin_cases k <;> simp [W, exp2Workflow]
  have hlt0 : (W.groupDiseases (W.groupOf 0)).filter (· < 0) = ∅ := by ext k; simp
  have hgt0 : (W.groupDiseases (W.groupOf 0)).filter (0 < ·) = ∅ := by
    change (W.groupDiseases .cta).filter (0 < ·) = ∅; rw [hgd_cta]; ext k; simp
  have hlt1 : (W.groupDiseases (W.groupOf 1)).filter (· < 1) = ∅ := by
    change (W.groupDiseases .ncct).filter (· < 1) = ∅; rw [hgd_ncct]; ext k; fin_cases k <;> simp
  have hgt1 : (W.groupDiseases (W.groupOf 1)).filter (1 < ·) = ∅ := by
    change (W.groupDiseases .ncct).filter (1 < ·) = ∅; rw [hgd_ncct]; ext k; fin_cases k <;> simp
  have hp0 : W.triagePosProb 0 = (3 / 10) * ((1 / 8) * seLvo + (7 / 8) * (1 - spLvo)) := by
    rw [W.triagePosProb_eq 0, hlt0, hgt0]
    change brainGroupProb .cta * (0 + 0 + lvoPrev * 1 * seLvo +
      (1 - ∑ j ∈ W.groupDiseases .cta, W.prevalence j) * 1 * (1 - spLvo)) = _
    rw [hgd_cta, Finset.sum_singleton]
    change brainGroupProb .cta * (0 + 0 + lvoPrev * 1 * seLvo +
      (1 - lvoPrev) * 1 * (1 - spLvo)) = _
    rw [brainGroupProb_cta, lvoPrev_def]; ring
  have hp1 : W.triagePosProb 1 = (7 / 10) * ((21 / 100) * seSdh + (79 / 100) * (1 - spSdh)) := by
    rw [W.triagePosProb_eq 1, hlt1, hgt1]
    change brainGroupProb .ncct * (0 + 0 + sdhPrev * 1 * seSdh +
      (1 - ∑ j ∈ W.groupDiseases .ncct, W.prevalence j) * 1 * (1 - spSdh)) = _
    rw [hgd_ncct, Finset.sum_singleton]
    change brainGroupProb .ncct * (0 + 0 + sdhPrev * 1 * seSdh +
      (1 - sdhPrev) * 1 * (1 - spSdh)) = _
    rw [brainGroupProb_ncct, sdhPrev_def]; ring
  obtain ⟨hg0, hπ0⟩ := exp2_pos_params seLvo spLvo seSdh spSdh hseL hspL hseS hspS 0
  obtain ⟨hg1, hπ1⟩ := exp2_pos_params seLvo spLvo seSdh spSdh hseL hspL hseS hspS 1
  have her0 : (W.groupDiseases (W.groupOf 0)).erase 0 = ∅ := by
    change (W.groupDiseases .cta).erase 0 = ∅; rw [hgd_cta]; simp
  have her1 : (W.groupDiseases (W.groupOf 1)).erase 1 = ∅ := by
    change (W.groupDiseases .ncct).erase 1 = ∅; rw [hgd_ncct]; simp
  refine ⟨hp0, hp1, ?_, W.cond_triagePos_diseased_of_ne_group (by simp [W, exp2Workflow]), ?_,
    W.cond_triagePos_diseased_of_ne_group (by simp [W, exp2Workflow]), ?_, ?_⟩
  · rw [W.cond_triagePos_diseased_self hg0 hπ0, hlt0, Finset.prod_empty, mul_one]; rfl
  · rw [W.cond_triageNeg_diseased_eq hg0 hπ0, her0, Finset.prod_empty, mul_one]; rfl
  · rw [W.cond_triagePos_diseased_self hg1 hπ1, hlt1, Finset.prod_empty, mul_one]; rfl
  · rw [W.cond_triageNeg_diseased_eq hg1 hπ1, her1, Finset.prod_empty, mul_one]; rfl

/-- Exact priority-class probabilities, groupProb, and LVO prevalence on `exp2DefaultWorkflow`. -/
theorem exp2Default_probs :
    exp2DefaultWorkflow.groupOf 0 = .cta ∧
      exp2DefaultWorkflow.groupProb .cta = 3 / 10 ∧
      exp2DefaultWorkflow.prevalence 0 = 1 / 8 ∧
      exp2DefaultWorkflow.triagePosProb 0 = 228525 / 4000000 ∧
      exp2DefaultWorkflow.triagePosProb 1 = 347907 / 2000000 ∧
      exp2DefaultWorkflow.allPosProb = 924339 / 4000000 := by
  obtain ⟨hp0, hp1, -⟩ := exp2_probs_and_routing fdaLvoSens fdaLvoSpec fdaSdhSens fdaSdhSpec
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc
  rw [← exp2DefaultWorkflow_eq] at hp0 hp1
  have hp0_val : exp2DefaultWorkflow.triagePosProb 0 = 228525 / 4000000 := by
    rw [hp0, fdaLvoSens_def, fdaLvoSpec_def]; norm_num
  have hp1_val : exp2DefaultWorkflow.triagePosProb 1 = 347907 / 2000000 := by
    rw [hp1, fdaSdhSens_def, fdaSdhSpec_def]; norm_num
  refine ⟨rfl, brainGroupProb_cta, lvoPrev_def.trans (by norm_num), hp0_val, hp1_val, ?_⟩
  rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_two, hp0_val, hp1_val]; norm_num

section
universe u

/-- Pooled priority-queue high-priority mean wait-time for arbitrary workflows with uniform
reading time `S`. -/
theorem preempPrioPosWait_const {G : Type u} [Fintype G] {N : ℕ} (W : TriageWorkflow G N)
    {S : ℝ} (hS : 0 < S) (lam : ℝ) (hpos : 0 < W.allPosProb) :
    W.preempPrioPosWait (fun _ ↦ S) (fun _ ↦ S) lam =
      preempModel1PosWait S lam W.allPosProb := by
  have hmn : (∑ i : Fin N, W.triagePosProb i *
      W.classPosMeanRead (fun _ ↦ S) (fun _ ↦ S) i) = W.allPosProb * S := by
    rw [TriageWorkflow.allPosProb_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_lt_of_le (W.triagePosProb_nonneg i) with h0 | hi
    · simp [← h0]
    · rw [(W.classPosMoments_const hS hi).1]
  have htr : W.allPosTraffic (fun _ ↦ S) (fun _ ↦ S) lam = W.allPosProb * (lam * S) := by
    rw [TriageWorkflow.allPosTraffic_def, TriageWorkflow.allPosProb_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TriageWorkflow.classPosTraffic_def, TriageWorkflow.classPosArrRate_def]
    rcases eq_or_lt_of_le (W.triagePosProb_nonneg i) with h0 | hi
    · simp [← h0]
    · rw [(W.classPosMoments_const hS hi).1]; ring
  rw [TriageWorkflow.preempPrioPosWait_def, TriageWorkflow.allPosMeanRead_def, hmn, htr,
    preempModel1PosWait_def, mul_div_cancel_left₀ _ hpos.ne']
  ring

/-- Priority-queue low-priority AI-negative mean wait-time for arbitrary workflows with uniform
reading time `S` and `allPosProb < 1`. -/
theorem preempPrioNegWait_const {G : Type u} [Fintype G] {N : ℕ} (W : TriageWorkflow G N)
    {S : ℝ} (hS : 0 < S) (lam : ℝ) (hlt1 : W.allPosProb < 1) :
    W.preempPrioNegWait (fun _ ↦ S) (fun _ ↦ S) lam = W.preempHierNegWait S lam := by
  have hneg_pos : 0 < W.triageNegProb := by
    rw [W.triageNegProb_eq_one_sub_sum, ← TriageWorkflow.allPosProb_def]; linarith
  have htot := W.allPosTraffic_add_classNegTraffic (fun _ ↦ hS) (fun _ ↦ hS) lam
  rw [(W.fifoMeanWait_const hS lam).1] at htot
  rw [TriageWorkflow.preempPrioNegWait_def, htot, (W.classNegMoments_const hS hneg_pos).1,
    TriageWorkflow.preempHierNegWait_def]
  rcases eq_or_lt_of_le W.allPosProb_nonneg with h0 | hpos
  · have hpz : ∀ i : Fin N, W.triagePosProb i = 0 := fun i ↦
      le_antisymm (by
        have := Finset.single_le_sum (fun m _ ↦ W.triagePosProb_nonneg m) (Finset.mem_univ i)
        rw [← TriageWorkflow.allPosProb_def, ← h0] at this; exact this) (W.triagePosProb_nonneg i)
    simp [TriageWorkflow.preempPrioPosWait_def, TriageWorkflow.allPosTraffic_def,
      TriageWorkflow.classPosTraffic_def, TriageWorkflow.classPosArrRate_def, hpz,
      preempModel1PosWait_def, ← h0]
  · rw [preempPrioPosWait_const W hS lam hpos]

end

private lemma single_prio_waitDiff_alg (S p se ρ : ℝ) (h1ρ : 1 - ρ ≠ 0) (h1p : 1 - p * ρ ≠ 0) :
    (S * (p * ρ) / (1 - p * ρ) - S * ρ / (1 - ρ)) * se +
      ((S * (p * ρ) / (1 - p * ρ) + S * ρ) / (1 - ρ) - S * ρ / (1 - ρ)) * (1 - se) =
      -(S * ρ * (se - p)) / ((1 - p * ρ) * (1 - ρ)) := by
  field_simp [h1ρ, h1p]; ring

private lemma second_hier_waitDiff_alg (S p₀ pall se ρ : ℝ) (h1ρ : 1 - ρ ≠ 0)
    (h1p0 : 1 - p₀ * ρ ≠ 0) (h1pall' : 1 - ρ * pall ≠ 0) :
    (S * (1 / ((1 - p₀ * ρ) * (1 - pall * ρ)) - 1) - S * ρ / (1 - ρ)) * se +
      ((S * (pall * ρ) / (1 - pall * ρ) + S * ρ) / (1 - ρ) - S * ρ / (1 - ρ)) * (1 - se) =
      S * ρ * (pall + se * (p₀ - 1) - p₀ * pall * ρ) /
        ((1 - p₀ * ρ) * (1 - pall * ρ) * (1 - ρ)) := by
  field_simp [h1ρ, h1p0, h1pall']; ring

/-- Exact closed-form Experiment 2 preemptive priority and hierarchical wait-time differences for
LVO (`0`) and SDH (`1`). -/
theorem exp2_preemp_waitDiff_formulas (seLvo spLvo seSdh spSdh : ℝ)
    (hseL : seLvo ∈ Set.Icc 0 1) (hspL : spLvo ∈ Set.Icc 0 1)
    (hseS : seSdh ∈ Set.Icc 0 1) (hspS : spSdh ∈ Set.Icc 0 1)
    (hp0_pos : 0 < (exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS).triagePosProb 0)
    (hp1_pos : 0 < (exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS).triagePosProb 1)
    (hall : (exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS).allPosProb < 1)
    {lam : ℝ} (hlam : 0 < lam) (hρ : lam * brainReadTime < 1) :
    let W := exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS
    let p₀ := W.triagePosProb 0
    let pall := W.allPosProb
    let ρ := lam * brainReadTime
    W.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 0 =
        -(brainReadTime * ρ * (seLvo - pall)) / ((1 - pall * ρ) * (1 - ρ)) ∧
      W.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 1 =
        -(brainReadTime * ρ * (seSdh - pall)) / ((1 - pall * ρ) * (1 - ρ)) ∧
      W.preempHierWaitDiff brainReadTime lam 0 =
        brainReadTime * (seLvo * (1 / (1 - p₀ * ρ) - 1) +
          (1 - seLvo) * ((pall * ρ / (1 - pall * ρ) + ρ) / (1 - ρ)) - ρ / (1 - ρ)) ∧
      W.preempHierWaitDiff brainReadTime lam 1 =
        brainReadTime * ρ * (pall + seSdh * (p₀ - 1) - p₀ * pall * ρ) /
          ((1 - p₀ * ρ) * (1 - pall * ρ) * (1 - ρ)) := by
  dsimp only
  set W := exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS
  obtain ⟨-, -, hc00, hc01, hc0n, hc10, hc11, hc1n⟩ :=
    exp2_probs_and_routing seLvo spLvo seSdh spSdh hseL hspL hseS hspS
  have hW : exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS = W := rfl
  rw [hW] at hc00 hc01 hc0n hc10 hc11 hc1n
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hρpos : 0 < lam * brainReadTime := mul_pos hlam hS
  have hall_pos : 0 < W.allPosProb := by
    rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_two]; linarith
  have hprio_pos := preempPrioPosWait_const W hS lam hall_pos
  have hprio_neg := preempPrioNegWait_const W hS lam hall
  have hfifo := (W.fifoMeanWait_const hS lam).2
  have hH0 : W.triageSetPosProb (Finset.univ.filter (· < (0 : Fin 2))) = 0 := by
    rw [W.triageSetPosProb_eq_sum]; simp
  have hL0 : W.triageSetPosProb (Finset.univ.filter (· ≤ (0 : Fin 2))) = W.triagePosProb 0 := by
    have hf : Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} := by ext k; fin_cases k <;> simp
    rw [W.triageSetPosProb_eq_sum, hf, Finset.sum_singleton]
  have hH1 : W.triageSetPosProb (Finset.univ.filter (· < (1 : Fin 2))) = W.triagePosProb 0 := by
    have hf : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by ext k; fin_cases k <;> simp
    rw [W.triageSetPosProb_eq_sum, hf, Finset.sum_singleton]
  have hL1 : W.triageSetPosProb (Finset.univ.filter (· ≤ (1 : Fin 2))) = W.allPosProb := by
    have hf : Finset.univ.filter (· ≤ (1 : Fin 2)) = Finset.univ := by ext k; fin_cases k <;> simp
    rw [W.triageSetPosProb_eq_sum, hf, ← TriageWorkflow.allPosProb_def]
  have hw0 := W.preempHierPosWait_eq_closed hS hlam hρ hp0_pos
  dsimp only at hw0
  rw [hH0, hL0, zero_mul, sub_zero, one_mul] at hw0
  have hw1 := W.preempHierPosWait_eq_closed hS hlam hρ hp1_pos
  dsimp only at hw1
  rw [hH1, hL1] at hw1
  obtain ⟨hg0, hπ0⟩ := exp2_pos_params seLvo spLvo seSdh spSdh hseL hspL hseS hspS 0
  obtain ⟨hg1, hπ1⟩ := exp2_pos_params seLvo spLvo seSdh spSdh hseL hspL hseS hspS 1
  have h1ρ : 1 - lam * brainReadTime ≠ 0 := by linarith
  have hp0_le : W.triagePosProb 0 ≤ W.allPosProb := by
    rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_two]; linarith
  have h1p0 : 1 - W.triagePosProb 0 * (lam * brainReadTime) ≠ 0 := by nlinarith
  have h1pall : 1 - W.allPosProb * (lam * brainReadTime) ≠ 0 := by nlinarith
  have h1pall' : 1 - (lam * brainReadTime) * W.allPosProb ≠ 0 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [TriageWorkflow.preempPrioWaitDiff_def, TriageWorkflow.preempPrioDiseasedWait_def,
      W.diseasedMeanWait_sub_const _ _ _ hg0 hπ0, Fin.sum_univ_two, hc00, hc01, hc0n, mul_zero,
      add_zero, hprio_pos, hprio_neg, TriageWorkflow.preempHierNegWait_def,
      preempModel1PosWait_def, hfifo,
      single_prio_waitDiff_alg brainReadTime W.allPosProb seLvo (lam * brainReadTime) h1ρ h1pall]
  · rw [TriageWorkflow.preempPrioWaitDiff_def, TriageWorkflow.preempPrioDiseasedWait_def,
      W.diseasedMeanWait_sub_const _ _ _ hg1 hπ1, Fin.sum_univ_two, hc10, hc11, hc1n, mul_zero,
      zero_add, hprio_pos, hprio_neg, TriageWorkflow.preempHierNegWait_def,
      preempModel1PosWait_def, hfifo,
      single_prio_waitDiff_alg brainReadTime W.allPosProb seSdh (lam * brainReadTime) h1ρ h1pall]
  · rw [TriageWorkflow.preempHierWaitDiff_def, TriageWorkflow.preempHierDiseasedWait_def,
      W.diseasedMeanWait_sub_const _ _ _ hg0 hπ0, Fin.sum_univ_two, hc00, hc01, hc0n, mul_zero,
      add_zero, hw0, TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def, hfifo]
    ring
  · rw [TriageWorkflow.preempHierWaitDiff_def, TriageWorkflow.preempHierDiseasedWait_def,
      W.diseasedMeanWait_sub_const _ _ _ hg1 hπ1, Fin.sum_univ_two, hc10, hc11, hc1n, mul_zero,
      zero_add, hw1, TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def, hfifo,
      second_hier_waitDiff_alg brainReadTime (W.triagePosProb 0) W.allPosProb seSdh
        (lam * brainReadTime) h1ρ h1p0 h1pall']

/-! ### 2. Hierarchical vs. priority trade-off and default FDA traffic analysis (§5.2 line 340) -/

private lemma model1_strict_mono {S p q ρ : ℝ} (hS : 0 < S) (hρ : 0 < ρ) (hq : 0 < q)
    (h1 : 0 < 1 - p * ρ) (h2 : 0 < 1 - (p + q) * ρ) :
    S * (p * ρ) / (1 - p * ρ) < S * ((p + q) * ρ) / (1 - (p + q) * ρ) := by
  rw [div_lt_div_iff₀ h1 h2]
  have hpos : 0 < S * ρ * q := mul_pos (mul_pos hS hρ) hq
  linarith [show S * ((p + q) * ρ) * (1 - p * ρ) - S * (p * ρ) * (1 - (p + q) * ρ) =
    S * ρ * q by ring]

/-- Experiment 2 strict hierarchical-vs-priority trade-off (§5.2 line 340): whenever both AI-LVO
and AI-SDH have positive sensitivities (`0 < seLvo`, `0 < seSdh`), $p_{\mathrm{LVO}}^+ +
p_{\mathrm{SDH}}^+ < 1$, and $\rho = 30 \lambda \in (0, 1)$, the hierarchical protocol yields
strictly greater wait-time savings for LVO than the priority protocol
($\Delta W_{\mathrm{LVO}}^{\mathrm{Hier}} < \Delta W_{\mathrm{LVO}}^{\mathrm{Prio}}$) at the strict
trade-off of SDH
($\Delta W_{\mathrm{SDH}}^{\mathrm{Prio}} < \Delta W_{\mathrm{SDH}}^{\mathrm{Hier}}$), for both
preemptive and non-preemptive disciplines. -/
theorem exp2_hier_vs_prio_tradeoff (seLvo spLvo seSdh spSdh : ℝ)
    (hseL : seLvo ∈ Set.Icc 0 1) (hspL : spLvo ∈ Set.Icc 0 1)
    (hseS : seSdh ∈ Set.Icc 0 1) (hspS : spSdh ∈ Set.Icc 0 1)
    (hseL_pos : 0 < seLvo) (hseS_pos : 0 < seSdh)
    (hall : (exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS).allPosProb < 1)
    {lam : ℝ} (hlam : 0 < lam) (hρ : lam * brainReadTime < 1) :
    let W := exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS
    W.preempHierWaitDiff brainReadTime lam 0 <
        W.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 0 ∧
      W.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 1 <
        W.preempHierWaitDiff brainReadTime lam 1 ∧
      W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 0 <
        W.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 0 ∧
      W.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 1 <
        W.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 1 := by
  dsimp only
  set W := exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS
  obtain ⟨hp0_eq, hp1_eq, hc00, hc01, hc0n, hc10, hc11, hc1n⟩ :=
    exp2_probs_and_routing seLvo spLvo seSdh spSdh hseL hspL hseS hspS
  have hW : exp2Workflow seLvo spLvo seSdh spSdh hseL hspL hseS hspS = W := rfl
  rw [hW] at hp0_eq hp1_eq hc00 hc01 hc0n hc10 hc11 hc1n
  have hp0_pos : 0 < W.triagePosProb 0 := by rw [hp0_eq]; linarith [hspL.2]
  have hp1_pos : 0 < W.triagePosProb 1 := by rw [hp1_eq]; linarith [hspS.2]
  have hall_eq : W.allPosProb = W.triagePosProb 0 + W.triagePosProb 1 := by
    rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_two]
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hρpos : 0 < lam * brainReadTime := mul_pos hlam hS
  have hH0 : W.triageSetPosProb (Finset.univ.filter (· < (0 : Fin 2))) = 0 := by
    rw [W.triageSetPosProb_eq_sum]; simp
  have hL0 : W.triageSetPosProb (Finset.univ.filter (· ≤ (0 : Fin 2))) = W.triagePosProb 0 := by
    have hf : Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} := by ext k; fin_cases k <;> simp
    rw [W.triageSetPosProb_eq_sum, hf, Finset.sum_singleton]
  have hH1 : W.triageSetPosProb (Finset.univ.filter (· < (1 : Fin 2))) = W.triagePosProb 0 := by
    have hf : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by ext k; fin_cases k <;> simp
    rw [W.triageSetPosProb_eq_sum, hf, Finset.sum_singleton]
  have hL1 : W.triageSetPosProb (Finset.univ.filter (· ≤ (1 : Fin 2))) = W.allPosProb := by
    have hf : Finset.univ.filter (· ≤ (1 : Fin 2)) = Finset.univ := by ext k; fin_cases k <;> simp
    rw [W.triageSetPosProb_eq_sum, hf, ← TriageWorkflow.allPosProb_def]
  have hall_pos : 0 < W.allPosProb := by linarith
  have hprio_pos := preempPrioPosWait_const W hS lam hall_pos
  have hprio_neg := preempPrioNegWait_const W hS lam hall
  have h1p0 : 0 < 1 - W.triagePosProb 0 * (lam * brainReadTime) := by
    nlinarith [W.allPosProb_le_one]
  have h1pall : 0 < 1 - W.allPosProb * (lam * brainReadTime) := by nlinarith
  have hw0_lt : W.preempHierPosWait brainReadTime lam 0 <
      W.preempPrioPosWait (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam := by
    rw [TriageWorkflow.preempHierPosWait_def, hH0, hL0, mul_zero, sub_zero,
      mul_div_cancel_right₀ _ hp0_pos.ne', hprio_pos, preempModel1PosWait_def,
      preempModel1PosWait_def, hall_eq]
    exact model1_strict_mono hS hρpos hp1_pos h1p0 (by rwa [← hall_eq])
  have hw1_gt : W.preempPrioPosWait (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam <
      W.preempHierPosWait brainReadTime lam 1 := by
    rw [TriageWorkflow.preempHierPosWait_def, hH1, hL1, hprio_pos, lt_div_iff₀ hp1_pos]
    have hmodel_lt : preempModel1PosWait brainReadTime lam (W.triagePosProb 0) <
        preempModel1PosWait brainReadTime lam W.allPosProb := by
      rw [← hprio_pos]
      simpa only [TriageWorkflow.preempHierPosWait_def, hH0, hL0, mul_zero, sub_zero,
        mul_div_cancel_right₀ _ hp0_pos.ne'] using hw0_lt
    have hmul := mul_lt_mul_of_pos_right hmodel_lt hp0_pos
    have hlin_id : preempModel1PosWait brainReadTime lam W.allPosProb * W.allPosProb -
        preempModel1PosWait brainReadTime lam W.allPosProb * W.triagePosProb 1 =
        preempModel1PosWait brainReadTime lam W.allPosProb * W.triagePosProb 0 := by
      nth_rw 2 [hall_eq]; ring
    linarith
  have hlvo_p : W.preempHierWaitDiff brainReadTime lam 0 <
      W.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 0 := by
    simp only [TriageWorkflow.preempHierWaitDiff_def, TriageWorkflow.preempPrioWaitDiff_def,
      TriageWorkflow.preempHierDiseasedWait_def, TriageWorkflow.preempPrioDiseasedWait_def,
      W.diseasedMeanWait_eq, Fin.sum_univ_two, hc00, hc01, hc0n, hprio_neg, mul_zero, add_zero]
    nlinarith
  have hsdh_p : W.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 1 <
      W.preempHierWaitDiff brainReadTime lam 1 := by
    simp only [TriageWorkflow.preempHierWaitDiff_def, TriageWorkflow.preempPrioWaitDiff_def,
      TriageWorkflow.preempHierDiseasedWait_def, TriageWorkflow.preempPrioDiseasedWait_def,
      W.diseasedMeanWait_eq, Fin.sum_univ_two, hc10, hc11, hc1n, hprio_neg, mul_zero, zero_add]
    nlinarith
  obtain ⟨hg0, hπ0⟩ := exp2_pos_params seLvo spLvo seSdh spSdh hseL hspL hseS hspS 0
  obtain ⟨hg1, hπ1⟩ := exp2_pos_params seLvo spLvo seSdh spSdh hseL hspL hseS hspS 1
  rw [W.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg0 hπ0,
    W.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS hlam hρ hall hg0 hπ0,
    W.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg1 hπ1,
    W.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS hlam hρ hall hg1 hπ1]
  exact ⟨hlvo_p, hsdh_p, mul_lt_mul_of_pos_left hlvo_p hρpos,
    mul_lt_mul_of_pos_left hsdh_p hρpos⟩

/-- Experiment 2 default FDA operating-point benefits (§5.2 line 340): at the OpenFDA average
AI-LVO and AI-SDH operating points, both LVO and SDH achieve strict net wait-time savings
($\Delta W < 0$) across all arrival rates $\lambda > 0$ with $\rho = 30 \lambda < 1$, under all
four workflow regimes (preemptive/non-preemptive $\times$ priority/hierarchical). -/
theorem exp2_default_both_save {lam : ℝ} (hlam : 0 < lam) (hρ : lam * brainReadTime < 1) :
    exp2DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 0 <
        0 ∧
      exp2DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 1 <
        0 ∧
      exp2DefaultWorkflow.preempHierWaitDiff brainReadTime lam 0 < 0 ∧
      exp2DefaultWorkflow.preempHierWaitDiff brainReadTime lam 1 < 0 ∧
      exp2DefaultWorkflow.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 0 < 0 ∧
      exp2DefaultWorkflow.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 1 < 0 ∧
      exp2DefaultWorkflow.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 0 < 0 ∧
      exp2DefaultWorkflow.nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 1 < 0 := by
  obtain ⟨_, _, _, hp0_val, hp1_val, hall_val⟩ := exp2Default_probs
  have hall_lt1 : exp2DefaultWorkflow.allPosProb < 1 := by rw [hall_val]; norm_num
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hρpos : 0 < lam * brainReadTime := mul_pos hlam hS
  obtain ⟨htr_lvo, htr_sdh, -⟩ := exp2_hier_vs_prio_tradeoff fdaLvoSens fdaLvoSpec fdaSdhSens
    fdaSdhSpec fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc
    (by rw [fdaLvoSens_def]; norm_num) (by rw [fdaSdhSens_def]; norm_num)
    (exp2DefaultWorkflow_eq ▸ hall_lt1) hlam hρ
  change exp2DefaultWorkflow.preempHierWaitDiff _ _ 0 <
    exp2DefaultWorkflow.preempPrioWaitDiff _ _ _ 0 at htr_lvo
  change exp2DefaultWorkflow.preempPrioWaitDiff _ _ _ 1 <
    exp2DefaultWorkflow.preempHierWaitDiff _ _ 1 at htr_sdh
  obtain ⟨hpp_eq0, -, -, hph_eq1⟩ := exp2_preemp_waitDiff_formulas fdaLvoSens fdaLvoSpec fdaSdhSens
    fdaSdhSpec fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc
    (by rw [← exp2DefaultWorkflow_eq, hp0_val]; norm_num)
    (by rw [← exp2DefaultWorkflow_eq, hp1_val]; norm_num)
    (exp2DefaultWorkflow_eq ▸ hall_lt1) hlam hρ
  change exp2DefaultWorkflow.preempPrioWaitDiff _ _ _ 0 = _ at hpp_eq0
  change exp2DefaultWorkflow.preempHierWaitDiff _ _ 1 = _ at hph_eq1
  rw [← exp2DefaultWorkflow_eq] at hpp_eq0 hph_eq1
  have h1ρ : 0 < 1 - lam * brainReadTime := by linarith
  have h1p0 : 0 < 1 - exp2DefaultWorkflow.triagePosProb 0 * (lam * brainReadTime) := by
    rw [hp0_val]; linarith
  have h1pall : 0 < 1 - exp2DefaultWorkflow.allPosProb * (lam * brainReadTime) := by
    rw [hall_val]; linarith
  have hpp0 : exp2DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) lam 0 < 0 := by
    rw [hpp_eq0]
    refine div_neg_of_neg_of_pos ?_ (mul_pos h1pall h1ρ)
    rw [hall_val, fdaLvoSens_def]
    have hmul : 0 < brainReadTime * (lam * brainReadTime) := mul_pos hS hρpos
    nlinarith
  have hph1 : exp2DefaultWorkflow.preempHierWaitDiff brainReadTime lam 1 < 0 := by
    rw [hph_eq1]
    refine div_neg_of_neg_of_pos ?_ (mul_pos (mul_pos h1p0 h1pall) h1ρ)
    rw [hp0_val, hall_val, fdaSdhSens_def]
    have hlin : (924339 / 4000000 : ℝ) + (9362 / 10000) * (228525 / 4000000 - 1) -
        (228525 / 4000000) * (924339 / 4000000) * (lam * brainReadTime) < 0 := by linarith
    exact mul_neg_of_pos_of_neg (mul_pos hS hρpos) hlin
  have hph0 : exp2DefaultWorkflow.preempHierWaitDiff brainReadTime lam 0 < 0 := htr_lvo.trans hpp0
  have hpp1 : exp2DefaultWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) lam 1 < 0 := htr_sdh.trans hph1
  obtain ⟨hg0, hπ0⟩ := exp2_pos_params fdaLvoSens fdaLvoSpec fdaSdhSens fdaSdhSpec
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc 0
  obtain ⟨hg1, hπ1⟩ := exp2_pos_params fdaLvoSens fdaLvoSpec fdaSdhSens fdaSdhSpec
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc 1
  rw [exp2DefaultWorkflow.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS hlam hρ hall_lt1
      hg0 hπ0,
    exp2DefaultWorkflow.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS hlam hρ hall_lt1
      hg1 hπ1,
    exp2DefaultWorkflow.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg0 hπ0,
    exp2DefaultWorkflow.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg1 hπ1]
  exact ⟨hpp0, hpp1, hph0, hph1, mul_neg_of_pos_of_neg hρpos hpp0,
    mul_neg_of_pos_of_neg hρpos hpp1, mul_neg_of_pos_of_neg hρpos hph0,
    mul_neg_of_pos_of_neg hρpos hph1⟩

end Papers.arxiv_2510_27104
