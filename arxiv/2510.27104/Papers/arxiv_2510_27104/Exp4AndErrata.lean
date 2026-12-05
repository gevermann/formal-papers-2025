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

public import Papers.arxiv_2510_27104.Exp1Brain
public import Papers.arxiv_2510_27104.Exp2Brain

/-!
# Experiment 4 (4-AI, 9-Disease Workflow) and Compiled-Source Counterexamples (§4.1.4, §5.4)

Formalization under standard Lean axioms of Experiment 4 (5-group, 9-disease, 4-AI workflow with
accidental false-positive time-savings, §4.1.4 & §5.4 line 407) and concrete counterexample
witnesses comparing verbatim compiled formulas and claims in §2.2, §3.1.1–3.1.3, Table 1, and
§5.2 line 362 against the queueing-theoretic derivations in `arXiv:2510.27104v1`.

## Main declarations

- `exp4_condD_accidental_fp_iff`, `exp4ExampleWorkflow`, `exp4_example_outcomes`: general symbolic
  characterization ($\Delta W_D < 0 \iff p_{\mathrm{all}}^+ < 1 - \mathrm{Sp}_C \mathrm{Sp}_E$) and
  concrete 5-group, 9-disease, 4-AI workflow instantiation (§4.1.4, §5.4 line 407).
- `errata_eq1_ne_poisson_superposition`, `errata_line145_ne_line148`,
  `errata_eq2_eq3_ne_nonpreemptive`, `errata_tab1_sdh_fraction`, `errata_within_vs_overall_prev`,
  `errata_exp2_hier_lvo_not_always_above_sdh`: compiling counterexample witnesses for all six
  discrepancies documented in `README.md#formalization-notes`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2510.27104v1`):
- §4.1.4 (`\label{subsec:workflows}`, lines 250–252) & §4.2 (`\label{fig:hypoParams}`,
  lines 301–306): 4-AI, 9-disease workflow definition and `images/exp4settings.png` schema.
- §5.4 (lines 407–413, Fig. 13): targeted diseases B, C, E, H and untriaged Group-2 condition D
  achieving net wait-time savings via elevated-FPR AI-C and AI-E.
- §2.2 (line 108), §3.1.1 (Eq. 1), §3.1.2 (line 145), §3.1.3 (Eqs. 2–3), §4.2 (Table 1), and
  §5.2 (line 362): statement discrepancies proved via concrete counterexamples.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2510_27104

/-! ### 1. Experiment 4: 5-group, 9-disease, 4-AI workflow & accidental FP savings (§4.1.4, §5.4) -/

private lemma sah_prio_alg (S pall u ρ : ℝ) (h1ρ : 1 - ρ ≠ 0) (h1pall : 1 - pall * ρ ≠ 0) :
    (S * (pall * ρ) / (1 - pall * ρ) - S * ρ / (1 - ρ)) * u +
      ((S * (pall * ρ) / (1 - pall * ρ) + S * ρ) / (1 - ρ) - S * ρ / (1 - ρ)) * (1 - u) =
      -(S * ρ * (u - pall)) / ((1 - pall * ρ) * (1 - ρ)) := by
  field_simp [h1ρ, h1pall]; ring

/-- General Group-2 accidental false-positive characterization for any 5-group, 9-disease workflow
(`TriageWorkflow (Fin 5) 9`, §4.1.4 & §5.4 line 407): when Group 2 (`1 : Fin 5`) consists of
ranked conditions C, D, E (`2, 3, 4`) with Condition D (`3`) untriaged (`IsInactiveAI 3`),
Condition D is accidentally prioritized by AI-C (`2`) with probability $1 - \mathrm{Sp}_2$ and by
AI-E (`4`) with probability $\mathrm{Sp}_2 (1 - \mathrm{Sp}_4)$, and achieves strict net wait-time
savings under the priority protocol ($\Delta W_3 < 0$, both preemptive and non-preemptive) if and
only if $p_{\mathrm{all}}^+ < 1 - \mathrm{Sp}_2 \mathrm{Sp}_4$. -/
theorem exp4_condD_accidental_fp_iff (W : TriageWorkflow (Fin 5) 9)
    (hgd1 : W.groupDiseases 1 = {2, 3, 4}) (hinact3 : W.IsInactiveAI 3)
    (hg3 : 0 < W.groupProb (W.groupOf 3)) (hπ3 : 0 < W.prevalence 3)
    (hall_pos : 0 < W.allPosProb) (hall_lt1 : W.allPosProb < 1)
    {S lam : ℝ} (hS : 0 < S) (hlam : 0 < lam) (hρ : lam * S < 1) :
    (W.caseMeasure[|W.diseasedEvent 3]).real (W.triagePosEvent 2) = 1 - W.spec 2 ∧
      (W.caseMeasure[|W.diseasedEvent 3]).real (W.triagePosEvent 4) =
        (1 - W.spec 4) * W.spec 2 ∧
      (W.caseMeasure[|W.diseasedEvent 3]).real W.triageNegEvent = W.spec 2 * W.spec 4 ∧
      (W.preempPrioWaitDiff (fun _ ↦ S) (fun _ ↦ S) lam 3 < 0 ↔
        W.allPosProb < 1 - W.spec 2 * W.spec 4) ∧
      (W.nonPreempPrioWaitDiff (fun _ ↦ S) (fun _ ↦ S) lam 3 < 0 ↔
        W.allPosProb < 1 - W.spec 2 * W.spec 4) := by
  have hs3 : W.sens 3 = 0 := ((W.isInactiveAI_iff 3).mp hinact3).1
  have hgrp3 : W.groupOf 3 = 1 := by
    have hmem : (3 : Fin 9) ∈ W.groupDiseases 1 := by rw [hgd1]; simp
    simpa [TriageWorkflow.mem_groupDiseases_iff] using hmem
  have hgrp2 : W.groupOf 2 = 1 := by
    have hmem : (2 : Fin 9) ∈ W.groupDiseases 1 := by rw [hgd1]; simp
    simpa [TriageWorkflow.mem_groupDiseases_iff] using hmem
  have hgrp4 : W.groupOf 4 = 1 := by
    have hmem : (4 : Fin 9) ∈ W.groupDiseases 1 := by rw [hgd1]; simp
    simpa [TriageWorkflow.mem_groupDiseases_iff] using hmem
  have hc32 : (W.caseMeasure[|W.diseasedEvent 3]).real (W.triagePosEvent 2) = 1 - W.spec 2 := by
    have hf : (W.groupDiseases (W.groupOf 2)).filter (· < 2) = ∅ := by
      rw [hgrp2, hgd1]; ext k; fin_cases k <;> simp
    rw [W.cond_triagePos_diseased_of_lt (hgrp3.trans hgrp2.symm) (by decide) hg3 hπ3, hf,
      Finset.prod_empty, mul_one]
  have hc34 : (W.caseMeasure[|W.diseasedEvent 3]).real (W.triagePosEvent 4) =
      (1 - W.spec 4) * W.spec 2 := by
    have hf : (W.groupDiseases (W.groupOf 4)).filter (fun k ↦ k < 4 ∧ k ≠ 3) = {2} := by
      rw [hgrp4, hgd1]; ext k; fin_cases k <;> simp
    rw [W.cond_triagePos_diseased_of_gt (hgrp3.trans hgrp4.symm) (by decide) hg3 hπ3, hf,
      Finset.prod_singleton, hs3, sub_zero, one_mul]
  have hc3n : (W.caseMeasure[|W.diseasedEvent 3]).real W.triageNegEvent = W.spec 2 * W.spec 4 := by
    have her : (W.groupDiseases (W.groupOf 3)).erase 3 = {2, 4} := by
      rw [hgrp3, hgd1]; ext k; fin_cases k <;> simp
    rw [W.cond_triageNeg_diseased_eq hg3 hπ3, her, Finset.prod_pair (by decide), hs3,
      sub_zero, one_mul]
  have hsum_pos : (∑ i : Fin 9, (W.caseMeasure[|W.diseasedEvent 3]).real (W.triagePosEvent i)) =
      1 - W.spec 2 * W.spec 4 := by
    have hpart := W.sum_cond_triagePos_add_cond_triageNeg_diseased hg3 hπ3
    rw [hc3n] at hpart
    linarith
  have hprio_pos := preempPrioPosWait_const W hS lam hall_pos
  have hprio_neg := preempPrioNegWait_const W hS lam hall_lt1
  have hfifo := (W.fifoMeanWait_const hS lam).2
  have hρpos : 0 < lam * S := mul_pos hlam hS
  have h1ρ : 0 < 1 - lam * S := by linarith
  have h1pall : 0 < 1 - W.allPosProb * (lam * S) := by nlinarith
  have hdiff_eq : W.preempPrioWaitDiff (fun _ ↦ S) (fun _ ↦ S) lam 3 =
      -(S * (lam * S) * ((1 - W.spec 2 * W.spec 4) - W.allPosProb)) /
        ((1 - W.allPosProb * (lam * S)) * (1 - lam * S)) := by
    rw [TriageWorkflow.preempPrioWaitDiff_def, TriageWorkflow.preempPrioDiseasedWait_def,
      W.diseasedMeanWait_sub_const _ _ _ hg3 hπ3, ← Finset.mul_sum, hsum_pos, hc3n, hprio_pos,
      hprio_neg, TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def, hfifo]
    have hsub : W.spec 2 * W.spec 4 = 1 - (1 - W.spec 2 * W.spec 4) := by ring
    nth_rw 2 [hsub]
    exact sah_prio_alg S W.allPosProb (1 - W.spec 2 * W.spec 4) (lam * S) h1ρ.ne' h1pall.ne'
  have hp_iff : W.preempPrioWaitDiff (fun _ ↦ S) (fun _ ↦ S) lam 3 < 0 ↔
      W.allPosProb < 1 - W.spec 2 * W.spec 4 := by
    rw [hdiff_eq, div_lt_iff₀ (mul_pos h1pall h1ρ), zero_mul, neg_lt_zero]
    constructor
    · intro h
      by_contra hle
      push Not at hle
      have : S * (lam * S) * (1 - W.spec 2 * W.spec 4 - W.allPosProb) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_pos hS hρpos).le (by linarith)
      linarith
    · intro h
      exact mul_pos (mul_pos hS hρpos) (by linarith)
  have hnp_iff : W.nonPreempPrioWaitDiff (fun _ ↦ S) (fun _ ↦ S) lam 3 < 0 ↔
      W.allPosProb < 1 - W.spec 2 * W.spec 4 := by
    rw [W.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS hlam hρ hall_lt1 hg3 hπ3, ← hp_iff]
    exact ⟨fun h ↦ by nlinarith, mul_neg_of_pos_of_neg hρpos⟩
  exact ⟨hc32, hc34, hc3n, hp_iff, hnp_iff⟩

/-- Concrete 5-group, 9-disease, 4-AI workflow instantiation (§4.1.4 & §5.4 line 407; since
`images/exp4settings.png` is absent from the `arXiv:2510.27104v1` archive, this provides a concrete
joint-inhabitation instance with 5 equal-probability image groups, ranked conditions A–I = `0..8`
with C, D, E = `2, 3, 4` in Group 2, active AIs on B, C, E, H = `1, 2, 4, 7`, and elevated FPR `0.2`
on AI-C and AI-E). -/
noncomputable def exp4ExampleWorkflow : TriageWorkflow (Fin 5) 9 where
  groupOf := ![0, 0, 1, 1, 1, 2, 2, 3, 4]
  groupProb := fun _ ↦ 1 / 5
  isProbDist_groupProb := by
    rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num, by simp⟩
  prevalence := fun _ ↦ 1 / 10
  prevalence_nonneg _ := by norm_num
  sum_prevalence_le_one _ S _ := by
    have hsub : ∑ _j ∈ S, (1 / 10 : ℝ) ≤ ∑ _j : Fin 9, (1 / 10 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ by norm_num
    refine hsub.trans ?_
    simp; norm_num
  sens := ![0, 9 / 10, 9 / 10, 0, 9 / 10, 0, 0, 9 / 10, 0]
  sens_mem_Icc i := by fin_cases i <;> norm_num
  spec := ![1, 9 / 10, 4 / 5, 1, 4 / 5, 1, 1, 9 / 10, 1]
  spec_mem_Icc i := by fin_cases i <;> norm_num

private lemma exp4Example_allPosProb : exp4ExampleWorkflow.allPosProb = 104 / 625 := by
  have hp0 : exp4ExampleWorkflow.triagePosProb 0 = 0 :=
    exp4ExampleWorkflow.triagePosProb_eq_zero_of_isInactiveAI (by simp [exp4ExampleWorkflow])
  have hp3 : exp4ExampleWorkflow.triagePosProb 3 = 0 :=
    exp4ExampleWorkflow.triagePosProb_eq_zero_of_isInactiveAI (by simp [exp4ExampleWorkflow])
  have hp5 : exp4ExampleWorkflow.triagePosProb 5 = 0 :=
    exp4ExampleWorkflow.triagePosProb_eq_zero_of_isInactiveAI (by simp [exp4ExampleWorkflow])
  have hp6 : exp4ExampleWorkflow.triagePosProb 6 = 0 :=
    exp4ExampleWorkflow.triagePosProb_eq_zero_of_isInactiveAI (by simp [exp4ExampleWorkflow])
  have hp8 : exp4ExampleWorkflow.triagePosProb 8 = 0 :=
    exp4ExampleWorkflow.triagePosProb_eq_zero_of_isInactiveAI (by simp [exp4ExampleWorkflow])
  have hgd0 : exp4ExampleWorkflow.groupDiseases 0 = {0, 1} := by
    ext k; fin_cases k <;> simp [exp4ExampleWorkflow]
  have hgd1 : exp4ExampleWorkflow.groupDiseases 1 = {2, 3, 4} := by
    ext k; fin_cases k <;> simp [exp4ExampleWorkflow]
  have hgd3 : exp4ExampleWorkflow.groupDiseases 3 = {7} := by
    ext k; fin_cases k <;> simp [exp4ExampleWorkflow]
  have hp1 : exp4ExampleWorkflow.triagePosProb 1 = 9 / 250 := by
    have hlt : (exp4ExampleWorkflow.groupDiseases (exp4ExampleWorkflow.groupOf 1)).filter
        (· < 1) = {0} := by
      change (exp4ExampleWorkflow.groupDiseases 0).filter (· < 1) = {0}
      rw [hgd0]; ext k; fin_cases k <;> simp
    have hgt : (exp4ExampleWorkflow.groupDiseases (exp4ExampleWorkflow.groupOf 1)).filter
        (1 < ·) = ∅ := by
      change (exp4ExampleWorkflow.groupDiseases 0).filter (1 < ·) = ∅
      rw [hgd0]; ext k; fin_cases k <;> simp
    have hf0 : (exp4ExampleWorkflow.groupDiseases (exp4ExampleWorkflow.groupOf 1)).filter
        (fun j ↦ j < 1 ∧ j ≠ 0) = ∅ := by
      change (exp4ExampleWorkflow.groupDiseases 0).filter (fun j ↦ j < 1 ∧ j ≠ 0) = ∅
      rw [hgd0]; ext k; fin_cases k <;> simp
    rw [exp4ExampleWorkflow.triagePosProb_eq 1, hlt, hgt, Finset.sum_singleton, Finset.sum_empty,
      hf0, Finset.prod_empty, Finset.prod_singleton]
    change (1 / 5 : ℝ) * ((1 / 10) * ((1 - 0) * 1 * (1 - 9 / 10)) + 0 +
      (1 / 10) * 1 * (9 / 10) +
      (1 - ∑ j ∈ exp4ExampleWorkflow.groupDiseases 0, exp4ExampleWorkflow.prevalence j) * 1 *
        (1 - 9 / 10)) = 9 / 250
    rw [hgd0, Finset.sum_pair (by decide)]
    norm_num [exp4ExampleWorkflow]
  have hp2 : exp4ExampleWorkflow.triagePosProb 2 = 27 / 500 := by
    have hlt : (exp4ExampleWorkflow.groupDiseases (exp4ExampleWorkflow.groupOf 2)).filter
        (· < 2) = ∅ := by
      change (exp4ExampleWorkflow.groupDiseases 1).filter (· < 2) = ∅
      rw [hgd1]; ext k; fin_cases k <;> simp
    have hgt : (exp4ExampleWorkflow.groupDiseases (exp4ExampleWorkflow.groupOf 2)).filter
        (2 < ·) = {3, 4} := by
      change (exp4ExampleWorkflow.groupDiseases 1).filter (2 < ·) = {3, 4}
      rw [hgd1]; ext k; fin_cases k <;> simp
    rw [exp4ExampleWorkflow.triagePosProb_eq 2, hlt, hgt, Finset.sum_empty, Finset.prod_empty,
      Finset.sum_pair (by decide)]
    change (1 / 5 : ℝ) * (0 + ((1 / 10) * (1 * (1 - 4 / 5)) + (1 / 10) * (1 * (1 - 4 / 5))) +
      (1 / 10) * 1 * (9 / 10) +
      (1 - ∑ j ∈ exp4ExampleWorkflow.groupDiseases 1, exp4ExampleWorkflow.prevalence j) * 1 *
        (1 - 4 / 5)) = 27 / 500
    rw [hgd1, Finset.sum_insert (by simp), Finset.sum_pair (by decide)]
    norm_num [exp4ExampleWorkflow]
  have hp4 : exp4ExampleWorkflow.triagePosProb 4 = 101 / 2500 := by
    have hlt : (exp4ExampleWorkflow.groupDiseases (exp4ExampleWorkflow.groupOf 4)).filter
        (· < 4) = {2, 3} := by
      change (exp4ExampleWorkflow.groupDiseases 1).filter (· < 4) = {2, 3}
      rw [hgd1]; ext k; fin_cases k <;> simp
    have hgt : (exp4ExampleWorkflow.groupDiseases (exp4ExampleWorkflow.groupOf 4)).filter
        (4 < ·) = ∅ := by
      change (exp4ExampleWorkflow.groupDiseases 1).filter (4 < ·) = ∅
      rw [hgd1]; ext k; fin_cases k <;> simp
    have hf2 : (exp4ExampleWorkflow.groupDiseases (exp4ExampleWorkflow.groupOf 4)).filter
        (fun j ↦ j < 4 ∧ j ≠ 2) = {3} := by
      change (exp4ExampleWorkflow.groupDiseases 1).filter (fun j ↦ j < 4 ∧ j ≠ 2) = {3}
      rw [hgd1]; ext k; fin_cases k <;> simp
    have hf3 : (exp4ExampleWorkflow.groupDiseases (exp4ExampleWorkflow.groupOf 4)).filter
        (fun j ↦ j < 4 ∧ j ≠ 3) = {2} := by
      change (exp4ExampleWorkflow.groupDiseases 1).filter (fun j ↦ j < 4 ∧ j ≠ 3) = {2}
      rw [hgd1]; ext k; fin_cases k <;> simp
    rw [exp4ExampleWorkflow.triagePosProb_eq 4, hlt, hgt, Finset.sum_pair (by decide),
      Finset.sum_empty, Finset.prod_pair (by decide), hf2, hf3, Finset.prod_singleton,
      Finset.prod_singleton]
    change (1 / 5 : ℝ) * (((1 / 10) * ((1 - 9 / 10) * 1 * (1 - 4 / 5)) +
      (1 / 10) * ((1 - 0) * (4 / 5) * (1 - 4 / 5))) + 0 +
      (1 / 10) * ((4 / 5) * 1) * (9 / 10) +
      (1 - ∑ j ∈ exp4ExampleWorkflow.groupDiseases 1, exp4ExampleWorkflow.prevalence j) *
        ((4 / 5) * 1) * (1 - 4 / 5)) = 101 / 2500
    rw [hgd1, Finset.sum_insert (by simp), Finset.sum_pair (by decide)]
    norm_num [exp4ExampleWorkflow]
  have hp7 : exp4ExampleWorkflow.triagePosProb 7 = 9 / 250 := by
    have hlt : (exp4ExampleWorkflow.groupDiseases (exp4ExampleWorkflow.groupOf 7)).filter
        (· < 7) = ∅ := by
      change (exp4ExampleWorkflow.groupDiseases 3).filter (· < 7) = ∅
      rw [hgd3]; ext k; fin_cases k <;> simp
    have hgt : (exp4ExampleWorkflow.groupDiseases (exp4ExampleWorkflow.groupOf 7)).filter
        (7 < ·) = ∅ := by
      change (exp4ExampleWorkflow.groupDiseases 3).filter (7 < ·) = ∅
      rw [hgd3]; ext k; fin_cases k <;> simp
    rw [exp4ExampleWorkflow.triagePosProb_eq 7, hlt, hgt, Finset.sum_empty, Finset.sum_empty,
      Finset.prod_empty]
    change (1 / 5 : ℝ) * (0 + 0 + (1 / 10) * 1 * (9 / 10) +
      (1 - ∑ j ∈ exp4ExampleWorkflow.groupDiseases 3, exp4ExampleWorkflow.prevalence j) * 1 *
        (1 - 9 / 10)) = 9 / 250
    rw [hgd3, Finset.sum_singleton]
    norm_num [exp4ExampleWorkflow]
  have huniv : (∑ i : Fin 9, exp4ExampleWorkflow.triagePosProb i) =
      exp4ExampleWorkflow.triagePosProb 0 + exp4ExampleWorkflow.triagePosProb 1 +
      exp4ExampleWorkflow.triagePosProb 2 + exp4ExampleWorkflow.triagePosProb 3 +
      exp4ExampleWorkflow.triagePosProb 4 + exp4ExampleWorkflow.triagePosProb 5 +
      exp4ExampleWorkflow.triagePosProb 6 + exp4ExampleWorkflow.triagePosProb 7 +
      exp4ExampleWorkflow.triagePosProb 8 := by
    simp [Fin.sum_univ_succ]
    ring
  rw [TriageWorkflow.allPosProb_def, huniv, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  norm_num

/-- Concrete verification of Experiment 4 outcomes on `exp4ExampleWorkflow` at $\rho = 0.8$
(§5.4 line 407): untriaged Group-2 Condition D (`3`) achieves strict wait-time savings
($\Delta W_3 < 0$) under both preemptive and non-preemptive priority protocols via accidental FP
calls by AI-C and AI-E, while untriaged Group-3 Condition F (`5`) incurs strict delay
($\Delta W_5 > 0$) and Kleinrock work conservation holds for heterogeneous reading times. -/
theorem exp4_example_outcomes :
    exp4ExampleWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        defaultArrivalRate 3 < 0 ∧
      exp4ExampleWorkflow.nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        defaultArrivalRate 3 < 0 ∧
      0 < exp4ExampleWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        defaultArrivalRate 5 ∧
      (∑ k : Fin 9,
          exp4ExampleWorkflow.classPosTraffic (fun j ↦ 20 + (j : ℝ)) (fun g ↦ 25 + (g : ℝ))
            (1 / 100) k *
          exp4ExampleWorkflow.nonPreempHierPosWait (fun j ↦ 20 + (j : ℝ)) (fun g ↦ 25 + (g : ℝ))
            (1 / 100) k) +
        exp4ExampleWorkflow.classNegTraffic (fun j ↦ 20 + (j : ℝ)) (fun g ↦ 25 + (g : ℝ))
          (1 / 100) *
          exp4ExampleWorkflow.nonPreempHierNegWait (fun j ↦ 20 + (j : ℝ)) (fun g ↦ 25 + (g : ℝ))
            (1 / 100) =
        exp4ExampleWorkflow.trafficIntensity (fun j ↦ 20 + (j : ℝ)) (fun g ↦ 25 + (g : ℝ))
          (1 / 100) *
          exp4ExampleWorkflow.fifoMeanWait (fun j ↦ 20 + (j : ℝ)) (fun g ↦ 25 + (g : ℝ))
            (1 / 100) := by
  have hgd1 : exp4ExampleWorkflow.groupDiseases 1 = {2, 3, 4} := by
    ext k; fin_cases k <;> simp [exp4ExampleWorkflow]
  have hinact3 : exp4ExampleWorkflow.IsInactiveAI 3 := by simp [exp4ExampleWorkflow]
  have hg3 : 0 < exp4ExampleWorkflow.groupProb (exp4ExampleWorkflow.groupOf 3) := by
    norm_num [exp4ExampleWorkflow]
  have hπ3 : 0 < exp4ExampleWorkflow.prevalence 3 := by norm_num [exp4ExampleWorkflow]
  have hall_pos : 0 < exp4ExampleWorkflow.allPosProb := by
    rw [exp4Example_allPosProb]; norm_num
  have hall_lt1 : exp4ExampleWorkflow.allPosProb < 1 := by
    rw [exp4Example_allPosProb]; norm_num
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hlam : (0 : ℝ) < defaultArrivalRate := by rw [defaultArrivalRate_def]; norm_num
  have hρ : defaultArrivalRate * brainReadTime < 1 := by
    rw [defaultArrivalRate_def, brainReadTime_def]; norm_num
  obtain ⟨-, -, -, hp3_iff, hnp3_iff⟩ := exp4_condD_accidental_fp_iff exp4ExampleWorkflow hgd1
    hinact3 hg3 hπ3 hall_pos hall_lt1 hS hlam hρ
  have hfp_gt : exp4ExampleWorkflow.allPosProb <
      1 - exp4ExampleWorkflow.spec 2 * exp4ExampleWorkflow.spec 4 := by
    rw [exp4Example_allPosProb]; norm_num [exp4ExampleWorkflow]
  have hg5 : 0 < exp4ExampleWorkflow.groupProb (exp4ExampleWorkflow.groupOf 5) := by
    norm_num [exp4ExampleWorkflow]
  have hπ5 : 0 < exp4ExampleWorkflow.prevalence 5 := by norm_num [exp4ExampleWorkflow]
  have hgd2 : exp4ExampleWorkflow.groupDiseases 2 = {5, 6} := by
    ext k; fin_cases k <;> simp [exp4ExampleWorkflow]
  have hc5n : (exp4ExampleWorkflow.caseMeasure[|exp4ExampleWorkflow.diseasedEvent 5]).real
      exp4ExampleWorkflow.triageNegEvent = 1 := by
    have her : (exp4ExampleWorkflow.groupDiseases (exp4ExampleWorkflow.groupOf 5)).erase 5 =
        {6} := by
      change (exp4ExampleWorkflow.groupDiseases 2).erase 5 = {6}
      rw [hgd2]; ext k; fin_cases k <;> simp
    rw [exp4ExampleWorkflow.cond_triageNeg_diseased_eq hg5 hπ5, her, Finset.prod_singleton]
    norm_num [exp4ExampleWorkflow]
  have hc5pos : ∀ i : Fin 9,
      (exp4ExampleWorkflow.caseMeasure[|exp4ExampleWorkflow.diseasedEvent 5]).real
        (exp4ExampleWorkflow.triagePosEvent i) = 0 := by
    intro i
    have hpart := exp4ExampleWorkflow.sum_cond_triagePos_add_cond_triageNeg_diseased hg5 hπ5
    rw [hc5n] at hpart
    have hsum0 : (∑ k : Fin 9,
        (exp4ExampleWorkflow.caseMeasure[|exp4ExampleWorkflow.diseasedEvent 5]).real
          (exp4ExampleWorkflow.triagePosEvent k)) = 0 := by linarith
    exact le_antisymm (by
      have := Finset.single_le_sum
        (f := fun m ↦
          (exp4ExampleWorkflow.caseMeasure[|exp4ExampleWorkflow.diseasedEvent 5]).real
            (exp4ExampleWorkflow.triagePosEvent m))
        (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ i)
      linarith) measureReal_nonneg
  have hprio_neg := preempPrioNegWait_const exp4ExampleWorkflow hS defaultArrivalRate hall_lt1
  have hp5_pos : 0 < exp4ExampleWorkflow.preempPrioWaitDiff (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) defaultArrivalRate 5 := by
    rw [TriageWorkflow.preempPrioWaitDiff_def, TriageWorkflow.preempPrioDiseasedWait_def,
      exp4ExampleWorkflow.diseasedMeanWait_sub_const _ _ _ hg5 hπ5]
    simp_rw [hc5pos, mul_zero, Finset.sum_const_zero, zero_add, hc5n, mul_one]
    rw [hprio_neg, TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def,
      (exp4ExampleWorkflow.fifoMeanWait_const hS defaultArrivalRate).2, exp4Example_allPosProb,
      brainReadTime_def, defaultArrivalRate_def]
    norm_num
  have hDis_het : ∀ j : Fin 9, 0 < (20 + (j : ℝ)) := fun _ ↦ by positivity
  have hNonDis_het : ∀ g : Fin 5, 0 < (25 + (g : ℝ)) := fun _ ↦ by positivity
  have hρ_het : exp4ExampleWorkflow.trafficIntensity (fun j ↦ 20 + (j : ℝ))
      (fun g ↦ 25 + (g : ℝ)) (1 / 100) < 1 := by
    have hs1 : (∑ j : Fin 9, exp4ExampleWorkflow.groupProb (exp4ExampleWorkflow.groupOf j) *
        exp4ExampleWorkflow.prevalence j * (20 + (j : ℝ))) ≤
        ∑ _j : Fin 9, (1 / 5 : ℝ) * (1 / 10) * 30 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj : (j : ℝ) ≤ 8 := by exact_mod_cast Fin.is_le j
      norm_num [exp4ExampleWorkflow]; linarith
    have hs2 : (∑ g : Fin 5, exp4ExampleWorkflow.groupProb g *
        exp4ExampleWorkflow.nonDiseasedGroupFrac g * (25 + (g : ℝ))) ≤
        ∑ _g : Fin 5, (1 / 5 : ℝ) * 1 * 30 := by
      refine Finset.sum_le_sum fun g _ ↦ ?_
      have hg_le : (g : ℝ) ≤ 4 := by exact_mod_cast Fin.is_le g
      have hnd_le : exp4ExampleWorkflow.nonDiseasedGroupFrac g ≤ 1 := by
        rw [TriageWorkflow.nonDiseasedGroupFrac_def]
        linarith [Finset.sum_nonneg fun j (_ : j ∈ exp4ExampleWorkflow.groupDiseases g) ↦
          exp4ExampleWorkflow.prevalence_nonneg j]
      have hgp : exp4ExampleWorkflow.groupProb g = 1 / 5 := rfl
      rw [hgp]
      nlinarith [exp4ExampleWorkflow.nonDiseasedGroupFrac_nonneg g]
    have hs1_val : (∑ _j : Fin 9, (1 / 5 : ℝ) * (1 / 10) * 30) = 27 / 5 := by simp; norm_num
    have hs2_val : (∑ _g : Fin 5, (1 / 5 : ℝ) * 1 * 30) = 30 := by simp
    rw [TriageWorkflow.trafficIntensity_def, exp4ExampleWorkflow.overallMeanRead_eq hDis_het
      hNonDis_het]
    linarith
  exact ⟨hp3_iff.mpr hfp_gt, hnp3_iff.mpr hfp_gt, hp5_pos,
    exp4ExampleWorkflow.sum_traffic_mul_nonPreempHierWait hDis_het hNonDis_het (by norm_num)
      hρ_het⟩

/-! ### 2. Concrete counterexample witnesses for `README.md#formalization-notes`
(`arXiv:2510.27104v1`) -/

/-- Counterexample for §3.1.1 Eq. (1) (line 136): on `exp1DefaultWorkflow` at `defaultArrivalRate`,
the verbatim harmonic-sum expression `printedEq1InvPosRate` over the active AI `{0}` strictly
exceeds the inverse Poisson superposition arrival rate $1 / \lambda_+ = 1 / (p_0^+ \lambda)$. -/
theorem errata_eq1_ne_poisson_superposition :
    1 / exp1DefaultWorkflow.allPosArrRate defaultArrivalRate <
      exp1DefaultWorkflow.printedEq1InvPosRate {0} defaultArrivalRate ∧
      exp1DefaultWorkflow.printedEq1InvPosRate {0} defaultArrivalRate ≠
        1 / exp1DefaultWorkflow.allPosArrRate defaultArrivalRate := by
  obtain ⟨hgrp0, hgp_cta, hgd, hprev0, hnd_frac, _, _, hall, hc_dis, hc_nd⟩ := exp1Default_probs
  have hlt_strict : 1 / exp1DefaultWorkflow.allPosArrRate defaultArrivalRate <
      exp1DefaultWorkflow.printedEq1InvPosRate {0} defaultArrivalRate := by
    rw [TriageWorkflow.allPosArrRate_def, hall, TriageWorkflow.printedEq1InvPosRate_def,
      Finset.sum_singleton, hgrp0, hgd, Finset.sum_singleton, hgrp0, hgp_cta, hprev0, hnd_frac,
      hc_dis, hc_nd, defaultArrivalRate_def]
    norm_num
  exact ⟨hlt_strict, hlt_strict.ne'⟩

/-- Counterexample for §3.1.2 line 145 vs line 148: on `exp2DefaultWorkflow` at
`defaultArrivalRate` for priority class `i = 1` (`AI-SDH`), the unweighted difference
$\overline{W_L^+} - \overline{W_H^+}$ (line 145) strictly underestimates the prevalence-weighted
mean wait-time $(\overline{W_L^+} \pi_L^+ - \overline{W_H^+} \pi_H^+) / \pi_{a_i}^+$ (line 148). -/
theorem errata_line145_ne_line148 :
    exp2DefaultWorkflow.printedLine145PosWait brainReadTime defaultArrivalRate 1 <
      exp2DefaultWorkflow.preempHierPosWait brainReadTime defaultArrivalRate 1 ∧
      exp2DefaultWorkflow.printedLine145PosWait brainReadTime defaultArrivalRate 1 ≠
        exp2DefaultWorkflow.preempHierPosWait brainReadTime defaultArrivalRate 1 := by
  obtain ⟨_, _, _, hp0, hp1, hall⟩ := exp2Default_probs
  have hH1 : exp2DefaultWorkflow.triageSetPosProb (Finset.univ.filter (· < (1 : Fin 2))) =
      228525 / 4000000 := by
    have hf : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by ext k; fin_cases k <;> simp
    rw [exp2DefaultWorkflow.triageSetPosProb_eq_sum, hf, Finset.sum_singleton, hp0]
  have hL1 : exp2DefaultWorkflow.triageSetPosProb (Finset.univ.filter (· ≤ (1 : Fin 2))) =
      924339 / 4000000 := by
    have hf : Finset.univ.filter (· ≤ (1 : Fin 2)) = Finset.univ := by ext k; fin_cases k <;> simp
    rw [exp2DefaultWorkflow.triageSetPosProb_eq_sum, hf, ← TriageWorkflow.allPosProb_def, hall]
  have hlt_strict :
      exp2DefaultWorkflow.printedLine145PosWait brainReadTime defaultArrivalRate 1 <
        exp2DefaultWorkflow.preempHierPosWait brainReadTime defaultArrivalRate 1 := by
    rw [TriageWorkflow.printedLine145PosWait_def, TriageWorkflow.preempHierPosWait_def, hH1, hL1,
      hp1, preempModel1PosWait_def, preempModel1PosWait_def, brainReadTime_def,
      defaultArrivalRate_def]
    norm_num
  exact ⟨hlt_strict, hlt_strict.ne⟩

/-- Counterexample for §3.1.3 Eq. (2)–(3) (lines 161 & 165): on `exp1DefaultWorkflow` at
`defaultArrivalRate`, the printed expressions `printedEq2PosWait` and `printedEq3NegWait` (which
are the preemptive-resume formulas of Raicu et al. Eqs. 2 & 7) differ strictly from the 2-class
non-preemptive Cobham wait-times `nonPreempPrioPosWait` and `nonPreempPrioNegWait`. -/
theorem errata_eq2_eq3_ne_nonpreemptive :
    exp1DefaultWorkflow.printedEq2PosWait (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        defaultArrivalRate ≠
      exp1DefaultWorkflow.nonPreempPrioPosWait (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        defaultArrivalRate ∧
      exp1DefaultWorkflow.printedEq3NegWait (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        defaultArrivalRate ≠
        exp1DefaultWorkflow.nonPreempPrioNegWait (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          defaultArrivalRate := by
  obtain ⟨_, _, _, _, _, hp0, hp1, hall, _, _⟩ := exp1Default_probs
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hnum : exp1DefaultWorkflow.pkSecondMomentNum (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) defaultArrivalRate =
      defaultArrivalRate * (2 * brainReadTime ^ 2) := by
    rw [exp1DefaultWorkflow.pkSecondMomentNum_eq_overall (fun _ ↦ hS) (fun _ ↦ hS),
      (exp1DefaultWorkflow.overallMoments_const hS).2]
  have hpos_tr : exp1DefaultWorkflow.allPosTraffic (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) defaultArrivalRate =
      (228525 / 4000000) * (defaultArrivalRate * brainReadTime) := by
    rw [TriageWorkflow.allPosTraffic_def, Fin.sum_univ_two, TriageWorkflow.classPosTraffic_def,
      TriageWorkflow.classPosTraffic_def, TriageWorkflow.classPosArrRate_def,
      TriageWorkflow.classPosArrRate_def,
      (exp1DefaultWorkflow.classPosMoments_const hS (i := 0) (by rw [hp0]; norm_num)).1,
      hp0, hp1, zero_mul, zero_mul, add_zero]
    ring
  have htot := exp1DefaultWorkflow.allPosTraffic_add_classNegTraffic (fun _ ↦ hS) (fun _ ↦ hS)
    defaultArrivalRate
  rw [(exp1DefaultWorkflow.fifoMeanWait_const hS defaultArrivalRate).1] at htot
  have hmn : exp1DefaultWorkflow.allPosMeanRead (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) = brainReadTime := by
    rw [TriageWorkflow.allPosMeanRead_def, Fin.sum_univ_two,
      (exp1DefaultWorkflow.classPosMoments_const hS (i := 0) (by rw [hp0]; norm_num)).1,
      hall, hp0, hp1, zero_mul, add_zero, mul_div_cancel_left₀ _ (by norm_num)]
  have hneg_pos : 0 < exp1DefaultWorkflow.triageNegProb := by
    rw [exp1DefaultWorkflow.triageNegProb_eq_one_sub_sum, ← TriageWorkflow.allPosProb_def, hall]
    norm_num
  constructor
  · rw [TriageWorkflow.printedEq2PosWait_def, TriageWorkflow.nonPreempPrioPosWait_def,
      hmn, hnum, hpos_tr, brainReadTime_def, defaultArrivalRate_def]
    norm_num
  · rw [TriageWorkflow.printedEq3NegWait_def, TriageWorkflow.nonPreempPrioNegWait_def,
      TriageWorkflow.nonPreempHierNegWait_def, htot,
      (exp1DefaultWorkflow.classNegMoments_const hS hneg_pos).1, hmn, hnum]
    have hsub : 1 - exp1DefaultWorkflow.allPosTraffic (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) defaultArrivalRate -
        exp1DefaultWorkflow.classNegTraffic (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          defaultArrivalRate = 1 - defaultArrivalRate * brainReadTime := by linarith
    rw [hsub, hpos_tr, brainReadTime_def, defaultArrivalRate_def]
    norm_num

/-- Counterexample for §4.2 Table 1 (`\label{tab1}`, line 280): the displayed SDH fraction
`(735 + 1368) / (3716 + 628) = 701 / 1448` does not equal the stated parameter `sdhPrev = 0.21`. -/
theorem errata_tab1_sdh_fraction :
    ((735 + 1368 : ℝ) / (3716 + 628)) = 701 / 1448 ∧
      ((735 + 1368 : ℝ) / (3716 + 628)) ≠ sdhPrev := by
  rw [sdhPrev_def]; norm_num

/-- Counterexample for §2.2 line 108 vs §3.2, §4.2, and Appendices A.1–A.3: on
`exp2DefaultWorkflow`, the overall queue marginal probability
$\mathbb{P}(\text{diseased LVO}) = g_{\mathrm{CTA}} \pi_{\mathrm{LVO}} = 0.0375$ differs strictly
from the within-group prevalence $\pi_{\mathrm{LVO}} = 0.125$. -/
theorem errata_within_vs_overall_prev :
    exp2DefaultWorkflow.caseMeasure.real (exp2DefaultWorkflow.diseasedEvent 0) = 3 / 80 ∧
      exp2DefaultWorkflow.prevalence 0 = 1 / 8 ∧
      exp2DefaultWorkflow.caseMeasure.real (exp2DefaultWorkflow.diseasedEvent 0) ≠
        exp2DefaultWorkflow.prevalence 0 := by
  obtain ⟨hgrp0, hgp_cta, hprev0, _, _, _⟩ := exp2Default_probs
  rw [exp2DefaultWorkflow.measureReal_diseasedEvent 0, hgrp0, hgp_cta, hprev0]
  norm_num

/-- Counterexample for §5.2 line 362 (*"Note that, at the default AI-LVO operating point, the mean
time-savings of LVO patients is always above (and, in some cases, the same as) that of SDH in the
hierarchical setting regardless of where the AI-SDH operating point is"*): at default AI-LVO,
$\rho = 0.8$ (`defaultArrivalRate`), and operating point $u = 0.215$ along the calibrated OpenFDA
AI-SDH binormal ROC curve (`exp2SdhRoc (215 / 1000)`), SDH achieves strictly more negative wait-time
difference (greater savings) than LVO in the preemptive hierarchical workflow:
$\Delta W_{\mathrm{SDH}} < \Delta W_{\mathrm{LVO}}$. -/
theorem errata_exp2_hier_lvo_not_always_above_sdh :
    (exp2SdhRoc (215 / 1000)).preempHierWaitDiff brainReadTime defaultArrivalRate 1 <
      (exp2SdhRoc (215 / 1000)).preempHierWaitDiff brainReadTime defaultArrivalRate 0 := by
  have hu : (215 / 1000 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  rw [exp2SdhRoc_eq hu]
  set u : ℝ := 215 / 1000
  set s : ℝ := sdhRocCurve u
  have hs_gt : (987 / 1000 : ℝ) < s := sdhRocCurve_point_gt
  have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := by
    rw [show s = binormalRocCurve sdhBinormalSep u from sdhRocCurve_def u]
    exact binormalRocCurve_mem_Icc sdhBinormalSep u
  have hsp_Icc : 1 - u ∈ Set.Icc (0 : ℝ) 1 := by norm_num [u]
  set W := exp2SdhRocWorkflow u hu
  have hW : exp2Workflow fdaLvoSens fdaLvoSpec s (1 - u)
      fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hs_Icc hsp_Icc = W :=
    (exp2SdhRocWorkflow_eq u hu).symm
  obtain ⟨hp0_eq, hp1_eq, -⟩ := exp2_probs_and_routing fdaLvoSens fdaLvoSpec s (1 - u)
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hs_Icc hsp_Icc
  rw [hW] at hp0_eq hp1_eq
  have hp0_val : W.triagePosProb 0 = 228525 / 4000000 := by
    rw [hp0_eq, fdaLvoSens_def, fdaLvoSpec_def]; norm_num
  have hp1_eq' : W.triagePosProb 1 = (147 / 1000) * s + 118895 / 1000000 := by
    rw [hp1_eq]; norm_num [u]; ring
  have hall_eq : W.allPosProb = (147 / 1000) * s + 17602625 / 100000000 := by
    rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_two, hp0_val, hp1_eq']; ring
  have hp0_pos : 0 < W.triagePosProb 0 := by rw [hp0_val]; norm_num
  have hp1_pos : 0 < W.triagePosProb 1 := by rw [hp1_eq']; linarith [hs_Icc.1]
  have hall_lt1 : W.allPosProb < 1 := by rw [hall_eq]; linarith [hs_Icc.2]
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hlam : (0 : ℝ) < defaultArrivalRate := by rw [defaultArrivalRate_def]; norm_num
  have hρ_eq : defaultArrivalRate * brainReadTime = 4 / 5 := by
    rw [defaultArrivalRate_def, brainReadTime_def]; norm_num
  have hρ : defaultArrivalRate * brainReadTime < 1 := by linarith
  obtain ⟨-, -, hh0, hh1⟩ := exp2_preemp_waitDiff_formulas fdaLvoSens fdaLvoSpec s (1 - u)
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hs_Icc hsp_Icc
    (by rwa [hW]) (by rwa [hW]) (by rwa [hW]) hlam hρ
  rw [hW, hρ_eq] at hh0 hh1
  rw [hh0, hh1]
  have h1ρ : (0 : ℝ) < 1 - 4 / 5 := by norm_num
  have h1p0 : 0 < 1 - W.triagePosProb 0 * (4 / 5) := by rw [hp0_val]; norm_num
  have h1pall : 0 < 1 - W.allPosProb * (4 / 5) := by linarith [hall_lt1, W.allPosProb_nonneg]
  have hden : 0 < (1 - W.triagePosProb 0 * (4 / 5)) * (1 - W.allPosProb * (4 / 5)) *
      (1 - 4 / 5) :=
    mul_pos (mul_pos h1p0 h1pall) h1ρ
  rw [← sub_neg]
  have halg_gen : ∀ (S p₀ pa se lvo ρ : ℝ),
      1 - ρ ≠ 0 → 1 - ρ * p₀ ≠ 0 → 1 - ρ * pa ≠ 0 →
      S * ρ * (pa + se * (p₀ - 1) - p₀ * pa * ρ) / ((1 - p₀ * ρ) * (1 - pa * ρ) * (1 - ρ)) -
        S * (lvo * (1 / (1 - p₀ * ρ) - 1) +
          (1 - lvo) * ((pa * ρ / (1 - pa * ρ) + ρ) / (1 - ρ)) - ρ / (1 - ρ)) =
        S * (ρ * (pa + se * (p₀ - 1) - p₀ * pa * ρ) -
            lvo * p₀ * ρ * (1 - pa * ρ) * (1 - ρ) -
            (1 - lvo) * (1 - p₀ * ρ) * (pa * ρ + ρ * (1 - pa * ρ)) +
            ρ * (1 - p₀ * ρ) * (1 - pa * ρ)) /
          ((1 - p₀ * ρ) * (1 - pa * ρ) * (1 - ρ)) := by
    intro S p₀ pa se lvo ρ ha hb' hc'
    field_simp [ha, hb', hc']; ring
  have halg :
      brainReadTime * (4 / 5) * (W.allPosProb + s * (W.triagePosProb 0 - 1) -
          W.triagePosProb 0 * W.allPosProb * (4 / 5)) /
        ((1 - W.triagePosProb 0 * (4 / 5)) * (1 - W.allPosProb * (4 / 5)) * (1 - 4 / 5)) -
      brainReadTime * (fdaLvoSens * (1 / (1 - W.triagePosProb 0 * (4 / 5)) - 1) +
        (1 - fdaLvoSens) * ((W.allPosProb * (4 / 5) / (1 - W.allPosProb * (4 / 5)) + 4 / 5) /
          (1 - 4 / 5)) - 4 / 5 / (1 - 4 / 5)) =
      (-(138440931 / 12500000000) - (274714473 / 12500000) * (s - 987 / 1000)) /
        ((1 - W.triagePosProb 0 * (4 / 5)) * (1 - W.allPosProb * (4 / 5)) * (1 - 4 / 5)) := by
    have hb' : 1 - (4 / 5 : ℝ) * W.triagePosProb 0 ≠ 0 := by rw [mul_comm]; exact h1p0.ne'
    have hc' : 1 - (4 / 5 : ℝ) * W.allPosProb ≠ 0 := by rw [mul_comm]; exact h1pall.ne'
    rw [halg_gen brainReadTime (W.triagePosProb 0) W.allPosProb s fdaLvoSens (4 / 5)
      h1ρ.ne' hb' hc']
    congr 1
    rw [hp0_val, hall_eq, fdaLvoSens_def, brainReadTime_def]
    ring
  rw [halg]
  exact div_neg_of_neg_of_pos (by nlinarith [hs_gt]) hden

end Papers.arxiv_2510_27104
