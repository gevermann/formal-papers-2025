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

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2510_27104.ConditionalProbability

/-!
# Bayesian Priority-to-Subgroup Wait-Time Conversion (Appendix A.3)

Formalization under standard Lean axioms of the Bayesian priority-to-subgroup routing probabilities
and Bochner conditional-expectation wait-time conversion for diseased subgroups, non-diseased image
group subgroups, and the overall queue (§3.1 line 128 and Appendix A.3) of
Michelle Mastrianni, Rucha Deshpande, Frank W. Samuelson, and Yee Lam Elim Thompson, *A
Quantitative Framework to Predict Wait-Time Impacts Due to AI-Triage Devices in a Multi-AI,
Multi-Disease Workflow* (`arXiv:2510.27104v1`).

## Main declarations

- `TriageWorkflow.cond_triagePos_diseased`, `TriageWorkflow.cond_triageNeg_diseased`,
  `TriageWorkflow.sum_cond_triagePos_add_cond_triageNeg_diseased`: Appendix A.3 Bayes' theorem
  identities and conditional routing partition for any disease subgroup $b_j$.
- `TriageWorkflow.cond_triagePos_nonDiseasedGroup_of_eq`,
  `TriageWorkflow.cond_triagePos_nonDiseasedGroup_of_ne`,
  `TriageWorkflow.cond_triageNeg_nonDiseasedGroup`,
  `TriageWorkflow.sum_cond_triagePos_add_cond_triageNeg_nonDiseasedGroup`: conditional routing
  identities for non-diseased scans in image group $g$ (§3.1 line 128).
- `TriageWorkflow.caseWaitFun`, `TriageWorkflow.diseasedMeanWait`,
  `TriageWorkflow.diseasedMeanWait_eq`, `TriageWorkflow.diseasedMeanWait_sub_const`: Bochner
  conditional-expectation derivation of $\overline{W_j}$ (Appendix A.3 line 533).
- `TriageWorkflow.nonDiseasedGroupMeanWait`, `TriageWorkflow.nonDiseasedGroupMeanWait_eq`,
  `TriageWorkflow.overallMeanWait`, `TriageWorkflow.overallMeanWait_eq`: conditional non-diseased
  and unconditional workflow mean wait-time conversions.

## Source correspondence

Anchored to `main.tex` (`arXiv:2510.27104v1`):
- §3.1 (`\label{sec:theory}`, line 128): conversion from AI-positive and AI-negative priority
  wait-times to diseased and non-diseased subgroup wait-times.
- Appendix A.3 (`\label{App:waittime}`, lines 516–535): Bayes' theorem identities for
  $\mathbb{P}(a_i^+ \mid b_j)$ and $\mathbb{P}(a^- \mid b_j)$ and mean wait-time formula
  $\overline{W_j}$.

## Formalization Notes

In Appendix A.3 line 533, the summation is written $\sum_{i=0}^N \overline{W_{a_i}^+} \cdots$ with
lower index `0`, whereas $A = \{a_1, \dots, a_N\}$ is `1`-indexed throughout §2.1 and Appendix A.1;
formalized cleanly over `Fin N`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2510_27104

universe u

section SubgroupWaitTime

private lemma mul_cond_measureReal_eq_inter {G : Type u} {N : ℕ}
    (μ : Measure (CaseOutcome G N)) [IsFiniteMeasure μ] (s t : Set (CaseOutcome G N)) :
    (μ[|s]).real t * μ.real s = μ.real (t ∩ s) := by
  by_cases hs : μ.real s = 0
  · have h0 : μ s = 0 :=
      (ENNReal.toReal_eq_zero_iff (μ s)).mp hs |>.resolve_right (measure_ne_top μ s)
    have hinter : μ (t ∩ s) = 0 := measure_mono_null Set.inter_subset_right h0
    simp [hs, measureReal_def, hinter]
  · rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, Set.inter_comm]
    field_simp [hs]

private lemma integral_caseWait_measure {G : Type u} [Finite G] {N : ℕ}
    (μ : Measure (CaseOutcome G N)) [IsFiniteMeasure μ]
    (sPos : Fin N → Set (CaseOutcome G N)) (sNeg : Set (CaseOutcome G N))
    (wPos : Fin N → ℝ) (wNeg : ℝ) :
    (∫ ω, ((∑ i : Fin N, (sPos i).indicator (fun _ ↦ wPos i) ω) +
        sNeg.indicator (fun _ ↦ wNeg) ω) ∂μ) =
      (∑ i : Fin N, wPos i * μ.real (sPos i)) + wNeg * μ.real sNeg := by
  classical
  let _ := Fintype.ofFinite G
  have hsum : ∀ s : Finset (Fin N),
      (∫ ω, ∑ i ∈ s, (sPos i).indicator (fun _ ↦ wPos i) ω ∂μ) =
        ∑ i ∈ s, wPos i * μ.real (sPos i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add Integrable.of_finite Integrable.of_finite, ih,
        integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_comm]
  rw [integral_add Integrable.of_finite Integrable.of_finite, hsum Finset.univ,
    integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_comm]

variable {G : Type u} [Fintype G] {N : ℕ}

/-! ### 1. Bayes' theorem and conditional routing given disease $b_j$ (Appendix A.3) -/

/-- Any conditional probability of `W.triagePosEvent i` vanishes whenever $p_i^+ = 0$. -/
theorem TriageWorkflow.cond_triagePos_eq_zero_of_triagePosProb_eq_zero (W : TriageWorkflow G N)
    {i : Fin N} (hi : W.triagePosProb i = 0) (E : Set (CaseOutcome G N)) :
    (W.caseMeasure[|E]).real (W.triagePosEvent i) = 0 := by
  rw [TriageWorkflow.triagePosProb_def, measureReal_def] at hi
  have h0 : W.caseMeasure (W.triagePosEvent i) = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hi |>.resolve_right (measure_ne_top _ _)
  have hinter : W.caseMeasure (E ∩ W.triagePosEvent i) = 0 :=
    measure_mono_null Set.inter_subset_right h0
  simp [measureReal_def, cond_apply MeasurableSet.of_discrete, hinter]

/-- Bayes' theorem for $\mathbb{P}(a_i^+ \mid \text{diseased } b_j)$. -/
theorem TriageWorkflow.cond_triagePos_diseased (W : TriageWorkflow G N) (i j : Fin N) :
    (W.caseMeasure[|W.diseasedEvent j]).real (W.triagePosEvent i) =
      (W.caseMeasure[|W.triagePosEvent i]).real (W.diseasedEvent j) * W.triagePosProb i /
        (W.groupProb (W.groupOf j) * W.prevalence j) := by
  rw [TriageWorkflow.triagePosProb_def,
    mul_cond_measureReal_eq_inter W.caseMeasure (W.triagePosEvent i) (W.diseasedEvent j),
    measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, W.measureReal_diseasedEvent j, div_eq_inv_mul]

/-- Closed-form routing probability $\mathbb{P}(a_j^+ \mid \text{diseased } b_j)$ when
$g_{\mathrm{grp}(j)} > 0$ and $\pi_j > 0$. -/
theorem TriageWorkflow.cond_triagePos_diseased_self (W : TriageWorkflow G N) {j : Fin N}
    (hg : 0 < W.groupProb (W.groupOf j)) (hπ : 0 < W.prevalence j) :
    (W.caseMeasure[|W.diseasedEvent j]).real (W.triagePosEvent j) =
      W.sens j * ∏ k ∈ (W.groupDiseases (W.groupOf j)).filter (· < j), W.spec k := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, W.measureReal_diseasedEvent j,
    W.measureReal_diseased_inter_triagePos_self j]
  field_simp [hg.ne', hπ.ne']

/-- Closed-form routing probability $\mathbb{P}(a_i^+ \mid \text{diseased } b_j)$ when $i < j$ in
the same image group, $g_{\mathrm{grp}(j)} > 0$, and $\pi_j > 0$. -/
theorem TriageWorkflow.cond_triagePos_diseased_of_lt (W : TriageWorkflow G N) {i j : Fin N}
    (hgrp : W.groupOf j = W.groupOf i) (hij : i < j)
    (hg : 0 < W.groupProb (W.groupOf j)) (hπ : 0 < W.prevalence j) :
    (W.caseMeasure[|W.diseasedEvent j]).real (W.triagePosEvent i) =
      (1 - W.spec i) * ∏ k ∈ (W.groupDiseases (W.groupOf i)).filter (· < i), W.spec k := by
  have hg' : W.groupProb (W.groupOf i) ≠ 0 := hgrp ▸ hg.ne'
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, W.measureReal_diseasedEvent j,
    W.measureReal_diseased_inter_triagePos_of_gt hgrp hij, hgrp]
  field_simp [hg', hπ.ne']

/-- Closed-form routing probability $\mathbb{P}(a_i^+ \mid \text{diseased } b_j)$ when $j < i$ in
the same image group, $g_{\mathrm{grp}(j)} > 0$, and $\pi_j > 0$. -/
theorem TriageWorkflow.cond_triagePos_diseased_of_gt (W : TriageWorkflow G N) {i j : Fin N}
    (hgrp : W.groupOf j = W.groupOf i) (hji : j < i)
    (hg : 0 < W.groupProb (W.groupOf j)) (hπ : 0 < W.prevalence j) :
    (W.caseMeasure[|W.diseasedEvent j]).real (W.triagePosEvent i) =
      (1 - W.sens j) * (1 - W.spec i) *
        ∏ k ∈ (W.groupDiseases (W.groupOf i)).filter (fun k ↦ k < i ∧ k ≠ j), W.spec k := by
  have hg' : W.groupProb (W.groupOf i) ≠ 0 := hgrp ▸ hg.ne'
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, W.measureReal_diseasedEvent j,
    W.measureReal_diseased_inter_triagePos_of_lt hgrp hji, hgrp]
  field_simp [hg', hπ.ne']

/-- Routing probability $\mathbb{P}(a_i^+ \mid \text{diseased } b_j) = 0$ when $a_i$ and $b_j$
belong to distinct image groups. -/
theorem TriageWorkflow.cond_triagePos_diseased_of_ne_group (W : TriageWorkflow G N) {i j : Fin N}
    (hgrp : W.groupOf j ≠ W.groupOf i) :
    (W.caseMeasure[|W.diseasedEvent j]).real (W.triagePosEvent i) = 0 := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    W.measureReal_diseased_inter_triagePos_of_ne_group hgrp, mul_zero]

/-- Bayes' theorem for $\mathbb{P}(a^- \mid \text{diseased } b_j)$. -/
theorem TriageWorkflow.cond_triageNeg_diseased (W : TriageWorkflow G N) (j : Fin N) :
    (W.caseMeasure[|W.diseasedEvent j]).real W.triageNegEvent =
      (W.caseMeasure[|W.triageNegEvent]).real (W.diseasedEvent j) * W.triageNegProb /
        (W.groupProb (W.groupOf j) * W.prevalence j) := by
  rw [TriageWorkflow.triageNegProb_def,
    mul_cond_measureReal_eq_inter W.caseMeasure W.triageNegEvent (W.diseasedEvent j),
    measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, W.measureReal_diseasedEvent j, div_eq_inv_mul]

/-- Closed-form routing probability $\mathbb{P}(a^- \mid \text{diseased } b_j)$ when
$g_{\mathrm{grp}(j)} > 0$ and $\pi_j > 0$. -/
theorem TriageWorkflow.cond_triageNeg_diseased_eq (W : TriageWorkflow G N) {j : Fin N}
    (hg : 0 < W.groupProb (W.groupOf j)) (hπ : 0 < W.prevalence j) :
    (W.caseMeasure[|W.diseasedEvent j]).real W.triageNegEvent =
      (1 - W.sens j) * ∏ k ∈ (W.groupDiseases (W.groupOf j)).erase j, W.spec k := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, W.measureReal_diseasedEvent j,
    W.measureReal_diseased_inter_triageNeg j]
  field_simp [hg.ne', hπ.ne']

private lemma sum_cond_partition (W : TriageWorkflow G N) {E : Set (CaseOutcome G N)}
    (hpos : 0 < W.caseMeasure.real E) :
    (∑ i : Fin N, (W.caseMeasure[|E]).real (W.triagePosEvent i)) +
      (W.caseMeasure[|E]).real W.triageNegEvent = 1 := by
  have hne : W.caseMeasure E ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hpos
  have : IsProbabilityMeasure (W.caseMeasure[|E]) := cond_isProbabilityMeasure hne
  have huniv : (W.caseMeasure[|E]).real Set.univ = 1 := probReal_univ
  rw [← W.iUnion_triagePosEvent_union_triageNegEvent,
    measureReal_union
      (Set.disjoint_iUnion_left.mpr W.disjoint_triagePosEvent_triageNegEvent)
      MeasurableSet.of_discrete,
    measureReal_iUnion_fintype W.pairwise_disjoint_triagePosEvent
      (fun _ ↦ MeasurableSet.of_discrete)] at huniv
  exact huniv

/-- Conditional priority-class probabilities given disease $b_j$ sum to `1` whenever
$g_{\mathrm{grp}(j)} > 0$ and $\pi_j > 0$. -/
theorem TriageWorkflow.sum_cond_triagePos_add_cond_triageNeg_diseased (W : TriageWorkflow G N)
    {j : Fin N} (hg : 0 < W.groupProb (W.groupOf j)) (hπ : 0 < W.prevalence j) :
    (∑ i : Fin N, (W.caseMeasure[|W.diseasedEvent j]).real (W.triagePosEvent i)) +
      (W.caseMeasure[|W.diseasedEvent j]).real W.triageNegEvent = 1 :=
  sum_cond_partition W (by rw [W.measureReal_diseasedEvent j]; exact mul_pos hg hπ)

/-! ### 2. Conditional routing given non-diseased group $g$ -/

/-- Marginal probability of a non-diseased scan in image group `g` equals
$g_g \cdot (1 - \sum_{j \in B_g} \pi_j)$. -/
theorem TriageWorkflow.measureReal_nonDiseasedGroupEvent (W : TriageWorkflow G N) (g : G) :
    W.caseMeasure.real (W.nonDiseasedGroupEvent g) = W.groupProb g * W.nonDiseasedGroupFrac g := by
  have hset : W.nonDiseasedGroupEvent g =
      {ω | ω.group = g ∧ ω.disease = none ∧
        (∀ k ∈ (∅ : Finset (Fin N)), ω.aiPos k = true) ∧
        (∀ k ∈ (∅ : Finset (Fin N)), ω.aiPos k = false)} := by ext ω; simp
  rw [hset, W.measureReal_group_disease_cylinder g none ∅ ∅ (Finset.disjoint_empty_left _),
    Finset.prod_empty, Finset.prod_empty, mul_one, mul_one, W.statusProb_none]

/-- Closed-form routing probability $\mathbb{P}(a_i^+ \mid \mathrm{ND}, \text{group } g)$ when
`W.groupOf i = g`, $g_g > 0$, and non-diseased fraction is positive. -/
theorem TriageWorkflow.cond_triagePos_nonDiseasedGroup_of_eq (W : TriageWorkflow G N)
    {g : G} {i : Fin N} (hgrp : W.groupOf i = g)
    (hg : 0 < W.groupProb g) (hnd : 0 < W.nonDiseasedGroupFrac g) :
    (W.caseMeasure[|W.nonDiseasedGroupEvent g]).real (W.triagePosEvent i) =
      (1 - W.spec i) * ∏ k ∈ (W.groupDiseases g).filter (· < i), W.spec k := by
  have heq : W.nonDiseasedGroupEvent g ∩ W.triagePosEvent i =
      W.nonDiseasedEvent ∩ W.triagePosEvent i := by
    ext ω
    simp only [Set.mem_inter_iff, mem_nonDiseasedGroupEvent_iff, mem_triagePosEvent_iff,
      mem_nonDiseasedEvent_iff, hgrp]
    tauto
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, W.measureReal_nonDiseasedGroupEvent g,
    heq, W.measureReal_nonDiseased_inter_triagePos i, hgrp]
  field_simp [hg.ne', hnd.ne']

/-- Routing probability $\mathbb{P}(a_i^+ \mid \mathrm{ND}, \text{group } g) = 0$ when
`W.groupOf i ≠ g`. -/
theorem TriageWorkflow.cond_triagePos_nonDiseasedGroup_of_ne (W : TriageWorkflow G N)
    {g : G} {i : Fin N} (hgrp : W.groupOf i ≠ g) :
    (W.caseMeasure[|W.nonDiseasedGroupEvent g]).real (W.triagePosEvent i) = 0 := by
  have hempty : W.nonDiseasedGroupEvent g ∩ W.triagePosEvent i = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, mem_nonDiseasedGroupEvent_iff, mem_triagePosEvent_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    exact hgrp (h2.symm.trans h1)
  simp [measureReal_def, cond_apply MeasurableSet.of_discrete, hempty]

/-- Closed-form routing probability $\mathbb{P}(a^- \mid \mathrm{ND}, \text{group } g)$ when
$g_g > 0$ and non-diseased fraction is positive. -/
theorem TriageWorkflow.cond_triageNeg_nonDiseasedGroup (W : TriageWorkflow G N) {g : G}
    (hg : 0 < W.groupProb g) (hnd : 0 < W.nonDiseasedGroupFrac g) :
    (W.caseMeasure[|W.nonDiseasedGroupEvent g]).real W.triageNegEvent =
      ∏ j ∈ W.groupDiseases g, W.spec j := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, W.measureReal_nonDiseasedGroupEvent g,
    W.measureReal_nonDiseasedGroup_inter_triageNeg g, ← W.nonDiseasedGroupFrac_def]
  field_simp [hg.ne', hnd.ne']

/-- Conditional priority-class probabilities given `W.nonDiseasedGroupEvent g` sum to `1` whenever
$g_g > 0$ and non-diseased fraction is positive. -/
theorem TriageWorkflow.sum_cond_triagePos_add_cond_triageNeg_nonDiseasedGroup
    (W : TriageWorkflow G N) {g : G} (hg : 0 < W.groupProb g)
    (hnd : 0 < W.nonDiseasedGroupFrac g) :
    (∑ i : Fin N, (W.caseMeasure[|W.nonDiseasedGroupEvent g]).real (W.triagePosEvent i)) +
      (W.caseMeasure[|W.nonDiseasedGroupEvent g]).real W.triageNegEvent = 1 :=
  sum_cond_partition W (by rw [W.measureReal_nonDiseasedGroupEvent g]; exact mul_pos hg hnd)

/-! ### 3. Bochner conditional and unconditional wait-time expectations -/

/-- Case-level assigned class mean wait-time on `CaseOutcome G N` induced by priority-class mean
wait-times `wPos : Fin N → ℝ` and AI-negative mean wait-time `wNeg : ℝ`. -/
noncomputable def TriageWorkflow.caseWaitFun (W : TriageWorkflow G N)
    (wPos : Fin N → ℝ) (wNeg : ℝ) (ω : CaseOutcome G N) : ℝ :=
  (∑ i : Fin N, (W.triagePosEvent i).indicator (fun _ ↦ wPos i) ω) +
    W.triageNegEvent.indicator (fun _ ↦ wNeg) ω

theorem TriageWorkflow.caseWaitFun_def (W : TriageWorkflow G N) (wPos : Fin N → ℝ) (wNeg : ℝ)
    (ω : CaseOutcome G N) :
    W.caseWaitFun wPos wNeg ω =
      (∑ i : Fin N, (W.triagePosEvent i).indicator (fun _ ↦ wPos i) ω) +
        W.triageNegEvent.indicator (fun _ ↦ wNeg) ω := by rfl

/-- Disease-subgroup mean wait-time $\overline{W_j}$ defined as the conditional Bochner expectation
of `W.caseWaitFun wPos wNeg` given `W.diseasedEvent j`. -/
noncomputable def TriageWorkflow.diseasedMeanWait (W : TriageWorkflow G N)
    (wPos : Fin N → ℝ) (wNeg : ℝ) (j : Fin N) : ℝ :=
  ∫ ω, W.caseWaitFun wPos wNeg ω ∂(W.caseMeasure[|W.diseasedEvent j])

theorem TriageWorkflow.diseasedMeanWait_def (W : TriageWorkflow G N)
    (wPos : Fin N → ℝ) (wNeg : ℝ) (j : Fin N) :
    W.diseasedMeanWait wPos wNeg j =
      ∫ ω, W.caseWaitFun wPos wNeg ω ∂(W.caseMeasure[|W.diseasedEvent j]) := by rfl

/-- Exact subgroup wait-time conversion formula:
$\overline{W_j} = \sum_{i=1}^N \overline{W_{a_i}^+} \mathbb{P}(a_i^+ \mid b_j) +
\overline{W^-} \mathbb{P}(a^- \mid b_j)$. -/
theorem TriageWorkflow.diseasedMeanWait_eq (W : TriageWorkflow G N)
    (wPos : Fin N → ℝ) (wNeg : ℝ) (j : Fin N) :
    W.diseasedMeanWait wPos wNeg j =
      (∑ i : Fin N, wPos i * (W.caseMeasure[|W.diseasedEvent j]).real (W.triagePosEvent i)) +
        wNeg * (W.caseMeasure[|W.diseasedEvent j]).real W.triageNegEvent := by
  rw [TriageWorkflow.diseasedMeanWait_def]
  simp_rw [TriageWorkflow.caseWaitFun_def]
  exact integral_caseWait_measure _ _ _ wPos wNeg

/-- Wait-time difference identity for disease subgroup $b_j$: subtracting a baseline wait-time `c`
distributes across the priority-class wait-time differences. -/
theorem TriageWorkflow.diseasedMeanWait_sub_const (W : TriageWorkflow G N)
    (wPos : Fin N → ℝ) (wNeg c : ℝ) {j : Fin N}
    (hg : 0 < W.groupProb (W.groupOf j)) (hπ : 0 < W.prevalence j) :
    W.diseasedMeanWait wPos wNeg j - c =
      (∑ i : Fin N, (wPos i - c) *
        (W.caseMeasure[|W.diseasedEvent j]).real (W.triagePosEvent i)) +
        (wNeg - c) * (W.caseMeasure[|W.diseasedEvent j]).real W.triageNegEvent := by
  have hsum := W.sum_cond_triagePos_add_cond_triageNeg_diseased hg hπ
  have hc : c * ((∑ i : Fin N, (W.caseMeasure[|W.diseasedEvent j]).real (W.triagePosEvent i)) +
      (W.caseMeasure[|W.diseasedEvent j]).real W.triageNegEvent) = c := by
    rw [hsum, mul_one]
  have hexp :
      (∑ i : Fin N, (wPos i - c) *
        (W.caseMeasure[|W.diseasedEvent j]).real (W.triagePosEvent i)) =
      (∑ i : Fin N, wPos i * (W.caseMeasure[|W.diseasedEvent j]).real (W.triagePosEvent i)) -
        c * ∑ i : Fin N, (W.caseMeasure[|W.diseasedEvent j]).real (W.triagePosEvent i) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [W.diseasedMeanWait_eq, hexp]
  linarith

/-- Non-diseased group mean wait-time defined as the conditional Bochner expectation of
`W.caseWaitFun wPos wNeg` given `W.nonDiseasedGroupEvent g`. -/
noncomputable def TriageWorkflow.nonDiseasedGroupMeanWait (W : TriageWorkflow G N)
    (wPos : Fin N → ℝ) (wNeg : ℝ) (g : G) : ℝ :=
  ∫ ω, W.caseWaitFun wPos wNeg ω ∂(W.caseMeasure[|W.nonDiseasedGroupEvent g])

theorem TriageWorkflow.nonDiseasedGroupMeanWait_def (W : TriageWorkflow G N)
    (wPos : Fin N → ℝ) (wNeg : ℝ) (g : G) :
    W.nonDiseasedGroupMeanWait wPos wNeg g =
      ∫ ω, W.caseWaitFun wPos wNeg ω ∂(W.caseMeasure[|W.nonDiseasedGroupEvent g]) := by rfl

/-- Exact wait-time conversion formula for non-diseased scans in image group `g`. -/
theorem TriageWorkflow.nonDiseasedGroupMeanWait_eq (W : TriageWorkflow G N)
    (wPos : Fin N → ℝ) (wNeg : ℝ) (g : G) :
    W.nonDiseasedGroupMeanWait wPos wNeg g =
      (∑ i : Fin N,
        wPos i * (W.caseMeasure[|W.nonDiseasedGroupEvent g]).real (W.triagePosEvent i)) +
        wNeg * (W.caseMeasure[|W.nonDiseasedGroupEvent g]).real W.triageNegEvent := by
  rw [TriageWorkflow.nonDiseasedGroupMeanWait_def]
  simp_rw [TriageWorkflow.caseWaitFun_def]
  exact integral_caseWait_measure _ _ _ wPos wNeg

/-- Unconditional workflow mean wait-time across all arriving scans. -/
noncomputable def TriageWorkflow.overallMeanWait (W : TriageWorkflow G N)
    (wPos : Fin N → ℝ) (wNeg : ℝ) : ℝ :=
  ∫ ω, W.caseWaitFun wPos wNeg ω ∂W.caseMeasure

theorem TriageWorkflow.overallMeanWait_def (W : TriageWorkflow G N)
    (wPos : Fin N → ℝ) (wNeg : ℝ) :
    W.overallMeanWait wPos wNeg = ∫ ω, W.caseWaitFun wPos wNeg ω ∂W.caseMeasure := by rfl

/-- Unconditional workflow mean wait-time equals the arrival-probability-weighted sum of priority
class mean wait-times. -/
theorem TriageWorkflow.overallMeanWait_eq (W : TriageWorkflow G N)
    (wPos : Fin N → ℝ) (wNeg : ℝ) :
    W.overallMeanWait wPos wNeg =
      (∑ i : Fin N, wPos i * W.triagePosProb i) + wNeg * W.triageNegProb := by
  rw [TriageWorkflow.overallMeanWait_def]
  simp_rw [TriageWorkflow.caseWaitFun_def, TriageWorkflow.triagePosProb_def,
    TriageWorkflow.triageNegProb_def]
  exact integral_caseWait_measure _ _ _ wPos wNeg

end SubgroupWaitTime

end Papers.arxiv_2510_27104
