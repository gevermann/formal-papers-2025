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

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2510_27104.Defs

/-!
# Hierarchical Priority-Class and Conditional Subgroup Probabilities (Appendices A.1–A.2)

Formalization under standard Lean axioms of the closed-form hierarchical priority-class
probabilities $p_i^+$ and $\pi_{\{L,H\}}^+$ (Appendix A.1) and the
conditional disease and non-diseased subgroup probabilities given $a_i^+$ and $a^-$ (Appendix
A.2) of Michelle Mastrianni, Rucha Deshpande, Frank W. Samuelson, and Yee Lam
Elim Thompson, *A Quantitative Framework to Predict Wait-Time Impacts Due to AI-Triage Devices in
a Multi-AI, Multi-Disease Workflow* (`arXiv:2510.27104v1`).

## Main declarations

- `TriageWorkflow.measureReal_diseasedEvent`, `TriageWorkflow.measureReal_groupEvent`,
  `TriageWorkflow.cond_aiPos_diseased_self`, `TriageWorkflow.cond_aiNeg_nonTarget_in_group`:
  group marginal, disease marginal $g_{\mathrm{grp}(j)} \pi_j$, and §2.2 sensitivity/specificity
  identities.
- `TriageWorkflow.triagePosProb_eq`, `TriageWorkflow.triagePosProb_eq_zero_of_isInactiveAI`,
  `TriageWorkflow.triageSetPosProb_eq_sum`, `TriageWorkflow.triageNegProb_eq_one_sub_sum`:
  Appendix A.1 closed-form identities for $p_i^+$, inactive-AI vanishing, $\pi_S^+$, and $p^-$.
- `TriageWorkflow.cond_diseased_triagePos_of_gt`, `TriageWorkflow.cond_diseased_triagePos_of_lt`,
  `TriageWorkflow.cond_diseased_triagePos_self`,
  `TriageWorkflow.cond_diseased_triagePos_of_ne_group`,
  `TriageWorkflow.cond_nonDiseased_triagePos`, `TriageWorkflow.cond_diseased_triageNeg`,
  `TriageWorkflow.cond_nonDiseasedGroup_triageNeg`: Appendix A.2 conditional probabilities via
  `ProbabilityTheory.cond`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2510.27104v1`):
- Appendix A.1 (`\label{App:probPi}`, lines 441–460): derivation of $p_i^+$ and $\pi_{\{L,H\}}^+$.
- Appendix A.2 (`\label{App:condprob}`, lines 461–515): conditional disease and non-diseased
  probabilities given $a_i^+$ ($j > i$, $j < i$, $j = i$, ND) and given $a^-$, plus
  $p^- = 1 - \sum_j p_j^+$.

## Formalization Notes

In Appendix A.1 (line 453), the summations $\sum_{k < i}$ and $\sum_{k > i}$ range over $k \in B_i$
(diseases belonging to the same image group as condition $i$), matching line 448 directly above.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2510_27104

universe u

section ConditionalProbability

variable {G : Type u} [Fintype G] {N : ℕ}

/-! ### 1. Joint and marginal event probabilities (Appendix A.1) -/

/-- Overall marginal probability of disease $b_j$ equals $g_{\mathrm{grp}(j)} \cdot \pi_j$
(Appendix A.3 line 522). -/
theorem TriageWorkflow.measureReal_diseasedEvent (W : TriageWorkflow G N) (j : Fin N) :
    W.caseMeasure.real (W.diseasedEvent j) = W.groupProb (W.groupOf j) * W.prevalence j := by
  classical
  let f : G → Set (CaseOutcome G N) := fun g ↦
    {ω | ω.group = g ∧ ω.disease = some j ∧
      (∀ k ∈ (∅ : Finset (Fin N)), ω.aiPos k = true) ∧
      (∀ k ∈ (∅ : Finset (Fin N)), ω.aiPos k = false)}
  have hpart : W.diseasedEvent j = ⋃ g : G, f g := by
    ext ω; simp [f]
  have hdisj : Pairwise (fun g₁ g₂ ↦ Disjoint (f g₁) (f g₂)) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  rw [hpart, measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete)]
  have hterm : ∀ g : G, W.caseMeasure.real (f g) =
      if W.groupOf j = g then W.groupProb g * W.prevalence j else 0 := by
    intro g
    rw [W.measureReal_group_disease_cylinder g (some j) ∅ ∅ (Finset.disjoint_empty_left ∅)]
    by_cases hg : W.groupOf j = g
    · simp [W.statusProb_some_of_eq hg, hg]
    · simp [W.statusProb_some_of_ne hg, hg]
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma measureReal_disease_opt_inter_triagePos (W : TriageWorkflow G N)
    (d : Option (Fin N)) (i : Fin N) :
    W.caseMeasure.real ({ω | ω.disease = d} ∩ W.triagePosEvent i) =
      W.statusProb (W.groupOf i) d * W.callPosProb (W.groupOf i) d i *
        ∏ k ∈ (W.groupDiseases (W.groupOf i)).filter (· < i),
          (1 - W.callPosProb (W.groupOf i) d k) := by
  classical
  let Pneg := (W.groupDiseases (W.groupOf i)).filter (· < i)
  have hdisj : Disjoint ({i} : Finset (Fin N)) Pneg := by
    rw [Finset.disjoint_singleton_left]; simp [Pneg]
  have hset : {ω | ω.disease = d} ∩ W.triagePosEvent i =
      {ω | ω.group = W.groupOf i ∧ ω.disease = d ∧
        (∀ k ∈ ({i} : Finset (Fin N)), ω.aiPos k = true) ∧
        (∀ k ∈ Pneg, ω.aiPos k = false)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, TriageWorkflow.mem_triagePosEvent_iff,
      Finset.mem_singleton, forall_eq, Pneg, Finset.mem_filter,
      TriageWorkflow.mem_groupDiseases_iff]
    tauto
  rw [hset, W.measureReal_group_disease_cylinder (W.groupOf i) d {i} Pneg hdisj,
    Finset.prod_singleton]

/-- Joint probability $\mathbb{P}(b_j, a_i^+)$ when $b_j$ is in the same image group as $a_i$ and
$j > i$ (Appendix A.2 lines 470–474). -/
theorem TriageWorkflow.measureReal_diseased_inter_triagePos_of_gt (W : TriageWorkflow G N)
    {i j : Fin N} (hgrp : W.groupOf j = W.groupOf i) (hij : i < j) :
    W.caseMeasure.real (W.diseasedEvent j ∩ W.triagePosEvent i) =
      W.groupProb (W.groupOf i) * W.prevalence j * (1 - W.spec i) *
        ∏ k ∈ (W.groupDiseases (W.groupOf i)).filter (· < i), W.spec k := by
  have hev : W.diseasedEvent j = {ω | ω.disease = some j} := by ext ω; simp
  rw [hev, measureReal_disease_opt_inter_triagePos W (some j) i,
    W.statusProb_some_of_eq hgrp, W.callPosProb_some_of_ne rfl hij.ne]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_filter, mem_groupDiseases_iff] at hk
  rw [W.callPosProb_some_of_ne hk.1 (hk.2.trans hij).ne, sub_sub_cancel]

/-- Joint probability $\mathbb{P}(b_j, a_i^+)$ when $b_j$ is in the same image group as $a_i$ and
$j < i$ (Appendix A.2 lines 479–482). -/
theorem TriageWorkflow.measureReal_diseased_inter_triagePos_of_lt (W : TriageWorkflow G N)
    {i j : Fin N} (hgrp : W.groupOf j = W.groupOf i) (hji : j < i) :
    W.caseMeasure.real (W.diseasedEvent j ∩ W.triagePosEvent i) =
      W.groupProb (W.groupOf i) * W.prevalence j * (1 - W.sens j) * (1 - W.spec i) *
        ∏ k ∈ (W.groupDiseases (W.groupOf i)).filter (fun k ↦ k < i ∧ k ≠ j), W.spec k := by
  classical
  have hev : W.diseasedEvent j = {ω | ω.disease = some j} := by ext ω; simp
  rw [hev, measureReal_disease_opt_inter_triagePos W (some j) i,
    W.statusProb_some_of_eq hgrp, W.callPosProb_some_of_ne rfl hji.ne']
  let Pneg := (W.groupDiseases (W.groupOf i)).filter (· < i)
  have hjPneg : j ∈ Pneg := by simp [Pneg, hgrp, hji]
  have herase : Pneg.erase j = (W.groupDiseases (W.groupOf i)).filter (fun k ↦ k < i ∧ k ≠ j) := by
    ext k; simp [Pneg, and_comm, and_assoc]
  have hneg : (∏ k ∈ Pneg, (1 - W.callPosProb (W.groupOf i) (some j) k)) =
      (1 - W.sens j) *
        ∏ k ∈ (W.groupDiseases (W.groupOf i)).filter (fun k ↦ k < i ∧ k ≠ j), W.spec k := by
    rw [← Finset.mul_prod_erase Pneg _ hjPneg, herase, W.callPosProb_some_self hgrp]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_filter, mem_groupDiseases_iff] at hk
    rw [W.callPosProb_some_of_ne hk.1 hk.2.2, sub_sub_cancel]
  rw [hneg]
  ring

/-- Joint probability $\mathbb{P}(b_i, a_i^+)$ when $j = i$ (Appendix A.2 lines 485–488). -/
theorem TriageWorkflow.measureReal_diseased_inter_triagePos_self (W : TriageWorkflow G N)
    (i : Fin N) :
    W.caseMeasure.real (W.diseasedEvent i ∩ W.triagePosEvent i) =
      W.groupProb (W.groupOf i) * W.prevalence i * W.sens i *
        ∏ k ∈ (W.groupDiseases (W.groupOf i)).filter (· < i), W.spec k := by
  have hev : W.diseasedEvent i = {ω | ω.disease = some i} := by ext ω; simp
  rw [hev, measureReal_disease_opt_inter_triagePos W (some i) i,
    W.statusProb_some_of_eq rfl, W.callPosProb_some_self rfl]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_filter, mem_groupDiseases_iff] at hk
  rw [W.callPosProb_some_of_ne hk.1 hk.2.ne, sub_sub_cancel]

/-- Joint probability $\mathbb{P}(b_j, a_i^+) = 0$ when $b_j$ and $a_i$ belong to distinct image
groups. -/
theorem TriageWorkflow.measureReal_diseased_inter_triagePos_of_ne_group (W : TriageWorkflow G N)
    {i j : Fin N} (hgrp : W.groupOf j ≠ W.groupOf i) :
    W.caseMeasure.real (W.diseasedEvent j ∩ W.triagePosEvent i) = 0 := by
  have hev : W.diseasedEvent j = {ω | ω.disease = some j} := by ext ω; simp
  rw [hev, measureReal_disease_opt_inter_triagePos W (some j) i, W.statusProb_some_of_ne hgrp]
  ring

/-- Joint probability $\mathbb{P}(\mathrm{ND}, a_i^+)$ (Appendix A.1 line 454). -/
theorem TriageWorkflow.measureReal_nonDiseased_inter_triagePos (W : TriageWorkflow G N)
    (i : Fin N) :
    W.caseMeasure.real (W.nonDiseasedEvent ∩ W.triagePosEvent i) =
      W.groupProb (W.groupOf i) * W.nonDiseasedGroupFrac (W.groupOf i) * (1 - W.spec i) *
        ∏ k ∈ (W.groupDiseases (W.groupOf i)).filter (· < i), W.spec k := by
  have hev : W.nonDiseasedEvent = {ω | ω.disease = none} := by ext ω; simp
  rw [hev, measureReal_disease_opt_inter_triagePos W none i,
    W.statusProb_none, W.callPosProb_none_of_eq rfl]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_filter, mem_groupDiseases_iff] at hk
  rw [W.callPosProb_none_of_eq hk.1, sub_sub_cancel]

/-- Closed-form identity for $p_i^+$ (Appendix A.1, lines 447–455). -/
theorem TriageWorkflow.triagePosProb_eq (W : TriageWorkflow G N) (i : Fin N) :
    W.triagePosProb i =
      W.groupProb (W.groupOf i) *
        ((∑ k ∈ (W.groupDiseases (W.groupOf i)).filter (· < i),
            W.prevalence k * ((1 - W.sens k) *
              (∏ j ∈ (W.groupDiseases (W.groupOf i)).filter (fun j ↦ j < i ∧ j ≠ k), W.spec j) *
              (1 - W.spec i))) +
          (∑ k ∈ (W.groupDiseases (W.groupOf i)).filter (i < ·),
            W.prevalence k *
              ((∏ j ∈ (W.groupDiseases (W.groupOf i)).filter (· < i), W.spec j) *
                (1 - W.spec i))) +
          W.prevalence i * (∏ j ∈ (W.groupDiseases (W.groupOf i)).filter (· < i), W.spec j) *
            W.sens i +
          (1 - ∑ j ∈ W.groupDiseases (W.groupOf i), W.prevalence j) *
            (∏ j ∈ (W.groupDiseases (W.groupOf i)).filter (· < i), W.spec j) *
            (1 - W.spec i)) := by
  classical
  rw [TriageWorkflow.triagePosProb_def]
  let f : Option (Fin N) → Set (CaseOutcome G N) := fun d ↦
    {ω | ω.disease = d} ∩ W.triagePosEvent i
  have hpart : W.triagePosEvent i = ⋃ d : Option (Fin N), f d := by
    ext ω; simp [f]
  have hdisj : Pairwise (fun d₁ d₂ ↦ Disjoint (f d₁) (f d₂)) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  rw [hpart, measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete),
    Fintype.sum_option]
  have hf_none : f none = W.nonDiseasedEvent ∩ W.triagePosEvent i := by ext ω; simp [f]
  have hf_some : ∀ k : Fin N, f (some k) = W.diseasedEvent k ∩ W.triagePosEvent i := fun k ↦ by
    ext ω; simp [f]
  simp_rw [hf_none, hf_some]
  rw [W.measureReal_nonDiseased_inter_triagePos i, TriageWorkflow.nonDiseasedGroupFrac_def]
  have hsum_dis : (∑ k : Fin N, W.caseMeasure.real (W.diseasedEvent k ∩ W.triagePosEvent i)) =
      ∑ k ∈ W.groupDiseases (W.groupOf i),
        W.caseMeasure.real (W.diseasedEvent k ∩ W.triagePosEvent i) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    rw [mem_groupDiseases_iff] at hk
    exact W.measureReal_diseased_inter_triagePos_of_ne_group hk
  rw [hsum_dis]
  have hi_mem : i ∈ W.groupDiseases (W.groupOf i) := (W.mem_groupDiseases_iff _ i).mpr rfl
  rw [← Finset.add_sum_erase _
    (fun k ↦ W.caseMeasure.real (W.diseasedEvent k ∩ W.triagePosEvent i)) hi_mem,
    W.measureReal_diseased_inter_triagePos_self i]
  have hsplit : (W.groupDiseases (W.groupOf i)).erase i =
      (W.groupDiseases (W.groupOf i)).filter (· < i) ∪
        (W.groupDiseases (W.groupOf i)).filter (i < ·) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hk⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hk, hlt⟩
      · exact Or.inr ⟨hk, hgt⟩
    · rintro (⟨hk, hlt⟩ | ⟨hk, hgt⟩)
      · exact ⟨hlt.ne, hk⟩
      · exact ⟨hgt.ne', hk⟩
  have hdisj_lt_gt : Disjoint ((W.groupDiseases (W.groupOf i)).filter (· < i))
      ((W.groupDiseases (W.groupOf i)).filter (i < ·)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hsplit, Finset.sum_union hdisj_lt_gt]
  have hlt_sum :
      (∑ k ∈ (W.groupDiseases (W.groupOf i)).filter (· < i),
        W.caseMeasure.real (W.diseasedEvent k ∩ W.triagePosEvent i)) =
      W.groupProb (W.groupOf i) *
        ∑ k ∈ (W.groupDiseases (W.groupOf i)).filter (· < i),
          W.prevalence k * ((1 - W.sens k) *
            (∏ j ∈ (W.groupDiseases (W.groupOf i)).filter (fun j ↦ j < i ∧ j ≠ k), W.spec j) *
            (1 - W.spec i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_filter, mem_groupDiseases_iff] at hk
    rw [W.measureReal_diseased_inter_triagePos_of_lt hk.1 hk.2]
    ring
  have hgt_sum :
      (∑ k ∈ (W.groupDiseases (W.groupOf i)).filter (i < ·),
        W.caseMeasure.real (W.diseasedEvent k ∩ W.triagePosEvent i)) =
      W.groupProb (W.groupOf i) *
        ∑ k ∈ (W.groupDiseases (W.groupOf i)).filter (i < ·),
          W.prevalence k *
            ((∏ j ∈ (W.groupDiseases (W.groupOf i)).filter (· < i), W.spec j) *
              (1 - W.spec i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_filter, mem_groupDiseases_iff] at hk
    rw [W.measureReal_diseased_inter_triagePos_of_gt hk.1 hk.2]
    ring
  rw [hlt_sum, hgt_sum]
  ring

/-- When AI $a_i$ is inactive (`Se_i = 0, Sp_i = 1`, §2.2 line 113), $p_i^+ = 0$. -/
theorem TriageWorkflow.triagePosProb_eq_zero_of_isInactiveAI (W : TriageWorkflow G N)
    {i : Fin N} (hi : W.IsInactiveAI i) : W.triagePosProb i = 0 := by
  rw [isInactiveAI_iff] at hi
  rw [W.triagePosProb_eq i, hi.1, hi.2]
  simp

/-- Cumulative AI-positive probability $\pi_S^+ = \sum_{k \in S} p_k^+$ (Appendix A.1 line 459). -/
theorem TriageWorkflow.triageSetPosProb_eq_sum (W : TriageWorkflow G N) (S : Finset (Fin N)) :
    W.triageSetPosProb S = ∑ k ∈ S, W.triagePosProb k := by
  have hset : W.triageSetPosEvent S = ⋃ k ∈ S, W.triagePosEvent k := by
    ext ω; simp only [mem_triageSetPosEvent_iff, Set.mem_iUnion, exists_prop]
  rw [TriageWorkflow.triageSetPosProb_def, hset,
    measureReal_biUnion_finset
      (fun i _ j _ hij ↦ W.pairwise_disjoint_triagePosEvent hij)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  simp_rw [← TriageWorkflow.triagePosProb_def]

/-- Overall AI-negative probability satisfies $p^- = 1 - \sum_{j=1}^N p_j^+$ (Appendix A.2
line 505). -/
theorem TriageWorkflow.triageNegProb_eq_one_sub_sum (W : TriageWorkflow G N) :
    W.triageNegProb = 1 - ∑ j : Fin N, W.triagePosProb j := by
  have huniv : W.caseMeasure.real Set.univ = 1 := probReal_univ
  rw [← W.iUnion_triagePosEvent_union_triageNegEvent,
    measureReal_union
      (Set.disjoint_iUnion_left.mpr W.disjoint_triagePosEvent_triageNegEvent)
      MeasurableSet.of_discrete,
    measureReal_iUnion_fintype W.pairwise_disjoint_triagePosEvent
      (fun _ ↦ MeasurableSet.of_discrete)] at huniv
  simp_rw [← TriageWorkflow.triagePosProb_def, ← TriageWorkflow.triageNegProb_def] at huniv
  linarith

/-! ### 2. Conditional subgroup probabilities (Appendix A.2) -/

/-- Conditional probability $\mathbb{P}(b_j \mid a_i^+)$ for $j > i$ in $B_i$ (Appendix A.2
lines 470–474). -/
theorem TriageWorkflow.cond_diseased_triagePos_of_gt (W : TriageWorkflow G N)
    {i j : Fin N} (hgrp : W.groupOf j = W.groupOf i) (hij : i < j) :
    (W.caseMeasure[|W.triagePosEvent i]).real (W.diseasedEvent j) =
      (W.triagePosProb i)⁻¹ * W.groupProb (W.groupOf i) * W.prevalence j * (1 - W.spec i) *
        ∏ k ∈ (W.groupDiseases (W.groupOf i)).filter (· < i), W.spec k := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, Set.inter_comm,
    W.measureReal_diseased_inter_triagePos_of_gt hgrp hij, ← TriageWorkflow.triagePosProb_def]
  ring

/-- Conditional probability $\mathbb{P}(b_j \mid a_i^+)$ for $j < i$ in $B_i$ (Appendix A.2
lines 479–482). -/
theorem TriageWorkflow.cond_diseased_triagePos_of_lt (W : TriageWorkflow G N)
    {i j : Fin N} (hgrp : W.groupOf j = W.groupOf i) (hji : j < i) :
    (W.caseMeasure[|W.triagePosEvent i]).real (W.diseasedEvent j) =
      (W.triagePosProb i)⁻¹ * W.groupProb (W.groupOf i) * W.prevalence j * (1 - W.sens j) *
        (1 - W.spec i) *
        ∏ k ∈ (W.groupDiseases (W.groupOf i)).filter (fun k ↦ k < i ∧ k ≠ j), W.spec k := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, Set.inter_comm,
    W.measureReal_diseased_inter_triagePos_of_lt hgrp hji, ← TriageWorkflow.triagePosProb_def]
  ring

/-- Conditional probability $\mathbb{P}(b_i \mid a_i^+)$ for $j = i$ (Appendix A.2 lines
485–488). -/
theorem TriageWorkflow.cond_diseased_triagePos_self (W : TriageWorkflow G N) (i : Fin N) :
    (W.caseMeasure[|W.triagePosEvent i]).real (W.diseasedEvent i) =
      (W.triagePosProb i)⁻¹ * W.groupProb (W.groupOf i) * W.prevalence i * W.sens i *
        ∏ k ∈ (W.groupDiseases (W.groupOf i)).filter (· < i), W.spec k := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, Set.inter_comm,
    W.measureReal_diseased_inter_triagePos_self i, ← TriageWorkflow.triagePosProb_def]
  ring

/-- Conditional probability $\mathbb{P}(b_j \mid a_i^+) = 0$ when $b_j$ is outside `W.groupOf i`. -/
theorem TriageWorkflow.cond_diseased_triagePos_of_ne_group (W : TriageWorkflow G N)
    {i j : Fin N} (hgrp : W.groupOf j ≠ W.groupOf i) :
    (W.caseMeasure[|W.triagePosEvent i]).real (W.diseasedEvent j) = 0 := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, Set.inter_comm,
    W.measureReal_diseased_inter_triagePos_of_ne_group hgrp, mul_zero]

/-- Conditional non-diseased probability $\mathbb{P}(\mathrm{ND} \mid a_i^+) =
1 - \sum_j \mathbb{P}(b_j \mid a_i^+)$ when $p_i^+ > 0$ (Appendix A.2 line 492). -/
theorem TriageWorkflow.cond_nonDiseased_triagePos (W : TriageWorkflow G N) {i : Fin N}
    (hi : 0 < W.triagePosProb i) :
    (W.caseMeasure[|W.triagePosEvent i]).real W.nonDiseasedEvent =
      1 - ∑ j : Fin N, (W.caseMeasure[|W.triagePosEvent i]).real (W.diseasedEvent j) := by
  have hne : W.caseMeasure (W.triagePosEvent i) ≠ 0 := by
    intro h0
    have : W.triagePosProb i = 0 := by simp [TriageWorkflow.triagePosProb_def, measureReal_def, h0]
    linarith
  have : IsProbabilityMeasure (W.caseMeasure[|W.triagePosEvent i]) :=
    cond_isProbabilityMeasure hne
  have huniv : (W.caseMeasure[|W.triagePosEvent i]).real Set.univ = 1 := probReal_univ
  have hpart : W.nonDiseasedEvent ∪ (⋃ j : Fin N, W.diseasedEvent j) = Set.univ := by
    ext ω
    cases h : ω.disease <;> simp [h]
  have hdisj1 : Disjoint W.nonDiseasedEvent (⋃ j : Fin N, W.diseasedEvent j) := by
    rw [Set.disjoint_iUnion_right]
    intro j
    rw [Set.disjoint_left]
    intro ω h1 h2
    rw [mem_nonDiseasedEvent_iff] at h1
    rw [mem_diseasedEvent_iff, h1] at h2
    nomatch h2
  have hdisj2 : Pairwise (fun j₁ j₂ ↦ Disjoint (W.diseasedEvent j₁) (W.diseasedEvent j₂)) := by
    intro j₁ j₂ hne'
    rw [Set.disjoint_left]
    intro ω h1 h2
    rw [mem_diseasedEvent_iff] at h1 h2
    exact hne' (Option.some.inj (h1.symm.trans h2))
  rw [← hpart, measureReal_union hdisj1 MeasurableSet.of_discrete,
    measureReal_iUnion_fintype hdisj2 (fun _ ↦ MeasurableSet.of_discrete)] at huniv
  linarith

/-- Closed-form conditional non-diseased probability $\mathbb{P}(\mathrm{ND} \mid a_i^+)$. -/
theorem TriageWorkflow.cond_nonDiseased_triagePos_eq (W : TriageWorkflow G N) (i : Fin N) :
    (W.caseMeasure[|W.triagePosEvent i]).real W.nonDiseasedEvent =
      (W.triagePosProb i)⁻¹ * W.groupProb (W.groupOf i) *
        W.nonDiseasedGroupFrac (W.groupOf i) * (1 - W.spec i) *
        ∏ k ∈ (W.groupDiseases (W.groupOf i)).filter (· < i), W.spec k := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, Set.inter_comm,
    W.measureReal_nonDiseased_inter_triagePos i, ← TriageWorkflow.triagePosProb_def]
  ring

/-- Joint probability $\mathbb{P}(b_j, a^-)$ (Appendix A.2 line 501). -/
theorem TriageWorkflow.measureReal_diseased_inter_triageNeg (W : TriageWorkflow G N)
    (j : Fin N) :
    W.caseMeasure.real (W.diseasedEvent j ∩ W.triageNegEvent) =
      W.groupProb (W.groupOf j) * W.prevalence j * (1 - W.sens j) *
        ∏ k ∈ (W.groupDiseases (W.groupOf j)).erase j, W.spec k := by
  classical
  let f : G → Set (CaseOutcome G N) := fun g ↦
    {ω | ω.group = g ∧ ω.disease = some j ∧
      (∀ k ∈ (∅ : Finset (Fin N)), ω.aiPos k = true) ∧
      (∀ k ∈ W.groupDiseases g, ω.aiPos k = false)}
  have hpart : W.diseasedEvent j ∩ W.triageNegEvent = ⋃ g : G, f g := by
    ext ω; simp [f]
  have hdisj : Pairwise (fun g₁ g₂ ↦ Disjoint (f g₁) (f g₂)) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  rw [hpart, measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete)]
  have hterm : ∀ g : G, W.caseMeasure.real (f g) =
      if W.groupOf j = g then
        W.groupProb g * W.prevalence j * (1 - W.sens j) *
          ∏ k ∈ (W.groupDiseases g).erase j, W.spec k
      else 0 := by
    intro g
    rw [W.measureReal_group_disease_cylinder g (some j) ∅ (W.groupDiseases g)
      (Finset.disjoint_empty_left _)]
    by_cases hg : W.groupOf j = g
    · subst hg
      rw [ite_eq_left rfl, W.statusProb_some_of_eq rfl, Finset.prod_empty, mul_one]
      have hjmem : j ∈ W.groupDiseases (W.groupOf j) := (W.mem_groupDiseases_iff _ j).mpr rfl
      rw [← Finset.mul_prod_erase (W.groupDiseases (W.groupOf j)) _ hjmem,
        W.callPosProb_some_self rfl]
      have her : (∏ k ∈ (W.groupDiseases (W.groupOf j)).erase j,
          (1 - W.callPosProb (W.groupOf j) (some j) k)) =
          ∏ k ∈ (W.groupDiseases (W.groupOf j)).erase j, W.spec k := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        simp only [Finset.mem_erase, mem_groupDiseases_iff] at hk
        rw [W.callPosProb_some_of_ne hk.2 hk.1, sub_sub_cancel]
      rw [her]
      ring
    · simp [W.statusProb_some_of_ne hg, hg]
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Conditional probability $\mathbb{P}(b_j \mid a^-)$ (Appendix A.2 lines 500–502). -/
theorem TriageWorkflow.cond_diseased_triageNeg (W : TriageWorkflow G N) (j : Fin N) :
    (W.caseMeasure[|W.triageNegEvent]).real (W.diseasedEvent j) =
      W.triageNegProb⁻¹ * W.groupProb (W.groupOf j) * W.prevalence j * (1 - W.sens j) *
        ∏ k ∈ (W.groupDiseases (W.groupOf j)).erase j, W.spec k := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, Set.inter_comm,
    W.measureReal_diseased_inter_triageNeg j, ← TriageWorkflow.triageNegProb_def]
  ring

/-- Joint probability $\mathbb{P}(\mathrm{ND}, \text{group } g, a^-)$ (Appendix A.2 line 511). -/
theorem TriageWorkflow.measureReal_nonDiseasedGroup_inter_triageNeg (W : TriageWorkflow G N)
    (g : G) :
    W.caseMeasure.real (W.nonDiseasedGroupEvent g ∩ W.triageNegEvent) =
      W.groupProb g * (1 - ∑ j ∈ W.groupDiseases g, W.prevalence j) *
        ∏ j ∈ W.groupDiseases g, W.spec j := by
  classical
  have hset : W.nonDiseasedGroupEvent g ∩ W.triageNegEvent =
      {ω | ω.group = g ∧ ω.disease = none ∧
        (∀ k ∈ (∅ : Finset (Fin N)), ω.aiPos k = true) ∧
        (∀ k ∈ W.groupDiseases g, ω.aiPos k = false)} := by
    ext ω
    simp only [Set.mem_inter_iff, mem_nonDiseasedGroupEvent_iff, mem_triageNegEvent_iff,
      Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff, mem_groupDiseases_iff]
    constructor
    · rintro ⟨⟨rfl, hnone⟩, hneg⟩
      exact ⟨rfl, hnone, fun _ ↦ trivial, hneg⟩
    · rintro ⟨rfl, hnone, -, hneg⟩
      exact ⟨⟨rfl, hnone⟩, hneg⟩
  rw [hset, W.measureReal_group_disease_cylinder g none ∅ (W.groupDiseases g)
    (Finset.disjoint_empty_left _), Finset.prod_empty, mul_one, W.statusProb_none,
    TriageWorkflow.nonDiseasedGroupFrac_def]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [mem_groupDiseases_iff] at hj
  rw [W.callPosProb_none_of_eq hj, sub_sub_cancel]

/-- Conditional probability $\mathbb{P}(\mathrm{ND}, \text{group } g \mid a^-)$ (Appendix A.2
lines 510–512). -/
theorem TriageWorkflow.cond_nonDiseasedGroup_triageNeg (W : TriageWorkflow G N) (g : G) :
    (W.caseMeasure[|W.triageNegEvent]).real (W.nonDiseasedGroupEvent g) =
      W.triageNegProb⁻¹ * W.groupProb g * (1 - ∑ j ∈ W.groupDiseases g, W.prevalence j) *
        ∏ j ∈ W.groupDiseases g, W.spec j := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, Set.inter_comm,
    W.measureReal_nonDiseasedGroup_inter_triageNeg g, ← TriageWorkflow.triageNegProb_def]
  ring

/-! ### 3. Verification of §2.2 group, sensitivity, and specificity equations -/

/-- Marginal probability of image group `g` under `W.caseMeasure` equals `W.groupProb g`
(§2.2 line 105). -/
theorem TriageWorkflow.measureReal_groupEvent (W : TriageWorkflow G N) (g : G) :
    W.caseMeasure.real {ω | ω.group = g} = W.groupProb g := by
  classical
  let f : Option (Fin N) → Set (CaseOutcome G N) := fun d ↦
    {ω | ω.group = g ∧ ω.disease = d ∧
      (∀ k ∈ (∅ : Finset (Fin N)), ω.aiPos k = true) ∧
      (∀ k ∈ (∅ : Finset (Fin N)), ω.aiPos k = false)}
  have hpart : ({ω : CaseOutcome G N | ω.group = g} : Set (CaseOutcome G N)) =
      ⋃ d : Option (Fin N), f d := by
    ext ω; simp [f]
  have hdisj : Pairwise (fun d₁ d₂ ↦ Disjoint (f d₁) (f d₂)) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.1.symm.trans h₂.2.1)
  rw [hpart, measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete),
    Fintype.sum_option]
  have hterm : ∀ d : Option (Fin N), W.caseMeasure.real (f d) = W.statusProb g d := fun d ↦ by
    rw [W.measureReal_group_disease_cylinder g d ∅ ∅ (Finset.disjoint_empty_left _),
      Finset.prod_empty, Finset.prod_empty, mul_one, mul_one]
  simp_rw [hterm, W.statusProb_none]
  have hsum_some : (∑ j : Fin N, W.statusProb g (some j)) =
      W.groupProb g * ∑ j ∈ W.groupDiseases g, W.prevalence j := by
    have hsub : (∑ j : Fin N, W.statusProb g (some j)) =
        ∑ j ∈ W.groupDiseases g, W.statusProb g (some j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      rw [mem_groupDiseases_iff] at hj
      exact W.statusProb_some_of_ne hj
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact W.statusProb_some_of_eq ((W.mem_groupDiseases_iff g j).mp hj)
  rw [hsum_some, TriageWorkflow.nonDiseasedGroupFrac_def]
  ring

/-- Conditional probability that AI $a_i$ flags a scan positive given disease $b_i$ equals
$\mathrm{Se}_i$ whenever $g_{\mathrm{grp}(i)} > 0$ and $\pi_i > 0$ (§2.2 line 110). -/
theorem TriageWorkflow.cond_aiPos_diseased_self (W : TriageWorkflow G N) {i : Fin N}
    (hg : 0 < W.groupProb (W.groupOf i)) (hπ : 0 < W.prevalence i) :
    (W.caseMeasure[|W.diseasedEvent i]).real {ω | ω.aiPos i = true} = W.sens i := by
  classical
  let f : G → Set (CaseOutcome G N) := fun g ↦
    {ω | ω.group = g ∧ ω.disease = some i ∧
      (∀ k ∈ ({i} : Finset (Fin N)), ω.aiPos k = true) ∧
      (∀ k ∈ (∅ : Finset (Fin N)), ω.aiPos k = false)}
  have hpart : W.diseasedEvent i ∩ {ω | ω.aiPos i = true} = ⋃ g : G, f g := by
    ext ω; simp [f]
  have hdisj : Pairwise (fun g₁ g₂ ↦ Disjoint (f g₁) (f g₂)) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  have hinter : W.caseMeasure.real (W.diseasedEvent i ∩ {ω | ω.aiPos i = true}) =
      W.groupProb (W.groupOf i) * W.prevalence i * W.sens i := by
    rw [hpart, measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete)]
    have hterm : ∀ g : G, W.caseMeasure.real (f g) =
        if W.groupOf i = g then W.groupProb g * W.prevalence i * W.sens i else 0 := by
      intro g
      rw [W.measureReal_group_disease_cylinder g (some i) {i} ∅ (Finset.disjoint_empty_right _),
        Finset.prod_singleton, Finset.prod_empty, mul_one]
      by_cases hgi : W.groupOf i = g
      · simp [hgi, W.statusProb_some_of_eq hgi, W.callPosProb_some_self hgi]
      · simp [hgi, W.statusProb_some_of_ne hgi]
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, W.measureReal_diseasedEvent i,
    hinter]
  field_simp [hg.ne', hπ.ne']

/-- Conditional probability that AI $a_i$ flags a scan negative given that it belongs to
`W.groupOf i` without disease $b_i$ equals $\mathrm{Sp}_i$ whenever $g_{\mathrm{grp}(i)} > 0$ and
$\pi_i < 1$ (§2.2 line 112). -/
theorem TriageWorkflow.cond_aiNeg_nonTarget_in_group (W : TriageWorkflow G N) {i : Fin N}
    (hg : 0 < W.groupProb (W.groupOf i)) (hπ : W.prevalence i < 1) :
    (W.caseMeasure[|{ω | ω.group = W.groupOf i ∧ ω.disease ≠ some i}]).real
        {ω | ω.aiPos i = false} = W.spec i := by
  classical
  let g := W.groupOf i
  let E : Set (CaseOutcome G N) := {ω | ω.group = g ∧ ω.disease ≠ some i}
  have hE_part : ({ω : CaseOutcome G N | ω.group = g} : Set (CaseOutcome G N)) =
      E ∪ {ω | ω.group = g ∧ ω.disease = some i} := by
    ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq, E]; tauto
  have hE_disj : Disjoint E {ω | ω.group = g ∧ ω.disease = some i} :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂.2
  have hGi : W.caseMeasure.real {ω | ω.group = g ∧ ω.disease = some i} =
      W.groupProb g * W.prevalence i := by
    have heq : ({ω : CaseOutcome G N | ω.group = g ∧ ω.disease = some i} :
        Set (CaseOutcome G N)) =
        {ω | ω.group = g ∧ ω.disease = some i ∧
          (∀ k ∈ (∅ : Finset (Fin N)), ω.aiPos k = true) ∧
          (∀ k ∈ (∅ : Finset (Fin N)), ω.aiPos k = false)} := by ext ω; simp
    rw [heq, W.measureReal_group_disease_cylinder g (some i) ∅ ∅ (Finset.disjoint_empty_left _),
      Finset.prod_empty, Finset.prod_empty, mul_one, mul_one, W.statusProb_some_of_eq rfl]
  have hE_meas : W.caseMeasure.real E = W.groupProb g * (1 - W.prevalence i) := by
    have hu := W.measureReal_groupEvent g
    rw [hE_part, measureReal_union hE_disj MeasurableSet.of_discrete, hGi] at hu
    linarith
  let f : Option (Fin N) → Set (CaseOutcome G N) := fun d ↦
    if d = some i then ∅ else
      {ω | ω.group = g ∧ ω.disease = d ∧
        (∀ k ∈ (∅ : Finset (Fin N)), ω.aiPos k = true) ∧
        (∀ k ∈ ({i} : Finset (Fin N)), ω.aiPos k = false)}
  have hf_part : E ∩ {ω | ω.aiPos i = false} = ⋃ d : Option (Fin N), f d := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, E, f]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨ω.disease, ?_⟩
      simp [h1, h2, h3]
    · rintro ⟨d, hd⟩
      by_cases hdi : d = some i
      · simp [hdi] at hd
      · simp only [hdi, ite_false, Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff,
          Finset.mem_singleton, forall_eq] at hd
        exact ⟨⟨hd.1, by rw [hd.2.1]; exact hdi⟩, hd.2.2.2⟩
  have hf_disj : Pairwise (fun d₁ d₂ ↦ Disjoint (f d₁) (f d₂)) := by
    intro d₁ d₂ hne
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    by_cases hd1 : d₁ = some i
    · simp [f, hd1] at h₁
    · by_cases hd2 : d₂ = some i
      · simp [f, hd2] at h₂
      · simp only [f, hd1, hd2, ite_false, Set.mem_ofPred_eq] at h₁ h₂
        exact hne (h₁.2.1.symm.trans h₂.2.1)
  have hf_term : ∀ d : Option (Fin N), W.caseMeasure.real (f d) =
      if d = some i then 0 else W.statusProb g d * (1 - W.callPosProb g d i) := by
    intro d
    by_cases hdi : d = some i
    · simp [f, hdi]
    · simp only [f, hdi, ite_false]
      rw [W.measureReal_group_disease_cylinder g d ∅ {i} (Finset.disjoint_empty_left _),
        Finset.prod_empty, mul_one, Finset.prod_singleton]
  have hinter : W.caseMeasure.real (E ∩ {ω | ω.aiPos i = false}) =
      W.groupProb g * (1 - W.prevalence i) * W.spec i := by
    rw [hf_part, measureReal_iUnion_fintype hf_disj (fun _ ↦ MeasurableSet.of_discrete)]
    simp_rw [hf_term]
    rw [Fintype.sum_option]
    have hnone_ne : (none : Option (Fin N)) ≠ some i := by simp
    simp only [hnone_ne, ite_false, W.statusProb_none]
    rw [W.callPosProb_none_of_eq (g := g) rfl, sub_sub_cancel]
    have hsome : (∑ j : Fin N, if (some j : Option (Fin N)) = some i then 0 else
        W.statusProb g (some j) * (1 - W.callPosProb g (some j) i)) =
        (∑ j ∈ (W.groupDiseases g).erase i, W.groupProb g * W.prevalence j) * W.spec i := by
      have hcongr : (∑ j ∈ (W.groupDiseases g).erase i,
          if (some j : Option (Fin N)) = some i then 0 else
            W.statusProb g (some j) * (1 - W.callPosProb g (some j) i)) =
          ∑ j ∈ (W.groupDiseases g).erase i,
            W.statusProb g (some j) * (1 - W.callPosProb g (some j) i) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : (some j : Option (Fin N)) ≠ some i := by
          simp [(Finset.mem_erase.mp hj).1]
        rw [ite_eq_right hne]
      have hsub : (∑ j : Fin N, if (some j : Option (Fin N)) = some i then 0 else
          W.statusProb g (some j) * (1 - W.callPosProb g (some j) i)) =
          ∑ j ∈ (W.groupDiseases g).erase i,
            W.statusProb g (some j) * (1 - W.callPosProb g (some j) i) := by
        symm
        rw [← hcongr]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        simp only [Finset.mem_erase, mem_groupDiseases_iff, not_and] at hj
        by_cases hji : j = i
        · simp [hji]
        · have hne : (some j : Option (Fin N)) ≠ some i := by simp [hji]
          rw [ite_eq_right hne, W.statusProb_some_of_ne (hj hji), zero_mul]
      rw [hsub, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_erase, mem_groupDiseases_iff] at hj
      rw [W.statusProb_some_of_eq hj.2, W.callPosProb_some_of_ne rfl hj.1.symm, sub_sub_cancel]
    rw [hsome]
    have hi_mem : i ∈ W.groupDiseases g := (W.mem_groupDiseases_iff g i).mpr rfl
    have hsum_er : (∑ j ∈ (W.groupDiseases g).erase i, W.groupProb g * W.prevalence j) =
        W.groupProb g * (∑ j ∈ W.groupDiseases g, W.prevalence j - W.prevalence i) := by
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub hi_mem]
    rw [hsum_er, TriageWorkflow.nonDiseasedGroupFrac_def]
    ring
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, hE_meas, hinter]
  have hg' : W.groupProb g ≠ 0 := hg.ne'
  have h1π : 1 - W.prevalence i ≠ 0 := sub_ne_zero.mpr hπ.ne'
  field_simp [hg', h1π]

end ConditionalProbability

end Papers.arxiv_2510_27104
