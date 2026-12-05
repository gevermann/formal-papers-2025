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

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Multi-AI, Multi-Disease Triage Workflow Structure and Canonical Probability Space

Formalization under standard Lean axioms of the multi-group, multi-disease, multi-AI triage
workflow structure, canonical finite sample space, probability measure, and priority-class event
partition (§2.1–2.2) of Michelle Mastrianni, Rucha Deshpande, Frank W. Samuelson, and Yee Lam
Elim Thompson, *A Quantitative Framework to Predict Wait-Time Impacts Due to AI-Triage Devices in
a Multi-AI, Multi-Disease Workflow* (`arXiv:2510.27104v1`).

## Main declarations

- `Papers.arxiv_2510_27104.TriageWorkflow`: universe-polymorphic multi-group, multi-disease,
  multi-AI triage workflow over image groups `G` and priority-ranked conditions `Fin N`.
- `Papers.arxiv_2510_27104.CaseOutcome`, `TriageWorkflow.casePMF`, `TriageWorkflow.caseMeasure`:
  canonical finite `PMF` and probability `Measure` over `(group, disease, aiPos)` scan outcomes
  with mutually exclusive within-group conditions and conditionally independent AI binary calls.
- `TriageWorkflow.diseasedEvent`, `TriageWorkflow.nonDiseasedGroupEvent`,
  `TriageWorkflow.nonDiseasedEvent`, `TriageWorkflow.triagePosEvent`,
  `TriageWorkflow.triageSetPosEvent`, `TriageWorkflow.triageNegEvent`: measurable workflow events.
- `TriageWorkflow.pairwise_disjoint_triagePosEvent`,
  `TriageWorkflow.disjoint_triagePosEvent_triageNegEvent`,
  `TriageWorkflow.iUnion_triagePosEvent_union_triageNegEvent`: disjoint priority-class partition
  of `CaseOutcome G N`.
- `TriageWorkflow.triagePosProb`, `TriageWorkflow.triageSetPosProb`,
  `TriageWorkflow.triageNegProb`, `TriageWorkflow.measureReal_group_disease_cylinder`: priority
  class probabilities and cylinder factorization formula.

## Source correspondence

Anchored to `main.tex` (`arXiv:2510.27104v1`):
- §2.1–2.2 (`\label{sec:parameters}`, lines 62–118): image groups $M$, ranked disease conditions
  $B$, AI sensitivities/specificities $(\mathrm{Se}_i, \mathrm{Sp}_i)$ with inactive `None`
  represented as $(\mathrm{Se}_i, \mathrm{Sp}_i) = (0, 1)$, and priority-class probabilities
  $p_i^+$, $\pi_S^+$, and $p^-$.

## Formalization Notes

In §2.2 (line 108) $\pi_i$ is informally described as fraction of all queue cases, whereas §4.2
(line 265), Appendix A.1 (line 454, $1 - \sum_{j \in B_i} \pi_j$), Appendix A.2 (line 475), and
Appendix A.3 (line 522, $\mathbb{P}(\text{diseased } b_j) = g_j \cdot \pi_j$) consistently define
$\pi_j$ as within-group disease prevalence and $g_{\mathrm{grp}(j)} \pi_j$ as overall queue
prevalence. Formalized using the consistent within-group prevalence convention of §4.2 and
Appendices A.1–A.3.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2510_27104

universe u

/-! ### 1. Multi-group, multi-disease, multi-AI workflow structure -/

/-- A multi-group, multi-disease, multi-AI triage workflow (§2.1–2.2) over finite image-group
index type `G` and `N` priority-ranked disease conditions `Fin N` (`0` = highest priority). -/
@[ext]
structure TriageWorkflow (G : Type u) [Fintype G] (N : ℕ) where
  /-- Unique image group containing each disease condition $b_i$. -/
  groupOf : Fin N → G
  /-- Fraction $g_m$ of all arriving patient images belonging to image group $m$. -/
  groupProb : G → ℝ
  /-- Group probabilities form a probability distribution over `G`. -/
  isProbDist_groupProb : IsProbDist groupProb
  /-- Within-group prevalence $\pi_j$ of disease condition $b_j$ inside `groupOf j`. -/
  prevalence : Fin N → ℝ
  /-- Within-group disease prevalences are nonnegative. -/
  prevalence_nonneg : ∀ j : Fin N, 0 ≤ prevalence j
  /-- Mutually exclusive conditions within any image group have total prevalence at most `1`. -/
  sum_prevalence_le_one :
    ∀ (g : G) (S : Finset (Fin N)), (∀ j ∈ S, groupOf j = g) → ∑ j ∈ S, prevalence j ≤ 1
  /-- Sensitivity $\mathrm{Se}_i \in [0, 1]$ of AI device $a_i$ (`0` when no AI targets $b_i$). -/
  sens : Fin N → ℝ
  /-- Each AI sensitivity lies in `[0, 1]`. -/
  sens_mem_Icc : ∀ i : Fin N, sens i ∈ Set.Icc 0 1
  /-- Specificity $\mathrm{Sp}_i \in [0, 1]$ of AI device $a_i$ (`1` when no AI targets $b_i$). -/
  spec : Fin N → ℝ
  /-- Each AI specificity lies in `[0, 1]`. -/
  spec_mem_Icc : ∀ i : Fin N, spec i ∈ Set.Icc 0 1

/-- Elementary single-case outcome recording image group, optional disease condition (`none` for
non-diseased), and binary AI call vector across `Fin N`. -/
@[ext]
structure CaseOutcome (G : Type u) (N : ℕ) where
  /-- Image group of the arriving patient scan. -/
  group : G
  /-- True condition (`some j` for disease $b_j$, `none` for non-diseased). -/
  disease : Option (Fin N)
  /-- Binary call vector (`aiPos i = true` when AI $a_i$ flags the scan positive). -/
  aiPos : Fin N → Bool

/-- Canonical equivalence between `CaseOutcome G N` and `G × Option (Fin N) × (Fin N → Bool)`. -/
def caseOutcomeEquiv (G : Type u) (N : ℕ) :
    CaseOutcome G N ≃ G × Option (Fin N) × (Fin N → Bool) where
  toFun ω := (ω.group, ω.disease, ω.aiPos)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv ω := by cases ω; rfl
  right_inv t := by rcases t with ⟨_, _, _⟩; rfl

/-- Finite-type instance on `CaseOutcome G N` induced by `caseOutcomeEquiv`. -/
instance instFintypeCaseOutcome (G : Type u) [Fintype G] (N : ℕ) :
    Fintype (CaseOutcome G N) :=
  Fintype.ofEquiv _ (caseOutcomeEquiv G N).symm

/-- Discrete measurable space on `CaseOutcome G N`. -/
instance instMeasurableSpaceCaseOutcome (G : Type u) (N : ℕ) :
    MeasurableSpace (CaseOutcome G N) := ⊤

/-- Every subset of `CaseOutcome G N` is measurable under the discrete measurable structure. -/
instance instDiscreteMeasurableSpaceCaseOutcome (G : Type u) (N : ℕ) :
    DiscreteMeasurableSpace (CaseOutcome G N) := ⟨fun _ ↦ trivial⟩

section WorkflowProb

variable {G : Type u} [Fintype G] {N : ℕ}

/-- Finite set $B_g$ of disease conditions belonging to image group `g`. -/
noncomputable def TriageWorkflow.groupDiseases (W : TriageWorkflow G N) (g : G) :
    Finset (Fin N) := by
  classical exact Finset.univ.filter (fun j ↦ W.groupOf j = g)

@[simp, grind =]
theorem TriageWorkflow.mem_groupDiseases_iff (W : TriageWorkflow G N) (g : G) (j : Fin N) :
    j ∈ W.groupDiseases g ↔ W.groupOf j = g := by
  classical simp [TriageWorkflow.groupDiseases]

/-- Total within-group disease prevalence in group `g` is at most `1`. -/
theorem TriageWorkflow.sum_groupDiseases_prevalence_le_one (W : TriageWorkflow G N) (g : G) :
    ∑ j ∈ W.groupDiseases g, W.prevalence j ≤ 1 :=
  W.sum_prevalence_le_one g (W.groupDiseases g) fun _ hj ↦ (W.mem_groupDiseases_iff g _).mp hj

/-- Within-group non-diseased probability $1 - \sum_{j \in B_g} \pi_j$. -/
noncomputable def TriageWorkflow.nonDiseasedGroupFrac (W : TriageWorkflow G N) (g : G) : ℝ :=
  1 - ∑ j ∈ W.groupDiseases g, W.prevalence j

theorem TriageWorkflow.nonDiseasedGroupFrac_def (W : TriageWorkflow G N) (g : G) :
    W.nonDiseasedGroupFrac g = 1 - ∑ j ∈ W.groupDiseases g, W.prevalence j := by rfl

theorem TriageWorkflow.nonDiseasedGroupFrac_nonneg (W : TriageWorkflow G N) (g : G) :
    0 ≤ W.nonDiseasedGroupFrac g :=
  sub_nonneg.mpr (W.sum_groupDiseases_prevalence_le_one g)

/-- Predicate stating that AI device $a_i$ is inactive (`None`, i.e. $\mathrm{Se}_i = 0$ and
$\mathrm{Sp}_i = 1$, §2.2 line 113). -/
def TriageWorkflow.IsInactiveAI (W : TriageWorkflow G N) (i : Fin N) : Prop :=
  W.sens i = 0 ∧ W.spec i = 1

@[simp, grind =]
theorem TriageWorkflow.isInactiveAI_iff (W : TriageWorkflow G N) (i : Fin N) :
    W.IsInactiveAI i ↔ W.sens i = 0 ∧ W.spec i = 1 := by rfl

/-- Joint probability of image group `g` and true disease status `d : Option (Fin N)`. -/
noncomputable def TriageWorkflow.statusProb (W : TriageWorkflow G N) (g : G) :
    Option (Fin N) → ℝ
  | some j => by classical exact if W.groupOf j = g then W.groupProb g * W.prevalence j else 0
  | none => W.groupProb g * W.nonDiseasedGroupFrac g

@[simp]
theorem TriageWorkflow.statusProb_none (W : TriageWorkflow G N) (g : G) :
    W.statusProb g none = W.groupProb g * W.nonDiseasedGroupFrac g := by rfl

theorem TriageWorkflow.statusProb_some_of_eq (W : TriageWorkflow G N) {g : G} {j : Fin N}
    (h : W.groupOf j = g) : W.statusProb g (some j) = W.groupProb g * W.prevalence j := by
  classical simp [TriageWorkflow.statusProb, h]

theorem TriageWorkflow.statusProb_some_of_ne (W : TriageWorkflow G N) {g : G} {j : Fin N}
    (h : W.groupOf j ≠ g) : W.statusProb g (some j) = 0 := by
  classical simp [TriageWorkflow.statusProb, h]

/-- Conditional positive-call probability of AI `k` given image group `g` and disease status `d`. -/
noncomputable def TriageWorkflow.callPosProb (W : TriageWorkflow G N) (g : G)
    (d : Option (Fin N)) (k : Fin N) : ℝ := by
  classical
  exact if W.groupOf k = g then
    match d with
    | some j => if k = j then W.sens k else 1 - W.spec k
    | none => 1 - W.spec k
  else 0

theorem TriageWorkflow.callPosProb_none_of_eq (W : TriageWorkflow G N) {g : G} {k : Fin N}
    (hk : W.groupOf k = g) : W.callPosProb g none k = 1 - W.spec k := by
  classical simp [TriageWorkflow.callPosProb, hk]

theorem TriageWorkflow.callPosProb_some_self (W : TriageWorkflow G N) {g : G} {j : Fin N}
    (hj : W.groupOf j = g) : W.callPosProb g (some j) j = W.sens j := by
  classical simp [TriageWorkflow.callPosProb, hj]

theorem TriageWorkflow.callPosProb_some_of_ne (W : TriageWorkflow G N) {g : G} {j k : Fin N}
    (hk : W.groupOf k = g) (hkj : k ≠ j) :
    W.callPosProb g (some j) k = 1 - W.spec k := by
  classical simp [TriageWorkflow.callPosProb, hk, hkj]

private def bernWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private lemma bernWeight_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (b : Bool) :
    0 ≤ bernWeight p b := by
  cases b <;> simp [bernWeight] <;> linarith [hp.1, hp.2]

private lemma sum_prod_bernWeight_cylinder (q : Fin N → ℝ) (Ppos Pneg : Finset (Fin N))
    (hdisj : Disjoint Ppos Pneg) :
    (∑ c : Fin N → Bool,
      if (∀ k ∈ Ppos, c k = true) ∧ (∀ k ∈ Pneg, c k = false) then
        ∏ k : Fin N, bernWeight (q k) (c k)
      else 0) =
      (∏ k ∈ Ppos, q k) * (∏ k ∈ Pneg, (1 - q k)) := by
  let factor : Fin N → Bool → ℝ := fun k b ↦
    if k ∈ Ppos then (if b = true then q k else 0)
    else if k ∈ Pneg then (if b = false then 1 - q k else 0)
    else bernWeight (q k) b
  have hpoint : ∀ c : Fin N → Bool,
      (if (∀ k ∈ Ppos, c k = true) ∧ (∀ k ∈ Pneg, c k = false) then
        ∏ k : Fin N, bernWeight (q k) (c k)
      else 0) = ∏ k : Fin N, factor k (c k) := by
    intro c
    by_cases hc : (∀ k ∈ Ppos, c k = true) ∧ (∀ k ∈ Pneg, c k = false)
    · rw [ite_eq_left hc]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases hk1 : k ∈ Ppos
      · simp [factor, hk1, hc.1 k hk1, bernWeight]
      · by_cases hk2 : k ∈ Pneg
        · simp [factor, hk1, hk2, hc.2 k hk2, bernWeight]
        · simp [factor, hk1, hk2]
    · rw [ite_eq_right hc]
      push Not at hc
      symm
      by_cases h1 : ∀ k ∈ Ppos, c k = true
      · obtain ⟨k, hk, hck⟩ := hc h1
        have hknot : k ∉ Ppos := Finset.disjoint_right.mp hdisj hk
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        cases hcb : c k
        · exact absurd hcb hck
        · simp [factor, hknot, hk]
      · push Not at h1
        obtain ⟨k, hk, hck⟩ := h1
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        cases hcb : c k
        · simp [factor, hk]
        · exact absurd hcb hck
  simp_rw [hpoint]
  rw [← Fintype.prod_sum]
  have hsum_k : ∀ k : Fin N, (∑ b : Bool, factor k b) =
      if k ∈ Ppos then q k else if k ∈ Pneg then 1 - q k else 1 := by
    intro k
    by_cases hk1 : k ∈ Ppos
    · simp [factor, hk1]
    · by_cases hk2 : k ∈ Pneg
      · simp [factor, hk1, hk2]
      · simp [factor, hk1, hk2, bernWeight]
  simp_rw [hsum_k]
  have hsplit1 : ∀ k : Fin N,
      (if k ∈ Ppos then q k else if k ∈ Pneg then 1 - q k else 1) =
        (if k ∈ Ppos then q k else 1) * (if k ∈ Pneg then 1 - q k else 1) := by
    intro k
    by_cases hk1 : k ∈ Ppos
    · have hk2 : k ∉ Pneg := Finset.disjoint_left.mp hdisj hk1
      simp [hk1, hk2]
    · simp [hk1]
  simp_rw [hsplit1, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Elementary point mass of an outcome `ω : CaseOutcome G N` under workflow `W`. -/
noncomputable def TriageWorkflow.outcomeWeight (W : TriageWorkflow G N)
    (ω : CaseOutcome G N) : ℝ :=
  W.statusProb ω.group ω.disease *
    ∏ k : Fin N, if ω.aiPos k then W.callPosProb ω.group ω.disease k
      else 1 - W.callPosProb ω.group ω.disease k

private lemma outcomeWeight_eq_bernWeight (W : TriageWorkflow G N) (ω : CaseOutcome G N) :
    W.outcomeWeight ω = W.statusProb ω.group ω.disease *
      ∏ k : Fin N, bernWeight (W.callPosProb ω.group ω.disease k) (ω.aiPos k) := rfl

private lemma statusProb_nonneg (W : TriageWorkflow G N) (g : G) (d : Option (Fin N)) :
    0 ≤ W.statusProb g d := by
  classical
  cases d with
  | none =>
    exact mul_nonneg (W.isProbDist_groupProb.nonneg g) (W.nonDiseasedGroupFrac_nonneg g)
  | some j =>
    simp only [TriageWorkflow.statusProb]
    split_ifs
    · exact mul_nonneg (W.isProbDist_groupProb.nonneg g) (W.prevalence_nonneg j)
    · exact le_rfl

private lemma callPosProb_mem_Icc (W : TriageWorkflow G N) (g : G) (d : Option (Fin N))
    (k : Fin N) : W.callPosProb g d k ∈ Set.Icc 0 1 := by
  classical
  cases d with
  | none =>
    simp only [TriageWorkflow.callPosProb]
    split_ifs
    · have hsp := W.spec_mem_Icc k
      exact ⟨by linarith [hsp.2], by linarith [hsp.1]⟩
    · exact ⟨le_rfl, zero_le_one⟩
  | some j =>
    simp only [TriageWorkflow.callPosProb]
    split_ifs
    · exact W.sens_mem_Icc k
    · have hsp := W.spec_mem_Icc k
      exact ⟨by linarith [hsp.2], by linarith [hsp.1]⟩
    · exact ⟨le_rfl, zero_le_one⟩

private lemma sum_statusProb (W : TriageWorkflow G N) (g : G) :
    (∑ d : Option (Fin N), W.statusProb g d) = W.groupProb g := by
  classical
  rw [Fintype.sum_option]
  simp only [TriageWorkflow.statusProb, TriageWorkflow.nonDiseasedGroupFrac,
    TriageWorkflow.groupDiseases]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  ring

/-- `W.outcomeWeight` is a valid probability distribution on `CaseOutcome G N`. -/
theorem TriageWorkflow.isProbDist_outcomeWeight (W : TriageWorkflow G N) :
    IsProbDist W.outcomeWeight := by
  rw [isProbDist_iff]
  refine ⟨fun ω ↦ ?_, ?_⟩
  · rw [outcomeWeight_eq_bernWeight]
    exact mul_nonneg (statusProb_nonneg W ω.group ω.disease)
      (Finset.prod_nonneg fun k _ ↦ bernWeight_nonneg (callPosProb_mem_Icc W _ _ k) _)
  · rw [← (caseOutcomeEquiv G N).symm.sum_comp]
    simp only [caseOutcomeEquiv, Equiv.coe_fn_symm_mk, outcomeWeight_eq_bernWeight]
    rw [Fintype.sum_prod_type, Fintype.sum_congr _ _ fun g ↦ Fintype.sum_prod_type _]
    have hinner : ∀ (g : G) (d : Option (Fin N)),
        (∑ c : Fin N → Bool, W.statusProb g d *
          ∏ k : Fin N, bernWeight (W.callPosProb g d k) (c k)) = W.statusProb g d := by
      intro g d
      rw [← Finset.mul_sum]
      have hcyl :=
        sum_prod_bernWeight_cylinder (W.callPosProb g d) ∅ ∅ (Finset.disjoint_empty_left ∅)
      have hcond : ∀ c : Fin N → Bool,
          ((∀ k ∈ (∅ : Finset (Fin N)), c k = true) ∧
            (∀ k ∈ (∅ : Finset (Fin N)), c k = false)) ↔ True := by simp
      simp_rw [hcond, ite_true, Finset.prod_empty, mul_one] at hcyl
      rw [hcyl, mul_one]
    simp_rw [hinner, sum_statusProb]
    exact W.isProbDist_groupProb.sum_eq_one

/-- Canonical probability mass function of a single arriving patient scan in workflow `W`. -/
noncomputable def TriageWorkflow.casePMF (W : TriageWorkflow G N) : PMF (CaseOutcome G N) :=
  W.isProbDist_outcomeWeight.toPMF

theorem TriageWorkflow.casePMF_def (W : TriageWorkflow G N) :
    W.casePMF = W.isProbDist_outcomeWeight.toPMF := by rfl

/-- Canonical probability measure on `CaseOutcome G N` induced by `W.casePMF`. -/
noncomputable def TriageWorkflow.caseMeasure (W : TriageWorkflow G N) :
    Measure (CaseOutcome G N) :=
  W.casePMF.toMeasure

theorem TriageWorkflow.caseMeasure_def (W : TriageWorkflow G N) :
    W.caseMeasure = W.casePMF.toMeasure := by rfl

/-- `W.caseMeasure` is a probability measure for every `TriageWorkflow`. -/
instance TriageWorkflow.instIsProbabilityMeasureCaseMeasure (W : TriageWorkflow G N) :
    IsProbabilityMeasure W.caseMeasure := by
  rw [TriageWorkflow.caseMeasure_def]
  infer_instance

/-- Real measure of an event `s` under `W.caseMeasure` equals its finite indicator sum. -/
theorem TriageWorkflow.measureReal_caseMeasure_eq_sum (W : TriageWorkflow G N)
    (s : Set (CaseOutcome G N)) :
    W.caseMeasure.real s = ∑ ω : CaseOutcome G N, s.indicator W.outcomeWeight ω := by
  classical
  rw [measureReal_def, TriageWorkflow.caseMeasure_def, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun ω _ ↦ ?_)]
  · refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, TriageWorkflow.casePMF_def,
        IsProbDist.toReal_toPMF_apply]
    · simp [Set.indicator_of_notMem hω]
  · by_cases hω : ω ∈ s
    · simp [Set.indicator_of_mem hω, PMF.apply_ne_top]
    · simp [Set.indicator_of_notMem hω]

/-! ### 2. Workflow events and priority-class partition -/

/-- Event that the arriving patient scan has disease condition $b_j$. -/
def TriageWorkflow.diseasedEvent (_W : TriageWorkflow G N) (j : Fin N) :
    Set (CaseOutcome G N) :=
  {ω | ω.disease = some j}

@[simp, grind =]
theorem TriageWorkflow.mem_diseasedEvent_iff (W : TriageWorkflow G N) (j : Fin N)
    (ω : CaseOutcome G N) : ω ∈ W.diseasedEvent j ↔ ω.disease = some j := by rfl

/-- Event that the arriving scan belongs to image group `g` and has no disease condition. -/
def TriageWorkflow.nonDiseasedGroupEvent (_W : TriageWorkflow G N) (g : G) :
    Set (CaseOutcome G N) :=
  {ω | ω.group = g ∧ ω.disease = none}

@[simp, grind =]
theorem TriageWorkflow.mem_nonDiseasedGroupEvent_iff (W : TriageWorkflow G N) (g : G)
    (ω : CaseOutcome G N) :
    ω ∈ W.nonDiseasedGroupEvent g ↔ ω.group = g ∧ ω.disease = none := by rfl

/-- Event that the arriving scan has no disease condition (`ND`). -/
def TriageWorkflow.nonDiseasedEvent (_W : TriageWorkflow G N) : Set (CaseOutcome G N) :=
  {ω | ω.disease = none}

@[simp, grind =]
theorem TriageWorkflow.mem_nonDiseasedEvent_iff (W : TriageWorkflow G N)
    (ω : CaseOutcome G N) : ω ∈ W.nonDiseasedEvent ↔ ω.disease = none := by rfl

/-- Event $a_i^+$ that a scan belongs to `W.groupOf i`, is flagged positive by AI $a_i$, and is
negative for all higher-priority AIs $a_k$ ($k < i$) in the same image group (§2.2 line 116,
Appendix A.1 line 447). -/
def TriageWorkflow.triagePosEvent (W : TriageWorkflow G N) (i : Fin N) :
    Set (CaseOutcome G N) :=
  {ω | ω.group = W.groupOf i ∧ ω.aiPos i = true ∧
    ∀ k : Fin N, W.groupOf k = W.groupOf i → k < i → ω.aiPos k = false}

@[simp, grind =]
theorem TriageWorkflow.mem_triagePosEvent_iff (W : TriageWorkflow G N) (i : Fin N)
    (ω : CaseOutcome G N) :
    ω ∈ W.triagePosEvent i ↔ ω.group = W.groupOf i ∧ ω.aiPos i = true ∧
      ∀ k : Fin N, W.groupOf k = W.groupOf i → k < i → ω.aiPos k = false := by rfl

/-- Event that a scan is triaged positive by some AI in set `S` (Appendix A.1 line 458). -/
def TriageWorkflow.triageSetPosEvent (W : TriageWorkflow G N) (S : Finset (Fin N)) :
    Set (CaseOutcome G N) :=
  ⋃ k ∈ S, W.triagePosEvent k

@[simp, grind =]
theorem TriageWorkflow.mem_triageSetPosEvent_iff (W : TriageWorkflow G N) (S : Finset (Fin N))
    (ω : CaseOutcome G N) :
    ω ∈ W.triageSetPosEvent S ↔ ∃ k ∈ S, ω ∈ W.triagePosEvent k := by
  simp only [TriageWorkflow.triageSetPosEvent, Set.mem_iUnion, exists_prop]

/-- Event $a^-$ that a scan is labeled AI-negative by all AIs in its image group (Appendix A.2
line 496). -/
def TriageWorkflow.triageNegEvent (W : TriageWorkflow G N) : Set (CaseOutcome G N) :=
  {ω | ∀ k : Fin N, W.groupOf k = ω.group → ω.aiPos k = false}

@[simp, grind =]
theorem TriageWorkflow.mem_triageNegEvent_iff (W : TriageWorkflow G N) (ω : CaseOutcome G N) :
    ω ∈ W.triageNegEvent ↔ ∀ k : Fin N, W.groupOf k = ω.group → ω.aiPos k = false := by rfl

/-- Hierarchical AI-positive events `W.triagePosEvent i` are pairwise disjoint. -/
theorem TriageWorkflow.pairwise_disjoint_triagePosEvent (W : TriageWorkflow G N) :
    Pairwise (fun i j ↦ Disjoint (W.triagePosEvent i) (W.triagePosEvent j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro ω hi hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hfalse := hj.2.2 i (hi.1.symm.trans hj.1) hlt
    exact Bool.false_ne_true (hfalse.symm.trans hi.2.1)
  · exact hij rfl
  · have hfalse := hi.2.2 j (hj.1.symm.trans hi.1) hgt
    exact Bool.false_ne_true (hfalse.symm.trans hj.2.1)

/-- Each `W.triagePosEvent i` is disjoint from `W.triageNegEvent`. -/
theorem TriageWorkflow.disjoint_triagePosEvent_triageNegEvent (W : TriageWorkflow G N)
    (i : Fin N) : Disjoint (W.triagePosEvent i) W.triageNegEvent := by
  rw [Set.disjoint_left]
  intro ω hi hneg
  exact Bool.false_ne_true ((hneg i hi.1.symm).symm.trans hi.2.1)

/-- The hierarchical classes `W.triagePosEvent i` together with `W.triageNegEvent` partition the
entire sample space `CaseOutcome G N`. -/
theorem TriageWorkflow.iUnion_triagePosEvent_union_triageNegEvent (W : TriageWorkflow G N) :
    (⋃ i : Fin N, W.triagePosEvent i) ∪ W.triageNegEvent = Set.univ := by
  classical
  ext ω
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
  let S : Finset (Fin N) := Finset.univ.filter (fun k ↦ W.groupOf k = ω.group ∧ ω.aiPos k = true)
  by_cases hS : S.Nonempty
  · left
    refine ⟨S.min' hS, ?_⟩
    have hmem : S.min' hS ∈ S := Finset.min'_mem S hS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    refine ⟨hmem.1.symm, hmem.2, fun k hk hlt ↦ ?_⟩
    by_contra htrue
    have hk_true : ω.aiPos k = true := Bool.eq_true_of_not_eq_false htrue
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.trans hmem.1, hk_true⟩
    exact not_le_of_gt hlt (Finset.min'_le S k hkS)
  · right
    intro k hk
    by_contra htrue
    have hk_true : ω.aiPos k = true := Bool.eq_true_of_not_eq_false htrue
    exact hS ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk, hk_true⟩⟩

/-! ### 3. Priority-class probabilities and cylinder factorization -/

/-- Priority-class probability $p_i^+ = \mathbb{P}(a_i^+)$ among all arriving scans. -/
noncomputable def TriageWorkflow.triagePosProb (W : TriageWorkflow G N) (i : Fin N) : ℝ :=
  W.caseMeasure.real (W.triagePosEvent i)

theorem TriageWorkflow.triagePosProb_def (W : TriageWorkflow G N) (i : Fin N) :
    W.triagePosProb i = W.caseMeasure.real (W.triagePosEvent i) := by rfl

/-- Cumulative AI-positive probability $\pi_S^+ = \mathbb{P}(\bigcup_{k \in S} a_k^+)$ (Appendix
A.1 line 458). -/
noncomputable def TriageWorkflow.triageSetPosProb (W : TriageWorkflow G N)
    (S : Finset (Fin N)) : ℝ :=
  W.caseMeasure.real (W.triageSetPosEvent S)

theorem TriageWorkflow.triageSetPosProb_def (W : TriageWorkflow G N) (S : Finset (Fin N)) :
    W.triageSetPosProb S = W.caseMeasure.real (W.triageSetPosEvent S) := by rfl

/-- Overall AI-negative probability $p^- = \mathbb{P}(a^-)$ among all arriving scans. -/
noncomputable def TriageWorkflow.triageNegProb (W : TriageWorkflow G N) : ℝ :=
  W.caseMeasure.real W.triageNegEvent

theorem TriageWorkflow.triageNegProb_def (W : TriageWorkflow G N) :
    W.triageNegProb = W.caseMeasure.real W.triageNegEvent := by rfl

theorem TriageWorkflow.triagePosProb_nonneg (W : TriageWorkflow G N) (i : Fin N) :
    0 ≤ W.triagePosProb i := by exact measureReal_nonneg

theorem TriageWorkflow.triageNegProb_nonneg (W : TriageWorkflow G N) :
    0 ≤ W.triageNegProb := by exact measureReal_nonneg

/-- Joint probability of `(group = g, disease = d)` and disjoint positive/negative AI call
constraints under `W.caseMeasure`. -/
theorem TriageWorkflow.measureReal_group_disease_cylinder (W : TriageWorkflow G N) (g : G)
    (d : Option (Fin N)) (Ppos Pneg : Finset (Fin N)) (hdisj : Disjoint Ppos Pneg) :
    W.caseMeasure.real {ω | ω.group = g ∧ ω.disease = d ∧
      (∀ k ∈ Ppos, ω.aiPos k = true) ∧ (∀ k ∈ Pneg, ω.aiPos k = false)} =
      W.statusProb g d * (∏ k ∈ Ppos, W.callPosProb g d k) *
        (∏ k ∈ Pneg, (1 - W.callPosProb g d k)) := by
  classical
  rw [W.measureReal_caseMeasure_eq_sum, ← (caseOutcomeEquiv G N).symm.sum_comp]
  simp only [caseOutcomeEquiv, Equiv.coe_fn_symm_mk, Set.indicator, Set.mem_ofPred_eq,
    outcomeWeight_eq_bernWeight]
  rw [Fintype.sum_prod_type]
  have hg : ∀ g' : G,
      (∑ p : Option (Fin N) × (Fin N → Bool),
        if g' = g ∧ p.1 = d ∧ (∀ k ∈ Ppos, p.2 k = true) ∧ (∀ k ∈ Pneg, p.2 k = false) then
          W.statusProb g' p.1 * ∏ k : Fin N, bernWeight (W.callPosProb g' p.1 k) (p.2 k)
        else 0) =
      if g' = g then
        W.statusProb g d * (∏ k ∈ Ppos, W.callPosProb g d k) *
          (∏ k ∈ Pneg, (1 - W.callPosProb g d k))
      else 0 := by
    intro g'
    by_cases hg' : g' = g
    · subst hg'
      rw [ite_eq_left rfl, Fintype.sum_prod_type]
      dsimp only
      have hd : ∀ d' : Option (Fin N),
          (∑ c : Fin N → Bool,
            if g' = g' ∧ d' = d ∧ (∀ k ∈ Ppos, c k = true) ∧ (∀ k ∈ Pneg, c k = false) then
              W.statusProb g' d' * ∏ k : Fin N, bernWeight (W.callPosProb g' d' k) (c k)
            else 0) =
          if d' = d then
            W.statusProb g' d * (∏ k ∈ Ppos, W.callPosProb g' d k) *
              (∏ k ∈ Pneg, (1 - W.callPosProb g' d k))
          else 0 := by
        intro d'
        by_cases hd' : d' = d
        · subst hd'
          rw [ite_eq_left rfl]
          have hsum_c :
              (∑ c : Fin N → Bool,
                if g' = g' ∧ d' = d' ∧ (∀ k ∈ Ppos, c k = true) ∧ (∀ k ∈ Pneg, c k = false) then
                  W.statusProb g' d' * ∏ k : Fin N, bernWeight (W.callPosProb g' d' k) (c k)
                else 0) =
              ∑ c : Fin N → Bool,
                W.statusProb g' d' *
                  (if (∀ k ∈ Ppos, c k = true) ∧ (∀ k ∈ Pneg, c k = false) then
                    ∏ k : Fin N, bernWeight (W.callPosProb g' d' k) (c k)
                  else 0) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            by_cases hc : (∀ k ∈ Ppos, c k = true) ∧ (∀ k ∈ Pneg, c k = false) <;> simp [hc]
          rw [hsum_c, ← Finset.mul_sum,
            sum_prod_bernWeight_cylinder (W.callPosProb g' d') Ppos Pneg hdisj, mul_assoc]
        · simp [hd']
      rw [Finset.sum_congr rfl fun d' _ ↦ hd d', Finset.sum_ite_eq']
      simp
    · simp [hg']
  rw [Finset.sum_congr rfl fun g' _ ↦ hg g', Finset.sum_ite_eq']
  simp

end WorkflowProb

end Papers.arxiv_2510_27104
