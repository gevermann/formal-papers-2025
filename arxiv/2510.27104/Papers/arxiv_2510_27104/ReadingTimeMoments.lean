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

public import Papers.arxiv_2510_27104.SubgroupWaitTime
public import TauCeti.Probability.Distributions.Hyperexponential.Basic

/-!
# Hyperexponential Reading-Time Mixtures, Moments, and Triage Invariance (§3.1.4)

Formalization under standard Lean axioms of the hyperexponential mixture reading-time measures,
bridges to `TauCeti.Probability.hyperexponentialMeasure`, first moments, second moments, and
triage-invariance laws (§3.1 line 126 and §3.1.4) of Michelle
Mastrianni, Rucha Deshpande, Frank W. Samuelson, and Yee Lam Elim Thompson, *A Quantitative
Framework to Predict Wait-Time Impacts Due to AI-Triage Devices in a Multi-AI, Multi-Disease
Workflow* (`arXiv:2510.27104v1`).

## Main declarations

- `TriageWorkflow.outcomeReadMeasure`, `TriageWorkflow.outcomeReadRate`,
  `TriageWorkflow.classPosReadMeasure`, `TriageWorkflow.classNegReadMeasure`,
  `TriageWorkflow.overallReadMeasure`: hyperexponential mixture measures on `ℝ` built from
  `ProbabilityTheory.expMeasure` and identified with `TauCeti.Probability.hyperexponentialMeasure`
  (`TriageWorkflow.classPosReadMeasure_eq_hyperexponentialMeasure`,
  `TriageWorkflow.classNegReadMeasure_eq_hyperexponentialMeasure`,
  `TriageWorkflow.overallReadMeasure_eq_hyperexponentialMeasure`).
- `TriageWorkflow.classPosMeanRead_eq`, `TriageWorkflow.classPosSecondMoment_eq`,
  `TriageWorkflow.classNegMeanRead_eq`, `TriageWorkflow.classNegSecondMoment_eq`: Bochner integral
  derivations of $S_k$, $V_k$, $S_-$, and $V_-$ (§3.1.4 lines 190–210).
- `TriageWorkflow.sum_triagePosProb_mul_classPosMeanRead_add`,
  `TriageWorkflow.sum_triagePosProb_mul_classPosSecondMoment_add`,
  `TriageWorkflow.overallMeanRead_eq`, `TriageWorkflow.overallSecondMoment_eq`: total service-work
  conservation and invariance of unconditional moments under AI triage (§3.1 line 126).
- `TriageWorkflow.classPosMoments_const`, `TriageWorkflow.classNegMoments_const`,
  `TriageWorkflow.overallMoments_const`: uniform reading-time specializations.

## Source correspondence

Anchored to `main.tex` (`arXiv:2510.27104v1`):
- §3.1 (`\label{sec:theory}`, line 126): invariance of overall reading-time distribution across
  all patients under AI triage.
- §3.1.4 (`\label{subsec:NPhierarchical}`, lines 188–210): hyperexponential mixture reading-time
  distributions and moments $S_k, V_k, S_-, V_-$.

## Formalization Notes

In §3.1.4 line 174, $V$ is informally referred to in prose as "the variances $V$ of the reading
time distributions", whereas line 194 and lines 196–197, 208–209 explicitly define $V_k$ and $V_-$
as the second moments $\mathbb{E}[T^2] = \sum \mathbb{P}(\cdot) \cdot 2 S^2$ required by Cobham's
Pollaczek–Khinchine numerator (Eq. 4–5). In line 191, the non-diseased reading time is written
$S_{j,\mathrm{ND}}$ outside the $b_j$ sum, meaning the group non-diseased reading time
$S_{\mathrm{grp}(i),\mathrm{ND}}$ (§2.2 line 114).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2510_27104

universe u

section ReadingTimeMoments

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

private lemma integrable_finset_sum_measure {ι : Type*} (s : Finset ι) (ν : ι → Measure ℝ)
    {f : ℝ → ℝ} (hf : ∀ i ∈ s, Integrable f (ν i)) : Integrable f (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure {ι : Type*} (s : Finset ι) (ν : ι → Measure ℝ)
    {f : ℝ → ℝ} (hf : ∀ i ∈ s, Integrable f (ν i)) :
    ∫ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ x, f x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrest : ∀ i ∈ s, Integrable f (ν i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, integral_add_measure (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_measure s ν hrest), ih hrest, Finset.sum_insert ha]

private lemma integrable_id_exp_inv {s : ℝ} (hs : 0 < s) :
    Integrable (fun t : ℝ ↦ t) (expMeasure s⁻¹) := by
  simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure (inv_pos.mpr hs) 1

private lemma integrable_sq_exp_inv {s : ℝ} (hs : 0 < s) :
    Integrable (fun t : ℝ ↦ t ^ 2) (expMeasure s⁻¹) :=
  TauCeti.Probability.integrable_pow_expMeasure (inv_pos.mpr hs) 2

variable {G : Type u} [Fintype G] {N : ℕ}

/-! ### 1. Hyperexponential mixture reading-time measures and moments -/

/-- Conditional reading-time probability measure on `ℝ` for a scan outcome `ω`: exponential with
mean `readDis j` when `ω.disease = some j`, and exponential with mean `readNonDis ω.group` when
`ω.disease = none`. -/
noncomputable def TriageWorkflow.outcomeReadMeasure (_W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (ω : CaseOutcome G N) : Measure ℝ :=
  match ω.disease with
  | some j => expMeasure (readDis j)⁻¹
  | none => expMeasure (readNonDis ω.group)⁻¹

/-- Hyperexponential reading-time distribution on `ℝ` of priority class $a_i^+$. -/
noncomputable def TriageWorkflow.classPosReadMeasure (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (i : Fin N) : Measure ℝ :=
  ∑ ω : CaseOutcome G N,
    (W.caseMeasure[|W.triagePosEvent i] {ω}) • W.outcomeReadMeasure readDis readNonDis ω

/-- Hyperexponential reading-time distribution on `ℝ` of the AI-negative class $a^-$. -/
noncomputable def TriageWorkflow.classNegReadMeasure (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) : Measure ℝ :=
  ∑ ω : CaseOutcome G N,
    (W.caseMeasure[|W.triageNegEvent] {ω}) • W.outcomeReadMeasure readDis readNonDis ω

/-- Unconditional reading-time distribution on `ℝ` across all arriving scans in workflow `W`. -/
noncomputable def TriageWorkflow.overallReadMeasure (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) : Measure ℝ :=
  ∑ ω : CaseOutcome G N, (W.caseMeasure {ω}) • W.outcomeReadMeasure readDis readNonDis ω

/-- Mean reading time $S_i = \int t \, \mathrm{d}\nu_{a_i^+}$ of priority class $a_i^+$. -/
noncomputable def TriageWorkflow.classPosMeanRead (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (i : Fin N) : ℝ :=
  ∫ t, t ∂(W.classPosReadMeasure readDis readNonDis i)

theorem TriageWorkflow.classPosMeanRead_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (i : Fin N) :
    W.classPosMeanRead readDis readNonDis i =
      ∫ t, t ∂(W.classPosReadMeasure readDis readNonDis i) := by rfl

/-- Second moment $V_i = \int t^2 \, \mathrm{d}\nu_{a_i^+}$ of priority class $a_i^+$. -/
noncomputable def TriageWorkflow.classPosSecondMoment (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (i : Fin N) : ℝ :=
  ∫ t, t ^ 2 ∂(W.classPosReadMeasure readDis readNonDis i)

theorem TriageWorkflow.classPosSecondMoment_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (i : Fin N) :
    W.classPosSecondMoment readDis readNonDis i =
      ∫ t, t ^ 2 ∂(W.classPosReadMeasure readDis readNonDis i) := by rfl

/-- Mean reading time $S_- = \int t \, \mathrm{d}\nu_{a^-}$ of the AI-negative class $a^-$. -/
noncomputable def TriageWorkflow.classNegMeanRead (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) : ℝ :=
  ∫ t, t ∂(W.classNegReadMeasure readDis readNonDis)

theorem TriageWorkflow.classNegMeanRead_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) :
    W.classNegMeanRead readDis readNonDis =
      ∫ t, t ∂(W.classNegReadMeasure readDis readNonDis) := by rfl

/-- Second moment $V_- = \int t^2 \, \mathrm{d}\nu_{a^-}$ of the AI-negative class $a^-$. -/
noncomputable def TriageWorkflow.classNegSecondMoment (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) : ℝ :=
  ∫ t, t ^ 2 ∂(W.classNegReadMeasure readDis readNonDis)

theorem TriageWorkflow.classNegSecondMoment_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) :
    W.classNegSecondMoment readDis readNonDis =
      ∫ t, t ^ 2 ∂(W.classNegReadMeasure readDis readNonDis) := by rfl

/-- Unconditional mean reading time $S_{\mathrm{eff}} = \int t \, \mathrm{d}\nu$ across all
arriving scans. -/
noncomputable def TriageWorkflow.overallMeanRead (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) : ℝ :=
  ∫ t, t ∂(W.overallReadMeasure readDis readNonDis)

theorem TriageWorkflow.overallMeanRead_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) :
    W.overallMeanRead readDis readNonDis =
      ∫ t, t ∂(W.overallReadMeasure readDis readNonDis) := by rfl

/-- Unconditional second moment $V_{\mathrm{eff}} = \int t^2 \, \mathrm{d}\nu$ across all scans. -/
noncomputable def TriageWorkflow.overallSecondMoment (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) : ℝ :=
  ∫ t, t ^ 2 ∂(W.overallReadMeasure readDis readNonDis)

theorem TriageWorkflow.overallSecondMoment_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) :
    W.overallSecondMoment readDis readNonDis =
      ∫ t, t ^ 2 ∂(W.overallReadMeasure readDis readNonDis) := by rfl

/-! ### 2. Closed-form moment derivations -/

private lemma integrable_outcomeReadMeasure (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ} (f : ℝ → ℝ)
    (hDis : ∀ j, Integrable f (expMeasure (readDis j)⁻¹))
    (hNonDis : ∀ g, Integrable f (expMeasure (readNonDis g)⁻¹)) (ω : CaseOutcome G N) :
    Integrable f (W.outcomeReadMeasure readDis readNonDis ω) := by
  cases h : ω.disease <;> simp [TriageWorkflow.outcomeReadMeasure, h, hDis, hNonDis]

private lemma measureReal_eq_sum_singleton (μ : Measure (CaseOutcome G N)) [IsFiniteMeasure μ]
    (s : Set (CaseOutcome G N)) :
    μ.real s = ∑ ω : CaseOutcome G N, s.indicator (fun ω ↦ μ.real {ω}) ω := by
  classical
  have hs : s = ⋃ ω ∈ (Finset.univ.filter (· ∈ s)), ({ω} : Set (CaseOutcome G N)) := by
    ext ω; simp
  rw [hs, measureReal_biUnion_finset
    (fun ω₁ _ ω₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun _ _ ↦ MeasurableSet.of_discrete), Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ s <;> simp [hω]

private lemma integral_mixture_outcomeReadMeasure (W : TriageWorkflow G N)
    (μ : Measure (CaseOutcome G N)) [IsFiniteMeasure μ]
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ} (f : ℝ → ℝ)
    (hDis : ∀ j, Integrable f (expMeasure (readDis j)⁻¹))
    (hNonDis : ∀ g, Integrable f (expMeasure (readNonDis g)⁻¹)) :
    ∫ t, f t ∂(∑ ω : CaseOutcome G N, (μ {ω}) • W.outcomeReadMeasure readDis readNonDis ω) =
      (∑ j : Fin N, μ.real (W.diseasedEvent j) * ∫ t, f t ∂(expMeasure (readDis j)⁻¹)) +
        ∑ g : G, μ.real (W.nonDiseasedGroupEvent g) *
          ∫ t, f t ∂(expMeasure (readNonDis g)⁻¹) := by
  classical
  rw [integral_finset_sum_measure Finset.univ _ fun ω _ ↦
    (integrable_outcomeReadMeasure W f hDis hNonDis ω).smul_measure (measure_ne_top μ {ω})]
  simp_rw [integral_smul_measure, smul_eq_mul, ← measureReal_def]
  have hpoint : ∀ ω : CaseOutcome G N,
      μ.real {ω} * (∫ t, f t ∂W.outcomeReadMeasure readDis readNonDis ω) =
        (∑ j : Fin N, (W.diseasedEvent j).indicator (fun x ↦ μ.real {x}) ω *
          ∫ t, f t ∂(expMeasure (readDis j)⁻¹)) +
        (∑ g : G, (W.nonDiseasedGroupEvent g).indicator (fun x ↦ μ.real {x}) ω *
          ∫ t, f t ∂(expMeasure (readNonDis g)⁻¹)) := by
    intro ω
    cases hd : ω.disease with
    | none =>
      have hdis0 : ∀ j : Fin N, (W.diseasedEvent j).indicator (fun x ↦ μ.real {x}) ω = 0 :=
        fun j ↦ Set.indicator_of_notMem (by simp [hd]) _
      have hnd : ∀ g : G, (W.nonDiseasedGroupEvent g).indicator (fun x ↦ μ.real {x}) ω *
          ∫ t, f t ∂(expMeasure (readNonDis g)⁻¹) =
          if ω.group = g then μ.real {ω} * ∫ t, f t ∂(expMeasure (readNonDis g)⁻¹) else 0 := by
        intro g
        by_cases hg : ω.group = g
        · have hmem : ω ∈ W.nonDiseasedGroupEvent g := by simp [hg, hd]
          simp [Set.indicator_of_mem hmem, hg]
        · have hnot : ω ∉ W.nonDiseasedGroupEvent g := by simp [hg]
          rw [Set.indicator_of_notMem hnot, zero_mul, ite_eq_right hg]
      simp_rw [hdis0, zero_mul, Finset.sum_const_zero, zero_add, hnd]
      simp [TriageWorkflow.outcomeReadMeasure, hd]
    | some j₀ =>
      have hnd0 : ∀ g : G, (W.nonDiseasedGroupEvent g).indicator (fun x ↦ μ.real {x}) ω = 0 :=
        fun g ↦ Set.indicator_of_notMem (by simp [hd]) _
      have hdis : ∀ j : Fin N, (W.diseasedEvent j).indicator (fun x ↦ μ.real {x}) ω *
          ∫ t, f t ∂(expMeasure (readDis j)⁻¹) =
          if j₀ = j then μ.real {ω} * ∫ t, f t ∂(expMeasure (readDis j)⁻¹) else 0 := by
        intro j
        by_cases hj : j₀ = j
        · have hmem : ω ∈ W.diseasedEvent j := by simp [hd, hj]
          simp [Set.indicator_of_mem hmem, hj]
        · have hnot : ω ∉ W.diseasedEvent j := by simp [hd, hj]
          rw [Set.indicator_of_notMem hnot, zero_mul, ite_eq_right hj]
      simp_rw [hnd0, zero_mul, Finset.sum_const_zero, add_zero, hdis]
      simp [TriageWorkflow.outcomeReadMeasure, hd]
  simp_rw [hpoint, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, ← measureReal_eq_sum_singleton μ (W.diseasedEvent j)]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← Finset.sum_mul, ← measureReal_eq_sum_singleton μ (W.nonDiseasedGroupEvent g)]

private lemma cond_nonDiseasedGroup_triagePos_of_ne (W : TriageWorkflow G N) {i : Fin N} {g : G}
    (hg : g ≠ W.groupOf i) :
    (W.caseMeasure[|W.triagePosEvent i]).real (W.nonDiseasedGroupEvent g) = 0 := by
  have hempty : W.triagePosEvent i ∩ W.nonDiseasedGroupEvent g = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, TriageWorkflow.mem_triagePosEvent_iff,
      TriageWorkflow.mem_nonDiseasedGroupEvent_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    exact hg (h2.symm.trans h1)
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, hempty, measure_empty, mul_zero,
    ENNReal.toReal_zero]

private lemma cond_nonDiseasedGroup_triagePos_self (W : TriageWorkflow G N) (i : Fin N) :
    (W.caseMeasure[|W.triagePosEvent i]).real (W.nonDiseasedGroupEvent (W.groupOf i)) =
      (W.caseMeasure[|W.triagePosEvent i]).real W.nonDiseasedEvent := by
  have heq : W.triagePosEvent i ∩ W.nonDiseasedGroupEvent (W.groupOf i) =
      W.triagePosEvent i ∩ W.nonDiseasedEvent := by
    ext ω
    simp only [Set.mem_inter_iff, TriageWorkflow.mem_triagePosEvent_iff,
      TriageWorkflow.mem_nonDiseasedGroupEvent_iff, TriageWorkflow.mem_nonDiseasedEvent_iff]
    tauto
  rw [measureReal_def, measureReal_def, cond_apply MeasurableSet.of_discrete,
    cond_apply MeasurableSet.of_discrete, heq]

/-- Closed-form hyperexponential mean reading time $S_i$ of priority class $a_i^+$. -/
theorem TriageWorkflow.classPosMeanRead_eq (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g) (i : Fin N) :
    W.classPosMeanRead readDis readNonDis i =
      (∑ j ∈ W.groupDiseases (W.groupOf i),
        (W.caseMeasure[|W.triagePosEvent i]).real (W.diseasedEvent j) * readDis j) +
        (W.caseMeasure[|W.triagePosEvent i]).real W.nonDiseasedEvent *
          readNonDis (W.groupOf i) := by
  classical
  rw [TriageWorkflow.classPosMeanRead_def, TriageWorkflow.classPosReadMeasure,
    integral_mixture_outcomeReadMeasure W _ (fun t ↦ t)
      (fun j ↦ integrable_id_exp_inv (hDis j))
      (fun g ↦ integrable_id_exp_inv (hNonDis g))]
  congr 1
  · symm
    rw [Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      rw [mem_groupDiseases_iff] at hj
      rw [W.cond_diseased_triagePos_of_ne_group hj, zero_mul]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr (hDis j)), inv_inv]
  · rw [Finset.sum_eq_single (W.groupOf i)
      (fun g _ hg ↦ by rw [cond_nonDiseasedGroup_triagePos_of_ne W hg, zero_mul])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot),
      cond_nonDiseasedGroup_triagePos_self W i,
      TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr (hNonDis (W.groupOf i))), inv_inv]

/-- Closed-form hyperexponential second moment $V_i$ of priority class $a_i^+$. -/
theorem TriageWorkflow.classPosSecondMoment_eq (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g) (i : Fin N) :
    W.classPosSecondMoment readDis readNonDis i =
      (∑ j ∈ W.groupDiseases (W.groupOf i),
        (W.caseMeasure[|W.triagePosEvent i]).real (W.diseasedEvent j) * (2 * readDis j ^ 2)) +
        (W.caseMeasure[|W.triagePosEvent i]).real W.nonDiseasedEvent *
          (2 * readNonDis (W.groupOf i) ^ 2) := by
  classical
  rw [TriageWorkflow.classPosSecondMoment_def, TriageWorkflow.classPosReadMeasure,
    integral_mixture_outcomeReadMeasure W _ (fun t ↦ t ^ 2)
      (fun j ↦ integrable_sq_exp_inv (hDis j))
      (fun g ↦ integrable_sq_exp_inv (hNonDis g))]
  congr 1
  · symm
    rw [Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      rw [mem_groupDiseases_iff] at hj
      rw [W.cond_diseased_triagePos_of_ne_group hj, zero_mul]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TauCeti.Probability.integral_sq_expMeasure (inv_pos.mpr (hDis j)), inv_pow, div_inv_eq_mul]
  · rw [Finset.sum_eq_single (W.groupOf i)
      (fun g _ hg ↦ by rw [cond_nonDiseasedGroup_triagePos_of_ne W hg, zero_mul])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot),
      cond_nonDiseasedGroup_triagePos_self W i,
      TauCeti.Probability.integral_sq_expMeasure (inv_pos.mpr (hNonDis (W.groupOf i))), inv_pow,
      div_inv_eq_mul]

/-- Closed-form hyperexponential mean reading time $S_-$ of the AI-negative class $a^-$. -/
theorem TriageWorkflow.classNegMeanRead_eq (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g) :
    W.classNegMeanRead readDis readNonDis =
      ∑ g : G,
        ((∑ j ∈ W.groupDiseases g,
          (W.caseMeasure[|W.triageNegEvent]).real (W.diseasedEvent j) * readDis j) +
          (W.caseMeasure[|W.triageNegEvent]).real (W.nonDiseasedGroupEvent g) * readNonDis g) := by
  classical
  rw [TriageWorkflow.classNegMeanRead_def, TriageWorkflow.classNegReadMeasure,
    integral_mixture_outcomeReadMeasure W _ (fun t ↦ t)
      (fun j ↦ integrable_id_exp_inv (hDis j))
      (fun g ↦ integrable_id_exp_inv (hNonDis g)),
    Finset.sum_add_distrib]
  congr 1
  · have huniv : Finset.univ.biUnion W.groupDiseases = Finset.univ := by ext j; simp
    rw [← Finset.sum_biUnion (fun g₁ _ g₂ _ hne ↦ Finset.disjoint_left.mpr fun j h1 h2 ↦
      hne (((W.mem_groupDiseases_iff g₁ j).mp h1).symm.trans
        ((W.mem_groupDiseases_iff g₂ j).mp h2))), huniv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr (hDis j)), inv_inv]
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr (hNonDis g)), inv_inv]

/-- Closed-form hyperexponential second moment $V_-$ of the AI-negative class $a^-$. -/
theorem TriageWorkflow.classNegSecondMoment_eq (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g) :
    W.classNegSecondMoment readDis readNonDis =
      ∑ g : G,
        ((∑ j ∈ W.groupDiseases g,
          (W.caseMeasure[|W.triageNegEvent]).real (W.diseasedEvent j) * (2 * readDis j ^ 2)) +
          (W.caseMeasure[|W.triageNegEvent]).real (W.nonDiseasedGroupEvent g) *
            (2 * readNonDis g ^ 2)) := by
  classical
  rw [TriageWorkflow.classNegSecondMoment_def, TriageWorkflow.classNegReadMeasure,
    integral_mixture_outcomeReadMeasure W _ (fun t ↦ t ^ 2)
      (fun j ↦ integrable_sq_exp_inv (hDis j))
      (fun g ↦ integrable_sq_exp_inv (hNonDis g)),
    Finset.sum_add_distrib]
  congr 1
  · have huniv : Finset.univ.biUnion W.groupDiseases = Finset.univ := by ext j; simp
    rw [← Finset.sum_biUnion (fun g₁ _ g₂ _ hne ↦ Finset.disjoint_left.mpr fun j h1 h2 ↦
      hne (((W.mem_groupDiseases_iff g₁ j).mp h1).symm.trans
        ((W.mem_groupDiseases_iff g₂ j).mp h2))), huniv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TauCeti.Probability.integral_sq_expMeasure (inv_pos.mpr (hDis j)), inv_pow, div_inv_eq_mul]
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [TauCeti.Probability.integral_sq_expMeasure (inv_pos.mpr (hNonDis g)), inv_pow,
      div_inv_eq_mul]

/-- Unconditional mean reading time $S_{\mathrm{eff}}$ depends only on group probabilities,
within-group prevalences, and subgroup reading times (invariant under AI `sens`/`spec`). -/
theorem TriageWorkflow.overallMeanRead_eq (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g) :
    W.overallMeanRead readDis readNonDis =
      (∑ j : Fin N, W.groupProb (W.groupOf j) * W.prevalence j * readDis j) +
        ∑ g : G, W.groupProb g * W.nonDiseasedGroupFrac g * readNonDis g := by
  rw [TriageWorkflow.overallMeanRead_def, TriageWorkflow.overallReadMeasure,
    integral_mixture_outcomeReadMeasure W _ (fun t ↦ t)
      (fun j ↦ integrable_id_exp_inv (hDis j))
      (fun g ↦ integrable_id_exp_inv (hNonDis g))]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [W.measureReal_diseasedEvent j,
      TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr (hDis j)), inv_inv]
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [W.measureReal_nonDiseasedGroupEvent g,
      TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr (hNonDis g)), inv_inv]

/-- Unconditional second moment $V_{\mathrm{eff}}$ depends only on group probabilities,
within-group prevalences, and subgroup reading times (invariant under AI `sens`/`spec`). -/
theorem TriageWorkflow.overallSecondMoment_eq (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g) :
    W.overallSecondMoment readDis readNonDis =
      (∑ j : Fin N, W.groupProb (W.groupOf j) * W.prevalence j * (2 * readDis j ^ 2)) +
        ∑ g : G, W.groupProb g * W.nonDiseasedGroupFrac g * (2 * readNonDis g ^ 2) := by
  rw [TriageWorkflow.overallSecondMoment_def, TriageWorkflow.overallReadMeasure,
    integral_mixture_outcomeReadMeasure W _ (fun t ↦ t ^ 2)
      (fun j ↦ integrable_sq_exp_inv (hDis j))
      (fun g ↦ integrable_sq_exp_inv (hNonDis g))]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [W.measureReal_diseasedEvent j,
      TauCeti.Probability.integral_sq_expMeasure (inv_pos.mpr (hDis j)), inv_pow, div_inv_eq_mul]
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [W.measureReal_nonDiseasedGroupEvent g,
      TauCeti.Probability.integral_sq_expMeasure (inv_pos.mpr (hNonDis g)), inv_pow, div_inv_eq_mul]

/-! ### 3. Total-work conservation and uniform reading-time specializations -/

private lemma sum_cond_measureReal_singleton_eq (W : TriageWorkflow G N) (ω : CaseOutcome G N) :
    (∑ i : Fin N, W.triagePosProb i * (W.caseMeasure[|W.triagePosEvent i]).real {ω}) +
      W.triageNegProb * (W.caseMeasure[|W.triageNegEvent]).real {ω} =
      W.caseMeasure.real {ω} := by
  have hpos : ∀ i : Fin N,
      W.triagePosProb i * (W.caseMeasure[|W.triagePosEvent i]).real {ω} =
        W.caseMeasure.real (W.triagePosEvent i ∩ {ω}) := fun i ↦ by
    rw [mul_comm, TriageWorkflow.triagePosProb_def,
      mul_cond_measureReal_eq_inter W.caseMeasure (W.triagePosEvent i) {ω}, Set.inter_comm]
  have hneg :
      W.triageNegProb * (W.caseMeasure[|W.triageNegEvent]).real {ω} =
        W.caseMeasure.real (W.triageNegEvent ∩ {ω}) := by
    rw [mul_comm, TriageWorkflow.triageNegProb_def,
      mul_cond_measureReal_eq_inter W.caseMeasure W.triageNegEvent {ω}, Set.inter_comm]
  simp_rw [hpos, hneg]
  rw [← measureReal_iUnion_fintype
      (fun i₁ i₂ hne ↦ (W.pairwise_disjoint_triagePosEvent hne).mono
        Set.inter_subset_left Set.inter_subset_left)
      (fun _ ↦ MeasurableSet.of_discrete),
    ← Set.iUnion_inter,
    ← measureReal_union
      ((Set.disjoint_iUnion_left.mpr W.disjoint_triagePosEvent_triageNegEvent).mono
        Set.inter_subset_left Set.inter_subset_left)
      MeasurableSet.of_discrete,
    ← Set.union_inter_distrib_right, W.iUnion_triagePosEvent_union_triageNegEvent, Set.univ_inter]

private lemma sum_triage_mixture_integral (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ} (f : ℝ → ℝ)
    (hint : ∀ ω : CaseOutcome G N, Integrable f (W.outcomeReadMeasure readDis readNonDis ω)) :
    (∑ i : Fin N, W.triagePosProb i *
        ∫ t, f t ∂(W.classPosReadMeasure readDis readNonDis i)) +
      W.triageNegProb * ∫ t, f t ∂(W.classNegReadMeasure readDis readNonDis) =
      ∫ t, f t ∂(W.overallReadMeasure readDis readNonDis) := by
  simp only [TriageWorkflow.classPosReadMeasure, TriageWorkflow.classNegReadMeasure,
    TriageWorkflow.overallReadMeasure]
  simp_rw [integral_finset_sum_measure Finset.univ _ fun ω _ ↦
    (hint ω).smul_measure (measure_ne_top _ {ω}), integral_smul_measure, smul_eq_mul,
    ← measureReal_def, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← add_mul, sum_cond_measureReal_singleton_eq]

/-- Law of total first moment: probability-weighted priority-class mean reading times equal the
unconditional workflow mean reading time $S_{\mathrm{eff}}$. -/
theorem TriageWorkflow.sum_triagePosProb_mul_classPosMeanRead_add (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g) :
    (∑ i : Fin N, W.triagePosProb i * W.classPosMeanRead readDis readNonDis i) +
      W.triageNegProb * W.classNegMeanRead readDis readNonDis =
      W.overallMeanRead readDis readNonDis :=
  sum_triage_mixture_integral W (fun t ↦ t)
    (integrable_outcomeReadMeasure W (fun t ↦ t)
      (fun j ↦ integrable_id_exp_inv (hDis j))
      (fun g ↦ integrable_id_exp_inv (hNonDis g)))

/-- Law of total second moment: probability-weighted priority-class second moments equal the
unconditional workflow second moment $V_{\mathrm{eff}}$. -/
theorem TriageWorkflow.sum_triagePosProb_mul_classPosSecondMoment_add (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g) :
    (∑ i : Fin N, W.triagePosProb i * W.classPosSecondMoment readDis readNonDis i) +
      W.triageNegProb * W.classNegSecondMoment readDis readNonDis =
      W.overallSecondMoment readDis readNonDis :=
  sum_triage_mixture_integral W (fun t ↦ t ^ 2)
    (integrable_outcomeReadMeasure W (fun t ↦ t ^ 2)
      (fun j ↦ integrable_sq_exp_inv (hDis j))
      (fun g ↦ integrable_sq_exp_inv (hNonDis g)))

/-- Under uniform reading time $S > 0$ across all conditions and groups, $S_i = S$ and
$V_i = 2 S^2$ whenever $p_i^+ > 0$. -/
theorem TriageWorkflow.classPosMoments_const (W : TriageWorkflow G N) {S : ℝ} (hS : 0 < S)
    {i : Fin N} (hi : 0 < W.triagePosProb i) :
    W.classPosMeanRead (fun _ ↦ S) (fun _ ↦ S) i = S ∧
      W.classPosSecondMoment (fun _ ↦ S) (fun _ ↦ S) i = 2 * S ^ 2 := by
  have hsum : (∑ j ∈ W.groupDiseases (W.groupOf i),
      (W.caseMeasure[|W.triagePosEvent i]).real (W.diseasedEvent j)) =
      ∑ j : Fin N, (W.caseMeasure[|W.triagePosEvent i]).real (W.diseasedEvent j) :=
    Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      rw [mem_groupDiseases_iff] at hj
      exact W.cond_diseased_triagePos_of_ne_group hj
  constructor
  · rw [W.classPosMeanRead_eq (fun _ ↦ hS) (fun _ ↦ hS) i, W.cond_nonDiseased_triagePos hi,
      ← Finset.sum_mul, hsum]
    ring
  · rw [W.classPosSecondMoment_eq (fun _ ↦ hS) (fun _ ↦ hS) i, W.cond_nonDiseased_triagePos hi,
      ← Finset.sum_mul, hsum]
    ring

/-- Under uniform reading time $S > 0$ across all conditions and groups, $S_- = S$ and
$V_- = 2 S^2$ whenever $p^- > 0$. -/
theorem TriageWorkflow.classNegMoments_const (W : TriageWorkflow G N) {S : ℝ} (hS : 0 < S)
    (hneg : 0 < W.triageNegProb) :
    W.classNegMeanRead (fun _ ↦ S) (fun _ ↦ S) = S ∧
      W.classNegSecondMoment (fun _ ↦ S) (fun _ ↦ S) = 2 * S ^ 2 := by
  have hne : W.caseMeasure W.triageNegEvent ≠ 0 :=
    fun h0 ↦ by simp [TriageWorkflow.triageNegProb_def, measureReal_def, h0] at hneg
  have : IsProbabilityMeasure (W.caseMeasure[|W.triageNegEvent]) := cond_isProbabilityMeasure hne
  have huniv : (W.caseMeasure[|W.triageNegEvent]).real Set.univ = 1 := probReal_univ
  have hpart : (⋃ j : Fin N, W.diseasedEvent j) ∪ (⋃ g : G, W.nonDiseasedGroupEvent g) =
      Set.univ := by ext ω; cases h : ω.disease <;> simp [h]
  have hdisj1 : Disjoint (⋃ j : Fin N, W.diseasedEvent j)
      (⋃ g : G, W.nonDiseasedGroupEvent g) := by
    rw [Set.disjoint_iUnion_left]
    intro j
    rw [Set.disjoint_iUnion_right]
    intro g
    rw [Set.disjoint_left]
    intro ω h1 h2
    rw [mem_diseasedEvent_iff] at h1
    rw [mem_nonDiseasedGroupEvent_iff] at h2
    rw [h2.2] at h1
    nomatch h1
  have hdisj_j : Pairwise (fun j₁ j₂ ↦ Disjoint (W.diseasedEvent j₁) (W.diseasedEvent j₂)) := by
    intro j₁ j₂ hne'
    rw [Set.disjoint_left]
    intro ω h1 h2
    rw [mem_diseasedEvent_iff] at h1 h2
    exact hne' (Option.some.inj (h1.symm.trans h2))
  have hdisj_g : Pairwise
      (fun g₁ g₂ ↦ Disjoint (W.nonDiseasedGroupEvent g₁) (W.nonDiseasedGroupEvent g₂)) := by
    intro g₁ g₂ hne'
    rw [Set.disjoint_left]
    intro ω h1 h2
    rw [mem_nonDiseasedGroupEvent_iff] at h1 h2
    exact hne' (h1.1.symm.trans h2.1)
  rw [← hpart, measureReal_union hdisj1 MeasurableSet.of_discrete,
    measureReal_iUnion_fintype hdisj_j (fun _ ↦ MeasurableSet.of_discrete),
    measureReal_iUnion_fintype hdisj_g (fun _ ↦ MeasurableSet.of_discrete)] at huniv
  have hbij : (∑ g : G, ∑ j ∈ W.groupDiseases g,
      (W.caseMeasure[|W.triageNegEvent]).real (W.diseasedEvent j)) =
      ∑ j : Fin N, (W.caseMeasure[|W.triageNegEvent]).real (W.diseasedEvent j) := by
    classical
    have hu : Finset.univ.biUnion W.groupDiseases = Finset.univ := by ext j; simp
    rw [← Finset.sum_biUnion (fun g₁ _ g₂ _ hne' ↦ Finset.disjoint_left.mpr fun j h1 h2 ↦
      hne' (((W.mem_groupDiseases_iff g₁ j).mp h1).symm.trans
        ((W.mem_groupDiseases_iff g₂ j).mp h2))), hu]
  constructor
  · rw [W.classNegMeanRead_eq (fun _ ↦ hS) (fun _ ↦ hS), Finset.sum_add_distrib]
    simp_rw [← Finset.sum_mul]
    rw [hbij, ← add_mul, huniv, one_mul]
  · rw [W.classNegSecondMoment_eq (fun _ ↦ hS) (fun _ ↦ hS), Finset.sum_add_distrib]
    simp_rw [← Finset.sum_mul]
    rw [hbij, ← add_mul, huniv, one_mul]

/-- Under uniform reading time $S > 0$, $S_{\mathrm{eff}} = S$ and $V_{\mathrm{eff}} = 2 S^2$. -/
theorem TriageWorkflow.overallMoments_const (W : TriageWorkflow G N) {S : ℝ} (hS : 0 < S) :
    W.overallMeanRead (fun _ ↦ S) (fun _ ↦ S) = S ∧
      W.overallSecondMoment (fun _ ↦ S) (fun _ ↦ S) = 2 * S ^ 2 := by
  classical
  have htot : (∑ j : Fin N, W.groupProb (W.groupOf j) * W.prevalence j) +
      (∑ g : G, W.groupProb g * W.nonDiseasedGroupFrac g) = 1 := by
    have hbij : (∑ j : Fin N, W.groupProb (W.groupOf j) * W.prevalence j) =
        ∑ g : G, ∑ j ∈ W.groupDiseases g, W.groupProb g * W.prevalence j := by
      have huniv : (Finset.univ : Finset (Fin N)) = Finset.univ.biUnion W.groupDiseases := by
        ext j; simp
      conv_lhs => rw [huniv]
      rw [Finset.sum_biUnion (fun g₁ _ g₂ _ hne ↦ Finset.disjoint_left.mpr fun j h1 h2 ↦
        hne (((W.mem_groupDiseases_iff g₁ j).mp h1).symm.trans
          ((W.mem_groupDiseases_iff g₂ j).mp h2)))]
      refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(W.mem_groupDiseases_iff g j).mp hj]
    rw [hbij, ← Finset.sum_add_distrib]
    have h_g : ∀ g : G, (∑ j ∈ W.groupDiseases g, W.groupProb g * W.prevalence j) +
        W.groupProb g * W.nonDiseasedGroupFrac g = W.groupProb g := by
      intro g
      rw [← Finset.mul_sum, TriageWorkflow.nonDiseasedGroupFrac_def]
      ring
    simp_rw [h_g]
    exact W.isProbDist_groupProb.sum_eq_one
  constructor
  · rw [W.overallMeanRead_eq (fun _ ↦ hS) (fun _ ↦ hS), ← Finset.sum_mul, ← Finset.sum_mul,
      ← add_mul, htot, one_mul]
  · rw [W.overallSecondMoment_eq (fun _ ↦ hS) (fun _ ↦ hS), ← Finset.sum_mul, ← Finset.sum_mul,
      ← add_mul, htot, one_mul]

/-- Exponential reading rate $\mu_\omega = 1 / S_\omega$ associated with scan outcome `ω`. -/
noncomputable def TriageWorkflow.outcomeReadRate (_W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (ω : CaseOutcome G N) : ℝ :=
  match ω.disease with
  | some j => (readDis j)⁻¹
  | none => (readNonDis ω.group)⁻¹

private lemma outcomeReadMeasure_eq_expMeasure_outcomeReadRate (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (ω : CaseOutcome G N) :
    W.outcomeReadMeasure readDis readNonDis ω =
      expMeasure (W.outcomeReadRate readDis readNonDis ω) := by
  cases h : ω.disease <;> simp [TriageWorkflow.outcomeReadMeasure,
    TriageWorkflow.outcomeReadRate, h]

private lemma outcomeReadRate_pos (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g) (ω : CaseOutcome G N) :
    0 < W.outcomeReadRate readDis readNonDis ω := by
  cases h : ω.disease <;> simp [TriageWorkflow.outcomeReadRate, h, inv_pos, hDis, hNonDis]

private noncomputable def caseSimplex (μ : Measure (CaseOutcome G N)) [IsProbabilityMeasure μ] :
    Convexity.StdSimplex ℝ≥0 (CaseOutcome G N) where
  weights := Finsupp.equivFunOnFinite.symm fun ω ↦ (μ {ω}).toNNReal
  nonneg := fun _ ↦ bot_le
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change (∑ ω : CaseOutcome G N, (μ {ω}).toNNReal) = 1
    apply ENNReal.coe_injective
    push_cast
    have hcoe : ∀ ω : CaseOutcome G N, ((μ {ω}).toNNReal : ℝ≥0∞) = μ {ω} :=
      fun ω ↦ ENNReal.coe_toNNReal (measure_ne_top μ {ω})
    simp_rw [hcoe]
    have hpart : (⋃ ω ∈ (Finset.univ : Finset (CaseOutcome G N)), ({ω} : Set (CaseOutcome G N))) =
        Set.univ := by ext ω; simp
    rw [← measure_biUnion_finset
      (fun ω₁ _ ω₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ MeasurableSet.of_discrete), hpart, measure_univ]

private lemma mixture_eq_hyperexponentialMeasure (W : TriageWorkflow G N)
    (μ : Measure (CaseOutcome G N)) [IsProbabilityMeasure μ]
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g) :
    (∑ ω : CaseOutcome G N, (μ {ω}) • W.outcomeReadMeasure readDis readNonDis ω) =
      TauCeti.Probability.hyperexponentialMeasure (caseSimplex μ)
        (W.outcomeReadRate readDis readNonDis) := by
  rw [TauCeti.Probability.hyperexponentialMeasure_of_pos
    (fun ω _ ↦ outcomeReadRate_pos W hDis hNonDis ω)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hw : ((caseSimplex μ).weights ω : ℝ≥0∞) = μ {ω} := by
    change ((μ {ω}).toNNReal : ℝ≥0∞) = μ {ω}
    exact ENNReal.coe_toNNReal (measure_ne_top μ {ω})
  rw [hw, outcomeReadMeasure_eq_expMeasure_outcomeReadRate]

/-- Identification of the priority-class reading-time distribution `W.classPosReadMeasure` with
`TauCeti.Probability.hyperexponentialMeasure` whenever $p_i^+ > 0$ and reading times are positive
(§3.1.4). -/
theorem TriageWorkflow.classPosReadMeasure_eq_hyperexponentialMeasure (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g)
    {i : Fin N} (hi : 0 < W.triagePosProb i) :
    ∃ p : Convexity.StdSimplex ℝ≥0 (CaseOutcome G N),
      (∀ ω, (p.weights ω : ℝ) = (W.caseMeasure[|W.triagePosEvent i]).real {ω}) ∧
      W.classPosReadMeasure readDis readNonDis i =
        TauCeti.Probability.hyperexponentialMeasure p (W.outcomeReadRate readDis readNonDis) := by
  have hne : W.caseMeasure (W.triagePosEvent i) ≠ 0 := by
    intro h0
    simp [TriageWorkflow.triagePosProb_def, measureReal_def, h0] at hi
  let _ : IsProbabilityMeasure (W.caseMeasure[|W.triagePosEvent i]) :=
    cond_isProbabilityMeasure hne
  refine ⟨caseSimplex (W.caseMeasure[|W.triagePosEvent i]), fun ω ↦ rfl, ?_⟩
  exact mixture_eq_hyperexponentialMeasure W (W.caseMeasure[|W.triagePosEvent i]) hDis hNonDis

/-- Identification of the AI-negative reading-time distribution `W.classNegReadMeasure` with
`TauCeti.Probability.hyperexponentialMeasure` whenever $p^- > 0$ and reading times are positive
(§3.1.4). -/
theorem TriageWorkflow.classNegReadMeasure_eq_hyperexponentialMeasure (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g)
    (hneg : 0 < W.triageNegProb) :
    ∃ p : Convexity.StdSimplex ℝ≥0 (CaseOutcome G N),
      (∀ ω, (p.weights ω : ℝ) = (W.caseMeasure[|W.triageNegEvent]).real {ω}) ∧
      W.classNegReadMeasure readDis readNonDis =
        TauCeti.Probability.hyperexponentialMeasure p (W.outcomeReadRate readDis readNonDis) := by
  have hne : W.caseMeasure W.triageNegEvent ≠ 0 := by
    intro h0
    simp [TriageWorkflow.triageNegProb_def, measureReal_def, h0] at hneg
  let _ : IsProbabilityMeasure (W.caseMeasure[|W.triageNegEvent]) :=
    cond_isProbabilityMeasure hne
  refine ⟨caseSimplex (W.caseMeasure[|W.triageNegEvent]), fun ω ↦ rfl, ?_⟩
  exact mixture_eq_hyperexponentialMeasure W (W.caseMeasure[|W.triageNegEvent]) hDis hNonDis

/-- Identification of the unconditional reading-time distribution `W.overallReadMeasure` with
`TauCeti.Probability.hyperexponentialMeasure` for positive reading times (§3.1.4). -/
theorem TriageWorkflow.overallReadMeasure_eq_hyperexponentialMeasure (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g) :
    ∃ p : Convexity.StdSimplex ℝ≥0 (CaseOutcome G N),
      (∀ ω, (p.weights ω : ℝ) = W.caseMeasure.real {ω}) ∧
      W.overallReadMeasure readDis readNonDis =
        TauCeti.Probability.hyperexponentialMeasure p (W.outcomeReadRate readDis readNonDis) :=
  ⟨caseSimplex W.caseMeasure, fun _ ↦ rfl,
    mixture_eq_hyperexponentialMeasure W W.caseMeasure hDis hNonDis⟩

end ReadingTimeMoments

end Papers.arxiv_2510_27104
