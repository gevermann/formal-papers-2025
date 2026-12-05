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

public import Papers.arxiv_2510_27104.ReadingTimeMoments

/-!
# Control-Arm FIFO and Non-Preemptive Priority & Hierarchical Queueing Theory (§3.1.3–3.1.4)

Formalization under standard Lean axioms of the Poisson priority-class arrival rates, traffic
intensities, Pollaczek–Khinchine FIFO control-arm baseline (§2.2, §3.1 line 126), Cobham
multi-class non-preemptive hierarchical wait-times (Eq. 4–5, §3.1.4), Kleinrock's work
conservation law, 2-class non-preemptive priority wait-times (§3.1.3), and single-active-AI
protocol equivalence (§5.1 line 323) of Michelle Mastrianni, Rucha Deshpande, Frank W. Samuelson,
and Yee Lam Elim Thompson, *A Quantitative Framework to Predict Wait-Time Impacts Due to AI-Triage
Devices in a Multi-AI, Multi-Disease Workflow* (`arXiv:2510.27104v1`).

## Main declarations

- `TriageWorkflow.classPosArrRate`, `TriageWorkflow.allPosProb`, `TriageWorkflow.allPosArrRate`,
  `TriageWorkflow.classNegArrRate`, `TriageWorkflow.trafficIntensity`,
  `TriageWorkflow.fifoMeanWait`: Poisson class arrival rates, traffic intensities, and FIFO
  control-arm baseline (§2.2, §3.1 line 126, §3.1.4 lines 183–187).
- `TriageWorkflow.pkSecondMomentNum`, `TriageWorkflow.nonPreempHierPosWait`,
  `TriageWorkflow.nonPreempHierNegWait`, `TriageWorkflow.nonPreempHierDiseasedWait`,
  `TriageWorkflow.nonPreempHierWaitDiff`: multi-class non-preemptive hierarchical wait-times
  (Eq. 4–5).
- `TriageWorkflow.sum_traffic_mul_nonPreempHierWait`: Kleinrock's work-conservation law across all
  priority classes.
- `TriageWorkflow.nonPreempPrioPosWait`, `TriageWorkflow.nonPreempPrioNegWait`,
  `TriageWorkflow.nonPreempHier_eq_nonPreempPrio_of_single_active`: 2-class non-preemptive
  priority wait-times and single-active-AI equivalence with hierarchical protocol (§5.1 line 323).

## Source correspondence

Anchored to `main.tex` (`arXiv:2510.27104v1`):
- §2.2 (`\label{sec:parameters}`, lines 106, 115): Poisson subgroup thinning
  $\lambda_i = q_i \lambda$ and traffic intensity $\rho = \lambda / \mu_{\mathrm{eff}}$.
- §3.1 (`\label{sec:theory}`, line 126): invariance of without-AI FIFO control-arm mean wait-time.
- §3.1.3 (`\label{subsec:NPpriority}`, lines 154–168): 2-class non-preemptive priority workflow.
- §3.1.4 (`\label{subsec:NPhierarchical}`, lines 169–187): multi-class non-preemptive hierarchical
  Cobham formulas Eq. (4)–(5).
- §5.1 (`\label{sec:results}`, line 323): 1-AI equivalence of priority and hierarchical protocols.

## Formalization Notes

In §3.1.3, Eq. (2)–(3) transcribe Raicu
et al. (2023)'s 2-class *preemptive* M/M/1 equations rather than the 2-class combined
specialization of Cobham's non-preemptive Eq. (4)–(5). Here `nonPreempPrioPosWait` and
`nonPreempPrioNegWait` formalize the 2-class Cobham non-preemptive formulas consistent with Eq.
(4)–(5), §5.1 line 323, and §5.1 line 336, while the verbatim printed Eq. (2)–(3) expressions are
formalized in `PreemptiveQueue.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2510_27104

universe u

private lemma sum_fin_telescoping {N : ℕ} (f : ℝ → ℝ) (r : Fin N → ℝ) :
    (∑ k : Fin N,
      (f (∑ j ∈ Finset.univ.filter (· ≤ k), r j) -
        f (∑ j ∈ Finset.univ.filter (· < k), r j))) =
      f (∑ j : Fin N, r j) - f 0 := by
  have hstep : ∀ m : ℕ, m ≤ N →
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < m),
        (f (∑ j ∈ Finset.univ.filter (· ≤ k), r j) -
          f (∑ j ∈ Finset.univ.filter (· < k), r j))) =
        f (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < m), r j) - f 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      let k₀ : Fin N := ⟨m, hm⟩
      have hmem : ¬ k₀.val < m := lt_irrefl m
      have hfilt : Finset.univ.filter (fun k : Fin N ↦ k.val < m + 1) =
          insert k₀ (Finset.univ.filter (fun k : Fin N ↦ k.val < m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, k₀]
        omega
      have hlt : Finset.univ.filter (· < k₀) =
          Finset.univ.filter (fun j : Fin N ↦ j.val < m) := by
        ext j; simp [Fin.lt_def, k₀]
      have hle : Finset.univ.filter (· ≤ k₀) =
          Finset.univ.filter (fun j : Fin N ↦ j.val < m + 1) := by
        ext j; simp [Fin.le_def, k₀]
      rw [hfilt, Finset.sum_insert (by simp [hmem]), ih (Nat.le_of_succ_le hm), hlt, hle, ← hfilt]
      ring
  have huniv : Finset.univ.filter (fun k : Fin N ↦ k.val < N) = Finset.univ := by
    ext k; simp
  simpa only [huniv] using hstep N le_rfl

section NonPreemptiveQueue

variable {G : Type u} [Fintype G] {N : ℕ}

/-! ### 1. Arrival rates, traffic intensities, and without-AI FIFO baseline -/

/-- Arrival rate $\lambda_i = p_i^+ \lambda$ of priority class $a_i^+$. -/
noncomputable def TriageWorkflow.classPosArrRate (W : TriageWorkflow G N) (lam : ℝ)
    (i : Fin N) : ℝ :=
  W.triagePosProb i * lam

theorem TriageWorkflow.classPosArrRate_def (W : TriageWorkflow G N) (lam : ℝ) (i : Fin N) :
    W.classPosArrRate lam i = W.triagePosProb i * lam := by rfl

/-- Total AI-positive probability $p^+ = \sum_{i=1}^N p_i^+$ across all AI devices. -/
noncomputable def TriageWorkflow.allPosProb (W : TriageWorkflow G N) : ℝ :=
  ∑ i : Fin N, W.triagePosProb i

theorem TriageWorkflow.allPosProb_def (W : TriageWorkflow G N) :
    W.allPosProb = ∑ i : Fin N, W.triagePosProb i := by rfl

theorem TriageWorkflow.allPosProb_nonneg (W : TriageWorkflow G N) : 0 ≤ W.allPosProb :=
  Finset.sum_nonneg fun i _ ↦ W.triagePosProb_nonneg i

theorem TriageWorkflow.allPosProb_le_one (W : TriageWorkflow G N) : W.allPosProb ≤ 1 := by
  rw [TriageWorkflow.allPosProb_def]
  linarith [W.triageNegProb_eq_one_sub_sum, W.triageNegProb_nonneg]

theorem TriageWorkflow.triageSetPosProb_le_one (W : TriageWorkflow G N) (A : Finset (Fin N)) :
    W.triageSetPosProb A ≤ 1 := by
  have h1 : W.triageSetPosProb A ≤ W.allPosProb := by
    rw [W.triageSetPosProb_eq_sum, TriageWorkflow.allPosProb_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ ↦ W.triagePosProb_nonneg i
  exact h1.trans W.allPosProb_le_one

/-- Telescoping sum across cumulative AI-positive priority-prefix probabilities
$\pi_{\{j \le k\}}^+$ and $\pi_{\{j < k\}}^+$. -/
theorem TriageWorkflow.sum_triageSetPosProb_prefix_sub (W : TriageWorkflow G N) (f : ℝ → ℝ) :
    (∑ k : Fin N,
      (f (W.triageSetPosProb (Finset.univ.filter (· ≤ k))) -
        f (W.triageSetPosProb (Finset.univ.filter (· < k))))) =
      f W.allPosProb - f 0 := by
  simp_rw [W.triageSetPosProb_eq_sum]
  rw [sum_fin_telescoping f W.triagePosProb, ← TriageWorkflow.allPosProb_def]

/-- Combined AI-positive arrival rate $\lambda_+ = (\sum_{i=1}^N p_i^+) \lambda$. -/
noncomputable def TriageWorkflow.allPosArrRate (W : TriageWorkflow G N) (lam : ℝ) : ℝ :=
  W.allPosProb * lam

theorem TriageWorkflow.allPosArrRate_def (W : TriageWorkflow G N) (lam : ℝ) :
    W.allPosArrRate lam = W.allPosProb * lam := by rfl

/-- AI-negative arrival rate $\lambda_- = p^- \lambda$. -/
noncomputable def TriageWorkflow.classNegArrRate (W : TriageWorkflow G N) (lam : ℝ) : ℝ :=
  W.triageNegProb * lam

theorem TriageWorkflow.classNegArrRate_def (W : TriageWorkflow G N) (lam : ℝ) :
    W.classNegArrRate lam = W.triageNegProb * lam := by rfl

/-- AI-negative arrival rate identity $\lambda_- = (1 - \sum_{k=1}^N p_k^+) \lambda$. -/
theorem TriageWorkflow.classNegArrRate_eq_one_sub_sum (W : TriageWorkflow G N) (lam : ℝ) :
    W.classNegArrRate lam = (1 - ∑ k : Fin N, W.triagePosProb k) * lam := by
  rw [TriageWorkflow.classNegArrRate_def, W.triageNegProb_eq_one_sub_sum]

/-- Priority-class arrival rates partition the total Poisson arrival rate $\lambda$. -/
theorem TriageWorkflow.sum_classPosArrRate_add_classNegArrRate (W : TriageWorkflow G N)
    (lam : ℝ) :
    (∑ i : Fin N, W.classPosArrRate lam i) + W.classNegArrRate lam = lam := by
  simp_rw [TriageWorkflow.classPosArrRate_def]
  rw [← Finset.sum_mul, W.classNegArrRate_eq_one_sub_sum]
  ring

/-- Overall workflow traffic intensity $\rho = \lambda S_{\mathrm{eff}} =
\lambda / \mu_{\mathrm{eff}}$. -/
noncomputable def TriageWorkflow.trafficIntensity (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) : ℝ :=
  lam * W.overallMeanRead readDis readNonDis

theorem TriageWorkflow.trafficIntensity_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) :
    W.trafficIntensity readDis readNonDis lam =
      lam * W.overallMeanRead readDis readNonDis := by rfl

/-- Traffic intensity $\rho_i = \lambda_i S_i$ of priority class $a_i^+$. -/
noncomputable def TriageWorkflow.classPosTraffic (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (i : Fin N) : ℝ :=
  W.classPosArrRate lam i * W.classPosMeanRead readDis readNonDis i

theorem TriageWorkflow.classPosTraffic_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (i : Fin N) :
    W.classPosTraffic readDis readNonDis lam i =
      W.classPosArrRate lam i * W.classPosMeanRead readDis readNonDis i := by rfl

/-- Cumulative higher-priority traffic intensity $\sum_{j < k} \lambda_j S_j$. -/
noncomputable def TriageWorkflow.cumTrafficLt (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (k : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· < k), W.classPosTraffic readDis readNonDis lam j

theorem TriageWorkflow.cumTrafficLt_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (k : Fin N) :
    W.cumTrafficLt readDis readNonDis lam k =
      ∑ j ∈ Finset.univ.filter (· < k), W.classPosTraffic readDis readNonDis lam j := by rfl

/-- Cumulative traffic intensity $\sum_{j \le k} \lambda_j S_j$ through priority class $k$. -/
noncomputable def TriageWorkflow.cumTrafficLe (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (k : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· ≤ k), W.classPosTraffic readDis readNonDis lam j

theorem TriageWorkflow.cumTrafficLe_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (k : Fin N) :
    W.cumTrafficLe readDis readNonDis lam k =
      ∑ j ∈ Finset.univ.filter (· ≤ k), W.classPosTraffic readDis readNonDis lam j := by rfl

/-- Combined AI-positive traffic intensity $\rho_+ = \sum_{j=1}^N \lambda_j S_j$. -/
noncomputable def TriageWorkflow.allPosTraffic (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) : ℝ :=
  ∑ j : Fin N, W.classPosTraffic readDis readNonDis lam j

theorem TriageWorkflow.allPosTraffic_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) :
    W.allPosTraffic readDis readNonDis lam =
      ∑ j : Fin N, W.classPosTraffic readDis readNonDis lam j := by rfl

/-- AI-negative traffic intensity $\rho_- = \lambda_- S_-$. -/
noncomputable def TriageWorkflow.classNegTraffic (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) : ℝ :=
  W.classNegArrRate lam * W.classNegMeanRead readDis readNonDis

theorem TriageWorkflow.classNegTraffic_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) :
    W.classNegTraffic readDis readNonDis lam =
      W.classNegArrRate lam * W.classNegMeanRead readDis readNonDis := by rfl

/-- Total traffic intensity decomposes as $\rho_+ + \rho_- = \rho$. -/
theorem TriageWorkflow.allPosTraffic_add_classNegTraffic (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g) (lam : ℝ) :
    W.allPosTraffic readDis readNonDis lam + W.classNegTraffic readDis readNonDis lam =
      W.trafficIntensity readDis readNonDis lam := by
  rw [TriageWorkflow.allPosTraffic_def, TriageWorkflow.classNegTraffic_def,
    TriageWorkflow.trafficIntensity_def,
    ← W.sum_triagePosProb_mul_classPosMeanRead_add hDis hNonDis]
  simp_rw [TriageWorkflow.classPosTraffic_def, TriageWorkflow.classPosArrRate_def,
    TriageWorkflow.classNegArrRate_def]
  rw [mul_add, Finset.mul_sum]
  ring_nf
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma classPosTraffic_nonneg (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g)
    {lam : ℝ} (hlam : 0 ≤ lam) (i : Fin N) :
    0 ≤ W.classPosTraffic readDis readNonDis lam i := by
  rw [TriageWorkflow.classPosTraffic_def, TriageWorkflow.classPosArrRate_def,
    W.classPosMeanRead_eq hDis hNonDis i]
  refine mul_nonneg (mul_nonneg (W.triagePosProb_nonneg i) hlam) (add_nonneg ?_ ?_)
  · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg measureReal_nonneg (hDis j).le
  · exact mul_nonneg measureReal_nonneg (hNonDis _).le

private lemma classNegTraffic_nonneg (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ W.classNegTraffic readDis readNonDis lam := by
  rw [TriageWorkflow.classNegTraffic_def, TriageWorkflow.classNegArrRate_def,
    W.classNegMeanRead_eq hDis hNonDis]
  refine mul_nonneg (mul_nonneg W.triageNegProb_nonneg hlam) (Finset.sum_nonneg fun g _ ↦ ?_)
  refine add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg measureReal_nonneg (hDis j).le) ?_
  exact mul_nonneg measureReal_nonneg (hNonDis g).le

/-- Without-AI FIFO control-arm mean wait-time
$W_{\mathrm{FIFO}} = \frac{\lambda V_{\mathrm{eff}}}{2(1 - \rho)}$. -/
noncomputable def TriageWorkflow.fifoMeanWait (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) : ℝ :=
  lam * W.overallSecondMoment readDis readNonDis /
    (2 * (1 - W.trafficIntensity readDis readNonDis lam))

theorem TriageWorkflow.fifoMeanWait_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) :
    W.fifoMeanWait readDis readNonDis lam =
      lam * W.overallSecondMoment readDis readNonDis /
        (2 * (1 - W.trafficIntensity readDis readNonDis lam)) := by rfl

/-- Under uniform reading time $S > 0$,
$W_{\mathrm{FIFO}} = S \cdot \frac{\lambda S}{1 - \lambda S}$ and $\rho = \lambda S$. -/
theorem TriageWorkflow.fifoMeanWait_const (W : TriageWorkflow G N) {S : ℝ} (hS : 0 < S)
    (lam : ℝ) :
    W.trafficIntensity (fun _ ↦ S) (fun _ ↦ S) lam = lam * S ∧
      W.fifoMeanWait (fun _ ↦ S) (fun _ ↦ S) lam = S * (lam * S) / (1 - lam * S) := by
  obtain ⟨hm1, hm2⟩ := W.overallMoments_const hS
  refine ⟨by rw [TriageWorkflow.trafficIntensity_def, hm1], ?_⟩
  rw [TriageWorkflow.fifoMeanWait_def, TriageWorkflow.trafficIntensity_def, hm1, hm2]
  by_cases h1 : 1 - lam * S = 0
  · simp [h1]
  · field_simp [h1]

/-- Control-arm FIFO mean wait-time depends only on `(groupOf, groupProb, prevalence)` and reading
times, remaining invariant under any AI `sens`/`spec` assignment. -/
theorem TriageWorkflow.fifoMeanWait_congr (W₁ W₂ : TriageWorkflow G N)
    (hgrp : W₁.groupOf = W₂.groupOf) (hg : W₁.groupProb = W₂.groupProb)
    (hπ : W₁.prevalence = W₂.prevalence)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g) (lam : ℝ) :
    W₁.fifoMeanWait readDis readNonDis lam = W₂.fifoMeanWait readDis readNonDis lam := by
  have hgd : ∀ g, W₁.groupDiseases g = W₂.groupDiseases g := fun g ↦ by
    ext j; simp [hgrp]
  have hnd : ∀ g, W₁.nonDiseasedGroupFrac g = W₂.nonDiseasedGroupFrac g := fun g ↦ by
    simp [TriageWorkflow.nonDiseasedGroupFrac_def, hgd g, hπ]
  have hm1 : W₁.overallMeanRead readDis readNonDis = W₂.overallMeanRead readDis readNonDis := by
    simp [W₁.overallMeanRead_eq hDis hNonDis, W₂.overallMeanRead_eq hDis hNonDis,
      hgrp, hg, hπ, hnd]
  have hm2 : W₁.overallSecondMoment readDis readNonDis =
      W₂.overallSecondMoment readDis readNonDis := by
    simp [W₁.overallSecondMoment_eq hDis hNonDis, W₂.overallSecondMoment_eq hDis hNonDis,
      hgrp, hg, hπ, hnd]
  simp [TriageWorkflow.fifoMeanWait_def, TriageWorkflow.trafficIntensity_def, hm1, hm2]

/-! ### 2. Non-preemptive hierarchical and priority workflows (§3.1.3–3.1.4) -/

/-- Pollaczek–Khinchine numerator $\sum_{i=1}^N \lambda_i V_i + \lambda_- V_-$ of Eq. (4)–(5). -/
noncomputable def TriageWorkflow.pkSecondMomentNum (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) : ℝ :=
  (∑ i : Fin N, W.classPosArrRate lam i * W.classPosSecondMoment readDis readNonDis i) +
    W.classNegArrRate lam * W.classNegSecondMoment readDis readNonDis

theorem TriageWorkflow.pkSecondMomentNum_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) :
    W.pkSecondMomentNum readDis readNonDis lam =
      (∑ i : Fin N, W.classPosArrRate lam i * W.classPosSecondMoment readDis readNonDis i) +
        W.classNegArrRate lam * W.classNegSecondMoment readDis readNonDis := by rfl

/-- The Pollaczek–Khinchine numerator equals $\lambda V_{\mathrm{eff}}$ regardless of AI triage. -/
theorem TriageWorkflow.pkSecondMomentNum_eq_overall (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g) (lam : ℝ) :
    W.pkSecondMomentNum readDis readNonDis lam =
      lam * W.overallSecondMoment readDis readNonDis := by
  rw [TriageWorkflow.pkSecondMomentNum_def,
    ← W.sum_triagePosProb_mul_classPosSecondMoment_add hDis hNonDis]
  simp_rw [TriageWorkflow.classPosArrRate_def, TriageWorkflow.classNegArrRate_def]
  rw [mul_add, Finset.mul_sum]
  ring_nf
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Non-preemptive hierarchical mean wait-time $\overline{W_k^+}$ of priority class $a_k^+$
(Eq. 4). -/
noncomputable def TriageWorkflow.nonPreempHierPosWait (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (k : Fin N) : ℝ :=
  W.pkSecondMomentNum readDis readNonDis lam /
    (2 * (1 - W.cumTrafficLt readDis readNonDis lam k) *
      (1 - W.cumTrafficLe readDis readNonDis lam k))

theorem TriageWorkflow.nonPreempHierPosWait_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (k : Fin N) :
    W.nonPreempHierPosWait readDis readNonDis lam k =
      W.pkSecondMomentNum readDis readNonDis lam /
        (2 * (1 - W.cumTrafficLt readDis readNonDis lam k) *
          (1 - W.cumTrafficLe readDis readNonDis lam k)) := by rfl

/-- Non-preemptive hierarchical mean wait-time $\overline{W^-}$ of the AI-negative class $a^-$
(Eq. 5). -/
noncomputable def TriageWorkflow.nonPreempHierNegWait (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) : ℝ :=
  W.pkSecondMomentNum readDis readNonDis lam /
    (2 * (1 - W.allPosTraffic readDis readNonDis lam) *
      (1 - W.allPosTraffic readDis readNonDis lam - W.classNegTraffic readDis readNonDis lam))

theorem TriageWorkflow.nonPreempHierNegWait_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) :
    W.nonPreempHierNegWait readDis readNonDis lam =
      W.pkSecondMomentNum readDis readNonDis lam /
        (2 * (1 - W.allPosTraffic readDis readNonDis lam) *
          (1 - W.allPosTraffic readDis readNonDis lam -
            W.classNegTraffic readDis readNonDis lam)) := by rfl

/-- Disease-subgroup mean wait-time under the non-preemptive hierarchical workflow. -/
noncomputable def TriageWorkflow.nonPreempHierDiseasedWait (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (j : Fin N) : ℝ :=
  W.diseasedMeanWait (W.nonPreempHierPosWait readDis readNonDis lam)
    (W.nonPreempHierNegWait readDis readNonDis lam) j

theorem TriageWorkflow.nonPreempHierDiseasedWait_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (j : Fin N) :
    W.nonPreempHierDiseasedWait readDis readNonDis lam j =
      W.diseasedMeanWait (W.nonPreempHierPosWait readDis readNonDis lam)
        (W.nonPreempHierNegWait readDis readNonDis lam) j := by rfl

/-- Disease-subgroup wait-time difference $\Delta W_j^{\mathrm{NP,H}} =
\overline{W_j} - W_{\mathrm{FIFO}}$ under the non-preemptive hierarchical workflow. -/
noncomputable def TriageWorkflow.nonPreempHierWaitDiff (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (j : Fin N) : ℝ :=
  W.nonPreempHierDiseasedWait readDis readNonDis lam j - W.fifoMeanWait readDis readNonDis lam

theorem TriageWorkflow.nonPreempHierWaitDiff_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (j : Fin N) :
    W.nonPreempHierWaitDiff readDis readNonDis lam j =
      W.nonPreempHierDiseasedWait readDis readNonDis lam j -
        W.fifoMeanWait readDis readNonDis lam := by rfl

/-- Kleinrock's work-conservation law for the non-preemptive hierarchical workflow:
traffic-weighted priority-class wait-times sum to $\rho \cdot W_{\mathrm{FIFO}}$. -/
theorem TriageWorkflow.sum_traffic_mul_nonPreempHierWait (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hDis : ∀ j, 0 < readDis j) (hNonDis : ∀ g, 0 < readNonDis g)
    {lam : ℝ} (hlam : 0 ≤ lam) (hρ : W.trafficIntensity readDis readNonDis lam < 1) :
    (∑ k : Fin N, W.classPosTraffic readDis readNonDis lam k *
        W.nonPreempHierPosWait readDis readNonDis lam k) +
      W.classNegTraffic readDis readNonDis lam *
        W.nonPreempHierNegWait readDis readNonDis lam =
      W.trafficIntensity readDis readNonDis lam * W.fifoMeanWait readDis readNonDis lam := by
  have hadd := W.allPosTraffic_add_classNegTraffic hDis hNonDis lam
  have hpos_le_ρ : W.allPosTraffic readDis readNonDis lam ≤
      W.trafficIntensity readDis readNonDis lam := by
    linarith [classNegTraffic_nonneg W hDis hNonDis hlam]
  have h1ρ : 1 - W.trafficIntensity readDis readNonDis lam ≠ 0 := by linarith
  have h1pos : 1 - W.allPosTraffic readDis readNonDis lam ≠ 0 := by linarith
  let num := lam * W.overallSecondMoment readDis readNonDis
  have hnum : W.pkSecondMomentNum readDis readNonDis lam = num :=
    W.pkSecondMomentNum_eq_overall hDis hNonDis lam
  have hterm : ∀ k : Fin N,
      W.classPosTraffic readDis readNonDis lam k *
        W.nonPreempHierPosWait readDis readNonDis lam k =
      (num / 2) * (1 / (1 - W.cumTrafficLe readDis readNonDis lam k) -
        1 / (1 - W.cumTrafficLt readDis readNonDis lam k)) := by
    intro k
    have hlt_le : W.cumTrafficLt readDis readNonDis lam k +
        W.classPosTraffic readDis readNonDis lam k =
        W.cumTrafficLe readDis readNonDis lam k := by
      rw [TriageWorkflow.cumTrafficLt_def, TriageWorkflow.cumTrafficLe_def]
      have hins : Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) := by
        ext j; simp [le_iff_eq_or_lt]
      rw [hins, Finset.sum_insert (by simp)]
      ring
    have hle_all : W.cumTrafficLe readDis readNonDis lam k ≤
        W.allPosTraffic readDis readNonDis lam := by
      rw [TriageWorkflow.cumTrafficLe_def, TriageWorkflow.allPosTraffic_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ ↦ classPosTraffic_nonneg W hDis hNonDis hlam j
    have hlt_all : W.cumTrafficLt readDis readNonDis lam k ≤
        W.cumTrafficLe readDis readNonDis lam k := by
      linarith [classPosTraffic_nonneg W hDis hNonDis hlam k]
    have h1lt : 1 - W.cumTrafficLt readDis readNonDis lam k ≠ 0 := by linarith
    have h1le : 1 - W.cumTrafficLe readDis readNonDis lam k ≠ 0 := by linarith
    rw [TriageWorkflow.nonPreempHierPosWait_def, hnum]
    field_simp [h1lt, h1le]
    rw [← hlt_le]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have htele := sum_fin_telescoping (fun x ↦ 1 / (1 - x))
    (W.classPosTraffic readDis readNonDis lam)
  simp only [← TriageWorkflow.cumTrafficLe_def, ← TriageWorkflow.cumTrafficLt_def,
    ← TriageWorkflow.allPosTraffic_def, sub_zero, div_one] at htele
  have hsub : 1 - W.allPosTraffic readDis readNonDis lam -
      W.classNegTraffic readDis readNonDis lam =
      1 - W.trafficIntensity readDis readNonDis lam := by linarith
  rw [htele, TriageWorkflow.nonPreempHierNegWait_def, hnum, hsub, TriageWorkflow.fifoMeanWait_def]
  change num / 2 * (1 / (1 - W.allPosTraffic readDis readNonDis lam) - 1) +
    W.classNegTraffic readDis readNonDis lam *
      (num / (2 * (1 - W.allPosTraffic readDis readNonDis lam) *
        (1 - W.trafficIntensity readDis readNonDis lam))) =
    W.trafficIntensity readDis readNonDis lam *
      (num / (2 * (1 - W.trafficIntensity readDis readNonDis lam)))
  field_simp [h1pos, h1ρ]
  rw [← hadd]
  ring

/-- Combined 2-class non-preemptive priority mean wait-time $\overline{W^+}$ of the pooled
AI-positive class. -/
noncomputable def TriageWorkflow.nonPreempPrioPosWait (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) : ℝ :=
  W.pkSecondMomentNum readDis readNonDis lam /
    (2 * (1 - W.allPosTraffic readDis readNonDis lam))

theorem TriageWorkflow.nonPreempPrioPosWait_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) :
    W.nonPreempPrioPosWait readDis readNonDis lam =
      W.pkSecondMomentNum readDis readNonDis lam /
        (2 * (1 - W.allPosTraffic readDis readNonDis lam)) := by rfl

/-- Combined 2-class non-preemptive priority mean wait-time $\overline{W^-}$ of the AI-negative
class (identical to `nonPreempHierNegWait`). -/
noncomputable def TriageWorkflow.nonPreempPrioNegWait (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) : ℝ :=
  W.nonPreempHierNegWait readDis readNonDis lam

theorem TriageWorkflow.nonPreempPrioNegWait_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) :
    W.nonPreempPrioNegWait readDis readNonDis lam =
      W.nonPreempHierNegWait readDis readNonDis lam := by rfl

/-- Disease-subgroup mean wait-time under the non-preemptive priority workflow. -/
noncomputable def TriageWorkflow.nonPreempPrioDiseasedWait (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (j : Fin N) : ℝ :=
  W.diseasedMeanWait (fun _ ↦ W.nonPreempPrioPosWait readDis readNonDis lam)
    (W.nonPreempPrioNegWait readDis readNonDis lam) j

theorem TriageWorkflow.nonPreempPrioDiseasedWait_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (j : Fin N) :
    W.nonPreempPrioDiseasedWait readDis readNonDis lam j =
      W.diseasedMeanWait (fun _ ↦ W.nonPreempPrioPosWait readDis readNonDis lam)
        (W.nonPreempPrioNegWait readDis readNonDis lam) j := by rfl

/-- Disease-subgroup wait-time difference $\Delta W_j^{\mathrm{NP,P}} =
\overline{W_j} - W_{\mathrm{FIFO}}$ under the non-preemptive priority workflow. -/
noncomputable def TriageWorkflow.nonPreempPrioWaitDiff (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (j : Fin N) : ℝ :=
  W.nonPreempPrioDiseasedWait readDis readNonDis lam j - W.fifoMeanWait readDis readNonDis lam

theorem TriageWorkflow.nonPreempPrioWaitDiff_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (j : Fin N) :
    W.nonPreempPrioWaitDiff readDis readNonDis lam j =
      W.nonPreempPrioDiseasedWait readDis readNonDis lam j -
        W.fifoMeanWait readDis readNonDis lam := by rfl

/-- Single-active-AI protocol equivalence (non-preemptive): when at most one AI device `i₀` is
active, hierarchical and priority protocols yield identical wait-times for every disease $b_j$. -/
theorem TriageWorkflow.nonPreempHier_eq_nonPreempPrio_of_single_active (W : TriageWorkflow G N)
    {i₀ : Fin N} (hact : ∀ k : Fin N, k ≠ i₀ → W.IsInactiveAI k)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (j : Fin N) :
    W.nonPreempHierDiseasedWait readDis readNonDis lam j =
      W.nonPreempPrioDiseasedWait readDis readNonDis lam j := by
  have htr0 : ∀ k : Fin N, k ≠ i₀ → W.classPosTraffic readDis readNonDis lam k = 0 :=
    fun k hk ↦ by
      rw [TriageWorkflow.classPosTraffic_def, TriageWorkflow.classPosArrRate_def,
        W.triagePosProb_eq_zero_of_isInactiveAI (hact k hk), zero_mul, zero_mul]
  have hlt0 : W.cumTrafficLt readDis readNonDis lam i₀ = 0 :=
    Finset.sum_eq_zero fun k hk ↦ htr0 k (Finset.mem_filter.mp hk).2.ne
  have hle_eq : W.cumTrafficLe readDis readNonDis lam i₀ =
      W.allPosTraffic readDis readNonDis lam := by
    rw [TriageWorkflow.cumTrafficLe_def, TriageWorkflow.allPosTraffic_def]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ htr0 k fun heq ↦ hk ?_
    simp [heq]
  have hi₀ : W.nonPreempHierPosWait readDis readNonDis lam i₀ =
      W.nonPreempPrioPosWait readDis readNonDis lam := by
    rw [TriageWorkflow.nonPreempHierPosWait_def, TriageWorkflow.nonPreempPrioPosWait_def, hlt0,
      hle_eq, sub_zero, mul_one]
  simp only [TriageWorkflow.nonPreempHierDiseasedWait, TriageWorkflow.nonPreempPrioDiseasedWait,
    W.diseasedMeanWait_eq, TriageWorkflow.nonPreempPrioNegWait_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = i₀
  · rw [hk, hi₀]
  · have hp0 := W.triagePosProb_eq_zero_of_isInactiveAI (hact k hk)
    rw [W.cond_triagePos_eq_zero_of_triagePosProb_eq_zero hp0, mul_zero, mul_zero]

end NonPreemptiveQueue

end Papers.arxiv_2510_27104
