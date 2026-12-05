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

public import Papers.arxiv_2510_27104.NonPreemptiveQueue

/-!
# Preemptive Priority & Hierarchical Queueing Theory and Universal Discipline Scaling (§3.1, §5.1)

Formalization under standard Lean axioms of the 2-class preemptive priority workflow (§3.1.1),
the iterative prevalence-weighted preemptive hierarchical workflow (§3.1.2 line 148), arrival
probability conservation, single-active-AI equivalence (§5.1 line 323), the universal
preemptive-to-non-preemptive scaling law
$\Delta W_j^{\mathrm{NP}} = \rho \cdot \Delta W_j^{\mathrm{P}}$ and $1 / \rho$ ratio (§5.1 line
336), and verbatim compiled-source expressions for Eq. (1), line 145, and Eq. (2)–(3) of Michelle
Mastrianni, Rucha Deshpande, Frank W. Samuelson, and Yee Lam Elim Thompson, *A Quantitative
Framework to Predict Wait-Time Impacts Due to AI-Triage Devices in a Multi-AI, Multi-Disease
Workflow* (`arXiv:2510.27104v1`).

## Main declarations

- `TriageWorkflow.preempPrioPosWait`, `TriageWorkflow.preempPrioNegWait`,
  `TriageWorkflow.preempHierPosWait`, `TriageWorkflow.preempHierNegWait`: preemptive priority
  (§3.1.1) and preemptive hierarchical (§3.1.2 line 148) class mean wait-times.
- `TriageWorkflow.preempHierPosWait_eq_closed`, `TriageWorkflow.overallMeanWait_preempHier_const`,
  `TriageWorkflow.preempHier_eq_preempPrio_of_single_active`: closed-form product identity,
  arrival-weighted wait-time conservation, and single-active-AI protocol equivalence.
- `TriageWorkflow.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff`,
  `TriageWorkflow.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff`,
  `TriageWorkflow.preempHierWaitDiff_div_nonPreempHierWaitDiff`,
  `TriageWorkflow.preempPrioWaitDiff_div_nonPreempPrioWaitDiff`,
  `TriageWorkflow.abs_nonPreempHierWaitDiff_lt_abs_preempHierWaitDiff`,
  `TriageWorkflow.abs_nonPreempPrioWaitDiff_lt_abs_preempPrioWaitDiff`,
  `TriageWorkflow.tendsto_preempHierWaitDiff_div_nonPreempHierWaitDiff_nhdsLT_one`,
  `TriageWorkflow.tendsto_preempPrioWaitDiff_div_nonPreempPrioWaitDiff_nhdsLT_one`: universal
  discipline scaling, magnitude dominance, $1 / \rho$ ratio laws, and high-traffic $\rho \to 1^-$
  workflow ratio limits (§5.1 line 336).
- `TriageWorkflow.printedEq1InvPosRate`, `TriageWorkflow.printedLine145PosWait`,
  `TriageWorkflow.printedEq2PosWait`, `TriageWorkflow.printedEq3NegWait`,
  `TriageWorkflow.printedEq2PosWait_eq_preempPrioPosWait`,
  `TriageWorkflow.printedEq3NegWait_eq_preempPrioNegWait`: verbatim compiled-source expressions and
  preemptive-resume identities for formal comparison in `README.md#formalization-notes`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2510.27104v1`):
- §3.1.1 (`\label{subsec:Ppriority}`, lines 130–139): 2-class preemptive priority workflow and
  Eq. (1).
- §3.1.2 (`\label{subsec:Phierarchical}`, lines 140–153): equal-reading-rate preemptive
  hierarchical iterative formula
  $(\overline{W_L^+} \pi_L^+ - \overline{W_H^+} \pi_H^+) / \pi_{a_i}^+$ (line 148).
- §3.1.3 (`\label{subsec:NPpriority}`, lines 160–166): printed Eq. (2)–(3).
- §5.1 (`\label{sec:results}`, lines 323, 336): 1-AI protocol equivalence and $1 / \rho$ (`1.25`
  at $\rho = 0.8$, $\to 1$ as $\rho \to 1^-$) preemptive-to-non-preemptive ratio.

## Formalization Notes

Documents and exposes verbatim compiled-source expressions for §3.1.1 Eq. (1), §3.1.2 line 145 vs
line 148, and §3.1.3 Eq. (2)–(3) alongside the consistent queueing formulas; concrete disproofs
on the experimental workflows appear in `Exp4AndErrata.lean` and `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2510_27104

universe u

section PreemptiveQueue

variable {G : Type u} [Fintype G] {N : ℕ}

/-! ### 1. Preemptive priority and preemptive hierarchical workflows (§3.1.1–3.1.2) -/

/-- Effective mean reading time $S_+ = (\sum_i p_i^+ S_i) / p^+$ of the pooled AI-positive class. -/
noncomputable def TriageWorkflow.allPosMeanRead (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) : ℝ :=
  (∑ i : Fin N, W.triagePosProb i * W.classPosMeanRead readDis readNonDis i) / W.allPosProb

theorem TriageWorkflow.allPosMeanRead_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) :
    W.allPosMeanRead readDis readNonDis =
      (∑ i : Fin N, W.triagePosProb i * W.classPosMeanRead readDis readNonDis i) /
        W.allPosProb := by rfl

/-- Preemptive priority mean wait-time $\overline{W^+}$ of the pooled AI-positive class
(2-class preemptive-resume M/M/1, §3.1.1). -/
noncomputable def TriageWorkflow.preempPrioPosWait (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) : ℝ :=
  W.allPosMeanRead readDis readNonDis *
    (W.allPosTraffic readDis readNonDis lam / (1 - W.allPosTraffic readDis readNonDis lam))

theorem TriageWorkflow.preempPrioPosWait_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) :
    W.preempPrioPosWait readDis readNonDis lam =
      W.allPosMeanRead readDis readNonDis *
        (W.allPosTraffic readDis readNonDis lam /
          (1 - W.allPosTraffic readDis readNonDis lam)) := by rfl

/-- Preemptive priority mean wait-time $\overline{W^-}$ of the AI-negative class
(2-class preemptive-resume M/M/1 total waiting delay, §3.1.1). -/
noncomputable def TriageWorkflow.preempPrioNegWait (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) : ℝ :=
  let ρ := W.allPosTraffic readDis readNonDis lam + W.classNegTraffic readDis readNonDis lam
  (W.preempPrioPosWait readDis readNonDis lam +
    W.classNegMeanRead readDis readNonDis * ρ) / (1 - ρ)

theorem TriageWorkflow.preempPrioNegWait_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) :
    W.preempPrioNegWait readDis readNonDis lam =
      (W.preempPrioPosWait readDis readNonDis lam +
        W.classNegMeanRead readDis readNonDis *
          (W.allPosTraffic readDis readNonDis lam + W.classNegTraffic readDis readNonDis lam)) /
        (1 - (W.allPosTraffic readDis readNonDis lam +
          W.classNegTraffic readDis readNonDis lam)) := by rfl

/-- Disease-subgroup mean wait-time under the preemptive priority workflow. -/
noncomputable def TriageWorkflow.preempPrioDiseasedWait (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (j : Fin N) : ℝ :=
  W.diseasedMeanWait (fun _ ↦ W.preempPrioPosWait readDis readNonDis lam)
    (W.preempPrioNegWait readDis readNonDis lam) j

theorem TriageWorkflow.preempPrioDiseasedWait_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (j : Fin N) :
    W.preempPrioDiseasedWait readDis readNonDis lam j =
      W.diseasedMeanWait (fun _ ↦ W.preempPrioPosWait readDis readNonDis lam)
        (W.preempPrioNegWait readDis readNonDis lam) j := by rfl

/-- Disease-subgroup wait-time difference $\Delta W_j^{\mathrm{P,P}} =
\overline{W_j} - W_{\mathrm{FIFO}}$ under the preemptive priority workflow. -/
noncomputable def TriageWorkflow.preempPrioWaitDiff (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (j : Fin N) : ℝ :=
  W.preempPrioDiseasedWait readDis readNonDis lam j - W.fifoMeanWait readDis readNonDis lam

theorem TriageWorkflow.preempPrioWaitDiff_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) (j : Fin N) :
    W.preempPrioWaitDiff readDis readNonDis lam j =
      W.preempPrioDiseasedWait readDis readNonDis lam j -
        W.fifoMeanWait readDis readNonDis lam := by rfl

/-- Equal-reading-rate cumulative high-priority M/M/1 mean wait-time
$\overline{W_{\mathrm{set}}^+} = S \cdot (\pi_{\mathrm{set}}^+ \lambda S) /
(1 - \pi_{\mathrm{set}}^+ \lambda S)$ used in §3.1.2. -/
noncomputable def preempModel1PosWait (S lam πSet : ℝ) : ℝ :=
  S * (πSet * (lam * S)) / (1 - πSet * (lam * S))

theorem preempModel1PosWait_def (S lam πSet : ℝ) :
    preempModel1PosWait S lam πSet = S * (πSet * (lam * S)) / (1 - πSet * (lam * S)) := by rfl

/-- Preemptive hierarchical mean wait-time $\overline{W_{a_i}^+}$ under uniform reading time $S$,
defined by the prevalence-weighted iterative formula
$(\overline{W_L^+} \pi_L^+ - \overline{W_H^+} \pi_H^+) / \pi_{a_i}^+$ (§3.1.2 line 148). -/
noncomputable def TriageWorkflow.preempHierPosWait (W : TriageWorkflow G N)
    (S lam : ℝ) (i : Fin N) : ℝ :=
  let πL := W.triageSetPosProb (Finset.univ.filter (· ≤ i))
  let πH := W.triageSetPosProb (Finset.univ.filter (· < i))
  (preempModel1PosWait S lam πL * πL - preempModel1PosWait S lam πH * πH) / W.triagePosProb i

theorem TriageWorkflow.preempHierPosWait_def (W : TriageWorkflow G N)
    (S lam : ℝ) (i : Fin N) :
    W.preempHierPosWait S lam i =
      (preempModel1PosWait S lam (W.triageSetPosProb (Finset.univ.filter (· ≤ i))) *
          W.triageSetPosProb (Finset.univ.filter (· ≤ i)) -
        preempModel1PosWait S lam (W.triageSetPosProb (Finset.univ.filter (· < i))) *
          W.triageSetPosProb (Finset.univ.filter (· < i))) / W.triagePosProb i := by rfl

/-- Preemptive hierarchical mean wait-time $\overline{W^-}$ of the AI-negative class under uniform
reading time $S$ (§3.1.2 line 150). -/
noncomputable def TriageWorkflow.preempHierNegWait (W : TriageWorkflow G N)
    (S lam : ℝ) : ℝ :=
  (preempModel1PosWait S lam W.allPosProb + S * (lam * S)) / (1 - lam * S)

theorem TriageWorkflow.preempHierNegWait_def (W : TriageWorkflow G N) (S lam : ℝ) :
    W.preempHierNegWait S lam =
      (preempModel1PosWait S lam W.allPosProb + S * (lam * S)) / (1 - lam * S) := by rfl

/-- Disease-subgroup mean wait-time under the preemptive hierarchical workflow with uniform reading
time $S$. -/
noncomputable def TriageWorkflow.preempHierDiseasedWait (W : TriageWorkflow G N)
    (S lam : ℝ) (j : Fin N) : ℝ :=
  W.diseasedMeanWait (W.preempHierPosWait S lam) (W.preempHierNegWait S lam) j

theorem TriageWorkflow.preempHierDiseasedWait_def (W : TriageWorkflow G N)
    (S lam : ℝ) (j : Fin N) :
    W.preempHierDiseasedWait S lam j =
      W.diseasedMeanWait (W.preempHierPosWait S lam) (W.preempHierNegWait S lam) j := by rfl

/-- Disease-subgroup wait-time difference $\Delta W_j^{\mathrm{P,H}} =
\overline{W_j} - W_{\mathrm{FIFO}}$ under the preemptive hierarchical workflow with uniform reading
time $S$. -/
noncomputable def TriageWorkflow.preempHierWaitDiff (W : TriageWorkflow G N)
    (S lam : ℝ) (j : Fin N) : ℝ :=
  W.preempHierDiseasedWait S lam j - W.fifoMeanWait (fun _ ↦ S) (fun _ ↦ S) lam

theorem TriageWorkflow.preempHierWaitDiff_def (W : TriageWorkflow G N)
    (S lam : ℝ) (j : Fin N) :
    W.preempHierWaitDiff S lam j =
      W.preempHierDiseasedWait S lam j - W.fifoMeanWait (fun _ ↦ S) (fun _ ↦ S) lam := by rfl

/-- Closed-form product formula for `preempHierPosWait` when $p_i^+ > 0$ and
$\rho = \lambda S \in (0, 1)$:
$\overline{W_{a_i}^+} = S \left(\frac{1}{(1 - \pi_H^+ \rho)(1 - \pi_L^+ \rho)} - 1\right)$. -/
theorem TriageWorkflow.preempHierPosWait_eq_closed (W : TriageWorkflow G N)
    {S lam : ℝ} (hS : 0 < S) (hlam : 0 < lam) (hρ : lam * S < 1)
    {i : Fin N} (hi : 0 < W.triagePosProb i) :
    let πL := W.triageSetPosProb (Finset.univ.filter (· ≤ i))
    let πH := W.triageSetPosProb (Finset.univ.filter (· < i))
    W.preempHierPosWait S lam i =
      S * (1 / ((1 - πH * (lam * S)) * (1 - πL * (lam * S))) - 1) := by
  dsimp only
  rw [TriageWorkflow.preempHierPosWait_def, preempModel1PosWait_def, preempModel1PosWait_def]
  set πL := W.triageSetPosProb (Finset.univ.filter (· ≤ i))
  set πH := W.triageSetPosProb (Finset.univ.filter (· < i))
  set ρ := lam * S
  have hdiff : πL = πH + W.triagePosProb i := by
    simp only [πL, πH, W.triageSetPosProb_eq_sum]
    have hins : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
      ext j; simp [le_iff_eq_or_lt]
    rw [hins, Finset.sum_insert (by simp)]
    ring
  have hρpos : 0 < ρ := mul_pos hlam hS
  have hπL_le : πL ≤ 1 := W.triageSetPosProb_le_one _
  have hπH_le : πH ≤ 1 := W.triageSetPosProb_le_one _
  have h1H : 1 - πH * ρ ≠ 0 := by nlinarith
  have h1L' : 1 - (πH + W.triagePosProb i) * ρ ≠ 0 := by
    have : 1 - πL * ρ ≠ 0 := by nlinarith
    rwa [hdiff] at this
  have hpi_ne : W.triagePosProb i ≠ 0 := hi.ne'
  rw [hdiff]
  field_simp [hpi_ne, h1L', h1H]
  ring

/-- Arrival-weighted wait-time conservation for the preemptive hierarchical workflow under uniform
reading time $S > 0$ and $\rho = \lambda S \in [0, 1)$. -/
theorem TriageWorkflow.overallMeanWait_preempHier_const (W : TriageWorkflow G N)
    {S lam : ℝ} (hS : 0 < S) (hlam : 0 ≤ lam) (hρ : lam * S < 1) :
    W.overallMeanWait (W.preempHierPosWait S lam) (W.preempHierNegWait S lam) =
      W.fifoMeanWait (fun _ ↦ S) (fun _ ↦ S) lam := by
  rw [W.overallMeanWait_eq, (W.fifoMeanWait_const hS lam).2]
  let g : ℝ → ℝ := fun π ↦ preempModel1PosWait S lam π * π
  have hterm : ∀ i : Fin N, W.preempHierPosWait S lam i * W.triagePosProb i =
      g (W.triageSetPosProb (Finset.univ.filter (· ≤ i))) -
        g (W.triageSetPosProb (Finset.univ.filter (· < i))) := by
    intro i
    rw [TriageWorkflow.preempHierPosWait_def]
    by_cases hp : W.triagePosProb i = 0
    · have heq : W.triageSetPosProb (Finset.univ.filter (· ≤ i)) =
          W.triageSetPosProb (Finset.univ.filter (· < i)) := by
        rw [W.triageSetPosProb_eq_sum, W.triageSetPosProb_eq_sum]
        have hins : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
          ext j; simp [le_iff_eq_or_lt]
        rw [hins, Finset.sum_insert (by simp), hp, zero_add]
      simp [g, hp, heq]
    · simp only [g]
      exact div_mul_cancel₀ _ hp
  simp_rw [hterm]
  rw [W.sum_triageSetPosProb_prefix_sub g]
  have hg0 : g 0 = 0 := by simp [g, preempModel1PosWait_def]
  have hneg_eq : W.triageNegProb = 1 - W.allPosProb := by
    rw [W.triageNegProb_eq_one_sub_sum, ← TriageWorkflow.allPosProb_def]
  rw [hg0, sub_zero, hneg_eq, TriageWorkflow.preempHierNegWait_def]
  simp only [g, preempModel1PosWait_def]
  set p := W.allPosProb
  set ρ := lam * S
  have hp_le : p ≤ 1 := W.allPosProb_le_one
  have hp_nn : 0 ≤ p := W.allPosProb_nonneg
  have hρnn : 0 ≤ ρ := mul_nonneg hlam hS.le
  have h1ρ : 1 - ρ ≠ 0 := by linarith
  have h1p : 1 - p * ρ ≠ 0 := by nlinarith
  field_simp [h1ρ, h1p]
  ring

private lemma preempPrio_const_eq (W : TriageWorkflow G N) {S lam : ℝ} (hS : 0 < S) :
    (0 < W.allPosProb → W.preempPrioPosWait (fun _ ↦ S) (fun _ ↦ S) lam =
        preempModel1PosWait S lam W.allPosProb) ∧
      (W.allPosProb < 1 → W.preempPrioNegWait (fun _ ↦ S) (fun _ ↦ S) lam =
        W.preempHierNegWait S lam) := by
  have hpos_tr : W.allPosTraffic (fun _ ↦ S) (fun _ ↦ S) lam = W.allPosProb * (lam * S) := by
    rw [TriageWorkflow.allPosTraffic_def, TriageWorkflow.allPosProb_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TriageWorkflow.classPosTraffic_def, TriageWorkflow.classPosArrRate_def]
    rcases eq_or_lt_of_le (W.triagePosProb_nonneg i) with hp0 | hpi
    · simp [← hp0]
    · rw [(W.classPosMoments_const hS hpi).1]; ring
  have hmean_num : (∑ i : Fin N, W.triagePosProb i *
      W.classPosMeanRead (fun _ ↦ S) (fun _ ↦ S) i) = W.allPosProb * S := by
    rw [TriageWorkflow.allPosProb_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_lt_of_le (W.triagePosProb_nonneg i) with hp0 | hpi
    · simp [← hp0]
    · rw [(W.classPosMoments_const hS hpi).1]
  have hpos_wait : W.preempPrioPosWait (fun _ ↦ S) (fun _ ↦ S) lam =
      (if W.allPosProb = 0 then 0 else preempModel1PosWait S lam W.allPosProb) := by
    rw [TriageWorkflow.preempPrioPosWait_def, TriageWorkflow.allPosMeanRead_def, hmean_num,
      hpos_tr, preempModel1PosWait_def]
    by_cases hp : W.allPosProb = 0
    · simp [hp]
    · rw [ite_eq_right hp, mul_div_cancel_left₀ S hp]
      ring
  constructor
  · intro hp
    rw [hpos_wait, ite_eq_right hp.ne']
  · intro hp1
    have hneg_pos : 0 < W.triageNegProb := by
      rw [W.triageNegProb_eq_one_sub_sum, ← TriageWorkflow.allPosProb_def]; linarith
    have htot := W.allPosTraffic_add_classNegTraffic (fun _ ↦ hS) (fun _ ↦ hS) lam
    rw [(W.fifoMeanWait_const hS lam).1] at htot
    rw [TriageWorkflow.preempPrioNegWait_def, htot, (W.classNegMoments_const hS hneg_pos).1,
      TriageWorkflow.preempHierNegWait_def, hpos_wait]
    by_cases hp : W.allPosProb = 0
    · simp [hp, preempModel1PosWait_def]
    · rw [ite_eq_right hp]

/-- Single-active-AI protocol equivalence (preemptive): when at most one AI device `i₀` is active
and $p^+ < 1$, preemptive hierarchical and preemptive priority protocols yield identical wait-times
for every disease $b_j$. -/
theorem TriageWorkflow.preempHier_eq_preempPrio_of_single_active (W : TriageWorkflow G N)
    {i₀ : Fin N} (hact : ∀ k : Fin N, k ≠ i₀ → W.IsInactiveAI k)
    {S lam : ℝ} (hS : 0 < S) (hneg : W.allPosProb < 1) (j : Fin N) :
    W.preempHierDiseasedWait S lam j =
      W.preempPrioDiseasedWait (fun _ ↦ S) (fun _ ↦ S) lam j := by
  obtain ⟨hpos_eq, hneg_eq⟩ := preempPrio_const_eq W hS
  rw [TriageWorkflow.preempHierDiseasedWait_def, TriageWorkflow.preempPrioDiseasedWait_def,
    W.diseasedMeanWait_eq, W.diseasedMeanWait_eq, hneg_eq hneg]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = i₀
  · subst hk
    rcases eq_or_lt_of_le (W.triagePosProb_nonneg k) with hp0 | hpk
    · rw [W.cond_triagePos_eq_zero_of_triagePosProb_eq_zero hp0.symm, mul_zero, mul_zero]
    · have hall : W.allPosProb = W.triagePosProb k := by
        rw [TriageWorkflow.allPosProb_def]
        exact Finset.sum_eq_single k
          (fun m _ hm ↦ W.triagePosProb_eq_zero_of_isInactiveAI (hact m hm))
          (fun hnot ↦ absurd (Finset.mem_univ k) hnot)
      have hH0 : W.triageSetPosProb (Finset.univ.filter (· < k)) = 0 := by
        rw [W.triageSetPosProb_eq_sum]
        exact Finset.sum_eq_zero fun m hm ↦
          W.triagePosProb_eq_zero_of_isInactiveAI (hact m (Finset.mem_filter.mp hm).2.ne)
      have hL : W.triageSetPosProb (Finset.univ.filter (· ≤ k)) = W.triagePosProb k := by
        rw [W.triageSetPosProb_eq_sum]
        exact Finset.sum_eq_single k
          (fun m _ hm ↦ W.triagePosProb_eq_zero_of_isInactiveAI (hact m hm))
          (fun hnot ↦ absurd (by simp) hnot)
      rw [hpos_eq (hall ▸ hpk), TriageWorkflow.preempHierPosWait_def, hH0, hL, hall, mul_zero,
        sub_zero, mul_div_cancel_right₀ _ hpk.ne']
  · have hp0 := W.triagePosProb_eq_zero_of_isInactiveAI (hact k hk)
    rw [W.cond_triagePos_eq_zero_of_triagePosProb_eq_zero hp0, mul_zero, mul_zero]

/-! ### 2. Universal preemptive-to-non-preemptive scaling laws (§5.1 line 336) -/

private lemma wait_diff_hier_pos_scale (S πH πL ρ : ℝ) (h1ρ : 1 - ρ ≠ 0) :
    2 * S * ρ / (2 * (1 - πH * ρ) * (1 - πL * ρ)) - S * ρ / (1 - ρ) =
      ρ * (S * (1 / ((1 - πH * ρ) * (1 - πL * ρ)) - 1) - S * ρ / (1 - ρ)) := by
  field_simp [h1ρ]; ring

private lemma wait_diff_prio_pos_scale (S p ρ : ℝ) (h1ρ : 1 - ρ ≠ 0) (h1p : 1 - p * ρ ≠ 0) :
    2 * S * ρ / (2 * (1 - p * ρ)) - S * ρ / (1 - ρ) =
      ρ * (S * (p * ρ) / (1 - p * ρ) - S * ρ / (1 - ρ)) := by
  have h1p' : 1 - ρ * p ≠ 0 := by rwa [mul_comm]
  field_simp [h1ρ, h1p']; ring

private lemma wait_diff_neg_scale (S p ρ : ℝ) (h1ρ : 1 - ρ ≠ 0) (h1p : 1 - p * ρ ≠ 0) :
    2 * S * ρ / (2 * (1 - p * ρ) * (1 - ρ)) - S * ρ / (1 - ρ) =
      ρ * ((S * (p * ρ) / (1 - p * ρ) + S * ρ) / (1 - ρ) - S * ρ / (1 - ρ)) := by
  have h1p' : 1 - ρ * p ≠ 0 := by rwa [mul_comm]
  field_simp [h1ρ, h1p']; ring

/-- Universal hierarchical discipline scaling: under uniform reading time $S > 0$ and traffic
intensity $\rho = \lambda S \in (0, 1)$,
$\Delta W_j^{\mathrm{NP,H}} = \rho \cdot \Delta W_j^{\mathrm{P,H}}$ for every disease condition
$b_j$ with $g_{\mathrm{grp}(j)} > 0$ and $\pi_j > 0$. -/
theorem TriageWorkflow.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff
    (W : TriageWorkflow G N) {S lam : ℝ} (hS : 0 < S) (hlam : 0 < lam) (hρ : lam * S < 1)
    {j : Fin N} (hg : 0 < W.groupProb (W.groupOf j)) (hπ : 0 < W.prevalence j) :
    W.nonPreempHierWaitDiff (fun _ ↦ S) (fun _ ↦ S) lam j =
      (lam * S) * W.preempHierWaitDiff S lam j := by
  have h1ρ : 1 - lam * S ≠ 0 := by linarith
  have hρpos : 0 < lam * S := mul_pos hlam hS
  obtain ⟨hρ_eq, hfifo⟩ := W.fifoMeanWait_const hS lam
  have hnum : W.pkSecondMomentNum (fun _ ↦ S) (fun _ ↦ S) lam = 2 * S * (lam * S) := by
    rw [W.pkSecondMomentNum_eq_overall (fun _ ↦ hS) (fun _ ↦ hS) lam,
      (W.overallMoments_const hS).2]
    ring
  have hcum_eq : ∀ A : Finset (Fin N),
      (∑ m ∈ A, W.classPosTraffic (fun _ ↦ S) (fun _ ↦ S) lam m) =
        W.triageSetPosProb A * (lam * S) := by
    intro A
    rw [W.triageSetPosProb_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [TriageWorkflow.classPosTraffic_def, TriageWorkflow.classPosArrRate_def]
    rcases eq_or_lt_of_le (W.triagePosProb_nonneg m) with hp0 | hpm
    · simp [← hp0]
    · rw [(W.classPosMoments_const hS hpm).1]; ring
  have hall_tr : W.allPosTraffic (fun _ ↦ S) (fun _ ↦ S) lam = W.allPosProb * (lam * S) := by
    simpa only [TriageWorkflow.allPosTraffic_def, TriageWorkflow.allPosProb_def,
      W.triageSetPosProb_eq_sum] using hcum_eq Finset.univ
  have htot := W.allPosTraffic_add_classNegTraffic (fun _ ↦ hS) (fun _ ↦ hS) lam
  rw [hρ_eq] at htot
  rw [TriageWorkflow.nonPreempHierWaitDiff_def, TriageWorkflow.nonPreempHierDiseasedWait_def,
    W.diseasedMeanWait_sub_const _ _ _ hg hπ, TriageWorkflow.preempHierWaitDiff_def,
    TriageWorkflow.preempHierDiseasedWait_def, W.diseasedMeanWait_sub_const _ _ _ hg hπ, hfifo,
    mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_lt_of_le (W.triagePosProb_nonneg i) with hp0 | hpi
    · rw [W.cond_triagePos_eq_zero_of_triagePosProb_eq_zero hp0.symm, mul_zero, mul_zero, mul_zero]
    · rw [W.preempHierPosWait_eq_closed hS hlam hρ hpi, TriageWorkflow.nonPreempHierPosWait_def,
        hnum, TriageWorkflow.cumTrafficLt_def, TriageWorkflow.cumTrafficLe_def, hcum_eq, hcum_eq,
        wait_diff_hier_pos_scale S _ _ (lam * S) h1ρ, mul_assoc]
  · have hsub : 1 - W.allPosTraffic (fun _ ↦ S) (fun _ ↦ S) lam -
        W.classNegTraffic (fun _ ↦ S) (fun _ ↦ S) lam = 1 - lam * S := by linarith
    have h1p : 1 - W.allPosProb * (lam * S) ≠ 0 := by nlinarith [W.allPosProb_le_one]
    rw [TriageWorkflow.nonPreempHierNegWait_def, hnum, hsub, hall_tr,
      TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def,
      wait_diff_neg_scale S W.allPosProb (lam * S) h1ρ h1p, mul_assoc]

/-- Universal priority discipline scaling: under uniform reading time $S > 0$,
$\rho = \lambda S \in (0, 1)$, and $p^+ < 1$,
$\Delta W_j^{\mathrm{NP,P}} = \rho \cdot \Delta W_j^{\mathrm{P,P}}$ for every disease condition
$b_j$ with $g_{\mathrm{grp}(j)} > 0$ and $\pi_j > 0$. -/
theorem TriageWorkflow.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff
    (W : TriageWorkflow G N) {S lam : ℝ} (hS : 0 < S) (hlam : 0 < lam) (hρ : lam * S < 1)
    (hneg : W.allPosProb < 1) {j : Fin N}
    (hg : 0 < W.groupProb (W.groupOf j)) (hπ : 0 < W.prevalence j) :
    W.nonPreempPrioWaitDiff (fun _ ↦ S) (fun _ ↦ S) lam j =
      (lam * S) * W.preempPrioWaitDiff (fun _ ↦ S) (fun _ ↦ S) lam j := by
  have h1ρ : 1 - lam * S ≠ 0 := by linarith
  have hρpos : 0 < lam * S := mul_pos hlam hS
  have h1p : 1 - W.allPosProb * (lam * S) ≠ 0 := by nlinarith
  obtain ⟨hρ_eq, hfifo⟩ := W.fifoMeanWait_const hS lam
  obtain ⟨hpos_eq, hneg_eq⟩ := preempPrio_const_eq W hS
  have hnum : W.pkSecondMomentNum (fun _ ↦ S) (fun _ ↦ S) lam = 2 * S * (lam * S) := by
    rw [W.pkSecondMomentNum_eq_overall (fun _ ↦ hS) (fun _ ↦ hS) lam,
      (W.overallMoments_const hS).2]
    ring
  have hall_tr : W.allPosTraffic (fun _ ↦ S) (fun _ ↦ S) lam = W.allPosProb * (lam * S) := by
    rw [TriageWorkflow.allPosTraffic_def, TriageWorkflow.allPosProb_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [TriageWorkflow.classPosTraffic_def, TriageWorkflow.classPosArrRate_def]
    rcases eq_or_lt_of_le (W.triagePosProb_nonneg m) with hp0 | hpm
    · simp [← hp0]
    · rw [(W.classPosMoments_const hS hpm).1]; ring
  have htot := W.allPosTraffic_add_classNegTraffic (fun _ ↦ hS) (fun _ ↦ hS) lam
  rw [hρ_eq] at htot
  rw [TriageWorkflow.nonPreempPrioWaitDiff_def, TriageWorkflow.nonPreempPrioDiseasedWait_def,
    W.diseasedMeanWait_sub_const _ _ _ hg hπ, TriageWorkflow.preempPrioWaitDiff_def,
    TriageWorkflow.preempPrioDiseasedWait_def, W.diseasedMeanWait_sub_const _ _ _ hg hπ, hfifo,
    hneg_eq hneg, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_lt_of_le (W.triagePosProb_nonneg i) with hp0 | hpi
    · rw [W.cond_triagePos_eq_zero_of_triagePosProb_eq_zero hp0.symm, mul_zero, mul_zero, mul_zero]
    · have hp_pos : 0 < W.allPosProb := by
        rw [TriageWorkflow.allPosProb_def]
        exact lt_of_lt_of_le hpi (Finset.single_le_sum (fun m _ ↦ W.triagePosProb_nonneg m)
          (Finset.mem_univ i))
      rw [hpos_eq hp_pos, preempModel1PosWait_def, TriageWorkflow.nonPreempPrioPosWait_def, hnum,
        hall_tr, wait_diff_prio_pos_scale S W.allPosProb (lam * S) h1ρ h1p, mul_assoc]
  · have hsub : 1 - W.allPosTraffic (fun _ ↦ S) (fun _ ↦ S) lam -
        W.classNegTraffic (fun _ ↦ S) (fun _ ↦ S) lam = 1 - lam * S := by linarith
    rw [TriageWorkflow.nonPreempPrioNegWait_def, TriageWorkflow.nonPreempHierNegWait_def, hnum,
      hsub, hall_tr, TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def,
      wait_diff_neg_scale S W.allPosProb (lam * S) h1ρ h1p, mul_assoc]

/-- The preemptive-to-non-preemptive wait-time difference ratio equals $1 / (\lambda S) = 1 / \rho$,
strictly independent of AI `(sens, spec)` along any ROC curve. -/
theorem TriageWorkflow.preempHierWaitDiff_div_nonPreempHierWaitDiff (W : TriageWorkflow G N)
    {S lam : ℝ} (hS : 0 < S) (hlam : 0 < lam) (hρ : lam * S < 1)
    {j : Fin N} (hg : 0 < W.groupProb (W.groupOf j)) (hπ : 0 < W.prevalence j)
    (hne : W.nonPreempHierWaitDiff (fun _ ↦ S) (fun _ ↦ S) lam j ≠ 0) :
    W.preempHierWaitDiff S lam j /
      W.nonPreempHierWaitDiff (fun _ ↦ S) (fun _ ↦ S) lam j = 1 / (lam * S) := by
  have hscale := W.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg hπ
  have hρ0 : lam * S ≠ 0 := (mul_pos hlam hS).ne'
  have hp_ne : W.preempHierWaitDiff S lam j ≠ 0 := fun h0 ↦ hne (by simp [hscale, h0])
  rw [hscale]
  field_simp [hρ0, hp_ne]

/-- Priority-protocol preemptive-to-non-preemptive wait-time difference ratio equals
$1 / (\lambda S)$. -/
theorem TriageWorkflow.preempPrioWaitDiff_div_nonPreempPrioWaitDiff (W : TriageWorkflow G N)
    {S lam : ℝ} (hS : 0 < S) (hlam : 0 < lam) (hρ : lam * S < 1) (hneg : W.allPosProb < 1)
    {j : Fin N} (hg : 0 < W.groupProb (W.groupOf j)) (hπ : 0 < W.prevalence j)
    (hne : W.nonPreempPrioWaitDiff (fun _ ↦ S) (fun _ ↦ S) lam j ≠ 0) :
    W.preempPrioWaitDiff (fun _ ↦ S) (fun _ ↦ S) lam j /
      W.nonPreempPrioWaitDiff (fun _ ↦ S) (fun _ ↦ S) lam j = 1 / (lam * S) := by
  have hscale := W.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS hlam hρ hneg hg hπ
  have hρ0 : lam * S ≠ 0 := (mul_pos hlam hS).ne'
  have hp_ne : W.preempPrioWaitDiff (fun _ ↦ S) (fun _ ↦ S) lam j ≠ 0 :=
    fun h0 ↦ hne (by simp [hscale, h0])
  rw [hscale]
  field_simp [hρ0, hp_ne]

/-- Strict magnitude dominance of preemptive over non-preemptive wait-time impacts under the
hierarchical protocol (§5.1 line 336): for every $\rho = \lambda S \in (0, 1)$, whenever
$\Delta W_j^{\mathrm{P,H}} \neq 0$, $|\Delta W_j^{\mathrm{NP,H}}| < |\Delta W_j^{\mathrm{P,H}}|$. -/
theorem TriageWorkflow.abs_nonPreempHierWaitDiff_lt_abs_preempHierWaitDiff
    (W : TriageWorkflow G N) {S lam : ℝ} (hS : 0 < S) (hlam : 0 < lam) (hρ : lam * S < 1)
    {j : Fin N} (hg : 0 < W.groupProb (W.groupOf j)) (hπ : 0 < W.prevalence j)
    (hne : W.preempHierWaitDiff S lam j ≠ 0) :
    |W.nonPreempHierWaitDiff (fun _ ↦ S) (fun _ ↦ S) lam j| < |W.preempHierWaitDiff S lam j| := by
  rw [W.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg hπ, abs_mul,
    abs_of_pos (mul_pos hlam hS)]
  exact mul_lt_of_lt_one_left (abs_pos.mpr hne) hρ

/-- Strict magnitude dominance of preemptive over non-preemptive wait-time impacts under the
priority protocol (§5.1 line 336): for every $\rho = \lambda S \in (0, 1)$, whenever
$\Delta W_j^{\mathrm{P,P}} \neq 0$, $|\Delta W_j^{\mathrm{NP,P}}| < |\Delta W_j^{\mathrm{P,P}}|$. -/
theorem TriageWorkflow.abs_nonPreempPrioWaitDiff_lt_abs_preempPrioWaitDiff
    (W : TriageWorkflow G N) {S lam : ℝ} (hS : 0 < S) (hlam : 0 < lam) (hρ : lam * S < 1)
    (hneg : W.allPosProb < 1) {j : Fin N} (hg : 0 < W.groupProb (W.groupOf j))
    (hπ : 0 < W.prevalence j)
    (hne : W.preempPrioWaitDiff (fun _ ↦ S) (fun _ ↦ S) lam j ≠ 0) :
    |W.nonPreempPrioWaitDiff (fun _ ↦ S) (fun _ ↦ S) lam j| <
      |W.preempPrioWaitDiff (fun _ ↦ S) (fun _ ↦ S) lam j| := by
  rw [W.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS hlam hρ hneg hg hπ, abs_mul,
    abs_of_pos (mul_pos hlam hS)]
  exact mul_lt_of_lt_one_left (abs_pos.mpr hne) hρ

private lemma tendsto_inv_rho_nhdsLT_one :
    Tendsto (fun ρ : ℝ ↦ 1 / ρ) (𝓝[<] 1) (𝓝 1) := by
  have hcont : ContinuousAt (fun ρ : ℝ ↦ 1 / ρ) 1 :=
    continuousAt_const.div continuousAt_id one_ne_zero
  simpa only [div_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- High-congestion limit of the hierarchical workflow wait-time difference ratio (§5.1 line 336):
parameterizing arrival rate by $\lambda(\rho) = \rho / S$ for $\rho \in (0, 1)$, whenever
$\Delta W_j^{\mathrm{NP,H}}$ is eventually nonzero as $\rho \to 1^-$, the ratio
$\Delta W_j^{\mathrm{P,H}} / \Delta W_j^{\mathrm{NP,H}}$ converges to `1`. -/
theorem TriageWorkflow.tendsto_preempHierWaitDiff_div_nonPreempHierWaitDiff_nhdsLT_one
    (W : TriageWorkflow G N) {S : ℝ} (hS : 0 < S) {j : Fin N}
    (hg : 0 < W.groupProb (W.groupOf j)) (hπ : 0 < W.prevalence j)
    (hne : ∀ᶠ ρ in 𝓝[<] 1,
      W.nonPreempHierWaitDiff (fun _ ↦ S) (fun _ ↦ S) (ρ / S) j ≠ 0) :
    Tendsto
      (fun ρ : ℝ ↦
        W.preempHierWaitDiff S (ρ / S) j /
          W.nonPreempHierWaitDiff (fun _ ↦ S) (fun _ ↦ S) (ρ / S) j)
      (𝓝[<] 1) (𝓝 1) := by
  refine tendsto_inv_rho_nhdsLT_one.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hne] with ρ hρ hne_ρ
  have hlam : 0 < ρ / S := div_pos hρ.1 hS
  have hmul : (ρ / S) * S = ρ := div_mul_cancel₀ ρ hS.ne'
  rw [W.preempHierWaitDiff_div_nonPreempHierWaitDiff hS hlam (hmul.trans_lt hρ.2) hg hπ hne_ρ,
    hmul]

/-- High-congestion limit of the priority workflow wait-time difference ratio (§5.1 line 336):
parameterizing arrival rate by $\lambda(\rho) = \rho / S$ for $\rho \in (0, 1)$, whenever
$p_{\mathrm{all}}^+ < 1$ and $\Delta W_j^{\mathrm{NP,P}}$ is eventually nonzero as $\rho \to 1^-$,
the ratio $\Delta W_j^{\mathrm{P,P}} / \Delta W_j^{\mathrm{NP,P}}$ converges to `1`. -/
theorem TriageWorkflow.tendsto_preempPrioWaitDiff_div_nonPreempPrioWaitDiff_nhdsLT_one
    (W : TriageWorkflow G N) {S : ℝ} (hS : 0 < S) (hneg : W.allPosProb < 1) {j : Fin N}
    (hg : 0 < W.groupProb (W.groupOf j)) (hπ : 0 < W.prevalence j)
    (hne : ∀ᶠ ρ in 𝓝[<] 1,
      W.nonPreempPrioWaitDiff (fun _ ↦ S) (fun _ ↦ S) (ρ / S) j ≠ 0) :
    Tendsto
      (fun ρ : ℝ ↦
        W.preempPrioWaitDiff (fun _ ↦ S) (fun _ ↦ S) (ρ / S) j /
          W.nonPreempPrioWaitDiff (fun _ ↦ S) (fun _ ↦ S) (ρ / S) j)
      (𝓝[<] 1) (𝓝 1) := by
  refine tendsto_inv_rho_nhdsLT_one.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hne] with ρ hρ hne_ρ
  have hlam : 0 < ρ / S := div_pos hρ.1 hS
  have hmul : (ρ / S) * S = ρ := div_mul_cancel₀ ρ hS.ne'
  rw [W.preempPrioWaitDiff_div_nonPreempPrioWaitDiff hS hlam (hmul.trans_lt hρ.2) hneg hg hπ hne_ρ,
    hmul]

/-! ### 3. Verbatim compiled-source expressions for Eq. (1), line 145, and Eq. (2)–(3) -/

/-- Verbatim harmonic-sum expression printed on the RHS of §3.1.1 Eq. (1) for $1 / \lambda_+$
over active AI indices `A` (with subgroup arrival rates
$\lambda_{b_j} = g_{\mathrm{grp}(j)} \pi_j \lambda$ and
$\lambda_{\mathrm{ND}, g} = g_g \mathrm{nonDiseasedGroupFrac}_g \lambda$). -/
noncomputable def TriageWorkflow.printedEq1InvPosRate (W : TriageWorkflow G N)
    (A : Finset (Fin N)) (lam : ℝ) : ℝ :=
  ∑ i ∈ A,
    ((∑ j ∈ W.groupDiseases (W.groupOf i),
        (W.caseMeasure[|W.triagePosEvent i]).real (W.diseasedEvent j) /
          (W.groupProb (W.groupOf j) * W.prevalence j * lam)) +
      (W.caseMeasure[|W.triagePosEvent i]).real W.nonDiseasedEvent /
        (W.groupProb (W.groupOf i) * W.nonDiseasedGroupFrac (W.groupOf i) * lam))

theorem TriageWorkflow.printedEq1InvPosRate_def (W : TriageWorkflow G N)
    (A : Finset (Fin N)) (lam : ℝ) :
    W.printedEq1InvPosRate A lam =
      ∑ i ∈ A,
        ((∑ j ∈ W.groupDiseases (W.groupOf i),
            (W.caseMeasure[|W.triagePosEvent i]).real (W.diseasedEvent j) /
              (W.groupProb (W.groupOf j) * W.prevalence j * lam)) +
          (W.caseMeasure[|W.triagePosEvent i]).real W.nonDiseasedEvent /
            (W.groupProb (W.groupOf i) * W.nonDiseasedGroupFrac (W.groupOf i) * lam)) := by rfl

/-- Verbatim unweighted difference $\overline{W_L^+} - \overline{W_H^+}$ printed in §3.1.2
line 145. -/
noncomputable def TriageWorkflow.printedLine145PosWait (W : TriageWorkflow G N)
    (S lam : ℝ) (i : Fin N) : ℝ :=
  preempModel1PosWait S lam (W.triageSetPosProb (Finset.univ.filter (· ≤ i))) -
    preempModel1PosWait S lam (W.triageSetPosProb (Finset.univ.filter (· < i)))

theorem TriageWorkflow.printedLine145PosWait_def (W : TriageWorkflow G N)
    (S lam : ℝ) (i : Fin N) :
    W.printedLine145PosWait S lam i =
      preempModel1PosWait S lam (W.triageSetPosProb (Finset.univ.filter (· ≤ i))) -
        preempModel1PosWait S lam (W.triageSetPosProb (Finset.univ.filter (· < i))) := by rfl

/-- Verbatim expression $\frac{1}{\mu_+} \frac{\rho_+}{1 - \rho_+}$ (with effective reading rate
$\mu_+ = 1 / S_+$, §2.2 line 114) printed in §3.1.3 Eq. (2) (`\label{eq:NPpriorityPos}`,
line 161). -/
noncomputable def TriageWorkflow.printedEq2PosWait (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) : ℝ :=
  let μPos := (W.allPosMeanRead readDis readNonDis)⁻¹
  let ρPos := W.allPosTraffic readDis readNonDis lam
  (1 / μPos) * (ρPos / (1 - ρPos))

theorem TriageWorkflow.printedEq2PosWait_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) :
    W.printedEq2PosWait readDis readNonDis lam =
      (1 / (W.allPosMeanRead readDis readNonDis)⁻¹) *
        (W.allPosTraffic readDis readNonDis lam /
          (1 - W.allPosTraffic readDis readNonDis lam)) := by rfl

/-- Verbatim Eq. (2) (`printedEq2PosWait`) equals the 2-class preemptive-resume high-priority
mean wait-time `preempPrioPosWait`. -/
theorem TriageWorkflow.printedEq2PosWait_eq_preempPrioPosWait (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) :
    W.printedEq2PosWait readDis readNonDis lam =
      W.preempPrioPosWait readDis readNonDis lam := by
  rw [TriageWorkflow.printedEq2PosWait_def, TriageWorkflow.preempPrioPosWait_def, one_div, inv_inv]

/-- Verbatim expression
$\frac{1}{\mu_-} \frac{\frac{\mu_-}{\mu_+} \cdot \frac{\rho_+}{1-\rho_+} + \rho}{1-\rho}$ (with
effective reading rates $\mu_+ = 1 / S_+$ and $\mu_- = 1 / S_-$, §2.2 line 114) printed in §3.1.3
Eq. (3) (`\label{eq:NPpriorityNeg}`, line 165). -/
noncomputable def TriageWorkflow.printedEq3NegWait (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) : ℝ :=
  let μPos := (W.allPosMeanRead readDis readNonDis)⁻¹
  let μNeg := (W.classNegMeanRead readDis readNonDis)⁻¹
  let ρPos := W.allPosTraffic readDis readNonDis lam
  let ρ := ρPos + W.classNegTraffic readDis readNonDis lam
  (1 / μNeg) * (((μNeg / μPos) * (ρPos / (1 - ρPos)) + ρ) / (1 - ρ))

theorem TriageWorkflow.printedEq3NegWait_def (W : TriageWorkflow G N)
    (readDis : Fin N → ℝ) (readNonDis : G → ℝ) (lam : ℝ) :
    W.printedEq3NegWait readDis readNonDis lam =
      (1 / (W.classNegMeanRead readDis readNonDis)⁻¹) *
        ((((W.classNegMeanRead readDis readNonDis)⁻¹ /
            (W.allPosMeanRead readDis readNonDis)⁻¹) *
          (W.allPosTraffic readDis readNonDis lam /
            (1 - W.allPosTraffic readDis readNonDis lam)) +
          (W.allPosTraffic readDis readNonDis lam +
            W.classNegTraffic readDis readNonDis lam)) /
          (1 - (W.allPosTraffic readDis readNonDis lam +
            W.classNegTraffic readDis readNonDis lam))) := by rfl

/-- Whenever the AI-negative mean reading time $S_-$ is nonzero, verbatim Eq. (3)
(`printedEq3NegWait`) equals the 2-class preemptive-resume low-priority mean wait-time
`preempPrioNegWait`. -/
theorem TriageWorkflow.printedEq3NegWait_eq_preempPrioNegWait (W : TriageWorkflow G N)
    {readDis : Fin N → ℝ} {readNonDis : G → ℝ}
    (hSneg : W.classNegMeanRead readDis readNonDis ≠ 0) (lam : ℝ) :
    W.printedEq3NegWait readDis readNonDis lam =
      W.preempPrioNegWait readDis readNonDis lam := by
  rw [TriageWorkflow.printedEq3NegWait_def, TriageWorkflow.preempPrioNegWait_def,
    TriageWorkflow.preempPrioPosWait_def, one_div, inv_inv, mul_div_assoc', mul_add]
  congr 1
  congr 1
  calc
    W.classNegMeanRead readDis readNonDis *
        (((W.classNegMeanRead readDis readNonDis)⁻¹ /
            (W.allPosMeanRead readDis readNonDis)⁻¹) *
          (W.allPosTraffic readDis readNonDis lam /
            (1 - W.allPosTraffic readDis readNonDis lam))) =
      (W.classNegMeanRead readDis readNonDis * (W.classNegMeanRead readDis readNonDis)⁻¹) *
        ((W.allPosMeanRead readDis readNonDis)⁻¹)⁻¹ *
          (W.allPosTraffic readDis readNonDis lam /
            (1 - W.allPosTraffic readDis readNonDis lam)) := by ring
    _ = W.allPosMeanRead readDis readNonDis *
          (W.allPosTraffic readDis readNonDis lam /
            (1 - W.allPosTraffic readDis readNonDis lam)) := by
      rw [mul_inv_cancel₀ hSneg, one_mul, inv_inv]

end PreemptiveQueue

end Papers.arxiv_2510_27104
