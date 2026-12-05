module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip de Bruin, Marjan van den Akker,
   Kunal Kumar, Lisanne Heuseveldt, "Integrated Airline Fleet and Crew Recovery through Local
   Search", arXiv:2505.04274, https://arxiv.org/abs/2505.04274. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2505_04274.ProblemModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Directed Local Search, Simulated Annealing, Neighbour Operators, and SoftMin (`arXiv:2505.04274`)

Formalization of Section 4 (`4_local_search.tex`) and the Section 5
baseline comparison (`5_results.tex`, lines 123–136):

- **Simulated annealing & penalized relaxation**: `saAcceptProb`, `penalizedCost`, exactness of
  linear overlap and duty/rest penalty relaxation (`penalizedCost_eq_totalCost_iff`), and
  temperature/cost monotonicity (`saAcceptProb_antitone_cost`, `saAcceptProb_mono_temp`).
- **Directed issue detection & Table 1 lookup table**: `hasIssue`, `not_hasIssue_of_feasible`,
  `allowedNeighbours` (`\label{tab:lookup_table_swap_generation}`).
- **Hub rotations & neighbour operators**: `IsHubRotation`, `IsHubRoundTrip`,
  `IsHubRoundTrip.append`, `swapTailRotations`, `swapBothRotations`, `moveTailRotation`,
  with formal proofs of location invariance (`(C7)`) and cross-type crew certification
  preservation (`(C3)`).
- **Figure 2 & Figure 3 swap recovery**: `klmFigure1_singleSwap_creates_new_overlap` and
  `klmFigure1_extendedSwap_isFeasible` (`4_local_search.tex`, lines 97–104).
- **SoftMin candidate selection (`\label{eq:softmin_neighbour}`)**: `softMinProb`, positivity,
  probability normalization (`sum_softMinProb_eq_one`), strict cost-delta monotonicity
  (`softMinProb_lt_iff`), and shift invariance (`softMinProb_shift`).
- **Naive vs. integrated recovery separation**:
  `exists_disruption_naive_infeasible_localSearch_feasible` (`5_results.tex`, lines 132–135).

## Main declarations

- `saAcceptProb`, `saAcceptProb_pos`, `saAcceptProb_le_one`, `saAcceptProb_antitone_cost`,
  `saAcceptProb_mono_temp`.
- `penalizedCost`, `totalCost_le_penalizedCost`, `penalizedCost_eq_totalCost_iff`,
  `penalizedCost_mono_weights`.
- `hasIssue`, `not_hasIssue_of_feasible`, `allowedNeighbours`.
- `IsHubRotation`, `IsHubRoundTrip`, `IsHubRoundTrip.append`, `swapTailRotations`,
  `swapBothRotations`, `moveTailRotation`, `swapTailRotations_preserves_tailLocation`,
  `swapBothRotations_preserves_location_and_certified`,
  `moveTailRotation_preserves_tailLocation`.
- `klmFigure1_singleSwap_creates_new_overlap`, `klmFigure1_extendedSwap_isFeasible`.
- `softMinProb`, `softMinProb_pos`, `softMinProb_le_one`, `sum_softMinProb_eq_one`,
  `softMinProb_lt_iff`, `softMinProb_shift`.
- `exists_disruption_naive_infeasible_localSearch_feasible`.

## Source correspondence

- `4_local_search.tex`: lines 4–15 (simulated annealing and linear
  violation penalties), lines 22–58 (Algorithm 1 `\label{alg:directed_local_search}`),
  lines 65–177 (rotation structure and neighbour operators), lines 183–208 (Table 1
  `\label{tab:lookup_table_swap_generation}`), lines 227–238 (Eq. `\label{eq:softmin_neighbour}`).
- `5_results.tex`: lines 123–136 (naive recovery algorithm
  $N_{\text{int}}$ infeasibility when outstation crew changes block rotation cancellation).
-/

@[expose] public section

namespace Papers.arxiv_2505_04274

/-! ### Simulated Annealing Acceptance and Relaxed Penalized Objective -/

section SimulatedAnnealing

/-- Simulated annealing acceptance probability (`4_local_search.tex`, lines 4–8 and
Algorithm 1, lines 51–55): returns `1` when candidate cost `c'` strictly improves on current
cost `c`, and `Real.exp ((c - c') / temp)` otherwise. -/
noncomputable def saAcceptProb (c c' temp : ℝ) : ℝ :=
  if c' < c then 1 else Real.exp ((c - c') / temp)

lemma saAcceptProb_def (c c' temp : ℝ) :
    saAcceptProb c c' temp = if c' < c then 1 else Real.exp ((c - c') / temp) := rfl

lemma saAcceptProb_of_lt {c c' temp : ℝ} (h : c' < c) :
    saAcceptProb c c' temp = 1 := by simp [saAcceptProb, h]

lemma saAcceptProb_of_le {c c' temp : ℝ} (h : c ≤ c') :
    saAcceptProb c c' temp = Real.exp ((c - c') / temp) := by simp [saAcceptProb, not_lt.mpr h]

/-- Simulated annealing acceptance probability is strictly positive. -/
theorem saAcceptProb_pos (c c' temp : ℝ) : 0 < saAcceptProb c c' temp := by
  rw [saAcceptProb_def]
  split_ifs
  · exact zero_lt_one
  · exact Real.exp_pos _

/-- For positive temperature `temp > 0`, the acceptance probability never exceeds `1`. -/
theorem saAcceptProb_le_one (c c' : ℝ) {temp : ℝ} (ht : 0 < temp) :
    saAcceptProb c c' temp ≤ 1 := by
  rw [saAcceptProb_def]
  split_ifs with h
  · exact le_rfl
  · rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp h)) ht.le

/-- For positive temperature `temp > 0`, higher candidate cost `c'` decreases or preserves the
acceptance probability. -/
theorem saAcceptProb_antitone_cost (c : ℝ) {c'₁ c'₂ temp : ℝ} (ht : 0 < temp) (hc : c'₁ ≤ c'₂) :
    saAcceptProb c c'₂ temp ≤ saAcceptProb c c'₁ temp := by
  by_cases h1 : c'₁ < c
  · rw [saAcceptProb_of_lt h1]
    exact saAcceptProb_le_one c c'₂ ht
  · have h1' : c ≤ c'₁ := not_lt.mp h1
    have h2' : c ≤ c'₂ := h1'.trans hc
    rw [saAcceptProb_of_le h1', saAcceptProb_of_le h2', Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (by linarith) ht.le

/-- For a strictly worse candidate (`c < c'`), cooling (`0 < temp₁ ≤ temp₂`) reduces the
acceptance probability (`4_local_search.tex`, lines 6–7). -/
theorem saAcceptProb_mono_temp {c c' temp₁ temp₂ : ℝ} (hworse : c < c')
    (ht₁ : 0 < temp₁) (ht : temp₁ ≤ temp₂) :
    saAcceptProb c c' temp₁ ≤ saAcceptProb c c' temp₂ := by
  have ht₂ : 0 < temp₂ := ht₁.trans_le ht
  rw [saAcceptProb_of_le hworse.le, saAcceptProb_of_le hworse.le, Real.exp_le_exp]
  have hneg : 0 ≤ c' - c := by linarith
  have hdiv : (c' - c) / temp₂ ≤ (c' - c) / temp₁ :=
    div_le_div_of_nonneg_left hneg ht₁ ht
  have heq₁ : (c - c') / temp₁ = -((c' - c) / temp₁) := by ring
  have heq₂ : (c - c') / temp₂ = -((c' - c) / temp₂) := by ring
  linarith

variable {F T C M P : Type*}

/-- Relaxed local-search objective (`4_local_search.tex`, lines 11–15): total schedule cost
augmented by linear penalties for overlap violations (`(C1)`) and duty/rest violations (`(C2)`). -/
noncomputable def penalizedCost [Fintype F] [Fintype T] [Fintype C] [Fintype P]
    (inst : RecoveryInstance F T C M P) (penOverlap penDutyRest : ℝ)
    (sched : RecoverySchedule F T C M P) : ℝ :=
  totalCost inst sched + penOverlap * totalOverlapViolation inst sched +
    penDutyRest * dutyRestViolation inst sched

lemma penalizedCost_def [Fintype F] [Fintype T] [Fintype C] [Fintype P]
    (inst : RecoveryInstance F T C M P) (penOverlap penDutyRest : ℝ)
    (sched : RecoverySchedule F T C M P) :
    penalizedCost inst penOverlap penDutyRest sched =
      totalCost inst sched + penOverlap * totalOverlapViolation inst sched +
        penDutyRest * dutyRestViolation inst sched := rfl

/-- Under nonnegative penalty weights, the relaxed objective bounds `totalCost` from above. -/
theorem totalCost_le_penalizedCost [Fintype F] [Fintype T] [Fintype C] [Fintype P]
    (inst : RecoveryInstance F T C M P) {penOverlap penDutyRest : ℝ}
    (hOv : 0 ≤ penOverlap) (hDr : 0 ≤ penDutyRest)
    (sched : RecoverySchedule F T C M P) :
    totalCost inst sched ≤ penalizedCost inst penOverlap penDutyRest sched := by
  rw [penalizedCost_def]
  have h1 : 0 ≤ penOverlap * totalOverlapViolation inst sched :=
    mul_nonneg hOv (totalOverlapViolation_nonneg inst sched)
  have h2 : 0 ≤ penDutyRest * dutyRestViolation inst sched :=
    mul_nonneg hDr (dutyRestViolation_nonneg inst sched)
  linarith

/-- Increasing penalty weights during local search monotonically increases `penalizedCost`
(`4_local_search.tex`, line 15). -/
theorem penalizedCost_mono_weights [Fintype F] [Fintype T] [Fintype C] [Fintype P]
    (inst : RecoveryInstance F T C M P)
    {penOverlap₁ penOverlap₂ penDutyRest₁ penDutyRest₂ : ℝ}
    (hOv : penOverlap₁ ≤ penOverlap₂) (hDr : penDutyRest₁ ≤ penDutyRest₂)
    (sched : RecoverySchedule F T C M P) :
    penalizedCost inst penOverlap₁ penDutyRest₁ sched ≤
      penalizedCost inst penOverlap₂ penDutyRest₂ sched := by
  rw [penalizedCost_def, penalizedCost_def]
  have h1 : penOverlap₁ * totalOverlapViolation inst sched ≤
      penOverlap₂ * totalOverlapViolation inst sched :=
    mul_le_mul_of_nonneg_right hOv (totalOverlapViolation_nonneg inst sched)
  have h2 : penDutyRest₁ * dutyRestViolation inst sched ≤
      penDutyRest₂ * dutyRestViolation inst sched :=
    mul_le_mul_of_nonneg_right hDr (dutyRestViolation_nonneg inst sched)
  linarith

/-- For strictly positive penalty weights and nonempty crew duty blocks, `penalizedCost` equals
`totalCost` if and only if both relaxed constraints `(C1)` and `(C2)` hold. -/
theorem penalizedCost_eq_totalCost_iff [Fintype F] [Fintype T] [Fintype C] [Fintype P]
    (inst : RecoveryInstance F T C M P) {penOverlap penDutyRest : ℝ}
    (hOv : 0 < penOverlap) (hDr : 0 < penDutyRest)
    (sched : RecoverySchedule F T C M P)
    (hNonempty : ∀ c : C, [] ∉ sched.crewDuties c) :
    penalizedCost inst penOverlap penDutyRest sched = totalCost inst sched ↔
      NoOverlap inst sched ∧ RestAndDutyCompliant inst sched := by
  rw [penalizedCost_def]
  have h1 : 0 ≤ penOverlap * totalOverlapViolation inst sched :=
    mul_nonneg hOv.le (totalOverlapViolation_nonneg inst sched)
  have h2 : 0 ≤ penDutyRest * dutyRestViolation inst sched :=
    mul_nonneg hDr.le (dutyRestViolation_nonneg inst sched)
  constructor
  · intro heq
    have hsum0 : penOverlap * totalOverlapViolation inst sched +
        penDutyRest * dutyRestViolation inst sched = 0 := by linarith
    rw [add_eq_zero_iff_of_nonneg h1 h2, mul_eq_zero, mul_eq_zero] at hsum0
    have hov0 : totalOverlapViolation inst sched = 0 := hsum0.1.resolve_left hOv.ne'
    have hdr0 : dutyRestViolation inst sched = 0 := hsum0.2.resolve_left hDr.ne'
    exact ⟨(totalOverlapViolation_eq_zero_iff inst sched).mp hov0,
      (dutyRestViolation_eq_zero_iff inst sched hNonempty).mp hdr0⟩
  · rintro ⟨hov, hdr⟩
    rw [(totalOverlapViolation_eq_zero_iff inst sched).mpr hov,
      (dutyRestViolation_eq_zero_iff inst sched hNonempty).mpr hdr, mul_zero, mul_zero,
      add_zero, add_zero]

end SimulatedAnnealing

/-! ### Directed Issue Detection and Lookup Table (`Table 1`) -/

section DirectedIssues

variable {F T C M P : Type*}

/-- Issue presence predicate guiding directed local search (`4_local_search.tex`, lines 22–25
and Table 1). -/
def hasIssue (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : IssueKind → Prop
  | .overlapTail => ¬ TailNoOverlap inst sched
  | .overlapCrew => ¬ CrewNoOverlap inst sched
  | .overlapTailAndCrew => ¬ TailNoOverlap inst sched ∧ ¬ CrewNoOverlap inst sched
  | .exceededDuty => ∃ (c : C) (d : List F), d ∈ sched.crewDuties c ∧ ¬ dutySpanValid inst sched d
  | .notEnoughRest => ∃ c : C, ¬ ChainRel (restValid inst sched) (sched.crewDuties c)
  | .delayedFlight => ∃ f : F, sched.cancelled f = false ∧ 0 < sched.delay f
  | .cancelledFlight => ∃ f : F, sched.cancelled f = true
  | .missedPaxConnection => ∃ p : P, sched.brokenConn p = true

/-- A feasible schedule (`IsFeasibleSchedule`) has no constraint-violation issues
(`overlapTail`, `overlapCrew`, `overlapTailAndCrew`, `exceededDuty`, or `notEnoughRest`). -/
theorem not_hasIssue_of_feasible {inst : RecoveryInstance F T C M P}
    {sched : RecoverySchedule F T C M P} (hFeas : IsFeasibleSchedule inst sched) :
    ¬ hasIssue inst sched .overlapTail ∧
    ¬ hasIssue inst sched .overlapCrew ∧
    ¬ hasIssue inst sched .overlapTailAndCrew ∧
    ¬ hasIssue inst sched .exceededDuty ∧
    ¬ hasIssue inst sched .notEnoughRest := by
  rcases (isFeasibleSchedule_def inst sched).mp hFeas with
    ⟨_, hOv, hDuty, _, _, _, _, _, _⟩
  obtain ⟨hTail, hCrew⟩ := (noOverlap_iff inst sched).mp hOv
  refine ⟨not_not.mpr hTail, not_not.mpr hCrew, fun h ↦ h.1 hTail, ?_, ?_⟩
  · rintro ⟨c, d, hd, hbad⟩
    exact hbad (((restAndDutyCompliant_def inst sched).mp hDuty c).1 d hd)
  · rintro ⟨c, hbad⟩
    exact hbad (((restAndDutyCompliant_def inst sched).mp hDuty c).2)

/-- Candidate neighbour operator lookup table from `4_local_search.tex` (lines 185–208 and
Table `\label{tab:lookup_table_swap_generation}`). -/
def allowedNeighbours : IssueKind → Finset NeighbourOp
  | .delayedFlight => {.removeDelay}
  | .cancelledFlight => {.removeCancel}
  | .overlapTail => {.swapTail, .swapBoth, .moveTail, .delay, .cancel}
  | .overlapCrew => {.swapCrew, .swapBoth, .delay, .cancel}
  | .overlapTailAndCrew => {.swapTail, .swapCrew, .swapBoth, .moveTail, .delay, .cancel}
  | .exceededDuty => {.swapCrew, .swapBoth, .delay, .cancel}
  | .notEnoughRest => {.swapCrew, .swapBoth, .delay, .cancel}
  | .missedPaxConnection => {.delay, .cancel}

@[simp] lemma allowedNeighbours_delayedFlight :
    allowedNeighbours .delayedFlight = {.removeDelay} := rfl

@[simp] lemma allowedNeighbours_cancelledFlight :
    allowedNeighbours .cancelledFlight = {.removeCancel} := rfl

@[simp] lemma allowedNeighbours_overlapTail :
    allowedNeighbours .overlapTail = {.swapTail, .swapBoth, .moveTail, .delay, .cancel} := rfl

@[simp] lemma allowedNeighbours_overlapCrew :
    allowedNeighbours .overlapCrew = {.swapCrew, .swapBoth, .delay, .cancel} := rfl

@[simp] lemma allowedNeighbours_overlapTailAndCrew :
    allowedNeighbours .overlapTailAndCrew =
      {.swapTail, .swapCrew, .swapBoth, .moveTail, .delay, .cancel} := rfl

@[simp] lemma allowedNeighbours_exceededDuty :
    allowedNeighbours .exceededDuty = {.swapCrew, .swapBoth, .delay, .cancel} := rfl

@[simp] lemma allowedNeighbours_notEnoughRest :
    allowedNeighbours .notEnoughRest = {.swapCrew, .swapBoth, .delay, .cancel} := rfl

@[simp] lemma allowedNeighbours_missedPaxConnection :
    allowedNeighbours .missedPaxConnection = {.delay, .cancel} := rfl

end DirectedIssues

/-! ### Hub Rotations and Neighbour Operators -/

section RotationsAndOperators

variable {F T C M P : Type*}

/-- A nonempty route-continuous flight sequence starting and ending at `inst.hub` (such as a
single hub rotation or a concatenation of consecutive hub rotations, `4_local_search.tex`,
line 102). -/
def IsHubRoundTrip (inst : RecoveryInstance F T C M P) (rot : List F) : Prop :=
  ∃ hne : rot ≠ [],
    (inst.flight (rot.head hne)).orig = inst.hub ∧
    (inst.flight (rot.getLast hne)).dest = inst.hub ∧
    ChainRel (fun f₁ f₂ ↦ (inst.flight f₁).dest = (inst.flight f₂).orig) rot

/-- A single hub rotation (`4_local_search.tex`, line 81): a nonempty flight sequence starting at
`inst.hub`, ending at `inst.hub`, route-continuous along consecutive legs, and never returning to
`inst.hub` at any intermediate arrival. -/
def IsHubRotation (inst : RecoveryInstance F T C M P) (rot : List F) : Prop :=
  IsHubRoundTrip inst rot ∧
    ∀ (l₁ : List F) (f : F) (l₂ : List F),
      rot = l₁ ++ f :: l₂ → l₂ ≠ [] → (inst.flight f).dest ≠ inst.hub

lemma IsHubRotation.toRoundTrip {inst : RecoveryInstance F T C M P} {rot : List F}
    (h : IsHubRotation inst rot) : IsHubRoundTrip inst rot := h.1

/-- Concatenating two consecutive hub round trips yields a hub round trip (`4_local_search.tex`,
line 102: extending selected rotations by adding their next rotations). -/
theorem IsHubRoundTrip.append {inst : RecoveryInstance F T C M P} {rot₁ rot₂ : List F}
    (h₁ : IsHubRoundTrip inst rot₁) (h₂ : IsHubRoundTrip inst rot₂) :
    IsHubRoundTrip inst (rot₁ ++ rot₂) := by
  obtain ⟨hne₁, horig₁, hdest₁, hchain₁⟩ := h₁
  obtain ⟨hne₂, horig₂, hdest₂, hchain₂⟩ := h₂
  have hne : rot₁ ++ rot₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hne₁ _
  refine ⟨hne, ?_, ?_, ?_⟩
  · rw [List.head_append_of_ne_nil hne₁]; exact horig₁
  · rw [List.getLast_append_of_ne_nil _ hne₂]; exact hdest₂
  · rw [chainRel_append_of_ne_nil _ rot₁ rot₂ hne₂]
    refine ⟨hchain₁, hchain₂, fun _ ↦ ?_⟩
    rw [hdest₁, horig₂]

/-- A rotation is reassignable (`4_local_search.tex`, lines 86–88) when none of its flights is
already underway. -/
def IsReassignableRotation (inst : RecoveryInstance F T C M P) (rot : List F) : Prop :=
  ∀ f ∈ rot, (inst.flight f).underway = false

private lemma chainRel_map_inl_iff {inst : RecoveryInstance F T C M P} (rot : List F) :
    ChainRel (fun u v ↦ taskDest inst u = taskOrig inst v) (rot.map Sum.inl) ↔
      ChainRel (fun f₁ f₂ ↦ (inst.flight f₁).dest = (inst.flight f₂).orig) rot := by
  induction rot with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      simp only [List.map_cons, chainRel_cons_cons, taskDest_inl, taskOrig_inl]
      exact and_congr_right fun _ ↦ ih

private lemma chainRel_splice_middle {α : Type*} (R : α → α → Prop)
    {pre mid₁ mid₂ post : List α}
    (h₁ : mid₁ ≠ []) (h₂ : mid₂ ≠ [])
    (hhead : mid₁.head h₁ = mid₂.head h₂)
    (hlast : mid₁.getLast h₁ = mid₂.getLast h₂)
    (hChainOld : ChainRel R (pre ++ mid₁ ++ post))
    (hChainMid : ChainRel R mid₂) :
    ChainRel R (pre ++ mid₂ ++ post) := by
  have h12 : ChainRel R (pre ++ (mid₁ ++ post)) := by simpa [List.append_assoc] using hChainOld
  have hne1 : mid₁ ++ post ≠ [] := List.append_ne_nil_of_left_ne_nil h₁ _
  rw [chainRel_append_of_ne_nil R pre (mid₁ ++ post) hne1] at h12
  rcases h12 with ⟨hPre, hMidPost, hLinkPre⟩
  have hMidPost' : ChainRel R mid₁ ∧ ChainRel R post ∧
      (∀ hp : post ≠ [], R (mid₁.getLast h₁) (post.head hp)) := by
    by_cases hp : post = []
    · subst hp; exact ⟨by simpa using hMidPost, trivial, fun h ↦ (h rfl).elim⟩
    · rw [chainRel_append_of_ne_nil R mid₁ post hp] at hMidPost
      exact ⟨hMidPost.1, hMidPost.2.1, fun _ ↦ hMidPost.2.2 h₁⟩
  have hne2 : mid₂ ++ post ≠ [] := List.append_ne_nil_of_left_ne_nil h₂ _
  have h22 : ChainRel R (pre ++ (mid₂ ++ post)) := by
    rw [chainRel_append_of_ne_nil R pre (mid₂ ++ post) hne2]
    refine ⟨hPre, ?_, fun hpre ↦ ?_⟩
    · by_cases hp : post = []
      · subst hp; simp [hChainMid]
      · rw [chainRel_append_of_ne_nil R mid₂ post hp]
        refine ⟨hChainMid, hMidPost'.2.1, fun _ ↦ ?_⟩
        rw [← hlast]
        exact hMidPost'.2.2 hp
    · have hh := hLinkPre hpre
      rw [List.head_append_of_ne_nil h₁] at hh
      rw [List.head_append_of_ne_nil h₂, ← hhead]
      exact hh
  simpa [List.append_assoc] using h22

/-- General airport-continuity and boundary-matching invariance when replacing a contiguous
task block `mid₁` by `mid₂` having matching start/end airports and internal route continuity. -/
theorem tailSeq_splice_preserves_location
    (inst : RecoveryInstance F T C M P) (r : T)
    {pre mid₁ mid₂ post : List (F ⊕ M)}
    (h₁ : mid₁ ≠ []) (h₂ : mid₂ ≠ [])
    (horig : taskOrig inst (mid₁.head h₁) = taskOrig inst (mid₂.head h₂))
    (hdest : taskDest inst (mid₁.getLast h₁) = taskDest inst (mid₂.getLast h₂))
    (hChainMid : ChainRel (fun u v ↦ taskDest inst u = taskOrig inst v) mid₂)
    (hLocOld :
      ChainRel (fun u v ↦ taskDest inst u = taskOrig inst v) (pre ++ mid₁ ++ post) ∧
      match pre ++ mid₁ ++ post with
      | [] => (inst.tail r).initStartAirport = (inst.tail r).initEndAirport
      | x :: xs =>
        taskOrig inst x = (inst.tail r).initStartAirport ∧
          taskDest inst ((x :: xs).getLast (List.cons_ne_nil _ _)) =
            (inst.tail r).initEndAirport) :
    ChainRel (fun u v ↦ taskDest inst u = taskOrig inst v) (pre ++ mid₂ ++ post) ∧
    match pre ++ mid₂ ++ post with
    | [] => (inst.tail r).initStartAirport = (inst.tail r).initEndAirport
    | x :: xs =>
      taskOrig inst x = (inst.tail r).initStartAirport ∧
        taskDest inst ((x :: xs).getLast (List.cons_ne_nil _ _)) =
          (inst.tail r).initEndAirport := by
  rcases hLocOld with ⟨hChainOld, hBoundOld⟩
  refine ⟨?_, ?_⟩
  · have h12 : ChainRel (fun u v ↦ taskDest inst u = taskOrig inst v) (pre ++ (mid₁ ++ post)) := by
      simpa [List.append_assoc] using hChainOld
    have hne1 : mid₁ ++ post ≠ [] := List.append_ne_nil_of_left_ne_nil h₁ _
    rw [chainRel_append_of_ne_nil _ pre (mid₁ ++ post) hne1] at h12
    rcases h12 with ⟨hPre, hMidPost, hLinkPre⟩
    have hPostPart : ChainRel (fun u v ↦ taskDest inst u = taskOrig inst v) post ∧
        (∀ hp : post ≠ [], taskDest inst (mid₁.getLast h₁) = taskOrig inst (post.head hp)) := by
      by_cases hp : post = []
      · subst hp; simp at hMidPost; exact ⟨trivial, fun h ↦ (h rfl).elim⟩
      · rw [chainRel_append_of_ne_nil _ mid₁ post hp] at hMidPost
        exact ⟨hMidPost.2.1, fun _ ↦ hMidPost.2.2 h₁⟩
    have hne2 : mid₂ ++ post ≠ [] := List.append_ne_nil_of_left_ne_nil h₂ _
    have h22 : ChainRel (fun u v ↦ taskDest inst u = taskOrig inst v) (pre ++ (mid₂ ++ post)) := by
      rw [chainRel_append_of_ne_nil _ pre (mid₂ ++ post) hne2]
      refine ⟨hPre, ?_, fun hpre ↦ ?_⟩
      · by_cases hp : post = []
        · subst hp; simp [hChainMid]
        · rw [chainRel_append_of_ne_nil _ mid₂ post hp]
          refine ⟨hChainMid, hPostPart.1, fun _ ↦ ?_⟩
          rw [← hdest]; exact hPostPart.2 hp
      · have hh := hLinkPre hpre
        rw [List.head_append_of_ne_nil h₁] at hh
        rw [List.head_append_of_ne_nil h₂, ← horig]
        exact hh
    simpa [List.append_assoc] using h22
  · have hne1 : pre ++ mid₁ ++ post ≠ [] := by
      rw [List.append_assoc]
      exact List.append_ne_nil_of_right_ne_nil _ (List.append_ne_nil_of_left_ne_nil h₁ _)
    have hne2 : pre ++ mid₂ ++ post ≠ [] := by
      rw [List.append_assoc]
      exact List.append_ne_nil_of_right_ne_nil _ (List.append_ne_nil_of_left_ne_nil h₂ _)
    cases hL1 : pre ++ mid₁ ++ post with
    | nil => exact (hne1 hL1).elim
    | cons x₁ xs₁ =>
      cases hL2 : pre ++ mid₂ ++ post with
      | nil => exact (hne2 hL2).elim
      | cons x₂ xs₂ =>
        rw [hL1] at hBoundOld
        have hx1 : x₁ = (pre ++ mid₁ ++ post).head hne1 := by simp [hL1]
        have hx2 : x₂ = (pre ++ mid₂ ++ post).head hne2 := by simp [hL2]
        have hl1 : (x₁ :: xs₁).getLast (List.cons_ne_nil _ _) =
            (pre ++ mid₁ ++ post).getLast hne1 := by simp [List.getLast_eq_getElem, hL1]
        have hl2 : (x₂ :: xs₂).getLast (List.cons_ne_nil _ _) =
            (pre ++ mid₂ ++ post).getLast hne2 := by simp [List.getLast_eq_getElem, hL2]
        refine ⟨?_, ?_⟩
        · rw [hx2, ← hBoundOld.1, hx1]
          cases pre with
          | nil =>
            simp only [List.nil_append]
            rw [List.head_append_of_ne_nil h₁, List.head_append_of_ne_nil h₂]
            exact horig.symm
          | cons p ps => simp
        · rw [hl2, ← hBoundOld.2, hl1]
          cases post with
          | nil =>
            simp only [List.append_nil]
            rw [List.getLast_append_of_ne_nil _ h₁, List.getLast_append_of_ne_nil _ h₂]
            exact hdest.symm
          | cons q qs =>
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil q qs),
              List.getLast_append_of_ne_nil _ (List.cons_ne_nil q qs)]

/-- `SwapTail` neighbour transformation (`4_local_search.tex`, lines 83–93): swaps contiguous
flight rotations `rot₁` on tail `r₁` and `rot₂` on tail `r₂` while leaving crew assignments and
delays unchanged. -/
noncomputable def swapTailRotations [DecidableEq T]
    (sched : RecoverySchedule F T C M P) (r₁ r₂ : T)
    (pre₁ post₁ pre₂ post₂ : List (F ⊕ M)) (rot₁ rot₂ : List F) :
    RecoverySchedule F T C M P := by
  classical
  exact
    { cancelled := sched.cancelled
      delay := sched.delay
      tailOf := fun f ↦
        if f ∈ rot₁ then some r₂ else if f ∈ rot₂ then some r₁ else sched.tailOf f
      crewOf := sched.crewOf
      brokenConn := sched.brokenConn
      tailSeq := fun r ↦
        if r = r₁ then pre₁ ++ rot₂.map Sum.inl ++ post₁
        else if r = r₂ then pre₂ ++ rot₁.map Sum.inl ++ post₂
        else sched.tailSeq r
      crewDuties := sched.crewDuties }

/-- `SwapTail` on hub round trips `rot₁` and `rot₂` preserves `TailLocationConsistent` (`(C7)`),
even if the swap creates new overlap violations (`4_local_search.tex`, lines 80–81, 100). -/
theorem swapTailRotations_preserves_tailLocation [DecidableEq T]
    (inst : RecoveryInstance F T C M P) (sched : RecoverySchedule F T C M P)
    {r₁ r₂ : T} (hr : r₁ ≠ r₂)
    {pre₁ post₁ pre₂ post₂ : List (F ⊕ M)} {rot₁ rot₂ : List F}
    (hSeq₁ : sched.tailSeq r₁ = pre₁ ++ rot₁.map Sum.inl ++ post₁)
    (hSeq₂ : sched.tailSeq r₂ = pre₂ ++ rot₂.map Sum.inl ++ post₂)
    (hRot₁ : IsHubRoundTrip inst rot₁) (hRot₂ : IsHubRoundTrip inst rot₂)
    (hLoc : TailLocationConsistent inst sched) :
    TailLocationConsistent inst
      (swapTailRotations sched r₁ r₂ pre₁ post₁ pre₂ post₂ rot₁ rot₂) := by
  classical
  obtain ⟨hne₁, horig₁, hdest₁, hchain₁⟩ := hRot₁
  obtain ⟨hne₂, horig₂, hdest₂, hchain₂⟩ := hRot₂
  have hm₁ : rot₁.map (Sum.inl : F → F ⊕ M) ≠ [] := by cases rot₁ <;> simp at hne₁ ⊢
  have hm₂ : rot₂.map (Sum.inl : F → F ⊕ M) ≠ [] := by cases rot₂ <;> simp at hne₂ ⊢
  have horigEq :
      taskOrig inst ((rot₁.map Sum.inl).head hm₁) =
        taskOrig inst ((rot₂.map Sum.inl).head hm₂) := by
    rw [List.head_map, List.head_map]; simp [horig₁, horig₂]
  have hdestEq :
      taskDest inst ((rot₁.map Sum.inl).getLast hm₁) =
        taskDest inst ((rot₂.map Sum.inl).getLast hm₂) := by
    rw [List.getLast_map, List.getLast_map]; simp [hdest₁, hdest₂]
  rw [tailLocationConsistent_def] at hLoc ⊢
  intro r
  simp only [swapTailRotations]
  by_cases hr1 : r = r₁
  · subst hr1
    simp only [↓reduceIte]
    have hL1 := hLoc r
    rw [hSeq₁] at hL1
    exact tailSeq_splice_preserves_location inst r hm₁ hm₂ horigEq hdestEq
      ((chainRel_map_inl_iff rot₂).mpr hchain₂) hL1
  · by_cases hr2 : r = r₂
    · subst hr2
      simp only [hr1, ↓reduceIte]
      have hL2 := hLoc r
      rw [hSeq₂] at hL2
      exact tailSeq_splice_preserves_location inst r hm₂ hm₁ horigEq.symm hdestEq.symm
        ((chainRel_map_inl_iff rot₁).mpr hchain₁) hL2
    · simp only [hr1, hr2, ↓reduceIte]
      exact hLoc r

/-- `SwapBoth` neighbour transformation (`4_local_search.tex`, lines 121–125): swaps contiguous
flight rotations `rot₁` (performed by `(r₁, crew₁)`) and `rot₂` (performed by `(r₂, crew₂)`)
together with their cockpit crew assignments, enabling cross-aircraft-type swaps. -/
noncomputable def swapBothRotations [DecidableEq T]
    (sched : RecoverySchedule F T C M P) (r₁ r₂ : T) (crew₁ crew₂ : Finset C)
    (pre₁ post₁ pre₂ post₂ : List (F ⊕ M)) (rot₁ rot₂ : List F)
    (newCrewDuties : C → List (List F)) : RecoverySchedule F T C M P := by
  classical
  exact
    { cancelled := sched.cancelled
      delay := sched.delay
      tailOf := fun f ↦
        if f ∈ rot₁ then some r₂ else if f ∈ rot₂ then some r₁ else sched.tailOf f
      crewOf := fun f ↦
        if f ∈ rot₁ then crew₂ else if f ∈ rot₂ then crew₁ else sched.crewOf f
      brokenConn := sched.brokenConn
      tailSeq := fun r ↦
        if r = r₁ then pre₁ ++ rot₂.map Sum.inl ++ post₁
        else if r = r₂ then pre₂ ++ rot₁.map Sum.inl ++ post₂
        else sched.tailSeq r
      crewDuties := newCrewDuties }

/-- `SwapBoth` on hub round trips preserves `TailLocationConsistent` (`(C7)`) AND preserves
`CrewCertified` (`(C3)`) even when `r₁` and `r₂` have different aircraft types
(`4_local_search.tex`, lines 123–124). -/
theorem swapBothRotations_preserves_location_and_certified [DecidableEq T]
    (inst : RecoveryInstance F T C M P) (sched : RecoverySchedule F T C M P)
    {r₁ r₂ : T} (hr : r₁ ≠ r₂) {crew₁ crew₂ : Finset C}
    {pre₁ post₁ pre₂ post₂ : List (F ⊕ M)} {rot₁ rot₂ : List F}
    {newCrewDuties : C → List (List F)}
    (hSeq₁ : sched.tailSeq r₁ = pre₁ ++ rot₁.map Sum.inl ++ post₁)
    (hSeq₂ : sched.tailSeq r₂ = pre₂ ++ rot₂.map Sum.inl ++ post₂)
    (hRot₁ : IsHubRoundTrip inst rot₁) (hRot₂ : IsHubRoundTrip inst rot₂)
    (hCert₁ : ∀ c ∈ crew₁, (inst.tail r₁).tailType ∈ (inst.crew c).certifiedTypes)
    (hCert₂ : ∀ c ∈ crew₂, (inst.tail r₂).tailType ∈ (inst.crew c).certifiedTypes)
    (hLoc : TailLocationConsistent inst sched)
    (hCertOld : CrewCertified inst sched) :
    TailLocationConsistent inst
        (swapBothRotations sched r₁ r₂ crew₁ crew₂ pre₁ post₁ pre₂ post₂ rot₁ rot₂
          newCrewDuties) ∧
      CrewCertified inst
        (swapBothRotations sched r₁ r₂ crew₁ crew₂ pre₁ post₁ pre₂ post₂ rot₁ rot₂
          newCrewDuties) := by
  classical
  refine ⟨?_, ?_⟩
  · have h := swapTailRotations_preserves_tailLocation inst sched hr hSeq₁ hSeq₂ hRot₁ hRot₂ hLoc
    simpa [swapTailRotations, swapBothRotations, tailLocationConsistent_def] using h
  · rw [crewCertified_def] at hCertOld ⊢
    intro f r c hr_f hc_f
    simp only [swapBothRotations] at hr_f hc_f
    by_cases hf1 : f ∈ rot₁
    · simp only [hf1, ↓reduceIte, Option.some.injEq] at hr_f hc_f
      subst hr_f
      exact hCert₂ c hc_f
    · have hf1' : f ∉ rot₁ := hf1
      by_cases hf2 : f ∈ rot₂
      · simp only [hf1', hf2, ↓reduceIte, Option.some.injEq] at hr_f hc_f
        subst hr_f
        exact hCert₁ c hc_f
      · simp only [hf1', hf2, ↓reduceIte] at hr_f hc_f
        exact hCertOld f r c hr_f hc_f

/-- `MoveTail` neighbour transformation (`4_local_search.tex`, lines 127–135): removes hub rotation
`rot` from tail `r₁` (`pre₁ ++ rot.map Sum.inl ++ post₁`) and inserts it into tail `r₂`
(`pre₂ ++ post₂ ↦ pre₂ ++ rot.map Sum.inl ++ post₂`). -/
noncomputable def moveTailRotation [DecidableEq T]
    (sched : RecoverySchedule F T C M P) (r₁ r₂ : T)
    (pre₁ post₁ pre₂ post₂ : List (F ⊕ M)) (rot : List F) :
    RecoverySchedule F T C M P := by
  classical
  exact
    { cancelled := sched.cancelled
      delay := sched.delay
      tailOf := fun f ↦ if f ∈ rot then some r₂ else sched.tailOf f
      crewOf := sched.crewOf
      brokenConn := sched.brokenConn
      tailSeq := fun r ↦
        if r = r₁ then pre₁ ++ post₁
        else if r = r₂ then pre₂ ++ rot.map Sum.inl ++ post₂
        else sched.tailSeq r
      crewDuties := sched.crewDuties }

private lemma list_getLast_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : l₁.getLast h₁ = l₂.getLast h₂ := by
  subst h; rfl

private lemma list_cons_head_tail {α : Type*} (l : List α) (h : l ≠ []) :
    l.head h :: l.tail = l := by
  cases l <;> simp at h ⊢

private lemma list_getLast_cons_append {α : Type*} (p : α) (ps ys : List α) (hy : ys ≠ [])
    (h : p :: (ps ++ ys) ≠ []) :
    (p :: (ps ++ ys)).getLast h = ys.getLast hy :=
  (list_getLast_eq_of_eq (rfl : p :: (ps ++ ys) = (p :: ps) ++ ys) h
    (List.append_ne_nil_of_right_ne_nil (p :: ps) hy)).trans
    (List.getLast_append_of_ne_nil (l := p :: ps) _ hy)

private lemma list_getLast_cons_append_append {α : Type*} (p : α) (ps mid ys : List α)
    (hy : ys ≠ []) (h : p :: (ps ++ mid ++ ys) ≠ []) :
    (p :: (ps ++ mid ++ ys)).getLast h = ys.getLast hy :=
  (list_getLast_eq_of_eq
    (show p :: (ps ++ mid ++ ys) = ((p :: ps) ++ mid) ++ ys by simp [List.append_assoc]) h
    (List.append_ne_nil_of_right_ne_nil _ hy)).trans
    (List.getLast_append_of_ne_nil _ hy)

/-- `MoveTail` preserves `TailLocationConsistent` (`(C7)`) when `rot` is a hub round trip
inserted at a hub boundary of `r₂` (`4_local_search.tex`, lines 127–135). -/
theorem moveTailRotation_preserves_tailLocation [DecidableEq T]
    (inst : RecoveryInstance F T C M P) (sched : RecoverySchedule F T C M P)
    {r₁ r₂ : T} (hr : r₁ ≠ r₂)
    {pre₁ post₁ pre₂ post₂ : List (F ⊕ M)} {rot : List F}
    (hSeq₁ : sched.tailSeq r₁ = pre₁ ++ rot.map Sum.inl ++ post₁)
    (hSeq₂ : sched.tailSeq r₂ = pre₂ ++ post₂)
    (hRot : IsHubRoundTrip inst rot)
    (hInsStart : match pre₂ with
      | [] => (inst.tail r₂).initStartAirport = inst.hub
      | p :: ps => taskDest inst ((p :: ps).getLast (List.cons_ne_nil _ _)) = inst.hub)
    (hLoc : TailLocationConsistent inst sched) :
    TailLocationConsistent inst (moveTailRotation sched r₁ r₂ pre₁ post₁ pre₂ post₂ rot) := by
  classical
  obtain ⟨hne, horig, hdest, hchain⟩ := hRot
  have hm : rot.map (Sum.inl : F → F ⊕ M) ≠ [] := by cases rot <;> simp at hne ⊢
  rw [tailLocationConsistent_def] at hLoc ⊢
  intro r
  simp only [moveTailRotation]
  by_cases hr1 : r = r₁
  · subst hr1
    simp only [↓reduceIte]
    have hL1 := hLoc r
    rw [hSeq₁] at hL1
    rcases hL1 with ⟨hChain1, hBound1⟩
    have h12 : ChainRel (fun u v ↦ taskDest inst u = taskOrig inst v)
        (pre₁ ++ (rot.map Sum.inl ++ post₁)) := by simpa [List.append_assoc] using hChain1
    have hneRotPost : rot.map Sum.inl ++ post₁ ≠ [] := List.append_ne_nil_of_left_ne_nil hm _
    rw [chainRel_append_of_ne_nil _ pre₁ (rot.map Sum.inl ++ post₁) hneRotPost] at h12
    rcases h12 with ⟨hPre1, hRotPost, hLinkPre1⟩
    have hPost1 : ChainRel (fun u v ↦ taskDest inst u = taskOrig inst v) post₁ ∧
        (∀ hp : post₁ ≠ [], taskDest inst ((rot.map Sum.inl).getLast hm) =
          taskOrig inst (post₁.head hp)) := by
      by_cases hp : post₁ = []
      · subst hp; simp at hRotPost; exact ⟨trivial, fun h ↦ (h rfl).elim⟩
      · rw [chainRel_append_of_ne_nil _ (rot.map Sum.inl) post₁ hp] at hRotPost
        exact ⟨hRotPost.2.1, fun _ ↦ hRotPost.2.2 hm⟩
    refine ⟨?_, ?_⟩
    · by_cases hp : post₁ = []
      · subst hp; simpa using hPre1
      · rw [chainRel_append_of_ne_nil _ pre₁ post₁ hp]
        refine ⟨hPre1, hPost1.1, fun hpre ↦ ?_⟩
        have h1 := hLinkPre1 hpre
        rw [List.head_append_of_ne_nil hm, List.head_map] at h1
        have h2 := hPost1.2 hp
        rw [List.getLast_map] at h2
        simp only [taskDest_inl, taskOrig_inl] at h1 h2
        rw [h1, horig, ← hdest, h2]
    · cases pre₁ with
      | nil =>
        simp only [List.nil_append] at hBound1 ⊢
        cases post₁ with
        | nil =>
          simp only [List.append_nil] at hBound1
          have hcons := (list_cons_head_tail (rot.map (Sum.inl : F → F ⊕ M)) hm).symm
          rw [hcons] at hBound1
          have hml := list_getLast_eq_of_eq hcons.symm (List.cons_ne_nil _ _) hm
          rw [← hBound1.1, ← hBound1.2, hml, List.head_map, List.getLast_map]
          simp only [taskOrig_inl, taskDest_inl, horig, hdest]
        | cons q qs =>
          have hcons : rot.map Sum.inl ++ (q :: qs) =
              (rot.map (Sum.inl : F → F ⊕ M)).head hm :: ((rot.map Sum.inl).tail ++ (q :: qs)) := by
            rw [← List.cons_append, list_cons_head_tail]
          rw [hcons] at hBound1
          dsimp only at hBound1 ⊢
          have hlastEq : ((rot.map (Sum.inl : F → F ⊕ M)).head hm ::
              ((rot.map Sum.inl).tail ++ (q :: qs))).getLast (List.cons_ne_nil _ _) =
              (q :: qs).getLast (List.cons_ne_nil _ _) :=
            (list_getLast_eq_of_eq hcons (List.append_ne_nil_of_left_ne_nil hm _)
              (List.cons_ne_nil _ _)).symm.trans
              (List.getLast_append_of_ne_nil _ (List.cons_ne_nil q qs))
          rw [hlastEq] at hBound1
          refine ⟨?_, hBound1.2⟩
          rw [← hBound1.1, List.head_map]
          have h2 := hPost1.2 (List.cons_ne_nil q qs)
          rw [List.getLast_map, List.head_cons] at h2
          simp only [taskOrig_inl, taskDest_inl] at h2 ⊢
          rw [horig, ← hdest, h2]
      | cons p ps =>
        simp only [List.cons_append] at hBound1 ⊢
        refine ⟨hBound1.1, ?_⟩
        cases post₁ with
        | nil =>
          simp only [List.append_nil] at hBound1 ⊢
          rw [list_getLast_cons_append p ps _ hm] at hBound1
          have hlink := hLinkPre1 (List.cons_ne_nil p ps)
          rw [List.head_append_of_ne_nil hm, List.head_map] at hlink
          rw [List.getLast_map] at hBound1
          simp only [taskOrig_inl, taskDest_inl] at hlink hBound1
          rw [← hBound1.2, hdest, ← horig, ← hlink]
        | cons q qs =>
          rw [list_getLast_cons_append_append p ps _ (q :: qs) (List.cons_ne_nil q qs)] at hBound1
          rw [list_getLast_cons_append p ps (q :: qs) (List.cons_ne_nil q qs)]
          exact hBound1.2
  · by_cases hr2 : r = r₂
    · subst hr2
      simp only [hr1, ↓reduceIte]
      have hL2 := hLoc r
      rw [hSeq₂] at hL2
      rcases hL2 with ⟨hChain2, hBound2⟩
      refine ⟨?_, ?_⟩
      · have hneRotPost : rot.map Sum.inl ++ post₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hm _
        have h22 : ChainRel (fun u v ↦ taskDest inst u = taskOrig inst v)
            (pre₂ ++ (rot.map Sum.inl ++ post₂)) := by
          rw [chainRel_append_of_ne_nil _ pre₂ (rot.map Sum.inl ++ post₂) hneRotPost]
          refine ⟨?_, ?_, fun hpre ↦ ?_⟩
          · by_cases hp : post₂ = []
            · subst hp; simpa using hChain2
            · rw [chainRel_append_of_ne_nil _ pre₂ post₂ hp] at hChain2; exact hChain2.1
          · by_cases hp : post₂ = []
            · subst hp; simp [(chainRel_map_inl_iff rot).mpr hchain]
            · rw [chainRel_append_of_ne_nil _ (rot.map Sum.inl) post₂ hp]
              refine ⟨(chainRel_map_inl_iff rot).mpr hchain, ?_, fun _ ↦ ?_⟩
              · rw [chainRel_append_of_ne_nil _ pre₂ post₂ hp] at hChain2; exact hChain2.2.1
              · rw [List.getLast_map, taskDest_inl, hdest]
                cases pre₂ with
                | nil =>
                  simp only [List.nil_append] at hBound2
                  simp only [hInsStart] at hBound2
                  cases post₂ with
                  | nil => exact (hp rfl).elim
                  | cons q qs => exact hBound2.1.symm
                | cons p ps =>
                  rw [chainRel_append_of_ne_nil _ (p :: ps) post₂ hp] at hChain2
                  have hlk := hChain2.2.2 (List.cons_ne_nil p ps)
                  simp only [hInsStart] at hlk
                  exact hlk
          · rw [List.head_append_of_ne_nil hm, List.head_map, taskOrig_inl, horig]
            cases pre₂ with
            | nil => exact (hpre rfl).elim
            | cons p ps => simpa using hInsStart
        simpa [List.append_assoc] using h22
      · cases pre₂ with
        | nil =>
          simp only [List.nil_append] at hBound2 ⊢
          have hcons : rot.map Sum.inl ++ post₂ =
              (rot.map (Sum.inl : F → F ⊕ M)).head hm :: ((rot.map Sum.inl).tail ++ post₂) := by
            rw [← List.cons_append, list_cons_head_tail]
          rw [hcons]
          refine ⟨?_, ?_⟩
          · rw [List.head_map, taskOrig_inl, horig]
            simp only at hInsStart
            exact hInsStart.symm
          · cases post₂ with
            | nil =>
              have hgl : ((rot.map (Sum.inl : F → F ⊕ M)).head hm ::
                  ((rot.map Sum.inl).tail ++ [])).getLast (List.cons_ne_nil _ _) =
                  (rot.map Sum.inl).getLast hm :=
                (list_getLast_eq_of_eq hcons (List.append_ne_nil_of_left_ne_nil hm _)
                  (List.cons_ne_nil _ _)).symm.trans (by simp)
              rw [hgl, List.getLast_map, taskDest_inl, hdest]
              simp only at hInsStart
              rw [← hBound2, hInsStart]
            | cons q qs =>
              have hgl : ((rot.map (Sum.inl : F → F ⊕ M)).head hm ::
                  ((rot.map Sum.inl).tail ++ (q :: qs))).getLast (List.cons_ne_nil _ _) =
                  (q :: qs).getLast (List.cons_ne_nil _ _) :=
                (list_getLast_eq_of_eq hcons (List.append_ne_nil_of_left_ne_nil hm _)
                  (List.cons_ne_nil _ _)).symm.trans
                  (List.getLast_append_of_ne_nil _ (List.cons_ne_nil q qs))
              rw [hgl]
              exact hBound2.2
        | cons p ps =>
          simp only [List.cons_append] at hBound2 ⊢
          refine ⟨hBound2.1, ?_⟩
          cases post₂ with
          | nil =>
            simp only [List.append_nil] at hBound2 ⊢
            rw [list_getLast_cons_append p ps _ hm, List.getLast_map, taskDest_inl, hdest]
            simp only at hInsStart
            rw [← hBound2.2, hInsStart]
          | cons q qs =>
            rw [list_getLast_cons_append p ps (q :: qs) (List.cons_ne_nil q qs)] at hBound2
            rw [list_getLast_cons_append_append p ps _ (q :: qs) (List.cons_ne_nil q qs)]
            exact hBound2.2
    · simp only [hr1, hr2, ↓reduceIte]
      exact hLoc r

end RotationsAndOperators

/-! ### SoftMin Candidate Selection Distribution (`Eq. (2)`) -/

section SoftMinSelection

/-- SoftMin probability of selecting candidate neighbour `c` from candidate set `S` under
cost-difference function `δ` (`4_local_search.tex`, Eq. `\label{eq:softmin_neighbour}`):
$\mathbb{P}(\text{choosing } c) = \frac{e^{-\delta(c)}}{\sum_{c' \in S} e^{-\delta(c')}}$. -/
noncomputable def softMinProb {α : Type*} (S : Finset α) (δ : α → ℝ) (c : α) : ℝ :=
  Real.exp (-δ c) / ∑ c' ∈ S, Real.exp (-δ c')

lemma softMinProb_def {α : Type*} (S : Finset α) (δ : α → ℝ) (c : α) :
    softMinProb S δ c = Real.exp (-δ c) / ∑ c' ∈ S, Real.exp (-δ c') := rfl

private lemma sum_exp_neg_pos {α : Type*} {S : Finset α} (hS : S.Nonempty) (δ : α → ℝ) :
    0 < ∑ c' ∈ S, Real.exp (-δ c') :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS

/-- For any nonempty candidate set `S`, every SoftMin selection probability is strictly positive. -/
theorem softMinProb_pos {α : Type*} {S : Finset α} (hS : S.Nonempty) (δ : α → ℝ) (c : α) :
    0 < softMinProb S δ c :=
  div_pos (Real.exp_pos _) (sum_exp_neg_pos hS δ)

/-- For any candidate `c ∈ S`, `softMinProb S δ c ≤ 1`. -/
theorem softMinProb_le_one {α : Type*} {S : Finset α} (δ : α → ℝ) {c : α} (hc : c ∈ S) :
    softMinProb S δ c ≤ 1 := by
  have hS : S.Nonempty := ⟨c, hc⟩
  rw [softMinProb_def, div_le_one (sum_exp_neg_pos hS δ)]
  exact Finset.single_le_sum (f := fun x ↦ Real.exp (-δ x)) (fun _ _ ↦ (Real.exp_pos _).le) hc

/-- SoftMin probabilities over any nonempty candidate set `S` sum to `1`. -/
theorem sum_softMinProb_eq_one {α : Type*} {S : Finset α} (hS : S.Nonempty) (δ : α → ℝ) :
    ∑ c ∈ S, softMinProb S δ c = 1 := by
  simp only [softMinProb_def, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (sum_exp_neg_pos hS δ).ne'

/-- Better neighbours (smaller cost change `δ`) strictly receive higher SoftMin selection
probability (`4_local_search.tex`, line 238). -/
theorem softMinProb_lt_iff {α : Type*} {S : Finset α} (hS : S.Nonempty) (δ : α → ℝ)
    (c₁ c₂ : α) :
    softMinProb S δ c₁ < softMinProb S δ c₂ ↔ δ c₂ < δ c₁ := by
  rw [softMinProb_def, softMinProb_def, div_lt_div_iff_of_pos_right (sum_exp_neg_pos hS δ),
    Real.exp_lt_exp]
  exact neg_lt_neg_iff

/-- Adding a constant baseline shift `k` to all candidate cost deltas leaves SoftMin probabilities
invariant. -/
theorem softMinProb_shift {α : Type*} (S : Finset α) (δ : α → ℝ) (k : ℝ) (c : α) :
    softMinProb S (fun c' ↦ δ c' + k) c = softMinProb S δ c := by
  rw [softMinProb_def, softMinProb_def]
  have hexp : ∀ x : α, Real.exp (-(δ x + k)) = Real.exp (-δ x) * Real.exp (-k) := fun x ↦ by
    have : -(δ x + k) = -δ x + -k := by ring
    rw [this, Real.exp_add]
  simp_rw [hexp, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos (-k)).ne'

end SoftMinSelection

/-! ### Figure 2 Swap Recovery & Section 5 Naive-vs-Integrated Separation -/

section ConcreteRecoveryAndSeparation

/-- In Figure 2 (`4_local_search.tex`, line 100), swapping only rotation `[KL923, KL924]` (`[1, 2]`)
on `PHABC` (`0`) with `[KL1531, KL1532]` (`[6, 7]`) on `PHRNG` (`1`) resolves the `KL982`–`KL923`
overlap on `PHABC`, while creating a new overlap between `KL1532` (`arr = 620`) and `KL1453`
(`dep = 620`) under turnaround `30`. -/
theorem klmFigure1_singleSwap_creates_new_overlap :
    let sSingle := swapTailRotations klmFigure1DelayedSchedule 0 1
      [Sum.inl 0] [Sum.inl 3, Sum.inl 4] [Sum.inl 5] [] [1, 2] [6, 7]
    TailLocationConsistent klmFigure1Instance sSingle ∧
      tailPairOverlap klmFigure1Instance sSingle 0 (Sum.inl 0) (Sum.inl 6) = 0 ∧
      0 < tailPairOverlap klmFigure1Instance sSingle 0 (Sum.inl 7) (Sum.inl 3) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine swapTailRotations_preserves_tailLocation klmFigure1Instance klmFigure1DelayedSchedule
      (by decide) rfl rfl
      ⟨by decide, by simp, by simp, by simp⟩
      ⟨by decide, by simp, by simp, by simp⟩
      ((locationConsistent_iff _ _).mp
        ((isFeasibleSchedule_def _ _).mp klmFigure1Schedule_isFeasible).2.2.2.2.2.2.2.1).1
  · simp [swapTailRotations, tailPairOverlap_def]
    norm_num
  · simp [swapTailRotations, tailPairOverlap_def]

/-- In Figure 2 (`4_local_search.tex`, lines 102–104), extending the selected rotation on `PHABC`
to `[KL923, KL924, KL1453, KL1454]` (`[1, 2, 3, 4]`) and swapping with `[KL1531, KL1532]`
(`[6, 7]`) on `PHRNG` yields a completely feasible schedule (`IsFeasibleSchedule`) with zero
overlaps. -/
theorem klmFigure1_extendedSwap_isFeasible :
    IsFeasibleSchedule klmFigure1Instance
      (swapTailRotations klmFigure1DelayedSchedule 0 1
        [Sum.inl 0] [] [Sum.inl 5] [] [1, 2, 3, 4] [6, 7]) := by
  let sExt := swapTailRotations klmFigure1DelayedSchedule 0 1
    [Sum.inl 0] [] [Sum.inl 5] [] [1, 2, 3, 4] [6, 7]
  change IsFeasibleSchedule klmFigure1Instance sExt
  rw [isFeasibleSchedule_def]
  have hfin2 : ∀ r : Fin 2, r = 0 ∨ r = 1 := fun r ↦ by fin_cases r <;> simp
  have hfin3 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := fun c ↦ by fin_cases c <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [routeConsistent_def]
    refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
    · rcases hfin2 r with rfl | rfl
      · refine ⟨by decide, fun f ↦ ?_, fun m ↦ m.elim0⟩
        fin_cases f <;> simp [sExt, swapTailRotations]
      · refine ⟨by decide, fun f ↦ ?_, fun m ↦ m.elim0⟩
        fin_cases f <;> simp [sExt, swapTailRotations]
    · rcases hfin3 c with rfl | rfl | rfl
      · refine ⟨by decide, by decide, fun f ↦ ?_⟩
        fin_cases f <;> simp [sExt, swapTailRotations]
      · refine ⟨by decide, by decide, fun f ↦ ?_⟩
        fin_cases f <;> simp [sExt, swapTailRotations]
      · refine ⟨by decide, by decide, fun f ↦ ?_⟩
        fin_cases f <;> simp [sExt, swapTailRotations]
  · rw [noOverlap_iff]
    refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
    · rcases hfin2 r with rfl | rfl <;>
        simp [sExt, swapTailRotations] <;> norm_num
    · rcases hfin3 c with rfl | rfl | rfl
      · have h06 : crewConnMin klmFigure1Instance sExt 0 6 = 30 := by
          rw [crewConnMin_of_same klmFigure1Instance sExt (by simp [sExt, swapTailRotations])]; rfl
        have h67 : crewConnMin klmFigure1Instance sExt 6 7 = 30 := by
          rw [crewConnMin_of_same klmFigure1Instance sExt (by simp [sExt, swapTailRotations])]; rfl
        have hcs0 : (sExt.crewDuties 0).flatten = [0, 6, 7] := by
          simp [sExt, swapTailRotations]
        rw [RecoverySchedule.crewSeq_apply, hcs0, chainRel_cons_cons, chainRel_cons_cons,
          chainRel_singleton, h06, h67]
        simp [sExt, swapTailRotations]; norm_num
      · have h12 : crewConnMin klmFigure1Instance sExt 1 2 = 30 := by
          rw [crewConnMin_of_same klmFigure1Instance sExt (by simp [sExt, swapTailRotations])]; rfl
        have h23 : crewConnMin klmFigure1Instance sExt 2 3 = 30 := by
          rw [crewConnMin_of_same klmFigure1Instance sExt (by simp [sExt, swapTailRotations])]; rfl
        have h34 : crewConnMin klmFigure1Instance sExt 3 4 = 30 := by
          rw [crewConnMin_of_same klmFigure1Instance sExt (by simp [sExt, swapTailRotations])]; rfl
        have hcs1 : (sExt.crewDuties 1).flatten = [1, 2, 3, 4] := by
          simp [sExt, swapTailRotations]
        rw [RecoverySchedule.crewSeq_apply, hcs1, chainRel_cons_cons, chainRel_cons_cons,
          chainRel_cons_cons, chainRel_singleton, h12, h23, h34]
        simp [sExt, swapTailRotations]; norm_num
      · simp [sExt, swapTailRotations]
  · rw [restAndDutyCompliant_def]
    intro c
    rcases hfin3 c with rfl | rfl | rfl
    · refine ⟨?_, by simp [sExt, swapTailRotations]⟩
      simp only [sExt, swapTailRotations, klmFigure1DelayedSchedule_crewDuties,
        klmFigure1Schedule_crewDuties_zero, List.mem_singleton, forall_eq]
      rw [dutySpanValid_iff_of_ne_nil, dutySpanViolation_cons]
      simp; norm_num
    · refine ⟨?_, by simp [sExt, swapTailRotations]⟩
      simp only [sExt, swapTailRotations, klmFigure1DelayedSchedule_crewDuties,
        klmFigure1Schedule_crewDuties_one, List.mem_singleton, forall_eq]
      rw [dutySpanValid_iff_of_ne_nil, dutySpanViolation_cons]
      simp; norm_num
    · refine ⟨?_, by simp [sExt, swapTailRotations]⟩
      simp only [sExt, swapTailRotations, klmFigure1DelayedSchedule_crewDuties,
        klmFigure1Schedule_crewDuties_two, List.mem_singleton, forall_eq]
      rw [dutySpanValid_iff_of_ne_nil, dutySpanViolation_cons]
      simp; norm_num
  · rw [crewCertified_def]
    intro f r c hr hc
    fin_cases f <;> fin_cases r <;> fin_cases c <;>
      simp [sExt, swapTailRotations] at hr hc ⊢
  · rw [aircraftAuthorized_def]
    intro f r hr
    fin_cases f <;> fin_cases r <;>
      simp [sExt, swapTailRotations] at hr ⊢
  · rw [maintenanceFixed_def]
    intro m; exact m.elim0
  · rw [completeAssignment_def]
    intro f
    refine ⟨fun h ↦ by simp [sExt, swapTailRotations] at h, fun _ ↦ ?_⟩
    fin_cases f <;>
      simp [sExt, swapTailRotations] ; norm_num
  · rw [locationConsistent_iff, tailLocationConsistent_def, crewLocationConsistent_def]
    refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
    · rcases hfin2 r with rfl | rfl <;>
        simp [sExt, swapTailRotations]
    · rcases hfin3 c with rfl | rfl | rfl <;>
        simp [sExt, swapTailRotations]
  · rw [paxConnConsistent_def]
    intro p
    simp [sExt, swapTailRotations]; norm_num

/-- Section 5 baseline separation theorem (`5_results.tex`, lines 132–135): on a 2-flight hub
rotation `[0, 1]` with an outstation crew change (`crew 0` on `0 → 1` and `crew 1` on `1 → 0`),
after an initial delay on flight `0`, no assignment-preserving schedule (such as naive delay/cancel
recovery `N_int`) can be feasible because delaying flight `1` violates crew `1`'s duty limit while
cancelling strands crew at the outstation; by contrast, integrated crew/tail reassignment yields a
feasible recovery schedule. -/
theorem exists_disruption_naive_infeasible_localSearch_feasible :
    ∃ (inst : RecoveryInstance (Fin 2) (Fin 2) (Fin 2) (Fin 0) (Fin 0)),
      (∀ (s : RecoverySchedule (Fin 2) (Fin 2) (Fin 2) (Fin 0) (Fin 0)),
        30 ≤ s.delay 0 →
        s.tailOf = (fun f ↦ if s.cancelled f then none else inst.initTailOf f) →
        s.crewOf = (fun f : Fin 2 ↦
          if s.cancelled f then ∅ else if f = 0 then ({0} : Finset (Fin 2)) else {1}) →
        ¬ IsFeasibleSchedule inst s) ∧
      (∃ (sOpt : RecoverySchedule (Fin 2) (Fin 2) (Fin 2) (Fin 0) (Fin 0)),
        30 ≤ sOpt.delay 0 ∧ IsFeasibleSchedule inst sOpt) := by
  let inst : RecoveryInstance (Fin 2) (Fin 2) (Fin 2) (Fin 0) (Fin 0) :=
    { flight := fun f ↦ match f with
        | 0 => ⟨60, 120, 0, 1, 0, 1, false⟩
        | 1 => ⟨150, 210, 1, 0, 0, 1, false⟩
      tail := fun r ↦ match r with
        | 0 => ⟨0, 0, 150, {0, 1}, 0, 0⟩
        | 1 => ⟨0, 1, 150, {0, 1}, 0, 0⟩
      crew := fun c ↦ match c with
        | 0 => ⟨{0}, 0, 0, 1⟩
        | 1 => ⟨{0}, 0, 1, 0⟩
      maint := fun m ↦ m.elim0
      pax := fun p ↦ p.elim0
      hub := 0
      opCost := fun _ _ ↦ 100
      reassignCost := fun _ _ ↦ 0
      cancelCost := fun _ ↦ 1000
      delayCost := fun _ _ ↦ 0
      dMax := 45
      tailTurnMin := fun s ↦ if s = 0 then 60 else 30
      crewSameTailMin := 30
      crewSwitchTailMin := 45
      maxDutyDur := fun _ ↦ 180
      minRestDur := fun _ ↦ 600
      initTailOf := fun _ ↦ some 0 }
  refine ⟨inst, ?_, ?_⟩
  · intro s hd0 htail hcrew hFeas
    rcases (isFeasibleSchedule_def inst s).mp hFeas with
      ⟨hRoute, hOv, _, _, _, _, hAssign, hLoc, _⟩
    by_cases hc0 : s.cancelled 0 = true
    · by_cases hc1 : s.cancelled 1 = true
      · have hseq0 : s.crewSeq 0 = [] := by
          cases hcs : s.crewSeq 0 with
          | nil => rfl
          | cons f fs =>
            have hmem : f ∈ s.crewSeq 0 := by rw [hcs]; exact List.mem_cons_self
            have hf := (((routeConsistent_def inst s).mp hRoute).2 0).2.2 f |>.mp hmem
            fin_cases f <;> simp [hcrew, hc0, hc1] at hf
        have hloc0 := ((locationConsistent_iff inst s).mp hLoc).2 0
        rw [hseq0] at hloc0
        simp [inst] at hloc0
      · have hc1' : s.cancelled 1 = false := Bool.eq_false_iff.mpr hc1
        have hmem1 : Sum.inl 1 ∈ s.tailSeq 0 :=
          (((routeConsistent_def inst s).mp hRoute).1 0).2.1 1 |>.mpr
            ⟨hc1', by simp [htail, hc1', inst]⟩
        have hnot0 : Sum.inl 0 ∉ s.tailSeq 0 := by
          rw [(((routeConsistent_def inst s).mp hRoute).1 0).2.1 0]; simp [hc0]
        have hseq0 : s.tailSeq 0 = [Sum.inl 1] := by
          have hnd := (((routeConsistent_def inst s).mp hRoute).1 0).1
          cases hts : s.tailSeq 0 with
          | nil => rw [hts] at hmem1; simp at hmem1
          | cons u us =>
            rw [hts] at hmem1 hnot0 hnd
            rcases u with f | m
            · fin_cases f
              · exact (hnot0 (by simp)).elim
              · cases us with
                | nil => rfl
                | cons v vs =>
                  rcases v with f' | m'
                  · fin_cases f'
                    · exact (hnot0 (by simp)).elim
                    · simp at hnd
                  · exact m'.elim0
            · exact m.elim0
        have hloc0 := ((locationConsistent_iff inst s).mp hLoc).1 0
        rw [hseq0] at hloc0
        simp [inst] at hloc0
    · have hc0' : s.cancelled 0 = false := Bool.eq_false_iff.mpr hc0
      by_cases hc1 : s.cancelled 1 = true
      · have hmem0 : Sum.inl 0 ∈ s.tailSeq 0 :=
          (((routeConsistent_def inst s).mp hRoute).1 0).2.1 0 |>.mpr
            ⟨hc0', by simp [htail, hc0', inst]⟩
        have hnot1 : Sum.inl 1 ∉ s.tailSeq 0 := by
          rw [(((routeConsistent_def inst s).mp hRoute).1 0).2.1 1]; simp [hc1]
        have hseq0 : s.tailSeq 0 = [Sum.inl 0] := by
          have hnd := (((routeConsistent_def inst s).mp hRoute).1 0).1
          cases hts : s.tailSeq 0 with
          | nil => rw [hts] at hmem0; simp at hmem0
          | cons u us =>
            rw [hts] at hmem0 hnot1 hnd
            rcases u with f | m
            · fin_cases f
              · cases us with
                | nil => rfl
                | cons v vs =>
                  rcases v with f' | m'
                  · fin_cases f'
                    · simp at hnd
                    · exact (hnot1 (by simp)).elim
                  · exact m'.elim0
              · exact (hnot1 (by simp)).elim
            · exact m.elim0
        have hloc0 := ((locationConsistent_iff inst s).mp hLoc).1 0
        rw [hseq0] at hloc0
        simp [inst] at hloc0
      · have hc1' : s.cancelled 1 = false := Bool.eq_false_iff.mpr hc1
        have hmem0 : Sum.inl 0 ∈ s.tailSeq 0 :=
          (((routeConsistent_def inst s).mp hRoute).1 0).2.1 0 |>.mpr
            ⟨hc0', by simp [htail, hc0', inst]⟩
        have hmem1 : Sum.inl 1 ∈ s.tailSeq 0 :=
          (((routeConsistent_def inst s).mp hRoute).1 0).2.1 1 |>.mpr
            ⟨hc1', by simp [htail, hc1', inst]⟩
        have hnd0 := (((routeConsistent_def inst s).mp hRoute).1 0).1
        have hloc0 := ((locationConsistent_iff inst s).mp hLoc).1 0
        have hseq0 : s.tailSeq 0 = [Sum.inl 0, Sum.inl 1] := by
          cases hts : s.tailSeq 0 with
          | nil => rw [hts] at hmem0; simp at hmem0
          | cons u us =>
            rw [hts] at hmem0 hmem1 hnd0 hloc0
            rcases u with f | m
            · fin_cases f
              · cases us with
                | nil => simp at hmem1
                | cons v vs =>
                  rcases v with f' | m'
                  · fin_cases f'
                    · simp at hnd0
                    · cases vs with
                      | nil => rfl
                      | cons w ws =>
                        rcases w with f'' | m''
                        · fin_cases f'' <;> simp at hnd0
                        · exact m''.elim0
                  · exact m'.elim0
              · simp [inst] at hloc0
            · exact m.elim0
        have hnov0 := ((noOverlap_iff inst s).mp hOv).1 0
        rw [hseq0] at hnov0
        simp only [chainRel_cons_cons, chainRel_singleton, and_true, taskEffEnd_inl,
          taskEffStart_inl, RecoverySchedule.effArr_apply, RecoverySchedule.effDep_apply,
          ↓reduceIte, inst] at hnov0
        have hd1Max := (((completeAssignment_def inst s).mp hAssign 1).2 hc1').2.2.2
        simp only [inst] at hd1Max
        linarith
  · let sOpt : RecoverySchedule (Fin 2) (Fin 2) (Fin 2) (Fin 0) (Fin 0) :=
      { cancelled := fun _ ↦ false
        delay := fun _ ↦ 30
        tailOf := fun _ ↦ some 1
        crewOf := fun f ↦ if f = 0 then {0} else {1}
        brokenConn := fun p ↦ p.elim0
        tailSeq := fun r ↦ match r with | 0 => [] | 1 => [Sum.inl 0, Sum.inl 1]
        crewDuties := fun c ↦ match c with | 0 => [[0]] | 1 => [[1]] }
    refine ⟨sOpt, by simp [sOpt], ?_⟩
    rw [isFeasibleSchedule_def]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [routeConsistent_def]
      refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
      · rcases hfin2 r with rfl | rfl <;> refine ⟨by decide, fun f ↦ ?_, fun m ↦ m.elim0⟩ <;>
          fin_cases f <;> simp [sOpt]
      · rcases hfin2 c with rfl | rfl <;> refine ⟨by decide, by decide, fun f ↦ ?_⟩ <;>
          fin_cases f <;> simp [sOpt]
    · rw [noOverlap_iff]
      refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
      · rcases hfin2 r with rfl | rfl
        · simp [sOpt, inst]
        · simp [sOpt, inst]; norm_num
      · rcases hfin2 c with rfl | rfl
        · simp [sOpt]
        · simp [sOpt]
    · rw [restAndDutyCompliant_def]
      intro c
      rcases hfin2 c with rfl | rfl
      · refine ⟨?_, by simp [sOpt]⟩
        simp only [sOpt, List.mem_singleton, forall_eq]
        rw [dutySpanValid_iff_of_ne_nil, dutySpanViolation_cons]
        simp [inst]; norm_num
      · refine ⟨?_, by simp [sOpt]⟩
        simp only [sOpt, List.mem_singleton, forall_eq]
        rw [dutySpanValid_iff_of_ne_nil, dutySpanViolation_cons]
        simp [inst]; norm_num
    · rw [crewCertified_def]
      intro f r c hr hc
      fin_cases f <;> fin_cases r <;> fin_cases c <;> simp [sOpt, inst] at hr hc ⊢
    · rw [aircraftAuthorized_def]
      intro f r hr
      fin_cases f <;> fin_cases r <;> simp [sOpt, inst] at hr ⊢
    · rw [maintenanceFixed_def]; intro m; exact m.elim0
    · rw [completeAssignment_def]
      intro f
      refine ⟨fun h ↦ by simp [sOpt] at h, fun _ ↦ ?_⟩
      fin_cases f <;> simp [sOpt, inst] <;> norm_num
    · rw [locationConsistent_iff, tailLocationConsistent_def, crewLocationConsistent_def]
      refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
      · rcases hfin2 r with rfl | rfl <;> simp [sOpt, inst]
      · rcases hfin2 c with rfl | rfl <;> simp [sOpt, inst]
    · rw [paxConnConsistent_def]; intro p; exact p.elim0

end ConcreteRecoveryAndSeparation

end Papers.arxiv_2505_04274
