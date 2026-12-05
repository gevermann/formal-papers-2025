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

public import Papers.arxiv_2505_04274.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Feasibility Constraints, Penalty Violations, and Schedule Properties (`arXiv:2505.04274`)

Formalization of Constraints `(C1)`–`(C7)` (`\label{constraint:no_overlap}` through
`\label{constraint:teleportation}`), Section 4's linear violation penalties for `(C1)` and `(C2)`,
full schedule feasibility (`IsFeasibleSchedule`), Figure 1 feasibility and disruption overlap
verification, and the Section 3 cost non-monotonicity theorem (`3_problem_description.tex`,
line 78).

## Main declarations

- **Consecutive list combinators**: `ChainRel`, `sumConsec`, `chainRel_append_cons`,
  `chainRel_append_of_ne_nil`, `sumConsec_eq_zero_iff`.
- **Constraint `(C1)` and overlap penalties**: `tailPairOverlap`, `TailNoOverlap`,
  `tailOverlapViolation`, `crewConnMin`, `crewPairOverlap`, `CrewNoOverlap`,
  `crewOverlapViolation`, `NoOverlap`, `totalOverlapViolation`,
  `totalOverlapViolation_eq_zero_iff`.
- **Constraint `(C2)` and duty/rest penalties**: `dutySpanValid`, `dutySpanViolation`,
  `restValid`, `restShortfallViolation`, `RestAndDutyCompliant`, `dutyRestViolation`,
  `dutyRestViolation_eq_zero_iff`.
- **Constraints `(C3)`–`(C7)` and full feasibility**: `CrewCertified`, `AircraftAuthorized`,
  `MaintenanceFixed`, `CompleteAssignment`, `RouteConsistent`, `TailLocationConsistent`,
  `CrewLocationConsistent`, `LocationConsistent`, `PaxConnConsistent`, `IsFeasibleSchedule`.
- **Section 3 theorems and Figure 1/2 witnesses**: `klmFigure1Schedule_isFeasible`,
  `klmFigure1DelayedSchedule_overlap`, `exists_feasible_larger_delay_strictly_cheaper`.

## Source correspondence

- `3_problem_description.tex`: lines 64–117 (`(C1)`–`(C7)`,
  line 78 cost non-monotonicity observation, Figure 1 `\label{fig:example_schedule}`).
- `4_local_search.tex`: lines 11–15 (linear overlap and
  duty/rest penalty relaxation), lines 97–98 (Figure 2 overlap on `KL982`/`KL923`).
-/

@[expose] public section

namespace Papers.arxiv_2505_04274

/-! ### Consecutive List Relations and Violation Sums -/

section ChainHelpers

variable {α : Type*}

/-- Holds when every adjacent pair `(a, b)` in a list satisfies `R a b`. -/
def ChainRel (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => R a b ∧ ChainRel R (b :: rest)

@[simp, grind =]
lemma chainRel_nil (R : α → α → Prop) : ChainRel R [] ↔ True := Iff.rfl

@[simp, grind =]
lemma chainRel_singleton (R : α → α → Prop) (a : α) : ChainRel R [a] ↔ True := Iff.rfl

@[simp, grind =]
lemma chainRel_cons_cons (R : α → α → Prop) (a b : α) (rest : List α) :
    ChainRel R (a :: b :: rest) ↔ R a b ∧ ChainRel R (b :: rest) := Iff.rfl

/-- Splitting `ChainRel R` at an explicit pivot element `a :: rest`. -/
theorem chainRel_append_cons (R : α → α → Prop) (l₁ : List α) (a : α) (rest : List α) :
    ChainRel R (l₁ ++ a :: rest) ↔ ChainRel R (l₁ ++ [a]) ∧ ChainRel R (a :: rest) := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.cons_append, chainRel_cons_cons]
      have hsub := ih
      simp only [List.cons_append] at hsub
      rw [hsub, and_assoc]

/-- Endpoint characterization for `ChainRel R (l ++ [x])`. -/
theorem chainRel_append_singleton (R : α → α → Prop) (l : List α) (x : α) :
    ChainRel R (l ++ [x]) ↔
      ChainRel R l ∧ (∀ (hl : l ≠ []), R (l.getLast hl) x) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      simp only [List.cons_append, chainRel_cons_cons, ne_eq, List.cons_ne_nil, not_false_eq_true,
        List.getLast_cons, forall_true_left] at ih ⊢
      rw [ih, and_assoc]

/-- Endpoint characterization for `ChainRel R (l₁ ++ l₂)` when `l₂` is nonempty. -/
theorem chainRel_append_of_ne_nil (R : α → α → Prop) (l₁ l₂ : List α) (hl₂ : l₂ ≠ []) :
    ChainRel R (l₁ ++ l₂) ↔
      ChainRel R l₁ ∧ ChainRel R l₂ ∧
        (∀ (hl₁ : l₁ ≠ []), R (l₁.getLast hl₁) (l₂.head hl₂)) := by
  cases l₂ with
  | nil => exact (hl₂ rfl).elim
  | cons a rest =>
    rw [chainRel_append_cons, chainRel_append_singleton, List.head_cons]
    tauto

/-- Sum of `g a b` over all consecutive pairs `(a, b)` in a list. -/
def sumConsec (g : α → α → ℝ) : List α → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => g a b + sumConsec g (b :: rest)

@[simp, grind =]
lemma sumConsec_nil (g : α → α → ℝ) : sumConsec g [] = 0 := rfl

@[simp, grind =]
lemma sumConsec_singleton (g : α → α → ℝ) (a : α) : sumConsec g [a] = 0 := rfl

@[simp, grind =]
lemma sumConsec_cons_cons (g : α → α → ℝ) (a b : α) (rest : List α) :
    sumConsec g (a :: b :: rest) = g a b + sumConsec g (b :: rest) := rfl

/-- When every term `g a b` is nonnegative, `sumConsec g l` is nonnegative. -/
theorem sumConsec_nonneg {g : α → α → ℝ} (hg : ∀ a b, 0 ≤ g a b) (l : List α) :
    0 ≤ sumConsec g l := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      rw [sumConsec_cons_cons]
      exact add_nonneg (hg a b) ih

/-- When every term `g a b` is nonnegative, `sumConsec g l = 0` iff `g a b = 0` on every adjacent
pair `(a, b)` in `l`. -/
theorem sumConsec_eq_zero_iff {g : α → α → ℝ} (hg : ∀ a b, 0 ≤ g a b) (l : List α) :
    sumConsec g l = 0 ↔ ChainRel (fun a b ↦ g a b = 0) l := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      rw [sumConsec_cons_cons, chainRel_cons_cons,
        add_eq_zero_iff_of_nonneg (hg a b) (sumConsec_nonneg hg (b :: bs)), ih]

end ChainHelpers

/-! ### Constraint (C1): No Overlap and Linear Overlap Penalty -/

section NoOverlap

variable {F T C M P : Type*}

/-- Turnaround overlap violation between consecutive tail tasks `u` and `v` on tail `r`. -/
def tailPairOverlap (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (r : T) (u v : F ⊕ M) : ℝ :=
  max 0 (taskEffEnd inst sched u + inst.tailTurnMin (inst.tail r).subtype -
    taskEffStart inst sched v)

lemma tailPairOverlap_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (r : T) (u v : F ⊕ M) :
    tailPairOverlap inst sched r u v =
      max 0 (taskEffEnd inst sched u + inst.tailTurnMin (inst.tail r).subtype -
        taskEffStart inst sched v) := rfl

lemma tailPairOverlap_nonneg (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (r : T) (u v : F ⊕ M) :
    0 ≤ tailPairOverlap inst sched r u v :=
  le_max_left 0 _

lemma tailPairOverlap_eq_zero_iff (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (r : T) (u v : F ⊕ M) :
    tailPairOverlap inst sched r u v = 0 ↔
      taskEffEnd inst sched u + inst.tailTurnMin (inst.tail r).subtype ≤
        taskEffStart inst sched v := by
  rw [tailPairOverlap_def, max_eq_left_iff, sub_nonpos]

/-- Tail no-overlap constraint (`\label{constraint:no_overlap}`, tail part): every consecutive pair
of tasks on tail `r` is separated by at least the subtype turnaround time `tailTurnMin`. -/
def TailNoOverlap (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : Prop :=
  ∀ r : T, ChainRel (fun u v ↦
    taskEffEnd inst sched u + inst.tailTurnMin (inst.tail r).subtype ≤
      taskEffStart inst sched v) (sched.tailSeq r)

lemma tailNoOverlap_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    TailNoOverlap inst sched =
      ∀ r : T, ChainRel (fun u v ↦
        taskEffEnd inst sched u + inst.tailTurnMin (inst.tail r).subtype ≤
          taskEffStart inst sched v) (sched.tailSeq r) := rfl

/-- Total linear tail overlap violation (minutes) across all tails `r : T`
(`4_local_search.tex`, lines 13–15). -/
def tailOverlapViolation [Fintype T] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : ℝ :=
  ∑ r : T, sumConsec (tailPairOverlap inst sched r) (sched.tailSeq r)

lemma tailOverlapViolation_def [Fintype T] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    tailOverlapViolation inst sched =
      ∑ r : T, sumConsec (tailPairOverlap inst sched r) (sched.tailSeq r) := rfl

/-- Total tail overlap violation is always nonnegative. -/
theorem tailOverlapViolation_nonneg [Fintype T] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    0 ≤ tailOverlapViolation inst sched :=
  Finset.sum_nonneg fun r _ ↦ sumConsec_nonneg (tailPairOverlap_nonneg inst sched r) _

private lemma chainRel_congr {α : Type*} {R₁ R₂ : α → α → Prop}
    (h : ∀ a b, R₁ a b ↔ R₂ a b) : ∀ l : List α, ChainRel R₁ l ↔ ChainRel R₂ l
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | a :: b :: rest => by
    rw [chainRel_cons_cons, chainRel_cons_cons, h a b, chainRel_congr h (b :: rest)]

/-- Total tail overlap violation is zero if and only if `TailNoOverlap` holds. -/
theorem tailOverlapViolation_eq_zero_iff [Fintype T] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    tailOverlapViolation inst sched = 0 ↔ TailNoOverlap inst sched := by
  rw [tailOverlapViolation_def, Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦
    sumConsec_nonneg (tailPairOverlap_nonneg inst sched r) _), tailNoOverlap_def]
  refine ⟨fun h r ↦ ?_, fun h r _ ↦ ?_⟩
  · have hr := (sumConsec_eq_zero_iff (tailPairOverlap_nonneg inst sched r) _).mp
      (h r (Finset.mem_univ r))
    exact (chainRel_congr (tailPairOverlap_eq_zero_iff inst sched r) _).mp hr
  · exact (sumConsec_eq_zero_iff (tailPairOverlap_nonneg inst sched r) _).mpr
      ((chainRel_congr (tailPairOverlap_eq_zero_iff inst sched r) _).mpr (h r))

/-- Minimum required crew connection time between consecutive flights `f` and `f'`, depending on
whether the crew stays on the same aircraft (`3_problem_description.tex`, lines 89–90). -/
noncomputable def crewConnMin (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (f f' : F) : ℝ :=
  @ite ℝ (sched.tailOf f = sched.tailOf f') (Classical.propDecidable _)
    inst.crewSameTailMin inst.crewSwitchTailMin

lemma crewConnMin_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (f f' : F) :
    crewConnMin inst sched f f' =
      @ite ℝ (sched.tailOf f = sched.tailOf f') (Classical.propDecidable _)
        inst.crewSameTailMin inst.crewSwitchTailMin := rfl

lemma crewConnMin_of_same (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) {f f' : F} (h : sched.tailOf f = sched.tailOf f') :
    crewConnMin inst sched f f' = inst.crewSameTailMin := by
  rw [crewConnMin_def]; split_ifs; rfl

lemma crewConnMin_of_diff (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) {f f' : F} (h : sched.tailOf f ≠ sched.tailOf f') :
    crewConnMin inst sched f f' = inst.crewSwitchTailMin := by
  rw [crewConnMin_def]
  split_ifs with h'
  · exact (h h').elim
  · rfl

/-- Connection overlap violation between consecutive flights `f` and `f'` for crew. -/
noncomputable def crewPairOverlap (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (f f' : F) : ℝ :=
  max 0 (sched.effArr inst f + crewConnMin inst sched f f' - sched.effDep inst f')

lemma crewPairOverlap_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (f f' : F) :
    crewPairOverlap inst sched f f' =
      max 0 (sched.effArr inst f + crewConnMin inst sched f f' - sched.effDep inst f') := rfl

lemma crewPairOverlap_nonneg (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (f f' : F) :
    0 ≤ crewPairOverlap inst sched f f' :=
  le_max_left 0 _

lemma crewPairOverlap_eq_zero_iff (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (f f' : F) :
    crewPairOverlap inst sched f f' = 0 ↔
      sched.effArr inst f + crewConnMin inst sched f f' ≤ sched.effDep inst f' := by
  rw [crewPairOverlap_def, max_eq_left_iff, sub_nonpos]

/-- Crew no-overlap constraint (`\label{constraint:no_overlap}`, crew part). -/
def CrewNoOverlap (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : Prop :=
  ∀ c : C, ChainRel (fun f f' ↦
    sched.effArr inst f + crewConnMin inst sched f f' ≤ sched.effDep inst f') (sched.crewSeq c)

lemma crewNoOverlap_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    CrewNoOverlap inst sched =
      ∀ c : C, ChainRel (fun f f' ↦
        sched.effArr inst f + crewConnMin inst sched f f' ≤ sched.effDep inst f')
          (sched.crewSeq c) := rfl

/-- Total linear crew overlap violation (minutes) across all cockpit crew `c : C`. -/
noncomputable def crewOverlapViolation [Fintype C] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : ℝ :=
  ∑ c : C, sumConsec (crewPairOverlap inst sched) (sched.crewSeq c)

lemma crewOverlapViolation_def [Fintype C] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    crewOverlapViolation inst sched =
      ∑ c : C, sumConsec (crewPairOverlap inst sched) (sched.crewSeq c) := rfl

/-- Total crew overlap violation is always nonnegative. -/
theorem crewOverlapViolation_nonneg [Fintype C] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    0 ≤ crewOverlapViolation inst sched :=
  Finset.sum_nonneg fun _ _ ↦ sumConsec_nonneg (crewPairOverlap_nonneg inst sched) _

/-- Total crew overlap violation is zero if and only if `CrewNoOverlap` holds. -/
theorem crewOverlapViolation_eq_zero_iff [Fintype C] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    crewOverlapViolation inst sched = 0 ↔ CrewNoOverlap inst sched := by
  rw [crewOverlapViolation_def, Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦
    sumConsec_nonneg (crewPairOverlap_nonneg inst sched) _), crewNoOverlap_def]
  refine ⟨fun h c ↦ ?_, fun h c _ ↦ ?_⟩
  · have hc := (sumConsec_eq_zero_iff (crewPairOverlap_nonneg inst sched) _).mp
      (h c (Finset.mem_univ c))
    exact (chainRel_congr (crewPairOverlap_eq_zero_iff inst sched) _).mp hc
  · exact (sumConsec_eq_zero_iff (crewPairOverlap_nonneg inst sched) _).mpr
      ((chainRel_congr (crewPairOverlap_eq_zero_iff inst sched) _).mpr (h c))

/-- Full Constraint `(C1)` No Overlap (`\label{constraint:no_overlap}`): both tail and crew
sequences respect their minimum turnaround/connection times. -/
def NoOverlap (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : Prop :=
  TailNoOverlap inst sched ∧ CrewNoOverlap inst sched

lemma noOverlap_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    NoOverlap inst sched = (TailNoOverlap inst sched ∧ CrewNoOverlap inst sched) := rfl

@[simp, grind =]
lemma noOverlap_iff (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    NoOverlap inst sched ↔ TailNoOverlap inst sched ∧ CrewNoOverlap inst sched := Iff.rfl

/-- Combined linear overlap penalty quantity (in minutes) penalized in Section 4
(`4_local_search.tex`, lines 13–15). -/
noncomputable def totalOverlapViolation [Fintype T] [Fintype C]
    (inst : RecoveryInstance F T C M P) (sched : RecoverySchedule F T C M P) : ℝ :=
  tailOverlapViolation inst sched + crewOverlapViolation inst sched

lemma totalOverlapViolation_def [Fintype T] [Fintype C]
    (inst : RecoveryInstance F T C M P) (sched : RecoverySchedule F T C M P) :
    totalOverlapViolation inst sched =
      tailOverlapViolation inst sched + crewOverlapViolation inst sched := rfl

/-- Combined overlap violation is always nonnegative. -/
theorem totalOverlapViolation_nonneg [Fintype T] [Fintype C]
    (inst : RecoveryInstance F T C M P) (sched : RecoverySchedule F T C M P) :
    0 ≤ totalOverlapViolation inst sched :=
  add_nonneg (tailOverlapViolation_nonneg inst sched) (crewOverlapViolation_nonneg inst sched)

/-- Combined overlap violation vanishes if and only if Constraint `(C1)` holds. -/
theorem totalOverlapViolation_eq_zero_iff [Fintype T] [Fintype C]
    (inst : RecoveryInstance F T C M P) (sched : RecoverySchedule F T C M P) :
    totalOverlapViolation inst sched = 0 ↔ NoOverlap inst sched := by
  rw [totalOverlapViolation_def, add_eq_zero_iff_of_nonneg
    (tailOverlapViolation_nonneg inst sched) (crewOverlapViolation_nonneg inst sched),
    tailOverlapViolation_eq_zero_iff, crewOverlapViolation_eq_zero_iff, noOverlap_iff]

end NoOverlap

/-! ### Constraint (C2): Rest and Duty Regulations -/

section RestAndDuty

variable {F T C M P : Type*}

/-- Excess duration of a single flight duty beyond `inst.maxDutyDur duty.length`
(`4_local_search.tex`, line 14). -/
def dutySpanViolation (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : List F → ℝ
  | [] => 0
  | f₀ :: rest =>
    max 0 ((sched.effArr inst ((f₀ :: rest).getLast (List.cons_ne_nil _ _)) -
      sched.effDep inst f₀) - inst.maxDutyDur (f₀ :: rest).length)

lemma dutySpanViolation_nil (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    dutySpanViolation inst sched [] = 0 := rfl

lemma dutySpanViolation_cons (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (f₀ : F) (rest : List F) :
    dutySpanViolation inst sched (f₀ :: rest) =
      max 0 ((sched.effArr inst ((f₀ :: rest).getLast (List.cons_ne_nil _ _)) -
        sched.effDep inst f₀) - inst.maxDutyDur (f₀ :: rest).length) := rfl

lemma dutySpanViolation_nonneg (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (duty : List F) :
    0 ≤ dutySpanViolation inst sched duty := by
  cases duty with
  | nil => simp [dutySpanViolation_nil]
  | cons f₀ rest => exact le_max_left 0 _

/-- Validity of a single crew duty period: nonempty and total duty span at most
`inst.maxDutyDur duty.length` (`3_problem_description.tex`, lines 93–94). -/
def dutySpanValid (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (duty : List F) : Prop :=
  ∃ h : duty ≠ [],
    sched.effArr inst (duty.getLast h) - sched.effDep inst (duty.head h) ≤
      inst.maxDutyDur duty.length

lemma dutySpanValid_iff_of_ne_nil (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) {f₀ : F} {rest : List F} :
    dutySpanValid inst sched (f₀ :: rest) ↔
      dutySpanViolation inst sched (f₀ :: rest) = 0 := by
  rw [dutySpanValid, dutySpanViolation_cons, max_eq_left_iff, sub_nonpos]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨List.cons_ne_nil f₀ rest, h⟩⟩

/-- Shortfall of the rest period between consecutive duties `d₁` and `d₂` below
`inst.minRestDur d₁.length` (`4_local_search.tex`, line 14). -/
def restShortfallViolation (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : List F → List F → ℝ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: _ =>
    max 0 (inst.minRestDur (a :: as).length -
      (sched.effDep inst b - sched.effArr inst ((a :: as).getLast (List.cons_ne_nil _ _))))

lemma restShortfallViolation_cons_cons (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (a : F) (as : List F) (b : F) (bs : List F) :
    restShortfallViolation inst sched (a :: as) (b :: bs) =
      max 0 (inst.minRestDur (a :: as).length -
        (sched.effDep inst b - sched.effArr inst ((a :: as).getLast (List.cons_ne_nil _ _)))) :=
  rfl

lemma restShortfallViolation_nonneg (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (d₁ d₂ : List F) :
    0 ≤ restShortfallViolation inst sched d₁ d₂ := by
  cases d₁ <;> cases d₂ <;> simp [restShortfallViolation]

/-- Minimum rest period constraint between consecutive crew duties `d₁` and `d₂`
(`3_problem_description.tex`, line 95). -/
def restValid (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) (d₁ d₂ : List F) : Prop :=
  ∀ (h₁ : d₁ ≠ []) (h₂ : d₂ ≠ []),
    sched.effArr inst (d₁.getLast h₁) + inst.minRestDur d₁.length ≤
      sched.effDep inst (d₂.head h₂)

lemma restValid_iff_of_ne_nil (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) {d₁ d₂ : List F} (h₁ : d₁ ≠ []) (h₂ : d₂ ≠ []) :
    restValid inst sched d₁ d₂ ↔ restShortfallViolation inst sched d₁ d₂ = 0 := by
  cases d₁ with
  | nil => exact (h₁ rfl).elim
  | cons a as =>
    cases d₂ with
    | nil => exact (h₂ rfl).elim
    | cons b bs =>
      rw [restShortfallViolation_cons_cons, max_eq_left_iff, sub_nonpos]
      constructor
      · intro h
        have h' := h (List.cons_ne_nil a as) (List.cons_ne_nil b bs)
        rw [List.head_cons] at h'
        linarith
      · intro h _ _
        rw [List.head_cons]
        linarith

/-- Constraint `(C2)` Rest and Duty Regulations (`\label{constraint:rest_and_duty_time}`). -/
def RestAndDutyCompliant (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : Prop :=
  ∀ c : C,
    (∀ d ∈ sched.crewDuties c, dutySpanValid inst sched d) ∧
      ChainRel (restValid inst sched) (sched.crewDuties c)

lemma restAndDutyCompliant_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    RestAndDutyCompliant inst sched =
      ∀ c : C,
        (∀ d ∈ sched.crewDuties c, dutySpanValid inst sched d) ∧
          ChainRel (restValid inst sched) (sched.crewDuties c) := rfl

/-- Total linear duty-span extension and rest-shortfall penalty across all crew
(`4_local_search.tex`, line 14). -/
def dutyRestViolation [Fintype C] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : ℝ :=
  ∑ c : C, (((sched.crewDuties c).map (dutySpanViolation inst sched)).sum +
    sumConsec (restShortfallViolation inst sched) (sched.crewDuties c))

lemma dutyRestViolation_def [Fintype C] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    dutyRestViolation inst sched =
      ∑ c : C, (((sched.crewDuties c).map (dutySpanViolation inst sched)).sum +
        sumConsec (restShortfallViolation inst sched) (sched.crewDuties c)) := rfl

private lemma list_sum_map_nonneg {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (l : List α) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [add_nonneg (hf x) ih]

private lemma list_sum_map_eq_zero_iff {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (l : List α) : (l.map f).sum = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    rw [add_eq_zero_iff_of_nonneg (hf x) (list_sum_map_nonneg hf xs), ih]

private lemma chainRel_restValid_iff_of_nonempty (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    ∀ duties : List (List F), [] ∉ duties →
      (ChainRel (fun d₁ d₂ ↦ restShortfallViolation inst sched d₁ d₂ = 0) duties ↔
        ChainRel (restValid inst sched) duties)
  | [], _ => Iff.rfl
  | [_], _ => Iff.rfl
  | d₁ :: d₂ :: ds, hne => by
    have hd₁ : d₁ ≠ [] := fun h ↦ hne (h ▸ List.mem_cons_self)
    have hd₂ : d₂ ≠ [] := fun h ↦ hne (h ▸ List.mem_cons_of_mem d₁ List.mem_cons_self)
    have hsub : [] ∉ d₂ :: ds := fun h ↦ hne (List.mem_cons_of_mem d₁ h)
    rw [chainRel_cons_cons, chainRel_cons_cons, restValid_iff_of_ne_nil inst sched hd₁ hd₂,
      chainRel_restValid_iff_of_nonempty inst sched (d₂ :: ds) hsub]

/-- Duty and rest violation is always nonnegative. -/
theorem dutyRestViolation_nonneg [Fintype C] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    0 ≤ dutyRestViolation inst sched :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg
    (list_sum_map_nonneg (dutySpanViolation_nonneg inst sched) _)
    (sumConsec_nonneg (restShortfallViolation_nonneg inst sched) _)

/-- For schedules with nonempty duty blocks (`[] ∉ sched.crewDuties c`), `dutyRestViolation`
vanishes if and only if Constraint `(C2)` (`RestAndDutyCompliant`) holds. -/
theorem dutyRestViolation_eq_zero_iff [Fintype C] (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P)
    (hNonempty : ∀ c : C, [] ∉ sched.crewDuties c) :
    dutyRestViolation inst sched = 0 ↔ RestAndDutyCompliant inst sched := by
  rw [dutyRestViolation_def, Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦
    add_nonneg (list_sum_map_nonneg (dutySpanViolation_nonneg inst sched) _)
      (sumConsec_nonneg (restShortfallViolation_nonneg inst sched) _)), restAndDutyCompliant_def]
  refine ⟨fun h c ↦ ?_, fun h c _ ↦ ?_⟩
  · have hc := h c (Finset.mem_univ c)
    rw [add_eq_zero_iff_of_nonneg (list_sum_map_nonneg (dutySpanViolation_nonneg inst sched) _)
      (sumConsec_nonneg (restShortfallViolation_nonneg inst sched) _)] at hc
    have hspans := (list_sum_map_eq_zero_iff (dutySpanViolation_nonneg inst sched) _).mp hc.1
    have hrests := (sumConsec_eq_zero_iff (restShortfallViolation_nonneg inst sched) _).mp hc.2
    refine ⟨fun d hd ↦ ?_,
      (chainRel_restValid_iff_of_nonempty inst sched _ (hNonempty c)).mp hrests⟩
    cases d with
    | nil => exact (hNonempty c hd).elim
    | cons f₀ rest => exact (dutySpanValid_iff_of_ne_nil inst sched).mpr (hspans _ hd)
  · obtain ⟨hduties, hrests⟩ := h c
    rw [add_eq_zero_iff_of_nonneg (list_sum_map_nonneg (dutySpanViolation_nonneg inst sched) _)
      (sumConsec_nonneg (restShortfallViolation_nonneg inst sched) _)]
    refine ⟨(list_sum_map_eq_zero_iff (dutySpanViolation_nonneg inst sched) _).mpr fun d hd ↦ ?_,
      (sumConsec_eq_zero_iff (restShortfallViolation_nonneg inst sched) _).mpr
        ((chainRel_restValid_iff_of_nonempty inst sched _ (hNonempty c)).mpr hrests)⟩
    cases d with
    | nil => exact (hNonempty c hd).elim
    | cons f₀ rest => exact (dutySpanValid_iff_of_ne_nil inst sched).mp (hduties _ hd)

end RestAndDuty

/-! ### Constraints (C3)–(C7), Coherence, and Full Feasibility -/

section ConstraintsC3ToC7

variable {F T C M P : Type*}

/-- Constraint `(C3)` Crew Certification (`\label{constraint:tail_crew_match}`): every cockpit
crew member assigned to an active flight on tail `r` is licensed for `(inst.tail r).tailType`. -/
def CrewCertified (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : Prop :=
  ∀ (f : F) (r : T) (c : C),
    sched.tailOf f = some r → c ∈ sched.crewOf f →
      (inst.tail r).tailType ∈ (inst.crew c).certifiedTypes

lemma crewCertified_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    CrewCertified inst sched =
      ∀ (f : F) (r : T) (c : C),
        sched.tailOf f = some r → c ∈ sched.crewOf f →
          (inst.tail r).tailType ∈ (inst.crew c).certifiedTypes := rfl

/-- Constraint `(C4)` Aircraft Authorization (`\label{constraint:aircraft_flight_match}`): the tail
assigned to flight `f` is authorized for both origin and destination airports of `f`. -/
def AircraftAuthorized (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : Prop :=
  ∀ (f : F) (r : T),
    sched.tailOf f = some r →
      (inst.flight f).orig ∈ (inst.tail r).authorizedAirports ∧
        (inst.flight f).dest ∈ (inst.tail r).authorizedAirports

lemma aircraftAuthorized_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    AircraftAuthorized inst sched =
      ∀ (f : F) (r : T),
        sched.tailOf f = some r →
          (inst.flight f).orig ∈ (inst.tail r).authorizedAirports ∧
            (inst.flight f).dest ∈ (inst.tail r).authorizedAirports := rfl

/-- Constraint `(C5)` Fixed Maintenance (`\label{constraint:maintenance}`): each maintenance task
`m` appears exactly once on its prescribed tail `(inst.maint m).tail` and on no other tail. -/
def MaintenanceFixed (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : Prop :=
  ∀ m : M,
    Sum.inr m ∈ sched.tailSeq (inst.maint m).tail ∧
      (∀ r : T, r ≠ (inst.maint m).tail → Sum.inr m ∉ sched.tailSeq r)

lemma maintenanceFixed_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    MaintenanceFixed inst sched =
      ∀ m : M,
        Sum.inr m ∈ sched.tailSeq (inst.maint m).tail ∧
          (∀ r : T, r ≠ (inst.maint m).tail → Sum.inr m ∉ sched.tailSeq r) := rfl

/-- Constraint `(C6)` Complete Assignment (`\label{constraint:assign_or_cancel}`): each flight `f`
is either cancelled (with no tail, no crew, and zero delay) or assigned a tail, `reqCrew` pilots,
and a valid delay in `[0, dMax]`. -/
def CompleteAssignment (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : Prop :=
  ∀ f : F,
    (sched.cancelled f = true →
      sched.tailOf f = none ∧ sched.crewOf f = ∅ ∧ sched.delay f = 0) ∧
    (sched.cancelled f = false →
      (∃ r : T, sched.tailOf f = some r) ∧
        (sched.crewOf f).card = (inst.flight f).reqCrew ∧
        0 ≤ sched.delay f ∧ sched.delay f ≤ inst.dMax)

lemma completeAssignment_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    CompleteAssignment inst sched =
      ∀ f : F,
        (sched.cancelled f = true →
          sched.tailOf f = none ∧ sched.crewOf f = ∅ ∧ sched.delay f = 0) ∧
        (sched.cancelled f = false →
          (∃ r : T, sched.tailOf f = some r) ∧
            (sched.crewOf f).card = (inst.flight f).reqCrew ∧
            0 ≤ sched.delay f ∧ sched.delay f ≤ inst.dMax) := rfl

/-- Route-assignment consistency between decision maps (`tailOf`, `crewOf`, `cancelled`) and
chronological sequences (`tailSeq`, `crewDuties`). -/
def RouteConsistent (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : Prop :=
  (∀ r : T, (sched.tailSeq r).Nodup ∧
    (∀ f : F, Sum.inl f ∈ sched.tailSeq r ↔ sched.cancelled f = false ∧ sched.tailOf f = some r) ∧
    (∀ m : M, Sum.inr m ∈ sched.tailSeq r ↔ (inst.maint m).tail = r)) ∧
  (∀ c : C, [] ∉ sched.crewDuties c ∧ (sched.crewSeq c).Nodup ∧
    (∀ f : F, f ∈ sched.crewSeq c ↔ sched.cancelled f = false ∧ c ∈ sched.crewOf f))

lemma routeConsistent_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    RouteConsistent inst sched =
      ((∀ r : T, (sched.tailSeq r).Nodup ∧
        (∀ f : F, Sum.inl f ∈ sched.tailSeq r ↔
          sched.cancelled f = false ∧ sched.tailOf f = some r) ∧
        (∀ m : M, Sum.inr m ∈ sched.tailSeq r ↔ (inst.maint m).tail = r)) ∧
      (∀ c : C, [] ∉ sched.crewDuties c ∧ (sched.crewSeq c).Nodup ∧
        (∀ f : F, f ∈ sched.crewSeq c ↔
          sched.cancelled f = false ∧ c ∈ sched.crewOf f))) := rfl

/-- Tail-side Constraint `(C7)` Location (`\label{constraint:teleportation}`): consecutive tasks
match arrival/departure airports, and boundary airports match `initStartAirport` and
`initEndAirport` (no aircraft deadheading). -/
def TailLocationConsistent (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : Prop :=
  ∀ r : T,
    ChainRel (fun u v ↦ taskDest inst u = taskOrig inst v) (sched.tailSeq r) ∧
      match sched.tailSeq r with
      | [] => (inst.tail r).initStartAirport = (inst.tail r).initEndAirport
      | x :: xs =>
        taskOrig inst x = (inst.tail r).initStartAirport ∧
          taskDest inst ((x :: xs).getLast (List.cons_ne_nil _ _)) = (inst.tail r).initEndAirport

lemma tailLocationConsistent_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    TailLocationConsistent inst sched =
      ∀ r : T,
        ChainRel (fun u v ↦ taskDest inst u = taskOrig inst v) (sched.tailSeq r) ∧
          match sched.tailSeq r with
          | [] => (inst.tail r).initStartAirport = (inst.tail r).initEndAirport
          | x :: xs =>
            taskOrig inst x = (inst.tail r).initStartAirport ∧
              taskDest inst ((x :: xs).getLast (List.cons_ne_nil _ _)) =
                (inst.tail r).initEndAirport := rfl

/-- Crew-side Constraint `(C7)` Location (`\label{constraint:teleportation}`): consecutive flights
match airports and boundary airports match `initStartAirport` and `initEndAirport` (no crew
repositioning). -/
def CrewLocationConsistent (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : Prop :=
  ∀ c : C,
    ChainRel (fun f₁ f₂ ↦ (inst.flight f₁).dest = (inst.flight f₂).orig) (sched.crewSeq c) ∧
      match sched.crewSeq c with
      | [] => (inst.crew c).initStartAirport = (inst.crew c).initEndAirport
      | f₀ :: fs =>
        (inst.flight f₀).orig = (inst.crew c).initStartAirport ∧
          (inst.flight ((f₀ :: fs).getLast (List.cons_ne_nil _ _))).dest =
            (inst.crew c).initEndAirport

lemma crewLocationConsistent_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    CrewLocationConsistent inst sched =
      ∀ c : C,
        ChainRel (fun f₁ f₂ ↦ (inst.flight f₁).dest = (inst.flight f₂).orig) (sched.crewSeq c) ∧
          match sched.crewSeq c with
          | [] => (inst.crew c).initStartAirport = (inst.crew c).initEndAirport
          | f₀ :: fs =>
            (inst.flight f₀).orig = (inst.crew c).initStartAirport ∧
              (inst.flight ((f₀ :: fs).getLast (List.cons_ne_nil _ _))).dest =
                (inst.crew c).initEndAirport := rfl

/-- Full Constraint `(C7)` Location (`\label{constraint:teleportation}`) for all tails and
crew members. -/
def LocationConsistent (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : Prop :=
  TailLocationConsistent inst sched ∧ CrewLocationConsistent inst sched

lemma locationConsistent_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    LocationConsistent inst sched =
      (TailLocationConsistent inst sched ∧ CrewLocationConsistent inst sched) := rfl

@[simp, grind =]
lemma locationConsistent_iff (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    LocationConsistent inst sched ↔
      TailLocationConsistent inst sched ∧ CrewLocationConsistent inst sched := Iff.rfl

/-- Passenger connection indicator consistency (`3_problem_description.tex`, line 65):
connection `p = (f, f')` is broken iff either leg is cancelled or the effective connection slack
falls strictly below `minConnTime`. -/
def PaxConnConsistent (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : Prop :=
  ∀ p : P,
    let c := inst.pax p
    sched.brokenConn p = true ↔
      sched.cancelled c.first = true ∨ sched.cancelled c.second = true ∨
        sched.effDep inst c.second - sched.effArr inst c.first < c.minConnTime

lemma paxConnConsistent_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    PaxConnConsistent inst sched =
      ∀ p : P,
        let c := inst.pax p
        sched.brokenConn p = true ↔
          sched.cancelled c.first = true ∨ sched.cancelled c.second = true ∨
            sched.effDep inst c.second - sched.effArr inst c.first < c.minConnTime := rfl

/-- Full feasibility of a recovery schedule (`3_problem_description.tex`, Constraints `(C1)`–`(C7)`
together with route coherence and passenger connection evaluation). -/
def IsFeasibleSchedule (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) : Prop :=
  RouteConsistent inst sched ∧
    NoOverlap inst sched ∧
    RestAndDutyCompliant inst sched ∧
    CrewCertified inst sched ∧
    AircraftAuthorized inst sched ∧
    MaintenanceFixed inst sched ∧
    CompleteAssignment inst sched ∧
    LocationConsistent inst sched ∧
    PaxConnConsistent inst sched

lemma isFeasibleSchedule_def (inst : RecoveryInstance F T C M P)
    (sched : RecoverySchedule F T C M P) :
    IsFeasibleSchedule inst sched =
      (RouteConsistent inst sched ∧
        NoOverlap inst sched ∧
        RestAndDutyCompliant inst sched ∧
        CrewCertified inst sched ∧
        AircraftAuthorized inst sched ∧
        MaintenanceFixed inst sched ∧
        CompleteAssignment inst sched ∧
        LocationConsistent inst sched ∧
        PaxConnConsistent inst sched) := rfl

end ConstraintsC3ToC7

/-! ### Figure 1 Feasibility, Figure 2 Disruption Overlap, and Delay Non-Monotonicity -/

section TheoremsAndWitnesses

/-- The undisturbed KLM Figure 1 schedule (`figure_schedule_example.tex`) satisfies all recovery
constraints `(C1)`–`(C7)`, route consistency, and passenger connection consistency. -/
theorem klmFigure1Schedule_isFeasible :
    IsFeasibleSchedule klmFigure1Instance klmFigure1Schedule := by
  rw [isFeasibleSchedule_def]
  have hfin2 : ∀ r : Fin 2, r = 0 ∨ r = 1 := fun r ↦ by fin_cases r <;> simp
  have hfin3 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := fun c ↦ by fin_cases c <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [routeConsistent_def]
    refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
    · rcases hfin2 r with rfl | rfl
      · simp only [klmFigure1Schedule_tailSeq_zero, klmFigure1Schedule_cancelled,
          klmFigure1Schedule_tailOf]
        refine ⟨by decide, fun f ↦ ?_, fun m ↦ m.elim0⟩
        fin_cases f <;> simp
      · simp only [klmFigure1Schedule_tailSeq_one, klmFigure1Schedule_cancelled,
          klmFigure1Schedule_tailOf]
        refine ⟨by decide, fun f ↦ ?_, fun m ↦ m.elim0⟩
        fin_cases f <;> simp
    · rcases hfin3 c with rfl | rfl | rfl
      · simp only [klmFigure1Schedule_crewDuties_zero, RecoverySchedule.crewSeq_apply,
          klmFigure1Schedule_cancelled, klmFigure1Schedule_crewOf]
        refine ⟨by decide, by decide, fun f ↦ ?_⟩
        fin_cases f <;> simp
      · simp only [klmFigure1Schedule_crewDuties_one, RecoverySchedule.crewSeq_apply,
          klmFigure1Schedule_cancelled, klmFigure1Schedule_crewOf]
        refine ⟨by decide, by decide, fun f ↦ ?_⟩
        fin_cases f <;> simp
      · simp only [klmFigure1Schedule_crewDuties_two, RecoverySchedule.crewSeq_apply,
          klmFigure1Schedule_cancelled, klmFigure1Schedule_crewOf]
        refine ⟨by decide, by decide, fun f ↦ ?_⟩
        fin_cases f <;> simp
  · rw [noOverlap_iff]
    refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
    · rcases hfin2 r with rfl | rfl <;> simp <;> norm_num
    · rcases hfin3 c with rfl | rfl | rfl
      · simp only [RecoverySchedule.crewSeq_apply, klmFigure1Schedule_crewDuties_zero,
          List.flatten_cons, List.flatten_nil, List.append_nil, chainRel_cons_cons,
          chainRel_singleton, and_true]
        rw [crewConnMin_of_diff klmFigure1Instance klmFigure1Schedule (by simp),
          crewConnMin_of_same klmFigure1Instance klmFigure1Schedule (by simp)]
        simp; norm_num
      · simp only [RecoverySchedule.crewSeq_apply, klmFigure1Schedule_crewDuties_one,
          List.flatten_cons, List.flatten_nil, List.append_nil, chainRel_cons_cons,
          chainRel_singleton, and_true]
        rw [crewConnMin_of_same klmFigure1Instance klmFigure1Schedule (by simp),
          crewConnMin_of_same klmFigure1Instance klmFigure1Schedule (by simp),
          crewConnMin_of_same klmFigure1Instance klmFigure1Schedule (by simp)]
        simp; norm_num
      · simp
  · rw [restAndDutyCompliant_def]
    intro c
    rcases hfin3 c with rfl | rfl | rfl
    · refine ⟨?_, by simp⟩
      simp only [klmFigure1Schedule_crewDuties_zero, List.mem_singleton, forall_eq, dutySpanValid]
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      simp; norm_num
    · refine ⟨?_, by simp⟩
      simp only [klmFigure1Schedule_crewDuties_one, List.mem_singleton, forall_eq, dutySpanValid]
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      simp; norm_num
    · refine ⟨?_, by simp⟩
      simp only [klmFigure1Schedule_crewDuties_two, List.mem_singleton, forall_eq, dutySpanValid]
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      simp; norm_num
  · rw [crewCertified_def]
    intro f r c hr hc
    fin_cases f <;> fin_cases r <;> fin_cases c <;> simp at hr hc ⊢
  · rw [aircraftAuthorized_def]
    intro f r hr
    fin_cases f <;> fin_cases r <;> simp at hr ⊢
  · rw [maintenanceFixed_def]
    intro m
    exact m.elim0
  · rw [completeAssignment_def]
    intro f
    refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
    fin_cases f <;>
      refine ⟨?_, by decide, by simp, by simp⟩ <;> exact ⟨_, rfl⟩
  · rw [locationConsistent_iff, tailLocationConsistent_def, crewLocationConsistent_def]
    refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
    · rcases hfin2 r with rfl | rfl <;> simp
    · rcases hfin3 c with rfl | rfl | rfl <;> simp
  · rw [paxConnConsistent_def]
    intro p
    simp; norm_num

/-- In the Figure 2 disrupted schedule (`klmFigure1DelayedSchedule`), the 45-minute delay on
`KL982` (`0`) violates `TailNoOverlap` (`(C1)`) and yields an exact total overlap violation of
`45` minutes between `KL982` (`235 + 45 = 280`) and `KL923` (`265`) under turnaround `30`. -/
theorem klmFigure1DelayedSchedule_overlap :
    ¬ TailNoOverlap klmFigure1Instance klmFigure1DelayedSchedule ∧
      totalOverlapViolation klmFigure1Instance klmFigure1DelayedSchedule = 45 := by
  have hnot : ¬ TailNoOverlap klmFigure1Instance klmFigure1DelayedSchedule := by
    intro h
    have h0 := h 0
    simp only [klmFigure1DelayedSchedule_tailSeq, klmFigure1Schedule_tailSeq_zero,
      chainRel_cons_cons, taskEffEnd_inl, taskEffStart_inl, RecoverySchedule.effArr_apply,
      RecoverySchedule.effDep_apply, klmFigure1Instance_tailTurnMin, klmFigure1Instance_flight,
      klmFigure1DelayedSchedule_delay] at h0
    norm_num at h0
  have htail : tailOverlapViolation klmFigure1Instance klmFigure1DelayedSchedule = 45 := by
    rw [tailOverlapViolation_def, Fin.sum_univ_two]
    simp only [klmFigure1DelayedSchedule_tailSeq, klmFigure1Schedule_tailSeq_zero,
      klmFigure1Schedule_tailSeq_one, sumConsec_cons_cons, sumConsec_singleton, add_zero,
      tailPairOverlap_def, taskEffEnd_inl, taskEffStart_inl, RecoverySchedule.effArr_apply,
      RecoverySchedule.effDep_apply, klmFigure1Instance_tailTurnMin, klmFigure1Instance_flight,
      klmFigure1DelayedSchedule_delay]
    norm_num
  have hcrew : crewOverlapViolation klmFigure1Instance klmFigure1DelayedSchedule = 0 := by
    rw [crewOverlapViolation_def, Fin.sum_univ_three]
    have h0 :
        crewConnMin klmFigure1Instance klmFigure1DelayedSchedule 0 6 = 45 := by
      rw [crewConnMin_of_diff klmFigure1Instance klmFigure1DelayedSchedule (by simp)]
      simp
    have h1 :
        crewConnMin klmFigure1Instance klmFigure1DelayedSchedule 6 7 = 30 := by
      rw [crewConnMin_of_same klmFigure1Instance klmFigure1DelayedSchedule (by simp)]
      simp
    have h2 :
        crewConnMin klmFigure1Instance klmFigure1DelayedSchedule 1 2 = 30 := by
      rw [crewConnMin_of_same klmFigure1Instance klmFigure1DelayedSchedule (by simp)]
      simp
    have h3 :
        crewConnMin klmFigure1Instance klmFigure1DelayedSchedule 2 3 = 30 := by
      rw [crewConnMin_of_same klmFigure1Instance klmFigure1DelayedSchedule (by simp)]
      simp
    have h4 :
        crewConnMin klmFigure1Instance klmFigure1DelayedSchedule 3 4 = 30 := by
      rw [crewConnMin_of_same klmFigure1Instance klmFigure1DelayedSchedule (by simp)]
      simp
    simp only [RecoverySchedule.crewSeq_apply, klmFigure1DelayedSchedule_crewDuties,
      klmFigure1Schedule_crewDuties_zero, klmFigure1Schedule_crewDuties_one,
      klmFigure1Schedule_crewDuties_two, List.flatten_cons, List.flatten_nil, List.append_nil,
      sumConsec_cons_cons, sumConsec_singleton, add_zero, crewPairOverlap_def, h0, h1, h2, h3, h4,
      RecoverySchedule.effArr_apply, RecoverySchedule.effDep_apply, klmFigure1Instance_flight,
      klmFigure1DelayedSchedule_delay]
    norm_num
  refine ⟨hnot, ?_⟩
  rw [totalOverlapViolation_def, htail, hcrew, add_zero]

private noncomputable def nonMonoInstance :
    RecoveryInstance (Fin 2) (Fin 1) (Fin 1) (Fin 0) (Fin 1) where
  flight := fun f ↦ match f with
    | 0 => ⟨0, 60, 0, 1, 0, 1, false⟩
    | 1 => ⟨100, 160, 1, 0, 0, 1, false⟩
  tail := fun _ ↦ ⟨0, 0, 100, {0, 1}, 0, 0⟩
  crew := fun _ ↦ ⟨{0}, 0, 0, 0⟩
  maint := fun m ↦ m.elim0
  pax := fun _ ↦ ⟨0, 1, 45, 500⟩
  hub := 0
  opCost := fun _ _ ↦ 100
  reassignCost := fun _ _ ↦ 0
  cancelCost := fun _ ↦ 2000
  delayCost := fun _ d ↦ by
    classical exact if d ≤ 0 then 0 else if d ≤ 20 then 50 else 300
  dMax := 60
  tailTurnMin := fun _ ↦ 20
  crewSameTailMin := 20
  crewSwitchTailMin := 30
  maxDutyDur := fun _ ↦ 400
  minRestDur := fun _ ↦ 400
  initTailOf := fun _ ↦ some 0

private def nonMonoSched1 : RecoverySchedule (Fin 2) (Fin 1) (Fin 1) (Fin 0) (Fin 1) where
  cancelled := fun _ ↦ false
  delay := fun f ↦ if f = 0 then 20 else 0
  tailOf := fun _ ↦ some 0
  crewOf := fun _ ↦ {0}
  brokenConn := fun _ ↦ true
  tailSeq := fun _ ↦ [Sum.inl 0, Sum.inl 1]
  crewDuties := fun _ ↦ [[0, 1]]

private def nonMonoSched2 : RecoverySchedule (Fin 2) (Fin 1) (Fin 1) (Fin 0) (Fin 1) where
  cancelled := fun _ ↦ false
  delay := fun f ↦ if f = 0 then 20 else 30
  tailOf := fun _ ↦ some 0
  crewOf := fun _ ↦ {0}
  brokenConn := fun _ ↦ false
  tailSeq := fun _ ↦ [Sum.inl 0, Sum.inl 1]
  crewDuties := fun _ ↦ [[0, 1]]

private lemma nonMono_feasible_of_delays
    (s : RecoverySchedule (Fin 2) (Fin 1) (Fin 1) (Fin 0) (Fin 1))
    (hcan : ∀ f, s.cancelled f = false)
    (htail : ∀ f, s.tailOf f = some 0)
    (hcrew : ∀ f, s.crewOf f = {0})
    (htseq : ∀ r, s.tailSeq r = [Sum.inl 0, Sum.inl 1])
    (hduties : ∀ c, s.crewDuties c = [[0, 1]])
    (hdel0 : 0 ≤ s.delay 0 ∧ s.delay 0 ≤ 60)
    (hdel1 : 0 ≤ s.delay 1 ∧ s.delay 1 ≤ 60)
    (hgap : 60 + s.delay 0 + 20 ≤ 100 + s.delay 1)
    (hpax : s.brokenConn 0 = true ↔ 100 + s.delay 1 - (60 + s.delay 0) < 45) :
    IsFeasibleSchedule nonMonoInstance s := by
  rw [isFeasibleSchedule_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [routeConsistent_def]
    refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
    · rw [htseq r]
      refine ⟨by decide, fun f ↦ ?_, fun m ↦ m.elim0⟩
      fin_cases f <;> simp [hcan, htail, Subsingleton.elim r 0]
    · simp only [RecoverySchedule.crewSeq_apply, hduties c, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      refine ⟨by decide, by decide, fun f ↦ ?_⟩
      fin_cases f <;> simp [hcan, hcrew, Subsingleton.elim c 0]
  · rw [noOverlap_iff]
    refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
    · simp only [htseq r, chainRel_cons_cons, chainRel_singleton, and_true, taskEffEnd_inl,
        taskEffStart_inl, RecoverySchedule.effArr_apply, RecoverySchedule.effDep_apply,
        nonMonoInstance]
      exact hgap
    · have hconn : crewConnMin nonMonoInstance s 0 1 = 20 := by
        rw [crewConnMin_of_same nonMonoInstance s (by simp [htail])]; rfl
      simp only [RecoverySchedule.crewSeq_apply, hduties c, List.flatten_cons, List.flatten_nil,
        List.append_nil, chainRel_cons_cons, chainRel_singleton, and_true]
      rw [hconn]
      simp only [RecoverySchedule.effArr_apply, RecoverySchedule.effDep_apply, nonMonoInstance]
      exact hgap
  · rw [restAndDutyCompliant_def]
    intro c
    simp only [hduties c, List.mem_singleton, forall_eq, chainRel_singleton, and_true,
      dutySpanValid]
    refine ⟨List.cons_ne_nil _ _, ?_⟩
    have hl : ([0, 1] : List (Fin 2)).getLast (List.cons_ne_nil _ _) = 1 := rfl
    rw [hl, List.head_cons]
    simp only [RecoverySchedule.effArr_apply, RecoverySchedule.effDep_apply, nonMonoInstance]
    linarith
  · rw [crewCertified_def]
    intro _ _ _ _ _
    simp [nonMonoInstance]
  · rw [aircraftAuthorized_def]
    intro f _ _
    fin_cases f <;> simp [nonMonoInstance]
  · rw [maintenanceFixed_def]
    intro m; exact m.elim0
  · rw [completeAssignment_def]
    intro f
    refine ⟨fun h ↦ by simp [hcan f] at h, fun _ ↦ ?_⟩
    fin_cases f
    · exact ⟨⟨0, htail 0⟩, by simp [hcrew 0, nonMonoInstance], hdel0.1, hdel0.2⟩
    · exact ⟨⟨0, htail 1⟩, by simp [hcrew 1, nonMonoInstance], hdel1.1, hdel1.2⟩
  · rw [locationConsistent_iff, tailLocationConsistent_def, crewLocationConsistent_def]
    refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
    · simp [htseq r, nonMonoInstance]
    · simp [RecoverySchedule.crewSeq_apply, hduties c, nonMonoInstance]
  · rw [paxConnConsistent_def]
    intro p
    have hp0 : p = 0 := Subsingleton.elim p 0
    subst hp0
    simp only [RecoverySchedule.effDep_apply, RecoverySchedule.effArr_apply, nonMonoInstance, hcan,
      Bool.false_eq_true, false_or]
    exact hpax

/-- Section 3 non-monotonicity theorem (`3_problem_description.tex`, line 78): even when every
delay cost function $c^{\text{delay}}_f$ is monotone nondecreasing, increasing a flight delay can
strictly decrease total schedule cost by preserving a passenger connection. -/
theorem exists_feasible_larger_delay_strictly_cheaper :
    ∃ (inst : RecoveryInstance (Fin 2) (Fin 1) (Fin 1) (Fin 0) (Fin 1))
      (s₁ s₂ : RecoverySchedule (Fin 2) (Fin 1) (Fin 1) (Fin 0) (Fin 1)),
      (∀ f, Monotone (inst.delayCost f)) ∧
      IsFeasibleSchedule inst s₁ ∧
      IsFeasibleSchedule inst s₂ ∧
      (∀ f, s₁.delay f ≤ s₂.delay f) ∧
      (∃ f, s₁.delay f < s₂.delay f) ∧
      totalCost inst s₂ < totalCost inst s₁ := by
  refine ⟨nonMonoInstance, nonMonoSched1, nonMonoSched2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f d₁ d₂ hd
    classical
    simp only [nonMonoInstance]
    split_ifs <;> linarith
  · exact nonMono_feasible_of_delays nonMonoSched1 (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (by simp [nonMonoSched1]; norm_num)
      (by simp [nonMonoSched1]) (by simp [nonMonoSched1]; norm_num)
      (by simp [nonMonoSched1]; norm_num)
  · exact nonMono_feasible_of_delays nonMonoSched2 (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (by simp [nonMonoSched2]; norm_num)
      (by simp [nonMonoSched2]; norm_num) (by simp [nonMonoSched2]; norm_num)
      (by simp [nonMonoSched2]; norm_num)
  · intro f
    fin_cases f <;> simp [nonMonoSched1, nonMonoSched2]
  · exact ⟨1, by simp [nonMonoSched1, nonMonoSched2]⟩
  · have hc1 : totalCost nonMonoInstance nonMonoSched1 = 750 := by
      rw [totalCost_def, operationalAssignCost_def, cancelPenaltyTotal_def,
        delayPenaltyTotal_def, missedPaxTotal_def]
      have ht0 : nonMonoSched1.tailInd 0 0 = 1 := RecoverySchedule.tailInd_of_eq rfl
      have ht1 : nonMonoSched1.tailInd 0 1 = 1 := RecoverySchedule.tailInd_of_eq rfl
      rw [Fin.sum_univ_two]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ht0, ht1]
      classical
      simp [nonMonoSched1, nonMonoInstance]
      norm_num
    have hc2 : totalCost nonMonoInstance nonMonoSched2 = 550 := by
      rw [totalCost_def, operationalAssignCost_def, cancelPenaltyTotal_def,
        delayPenaltyTotal_def, missedPaxTotal_def]
      have ht0 : nonMonoSched2.tailInd 0 0 = 1 := RecoverySchedule.tailInd_of_eq rfl
      have ht1 : nonMonoSched2.tailInd 0 1 = 1 := RecoverySchedule.tailInd_of_eq rfl
      rw [Fin.sum_univ_two]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ht0, ht1]
      classical
      simp [nonMonoSched2, nonMonoInstance]
      norm_num
    linarith

end TheoremsAndWitnesses

end Papers.arxiv_2505_04274
