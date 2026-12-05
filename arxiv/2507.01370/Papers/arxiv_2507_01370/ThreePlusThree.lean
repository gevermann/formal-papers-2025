module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Norris, "Dose-Escalation Trial
   Protocols that Extend Naturally to Admit Titration", arXiv:2507.01370,
   https://arxiv.org/abs/2507.01370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Papers.arxiv_2507_01370.Therapeutic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Executable `3+3` Protocol, Non-Monotonicity Flaw, and Exact Recommendation Probabilities

This module formalizes the executable `3+3` dose-escalation protocol, its general `D ≥ 2`
non-monotonicity flaw, its `D = 2` and `D = 3` path and tally enumerations, and its exact
recommendation probabilities from David C. Norris, *Dose-Escalation Trial Protocols that Extend
Naturally to Admit Titration* (`arXiv:2507.01370`, `escatology.tex`).

## Main declarations

- Protocol semantics: `cohortTally`, `nextDose33`, `finRec33`, `finRec33_spec`, `rec33OfState`,
  `Exec33`, `Accessible33`, `Terminal33`.
- Complete enumeration: `Path33`, `terminalPaths33`, `reachableStates33`, `accessibleEntries33`,
  `accessibleTallies33`, `mem_reachableStates33_iff`, `mem_accessibleTallies33_iff`,
  `mem_accessibleEntries33_iff`, `mem_terminalPaths33_iff`.
- Non-monotonicity flaw: `flawTallyLow`, `flawTallyHigh`, `threePlusThree_nonmonotone_flaw`,
  `threePlusThree_nonmonotone_flaw_two`, `threePlusThree_second_flaw_two`.
- Concrete `D = 2, 3` counts and lookup maps: `terminalPaths33_two_length`,
  `accessibleTallies33_two_length`, `terminalPaths33_three_length`,
  `accessibleTallies33_three_length`, `rec33Two`, `rec33Three`, `rec33Two_eq_of_exec`,
  `rec33Three_eq_of_exec`.
- Exact probabilities: `pathProb33`, `recProb33`, `sum_recProb33_eq_one`, `recProb33_nonneg`,
  `recProb33Q`, `recProb33Q_cast`, `recProb33_appendixB_approx`.

## Source correspondence

- `escatology.tex`:
  - Section 3.5: `terminalPaths33_two_length` (`46`), `accessibleTallies33_two_length` (`42`),
    `threePlusThree_nonmonotone_flaw`, `threePlusThree_nonmonotone_flaw_two`,
    `threePlusThree_second_flaw_two`.
  - Section 5: `terminalPaths33_three_length` (`154`), `accessibleTallies33_three_length` (`136`),
    `rec33Three`, `simToxProb33Q`, `simToxProb33`.
  - Appendix B: `finRec33`, `pathProb33`, `recProb33`,
    `sum_recProb33_eq_one`, `appendixBTarget33`, `recProb33_appendixB_approx`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_01370

/-! ### 1. Exact `3+3` Protocol Transition System for Arbitrary `D ≥ 1` -/

section Protocol

/-- Formal tally `k / 3` of a 3-patient cohort with `k ∈ {0, 1, 2, 3}` toxicities. -/
def cohortTally (k : Fin 4) : Tally := Tally.mk k.1 3 (Nat.le_of_lt_succ k.2)

@[simp, grind =] theorem cohortTally_tox (k : Fin 4) : (cohortTally k).tox = k.1 := rfl
@[simp, grind =] theorem cohortTally_total (k : Fin 4) : (cohortTally k).total = 3 := rfl
@[simp, grind =] theorem cohortTally_tolerated (k : Fin 4) : (cohortTally k).tolerated = 3 - k.1 :=
  rfl

/-- Ordered list of all four possible toxicity counts in a 3-patient cohort. -/
def cohortOutcomes : List (Fin 4) := [0, 1, 2, 3]

private theorem mem_cohortOutcomes (k : Fin 4) : k ∈ cohortOutcomes := by
  fin_cases k <;> simp [cohortOutcomes]

/-- Pointwise cohort update at dose `d`, agreeing with `q + singleTally d (cohortTally k)`. -/
def addCohortAt {D : ℕ} (q : Fin D → Tally) (d : Fin D) (k : Fin 4) : Fin D → Tally :=
  fun j ↦ if j = d then q d + cohortTally k else q j

@[simp, grind =] theorem addCohortAt_apply_same {D : ℕ} (q : Fin D → Tally) (d : Fin D)
    (k : Fin 4) : addCohortAt q d k d = q d + cohortTally k := by simp [addCohortAt]

@[simp, grind =] theorem addCohortAt_apply_ne {D : ℕ} (q : Fin D → Tally) {d j : Fin D}
    (h : j ≠ d) (k : Fin 4) : addCohortAt q d k j = q j := by simp [addCohortAt, h]

/-- `addCohortAt` coincides with additive pooling by `singleTally d (cohortTally k)`. -/
theorem addCohortAt_eq_add_singleTally {D : ℕ} (q : Fin D → Tally) (d : Fin D) (k : Fin 4) :
    addCohortAt q d k = q + singleTally d (cohortTally k) := by
  funext j; by_cases h : j = d
  · subst h; simp
  · simp [h]

/-- Next enrolling dose of the standard `3+3` protocol after enrolling a 3-patient cohort at
dose `d` resulting in tally vector `q'`; returns `none` upon trial termination. -/
def nextDose33 (D : ℕ) (q' : Fin D → Tally) (d : Fin D) : Option (Fin D) :=
  let t₂ := (q' d).tox
  let n₂ := (q' d).total
  if n₂ = 3 then
    if t₂ = 0 then if h : d.1 + 1 < D then some ⟨d.1 + 1, h⟩ else some d
    else if t₂ = 1 then some d
    else if 0 < d.1 then
      let prev : Fin D := ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩
      if (q' prev).total = 3 then some prev else none
    else none
  else if t₂ ≤ 1 then
    if h : d.1 + 1 < D then
      let next : Fin D := ⟨d.1 + 1, h⟩
      if (q' next).total = 0 then some next else none
    else none
  else if 0 < d.1 then
    let prev : Fin D := ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩
    if (q' prev).total = 3 then some prev else none
  else none

/-- Downward scan implementing `finRec33` over doses `0, ..., m - 1`. -/
def finRec33Aux {D : ℕ} (q : Fin D → Tally) : (m : ℕ) → m ≤ D → Fin (D + 1)
  | 0, _ => 0
  | m + 1, hm =>
    let d : Fin D := ⟨m, hm⟩
    if 0 < (q d).total ∧ (q d).tox < 2 then d.succ else finRec33Aux q m (Nat.le_of_succ_le hm)

/-- Terminal dose recommendation of `3+3`: highest enrolled dose `d : Fin D` with `(q d).tox < 2`
(as `d.succ`), or `0` if none exists. -/
def finRec33 {D : ℕ} (q : Fin D → Tally) : Fin (D + 1) := finRec33Aux q D le_rfl

private theorem finRec33Aux_eq_zero_iff {D : ℕ} (q : Fin D → Tally) :
    ∀ (m : ℕ) (hm : m ≤ D),
      finRec33Aux q m hm = 0 ↔ ∀ d : Fin D, d.1 < m → (q d).total = 0 ∨ 2 ≤ (q d).tox
  | 0, _ => by simp [finRec33Aux]
  | m + 1, hm => by
    have ih := finRec33Aux_eq_zero_iff q m (Nat.le_of_succ_le hm)
    simp only [finRec33Aux]
    by_cases h : 0 < (q ⟨m, hm⟩).total ∧ (q ⟨m, hm⟩).tox < 2
    · simp only [h, and_self, ↓reduceIte, Fin.succ_ne_zero, false_iff]
      intro hall; have := hall ⟨m, hm⟩ (Nat.lt_succ_self m); omega
    · simp only [h, ↓reduceIte, ih]
      refine ⟨fun hall d hd ↦ ?_, fun hall d hd ↦ hall d (Nat.lt_succ_of_lt hd)⟩
      by_cases hdm : d.1 = m
      · rw [show d = ⟨m, hm⟩ from Fin.ext hdm]; omega
      · exact hall d (by omega)

private theorem finRec33Aux_eq_succ_iff {D : ℕ} (q : Fin D → Tally) :
    ∀ (m : ℕ) (hm : m ≤ D) (d : Fin D),
      finRec33Aux q m hm = d.succ ↔
        d.1 < m ∧ (0 < (q d).total ∧ (q d).tox < 2) ∧
          ∀ j : Fin D, d < j → j.1 < m → (q j).total = 0 ∨ 2 ≤ (q j).tox
  | 0, _, d => by simp [finRec33Aux, (Fin.succ_ne_zero d).symm]
  | m + 1, hm, d => by
    have ih := finRec33Aux_eq_succ_iff q m (Nat.le_of_succ_le hm) d
    simp only [finRec33Aux]
    by_cases h : 0 < (q ⟨m, hm⟩).total ∧ (q ⟨m, hm⟩).tox < 2
    · simp only [h, and_self, ↓reduceIte, Fin.succ_inj]
      refine ⟨fun heq ↦ by subst heq; exact ⟨Nat.lt_succ_self m, h, fun j hlt _ ↦ by
          exfalso; simp only [Fin.lt_def] at hlt; omega⟩, ?_⟩
      rintro ⟨hdm, _, hall⟩; by_contra hne
      have hne' : d.1 ≠ m := fun e ↦ hne (Fin.ext e.symm)
      have := hall ⟨m, hm⟩ (by simp only [Fin.lt_def]; omega) (Nat.lt_succ_self m); omega
    · simp only [h, ↓reduceIte, ih]
      refine ⟨fun ⟨hdm, hdok, hall⟩ ↦ ⟨Nat.lt_succ_of_lt hdm, hdok, fun j hdj hjm ↦ ?_⟩,
        fun ⟨hdm, hdok, hall⟩ ↦ ?_⟩
      · by_cases hj : j.1 = m
        · rw [show j = ⟨m, hm⟩ from Fin.ext hj]; omega
        · exact hall j hdj (by omega)
      · have hne : d.1 ≠ m := fun heq ↦ h ((show d = ⟨m, hm⟩ from Fin.ext heq) ▸ hdok)
        exact ⟨by omega, hdok, fun j hdj hjm ↦ hall j hdj (Nat.lt_succ_of_lt hjm)⟩

/-- Exact characterization of `finRec33 q = 0`. -/
theorem finRec33_eq_zero_iff {D : ℕ} (q : Fin D → Tally) :
    finRec33 q = 0 ↔ ∀ d : Fin D, (q d).total = 0 ∨ 2 ≤ (q d).tox := by
  simpa [finRec33] using finRec33Aux_eq_zero_iff q D le_rfl

/-- Exact characterization of `finRec33 q = d.succ`. -/
theorem finRec33_eq_succ_iff {D : ℕ} (q : Fin D → Tally) (d : Fin D) :
    finRec33 q = d.succ ↔
      (0 < (q d).total ∧ (q d).tox < 2) ∧
        ∀ j : Fin D, d < j → (q j).total = 0 ∨ 2 ≤ (q j).tox := by
  simpa [finRec33, d.2] using finRec33Aux_eq_succ_iff q D le_rfl d

/-- Combined characterization of `finRec33` on both zero and active dose recommendations. -/
theorem finRec33_spec {D : ℕ} (q : Fin D → Tally) :
    (finRec33 q = 0 ↔ ∀ d : Fin D, (q d).total = 0 ∨ 2 ≤ (q d).tox) ∧
      (∀ d : Fin D, finRec33 q = d.succ ↔
        (0 < (q d).total ∧ (q d).tox < 2) ∧
          ∀ j : Fin D, d < j → (q j).total = 0 ∨ 2 ≤ (q j).tox) :=
  ⟨finRec33_eq_zero_iff q, finRec33_eq_succ_iff q⟩

/-- Dose recommendation associated with an execution state `(q, st)` of the `3+3` protocol. -/
def rec33OfState {D : ℕ} (q : Fin D → Tally) : Option (Fin D) → Fin (D + 1)
  | some d => d.succ
  | none => finRec33 q

@[simp, grind =] theorem rec33OfState_some {D : ℕ} (q : Fin D → Tally) (d : Fin D) :
    rec33OfState q (some d) = d.succ := rfl
@[simp, grind =] theorem rec33OfState_none {D : ℕ} (q : Fin D → Tally) :
    rec33OfState q none = finRec33 q := rfl

/-- Reachable execution states `(q, st)` of the `3+3` protocol for `D` doses. -/
inductive Exec33 (D : ℕ) [NeZero D] : (Fin D → Tally) → Option (Fin D) → Prop
  | init : Exec33 D 0 (some 0)
  | cohort {q : Fin D → Tally} {d : Fin D} (h : Exec33 D q (some d)) (k : Fin 4) :
      Exec33 D (q + singleTally d (cohortTally k))
        (nextDose33 D (q + singleTally d (cohortTally k)) d)

/-- Predicate asserting that `(q, r)` is an accessible tally-recommendation pair of `3+3`. -/
def Accessible33 (D : ℕ) [NeZero D] (q : Fin D → Tally) (r : Fin (D + 1)) : Prop :=
  ∃ st, Exec33 D q st ∧ rec33OfState q st = r

theorem accessible33_iff {D : ℕ} [NeZero D] (q : Fin D → Tally) (r : Fin (D + 1)) :
    Accessible33 D q r ↔ ∃ st, Exec33 D q st ∧ rec33OfState q st = r := Iff.rfl

/-- Predicate asserting that `q` is a terminal tally of the `3+3` protocol. -/
def Terminal33 (D : ℕ) [NeZero D] (q : Fin D → Tally) : Prop := Exec33 D q none

theorem terminal33_iff {D : ℕ} [NeZero D] (q : Fin D → Tally) :
    Terminal33 D q ↔ Exec33 D q none := Iff.rfl

end Protocol

/-! ### 2. General `D ≥ 1` State Invariants, Trie Index, and Complete Enumeration -/

section Enumeration

/-- Inductive state invariant for every active state `(q, some d)` reachable in `3+3`. -/
structure ValidState33 {D : ℕ} (q : Fin D → Tally) (d : Fin D) : Prop where
  total_cases : ∀ j : Fin D, (q j).total = 0 ∨ (q j).total = 3 ∨ (q j).total = 6
  curr_le_three : (q d).total = 0 ∨ (q d).total = 3
  zero_upper : ∀ j k : Fin D, j < k → (q j).total = 0 → (q k).total = 0
  enrolled_below : ∀ j : Fin D, j < d → 0 < (q j).total

private theorem validState33_init (D : ℕ) [NeZero D] : ValidState33 (0 : Fin D → Tally) 0 :=
  ⟨fun _ ↦ Or.inl rfl, Or.inl rfl, fun _ _ _ _ ↦ rfl, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩

private theorem ValidState33.total_cases_after {D : ℕ} {q : Fin D → Tally} {d : Fin D}
    (hv : ValidState33 q d) (k : Fin 4) (j : Fin D) :
    (addCohortAt q d k j).total = 0 ∨ (addCohortAt q d k j).total = 3 ∨
      (addCohortAt q d k j).total = 6 := by
  by_cases hjd : j = d
  · subst hjd; simp only [addCohortAt_apply_same, Tally.add_total, cohortTally_total]
    rcases hv.curr_le_three with h0 | h3 <;> omega
  · simp only [addCohortAt_apply_ne _ hjd]; exact hv.total_cases j

private theorem ValidState33.step_some {D : ℕ} {q : Fin D → Tally} {d d' : Fin D}
    (hv : ValidState33 q d) (k : Fin 4)
    (hnext : nextDose33 D (addCohortAt q d k) d = some d') :
    ValidState33 (addCohortAt q d k) d' := by
  set q' := addCohortAt q d k
  have hqd_pos : 0 < (q' d).total := by
    simp only [q', addCohortAt_apply_same, Tally.add_total, cohortTally_total]; omega
  have hzero : ∀ j k' : Fin D, j < k' → (q' j).total = 0 → (q' k').total = 0 :=
    fun j k' hjk hj0 ↦ by
    have hjd : j ≠ d := fun hEq ↦ by rw [hEq] at hj0; omega
    have hqj0 : (q j).total = 0 := by simpa [q', hjd] using hj0
    have hkd : k' ≠ d := fun hEq ↦ by have := hv.enrolled_below j (hEq ▸ hjk); omega
    simpa [q', hkd] using hv.zero_upper j k' hjk hqj0
  have hbelow_succ : ∀ (hlt : d.1 + 1 < D) (j : Fin D),
      j < ⟨d.1 + 1, hlt⟩ → 0 < (q' j).total := fun hlt j hj ↦ by
    by_cases hjd : j = d
    · rw [hjd]; exact hqd_pos
    · have hjlt : j < d := by
        simp only [Fin.lt_def] at hj ⊢; have : j.1 ≠ d.1 := fun hEq ↦ hjd (Fin.ext hEq); omega
      simpa [q', hjd] using hv.enrolled_below j hjlt
  have hbelow_pred : ∀ (hgt : 0 < d.1) (j : Fin D),
      j < ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩ → 0 < (q' j).total := fun hgt j hj ↦ by
    have hjlt : j < d := hj.trans (Fin.lt_def.mpr (Nat.sub_lt hgt Nat.one_pos))
    simpa [q', hjlt.ne] using hv.enrolled_below j hjlt
  have hcb : ((q' d').total = 0 ∨ (q' d').total = 3) ∧
      (∀ j : Fin D, j < d' → 0 < (q' j).total) := by
    simp only [nextDose33] at hnext
    split_ifs at hnext with hn3 ht0 hlt1 ht1 hgt0 hprev3 htle1 hlt2 hnext0 hgt1 hprev4
    · cases hnext
      have hqd0 : (q d).total = 0 := by
        simp only [q', addCohortAt_apply_same, Tally.add_total, cohortTally_total] at hn3; omega
      have hdd' : d < ⟨d.1 + 1, hlt1⟩ := Fin.lt_def.mpr (Nat.lt_succ_self d.1)
      exact ⟨Or.inl (by simpa [q', hdd'.ne'] using hv.zero_upper d ⟨d.1 + 1, hlt1⟩ hdd' hqd0),
        hbelow_succ hlt1⟩
    · cases hnext; exact ⟨Or.inr hn3, fun j hj ↦ by simpa [q', hj.ne] using hv.enrolled_below j hj⟩
    · cases hnext; exact ⟨Or.inr hn3, fun j hj ↦ by simpa [q', hj.ne] using hv.enrolled_below j hj⟩
    · cases hnext; exact ⟨Or.inr hprev3, hbelow_pred hgt0⟩
    · cases hnext; exact ⟨Or.inl hnext0, hbelow_succ hlt2⟩
    · cases hnext; exact ⟨Or.inr hprev4, hbelow_pred hgt1⟩
  exact ⟨hv.total_cases_after k, hcb.1, hzero, hcb.2⟩

/-- Every active state reachable in `Exec33 D` satisfies `ValidState33`. -/
theorem Exec33.validState {D : ℕ} [NeZero D] {q : Fin D → Tally} {d : Fin D}
    (h : Exec33 D q (some d)) : ValidState33 q d := by
  generalize hst : some d = st at h
  induction h generalizing d with
  | init => cases hst; exact validState33_init D
  | @cohort _ _ _ k ih =>
    rw [← addCohortAt_eq_add_singleTally] at hst ⊢; exact (ih rfl).step_some k hst.symm

/-- Every dose in any reachable state of `3+3` enrolls at most `6` patients. -/
theorem Exec33.total_le_six {D : ℕ} [NeZero D] {q : Fin D → Tally} {st : Option (Fin D)}
    (h : Exec33 D q st) (j : Fin D) : (q j).total ≤ 6 := by
  cases h with
  | init => simp
  | @cohort _ _ h₀ k =>
    rw [← addCohortAt_eq_add_singleTally]
    rcases h₀.validState.total_cases_after k j with h0 | h3 | h6 <;> omega

private def remainingCohorts {D : ℕ} (q : Fin D → Tally) : ℕ :=
  ∑ j : Fin D, (2 - (q j).total / 3)
private theorem remainingCohorts_zero (D : ℕ) :
    remainingCohorts (0 : Fin D → Tally) = 2 * D := by simp [remainingCohorts, Nat.mul_comm]
private theorem ValidState33.remainingCohorts_step {D : ℕ} {q : Fin D → Tally} {d : Fin D}
    (hv : ValidState33 q d) (k : Fin 4) :
    remainingCohorts (addCohortAt q d k) + 1 = remainingCohorts q := by
  have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin D ↦ 2 - (addCohortAt q d k j).total / 3)
    (Finset.mem_univ d)
  have h2 := Finset.add_sum_erase Finset.univ (fun j : Fin D ↦ 2 - (q j).total / 3)
    (Finset.mem_univ d)
  have herase : ∑ j ∈ Finset.univ.erase d, (2 - (addCohortAt q d k j).total / 3) =
      ∑ j ∈ Finset.univ.erase d, (2 - (q j).total / 3) :=
    Finset.sum_congr rfl fun j hj ↦ by simp [addCohortAt_apply_ne _ (Finset.mem_erase.mp hj).1]
  have hdstep : (2 - (addCohortAt q d k d).total / 3) + 1 = 2 - (q d).total / 3 := by
    simp only [addCohortAt_apply_same, Tally.add_total, cohortTally_total]
    rcases hv.curr_le_three with h0 | h3 <;> omega
  dsimp only [remainingCohorts]; rw [← h1, ← h2, herase]; omega

private theorem foldl_add_init {α : Type*} (f : α → ℕ) (l : List α) (n : ℕ) :
    l.foldl (fun acc x ↦ acc + f x) n = n + l.foldl (fun acc x ↦ acc + f x) 0 := by
  induction l generalizing n with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]; rw [ih (n + f a), ih (f a), Nat.add_assoc]
private theorem list_foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) :
    l.foldl (fun acc x ↦ acc + f x) 0 = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a xs ih => simp only [List.foldl_cons, Nat.zero_add, List.map_cons, List.sum_cons]
                    rw [foldl_add_init, ih]
private theorem list_filter_flatMap {α β : Type*} (l : List α) (g : α → List β) (p : β → Bool) :
    (l.flatMap g).filter p = l.flatMap fun x ↦ (g x).filter p := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]
private theorem list_sum_flatMap {α β : Type*} (l : List α) (g : α → List β) (w : β → ℕ) :
    ((l.flatMap g).map w).sum = (l.map fun x ↦ ((g x).map w).sum).sum := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

/-- A terminal execution path of `3+3`, recording final tally, binomial multiplicity, and
terminal recommendation `recDose`. -/
@[ext]
structure Path33 (D : ℕ) where
  /-- Terminal dosewise tally vector. -/
  tally : Fin D → Tally
  /-- Binomial path multiplicity `∏_s C(3, k_s)`. -/
  mult : ℕ
  /-- Terminal dose recommendation `finRec33 tally`. -/
  recDose : Fin (D + 1)

/-- Fuel-bounded recursive enumerator of all terminal paths of `3+3`. -/
def paths33Aux {D : ℕ} : ℕ → (Fin D → Tally) → Fin D → ℕ → List (Path33 D)
  | 0, _, _, _ => []
  | fuel + 1, q, d, mult =>
    cohortOutcomes.flatMap fun k ↦
      let q' := addCohortAt q d k
      let mult' := mult * Nat.choose 3 k.1
      match nextDose33 D q' d with
      | none => [Path33.mk q' mult' (finRec33 q')]
      | some d' => paths33Aux fuel q' d' mult'

/-- Complete list of terminal paths of the `3+3` protocol for `D` doses (`fuel = 2 * D`). -/
def terminalPaths33 (D : ℕ) [NeZero D] : List (Path33 D) := paths33Aux (2 * D) 0 0 1

/-- Tree-level counter agreeing with `(paths33Aux fuel q d mult).length`. -/
def paths33CountAux {D : ℕ} : ℕ → (Fin D → Tally) → Fin D → ℕ
  | 0, _, _ => 0
  | fuel + 1, q, d =>
    cohortOutcomes.foldl (fun acc k ↦
      let q' := addCohortAt q d k
      acc + match nextDose33 D q' d with
        | none => 1
        | some d' => paths33CountAux fuel q' d') 0

private theorem paths33Aux_length {D : ℕ} :
    ∀ (fuel : ℕ) (q : Fin D → Tally) (d : Fin D) (mult : ℕ),
      (paths33Aux fuel q d mult).length = paths33CountAux fuel q d
  | 0, _, _, _ => rfl
  | fuel + 1, q, d, mult => by
    simp only [paths33Aux, paths33CountAux, List.length_flatMap, list_foldl_add_eq_sum]
    congr 1; refine List.map_congr_left fun k _ ↦ ?_
    cases nextDose33 D (addCohortAt q d k) d with
    | none => rfl | some d' => exact paths33Aux_length fuel _ d' _

/-- Fuel-bounded recursive enumerator of all reachable states `(q, st)` of `3+3`. -/
def reachableStates33Aux {D : ℕ} :
    ℕ → (Fin D → Tally) → Fin D → List ((Fin D → Tally) × Option (Fin D))
  | 0, q, d => [(q, some d)]
  | fuel + 1, q, d =>
    (q, some d) :: cohortOutcomes.flatMap fun k ↦
      let q' := addCohortAt q d k
      match nextDose33 D q' d with
      | none => [(q', none)]
      | some d' => reachableStates33Aux fuel q' d'

/-- Complete list of reachable execution states of `3+3` for `D` doses (`fuel = 2 * D`). -/
def reachableStates33 (D : ℕ) [NeZero D] : List ((Fin D → Tally) × Option (Fin D)) :=
  reachableStates33Aux (2 * D) 0 0

/-- Depth-`D` radix trie indexing `Fin D → Tally` vectors for divide-and-conquer deduplication
and `O(D)` lookup in kernel evaluation. -/
def TallyTrie (Val : Type) : ℕ → Type
  | 0 => Option Val
  | D + 1 => List (Tally × TallyTrie Val D)

namespace TallyTrie

/-- Singleton `TallyTrie` storing `(q, v)`. -/
def singleton {Val : Type} : {D : ℕ} → (Fin D → Tally) → Val → TallyTrie Val D
  | 0, _, v => some v
  | _ + 1, q, v => [(q 0, singleton (Fin.tail q) v)]
/-- Lookup a tally vector `q : Fin D → Tally` in a `TallyTrie`. -/
def lookup {Val : Type} : {D : ℕ} → TallyTrie Val D → (Fin D → Tally) → Option Val
  | 0, v, _ => v
  | _ + 1, cs, q =>
    match cs.find? (fun p ↦ decide (p.1 = q 0)) with
    | none => none
    | some (_, sub) => lookup sub (Fin.tail q)
/-- Merge a child `(t, sub)` into an association list using `m` on key collisions. -/
def mergeChild {Val : Type} {D : ℕ}
    (m : TallyTrie Val D → TallyTrie Val D → TallyTrie Val D) (t : Tally) (sub : TallyTrie Val D) :
    List (Tally × TallyTrie Val D) → List (Tally × TallyTrie Val D)
  | [] => [(t, sub)]
  | (t', s') :: rest =>
    if t' = t then (t', m sub s') :: rest else (t', s') :: mergeChild m t sub rest
/-- Left-biased merge of two `TallyTrie`s at depth `D`. -/
def merge {Val : Type} : {D : ℕ} → TallyTrie Val D → TallyTrie Val D → TallyTrie Val D
  | 0, some v, _ => some v
  | 0, none, b => b
  | _ + 1, xs, ys => xs.foldr (fun p acc ↦ mergeChild merge p.1 p.2 acc) ys
/-- Number of entries stored in a `TallyTrie`. -/
def size {Val : Type} : {D : ℕ} → TallyTrie Val D → ℕ
  | 0, none => 0
  | 0, some _ => 1
  | _ + 1, cs => cs.foldl (fun acc p ↦ acc + size p.2) 0
/-- Flatten a `TallyTrie` to a list of `(tally, value)` pairs. -/
def toList {Val : Type} : {D : ℕ} → TallyTrie Val D → List ((Fin D → Tally) × Val)
  | 0, none => []
  | 0, some v => [(Fin.elim0, v)]
  | _ + 1, cs => cs.flatMap fun p ↦ (toList p.2).map fun e ↦ (Fin.cons p.1 e.1, e.2)

private def WF {Val : Type} : {D : ℕ} → TallyTrie Val D → Prop
  | 0, _ => True
  | _ + 1, (cs : List (Tally × TallyTrie Val _)) => (cs.map Prod.fst).Nodup ∧ ∀ p ∈ cs, WF p.2
private theorem singleton_wf {Val : Type} :
    ∀ {D : ℕ} (q : Fin D → Tally) (v : Val), WF (singleton q v)
  | 0, _, _ => trivial
  | _ + 1, q, v => ⟨List.nodup_singleton _, fun _ h ↦ by
      simp only [singleton, List.mem_singleton] at h; rw [h]; exact singleton_wf (Fin.tail q) v⟩
private theorem lookup_singleton {Val : Type} :
    ∀ {D : ℕ} (q q' : Fin D → Tally) (v : Val),
      lookup (singleton q v) q' = if q' = q then some v else none
  | 0, q, q', _ => by simp [singleton, lookup, show q' = q from funext fun j ↦ Fin.elim0 j]
  | _ + 1, q, q', v => by
    simp only [singleton, lookup, List.find?_cons, List.find?_nil]
    by_cases h0 : q 0 = q' 0
    · have hiff : q' = q ↔ Fin.tail q' = Fin.tail q :=
        ⟨fun h ↦ by rw [h], fun h ↦ funext fun j ↦ Fin.cases h0.symm (fun i ↦ congrFun h i) j⟩
      simp [h0, lookup_singleton, hiff]
    · simp [h0, show q' ≠ q from fun h ↦ h0 (congrFun h.symm 0)]
private theorem mem_mergeChild_fst {Val : Type} {D : ℕ}
    (m : TallyTrie Val D → TallyTrie Val D → TallyTrie Val D) (t k : Tally)
    (sub : TallyTrie Val D) (ys : List (Tally × TallyTrie Val D)) :
    k ∈ (mergeChild m t sub ys).map Prod.fst ↔ k = t ∨ k ∈ ys.map Prod.fst := by
  induction ys with
  | nil => simp [mergeChild]
  | cons p rest ih =>
    rcases p with ⟨t', s'⟩; simp only [mergeChild]
    split_ifs with h
    · subst h; simp only [List.map_cons, List.mem_cons]; tauto
    · simp only [List.map_cons, List.mem_cons, ih]; tauto
private theorem mergeChild_wf {Val : Type} {D : ℕ}
    {m : TallyTrie Val D → TallyTrie Val D → TallyTrie Val D} (t : Tally)
    {sub : TallyTrie Val D} {ys : List (Tally × TallyTrie Val D)}
    (hsub : WF sub) (hnd : (ys.map Prod.fst).Nodup) (hwf : ∀ p ∈ ys, WF p.2)
    (hm : ∀ a b, WF a → WF b → WF (m a b)) :
    ((mergeChild m t sub ys).map Prod.fst).Nodup ∧ ∀ p ∈ mergeChild m t sub ys, WF p.2 := by
  induction ys with
  | nil => exact ⟨List.nodup_singleton t, by simp [mergeChild, hsub]⟩
  | cons p rest ih =>
    rcases p with ⟨t', s'⟩; rw [List.map_cons, List.nodup_cons] at hnd
    have hs' : WF s' := hwf (t', s') List.mem_cons_self
    have hrest : ∀ q ∈ rest, WF q.2 := fun q hq ↦ hwf q (List.mem_cons_of_mem _ hq)
    simp only [mergeChild]
    split_ifs with h
    · exact ⟨by rw [List.map_cons, List.nodup_cons]; exact hnd, fun q hq ↦
        (List.mem_cons.mp hq).elim (fun hEq ↦ hEq ▸ hm sub s' hsub hs') (hrest q)⟩
    · obtain ⟨ihnd, ihwf⟩ := ih hnd.2 hrest
      exact ⟨by rw [List.map_cons, List.nodup_cons]; exact ⟨fun hm' ↦
        (mem_mergeChild_fst m t t' sub rest).mp hm' |>.elim h hnd.1, ihnd⟩,
        fun q hq ↦ (List.mem_cons.mp hq).elim (fun hEq ↦ hEq ▸ hs') (ihwf q)⟩
private theorem merge_wf {Val : Type} :
    ∀ {D : ℕ} {a b : TallyTrie Val D}, WF a → WF b → WF (merge a b)
  | 0, some _, _, _, _ => trivial
  | 0, none, _, _, _ => trivial
  | _ + 1, xs, ys, ⟨hnd, hwf⟩, hb => by
    induction xs with
    | nil => exact hb
    | cons p rest ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨ihnd, ihwf⟩ := ih hnd.2 (fun q hq ↦ hwf q (List.mem_cons_of_mem _ hq))
      exact mergeChild_wf p.1 (hwf p List.mem_cons_self) ihnd ihwf fun _ _ h1 h2 ↦ merge_wf h1 h2
private theorem lookup_mergeChild {Val : Type} {D : ℕ}
    {m : TallyTrie Val D → TallyTrie Val D → TallyTrie Val D}
    {t : Tally} {sub : TallyTrie Val D}
    (hm : ∀ b qt, lookup (m sub b) qt = (lookup sub qt).or (lookup b qt))
    (ys : List (Tally × TallyTrie Val D)) (q : Fin (D + 1) → Tally) :
    lookup (D := D + 1) (mergeChild m t sub ys) q =
      (if q 0 = t then lookup sub (Fin.tail q) else none).or (lookup (D := D + 1) ys q) := by
  induction ys with
  | nil =>
    simp only [mergeChild, lookup, List.find?_cons, List.find?_nil, Option.or_none]
    by_cases h : t = q 0
    · subst h; simp
    · simp [h, Ne.symm h]
  | cons p rest ih =>
    rcases p with ⟨t', s'⟩
    by_cases ht : t' = t
    · subst ht; simp only [mergeChild, ↓reduceIte, lookup, List.find?_cons]
      by_cases hk : t' = q 0
      · subst hk; simp [hm]
      · simp [hk, Ne.symm hk]
    · simp only [mergeChild, ht, ↓reduceIte, lookup, List.find?_cons]
      by_cases hk : t' = q 0
      · subst hk; simp [ht]
      · simpa [lookup, hk] using ih

private theorem lookup_merge {Val : Type} :
    ∀ {D : ℕ} {a b : TallyTrie Val D}, WF a → ∀ (q : Fin D → Tally),
      lookup (merge a b) q = (lookup a q).or (lookup b q)
  | 0, some _, _, _, _ => rfl
  | 0, none, _, _, _ => rfl
  | D + 1, (xs : List (Tally × TallyTrie Val D)), (ys : List (Tally × TallyTrie Val D)),
      ⟨hnd, hwf⟩, q => by
    have hloop : ∀ (l : List (Tally × TallyTrie Val D)),
        (l.map Prod.fst).Nodup → (∀ p ∈ l, WF p.2) →
        lookup (D := D + 1)
          (List.foldr (β := List (Tally × TallyTrie Val D))
            (fun p acc ↦ mergeChild merge p.1 p.2 acc) ys l) q =
          (lookup (D := D + 1) l q).or (lookup (D := D + 1) ys q) := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons p rest ih =>
        intro hnd' hwf'; rcases p with ⟨t, sub⟩; rw [List.map_cons, List.nodup_cons] at hnd'
        have hsub : WF sub := hwf' (t, sub) List.mem_cons_self
        have hrec := ih hnd'.2 (fun x hx ↦ hwf' x (List.mem_cons_of_mem _ hx))
        rw [List.foldr_cons, lookup_mergeChild (fun _ qt ↦ lookup_merge hsub qt) _ q, hrec,
          ← Option.or_assoc]
        congr 1
        by_cases h0 : q 0 = t
        · have hnone : rest.find? (fun x ↦ decide (x.1 = t)) = none :=
            List.find?_eq_none.mpr fun x hx ↦ by
              simp only [decide_eq_true_eq]
              exact fun hEq ↦ hnd'.1 (hEq ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
          simp [lookup, h0, hnone]
        · simp [lookup, h0, Ne.symm h0]
    exact hloop xs hnd hwf

private theorem toList_length {Val : Type} :
    ∀ {D : ℕ} (tr : TallyTrie Val D), (toList tr).length = size tr
  | 0, none => rfl
  | 0, some _ => rfl
  | _ + 1, cs => by
    induction cs with
    | nil => rfl
    | cons p rest ih =>
      simp only [toList, size, List.flatMap_cons, List.length_append, List.length_map,
        List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init, toList_length p.2]; exact congrArg (size p.2 + ·) ih

private theorem find?_eq_some_of_mem_nodup {α β : Type*} [DecidableEq α]
    {l : List (α × β)} (hnd : (l.map Prod.fst).Nodup) {a : α} {b : β}
    (hmem : (a, b) ∈ l) : l.find? (fun p ↦ decide (p.1 = a)) = some (a, b) := by
  induction l with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨a', b'⟩; rw [List.map_cons, List.nodup_cons] at hnd; simp only [List.find?_cons]
    rcases List.mem_cons.mp hmem with hhead | htail
    · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩; simp
    · simp [show a' ≠ a from fun hEq ↦ hnd.1 (hEq ▸ List.mem_map.mpr ⟨(a, b), htail, rfl⟩),
        ih hnd.2 htail]

private theorem mem_toList_iff {Val : Type} :
    ∀ {D : ℕ} {tr : TallyTrie Val D}, WF tr → ∀ {q : Fin D → Tally} {v : Val},
      (q, v) ∈ toList tr ↔ lookup tr q = some v
  | 0, none, _, _, _ => by simp [toList, lookup]
  | 0, some _, _, q, _ => by
    simp [toList, lookup, show Fin.elim0 = q from funext fun j ↦ Fin.elim0 j, eq_comm]
  | D + 1, (cs : List (Tally × TallyTrie Val D)), ⟨hnd, hwf⟩, q, v => by
    simp only [toList, lookup, List.mem_flatMap, List.mem_map, Prod.exists]
    constructor
    · rintro ⟨t, sub, hmem, q', v', hsub, hpair⟩
      rcases Prod.mk.inj hpair with ⟨hq, rfl⟩
      have ht : t = q 0 := by rw [← hq]; rfl
      have htail : q' = Fin.tail q := funext fun i ↦ by rw [← hq]; simp [Fin.tail]
      subst ht htail; rw [find?_eq_some_of_mem_nodup hnd hmem]
      exact (mem_toList_iff (hwf _ hmem)).mp hsub
    · intro hl
      cases hf : cs.find? (fun entry ↦ decide (entry.1 = q 0)) with
      | none => rw [hf] at hl; cases hl
      | some entry =>
        rw [hf] at hl; have hmem : entry ∈ cs := List.mem_of_find?_eq_some hf
        have hp1 := List.find?_some hf; simp only [decide_eq_true_eq] at hp1
        exact ⟨entry.1, entry.2, hmem, Fin.tail q, v, (mem_toList_iff (hwf entry hmem)).mpr hl,
          Prod.ext (by rw [hp1]; exact Fin.cons_self_tail q) rfl⟩

private theorem toList_nodup_fst {Val : Type} :
    ∀ {D : ℕ} {tr : TallyTrie Val D}, WF tr → ((toList tr).map Prod.fst).Nodup
  | 0, none, _ => List.nodup_nil
  | 0, some _, _ => List.nodup_singleton _
  | D + 1, (cs : List (Tally × TallyTrie Val D)), ⟨hnd, hwf⟩ => by
    induction cs with
    | nil => exact List.nodup_nil
    | cons p rest ih =>
      rcases p with ⟨t, sub⟩; rw [List.map_cons, List.nodup_cons] at hnd
      have hsub : WF sub := hwf (t, sub) List.mem_cons_self
      simp only [toList, List.flatMap_cons, List.map_append, List.nodup_append]
      refine ⟨?_, ih hnd.2 (fun x hx ↦ hwf x (List.mem_cons_of_mem _ hx)), ?_⟩
      · rw [List.map_map]
        have hinj : Function.Injective (fun e : Fin D → Tally ↦
            (Fin.cons t e : Fin (D + 1) → Tally)) := fun _ _ h ↦
          funext fun i ↦ by simpa using congrFun h i.succ
        change ((toList sub).map
          ((fun q' : Fin D → Tally ↦ (Fin.cons t q' : Fin (D + 1) → Tally)) ∘ Prod.fst)).Nodup
        rw [← List.map_map]; exact (toList_nodup_fst hsub).map hinj
      · intro q₁ hq₁ q₂ hq₂ hEq; subst hEq
        simp only [List.mem_map, List.mem_flatMap, Prod.exists, Prod.mk.injEq] at hq₁ hq₂
        rcases hq₁ with ⟨_, _, ⟨q₁', _, _, h1, _⟩, rfl⟩
        rcases hq₂ with ⟨_, _, ⟨t', sub', hmem', q₂', _, _, h2, _⟩, h3⟩
        have h0 : t' = t := by simpa using congrFun (h2.trans (h3.trans h1.symm)) 0
        exact hnd.1 (h0 ▸ List.mem_map.mpr ⟨(t', sub'), hmem', rfl⟩)

end TallyTrie

/-- Divide-and-conquer tree builder constructing the `TallyTrie` of all reachable
`(tally, recommendation)` pairs at call-stack depth `O(D)`. -/
def buildTrie33Aux {D : ℕ} : ℕ → (Fin D → Tally) → Fin D → TallyTrie (Fin (D + 1)) D
  | 0, q, d => TallyTrie.singleton q d.succ
  | fuel + 1, q, d =>
    let b : Fin 4 → TallyTrie (Fin (D + 1)) D := fun k ↦
      let q' := addCohortAt q d k
      match nextDose33 D q' d with
      | none => TallyTrie.singleton q' (finRec33 q')
      | some d' => buildTrie33Aux fuel q' d'
    TallyTrie.merge (TallyTrie.merge (TallyTrie.singleton q d.succ) (b 0))
      (TallyTrie.merge (b 1) (TallyTrie.merge (b 2) (b 3)))

/-- Complete `TallyTrie` of all accessible `(tally, recommendation)` entries of `3+3`. -/
def reachableTrie33 (D : ℕ) [NeZero D] : TallyTrie (Fin (D + 1)) D := buildTrie33Aux (2 * D) 0 0

/-- Deduplicated list of accessible `(tally, recommendation)` entries of the `3+3` protocol. -/
def accessibleEntries33 (D : ℕ) [NeZero D] : List ((Fin D → Tally) × Fin (D + 1)) :=
  TallyTrie.toList (reachableTrie33 D)

/-- Deduplicated list of all accessible dosewise tallies of the `3+3` protocol. -/
def accessibleTallies33 (D : ℕ) [NeZero D] : List (Fin D → Tally) :=
  (accessibleEntries33 D).map Prod.fst

private def TrieMatchesStates {D : ℕ} (tr : TallyTrie (Fin (D + 1)) D)
    (l : List ((Fin D → Tally) × Option (Fin D))) : Prop :=
  TallyTrie.WF tr ∧
    (∀ q, (TallyTrie.lookup tr q).isSome ↔ ∃ st, (q, st) ∈ l) ∧
    (∀ q r, TallyTrie.lookup tr q = some r → ∃ st, (q, st) ∈ l ∧ rec33OfState q st = r)

private theorem trieMatches_singleton {D : ℕ} (q : Fin D → Tally) (st : Option (Fin D)) :
    TrieMatchesStates (TallyTrie.singleton q (rec33OfState q st)) [(q, st)] := by
  refine ⟨TallyTrie.singleton_wf q _, fun q' ↦ ?_, fun q' r hr ↦ ?_⟩
  · simp only [TallyTrie.lookup_singleton, List.mem_singleton, Prod.mk.injEq]
    by_cases h : q' = q <;> simp [h]
  · rw [TallyTrie.lookup_singleton] at hr; by_cases h : q' = q
    · subst h; simp only [↓reduceIte, Option.some.injEq] at hr
      exact ⟨st, List.mem_singleton.mpr rfl, hr⟩
    · simp [h] at hr

private theorem trieMatches_merge {D : ℕ} {t₁ t₂ : TallyTrie (Fin (D + 1)) D}
    {l₁ l₂ : List ((Fin D → Tally) × Option (Fin D))}
    (h₁ : TrieMatchesStates t₁ l₁) (h₂ : TrieMatchesStates t₂ l₂) :
    TrieMatchesStates (TallyTrie.merge t₁ t₂) (l₁ ++ l₂) := by
  refine ⟨TallyTrie.merge_wf h₁.1 h₂.1, fun q ↦ ?_, fun q r hr ↦ ?_⟩
  · rw [TallyTrie.lookup_merge h₁.1 q]
    have hor : ((TallyTrie.lookup t₁ q).or (TallyTrie.lookup t₂ q)).isSome = true ↔
        (TallyTrie.lookup t₁ q).isSome = true ∨ (TallyTrie.lookup t₂ q).isSome = true := by
      cases TallyTrie.lookup t₁ q <;> cases TallyTrie.lookup t₂ q <;> simp
    rw [hor, h₁.2.1 q, h₂.2.1 q]; simp only [List.mem_append, exists_or]
  · rw [TallyTrie.lookup_merge h₁.1 q] at hr
    cases hl : TallyTrie.lookup t₁ q with
    | none => rw [hl] at hr; obtain ⟨st, hst, hrec⟩ := h₂.2.2 q r hr
              exact ⟨st, List.mem_append_right l₁ hst, hrec⟩
    | some _ => rw [hl] at hr; cases hr; obtain ⟨st, hst, hrec⟩ := h₁.2.2 q r hl
                exact ⟨st, List.mem_append_left l₂ hst, hrec⟩

private theorem buildTrie33Aux_matches {D : ℕ} :
    ∀ (fuel : ℕ) (q : Fin D → Tally) (d : Fin D),
      TrieMatchesStates (buildTrie33Aux fuel q d) (reachableStates33Aux fuel q d)
  | 0, q, d => trieMatches_singleton q (some d)
  | fuel + 1, q, d => by
    have hb : ∀ k : Fin 4,
        TrieMatchesStates
          (match nextDose33 D (addCohortAt q d k) d with
            | none => TallyTrie.singleton (addCohortAt q d k) (finRec33 (addCohortAt q d k))
            | some d' => buildTrie33Aux fuel (addCohortAt q d k) d')
          (match nextDose33 D (addCohortAt q d k) d with
            | none => [(addCohortAt q d k, none)]
            | some d' => reachableStates33Aux fuel (addCohortAt q d k) d') := fun k ↦ by
      cases nextDose33 D (addCohortAt q d k) d with
      | none => exact trieMatches_singleton (addCohortAt q d k) none
      | some d' => exact buildTrie33Aux_matches fuel _ d'
    simpa only [buildTrie33Aux, reachableStates33Aux, cohortOutcomes, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.nil_append, List.singleton_append,
      List.cons_append, List.append_assoc, rec33OfState_some] using
      trieMatches_merge (trieMatches_merge (trieMatches_singleton q (some d)) (hb 0))
        (trieMatches_merge (hb 1) (trieMatches_merge (hb 2) (hb 3)))

/-- `accessibleTallies33 D` has no duplicate tallies for any `D ≥ 1`. -/
theorem accessibleTallies33_nodup (D : ℕ) [NeZero D] : (accessibleTallies33 D).Nodup :=
  TallyTrie.toList_nodup_fst (buildTrie33Aux_matches (2 * D) (0 : Fin D → Tally) 0).1

private theorem reachableStates33Aux_sound {D : ℕ} [NeZero D] :
    ∀ (fuel : ℕ) (q : Fin D → Tally) (d : Fin D),
      Exec33 D q (some d) → ∀ s ∈ reachableStates33Aux fuel q d, Exec33 D s.1 s.2
  | 0, q, d, hq, s, hs => by
    simp only [reachableStates33Aux, List.mem_singleton] at hs; rw [hs]; exact hq
  | fuel + 1, q, d, hq, s, hs => by
    simp only [reachableStates33Aux, List.mem_cons, List.mem_flatMap] at hs
    rcases hs with rfl | ⟨k, _, hk⟩
    · exact hq
    · have hstep : Exec33 D (addCohortAt q d k) (nextDose33 D (addCohortAt q d k) d) := by
        rw [addCohortAt_eq_add_singleTally]; exact Exec33.cohort hq k
      cases hnd : nextDose33 D (addCohortAt q d k) d with
      | none => rw [hnd] at hk hstep; simp only [List.mem_singleton] at hk; rw [hk]; exact hstep
      | some d' => rw [hnd] at hk hstep; exact reachableStates33Aux_sound fuel _ d' hstep s hk

private theorem reachableStates33Aux_head_mem {D : ℕ} (fuel : ℕ) (q : Fin D → Tally) (d : Fin D) :
    (q, some d) ∈ reachableStates33Aux fuel q d := by cases fuel <;> simp [reachableStates33Aux]

private theorem reachableStates33Aux_closed {D : ℕ} :
    ∀ (fuel : ℕ) (q : Fin D → Tally) (d : Fin D),
      ValidState33 q d → remainingCohorts q ≤ fuel →
      ∀ {q₁ : Fin D → Tally} {d₁ : Fin D},
        (q₁, some d₁) ∈ reachableStates33Aux fuel q d →
        ∀ k : Fin 4,
          (addCohortAt q₁ d₁ k, nextDose33 D (addCohortAt q₁ d₁ k) d₁) ∈
            reachableStates33Aux fuel q d
  | 0, q, d, hv, hfuel, _, _, _, _ => by have := hv.remainingCohorts_step 0; omega
  | fuel + 1, q, d, hv, hfuel, q₁, d₁, hmem, k => by
    simp only [reachableStates33Aux, List.mem_cons, List.mem_flatMap] at hmem ⊢
    rcases hmem with hhead | ⟨k₀, hk₀, hsub⟩
    · cases hhead; right; refine ⟨k, mem_cohortOutcomes k, ?_⟩
      cases nextDose33 D (addCohortAt q d k) d with
      | none => simp | some d' => exact reachableStates33Aux_head_mem fuel _ d'
    · right; refine ⟨k₀, hk₀, ?_⟩
      cases hnd : nextDose33 D (addCohortAt q d k₀) d with
      | none => rw [hnd] at hsub; simp at hsub
      | some d' =>
        rw [hnd] at hsub
        exact reachableStates33Aux_closed fuel _ d' (hv.step_some k₀ hnd)
          (by have := hv.remainingCohorts_step k₀; omega) hsub k

/-- Soundness and completeness of `reachableStates33 D`: `(q, st) ∈ reachableStates33 D ↔
Exec33 D q st`. -/
theorem mem_reachableStates33_iff {D : ℕ} [NeZero D] {q : Fin D → Tally} {st : Option (Fin D)} :
    (q, st) ∈ reachableStates33 D ↔ Exec33 D q st := by
  refine ⟨reachableStates33Aux_sound (2 * D) 0 0 Exec33.init (q, st), fun h ↦ ?_⟩
  induction h with
  | init => exact reachableStates33Aux_head_mem (2 * D) 0 0
  | @cohort _ _ _ k ih =>
    rw [← addCohortAt_eq_add_singleTally]
    exact reachableStates33Aux_closed (2 * D) 0 0 (validState33_init D)
      (by rw [remainingCohorts_zero]) ih k

/-- Soundness and completeness of `accessibleTallies33 D`: `q ∈ accessibleTallies33 D` iff
`q` is the tally of some reachable state of `3+3`. -/
theorem mem_accessibleTallies33_iff {D : ℕ} [NeZero D] {q : Fin D → Tally} :
    q ∈ accessibleTallies33 D ↔ ∃ st, Exec33 D q st := by
  obtain ⟨hwf, his, _⟩ := buildTrie33Aux_matches (2 * D) (0 : Fin D → Tally) 0
  rw [accessibleTallies33, accessibleEntries33, List.mem_map]
  refine ⟨fun ⟨⟨q', r⟩, hmem, hEq⟩ ↦ ?_, fun ⟨st, hex⟩ ↦ ?_⟩
  · subst hEq; obtain ⟨st, hst⟩ := (his q').mp (by simp [(TallyTrie.mem_toList_iff hwf).mp hmem])
    exact ⟨st, mem_reachableStates33_iff.mp hst⟩
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
      ((his q).mpr ⟨st, mem_reachableStates33_iff.mpr hex⟩)
    exact ⟨(q, r), (TallyTrie.mem_toList_iff hwf).mpr hr, rfl⟩

/-- Every entry in `accessibleEntries33 D` is an accessible tally-recommendation pair. -/
theorem accessibleEntries33_sound {D : ℕ} [NeZero D] {q : Fin D → Tally} {r : Fin (D + 1)}
    (h : (q, r) ∈ accessibleEntries33 D) : Accessible33 D q r := by
  obtain ⟨hwf, _, hval⟩ := buildTrie33Aux_matches (2 * D) (0 : Fin D → Tally) 0
  obtain ⟨st, hst, hrec⟩ := hval q r ((TallyTrie.mem_toList_iff hwf).mp h)
  exact ⟨st, mem_reachableStates33_iff.mp hst, hrec⟩

private theorem paths33Aux_mem_iff_reachable_none {D : ℕ} :
    ∀ (fuel : ℕ) (q : Fin D → Tally) (d : Fin D) (mult : ℕ) (qTerm : Fin D → Tally),
      (∃ path ∈ paths33Aux fuel q d mult, path.tally = qTerm) ↔
        (qTerm, none) ∈ reachableStates33Aux fuel q d
  | 0, _, _, _, _ => by simp [paths33Aux, reachableStates33Aux]
  | fuel + 1, q, d, mult, qTerm => by
    simp only [paths33Aux, reachableStates33Aux, List.mem_cons, List.mem_flatMap, Prod.mk.injEq,
      reduceCtorEq, and_false, false_or]
    constructor
    · rintro ⟨path, ⟨k, hk, hsub⟩, hEq⟩; refine ⟨k, hk, ?_⟩
      cases hnd : nextDose33 D (addCohortAt q d k) d with
      | none => rw [hnd] at hsub; simp only [List.mem_singleton] at hsub
                rw [hsub] at hEq; exact List.mem_singleton.mpr (Prod.ext hEq.symm rfl)
      | some d' => rw [hnd] at hsub
                   exact (paths33Aux_mem_iff_reachable_none fuel _ d' _ qTerm).mp ⟨path, hsub, hEq⟩
    · rintro ⟨k, hk, hsub⟩
      cases hnd : nextDose33 D (addCohortAt q d k) d with
      | none => rw [hnd] at hsub; simp only [List.mem_singleton, Prod.mk.injEq, and_true] at hsub
                exact ⟨Path33.mk (addCohortAt q d k) (mult * Nat.choose 3 k.1)
                  (finRec33 (addCohortAt q d k)), ⟨k, hk, by rw [hnd]; simp⟩, hsub.symm⟩
      | some d' =>
        rw [hnd] at hsub
        obtain ⟨path, hpath, hEq⟩ := (paths33Aux_mem_iff_reachable_none fuel _ d'
          (mult * Nat.choose 3 k.1) qTerm).mpr hsub
        exact ⟨path, ⟨k, hk, by rw [hnd]; exact hpath⟩, hEq⟩

/-- Soundness and completeness of `terminalPaths33 D`: `q` is the tally of some path in
`terminalPaths33 D` if and only if `Exec33 D q none`. -/
theorem mem_terminalPaths33_iff {D : ℕ} [NeZero D] {q : Fin D → Tally} :
    (∃ path ∈ terminalPaths33 D, path.tally = q) ↔ Exec33 D q none := by
  rw [terminalPaths33, paths33Aux_mem_iff_reachable_none, ← reachableStates33,
    mem_reachableStates33_iff]

private theorem paths33Aux_rec_eq {D : ℕ} :
    ∀ (fuel : ℕ) (q : Fin D → Tally) (d : Fin D) (mult : ℕ) (path : Path33 D),
      path ∈ paths33Aux fuel q d mult → path.recDose = finRec33 path.tally
  | 0, _, _, _, _, h => by simp [paths33Aux] at h
  | fuel + 1, q, d, mult, path, h => by
    simp only [paths33Aux, List.mem_flatMap] at h; rcases h with ⟨k, _, hsub⟩
    cases hnd : nextDose33 D (addCohortAt q d k) d with
    | none => rw [hnd] at hsub; simp only [List.mem_singleton] at hsub; rw [hsub]
    | some d' => rw [hnd] at hsub; exact paths33Aux_rec_eq fuel _ d' _ path hsub

/-- Every path in `terminalPaths33 D` records `finRec33 path.tally` as its recommendation. -/
theorem path_recDose_eq_finRec33 {D : ℕ} [NeZero D] {path : Path33 D}
    (h : path ∈ terminalPaths33 D) : path.recDose = finRec33 path.tally :=
  paths33Aux_rec_eq (2 * D) 0 0 1 path h

/-- Every dose in a terminal path of `terminalPaths33 D` has at most `6` patients. -/
theorem path_total_le_six {D : ℕ} [NeZero D] {path : Path33 D}
    (h : path ∈ terminalPaths33 D) (j : Fin D) : (path.tally j).total ≤ 6 :=
  (mem_terminalPaths33_iff.mp ⟨path, h, rfl⟩).total_le_six j

end Enumeration

/-! ### 3. General `D ≥ 2` Non-Monotonicity Flaw of `3+3` -/

section NonMonotonicityFlaw

/-- Shared base tally for the general `D ≥ 2` `3+3` non-monotonicity flaw: `0/3` at doses
`< D - 2`, `0/5` at dose `D - 2`, and `1/5` at dose `D - 1`. -/
def flawBase (D : ℕ) (hD : 2 ≤ D) : Fin D → Tally :=
  (fun j : Fin D ↦ if j.1 < D - 2 then cohortTally 0 else 0) +
    pairTally ⟨D - 2, by omega⟩ ⟨D - 1, by omega⟩
      (Tally.mk 0 5 (by decide)) (Tally.mk 1 5 (by decide))
/-- Less evidently safe terminal tally of the general `D ≥ 2` non-monotonicity flaw: `0/3` at
doses `< D - 2`, `1/6` at `D - 2`, and `1/6` at `D - 1` (recommended dose `D`). -/
def flawTallyLow (D : ℕ) (hD : 2 ≤ D) : Fin D → Tally :=
  flawBase D hD + pairTally ⟨D - 2, by omega⟩ ⟨D - 1, by omega⟩ Tally.toxOne Tally.tol
/-- More evidently safe terminal tally of the general `D ≥ 2` non-monotonicity flaw: `0/3` at
doses `< D - 2`, `0/6` at `D - 2`, and `2/6` at `D - 1` (recommended dose `D - 1`). -/
def flawTallyHigh (D : ℕ) (hD : 2 ≤ D) : Fin D → Tally :=
  flawBase D hD + pairTally ⟨D - 2, by omega⟩ ⟨D - 1, by omega⟩ Tally.tol Tally.toxOne

private theorem flawBase_add_pair_apply (D : ℕ) (hD : 2 ≤ D) (t₁ t₂ : Tally) (j : Fin D) :
    (flawBase D hD + pairTally (⟨D - 2, by omega⟩ : Fin D) ⟨D - 1, by omega⟩ t₁ t₂) j =
      if j.1 < D - 2 then Tally.mk 0 3 (by decide)
      else if j.1 = D - 2 then Tally.mk 0 5 (by decide) + t₁
      else Tally.mk 1 5 (by decide) + t₂ := by
  have hne : (⟨D - 2, by omega⟩ : Fin D) ≠ ⟨D - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  dsimp only [flawBase, Pi.add_apply]
  by_cases hlt : j.1 < D - 2
  · have h1 : j ≠ ⟨D - 2, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have h2 : j ≠ ⟨D - 1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    simp only [hlt, ↓reduceIte, pairTally_apply_of_ne h1 h2, add_zero]; ext <;> simp [cohortTally]
  · by_cases heq : j.1 = D - 2
    · rw [show j = ⟨D - 2, by omega⟩ from Fin.ext heq]
      simp only [lt_irrefl, ↓reduceIte, zero_add, pairTally_apply_left hne]
    · rw [show j = ⟨D - 1, by omega⟩ from Fin.ext (by simp; omega)]
      simp only [show ¬ (D - 1 < D - 2) by omega, show D - 1 ≠ D - 2 by omega, ↓reduceIte,
        zero_add, pairTally_apply_right hne]
private theorem flawTallyLow_apply (D : ℕ) (hD : 2 ≤ D) (j : Fin D) :
    flawTallyLow D hD j =
      if j.1 < D - 2 then Tally.mk 0 3 (by decide) else Tally.mk 1 6 (by decide) := by
  rw [flawTallyLow, flawBase_add_pair_apply]; split_ifs <;> rfl
private theorem flawTallyHigh_apply (D : ℕ) (hD : 2 ≤ D) (j : Fin D) :
    flawTallyHigh D hD j =
      if j.1 < D - 2 then Tally.mk 0 3 (by decide)
      else if j.1 = D - 2 then Tally.mk 0 6 (by decide)
      else Tally.mk 2 6 (by decide) := by
  rw [flawTallyHigh, flawBase_add_pair_apply]; split_ifs <;> rfl
private theorem eq_of_apply_prefix_penult_top {D : ℕ} (hD : 2 ≤ D) {f g : Fin D → Tally}
    (hlt : ∀ j : Fin D, j.1 < D - 2 → f j = g j)
    (h1 : f ⟨D - 2, by omega⟩ = g ⟨D - 2, by omega⟩)
    (h2 : f ⟨D - 1, by omega⟩ = g ⟨D - 1, by omega⟩) : f = g := by
  funext j; by_cases h : j.1 < D - 2
  · exact hlt j h
  · by_cases h' : j.1 = D - 2
    · exact (show j = ⟨D - 2, by omega⟩ from Fin.ext h') ▸ h1
    · exact (show j = ⟨D - 1, by omega⟩ from Fin.ext (by simp; omega)) ▸ h2
private theorem exec33_cohort_eq {D : ℕ} [NeZero D] {q : Fin D → Tally} {d : Fin D}
    (h : Exec33 D q (some d)) (k : Fin 4) (q' : Fin D → Tally) (st : Option (Fin D))
    (hq : q + singleTally d (cohortTally k) = q') (hst : nextDose33 D q' d = st) :
    Exec33 D q' st := by subst hq; subst hst; exact Exec33.cohort h k
private theorem exec33_prefix_zero {D : ℕ} [NeZero D] :
    ∀ (m : ℕ) (hm : m < D),
      Exec33 D (fun j : Fin D ↦ if j.1 < m then cohortTally 0 else 0) (some ⟨m, hm⟩)
  | 0, _ => by
    have h0 : (fun j : Fin D ↦ if j.1 < 0 then cohortTally 0 else 0) = 0 := by funext j; simp
    exact h0 ▸ Exec33.init
  | m + 1, hm =>
    exec33_cohort_eq (exec33_prefix_zero m (Nat.lt_of_succ_lt hm)) 0
      (fun j : Fin D ↦ if j.1 < m + 1 then cohortTally 0 else 0) (some ⟨m + 1, hm⟩)
      (by funext j; by_cases hjm : j = ⟨m, Nat.lt_of_succ_lt hm⟩
          · subst hjm; simp
          · have : j.1 ≠ m := fun h ↦ hjm (Fin.ext h)
            simp [hjm, show j.1 < m ↔ j.1 < m + 1 by omega])
      (by simp [nextDose33, hm])

/-- `flawTallyLow D hD` is a reachable terminal tally of `3+3` for every `D ≥ 2`. -/
theorem exec33_flawTallyLow (D : ℕ) [NeZero D] (hD : 2 ≤ D) :
    Exec33 D (flawTallyLow D hD) none := by
  let d1 : Fin D := ⟨D - 2, by omega⟩
  let d2 : Fin D := ⟨D - 1, by omega⟩
  let q0 : Fin D → Tally := fun j ↦ if j.1 < D - 2 then cohortTally 0 else 0
  let q1 := q0 + singleTally d1 (cohortTally 1)
  let q2 := q1 + singleTally d1 (cohortTally 0)
  let q3 := q2 + singleTally d2 (cohortTally 0)
  let q4 := q3 + singleTally d2 (cohortTally 1)
  have hne21 : d2 ≠ d1 := fun h ↦ by have := congrArg Fin.val h; simp [d1, d2] at this; omega
  have hq01 : q0 d1 = 0 := by simp [q0, d1]
  have hq02 : q0 d2 = 0 := by simp [q0, d2]; omega
  have hlt1 : d1.1 + 1 < D := by simp [d1]; omega
  have hd2eq : (⟨d1.1 + 1, hlt1⟩ : Fin D) = d2 := by ext; simp [d1, d2]; omega
  have hnlt2 : ¬ (d2.1 + 1 < D) := by simp [d2]; omega
  have h0 : Exec33 D q0 (some d1) := exec33_prefix_zero (D - 2) (by omega)
  have h1 := exec33_cohort_eq h0 1 q1 (some d1) rfl (by simp [nextDose33, q1, hq01])
  have h2 := exec33_cohort_eq h1 0 q2 (some d2) rfl
    (by simp [nextDose33, q2, q1, hq01, hlt1, hd2eq, hq02, hne21])
  have h3 := exec33_cohort_eq h2 0 q3 (some d2) rfl
    (by simp [nextDose33, q3, q2, q1, hq02, hne21, hnlt2])
  have h4 := exec33_cohort_eq h3 1 q4 none rfl
    (by simp [nextDose33, q4, q3, q2, q1, hq02, hne21, hnlt2])
  have hEq : q4 = flawTallyLow D hD := eq_of_apply_prefix_penult_top hD (fun j hlt ↦ by
      have hj1 : j ≠ d1 := fun h ↦ by have := congrArg Fin.val h; simp [d1] at this; omega
      have hj2 : j ≠ d2 := fun h ↦ by have := congrArg Fin.val h; simp [d2] at this; omega
      rw [flawTallyLow_apply D hD j]; simp [q4, q3, q2, q1, q0, hlt, hj1, hj2, cohortTally])
    (by change q4 d1 = flawTallyLow D hD d1; rw [flawTallyLow_apply D hD d1]
        simp only [q4, q3, q2, q1, Pi.add_apply, hq01, d1, lt_irrefl, ↓reduceIte,
          singleTally_apply_same, singleTally_apply_ne _ hne21.symm, zero_add, add_zero]
        ext <;> simp [cohortTally])
    (by change q4 d2 = flawTallyLow D hD d2; rw [flawTallyLow_apply D hD d2]
        simp only [q4, q3, q2, q1, Pi.add_apply, hq02, show ¬ (d2.1 < D - 2) by simp [d2]; omega,
          ↓reduceIte, singleTally_apply_same, singleTally_apply_ne _ hne21, zero_add]
        ext <;> simp [cohortTally])
  exact hEq ▸ h4

/-- `flawTallyHigh D hD` is a reachable terminal tally of `3+3` for every `D ≥ 2`. -/
theorem exec33_flawTallyHigh (D : ℕ) [NeZero D] (hD : 2 ≤ D) :
    Exec33 D (flawTallyHigh D hD) none := by
  let d1 : Fin D := ⟨D - 2, by omega⟩
  let d2 : Fin D := ⟨D - 1, by omega⟩
  let q0 : Fin D → Tally := fun j ↦ if j.1 < D - 2 then cohortTally 0 else 0
  let q1 := q0 + singleTally d1 (cohortTally 0)
  let q2 := q1 + singleTally d2 (cohortTally 1)
  let q3 := q2 + singleTally d2 (cohortTally 1)
  let q4 := q3 + singleTally d1 (cohortTally 0)
  have hne21 : d2 ≠ d1 := fun h ↦ by have := congrArg Fin.val h; simp [d1, d2] at this; omega
  have hne12 : d1 ≠ d2 := hne21.symm
  have hq01 : q0 d1 = 0 := by simp [q0, d1]
  have hq02 : q0 d2 = 0 := by simp [q0, d2]; omega
  have hlt1 : d1.1 + 1 < D := by simp [d1]; omega
  have hd2eq : (⟨d1.1 + 1, hlt1⟩ : Fin D) = d2 := by ext; simp [d1, d2]; omega
  have hgt2 : 0 < d2.1 := by simp [d2]; omega
  have hd1eq : (⟨d2.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d2.2⟩ : Fin D) = d1 := by
    ext; simp [d1, d2]; omega
  have h0 : Exec33 D q0 (some d1) := exec33_prefix_zero (D - 2) (by omega)
  have h1 := exec33_cohort_eq h0 0 q1 (some d2) rfl
    (by simp [nextDose33, q1, hq01, hlt1, hd2eq])
  have h2 := exec33_cohort_eq h1 1 q2 (some d2) rfl (by simp [nextDose33, q2, q1, hq02, hne21])
  have h3 := exec33_cohort_eq h2 1 q3 (some d1) rfl
    (by simp [nextDose33, q3, q2, q1, hq02, hne21, hgt2, hd1eq, hq01, hne12])
  have h4 := exec33_cohort_eq h3 0 q4 none rfl
    (by simp [nextDose33, q4, q3, q2, q1, hq01, hne12, hlt1, hd2eq, hq02, hne21])
  have hEq : q4 = flawTallyHigh D hD := eq_of_apply_prefix_penult_top hD (fun j hlt ↦ by
      have hj1 : j ≠ d1 := fun h ↦ by have := congrArg Fin.val h; simp [d1] at this; omega
      have hj2 : j ≠ d2 := fun h ↦ by have := congrArg Fin.val h; simp [d2] at this; omega
      rw [flawTallyHigh_apply D hD j]; simp [q4, q3, q2, q1, q0, hlt, hj1, hj2, cohortTally])
    (by change q4 d1 = flawTallyHigh D hD d1; rw [flawTallyHigh_apply D hD d1]
        simp only [q4, q3, q2, q1, Pi.add_apply, hq01, d1, lt_irrefl, ↓reduceIte,
          singleTally_apply_same, singleTally_apply_ne _ hne12, zero_add, add_zero]
        ext <;> simp [cohortTally])
    (by change q4 d2 = flawTallyHigh D hD d2; rw [flawTallyHigh_apply D hD d2]
        simp only [q4, q3, q2, q1, Pi.add_apply, hq02, show ¬ (d2.1 < D - 2) by simp [d2]; omega,
          show d2.1 ≠ D - 2 by simp [d2]; omega, ↓reduceIte, singleTally_apply_same,
          singleTally_apply_ne _ hne21, zero_add, add_zero]
        ext <;> simp [cohortTally])
  exact hEq ▸ h4

/-- `flawTallyLow D hD ⪯_{exch} flawTallyHigh D hD` in a single `StepTherapeutic.exch` step. -/
theorem stepTherapeutic_flawTally (D : ℕ) [NeZero D] (hD : 2 ≤ D) :
    StepTherapeutic D (flawTallyLow D hD) (flawTallyHigh D hD) :=
  StepTherapeutic.exch (flawBase D hD) ⟨D - 2, by omega⟩ ⟨D - 1, by omega⟩
    (by simp only [Fin.lt_def]; omega)

/-- The terminal recommendation of `flawTallyLow D hD` is the top dose `Fin.last D`. -/
theorem finRec33_flawTallyLow (D : ℕ) (hD : 2 ≤ D) :
    finRec33 (flawTallyLow D hD) = Fin.last D := by
  rw [show Fin.last D = (⟨D - 1, by omega⟩ : Fin D).succ by ext; simp [Fin.last]; omega,
    finRec33_eq_succ_iff]
  refine ⟨by rw [flawTallyLow_apply D hD ⟨D - 1, by omega⟩]; simp [show ¬ (D - 1 < D - 2) by omega],
    fun j hlt ↦ by exfalso; simp only [Fin.lt_def] at hlt; omega⟩

/-- The terminal recommendation of `flawTallyHigh D hD` is dose `D - 1`. -/
theorem finRec33_flawTallyHigh (D : ℕ) (hD : 2 ≤ D) :
    finRec33 (flawTallyHigh D hD) = ⟨D - 1, by omega⟩ := by
  rw [show (⟨D - 1, by omega⟩ : Fin (D + 1)) = (⟨D - 2, by omega⟩ : Fin D).succ by ext; simp; omega,
    finRec33_eq_succ_iff]
  refine ⟨by rw [flawTallyHigh_apply D hD ⟨D - 2, by omega⟩]; simp, fun j hlt ↦ ?_⟩
  rw [flawTallyHigh_apply D hD j]; simp only [Fin.lt_def] at hlt
  simp [show ¬ (j.1 < D - 2) by omega, show j.1 ≠ D - 2 by omega]

/-- General `D ≥ 2` non-monotonicity flaw of `3+3`: for every `D ≥ 2` and `r : ℕ`,
`flawTallyLow D hD` and `flawTallyHigh D hD` are reachable terminal tallies related by
`StepTherapeutic.exch` (hence in `leOne D` and `leR D r`), yet the safer tally receives a
strictly lower dose recommendation. -/
theorem threePlusThree_nonmonotone_flaw (D : ℕ) [NeZero D] (hD : 2 ≤ D) (r : ℕ) :
    Exec33 D (flawTallyLow D hD) none ∧ Exec33 D (flawTallyHigh D hD) none ∧
      StepTherapeutic D (flawTallyLow D hD) (flawTallyHigh D hD) ∧
      leOne D (flawTallyLow D hD) (flawTallyHigh D hD) ∧
      leR D r (flawTallyLow D hD) (flawTallyHigh D hD) ∧
      finRec33 (flawTallyHigh D hD) < finRec33 (flawTallyLow D hD) := by
  have hstep := stepTherapeutic_flawTally D hD
  have hone : leOne D (flawTallyLow D hD) (flawTallyHigh D hD) := leOne_of_step (Or.inr hstep)
  refine ⟨exec33_flawTallyLow D hD, exec33_flawTallyHigh D hD, hstep, hone,
    leOne_le_leR r hone, ?_⟩
  rw [finRec33_flawTallyHigh D hD, finRec33_flawTallyLow D hD]
  simp only [Fin.lt_def, Fin.val_last]; omega

/-- Specialization of the `3+3` non-monotonicity flaw to `D = 2`:
`(1/6, 1/6) ⪯_{exch₁₂} (0/6, 2/6)` with terminal recommendations `2 > 1`. -/
theorem threePlusThree_nonmonotone_flaw_two (r : ℕ) :
    let qLow : Fin 2 → Tally := ![Tally.mk 1 6 (by decide), Tally.mk 1 6 (by decide)]
    let qHigh : Fin 2 → Tally := ![Tally.mk 0 6 (by decide), Tally.mk 2 6 (by decide)]
    Exec33 2 qLow none ∧ Exec33 2 qHigh none ∧
      StepTherapeutic 2 qLow qHigh ∧ leR 2 r qLow qHigh ∧
      finRec33 qLow = 2 ∧ finRec33 qHigh = 1 := by
  have hLowEq : (![Tally.mk 1 6 (by decide), Tally.mk 1 6 (by decide)] : Fin 2 → Tally) =
      flawTallyLow 2 le_rfl := by
    funext j; rw [flawTallyLow_apply 2 le_rfl j]; fin_cases j <;> rfl
  have hHighEq : (![Tally.mk 0 6 (by decide), Tally.mk 2 6 (by decide)] : Fin 2 → Tally) =
      flawTallyHigh 2 le_rfl := by
    funext j; rw [flawTallyHigh_apply 2 le_rfl j]; fin_cases j <;> rfl
  obtain ⟨heL, heH, hst, _, hleR, _⟩ := threePlusThree_nonmonotone_flaw 2 le_rfl r
  refine ⟨hLowEq ▸ heL, hHighEq ▸ heH, hLowEq ▸ hHighEq ▸ hst, hLowEq ▸ hHighEq ▸ hleR,
    by rw [hLowEq, finRec33_flawTallyLow 2 le_rfl]; rfl,
    by rw [hHighEq, finRec33_flawTallyHigh 2 le_rfl]; rfl⟩

/-- Second `D = 2` non-monotonicity exception of `3+3`: active state `(1/6, 1/3)` (rec `2`) and
terminal state `(0/6, 2/3)` (rec `1`) satisfy `(1/6, 1/3) ⪯_{exch₁₂} (0/6, 2/3)`. -/
theorem threePlusThree_second_flaw_two (r : ℕ) :
    let qAct : Fin 2 → Tally := ![Tally.mk 1 6 (by decide), Tally.mk 1 3 (by decide)]
    let qTerm : Fin 2 → Tally := ![Tally.mk 0 6 (by decide), Tally.mk 2 3 (by decide)]
    Exec33 2 qAct (some 1) ∧ Exec33 2 qTerm none ∧
      StepTherapeutic 2 qAct qTerm ∧ leR 2 r qAct qTerm ∧
      rec33OfState qAct (some 1) = 2 ∧ rec33OfState qTerm none = 1 := by
  let qAct : Fin 2 → Tally := ![Tally.mk 1 6 (by decide), Tally.mk 1 3 (by decide)]
  let qTerm : Fin 2 → Tally := ![Tally.mk 0 6 (by decide), Tally.mk 2 3 (by decide)]
  let b : Fin 2 → Tally := ![Tally.mk 0 5 (by decide), Tally.mk 1 2 (by decide)]
  let s1 : Fin 2 → Tally := 0 + singleTally (0 : Fin 2) (cohortTally 1)
  let s2 : Fin 2 → Tally := s1 + singleTally 0 (cohortTally 0)
  have hAct : Exec33 2 qAct (some 1) :=
    exec33_cohort_eq
      (exec33_cohort_eq (exec33_cohort_eq Exec33.init 1 s1 (some 0) rfl (by decide))
        0 s2 (some 1) rfl (by decide))
      1 qAct (some 1) (by funext j; fin_cases j <;> decide) (by decide)
  let t1 : Fin 2 → Tally := 0 + singleTally (0 : Fin 2) (cohortTally 0)
  let t2 : Fin 2 → Tally := t1 + singleTally 1 (cohortTally 2)
  have hTerm : Exec33 2 qTerm none :=
    exec33_cohort_eq
      (exec33_cohort_eq (exec33_cohort_eq Exec33.init 0 t1 (some 1) rfl (by decide))
        2 t2 (some 0) rfl (by decide))
      0 qTerm none (by funext j; fin_cases j <;> decide) (by decide)
  have hStep : StepTherapeutic 2 qAct qTerm := by
    rw [show qAct = b + pairTally (0 : Fin 2) 1 Tally.toxOne Tally.tol by
          funext j; fin_cases j <;> decide,
      show qTerm = b + pairTally (0 : Fin 2) 1 Tally.tol Tally.toxOne by
          funext j; fin_cases j <;> decide]
    exact StepTherapeutic.exch b 0 1 (by decide)
  refine ⟨hAct, hTerm, hStep, leOne_le_leR r (leOne_of_step (Or.inr hStep)), rfl, by decide⟩

end NonMonotonicityFlaw

/-! ### 4. Exact `D = 2` and `D = 3` Enumeration Counts and Functional Consistency -/

section ConcreteCounts

/-- `O(D)` trie-backed lookup for the `3+3` dose recommendation of a tally vector `q`, returning
`none` outside the accessible domain. -/
def lookup33 (D : ℕ) [NeZero D] (q : Fin D → Tally) : Option (Fin (D + 1)) :=
  TallyTrie.lookup (reachableTrie33 D) q

/-- Partial dose-recommendation map of the `D = 2` `3+3` protocol on `Fin 2 → Tally`. -/
def rec33Two (q : Fin 2 → Tally) : Option (Fin 3) := lookup33 2 q
/-- Partial dose-recommendation map of the `D = 3` `3+3` protocol on `Fin 3 → Tally`. -/
def rec33Three (q : Fin 3 → Tally) : Option (Fin 4) := lookup33 3 q
/-- `(q, r) ∈ accessibleEntries33 D` if and only if `lookup33 D q = some r`. -/
theorem mem_accessibleEntries33_iff {D : ℕ} [NeZero D] {q : Fin D → Tally} {r : Fin (D + 1)} :
    (q, r) ∈ accessibleEntries33 D ↔ lookup33 D q = some r :=
  TallyTrie.mem_toList_iff (buildTrie33Aux_matches (2 * D) (0 : Fin D → Tally) 0).1

/-- Tree-level checker verifying every reachable state `(q, st)` agrees with
`TallyTrie.lookup tr q`. -/
def checkConsistent33Aux {D : ℕ} (tr : TallyTrie (Fin (D + 1)) D) :
    ℕ → (Fin D → Tally) → Fin D → Bool
  | 0, q, d => decide (TallyTrie.lookup tr q = some d.succ)
  | fuel + 1, q, d =>
    decide (TallyTrie.lookup tr q = some d.succ) &&
      cohortOutcomes.all fun k ↦
        let q' := addCohortAt q d k
        match nextDose33 D q' d with
        | none => decide (TallyTrie.lookup tr q' = some (finRec33 q'))
        | some d' => checkConsistent33Aux tr fuel q' d'

private theorem checkConsistent33Aux_sound {D : ℕ} (tr : TallyTrie (Fin (D + 1)) D) :
    ∀ (fuel : ℕ) (q : Fin D → Tally) (d : Fin D),
      checkConsistent33Aux tr fuel q d = true →
      ∀ s ∈ reachableStates33Aux fuel q d,
        TallyTrie.lookup tr s.1 = some (rec33OfState s.1 s.2)
  | 0, q, d, hchk, s, hs => by
    simp only [reachableStates33Aux, List.mem_singleton] at hs
    rw [hs]; exact decide_eq_true_eq.mp hchk
  | fuel + 1, q, d, hchk, s, hs => by
    simp only [checkConsistent33Aux, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
    simp only [reachableStates33Aux, List.mem_cons, List.mem_flatMap] at hs
    rcases hs with rfl | ⟨k, hk, hsub⟩
    · exact hchk.1
    · have hkchk := hchk.2 k hk
      cases hnd : nextDose33 D (addCohortAt q d k) d with
      | none => rw [hnd] at hsub hkchk; simp only [List.mem_singleton] at hsub
                rw [hsub]; exact decide_eq_true_eq.mp hkchk
      | some d' =>
        rw [hnd] at hsub hkchk; exact checkConsistent33Aux_sound tr fuel _ d' hkchk s hsub

private theorem lookup33_isSome_iff {D : ℕ} [NeZero D] (q : Fin D → Tally) :
    (lookup33 D q).isSome ↔ ∃ st, Exec33 D q st := by
  change (TallyTrie.lookup (reachableTrie33 D) q).isSome = true ↔ _
  rw [reachableTrie33, (buildTrie33Aux_matches (2 * D) (0 : Fin D → Tally) 0).2.1 q]
  exact ⟨fun ⟨st, h⟩ ↦ ⟨st, mem_reachableStates33_iff.mp h⟩,
    fun ⟨st, h⟩ ↦ ⟨st, mem_reachableStates33_iff.mpr h⟩⟩

/-- The `D = 2` `3+3` protocol has exactly `46` terminal paths. -/
theorem terminalPaths33_two_length : (terminalPaths33 2).length = 46 := by
  rw [terminalPaths33, paths33Aux_length]; decide
/-- The `D = 2` `3+3` protocol has exactly `42` deduplicated `(tally, recommendation)` entries. -/
theorem accessibleEntries33_two_length : (accessibleEntries33 2).length = 42 := by
  rw [accessibleEntries33, TallyTrie.toList_length]; decide
/-- The `D = 2` `3+3` protocol has exactly `42` accessible tallies. -/
theorem accessibleTallies33_two_length : (accessibleTallies33 2).length = 42 := by
  rw [accessibleTallies33, List.length_map, accessibleEntries33_two_length]
/-- The `D = 3` `3+3` protocol has exactly `154` terminal paths. -/
theorem terminalPaths33_three_length : (terminalPaths33 3).length = 154 := by
  rw [terminalPaths33, paths33Aux_length]; decide
/-- The `D = 3` `3+3` protocol has exactly `136` deduplicated `(tally, recommendation)` entries. -/
theorem accessibleEntries33_three_length : (accessibleEntries33 3).length = 136 := by
  rw [accessibleEntries33, TallyTrie.toList_length]; decide
/-- The `D = 3` `3+3` protocol has exactly `136` accessible tallies. -/
theorem accessibleTallies33_three_length : (accessibleTallies33 3).length = 136 := by
  rw [accessibleTallies33, List.length_map, accessibleEntries33_three_length]

private theorem checkConsistent33_two :
    checkConsistent33Aux (reachableTrie33 2) 4 0 0 = true := by decide
private theorem checkConsistent33_three :
    checkConsistent33Aux (reachableTrie33 3) 6 0 0 = true := by decide

/-- On every reachable `D = 2` state `(q, st)`, `rec33Two q = some (rec33OfState q st)`. -/
theorem rec33Two_eq_of_exec {q : Fin 2 → Tally} {st : Option (Fin 2)} (h : Exec33 2 q st) :
    rec33Two q = some (rec33OfState q st) :=
  checkConsistent33Aux_sound (reachableTrie33 2) 4 0 0 checkConsistent33_two (q, st)
    (mem_reachableStates33_iff.mpr h)
/-- Functional consistency at `D = 2`: every accessible tally gets a unique recommendation. -/
theorem accessibleEntries33_consistent_two {q : Fin 2 → Tally} {st₁ st₂ : Option (Fin 2)}
    (h₁ : Exec33 2 q st₁) (h₂ : Exec33 2 q st₂) : rec33OfState q st₁ = rec33OfState q st₂ :=
  Option.some.inj ((rec33Two_eq_of_exec h₁).symm.trans (rec33Two_eq_of_exec h₂))
/-- Domain characterization of `rec33Two`: `rec33Two q` is `some` iff `q` is reachable. -/
theorem rec33Two_isSome_iff (q : Fin 2 → Tally) :
    (rec33Two q).isSome ↔ ∃ st, Exec33 2 q st := lookup33_isSome_iff q
/-- On every reachable `D = 3` state `(q, st)`, `rec33Three q = some (rec33OfState q st)`. -/
theorem rec33Three_eq_of_exec {q : Fin 3 → Tally} {st : Option (Fin 3)} (h : Exec33 3 q st) :
    rec33Three q = some (rec33OfState q st) :=
  checkConsistent33Aux_sound (reachableTrie33 3) 6 0 0 checkConsistent33_three (q, st)
    (mem_reachableStates33_iff.mpr h)
/-- Functional consistency at `D = 3`: every accessible tally gets a unique recommendation. -/
theorem accessibleEntries33_consistent_three {q : Fin 3 → Tally} {st₁ st₂ : Option (Fin 3)}
    (h₁ : Exec33 3 q st₁) (h₂ : Exec33 3 q st₂) : rec33OfState q st₁ = rec33OfState q st₂ :=
  Option.some.inj ((rec33Three_eq_of_exec h₁).symm.trans (rec33Three_eq_of_exec h₂))
/-- Domain characterization of `rec33Three`: `rec33Three q` is `some` iff `q` is reachable. -/
theorem rec33Three_isSome_iff (q : Fin 3 → Tally) :
    (rec33Three q).isSome ↔ ∃ st, Exec33 3 q st := lookup33_isSome_iff q

end ConcreteCounts

/-! ### 5. Exact `3+3` Recommendation Probabilities -/

section Probabilities

/-- Product likelihood weight `∏_j p_j^{t_j} (1 - p_j)^{u_j}` of a dosewise tally vector `q`. -/
def tallyWeight {D : ℕ} (p : Fin D → ℝ) (q : Fin D → Tally) : ℝ :=
  ∏ j : Fin D, (p j) ^ (q j).tox * (1 - p j) ^ (q j).tolerated
@[simp] theorem tallyWeight_zero {D : ℕ} (p : Fin D → ℝ) :
    tallyWeight p (0 : Fin D → Tally) = 1 := by simp [tallyWeight]
/-- Exact probability of a single terminal `3+3` path under dosewise toxicity probabilities `p`. -/
def pathProb33 {D : ℕ} (p : Fin D → ℝ) (path : Path33 D) : ℝ :=
  (path.mult : ℝ) * ∏ j : Fin D, (p j) ^ (path.tally j).tox * (1 - p j) ^ (path.tally j).tolerated
theorem pathProb33_eq_mul_tallyWeight {D : ℕ} (p : Fin D → ℝ) (path : Path33 D) :
    pathProb33 p path = (path.mult : ℝ) * tallyWeight p path.tally := rfl
/-- Exact probability that the `D`-dose `3+3` protocol recommends dose `d : Fin (D + 1)` under
dosewise toxicity probability vector `p : Fin D → ℝ`. -/
def recProb33 (D : ℕ) [NeZero D] (p : Fin D → ℝ) (d : Fin (D + 1)) : ℝ :=
  (((terminalPaths33 D).filter fun path ↦ path.recDose == d).map (pathProb33 p)).sum

private theorem tallyWeight_addCohortAt {D : ℕ} (p : Fin D → ℝ)
    (q : Fin D → Tally) (d : Fin D) (k : Fin 4) :
    tallyWeight p (addCohortAt q d k) =
      tallyWeight p q * ((p d) ^ k.1 * (1 - p d) ^ (3 - k.1)) := by
  dsimp only [tallyWeight]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d)]
  have hrest :
      ∏ j ∈ Finset.univ.erase d,
        (p j) ^ (addCohortAt q d k j).tox * (1 - p j) ^ (addCohortAt q d k j).tolerated =
      ∏ j ∈ Finset.univ.erase d, (p j) ^ (q j).tox * (1 - p j) ^ (q j).tolerated :=
    Finset.prod_congr rfl fun j hj ↦ by simp [addCohortAt_apply_ne _ (Finset.mem_erase.mp hj).1]
  rw [hrest]; simp only [addCohortAt_apply_same, Tally.add_tox, Tally.tolerated_add,
    cohortTally_tox, cohortTally_tolerated, pow_add]; ring

private theorem sum_paths33Aux_pathProb {D : ℕ} (p : Fin D → ℝ) :
    ∀ (fuel : ℕ) (q : Fin D → Tally) (d : Fin D) (mult : ℕ),
      ValidState33 q d → remainingCohorts q ≤ fuel →
      ((paths33Aux fuel q d mult).map (pathProb33 p)).sum = (mult : ℝ) * tallyWeight p q
  | 0, q, d, _, hv, hfuel => by have := hv.remainingCohorts_step 0; omega
  | fuel + 1, q, d, mult, hv, hfuel => by
    have hbranch : ∀ k : Fin 4,
        ((match nextDose33 D (addCohortAt q d k) d with
          | none =>
            [Path33.mk (addCohortAt q d k) (mult * Nat.choose 3 k.1) (finRec33 (addCohortAt q d k))]
          | some d' => paths33Aux fuel (addCohortAt q d k) d' (mult * Nat.choose 3 k.1)).map
            (pathProb33 p)).sum =
        (mult * Nat.choose 3 k.1 : ℝ) * tallyWeight p (addCohortAt q d k) := fun k ↦ by
      cases hnd : nextDose33 D (addCohortAt q d k) d with
      | none => simp [pathProb33_eq_mul_tallyWeight]
      | some d' =>
        simpa [Nat.cast_mul] using sum_paths33Aux_pathProb p fuel _ d' (mult * Nat.choose 3 k.1)
          (hv.step_some k hnd) (by have := hv.remainingCohorts_step k; omega)
    simp only [paths33Aux, cohortOutcomes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_append, List.sum_append]
    rw [hbranch 0, hbranch 1, hbranch 2, hbranch 3]
    simp only [tallyWeight_addCohortAt, Fin.val_zero, Fin.val_one]
    rw [show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      show (Nat.choose 3 0 : ℝ) = 1 by norm_num, show (Nat.choose 3 1 : ℝ) = 3 by norm_num,
      show (Nat.choose 3 2 : ℝ) = 3 by norm_num, show (Nat.choose 3 3 : ℝ) = 1 by norm_num]
    ring

/-- Sum of all terminal path probabilities of `3+3` equals `1` for all `D ≥ 1` and `p`. -/
theorem sum_terminalPaths33_pathProb (D : ℕ) [NeZero D] (p : Fin D → ℝ) :
    ((terminalPaths33 D).map (pathProb33 p)).sum = 1 := by
  simpa [terminalPaths33] using sum_paths33Aux_pathProb p (2 * D) 0 0 1 (validState33_init D)
    (by rw [remainingCohorts_zero])

private theorem sum_filter_eq_sum {α : Type*} {n : ℕ} (l : List α) (f : α → Fin n) (w : α → ℝ) :
    ∑ r : Fin n, ((l.filter fun x ↦ f x == r).map w).sum = (l.map w).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
    have hsplit : ∀ r : Fin n,
        (((if (f x == r) = true then x :: xs.filter (fun y ↦ f y == r)
          else xs.filter (fun y ↦ f y == r)).map w).sum) =
        (if r = f x then w x else 0) + ((xs.filter fun y ↦ f y == r).map w).sum := fun r ↦ by
      by_cases hr : r = f x
      · subst hr; simp
      · simp [hr, beq_eq_false_iff_ne.mpr (Ne.symm hr)]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- General probability conservation for `3+3`: for every `D ≥ 1` and every dosewise toxicity
vector `p : Fin D → ℝ`, the recommendation probabilities sum to `1`. -/
theorem sum_recProb33_eq_one (D : ℕ) [NeZero D] (p : Fin D → ℝ) :
    ∑ d : Fin (D + 1), recProb33 D p d = 1 := by
  dsimp only [recProb33]
  rw [sum_filter_eq_sum (terminalPaths33 D) (fun path ↦ path.recDose) (pathProb33 p)]
  exact sum_terminalPaths33_pathProb D p
/-- Nonnegativity of `pathProb33` for `p_j ∈ [0, 1]`. -/
theorem pathProb33_nonneg {D : ℕ} {p : Fin D → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (path : Path33 D) : 0 ≤ pathProb33 p path :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun j _ ↦
    mul_nonneg (pow_nonneg (hp j).1 _) (pow_nonneg (sub_nonneg.mpr (hp j).2) _))
/-- Nonnegativity of `recProb33 D p d` whenever every `p_j ∈ [0, 1]`. -/
theorem recProb33_nonneg (D : ℕ) [NeZero D] {p : Fin D → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (d : Fin (D + 1)) : 0 ≤ recProb33 D p d := by
  refine List.sum_nonneg fun x hx ↦ ?_
  obtain ⟨path, _, rfl⟩ := List.mem_map.mp hx; exact pathProb33_nonneg hp path
/-- Every recommendation probability of `3+3` is bounded above by `1` whenever `p_j ∈ [0, 1]`. -/
theorem recProb33_le_one (D : ℕ) [NeZero D] {p : Fin D → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (d : Fin (D + 1)) : recProb33 D p d ≤ 1 := by
  rw [← sum_recProb33_eq_one D p]
  exact Finset.single_le_sum (fun r _ ↦ recProb33_nonneg D hp r) (Finset.mem_univ d)

/-- Exact rational probability of a single terminal `3+3` path. -/
def pathProb33Q {D : ℕ} (p : Fin D → ℚ) (path : Path33 D) : ℚ :=
  (path.mult : ℚ) * ∏ j : Fin D, (p j) ^ (path.tally j).tox * (1 - p j) ^ (path.tally j).tolerated
/-- Exact rational recommendation probability of the `D`-dose `3+3` protocol. -/
def recProb33Q (D : ℕ) [NeZero D] (p : Fin D → ℚ) (d : Fin (D + 1)) : ℚ :=
  (((terminalPaths33 D).filter fun path ↦ path.recDose == d).map (pathProb33Q p)).sum

private theorem rat_cast_pow (x : ℚ) (n : ℕ) : ((x ^ n : ℚ) : ℝ) = (x : ℝ) ^ n := by
  induction n with | zero => simp | succ _ ih => simp [pow_succ, ih]
private theorem rat_cast_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    ((∏ i ∈ s, f i : ℚ) : ℝ) = ∏ i ∈ s, (f i : ℝ) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ ha ih => simp [ha, ih]
private theorem rat_cast_list_sum (l : List ℚ) : ((l.sum : ℚ) : ℝ) = (l.map (↑· : ℚ → ℝ)).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Casting `pathProb33Q p path` from `ℚ` to `ℝ` recovers `pathProb33 (fun j ↦ (p j : ℝ)) path`. -/
theorem pathProb33Q_cast {D : ℕ} (p : Fin D → ℚ) (path : Path33 D) :
    (pathProb33Q p path : ℝ) = pathProb33 (fun j ↦ (p j : ℝ)) path := by
  dsimp only [pathProb33Q, pathProb33]
  rw [Rat.cast_mul, Rat.cast_natCast, rat_cast_finset_prod]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Rat.cast_mul, rat_cast_pow, rat_cast_pow, Rat.cast_sub, Rat.cast_one]
/-- Casting `recProb33Q D p d` from `ℚ` to `ℝ` recovers `recProb33 D (fun j ↦ (p j : ℝ)) d`. -/
theorem recProb33Q_cast (D : ℕ) [NeZero D] (p : Fin D → ℚ) (d : Fin (D + 1)) :
    (recProb33Q D p d : ℝ) = recProb33 D (fun j ↦ (p j : ℝ)) d := by
  dsimp only [recProb33Q, recProb33]; rw [rat_cast_list_sum, List.map_map]
  congr 1; exact List.map_congr_left fun path _ ↦ pathProb33Q_cast p path

/-- Exact rational approximation of the simulated 3-dose toxicity probability vector
`(0.04848889, 0.20331388, 0.5)`. -/
def simToxProb33Q : Fin 3 → ℚ := ![4848889 / 100000000, 20331388 / 100000000, 1 / 2]
/-- Real-valued version of `simToxProb33Q`. -/
def simToxProb33 : Fin 3 → ℝ := fun j ↦ (simToxProb33Q j : ℝ)
/-- Tabulated 3-dose `3+3` recommendation probabilities
`(0.02710926, 0.3361197, 0.5619761, 0.07479493)`. -/
noncomputable def appendixBTarget33 : Fin 4 → ℝ :=
  ![2710926 / 100000000, 3361197 / 10000000, 5619761 / 10000000, 7479493 / 100000000]

private def simDenomAt : Fin 3 → ℕ | ⟨0, _⟩ => 10 ^ 8 | ⟨1, _⟩ => 10 ^ 8 | ⟨2, _⟩ => 2
private def simToxNumAt : Fin 3 → ℕ | ⟨0, _⟩ => 4848889 | ⟨1, _⟩ => 20331388 | ⟨2, _⟩ => 1
private def simTolNumAt (j : Fin 3) : ℕ := simDenomAt j - simToxNumAt j
private def simPathNum33 (path : Path33 3) : ℕ :=
  path.mult *
    (simToxNumAt 0 ^ (path.tally 0).tox * simTolNumAt 0 ^ (path.tally 0).tolerated *
      simDenomAt 0 ^ (6 - (path.tally 0).total)) *
    (simToxNumAt 1 ^ (path.tally 1).tox * simTolNumAt 1 ^ (path.tally 1).tolerated *
      simDenomAt 1 ^ (6 - (path.tally 1).total)) *
    (simToxNumAt 2 ^ (path.tally 2).tox * simTolNumAt 2 ^ (path.tally 2).tolerated *
      simDenomAt 2 ^ (6 - (path.tally 2).total))
private def simRecNum33Aux (target : Fin (3 + 1)) : ℕ → (Fin 3 → Tally) → Fin 3 → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, q, d, mult =>
    cohortOutcomes.foldl (fun acc k ↦
      let q' := addCohortAt q d k
      let mult' := mult * Nat.choose 3 k.1
      acc + match nextDose33 3 q' d with
        | none => if finRec33 q' == target then simPathNum33 ⟨q', mult', finRec33 q'⟩ else 0
        | some d' => simRecNum33Aux target fuel q' d' mult') 0
private def simRecNum33 (d : Fin 4) : ℕ := simRecNum33Aux d 6 0 0 1
private def simCommonDenom33 : ℕ := simDenomAt 0 ^ 6 * simDenomAt 1 ^ 6 * simDenomAt 2 ^ 6
private def appendixBTargetNum33 : Fin 4 → ℕ := ![2710926, 33611970, 56197610, 7479493]

private theorem simRecNum33Aux_eq_list_sum (target : Fin (3 + 1)) :
    ∀ (fuel : ℕ) (q : Fin 3 → Tally) (d : Fin 3) (mult : ℕ),
      (((paths33Aux fuel q d mult).filter fun path : Path33 3 ↦ path.recDose == target).map
        simPathNum33).sum = simRecNum33Aux target fuel q d mult
  | 0, _, _, _ => rfl
  | fuel + 1, q, d, mult => by
    simp only [paths33Aux, simRecNum33Aux, list_filter_flatMap, list_sum_flatMap,
      list_foldl_add_eq_sum]
    congr 1; refine List.map_congr_left fun k _ ↦ ?_
    cases nextDose33 3 (addCohortAt q d k) d with
    | none => by_cases h : (finRec33 (addCohortAt q d k) == target) = true <;> simp [h]
    | some d' => exact simRecNum33Aux_eq_list_sum target fuel _ d' _

private theorem simToxProb33_eq_div (j : Fin 3) :
    simToxProb33 j = (simToxNumAt j : ℝ) / (simDenomAt j : ℝ) ∧
      1 - simToxProb33 j = (simTolNumAt j : ℝ) / (simDenomAt j : ℝ) := by
  fin_cases j <;> simp [simToxProb33, simToxProb33Q, simToxNumAt, simTolNumAt, simDenomAt] <;>
    norm_num

private theorem pathProb33_sim_eq_div {path : Path33 3} (h : path ∈ terminalPaths33 3) :
    pathProb33 simToxProb33 path = (simPathNum33 path : ℝ) / (simCommonDenom33 : ℝ) := by
  have hfactor : ∀ j : Fin 3,
      (simToxProb33 j) ^ (path.tally j).tox * (1 - simToxProb33 j) ^ (path.tally j).tolerated =
      ((simToxNumAt j ^ (path.tally j).tox * simTolNumAt j ^ (path.tally j).tolerated *
        simDenomAt j ^ (6 - (path.tally j).total) : ℕ) : ℝ) / ((simDenomAt j ^ 6 : ℕ) : ℝ) := by
    intro j
    have hden_pos : (0 : ℝ) < (simDenomAt j : ℝ) := by fin_cases j <;> norm_num [simDenomAt]
    have hpow6 : (simDenomAt j : ℝ) ^ (path.tally j).tox *
        (simDenomAt j : ℝ) ^ (path.tally j).tolerated *
        (simDenomAt j : ℝ) ^ (6 - (path.tally j).total) = (simDenomAt j : ℝ) ^ 6 := by
      rw [← pow_add, (path.tally j).tox_add_tolerated, ← pow_add,
        Nat.add_sub_of_le (path_total_le_six h j)]
    obtain ⟨hp1, hp2⟩ := simToxProb33_eq_div j
    rw [hp2, hp1, div_pow, div_pow, ← mul_div_mul_comm]
    push_cast; rw [← hpow6, div_eq_div_iff (by positivity) (by positivity)]; ring
  dsimp only [pathProb33, simPathNum33, simCommonDenom33]
  rw [Fin.prod_univ_three, hfactor 0, hfactor 1, hfactor 2]; push_cast; ring

private theorem recProb33_sim_eq_div (d : Fin 4) :
    recProb33 3 simToxProb33 d = (simRecNum33 d : ℝ) / (simCommonDenom33 : ℝ) := by
  dsimp only [recProb33, simRecNum33]
  rw [← simRecNum33Aux_eq_list_sum d 6 0 0 1,
    List.map_congr_left (g := fun path ↦ (simPathNum33 path : ℝ) / (simCommonDenom33 : ℝ))
      fun path hmem ↦ pathProb33_sim_eq_div (List.mem_filter.mp hmem).1]
  have hsum : ∀ l : List (Path33 3),
      (l.map fun path ↦ (simPathNum33 path : ℝ) / (simCommonDenom33 : ℝ)).sum =
        ((l.map simPathNum33).sum : ℝ) / (simCommonDenom33 : ℝ) := fun l ↦ by
    induction l with | nil => simp | cons _ _ ih => simp [ih, add_div]
  exact hsum _

private theorem simRecNum33_appendixB_nat_bounds :
    ∀ d : Fin 4,
      appendixBTargetNum33 d * simCommonDenom33 <
          simRecNum33 d * 10 ^ 8 + 100 * simCommonDenom33 ∧
        simRecNum33 d * 10 ^ 8 <
          appendixBTargetNum33 d * simCommonDenom33 + 100 * simCommonDenom33 := by decide

private theorem appendixBTarget33_eq_div (d : Fin 4) :
    appendixBTarget33 d = (appendixBTargetNum33 d : ℝ) / (10 ^ 8 : ℝ) := by
  fin_cases d <;> simp [appendixBTarget33, appendixBTargetNum33] <;> norm_num

/-- Numerical verification of the exact 3-dose `3+3` recommendation probabilities: at
`p = (0.04848889, 0.20331388, 0.5)`, `recProb33 3 simToxProb33` (equivalently
`recProb33Q 3 simToxProb33Q`) agrees with `(0.02710926, 0.3361197, 0.5619761, 0.07479493)`
within `10⁻⁶`. -/
theorem recProb33_appendixB_approx (d : Fin 4) :
    |recProb33 3 simToxProb33 d - appendixBTarget33 d| < (1 : ℝ) / 10 ^ 6 := by
  rw [recProb33_sim_eq_div d, appendixBTarget33_eq_div d]
  obtain ⟨hlo, hhi⟩ := simRecNum33_appendixB_nat_bounds d
  have hDpos : (0 : ℝ) < (simCommonDenom33 : ℝ) :=
    Nat.cast_pos.mpr (show 0 < simCommonDenom33 by decide)
  have h10pos : (0 : ℝ) < (10 ^ 8 : ℝ) := by norm_num
  have hloR : (appendixBTargetNum33 d : ℝ) * (simCommonDenom33 : ℝ) <
      (simRecNum33 d : ℝ) * (10 ^ 8 : ℝ) + 100 * (simCommonDenom33 : ℝ) := by exact_mod_cast hlo
  have hhiR : (simRecNum33 d : ℝ) * (10 ^ 8 : ℝ) <
      (appendixBTargetNum33 d : ℝ) * (simCommonDenom33 : ℝ) + 100 * (simCommonDenom33 : ℝ) := by
    exact_mod_cast hhi
  have hdiff : (simRecNum33 d : ℝ) / (simCommonDenom33 : ℝ) -
      (appendixBTargetNum33 d : ℝ) / (10 ^ 8 : ℝ) =
      ((simRecNum33 d : ℝ) * (10 ^ 8 : ℝ) -
        (appendixBTargetNum33 d : ℝ) * (simCommonDenom33 : ℝ)) /
        ((simCommonDenom33 : ℝ) * (10 ^ 8 : ℝ)) := by field_simp
  have hbound : (100 * (simCommonDenom33 : ℝ)) / ((simCommonDenom33 : ℝ) * (10 ^ 8 : ℝ)) =
      (1 : ℝ) / 10 ^ 6 := by field_simp; ring
  have hpos := mul_pos hDpos h10pos
  rw [hdiff, abs_lt]
  refine ⟨?_, ?_⟩
  · rw [← hbound, ← neg_div]; exact div_lt_div_of_pos_right (by linarith) hpos
  · rw [← hbound]; exact div_lt_div_of_pos_right (by linarith) hpos

end Probabilities

end Papers.arxiv_2507_01370
