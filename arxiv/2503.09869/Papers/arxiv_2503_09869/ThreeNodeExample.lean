module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Dehghan Tarzjani, Bhaskar
   Krishnamachari, "Computing the Saturation Throughput for Heterogeneous p-CSMA in a General
   Wireless Network", arXiv:2503.09869 (v1), https://arxiv.org/abs/2503.09869, DOI:
   https://doi.org/10.1109/ICCCN65249.2025.11133870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09869.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Node Non-Complete Conflict Graph Example

This module formalizes the worked 3-node path conflict graph example (`0 - 1 - 2`) with packet
duration $T = 2$ and idle slot duration $\sigma = 1$ from Tarzjani and Krishnamachari, including:

1. The 3-node non-complete conflict graph `pathThreeGraph` and its exact neighbor sets.
2. The 8-slot CSMA execution trace illustrating idle, successful, collision, and spatial-reuse
   slots.
3. The exact $8 \times 8$ Markov transition matrix `transMatrix pathThreeGraph p 2`.
4. The closed-form stationary distribution $\pi(s) = w(s)/Z$, state-conditional success
   probabilities $R_i(s)$, and exact saturation throughput expressions `threeNodeRate0`,
   `threeNodeRate1`, and `threeNodeRate2`.
5. Exact symbolic comparison at $p = (1/2, 1/2, 1/2)$ showing strict underestimation by both
   renewal-theory formulas ($2/15 < 2/5 < 6/13$).

## Main declarations

* `Papers.arxiv_2503_09869.pathThreeGraph`: the 3-node path conflict graph `0 - 1 - 2`.
* `Papers.arxiv_2503_09869.state3`, `Papers.arxiv_2503_09869.tx3`: state and transmission
  vector constructors on `Fin 3`.
* `Papers.arxiv_2503_09869.traceSlotState`, `Papers.arxiv_2503_09869.traceSlotAttempt`,
  `Papers.arxiv_2503_09869.traceSlotSuccess`: the 8-slot CSMA trajectory for $T = 2$.
* `Papers.arxiv_2503_09869.threeNodeZ`, `Papers.arxiv_2503_09869.threeNodeRate0`,
  `Papers.arxiv_2503_09869.threeNodeRate1`, `Papers.arxiv_2503_09869.threeNodeRate2`:
  partition function and closed-form saturation throughput rates for $T = 2$.
* `Papers.arxiv_2503_09869.threeNodeStationary`: exact $T = 2$ Markov stationary distribution.

## Source correspondence

* `new_main.tex` Section III (`fig:3nodes_non_com`, `fig:slot_outcomes`, lines 198–215):
  3-node non-complete topology and 8-slot outcome trace.
* `new_main.tex` Section V (`fig:MarkoveExample`, eqs. `(19)`–`(21)`, `eqn:3rates`,
  lines 484–552): $8 \times 8$ transition matrix, stationary distribution, and closed-form
  saturation throughput rates.
* `new_main.tex` Section IV & VII (`eqREN1`, `eqREN2`, Table 1): comparison between exact
  Markov saturation throughput and renewal-theory expressions.

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2503_09869

noncomputable section

section ConflictGraph

/-- The 3-node non-complete path conflict graph `0 - 1 - 2` (`fig:3nodes_non_com`). -/
def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨by intro i h; fin_cases i <;> simp at h⟩

instance instDecidableRelPathThreeGraphAdj : DecidableRel pathThreeGraph.Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))

@[simp]
lemma pathThreeGraph_adj_iff (i j : Fin 3) :
    pathThreeGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  unfold pathThreeGraph; rfl

/-- Nodes `0` and `2` do not interfere with each other in `pathThreeGraph`. -/
lemma pathThreeGraph_not_adj_zero_two : ¬ pathThreeGraph.Adj 0 2 := by
  decide

/-- The neighbor set of node `0` in `pathThreeGraph` is `{1}`. -/
theorem pathThreeGraph_neighborFinset_zero :
    pathThreeGraph.neighborFinset 0 = {1} := by
  decide

/-- The neighbor set of node `1` in `pathThreeGraph` is `{0, 2}`. -/
theorem pathThreeGraph_neighborFinset_one :
    pathThreeGraph.neighborFinset 1 = {0, 2} := by
  decide

/-- The neighbor set of node `2` in `pathThreeGraph` is `{1}`. -/
theorem pathThreeGraph_neighborFinset_two :
    pathThreeGraph.neighborFinset 2 = {1} := by
  decide

end ConflictGraph

section StateConstructors

/-- Construct a 3-node backoff state vector `(a₀, a₁, a₂) : Fin 3 → Fin 2` for $T = 2$. -/
def state3 (a₀ a₁ a₂ : Fin 2) : Fin 3 → Fin 2 :=
  ![a₀, a₁, a₂]

/-- Construct a 3-node transmission attempt vector `(b₀, b₁, b₂) : Fin 3 → Bool`. -/
def tx3 (b₀ b₁ b₂ : Bool) : Fin 3 → Bool :=
  ![b₀, b₁, b₂]

@[simp]
lemma state3_zero_idx (a₀ a₁ a₂ : Fin 2) : state3 a₀ a₁ a₂ 0 = a₀ := by
  unfold state3; rfl

@[simp]
lemma state3_one_idx (a₀ a₁ a₂ : Fin 2) : state3 a₀ a₁ a₂ 1 = a₁ := by
  unfold state3; rfl

@[simp]
lemma state3_two_idx (a₀ a₁ a₂ : Fin 2) : state3 a₀ a₁ a₂ 2 = a₂ := by
  unfold state3; rfl

@[simp]
lemma tx3_zero_idx (b₀ b₁ b₂ : Bool) : tx3 b₀ b₁ b₂ 0 = b₀ := by
  unfold tx3; rfl

@[simp]
lemma tx3_one_idx (b₀ b₁ b₂ : Bool) : tx3 b₀ b₁ b₂ 1 = b₁ := by
  unfold tx3; rfl

@[simp]
lemma tx3_two_idx (b₀ b₁ b₂ : Bool) : tx3 b₀ b₁ b₂ 2 = b₂ := by
  unfold tx3; rfl

@[simp]
lemma state3_eq_iff (a₀ a₁ a₂ c₀ c₁ c₂ : Fin 2) :
    state3 a₀ a₁ a₂ = state3 c₀ c₁ c₂ ↔ a₀ = c₀ ∧ a₁ = c₁ ∧ a₂ = c₂ :=
  ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1, congr_fun h 2⟩,
    fun ⟨h0, h1, h2⟩ ↦ by subst h0 h1 h2; rfl⟩

private lemma eligible_pathThreeGraph_zero_iff (a₀ a₁ a₂ : Fin 2) :
    eligible pathThreeGraph (state3 a₀ a₁ a₂) 0 ↔ a₀ = 0 ∧ a₁ = 0 := by
  simp only [eligible_iff, state3_zero_idx]
  constructor
  · rintro ⟨h0, hadj⟩
    exact ⟨h0, hadj 1 (by decide)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun j hj ↦ ?_⟩
    fin_cases j <;> simp_all

private lemma eligible_pathThreeGraph_one_iff (a₀ a₁ a₂ : Fin 2) :
    eligible pathThreeGraph (state3 a₀ a₁ a₂) 1 ↔ a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  simp only [eligible_iff, state3_one_idx]
  constructor
  · rintro ⟨h1, hadj⟩
    exact ⟨hadj 0 (by decide), h1, hadj 2 (by decide)⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h1, fun j hj ↦ ?_⟩
    fin_cases j <;> simp_all

private lemma eligible_pathThreeGraph_two_iff (a₀ a₁ a₂ : Fin 2) :
    eligible pathThreeGraph (state3 a₀ a₁ a₂) 2 ↔ a₁ = 0 ∧ a₂ = 0 := by
  simp only [eligible_iff, state3_two_idx]
  constructor
  · rintro ⟨h2, hadj⟩
    exact ⟨hadj 1 (by decide), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun j hj ↦ ?_⟩
    fin_cases j <;> simp_all

private lemma step_pathThreeGraph_state3 (a₀ a₁ a₂ : Fin 2) (b₀ b₁ b₂ : Bool) :
    step pathThreeGraph (state3 a₀ a₁ a₂) (tx3 b₀ b₁ b₂) =
      state3
        (if b₀ && (a₀ == 0) && (a₁ == 0) then 1 else 0)
        (if b₁ && (a₀ == 0) && (a₁ == 0) && (a₂ == 0) then 1 else 0)
        (if b₂ && (a₁ == 0) && (a₂ == 0) then 1 else 0) := by
  funext i
  fin_cases i
  · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl]
    by_cases h : b₀ && (a₀ == 0) && (a₁ == 0)
    · have ht : transmits pathThreeGraph (state3 a₀ a₁ a₂) (tx3 b₀ b₁ b₂) 0 := by
        rw [transmits_iff, eligible_pathThreeGraph_zero_iff]
        fin_cases a₀ <;> fin_cases a₁ <;> cases b₀ <;> simp_all
      rw [step_apply_of_transmits pathThreeGraph ht]
      simp [h]
    · have hnt : ¬ transmits pathThreeGraph (state3 a₀ a₁ a₂) (tx3 b₀ b₁ b₂) 0 := by
        rw [transmits_iff, eligible_pathThreeGraph_zero_iff]
        fin_cases a₀ <;> fin_cases a₁ <;> cases b₀ <;> simp_all
      rw [step_apply_of_not_transmits pathThreeGraph hnt]
      fin_cases a₀ <;> simp_all
  · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl]
    by_cases h : b₁ && (a₀ == 0) && (a₁ == 0) && (a₂ == 0)
    · have ht : transmits pathThreeGraph (state3 a₀ a₁ a₂) (tx3 b₀ b₁ b₂) 1 := by
        rw [transmits_iff, eligible_pathThreeGraph_one_iff]
        fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> cases b₁ <;> simp_all
      rw [step_apply_of_transmits pathThreeGraph ht]
      simp [h]
    · have hnt : ¬ transmits pathThreeGraph (state3 a₀ a₁ a₂) (tx3 b₀ b₁ b₂) 1 := by
        rw [transmits_iff, eligible_pathThreeGraph_one_iff]
        fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> cases b₁ <;> simp_all
      rw [step_apply_of_not_transmits pathThreeGraph hnt]
      fin_cases a₁ <;> simp_all
  · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]
    by_cases h : b₂ && (a₁ == 0) && (a₂ == 0)
    · have ht : transmits pathThreeGraph (state3 a₀ a₁ a₂) (tx3 b₀ b₁ b₂) 2 := by
        rw [transmits_iff, eligible_pathThreeGraph_two_iff]
        fin_cases a₁ <;> fin_cases a₂ <;> cases b₂ <;> simp_all
      rw [step_apply_of_transmits pathThreeGraph ht]
      simp [h]
    · have hnt : ¬ transmits pathThreeGraph (state3 a₀ a₁ a₂) (tx3 b₀ b₁ b₂) 2 := by
        rw [transmits_iff, eligible_pathThreeGraph_two_iff]
        fin_cases a₁ <;> fin_cases a₂ <;> cases b₂ <;> simp_all
      rw [step_apply_of_not_transmits pathThreeGraph hnt]
      fin_cases a₂ <;> simp_all

private lemma succeeds_pathThreeGraph_zero_iff
    (a₀ a₁ a₂ : Fin 2) (b₀ b₁ b₂ : Bool) :
    succeeds pathThreeGraph (state3 a₀ a₁ a₂) (tx3 b₀ b₁ b₂) 0 ↔
      a₀ = 0 ∧ a₁ = 0 ∧ b₀ = true ∧ ¬ (a₂ = 0 ∧ b₁ = true) := by
  rw [succeeds_iff_eligible_tx_false]
  simp only [eligible_pathThreeGraph_zero_iff, tx3_zero_idx]
  constructor
  · rintro ⟨⟨ha0, ha1⟩, hb0, hno⟩
    refine ⟨ha0, ha1, hb0, fun ⟨ha2, hb1⟩ ↦ ?_⟩
    have hel1 : eligible pathThreeGraph (state3 a₀ a₁ a₂) 1 :=
      (eligible_pathThreeGraph_one_iff a₀ a₁ a₂).mpr ⟨ha0, ha1, ha2⟩
    have := hno 1 (by decide) hel1
    simp [hb1] at this
  · rintro ⟨ha0, ha1, hb0, hnot⟩
    refine ⟨⟨ha0, ha1⟩, hb0, fun j hj helj ↦ ?_⟩
    fin_cases j
    · simp at hj
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl,
        eligible_pathThreeGraph_one_iff] at helj
      cases hb1 : b₁ with
      | false => rfl
      | true => exact False.elim (hnot ⟨helj.2.2, hb1⟩)
    · simp at hj

private lemma succeeds_pathThreeGraph_one_iff
    (a₀ a₁ a₂ : Fin 2) (b₀ b₁ b₂ : Bool) :
    succeeds pathThreeGraph (state3 a₀ a₁ a₂) (tx3 b₀ b₁ b₂) 1 ↔
      a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ b₀ = false ∧ b₁ = true ∧ b₂ = false := by
  rw [succeeds_iff_eligible_tx_false]
  simp only [eligible_pathThreeGraph_one_iff, tx3_one_idx]
  constructor
  · rintro ⟨⟨ha0, ha1, ha2⟩, hb1, hno⟩
    have hel0 : eligible pathThreeGraph (state3 a₀ a₁ a₂) 0 :=
      (eligible_pathThreeGraph_zero_iff a₀ a₁ a₂).mpr ⟨ha0, ha1⟩
    have hel2 : eligible pathThreeGraph (state3 a₀ a₁ a₂) 2 :=
      (eligible_pathThreeGraph_two_iff a₀ a₁ a₂).mpr ⟨ha1, ha2⟩
    exact ⟨ha0, ha1, ha2, hno 0 (by decide) hel0, hb1, hno 2 (by decide) hel2⟩
  · rintro ⟨ha0, ha1, ha2, hb0, hb1, hb2⟩
    refine ⟨⟨ha0, ha1, ha2⟩, hb1, fun j hj _ ↦ ?_⟩
    fin_cases j <;> simp_all

private lemma succeeds_pathThreeGraph_two_iff
    (a₀ a₁ a₂ : Fin 2) (b₀ b₁ b₂ : Bool) :
    succeeds pathThreeGraph (state3 a₀ a₁ a₂) (tx3 b₀ b₁ b₂) 2 ↔
      a₁ = 0 ∧ a₂ = 0 ∧ b₂ = true ∧ ¬ (a₀ = 0 ∧ b₁ = true) := by
  rw [succeeds_iff_eligible_tx_false]
  simp only [eligible_pathThreeGraph_two_iff, tx3_two_idx]
  constructor
  · rintro ⟨⟨ha1, ha2⟩, hb2, hno⟩
    refine ⟨ha1, ha2, hb2, fun ⟨ha0, hb1⟩ ↦ ?_⟩
    have hel1 : eligible pathThreeGraph (state3 a₀ a₁ a₂) 1 :=
      (eligible_pathThreeGraph_one_iff a₀ a₁ a₂).mpr ⟨ha0, ha1, ha2⟩
    have := hno 1 (by decide) hel1
    simp [hb1] at this
  · rintro ⟨ha1, ha2, hb2, hnot⟩
    refine ⟨⟨ha1, ha2⟩, hb2, fun j hj helj ↦ ?_⟩
    fin_cases j
    · simp at hj
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl,
        eligible_pathThreeGraph_one_iff] at helj
      cases hb1 : b₁ with
      | false => rfl
      | true => exact False.elim (hnot ⟨helj.1, hb1⟩)
    · simp at hj

private lemma succeeds_pathThreeGraph_iff
    (a₀ a₁ a₂ : Fin 2) (b₀ b₁ b₂ : Bool) (i : Fin 3) :
    succeeds pathThreeGraph (state3 a₀ a₁ a₂) (tx3 b₀ b₁ b₂) i ↔
      match i with
      | 0 => a₀ = 0 ∧ a₁ = 0 ∧ b₀ = true ∧ ¬ (a₂ = 0 ∧ b₁ = true)
      | 1 => a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ b₀ = false ∧ b₁ = true ∧ b₂ = false
      | 2 => a₁ = 0 ∧ a₂ = 0 ∧ b₂ = true ∧ ¬ (a₀ = 0 ∧ b₁ = true) := by
  fin_cases i
  · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl]
    exact succeeds_pathThreeGraph_zero_iff a₀ a₁ a₂ b₀ b₁ b₂
  · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl]
    exact succeeds_pathThreeGraph_one_iff a₀ a₁ a₂ b₀ b₁ b₂
  · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]
    exact succeeds_pathThreeGraph_two_iff a₀ a₁ a₂ b₀ b₁ b₂

end StateConstructors

section SlotTrace

/-- Backoff states $S(0), \dots, S(8)$ along the 8-slot trajectory for $T = 2$
(`fig:slot_outcomes`). -/
def traceSlotState : Fin 9 → (Fin 3 → Fin 2)
  | 0 => state3 0 0 0
  | 1 => state3 1 0 0
  | 2 => state3 0 0 1
  | 3 => state3 0 0 0
  | 4 => state3 0 0 0
  | 5 => state3 0 1 1
  | 6 => state3 0 0 0
  | 7 => state3 1 0 1
  | 8 => state3 0 0 0

/-- Transmission attempts $tx(0), \dots, tx(7)$ along the 8-slot trajectory
(`fig:slot_outcomes`). -/
def traceSlotAttempt : Fin 8 → (Fin 3 → Bool)
  | 0 => tx3 true false false
  | 1 => tx3 false false true
  | 2 => tx3 false false false
  | 3 => tx3 false false false
  | 4 => tx3 false true true
  | 5 => tx3 false false false
  | 6 => tx3 true false true
  | 7 => tx3 false false false

/-- Binary success indicator streams (`1` for success, `0` for idle or collision) shown below
each node's slot timeline in `fig:slot_outcomes`. -/
def traceSlotSuccess : Fin 8 → (Fin 3 → Bool)
  | 0 => tx3 true false false
  | 1 => tx3 false false true
  | 2 => tx3 false false false
  | 3 => tx3 false false false
  | 4 => tx3 false false false
  | 5 => tx3 false false false
  | 6 => tx3 true false true
  | 7 => tx3 false false false

/-- Initial state at slot `0` is `(0, 0, 0)`. -/
theorem traceSlotState_initial : traceSlotState 0 = state3 0 0 0 := by
  unfold traceSlotState; rfl

/-- Every step of the 8-slot trajectory matches the deterministic CSMA transition map `step`. -/
theorem traceSlotState_step (t : Fin 8) :
    step pathThreeGraph (traceSlotState t.castSucc) (traceSlotAttempt t) =
      traceSlotState t.succ := by
  fin_cases t <;>
    simp [traceSlotState, traceSlotAttempt, step_pathThreeGraph_state3]

/-- At every slot `t : Fin 8` and node `i : Fin 3`, `succeeds` matches the bit stream
`traceSlotSuccess t i` from `fig:slot_outcomes`. -/
theorem traceSlotSuccess_iff (t : Fin 8) (i : Fin 3) :
    succeeds pathThreeGraph (traceSlotState t.castSucc) (traceSlotAttempt t) i ↔
      traceSlotSuccess t i = true := by
  fin_cases t <;> fin_cases i <;>
    simp [-succeeds_iff, traceSlotState, traceSlotAttempt, traceSlotSuccess,
      succeeds_pathThreeGraph_iff]

/-- Slot 4 illustrates a collision between adjacent nodes `1` and `2`: both transmit, neither
succeeds, and the state advances to `(0, 1, 1)`. -/
theorem traceSlot4_collision :
    transmits pathThreeGraph (traceSlotState 4) (traceSlotAttempt 4) 1 ∧
      transmits pathThreeGraph (traceSlotState 4) (traceSlotAttempt 4) 2 ∧
      ¬ succeeds pathThreeGraph (traceSlotState 4) (traceSlotAttempt 4) 1 ∧
      ¬ succeeds pathThreeGraph (traceSlotState 4) (traceSlotAttempt 4) 2 ∧
      step pathThreeGraph (traceSlotState 4) (traceSlotAttempt 4) = state3 0 1 1 := by
  refine ⟨?_, ?_, ?_, ?_, traceSlotState_step 4⟩
  · dsimp only [traceSlotState, traceSlotAttempt]
    rw [transmits_iff, eligible_pathThreeGraph_one_iff]
    exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  · dsimp only [traceSlotState, traceSlotAttempt]
    rw [transmits_iff, eligible_pathThreeGraph_two_iff]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  · simp only [traceSlotState, traceSlotAttempt, succeeds_pathThreeGraph_one_iff]
    decide
  · simp only [traceSlotState, traceSlotAttempt, succeeds_pathThreeGraph_two_iff]
    decide

/-- Slot 6 illustrates spatial reuse between non-adjacent nodes `0` and `2`: both transmit and
both succeed simultaneously, advancing the state to `(1, 0, 1)`. -/
theorem traceSlot6_spatial_reuse :
    succeeds pathThreeGraph (traceSlotState 6) (traceSlotAttempt 6) 0 ∧
      succeeds pathThreeGraph (traceSlotState 6) (traceSlotAttempt 6) 2 ∧
      ¬ transmits pathThreeGraph (traceSlotState 6) (traceSlotAttempt 6) 1 ∧
      step pathThreeGraph (traceSlotState 6) (traceSlotAttempt 6) = state3 1 0 1 := by
  refine ⟨?_, ?_, ?_, traceSlotState_step 6⟩
  · simp only [traceSlotState, traceSlotAttempt, succeeds_pathThreeGraph_zero_iff]
    decide
  · simp only [traceSlotState, traceSlotAttempt, succeeds_pathThreeGraph_two_iff]
    decide
  · simp [traceSlotState, traceSlotAttempt, transmits_iff]

end SlotTrace

section TransitionMatrix

private def boolTripleEquiv : Bool × Bool × Bool ≃ (Fin 3 → Bool) where
  toFun x := tx3 x.1 x.2.1 x.2.2
  invFun tx := (tx 0, tx 1, tx 2)
  left_inv _ := rfl
  right_inv tx := by
    ext i
    fin_cases i <;> rfl

private lemma boolTripleEquiv_apply (x : Bool × Bool × Bool) :
    boolTripleEquiv x = tx3 x.1 x.2.1 x.2.2 :=
  rfl

private lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    (∑ tx : Fin 3 → Bool, f tx) =
      f (tx3 false false false) + f (tx3 false false true) +
        f (tx3 false true false) + f (tx3 false true true) +
        f (tx3 true false false) + f (tx3 true false true) +
        f (tx3 true true false) + f (tx3 true true true) := by
  rw [← Fintype.sum_equiv boolTripleEquiv (fun x ↦ f (boolTripleEquiv x)) f (fun _ ↦ rfl)]
  simp only [boolTripleEquiv_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private def fin2TripleEquiv : Fin 2 × Fin 2 × Fin 2 ≃ (Fin 3 → Fin 2) where
  toFun x := state3 x.1 x.2.1 x.2.2
  invFun s := (s 0, s 1, s 2)
  left_inv _ := rfl
  right_inv s := by
    ext i
    fin_cases i <;> rfl

private lemma fin2TripleEquiv_apply (x : Fin 2 × Fin 2 × Fin 2) :
    fin2TripleEquiv x = state3 x.1 x.2.1 x.2.2 :=
  rfl

private lemma sum_fin3_fin2 (f : (Fin 3 → Fin 2) → ℝ) :
    (∑ s : Fin 3 → Fin 2, f s) =
      f (state3 0 0 0) + f (state3 0 0 1) + f (state3 0 1 0) + f (state3 0 1 1) +
        f (state3 1 0 0) + f (state3 1 0 1) + f (state3 1 1 0) + f (state3 1 1 1) := by
  rw [← Fintype.sum_equiv fin2TripleEquiv (fun x ↦ f (fin2TripleEquiv x)) f (fun _ ↦ rfl)]
  simp only [fin2TripleEquiv_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private lemma txWeight_tx3 (p : Fin 3 → ℝ) (b₀ b₁ b₂ : Bool) :
    txWeight p (tx3 b₀ b₁ b₂) =
      (if b₀ = true then p 0 else 1 - p 0) *
        (if b₁ = true then p 1 else 1 - p 1) *
        (if b₂ = true then p 2 else 1 - p 2) := by
  rw [txWeight_apply, Fin.prod_univ_three]
  simp only [tx3_zero_idx, tx3_one_idx, tx3_two_idx, mul_assoc]

/-- Row `(0, 0, 0)` of the $8 \times 8$ transition matrix (`new_main.tex:509`): transitioning from
`(0, 0, 0)` to `(a₀, a₁, a₂)` occurs with probability $\prod_{i=0}^2 p_i^{a_i}(1-p_i)^{1-a_i}$. -/
theorem transMatrix_pathThreeGraph_row_000 (p : Fin 3 → ℝ) (a₀ a₁ a₂ : Fin 2) :
    transMatrix pathThreeGraph p 2 (state3 0 0 0) (state3 a₀ a₁ a₂) =
      (if a₀ = 1 then p 0 else 1 - p 0) *
        (if a₁ = 1 then p 1 else 1 - p 1) *
        (if a₂ = 1 then p 2 else 1 - p 2) := by
  rw [transMatrix_apply, sum_fin3_bool]
  simp only [step_pathThreeGraph_state3, txWeight_tx3]
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;>
    simp

/-- Row `(0, 0, 1)` of the $8 \times 8$ transition matrix (`new_main.tex:510`): transitions to
`(0, 0, 0)` with probability $1 - p_0$, to `(1, 0, 0)` with probability $p_0$, and `0`
elsewhere. -/
theorem transMatrix_pathThreeGraph_row_001 (p : Fin 3 → ℝ) (a₀ a₁ a₂ : Fin 2) :
    transMatrix pathThreeGraph p 2 (state3 0 0 1) (state3 a₀ a₁ a₂) =
      if a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 then 1 - p 0
      else if a₀ = 1 ∧ a₁ = 0 ∧ a₂ = 0 then p 0
      else 0 := by
  rw [transMatrix_apply, sum_fin3_bool]
  simp only [step_pathThreeGraph_state3, txWeight_tx3]
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;>
    simp <;> ring

/-- Row `(1, 0, 0)` of the $8 \times 8$ transition matrix (`new_main.tex:513`): transitions to
`(0, 0, 0)` with probability $1 - p_2$, to `(0, 0, 1)` with probability $p_2$, and `0`
elsewhere. -/
theorem transMatrix_pathThreeGraph_row_100 (p : Fin 3 → ℝ) (a₀ a₁ a₂ : Fin 2) :
    transMatrix pathThreeGraph p 2 (state3 1 0 0) (state3 a₀ a₁ a₂) =
      if a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 then 1 - p 2
      else if a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 1 then p 2
      else 0 := by
  rw [transMatrix_apply, sum_fin3_bool]
  simp only [step_pathThreeGraph_state3, txWeight_tx3]
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;>
    simp <;> ring

/-- Rows `(0, 1, 0)`, `(0, 1, 1)`, `(1, 0, 1)`, `(1, 1, 0)`, and `(1, 1, 1)` of the $8 \times 8$
transition matrix (`new_main.tex:511-516`): when no node is eligible, the chain deterministically
returns to `(0, 0, 0)` with probability `1`. -/
theorem transMatrix_pathThreeGraph_row_blocked (p : Fin 3 → ℝ)
    {s : Fin 3 → Fin 2}
    (hs : s = state3 0 1 0 ∨ s = state3 0 1 1 ∨ s = state3 1 0 1 ∨
      s = state3 1 1 0 ∨ s = state3 1 1 1)
    (a₀ a₁ a₂ : Fin 2) :
    transMatrix pathThreeGraph p 2 s (state3 a₀ a₁ a₂) =
      if a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 then 1 else 0 := by
  rw [transMatrix_apply, sum_fin3_bool]
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    simp only [step_pathThreeGraph_state3, txWeight_tx3] <;>
    fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;>
    simp <;> ring

end TransitionMatrix

section StationaryAndThroughput

/-- Partition function $Z = 1 + q_1 p_2 + q_1 p_0 + p_1 + q_1 p_0 p_2$ for the 3-node path
conflict graph with $T = 2$ (`eqs. (20)-(21)`). -/
def threeNodeZ (p₀ p₁ p₂ : ℝ) : ℝ :=
  1 + (1 - p₁) * p₂ + (1 - p₁) * p₀ + p₁ + (1 - p₁) * p₀ * p₂

lemma threeNodeZ_def :
    threeNodeZ = fun p₀ p₁ p₂ ↦
      1 + (1 - p₁) * p₂ + (1 - p₁) * p₀ + p₁ + (1 - p₁) * p₀ * p₂ := by
  unfold threeNodeZ; rfl

@[simp]
lemma threeNodeZ_apply (p₀ p₁ p₂ : ℝ) :
    threeNodeZ p₀ p₁ p₂ =
      1 + (1 - p₁) * p₂ + (1 - p₁) * p₀ + p₁ + (1 - p₁) * p₀ * p₂ := by
  unfold threeNodeZ; rfl

/-- Closed-form saturation throughput $S_0$ for node `0` in the 3-node path graph
(`eqn:3rates`). -/
def threeNodeRate0 (p₀ p₁ p₂ : ℝ) : ℝ :=
  2 * ((p₀ * (1 - p₁) * (1 - p₂) + p₀ * (1 - p₁) * p₂ + (1 - p₁) * p₀ * p₂) /
    threeNodeZ p₀ p₁ p₂)

lemma threeNodeRate0_def :
    threeNodeRate0 = fun p₀ p₁ p₂ ↦
      2 * ((p₀ * (1 - p₁) * (1 - p₂) + p₀ * (1 - p₁) * p₂ + (1 - p₁) * p₀ * p₂) /
        threeNodeZ p₀ p₁ p₂) := by
  unfold threeNodeRate0; rfl

@[simp]
lemma threeNodeRate0_apply (p₀ p₁ p₂ : ℝ) :
    threeNodeRate0 p₀ p₁ p₂ =
      2 * ((p₀ * (1 - p₁) * (1 - p₂) + p₀ * (1 - p₁) * p₂ + (1 - p₁) * p₀ * p₂) /
        threeNodeZ p₀ p₁ p₂) := by
  unfold threeNodeRate0; rfl

/-- Closed-form saturation throughput $S_1$ for central node `1` in the 3-node path graph
(`eqn:3rates`). -/
def threeNodeRate1 (p₀ p₁ p₂ : ℝ) : ℝ :=
  2 * (((1 - p₀) * p₁ * (1 - p₂)) / threeNodeZ p₀ p₁ p₂)

lemma threeNodeRate1_def :
    threeNodeRate1 = fun p₀ p₁ p₂ ↦
      2 * (((1 - p₀) * p₁ * (1 - p₂)) / threeNodeZ p₀ p₁ p₂) := by
  unfold threeNodeRate1; rfl

@[simp]
lemma threeNodeRate1_apply (p₀ p₁ p₂ : ℝ) :
    threeNodeRate1 p₀ p₁ p₂ =
      2 * (((1 - p₀) * p₁ * (1 - p₂)) / threeNodeZ p₀ p₁ p₂) := by
  unfold threeNodeRate1; rfl

/-- Closed-form saturation throughput $S_2$ for node `2` in the 3-node path graph
(`eqn:3rates`). -/
def threeNodeRate2 (p₀ p₁ p₂ : ℝ) : ℝ :=
  2 * ((p₀ * (1 - p₁) * p₂ + (1 - p₀) * (1 - p₁) * p₂ + p₀ * (1 - p₁) * p₂) /
    threeNodeZ p₀ p₁ p₂)

lemma threeNodeRate2_def :
    threeNodeRate2 = fun p₀ p₁ p₂ ↦
      2 * ((p₀ * (1 - p₁) * p₂ + (1 - p₀) * (1 - p₁) * p₂ + p₀ * (1 - p₁) * p₂) /
        threeNodeZ p₀ p₁ p₂) := by
  unfold threeNodeRate2; rfl

@[simp]
lemma threeNodeRate2_apply (p₀ p₁ p₂ : ℝ) :
    threeNodeRate2 p₀ p₁ p₂ =
      2 * ((p₀ * (1 - p₁) * p₂ + (1 - p₀) * (1 - p₁) * p₂ + p₀ * (1 - p₁) * p₂) /
        threeNodeZ p₀ p₁ p₂) := by
  unfold threeNodeRate2; rfl

/-- The partition function $Z(p_0, p_1, p_2)$ is at least `1` (hence strictly positive) for all
$p_0, p_1, p_2 \in [0, 1]$. -/
theorem threeNodeZ_pos {p₀ p₁ p₂ : ℝ}
    (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    0 < threeNodeZ p₀ p₁ p₂ := by
  rw [threeNodeZ_apply]
  have hq₁ : 0 ≤ 1 - p₁ := sub_nonneg.mpr hp₁.2
  have h1 : 0 ≤ (1 - p₁) * p₂ := mul_nonneg hq₁ hp₂.1
  have h2 : 0 ≤ (1 - p₁) * p₀ := mul_nonneg hq₁ hp₀.1
  have h3 : 0 ≤ (1 - p₁) * p₀ * p₂ := mul_nonneg h2 hp₂.1
  linarith [hp₁.1]

/-- Positivity of `threeNodeZ` for any `ValidProb p`. -/
lemma threeNodeZ_pos_of_validProb {p : Fin 3 → ℝ} (hp : ValidProb p) :
    0 < threeNodeZ (p 0) (p 1) (p 2) :=
  threeNodeZ_pos ((validProb_iff p).mp hp 0)
    ((validProb_iff p).mp hp 1) ((validProb_iff p).mp hp 2)

/-- Exact state-conditional success probability $R_0(s)$ of node `0` across all 8 states. -/
theorem succProb_pathThreeGraph_zero (p : Fin 3 → ℝ) (a₀ a₁ a₂ : Fin 2) :
    succProb pathThreeGraph p (state3 a₀ a₁ a₂) 0 =
      if a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 then
        p 0 * (1 - p 1) * (1 - p 2) + p 0 * (1 - p 1) * p 2
      else if a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 1 then
        p 0
      else
        0 := by
  rw [succProb_apply, sum_fin3_bool]
  simp only [succeeds_pathThreeGraph_zero_iff, txWeight_tx3]
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> simp
  ring

/-- Exact state-conditional success probability $R_1(s)$ of central node `1` across all 8
states. -/
theorem succProb_pathThreeGraph_one (p : Fin 3 → ℝ) (a₀ a₁ a₂ : Fin 2) :
    succProb pathThreeGraph p (state3 a₀ a₁ a₂) 1 =
      if a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 then
        (1 - p 0) * p 1 * (1 - p 2)
      else
        0 := by
  rw [succProb_apply, sum_fin3_bool]
  simp only [succeeds_pathThreeGraph_one_iff, txWeight_tx3]
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> simp

/-- Exact state-conditional success probability $R_2(s)$ of node `2` across all 8 states. -/
theorem succProb_pathThreeGraph_two (p : Fin 3 → ℝ) (a₀ a₁ a₂ : Fin 2) :
    succProb pathThreeGraph p (state3 a₀ a₁ a₂) 2 =
      if a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 then
        p 0 * (1 - p 1) * p 2 + (1 - p 0) * (1 - p 1) * p 2
      else if a₀ = 1 ∧ a₁ = 0 ∧ a₂ = 0 then
        p 2
      else
        0 := by
  rw [succProb_apply, sum_fin3_bool]
  simp only [succeeds_pathThreeGraph_two_iff, txWeight_tx3]
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> simp <;> ring

/-- Unnormalized stationary state weights $w(s)$ on the 8-state space of `pathThreeGraph` for
$T = 2$. -/
def threeNodeStateWeight (p₀ p₁ p₂ : ℝ) (s : Fin 3 → Fin 2) : ℝ :=
  if s 0 = 0 ∧ s 1 = 0 ∧ s 2 = 0 then 1
  else if s 0 = 0 ∧ s 1 = 0 ∧ s 2 = 1 then (1 - p₁) * p₂
  else if s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 0 then (1 - p₀) * p₁ * (1 - p₂)
  else if s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 1 then (1 - p₀) * p₁ * p₂
  else if s 0 = 1 ∧ s 1 = 0 ∧ s 2 = 0 then p₀ * (1 - p₁)
  else if s 0 = 1 ∧ s 1 = 0 ∧ s 2 = 1 then p₀ * (1 - p₁) * p₂
  else if s 0 = 1 ∧ s 1 = 1 ∧ s 2 = 0 then p₀ * p₁ * (1 - p₂)
  else p₀ * p₁ * p₂

lemma threeNodeStateWeight_sum (p₀ p₁ p₂ : ℝ) :
    (∑ s : Fin 3 → Fin 2, threeNodeStateWeight p₀ p₁ p₂ s) = threeNodeZ p₀ p₁ p₂ := by
  rw [sum_fin3_fin2]
  simp [threeNodeStateWeight, threeNodeZ_apply]
  ring

/-- Exact $T = 2$ stationary probability distribution $\pi(s) = w(s) / Z$ of the 8-state Markov
chain on `pathThreeGraph` (`eq. (20)`). -/
def threeNodeStationary (p : Fin 3 → ℝ) (s : Fin 3 → Fin 2) : ℝ :=
  threeNodeStateWeight (p 0) (p 1) (p 2) s / threeNodeZ (p 0) (p 1) (p 2)

lemma threeNodeStationary_apply (p : Fin 3 → ℝ) (s : Fin 3 → Fin 2) :
    threeNodeStationary p s =
      threeNodeStateWeight (p 0) (p 1) (p 2) s / threeNodeZ (p 0) (p 1) (p 2) := by
  unfold threeNodeStationary; rfl

/-- Every entry of `threeNodeStationary p` is nonnegative for `ValidProb p`. -/
theorem threeNodeStationary_nonneg {p : Fin 3 → ℝ} (hp : ValidProb p) (s : Fin 3 → Fin 2) :
    0 ≤ threeNodeStationary p s := by
  rw [threeNodeStationary_apply]
  refine div_nonneg ?_ (threeNodeZ_pos_of_validProb hp).le
  obtain ⟨hp0, hq0'⟩ := (validProb_iff p).mp hp 0
  obtain ⟨hp1, hq1'⟩ := (validProb_iff p).mp hp 1
  obtain ⟨hp2, hq2'⟩ := (validProb_iff p).mp hp 2
  have hq0 : 0 ≤ 1 - p 0 := sub_nonneg.mpr hq0'
  have hq1 : 0 ≤ 1 - p 1 := sub_nonneg.mpr hq1'
  have hq2 : 0 ≤ 1 - p 2 := sub_nonneg.mpr hq2'
  unfold threeNodeStateWeight
  split_ifs <;> positivity

/-- The stationary probabilities `threeNodeStationary p` sum to `1` for `ValidProb p`. -/
theorem threeNodeStationary_sum_one {p : Fin 3 → ℝ} (hp : ValidProb p) :
    (∑ s : Fin 3 → Fin 2, threeNodeStationary p s) = 1 := by
  simp only [threeNodeStationary_apply, div_eq_mul_inv, ← Finset.sum_mul]
  rw [threeNodeStateWeight_sum, ← div_eq_mul_inv]
  exact div_self (threeNodeZ_pos_of_validProb hp).ne'

/-- Global balance $\pi P = \pi$ for `threeNodeStationary p` and
`transMatrix pathThreeGraph p 2`. -/
theorem threeNodeStationary_stationary (p : Fin 3 → ℝ) (s' : Fin 3 → Fin 2) :
    (∑ s : Fin 3 → Fin 2, threeNodeStationary p s * transMatrix pathThreeGraph p 2 s s') =
      threeNodeStationary p s' := by
  have hs' : s' = state3 (s' 0) (s' 1) (s' 2) := by
    ext i; fin_cases i <;> rfl
  rw [hs', sum_fin3_fin2]
  simp only [threeNodeStationary_apply, ← add_div, ← mul_div_right_comm]
  congr 1
  rw [transMatrix_pathThreeGraph_row_000, transMatrix_pathThreeGraph_row_001,
    transMatrix_pathThreeGraph_row_100,
    transMatrix_pathThreeGraph_row_blocked p (Or.inl rfl),
    transMatrix_pathThreeGraph_row_blocked p (Or.inr (Or.inl rfl)),
    transMatrix_pathThreeGraph_row_blocked p (Or.inr (Or.inr (Or.inl rfl))),
    transMatrix_pathThreeGraph_row_blocked p (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    transMatrix_pathThreeGraph_row_blocked p (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  generalize s' 0 = a₀, s' 1 = a₁, s' 2 = a₂
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;>
    simp [threeNodeStateWeight, state3] <;> ring

/-- Stationary probability $\pi_{000} = 1 / Z$ (`eq. (20)`). -/
theorem threeNodeStationary_000 (p : Fin 3 → ℝ) :
    threeNodeStationary p (state3 0 0 0) = 1 / threeNodeZ (p 0) (p 1) (p 2) := by
  simp [threeNodeStationary_apply, threeNodeStateWeight]

/-- Stationary probability $\pi_{001} = q_1 p_2 / Z$ (`eq. (20)`). -/
theorem threeNodeStationary_001 (p : Fin 3 → ℝ) :
    threeNodeStationary p (state3 0 0 1) =
      ((1 - p 1) * p 2) / threeNodeZ (p 0) (p 1) (p 2) := by
  simp [threeNodeStationary_apply, threeNodeStateWeight]

/-- Stationary probability $\pi_{100} = p_0 q_1 / Z$ (`eq. (20)`). -/
theorem threeNodeStationary_100 (p : Fin 3 → ℝ) :
    threeNodeStationary p (state3 1 0 0) =
      (p 0 * (1 - p 1)) / threeNodeZ (p 0) (p 1) (p 2) := by
  simp [threeNodeStationary_apply, threeNodeStateWeight]

/-- Exact saturation throughput of node `0` under `threeNodeStationary p` equals `threeNodeRate0`
(`eqn:3rates`). -/
theorem saturationThroughput_pathThreeGraph_zero (p : Fin 3 → ℝ) :
    saturationThroughput pathThreeGraph p 2 (threeNodeStationary p) 0 =
      threeNodeRate0 (p 0) (p 1) (p 2) := by
  rw [saturationThroughput_apply, sum_fin3_fin2]
  simp only [succProb_pathThreeGraph_zero, threeNodeStationary_000, threeNodeStationary_001,
    threeNodeRate0_apply]
  norm_num
  ring

/-- Exact saturation throughput of central node `1` under `threeNodeStationary p` equals
`threeNodeRate1` (`eqn:3rates`). -/
theorem saturationThroughput_pathThreeGraph_one (p : Fin 3 → ℝ) :
    saturationThroughput pathThreeGraph p 2 (threeNodeStationary p) 1 =
      threeNodeRate1 (p 0) (p 1) (p 2) := by
  rw [saturationThroughput_apply, sum_fin3_fin2]
  simp only [succProb_pathThreeGraph_one, threeNodeStationary_000, threeNodeRate1_apply]
  norm_num
  ring

/-- Exact saturation throughput of node `2` under `threeNodeStationary p` equals `threeNodeRate2`
(`eqn:3rates`). -/
theorem saturationThroughput_pathThreeGraph_two (p : Fin 3 → ℝ) :
    saturationThroughput pathThreeGraph p 2 (threeNodeStationary p) 2 =
      threeNodeRate2 (p 0) (p 1) (p 2) := by
  rw [saturationThroughput_apply, sum_fin3_fin2]
  simp only [succProb_pathThreeGraph_two, threeNodeStationary_000, threeNodeStationary_100,
    threeNodeRate2_apply]
  norm_num
  ring

end StationaryAndThroughput

section RenewalComparison

/-- At $p = (1/2, 1/2, 1/2)$, the partition function evaluates to $17/8$. -/
theorem threeNodeZ_half :
    threeNodeZ (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) = 17 / 8 := by
  rw [threeNodeZ_apply]
  norm_num

/-- At $p = (1/2, 1/2, 1/2)$, the exact saturation throughput of node `0` is $6/17$. -/
theorem threeNodeRate0_half :
    threeNodeRate0 (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) = 6 / 17 := by
  rw [threeNodeRate0_apply, threeNodeZ_half]
  norm_num

/-- At $p = (1/2, 1/2, 1/2)$, the exact saturation throughput of central node `1` is $2/17$. -/
theorem threeNodeRate1_half :
    threeNodeRate1 (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) = 2 / 17 := by
  rw [threeNodeRate1_apply, threeNodeZ_half]
  norm_num

/-- At $p = (1/2, 1/2, 1/2)$, the exact saturation throughput of node `2` is $6/17$. -/
theorem threeNodeRate2_half :
    threeNodeRate2 (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) = 6 / 17 := by
  rw [threeNodeRate2_apply, threeNodeZ_half]
  norm_num

/-- At $p = (1/2, 1/2, 1/2)$, $T = 2$, and $\sigma = 1$, the classic complete-graph renewal
formula (`eqREN1`) yields $2/15$ for node `0`. -/
theorem renewalClassicThroughput_half_zero :
    renewalClassicThroughput (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) 2 1 0 = 2 / 15 := by
  rw [renewalClassicThroughput_apply, Fin.prod_univ_three]
  have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  rw [herase, Finset.prod_pair (by decide)]
  norm_num

/-- At $p = (1/2, 1/2, 1/2)$, $T = 2$, and $\sigma = 1$, the neighborhood-based renewal
approximation (`eqREN2`) yields $2/5$ for node `0`. -/
theorem renewalApproxThroughput_half_zero :
    renewalApproxThroughput pathThreeGraph (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) 2 1 0 = 2 / 5 := by
  rw [renewalApproxThroughput_apply, pathThreeGraph_neighborFinset_zero, Finset.prod_singleton]
  norm_num

/-- On the non-complete 3-node path graph at $p = (1/2, 1/2, 1/2)$, $T = 2$, and $\sigma = 1$,
neither renewal-theory expression matches the exact Markov saturation throughput of node `0`:
$2/15 < 6/17 < 2/5$. -/
theorem renewal_inaccurate_half_zero :
    let p : Fin 3 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    renewalClassicThroughput p 2 1 0 <
        saturationThroughput pathThreeGraph p 2 (threeNodeStationary p) 0 ∧
      saturationThroughput pathThreeGraph p 2 (threeNodeStationary p) 0 <
        renewalApproxThroughput pathThreeGraph p 2 1 0 := by
  dsimp only
  rw [renewalClassicThroughput_half_zero, renewalApproxThroughput_half_zero,
    saturationThroughput_pathThreeGraph_zero, threeNodeRate0_half]
  norm_num

/-- Under asymmetric access probabilities $p = (1/10, 1/2, 1/2)$ with $T = 2$ and $\sigma = 1$,
spatial reuse between nodes `0` and `2` causes both renewal-theory formulas (`eqREN1` and
`eqREN2`) to strictly underestimate the exact saturation throughput of node `0`
($2/55 < 2/29 < 6/63$). -/
theorem renewal_strict_underestimation_asym_zero :
    let p : Fin 3 → ℝ := ![(1 / 10 : ℝ), 1 / 2, 1 / 2]
    renewalClassicThroughput p 2 1 0 < renewalApproxThroughput pathThreeGraph p 2 1 0 ∧
      renewalApproxThroughput pathThreeGraph p 2 1 0 <
        saturationThroughput pathThreeGraph p 2 (threeNodeStationary p) 0 := by
  dsimp only
  rw [renewalClassicThroughput_apply, renewalApproxThroughput_apply,
    saturationThroughput_pathThreeGraph_zero, Fin.prod_univ_three,
    pathThreeGraph_neighborFinset_zero, Finset.prod_singleton]
  have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  rw [herase, Finset.prod_pair (by decide), threeNodeRate0_apply, threeNodeZ_apply]
  norm_num

end RenewalComparison

end

end Papers.arxiv_2503_09869
