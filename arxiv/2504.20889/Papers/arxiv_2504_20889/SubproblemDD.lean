module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Casassus, Margarita Castro,
   Gustavo Angulo, "A Decision Diagram Approach for the Parallel Machine Scheduling Problem with
   Chance Constraints", arXiv:2504.20889v1, https://arxiv.org/abs/2504.20889v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20889.Formulation
public import PaperLib.Optimization.DecisionDiagram.Layered
public import PaperLib.Optimization.DecisionDiagram.TopDown
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Decision Diagram Scheduling Subproblem Formulations (`DD-LJ` and `DD-JS`)

Formalization of the two decision-diagram formulations (`DD-LJ` and `DD-JS`) for the CC-PMSP
single-machine scheduling subproblem on a nonempty assigned job set `S₀ : Finset J`:

- Staged dynamic programming specifications `ddLJStagedDP` and `ddJSStagedDP`, their top-down
  compilations `ddLJ` and `ddJS`, and exact equivalence of `IsDPFeasibleSeq` with valid
  duplicate-free sequences of `S₀`.
- Linear stage cost `ddLJStageCost` and arc cost `ddLJArcCost` for `DD-LJ`, a `k = 1`
  counterexample for the literal priority overlap, `Optimization.DecisionDiagram.IsExactDDFor`
  exactness, and the equivalence with `P.IsMachineSeqFeasible` (plus the `S₀ = ∅` empty-machine
  case and SCF corollaries).
- Recursive Held–Karp arc cost `ddJSArcCost` for `DD-JS`, a `k = 1` overlap counterexample,
  and the full Held–Karp characterization at every intermediate node and terminal `t̂`.
- State coarsening `isDPCoarsening_ddLJ_ddJS`, exact reachable-state counts (`choose` and
  `l * choose`), exact `TopDownNode` formulas `2^k` and `k * (2^(k - 1) - 1) + 2`, strict node
  reduction for `3 ≤ k`, and the exact `k!` comparison (`≤ k!` for `5 ≤ k`, `> k!` for
  `1 ≤ k ≤ 4`).
- Concrete 3-job worked examples (`Example:DD-LJ` and `Example:DD-JS` on `Fin 3`).

## Source correspondence

Corresponds to `arXiv:2504.20889v1`:
- `sections-body.tex` Section 5.
- `sections-appendix.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2504_20889

open Optimization.DecisionDiagram (StagedDP ArcLayeredDD IsLayeredDD IsUniformLayeredDD TopDownNode
  TopDownArc IsExactDDFor IsDPCoarsening pathCost)

section StagedDPModels
variable {J : Type*}

/-! ### 1. Staged DP Formulations for `DD-LJ` and `DD-JS` -/

/-- Staged dynamic programming formulation for the Last-Job decision diagram (`DD-LJ`) on an
assigned job set `S₀`. Each state `(S, last)` tracks the set `S` of already-scheduled jobs and the
last job `last : Option J` (`none` at root). -/
def ddLJStagedDP [DecidableEq J] (S₀ : Finset J) : StagedDP (Finset J × Option J) J S₀.card where
  init := (∅, none)
  dom _ s := S₀ \ s.1
  tran _ s j := (insert j s.1, some j)

lemma ddLJStagedDP_def [DecidableEq J] (S₀ : Finset J) :
    ddLJStagedDP S₀ =
      ⟨(∅, none), fun _ s ↦ S₀ \ s.1, fun _ s j ↦ (insert j s.1, some j)⟩ := rfl

@[simp, grind =]
theorem ddLJStagedDP_init [DecidableEq J] (S₀ : Finset J) :
    (ddLJStagedDP S₀).init = (∅, none) := rfl

@[simp, grind =]
theorem ddLJStagedDP_dom [DecidableEq J] (S₀ : Finset J) (l : Fin S₀.card)
    (s : Finset J × Option J) :
    (ddLJStagedDP S₀).dom l s = S₀ \ s.1 := rfl

@[simp, grind =]
theorem ddLJStagedDP_tran [DecidableEq J] (S₀ : Finset J) (l : Fin S₀.card)
    (s : Finset J × Option J) (j : J) :
    (ddLJStagedDP S₀).tran l s j = (insert j s.1, some j) := rfl

/-- Staged dynamic programming formulation for the Job-Set decision diagram (`DD-JS`) on an
assigned job set `S₀`. Each state tracks only the set `S` of already-scheduled jobs. -/
def ddJSStagedDP [DecidableEq J] (S₀ : Finset J) : StagedDP (Finset J) J S₀.card where
  init := ∅
  dom _ S := S₀ \ S
  tran _ S j := insert j S

lemma ddJSStagedDP_def [DecidableEq J] (S₀ : Finset J) :
    ddJSStagedDP S₀ = ⟨∅, fun _ S ↦ S₀ \ S, fun _ S j ↦ insert j S⟩ := rfl

@[simp, grind =]
theorem ddJSStagedDP_init [DecidableEq J] (S₀ : Finset J) :
    (ddJSStagedDP S₀).init = ∅ := rfl

@[simp, grind =]
theorem ddJSStagedDP_dom [DecidableEq J] (S₀ : Finset J) (l : Fin S₀.card) (S : Finset J) :
    (ddJSStagedDP S₀).dom l S = S₀ \ S := rfl

@[simp, grind =]
theorem ddJSStagedDP_tran [DecidableEq J] (S₀ : Finset J) (l : Fin S₀.card) (S : Finset J)
    (j : J) :
    (ddJSStagedDP S₀).tran l S j = insert j S := rfl

/-- State coarsening from `ddLJStagedDP S₀` to `ddJSStagedDP S₀` given by dropping the last-job
component via `Prod.fst`. -/
theorem isDPCoarsening_ddLJ_ddJS [DecidableEq J] (S₀ : Finset J) :
    IsDPCoarsening (ddLJStagedDP S₀) (ddJSStagedDP S₀) Prod.fst :=
  IsDPCoarsening.of_forall rfl (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

theorem dpStateFrom_ddJS_of_le [DecidableEq J] (S₀ : Finset J) {l : ℕ} {S : Finset J}
    {L : List J} (hle : l + L.length ≤ S₀.card) :
    (ddJSStagedDP S₀).dpStateFrom l S L = S ∪ L.toFinset := by
  induction L generalizing l S with
  | nil => simp
  | cons j js ih =>
    simp only [List.length_cons] at hle
    rw [StagedDP.dpStateFrom_cons_of_lt _ (by omega), ddJSStagedDP_tran, ih (by omega)]
    ext x; simp [Finset.mem_insert, List.mem_toFinset]

theorem dpStateAt_ddJS_of_le [DecidableEq J] (S₀ : Finset J) {L : List J} {i : ℕ}
    (hi : i ≤ L.length) (hL : L.length ≤ S₀.card) :
    (ddJSStagedDP S₀).dpStateAt L i = (L.take i).toFinset := by
  rw [StagedDP.dpStateAt_def, dpStateFrom_ddJS_of_le S₀ (by
    rw [List.length_take_of_le hi]; omega), ddJSStagedDP_init, Finset.empty_union]

private lemma getLast?_cons_or {α : Type*} (k : α) (ks : List α) (a : Option α) :
    (k :: ks).getLast?.or a = (k :: ks).getLast? := by
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil k ks)]; rfl

theorem dpStateFrom_ddLJ_of_le [DecidableEq J] (S₀ : Finset J) {l : ℕ}
    {s : Finset J × Option J} {L : List J} (hle : l + L.length ≤ S₀.card) :
    (ddLJStagedDP S₀).dpStateFrom l s L = (s.1 ∪ L.toFinset, L.getLast?.or s.2) := by
  induction L generalizing l s with
  | nil => simp
  | cons j js ih =>
    simp only [List.length_cons] at hle
    rw [StagedDP.dpStateFrom_cons_of_lt _ (by omega), ddLJStagedDP_tran, ih (by omega)]
    ext1
    · ext x; simp [Finset.mem_insert, List.mem_toFinset]
    · cases js with
      | nil => simp
      | cons k ks =>
        rw [getLast?_cons_or k ks (some j), List.getLast?_cons_cons, getLast?_cons_or k ks s.2]

theorem dpStateAt_ddLJ_of_le [DecidableEq J] (S₀ : Finset J) {L : List J} {i : ℕ}
    (hi : i ≤ L.length) (hL : L.length ≤ S₀.card) :
    (ddLJStagedDP S₀).dpStateAt L i = ((L.take i).toFinset, (L.take i).getLast?) := by
  rw [StagedDP.dpStateAt_def, dpStateFrom_ddLJ_of_le S₀ (by
    rw [List.length_take_of_le hi]; omega), ddLJStagedDP_init]
  ext1
  · simp
  · cases L.take i <;> simp

theorem isDPPrefixFrom_ddJS_iff [DecidableEq J] (S₀ : Finset J) {l : ℕ} {S : Finset J}
    {L : List J} :
    (ddJSStagedDP S₀).IsDPPrefixFrom l S L ↔
      l + L.length ≤ S₀.card ∧ L.Nodup ∧ ∀ j ∈ L, j ∈ S₀ ∧ j ∉ S := by
  induction L generalizing l S with
  | nil => simp
  | cons j js ih =>
    rw [StagedDP.isDPPrefixFrom_cons_iff]
    constructor
    · rintro ⟨hl, hj, hrest⟩
      rw [ddJSStagedDP_dom, Finset.mem_sdiff] at hj
      rw [ddJSStagedDP_tran, ih] at hrest
      rcases hrest with ⟨hlen, hnodup, hall⟩
      refine ⟨by simp only [List.length_cons]; omega, List.nodup_cons.mpr ⟨?_, hnodup⟩, ?_⟩
      · exact fun hjmem ↦ (hall j hjmem).2 (Finset.mem_insert_self j S)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxjs
        · exact hj
        · exact ⟨(hall x hxjs).1, fun hxS ↦ (hall x hxjs).2 (Finset.mem_insert_of_mem hxS)⟩
    · rintro ⟨hlen, hnodup, hall⟩
      rw [List.nodup_cons] at hnodup
      have hl : l < S₀.card := by simp only [List.length_cons] at hlen; omega
      refine ⟨hl, Finset.mem_sdiff.mpr (hall j List.mem_cons_self), ?_⟩
      rw [ddJSStagedDP_tran, ih]
      refine ⟨by simp only [List.length_cons] at hlen; omega, hnodup.2, fun x hx ↦ ?_⟩
      have hx' := hall x (List.mem_cons_of_mem j hx)
      refine ⟨hx'.1, fun hxins ↦ ?_⟩
      rcases Finset.mem_insert.mp hxins with rfl | hxS
      · exact hnodup.1 hx
      · exact hx'.2 hxS

theorem isDPPrefix_ddJS_iff [DecidableEq J] (S₀ : Finset J) {L : List J} :
    (ddJSStagedDP S₀).IsDPPrefix L ↔ L.Nodup ∧ L.length ≤ S₀.card ∧ ∀ j ∈ L, j ∈ S₀ := by
  rw [StagedDP.isDPPrefix_iff, ddJSStagedDP_init, isDPPrefixFrom_ddJS_iff]
  simp [and_comm, and_left_comm]

theorem isDPPrefix_ddLJ_iff [DecidableEq J] (S₀ : Finset J) {L : List J} :
    (ddLJStagedDP S₀).IsDPPrefix L ↔ L.Nodup ∧ L.length ≤ S₀.card ∧ ∀ j ∈ L, j ∈ S₀ := by
  rw [← (isDPCoarsening_ddLJ_ddJS S₀).isDPPrefix_iff, isDPPrefix_ddJS_iff]

/-- Exact equivalence between `IsDPFeasibleSeq` for `ddJSStagedDP S₀` and duplicate-free lists of
length `S₀.card` taking values in `S₀`. -/
theorem isDPFeasibleSeq_ddJS_iff [DecidableEq J] (S₀ : Finset J) {L : List J} :
    (ddJSStagedDP S₀).IsDPFeasibleSeq L ↔
      L.Nodup ∧ L.length = S₀.card ∧ ∀ j ∈ L, j ∈ S₀ := by
  rw [StagedDP.isDPFeasibleSeq_iff_isDPPrefix, isDPPrefix_ddJS_iff]
  exact ⟨fun ⟨⟨hn, _, hall⟩, hlen⟩ ↦ ⟨hn, hlen, hall⟩,
    fun ⟨hn, hlen, hall⟩ ↦ ⟨⟨hn, hlen.le, hall⟩, hlen⟩⟩

/-- Exact equivalence between `IsDPFeasibleSeq` for `ddLJStagedDP S₀` and duplicate-free lists of
length `S₀.card` taking values in `S₀`. -/
theorem isDPFeasibleSeq_ddLJ_iff [DecidableEq J] (S₀ : Finset J) {L : List J} :
    (ddLJStagedDP S₀).IsDPFeasibleSeq L ↔
      L.Nodup ∧ L.length = S₀.card ∧ ∀ j ∈ L, j ∈ S₀ := by
  rw [← (isDPCoarsening_ddLJ_ddJS S₀).isDPFeasibleSeq_iff, isDPFeasibleSeq_ddJS_iff]

lemma nodup_length_mem_iff_mem_iff {S₀ : Finset J} {L : List J} :
    (L.Nodup ∧ L.length = S₀.card ∧ ∀ j ∈ L, j ∈ S₀) ↔
      (L.Nodup ∧ ∀ j : J, j ∈ L ↔ j ∈ S₀) := by
  classical
  constructor
  · rintro ⟨hn, hlen, hsub⟩
    have hto : L.toFinset = S₀ := Finset.eq_of_subset_of_card_le
      (fun j hj ↦ hsub j (List.mem_toFinset.mp hj))
      (by rw [List.toFinset_card_of_nodup hn, hlen])
    exact ⟨hn, fun j ↦ by rw [← List.mem_toFinset, hto]⟩
  · rintro ⟨hn, hmem⟩
    have hto : L.toFinset = S₀ := by ext j; simp [hmem]
    exact ⟨hn, by rw [← List.toFinset_card_of_nodup hn, hto], fun j hj ↦ (hmem j).mp hj⟩

theorem isDPFeasibleSeq_ddJS_iff_mem_iff [DecidableEq J] (S₀ : Finset J) {L : List J} :
    (ddJSStagedDP S₀).IsDPFeasibleSeq L ↔ L.Nodup ∧ ∀ j : J, j ∈ L ↔ j ∈ S₀ :=
  (isDPFeasibleSeq_ddJS_iff S₀).trans nodup_length_mem_iff_mem_iff

theorem isDPFeasibleSeq_ddLJ_iff_mem_iff [DecidableEq J] (S₀ : Finset J) {L : List J} :
    (ddLJStagedDP S₀).IsDPFeasibleSeq L ↔ L.Nodup ∧ ∀ j : J, j ∈ L ↔ j ∈ S₀ :=
  (isDPFeasibleSeq_ddLJ_iff S₀).trans nodup_length_mem_iff_mem_iff

/-- Top-down `DD-LJ` decision diagram for assigned job set `S₀` with `0 < S₀.card`. -/
noncomputable def ddLJ [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card) :
    ArcLayeredDD (TopDownNode (ddLJStagedDP S₀)) (TopDownArc (ddLJStagedDP S₀)) J S₀.card :=
  (ddLJStagedDP S₀).topDownDD hk

lemma ddLJ_def [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card) :
    ddLJ S₀ hk = (ddLJStagedDP S₀).topDownDD hk := rfl

instance instIsUniformLayeredDD_ddLJ [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card) :
    IsUniformLayeredDD (ddLJ S₀ hk) := by
  rw [ddLJ_def]; infer_instance

@[simp, grind =]
theorem ddLJ_root [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card) :
    (ddLJ S₀ hk).root = .root := rfl

@[simp, grind =]
theorem ddLJ_terminal [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card) :
    (ddLJ S₀ hk).terminal = .terminal := rfl

@[simp, grind =]
theorem ddLJ_arcOut [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (a : TopDownArc (ddLJStagedDP S₀)) :
    (ddLJ S₀ hk).arcOut a = TopDownNode.ofReachable a.stage a.srcState := rfl

@[simp, grind =]
theorem ddLJ_arcVal [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (a : TopDownArc (ddLJStagedDP S₀)) :
    (ddLJ S₀ hk).arcVal a = a.control.1 := rfl

/-- Top-down `DD-JS` decision diagram for assigned job set `S₀` with `0 < S₀.card`. -/
noncomputable def ddJS [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card) :
    ArcLayeredDD (TopDownNode (ddJSStagedDP S₀)) (TopDownArc (ddJSStagedDP S₀)) J S₀.card :=
  (ddJSStagedDP S₀).topDownDD hk

lemma ddJS_def [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card) :
    ddJS S₀ hk = (ddJSStagedDP S₀).topDownDD hk := rfl

instance instIsUniformLayeredDD_ddJS [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card) :
    IsUniformLayeredDD (ddJS S₀ hk) := by
  rw [ddJS_def]; infer_instance

@[simp, grind =]
theorem ddJS_root [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card) :
    (ddJS S₀ hk).root = .root := rfl

@[simp, grind =]
theorem ddJS_terminal [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card) :
    (ddJS S₀ hk).terminal = .terminal := rfl

@[simp, grind =]
theorem ddJS_arcOut [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (a : TopDownArc (ddJSStagedDP S₀)) :
    (ddJS S₀ hk).arcOut a = TopDownNode.ofReachable a.stage a.srcState := rfl

@[simp, grind =]
theorem ddJS_arcVal [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (a : TopDownArc (ddJSStagedDP S₀)) :
    (ddJS S₀ hk).arcVal a = a.control.1 := rfl

end StagedDPModels

/-! ### 2. Linear Cost for `DD-LJ`, `k = 1` Counterexample, and Exactness -/

section DDLJCost
variable {J M Ω : Type*}

/-- Corrected stage cost for `DD-LJ` separating the initial-job setup-free rule (`l.val = 0`)
from the terminal return-to-dummy setup rule (`l.val + 1 = k`), so both apply when `k = 1`. -/
def ddLJStageCost (exec : J → ℝ) (setup : J → Option J → ℝ) (k : ℕ) :
    Fin k → (Finset J × Option J) → J → ℝ :=
  fun l s j ↦
    (if l.val = 0 then exec j
      else match s.2 with
        | none => exec j
        | some prev => setup prev (some j) + exec j) +
    (if l.val + 1 = k then setup j none else 0)

lemma ddLJStageCost_def (exec : J → ℝ) (setup : J → Option J → ℝ) (k : ℕ) :
    ddLJStageCost exec setup k = fun l s j ↦
      (if l.val = 0 then exec j
        else match s.2 with
          | none => exec j
          | some prev => setup prev (some j) + exec j) +
      (if l.val + 1 = k then setup j none else 0) := rfl

@[simp, grind =]
theorem ddLJStageCost_apply (exec : J → ℝ) (setup : J → Option J → ℝ) (k : ℕ) (l : Fin k)
    (s : Finset J × Option J) (j : J) :
    ddLJStageCost exec setup k l s j =
      (if l.val = 0 then exec j
        else match s.2 with
          | none => exec j
          | some prev => setup prev (some j) + exec j) +
      (if l.val + 1 = k then setup j none else 0) := rfl

/-- Arc cost function on `TopDownArc (ddLJStagedDP S₀)` induced by `ddLJStageCost`. -/
def ddLJArcCost [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ) (setup : J → Option J → ℝ)
    (a : TopDownArc (ddLJStagedDP S₀)) : ℝ :=
  (ddLJStagedDP S₀).topDownArcCost (ddLJStageCost exec setup S₀.card) a

lemma ddLJArcCost_def [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) :
    ddLJArcCost S₀ exec setup =
      (ddLJStagedDP S₀).topDownArcCost (ddLJStageCost exec setup S₀.card) := rfl

@[simp, grind =]
theorem ddLJArcCost_apply [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) (a : TopDownArc (ddLJStagedDP S₀)) :
    ddLJArcCost S₀ exec setup a =
      ddLJStageCost exec setup S₀.card a.stage a.srcState.1 a.control.1 := rfl

/-- Literal transcription of the piecewise `DD-LJ` cost formula checking root exit (`l = 0`)
before terminal entry (`l + 1 = k`), which drops the return-to-dummy setup `setup j none` when
`k = 1`. -/
def literalDDLJStageCost (exec : J → ℝ) (setup : J → Option J → ℝ) (k : ℕ) :
    Fin k → (Finset J × Option J) → J → ℝ :=
  fun l s j ↦
    if l.val = 0 then exec j
    else if l.val + 1 = k then
      (match s.2 with | none => 0 | some prev => setup prev (some j)) + exec j + setup j none
    else
      (match s.2 with | none => 0 | some prev => setup prev (some j)) + exec j

lemma literalDDLJStageCost_def (exec : J → ℝ) (setup : J → Option J → ℝ) (k : ℕ) :
    literalDDLJStageCost exec setup k = fun l s j ↦
      if l.val = 0 then exec j
      else if l.val + 1 = k then
        (match s.2 with | none => 0 | some prev => setup prev (some j)) + exec j + setup j none
      else
        (match s.2 with | none => 0 | some prev => setup prev (some j)) + exec j := rfl

@[simp, grind =]
theorem literalDDLJStageCost_apply (exec : J → ℝ) (setup : J → Option J → ℝ) (k : ℕ)
    (l : Fin k) (s : Finset J × Option J) (j : J) :
    literalDDLJStageCost exec setup k l s j =
      if l.val = 0 then exec j
      else if l.val + 1 = k then
        (match s.2 with | none => 0 | some prev => setup prev (some j)) + exec j + setup j none
      else
        (match s.2 with | none => 0 | some prev => setup prev (some j)) + exec j := rfl

theorem literalDDLJStageCost_eq_ddLJStageCost_of_two_le (exec : J → ℝ)
    (setup : J → Option J → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    literalDDLJStageCost exec setup k = ddLJStageCost exec setup k := by
  funext l s j
  simp only [literalDDLJStageCost_apply, ddLJStageCost_apply]
  by_cases h0 : l.val = 0
  · have h1 : 0 + 1 ≠ k := by omega
    simp only [h0, ↓reduceIte, h1, add_zero]
  · simp only [h0, ↓reduceIte]
    cases s.2 <;> split_ifs <;> ring

/-- When `S₀ = {j}` (`k = 1`) and `setup j none ≠ 0`, `literalDDLJStageCost` evaluates `[j]` to
`exec j`, strictly omitting `setup j none` relative to `seqTime exec setup [j]`. -/
theorem literalDDLJStageCost_k_one_ne_seqTime [DecidableEq J] (exec : J → ℝ)
    (setup : J → Option J → ℝ) {j : J} (hsetup : setup j none ≠ 0) :
    (ddLJStagedDP {j}).seqCost (literalDDLJStageCost exec setup ({j} : Finset J).card) [j] =
      exec j ∧
    (ddLJStagedDP {j}).seqCost (literalDDLJStageCost exec setup ({j} : Finset J).card) [j] ≠
      seqTime exec setup [j] := by
  have h1 : ({j} : Finset J).card = 1 := Finset.card_singleton j
  have hcost : (ddLJStagedDP {j}).seqCost
      (literalDDLJStageCost exec setup ({j} : Finset J).card) [j] = exec j := by
    rw [StagedDP.seqCost_def, StagedDP.seqCostFrom_cons_of_lt _ _ (by simp [h1])]
    simp
  refine ⟨hcost, ?_⟩
  rw [hcost, seqTime_singleton]
  intro heq
  exact hsetup (by linarith)

/-- Concrete single-job counterexample on `Fin 1`: with `exec 0 = 2`, `setup 0 none = 1`, and
`avail = 2`, the literal `DD-LJ` shortest-path cost is `2 ≤ 2` while no machine sequence is
feasible (`seqTime = 3 > 2`), whereas `ddLJArcCost` gives `3`. -/
theorem literalDDLJ_k_one_counterexample :
    let P : MachineSchedulingProblem (Fin 1) (Fin 1) (Fin 1) :=
      { utility := fun _ ↦ 1, execTime := fun _ _ ↦ 2, setupTime := fun _ _ _ ↦ 1,
        avail := 2, capB := 1, risk := 0, prob := fun _ ↦ 1, bigM := 10 }
    let S₀ : Finset (Fin 1) := {0}
    let hk : 0 < S₀.card := by decide
    let cLit := (ddLJStagedDP S₀).topDownArcCost
      (literalDDLJStageCost (P.execTime 0) (P.setupTime 0) S₀.card)
    (ddLJ S₀ hk).ddNodeDist cLit .terminal = ((2 : ℝ) : WithTop ℝ) ∧
      (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ (P.execTime 0) (P.setupTime 0)) .terminal =
        ((3 : ℝ) : WithTop ℝ) ∧
      ¬ P.IsMachineSeqFeasible 0 (fun _ _ ↦ 1) 0 := by
  intro P S₀ hk cLit
  have hcard : S₀.card = 1 := rfl
  have hfeas0 : (ddLJStagedDP S₀).IsDPFeasibleSeq [0] :=
    (isDPFeasibleSeq_ddLJ_iff S₀).mpr ⟨by simp, by simp [hcard], fun j hj ↦ by
      simp only [List.mem_singleton] at hj; subst hj; simp [S₀]⟩
  have hmin : ∀ sc, IsMinOn ((ddLJStagedDP S₀).seqCost sc)
      {vs | (ddLJStagedDP S₀).IsDPFeasibleSeq vs} [0] := by
    intro sc vs hvs
    simp only [Set.mem_ofPred_eq, isDPFeasibleSeq_ddLJ_iff] at hvs
    rcases hvs with ⟨_, hlen, _⟩
    rcases vs with _ | ⟨a, _ | ⟨b, bs⟩⟩
    · simp [hcard] at hlen
    · have ha : a = 0 := Fin.ext (by omega)
      subst ha; exact le_rfl
    · simp [hcard] at hlen
  let scLit := literalDDLJStageCost (P.execTime 0) (P.setupTime 0) S₀.card
  let scCorr := ddLJStageCost (P.execTime 0) (P.setupTime 0) S₀.card
  have hdist_lit : (ddLJ S₀ hk).ddNodeDist cLit .terminal = ((2 : ℝ) : WithTop ℝ) := by
    have h := (((ddLJStagedDP S₀).isExactDDFor_topDownDD hk scLit).coe_f_eq_ddNodeDist_iff_isMinOn
      hfeas0).mpr (hmin scLit)
    have hl : (ddLJStagedDP S₀).seqCost scLit [0] = 2 := by
      simpa [P, S₀, scLit] using (literalDDLJStageCost_k_one_ne_seqTime (P.execTime 0)
        (P.setupTime 0) (j := 0) (by norm_num [P])).1
    rw [hl] at h; exact h.symm
  have hdist_corr :
      (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ (P.execTime 0) (P.setupTime 0)) .terminal =
        ((3 : ℝ) : WithTop ℝ) := by
    have h := (((ddLJStagedDP S₀).isExactDDFor_topDownDD hk
        scCorr).coe_f_eq_ddNodeDist_iff_isMinOn hfeas0).mpr (hmin scCorr)
    have hc : (ddLJStagedDP S₀).seqCost scCorr [0] = 3 := by
      rw [StagedDP.seqCost_def, StagedDP.seqCostFrom_cons_of_lt _ _ hk]
      simp [P, S₀, scCorr]; norm_num
    rw [hc] at h; simpa [ddLJ_def, ddLJArcCost_def, scCorr] using h.symm
  refine ⟨hdist_lit, hdist_corr, ?_⟩
  rintro ⟨L, hnodup, hmem, hle⟩
  have h0L : (0 : Fin 1) ∈ L := (hmem 0).mpr rfl
  rcases L with _ | ⟨a, as⟩
  · simp at h0L
  · have ha : a = 0 := Fin.ext (by omega)
    subst ha
    rcases as with _ | ⟨b, bs⟩
    · simp [P, seqTime_singleton] at hle; norm_num at hle
    · have hb : b = 0 := Fin.ext (by omega)
      subst hb; simp at hnodup

private lemma seqCostFrom_ddLJStageCost_tail [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) :
    ∀ (js : List J) (l : ℕ) (S : Finset J) (prev : J),
      0 < l → l + js.length = S₀.card → ∀ (hne : js ≠ []),
        (ddLJStagedDP S₀).seqCostFrom (ddLJStageCost exec setup S₀.card) l (S, some prev) js =
          seqTailTime exec setup prev js + setup (js.getLast hne) none := by
  intro js
  induction js with
  | nil => intro _ _ _ _ _ hne; exact (hne rfl).elim
  | cons j js' ih =>
    intro l S prev hl0 hlen hne
    have hlt : l < S₀.card := by simp only [List.length_cons] at hlen; omega
    rw [StagedDP.seqCostFrom_cons_of_lt _ _ hlt, ddLJStageCost_apply]
    have hne0 : (⟨l, hlt⟩ : Fin S₀.card).val ≠ 0 := hl0.ne'
    simp only [hne0, ↓reduceIte, ddLJStagedDP_tran]
    cases js' with
    | nil =>
      have heq : (⟨l, hlt⟩ : Fin S₀.card).val + 1 = S₀.card := by
        simp only [List.length_singleton] at hlen; exact hlen
      simp only [heq, ↓reduceIte, StagedDP.seqCostFrom_nil, add_zero, seqTailTime_cons,
        seqTailTime_nil, List.getLast_singleton]
    | cons j' js'' =>
      have hlt1 : (⟨l, hlt⟩ : Fin S₀.card).val + 1 ≠ S₀.card := by
        simp only [List.length_cons] at hlen; dsimp only; omega
      simp only [hlt1, ↓reduceIte, add_zero]
      rw [ih (l + 1) (insert j S) j (by omega)
        (by simp only [List.length_cons] at hlen ⊢; omega) (List.cons_ne_nil j' js'')]
      have hlast : (j :: j' :: js'').getLast (List.cons_ne_nil j (j' :: js'')) =
          (j' :: js'').getLast (List.cons_ne_nil j' js'') :=
        List.getLast_cons (List.cons_ne_nil j' js'')
      rw [hlast]; simp only [seqTailTime_cons]; ring

theorem seqCost_ddLJStageCost_eq_seqTime [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) {L : List J} (hlen : L.length = S₀.card) :
    (ddLJStagedDP S₀).seqCost (ddLJStageCost exec setup S₀.card) L = seqTime exec setup L := by
  cases L with
  | nil => simp
  | cons j js =>
    have hlt : 0 < S₀.card := by simp only [List.length_cons] at hlen; omega
    rw [StagedDP.seqCost_def, ddLJStagedDP_init, StagedDP.seqCostFrom_cons_of_lt _ _ hlt,
      ddLJStageCost_apply]
    simp only [↓reduceIte, ddLJStagedDP_tran]
    cases js with
    | nil =>
      have heq : 0 + 1 = S₀.card := by simp only [List.length_singleton] at hlen; omega
      simp [heq, seqTime_singleton]
    | cons j' js' =>
      have hne : 0 + 1 ≠ S₀.card := by simp only [List.length_cons] at hlen; omega
      simp only [hne, ↓reduceIte, add_zero]
      rw [seqCostFrom_ddLJStageCost_tail S₀ exec setup (j' :: js') 1 (insert j ∅) j (by omega)
        (by simp only [List.length_cons] at hlen ⊢; omega) (List.cons_ne_nil j' js')]
      rw [seqTime_eq_prefix_add_setup (List.cons_ne_nil j (j' :: js')), seqPrefixTime_def,
        List.getLast_cons (List.cons_ne_nil j' js')]
      ring

/-- **Exactness Theorem for `DD-LJ`**: `ddLJ S₀ hk` with linear arc costs `ddLJArcCost` exactly
represents minimizing `seqTime exec setup` over all duplicate-free sequences of `S₀`. -/
theorem isExactDDFor_ddLJ [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) :
    IsExactDDFor (ddLJ S₀ hk) (ddLJArcCost S₀ exec setup)
      {L : List J | L.Nodup ∧ L.length = S₀.card ∧ ∀ j ∈ L, j ∈ S₀} id
      (seqTime exec setup) := by
  have hexact := (ddLJStagedDP S₀).isExactDDFor_topDownDD hk (ddLJStageCost exec setup S₀.card)
  rw [← ddLJ_def, ← show ddLJArcCost S₀ exec setup =
    (ddLJStagedDP S₀).topDownArcCost (ddLJStageCost exec setup S₀.card) from rfl] at hexact
  refine ⟨fun p hp ↦ ?_, fun L hL ↦ ?_⟩
  · obtain ⟨hfeas, hcost⟩ := hexact.paths_mem p hp
    have hL := (isDPFeasibleSeq_ddLJ_iff S₀).mp hfeas
    exact ⟨hL, by rw [hcost, seqCost_ddLJStageCost_eq_seqTime S₀ exec setup hL.2.1]⟩
  · exact hexact.mem_exists_path L ((isDPFeasibleSeq_ddLJ_iff S₀).mpr hL)

theorem ddLJ_ddNodeDist_terminal_le_iff [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (T : ℝ) :
    (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup) .terminal ≤ (T : WithTop ℝ) ↔
      ∃ L : List J, L.Nodup ∧ L.length = S₀.card ∧ (∀ j ∈ L, j ∈ S₀) ∧
        seqTime exec setup L ≤ T := by
  simpa [and_assoc] using (isExactDDFor_ddLJ S₀ hk exec setup).ddNodeDist_terminal_le_iff T

/-- Bridge between `DD-LJ` shortest-path feasibility and machine sequence feasibility
`IsMachineSeqFeasible` for a machine with nonempty assigned job set `S₀`. -/
theorem ddLJ_ddNodeDist_terminal_le_iff_isMachineSeqFeasible [DecidableEq J]
    {P : MachineSchedulingProblem J M Ω} {ω : Ω} {x : J → M → ℝ} {m : M}
    {S₀ : Finset J} (hS₀ : ∀ j : J, j ∈ S₀ ↔ x j m = 1) (hk : 0 < S₀.card) :
    (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ (P.execTime ω) (P.setupTime ω)) .terminal ≤
        (P.avail : WithTop ℝ) ↔
      P.IsMachineSeqFeasible ω x m := by
  rw [ddLJ_ddNodeDist_terminal_le_iff, MachineSchedulingProblem.isMachineSeqFeasible_iff]
  constructor
  · rintro ⟨L, hnodup, hlen, hmem, hle⟩
    exact ⟨L, hnodup, fun j ↦
      ((nodup_length_mem_iff_mem_iff.mp ⟨hnodup, hlen, hmem⟩).2 j).trans (hS₀ j), hle⟩
  · rintro ⟨L, hnodup, hmem, hle⟩
    have h := nodup_length_mem_iff_mem_iff.mpr ⟨hnodup, fun j ↦ (hmem j).trans (hS₀ j).symm⟩
    exact ⟨L, h.1, h.2.1, h.2.2, hle⟩

/-- Empty-machine bridge (`S₀ = ∅`): when no job is assigned to machine `m`,
`IsMachineSeqFeasible` reduces to `0 ≤ P.avail`. -/
theorem isMachineSeqFeasible_iff_zero_le_avail_of_empty
    {P : MachineSchedulingProblem J M Ω} {ω : Ω} {x : J → M → ℝ} {m : M}
    (hS₀ : ∀ j : J, x j m ≠ 1) :
    P.IsMachineSeqFeasible ω x m ↔ 0 ≤ P.avail := by
  rw [MachineSchedulingProblem.isMachineSeqFeasible_iff]
  constructor
  · rintro ⟨L, _, hmem, hle⟩
    cases L with
    | nil => simpa using hle
    | cons j _ => exact absurd ((hmem j).mp List.mem_cons_self) (hS₀ j)
  · intro h0
    exact ⟨[], List.nodup_nil, fun j ↦ ⟨fun h ↦ by simp at h, fun h ↦ absurd h (hS₀ j)⟩,
      by simpa using h0⟩

/-- Bridge from `DD-LJ` shortest-path feasibility to SCF subproblem feasibility on a nonempty
machine assignment. -/
theorem ddLJ_ddNodeDist_terminal_le_iff_isMachineSCFScheduleFeasible [Fintype J] [DecidableEq J]
    {P : MachineSchedulingProblem J M Ω} {ω : Ω} {x : J → M → ℝ} {m : M}
    (hx : ∀ j : J, Optimization.IsBinary (x j m)) (hT : 0 ≤ P.avail)
    (ht : ∀ j : J, 0 ≤ P.execTime ω j) (hd : ∀ j : J, ∀ k : Option J, 0 ≤ P.setupTime ω j k)
    (hpos : ∀ j k : J, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k))
    {S₀ : Finset J} (hS₀ : ∀ j : J, j ∈ S₀ ↔ x j m = 1) (hk : 0 < S₀.card) :
    (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ (P.execTime ω) (P.setupTime ω)) .terminal ≤
        (P.avail : WithTop ℝ) ↔
      P.IsMachineSCFScheduleFeasible ω x m :=
  (ddLJ_ddNodeDist_terminal_le_iff_isMachineSeqFeasible hS₀ hk).trans
    (isMachineSCFScheduleFeasible_iff_seq hx hT ht hd hpos).symm

end DDLJCost

/-! ### 3. Held–Karp Recursive Cost for `DD-JS` and Optimality Characterization -/

section DDJSCost
variable {J M Ω : Type*}

/-- Exact characterization of reachable states of `ddJSStagedDP S₀` at layer `l ≤ S₀.card`:
subsets `S ⊆ S₀` of cardinality `l`. -/
theorem mem_reachableStates_ddJS_iff [DecidableEq J] (S₀ : Finset J) {l : ℕ} (hl : l ≤ S₀.card)
    {S : Finset J} :
    S ∈ (ddJSStagedDP S₀).reachableStates l hl ↔ S ⊆ S₀ ∧ S.card = l := by
  induction l generalizing S with
  | zero =>
    rw [StagedDP.mem_reachableStates_zero_iff, ddJSStagedDP_init]
    exact ⟨fun h ↦ by subst h; exact ⟨Finset.empty_subset _, rfl⟩,
      fun ⟨_, hcard⟩ ↦ Finset.card_eq_zero.mp hcard⟩
  | succ l ih =>
    rw [StagedDP.mem_reachableStates_succ_iff]
    constructor
    · rintro ⟨T, hT, j, hj, htran⟩
      obtain ⟨hTsub, hTcard⟩ := (ih (Nat.le_of_succ_le hl)).mp hT
      rw [ddJSStagedDP_dom, Finset.mem_sdiff] at hj
      rw [ddJSStagedDP_tran] at htran; subst htran
      exact ⟨Finset.insert_subset_iff.mpr ⟨hj.1, hTsub⟩,
        by rw [Finset.card_insert_of_notMem hj.2, hTcard]⟩
    · rintro ⟨hsub, hcard⟩
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      refine ⟨S.erase j, (ih (Nat.le_of_succ_le hl)).mpr
        ⟨(Finset.erase_subset j S).trans hsub, by rw [Finset.card_erase_of_mem hj, hcard]; simp⟩,
        j, ?_, ?_⟩
      · rw [ddJSStagedDP_dom, Finset.mem_sdiff]; exact ⟨hsub hj, Finset.notMem_erase j S⟩
      · rw [ddJSStagedDP_tran, Finset.insert_erase hj]

theorem reachableStates_ddJS_eq_powersetCard [DecidableEq J] (S₀ : Finset J) (l : ℕ)
    (hl : l ≤ S₀.card) :
    (ddJSStagedDP S₀).reachableStates l hl = S₀.powersetCard l := by
  ext S; rw [mem_reachableStates_ddJS_iff, Finset.mem_powersetCard]

private lemma arcIn_ddJS_eq_ofReachable [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (b : TopDownArc (ddJSStagedDP S₀)) (l : Fin S₀.card)
    (S : (ddJSStagedDP S₀).reachableStates l.val l.isLt.le)
    (hl : b.stage.val + 1 = l.val) (hS : insert b.control.1 b.srcState.1 = S.1) :
    (ddJS S₀ hk).arcIn b = TopDownNode.ofReachable l S := by
  rw [ddJS_def, StagedDP.topDownDD_arcIn]
  have hnext : b.stage.val + 1 < S₀.card := by omega
  simp only [hnext, ↓reduceDIte]
  refine (ddJSStagedDP S₀).eq_of_layer_eq_of_nodeState?_eq hk ?_ ?_
  · rw [StagedDP.topDownDD_layer_ofReachable, StagedDP.topDownDD_layer_ofReachable]
    exact congrArg Fin.castSucc (Fin.ext hl)
  · rw [TopDownNode.nodeState?_ofReachable, TopDownNode.nodeState?_ofReachable]
    exact congrArg some hS

private lemma arcIn_ddJS_eq_terminal [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (b : TopDownArc (ddJSStagedDP S₀)) (hl : b.stage.val + 1 = S₀.card) :
    (ddJS S₀ hk).arcIn b = .terminal := by
  rw [ddJS_def, StagedDP.topDownDD_arcIn]
  have hnot : ¬ b.stage.val + 1 < S₀.card := by omega
  simp only [hnot, ↓reduceDIte]

theorem inArcs_ddJS_ofReachable_nonempty_of_pos [DecidableEq J] (S₀ : Finset J)
    (hk : 0 < S₀.card) {l : Fin S₀.card} (hl : 0 < l.val)
    (S : (ddJSStagedDP S₀).reachableStates l.val l.isLt.le) :
    ((ddJS S₀ hk).inArcs (TopDownNode.ofReachable l S)).Nonempty := by
  have hS := (mem_reachableStates_ddJS_iff S₀ l.isLt.le).mp S.2
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < S.1.card)
  let S' := S.1.erase j
  have hprev : l.val - 1 < S₀.card := by omega
  have hS' : S' ∈ (ddJSStagedDP S₀).reachableStates (l.val - 1) hprev.le :=
    (mem_reachableStates_ddJS_iff S₀ hprev.le).mpr
      ⟨(Finset.erase_subset j S.1).trans hS.1, by rw [Finset.card_erase_of_mem hj, hS.2]⟩
  have hjdom : j ∈ (ddJSStagedDP S₀).dom ⟨l.val - 1, hprev⟩ S' := by
    rw [ddJSStagedDP_dom, Finset.mem_sdiff]; exact ⟨hS.1 hj, Finset.notMem_erase j S.1⟩
  let b : TopDownArc (ddJSStagedDP S₀) := ⟨⟨l.val - 1, hprev⟩, ⟨S', hS'⟩, ⟨j, hjdom⟩⟩
  exact ⟨b, (ArcLayeredDD.mem_inArcs_iff _).mpr
    (arcIn_ddJS_eq_ofReachable S₀ hk b l S (by simp only [b]; omega) (Finset.insert_erase hj))⟩

theorem inArcs_ddJS_mid_nonempty [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    {l : Fin S₀.card} (hl : 0 < l.val) (S : (ddJSStagedDP S₀).reachableStates l.val l.isLt.le) :
    ((ddJS S₀ hk).inArcs (.mid l hl S)).Nonempty := by
  simpa [TopDownNode.ofReachable_of_pos hl] using
    inArcs_ddJS_ofReachable_nonempty_of_pos S₀ hk hl S

theorem inArcs_ddJS_arcOut_nonempty_of_pos [DecidableEq J] (S₀ : Finset J)
    (hk : 0 < S₀.card) {a : TopDownArc (ddJSStagedDP S₀)} (ha : 0 < a.stage.val) :
    ((ddJS S₀ hk).inArcs ((ddJS S₀ hk).arcOut a)).Nonempty := by
  rw [ddJS_arcOut]
  exact inArcs_ddJS_ofReachable_nonempty_of_pos S₀ hk ha a.srcState

private lemma control_notMem_srcState_ddJS [DecidableEq J] {S₀ : Finset J}
    (a : TopDownArc (ddJSStagedDP S₀)) : a.control.1 ∉ a.srcState.1 := by
  have hc : a.control.1 ∈ S₀ \ a.srcState.1 := a.control.2
  exact (Finset.mem_sdiff.mp hc).2

theorem inArcs_ddJS_terminal_nonempty [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card) :
    ((ddJS S₀ hk).inArcs .terminal).Nonempty := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hk
  let S' := S₀.erase j
  have hprev : S₀.card - 1 < S₀.card := by omega
  have hS' : S' ∈ (ddJSStagedDP S₀).reachableStates (S₀.card - 1) hprev.le :=
    (mem_reachableStates_ddJS_iff S₀ hprev.le).mpr
      ⟨Finset.erase_subset j S₀, by rw [Finset.card_erase_of_mem hj]⟩
  have hjdom : j ∈ (ddJSStagedDP S₀).dom ⟨S₀.card - 1, hprev⟩ S' := by
    rw [ddJSStagedDP_dom, Finset.mem_sdiff]; exact ⟨hj, Finset.notMem_erase j S₀⟩
  let b : TopDownArc (ddJSStagedDP S₀) := ⟨⟨S₀.card - 1, hprev⟩, ⟨S', hS'⟩, ⟨j, hjdom⟩⟩
  exact ⟨b, (ArcLayeredDD.mem_inArcs_iff _).mpr
    (arcIn_ddJS_eq_terminal S₀ hk b (by simp only [b]; omega))⟩

theorem stage_eq_of_mem_inArcs_ddJS_ofReachable [DecidableEq J] (S₀ : Finset J)
    (hk : 0 < S₀.card) {l : Fin S₀.card}
    {S : (ddJSStagedDP S₀).reachableStates l.val l.isLt.le} {b : TopDownArc (ddJSStagedDP S₀)}
    (hb : b ∈ (ddJS S₀ hk).inArcs (TopDownNode.ofReachable l S)) :
    b.stage.val + 1 = l.val ∧ insert b.control.1 b.srcState.1 = S.1 := by
  rw [ArcLayeredDD.mem_inArcs_iff] at hb
  have hlayer := congrArg (ddJS S₀ hk).layer hb
  have hsucc := IsUniformLayeredDD.layer_arcIn_eq_succ (D := ddJS S₀ hk) b
  rw [ddJS_def, StagedDP.topDownDD_layer_ofReachable] at hlayer
  rw [ddJS_def, StagedDP.topDownDD_arcOut, StagedDP.topDownDD_layer_ofReachable] at hsucc
  rw [hlayer] at hsucc
  simp only [Fin.val_castSucc] at hsucc
  have hst : b.stage.val + 1 = l.val := hsucc.symm
  rw [ddJS_def, StagedDP.topDownDD_arcIn] at hb
  have hnext : b.stage.val + 1 < S₀.card := by omega
  simp only [hnext, ↓reduceDIte] at hb
  exact ⟨hst, (StagedDP.ofReachable_inj hb).2⟩

theorem stage_eq_of_mem_inArcs_ddJS_terminal [DecidableEq J] (S₀ : Finset J)
    (hk : 0 < S₀.card) {b : TopDownArc (ddJSStagedDP S₀)}
    (hb : b ∈ (ddJS S₀ hk).inArcs .terminal) :
    b.stage.val + 1 = S₀.card ∧ insert b.control.1 b.srcState.1 = S₀ := by
  rw [ArcLayeredDD.mem_inArcs_iff] at hb
  have hsucc := IsUniformLayeredDD.layer_arcIn_eq_succ (D := ddJS S₀ hk) b
  rw [hb, ddJS_def, StagedDP.topDownDD_layer_terminal, Fin.val_last,
    StagedDP.topDownDD_arcOut, StagedDP.topDownDD_layer_ofReachable, Fin.val_castSucc] at hsucc
  have hst : b.stage.val + 1 = S₀.card := hsucc.symm
  have hsrc := (mem_reachableStates_ddJS_iff S₀ b.stage.isLt.le).mp b.srcState.2
  have hctrl : b.control.1 ∈ S₀ \ b.srcState.1 := b.control.2
  rw [Finset.mem_sdiff] at hctrl
  refine ⟨hst, Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hctrl.1, hsrc.1⟩) ?_⟩
  rw [Finset.card_insert_of_notMem hctrl.2, hsrc.2, hst]

/-- Auxiliary prefix Held–Karp cost computed by structural recursion on stage index `l : ℕ`. -/
noncomputable def ddJSPrefixArcCostAux [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) :
    ℕ → TopDownArc (ddJSStagedDP S₀) → ℝ
  | 0, a => exec a.control.1
  | l + 1, a =>
    if h : ((ddJS S₀ hk).inArcs ((ddJS S₀ hk).arcOut a)).Nonempty then
      ((ddJS S₀ hk).inArcs ((ddJS S₀ hk).arcOut a)).inf' h
        (fun b ↦ ddJSPrefixArcCostAux S₀ hk exec setup l b +
          setup b.control.1 (some a.control.1)) + exec a.control.1
    else exec a.control.1

/-- Accumulated prefix Held–Karp arc cost in `DD-JS` excluding the terminal return-to-dummy
setup. -/
noncomputable def ddJSPrefixArcCost [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (a : TopDownArc (ddJSStagedDP S₀)) : ℝ :=
  ddJSPrefixArcCostAux S₀ hk exec setup a.stage.val a

lemma ddJSPrefixArcCost_def [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (a : TopDownArc (ddJSStagedDP S₀)) :
    ddJSPrefixArcCost S₀ hk exec setup a =
      ddJSPrefixArcCostAux S₀ hk exec setup a.stage.val a := rfl

theorem ddJSPrefixArcCost_stage_zero [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) {a : TopDownArc (ddJSStagedDP S₀)}
    (ha : a.stage.val = 0) :
    ddJSPrefixArcCost S₀ hk exec setup a = exec a.control.1 := by
  rw [ddJSPrefixArcCost_def, congrArg (fun n ↦ ddJSPrefixArcCostAux S₀ hk exec setup n a) ha]
  rfl

private lemma finset_inf'_congr_fn {α : Type*} (s : Finset α) (hs : s.Nonempty)
    {f g : α → ℝ} (hfg : ∀ x ∈ s, f x = g x) :
    s.inf' hs f = s.inf' hs g := by
  refine le_antisymm (Finset.le_inf' hs _ fun x hx ↦ ?_) (Finset.le_inf' hs _ fun x hx ↦ ?_)
  · rw [← hfg x hx]; exact Finset.inf'_le f hx
  · rw [hfg x hx]; exact Finset.inf'_le g hx

private lemma finset_inf'_le_iff {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ)
    (T : ℝ) :
    s.inf' hs f ≤ T ↔ ∃ x ∈ s, f x ≤ T := by
  constructor
  · intro hinf
    obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_inf' hs f
    exact ⟨x, hx, heq ▸ hinf⟩
  · rintro ⟨x, hx, hle⟩
    exact (Finset.inf'_le f hx).trans hle

theorem ddJSPrefixArcCost_stage_succ [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) {a : TopDownArc (ddJSStagedDP S₀)} {l : ℕ}
    (ha : a.stage.val = l + 1) :
    ddJSPrefixArcCost S₀ hk exec setup a =
      ((ddJS S₀ hk).inArcs ((ddJS S₀ hk).arcOut a)).inf'
        (inArcs_ddJS_arcOut_nonempty_of_pos S₀ hk (by omega))
        (fun b ↦ ddJSPrefixArcCost S₀ hk exec setup b + setup b.control.1 (some a.control.1)) +
        exec a.control.1 := by
  have hne := inArcs_ddJS_arcOut_nonempty_of_pos S₀ hk (a := a) (by omega)
  rw [ddJSPrefixArcCost_def, congrArg (fun n ↦ ddJSPrefixArcCostAux S₀ hk exec setup n a) ha]
  simp only [ddJSPrefixArcCostAux, hne, ↓reduceDIte]
  congr 1
  refine finset_inf'_congr_fn _ _ fun b hb ↦ ?_
  rw [ddJS_arcOut] at hb
  have hb_stage := (stage_eq_of_mem_inArcs_ddJS_ofReachable S₀ hk hb).1
  rw [ddJSPrefixArcCost_def,
    congrArg (fun n ↦ ddJSPrefixArcCostAux S₀ hk exec setup n b) (show b.stage.val = l by omega)]

/-- Held–Karp nonlinear recursive arc cost for `DD-JS`, separating root execution cost
(`stage = 0`) and terminal return-to-dummy setup (`stage + 1 = S₀.card`) so both apply when
`S₀.card = 1`. -/
noncomputable def ddJSArcCost [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (a : TopDownArc (ddJSStagedDP S₀)) : ℝ :=
  ddJSPrefixArcCost S₀ hk exec setup a +
    if a.stage.val + 1 = S₀.card then setup a.control.1 none else 0

lemma ddJSArcCost_def [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) :
    ddJSArcCost S₀ hk exec setup = fun a ↦
      ddJSPrefixArcCost S₀ hk exec setup a +
        if a.stage.val + 1 = S₀.card then setup a.control.1 none else 0 := rfl

@[simp, grind =]
theorem ddJSArcCost_apply [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (a : TopDownArc (ddJSStagedDP S₀)) :
    ddJSArcCost S₀ hk exec setup a =
      ddJSPrefixArcCost S₀ hk exec setup a +
        if a.stage.val + 1 = S₀.card then setup a.control.1 none else 0 := rfl

theorem ddJSArcCost_eq_ddJSPrefixArcCost_of_lt [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) {a : TopDownArc (ddJSStagedDP S₀)}
    (hlt : a.stage.val + 1 < S₀.card) :
    ddJSArcCost S₀ hk exec setup a = ddJSPrefixArcCost S₀ hk exec setup a := by
  have hne : a.stage.val + 1 ≠ S₀.card := by omega
  simp [ddJSArcCost_apply, hne]

theorem ddJSArcCost_stage_zero [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) {a : TopDownArc (ddJSStagedDP S₀)}
    (ha : a.stage.val = 0) :
    ddJSArcCost S₀ hk exec setup a =
      exec a.control.1 + (if S₀.card = 1 then setup a.control.1 none else 0) := by
  rw [ddJSArcCost_apply, ddJSPrefixArcCost_stage_zero S₀ hk exec setup ha]
  congr 1
  split_ifs <;> first | rfl | omega

theorem ddJSArcCost_stage_succ [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) {a : TopDownArc (ddJSStagedDP S₀)} {l : ℕ}
    (ha : a.stage.val = l + 1) :
    ddJSArcCost S₀ hk exec setup a =
      ((ddJS S₀ hk).inArcs ((ddJS S₀ hk).arcOut a)).inf'
        (inArcs_ddJS_arcOut_nonempty_of_pos S₀ hk (by omega))
        (fun b ↦ ddJSArcCost S₀ hk exec setup b + setup b.control.1 (some a.control.1)) +
        exec a.control.1 +
        (if l + 2 = S₀.card then setup a.control.1 none else 0) := by
  rw [ddJSArcCost_apply, ddJSPrefixArcCost_stage_succ S₀ hk exec setup ha]
  have hif : (if a.stage.val + 1 = S₀.card then setup a.control.1 none else 0) =
      if l + 2 = S₀.card then setup a.control.1 none else 0 := by
    split_ifs <;> first | rfl | omega
  rw [hif]
  congr 1; congr 1
  refine finset_inf'_congr_fn _ _ fun b hb ↦ ?_
  rw [ddJS_arcOut] at hb
  have hb_st := (stage_eq_of_mem_inArcs_ddJS_ofReachable S₀ hk hb).1
  rw [ddJSArcCost_eq_ddJSPrefixArcCost_of_lt S₀ hk exec setup (by have := a.stage.isLt; omega)]

/-- Literal piecewise transcription of the `DD-JS` arc cost checking root exit (`stage = 0`)
before terminal entry (`stage + 1 = S₀.card`), which omits `setup a.control.1 none` when
`S₀.card = 1`. -/
noncomputable def literalDDJSArcCost [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (a : TopDownArc (ddJSStagedDP S₀)) : ℝ :=
  if a.stage.val = 0 then exec a.control.1
  else if a.stage.val + 1 = S₀.card then
    ddJSPrefixArcCost S₀ hk exec setup a + setup a.control.1 none
  else ddJSPrefixArcCost S₀ hk exec setup a

lemma literalDDJSArcCost_def [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) :
    literalDDJSArcCost S₀ hk exec setup = fun a ↦
      if a.stage.val = 0 then exec a.control.1
      else if a.stage.val + 1 = S₀.card then
        ddJSPrefixArcCost S₀ hk exec setup a + setup a.control.1 none
      else ddJSPrefixArcCost S₀ hk exec setup a := rfl

@[simp, grind =]
theorem literalDDJSArcCost_apply [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (a : TopDownArc (ddJSStagedDP S₀)) :
    literalDDJSArcCost S₀ hk exec setup a =
      if a.stage.val = 0 then exec a.control.1
      else if a.stage.val + 1 = S₀.card then
        ddJSPrefixArcCost S₀ hk exec setup a + setup a.control.1 none
      else ddJSPrefixArcCost S₀ hk exec setup a := rfl

/-- Concrete single-job counterexample for the literal `DD-JS` arc cost: on `S₀ = {0}` with
`exec 0 = 2`, `setup 0 none = 1`, and `avail = 2`, `literalDDJSArcCost` evaluates the unique
incoming terminal arc to `2 ≤ 2` even though `seqTime = 3 > 2`, while `ddJSArcCost` gives `3`. -/
theorem literalDDJSArcCost_k_one_counterexample :
    let S₀ : Finset (Fin 1) := {0}
    let hk : 0 < S₀.card := by decide
    let exec : Fin 1 → ℝ := fun _ ↦ 2
    let setup : Fin 1 → Option (Fin 1) → ℝ := fun _ _ ↦ 1
    let a : TopDownArc (ddJSStagedDP S₀) :=
      ⟨⟨0, hk⟩, ⟨∅, (ddJSStagedDP S₀).init_mem_reachableStates_zero _⟩, ⟨0, by decide⟩⟩
    a ∈ (ddJS S₀ hk).inArcs .terminal ∧
      literalDDJSArcCost S₀ hk exec setup a = 2 ∧
      ddJSArcCost S₀ hk exec setup a = 3 ∧
      seqTime exec setup [0] = 3 := by
  intro S₀ hk exec setup a
  refine ⟨(ArcLayeredDD.mem_inArcs_iff _).mpr ?_, ?_, ?_, ?_⟩
  · rw [ddJS_def, StagedDP.topDownDD_arcIn]; simp [S₀]
  · simp [literalDDJSArcCost, a, exec]
  · rw [ddJSArcCost_stage_zero S₀ hk exec setup (a := a) rfl]
    simp [S₀, a, exec, setup]; norm_num
  · simp [seqTime_singleton, exec, setup]; norm_num

private theorem exists_seq_eq_ddJSPrefixArcCost_aux [DecidableEq J] (S₀ : Finset J)
    (hk : 0 < S₀.card) (exec : J → ℝ) (setup : J → Option J → ℝ) :
    ∀ (m : ℕ) (a : TopDownArc (ddJSStagedDP S₀)), a.stage.val = m →
      ∃ (L : List J) (hne : L ≠ []),
        L.Nodup ∧ L.getLast hne = a.control.1 ∧
          (∀ x, x ∈ L ↔ x ∈ insert a.control.1 a.srcState.1) ∧
          seqPrefixTime exec setup L = ddJSPrefixArcCost S₀ hk exec setup a := by
  intro m
  induction m with
  | zero =>
    intro a ha
    have hsrc := (mem_reachableStates_ddJS_iff S₀ a.stage.isLt.le).mp a.srcState.2
    have hsemp : a.srcState.1 = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨[a.control.1], List.cons_ne_nil _ _, by simp, rfl, fun x ↦ by simp [hsemp], ?_⟩
    rw [seqPrefixTime_singleton, ddJSPrefixArcCost_stage_zero S₀ hk exec setup ha]
  | succ m ih =>
    intro a ha
    have hne_in := inArcs_ddJS_arcOut_nonempty_of_pos S₀ hk (a := a) (by omega)
    obtain ⟨b, hb_mem, hb_eq⟩ := Finset.exists_mem_eq_inf' hne_in
      (fun b ↦ ddJSPrefixArcCost S₀ hk exec setup b + setup b.control.1 (some a.control.1))
    have hb_mem' : b ∈ (ddJS S₀ hk).inArcs (TopDownNode.ofReachable a.stage a.srcState) := by
      rw [← ddJS_arcOut S₀ hk a]; exact hb_mem
    obtain ⟨hb_stage, hb_set⟩ := stage_eq_of_mem_inArcs_ddJS_ofReachable S₀ hk hb_mem'
    obtain ⟨L₀, hL₀_ne, hL₀_nodup, hL₀_last, hL₀_mem, hL₀_cost⟩ := ih b (by omega)
    have hctrl_not_src : a.control.1 ∉ a.srcState.1 := control_notMem_srcState_ddJS a
    have hctrl_not_L₀ : a.control.1 ∉ L₀ := fun hm ↦
      hctrl_not_src ((Finset.ext_iff.mp hb_set _).mp ((hL₀_mem a.control.1).mp hm))
    refine ⟨L₀ ++ [a.control.1], by simp, ?_, List.getLast_concat, fun x ↦ ?_, ?_⟩
    · exact List.nodup_append.mpr ⟨hL₀_nodup, List.nodup_singleton _, fun x hx y hy heq ↦ by
        simp only [List.mem_singleton] at hy; subst hy; subst heq; exact hctrl_not_L₀ hx⟩
    · simp only [List.mem_append, List.mem_singleton, Finset.mem_insert, hL₀_mem, hb_set]; tauto
    · rw [seqPrefixTime_concat_ne_nil exec setup hL₀_ne, hL₀_last, hL₀_cost,
        ddJSPrefixArcCost_stage_succ S₀ hk exec setup ha, hb_eq]

theorem exists_seq_eq_ddJSPrefixArcCost [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (a : TopDownArc (ddJSStagedDP S₀)) :
    ∃ (L : List J) (hne : L ≠ []),
      L.Nodup ∧ L.getLast hne = a.control.1 ∧
        (∀ x, x ∈ L ↔ x ∈ insert a.control.1 a.srcState.1) ∧
        seqPrefixTime exec setup L = ddJSPrefixArcCost S₀ hk exec setup a :=
  exists_seq_eq_ddJSPrefixArcCost_aux S₀ hk exec setup a.stage.val a rfl

private theorem ddJSPrefixArcCost_le_seqPrefixTime_aux [DecidableEq J] (S₀ : Finset J)
    (hk : 0 < S₀.card) (exec : J → ℝ) (setup : J → Option J → ℝ) :
    ∀ (m : ℕ) (a : TopDownArc (ddJSStagedDP S₀)), a.stage.val = m →
      ∀ (L : List J) (hne : L ≠ []), L.Nodup → L.getLast hne = a.control.1 →
        (∀ x, x ∈ L ↔ x ∈ insert a.control.1 a.srcState.1) →
        ddJSPrefixArcCost S₀ hk exec setup a ≤ seqPrefixTime exec setup L := by
  intro m
  induction m with
  | zero =>
    intro a ha L hne hnodup hlast hmem
    have hsrc := (mem_reachableStates_ddJS_iff S₀ a.stage.isLt.le).mp a.srcState.2
    have hsemp : a.srcState.1 = ∅ := Finset.card_eq_zero.mp (by omega)
    have hL1 : L = [a.control.1] := by
      rcases L with _ | ⟨x, xs⟩
      · exact (hne rfl).elim
      · have hx : x = a.control.1 := by simpa [hsemp] using (hmem x).mp List.mem_cons_self
        subst hx
        cases xs with
        | nil => rfl
        | cons y ys =>
          have hy : y = a.control.1 := by
            simpa [hsemp] using (hmem y).mp (List.mem_cons_of_mem _ List.mem_cons_self)
          subst hy; simp at hnodup
    subst hL1
    rw [ddJSPrefixArcCost_stage_zero S₀ hk exec setup ha, seqPrefixTime_singleton]
  | succ m ih =>
    intro a ha L hne hnodup hlast hmem
    have hctrl_not_src : a.control.1 ∉ a.srcState.1 := control_notMem_srcState_ddJS a
    have hsplit : L = L.dropLast ++ [a.control.1] := by
      rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
    let L₀ := L.dropLast
    have hnodup' : (L₀ ++ [a.control.1]).Nodup := hsplit ▸ hnodup
    have hL₀_nodup : L₀.Nodup := (List.nodup_append.mp hnodup').1
    have hnot_mem_L₀ : a.control.1 ∉ L₀ := fun hm ↦
      (List.nodup_append.mp hnodup').2.2 a.control.1 hm a.control.1 List.mem_cons_self rfl
    have hL₀_mem : ∀ x, x ∈ L₀ ↔ x ∈ a.srcState.1 := by
      intro x
      have hx := hmem x; rw [hsplit] at hx
      simp only [List.mem_append, List.mem_singleton, Finset.mem_insert] at hx
      exact ⟨fun hxL₀ ↦ (hx.mp (Or.inl hxL₀)).elim (fun h ↦ absurd (h ▸ hxL₀) hnot_mem_L₀) id,
        fun hxsrc ↦ (hx.mpr (Or.inr hxsrc)).elim id (fun h ↦ absurd (h ▸ hxsrc) hctrl_not_src)⟩
    have hsrc := (mem_reachableStates_ddJS_iff S₀ a.stage.isLt.le).mp a.srcState.2
    have hL₀_ne : L₀ ≠ [] := by
      intro hemp
      have hto : a.srcState.1 = ∅ := by ext x; rw [← hL₀_mem x, hemp]; simp
      rw [hto, Finset.card_empty] at hsrc; omega
    let last₀ := L₀.getLast hL₀_ne
    have hlast₀_mem : last₀ ∈ a.srcState.1 := (hL₀_mem last₀).mp (List.getLast_mem hL₀_ne)
    let S' := a.srcState.1.erase last₀
    have hm_lt : m < S₀.card := by omega
    have hS' : S' ∈ (ddJSStagedDP S₀).reachableStates m hm_lt.le :=
      (mem_reachableStates_ddJS_iff S₀ hm_lt.le).mpr
        ⟨(Finset.erase_subset last₀ a.srcState.1).trans hsrc.1,
         by rw [Finset.card_erase_of_mem hlast₀_mem, hsrc.2, ha, Nat.add_sub_cancel]⟩
    have hlast₀_dom : last₀ ∈ (ddJSStagedDP S₀).dom ⟨m, hm_lt⟩ S' := by
      rw [ddJSStagedDP_dom, Finset.mem_sdiff]
      exact ⟨hsrc.1 hlast₀_mem, Finset.notMem_erase last₀ a.srcState.1⟩
    let b : TopDownArc (ddJSStagedDP S₀) := ⟨⟨m, hm_lt⟩, ⟨S', hS'⟩, ⟨last₀, hlast₀_dom⟩⟩
    have hb_in : b ∈ (ddJS S₀ hk).inArcs ((ddJS S₀ hk).arcOut a) :=
      (ArcLayeredDD.mem_inArcs_iff _).mpr (arcIn_ddJS_eq_ofReachable S₀ hk b a.stage a.srcState
        (by simp only [b, ha]) (Finset.insert_erase hlast₀_mem))
    have hih := ih b rfl L₀ hL₀_ne hL₀_nodup rfl
      (fun x ↦ by rw [show insert b.control.1 b.srcState.1 = a.srcState.1 from
        Finset.insert_erase hlast₀_mem]; exact hL₀_mem x)
    have hinf := Finset.inf'_le (fun c ↦ ddJSPrefixArcCost S₀ hk exec setup c +
        setup c.control.1 (some a.control.1)) hb_in
    rw [ddJSPrefixArcCost_stage_succ S₀ hk exec setup ha]
    have hcat := seqPrefixTime_concat_ne_nil exec setup hL₀_ne a.control.1
    rw [← hsplit] at hcat
    change seqPrefixTime exec setup L =
      seqPrefixTime exec setup L₀ + setup last₀ (some a.control.1) + exec a.control.1 at hcat
    linarith

theorem ddJSPrefixArcCost_le_seqPrefixTime [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (a : TopDownArc (ddJSStagedDP S₀))
    {L : List J} (hne : L ≠ []) (hnodup : L.Nodup) (hlast : L.getLast hne = a.control.1)
    (hmem : ∀ x, x ∈ L ↔ x ∈ insert a.control.1 a.srcState.1) :
    ddJSPrefixArcCost S₀ hk exec setup a ≤ seqPrefixTime exec setup L :=
  ddJSPrefixArcCost_le_seqPrefixTime_aux S₀ hk exec setup a.stage.val a rfl L hne hnodup
    hlast hmem

private lemma exists_arc_ddJS_of_seq [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) {S : Finset J} (hSsub : S ⊆ S₀) (hSpos : 0 < S.card)
    {L : List J} (hLnodup : L.Nodup) (hLmem : ∀ j, j ∈ L ↔ j ∈ S) :
    ∃ (b : TopDownArc (ddJSStagedDP S₀)) (hne : L ≠ []),
      b.stage.val + 1 = S.card ∧ insert b.control.1 b.srcState.1 = S ∧
      L.getLast hne = b.control.1 ∧
      ddJSPrefixArcCost S₀ hk exec setup b ≤ seqPrefixTime exec setup L := by
  have hLne : L ≠ [] := by
    intro hemp
    have : S = ∅ := by ext x; rw [← hLmem x, hemp]; simp
    rw [this, Finset.card_empty] at hSpos; omega
  let last := L.getLast hLne
  have hlast_mem : last ∈ S := (hLmem last).mp (List.getLast_mem hLne)
  let S' := S.erase last
  have hScard_le : S.card ≤ S₀.card := Finset.card_le_card hSsub
  have hprev_lt : S.card - 1 < S₀.card := by omega
  have hS' : S' ∈ (ddJSStagedDP S₀).reachableStates (S.card - 1) hprev_lt.le :=
    (mem_reachableStates_ddJS_iff S₀ hprev_lt.le).mpr
      ⟨(Finset.erase_subset last S).trans hSsub, by rw [Finset.card_erase_of_mem hlast_mem]⟩
  have hlast_dom : last ∈ (ddJSStagedDP S₀).dom ⟨S.card - 1, hprev_lt⟩ S' := by
    rw [ddJSStagedDP_dom, Finset.mem_sdiff]; exact ⟨hSsub hlast_mem, Finset.notMem_erase last S⟩
  let b : TopDownArc (ddJSStagedDP S₀) := ⟨⟨S.card - 1, hprev_lt⟩, ⟨S', hS'⟩, ⟨last, hlast_dom⟩⟩
  have hb_set : insert b.control.1 b.srcState.1 = S := Finset.insert_erase hlast_mem
  exact ⟨b, hLne, by simp only [b]; omega, hb_set, rfl,
    ddJSPrefixArcCost_le_seqPrefixTime S₀ hk exec setup b hLne hLnodup rfl
      (fun x ↦ by rw [hb_set]; exact hLmem x)⟩

/-- **Held–Karp Intermediate Node Theorem**: at any reachable intermediate node `(l, S)` of `ddJS`
(`0 < l < S₀.card`), a threshold `T` is achieved by some incoming arc cost under `ddJSArcCost` if
and only if some permutation of `S` has prefix time at most `T`. -/
theorem ddJSArcCost_mid_le_iff [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) {l : Fin S₀.card} (hl : 0 < l.val)
    (S : (ddJSStagedDP S₀).reachableStates l.val l.isLt.le) (T : ℝ) :
    (∃ b ∈ (ddJS S₀ hk).inArcs (.mid l hl S), ddJSArcCost S₀ hk exec setup b ≤ T) ↔
      ∃ L : List J, L.Nodup ∧ (∀ j, j ∈ L ↔ j ∈ S.1) ∧ seqPrefixTime exec setup L ≤ T := by
  constructor
  · rintro ⟨b, hb_mem, hb_le⟩
    have hb_of : b ∈ (ddJS S₀ hk).inArcs (TopDownNode.ofReachable l S) := by
      simpa [TopDownNode.ofReachable_of_pos hl] using hb_mem
    obtain ⟨hb_stage, hb_set⟩ := stage_eq_of_mem_inArcs_ddJS_ofReachable S₀ hk hb_of
    rw [ddJSArcCost_eq_ddJSPrefixArcCost_of_lt S₀ hk exec setup (by omega)] at hb_le
    obtain ⟨L, _, hLnodup, _, hLmem, hLcost⟩ := exists_seq_eq_ddJSPrefixArcCost S₀ hk exec setup b
    exact ⟨L, hLnodup, fun j ↦ by rw [hLmem j, hb_set], by linarith⟩
  · rintro ⟨L, hLnodup, hLmem, hLle⟩
    have hS := (mem_reachableStates_ddJS_iff S₀ l.isLt.le).mp S.2
    obtain ⟨b, _, hb_st, hb_set, _, hb_cost⟩ :=
      exists_arc_ddJS_of_seq S₀ hk exec setup hS.1 (by omega) hLnodup hLmem
    have hb_in : b ∈ (ddJS S₀ hk).inArcs (.mid l hl S) := by
      rw [← TopDownNode.ofReachable_of_pos hl, ArcLayeredDD.mem_inArcs_iff]
      exact arcIn_ddJS_eq_ofReachable S₀ hk b l S (by omega) hb_set
    refine ⟨b, hb_in, ?_⟩
    rw [ddJSArcCost_eq_ddJSPrefixArcCost_of_lt S₀ hk exec setup (by have := l.isLt; omega)]
    exact hb_cost.trans hLle

theorem inf_inArcs_mid_ddJSArcCost_le_iff [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) {l : Fin S₀.card} (hl : 0 < l.val)
    (S : (ddJSStagedDP S₀).reachableStates l.val l.isLt.le) (T : ℝ) :
    ((ddJS S₀ hk).inArcs (.mid l hl S)).inf' (inArcs_ddJS_mid_nonempty S₀ hk hl S)
        (ddJSArcCost S₀ hk exec setup) ≤ T ↔
      ∃ L : List J, L.Nodup ∧ (∀ j, j ∈ L ↔ j ∈ S.1) ∧ seqPrefixTime exec setup L ≤ T := by
  rw [finset_inf'_le_iff, ddJSArcCost_mid_le_iff]

/-- **Held–Karp Terminal Theorem**: at the terminal node `t̂` of `ddJS`, a threshold `T` is
achieved by some incoming arc under `ddJSArcCost` if and only if some permutation of `S₀` has
total time `seqTime` at most `T`. -/
theorem ddJSArcCost_terminal_le_iff [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (T : ℝ) :
    (∃ b ∈ (ddJS S₀ hk).inArcs .terminal, ddJSArcCost S₀ hk exec setup b ≤ T) ↔
      ∃ L : List J, L.Nodup ∧ (∀ j, j ∈ L ↔ j ∈ S₀) ∧ seqTime exec setup L ≤ T := by
  constructor
  · rintro ⟨b, hb_mem, hb_le⟩
    obtain ⟨hb_stage, hb_set⟩ := stage_eq_of_mem_inArcs_ddJS_terminal S₀ hk hb_mem
    obtain ⟨L, hLne, hLnodup, hLlast, hLmem, hLcost⟩ :=
      exists_seq_eq_ddJSPrefixArcCost S₀ hk exec setup b
    refine ⟨L, hLnodup, fun j ↦ by rw [hLmem j, hb_set], ?_⟩
    rw [seqTime_eq_prefix_add_setup hLne, hLlast, hLcost]
    simpa [ddJSArcCost_apply, hb_stage] using hb_le
  · rintro ⟨L, hLnodup, hLmem, hLle⟩
    obtain ⟨b, hLne, hb_st, _, hlast, hb_cost⟩ :=
      exists_arc_ddJS_of_seq S₀ hk exec setup Finset.Subset.rfl hk hLnodup hLmem
    have hb_in : b ∈ (ddJS S₀ hk).inArcs .terminal :=
      (ArcLayeredDD.mem_inArcs_iff _).mpr (arcIn_ddJS_eq_terminal S₀ hk b hb_st)
    refine ⟨b, hb_in, ?_⟩
    rw [ddJSArcCost_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hb_st h), ← hlast]
    rw [seqTime_eq_prefix_add_setup hLne] at hLle
    linarith

theorem inf_inArcs_terminal_ddJSArcCost_le_iff [DecidableEq J] (S₀ : Finset J)
    (hk : 0 < S₀.card) (exec : J → ℝ) (setup : J → Option J → ℝ) (T : ℝ) :
    ((ddJS S₀ hk).inArcs .terminal).inf' (inArcs_ddJS_terminal_nonempty S₀ hk)
        (ddJSArcCost S₀ hk exec setup) ≤ T ↔
      ∃ L : List J, L.Nodup ∧ (∀ j, j ∈ L ↔ j ∈ S₀) ∧ seqTime exec setup L ≤ T := by
  rw [finset_inf'_le_iff, ddJSArcCost_terminal_le_iff]

theorem ddJSArcCost_terminal_le_iff_isMachineSeqFeasible [DecidableEq J]
    {P : MachineSchedulingProblem J M Ω} {ω : Ω} {x : J → M → ℝ} {m : M}
    {S₀ : Finset J} (hS₀ : ∀ j : J, j ∈ S₀ ↔ x j m = 1) (hk : 0 < S₀.card) :
    (∃ b ∈ (ddJS S₀ hk).inArcs .terminal,
        ddJSArcCost S₀ hk (P.execTime ω) (P.setupTime ω) b ≤ P.avail) ↔
      P.IsMachineSeqFeasible ω x m := by
  rw [ddJSArcCost_terminal_le_iff, MachineSchedulingProblem.isMachineSeqFeasible_iff]
  exact exists_congr fun L ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ forall_congr' fun j ↦ iff_congr Iff.rfl (hS₀ j)

theorem inf_inArcs_terminal_ddJSArcCost_le_iff_isMachineSeqFeasible [DecidableEq J]
    {P : MachineSchedulingProblem J M Ω} {ω : Ω} {x : J → M → ℝ} {m : M}
    {S₀ : Finset J} (hS₀ : ∀ j : J, j ∈ S₀ ↔ x j m = 1) (hk : 0 < S₀.card) :
    ((ddJS S₀ hk).inArcs .terminal).inf' (inArcs_ddJS_terminal_nonempty S₀ hk)
        (ddJSArcCost S₀ hk (P.execTime ω) (P.setupTime ω)) ≤ P.avail ↔
      P.IsMachineSeqFeasible ω x m := by
  rw [inf_inArcs_terminal_ddJSArcCost_le_iff, MachineSchedulingProblem.isMachineSeqFeasible_iff]
  exact exists_congr fun L ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ forall_congr' fun j ↦ iff_congr Iff.rfl (hS₀ j)

theorem inf_inArcs_terminal_ddJSArcCost_le_iff_isMachineSCFScheduleFeasible [Fintype J]
    [DecidableEq J] {P : MachineSchedulingProblem J M Ω} {ω : Ω} {x : J → M → ℝ} {m : M}
    (hx : ∀ j : J, Optimization.IsBinary (x j m)) (hT : 0 ≤ P.avail)
    (ht : ∀ j : J, 0 ≤ P.execTime ω j) (hd : ∀ j : J, ∀ k : Option J, 0 ≤ P.setupTime ω j k)
    (hpos : ∀ j k : J, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k))
    {S₀ : Finset J} (hS₀ : ∀ j : J, j ∈ S₀ ↔ x j m = 1) (hk : 0 < S₀.card) :
    ((ddJS S₀ hk).inArcs .terminal).inf' (inArcs_ddJS_terminal_nonempty S₀ hk)
        (ddJSArcCost S₀ hk (P.execTime ω) (P.setupTime ω)) ≤ P.avail ↔
      P.IsMachineSCFScheduleFeasible ω x m :=
  (inf_inArcs_terminal_ddJSArcCost_le_iff_isMachineSeqFeasible hS₀ hk).trans
    (isMachineSCFScheduleFeasible_iff_seq hx hT ht hd hpos).symm

end DDJSCost

/-! ### 4. Reachable State Counts, Exact Diagram Sizes, and Factorial Comparison -/

section DiagramCounts
variable {J : Type*}

theorem card_reachableStates_ddJS [DecidableEq J] (S₀ : Finset J) (l : ℕ) (hl : l ≤ S₀.card) :
    ((ddJSStagedDP S₀).reachableStates l hl).card = S₀.card.choose l := by
  rw [reachableStates_ddJS_eq_powersetCard, Finset.card_powersetCard]

theorem mem_reachableStates_ddLJ_iff [DecidableEq J] (S₀ : Finset J) {l : ℕ} (hl : l ≤ S₀.card)
    {S : Finset J} {last : Option J} :
    (S, last) ∈ (ddLJStagedDP S₀).reachableStates l hl ↔
      S ⊆ S₀ ∧ S.card = l ∧ (if l = 0 then last = none else ∃ j ∈ S, last = some j) := by
  induction l generalizing S last with
  | zero =>
    rw [StagedDP.mem_reachableStates_zero_iff, ddLJStagedDP_init, Prod.ext_iff]
    simp only [↓reduceIte]
    exact ⟨by rintro ⟨rfl, rfl⟩; exact ⟨Finset.empty_subset _, rfl, rfl⟩,
      by rintro ⟨_, hcard, rfl⟩; exact ⟨Finset.card_eq_zero.mp hcard, rfl⟩⟩
  | succ l ih =>
    rw [StagedDP.mem_reachableStates_succ_iff]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    constructor
    · rintro ⟨⟨S', last'⟩, hS', j, hj, htran⟩
      obtain ⟨hS'sub, hS'card, _⟩ := (ih (Nat.le_of_succ_le hl)).mp hS'
      rw [ddLJStagedDP_dom, Finset.mem_sdiff] at hj
      rw [ddLJStagedDP_tran, Prod.ext_iff] at htran
      rcases htran with ⟨rfl, rfl⟩
      exact ⟨Finset.insert_subset_iff.mpr ⟨hj.1, hS'sub⟩,
        by rw [Finset.card_insert_of_notMem hj.2, hS'card], ⟨j, Finset.mem_insert_self j S', rfl⟩⟩
    · rintro ⟨hsub, hcard, j, hj, rfl⟩
      let S' := S.erase j
      have hS'sub : S' ⊆ S₀ := (Finset.erase_subset j S).trans hsub
      have hS'card : S'.card = l := by rw [Finset.card_erase_of_mem hj, hcard]; simp
      have hjdom : ∀ l', j ∈ (ddLJStagedDP S₀).dom ⟨l, hl⟩ (S', l') := by
        intro _; rw [ddLJStagedDP_dom, Finset.mem_sdiff]; exact ⟨hsub hj, Finset.notMem_erase j S⟩
      by_cases hl0 : l = 0
      · subst hl0
        exact ⟨(S', none), (ih (Nat.le_of_succ_le hl)).mpr ⟨hS'sub, hS'card, by simp⟩,
          j, hjdom none, by rw [ddLJStagedDP_tran, Finset.insert_erase hj]⟩
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S'.card)
        refine ⟨(S', some x), (ih (Nat.le_of_succ_le hl)).mpr
          ⟨hS'sub, hS'card, ?_⟩, j, hjdom (some x), ?_⟩
        · simp only [hl0, ↓reduceIte]; exact ⟨x, hx, rfl⟩
        · rw [ddLJStagedDP_tran, Finset.insert_erase hj]

theorem card_reachableStates_ddLJ_of_pos [DecidableEq J] (S₀ : Finset J) {l : ℕ} (hl0 : 0 < l)
    (hl : l ≤ S₀.card) :
    ((ddLJStagedDP S₀).reachableStates l hl).card = l * S₀.card.choose l := by
  let e : ↥((ddLJStagedDP S₀).reachableStates l hl) ≃ (S : ↥(S₀.powersetCard l)) × ↥S.1 :=
    { toFun := fun p ↦
        let hp := (mem_reachableStates_ddLJ_iff S₀ hl).mp p.2
        have hex : ∃ j ∈ p.1.1, p.1.2 = some j := by simpa [hl0.ne'] using hp.2.2
        have hsome : p.1.2.isSome := by rcases hex with ⟨j, _, hj⟩; simp [hj]
        have hmem : p.1.2.get hsome ∈ p.1.1 := by rcases hex with ⟨j, hjmem, hj⟩; simpa [hj]
        ⟨⟨p.1.1, Finset.mem_powersetCard.mpr ⟨hp.1, hp.2.1⟩⟩, ⟨p.1.2.get hsome, hmem⟩⟩
      invFun := fun q ↦
        let hq := Finset.mem_powersetCard.mp q.1.2
        ⟨(q.1.1, some q.2.1), (mem_reachableStates_ddLJ_iff S₀ hl).mpr
          ⟨hq.1, hq.2, by simp [hl0.ne']⟩⟩
      left_inv := fun ⟨⟨S, last⟩, hp⟩ ↦ Subtype.ext <| by
        have hp' := (mem_reachableStates_ddLJ_iff S₀ hl).mp hp
        rcases (by simpa [hl0.ne'] using hp'.2.2 : ∃ j ∈ S, last = some j) with ⟨j, _, rfl⟩
        rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
  have hsum : (∑ S : ↥(S₀.powersetCard l), Fintype.card ↥S.1) =
      ∑ _ : ↥(S₀.powersetCard l), l :=
    Finset.sum_congr rfl fun S _ ↦ by rw [Fintype.card_coe, (Finset.mem_powersetCard.mp S.2).2]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
    smul_eq_mul, Nat.mul_comm]

private lemma sum_fin_pos_subtype {k : ℕ} (hk : 0 < k) (f : ℕ → ℕ) :
    (∑ l : {l : Fin k // 0 < l.val}, f l.1.val) + f 0 = ∑ l ∈ Finset.range k, f l := by
  classical
  let zeroFin : Fin k := ⟨0, hk⟩
  have hfilt : Finset.univ.filter (fun l : Fin k ↦ 0 < l.val) = Finset.univ.erase zeroFin := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff,
      and_true]
    exact ⟨fun h h0 ↦ absurd (show l.val = 0 from h0) h.ne', fun h0 ↦ Nat.pos_of_ne_zero h0⟩
  have hsub : (∑ l : {l : Fin k // 0 < l.val}, f l.1.val) =
      ∑ l ∈ Finset.univ.erase zeroFin, f l.val := by
    rw [← hfilt]
    exact (Finset.sum_subtype (Finset.univ.filter (fun l : Fin k ↦ 0 < l.val))
      (fun _ ↦ by simp) (fun l : Fin k ↦ f l.val)).symm
  have herase := Finset.add_sum_erase Finset.univ (fun l : Fin k ↦ f l.val)
    (Finset.mem_univ zeroFin)
  have hfin : (∑ l : Fin k, f l.val) = ∑ l ∈ Finset.range k, f l :=
    Fin.sum_univ_eq_sum_range f k
  rw [hsub, ← hfin, ← herase, Nat.add_comm]

/-- Exact node count of `DD-JS` on nonempty `S₀`: `|N(DD-JS)| = 2 ^ |S₀|`. -/
theorem card_topDownNode_ddJS [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card) :
    Fintype.card (TopDownNode (ddJSStagedDP S₀)) = 2 ^ S₀.card := by
  rw [StagedDP.card_topDownNode]
  have hsum : (∑ l : {l : Fin S₀.card // 0 < l.val},
      ((ddJSStagedDP S₀).reachableStates l.1.val l.1.isLt.le).card) =
      ∑ l : {l : Fin S₀.card // 0 < l.val}, S₀.card.choose l.1.val :=
    Finset.sum_congr rfl fun l _ ↦ card_reachableStates_ddJS S₀ l.1.val l.1.isLt.le
  have hsplit := sum_fin_pos_subtype hk (fun l ↦ S₀.card.choose l)
  have htot := Nat.sum_range_choose S₀.card
  rw [Finset.sum_range_succ, Nat.choose_self] at htot
  rw [hsum]; rw [Nat.choose_zero_right] at hsplit; omega

private lemma sum_range_mul_choose (k : ℕ) :
    ∑ l ∈ Finset.range (k + 1), l * k.choose l = k * 2 ^ (k - 1) := by
  cases k with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ', Nat.zero_mul, Nat.add_zero]
    have hcongr : (∑ l ∈ Finset.range (n + 1), (l + 1) * (n + 1).choose (l + 1)) =
        ∑ l ∈ Finset.range (n + 1), (n + 1) * n.choose l :=
      Finset.sum_congr rfl fun l _ ↦ (Nat.mul_comm _ _).trans (Nat.add_one_mul_choose_eq n l).symm
    rw [hcongr, ← Finset.mul_sum, Nat.sum_range_choose, Nat.add_sub_cancel]

/-- Exact node count of `DD-LJ` on nonempty `S₀`: `|N(DD-LJ)| = |S₀| * (2 ^ (|S₀| - 1) - 1) + 2`.
-/
theorem card_topDownNode_ddLJ [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card) :
    Fintype.card (TopDownNode (ddLJStagedDP S₀)) =
      S₀.card * (2 ^ (S₀.card - 1) - 1) + 2 := by
  rw [StagedDP.card_topDownNode]
  have hsum : (∑ l : {l : Fin S₀.card // 0 < l.val},
      ((ddLJStagedDP S₀).reachableStates l.1.val l.1.isLt.le).card) =
      ∑ l : {l : Fin S₀.card // 0 < l.val}, l.1.val * S₀.card.choose l.1.val :=
    Finset.sum_congr rfl fun l _ ↦ card_reachableStates_ddLJ_of_pos S₀ l.2 l.1.isLt.le
  have hsplit := sum_fin_pos_subtype hk (fun l ↦ l * S₀.card.choose l)
  have htot := sum_range_mul_choose S₀.card
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.mul_one] at htot
  have hmul : S₀.card * (2 ^ (S₀.card - 1) - 1) + S₀.card = S₀.card * 2 ^ (S₀.card - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have : S₀.card ≤ S₀.card * 2 ^ (S₀.card - 1) :=
      Nat.le_mul_of_pos_right S₀.card (Nat.pow_pos (by decide))
    omega
  rw [hsum]; rw [Nat.zero_mul, Nat.add_zero] at hsplit; omega

/-- Node-count monotonicity from `DD-LJ` to `DD-JS` via DP coarsening. -/
theorem card_topDownNode_ddJS_le_ddLJ [DecidableEq J] (S₀ : Finset J) :
    Fintype.card (TopDownNode (ddJSStagedDP S₀)) ≤
      Fintype.card (TopDownNode (ddLJStagedDP S₀)) :=
  (isDPCoarsening_ddLJ_ddJS S₀).card_topDownNode_le

/-- Strict node-count reduction `|N(DD-JS)| < |N(DD-LJ)|` whenever at least 3 jobs are assigned,
witnessed at layer `2` where `({j₁, j₂}, some j₁)` and `({j₁, j₂}, some j₂)` merge into
`{j₁, j₂}`. -/
theorem card_topDownNode_ddJS_lt_ddLJ [DecidableEq J] (S₀ : Finset J) (h3 : 3 ≤ S₀.card) :
    Fintype.card (TopDownNode (ddJSStagedDP S₀)) <
      Fintype.card (TopDownNode (ddLJStagedDP S₀)) := by
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S₀.card)
  let l2 : Fin S₀.card := ⟨2, by omega⟩
  have hpair_sub : ({j₁, j₂} : Finset J) ⊆ S₀ :=
    Finset.insert_subset_iff.mpr ⟨hj₁, Finset.singleton_subset_iff.mpr hj₂⟩
  have hpair_card : ({j₁, j₂} : Finset J).card = 2 := Finset.card_pair hne
  let s₁ : Finset J × Option J := ({j₁, j₂}, some j₁)
  let s₂ : Finset J × Option J := ({j₁, j₂}, some j₂)
  have hs₁ : s₁ ∈ (ddLJStagedDP S₀).reachableStates l2.val l2.isLt.le :=
    (mem_reachableStates_ddLJ_iff S₀ l2.isLt.le).mpr ⟨hpair_sub, hpair_card, by simp [l2]⟩
  have hs₂ : s₂ ∈ (ddLJStagedDP S₀).reachableStates l2.val l2.isLt.le :=
    (mem_reachableStates_ddLJ_iff S₀ l2.isLt.le).mpr ⟨hpair_sub, hpair_card, by simp [l2]⟩
  have hsne : s₁ ≠ s₂ := fun heq ↦ hne (Option.some.inj (congrArg Prod.snd heq))
  exact (isDPCoarsening_ddLJ_ddJS S₀).card_topDownNode_lt_of_merge (l := l2) (by simp [l2])
    hs₁ hs₂ hsne rfl

private lemma pow_le_factorial_of_four_le {m : ℕ} (hm : 4 ≤ m) : 2 ^ m ≤ Nat.factorial m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

/-- For `5 ≤ |S₀|`, the `DD-LJ` node count satisfies the factorial upper bound `≤ |S₀|!`. -/
theorem card_topDownNode_ddLJ_le_factorial [DecidableEq J] (S₀ : Finset J) (h5 : 5 ≤ S₀.card) :
    Fintype.card (TopDownNode (ddLJStagedDP S₀)) ≤ Nat.factorial S₀.card := by
  have hk : 0 < S₀.card := by omega
  rw [card_topDownNode_ddLJ S₀ hk]
  have hpow : 2 ^ (S₀.card - 1) ≤ Nat.factorial (S₀.card - 1) :=
    pow_le_factorial_of_four_le (by omega)
  have hfac : S₀.card * Nat.factorial (S₀.card - 1) = Nat.factorial S₀.card := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [hm, Nat.succ_sub_one, Nat.factorial_succ]
  have hle : S₀.card * (2 ^ (S₀.card - 1) - 1) + 2 ≤ S₀.card * 2 ^ (S₀.card - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hmul : S₀.card ≤ S₀.card * 2 ^ (S₀.card - 1) :=
      Nat.le_mul_of_pos_right S₀.card (Nat.pow_pos (by decide))
    omega
  exact hle.trans ((Nat.mul_le_mul_left S₀.card hpow).trans hfac.le)

/-- For `1 ≤ |S₀| ≤ 4`, the `DD-LJ` node count strictly exceeds `|S₀|!` (giving `2 > 1`, `4 > 2`,
`11 > 6`, and `30 > 24`). -/
theorem factorial_lt_card_topDownNode_ddLJ_of_le_four [DecidableEq J] (S₀ : Finset J)
    (h1 : 1 ≤ S₀.card) (h4 : S₀.card ≤ 4) :
    Nat.factorial S₀.card < Fintype.card (TopDownNode (ddLJStagedDP S₀)) := by
  rw [card_topDownNode_ddLJ S₀ h1]
  generalize S₀.card = k at h1 h4 ⊢
  interval_cases k <;> decide

end DiagramCounts

/-! ### 5. Worked 3-Job Examples (`DD-LJ` and `DD-JS` on `Fin 3`) -/

section WorkedExamples

/-- Worked 3-job `DD-LJ` example on `Finset.univ : Finset (Fin 3)`: total node count `11` with
layer widths `(1, 3, 6, 1)`. -/
theorem exampleDDLJ_counts :
    let S₀ : Finset (Fin 3) := Finset.univ
    let hk : 0 < S₀.card := by decide
    Fintype.card (TopDownNode (ddLJStagedDP S₀)) = 11 ∧
      ((ddLJ S₀ hk).layerNodes 0).card = 1 ∧
      ((ddLJ S₀ hk).layerNodes (⟨1, by decide⟩ : Fin S₀.card).castSucc).card = 3 ∧
      ((ddLJ S₀ hk).layerNodes (⟨2, by decide⟩ : Fin S₀.card).castSucc).card = 6 ∧
      ((ddLJ S₀ hk).layerNodes (Fin.last S₀.card)).card = 1 := by
  intro S₀ hk
  have hcard : S₀.card = 3 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_topDownNode_ddLJ S₀ hk, hcard]; norm_num
  · rw [ddLJ_def, StagedDP.card_layerNodes_zero]
  · rw [ddLJ_def, StagedDP.card_layerNodes_castSucc,
      card_reachableStates_ddLJ_of_pos S₀ (by decide) (by decide)]
    change 1 * S₀.card.choose 1 = 3; rw [hcard]; norm_num
  · rw [ddLJ_def, StagedDP.card_layerNodes_castSucc,
      card_reachableStates_ddLJ_of_pos S₀ (by decide) (by decide)]
    change 2 * S₀.card.choose 2 = 6; rw [hcard]; norm_num
  · rw [ddLJ_def, StagedDP.card_layerNodes_last]

/-- Worked 3-job `DD-JS` example on `Finset.univ : Finset (Fin 3)`: total node count `8` with
layer widths `(1, 3, 3, 1)`. -/
theorem exampleDDJS_counts :
    let S₀ : Finset (Fin 3) := Finset.univ
    let hk : 0 < S₀.card := by decide
    Fintype.card (TopDownNode (ddJSStagedDP S₀)) = 8 ∧
      ((ddJS S₀ hk).layerNodes 0).card = 1 ∧
      ((ddJS S₀ hk).layerNodes (⟨1, by decide⟩ : Fin S₀.card).castSucc).card = 3 ∧
      ((ddJS S₀ hk).layerNodes (⟨2, by decide⟩ : Fin S₀.card).castSucc).card = 3 ∧
      ((ddJS S₀ hk).layerNodes (Fin.last S₀.card)).card = 1 := by
  intro S₀ hk
  have hcard : S₀.card = 3 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_topDownNode_ddJS S₀ hk, hcard]; norm_num
  · rw [ddJS_def, StagedDP.card_layerNodes_zero]
  · rw [ddJS_def, StagedDP.card_layerNodes_castSucc, card_reachableStates_ddJS]
    change S₀.card.choose 1 = 3; rw [hcard]; norm_num
  · rw [ddJS_def, StagedDP.card_layerNodes_castSucc, card_reachableStates_ddJS]
    change S₀.card.choose 2 = 3; rw [hcard]; norm_num
  · rw [ddJS_def, StagedDP.card_layerNodes_last]

/-- In the 3-job `DD-JS` diagram on `Fin 3`, the layer-2 node with state `{0, 1}` has exactly 2
incoming arcs, merging the prefixes `[0, 1]` (via `{0} → 1`) and `[1, 0]` (via `{1} → 0`). -/
theorem exampleDDJS_node01_inArcs :
    let S₀ : Finset (Fin 3) := Finset.univ
    let hk : 0 < S₀.card := by decide
    let h01 : ({0, 1} : Finset (Fin 3)) ∈ (ddJSStagedDP S₀).reachableStates 2 (by decide) :=
      (mem_reachableStates_ddJS_iff S₀ (by decide)).mpr ⟨Finset.subset_univ _, by decide⟩
    let h0 : ({0} : Finset (Fin 3)) ∈ (ddJSStagedDP S₀).reachableStates 1 (by decide) :=
      (mem_reachableStates_ddJS_iff S₀ (by decide)).mpr ⟨Finset.subset_univ _, by decide⟩
    let h1 : ({1} : Finset (Fin 3)) ∈ (ddJSStagedDP S₀).reachableStates 1 (by decide) :=
      (mem_reachableStates_ddJS_iff S₀ (by decide)).mpr ⟨Finset.subset_univ _, by decide⟩
    let n₀₁ : TopDownNode (ddJSStagedDP S₀) :=
      TopDownNode.mid ⟨2, by decide⟩ (by decide) ⟨{0, 1}, h01⟩
    let a₀₁ : TopDownArc (ddJSStagedDP S₀) := ⟨⟨1, by decide⟩, ⟨{0}, h0⟩, ⟨1, by decide⟩⟩
    let a₁₀ : TopDownArc (ddJSStagedDP S₀) := ⟨⟨1, by decide⟩, ⟨{1}, h1⟩, ⟨0, by decide⟩⟩
    a₀₁ ∈ (ddJS S₀ hk).inArcs n₀₁ ∧
      a₁₀ ∈ (ddJS S₀ hk).inArcs n₀₁ ∧
      a₀₁ ≠ a₁₀ ∧
      (∀ b ∈ (ddJS S₀ hk).inArcs n₀₁, b = a₀₁ ∨ b = a₁₀) ∧
      ((ddJS S₀ hk).inArcs n₀₁).card = 2 := by
  classical
  intro S₀ hk h01 h0 h1 n₀₁ a₀₁ a₁₀
  have ha01 : a₀₁ ∈ (ddJS S₀ hk).inArcs n₀₁ := by
    rw [ArcLayeredDD.mem_inArcs_iff]; dsimp only [n₀₁]
    rw [← TopDownNode.ofReachable_of_pos (by decide)]
    exact arcIn_ddJS_eq_ofReachable S₀ hk a₀₁ ⟨2, by decide⟩ ⟨{0, 1}, h01⟩ rfl (by decide)
  have ha10 : a₁₀ ∈ (ddJS S₀ hk).inArcs n₀₁ := by
    rw [ArcLayeredDD.mem_inArcs_iff]; dsimp only [n₀₁]
    rw [← TopDownNode.ofReachable_of_pos (by decide)]
    exact arcIn_ddJS_eq_ofReachable S₀ hk a₁₀ ⟨2, by decide⟩ ⟨{0, 1}, h01⟩ rfl (by decide)
  have hne : a₀₁ ≠ a₁₀ := fun h ↦ by
    have hc := congrArg (fun a : TopDownArc (ddJSStagedDP S₀) ↦ a.control.1) h
    simp [a₀₁, a₁₀] at hc
  have hmem : ∀ b ∈ (ddJS S₀ hk).inArcs n₀₁, b = a₀₁ ∨ b = a₁₀ := by
    intro b hb
    have hb' : b ∈ (ddJS S₀ hk).inArcs
        (TopDownNode.ofReachable ⟨2, by decide⟩ ⟨{0, 1}, h01⟩) := by
      dsimp only [n₀₁] at hb; rwa [TopDownNode.ofReachable_of_pos (by decide)]
    obtain ⟨hst, hset⟩ := stage_eq_of_mem_inArcs_ddJS_ofReachable S₀ hk hb'
    change b.stage.val + 1 = 2 at hst
    change insert b.control.1 b.srcState.1 = {0, 1} at hset
    have hb_stage : b.stage = ⟨1, by decide⟩ := Fin.ext (by change b.stage.val = 1; omega)
    have hnot : b.control.1 ∉ b.srcState.1 := control_notMem_srcState_ddJS b
    have hb_erase : b.srcState.1 = ({0, 1} : Finset (Fin 3)).erase b.control.1 := by
      rw [← hset, Finset.erase_insert hnot]
    have hcmem : b.control.1 ∈ ({0, 1} : Finset (Fin 3)) :=
      (Finset.ext_iff.mp hset b.control.1).mp (Finset.mem_insert_self _ _)
    rcases Finset.mem_insert.mp hcmem with hc0 | hc1
    · right
      have hsrc1 : b.srcState.1 = {1} := by rw [hb_erase, hc0]; decide
      exact TopDownArc.ext hb_stage hsrc1 hc0
    · have hc1' : b.control.1 = 1 := Finset.mem_singleton.mp hc1
      left
      have hsrc0 : b.srcState.1 = {0} := by rw [hb_erase, hc1']; decide
      exact TopDownArc.ext hb_stage hsrc0 hc1'
  have hin : (ddJS S₀ hk).inArcs n₀₁ = {a₀₁, a₁₀} := by
    ext b; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hmem b, fun h ↦ h.elim (fun h1 ↦ h1 ▸ ha01) (fun h2 ↦ h2 ▸ ha10)⟩
  refine ⟨ha01, ha10, hne, hmem, ?_⟩
  rw [hin, Finset.card_pair hne]

end WorkedExamples

end Papers.arxiv_2504_20889
