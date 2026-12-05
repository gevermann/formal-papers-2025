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
public import Papers.arxiv_2504_20889.SubproblemDD
public import Papers.arxiv_2504_20889.CapacitatedDD
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Capacitated Multi-Valued Decision Diagram Subproblem Model (`MDD-CAP`)

Formalization of the capacitated multi-valued decision diagram (`MDD-CAP`) subproblem model for
single-machine sequencing with sequence-dependent setup times under master assignment capacities:

- Node and arc carriers (`MDDCapNode`, `MDDCapArc`), finite equivalences (`mddCapNodeEquiv`,
  `mddCapArcEquiv`), layered capacitated diagram structure (`mddCapDD`,
  `isCapacitatedLayeredDD_mddCapDD`), complete arc partition into assignment and non-assignment
  capacitated arcs (`mem_mddCapDD_assignArcs_or_nonAssignArcs`,
  `assignArcs_union_nonAssignArcs_mddCapDD`), outgoing-layer partition validity
  (`isPathDisjointArcPartition_mddCapDD`), and single-arc master traversability
  (`IsMDDCapArcTraversable`).
- Repaired arc cost function (`mddCapArcCost`), exact decoding of master-compatible paths to
  duplicate-free job sequences with matching `seqTime` (`mddCap_pathCost_eq_seqTime`), inverse
  path synthesis (`seqToMDDCapPath`, `isCapCompatiblePath_seqToMDDCapPath`,
  `pathCost_seqToMDDCapPath`), and the 1-to-1 bijection (`mddCapPathSeqEquiv`).
- Literal arc cost formula (`literalMddCapArcCost`) and compiling counterexamples demonstrating
  its divergence from `seqTime` (`literalMddCapArcCost_counterexample`).
- Canonical bijection between `MDDCapNode J` and full-job-set `DD-LJ` top-down nodes
  (`mddCapNodeTopDownEquiv`), exact node count `|J| * (2 ^ (|J| - 1) - 1) + 2`
  (`card_mddCapNode`), factorial upper bound `≤ |J|!` for `5 ≤ |J|`
  (`card_mddCapNode_le_factorial`), and strict small-instance reversal `|J|! < |N|` for
  `1 ≤ |J| ≤ 4` (`factorial_lt_card_mddCapNode_of_le_four`).
- Complete worked 3-job `MDD-CAP` example on `Fin 3` with candidate master vector `![1, 0, 1]`,
  verifying the 11-node 3-layer diagram, arc traversability at every visited state, and the two
  resulting compatible job sequences `[0, 2]` and `[2, 0]` (`exampleMDDCap_counts`,
  `exampleMDDCap_root_arcs`, `exampleMDDCap_layer1_arcs`, `exampleMDDCap_layer2_arcs`,
  `exampleMDDCap_compatiblePaths`).

All theorems in this module hold under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

Corresponds to `arXiv:2504.20889v1`:
- `sections-body.tex` Section 5 (`\label{subsubsec:NetworkFlow}`, §5.2.3).
- `sections-appendix.tex` Appendix F.1, Appendix F.1.2
  (`\label{Asubsub:MDDCAP}`, `\eqref{MDD:FuncionTransicion}`, `\eqref{MDD:FuncionCosto}`, worked
  `Example [MDD-CAP]`), and Appendix F.3.

## Formalization Notes

1. **Literal `MDD-CAP` arc cost (`\eqref{MDD:FuncionCosto}` in `sections-appendix.tex`)**:
   On non-assignment stop arcs `a ∈ A_0`, the display writes `d_{val(a), t̂}^ω`, where
   `val(a) = -1` (`none`) rather than the last assigned job `s_last(out(a))` returning to dummy
   job `0`; and on assignment arcs `a ∈ A_1`, the conditions `n' = r̂` and `n = t̂` swap source
   `n = out(a)` and target `n' = in(a)` (and overlap when `|J| = 1`). Formalized literally in
   `literalMddCapArcCost`, refuted on `Fin 1` and `Fin 2` in
   `literalMddCapArcCost_counterexample`, and repaired in `mddCapArcCost`.
2. **`MDD-CAP` node-count bound (`\label{Asub:NetworkFlowResults}` in `sections-appendix.tex`)**:
   The text states that `MDD-CAP` has at most `|J|!` nodes. Exact enumeration gives
   `|J| * (2 ^ (|J| - 1) - 1) + 2` (`card_mddCapNode`), which satisfies `≤ |J|!` for all
   `5 ≤ |J|` (`card_mddCapNode_le_factorial`, including the paper's benchmark sizes `|J| ∈ {6, 8}`)
   but strictly exceeds `|J|!` for `1 ≤ |J| ≤ 4` (`factorial_lt_card_mddCapNode_of_le_four`, e.g.,
   `11 > 6` at `|J| = 3`).
-/

@[expose] public section

namespace Papers.arxiv_2504_20889

open Optimization (IsBinary isBinary_zero isBinary_one isBinary_iff IsBinaryVec isBinaryVec_iff)
open Optimization.DecisionDiagram (ArcLayeredDD IsLayeredDD TopDownNode pathCost pathCost_cons
  pathCost_nil pathCost_singleton)

private def seqTailOptCost {J : Type*} (exec : J → ℝ) (setup : J → Option J → ℝ) :
    Option J → List J → ℝ
  | none, [] => 0
  | some prev, [] => setup prev none
  | none, j :: js => exec j + seqTailOptCost exec setup (some j) js
  | some prev, j :: js => setup prev (some j) + exec j + seqTailOptCost exec setup (some j) js

private lemma seqTailOptCost_none_eq_seqTime {J : Type*} (exec : J → ℝ)
    (setup : J → Option J → ℝ) (L : List J) :
    seqTailOptCost exec setup none L = seqTime exec setup L := by
  cases L with
  | nil => rfl
  | cons j js =>
    induction js generalizing j with
    | nil => simp [seqTailOptCost, seqTime_singleton]
    | cons k ks ih =>
      simp only [seqTailOptCost, seqTime_cons_cons]
      have h := ih k
      simp only [seqTailOptCost] at h
      linarith

private lemma nodup_length_le_card {α : Type*} [Fintype α] {L : List α}
    (hL : L.Nodup) : L.length ≤ Fintype.card α := by
  classical
  rw [← List.toFinset_card_of_nodup hL]
  exact Finset.card_le_univ _

/-! ### 1. `MDD-CAP` Carrier and Capacitated Layered Structure -/

/-- Node type of the capacitated multi-valued decision diagram (`MDD-CAP`): distinguished root
at layer `0`, intermediate states `(S, last)` at intermediate layers `0 < l < |J|` with
`|S| = l` and `last ∈ S`, and distinguished terminal node at layer `|J|`. -/
inductive MDDCapNode (J : Type*) [Fintype J] [DecidableEq J] where
  | root
  | mid (l : Fin (Fintype.card J)) (hl : 0 < l.val) (S : Finset J) (last : J)
      (hcard : S.card = l.val) (hmem : last ∈ S)
  | terminal

section MDDCapNodeAPI
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Proof-irrelevant congruence for intermediate `MDDCapNode.mid` states. -/
theorem MDDCapNode.mid_congr {l₁ l₂ : Fin (Fintype.card J)} {hl₁ : 0 < l₁.val}
    {hl₂ : 0 < l₂.val} {S₁ S₂ : Finset J} {last₁ last₂ : J}
    {hc₁ : S₁.card = l₁.val} {hc₂ : S₂.card = l₂.val}
    {hm₁ : last₁ ∈ S₁} {hm₂ : last₂ ∈ S₂}
    (hl : l₁ = l₂) (hS : S₁ = S₂) (hlast : last₁ = last₂) :
    MDDCapNode.mid l₁ hl₁ S₁ last₁ hc₁ hm₁ = MDDCapNode.mid l₂ hl₂ S₂ last₂ hc₂ hm₂ := by
  subst hl; subst hS; subst hlast; rfl

/-- Integer layer index of an `MDDCapNode`. -/
def MDDCapNode.layerVal : MDDCapNode J → ℕ
  | .root => 0
  | .mid l _ _ _ _ _ => l.val
  | .terminal => Fintype.card J

/-- Layer coordinate in `Fin (|J| + 1)` of an `MDDCapNode`. -/
def MDDCapNode.layerFin (u : MDDCapNode J) : Fin (Fintype.card J + 1) :=
  ⟨u.layerVal, by cases u with
    | root => exact Nat.zero_lt_succ _
    | mid l _ _ _ _ _ => exact Nat.lt_succ_of_lt l.isLt
    | terminal => exact Nat.lt_succ_self _⟩

/-- Set of jobs already assigned along a path reaching node `u`. -/
def MDDCapNode.jobSet : MDDCapNode J → Finset J
  | .root => ∅
  | .mid _ _ S _ _ _ => S
  | .terminal => ∅

/-- Most recently assigned job at node `u` (`none` at root and terminal). -/
def MDDCapNode.lastJob : MDDCapNode J → Option J
  | .root => none
  | .mid _ _ _ last _ _ => some last
  | .terminal => none

/-- Every non-terminal `MDDCapNode` has `jobSet.card = layerVal`. -/
lemma MDDCapNode.jobSet_card_eq_of_lt {u : MDDCapNode J} (hu : u.layerVal < Fintype.card J) :
    u.jobSet.card = u.layerVal := by
  cases u with
  | root => rfl
  | mid _ _ _ _ hcard _ => exact hcard
  | terminal => simp [MDDCapNode.layerVal] at hu

/-- Among non-terminal nodes, `lastJob = none` characterizes `.root`. -/
theorem MDDCapNode.lastJob_eq_none_iff_eq_root_of_lt {u : MDDCapNode J}
    (hu : u.layerVal < Fintype.card J) : u.lastJob = none ↔ u = .root := by
  cases u with
  | root => simp [MDDCapNode.lastJob]
  | mid _ _ _ _ _ _ => simp [MDDCapNode.lastJob]
  | terminal => simp [MDDCapNode.layerVal] at hu

end MDDCapNodeAPI

/-- Canonical equivalence identifying `MDDCapNode J` with
`Unit ⊕ {(last, S) | last ∈ S, |S| < |J|} ⊕ Unit`. -/
def mddCapNodeEquiv (J : Type*) [Fintype J] [DecidableEq J] :
    MDDCapNode J ≃
      Unit ⊕ { p : J × Finset J // p.1 ∈ p.2 ∧ p.2.card < Fintype.card J } ⊕ Unit where
  toFun
    | .root => Sum.inl ()
    | .mid l _ S last hcard hmem => Sum.inr (Sum.inl ⟨(last, S), hmem, hcard ▸ l.isLt⟩)
    | .terminal => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl ⟨(last, S), hmem, hlt⟩) =>
      .mid ⟨S.card, hlt⟩ (Finset.card_pos.mpr ⟨last, hmem⟩) S last rfl hmem
    | Sum.inr (Sum.inr ()) => .terminal
  left_inv u := by
    cases u with
    | root => rfl
    | mid l hl S last hcard hmem =>
      rcases l with ⟨lv, hlv⟩; dsimp only at hcard hl ⊢; subst hcard; rfl
    | terminal => rfl
  right_inv x := by rcases x with _ | ⟨⟨⟨_, _⟩, _, _⟩⟩ | _ <;> rfl

/-- Decidable equality on `MDDCapNode J` induced by `mddCapNodeEquiv`. -/
instance instDecidableEqMDDCapNode {J : Type*} [Fintype J] [DecidableEq J] :
    DecidableEq (MDDCapNode J) :=
  Equiv.decidableEq (mddCapNodeEquiv J)

/-- Finite enumeration on `MDDCapNode J` induced by `mddCapNodeEquiv`. -/
instance instFintypeMDDCapNode {J : Type*} [Fintype J] [DecidableEq J] :
    Fintype (MDDCapNode J) :=
  Fintype.ofEquiv _ (mddCapNodeEquiv J).symm

/-- Arc type of `MDD-CAP`: either assigning an unused job `j ∉ src.jobSet` or taking a
non-assignment stop arc directly to the terminal node. -/
inductive MDDCapArc (J : Type*) [Fintype J] [DecidableEq J] where
  | assignStep (src : MDDCapNode J) (hsrc : src.layerVal < Fintype.card J)
      (j : J) (hj : j ∉ src.jobSet)
  | stopArc (src : MDDCapNode J) (hsrc : src.layerVal < Fintype.card J)

section MDDCapArcAPI
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Proof-irrelevant congruence for `MDDCapArc.assignStep` arcs. -/
theorem MDDCapArc.assignStep_congr {src₁ src₂ : MDDCapNode J}
    {hsrc₁ : src₁.layerVal < Fintype.card J} {hsrc₂ : src₂.layerVal < Fintype.card J}
    {j₁ j₂ : J} {hj₁ : j₁ ∉ src₁.jobSet} {hj₂ : j₂ ∉ src₂.jobSet}
    (hsrc : src₁ = src₂) (hj : j₁ = j₂) :
    MDDCapArc.assignStep src₁ hsrc₁ j₁ hj₁ = MDDCapArc.assignStep src₂ hsrc₂ j₂ hj₂ := by
  subst hsrc; subst hj; rfl

/-- Proof-irrelevant congruence for `MDDCapArc.stopArc` arcs. -/
theorem MDDCapArc.stopArc_congr {src₁ src₂ : MDDCapNode J}
    {hsrc₁ : src₁.layerVal < Fintype.card J} {hsrc₂ : src₂.layerVal < Fintype.card J}
    (hsrc : src₁ = src₂) :
    MDDCapArc.stopArc src₁ hsrc₁ = MDDCapArc.stopArc src₂ hsrc₂ := by
  subst hsrc; rfl

/-- Source node of an `MDDCapArc`. -/
def MDDCapArc.src : MDDCapArc J → MDDCapNode J
  | .assignStep src _ _ _ => src
  | .stopArc src _ => src

/-- Boolean tag indicating whether an `MDDCapArc` is an assignment arc (`A_1`). -/
def MDDCapArc.isAssign : MDDCapArc J → Bool
  | .assignStep _ _ _ _ => true
  | .stopArc _ _ => false

/-- Boolean tag indicating whether an `MDDCapArc` is a non-assignment stop arc (`A_0`). -/
def MDDCapArc.isNonAssign (a : MDDCapArc J) : Bool := !a.isAssign

/-- `MDDCapArc.assignStep` is an assignment arc (`isAssign = true`). -/
@[simp]
theorem MDDCapArc.isAssign_assignStep (src : MDDCapNode J)
    (hsrc : src.layerVal < Fintype.card J) (j : J) (hj : j ∉ src.jobSet) :
    (MDDCapArc.assignStep src hsrc j hj).isAssign = true := rfl

/-- `MDDCapArc.stopArc` is not an assignment arc (`isAssign = false`). -/
@[simp]
theorem MDDCapArc.isAssign_stopArc (src : MDDCapNode J)
    (hsrc : src.layerVal < Fintype.card J) :
    (MDDCapArc.stopArc src hsrc).isAssign = false := rfl

/-- Every `MDDCapArc` is either an assignment arc or a non-assignment arc. -/
theorem MDDCapArc.isAssign_or_isNonAssign (a : MDDCapArc J) :
    a.isAssign = true ∨ a.isNonAssign = true := by
  cases a <;> simp [MDDCapArc.isNonAssign]

/-- Target node of an `MDDCapArc`. -/
def MDDCapArc.target : MDDCapArc J → MDDCapNode J
  | .assignStep src hsrc j hj =>
    if h : src.layerVal + 1 < Fintype.card J then
      .mid ⟨src.layerVal + 1, h⟩ (Nat.succ_pos _) (insert j src.jobSet) j
        (by rw [Finset.card_insert_of_notMem hj, src.jobSet_card_eq_of_lt hsrc])
        (Finset.mem_insert_self j _)
    else .terminal
  | .stopArc _ _ => .terminal

/-- Target of `MDDCapArc.assignStep` when `src.layerVal + 1 < |J|`. -/
lemma MDDCapArc.target_assignStep_of_lt {src : MDDCapNode J}
    (hsrc : src.layerVal < Fintype.card J) {j : J} (hj : j ∉ src.jobSet)
    (hlt : src.layerVal + 1 < Fintype.card J) :
    (MDDCapArc.assignStep src hsrc j hj).target =
      .mid ⟨src.layerVal + 1, hlt⟩ (Nat.succ_pos _) (insert j src.jobSet) j
        (by rw [Finset.card_insert_of_notMem hj, src.jobSet_card_eq_of_lt hsrc])
        (Finset.mem_insert_self j _) := by
  dsimp [MDDCapArc.target]; split_ifs; rfl

/-- Target of `MDDCapArc.assignStep` at the penultimate layer reaches `.terminal`. -/
lemma MDDCapArc.target_assignStep_of_not_lt {src : MDDCapNode J}
    (hsrc : src.layerVal < Fintype.card J) {j : J} (hj : j ∉ src.jobSet)
    (hlt : ¬ src.layerVal + 1 < Fintype.card J) :
    (MDDCapArc.assignStep src hsrc j hj).target = .terminal := by
  dsimp [MDDCapArc.target]; split_ifs; rfl

/-- An assignment arc reaches `.terminal` iff it originates at layer `|J| - 1`. -/
@[simp]
theorem MDDCapArc.target_assignStep_eq_terminal_iff {src : MDDCapNode J}
    (hsrc : src.layerVal < Fintype.card J) {j : J} (hj : j ∉ src.jobSet) :
    (MDDCapArc.assignStep src hsrc j hj).target = .terminal ↔
      src.layerVal + 1 = Fintype.card J := by
  by_cases hlt : src.layerVal + 1 < Fintype.card J
  · rw [MDDCapArc.target_assignStep_of_lt hsrc hj hlt]
    exact ⟨fun h ↦ (nomatch h), fun h ↦ absurd h hlt.ne⟩
  · rw [MDDCapArc.target_assignStep_of_not_lt hsrc hj hlt]
    exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩

/-- Every assignment arc advances `layerVal` by exactly `1`. -/
lemma MDDCapArc.target_layerVal_assignStep {src : MDDCapNode J}
    (hsrc : src.layerVal < Fintype.card J) (j : J) (hj : j ∉ src.jobSet) :
    (MDDCapArc.assignStep src hsrc j hj).target.layerVal = src.layerVal + 1 := by
  by_cases hlt : src.layerVal + 1 < Fintype.card J
  · rw [MDDCapArc.target_assignStep_of_lt hsrc hj hlt]; rfl
  · rw [MDDCapArc.target_assignStep_of_not_lt hsrc hj hlt]; change Fintype.card J = _; omega

/-- Decision value label carried by an `MDDCapArc` (`some j` for assignment, `none` for stop). -/
def MDDCapArc.val : MDDCapArc J → Option J
  | .assignStep _ _ j _ => some j
  | .stopArc _ _ => none

/-- Master job requirement set `U_a` for an `MDDCapArc`. -/
def MDDCapArc.reqSet : MDDCapArc J → Finset J
  | .assignStep _ _ j _ => {j}
  | .stopArc src _ => Finset.univ \ src.jobSet

/-- Requirement set of an assignment arc for job `j` is `{j}`. -/
@[simp]
theorem MDDCapArc.reqSet_assignStep (src : MDDCapNode J)
    (hsrc : src.layerVal < Fintype.card J) (j : J) (hj : j ∉ src.jobSet) :
    (MDDCapArc.assignStep src hsrc j hj).reqSet = {j} := rfl

/-- Requirement set of a stop arc from `src` is `Finset.univ \ src.jobSet`. -/
@[simp]
theorem MDDCapArc.reqSet_stopArc (src : MDDCapNode J)
    (hsrc : src.layerVal < Fintype.card J) :
    (MDDCapArc.stopArc src hsrc).reqSet = Finset.univ \ src.jobSet := rfl

end MDDCapArcAPI

/-- Canonical equivalence for `MDDCapArc J` into a sigma-sum over non-terminal nodes. -/
def mddCapArcEquiv (J : Type*) [Fintype J] [DecidableEq J] :
    MDDCapArc J ≃
      ((src : { u : MDDCapNode J // u.layerVal < Fintype.card J }) ×
        { j : J // j ∉ src.1.jobSet }) ⊕
      { u : MDDCapNode J // u.layerVal < Fintype.card J } where
  toFun
    | .assignStep src hsrc j hj => Sum.inl ⟨⟨src, hsrc⟩, ⟨j, hj⟩⟩
    | .stopArc src hsrc => Sum.inr ⟨src, hsrc⟩
  invFun
    | Sum.inl ⟨⟨src, hsrc⟩, ⟨j, hj⟩⟩ => .assignStep src hsrc j hj
    | Sum.inr ⟨src, hsrc⟩ => .stopArc src hsrc
  left_inv a := by cases a <;> rfl
  right_inv x := by rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨_, _⟩ <;> rfl

/-- Decidable equality on `MDDCapArc J` induced by `mddCapArcEquiv`. -/
instance instDecidableEqMDDCapArc {J : Type*} [Fintype J] [DecidableEq J] :
    DecidableEq (MDDCapArc J) :=
  Equiv.decidableEq (mddCapArcEquiv J)

/-- Finite enumeration on `MDDCapArc J` induced by `mddCapArcEquiv`. -/
instance instFintypeMDDCapArc {J : Type*} [Fintype J] [DecidableEq J] :
    Fintype (MDDCapArc J) :=
  Fintype.ofEquiv _ (mddCapArcEquiv J).symm

/-- The capacitated multi-valued decision diagram (`MDD-CAP`) for job set `J`. -/
def mddCapDD (J : Type*) [Fintype J] [DecidableEq J] :
    SchedulingCapDD (MDDCapNode J) (MDDCapArc J) (Option J) J (Fintype.card J) where
  layer := MDDCapNode.layerFin
  root := .root
  terminal := .terminal
  arcOut := MDDCapArc.src
  arcIn := MDDCapArc.target
  arcVal := MDDCapArc.val
  assignArcs := Finset.univ.filter (fun a ↦ a.isAssign)
  nonAssignArcs := Finset.univ.filter (fun a ↦ a.isNonAssign)
  reqSet := MDDCapArc.reqSet

section MDDCapCarrier
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Root node of `mddCapDD J`. -/
@[simp] theorem mddCapDD_root : (mddCapDD J).root = .root := rfl
/-- Terminal node of `mddCapDD J`. -/
@[simp] theorem mddCapDD_terminal : (mddCapDD J).terminal = .terminal := rfl
/-- Layer map of `mddCapDD J`. -/
@[simp] theorem mddCapDD_layer (u : MDDCapNode J) : (mddCapDD J).layer u = u.layerFin := rfl
/-- Source-node map of `mddCapDD J`. -/
@[simp] theorem mddCapDD_arcOut (a : MDDCapArc J) : (mddCapDD J).arcOut a = a.src := rfl
/-- Target-node map of `mddCapDD J`. -/
@[simp] theorem mddCapDD_arcIn (a : MDDCapArc J) : (mddCapDD J).arcIn a = a.target := rfl
/-- Arc-label map of `mddCapDD J`. -/
@[simp] theorem mddCapDD_arcVal (a : MDDCapArc J) : (mddCapDD J).arcVal a = a.val := rfl
/-- Requirement-set map of `mddCapDD J`. -/
@[simp] theorem mddCapDD_reqSet (a : MDDCapArc J) : (mddCapDD J).reqSet a = a.reqSet := rfl

/-- Membership in `(mddCapDD J).assignArcs` is given by `a.isAssign = true`. -/
@[simp, grind =]
theorem mem_mddCapDD_assignArcs_iff {a : MDDCapArc J} :
    a ∈ (mddCapDD J).assignArcs ↔ a.isAssign = true := by
  simp [mddCapDD]

/-- Membership in `(mddCapDD J).nonAssignArcs` is given by `a.isAssign = false`. -/
@[simp, grind =]
theorem mem_mddCapDD_nonAssignArcs_iff {a : MDDCapArc J} :
    a ∈ (mddCapDD J).nonAssignArcs ↔ a.isAssign = false := by
  simp [mddCapDD, MDDCapArc.isNonAssign]

/-- Equivalent characterization of `(mddCapDD J).nonAssignArcs` via `a.isNonAssign = true`. -/
theorem mem_mddCapDD_nonAssignArcs_iff_isNonAssign {a : MDDCapArc J} :
    a ∈ (mddCapDD J).nonAssignArcs ↔ a.isNonAssign = true := by
  simp [mddCapDD]

/-- Every arc in `mddCapDD J` is either an assignment-capacitated arc or a
non-assignment-capacitated arc (`A = A_1 ∪ A_0`; there are no uncapacitated arcs). -/
theorem mem_mddCapDD_assignArcs_or_nonAssignArcs (a : MDDCapArc J) :
    a ∈ (mddCapDD J).assignArcs ∨ a ∈ (mddCapDD J).nonAssignArcs := by
  rw [mem_mddCapDD_assignArcs_iff, mem_mddCapDD_nonAssignArcs_iff_isNonAssign]
  exact a.isAssign_or_isNonAssign

/-- No arc of `mddCapDD J` lies outside both `assignArcs` and `nonAssignArcs`. -/
theorem not_notMem_mddCapDD_assignArcs_and_nonAssignArcs {a : MDDCapArc J}
    (h1 : a ∉ (mddCapDD J).assignArcs) (h0 : a ∉ (mddCapDD J).nonAssignArcs) : False :=
  (mem_mddCapDD_assignArcs_or_nonAssignArcs a).elim h1 h0

/-- In `mddCapDD J`, `assignArcs ∪ nonAssignArcs` covers the entire arc set `Finset.univ`. -/
@[simp]
theorem assignArcs_union_nonAssignArcs_mddCapDD :
    (mddCapDD J).assignArcs ∪ (mddCapDD J).nonAssignArcs = Finset.univ := by
  ext a
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  exact mem_mddCapDD_assignArcs_or_nonAssignArcs a

/-- Every non-assignment arc in `mddCapDD J` terminates directly at `.terminal`. -/
theorem arcIn_eq_terminal_of_mem_mddCapDD_nonAssignArcs {a : MDDCapArc J}
    (ha : a ∈ (mddCapDD J).nonAssignArcs) :
    (mddCapDD J).arcIn a = (mddCapDD J).terminal := by
  cases a with
  | assignStep _ _ _ _ => simp at ha
  | stopArc _ _ => rfl

/-- Well-formedness of `mddCapDD J` as a scheduling capacitated layered DD whenever
`0 < Fintype.card J`. -/
theorem isCapacitatedLayeredDD_mddCapDD (hn : 0 < Fintype.card J) :
    IsSchedulingCapLayeredDD (mddCapDD J) where
  pos_layers := hn
  layer_root := rfl
  layer_terminal := Fin.ext rfl
  eq_root_of_layer_zero u hu := by
    cases u with
    | root => rfl
    | mid l hl _ _ _ _ => have h0 : l.val = 0 := congrArg Fin.val hu; omega
    | terminal => have h0 : Fintype.card J = 0 := congrArg Fin.val hu; omega
  eq_terminal_of_layer_last u hu := by
    cases u with
    | root => have h0 : (0 : ℕ) = Fintype.card J := congrArg Fin.val hu; omega
    | mid l _ _ _ _ _ => exact absurd (congrArg Fin.val hu) l.isLt.ne
    | terminal => rfl
  layer_arcOut_lt_arcIn a := by
    cases a with
    | assignStep src hsrc j hj =>
      change src.layerVal < (MDDCapArc.assignStep src hsrc j hj).target.layerVal
      rw [MDDCapArc.target_layerVal_assignStep]; exact Nat.lt_succ_self _
    | stopArc src hsrc => exact hsrc
  arc_ext_val {a b} hout hval := by
    dsimp only [mddCapDD, MDDCapArc.src] at hout
    cases a <;> cases b <;> dsimp only at hout
    · subst hout; have := Option.some.inj hval; subst this; rfl
    · cases hval
    · cases hval
    · subst hout; rfl
  disjoint_assign_nonAssign := by
    rw [Finset.disjoint_left]; intro a ha1 ha0
    rw [mem_mddCapDD_assignArcs_iff] at ha1; rw [mem_mddCapDD_nonAssignArcs_iff] at ha0
    cases ha1.symm.trans ha0

/-- Typeclass instance of `IsSchedulingCapLayeredDD (mddCapDD J)` for nonempty job sets. -/
instance instIsCapacitatedLayeredDDMDDCapDD [Nonempty J] :
    IsSchedulingCapLayeredDD (mddCapDD J) :=
  isCapacitatedLayeredDD_mddCapDD Fintype.card_pos

/-- Outgoing-layer slices of `(mddCapDD J).assignArcs` form a valid `IsAssignNonAssignPartition`
for Strategy-1 and Strategy-2 chance-constrained Benders cuts. -/
theorem isPathDisjointArcPartition_mddCapDD [Nonempty J] :
    IsAssignNonAssignPartition (mddCapDD J) (mddCapDD J).outLayerAssignArcs :=
  isAssignNonAssignPartition_outLayerAssignArcs (mddCapDD J) fun _ ha ↦
    arcIn_eq_terminal_of_mem_mddCapDD_nonAssignArcs ha

/-- Single-arc traversability in `mddCapDD J` under master vector `x : J → ℝ`: assignment arcs
require `x q = 1` for all `q ∈ reqSet a`, and non-assignment arcs require `x q = 0` for all
`q ∈ reqSet a`. -/
def IsMDDCapArcTraversable (x : J → ℝ) (a : MDDCapArc J) : Prop :=
  (a ∈ (mddCapDD J).assignArcs → ∀ q ∈ (mddCapDD J).reqSet a, x q = 1) ∧
    (a ∈ (mddCapDD J).nonAssignArcs → ∀ q ∈ (mddCapDD J).reqSet a, x q = 0)

/-- Definitional equation for `IsMDDCapArcTraversable`. -/
lemma isMDDCapArcTraversable_def (x : J → ℝ) (a : MDDCapArc J) :
    IsMDDCapArcTraversable x a =
      ((a ∈ (mddCapDD J).assignArcs → ∀ q ∈ (mddCapDD J).reqSet a, x q = 1) ∧
        (a ∈ (mddCapDD J).nonAssignArcs → ∀ q ∈ (mddCapDD J).reqSet a, x q = 0)) := rfl

/-- Unfolding equivalence for `IsMDDCapArcTraversable`. -/
@[grind =]
theorem isMDDCapArcTraversable_iff {x : J → ℝ} {a : MDDCapArc J} :
    IsMDDCapArcTraversable x a ↔
      (a ∈ (mddCapDD J).assignArcs → ∀ q ∈ (mddCapDD J).reqSet a, x q = 1) ∧
        (a ∈ (mddCapDD J).nonAssignArcs → ∀ q ∈ (mddCapDD J).reqSet a, x q = 0) := Iff.rfl

/-- An assignment arc for job `j` is `x`-traversable iff `x j = 1`. -/
@[simp]
theorem isMDDCapArcTraversable_assignStep_iff {x : J → ℝ} {src : MDDCapNode J}
    (hsrc : src.layerVal < Fintype.card J) {j : J} (hj : j ∉ src.jobSet) :
    IsMDDCapArcTraversable x (.assignStep src hsrc j hj) ↔ x j = 1 := by
  simp [IsMDDCapArcTraversable]

/-- A non-assignment stop arc from `src` is `x`-traversable iff `x q = 0` for all unassigned
jobs `q ∉ src.jobSet`. -/
@[simp]
theorem isMDDCapArcTraversable_stopArc_iff {x : J → ℝ} {src : MDDCapNode J}
    (hsrc : src.layerVal < Fintype.card J) :
    IsMDDCapArcTraversable x (.stopArc src hsrc) ↔ ∀ q ∉ src.jobSet, x q = 0 := by
  simp [IsMDDCapArcTraversable]

/-- A path `p` in `mddCapDD J` is `x`-compatible iff it is a root-to-terminal path all of whose
arcs are `x`-traversable. -/
theorem isCapCompatiblePath_mddCapDD_iff_forall_traversable {x : J → ℝ}
    {p : List (MDDCapArc J)} :
    (mddCapDD J).IsCapCompatiblePath x p ↔
      (mddCapDD J).toArcLayeredDD.IsRootTerminalPath p ∧
        ∀ a ∈ p, IsMDDCapArcTraversable x a := by
  rw [SchedulingCapDD.isCapCompatiblePath_iff]
  exact ⟨fun ⟨hp, h1, h0⟩ ↦ ⟨hp, fun a ha ↦ ⟨h1 a ha, h0 a ha⟩⟩,
    fun ⟨hp, h⟩ ↦ ⟨hp, fun a ha ↦ (h a ha).1, fun a ha ↦ (h a ha).2⟩⟩

end MDDCapCarrier

/-! ### 2. Repaired vs. Literal `MDD-CAP` Arc Costs and Path-Sequence Bijection -/

section MDDCapExactness
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Repaired arc cost function for `mddCapDD J`: adds setup from previous job (when present),
execution time `exec j`, and return-to-dummy setup `setup j none` either on the last-layer
assignment arc reaching `.terminal` or on a non-assignment stop arc. -/
def mddCapArcCost (exec : J → ℝ) (setup : J → Option J → ℝ) (a : MDDCapArc J) : ℝ :=
  match a with
  | .stopArc src _ => match src.lastJob with | none => 0 | some prev => setup prev none
  | .assignStep src _ j _ =>
    (match src.lastJob with | none => 0 | some prev => setup prev (some j)) +
      exec j + (if src.layerVal + 1 = Fintype.card J then setup j none else 0)

/-- Evaluation of `mddCapArcCost` on a non-assignment stop arc. -/
@[simp, grind =]
theorem mddCapArcCost_stopArc (exec : J → ℝ) (setup : J → Option J → ℝ)
    (src : MDDCapNode J) (hsrc : src.layerVal < Fintype.card J) :
    mddCapArcCost exec setup (.stopArc src hsrc) =
      match src.lastJob with | none => 0 | some prev => setup prev none := rfl

/-- Evaluation of `mddCapArcCost` on an assignment arc. -/
@[simp, grind =]
theorem mddCapArcCost_assignStep (exec : J → ℝ) (setup : J → Option J → ℝ)
    (src : MDDCapNode J) (hsrc : src.layerVal < Fintype.card J) (j : J) (hj : j ∉ src.jobSet) :
    mddCapArcCost exec setup (.assignStep src hsrc j hj) =
      (match src.lastJob with | none => 0 | some prev => setup prev (some j)) +
        exec j + (if src.layerVal + 1 = Fintype.card J then setup j none else 0) := rfl

/-- Sequence of assigned jobs extracted from an `MDDCapArc` path. -/
def mddCapPathToSeq (p : List (MDDCapArc J)) : List J := p.filterMap MDDCapArc.val

/-- Decoding the empty arc path yields the empty job sequence. -/
@[simp]
theorem mddCapPathToSeq_nil : mddCapPathToSeq ([] : List (MDDCapArc J)) = [] := rfl

/-- Decoding a path starting with `assignStep` prepends the assigned job `j`. -/
@[simp]
theorem mddCapPathToSeq_cons_assignStep (src : MDDCapNode J)
    (hsrc : src.layerVal < Fintype.card J) (j : J) (hj : j ∉ src.jobSet)
    (p : List (MDDCapArc J)) :
    mddCapPathToSeq (.assignStep src hsrc j hj :: p) = j :: mddCapPathToSeq p := rfl

/-- Decoding a path starting with `stopArc` leaves the job sequence unchanged. -/
@[simp]
theorem mddCapPathToSeq_cons_stopArc (src : MDDCapNode J)
    (hsrc : src.layerVal < Fintype.card J) (p : List (MDDCapArc J)) :
    mddCapPathToSeq (.stopArc src hsrc :: p) = mddCapPathToSeq p := rfl

private lemma mddCapPath_props_aux [Nonempty J] (exec : J → ℝ) (setup : J → Option J → ℝ)
    (x : J → ℝ) (u : MDDCapNode J) (p : List (MDDCapArc J))
    (hp : (mddCapDD J).toArcLayeredDD.IsArcPath u .terminal p)
    (hassign : ∀ a ∈ p, a ∈ (mddCapDD J).assignArcs → ∀ q ∈ (mddCapDD J).reqSet a, x q = 1)
    (hnon : ∀ a ∈ p, a ∈ (mddCapDD J).nonAssignArcs → ∀ q ∈ (mddCapDD J).reqSet a, x q = 0) :
    (mddCapPathToSeq p).Nodup ∧
      (∀ j ∈ mddCapPathToSeq p, j ∉ u.jobSet ∧ x j = 1) ∧
      (u ≠ .terminal →
        (∀ q ∉ u.jobSet, q ∉ mddCapPathToSeq p → x q = 0) ∧
        pathCost (mddCapArcCost exec setup) p =
          seqTailOptCost exec setup u.lastJob (mddCapPathToSeq p)) := by
  induction p generalizing u with
  | nil =>
    rw [ArcLayeredDD.isArcPath_nil_iff] at hp; subst hp
    exact ⟨List.nodup_nil, fun _ h ↦ (nomatch h), fun hne ↦ absurd rfl hne⟩
  | cons a q ih =>
    rw [ArcLayeredDD.isArcPath_cons_iff] at hp; rcases hp with ⟨rfl, hq⟩
    have ihq := ih a.target hq
      (fun b hb ↦ hassign b (List.mem_cons_of_mem _ hb))
      (fun b hb ↦ hnon b (List.mem_cons_of_mem _ hb))
    cases a with
    | assignStep src hsrc j hj =>
      dsimp only [mddCapDD, MDDCapArc.src] at *
      have hxj : x j = 1 := hassign (.assignStep src hsrc j hj) List.mem_cons_self
        (mem_mddCapDD_assignArcs_iff.mpr rfl) j (by simp [MDDCapArc.reqSet])
      by_cases hlt : src.layerVal + 1 < Fintype.card J
      · have htarg := MDDCapArc.target_assignStep_of_lt hsrc hj hlt
        have htne : (MDDCapArc.assignStep src hsrc j hj).target ≠ .terminal := by
          rw [htarg]; intro h; cases h
        have htjob :
            (MDDCapArc.assignStep src hsrc j hj).target.jobSet = insert j src.jobSet := by
          rw [htarg]; rfl
        have htlast : (MDDCapArc.assignStep src hsrc j hj).target.lastJob = some j := by
          rw [htarg]; rfl
        obtain ⟨hrem0, hcost_q⟩ := ihq.2.2 htne
        rw [htjob] at hrem0; rw [htlast] at hcost_q
        refine ⟨?_, ?_, fun _ ↦ ⟨?_, ?_⟩⟩
        · rw [mddCapPathToSeq_cons_assignStep, List.nodup_cons]
          exact ⟨fun hjq ↦ (ihq.2.1 j hjq).1 (htjob ▸ Finset.mem_insert_self j _), ihq.1⟩
        · intro k hk; rw [mddCapPathToSeq_cons_assignStep, List.mem_cons] at hk
          rcases hk with rfl | hkq
          · exact ⟨hj, hxj⟩
          · exact ⟨fun hmem ↦ (ihq.2.1 k hkq).1 (htjob ▸ Finset.mem_insert_of_mem hmem),
              (ihq.2.1 k hkq).2⟩
        · intro r hr hnr; rw [mddCapPathToSeq_cons_assignStep, List.mem_cons, not_or] at hnr
          exact hrem0 r (fun hr' ↦ (Finset.mem_insert.mp hr').elim hnr.1 hr) hnr.2
        · simp only [mddCapPathToSeq_cons_assignStep, pathCost_cons, mddCapArcCost_assignStep,
            hlt.ne, ↓reduceIte, add_zero, hcost_q]
          cases hl : src.lastJob <;> simp [seqTailOptCost]
      · have heq : src.layerVal + 1 = Fintype.card J := by omega
        have hqnil : q = [] := by
          change (mddCapDD J).toArcLayeredDD.IsArcPath
            (MDDCapArc.assignStep src hsrc j hj).target .terminal q at hq
          rw [MDDCapArc.target_assignStep_of_not_lt hsrc hj hlt] at hq
          exact (mddCapDD J).toArcLayeredDD.isArcPath_self_iff_nil.mp hq
        subst hqnil
        have huniv : insert j src.jobSet = Finset.univ := Finset.eq_univ_of_card _
          (by rw [Finset.card_insert_of_notMem hj, src.jobSet_card_eq_of_lt hsrc, heq])
        refine ⟨by simp, fun k hk ↦ ?_, fun _ ↦ ⟨?_, ?_⟩⟩
        · simp only [mddCapPathToSeq_cons_assignStep, mddCapPathToSeq_nil, List.mem_singleton] at hk
          subst hk; exact ⟨hj, hxj⟩
        · intro r hr hnr
          simp only [mddCapPathToSeq_cons_assignStep, mddCapPathToSeq_nil,
            List.mem_singleton] at hnr
          exact False.elim ((Finset.mem_insert.mp (huniv.symm ▸ Finset.mem_univ r)).elim hnr hr)
        · simp only [mddCapPathToSeq_cons_assignStep, mddCapPathToSeq_nil, pathCost_singleton,
            mddCapArcCost_assignStep, heq, ↓reduceIte]
          cases hl : src.lastJob <;> simp [seqTailOptCost]
    | stopArc src hsrc =>
      dsimp only [mddCapDD, MDDCapArc.src] at *
      have hqnil : q = [] := (mddCapDD J).toArcLayeredDD.isArcPath_self_iff_nil.mp hq
      subst hqnil
      have hx0 : ∀ r ∉ src.jobSet, x r = 0 := fun r hr ↦
        hnon (.stopArc src hsrc) List.mem_cons_self
          (mem_mddCapDD_nonAssignArcs_iff.mpr rfl) r
          (by simpa [MDDCapArc.reqSet] using hr)
      refine ⟨by simp, fun _ h ↦ by simp at h, fun _ ↦ ⟨fun r hr _ ↦ hx0 r hr, ?_⟩⟩
      simp only [mddCapPathToSeq_cons_stopArc, mddCapPathToSeq_nil, pathCost_singleton,
        mddCapArcCost_stopArc]
      cases hl : src.lastJob <;> simp [seqTailOptCost]

/-- Every `x`-compatible path in `mddCapDD J` decodes to a duplicate-free sequence of
`{j | x j = 1}` with `pathCost` under `mddCapArcCost` equal to `seqTime`. -/
theorem mddCap_pathCost_eq_seqTime [Nonempty J] (exec : J → ℝ) (setup : J → Option J → ℝ)
    {x : J → ℝ} {p : List (MDDCapArc J)} (hp : (mddCapDD J).IsCapCompatiblePath x p) :
    (mddCapPathToSeq p).Nodup ∧
      (∀ j, j ∈ mddCapPathToSeq p ↔ x j = 1) ∧
      pathCost (mddCapArcCost exec setup) p = seqTime exec setup (mddCapPathToSeq p) := by
  have hroot_ne : (mddCapDD J).root ≠ (mddCapDD J).terminal :=
    (mddCapDD J).toArcLayeredDD.root_ne_terminal
  have hp' := (SchedulingCapDD.isCapCompatiblePath_iff (mddCapDD J)).mp hp
  have h := mddCapPath_props_aux exec setup x (mddCapDD J).root p hp'.1 hp'.2.1 hp'.2.2
  obtain ⟨hrem0, hcost⟩ := h.2.2 hroot_ne
  refine ⟨h.1, fun j ↦ ⟨fun hj ↦ (h.2.1 j hj).2, fun hxj ↦ ?_⟩, ?_⟩
  · by_contra hnj
    have hj0 := hrem0 j (by simp [mddCapDD, MDDCapNode.jobSet]) hnj
    linarith
  · rw [hcost]
    exact seqTailOptCost_none_eq_seqTime exec setup (mddCapPathToSeq p)

/-- Existence of a directed path from `u` to `.terminal` in `mddCapDD J` realizing any
duplicate-free suffix sequence `L` of unassigned jobs within the remaining layers. -/
lemma exists_mddCapPath_of_seq [Nonempty J] :
    ∀ (L : List J) (u : MDDCapNode J),
      u.layerVal + L.length ≤ Fintype.card J → (∀ j ∈ L, j ∉ u.jobSet) → L.Nodup →
      ∃ p, (mddCapDD J).toArcLayeredDD.IsArcPath u .terminal p ∧
        mddCapPathToSeq p = L ∧
        (∀ a ∈ p, a ∈ (mddCapDD J).assignArcs → ∀ q ∈ (mddCapDD J).reqSet a, q ∈ L) ∧
        (∀ a ∈ p, a ∈ (mddCapDD J).nonAssignArcs →
          ∀ q ∈ (mddCapDD J).reqSet a, q ∉ u.jobSet ∧ q ∉ L) := by
  intro L
  induction L with
  | nil =>
    intro u hu _ _
    by_cases hlt : u.layerVal < Fintype.card J
    · refine ⟨[.stopArc u hlt], ?_, rfl, ?_, ?_⟩
      · simp [ArcLayeredDD.isArcPath_singleton_iff, MDDCapArc.src, MDDCapArc.target]
      · intro a ha ha_ass; simp only [List.mem_singleton] at ha; subst ha
        simp at ha_ass
      · intro a ha _ q hq; simp only [List.mem_singleton] at ha; subst ha
        simp only [mddCapDD_reqSet, MDDCapArc.reqSet_stopArc, Finset.mem_sdiff, Finset.mem_univ,
          true_and] at hq
        exact ⟨hq, by simp⟩
    · have huterm : u = .terminal := by
        cases u with
        | root => simp only [MDDCapNode.layerVal] at hlt; have := Fintype.card_pos (α := J); omega
        | mid l _ _ _ _ _ => simp only [MDDCapNode.layerVal] at hlt; exact absurd l.isLt hlt
        | terminal => rfl
      subst huterm
      exact ⟨[], rfl, rfl, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | cons j js ih =>
    intro u hu hdisj hL
    have hsrc : u.layerVal < Fintype.card J := by simp at hu; omega
    have hj : j ∉ u.jobSet := hdisj j List.mem_cons_self
    let a : MDDCapArc J := .assignStep u hsrc j hj
    by_cases hlt : u.layerVal + 1 < Fintype.card J
    · have htarg := MDDCapArc.target_assignStep_of_lt hsrc hj hlt
      obtain ⟨q, hq1, hq2, hq3, hq4⟩ := ih a.target
        (by
          rw [htarg]; change (u.layerVal + 1) + js.length ≤ _
          simp [List.length_cons] at hu; omega)
        (fun k hk hmem ↦ by
          rw [htarg] at hmem; change k ∈ insert j u.jobSet at hmem
          rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact (List.nodup_cons.mp hL).1 hk
          · exact hdisj k (List.mem_cons_of_mem _ hk) hmem')
        (List.nodup_cons.mp hL).2
      refine ⟨a :: q, (ArcLayeredDD.isArcPath_cons_iff _).mpr ⟨rfl, hq1⟩,
        by simpa [a, mddCapPathToSeq_cons_assignStep] using hq2, ?_, ?_⟩
      · intro b hb hb_ass r hr
        rcases List.mem_cons.mp hb with rfl | hbq
        · simp only [a, mddCapDD_reqSet, MDDCapArc.reqSet_assignStep, Finset.mem_singleton] at hr
          rw [hr]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hq3 b hbq hb_ass r hr)
      · intro b hb hb_non r hr
        rcases List.mem_cons.mp hb with rfl | hbq
        · simp [a] at hb_non
        · obtain ⟨hr1, hr2⟩ := hq4 b hbq hb_non r hr
          rw [htarg] at hr1; change r ∉ insert j u.jobSet at hr1
          refine ⟨fun hm ↦ hr1 (Finset.mem_insert_of_mem hm), fun hm ↦ ?_⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hr1 (Finset.mem_insert_self r _)
          · exact hr2 hm'
    · have hjs : js = [] := by
        cases js with | nil => rfl | cons _ _ => simp [List.length_cons] at hu; omega
      subst hjs
      refine ⟨[a], ?_, rfl, ?_, ?_⟩
      · simp [ArcLayeredDD.isArcPath_singleton_iff, a, MDDCapArc.src,
          MDDCapArc.target_assignStep_of_not_lt hsrc hj hlt]
      · intro b hb _ r hr; simp only [List.mem_singleton] at hb; subst hb
        simp only [a, mddCapDD_reqSet, MDDCapArc.reqSet_assignStep, Finset.mem_singleton] at hr
        rw [hr]; exact List.mem_cons_self
      · intro b hb hb_non; simp only [List.mem_singleton] at hb; subst hb
        simp [a] at hb_non

/-- Canonical `mddCapDD J` path realizing duplicate-free job sequence `L`. -/
noncomputable def seqToMDDCapPath [Nonempty J] (L : List J) (hL : L.Nodup) :
    List (MDDCapArc J) :=
  Classical.choose <|
    exists_mddCapPath_of_seq L .root
      (by simpa [MDDCapNode.layerVal] using nodup_length_le_card hL)
      (fun _ _ h ↦ by simp [MDDCapNode.jobSet] at h) hL

/-- Every duplicate-free list `L` of `{j | x j = 1}` (when `x` is binary) produces an
`x`-compatible path `seqToMDDCapPath L hL` in `mddCapDD J` decoding back to `L`. -/
theorem isCapCompatiblePath_seqToMDDCapPath [Nonempty J] {x : J → ℝ} (hx : IsBinaryVec x)
    {L : List J} (hL : L.Nodup) (hmem : ∀ j, j ∈ L ↔ x j = 1) :
    (mddCapDD J).IsCapCompatiblePath x (seqToMDDCapPath L hL) ∧
      mddCapPathToSeq (seqToMDDCapPath L hL) = L := by
  have hspec := Classical.choose_spec <|
    exists_mddCapPath_of_seq L .root
      (by simpa [MDDCapNode.layerVal] using nodup_length_le_card hL)
      (fun _ _ h ↦ by simp [MDDCapNode.jobSet] at h) hL
  change (mddCapDD J).toArcLayeredDD.IsArcPath .root .terminal (seqToMDDCapPath L hL) ∧
    mddCapPathToSeq (seqToMDDCapPath L hL) = L ∧
    (∀ a ∈ seqToMDDCapPath L hL, a ∈ (mddCapDD J).assignArcs →
      ∀ q ∈ (mddCapDD J).reqSet a, q ∈ L) ∧
    (∀ a ∈ seqToMDDCapPath L hL, a ∈ (mddCapDD J).nonAssignArcs →
      ∀ q ∈ (mddCapDD J).reqSet a, q ∉ MDDCapNode.root.jobSet ∧ q ∉ L) at hspec
  refine ⟨(SchedulingCapDD.isCapCompatiblePath_iff (mddCapDD J)).mpr
    ⟨(mddCapDD J).toArcLayeredDD.isRootTerminalPath_iff.mpr hspec.1,
      fun a ha ha_ass q hq ↦ (hmem q).mp (hspec.2.2.1 a ha ha_ass q hq),
      fun a ha ha_non q hq ↦ ?_⟩, hspec.2.1⟩
  have hqnL : q ∉ L := (hspec.2.2.2 a ha ha_non q hq).2
  exact (isBinaryVec_iff.mp hx q).eq_zero_of_ne_one fun h1 ↦ hqnL ((hmem q).mpr h1)

/-- The synthesized path `seqToMDDCapPath L hL` has `mddCapArcCost` path cost equal to
`seqTime exec setup L`. -/
theorem pathCost_seqToMDDCapPath [Nonempty J] (exec : J → ℝ) (setup : J → Option J → ℝ)
    {x : J → ℝ} (hx : IsBinaryVec x) {L : List J} (hL : L.Nodup)
    (hmem : ∀ j, j ∈ L ↔ x j = 1) :
    pathCost (mddCapArcCost exec setup) (seqToMDDCapPath L hL) = seqTime exec setup L := by
  obtain ⟨hcomp, hseq⟩ := isCapCompatiblePath_seqToMDDCapPath hx hL hmem
  rw [(mddCap_pathCost_eq_seqTime exec setup hcomp).2.2, hseq]

private lemma mddCap_pathVals_eq_of_isArcPath [Nonempty J] {u : MDDCapNode J}
    {p : List (MDDCapArc J)} (hp : (mddCapDD J).toArcLayeredDD.IsArcPath u .terminal p)
    (hu : u ≠ .terminal) :
    (mddCapDD J).toArcLayeredDD.pathVals p =
      (mddCapPathToSeq p).map some ++
        if u.layerVal + (mddCapPathToSeq p).length < Fintype.card J then [none] else [] := by
  induction p generalizing u with
  | nil => rw [ArcLayeredDD.isArcPath_nil_iff] at hp; exact absurd hp hu
  | cons a q ih =>
    rw [ArcLayeredDD.isArcPath_cons_iff] at hp; rcases hp with ⟨hout, hq⟩
    cases a with
    | assignStep src hsrc j hj =>
      change src = u at hout; subst hout
      change (mddCapDD J).toArcLayeredDD.IsArcPath
        (MDDCapArc.assignStep src hsrc j hj).target .terminal q at hq
      by_cases hlt : src.layerVal + 1 < Fintype.card J
      · have htarg := MDDCapArc.target_assignStep_of_lt hsrc hj hlt
        have htne : (MDDCapArc.assignStep src hsrc j hj).target ≠ .terminal := by
          rw [htarg]; intro h; cases h
        have htlay : (MDDCapArc.assignStep src hsrc j hj).target.layerVal = src.layerVal + 1 := by
          rw [htarg]; rfl
        have ihq := ih hq htne
        rw [htlay] at ihq
        rw [ArcLayeredDD.pathVals_cons, mddCapDD_arcVal, ihq]
        simp only [MDDCapArc.val, mddCapPathToSeq_cons_assignStep, List.map_cons,
          List.cons_append, List.length_cons]
        exact congrArg (some j :: ·)
          (congrArg ((List.map some (mddCapPathToSeq q)) ++ ·) (if_congr (by omega) rfl rfl))
      · have heq : src.layerVal + 1 = Fintype.card J := by omega
        have hqnil : q = [] := by
          rw [MDDCapArc.target_assignStep_of_not_lt hsrc hj hlt] at hq
          exact (mddCapDD J).toArcLayeredDD.isArcPath_self_iff_nil.mp hq
        subst hqnil; simp [MDDCapArc.val, heq]
    | stopArc src hsrc =>
      change src = u at hout; subst hout
      change (mddCapDD J).toArcLayeredDD.IsArcPath .terminal .terminal q at hq
      have hqnil : q = [] := (mddCapDD J).toArcLayeredDD.isArcPath_self_iff_nil.mp hq
      subst hqnil; simp [MDDCapArc.val, hsrc]

/-- Exact bijection between `x`-compatible paths in `mddCapDD J` and duplicate-free sequences of
`{j | x j = 1}` when `x` is binary. -/
noncomputable def mddCapPathSeqEquiv [Nonempty J] {x : J → ℝ} (hx : IsBinaryVec x) :
    { p : List (MDDCapArc J) // (mddCapDD J).IsCapCompatiblePath x p } ≃
      { L : List J // L.Nodup ∧ ∀ j, j ∈ L ↔ x j = 1 } where
  toFun p :=
    have hL := mddCap_pathCost_eq_seqTime (fun _ ↦ 0) (fun _ _ ↦ 0) p.2
    ⟨mddCapPathToSeq p.1, hL.1, hL.2.1⟩
  invFun L :=
    ⟨seqToMDDCapPath L.1 L.2.1, (isCapCompatiblePath_seqToMDDCapPath hx L.2.1 L.2.2).1⟩
  left_inv p := by
    apply Subtype.ext
    have hp0 := mddCap_pathCost_eq_seqTime (fun _ ↦ 0) (fun _ _ ↦ 0) p.2
    have hcomp := isCapCompatiblePath_seqToMDDCapPath hx hp0.1 hp0.2.1
    refine (mddCapDD J).toArcLayeredDD.eq_of_isRootTerminalPath_of_pathVals_eq
      hcomp.1.isRootTerminalPath p.2.isRootTerminalPath ?_
    have h1 := mddCap_pathVals_eq_of_isArcPath p.2.isRootTerminalPath
      (mddCapDD J).toArcLayeredDD.root_ne_terminal
    have h2 := mddCap_pathVals_eq_of_isArcPath hcomp.1.isRootTerminalPath
      (mddCapDD J).toArcLayeredDD.root_ne_terminal
    rw [h1, h2, hcomp.2]
  right_inv L := Subtype.ext (isCapCompatiblePath_seqToMDDCapPath hx L.2.1 L.2.2).2

/-- Underlying list of `mddCapPathSeqEquiv hx p` is `mddCapPathToSeq p.1`. -/
@[simp]
theorem mddCapPathSeqEquiv_apply_coe [Nonempty J] {x : J → ℝ} (hx : IsBinaryVec x)
    (p : { p : List (MDDCapArc J) // (mddCapDD J).IsCapCompatiblePath x p }) :
    (mddCapPathSeqEquiv hx p).1 = mddCapPathToSeq p.1 := rfl

/-- Underlying path of `(mddCapPathSeqEquiv hx).symm L` is `seqToMDDCapPath L.1 L.2.1`. -/
@[simp]
theorem mddCapPathSeqEquiv_symm_apply_coe [Nonempty J] {x : J → ℝ} (hx : IsBinaryVec x)
    (L : { L : List J // L.Nodup ∧ ∀ j, j ∈ L ↔ x j = 1 }) :
    ((mddCapPathSeqEquiv hx).symm L).1 = seqToMDDCapPath L.1 L.2.1 := rfl

/-- Cost preservation across `mddCapPathSeqEquiv`: the `mddCapArcCost` path cost of any
`x`-compatible path equals `seqTime` of its image sequence. -/
theorem pathCost_mddCapArcCost_eq_seqTime_mddCapPathSeqEquiv [Nonempty J] (exec : J → ℝ)
    (setup : J → Option J → ℝ) {x : J → ℝ} (hx : IsBinaryVec x)
    (p : { p : List (MDDCapArc J) // (mddCapDD J).IsCapCompatiblePath x p }) :
    pathCost (mddCapArcCost exec setup) p.1 = seqTime exec setup (mddCapPathSeqEquiv hx p).1 :=
  (mddCap_pathCost_eq_seqTime exec setup p.2).2.2

/-- Literal published arc cost function for `MDD-CAP`. Compared with `mddCapArcCost`, it uses
`arcVal a` instead of `lastJob (arcOut a)` on non-assignment arcs and swaps `arcIn a = root` /
`arcOut a = terminal` on assignment arcs. -/
def literalMddCapArcCost (exec : J → ℝ) (setupOpt : Option J → Option J → ℝ)
    (a : MDDCapArc J) : ℝ :=
  let D := (mddCapDD J).toArcLayeredDD
  if a ∈ (mddCapDD J).nonAssignArcs then setupOpt (D.arcVal a) none
  else if D.arcIn a = D.root then Option.elim (D.arcVal a) 0 exec
  else if D.arcOut a = D.terminal then
    setupOpt (D.arcOut a).lastJob (D.arcVal a) +
      Option.elim (D.arcVal a) 0 exec +
      Option.elim (D.arcVal a) 0 (fun j ↦ setupOpt (some j) none)
  else setupOpt (D.arcOut a).lastJob (D.arcVal a) + Option.elim (D.arcVal a) 0 exec

/-- Concrete counterexamples demonstrating that the literal `MDD-CAP` cost formula diverges from
`seqTime`: on `Fin 1`, `x = ![1]` omits the return-to-dummy setup; on `Fin 2`, `x = ![1, 0]` omits
`setup 0 none` on the stop arc; and on `Fin 2`, `x = ![1, 1]` omits the final return-to-dummy
setup on both sequence paths. -/
theorem literalMddCapArcCost_counterexample :
    (let exec1 : Fin 1 → ℝ := ![1]
     let setup1 : Fin 1 → Option (Fin 1) → ℝ := fun _ _ ↦ 5
     let setupOpt1 : Option (Fin 1) → Option (Fin 1) → ℝ :=
       fun u v ↦ Option.elim u 0 (fun j ↦ setup1 j v)
     ∃ p, (mddCapDD (Fin 1)).IsCapCompatiblePath ![1] p ∧
       mddCapPathToSeq p = [0] ∧
       pathCost (literalMddCapArcCost exec1 setupOpt1) p = 1 ∧
       seqTime exec1 setup1 [0] = 6) ∧
    (let exec2 : Fin 2 → ℝ := ![1, 1]
     let setup2 : Fin 2 → Option (Fin 2) → ℝ :=
       fun _ k ↦ match k with | none => 5 | some _ => 1
     let setupOpt2 : Option (Fin 2) → Option (Fin 2) → ℝ :=
       fun u v ↦ Option.elim u 0 (fun j ↦ setup2 j v)
     (∃ p, (mddCapDD (Fin 2)).IsCapCompatiblePath ![1, 0] p ∧
       mddCapPathToSeq p = [0] ∧
       pathCost (literalMddCapArcCost exec2 setupOpt2) p = 1 ∧
       seqTime exec2 setup2 [0] = 6) ∧
     (∀ p, (mddCapDD (Fin 2)).IsCapCompatiblePath ![1, 1] p →
       pathCost (literalMddCapArcCost exec2 setupOpt2) p = 3 ∧
       seqTime exec2 setup2 (mddCapPathToSeq p) = 8)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    let a₀ : MDDCapArc (Fin 1) := .assignStep .root (by decide) 0 (by decide)
    have ha₀ : a₀.target = .terminal :=
      MDDCapArc.target_assignStep_of_not_lt (by decide) (by decide) (by decide)
    refine ⟨[a₀], (SchedulingCapDD.isCapCompatiblePath_iff (mddCapDD (Fin 1))).mpr
      ⟨by simp [ArcLayeredDD.isRootTerminalPath_iff, ArcLayeredDD.isArcPath_singleton_iff, a₀,
        ha₀, MDDCapArc.src], ?_, ?_⟩, rfl, ?_, ?_⟩
    · intro b hb _ q hq; simp only [List.mem_singleton] at hb; subst hb
      simp only [mddCapDD_reqSet, a₀, MDDCapArc.reqSet_assignStep, Finset.mem_singleton] at hq
      subst hq; simp
    · intro b hb hb0; simp only [List.mem_singleton] at hb; subst hb; simp [a₀] at hb0
    · simp [literalMddCapArcCost, a₀, ha₀, MDDCapArc.val, MDDCapArc.src, MDDCapNode.lastJob]
    · simp [seqTime_singleton]; norm_num
  · dsimp only
    let u₁ : MDDCapNode (Fin 2) := .mid ⟨1, by decide⟩ (by decide) {0} 0 (by decide) (by decide)
    let a₀ : MDDCapArc (Fin 2) := .assignStep .root (by decide) 0 (by decide)
    let a₁ : MDDCapArc (Fin 2) := .stopArc u₁ (by decide)
    have ha₀ : a₀.target = u₁ := by
      dsimp only [a₀]; rw [MDDCapArc.target_assignStep_of_lt (by decide) (by decide) (by decide)]
      rfl
    refine ⟨[a₀, a₁], (SchedulingCapDD.isCapCompatiblePath_iff (mddCapDD (Fin 2))).mpr
      ⟨?_, ?_, ?_⟩, rfl, ?_, ?_⟩
    · simp only [ArcLayeredDD.isRootTerminalPath_iff, ArcLayeredDD.isArcPath_cons_iff,
        ArcLayeredDD.isArcPath_nil_iff, mddCapDD_root, mddCapDD_terminal, mddCapDD_arcOut,
        mddCapDD_arcIn, ha₀]
      exact ⟨rfl, rfl, rfl⟩
    · intro b hb hb1 q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · simp only [mddCapDD_reqSet, a₀, MDDCapArc.reqSet_assignStep, Finset.mem_singleton] at hq
        subst hq; simp
      · simp [a₁] at hb1
    · intro b hb hb0 q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · simp [a₀] at hb0
      · simp only [mddCapDD_reqSet, a₁, u₁, MDDCapArc.reqSet_stopArc, MDDCapNode.jobSet] at hq
        fin_cases q <;> [simp at hq; simp]
    · simp [pathCost_cons, literalMddCapArcCost, a₀, a₁, u₁, MDDCapArc.val, MDDCapArc.src,
        MDDCapArc.target, MDDCapNode.lastJob]
    · simp [seqTime_singleton]; norm_num
  · intro p hp
    have hp_spec := mddCap_pathCost_eq_seqTime (fun _ ↦ (0 : ℝ)) (fun _ _ ↦ 0) hp
    have hlen : (mddCapPathToSeq p).length = 2 := by
      have hsub : Finset.univ ⊆ (mddCapPathToSeq p).toFinset := fun j _ ↦
        List.mem_toFinset.mpr ((hp_spec.2.1 j).mpr (by fin_cases j <;> simp))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup hp_spec.1] at hcard
      have hle := nodup_length_le_card hp_spec.1; rw [Fintype.card_fin] at hle; omega
    let u₀ : MDDCapNode (Fin 2) := .mid ⟨1, by decide⟩ (by decide) {0} 0 (by decide) (by decide)
    let u₁ : MDDCapNode (Fin 2) := .mid ⟨1, by decide⟩ (by decide) {1} 1 (by decide) (by decide)
    let a0 : MDDCapArc (Fin 2) := .assignStep .root (by decide) 0 (by decide)
    let a0_1 : MDDCapArc (Fin 2) := .assignStep u₀ (by decide) 1 (by decide)
    let b0 : MDDCapArc (Fin 2) := .assignStep .root (by decide) 1 (by decide)
    let b1_0 : MDDCapArc (Fin 2) := .assignStep u₁ (by decide) 0 (by decide)
    have ha0 : a0.target = u₀ := by
      dsimp only [a0]; rw [MDDCapArc.target_assignStep_of_lt (by decide) (by decide) (by decide)]
      rfl
    have ha0_1 : a0_1.target = .terminal :=
      MDDCapArc.target_assignStep_of_not_lt (by decide) (by decide) (by decide)
    have hb0 : b0.target = u₁ := by
      dsimp only [b0]; rw [MDDCapArc.target_assignStep_of_lt (by decide) (by decide) (by decide)]
      rfl
    have hb1_0 : b1_0.target = .terminal :=
      MDDCapArc.target_assignStep_of_not_lt (by decide) (by decide) (by decide)
    let p01 : List (MDDCapArc (Fin 2)) := [a0, a0_1]
    let p10 : List (MDDCapArc (Fin 2)) := [b0, b1_0]
    have hp01 : (mddCapDD (Fin 2)).toArcLayeredDD.IsRootTerminalPath p01 := by
      simp only [p01, ArcLayeredDD.isRootTerminalPath_iff, ArcLayeredDD.isArcPath_cons_iff,
        ArcLayeredDD.isArcPath_nil_iff, mddCapDD_root, mddCapDD_terminal, mddCapDD_arcOut,
        mddCapDD_arcIn, ha0, ha0_1]
      exact ⟨rfl, rfl, trivial⟩
    have hp10 : (mddCapDD (Fin 2)).toArcLayeredDD.IsRootTerminalPath p10 := by
      simp only [p10, ArcLayeredDD.isRootTerminalPath_iff, ArcLayeredDD.isArcPath_cons_iff,
        ArcLayeredDD.isArcPath_nil_iff, mddCapDD_root, mddCapDD_terminal, mddCapDD_arcOut,
        mddCapDD_arcIn, hb0, hb1_0]
      exact ⟨rfl, rfl, trivial⟩
    have hp_eq : p = p01 ∨ p = p10 := by
      rcases L_eq : mddCapPathToSeq p with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [L_eq] at hlen
      have hnd : a ≠ b := by have h := hp_spec.1; rw [L_eq] at h; simpa using h
      have h1 := mddCap_pathVals_eq_of_isArcPath hp.isRootTerminalPath
        (mddCapDD (Fin 2)).toArcLayeredDD.root_ne_terminal
      fin_cases a <;> fin_cases b
      · exact absurd rfl hnd
      · exact Or.inl <| (mddCapDD (Fin 2)).toArcLayeredDD.eq_of_isRootTerminalPath_of_pathVals_eq
          hp.isRootTerminalPath hp01
          (by rw [h1, L_eq]; simp [p01, a0, a0_1, MDDCapArc.val, MDDCapNode.layerVal])
      · exact Or.inr <| (mddCapDD (Fin 2)).toArcLayeredDD.eq_of_isRootTerminalPath_of_pathVals_eq
          hp.isRootTerminalPath hp10
          (by rw [h1, L_eq]; simp [p10, b0, b1_0, MDDCapArc.val, MDDCapNode.layerVal])
      · exact absurd rfl hnd
    rcases hp_eq with rfl | rfl
    · exact ⟨by simp [p01, pathCost_cons, literalMddCapArcCost, a0, a0_1, ha0, ha0_1, u₀,
        MDDCapArc.val, MDDCapArc.src, MDDCapNode.lastJob]; norm_num,
        by simp [p01, a0, a0_1, seqTime_cons_cons, seqTime_singleton]; norm_num⟩
    · exact ⟨by simp [p10, pathCost_cons, literalMddCapArcCost, b0, b1_0, hb0, hb1_0, u₁,
        MDDCapArc.val, MDDCapArc.src, MDDCapNode.lastJob]; norm_num,
        by simp [p10, b0, b1_0, seqTime_cons_cons, seqTime_singleton]; norm_num⟩

end MDDCapExactness

/-! ### 3. State-Space Equivalence with Full-Set `DD-LJ`, Node Count, and Factorial Bounds -/

section MDDCapNodeCounts

/-- Canonical bijection between `MDDCapNode J` and the top-down nodes of `ddLJStagedDP` over the
complete job set `Finset.univ : Finset J`, formalizing that `MDD-CAP` uses identical layer states
to `DD-LJ` over the full job set `J`. -/
def mddCapNodeTopDownEquiv (J : Type*) [Fintype J] [DecidableEq J] :
    MDDCapNode J ≃ TopDownNode (ddLJStagedDP (Finset.univ : Finset J)) where
  toFun
    | .root => .root
    | .mid l hl S last hcard hmem =>
      let l' : Fin (Finset.univ : Finset J).card :=
        ⟨l.val, (Finset.card_univ (α := J)).symm ▸ l.isLt⟩
      .mid l' hl ⟨(S, some last), (mem_reachableStates_ddLJ_iff Finset.univ l'.isLt.le).mpr
        ⟨Finset.subset_univ S, hcard, by simp [l', hl.ne', hmem]⟩⟩
    | .terminal => .terminal
  invFun
    | .root => .root
    | .mid l' hl ⟨(S, lastOpt), hreach⟩ =>
      let l : Fin (Fintype.card J) := ⟨l'.val, Finset.card_univ (α := J) ▸ l'.isLt⟩
      have hr := (mem_reachableStates_ddLJ_iff Finset.univ l'.isLt.le).mp hreach
      match lastOpt, hr.2.2 with
      | none, hlast =>
        False.elim <| by
          simp only [hl.ne', ↓reduceIte] at hlast; rcases hlast with ⟨_, _, h⟩; cases h
      | some last, hlast =>
        .mid l hl S last hr.2.1 <| by
          simp only [hl.ne', ↓reduceIte] at hlast; rcases hlast with ⟨_, hjS, ⟨⟩⟩; exact hjS
    | .terminal => .terminal
  left_inv u := by
    cases u with
    | root | terminal => rfl
    | mid _ _ _ _ _ _ => exact MDDCapNode.mid_congr (Fin.ext rfl) rfl rfl
  right_inv v := by
    cases v with
    | root | terminal => rfl
    | mid l' hl s =>
      rcases s with ⟨⟨S, _ | last⟩, hreach⟩
      · have hr := ((mem_reachableStates_ddLJ_iff Finset.univ l'.isLt.le).mp hreach).2.2
        simp only [hl.ne', ↓reduceIte] at hr; rcases hr with ⟨_, _, h⟩; cases h
      · rfl

/-- `mddCapNodeTopDownEquiv` preserves `.root`. -/
@[simp]
theorem mddCapNodeTopDownEquiv_root (J : Type*) [Fintype J] [DecidableEq J] :
    mddCapNodeTopDownEquiv J .root = .root := rfl

/-- `mddCapNodeTopDownEquiv` maps `.mid l hl S last hcard hmem` to the corresponding `DD-LJ`
top-down node at stage `l.val`. -/
theorem mddCapNodeTopDownEquiv_mid (J : Type*) [Fintype J] [DecidableEq J]
    (l : Fin (Fintype.card J)) (hl : 0 < l.val) (S : Finset J) (last : J)
    (hcard : S.card = l.val) (hmem : last ∈ S) :
    mddCapNodeTopDownEquiv J (.mid l hl S last hcard hmem) =
      .mid ⟨l.val, (Finset.card_univ (α := J)).symm ▸ l.isLt⟩ hl
        ⟨(S, some last), (mem_reachableStates_ddLJ_iff Finset.univ
          ((Finset.card_univ (α := J)).symm ▸ l.isLt :
            l.val < (Finset.univ : Finset J).card).le).mpr
          ⟨Finset.subset_univ S, hcard, by simp [hl.ne', hmem]⟩⟩ := rfl

/-- `mddCapNodeTopDownEquiv` preserves `.terminal`. -/
@[simp]
theorem mddCapNodeTopDownEquiv_terminal (J : Type*) [Fintype J] [DecidableEq J] :
    mddCapNodeTopDownEquiv J .terminal = .terminal := rfl

/-- Exact node count of `MDD-CAP`:
`|N(MDD-CAP)| = |J| * (2 ^ (|J| - 1) - 1) + 2` for every finite job set `J`. -/
theorem card_mddCapNode (J : Type*) [Fintype J] [DecidableEq J] :
    Fintype.card (MDDCapNode J) = Fintype.card J * (2 ^ (Fintype.card J - 1) - 1) + 2 := by
  by_cases hk : 0 < Fintype.card J
  · rw [Fintype.card_congr (mddCapNodeTopDownEquiv J),
      card_topDownNode_ddLJ (Finset.univ : Finset J) (by simpa using hk), Finset.card_univ]
  · have hzero : Fintype.card J = 0 := by omega
    have hempty : IsEmpty J := Fintype.card_eq_zero_iff.mp hzero
    have hmid : IsEmpty { p : J × Finset J // p.1 ∈ p.2 ∧ p.2.card < Fintype.card J } :=
      ⟨fun p ↦ hempty.false p.1.1⟩
    rw [Fintype.card_congr (mddCapNodeEquiv J), hzero]; simp

/-- For `5 ≤ |J|`, the `MDD-CAP` node count satisfies the factorial upper bound `≤ |J|!`. -/
theorem card_mddCapNode_le_factorial (J : Type*) [Fintype J] [DecidableEq J]
    (hJ : 5 ≤ Fintype.card J) :
    Fintype.card (MDDCapNode J) ≤ (Fintype.card J).factorial := by
  rw [Fintype.card_congr (mddCapNodeTopDownEquiv J), ← Finset.card_univ]
  exact card_topDownNode_ddLJ_le_factorial (Finset.univ : Finset J) (by simpa using hJ)

/-- For `1 ≤ |J| ≤ 4`, the `MDD-CAP` node count strictly exceeds `|J|!`
(`2 > 1`, `4 > 2`, `11 > 6`, and `30 > 24`). -/
theorem factorial_lt_card_mddCapNode_of_le_four (J : Type*) [Fintype J] [DecidableEq J]
    (hpos : 1 ≤ Fintype.card J) (hle : Fintype.card J ≤ 4) :
    (Fintype.card J).factorial < Fintype.card (MDDCapNode J) := by
  rw [Fintype.card_congr (mddCapNodeTopDownEquiv J), ← Finset.card_univ]
  exact factorial_lt_card_topDownNode_ddLJ_of_le_four (Finset.univ : Finset J)
    (by simpa using hpos) (by simpa using hle)

/-- Exact intermediate-layer width of `mddCapDD J` at layer `0 < l < |J|`:
`|(mddCapDD J).layerNodes l.castSucc| = l * (|J|).choose l`. -/
theorem card_layerNodes_mddCapDD_of_pos (J : Type*) [Fintype J] [DecidableEq J]
    (l : Fin (Fintype.card J)) (hl : 0 < l.val) :
    ((mddCapDD J).toArcLayeredDD.layerNodes l.castSucc).card =
      l.val * (Fintype.card J).choose l.val := by
  classical
  have hk : 0 < (Finset.univ : Finset J).card := by
    rw [Finset.card_univ]; exact Nat.lt_of_lt_of_le hl l.isLt.le
  let l' : Fin (Finset.univ : Finset J).card := ⟨l.val, (Finset.card_univ (α := J)).symm ▸ l.isLt⟩
  have hlay : ∀ u : MDDCapNode J, (((ddLJStagedDP (Finset.univ : Finset J)).topDownDD hk).layer
      (mddCapNodeTopDownEquiv J u)).val = ((mddCapDD J).layer u).val := fun u ↦ by
    cases u with
    | root => rfl
    | mid _ _ _ _ _ _ =>
      rw [mddCapNodeTopDownEquiv_mid,
        Optimization.DecisionDiagram.StagedDP.topDownDD_layer_mid]; rfl
    | terminal =>
      rw [mddCapNodeTopDownEquiv_terminal,
        Optimization.DecisionDiagram.StagedDP.topDownDD_layer_terminal]
      simp [MDDCapNode.layerFin, MDDCapNode.layerVal]
  have heq : ↥((mddCapDD J).toArcLayeredDD.layerNodes l.castSucc) ≃
      ↥(((ddLJStagedDP (Finset.univ : Finset J)).topDownDD hk).layerNodes l'.castSucc) :=
    (mddCapNodeTopDownEquiv J).subtypeEquiv fun u ↦ by
      simp only [ArcLayeredDD.mem_layerNodes_iff, Fin.ext_iff, hlay u]; rfl
  have hcard := Fintype.card_congr heq
  simp only [Fintype.card_coe] at hcard
  rw [hcard, Optimization.DecisionDiagram.StagedDP.card_layerNodes_castSucc,
    card_reachableStates_ddLJ_of_pos (Finset.univ : Finset J) hl l'.isLt.le, Finset.card_univ]

end MDDCapNodeCounts

/-! ### 4. Worked 3-Job `MDD-CAP` Example (`Fin 3`, Candidate Assignment `![1, 0, 1]`) -/

section WorkedExample

/-- Candidate master assignment vector `x̂ = (1, 0, 1)` on `Fin 3` (jobs `0` and `2` assigned,
job `1` unassigned, corresponding to `1`-indexed `{1, 3}` and `2` in the source example). -/
def exampleMDDCapX : Fin 3 → ℝ := ![1, 0, 1]

/-- Job `0` is assigned in `exampleMDDCapX`. -/
@[simp] theorem exampleMDDCapX_zero : exampleMDDCapX 0 = 1 := rfl
/-- Job `1` is unassigned in `exampleMDDCapX`. -/
@[simp] theorem exampleMDDCapX_one : exampleMDDCapX 1 = 0 := rfl
/-- Job `2` is assigned in `exampleMDDCapX`. -/
@[simp] theorem exampleMDDCapX_two : exampleMDDCapX 2 = 1 := rfl

/-- `exampleMDDCapX` is a binary vector in `{0, 1}^{Fin 3}`. -/
theorem isBinaryVec_exampleMDDCapX : IsBinaryVec exampleMDDCapX := by
  rw [isBinaryVec_iff]
  intro j; fin_cases j <;> [exact isBinary_one; exact isBinary_zero; exact isBinary_one]

/-- Layer-1 node `({0}, 0)` in `MDDCapNode (Fin 3)` (1-indexed state `({1}, 1)`). -/
def exampleMDDCapNode0 : MDDCapNode (Fin 3) :=
  .mid ⟨1, by decide⟩ (by decide) {0} 0 (by decide) (by decide)

/-- Layer-1 node `({2}, 2)` in `MDDCapNode (Fin 3)` (1-indexed state `({3}, 3)`). -/
def exampleMDDCapNode2 : MDDCapNode (Fin 3) :=
  .mid ⟨1, by decide⟩ (by decide) {2} 2 (by decide) (by decide)

/-- Layer-2 node `({0, 2}, 2)` in `MDDCapNode (Fin 3)` (1-indexed state `({1, 3}, 3)`). -/
def exampleMDDCapNode02_2 : MDDCapNode (Fin 3) :=
  .mid ⟨2, by decide⟩ (by decide) {0, 2} 2 (by decide) (by decide)

/-- Layer-2 node `({0, 2}, 0)` in `MDDCapNode (Fin 3)` (1-indexed state `({1, 3}, 1)`). -/
def exampleMDDCapNode02_0 : MDDCapNode (Fin 3) :=
  .mid ⟨2, by decide⟩ (by decide) {0, 2} 0 (by decide) (by decide)

/-- Dimensions and layer widths of the 3-job `MDD-CAP` diagram on `Fin 3`: depth `3`, total node
count `11`, and layer widths `(1, 3, 6, 1)`. -/
theorem exampleMDDCap_counts :
    Fintype.card (Fin 3) = 3 ∧
      ((mddCapDD (Fin 3)).layer (mddCapDD (Fin 3)).terminal).val = 3 ∧
      Fintype.card (MDDCapNode (Fin 3)) = 11 ∧
      ((mddCapDD (Fin 3)).toArcLayeredDD.layerNodes 0).card = 1 ∧
      ((mddCapDD (Fin 3)).toArcLayeredDD.layerNodes 1).card = 3 ∧
      ((mddCapDD (Fin 3)).toArcLayeredDD.layerNodes 2).card = 6 ∧
      ((mddCapDD (Fin 3)).toArcLayeredDD.layerNodes 3).card = 1 := by
  refine ⟨by decide, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_mddCapNode (Fin 3), Fintype.card_fin]; norm_num
  · rw [(mddCapDD (Fin 3)).toArcLayeredDD.layerNodes_zero, Finset.card_singleton]
  · change ((mddCapDD (Fin 3)).toArcLayeredDD.layerNodes
      (⟨1, by decide⟩ : Fin (Fintype.card (Fin 3))).castSucc).card = 3
    rw [card_layerNodes_mddCapDD_of_pos (Fin 3) ⟨1, by decide⟩ (by decide)]; decide
  · change ((mddCapDD (Fin 3)).toArcLayeredDD.layerNodes
      (⟨2, by decide⟩ : Fin (Fintype.card (Fin 3))).castSucc).card = 6
    rw [card_layerNodes_mddCapDD_of_pos (Fin 3) ⟨2, by decide⟩ (by decide)]; decide
  · change ((mddCapDD (Fin 3)).toArcLayeredDD.layerNodes (Fin.last (Fintype.card (Fin 3)))).card
      = 1
    rw [(mddCapDD (Fin 3)).toArcLayeredDD.layerNodes_last, Finset.card_singleton]

/-- Outgoing arcs at `.root` in the 3-job `MDD-CAP` example under `exampleMDDCapX = ![1, 0, 1]`:
assignment arcs for jobs `0` and `2` are traversable (reaching `({0}, 0)` and `({2}, 2)`), while
assignment arc `1` (`U_a = {1}`) and the stop arc (`U_a = {0, 1, 2}`) are blocked. -/
theorem exampleMDDCap_root_arcs :
    let a0 : MDDCapArc (Fin 3) := .assignStep .root (by decide) 0 (by decide)
    let a1 : MDDCapArc (Fin 3) := .assignStep .root (by decide) 1 (by decide)
    let a2 : MDDCapArc (Fin 3) := .assignStep .root (by decide) 2 (by decide)
    let aStop : MDDCapArc (Fin 3) := .stopArc .root (by decide)
    a0.reqSet = {0} ∧ a0.target = exampleMDDCapNode0 ∧
      a1.reqSet = {1} ∧
      a2.reqSet = {2} ∧ a2.target = exampleMDDCapNode2 ∧
      aStop.reqSet = {0, 1, 2} ∧
      IsMDDCapArcTraversable exampleMDDCapX a0 ∧
      ¬ IsMDDCapArcTraversable exampleMDDCapX a1 ∧
      IsMDDCapArcTraversable exampleMDDCapX a2 ∧
      ¬ IsMDDCapArcTraversable exampleMDDCapX aStop ∧
      (∀ a ∈ (mddCapDD (Fin 3)).toArcLayeredDD.outArcs .root,
        IsMDDCapArcTraversable exampleMDDCapX a ↔ a = a0 ∨ a = a2) := by
  intro a0 a1 a2 aStop
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, by simp [a0], by simp [a1], by simp [a2], ?_, ?_⟩
  · simp only [aStop, isMDDCapArcTraversable_stopArc_iff, not_forall]
    exact ⟨0, by decide, by simp⟩
  · intro a ha
    rw [ArcLayeredDD.mem_outArcs_iff] at ha; dsimp only [mddCapDD] at ha
    refine ⟨fun htrav ↦ ?_, by rintro (rfl | rfl) <;> simp [a0, a2]⟩
    cases a with
    | assignStep src hsrc j hj =>
      dsimp only [MDDCapArc.src] at ha; subst ha
      rw [isMDDCapArcTraversable_assignStep_iff] at htrav
      fin_cases j <;>
        [exact Or.inl (MDDCapArc.assignStep_congr rfl rfl); simp at htrav;
         exact Or.inr (MDDCapArc.assignStep_congr rfl rfl)]
    | stopArc src hsrc =>
      dsimp only [MDDCapArc.src] at ha; subst ha
      rw [isMDDCapArcTraversable_stopArc_iff] at htrav
      have h0 := htrav 0 (by decide); simp at h0

/-- Outgoing arcs at the two visited layer-1 states `({0}, 0)` and `({2}, 2)` under
`exampleMDDCapX = ![1, 0, 1]`:
- From `({0}, 0)`, assignment arc `1` (`U_a = {1}`) and stop arc (`U_a = {1, 2}`, blocked by
  `x 2 = 1`) are blocked, leaving assignment arc `2` to `({0, 2}, 2)` as the unique traversable
  arc.
- From `({2}, 2)`, assignment arc `1` (`U_a = {1}`) and stop arc (`U_a = {0, 1}`, blocked by
  `x 0 = 1`) are blocked, leaving assignment arc `0` to `({0, 2}, 0)` as the unique traversable
  arc. -/
theorem exampleMDDCap_layer1_arcs :
    let a0_1 : MDDCapArc (Fin 3) := .assignStep exampleMDDCapNode0 (by decide) 1 (by decide)
    let a0_2 : MDDCapArc (Fin 3) := .assignStep exampleMDDCapNode0 (by decide) 2 (by decide)
    let a0_stop : MDDCapArc (Fin 3) := .stopArc exampleMDDCapNode0 (by decide)
    let a2_0 : MDDCapArc (Fin 3) := .assignStep exampleMDDCapNode2 (by decide) 0 (by decide)
    let a2_1 : MDDCapArc (Fin 3) := .assignStep exampleMDDCapNode2 (by decide) 1 (by decide)
    let a2_stop : MDDCapArc (Fin 3) := .stopArc exampleMDDCapNode2 (by decide)
    (a0_1.reqSet = {1} ∧ a0_2.reqSet = {2} ∧ a0_stop.reqSet = {1, 2} ∧
      a0_2.target = exampleMDDCapNode02_2 ∧
      ¬ IsMDDCapArcTraversable exampleMDDCapX a0_1 ∧
      ¬ IsMDDCapArcTraversable exampleMDDCapX a0_stop ∧
      ∀ a ∈ (mddCapDD (Fin 3)).toArcLayeredDD.outArcs exampleMDDCapNode0,
        IsMDDCapArcTraversable exampleMDDCapX a ↔ a = a0_2) ∧
    (a2_0.reqSet = {0} ∧ a2_1.reqSet = {1} ∧ a2_stop.reqSet = {0, 1} ∧
      a2_0.target = exampleMDDCapNode02_0 ∧
      ¬ IsMDDCapArcTraversable exampleMDDCapX a2_1 ∧
      ¬ IsMDDCapArcTraversable exampleMDDCapX a2_stop ∧
      ∀ a ∈ (mddCapDD (Fin 3)).toArcLayeredDD.outArcs exampleMDDCapNode2,
        IsMDDCapArcTraversable exampleMDDCapX a ↔ a = a2_0) := by
  intro a0_1 a0_2 a0_stop a2_0 a2_1 a2_stop
  refine ⟨⟨rfl, rfl, by decide, ?_, by simp [a0_1],
      by simp only [a0_stop, isMDDCapArcTraversable_stopArc_iff, not_forall];
         exact ⟨2, by decide, by simp⟩, ?_⟩,
    ⟨rfl, rfl, by decide, ?_, by simp [a2_1],
      by simp only [a2_stop, isMDDCapArcTraversable_stopArc_iff, not_forall];
         exact ⟨0, by decide, by simp⟩, ?_⟩⟩
  · dsimp only [a0_2]; rw [MDDCapArc.target_assignStep_of_lt (by decide) (by decide) (by decide)]
    exact MDDCapNode.mid_congr rfl (by decide) rfl
  · intro a ha; rw [ArcLayeredDD.mem_outArcs_iff] at ha; dsimp only [mddCapDD] at ha
    refine ⟨fun htrav ↦ ?_, by rintro rfl; simp [a0_2]⟩
    cases a with
    | assignStep src hsrc j hj =>
      dsimp only [MDDCapArc.src] at ha; subst ha
      rw [isMDDCapArcTraversable_assignStep_iff] at htrav
      fin_cases j <;>
        [exact False.elim (hj (by decide)); simp at htrav; exact MDDCapArc.assignStep_congr rfl rfl]
    | stopArc src hsrc =>
      dsimp only [MDDCapArc.src] at ha; subst ha
      rw [isMDDCapArcTraversable_stopArc_iff] at htrav
      have h2 := htrav 2 (by decide); simp at h2
  · dsimp only [a2_0]; rw [MDDCapArc.target_assignStep_of_lt (by decide) (by decide) (by decide)]
    exact MDDCapNode.mid_congr rfl (by decide) rfl
  · intro a ha; rw [ArcLayeredDD.mem_outArcs_iff] at ha; dsimp only [mddCapDD] at ha
    refine ⟨fun htrav ↦ ?_, by rintro rfl; simp [a2_0]⟩
    cases a with
    | assignStep src hsrc j hj =>
      dsimp only [MDDCapArc.src] at ha; subst ha
      rw [isMDDCapArcTraversable_assignStep_iff] at htrav
      fin_cases j <;>
        [exact MDDCapArc.assignStep_congr rfl rfl; simp at htrav; exact False.elim (hj (by decide))]
    | stopArc src hsrc =>
      dsimp only [MDDCapArc.src] at ha; subst ha
      rw [isMDDCapArcTraversable_stopArc_iff] at htrav
      have h0 := htrav 0 (by decide); simp at h0

private lemma outArcs_node02_spec {u : MDDCapNode (Fin 3)}
    (hu : u.layerVal < Fintype.card (Fin 3)) (hjob : u.jobSet = {0, 2})
    (hj1 : (1 : Fin 3) ∉ u.jobSet) :
    let aAss : MDDCapArc (Fin 3) := .assignStep u hu 1 hj1
    let aStop : MDDCapArc (Fin 3) := .stopArc u hu
    ((mddCapDD (Fin 3)).toArcLayeredDD.outArcs u).card = 2 ∧
      aAss.reqSet = {1} ∧ aStop.reqSet = {1} ∧ aStop.target = .terminal ∧
      ¬ IsMDDCapArcTraversable exampleMDDCapX aAss ∧
      ∀ a ∈ (mddCapDD (Fin 3)).toArcLayeredDD.outArcs u,
        IsMDDCapArcTraversable exampleMDDCapX a ↔ a = aStop := by
  intro aAss aStop
  have hout_eq : (mddCapDD (Fin 3)).toArcLayeredDD.outArcs u = {aAss, aStop} := by
    ext a
    simp only [ArcLayeredDD.mem_outArcs_iff, mddCapDD_arcOut, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ha ↦ ?_, by rintro (rfl | rfl) <;> rfl⟩
    cases a with
    | assignStep src hsrc j hj =>
      dsimp only [MDDCapArc.src] at ha; subst ha; rw [hjob] at hj
      fin_cases j <;>
        [exact False.elim (hj (by decide)); exact Or.inl (MDDCapArc.assignStep_congr rfl rfl);
         exact False.elim (hj (by decide))]
    | stopArc src hsrc =>
      dsimp only [MDDCapArc.src] at ha; subst ha; exact Or.inr (MDDCapArc.stopArc_congr rfl)
  have hne : aAss ≠ aStop := fun h ↦ by simpa [aAss, aStop] using congrArg MDDCapArc.isAssign h
  have hreqStop : aStop.reqSet = {1} := by
    simp only [aStop, MDDCapArc.reqSet_stopArc, hjob]; decide
  refine ⟨by rw [hout_eq, Finset.card_pair hne], rfl, hreqStop, rfl, by simp [aAss], ?_⟩
  intro a ha; rw [hout_eq, Finset.mem_insert, Finset.mem_singleton] at ha
  refine ⟨fun htrav ↦ ?_, ?_⟩
  · rcases ha with rfl | rfl <;> [simp [aAss] at htrav; rfl]
  · rintro rfl; rw [isMDDCapArcTraversable_stopArc_iff]; intro q hq; rw [hjob] at hq
    fin_cases q <;> [exact False.elim (hq (by decide)); rfl; exact False.elim (hq (by decide))]

/-- Outgoing arcs at the two visited layer-2 states `({0, 2}, 2)` and `({0, 2}, 0)` under
`exampleMDDCapX = ![1, 0, 1]`: each node has exactly two outgoing arcs (assignment arc `1` and the
stop arc to `.terminal`), both with capacity set `U_a = {1}`, and only the stop arc is traversable
since `exampleMDDCapX 1 = 0`. -/
theorem exampleMDDCap_layer2_arcs :
    let a02_2_ass : MDDCapArc (Fin 3) :=
      .assignStep exampleMDDCapNode02_2 (by decide) 1 (by decide)
    let a02_2_stop : MDDCapArc (Fin 3) := .stopArc exampleMDDCapNode02_2 (by decide)
    let a02_0_ass : MDDCapArc (Fin 3) :=
      .assignStep exampleMDDCapNode02_0 (by decide) 1 (by decide)
    let a02_0_stop : MDDCapArc (Fin 3) := .stopArc exampleMDDCapNode02_0 (by decide)
    (((mddCapDD (Fin 3)).toArcLayeredDD.outArcs exampleMDDCapNode02_2).card = 2 ∧
      a02_2_ass.reqSet = {1} ∧ a02_2_stop.reqSet = {1} ∧ a02_2_stop.target = .terminal ∧
      ¬ IsMDDCapArcTraversable exampleMDDCapX a02_2_ass ∧
      ∀ a ∈ (mddCapDD (Fin 3)).toArcLayeredDD.outArcs exampleMDDCapNode02_2,
        IsMDDCapArcTraversable exampleMDDCapX a ↔ a = a02_2_stop) ∧
    (((mddCapDD (Fin 3)).toArcLayeredDD.outArcs exampleMDDCapNode02_0).card = 2 ∧
      a02_0_ass.reqSet = {1} ∧ a02_0_stop.reqSet = {1} ∧ a02_0_stop.target = .terminal ∧
      ¬ IsMDDCapArcTraversable exampleMDDCapX a02_0_ass ∧
      ∀ a ∈ (mddCapDD (Fin 3)).toArcLayeredDD.outArcs exampleMDDCapNode02_0,
        IsMDDCapArcTraversable exampleMDDCapX a ↔ a = a02_0_stop) :=
  ⟨outArcs_node02_spec (by decide) rfl (by decide),
    outArcs_node02_spec (by decide) rfl (by decide)⟩

/-- Compatible path in `mddCapDD (Fin 3)` realizing sequence `[0, 2]` under `exampleMDDCapX`. -/
def exampleMDDCapPath02 : List (MDDCapArc (Fin 3)) :=
  [.assignStep .root (by decide) 0 (by decide),
   .assignStep exampleMDDCapNode0 (by decide) 2 (by decide),
   .stopArc exampleMDDCapNode02_2 (by decide)]

/-- Compatible path in `mddCapDD (Fin 3)` realizing sequence `[2, 0]` under `exampleMDDCapX`. -/
def exampleMDDCapPath20 : List (MDDCapArc (Fin 3)) :=
  [.assignStep .root (by decide) 2 (by decide),
   .assignStep exampleMDDCapNode2 (by decide) 0 (by decide),
   .stopArc exampleMDDCapNode02_0 (by decide)]

/-- Complete classification of compatible root-to-terminal paths in `mddCapDD (Fin 3)` under
`exampleMDDCapX = ![1, 0, 1]`: there are exactly two compatible paths, `exampleMDDCapPath02` and
`exampleMDDCapPath20`, decoding to the two job sequences `[0, 2]` and `[2, 0]` with matching
`seqTime`. -/
theorem exampleMDDCap_compatiblePaths :
    exampleMDDCapPath02 ≠ exampleMDDCapPath20 ∧
      mddCapPathToSeq exampleMDDCapPath02 = [0, 2] ∧
      mddCapPathToSeq exampleMDDCapPath20 = [2, 0] ∧
      (∀ p : List (MDDCapArc (Fin 3)),
        (mddCapDD (Fin 3)).IsCapCompatiblePath exampleMDDCapX p ↔
          p = exampleMDDCapPath02 ∨ p = exampleMDDCapPath20) ∧
      (∀ (exec : Fin 3 → ℝ) (setup : Fin 3 → Option (Fin 3) → ℝ),
        pathCost (mddCapArcCost exec setup) exampleMDDCapPath02 = seqTime exec setup [0, 2] ∧
          pathCost (mddCapArcCost exec setup) exampleMDDCapPath20 = seqTime exec setup [2, 0]) := by
  have ht02 : (MDDCapArc.assignStep exampleMDDCapNode0 (by decide) 2 (by decide)).target =
      exampleMDDCapNode02_2 := by
    rw [MDDCapArc.target_assignStep_of_lt (by decide) (by decide) (by decide)]
    exact MDDCapNode.mid_congr rfl (by decide) rfl
  have ht20 : (MDDCapArc.assignStep exampleMDDCapNode2 (by decide) 0 (by decide)).target =
      exampleMDDCapNode02_0 := by
    rw [MDDCapArc.target_assignStep_of_lt (by decide) (by decide) (by decide)]
    exact MDDCapNode.mid_congr rfl (by decide) rfl
  have hstop_trav : ∀ {u : MDDCapNode (Fin 3)} (hu : u.layerVal < Fintype.card (Fin 3)),
      u.jobSet = {0, 2} → IsMDDCapArcTraversable exampleMDDCapX (.stopArc u hu) := fun hu hj ↦ by
    rw [isMDDCapArcTraversable_stopArc_iff]; intro q hq; rw [hj] at hq
    fin_cases q <;> [exact False.elim (hq (by decide)); rfl; exact False.elim (hq (by decide))]
  have hcomp02 : (mddCapDD (Fin 3)).IsCapCompatiblePath exampleMDDCapX exampleMDDCapPath02 := by
    rw [isCapCompatiblePath_mddCapDD_iff_forall_traversable]; refine ⟨?_, ?_⟩
    · simp only [exampleMDDCapPath02, ArcLayeredDD.isRootTerminalPath_iff,
        ArcLayeredDD.isArcPath_cons_iff, ArcLayeredDD.isArcPath_nil_iff, mddCapDD_arcOut,
        mddCapDD_arcIn]
      exact ⟨rfl, rfl, ht02.symm, rfl⟩
    · intro a ha; simp only [exampleMDDCapPath02, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> [simp; simp; exact hstop_trav (by decide) rfl]
  have hcomp20 : (mddCapDD (Fin 3)).IsCapCompatiblePath exampleMDDCapX exampleMDDCapPath20 := by
    rw [isCapCompatiblePath_mddCapDD_iff_forall_traversable]; refine ⟨?_, ?_⟩
    · simp only [exampleMDDCapPath20, ArcLayeredDD.isRootTerminalPath_iff,
        ArcLayeredDD.isArcPath_cons_iff, ArcLayeredDD.isArcPath_nil_iff, mddCapDD_arcOut,
        mddCapDD_arcIn]
      exact ⟨rfl, rfl, ht20.symm, rfl⟩
    · intro a ha; simp only [exampleMDDCapPath20, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> [simp; simp; exact hstop_trav (by decide) rfl]
  have hne : exampleMDDCapPath02 ≠ exampleMDDCapPath20 := fun h ↦ by
    have hs := congrArg mddCapPathToSeq h; simp [exampleMDDCapPath02, exampleMDDCapPath20] at hs
  refine ⟨hne, rfl, rfl, fun p ↦ ⟨fun hp ↦ ?_, fun h ↦ h.elim (· ▸ hcomp02) (· ▸ hcomp20)⟩,
    fun exec setup ↦ ⟨(mddCap_pathCost_eq_seqTime exec setup hcomp02).2.2,
      (mddCap_pathCost_eq_seqTime exec setup hcomp20).2.2⟩⟩
  have hspec := mddCap_pathCost_eq_seqTime (fun _ ↦ (0 : ℝ)) (fun _ _ ↦ 0) hp
  have htoFin : (mddCapPathToSeq p).toFinset = ({0, 2} : Finset (Fin 3)) := by
    ext j; rw [List.mem_toFinset, hspec.2.1]; fin_cases j <;> simp
  have hlen : (mddCapPathToSeq p).length = 2 := by
    rw [← List.toFinset_card_of_nodup hspec.1, htoFin]; decide
  have hvals := mddCap_pathVals_eq_of_isArcPath hp.isRootTerminalPath
    (mddCapDD (Fin 3)).toArcLayeredDD.root_ne_terminal
  rcases L_eq : mddCapPathToSeq p with _ | ⟨j₁, _ | ⟨j₂, _ | _⟩⟩ <;> simp [L_eq] at hlen
  have hnd : j₁ ≠ j₂ := by have h := hspec.1; rw [L_eq] at h; simpa using h
  have hj₁ : exampleMDDCapX j₁ = 1 := (hspec.2.1 j₁).mp (by simp [L_eq])
  have hj₂ : exampleMDDCapX j₂ = 1 := (hspec.2.1 j₂).mp (by simp [L_eq])
  fin_cases j₁ <;> fin_cases j₂ <;> try (simp at hj₁ hj₂; done)
  · exact absurd rfl hnd
  · exact Or.inl <| (mddCapDD (Fin 3)).toArcLayeredDD.eq_of_isRootTerminalPath_of_pathVals_eq
      hp.isRootTerminalPath hcomp02.isRootTerminalPath
      (by rw [hvals, L_eq]; simp [exampleMDDCapPath02, MDDCapNode.layerVal, MDDCapArc.val])
  · exact Or.inr <| (mddCapDD (Fin 3)).toArcLayeredDD.eq_of_isRootTerminalPath_of_pathVals_eq
      hp.isRootTerminalPath hcomp20.isRootTerminalPath
      (by rw [hvals, L_eq]; simp [exampleMDDCapPath20, MDDCapNode.layerVal, MDDCapArc.val])
  · exact absurd rfl hnd

end WorkedExample

end Papers.arxiv_2504_20889
