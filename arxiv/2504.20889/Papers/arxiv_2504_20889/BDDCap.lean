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
public import Papers.arxiv_2504_20889.CapacitatedDD
public import PaperLib.Optimization.DecisionDiagram.CapacitatedFlow
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Capacitated Binary Decision Diagram (`BDD-CAP`) Subproblem Model

Formalization of the position-major capacitated binary decision diagram (`BDD-CAP`) subproblem
model for the Chance-Constrained Parallel Machine Scheduling Problem (CC-PMSP), its repaired vs.
literal arc-cost formulas, exact bijection with duplicate-free job sequences, exponential node
count upper bound, and the worked three-job `BDD-CAP` example under standard Lean axioms.

## Main declarations

- **`BDD-CAP` carrier and layered structure**: `bddCap_pos_of_lt_mul`, `BDDCapNode`,
  `bddCapNodeEquiv`, `BDDCapArc`, `bddCapArcEquiv`, `bddCapDD`, `isCapacitatedLayeredDD_bddCapDD`,
  `instIsCapacitatedLayeredDDBDDCapDD`, `isPathDisjointArcPartition_bddCapDD`.
- **Node-count upper bound and sharpness**: `card_bddCapNode_zero`, `card_bddCapNode_one`,
  `card_bddCapNode_le`.
- **Repaired arc costs and path-to-sequence bijection**: `bddCapArcCost`, `bddCapPathToSeq`,
  `bddCap_pathCost_eq_seqTime`, `seqToBDDCapPath`, `isCapCompatiblePath_seqToBDDCapPath`,
  `bddCapPathSeqEquiv`.
- **Literal arc-cost formula and counterexamples**: `literalBddCapArcCost`,
  `literalBddCapArcCost_counterexample`.
- **Worked three-job `BDD-CAP` example**: `exampleBDDCapCentralNode`, `exampleBDDCapAssignArc`,
  `exampleBDDCapStopArc`, `exampleBDDCapCentralNode_outArcs`, `exampleBDDCapAssignArc_props`,
  `exampleBDDCapStopArc_props`, `exampleBDDCapAssignArc_traversable_iff`,
  `exampleBDDCapStopArc_traversable_iff`,
  `exists_capCompatiblePath_mem_exampleBDDCapAssignArc_iff`,
  `exists_capCompatiblePath_mem_exampleBDDCapStopArc_iff`,
  `bddCapDD_uncapacitated_arc_compatible`.

## Source correspondence

Corresponds to `arXiv:2504.20889v1`:
- `sections-body.tex`: Section 5 (`\label{sec:DDModels}`, Section 5.2.3
  `\label{subsubsec:NetworkFlow}`).
- `sections-appendix.tex`: Appendix F.1, Appendix F.1.1
  (`\label{Asubsub:BDDCAP}`, transition `\label{BDD:FuncionTransicion}`, arc cost
  `\label{BDD:FuncionCosto}`, worked `\label{Example:BDD_CAP}`), and Appendix F.3
  (`\label{Asub:NetworkFlowResults}`, `2^{|J| · |J|}` node bound).

## Formalization Notes

See `README.md#formalization-notes` for statement discrepancies in `\label{BDD:FuncionCosto}`,
witnessed on `bddCapDD 2` by `literalBddCapArcCost_counterexample`.
-/

public section

namespace Papers.arxiv_2504_20889

open Optimization (IsBinary isBinary_zero isBinary_one isBinary_iff IsBinaryVec isBinaryVec_iff)
open Optimization.DecisionDiagram (ArcLayeredDD IsLayeredDD pathCost pathCost_cons pathCost_nil
  pathCost_singleton)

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
      have h := ih k; simp only [seqTailOptCost, seqTime_cons_cons] at h ⊢; linarith

private lemma nodup_length_le_card {α : Type*} [Fintype α] {L : List α}
    (hL : L.Nodup) : L.length ≤ Fintype.card α := by
  classical rw [← List.toFinset_card_of_nodup hL]; exact Finset.card_le_univ _

/-! ### 1. `BDD-CAP` Node and Arc Carriers -/

section BDDCap

/-- Positivity of the job count `n` whenever a layer index satisfies `l < n * n`. -/
lemma bddCap_pos_of_lt_mul {l n : ℕ} (h : l < n * n) : 0 < n :=
  Nat.pos_of_ne_zero fun hn ↦ by simp [hn] at h

private lemma div_succ_of_mod_lt {l n : ℕ} (hm : l % n + 1 < n) : (l + 1) / n = l / n := by
  have hn : 0 < n := by omega
  have h : l + 1 = n * (l / n) + (l % n + 1) := by have := Nat.div_add_mod l n; omega
  rw [h, Nat.mul_add_div hn, Nat.div_eq_of_lt hm, add_zero]

private lemma div_succ_of_mod_succ_eq {l n : ℕ} (hn : 0 < n) (hm : l % n + 1 = n) :
    (l + 1) / n = l / n + 1 := by
  have h : l + 1 = n * (l / n + 1) := by have := Nat.div_add_mod l n; rw [mul_add, mul_one]; omega
  rw [h, Nat.mul_div_right _ hn]

private lemma mod_succ_of_mod_lt {l n : ℕ} (hm : l % n + 1 < n) : (l + 1) % n = l % n + 1 := by
  have h : l + 1 = n * (l / n) + (l % n + 1) := by have := Nat.div_add_mod l n; omega
  rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

private lemma mod_succ_of_mod_succ_eq {l n : ℕ} (hm : l % n + 1 = n) : (l + 1) % n = 0 := by
  have h : l + 1 = n * (l / n + 1) := by have := Nat.div_add_mod l n; rw [mul_add, mul_one]; omega
  rw [h, Nat.mul_mod_right]

private lemma div_and_mod_of_succ_eq_mul_self {l n : ℕ} (hn : 0 < n) (h : l + 1 = n * n) :
    l / n = n - 1 ∧ l % n + 1 = n := by
  have hl : l = n * (n - 1) + (n - 1) := by
    cases n with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; nlinarith
  rw [hl, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega), add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega

private lemma lt_mul_of_mod_succ_lt {l n : ℕ} (hl : l < n * n) (hm : l % n + 1 < n) :
    l + 1 < n * n := by
  have hle : n * (l / n + 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.div_lt_of_lt_mul hl)
  have := Nat.div_add_mod l n; rw [mul_add, mul_one] at hle; omega

/-- Node type of the capacitated binary decision diagram (`BDD-CAP`) for `n` jobs in
position-major layer order `l = p * n + j`: distinguished root at layer `0`, intermediate nodes
`(S, last)` at `0 < l < n^2` with `|S| ∈ {l / n, l / n + 1}`, and distinguished terminal at `n^2`.
-/
inductive BDDCapNode (n : ℕ) where
  /-- Distinguished root node at layer `0` with initial state `(∅, none)`. -/
  | root
  /-- Intermediate node at layer `0 < l < n * n` storing assigned set `S` and `last` job. -/
  | mid (l : Fin (n * n)) (hl : 0 < l.val) (S : Finset (Fin n)) (last : Option (Fin n))
      (hcard : S.card = l.val / n ∨ S.card = l.val / n + 1)
      (hlast : match last with | none => S = ∅ | some j => j ∈ S)
  /-- Distinguished terminal node at layer `n * n`. -/
  | terminal

/-- Integer layer index of a `BDDCapNode`. -/
@[expose] def BDDCapNode.layerVal {n : ℕ} : BDDCapNode n → ℕ
  | .root => 0
  | .mid l _ _ _ _ _ => l.val
  | .terminal => n * n

@[simp] lemma BDDCapNode.layerVal_root (n : ℕ) : (.root : BDDCapNode n).layerVal = 0 := rfl
@[simp] lemma BDDCapNode.layerVal_mid {n : ℕ} (l : Fin (n * n)) (hl) (S) (o) (hc) (hlast) :
    (BDDCapNode.mid l hl S o hc hlast).layerVal = l.val := rfl
@[simp] lemma BDDCapNode.layerVal_terminal (n : ℕ) : (.terminal : BDDCapNode n).layerVal = n * n :=
  rfl

/-- Layer coordinate of a `BDDCapNode`. -/
@[expose] def BDDCapNode.layerFin {n : ℕ} (u : BDDCapNode n) : Fin (n * n + 1) :=
  ⟨u.layerVal, by cases u with
    | root => exact Nat.zero_lt_succ _
    | mid l _ _ _ _ _ => exact Nat.lt_succ_of_lt l.isLt
    | terminal => exact Nat.lt_succ_self _⟩

/-- Set of jobs assigned along a path to `u`. -/
@[expose] def BDDCapNode.jobSet {n : ℕ} : BDDCapNode n → Finset (Fin n)
  | .root => ∅
  | .mid _ _ S _ _ _ => S
  | .terminal => ∅

@[simp] lemma BDDCapNode.jobSet_root (n : ℕ) : (.root : BDDCapNode n).jobSet = ∅ := rfl
@[simp] lemma BDDCapNode.jobSet_mid {n : ℕ} (l : Fin (n * n)) (hl) (S) (o) (hc) (hlast) :
    (BDDCapNode.mid l hl S o hc hlast).jobSet = S := rfl
@[simp] lemma BDDCapNode.jobSet_terminal (n : ℕ) : (.terminal : BDDCapNode n).jobSet = ∅ := rfl

/-- Last assigned job at node `u` (`none` when `jobSet = ∅` or at root/terminal). -/
@[expose] def BDDCapNode.lastJob {n : ℕ} : BDDCapNode n → Option (Fin n)
  | .root => none
  | .mid _ _ _ last _ _ => last
  | .terminal => none

@[simp] lemma BDDCapNode.lastJob_root (n : ℕ) : (.root : BDDCapNode n).lastJob = none := rfl
@[simp] lemma BDDCapNode.lastJob_mid {n : ℕ} (l : Fin (n * n)) (hl) (S) (o) (hc) (hlast) :
    (BDDCapNode.mid l hl S o hc hlast).lastJob = o := rfl
@[simp] lemma BDDCapNode.lastJob_terminal (n : ℕ) : (.terminal : BDDCapNode n).lastJob = none := rfl

private lemma BDDCapNode.jobSet_card_of_lt {n : ℕ} {u : BDDCapNode n} (hu : u.layerVal < n * n) :
    u.jobSet.card = u.layerVal / n ∨ u.jobSet.card = u.layerVal / n + 1 := by
  cases u with
  | root => exact Or.inl (by simp) | mid _ _ _ _ h _ => exact h | terminal => simp at hu

/-- Consistency between `lastJob` and `jobSet` at any non-terminal `BDDCapNode`. -/
lemma BDDCapNode.lastJob_spec_of_lt {n : ℕ} {u : BDDCapNode n} (hu : u.layerVal < n * n) :
    match u.lastJob with | none => u.jobSet = ∅ | some j => j ∈ u.jobSet := by
  cases u with | root => rfl | mid _ _ _ _ _ hlast => exact hlast | terminal => simp at hu

/-- Canonical equivalence identifying `BDDCapNode n` with `Unit ⊕ MidSub ⊕ Unit`. -/
@[expose] def bddCapNodeEquiv (n : ℕ) :
    BDDCapNode n ≃ Unit ⊕
      { p : Fin (n * n) × Finset (Fin n) × Option (Fin n) //
        0 < p.1.val ∧ (p.2.1.card = p.1.val / n ∨ p.2.1.card = p.1.val / n + 1) ∧
          match p.2.2 with | none => p.2.1 = ∅ | some j => j ∈ p.2.1 } ⊕ Unit where
  toFun
    | .root => Sum.inl ()
    | .mid l hl S last hcard hlast => Sum.inr (Sum.inl ⟨(l, S, last), hl, hcard, hlast⟩)
    | .terminal => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl ⟨(l, S, last), hl, hcard, hlast⟩) => .mid l hl S last hcard hlast
    | Sum.inr (Sum.inr ()) => .terminal
  left_inv u := by cases u <;> rfl
  right_inv x := by rcases x with _ | ⟨⟨⟨_, _, _⟩, _⟩⟩ | _ <;> rfl

/-- Decidable equality on `BDDCapNode n`. -/
instance instDecidableEqBDDCapNode (n : ℕ) : DecidableEq (BDDCapNode n) :=
  fun a b ↦ match a, b with
  | .root, .root => isTrue rfl
  | .terminal, .terminal => isTrue rfl
  | .mid l₁ _ S₁ o₁ _ _, .mid l₂ _ S₂ o₂ _ _ =>
    if h : l₁ = l₂ ∧ S₁ = S₂ ∧ o₁ = o₂ then isTrue (by rcases h with ⟨rfl, rfl, rfl⟩; rfl)
    else isFalse (fun heq ↦ by cases heq; exact h ⟨rfl, rfl, rfl⟩)
  | .root, .mid _ _ _ _ _ _ | .root, .terminal | .mid _ _ _ _ _ _, .root
  | .mid _ _ _ _ _ _, .terminal | .terminal, .root | .terminal, .mid _ _ _ _ _ _ =>
    isFalse (fun h ↦ nomatch h)

/-- Finite-type structure on `BDDCapNode n` induced by `bddCapNodeEquiv n`. -/
noncomputable instance instFintypeBDDCapNode (n : ℕ) : Fintype (BDDCapNode n) := by
  classical exact Fintype.ofEquiv _ (bddCapNodeEquiv n).symm

/-! ### 2. `BDD-CAP` Node-Count Bound -/

private lemma card_bddCapNode_of_le_one {n : ℕ} (hn : n ≤ 1) :
    Fintype.card (BDDCapNode n) = 2 := by
  classical
  rw [Fintype.card_congr (bddCapNodeEquiv n), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_unit]
  have : IsEmpty { p : Fin (n * n) × Finset (Fin n) × Option (Fin n) //
      0 < p.1.val ∧ (p.2.1.card = p.1.val / n ∨ p.2.1.card = p.1.val / n + 1) ∧
        match p.2.2 with | none => p.2.1 = ∅ | some j => j ∈ p.2.1 } :=
    ⟨fun ⟨p, hp⟩ ↦ by have := p.1.isLt; have := hp.1; nlinarith⟩
  rw [Fintype.card_eq_zero]

/-- For `n = 0`, `BDDCapNode 0` has exactly `2` nodes (`.root` and `.terminal`), showing that the
hypothesis `1 ≤ n` in `card_bddCapNode_le` is sharp (`2 > 2 ^ (0 * 0)`). -/
theorem card_bddCapNode_zero : Fintype.card (BDDCapNode 0) = 2 :=
  card_bddCapNode_of_le_one (by norm_num)

/-- For `n = 1`, `BDDCapNode 1` has `2` nodes (`.root` and `.terminal`), attaining `2 ^ (1 * 1)`. -/
theorem card_bddCapNode_one : Fintype.card (BDDCapNode 1) = 2 :=
  card_bddCapNode_of_le_one (by norm_num)

private def bddCapNodeTwoEncode : BDDCapNode 2 → Fin 4 × Fin 4
  | .root => (0, 0)
  | .terminal => (0, 1)
  | .mid l _ S last _ _ =>
    (l, match last with
        | none => 3
        | some j => ⟨(if S.card = 2 then 2 else 0) + j.val, by have := j.isLt; split_ifs <;> omega⟩)

private lemma bddCapNodeTwoEncode_injective : Function.Injective bddCapNodeTwoEncode := by
  intro u₁ u₂ h
  have hf := congrArg (Fin.val ∘ Prod.fst) h
  cases u₁ <;> cases u₂
  · rfl
  · simp [bddCapNodeTwoEncode] at hf; omega
  · simp [bddCapNodeTwoEncode] at h
  · simp [bddCapNodeTwoEncode] at hf; omega
  · rename_i l₁ hl₁ S₁ o₁ hc₁ hlast₁ l₂ hl₂ S₂ o₂ hc₂ hlast₂
    obtain rfl : l₁ = l₂ := congrArg Prod.fst h
    have ho_eq := congrArg (fun x ↦ x.2.val) h
    cases o₁ with
    | none =>
      cases o₂ with
      | none => dsimp only at hlast₁ hlast₂; subst hlast₁ hlast₂; rfl
      | some j₂ =>
        dsimp only at hlast₁; subst hlast₁; simp only [Finset.card_empty] at hc₁
        simp only [bddCapNodeTwoEncode] at ho_eq; have := j₂.isLt; split_ifs at ho_eq <;> omega
    | some j₁ =>
      cases o₂ with
      | none =>
        dsimp only at hlast₂; subst hlast₂; simp only [Finset.card_empty] at hc₂
        simp only [bddCapNodeTwoEncode] at ho_eq; have := j₁.isLt; split_ifs at ho_eq <;> omega
      | some j₂ =>
        dsimp only at hlast₁ hlast₂; simp only [bddCapNodeTwoEncode] at ho_eq
        have := j₁.isLt; have := j₂.isLt
        obtain rfl : j₁ = j₂ := Fin.ext (by split_ifs at ho_eq <;> omega)
        have hS : S₁ = S₂ := by
          by_cases h2 : S₁.card = 2
          · have h2' : S₂.card = 2 := by split_ifs at ho_eq <;> omega
            rw [Finset.eq_univ_of_card S₁ (by simp [h2]), Finset.eq_univ_of_card S₂ (by simp [h2'])]
          · have h2' : S₂.card ≠ 2 := by split_ifs at ho_eq <;> omega
            have : S₁.card ≤ 2 := by simpa using Finset.card_le_univ S₁
            have : S₂.card ≤ 2 := by simpa using Finset.card_le_univ S₂
            have := Finset.card_pos.mpr ⟨j₁, hlast₁⟩; have := Finset.card_pos.mpr ⟨j₁, hlast₂⟩
            obtain ⟨a₁, ha₁⟩ := Finset.card_eq_one.mp (by omega : S₁.card = 1)
            obtain ⟨a₂, ha₂⟩ := Finset.card_eq_one.mp (by omega : S₂.card = 1)
            rw [ha₁] at hlast₁ ⊢; rw [ha₂] at hlast₂ ⊢
            rw [← Finset.mem_singleton.mp hlast₁, ← Finset.mem_singleton.mp hlast₂]
        subst hS; rfl
  · simp [bddCapNodeTwoEncode] at hf; omega
  · simp [bddCapNodeTwoEncode] at h
  · simp [bddCapNodeTwoEncode] at hf; omega
  · rfl

private def bddCapNodeTuple {n : ℕ} (u : BDDCapNode n) :
    Fin (n * n + 1) × Finset (Fin n) × Option (Fin n) := (u.layerFin, u.jobSet, u.lastJob)

private lemma bddCapNodeTuple_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (bddCapNodeTuple (n := n)) := by
  intro u₁ u₂ h
  simp only [bddCapNodeTuple, Prod.mk.injEq, Fin.ext_iff] at h
  rcases h with ⟨hl, hS, ho⟩
  cases u₁ <;> cases u₂ <;> simp only [BDDCapNode.layerFin, BDDCapNode.layerVal] at hl
  · rfl
  · omega
  · nlinarith
  · omega
  · simp only [BDDCapNode.jobSet] at hS; simp only [BDDCapNode.lastJob] at ho
    have hfin := Fin.ext hl; subst hfin hS ho; rfl
  · rename_i l₁ _ _ _ _ _; exact absurd hl l₁.isLt.ne
  · nlinarith
  · rename_i l₂ _ _ _ _ _; exact absurd hl.symm l₂.isLt.ne
  · rfl

private lemma card_bddCapNode_le_prod {n : ℕ} (hn : 0 < n) :
    Fintype.card (BDDCapNode n) ≤ (n * n + 1) * 2 ^ n * (n + 1) := by
  classical
  simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_option,
    Nat.mul_assoc] using Fintype.card_le_of_injective bddCapNodeTuple (bddCapNodeTuple_injective hn)

private lemma sq_succ_le_two_pow_succ {n : ℕ} (hn : 4 ≤ n) : n * n + 1 ≤ 2 ^ (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc (k + 1) * (k + 1) + 1 ≤ 2 * (k * k + 1) := by nlinarith
      _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 2) := by ring

private lemma succ_le_two_pow_pred {n : ℕ} (hn : 4 ≤ n) : n + 1 ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by
      cases k with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
    calc k + 1 + 1 ≤ 2 * (k + 1) := by omega
      _ ≤ 2 * 2 ^ (k - 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ k := hpow

/-- Upper bound on the total node count of `BDD-CAP`: for every `n ≥ 1`, `BDDCapNode n` has at
most `2 ^ (n * n)` nodes. -/
theorem card_bddCapNode_le (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (BDDCapNode n) ≤ 2 ^ (n * n) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [card_bddCapNode_one]; norm_num
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
  · classical
    simpa using Fintype.card_le_of_injective bddCapNodeTwoEncode bddCapNodeTwoEncode_injective
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4
  · exact (card_bddCapNode_le_prod (by norm_num)).trans (by norm_num)
  · have hn4' : 4 ≤ n := Nat.succ_le_of_lt hn4
    calc Fintype.card (BDDCapNode n)
        ≤ (n * n + 1) * 2 ^ n * (n + 1) := card_bddCapNode_le_prod (by omega)
      _ ≤ 2 ^ (n + 1) * 2 ^ n * 2 ^ (n - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right (2 ^ n) (sq_succ_le_two_pow_succ hn4'))
            (succ_le_two_pow_pred hn4')
      _ = 2 ^ (3 * n) := by
          rw [← Nat.pow_add, ← Nat.pow_add, show (n + 1) + n + (n - 1) = 3 * n by omega]
      _ ≤ 2 ^ (n * n) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-! ### 3. `BDD-CAP` Arcs, Diagram Instance, and Arc Costs -/

/-- Arc type of `BDD-CAP`: assignment arc (`val = true`), stop arc to terminal (`val = false`,
non-assignment), or uncapacitated skip arc (`val = false`). -/
inductive BDDCapArc (n : ℕ) where
  /-- Assignment-capacitated arc assigning job `src.layerVal % n` at position `src.layerVal / n`. -/
  | assignStep (src : BDDCapNode n) (hsrc : src.layerVal < n * n)
      (hpos : src.jobSet.card = src.layerVal / n)
      (hj : ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩ ∉ src.jobSet)
  /-- Non-assignment-capacitated stop arc jumping directly to `.terminal` at the end of a
  position block when no job was assigned to that position. -/
  | stopArc (src : BDDCapNode n) (hsrc : src.layerVal < n * n)
      (hpos : src.jobSet.card = src.layerVal / n) (hlast : src.layerVal % n + 1 = n)
  /-- Uncapacitated skip arc advancing by one layer without changing `(jobSet, lastJob)`. -/
  | skipArc (src : BDDCapNode n) (hsrc : src.layerVal < n * n)
      (hskip : src.jobSet.card = src.layerVal / n + 1 ∨
        (src.jobSet.card = src.layerVal / n ∧ src.layerVal % n + 1 < n))

/-- Source node of a `BDDCapArc`. -/
@[expose] def BDDCapArc.src {n : ℕ} : BDDCapArc n → BDDCapNode n
  | .assignStep src _ _ _ | .stopArc src _ _ _ | .skipArc src _ _ => src

/-- `true` iff `a` is an assignment-capacitated arc. -/
@[expose] def BDDCapArc.isAssign {n : ℕ} : BDDCapArc n → Bool
  | .assignStep _ _ _ _ => true
  | _ => false

/-- `true` iff `a` is a non-assignment-capacitated arc. -/
@[expose] def BDDCapArc.isNonAssign {n : ℕ} : BDDCapArc n → Bool
  | .stopArc _ _ _ _ => true
  | _ => false

/-- Job-set cardinality invariant preserved by an assignment step in `BDD-CAP`. -/
lemma bddCap_assign_hcard {n : ℕ} {src : BDDCapNode n} (hsrc : src.layerVal < n * n)
    (hpos : src.jobSet.card = src.layerVal / n)
    (hj : ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩ ∉ src.jobSet) :
    (insert ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩ src.jobSet).card =
        (src.layerVal + 1) / n ∨
      (insert ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩ src.jobSet).card =
        (src.layerVal + 1) / n + 1 := by
  have hn : 0 < n := bddCap_pos_of_lt_mul hsrc
  rw [Finset.card_insert_of_notMem hj, hpos]
  rcases Nat.lt_or_eq_of_le (Nat.mod_lt src.layerVal hn) with hlt | heq
  · right; rw [div_succ_of_mod_lt (by omega)]
  · left; rw [div_succ_of_mod_succ_eq hn (by omega)]

/-- Job-set cardinality invariant preserved by an uncapacitated skip step in `BDD-CAP`. -/
lemma bddCap_skip_hcard {n : ℕ} {src : BDDCapNode n} (hsrc : src.layerVal < n * n)
    (hskip : src.jobSet.card = src.layerVal / n + 1 ∨
      (src.jobSet.card = src.layerVal / n ∧ src.layerVal % n + 1 < n)) :
    src.jobSet.card = (src.layerVal + 1) / n ∨ src.jobSet.card = (src.layerVal + 1) / n + 1 := by
  have hn : 0 < n := bddCap_pos_of_lt_mul hsrc
  rcases hskip with h1 | ⟨h0, hlt⟩
  · rcases Nat.lt_or_eq_of_le (Nat.mod_lt src.layerVal hn) with hm | heq
    · right; rw [div_succ_of_mod_lt (by omega), h1]
    · left; rw [div_succ_of_mod_succ_eq hn (by omega), h1]
  · left; rw [div_succ_of_mod_lt hlt, h0]

/-- Target node of a `BDDCapArc`. -/
@[expose] def BDDCapArc.target {n : ℕ} : BDDCapArc n → BDDCapNode n
  | .assignStep src hsrc hpos hj =>
    if h : src.layerVal + 1 < n * n then
      let j : Fin n := ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩
      .mid ⟨src.layerVal + 1, h⟩ (Nat.succ_pos _) (insert j src.jobSet) (some j)
        (bddCap_assign_hcard hsrc hpos hj) (Finset.mem_insert_self j _)
    else .terminal
  | .stopArc _ _ _ _ => .terminal
  | .skipArc src hsrc hskip =>
    if h : src.layerVal + 1 < n * n then
      .mid ⟨src.layerVal + 1, h⟩ (Nat.succ_pos _) src.jobSet src.lastJob
        (bddCap_skip_hcard hsrc hskip) (src.lastJob_spec_of_lt hsrc)
    else .terminal

private lemma BDDCapArc.target_assignStep_of_lt {n : ℕ} {src : BDDCapNode n}
    (hsrc : src.layerVal < n * n) (hpos : src.jobSet.card = src.layerVal / n)
    (hj : ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩ ∉ src.jobSet)
    (hlt : src.layerVal + 1 < n * n) :
    (BDDCapArc.assignStep src hsrc hpos hj).target =
      .mid ⟨src.layerVal + 1, hlt⟩ (Nat.succ_pos _)
        (insert ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩ src.jobSet)
        (some ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩)
        (bddCap_assign_hcard hsrc hpos hj) (Finset.mem_insert_self _ _) := by
  dsimp [BDDCapArc.target]; split_ifs; rfl

private lemma BDDCapArc.target_assignStep_of_not_lt {n : ℕ} {src : BDDCapNode n}
    (hsrc : src.layerVal < n * n) (hpos : src.jobSet.card = src.layerVal / n)
    (hj : ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩ ∉ src.jobSet)
    (hlt : ¬ src.layerVal + 1 < n * n) :
    (BDDCapArc.assignStep src hsrc hpos hj).target = .terminal := by
  dsimp [BDDCapArc.target]; split_ifs; rfl

private lemma BDDCapArc.target_skipArc_of_lt {n : ℕ} {src : BDDCapNode n}
    (hsrc : src.layerVal < n * n)
    (hskip : src.jobSet.card = src.layerVal / n + 1 ∨
      (src.jobSet.card = src.layerVal / n ∧ src.layerVal % n + 1 < n))
    (hlt : src.layerVal + 1 < n * n) :
    (BDDCapArc.skipArc src hsrc hskip).target =
      .mid ⟨src.layerVal + 1, hlt⟩ (Nat.succ_pos _) src.jobSet src.lastJob
        (bddCap_skip_hcard hsrc hskip) (src.lastJob_spec_of_lt hsrc) := by
  dsimp [BDDCapArc.target]; split_ifs; rfl

private lemma BDDCapArc.target_skipArc_of_not_lt {n : ℕ} {src : BDDCapNode n}
    (hsrc : src.layerVal < n * n)
    (hskip : src.jobSet.card = src.layerVal / n + 1 ∨
      (src.jobSet.card = src.layerVal / n ∧ src.layerVal % n + 1 < n))
    (hlt : ¬ src.layerVal + 1 < n * n) :
    (BDDCapArc.skipArc src hsrc hskip).target = .terminal := by
  dsimp [BDDCapArc.target]; split_ifs; rfl

private lemma BDDCapArc.target_layerVal_eq_succ_of_ne_stop {n : ℕ} (a : BDDCapArc n)
    (ha : a.isNonAssign = false) : a.target.layerVal = a.src.layerVal + 1 := by
  cases a with
  | assignStep src hsrc hpos hj =>
    by_cases hlt : src.layerVal + 1 < n * n
    · rw [BDDCapArc.target_assignStep_of_lt hsrc hpos hj hlt]; rfl
    · rw [BDDCapArc.target_assignStep_of_not_lt hsrc hpos hj hlt]
      change n * n = src.layerVal + 1; omega
  | stopArc _ _ _ _ => simp [BDDCapArc.isNonAssign] at ha
  | skipArc src hsrc hskip =>
    by_cases hlt : src.layerVal + 1 < n * n
    · rw [BDDCapArc.target_skipArc_of_lt hsrc hskip hlt]; rfl
    · rw [BDDCapArc.target_skipArc_of_not_lt hsrc hskip hlt]
      change n * n = src.layerVal + 1; omega

/-- Binary decision value `val(a) ∈ {false, true}` on a `BDDCapArc`. -/
@[expose] def BDDCapArc.val {n : ℕ} : BDDCapArc n → Bool
  | .assignStep _ _ _ _ => true
  | .stopArc _ _ _ _ | .skipArc _ _ _ => false

/-- Master job requirement set for a `BDDCapArc`. -/
@[expose] def BDDCapArc.reqSet {n : ℕ} : BDDCapArc n → Finset (Fin n)
  | .assignStep src hsrc _ _ => {⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩}
  | .stopArc src _ _ _ => Finset.univ \ src.jobSet
  | .skipArc _ _ _ => ∅

/-- Canonical equivalence identifying `BDDCapArc n` with its three constructors over nodes. -/
@[expose] def bddCapArcEquiv (n : ℕ) :
    BDDCapArc n ≃
      { p : { u : BDDCapNode n // u.layerVal < n * n } //
        p.1.jobSet.card = p.1.layerVal / n ∧
          ⟨p.1.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul p.2)⟩ ∉ p.1.jobSet } ⊕
      { p : { u : BDDCapNode n // u.layerVal < n * n } //
        p.1.jobSet.card = p.1.layerVal / n ∧ p.1.layerVal % n + 1 = n } ⊕
      { p : { u : BDDCapNode n // u.layerVal < n * n } //
        p.1.jobSet.card = p.1.layerVal / n + 1 ∨
          (p.1.jobSet.card = p.1.layerVal / n ∧ p.1.layerVal % n + 1 < n) } where
  toFun
    | .assignStep src hsrc hpos hj => Sum.inl ⟨⟨src, hsrc⟩, hpos, hj⟩
    | .stopArc src hsrc hpos hlast => Sum.inr (Sum.inl ⟨⟨src, hsrc⟩, hpos, hlast⟩)
    | .skipArc src hsrc hskip => Sum.inr (Sum.inr ⟨⟨src, hsrc⟩, hskip⟩)
  invFun
    | Sum.inl ⟨⟨src, hsrc⟩, hpos, hj⟩ => .assignStep src hsrc hpos hj
    | Sum.inr (Sum.inl ⟨⟨src, hsrc⟩, hpos, hlast⟩) => .stopArc src hsrc hpos hlast
    | Sum.inr (Sum.inr ⟨⟨src, hsrc⟩, hskip⟩) => .skipArc src hsrc hskip
  left_inv a := by cases a <;> rfl
  right_inv x := by rcases x with ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;> rfl

/-- Decidable equality on `BDDCapArc n`. -/
instance instDecidableEqBDDCapArc (n : ℕ) : DecidableEq (BDDCapArc n) :=
  fun a b ↦ match a, b with
  | .assignStep s₁ _ _ _, .assignStep s₂ _ _ _ =>
    if h : s₁ = s₂ then isTrue (by subst h; rfl) else isFalse (fun e ↦ by cases e; exact h rfl)
  | .stopArc s₁ _ _ _, .stopArc s₂ _ _ _ =>
    if h : s₁ = s₂ then isTrue (by subst h; rfl) else isFalse (fun e ↦ by cases e; exact h rfl)
  | .skipArc s₁ _ _, .skipArc s₂ _ _ =>
    if h : s₁ = s₂ then isTrue (by subst h; rfl) else isFalse (fun e ↦ by cases e; exact h rfl)
  | .assignStep _ _ _ _, .stopArc _ _ _ _ | .assignStep _ _ _ _, .skipArc _ _ _
  | .stopArc _ _ _ _, .assignStep _ _ _ _ | .stopArc _ _ _ _, .skipArc _ _ _
  | .skipArc _ _ _, .assignStep _ _ _ _ | .skipArc _ _ _, .stopArc _ _ _ _ =>
    isFalse (fun e ↦ nomatch e)

/-- Finite-type structure on `BDDCapArc n` induced by `bddCapArcEquiv n`. -/
noncomputable instance instFintypeBDDCapArc (n : ℕ) : Fintype (BDDCapArc n) := by
  classical exact Fintype.ofEquiv _ (bddCapArcEquiv n).symm

/-- The capacitated binary decision diagram (`BDD-CAP`) for `n` jobs in position-major order. -/
@[expose] noncomputable def bddCapDD (n : ℕ) :
    SchedulingCapDD (BDDCapNode n) (BDDCapArc n) Bool (Fin n) (n * n) where
  layer := BDDCapNode.layerFin
  root := .root
  terminal := .terminal
  arcOut := BDDCapArc.src
  arcIn := BDDCapArc.target
  arcVal := BDDCapArc.val
  assignArcs := Finset.univ.filter (fun a ↦ a.isAssign)
  nonAssignArcs := Finset.univ.filter (fun a ↦ a.isNonAssign)
  reqSet := BDDCapArc.reqSet

@[simp, grind =] theorem mem_bddCapDD_assignArcs_iff {n : ℕ} {a : BDDCapArc n} :
    a ∈ (bddCapDD n).assignArcs ↔ a.isAssign = true := by simp [bddCapDD]

@[simp, grind =] theorem mem_bddCapDD_nonAssignArcs_iff {n : ℕ} {a : BDDCapArc n} :
    a ∈ (bddCapDD n).nonAssignArcs ↔ a.isNonAssign = true := by simp [bddCapDD]

/-- Well-formedness of `bddCapDD n` as a scheduling capacitated layered DD whenever `0 < n`. -/
theorem isCapacitatedLayeredDD_bddCapDD {n : ℕ} (hn : 0 < n) :
    IsSchedulingCapLayeredDD (bddCapDD n) where
  pos_layers := Nat.mul_pos hn hn
  layer_root := rfl
  layer_terminal := Fin.ext rfl
  eq_root_of_layer_zero u hu := by
    cases u with
    | root => rfl
    | mid l _ _ _ _ _ => have : l.val = 0 := congrArg Fin.val hu; omega
    | terminal => have : n * n = 0 := congrArg Fin.val hu; nlinarith
  eq_terminal_of_layer_last u hu := by
    cases u with
    | root => have : (0 : ℕ) = n * n := congrArg Fin.val hu; nlinarith
    | mid l _ _ _ _ _ => exact absurd (congrArg Fin.val hu) l.isLt.ne
    | terminal => rfl
  layer_arcOut_lt_arcIn a := by
    cases a with
    | assignStep src hsrc hpos hj =>
      change src.layerVal < (BDDCapArc.assignStep src hsrc hpos hj).target.layerVal
      rw [BDDCapArc.target_layerVal_eq_succ_of_ne_stop _ rfl]; exact Nat.lt_succ_self _
    | stopArc src hsrc _ _ => exact hsrc
    | skipArc src hsrc hskip =>
      change src.layerVal < (BDDCapArc.skipArc src hsrc hskip).target.layerVal
      rw [BDDCapArc.target_layerVal_eq_succ_of_ne_stop _ rfl]; exact Nat.lt_succ_self _
  arc_ext_val {a b} hout hval := by
    dsimp only [bddCapDD, BDDCapArc.src] at hout
    cases a <;> cases b <;> dsimp only at hout <;>
      first | (subst hout; rfl) | exact Bool.noConfusion hval | (subst hout; omega)
  disjoint_assign_nonAssign := by
    rw [Finset.disjoint_left]; intro a ha1 ha0
    rw [mem_bddCapDD_assignArcs_iff] at ha1; rw [mem_bddCapDD_nonAssignArcs_iff] at ha0
    cases a <;> simp_all [BDDCapArc.isAssign, BDDCapArc.isNonAssign]

/-- Typeclass instance registering `bddCapDD n` as a scheduling capacitated layered DD for
`NeZero n`. -/
instance instIsCapacitatedLayeredDDBDDCapDD (n : ℕ) [NeZero n] :
    IsSchedulingCapLayeredDD (bddCapDD n) := isCapacitatedLayeredDD_bddCapDD (NeZero.pos n)

/-- The outgoing-layer partition `outLayerAssignArcs` forms a valid assignment/non-assignment arc
partition for `bddCapDD n` when `NeZero n`. -/
theorem isPathDisjointArcPartition_bddCapDD (n : ℕ) [NeZero n] :
    IsAssignNonAssignPartition (bddCapDD n) (bddCapDD n).outLayerAssignArcs :=
  isAssignNonAssignPartition_outLayerAssignArcs (bddCapDD n) fun a ha ↦ by
    rw [mem_bddCapDD_nonAssignArcs_iff] at ha
    cases a <;> simp_all [BDDCapArc.isNonAssign]; rfl

/-- Repaired arc cost function for `bddCapDD n`: adds return-to-dummy setup `setup j none` on
the last-position assignment (`src.layerVal / n + 1 = n`) and on non-assignment stop arcs;
uncapacitated skip arcs cost `0`. -/
@[expose] def bddCapArcCost {n : ℕ} (exec : Fin n → ℝ) (setup : Fin n → Option (Fin n) → ℝ) :
    BDDCapArc n → ℝ
  | .stopArc src _ _ _ => match src.lastJob with | none => 0 | some prev => setup prev none
  | .assignStep src hsrc _ _ =>
    let j : Fin n := ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩
    (match src.lastJob with | none => 0 | some prev => setup prev (some j)) +
      exec j + (if src.layerVal / n + 1 = n then setup j none else 0)
  | .skipArc _ _ _ => 0

@[simp, grind =] theorem bddCapArcCost_stopArc {n : ℕ} (exec : Fin n → ℝ)
    (setup : Fin n → Option (Fin n) → ℝ) (src : BDDCapNode n) (hsrc : src.layerVal < n * n)
    (hpos : src.jobSet.card = src.layerVal / n) (hlast : src.layerVal % n + 1 = n) :
    bddCapArcCost exec setup (.stopArc src hsrc hpos hlast) =
      match src.lastJob with | none => 0 | some prev => setup prev none := rfl

@[simp, grind =] theorem bddCapArcCost_assignStep {n : ℕ} (exec : Fin n → ℝ)
    (setup : Fin n → Option (Fin n) → ℝ) (src : BDDCapNode n) (hsrc : src.layerVal < n * n)
    (hpos : src.jobSet.card = src.layerVal / n)
    (hj : ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩ ∉ src.jobSet) :
    bddCapArcCost exec setup (.assignStep src hsrc hpos hj) =
      (match src.lastJob with
        | none => 0
        | some prev => setup prev (some ⟨src.layerVal % n,
          Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩)) +
        exec ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩ +
        (if src.layerVal / n + 1 = n then
          setup ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩ none else 0) := rfl

@[simp, grind =] theorem bddCapArcCost_skipArc {n : ℕ} (exec : Fin n → ℝ)
    (setup : Fin n → Option (Fin n) → ℝ) (src : BDDCapNode n) (hsrc : src.layerVal < n * n)
    (hskip : src.jobSet.card = src.layerVal / n + 1 ∨
      (src.jobSet.card = src.layerVal / n ∧ src.layerVal % n + 1 < n)) :
    bddCapArcCost exec setup (.skipArc src hsrc hskip) = 0 := rfl

/-! ### 4. Exact Bijection Between Compatible Paths and Job Sequences -/

/-- Sequence of assigned jobs decoded from a `BDDCapArc` path. -/
@[expose] def bddCapPathToSeq {n : ℕ} : List (BDDCapArc n) → List (Fin n)
  | [] => []
  | .assignStep src hsrc _ _ :: p =>
    ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩ :: bddCapPathToSeq p
  | .stopArc _ _ _ _ :: p | .skipArc _ _ _ :: p => bddCapPathToSeq p

@[simp] theorem bddCapPathToSeq_nil {n : ℕ} : bddCapPathToSeq ([] : List (BDDCapArc n)) = [] := rfl

@[simp] theorem bddCapPathToSeq_cons_assignStep {n : ℕ} (src : BDDCapNode n)
    (hsrc : src.layerVal < n * n) (hpos : src.jobSet.card = src.layerVal / n)
    (hj : ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩ ∉ src.jobSet)
    (p : List (BDDCapArc n)) :
    bddCapPathToSeq (.assignStep src hsrc hpos hj :: p) =
      ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩ :: bddCapPathToSeq p := rfl

@[simp] theorem bddCapPathToSeq_cons_stopArc {n : ℕ} (src : BDDCapNode n)
    (hsrc : src.layerVal < n * n) (hpos : src.jobSet.card = src.layerVal / n)
    (hlast : src.layerVal % n + 1 = n) (p : List (BDDCapArc n)) :
    bddCapPathToSeq (.stopArc src hsrc hpos hlast :: p) = bddCapPathToSeq p := rfl

@[simp] theorem bddCapPathToSeq_cons_skipArc {n : ℕ} (src : BDDCapNode n)
    (hsrc : src.layerVal < n * n)
    (hskip : src.jobSet.card = src.layerVal / n + 1 ∨
      (src.jobSet.card = src.layerVal / n ∧ src.layerVal % n + 1 < n)) (p : List (BDDCapArc n)) :
    bddCapPathToSeq (.skipArc src hsrc hskip :: p) = bddCapPathToSeq p := rfl

private lemma bddCapPath_props_aux {n : ℕ} [NeZero n] (exec : Fin n → ℝ)
    (setup : Fin n → Option (Fin n) → ℝ) (x : Fin n → ℝ) (u : BDDCapNode n)
    (p : List (BDDCapArc n)) (hp : (bddCapDD n).toArcLayeredDD.IsArcPath u .terminal p)
    (hassign : ∀ a ∈ p, a ∈ (bddCapDD n).assignArcs → ∀ q ∈ (bddCapDD n).reqSet a, x q = 1)
    (hnon : ∀ a ∈ p, a ∈ (bddCapDD n).nonAssignArcs → ∀ q ∈ (bddCapDD n).reqSet a, x q = 0) :
    (bddCapPathToSeq p).Nodup ∧ (∀ j ∈ bddCapPathToSeq p, j ∉ u.jobSet ∧ x j = 1) ∧
      (u ≠ .terminal →
        (∀ q ∉ u.jobSet, q ∉ bddCapPathToSeq p → x q = 0) ∧
        pathCost (bddCapArcCost exec setup) p +
          (if u.jobSet.card = n then
            match u.lastJob with | none => 0 | some prev => setup prev none else 0) =
          seqTailOptCost exec setup u.lastJob (bddCapPathToSeq p)) := by
  induction p generalizing u with
  | nil =>
    rw [ArcLayeredDD.isArcPath_nil_iff] at hp; subst hp
    exact ⟨List.nodup_nil, fun _ h ↦ (nomatch h), fun hne ↦ absurd rfl hne⟩
  | cons a q ih =>
    rw [ArcLayeredDD.isArcPath_cons_iff] at hp; rcases hp with ⟨rfl, hq⟩
    have ihq := ih a.target hq (fun b hb ↦ hassign b (List.mem_cons_of_mem _ hb))
      (fun b hb ↦ hnon b (List.mem_cons_of_mem _ hb))
    cases a with
    | assignStep src hsrc hpos hj =>
      dsimp only [bddCapDD, BDDCapArc.src] at *
      let j : Fin n := ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩
      have hxj : x j = 1 := hassign (.assignStep src hsrc hpos hj) List.mem_cons_self
        (mem_bddCapDD_assignArcs_iff.mpr rfl) j (Finset.mem_singleton_self j)
      have hne_n : src.jobSet.card ≠ n := by have := Nat.div_lt_of_lt_mul hsrc; omega
      by_cases hlt : src.layerVal + 1 < n * n
      · have htarg := BDDCapArc.target_assignStep_of_lt hsrc hpos hj hlt
        have htne : (BDDCapArc.assignStep src hsrc hpos hj).target ≠ .terminal := by
          rw [htarg]; intro h; cases h
        have htjob : (BDDCapArc.assignStep src hsrc hpos hj).target.jobSet =
            insert j src.jobSet := by rw [htarg]; rfl
        have htlast : (BDDCapArc.assignStep src hsrc hpos hj).target.lastJob = some j := by
          rw [htarg]; rfl
        obtain ⟨hrem0, hcost_q⟩ := ihq.2.2 htne
        rw [htjob] at hrem0; rw [htjob, htlast, Finset.card_insert_of_notMem hj, hpos] at hcost_q
        refine ⟨?_, ?_, fun _ ↦ ⟨?_, ?_⟩⟩
        · rw [bddCapPathToSeq_cons_assignStep, List.nodup_cons]
          exact ⟨fun hjq ↦ (ihq.2.1 j hjq).1 (htjob ▸ Finset.mem_insert_self _ _), ihq.1⟩
        · intro k hk; rw [bddCapPathToSeq_cons_assignStep, List.mem_cons] at hk
          rcases hk with rfl | hkq
          · exact ⟨hj, hxj⟩
          · exact ⟨fun hmem ↦ (ihq.2.1 k hkq).1 (htjob ▸ Finset.mem_insert_of_mem hmem),
              (ihq.2.1 k hkq).2⟩
        · intro r hr hnr; rw [bddCapPathToSeq_cons_assignStep, List.mem_cons, not_or] at hnr
          exact hrem0 r (fun hr' ↦ (Finset.mem_insert.mp hr').elim hnr.1 hr) hnr.2
        · simp only [bddCapPathToSeq_cons_assignStep, pathCost_cons, bddCapArcCost_assignStep,
            hne_n, ↓reduceIte, add_zero]
          by_cases hfull : src.layerVal / n + 1 = n <;>
            simp only [hfull, ↓reduceIte, add_zero] at hcost_q ⊢ <;>
            cases src.lastJob <;> simp [seqTailOptCost] at hcost_q ⊢ <;> linarith
      · have hqnil : q = [] := by
          rw [BDDCapArc.target_assignStep_of_not_lt hsrc hpos hj hlt] at hq
          exact (bddCapDD n).toArcLayeredDD.isArcPath_self_iff_nil.mp hq
        subst hqnil
        have hdm := div_and_mod_of_succ_eq_mul_self (l := src.layerVal) (NeZero.pos n) (by omega)
        have hfull : src.layerVal / n + 1 = n := by have := NeZero.pos n; omega
        have huniv : insert j src.jobSet = Finset.univ := Finset.eq_univ_of_card _
          (by rw [Finset.card_insert_of_notMem hj, hpos, hfull, Fintype.card_fin])
        refine ⟨by simp, fun k hk ↦ (by simpa using hk : k = j) ▸ ⟨hj, hxj⟩, fun _ ↦ ⟨?_, ?_⟩⟩
        · intro r hr hnr
          simp only [bddCapPathToSeq_cons_assignStep, bddCapPathToSeq_nil,
            List.mem_singleton] at hnr
          exact False.elim ((Finset.mem_insert.mp (huniv.symm ▸ Finset.mem_univ r)).elim hnr hr)
        · simp only [bddCapPathToSeq_cons_assignStep, bddCapPathToSeq_nil, pathCost_singleton,
            bddCapArcCost_assignStep, hne_n, ↓reduceIte, add_zero, hfull]
          cases src.lastJob <;> simp [seqTailOptCost]
    | stopArc src hsrc hpos hlast =>
      dsimp only [bddCapDD, BDDCapArc.src] at *
      obtain rfl : q = [] := (bddCapDD n).toArcLayeredDD.isArcPath_self_iff_nil.mp hq
      have hne_n : src.jobSet.card ≠ n := by have := Nat.div_lt_of_lt_mul hsrc; omega
      refine ⟨by simp, fun _ h ↦ by simp at h, fun _ ↦ ⟨fun r hr _ ↦ ?_, ?_⟩⟩
      · exact hnon (.stopArc src hsrc hpos hlast) List.mem_cons_self
          (mem_bddCapDD_nonAssignArcs_iff.mpr rfl) r
          (by simpa [bddCapDD, BDDCapArc.reqSet] using hr)
      · simp only [bddCapPathToSeq_cons_stopArc, bddCapPathToSeq_nil, pathCost_singleton,
          bddCapArcCost_stopArc, hne_n, ↓reduceIte, add_zero]
        cases src.lastJob <;> simp [seqTailOptCost]
    | skipArc src hsrc hskip =>
      dsimp only [bddCapDD, BDDCapArc.src] at *
      by_cases hlt : src.layerVal + 1 < n * n
      · have htarg := BDDCapArc.target_skipArc_of_lt hsrc hskip hlt
        have htne : (BDDCapArc.skipArc src hsrc hskip).target ≠ .terminal := by
          rw [htarg]; intro h; cases h
        have htjob : (BDDCapArc.skipArc src hsrc hskip).target.jobSet = src.jobSet := by
          rw [htarg]; rfl
        have htlast : (BDDCapArc.skipArc src hsrc hskip).target.lastJob = src.lastJob := by
          rw [htarg]; rfl
        obtain ⟨hrem0, hcost_q⟩ := ihq.2.2 htne
        rw [htjob] at hrem0; rw [htjob, htlast] at hcost_q
        refine ⟨ihq.1, fun j hj ↦ ?_, fun _ ↦ ⟨hrem0, ?_⟩⟩
        · have := ihq.2.1 j hj; rwa [htjob] at this
        · simp only [bddCapPathToSeq_cons_skipArc, pathCost_cons, bddCapArcCost_skipArc, zero_add]
          exact hcost_q
      · have hqnil : q = [] := by
          rw [BDDCapArc.target_skipArc_of_not_lt hsrc hskip hlt] at hq
          exact (bddCapDD n).toArcLayeredDD.isArcPath_self_iff_nil.mp hq
        subst hqnil
        have hdm := div_and_mod_of_succ_eq_mul_self (l := src.layerVal) (NeZero.pos n) (by omega)
        have hcard_n : src.jobSet.card = n := by rcases hskip with h1 | ⟨_, hm⟩ <;> omega
        have huniv : src.jobSet = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [hcard_n, Fintype.card_fin])
        refine ⟨by simp, fun _ h ↦ by simp at h, fun _ ↦ ⟨fun r hr _ ↦
          absurd (huniv.symm ▸ Finset.mem_univ r) hr, ?_⟩⟩
        simp only [bddCapPathToSeq_cons_skipArc, bddCapPathToSeq_nil, pathCost_singleton,
          bddCapArcCost_skipArc, zero_add, hcard_n, ↓reduceIte]
        cases src.lastJob <;> simp [seqTailOptCost]

/-- Every `x`-compatible path in `bddCapDD n` decodes to a duplicate-free sequence of
`{j | x j = 1}` with `pathCost` equal to `seqTime`. -/
theorem bddCap_pathCost_eq_seqTime {n : ℕ} [NeZero n] (exec : Fin n → ℝ)
    (setup : Fin n → Option (Fin n) → ℝ) {x : Fin n → ℝ} {p : List (BDDCapArc n)}
    (hp : (bddCapDD n).IsCapCompatiblePath x p) :
    (bddCapPathToSeq p).Nodup ∧ (∀ j, j ∈ bddCapPathToSeq p ↔ x j = 1) ∧
      pathCost (bddCapArcCost exec setup) p = seqTime exec setup (bddCapPathToSeq p) := by
  obtain ⟨hp1, hp2, hp3⟩ := (SchedulingCapDD.isCapCompatiblePath_iff _).mp hp
  have h := bddCapPath_props_aux exec setup x (bddCapDD n).root p hp1 hp2 hp3
  obtain ⟨hrem0, hcost⟩ := h.2.2 (bddCapDD n).toArcLayeredDD.root_ne_terminal
  have hne : (bddCapDD n).root.jobSet.card ≠ n := by
    simpa [bddCapDD, BDDCapNode.jobSet] using (NeZero.pos n).ne
  simp only [hne, ↓reduceIte, add_zero] at hcost
  refine ⟨h.1, fun j ↦ ⟨fun hj ↦ (h.2.1 j hj).2, fun hxj ↦ ?_⟩, ?_⟩
  · by_contra hnj; have := hrem0 j (by simp [bddCapDD, BDDCapNode.jobSet]) hnj; linarith
  · rw [hcost]; exact seqTailOptCost_none_eq_seqTime exec setup (bddCapPathToSeq p)

private lemma bddCap_cons_skip {n : ℕ} (u : BDDCapNode n) (hu : u.layerVal < n * n)
    (hskip : u.jobSet.card = u.layerVal / n + 1 ∨
      (u.jobSet.card = u.layerVal / n ∧ u.layerVal % n + 1 < n))
    (hlt : u.layerVal + 1 < n * n) {L : List (Fin n)} {q : List (BDDCapArc n)}
    (hq1 : (bddCapDD n).toArcLayeredDD.IsArcPath
      (BDDCapArc.skipArc u hu hskip).target .terminal q)
    (hq2 : bddCapPathToSeq q = L)
    (hq3 : ∀ a ∈ q, a ∈ (bddCapDD n).assignArcs → ∀ r ∈ (bddCapDD n).reqSet a, r ∈ L)
    (hq4 : ∀ a ∈ q, a ∈ (bddCapDD n).nonAssignArcs → ∀ r ∈ (bddCapDD n).reqSet a,
      r ∉ (BDDCapArc.skipArc u hu hskip).target.jobSet ∧ r ∉ L) :
    let a : BDDCapArc n := .skipArc u hu hskip
    (bddCapDD n).toArcLayeredDD.IsArcPath u .terminal (a :: q) ∧
      bddCapPathToSeq (a :: q) = L ∧
      (∀ b ∈ a :: q, b ∈ (bddCapDD n).assignArcs → ∀ r ∈ (bddCapDD n).reqSet b, r ∈ L) ∧
      (∀ b ∈ a :: q, b ∈ (bddCapDD n).nonAssignArcs →
        ∀ r ∈ (bddCapDD n).reqSet b, r ∉ u.jobSet ∧ r ∉ L) := by
  have htarg := BDDCapArc.target_skipArc_of_lt hu hskip hlt
  refine ⟨(ArcLayeredDD.isArcPath_cons_iff _).mpr ⟨rfl, hq1⟩,
    by simpa [bddCapPathToSeq_cons_skipArc] using hq2, ?_, ?_⟩
  · intro b hb; rcases List.mem_cons.mp hb with rfl | hbq
    · intro h; simp [mem_bddCapDD_assignArcs_iff, BDDCapArc.isAssign] at h
    · exact hq3 b hbq
  · intro b hb; rcases List.mem_cons.mp hb with rfl | hbq
    · intro h; simp [mem_bddCapDD_nonAssignArcs_iff, BDDCapArc.isNonAssign] at h
    · intro hnon r hr; have := hq4 b hbq hnon r hr; rw [htarg] at this; exact this

private lemma exists_bddCapPath_of_seq {n : ℕ} [NeZero n] :
    ∀ (m : ℕ) (u : BDDCapNode n), u.layerVal < n * n → n * n - u.layerVal ≤ m →
      ∀ (L : List (Fin n)), L.Nodup → (∀ j ∈ L, j ∉ u.jobSet) →
        u.jobSet.card + L.length ≤ n →
        (∀ k ∈ L.head?, u.jobSet.card = u.layerVal / n → u.layerVal % n ≤ k.val) →
        ∃ p, (bddCapDD n).toArcLayeredDD.IsArcPath u .terminal p ∧
          bddCapPathToSeq p = L ∧
          (∀ a ∈ p, a ∈ (bddCapDD n).assignArcs → ∀ q ∈ (bddCapDD n).reqSet a, q ∈ L) ∧
          (∀ a ∈ p, a ∈ (bddCapDD n).nonAssignArcs →
            ∀ q ∈ (bddCapDD n).reqSet a, q ∉ u.jobSet ∧ q ∉ L) := by
  intro m; induction m with
  | zero => intro u hu hm; exfalso; omega
  | succ m' ih =>
    intro u hu hm L hL hdisj hbound hhead
    have hn : 0 < n := NeZero.pos n
    by_cases hpos : u.jobSet.card = u.layerVal / n
    · cases L with
      | nil =>
        by_cases hlast : u.layerVal % n + 1 = n
        · refine ⟨[.stopArc u hu hpos hlast], ?_, rfl, ?_, ?_⟩
          · simp [ArcLayeredDD.isArcPath_singleton_iff, bddCapDD, BDDCapArc.src,
              BDDCapArc.target]
          · intro a ha ha_ass; simp only [List.mem_singleton] at ha; subst ha
            simp [mem_bddCapDD_assignArcs_iff, BDDCapArc.isAssign] at ha_ass
          · intro a ha _ q hq; simp only [List.mem_singleton] at ha; subst ha
            simp only [bddCapDD, BDDCapArc.reqSet, Finset.mem_sdiff, Finset.mem_univ,
              true_and] at hq
            exact ⟨hq, by simp⟩
        · have hm_lt : u.layerVal % n + 1 < n := by have := Nat.mod_lt u.layerVal hn; omega
          have hlt : u.layerVal + 1 < n * n := lt_mul_of_mod_succ_lt hu hm_lt
          let a : BDDCapArc n := .skipArc u hu (Or.inr ⟨hpos, hm_lt⟩)
          have htarg : a.target = _ := BDDCapArc.target_skipArc_of_lt hu (Or.inr ⟨hpos, hm_lt⟩) hlt
          obtain ⟨q, hq1, hq2, hq3, hq4⟩ := ih a.target (by rw [htarg]; exact hlt)
            (by rw [htarg]; change n * n - (u.layerVal + 1) ≤ m'; omega)
            [] List.nodup_nil (fun _ h ↦ (nomatch h)) (by rw [htarg]; exact hbound)
            (fun _ h ↦ (nomatch h))
          exact ⟨_, bddCap_cons_skip u hu (Or.inr ⟨hpos, hm_lt⟩) hlt hq1 hq2 hq3 hq4⟩
      | cons k ks =>
        by_cases hjk : u.layerVal % n = k.val
        · have hj_eq : (⟨u.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hu)⟩ : Fin n) = k :=
            Fin.ext hjk
          have hj : ⟨u.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hu)⟩ ∉ u.jobSet :=
            hj_eq.symm ▸ hdisj k List.mem_cons_self
          let a : BDDCapArc n := .assignStep u hu hpos hj
          by_cases hlt : u.layerVal + 1 < n * n
          · have htarg := BDDCapArc.target_assignStep_of_lt hu hpos hj hlt
            have hlay : a.target.layerVal = u.layerVal + 1 := by rw [htarg]; rfl
            obtain ⟨q, hq1, hq2, hq3, hq4⟩ := ih a.target (by rw [htarg]; exact hlt)
              (by rw [hlay]; omega) ks (List.nodup_cons.mp hL).2
              (fun r hr hmem ↦ by
                rw [htarg] at hmem
                rcases Finset.mem_insert.mp hmem with rfl | hmem'
                · exact (List.nodup_cons.mp hL).1 (hj_eq ▸ hr)
                · exact hdisj r (List.mem_cons_of_mem _ hr) hmem')
              (by rw [htarg]; change (insert _ u.jobSet).card + ks.length ≤ n
                  rw [Finset.card_insert_of_notMem hj]; simp [List.length_cons] at hbound; omega)
              (fun k' hk' hcard ↦ by
                by_cases hmlt : u.layerVal % n + 1 < n
                · exfalso; rw [htarg] at hcard
                  change (insert _ u.jobSet).card = (u.layerVal + 1) / n at hcard
                  rw [Finset.card_insert_of_notMem hj, hpos, div_succ_of_mod_lt hmlt] at hcard
                  omega
                · rw [hlay, mod_succ_of_mod_succ_eq (by have := Nat.mod_lt u.layerVal hn; omega)]
                  exact Nat.zero_le _)
            refine ⟨a :: q, (ArcLayeredDD.isArcPath_cons_iff _).mpr ⟨rfl, hq1⟩,
              by simpa [a, bddCapPathToSeq_cons_assignStep, hj_eq] using hq2, ?_, ?_⟩
            · intro b hb hb_ass r hr; rcases List.mem_cons.mp hb with rfl | hbq
              · simp only [a, bddCapDD, BDDCapArc.reqSet, Finset.mem_singleton] at hr
                rw [hr, hj_eq]; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hq3 b hbq hb_ass r hr)
            · intro b hb hb_non r hr; rcases List.mem_cons.mp hb with rfl | hbq
              · simp [a, mem_bddCapDD_nonAssignArcs_iff, BDDCapArc.isNonAssign] at hb_non
              · obtain ⟨hr1, hr2⟩ := hq4 b hbq hb_non r hr
                rw [htarg] at hr1; change r ∉ insert _ u.jobSet at hr1
                refine ⟨fun hm ↦ hr1 (Finset.mem_insert_of_mem hm), fun hm ↦ ?_⟩
                rcases List.mem_cons.mp hm with rfl | hm'
                · exact hr1 (hj_eq ▸ Finset.mem_insert_self _ _)
                · exact hr2 hm'
          · have hdm := div_and_mod_of_succ_eq_mul_self (l := u.layerVal) hn (by omega)
            obtain rfl : ks = [] := by
              cases ks with | nil => rfl | cons _ _ => simp [List.length_cons] at hbound; omega
            refine ⟨[a], ?_, by simp [a, bddCapPathToSeq_cons_assignStep, hj_eq], ?_, ?_⟩
            · simp [ArcLayeredDD.isArcPath_singleton_iff, bddCapDD, a, BDDCapArc.src,
                BDDCapArc.target_assignStep_of_not_lt hu hpos hj hlt]
            · intro b hb _ r hr; simp only [List.mem_singleton] at hb; subst hb
              simp only [a, bddCapDD, BDDCapArc.reqSet, Finset.mem_singleton] at hr
              rw [hr, hj_eq]; exact List.mem_cons_self
            · intro b hb hb_non; simp only [List.mem_singleton] at hb; subst hb
              simp [a, mem_bddCapDD_nonAssignArcs_iff, BDDCapArc.isNonAssign] at hb_non
        · have hm_lt : u.layerVal % n + 1 < n := by have := hhead k rfl hpos; have := k.isLt; omega
          have hlt : u.layerVal + 1 < n * n := lt_mul_of_mod_succ_lt hu hm_lt
          let a : BDDCapArc n := .skipArc u hu (Or.inr ⟨hpos, hm_lt⟩)
          have htarg : a.target = _ := BDDCapArc.target_skipArc_of_lt hu (Or.inr ⟨hpos, hm_lt⟩) hlt
          have hlay : a.target.layerVal = u.layerVal + 1 := by rw [htarg]; rfl
          obtain ⟨q, hq1, hq2, hq3, hq4⟩ := ih a.target (by rw [htarg]; exact hlt)
            (by rw [hlay]; omega) (k :: ks) hL
            (fun r hr hmem ↦ by rw [htarg] at hmem; exact hdisj r hr hmem)
            (by rw [htarg]; exact hbound)
            (fun k' hk' _ ↦ by
              have := hhead k rfl hpos
              simp only [List.head?_cons, Option.mem_some_iff] at hk'; subst hk'
              rw [hlay, mod_succ_of_mod_lt hm_lt]; omega)
          exact ⟨_, bddCap_cons_skip u hu (Or.inr ⟨hpos, hm_lt⟩) hlt hq1 hq2 hq3 hq4⟩
    · have hcard1 : u.jobSet.card = u.layerVal / n + 1 := (u.jobSet_card_of_lt hu).resolve_left hpos
      by_cases hlt : u.layerVal + 1 < n * n
      · let a : BDDCapArc n := .skipArc u hu (Or.inl hcard1)
        have htarg : a.target = _ := BDDCapArc.target_skipArc_of_lt hu (Or.inl hcard1) hlt
        have hlay : a.target.layerVal = u.layerVal + 1 := by rw [htarg]; rfl
        obtain ⟨q, hq1, hq2, hq3, hq4⟩ := ih a.target (by rw [htarg]; exact hlt)
          (by rw [hlay]; omega) L hL
          (fun r hr hmem ↦ by rw [htarg] at hmem; exact hdisj r hr hmem)
          (by rw [htarg]; exact hbound)
          (fun k' hk' hcard ↦ by
            by_cases hmlt : u.layerVal % n + 1 < n
            · exfalso; rw [htarg] at hcard; change u.jobSet.card = (u.layerVal + 1) / n at hcard
              rw [div_succ_of_mod_lt hmlt] at hcard; omega
            · rw [hlay, mod_succ_of_mod_succ_eq (by have := Nat.mod_lt u.layerVal hn; omega)]
              exact Nat.zero_le _)
        exact ⟨_, bddCap_cons_skip u hu (Or.inl hcard1) hlt hq1 hq2 hq3 hq4⟩
      · have hdm := div_and_mod_of_succ_eq_mul_self (l := u.layerVal) hn (by omega)
        obtain rfl : L = [] := by
          cases L with | nil => rfl | cons _ _ => simp [List.length_cons] at hbound; omega
        refine ⟨[.skipArc u hu (Or.inl hcard1)], ?_,
          by simp [bddCapPathToSeq_cons_skipArc], ?_, ?_⟩
        · simp [ArcLayeredDD.isArcPath_singleton_iff, bddCapDD, BDDCapArc.src,
            BDDCapArc.target_skipArc_of_not_lt hu (Or.inl hcard1) hlt]
        · intro b hb ha_ass; simp only [List.mem_singleton] at hb; subst hb
          simp [mem_bddCapDD_assignArcs_iff, BDDCapArc.isAssign] at ha_ass
        · intro b hb ha_non; simp only [List.mem_singleton] at hb; subst hb
          simp [mem_bddCapDD_nonAssignArcs_iff, BDDCapArc.isNonAssign] at ha_non

/-- Canonical `bddCapDD n` path realizing duplicate-free job sequence `L`. -/
noncomputable def seqToBDDCapPath {n : ℕ} [NeZero n] (L : List (Fin n)) (hL : L.Nodup) :
    List (BDDCapArc n) :=
  Classical.choose <|
    exists_bddCapPath_of_seq (n * n) .root (Nat.mul_pos (NeZero.pos n) (NeZero.pos n)) (by simp)
      L hL (fun _ _ h ↦ by simp [BDDCapNode.jobSet] at h)
      (by simpa [BDDCapNode.jobSet] using nodup_length_le_card hL)
      (fun _ _ _ ↦ by simp [BDDCapNode.layerVal])

/-- Every duplicate-free list `L` of `{j | x j = 1}` (when `x` is binary) produces an
`x`-compatible path `seqToBDDCapPath L hL` in `bddCapDD n` decoding back to `L`. -/
theorem isCapCompatiblePath_seqToBDDCapPath {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : IsBinaryVec x) {L : List (Fin n)} (hL : L.Nodup) (hmem : ∀ j, j ∈ L ↔ x j = 1) :
    (bddCapDD n).IsCapCompatiblePath x (seqToBDDCapPath L hL) ∧
      bddCapPathToSeq (seqToBDDCapPath L hL) = L := by
  have hspec := Classical.choose_spec <|
    exists_bddCapPath_of_seq (n * n) .root (Nat.mul_pos (NeZero.pos n) (NeZero.pos n)) (by simp)
      L hL (fun _ _ h ↦ by simp [BDDCapNode.jobSet] at h)
      (by simpa [BDDCapNode.jobSet] using nodup_length_le_card hL)
      (fun _ _ _ ↦ by simp [BDDCapNode.layerVal])
  refine ⟨(SchedulingCapDD.isCapCompatiblePath_iff _).mpr
      ⟨hspec.1, fun a ha ha_ass q hq ↦ (hmem q).mp (hspec.2.2.1 a ha ha_ass q hq),
        fun a ha ha_non q hq ↦ ?_⟩,
    hspec.2.1⟩
  exact (isBinaryVec_iff.mp hx q).eq_zero_of_ne_one
    fun h1 ↦ (hspec.2.2.2 a ha ha_non q hq).2 ((hmem q).mpr h1)

private lemma bddCap_head_ge_mod {n : ℕ} [NeZero n] :
    ∀ {u : BDDCapNode n} {p : List (BDDCapArc n)} {k : Fin n} {ks : List (Fin n)},
      (bddCapDD n).toArcLayeredDD.IsArcPath u .terminal p →
      u ≠ .terminal → u.jobSet.card = u.layerVal / n →
      bddCapPathToSeq p = k :: ks → u.layerVal % n ≤ k.val := by
  intro u p k ks hp hu hpos hseq
  induction p generalizing u with
  | nil => rw [ArcLayeredDD.isArcPath_nil_iff] at hp; exact absurd hp hu
  | cons a q ih =>
    rw [ArcLayeredDD.isArcPath_cons_iff] at hp
    rcases hp with ⟨rfl, hq⟩
    cases a with
    | assignStep src hsrc _ _ =>
      dsimp only [bddCapDD, BDDCapArc.src] at *
      simp only [bddCapPathToSeq_cons_assignStep, List.cons.injEq] at hseq; rw [← hseq.1]
    | stopArc _ _ _ _ =>
      obtain rfl : q = [] := (bddCapDD n).toArcLayeredDD.isArcPath_self_iff_nil.mp hq
      simp at hseq
    | skipArc src hsrc hskip =>
      dsimp only [bddCapDD, BDDCapArc.src] at *
      have hm_lt : src.layerVal % n + 1 < n := by rcases hskip with _ | ⟨_, h⟩ <;> [omega; exact h]
      have hlt : src.layerVal + 1 < n * n := lt_mul_of_mod_succ_lt hsrc hm_lt
      have htarg := BDDCapArc.target_skipArc_of_lt hsrc hskip hlt
      have htne : (BDDCapArc.skipArc src hsrc hskip).target ≠ .terminal := by
        rw [htarg]; intro h; cases h
      have hlay : (BDDCapArc.skipArc src hsrc hskip).target.layerVal = src.layerVal + 1 := by
        rw [htarg]; rfl
      have htpos : (BDDCapArc.skipArc src hsrc hskip).target.jobSet.card =
          (BDDCapArc.skipArc src hsrc hskip).target.layerVal / n := by
        rw [htarg]; change src.jobSet.card = (src.layerVal + 1) / n
        rw [div_succ_of_mod_lt hm_lt]; exact hpos
      have ihq := ih hq htne htpos (by simpa [bddCapPathToSeq_cons_skipArc] using hseq)
      rw [hlay, mod_succ_of_mod_lt hm_lt] at ihq; omega

private lemma bddCap_skip_ne_assign {n : ℕ} [NeZero n] {src : BDDCapNode n}
    (hsrc₁ : src.layerVal < n * n) (hpos : src.jobSet.card = src.layerVal / n)
    (hskip : src.jobSet.card = src.layerVal / n + 1 ∨
      (src.jobSet.card = src.layerVal / n ∧ src.layerVal % n + 1 < n))
    {q₁ q₂ : List (BDDCapArc n)}
    (hq₁ : (bddCapDD n).toArcLayeredDD.IsArcPath
      (BDDCapArc.skipArc src hsrc₁ hskip).target .terminal q₁)
    (hseq : bddCapPathToSeq q₁ =
      ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc₁)⟩ :: bddCapPathToSeq q₂) :
    False := by
  have hm_lt : src.layerVal % n + 1 < n := by rcases hskip with _ | ⟨_, h⟩ <;> [omega; exact h]
  have hlt : src.layerVal + 1 < n * n := lt_mul_of_mod_succ_lt hsrc₁ hm_lt
  have htarg := BDDCapArc.target_skipArc_of_lt hsrc₁ hskip hlt
  have htne : (BDDCapArc.skipArc src hsrc₁ hskip).target ≠ .terminal := by
    rw [htarg]; intro h; cases h
  have htpos : (BDDCapArc.skipArc src hsrc₁ hskip).target.jobSet.card =
      (BDDCapArc.skipArc src hsrc₁ hskip).target.layerVal / n := by
    rw [htarg]; change src.jobSet.card = (src.layerVal + 1) / n
    rw [div_succ_of_mod_lt hm_lt]; exact hpos
  have hge := bddCap_head_ge_mod hq₁ htne htpos hseq
  dsimp only [bddCapDD] at hge
  rw [BDDCapArc.target_layerVal_eq_succ_of_ne_stop _ rfl] at hge
  dsimp only [BDDCapArc.src] at hge; rw [mod_succ_of_mod_lt hm_lt] at hge; omega

private lemma bddCapPath_unique_of_seq {n : ℕ} [NeZero n] :
    ∀ {u : BDDCapNode n} {p₁ p₂ : List (BDDCapArc n)},
      (bddCapDD n).toArcLayeredDD.IsArcPath u .terminal p₁ →
      (bddCapDD n).toArcLayeredDD.IsArcPath u .terminal p₂ →
      bddCapPathToSeq p₁ = bddCapPathToSeq p₂ → p₁ = p₂ := by
  intro u p₁ p₂ hp₁ hp₂ hseq
  induction p₁ generalizing u p₂ with
  | nil =>
    rw [ArcLayeredDD.isArcPath_nil_iff] at hp₁; subst hp₁
    exact ((bddCapDD n).toArcLayeredDD.isArcPath_self_iff_nil.mp hp₂).symm
  | cons a₁ q₁ ih =>
    rw [ArcLayeredDD.isArcPath_cons_iff] at hp₁; rcases hp₁ with ⟨rfl, hq₁⟩
    cases p₂ with
    | nil =>
      rw [ArcLayeredDD.isArcPath_nil_iff] at hp₂
      exact absurd hp₂ ((bddCapDD n).toArcLayeredDD.arcOut_ne_terminal a₁)
    | cons a₂ q₂ =>
      rw [ArcLayeredDD.isArcPath_cons_iff] at hp₂; rcases hp₂ with ⟨hout, hq₂⟩
      dsimp only [bddCapDD, BDDCapArc.src] at hout
      have ha : a₁ = a₂ := by
        cases a₁ with
        | assignStep src₁ hsrc₁ hpos₁ hj₁ =>
          cases a₂ with
          | assignStep _ _ _ _ => dsimp at hout; subst hout; rfl
          | stopArc _ _ _ _ =>
            obtain rfl := (bddCapDD n).toArcLayeredDD.isArcPath_self_iff_nil.mp hq₂; simp at hseq
          | skipArc src₂ hsrc₂ hskip₂ =>
            dsimp at hout; subst hout
            exact (bddCap_skip_ne_assign hsrc₂ hpos₁ hskip₂ hq₂ (by simpa using hseq.symm)).elim
        | stopArc _ _ _ _ =>
          cases a₂ with
          | assignStep _ _ _ _ =>
            obtain rfl := (bddCapDD n).toArcLayeredDD.isArcPath_self_iff_nil.mp hq₁; simp at hseq
          | stopArc _ _ _ _ => dsimp at hout; subst hout; rfl
          | skipArc _ _ _ => dsimp at hout; subst hout; omega
        | skipArc src₁ hsrc₁ hskip₁ =>
          cases a₂ with
          | assignStep _ _ hpos₂ _ =>
            dsimp at hout; subst hout
            exact False.elim (bddCap_skip_ne_assign hsrc₁ hpos₂ hskip₁ hq₁ (by simpa using hseq))
          | stopArc _ _ _ _ => dsimp at hout; subst hout; omega
          | skipArc _ _ _ => dsimp at hout; subst hout; rfl
      subst ha
      exact congrArg (a₁ :: ·) (ih hq₁ hq₂ (by cases a₁ <;> simpa using hseq))

/-- Exact bijection between `x`-compatible paths in `bddCapDD n` and duplicate-free sequences of
`{j | x j = 1}` when `x` is binary. -/
noncomputable def bddCapPathSeqEquiv {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : IsBinaryVec x) :
    { p : List (BDDCapArc n) // (bddCapDD n).IsCapCompatiblePath x p } ≃
      { L : List (Fin n) // L.Nodup ∧ ∀ j, j ∈ L ↔ x j = 1 } where
  toFun p :=
    let hL := bddCap_pathCost_eq_seqTime (fun _ ↦ 0) (fun _ _ ↦ 0) p.2
    ⟨bddCapPathToSeq p.1, hL.1, hL.2.1⟩
  invFun L :=
    ⟨seqToBDDCapPath L.1 L.2.1, (isCapCompatiblePath_seqToBDDCapPath hx L.2.1 L.2.2).1⟩
  left_inv p := Subtype.ext <|
    let hL := bddCap_pathCost_eq_seqTime (fun _ ↦ 0) (fun _ _ ↦ 0) p.2
    let hcomp := isCapCompatiblePath_seqToBDDCapPath hx hL.1 hL.2.1
    bddCapPath_unique_of_seq hcomp.1.isRootTerminalPath p.2.isRootTerminalPath hcomp.2
  right_inv L := Subtype.ext (isCapCompatiblePath_seqToBDDCapPath hx L.2.1 L.2.2).2

/-! ### 5. Literal Arc-Cost Formula and Counterexamples -/

/-- Literal published arc-cost formula for `BDD-CAP`. Even interpreting `val(a) = true` as the
layer job `j_a` on assignment arcs and `val(a) = false` as `none` on non-assignment arcs, it uses
`val(a)` instead of `lastJob (arcOut a)` on non-assignment arcs, swaps `arcIn a = root` /
`arcOut a = terminal`, charges `setupOpt none (some j)` when `lastJob = none` after skipping layer
`0`, and misses `setup j none` when the final assigned job occurs before `(n - 1, n - 1)`. -/
@[expose] def literalBddCapArcCost {n : ℕ} (exec : Fin n → ℝ)
    (setupOpt : Option (Fin n) → Option (Fin n) → ℝ) (a : BDDCapArc n) : ℝ :=
  match a with
  | .stopArc _ _ _ _ => setupOpt none none
  | .assignStep src hsrc _ _ =>
    let j : Fin n := ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩
    if BDDCapArc.target a = .root then exec j
    else if src = .terminal then setupOpt src.lastJob (some j) + exec j + setupOpt (some j) none
    else setupOpt src.lastJob (some j) + exec j
  | .skipArc _ _ _ => 0

/-- Concrete two-job counterexamples demonstrating that `literalBddCapArcCost` diverges from
`seqTime`: on `x = ![0, 1]`, skipping job `0` at layer `0` causes the first assignment at layer `1`
to charge `setupOpt none (some 1)` while the stop arc charges `setupOpt none none` instead of
`setup 1 none`; and on `x = ![1, 1]` via sequence `[1, 0]`, the final job `0` is assigned at
layer `2` whose target is not `.terminal`, omitting the return-to-dummy setup. -/
theorem literalBddCapArcCost_counterexample :
    (let exec : Fin 2 → ℝ := ![1, 1]
     let setup : Fin 2 → Option (Fin 2) → ℝ := fun _ k ↦ match k with | none => 5 | some _ => 1
     let setupOpt : Option (Fin 2) → Option (Fin 2) → ℝ :=
       fun u v ↦ Option.elim u (Option.elim v 0 (fun _ ↦ 7)) (fun j ↦ setup j v)
     (∃ p, (bddCapDD 2).IsCapCompatiblePath ![0, 1] p ∧ bddCapPathToSeq p = [1] ∧
       pathCost (literalBddCapArcCost exec setupOpt) p = 8 ∧ seqTime exec setup [1] = 6) ∧
     (∃ p, (bddCapDD 2).IsCapCompatiblePath ![1, 1] p ∧ bddCapPathToSeq p = [1, 0] ∧
       pathCost (literalBddCapArcCost exec setupOpt) p = 10 ∧ seqTime exec setup [1, 0] = 8)) := by
  dsimp only
  let u₁ : BDDCapNode 2 := .mid ⟨1, by decide⟩ (by decide) ∅ none (by decide) rfl
  let u₂ : BDDCapNode 2 := .mid ⟨2, by decide⟩ (by decide) {1} (some 1) (by decide) (by decide)
  let u₃ : BDDCapNode 2 := .mid ⟨3, by decide⟩ (by decide) {1} (some 1) (by decide) (by decide)
  let v₃ : BDDCapNode 2 := .mid ⟨3, by decide⟩ (by decide) {0, 1} (some 0) (by decide) (by decide)
  let a₀ : BDDCapArc 2 := .skipArc .root (by decide) (Or.inr ⟨by decide, by decide⟩)
  let a₁ : BDDCapArc 2 := .assignStep u₁ (by decide) (by decide) (by decide)
  let a₂ : BDDCapArc 2 := .skipArc u₂ (by decide) (Or.inr ⟨by decide, by decide⟩)
  let a₃ : BDDCapArc 2 := .stopArc u₃ (by decide) (by decide) (by decide)
  let b₂ : BDDCapArc 2 := .assignStep u₂ (by decide) (by decide) (by decide)
  let b₃ : BDDCapArc 2 := .skipArc v₃ (by decide) (Or.inl (by decide))
  have ha₀ : a₀.target = u₁ := by simp [a₀, u₁, BDDCapArc.target]
  have ha₁ : a₁.target = u₂ := by simp [a₁, u₁, u₂, BDDCapArc.target]
  have ha₂ : a₂.target = u₃ := by simp [a₂, u₂, u₃, BDDCapArc.target]
  have hb₂ : b₂.target = v₃ := by
    simp only [b₂, u₂, v₃, BDDCapArc.target, BDDCapNode.layerVal, BDDCapNode.jobSet]
    split_ifs <;> rfl
  refine ⟨⟨[a₀, a₁, a₂, a₃], (SchedulingCapDD.isCapCompatiblePath_iff _).mpr ⟨?_, ?_, ?_⟩,
      by decide, ?_, by simp [seqTime_singleton]; norm_num⟩,
    ⟨[a₀, a₁, b₂, b₃], (SchedulingCapDD.isCapCompatiblePath_iff _).mpr ⟨?_, ?_, ?_⟩,
      by decide, ?_, by simp [seqTime_cons_cons, seqTime_singleton]; norm_num⟩⟩
  · simp only [ArcLayeredDD.isRootTerminalPath_iff, ArcLayeredDD.isArcPath_cons_iff,
      ArcLayeredDD.isArcPath_nil_iff, bddCapDD, ha₀, ha₁, ha₂]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro b hb hb1 q hq
    rw [mem_bddCapDD_assignArcs_iff] at hb1
    rcases by simpa using hb with rfl | rfl | rfl | rfl <;>
      first | (simp [a₀, a₂, a₃, BDDCapArc.isAssign] at hb1; done)
            | (simp only [bddCapDD, a₁, u₁, BDDCapArc.reqSet, Finset.mem_singleton] at hq;
               fin_cases q <;> simp_all)
  · intro b hb hb0 q hq
    rw [mem_bddCapDD_nonAssignArcs_iff] at hb0
    rcases by simpa using hb with rfl | rfl | rfl | rfl <;>
      first | (simp [a₀, a₁, a₂, BDDCapArc.isNonAssign] at hb0; done)
            | (simp only [bddCapDD, a₃, u₃, BDDCapArc.reqSet] at hq; fin_cases q <;> simp_all)
  · simp only [pathCost_cons, pathCost_nil, literalBddCapArcCost, a₀, a₁, a₂, a₃]
    rw [show (BDDCapArc.assignStep u₁ _ _ _).target = u₂ from ha₁]; simp [u₁, u₂]; norm_num
  · simp only [ArcLayeredDD.isRootTerminalPath_iff, ArcLayeredDD.isArcPath_cons_iff,
      ArcLayeredDD.isArcPath_nil_iff, bddCapDD, ha₀, ha₁, hb₂]
    exact ⟨rfl, rfl, rfl, rfl, by simp [b₃, v₃, BDDCapArc.target]⟩
  · intro b hb hb1 q hq
    rw [mem_bddCapDD_assignArcs_iff] at hb1
    rcases by simpa using hb with rfl | rfl | rfl | rfl <;>
      first | (simp [a₀, b₃, BDDCapArc.isAssign] at hb1; done)
            | (simp only [bddCapDD, a₁, b₂, u₁, u₂, BDDCapArc.reqSet, Finset.mem_singleton] at hq;
               fin_cases q <;> simp_all)
  · intro b hb hb0 _ _
    rw [mem_bddCapDD_nonAssignArcs_iff] at hb0
    rcases by simpa using hb with rfl | rfl | rfl | rfl <;>
      simp [a₀, a₁, b₂, b₃, BDDCapArc.isNonAssign] at hb0
  · simp only [pathCost_cons, pathCost_nil, literalBddCapArcCost, a₀, a₁, b₂, b₃]
    rw [show (BDDCapArc.assignStep u₁ _ _ _).target = u₂ from ha₁,
        show (BDDCapArc.assignStep u₂ _ _ _).target = v₃ from hb₂]
    simp [u₁, u₂, v₃]; norm_num

/-! ### 6. Worked Three-Job `BDD-CAP` Example -/

/-- Every uncapacitated arc in `bddCapDD n` (`a ∉ assignArcs` and `a ∉ nonAssignArcs`) is a skip
arc with empty requirement set, and therefore satisfies arc-compatibility for every vector `x`. -/
theorem bddCapDD_uncapacitated_arc_compatible {n : ℕ} (a : BDDCapArc n)
    (h1 : a ∉ (bddCapDD n).assignArcs) (h0 : a ∉ (bddCapDD n).nonAssignArcs) (x : Fin n → ℝ) :
    (bddCapDD n).reqSet a = ∅ ∧
      (a ∈ (bddCapDD n).assignArcs → ∀ q ∈ (bddCapDD n).reqSet a, x q = 1) ∧
      (a ∈ (bddCapDD n).nonAssignArcs → ∀ q ∈ (bddCapDD n).reqSet a, x q = 0) := by
  rw [mem_bddCapDD_assignArcs_iff] at h1; rw [mem_bddCapDD_nonAssignArcs_iff] at h0
  refine ⟨by cases a <;> simp_all [BDDCapArc.isAssign, BDDCapArc.isNonAssign]; rfl,
    fun ha ↦ absurd (mem_bddCapDD_assignArcs_iff.mp ha) h1,
    fun ha ↦ absurd (mem_bddCapDD_nonAssignArcs_iff.mp ha) h0⟩

/-- Three-job `bddCapDD 3` has `9` decision layers (`3 * 3 = 9`). -/
theorem bddCapDD_three_terminal_layerVal :
    ((bddCapDD 3).toArcLayeredDD.layer .terminal).val = 9 := rfl

/-- Central node of the three-job `BDD-CAP` example at layer `5 = 1 * 3 + 2` (second position
`p = 1`, third job `j = 2`, corresponding to `1`-indexed variable `q_{3, 2}`) with state
`({1}, some 1)` (corresponding to `1`-indexed state `({2}, 2)`). -/
@[expose] def exampleBDDCapCentralNode : BDDCapNode 3 :=
  .mid ⟨5, by decide⟩ (by decide) {1} (some 1) (Or.inl (by decide)) (by decide)

/-- Outgoing assignment-capacitated arc (`val = true`, `reqSet = {2}`) from
`exampleBDDCapCentralNode`, assigning job `2` to the second sequence position. -/
@[expose] def exampleBDDCapAssignArc : BDDCapArc 3 :=
  .assignStep exampleBDDCapCentralNode (by decide) (by decide) (by decide)

/-- Outgoing non-assignment-capacitated stop arc (`val = false`, `target = .terminal`,
`reqSet = {0, 2}`) from `exampleBDDCapCentralNode`. -/
@[expose] def exampleBDDCapStopArc : BDDCapArc 3 :=
  .stopArc exampleBDDCapCentralNode (by decide) (by decide) (by decide)

/-- Exactly two arcs leave `exampleBDDCapCentralNode` in `bddCapDD 3`: the assignment arc
`exampleBDDCapAssignArc` and the non-assignment stop arc `exampleBDDCapStopArc`. -/
theorem exampleBDDCapCentralNode_outArcs :
    (bddCapDD 3).toArcLayeredDD.outArcs exampleBDDCapCentralNode =
      {exampleBDDCapAssignArc, exampleBDDCapStopArc} ∧
    ((bddCapDD 3).toArcLayeredDD.outArcs exampleBDDCapCentralNode).card = 2 := by
  have hout : (bddCapDD 3).toArcLayeredDD.outArcs exampleBDDCapCentralNode =
      {exampleBDDCapAssignArc, exampleBDDCapStopArc} := by
    ext a; rw [ArcLayeredDD.mem_outArcs_iff]
    simp only [bddCapDD, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hsrc ↦ ?_, by rintro (rfl | rfl) <;> rfl⟩
    cases a with
    | assignStep src _ _ _ => dsimp only [BDDCapArc.src] at hsrc; subst hsrc; exact Or.inl rfl
    | stopArc src _ _ _ => dsimp only [BDDCapArc.src] at hsrc; subst hsrc; exact Or.inr rfl
    | skipArc src _ hskip =>
      dsimp only [BDDCapArc.src] at hsrc; subst hsrc; simp [exampleBDDCapCentralNode] at hskip
  exact ⟨hout, by rw [hout, Finset.card_pair]; intro h; cases h⟩

/-- Structural properties of `exampleBDDCapAssignArc`: assignment-capacitated (`isAssign = true`),
`val = true`, `reqSet = {2}`, and target state `({1, 2}, some 2)` at layer `6`. -/
theorem exampleBDDCapAssignArc_props :
    exampleBDDCapAssignArc ∈ (bddCapDD 3).assignArcs ∧
      exampleBDDCapAssignArc.isAssign = true ∧
      (bddCapDD 3).arcVal exampleBDDCapAssignArc = true ∧
      (bddCapDD 3).reqSet exampleBDDCapAssignArc = {2} ∧
      exampleBDDCapAssignArc.target.layerVal = 6 ∧
      exampleBDDCapAssignArc.target.jobSet = {1, 2} ∧
      exampleBDDCapAssignArc.target.lastJob = some 2 := by
  refine ⟨by simp [exampleBDDCapAssignArc, BDDCapArc.isAssign], rfl, rfl,
    by ext q; fin_cases q <;> decide, by decide, by ext q; fin_cases q <;> decide, by decide⟩

/-- Structural properties of `exampleBDDCapStopArc`: non-assignment-capacitated
(`isNonAssign = true`), `val = false`, `target = .terminal`, and `reqSet = {0, 2}`. -/
theorem exampleBDDCapStopArc_props :
    exampleBDDCapStopArc ∈ (bddCapDD 3).nonAssignArcs ∧
      exampleBDDCapStopArc.isNonAssign = true ∧
      (bddCapDD 3).arcVal exampleBDDCapStopArc = false ∧
      exampleBDDCapStopArc.target = .terminal ∧
      (bddCapDD 3).reqSet exampleBDDCapStopArc = {0, 2} :=
  ⟨by simp [exampleBDDCapStopArc, BDDCapArc.isNonAssign], rfl, rfl, rfl,
    by ext q; fin_cases q <;> decide⟩

/-- Among binary master vectors `x : Fin 3 → ℝ` with `x 1 = 1` (job `1` already assigned at
`exampleBDDCapCentralNode`), the assignment arc `exampleBDDCapAssignArc` is traversable
(`∀ q ∈ reqSet, x q = 1`) if and only if `x = ![1, 1, 1]` or `x = ![0, 1, 1]`. -/
theorem exampleBDDCapAssignArc_traversable_iff {x : Fin 3 → ℝ}
    (hx : ∀ q, IsBinary (x q)) (hx1 : x 1 = 1) :
    (∀ q ∈ (bddCapDD 3).reqSet exampleBDDCapAssignArc, x q = 1) ↔
      x = ![1, 1, 1] ∨ x = ![0, 1, 1] := by
  rw [exampleBDDCapAssignArc_props.2.2.2.1]; simp only [Finset.mem_singleton, forall_eq]
  refine ⟨fun hx2 ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  rcases hx 0 with hx0 | hx0 <;> [right; left] <;> (ext i; fin_cases i <;> simp [hx0, hx1, hx2])

/-- Among master vectors `x : Fin 3 → ℝ` with `x 1 = 1`, the non-assignment stop arc
`exampleBDDCapStopArc` is traversable (`∀ q ∈ reqSet, x q = 0`) if and only if `x = ![0, 1, 0]`. -/
theorem exampleBDDCapStopArc_traversable_iff {x : Fin 3 → ℝ} (hx1 : x 1 = 1) :
    (∀ q ∈ (bddCapDD 3).reqSet exampleBDDCapStopArc, x q = 0) ↔ x = ![0, 1, 0] := by
  rw [exampleBDDCapStopArc_props.2.2.2.2]
  refine ⟨fun h02 ↦ ?_, by rintro rfl q hq; fin_cases q <;> simp_all⟩
  have hx0 := h02 0 (by decide); have hx2 := h02 2 (by decide)
  ext i; fin_cases i <;> simp [hx0, hx1, hx2]

private lemma jobSet_eq_one_of_isArcPath {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    {u v : BDDCapNode n} {p : List (BDDCapArc n)}
    (hp : (bddCapDD n).toArcLayeredDD.IsArcPath u v p) (hv : v ≠ .terminal)
    (hassign : ∀ a ∈ p, a ∈ (bddCapDD n).assignArcs → ∀ q ∈ (bddCapDD n).reqSet a, x q = 1)
    (hu : ∀ j ∈ u.jobSet, x j = 1) : ∀ j ∈ v.jobSet, x j = 1 := by
  induction p generalizing u with
  | nil => rw [ArcLayeredDD.isArcPath_nil_iff] at hp; subst hp; exact hu
  | cons a q ih =>
    rw [ArcLayeredDD.isArcPath_cons_iff] at hp; rcases hp with ⟨rfl, hq⟩
    have hatne : a.target ≠ .terminal := fun ht ↦ by
      dsimp only [bddCapDD] at hq; rw [ht] at hq
      cases q with
      | nil => rw [ArcLayeredDD.isArcPath_nil_iff] at hq; exact hv hq.symm
      | cons b _ =>
        rw [ArcLayeredDD.isArcPath_cons_iff] at hq
        exact (bddCapDD n).toArcLayeredDD.arcOut_ne_terminal b hq.1
    refine ih hq (fun b hb ↦ hassign b (List.mem_cons_of_mem _ hb)) ?_
    dsimp only [bddCapDD] at *
    cases a with
    | assignStep src hsrc hpos hj =>
      dsimp only [BDDCapArc.src] at hu
      by_cases hlt : src.layerVal + 1 < n * n
      · rw [BDDCapArc.target_assignStep_of_lt hsrc hpos hj hlt]; intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact hassign (.assignStep src hsrc hpos hj) List.mem_cons_self
            (mem_bddCapDD_assignArcs_iff.mpr rfl) _ (Finset.mem_singleton_self _)
        · exact hu k hk'
      · exact absurd (BDDCapArc.target_assignStep_of_not_lt hsrc hpos hj hlt) hatne
    | stopArc _ _ _ _ => exact absurd rfl hatne
    | skipArc src hsrc hskip =>
      dsimp only [BDDCapArc.src] at hu
      by_cases hlt : src.layerVal + 1 < n * n
      · rw [BDDCapArc.target_skipArc_of_lt hsrc hskip hlt]; exact hu
      · exact absurd (BDDCapArc.target_skipArc_of_not_lt hsrc hskip hlt) hatne

private lemma eq_one_of_mem_src_jobSet_of_isCapCompatiblePath {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    {p : List (BDDCapArc n)} (hp : (bddCapDD n).IsCapCompatiblePath x p)
    {a : BDDCapArc n} (ha : a ∈ p) {j : Fin n} (hj : j ∈ a.src.jobSet) : x j = 1 := by
  obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem ha
  obtain ⟨m, hp₁, hp₂⟩ := (ArcLayeredDD.isArcPath_append_iff _).mp
    ((ArcLayeredDD.isRootTerminalPath_iff _).mp hp.isRootTerminalPath)
  rcases (ArcLayeredDD.isArcPath_cons_iff _).mp hp₂ with ⟨rfl, _⟩
  exact jobSet_eq_one_of_isArcPath hp₁ ((bddCapDD n).toArcLayeredDD.arcOut_ne_terminal a)
    (fun _ hb ha1 _ hq ↦ hp.eq_one_of_mem_assignArcs (List.mem_append_left _ hb) ha1 hq)
    (fun _ hk ↦ by simp [bddCapDD] at hk) j hj

private def examplePrefixToCentral : List (BDDCapArc 3) :=
  let u₁ : BDDCapNode 3 := .mid ⟨1, by decide⟩ (by decide) ∅ none (by decide) rfl
  let u₂ : BDDCapNode 3 :=
    .mid ⟨2, by decide⟩ (by decide) {1} (some 1) (Or.inr (by decide)) (by decide)
  let u₃ : BDDCapNode 3 :=
    .mid ⟨3, by decide⟩ (by decide) {1} (some 1) (Or.inl (by decide)) (by decide)
  let u₄ : BDDCapNode 3 :=
    .mid ⟨4, by decide⟩ (by decide) {1} (some 1) (Or.inl (by decide)) (by decide)
  [.skipArc .root (by decide) (Or.inr ⟨by decide, by decide⟩),
   .assignStep u₁ (by decide) (by decide) (by decide),
   .skipArc u₂ (by decide) (Or.inl (by decide)),
   .skipArc u₃ (by decide) (Or.inr ⟨by decide, by decide⟩),
   .skipArc u₄ (by decide) (Or.inr ⟨by decide, by decide⟩)]

private lemma examplePrefixToCentral_spec {x : Fin 3 → ℝ} (hx1 : x 1 = 1) :
    (bddCapDD 3).toArcLayeredDD.IsArcPath .root exampleBDDCapCentralNode
        examplePrefixToCentral ∧
      (∀ a ∈ examplePrefixToCentral,
        a ∈ (bddCapDD 3).assignArcs → ∀ q ∈ (bddCapDD 3).reqSet a, x q = 1) ∧
      (∀ a ∈ examplePrefixToCentral, a ∉ (bddCapDD 3).nonAssignArcs) := by
  refine ⟨by simp [examplePrefixToCentral, exampleBDDCapCentralNode,
    ArcLayeredDD.isArcPath_cons_iff, bddCapDD, BDDCapArc.src, BDDCapArc.target], ?_, ?_⟩
  · intro a ha ha1 q hq
    rw [mem_bddCapDD_assignArcs_iff] at ha1
    rcases by simpa [examplePrefixToCentral] using ha with rfl | rfl | rfl | rfl | rfl <;>
      first | (simp [BDDCapArc.isAssign] at ha1; done)
            | (simp only [bddCapDD, BDDCapArc.reqSet, Finset.mem_singleton] at hq;
               exact (by fin_cases q <;> simp_all : q = 1) ▸ hx1)
  · intro a ha ha0
    rw [mem_bddCapDD_nonAssignArcs_iff] at ha0
    rcases by simpa [examplePrefixToCentral] using ha with rfl | rfl | rfl | rfl | rfl <;>
      simp [BDDCapArc.isNonAssign] at ha0

private lemma exists_exampleAssignArc_path_of_seq {x : Fin 3 → ℝ} (hx1 : x 1 = 1) (hx2 : x 2 = 1)
    (L : List (Fin 3)) (hL : L.Nodup) (hlen : L.length ≤ 1)
    (hdisj : ∀ j ∈ L, j ∉ ({1, 2} : Finset (Fin 3)))
    (hxL1 : ∀ q ∈ L, x q = 1) (hxL0 : ∀ q ∉ ({1, 2} : Finset (Fin 3)), q ∉ L → x q = 0) :
    ∃ p, (bddCapDD 3).IsCapCompatiblePath x p ∧ exampleBDDCapAssignArc ∈ p := by
  have hprops := exampleBDDCapAssignArc_props
  obtain ⟨suf, hsuf1, _, hsuf3, hsuf4⟩ :=
    exists_bddCapPath_of_seq 3 exampleBDDCapAssignArc.target
      (by rw [hprops.2.2.2.2.1]; decide) (by rw [hprops.2.2.2.2.1]) L hL
      (by rw [hprops.2.2.2.2.2.1]; exact hdisj)
      (by rw [hprops.2.2.2.2.2.1]; (have : ({1, 2} : Finset (Fin 3)).card = 2 := by decide); omega)
      (by intro k _ _; rw [hprops.2.2.2.2.1]; exact Nat.zero_le _)
  have hpre := examplePrefixToCentral_spec hx1
  refine ⟨examplePrefixToCentral ++ exampleBDDCapAssignArc :: suf,
    (SchedulingCapDD.isCapCompatiblePath_iff _).mpr ⟨?_, ?_, ?_⟩,
    List.mem_append_right _ List.mem_cons_self⟩
  · rw [ArcLayeredDD.isRootTerminalPath_iff, ArcLayeredDD.isArcPath_append_iff]
    exact ⟨exampleBDDCapCentralNode, hpre.1,
      (ArcLayeredDD.isArcPath_cons_iff _).mpr ⟨rfl, hsuf1⟩⟩
  · intro a ha ha1 q hq; rcases List.mem_append.mp ha with hapre | hasuf
    · exact hpre.2.1 a hapre ha1 q hq
    · rcases List.mem_cons.mp hasuf with rfl | hasuf'
      · rw [hprops.2.2.2.1, Finset.mem_singleton] at hq; exact hq ▸ hx2
      · exact hxL1 q (hsuf3 a hasuf' ha1 q hq)
  · intro a ha ha0 q hq; rcases List.mem_append.mp ha with hapre | hasuf
    · exact absurd ha0 (hpre.2.2 a hapre)
    · rcases List.mem_cons.mp hasuf with rfl | hasuf'
      · rw [mem_bddCapDD_nonAssignArcs_iff] at ha0
        simp [exampleBDDCapAssignArc, BDDCapArc.isNonAssign] at ha0
      · have hnot := hsuf4 a hasuf' ha0 q hq
        rw [hprops.2.2.2.2.2.1] at hnot; exact hxL0 q hnot.1 hnot.2

/-- Global path characterization for `exampleBDDCapAssignArc`: for any binary vector
`x : Fin 3 → ℝ`, `bddCapDD 3` admits an `x`-compatible root-to-terminal path traversing
`exampleBDDCapAssignArc` if and only if `x = ![1, 1, 1]` or `x = ![0, 1, 1]`. -/
theorem exists_capCompatiblePath_mem_exampleBDDCapAssignArc_iff {x : Fin 3 → ℝ}
    (hx : IsBinaryVec x) :
    (∃ p, (bddCapDD 3).IsCapCompatiblePath x p ∧ exampleBDDCapAssignArc ∈ p) ↔
      x = ![1, 1, 1] ∨ x = ![0, 1, 1] := by
  refine ⟨fun ⟨p, hp, ha⟩ ↦ (exampleBDDCapAssignArc_traversable_iff (isBinaryVec_iff.mp hx)
    (eq_one_of_mem_src_jobSet_of_isCapCompatiblePath hp ha (by decide))).mp
      (fun _ hq ↦ hp.eq_one_of_mem_assignArcs ha exampleBDDCapAssignArc_props.1 hq), ?_⟩
  rintro (rfl | rfl)
  · exact exists_exampleAssignArc_path_of_seq (by simp) (by simp) [0] (by decide) (by decide)
      (by decide) (fun q _ ↦ by fin_cases q <;> simp)
      (fun q h12 h0 ↦ by fin_cases q <;> simp_all)
  · exact exists_exampleAssignArc_path_of_seq (by simp) (by simp) [] List.nodup_nil (by decide)
      (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
      (fun q h12 _ ↦ by fin_cases q <;> simp_all)

/-- Global path characterization for `exampleBDDCapStopArc`: for any master vector
`x : Fin 3 → ℝ`, `bddCapDD 3` admits an `x`-compatible root-to-terminal path traversing
`exampleBDDCapStopArc` if and only if `x = ![0, 1, 0]`. -/
theorem exists_capCompatiblePath_mem_exampleBDDCapStopArc_iff {x : Fin 3 → ℝ} :
    (∃ p, (bddCapDD 3).IsCapCompatiblePath x p ∧ exampleBDDCapStopArc ∈ p) ↔
      x = ![0, 1, 0] := by
  refine ⟨fun ⟨p, hp, ha⟩ ↦ (exampleBDDCapStopArc_traversable_iff
    (eq_one_of_mem_src_jobSet_of_isCapCompatiblePath hp ha (by decide))).mp
      (fun _ hq ↦ hp.eq_zero_of_mem_nonAssignArcs ha exampleBDDCapStopArc_props.1 hq), ?_⟩
  rintro rfl
  have hpre := examplePrefixToCentral_spec (x := ![0, 1, 0]) (by simp)
  refine ⟨examplePrefixToCentral ++ [exampleBDDCapStopArc],
    (SchedulingCapDD.isCapCompatiblePath_iff _).mpr ⟨?_, ?_, ?_⟩,
    List.mem_append_right _ List.mem_cons_self⟩
  · rw [ArcLayeredDD.isRootTerminalPath_iff, ArcLayeredDD.isArcPath_append_iff]
    exact ⟨exampleBDDCapCentralNode, hpre.1, by
      simp [ArcLayeredDD.isArcPath_singleton_iff, bddCapDD, exampleBDDCapStopArc,
        BDDCapArc.src, BDDCapArc.target]⟩
  · intro a ha ha1 q hq; rcases List.mem_append.mp ha with hapre | hasuf
    · exact hpre.2.1 a hapre ha1 q hq
    · simp only [List.mem_singleton] at hasuf; subst hasuf
      simp [mem_bddCapDD_assignArcs_iff, exampleBDDCapStopArc, BDDCapArc.isAssign] at ha1
  · intro a ha ha0 q hq; rcases List.mem_append.mp ha with hapre | hasuf
    · exact absurd ha0 (hpre.2.2 a hapre)
    · simp only [List.mem_singleton] at hasuf; subst hasuf
      exact (exampleBDDCapStopArc_traversable_iff (x := ![0, 1, 0]) (by simp)).mpr rfl q hq

end BDDCap

end Papers.arxiv_2504_20889
