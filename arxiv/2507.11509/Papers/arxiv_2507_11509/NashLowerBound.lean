module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.ETRQuadratic
public import Papers.arxiv_2507_11509.NashGadget
public import Papers.arxiv_2507_11509.NashUpperBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `∃ℝ`-Hardness and `∃ℝ`-Completeness of Optimal Nash Equilibria (Proposition 1)

Implements Stage D of the `∃ℝ`-hardness reduction for Proposition 1 (`theo:Nash-ExistRCom`):

* Given a nonempty list `eqs : List BilinEq` with each equation of length at most `6`, we build a
  3-player perfect-recall extensive-form game `bilinGame eqs` with `64 * eqs.length + 1` nodes:
  - Node `0`: uniform chance node picking equation `r ∈ {0, …, R - 1}` with probability `1 / R`.
  - Nodes `1 + r`: Player 2 (Checker) decision node at information set `r` with 3 actions:
    `0` (test `+E_r`), `1` (test `-E_r`), and `2` (opt out for payoff `0`).
  - Nodes `R + 1 + 3 * r + s` (`s ∈ {0, 1}`): uniform chance node over the 6 padded terms of
    equation `r` with probability `1 / 6`.
  - Fixed 5-node block at `termBase R r s t`: Player 0 (if `p? = some α`, else chance `0/1`),
    Player 1 (if `q? = some β`, else chance `0/1`), payoff leaf `[0, 0, ±c]`, and two zero leaves.
  - Objective `objWeights = [0, 0, -1]`, `threshold = 0`.
* Main results:
  - `bilinGameInst_mem_NashThreshold_iff`: `bilinGameInst eqs ∈ NashThreshold` iff `eqs` has a
    solution `(p, q) ∈ [0, 1]^ℕ × [0, 1]^ℕ`.
  - `ETR_polyTimeReducible_NashThreshold`: `ETR ≤_p NashThreshold`.
  - `NashThreshold_existsRealHard`: `PolyTimeHard @ExistsReal encEFGInstance NashThreshold`.
  - `NashThreshold_existsRealComplete`: `PolyTimeComplete @ExistsReal encEFGInstance NashThreshold`
    (Proposition 1, `theo:Nash-ExistRCom`).
-/

public section

namespace Papers.arxiv_2507_11509

open Finset Cslib.Complexity Cslib.Logic.RealArithmetic
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime


private theorem list_getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem list_getD_of_le {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

/-! ### 3. Semantic Equivalence with `NashThreshold` -/

private theorem bilinGame_arity_eq {eqs : List BilinEq} (hR : eqs ≠ [])
    {i : Fin (bilinGame eqs).numPlayers} (I : (bilinGame eqs).InfoSet i) :
    (bilinGame eqs).arity i.1 I.1 = if i.1 = 2 then 3 else 2 := by
  obtain ⟨v, e, hv⟩ := ((bilinGame eqs).mem_infoSetsList_iff i.1 I.1).mp I.2
  have h1 := (bilinGame_playerHistory_decision_nil hR hv).2
  have har := (bilinGame eqs).arity_eq_of_decision (bilinGame_valid hR) hv
  rw [har]
  rcases h1 with ⟨hp, he⟩ | ⟨hp, he⟩ | ⟨hp, he⟩ <;> simp [hp, he]

private theorem bilinGame_arity_zero {eqs : List BilinEq} (hR : eqs ≠ [])
    {α : ℕ} (h : α ∈ (bilinGame eqs).infoSetsList 0) :
    (bilinGame eqs).arity 0 α = 2 := by
  have har := bilinGame_arity_eq hR (i := ⟨0, show 0 < 3 by decide⟩) ⟨α, h⟩
  simpa using har

private theorem bilinGame_arity_one {eqs : List BilinEq} (hR : eqs ≠ [])
    {β : ℕ} (h : β ∈ (bilinGame eqs).infoSetsList 1) :
    (bilinGame eqs).arity 1 β = 2 := by
  have har := bilinGame_arity_eq hR (i := ⟨1, show 1 < 3 by decide⟩) ⟨β, h⟩
  simpa using har

private theorem bilinGame_arity_two {eqs : List BilinEq} (hR : eqs ≠ [])
    {r : ℕ} (h : r ∈ (bilinGame eqs).infoSetsList 2) :
    (bilinGame eqs).arity 2 r = 3 := by
  have har := bilinGame_arity_eq hR (i := ⟨2, show 2 < 3 by decide⟩) ⟨r, h⟩
  simpa using har

private theorem bilinGame_infoSetHistory_nil {eqs : List BilinEq} (hR : eqs ≠ [])
    {i : Fin (bilinGame eqs).numPlayers} (I : (bilinGame eqs).InfoSet i) :
    (bilinGame eqs).infoSetHistory I = [] := by
  obtain ⟨v, e, hv⟩ := ((bilinGame eqs).mem_infoSetsList_iff i.1 I.1).mp I.2
  have hdec : (bilinGame eqs).isDecisionOf v.1 i.1 I.1 = true := by
    simp only [EFG.isDecisionOf_eq]
    rw [List.getElem?_eq_getElem v.2]
    have hv' : (bilinGame eqs).nodes[v.1]'v.2 = NodeSpec.decision i.1 I.1 e := hv
    rw [hv']
    simp
  rw [(bilinGame eqs).infoSetHistory_eq_of_isDecisionOf (bilinGame_valid hR) hdec]
  exact (bilinGame_playerHistory_decision_nil hR hv).1

private theorem bilinGame_checker_mem_infoSets {eqs : List BilinEq}
    {r : ℕ} (hr : r < eqs.length) :
    r ∈ (bilinGame eqs).infoSetsList 2 := by
  apply ((bilinGame eqs).mem_infoSetsList_iff 2 r).mpr
  refine ⟨⟨1 + r, by rw [bilinGame_nodes_length]; omega⟩,
    [eqs.length + 1 + 3 * r, eqs.length + 1 + 3 * r + 1, eqs.length + 1 + 3 * r + 2], ?_⟩
  rw [bilinGame_nodes_getElem_fin, bilinNode_checker eqs hr]

private theorem bilinGame_checker_infoSets_lt {eqs : List BilinEq}
    {r : ℕ} (hr : r ∈ (bilinGame eqs).infoSetsList 2) : r < eqs.length := by
  obtain ⟨⟨v, hv⟩, e, hev⟩ := ((bilinGame eqs).mem_infoSetsList_iff 2 r).mp hr
  rw [bilinGame_nodes_length] at hv
  rw [bilinGame_nodes_getElem_fin] at hev
  dsimp only at hev
  by_cases h0 : v = 0
  · rw [h0, bilinNode_root] at hev; cases hev
  · by_cases h1 : v < eqs.length + 1
    · rw [show v = 1 + (v - 1) by omega, bilinNode_checker eqs (by omega)] at hev
      cases hev; omega
    · by_cases h2 : v < 4 * eqs.length + 1
      · set off := v - (eqs.length + 1); set r' := off / 3; set a := off % 3
        rw [show v = eqs.length + 1 + 3 * r' + a by omega,
          bilinNode_branch eqs (by omega) (by omega)] at hev
        split_ifs at hev
      · set off := v - (4 * eqs.length + 1); set blk := off / 5; set j := off % 5
        set r' := blk / 12; set s := (blk % 12) / 6; set t := blk % 6
        have hblk := bilinNode_block eqs (r := r') (s := s) (t := t) (j := j)
          (by omega) (by omega) (by omega) (by omega)
        dsimp only at hblk
        rw [show v = termBase eqs.length r' s t + j by simp only [termBase_eq]; omega, hblk] at hev
        by_cases hj0 : j = 0
        · simp only [hj0, ↓reduceIte] at hev
          cases hopt : ((eqs.getD r' []).getD t (0, (none, none))).2.1 <;>
            rw [hopt] at hev <;> cases hev
        · by_cases hj1 : j = 1
          · simp only [hj1, ↓reduceIte] at hev
            cases hopt : ((eqs.getD r' []).getD t (0, (none, none))).2.2 <;>
              rw [hopt] at hev <;> cases hev
          · by_cases hj2 : j = 2
            · simp only [hj2, ↓reduceIte] at hev; cases hev
            · simp only [hj0, hj1, hj2, ↓reduceIte] at hev; cases hev

private theorem bilinGame_payoff_p01_zero (eqs : List BilinEq) (v : ℕ)
    {i : ℕ} (hi : i = 0 ∨ i = 1) : (bilinGame eqs).payoff v i = 0 := by
  simp only [EFG.payoff_eq]
  by_cases hv : v < 64 * eqs.length + 1
  · rw [bilinGame_nodes_getElem? eqs hv]
    by_cases h0 : v = 0
    · rw [h0, bilinNode_root]
    · by_cases h1 : v < eqs.length + 1
      · rw [show v = 1 + (v - 1) by omega, bilinNode_checker eqs (by omega)]
      · by_cases h2 : v < 4 * eqs.length + 1
        · set off := v - (eqs.length + 1); set r' := off / 3; set a := off % 3
          rw [show v = eqs.length + 1 + 3 * r' + a by omega,
            bilinNode_branch eqs (by omega) (by omega)]
          split_ifs
          · rfl
          · rfl
          · rcases hi with rfl | rfl <;> rfl
        · set off := v - (4 * eqs.length + 1); set blk := off / 5; set j := off % 5
          set r' := blk / 12; set s := (blk % 12) / 6; set t := blk % 6
          have hblk := bilinNode_block eqs (r := r') (s := s) (t := t) (j := j)
            (by omega) (by omega) (by omega) (by omega)
          dsimp only at hblk
          rw [show v = termBase eqs.length r' s t + j by simp only [termBase_eq]; omega, hblk]
          by_cases hj0 : j = 0
          · simp only [hj0, ↓reduceIte]
            cases ((eqs.getD r' []).getD t (0, (none, none))).2.1 <;> rfl
          · by_cases hj1 : j = 1
            · simp only [hj1, ↓reduceIte]
              cases ((eqs.getD r' []).getD t (0, (none, none))).2.2 <;> rfl
            · by_cases hj2 : j = 2
              · simp only [hj2, ↓reduceIte]
                rcases hi with rfl | rfl <;> rfl
              · simp only [hj0, hj1, hj2, ↓reduceIte]
                rcases hi with rfl | rfl <;> rfl
  · rw [List.getElem?_eq_none (by rw [bilinGame_nodes_length]; omega)]

private theorem bilinGame_block2_eval {eqs : List BilinEq} (hR : eqs ≠ [])
    {r s t : ℕ} (hr : r < eqs.length) (hs : s < 2) (ht : t < 6) :
    let G := bilinGame eqs
    let b := termBase eqs.length r s t
    let term := (eqs.getD r []).getD t (0, (none, none))
    G.isLeaf (b + 2) = true ∧
    G.chanceReach (b + 2) = (1 : ℚ) / (6 * (eqs.length : ℚ)) ∧
    G.payoff (b + 2) 2 = (if s = 0 then (term.1 : ℚ) else -(term.1 : ℚ)) ∧
    G.playerHistory 2 (b + 2) = [(r, s)] ∧
    G.playerHistory 0 (b + 2) = (match term.2.1 with | some α => [(α, 1)] | none => []) ∧
    G.playerHistory 1 (b + 2) = (match term.2.2 with | some β => [(β, 1)] | none => []) := by
  dsimp only
  have hb0lt : termBase eqs.length r s t < 64 * eqs.length + 1 := by simp only [termBase_eq]; omega
  have hb1lt : termBase eqs.length r s t + 1 < 64 * eqs.length + 1 := by
    simp only [termBase_eq]; omega
  have hb2lt : termBase eqs.length r s t + 2 < 64 * eqs.length + 1 := by
    simp only [termBase_eq]; omega
  have h0blk := bilinNode_block eqs hr hs ht (j := 0) (by omega)
  have h1blk := bilinNode_block eqs hr hs ht (j := 1) (by omega)
  have h2blk := bilinNode_block eqs hr hs ht (j := 2) (by omega)
  dsimp only at h0blk h1blk h2blk
  simp only [Nat.add_zero, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
    Nat.reduceEqDiff] at h0blk h1blk h2blk
  have hbr := bilinNode_branch eqs hr (a := s) (by omega)
  have hpath := bilinGame_rootPath_block2 hR hr hs ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [EFG.isLeaf_eq, bilinGame_nodes_getElem? eqs hb2lt, h2blk]
  · simp only [EFG.chanceReach_eq]
    rw [hpath]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      bilinGame_nodes_getElem? eqs (by omega : 0 < 64 * eqs.length + 1),
      bilinGame_nodes_getElem? eqs (by omega : 1 + r < 64 * eqs.length + 1),
      bilinGame_nodes_getElem? eqs (by omega : eqs.length + 1 + 3 * r + s < 64 * eqs.length + 1),
      bilinGame_nodes_getElem? eqs hb0lt, bilinGame_nodes_getElem? eqs hb1lt,
      bilinNode_root, bilinNode_checker eqs hr, hbr, h0blk, h1blk]
    have hget0 : (((List.range eqs.length).map
        fun k => ((1 : ℚ) / (eqs.length : ℚ), 1 + k)).getD r (0, 0)).1 =
        (1 : ℚ) / (eqs.length : ℚ) := by
      rw [list_getD_of_lt _ _ (by simp [hr])]; simp
    have hget6 : ∀ s', (((List.range 6).map
        fun k => ((1 : ℚ) / 6, termBase eqs.length r s' k)).getD t (0, 0)).1 = (1 : ℚ) / 6 :=
      fun s' => by rw [list_getD_of_lt _ _ (by simp [ht])]; simp
    rw [hget0]
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · simp only [↓reduceIte, hget6 0]
      cases ((eqs.getD r []).getD t (0, (none, none))).2.1 <;>
        cases ((eqs.getD r []).getD t (0, (none, none))).2.2 <;> simp
    · simp only [Nat.one_ne_zero, ↓reduceIte, hget6 1]
      cases ((eqs.getD r []).getD t (0, (none, none))).2.1 <;>
        cases ((eqs.getD r []).getD t (0, (none, none))).2.2 <;> simp
  · simp [EFG.payoff_eq, bilinGame_nodes_getElem? eqs hb2lt, h2blk]
  · simp only [EFG.playerHistory_eq]
    rw [hpath]
    simp only [List.filterMap_cons, List.filterMap_nil,
      bilinGame_nodes_getElem? eqs (by omega : 0 < 64 * eqs.length + 1),
      bilinGame_nodes_getElem? eqs (by omega : 1 + r < 64 * eqs.length + 1),
      bilinGame_nodes_getElem? eqs (by omega : eqs.length + 1 + 3 * r + s < 64 * eqs.length + 1),
      bilinGame_nodes_getElem? eqs hb0lt, bilinGame_nodes_getElem? eqs hb1lt,
      bilinNode_root, bilinNode_checker eqs hr, hbr, h0blk, h1blk]
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
      cases ((eqs.getD r []).getD t (0, (none, none))).2.1 <;>
      cases ((eqs.getD r []).getD t (0, (none, none))).2.2 <;> simp
  · simp only [EFG.playerHistory_eq]
    rw [hpath]
    simp only [List.filterMap_cons, List.filterMap_nil,
      bilinGame_nodes_getElem? eqs (by omega : 0 < 64 * eqs.length + 1),
      bilinGame_nodes_getElem? eqs (by omega : 1 + r < 64 * eqs.length + 1),
      bilinGame_nodes_getElem? eqs (by omega : eqs.length + 1 + 3 * r + s < 64 * eqs.length + 1),
      bilinGame_nodes_getElem? eqs hb0lt, bilinGame_nodes_getElem? eqs hb1lt,
      bilinNode_root, bilinNode_checker eqs hr, hbr, h0blk, h1blk]
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
      cases ((eqs.getD r []).getD t (0, (none, none))).2.1 <;>
      cases ((eqs.getD r []).getD t (0, (none, none))).2.2 <;> simp
  · simp only [EFG.playerHistory_eq]
    rw [hpath]
    simp only [List.filterMap_cons, List.filterMap_nil,
      bilinGame_nodes_getElem? eqs (by omega : 0 < 64 * eqs.length + 1),
      bilinGame_nodes_getElem? eqs (by omega : 1 + r < 64 * eqs.length + 1),
      bilinGame_nodes_getElem? eqs (by omega : eqs.length + 1 + 3 * r + s < 64 * eqs.length + 1),
      bilinGame_nodes_getElem? eqs hb0lt, bilinGame_nodes_getElem? eqs hb1lt,
      bilinNode_root, bilinNode_checker eqs hr, hbr, h0blk, h1blk]
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
      cases ((eqs.getD r []).getD t (0, (none, none))).2.1 <;>
      cases ((eqs.getD r []).getD t (0, (none, none))).2.2 <;> simp

private theorem bilinGame_nonzero_payoff2_leaf {eqs : List BilinEq}
    {v : Fin (bilinGame eqs).nodes.length}
    (hpay : (bilinGame eqs).payoff v.1 2 ≠ 0) :
    ∃ r < eqs.length, ∃ s < 2, ∃ t < 6, v.1 = termBase eqs.length r s t + 2 := by
  have hvlt : v.1 < 64 * eqs.length + 1 := by simpa [bilinGame_nodes_length] using v.2
  simp only [EFG.payoff_eq] at hpay
  rw [bilinGame_nodes_getElem? eqs hvlt] at hpay
  by_cases h0 : v.1 = 0
  · rw [h0, bilinNode_root] at hpay; exact absurd rfl hpay
  · by_cases h1 : v.1 < eqs.length + 1
    · rw [show v.1 = 1 + (v.1 - 1) by omega, bilinNode_checker eqs (by omega)] at hpay
      exact absurd rfl hpay
    · by_cases h2 : v.1 < 4 * eqs.length + 1
      · set off := v.1 - (eqs.length + 1); set r := off / 3; set a := off % 3
        rw [show v.1 = eqs.length + 1 + 3 * r + a by omega,
          bilinNode_branch eqs (by omega) (by omega)] at hpay
        split_ifs at hpay <;> simp at hpay
      · set off := v.1 - (4 * eqs.length + 1); set blk := off / 5; set j := off % 5
        set r := blk / 12; set s := (blk % 12) / 6; set t := blk % 6
        have hveq : v.1 = termBase eqs.length r s t + j := by simp only [termBase_eq]; omega
        have hblk := bilinNode_block eqs (r := r) (s := s) (t := t) (j := j)
          (by omega) (by omega) (by omega) (by omega)
        dsimp only at hblk
        rw [hveq, hblk] at hpay
        by_cases hj0 : j = 0
        · simp only [hj0, ↓reduceIte] at hpay
          cases hopt : ((eqs.getD r []).getD t (0, (none, none))).2.1 <;>
            (rw [hopt] at hpay; exact absurd rfl hpay)
        · by_cases hj1 : j = 1
          · simp only [hj1, ↓reduceIte] at hpay
            cases hopt : ((eqs.getD r []).getD t (0, (none, none))).2.2 <;>
              (rw [hopt] at hpay; exact absurd rfl hpay)
          · by_cases hj2 : j = 2
            · exact ⟨r, by omega, s, by omega, t, by omega, by omega⟩
            · simp only [hj0, hj1, hj2, ↓reduceIte] at hpay
              exact absurd rfl hpay

private theorem sum_range_six_getD_eq_evalBilinEq (p q : ℕ → ℝ) {eq : BilinEq}
    (hlen : eq.length ≤ 6) :
    ∑ t : Fin 6, evalBilinTerm p q (eq.getD t.1 (0, (none, none))) = evalBilinEq p q eq := by
  have h1 : ∀ n (f : ℕ → ℝ), (∑ t : Fin n, f t.1) = ((List.range n).map f).sum := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
  rw [h1 6 (fun t => evalBilinTerm p q (eq.getD t (0, (none, none))))]
  simp only [evalBilinEq_eq]
  have hsplit : List.range 6 = List.range eq.length ++
      (List.range (6 - eq.length)).map (fun k => eq.length + k) := by
    conv_lhs => rw [show (6 : ℕ) = eq.length + (6 - eq.length) by omega, List.range_add]
  rw [hsplit, List.map_append, List.sum_append]
  have hleft :
      (List.range eq.length).map (fun t => evalBilinTerm p q (eq.getD t (0, (none, none)))) =
      eq.map (evalBilinTerm p q) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map, List.length_range] at hi
    simp [List.getElem?_eq_getElem hi]
  have hright : (((List.range (6 - eq.length)).map fun k => eq.length + k).map
      fun t => evalBilinTerm p q (eq.getD t (0, (none, none)))).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
    rw [list_getD_of_le _ _ (by omega)]
    simp [evalBilinTerm_eq]
  rw [hleft, hright, add_zero]

private theorem bilinGame_leafPayoffSum_p2 {eqs : List BilinEq} (hR : eqs ≠ [])
    (hlen6 : ∀ eq ∈ eqs, eq.length ≤ 6)
    (b : ∀ i : Fin (bilinGame eqs).numPlayers, (bilinGame eqs).BehaviorStrategy i)
    {r : ℕ} (hr : r < eqs.length) {a : ℕ} (ha : a < 3) :
    let G := bilinGame eqs
    let p : ℕ → ℝ := fun α =>
      if h : α ∈ G.infoSetsList 0 then
        b ⟨0, show 0 < 3 by decide⟩ ⟨α, h⟩
          ⟨1, by change 1 < (bilinGame eqs).arity 0 α; rw [bilinGame_arity_zero hR h]; omega⟩
      else 0
    let q : ℕ → ℝ := fun β =>
      if h : β ∈ G.infoSetsList 1 then
        b ⟨1, show 1 < 3 by decide⟩ ⟨β, h⟩
          ⟨1, by change 1 < (bilinGame eqs).arity 1 β; rw [bilinGame_arity_one hR h]; omega⟩
      else 0
    (∑ v ∈ G.leaves.filter (fun v => G.playerHistory 2 v.1 = [(r, a)]),
      (G.payoff v.1 2 : ℝ) * (G.chanceReach v.1 : ℝ) *
        (∏ j ∈ Finset.univ.erase (⟨2, show 2 < 3 by decide⟩ : Fin G.numPlayers),
          G.behaviorReach (b j) v.1)) =
      if a = 0 then (1 / (6 * (eqs.length : ℝ))) * evalBilinEq p q (eqs[r]'hr)
      else if a = 1 then -(1 / (6 * (eqs.length : ℝ))) * evalBilinEq p q (eqs[r]'hr)
      else 0 := by
  classical
  dsimp only
  let p : ℕ → ℝ := fun α =>
    if h : α ∈ (bilinGame eqs).infoSetsList 0 then
      b ⟨0, show 0 < 3 by decide⟩ ⟨α, h⟩
        ⟨1, by change 1 < (bilinGame eqs).arity 0 α; rw [bilinGame_arity_zero hR h]; omega⟩
    else 0
  let q : ℕ → ℝ := fun β =>
    if h : β ∈ (bilinGame eqs).infoSetsList 1 then
      b ⟨1, show 1 < 3 by decide⟩ ⟨β, h⟩
        ⟨1, by change 1 < (bilinGame eqs).arity 1 β; rw [bilinGame_arity_one hR h]; omega⟩
    else 0
  have hprod : ∀ v : ℕ,
      (∏ j ∈ Finset.univ.erase (⟨2, show 2 < 3 by decide⟩ : Fin (bilinGame eqs).numPlayers),
        (bilinGame eqs).behaviorReach (b j) v) =
        (bilinGame eqs).behaviorReach (b ⟨0, show 0 < 3 by decide⟩) v *
          (bilinGame eqs).behaviorReach (b ⟨1, show 1 < 3 by decide⟩) v := fun v => by
    have herase : Finset.univ.erase (⟨2, show 2 < 3 by decide⟩ : Fin 3) =
        ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 3)) := by decide
    change (∏ j ∈ Finset.univ.erase (⟨2, show 2 < 3 by decide⟩ : Fin 3),
      (bilinGame eqs).behaviorReach (b j) v) = _
    rw [herase, Finset.prod_pair (by decide)]; rfl
  by_cases ha2 : a = 2
  · subst ha2
    simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
    refine Finset.sum_eq_zero fun v hv => ?_
    have hhist : (bilinGame eqs).playerHistory 2 v.1 = [(r, 2)] := (Finset.mem_filter.mp hv).2
    by_cases hpay : (bilinGame eqs).payoff v.1 2 = 0
    · simp [hpay]
    · obtain ⟨r', hr', s', hs', t', ht', hveq⟩ := bilinGame_nonzero_payoff2_leaf hpay
      have hev := bilinGame_block2_eval hR hr' hs' ht'
      rw [hveq, hev.2.2.2.1] at hhist
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hhist
      omega
  · have has : a < 2 := by omega
    let emb : Fin 6 → Fin (bilinGame eqs).nodes.length := fun t =>
      ⟨termBase eqs.length r a t.1 +
        2, by rw [bilinGame_nodes_length]; simp only [termBase_eq]; omega⟩
    have hemb_inj : Function.Injective emb := by
      intro t₁ t₂ h
      have hv := congrArg Fin.val h
      dsimp only [emb] at hv
      simp only [termBase_eq] at hv
      exact Fin.ext (by omega)
    have hsub : (Finset.univ.image emb) ⊆
        (bilinGame eqs).leaves.filter
          (fun v => (bilinGame eqs).playerHistory 2 v.1 = [(r, a)]) := by
      intro v hv
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
      have hev := bilinGame_block2_eval hR hr has t.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev.1⟩, hev.2.2.2.1⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
      have hterm_eq : ∀ t : Fin 6,
          ((bilinGame eqs).payoff (emb t).1 2 : ℝ) * ((bilinGame eqs).chanceReach (emb t).1 : ℝ) *
            (∏ j ∈ Finset.univ.erase (⟨2, show 2 < 3 by decide⟩ : Fin (bilinGame eqs).numPlayers),
              (bilinGame eqs).behaviorReach (b j) (emb t).1) =
          (if a = 0 then (1 / (6 * (eqs.length : ℝ))) else -(1 / (6 * (eqs.length : ℝ)))) *
            evalBilinTerm p q ((eqs[r]'hr).getD t.1 (0, (none, none))) := by
        intro t
        have hev := bilinGame_block2_eval hR hr has t.2
        dsimp only [emb]
        rw [hprod, hev.2.1, hev.2.2.1]
        have hgetr : eqs.getD r [] = eqs[r]'hr := list_getD_of_lt _ _ hr
        have hbr0 : (bilinGame eqs).behaviorReach (b ⟨0, show 0 < 3 by decide⟩)
            (termBase eqs.length r a t.1 + 2) =
            match ((eqs[r]'hr).getD t.1 (0, (none, none))).2.1 with
            | some α => p α
            | none => 1 := by
          simp only [EFG.behaviorReach_eq, EFG.behaviorHistReach_eq]
          rw [hev.2.2.2.2.1, hgetr]
          cases hopt : ((eqs[r]'hr).getD t.1 (0, (none, none))).2.1 with
          | none => simp
          | some α =>
            have hmem0 : α ∈ (bilinGame eqs).infoSetsList 0 := by
              apply ((bilinGame eqs).mem_infoSetsList_iff 0 α).mpr
              refine ⟨⟨termBase eqs.length r a t.1,
                by rw [bilinGame_nodes_length]; simp only [termBase_eq]; omega⟩,
                [termBase eqs.length r a t.1 + 4, termBase eqs.length r a t.1 + 1], ?_⟩
              have hblk := bilinNode_block eqs hr has t.2 (j := 0) (by omega)
              dsimp only at hblk; simp only [Nat.add_zero, ↓reduceIte, hgetr] at hblk
              rw [bilinGame_nodes_getElem_fin, hblk, hopt]
            have har0 : (1 : ℕ) < (bilinGame eqs).arity 0 α := by
              rw [bilinGame_arity_zero hR hmem0]; omega
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
              hmem0, har0, and_self, ↓reduceDIte, p]
        have hbr1 : (bilinGame eqs).behaviorReach (b ⟨1, show 1 < 3 by decide⟩)
            (termBase eqs.length r a t.1 + 2) =
            match ((eqs[r]'hr).getD t.1 (0, (none, none))).2.2 with
            | some β => q β
            | none => 1 := by
          simp only [EFG.behaviorReach_eq, EFG.behaviorHistReach_eq]
          rw [hev.2.2.2.2.2, hgetr]
          cases hopt : ((eqs[r]'hr).getD t.1 (0, (none, none))).2.2 with
          | none => simp
          | some β =>
            have hmem1 : β ∈ (bilinGame eqs).infoSetsList 1 := by
              apply ((bilinGame eqs).mem_infoSetsList_iff 1 β).mpr
              refine ⟨⟨termBase eqs.length r a t.1 + 1,
                by rw [bilinGame_nodes_length]; simp only [termBase_eq]; omega⟩,
                [termBase eqs.length r a t.1 + 3, termBase eqs.length r a t.1 + 2], ?_⟩
              have hblk := bilinNode_block eqs hr has t.2 (j := 1) (by omega)
              dsimp only at hblk; simp only [Nat.one_ne_zero, ↓reduceIte, hgetr] at hblk
              rw [bilinGame_nodes_getElem_fin, hblk, hopt]
            have har1 : (1 : ℕ) < (bilinGame eqs).arity 1 β := by
              rw [bilinGame_arity_one hR hmem1]; omega
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
              hmem1, har1, and_self, ↓reduceDIte, q]
        rw [hbr0, hbr1, hgetr]
        simp only [evalBilinTerm_eq]
        rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
          simp only [↓reduceIte, Nat.one_ne_zero, Rat.cast_div, Rat.cast_one, Rat.cast_mul,
            Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_neg] <;>
          cases ((eqs[r]'hr).getD t.1 (0, (none, none))).2.1 <;>
          cases ((eqs[r]'hr).getD t.1 (0, (none, none))).2.2 <;> ring
      simp_rw [hterm_eq, ← Finset.mul_sum, sum_range_six_getD_eq_evalBilinEq p q
        (hlen6 _ (List.getElem_mem hr))]
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
        (simp only [↓reduceIte, Nat.one_ne_zero]; rfl)
    · intro v hv hnot
      have hhist : (bilinGame eqs).playerHistory 2 v.1 = [(r, a)] := (Finset.mem_filter.mp hv).2
      by_cases hpay : (bilinGame eqs).payoff v.1 2 = 0
      · simp [hpay]
      · obtain ⟨r', hr', s', hs', t', ht', hveq⟩ := bilinGame_nonzero_payoff2_leaf hpay
        have hev := bilinGame_block2_eval hR hr' hs' ht'
        rw [hveq, hev.2.2.2.1] at hhist
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hhist
        obtain ⟨rfl, rfl⟩ := hhist
        exact absurd (Finset.mem_image.mpr ⟨⟨t', ht'⟩, Finset.mem_univ _, Fin.ext hveq.symm⟩) hnot

private theorem bilinGame_honestPayoff_p2_zero_of_optout {eqs : List BilinEq} (hR : eqs ≠ [])
    (b : ∀ i : Fin (bilinGame eqs).numPlayers, (bilinGame eqs).BehaviorStrategy i)
    (hb2 : ∀ (I : (bilinGame eqs).InfoSet ⟨2, show 2 < 3 by decide⟩)
      (a : (bilinGame eqs).Actions ⟨2, show 2 < 3 by decide⟩ I),
      a.1 < 2 → b ⟨2, show 2 < 3 by decide⟩ I a = 0) :
    ∑ v ∈ (bilinGame eqs).leaves,
      ((bilinGame eqs).chanceReach v.1 : ℝ) * ((bilinGame eqs).payoff v.1 2 : ℝ) *
        (∏ j : Fin (bilinGame eqs).numPlayers, (bilinGame eqs).behaviorReach (b j) v.1) = 0 := by
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hpay : (bilinGame eqs).payoff v.1 2 = 0
  · simp [hpay]
  · obtain ⟨r, hr, s, hs, t, ht, hveq⟩ := bilinGame_nonzero_payoff2_leaf hpay
    have hev := bilinGame_block2_eval hR hr hs ht
    have hbr2 : (bilinGame eqs).behaviorReach (b ⟨2, show 2 < 3 by decide⟩) v.1 = 0 := by
      simp only [EFG.behaviorReach_eq, EFG.behaviorHistReach_eq]
      rw [hveq, hev.2.2.2.1]
      have hmem : r ∈ (bilinGame eqs).infoSetsList 2 := bilinGame_checker_mem_infoSets hr
      have har : s < (bilinGame eqs).arity 2 r := by
        rw [bilinGame_arity_two hR hmem]; omega
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        hmem, har, and_self, ↓reduceDIte]
      exact hb2 ⟨r, hmem⟩ ⟨s, har⟩ hs
    have hprod0 : (∏ j : Fin (bilinGame eqs).numPlayers,
        (bilinGame eqs).behaviorReach (b j) v.1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨2, show 2 < 3 by decide⟩ :
        Fin (bilinGame eqs).numPlayers)) hbr2
    simp [hprod0]

/-- `bilinGameInst eqs ∈ NashThreshold` if and only if `eqs` has a solution in `[0, 1]^ℕ`. -/
theorem bilinGameInst_mem_NashThreshold_iff {eqs : List BilinEq} (hR : eqs ≠ [])
    (hlen6 : ∀ eq ∈ eqs, eq.length ≤ 6) :
    bilinGameInst eqs ∈ NashThreshold ↔
      ∃ p q : ℕ → ℝ,
        (∀ α, 0 ≤ p α ∧ p α ≤ 1) ∧
        (∀ β, 0 ≤ q β ∧ q β ≤ 1) ∧
        ∀ eq ∈ eqs, evalBilinEq p q eq = 0 := by
  classical
  have hG : (bilinGame eqs).Valid := bilinGame_valid hR
  have hInstV : (bilinGameInst eqs).Valid := bilinGameInst_valid hR
  have hRpos : (0 : ℝ) < (eqs.length : ℝ) := by exact_mod_cast List.length_pos_of_ne_nil hR
  let inst0 : EFGInstance := { game := bilinGame eqs, objWeights := [0, 0, -1], threshold := 0 }
  have hinst0 : bilinGameInst eqs = inst0 := bilinGameInst_eq eqs
  rw [show bilinGameInst eqs ∈ NashThreshold ↔
      ∃ s, inst0.game.IsNashEquilibrium s ∧
        (inst0.threshold : ℝ) ≤ inst0.objValue (inst0.game.productPlan s) by
    rw [hinst0, mem_NashThreshold_iff]
    exact and_iff_right (hinst0 ▸ hInstV)]
  rw [EFGInstance.hasNashEquilibrium_iff_exists_behavior_dp (inst := inst0) hG]
  dsimp only [inst0]
  constructor
  · rintro ⟨b, θ, hb, hdp, hobj⟩
    let p : ℕ → ℝ := fun α =>
      if h : α ∈ (bilinGame eqs).infoSetsList 0 then
        b ⟨0, show 0 < 3 by decide⟩ ⟨α, h⟩
          ⟨1, by change 1 < (bilinGame eqs).arity 0 α; rw [bilinGame_arity_zero hR h]; omega⟩
      else 0
    let q : ℕ → ℝ := fun β =>
      if h : β ∈ (bilinGame eqs).infoSetsList 1 then
        b ⟨1, show 1 < 3 by decide⟩ ⟨β, h⟩
          ⟨1, by change 1 < (bilinGame eqs).arity 1 β; rw [bilinGame_arity_one hR h]; omega⟩
      else 0
    have hp01 : ∀ α, 0 ≤ p α ∧ p α ≤ 1 := by
      intro α; dsimp only [p]
      split_ifs with h
      · have hbi := hb ⟨0, show 0 < 3 by decide⟩ ⟨α, h⟩
        have har : (bilinGame eqs).arity 0 α = 2 := bilinGame_arity_zero hR h
        have hsum := hbi.2
        have h1 := hbi.1 ⟨1, by change 1 < (bilinGame eqs).arity 0 α; omega⟩
        have hle1 : b ⟨0, show 0 < 3 by decide⟩ ⟨α, h⟩
            ⟨1, by change 1 < (bilinGame eqs).arity 0 α; omega⟩ ≤ 1 := by
          have := Finset.single_le_sum (fun a _ => hbi.1 a)
            (Finset.mem_univ (⟨1, by change 1 < (bilinGame eqs).arity 0 α; omega⟩ :
              (bilinGame eqs).Actions ⟨0, show 0 < 3 by decide⟩ ⟨α, h⟩))
          linarith
        exact ⟨h1, hle1⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hq01 : ∀ β, 0 ≤ q β ∧ q β ≤ 1 := by
      intro β; dsimp only [q]
      split_ifs with h
      · have hbi := hb ⟨1, show 1 < 3 by decide⟩ ⟨β, h⟩
        have har : (bilinGame eqs).arity 1 β = 2 := bilinGame_arity_one hR h
        have h1 := hbi.1 ⟨1, by change 1 < (bilinGame eqs).arity 1 β; omega⟩
        have hle1 : b ⟨1, show 1 < 3 by decide⟩ ⟨β, h⟩
            ⟨1, by change 1 < (bilinGame eqs).arity 1 β; omega⟩ ≤ 1 := by
          have := Finset.single_le_sum (fun a _ => hbi.1 a)
            (Finset.mem_univ (⟨1, by change 1 < (bilinGame eqs).arity 1 β; omega⟩ :
              (bilinGame eqs).Actions ⟨1, show 1 < 3 by decide⟩ ⟨β, h⟩))
          linarith [hbi.2]
        exact ⟨h1, hle1⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hobj2 : (∑ v ∈ (bilinGame eqs).leaves,
        ((bilinGame eqs).chanceReach v.1 : ℝ) * ((bilinGame eqs).payoff v.1 2 : ℝ) *
          (∏ j : Fin (bilinGame eqs).numPlayers, (bilinGame eqs).behaviorReach (b j) v.1)) ≤ 0 := by
      have h3 : (∑ i : Fin (bilinGame eqs).numPlayers,
          ((([0, 0, -1] : List ℚ).getD i.1 0 : ℚ) : ℝ) *
            ∑ v ∈ (bilinGame eqs).leaves,
              ((bilinGame eqs).chanceReach v.1 : ℝ) * ((bilinGame eqs).payoff v.1 i.1 : ℝ) *
                (∏ j : Fin (bilinGame eqs).numPlayers, (bilinGame eqs).behaviorReach (b j) v.1)) =
          -(∑ v ∈ (bilinGame eqs).leaves,
            ((bilinGame eqs).chanceReach v.1 : ℝ) * ((bilinGame eqs).payoff v.1 2 : ℝ) *
              (∏ j : Fin (bilinGame eqs).numPlayers, (bilinGame eqs).behaviorReach (b j) v.1)) := by
        change (∑ i : Fin 3, ((([0, 0, -1] : List ℚ).getD i.1 0 : ℚ) : ℝ) *
          ∑ v ∈ (bilinGame eqs).leaves,
            ((bilinGame eqs).chanceReach v.1 : ℝ) * ((bilinGame eqs).payoff v.1 i.1 : ℝ) *
              (∏ j : Fin (bilinGame eqs).numPlayers, (bilinGame eqs).behaviorReach (b j) v.1)) = _
        rw [Fin.sum_univ_three]
        simp
      simp only [Rat.cast_zero] at hobj
      rw [h3] at hobj
      linarith
    have hnil2 : (∑ v ∈ (bilinGame eqs).leaves.filter
          (fun v => (bilinGame eqs).playerHistory 2 v.1 = []),
        ((bilinGame eqs).payoff v.1 2 : ℝ) * ((bilinGame eqs).chanceReach v.1 : ℝ) *
          (∏ j ∈ Finset.univ.erase
              (⟨2, show 2 < 3 by decide⟩ : Fin (bilinGame eqs).numPlayers),
            (bilinGame eqs).behaviorReach (b j) v.1)) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      by_cases hpay : (bilinGame eqs).payoff v.1 2 = 0
      · simp [hpay]
      · obtain ⟨r, hr, s, hs, t, ht, hveq⟩ := bilinGame_nonzero_payoff2_leaf hpay
        have hhist := (Finset.mem_filter.mp hv).2
        rw [hveq, (bilinGame_block2_eval hR hr hs ht).2.2.2.1] at hhist
        cases hhist
    have hθ_nonneg : ∀ I : (bilinGame eqs).InfoSet ⟨2, show 2 < 3 by decide⟩,
        0 ≤ θ ⟨2, show 2 < 3 by decide⟩ I := by
      intro I
      have hr : I.1 < eqs.length := bilinGame_checker_infoSets_lt I.2
      have har : (bilinGame eqs).arity 2 I.1 = 3 := bilinGame_arity_two hR I.2
      have hbell := (hdp ⟨2, show 2 < 3 by decide⟩).1 I
        ⟨2, by change 2 < (bilinGame eqs).arity 2 I.1; omega⟩
      rw [bilinGame_infoSetHistory_nil hR I, List.nil_append] at hbell
      have hchild : (Finset.univ.filter fun J : (bilinGame eqs).InfoSet ⟨2, show 2 < 3 by decide⟩ =>
          (bilinGame eqs).infoSetHistory J = [(I.1, 2)]) = ∅ := by
        ext J; simp [bilinGame_infoSetHistory_nil hR J]
      rw [hchild, Finset.sum_empty, add_zero,
        bilinGame_leafPayoffSum_p2 hR hlen6 b hr (a := 2) (by decide)] at hbell
      simpa using hbell
    have hsum_θ : ∑ J : (bilinGame eqs).InfoSet ⟨2, show 2 < 3 by decide⟩,
        θ ⟨2, show 2 < 3 by decide⟩ J ≤ 0 := by
      have hroot := (hdp ⟨2, show 2 < 3 by decide⟩).2
      rw [hnil2, zero_add] at hroot
      have hall : (Finset.univ.filter fun J : (bilinGame eqs).InfoSet ⟨2, show 2 < 3 by decide⟩ =>
          (bilinGame eqs).infoSetHistory J = []) = Finset.univ := by
        ext J; simp [bilinGame_infoSetHistory_nil hR J]
      rw [hall] at hroot
      linarith
    have hθ_zero : ∀ I : (bilinGame eqs).InfoSet ⟨2, show 2 < 3 by decide⟩,
        θ ⟨2, show 2 < 3 by decide⟩ I = 0 := by
      have hsum0 : ∑ J : (bilinGame eqs).InfoSet ⟨2, show 2 < 3 by decide⟩,
          θ ⟨2, show 2 < 3 by decide⟩ J = 0 :=
        le_antisymm hsum_θ (Finset.sum_nonneg fun J _ => hθ_nonneg J)
      intro I
      exact (Finset.sum_eq_zero_iff_of_nonneg fun J _ => hθ_nonneg J).mp hsum0 I (Finset.mem_univ _)
    refine ⟨p, q, hp01, hq01, fun eq heq => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp heq
    let Ir : (bilinGame eqs).InfoSet ⟨2, show 2 < 3 by decide⟩ :=
      ⟨r, bilinGame_checker_mem_infoSets hr⟩
    have har : (bilinGame eqs).arity 2 r = 3 := bilinGame_arity_two hR Ir.2
    have hchild : ∀ a : ℕ,
        (Finset.univ.filter fun J : (bilinGame eqs).InfoSet ⟨2, show 2 < 3 by decide⟩ =>
          (bilinGame eqs).infoSetHistory J = [(r, a)]) = ∅ := fun a => by
      ext J; simp [bilinGame_infoSetHistory_nil hR J]
    have h0 := (hdp ⟨2, show 2 < 3 by decide⟩).1 Ir
      ⟨0, by change 0 < (bilinGame eqs).arity 2 r; omega⟩
    rw [bilinGame_infoSetHistory_nil hR Ir, List.nil_append, hchild 0, Finset.sum_empty, add_zero,
      bilinGame_leafPayoffSum_p2 hR hlen6 b hr (a := 0) (by decide), hθ_zero Ir] at h0
    simp only [↓reduceIte] at h0
    have h1 := (hdp ⟨2, show 2 < 3 by decide⟩).1 Ir
      ⟨1, by change 1 < (bilinGame eqs).arity 2 r; omega⟩
    rw [bilinGame_infoSetHistory_nil hR Ir, List.nil_append, hchild 1, Finset.sum_empty, add_zero,
      bilinGame_leafPayoffSum_p2 hR hlen6 b hr (a := 1) (by decide), hθ_zero Ir] at h1
    simp only [Nat.one_ne_zero, ↓reduceIte] at h1
    have hpos : (0 : ℝ) < 1 / (6 * (eqs.length : ℝ)) := by positivity
    nlinarith
  · rintro ⟨p, q, hp01, hq01, heqs⟩
    let b : ∀ i : Fin (bilinGame eqs).numPlayers, (bilinGame eqs).BehaviorStrategy i := fun i I a =>
      if i.1 = 0 then (if a.1 = 1 then p I.1 else 1 - p I.1)
      else if i.1 = 1 then (if a.1 = 1 then q I.1 else 1 - q I.1)
      else (if a.1 = 2 then 1 else 0)
    let θ : ∀ i : Fin (bilinGame eqs).numPlayers, (bilinGame eqs).InfoSet i → ℝ := fun _ _ => 0
    have hb : ∀ i : Fin (bilinGame eqs).numPlayers, (bilinGame eqs).IsBehaviorStrategy i (b i) := by
      intro ⟨i, hi⟩ I
      have hi3 : i < 3 := hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · have har : (bilinGame eqs).arity 0 I.1 = 2 := bilinGame_arity_zero hR I.2
        refine ⟨fun a => ?_, ?_⟩
        · dsimp only [b]; simp only [↓reduceIte]
          split_ifs
          · exact (hp01 I.1).1
          · linarith [(hp01 I.1).2]
        · let hequiv : (bilinGame eqs).Actions ⟨0, show 0 < 3 by decide⟩ I ≃ Fin 2 := finCongr har
          rw [← Equiv.sum_comp hequiv.symm, Fin.sum_univ_two]
          simp [b, hequiv]
      · have har : (bilinGame eqs).arity 1 I.1 = 2 := bilinGame_arity_one hR I.2
        refine ⟨fun a => ?_, ?_⟩
        · dsimp only [b]; simp only [Nat.one_ne_zero, ↓reduceIte]
          split_ifs
          · exact (hq01 I.1).1
          · linarith [(hq01 I.1).2]
        · let hequiv : (bilinGame eqs).Actions ⟨1, show 1 < 3 by decide⟩ I ≃ Fin 2 := finCongr har
          rw [← Equiv.sum_comp hequiv.symm, Fin.sum_univ_two]
          simp [b, hequiv]
      · have har : (bilinGame eqs).arity 2 I.1 = 3 := bilinGame_arity_two hR I.2
        refine ⟨fun a => ?_, ?_⟩
        · dsimp only [b]; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
          split_ifs <;> norm_num
        · let hequiv : (bilinGame eqs).Actions ⟨2, show 2 < 3 by decide⟩ I ≃ Fin 3 := finCongr har
          rw [← Equiv.sum_comp hequiv.symm, Fin.sum_univ_three]
          simp [b, hequiv]
    have hhon2 : (∑ v ∈ (bilinGame eqs).leaves,
        ((bilinGame eqs).chanceReach v.1 : ℝ) * ((bilinGame eqs).payoff v.1 2 : ℝ) *
          (∏ j : Fin (bilinGame eqs).numPlayers, (bilinGame eqs).behaviorReach (b j) v.1)) = 0 :=
      bilinGame_honestPayoff_p2_zero_of_optout hR b fun I a ha => by
        dsimp only [b]; simp [show a.1 ≠ 2 by omega]
    refine ⟨b, θ, hb, ?_, ?_⟩
    · intro ⟨i, hi⟩
      have hi3 : i < 3 := hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · refine ⟨fun I' a' => ?_, ?_⟩
        · simp [θ, bilinGame_payoff_p01_zero eqs _ (Or.inl rfl)]
        · simp [θ, bilinGame_payoff_p01_zero eqs _ (Or.inl rfl)]
      · refine ⟨fun I' a' => ?_, ?_⟩
        · simp [θ, bilinGame_payoff_p01_zero eqs _ (Or.inr rfl)]
        · simp [θ, bilinGame_payoff_p01_zero eqs _ (Or.inr rfl)]
      · refine ⟨fun I' a' => ?_, ?_⟩
        · have hr : I'.1 < eqs.length := bilinGame_checker_infoSets_lt I'.2
          have har : (bilinGame eqs).arity 2 I'.1 = 3 := bilinGame_arity_two hR I'.2
          have ha : a'.1 < 3 := by
            have hlt := a'.2; change a'.1 < (bilinGame eqs).arity 2 I'.1 at hlt; omega
          rw [bilinGame_infoSetHistory_nil hR I', List.nil_append,
            bilinGame_leafPayoffSum_p2 hR hlen6 b hr ha]
          simp only [θ, Finset.sum_const_zero, add_zero]
          have heq0 : evalBilinEq
              (fun α => if h : α ∈ (bilinGame eqs).infoSetsList 0 then
                b ⟨0, show 0 < 3 by decide⟩ ⟨α, h⟩
                  ⟨1, by
                    change 1 < (bilinGame eqs).arity 0 α
                    rw [bilinGame_arity_zero hR h]; omega⟩
                else 0)
              (fun β => if h : β ∈ (bilinGame eqs).infoSetsList 1 then
                b ⟨1, show 1 < 3 by decide⟩ ⟨β, h⟩
                  ⟨1, by
                    change 1 < (bilinGame eqs).arity 1 β
                    rw [bilinGame_arity_one hR h]; omega⟩
                else 0)
              (eqs[I'.1]'hr) = evalBilinEq p q (eqs[I'.1]'hr) := by
            simp only [evalBilinEq_eq]
            congr 1
            refine List.map_congr_left fun term hterm => ?_
            obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hterm
            have ht6 : t < 6 := ht.trans_le (hlen6 _ (List.getElem_mem hr))
            simp only [evalBilinTerm_eq]
            have hp_eq : (match term.2.1 with
                | some α => if h : α ∈ (bilinGame eqs).infoSetsList 0 then
                    b ⟨0, show 0 < 3 by decide⟩ ⟨α, h⟩
                      ⟨1, by
                        change 1 < (bilinGame eqs).arity 0 α
                        rw [bilinGame_arity_zero hR h]; omega⟩
                    else 0
                | none => 1) = (match term.2.1 with | some α => p α | none => 1) := by
              cases hopt : term.2.1 with
              | none => rfl
              | some α =>
                have hmem : α ∈ (bilinGame eqs).infoSetsList 0 := by
                  apply ((bilinGame eqs).mem_infoSetsList_iff 0 α).mpr
                  refine ⟨⟨termBase eqs.length I'.1 0 t,
                    by rw [bilinGame_nodes_length]; simp only [termBase_eq]; omega⟩,
                    [termBase eqs.length I'.1 0 t + 4, termBase eqs.length I'.1 0 t + 1], ?_⟩
                  have hblk := bilinNode_block eqs hr (s := 0) (by decide) ht6 (j := 0) (by decide)
                  dsimp only at hblk
                  simp only [Nat.add_zero, ↓reduceIte, list_getD_of_lt _ _ hr,
                    list_getD_of_lt _ _ ht, hget, hopt] at hblk
                  rw [bilinGame_nodes_getElem_fin, hblk]
                simp [hmem, b]
            have hq_eq : (match term.2.2 with
                | some β => if h : β ∈ (bilinGame eqs).infoSetsList 1 then
                    b ⟨1, show 1 < 3 by decide⟩ ⟨β, h⟩
                      ⟨1, by
                        change 1 < (bilinGame eqs).arity 1 β
                        rw [bilinGame_arity_one hR h]; omega⟩
                    else 0
                | none => 1) = (match term.2.2 with | some β => q β | none => 1) := by
              cases hopt : term.2.2 with
              | none => rfl
              | some β =>
                have hmem : β ∈ (bilinGame eqs).infoSetsList 1 := by
                  apply ((bilinGame eqs).mem_infoSetsList_iff 1 β).mpr
                  refine ⟨⟨termBase eqs.length I'.1 0 t + 1,
                    by rw [bilinGame_nodes_length]; simp only [termBase_eq]; omega⟩,
                    [termBase eqs.length I'.1 0 t + 3, termBase eqs.length I'.1 0 t + 2], ?_⟩
                  have hblk := bilinNode_block eqs hr (s := 0) (by decide) ht6 (j := 1) (by decide)
                  dsimp only at hblk
                  simp only [Nat.one_ne_zero, ↓reduceIte, list_getD_of_lt _ _ hr,
                    list_getD_of_lt _ _ ht, hget, hopt] at hblk
                  rw [bilinGame_nodes_getElem_fin, hblk]
                simp [hmem, b]
            exact congrArg₂ (fun x y => ((term.1 : ℝ) * x) * y) hp_eq hq_eq
          rw [heq0, heqs _ (List.getElem_mem hr)]
          split_ifs <;> norm_num
        · rw [hhon2]
          simp only [θ, Finset.sum_const_zero, add_zero]
          have h0 : (∑ v ∈ (bilinGame eqs).leaves.filter
                (fun v => (bilinGame eqs).playerHistory 2 v.1 = []),
              ((bilinGame eqs).payoff v.1 2 : ℝ) * ((bilinGame eqs).chanceReach v.1 : ℝ) *
                (∏ j ∈ Finset.univ.erase
                    (⟨2, show 2 < 3 by decide⟩ : Fin (bilinGame eqs).numPlayers),
                  (bilinGame eqs).behaviorReach (b j) v.1)) = 0 := by
            refine Finset.sum_eq_zero fun v hv => ?_
            by_cases hpay : (bilinGame eqs).payoff v.1 2 = 0
            · simp [hpay]
            · obtain ⟨r, hr, s, hs, t, ht, hveq⟩ := bilinGame_nonzero_payoff2_leaf hpay
              have hhist := (Finset.mem_filter.mp hv).2
              rw [hveq, (bilinGame_block2_eval hR hr hs ht).2.2.2.1] at hhist
              cases hhist
          rw [h0]
    · simp only [Rat.cast_zero]
      change (0 : ℝ) ≤ ∑ i : Fin 3, ((([0, 0, -1] : List ℚ).getD i.1 0 : ℚ) : ℝ) *
        ∑ v ∈ (bilinGame eqs).leaves,
          ((bilinGame eqs).chanceReach v.1 : ℝ) * ((bilinGame eqs).payoff v.1 i.1 : ℝ) *
            (∏ j : Fin (bilinGame eqs).numPlayers, (bilinGame eqs).behaviorReach (b j) v.1)
      rw [Fin.sum_univ_three]
      simp [hhon2]

/-- End-to-end semantic correctness: `word ∈ ETR` iff `etrToNashInst word ∈ NashThreshold`. -/
theorem etrToNashInst_mem_iff (word : List Bool) :
    word ∈ ETR ↔ etrToNashInst word ∈ NashThreshold := by
  simp only [etrToNashInst_eq]
  rw [bilinGameInst_mem_NashThreshold_iff (etrToBilinEqs_nonempty word)
    (etrToBilinEqs_length_le_six word), etrToBilinEqs_iff]
  constructor
  · rintro ⟨p, q, hp, hq, heqs⟩
    let D := etrBilinDim word
    let p' : ℕ → ℝ := fun α => if α < D then p α else 0
    let q' : ℕ → ℝ := fun β => if β < D then q β else 0
    refine ⟨p', q', fun α => ?_, fun β => ?_, fun eq heq => ?_⟩
    · dsimp only [p']
      split_ifs with h
      · exact hp α h
      · exact ⟨le_rfl, zero_le_one⟩
    · dsimp only [q']
      split_ifs with h
      · exact hq β h
      · exact ⟨le_rfl, zero_le_one⟩
    · rw [← heqs eq heq]
      simp only [evalBilinEq_eq]
      congr 1
      refine List.map_congr_left fun t ht => ?_
      have hvar := etrToBilinEqs_var_lt word eq heq t ht
      simp only [evalBilinTerm_eq]
      have h1 : (match t.2.1 with | some α => p' α | none => 1) =
          (match t.2.1 with | some α => p α | none => 1) := by
        cases hopt : t.2.1 with
        | none => rfl
        | some α =>
          have hlt : α < D := hvar.1 α hopt
          simp [p', hlt]
      have h2 : (match t.2.2 with | some β => q' β | none => 1) =
          (match t.2.2 with | some β => q β | none => 1) := by
        cases hopt : t.2.2 with
        | none => rfl
        | some β =>
          have hlt : β < D := hvar.2 β hopt
          simp [q', hlt]
      exact congrArg₂ (fun x y => ((t.1 : ℝ) * x) * y) h1 h2
  · rintro ⟨p, q, hp, hq, heqs⟩
    exact ⟨p, q, fun α _ => hp α, fun β _ => hq β, heqs⟩

/-! ### 4. Polynomial-Time Computability and `∃ℝ`-Completeness (Proposition 1) -/

private theorem polyTime_of_eq' {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ a, f a = g a) :
    ComputableInPolyTime g encA encB :=
  hf.of_enc_eq fun a => congrArg encB (h a).symm

private theorem binary_eq' {α : Type} {encA : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encA encNat) (hg : ComputableInPolyTime g encA encNat) :
    ComputableInPolyTime (fun a => decide (f a = g a)) encA encBool :=
  polyTime_of_eq'
    (bool_and' (bool_not.comp (binary_lt' hf hg)) (bool_not.comp (binary_lt' hg hf)))
    fun a => by
      dsimp only [Function.comp_def]
      by_cases h : f a = g a
      · simp [h]
      · rcases Nat.lt_or_gt_of_ne h with h' | h' <;> simp [h, h', Nat.not_lt.mpr h'.le]

private theorem map_pair_polyTime' {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {xs : α → List β} {f : α × β → γ}
    (hxs : ComputableInPolyTime xs encA (encList encB))
    (hf : ComputableInPolyTime f (encPair encA encB) encC) :
    ComputableInPolyTime (fun a => (xs a).map fun b => f (a, b))
      encA (encList encC) :=
  mapWithInput (f := fun a b => f (a, b)) hxs hf

private def bilinBaseOf (p : List BilinEq × ℕ) : ℕ :=
  4 * p.1.length + 1 + ((p.2 - (4 * p.1.length + 1)) / 5) * 5

private def bilinTermOf (p : List BilinEq × ℕ) : BilinTerm :=
  (p.1.getD ((p.2 - (4 * p.1.length + 1)) / 5 / 12) []).getD
    ((p.2 - (4 * p.1.length + 1)) / 5 % 12 % 6) (0, (none, none))

private theorem bilinV_polyTime :
    ComputableInPolyTime (fun p : List BilinEq × ℕ => p.2)
      (encPair (encList encBilinEq) encUnary) encNat :=
  polyTime_of_eq' (unary_to_binary.comp (snd (encList encBilinEq) encUnary)) fun _ => rfl

private theorem bilinR_polyTime :
    ComputableInPolyTime (fun p : List BilinEq × ℕ => p.1.length)
      (encPair (encList encBilinEq) encUnary) encNat :=
  polyTime_of_eq'
    (unary_to_binary.comp ((length_list encBilinEq).comp (fst (encList encBilinEq) encUnary)))
    fun _ => rfl

private theorem bilinBaseOf_polyTime :
    ComputableInPolyTime bilinBaseOf (encPair (encList encBilinEq) encUnary) encNat := by
  have h4R1 := binary_add' (binary_mul' (const 4) bilinR_polyTime) (const 1)
  have hblk := binary_div' (binary_sub' bilinV_polyTime h4R1) (const 5)
  exact polyTime_of_eq' (binary_add' h4R1 (binary_mul' hblk (const 5))) fun _ => rfl

private theorem bilinTermOf_polyTime :
    ComputableInPolyTime bilinTermOf (encPair (encList encBilinEq) encUnary) encBilinTerm := by
  have heqs := fst (encList encBilinEq) encUnary
  have h4R1 := binary_add' (binary_mul' (const 4) bilinR_polyTime) (const 1)
  have hblk := binary_div' (binary_sub' bilinV_polyTime h4R1) (const 5)
  have hr3 := binary_div' hblk (const 12)
  have ht := binary_mod' (binary_mod' hblk (const 12)) (const 6)
  have heq_r := listGetD_binary (encA := encBilinEq) [] heqs hr3
  exact polyTime_of_eq' (listGetD_binary (encA := encBilinTerm) (0, (none, none)) heq_r ht)
    fun _ => rfl

private theorem bilinNode_root_polyTime :
    ComputableInPolyTime
      (fun p : List BilinEq × ℕ =>
        NodeSpec.chance ((List.range p.1.length).map fun r => ((1 : ℚ) / (p.1.length : ℚ), 1 + r)))
      (encPair (encList encBilinEq) encUnary) encNodeSpec := by
  let encL := encList encBilinEq
  let encP := encPair encL encUnary
  have hRU : ComputableInPolyTime (fun p : List BilinEq × ℕ => p.1.length) encP encUnary :=
    polyTime_of_eq' ((length_list encBilinEq).comp (fst encL encUnary)) fun _ => rfl
  have hrootEdge : ComputableInPolyTime
      (fun q : (List BilinEq × ℕ) × ℕ => (((1 : ℚ) / (q.1.1.length : ℚ)), 1 + q.2))
      (encPair encP encUnary) (encPair encRat encNat) := by
    have hRq := rat_natCast.comp (bilinR_polyTime.comp (fst encP encUnary))
    have hprob := rat_div' (const (1 : ℚ)) hRq
    have hch := binary_add' (const 1) (unary_to_binary.comp (snd encP encUnary))
    exact polyTime_of_eq' (hprob.prod hch) fun _ => rfl
  exact encNodeSpec_chance_polyTime (map_pair_polyTime' (unary_range' hRU) hrootEdge)

private theorem bilinNode_checker_polyTime :
    ComputableInPolyTime
      (fun p : List BilinEq × ℕ =>
        let r := p.2 - 1; let R := p.1.length
        NodeSpec.decision 2 r [R + 1 + 3 * r, R + 1 + 3 * r + 1, R + 1 + 3 * r + 2])
      (encPair (encList encBilinEq) encUnary) encNodeSpec := by
  have hR1 := binary_add' bilinR_polyTime (const 1)
  have hr1 := binary_sub' bilinV_polyTime (const 1)
  have hb0 := binary_add' hR1 (binary_mul' (const 3) hr1)
  exact polyTime_of_eq'
    (encNodeSpec_decision_polyTime (const 2) hr1
      (cons' hb0 (cons' (binary_add' hb0 (const 1))
        (cons' (binary_add' hb0 (const 2)) (const []))))) fun _ => rfl

private theorem bilinNode_branch2_polyTime :
    ComputableInPolyTime
      (fun p : List BilinEq × ℕ =>
        let R := p.1.length; let off := p.2 - (R + 1); let r := off / 3; let a := off % 3
        if a = 0 then
          NodeSpec.chance ((List.range 6).map fun t => ((1 : ℚ) / 6, termBase R r 0 t))
        else if a = 1 then
          NodeSpec.chance ((List.range 6).map fun t => ((1 : ℚ) / 6, termBase R r 1 t))
        else NodeSpec.leaf [0, 0, 0])
      (encPair (encList encBilinEq) encUnary) encNodeSpec := by
  let encP := encPair (encList encBilinEq) encUnary
  have hR1 := binary_add' bilinR_polyTime (const 1)
  have h4R1 := binary_add' (binary_mul' (const 4) bilinR_polyTime) (const 1)
  have hoff2 := binary_sub' bilinV_polyTime hR1
  have hr2 := binary_div' hoff2 (const 3)
  have ha2 := binary_mod' hoff2 (const 3)
  have hbrChance : ∀ s : ℕ, ComputableInPolyTime
      (fun p : List BilinEq × ℕ =>
        let r := (p.2 - (p.1.length + 1)) / 3
        NodeSpec.chance ((List.range 6).map fun t => ((1 : ℚ) / 6, termBase p.1.length r s t)))
      encP encNodeSpec := fun s => by
    have hstep : ComputableInPolyTime
        (fun q : (List BilinEq × ℕ) × ℕ =>
          ((1 : ℚ) / 6, termBase q.1.1.length ((q.1.2 - (q.1.1.length + 1)) / 3) s q.2))
        (encPair encP encUnary) (encPair encRat encNat) := by
      have hq1 := fst encP encUnary
      have ht := unary_to_binary.comp (snd encP encUnary)
      have htb := binary_add' (h4R1.comp hq1)
        (binary_mul'
          (binary_add' (binary_add' (binary_mul' (const 12) (hr2.comp hq1)) (const (6 * s))) ht)
          (const 5))
      exact polyTime_of_eq' ((const (encOut := encRat) ((1 : ℚ) / 6)).prod htb) fun _ => rfl
    exact encNodeSpec_chance_polyTime
      (map_pair_polyTime' (const (encOut := encList encUnary) (List.range 6)) hstep)
  exact polyTime_of_eq'
    (ite_decide (binary_eq' ha2 (const 0)) (hbrChance 0)
      (ite_decide (binary_eq' ha2 (const 1)) (hbrChance 1)
        (const (encOut := encNodeSpec) (NodeSpec.leaf [0, 0, 0])))) fun _ => rfl

private theorem bilinNode_j0_polyTime :
    ComputableInPolyTime
      (fun p : List BilinEq × ℕ =>
        let b := bilinBaseOf p
        match (bilinTermOf p).2.1 with
        | some α => NodeSpec.decision 0 α [b + 4, b + 1]
        | none => NodeSpec.chance [(0, b + 4), (1, b + 1)])
      (encPair (encList encBilinEq) encUnary) encNodeSpec := by
  let encP := encPair (encList encBilinEq) encUnary
  have hpOpt : ComputableInPolyTime (fun p : List BilinEq × ℕ => (bilinTermOf p).2.1)
      encP (encOption encNat) :=
    polyTime_of_eq' ((fst (encOption encNat) (encOption encNat)).comp
      ((snd encIntBin (encPair (encOption encNat) (encOption encNat))).comp bilinTermOf_polyTime))
      fun _ => rfl
  have hb4 := binary_add' bilinBaseOf_polyTime (const 4)
  have hb1 := binary_add' bilinBaseOf_polyTime (const 1)
  have hnone : ComputableInPolyTime
      (fun p : List BilinEq × ℕ =>
        NodeSpec.chance [((0 : ℚ), bilinBaseOf p + 4), ((1 : ℚ), bilinBaseOf p + 1)])
      encP encNodeSpec :=
    polyTime_of_eq' (encNodeSpec_chance_polyTime
      (cons' ((const (encOut := encRat) (0 : ℚ)).prod hb4)
        (cons' ((const (encOut := encRat) (1 : ℚ)).prod hb1) (const [])))) fun _ => rfl
  have hsome : ComputableInPolyTime
      (fun q : (List BilinEq × ℕ) × ℕ =>
        NodeSpec.decision 0 q.2 [bilinBaseOf q.1 + 4, bilinBaseOf q.1 + 1])
      (encPair encP encNat) encNodeSpec :=
    polyTime_of_eq' (encNodeSpec_decision_polyTime (const 0) (snd encP encNat)
      (cons' (hb4.comp (fst encP encNat)) (cons' (hb1.comp (fst encP encNat)) (const []))))
      fun _ => rfl
  refine polyTime_of_eq' (hpOpt.optionElimWithInput
    (body := fun p α => NodeSpec.decision 0 α [bilinBaseOf p + 4, bilinBaseOf p + 1])
    hnone hsome) fun p => ?_
  cases (bilinTermOf p).2.1 <;> rfl

private theorem bilinNode_j1_polyTime :
    ComputableInPolyTime
      (fun p : List BilinEq × ℕ =>
        let b := bilinBaseOf p
        match (bilinTermOf p).2.2 with
        | some β => NodeSpec.decision 1 β [b + 3, b + 2]
        | none => NodeSpec.chance [(0, b + 3), (1, b + 2)])
      (encPair (encList encBilinEq) encUnary) encNodeSpec := by
  let encP := encPair (encList encBilinEq) encUnary
  have hqOpt : ComputableInPolyTime (fun p : List BilinEq × ℕ => (bilinTermOf p).2.2)
      encP (encOption encNat) :=
    polyTime_of_eq' ((snd (encOption encNat) (encOption encNat)).comp
      ((snd encIntBin (encPair (encOption encNat) (encOption encNat))).comp bilinTermOf_polyTime))
      fun _ => rfl
  have hb3 := binary_add' bilinBaseOf_polyTime (const 3)
  have hb2 := binary_add' bilinBaseOf_polyTime (const 2)
  have hnone : ComputableInPolyTime
      (fun p : List BilinEq × ℕ =>
        NodeSpec.chance [((0 : ℚ), bilinBaseOf p + 3), ((1 : ℚ), bilinBaseOf p + 2)])
      encP encNodeSpec :=
    polyTime_of_eq' (encNodeSpec_chance_polyTime
      (cons' ((const (encOut := encRat) (0 : ℚ)).prod hb3)
        (cons' ((const (encOut := encRat) (1 : ℚ)).prod hb2) (const [])))) fun _ => rfl
  have hsome : ComputableInPolyTime
      (fun q : (List BilinEq × ℕ) × ℕ =>
        NodeSpec.decision 1 q.2 [bilinBaseOf q.1 + 3, bilinBaseOf q.1 + 2])
      (encPair encP encNat) encNodeSpec :=
    polyTime_of_eq' (encNodeSpec_decision_polyTime (const 1) (snd encP encNat)
      (cons' (hb3.comp (fst encP encNat)) (cons' (hb2.comp (fst encP encNat)) (const []))))
      fun _ => rfl
  refine polyTime_of_eq' (hqOpt.optionElimWithInput
    (body := fun p β => NodeSpec.decision 1 β [bilinBaseOf p + 3, bilinBaseOf p + 2])
    hnone hsome) fun p => ?_
  cases (bilinTermOf p).2.2 <;> rfl

private theorem bilinNode_branch3_polyTime :
    ComputableInPolyTime
      (fun p : List BilinEq × ℕ =>
        let R := p.1.length; let off := p.2 - (4 * R + 1); let blk := off / 5
        let j := off % 5; let s := (blk % 12) / 6; let b := bilinBaseOf p
        let term := bilinTermOf p
        if j = 0 then
          match term.2.1 with
          | some α => NodeSpec.decision 0 α [b + 4, b + 1]
          | none => NodeSpec.chance [(0, b + 4), (1, b + 1)]
        else if j = 1 then
          match term.2.2 with
          | some β => NodeSpec.decision 1 β [b + 3, b + 2]
          | none => NodeSpec.chance [(0, b + 3), (1, b + 2)]
        else if j = 2 then
          NodeSpec.leaf [0, 0, if s = 0 then (term.1 : ℚ) else -(term.1 : ℚ)]
        else NodeSpec.leaf [0, 0, 0])
      (encPair (encList encBilinEq) encUnary) encNodeSpec := by
  let encP := encPair (encList encBilinEq) encUnary
  have h4R1 := binary_add' (binary_mul' (const 4) bilinR_polyTime) (const 1)
  have hoff3 := binary_sub' bilinV_polyTime h4R1
  have hj := binary_mod' hoff3 (const 5)
  have hs := binary_div' (binary_mod' (binary_div' hoff3 (const 5)) (const 12)) (const 6)
  have hc : ComputableInPolyTime (fun p : List BilinEq × ℕ => (bilinTermOf p).1) encP encIntBin :=
    polyTime_of_eq' ((fst encIntBin (encPair (encOption encNat) (encOption encNat))).comp
      bilinTermOf_polyTime) fun _ => rfl
  have hcq := rat_intCast.comp hc
  have hj2Node := encNodeSpec_leaf_polyTime
    (cons' (const (encOut := encRat) (0 : ℚ)) (cons' (const (encOut := encRat) (0 : ℚ))
      (cons' (ite_decide (binary_eq' hs (const 0)) hcq (rat_neg' hcq)) (const []))))
  exact polyTime_of_eq'
    (ite_decide (binary_eq' hj (const 0)) bilinNode_j0_polyTime
      (ite_decide (binary_eq' hj (const 1)) bilinNode_j1_polyTime
        (ite_decide (binary_eq' hj (const 2)) hj2Node
          (const (encOut := encNodeSpec) (NodeSpec.leaf [0, 0, 0]))))) fun _ => rfl

private theorem bilinNode_polyTime :
    ComputableInPolyTime (fun p : List BilinEq × ℕ => bilinNode p.1 p.2)
      (encPair (encList encBilinEq) encUnary) encNodeSpec := by
  let encL := encList encBilinEq
  let encP := encPair encL encUnary
  have hv : ComputableInPolyTime (fun p : List BilinEq × ℕ => p.2) encP encNat :=
    polyTime_of_eq' (unary_to_binary.comp (snd encL encUnary)) fun _ => rfl
  have hR : ComputableInPolyTime (fun p : List BilinEq × ℕ => p.1.length) encP encNat :=
    polyTime_of_eq' (unary_to_binary.comp ((length_list encBilinEq).comp (fst encL encUnary)))
      fun _ => rfl
  have hR1 := binary_add' hR (const 1)
  have h4R1 := binary_add' (binary_mul' (const 4) hR) (const 1)
  have hall := ite_decide (binary_eq' hv (const 0)) bilinNode_root_polyTime
    (ite_decide (binary_lt' hv hR1) bilinNode_checker_polyTime
      (ite_decide (binary_lt' hv h4R1) bilinNode_branch2_polyTime bilinNode_branch3_polyTime))
  exact polyTime_of_eq' hall fun _ => rfl

/-- The reduction `etrToNashInst : List Bool → EFGInstance` is computable in polynomial time. -/
theorem computableInPolyTime_etrToNashInst :
    ComputableInPolyTime etrToNashInst encBits encEFGInstance := by
  have heqs : ComputableInPolyTime etrToBilinEqs encBits (encList encBilinEq) :=
    (snd encUnary (encList encBilinEq)).comp computableInPolyTime_etrToBilin
  have hR := (length_list encBilinEq).comp heqs
  have hN := unary_add' (unary_mul' (const 64) hR) (const 1)
  have hnodes : ComputableInPolyTime (fun word => (bilinGame (etrToBilinEqs word)).nodes)
      encBits (encList encNodeSpec) := by
    have hstep : ComputableInPolyTime
        (fun p : List Bool × ℕ => bilinNode (etrToBilinEqs p.1) p.2)
        (encPair encBits encUnary) encNodeSpec :=
      bilinNode_polyTime.comp ((heqs.comp (fst encBits encUnary)).prod (snd encBits encUnary))
    exact polyTime_of_eq' (map_pair_polyTime' (unary_range' hN) hstep) fun _ => rfl
  have hgame : ComputableInPolyTime (fun word => bilinGame (etrToBilinEqs word))
      encBits encEFG :=
    encEFG_mk_polyTime (const 3) hnodes
  exact polyTime_of_eq'
    (encEFGInstance_mk_polyTime hgame (const ([0, 0, -1] : List ℚ)) (const (0 : ℚ)))
    fun _ => rfl

/-- `ETR` reduces in polynomial time to `NashThreshold`. -/
theorem ETR_polyTimeReducible_NashThreshold :
    PolyTimeReducible encBits encEFGInstance ETR NashThreshold :=
  ⟨etrToNashInst, computableInPolyTime_etrToNashInst, etrToNashInst_mem_iff⟩

/-- Proposition 1 (hardness, `theo:Nash-ExistRCom`): `NashThreshold` is `∃ℝ`-hard. -/
theorem NashThreshold_existsRealHard :
    PolyTimeHard @ExistsReal encEFGInstance NashThreshold := by
  intro β encB L hL
  exact PolyTimeReducible.trans hL ETR_polyTimeReducible_NashThreshold

/-- Proposition 1 (`theo:Nash-ExistRCom`): `NashThreshold` is `∃ℝ`-complete. -/
theorem NashThreshold_existsRealComplete :
    PolyTimeComplete @ExistsReal encEFGInstance NashThreshold :=
  ⟨NashThreshold_mem_ExistsReal, NashThreshold_existsRealHard⟩

end Papers.arxiv_2507_11509
