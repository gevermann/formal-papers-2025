module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Marc van Kreveld,
   Wouter Meulemans, Arjen Simons, "Minimizing Vertical Length in Linked Bar Charts",
   arXiv:2511.16812, https://arxiv.org/abs/2511.16812. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2511_16812.NoDL
public import Papers.arxiv_2511_16812.TreewidthFPTSem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General FPT Dynamic Program on Nice Tree Decompositions (Lemmas 5–6, Theorem 3)

Implements the metered `TimeM ℕ` dynamic program over a width-2 nice tree decomposition of the
dependent-link subgraph for Section 5 of `arXiv:2511.16812`:

- **Lemma 5**:
  `processLeafNode_time_le`, `processIntroduceNode_time_le`, `processJoinNode_time_le` (plus exact
  correctness `*_ret` against `treeOpt`) prove that leaf, introduce, and join nodes are processed
  in `O(Δ ^ (3 * δ) * δ)` time, accounting for `O(δ)` entry read/write indexing cost.
- **Lemma 6**:
  `processForgetNode_time_le` and `processForgetNode_ret` prove that each forget node is
  processed in `O(Δ ^ (3 * δ) * δ)` time using `O(Δ ^ 3)` per-bar `precomputeBarSegs` and
  `O(δ)` per-state `evalILState` and `lookupDLToBag`.
- **Theorem 3**:
  `solveGeneralFPTFromAug` (given precomputed `AugmentedChart G`, per Section 2 / Section 5)
  achieves exact optimality (`solveGeneralFPTFromAug_correct`) in `O(Δ ^ (3 * δ) * δ * n)` time
  (`solveGeneralFPTFromAug_time_le`), and `solveGeneralFPT` combines `augmentChart` with
  `solveGeneralFPTFromAug` for an end-to-end unconditional solver (`solveGeneralFPT_correct`,
  `solveGeneralFPT_time_le`).
-/

public section

open Cslib.Algorithms.Lean SimpleGraph

namespace Papers.arxiv_2511_16812

/-! ### 1. Generic Metered List Combinators -/

/-- Evaluates a table `α → β` over every key in `L` in `TimeM ℕ`. -/
def evalListTable {α β : Type} [DecidableEq α] (d : β) (f : α → TimeM ℕ β) :
    List α → TimeM ℕ (α → β)
  | [] => pure fun _ => d
  | x :: xs => do
    let tbl ← evalListTable d f xs
    let v ← f x
    pure fun y => if y = x then v else tbl y

lemma evalListTable_time_le {α β : Type} [DecidableEq α] (d : β) (f : α → TimeM ℕ β)
    (L : List α) {B : ℕ} (hB : ∀ x ∈ L, (f x).time ≤ B) :
    (evalListTable d f L).time ≤ L.length * B := by
  induction L with
  | nil => simp [evalListTable]
  | cons x xs ih =>
    simp only [evalListTable, TimeM.time_bind, TimeM.time_pure, add_zero, List.length_cons]
    have h1 := ih fun y hy => hB y (List.mem_cons_of_mem x hy)
    have h2 := hB x (List.mem_cons_self ..)
    nlinarith

lemma evalListTable_ret {α β : Type} [DecidableEq α] (d : β) (f : α → TimeM ℕ β)
    (L : List α) {x : α} (hx : x ∈ L) :
    (evalListTable d f L).ret x = (f x).ret := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [evalListTable, TimeM.ret_bind, TimeM.ret_pure]
    by_cases hxy : x = y
    · subst hxy; rw [ite_eq_left rfl]
    · rw [ite_eq_right hxy]
      exact ih (by
        rcases List.mem_cons.1 hx with rfl | hmem
        · exact (hxy rfl).elim
        · exact hmem)

/-- Computes the minimum over `L` in `WithTop ℝ`, charging `1` tick per comparison. -/
noncomputable def minListTop {α : Type*} (f : α → TimeM ℕ (WithTop ℝ)) :
    List α → TimeM ℕ (WithTop ℝ)
  | [] => pure ⊤
  | x :: xs => do
    let rest ← minListTop f xs
    let v ← f x
    TimeM.tick 1
    pure (min v rest)

lemma minListTop_time_le {α : Type*} (f : α → TimeM ℕ (WithTop ℝ)) (L : List α) {B : ℕ}
    (hB : ∀ x ∈ L, (f x).time ≤ B) :
    (minListTop f L).time ≤ L.length * (B + 1) := by
  induction L with
  | nil => simp [minListTop]
  | cons x xs ih =>
    simp only [minListTop, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      List.length_cons]
    have h1 := ih fun y hy => hB y (List.mem_cons_of_mem x hy)
    have h2 := hB x (List.mem_cons_self ..)
    nlinarith

lemma minListTop_ret {α : Type*} [DecidableEq α] (f : α → TimeM ℕ (WithTop ℝ))
    (L : List α) :
    (minListTop f L).ret = finsetInfTop L.toFinset (fun x => (f x).ret) := by
  induction L with
  | nil => simp [minListTop, finsetInfTop_empty]
  | cons x xs ih =>
    simp only [minListTop, TimeM.ret_bind, TimeM.ret_pure, ih, List.toFinset_cons]
    rw [Finset.insert_eq, finsetInfTop_union, finsetInfTop_singleton]

/-- Sums `f` over a list `L` in `ℝ`, charging `1` tick per addition. -/
noncomputable def sumList {α : Type*} (f : α → TimeM ℕ ℝ) : List α → TimeM ℕ ℝ
  | [] => pure 0
  | x :: xs => do
    let rest ← sumList f xs
    let v ← f x
    TimeM.tick 1
    pure (v + rest)

lemma sumList_time_le {α : Type*} (f : α → TimeM ℕ ℝ) (L : List α) {B : ℕ}
    (hB : ∀ x ∈ L, (f x).time ≤ B) :
    (sumList f L).time ≤ L.length * (B + 1) := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      List.length_cons]
    have h1 := ih fun y hy => hB y (List.mem_cons_of_mem x hy)
    have h2 := hB x (List.mem_cons_self ..)
    nlinarith

lemma sumList_ret {α : Type*} [DecidableEq α] (f : α → TimeM ℕ ℝ) {L : List α}
    (hnd : L.Nodup) :
    (sumList f L).ret = ∑ x ∈ L.toFinset, (f x).ret := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.1 hnd
    simp only [sumList, TimeM.ret_bind, TimeM.ret_pure, ih hnd_xs, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hx_not)]

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-! ### 2. Runtime Bag States and Dependent-Link Lookup `DL(S_v, S_w)` -/

/-- Runtime bag state space parameterized by computed dependent-index lists `(depL, depR)`. -/
abbrev BagStateOn [DecidableRel G.graph.Adj]
    (depL : ∀ v : Fin n, List (Fin (G.leftNeighbors v).length))
    (depR : ∀ v : Fin n, List (Fin (G.rightNeighbors v).length))
    (bag : Finset (Fin n)) : Type :=
  ∀ v : bag, BarState (G.leftNeighbors v.val).length (G.rightNeighbors v.val).length
    (depL v.val).length (depR v.val).length

/-- Total number of dependent-link coordinates stored in a bag state (`≤ 3 * δ`). -/
def bagDepDim [DecidableRel G.graph.Adj]
    (depL : ∀ v : Fin n, List (Fin (G.leftNeighbors v).length))
    (depR : ∀ v : Fin n, List (Fin (G.rightNeighbors v).length))
    (bag : Finset (Fin n)) : ℕ :=
  ∑ v ∈ bag, ((depL v).length + (depR v).length)

private lemma bagDepDim_sem_le [DecidableRel G.graph.Adj] (bag : Finset (Fin n)) :
    G.bagDepDim G.semDepLeftIdxs G.semDepRightIdxs bag ≤ bag.card * G.maxDepDegree := by
  unfold bagDepDim
  calc
    ∑ v ∈ bag, ((G.semDepLeftIdxs v).length + (G.semDepRightIdxs v).length)
        = ∑ v ∈ bag, G.depDegree v :=
      Finset.sum_congr rfl fun v _ => G.length_semDepLeft_add_right v
    _ ≤ ∑ _v ∈ bag, G.maxDepDegree :=
      Finset.sum_le_sum fun v _ => G.depDegree_le_maxDepDegree v
    _ = bag.card * G.maxDepDegree := by simp

private def enumBagStatesListAux [DecidableRel G.graph.Adj]
    (depL : ∀ v : Fin n, List (Fin (G.leftNeighbors v).length))
    (depR : ∀ v : Fin n, List (Fin (G.rightNeighbors v).length)) :
    (L : List (Fin n)) → List (G.BagStateOn depL depR L.toFinset)
  | [] => [fun v => nomatch (by simpa using v.2 : False)]
  | v :: rest =>
    (enumBarStates (G.leftNeighbors v).length (G.rightNeighbors v).length
        (depL v).length (depR v).length).flatMap fun sV =>
      (enumBagStatesListAux depL depR rest).map fun sRest =>
        fun u =>
          if h : u.val = v then
            cast (congrArg (fun x => BarState (G.leftNeighbors x).length
              (G.rightNeighbors x).length (depL x).length (depR x).length) h.symm) sV
          else sRest ⟨u.val, by
            have hu := List.mem_toFinset.1 u.2
            exact List.mem_toFinset.2 (by
              rcases List.mem_cons.1 hu with hEq | hr
              · exact absurd hEq h
              · exact hr)⟩

private lemma length_enumBagStatesListAux [DecidableRel G.graph.Adj]
    (depL : ∀ v : Fin n, List (Fin (G.leftNeighbors v).length))
    (depR : ∀ v : Fin n, List (Fin (G.rightNeighbors v).length))
    (L : List (Fin n)) (hnd : L.Nodup) :
    (G.enumBagStatesListAux depL depR L).length =
      ∏ v ∈ L.toFinset,
        ((G.rightNeighbors v).length + 1) ^ (depL v).length *
        ((G.leftNeighbors v).length + 1) ^ (depR v).length := by
  induction L with
  | nil => simp [enumBagStatesListAux]
  | cons v rest ih =>
    obtain ⟨hv_not, hnd_rest⟩ := List.nodup_cons.1 hnd
    simp only [enumBagStatesListAux, List.length_flatMap, List.length_map, ih hnd_rest,
      List.map_const', List.sum_replicate, length_enumBarStates, smul_eq_mul,
      List.toFinset_cons]
    rw [Finset.prod_insert (by simpa using hv_not)]

private lemma mem_enumBagStatesListAux [DecidableRel G.graph.Adj]
    (depL : ∀ v : Fin n, List (Fin (G.leftNeighbors v).length))
    (depR : ∀ v : Fin n, List (Fin (G.rightNeighbors v).length))
    (L : List (Fin n)) (S : G.BagStateOn depL depR L.toFinset) :
    S ∈ G.enumBagStatesListAux depL depR L := by
  induction L with
  | nil =>
    simp only [enumBagStatesListAux, List.mem_singleton]
    funext u; exact nomatch (by simpa using u.2 : False)
  | cons v rest ih =>
    simp only [enumBagStatesListAux, List.mem_flatMap, List.mem_map]
    let sV := S ⟨v, by simp⟩
    let sRest : G.BagStateOn depL depR rest.toFinset :=
      fun u => S ⟨u.val, List.mem_toFinset.2 (List.mem_cons_of_mem v (List.mem_toFinset.1 u.2))⟩
    refine ⟨sV, mem_enumBarStates sV, sRest, ih sRest, ?_⟩
    funext u
    by_cases huv : u.val = v
    · rw [dite_eq_left huv]
      cases u with
      | mk val hv =>
        dsimp only at huv ⊢
        subst huv; rfl
    · rw [dite_eq_right huv]

/-- Explicit enumeration of all bag states on `bag : Finset (Fin n)`. -/
def enumBagStates [DecidableRel G.graph.Adj]
    (depL : ∀ v : Fin n, List (Fin (G.leftNeighbors v).length))
    (depR : ∀ v : Fin n, List (Fin (G.rightNeighbors v).length))
    (bag : Finset (Fin n)) : List (G.BagStateOn depL depR bag) :=
  let L := bag.sort (· ≤ ·)
  (G.enumBagStatesListAux depL depR L).map fun S =>
    fun u => S ⟨u.val, List.mem_toFinset.2 ((Finset.mem_sort (· ≤ ·)).2 u.2)⟩

lemma length_enumBagStates_sem [DecidableRel G.graph.Adj] (bag : Finset (Fin n)) :
    (G.enumBagStates G.semDepLeftIdxs G.semDepRightIdxs bag).length =
      Fintype.card (G.BagState bag) := by
  unfold enumBagStates
  rw [List.length_map, G.length_enumBagStatesListAux _ _ _ (Finset.sort_nodup ..)]
  have hto : (bag.sort (· ≤ ·)).toFinset = bag := by
    ext x; simp
  rw [hto, G.card_bagState_eq bag]
  exact Finset.prod_congr rfl fun v _ => (G.card_barStateAt_eq v).symm

lemma mem_enumBagStates [DecidableRel G.graph.Adj]
    (depL : ∀ v : Fin n, List (Fin (G.leftNeighbors v).length))
    (depR : ∀ v : Fin n, List (Fin (G.rightNeighbors v).length))
    (bag : Finset (Fin n)) (S : G.BagStateOn depL depR bag) :
    S ∈ G.enumBagStates depL depR bag := by
  unfold enumBagStates
  refine List.mem_map.2
    ⟨fun u => S ⟨u.val, (Finset.mem_sort (· ≤ ·)).1 (List.mem_toFinset.1 u.2)⟩,
      G.mem_enumBagStatesListAux .., ?_⟩
  funext u; rfl

/-- Linear scan over a dependent-block index list `l` searching for neighbor `target`. -/
private def findDepIdx {a : ℕ} (nbrs : List (Fin n)) (hlen : nbrs.length = a) (target : Fin n) :
    (l : List (Fin a)) → TimeM ℕ (Option (Fin l.length))
  | [] => do TimeM.tick 1; pure none
  | p :: rest => do
    TimeM.tick 1
    if nbrs[p.val]'(hlen.symm ▸ p.isLt) = target then
      pure (some ⟨0, Nat.zero_lt_succ _⟩)
    else do
      let res ← findDepIdx nbrs hlen target rest
      pure (res.map Fin.succ)

private lemma findDepIdx_time_le {a : ℕ} (nbrs : List (Fin n)) (hlen : nbrs.length = a)
    (target : Fin n) (l : List (Fin a)) :
    (findDepIdx nbrs hlen target l).time ≤ l.length + 1 := by
  induction l with
  | nil => simp [findDepIdx]
  | cons p rest ih =>
    unfold findDepIdx
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp
    · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]; omega

private lemma findDepIdx_ret_some {a : ℕ} (nbrs : List (Fin n)) (hlen : nbrs.length = a)
    (hnd_nbrs : nbrs.Nodup) (target : Fin n) (l : List (Fin a)) (hnd : l.Nodup)
    (idx : Fin l.length)
    (hmatch : nbrs[(l[idx.val]'idx.isLt).val]'(hlen.symm ▸ (l[idx.val]'idx.isLt).isLt) = target) :
    (findDepIdx nbrs hlen target l).ret = some idx := by
  induction l with
  | nil => exact Fin.elim0 idx
  | cons p rest ih =>
    obtain ⟨hp_not, hnd_rest⟩ := List.nodup_cons.1 hnd
    unfold findDepIdx
    simp only [TimeM.ret_bind]
    revert hmatch
    refine Fin.cases ?_ ?_ idx
    · intro hmatch
      simp only [Fin.val_zero, List.getElem_cons_zero] at hmatch
      rw [ite_eq_left hmatch, TimeM.ret_pure]
      rfl
    · intro idx' hmatch
      simp only [Fin.val_succ, List.getElem_cons_succ] at hmatch
      have hne : nbrs[p.val]'(hlen.symm ▸ p.isLt) ≠ target := by
        intro heq
        have h1 : nbrs[p.val]'(hlen.symm ▸ p.isLt) =
            nbrs[(rest[idx'.val]'idx'.isLt).val]'(hlen.symm ▸ (rest[idx'.val]'idx'.isLt).isLt) :=
          heq.trans hmatch.symm
        have hval := List.nodup_iff_injective_getElem.1 hnd_nbrs
          (a₁ := ⟨p.val, hlen.symm ▸ p.isLt⟩)
          (a₂ := ⟨(rest[idx'.val]'idx'.isLt).val, hlen.symm ▸ (rest[idx'.val]'idx'.isLt).isLt⟩) h1
        have hpeq : p = rest[idx'.val]'idx'.isLt :=
          Fin.ext (congrArg (fun (x : Fin nbrs.length) => x.val) hval)
        exact hp_not (hpeq ▸ List.getElem_mem idx'.isLt)
      rw [ite_eq_right hne, TimeM.ret_bind, TimeM.ret_pure, ih hnd_rest idx' hmatch]
      rfl

private lemma findDepIdx_ret_none {a : ℕ} (nbrs : List (Fin n)) (hlen : nbrs.length = a)
    (target : Fin n) (l : List (Fin a))
    (hno : ∀ p ∈ l, nbrs[p.val]'(hlen.symm ▸ p.isLt) ≠ target) :
    (findDepIdx nbrs hlen target l).ret = none := by
  induction l with
  | nil => simp [findDepIdx]
  | cons p rest ih =>
    unfold findDepIdx
    simp only [TimeM.ret_bind]
    rw [ite_eq_right (hno p (List.mem_cons_self ..)), TimeM.ret_bind, TimeM.ret_pure,
      ih (fun q hq => hno q (List.mem_cons_of_mem p hq))]
    rfl

/-- Computes `DL(S_v, S_w)` between bars `v` and `w` in `O(δ)` ticks using `lookupDepLambda`. -/
noncomputable def lookupDLBetween [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (depL : ∀ u : Fin n, List (Fin (G.leftNeighbors u).length))
    (depR : ∀ u : Fin n, List (Fin (G.rightNeighbors u).length))
    (v w : Fin n)
    (S_v : BarState (G.leftNeighbors v).length (G.rightNeighbors v).length
      (depL v).length (depR v).length)
    (S_w : BarState (G.leftNeighbors w).length (G.rightNeighbors w).length
      (depL w).length (depR w).length) : TimeM ℕ ℝ :=
  if hlt : v < w then
    if hadj : G.graph.Adj v w then do
      let oV ← findDepIdx (G.rightNeighbors v) rfl w (depR v)
      let oW ← findDepIdx (G.leftNeighbors w) rfl v (depL w)
      match oV, oW with
      | some idxV, some idxW =>
        G.lookupDepLambda aug v w hlt hadj (S_v.2 idxV).val (S_w.1 idxW).val
      | _, _ => do TimeM.tick 1; pure 0
    else do
      TimeM.tick 1; pure 0
  else if hgt : w < v then
    if hadj : G.graph.Adj w v then do
      let oW ← findDepIdx (G.rightNeighbors w) rfl v (depR w)
      let oV ← findDepIdx (G.leftNeighbors v) rfl w (depL v)
      match oW, oV with
      | some idxW, some idxV =>
        G.lookupDepLambda aug w v hgt hadj (S_w.2 idxW).val (S_v.1 idxV).val
      | _, _ => do TimeM.tick 1; pure 0
    else do
      TimeM.tick 1; pure 0
  else do
    TimeM.tick 1; pure 0

private lemma lookupDLBetween_time_le [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (v w : Fin n) (S_v : G.BarStateAt v) (S_w : G.BarStateAt w) :
    (G.lookupDLBetween aug G.semDepLeftIdxs G.semDepRightIdxs v w S_v S_w).time ≤
      2 * G.maxDepDegree + 5 := by
  have hdv : (G.semDepLeftIdxs v).length + (G.semDepRightIdxs v).length ≤ G.maxDepDegree := by
    rw [G.length_semDepLeft_add_right v]; exact G.depDegree_le_maxDepDegree v
  have hdw : (G.semDepLeftIdxs w).length + (G.semDepRightIdxs w).length ≤ G.maxDepDegree := by
    rw [G.length_semDepLeft_add_right w]; exact G.depDegree_le_maxDepDegree w
  unfold lookupDLBetween
  by_cases hlt : v < w
  · rw [dite_eq_left hlt]
    by_cases hadj : G.graph.Adj v w
    · rw [dite_eq_left hadj]
      simp only [TimeM.time_bind]
      have h1 := findDepIdx_time_le (G.rightNeighbors v) rfl w (G.semDepRightIdxs v)
      have h2 := findDepIdx_time_le (G.leftNeighbors w) rfl v (G.semDepLeftIdxs w)
      cases hV : (findDepIdx (G.rightNeighbors v) rfl w (G.semDepRightIdxs v)).ret <;>
      cases hW : (findDepIdx (G.leftNeighbors w) rfl v (G.semDepLeftIdxs w)).ret
      · simp; omega
      · simp; omega
      · simp; omega
      · rw [G.lookupDepLambda_time]; omega
    · rw [dite_eq_right hadj]; simp
  · rw [dite_eq_right hlt]
    by_cases hgt : w < v
    · rw [dite_eq_left hgt]
      by_cases hadj : G.graph.Adj w v
      · rw [dite_eq_left hadj]
        simp only [TimeM.time_bind]
        have h1 := findDepIdx_time_le (G.rightNeighbors w) rfl v (G.semDepRightIdxs w)
        have h2 := findDepIdx_time_le (G.leftNeighbors v) rfl w (G.semDepLeftIdxs v)
        cases hW : (findDepIdx (G.rightNeighbors w) rfl v (G.semDepRightIdxs w)).ret <;>
        cases hV : (findDepIdx (G.leftNeighbors v) rfl w (G.semDepLeftIdxs v)).ret
        · simp; omega
        · simp; omega
        · simp; omega
        · rw [G.lookupDepLambda_time]; omega
      · rw [dite_eq_right hadj]; simp
    · rw [dite_eq_right hgt]; simp

private lemma lookupDLBetween_ret [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (v w : Fin n) (S_v : G.BarStateAt v) (S_w : G.BarStateAt w) :
    (G.lookupDLBetween aug G.semDepLeftIdxs G.semDepRightIdxs v w S_v S_w).ret =
      let _ : DecidableRel G.dependentGraph.Adj := Classical.decRel _
      if hlt : v < w then
        if hdep : G.dependentGraph.Adj v w then G.depPairCost v w hlt hdep S_v S_w else 0
      else if hgt : w < v then
        if hdep : G.dependentGraph.Adj w v then G.depPairCost w v hgt hdep S_w S_v else 0
      else 0 := by
  let _ : DecidableRel G.dependentGraph.Adj := Classical.decRel _
  have hlk := G.lookup_correct_and_const_time hc
  unfold lookupDLBetween
  dsimp only
  by_cases hlt : v < w
  · rw [dite_eq_left hlt, dite_eq_left hlt]
    by_cases hadj : G.graph.Adj v w
    · rw [dite_eq_left hadj]
      simp only [TimeM.ret_bind]
      by_cases hdep : G.dependentGraph.Adj v w
      · rw [dite_eq_left hdep]
        let q := G.rightIdx v w hlt hadj
        let p := G.leftIdx v w hlt hadj
        have hq_mem : q ∈ G.semDepRightIdxs v := by
          rw [G.mem_semDepRightIdxs v q]; simpa [q, G.getElem_rightIdx] using hdep
        have hp_mem : p ∈ G.semDepLeftIdxs w := by
          rw [G.mem_semDepLeftIdxs w p]; simpa [p, G.getElem_leftIdx] using hdep
        let idxV : Fin (G.semDepRightIdxs v).length :=
          ⟨(G.semDepRightIdxs v).idxOf q, List.idxOf_lt_length_iff.2 hq_mem⟩
        let idxW : Fin (G.semDepLeftIdxs w).length :=
          ⟨(G.semDepLeftIdxs w).idxOf p, List.idxOf_lt_length_iff.2 hp_mem⟩
        have hV := findDepIdx_ret_some (G.rightNeighbors v) rfl (G.nodup_rightNeighbors v) w
          (G.semDepRightIdxs v) ((G.pairwise_lt_semDepRightIdxs v).imp ne_of_lt) idxV
          (by dsimp only [idxV]; rw [List.getElem_idxOf]; exact G.getElem_rightIdx v w hlt hadj)
        have hW := findDepIdx_ret_some (G.leftNeighbors w) rfl (G.nodup_leftNeighbors w) v
          (G.semDepLeftIdxs w) ((G.pairwise_lt_semDepLeftIdxs w).imp ne_of_lt) idxW
          (by dsimp only [idxW]; rw [List.getElem_idxOf]; exact G.getElem_leftIdx v w hlt hadj)
        rw [hV, hW, G.depPairCost_eq_of_idx v w hlt hdep S_v S_w idxV idxW rfl rfl]
        exact (hlk.2.1 v w hlt hadj _ _).1
      · rw [dite_eq_right hdep]
        have hV := findDepIdx_ret_none (G.rightNeighbors v) rfl w (G.semDepRightIdxs v)
          fun q hq => by
            intro heq
            have hd := (G.mem_semDepRightIdxs v q).1 hq
            exact hdep (heq ▸ hd)
        rw [hV]; simp
    · have hndep : ¬ G.dependentGraph.Adj v w := fun h => hadj (G.dependentGraph_le h)
      rw [dite_eq_right hadj, dite_eq_right hndep]; simp
  · rw [dite_eq_right hlt, dite_eq_right hlt]
    by_cases hgt : w < v
    · rw [dite_eq_left hgt, dite_eq_left hgt]
      by_cases hadj : G.graph.Adj w v
      · rw [dite_eq_left hadj]
        simp only [TimeM.ret_bind]
        by_cases hdep : G.dependentGraph.Adj w v
        · rw [dite_eq_left hdep]
          let q := G.rightIdx w v hgt hadj
          let p := G.leftIdx w v hgt hadj
          have hq_mem : q ∈ G.semDepRightIdxs w := by
            rw [G.mem_semDepRightIdxs w q]; simpa [q, G.getElem_rightIdx] using hdep
          have hp_mem : p ∈ G.semDepLeftIdxs v := by
            rw [G.mem_semDepLeftIdxs v p]; simpa [p, G.getElem_leftIdx] using hdep
          let idxW : Fin (G.semDepRightIdxs w).length :=
            ⟨(G.semDepRightIdxs w).idxOf q, List.idxOf_lt_length_iff.2 hq_mem⟩
          let idxV : Fin (G.semDepLeftIdxs v).length :=
            ⟨(G.semDepLeftIdxs v).idxOf p, List.idxOf_lt_length_iff.2 hp_mem⟩
          have hW := findDepIdx_ret_some (G.rightNeighbors w) rfl (G.nodup_rightNeighbors w) v
            (G.semDepRightIdxs w) ((G.pairwise_lt_semDepRightIdxs w).imp ne_of_lt) idxW
            (by dsimp only [idxW]; rw [List.getElem_idxOf]; exact G.getElem_rightIdx w v hgt hadj)
          have hV := findDepIdx_ret_some (G.leftNeighbors v) rfl (G.nodup_leftNeighbors v) w
            (G.semDepLeftIdxs v) ((G.pairwise_lt_semDepLeftIdxs v).imp ne_of_lt) idxV
            (by dsimp only [idxV]; rw [List.getElem_idxOf]; exact G.getElem_leftIdx w v hgt hadj)
          rw [hW, hV, G.depPairCost_eq_of_idx w v hgt hdep S_w S_v idxW idxV rfl rfl]
          exact (hlk.2.1 w v hgt hadj _ _).1
        · rw [dite_eq_right hdep]
          have hW := findDepIdx_ret_none (G.rightNeighbors w) rfl v (G.semDepRightIdxs w)
            fun q hq => by
              intro heq
              have hd := (G.mem_semDepRightIdxs w q).1 hq
              exact hdep (heq ▸ hd)
          rw [hW]; simp
      · have hndep : ¬ G.dependentGraph.Adj w v := fun h => hadj (G.dependentGraph_le h)
        rw [dite_eq_right hadj, dite_eq_right hndep]; simp
    · rw [dite_eq_right hgt, dite_eq_right hgt]; simp

/-- Sums `lookupDLBetween` over all bars `w ∈ bag`. -/
noncomputable def lookupDLToBag [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (depL : ∀ u : Fin n, List (Fin (G.leftNeighbors u).length))
    (depR : ∀ u : Fin n, List (Fin (G.rightNeighbors u).length))
    (v : Fin n) (bag : Finset (Fin n)) (S : G.BagStateOn depL depR bag)
    (S_v : BarState (G.leftNeighbors v).length (G.rightNeighbors v).length
      (depL v).length (depR v).length) : TimeM ℕ ℝ :=
  sumList (fun w : Fin n =>
    if hw : w ∈ bag then G.lookupDLBetween aug depL depR v w S_v (S ⟨w, hw⟩)
    else pure 0) (bag.sort (· ≤ ·))

private lemma lookupDLToBag_time_le [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (v : Fin n) (bag : Finset (Fin n)) (hcard : bag.card ≤ 2)
    (S : G.BagState bag) (S_v : G.BarStateAt v) :
    (G.lookupDLToBag aug G.semDepLeftIdxs G.semDepRightIdxs v bag S S_v).time ≤
      4 * G.maxDepDegree + 12 := by
  unfold lookupDLToBag
  have hlen : (bag.sort (· ≤ ·)).length = bag.card := Finset.length_sort _
  have h1 := sumList_time_le (B := 2 * G.maxDepDegree + 5)
    (fun w : Fin n =>
      if hw : w ∈ bag then
        G.lookupDLBetween aug G.semDepLeftIdxs G.semDepRightIdxs v w S_v (S ⟨w, hw⟩)
      else pure 0)
    (bag.sort (· ≤ ·))
    (fun w _ => by
      by_cases hw : w ∈ bag
      · rw [dite_eq_left hw]; exact G.lookupDLBetween_time_le v w S_v (S ⟨w, hw⟩)
      · rw [dite_eq_right hw]; simp)
  rw [hlen] at h1
  nlinarith

private lemma lookupDLToBag_ret [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (v : Fin n) (bag : Finset (Fin n))
    (S : G.BagState bag) (S_v : G.BarStateAt v) :
    (G.lookupDLToBag aug G.semDepLeftIdxs G.semDepRightIdxs v bag S S_v).ret =
      G.dlBetweenBag v bag S S_v := by
  unfold lookupDLToBag
  rw [sumList_ret _ (Finset.sort_nodup ..)]
  have hto : (bag.sort (· ≤ ·)).toFinset = bag := by ext x; simp
  rw [hto, G.dlBetweenBag_eq, ← Finset.sum_coe_sort bag]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [dite_eq_left w.2]
  exact G.lookupDLBetween_ret hc v w.val S_v (S w)

/-! ### 3. Lemma 5: Leaf, Introduce, and Join Nodes -/

/-- **Leaf node processor**: computes the constant-0 table on `∅` in `1` tick. -/
noncomputable def processLeafNode [DecidableRel G.graph.Adj]
    (depL : ∀ u : Fin n, List (Fin (G.leftNeighbors u).length))
    (depR : ∀ u : Fin n, List (Fin (G.rightNeighbors u).length)) :
    TimeM ℕ (G.BagStateOn depL depR (.leaf : NiceTree (Fin n)).bag → ℝ) := do
  TimeM.tick 1
  pure fun _ => 0

/-- **Introduce node processor**: copies `childTbl` ignoring the newly introduced bar `v`,
charging `O(δ)` ticks per entry read/write. -/
noncomputable def processIntroduceNode [DecidableRel G.graph.Adj]
    (depL : ∀ u : Fin n, List (Fin (G.leftNeighbors u).length))
    (depR : ∀ u : Fin n, List (Fin (G.rightNeighbors u).length))
    (v : Fin n) (child : NiceTree (Fin n))
    (childTbl : G.BagStateOn depL depR child.bag → ℝ) :
    TimeM ℕ (G.BagStateOn depL depR (NiceTree.introduce v child).bag → ℝ) :=
  let bag := (NiceTree.introduce v child).bag
  let rwCost := G.bagDepDim depL depR bag + 1
  evalListTable 0 (fun S => do
    TimeM.tick rwCost
    let val := childTbl (fun u => S ⟨u.val, Finset.mem_insert_of_mem u.2⟩)
    TimeM.tick rwCost
    pure val) (G.enumBagStates depL depR bag)

/-- **Join node processor**: adds `leftTbl` and `rightTbl` pointwise over all bag states,
charging `O(δ)` ticks per entry read/write. -/
noncomputable def processJoinNode [DecidableRel G.graph.Adj]
    (depL : ∀ u : Fin n, List (Fin (G.leftNeighbors u).length))
    (depR : ∀ u : Fin n, List (Fin (G.rightNeighbors u).length))
    (left right : NiceTree (Fin n)) (hbag : left.bag = right.bag)
    (leftTbl : G.BagStateOn depL depR left.bag → ℝ)
    (rightTbl : G.BagStateOn depL depR right.bag → ℝ) :
    TimeM ℕ (G.BagStateOn depL depR (NiceTree.join left right).bag → ℝ) :=
  let bag := (NiceTree.join left right).bag
  let rwCost := G.bagDepDim depL depR bag + 1
  evalListTable 0 (fun S => do
    TimeM.tick rwCost
    let vL := leftTbl S
    TimeM.tick rwCost
    let vR := rightTbl (fun u => S ⟨u.val, (hbag.symm ▸ u.2 : u.val ∈ left.bag)⟩)
    TimeM.tick (rwCost + 1)
    pure (vL + vR)) (G.enumBagStates depL depR bag)

/-- **Lemma 5 (`\label{lem:processLeafJoinIntro}`, Leaf)**: `1` tick (`O(1)`). -/
theorem processLeafNode_time [DecidableRel G.graph.Adj] :
    (G.processLeafNode G.semDepLeftIdxs G.semDepRightIdxs).time = 1 := by
  simp [processLeafNode]

/-- Correctness of `processLeafNode` against `treeOpt`. -/
theorem processLeafNode_ret [DecidableRel G.graph.Adj]
    (S : G.BagState (.leaf : NiceTree (Fin n)).bag) :
    (G.processLeafNode G.semDepLeftIdxs G.semDepRightIdxs).ret S = G.treeOpt .leaf S := by
  simp [processLeafNode, G.treeOpt_leaf]

/-- **Lemma 5 (`\label{lem:processLeafJoinIntro}`, Introduce)**: `O(Δ ^ (3 * δ) * δ)` time. -/
theorem processIntroduceNode_time_le [DecidableRel G.graph.Adj]
    (hδ : 1 ≤ G.maxDepDegree) (v : Fin n) (child : NiceTree (Fin n))
    (hcard : (NiceTree.introduce v child).bag.card ≤ 3)
    (childTbl : G.BagState child.bag → ℝ) :
    (G.processIntroduceNode G.semDepLeftIdxs G.semDepRightIdxs v child childTbl).time ≤
      8 * (G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree) := by
  unfold processIntroduceNode
  dsimp only
  set bag := (NiceTree.introduce v child).bag
  have hdim : G.bagDepDim G.semDepLeftIdxs G.semDepRightIdxs bag ≤ 3 * G.maxDepDegree := by
    have h1 := G.bagDepDim_sem_le bag; nlinarith
  have hlen : (G.enumBagStates G.semDepLeftIdxs G.semDepRightIdxs bag).length ≤
      G.maxDegree ^ (3 * G.maxDepDegree) := by
    rw [G.length_enumBagStates_sem bag]; exact G.card_bagState_le hcard
  refine (evalListTable_time_le (B := 8 * G.maxDepDegree) 0 _
    (G.enumBagStates G.semDepLeftIdxs G.semDepRightIdxs bag)
    (fun S _ => by
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      dsimp only [bag] at hdim
      omega)).trans ?_
  calc
    (G.enumBagStates G.semDepLeftIdxs G.semDepRightIdxs bag).length * (8 * G.maxDepDegree)
        ≤ G.maxDegree ^ (3 * G.maxDepDegree) * (8 * G.maxDepDegree) :=
      Nat.mul_le_mul_right _ hlen
    _ = 8 * (G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree) := by ring

/-- Correctness of `processIntroduceNode` against `treeOpt`. -/
theorem processIntroduceNode_ret [DecidableRel G.graph.Adj] {v : Fin n}
    {child : NiceTree (Fin n)} (hT : G.SubtreeCoversAdj (.introduce v child))
    {childTbl : G.BagState child.bag → ℝ}
    (hchild : ∀ S', childTbl S' = G.treeOpt child S')
    (S : G.BagState (NiceTree.introduce v child).bag) :
    (G.processIntroduceNode G.semDepLeftIdxs G.semDepRightIdxs v child childTbl).ret S =
      G.treeOpt (.introduce v child) S := by
  unfold processIntroduceNode
  dsimp only
  rw [evalListTable_ret _ _ _ (G.mem_enumBagStates ..)]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  rw [hchild, G.treeOpt_introduce hT S]
  congr 1
  funext u
  exact (G.restrictBagState_apply S u).symm

/-- **Lemma 5 (`\label{lem:processLeafJoinIntro}`, Join)**: `O(Δ ^ (3 * δ) * δ)` time. -/
theorem processJoinNode_time_le [DecidableRel G.graph.Adj]
    (hδ : 1 ≤ G.maxDepDegree) (left right : NiceTree (Fin n)) (hbag : left.bag = right.bag)
    (hcard : (NiceTree.join left right).bag.card ≤ 3)
    (leftTbl : G.BagState left.bag → ℝ) (rightTbl : G.BagState right.bag → ℝ) :
    (G.processJoinNode G.semDepLeftIdxs G.semDepRightIdxs left right hbag leftTbl rightTbl).time ≤
      13 * (G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree) := by
  unfold processJoinNode
  dsimp only
  set bag := (NiceTree.join left right).bag
  have hdim : G.bagDepDim G.semDepLeftIdxs G.semDepRightIdxs bag ≤ 3 * G.maxDepDegree := by
    have h1 := G.bagDepDim_sem_le bag; nlinarith
  have hlen : (G.enumBagStates G.semDepLeftIdxs G.semDepRightIdxs bag).length ≤
      G.maxDegree ^ (3 * G.maxDepDegree) := by
    rw [G.length_enumBagStates_sem bag]; exact G.card_bagState_le hcard
  refine (evalListTable_time_le (B := 13 * G.maxDepDegree) 0 _
    (G.enumBagStates G.semDepLeftIdxs G.semDepRightIdxs bag)
    (fun S _ => by
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      dsimp only [bag] at hdim
      omega)).trans ?_
  calc
    (G.enumBagStates G.semDepLeftIdxs G.semDepRightIdxs bag).length * (13 * G.maxDepDegree)
        ≤ G.maxDegree ^ (3 * G.maxDepDegree) * (13 * G.maxDepDegree) :=
      Nat.mul_le_mul_right _ hlen
    _ = 13 * (G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree) := by ring

/-- Correctness of `processJoinNode` against `treeOpt`. -/
theorem processJoinNode_ret [DecidableRel G.graph.Adj] {left right : NiceTree (Fin n)}
    (hT : G.SubtreeCoversAdj (.join left right))
    {leftTbl : G.BagState left.bag → ℝ} {rightTbl : G.BagState right.bag → ℝ}
    (hL : ∀ S', leftTbl S' = G.treeOpt left S')
    (hR : ∀ S', rightTbl S' = G.treeOpt right S')
    (S : G.BagState (NiceTree.join left right).bag) :
    (G.processJoinNode G.semDepLeftIdxs G.semDepRightIdxs left right
      (G.subtreeCoversAdj_localValid hT).1 leftTbl rightTbl).ret S =
      G.treeOpt (.join left right) S := by
  unfold processJoinNode
  dsimp only
  rw [evalListTable_ret _ _ _ (G.mem_enumBagStates ..)]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  have hLS : leftTbl S = G.treeOpt left S := hL S
  rw [hLS, hR, G.treeOpt_join hT S]
  congr 2
  funext u
  exact (G.castBagState_apply (G.subtreeCoversAdj_localValid hT).1 S u).symm

/-! ### 4. Lemma 6: Forget Node in `O(Δ ^ (3 * δ) * δ)` -/

/-- **Forget node processor**: precomputes `cL`, `cR`, and `BarSegTables` for bar `v` in `O(Δ^3)`,
then minimizes `childTbl(S, S_v) + IL(S_v) + DL(S_v, S)` over all `S_v` for every state `S` of
`child.bag.erase v`. -/
noncomputable def processForgetNode [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (depL : ∀ u : Fin n, List (Fin (G.leftNeighbors u).length))
    (depR : ∀ u : Fin n, List (Fin (G.rightNeighbors u).length))
    (v : Fin n) (child : NiceTree (Fin n))
    (childTbl : G.BagStateOn depL depR child.bag → ℝ) :
    TimeM ℕ (G.BagStateOn depL depR (NiceTree.forget v child).bag → ℝ) := do
  let a := (G.leftNeighbors v).length
  let b := (G.rightNeighbors v).length
  let cL ← evalTable2D (fun (p : Fin a) (k : Fin (b + 1)) =>
    G.lookupIndepCostL aug v p k.val) a le_rfl
  let cR ← evalTable2D (fun (q : Fin b) (k : Fin (a + 1)) =>
    G.lookupIndepCostR aug v q k.val) b le_rfl
  let segT ←
    if hinc : (depL v).Pairwise (· < ·) ∧ (depR v).Pairwise (· < ·) then
      precomputeBarSegs cL cR (depL v) hinc.1 (depR v) hinc.2
    else
      pure ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩
  let bag := (NiceTree.forget v child).bag
  let chDim := G.bagDepDim depL depR child.bag + 1
  let bagDim := G.bagDepDim depL depR bag + 1
  let vStates := enumBarStates a b (depL v).length (depR v).length
  evalListTable 0 (fun S => do
    let best ← minListTop (fun S_v => do
      TimeM.tick chDim
      let chVal := childTbl (fun u =>
        if h : u.val = v then h ▸ S_v else S ⟨u.val, Finset.mem_erase.2 ⟨h, u.2⟩⟩)
      let ilVal ← evalILState (depL v) (depR v) segT S_v
      let dlVal ← G.lookupDLToBag aug depL depR v bag S S_v
      pure ((chVal : WithTop ℝ) + ilVal + (dlVal : WithTop ℝ))) vStates
    TimeM.tick bagDim
    pure (best.untopD 0)) (G.enumBagStates depL depR bag)

/-- **Lemma 6**: Processing a forget node takes
`O(Δ ^ (3 * δ) * δ)` time (`≤ 65 * (Δ ^ (3 * δ) * δ)` ticks when `1 ≤ δ`). -/
theorem processForgetNode_time_le [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (hδ : 1 ≤ G.maxDepDegree)
    (v : Fin n) (child : NiceTree (Fin n)) (hv : v ∈ child.bag) (hcard : child.bag.card ≤ 3)
    (childTbl : G.BagState child.bag → ℝ) :
    (G.processForgetNode aug G.semDepLeftIdxs G.semDepRightIdxs v child childTbl).time ≤
      65 * (G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree) := by
  have hlk := G.lookup_correct_and_const_time hc
  have hΔ : 1 ≤ G.maxDegree := hδ.trans G.maxDepDegree_le_maxDegree
  set a := (G.leftNeighbors v).length
  set b := (G.rightNeighbors v).length
  have hdeg_v : a + b ≤ G.maxDegree := by
    rw [G.length_left_add_right v]; exact G.degree_le_maxDegree v
  have ha_le : a + 1 ≤ 2 * G.maxDegree := by omega
  have hb_le : b + 1 ≤ 2 * G.maxDegree := by omega
  have hΔ3_le : G.maxDegree ^ 3 ≤ G.maxDegree ^ (3 * G.maxDepDegree) :=
    Nat.pow_le_pow_right hΔ (by omega)
  have hΔ2_le : G.maxDegree ^ 2 ≤ G.maxDegree ^ (3 * G.maxDepDegree) :=
    Nat.pow_le_pow_right hΔ (by omega)
  set bag := (NiceTree.forget v child).bag
  have hbag_card : bag.card ≤ 2 := by
    change (child.bag.erase v).card ≤ 2
    rw [Finset.card_erase_of_mem hv]; omega
  unfold processForgetNode
  simp only [TimeM.time_bind]
  -- 1. Cost of `cL` and `cR` tables: `≤ 16 * Δ^2 ≤ 16 * Δ^(3δ)`.
  have hcL_t : (evalTable2D (fun (p : Fin a) (k : Fin (b + 1)) =>
      G.lookupIndepCostL aug v p k.val) a le_rfl).time ≤ 8 * G.maxDegree ^ 2 := by
    rw [evalTable2D_time]
    have hconst : ∀ (p : Fin a) (k : Fin (b + 1)),
        (G.lookupIndepCostL aug v p k.val).time = 2 := fun p k => (hlk.2.2.1 v p k.val).2
    simp_rw [hconst]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith
  have hcR_t : (evalTable2D (fun (q : Fin b) (k : Fin (a + 1)) =>
      G.lookupIndepCostR aug v q k.val) b le_rfl).time ≤ 8 * G.maxDegree ^ 2 := by
    rw [evalTable2D_time]
    have hconst : ∀ (q : Fin b) (k : Fin (a + 1)),
        (G.lookupIndepCostR aug v q k.val).time = 2 := fun q k => (hlk.2.2.2 v q k.val).2
    simp_rw [hconst]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith
  -- 2. Cost of `precomputeBarSegs`: `≤ 16 * Δ^3 ≤ 16 * Δ^(3δ)`.
  have hinc :
      (G.semDepLeftIdxs v).Pairwise (· < ·) ∧ (G.semDepRightIdxs v).Pairwise (· < ·) :=
    ⟨G.pairwise_lt_semDepLeftIdxs v, G.pairwise_lt_semDepRightIdxs v⟩
  rw [dite_eq_left hinc]
  simp only [TimeM.time_bind]
  set cL := (evalTable2D (fun (p : Fin a) (k : Fin (b + 1)) =>
      G.lookupIndepCostL aug v p k.val) a le_rfl).ret
  set cR := (evalTable2D (fun (q : Fin b) (k : Fin (a + 1)) =>
      G.lookupIndepCostR aug v q k.val) b le_rfl).ret
  have hseg_t : (precomputeBarSegs cL cR (G.semDepLeftIdxs v) hinc.1
      (G.semDepRightIdxs v) hinc.2).time ≤ 16 * G.maxDegree ^ 3 := by
    have h1 := precomputeBarSegs_time_le cL cR
      (G.semDepLeftIdxs v) hinc.1 (G.semDepRightIdxs v) hinc.2
    have h2 : (a + 1) * (b + 1) ^ 2 ≤ (2 * G.maxDegree) * (2 * G.maxDegree) ^ 2 :=
      Nat.mul_le_mul ha_le (Nat.pow_le_pow_left hb_le 2)
    have h3 : (b + 1) * (a + 1) ^ 2 ≤ (2 * G.maxDegree) * (2 * G.maxDegree) ^ 2 :=
      Nat.mul_le_mul hb_le (Nat.pow_le_pow_left ha_le 2)
    nlinarith
  -- 3. Outer & inner loop time: `≤ 33 * Δ^(3δ) * δ`.
  have hch_dim :
      G.bagDepDim G.semDepLeftIdxs G.semDepRightIdxs child.bag ≤ 3 * G.maxDepDegree := by
    have := G.bagDepDim_sem_le child.bag; nlinarith
  have hbag_dim : G.bagDepDim G.semDepLeftIdxs G.semDepRightIdxs bag ≤ 2 * G.maxDepDegree := by
    have := G.bagDepDim_sem_le bag; nlinarith
  have hdv : (G.semDepLeftIdxs v).length + (G.semDepRightIdxs v).length ≤ G.maxDepDegree := by
    rw [G.length_semDepLeft_add_right v]; exact G.depDegree_le_maxDepDegree v
  have hv_len : (enumBarStates a b (G.semDepLeftIdxs v).length
      (G.semDepRightIdxs v).length).length ≤ G.maxDegree ^ G.maxDepDegree := by
    rw [length_enumBarStates, ← G.card_barStateAt_eq v]
    exact G.card_barStateAt_le v
  have hbag_len : (G.enumBagStates G.semDepLeftIdxs G.semDepRightIdxs bag).length ≤
      G.maxDegree ^ (2 * G.maxDepDegree) := by
    rw [G.length_enumBagStates_sem bag, G.card_bagState_eq bag]
    calc
      ∏ u ∈ bag, Fintype.card (G.BarStateAt u)
          ≤ ∏ _u ∈ bag, G.maxDegree ^ G.maxDepDegree :=
        Finset.prod_le_prod fun u _ => G.card_barStateAt_le u
      _ = G.maxDegree ^ (G.maxDepDegree * bag.card) := by
        simp [Finset.prod_const, ← pow_mul]
      _ ≤ G.maxDegree ^ (2 * G.maxDepDegree) :=
        Nat.pow_le_pow_right hΔ (by nlinarith)
  have hv_pos : 1 ≤ G.maxDegree ^ G.maxDepDegree := Nat.one_le_pow _ _ hΔ
  set segT := (precomputeBarSegs cL cR (G.semDepLeftIdxs v) hinc.1
    (G.semDepRightIdxs v) hinc.2).ret
  have hloop_t :
      (evalListTable 0
        (fun S : G.BagState bag => do
          let best ← minListTop (fun S_v : G.BarStateAt v => do
            TimeM.tick (G.bagDepDim G.semDepLeftIdxs G.semDepRightIdxs child.bag + 1)
            let chVal := childTbl (fun u =>
              if h : u.val = v then h ▸ S_v else S ⟨u.val, Finset.mem_erase.2 ⟨h, u.2⟩⟩)
            let ilVal ← evalILState (G.semDepLeftIdxs v) (G.semDepRightIdxs v) segT S_v
            let dlVal ← G.lookupDLToBag aug G.semDepLeftIdxs G.semDepRightIdxs v bag S S_v
            pure ((chVal : WithTop ℝ) + ilVal + (dlVal : WithTop ℝ)))
            (enumBarStates a b (G.semDepLeftIdxs v).length (G.semDepRightIdxs v).length)
          TimeM.tick (G.bagDepDim G.semDepLeftIdxs G.semDepRightIdxs bag + 1)
          pure (best.untopD 0))
        (G.enumBagStates G.semDepLeftIdxs G.semDepRightIdxs bag)).time ≤
      (G.enumBagStates G.semDepLeftIdxs G.semDepRightIdxs bag).length *
        (30 * (G.maxDegree ^ G.maxDepDegree * G.maxDepDegree)) := by
    refine evalListTable_time_le (B := 30 * (G.maxDegree ^ G.maxDepDegree * G.maxDepDegree))
      0 _ _ fun S _ => ?_
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    have hmin_t :
        (minListTop (fun S_v : G.BarStateAt v => do
          TimeM.tick (G.bagDepDim G.semDepLeftIdxs G.semDepRightIdxs child.bag + 1)
          let chVal := childTbl (fun u =>
            if h : u.val = v then h ▸ S_v else S ⟨u.val, Finset.mem_erase.2 ⟨h, u.2⟩⟩)
          let ilVal ← evalILState (G.semDepLeftIdxs v) (G.semDepRightIdxs v) segT S_v
          let dlVal ← G.lookupDLToBag aug G.semDepLeftIdxs G.semDepRightIdxs v bag S S_v
          pure ((chVal : WithTop ℝ) + ilVal + (dlVal : WithTop ℝ)))
          (enumBarStates a b (G.semDepLeftIdxs v).length (G.semDepRightIdxs v).length)).time ≤
        (enumBarStates a b (G.semDepLeftIdxs v).length (G.semDepRightIdxs v).length).length *
          (26 * G.maxDepDegree + 1) := by
      refine minListTop_time_le (B := 26 * G.maxDepDegree) _ _ fun S_v _ => ?_
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      have hil := evalILState_time_le (G.semDepLeftIdxs v) (G.semDepRightIdxs v) segT S_v
      have hdl := G.lookupDLToBag_time_le (aug := aug) v bag hbag_card S S_v
      omega
    have hmul : (enumBarStates a b (G.semDepLeftIdxs v).length
        (G.semDepRightIdxs v).length).length * (26 * G.maxDepDegree + 1) ≤
        G.maxDegree ^ G.maxDepDegree * (27 * G.maxDepDegree) :=
      Nat.mul_le_mul hv_len (by omega)
    nlinarith
  have hpow_mul : G.maxDegree ^ (2 * G.maxDepDegree) * G.maxDegree ^ G.maxDepDegree =
      G.maxDegree ^ (3 * G.maxDepDegree) := by
    rw [← pow_add]; congr 1; omega
  have hloop_bound :
      (G.enumBagStates G.semDepLeftIdxs G.semDepRightIdxs bag).length *
          (30 * (G.maxDegree ^ G.maxDepDegree * G.maxDepDegree)) ≤
        30 * (G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree) := by
    calc
      _ ≤ G.maxDegree ^ (2 * G.maxDepDegree) *
            (30 * (G.maxDegree ^ G.maxDepDegree * G.maxDepDegree)) :=
        Nat.mul_le_mul_right _ hbag_len
      _ = 30 * ((G.maxDegree ^ (2 * G.maxDepDegree) * G.maxDegree ^ G.maxDepDegree) *
            G.maxDepDegree) := by ring
      _ = 30 * (G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree) := by rw [hpow_mul]
  have h1_le_δ : G.maxDegree ^ (3 * G.maxDepDegree) ≤
      G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree :=
    Nat.le_mul_of_pos_right _ hδ
  nlinarith

/-- Correctness of `processForgetNode` against `treeOpt`. -/
theorem processForgetNode_ret [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) {v : Fin n} {child : NiceTree (Fin n)}
    (hT : G.SubtreeCoversAdj (.forget v child))
    {childTbl : G.BagState child.bag → ℝ}
    (hchild : ∀ S', childTbl S' = G.treeOpt child S')
    (S : G.BagState (NiceTree.forget v child).bag) :
    (G.processForgetNode aug G.semDepLeftIdxs G.semDepRightIdxs v child childTbl).ret S =
      G.treeOpt (.forget v child) S := by
  have hlk := G.lookup_correct_and_const_time hc
  have hinc :
      (G.semDepLeftIdxs v).Pairwise (· < ·) ∧ (G.semDepRightIdxs v).Pairwise (· < ·) :=
    ⟨G.pairwise_lt_semDepLeftIdxs v, G.pairwise_lt_semDepRightIdxs v⟩
  unfold processForgetNode
  simp only [TimeM.ret_bind]
  rw [dite_eq_left hinc]
  simp only [TimeM.ret_bind]
  rw [evalListTable_ret _ _ _ (G.mem_enumBagStates ..)]
  simp only [TimeM.ret_bind, TimeM.ret_pure, minListTop_ret]
  set cL := (evalTable2D (fun (p : Fin (G.leftNeighbors v).length)
      (k : Fin ((G.rightNeighbors v).length + 1)) =>
    G.lookupIndepCostL aug v p k.val) (G.leftNeighbors v).length le_rfl).ret
  set cR := (evalTable2D (fun (q : Fin (G.rightNeighbors v).length)
      (k : Fin ((G.leftNeighbors v).length + 1)) =>
    G.lookupIndepCostR aug v q k.val) (G.rightNeighbors v).length le_rfl).ret
  have hcL_eq : ∀ p k, cL p k = G.indepBlockCostL v p k.val := fun p k => by
    dsimp only [cL]
    rw [evalTable2D_ret _ _ le_rfl p p.isLt k]; exact (hlk.2.2.1 v p k.val).1
  have hcR_eq : ∀ q k, cR q k = G.indepBlockCostR v q k.val := fun q k => by
    dsimp only [cR]
    rw [evalTable2D_ret _ _ le_rfl q q.isLt k]; exact (hlk.2.2.2 v q k.val).1
  have hcL0 : ∀ p ∈ G.semDepLeftIdxs v, ∀ k, cL p k = 0 := fun p hp k => by
    rw [hcL_eq p k, G.indepBlockCostL_eq]
    have hmem := G.mem_leftNeighbors.1 (List.getElem_mem p.isLt)
    have hdep := (G.mem_semDepLeftIdxs v p).1 hp
    exact propIte_neg ((G.dependentGraph_adj_iff_not_indep hmem.1).1 hdep).2 _ _
  have hcR0 : ∀ q ∈ G.semDepRightIdxs v, ∀ k, cR q k = 0 := fun q hq k => by
    rw [hcR_eq q k, G.indepBlockCostR_eq]
    have hmem := G.mem_rightNeighbors.1 (List.getElem_mem q.isLt)
    have hdep := (G.mem_semDepRightIdxs v q).1 hq
    exact propIte_neg ((G.dependentGraph_adj_iff_not_indep hmem.1).1 hdep).2 _ _
  have hbm_eq : ∀ s : BarStacking (G.leftNeighbors v).length (G.rightNeighbors v).length,
      barMergeCost cL cR s = G.barIndepCost v s := fun s => by
    rw [barMergeCost_eq, G.barIndepCost_eq v s]
    congr 1
    · exact Finset.sum_congr rfl fun p _ => hcL_eq p (s.posL p)
    · exact Finset.sum_congr rfl fun q _ => hcR_eq q (s.posR q)
  have huniv : (enumBarStates (G.leftNeighbors v).length (G.rightNeighbors v).length
      (G.semDepLeftIdxs v).length (G.semDepRightIdxs v).length).toFinset = Finset.univ := by
    ext S_v; simp [mem_enumBarStates]
  rw [huniv]
  have hfun : (fun S_v : G.BarStateAt v =>
      (childTbl (fun u =>
        if h : u.val = v then h ▸ S_v
        else S ⟨u.val, Finset.mem_erase.2 ⟨h, u.2⟩⟩) : WithTop ℝ) +
      (evalILState (G.semDepLeftIdxs v) (G.semDepRightIdxs v)
        (precomputeBarSegs cL cR (G.semDepLeftIdxs v) hinc.1
          (G.semDepRightIdxs v) hinc.2).ret S_v).ret +
      ((G.lookupDLToBag aug G.semDepLeftIdxs G.semDepRightIdxs v
        (NiceTree.forget v child).bag S S_v).ret : WithTop ℝ)) =
      (fun S_v : G.BarStateAt v =>
        (G.treeOpt child (G.extendBagState S S_v) : WithTop ℝ) +
        finsetInfTop
          (Finset.univ.filter fun s =>
            extractBarState (G.semDepLeftIdxs v) (G.semDepRightIdxs v) s = S_v)
          (fun s => (G.barIndepCost v s : WithTop ℝ)) +
        (G.dlBetweenBag v (NiceTree.forget v child).bag S S_v : WithTop ℝ)) := by
    funext S_v
    rw [hchild, evalILState_ret cL cR _ hinc.1 _ hinc.2 hcL0 hcR0 S_v,
      G.lookupDLToBag_ret hc v _ S S_v]
    simp_rw [hbm_eq]
    congr 4
    funext u
    exact (G.extendBagState_apply S S_v u).symm
  rw [hfun, ← G.treeOpt_forget hT S]
  rfl

/-! ### 5. Theorem 3: Post-Order Nice-Tree DP & Main Solver -/

/-- Post-order dynamic program over a nice tree decomposition `T`. -/
noncomputable def runNiceTreeDP [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (depL : ∀ u : Fin n, List (Fin (G.leftNeighbors u).length))
    (depR : ∀ u : Fin n, List (Fin (G.rightNeighbors u).length)) :
    (T : NiceTree (Fin n)) → TimeM ℕ (G.BagStateOn depL depR T.bag → ℝ)
  | .leaf => G.processLeafNode depL depR
  | .introduce v child => do
    let chTbl ← runNiceTreeDP aug depL depR child
    G.processIntroduceNode depL depR v child chTbl
  | .forget v child => do
    let chTbl ← runNiceTreeDP aug depL depR child
    G.processForgetNode aug depL depR v child chTbl
  | .join left right => do
    let lTbl ← runNiceTreeDP aug depL depR left
    let rTbl ← runNiceTreeDP aug depL depR right
    if hbag : left.bag = right.bag then
      G.processJoinNode depL depR left right hbag lTbl rTbl
    else
      pure fun _ => 0

private lemma runNiceTreeDP_spec [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (hδ : 1 ≤ G.maxDepDegree) (T : NiceTree (Fin n))
    (hT : G.SubtreeCoversAdj T) (hcard : T.maxBagCard ≤ 3) :
    (∀ S : G.BagState T.bag,
      (G.runNiceTreeDP aug G.semDepLeftIdxs G.semDepRightIdxs T).ret S = G.treeOpt T S) ∧
    (G.runNiceTreeDP aug G.semDepLeftIdxs G.semDepRightIdxs T).time ≤
      T.size * (65 * (G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree)) := by
  have hΔ : 1 ≤ G.maxDegree := hδ.trans G.maxDepDegree_le_maxDegree
  have hunit : 1 ≤ G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree :=
    Nat.mul_pos (Nat.one_le_pow _ _ hΔ) hδ
  induction T with
  | leaf =>
    refine ⟨fun S => G.processLeafNode_ret S, ?_⟩
    simp only [runNiceTreeDP, G.processLeafNode_time, NiceTree.size_leaf, one_mul]
    nlinarith
  | introduce v child ih =>
    have hch := G.subtreeCoversAdj_introduce hT
    have hcard_root : (NiceTree.introduce v child).bag.card ≤ 3 :=
      (NiceTree.card_bag_le_maxBagCard _).trans hcard
    have hcard_ch : child.maxBagCard ≤ 3 := by
      simp only [NiceTree.maxBagCard] at hcard; exact (le_max_right _ _).trans hcard
    obtain ⟨ih_ret, ih_time⟩ := ih hch hcard_ch
    refine ⟨fun S => ?_, ?_⟩
    · simp only [runNiceTreeDP, TimeM.ret_bind]
      exact G.processIntroduceNode_ret hT ih_ret S
    · simp only [runNiceTreeDP, TimeM.time_bind, NiceTree.size_introduce]
      have ht := G.processIntroduceNode_time_le hδ v child hcard_root
        (G.runNiceTreeDP aug G.semDepLeftIdxs G.semDepRightIdxs child).ret
      nlinarith
  | forget v child ih =>
    have hch := G.subtreeCoversAdj_forget hT
    have hv_bag : v ∈ child.bag := (G.subtreeCoversAdj_localValid hT).1
    have hcard_ch : child.maxBagCard ≤ 3 := by
      simp only [NiceTree.maxBagCard] at hcard; exact (le_max_right _ _).trans hcard
    have hcard_ch_bag : child.bag.card ≤ 3 :=
      (NiceTree.card_bag_le_maxBagCard child).trans hcard_ch
    obtain ⟨ih_ret, ih_time⟩ := ih hch hcard_ch
    refine ⟨fun S => ?_, ?_⟩
    · simp only [runNiceTreeDP, TimeM.ret_bind]
      exact G.processForgetNode_ret hc hT ih_ret S
    · simp only [runNiceTreeDP, TimeM.time_bind, NiceTree.size_forget]
      have ht := G.processForgetNode_time_le hc hδ v child hv_bag hcard_ch_bag
        (G.runNiceTreeDP aug G.semDepLeftIdxs G.semDepRightIdxs child).ret
      nlinarith
  | join left right ihL ihR =>
    have hL := G.subtreeCoversAdj_join_left hT
    have hR := G.subtreeCoversAdj_join_right hT
    have hbag : left.bag = right.bag := (G.subtreeCoversAdj_localValid hT).1
    have hcard_root : (NiceTree.join left right).bag.card ≤ 3 :=
      (NiceTree.card_bag_le_maxBagCard _).trans hcard
    have hcard_L : left.maxBagCard ≤ 3 := by
      simp only [NiceTree.maxBagCard] at hcard
      exact (le_max_left _ _).trans ((le_max_right _ _).trans hcard)
    have hcard_R : right.maxBagCard ≤ 3 := by
      simp only [NiceTree.maxBagCard] at hcard
      exact (le_max_right _ _).trans ((le_max_right _ _).trans hcard)
    obtain ⟨ihL_ret, ihL_time⟩ := ihL hL hcard_L
    obtain ⟨ihR_ret, ihR_time⟩ := ihR hR hcard_R
    refine ⟨fun S => ?_, ?_⟩
    · simp only [runNiceTreeDP, TimeM.ret_bind, dite_eq_left hbag]
      exact G.processJoinNode_ret hT ihL_ret ihR_ret S
    · simp only [runNiceTreeDP, TimeM.time_bind, dite_eq_left hbag, NiceTree.size_join]
      have ht := G.processJoinNode_time_le hδ left right hbag hcard_root
        (G.runNiceTreeDP aug G.semDepLeftIdxs G.semDepRightIdxs left).ret
        (G.runNiceTreeDP aug G.semDepLeftIdxs G.semDepRightIdxs right).ret
      nlinarith

private def checkAnyDep [DecidableRel G.graph.Adj]
    (depL : ∀ u : Fin n, List (Fin (G.leftNeighbors u).length)) :
    (k : ℕ) → k ≤ n → TimeM ℕ Bool
  | 0, _ => pure false
  | k + 1, hk => do
    let prev ← checkAnyDep depL k (Nat.le_of_succ_le hk)
    TimeM.tick 1
    pure (prev || decide (0 < (depL ⟨k, hk⟩).length))

private lemma checkAnyDep_time [DecidableRel G.graph.Adj]
    (depL : ∀ u : Fin n, List (Fin (G.leftNeighbors u).length)) (k : ℕ) (hk : k ≤ n) :
    (G.checkAnyDep depL k hk).time = k := by
  induction k with
  | zero => simp [checkAnyDep]
  | succ k ih =>
    simp only [checkAnyDep, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      ih (Nat.le_of_succ_le hk)]

private lemma checkAnyDep_ret_iff [DecidableRel G.graph.Adj]
    (depL : ∀ u : Fin n, List (Fin (G.leftNeighbors u).length)) (k : ℕ) (hk : k ≤ n) :
    (G.checkAnyDep depL k hk).ret = true ↔
      ∃ v : Fin n, v.val < k ∧ 0 < (depL v).length := by
  induction k with
  | zero => simp [checkAnyDep]
  | succ k ih =>
    simp only [checkAnyDep, TimeM.ret_bind, TimeM.ret_pure, Bool.or_eq_true, decide_eq_true_eq,
      ih (Nat.le_of_succ_le hk)]
    constructor
    · rintro (⟨v, hv, hpos⟩ | hpos)
      · exact ⟨v, by omega, hpos⟩
      · exact ⟨⟨k, hk⟩, by dsimp only; omega, hpos⟩
    · rintro ⟨v, hv, hpos⟩
      by_cases hvk : v.val = k
      · right; have : v = ⟨k, hk⟩ := Fin.ext hvk; subst this; exact hpos
      · left; exact ⟨v, by omega, hpos⟩

private lemma exists_semDepLeft_pos_iff [DecidableRel G.graph.Adj] :
    (∃ v : Fin n, 0 < (G.semDepLeftIdxs v).length) ↔ 1 ≤ G.maxDepDegree := by
  constructor
  · rintro ⟨v, hpos⟩
    have h1 := G.length_semDepLeft_add_right v
    have h2 := G.depDegree_le_maxDepDegree v
    omega
  · intro hδ
    by_contra hall
    push Not at hall
    have hzero : ∀ u w : Fin n, ¬ G.dependentGraph.Adj u w := by
      intro u w hadj
      rcases lt_trichotomy u w with hlt | rfl | hgt
      · have hle := hall w
        have hmem : G.leftIdx u w hlt (G.dependentGraph_le hadj) ∈ G.semDepLeftIdxs w := by
          rw [G.mem_semDepLeftIdxs w]; simpa [G.getElem_leftIdx] using hadj
        have := List.length_pos_of_mem hmem; omega
      · exact G.dependentGraph.loopless.irrefl u hadj
      · have hle := hall u
        have hmem : G.leftIdx w u hgt (G.dependentGraph_le hadj.symm) ∈ G.semDepLeftIdxs u := by
          rw [G.mem_semDepLeftIdxs u]; simpa [G.getElem_leftIdx] using hadj.symm
        have := List.length_pos_of_mem hmem; omega
    have h0 : G.maxDepDegree ≤ 0 :=
      G.maxDepDegree_le_of_forall_depDegree_le fun v => by
        rw [G.depDegree_eq_card_filter v]
        have hemp : (@Finset.filter (Fin n) (fun u => G.dependentGraph.Adj v u)
            (fun _ => Classical.propDecidable _) Finset.univ) = ∅ := by
          ext u; simp [hzero v u]
        rw [hemp]; simp
    omega

/-- **Theorem 3**: General FPT dynamic programming algorithm solving
vertical link length minimization from a precomputed `AugmentedChart G` in
`O(Δ ^ (3 * δ) * δ * n)` time (dispatching the `δ = 0` no-dependent-link case to
`solveBarNoDL`). -/
noncomputable def solveGeneralFPTFromAug [DecidableRel G.graph.Adj] (aug : AugmentedChart G) :
    TimeM ℕ ℝ := do
  let (depL, depR) ← G.buildDepIdxs aug
  let hasDep ← G.checkAnyDep depL n le_rfl
  if hasDep then do
    let T ← G.dependentNiceTree aug
    let tbl ← G.runNiceTreeDP aug depL depR T
    if hroot : T.bag = ∅ then
      pure (tbl fun v => nomatch (by rw [hroot] at v; exact Finset.notMem_empty v.val v.2 : False))
    else
      pure 0
  else
    sumOverFin (fun j => G.solveBarNoDL aug j) n le_rfl

/-- Unconditional correctness of `solveGeneralFPTFromAug` for every chart `G` and valid
`AugmentedChart G`. -/
theorem solveGeneralFPTFromAug_correct [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) :
    (G.solveGeneralFPTFromAug aug).ret = G.minVerticalLength := by
  unfold solveGeneralFPTFromAug
  simp only [TimeM.ret_bind]
  have hdep := G.buildDepIdxs_ret hc
  rw [hdep]
  dsimp only
  by_cases hδ : 1 ≤ G.maxDepDegree
  · have htrue : (G.checkAnyDep G.semDepLeftIdxs n le_rfl).ret = true := by
      rw [G.checkAnyDep_ret_iff]
      obtain ⟨v, hv⟩ := G.exists_semDepLeft_pos_iff.2 hδ
      exact ⟨v, v.isLt, hv⟩
    rw [ite_eq_left htrue, TimeM.ret_bind, TimeM.ret_bind]
    obtain ⟨N, htree, _, hcard, _, _⟩ := G.dependentNiceTree_spec hc
    rw [← htree, dite_eq_left N.bag_root, TimeM.ret_pure]
    have hspec := (G.runNiceTreeDP_spec hc hδ N.tree (G.subtreeCoversAdj_root N) hcard).1
    rw [hspec, G.treeOpt_root N]
  · have hfalse : (G.checkAnyDep G.semDepLeftIdxs n le_rfl).ret ≠ true := by
      intro ht
      rw [G.checkAnyDep_ret_iff] at ht
      obtain ⟨v, _, hv⟩ := ht
      exact hδ (G.exists_semDepLeft_pos_iff.1 ⟨v, hv⟩)
    rw [ite_eq_right hfalse, sumOverFin_ret]
    have hnodep : G.dependentGraph = ⊥ := by
      ext u w
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      have hpos : 1 ≤ G.depDegree u := by
        rw [G.depDegree_eq_card_filter u]
        exact Finset.card_pos.2 ⟨w, by simp [hadj]⟩
      have := G.depDegree_le_maxDepDegree u
      omega
    rw [G.minVerticalLength_eq_sum_bars_of_no_dep hnodep]
    refine Finset.sum_congr rfl fun j _ => G.solveBarNoDL_ret hc j

/-- **Theorem 3**: Running time of `solveGeneralFPTFromAug` is
`O(Δ ^ (3 * δ) * δ * n)` (`≤ 535 * (Δ ^ (3 * δ) * δ * n)` ticks whenever `1 ≤ δ`). -/
theorem solveGeneralFPTFromAug_time_le [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (hδ : 1 ≤ G.maxDepDegree) :
    (G.solveGeneralFPTFromAug aug).time ≤
      535 * (G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree * n) := by
  have hΔ : 1 ≤ G.maxDegree := hδ.trans G.maxDepDegree_le_maxDegree
  have hn : 1 ≤ n := by
    obtain ⟨v, _⟩ := G.exists_semDepLeft_pos_iff.2 hδ
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
  have h2m : 2 * G.numEdges ≤ G.maxDegree * n := by
    rw [← G.sum_degrees_eq_two_mul_numEdges]
    calc
      ∑ v : Fin n, G.graph.degree v ≤ ∑ _v : Fin n, G.maxDegree :=
        Finset.sum_le_sum fun v _ => G.degree_le_maxDegree v
      _ = G.maxDegree * n := by simp [Nat.mul_comm]
  have hΔ_le : G.maxDegree ≤ G.maxDegree ^ (3 * G.maxDepDegree) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hΔ (show 1 ≤ 3 * G.maxDepDegree by omega)
  have h1_le : 1 ≤ G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree :=
    Nat.mul_pos (Nat.one_le_pow _ _ hΔ) hδ
  have hΔ_le_prod : G.maxDegree ≤ G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree :=
    hΔ_le.trans (Nat.le_mul_of_pos_right _ hδ)
  have h2m_le : 2 * G.numEdges ≤
      G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree * n :=
    h2m.trans (Nat.mul_le_mul_right n hΔ_le_prod)
  unfold solveGeneralFPTFromAug
  simp only [TimeM.time_bind]
  have hdep_t := G.buildDepIdxs_time aug
  have hdep_r := G.buildDepIdxs_ret hc
  rw [hdep_t, hdep_r]
  dsimp only
  have hchk_t := G.checkAnyDep_time G.semDepLeftIdxs n le_rfl
  have htrue : (G.checkAnyDep G.semDepLeftIdxs n le_rfl).ret = true := by
    rw [G.checkAnyDep_ret_iff]
    obtain ⟨v, hv⟩ := G.exists_semDepLeft_pos_iff.2 hδ
    exact ⟨v, v.isLt, hv⟩
  rw [hchk_t, ite_eq_left htrue, TimeM.time_bind, TimeM.time_bind]
  obtain ⟨N, htree, _, hcard, hsize, hnt_t⟩ := G.dependentNiceTree_spec hc
  rw [← htree, dite_eq_left N.bag_root, TimeM.time_pure, add_zero]
  have hdp_t := (G.runNiceTreeDP_spec hc hδ N.tree (G.subtreeCoversAdj_root N) hcard).2
  have hsize_le : N.tree.size ≤ 8 * n := by
    change N.size ≤ 8 * n at *
    omega
  have hdp_bound : N.tree.size * (65 * (G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree)) ≤
      520 * (G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree * n) := by
    calc
      _ ≤ (8 * n) * (65 * (G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree)) :=
        Nat.mul_le_mul_right _ hsize_le
      _ = 520 * (G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree * n) := by ring
  nlinarith

/-- End-to-end general FPT algorithm including `augmentChart` preprocessing. -/
noncomputable def solveGeneralFPT [DecidableRel G.graph.Adj] : TimeM ℕ ℝ :=
  if n = 0 then
    pure 0
  else do
    let aug ← G.augmentChart
    G.solveGeneralFPTFromAug aug

/-- Unconditional correctness of `solveGeneralFPT`: returns `G.minVerticalLength`. -/
theorem solveGeneralFPT_correct [DecidableRel G.graph.Adj] :
    G.solveGeneralFPT.ret = G.minVerticalLength := by
  unfold solveGeneralFPT
  split_ifs with hn0
  · subst hn0
    rw [TimeM.ret_pure]
    have hnodep : G.dependentGraph = ⊥ := by ext u; exact Fin.elim0 u
    rw [G.minVerticalLength_eq_sum_bars_of_no_dep hnodep]
    simp
  · simp only [TimeM.ret_bind]
    exact G.solveGeneralFPTFromAug_correct (G.augmentChart_correct (by omega))

/-- End-to-end running time of `solveGeneralFPT`:
`O(min(n^2, n + m log n) + Δ ^ (3 * δ) * δ * n)`. -/
theorem solveGeneralFPT_time_le [DecidableRel G.graph.Adj] (hδ : 1 ≤ G.maxDepDegree) :
    G.solveGeneralFPT.time ≤
      7 * min (n ^ 2) (n + G.numEdges * (Nat.clog 2 n + 1)) +
      535 * (G.maxDegree ^ (3 * G.maxDepDegree) * G.maxDepDegree * n) := by
  have hn : 1 ≤ n := by
    obtain ⟨v, _⟩ := G.exists_semDepLeft_pos_iff.2 hδ
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
  unfold solveGeneralFPT
  rw [ite_eq_right (by omega : n ≠ 0), TimeM.time_bind]
  exact Nat.add_le_add (G.augmentChart_time_le hn)
    (G.solveGeneralFPTFromAug_time_le (G.augmentChart_correct hn) hδ)

end LinkedBarChart

end Papers.arxiv_2511_16812
