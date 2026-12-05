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

public import Papers.arxiv_2511_16812.ForestPlusDP
public import Papers.arxiv_2511_16812.ForestPlusLower
public import Papers.arxiv_2511_16812.ForestPlusUpperR
public import Papers.arxiv_2511_16812.ForestPlusUpperL
public import Papers.arxiv_2511_16812.SpanningForest

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Per-Bar DP Table Algorithms and Correctness for Theorem 2 (`ForestPlusTables`)

Implements the metered `TimeM ℕ` per-bar algorithms for Section 4 of `arXiv:2511.16812` on a
maximal spanning forest `F = G.spanningForest addedAdl` extending `G.nadlGraph`:

- `lookupIsNonFAdl`, `lookupIsNonFAdlLeft`, `lookupSeamAdl`: `O(1)` non-`F` ADL predicates and
  crossing-cost lookups (`≤ 4` ticks).
- `computeMinMaxBar`, `computeUpperRightMin`, `computeUpperLeftMax`: `O(deg(B))` subtree extreme
  and suffix-extreme arrays.
- `computeLowerTablePlus`, `computeUpperRightTablePlus`, `computeUpperLeftTablePlus`:
  `O(deg(B) M^4)` implementations of `D_↓` and `D_↑` via `gridMergeDPTop`, with exact agreement
  proofs against `lowerOptPlus`, `upperRightOptPlus`, and `upperLeftOptPlus`.
-/

public section

open Cslib.Algorithms.Lean SimpleGraph

namespace Papers.arxiv_2511_16812

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-! ### 1. Constant-Time Non-`F` ADL Checks and Seam Cost Lookups -/

/-- Constant-time (`2` ticks) check whether `{u, u + 1}` is a non-`F` ADL for
`F = G.spanningForest addedAdl`. -/
def lookupIsNonFAdl [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (u : Fin n) : TimeM ℕ Bool :=
  if hu : u.val + 1 < n then
    if G.graph.Adj u ⟨u.val + 1, hu⟩ then do
      let isInd ← G.lookupLinkType aug u ⟨u.val + 1, hu⟩
      TimeM.tick 1
      pure (!isInd && !(addedAdl u))
    else do TimeM.tick 2; pure false
  else do TimeM.tick 2; pure false

/-- Time bound for `lookupIsNonFAdl` (`= 2` ticks). -/
lemma lookupIsNonFAdl_time [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (u : Fin n) :
    (G.lookupIsNonFAdl aug addedAdl u).time = 2 := by
  unfold lookupIsNonFAdl
  split_ifs <;> simp [G.lookupLinkType_time]

/-- Exact correctness of `lookupIsNonFAdl` against `IsNonFAdl (G.spanningForest addedAdl)`. -/
lemma lookupIsNonFAdl_ret_iff [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (addedAdl : Fin n → Bool) (u : Fin n) :
    (G.lookupIsNonFAdl aug addedAdl u).ret = true ↔
      G.IsNonFAdl (G.spanningForest addedAdl) u := by
  unfold lookupIsNonFAdl
  rw [G.isNonFAdl_iff]
  split_ifs with hu hadj
  · simp only [TimeM.ret_bind, TimeM.ret_pure, Bool.and_eq_true, Bool.not_eq_true']
    have hlt : u < ⟨u.val + 1, hu⟩ := by change u.val < u.val + 1; omega
    have hlk := (G.lookup_correct_and_const_time hc).1 u ⟨u.val + 1, hu⟩ hlt hadj
    have hnot_nadl : ¬ G.nadlGraph.Adj u ⟨u.val + 1, hu⟩ := by
      intro h; exact (G.nadlGraph_adj_iff.1 h).2 (Or.inl rfl)
    have hF_iff : (G.spanningForest addedAdl).Adj u ⟨u.val + 1, hu⟩ ↔ addedAdl u = true := by
      rw [G.spanningForest_adj_iff]
      constructor
      · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
        · exact (hnot_nadl h).elim
        · exact h
        · change u.val + 1 + 1 = u.val at h; omega
      · intro h; exact Or.inr (Or.inl ⟨rfl, h⟩)
    constructor
    · rintro ⟨hind_f, hadd_f⟩
      refine ⟨hu, G.adlGraph_adj_iff.2 ⟨?_, Or.inl rfl⟩, fun hF => by
        rw [hF_iff.1 hF] at hadd_f; cases hadd_f⟩
      exact (G.dependentGraph_adj_iff_not_indep hlt).2 ⟨hadj, fun hind => by
        rw [hlk.1.2 hind] at hind_f; cases hind_f⟩
    · rintro ⟨_, hadl, hnF⟩
      have hdep := (G.adlGraph_adj_iff.1 hadl).1
      have hni := ((G.dependentGraph_adj_iff_not_indep hlt).1 hdep).2
      constructor
      · cases h : (G.lookupLinkType aug u ⟨u.val + 1, hu⟩).ret
        · rfl
        · exact (hni (hlk.1.1 h)).elim
      · cases h : addedAdl u
        · rfl
        · exact (hnF (hF_iff.2 h)).elim
  · simp only [TimeM.ret_bind, TimeM.ret_pure, Bool.false_eq_true, false_iff]
    rintro ⟨_, hadl, _⟩
    exact hadj (G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1)
  · simp only [TimeM.ret_bind, TimeM.ret_pure, Bool.false_eq_true, false_iff]
    rintro ⟨hu', _, _⟩
    exact hu hu'

/-- Constant-time (`2` ticks) check whether `{v - 1, v}` is a non-`F` ADL. -/
def lookupIsNonFAdlLeft [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (v : Fin n) : TimeM ℕ Bool :=
  if hv : 0 < v.val then
    G.lookupIsNonFAdl aug addedAdl ⟨v.val - 1, by omega⟩
  else do TimeM.tick 2; pure false

/-- Time bound for `lookupIsNonFAdlLeft` (`= 2` ticks). -/
lemma lookupIsNonFAdlLeft_time [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (v : Fin n) :
    (G.lookupIsNonFAdlLeft aug addedAdl v).time = 2 := by
  unfold lookupIsNonFAdlLeft
  split_ifs
  · exact G.lookupIsNonFAdl_time aug addedAdl _
  · simp

/-- Exact correctness of `lookupIsNonFAdlLeft` against `IsNonFAdlLeft`. -/
lemma lookupIsNonFAdlLeft_ret_iff [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (addedAdl : Fin n → Bool) (v : Fin n) :
    (G.lookupIsNonFAdlLeft aug addedAdl v).ret = true ↔
      G.IsNonFAdlLeft (G.spanningForest addedAdl) v := by
  unfold lookupIsNonFAdlLeft
  rw [G.isNonFAdlLeft_iff]
  split_ifs with hv
  · rw [G.lookupIsNonFAdl_ret_iff hc]
    exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩
  · simp only [TimeM.ret_bind, TimeM.ret_pure, Bool.false_eq_true, false_iff]
    rintro ⟨hv', _⟩; exact hv hv'

/-- Constant-time (`≤ 4` ticks) lookup of the crossing cost `seamAdlCost F u x y` for
`F = G.spanningForest addedAdl`. -/
noncomputable def lookupSeamAdl [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (u : Fin n) (x y : ℕ) : TimeM ℕ ℝ :=
  if hu : u.val + 1 < n then
    if hadj : G.graph.Adj u ⟨u.val + 1, hu⟩ then do
      let isInd ← G.lookupLinkType aug u ⟨u.val + 1, hu⟩
      if !isInd && !(addedAdl u) then
        G.lookupDepLambda aug u ⟨u.val + 1, hu⟩ (by change u.val < u.val + 1; omega) hadj x y
      else
        pure 0
    else do TimeM.tick 1; pure 0
  else do TimeM.tick 1; pure 0

/-- Time bound for `lookupSeamAdl` (`≤ 4` ticks). -/
lemma lookupSeamAdl_time_le [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (u : Fin n) (x y : ℕ) :
    (G.lookupSeamAdl aug addedAdl u x y).time ≤ 4 := by
  unfold lookupSeamAdl
  split_ifs with hu hadj
  · simp only [TimeM.time_bind, G.lookupLinkType_time]
    split_ifs
    · rw [G.lookupDepLambda_time]
    · simp
  · simp
  · simp

/-- Exact return value of `lookupSeamAdl` against `seamAdlCost`. -/
lemma lookupSeamAdl_ret [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (addedAdl : Fin n → Bool) (u : Fin n) (x y : ℕ) :
    (G.lookupSeamAdl aug addedAdl u x y).ret =
      G.seamAdlCost (G.spanningForest addedAdl) u x y := by
  have hcheck := G.lookupIsNonFAdl_ret_iff hc addedAdl u
  by_cases hnf : G.IsNonFAdl (G.spanningForest addedAdl) u
  · obtain ⟨hu, hadl, hnF⟩ := (G.isNonFAdl_iff _ u).1 hnf
    have hadj : G.graph.Adj u ⟨u.val + 1, hu⟩ :=
      G.dependentGraph_le (G.adlGraph_adj_iff.1 hadl).1
    have hlt : u < ⟨u.val + 1, hu⟩ := by change u.val < u.val + 1; omega
    have htrue : (G.lookupIsNonFAdl aug addedAdl u).ret = true := hcheck.2 hnf
    unfold lookupIsNonFAdl at htrue
    rw [dite_eq_left hu, ite_eq_left hadj] at htrue
    simp only [TimeM.ret_bind, TimeM.ret_pure] at htrue
    unfold lookupSeamAdl
    rw [dite_eq_left hu, dite_eq_left hadj]
    simp only [TimeM.ret_bind]
    rw [ite_eq_left htrue,
      ((G.lookup_correct_and_const_time hc).2.1 u ⟨u.val + 1, hu⟩ hlt hadj x y).1,
      G.seamAdlCost_pos hu hadl hnF]
  · rw [G.seamAdlCost_neg hnf]
    have hfalse : (G.lookupIsNonFAdl aug addedAdl u).ret ≠ true := fun h => hnf (hcheck.1 h)
    unfold lookupSeamAdl
    split_ifs with hu hadj
    · simp only [TimeM.ret_bind]
      unfold lookupIsNonFAdl at hfalse
      rw [dite_eq_left hu, ite_eq_left hadj] at hfalse
      simp only [TimeM.ret_bind, TimeM.ret_pure] at hfalse
      rw [ite_eq_right hfalse, TimeM.ret_pure]
    · simp
    · simp

/-! ### 2. `O(deg(B))` Subtree Extreme and Suffix-Extreme Arrays -/

private def minLeftLoop [DecidableRel G.graph.Adj] (parent : Fin n → Option (Fin n))
    (minS : Fin n → Fin n) (B : Fin n) :
    (k : ℕ) → k ≤ (G.leftNeighbors B).length → Fin n → TimeM ℕ (Fin n)
  | 0, _, acc => pure acc
  | k + 1, hk, acc => do
    let prev ← minLeftLoop parent minS B k (Nat.le_of_succ_le hk) acc
    TimeM.tick 1
    let c := (G.leftNeighbors B)[k]'hk
    if parent c = some B then pure (min prev (minS c)) else pure prev

private def maxRightLoop [DecidableRel G.graph.Adj] (parent : Fin n → Option (Fin n))
    (maxS : Fin n → Fin n) (B : Fin n) :
    (k : ℕ) → k ≤ (G.rightNeighbors B).length → Fin n → TimeM ℕ (Fin n)
  | 0, _, acc => pure acc
  | k + 1, hk, acc => do
    let prev ← maxRightLoop parent maxS B k (Nat.le_of_succ_le hk) acc
    TimeM.tick 1
    let d := (G.rightNeighbors B)[k]'hk
    if parent d = some B then pure (max prev (maxS d)) else pure prev

/-- Computes `(minSubtree rf B, maxSubtree rf B)` from child values `(minS, maxS)` in
`deg(B)` ticks. -/
def computeMinMaxBar [DecidableRel G.graph.Adj] (parent : Fin n → Option (Fin n))
    (minS maxS : Fin n → Fin n) (B : Fin n) : TimeM ℕ (Fin n × Fin n) := do
  let mn ← minLeftLoop G parent minS B (G.leftNeighbors B).length le_rfl B
  let mx ← maxRightLoop G parent maxS B (G.rightNeighbors B).length le_rfl B
  pure (mn, mx)

/-- Exact time of `computeMinMaxBar`: `G.graph.degree B` ticks. -/
lemma computeMinMaxBar_time [DecidableRel G.graph.Adj] (parent : Fin n → Option (Fin n))
    (minS maxS : Fin n → Fin n) (B : Fin n) :
    (G.computeMinMaxBar parent minS maxS B).time = G.graph.degree B := by
  have hL : ∀ k hk acc, (minLeftLoop G parent minS B k hk acc).time = k := by
    intro k
    induction k with
    | zero => intro _ _; simp [minLeftLoop]
    | succ k ih =>
      intro hk acc
      simp only [minLeftLoop, TimeM.time_bind, TimeM.time_tick, ih (Nat.le_of_succ_le hk)]
      split_ifs <;> simp
  have hR : ∀ k hk acc, (maxRightLoop G parent maxS B k hk acc).time = k := by
    intro k
    induction k with
    | zero => intro _ _; simp [maxRightLoop]
    | succ k ih =>
      intro hk acc
      simp only [maxRightLoop, TimeM.time_bind, TimeM.time_tick, ih (Nat.le_of_succ_le hk)]
      split_ifs <;> simp
  simp only [computeMinMaxBar, TimeM.time_bind, TimeM.time_pure, add_zero, hL, hR]
  exact G.length_left_add_right B

/-- Exact correctness of `computeMinMaxBar` against `(minSubtree rf B, maxSubtree rf B)`. -/
lemma computeMinMaxBar_ret [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    {minS maxS : Fin n → Fin n} (B : Fin n)
    (hmin : ∀ c, rf.parent c = some B → minS c = minSubtree rf c)
    (hmax : ∀ d, rf.parent d = some B → maxS d = maxSubtree rf d) :
    (G.computeMinMaxBar rf.parent minS maxS B).ret = (minSubtree rf B, maxSubtree rf B) := by
  have hL_spec : ∀ (k : ℕ) (hk : k ≤ (G.leftNeighbors B).length),
      (minLeftLoop G rf.parent minS B k hk B).ret ∈ insert B (G.leftChildVerts rf B k) ∧
      ∀ z ∈ insert B (G.leftChildVerts rf B k),
        (minLeftLoop G rf.parent minS B k hk B).ret ≤ z := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [minLeftLoop, G.leftChildVerts_zero]
    | succ k ih =>
      intro hk
      have ⟨hmem_p, hle_p⟩ := ih (Nat.le_of_succ_le hk)
      simp only [minLeftLoop, TimeM.ret_bind]
      set c := (G.leftNeighbors B)[k]'hk
      by_cases hpar : rf.parent c = some B
      · rw [ite_eq_left hpar, TimeM.ret_pure, hmin c hpar]
        have hU := G.leftChildVerts_succ_of_child rf B hk hpar
        constructor
        · rcases min_choice (minLeftLoop G rf.parent minS B k (Nat.le_of_succ_le hk) B).ret
              (minSubtree rf c) with h1 | h2
          · rw [h1]
            rcases Finset.mem_insert.1 hmem_p with hB | hL
            · exact Finset.mem_insert.2 (Or.inl hB)
            · exact Finset.mem_insert.2 (Or.inr (hU ▸ Finset.mem_union_right _ hL))
          · rw [h2]
            exact Finset.mem_insert.2
              (Or.inr (hU ▸ Finset.mem_union_left _ (minSubtree_mem rf c)))
        · intro z hz
          rcases Finset.mem_insert.1 hz with hzB | hzL
          · rw [hzB]; exact min_le_of_left_le (hle_p B (Finset.mem_insert_self _ _))
          · rw [hU, Finset.mem_union] at hzL
            rcases hzL with hzc | hzp
            · exact min_le_of_right_le (minSubtree_le rf hzc)
            · exact min_le_of_left_le (hle_p z (Finset.mem_insert_of_mem hzp))
      · rw [ite_eq_right hpar, TimeM.ret_pure, G.leftChildVerts_succ_of_not_child rf B hk hpar]
        exact ⟨hmem_p, hle_p⟩
  have hR_spec : ∀ (k : ℕ) (hk : k ≤ (G.rightNeighbors B).length),
      (maxRightLoop G rf.parent maxS B k hk B).ret ∈ insert B (G.rightChildVerts rf B k) ∧
      ∀ z ∈ insert B (G.rightChildVerts rf B k),
        z ≤ (maxRightLoop G rf.parent maxS B k hk B).ret := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [maxRightLoop, G.rightChildVerts_zero]
    | succ k ih =>
      intro hk
      have ⟨hmem_p, hle_p⟩ := ih (Nat.le_of_succ_le hk)
      simp only [maxRightLoop, TimeM.ret_bind]
      set d := (G.rightNeighbors B)[k]'hk
      by_cases hpar : rf.parent d = some B
      · rw [ite_eq_left hpar, TimeM.ret_pure, hmax d hpar]
        have hU := G.rightChildVerts_succ_of_child rf B hk hpar
        constructor
        · rcases max_choice (maxRightLoop G rf.parent maxS B k (Nat.le_of_succ_le hk) B).ret
              (maxSubtree rf d) with h1 | h2
          · rw [h1]
            rcases Finset.mem_insert.1 hmem_p with hB | hR
            · exact Finset.mem_insert.2 (Or.inl hB)
            · exact Finset.mem_insert.2 (Or.inr (hU ▸ Finset.mem_union_left _ hR))
          · rw [h2]
            exact Finset.mem_insert.2
              (Or.inr (hU ▸ Finset.mem_union_right _ (maxSubtree_mem rf d)))
        · intro z hz
          rcases Finset.mem_insert.1 hz with hzB | hzR
          · rw [hzB]; exact le_max_of_le_left (hle_p B (Finset.mem_insert_self _ _))
          · rw [hU, Finset.mem_union] at hzR
            rcases hzR with hzp | hzd
            · exact le_max_of_le_left (hle_p z (Finset.mem_insert_of_mem hzp))
            · exact le_max_of_le_right (le_maxSubtree rf hzd)
      · rw [ite_eq_right hpar, TimeM.ret_pure, G.rightChildVerts_succ_of_not_child rf B hk hpar]
        exact ⟨hmem_p, hle_p⟩
  have hsub_L :
      insert B (G.leftChildVerts rf B (G.leftNeighbors B).length) ⊆ rf.subtreeVerts B := by
    intro z hz
    rcases Finset.mem_insert.1 hz with hzB | hzL
    · rw [hzB]; exact rf.self_mem_subtreeVerts B
    · rw [G.mem_leftChildVerts] at hzL
      obtain ⟨i, ⟨_, hpi⟩, hzi⟩ := hzL
      exact rf.subtreeVerts_subset_of_parent hpi hzi
  have hsub_R :
      insert B (G.rightChildVerts rf B (G.rightNeighbors B).length) ⊆ rf.subtreeVerts B := by
    intro z hz
    rcases Finset.mem_insert.1 hz with hzB | hzR
    · rw [hzB]; exact rf.self_mem_subtreeVerts B
    · rw [G.mem_rightChildVerts] at hzR
      obtain ⟨j, ⟨_, hpj⟩, hzj⟩ := hzR
      exact rf.subtreeVerts_subset_of_parent hpj hzj
  simp only [computeMinMaxBar, TimeM.ret_bind, TimeM.ret_pure]
  ext1
  · dsimp only
    obtain ⟨hmem, hle⟩ := hL_spec (G.leftNeighbors B).length le_rfl
    apply le_antisymm
    · have hm := minSubtree_mem rf B
      rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hm with hB | ⟨c, hc, hmc⟩
      · rw [hB]; exact hle B (Finset.mem_insert_self _ _)
      · have hpc := (rf.mem_children_iff B c).1 hc
        have hadj := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc))
        rcases lt_trichotomy c B with hlt | heq | hgt
        · refine hle _ (Finset.mem_insert_of_mem ((G.mem_leftChildVerts rf B _).2
            ⟨G.leftIdx c B hlt hadj.symm, ⟨Fin.isLt _, ?_⟩, ?_⟩))
          · simpa [G.getElem_leftIdx] using hpc
          · simpa [G.getElem_leftIdx] using hmc
        · exact (G.graph.ne_of_adj hadj heq.symm).elim
        · have hB_lt := G.child_subtreeVerts_gt hF_dep rf hc hgt hmc
          exact (hle B (Finset.mem_insert_self _ _)).trans hB_lt.le
    · exact minSubtree_le rf (hsub_L hmem)
  · dsimp only
    obtain ⟨hmem, hle⟩ := hR_spec (G.rightNeighbors B).length le_rfl
    apply le_antisymm
    · exact le_maxSubtree rf (hsub_R hmem)
    · have hm := maxSubtree_mem rf B
      rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hm with hB | ⟨c, hc, hmc⟩
      · rw [hB]; exact hle B (Finset.mem_insert_self _ _)
      · have hpc := (rf.mem_children_iff B c).1 hc
        have hadj := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc))
        rcases lt_trichotomy c B with hlt | heq | hgt
        · have hlt_B := G.child_subtreeVerts_lt hF_dep rf hc hlt hmc
          exact hlt_B.le.trans (hle B (Finset.mem_insert_self _ _))
        · exact (G.graph.ne_of_adj hadj heq.symm).elim
        · refine hle _ (Finset.mem_insert_of_mem ((G.mem_rightChildVerts rf B _).2
            ⟨G.rightIdx B c hgt hadj, ⟨Fin.isLt _, ?_⟩, ?_⟩))
          · simpa [G.getElem_rightIdx] using hpc
          · simpa [G.getElem_rightIdx] using hmc

private def upperRightMinLoop [DecidableRel G.graph.Adj] (parent : Fin n → Option (Fin n))
    (minS : Fin n → Fin n) (B : Fin n) :
    (r : ℕ) → r ≤ (G.rightNeighbors B).length →
      TimeM ℕ (Fin ((G.rightNeighbors B).length + 1) → Option (Fin n))
  | 0, _ => pure fun _ => none
  | r + 1, hr => do
    let prev ← upperRightMinLoop parent minS B r (Nat.le_of_succ_le hr)
    TimeM.tick 1
    let j := (G.rightNeighbors B).length - (r + 1)
    let d := (G.rightNeighbors B)[j]'(by omega)
    let val := if parent d = some B then some (minS d) else prev ⟨j + 1, by omega⟩
    pure fun k => if k.val = j then val else prev k

/-- Precomputes the suffix minimums of `upperRightVerts rf B k` for all `k : Fin (|R_B| + 1)` in
`|R_B|` ticks. -/
def computeUpperRightMin [DecidableRel G.graph.Adj] (parent : Fin n → Option (Fin n))
    (minS : Fin n → Fin n) (B : Fin n) :
    TimeM ℕ (Fin ((G.rightNeighbors B).length + 1) → Option (Fin n)) :=
  upperRightMinLoop G parent minS B (G.rightNeighbors B).length le_rfl

/-- Exact time of `computeUpperRightMin`: `|R_B|` ticks. -/
lemma computeUpperRightMin_time [DecidableRel G.graph.Adj] (parent : Fin n → Option (Fin n))
    (minS : Fin n → Fin n) (B : Fin n) :
    (G.computeUpperRightMin parent minS B).time = (G.rightNeighbors B).length := by
  have haux : ∀ r hr, (upperRightMinLoop G parent minS B r hr).time = r := by
    intro r
    induction r with
    | zero => intro _; simp [upperRightMinLoop]
    | succ r ih =>
      intro hr
      simp only [upperRightMinLoop, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
        ih (Nat.le_of_succ_le hr)]
  exact haux _ le_rfl

/-- Exact specification of `computeUpperRightMin`: `suffR k = none` iff `upperRightVerts B k = ∅`,
and `suffR k = some w` iff `upperRightVerts B k` is nonempty with minimum `w`. -/
lemma computeUpperRightMin_spec [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F) {minS : Fin n → Fin n} (B : Fin n)
    (hmin : ∀ d, rf.parent d = some B → minS d = minSubtree rf d)
    (k : Fin ((G.rightNeighbors B).length + 1)) :
    ((G.computeUpperRightMin rf.parent minS B).ret k = none ↔
      G.upperRightVerts rf B k.val = ∅) ∧
    (∀ w, (G.computeUpperRightMin rf.parent minS B).ret k = some w ↔
      ∃ hne : (G.upperRightVerts rf B k.val).Nonempty,
        (G.upperRightVerts rf B k.val).min' hne = w) := by
  have haux : ∀ (r : ℕ) (hr : r ≤ (G.rightNeighbors B).length)
      (k : Fin ((G.rightNeighbors B).length + 1)),
      (G.rightNeighbors B).length - r ≤ k.val →
      ((upperRightMinLoop G rf.parent minS B r hr).ret k = none ↔
        G.upperRightVerts rf B k.val = ∅) ∧
      (∀ w, (upperRightMinLoop G rf.parent minS B r hr).ret k = some w ↔
        ∃ hne : (G.upperRightVerts rf B k.val).Nonempty,
          (G.upperRightVerts rf B k.val).min' hne = w) := by
    intro r
    induction r with
    | zero =>
      intro _ k hk
      have hk_eq : k.val = (G.rightNeighbors B).length := by have := k.isLt; omega
      have hemp : G.upperRightVerts rf B k.val = ∅ := by
        ext x; simp only [G.mem_upperRightVerts, Finset.notMem_empty, iff_false]
        rintro ⟨j, ⟨hj, _⟩, _⟩; have := j.isLt; omega
      simp [upperRightMinLoop, hemp]
    | succ r ih =>
      intro hr k hk
      simp only [upperRightMinLoop, TimeM.ret_bind, TimeM.ret_pure]
      set j := (G.rightNeighbors B).length - (r + 1)
      have hj_lt : j < (G.rightNeighbors B).length := by omega
      have hj1 : j + 1 = (G.rightNeighbors B).length - r := by omega
      by_cases hkj : k.val = j
      · rw [ite_eq_left hkj]
        set d := (G.rightNeighbors B)[j]'hj_lt
        by_cases hpar : rf.parent d = some B
        · rw [ite_eq_left hpar, hmin d hpar]
          have hU := G.upperRightVerts_pred_of_child rf B hj_lt hpar
          have hne : (G.upperRightVerts rf B j).Nonempty :=
            ⟨d, hU ▸ Finset.mem_union_left _ (rf.self_mem_subtreeVerts d)⟩
          have hmin_eq : (G.upperRightVerts rf B j).min' hne = minSubtree rf d := by
            apply le_antisymm
            · exact Finset.min'_le _ _ (hU ▸ Finset.mem_union_left _ (minSubtree_mem rf d))
            · refine Finset.le_min' _ _ _ fun z hz => ?_
              rw [hU, Finset.mem_union] at hz
              rcases hz with hzd | hzr
              · exact minSubtree_le rf hzd
              · exact (G.rightChild_lt_upperRight hF_dep rf B hj_lt hpar
                  (minSubtree_mem rf d) hzr).le
          rw [hkj]
          refine ⟨by simp [Finset.nonempty_iff_ne_empty.1 hne], fun w => ?_⟩
          constructor
          · intro h; exact ⟨hne, hmin_eq.trans (Option.some.inj h)⟩
          · rintro ⟨_, hw⟩; rw [← hw, hmin_eq]
        · rw [ite_eq_right hpar]
          have hU := G.upperRightVerts_pred_of_not_child rf B hj_lt hpar
          have hprev := ih (Nat.le_of_succ_le hr) ⟨j + 1, by omega⟩ (by simp [hj1])
          rw [hkj, hU]
          exact hprev
      · rw [ite_eq_right hkj]
        exact ih (Nat.le_of_succ_le hr) k (by omega)
  exact haux (G.rightNeighbors B).length le_rfl k (by omega)

private def upperLeftMaxLoop [DecidableRel G.graph.Adj] (parent : Fin n → Option (Fin n))
    (maxS : Fin n → Fin n) (B : Fin n) :
    (r : ℕ) → r ≤ (G.leftNeighbors B).length →
      TimeM ℕ (Fin ((G.leftNeighbors B).length + 1) → Option (Fin n))
  | 0, _ => pure fun _ => none
  | r + 1, hr => do
    let prev ← upperLeftMaxLoop parent maxS B r (Nat.le_of_succ_le hr)
    TimeM.tick 1
    let i := (G.leftNeighbors B).length - (r + 1)
    let c := (G.leftNeighbors B)[i]'(by omega)
    let val := if parent c = some B then some (maxS c) else prev ⟨i + 1, by omega⟩
    pure fun k => if k.val = i then val else prev k

/-- Precomputes the suffix maximums of `upperLeftVerts rf B k` for all `k : Fin (|L_B| + 1)` in
`|L_B|` ticks. -/
def computeUpperLeftMax [DecidableRel G.graph.Adj] (parent : Fin n → Option (Fin n))
    (maxS : Fin n → Fin n) (B : Fin n) :
    TimeM ℕ (Fin ((G.leftNeighbors B).length + 1) → Option (Fin n)) :=
  upperLeftMaxLoop G parent maxS B (G.leftNeighbors B).length le_rfl

/-- Exact time of `computeUpperLeftMax`: `|L_B|` ticks. -/
lemma computeUpperLeftMax_time [DecidableRel G.graph.Adj] (parent : Fin n → Option (Fin n))
    (maxS : Fin n → Fin n) (B : Fin n) :
    (G.computeUpperLeftMax parent maxS B).time = (G.leftNeighbors B).length := by
  have haux : ∀ r hr, (upperLeftMaxLoop G parent maxS B r hr).time = r := by
    intro r
    induction r with
    | zero => intro _; simp [upperLeftMaxLoop]
    | succ r ih =>
      intro hr
      simp only [upperLeftMaxLoop, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
        ih (Nat.le_of_succ_le hr)]
  exact haux _ le_rfl

/-- Exact specification of `computeUpperLeftMax`: `suffL k = none` iff `upperLeftVerts B k = ∅`,
and `suffL k = some w` iff `upperLeftVerts B k` is nonempty with maximum `w`. -/
lemma computeUpperLeftMax_spec [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F) {maxS : Fin n → Fin n} (B : Fin n)
    (hmax : ∀ c, rf.parent c = some B → maxS c = maxSubtree rf c)
    (k : Fin ((G.leftNeighbors B).length + 1)) :
    ((G.computeUpperLeftMax rf.parent maxS B).ret k = none ↔
      G.upperLeftVerts rf B k.val = ∅) ∧
    (∀ w, (G.computeUpperLeftMax rf.parent maxS B).ret k = some w ↔
      ∃ hne : (G.upperLeftVerts rf B k.val).Nonempty,
        (G.upperLeftVerts rf B k.val).max' hne = w) := by
  have haux : ∀ (r : ℕ) (hr : r ≤ (G.leftNeighbors B).length)
      (k : Fin ((G.leftNeighbors B).length + 1)),
      (G.leftNeighbors B).length - r ≤ k.val →
      ((upperLeftMaxLoop G rf.parent maxS B r hr).ret k = none ↔
        G.upperLeftVerts rf B k.val = ∅) ∧
      (∀ w, (upperLeftMaxLoop G rf.parent maxS B r hr).ret k = some w ↔
        ∃ hne : (G.upperLeftVerts rf B k.val).Nonempty,
          (G.upperLeftVerts rf B k.val).max' hne = w) := by
    intro r
    induction r with
    | zero =>
      intro _ k hk
      have hk_eq : k.val = (G.leftNeighbors B).length := by have := k.isLt; omega
      have hemp : G.upperLeftVerts rf B k.val = ∅ := by
        ext x; simp only [G.mem_upperLeftVerts, Finset.notMem_empty, iff_false]
        rintro ⟨j, ⟨hj, _⟩, _⟩; have := j.isLt; omega
      simp [upperLeftMaxLoop, hemp]
    | succ r ih =>
      intro hr k hk
      simp only [upperLeftMaxLoop, TimeM.ret_bind, TimeM.ret_pure]
      set i := (G.leftNeighbors B).length - (r + 1)
      have hi_lt : i < (G.leftNeighbors B).length := by omega
      have hi1 : i + 1 = (G.leftNeighbors B).length - r := by omega
      by_cases hki : k.val = i
      · rw [ite_eq_left hki]
        set c := (G.leftNeighbors B)[i]'hi_lt
        by_cases hpar : rf.parent c = some B
        · rw [ite_eq_left hpar, hmax c hpar]
          have hU := G.upperLeftVerts_pred_of_child rf B hi_lt hpar
          have hne : (G.upperLeftVerts rf B i).Nonempty :=
            ⟨c, hU ▸ Finset.mem_union_right _ (rf.self_mem_subtreeVerts c)⟩
          have hmax_eq : (G.upperLeftVerts rf B i).max' hne = maxSubtree rf c := by
            apply le_antisymm
            · refine Finset.max'_le _ _ _ fun z hz => ?_
              rw [hU, Finset.mem_union] at hz
              rcases hz with hzl | hzc
              · exact (G.upperLeft_lt_leftChild hF_dep rf B hi_lt hpar hzl
                  (maxSubtree_mem rf c)).le
              · exact le_maxSubtree rf hzc
            · exact Finset.le_max' _ _ (hU ▸ Finset.mem_union_right _ (maxSubtree_mem rf c))
          rw [hki]
          refine ⟨by simp [Finset.nonempty_iff_ne_empty.1 hne], fun w => ?_⟩
          constructor
          · intro h; exact ⟨hne, hmax_eq.trans (Option.some.inj h)⟩
          · rintro ⟨_, hw⟩; rw [← hw, hmax_eq]
        · rw [ite_eq_right hpar]
          have hU := G.upperLeftVerts_pred_of_not_child rf B hi_lt hpar
          have hprev := ih (Nat.le_of_succ_le hr) ⟨i + 1, by omega⟩ (by simp [hi1])
          rw [hki, hU]
          exact hprev
      · rw [ite_eq_right hki]
        exact ih (Nat.le_of_succ_le hr) k (by omega)
  exact haux (G.leftNeighbors B).length le_rfl k (by omega)

/-! ### 3. Lower Table `D_↓` Computation -/

private noncomputable def lowerStepL [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (parent : Fin n → Option (Fin n))
    (P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (maxS : Fin n → Fin n) (B : Fin n)
    (p : Fin (G.leftNeighbors B).length) (q : Fin ((G.rightNeighbors B).length + 1))
    (prev : Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :
    TimeM ℕ (Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :=
  let c := (G.leftNeighbors B)[p.val]
  if parent c = some B then
    have hcB := G.mem_leftNeighbors.1 (List.getElem_mem p.isLt)
    stepJoinChildLeftTop (G.maxDegree + 1) (Nat.succ_pos _) (G.leftNeighbors c).length
      (fun χ x' => G.lookupSeamAdl aug addedAdl (maxS c) χ.val x'.val)
      (fun k' => G.lookupDepLambda aug c B hcB.1 hcB.2 k'.val q.val)
      (fun k' => P c k'.val) prev
  else if p.val = 0 then do
    let isAdl ← G.lookupIsNonFAdlLeft aug addedAdl B
    if isAdl then
      stepOpenAdlLeftTop (G.maxDegree + 1) (Nat.succ_pos _) q.val prev
    else
      stepIndepTop (G.maxDegree + 1) (G.lookupIndepCostL aug B p q.val) prev
  else
    stepIndepTop (G.maxDegree + 1) (G.lookupIndepCostL aug B p q.val) prev

private noncomputable def lowerStepR [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (parent : Fin n → Option (Fin n))
    (P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (minS : Fin n → Fin n) (B : Fin n)
    (q : Fin (G.rightNeighbors B).length) (p : Fin ((G.leftNeighbors B).length + 1))
    (prev : Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :
    TimeM ℕ (Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :=
  let d := (G.rightNeighbors B)[q.val]
  if parent d = some B then
    have hBd := G.mem_rightNeighbors.1 (List.getElem_mem q.isLt)
    let seamIdx : Fin n := ⟨(minS d).val - 1, by have := (minS d).isLt; omega⟩
    stepJoinChildRightTop (G.maxDegree + 1) (Nat.succ_pos _) (G.rightNeighbors d).length
      (fun y' χ => G.lookupSeamAdl aug addedAdl seamIdx y'.val χ.val)
      (fun k' => G.lookupDepLambda aug B d hBd.1 hBd.2 p.val k'.val)
      (fun k' => P d k'.val) prev
  else if q.val = 0 then do
    let isAdl ← G.lookupIsNonFAdl aug addedAdl B
    if isAdl then
      stepOpenAdlRightTop (G.maxDegree + 1) (Nat.succ_pos _) p.val prev
    else
      stepIndepTop (G.maxDegree + 1) (G.lookupIndepCostR aug B q p.val) prev
  else
    stepIndepTop (G.maxDegree + 1) (G.lookupIndepCostR aug B q p.val) prev

/-- Computes the lower DP table `D_↓` at bar `B` via `gridMergeDPTop`. -/
noncomputable def computeLowerTablePlus [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (parent : Fin n → Option (Fin n))
    (P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (minS maxS : Fin n → Fin n) (B : Fin n) :
    TimeM ℕ (Fin ((G.leftNeighbors B).length + 1) → Fin ((G.rightNeighbors B).length + 1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :=
  gridMergeDPTop (G.leftNeighbors B).length (G.rightNeighbors B).length (G.maxDegree + 1)
    (G.lowerStepL aug addedAdl parent P maxS B)
    (G.lowerStepR aug addedAdl parent P minS B)

/-- Time bound for `computeLowerTablePlus`:
`≤ (a + 1) * (b + 1) * (29 * M^3)` where `M = G.maxDegree + 1`. -/
theorem computeLowerTablePlus_time_le [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (parent : Fin n → Option (Fin n))
    (P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (minS maxS : Fin n → Fin n) (B : Fin n) :
    let M := G.maxDegree + 1
    (G.computeLowerTablePlus aug addedAdl parent P minS maxS B).time ≤
      ((G.leftNeighbors B).length + 1) * ((G.rightNeighbors B).length + 1) * (29 * M * M * M) := by
  intro M
  have hMeq : G.maxDegree + 1 = M := rfl
  have hM1 : 1 ≤ M := Nat.succ_pos _
  have hM2_le : M * M ≤ M * M * M := Nat.le_mul_of_pos_right _ hM1
  have hL : ∀ p q tbl,
      (G.lowerStepL aug addedAdl parent P maxS B p q tbl).time ≤ 14 * M * M * M := by
    intro p q tbl
    unfold lowerStepL
    dsimp only
    split_ifs with hpar hp0
    · have hlen : (G.leftNeighbors (G.leftNeighbors B)[p.val]).length + 1 ≤ M := by
        have := G.length_left_add_right (G.leftNeighbors B)[p.val]
        have := G.degree_le_maxDegree (G.leftNeighbors B)[p.val]
        omega
      exact stepJoinChildLeftTop_time_le M (Nat.succ_pos _) _ hlen
        _ (fun _ _ => G.lookupSeamAdl_time_le aug addedAdl _ _ _)
        _ (fun _ => by rw [G.lookupDepLambda_time]; omega) _ tbl
    · simp only [TimeM.time_bind, G.lookupIsNonFAdlLeft_time]
      split_ifs
      · rw [stepOpenAdlLeftTop_time, hMeq]; nlinarith
      · rw [stepIndepTop_time, G.lookupIndepCostL_time, hMeq]; nlinarith
    · rw [stepIndepTop_time, G.lookupIndepCostL_time, hMeq]; nlinarith
  have hR : ∀ q p tbl,
      (G.lowerStepR aug addedAdl parent P minS B q p tbl).time ≤ 14 * M * M * M := by
    intro q p tbl
    unfold lowerStepR
    dsimp only
    split_ifs with hpar hq0
    · have hlen : (G.rightNeighbors (G.rightNeighbors B)[q.val]).length + 1 ≤ M := by
        have := G.length_left_add_right (G.rightNeighbors B)[q.val]
        have := G.degree_le_maxDegree (G.rightNeighbors B)[q.val]
        omega
      exact stepJoinChildRightTop_time_le M (Nat.succ_pos _) _ hlen
        _ (fun _ _ => G.lookupSeamAdl_time_le aug addedAdl _ _ _)
        _ (fun _ => by rw [G.lookupDepLambda_time]; omega) _ tbl
    · simp only [TimeM.time_bind, G.lookupIsNonFAdl_time]
      split_ifs
      · rw [stepOpenAdlRightTop_time, hMeq]; nlinarith
      · rw [stepIndepTop_time, G.lookupIndepCostR_time, hMeq]; nlinarith
    · rw [stepIndepTop_time, G.lookupIndepCostR_time, hMeq]; nlinarith
  have hdp := gridMergeDPTop_time_le _ _ hL hR
  exact hdp.trans (Nat.mul_le_mul_left _ (by rw [hMeq]; nlinarith))

/-- Exact correctness of `computeLowerTablePlus` against `lowerOptPlus`. -/
theorem computeLowerTablePlus_ret [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (addedAdl : Fin n → Bool)
    (hF_nadl : G.nadlGraph ≤ G.spanningForest addedAdl)
    (hF_dep : G.spanningForest addedAdl ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b →
      (G.spanningForest addedAdl).Reachable a b)
    (rf : RootedForest (G.spanningForest addedAdl))
    {P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ}
    {minS maxS : Fin n → Fin n} (B : Fin n)
    (hP : ∀ c, rf.parent c = some B →
      ∀ k ≤ G.parentPosBoundPlus c B, ∀ l r, P c k l r = G.subtreeOptPlus hF_dep rf c k l r)
    (hmin : ∀ c, rf.parent c = some B → minS c = minSubtree rf c)
    (hmax : ∀ c, rf.parent c = some B → maxS c = maxSubtree rf c)
    (p : Fin ((G.leftNeighbors B).length + 1)) (q : Fin ((G.rightNeighbors B).length + 1))
    (x y : Fin (G.maxDegree + 1)) :
    (G.computeLowerTablePlus aug addedAdl rf.parent P minS maxS B).ret p q x y =
      G.lowerOptPlus hF_dep rf B p q x y := by
  have hlk := G.lookup_correct_and_const_time hc
  have hstepL : ∀ (i : Fin (G.leftNeighbors B).length)
      (j : Fin ((G.rightNeighbors B).length + 1)) (x y : Fin (G.maxDegree + 1)),
      G.lowerPushLOpt hF_dep rf B i j x y =
        (G.lowerStepL aug addedAdl rf.parent P maxS B i j
          (G.lowerOptPlus hF_dep rf B i.castSucc j)).ret x y := by
    intro i j x y
    unfold lowerStepL
    set c := (G.leftNeighbors B)[i.val]
    by_cases hpar : rf.parent c = some B
    · rw [ite_eq_left hpar, stepJoinChildLeftTop_ret,
        G.lowerPushLOpt_child hF_nadl hF_dep hF_reach rf B i j hpar]
      refine finsetInfTop_congr rfl fun χ _ => congrArg₂ (· + ·) ?_ ?_
      · refine finsetInfTop_congr rfl fun x' _ => ?_
        rw [G.lookupSeamAdl_ret hc, hmax c hpar]
      · refine finsetInfTop_congr rfl fun k' _ => ?_
        have hk' : k'.val ≤ G.parentPosBoundPlus c B := by
          rw [G.parentPosBoundPlus_of_gt (G.mem_leftNeighbors.1 (List.getElem_mem i.isLt)).1]
          exact Nat.le_of_lt_succ k'.isLt
        rw [hP c hpar k'.val hk', (hlk.2.1 c B _ _ k'.val j.val).1]
    · rw [ite_eq_right hpar]
      by_cases hi0 : i.val = 0
      · rw [ite_eq_left hi0]; simp only [TimeM.ret_bind]
        by_cases hnfl : G.IsNonFAdlLeft (G.spanningForest addedAdl) B
        · have htr := (G.lookupIsNonFAdlLeft_ret_iff hc addedAdl B).2 hnfl
          rw [ite_eq_left htr, stepOpenAdlLeftTop_ret,
            G.lowerPushLOpt_openAdl hF_dep rf B i j hi0 hnfl]
        · have hfa : (G.lookupIsNonFAdlLeft aug addedAdl B).ret ≠ true :=
            fun h => hnfl ((G.lookupIsNonFAdlLeft_ret_iff hc addedAdl B).1 h)
          rw [ite_eq_right hfa, stepIndepTop_ret, (hlk.2.2.1 B i j.val).1,
            G.lowerPushLOpt_indep hF_dep rf B i j hpar (fun h => hnfl h.2)]
      · rw [ite_eq_right hi0, stepIndepTop_ret, (hlk.2.2.1 B i j.val).1,
          G.lowerPushLOpt_indep hF_dep rf B i j hpar (fun h => hi0 h.1)]
  have hstepR : ∀ (j : Fin (G.rightNeighbors B).length)
      (i : Fin ((G.leftNeighbors B).length + 1)) (x y : Fin (G.maxDegree + 1)),
      G.lowerPushROpt hF_dep rf B i j x y =
        (G.lowerStepR aug addedAdl rf.parent P minS B j i
          (G.lowerOptPlus hF_dep rf B i j.castSucc)).ret x y := by
    intro j i x y
    unfold lowerStepR
    set d := (G.rightNeighbors B)[j.val]
    by_cases hpar : rf.parent d = some B
    · rw [ite_eq_left hpar, stepJoinChildRightTop_ret,
        G.lowerPushROpt_child hF_nadl hF_dep hF_reach rf B i j hpar]
      refine finsetInfTop_congr rfl fun χ _ => congrArg₂ (· + ·) ?_ ?_
      · refine finsetInfTop_congr rfl fun y' _ => ?_
        rw [G.lookupSeamAdl_ret hc]
        have hidx : (⟨(minS d).val - 1, by have := (minS d).isLt; omega⟩ : Fin n) =
            ⟨(minSubtree rf d).val - 1, by have := (minSubtree rf d).isLt; omega⟩ := by
          apply Fin.ext; simp [hmin d hpar]
        rw [hidx]
      · refine finsetInfTop_congr rfl fun k' _ => ?_
        have hk' : k'.val ≤ G.parentPosBoundPlus d B := by
          rw [G.parentPosBoundPlus_of_lt (G.mem_rightNeighbors.1 (List.getElem_mem j.isLt)).1]
          exact Nat.le_of_lt_succ k'.isLt
        rw [hP d hpar k'.val hk', (hlk.2.1 B d _ _ i.val k'.val).1]
    · rw [ite_eq_right hpar]
      by_cases hj0 : j.val = 0
      · rw [ite_eq_left hj0]; simp only [TimeM.ret_bind]
        by_cases hnf : G.IsNonFAdl (G.spanningForest addedAdl) B
        · have htr := (G.lookupIsNonFAdl_ret_iff hc addedAdl B).2 hnf
          rw [ite_eq_left htr, stepOpenAdlRightTop_ret,
            G.lowerPushROpt_openAdl hF_dep rf B i j hj0 hnf]
        · have hfa : (G.lookupIsNonFAdl aug addedAdl B).ret ≠ true :=
            fun h => hnf ((G.lookupIsNonFAdl_ret_iff hc addedAdl B).1 h)
          rw [ite_eq_right hfa, stepIndepTop_ret, (hlk.2.2.2 B j i.val).1,
            G.lowerPushROpt_indep hF_dep rf B i j hpar (fun h => hnf h.2)]
      · rw [ite_eq_right hj0, stepIndepTop_ret, (hlk.2.2.2 B j i.val).1,
          G.lowerPushROpt_indep hF_dep rf B i j hpar (fun h => hj0 h.1)]
  exact gridMergeDPTop_ret_eq _ _ (G.lowerOptPlus hF_dep rf B)
    (G.lowerOptPlus_zero_zero hF_dep rf B)
    (fun j x y => (G.lowerOptPlus_zero_succ hF_dep rf B j x y).trans (hstepR j 0 x y))
    (fun i x y => (G.lowerOptPlus_succ_zero hF_dep rf B i x y).trans (hstepL i 0 x y))
    (fun i j x y => by
      rw [G.lowerOptPlus_succ_succ hF_dep rf B i j x y, hstepL i j.succ x y, hstepR j i.succ x y])
    p q x y

/-! ### 4. Upper-Right Table `D_↑` (`P < B`) Computation -/

private noncomputable def upperRightStepL [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (B : Fin n) {a' : ℕ} (ha' : a' ≤ (G.leftNeighbors B).length)
    (rL : Fin a') (rR : Fin ((G.rightNeighbors B).length + 1))
    (prev : Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :
    TimeM ℕ (Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :=
  let i : Fin (G.leftNeighbors B).length :=
    ⟨(G.leftNeighbors B).length - (rL.val + 1), by have := rL.isLt; omega⟩
  stepIndepTop (G.maxDegree + 1)
    (G.lookupIndepCostL aug B i ((G.rightNeighbors B).length - rR.val)) prev

private noncomputable def upperRightStepR [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (parent : Fin n → Option (Fin n))
    (P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (maxS : Fin n → Fin n) (B : Fin n)
    (suffR : Fin ((G.rightNeighbors B).length + 1) → Option (Fin n))
    {a' : ℕ}
    (rR : Fin (G.rightNeighbors B).length) (rL : Fin (a' + 1))
    (prev : Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :
    TimeM ℕ (Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :=
  let j := (G.rightNeighbors B).length - (rR.val + 1)
  have hj : j < (G.rightNeighbors B).length := by have := rR.isLt; omega
  let d := (G.rightNeighbors B)[j]'hj
  let posL := (G.leftNeighbors B).length - rL.val
  if parent d = some B then
    have hBd := G.mem_rightNeighbors.1 (List.getElem_mem hj)
    match suffR ⟨(G.rightNeighbors B).length - rR.val, by omega⟩ with
    | some _ =>
      stepJoinChildLeftTop (G.maxDegree + 1) (Nat.succ_pos _) (G.rightNeighbors d).length
        (fun χ x' => G.lookupSeamAdl aug addedAdl (maxS d) χ.val x'.val)
        (fun k' => G.lookupDepLambda aug B d hBd.1 hBd.2 posL k'.val)
        (fun k' => P d k'.val) prev
    | none =>
      stepFirstChildTop (G.maxDegree + 1) (Nat.succ_pos _) (G.rightNeighbors d).length
        (fun k' => G.lookupDepLambda aug B d hBd.1 hBd.2 posL k'.val)
        (fun k' => P d k'.val) prev
  else if hj0 : j = 0 then do
    let isAdl ← G.lookupIsNonFAdl aug addedAdl B
    if isAdl then
      match suffR ⟨1, by omega⟩ with
      | some _ =>
        stepCloseAdlLeftTop (G.maxDegree + 1) (Nat.succ_pos _)
          (fun x' => G.lookupSeamAdl aug addedAdl B posL x'.val) prev
      | none =>
        stepOpenAdlRightTop (G.maxDegree + 1) (Nat.succ_pos _) posL prev
    else
      stepIndepTop (G.maxDegree + 1) (G.lookupIndepCostR aug B ⟨j, hj⟩ posL) prev
  else
    stepIndepTop (G.maxDegree + 1) (G.lookupIndepCostR aug B ⟨j, hj⟩ posL) prev

/-- Computes the upper-right DP table `D_↑` (`P < B`) at bar `B` via `gridMergeDPTop`. -/
noncomputable def computeUpperRightTablePlus [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (parent : Fin n → Option (Fin n))
    (P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (maxS : Fin n → Fin n) (B : Fin n)
    (suffR : Fin ((G.rightNeighbors B).length + 1) → Option (Fin n))
    {a' : ℕ} (ha' : a' ≤ (G.leftNeighbors B).length) :
    TimeM ℕ (Fin (a' + 1) → Fin ((G.rightNeighbors B).length + 1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :=
  gridMergeDPTop a' (G.rightNeighbors B).length (G.maxDegree + 1)
    (G.upperRightStepL aug B ha')
    (G.upperRightStepR aug addedAdl parent P maxS B suffR)

/-- Time bound for `computeUpperRightTablePlus`: `≤ (a' + 1) * (b + 1) * (29 * M^3)`. -/
theorem computeUpperRightTablePlus_time_le [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (parent : Fin n → Option (Fin n))
    (P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (maxS : Fin n → Fin n) (B : Fin n)
    (suffR : Fin ((G.rightNeighbors B).length + 1) → Option (Fin n))
    {a' : ℕ} (ha' : a' ≤ (G.leftNeighbors B).length) :
    let M := G.maxDegree + 1
    (G.computeUpperRightTablePlus aug addedAdl parent P maxS B suffR ha').time ≤
      (a' + 1) * ((G.rightNeighbors B).length + 1) * (29 * M * M * M) := by
  intro M
  have hMeq : G.maxDegree + 1 = M := rfl
  have hM1 : 1 ≤ M := Nat.succ_pos _
  have hM2_le : M * M ≤ M * M * M := Nat.le_mul_of_pos_right _ hM1
  have hL : ∀ rL rR tbl, (G.upperRightStepL aug B ha' rL rR tbl).time ≤ 14 * M * M * M := by
    intro rL rR tbl
    unfold upperRightStepL
    rw [stepIndepTop_time, G.lookupIndepCostL_time, hMeq]; nlinarith
  have hR : ∀ rR rL tbl,
      (G.upperRightStepR aug addedAdl parent P maxS B suffR (a' := a') rR rL tbl).time ≤
        14 * M * M * M := by
    intro rR rL tbl
    unfold upperRightStepR
    dsimp only
    split_ifs with hpar hj0
    · have hlen : (G.rightNeighbors (G.rightNeighbors B)[(G.rightNeighbors B).length -
          (rR.val + 1)]).length + 1 ≤ M := by
        have := G.length_left_add_right
          (G.rightNeighbors B)[(G.rightNeighbors B).length - (rR.val + 1)]
        have := G.degree_le_maxDegree
          (G.rightNeighbors B)[(G.rightNeighbors B).length - (rR.val + 1)]
        omega
      cases suffR ⟨(G.rightNeighbors B).length - rR.val, by omega⟩ with
      | none =>
        exact (stepFirstChildTop_time_le M (Nat.succ_pos _) _ hlen
          _ (fun _ => by rw [G.lookupDepLambda_time]; omega) _ tbl).trans (by nlinarith)
      | some _ =>
        exact stepJoinChildLeftTop_time_le M (Nat.succ_pos _) _ hlen
          _ (fun _ _ => G.lookupSeamAdl_time_le aug addedAdl _ _ _)
          _ (fun _ => by rw [G.lookupDepLambda_time]; omega) _ tbl
    · simp only [TimeM.time_bind, G.lookupIsNonFAdl_time]
      split_ifs
      · cases suffR ⟨1, by omega⟩ with
        | none => rw [stepOpenAdlRightTop_time, hMeq]; nlinarith
        | some _ =>
          have hcl := stepCloseAdlLeftTop_time_le M (Nat.succ_pos _)
            (fun x' => G.lookupSeamAdl aug addedAdl B ((G.leftNeighbors B).length - rL.val) x'.val)
            (fun x' => G.lookupSeamAdl_time_le aug addedAdl B _ x'.val) tbl
          nlinarith
      · rw [stepIndepTop_time, G.lookupIndepCostR_time, hMeq]; nlinarith
    · rw [stepIndepTop_time, G.lookupIndepCostR_time, hMeq]; nlinarith
  have hdp := gridMergeDPTop_time_le _ _ hL hR
  exact hdp.trans (Nat.mul_le_mul_left _ (by rw [hMeq]; nlinarith))

/-- Exact correctness of `computeUpperRightTablePlus` against `upperRightOptPlus`. -/
theorem computeUpperRightTablePlus_ret [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (addedAdl : Fin n → Bool)
    (hF_nadl : G.nadlGraph ≤ G.spanningForest addedAdl)
    (hF_dep : G.spanningForest addedAdl ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b →
      (G.spanningForest addedAdl).Reachable a b)
    (rf : RootedForest (G.spanningForest addedAdl))
    {P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ}
    {maxS : Fin n → Fin n} (B : Fin n)
    {suffR : Fin ((G.rightNeighbors B).length + 1) → Option (Fin n)}
    (hsuffR : ∀ k, suffR k = none ↔ G.upperRightVerts rf B k.val = ∅)
    (hP : ∀ d, rf.parent d = some B →
      ∀ k ≤ G.parentPosBoundPlus d B, ∀ l r, P d k l r = G.subtreeOptPlus hF_dep rf d k l r)
    (hmax : ∀ d, rf.parent d = some B → maxS d = maxSubtree rf d)
    {a' : ℕ} (ha' : a' ≤ (G.leftNeighbors B).length)
    (rL : Fin (a' + 1)) (rR : Fin ((G.rightNeighbors B).length + 1))
    (x y : Fin (G.maxDegree + 1)) :
    (G.computeUpperRightTablePlus aug addedAdl rf.parent P maxS B suffR ha').ret rL rR x y =
      G.upperRightOptPlus hF_dep rf B ha' rL rR x y := by
  have hlk := G.lookup_correct_and_const_time hc
  have hstepL : ∀ (rL : Fin a') (rR : Fin ((G.rightNeighbors B).length + 1))
      (x y : Fin (G.maxDegree + 1)),
      G.upperRightConsLOpt hF_dep rf B ha' rL rR x y =
        (G.upperRightStepL aug B ha' rL rR
          (G.upperRightOptPlus hF_dep rf B ha' rL.castSucc rR)).ret x y := by
    intro rL rR x y
    unfold upperRightStepL
    rw [stepIndepTop_ret, (hlk.2.2.1 B _ _).1, G.upperRightConsLOpt_eq]
  have hstepR : ∀ (rR : Fin (G.rightNeighbors B).length) (rL : Fin (a' + 1))
      (x y : Fin (G.maxDegree + 1)),
      G.upperRightConsROpt hF_dep rf B ha' rL rR x y =
        (G.upperRightStepR aug addedAdl rf.parent P maxS B suffR rR rL
          (G.upperRightOptPlus hF_dep rf B ha' rL rR.castSucc)).ret x y := by
    intro rR rL x y
    unfold upperRightStepR
    dsimp only
    set j := (G.rightNeighbors B).length - (rR.val + 1)
    have hj : j < (G.rightNeighbors B).length := by have := rR.isLt; omega
    set d := (G.rightNeighbors B)[j]'hj
    by_cases hpar : rf.parent d = some B
    · rw [ite_eq_left hpar]
      cases hs : suffR ⟨(G.rightNeighbors B).length - rR.val, by omega⟩ with
      | none =>
        have hemp : G.upperRightVerts rf B ((G.rightNeighbors B).length - rR.val) = ∅ :=
          (hsuffR ⟨(G.rightNeighbors B).length - rR.val, by omega⟩).1 hs
        rw [stepFirstChildTop_ret, G.upperRightConsROpt_child_empty hF_dep rf B ha' rL rR hpar hemp]
        congr 1
        refine finsetInfTop_congr rfl fun k' _ => ?_
        have hk' : k'.val ≤ G.parentPosBoundPlus d B := by
          rw [G.parentPosBoundPlus_of_lt (G.mem_rightNeighbors.1 (List.getElem_mem hj)).1]
          exact Nat.le_of_lt_succ k'.isLt
        rw [hP d hpar k'.val hk', (hlk.2.1 B d _ _ _ k'.val).1]
      | some w =>
        have hne : (G.upperRightVerts rf B ((G.rightNeighbors B).length - rR.val)).Nonempty :=
          Finset.nonempty_iff_ne_empty.2 fun hemp => by
            have := (hsuffR ⟨(G.rightNeighbors B).length - rR.val, by omega⟩).2 hemp
            rw [hs] at this; cases this
        rw [stepJoinChildLeftTop_ret,
          G.upperRightConsROpt_child_nonempty hF_nadl hF_dep hF_reach rf B ha' rL rR hpar hne]
        refine finsetInfTop_congr rfl fun χ _ => congrArg₂ (· + ·) ?_ ?_
        · refine finsetInfTop_congr rfl fun x' _ => ?_
          rw [G.lookupSeamAdl_ret hc, hmax d hpar]
        · refine finsetInfTop_congr rfl fun k' _ => ?_
          have hk' : k'.val ≤ G.parentPosBoundPlus d B := by
            rw [G.parentPosBoundPlus_of_lt (G.mem_rightNeighbors.1 (List.getElem_mem hj)).1]
            exact Nat.le_of_lt_succ k'.isLt
          rw [hP d hpar k'.val hk', (hlk.2.1 B d _ _ _ k'.val).1]
    · rw [ite_eq_right hpar]
      by_cases hj0 : j = 0
      · rw [dite_eq_left hj0]; simp only [TimeM.ret_bind]
        by_cases hnf : G.IsNonFAdl (G.spanningForest addedAdl) B
        · have htr := (G.lookupIsNonFAdl_ret_iff hc addedAdl B).2 hnf
          rw [ite_eq_left htr]
          cases hs1 : suffR ⟨1, by omega⟩ with
          | none =>
            have hemp : G.upperRightVerts rf B 1 = ∅ := (hsuffR ⟨1, by omega⟩).1 hs1
            rw [stepOpenAdlRightTop_ret,
              G.upperRightConsROpt_openAdl hF_dep rf B ha' rL rR hj0 hnf hemp]
          | some w =>
            have hne : (G.upperRightVerts rf B 1).Nonempty :=
              Finset.nonempty_iff_ne_empty.2 fun hemp => by
                have := (hsuffR ⟨1, by omega⟩).2 hemp
                rw [hs1] at this; cases this
            rw [stepCloseAdlLeftTop_ret,
              G.upperRightConsROpt_closeAdl hF_dep rf B ha' rL rR hj0 hnf hne]
            split_ifs with hx0
            · refine finsetInfTop_congr rfl fun x' _ => ?_
              rw [G.lookupSeamAdl_ret hc]
            · rfl
        · have hfa : (G.lookupIsNonFAdl aug addedAdl B).ret ≠ true :=
            fun h => hnf ((G.lookupIsNonFAdl_ret_iff hc addedAdl B).1 h)
          rw [ite_eq_right hfa, stepIndepTop_ret, (hlk.2.2.2 B ⟨j, hj⟩ _).1,
            G.upperRightConsROpt_indep hF_dep rf B ha' rL rR hpar (fun h => hnf h.2)]
      · rw [dite_eq_right hj0, stepIndepTop_ret, (hlk.2.2.2 B ⟨j, hj⟩ _).1,
          G.upperRightConsROpt_indep hF_dep rf B ha' rL rR hpar (fun h => hj0 h.1)]
  exact gridMergeDPTop_ret_eq _ _ (G.upperRightOptPlus hF_dep rf B ha')
    (G.upperRightOptPlus_zero_zero hF_dep rf B ha')
    (fun j x y => (G.upperRightOptPlus_zero_succ hF_dep rf B ha' j x y).trans (hstepR j 0 x y))
    (fun i x y => (G.upperRightOptPlus_succ_zero hF_dep rf B ha' i x y).trans (hstepL i 0 x y))
    (fun i j x y => by
      rw [G.upperRightOptPlus_succ_succ hF_dep rf B ha' i j x y, hstepL i j.succ x y,
        hstepR j i.succ x y])
    rL rR x y

/-! ### 5. Upper-Left Table `D_↑` (`B < P`) Computation -/

private noncomputable def upperLeftStepR [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (B : Fin n) {b' : ℕ} (hb' : b' ≤ (G.rightNeighbors B).length)
    (rR : Fin b') (rL : Fin ((G.leftNeighbors B).length + 1))
    (prev : Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :
    TimeM ℕ (Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :=
  let j : Fin (G.rightNeighbors B).length :=
    ⟨(G.rightNeighbors B).length - (rR.val + 1), by have := rR.isLt; omega⟩
  stepIndepTop (G.maxDegree + 1)
    (G.lookupIndepCostR aug B j ((G.leftNeighbors B).length - rL.val)) prev

private noncomputable def upperLeftStepL [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (parent : Fin n → Option (Fin n))
    (P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (minS : Fin n → Fin n) (B : Fin n)
    (suffL : Fin ((G.leftNeighbors B).length + 1) → Option (Fin n))
    {b' : ℕ}
    (rL : Fin (G.leftNeighbors B).length) (rR : Fin (b' + 1))
    (prev : Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :
    TimeM ℕ (Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :=
  let i := (G.leftNeighbors B).length - (rL.val + 1)
  have hi : i < (G.leftNeighbors B).length := by have := rL.isLt; omega
  let c := (G.leftNeighbors B)[i]'hi
  let posR := (G.rightNeighbors B).length - rR.val
  if parent c = some B then
    have hcB := G.mem_leftNeighbors.1 (List.getElem_mem hi)
    match suffL ⟨(G.leftNeighbors B).length - rL.val, by omega⟩ with
    | some _ =>
      let seamIdx : Fin n := ⟨(minS c).val - 1, by have := (minS c).isLt; omega⟩
      stepJoinChildRightTop (G.maxDegree + 1) (Nat.succ_pos _) (G.leftNeighbors c).length
        (fun y' χ => G.lookupSeamAdl aug addedAdl seamIdx y'.val χ.val)
        (fun k' => G.lookupDepLambda aug c B hcB.1 hcB.2 k'.val posR)
        (fun k' => P c k'.val) prev
    | none =>
      stepFirstChildTop (G.maxDegree + 1) (Nat.succ_pos _) (G.leftNeighbors c).length
        (fun k' => G.lookupDepLambda aug c B hcB.1 hcB.2 k'.val posR)
        (fun k' => P c k'.val) prev
  else if hi0 : i = 0 then do
    let isAdl ← G.lookupIsNonFAdlLeft aug addedAdl B
    if isAdl then
      match suffL ⟨1, by omega⟩ with
      | some _ =>
        let predB : Fin n := ⟨B.val - 1, by have := B.isLt; omega⟩
        stepCloseAdlRightTop (G.maxDegree + 1) (Nat.succ_pos _)
          (fun y' => G.lookupSeamAdl aug addedAdl predB y'.val posR) prev
      | none =>
        stepOpenAdlLeftTop (G.maxDegree + 1) (Nat.succ_pos _) posR prev
    else
      stepIndepTop (G.maxDegree + 1) (G.lookupIndepCostL aug B ⟨i, hi⟩ posR) prev
  else
    stepIndepTop (G.maxDegree + 1) (G.lookupIndepCostL aug B ⟨i, hi⟩ posR) prev

/-- Computes the upper-left DP table `D_↑` (`B < P`) at bar `B` via `gridMergeDPTop`. -/
noncomputable def computeUpperLeftTablePlus [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (parent : Fin n → Option (Fin n))
    (P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (minS : Fin n → Fin n) (B : Fin n)
    (suffL : Fin ((G.leftNeighbors B).length + 1) → Option (Fin n))
    {b' : ℕ} (hb' : b' ≤ (G.rightNeighbors B).length) :
    TimeM ℕ (Fin ((G.leftNeighbors B).length + 1) → Fin (b' + 1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :=
  gridMergeDPTop (G.leftNeighbors B).length b' (G.maxDegree + 1)
    (G.upperLeftStepL aug addedAdl parent P minS B suffL)
    (G.upperLeftStepR aug B hb')

/-- Time bound for `computeUpperLeftTablePlus`: `≤ (a + 1) * (b' + 1) * (29 * M^3)`. -/
theorem computeUpperLeftTablePlus_time_le [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (parent : Fin n → Option (Fin n))
    (P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (minS : Fin n → Fin n) (B : Fin n)
    (suffL : Fin ((G.leftNeighbors B).length + 1) → Option (Fin n))
    {b' : ℕ} (hb' : b' ≤ (G.rightNeighbors B).length) :
    let M := G.maxDegree + 1
    (G.computeUpperLeftTablePlus aug addedAdl parent P minS B suffL hb').time ≤
      ((G.leftNeighbors B).length + 1) * (b' + 1) * (29 * M * M * M) := by
  intro M
  have hMeq : G.maxDegree + 1 = M := rfl
  have hM1 : 1 ≤ M := Nat.succ_pos _
  have hM2_le : M * M ≤ M * M * M := Nat.le_mul_of_pos_right _ hM1
  have hR : ∀ rR rL tbl, (G.upperLeftStepR aug B hb' rR rL tbl).time ≤ 14 * M * M * M := by
    intro rR rL tbl
    unfold upperLeftStepR
    rw [stepIndepTop_time, G.lookupIndepCostR_time, hMeq]; nlinarith
  have hL : ∀ rL rR tbl,
      (G.upperLeftStepL aug addedAdl parent P minS B suffL (b' := b') rL rR tbl).time ≤
        14 * M * M * M := by
    intro rL rR tbl
    unfold upperLeftStepL
    dsimp only
    split_ifs with hpar hi0
    · have hlen : (G.leftNeighbors (G.leftNeighbors B)[(G.leftNeighbors B).length -
          (rL.val + 1)]).length + 1 ≤ M := by
        have := G.length_left_add_right
          (G.leftNeighbors B)[(G.leftNeighbors B).length - (rL.val + 1)]
        have := G.degree_le_maxDegree
          (G.leftNeighbors B)[(G.leftNeighbors B).length - (rL.val + 1)]
        omega
      cases suffL ⟨(G.leftNeighbors B).length - rL.val, by omega⟩ with
      | none =>
        exact (stepFirstChildTop_time_le M (Nat.succ_pos _) _ hlen
          _ (fun _ => by rw [G.lookupDepLambda_time]; omega) _ tbl).trans (by nlinarith)
      | some _ =>
        exact stepJoinChildRightTop_time_le M (Nat.succ_pos _) _ hlen
          _ (fun _ _ => G.lookupSeamAdl_time_le aug addedAdl _ _ _)
          _ (fun _ => by rw [G.lookupDepLambda_time]; omega) _ tbl
    · simp only [TimeM.time_bind, G.lookupIsNonFAdlLeft_time]
      split_ifs
      · cases suffL ⟨1, by omega⟩ with
        | none => rw [stepOpenAdlLeftTop_time, hMeq]; nlinarith
        | some _ =>
          have hcl := stepCloseAdlRightTop_time_le M (Nat.succ_pos _)
            (fun y' => G.lookupSeamAdl aug addedAdl ⟨B.val - 1, by have := B.isLt; omega⟩ y'.val
              ((G.rightNeighbors B).length - rR.val))
            (fun y' => G.lookupSeamAdl_time_le aug addedAdl _ y'.val _) tbl
          nlinarith
      · rw [stepIndepTop_time, G.lookupIndepCostL_time, hMeq]; nlinarith
    · rw [stepIndepTop_time, G.lookupIndepCostL_time, hMeq]; nlinarith
  have hdp := gridMergeDPTop_time_le _ _ hL hR
  exact hdp.trans (Nat.mul_le_mul_left _ (by rw [hMeq]; nlinarith))

/-- Exact correctness of `computeUpperLeftTablePlus` against `upperLeftOptPlus`. -/
theorem computeUpperLeftTablePlus_ret [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (addedAdl : Fin n → Bool)
    (hF_nadl : G.nadlGraph ≤ G.spanningForest addedAdl)
    (hF_dep : G.spanningForest addedAdl ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b →
      (G.spanningForest addedAdl).Reachable a b)
    (rf : RootedForest (G.spanningForest addedAdl))
    {P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ}
    {minS : Fin n → Fin n} (B : Fin n)
    {suffL : Fin ((G.leftNeighbors B).length + 1) → Option (Fin n)}
    (hsuffL : ∀ k, suffL k = none ↔ G.upperLeftVerts rf B k.val = ∅)
    (hP : ∀ c, rf.parent c = some B →
      ∀ k ≤ G.parentPosBoundPlus c B, ∀ l r, P c k l r = G.subtreeOptPlus hF_dep rf c k l r)
    (hmin : ∀ c, rf.parent c = some B → minS c = minSubtree rf c)
    {b' : ℕ} (hb' : b' ≤ (G.rightNeighbors B).length)
    (rL : Fin ((G.leftNeighbors B).length + 1)) (rR : Fin (b' + 1))
    (x y : Fin (G.maxDegree + 1)) :
    (G.computeUpperLeftTablePlus aug addedAdl rf.parent P minS B suffL hb').ret rL rR x y =
      G.upperLeftOptPlus hF_dep rf B hb' rL rR x y := by
  have hlk := G.lookup_correct_and_const_time hc
  have hstepR : ∀ (rR : Fin b') (rL : Fin ((G.leftNeighbors B).length + 1))
      (x y : Fin (G.maxDegree + 1)),
      G.upperLeftConsROpt hF_dep rf B hb' rL rR x y =
        (G.upperLeftStepR aug B hb' rR rL
          (G.upperLeftOptPlus hF_dep rf B hb' rL rR.castSucc)).ret x y := by
    intro rR rL x y
    unfold upperLeftStepR
    rw [stepIndepTop_ret, (hlk.2.2.2 B _ _).1, G.upperLeftConsROpt_eq]
  have hstepL : ∀ (rL : Fin (G.leftNeighbors B).length) (rR : Fin (b' + 1))
      (x y : Fin (G.maxDegree + 1)),
      G.upperLeftConsLOpt hF_dep rf B hb' rL rR x y =
        (G.upperLeftStepL aug addedAdl rf.parent P minS B suffL rL rR
          (G.upperLeftOptPlus hF_dep rf B hb' rL.castSucc rR)).ret x y := by
    intro rL rR x y
    unfold upperLeftStepL
    dsimp only
    set i := (G.leftNeighbors B).length - (rL.val + 1)
    have hi : i < (G.leftNeighbors B).length := by have := rL.isLt; omega
    set c := (G.leftNeighbors B)[i]'hi
    by_cases hpar : rf.parent c = some B
    · rw [ite_eq_left hpar]
      cases hs : suffL ⟨(G.leftNeighbors B).length - rL.val, by omega⟩ with
      | none =>
        have hemp : G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL.val) = ∅ :=
          (hsuffL ⟨(G.leftNeighbors B).length - rL.val, by omega⟩).1 hs
        rw [stepFirstChildTop_ret, G.upperLeftConsLOpt_child_empty hF_dep rf B hb' rL rR hpar hemp]
        congr 1
        refine finsetInfTop_congr rfl fun k' _ => ?_
        have hk' : k'.val ≤ G.parentPosBoundPlus c B := by
          rw [G.parentPosBoundPlus_of_gt (G.mem_leftNeighbors.1 (List.getElem_mem hi)).1]
          exact Nat.le_of_lt_succ k'.isLt
        rw [hP c hpar k'.val hk', (hlk.2.1 c B _ _ k'.val _).1]
      | some w =>
        have hne : (G.upperLeftVerts rf B ((G.leftNeighbors B).length - rL.val)).Nonempty :=
          Finset.nonempty_iff_ne_empty.2 fun hemp => by
            have := (hsuffL ⟨(G.leftNeighbors B).length - rL.val, by omega⟩).2 hemp
            rw [hs] at this; cases this
        rw [stepJoinChildRightTop_ret,
          G.upperLeftConsLOpt_child_nonempty hF_nadl hF_dep hF_reach rf B hb' rL rR hpar hne]
        refine finsetInfTop_congr rfl fun χ _ => congrArg₂ (· + ·) ?_ ?_
        · refine finsetInfTop_congr rfl fun y' _ => ?_
          rw [G.lookupSeamAdl_ret hc]
          have hidx : (⟨(minS c).val - 1, by have := (minS c).isLt; omega⟩ : Fin n) =
              ⟨(minSubtree rf c).val - 1, by have := (minSubtree rf c).isLt; omega⟩ := by
            apply Fin.ext; simp [hmin c hpar]
          rw [hidx]
        · refine finsetInfTop_congr rfl fun k' _ => ?_
          have hk' : k'.val ≤ G.parentPosBoundPlus c B := by
            rw [G.parentPosBoundPlus_of_gt (G.mem_leftNeighbors.1 (List.getElem_mem hi)).1]
            exact Nat.le_of_lt_succ k'.isLt
          rw [hP c hpar k'.val hk', (hlk.2.1 c B _ _ k'.val _).1]
    · rw [ite_eq_right hpar]
      by_cases hi0 : i = 0
      · rw [dite_eq_left hi0]; simp only [TimeM.ret_bind]
        by_cases hnfl : G.IsNonFAdlLeft (G.spanningForest addedAdl) B
        · have htr := (G.lookupIsNonFAdlLeft_ret_iff hc addedAdl B).2 hnfl
          rw [ite_eq_left htr]
          cases hs1 : suffL ⟨1, by omega⟩ with
          | none =>
            have hemp : G.upperLeftVerts rf B 1 = ∅ := (hsuffL ⟨1, by omega⟩).1 hs1
            rw [stepOpenAdlLeftTop_ret,
              G.upperLeftConsLOpt_openAdl hF_dep rf B hb' rL rR hi0 hnfl hemp]
          | some w =>
            have hne : (G.upperLeftVerts rf B 1).Nonempty :=
              Finset.nonempty_iff_ne_empty.2 fun hemp => by
                have := (hsuffL ⟨1, by omega⟩).2 hemp
                rw [hs1] at this; cases this
            rw [stepCloseAdlRightTop_ret,
              G.upperLeftConsLOpt_closeAdl hF_dep hF_reach rf B hb' rL rR hi0 hnfl hne]
            split_ifs with hy0
            · refine finsetInfTop_congr rfl fun y' _ => ?_
              rw [G.lookupSeamAdl_ret hc]
            · rfl
        · have hfa : (G.lookupIsNonFAdlLeft aug addedAdl B).ret ≠ true :=
            fun h => hnfl ((G.lookupIsNonFAdlLeft_ret_iff hc addedAdl B).1 h)
          rw [ite_eq_right hfa, stepIndepTop_ret, (hlk.2.2.1 B ⟨i, hi⟩ _).1,
            G.upperLeftConsLOpt_indep hF_dep rf B hb' rL rR hpar (fun h => hnfl h.2)]
      · rw [dite_eq_right hi0, stepIndepTop_ret, (hlk.2.2.1 B ⟨i, hi⟩ _).1,
          G.upperLeftConsLOpt_indep hF_dep rf B hb' rL rR hpar (fun h => hi0 h.1)]
  exact gridMergeDPTop_ret_eq _ _ (G.upperLeftOptPlus hF_dep rf B hb')
    (G.upperLeftOptPlus_zero_zero hF_dep rf B hb')
    (fun j x y => (G.upperLeftOptPlus_zero_succ hF_dep rf B hb' j x y).trans (hstepR j 0 x y))
    (fun i x y => (G.upperLeftOptPlus_succ_zero hF_dep rf B hb' i x y).trans (hstepL i 0 x y))
    (fun i j x y => by
      rw [G.upperLeftOptPlus_succ_succ hF_dep rf B hb' i j x y, hstepL i j.succ x y,
        hstepR j i.succ x y])
    rL rR x y

end LinkedBarChart

end Papers.arxiv_2511_16812
