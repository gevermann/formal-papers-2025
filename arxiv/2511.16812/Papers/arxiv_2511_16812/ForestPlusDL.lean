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

public import Papers.arxiv_2511_16812.ForestPlusTables
public import Papers.arxiv_2511_16812.ForestPlusMergeR
public import Papers.arxiv_2511_16812.ForestPlusMergeL

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 2: `O(n^4 m)` DP for a Forest of NADLs

Completes Section 4 of `arXiv:2511.16812` by assembling the parent-split seam alignment tables,
post-order tree DP `processPostOrderPlus`, and end-to-end algorithm `solveForestPlusDL`:

- `LinkedBarChart.combineSeam2DTop`, `mergeLeftParentTable`, `mergeRightParentTable`:
  `O(deg(B) M^3)` parent-split combination tables computing `P(B, k, l, r)`.
- `LinkedBarChart.solveForestPlusDL`: extends `G.nadlGraph` to a maximal spanning forest `F` of
  `G.dependentGraph`, roots each tree at its leftmost bar, and computes the exact global minimum
  vertical link length.
- `LinkedBarChart.solveForestPlusDL_correct`, `solveForestPlusDL_time_le_uncond`,
  `solveForestPlusDL_time_le`: **Theorem 2** — exact correctness and
  `O(n^4 m)` running time whenever the subgraph of non-adjacent dependent links is acyclic.
-/

public section

open Cslib.Algorithms.Lean SimpleGraph

namespace Papers.arxiv_2511_16812

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-! ### 1. Parent-Split Seam Alignment (`O(deg(B) M^3)`) -/

/-- Combines two 2D boundary tables `t1`, `t2` across a single seam ADL in `≤ 8 * M^3` ticks. -/
noncomputable def combineSeam2DTop (M : ℕ) (hM : 0 < M)
    (t1 t2 : Fin M → Fin M → WithTop ℝ)
    (seam : Fin M → Fin M → TimeM ℕ ℝ) : TimeM ℕ (Fin M → Fin M → WithTop ℝ) := do
  let E1 ← evalTable2DTop (fun l bMid =>
    minOverFinSuccTop (d := M - 1) fun aMid => do
      let aFin : Fin M := ⟨aMid.val, by omega⟩
      let w ← seam aFin bMid
      TimeM.tick 1
      pure (t1 l aFin + (w : WithTop ℝ))) M le_rfl
  evalTable2DTop (fun l r =>
    minOverFinSuccTop (d := M - 1) fun bMid => do
      let bFin : Fin M := ⟨bMid.val, by omega⟩
      TimeM.tick 1
      pure (E1 l bFin + t2 bFin r)) M le_rfl

/-- Time bound for `combineSeam2DTop`: `≤ 8 * M^3` when `seam` takes `≤ 4` ticks. -/
lemma combineSeam2DTop_time_le (M : ℕ) (hM : 0 < M)
    (t1 t2 : Fin M → Fin M → WithTop ℝ)
    (seam : Fin M → Fin M → TimeM ℕ ℝ) (hseam : ∀ a b, (seam a b).time ≤ 4) :
    (combineSeam2DTop M hM t1 t2 seam).time ≤ 8 * M * M * M := by
  unfold combineSeam2DTop
  simp only [TimeM.time_bind, evalTable2DTop_time]
  calc
    _ ≤ (∑ _l : Fin M, ∑ _b : Fin M, 6 * M) + ∑ _l : Fin M, ∑ _r : Fin M, 2 * M := by
      refine add_le_add (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun b _ => ?_)
        (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun r _ => ?_)
      · rw [minOverFinSuccTop_time]
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        have hs : ∑ a : Fin (M - 1 + 1), ((seam ⟨a.val, by omega⟩ b).time + 1) ≤ 5 * M := by
          calc
            _ ≤ ∑ _a : Fin (M - 1 + 1), 5 := Finset.sum_le_sum fun a _ => by
              have := hseam ⟨a.val, by omega⟩ b; omega
            _ = (M - 1 + 1) * 5 := by simp
            _ = 5 * M := by omega
        omega
      · rw [minOverFinSuccTop_time]
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
    _ = 8 * M * M * M := by simp; ring

/-- Exact return value of `combineSeam2DTop`. -/
lemma combineSeam2DTop_ret (M : ℕ) (hM : 0 < M)
    (t1 t2 : Fin M → Fin M → WithTop ℝ)
    (seam : Fin M → Fin M → TimeM ℕ ℝ) (l r : Fin M) :
    (combineSeam2DTop M hM t1 t2 seam).ret l r =
      finsetInfTop Finset.univ fun bMid : Fin M =>
        (finsetInfTop Finset.univ fun aMid : Fin M =>
          t1 l aMid + ((seam aMid bMid).ret : WithTop ℝ)) + t2 bMid r := by
  unfold combineSeam2DTop
  set E1 := (evalTable2DTop (fun l bMid =>
    minOverFinSuccTop (d := M - 1) fun aMid => do
      let aFin : Fin M := ⟨aMid.val, by omega⟩
      let w ← seam aFin bMid
      TimeM.tick 1
      pure (t1 l aFin + (w : WithTop ℝ))) M le_rfl).ret
  have hE1 : ∀ bMid : Fin M,
      E1 l bMid = finsetInfTop Finset.univ fun aMid : Fin M =>
        t1 l aMid + ((seam aMid bMid).ret : WithTop ℝ) := by
    intro bMid
    change (evalTable2DTop _ M le_rfl).ret l bMid = _
    rw [evalTable2DTop_ret _ M le_rfl l l.isLt bMid, minOverFinSuccTop_ret]
    apply le_antisymm
    · refine le_finsetInfTop fun aMid _ => ?_
      have hle := finsetInfTop_le (f := fun j : Fin (M - 1 + 1) =>
        (do let aFin : Fin M := ⟨j.val, by omega⟩
            let w ← seam aFin bMid
            TimeM.tick 1
            pure (t1 l aFin + (w : WithTop ℝ))).ret)
        (Finset.mem_univ (⟨aMid.val, by omega⟩ : Fin (M - 1 + 1)))
      simpa [TimeM.ret_bind, TimeM.ret_pure] using hle
    · refine le_finsetInfTop fun j _ => ?_
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      exact finsetInfTop_le (a := (⟨j.val, by omega⟩ : Fin M)) (Finset.mem_univ _)
  simp only [TimeM.ret_bind]
  change (evalTable2DTop (fun l r =>
    minOverFinSuccTop (d := M - 1) fun bMid => do
      let bFin : Fin M := ⟨bMid.val, by omega⟩
      TimeM.tick 1
      pure (E1 l bFin + t2 bFin r)) M le_rfl).ret l r = _
  rw [evalTable2DTop_ret _ M le_rfl l l.isLt r, minOverFinSuccTop_ret]
  apply le_antisymm
  · refine le_finsetInfTop fun bMid _ => ?_
    have hle := finsetInfTop_le (f := fun j : Fin (M - 1 + 1) =>
      (do let bFin : Fin M := ⟨j.val, by omega⟩
          TimeM.tick 1
          pure (E1 l bFin + t2 bFin r)).ret)
      (Finset.mem_univ (⟨bMid.val, by omega⟩ : Fin (M - 1 + 1)))
    simp only [TimeM.ret_bind, TimeM.ret_pure] at hle
    rw [show (⟨bMid.val, by omega⟩ : Fin M) = bMid from Fin.ext rfl, hE1 bMid] at hle
    exact hle
  · refine le_finsetInfTop fun j _ => ?_
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    let bMid : Fin M := ⟨j.val, by omega⟩
    rw [hE1 bMid]
    exact finsetInfTop_le (a := bMid) (Finset.mem_univ _)

private noncomputable def mergeLeftCell [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (B : Fin n)
    (suffR : Fin ((G.rightNeighbors B).length + 1) → Option (Fin n))
    (dLo dUp : Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (k : Fin ((G.rightNeighbors B).length + 1)) :
    TimeM ℕ (Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) := do
  let isAdl ← G.lookupIsNonFAdl aug addedAdl B
  match suffR k with
  | some w =>
    if 0 < k.val then
      let seamIdx : Fin n := ⟨w.val - 1, by have := w.isLt; omega⟩
      combineSeam2DTop (G.maxDegree + 1) (Nat.succ_pos _) dLo dUp
        (fun a b => G.lookupSeamAdl aug addedAdl seamIdx a.val b.val)
    else
      evalTable2DTop (fun l r => do
        TimeM.tick 1
        pure (dLo l ⟨0, Nat.succ_pos _⟩ + dUp ⟨0, Nat.succ_pos _⟩ r))
        (G.maxDegree + 1) le_rfl
  | none =>
    if k.val = 0 ∧ isAdl then
      evalTable2DTop (fun l r => do
        TimeM.tick 1
        pure (dLo l ⟨0, Nat.succ_pos _⟩ + dUp ⟨0, Nat.succ_pos _⟩ r))
        (G.maxDegree + 1) le_rfl
    else
      evalTable2DTop (fun l r => do
        TimeM.tick 1
        pure (dLo l r + dUp ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩))
        (G.maxDegree + 1) le_rfl

private noncomputable def mergeLeftLoop [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (B : Fin n)
    (suffR : Fin ((G.rightNeighbors B).length + 1) → Option (Fin n))
    (pStar : Fin (G.leftNeighbors B).length) {a' : ℕ}
    (dDown : Fin ((G.leftNeighbors B).length + 1) → Fin ((G.rightNeighbors B).length + 1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (dUpR : Fin (a' + 1) → Fin ((G.rightNeighbors B).length + 1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :
    (m : ℕ) → m ≤ (G.rightNeighbors B).length + 1 →
      TimeM ℕ (ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
  | 0, _ => pure fun _ _ _ => ⊤
  | m + 1, hm => do
    let prev ← mergeLeftLoop aug addedAdl B suffR pStar dDown dUpR m (Nat.le_of_succ_le hm)
    let k : Fin ((G.rightNeighbors B).length + 1) := ⟨m, hm⟩
    let rR : Fin ((G.rightNeighbors B).length + 1) :=
      ⟨(G.rightNeighbors B).length - k.val, by omega⟩
    let cell ← G.mergeLeftCell aug addedAdl B suffR (dDown pStar.castSucc k)
      (dUpR (Fin.last a') rR) k
    pure fun j => if j = m then cell else prev j

/-- Computes `P(B, k, l, r)` for a bar `B` with left parent `P < B` from `dDown` and `dUpR` in
`≤ (|R_B| + 1) * (10 * M^3)` ticks. -/
noncomputable def mergeLeftParentTable [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (B : Fin n)
    (suffR : Fin ((G.rightNeighbors B).length + 1) → Option (Fin n))
    (pStar : Fin (G.leftNeighbors B).length) {a' : ℕ}
    (dDown : Fin ((G.leftNeighbors B).length + 1) → Fin ((G.rightNeighbors B).length + 1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (dUpR : Fin (a' + 1) → Fin ((G.rightNeighbors B).length + 1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :
    TimeM ℕ (ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :=
  G.mergeLeftLoop aug addedAdl B suffR pStar dDown dUpR ((G.rightNeighbors B).length + 1) le_rfl

/-- Time bound for `mergeLeftParentTable`: `≤ (|R_B| + 1) * (10 * M^3)`. -/
theorem mergeLeftParentTable_time_le [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (B : Fin n)
    (suffR : Fin ((G.rightNeighbors B).length + 1) → Option (Fin n))
    (pStar : Fin (G.leftNeighbors B).length) {a' : ℕ}
    (dDown : Fin ((G.leftNeighbors B).length + 1) → Fin ((G.rightNeighbors B).length + 1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (dUpR : Fin (a' + 1) → Fin ((G.rightNeighbors B).length + 1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :
    let M := G.maxDegree + 1
    (G.mergeLeftParentTable aug addedAdl B suffR pStar dDown dUpR).time ≤
      ((G.rightNeighbors B).length + 1) * (10 * M * M * M) := by
  intro M
  have hMeq : G.maxDegree + 1 = M := rfl
  have hM1 : 1 ≤ M := Nat.succ_pos _
  have hM2_le : M * M ≤ M * M * M := Nat.le_mul_of_pos_right _ hM1
  have hcell : ∀ dLo dUp k, (G.mergeLeftCell aug addedAdl B suffR dLo dUp k).time ≤
      10 * M * M * M := by
    intro dLo dUp k
    unfold mergeLeftCell
    simp only [TimeM.time_bind, G.lookupIsNonFAdl_time]
    cases suffR k with
    | none =>
      dsimp only
      split_ifs <;>
        (simp only [evalTable2DTop_time, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
          add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          hMeq];
         nlinarith)
    | some w =>
      dsimp only
      split_ifs
      · have hc := combineSeam2DTop_time_le (G.maxDegree + 1) (Nat.succ_pos _) dLo dUp
          (fun a b => G.lookupSeamAdl aug addedAdl ⟨w.val - 1, by have := w.isLt; omega⟩
            a.val b.val)
          (fun a b => G.lookupSeamAdl_time_le aug addedAdl _ a.val b.val)
        refine (Nat.add_le_add_left hc 2).trans ?_
        rw [hMeq]; nlinarith
      · simp only [evalTable2DTop_time, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
          add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          hMeq]
        nlinarith
  have haux : ∀ m hm, (G.mergeLeftLoop aug addedAdl B suffR pStar dDown dUpR m hm).time ≤
      m * (10 * M * M * M) := by
    intro m
    induction m with
    | zero => intro _; simp [mergeLeftLoop]
    | succ m ih =>
      intro hm
      simp only [mergeLeftLoop, TimeM.time_bind, TimeM.time_pure, add_zero]
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := hcell (dDown pStar.castSucc ⟨m, hm⟩)
        (dUpR (Fin.last a') ⟨(G.rightNeighbors B).length - m, by omega⟩) ⟨m, hm⟩
      nlinarith
  exact haux _ le_rfl

/-- Exact correctness of `mergeLeftParentTable` against `subtreeOptPlus` for `P < B`. -/
theorem mergeLeftParentTable_ret [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (addedAdl : Fin n → Bool)
    (hF_nadl : G.nadlGraph ≤ G.spanningForest addedAdl)
    (hF_dep : G.spanningForest addedAdl ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b →
      (G.spanningForest addedAdl).Reachable a b)
    (rf : RootedForest (G.spanningForest addedAdl))
    {B P : Fin n} (hpar : rf.parent B = some P) (hPB : P < B)
    {suffR : Fin ((G.rightNeighbors B).length + 1) → Option (Fin n)}
    (hsuffR : ∀ k, (suffR k = none ↔ G.upperRightVerts rf B k.val = ∅) ∧
      (∀ w, suffR k = some w ↔ ∃ hne : (G.upperRightVerts rf B k.val).Nonempty,
        (G.upperRightVerts rf B k.val).min' hne = w))
    {dDown : Fin ((G.leftNeighbors B).length + 1) → Fin ((G.rightNeighbors B).length + 1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ}
    (hdDown : ∀ p q x y, dDown p q x y = G.lowerOptPlus hF_dep rf B p q x y)
    {dUpR : Fin ((G.leftNeighbors B).length -
        (G.leftIdx P B hPB (G.dependentGraph_le (hF_dep (rf.adj_of_parent hpar)))).val - 1 + 1) →
      Fin ((G.rightNeighbors B).length + 1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ}
    (hdUpR : ∀ rL rR x y, dUpR rL rR x y = G.upperRightOptPlus hF_dep rf B (by omega) rL rR x y)
    (k : Fin ((G.rightNeighbors B).length + 1)) (l r : Fin (G.maxDegree + 1)) :
    let hadj := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpar))
    let pStar := G.leftIdx P B hPB hadj
    (G.mergeLeftParentTable aug addedAdl B suffR pStar dDown dUpR).ret k.val l r =
      G.subtreeOptPlus hF_dep rf B k.val l r := by
  intro hadj pStar
  have hloop_ret : ∀ m hm (j : Fin ((G.rightNeighbors B).length + 1)), j.val < m →
      (G.mergeLeftLoop aug addedAdl B suffR pStar dDown dUpR m hm).ret j.val =
        (G.mergeLeftCell aug addedAdl B suffR (dDown pStar.castSucc j)
          (dUpR (Fin.last _) ⟨(G.rightNeighbors B).length - j.val, by omega⟩) j).ret := by
    intro m
    induction m with
    | zero => intro _ _ hj; omega
    | succ m ih =>
      intro hm j hj
      simp only [mergeLeftLoop, TimeM.ret_bind, TimeM.ret_pure]
      by_cases hjm : j.val = m
      · rw [ite_eq_left hjm]
        have hjeq : j = ⟨m, hm⟩ := Fin.ext hjm
        subst hjeq; rfl
      · rw [ite_eq_right hjm]
        exact ih (Nat.le_of_succ_le hm) j (by omega)
  unfold mergeLeftParentTable
  rw [hloop_ret _ le_rfl k k.isLt,
    G.subtreeOptPlus_eq_merge_left hF_nadl hF_dep hF_reach rf hpar hPB k l r]
  unfold mergeLeftCell
  simp only [TimeM.ret_bind]
  cases hs : suffR k with
  | some w =>
    dsimp only
    obtain ⟨hne, hmin_w⟩ := (hsuffR k).2 w |>.1 hs
    by_cases hkpos : 0 < k.val
    · rw [ite_eq_left hkpos, dite_eq_left ⟨hkpos, hne⟩, combineSeam2DTop_ret]
      refine finsetInfTop_congr rfl fun bMid _ => congrArg₂ (· + ·) ?_ (hdUpR ..)
      refine finsetInfTop_congr rfl fun aMid _ => ?_
      rw [hdDown, G.lookupSeamAdl_ret hc]
      have hidx : (⟨w.val - 1, by have := w.isLt; omega⟩ : Fin n) =
          ⟨((G.upperRightVerts rf B k.val).min' hne).val - 1,
            by have := ((G.upperRightVerts rf B k.val).min' hne).isLt; omega⟩ := by
        apply Fin.ext; simp [hmin_w]
      rw [hidx]
    · rw [ite_eq_right hkpos, dite_eq_right (fun h => hkpos h.1), ite_eq_left (Or.inl hne)]
      rw [evalTable2DTop_ret _ (G.maxDegree + 1) le_rfl l l.isLt r]
      simp only [TimeM.ret_bind, TimeM.ret_pure, hdDown, hdUpR]; rfl
  | none =>
    dsimp only
    have hemp : G.upperRightVerts rf B k.val = ∅ := (hsuffR k).1.1 hs
    have hnot_ne : ¬ (G.upperRightVerts rf B k.val).Nonempty := by rw [hemp]; simp
    rw [dite_eq_right (fun h => hnot_ne h.2)]
    by_cases hcond : k.val = 0 ∧ G.IsNonFAdl (G.spanningForest addedAdl) B
    · have htr : k.val = 0 ∧ (G.lookupIsNonFAdl aug addedAdl B).ret = true :=
        ⟨hcond.1, (G.lookupIsNonFAdl_ret_iff hc addedAdl B).2 hcond.2⟩
      rw [ite_eq_left htr, ite_eq_left (Or.inr hcond),
        evalTable2DTop_ret _ (G.maxDegree + 1) le_rfl l l.isLt r]
      simp only [TimeM.ret_bind, TimeM.ret_pure, hdDown, hdUpR]; rfl
    · have hfa : ¬ (k.val = 0 ∧ (G.lookupIsNonFAdl aug addedAdl B).ret = true) := fun h =>
        hcond ⟨h.1, (G.lookupIsNonFAdl_ret_iff hc addedAdl B).1 h.2⟩
      rw [ite_eq_right hfa, ite_eq_right (fun h => h.elim hnot_ne hcond),
        evalTable2DTop_ret _ (G.maxDegree + 1) le_rfl l l.isLt r]
      simp only [TimeM.ret_bind, TimeM.ret_pure, hdDown, hdUpR]; rfl

private noncomputable def mergeRightCell [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (B : Fin n)
    (suffL : Fin ((G.leftNeighbors B).length + 1) → Option (Fin n))
    (dUp dLo : Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (k : Fin ((G.leftNeighbors B).length + 1)) :
    TimeM ℕ (Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) := do
  let isAdl ← G.lookupIsNonFAdlLeft aug addedAdl B
  match suffL k with
  | some w =>
    if 0 < k.val then
      combineSeam2DTop (G.maxDegree + 1) (Nat.succ_pos _) dUp dLo
        (fun a b => G.lookupSeamAdl aug addedAdl w a.val b.val)
    else
      evalTable2DTop (fun l r => do
        TimeM.tick 1
        pure (dUp l ⟨0, Nat.succ_pos _⟩ + dLo ⟨0, Nat.succ_pos _⟩ r))
        (G.maxDegree + 1) le_rfl
  | none =>
    if k.val = 0 ∧ isAdl then
      evalTable2DTop (fun l r => do
        TimeM.tick 1
        pure (dUp l ⟨0, Nat.succ_pos _⟩ + dLo ⟨0, Nat.succ_pos _⟩ r))
        (G.maxDegree + 1) le_rfl
    else
      evalTable2DTop (fun l r => do
        TimeM.tick 1
        pure (dUp ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ + dLo l r))
        (G.maxDegree + 1) le_rfl

private noncomputable def mergeRightLoop [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (B : Fin n)
    (suffL : Fin ((G.leftNeighbors B).length + 1) → Option (Fin n))
    (qStar : Fin (G.rightNeighbors B).length) {b' : ℕ}
    (dDown : Fin ((G.leftNeighbors B).length + 1) → Fin ((G.rightNeighbors B).length + 1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (dUpL : Fin ((G.leftNeighbors B).length + 1) → Fin (b' + 1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :
    (m : ℕ) → m ≤ (G.leftNeighbors B).length + 1 →
      TimeM ℕ (ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
  | 0, _ => pure fun _ _ _ => ⊤
  | m + 1, hm => do
    let prev ← mergeRightLoop aug addedAdl B suffL qStar dDown dUpL m (Nat.le_of_succ_le hm)
    let k : Fin ((G.leftNeighbors B).length + 1) := ⟨m, hm⟩
    let rL : Fin ((G.leftNeighbors B).length + 1) :=
      ⟨(G.leftNeighbors B).length - k.val, by omega⟩
    let cell ← G.mergeRightCell aug addedAdl B suffL (dUpL rL (Fin.last b'))
      (dDown k qStar.castSucc) k
    pure fun j => if j = m then cell else prev j

/-- Computes `P(B, k, l, r)` for a bar `B` with right parent `B < P` from `dDown` and `dUpL` in
`≤ (|L_B| + 1) * (10 * M^3)` ticks. -/
noncomputable def mergeRightParentTable [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (B : Fin n)
    (suffL : Fin ((G.leftNeighbors B).length + 1) → Option (Fin n))
    (qStar : Fin (G.rightNeighbors B).length) {b' : ℕ}
    (dDown : Fin ((G.leftNeighbors B).length + 1) → Fin ((G.rightNeighbors B).length + 1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (dUpL : Fin ((G.leftNeighbors B).length + 1) → Fin (b' + 1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :
    TimeM ℕ (ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :=
  G.mergeRightLoop aug addedAdl B suffL qStar dDown dUpL ((G.leftNeighbors B).length + 1) le_rfl

/-- Time bound for `mergeRightParentTable`: `≤ (|L_B| + 1) * (10 * M^3)`. -/
theorem mergeRightParentTable_time_le [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (B : Fin n)
    (suffL : Fin ((G.leftNeighbors B).length + 1) → Option (Fin n))
    (qStar : Fin (G.rightNeighbors B).length) {b' : ℕ}
    (dDown : Fin ((G.leftNeighbors B).length + 1) → Fin ((G.rightNeighbors B).length + 1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (dUpL : Fin ((G.leftNeighbors B).length + 1) → Fin (b' + 1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) :
    let M := G.maxDegree + 1
    (G.mergeRightParentTable aug addedAdl B suffL qStar dDown dUpL).time ≤
      ((G.leftNeighbors B).length + 1) * (10 * M * M * M) := by
  intro M
  have hMeq : G.maxDegree + 1 = M := rfl
  have hM1 : 1 ≤ M := Nat.succ_pos _
  have hM2_le : M * M ≤ M * M * M := Nat.le_mul_of_pos_right _ hM1
  have hcell : ∀ dUp dLo k, (G.mergeRightCell aug addedAdl B suffL dUp dLo k).time ≤
      10 * M * M * M := by
    intro dUp dLo k
    unfold mergeRightCell
    simp only [TimeM.time_bind, G.lookupIsNonFAdlLeft_time]
    cases suffL k with
    | none =>
      dsimp only
      split_ifs <;>
        (simp only [evalTable2DTop_time, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
          add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          hMeq];
         nlinarith)
    | some w =>
      dsimp only
      split_ifs
      · have hc := combineSeam2DTop_time_le (G.maxDegree + 1) (Nat.succ_pos _) dUp dLo
          (fun a b => G.lookupSeamAdl aug addedAdl w a.val b.val)
          (fun a b => G.lookupSeamAdl_time_le aug addedAdl w a.val b.val)
        refine (Nat.add_le_add_left hc 2).trans ?_
        rw [hMeq]; nlinarith
      · simp only [evalTable2DTop_time, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
          add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          hMeq]
        nlinarith
  have haux : ∀ m hm, (G.mergeRightLoop aug addedAdl B suffL qStar dDown dUpL m hm).time ≤
      m * (10 * M * M * M) := by
    intro m
    induction m with
    | zero => intro _; simp [mergeRightLoop]
    | succ m ih =>
      intro hm
      simp only [mergeRightLoop, TimeM.time_bind, TimeM.time_pure, add_zero]
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := hcell (dUpL ⟨(G.leftNeighbors B).length - m, by omega⟩ (Fin.last b'))
        (dDown ⟨m, hm⟩ qStar.castSucc) ⟨m, hm⟩
      nlinarith
  exact haux _ le_rfl

/-- Exact correctness of `mergeRightParentTable` against `subtreeOptPlus` for `B < P`. -/
theorem mergeRightParentTable_ret [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (addedAdl : Fin n → Bool)
    (hF_nadl : G.nadlGraph ≤ G.spanningForest addedAdl)
    (hF_dep : G.spanningForest addedAdl ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b →
      (G.spanningForest addedAdl).Reachable a b)
    (rf : RootedForest (G.spanningForest addedAdl))
    {B P : Fin n} (hpar : rf.parent B = some P) (hBP : B < P)
    {suffL : Fin ((G.leftNeighbors B).length + 1) → Option (Fin n)}
    (hsuffL : ∀ k, (suffL k = none ↔ G.upperLeftVerts rf B k.val = ∅) ∧
      (∀ w, suffL k = some w ↔ ∃ hne : (G.upperLeftVerts rf B k.val).Nonempty,
        (G.upperLeftVerts rf B k.val).max' hne = w))
    {dDown : Fin ((G.leftNeighbors B).length + 1) → Fin ((G.rightNeighbors B).length + 1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ}
    (hdDown : ∀ p q x y, dDown p q x y = G.lowerOptPlus hF_dep rf B p q x y)
    {dUpL : Fin ((G.leftNeighbors B).length + 1) →
      Fin ((G.rightNeighbors B).length -
        (G.rightIdx B P hBP (G.dependentGraph_le (hF_dep (rf.adj_of_parent hpar).symm))).val - 1 +
          1) →
      Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ}
    (hdUpL : ∀ rL rR x y, dUpL rL rR x y = G.upperLeftOptPlus hF_dep rf B (by omega) rL rR x y)
    (k : Fin ((G.leftNeighbors B).length + 1)) (l r : Fin (G.maxDegree + 1)) :
    let hadj := G.dependentGraph_le (hF_dep (rf.adj_of_parent hpar).symm)
    let qStar := G.rightIdx B P hBP hadj
    (G.mergeRightParentTable aug addedAdl B suffL qStar dDown dUpL).ret k.val l r =
      G.subtreeOptPlus hF_dep rf B k.val l r := by
  intro hadj qStar
  have hloop_ret : ∀ m hm (j : Fin ((G.leftNeighbors B).length + 1)), j.val < m →
      (G.mergeRightLoop aug addedAdl B suffL qStar dDown dUpL m hm).ret j.val =
        (G.mergeRightCell aug addedAdl B suffL
          (dUpL ⟨(G.leftNeighbors B).length - j.val, by omega⟩ (Fin.last _))
          (dDown j qStar.castSucc) j).ret := by
    intro m
    induction m with
    | zero => intro _ _ hj; omega
    | succ m ih =>
      intro hm j hj
      simp only [mergeRightLoop, TimeM.ret_bind, TimeM.ret_pure]
      by_cases hjm : j.val = m
      · rw [ite_eq_left hjm]
        have hjeq : j = ⟨m, hm⟩ := Fin.ext hjm
        subst hjeq; rfl
      · rw [ite_eq_right hjm]
        exact ih (Nat.le_of_succ_le hm) j (by omega)
  unfold mergeRightParentTable
  rw [hloop_ret _ le_rfl k k.isLt,
    G.subtreeOptPlus_eq_merge_right hF_nadl hF_dep hF_reach rf hpar hBP k l r]
  unfold mergeRightCell
  simp only [TimeM.ret_bind]
  cases hs : suffL k with
  | some w =>
    dsimp only
    obtain ⟨hne, hmax_w⟩ := (hsuffL k).2 w |>.1 hs
    by_cases hkpos : 0 < k.val
    · rw [ite_eq_left hkpos, dite_eq_left ⟨hkpos, hne⟩, combineSeam2DTop_ret]
      refine finsetInfTop_congr rfl fun bMid _ => congrArg₂ (· + ·) ?_ (hdDown ..)
      refine finsetInfTop_congr rfl fun aMid _ => ?_
      rw [hdUpL, G.lookupSeamAdl_ret hc, hmax_w]
    · rw [ite_eq_right hkpos, dite_eq_right (fun h => hkpos h.1), ite_eq_left (Or.inl hne)]
      rw [evalTable2DTop_ret _ (G.maxDegree + 1) le_rfl l l.isLt r]
      simp only [TimeM.ret_bind, TimeM.ret_pure, hdUpL, hdDown]; rfl
  | none =>
    dsimp only
    have hemp : G.upperLeftVerts rf B k.val = ∅ := (hsuffL k).1.1 hs
    have hnot_ne : ¬ (G.upperLeftVerts rf B k.val).Nonempty := by rw [hemp]; simp
    rw [dite_eq_right (fun h => hnot_ne h.2)]
    by_cases hcond : k.val = 0 ∧ G.IsNonFAdlLeft (G.spanningForest addedAdl) B
    · have htr : k.val = 0 ∧ (G.lookupIsNonFAdlLeft aug addedAdl B).ret = true :=
        ⟨hcond.1, (G.lookupIsNonFAdlLeft_ret_iff hc addedAdl B).2 hcond.2⟩
      rw [ite_eq_left htr, ite_eq_left (Or.inr hcond),
        evalTable2DTop_ret _ (G.maxDegree + 1) le_rfl l l.isLt r]
      simp only [TimeM.ret_bind, TimeM.ret_pure, hdUpL, hdDown]; rfl
    · have hfa : ¬ (k.val = 0 ∧ (G.lookupIsNonFAdlLeft aug addedAdl B).ret = true) := fun h =>
        hcond ⟨h.1, (G.lookupIsNonFAdlLeft_ret_iff hc addedAdl B).1 h.2⟩
      rw [ite_eq_right hfa, ite_eq_right (fun h => h.elim hnot_ne hcond),
        evalTable2DTop_ret _ (G.maxDegree + 1) le_rfl l l.isLt r]
      simp only [TimeM.ret_bind, TimeM.ret_pure, hdUpL, hdDown]; rfl

/-! ### 2. Per-Bar Processing, Post-Order Traversal, and `solveForestPlusDL` -/

private noncomputable def processBarPlus [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (parent : Fin n → Option (Fin n))
    (P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (minS maxS : Fin n → Fin n) (B : Fin n) :
    TimeM ℕ
      ((ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) ×
        Fin n × Fin n) :=
  if (G.leftNeighbors B).length = 0 ∧ (G.rightNeighbors B).length = 0 then do
    TimeM.tick 1
    pure (fun _ l r => if l.val = 0 ∧ r.val = 0 then (0 : WithTop ℝ) else ⊤, B, B)
  else do
    let (mn, mx) ← G.computeMinMaxBar parent minS maxS B
    let dDown ← G.computeLowerTablePlus aug addedAdl parent P minS maxS B
    match parent B with
    | none =>
      pure (fun _ l r => dDown (Fin.last _) (Fin.last _) l r, mn, mx)
    | some par =>
      if hPB : par < B then
        if hadj : G.graph.Adj par B then do
          let suffR ← G.computeUpperRightMin parent minS B
          let pStar := G.leftIdx par B hPB hadj
          let a' := (G.leftNeighbors B).length - pStar.val - 1
          let dUpR ← G.computeUpperRightTablePlus aug addedAdl parent P maxS B suffR
            (a' := a') (by omega)
          let pB ← G.mergeLeftParentTable aug addedAdl B suffR pStar dDown dUpR
          pure (pB, mn, mx)
        else
          pure (fun _ _ _ => ⊤, mn, mx)
      else if hBP : B < par then
        if hadj : G.graph.Adj B par then do
          let suffL ← G.computeUpperLeftMax parent maxS B
          let qStar := G.rightIdx B par hBP hadj
          let b' := (G.rightNeighbors B).length - qStar.val - 1
          let dUpL ← G.computeUpperLeftTablePlus aug addedAdl parent P minS B suffL
            (b' := b') (by omega)
          let pB ← G.mergeRightParentTable aug addedAdl B suffL qStar dDown dUpL
          pure (pB, mn, mx)
        else
          pure (fun _ _ _ => ⊤, mn, mx)
      else
        pure (fun _ _ _ => ⊤, mn, mx)

private lemma processBarPlus_time_le [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (parent : Fin n → Option (Fin n))
    (P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (minS maxS : Fin n → Fin n) (B : Fin n) :
    let M := G.maxDegree + 1
    (G.processBarPlus aug addedAdl parent P minS maxS B).time ≤
      1 + 140 * G.graph.degree B * M ^ 4 := by
  intro M
  unfold processBarPlus
  by_cases hiso : (G.leftNeighbors B).length = 0 ∧ (G.rightNeighbors B).length = 0
  · rw [ite_eq_left hiso]
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    omega
  · rw [ite_eq_right hiso]
    set a := (G.leftNeighbors B).length
    set b := (G.rightNeighbors B).length
    set d := G.graph.degree B
    have hd_eq : a + b = d := G.length_left_add_right B
    have hd_pos : 1 ≤ d := by omega
    have hd_le : d ≤ G.maxDegree := G.degree_le_maxDegree B
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hM_ge_a : a + 1 ≤ M := by omega
    have hM_ge_b : b + 1 ≤ M := by omega
    have ha_le : a + 1 ≤ 2 * d := by omega
    have hb_le : b + 1 ≤ 2 * d := by omega
    have hab : (a + 1) * (b + 1) ≤ 2 * d * M := by
      calc
        (a + 1) * (b + 1) ≤ (2 * d) * M := Nat.mul_le_mul ha_le hM_ge_b
        _ = 2 * d * M := rfl
    have hM4 : M ^ 4 = M * M * M * M := by ring
    have hd_le_dM4 : d ≤ d * M ^ 4 := Nat.le_mul_of_pos_right d (by positivity)
    have h10M3 : 10 * M * M * M ≤ 10 * M ^ 4 := by
      have : M * M * M ≤ M ^ 4 := by rw [hM4]; exact Nat.le_mul_of_pos_right _ hM1
      nlinarith
    have hdown := G.computeLowerTablePlus_time_le aug addedAdl parent P minS maxS B
    have hdown_le : (G.computeLowerTablePlus aug addedAdl parent P minS maxS B).time ≤
        58 * d * M ^ 4 := by
      calc
        _ ≤ (a + 1) * (b + 1) * (29 * M * M * M) := hdown
        _ ≤ (2 * d * M) * (29 * M * M * M) := Nat.mul_le_mul_right _ hab
        _ = 58 * d * M ^ 4 := by ring
    simp only [TimeM.time_bind, G.computeMinMaxBar_time]
    cases parent B with
    | none =>
      simp only [TimeM.time_pure, add_zero]
      nlinarith
    | some par =>
      dsimp only
      split_ifs with hPB hadjL hBP hadjR
      · simp only [TimeM.time_bind, TimeM.time_pure, add_zero, G.computeUpperRightMin_time]
        set pStar := G.leftIdx par B hPB hadjL
        set a' := a - pStar.val - 1
        have ha'_le : a' + 1 ≤ a + 1 := by omega
        have hupR := G.computeUpperRightTablePlus_time_le aug addedAdl parent P maxS B
          (G.computeUpperRightMin parent minS B).ret (a' := a') (by omega)
        have hupR_le : (G.computeUpperRightTablePlus aug addedAdl parent P maxS B
            (G.computeUpperRightMin parent minS B).ret (a' := a') (by omega)).time ≤
            58 * d * M ^ 4 := by
          calc
            _ ≤ (a' + 1) * (b + 1) * (29 * M * M * M) := hupR
            _ ≤ (a + 1) * (b + 1) * (29 * M * M * M) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha'_le)
            _ ≤ (2 * d * M) * (29 * M * M * M) := Nat.mul_le_mul_right _ hab
            _ = 58 * d * M ^ 4 := by ring
        have hmL := G.mergeLeftParentTable_time_le aug addedAdl B
          (G.computeUpperRightMin parent minS B).ret pStar
          (G.computeLowerTablePlus aug addedAdl parent P minS maxS B).ret
          (G.computeUpperRightTablePlus aug addedAdl parent P maxS B
            (G.computeUpperRightMin parent minS B).ret (a' := a') (by omega)).ret
        have hmL_le : (G.mergeLeftParentTable aug addedAdl B
            (G.computeUpperRightMin parent minS B).ret pStar
            (G.computeLowerTablePlus aug addedAdl parent P minS maxS B).ret
            (G.computeUpperRightTablePlus aug addedAdl parent P maxS B
              (G.computeUpperRightMin parent minS B).ret (a' := a') (by omega)).ret).time ≤
            20 * d * M ^ 4 := by
          calc
            _ ≤ (b + 1) * (10 * M * M * M) := hmL
            _ ≤ (2 * d) * (10 * M ^ 4) := Nat.mul_le_mul hb_le h10M3
            _ = 20 * d * M ^ 4 := by ring
        have hb_le_dM4 : b ≤ d * M ^ 4 := (by omega : b ≤ d).trans hd_le_dM4
        nlinarith
      · simp only [TimeM.time_pure, add_zero]; nlinarith
      · simp only [TimeM.time_bind, TimeM.time_pure, add_zero, G.computeUpperLeftMax_time]
        set qStar := G.rightIdx B par hBP hadjR
        set b' := b - qStar.val - 1
        have hb'_le : b' + 1 ≤ b + 1 := by omega
        have hupL := G.computeUpperLeftTablePlus_time_le aug addedAdl parent P minS B
          (G.computeUpperLeftMax parent maxS B).ret (b' := b') (by omega)
        have hupL_le : (G.computeUpperLeftTablePlus aug addedAdl parent P minS B
            (G.computeUpperLeftMax parent maxS B).ret (b' := b') (by omega)).time ≤
            58 * d * M ^ 4 := by
          calc
            _ ≤ (a + 1) * (b' + 1) * (29 * M * M * M) := hupL
            _ ≤ (a + 1) * (b + 1) * (29 * M * M * M) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb'_le)
            _ ≤ (2 * d * M) * (29 * M * M * M) := Nat.mul_le_mul_right _ hab
            _ = 58 * d * M ^ 4 := by ring
        have hmR := G.mergeRightParentTable_time_le aug addedAdl B
          (G.computeUpperLeftMax parent maxS B).ret qStar
          (G.computeLowerTablePlus aug addedAdl parent P minS maxS B).ret
          (G.computeUpperLeftTablePlus aug addedAdl parent P minS B
            (G.computeUpperLeftMax parent maxS B).ret (b' := b') (by omega)).ret
        have hmR_le : (G.mergeRightParentTable aug addedAdl B
            (G.computeUpperLeftMax parent maxS B).ret qStar
            (G.computeLowerTablePlus aug addedAdl parent P minS maxS B).ret
            (G.computeUpperLeftTablePlus aug addedAdl parent P minS B
              (G.computeUpperLeftMax parent maxS B).ret (b' := b') (by omega)).ret).time ≤
            20 * d * M ^ 4 := by
          calc
            _ ≤ (a + 1) * (10 * M * M * M) := hmR
            _ ≤ (2 * d) * (10 * M ^ 4) := Nat.mul_le_mul ha_le h10M3
            _ = 20 * d * M ^ 4 := by ring
        have ha_le_dM4 : a ≤ d * M ^ 4 := (by omega : a ≤ d).trans hd_le_dM4
        nlinarith
      · simp only [TimeM.time_pure, add_zero]; nlinarith
      · simp only [TimeM.time_pure, add_zero]; nlinarith

/-- Per-bar correctness invariant stored during post-order traversal. -/
private def BarInv [DecidableRel G.graph.Adj] {F : SimpleGraph (Fin n)}
    (hF_dep : F ≤ G.dependentGraph) (rf : RootedForest F)
    (P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (minS maxS : Fin n → Fin n) (B : Fin n) : Prop :=
  minS B = minSubtree rf B ∧
  maxS B = maxSubtree rf B ∧
  (rf.parent B = none →
    P B 0 ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
      G.subtreeOptPlus hF_dep rf B 0 ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩) ∧
  (∀ par, rf.parent B = some par →
    ∀ k ≤ G.parentPosBoundPlus B par, ∀ l r,
      P B k l r = G.subtreeOptPlus hF_dep rf B k l r)

private lemma processBarPlus_spec [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (addedAdl : Fin n → Bool)
    (hF_nadl : G.nadlGraph ≤ G.spanningForest addedAdl)
    (hF_dep : G.spanningForest addedAdl ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b →
      (G.spanningForest addedAdl).Reachable a b)
    (rf : RootedForest (G.spanningForest addedAdl))
    {P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ}
    {minS maxS : Fin n → Fin n} (B : Fin n)
    (hch : ∀ c, rf.parent c = some B → G.BarInv hF_dep rf P minS maxS c) :
    let res := (G.processBarPlus aug addedAdl rf.parent P minS maxS B).ret
    G.BarInv hF_dep rf (fun v => if v = B then res.1 else P v)
      (fun v => if v = B then res.2.1 else minS v)
      (fun v => if v = B then res.2.2 else maxS v) B := by
  have hP_ch : ∀ c, rf.parent c = some B →
      ∀ k ≤ G.parentPosBoundPlus c B, ∀ l r, P c k l r = G.subtreeOptPlus hF_dep rf c k l r :=
    fun c hpc => (hch c hpc).2.2.2 B hpc
  have hmin_ch : ∀ c, rf.parent c = some B → minS c = minSubtree rf c :=
    fun c hpc => (hch c hpc).1
  have hmax_ch : ∀ c, rf.parent c = some B → maxS c = maxSubtree rf c :=
    fun c hpc => (hch c hpc).2.1
  dsimp only [BarInv]
  simp only [↓reduceIte]
  unfold processBarPlus
  by_cases hiso : (G.leftNeighbors B).length = 0 ∧ (G.rightNeighbors B).length = 0
  · rw [ite_eq_left hiso]
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    have hdeg0 : G.graph.degree B = 0 := by
      have := G.length_left_add_right B; omega
    have hno_adj : ∀ w, ¬ G.graph.Adj B w := fun w hw => by
      have hpos : 0 < G.graph.degree B := by
        rw [← G.graph.card_neighborFinset_eq_degree B]
        exact Finset.card_pos.2 ⟨w, (G.graph.mem_neighborFinset B w).2 hw⟩
      omega
    have hroot : rf.parent B = none := by
      cases hp : rf.parent B with
      | none => rfl
      | some par =>
        exact (hno_adj par (G.dependentGraph_le (hF_dep (rf.adj_of_parent hp).symm))).elim
    have hsub_sing : rf.subtreeVerts B = {B} := by
      ext x
      rw [rf.mem_subtreeVerts_iff_eq_or_child, Finset.mem_singleton]
      refine ⟨fun h => h.elim id fun ⟨c, hc, _⟩ => ?_, Or.inl⟩
      have hpc := (rf.mem_children_iff B c).1 hc
      exact (hno_adj c (G.dependentGraph_le (hF_dep (rf.adj_of_parent hpc)))).elim
    have hminB : minSubtree rf B = B :=
      le_antisymm (minSubtree_le rf (rf.self_mem_subtreeVerts B))
        (by have hm := minSubtree_mem rf B; rw [hsub_sing, Finset.mem_singleton] at hm; rw [hm])
    have hmaxB : maxSubtree rf B = B :=
      le_antisymm
        (by have hm := maxSubtree_mem rf B; rw [hsub_sing, Finset.mem_singleton] at hm; rw [hm])
        (le_maxSubtree rf (rf.self_mem_subtreeVerts B))
    refine ⟨hminB.symm, hmaxB.symm, fun _ => ?_,
      fun par hpar => by rw [hroot] at hpar; cases hpar⟩
    rw [← G.lowerOptPlus_root_eq hF_nadl hF_dep hF_reach rf hroot]
    have hlastL : Fin.last (G.leftNeighbors B).length = 0 := Fin.ext (by simp [hiso.1])
    have hlastR : Fin.last (G.rightNeighbors B).length = 0 := Fin.ext (by simp [hiso.2])
    rw [hlastL, hlastR, G.lowerOptPlus_zero_zero hF_dep rf B]
    simp
  · rw [ite_eq_right hiso]
    have hmm := G.computeMinMaxBar_ret hF_dep rf B hmin_ch hmax_ch
    have hdown := G.computeLowerTablePlus_ret hc addedAdl hF_nadl hF_dep hF_reach rf B
      hP_ch hmin_ch hmax_ch
    cases hp : rf.parent B with
    | none =>
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      refine ⟨congrArg Prod.fst hmm, congrArg Prod.snd hmm, fun _ => ?_,
        fun par hpar => by cases hpar⟩
      rw [hdown, G.lowerOptPlus_root_eq hF_nadl hF_dep hF_reach rf hp]
    | some par =>
      have hadj : G.graph.Adj par B := G.dependentGraph_le (hF_dep (rf.adj_of_parent hp))
      have hne : par ≠ B := G.graph.ne_of_adj hadj
      rcases lt_trichotomy par B with hPB | heq | hBP
      · simp only [dite_eq_left hPB, dite_eq_left hadj, TimeM.ret_bind, TimeM.ret_pure]
        have hsuffR := G.computeUpperRightMin_spec hF_dep rf B hmin_ch
        have hupR := G.computeUpperRightTablePlus_ret hc addedAdl hF_nadl hF_dep hF_reach rf B
          (fun k => (hsuffR k).1) hP_ch hmax_ch
          (a' := (G.leftNeighbors B).length - (G.leftIdx par B hPB hadj).val - 1) (by omega)
        refine ⟨congrArg Prod.fst hmm, congrArg Prod.snd hmm, (fun h => by cases h),
          fun par' hpar' k hk l r => ?_⟩
        have hpeq : par' = par := (Option.some.inj hpar').symm
        subst hpeq
        rw [G.parentPosBoundPlus_of_lt hPB] at hk
        let kFin : Fin ((G.rightNeighbors B).length + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
        exact G.mergeLeftParentTable_ret hc addedAdl hF_nadl hF_dep hF_reach rf hp hPB hsuffR
          hdown hupR kFin l r
      · exact (hne heq).elim
      · have hnotPB : ¬ par < B := not_lt.2 hBP.le
        simp only [dite_eq_right hnotPB, dite_eq_left hBP, dite_eq_left hadj.symm,
          TimeM.ret_bind, TimeM.ret_pure]
        have hsuffL := G.computeUpperLeftMax_spec hF_dep rf B hmax_ch
        have hupL := G.computeUpperLeftTablePlus_ret hc addedAdl hF_nadl hF_dep hF_reach rf B
          (fun k => (hsuffL k).1) hP_ch hmin_ch
          (b' := (G.rightNeighbors B).length - (G.rightIdx B par hBP hadj.symm).val - 1) (by omega)
        refine ⟨congrArg Prod.fst hmm, congrArg Prod.snd hmm, (fun h => by cases h),
          fun par' hpar' k hk l r => ?_⟩
        have hpeq : par' = par := (Option.some.inj hpar').symm
        subst hpeq
        rw [G.parentPosBoundPlus_of_gt hBP] at hk
        let kFin : Fin ((G.leftNeighbors B).length + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
        exact G.mergeRightParentTable_ret hc addedAdl hF_nadl hF_dep hF_reach rf hp hBP hsuffL
          hdown hupL kFin l r

private noncomputable def processPostOrderPlus [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (parent : Fin n → Option (Fin n)) :
    List (Fin n) →
    (Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) →
    (Fin n → Fin n) → (Fin n → Fin n) →
    TimeM ℕ
      ((Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ) ×
      (Fin n → Fin n) × (Fin n → Fin n))
  | [], P, minS, maxS => pure (P, minS, maxS)
  | v :: rest, P, minS, maxS => do
    let (pV, mnV, mxV) ← G.processBarPlus aug addedAdl parent P minS maxS v
    processPostOrderPlus aug addedAdl parent rest
      (fun u => if u = v then pV else P u)
      (fun u => if u = v then mnV else minS u)
      (fun u => if u = v then mxV else maxS u)

private lemma processPostOrderPlus_time_le [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (addedAdl : Fin n → Bool) (parent : Fin n → Option (Fin n))
    (l : List (Fin n)) (hnd : l.Nodup)
    (P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (minS maxS : Fin n → Fin n) :
    (G.processPostOrderPlus aug addedAdl parent l P minS maxS).time ≤
      ∑ v ∈ l.toFinset, (1 + 140 * G.graph.degree v * (G.maxDegree + 1) ^ 4) := by
  induction l generalizing P minS maxS with
  | nil => simp [processPostOrderPlus]
  | cons v rest ih =>
    obtain ⟨hv_not, hrest_nd⟩ := List.nodup_cons.1 hnd
    simp only [processPostOrderPlus, TimeM.time_bind, List.toFinset_cons]
    have hv_not_fin : v ∉ rest.toFinset := by simpa using hv_not
    rw [Finset.sum_insert hv_not_fin]
    exact Nat.add_le_add (G.processBarPlus_time_le aug addedAdl parent P minS maxS v)
      (ih hrest_nd _ _ _)

private lemma processPostOrderPlus_spec [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (addedAdl : Fin n → Bool)
    (hF_nadl : G.nadlGraph ≤ G.spanningForest addedAdl)
    (hF_dep : G.spanningForest addedAdl ≤ G.dependentGraph)
    (hF_reach : ∀ a b : Fin n, G.dependentGraph.Adj a b →
      (G.spanningForest addedAdl).Reachable a b)
    (rf : RootedForest (G.spanningForest addedAdl))
    (l : List (Fin n)) (done : Finset (Fin n))
    (P : Fin n → ℕ → Fin (G.maxDegree + 1) → Fin (G.maxDegree + 1) → WithTop ℝ)
    (minS maxS : Fin n → Fin n)
    (hnd : l.Nodup)
    (hdisj : ∀ x ∈ l, x ∉ done)
    (hord : ∀ v ∈ l, ∀ c, rf.parent c = some v →
      c ∈ done ∨ (c ∈ l ∧ l.idxOf c < l.idxOf v))
    (hdone : ∀ u ∈ done, G.BarInv hF_dep rf P minS maxS u) :
    ∀ u, u ∈ done ∨ u ∈ l →
      G.BarInv hF_dep rf
        (G.processPostOrderPlus aug addedAdl rf.parent l P minS maxS).ret.1
        (G.processPostOrderPlus aug addedAdl rf.parent l P minS maxS).ret.2.1
        (G.processPostOrderPlus aug addedAdl rf.parent l P minS maxS).ret.2.2 u := by
  induction l generalizing done P minS maxS with
  | nil =>
    intro u hu
    rcases hu with hd | hl
    · exact hdone u hd
    · simp at hl
  | cons v rest ih =>
    obtain ⟨hv_not, hrest_nd⟩ := List.nodup_cons.1 hnd
    have hch_v : ∀ c, rf.parent c = some v → G.BarInv hF_dep rf P minS maxS c := by
      intro c hpc
      rcases hord v List.mem_cons_self c hpc with hcd | ⟨_, hidx⟩
      · exact hdone c hcd
      · simp at hidx
    set resV := (G.processBarPlus aug addedAdl rf.parent P minS maxS v).ret
    let P' := fun u => if u = v then resV.1 else P u
    let minS' := fun u => if u = v then resV.2.1 else minS u
    let maxS' := fun u => if u = v then resV.2.2 else maxS u
    have hinv_v : G.BarInv hF_dep rf P' minS' maxS' v :=
      G.processBarPlus_spec hc addedAdl hF_nadl hF_dep hF_reach rf v hch_v
    have hdone' : ∀ u ∈ insert v done, G.BarInv hF_dep rf P' minS' maxS' u := by
      intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hud
      · exact hinv_v
      · have huv : u ≠ v := fun h => hdisj v List.mem_cons_self (h ▸ hud)
        have hprev := hdone u hud
        simpa [BarInv, P', minS', maxS', huv] using hprev
    have hdisj' : ∀ x ∈ rest, x ∉ insert v done := by
      intro x hx hmem
      rcases Finset.mem_insert.1 hmem with rfl | hxd
      · exact hv_not hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hxd
    have hord' : ∀ w ∈ rest, ∀ c, rf.parent c = some w →
        c ∈ insert v done ∨ (c ∈ rest ∧ rest.idxOf c < rest.idxOf w) := by
      intro w hw c hpc
      rcases hord w (List.mem_cons_of_mem _ hw) c hpc with hcd | ⟨hcl, hidx⟩
      · exact Or.inl (Finset.mem_insert_of_mem hcd)
      · rcases List.mem_cons.1 hcl with rfl | hcr
        · exact Or.inl (Finset.mem_insert_self _ _)
        · have hcv : c ≠ v := fun h => hv_not (h ▸ hcr)
          have hwv : w ≠ v := fun h => hv_not (h ▸ hw)
          rw [List.idxOf_cons_ne _ hcv.symm, List.idxOf_cons_ne _ hwv.symm] at hidx
          exact Or.inr ⟨hcr, by omega⟩
    have hrec := ih (insert v done) P' minS' maxS' hrest_nd hdisj' hord' hdone'
    intro u hu
    apply hrec u
    rcases hu with hud | hul
    · exact Or.inl (Finset.mem_insert_of_mem hud)
    · rcases List.mem_cons.1 hul with rfl | hur
      · exact Or.inl (Finset.mem_insert_self _ _)
      · exact Or.inr hur

private noncomputable def sumOverFinTop {k : ℕ} (f : Fin k → TimeM ℕ (WithTop ℝ)) :
    (m : ℕ) → m ≤ k → TimeM ℕ (WithTop ℝ)
  | 0, _ => pure (0 : WithTop ℝ)
  | m + 1, hm => do
    let acc ← sumOverFinTop f m (Nat.le_of_succ_le hm)
    let v ← f ⟨m, hm⟩
    TimeM.tick 1
    pure (acc + v)

private lemma sumOverFinTop_time {k : ℕ} (f : Fin k → TimeM ℕ (WithTop ℝ))
    (m : ℕ) (hm : m ≤ k) :
    (sumOverFinTop f m hm).time =
      m + ∑ j : Fin m, (f ⟨j.val, lt_of_lt_of_le j.isLt hm⟩).time := by
  induction m with
  | zero => simp [sumOverFinTop]
  | succ m ih =>
    simp only [sumOverFinTop, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      ih (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    omega

private lemma sumOverFinTop_ret {k : ℕ} (f : Fin k → TimeM ℕ (WithTop ℝ))
    (m : ℕ) (hm : m ≤ k) :
    (sumOverFinTop f m hm).ret =
      ∑ j : Fin m, (f ⟨j.val, lt_of_lt_of_le j.isLt hm⟩).ret := by
  induction m with
  | zero => simp [sumOverFinTop]
  | succ m ih =>
    simp only [sumOverFinTop, TimeM.ret_bind, TimeM.ret_pure, ih (Nat.le_of_succ_le hm),
      Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

/-- **Theorem 2 (`\label{lem:forestplusDL}`, Algorithm)**: Computes the minimum vertical link
length when the subgraph of non-adjacent dependent links (`G.nadlGraph`) is acyclic, in
`O(n^4 m)` time. -/
noncomputable def solveForestPlusDL [DecidableRel G.graph.Adj] : TimeM ℕ ℝ :=
  if n = 0 then
    pure 0
  else do
    let aug ← G.augmentChart
    let (addedAdl, fAdj) ← G.extendNadlToForest aug
    let (parent, _, postOrder) ← buildForestData fAdj
    let (P, _, _) ← G.processPostOrderPlus aug addedAdl parent postOrder
      (fun _ _ _ _ => ⊤) (fun x => x) (fun x => x)
    let total ← sumOverFinTop (fun r => do
      TimeM.tick 1
      if parent r = none then
        pure (P r 0 ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩)
      else pure (0 : WithTop ℝ)) n le_rfl
    pure (WithTop.untopD 0 total)

/-! ### 3. Theorem 2: Exact Correctness and `O(n^4 m)` Running Time -/

/-- **Theorem 2 (`\label{lem:forestplusDL}`, Correctness)**: When the subgraph of non-adjacent
dependent links is a forest, `solveForestPlusDL` computes `G.minVerticalLength` exactly. -/
theorem solveForestPlusDL_correct [DecidableRel G.graph.Adj]
    (hacyc : G.nadlGraph.IsAcyclic) :
    G.solveForestPlusDL.ret = G.minVerticalLength := by
  unfold solveForestPlusDL
  split_ifs with hn0
  · subst hn0
    obtain ⟨σ, hσ⟩ := G.exists_minVerticalLength
    rw [TimeM.ret_pure, ← hσ, G.totalVerticalLength_eq_indep_add_dep σ]
    have hemp : G.depDirectedEdges = ∅ := by ext ⟨i, _⟩; exact Fin.elim0 i
    simp [hemp]
  · have hn1 : 1 ≤ n := by omega
    have haug_c := G.augmentChart_correct hn1
    set aug := G.augmentChart.ret
    have hext := G.extendNadlToForest_spec haug_c hacyc
    set addedAdl := (G.extendNadlToForest aug).ret.1
    set fAdj := (G.extendNadlToForest aug).ret.2
    obtain ⟨hF_nadl, hF_dep, hF_ac, hF_reach, hfAdj, _⟩ := hext
    let rf := buildRootedForest hF_ac fAdj hfAdj
    have hpar_eq : (buildForestData fAdj).ret.1 = rf.parent :=
      (buildRootedForest_parent hF_ac fAdj hfAdj).symm
    have hpo_eq : (buildForestData fAdj).ret.2.2 = rf.postOrder :=
      (buildRootedForest_postOrder hF_ac fAdj hfAdj).symm
    have hord : ∀ v ∈ rf.postOrder, ∀ c, rf.parent c = some v →
        c ∈ (∅ : Finset (Fin n)) ∨
          (c ∈ rf.postOrder ∧ rf.postOrder.idxOf c < rf.postOrder.idxOf v) :=
      fun _ _ c hpc => Or.inr ⟨rf.mem_postOrder c, rf.idx_lt_of_parent hpc⟩
    have hinv := G.processPostOrderPlus_spec haug_c addedAdl hF_nadl hF_dep hF_reach rf
      rf.postOrder ∅ (fun _ _ _ _ => ⊤) (fun x => x) (fun x => x)
      rf.postOrder_nodup (fun _ _ => Finset.notMem_empty _) hord
      (fun _ h => (Finset.notMem_empty _ h).elim)
    set resP := (G.processPostOrderPlus aug addedAdl rf.parent rf.postOrder
      (fun _ _ _ _ => ⊤) (fun x => x) (fun x => x)).ret
    have hsum :
        (sumOverFinTop (fun r => do
          TimeM.tick 1
          if rf.parent r = none then
            pure (resP.1 r 0 ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩)
          else pure (0 : WithTop ℝ)) n le_rfl).ret =
        (G.minVerticalLength : WithTop ℝ) := by
      rw [sumOverFinTop_ret, G.minVerticalLength_eq_sum_roots_plus hF_dep hF_reach rf]
      trans ∑ r : Fin n,
          if rf.parent r = none then
            G.subtreeOptPlus hF_dep rf r 0 ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩
          else 0
      · refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Fin.eta, TimeM.ret_bind]
        split_ifs with hroot
        · simp only [TimeM.ret_pure]
          exact (hinv r (Or.inr (rf.mem_postOrder r))).2.2.1 hroot
        · simp only [TimeM.ret_pure]
      · rw [← Finset.sum_filter]
        congr 1
        ext r
        simp [rf.mem_roots]
    have hret_eq :
        (do
          let aug' ← G.augmentChart
          let (addedAdl', fAdj') ← G.extendNadlToForest aug'
          let (parent, _, postOrder) ← buildForestData fAdj'
          let (P, _, _) ← G.processPostOrderPlus aug' addedAdl' parent postOrder
            (fun _ _ _ _ => ⊤) (fun x => x) (fun x => x)
          let total ← sumOverFinTop (fun r => do
            TimeM.tick 1
            if parent r = none then
              pure (P r 0 ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩)
            else pure (0 : WithTop ℝ)) n le_rfl
          pure (WithTop.untopD 0 total)).ret =
        WithTop.untopD 0 (sumOverFinTop (fun r => do
          TimeM.tick 1
          if rf.parent r = none then
            pure (resP.1 r 0 ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩)
          else pure (0 : WithTop ℝ)) n le_rfl).ret := by
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      change WithTop.untopD 0 (sumOverFinTop (fun r => do
        TimeM.tick 1
        if (buildForestData fAdj).ret.1 r = none then
          pure ((G.processPostOrderPlus aug addedAdl (buildForestData fAdj).ret.1
            (buildForestData fAdj).ret.2.2
            (fun _ _ _ _ => ⊤) (fun x => x) (fun x => x)).ret.1 r 0
            ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩)
        else pure (0 : WithTop ℝ)) n le_rfl).ret = _
      rw [hpar_eq, hpo_eq]
    rw [hret_eq, hsum]
    rfl

/-- Unconditional running-time bound for `solveForestPlusDL`: `O(n + n^4 m)`. -/
theorem solveForestPlusDL_time_le_uncond [DecidableRel G.graph.Adj]
    (hacyc : G.nadlGraph.IsAcyclic) :
    G.solveForestPlusDL.time ≤ 320 * (n + n ^ 4 * G.numEdges) := by
  unfold solveForestPlusDL
  split_ifs with hn0
  · simp [hn0]
  · have hn1 : 1 ≤ n := by omega
    have haug_c := G.augmentChart_correct hn1
    have haug_t := G.augmentChart_time_le hn1
    have hclog : Nat.clog 2 n ≤ n :=
      (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2 Nat.lt_two_pow_self.le
    have haug_le : G.augmentChart.time ≤ 7 * (n + G.numEdges * (n + 1)) := by
      have hmin : min (n ^ 2) (n + G.numEdges * (Nat.clog 2 n + 1)) ≤
          n + G.numEdges * (Nat.clog 2 n + 1) := min_le_right _ _
      have hmul : G.numEdges * (Nat.clog 2 n + 1) ≤ G.numEdges * (n + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    set aug := G.augmentChart.ret
    have hext_t := G.extendNadlToForest_time_le haug_c
    have hext := G.extendNadlToForest_spec haug_c hacyc
    set addedAdl := (G.extendNadlToForest aug).ret.1
    set fAdj := (G.extendNadlToForest aug).ret.2
    obtain ⟨_, _, hF_ac, _, hfAdj, hlen_fAdj⟩ := hext
    let rf := buildRootedForest hF_ac fAdj hfAdj
    have hpar_eq : (buildForestData fAdj).ret.1 = rf.parent :=
      (buildRootedForest_parent hF_ac fAdj hfAdj).symm
    have hpo_eq : (buildForestData fAdj).ret.2.2 = rf.postOrder :=
      (buildRootedForest_postOrder hF_ac fAdj hfAdj).symm
    have hbfs_t : (buildForestData fAdj).time ≤ 3 * n + 4 * G.numEdges := by
      rw [buildForestData_time hfAdj]; omega
    have hM_le : G.maxDegree + 1 ≤ n := G.maxDegree_add_one_le hn1
    have hM4_le : (G.maxDegree + 1) ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hM_le 4
    have hpo_t : (G.processPostOrderPlus aug addedAdl rf.parent rf.postOrder
        (fun _ _ _ _ => ⊤) (fun x => x) (fun x => x)).time ≤
        n + 280 * n ^ 4 * G.numEdges := by
      have hraw := G.processPostOrderPlus_time_le aug addedAdl rf.parent rf.postOrder
        rf.postOrder_nodup (fun _ _ _ _ => ⊤) (fun x => x) (fun x => x)
      have huniv : rf.postOrder.toFinset = Finset.univ := by ext x; simp [rf.mem_postOrder]
      rw [huniv, Finset.sum_add_distrib] at hraw
      have h1 : (∑ _v : Fin n, (1 : ℕ)) = n := by simp
      have h2 : ∑ v : Fin n, 140 * G.graph.degree v * (G.maxDegree + 1) ^ 4 ≤
          280 * n ^ 4 * G.numEdges := by
        calc
          ∑ v : Fin n, 140 * G.graph.degree v * (G.maxDegree + 1) ^ 4
              ≤ ∑ v : Fin n, 140 * G.graph.degree v * n ^ 4 :=
            Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ hM4_le
          _ = (140 * n ^ 4) * ∑ v : Fin n, G.graph.degree v := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
          _ = (140 * n ^ 4) * (2 * G.numEdges) := by rw [G.sum_degrees_eq_two_mul_numEdges]
          _ = 280 * n ^ 4 * G.numEdges := by ring
      omega
    have hsum_t :
        (sumOverFinTop (fun r => do
          TimeM.tick 1
          if (buildForestData fAdj).ret.1 r = none then
            pure ((G.processPostOrderPlus aug addedAdl (buildForestData fAdj).ret.1
              (buildForestData fAdj).ret.2.2
              (fun _ _ _ _ => ⊤) (fun x => x) (fun x => x)).ret.1 r 0
              ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩)
          else pure (0 : WithTop ℝ)) n le_rfl).time = 2 * n := by
      rw [sumOverFinTop_time]
      trans n + ∑ _j : Fin n, 1
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [TimeM.time_bind, TimeM.time_tick]
        split_ifs <;> simp
      · simp; omega
    have htot_eq :
        (do
          let aug' ← G.augmentChart
          let (addedAdl', fAdj') ← G.extendNadlToForest aug'
          let (parent, _, postOrder) ← buildForestData fAdj'
          let (P, _, _) ← G.processPostOrderPlus aug' addedAdl' parent postOrder
            (fun _ _ _ _ => ⊤) (fun x => x) (fun x => x)
          let total ← sumOverFinTop (fun r => do
            TimeM.tick 1
            if parent r = none then
              pure (P r 0 ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩)
            else pure (0 : WithTop ℝ)) n le_rfl
          pure (WithTop.untopD 0 total)).time =
        G.augmentChart.time + (G.extendNadlToForest aug).time +
          (buildForestData fAdj).time +
          (G.processPostOrderPlus aug addedAdl rf.parent rf.postOrder
            (fun _ _ _ _ => ⊤) (fun x => x) (fun x => x)).time + 2 * n := by
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      change G.augmentChart.time + ((G.extendNadlToForest aug).time +
        ((buildForestData fAdj).time +
          ((G.processPostOrderPlus aug addedAdl (buildForestData fAdj).ret.1
              (buildForestData fAdj).ret.2.2
              (fun _ _ _ _ => ⊤) (fun x => x) (fun x => x)).time +
            (sumOverFinTop (fun r => do
              TimeM.tick 1
              if (buildForestData fAdj).ret.1 r = none then
                pure ((G.processPostOrderPlus aug addedAdl (buildForestData fAdj).ret.1
                  (buildForestData fAdj).ret.2.2
                  (fun _ _ _ _ => ⊤) (fun x => x) (fun x => x)).ret.1 r 0
                  ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩)
              else pure (0 : WithTop ℝ)) n le_rfl).time))) = _
      rw [hsum_t, hpar_eq, hpo_eq]
      omega
    rw [htot_eq]
    have h1_le_n4 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn1
    have hn_le_n4 : n ≤ n ^ 4 := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ 4 := Nat.pow_le_pow_right hn1 (by omega)
    have hm_le : G.numEdges ≤ n ^ 4 * G.numEdges := Nat.le_mul_of_pos_left _ h1_le_n4
    have hnm_le : n * G.numEdges ≤ n ^ 4 * G.numEdges := Nat.mul_le_mul_right _ hn_le_n4
    nlinarith

/-- **Theorem 2 (`\label{lem:forestplusDL}`, Running Time)**: When `1 ≤ m` and the subgraph of
non-adjacent dependent links is a forest, `solveForestPlusDL` runs in `O(n^4 m)` time. -/
theorem solveForestPlusDL_time_le [DecidableRel G.graph.Adj]
    (hacyc : G.nadlGraph.IsAcyclic) (hm : 1 ≤ G.numEdges) :
    G.solveForestPlusDL.time ≤ 640 * (n ^ 4 * G.numEdges) := by
  have h := G.solveForestPlusDL_time_le_uncond hacyc
  have hn_le : n ≤ n ^ 4 * G.numEdges := by
    by_cases hn0 : n = 0
    · simp [hn0]
    · have hn1 : 1 ≤ n := by omega
      have hn_le_n4 : n ≤ n ^ 4 := by
        calc n = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ 4 := Nat.pow_le_pow_right hn1 (by omega)
      calc n ≤ n ^ 4 := hn_le_n4
        _ ≤ n ^ 4 * G.numEdges := Nat.le_mul_of_pos_right _ hm
  nlinarith

end LinkedBarChart

end Papers.arxiv_2511_16812
