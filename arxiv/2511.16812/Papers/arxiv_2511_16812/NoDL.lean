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
public import Papers.arxiv_2511_16812.BarMergeDP
public import Papers.arxiv_2511_16812.LinkTypes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming Without Dependent Links and Shared DP Combinators

Formalizes **Lemma 3** of `arXiv:2511.16812` together with reusable
`TimeM ℕ` table-evaluation, minimization, summation, and dependent-adjacency helpers used by
`ForestDL` and `ForestPlusDL`:

- `evalTable1D`, `evalTable2D`, `minOverFinSucc`, `sumOverFin`: verified `TimeM ℕ` combinators.
- `solveNoDL`, `solveNoDL_correct`, `solveNoDL_time_le`: minimizing vertical link length when
  there are no dependent links takes `O(nm)` time (unconditionally `O(n + nm)`).
- `buildDepAdjLoop`: extracts dependent-link adjacency lists from an `AugmentedChart` in
  `O(n + m)` time.
-/

public section

open Cslib.Algorithms.Lean
open SimpleGraph

namespace Papers.arxiv_2511_16812

/-! ### 1. Reusable `TimeM ℕ` Table-Evaluation and Minimization Combinators -/

/-- Evaluate a 1D table `f : Fin k → TimeM ℕ ℝ` over the first `m ≤ k` entries. -/
noncomputable def evalTable1D {k : ℕ} (f : Fin k → TimeM ℕ ℝ) :
    (m : ℕ) → m ≤ k → TimeM ℕ (Fin k → ℝ)
  | 0, _ => pure fun _ => 0
  | m + 1, hm => do
    let prev ← evalTable1D f m (Nat.le_of_succ_le hm)
    let v ← f ⟨m, hm⟩
    pure fun j => if j.val = m then v else prev j

lemma evalTable1D_time {k : ℕ} (f : Fin k → TimeM ℕ ℝ) (m : ℕ) (hm : m ≤ k) :
    (evalTable1D f m hm).time = ∑ j : Fin m, (f ⟨j.val, lt_of_lt_of_le j.isLt hm⟩).time := by
  induction m with
  | zero => simp [evalTable1D]
  | succ m ih =>
    simp only [evalTable1D, TimeM.time_bind, TimeM.time_pure, add_zero,
      ih (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

lemma evalTable1D_ret {k : ℕ} (f : Fin k → TimeM ℕ ℝ) (m : ℕ) (hm : m ≤ k)
    (j : Fin k) (hj : j.val < m) :
    (evalTable1D f m hm).ret j = (f j).ret := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [evalTable1D, TimeM.ret_bind, TimeM.ret_pure]
    by_cases hjm : j.val = m
    · rw [ite_eq_left hjm]
      congr 2
      exact Fin.ext hjm.symm
    · rw [ite_eq_right hjm]
      exact ih (Nat.le_of_succ_le hm) (by omega)

/-- Evaluate a 2D table `f : Fin a → Fin b → TimeM ℕ ℝ` over the first `m ≤ a` rows. -/
noncomputable def evalTable2D {a b : ℕ} (f : Fin a → Fin b → TimeM ℕ ℝ) :
    (m : ℕ) → m ≤ a → TimeM ℕ (Fin a → Fin b → ℝ)
  | 0, _ => pure fun _ _ => 0
  | m + 1, hm => do
    let prev ← evalTable2D f m (Nat.le_of_succ_le hm)
    let row ← evalTable1D (f ⟨m, hm⟩) b le_rfl
    pure fun i => if i.val = m then row else prev i

lemma evalTable2D_time {a b : ℕ} (f : Fin a → Fin b → TimeM ℕ ℝ) (m : ℕ) (hm : m ≤ a) :
    (evalTable2D f m hm).time =
      ∑ i : Fin m, ∑ j : Fin b, (f ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ j).time := by
  induction m with
  | zero => simp [evalTable2D]
  | succ m ih =>
    simp only [evalTable2D, TimeM.time_bind, TimeM.time_pure, add_zero,
      ih (Nat.le_of_succ_le hm), evalTable1D_time, Fin.sum_univ_castSucc, Fin.val_castSucc,
      Fin.val_last]

lemma evalTable2D_ret {a b : ℕ} (f : Fin a → Fin b → TimeM ℕ ℝ) (m : ℕ) (hm : m ≤ a)
    (i : Fin a) (hi : i.val < m) (j : Fin b) :
    (evalTable2D f m hm).ret i j = (f i j).ret := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [evalTable2D, TimeM.ret_bind, TimeM.ret_pure]
    by_cases him : i.val = m
    · rw [ite_eq_left him]
      have hrow := evalTable1D_ret (f ⟨m, hm⟩) b le_rfl j j.isLt
      rw [hrow]
      congr 2
      exact Fin.ext him.symm
    · rw [ite_eq_right him]
      exact ih (Nat.le_of_succ_le hm) (by omega)

private noncomputable def minOverFinAux {k : ℕ} (f : Fin k → TimeM ℕ ℝ) :
    (m : ℕ) → m < k → TimeM ℕ ℝ
  | 0, hm => f ⟨0, hm⟩
  | m + 1, hm => do
    let acc ← minOverFinAux f m (Nat.lt_of_succ_lt hm)
    let v ← f ⟨m + 1, hm⟩
    TimeM.tick 1
    pure (min acc v)

private lemma minOverFinAux_time {k : ℕ} (f : Fin k → TimeM ℕ ℝ) (m : ℕ) (hm : m < k) :
    (minOverFinAux f m hm).time =
      m + ∑ j : Fin (m + 1), (f ⟨j.val, by omega⟩).time := by
  induction m with
  | zero => simp [minOverFinAux]
  | succ m ih =>
    simp only [minOverFinAux, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      ih (Nat.lt_of_succ_lt hm), Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    omega

private lemma minOverFinAux_ret {k : ℕ} (f : Fin k → TimeM ℕ ℝ) (m : ℕ) (hm : m < k) :
    (minOverFinAux f m hm).ret =
      Finset.inf' (Finset.univ.filter fun j : Fin k => j.val ≤ m)
        ⟨⟨0, Nat.zero_lt_of_lt hm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.zero_le m⟩⟩
        (fun j => (f j).ret) := by
  induction m with
  | zero =>
    simp only [minOverFinAux]
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun j hj => ?_
      have hjm : j.val ≤ 0 := (Finset.mem_filter.1 hj).2
      have hjeq : j = ⟨0, hm⟩ := Fin.ext (show j.val = 0 by omega)
      rw [hjeq]
    · exact Finset.inf'_le (fun x => (f x).ret)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.zero_le 0⟩)
  | succ m ih =>
    simp only [minOverFinAux, TimeM.ret_bind, TimeM.ret_pure, ih (Nat.lt_of_succ_lt hm)]
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun j hj => ?_
      have hjm : j.val ≤ m + 1 := (Finset.mem_filter.1 hj).2
      by_cases hle : j.val ≤ m
      · have hmem : j ∈ Finset.univ.filter (fun x : Fin k => x.val ≤ m) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ j, hle⟩
        exact (min_le_left _ _).trans (Finset.inf'_le (fun x => (f x).ret) hmem)
      · have hjeq : j = ⟨m + 1, hm⟩ := Fin.ext (show j.val = m + 1 by omega)
        subst hjeq
        exact min_le_right _ _
    · refine le_min ?_ ?_
      · refine Finset.le_inf' _ _ fun j hj => ?_
        have hjm : j.val ≤ m := (Finset.mem_filter.1 hj).2
        have hmem : j ∈ Finset.univ.filter (fun x : Fin k => x.val ≤ m + 1) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ j, Nat.le_succ_of_le hjm⟩
        exact Finset.inf'_le (fun x => (f x).ret) hmem
      · have hmem : (⟨m + 1, hm⟩ : Fin k) ∈
            Finset.univ.filter (fun x : Fin k => x.val ≤ m + 1) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩
        exact Finset.inf'_le (fun x => (f x).ret) hmem

/-- Exact minimum of `f : Fin (d + 1) → TimeM ℕ ℝ` over all `Fin (d + 1)`. -/
noncomputable def minOverFinSucc {d : ℕ} (f : Fin (d + 1) → TimeM ℕ ℝ) : TimeM ℕ ℝ :=
  minOverFinAux f d (Nat.lt_succ_self d)

lemma minOverFinSucc_time {d : ℕ} (f : Fin (d + 1) → TimeM ℕ ℝ) :
    (minOverFinSucc f).time = d + ∑ j : Fin (d + 1), (f j).time := by
  simpa [minOverFinSucc] using minOverFinAux_time f d (Nat.lt_succ_self d)

lemma minOverFinSucc_ret {d : ℕ} (f : Fin (d + 1) → TimeM ℕ ℝ) :
    (minOverFinSucc f).ret =
      Finset.inf' Finset.univ Finset.univ_nonempty (fun j => (f j).ret) := by
  have huniv : (Finset.univ.filter fun j : Fin (d + 1) => j.val ≤ d) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  simpa [minOverFinSucc, huniv] using minOverFinAux_ret f d (Nat.lt_succ_self d)

/-- Sum `f : Fin k → TimeM ℕ ℝ` over the first `m ≤ k` indices, charging `1` tick per addition. -/
noncomputable def sumOverFin {k : ℕ} (f : Fin k → TimeM ℕ ℝ) :
    (m : ℕ) → m ≤ k → TimeM ℕ ℝ
  | 0, _ => pure 0
  | m + 1, hm => do
    let acc ← sumOverFin f m (Nat.le_of_succ_le hm)
    let v ← f ⟨m, hm⟩
    TimeM.tick 1
    pure (acc + v)

lemma sumOverFin_time {k : ℕ} (f : Fin k → TimeM ℕ ℝ) (m : ℕ) (hm : m ≤ k) :
    (sumOverFin f m hm).time = m + ∑ j : Fin m, (f ⟨j.val, lt_of_lt_of_le j.isLt hm⟩).time := by
  induction m with
  | zero => simp [sumOverFin]
  | succ m ih =>
    simp only [sumOverFin, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      ih (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    omega

lemma sumOverFin_ret {k : ℕ} (f : Fin k → TimeM ℕ ℝ) (m : ℕ) (hm : m ≤ k) :
    (sumOverFin f m hm).ret = ∑ j : Fin m, (f ⟨j.val, lt_of_lt_of_le j.isLt hm⟩).ret := by
  induction m with
  | zero => simp [sumOverFin]
  | succ m ih =>
    simp only [sumOverFin, TimeM.ret_bind, TimeM.ret_pure,
      ih (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

private lemma clog_two_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

lemma degree_le_n [DecidableRel G.graph.Adj] (v : Fin n) :
    G.graph.degree v ≤ n := by
  rw [← G.graph.card_neighborFinset_eq_degree v]
  simpa [Fintype.card_fin] using Finset.card_le_univ (G.graph.neighborFinset v)

lemma sum_sq_degrees_le [DecidableRel G.graph.Adj] :
    ∑ j : Fin n, (G.graph.degree j) ^ 2 ≤ 2 * n * G.numEdges := by
  calc
    ∑ j : Fin n, (G.graph.degree j) ^ 2
        ≤ ∑ j : Fin n, n * G.graph.degree j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hd := G.degree_le_n j
      nlinarith
    _ = n * ∑ j : Fin n, G.graph.degree j := (Finset.mul_sum ..).symm
    _ = n * (2 * G.numEdges) := by rw [G.sum_degrees_eq_two_mul_numEdges]
    _ = 2 * n * G.numEdges := by ring

lemma sum_bar_prod_le [DecidableRel G.graph.Adj] :
    ∑ j : Fin n, ((G.leftNeighbors j).length + 1) * ((G.rightNeighbors j).length + 1) ≤
      n + 2 * G.numEdges + 2 * n * G.numEdges := by
  have hterm : ∀ j : Fin n,
      ((G.leftNeighbors j).length + 1) * ((G.rightNeighbors j).length + 1) ≤
        1 + G.graph.degree j + (G.graph.degree j) ^ 2 := by
    intro j
    have hsum := G.length_left_add_right j
    nlinarith
  calc
    ∑ j : Fin n, ((G.leftNeighbors j).length + 1) * ((G.rightNeighbors j).length + 1)
        ≤ ∑ j : Fin n, (1 + G.graph.degree j + (G.graph.degree j) ^ 2) :=
      Finset.sum_le_sum fun j _ => hterm j
    _ = n + (∑ j : Fin n, G.graph.degree j) + (∑ j : Fin n, (G.graph.degree j) ^ 2) := by
      simp [Finset.sum_add_distrib]
    _ ≤ n + 2 * G.numEdges + 2 * n * G.numEdges := by
      rw [G.sum_degrees_eq_two_mul_numEdges]
      have hsq := G.sum_sq_degrees_le
      omega

/-! ### 2. Lemma 3: `O(nm)` DP Without Dependent Links -/

/-- Solve a single bar `j` in isolation given a precomputed `AugmentedChart`. -/
noncomputable def solveBarNoDL [DecidableRel G.graph.Adj] (aug : AugmentedChart G) (j : Fin n) :
    TimeM ℕ ℝ := do
  let a := (G.leftNeighbors j).length
  let b := (G.rightNeighbors j).length
  let cL ← evalTable2D (fun (p : Fin a) (k : Fin (b + 1)) =>
    G.lookupIndepCostL aug j p k.val) a le_rfl
  let cR ← evalTable2D (fun (q : Fin b) (k : Fin (a + 1)) =>
    G.lookupIndepCostR aug j q k.val) b le_rfl
  let tbl ← barMergeDP a b cL cR
  pure (tbl (Fin.last a) (Fin.last b))

lemma solveBarNoDL_ret [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (j : Fin n) :
    (G.solveBarNoDL aug j).ret =
      Finset.inf' Finset.univ Finset.univ_nonempty (G.barIndepCost j) := by
  have hlk := G.lookup_correct_and_const_time hc
  simp only [solveBarNoDL, TimeM.ret_bind, TimeM.ret_pure]
  rw [barMergeDP_ret_last_eq_inf]
  congr 1
  ext s
  rw [G.barIndepCost_eq j s, barMergeCost_eq]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [evalTable2D_ret _ _ le_rfl p p.isLt (s.posL p)]
    exact (hlk.2.2.1 j p (s.posL p).val).1
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [evalTable2D_ret _ _ le_rfl q q.isLt (s.posR q)]
    exact (hlk.2.2.2 j q (s.posR q).val).1

lemma solveBarNoDL_time_le [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (j : Fin n) :
    (G.solveBarNoDL aug j).time ≤
      5 * (((G.leftNeighbors j).length + 1) * ((G.rightNeighbors j).length + 1)) := by
  have hlk := G.lookup_correct_and_const_time hc
  simp only [solveBarNoDL, TimeM.time_bind, TimeM.time_pure, add_zero, evalTable2D_time,
    barMergeDP_time]
  have hL : ∑ p : Fin (G.leftNeighbors j).length,
      ∑ k : Fin ((G.rightNeighbors j).length + 1),
        (G.lookupIndepCostL aug j p k.val).time =
      2 * (G.leftNeighbors j).length * ((G.rightNeighbors j).length + 1) := by
    have hconst : ∀ (p : Fin (G.leftNeighbors j).length)
        (k : Fin ((G.rightNeighbors j).length + 1)),
        (G.lookupIndepCostL aug j p k.val).time = 2 := fun p k => (hlk.2.2.1 j p k.val).2
    simp_rw [hconst]
    simp [Finset.sum_const, smul_eq_mul]
    ring
  have hR : ∑ q : Fin (G.rightNeighbors j).length,
      ∑ k : Fin ((G.leftNeighbors j).length + 1),
        (G.lookupIndepCostR aug j q k.val).time =
      2 * (G.rightNeighbors j).length * ((G.leftNeighbors j).length + 1) := by
    have hconst : ∀ (q : Fin (G.rightNeighbors j).length)
        (k : Fin ((G.leftNeighbors j).length + 1)),
        (G.lookupIndepCostR aug j q k.val).time = 2 := fun q k => (hlk.2.2.2 j q k.val).2
    simp_rw [hconst]
    simp [Finset.sum_const, smul_eq_mul]
    ring
  rw [hL, hR]
  nlinarith

/-- **Lemma 3**: Dynamic programming algorithm minimizing vertical link length
in `O(nm)` time when the chart has no dependent links. -/
noncomputable def solveNoDL [DecidableRel G.graph.Adj] : TimeM ℕ ℝ :=
  if n = 0 then
    pure 0
  else do
    let aug ← G.augmentChart
    sumOverFin (fun j => G.solveBarNoDL aug j) n le_rfl

/-- Correctness of `solveNoDL`: returns `G.minVerticalLength` whenever `G.dependentGraph = ⊥`. -/
theorem solveNoDL_correct [DecidableRel G.graph.Adj] (hnodep : G.dependentGraph = ⊥) :
    G.solveNoDL.ret = G.minVerticalLength := by
  unfold solveNoDL
  split_ifs with hn0
  · subst hn0
    rw [TimeM.ret_pure, G.minVerticalLength_eq_sum_bars_of_no_dep hnodep]
    simp
  · have hn1 : 1 ≤ n := by omega
    have haug := G.augmentChart_correct hn1
    simp only [TimeM.ret_bind, sumOverFin_ret]
    rw [G.minVerticalLength_eq_sum_bars_of_no_dep hnodep]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact G.solveBarNoDL_ret haug j

/-- Unconditional running-time bound for `solveNoDL`: `O(n + nm)`. -/
theorem solveNoDL_time_le_uncond [DecidableRel G.graph.Adj] :
    G.solveNoDL.time ≤ 35 * (n + n * G.numEdges) := by
  unfold solveNoDL
  split_ifs with hn0
  · simp [hn0]
  · have hn1 : 1 ≤ n := by omega
    have haug_c := G.augmentChart_correct hn1
    have haug_t := G.augmentChart_time_le hn1
    have haug_le : G.augmentChart.time ≤ 7 * (n + G.numEdges * (n + 1)) := by
      have hmin : min (n ^ 2) (n + G.numEdges * (Nat.clog 2 n + 1)) ≤
          n + G.numEdges * (Nat.clog 2 n + 1) := min_le_right _ _
      have hclog := clog_two_le n
      have hmul : G.numEdges * (Nat.clog 2 n + 1) ≤ G.numEdges * (n + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    simp only [TimeM.time_bind, sumOverFin_time]
    have hbars : ∑ j : Fin n,
        (G.solveBarNoDL G.augmentChart.ret ⟨j.val, lt_of_lt_of_le j.isLt le_rfl⟩).time ≤
        5 * (n + 2 * G.numEdges + 2 * n * G.numEdges) := by
      calc
        ∑ j : Fin n,
            (G.solveBarNoDL G.augmentChart.ret ⟨j.val, lt_of_lt_of_le j.isLt le_rfl⟩).time
            = ∑ j : Fin n, (G.solveBarNoDL G.augmentChart.ret j).time := rfl
        _ ≤ ∑ j : Fin n,
              5 * (((G.leftNeighbors j).length + 1) * ((G.rightNeighbors j).length + 1)) :=
          Finset.sum_le_sum fun j _ => G.solveBarNoDL_time_le haug_c j
        _ = 5 * ∑ j : Fin n,
              ((G.leftNeighbors j).length + 1) * ((G.rightNeighbors j).length + 1) :=
          (Finset.mul_sum ..).symm
        _ ≤ 5 * (n + 2 * G.numEdges + 2 * n * G.numEdges) :=
          Nat.mul_le_mul_left 5 G.sum_bar_prod_le
    have hm_le : G.numEdges ≤ n * G.numEdges := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith

/-- **Lemma 3**: When `1 ≤ m`, `solveNoDL` runs in `O(nm)` time. -/
theorem solveNoDL_time_le [DecidableRel G.graph.Adj] (hm : 1 ≤ G.numEdges) :
    G.solveNoDL.time ≤ 70 * (n * G.numEdges) := by
  have h := G.solveNoDL_time_le_uncond
  have hn_le : n ≤ n * G.numEdges := Nat.le_mul_of_pos_right n (by omega)
  nlinarith

/-! ### 3. Building the Dependent-Link Adjacency List in `O(n + m)` Time -/

private def filterDepList [DecidableRel G.graph.Adj] (aug : AugmentedChart G) (u : Fin n) :
    List (Fin n) → TimeM ℕ (List (Fin n))
  | [] => pure []
  | w :: rest => do
    let tl ← filterDepList aug u rest
    let b ← (if u < w then G.lookupLinkType aug u w else G.lookupLinkType aug w u)
    if !b then pure (w :: tl) else pure tl

private lemma filterDepList_time [DecidableRel G.graph.Adj] (aug : AugmentedChart G) (u : Fin n)
    (l : List (Fin n)) :
    (filterDepList G aug u l).time = l.length := by
  induction l with
  | nil => simp [filterDepList]
  | cons w rest ih =>
    have hlt1 :
        (if u < w then G.lookupLinkType aug u w else G.lookupLinkType aug w u).time = 1 := by
      split_ifs <;> exact G.lookupLinkType_time aug _ _
    simp only [filterDepList, TimeM.time_bind, ih, List.length_cons, hlt1]
    split_ifs <;> simp

private lemma filterDepList_length_le [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (u : Fin n) (l : List (Fin n)) :
    ((filterDepList G aug u l).ret).length ≤ l.length := by
  induction l with
  | nil => simp [filterDepList]
  | cons w rest ih =>
    simp only [filterDepList, TimeM.ret_bind, List.length_cons]
    split_ifs <;> simp <;> omega

private lemma filterDepList_mem [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (u : Fin n) (l : List (Fin n))
    (hl : ∀ w ∈ l, G.graph.Adj u w) (w : Fin n) :
    w ∈ (filterDepList G aug u l).ret ↔ w ∈ l ∧ G.dependentGraph.Adj u w := by
  have hlk := (G.lookup_correct_and_const_time hc).1
  induction l with
  | nil => simp [filterDepList]
  | cons x rest ih =>
    have hx_adj : G.graph.Adj u x := hl x List.mem_cons_self
    have hrest : ∀ z ∈ rest, G.graph.Adj u z := fun z hz => hl z (List.mem_cons_of_mem _ hz)
    set b := (if u < x then G.lookupLinkType aug u x else G.lookupLinkType aug x u).ret
    have hdep_x : (!b) = true ↔ G.dependentGraph.Adj u x := by
      rcases lt_trichotomy u x with hlt | heq | hgt
      · have hb_eq : b = (G.lookupLinkType aug u x).ret := by simp only [b, ite_eq_left hlt]
        rw [hb_eq, G.dependentGraph_adj_iff_not_indep hlt]
        have hbi : (G.lookupLinkType aug u x).ret = true ↔ G.IsIndependentLink u x hlt hx_adj :=
          (hlk u x hlt hx_adj).1
        constructor
        · intro h
          refine ⟨hx_adj, fun hind => ?_⟩
          have ht : (G.lookupLinkType aug u x).ret = true := hbi.2 hind
          rw [ht] at h
          simp at h
        · rintro ⟨_, hnd⟩
          cases hb : (G.lookupLinkType aug u x).ret with
          | false => rfl
          | true => exact (hnd (hbi.1 hb)).elim
      · exact (G.graph.ne_of_adj hx_adj heq).elim
      · have hnot : ¬ u < x := lt_asymm hgt
        have hb_eq : b = (G.lookupLinkType aug x u).ret := by simp only [b, ite_eq_right hnot]
        rw [hb_eq, G.dependentGraph.adj_comm, G.dependentGraph_adj_iff_not_indep hgt]
        have hbi : (G.lookupLinkType aug x u).ret = true ↔
            G.IsIndependentLink x u hgt hx_adj.symm := (hlk x u hgt hx_adj.symm).1
        constructor
        · intro h
          refine ⟨hx_adj.symm, fun hind => ?_⟩
          have ht : (G.lookupLinkType aug x u).ret = true := hbi.2 hind
          rw [ht] at h
          simp at h
        · rintro ⟨_, hnd⟩
          cases hb : (G.lookupLinkType aug x u).ret with
          | false => rfl
          | true => exact (hnd (hbi.1 hb)).elim
    simp only [filterDepList, TimeM.ret_bind]
    have hih := ih hrest
    by_cases hdx : (!b) = true
    · rw [ite_eq_left hdx, TimeM.ret_pure, List.mem_cons, List.mem_cons]
      constructor
      · rintro (rfl | hw)
        · exact ⟨Or.inl rfl, hdep_x.1 hdx⟩
        · have ⟨h1, h2⟩ := hih.1 hw
          exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | hw, hdep⟩
        · exact Or.inl rfl
        · exact Or.inr (hih.2 ⟨hw, hdep⟩)
    · rw [ite_eq_right hdx, TimeM.ret_pure, List.mem_cons]
      constructor
      · intro hw
        have ⟨h1, h2⟩ := hih.1 hw
        exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | hw, hdep⟩
        · exact (hdx (hdep_x.2 hdep)).elim
        · exact hih.2 ⟨hw, hdep⟩

/-- Build the dependent-link adjacency list for the first `k ≤ n` bars in `O(k + ∑ deg)` time. -/
def buildDepAdjLoop [DecidableRel G.graph.Adj] (aug : AugmentedChart G) :
    (k : ℕ) → k ≤ n → TimeM ℕ (Fin n → List (Fin n))
  | 0, _ => pure fun _ => []
  | k + 1, hk => do
    let prev ← buildDepAdjLoop aug k (Nat.le_of_succ_le hk)
    let u : Fin n := ⟨k, hk⟩
    TimeM.tick 1
    let nbrs ← filterDepList G aug u (G.leftNeighbors u ++ G.rightNeighbors u)
    pure fun x => if x = u then nbrs else prev x

lemma buildDepAdjLoop_time [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (k : ℕ) (hk : k ≤ n) :
    (buildDepAdjLoop G aug k hk).time =
      k + ∑ j : Fin k, G.graph.degree ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
  induction k with
  | zero => simp [buildDepAdjLoop]
  | succ k ih =>
    simp only [buildDepAdjLoop, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      ih (Nat.le_of_succ_le hk), filterDepList_time, List.length_append,
      G.length_left_add_right, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    omega

lemma buildDepAdjLoop_ret [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (k : ℕ) (hk : k ≤ n) (u : Fin n) (hu : u.val < k) :
    (∀ w, w ∈ (buildDepAdjLoop G aug k hk).ret u ↔ G.dependentGraph.Adj u w) ∧
    ((buildDepAdjLoop G aug k hk).ret u).length ≤ G.graph.degree u := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [buildDepAdjLoop, TimeM.ret_bind, TimeM.ret_pure]
    by_cases huk : u = ⟨k, hk⟩
    · have hku : (⟨k, hk⟩ : Fin n) = u := huk.symm
      rw [ite_eq_left huk, hku]
      have hl : ∀ w ∈ G.leftNeighbors u ++ G.rightNeighbors u, G.graph.Adj u w := by
        intro w hw
        rcases List.mem_append.1 hw with h | h
        · exact (G.mem_leftNeighbors.1 h).2.symm
        · exact (G.mem_rightNeighbors.1 h).2
      refine ⟨fun w => ?_, ?_⟩
      · rw [G.filterDepList_mem hc u _ hl w]
        constructor
        · exact fun h => h.2
        · intro hdep
          refine ⟨?_, hdep⟩
          have hadj : G.graph.Adj u w := G.dependentGraph_le hdep
          rcases lt_trichotomy w u with hlt | heq | hgt
          · exact List.mem_append_left _ (G.mem_leftNeighbors.2 ⟨hlt, hadj.symm⟩)
          · exact (G.graph.ne_of_adj hadj heq.symm).elim
          · exact List.mem_append_right _ (G.mem_rightNeighbors.2 ⟨hgt, hadj⟩)
      · have hlen := filterDepList_length_le G aug u (G.leftNeighbors u ++ G.rightNeighbors u)
        rw [List.length_append, G.length_left_add_right] at hlen
        exact hlen
    · rw [ite_eq_right huk]
      have hu' : u.val < k := by
        have : u.val ≠ k := fun h => huk (Fin.ext h)
        omega
      exact ih (Nat.le_of_succ_le hk) hu'

end LinkedBarChart

end Papers.arxiv_2511_16812
