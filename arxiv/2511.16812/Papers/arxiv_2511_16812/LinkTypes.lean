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
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2511_16812.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Link-Type Preprocessing

Formalizes **Lemma 2** of `arXiv:2511.16812`:

- `computeLRSets`, `computeLRSets_correct`, `computeLRSets_time_le`: given an unsorted adjacency
  list representation of `G` with ordered vertices `0 < 1 < ... < n - 1`, computes the ordered
  left-neighbor lists `L_j` and right-neighbor lists `R_j` for all bars in `O(n + m)` time.
- `MaxSegTree` (`build`, `query`, `query_ret_eq_fold`, `query_time_le`): balanced binary
  range-maximum tree supporting `O(n)` construction and `O(log n)` intermediate-height queries.
- `augmentChart`, `augmentChart_correct`, `augmentChart_time_le`: augments all bars and links in
  `O(min(n^2, n + m log n))` time (switching between quadratic sweep and segment tree).
- `lookup_correct_and_const_time`: link types, independent block costs, and dependent `λ` values
  are queried from the augmented structure in `O(1)` time.
-/

public section

open Cslib.Algorithms.Lean
open SimpleGraph

namespace Papers.arxiv_2511_16812

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-! ### 1. Computing Ordered `L_j` and `R_j` Sets in `O(n + m)` Time -/

/-- Adjacency-list representation of `G = (V, E, w)` with only `V = Fin n` ordered (the incident
lists `adjList v` need not be sorted). -/
structure AdjListInput (G : LinkedBarChart n) where
  /-- Unsorted incident neighbor list for each bar `v`. -/
  adjList : Fin n → List (Fin n)
  /-- Each incident list is duplicate-free. -/
  nodup : ∀ v, (adjList v).Nodup
  /-- Membership in `adjList v` matches `G.graph.Adj v`. -/
  mem_iff : ∀ v u, u ∈ adjList v ↔ G.graph.Adj v u

private def processAdjListForBar (n : ℕ) (i : Fin n) :
    List (Fin n) → (Fin n → List (Fin n)) × (Fin n → List (Fin n)) →
    TimeM ℕ ((Fin n → List (Fin n)) × (Fin n → List (Fin n)))
  | [], acc => pure acc
  | j :: rest, (accL, accR) => do
    TimeM.tick 1
    let acc' :=
      if i < j then
        (fun k => if k = j then i :: accL k else accL k, accR)
      else if j < i then
        (accL, fun k => if k = j then i :: accR k else accR k)
      else
        (accL, accR)
    processAdjListForBar n i rest acc'

private lemma processAdjListForBar_time (n : ℕ) (i : Fin n) (l : List (Fin n))
    (acc : (Fin n → List (Fin n)) × (Fin n → List (Fin n))) :
    (processAdjListForBar n i l acc).time = l.length := by
  induction l generalizing acc with
  | nil => simp [processAdjListForBar]
  | cons j rest ih =>
    simp only [processAdjListForBar, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

private lemma processAdjListForBar_ret (n : ℕ) (i : Fin n) (l : List (Fin n)) (hl : l.Nodup)
    (accL accR : Fin n → List (Fin n)) :
    (∀ k, (processAdjListForBar n i l (accL, accR)).ret.1 k =
        if i < k ∧ k ∈ l then i :: accL k else accL k) ∧
    (∀ k, (processAdjListForBar n i l (accL, accR)).ret.2 k =
        if k < i ∧ k ∈ l then i :: accR k else accR k) := by
  induction l generalizing accL accR with
  | nil => simp [processAdjListForBar]
  | cons j rest ih =>
    obtain ⟨hj_not, hrest_nd⟩ := List.nodup_cons.1 hl
    simp only [processAdjListForBar, TimeM.ret_bind]
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      obtain ⟨ihL, ihR⟩ := ih hrest_nd (fun k => if k = j then i :: accL k else accL k) accR
      refine ⟨fun k => ?_, fun k => ?_⟩
      · rw [ihL k]
        by_cases hkj : k = j
        · subst hkj
          simp [hij, hj_not]
        · simp [hkj]
      · rw [ihR k]
        by_cases hkj : k = j
        · subst hkj
          have hlt : ¬ k < i := lt_asymm hij
          simp [hlt]
        · simp [hkj]
    · by_cases hji : j < i
      · simp only [hij, hji, ↓reduceIte]
        obtain ⟨ihL, ihR⟩ := ih hrest_nd accL (fun k => if k = j then i :: accR k else accR k)
        refine ⟨fun k => ?_, fun k => ?_⟩
        · rw [ihL k]
          by_cases hkj : k = j
          · subst hkj; simp [hij]
          · simp [hkj]
        · rw [ihR k]
          by_cases hkj : k = j
          · subst hkj
            simp [hji, hj_not]
          · simp [hkj]
      · simp only [hij, hji, ↓reduceIte]
        obtain ⟨ihL, ihR⟩ := ih hrest_nd accL accR
        refine ⟨fun k => ?_, fun k => ?_⟩
        · rw [ihL k]
          by_cases hkj : k = j
          · subst hkj; simp [hij]
          · simp [hkj]
        · rw [ihR k]
          by_cases hkj : k = j
          · subst hkj; simp [hji]
          · simp [hkj]

private def computeLRPass {G : LinkedBarChart n} (inp : AdjListInput G) :
    (k : ℕ) → k ≤ n →
    TimeM ℕ ((Fin n → List (Fin n)) × (Fin n → List (Fin n)))
  | 0, _ => pure (fun _ => [], fun _ => [])
  | k + 1, hk => do
    let acc ← computeLRPass inp k (Nat.le_of_succ_le hk)
    TimeM.tick 1
    processAdjListForBar n ⟨k, hk⟩ (inp.adjList ⟨k, hk⟩) acc

private lemma computeLRPass_time {G : LinkedBarChart n} (inp : AdjListInput G)
    (k : ℕ) (hk : k ≤ n) :
    (computeLRPass inp k hk).time =
      k + ∑ j : Fin k, (inp.adjList ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).length := by
  induction k with
  | zero => simp [computeLRPass]
  | succ k ih =>
    simp only [computeLRPass, TimeM.time_bind, TimeM.time_tick, processAdjListForBar_time,
      ih (Nat.le_of_succ_le hk), Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    omega

private lemma computeLRPass_ret {G : LinkedBarChart n} [DecidableRel G.graph.Adj]
    (inp : AdjListInput G) (k : ℕ) (hk : k ≤ n) (v : Fin n) :
    (computeLRPass inp k hk).ret.1 v =
      (((List.finRange n).take k).filter fun i => decide (i < v ∧ G.graph.Adj i v)).reverse ∧
    (computeLRPass inp k hk).ret.2 v =
      (((List.finRange n).take k).filter fun i => decide (v < i ∧ G.graph.Adj v i)).reverse := by
  induction k with
  | zero => simp [computeLRPass]
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have hprev := ih hk'
    have hstep := processAdjListForBar_ret n ⟨k, hk⟩ (inp.adjList ⟨k, hk⟩)
      (inp.nodup ⟨k, hk⟩) (computeLRPass inp k hk').ret.1 (computeLRPass inp k hk').ret.2
    simp only [computeLRPass, TimeM.ret_bind]
    have htake : (List.finRange n).take (k + 1) =
        (List.finRange n).take k ++ [⟨k, hk⟩] := by
      have hlen : k < (List.finRange n).length := by rw [List.length_finRange]; omega
      rw [List.take_succ_eq_append_getElem hlen]
      simp
    constructor
    · rw [hstep.1 v, hprev.1, htake, List.filter_append, List.reverse_append]
      simp only [List.filter_cons, List.filter_nil, inp.mem_iff]
      by_cases h : (⟨k, hk⟩ : Fin n) < v ∧ G.graph.Adj ⟨k, hk⟩ v
      · simp [h]
      · simp [h]
    · rw [hstep.2 v, hprev.2, htake, List.filter_append, List.reverse_append]
      simp only [List.filter_cons, List.filter_nil, inp.mem_iff]
      have hsymm : G.graph.Adj ⟨k, hk⟩ v ↔ G.graph.Adj v ⟨k, hk⟩ := G.graph.adj_comm _ _
      by_cases h : v < (⟨k, hk⟩ : Fin n) ∧ G.graph.Adj v ⟨k, hk⟩
      · have h' : v < (⟨k, hk⟩ : Fin n) ∧ G.graph.Adj ⟨k, hk⟩ v := ⟨h.1, hsymm.2 h.2⟩
        simp [h, h']
      · have h' : ¬ (v < (⟨k, hk⟩ : Fin n) ∧ G.graph.Adj ⟨k, hk⟩ v) := fun ⟨a, b⟩ =>
          h ⟨a, hsymm.1 b⟩
        simp [h, h']

/-- **Lemma 2 (`\label{lem:computationLinkTypes}`, Part 1)**: Compute the ordered `L_j` and `R_j`
lists for all bars from an unsorted adjacency list in `O(n + m)` time. -/
def computeLRSets {G : LinkedBarChart n} (inp : AdjListInput G) :
    TimeM ℕ ((Fin n → List (Fin n)) × (Fin n → List (Fin n))) := do
  let res ← computeLRPass inp n le_rfl
  TimeM.tick (∑ j : Fin n, (res.2 j).length)
  pure (res.1, fun j => (res.2 j).reverse)

/-- Correctness of `computeLRSets`: outputs the exact sorted `L_j` and `R_j` lists. -/
theorem computeLRSets_correct [DecidableRel G.graph.Adj] (inp : AdjListInput G) (j : Fin n) :
    (computeLRSets inp).ret.1 j = G.leftNeighbors j ∧
    (computeLRSets inp).ret.2 j = G.rightNeighbors j := by
  simp only [computeLRSets, TimeM.ret_bind, TimeM.ret_pure]
  have h := computeLRPass_ret inp n le_rfl j
  have htake : (List.finRange n).take n = List.finRange n := by
    rw [List.take_of_length_le (by simp)]
  rw [htake] at h
  exact ⟨h.1.trans (G.leftNeighbors_eq_filter j).symm,
    by rw [h.2, List.reverse_reverse, G.rightNeighbors_eq_filter j]⟩

/-- Running time of `computeLRSets`: `O(n + m)` (specifically `≤ n + 3 * m`). -/
theorem computeLRSets_time_le [DecidableRel G.graph.Adj] (inp : AdjListInput G) :
    (computeLRSets inp).time ≤ n + 3 * G.numEdges := by
  simp only [computeLRSets, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  rw [computeLRPass_time]
  have hadj_len : ∀ j : Fin n, (inp.adjList j).length = G.graph.degree j := by
    intro j
    rw [← List.toFinset_card_of_nodup (inp.nodup j), ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp [inp.mem_iff]
  have hsum_deg : ∑ j : Fin n, (inp.adjList j).length = 2 * G.numEdges := by
    simp_rw [hadj_len]
    exact G.sum_degrees_eq_two_mul_numEdges
  have hR_exact : ∑ j : Fin n, (G.rightNeighbors j).length = G.numEdges := by
    rw [G.numEdges_eq_card_edgeFinset, ← G.card_directedEdges]
    symm
    trans ∑ _x : (Σ i : Fin n, Fin (G.rightNeighbors i).length), (1 : ℕ)
    · rw [Finset.card_eq_sum_ones]
      refine Finset.sum_bij (fun p hp =>
          let h := G.mem_directedEdges.1 hp
          (⟨p.1, G.rightIdx p.1 p.2 h.1 h.2⟩ : Σ i : Fin n, Fin (G.rightNeighbors i).length))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := G.mem_directedEdges.1 hp₁
        have h2 := G.mem_directedEdges.1 hp₂
        have hfst : p₁.1 = p₂.1 := congrArg Sigma.fst heq
        cases p₁ with | mk a₁ b₁ =>
        cases p₂ with | mk a₂ b₂ =>
        dsimp only at hfst; subst hfst
        have hsnd : G.rightIdx a₁ b₁ h1.1 h1.2 = G.rightIdx a₁ b₂ h2.1 h2.2 :=
          eq_of_heq (Sigma.mk.inj_iff.1 heq).2
        have hb : b₁ = b₂ := by
          have := congrArg (fun q : Fin (G.rightNeighbors a₁).length =>
            (G.rightNeighbors a₁)[q.val]) hsnd
          simpa using this
        subst hb; rfl
      · intro ⟨i, q⟩ _
        set j := (G.rightNeighbors i)[q.val]
        have hjmem : j ∈ G.rightNeighbors i := List.getElem_mem q.isLt
        have hij : i < j ∧ G.graph.Adj i j := (G.mem_rightNeighbors).1 hjmem
        refine ⟨(i, j), G.mem_directedEdges.2 hij,
          Sigma.ext rfl (heq_of_eq (G.rightIdx_getElem i q))⟩
    · rw [Fintype.sum_sigma]
      simp
  have hR_len : ∑ j : Fin n, ((computeLRPass inp n le_rfl).ret.2 j).length = G.numEdges := by
    have hcorr : ∀ j : Fin n, ((computeLRPass inp n le_rfl).ret.2 j).length =
        (G.rightNeighbors j).length := by
      intro j
      have h := (computeLRPass_ret inp n le_rfl j).2
      have htake : (List.finRange n).take n = List.finRange n := by
        rw [List.take_of_length_le (by simp)]
      rw [h, htake, List.length_reverse, G.rightNeighbors_eq_filter j]
    simp_rw [hcorr]
    exact hR_exact
  have hsum_eq :
      ∑ j : Fin n, (inp.adjList ⟨j.val, lt_of_lt_of_le j.isLt le_rfl⟩).length = 2 * G.numEdges :=
    hsum_deg
  omega

/-! ### 2. Balanced Binary Range-Maximum Segment Tree (`O(n)` Build, `O(log n)` Query) -/

private lemma fold_max_union {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ) :
    (s ∪ t).fold max 0 f = max (s.fold max 0 f) (t.fold max 0 f) := by
  apply le_antisymm
  · rw [Finset.fold_max_le]
    refine ⟨le_max_of_le_left ((Finset.le_fold_max 0).2 (Or.inl le_rfl)), fun x hx => ?_⟩
    rcases Finset.mem_union.1 hx with hxs | hxt
    · exact le_max_of_le_left ((Finset.le_fold_max (f x)).2 (Or.inr ⟨x, hxs, le_rfl⟩))
    · exact le_max_of_le_right ((Finset.le_fold_max (f x)).2 (Or.inr ⟨x, hxt, le_rfl⟩))
  · refine max_le ?_ ?_
    · rw [Finset.fold_max_le]
      refine ⟨(Finset.le_fold_max 0).2 (Or.inl le_rfl), fun x hx =>
        (Finset.le_fold_max (f x)).2 (Or.inr ⟨x, Finset.mem_union_left t hx, le_rfl⟩)⟩
    · rw [Finset.fold_max_le]
      refine ⟨(Finset.le_fold_max 0).2 (Or.inl le_rfl), fun x hx =>
        (Finset.le_fold_max (f x)).2 (Or.inr ⟨x, Finset.mem_union_right s hx, le_rfl⟩)⟩

/-- Binary range-maximum tree over a range `[lo, hi)` of bar indices, supporting `O(n)`
construction and `O(log n)` range-maximum queries for `interHeight`. -/
inductive MaxSegTree : Type
  | leaf (idx : ℕ) (val : ℝ) : MaxSegTree
  | node (lo mid hi : ℕ) (val : ℝ) (left right : MaxSegTree) : MaxSegTree

namespace MaxSegTree

/-- Stored maximum value at the root of a segment tree. -/
@[expose] def rootVal : MaxSegTree → ℝ
  | leaf _ v => v
  | node _ _ _ v _ _ => v

/-- Build a balanced binary range-maximum tree over `[lo, lo + len)` in `TimeM ℕ`. -/
noncomputable def build (f : ℕ → ℝ) (lo : ℕ) : (len : ℕ) → TimeM ℕ MaxSegTree
  | 0 => pure (.leaf lo 0)
  | 1 => do
    TimeM.tick 1
    pure (.leaf lo (f lo))
  | len + 2 => do
    let half := (len + 2) / 2
    let l ← build f lo half
    let r ← build f (lo + half) (len + 2 - half)
    TimeM.tick 1
    pure (.node lo (lo + half) (lo + len + 2) (max l.rootVal r.rootVal) l r)
termination_by len => len

private lemma build_time_le_sub (f : ℕ → ℝ) (lo len : ℕ) :
    (build f lo len).time ≤ 2 * len - 1 := by
  induction len using Nat.strong_induction_on generalizing lo with
  | ind len ih =>
    match len with
    | 0 => simp [build]
    | 1 => simp [build]
    | k + 2 =>
      simp only [build, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      have h1 : (k + 2) / 2 < k + 2 := Nat.div_lt_self (by omega) (by decide)
      have h2 : k + 2 - (k + 2) / 2 < k + 2 := by omega
      have ih1 := ih ((k + 2) / 2) h1 lo
      have ih2 := ih (k + 2 - (k + 2) / 2) h2 (lo + (k + 2) / 2)
      omega

/-- Exact build time of `MaxSegTree.build`: at most `2 * len`. -/
lemma build_time_le (f : ℕ → ℝ) (lo len : ℕ) :
    (build f lo len).time ≤ 2 * len :=
  (build_time_le_sub f lo len).trans (Nat.sub_le _ _)

/-- Structural invariant: every node covers `[lo, hi)` and stores the exact maximum over
`[lo, hi)` (with `0` for nonnegative `f`). -/
def Valid (f : ℕ → ℝ) (lo hi : ℕ) : MaxSegTree → Prop
  | leaf idx v => idx = lo ∧ hi = lo + 1 ∧ v = f lo
  | node l m r v lt rt =>
      l = lo ∧ r = hi ∧ l < m ∧ m < r ∧
      (m - l) * 2 ≤ r - l + 1 ∧ (r - m) * 2 ≤ r - l + 1 ∧
      v = max lt.rootVal rt.rootVal ∧ Valid f l m lt ∧ Valid f m r rt

lemma build_valid (f : ℕ → ℝ) (lo len : ℕ) (hlen : 1 ≤ len) :
    Valid f lo (lo + len) (build f lo len).ret := by
  induction len using Nat.strong_induction_on generalizing lo with
  | ind len ih =>
    match len with
    | 0 => omega
    | 1 => simp [build, Valid]
    | k + 2 =>
      simp only [build, TimeM.ret_bind, TimeM.ret_pure, Valid]
      have hhalf_pos : 1 ≤ (k + 2) / 2 := by omega
      have hrem_pos : 1 ≤ k + 2 - (k + 2) / 2 := by omega
      have h1 : (k + 2) / 2 < k + 2 := Nat.div_lt_self (by omega) (by decide)
      have h2 : k + 2 - (k + 2) / 2 < k + 2 := by omega
      have hv1 := ih ((k + 2) / 2) h1 lo hhalf_pos
      have hv2 := ih (k + 2 - (k + 2) / 2) h2 (lo + (k + 2) / 2) hrem_pos
      have hr : lo + (k + 2) / 2 + (k + 2 - (k + 2) / 2) = lo + (k + 2) := by omega
      rw [hr] at hv2
      refine ⟨trivial, by omega, by omega, by omega, by omega, by omega, trivial, hv1, hv2⟩

/-- Range-maximum query on `[ql, qr)` over a segment tree, charging `1` tick per visited node. -/
noncomputable def query (ql qr : ℕ) : MaxSegTree → TimeM ℕ ℝ
  | leaf idx v => do
    TimeM.tick 1
    if ql ≤ idx ∧ idx < qr then pure v else pure 0
  | node l _ r v lt rt => do
    TimeM.tick 1
    if qr ≤ l ∨ r ≤ ql then
      pure 0
    else if ql ≤ l ∧ r ≤ qr then
      pure v
    else
      let vl ← query ql qr lt
      let vr ← query ql qr rt
      pure (max vl vr)

/-- Depth of a segment tree (number of levels). -/
def depth : MaxSegTree → ℕ
  | leaf _ _ => 1
  | node _ _ _ _ lt rt => max lt.depth rt.depth + 1

private lemma two_pow_depth_build_le (f : ℕ → ℝ) (lo len : ℕ) (hlen : 1 ≤ len) :
    (build f lo len).ret.depth ≤ Nat.clog 2 len + 1 := by
  induction len using Nat.strong_induction_on generalizing lo with
  | ind len ih =>
    match len with
    | 0 => omega
    | 1 => simp [build, depth]
    | k + 2 =>
      simp only [build, TimeM.ret_bind, TimeM.ret_pure, depth]
      have h1 : (k + 2) / 2 < k + 2 := Nat.div_lt_self (by omega) (by decide)
      have h2 : k + 2 - (k + 2) / 2 < k + 2 := by omega
      have hd1 := ih ((k + 2) / 2) h1 lo (by omega)
      have hd2 := ih (k + 2 - (k + 2) / 2) h2 (lo + (k + 2) / 2) (by omega)
      have hclog_eq : Nat.clog 2 (k + 2) = Nat.clog 2 ((k + 2 + 1) / 2) + 1 :=
        Nat.clog_of_one_lt (by decide) (by omega)
      have hm1 : Nat.clog 2 ((k + 2) / 2) ≤ Nat.clog 2 ((k + 2 + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hm2 : Nat.clog 2 (k + 2 - (k + 2) / 2) ≤ Nat.clog 2 ((k + 2 + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      omega

/-- Exactness of `rootVal`: equals the maximum of `f` on `[lo, hi)` (and `0`). -/
lemma rootVal_eq_fold {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) {lo hi : ℕ} {t : MaxSegTree}
    (hv : Valid f lo hi t) :
    t.rootVal = (Finset.Ico lo hi).fold max 0 f := by
  induction t generalizing lo hi with
  | leaf idx v =>
    obtain ⟨rfl, rfl, rfl⟩ := hv
    simp [rootVal, Nat.Ico_succ_singleton, max_eq_left (hf idx)]
  | node l m r v lt rt ihL ihR =>
    obtain ⟨rfl, rfl, hlm, hmr, _, _, rfl, hvL, hvR⟩ := hv
    rw [rootVal, ihL hvL, ihR hvR]
    have hunion : Finset.Ico l r = Finset.Ico l m ∪ Finset.Ico m r :=
      (Finset.Ico_union_Ico_eq_Ico hlm.le hmr.le).symm
    rw [hunion, fold_max_union]

/-- Exactness of `query`: returns the exact maximum of `f` over `[ql, qr) ∩ [lo, hi)` (and `0`). -/
theorem query_ret_eq_fold {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) {lo hi : ℕ} {t : MaxSegTree}
    (hv : Valid f lo hi t) (ql qr : ℕ) :
    (query ql qr t).ret = (Finset.Ico (max ql lo) (min qr hi)).fold max 0 f := by
  induction t generalizing lo hi with
  | leaf idx v =>
    obtain ⟨rfl, rfl, rfl⟩ := hv
    simp only [query, TimeM.ret_bind]
    by_cases h : ql ≤ idx ∧ idx < qr
    · rw [ite_eq_left h, TimeM.ret_pure]
      have hico : Finset.Ico (max ql idx) (min qr (idx + 1)) = {idx} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hico, Finset.fold_singleton, max_eq_left (hf idx)]
    · rw [ite_eq_right h, TimeM.ret_pure]
      have hico : Finset.Ico (max ql idx) (min qr (idx + 1)) = ∅ := by
        ext x
        simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]
        omega
      rw [hico, Finset.fold_empty]
  | node l m r v lt rt ihL ihR =>
    obtain ⟨rfl, rfl, hlm, hmr, _, _, hveq, hvL, hvR⟩ := hv
    simp only [query, TimeM.ret_bind]
    by_cases hdisj : qr ≤ l ∨ r ≤ ql
    · rw [ite_eq_left hdisj, TimeM.ret_pure]
      have hico : Finset.Ico (max ql l) (min qr r) = ∅ := by
        ext x
        simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]
        omega
      rw [hico, Finset.fold_empty]
    · rw [ite_eq_right hdisj]
      by_cases hcov : ql ≤ l ∧ r ≤ qr
      · rw [ite_eq_left hcov, TimeM.ret_pure]
        have hv_root := rootVal_eq_fold hf (t := node l m r v lt rt)
          ⟨rfl, rfl, hlm, hmr, by omega, by omega, hveq, hvL, hvR⟩
        rw [rootVal] at hv_root
        rw [hv_root]
        congr 1
        ext x
        simp only [Finset.mem_Ico]
        omega
      · rw [ite_eq_right hcov]
        simp only [TimeM.ret_bind, TimeM.ret_pure]
        rw [ihL hvL, ihR hvR]
        have hunion : Finset.Ico (max ql l) (min qr r) =
            Finset.Ico (max ql l) (min qr m) ∪ Finset.Ico (max ql m) (min qr r) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_union]
          omega
        rw [hunion, fold_max_union]

private lemma query_leaf_time (ql qr idx : ℕ) (v : ℝ) :
    (query ql qr (leaf idx v)).time = 1 := by
  simp only [query, TimeM.time_bind, TimeM.time_tick]
  split_ifs <;> simp

private lemma query_time_eq_one_of_disj {f : ℕ → ℝ} {lo hi : ℕ} {t : MaxSegTree}
    (hv : Valid f lo hi t) (ql qr : ℕ) (h : qr ≤ lo ∨ hi ≤ ql) :
    (query ql qr t).time = 1 := by
  cases t with
  | leaf idx v => exact query_leaf_time ql qr idx v
  | node l m r v lt rt =>
    obtain ⟨rfl, rfl, _⟩ := hv
    simp [query, h]

private lemma query_time_eq_one_of_cov {f : ℕ → ℝ} {lo hi : ℕ} {t : MaxSegTree}
    (hv : Valid f lo hi t) (ql qr : ℕ) (h : ql ≤ lo ∧ hi ≤ qr) :
    (query ql qr t).time = 1 := by
  cases t with
  | leaf idx v => exact query_leaf_time ql qr idx v
  | node l m r v lt rt =>
    obtain ⟨rfl, rfl, _⟩ := hv
    simp only [query, TimeM.time_bind, TimeM.time_tick]
    by_cases hd : qr ≤ l ∨ r ≤ ql
    · rw [ite_eq_left hd, TimeM.time_pure]; rfl
    · rw [ite_eq_right hd, ite_eq_left h, TimeM.time_pure]; rfl

private lemma query_node_time_le {l m r : ℕ} {v : ℝ} {lt rt : MaxSegTree} {ql qr B : ℕ}
    (hB : 1 ≤ B)
    (hrec : 1 + (query ql qr lt).time + (query ql qr rt).time ≤ B) :
    (query ql qr (node l m r v lt rt)).time ≤ B := by
  simp only [query, TimeM.time_bind, TimeM.time_tick]
  by_cases hdisj : qr ≤ l ∨ r ≤ ql
  · rw [ite_eq_left hdisj, TimeM.time_pure]; exact hB
  · rw [ite_eq_right hdisj]
    by_cases hcov : ql ≤ l ∧ r ≤ qr
    · rw [ite_eq_left hcov, TimeM.time_pure]; exact hB
    · rw [ite_eq_right hcov]
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      omega

private lemma query_time_le_of_left_le {f : ℕ → ℝ} {lo hi : ℕ} {t : MaxSegTree}
    (hv : Valid f lo hi t) {ql qr : ℕ} (hql : ql ≤ lo) :
    (query ql qr t).time ≤ 2 * t.depth := by
  induction t generalizing lo hi with
  | leaf idx v => rw [query_leaf_time]; simp [depth]
  | node l m r v lt rt ihL ihR =>
    obtain ⟨rfl, rfl, hlm, hmr, _, _, _, hvL, hvR⟩ := hv
    refine query_node_time_le (by simp only [depth]; omega) ?_
    simp only [depth]
    by_cases hqrm : qr ≤ m
    · have hrt := query_time_eq_one_of_disj hvR ql qr (Or.inl hqrm)
      have hlt := ihL hvL hql
      omega
    · have hlt := query_time_eq_one_of_cov hvL ql qr ⟨hql, by omega⟩
      have hrt := ihR hvR (hql.trans hlm.le)
      omega

private lemma query_time_le_of_le_right {f : ℕ → ℝ} {lo hi : ℕ} {t : MaxSegTree}
    (hv : Valid f lo hi t) {ql qr : ℕ} (hqr : hi ≤ qr) :
    (query ql qr t).time ≤ 2 * t.depth := by
  induction t generalizing lo hi with
  | leaf idx v => rw [query_leaf_time]; simp [depth]
  | node l m r v lt rt ihL ihR =>
    obtain ⟨rfl, rfl, hlm, hmr, _, _, _, hvL, hvR⟩ := hv
    refine query_node_time_le (by simp only [depth]; omega) ?_
    simp only [depth]
    by_cases hqlm : m ≤ ql
    · have hlt := query_time_eq_one_of_disj hvL ql qr (Or.inr hqlm)
      have hrt := ihR hvR hqr
      omega
    · have hrt := query_time_eq_one_of_cov hvR ql qr ⟨by omega, hqr⟩
      have hlt := ihL hvL (hmr.le.trans hqr)
      omega

/-- Full range-maximum query time bound: at most `4 * t.depth` ticks (`O(log n)`). -/
theorem query_time_le {f : ℕ → ℝ} {lo hi : ℕ} {t : MaxSegTree}
    (hv : Valid f lo hi t) (ql qr : ℕ) :
    (query ql qr t).time ≤ 4 * t.depth := by
  induction t generalizing lo hi with
  | leaf idx v => rw [query_leaf_time]; simp [depth]
  | node l m r v lt rt ihL ihR =>
    obtain ⟨rfl, rfl, hlm, hmr, _, _, _, hvL, hvR⟩ := hv
    refine query_node_time_le (by simp only [depth]; omega) ?_
    simp only [depth]
    by_cases hqrm : qr ≤ m
    · have hrt := query_time_eq_one_of_disj hvR ql qr (Or.inl hqrm)
      have hlt := ihL hvL
      omega
    · by_cases hqlm : m ≤ ql
      · have hlt := query_time_eq_one_of_disj hvL ql qr (Or.inr hqlm)
        have hrt := ihR hvR
        omega
      · have hlt := query_time_le_of_le_right hvL (ql := ql) (qr := qr) (by omega)
        have hrt := query_time_le_of_left_le hvR (ql := ql) (qr := qr) (by omega)
        omega

end MaxSegTree

/-! ### 3. Augmented Chart Structure and `O(1)` Queries -/

/-- Precomputed augmentation table for a linked bar chart, storing prefix sums, bar heights,
maximum intermediate heights, link types (`true` = independent, `false` = dependent), and static
targets for independent links so every query runs in `O(1)` time. -/
structure AugmentedChart (G : LinkedBarChart n) [DecidableRel G.graph.Adj] where
  /-- Precomputed prefix sums of leftward block weights `prefixSumL j p`. -/
  prefL : (j : Fin n) → ℕ → ℝ
  /-- Precomputed prefix sums of rightward block weights `prefixSumR j q`. -/
  prefR : (j : Fin n) → ℕ → ℝ
  /-- Precomputed total bar heights `barHeight j`. -/
  height : Fin n → ℝ
  /-- Precomputed maximum intermediate bar height `interHeight i j` for each edge `i < j`. -/
  interH : Fin n → Fin n → ℝ
  /-- Precomputed link classification (`true` = independent, `false` = dependent). -/
  isIndep : Fin n → Fin n → Bool
  /-- Precomputed static target `indepTarget i j` for independent links. -/
  target : Fin n → Fin n → ℝ

/-- Constant-time (`O(1)`) computation of `blockCenterL` from an augmented chart. -/
noncomputable def lookupCenterL [DecidableRel G.graph.Adj] (aug : AugmentedChart G) (j : Fin n)
    (p : Fin (G.leftNeighbors j).length) (k : ℕ) : TimeM ℕ ℝ := do
  TimeM.tick 1
  pure ((1 / 2 : ℝ) * (G.eWeight j (G.leftNeighbors j)[p.val] : ℝ) +
    (G.vWeight j : ℝ) + aug.prefL j p.val + aug.prefR j k)

/-- Constant-time (`O(1)`) computation of `blockCenterR` from an augmented chart. -/
noncomputable def lookupCenterR [DecidableRel G.graph.Adj] (aug : AugmentedChart G) (i : Fin n)
    (q : Fin (G.rightNeighbors i).length) (k : ℕ) : TimeM ℕ ℝ := do
  TimeM.tick 1
  pure ((1 / 2 : ℝ) * (G.eWeight i (G.rightNeighbors i)[q.val] : ℝ) +
    (G.vWeight i : ℝ) + aug.prefR i q.val + aug.prefL i k)

/-- Constant-time (`O(1)`) link-type lookup from an augmented chart. -/
def lookupLinkType [DecidableRel G.graph.Adj] (aug : AugmentedChart G) (i j : Fin n) :
    TimeM ℕ Bool := do
  TimeM.tick 1
  pure (aug.isIndep i j)

/-- Constant-time (`O(1)`) computation of `λ(e, k₁, k₂)` for a link `e = {i, j}` (`i < j`) from
an augmented chart. -/
noncomputable def lookupDepLambda [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (i j : Fin n) (hij : i < j) (hadj : G.graph.Adj i j) (k₁ k₂ : ℕ) : TimeM ℕ ℝ := do
  let y ← lookupCenterR G aug i (G.rightIdx i j hij hadj) k₁
  let y' ← lookupCenterL G aug j (G.leftIdx i j hij hadj) k₂
  TimeM.tick 1
  pure (linkLengthAt (aug.interH i j) y y')

/-- Constant-time (`O(1)`) computation of independent block cost `λ(l_p, k)`. -/
noncomputable def lookupIndepCostL [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (j : Fin n) (p : Fin (G.leftNeighbors j).length) (k : ℕ) : TimeM ℕ ℝ := do
  let y ← lookupCenterL G aug j p k
  TimeM.tick 1
  let i := (G.leftNeighbors j)[p.val]
  if aug.isIndep i j then pure |aug.target i j - y| else pure 0

/-- Constant-time (`O(1)`) computation of independent block cost `λ(r_q, k)`. -/
noncomputable def lookupIndepCostR [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (i : Fin n) (q : Fin (G.rightNeighbors i).length) (k : ℕ) : TimeM ℕ ℝ := do
  let y ← lookupCenterR G aug i q k
  TimeM.tick 1
  let j := (G.rightNeighbors i)[q.val]
  if aug.isIndep i j then pure |aug.target i j - y| else pure 0

/-- Correctness predicate stating that an `AugmentedChart` stores the exact semantic values. -/
def AugmentedChart.Correct [DecidableRel G.graph.Adj] (aug : AugmentedChart G) : Prop :=
  (∀ j p, aug.prefL j p = G.prefixSumL j p) ∧
  (∀ j q, aug.prefR j q = G.prefixSumR j q) ∧
  (∀ j, aug.height j = G.barHeight j) ∧
  (∀ i j (hij : i < j) (hadj : G.graph.Adj i j),
    aug.interH i j = G.interHeight i j ∧
    (aug.isIndep i j = true ↔ G.IsIndependentLink i j hij hadj) ∧
    (G.IsIndependentLink i j hij hadj → aug.target i j = G.indepTarget i j hij hadj))

/-- Unconditional `O(1)` time (`1` tick) for `lookupLinkType`. -/
lemma lookupLinkType_time [DecidableRel G.graph.Adj] (aug : AugmentedChart G) (i j : Fin n) :
    (G.lookupLinkType aug i j).time = 1 := by
  unfold lookupLinkType; rfl

/-- Unconditional `O(1)` time (`3` ticks) for `lookupDepLambda`. -/
lemma lookupDepLambda_time [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (i j : Fin n) (hij : i < j) (hadj : G.graph.Adj i j) (k₁ k₂ : ℕ) :
    (G.lookupDepLambda aug i j hij hadj k₁ k₂).time = 3 := by
  unfold lookupDepLambda lookupCenterR lookupCenterL; rfl

/-- Unconditional `O(1)` time (`2` ticks) for `lookupIndepCostL`. -/
lemma lookupIndepCostL_time [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (j : Fin n) (p : Fin (G.leftNeighbors j).length) (k : ℕ) :
    (G.lookupIndepCostL aug j p k).time = 2 := by
  simp only [lookupIndepCostL, lookupCenterL, TimeM.time_bind, TimeM.time_tick]
  split_ifs <;> simp

/-- Unconditional `O(1)` time (`2` ticks) for `lookupIndepCostR`. -/
lemma lookupIndepCostR_time [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (i : Fin n) (q : Fin (G.rightNeighbors i).length) (k : ℕ) :
    (G.lookupIndepCostR aug i q k).time = 2 := by
  simp only [lookupIndepCostR, lookupCenterR, TimeM.time_bind, TimeM.time_tick]
  split_ifs <;> simp

/-- Given a correct `AugmentedChart`, `lookupLinkType`, `lookupDepLambda`, `lookupIndepCostL`,
and `lookupIndepCostR` return exact values in `O(1)` time (`≤ 3` ticks). -/
theorem lookup_correct_and_const_time [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) :
    (∀ i j (hij : i < j) (hadj : G.graph.Adj i j),
      ((G.lookupLinkType aug i j).ret = true ↔ G.IsIndependentLink i j hij hadj) ∧
      (G.lookupLinkType aug i j).time = 1) ∧
    (∀ i j (hij : i < j) (hadj : G.graph.Adj i j) k₁ k₂,
      (G.lookupDepLambda aug i j hij hadj k₁ k₂).ret = G.depEdgeLambda i j hij hadj k₁ k₂ ∧
      (G.lookupDepLambda aug i j hij hadj k₁ k₂).time = 3) ∧
    (∀ j p k,
      (G.lookupIndepCostL aug j p k).ret = G.indepBlockCostL j p k ∧
      (G.lookupIndepCostL aug j p k).time = 2) ∧
    (∀ i q k,
      (G.lookupIndepCostR aug i q k).ret = G.indepBlockCostR i q k ∧
      (G.lookupIndepCostR aug i q k).time = 2) := by
  obtain ⟨hpL, hpR, _, hedge⟩ := hc
  refine ⟨fun i j hij hadj => ⟨(hedge i j hij hadj).2.1, rfl⟩,
    fun i j hij hadj k₁ k₂ => ?_, fun j p k => ?_, fun i q k => ?_⟩
  · refine ⟨?_, rfl⟩
    simp only [lookupDepLambda, lookupCenterR, lookupCenterL, TimeM.ret_bind,
      TimeM.ret_pure, hpL, hpR, (hedge i j hij hadj).1, G.depEdgeLambda_eq,
      G.blockCenterR_eq, G.blockCenterL_eq]
  · refine ⟨?_, by
      simp only [lookupIndepCostL, lookupCenterL, TimeM.time_bind, TimeM.time_tick]
      split_ifs <;> simp⟩
    simp only [lookupIndepCostL, lookupCenterL, TimeM.ret_bind, TimeM.ret_pure, hpL, hpR]
    set i := (G.leftNeighbors j)[p.val]
    have hmem : i ∈ G.leftNeighbors j := List.getElem_mem p.isLt
    have hij : i < j ∧ G.graph.Adj i j := (G.mem_leftNeighbors).1 hmem
    rw [G.indepBlockCostL_eq j p k]
    by_cases hind : G.IsIndependentLink i j hij.1 hij.2
    · have hbi : aug.isIndep i j = true := (hedge i j hij.1 hij.2).2.1.2 hind
      rw [ite_eq_left hbi, TimeM.ret_pure, propIte_pos hind, (hedge i j hij.1 hij.2).2.2 hind,
        G.blockCenterL_eq]
    · have hbi : aug.isIndep i j ≠ true := fun h => hind ((hedge i j hij.1 hij.2).2.1.1 h)
      rw [ite_eq_right hbi, TimeM.ret_pure, propIte_neg hind]
  · refine ⟨?_, by
      simp only [lookupIndepCostR, lookupCenterR, TimeM.time_bind, TimeM.time_tick]
      split_ifs <;> simp⟩
    simp only [lookupIndepCostR, lookupCenterR, TimeM.ret_bind, TimeM.ret_pure, hpL, hpR]
    set j := (G.rightNeighbors i)[q.val]
    have hmem : j ∈ G.rightNeighbors i := List.getElem_mem q.isLt
    have hij : i < j ∧ G.graph.Adj i j := (G.mem_rightNeighbors).1 hmem
    rw [G.indepBlockCostR_eq i q k]
    by_cases hind : G.IsIndependentLink i j hij.1 hij.2
    · have hbi : aug.isIndep i j = true := (hedge i j hij.1 hij.2).2.1.2 hind
      rw [ite_eq_left hbi, TimeM.ret_pure, propIte_pos hind, (hedge i j hij.1 hij.2).2.2 hind,
        G.blockCenterR_eq]
    · have hbi : aug.isIndep i j ≠ true := fun h => hind ((hedge i j hij.1 hij.2).2.1.1 h)
      rw [ite_eq_right hbi, TimeM.ret_pure, propIte_neg hind]

/-! ### 4. Quadratic Sweep and Segment-Tree Augmentation Algorithms -/

private noncomputable def classifyFromH [DecidableRel G.graph.Adj] (i j : Fin n)
    (hij : i < j) (hadj : G.graph.Adj i j) (H : ℝ) : Bool × ℝ :=
  let b := G.rightIdx i j hij hadj
  let b' := G.leftIdx i j hij hadj
  if i.val + 1 < j.val ∧ (G.hiR i b ≤ H ∨ G.hiL j b' ≤ H) then
    (true, H)
  else if G.hiL j b' ≤ G.loR i b then
    (true, G.loR i b)
  else if G.hiR i b ≤ G.loL j b' then
    (true, G.loL j b')
  else if G.hiR i b = G.loR i b then
    (true, G.hiR i b)
  else if G.hiL j b' = G.loL j b' then
    (true, G.hiL j b')
  else
    (false, 0)

private lemma classifyFromH_correct [DecidableRel G.graph.Adj] (i j : Fin n)
    (hij : i < j) (hadj : G.graph.Adj i j) :
    ((G.classifyFromH i j hij hadj (G.interHeight i j)).1 = true ↔
      G.IsIndependentLink i j hij hadj) ∧
    (G.IsIndependentLink i j hij hadj →
      (G.classifyFromH i j hij hadj (G.interHeight i j)).2 = G.indepTarget i j hij hadj) := by
  set b := G.rightIdx i j hij hadj
  set b' := G.leftIdx i j hij hadj
  have hc1_iff :
      (i.val + 1 < j.val ∧ (G.hiR i b ≤ G.interHeight i j ∨ G.hiL j b' ≤ G.interHeight i j)) ↔
      (∃ x : Fin n, i < x ∧ x < j ∧ (G.hiR i b ≤ G.barHeight x ∨ G.hiL j b' ≤ G.barHeight x)) := by
    constructor
    · rintro ⟨hlt2, hge⟩
      have hex : ∃ x : Fin n, i < x ∧ x < j := ⟨⟨i.val + 1, lt_trans hlt2 j.isLt⟩,
        Nat.lt_succ_self i.val, hlt2⟩
      obtain ⟨x, hix, hxj, hxe⟩ := G.exists_barHeight_eq_interHeight hex
      exact ⟨x, hix, hxj, hxe.symm ▸ hge⟩
    · rintro ⟨x, hix, hxj, hge⟩
      have hlt2 : i.val + 1 < j.val := by
        have h1 : i.val < x.val := hix
        have h2 : x.val < j.val := hxj
        omega
      have hxH : G.barHeight x ≤ G.interHeight i j := G.barHeight_le_interHeight hix hxj
      exact ⟨hlt2, hge.imp (fun h => h.trans hxH) (fun h => h.trans hxH)⟩
  rw [G.isIndependentLink_iff, G.indepTarget_eq]
  unfold classifyFromH
  dsimp only
  by_cases h1 :
      i.val + 1 < j.val ∧ (G.hiR i b ≤ G.interHeight i j ∨ G.hiL j b' ≤ G.interHeight i j)
  · have h1' := hc1_iff.1 h1
    rw [ite_eq_left h1, propIte_pos h1']
    exact ⟨⟨fun _ => Or.inl h1', fun _ => rfl⟩, fun _ => rfl⟩
  · have h1' : ¬ ∃ x : Fin n, i < x ∧ x < j ∧
        (G.hiR i b ≤ G.barHeight x ∨ G.hiL j b' ≤ G.barHeight x) := fun h => h1 (hc1_iff.2 h)
    rw [ite_eq_right h1, propIte_neg h1']
    by_cases h2a : G.hiL j b' ≤ G.loR i b
    · rw [ite_eq_left h2a, propIte_pos h2a]
      exact ⟨⟨fun _ => Or.inr (Or.inl (Or.inl h2a)), fun _ => rfl⟩, fun _ => rfl⟩
    · rw [ite_eq_right h2a, propIte_neg h2a]
      by_cases h2b : G.hiR i b ≤ G.loL j b'
      · rw [ite_eq_left h2b, propIte_pos h2b]
        exact ⟨⟨fun _ => Or.inr (Or.inl (Or.inr h2b)), fun _ => rfl⟩, fun _ => rfl⟩
      · rw [ite_eq_right h2b, propIte_neg h2b]
        by_cases h3a : G.hiR i b = G.loR i b
        · rw [ite_eq_left h3a, propIte_pos h3a]
          exact ⟨⟨fun _ => Or.inr (Or.inr (Or.inl h3a)), fun _ => rfl⟩, fun _ => rfl⟩
        · rw [ite_eq_right h3a, propIte_neg h3a]
          by_cases h3b : G.hiL j b' = G.loL j b'
          · rw [ite_eq_left h3b]
            exact ⟨⟨fun _ => Or.inr (Or.inr (Or.inr h3b)), fun _ => rfl⟩, fun _ => rfl⟩
          · rw [ite_eq_right h3b]
            refine ⟨⟨fun h => (Bool.false_ne_true h).elim, fun hind => ?_⟩, fun hind => ?_⟩
            all_goals
              rcases hind with h | (h | h) | (h | h)
              · exact (h1' h).elim
              · exact (h2a h).elim
              · exact (h2b h).elim
              · exact (h3a h).elim
              · exact (h3b h).elim

private noncomputable def sweepInterHeight [DecidableRel G.graph.Adj] (i : Fin n) :
    (k : ℕ) → k ≤ n → TimeM ℕ (ℝ × (Fin n → ℝ))
  | 0, _ => pure (0, fun _ => 0)
  | k + 1, hk => do
    let (curMax, tbl) ← sweepInterHeight i k (Nat.le_of_succ_le hk)
    TimeM.tick 1
    let x : Fin n := ⟨k, hk⟩
    if i < x then
      pure (max curMax (G.barHeight x), fun j => if j = x then curMax else tbl j)
    else
      pure (curMax, tbl)

private lemma sweepInterHeight_time [DecidableRel G.graph.Adj] (i : Fin n) (k : ℕ) (hk : k ≤ n) :
    (G.sweepInterHeight i k hk).time = k := by
  induction k with
  | zero => simp [sweepInterHeight]
  | succ k ih =>
    simp only [sweepInterHeight, TimeM.time_bind, TimeM.time_tick, ih (Nat.le_of_succ_le hk)]
    split_ifs <;> simp

private lemma sweepInterHeight_ret [DecidableRel G.graph.Adj] (i : Fin n) (k : ℕ) (hk : k ≤ n) :
    (G.sweepInterHeight i k hk).ret.1 =
      (Finset.univ.filter fun x : Fin n => i < x ∧ x.val < k).fold max 0 G.barHeight ∧
    ∀ j : Fin n, i < j → j.val < k →
      (G.sweepInterHeight i k hk).ret.2 j = G.interHeight i j := by
  induction k with
  | zero =>
    refine ⟨?_, fun j _ hj => (Nat.not_lt_zero _ hj).elim⟩
    simp [sweepInterHeight]
  | succ k ih =>
    obtain ⟨ihMax, ihTbl⟩ := ih (Nat.le_of_succ_le hk)
    simp only [sweepInterHeight, TimeM.ret_bind]
    let x : Fin n := ⟨k, hk⟩
    by_cases hix : i < x
    · rw [ite_eq_left hix, TimeM.ret_pure]
      constructor
      · have hfilt : (Finset.univ.filter fun y : Fin n => i < y ∧ y.val < k + 1) =
            insert x (Finset.univ.filter fun y : Fin n => i < y ∧ y.val < k) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, x]
          constructor
          · intro ⟨hiy, hyk⟩
            by_cases hy : y.val = k
            · exact Or.inl hy
            · exact Or.inr ⟨hiy, by omega⟩
          · rintro (hy | ⟨hiy, hyk⟩)
            · have hyx : y = x := Fin.ext hy
              exact ⟨hyx ▸ hix, by omega⟩
            · exact ⟨hiy, Nat.lt_succ_of_lt hyk⟩
        have hnot : x ∉ Finset.univ.filter fun y : Fin n => i < y ∧ y.val < k := by
          simp [x]
        rw [hfilt, Finset.fold_insert hnot, ← ihMax, max_comm]
      · intro j hij hjk
        dsimp only
        by_cases hjx : j = x
        · subst hjx
          rw [ite_eq_left rfl, ihMax, G.interHeight_eq_fold]
          congr 1
        · rw [ite_eq_right hjx]
          have hjk' : j.val < k := by
            have : j.val ≠ k := fun h => hjx (Fin.ext h)
            omega
          exact ihTbl j hij hjk'
    · rw [ite_eq_right hix, TimeM.ret_pure]
      have hki : k ≤ i.val := Nat.le_of_not_lt hix
      constructor
      · rw [ihMax]
        congr 1
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hiy, hyk⟩
          exact ⟨hiy, Nat.lt_succ_of_lt hyk⟩
        · intro ⟨hiy, hyk⟩
          have hiy' : i.val < y.val := hiy
          exact ⟨hiy, by omega⟩
      · intro j hij hjk
        have hij' : i.val < j.val := hij
        exact ihTbl j hij (by omega)

/-- Method A (quadratic sweep): augments bars and links in `O(n^2)` time. -/
noncomputable def augmentQuadratic [DecidableRel G.graph.Adj] : TimeM ℕ (AugmentedChart G) := do
  TimeM.tick (n + 2 * G.numEdges)
  let rec sweepAll : (k : ℕ) → k ≤ n → TimeM ℕ (Fin n → Fin n → ℝ)
    | 0, _ => pure (fun _ _ => 0)
    | k + 1, hk => do
      let prev ← sweepAll k (Nat.le_of_succ_le hk)
      let row ← G.sweepInterHeight ⟨k, hk⟩ n le_rfl
      pure fun i j => if i = ⟨k, hk⟩ then row.2 j else prev i j
  let interH ← sweepAll n le_rfl
  TimeM.tick G.numEdges
  pure
    { prefL := G.prefixSumL
      prefR := G.prefixSumR
      height := G.barHeight
      interH := interH
      isIndep := fun i j =>
        if h : i < j ∧ G.graph.Adj i j then (G.classifyFromH i j h.1 h.2 (interH i j)).1
        else false
      target := fun i j =>
        if h : i < j ∧ G.graph.Adj i j then (G.classifyFromH i j h.1 h.2 (interH i j)).2
        else 0 }

private lemma augmentQuadratic_sweepAll_time [DecidableRel G.graph.Adj] (k : ℕ) (hk : k ≤ n) :
    (augmentQuadratic.sweepAll G k hk).time = k * n := by
  induction k with
  | zero => simp [augmentQuadratic.sweepAll]
  | succ k ih =>
    simp only [augmentQuadratic.sweepAll, TimeM.time_bind, TimeM.time_pure, add_zero,
      ih (Nat.le_of_succ_le hk), sweepInterHeight_time]
    ring

private lemma augmentQuadratic_sweepAll_ret [DecidableRel G.graph.Adj] (k : ℕ) (hk : k ≤ n)
    (i j : Fin n) (hi : i.val < k) (hij : i < j) :
    (augmentQuadratic.sweepAll G k hk).ret i j = G.interHeight i j := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [augmentQuadratic.sweepAll, TimeM.ret_bind, TimeM.ret_pure]
    by_cases hik : i = ⟨k, hk⟩
    · subst hik
      rw [ite_eq_left rfl]
      exact (G.sweepInterHeight_ret ⟨k, hk⟩ n le_rfl).2 j hij j.isLt
    · rw [ite_eq_right hik]
      have hi' : i.val < k := by
        have : i.val ≠ k := fun h => hik (Fin.ext h)
        omega
      exact ih (Nat.le_of_succ_le hk) hi'

lemma augmentQuadratic_correct [DecidableRel G.graph.Adj] :
    G.augmentQuadratic.ret.Correct := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun i j hij hadj => ?_⟩
  have hH : G.augmentQuadratic.ret.interH i j = G.interHeight i j := by
    simp only [augmentQuadratic, TimeM.ret_bind, TimeM.ret_pure]
    exact augmentQuadratic_sweepAll_ret G n le_rfl i j i.isLt hij
  have hcls := G.classifyFromH_correct i j hij hadj
  refine ⟨hH, ?_, ?_⟩
  · simp only [augmentQuadratic, TimeM.ret_bind, TimeM.ret_pure] at hH ⊢
    rw [dite_eq_left ⟨hij, hadj⟩, hH]
    exact hcls.1
  · intro hind
    simp only [augmentQuadratic, TimeM.ret_bind, TimeM.ret_pure] at hH ⊢
    rw [dite_eq_left ⟨hij, hadj⟩, hH]
    exact hcls.2 hind

lemma augmentQuadratic_time_le [DecidableRel G.graph.Adj] (hn : 1 ≤ n) :
    G.augmentQuadratic.time ≤ 5 * n ^ 2 := by
  simp only [augmentQuadratic, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
    augmentQuadratic_sweepAll_time]
  have hm_le : G.numEdges ≤ n ^ 2 := by
    rw [G.numEdges_eq_card_edgeFinset, ← G.card_directedEdges]
    calc
      G.directedEdges.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
        Finset.card_le_univ _
      _ = n ^ 2 := by simp [sq]
  have hn_le : n ≤ n ^ 2 := by nlinarith
  nlinarith

private noncomputable def barHeightNat [DecidableRel G.graph.Adj] (k : ℕ) : ℝ :=
  if hk : k < n then G.barHeight ⟨k, hk⟩ else 0

/-- Method B (binary range-maximum segment tree): augments bars and links in
`O(n + m log n)` time. -/
noncomputable def augmentSegTree [DecidableRel G.graph.Adj] : TimeM ℕ (AugmentedChart G) := do
  TimeM.tick (n + 2 * G.numEdges)
  let seg ← MaxSegTree.build G.barHeightNat 0 n
  let edges := G.directedEdges.toList
  let rec queryEdges : List (Fin n × Fin n) → (Fin n → Fin n → ℝ) → TimeM ℕ (Fin n → Fin n → ℝ)
    | [], acc => pure acc
    | (i, j) :: rest, acc => do
      let h ← MaxSegTree.query (i.val + 1) j.val seg
      TimeM.tick 1
      queryEdges rest (fun a b => if a = i ∧ b = j then h else acc a b)
  let interH ← queryEdges edges (fun _ _ => 0)
  pure
    { prefL := G.prefixSumL
      prefR := G.prefixSumR
      height := G.barHeight
      interH := interH
      isIndep := fun i j =>
        if h : i < j ∧ G.graph.Adj i j then (G.classifyFromH i j h.1 h.2 (interH i j)).1
        else false
      target := fun i j =>
        if h : i < j ∧ G.graph.Adj i j then (G.classifyFromH i j h.1 h.2 (interH i j)).2
        else 0 }

private lemma augmentSegTree_queryEdges_time (seg : MaxSegTree) {f : ℕ → ℝ} {hi : ℕ}
    (hv : MaxSegTree.Valid f 0 hi seg) (l : List (Fin n × Fin n)) (acc : Fin n → Fin n → ℝ) :
    (augmentSegTree.queryEdges seg l acc).time ≤ l.length * (4 * seg.depth + 1) := by
  induction l generalizing acc with
  | nil => simp [augmentSegTree.queryEdges]
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    simp only [augmentSegTree.queryEdges, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have hq := MaxSegTree.query_time_le hv (i.val + 1) j.val
    have hr := ih (fun a b => if a = i ∧ b = j then (MaxSegTree.query (i.val + 1) j.val seg).ret
      else acc a b)
    nlinarith

private lemma augmentSegTree_queryEdges_ret (seg : MaxSegTree) (l : List (Fin n × Fin n))
    (acc : Fin n → Fin n → ℝ) (i j : Fin n) (hmem : (i, j) ∈ l) :
    (augmentSegTree.queryEdges seg l acc).ret i j =
      (MaxSegTree.query (i.val + 1) j.val seg).ret := by
  induction l generalizing acc with
  | nil => simp at hmem
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [augmentSegTree.queryEdges, TimeM.ret_bind]
    by_cases hrest : (i, j) ∈ rest
    · exact ih _ hrest
    · have heq : (i, j) = (a, b) := by
        rcases List.mem_cons.1 hmem with h | h
        · exact h
        · exact (hrest h).elim
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      clear hmem
      have hpres : ∀ (l' : List (Fin n × Fin n)) (acc' : Fin n → Fin n → ℝ),
          (i, j) ∉ l' → (augmentSegTree.queryEdges seg l' acc').ret i j = acc' i j := by
        intro l' acc' hnot
        induction l' generalizing acc' with
        | nil => rfl
        | cons q qs ih' =>
          rcases q with ⟨c, d⟩
          simp only [augmentSegTree.queryEdges, TimeM.ret_bind]
          have hne : ¬ (i = c ∧ j = d) := by
            rintro ⟨rfl, rfl⟩
            exact hnot List.mem_cons_self
          have hqs : (i, j) ∉ qs := fun h => hnot (List.mem_cons_of_mem _ h)
          rw [ih' _ hqs, ite_eq_right hne]
      rw [hpres rest _ hrest, ite_eq_left ⟨rfl, rfl⟩]

lemma augmentSegTree_correct [DecidableRel G.graph.Adj] (hn : 1 ≤ n) :
    G.augmentSegTree.ret.Correct := by
  have hbarH_nn : ∀ k, 0 ≤ G.barHeightNat k := by
    intro k
    unfold barHeightNat
    split_ifs with hk
    · exact G.barHeight_nonneg ⟨k, hk⟩
    · exact le_rfl
  have hv : MaxSegTree.Valid G.barHeightNat 0 n (MaxSegTree.build G.barHeightNat 0 n).ret := by
    simpa using MaxSegTree.build_valid G.barHeightNat 0 n hn
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun i j hij hadj => ?_⟩
  have hmem : (i, j) ∈ G.directedEdges.toList :=
    Finset.mem_toList.2 (G.mem_directedEdges.2 ⟨hij, hadj⟩)
  have hH : G.augmentSegTree.ret.interH i j = G.interHeight i j := by
    simp only [augmentSegTree, TimeM.ret_bind, TimeM.ret_pure]
    rw [augmentSegTree_queryEdges_ret _ _ _ i j hmem]
    rw [MaxSegTree.query_ret_eq_fold hbarH_nn hv (i.val + 1) j.val]
    have hmax : max (i.val + 1) 0 = i.val + 1 := Nat.max_zero _
    have hmin : min j.val n = j.val := Nat.min_eq_left (Nat.le_of_lt j.isLt)
    rw [hmax, hmin, G.interHeight_eq_fold]
    apply le_antisymm
    · rw [Finset.fold_max_le]
      refine ⟨(Finset.le_fold_max 0).2 (Or.inl le_rfl), fun k hk => ?_⟩
      simp only [Finset.mem_Ico] at hk
      have hkn : k < n := lt_trans hk.2 j.isLt
      unfold barHeightNat
      rw [dite_eq_left hkn]
      exact (Finset.le_fold_max _).2 (Or.inr ⟨⟨k, hkn⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by exact hk.1, by exact hk.2⟩, le_rfl⟩)
    · rw [Finset.fold_max_le]
      refine ⟨(Finset.le_fold_max 0).2 (Or.inl le_rfl), fun x hx => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine (Finset.le_fold_max _).2 (Or.inr ⟨x.val, Finset.mem_Ico.2 ⟨hx.1, hx.2⟩, ?_⟩)
      unfold barHeightNat
      rw [dite_eq_left x.isLt]
  have hcls := G.classifyFromH_correct i j hij hadj
  refine ⟨hH, ?_, ?_⟩
  · simp only [augmentSegTree, TimeM.ret_bind, TimeM.ret_pure] at hH ⊢
    rw [dite_eq_left ⟨hij, hadj⟩, hH]
    exact hcls.1
  · intro hind
    simp only [augmentSegTree, TimeM.ret_bind, TimeM.ret_pure] at hH ⊢
    rw [dite_eq_left ⟨hij, hadj⟩, hH]
    exact hcls.2 hind

lemma augmentSegTree_time_le [DecidableRel G.graph.Adj] (hn : 1 ≤ n) :
    G.augmentSegTree.time ≤ 7 * (n + G.numEdges * (Nat.clog 2 n + 1)) := by
  have hv : MaxSegTree.Valid G.barHeightNat 0 n (MaxSegTree.build G.barHeightNat 0 n).ret := by
    simpa using MaxSegTree.build_valid G.barHeightNat 0 n hn
  simp only [augmentSegTree, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  have hbuild := MaxSegTree.build_time_le G.barHeightNat 0 n
  have hdepth := MaxSegTree.two_pow_depth_build_le G.barHeightNat 0 n hn
  have hq := augmentSegTree_queryEdges_time (MaxSegTree.build G.barHeightNat 0 n).ret hv
    G.directedEdges.toList (fun _ _ => 0)
  have hlen : G.directedEdges.toList.length = G.numEdges := by
    rw [Finset.length_toList, G.card_directedEdges, G.numEdges_eq_card_edgeFinset]
  rw [hlen] at hq
  have hmul : G.numEdges * (4 * (MaxSegTree.build G.barHeightNat 0 n).ret.depth + 1) ≤
      G.numEdges * (4 * (Nat.clog 2 n + 1) + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- **Lemma 2 (`\label{lem:computationLinkTypes}`, Part 2)**: Augment all bars and links in
`O(min(n^2, n + m log n))` time by selecting the faster of the quadratic sweep and the
segment-tree algorithm. -/
noncomputable def augmentChart [DecidableRel G.graph.Adj] : TimeM ℕ (AugmentedChart G) :=
  if n ^ 2 ≤ n + G.numEdges * (Nat.clog 2 n + 1) then
    G.augmentQuadratic
  else
    G.augmentSegTree

/-- Exactness of `augmentChart`. -/
theorem augmentChart_correct [DecidableRel G.graph.Adj] (hn : 1 ≤ n) :
    G.augmentChart.ret.Correct := by
  unfold augmentChart
  split_ifs
  · exact G.augmentQuadratic_correct
  · exact G.augmentSegTree_correct hn

/-- Running time of `augmentChart`: `O(min(n^2, n + m log n))` (constant `7`). -/
theorem augmentChart_time_le [DecidableRel G.graph.Adj] (hn : 1 ≤ n) :
    G.augmentChart.time ≤ 7 * min (n ^ 2) (n + G.numEdges * (Nat.clog 2 n + 1)) := by
  unfold augmentChart
  split_ifs with h
  · rw [min_eq_left h]
    exact (G.augmentQuadratic_time_le hn).trans (by nlinarith)
  · rw [min_eq_right (le_of_not_ge h)]
    exact G.augmentSegTree_time_le hn

end LinkedBarChart

end Papers.arxiv_2511_16812
