module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avi Kadria, Liam Roditty, Aaron Sidford,
   Virginia Vassilevska Williams, Uri Zwick, "Improved girth approximation in weighted
   undirected graphs", arXiv:2507.13869, https://arxiv.org/abs/2507.13869. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.WithBot

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Priority-Search Segment Trees and Timed Merge Sort (`arXiv:2507.13869`)

Implements the binary min-segment tree from Section 3.1 (`sub-next`, `main.tex:459-487`) and
timed top-down merge sort inside `Cslib.Algorithms.Lean.TimeM ℕ`, proving exact functional
correctness and logarithmic/linearithmic time bounds.

## Main definitions

- `logBound`: positive logarithmic factor `Nat.clog 2 (n + 2) ≥ 1`.
- `MinSegTree`: binary tree over sorted leaves storing subtree minimum shifted weight.
- `buildMinSegTree`, `findNextBelow`: `O(d)` construction and `O(log d)` sequential
  threshold-filtered extraction (`Next(u, v)`).
- `mergeSortTimed`: `O(d log d)` merge sort in `TimeM ℕ`.

## Main results

- `buildMinSegTree_valid`, `buildMinSegTree_time_le`, `buildMinSegTree_height_le`.
- `findNextBelow_spec`, `findNextBelow_time_le`: exactness and `O(log d)` query time.
- `mergeSortTimed_correct`, `mergeSortTimed_time_le`: exactness and `O(d log d)` sorting time.
-/

public section

namespace Papers.arxiv_2507_13869

open Cslib.Algorithms.Lean

universe u

/-- Positive logarithmic factor `⌈log₂(n + 2)⌉ ≥ 1`. -/
def logBound (n : ℕ) : ℕ :=
  Nat.clog 2 (n + 2)

theorem one_le_logBound (n : ℕ) : 1 ≤ logBound n := by
  unfold logBound
  exact Nat.clog_pos (by omega) (by omega)

theorem logBound_mono {a b : ℕ} (h : a ≤ b) : logBound a ≤ logBound b :=
  Nat.clog_mono_right 2 (by omega)

theorem clog_le_logBound {d n : ℕ} (h : d ≤ n + 2) : Nat.clog 2 d ≤ logBound n :=
  Nat.clog_mono_right 2 h

section MinSegTreeSection

/-- Binary tree storing items at leaves and the minimum shifted length `y ∈ WithBot ℝ` of each
subtree at internal nodes (Section 3.1, `main.tex:478-480`). -/
inductive MinSegTree (α : Type u) : Type u where
  /-- Empty tree. -/
  | empty : MinSegTree α
  /-- Single leaf carrying an item and its shifted length `y`. -/
  | leaf (item : α) (y : WithBot ℝ) : MinSegTree α
  /-- Internal node caching the subtree minimum `minY` and leaf count `size`. -/
  | node (minY : WithTop (WithBot ℝ)) (size : ℕ)
      (left right : MinSegTree α) : MinSegTree α

namespace MinSegTree

variable {α : Type u}

/-- Cached minimum `y`-value in the tree (`⊤` if empty). -/
def minVal : MinSegTree α → WithTop (WithBot ℝ)
  | .empty => ⊤
  | .leaf _ y => (y : WithTop (WithBot ℝ))
  | .node m _ _ _ => m

/-- Number of leaves stored in the tree. -/
def leafCount : MinSegTree α → ℕ
  | .empty => 0
  | .leaf _ _ => 1
  | .node _ s _ _ => s

/-- Height of the binary tree. -/
def height : MinSegTree α → ℕ
  | .empty => 0
  | .leaf _ _ => 0
  | .node _ _ l r => max l.height r.height + 1

/-- In-order list of `(item, y)` pairs stored at the leaves. -/
def toList : MinSegTree α → List (α × WithBot ℝ)
  | .empty => []
  | .leaf a y => [(a, y)]
  | .node _ _ l r => l.toList ++ r.toList

/-- Structural invariant: cached `minY` and `size` match the subtrees. -/
def Valid : MinSegTree α → Prop
  | .empty => True
  | .leaf _ _ => True
  | .node m s l r =>
      l.Valid ∧ r.Valid ∧ m = min l.minVal r.minVal ∧ s = l.leafCount + r.leafCount

theorem Valid.leafCount_eq_length {t : MinSegTree α} (hv : t.Valid) :
    t.leafCount = t.toList.length := by
  induction t with
  | empty => rfl
  | leaf _ _ => rfl
  | node _ s l r ihl ihr =>
    rcases hv with ⟨hvl, hvr, _, hs⟩
    change s = (l.toList ++ r.toList).length
    rw [hs, List.length_append, ihl hvl, ihr hvr]

theorem Valid.minVal_le_of_mem {t : MinSegTree α} (hv : t.Valid) {p : α × WithBot ℝ}
    (hp : p ∈ t.toList) : t.minVal ≤ (p.2 : WithTop (WithBot ℝ)) := by
  induction t with
  | empty => simp [toList] at hp
  | leaf a y =>
    simp only [toList, List.mem_singleton] at hp
    rw [hp]
    exact le_rfl
  | node m _ l r ihl ihr =>
    rcases hv with ⟨hvl, hvr, hm, _⟩
    simp only [toList, List.mem_append] at hp
    rw [minVal, hm]
    rcases hp with hl | hr
    · exact (min_le_left _ _).trans (ihl hvl hl)
    · exact (min_le_right _ _).trans (ihr hvr hr)

theorem Valid.exists_mem_lt_of_minVal_lt {t : MinSegTree α} (hv : t.Valid) {b : WithBot ℝ}
    (hlt : t.minVal < (b : WithTop (WithBot ℝ))) :
    ∃ p ∈ t.toList, p.2 < b := by
  induction t with
  | empty =>
    simp [minVal] at hlt
  | leaf a y =>
    refine ⟨(a, y), by simp [toList], WithTop.coe_lt_coe.mp hlt⟩
  | node m _ l r ihl ihr =>
    rcases hv with ⟨hvl, hvr, hm, _⟩
    rw [minVal, hm, min_lt_iff] at hlt
    rcases hlt with hl | hr
    · obtain ⟨p, hp, hpy⟩ := ihl hvl hl
      exact ⟨p, by simp [toList, hp], hpy⟩
    · obtain ⟨p, hp, hpy⟩ := ihr hvr hr
      exact ⟨p, by simp [toList, hp], hpy⟩

end MinSegTree

/-- Build a balanced `MinSegTree` from a list of `(item, shiftedLength)` pairs in `O(d)` time. -/
noncomputable def buildMinSegTree {α : Type u} (xs : List (α × WithBot ℝ)) :
    TimeM ℕ (MinSegTree α) :=
  match xs with
  | [] => TimeM.tick 1 >>= fun _ ↦ pure .empty
  | [p] => TimeM.tick 1 >>= fun _ ↦ pure (.leaf p.1 p.2)
  | a :: b :: rest =>
    let mid := (a :: b :: rest).length / 2
    have hlt1 : ((a :: b :: rest).take mid).length < (a :: b :: rest).length := by
      simp [mid]; omega
    have hlt2 : ((a :: b :: rest).drop mid).length < (a :: b :: rest).length := by
      simp [mid]
    do
      let l ← buildMinSegTree ((a :: b :: rest).take mid)
      let r ← buildMinSegTree ((a :: b :: rest).drop mid)
      TimeM.tick 1
      pure (.node (min l.minVal r.minVal) (l.leafCount + r.leafCount) l r)
termination_by xs.length

theorem buildMinSegTree_valid {α : Type u} (xs : List (α × WithBot ℝ)) :
    (buildMinSegTree xs).ret.Valid ∧ (buildMinSegTree xs).ret.toList = xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    match xs with
    | [] =>
      unfold buildMinSegTree
      simp [MinSegTree.Valid, MinSegTree.toList]
    | [p] =>
      unfold buildMinSegTree
      simp [MinSegTree.Valid, MinSegTree.toList]
    | a :: b :: rest =>
      unfold buildMinSegTree
      dsimp only
      set mid := (a :: b :: rest).length / 2
      have h1_lt : ((a :: b :: rest).take mid).length < n := by
        rw [← hn]; simp [mid]; omega
      have h2_lt : ((a :: b :: rest).drop mid).length < n := by
        rw [← hn]; simp [mid]
      obtain ⟨hvl, htol⟩ := ih _ h1_lt _ rfl
      obtain ⟨hvr, htor⟩ := ih _ h2_lt _ rfl
      simp only [TimeM.ret_bind, TimeM.ret_pure, MinSegTree.Valid, MinSegTree.toList,
        htol, htor, List.take_append_drop, and_true]
      exact ⟨hvl, hvr⟩

private lemma buildMinSegTree_time_nonempty {α : Type u} (xs : List (α × WithBot ℝ))
    (hne : xs ≠ []) : (buildMinSegTree xs).time ≤ 2 * xs.length - 1 := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    subst hn
    match xs with
    | [] => exact absurd rfl hne
    | [p] =>
      unfold buildMinSegTree; simp
    | a :: b :: rest =>
      unfold buildMinSegTree
      dsimp only
      set mid := (a :: b :: rest).length / 2
      have h1_lt : ((a :: b :: rest).take mid).length < (a :: b :: rest).length := by
        simp [mid]; omega
      have h2_lt : ((a :: b :: rest).drop mid).length < (a :: b :: rest).length := by
        simp [mid]
      have h1_ne : (a :: b :: rest).take mid ≠ [] := by
        intro h; have := congrArg List.length h; simp [mid] at this; omega
      have h2_ne : (a :: b :: rest).drop mid ≠ [] := by
        intro h; have := congrArg List.length h; simp [mid] at this; omega
      have ht1 := ih _ h1_lt _ h1_ne rfl
      have ht2 := ih _ h2_lt _ h2_ne rfl
      have hsum : ((a :: b :: rest).take mid).length + ((a :: b :: rest).drop mid).length =
          (a :: b :: rest).length := by
        rw [← List.length_append, List.take_append_drop]
      have h1_pos : 1 ≤ ((a :: b :: rest).take mid).length := by simp [mid]; omega
      have h2_pos : 1 ≤ ((a :: b :: rest).drop mid).length := by simp [mid]; omega
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      omega

/-- `buildMinSegTree` runs in linear time `≤ 2 * d + 1`. -/
theorem buildMinSegTree_time_le {α : Type u} (xs : List (α × WithBot ℝ)) :
    (buildMinSegTree xs).time ≤ 2 * xs.length + 1 := by
  cases xs with
  | nil => unfold buildMinSegTree; simp
  | cons x xs' =>
    have h := buildMinSegTree_time_nonempty (x :: xs') (List.cons_ne_nil _ _)
    omega

/-- Height of a tree built by `buildMinSegTree` is at most `Nat.clog 2 xs.length`. -/
theorem buildMinSegTree_height_le {α : Type u} (xs : List (α × WithBot ℝ)) :
    (buildMinSegTree xs).ret.height ≤ Nat.clog 2 xs.length := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    subst hn
    match xs with
    | [] =>
      unfold buildMinSegTree; simp [MinSegTree.height]
    | [p] =>
      unfold buildMinSegTree; simp [MinSegTree.height]
    | a :: b :: rest =>
      unfold buildMinSegTree
      dsimp only
      set L := (a :: b :: rest).length
      set mid := L / 2
      have hL2 : 2 ≤ L := by simp [L]
      have h1_lt : ((a :: b :: rest).take mid).length < L := by
        simp [mid, L]; omega
      have h2_lt : ((a :: b :: rest).drop mid).length < L := by
        simp [mid, L]
      have hh1 := ih _ h1_lt _ rfl
      have hh2 := ih _ h2_lt _ rfl
      simp only [TimeM.ret_bind, TimeM.ret_pure, MinSegTree.height]
      have hlen1 : ((a :: b :: rest).take mid).length ≤ (L + 1) / 2 := by
        simp [mid, L]; omega
      have hlen2 : ((a :: b :: rest).drop mid).length ≤ (L + 1) / 2 := by
        simp [mid, L]; omega
      have hclog_step : Nat.clog 2 ((L + 1) / 2) + 1 = Nat.clog 2 L := by
        have hstep := Nat.clog_of_one_lt (b := 2) (n := L) (by omega) (by omega)
        rw [hstep]
        have hdiv : (L + 2 - 1) / 2 = (L + 1) / 2 := by omega
        rw [hdiv]
      have h1' : Nat.clog 2 ((a :: b :: rest).take mid).length ≤ Nat.clog 2 ((L + 1) / 2) :=
        Nat.clog_mono_right 2 hlen1
      have h2' : Nat.clog 2 ((a :: b :: rest).drop mid).length ≤ Nat.clog 2 ((L + 1) / 2) :=
        Nat.clog_mono_right 2 hlen2
      omega

/-- Find the leftmost leaf at index `j ≥ idx` with shifted length `y < y₀`, searching a subtree
whose leaves occupy global indices `[offset, offset + t.leafCount)`. -/
noncomputable def findNextBelow {α : Type u} (t : MinSegTree α) (y₀ : ℝ)
    (offset idx : ℕ) : TimeM ℕ (Option (ℕ × α)) :=
  let _ := Classical.dec (t.minVal < ((y₀ : WithBot ℝ) : WithTop (WithBot ℝ)))
  do
    TimeM.tick 1
    if t.minVal < ((y₀ : WithBot ℝ) : WithTop (WithBot ℝ)) then
      if offset + t.leafCount ≤ idx then
        pure none
      else
        match t with
        | .empty => pure none
        | .leaf a _ => pure (some (offset, a))
        | .node _ _ l r =>
          if idx < offset + l.leafCount then
            let res ← findNextBelow l y₀ offset idx
            match res with
            | some ans => pure (some ans)
            | none => findNextBelow r y₀ (offset + l.leafCount) idx
          else
            findNextBelow r y₀ (offset + l.leafCount) idx
    else
      pure none

private lemma findNextBelow_spec_aux {α : Type u} {t : MinSegTree α} (hv : t.Valid)
    (y₀ : ℝ) (offset idx : ℕ) :
    match (findNextBelow t y₀ offset idx).ret with
    | none =>
        ∀ k (hk : k < t.toList.length), idx ≤ offset + k →
          ¬ (t.toList[k]'hk).2 < (y₀ : WithBot ℝ)
    | some (j, a) =>
        idx ≤ j ∧ offset ≤ j ∧
        ∃ hj : j - offset < t.toList.length,
          (t.toList[j - offset]'hj).1 = a ∧
          (t.toList[j - offset]'hj).2 < (y₀ : WithBot ℝ) ∧
          ∀ k (hk : k < j - offset), idx ≤ offset + k →
            ¬ (t.toList[k]'(lt_trans hk hj)).2 < (y₀ : WithBot ℝ) := by
  induction t generalizing offset idx with
  | empty =>
    unfold findNextBelow
    simp [MinSegTree.minVal, MinSegTree.toList]
  | leaf a y =>
    unfold findNextBelow
    by_cases hy : y < (y₀ : WithBot ℝ)
    · by_cases hle : offset + 1 ≤ idx
      · simp only [MinSegTree.minVal, MinSegTree.leafCount, WithTop.coe_lt_coe, hy, hle,
          ite_true, TimeM.ret_bind, TimeM.ret_pure, MinSegTree.toList]
        intro k hk hidx
        have hk0 : k = 0 := by simpa using hk
        omega
      · simp only [MinSegTree.minVal, MinSegTree.leafCount, WithTop.coe_lt_coe, hy, hle,
          ite_true, ite_false, TimeM.ret_bind, TimeM.ret_pure, MinSegTree.toList]
        refine ⟨by omega, le_rfl, by simp, by simp, by simp [hy], ?_⟩
        intro k hk
        omega
    · simp only [MinSegTree.minVal, WithTop.coe_lt_coe, hy, ite_false, TimeM.ret_bind,
        TimeM.ret_pure, MinSegTree.toList]
      intro k hk _
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      exact hy
  | node m s l r ihl ihr =>
    rcases hv with ⟨hvl, hvr, hm, hs⟩
    have hlen_l : l.leafCount = l.toList.length := hvl.leafCount_eq_length
    have hlen_r : r.leafCount = r.toList.length := hvr.leafCount_eq_length
    have htot : (MinSegTree.node m s l r).toList = l.toList ++ r.toList := rfl
    have hcnt : (MinSegTree.node m s l r).leafCount = l.leafCount + r.leafCount := hs
    unfold findNextBelow
    by_cases hmin : (MinSegTree.node m s l r).minVal <
        ((y₀ : WithBot ℝ) : WithTop (WithBot ℝ))
    · by_cases hle : offset + (MinSegTree.node m s l r).leafCount ≤ idx
      · simp only [hmin, hle, ite_true, TimeM.ret_bind, TimeM.ret_pure]
        intro k hk hidx
        rw [htot, List.length_append, ← hlen_l, ← hlen_r] at hk
        rw [hcnt] at hle
        omega
      · by_cases hleft : idx < offset + l.leafCount
        · simp only [hmin, hle, hleft, ite_true, ite_false, TimeM.ret_bind]
          have hl_spec := ihl hvl offset idx
          cases hres : (findNextBelow l y₀ offset idx).ret with
          | some ans =>
            rcases ans with ⟨j, a⟩
            rw [hres] at hl_spec
            simp only [TimeM.ret_pure]
            rcases hl_spec with ⟨hidx_j, hoff_j, hj_lt, ha_eq, hy_lt, hmin_k⟩
            have hj_tot : j - offset < (l.toList ++ r.toList).length := by
              rw [List.length_append]; omega
            refine ⟨hidx_j, hoff_j, hj_tot, ?_, ?_, ?_⟩
            · simp only [htot, List.getElem_append_left hj_lt, ha_eq]
            · simp only [htot, List.getElem_append_left hj_lt, hy_lt]
            · intro k hk hidx_k
              have hk_l : k < l.toList.length := lt_trans hk hj_lt
              simp only [htot, List.getElem_append_left hk_l]
              exact hmin_k k hk hidx_k
          | none =>
            rw [hres] at hl_spec
            have hr_spec := ihr hvr (offset + l.leafCount) idx
            cases hresr : (findNextBelow r y₀ (offset + l.leafCount) idx).ret with
            | none =>
              rw [hresr] at hr_spec
              intro k hk hidx_k
              by_cases hkl : k < l.toList.length
              · simp only [htot, List.getElem_append_left hkl]
                exact hl_spec k hkl hidx_k
              · have hge : l.toList.length ≤ k := not_lt.mp hkl
                have hkr : k - l.toList.length < r.toList.length := by
                  rw [htot, List.length_append] at hk; omega
                simp only [htot, List.getElem_append_right hge]
                exact hr_spec (k - l.toList.length) hkr (by omega)
            | some ans =>
              rcases ans with ⟨j, a⟩
              rw [hresr] at hr_spec
              rcases hr_spec with ⟨hidx_j, hoff_j, hj_lt, ha_eq, hy_lt, hmin_k⟩
              have hj_sub : j - offset - l.toList.length = j - (offset + l.leafCount) := by omega
              have hj_ge : l.toList.length ≤ j - offset := by omega
              have hj_tot : j - offset < (l.toList ++ r.toList).length := by
                rw [List.length_append]; omega
              refine ⟨hidx_j, by omega, hj_tot, ?_, ?_, ?_⟩
              · simp only [htot, List.getElem_append_right hj_ge, hj_sub, ha_eq]
              · simp only [htot, List.getElem_append_right hj_ge, hj_sub, hy_lt]
              · intro k hk hidx_k
                by_cases hkl : k < l.toList.length
                · simp only [htot, List.getElem_append_left hkl]
                  exact hl_spec k hkl hidx_k
                · have hge : l.toList.length ≤ k := not_lt.mp hkl
                  have hkr : k - l.toList.length < j - (offset + l.leafCount) := by omega
                  simp only [htot, List.getElem_append_right hge]
                  exact hmin_k (k - l.toList.length) hkr (by omega)
        · simp only [hmin, hle, hleft, ite_true, ite_false, TimeM.ret_bind]
          have hr_spec := ihr hvr (offset + l.leafCount) idx
          cases hresr : (findNextBelow r y₀ (offset + l.leafCount) idx).ret with
          | none =>
            rw [hresr] at hr_spec
            intro k hk hidx_k
            have hge : l.toList.length ≤ k := by omega
            have hkr : k - l.toList.length < r.toList.length := by
              rw [htot, List.length_append] at hk; omega
            simp only [htot, List.getElem_append_right hge]
            exact hr_spec (k - l.toList.length) hkr (by omega)
          | some ans =>
            rcases ans with ⟨j, a⟩
            rw [hresr] at hr_spec
            rcases hr_spec with ⟨hidx_j, hoff_j, hj_lt, ha_eq, hy_lt, hmin_k⟩
            have hj_sub : j - offset - l.toList.length = j - (offset + l.leafCount) := by omega
            have hj_ge : l.toList.length ≤ j - offset := by omega
            have hj_tot : j - offset < (l.toList ++ r.toList).length := by
              rw [List.length_append]; omega
            refine ⟨hidx_j, by omega, hj_tot, ?_, ?_, ?_⟩
            · simp only [htot, List.getElem_append_right hj_ge, hj_sub, ha_eq]
            · simp only [htot, List.getElem_append_right hj_ge, hj_sub, hy_lt]
            · intro k hk hidx_k
              have hge : l.toList.length ≤ k := by omega
              have hkr : k - l.toList.length < j - (offset + l.leafCount) := by omega
              simp only [htot, List.getElem_append_right hge]
              exact hmin_k (k - l.toList.length) hkr (by omega)
    · simp only [hmin, ite_false, TimeM.ret_bind, TimeM.ret_pure]
      intro k hk _
      have hmem : (MinSegTree.node m s l r).toList[k]'hk ∈ (MinSegTree.node m s l r).toList :=
        List.getElem_mem hk
      have hv_node : (MinSegTree.node m s l r).Valid := ⟨hvl, hvr, hm, hs⟩
      have hle_min := hv_node.minVal_le_of_mem hmem
      intro hlt
      exact hmin (lt_of_le_of_lt hle_min (WithTop.coe_lt_coe.mpr hlt))

/-- Exact specification of `findNextBelow` starting from root (`offset = 0`). -/
theorem findNextBelow_spec {α : Type u} {t : MinSegTree α} (hv : t.Valid)
    (y₀ : ℝ) (idx : ℕ) :
    match (findNextBelow t y₀ 0 idx).ret with
    | none =>
        ∀ k (hk : k < t.toList.length), idx ≤ k →
          ¬ (t.toList[k]'hk).2 < (y₀ : WithBot ℝ)
    | some (j, a) =>
        idx ≤ j ∧
        ∃ hj : j < t.toList.length,
          (t.toList[j]'hj).1 = a ∧
          (t.toList[j]'hj).2 < (y₀ : WithBot ℝ) ∧
          ∀ k (hk : k < j), idx ≤ k →
            ¬ (t.toList[k]'(lt_trans hk hj)).2 < (y₀ : WithBot ℝ) := by
  have h := findNextBelow_spec_aux hv y₀ 0 idx
  cases hres : (findNextBelow t y₀ 0 idx).ret with
  | none =>
    rw [hres] at h
    simpa using h
  | some ans =>
    rcases ans with ⟨j, a⟩
    rw [hres] at h
    rcases h with ⟨hidx, _, hj, ha, hy, hmin⟩
    refine ⟨hidx, by simpa using hj, ?_, ?_, ?_⟩
    · simpa using ha
    · simpa using hy
    · intro k hk hidx_k
      simpa using hmin k (by simpa using hk) (by simpa using hidx_k)

private lemma findNextBelow_time_bounds {α : Type u} {t : MinSegTree α} (hv : t.Valid)
    (y₀ : ℝ) (offset idx : ℕ) :
    (idx ≤ offset → (findNextBelow t y₀ offset idx).time ≤ 2 * t.height + 1) ∧
    ((findNextBelow t y₀ offset idx).ret = none →
      (findNextBelow t y₀ offset idx).time ≤ 2 * t.height + 1) ∧
    (findNextBelow t y₀ offset idx).time ≤ 4 * t.height + 1 := by
  induction t generalizing offset idx with
  | empty =>
    unfold findNextBelow
    simp [MinSegTree.height]
  | leaf a y =>
    unfold findNextBelow
    by_cases hy : y < (y₀ : WithBot ℝ)
    · by_cases hle : offset + 1 ≤ idx <;>
        simp [MinSegTree.minVal, MinSegTree.leafCount, MinSegTree.height, hy, hle]
    · simp [MinSegTree.minVal, MinSegTree.height, hy]
  | node m s l r ihl ihr =>
    rcases hv with ⟨hvl, hvr, hm, hs⟩
    have hhl : l.height + 1 ≤ (MinSegTree.node m s l r).height := by
      simp [MinSegTree.height]
    have hhr : r.height + 1 ≤ (MinSegTree.node m s l r).height := by
      simp [MinSegTree.height]
    have hsome_of_le : ∀ {t' : MinSegTree α}, t'.Valid → ∀ off i, i ≤ off →
        t'.minVal < ((y₀ : WithBot ℝ) : WithTop (WithBot ℝ)) →
        (findNextBelow t' y₀ off i).ret ≠ none := by
      intro t' hvt' off i hi hlt hnone
      have hsp := findNextBelow_spec_aux hvt' y₀ off i
      rw [hnone] at hsp
      obtain ⟨p, hp_mem, hp_lt⟩ := hvt'.exists_mem_lt_of_minVal_lt hlt
      obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp_mem
      have hcontra := hsp k hk (by omega)
      rw [hpk] at hcontra
      exact hcontra hp_lt
    have htime_one_of_none : ∀ {t' : MinSegTree α}, t'.Valid → ∀ off i, i ≤ off →
        (findNextBelow t' y₀ off i).ret = none →
        (findNextBelow t' y₀ off i).time ≤ 1 := by
      intro t' hvt' off i hi hnone
      have hnotlt : ¬ t'.minVal < ((y₀ : WithBot ℝ) : WithTop (WithBot ℝ)) :=
        fun hlt ↦ hsome_of_le hvt' off i hi hlt hnone
      unfold findNextBelow
      simp [hnotlt]
    obtain ⟨ihl_le, ihl_none, ihl_all⟩ := ihl hvl offset idx
    obtain ⟨ihr_le, ihr_none, ihr_all⟩ := ihr hvr (offset + l.leafCount) idx
    unfold findNextBelow
    by_cases hmin : (MinSegTree.node m s l r).minVal <
        ((y₀ : WithBot ℝ) : WithTop (WithBot ℝ))
    · by_cases hle : offset + (MinSegTree.node m s l r).leafCount ≤ idx
      · simp only [hmin, hle, ite_true, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
        refine ⟨fun _ ↦ by omega, fun _ ↦ by omega, by omega⟩
      · by_cases hleft : idx < offset + l.leafCount
        · simp only [hmin, hle, hleft, ite_true, ite_false, TimeM.time_bind, TimeM.time_tick,
            TimeM.ret_bind]
          cases hresl : (findNextBelow l y₀ offset idx).ret with
          | some ans =>
            dsimp only
            simp only [TimeM.time_pure, TimeM.ret_pure, add_zero]
            refine ⟨fun hio ↦ ?_, fun hcontra ↦ by simp at hcontra, ?_⟩
            · have := ihl_le hio; omega
            · omega
          | none =>
            dsimp only
            have htl_none := ihl_none hresl
            have htr_le := ihr_le (by omega)
            refine ⟨fun hio ↦ ?_, fun hnone_r ↦ ?_, ?_⟩
            · have htl_one := htime_one_of_none hvl offset idx hio hresl
              omega
            · have htr_one := htime_one_of_none hvr (offset + l.leafCount) idx (by omega) hnone_r
              omega
            · omega
        · simp only [hmin, hle, hleft, ite_true, ite_false, TimeM.time_bind, TimeM.time_tick,
            TimeM.ret_bind]
          refine ⟨fun hio ↦ ?_, fun hnone_r ↦ ?_, ?_⟩
          · have := ihr_le (by omega); omega
          · have := ihr_none hnone_r; omega
          · omega
    · simp only [hmin, ite_false, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      refine ⟨fun _ ↦ by omega, fun _ ↦ by omega, by omega⟩

/-- `findNextBelow` runs in `O(height t)` time (`≤ 4 * t.height + 1`). -/
theorem findNextBelow_time_le {α : Type u} {t : MinSegTree α} (hv : t.Valid)
    (y₀ : ℝ) (idx : ℕ) :
    (findNextBelow t y₀ 0 idx).time ≤ 4 * t.height + 1 :=
  (findNextBelow_time_bounds hv y₀ 0 idx).2.2

end MinSegTreeSection

section MergeSortTimed

/-- Timed merge of two sorted lists by real-valued key `key`, taking `≤ l₁.length + l₂.length + 1`
ticks. -/
noncomputable def mergeTimed {α : Type u} (key : α → ℝ) :
    List α → List α → TimeM ℕ (List α)
  | [], ys => TimeM.tick 1 >>= fun _ ↦ pure ys
  | xs, [] => TimeM.tick 1 >>= fun _ ↦ pure xs
  | x :: xs, y :: ys =>
    let _ := Classical.dec (key x ≤ key y)
    if key x ≤ key y then do
      TimeM.tick 1
      let rest ← mergeTimed key xs (y :: ys)
      pure (x :: rest)
    else do
      TimeM.tick 1
      let rest ← mergeTimed key (x :: xs) ys
      pure (y :: rest)

private lemma mergeTimed_time_le {α : Type u} (key : α → ℝ) (xs ys : List α) :
    (mergeTimed key xs ys).time ≤ xs.length + ys.length + 1 := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp [mergeTimed]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [mergeTimed]
    | cons y ys ihy =>
      unfold mergeTimed
      dsimp only
      split_ifs
      · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        have h := ihx (y :: ys)
        simp only [List.length_cons] at h ⊢
        omega
      · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        simp only [List.length_cons] at ihy ⊢
        omega

private lemma mergeTimed_perm {α : Type u} (key : α → ℝ) (xs ys : List α) :
    (mergeTimed key xs ys).ret.Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp [mergeTimed]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [mergeTimed]
    | cons y ys ihy =>
      unfold mergeTimed
      dsimp only
      split_ifs
      · simp only [TimeM.ret_bind, TimeM.ret_pure]
        exact (ihx (y :: ys)).cons x
      · simp only [TimeM.ret_bind, TimeM.ret_pure]
        have h1 : (y :: (mergeTimed key (x :: xs) ys).ret).Perm (y :: ((x :: xs) ++ ys)) :=
          ihy.cons y
        exact h1.trans (List.perm_middle.symm)

private lemma mergeTimed_sorted {α : Type u} (key : α → ℝ) {xs ys : List α}
    (hxs : xs.Pairwise (fun a b ↦ key a ≤ key b))
    (hys : ys.Pairwise (fun a b ↦ key a ≤ key b)) :
    (mergeTimed key xs ys).ret.Pairwise (fun a b ↦ key a ≤ key b) := by
  induction xs generalizing ys with
  | nil =>
    cases ys
    · simp [mergeTimed]
    · simpa [mergeTimed] using hys
  | cons x xs ihx =>
    induction ys with
    | nil => simpa [mergeTimed] using hxs
    | cons y ys ihy =>
      unfold mergeTimed
      dsimp only
      rw [List.pairwise_cons] at hxs hys
      split_ifs with hxy
      · simp only [TimeM.ret_bind, TimeM.ret_pure, List.pairwise_cons]
        refine ⟨fun z hz ↦ ?_, ihx hxs.2 (List.pairwise_cons.mpr hys)⟩
        have hz' : z ∈ xs ++ (y :: ys) := (mergeTimed_perm key xs (y :: ys)).subset hz
        rw [List.mem_append, List.mem_cons] at hz'
        rcases hz' with h1 | rfl | h2
        · exact hxs.1 z h1
        · exact hxy
        · exact hxy.trans (hys.1 z h2)
      · simp only [TimeM.ret_bind, TimeM.ret_pure, List.pairwise_cons]
        have hyx : key y ≤ key x := le_of_not_ge hxy
        refine ⟨fun z hz ↦ ?_, ihy hys.2⟩
        have hz' : z ∈ (x :: xs) ++ ys := (mergeTimed_perm key (x :: xs) ys).subset hz
        rw [List.mem_append, List.mem_cons] at hz'
        rcases hz' with (rfl | h1) | h2
        · exact hyx
        · exact hyx.trans (hxs.1 z h1)
        · exact hys.1 z h2

/-- Timed top-down merge sort in `TimeM ℕ`, sorting `xs` in non-decreasing order of `key` in
`O(d log d)` time. -/
noncomputable def mergeSortTimed {α : Type u} (key : α → ℝ) (xs : List α) :
    TimeM ℕ (List α) :=
  match xs with
  | [] => TimeM.tick 1 >>= fun _ ↦ pure []
  | [a] => TimeM.tick 1 >>= fun _ ↦ pure [a]
  | a :: b :: rest =>
    let mid := (a :: b :: rest).length / 2
    have hlt1 : ((a :: b :: rest).take mid).length < (a :: b :: rest).length := by
      simp [mid]; omega
    have hlt2 : ((a :: b :: rest).drop mid).length < (a :: b :: rest).length := by
      simp [mid]
    do
      let l ← mergeSortTimed key ((a :: b :: rest).take mid)
      let r ← mergeSortTimed key ((a :: b :: rest).drop mid)
      mergeTimed key l r
termination_by xs.length

theorem mergeSortTimed_correct {α : Type u} (key : α → ℝ) (xs : List α) :
    (mergeSortTimed key xs).ret.Perm xs ∧
    (mergeSortTimed key xs).ret.Pairwise (fun a b ↦ key a ≤ key b) := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    match xs with
    | [] => unfold mergeSortTimed; simp
    | [a] => unfold mergeSortTimed; simp
    | a :: b :: rest =>
      unfold mergeSortTimed
      dsimp only
      set mid := (a :: b :: rest).length / 2
      have h1_lt : ((a :: b :: rest).take mid).length < n := by
        rw [← hn]; simp [mid]; omega
      have h2_lt : ((a :: b :: rest).drop mid).length < n := by
        rw [← hn]; simp [mid]
      obtain ⟨hpl, hsl⟩ := ih _ h1_lt _ rfl
      obtain ⟨hpr, hsr⟩ := ih _ h2_lt _ rfl
      simp only [TimeM.ret_bind]
      refine ⟨?_, mergeTimed_sorted key hsl hsr⟩
      have hm := mergeTimed_perm key (mergeSortTimed key ((a :: b :: rest).take mid)).ret
        (mergeSortTimed key ((a :: b :: rest).drop mid)).ret
      exact hm.trans ((hpl.append hpr).trans (by rw [List.take_append_drop]))

/-- `mergeSortTimed` runs in `O(d log d)` time (`≤ 2 * d * Nat.clog 2 d + 2 * d + 1`). -/
theorem mergeSortTimed_time_le {α : Type u} (key : α → ℝ) (xs : List α) :
    (mergeSortTimed key xs).time ≤
      2 * xs.length * Nat.clog 2 xs.length + 2 * xs.length + 1 := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    subst hn
    match xs with
    | [] => unfold mergeSortTimed; simp
    | [a] => unfold mergeSortTimed; simp
    | a :: b :: rest =>
      unfold mergeSortTimed
      dsimp only
      set L := (a :: b :: rest).length
      set mid := L / 2
      have hL2 : 2 ≤ L := by simp [L]
      have h1_lt : ((a :: b :: rest).take mid).length < L := by
        simp [mid, L]; omega
      have h2_lt : ((a :: b :: rest).drop mid).length < L := by
        simp [mid, L]
      have ht1 := ih _ h1_lt _ rfl
      have ht2 := ih _ h2_lt _ rfl
      have hpl := (mergeSortTimed_correct key ((a :: b :: rest).take mid)).1
      have hpr := (mergeSortTimed_correct key ((a :: b :: rest).drop mid)).1
      have htm := mergeTimed_time_le key
        (mergeSortTimed key ((a :: b :: rest).take mid)).ret
        (mergeSortTimed key ((a :: b :: rest).drop mid)).ret
      rw [hpl.length_eq, hpr.length_eq] at htm
      simp only [TimeM.time_bind]
      set l1 := ((a :: b :: rest).take mid).length
      set l2 := ((a :: b :: rest).drop mid).length
      have hsum : l1 + l2 = L := by
        dsimp only [l1, l2, L]; rw [← List.length_append, List.take_append_drop]
      have hstep : Nat.clog 2 ((L + 1) / 2) + 1 = Nat.clog 2 L := by
        rw [Nat.clog_of_one_lt (b := 2) (n := L) (by omega) (by omega)]
        have hdiv : (L + 2 - 1) / 2 = (L + 1) / 2 := by omega
        rw [hdiv]
      have hlen1 : l1 ≤ (L + 1) / 2 := by simp [l1, mid, L]; omega
      have hlen2 : l2 ≤ (L + 1) / 2 := by simp [l2, mid, L]; omega
      have hc1 : Nat.clog 2 l1 + 1 ≤ Nat.clog 2 L := by
        have := Nat.clog_mono_right 2 hlen1; omega
      have hc2 : Nat.clog 2 l2 + 1 ≤ Nat.clog 2 L := by
        have := Nat.clog_mono_right 2 hlen2; omega
      have hmul1 : 2 * l1 * (Nat.clog 2 l1 + 1) ≤ 2 * l1 * Nat.clog 2 L :=
        Nat.mul_le_mul_left _ hc1
      have hmul2 : 2 * l2 * (Nat.clog 2 l2 + 1) ≤ 2 * l2 * Nat.clog 2 L :=
        Nat.mul_le_mul_left _ hc2
      have hdist : 2 * l1 * Nat.clog 2 L + 2 * l2 * Nat.clog 2 L =
          2 * L * Nat.clog 2 L := by
        rw [← add_mul, ← mul_add, hsum]
      have h1_ge : 1 ≤ l1 := by simp [l1, mid, L]; omega
      have h2_ge : 1 ≤ l2 := by simp [l2, mid, L]; omega
      have hexp1 : 2 * l1 * Nat.clog 2 l1 + 2 * l1 = 2 * l1 * (Nat.clog 2 l1 + 1) := by ring
      have hexp2 : 2 * l2 * Nat.clog 2 l2 + 2 * l2 = 2 * l2 * (Nat.clog 2 l2 + 1) := by ring
      omega

end MergeSortTimed

end Papers.arxiv_2507_13869
