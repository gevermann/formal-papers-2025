module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md. Tanzeem Rahat, Md. Manzurul Hasan,
   Sadia Sharmin, "The Longest Common Bitonic Subsequence: Match-Sensitive Algorithms and
   Conditional Hardness", arXiv:2511.08958, https://arxiv.org/abs/2511.08958. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2511_08958.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Verified 1-D Segment Tree and 2-D Compressed Range Tree for Dominance Max Queries

This module implements and verifies the orthogonal dominance data structures used in Section 3
(`sec:lcbsSparse`, `main.tex:774-1160`) of `arXiv:2511.08958`:

* `SegTree1D`: a balanced binary 1-D max-segment tree over `[lo, hi)` supporting prefix-max
  queries (`queryPrefix`), point-max updates (`updateMax`), and point-reset (`resetZero`) in
  `O(log(K + 1))` steps and `≤ 2K` words of space.
* `RangeTree2D`: a static coordinate-compressed 2-D range tree over a finite point set
  `pts : List (ℕ × ℕ)` (using `Cslib.Algorithms.Lean.lowerBound` from `CslibFrontier` for inner
  coordinate lookup) supporting 2-D dominance max queries (`query2D`) and point-max updates
  (`update2D`) in `O((log(M + 1))²)` steps and `O(M log(M + 1))` space.
* `rangeTree2D_space_lower_bound`: on `2^k` diagonal points `(0, 0), …, (2^k - 1, 2^k - 1)`,
  the 2-D range tree stores at least `(k + 1) * 2^k` inner entries across its `k + 1` levels,
  confirming that a 2-D range tree requires `Θ(M log M)` rather than `O(M)` space (documenting
  the space analysis note at `main.tex:1157-1158`).
-/

public section

namespace Papers.arxiv_2511_08958

open Cslib.Algorithms.Lean
open scoped List

/-! ### Logarithmic Helper Inequalities -/

private theorem clog2_sub_half_le (n : ℕ) (hn : 2 ≤ n) :
    Nat.clog 2 ((n + 1) / 2) + 1 ≤ Nat.clog 2 n := by
  have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have h1 : (n + 1) / 2 ≤ 2 ^ (Nat.clog 2 n - 1) := by
    have hle := Nat.le_pow_clog (b := 2) (by decide) n
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      cases h : Nat.clog 2 n with
      | zero => omega
      | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    omega
  have h2 : Nat.clog 2 ((n + 1) / 2) ≤ Nat.clog 2 n - 1 :=
    Nat.clog_le_of_le_pow h1
  omega

private theorem sup_zero {ι : Type*} (s : Finset ι) : s.sup (fun _ ↦ (0 : ℕ)) = 0 :=
  Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ le_rfl)

private theorem clog2_floor_half_le (n : ℕ) (hn : 2 ≤ n) :
    Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n :=
  le_trans (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1) (clog2_sub_half_le n hn)

/-! ### 1-D Balanced Max-Segment Tree (`SegTree1D`) -/

/-- A balanced binary max-segment tree over an index half-open interval `[lo, hi)`. -/
inductive SegTree1D where
  /-- Empty tree (for empty intervals). -/
  | empty
  /-- Node covering `[lo, hi)` storing `maxVal = max_{lo ≤ y < hi} f(y)`. -/
  | node (lo hi maxVal : ℕ) (left right : SegTree1D)
  deriving Repr, DecidableEq

/-- Cached maximum value stored at the root of a `SegTree1D` (`0` if empty). -/
@[expose] def SegTree1D.rootMax : SegTree1D → ℕ
  | .empty => 0
  | .node _ _ mv _ _ => mv

/-- Number of nodes (space footprint in words) in a `SegTree1D`. -/
@[expose] def SegTree1D.nodeCount : SegTree1D → ℕ
  | .empty => 0
  | .node _ _ _ l r => 1 + l.nodeCount + r.nodeCount

/-- Height of a `SegTree1D`. -/
@[expose] def SegTree1D.height : SegTree1D → ℕ
  | .empty => 0
  | .node _ _ _ l r => 1 + max l.height r.height

/-- Build an all-zero balanced `SegTree1D` over `[lo, hi)`. -/
def SegTree1D.build (lo hi : ℕ) : SegTree1D :=
  if h : hi ≤ lo then .empty
  else if h1 : lo + 1 = hi then .node lo hi 0 .empty .empty
  else
    let mid := (lo + hi) / 2
    have hL : mid - lo < hi - lo := by omega
    have hR : hi - mid < hi - lo := by omega
    .node lo hi 0 (SegTree1D.build lo mid) (SegTree1D.build mid hi)
termination_by hi - lo

/-- Semantic well-formedness invariant: `t` represents function `f : ℕ → ℕ` on `[lo, hi)`. -/
def SegTree1D.WellFormed (lo hi : ℕ) (f : ℕ → ℕ) : SegTree1D → Prop
  | .empty => hi ≤ lo
  | .node lo' hi' mv l r =>
    lo = lo' ∧ hi = hi' ∧ lo < hi ∧
    mv = (Finset.Ico lo hi).sup f ∧
    if lo + 1 = hi then l = .empty ∧ r = .empty
    else
      let mid := (lo + hi) / 2
      l.WellFormed lo mid f ∧ r.WellFormed mid hi f

theorem SegTree1D.rootMax_of_wellFormed {lo hi : ℕ} {f : ℕ → ℕ} {t : SegTree1D}
    (hwf : t.WellFormed lo hi f) : t.rootMax = (Finset.Ico lo hi).sup f := by
  cases t with
  | empty =>
    have hle : hi ≤ lo := hwf
    simp [SegTree1D.rootMax, Finset.Ico_eq_empty_of_le hle]
  | node lo' hi' mv l r =>
    rcases hwf with ⟨rfl, rfl, _, hmv, _⟩
    exact hmv

theorem SegTree1D.build_wellFormed (lo hi : ℕ) :
    (SegTree1D.build lo hi).WellFormed lo hi (fun _ ↦ 0) := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind n ih =>
    subst hn
    rw [SegTree1D.build]
    by_cases hle : hi ≤ lo
    · simp only [hle, ↓reduceDIte]
      exact hle
    · by_cases h1 : lo + 1 = hi
      · simp only [hle, h1, ↓reduceDIte]
        exact ⟨rfl, rfl, by omega, (sup_zero _).symm, by simp [h1]⟩
      · simp only [hle, h1, ↓reduceDIte]
        set mid := (lo + hi) / 2
        refine ⟨rfl, rfl, by omega, (sup_zero _).symm, ?_⟩
        simp only [h1, ↓reduceIte]
        exact ⟨ih (mid - lo) (by omega) lo mid rfl, ih (hi - mid) (by omega) mid hi rfl⟩

/-- Exact node count of `SegTree1D.build lo hi`: equals `2 * (hi - lo) - 1` when `lo < hi`. -/
theorem SegTree1D.build_nodeCount_eq (lo hi : ℕ) :
    (SegTree1D.build lo hi).nodeCount = if lo < hi then 2 * (hi - lo) - 1 else 0 := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind n ih =>
    subst hn
    rw [SegTree1D.build]
    by_cases hle : hi ≤ lo
    · simp [hle, SegTree1D.nodeCount, show ¬(lo < hi) by omega]
    · by_cases h1 : lo + 1 = hi
      · simp only [hle, h1, ↓reduceDIte, SegTree1D.nodeCount, show lo < hi by omega, ↓reduceIte]
        omega
      · simp only [hle, h1, ↓reduceDIte]
        set mid := (lo + hi) / 2
        have hL := ih (mid - lo) (by omega) lo mid rfl
        have hR := ih (hi - mid) (by omega) mid hi rfl
        simp only [SegTree1D.nodeCount, show lo < hi by omega, show lo < mid by omega,
          show mid < hi by omega, ↓reduceIte] at hL hR ⊢
        omega

theorem SegTree1D.build_nodeCount_le (lo hi : ℕ) :
    (SegTree1D.build lo hi).nodeCount ≤ 2 * (hi - lo) := by
  rw [SegTree1D.build_nodeCount_eq]
  split_ifs <;> omega

theorem SegTree1D.build_height_le (lo hi : ℕ) :
    (SegTree1D.build lo hi).height ≤ Nat.clog 2 (hi - lo) + 1 := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind n ih =>
    subst hn
    rw [SegTree1D.build]
    by_cases hle : hi ≤ lo
    · simp [hle, SegTree1D.height]
    · by_cases h1 : lo + 1 = hi
      · simp only [hle, h1, ↓reduceDIte, SegTree1D.height]; omega
      · simp only [hle, h1, ↓reduceDIte]
        set mid := (lo + hi) / 2
        have hL := ih (mid - lo) (by omega) lo mid rfl
        have hR := ih (hi - mid) (by omega) mid hi rfl
        have hge2 : 2 ≤ hi - lo := by omega
        have hcL : Nat.clog 2 (mid - lo) + 1 ≤ Nat.clog 2 (hi - lo) := by
          have hle1 : mid - lo ≤ (hi - lo) / 2 := by omega
          exact le_trans (Nat.add_le_add_right (Nat.clog_mono_right 2 hle1) 1)
            (clog2_floor_half_le (hi - lo) hge2)
        have hcR : Nat.clog 2 (hi - mid) + 1 ≤ Nat.clog 2 (hi - lo) := by
          have hle2 : hi - mid ≤ (hi - lo + 1) / 2 := by omega
          exact le_trans (Nat.add_le_add_right (Nat.clog_mono_right 2 hle2) 1)
            (clog2_sub_half_le (hi - lo) hge2)
        simp only [SegTree1D.height]
        omega

/-- Prefix maximum query on `[lo, min hi q)` (i.e. all indices `< q`), instrumented in
`TimeM Resource`. Visits at most one child recursively per level. -/
def SegTree1D.queryPrefix : SegTree1D → ℕ → TimeM Resource ℕ
  | .empty, _ => pure 0
  | .node lo hi mv l r, q => do
    tickTime 1
    if q ≤ lo then pure 0
    else if hi ≤ q then pure mv
    else
      let mid := (lo + hi) / 2
      if q ≤ mid then
        l.queryPrefix q
      else do
        let rv ← r.queryPrefix q
        pure (max l.rootMax rv)

/-- Functional correctness of `SegTree1D.queryPrefix`. -/
theorem SegTree1D.queryPrefix_ret {lo hi : ℕ} {f : ℕ → ℕ} {t : SegTree1D}
    (hwf : t.WellFormed lo hi f) (q : ℕ) :
    (t.queryPrefix q).ret = (Finset.Ico lo (min hi q)).sup f := by
  induction t generalizing lo hi with
  | empty =>
    have hle : hi ≤ lo := hwf
    have hmin : min hi q ≤ lo := le_trans (min_le_left _ _) hle
    simp [SegTree1D.queryPrefix, Finset.Ico_eq_empty_of_le hmin]
  | node lo' hi' mv l r ihl ihr =>
    rcases hwf with ⟨rfl, rfl, hlt, hmv, hch⟩
    simp only [SegTree1D.queryPrefix, TimeM.ret_bind]
    split_ifs with hqlo hhiq hqmid
    · have hmin : min hi q ≤ lo := le_trans (min_le_right _ _) hqlo
      simp [Finset.Ico_eq_empty_of_le hmin]
    · simp [min_eq_left hhiq, hmv]
    · have hnot1 : lo + 1 ≠ hi := by omega
      simp only [hnot1, ↓reduceIte] at hch
      have hL := ihl hch.1
      rw [hL]
      have hmin1 : min ((lo + hi) / 2) q = q := min_eq_right hqmid
      have hmin2 : min hi q = q := min_eq_right (by omega)
      rw [hmin1, hmin2]
    · have hnot1 : lo + 1 ≠ hi := by omega
      simp only [hnot1, ↓reduceIte] at hch
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      rw [ihr hch.2, SegTree1D.rootMax_of_wellFormed hch.1]
      set mid := (lo + hi) / 2
      have hmin1 : min hi q = q := min_eq_right (by omega)
      rw [hmin1]
      have hunion : Finset.Ico lo q = Finset.Ico lo mid ∪ Finset.Ico mid q :=
        (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
      rw [hunion, Finset.sup_union]

/-- Logarithmic time bound for `SegTree1D.queryPrefix`: at most `t.height` steps and `0` extra
space. -/
theorem SegTree1D.queryPrefix_time_space (t : SegTree1D) (q : ℕ) :
    (t.queryPrefix q).time.time ≤ t.height ∧ (t.queryPrefix q).time.peakSpace = 0 := by
  induction t with
  | empty => simp [SegTree1D.queryPrefix, SegTree1D.height]
  | node lo hi mv l r ihl ihr =>
    simp only [SegTree1D.queryPrefix, SegTree1D.height, TimeM.time_bind, time_tickTime,
      Resource.add_time, Resource.add_peakSpace, Nat.zero_max]
    split_ifs
    · simp
    · simp
    · exact ⟨by omega, ihl.2⟩
    · simp only [TimeM.time_bind, TimeM.time_pure, Resource.add_time, Resource.add_peakSpace,
        Resource.zero_time, Resource.zero_peakSpace, Nat.add_zero, Nat.max_zero]
      exact ⟨by omega, ihr.2⟩

/-- Point-max update `f(idx) ← max (f idx) val`, instrumented in `TimeM Resource`. -/
def SegTree1D.updateMax : SegTree1D → ℕ → ℕ → TimeM Resource SegTree1D
  | .empty, _, _ => pure .empty
  | .node lo hi mv l r, idx, val => do
    tickTime 1
    if lo + 1 = hi then
      if idx = lo then pure (.node lo hi (max mv val) l r)
      else pure (.node lo hi mv l r)
    else
      let mid := (lo + hi) / 2
      if idx < mid then do
        let l' ← l.updateMax idx val
        pure (.node lo hi (max l'.rootMax r.rootMax) l' r)
      else do
        let r' ← r.updateMax idx val
        pure (.node lo hi (max l.rootMax r'.rootMax) l r')

/-- Point-set (used for `resetZero` in CDQ): sets `f(idx) ← val`. -/
def SegTree1D.setVal : SegTree1D → ℕ → ℕ → TimeM Resource SegTree1D
  | .empty, _, _ => pure .empty
  | .node lo hi mv l r, idx, val => do
    tickTime 1
    if lo + 1 = hi then
      if idx = lo then pure (.node lo hi val l r)
      else pure (.node lo hi mv l r)
    else
      let mid := (lo + hi) / 2
      if idx < mid then do
        let l' ← l.setVal idx val
        pure (.node lo hi (max l'.rootMax r.rootMax) l' r)
      else do
        let r' ← r.setVal idx val
        pure (.node lo hi (max l.rootMax r'.rootMax) l r')

private theorem SegTree1D.wellFormed_congr {lo hi : ℕ} {f g : ℕ → ℕ} {t : SegTree1D}
    (hwf : t.WellFormed lo hi f) (hfg : ∀ x ∈ Finset.Ico lo hi, f x = g x) :
    t.WellFormed lo hi g := by
  induction t generalizing lo hi with
  | empty => exact hwf
  | node lo' hi' mv l r ihl ihr =>
    rcases hwf with ⟨rfl, rfl, hlt, hmv, hch⟩
    refine ⟨rfl, rfl, hlt, hmv.trans (Finset.sup_congr rfl hfg), ?_⟩
    split_ifs with h1
    · simpa [h1] using hch
    · simp only [h1, ↓reduceIte] at hch
      set mid := (lo + hi) / 2
      exact ⟨ihl hch.1 (fun x hx ↦ hfg x (Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp hx).1, lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 (by omega)⟩)),
        ihr hch.2 (fun x hx ↦ hfg x (Finset.mem_Ico.mpr
          ⟨le_trans (by omega) (Finset.mem_Ico.mp hx).1, (Finset.mem_Ico.mp hx).2⟩))⟩

/-- `updateMax` preserves `WellFormed`, `nodeCount`, and `height` in `≤ t.height` steps. -/
theorem SegTree1D.updateMax_spec {lo hi : ℕ} {f : ℕ → ℕ} {t : SegTree1D}
    (hwf : t.WellFormed lo hi f) (idx val : ℕ) (hlo : lo ≤ idx) (hhi : idx < hi) :
    let res := t.updateMax idx val
    res.ret.WellFormed lo hi (Function.update f idx (max (f idx) val)) ∧
    res.ret.nodeCount = t.nodeCount ∧
    res.ret.height = t.height ∧
    res.time.time ≤ t.height ∧
    res.time.peakSpace = 0 := by
  induction t generalizing lo hi with
  | empty =>
    have : hi ≤ lo := hwf
    omega
  | node lo' hi' mv l r ihl ihr =>
    rcases hwf with ⟨rfl, rfl, hlt, hmv, hch⟩
    simp only [SegTree1D.updateMax, TimeM.ret_bind, TimeM.time_bind, time_tickTime,
      Resource.add_time, Resource.add_peakSpace, Nat.zero_max]
    split_ifs with h1 heq hidx
    · simp only [h1, ↓reduceIte] at hch
      subst heq
      simp only [TimeM.ret_pure, TimeM.time_pure, Resource.zero_time, Resource.zero_peakSpace,
        Nat.add_zero, SegTree1D.nodeCount, SegTree1D.height]
      have hIco : Finset.Ico idx hi = {idx} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      refine ⟨⟨rfl, rfl, hlt, ?_, by simp [h1, hch]⟩, trivial, trivial, by omega, trivial⟩
      rw [hIco, Finset.sup_singleton, Function.update_self, hmv, hIco, Finset.sup_singleton]
    · omega
    · simp only [h1, ↓reduceIte] at hch
      set mid := (lo + hi) / 2
      have hL := ihl hch.1 hlo hidx
      have hR_wf : r.WellFormed mid hi (Function.update f idx (max (f idx) val)) :=
        SegTree1D.wellFormed_congr hch.2 fun x hx ↦
          (Function.update_of_ne (by have := (Finset.mem_Ico.mp hx).1; omega) _ _).symm
      simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
        Resource.add_time, Resource.add_peakSpace, Resource.zero_time, Resource.zero_peakSpace,
        Nat.add_zero, Nat.max_zero, SegTree1D.nodeCount, SegTree1D.height]
      refine ⟨⟨rfl, rfl, hlt, ?_, by simp only [h1, ↓reduceIte]; exact ⟨hL.1, hR_wf⟩⟩,
        by rw [hL.2.1], by rw [hL.2.2.1], by omega, hL.2.2.2.2⟩
      rw [SegTree1D.rootMax_of_wellFormed hL.1, SegTree1D.rootMax_of_wellFormed hR_wf,
        ← Finset.sup_union, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
    · simp only [h1, ↓reduceIte] at hch
      set mid := (lo + hi) / 2
      have hR := ihr hch.2 (by omega) hhi
      have hL_wf : l.WellFormed lo mid (Function.update f idx (max (f idx) val)) :=
        SegTree1D.wellFormed_congr hch.1 fun x hx ↦
          (Function.update_of_ne (by have := (Finset.mem_Ico.mp hx).2; omega) _ _).symm
      simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
        Resource.add_time, Resource.add_peakSpace, Resource.zero_time, Resource.zero_peakSpace,
        Nat.add_zero, Nat.max_zero, SegTree1D.nodeCount, SegTree1D.height]
      refine ⟨⟨rfl, rfl, hlt, ?_, by simp only [h1, ↓reduceIte]; exact ⟨hL_wf, hR.1⟩⟩,
        by rw [hR.2.1], by rw [hR.2.2.1], by omega, hR.2.2.2.2⟩
      rw [SegTree1D.rootMax_of_wellFormed hL_wf, SegTree1D.rootMax_of_wellFormed hR.1,
        ← Finset.sup_union, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]

/-- `setVal` preserves `WellFormed`, `nodeCount`, and `height`, and runs in `≤ t.height` steps. -/
theorem SegTree1D.setVal_spec {lo hi : ℕ} {f : ℕ → ℕ} {t : SegTree1D}
    (hwf : t.WellFormed lo hi f) (idx val : ℕ) (hlo : lo ≤ idx) (hhi : idx < hi) :
    let res := t.setVal idx val
    res.ret.WellFormed lo hi (Function.update f idx val) ∧
    res.ret.nodeCount = t.nodeCount ∧
    res.ret.height = t.height ∧
    res.time.time ≤ t.height ∧
    res.time.peakSpace = 0 := by
  induction t generalizing lo hi with
  | empty =>
    have : hi ≤ lo := hwf
    omega
  | node lo' hi' mv l r ihl ihr =>
    rcases hwf with ⟨rfl, rfl, hlt, _, hch⟩
    simp only [SegTree1D.setVal, TimeM.ret_bind, TimeM.time_bind, time_tickTime,
      Resource.add_time, Resource.add_peakSpace, Nat.zero_max]
    split_ifs with h1 heq hidx
    · simp only [h1, ↓reduceIte] at hch
      subst heq
      simp only [TimeM.ret_pure, TimeM.time_pure, Resource.zero_time, Resource.zero_peakSpace,
        Nat.add_zero, SegTree1D.nodeCount, SegTree1D.height]
      have hIco : Finset.Ico idx hi = {idx} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      refine ⟨⟨rfl, rfl, hlt, ?_, by simp [h1, hch]⟩, trivial, trivial, by omega, trivial⟩
      rw [hIco, Finset.sup_singleton, Function.update_self]
    · omega
    · simp only [h1, ↓reduceIte] at hch
      set mid := (lo + hi) / 2
      have hL := ihl hch.1 hlo hidx
      have hR_wf : r.WellFormed mid hi (Function.update f idx val) :=
        SegTree1D.wellFormed_congr hch.2 fun x hx ↦
          (Function.update_of_ne (by have := (Finset.mem_Ico.mp hx).1; omega) _ _).symm
      simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
        Resource.add_time, Resource.add_peakSpace, Resource.zero_time, Resource.zero_peakSpace,
        Nat.add_zero, Nat.max_zero, SegTree1D.nodeCount, SegTree1D.height]
      refine ⟨⟨rfl, rfl, hlt, ?_, by simp only [h1, ↓reduceIte]; exact ⟨hL.1, hR_wf⟩⟩,
        by rw [hL.2.1], by rw [hL.2.2.1], by omega, hL.2.2.2.2⟩
      rw [SegTree1D.rootMax_of_wellFormed hL.1, SegTree1D.rootMax_of_wellFormed hR_wf,
        ← Finset.sup_union, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
    · simp only [h1, ↓reduceIte] at hch
      set mid := (lo + hi) / 2
      have hR := ihr hch.2 (by omega) hhi
      have hL_wf : l.WellFormed lo mid (Function.update f idx val) :=
        SegTree1D.wellFormed_congr hch.1 fun x hx ↦
          (Function.update_of_ne (by have := (Finset.mem_Ico.mp hx).2; omega) _ _).symm
      simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
        Resource.add_time, Resource.add_peakSpace, Resource.zero_time, Resource.zero_peakSpace,
        Nat.add_zero, Nat.max_zero, SegTree1D.nodeCount, SegTree1D.height]
      refine ⟨⟨rfl, rfl, hlt, ?_, by simp only [h1, ↓reduceIte]; exact ⟨hL_wf, hR.1⟩⟩,
        by rw [hR.2.1], by rw [hR.2.2.1], by omega, hR.2.2.2.2⟩
      rw [SegTree1D.rootMax_of_wellFormed hL_wf, SegTree1D.rootMax_of_wellFormed hR.1,
        ← Finset.sup_union, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]

/-! ### Coordinate-Compressed 2-D Range Tree (`RangeTree2D`) -/

/-- Deduplicate an already sorted list of natural numbers in linear time. -/
def dedupSorted : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x = y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest)

theorem dedupSorted_mem {l : List ℕ} :
    ∀ x, x ∈ dedupSorted l ↔ x ∈ l := by
  induction l with
  | nil => intro x; simp [dedupSorted]
  | cons a tl ih =>
    cases tl with
    | nil => intro x; simp [dedupSorted]
    | cons b rest =>
      intro x
      simp only [dedupSorted]
      split_ifs with hab
      · subst hab
        rw [ih x]
        simp
      · simp only [List.mem_cons, ih x]

theorem dedupSorted_length_le (l : List ℕ) : (dedupSorted l).length ≤ l.length := by
  induction l with
  | nil => simp [dedupSorted]
  | cons a tl ih =>
    cases tl with
    | nil => simp [dedupSorted]
    | cons b rest =>
      simp only [dedupSorted]
      split_ifs
      · exact le_trans ih (Nat.le_succ _)
      · simp only [List.length_cons]
        exact Nat.succ_le_succ ih

theorem dedupSorted_strictMono {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (dedupSorted l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [dedupSorted]
  | cons a tl ih =>
    cases tl with
    | nil => simp [dedupSorted]
    | cons b rest =>
      simp only [dedupSorted]
      have htl : (b :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hl).2
      split_ifs with hab
      · exact ih htl
      · rw [List.pairwise_cons]
        refine ⟨fun z hz ↦ ?_, ih htl⟩
        have hz' : z ∈ b :: rest := (dedupSorted_mem z).mp hz
        have hle : a ≤ z := (List.pairwise_cons.mp hl).1 z hz'
        have hab_lt : a < b :=
          lt_of_le_of_ne ((List.pairwise_cons.mp hl).1 b (List.mem_cons_self ..)) hab
        rcases List.mem_cons.mp hz' with rfl | hrest
        · exact hab_lt
        · exact lt_of_lt_of_le hab_lt ((List.pairwise_cons.mp htl).1 z hrest)

/-- Merge two sorted lists of natural numbers while deduplicating in linear time. -/
def mergeDedup : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: mergeDedup xs (y :: ys)
    else if y < x then y :: mergeDedup (x :: xs) ys
    else x :: mergeDedup xs ys

theorem mergeDedup_mem (xs ys : List ℕ) :
    ∀ z, z ∈ mergeDedup xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs generalizing ys with
  | nil => intro z; simp [mergeDedup]
  | cons x xs ihx =>
    induction ys with
    | nil => intro z; simp [mergeDedup]
    | cons y ys ihy =>
      intro z
      simp only [mergeDedup]
      split_ifs with hxy hyx
      · simp only [List.mem_cons, ihx (y :: ys) z, or_assoc]
      · simp only [List.mem_cons, ihy z]
        tauto
      · have hEq : x = y := by omega
        subst hEq
        simp only [List.mem_cons, ihx ys z]
        tauto

theorem mergeDedup_length_le (xs ys : List ℕ) :
    (mergeDedup xs ys).length ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [mergeDedup]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [mergeDedup]
    | cons y ys ihy =>
      simp only [mergeDedup]
      split_ifs
      · have := ihx (y :: ys); simp only [List.length_cons] at this ⊢; omega
      · simp only [List.length_cons] at ihy ⊢; omega
      · have := ihx ys; simp only [List.length_cons] at this ⊢; omega

theorem mergeDedup_strictMono {xs ys : List ℕ}
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·)) :
    (mergeDedup xs ys).Pairwise (· < ·) := by
  induction xs generalizing ys with
  | nil => simpa [mergeDedup] using hys
  | cons x xs ihx =>
    induction ys with
    | nil => simpa [mergeDedup] using hxs
    | cons y ys ihy =>
      simp only [mergeDedup]
      split_ifs with hxy hyx
      · rw [List.pairwise_cons]
        refine ⟨fun z hz ↦ ?_, ihx (List.pairwise_cons.mp hxs).2 hys⟩
        rcases (mergeDedup_mem xs (y :: ys) z).mp hz with h1 | h2
        · exact (List.pairwise_cons.mp hxs).1 z h1
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact hxy
          · exact lt_trans hxy ((List.pairwise_cons.mp hys).1 z h2')
      · rw [List.pairwise_cons]
        refine ⟨fun z hz ↦ ?_, ihy (List.pairwise_cons.mp hys).2⟩
        rcases (mergeDedup_mem (x :: xs) ys z).mp hz with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact hyx
          · exact lt_trans hyx ((List.pairwise_cons.mp hxs).1 z h1')
        · exact (List.pairwise_cons.mp hys).1 z h2
      · have hEq : x = y := by omega
        subst hEq
        rw [List.pairwise_cons]
        refine ⟨fun z hz ↦ ?_, ihx (List.pairwise_cons.mp hxs).2 (List.pairwise_cons.mp hys).2⟩
        rcases (mergeDedup_mem xs ys z).mp hz with h1 | h2
        · exact (List.pairwise_cons.mp hxs).1 z h1
        · exact (List.pairwise_cons.mp hys).1 z h2

/-- Binary search index `lowerBound (fun k ↦ ys[k] < q) 0 ys.size` using upstream
`Cslib.Algorithms.Lean.lowerBound`, charged `Nat.log 2 ys.size + 1` steps. -/
def arrayLowerBound (ys : Array ℕ) (q : ℕ) : TimeM Resource ℕ := do
  tickTime (Nat.log 2 ys.size + 1)
  let pred : ℕ → Bool := fun k ↦ if h : k < ys.size then decide (ys[k] < q) else false
  pure (Cslib.Algorithms.Lean.lowerBound pred 0 ys.size)

theorem arrayLowerBound_spec {ys : Array ℕ} (hstrict : ys.toList.Pairwise (· < ·)) (q : ℕ) :
    let pos := (arrayLowerBound ys q).ret
    pos ≤ ys.size ∧
    (∀ k (hk : k < ys.size), k < pos ↔ ys[k] < q) ∧
    (arrayLowerBound ys q).time.time = Nat.log 2 ys.size + 1 ∧
    (arrayLowerBound ys q).time.peakSpace = 0 := by
  simp only [arrayLowerBound, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
    time_tickTime, Resource.add_time, Resource.add_peakSpace, Resource.zero_time,
    Resource.zero_peakSpace, Nat.add_zero, Nat.max_zero]
  set t : ℕ → Bool := fun k ↦ if h : k < ys.size then decide (ys[k] < q) else false
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < ys.size → t m' = true → t m = true := by
    intro m m' _ hmm' hm' htm'
    have hm : m < ys.size := lt_of_le_of_lt hmm' hm'
    simp only [t, hm', ↓reduceDIte, decide_eq_true_eq] at htm'
    simp only [t, hm, ↓reduceDIte, decide_eq_true_eq]
    rcases lt_or_eq_of_le hmm' with hlt | rfl
    · exact lt_trans (List.pairwise_iff_getElem.mp hstrict m m' hm hm' hlt) htm'
    · exact htm'
  have hspec := Cslib.Algorithms.Lean.lowerBound_spec t (lo := 0) (hi := ys.size) hmono
  have hle : Cslib.Algorithms.Lean.lowerBound t 0 ys.size ≤ ys.size := by
    simpa using hspec.2.1
  refine ⟨hle, fun k hk ↦ ⟨fun hkl ↦ ?_, fun hlt ↦ ?_⟩, trivial, trivial⟩
  · have ht := hspec.2.2.1 k (Nat.zero_le _) hkl
    simpa [t, hk] using ht
  · by_contra hge
    have ht := hspec.2.2.2 k (Nat.le_of_not_lt hge) hk
    simp only [t, hk, ↓reduceDIte, decide_eq_false_iff_not] at ht
    exact ht hlt

/-- A 2-D coordinate-compressed range tree (`main.tex:811-831`): an outer balanced binary tree on
`x ∈ [lo, hi)`, where each node stores the sorted array `ys` of distinct `y`-coordinates occurring
in its `x`-interval together with a 1-D max-segment tree `inner` indexed by `ys`. -/
inductive RangeTree2D where
  /-- Empty 2-D range tree. -/
  | empty
  /-- Outer node covering `x ∈ [lo, hi)` with sorted unique `y`-coordinates `ys` and inner 1-D
  max-segment tree `inner`. -/
  | node (lo hi : ℕ) (ys : Array ℕ) (inner : SegTree1D) (left right : RangeTree2D)
  deriving Repr

/-- Total working memory (in words) of a `RangeTree2D`: each node stores `1` outer header +
`ys.size` compressed keys + `inner.nodeCount` inner segment-tree nodes. -/
@[expose] def RangeTree2D.space : RangeTree2D → ℕ
  | .empty => 0
  | .node _ _ ys inner l r => 1 + ys.size + inner.nodeCount + l.space + r.space

/-- Total stored `y`-keys across all outer nodes (used for the `Ω(M log M)` lower bound). -/
@[expose] def RangeTree2D.totalStoredKeys : RangeTree2D → ℕ
  | .empty => 0
  | .node _ _ ys _ l r => ys.size + l.totalStoredKeys + r.totalStoredKeys

/-- Outer height of a `RangeTree2D`. -/
@[expose] def RangeTree2D.outerHeight : RangeTree2D → ℕ
  | .empty => 0
  | .node _ _ _ _ l r => 1 + max l.outerHeight r.outerHeight

/-- Maximum inner array length `ys.size` across all nodes of a `RangeTree2D`. -/
@[expose] def RangeTree2D.maxInnerSize : RangeTree2D → ℕ
  | .empty => 0
  | .node _ _ ys _ l r => max ys.size (max l.maxInnerSize r.maxInnerSize)

/-- Sorted deduplicated `y`-coordinates at the root of a `RangeTree2D`. -/
@[expose] def RangeTree2D.rootYs : RangeTree2D → List ℕ
  | .empty => []
  | .node _ _ ys _ _ _ => ys.toList

private theorem RangeTree2D.rootYs_node (lo hi : ℕ) (ys : Array ℕ) (inner : SegTree1D)
    (l r : RangeTree2D) : (RangeTree2D.node lo hi ys inner l r).rootYs = ys.toList := rfl

private theorem RangeTree2D.space_node (lo hi : ℕ) (ys : Array ℕ) (inner : SegTree1D)
    (l r : RangeTree2D) :
    (RangeTree2D.node lo hi ys inner l r).space =
      1 + ys.size + inner.nodeCount + l.space + r.space := rfl

private theorem RangeTree2D.totalStoredKeys_node (lo hi : ℕ) (ys : Array ℕ) (inner : SegTree1D)
    (l r : RangeTree2D) :
    (RangeTree2D.node lo hi ys inner l r).totalStoredKeys =
      ys.size + l.totalStoredKeys + r.totalStoredKeys := rfl

/-- Build a 2-D range tree over `x ∈ [lo, hi)` given the sorted unique `y`-list `colYs x` for
each `x`. Returns the tree bottom-up by merging child `y`-lists (`O(M log M)` build time). -/
def RangeTree2D.build (colYs : ℕ → List ℕ) (lo hi : ℕ) : RangeTree2D :=
  if h : hi ≤ lo then .empty
  else if h1 : lo + 1 = hi then
    let ys := (colYs lo).toArray
    .node lo hi ys (SegTree1D.build 0 ys.size) .empty .empty
  else
    let mid := (lo + hi) / 2
    have hL : mid - lo < hi - lo := by omega
    have hR : hi - mid < hi - lo := by omega
    let l := RangeTree2D.build colYs lo mid
    let r := RangeTree2D.build colYs mid hi
    let ys := (mergeDedup l.rootYs r.rootYs).toArray
    .node lo hi ys (SegTree1D.build 0 ys.size) l r
termination_by hi - lo

/-- Semantic well-formedness invariant: `rt` stores exact 2-D point values `F : ℕ → ℕ → ℕ` on all
supported points `{(x, y) | lo ≤ x < hi ∧ y ∈ colYs x}` (and `0` elsewhere). -/
def RangeTree2D.WellFormed (colYs : ℕ → List ℕ) (lo hi : ℕ) (F : ℕ → ℕ → ℕ) :
    RangeTree2D → Prop
  | .empty => hi ≤ lo
  | .node lo' hi' ys inner l r =>
    lo = lo' ∧ hi = hi' ∧ lo < hi ∧
    ys.toList.Pairwise (· < ·) ∧
    (∀ y, y ∈ ys.toList ↔ ∃ x, lo ≤ x ∧ x < hi ∧ y ∈ colYs x) ∧
    inner.WellFormed 0 ys.size
      (fun k ↦ if hk : k < ys.size then (Finset.Ico lo hi).sup (fun x ↦ F x ys[k]) else 0) ∧
    inner.height ≤ Nat.clog 2 ys.size + 1 ∧
    if lo + 1 = hi then l = .empty ∧ r = .empty
    else
      let mid := (lo + hi) / 2
      l.WellFormed colYs lo mid F ∧ r.WellFormed colYs mid hi F

theorem RangeTree2D.build_wellFormed {colYs : ℕ → List ℕ}
    (hcol : ∀ x, (colYs x).Pairwise (· < ·)) (lo hi : ℕ) :
    (RangeTree2D.build colYs lo hi).WellFormed colYs lo hi (fun _ _ ↦ 0) := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind n ih =>
    subst hn
    rw [RangeTree2D.build]
    by_cases hle : hi ≤ lo
    · simp only [hle, ↓reduceDIte]
      exact hle
    · by_cases h1 : lo + 1 = hi
      · simp only [hle, h1, ↓reduceDIte]
        refine ⟨rfl, rfl, by omega, by simpa using hcol lo, fun y ↦ ?_, ?_, ?_, by simp [h1]⟩
        · constructor
          · intro hy; exact ⟨lo, le_rfl, by omega, hy⟩
          · rintro ⟨x, hx1, hx2, hy⟩
            have hx : x = lo := by omega
            exact hx ▸ hy
        · have hwf := SegTree1D.build_wellFormed 0 (colYs lo).toArray.size
          exact SegTree1D.wellFormed_congr hwf fun k _ ↦ by
            split_ifs
            · exact (sup_zero _).symm
            · rfl
        · simpa using SegTree1D.build_height_le 0 (colYs lo).toArray.size
      · simp only [hle, h1, ↓reduceDIte]
        set mid := (lo + hi) / 2
        have hL := ih (mid - lo) (by omega) lo mid rfl
        have hR := ih (hi - mid) (by omega) mid hi rfl
        have hroot_strict : ∀ (a b : ℕ), a < b →
            (RangeTree2D.build colYs a b).WellFormed colYs a b (fun _ _ ↦ 0) →
            (RangeTree2D.build colYs a b).rootYs.Pairwise (· < ·) ∧
            (∀ y, y ∈ (RangeTree2D.build colYs a b).rootYs ↔
              ∃ x, a ≤ x ∧ x < b ∧ y ∈ colYs x) := by
          intro a b hab hwf
          cases ht : RangeTree2D.build colYs a b with
          | empty => rw [ht] at hwf; exact absurd hwf (not_le_of_gt hab)
          | node _ _ ys _ _ _ =>
            rw [ht] at hwf
            exact ⟨hwf.2.2.2.1, hwf.2.2.2.2.1⟩
        have hLs := hroot_strict lo mid (by omega) hL
        have hRs := hroot_strict mid hi (by omega) hR
        set ys := (mergeDedup (RangeTree2D.build colYs lo mid).rootYs
          (RangeTree2D.build colYs mid hi).rootYs).toArray
        refine ⟨rfl, rfl, by omega, ?_, fun y ↦ ?_, ?_, ?_, ?_⟩
        · simpa [ys] using mergeDedup_strictMono hLs.1 hRs.1
        · simp only [ys, mergeDedup_mem, hLs.2, hRs.2]
          constructor
          · rintro (⟨x, h1, h2, hy⟩ | ⟨x, h1, h2, hy⟩)
            · exact ⟨x, h1, by omega, hy⟩
            · exact ⟨x, by omega, h2, hy⟩
          · rintro ⟨x, h1, h2, hy⟩
            by_cases hxm : x < mid
            · exact Or.inl ⟨x, h1, hxm, hy⟩
            · exact Or.inr ⟨x, by omega, h2, hy⟩
        · have hwf := SegTree1D.build_wellFormed 0 ys.size
          exact SegTree1D.wellFormed_congr hwf fun k _ ↦ by
            split_ifs
            · exact (sup_zero _).symm
            · rfl
        · simpa using SegTree1D.build_height_le 0 ys.size
        · simp only [h1, ↓reduceIte]
          exact ⟨hL, hR⟩

/-- Outer height bound for `RangeTree2D.build`. -/
theorem RangeTree2D.build_outerHeight_le (colYs : ℕ → List ℕ) (lo hi : ℕ) :
    (RangeTree2D.build colYs lo hi).outerHeight ≤ Nat.clog 2 (hi - lo) + 1 := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind n ih =>
    subst hn
    rw [RangeTree2D.build]
    by_cases hle : hi ≤ lo
    · simp [hle, RangeTree2D.outerHeight]
    · by_cases h1 : lo + 1 = hi
      · simp only [hle, h1, ↓reduceDIte, RangeTree2D.outerHeight]; omega
      · simp only [hle, h1, ↓reduceDIte]
        set mid := (lo + hi) / 2
        have hL := ih (mid - lo) (by omega) lo mid rfl
        have hR := ih (hi - mid) (by omega) mid hi rfl
        have hge2 : 2 ≤ hi - lo := by omega
        have hcL : Nat.clog 2 (mid - lo) + 1 ≤ Nat.clog 2 (hi - lo) :=
          le_trans (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)
            (clog2_floor_half_le (hi - lo) hge2)
        have hcR : Nat.clog 2 (hi - mid) + 1 ≤ Nat.clog 2 (hi - lo) :=
          le_trans (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)
            (clog2_sub_half_le (hi - lo) hge2)
        simp only [RangeTree2D.outerHeight]
        omega

/-- Shared 3-branch strong induction principle for `RangeTree2D.build colYs lo hi`. -/
private theorem RangeTree2D.build_ind (colYs : ℕ → List ℕ) (P : ℕ → ℕ → RangeTree2D → Prop)
    (hempty : ∀ lo hi, hi ≤ lo → P lo hi .empty)
    (hleaf : ∀ lo hi, ¬(hi ≤ lo) → lo + 1 = hi →
      P lo hi (.node lo hi (colYs lo).toArray (SegTree1D.build 0 (colYs lo).length) .empty .empty))
    (hnode : ∀ lo hi, ¬(hi ≤ lo) → lo + 1 ≠ hi →
      let mid := (lo + hi) / 2
      let l := RangeTree2D.build colYs lo mid
      let r := RangeTree2D.build colYs mid hi
      let ys := mergeDedup l.rootYs r.rootYs
      P lo mid l → P mid hi r →
      P lo hi (.node lo hi ys.toArray (SegTree1D.build 0 ys.length) l r)) :
    ∀ lo hi, P lo hi (RangeTree2D.build colYs lo hi) := by
  intro lo hi
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind n ih =>
    subst hn
    rw [RangeTree2D.build]
    by_cases hle : hi ≤ lo
    · simp only [hle, ↓reduceDIte]
      exact hempty lo hi hle
    · by_cases h1 : lo + 1 = hi
      · simp only [hle, h1, ↓reduceDIte]
        exact hleaf lo hi hle h1
      · simp only [hle, h1, ↓reduceDIte]
        set mid := (lo + hi) / 2
        exact hnode lo hi hle h1 (ih (mid - lo) (by omega) lo mid rfl)
          (ih (hi - mid) (by omega) mid hi rfl)

private theorem RangeTree2D.build_rootYs_length_le (colYs : ℕ → List ℕ) (lo hi : ℕ) :
    (RangeTree2D.build colYs lo hi).rootYs.length ≤
      ∑ x ∈ Finset.Ico lo hi, (colYs x).length := by
  refine RangeTree2D.build_ind colYs
    (fun lo hi t ↦ t.rootYs.length ≤ ∑ x ∈ Finset.Ico lo hi, (colYs x).length)
    (fun lo hi _ ↦ by simp [RangeTree2D.rootYs])
    (fun lo hi _ h1 ↦ by
      have hIco : Finset.Ico lo hi = {lo} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      simp [RangeTree2D.rootYs, hIco])
    (fun lo hi hle h1 hL hR ↦ by
      set mid := (lo + hi) / 2
      have hmerge := mergeDedup_length_le (RangeTree2D.build colYs lo mid).rootYs
        (RangeTree2D.build colYs mid hi).rootYs
      have hsum : ∑ x ∈ Finset.Ico lo hi, (colYs x).length =
          ∑ x ∈ Finset.Ico lo mid, (colYs x).length +
            ∑ x ∈ Finset.Ico mid hi, (colYs x).length := by
        rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive lo mid hi),
          Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
      rw [RangeTree2D.rootYs_node]
      change (mergeDedup (RangeTree2D.build colYs lo mid).rootYs
        (RangeTree2D.build colYs mid hi).rootYs).length ≤ _
      omega) lo hi

/-- Maximum inner array size is bounded by the total number of input points `M`. -/
theorem RangeTree2D.build_maxInnerSize_le (colYs : ℕ → List ℕ) (lo hi : ℕ) :
    (RangeTree2D.build colYs lo hi).maxInnerSize ≤ ∑ x ∈ Finset.Ico lo hi, (colYs x).length := by
  refine RangeTree2D.build_ind colYs
    (fun lo hi t ↦ t.maxInnerSize ≤ ∑ x ∈ Finset.Ico lo hi, (colYs x).length)
    (fun lo hi _ ↦ by simp [RangeTree2D.maxInnerSize])
    (fun lo hi _ h1 ↦ by
      have hIco : Finset.Ico lo hi = {lo} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      simp [RangeTree2D.maxInnerSize, hIco])
    (fun lo hi hle h1 hL hR ↦ by
      set mid := (lo + hi) / 2
      have hrootL := RangeTree2D.build_rootYs_length_le colYs lo mid
      have hrootR := RangeTree2D.build_rootYs_length_le colYs mid hi
      have hmerge := mergeDedup_length_le (RangeTree2D.build colYs lo mid).rootYs
        (RangeTree2D.build colYs mid hi).rootYs
      have hsum : ∑ x ∈ Finset.Ico lo hi, (colYs x).length =
          ∑ x ∈ Finset.Ico lo mid, (colYs x).length +
            ∑ x ∈ Finset.Ico mid hi, (colYs x).length := by
        rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive lo mid hi),
          Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
      simp only [RangeTree2D.maxInnerSize, List.size_toArray]
      omega) lo hi

/-- Exact outer-tree node count plus inner-tree space bound:
`space ≤ 2 * (hi - lo) - 1 + 3 * M * (Nat.clog 2 (hi - lo) + 1)` when `lo < hi`. -/
theorem RangeTree2D.build_space_le_exact (colYs : ℕ → List ℕ) (lo hi : ℕ) :
    (RangeTree2D.build colYs lo hi).space ≤
      (if lo < hi then 2 * (hi - lo) - 1 else 0) +
        3 * (∑ x ∈ Finset.Ico lo hi, (colYs x).length) * (Nat.clog 2 (hi - lo) + 1) := by
  refine RangeTree2D.build_ind colYs
    (fun lo hi t ↦ t.space ≤ (if lo < hi then 2 * (hi - lo) - 1 else 0) +
      3 * (∑ x ∈ Finset.Ico lo hi, (colYs x).length) * (Nat.clog 2 (hi - lo) + 1))
    (fun lo hi hle ↦ by simp [RangeTree2D.space, show ¬(lo < hi) by omega])
    (fun lo hi hle h1 ↦ by
      have hIco : Finset.Ico lo hi = {lo} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      have hnc_le := SegTree1D.build_nodeCount_le 0 (colYs lo).length
      have h3 : 3 * (colYs lo).length ≤ 3 * (colYs lo).length * (Nat.clog 2 (hi - lo) + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      simp only [RangeTree2D.space, hIco, Finset.sum_singleton, List.size_toArray,
        show lo < hi by omega, ↓reduceIte]
      omega)
    (fun lo hi hle h1 hL hR ↦ by
      set mid := (lo + hi) / 2
      set ML := ∑ x ∈ Finset.Ico lo mid, (colYs x).length
      set MR := ∑ x ∈ Finset.Ico mid hi, (colYs x).length
      have hge2 : 2 ≤ hi - lo := by omega
      have hcL : Nat.clog 2 (mid - lo) + 1 ≤ Nat.clog 2 (hi - lo) :=
        le_trans (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)
          (clog2_floor_half_le (hi - lo) hge2)
      have hcR : Nat.clog 2 (hi - mid) + 1 ≤ Nat.clog 2 (hi - lo) :=
        le_trans (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)
          (clog2_sub_half_le (hi - lo) hge2)
      have hsum : ∑ x ∈ Finset.Ico lo hi, (colYs x).length = ML + MR := by
        rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive lo mid hi),
          Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
      have hmerge := mergeDedup_length_le (RangeTree2D.build colYs lo mid).rootYs
        (RangeTree2D.build colYs mid hi).rootYs
      have hrootL := RangeTree2D.build_rootYs_length_le colYs lo mid
      have hrootR := RangeTree2D.build_rootYs_length_le colYs mid hi
      set mSize := (mergeDedup (RangeTree2D.build colYs lo mid).rootYs
        (RangeTree2D.build colYs mid hi).rootYs).length
      have hmSize : mSize ≤ ML + MR := by omega
      have hnc_le : (SegTree1D.build 0 mSize).nodeCount ≤ 2 * mSize := by
        simpa using SegTree1D.build_nodeCount_le 0 mSize
      have hmulL : 3 * ML * (Nat.clog 2 (mid - lo) + 1) ≤ 3 * ML * Nat.clog 2 (hi - lo) :=
        Nat.mul_le_mul_left _ hcL
      have hmulR : 3 * MR * (Nat.clog 2 (hi - mid) + 1) ≤ 3 * MR * Nat.clog 2 (hi - lo) :=
        Nat.mul_le_mul_left _ hcR
      simp only [show lo < mid by omega, ↓reduceIte] at hL
      simp only [show mid < hi by omega, ↓reduceIte] at hR
      change (RangeTree2D.build colYs lo mid).space ≤
        (2 * (mid - lo) - 1) + 3 * ML * (Nat.clog 2 (mid - lo) + 1) at hL
      change (RangeTree2D.build colYs mid hi).space ≤
        (2 * (hi - mid) - 1) + 3 * MR * (Nat.clog 2 (hi - mid) + 1) at hR
      rw [RangeTree2D.space_node]
      simp only [List.size_toArray, show lo < hi by omega, ↓reduceIte, hsum]
      change 1 + mSize + (SegTree1D.build 0 mSize).nodeCount +
          (RangeTree2D.build colYs lo mid).space + (RangeTree2D.build colYs mid hi).space ≤ _
      have hdist : 3 * (ML + MR) * (Nat.clog 2 (hi - lo) + 1) =
          3 * ML * Nat.clog 2 (hi - lo) + 3 * MR * Nat.clog 2 (hi - lo) + 3 * (ML + MR) := by
        ring
      omega) lo hi

/-- **Upper bound on 2-D range tree space (`O(M log M + K)`)**:
`space ≤ 2 * (hi - lo) + 3 * M * (Nat.clog 2 (hi - lo) + 1)`. -/
theorem RangeTree2D.build_space_le (colYs : ℕ → List ℕ) (lo hi : ℕ) :
    (RangeTree2D.build colYs lo hi).space ≤
      2 * (hi - lo) + 3 * (∑ x ∈ Finset.Ico lo hi, (colYs x).length) *
        (Nat.clog 2 (hi - lo) + 1) := by
  have h := RangeTree2D.build_space_le_exact colYs lo hi
  split_ifs at h <;> omega

/-- **Exact `Ω(M log M)` space lower bound for 2-D range trees** (documenting the space-analysis
discrepancy at `main.tex:1157-1158`): on `M = 2^k` diagonal points `(0, 0), …, (2^k - 1, 2^k - 1)`,
the 2-D range tree stores `(k + 1) * 2^k = M * (log₂ M + 1)` inner keys across its `k + 1` levels,
hence `space ≥ (k + 1) * 2^k` (not `O(M)`). -/
theorem rangeTree2D_space_lower_bound (k : ℕ) :
    let rt := RangeTree2D.build (fun x ↦ [x]) 0 (2 ^ k)
    rt.totalStoredKeys = (k + 1) * 2 ^ k ∧ (k + 1) * 2 ^ k ≤ rt.space := by
  have hgen : ∀ (d lo : ℕ),
      (RangeTree2D.build (fun x ↦ [x]) lo (lo + 2 ^ d)).rootYs = List.range' lo (2 ^ d) ∧
      (RangeTree2D.build (fun x ↦ [x]) lo (lo + 2 ^ d)).totalStoredKeys = (d + 1) * 2 ^ d := by
    intro d
    induction d with
    | zero =>
      intro lo
      rw [RangeTree2D.build]
      have hnotle : ¬(lo + 2 ^ 0 ≤ lo) := by simp
      have h1 : lo + 1 = lo + 2 ^ 0 := by simp
      simp [hnotle, h1, RangeTree2D.rootYs, RangeTree2D.totalStoredKeys]
    | succ d ih =>
      intro lo
      rw [RangeTree2D.build]
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hnotle : ¬(lo + 2 ^ (d + 1) ≤ lo) := by omega
      have hnot1 : lo + 1 ≠ lo + 2 ^ (d + 1) := by omega
      have hmid : (lo + (lo + 2 ^ (d + 1))) / 2 = lo + 2 ^ d := by omega
      have hhi : lo + 2 ^ (d + 1) = (lo + 2 ^ d) + 2 ^ d := by omega
      simp only [hnotle, hnot1, ↓reduceDIte, hmid]
      have hL := ih lo
      have hR := ih (lo + 2 ^ d)
      rw [hhi]
      have hmerge_range : mergeDedup (List.range' lo (2 ^ d)) (List.range' (lo + 2 ^ d) (2 ^ d)) =
          List.range' lo (2 ^ d + 2 ^ d) := by
        have haux : ∀ (a m n : ℕ),
            mergeDedup (List.range' a m) (List.range' (a + m) n) = List.range' a (m + n) := by
          intro a m
          induction m generalizing a with
          | zero => intro n; simp [mergeDedup, List.range']
          | succ m ihm =>
            intro n
            cases n with
            | zero => simp [mergeDedup, List.range']
            | succ n =>
              rw [List.range'_succ, List.range'_succ, mergeDedup]
              have hlt : a < a + (m + 1) := by omega
              simp only [hlt, ↓reduceIte]
              have hshift : a + (m + 1) = (a + 1) + m := by omega
              rw [← List.range'_succ, hshift, ihm (a + 1) (n + 1), Nat.succ_add, List.range'_succ]
        exact haux lo (2 ^ d) (2 ^ d)
      rw [RangeTree2D.rootYs_node, RangeTree2D.totalStoredKeys_node]
      simp only [List.size_toArray]
      change mergeDedup (RangeTree2D.build (fun x ↦ [x]) lo (lo + 2 ^ d)).rootYs
          (RangeTree2D.build (fun x ↦ [x]) (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)).rootYs =
          List.range' lo (2 ^ (d + 1)) ∧ _
      rw [hL.1, hR.1, hmerge_range, hL.2, hR.2, List.length_range', ← hpow]
      refine ⟨rfl, ?_⟩
      ring
  have hle_space : ∀ rt : RangeTree2D, rt.totalStoredKeys ≤ rt.space := by
    intro rt
    induction rt with
    | empty => simp [RangeTree2D.totalStoredKeys, RangeTree2D.space]
    | node _ _ ys inner l r ihl ihr =>
      simp only [RangeTree2D.totalStoredKeys, RangeTree2D.space]
      omega
  have h0 := hgen k 0
  simp only [Nat.zero_add] at h0
  exact ⟨h0.2, h0.2 ▸ hle_space _⟩

/-! ### 2-D Dominance Query (`query2D`) and Point-Max Update (`update2D`) -/

/-- Query the inner 1-D segment tree of a single outer node for `y < yHi`. -/
private def queryInner (ys : Array ℕ) (inner : SegTree1D) (yHi : ℕ) : TimeM Resource ℕ := do
  let pos ← arrayLowerBound ys yHi
  inner.queryPrefix pos

/-- 2-D dominance max query over all supported points `(x, y)` with `x < xHi ∧ y < yHi`
(`main.tex:815, 861, 871`). -/
def RangeTree2D.query2D : RangeTree2D → ℕ → ℕ → TimeM Resource ℕ
  | .empty, _, _ => pure 0
  | .node lo hi ys inner l r, xHi, yHi => do
    tickTime 1
    if xHi ≤ lo then pure 0
    else if hi ≤ xHi then
      queryInner ys inner yHi
    else
      let mid := (lo + hi) / 2
      if xHi ≤ mid then
        l.query2D xHi yHi
      else do
        let lv ← match l with
          | .empty => pure 0
          | .node _ _ lys linner _ _ => queryInner lys linner yHi
        let rv ← r.query2D xHi yHi
        pure (max lv rv)

/-- 2-D point-max update at `(x, y)` with value `val` (`main.tex:817, 863, 873`). -/
def RangeTree2D.update2D : RangeTree2D → ℕ → ℕ → ℕ → TimeM Resource RangeTree2D
  | .empty, _, _, _ => pure .empty
  | .node lo hi ys inner l r, x, y, val => do
    tickTime 1
    let pos ← arrayLowerBound ys y
    let inner' ←
      if pos < ys.size then inner.updateMax pos val else pure inner
    if lo + 1 = hi then
      pure (.node lo hi ys inner' l r)
    else
      let mid := (lo + hi) / 2
      if x < mid then do
        let l' ← l.update2D x y val
        pure (.node lo hi ys inner' l' r)
      else do
        let r' ← r.update2D x y val
        pure (.node lo hi ys inner' l r')

private theorem queryInner_ret {lo hi : ℕ} {colYs : ℕ → List ℕ} {F : ℕ → ℕ → ℕ}
    {ys : Array ℕ} {inner : SegTree1D}
    (hstrict : ys.toList.Pairwise (· < ·))
    (hys : ∀ y, y ∈ ys.toList ↔ ∃ x, lo ≤ x ∧ x < hi ∧ y ∈ colYs x)
    (hF_zero : ∀ x y, y ∉ colYs x → F x y = 0)
    (hinner : inner.WellFormed 0 ys.size
      (fun k ↦ if hk : k < ys.size then (Finset.Ico lo hi).sup (fun x ↦ F x ys[k]) else 0))
    (yHi : ℕ) :
    (queryInner ys inner yHi).ret =
      (Finset.Ico lo hi).sup (fun x ↦ (Finset.Ico 0 yHi).sup (fun y ↦ F x y)) := by
  simp only [queryInner, TimeM.ret_bind]
  rw [SegTree1D.queryPrefix_ret hinner]
  have hlb := arrayLowerBound_spec hstrict yHi
  set pos := (arrayLowerBound ys yHi).ret
  rw [min_eq_right hlb.1]
  apply le_antisymm
  · refine Finset.sup_le fun k hk ↦ ?_
    have hk_lt : k < pos := (Finset.mem_Ico.mp hk).2
    have hk_sz : k < ys.size := lt_of_lt_of_le hk_lt hlb.1
    simp only [hk_sz, ↓reduceDIte]
    have hy_lt : ys[k] < yHi := (hlb.2.1 k hk_sz).mp hk_lt
    refine Finset.sup_le fun x hx ↦ ?_
    exact le_trans (Finset.le_sup (f := fun y ↦ F x y) (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hy_lt⟩))
      (Finset.le_sup (f := fun x' ↦ (Finset.Ico 0 yHi).sup (fun y ↦ F x' y)) hx)
  · refine Finset.sup_le fun x hx ↦ Finset.sup_le fun y hy ↦ ?_
    by_cases hmem : y ∈ colYs x
    · have hy_ys : y ∈ ys.toList := (hys y).mpr ⟨x, (Finset.mem_Ico.mp hx).1,
        (Finset.mem_Ico.mp hx).2, hmem⟩
      obtain ⟨k, hk_sz, hysk⟩ := List.mem_iff_getElem.mp hy_ys
      have hk_sz' : k < ys.size := by simpa using hk_sz
      have hysk' : ys[k] = y := hysk
      have hk_pos : k < pos := (hlb.2.1 k hk_sz').mpr (hysk'.symm ▸ (Finset.mem_Ico.mp hy).2)
      have hle1 : F x y ≤ (Finset.Ico lo hi).sup (fun x' ↦ F x' ys[k]) :=
        calc F x y = F x ys[k] := by rw [hysk']
        _ ≤ (Finset.Ico lo hi).sup (fun x' ↦ F x' ys[k]) :=
          Finset.le_sup (f := fun x' ↦ F x' ys[k]) hx
      have hle2 := Finset.le_sup
        (f := fun k' ↦ if hk' : k' < ys.size then
          (Finset.Ico lo hi).sup (fun x' ↦ F x' ys[k']) else 0)
        (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hk_pos⟩)
      simp only [hk_sz', ↓reduceDIte] at hle2
      exact le_trans hle1 hle2
    · rw [hF_zero x y hmem]
      exact Nat.zero_le _

/-- Functional correctness of `RangeTree2D.query2D`: returns the exact 2-D dominance maximum
`max { F x y | lo ≤ x < min hi xHi ∧ y < yHi }`. -/
theorem RangeTree2D.query2D_ret {colYs : ℕ → List ℕ} {lo hi : ℕ} {F : ℕ → ℕ → ℕ}
    {rt : RangeTree2D}
    (hwf : rt.WellFormed colYs lo hi F)
    (hF_zero : ∀ x y, y ∉ colYs x → F x y = 0)
    (xHi yHi : ℕ) :
    (rt.query2D xHi yHi).ret =
      (Finset.Ico lo (min hi xHi)).sup (fun x ↦ (Finset.Ico 0 yHi).sup (fun y ↦ F x y)) := by
  induction rt generalizing lo hi with
  | empty =>
    have hle : hi ≤ lo := hwf
    have hmin : min hi xHi ≤ lo := le_trans (min_le_left _ _) hle
    simp [RangeTree2D.query2D, Finset.Ico_eq_empty_of_le hmin]
  | node lo' hi' ys inner l r ihl ihr =>
    rcases hwf with ⟨rfl, rfl, hlt, hstrict, hys, hinner, _, hch⟩
    simp only [RangeTree2D.query2D, TimeM.ret_bind]
    split_ifs with hxlo hhix hxmid
    · have hmin : min hi xHi ≤ lo := le_trans (min_le_right _ _) hxlo
      simp [Finset.Ico_eq_empty_of_le hmin]
    · rw [min_eq_left hhix]
      exact queryInner_ret hstrict hys hF_zero hinner yHi
    · have hnot1 : lo + 1 ≠ hi := by omega
      simp only [hnot1, ↓reduceIte] at hch
      rw [ihl hch.1]
      have h1 : min ((lo + hi) / 2) xHi = xHi := min_eq_right hxmid
      have h2 : min hi xHi = xHi := min_eq_right (by omega)
      rw [h1, h2]
    · have hnot1 : lo + 1 ≠ hi := by omega
      simp only [hnot1, ↓reduceIte] at hch
      set mid := (lo + hi) / 2
      cases hl_eq : l with
      | empty =>
        rw [hl_eq] at hch
        have : mid ≤ lo := hch.1
        omega
      | node llo lhi lys linner ll lr =>
        rw [hl_eq] at hch
        rcases hch.1 with ⟨rfl, rfl, _, hlstrict, hlys, hlinner, _, _⟩
        simp only [TimeM.ret_bind, TimeM.ret_pure]
        rw [queryInner_ret hlstrict hlys hF_zero hlinner yHi, ihr hch.2]
        have hmin1 : min hi xHi = xHi := min_eq_right (by omega)
        rw [hmin1]
        have hunion : Finset.Ico lo xHi = Finset.Ico lo mid ∪ Finset.Ico mid xHi :=
          (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
        rw [hunion, Finset.sup_union]

/-- `O(log² M)` time bound for `RangeTree2D.query2D`. -/
theorem RangeTree2D.query2D_time_space {colYs : ℕ → List ℕ} {lo hi : ℕ} {F : ℕ → ℕ → ℕ}
    {rt : RangeTree2D}
    (hwf : rt.WellFormed colYs lo hi F) (xHi yHi : ℕ) :
    (rt.query2D xHi yHi).time.time ≤
      rt.outerHeight * (1 + (Nat.log 2 rt.maxInnerSize + 1) +
        (Nat.clog 2 rt.maxInnerSize + 1)) ∧
    (rt.query2D xHi yHi).time.peakSpace = 0 := by
  have hQI : ∀ (ys : Array ℕ) (inner : SegTree1D),
      inner.height ≤ Nat.clog 2 ys.size + 1 →
      (queryInner ys inner yHi).time.time ≤
        (Nat.log 2 ys.size + 1) + (Nat.clog 2 ys.size + 1) ∧
      (queryInner ys inner yHi).time.peakSpace = 0 := by
    intro ys inner hh
    simp only [queryInner, TimeM.time_bind, Resource.add_time, Resource.add_peakSpace]
    have hq := SegTree1D.queryPrefix_time_space inner (arrayLowerBound ys yHi).ret
    have hlb_t : (arrayLowerBound ys yHi).time.time = Nat.log 2 ys.size + 1 := by
      simp [arrayLowerBound]
    have hlb_s : (arrayLowerBound ys yHi).time.peakSpace = 0 := by
      simp [arrayLowerBound]
    exact ⟨by omega, by rw [hlb_s, hq.2]; rfl⟩
  induction rt generalizing lo hi with
  | empty => simp [RangeTree2D.query2D, RangeTree2D.outerHeight]
  | node lo' hi' ys inner l r ihl ihr =>
    rcases hwf with ⟨rfl, rfl, hlt, _, _, _, hih, hch⟩
    set K := max ys.size (max l.maxInnerSize r.maxInnerSize)
    set B := 1 + (Nat.log 2 K + 1) + (Nat.clog 2 K + 1)
    have hB : B = 1 + (Nat.log 2 K + 1) + (Nat.clog 2 K + 1) := rfl
    have hysK : ys.size ≤ K := le_max_left _ _
    have hlK : l.maxInnerSize ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
    have hrK : r.maxInnerSize ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    simp only [RangeTree2D.query2D, RangeTree2D.outerHeight, RangeTree2D.maxInnerSize,
      TimeM.time_bind, time_tickTime, Resource.add_time, Resource.add_peakSpace, Nat.zero_max]
    split_ifs with hxlo hhix hxmid
    · simp only [TimeM.time_pure, Resource.zero_time, Resource.zero_peakSpace, Nat.add_zero]
      refine ⟨?_, trivial⟩
      have hmul : B ≤ (1 + max l.outerHeight r.outerHeight) * B :=
        Nat.le_mul_of_pos_left B (by omega)
      change 1 ≤ (1 + max l.outerHeight r.outerHeight) * B
      omega
    · have hq := hQI ys inner hih
      have hlog : Nat.log 2 ys.size ≤ Nat.log 2 K := Nat.log_mono_right hysK
      have hclog : Nat.clog 2 ys.size ≤ Nat.clog 2 K := Nat.clog_mono_right 2 hysK
      refine ⟨?_, hq.2⟩
      have hmul : B ≤ (1 + max l.outerHeight r.outerHeight) * B :=
        Nat.le_mul_of_pos_left B (by omega)
      change 1 + (queryInner ys inner yHi).time.time ≤ (1 + max l.outerHeight r.outerHeight) * B
      omega
    · have hnot1 : lo + 1 ≠ hi := by omega
      simp only [hnot1, ↓reduceIte] at hch
      have hL := ihl hch.1
      have hlog : Nat.log 2 l.maxInnerSize ≤ Nat.log 2 K := Nat.log_mono_right hlK
      have hclog : Nat.clog 2 l.maxInnerSize ≤ Nat.clog 2 K := Nat.clog_mono_right 2 hlK
      have hL_le : (l.query2D xHi yHi).time.time ≤ l.outerHeight * B :=
        le_trans hL.1 (Nat.mul_le_mul_left _ (by omega))
      refine ⟨?_, hL.2⟩
      have hmax : l.outerHeight ≤ max l.outerHeight r.outerHeight := le_max_left _ _
      change 1 + (l.query2D xHi yHi).time.time ≤ (1 + max l.outerHeight r.outerHeight) * B
      nlinarith
    · have hnot1 : lo + 1 ≠ hi := by omega
      simp only [hnot1, ↓reduceIte] at hch
      have hR := ihr hch.2
      have hlog : Nat.log 2 r.maxInnerSize ≤ Nat.log 2 K := Nat.log_mono_right hrK
      have hclog : Nat.clog 2 r.maxInnerSize ≤ Nat.clog 2 K := Nat.clog_mono_right 2 hrK
      have hR_le : (r.query2D xHi yHi).time.time ≤ r.outerHeight * B :=
        le_trans hR.1 (Nat.mul_le_mul_left _ (by omega))
      have hmax : r.outerHeight ≤ max l.outerHeight r.outerHeight := le_max_right _ _
      cases hl_eq : l with
      | empty =>
        simp only [TimeM.time_bind, TimeM.time_pure, Resource.add_time, Resource.add_peakSpace,
          Resource.zero_time, Resource.zero_peakSpace, Nat.zero_add, Nat.add_zero, Nat.zero_max,
          Nat.max_zero]
        refine ⟨?_, hR.2⟩
        rw [← hl_eq]
        change 1 + (r.query2D xHi yHi).time.time ≤ (1 + max l.outerHeight r.outerHeight) * B
        nlinarith
      | node llo lhi lys linner ll lr =>
        rw [hl_eq] at hch hlK
        have hq := hQI lys linner hch.1.2.2.2.2.2.2.1
        have hlysK : lys.size ≤ K := le_trans (le_max_left _ _) hlK
        have hlogL : Nat.log 2 lys.size ≤ Nat.log 2 K := Nat.log_mono_right hlysK
        have hclogL : Nat.clog 2 lys.size ≤ Nat.clog 2 K := Nat.clog_mono_right 2 hlysK
        simp only [TimeM.time_bind, TimeM.time_pure, Resource.add_time, Resource.add_peakSpace,
          Resource.zero_time, Resource.zero_peakSpace, Nat.add_zero, Nat.max_zero]
        refine ⟨?_, by rw [hq.2, hR.2]; rfl⟩
        have hq1 := hq.1
        rw [← hl_eq]
        change 1 + ((queryInner lys linner yHi).time.time + (r.query2D xHi yHi).time.time) ≤
          (1 + max l.outerHeight r.outerHeight) * B
        nlinarith

/-- Correctness, space preservation, and `O(log² M)` time bound for `RangeTree2D.update2D`. -/
theorem RangeTree2D.update2D_spec {colYs : ℕ → List ℕ} {lo hi : ℕ} {F : ℕ → ℕ → ℕ}
    {rt : RangeTree2D}
    (hwf : rt.WellFormed colYs lo hi F)
    (x y val : ℕ) (hlo : lo ≤ x) (hhi : x < hi) (hy : y ∈ colYs x) :
    let res := rt.update2D x y val
    let F' : ℕ → ℕ → ℕ := fun x' y' ↦ if x' = x ∧ y' = y then max (F x y) val else F x' y'
    res.ret.WellFormed colYs lo hi F' ∧
    res.ret.space = rt.space ∧
    res.ret.outerHeight = rt.outerHeight ∧
    res.ret.maxInnerSize = rt.maxInnerSize ∧
    res.time.time ≤
      rt.outerHeight * (1 + (Nat.log 2 rt.maxInnerSize + 1) +
        (Nat.clog 2 rt.maxInnerSize + 1)) ∧
    res.time.peakSpace = 0 := by
  induction rt generalizing lo hi with
  | empty =>
    have : hi ≤ lo := hwf
    omega
  | node lo' hi' ys inner l r ihl ihr =>
    rcases hwf with ⟨rfl, rfl, hlt, hstrict, hys, hinner, hih, hch⟩
    set F' : ℕ → ℕ → ℕ := fun x' y' ↦ if x' = x ∧ y' = y then max (F x y) val else F x' y'
    -- Find unique index pos of y in ys
    have hy_mem : y ∈ ys.toList := (hys y).mpr ⟨x, hlo, hhi, hy⟩
    obtain ⟨idx, hidx_lt, hys_idx⟩ := List.mem_iff_getElem.mp hy_mem
    have hidx_sz : idx < ys.size := by simpa using hidx_lt
    have hys_idx' : ys[idx] = y := hys_idx
    have hlb := arrayLowerBound_spec hstrict y
    set pos := (arrayLowerBound ys y).ret
    have hpos_eq : pos = idx := by
      apply le_antisymm
      · by_contra hgt
        have hlt_y : ys[idx] < y := (hlb.2.1 idx hidx_sz).mp (Nat.lt_of_not_le hgt)
        omega
      · by_contra hlt_p
        have hpos_sz : pos < ys.size := lt_of_lt_of_le (Nat.lt_of_not_le hlt_p) (le_of_lt hidx_sz)
        have hys_lt : ys[pos] < ys[idx] :=
          List.pairwise_iff_getElem.mp hstrict pos idx hpos_sz hidx_sz (Nat.lt_of_not_le hlt_p)
        have hlt_pos : pos < pos := (hlb.2.1 pos hpos_sz).mpr (hys_idx' ▸ hys_lt)
        exact Nat.lt_irrefl _ hlt_pos
    have hpos_sz : pos < ys.size := hpos_eq ▸ hidx_sz
    have hys_pos : ys[pos] = y := hpos_eq ▸ hys_idx'
    have hupd := SegTree1D.updateMax_spec hinner pos val (Nat.zero_le _) hpos_sz
    set inner' := (inner.updateMax pos val).ret
    have hinner'_wf : inner'.WellFormed 0 ys.size
        (fun k ↦ if hk : k < ys.size then
          (Finset.Ico lo hi).sup (fun x' ↦ F' x' ys[k]) else 0) := by
      refine SegTree1D.wellFormed_congr hupd.1 fun k hk ↦ ?_
      have hk_sz : k < ys.size := (Finset.mem_Ico.mp hk).2
      by_cases hkp : k = pos
      · subst hkp
        simp only [Function.update_self, hk_sz, ↓reduceDIte, hys_pos]
        apply le_antisymm
        · refine max_le ?_ ?_
          · refine Finset.sup_le fun x' hx' ↦ ?_
            have hle : F x' y ≤ F' x' y := by
              simp only [F']
              split_ifs with hxy
              · rw [hxy.1]; exact Nat.le_max_left (F x y) val
              · exact le_rfl
            exact le_trans hle (Finset.le_sup (f := fun z ↦ F' z y) hx')
          · have hmem : x ∈ Finset.Ico lo hi := Finset.mem_Ico.mpr ⟨hlo, hhi⟩
            have hle : val ≤ F' x y := by simp [F']
            exact le_trans hle (Finset.le_sup (f := fun z ↦ F' z y) hmem)
        · refine Finset.sup_le fun x' hx' ↦ ?_
          simp only [F']
          split_ifs with hxx
          · exact max_le (le_trans (Finset.le_sup (f := fun z ↦ F z y)
              (Finset.mem_Ico.mpr ⟨hlo, hhi⟩)) (le_max_left _ _)) (le_max_right _ _)
          · exact le_trans (Finset.le_sup (f := fun z ↦ F z y) hx') (le_max_left _ _)
      · simp only [Function.update_of_ne hkp, hk_sz, ↓reduceDIte]
        have hy_ne : ys[k] ≠ y := by
          intro heq
          have h1 := List.pairwise_iff_getElem.mp hstrict
          rcases lt_or_gt_of_ne hkp with hlt1 | hgt1
          · have := h1 k pos (by simpa using hk_sz) (by simpa using hpos_sz) hlt1
            simp only [Array.getElem_toList] at this
            omega
          · have := h1 pos k (by simpa using hpos_sz) (by simpa using hk_sz) hgt1
            simp only [Array.getElem_toList] at this
            omega
        refine Finset.sup_congr rfl fun x' _ ↦ ?_
        simp [F', hy_ne]
    set K := max ys.size (max l.maxInnerSize r.maxInnerSize)
    set B := 1 + (Nat.log 2 K + 1) + (Nat.clog 2 K + 1)
    have hB : B = 1 + (Nat.log 2 K + 1) + (Nat.clog 2 K + 1) := rfl
    have hysK : ys.size ≤ K := le_max_left _ _
    have hlK : l.maxInnerSize ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
    have hrK : r.maxInnerSize ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    have hlog_ys : Nat.log 2 ys.size ≤ Nat.log 2 K := Nat.log_mono_right hysK
    have hclog_ys : Nat.clog 2 ys.size ≤ Nat.clog 2 K := Nat.clog_mono_right 2 hysK
    have hpos_sz' : (arrayLowerBound ys y).ret < ys.size := hpos_sz
    dsimp only
    rw [RangeTree2D.update2D]
    simp only [TimeM.ret_bind, TimeM.time_bind, time_tickTime, Resource.add_time,
      Resource.add_peakSpace, Nat.zero_max, hpos_sz', ↓reduceIte]
    by_cases h1 : lo + 1 = hi
    · simp only [h1, ↓reduceIte] at hch ⊢
      simp only [TimeM.ret_pure, TimeM.time_pure, Resource.zero_time, Resource.zero_peakSpace,
        Nat.add_zero, Nat.max_zero, RangeTree2D.space, RangeTree2D.outerHeight,
        RangeTree2D.maxInnerSize]
      refine ⟨⟨rfl, rfl, hlt, hstrict, hys, hinner'_wf, hupd.2.2.1 ▸ hih,
          by simp only [h1, ↓reduceIte]; exact hch⟩,
        by rw [hupd.2.1], trivial, trivial, ?_, by rw [hlb.2.2.2, hupd.2.2.2.2]; rfl⟩
      have ht1 := hlb.2.2.1
      have ht2 := hupd.2.2.2.1
      have hmul : B ≤ (1 + max l.outerHeight r.outerHeight) * B :=
        Nat.le_mul_of_pos_left B (by omega)
      change 1 + ((arrayLowerBound ys y).time.time + (inner.updateMax pos val).time.time) ≤
        (1 + max l.outerHeight r.outerHeight) * B
      omega
    · simp only [h1, ↓reduceIte] at hch ⊢
      set mid := (lo + hi) / 2
      by_cases hxmid : x < mid
      · simp only [hxmid, ↓reduceIte]
        have hL := ihl hch.1 hlo hxmid
        have hR_wf : r.WellFormed colYs mid hi F' := by
          have hcongr : ∀ (t : RangeTree2D) (a b : ℕ), mid ≤ a →
              t.WellFormed colYs a b F → t.WellFormed colYs a b F' := by
            intro t
            induction t with
            | empty => intro _ _ _ hw; exact hw
            | node a' b' tys tinner tl tr ihtl ihtr =>
              intro a b hma hw
              rcases hw with ⟨rfl, rfl, halt, hts, hty, hti, htih, htch⟩
              refine ⟨rfl, rfl, halt, hts, hty, ?_, htih, ?_⟩
              · refine SegTree1D.wellFormed_congr hti fun k hk ↦ ?_
                have hksz : k < tys.size := (Finset.mem_Ico.mp hk).2
                simp only [hksz, ↓reduceDIte]
                refine Finset.sup_congr rfl fun x' hx' ↦ ?_
                have hx'_ne : x' ≠ x := by have := (Finset.mem_Ico.mp hx').1; omega
                simp [F', hx'_ne]
              · by_cases h2 : a + 1 = b
                · simp only [h2, ↓reduceIte] at htch ⊢
                  exact htch
                · simp only [h2, ↓reduceIte] at htch ⊢
                  exact ⟨ihtl a ((a + b) / 2) hma htch.1,
                    ihtr ((a + b) / 2) b (by omega) htch.2⟩
          exact hcongr r mid hi le_rfl hch.2
        simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
          Resource.add_time, Resource.add_peakSpace, Resource.zero_time, Resource.zero_peakSpace,
          Nat.add_zero, Nat.max_zero, RangeTree2D.space, RangeTree2D.outerHeight,
          RangeTree2D.maxInnerSize]
        refine ⟨⟨rfl, rfl, hlt, hstrict, hys, hinner'_wf, hupd.2.2.1 ▸ hih,
            by simp only [h1, ↓reduceIte]; exact ⟨hL.1, hR_wf⟩⟩,
          by rw [hupd.2.1, hL.2.1], by rw [hL.2.2.1], by rw [hL.2.2.2.1], ?_,
          by rw [hlb.2.2.2, hupd.2.2.2.2, hL.2.2.2.2.2]; rfl⟩
        have hlogL : Nat.log 2 l.maxInnerSize ≤ Nat.log 2 K := Nat.log_mono_right hlK
        have hclogL : Nat.clog 2 l.maxInnerSize ≤ Nat.clog 2 K := Nat.clog_mono_right 2 hlK
        have hL_le : (l.update2D x y val).time.time ≤ l.outerHeight * B :=
          le_trans hL.2.2.2.2.1 (Nat.mul_le_mul_left _ (by omega))
        have hmax : l.outerHeight ≤ max l.outerHeight r.outerHeight := le_max_left _ _
        have ht1 := hlb.2.2.1
        have ht2 := hupd.2.2.2.1
        change 1 + ((arrayLowerBound ys y).time.time +
            ((inner.updateMax pos val).time.time + (l.update2D x y val).time.time)) ≤
          (1 + max l.outerHeight r.outerHeight) * B
        nlinarith
      · simp only [hxmid, ↓reduceIte]
        have hR := ihr hch.2 (by omega) hhi
        have hL_wf : l.WellFormed colYs lo mid F' := by
          have hcongr : ∀ (t : RangeTree2D) (a b : ℕ), b ≤ mid →
              t.WellFormed colYs a b F → t.WellFormed colYs a b F' := by
            intro t
            induction t with
            | empty => intro _ _ _ hw; exact hw
            | node a' b' tys tinner tl tr ihtl ihtr =>
              intro a b hbm hw
              rcases hw with ⟨rfl, rfl, halt, hts, hty, hti, htih, htch⟩
              refine ⟨rfl, rfl, halt, hts, hty, ?_, htih, ?_⟩
              · refine SegTree1D.wellFormed_congr hti fun k hk ↦ ?_
                have hksz : k < tys.size := (Finset.mem_Ico.mp hk).2
                simp only [hksz, ↓reduceDIte]
                refine Finset.sup_congr rfl fun x' hx' ↦ ?_
                have hx'_ne : x' ≠ x := by have := (Finset.mem_Ico.mp hx').2; omega
                simp [F', hx'_ne]
              · by_cases h2 : a + 1 = b
                · simp only [h2, ↓reduceIte] at htch ⊢
                  exact htch
                · simp only [h2, ↓reduceIte] at htch ⊢
                  exact ⟨ihtl a ((a + b) / 2) (by omega) htch.1,
                    ihtr ((a + b) / 2) b hbm htch.2⟩
          exact hcongr l lo mid le_rfl hch.1
        simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
          Resource.add_time, Resource.add_peakSpace, Resource.zero_time, Resource.zero_peakSpace,
          Nat.add_zero, Nat.max_zero, RangeTree2D.space, RangeTree2D.outerHeight,
          RangeTree2D.maxInnerSize]
        refine ⟨⟨rfl, rfl, hlt, hstrict, hys, hinner'_wf, hupd.2.2.1 ▸ hih,
            by simp only [h1, ↓reduceIte]; exact ⟨hL_wf, hR.1⟩⟩,
          by rw [hupd.2.1, hR.2.1], by rw [hR.2.2.1], by rw [hR.2.2.2.1], ?_,
          by rw [hlb.2.2.2, hupd.2.2.2.2, hR.2.2.2.2.2]; rfl⟩
        have hlogR : Nat.log 2 r.maxInnerSize ≤ Nat.log 2 K := Nat.log_mono_right hrK
        have hclogR : Nat.clog 2 r.maxInnerSize ≤ Nat.clog 2 K := Nat.clog_mono_right 2 hrK
        have hR_le : (r.update2D x y val).time.time ≤ r.outerHeight * B :=
          le_trans hR.2.2.2.2.1 (Nat.mul_le_mul_left _ (by omega))
        have hmax : r.outerHeight ≤ max l.outerHeight r.outerHeight := le_max_right _ _
        have ht1 := hlb.2.2.1
        have ht2 := hupd.2.2.2.1
        change 1 + ((arrayLowerBound ys y).time.time +
            ((inner.updateMax pos val).time.time + (r.update2D x y val).time.time)) ≤
          (1 + max l.outerHeight r.outerHeight) * B
        nlinarith

end Papers.arxiv_2511_08958
