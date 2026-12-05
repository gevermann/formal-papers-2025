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

public import Papers.arxiv_2511_08958.SparsePreproc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CDQ Divide-and-Conquer `O(M)`-Space Companion for Section 3 (`thm:sparseLCBS`)

As proved by `rangeTree2D_space_lower_bound` in `RangeTree2D.lean`, a static 2-D range tree over
`M` matching points stores `Θ(M log M)` inner entries across its `log M` levels, so the range-tree
implementation of Algorithm 5 (`lcbsSparseDAG`) uses `O(n + M log(M + 2))` auxiliary space.

This companion module replaces the 2-D range tree with offline CDQ divide-and-conquer over the
exact same preprocessed topological vertex sequence `sparsePreproc A B`, maintaining a single
reusable 1-D `SegTree1D` over `[0, maxV)` (`≤ 2M` nodes):

* `cdqRec`: generic offline 2-D dominance-DP solver over an array `pts : Array (ℕ × ℕ)` using
  upstream `Cslib.Algorithms.Lean.TimeM.mergeSort` for each divide-and-conquer split and a single
  `SegTree1D` (with point-reset via `SegTree1D.setVal`) across all recursion levels.
* `sparseDAG_cdq_pass` / `sparseDAG_cdq_pass_spec`: computes both `INC` and `DEC` and the peak
  maximum over `sparsePreproc A B` in `O(M log²(M + 2))` time and **`≤ 8 M` (`O(M)`) auxiliary
  space**.
* `lcbsSparseDAG_cdq` / `lcbsSparseDAG_cdq_correct` / `lcbsSparseDAG_cdq_time_space`: full
  end-to-end LCBS algorithm matching `lcbsLength A B` in
  `O((n + m) log(n + 2) + M log²(M + 2))` time and `O(n + M)` total auxiliary space, showing that
  the `O(M)` DAG-pass space bound stated in Theorem `thm:sparseLCBS` (`main.tex:1139-1159`) is
  genuinely achievable without sacrificing the `O(M log² M)` time bound.
-/

public section

namespace Papers.arxiv_2511_08958

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM
open scoped List

section CDQEngine

/-! ### Safe Array Accessors and Logarithmic Helpers -/

private def arrGet {β : Type*} (a : Array β) (i : ℕ) (d : β) : β :=
  if h : i < a.size then a[i] else d

private theorem arrGet_of_lt {β : Type*} (a : Array β) {i : ℕ} (hi : i < a.size) (d : β) :
    arrGet a i d = a[i] := by
  simp [arrGet, hi]

private def arrSet (a : Array ℕ) (i v : ℕ) : Array ℕ :=
  if h : i < a.size then a.set i v h else a

private theorem arrSet_size (a : Array ℕ) (i v : ℕ) : (arrSet a i v).size = a.size := by
  unfold arrSet
  split_ifs with h
  · exact Array.size_set h
  · rfl

private theorem arrGet_arrSet (a : Array ℕ) {i : ℕ} (hi : i < a.size) (v j : ℕ) :
    arrGet (arrSet a i v) j 0 = if i = j then v else arrGet a j 0 := by
  by_cases hj : j < a.size
  · have hj' : j < (arrSet a i v).size := by rw [arrSet_size]; exact hj
    rw [arrGet_of_lt _ hj', arrGet_of_lt _ hj]
    unfold arrSet
    simp only [hi, ↓reduceDIte]
    by_cases heq : i = j
    · subst heq; simp
    · simp only [heq, ↓reduceIte]
      exact Array.getElem_set_ne hi hj heq
  · have hj' : ¬(j < (arrSet a i v).size) := by rw [arrSet_size]; exact hj
    have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [arrGet, hj, hj', hne]

private theorem clog2_sub_half_le_cdq (n : ℕ) (hn : 2 ≤ n) :
    Nat.clog 2 ((n + 1) / 2) + 1 ≤ Nat.clog 2 n := by
  have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have h1 : (n + 1) / 2 ≤ 2 ^ (Nat.clog 2 n - 1) := by
    have hle := Nat.le_pow_clog (b := 2) (by decide) n
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      cases h : Nat.clog 2 n with
      | zero => omega
      | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    omega
  have h2 : Nat.clog 2 ((n + 1) / 2) ≤ Nat.clog 2 n - 1 := Nat.clog_le_of_le_pow h1
  omega

private theorem clog2_floor_half_le_cdq (n : ℕ) (hn : 2 ≤ n) :
    Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n :=
  le_trans (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)
    (clog2_sub_half_le_cdq n hn)

/-! ### Generic Offline CDQ Dominance-DP Solver -/

/-- Exact contribution of all predecessors `p < cut` satisfying `pts[p] ≺ pts[k]` in both
coordinates `(xRank, vRank)`, plus `1` for vertex `k` itself. -/
private def cdqPrefixBest (pts : Array (ℕ × ℕ)) (target : ℕ → ℕ) (cut k : ℕ)
    (hk : k < pts.size) : ℕ :=
  1 + ((Finset.range cut).filter fun p ↦
    if hp : p < pts.size then
      (pts[p]'hp).1 < (pts[k]'hk).1 ∧ (pts[p]'hp).2 < (pts[k]'hk).2
    else False).sup target

private theorem cdqPrefixBest_zero (pts : Array (ℕ × ℕ)) (target : ℕ → ℕ) (k : ℕ)
    (hk : k < pts.size) :
    cdqPrefixBest pts target 0 k hk = 1 := by
  simp [cdqPrefixBest]

private theorem cdqPrefixBest_split (pts : Array (ℕ × ℕ)) (target : ℕ → ℕ) {a b k : ℕ}
    (hab : a ≤ b) (hk : k < pts.size) :
    max (cdqPrefixBest pts target a k hk)
      (1 + ((Finset.Ico a b).filter fun p ↦
        if hp : p < pts.size then
          (pts[p]'hp).1 < (pts[k]'hk).1 ∧ (pts[p]'hp).2 < (pts[k]'hk).2
        else False).sup target) =
      cdqPrefixBest pts target b k hk := by
  unfold cdqPrefixBest
  have hmax : ∀ x y : ℕ, max (1 + x) (1 + y) = 1 + max x y := fun _ _ ↦ by omega
  rw [hmax]
  congr 1
  rw [← Finset.sup_union, ← Finset.filter_union]
  have hu : Finset.range a ∪ Finset.Ico a b = Finset.range b := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hu]

/-- Reset every pushed coordinate in `seg` back to `0`. -/
def cdqReset : List ℕ → SegTree1D → TimeM Resource SegTree1D
  | [], seg => pure seg
  | v :: vs, seg => do
    let seg' ← seg.setVal v 0
    tickTime 1
    cdqReset vs seg'

private theorem cdqReset_spec {maxV : ℕ} :
    ∀ (vs : List ℕ) (seg : SegTree1D) (F : ℕ → ℕ),
      seg.WellFormed 0 maxV F →
      (∀ v ∈ vs, v < maxV) →
      (∀ v, F v ≠ 0 → v ∈ vs) →
      let res := cdqReset vs seg
      res.ret.WellFormed 0 maxV (fun _ ↦ 0) ∧
      res.ret.nodeCount = seg.nodeCount ∧
      res.ret.height = seg.height ∧
      res.time.time ≤ vs.length * (seg.height + 1) ∧
      res.time.peakSpace = 0 := by
  intro vs
  induction vs with
  | nil =>
    intro seg F hwf _ hzero
    have hF : F = fun _ ↦ 0 := by
      funext v
      by_contra hne
      exact List.not_mem_nil (hzero v hne)
    subst hF
    simp [cdqReset, hwf]
  | cons v rest ih =>
    intro seg F hwf hbound hzero
    have hv : v < maxV := hbound v (List.mem_cons_self ..)
    have hset := SegTree1D.setVal_spec hwf v 0 (Nat.zero_le _) hv
    have hzero' : ∀ w, Function.update F v 0 w ≠ 0 → w ∈ rest := by
      intro w hw
      by_cases hvw : w = v
      · subst hvw; simp at hw
      · rw [Function.update_of_ne hvw] at hw
        rcases List.mem_cons.mp (hzero w hw) with rfl | hmem
        · exact absurd rfl hvw
        · exact hmem
    have hrec := ih (seg.setVal v 0).ret (Function.update F v 0) hset.1
      (fun w hw ↦ hbound w (List.mem_cons_of_mem _ hw)) hzero'
    simp only [cdqReset, TimeM.ret_bind, TimeM.time_bind, time_tickTime, Resource.add_time,
      Resource.add_peakSpace, List.length_cons]
    refine ⟨hrec.1, hrec.2.1.trans hset.2.1, hrec.2.2.1.trans hset.2.2.1, ?_, ?_⟩
    · have ht1 := hset.2.2.2.1
      have ht2 := hrec.2.2.2.1
      rw [hset.2.2.1] at ht2
      nlinarith
    · rw [hset.2.2.2.2, hrec.2.2.2.2]
      simp

/-- Two-pointer sweep merging sorted left entries `ls` and sorted right entries `rs` (each pair
`toLex (xRank, idx)`) via a single 1-D max-segment tree `seg` over `vRank ∈ [0, maxV)`. -/
def cdqSweep (pts : Array (ℕ × ℕ)) :
    List (Lex (ℕ × ℕ)) → List (Lex (ℕ × ℕ)) → Array ℕ → SegTree1D → List ℕ →
    TimeM Resource (Array ℕ × SegTree1D × List ℕ)
  | _, [], dp, seg, pushed => pure (dp, seg, pushed)
  | [], r :: rs, dp, seg, pushed => do
    let rIdx := (ofLex r).2
    let rvRank := (arrGet pts rIdx (0, 0)).2
    let best ← seg.queryPrefix rvRank
    tickTime 1
    let dp' := arrSet dp rIdx (max (arrGet dp rIdx 0) (best + 1))
    cdqSweep pts [] rs dp' seg pushed
  | l :: ls, r :: rs, dp, seg, pushed =>
    if (ofLex l).1 < (ofLex r).1 then do
      let lIdx := (ofLex l).2
      let lvRank := (arrGet pts lIdx (0, 0)).2
      let seg' ← seg.updateMax lvRank (arrGet dp lIdx 0)
      tickTime 1
      cdqSweep pts ls (r :: rs) dp seg' (lvRank :: pushed)
    else do
      let rIdx := (ofLex r).2
      let rvRank := (arrGet pts rIdx (0, 0)).2
      let best ← seg.queryPrefix rvRank
      tickTime 1
      let dp' := arrSet dp rIdx (max (arrGet dp rIdx 0) (best + 1))
      cdqSweep pts (l :: ls) rs dp' seg pushed
termination_by ls rs => ls.length + rs.length

private theorem cdqSweep_spec (pts : Array (ℕ × ℕ)) (target : ℕ → ℕ) (maxV : ℕ)
    (hv_bound : ∀ k (hk : k < pts.size), (pts[k]'hk).2 < maxV) :
    ∀ (n : ℕ) (ls rs pref : List (Lex (ℕ × ℕ))) (dp : Array ℕ) (seg : SegTree1D)
      (pushed : List ℕ) (F : ℕ → ℕ),
      ls.length + rs.length = n →
      dp.size = pts.size →
      IsSorted (pref ++ ls) →
      IsSorted rs →
      (∀ l ∈ pref, ∀ r ∈ rs, (ofLex l).1 < (ofLex r).1) →
      (∀ l ∈ pref ++ ls, ∃ hl : (ofLex l).2 < pts.size,
        (ofLex l).1 = (pts[(ofLex l).2]'hl).1 ∧ arrGet dp (ofLex l).2 0 = target (ofLex l).2) →
      (∀ r ∈ rs, ∃ hr : (ofLex r).2 < pts.size, (ofLex r).1 = (pts[(ofLex r).2]'hr).1) →
      (∀ l ∈ pref ++ ls, ∀ r ∈ rs, (ofLex l).2 ≠ (ofLex r).2) →
      (rs.map fun r ↦ (ofLex r).2).Nodup →
      seg.WellFormed 0 maxV F →
      (∀ v, F v = (pref.toFinset.filter fun l : Lex (ℕ × ℕ) ↦
        (arrGet pts (ofLex l).2 (0, 0)).2 = v).sup (fun l ↦ target (ofLex l).2)) →
      (∀ v ∈ pushed, v < maxV) →
      (∀ v, F v ≠ 0 → v ∈ pushed) →
      let res := cdqSweep pts ls rs dp seg pushed
      let dp' := res.ret.1
      let seg' := res.ret.2.1
      let pushed' := res.ret.2.2
      dp'.size = pts.size ∧
      (∀ k, k ∉ rs.map (fun r ↦ (ofLex r).2) → arrGet dp' k 0 = arrGet dp k 0) ∧
      (∀ r ∈ rs, ∃ hsz : (ofLex r).2 < pts.size,
        arrGet dp' (ofLex r).2 0 =
          max (arrGet dp (ofLex r).2 0)
            (1 + ((pref ++ ls).toFinset.filter fun l : Lex (ℕ × ℕ) ↦
              (ofLex l).1 < (ofLex r).1 ∧
              (arrGet pts (ofLex l).2 (0, 0)).2 < (pts[(ofLex r).2]'hsz).2).sup
                (fun l ↦ target (ofLex l).2))) ∧
      (∃ F', seg'.WellFormed 0 maxV F' ∧ (∀ v, F' v ≠ 0 → v ∈ pushed')) ∧
      (∀ v ∈ pushed', v < maxV) ∧
      pushed'.length ≤ pushed.length + ls.length ∧
      seg'.nodeCount = seg.nodeCount ∧
      seg'.height = seg.height ∧
      res.time.time ≤ (ls.length + rs.length) * (seg.height + 1) ∧
      res.time.peakSpace = 0 := by
  intro n
  induction n with
  | zero =>
    intro ls rs pref dp seg pushed F hlen hdp_sz _ _ _ _ _ _ _ hwf _ hp_b hp_cov
    have hls : ls = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hrs : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hls hrs
    simp only [cdqSweep, TimeM.ret_pure, TimeM.time_pure, Resource.zero_time,
      Resource.zero_peakSpace, List.not_mem_nil, false_implies, implies_true, List.length_nil,
      Nat.add_zero, Nat.zero_mul, le_refl, true_and, and_true]
    exact ⟨hdp_sz, ⟨F, hwf, hp_cov⟩, hp_b⟩
  | succ m ih =>
    intro ls rs pref dp seg pushed F hlen hdp_sz hsortL hsortR hsep hL_ok hR_ok hdisj hR_nd
      hwf hF_eq hp_b hp_cov
    cases rs with
    | nil =>
      simp only [cdqSweep, TimeM.ret_pure, TimeM.time_pure, Resource.zero_time,
        Resource.zero_peakSpace, List.not_mem_nil, false_implies, implies_true, List.length_nil,
        Nat.add_zero, true_and, and_true]
      exact ⟨hdp_sz, ⟨F, hwf, hp_cov⟩, hp_b, Nat.le_add_right _ _, Nat.zero_le _⟩
    | cons r rest =>
      have hr_mem : r ∈ r :: rest := List.mem_cons_self ..
      obtain ⟨hr_sz, hr_x⟩ := hR_ok r hr_mem
      have hr_dp : (ofLex r).2 < dp.size := by omega
      have hr_v : (pts[(ofLex r).2]'hr_sz).2 < maxV := hv_bound _ hr_sz
      have hR_nd_cons := List.nodup_cons.mp hR_nd
      have hsortR_tail : IsSorted rest := (List.pairwise_cons.mp hsortR).2
      have hsortR_head : ∀ r' ∈ rest, r ≤ r' := (List.pairwise_cons.mp hsortR).1
      cases ls with
      | nil =>
        set rIdx := (ofLex r).2
        set rvRank := (arrGet pts rIdx (0, 0)).2
        have hrv_eq : rvRank = (pts[rIdx]'hr_sz).2 := by simp [rvRank, arrGet_of_lt pts hr_sz]
        have hq_ret := SegTree1D.queryPrefix_ret hwf rvRank
        have hq_ts := SegTree1D.queryPrefix_time_space seg rvRank
        have hq_val : (seg.queryPrefix rvRank).ret =
            ((pref ++ []).toFinset.filter fun l : Lex (ℕ × ℕ) ↦
              (ofLex l).1 < (ofLex r).1 ∧
              (arrGet pts (ofLex l).2 (0, 0)).2 < (pts[rIdx]'hr_sz).2).sup
                (fun l ↦ target (ofLex l).2) := by
          rw [hq_ret, hrv_eq, min_eq_right (le_of_lt hr_v)]
          apply le_antisymm
          · refine Finset.sup_le fun v hv ↦ ?_
            rw [hF_eq v]
            refine Finset.sup_le fun l hl ↦ ?_
            obtain ⟨hl_pref, hlv⟩ := Finset.mem_filter.mp hl
            have hl_in : l ∈ pref := List.mem_toFinset.mp hl_pref
            exact Finset.le_sup (f := fun l : Lex (ℕ × ℕ) ↦ target (ofLex l).2)
              (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (by simpa using hl_in),
                hsep l hl_in r hr_mem, hlv.symm ▸ (Finset.mem_Ico.mp hv).2⟩)
          · refine Finset.sup_le fun l hl ↦ ?_
            obtain ⟨hl_mem, _, hlv⟩ := Finset.mem_filter.mp hl
            have hl_pref : l ∈ pref := by simpa using List.mem_toFinset.mp hl_mem
            set lv := (arrGet pts (ofLex l).2 (0, 0)).2
            have h1 : target (ofLex l).2 ≤ F lv := by
              rw [hF_eq lv]
              have hmem : l ∈ pref.toFinset.filter
                  (fun u : Lex (ℕ × ℕ) ↦ (arrGet pts (ofLex u).2 (0, 0)).2 = lv) :=
                Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hl_pref, rfl⟩
              exact Finset.le_sup (f := fun u : Lex (ℕ × ℕ) ↦ target (ofLex u).2) hmem
            exact le_trans h1
              (Finset.le_sup (f := F) (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlv⟩))
        set dp1 := arrSet dp rIdx (max (arrGet dp rIdx 0) ((seg.queryPrefix rvRank).ret + 1))
        have hdp1_sz : dp1.size = pts.size := (arrSet_size dp _ _).trans hdp_sz
        have hdp1_ne : ∀ k, k ≠ rIdx → arrGet dp1 k 0 = arrGet dp k 0 := by
          intro k hne
          rw [arrGet_arrSet dp hr_dp _ k]
          simp [hne.symm]
        have hdp1_eq : arrGet dp1 rIdx 0 =
            max (arrGet dp rIdx 0) ((seg.queryPrefix rvRank).ret + 1) := by
          rw [arrGet_arrSet dp hr_dp _ rIdx]; simp
        have hL_ok' : ∀ l ∈ pref ++ [], ∃ hl : (ofLex l).2 < pts.size,
            (ofLex l).1 = (pts[(ofLex l).2]'hl).1 ∧
            arrGet dp1 (ofLex l).2 0 = target (ofLex l).2 := by
          intro l hl
          obtain ⟨hl_sz, hl_x, hl_dp⟩ := hL_ok l hl
          exact ⟨hl_sz, hl_x, (hdp1_ne _ (hdisj l hl r hr_mem)).trans hl_dp⟩
        have hrec := ih [] rest pref dp1 seg pushed F (by simp at hlen ⊢; omega) hdp1_sz hsortL
          hsortR_tail (fun l hl r' hr' ↦ hsep l hl r' (List.mem_cons_of_mem _ hr')) hL_ok'
          (fun r' hr' ↦ hR_ok r' (List.mem_cons_of_mem _ hr'))
          (fun l hl r' hr' ↦ hdisj l hl r' (List.mem_cons_of_mem _ hr'))
          hR_nd_cons.2 hwf hF_eq hp_b hp_cov
        simp only [cdqSweep, TimeM.ret_bind, TimeM.time_bind, time_tickTime, Resource.add_time,
          Resource.add_peakSpace, List.length_nil, List.length_cons]
        refine ⟨hrec.1, ?_, ?_, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
          hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1, ?_, ?_⟩
        · intro k hnot
          have hk_ne : k ≠ rIdx := fun h ↦ hnot (h ▸ List.mem_cons_self ..)
          have hk_rest : k ∉ rest.map (fun r ↦ (ofLex r).2) :=
            fun h ↦ hnot (List.mem_cons_of_mem _ h)
          exact (hrec.2.1 k hk_rest).trans (hdp1_ne k hk_ne)
        · intro r' hr'
          rcases List.mem_cons.mp hr' with rfl | hrest
          · refine ⟨hr_sz, ?_⟩
            rw [hrec.2.1 rIdx hR_nd_cons.1, hdp1_eq, hq_val, Nat.add_comm]
          · obtain ⟨hsz', heq'⟩ := hrec.2.2.1 r' hrest
            have hne' : (ofLex r').2 ≠ rIdx := fun h ↦
              hR_nd_cons.1 (List.mem_map.mpr ⟨r', hrest, h⟩)
            refine ⟨hsz', heq'.trans ?_⟩
            rw [hdp1_ne _ hne']
        · have ht1 := hq_ts.1
          have ht2 := hrec.2.2.2.2.2.2.2.2.1
          simp only [List.length_nil, Nat.zero_add] at ht2 ⊢
          nlinarith
        · rw [hq_ts.2, hrec.2.2.2.2.2.2.2.2.2]; simp
      | cons l ls' =>
        simp only [cdqSweep]
        split_ifs with hlt
        · set lIdx := (ofLex l).2
          set lvRank := (arrGet pts lIdx (0, 0)).2
          have hl_mem : l ∈ pref ++ l :: ls' := by simp
          obtain ⟨hl_sz, hl_x, hl_dp⟩ := hL_ok l hl_mem
          have hlv_eq : lvRank = (pts[lIdx]'hl_sz).2 := by
            change (arrGet pts lIdx (0, 0)).2 = (pts[lIdx]'hl_sz).2
            rw [arrGet_of_lt pts hl_sz]
          have hlv_lt : lvRank < maxV := hlv_eq.symm ▸ hv_bound _ hl_sz
          have hupd := SegTree1D.updateMax_spec hwf lvRank (arrGet dp lIdx 0) (Nat.zero_le _) hlv_lt
          set F' := Function.update F lvRank (max (F lvRank) (arrGet dp lIdx 0))
          have hsep' : ∀ l' ∈ pref ++ [l], ∀ r' ∈ r :: rest, (ofLex l').1 < (ofLex r').1 := by
            intro l' hl' r' hr'
            rcases List.mem_append.mp hl' with h1 | h2
            · exact hsep l' h1 r' hr'
            · rw [List.mem_singleton.mp h2]
              rcases List.mem_cons.mp hr' with rfl | hrest
              · exact hlt
              · have hle := hsortR_head r' hrest
                have hxle : (ofLex r).1 ≤ (ofLex r').1 := by
                  rcases Prod.Lex.le_iff.mp hle with h1 | ⟨h1, _⟩
                  · exact le_of_lt h1
                  · exact le_of_eq h1
                exact lt_of_lt_of_le hlt hxle
          have hF'_eq : ∀ v, F' v = ((pref ++ [l]).toFinset.filter fun u : Lex (ℕ × ℕ) ↦
              (arrGet pts (ofLex u).2 (0, 0)).2 = v).sup (fun u ↦ target (ofLex u).2) := by
            intro v
            have hl_dp' : arrGet dp lIdx 0 = target lIdx := hl_dp
            simp only [F', hl_dp']
            by_cases hv : v = lvRank
            · subst hv
              rw [Function.update_self, hF_eq]
              have hset : ((pref ++ [l]).toFinset.filter fun u : Lex (ℕ × ℕ) ↦
                  (arrGet pts (ofLex u).2 (0, 0)).2 = lvRank) =
                  insert l (pref.toFinset.filter fun u : Lex (ℕ × ℕ) ↦
                    (arrGet pts (ofLex u).2 (0, 0)).2 = lvRank) := by
                ext u
                simp only [Finset.mem_filter, List.mem_toFinset, List.mem_append,
                  List.mem_singleton, Finset.mem_insert]
                constructor
                · rintro ⟨hu | rfl, huv⟩
                  · exact Or.inr ⟨hu, huv⟩
                  · exact Or.inl rfl
                · rintro (rfl | ⟨hu, huv⟩)
                  · exact ⟨Or.inr rfl, rfl⟩
                  · exact ⟨Or.inl hu, huv⟩
              rw [hset, Finset.sup_insert, max_comm]
            · rw [Function.update_of_ne hv, hF_eq]
              congr 1
              ext u
              simp only [Finset.mem_filter, List.mem_toFinset, List.mem_append,
                List.mem_singleton]
              constructor
              · rintro ⟨hu, huv⟩; exact ⟨Or.inl hu, huv⟩
              · rintro ⟨hu | rfl, huv⟩
                · exact ⟨hu, huv⟩
                · exact absurd huv.symm hv
          have hp_b' : ∀ v ∈ lvRank :: pushed, v < maxV := by
            intro v hv'
            rcases List.mem_cons.mp hv' with rfl | hm
            · exact hlv_lt
            · exact hp_b v hm
          have hp_cov' : ∀ v, F' v ≠ 0 → v ∈ lvRank :: pushed := by
            intro v hne
            by_cases hv : v = lvRank
            · subst hv; exact List.mem_cons_self ..
            · rw [show F' v = F v from Function.update_of_ne hv _ _] at hne
              exact List.mem_cons_of_mem _ (hp_cov v hne)
          have hcat : (pref ++ [l]) ++ ls' = pref ++ l :: ls' := by simp [List.append_assoc]
          have hrec := ih ls' (r :: rest) (pref ++ [l]) dp
            (seg.updateMax lvRank (arrGet dp lIdx 0)).ret (lvRank :: pushed) F'
            (by simp only [List.length_cons] at hlen ⊢; omega) hdp_sz
            (hcat.symm ▸ hsortL) hsortR hsep' (hcat.symm ▸ hL_ok) hR_ok (hcat.symm ▸ hdisj) hR_nd
            hupd.1 hF'_eq hp_b' hp_cov'
          simp only [TimeM.ret_bind, TimeM.time_bind, time_tickTime, Resource.add_time,
            Resource.add_peakSpace]
          refine ⟨hrec.1, hrec.2.1, ?_, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_,
            hrec.2.2.2.2.2.2.1.trans hupd.2.1, hrec.2.2.2.2.2.2.2.1.trans hupd.2.2.1, ?_, ?_⟩
          · intro r' hr'
            obtain ⟨hsz', heq'⟩ := hrec.2.2.1 r' hr'
            exact ⟨hsz', by simpa only [hcat] using heq'⟩
          · have hlenp := hrec.2.2.2.2.2.1
            simp only [List.length_cons] at hlenp ⊢
            omega
          · have ht1 := hupd.2.2.2.1
            have ht2 := hrec.2.2.2.2.2.2.2.2.1
            rw [hupd.2.2.1] at ht2
            simp only [List.length_cons] at ht2 ⊢
            nlinarith
          · rw [hupd.2.2.2.2, hrec.2.2.2.2.2.2.2.2.2]; simp
        · set rIdx := (ofLex r).2
          set rvRank := (arrGet pts rIdx (0, 0)).2
          have hrv_eq : rvRank = (pts[rIdx]'hr_sz).2 := by simp [rvRank, arrGet_of_lt pts hr_sz]
          have hq_ret := SegTree1D.queryPrefix_ret hwf rvRank
          have hq_ts := SegTree1D.queryPrefix_time_space seg rvRank
          have hls_ge : ∀ u ∈ l :: ls', (ofLex r).1 ≤ (ofLex u).1 := by
            intro u hu
            have hsort_suf : IsSorted (l :: ls') := (List.pairwise_append.mp hsortL).2.1
            rcases List.mem_cons.mp hu with rfl | hu'
            · omega
            · have hlu := (List.pairwise_cons.mp hsort_suf).1 u hu'
              have hxle : (ofLex l).1 ≤ (ofLex u).1 := by
                rcases Prod.Lex.le_iff.mp hlu with h1 | ⟨h1, _⟩
                · exact le_of_lt h1
                · exact le_of_eq h1
              omega
          have hq_val : (seg.queryPrefix rvRank).ret =
              ((pref ++ l :: ls').toFinset.filter fun u : Lex (ℕ × ℕ) ↦
                (ofLex u).1 < (ofLex r).1 ∧
                (arrGet pts (ofLex u).2 (0, 0)).2 < (pts[rIdx]'hr_sz).2).sup
                  (fun u ↦ target (ofLex u).2) := by
            rw [hq_ret, hrv_eq, min_eq_right (le_of_lt hr_v)]
            apply le_antisymm
            · refine Finset.sup_le fun v hv ↦ ?_
              rw [hF_eq v]
              refine Finset.sup_le fun u hu ↦ ?_
              obtain ⟨hu_pref, huv⟩ := Finset.mem_filter.mp hu
              have hu_in : u ∈ pref := List.mem_toFinset.mp hu_pref
              exact Finset.le_sup (f := fun u : Lex (ℕ × ℕ) ↦ target (ofLex u).2)
                (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_append_left _ hu_in),
                  hsep u hu_in r hr_mem, huv.symm ▸ (Finset.mem_Ico.mp hv).2⟩)
            · refine Finset.sup_le fun u hu ↦ ?_
              obtain ⟨hu_mem, hux, huv⟩ := Finset.mem_filter.mp hu
              have hu_pref : u ∈ pref := by
                rcases List.mem_append.mp (List.mem_toFinset.mp hu_mem) with h1 | h2
                · exact h1
                · have := hls_ge u h2; omega
              set uv := (arrGet pts (ofLex u).2 (0, 0)).2
              have h1 : target (ofLex u).2 ≤ F uv := by
                rw [hF_eq uv]
                have hmem : u ∈ pref.toFinset.filter
                    (fun w : Lex (ℕ × ℕ) ↦ (arrGet pts (ofLex w).2 (0, 0)).2 = uv) :=
                  Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu_pref, rfl⟩
                exact Finset.le_sup (f := fun w : Lex (ℕ × ℕ) ↦ target (ofLex w).2) hmem
              exact le_trans h1
                (Finset.le_sup (f := F) (Finset.mem_Ico.mpr ⟨Nat.zero_le _, huv⟩))
          set dp1 := arrSet dp rIdx (max (arrGet dp rIdx 0) ((seg.queryPrefix rvRank).ret + 1))
          have hdp1_sz : dp1.size = pts.size := (arrSet_size dp _ _).trans hdp_sz
          have hdp1_ne : ∀ k, k ≠ rIdx → arrGet dp1 k 0 = arrGet dp k 0 := by
            intro k hne
            rw [arrGet_arrSet dp hr_dp _ k]
            simp [hne.symm]
          have hdp1_eq : arrGet dp1 rIdx 0 =
              max (arrGet dp rIdx 0) ((seg.queryPrefix rvRank).ret + 1) := by
            rw [arrGet_arrSet dp hr_dp _ rIdx]; simp
          have hL_ok' : ∀ u ∈ pref ++ l :: ls', ∃ hu : (ofLex u).2 < pts.size,
              (ofLex u).1 = (pts[(ofLex u).2]'hu).1 ∧
              arrGet dp1 (ofLex u).2 0 = target (ofLex u).2 := by
            intro u hu
            obtain ⟨hu_sz, hu_x, hu_dp⟩ := hL_ok u hu
            exact ⟨hu_sz, hu_x, (hdp1_ne _ (hdisj u hu r hr_mem)).trans hu_dp⟩
          have hrec := ih (l :: ls') rest pref dp1 seg pushed F
            (by simp only [List.length_cons] at hlen ⊢; omega) hdp1_sz hsortL hsortR_tail
            (fun u hu r' hr' ↦ hsep u hu r' (List.mem_cons_of_mem _ hr')) hL_ok'
            (fun r' hr' ↦ hR_ok r' (List.mem_cons_of_mem _ hr'))
            (fun u hu r' hr' ↦ hdisj u hu r' (List.mem_cons_of_mem _ hr'))
            hR_nd_cons.2 hwf hF_eq hp_b hp_cov
          simp only [TimeM.ret_bind, TimeM.time_bind, time_tickTime, Resource.add_time,
            Resource.add_peakSpace]
          refine ⟨hrec.1, ?_, ?_, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
            hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1, ?_, ?_⟩
          · intro k hnot
            have hk_ne : k ≠ rIdx := fun h ↦ hnot (h ▸ List.mem_cons_self ..)
            have hk_rest : k ∉ rest.map (fun r ↦ (ofLex r).2) :=
              fun h ↦ hnot (List.mem_cons_of_mem _ h)
            exact (hrec.2.1 k hk_rest).trans (hdp1_ne k hk_ne)
          · intro r' hr'
            rcases List.mem_cons.mp hr' with rfl | hrest
            · refine ⟨hr_sz, ?_⟩
              rw [hrec.2.1 rIdx hR_nd_cons.1, hdp1_eq, hq_val, Nat.add_comm]
            · obtain ⟨hsz', heq'⟩ := hrec.2.2.1 r' hrest
              have hne' : (ofLex r').2 ≠ rIdx := fun h ↦
                hR_nd_cons.1 (List.mem_map.mpr ⟨r', hrest, h⟩)
              refine ⟨hsz', heq'.trans ?_⟩
              rw [hdp1_ne _ hne']
          · have ht1 := hq_ts.1
            have ht2 := hrec.2.2.2.2.2.2.2.2.1
            simp only [List.length_cons] at ht2 ⊢
            nlinarith
          · rw [hq_ts.2, hrec.2.2.2.2.2.2.2.2.2]; simp

/-- Recursive CDQ divide-and-conquer solver over index slice `[lo, hi)` of `pts`, reusing a single
1-D `SegTree1D` over `[0, maxV)`. -/
def cdqRec (pts : Array (ℕ × ℕ)) (spaceBudget : ℕ) (lo hi : ℕ)
    (dp : Array ℕ) (seg : SegTree1D) : TimeM Resource (Array ℕ × SegTree1D) :=
  if h : hi - lo ≤ 1 then pure (dp, seg)
  else do
    let mid := (lo + hi) / 2
    have hL : mid - lo < hi - lo := by omega
    have hR : hi - mid < hi - lo := by omega
    let (dp1, seg1) ← cdqRec pts spaceBudget lo mid dp seg
    let leftRaw := (List.range' lo (mid - lo)).map fun k ↦ toLex ((arrGet pts k (0, 0)).1, k)
    let rightRaw := (List.range' mid (hi - mid)).map fun k ↦ toLex ((arrGet pts k (0, 0)).1, k)
    let sLeft := Cslib.Algorithms.Lean.TimeM.mergeSort leftRaw
    let sRight := Cslib.Algorithms.Lean.TimeM.mergeSort rightRaw
    tickRes (hi - lo + sLeft.time + sRight.time) spaceBudget
    let (dp2, seg2, pushed) ← cdqSweep pts sLeft.ret sRight.ret dp1 seg1 []
    let seg3 ← cdqReset pushed seg2
    cdqRec pts spaceBudget mid hi dp2 seg3
termination_by hi - lo

private theorem cdqRec_spec (pts : Array (ℕ × ℕ)) (target : ℕ → ℕ) (maxV spaceBudget : ℕ)
    (hv_bound : ∀ k (hk : k < pts.size), (pts[k]'hk).2 < maxV)
    (htarget : ∀ k (hk : k < pts.size), target k = cdqPrefixBest pts target k k hk) :
    ∀ (len lo hi : ℕ) (dp : Array ℕ) (seg : SegTree1D),
      hi - lo = len →
      lo ≤ hi →
      hi ≤ pts.size →
      dp.size = pts.size →
      seg.WellFormed 0 maxV (fun _ ↦ 0) →
      (∀ k (hk : k < pts.size), lo ≤ k → k < hi →
        arrGet dp k 0 = cdqPrefixBest pts target lo k hk) →
      let res := cdqRec pts spaceBudget lo hi dp seg
      let dp' := res.ret.1
      let seg' := res.ret.2
      dp'.size = pts.size ∧
      (∀ k, (k < lo ∨ hi ≤ k) → arrGet dp' k 0 = arrGet dp k 0) ∧
      (∀ k, lo ≤ k → k < hi → arrGet dp' k 0 = target k) ∧
      seg'.WellFormed 0 maxV (fun _ ↦ 0) ∧
      seg'.nodeCount = seg.nodeCount ∧
      seg'.height = seg.height ∧
      res.time.time ≤ len * Nat.clog 2 len * (2 * seg.height + 3 + Nat.clog 2 len) ∧
      res.time.peakSpace ≤ spaceBudget := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind L ih =>
    intro lo hi dp seg hL_eq hlo_hi hhi_sz hdp_sz hseg hinv
    rw [cdqRec]
    by_cases hbase : hi - lo ≤ 1
    · simp only [hbase, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure, Resource.zero_time,
        Resource.zero_peakSpace, Nat.zero_le, and_true]
      refine ⟨hdp_sz, fun _ _ ↦ trivial, ?_, hseg⟩
      intro k hlo_k hk_hi
      have hk : k < pts.size := by omega
      have hk_eq : k = lo := by omega
      subst hk_eq
      rw [hinv k hk hlo_k hk_hi, htarget k hk]
    · simp only [hbase, ↓reduceDIte]
      set mid := (lo + hi) / 2
      have hL_ge2 : 2 ≤ L := by omega
      have hlo_mid : lo ≤ mid := by omega
      have hmid_hi : mid ≤ hi := by omega
      have h1_lt : mid - lo < L := by omega
      have h2_lt : hi - mid < L := by omega
      have hrecL := ih (mid - lo) h1_lt lo mid dp seg rfl hlo_mid (by omega) hdp_sz hseg
        (fun k hk h1 h2 ↦ hinv k hk h1 (by omega))
      set dp1 := (cdqRec pts spaceBudget lo mid dp seg).ret.1
      set seg1 := (cdqRec pts spaceBudget lo mid dp seg).ret.2
      set leftRaw := (List.range' lo (mid - lo)).map fun k ↦ toLex ((arrGet pts k (0, 0)).1, k)
      set rightRaw := (List.range' mid (hi - mid)).map fun k ↦ toLex ((arrGet pts k (0, 0)).1, k)
      set sLeft := Cslib.Algorithms.Lean.TimeM.mergeSort leftRaw
      set sRight := Cslib.Algorithms.Lean.TimeM.mergeSort rightRaw
      have hsL := Cslib.Algorithms.Lean.TimeM.mergeSort_correct leftRaw
      have hsR := Cslib.Algorithms.Lean.TimeM.mergeSort_correct rightRaw
      have htL_sort := Cslib.Algorithms.Lean.TimeM.mergeSort_time leftRaw
      have htR_sort := Cslib.Algorithms.Lean.TimeM.mergeSort_time rightRaw
      have hsL_mem : ∀ e, e ∈ sLeft.ret ↔
          ∃ k, lo ≤ k ∧ k < mid ∧ e = toLex ((arrGet pts k (0, 0)).1, k) := by
        intro e
        rw [hsL.2.mem_iff, List.mem_map]
        constructor
        · rintro ⟨k, hk, rfl⟩
          obtain ⟨i, hi_lt, rfl⟩ := List.mem_range'.mp hk
          exact ⟨lo + 1 * i, by omega, by omega, rfl⟩
        · rintro ⟨k, h1, h2, rfl⟩
          exact ⟨k, List.mem_range'.mpr ⟨k - lo, by omega, by omega⟩, rfl⟩
      have hsR_mem : ∀ e, e ∈ sRight.ret ↔
          ∃ k, mid ≤ k ∧ k < hi ∧ e = toLex ((arrGet pts k (0, 0)).1, k) := by
        intro e
        rw [hsR.2.mem_iff, List.mem_map]
        constructor
        · rintro ⟨k, hk, rfl⟩
          obtain ⟨i, hi_lt, rfl⟩ := List.mem_range'.mp hk
          exact ⟨mid + 1 * i, by omega, by omega, rfl⟩
        · rintro ⟨k, h1, h2, rfl⟩
          exact ⟨k, List.mem_range'.mpr ⟨k - mid, by omega, by omega⟩, rfl⟩
      have hL_ok : ∀ e ∈ [] ++ sLeft.ret, ∃ hl : (ofLex e).2 < pts.size,
          (ofLex e).1 = (pts[(ofLex e).2]'hl).1 ∧
          arrGet dp1 (ofLex e).2 0 = target (ofLex e).2 := by
        intro e he
        obtain ⟨k, h1, h2, rfl⟩ := (hsL_mem e).mp (by simpa using he)
        have hk_sz : k < pts.size := by omega
        refine ⟨hk_sz, ?_, ?_⟩
        · simp [arrGet_of_lt pts hk_sz]
        · exact hrecL.2.2.1 k h1 h2
      have hR_ok : ∀ e ∈ sRight.ret, ∃ hr : (ofLex e).2 < pts.size,
          (ofLex e).1 = (pts[(ofLex e).2]'hr).1 := by
        intro e he
        obtain ⟨k, h1, h2, rfl⟩ := (hsR_mem e).mp he
        have hk_sz : k < pts.size := by omega
        exact ⟨hk_sz, by simp [arrGet_of_lt pts hk_sz]⟩
      have hdisj : ∀ e1 ∈ [] ++ sLeft.ret, ∀ e2 ∈ sRight.ret, (ofLex e1).2 ≠ (ofLex e2).2 := by
        intro e1 h1 e2 h2
        obtain ⟨k1, _, hk1, rfl⟩ := (hsL_mem e1).mp (by simpa using h1)
        obtain ⟨k2, hk2, _, rfl⟩ := (hsR_mem e2).mp h2
        simp only [ofLex_toLex]
        omega
      have hR_nd : (sRight.ret.map fun e ↦ (ofLex e).2).Nodup := by
        have hperm : sRight.ret.map (fun e ↦ (ofLex e).2) ~
            rightRaw.map (fun e ↦ (ofLex e).2) := hsR.2.map _
        have hraw_eq : rightRaw.map (fun e ↦ (ofLex e).2) = List.range' mid (hi - mid) := by
          simp [rightRaw, List.map_map, Function.comp_def]
        rw [hperm.nodup_iff, hraw_eq]
        exact List.nodup_range'
      have hsweep := cdqSweep_spec pts target maxV hv_bound (sLeft.ret.length + sRight.ret.length)
        sLeft.ret sRight.ret [] dp1 seg1 [] (fun _ ↦ 0) rfl hrecL.1
        (by simpa only [List.nil_append] using hsL.1) hsR.1
        (fun _ h ↦ absurd h (List.not_mem_nil)) hL_ok hR_ok hdisj hR_nd hrecL.2.2.2.1
        (fun _ ↦ by simp) (fun _ h ↦ absurd h (List.not_mem_nil)) (fun _ h ↦ absurd rfl h)
      set sweepRes := cdqSweep pts sLeft.ret sRight.ret dp1 seg1 []
      set dp2 := sweepRes.ret.1
      set seg2 := sweepRes.ret.2.1
      set pushed := sweepRes.ret.2.2
      obtain ⟨F2, hF2_wf, hF2_cov⟩ := hsweep.2.2.2.1
      have hreset := cdqReset_spec pushed seg2 F2 hF2_wf hsweep.2.2.2.2.1 hF2_cov
      set seg3 := (cdqReset pushed seg2).ret
      have hdp2_mid_hi : ∀ k (hk : k < pts.size), mid ≤ k → k < hi →
          arrGet dp2 k 0 = cdqPrefixBest pts target mid k hk := by
        intro k hk hk1 hk2
        have he_mem : toLex ((arrGet pts k (0, 0)).1, k) ∈ sRight.ret :=
          (hsR_mem _).mpr ⟨k, hk1, hk2, rfl⟩
        obtain ⟨hsz, heq⟩ := hsweep.2.2.1 _ he_mem
        have hdp1_k : arrGet dp1 k 0 = cdqPrefixBest pts target lo k hk := by
          rw [hrecL.2.1 k (Or.inr hk1)]
          exact hinv k hk (by omega) hk2
        have hsup_eq :
            (([] ++ sLeft.ret).toFinset.filter fun e : Lex (ℕ × ℕ) ↦
              (ofLex e).1 < (arrGet pts k (0, 0)).1 ∧
              (arrGet pts (ofLex e).2 (0, 0)).2 < (pts[k]'hk).2).sup
                (fun e ↦ target (ofLex e).2) =
            ((Finset.Ico lo mid).filter fun p ↦
              if hp : p < pts.size then
                (pts[p]'hp).1 < (pts[k]'hk).1 ∧ (pts[p]'hp).2 < (pts[k]'hk).2
              else False).sup target := by
          apply le_antisymm
          · refine Finset.sup_le fun e he ↦ ?_
            obtain ⟨he_in, hex, hev⟩ := Finset.mem_filter.mp he
            obtain ⟨p, hp1, hp2, rfl⟩ := (hsL_mem e).mp (by simpa using List.mem_toFinset.mp he_in)
            have hp_sz : p < pts.size := by omega
            simp only [ofLex_toLex, arrGet_of_lt pts hp_sz, arrGet_of_lt pts hk] at hex hev ⊢
            have hmem : p ∈ (Finset.Ico lo mid).filter (fun p ↦
                if hp : p < pts.size then
                  (pts[p]'hp).1 < (pts[k]'hk).1 ∧ (pts[p]'hp).2 < (pts[k]'hk).2
                else False) :=
              Finset.mem_filter.mpr
                ⟨Finset.mem_Ico.mpr ⟨hp1, hp2⟩, by simp only [hp_sz, ↓reduceDIte]; exact ⟨hex, hev⟩⟩
            exact Finset.le_sup (f := target) hmem
          · refine Finset.sup_le fun p hp ↦ ?_
            obtain ⟨hp_ico, hp_cond⟩ := Finset.mem_filter.mp hp
            have ⟨hp1, hp2⟩ := Finset.mem_Ico.mp hp_ico
            have hp_sz : p < pts.size := by omega
            simp only [hp_sz, ↓reduceDIte] at hp_cond
            set e : Lex (ℕ × ℕ) := toLex ((arrGet pts p (0, 0)).1, p)
            have he_in : e ∈ ([] ++ sLeft.ret).toFinset :=
              List.mem_toFinset.mpr (by simpa using (hsL_mem e).mpr ⟨p, hp1, hp2, rfl⟩)
            have hcond : (ofLex e).1 < (arrGet pts k (0, 0)).1 ∧
                (arrGet pts (ofLex e).2 (0, 0)).2 < (pts[k]'hk).2 := by
              simp only [e, ofLex_toLex, arrGet_of_lt pts hp_sz, arrGet_of_lt pts hk]
              exact hp_cond
            have hmem : e ∈ ([] ++ sLeft.ret).toFinset.filter (fun u : Lex (ℕ × ℕ) ↦
                (ofLex u).1 < (arrGet pts k (0, 0)).1 ∧
                (arrGet pts (ofLex u).2 (0, 0)).2 < (pts[k]'hk).2) :=
              Finset.mem_filter.mpr ⟨he_in, hcond⟩
            exact Finset.le_sup (f := fun u : Lex (ℕ × ℕ) ↦ target (ofLex u).2) hmem
        have heq' : arrGet dp2 k 0 = max (arrGet dp1 k 0)
            (1 + (([] ++ sLeft.ret).toFinset.filter fun e : Lex (ℕ × ℕ) ↦
              (ofLex e).1 < (arrGet pts k (0, 0)).1 ∧
              (arrGet pts (ofLex e).2 (0, 0)).2 < (pts[k]'hk).2).sup
                (fun e ↦ target (ofLex e).2)) := by
          dsimp only [dp2]
          exact heq.trans (by congr 3)
        rw [heq', hdp1_k, hsup_eq]
        exact cdqPrefixBest_split pts target hlo_mid hk
      have hrecR := ih (hi - mid) h2_lt mid hi dp2 seg3 rfl hmid_hi hhi_sz hsweep.1 hreset.1
        hdp2_mid_hi
      have hR_not_mem : ∀ k, (k < mid ∨ hi ≤ k) → k ∉ sRight.ret.map (fun r ↦ (ofLex r).2) := by
        intro k hk hmem
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨k', hk'1, hk'2, rfl⟩ := (hsR_mem e).mp he
        simp only [ofLex_toLex] at hk
        omega
      simp only [TimeM.ret_bind, TimeM.time_bind, time_tickRes, Resource.add_time,
        Resource.add_peakSpace]
      refine ⟨hrecR.1, ?_, ?_, hrecR.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · intro k hnot
        have hk_R : k < mid ∨ hi ≤ k := by omega
        have hk_L : k < lo ∨ mid ≤ k := by omega
        rw [hrecR.2.1 k hk_R, hsweep.2.1 k (hR_not_mem k hk_R), hrecL.2.1 k hk_L]
      · intro k hk1 hk2
        by_cases hkm : k < mid
        · rw [hrecR.2.1 k (Or.inl hkm), hsweep.2.1 k (hR_not_mem k (Or.inl hkm))]
          exact hrecL.2.2.1 k hk1 hkm
        · exact hrecR.2.2.1 k (by omega) hk2
      · rw [hrecR.2.2.2.2.1, hreset.2.1, hsweep.2.2.2.2.2.2.1, hrecL.2.2.2.2.1]
      · rw [hrecR.2.2.2.2.2.1, hreset.2.2.1, hsweep.2.2.2.2.2.2.2.1, hrecL.2.2.2.2.2.1]
      · set c := Nat.clog 2 L
        set H := seg.height
        set L1 := mid - lo
        set L2 := hi - mid
        have hL12 : L1 + L2 = L := by omega
        have hc_pos : 1 ≤ c := Nat.clog_pos (by decide) (by omega)
        have hc1 : Nat.clog 2 L1 + 1 ≤ c := by
          have hle1 : L1 ≤ L / 2 := by omega
          exact le_trans (Nat.add_le_add_right (Nat.clog_mono_right 2 hle1) 1)
            (clog2_floor_half_le_cdq L hL_ge2)
        have hc2 : Nat.clog 2 L2 + 1 ≤ c := by
          have hle2 : L2 ≤ (L + 1) / 2 := by omega
          exact le_trans (Nat.add_le_add_right (Nat.clog_mono_right 2 hle2) 1)
            (clog2_sub_half_le_cdq L hL_ge2)
        have hlenL : sLeft.ret.length = L1 := by rw [hsL.2.length_eq]; simp [leftRaw, L1]
        have hlenR : sRight.ret.length = L2 := by rw [hsR.2.length_eq]; simp [rightRaw, L2]
        have hrawL : leftRaw.length = L1 := by simp [leftRaw, L1]
        have hrawR : rightRaw.length = L2 := by simp [rightRaw, L2]
        have ht_sL : sLeft.time ≤ L1 * c := by
          rw [hrawL] at htL_sort
          exact le_trans htL_sort (Nat.mul_le_mul_left L1 (by omega))
        have ht_sR : sRight.time ≤ L2 * c := by
          rw [hrawR] at htR_sort
          exact le_trans htR_sort (Nat.mul_le_mul_left L2 (by omega))
        have ht_sw : sweepRes.time.time ≤ L * (H + 1) := by
          have h := hsweep.2.2.2.2.2.2.2.2.1
          rw [hlenL, hlenR, hL12, hrecL.2.2.2.2.2.1] at h
          exact h
        have ht_rs : (cdqReset pushed seg2).time.time ≤ L1 * (H + 1) := by
          have h := hreset.2.2.2.1
          rw [hsweep.2.2.2.2.2.2.2.1, hrecL.2.2.2.2.2.1] at h
          have hp_le : pushed.length ≤ L1 := by
            have := hsweep.2.2.2.2.2.1
            simp only [List.length_nil, Nat.zero_add, hlenL] at this
            exact this
          exact le_trans h (Nat.mul_le_mul_right (H + 1) hp_le)
        set W := 2 * H + 3 + c
        have ht_recL : (cdqRec pts spaceBudget lo mid dp seg).time.time ≤ L1 * (c - 1) * W := by
          have h := hrecL.2.2.2.2.2.2.1
          have hmul : L1 * Nat.clog 2 L1 * (2 * H + 3 + Nat.clog 2 L1) ≤ L1 * (c - 1) * W :=
            Nat.mul_le_mul (Nat.mul_le_mul_left L1 (by omega)) (by omega)
          exact le_trans h hmul
        have ht_recR : (cdqRec pts spaceBudget mid hi dp2 seg3).time.time ≤ L2 * (c - 1) * W := by
          have h := hrecR.2.2.2.2.2.2.1
          rw [hreset.2.2.1, hsweep.2.2.2.2.2.2.2.1, hrecL.2.2.2.2.2.1] at h
          have hmul : L2 * Nat.clog 2 L2 * (2 * H + 3 + Nat.clog 2 L2) ≤ L2 * (c - 1) * W :=
            Nat.mul_le_mul (Nat.mul_le_mul_left L2 (by omega)) (by omega)
          exact le_trans h hmul
        have hwork : (hi - lo + sLeft.time + sRight.time) + sweepRes.time.time +
            (cdqReset pushed seg2).time.time ≤ L * W := by
          have hL1_le : L1 * (H + 1) ≤ L * (H + 1) := Nat.mul_le_mul_right (H + 1) (by omega)
          have h1 : L1 * c + L2 * c = L * c := by rw [← Nat.add_mul, hL12]
          have h2 : L + L * c + L * (H + 1) + L * (H + 1) = L * W := by
            dsimp only [W]; ring
          omega
        have htot : L1 * (c - 1) * W + L2 * (c - 1) * W + L * W = L * c * W := by
          have hsub : c - 1 + 1 = c := by omega
          calc L1 * (c - 1) * W + L2 * (c - 1) * W + L * W
              = (L1 + L2) * (c - 1) * W + L * W := by ring
            _ = L * (c - 1) * W + L * W := by rw [hL12]
            _ = L * (c - 1 + 1) * W := by ring
            _ = L * c * W := by rw [hsub]
        change (cdqRec pts spaceBudget lo mid dp seg).time.time +
          ((hi - lo + sLeft.time + sRight.time) +
            (sweepRes.time.time +
              ((cdqReset pushed seg2).time.time +
                (cdqRec pts spaceBudget mid hi dp2 seg3).time.time))) ≤ L * c * W
        omega
      · rw [hsweep.2.2.2.2.2.2.2.2.2, hreset.2.2.2.2]
        exact max_le hrecL.2.2.2.2.2.2.2
          (max_le le_rfl (max_le (Nat.zero_le _) (max_le (Nat.zero_le _) hrecR.2.2.2.2.2.2.2)))

end CDQEngine

section SparseDAGCDQSec

variable {α : Type*} [LinearOrder α]

/-! ### Applying CDQ to `sparsePreproc A B` (`O(M)` DAG-Pass Space) -/

/-- Linear peak scan over aligned arrays `dpInc` (in forward order) and `dpDecRev` (in reversed
order): computes `max_{0 ≤ k < M} (dpInc[k] + dpDecRev[M - 1 - k] - 1)` in `M` steps. -/
def cdqPeakScan (sp : ℕ) (dpInc dpDecRev : Array ℕ) (k acc : ℕ) : TimeM Resource ℕ :=
  if h : k < dpInc.size then do
    tickRes 1 sp
    let incV := dpInc[k]
    let decV := arrGet dpDecRev (dpInc.size - 1 - k) 0
    cdqPeakScan sp dpInc dpDecRev (k + 1) (max acc (incV + decV - 1))
  else pure acc
termination_by dpInc.size - k

private theorem cdqPeakScan_spec (sp : ℕ) (dpInc dpDecRev : Array ℕ) :
    ∀ (k acc : ℕ), k ≤ dpInc.size →
      let res := cdqPeakScan sp dpInc dpDecRev k acc
      res.ret = max acc ((Finset.Ico k dpInc.size).sup fun j ↦
        arrGet dpInc j 0 + arrGet dpDecRev (dpInc.size - 1 - j) 0 - 1) ∧
      res.time.time = dpInc.size - k ∧
      res.time.peakSpace ≤ sp := by
  intro k acc hk
  induction hd : dpInc.size - k generalizing k acc with
  | zero =>
    rw [cdqPeakScan]
    have hnot : ¬(k < dpInc.size) := by omega
    simp only [hnot, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure, Resource.zero_time,
      Resource.zero_peakSpace, Finset.Ico_eq_empty_of_le (show dpInc.size ≤ k by omega),
      Finset.sup_empty, Nat.bot_eq_zero, Nat.max_zero, Nat.zero_le, and_self]
  | succ d ih =>
    rw [cdqPeakScan]
    have hlt : k < dpInc.size := by omega
    simp only [hlt, ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind, time_tickRes,
      Resource.add_time, Resource.add_peakSpace]
    have hrec := ih (k + 1) (max acc (dpInc[k] + arrGet dpDecRev (dpInc.size - 1 - k) 0 - 1))
      (by omega) (by omega)
    refine ⟨?_, by omega, max_le le_rfl hrec.2.2⟩
    rw [hrec.1, Nat.max_assoc]
    congr 1
    have hico : Finset.Ico k dpInc.size = insert k (Finset.Ico (k + 1) dpInc.size) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sup_insert, arrGet_of_lt dpInc hlt]

/-- Offline CDQ sparse-DAG phase over preprocessed vertices `pp`: runs forward CDQ (`INC`),
backward CDQ (`DEC`) reusing the same `SegTree1D`, and a linear peak scan. -/
def sparseDAG_cdq_pass {A B : List α} (pp : SparsePreproc A B) : TimeM Resource ℕ := do
  let verts := pp.vertices.toArray
  let M := verts.size
  let seg0 := SegTree1D.build 0 pp.maxV
  let spInc := seg0.nodeCount + 5 * M
  let ptsInc := verts.map fun v ↦ (v.rJ0, v.rV0)
  let dp0 := Array.replicate M 1
  tickRes (3 * M + seg0.nodeCount) spInc
  let (dpInc, seg1) ← cdqRec ptsInc spInc 0 M dp0 seg0
  let vertsRev := pp.vertices.reverse.toArray
  let ptsDec := vertsRev.map fun v ↦ (pp.maxJ - 1 - v.rJ0, v.rV0)
  let spDec := seg1.nodeCount + 6 * M
  let dp1 := Array.replicate M 1
  tickRes (3 * M) spDec
  let (dpDecRev, _) ← cdqRec ptsDec spDec 0 M dp1 seg1
  cdqPeakScan (3 * M) dpInc dpDecRev 0 0

/-- Full `O(n + M)`-space, `O((n + m) log(n + 2) + M log²(M + 2))`-time LCBS algorithm using
`sparsePreproc` followed by the offline CDQ sparse-DAG phase `sparseDAG_cdq_pass`. -/
def lcbsSparseDAG_cdq (A B : List α) : TimeM Resource ℕ := do
  let pp ← sparsePreproc A B
  sparseDAG_cdq_pass pp

private theorem cdq_forward_recurrence (A B : List α) :
    let pp := (sparsePreproc A B).ret
    let verts := pp.vertices.toArray
    let ptsInc := verts.map fun v ↦ (v.rJ0, v.rV0)
    let target : ℕ → ℕ := fun k ↦
      if hk : k < verts.size then incLenEndingAt A B (verts[k]'hk).pos else 0
    ∀ k (hk : k < ptsInc.size), target k = cdqPrefixBest ptsInc target k k hk := by
  dsimp only
  have hsp := sparsePreproc_spec A B
  have htopo := sparseDAG_topo_forward A B
  set pp := (sparsePreproc A B).ret
  set verts := pp.vertices.toArray
  set ptsInc := verts.map fun v ↦ (v.rJ0, v.rV0)
  set target : ℕ → ℕ := fun k ↦
    if hk : k < verts.size then incLenEndingAt A B (verts[k]'hk).pos else 0
  have hnd : pp.vertices.Nodup := List.Nodup.of_map (fun v ↦ v.pos) hsp.1
  intro k hk
  have hk_v : k < verts.size := by simpa [ptsInc] using hk
  have hk_len : k < pp.vertices.length := by simpa [verts] using hk_v
  set v := verts[k]'hk_v
  have hv_eq : pp.vertices[k]'hk_len = v := rfl
  have hsplit : pp.vertices = pp.vertices.take k ++ v :: pp.vertices.drop (k + 1) := by
    rw [← hv_eq]
    exact (List.take_append_drop k pp.vertices).symm.trans
      (by rw [List.drop_eq_getElem_cons hk_len])
  have hmem_take : ∀ p (hp : p < pp.vertices.length),
      pp.vertices[p]'hp ∈ pp.vertices.take k ↔ p < k := by
    intro p hp
    constructor
    · intro hmem
      obtain ⟨q, hq, hget⟩ := List.mem_iff_getElem.mp hmem
      have hq_lt : q < k := by rw [List.length_take] at hq; omega
      have hq_len : q < pp.vertices.length := by omega
      have heq : pp.vertices[q]'hq_len = pp.vertices[p]'hp := by
        simpa [List.getElem_take] using hget
      have hqp : q = p :=
        congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨q, hq_len⟩)
          (a₂ := ⟨p, hp⟩) heq)
      omega
    · intro hpk
      exact List.mem_iff_getElem.mpr ⟨p, by rw [List.length_take]; omega, by simp⟩
  simp only [target, hk_v, ↓reduceDIte, cdqPrefixBest]
  rw [incLenEndingAt_eq A B v.pos]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun u hu ↦ ?_
    have hinc : incEdge u v.pos := (Finset.mem_filter.mp hu).2
    obtain ⟨w, hw_mem, rfl⟩ := List.mem_map.mp (hsp.2.1 u)
    obtain ⟨p, hp_len, hp_get⟩ := List.mem_iff_getElem.mp hw_mem
    have hp_v : p < verts.size := by simpa [verts] using hp_len
    have hp_pts : p < ptsInc.size := by simpa [ptsInc] using hp_v
    have ⟨hw_take, hwrJ, hwrV⟩ := (htopo.2 _ _ v hsplit w hw_mem).mpr hinc
    have hpk : p < k := (hmem_take p hp_len).mp (hp_get.symm ▸ hw_take)
    have hcond : (ptsInc[p]'hp_pts).1 < (ptsInc[k]'hk).1 ∧
        (ptsInc[p]'hp_pts).2 < (ptsInc[k]'hk).2 := by
      simp only [ptsInc, Array.getElem_map]
      have hw_eq : verts[p]'hp_v = w := hp_get
      simpa [hw_eq, v] using ⟨hwrJ, hwrV⟩
    have hmem : p ∈ (Finset.range k).filter (fun p ↦
        if hp : p < ptsInc.size then
          (ptsInc[p]'hp).1 < (ptsInc[k]'hk).1 ∧ (ptsInc[p]'hp).2 < (ptsInc[k]'hk).2
        else False) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hpk, by simp only [hp_pts, ↓reduceDIte]; exact hcond⟩
    have hle := Finset.le_sup (f := target) hmem
    have htp : target p = incLenEndingAt A B w.pos := by
      simp only [target, hp_v, ↓reduceDIte]
      have hw_eq : verts[p]'hp_v = w := hp_get
      rw [hw_eq]
    rwa [htp] at hle
  · refine Finset.sup_le fun p hp ↦ ?_
    obtain ⟨hpk_mem, hp_cond⟩ := Finset.mem_filter.mp hp
    have hpk : p < k := Finset.mem_range.mp hpk_mem
    have hp_pts : p < ptsInc.size := lt_trans hpk hk
    have hp_v : p < verts.size := by simpa [ptsInc] using hp_pts
    have hp_len : p < pp.vertices.length := by simpa [verts] using hp_v
    simp only [hp_pts, ↓reduceDIte, ptsInc, Array.getElem_map] at hp_cond
    set w := verts[p]'hp_v
    have hw_eq : pp.vertices[p]'hp_len = w := rfl
    have hw_mem : w ∈ pp.vertices := hw_eq ▸ List.getElem_mem hp_len
    have hw_take : w ∈ pp.vertices.take k := hw_eq ▸ (hmem_take p hp_len).mpr hpk
    have hinc : incEdge w.pos v.pos :=
      (htopo.2 _ _ v hsplit w hw_mem).mp ⟨hw_take, hp_cond.1, hp_cond.2⟩
    have hmem : w.pos ∈ Finset.univ.filter (fun u : MatchPos A B ↦ incEdge u v.pos) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
    have hle := Finset.le_sup (f := incLenEndingAt A B) hmem
    simpa only [target, hp_v, ↓reduceDIte] using hle

private theorem cdq_backward_recurrence (A B : List α) :
    let pp := (sparsePreproc A B).ret
    let vertsRev := pp.vertices.reverse.toArray
    let ptsDec := vertsRev.map fun v ↦ (pp.maxJ - 1 - v.rJ0, v.rV0)
    let target : ℕ → ℕ := fun k ↦
      if hk : k < vertsRev.size then decLenStartingAt A B (vertsRev[k]'hk).pos else 0
    ∀ k (hk : k < ptsDec.size), target k = cdqPrefixBest ptsDec target k k hk := by
  dsimp only
  have hsp := sparsePreproc_spec A B
  have htopo := sparseDAG_topo_backward A B
  set pp := (sparsePreproc A B).ret
  set vertsRev := pp.vertices.reverse.toArray
  set ptsDec := vertsRev.map fun v ↦ (pp.maxJ - 1 - v.rJ0, v.rV0)
  set target : ℕ → ℕ := fun k ↦
    if hk : k < vertsRev.size then decLenStartingAt A B (vertsRev[k]'hk).pos else 0
  have hnd : pp.vertices.reverse.Nodup :=
    List.nodup_reverse.mpr (List.Nodup.of_map (fun v ↦ v.pos) hsp.1)
  intro k hk
  have hk_v : k < vertsRev.size := by simpa [ptsDec] using hk
  have hk_len : k < pp.vertices.reverse.length := by simpa [vertsRev] using hk_v
  set v := vertsRev[k]'hk_v
  have hv_eq : pp.vertices.reverse[k]'hk_len = v := rfl
  have hsplit : pp.vertices.reverse =
      pp.vertices.reverse.take k ++ v :: pp.vertices.reverse.drop (k + 1) := by
    rw [← hv_eq]
    exact (List.take_append_drop k pp.vertices.reverse).symm.trans
      (by rw [List.drop_eq_getElem_cons hk_len])
  have hmem_take : ∀ p (hp : p < pp.vertices.reverse.length),
      pp.vertices.reverse[p]'hp ∈ pp.vertices.reverse.take k ↔ p < k := by
    intro p hp
    constructor
    · intro hmem
      obtain ⟨q, hq, hget⟩ := List.mem_iff_getElem.mp hmem
      have hq_lt : q < k := by rw [List.length_take] at hq; omega
      have hq_len : q < pp.vertices.reverse.length := by omega
      have heq : pp.vertices.reverse[q]'hq_len = pp.vertices.reverse[p]'hp := by
        simpa [List.getElem_take] using hget
      have hqp : q = p :=
        congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨q, hq_len⟩)
          (a₂ := ⟨p, hp⟩) heq)
      omega
    · intro hpk
      exact List.mem_iff_getElem.mpr ⟨p, by rw [List.length_take]; omega, by simp⟩
  simp only [target, hk_v, ↓reduceDIte, cdqPrefixBest]
  rw [decLenStartingAt_eq A B v.pos]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun u hu ↦ ?_
    have hdec : decEdge v.pos u := (Finset.mem_filter.mp hu).2
    obtain ⟨w, hw_mem, rfl⟩ := List.mem_map.mp (hsp.2.1 u)
    have hw_rev : w ∈ pp.vertices.reverse := List.mem_reverse.mpr hw_mem
    obtain ⟨p, hp_len, hp_get⟩ := List.mem_iff_getElem.mp hw_rev
    have hp_v : p < vertsRev.size := by simpa [vertsRev] using hp_len
    have hp_pts : p < ptsDec.size := by simpa [ptsDec] using hp_v
    have ⟨hw_take, hwrJ, hwrV⟩ := (htopo.2 _ _ v hsplit w hw_mem).mpr hdec
    have hpk : p < k := (hmem_take p hp_len).mp (hp_get.symm ▸ hw_take)
    have hcond : (ptsDec[p]'hp_pts).1 < (ptsDec[k]'hk).1 ∧
        (ptsDec[p]'hp_pts).2 < (ptsDec[k]'hk).2 := by
      simp only [ptsDec, Array.getElem_map]
      have hw_eq : vertsRev[p]'hp_v = w := hp_get
      simpa [hw_eq, v] using ⟨hwrJ, hwrV⟩
    have hmem : p ∈ (Finset.range k).filter (fun p ↦
        if hp : p < ptsDec.size then
          (ptsDec[p]'hp).1 < (ptsDec[k]'hk).1 ∧ (ptsDec[p]'hp).2 < (ptsDec[k]'hk).2
        else False) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hpk, by simp only [hp_pts, ↓reduceDIte]; exact hcond⟩
    have hle := Finset.le_sup (f := target) hmem
    have htp : target p = decLenStartingAt A B w.pos := by
      simp only [target, hp_v, ↓reduceDIte]
      have hw_eq : vertsRev[p]'hp_v = w := hp_get
      rw [hw_eq]
    rwa [htp] at hle
  · refine Finset.sup_le fun p hp ↦ ?_
    obtain ⟨hpk_mem, hp_cond⟩ := Finset.mem_filter.mp hp
    have hpk : p < k := Finset.mem_range.mp hpk_mem
    have hp_pts : p < ptsDec.size := lt_trans hpk hk
    have hp_v : p < vertsRev.size := by simpa [ptsDec] using hp_pts
    have hp_len : p < pp.vertices.reverse.length := by simpa [vertsRev] using hp_v
    simp only [hp_pts, ↓reduceDIte, ptsDec, Array.getElem_map] at hp_cond
    set w := vertsRev[p]'hp_v
    have hw_eq : pp.vertices.reverse[p]'hp_len = w := rfl
    have hw_mem : w ∈ pp.vertices := List.mem_reverse.mp (hw_eq ▸ List.getElem_mem hp_len)
    have hw_take : w ∈ pp.vertices.reverse.take k := hw_eq ▸ (hmem_take p hp_len).mpr hpk
    have hdec : decEdge v.pos w.pos :=
      (htopo.2 _ _ v hsplit w hw_mem).mp ⟨hw_take, hp_cond.1, hp_cond.2⟩
    have hmem : w.pos ∈ Finset.univ.filter (fun u : MatchPos A B ↦ decEdge v.pos u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec⟩
    have hle := Finset.le_sup (f := decLenStartingAt A B) hmem
    simpa only [target, hp_v, ↓reduceDIte] using hle

/-- Correctness and `O(M log²(M + 2))` time / **`O(M)` space** specification of the offline CDQ
sparse-DAG phase `sparseDAG_cdq_pass` on `pp = (sparsePreproc A B).ret`. -/
theorem sparseDAG_cdq_pass_spec (A B : List α) :
    let pp := (sparsePreproc A B).ret
    let M := Fintype.card (MatchPos A B)
    let res := sparseDAG_cdq_pass pp
    res.ret = lcbsLength A B ∧
    res.time.time ≤ 12 * M * (Nat.clog 2 (M + 2) + 2) ^ 2 ∧
    res.time.peakSpace ≤ 8 * M := by
  have hsp := sparsePreproc_spec A B
  set pp := (sparsePreproc A B).ret
  set M := Fintype.card (MatchPos A B)
  have hM : pp.vertices.length = M := hsp.2.2.1
  have hmaxV : pp.maxV ≤ M := hsp.2.2.2.2.2.1
  set verts := pp.vertices.toArray
  have hverts_sz : verts.size = M := by simp [verts, hM]
  set seg0 := SegTree1D.build 0 pp.maxV
  have hseg0_wf := SegTree1D.build_wellFormed 0 pp.maxV
  have hseg0_nc : seg0.nodeCount ≤ 2 * M := by
    have h1 := SegTree1D.build_nodeCount_le 0 pp.maxV
    simp only [Nat.sub_zero] at h1
    exact le_trans h1 (Nat.mul_le_mul_left 2 hmaxV)
  have hseg0_h : seg0.height ≤ Nat.clog 2 pp.maxV + 1 := by
    simpa only [Nat.sub_zero] using SegTree1D.build_height_le 0 pp.maxV
  set spInc := seg0.nodeCount + 5 * verts.size
  set ptsInc := verts.map fun v ↦ (v.rJ0, v.rV0)
  have hptsInc_sz : ptsInc.size = verts.size := by simp [ptsInc]
  have hptsInc_v : ∀ k (hk : k < ptsInc.size), (ptsInc[k]'hk).2 < pp.maxV := by
    intro k hk
    have hk_v : k < verts.size := by omega
    simp only [ptsInc, Array.getElem_map]
    exact (hsp.2.2.2.2.2.2.1 (verts[k]'hk_v) (List.getElem_mem (by simpa [verts] using hk_v))).2
  set targetInc : ℕ → ℕ := fun k ↦
    if hk : k < verts.size then incLenEndingAt A B (verts[k]'hk).pos else 0
  set dp0 := Array.replicate verts.size 1
  have hcdqInc := cdqRec_spec ptsInc targetInc pp.maxV spInc hptsInc_v
    (cdq_forward_recurrence A B) verts.size 0 verts.size dp0 seg0 (Nat.sub_zero _)
    (Nat.zero_le _) (le_of_eq hptsInc_sz.symm) (by simp [dp0, hptsInc_sz]) hseg0_wf
    (fun k hk _ _ ↦ by
      rw [cdqPrefixBest_zero, arrGet_of_lt dp0 (by simp [dp0]; omega)]
      simp [dp0])
  set resInc := cdqRec ptsInc spInc 0 verts.size dp0 seg0
  set dpInc := resInc.ret.1
  set seg1 := resInc.ret.2
  set vertsRev := pp.vertices.reverse.toArray
  have hvertsRev_sz : vertsRev.size = verts.size := by simp [vertsRev, verts]
  set ptsDec := vertsRev.map fun v ↦ (pp.maxJ - 1 - v.rJ0, v.rV0)
  have hptsDec_sz : ptsDec.size = verts.size := by simp [ptsDec, hvertsRev_sz]
  have hptsDec_v : ∀ k (hk : k < ptsDec.size), (ptsDec[k]'hk).2 < pp.maxV := by
    intro k hk
    have hk_v : k < vertsRev.size := by omega
    simp only [ptsDec, Array.getElem_map]
    have hmem : vertsRev[k]'hk_v ∈ pp.vertices :=
      List.mem_reverse.mp (List.getElem_mem (by simpa [vertsRev] using hk_v))
    exact (hsp.2.2.2.2.2.2.1 _ hmem).2
  set targetDec : ℕ → ℕ := fun k ↦
    if hk : k < vertsRev.size then decLenStartingAt A B (vertsRev[k]'hk).pos else 0
  set spDec := seg1.nodeCount + 6 * verts.size
  set dp1 := Array.replicate verts.size 1
  have hcdqDec := cdqRec_spec ptsDec targetDec pp.maxV spDec hptsDec_v
    (cdq_backward_recurrence A B) verts.size 0 verts.size dp1 seg1 (Nat.sub_zero _)
    (Nat.zero_le _) (le_of_eq hptsDec_sz.symm) (by simp [dp1, hptsDec_sz])
    hcdqInc.2.2.2.1
    (fun k hk _ _ ↦ by
      rw [cdqPrefixBest_zero, arrGet_of_lt dp1 (by simp [dp1]; omega)]
      simp [dp1])
  set resDec := cdqRec ptsDec spDec 0 verts.size dp1 seg1
  set dpDecRev := resDec.ret.1
  have hdpInc_sz : dpInc.size = verts.size := hcdqInc.1.trans hptsInc_sz
  have hscan := cdqPeakScan_spec (3 * verts.size) dpInc dpDecRev 0 0 (Nat.zero_le _)
  simp only [sparseDAG_cdq_pass, TimeM.ret_bind, TimeM.time_bind, time_tickRes,
    Resource.add_time, Resource.add_peakSpace]
  refine ⟨?_, ?_, ?_⟩
  · rw [hscan.1, Nat.zero_max, lcbsLength_eq_sup_peak]
    apply le_antisymm
    · refine Finset.sup_le fun j hj ↦ ?_
      have hj_sz : j < dpInc.size := (Finset.mem_Ico.mp hj).2
      have hj_v : j < verts.size := by omega
      have hrev_idx : dpInc.size - 1 - j < vertsRev.size := by omega
      have hinc_j : arrGet dpInc j 0 = incLenEndingAt A B (verts[j]'hj_v).pos := by
        have h := hcdqInc.2.2.1 j (Nat.zero_le _) hj_v
        simpa only [targetInc, hj_v, ↓reduceDIte] using h
      have hdec_j : arrGet dpDecRev (dpInc.size - 1 - j) 0 =
          decLenStartingAt A B (vertsRev[dpInc.size - 1 - j]'hrev_idx).pos := by
        have h := hcdqDec.2.2.1 (dpInc.size - 1 - j) (Nat.zero_le _) (by omega)
        simpa only [targetDec, hrev_idx, ↓reduceDIte] using h
      have hv_rev_eq : vertsRev[dpInc.size - 1 - j]'hrev_idx = verts[j]'hj_v := by
        change pp.vertices.reverse[dpInc.size - 1 - j]'(by simpa [vertsRev] using hrev_idx) =
          pp.vertices[j]'(by simpa [verts] using hj_v)
        rw [List.getElem_reverse]
        congr 1
        have : pp.vertices.length = dpInc.size := by simpa [verts] using hdpInc_sz.symm
        omega
      rw [hinc_j, hdec_j, hv_rev_eq]
      exact Finset.le_sup
        (f := fun u : MatchPos A B ↦ incLenEndingAt A B u + decLenStartingAt A B u - 1)
        (Finset.mem_univ (verts[j]'hj_v).pos)
    · refine Finset.sup_le fun u _ ↦ ?_
      obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp (hsp.2.1 u)
      obtain ⟨j, hj_len, hj_get⟩ := List.mem_iff_getElem.mp hv_mem
      have hj_v : j < verts.size := by simpa [verts] using hj_len
      have hj_sz : j < dpInc.size := by omega
      have hrev_idx : dpInc.size - 1 - j < vertsRev.size := by omega
      have hinc_j : arrGet dpInc j 0 = incLenEndingAt A B v.pos := by
        have h := hcdqInc.2.2.1 j (Nat.zero_le _) hj_v
        have hvj : verts[j]'hj_v = v := hj_get
        simpa only [targetInc, hj_v, ↓reduceDIte, hvj] using h
      have hv_rev_eq : vertsRev[dpInc.size - 1 - j]'hrev_idx = v := by
        change pp.vertices.reverse[dpInc.size - 1 - j]'(by simpa [vertsRev] using hrev_idx) = v
        rw [List.getElem_reverse]
        have : pp.vertices.length = dpInc.size := by simpa [verts] using hdpInc_sz.symm
        have hidx : pp.vertices.length - 1 - (dpInc.size - 1 - j) = j := by omega
        simpa [hidx] using hj_get
      have hdec_j : arrGet dpDecRev (dpInc.size - 1 - j) 0 = decLenStartingAt A B v.pos := by
        have h := hcdqDec.2.2.1 (dpInc.size - 1 - j) (Nat.zero_le _) (by omega)
        simpa only [targetDec, hrev_idx, ↓reduceDIte, hv_rev_eq] using h
      have hle := Finset.le_sup
        (f := fun j ↦ arrGet dpInc j 0 + arrGet dpDecRev (dpInc.size - 1 - j) 0 - 1)
        (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hj_sz⟩)
      simpa only [hinc_j, hdec_j] using hle
  · set L := Nat.clog 2 (M + 2) + 2
    have hL_ge2 : 2 ≤ L := by omega
    have hclog_M : Nat.clog 2 M ≤ Nat.clog 2 (M + 2) := Nat.clog_mono_right 2 (by omega)
    have hclog_V : Nat.clog 2 pp.maxV ≤ Nat.clog 2 (M + 2) :=
      le_trans (Nat.clog_mono_right 2 hmaxV) hclog_M
    have hW_le : 2 * seg0.height + 3 + Nat.clog 2 M ≤ 3 * L := by omega
    have ht_inc : resInc.time.time ≤ 3 * M * L ^ 2 := by
      have h := hcdqInc.2.2.2.2.2.2.1
      rw [hverts_sz] at h
      have h1 : M * Nat.clog 2 M * (2 * seg0.height + 3 + Nat.clog 2 M) ≤ M * L * (3 * L) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M (by omega)) hW_le
      have h2 : M * L * (3 * L) = 3 * M * L ^ 2 := by ring
      omega
    have ht_dec : resDec.time.time ≤ 3 * M * L ^ 2 := by
      have h := hcdqDec.2.2.2.2.2.2.1
      rw [hverts_sz, hcdqInc.2.2.2.2.2.1] at h
      have h1 : M * Nat.clog 2 M * (2 * seg0.height + 3 + Nat.clog 2 M) ≤ M * L * (3 * L) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M (by omega)) hW_le
      have h2 : M * L * (3 * L) = 3 * M * L ^ 2 := by ring
      omega
    have ht_scan : (cdqPeakScan (3 * verts.size) dpInc dpDecRev 0 0).time.time = M := by
      rw [hscan.2.1, Nat.sub_zero, hdpInc_sz, hverts_sz]
    have h3ML2 : 3 * M * L ^ 2 = 3 * (M * L ^ 2) := by ring
    have h12ML2 : 12 * M * L ^ 2 = 12 * (M * L ^ 2) := by ring
    have hlin : (3 * verts.size + seg0.nodeCount) + (3 * verts.size) + M ≤ 9 * M := by omega
    have h9 : 9 * M ≤ 6 * (M * L ^ 2) := by
      have h4 : 4 ≤ L ^ 2 := by nlinarith
      have : 4 * M ≤ M * L ^ 2 := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left M h4
      omega
    change (3 * verts.size + seg0.nodeCount) +
      (resInc.time.time +
        (3 * verts.size +
          (resDec.time.time + (cdqPeakScan (3 * verts.size) dpInc dpDecRev 0 0).time.time))) ≤
      12 * M * L ^ 2
    omega
  · have hsp1 : spInc ≤ 8 * M := by omega
    have hsp2 : spDec ≤ 8 * M := by
      have hnc : seg1.nodeCount = seg0.nodeCount := hcdqInc.2.2.2.2.1
      omega
    have hsp3 : 3 * verts.size ≤ 8 * M := by omega
    exact max_le hsp1 (max_le (le_trans hcdqInc.2.2.2.2.2.2.2 hsp1)
      (max_le hsp2 (max_le (le_trans hcdqDec.2.2.2.2.2.2.2 hsp2) (le_trans hscan.2.2 hsp3))))

/-- Correctness of the CDQ companion algorithm `lcbsSparseDAG_cdq`: computes exact
`lcbsLength A B`. -/
theorem lcbsSparseDAG_cdq_correct (A B : List α) :
    (lcbsSparseDAG_cdq A B).ret = lcbsLength A B := by
  simp only [lcbsSparseDAG_cdq, TimeM.ret_bind]
  exact (sparseDAG_cdq_pass_spec A B).1

/-- Time and space bounds for the CDQ companion algorithm `lcbsSparseDAG_cdq`: achieves both
`O((n + m) log(n + 2) + M log²(M + 2))` time AND `O(n + M)` total auxiliary space (with `≤ 8M`
space in the sparse-DAG phase, fulfilling the `O(M)` space bound of `thm:sparseLCBS`). -/
theorem lcbsSparseDAG_cdq_time_space (A B : List α) :
    let M := Fintype.card (MatchPos A B)
    (lcbsSparseDAG_cdq A B).time.time ≤
      (A.length + 3 * B.length) * (Nat.clog 2 (A.length + 2) + 2) +
        20 * M * (Nat.clog 2 (M + 2) + 2) ^ 2 ∧
    (lcbsSparseDAG_cdq A B).time.peakSpace ≤ 4 * A.length + 8 * M := by
  have hsp := sparsePreproc_spec A B
  have hpass := sparseDAG_cdq_pass_spec A B
  set M := Fintype.card (MatchPos A B)
  set L := Nat.clog 2 (M + 2) + 2
  have hL_ge2 : 2 ≤ L := by omega
  have hML_le : M * L ≤ M * L ^ 2 := by
    have hL_le : L ≤ L ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right L (by omega)
    exact Nat.mul_le_mul_left M hL_le
  have h5ML : 5 * M * L ≤ 5 * (M * L ^ 2) := by
    have : 5 * M * L = 5 * (M * L) := by ring
    omega
  have h12ML2 : 12 * M * L ^ 2 = 12 * (M * L ^ 2) := by ring
  have h20ML2 : 20 * M * L ^ 2 = 20 * (M * L ^ 2) := by ring
  simp only [lcbsSparseDAG_cdq, TimeM.time_bind, Resource.add_time, Resource.add_peakSpace]
  have hpp_t : (sparsePreproc A B).time.time ≤
      (A.length + 3 * B.length) * (Nat.clog 2 (A.length + 2) + 2) + 5 * M * L :=
    hsp.2.2.2.2.2.2.2.2.1
  have hpp_s : (sparsePreproc A B).time.peakSpace ≤ 4 * A.length + 6 * M :=
    hsp.2.2.2.2.2.2.2.2.2
  have hp_t : (sparseDAG_cdq_pass (sparsePreproc A B).ret).time.time ≤ 12 * M * L ^ 2 :=
    hpass.2.1
  have hp_s : (sparseDAG_cdq_pass (sparsePreproc A B).ret).time.peakSpace ≤ 8 * M :=
    hpass.2.2
  refine ⟨?_, max_le (by omega) (by omega)⟩
  change (sparsePreproc A B).time.time + (sparseDAG_cdq_pass (sparsePreproc A B).ret).time.time ≤
    (A.length + 3 * B.length) * (Nat.clog 2 (A.length + 2) + 2) + 20 * M * L ^ 2
  omega

/-- Verification of the CDQ companion `lcbsSparseDAG_cdq` on the paper's running example
(`main.tex:294-318, 979-1041`). -/
theorem lcbsSparseDAG_cdq_example : (lcbsSparseDAG_cdq exampleA exampleB).ret = 4 := by
  rw [lcbsSparseDAG_cdq_correct, lcbsLength_example]

end SparseDAGCDQSec

end Papers.arxiv_2511_08958
