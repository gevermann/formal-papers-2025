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
# Section 3.2–3.5: Algorithm 5 (`LCBS_SparseDAG`), Lemma `lem:dp`, `thm:corr`, and `thm:sparseLCBS`

This module formalizes the two 2-D range-tree passes, correctness proofs, and complexity bounds of
Section 3 (`main.tex:805-1160`) of `arXiv:2511.08958`:

* **Algorithm 5 (`algo:sparseLCBS`, `main.tex:833-881`)**: `lcbsSparseDAG` executes the forward
  (`sparseForwardPass`) and backward (`sparseBackwardPass`) 2-D range-tree passes over
  `sparsePreproc A B` followed by a linear peak scan.
* **Lemma `lem:dp` (`main.tex:1091-1097`)**: `sparseDAG_forward_dp` and `sparseDAG_backward_dp`
  verify exact `INC[v] = 1 + max_{u → v} INC[u] = incLenEndingAt A B v` and
  `DEC[v] = 1 + max_{v →_dec w} DEC[w] = decLenStartingAt A B v`.
* **Theorem `thm:corr` (`main.tex:1110-1112`)**: `lcbsSparseDAG_correct` proves
  `(lcbsSparseDAG A B).ret = lcbsLength A B`.
* **Theorem `thm:sparseLCBS` (`main.tex:1139-1159`)**: `lcbsSparseDAG_time_space` proves the
  `O((n + m) log(n + 2) + M log²(M + 2))` time bound and `O(n + M log(M + 2))` range-tree space
  bound (see `rangeTree2D_space_lower_bound` in `RangeTree2D.lean` for the `Ω(M log M)` 2-D range
  tree lower bound, and `SparseDAGCDQ.lean` for the CDQ companion achieving `O(M)` DAG-pass space).
-/

public section

namespace Papers.arxiv_2511_08958

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM
open scoped List

section SparseDAGSec

variable {α : Type*} [LinearOrder α]

/-! ### Building Sorted Per-Column `y`-Lists for `RangeTree2D` -/

/-- Prepend `y` to a sorted list while deduplicating equal heads. -/
private def insertSortedHead (y : ℕ) : List ℕ → List ℕ
  | [] => [y]
  | z :: zs => if y = z then z :: zs else y :: z :: zs

/-- Construct the per-column sorted deduplicated `y`-coordinate function from a lex-sorted list of
2-D coordinate pairs `(x, y)` in a single linear pass. -/
def sparseBuildColYs : List (ℕ ×ₗ ℕ) → (ℕ → List ℕ)
  | [] => fun _ ↦ []
  | p :: rest =>
    let f := sparseBuildColYs rest
    Function.update f (ofLex p).1 (insertSortedHead (ofLex p).2 (f (ofLex p).1))

private theorem sparseBuildColYs_spec :
    ∀ (l : List (ℕ ×ₗ ℕ)), l.Pairwise (· ≤ ·) →
      let colYs := sparseBuildColYs l
      (∀ x, (colYs x).Pairwise (· < ·)) ∧
      (∀ x y, y ∈ colYs x ↔ toLex (x, y) ∈ l) ∧
      (∀ maxX, ∑ x ∈ Finset.Ico 0 maxX, (colYs x).length ≤ l.length) := by
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨fun _ ↦ by simp [sparseBuildColYs], fun _ _ ↦ by simp [sparseBuildColYs],
      fun _ ↦ by simp [sparseBuildColYs]⟩
  | cons p rest ih =>
    intro hpw
    rcases List.pairwise_cons.mp hpw with ⟨hhead, hrest⟩
    have hih := ih hrest
    set px := (ofLex p).1
    set py := (ofLex p).2
    have hpx : (ofLex p).1 = px := rfl
    have hpy : (ofLex p).2 = py := rfl
    set f := sparseBuildColYs rest
    have hpy_le : ∀ z ∈ f px, py ≤ z := by
      intro z hz
      have hmem : toLex (px, z) ∈ rest := (hih.2.1 px z).mp hz
      have hle : p ≤ toLex (px, z) := hhead (toLex (px, z)) hmem
      rcases Prod.Lex.le_iff.mp hle with hlt | ⟨_, h2⟩
      · exact absurd hlt (lt_irrefl px)
      · exact h2
    have hmem_ins : ∀ y, y ∈ insertSortedHead py (f px) ↔ y = py ∨ y ∈ f px := by
      intro y
      cases hfx : f px with
      | nil => simp [insertSortedHead]
      | cons z zs =>
        simp only [insertSortedHead]
        split_ifs with hyz
        · subst hyz; simp
        · simp
    have hstrict_ins : (insertSortedHead py (f px)).Pairwise (· < ·) := by
      have hfx_pw := hih.1 px
      cases hfx : f px with
      | nil => simp [insertSortedHead]
      | cons z zs =>
        rw [hfx] at hfx_pw hpy_le
        simp only [insertSortedHead]
        split_ifs with hyz
        · exact hfx_pw
        · rw [List.pairwise_cons]
          refine ⟨fun w hw ↦ ?_, hfx_pw⟩
          have hltz : py < z := lt_of_le_of_ne (hpy_le z (List.mem_cons_self ..)) hyz
          rcases List.mem_cons.mp hw with rfl | hzs
          · exact hltz
          · exact lt_trans hltz ((List.pairwise_cons.mp hfx_pw).1 w hzs)
    have hlen_ins : (insertSortedHead py (f px)).length ≤ (f px).length + 1 := by
      cases f px with
      | nil => simp [insertSortedHead]
      | cons z zs =>
        simp only [insertSortedHead]
        split_ifs <;> simp
    refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun maxX ↦ ?_⟩
    · simp only [sparseBuildColYs, hpx, hpy]
      change (Function.update f px (insertSortedHead py (f px)) x).Pairwise (· < ·)
      by_cases hx : x = px
      · subst hx; simpa [Function.update_self] using hstrict_ins
      · simpa [Function.update_of_ne hx] using hih.1 x
    · simp only [sparseBuildColYs, hpx, hpy]
      change y ∈ Function.update f px (insertSortedHead py (f px)) x ↔ toLex (x, y) ∈ p :: rest
      by_cases hx : x = px
      · subst hx
        rw [Function.update_self, hmem_ins, hih.2.1, List.mem_cons]
        constructor
        · rintro (rfl | h)
          · exact Or.inl (by apply ofLex.injective; rfl)
          · exact Or.inr h
        · rintro (heq | h)
          · left; exact (Prod.mk.inj (congrArg ofLex heq)).2
          · exact Or.inr h
      · rw [Function.update_of_ne hx, hih.2.1, List.mem_cons]
        constructor
        · intro h; exact Or.inr h
        · rintro (heq | h)
          · exact absurd (Prod.mk.inj (congrArg ofLex heq)).1 hx
          · exact h
    · simp only [sparseBuildColYs, hpx, hpy, List.length_cons]
      change ∑ x ∈ Finset.Ico 0 maxX,
        (Function.update f px (insertSortedHead py (f px)) x).length ≤ rest.length + 1
      have hsum_rest := hih.2.2 maxX
      by_cases hmem : px ∈ Finset.Ico 0 maxX
      · have hsplit := Finset.add_sum_erase (Finset.Ico 0 maxX)
          (fun x ↦ (Function.update f px (insertSortedHead py (f px)) x).length) hmem
        have hsplit0 := Finset.add_sum_erase (Finset.Ico 0 maxX) (fun x ↦ (f x).length) hmem
        have herase :
            ∑ x ∈ (Finset.Ico 0 maxX).erase px,
              (Function.update f px (insertSortedHead py (f px)) x).length =
            ∑ x ∈ (Finset.Ico 0 maxX).erase px, (f x).length := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rw [← hsplit, Function.update_self, herase]
        omega
      · have hcongr :
            ∑ x ∈ Finset.Ico 0 maxX,
              (Function.update f px (insertSortedHead py (f px)) x).length =
            ∑ x ∈ Finset.Ico 0 maxX, (f x).length := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Function.update_of_ne (fun heq ↦ hmem (by rwa [← heq]))]
        rw [hcongr]
        omega

/-! ### Algorithm 5 (`LCBS_SparseDAG`, `main.tex:833-881`) -/

/-- Forward 2-D range-tree pass (`main.tex:859-864`). -/
def sparseForwardPass {A B : List α} (rtSpace : ℕ) :
    List (SparseVertex A B) → RangeTree2D → TimeM Resource (List (SparseVertex A B × ℕ))
  | [], _ => pure []
  | v :: rest, rt => do
    let best ← rt.query2D v.rJ0 v.rV0
    let val := best + 1
    let rt' ← rt.update2D v.rJ0 v.rV0 val
    tickRes 1 rtSpace
    let tail ← sparseForwardPass rtSpace rest rt'
    pure ((v, val) :: tail)

/-- Backward 2-D range-tree pass (`main.tex:868-874`) using mirrored rank
`rJHat0 = maxJ - 1 - rJ0`. -/
def sparseBackwardPass {A B : List α} (maxJ rtSpace : ℕ) :
    List (SparseVertex A B) → RangeTree2D → TimeM Resource (List (SparseVertex A B × ℕ))
  | [], _ => pure []
  | v :: rest, rt => do
    let rJHat0 := maxJ - 1 - v.rJ0
    let best ← rt.query2D rJHat0 v.rV0
    let val := best + 1
    let rt' ← rt.update2D rJHat0 v.rV0 val
    tickRes 1 rtSpace
    let tail ← sparseBackwardPass maxJ rtSpace rest rt'
    pure ((v, val) :: tail)

/-- Linear peak scan (`main.tex:877-880`): combines aligned `INC` and `DEC` tables to compute
`max_v (INC[v] + DEC[v] - 1)`. -/
def sparsePeakScan {A B : List α} (sp : ℕ) :
    List (SparseVertex A B × ℕ) → List (SparseVertex A B × ℕ) → ℕ → TimeM Resource ℕ
  | [], _, acc => pure acc
  | _, [], acc => pure acc
  | (_, incVal) :: incRest, (_, decVal) :: decRest, acc => do
    tickRes 1 sp
    sparsePeakScan sp incRest decRest (max acc (incVal + decVal - 1))

/-- **Algorithm 5 (`LCBS_SparseDAG`, `main.tex:833-881`)**: computes `lcbsLength A B` via
pre-processing, two 2-D coordinate-compressed range-tree passes (`RT_inc` and `RT_dec`), and a
linear peak scan, instrumented in `TimeM Resource`. -/
def lcbsSparseDAG (A B : List α) : TimeM Resource ℕ := do
  let pp ← sparsePreproc A B
  let pairsInc := pp.vertices.map fun u ↦ toLex (u.rJ0, u.rV0)
  let sortInc := Cslib.Algorithms.Lean.TimeM.mergeSort pairsInc
  let colYsInc := sparseBuildColYs sortInc.ret
  let rtInc := RangeTree2D.build colYsInc 0 pp.maxJ
  tickRes (pp.vertices.length + sortInc.time + rtInc.space) (rtInc.space + 2 * pp.vertices.length)
  let incList ← sparseForwardPass (rtInc.space + 2 * pp.vertices.length) pp.vertices rtInc
  let pairsDec := pp.vertices.map fun u ↦ toLex (pp.maxJ - 1 - u.rJ0, u.rV0)
  let sortDec := Cslib.Algorithms.Lean.TimeM.mergeSort pairsDec
  let colYsDec := sparseBuildColYs sortDec.ret
  let rtDec := RangeTree2D.build colYsDec 0 pp.maxJ
  tickRes (pp.vertices.length + sortDec.time + rtDec.space) (rtDec.space + 3 * pp.vertices.length)
  let decList ← sparseBackwardPass pp.maxJ (rtDec.space + 3 * pp.vertices.length)
    pp.vertices.reverse rtDec
  sparsePeakScan (3 * pp.vertices.length) incList decList.reverse 0

/-! ### Lemma `lem:dp` (`main.tex:1091-1097`): Exact DP Values -/

private theorem sparseForwardPass_inv (A B : List α) (colYs : ℕ → List ℕ) (rtSpace : ℕ)
    (hcol_mem : ∀ u ∈ (sparsePreproc A B).ret.vertices, u.rV0 ∈ colYs u.rJ0) :
    ∀ (suf pref : List (SparseVertex A B)) (rt : RangeTree2D) (F : ℕ → ℕ → ℕ),
      (sparsePreproc A B).ret.vertices = pref ++ suf →
      rt.WellFormed colYs 0 (sparsePreproc A B).ret.maxJ F →
      (∀ x y, y ∉ colYs x → F x y = 0) →
      (∀ x y, F x y = (Finset.univ.filter (fun u : MatchPos A B ↦
        ∃ w ∈ pref, w.pos = u ∧ w.rJ0 = x ∧ w.rV0 = y)).sup (incLenEndingAt A B)) →
      let res := sparseForwardPass rtSpace suf rt
      res.ret = suf.map (fun v ↦ (v, incLenEndingAt A B v.pos)) ∧
      res.time.time ≤
        suf.length * (1 + 2 * rt.outerHeight *
          (1 + (Nat.log 2 rt.maxInnerSize + 1) + (Nat.clog 2 rt.maxInnerSize + 1))) ∧
      res.time.peakSpace ≤ rtSpace := by
  have hsp := sparsePreproc_spec A B
  have htopo := sparseDAG_topo_forward A B
  set pp := (sparsePreproc A B).ret
  intro suf
  induction suf with
  | nil =>
    intro _ _ _ _ _ _ _
    simp [sparseForwardPass]
  | cons v rest ih =>
    intro pref rt F hsplit hwf hF_zero hF_eq
    have hv_mem : v ∈ pp.vertices := by rw [hsplit]; simp
    have hv_rJ : v.rJ0 < pp.maxJ := (hsp.2.2.2.2.2.2.1 v hv_mem).1
    have hv_col : v.rV0 ∈ colYs v.rJ0 := hcol_mem v hv_mem
    have hq_ret := RangeTree2D.query2D_ret hwf hF_zero v.rJ0 v.rV0
    have hq_ts := RangeTree2D.query2D_time_space hwf v.rJ0 v.rV0
    have hbest_eq : (rt.query2D v.rJ0 v.rV0).ret + 1 = incLenEndingAt A B v.pos := by
      rw [hq_ret, min_eq_right (le_of_lt hv_rJ), incLenEndingAt_eq, Nat.add_comm]
      congr 1
      apply le_antisymm
      · refine Finset.sup_le fun x hx ↦ Finset.sup_le fun y hy ↦ ?_
        rw [hF_eq x y]
        refine Finset.sup_le fun u hu ↦ ?_
        obtain ⟨w, hw_pref, rfl, hwx, hwy⟩ := (Finset.mem_filter.mp hu).2
        have hw_mem : w ∈ pp.vertices := by rw [hsplit]; exact List.mem_append_left _ hw_pref
        have hinc : incEdge w.pos v.pos :=
          (htopo.2 pref rest v hsplit w hw_mem).mp
            ⟨hw_pref, hwx ▸ (Finset.mem_Ico.mp hx).2, hwy ▸ (Finset.mem_Ico.mp hy).2⟩
        exact Finset.le_sup (f := incLenEndingAt A B)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩)
      · refine Finset.sup_le fun u hu ↦ ?_
        have hinc : incEdge u v.pos := (Finset.mem_filter.mp hu).2
        obtain ⟨w, hw_mem, rfl⟩ := List.mem_map.mp (hsp.2.1 u)
        have ⟨hw_pref, hwrJ, hwrV⟩ := (htopo.2 pref rest v hsplit w hw_mem).mpr hinc
        have hle1 : incLenEndingAt A B w.pos ≤ F w.rJ0 w.rV0 := by
          rw [hF_eq]
          exact Finset.le_sup (f := incLenEndingAt A B)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw_pref, rfl, rfl, rfl⟩)
        have hle2 : F w.rJ0 w.rV0 ≤ (Finset.Ico 0 v.rV0).sup (fun y ↦ F w.rJ0 y) :=
          Finset.le_sup (f := fun y ↦ F w.rJ0 y) (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hwrV⟩)
        exact le_trans (le_trans hle1 hle2)
          (Finset.le_sup (f := fun x ↦ (Finset.Ico 0 v.rV0).sup (fun y ↦ F x y))
            (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hwrJ⟩))
    have hupd := RangeTree2D.update2D_spec hwf v.rJ0 v.rV0 ((rt.query2D v.rJ0 v.rV0).ret + 1)
      (Nat.zero_le _) hv_rJ hv_col
    set F' : ℕ → ℕ → ℕ :=
      fun x' y' ↦ if x' = v.rJ0 ∧ y' = v.rV0 then
        max (F v.rJ0 v.rV0) ((rt.query2D v.rJ0 v.rV0).ret + 1) else F x' y'
    have hF'_zero : ∀ x y, y ∉ colYs x → F' x y = 0 := by
      intro x y hnot
      simp only [F']
      split_ifs with hxy
      · exact absurd (hxy.1 ▸ hxy.2 ▸ hv_col) hnot
      · exact hF_zero x y hnot
    have hF'_eq : ∀ x y, F' x y = (Finset.univ.filter (fun u : MatchPos A B ↦
        ∃ w ∈ pref ++ [v], w.pos = u ∧ w.rJ0 = x ∧ w.rV0 = y)).sup (incLenEndingAt A B) := by
      intro x y
      simp only [F', hbest_eq, hF_eq]
      by_cases hxy : x = v.rJ0 ∧ y = v.rV0
      · rcases hxy with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        have hset : Finset.univ.filter (fun u : MatchPos A B ↦
            ∃ w ∈ pref ++ [v], w.pos = u ∧ w.rJ0 = v.rJ0 ∧ w.rV0 = v.rV0) =
            insert v.pos (Finset.univ.filter (fun u : MatchPos A B ↦
              ∃ w ∈ pref, w.pos = u ∧ w.rJ0 = v.rJ0 ∧ w.rV0 = v.rV0)) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨w, hw | rfl, rfl, h1, h2⟩
            · exact Or.inr ⟨w, hw, rfl, h1, h2⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨w, hw, rfl, h1, h2⟩)
            · exact ⟨v, Or.inr rfl, rfl, rfl, rfl⟩
            · exact ⟨w, Or.inl hw, rfl, h1, h2⟩
        rw [hset, Finset.sup_insert, max_comm]
      · simp only [hxy, ↓reduceIte]
        congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append,
          List.mem_singleton]
        constructor
        · rintro ⟨w, hw, h1, h2, h3⟩; exact ⟨w, Or.inl hw, h1, h2, h3⟩
        · rintro ⟨w, hw | rfl, h1, h2, h3⟩
          · exact ⟨w, hw, h1, h2, h3⟩
          · exact absurd ⟨h2.symm, h3.symm⟩ hxy
    have hsplit' : pp.vertices = (pref ++ [v]) ++ rest := by simpa [List.append_assoc] using hsplit
    have hrec := ih (pref ++ [v]) (rt.update2D v.rJ0 v.rV0 ((rt.query2D v.rJ0 v.rV0).ret + 1)).ret
      F' hsplit' hupd.1 hF'_zero hF'_eq
    simp only [sparseForwardPass, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
      time_tickRes, Resource.add_time, Resource.add_peakSpace, Resource.zero_time,
      Resource.zero_peakSpace, Nat.add_zero, Nat.max_zero]
    refine ⟨by rw [hrec.1, hbest_eq]; rfl, ?_, ?_⟩
    · have htq := hq_ts.1
      have htu := hupd.2.2.2.2.1
      have htr := hrec.2.1
      rw [hupd.2.2.1, hupd.2.2.2.1] at htr
      simp only [List.length_cons]
      nlinarith
    · rw [hq_ts.2, hupd.2.2.2.2.2]
      exact max_le (Nat.zero_le _) (max_le (Nat.zero_le _) (max_le le_rfl hrec.2.2))

private theorem sparseBackwardPass_inv (A B : List α) (colYs : ℕ → List ℕ) (rtSpace : ℕ)
    (hcol_mem : ∀ u ∈ (sparsePreproc A B).ret.vertices,
      u.rV0 ∈ colYs ((sparsePreproc A B).ret.maxJ - 1 - u.rJ0)) :
    ∀ (suf pref : List (SparseVertex A B)) (rt : RangeTree2D) (F : ℕ → ℕ → ℕ),
      (sparsePreproc A B).ret.vertices.reverse = pref ++ suf →
      rt.WellFormed colYs 0 (sparsePreproc A B).ret.maxJ F →
      (∀ x y, y ∉ colYs x → F x y = 0) →
      (∀ x y, F x y = (Finset.univ.filter (fun u : MatchPos A B ↦
        ∃ w ∈ pref, w.pos = u ∧ ((sparsePreproc A B).ret.maxJ - 1 - w.rJ0) = x ∧
          w.rV0 = y)).sup (decLenStartingAt A B)) →
      let res := sparseBackwardPass (sparsePreproc A B).ret.maxJ rtSpace suf rt
      res.ret = suf.map (fun v ↦ (v, decLenStartingAt A B v.pos)) ∧
      res.time.time ≤
        suf.length * (1 + 2 * rt.outerHeight *
          (1 + (Nat.log 2 rt.maxInnerSize + 1) + (Nat.clog 2 rt.maxInnerSize + 1))) ∧
      res.time.peakSpace ≤ rtSpace := by
  have hsp := sparsePreproc_spec A B
  have htopo := sparseDAG_topo_backward A B
  set pp := (sparsePreproc A B).ret
  intro suf
  induction suf with
  | nil =>
    intro _ _ _ _ _ _ _
    simp [sparseBackwardPass]
  | cons v rest ih =>
    intro pref rt F hsplit hwf hF_zero hF_eq
    have hv_mem : v ∈ pp.vertices := by
      have : v ∈ pp.vertices.reverse := by rw [hsplit]; simp
      exact List.mem_reverse.mp this
    have hv_rJ : v.rJ0 < pp.maxJ := (hsp.2.2.2.2.2.2.1 v hv_mem).1
    set xV := pp.maxJ - 1 - v.rJ0
    have hxV_lt : xV < pp.maxJ := by omega
    have hv_col : v.rV0 ∈ colYs xV := hcol_mem v hv_mem
    have hq_ret := RangeTree2D.query2D_ret hwf hF_zero xV v.rV0
    have hq_ts := RangeTree2D.query2D_time_space hwf xV v.rV0
    have hbest_eq : (rt.query2D xV v.rV0).ret + 1 = decLenStartingAt A B v.pos := by
      rw [hq_ret, min_eq_right (le_of_lt hxV_lt), decLenStartingAt_eq, Nat.add_comm]
      congr 1
      apply le_antisymm
      · refine Finset.sup_le fun x hx ↦ Finset.sup_le fun y hy ↦ ?_
        rw [hF_eq x y]
        refine Finset.sup_le fun u hu ↦ ?_
        obtain ⟨w, hw_pref, rfl, hwx, hwy⟩ := (Finset.mem_filter.mp hu).2
        have hw_mem : w ∈ pp.vertices := by
          have : w ∈ pp.vertices.reverse := by rw [hsplit]; exact List.mem_append_left _ hw_pref
          exact List.mem_reverse.mp this
        have hdec : decEdge v.pos w.pos :=
          (htopo.2 pref rest v hsplit w hw_mem).mp
            ⟨hw_pref, hwx ▸ (Finset.mem_Ico.mp hx).2, hwy ▸ (Finset.mem_Ico.mp hy).2⟩
        exact Finset.le_sup (f := decLenStartingAt A B)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec⟩)
      · refine Finset.sup_le fun u hu ↦ ?_
        have hdec : decEdge v.pos u := (Finset.mem_filter.mp hu).2
        obtain ⟨w, hw_mem, rfl⟩ := List.mem_map.mp (hsp.2.1 u)
        have ⟨hw_pref, hwrJ, hwrV⟩ := (htopo.2 pref rest v hsplit w hw_mem).mpr hdec
        have hle1 : decLenStartingAt A B w.pos ≤ F (pp.maxJ - 1 - w.rJ0) w.rV0 := by
          rw [hF_eq]
          exact Finset.le_sup (f := decLenStartingAt A B)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw_pref, rfl, rfl, rfl⟩)
        have hle2 : F (pp.maxJ - 1 - w.rJ0) w.rV0 ≤
            (Finset.Ico 0 v.rV0).sup (fun y ↦ F (pp.maxJ - 1 - w.rJ0) y) :=
          Finset.le_sup (f := fun y ↦ F (pp.maxJ - 1 - w.rJ0) y)
            (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hwrV⟩)
        exact le_trans (le_trans hle1 hle2)
          (Finset.le_sup (f := fun x ↦ (Finset.Ico 0 v.rV0).sup (fun y ↦ F x y))
            (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hwrJ⟩))
    have hupd := RangeTree2D.update2D_spec hwf xV v.rV0 ((rt.query2D xV v.rV0).ret + 1)
      (Nat.zero_le _) hxV_lt hv_col
    set F' : ℕ → ℕ → ℕ :=
      fun x' y' ↦ if x' = xV ∧ y' = v.rV0 then
        max (F xV v.rV0) ((rt.query2D xV v.rV0).ret + 1) else F x' y'
    have hF'_zero : ∀ x y, y ∉ colYs x → F' x y = 0 := by
      intro x y hnot
      simp only [F']
      split_ifs with hxy
      · exact absurd (hxy.1 ▸ hxy.2 ▸ hv_col) hnot
      · exact hF_zero x y hnot
    have hF'_eq : ∀ x y, F' x y = (Finset.univ.filter (fun u : MatchPos A B ↦
        ∃ w ∈ pref ++ [v], w.pos = u ∧ (pp.maxJ - 1 - w.rJ0) = x ∧ w.rV0 = y)).sup
          (decLenStartingAt A B) := by
      intro x y
      simp only [F', hbest_eq, hF_eq]
      by_cases hxy : x = xV ∧ y = v.rV0
      · rcases hxy with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        have hset : Finset.univ.filter (fun u : MatchPos A B ↦
            ∃ w ∈ pref ++ [v], w.pos = u ∧ (pp.maxJ - 1 - w.rJ0) = xV ∧ w.rV0 = v.rV0) =
            insert v.pos (Finset.univ.filter (fun u : MatchPos A B ↦
              ∃ w ∈ pref, w.pos = u ∧ (pp.maxJ - 1 - w.rJ0) = xV ∧ w.rV0 = v.rV0)) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨w, hw | rfl, rfl, h1, h2⟩
            · exact Or.inr ⟨w, hw, rfl, h1, h2⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨w, hw, rfl, h1, h2⟩)
            · exact ⟨v, Or.inr rfl, rfl, rfl, rfl⟩
            · exact ⟨w, Or.inl hw, rfl, h1, h2⟩
        rw [hset, Finset.sup_insert, max_comm]
      · simp only [hxy, ↓reduceIte]
        congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append,
          List.mem_singleton]
        constructor
        · rintro ⟨w, hw, h1, h2, h3⟩; exact ⟨w, Or.inl hw, h1, h2, h3⟩
        · rintro ⟨w, hw | rfl, h1, h2, h3⟩
          · exact ⟨w, hw, h1, h2, h3⟩
          · exact absurd ⟨h2.symm, h3.symm⟩ hxy
    have hsplit' : pp.vertices.reverse = (pref ++ [v]) ++ rest := by
      simpa [List.append_assoc] using hsplit
    have hrec := ih (pref ++ [v]) (rt.update2D xV v.rV0 ((rt.query2D xV v.rV0).ret + 1)).ret
      F' hsplit' hupd.1 hF'_zero hF'_eq
    simp only [sparseBackwardPass, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
      time_tickRes, Resource.add_time, Resource.add_peakSpace, Resource.zero_time,
      Resource.zero_peakSpace, Nat.add_zero, Nat.max_zero]
    refine ⟨by rw [hrec.1, hbest_eq]; rfl, ?_, ?_⟩
    · have htq := hq_ts.1
      have htu := hupd.2.2.2.2.1
      have htr := hrec.2.1
      rw [hupd.2.2.1, hupd.2.2.2.1] at htr
      simp only [List.length_cons]
      nlinarith
    · rw [hq_ts.2, hupd.2.2.2.2.2]
      exact max_le (Nat.zero_le _) (max_le (Nat.zero_le _) (max_le le_rfl hrec.2.2))

/-- **Lemma `lem:dp` — Forward pass (`main.tex:1091-1095`)**: the forward 2-D range-tree pass
computes `INC[v] = 1 + max_{u → v} INC[u] = incLenEndingAt A B v` for every vertex `v`. -/
theorem sparseDAG_forward_dp (A B : List α) :
    let pp := (sparsePreproc A B).ret
    let sortInc := Cslib.Algorithms.Lean.TimeM.mergeSort
      (pp.vertices.map fun u ↦ toLex (u.rJ0, u.rV0))
    let colYsInc := sparseBuildColYs sortInc.ret
    let rtInc := RangeTree2D.build colYsInc 0 pp.maxJ
    (sparseForwardPass (rtInc.space + 2 * pp.vertices.length) pp.vertices rtInc).ret =
      pp.vertices.map (fun v ↦ (v, incLenEndingAt A B v.pos)) ∧
    ∀ v ∈ pp.vertices,
      incLenEndingAt A B v.pos =
        1 + (Finset.univ.filter (fun u : MatchPos A B ↦ incEdge u v.pos)).sup
          (incLenEndingAt A B) := by
  set pp := (sparsePreproc A B).ret
  set sortInc := Cslib.Algorithms.Lean.TimeM.mergeSort
    (pp.vertices.map fun u ↦ toLex (u.rJ0, u.rV0))
  have hs := Cslib.Algorithms.Lean.TimeM.mergeSort_correct
    (pp.vertices.map fun u ↦ toLex (u.rJ0, u.rV0))
  have hcol := sparseBuildColYs_spec sortInc.ret hs.1
  have hwf := RangeTree2D.build_wellFormed hcol.1 0 pp.maxJ
  have hmem : ∀ u ∈ pp.vertices, u.rV0 ∈ sparseBuildColYs sortInc.ret u.rJ0 := by
    intro u hu
    rw [hcol.2.1, hs.2.mem_iff]
    exact List.mem_map.mpr ⟨u, hu, rfl⟩
  have hinv := sparseForwardPass_inv A B (sparseBuildColYs sortInc.ret)
    ((RangeTree2D.build (sparseBuildColYs sortInc.ret) 0 pp.maxJ).space + 2 * pp.vertices.length)
    hmem pp.vertices [] (RangeTree2D.build (sparseBuildColYs sortInc.ret) 0 pp.maxJ) (fun _ _ ↦ 0)
    rfl hwf (fun _ _ _ ↦ rfl) (fun _ _ ↦ by simp)
  exact ⟨hinv.1, fun v _ ↦ incLenEndingAt_eq A B v.pos⟩

/-- **Lemma `lem:dp` — Backward pass (`main.tex:1096`)**: the backward 2-D range-tree pass computes
`DEC[v] = 1 + max_{v →_dec w} DEC[w] = decLenStartingAt A B v` for every vertex `v`. -/
theorem sparseDAG_backward_dp (A B : List α) :
    let pp := (sparsePreproc A B).ret
    let sortDec := Cslib.Algorithms.Lean.TimeM.mergeSort
      (pp.vertices.map fun u ↦ toLex (pp.maxJ - 1 - u.rJ0, u.rV0))
    let colYsDec := sparseBuildColYs sortDec.ret
    let rtDec := RangeTree2D.build colYsDec 0 pp.maxJ
    (sparseBackwardPass pp.maxJ (rtDec.space + 3 * pp.vertices.length)
      pp.vertices.reverse rtDec).ret =
      pp.vertices.reverse.map (fun v ↦ (v, decLenStartingAt A B v.pos)) ∧
    ∀ v ∈ pp.vertices,
      decLenStartingAt A B v.pos =
        1 + (Finset.univ.filter (fun w : MatchPos A B ↦ decEdge v.pos w)).sup
          (decLenStartingAt A B) := by
  set pp := (sparsePreproc A B).ret
  set sortDec := Cslib.Algorithms.Lean.TimeM.mergeSort
    (pp.vertices.map fun u ↦ toLex (pp.maxJ - 1 - u.rJ0, u.rV0))
  have hs := Cslib.Algorithms.Lean.TimeM.mergeSort_correct
    (pp.vertices.map fun u ↦ toLex (pp.maxJ - 1 - u.rJ0, u.rV0))
  have hcol := sparseBuildColYs_spec sortDec.ret hs.1
  have hwf := RangeTree2D.build_wellFormed hcol.1 0 pp.maxJ
  have hmem : ∀ u ∈ pp.vertices, u.rV0 ∈ sparseBuildColYs sortDec.ret (pp.maxJ - 1 - u.rJ0) := by
    intro u hu
    rw [hcol.2.1, hs.2.mem_iff]
    exact List.mem_map.mpr ⟨u, hu, rfl⟩
  have hinv := sparseBackwardPass_inv A B (sparseBuildColYs sortDec.ret)
    ((RangeTree2D.build (sparseBuildColYs sortDec.ret) 0 pp.maxJ).space + 3 * pp.vertices.length)
    hmem pp.vertices.reverse [] (RangeTree2D.build (sparseBuildColYs sortDec.ret) 0 pp.maxJ)
    (fun _ _ ↦ 0) rfl hwf (fun _ _ _ ↦ rfl) (fun _ _ ↦ by simp)
  exact ⟨hinv.1, fun v _ ↦ decLenStartingAt_eq A B v.pos⟩

/-! ### Theorem `thm:corr` (`main.tex:1110-1112`) and `thm:sparseLCBS` (`main.tex:1139-1159`) -/

/-- Specification of `sparsePeakScan` on aligned `(INC, DEC)` lists. -/
theorem sparsePeakScan_spec {A B : List α} (sp : ℕ) :
    ∀ (vs : List (SparseVertex A B)) (acc : ℕ),
      let res := sparsePeakScan sp
        (vs.map fun v ↦ (v, incLenEndingAt A B v.pos))
        (vs.map fun v ↦ (v, decLenStartingAt A B v.pos)) acc
      res.ret = max acc
        (vs.toFinset.sup fun v ↦ incLenEndingAt A B v.pos + decLenStartingAt A B v.pos - 1) ∧
      res.time.time = vs.length ∧
      res.time.peakSpace ≤ sp := by
  intro vs
  induction vs with
  | nil =>
    intro acc
    simp [sparsePeakScan]
  | cons v rest ih =>
    intro acc
    simp only [List.map_cons, sparsePeakScan, TimeM.ret_bind, TimeM.time_bind, time_tickRes,
      Resource.add_time, Resource.add_peakSpace, List.toFinset_cons, Finset.sup_insert,
      List.length_cons]
    have hrec := ih (max acc (incLenEndingAt A B v.pos + decLenStartingAt A B v.pos - 1))
    exact ⟨by rw [hrec.1, Nat.max_assoc], by omega, max_le le_rfl hrec.2.2⟩

/-- **Theorem `thm:corr` (`main.tex:1110-1112`)**: Algorithm 5 (`lcbsSparseDAG`) outputs the exact
LCBS length `lcbsLength A B`. -/
theorem lcbsSparseDAG_correct (A B : List α) :
    (lcbsSparseDAG A B).ret = lcbsLength A B := by
  have hsp := sparsePreproc_spec A B
  have hfwd := sparseDAG_forward_dp A B
  have hback := sparseDAG_backward_dp A B
  set pp := (sparsePreproc A B).ret
  simp only [lcbsSparseDAG, TimeM.ret_bind]
  rw [hfwd.1, hback.1, ← List.map_reverse, List.reverse_reverse]
  have hscan := sparsePeakScan_spec (3 * pp.vertices.length) pp.vertices 0
  rw [hscan.1, Nat.zero_max, lcbsLength_eq_sup_peak]
  apply le_antisymm
  · refine Finset.sup_le fun v _ ↦ ?_
    exact Finset.le_sup
      (f := fun u : MatchPos A B ↦ incLenEndingAt A B u + decLenStartingAt A B u - 1)
      (Finset.mem_univ v.pos)
  · refine Finset.sup_le fun u _ ↦ ?_
    obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp (hsp.2.1 u)
    exact Finset.le_sup
      (f := fun w : SparseVertex A B ↦ incLenEndingAt A B w.pos + decLenStartingAt A B w.pos - 1)
      (List.mem_toFinset.mpr hv_mem)

/-- Arithmetic helper bounding `1 + 2 * H * B ≤ 5 * L ^ 2` for `H ≤ L`, `B ≤ 2 * L`, `2 ≤ L`. -/
private theorem pass_step_bound {H B L : ℕ} (hH : H ≤ L) (hB : B ≤ 2 * L) (hL : 2 ≤ L) :
    1 + 2 * H * B ≤ 5 * L ^ 2 := by
  have hHB : H * B ≤ L * (2 * L) := Nat.mul_le_mul hH hB
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  nlinarith

/-- **Theorem `thm:sparseLCBS` (`main.tex:1139-1159`) — Range-tree complexity**: Algorithm 5
(`lcbsSparseDAG`) computes `lcbsLength A B` in `O((n + m) log(n + 2) + M log²(M + 2))` time and
`O(n + M log(M + 2))` auxiliary space. (As established by `rangeTree2D_space_lower_bound`, the 2-D
range tree itself requires `Θ(M log M)` space; see `SparseDAGCDQ.lean` for the CDQ companion
achieving `O(M)` DAG-pass auxiliary space.) -/
theorem lcbsSparseDAG_time_space (A B : List α) :
    let M := Fintype.card (MatchPos A B)
    (lcbsSparseDAG A B).time.time ≤
      (A.length + 3 * B.length) * (Nat.clog 2 (A.length + 2) + 2) +
        40 * M * (Nat.clog 2 (M + 2) + 2) ^ 2 ∧
    (lcbsSparseDAG A B).time.peakSpace ≤
      4 * A.length + 12 * M * (Nat.clog 2 (M + 2) + 2) := by
  have hsp := sparsePreproc_spec A B
  set pp := (sparsePreproc A B).ret
  set M := Fintype.card (MatchPos A B)
  have hM : pp.vertices.length = M := hsp.2.2.1
  have hmaxJ : pp.maxJ ≤ M := hsp.2.2.2.2.1
  set pairsInc := pp.vertices.map fun u ↦ toLex (u.rJ0, u.rV0)
  set sortInc := Cslib.Algorithms.Lean.TimeM.mergeSort pairsInc
  have hsInc := Cslib.Algorithms.Lean.TimeM.mergeSort_correct pairsInc
  have htIncSort := Cslib.Algorithms.Lean.TimeM.mergeSort_time pairsInc
  have hcolInc := sparseBuildColYs_spec sortInc.ret hsInc.1
  set colYsInc := sparseBuildColYs sortInc.ret
  set rtInc := RangeTree2D.build colYsInc 0 pp.maxJ
  have hwfInc := RangeTree2D.build_wellFormed hcolInc.1 0 pp.maxJ
  have hmemInc : ∀ u ∈ pp.vertices, u.rV0 ∈ colYsInc u.rJ0 := by
    intro u hu; rw [hcolInc.2.1, hsInc.2.mem_iff]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
  have hfwd := sparseForwardPass_inv A B colYsInc (rtInc.space + 2 * pp.vertices.length) hmemInc
    pp.vertices [] rtInc (fun _ _ ↦ 0) rfl hwfInc (fun _ _ _ ↦ rfl) (fun _ _ ↦ by simp)
  set pairsDec := pp.vertices.map fun u ↦ toLex (pp.maxJ - 1 - u.rJ0, u.rV0)
  set sortDec := Cslib.Algorithms.Lean.TimeM.mergeSort pairsDec
  have hsDec := Cslib.Algorithms.Lean.TimeM.mergeSort_correct pairsDec
  have htDecSort := Cslib.Algorithms.Lean.TimeM.mergeSort_time pairsDec
  have hcolDec := sparseBuildColYs_spec sortDec.ret hsDec.1
  set colYsDec := sparseBuildColYs sortDec.ret
  set rtDec := RangeTree2D.build colYsDec 0 pp.maxJ
  have hwfDec := RangeTree2D.build_wellFormed hcolDec.1 0 pp.maxJ
  have hmemDec : ∀ u ∈ pp.vertices, u.rV0 ∈ colYsDec (pp.maxJ - 1 - u.rJ0) := by
    intro u hu; rw [hcolDec.2.1, hsDec.2.mem_iff]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
  have hback := sparseBackwardPass_inv A B colYsDec (rtDec.space + 3 * pp.vertices.length) hmemDec
    pp.vertices.reverse [] rtDec (fun _ _ ↦ 0) rfl hwfDec (fun _ _ _ ↦ rfl) (fun _ _ ↦ by simp)
  set L := Nat.clog 2 (M + 2) + 2
  have hL_ge2 : 2 ≤ L := by omega
  have hclog_M : Nat.clog 2 M ≤ Nat.clog 2 (M + 2) := Nat.clog_mono_right 2 (by omega)
  have hclog_J : Nat.clog 2 pp.maxJ ≤ Nat.clog 2 (M + 2) :=
    le_trans (Nat.clog_mono_right 2 hmaxJ) hclog_M
  have hsumInc : ∑ x ∈ Finset.Ico 0 pp.maxJ, (colYsInc x).length ≤ M := by
    calc ∑ x ∈ Finset.Ico 0 pp.maxJ, (colYsInc x).length ≤ sortInc.ret.length := hcolInc.2.2 pp.maxJ
      _ = M := by rw [hsInc.2.length_eq]; simp [pairsInc, hM]
  have hsumDec : ∑ x ∈ Finset.Ico 0 pp.maxJ, (colYsDec x).length ≤ M := by
    calc ∑ x ∈ Finset.Ico 0 pp.maxJ, (colYsDec x).length ≤ sortDec.ret.length := hcolDec.2.2 pp.maxJ
      _ = M := by rw [hsDec.2.length_eq]; simp [pairsDec, hM]
  have hrtInc_sp : rtInc.space ≤ 5 * M * L := by
    have h1 : rtInc.space ≤ 2 * pp.maxJ +
        (3 * ∑ x ∈ Finset.Ico 0 pp.maxJ, (colYsInc x).length) * (Nat.clog 2 pp.maxJ + 1) := by
      simpa only [Nat.sub_zero] using RangeTree2D.build_space_le colYsInc 0 pp.maxJ
    have hmul : (3 * ∑ x ∈ Finset.Ico 0 pp.maxJ, (colYsInc x).length) *
        (Nat.clog 2 pp.maxJ + 1) ≤ 3 * M * L :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 hsumInc) (by omega)
    have h2M : 2 * pp.maxJ ≤ 2 * M * L :=
      le_trans (Nat.mul_le_mul_left 2 hmaxJ) (Nat.le_mul_of_pos_right (2 * M) (by omega))
    have hadd : 3 * M * L + 2 * M * L = 5 * M * L := by ring
    omega
  have hrtDec_sp : rtDec.space ≤ 5 * M * L := by
    have h1 : rtDec.space ≤ 2 * pp.maxJ +
        (3 * ∑ x ∈ Finset.Ico 0 pp.maxJ, (colYsDec x).length) * (Nat.clog 2 pp.maxJ + 1) := by
      simpa only [Nat.sub_zero] using RangeTree2D.build_space_le colYsDec 0 pp.maxJ
    have hmul : (3 * ∑ x ∈ Finset.Ico 0 pp.maxJ, (colYsDec x).length) *
        (Nat.clog 2 pp.maxJ + 1) ≤ 3 * M * L :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 hsumDec) (by omega)
    have h2M : 2 * pp.maxJ ≤ 2 * M * L :=
      le_trans (Nat.mul_le_mul_left 2 hmaxJ) (Nat.le_mul_of_pos_right (2 * M) (by omega))
    have hadd : 3 * M * L + 2 * M * L = 5 * M * L := by ring
    omega
  have hrtInc_h : rtInc.outerHeight ≤ L := by
    have h1 : rtInc.outerHeight ≤ Nat.clog 2 pp.maxJ + 1 := by
      simpa only [Nat.sub_zero] using RangeTree2D.build_outerHeight_le colYsInc 0 pp.maxJ
    omega
  have hrtDec_h : rtDec.outerHeight ≤ L := by
    have h1 : rtDec.outerHeight ≤ Nat.clog 2 pp.maxJ + 1 := by
      simpa only [Nat.sub_zero] using RangeTree2D.build_outerHeight_le colYsDec 0 pp.maxJ
    omega
  have hrtInc_in : rtInc.maxInnerSize ≤ M :=
    le_trans (RangeTree2D.build_maxInnerSize_le colYsInc 0 pp.maxJ) hsumInc
  have hrtDec_in : rtDec.maxInnerSize ≤ M :=
    le_trans (RangeTree2D.build_maxInnerSize_le colYsDec 0 pp.maxJ) hsumDec
  have hBInc : 1 + (Nat.log 2 rtInc.maxInnerSize + 1) + (Nat.clog 2 rtInc.maxInnerSize + 1) ≤
      2 * L := by
    have h1 : Nat.log 2 rtInc.maxInnerSize ≤ Nat.clog 2 (M + 2) :=
      le_trans (Nat.log_mono_right hrtInc_in) (le_trans (log2_le_clog2 M) hclog_M)
    have h2 : Nat.clog 2 rtInc.maxInnerSize ≤ Nat.clog 2 (M + 2) :=
      le_trans (Nat.clog_mono_right 2 hrtInc_in) hclog_M
    omega
  have hBDec : 1 + (Nat.log 2 rtDec.maxInnerSize + 1) + (Nat.clog 2 rtDec.maxInnerSize + 1) ≤
      2 * L := by
    have h1 : Nat.log 2 rtDec.maxInnerSize ≤ Nat.clog 2 (M + 2) :=
      le_trans (Nat.log_mono_right hrtDec_in) (le_trans (log2_le_clog2 M) hclog_M)
    have h2 : Nat.clog 2 rtDec.maxInnerSize ≤ Nat.clog 2 (M + 2) :=
      le_trans (Nat.clog_mono_right 2 hrtDec_in) hclog_M
    omega
  have ht_fwd :
      (sparseForwardPass (rtInc.space + 2 * pp.vertices.length) pp.vertices rtInc).time.time ≤
        5 * M * L ^ 2 := by
    have hstep := pass_step_bound hrtInc_h hBInc hL_ge2
    calc (sparseForwardPass (rtInc.space + 2 * pp.vertices.length) pp.vertices rtInc).time.time
        ≤ pp.vertices.length * (1 + 2 * rtInc.outerHeight *
            (1 + (Nat.log 2 rtInc.maxInnerSize + 1) + (Nat.clog 2 rtInc.maxInnerSize + 1))) :=
          hfwd.2.1
      _ = M * (1 + 2 * rtInc.outerHeight *
            (1 + (Nat.log 2 rtInc.maxInnerSize + 1) + (Nat.clog 2 rtInc.maxInnerSize + 1))) := by
          rw [hM]
      _ ≤ M * (5 * L ^ 2) := Nat.mul_le_mul_left M hstep
      _ = 5 * M * L ^ 2 := by ring
  have ht_back :
      (sparseBackwardPass pp.maxJ (rtDec.space + 3 * pp.vertices.length)
        pp.vertices.reverse rtDec).time.time ≤ 5 * M * L ^ 2 := by
    have hstep := pass_step_bound hrtDec_h hBDec hL_ge2
    calc (sparseBackwardPass pp.maxJ (rtDec.space + 3 * pp.vertices.length)
            pp.vertices.reverse rtDec).time.time
        ≤ pp.vertices.reverse.length * (1 + 2 * rtDec.outerHeight *
            (1 + (Nat.log 2 rtDec.maxInnerSize + 1) + (Nat.clog 2 rtDec.maxInnerSize + 1))) :=
          hback.2.1
      _ = M * (1 + 2 * rtDec.outerHeight *
            (1 + (Nat.log 2 rtDec.maxInnerSize + 1) + (Nat.clog 2 rtDec.maxInnerSize + 1))) := by
          rw [List.length_reverse, hM]
      _ ≤ M * (5 * L ^ 2) := Nat.mul_le_mul_left M hstep
      _ = 5 * M * L ^ 2 := by ring
  have ht_sInc : sortInc.time ≤ M * L := by
    have hlen : pairsInc.length = M := by simp [pairsInc, hM]
    rw [hlen] at htIncSort
    exact le_trans htIncSort (Nat.mul_le_mul_left M (by omega))
  have ht_sDec : sortDec.time ≤ M * L := by
    have hlen : pairsDec.length = M := by simp [pairsDec, hM]
    rw [hlen] at htDecSort
    exact le_trans htDecSort (Nat.mul_le_mul_left M (by omega))
  have hscan := sparsePeakScan_spec (3 * pp.vertices.length) pp.vertices 0
  have hpp_t : (sparsePreproc A B).time.time ≤
      (A.length + 3 * B.length) * (Nat.clog 2 (A.length + 2) + 2) + 5 * M * L :=
    hsp.2.2.2.2.2.2.2.2.1
  have hpp_s : (sparsePreproc A B).time.peakSpace ≤ 4 * A.length + 6 * M := hsp.2.2.2.2.2.2.2.2.2
  have hsf := hfwd.2.2
  have hsb := hback.2.2
  have hst : (sparsePeakScan (3 * pp.vertices.length)
      (pp.vertices.map fun v ↦ (v, incLenEndingAt A B v.pos))
      (pp.vertices.map fun v ↦ (v, decLenStartingAt A B v.pos)) 0).time.time = M :=
    hscan.2.1.trans hM
  have hss := hscan.2.2
  have hM_le_ML : M ≤ M * L := Nat.le_mul_of_pos_right M (by omega)
  have hML_le : M * L ≤ M * L ^ 2 := by
    have hL_le : L ≤ L ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right L (by omega)
    exact Nat.mul_le_mul_left M hL_le
  have h5ML_eq : 5 * M * L = 5 * (M * L) := by ring
  have h12ML_eq : 12 * M * L = 12 * (M * L) := by ring
  have h5ML2_eq : 5 * M * L ^ 2 = 5 * (M * L ^ 2) := by ring
  have h40ML2_eq : 40 * M * L ^ 2 = 40 * (M * L ^ 2) := by ring
  simp only [lcbsSparseDAG, TimeM.time_bind, time_tickRes,
    Resource.add_time, Resource.add_peakSpace]
  rw [hfwd.1, hback.1, ← List.map_reverse, List.reverse_reverse]
  refine ⟨?_, ?_⟩
  · have h1 : pp.vertices.length + sortInc.time + rtInc.space ≤ 7 * (M * L) := by omega
    have h2 : pp.vertices.length + sortDec.time + rtDec.space ≤ 7 * (M * L) := by omega
    have h14 : 14 * (M * L) ≤ 14 * (M * L ^ 2) := Nat.mul_le_mul_left 14 hML_le
    have h5 : 5 * (M * L) ≤ 5 * (M * L ^ 2) := Nat.mul_le_mul_left 5 hML_le
    have h1M : M ≤ M * L ^ 2 := le_trans hM_le_ML hML_le
    have hgoal : (sparsePreproc A B).time.time +
        (pp.vertices.length + sortInc.time + rtInc.space) +
        (sparseForwardPass (rtInc.space + 2 * pp.vertices.length) pp.vertices rtInc).time.time +
        (pp.vertices.length + sortDec.time + rtDec.space) +
        (sparseBackwardPass pp.maxJ (rtDec.space + 3 * pp.vertices.length)
          pp.vertices.reverse rtDec).time.time +
        (sparsePeakScan (3 * pp.vertices.length)
          (pp.vertices.map fun v ↦ (v, incLenEndingAt A B v.pos))
          (pp.vertices.map fun v ↦ (v, decLenStartingAt A B v.pos)) 0).time.time ≤
        (A.length + 3 * B.length) * (Nat.clog 2 (A.length + 2) + 2) + 40 * M * L ^ 2 := by
      omega
    simpa only [Nat.add_assoc] using hgoal
  · have hsp_le : rtInc.space + 2 * pp.vertices.length ≤ 4 * A.length + 12 * M * L := by omega
    have hsp_le2 : rtDec.space + 3 * pp.vertices.length ≤ 4 * A.length + 12 * M * L := by omega
    have hsp_le3 : 3 * pp.vertices.length ≤ 4 * A.length + 12 * M * L := by omega
    have hsp_pp : (sparsePreproc A B).time.peakSpace ≤ 4 * A.length + 12 * M * L := by omega
    exact max_le hsp_pp (max_le hsp_le (max_le (le_trans hsf hsp_le)
      (max_le hsp_le2 (max_le (le_trans hsb hsp_le2) (le_trans hss hsp_le3)))))

/-- Verification of Algorithm 5 (`lcbsSparseDAG`) on the paper's running example
(`main.tex:294-318, 979-1041`). -/
theorem lcbsSparseDAG_example : (lcbsSparseDAG exampleA exampleB).ret = 4 := by
  rw [lcbsSparseDAG_correct, lcbsLength_example]

end SparseDAGSec

end Papers.arxiv_2511_08958
