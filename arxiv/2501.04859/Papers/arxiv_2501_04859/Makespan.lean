/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, "ETH-Tight FPT Algorithm
   for Makespan Minimization on Uniform Machines", arXiv:2501.04859,
   https://arxiv.org/abs/2501.04859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_04859/README.md.
-/

public import Papers.arxiv_2501_04859.Defs
public import Papers.arxiv_2501_04859.ModIP
public import Papers.arxiv_2501_04859.ConfigILP
public import Papers.arxiv_2501_04859.ConfigILPSolver
public import Papers.arxiv_2501_04859.MultiwaySolver
public import Papers.arxiv_2501_04859.MakespanCheck
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted-Median Binary Search for Uniform-Machine Makespan (`main.tex:597-635`)

This module implements the exact weighted-median rational binary search reducing Makespan
Minimization on Uniform Machines (both high-multiplicity and natural encodings) to
`rawCheckHMThresholdPad` in `O(log(m * (P + 1)))` oracle calls without any `log s_max` factor.

## Main definitions

* `Papers.arxiv_2501_04859.WMState`, `Papers.arxiv_2501_04859.ratLe`,
  `Papers.arxiv_2501_04859.wmPickMedian`, `Papers.arxiv_2501_04859.wmStep`
* `Papers.arxiv_2501_04859.solveRawHighMultPad`, `Papers.arxiv_2501_04859.solveRawUniformPad`

## Main results

* `Papers.arxiv_2501_04859.solveRawHighMultPad_spec`: exact optimality of `solveRawHighMultPad`
  on any `HighMultInstance`.
* `Papers.arxiv_2501_04859.solveRawUniformPad_spec`: exact optimality of `solveRawUniformPad`
  on any `UniformMachineInstance`.
-/

public section

namespace Papers.arxiv_2501_04859

private theorem list_getD_eq_getElem {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length)
    (d : α) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-! ### 2. Weighted-Median Exact Rational Binary Search (`main.tex:597-635`) -/

/-- State of the weighted-median exact rational binary search:
`(intervals, ((bestNum, bestDen), bestMat))`, where `intervals[i] = (l_i, r_i)` represents the
half-open search interval `[l_i, r_i) ⊆ [0, P + 1)` of integer loads on machine `i`. -/
abbrev WMState : Type := List (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ))

/-- Exact rational comparison `(a.1 / a.2) ≤ (b.1 / b.2)` via cross-multiplication. -/
@[expose]
def ratLe (a b : ℕ × ℕ) : Bool :=
  decide (a.1 * b.2 ≤ b.1 * a.2)

/-- Select a weighted median `(uNum, uDen)` from weighted rational candidates
`cands : List ((ℕ × ℕ) × ℕ)` with total weight `totalW`: returns the first candidate `c` whose
cumulative weight at or below `c` AND at or above `c` are both at least `totalW / 2`. -/
@[expose]
def wmPickMedian (cands : List ((ℕ × ℕ) × ℕ)) (totalW : ℕ) : Option (ℕ × ℕ) :=
  let good := cands.filter fun c =>
    let wLe := ((cands.filter fun c' => ratLe c'.1 c.1).map Prod.snd).sum
    let wGe := ((cands.filter fun c' => ratLe c.1 c'.1).map Prod.snd).sum
    decide (totalW ≤ 2 * wLe) && decide (totalW ≤ 2 * wGe)
  match good with
  | [] => none
  | c :: _ => some c.1

/-- One iteration of the weighted-median exact rational binary search (`main.tex:597-635`). -/
@[expose]
def wmStep (ps mults speeds : List ℕ) (P pad : ℕ) (st : WMState) : WMState :=
  let ivs := st.1
  let best := st.2
  let m := speeds.length
  let cands : List ((ℕ × ℕ) × ℕ) :=
    ((List.range m).filter fun i =>
      let iv := ivs.getD i (0, 0)
      decide (iv.1 < iv.2)).map fun i =>
        let iv := ivs.getD i (0, 0)
        (((iv.1 + iv.2) / 2, speeds.getD i 1), iv.2 - iv.1)
  let totalW := (cands.map Prod.snd).sum
  match wmPickMedian cands totalW with
  | none => st
  | some u =>
    let uNum := u.1
    let uDen := u.2
    if uDen == 0 then
      st
    else
      match rawCheckHMThresholdPad ps mults speeds uNum uDen pad with
      | some mat =>
        let ivs' := (List.range m).map fun i =>
          let iv := ivs.getD i (0, 0)
          let si := speeds.getD i 1
          (min (P + 1) iv.1, min (P + 1) (min iv.2 ((si * uNum + uDen - 1) / uDen)))
        let bNum := best.1.1
        let bDen := best.1.2
        let best' :=
          if uNum * bDen < bNum * uDen then ((uNum, uDen), mat) else best
        (ivs', best')
      | none =>
        let ivs' := (List.range m).map fun i =>
          let iv := ivs.getD i (0, 0)
          let si := speeds.getD i 1
          (min (P + 1) (max iv.1 ((si * uNum) / uDen + 1)), min (P + 1) iv.2)
        (ivs', best)

/-- **Padded High-Multiplicity Makespan Solver (`main.tex:612-635`)**: runs
`3 * (m * (P + 1)).size` iterations of weighted-median exact rational binary search over the
dummy-job Multiway Partitioning oracle `rawCheckHMThresholdPad`. -/
@[expose]
def solveRawHighMultPad (raw : RawHighMultInput) (pad : ℕ) : Option (List (List ℕ)) :=
  let jobTypes := raw.1
  let speeds := raw.2
  if jobTypes.isEmpty || speeds.isEmpty then
    none
  else
    let ps := jobTypes.map Prod.fst
    let mults := jobTypes.map Prod.snd
    let d := ps.length
    let m := speeds.length
    let P := dotNat ps mults
    let initIvs := List.replicate m (0, P + 1)
    let initMat := (List.range m).map fun i => if i == 0 then mults else List.replicate d 0
    let initSt : WMState := (initIvs, ((P, speeds.getD 0 1), initMat))
    let numSteps := 3 * (m * (P + 1)).size
    let finalSt := (wmStep ps mults speeds P pad)^[numSteps] initSt
    some finalSt.2.2

/-- **Padded Natural-Encoding Uniform-Machine Makespan Solver (`main.tex:161-164, 597-611`)**:
groups jobs by distinct processing time, invokes `solveRawHighMultPad`, and expands the optimal
multiplicity matrix into an explicit job-to-machine assignment. -/
@[expose]
def solveRawUniformPad (raw : RawUniformInput) (pad : ℕ) : Option (List ℕ) :=
  let ps := raw.1
  let speeds := raw.2
  if ps.isEmpty || speeds.isEmpty then
    none
  else
    let ds := rawDistinctSizes ps
    let jobTypes := ds.map fun v => (v, ps.count v)
    match solveRawHighMultPad (jobTypes, speeds) pad with
    | none => none
    | some mat => some (rawAssignFromMatrix ps ds mat)

private theorem ratLe_iff_rat {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) :
    ratLe a b = true ↔ ((a.1 : ℚ) / (a.2 : ℚ)) ≤ ((b.1 : ℚ) / (b.2 : ℚ)) := by
  unfold ratLe
  simp only [decide_eq_true_eq]
  have ha' : (0 : ℚ) < (a.2 : ℚ) := Nat.cast_pos.mpr ha
  have hb' : (0 : ℚ) < (b.2 : ℚ) := Nat.cast_pos.mpr hb
  rw [div_le_div_iff₀ ha' hb']
  norm_cast

private theorem list_sum_filter_add_not {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum + ((l.filter fun x => !p x).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> simp [hp] <;> omega

private theorem list_sum_filter_mono {α : Type*} (l : List α) (p q : α → Bool) (f : α → ℕ)
    (hpq : ∀ x ∈ l, p x = true → q x = true) :
    ((l.filter p).map f).sum ≤ ((l.filter q).map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have iht := ih fun x hx => hpq x (by simp [hx])
    cases hp : p a
    · cases hq : q a <;> simp [hp, hq] <;> omega
    · have hq : q a = true := hpq a (by simp) hp
      simp [hp, hq]
      omega

private theorem wmPickMedian_spec (cands : List ((ℕ × ℕ) × ℕ)) (hne : cands ≠ [])
    (hpos : ∀ c ∈ cands, 0 < c.1.2) :
    let totalW := (cands.map Prod.snd).sum
    ∃ u : ℕ × ℕ,
      wmPickMedian cands totalW = some u ∧
      (∃ c ∈ cands, c.1 = u) ∧
      totalW ≤ 2 * ((cands.filter fun c' => ratLe c'.1 u).map Prod.snd).sum ∧
      totalW ≤ 2 * ((cands.filter fun c' => ratLe u c'.1).map Prod.snd).sum := by
  intro totalW
  let qVal : (ℕ × ℕ) × ℕ → ℚ := fun c => (c.1.1 : ℚ) / (c.1.2 : ℚ)
  let good := cands.filter fun c =>
    let wLe := ((cands.filter fun c' => ratLe c'.1 c.1).map Prod.snd).sum
    let wGe := ((cands.filter fun c' => ratLe c.1 c'.1).map Prod.snd).sum
    decide (totalW ≤ 2 * wLe) && decide (totalW ≤ 2 * wGe)
  have hval : wmPickMedian cands totalW =
      match good with | [] => none | x :: _ => some x.1 := rfl
  have hgood_ne : good ≠ [] := by
    let S : Finset ((ℕ × ℕ) × ℕ) := cands.toFinset.filter fun c =>
      totalW ≤ 2 * ((cands.filter fun c' => ratLe c'.1 c.1).map Prod.snd).sum
    have hcands_ne : cands.toFinset.Nonempty := by
      cases cands with
      | nil => exact absurd rfl hne
      | cons c _ => exact ⟨c, by simp⟩
    obtain ⟨cMax, hcMax_mem, hcMax_ge⟩ := Finset.exists_max_image cands.toFinset qVal hcands_ne
    have hcMax_in : cMax ∈ cands := List.mem_toFinset.mp hcMax_mem
    have hS_ne : S.Nonempty := by
      refine ⟨cMax, Finset.mem_filter.mpr ⟨hcMax_mem, ?_⟩⟩
      have hfilt_all : cands.filter (fun c' => ratLe c'.1 cMax.1) = cands :=
        List.filter_eq_self.mpr fun c' hc' =>
          (ratLe_iff_rat (hpos c' hc') (hpos cMax hcMax_in)).mpr
            (hcMax_ge c' (List.mem_toFinset.mpr hc'))
      rw [hfilt_all]
      dsimp only [totalW]; omega
    obtain ⟨cStar, hcStar_S, hcStar_min⟩ := Finset.exists_min_image S qVal hS_ne
    have hcStar_mem : cStar ∈ cands :=
      List.mem_toFinset.mp (Finset.mem_filter.mp hcStar_S).1
    have hcStar_wLe :
        totalW ≤ 2 * ((cands.filter fun c' => ratLe c'.1 cStar.1).map Prod.snd).sum :=
      (Finset.mem_filter.mp hcStar_S).2
    have hcStar_wGe :
        totalW ≤ 2 * ((cands.filter fun c' => ratLe cStar.1 c'.1).map Prod.snd).sum := by
      let ltList := cands.filter fun c' => !ratLe cStar.1 c'.1
      have hpart := list_sum_filter_add_not cands (fun c' => ratLe cStar.1 c'.1) Prod.snd
      by_cases hlt_empty : ltList = []
      · have h0 : (ltList.map Prod.snd).sum = 0 := by rw [hlt_empty]; simp
        dsimp only [ltList] at h0
        dsimp only [totalW]
        omega
      · have hlt_ne : ltList.toFinset.Nonempty := by
          cases h : ltList with
          | nil => exact absurd h hlt_empty
          | cons c _ => exact ⟨c, by simp⟩
        obtain ⟨cPrev, hcPrev_fin, hcPrev_max⟩ :=
          Finset.exists_max_image ltList.toFinset qVal hlt_ne
        have hcPrev_lt : cPrev ∈ ltList := List.mem_toFinset.mp hcPrev_fin
        have hcPrev_in : cPrev ∈ cands := (List.mem_filter.mp hcPrev_lt).1
        have hcPrev_notGe : ratLe cStar.1 cPrev.1 = false := by
          have := (List.mem_filter.mp hcPrev_lt).2
          simpa using this
        have hcPrev_qlt : qVal cPrev < qVal cStar := by
          by_contra hge
          have hle := not_lt.mp hge
          have htrue := (ratLe_iff_rat (hpos cStar hcStar_mem) (hpos cPrev hcPrev_in)).mpr hle
          rw [hcPrev_notGe] at htrue
          exact Bool.false_ne_true htrue
        have hcPrev_notS : cPrev ∉ S := fun hmem =>
          not_le_of_gt hcPrev_qlt (hcStar_min cPrev hmem)
        have hwLe_prev :
            2 * ((cands.filter fun c' => ratLe c'.1 cPrev.1).map Prod.snd).sum < totalW := by
          by_contra hge
          exact hcPrev_notS (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hcPrev_in, not_lt.mp hge⟩)
        have hlt_le_prev :
            (ltList.map Prod.snd).sum ≤
              ((cands.filter fun c' => ratLe c'.1 cPrev.1).map Prod.snd).sum :=
          list_sum_filter_mono cands _ _ Prod.snd fun c' hc' hnot =>
            (ratLe_iff_rat (hpos c' hc') (hpos cPrev hcPrev_in)).mpr
              (hcPrev_max c' (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc', hnot⟩)))
        dsimp only [ltList] at hlt_le_prev
        dsimp only [totalW] at hwLe_prev ⊢
        omega
    intro hnil
    have hmem_good : cStar ∈ good := List.mem_filter.mpr ⟨hcStar_mem, by
      simp [hcStar_wLe, hcStar_wGe]⟩
    rw [hnil] at hmem_good
    simp at hmem_good
  cases hgood : good with
  | nil => exact absurd hgood hgood_ne
  | cons c rest =>
    have hc_mem : c ∈ good := by rw [hgood]; simp
    obtain ⟨hc_in, hc_pred⟩ := List.mem_filter.mp hc_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_pred
    refine ⟨c.1, ?_, ⟨c, hc_in, rfl⟩, hc_pred.1, hc_pred.2⟩
    rw [hval, hgood]

private theorem wm_inv_step (I : HighMultInstance) {pBound pad : ℕ}
    (hpBound : ∀ k : Fin I.d, I.p k ≤ pBound)
    (hpad_cfg : (pBound ^ 4) ^ (I.d + 1) ≤ pad)
    (hpad_W : (8 * (I.d + 2) * pBound ^ 4 * (pBound ^ 4 + pBound + I.d + 2) + 1) ^ (I.d + 2) ≤ pad)
    (hpad_T : I.m + 2 * (I.d + 2) * I.m * pBound ^ 4 ≤ pad)
    (st : WMState)
    (hinv_len : st.1.length = I.m)
    (hinv_ub : ∀ i : Fin I.m, (st.1.getD i.val (0, 0)).2 ≤ I.totalProcTime + 1)
    (hinv_den : 0 < st.2.1.2)
    (hinv_mat_len : st.2.2.length = I.m)
    (hinv_mat_rows : ∀ row ∈ st.2.2, row.length = I.d)
    (hinv_feas : I.IsFeasibleAssignment (fun i k => (st.2.2.getD i.val []).getD k.val 0))
    (hinv_mk : I.makespan (fun i k => (st.2.2.getD i.val []).getD k.val 0) ≤
      (st.2.1.1 : ℝ) / (st.2.1.2 : ℝ))
    (hinv_cand : ∀ (i : Fin I.m) (L : ℕ), L ≤ I.totalProcTime →
      (∃ y : Fin I.m → Fin I.d → ℕ, I.IsFeasibleAssignment y ∧
        I.makespan y ≤ (L : ℝ) / (I.s i : ℝ)) →
      (L : ℝ) / (I.s i : ℝ) < (st.2.1.1 : ℝ) / (st.2.1.2 : ℝ) →
      (st.1.getD i.val (0, 0)).1 ≤ L ∧ L < (st.1.getD i.val (0, 0)).2) :
    let st' := wmStep (List.ofFn I.p) (List.ofFn I.mult) (List.ofFn I.s) I.totalProcTime pad st
    st'.1.length = I.m ∧
    (∀ i : Fin I.m, (st'.1.getD i.val (0, 0)).2 ≤ I.totalProcTime + 1) ∧
    0 < st'.2.1.2 ∧
    st'.2.2.length = I.m ∧
    (∀ row ∈ st'.2.2, row.length = I.d) ∧
    I.IsFeasibleAssignment (fun i k => (st'.2.2.getD i.val []).getD k.val 0) ∧
    I.makespan (fun i k => (st'.2.2.getD i.val []).getD k.val 0) ≤
      (st'.2.1.1 : ℝ) / (st'.2.1.2 : ℝ) ∧
    (∀ (i : Fin I.m) (L : ℕ), L ≤ I.totalProcTime →
      (∃ y : Fin I.m → Fin I.d → ℕ, I.IsFeasibleAssignment y ∧
        I.makespan y ≤ (L : ℝ) / (I.s i : ℝ)) →
      (L : ℝ) / (I.s i : ℝ) < (st'.2.1.1 : ℝ) / (st'.2.1.2 : ℝ) →
      (st'.1.getD i.val (0, 0)).1 ≤ L ∧ L < (st'.1.getD i.val (0, 0)).2) ∧
    4 * (∑ i : Fin I.m, ((st'.1.getD i.val (0, 0)).2 - (st'.1.getD i.val (0, 0)).1)) ≤
      3 * (∑ i : Fin I.m, ((st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1)) := by
  let P := I.totalProcTime
  let speedsL := List.ofFn I.s
  let cands : List ((ℕ × ℕ) × ℕ) :=
    ((List.range I.m).filter fun i =>
      let iv := st.1.getD i (0, 0)
      decide (iv.1 < iv.2)).map fun i =>
        let iv := st.1.getD i (0, 0)
        (((iv.1 + iv.2) / 2, speedsL.getD i 1), iv.2 - iv.1)
  let totalW := (cands.map Prod.snd).sum
  have hW_eq : totalW = ∑ i : Fin I.m,
      ((st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1) := by
    dsimp only [totalW, cands]
    rw [List.map_map]
    have hgen : ∀ (l : List (Fin I.m)),
        ((l.filter fun i => decide ((st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2)).map
          fun i => (st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1).sum =
        (l.map fun i => (st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1).sum := by
      intro l; induction l with
      | nil => simp
      | cons i rest ih =>
        by_cases hlt : (st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2
        · simp only [List.filter_cons, hlt, decide_true, ↓reduceIte,
            List.map_cons, List.sum_cons, ih]
        · have hsub : (st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1 = 0 := by omega
          simp only [List.filter_cons, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons, hsub, zero_add, ih]
    have hrange : List.range I.m = (List.finRange I.m).map Fin.val := by
      refine List.ext_getElem (by simp) fun i h1 h2 => by simp
    have hfilt_map :
        (((List.finRange I.m).map Fin.val).filter fun i =>
            decide ((st.1.getD i (0, 0)).1 < (st.1.getD i (0, 0)).2)).map
          (fun i => (st.1.getD i (0, 0)).2 - (st.1.getD i (0, 0)).1) =
        ((List.finRange I.m).filter fun i =>
            decide ((st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2)).map
          (fun i => (st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1) := by
      rw [List.filter_map, List.map_map]; rfl
    have hcomp : (Prod.snd ∘ fun i =>
        let iv := st.1.getD i (0, 0)
        (((iv.1 + iv.2) / 2, speedsL.getD i 1), iv.2 - iv.1)) =
        fun i => (st.1.getD i (0, 0)).2 - (st.1.getD i (0, 0)).1 := rfl
    rw [hcomp, hrange, hfilt_map, hgen (List.finRange I.m)]
    have hof : ((List.finRange I.m).map fun i =>
          (st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1) =
        List.ofFn fun i : Fin I.m => (st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1 := by
      refine List.ext_getElem (by simp) fun i h1 h2 => by simp
    rw [hof, List.sum_ofFn]
  have hs_get : ∀ i : Fin I.m, speedsL.getD i.val 1 = I.s i := fun i => by
    rw [list_getD_eq_getElem speedsL (by simp [speedsL, i.isLt]) 1]; simp [speedsL]
  by_cases hcands_empty : cands = []
  · have hW0 : (∑ i : Fin I.m,
        ((st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1)) = 0 := by
      rw [← hW_eq]; dsimp only [totalW]; rw [hcands_empty]; simp
    have hpick : wmPickMedian cands totalW = none := by
      unfold wmPickMedian; rw [hcands_empty]; rfl
    have hst_eq : wmStep (List.ofFn I.p) (List.ofFn I.mult) (List.ofFn I.s) P pad st = st := by
      unfold wmStep
      simp only [List.length_ofFn]
      change (match wmPickMedian cands totalW with | none => st | some _ => _) = st
      rw [hpick]
    dsimp only
    rw [hst_eq, hW0]
    exact ⟨hinv_len, hinv_ub, hinv_den, hinv_mat_len, hinv_mat_rows, hinv_feas, hinv_mk,
      hinv_cand, by omega⟩
  · have hpos_cands : ∀ c ∈ cands, 0 < c.1.2 := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨i, hiF, rfl⟩
      have hi : i < I.m := List.mem_range.mp (List.mem_filter.mp hiF).1
      dsimp only
      rw [hs_get ⟨i, hi⟩]
      exact I.hs ⟨i, hi⟩
    obtain ⟨u, hpick, ⟨c0, hc0_in, hc0_eq⟩, hwLe, hwGe⟩ :=
      wmPickMedian_spec cands hcands_empty hpos_cands
    have huDen_pos : 0 < u.2 := hc0_eq ▸ hpos_cands c0 hc0_in
    have huDen_ne : (u.2 == 0) = false := beq_eq_false_iff_ne.mpr huDen_pos.ne'
    have hstep_eq :
        wmStep (List.ofFn I.p) (List.ofFn I.mult) (List.ofFn I.s) P pad st =
        match rawCheckHMThresholdPad (List.ofFn I.p) (List.ofFn I.mult) (List.ofFn I.s)
            u.1 u.2 pad with
        | some mat =>
          let ivs' := (List.range I.m).map fun i =>
            let iv := st.1.getD i (0, 0)
            let si := speedsL.getD i 1
            (min (P + 1) iv.1, min (P + 1) (min iv.2 ((si * u.1 + u.2 - 1) / u.2)))
          let best' :=
            if u.1 * st.2.1.2 < st.2.1.1 * u.2 then ((u.1, u.2), mat) else st.2
          (ivs', best')
        | none =>
          let ivs' := (List.range I.m).map fun i =>
            let iv := st.1.getD i (0, 0)
            let si := speedsL.getD i 1
            (min (P + 1) (max iv.1 ((si * u.1) / u.2 + 1)), min (P + 1) iv.2)
          (ivs', st.2) := by
      unfold wmStep
      simp only [List.length_ofFn]
      change (match wmPickMedian cands totalW with | none => st | some u => _) = _
      rw [hpick]
      simp only [huDen_ne, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hchk := rawCheckHMThresholdPad_spec I (num := u.1) hpBound huDen_pos
      hpad_cfg hpad_W hpad_T
    dsimp only
    rw [hstep_eq]
    cases hres : rawCheckHMThresholdPad (List.ofFn I.p) (List.ofFn I.mult) (List.ofFn I.s)
        u.1 u.2 pad with
    | some mat =>
      rw [hres] at hchk
      obtain ⟨hm_len, hm_rows, hm_feas, hm_mk⟩ := hchk
      dsimp only
      let ivs' := (List.range I.m).map fun i =>
        let iv := st.1.getD i (0, 0)
        let si := speedsL.getD i 1
        (min (P + 1) iv.1, min (P + 1) (min iv.2 ((si * u.1 + u.2 - 1) / u.2)))
      let best' := if u.1 * st.2.1.2 < st.2.1.1 * u.2 then ((u.1, u.2), mat) else st.2
      have hivs'_get : ∀ i : Fin I.m, ivs'.getD i.val (0, 0) =
          (min (P + 1) (st.1.getD i.val (0, 0)).1,
            min (P + 1) (min (st.1.getD i.val (0, 0)).2 ((I.s i * u.1 + u.2 - 1) / u.2))) := by
        intro i
        rw [list_getD_eq_getElem ivs' (by simp [ivs', i.isLt]) (0, 0)]
        simp only [ivs', List.getElem_map, List.getElem_range, hs_get i]
      have hbest'_den : 0 < best'.1.2 := by
        dsimp only [best']; split_ifs <;> assumption
      have hbest'_le_old : (best'.1.1 : ℝ) / (best'.1.2 : ℝ) ≤
          (st.2.1.1 : ℝ) / (st.2.1.2 : ℝ) := by
        dsimp only [best']; split_ifs with hlt
        · rw [div_le_div_iff₀ (Nat.cast_pos.mpr huDen_pos) (Nat.cast_pos.mpr hinv_den)]
          exact_mod_cast hlt.le
        · exact le_refl _
      have hbest'_le_u : (best'.1.1 : ℝ) / (best'.1.2 : ℝ) ≤ (u.1 : ℝ) / (u.2 : ℝ) := by
        dsimp only [best']; split_ifs with hlt
        · exact le_refl _
        · rw [div_le_div_iff₀ (Nat.cast_pos.mpr hinv_den) (Nat.cast_pos.mpr huDen_pos)]
          exact_mod_cast Nat.le_of_not_lt hlt
      -- Sum of weights of candidates `≥ u`
      have hshrink : 4 * (∑ i : Fin I.m,
            ((ivs'.getD i.val (0, 0)).2 - (ivs'.getD i.val (0, 0)).1)) ≤
          3 * (∑ i : Fin I.m,
            ((st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1)) := by
        have hwGe_fin :
            ((cands.filter fun c' => ratLe u c'.1).map Prod.snd).sum =
              ∑ i : Fin I.m,
                if (st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2 ∧
                    ratLe u (((st.1.getD i.val (0, 0)).1 + (st.1.getD i.val (0, 0)).2) / 2,
                      I.s i) = true
                then (st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1
                else 0 := by
          dsimp only [cands]
          rw [List.filter_map, List.map_map, List.filter_filter]
          have hrange : List.range I.m = (List.finRange I.m).map Fin.val := by
            refine List.ext_getElem (by simp) fun i h1 h2 => by simp
          rw [hrange, List.filter_map, List.map_map]
          have hgen : ∀ (l : List (Fin I.m)),
              ((l.filter fun i =>
                  (ratLe u (((st.1.getD i.val (0, 0)).1 + (st.1.getD i.val (0, 0)).2) / 2,
                      speedsL.getD i.val 1) &&
                    decide ((st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2))).map
                fun i => (st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1).sum =
              (l.map fun i =>
                if (st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2 ∧
                    ratLe u (((st.1.getD i.val (0, 0)).1 + (st.1.getD i.val (0, 0)).2) / 2,
                      I.s i) = true
                then (st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1
                else 0).sum := by
            intro l; induction l with
            | nil => simp
            | cons i rest ih =>
              simp only [List.filter_cons, List.map_cons, List.sum_cons, hs_get i]
              by_cases hcond : (st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2 ∧
                  ratLe u (((st.1.getD i.val (0, 0)).1 + (st.1.getD i.val (0, 0)).2) / 2,
                    I.s i) = true
              · simp only [hcond.1, hcond.2, decide_true, Bool.true_and, ↓reduceIte,
                  List.map_cons, List.sum_cons, and_self, ih]
              · have hf : (ratLe u (((st.1.getD i.val (0, 0)).1 + (st.1.getD i.val (0, 0)).2) / 2,
                      I.s i) &&
                    decide ((st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2)) = false := by
                  rw [Bool.and_eq_false_iff]; by_cases h1 :
                      (st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2
                  · left; cases h2 : ratLe u _ with
                    | false => rfl
                    | true => exact absurd ⟨h1, h2⟩ hcond
                  · right; exact decide_eq_false h1
                simp only [hcond, hf, Bool.false_eq_true, ↓reduceIte, zero_add, ih]
          exact (hgen (List.finRange I.m)).trans (by
            have hof : ((List.finRange I.m).map fun i =>
                  if (st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2 ∧
                      ratLe u (((st.1.getD i.val (0, 0)).1 + (st.1.getD i.val (0, 0)).2) / 2,
                        I.s i) = true
                  then (st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1
                  else 0) = List.ofFn fun i : Fin I.m =>
                  if (st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2 ∧
                      ratLe u (((st.1.getD i.val (0, 0)).1 + (st.1.getD i.val (0, 0)).2) / 2,
                        I.s i) = true
                  then (st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1
                  else 0 := by
              refine List.ext_getElem (by simp) fun i h1 h2 => by simp
            rw [hof, List.sum_ofFn])
        have hper_i : ∀ i : Fin I.m,
            2 * ((ivs'.getD i.val (0, 0)).2 - (ivs'.getD i.val (0, 0)).1) +
              (if (st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2 ∧
                  ratLe u (((st.1.getD i.val (0, 0)).1 + (st.1.getD i.val (0, 0)).2) / 2,
                    I.s i) = true
              then (st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1
              else 0) ≤
            2 * ((st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1) := by
          intro i
          rw [hivs'_get i]
          have hub := hinv_ub i
          set l := (st.1.getD i.val (0, 0)).1
          set r := (st.1.getD i.val (0, 0)).2
          have hmin_r : min (P + 1) (min r ((I.s i * u.1 + u.2 - 1) / u.2)) ≤ r :=
            (Nat.min_le_right _ _).trans (Nat.min_le_left _ _)
          split_ifs with hcond
          · obtain ⟨hlt, hrat⟩ := hcond
            have hl_le : l ≤ P + 1 := by omega
            have hmul : u.1 * I.s i ≤ ((l + r) / 2) * u.2 := by
              unfold ratLe at hrat; simpa using hrat
            have hdiv : (I.s i * u.1 + u.2 - 1) / u.2 ≤ (l + r) / 2 := by
              rw [Nat.div_le_iff_le_mul_add_pred huDen_pos]
              have hcomm1 : I.s i * u.1 = u.1 * I.s i := mul_comm _ _
              have hcomm2 : u.2 * ((l + r) / 2) = ((l + r) / 2) * u.2 := mul_comm _ _
              omega
            have hr'_le : min (P + 1) (min r ((I.s i * u.1 + u.2 - 1) / u.2)) ≤ (l + r) / 2 :=
              ((Nat.min_le_right _ _).trans (Nat.min_le_right _ _)).trans hdiv
            have hl'_eq : min (P + 1) l = l := Nat.min_eq_right hl_le
            rw [hl'_eq]
            omega
          · by_cases hlr : l ≤ r
            · have hl'_eq : min (P + 1) l = l := Nat.min_eq_right (by omega)
              rw [hl'_eq]; omega
            · have h0 : r - l = 0 := by omega
              have h0' : min (P + 1) (min r ((I.s i * u.1 + u.2 - 1) / u.2)) -
                  min (P + 1) l = 0 := by omega
              omega
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper_i i
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hwGe_fin] at hsum
        have hW' : (cands.map Prod.snd).sum =
            ∑ i : Fin I.m, ((st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1) := hW_eq
        rw [hW'] at hwGe
        omega
      refine ⟨by simp, fun i => by rw [hivs'_get i]; exact Nat.min_le_left _ _,
        hbest'_den, ?_, ?_, ?_, ?_, ?_, hshrink⟩
      · split_ifs <;> assumption
      · split_ifs <;> assumption
      · split_ifs <;> assumption
      · split_ifs <;> assumption
      · intro i L hLP hy hlt_best'
        have hlt_old : (L : ℝ) / (I.s i : ℝ) < (st.2.1.1 : ℝ) / (st.2.1.2 : ℝ) :=
          lt_of_lt_of_le hlt_best' hbest'_le_old
        obtain ⟨hlL, hLr⟩ := hinv_cand i L hLP hy hlt_old
        have hlt_u : (L : ℝ) / (I.s i : ℝ) < (u.1 : ℝ) / (u.2 : ℝ) :=
          lt_of_lt_of_le hlt_best' hbest'_le_u
        rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (I.hs i)) (Nat.cast_pos.mpr huDen_pos)] at hlt_u
        have hmul_lt : L * u.2 < u.1 * I.s i := by exact_mod_cast hlt_u
        have hL_lt_div : L < (I.s i * u.1 + u.2 - 1) / u.2 := by
          have hle_succ : (L + 1) * u.2 ≤ I.s i * u.1 + u.2 - 1 := by
            have h1 : (L + 1) * u.2 = L * u.2 + u.2 := by ring
            have h2 : u.1 * I.s i = I.s i * u.1 := mul_comm _ _
            omega
          exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le huDen_pos).mpr hle_succ)
        rw [hivs'_get i]
        exact ⟨le_trans (Nat.min_le_right _ _) hlL,
          lt_min (by omega) (lt_min hLr hL_lt_div)⟩
    | none =>
      rw [hres] at hchk
      dsimp only
      let ivs' := (List.range I.m).map fun i =>
        let iv := st.1.getD i (0, 0)
        let si := speedsL.getD i 1
        (min (P + 1) (max iv.1 ((si * u.1) / u.2 + 1)), min (P + 1) iv.2)
      have hivs'_get : ∀ i : Fin I.m, ivs'.getD i.val (0, 0) =
          (min (P + 1) (max (st.1.getD i.val (0, 0)).1 ((I.s i * u.1) / u.2 + 1)),
            min (P + 1) (st.1.getD i.val (0, 0)).2) := by
        intro i
        rw [list_getD_eq_getElem ivs' (by simp [ivs', i.isLt]) (0, 0)]
        simp only [ivs', List.getElem_map, List.getElem_range, hs_get i]
      have hshrink : 4 * (∑ i : Fin I.m,
            ((ivs'.getD i.val (0, 0)).2 - (ivs'.getD i.val (0, 0)).1)) ≤
          3 * (∑ i : Fin I.m,
            ((st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1)) := by
        have hwLe_fin :
            ((cands.filter fun c' => ratLe c'.1 u).map Prod.snd).sum =
              ∑ i : Fin I.m,
                if (st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2 ∧
                    ratLe (((st.1.getD i.val (0, 0)).1 + (st.1.getD i.val (0, 0)).2) / 2,
                      I.s i) u = true
                then (st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1
                else 0 := by
          dsimp only [cands]
          rw [List.filter_map, List.map_map, List.filter_filter]
          have hrange : List.range I.m = (List.finRange I.m).map Fin.val := by
            refine List.ext_getElem (by simp) fun i h1 h2 => by simp
          rw [hrange, List.filter_map, List.map_map]
          have hgen : ∀ (l : List (Fin I.m)),
              ((l.filter fun i =>
                  (ratLe (((st.1.getD i.val (0, 0)).1 + (st.1.getD i.val (0, 0)).2) / 2,
                      speedsL.getD i.val 1) u &&
                    decide ((st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2))).map
                fun i => (st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1).sum =
              (l.map fun i =>
                if (st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2 ∧
                    ratLe (((st.1.getD i.val (0, 0)).1 + (st.1.getD i.val (0, 0)).2) / 2,
                      I.s i) u = true
                then (st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1
                else 0).sum := by
            intro l; induction l with
            | nil => simp
            | cons i rest ih =>
              simp only [List.filter_cons, List.map_cons, List.sum_cons, hs_get i]
              by_cases hcond : (st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2 ∧
                  ratLe (((st.1.getD i.val (0, 0)).1 + (st.1.getD i.val (0, 0)).2) / 2,
                    I.s i) u = true
              · simp only [hcond.1, hcond.2, decide_true, Bool.true_and, ↓reduceIte,
                  List.map_cons, List.sum_cons, and_self, ih]
              · have hf : (ratLe (((st.1.getD i.val (0, 0)).1 + (st.1.getD i.val (0, 0)).2) / 2,
                      I.s i) u &&
                    decide ((st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2)) = false := by
                  rw [Bool.and_eq_false_iff]; by_cases h1 :
                      (st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2
                  · left; cases h2 : ratLe _ u with
                    | false => rfl
                    | true => exact absurd ⟨h1, h2⟩ hcond
                  · right; exact decide_eq_false h1
                simp only [hcond, hf, Bool.false_eq_true, ↓reduceIte, zero_add, ih]
          exact (hgen (List.finRange I.m)).trans (by
            have hof : ((List.finRange I.m).map fun i =>
                  if (st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2 ∧
                      ratLe (((st.1.getD i.val (0, 0)).1 + (st.1.getD i.val (0, 0)).2) / 2,
                        I.s i) u = true
                  then (st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1
                  else 0) = List.ofFn fun i : Fin I.m =>
                  if (st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2 ∧
                      ratLe (((st.1.getD i.val (0, 0)).1 + (st.1.getD i.val (0, 0)).2) / 2,
                        I.s i) u = true
                  then (st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1
                  else 0 := by
              refine List.ext_getElem (by simp) fun i h1 h2 => by simp
            rw [hof, List.sum_ofFn])
        have hper_i : ∀ i : Fin I.m,
            2 * ((ivs'.getD i.val (0, 0)).2 - (ivs'.getD i.val (0, 0)).1) +
              (if (st.1.getD i.val (0, 0)).1 < (st.1.getD i.val (0, 0)).2 ∧
                  ratLe (((st.1.getD i.val (0, 0)).1 + (st.1.getD i.val (0, 0)).2) / 2,
                    I.s i) u = true
              then (st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1
              else 0) ≤
            2 * ((st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1) := by
          intro i
          rw [hivs'_get i]
          have hub := hinv_ub i
          set l := (st.1.getD i.val (0, 0)).1
          set r := (st.1.getD i.val (0, 0)).2
          have hr'_eq : min (P + 1) r = r := Nat.min_eq_right hub
          rw [hr'_eq]
          split_ifs with hcond
          · obtain ⟨hlt, hrat⟩ := hcond
            have hmul : ((l + r) / 2) * u.2 ≤ u.1 * I.s i := by
              unfold ratLe at hrat; simpa using hrat
            have hdiv : (l + r) / 2 ≤ (I.s i * u.1) / u.2 :=
              (Nat.le_div_iff_mul_le huDen_pos).mpr (by rw [mul_comm (I.s i) u.1]; exact hmul)
            have hmid_le : (l + r) / 2 + 1 ≤ min (P + 1) (max l ((I.s i * u.1) / u.2 + 1)) :=
              le_min (by omega) (le_trans (Nat.add_le_add_right hdiv 1) (le_max_right _ _))
            omega
          · by_cases hlr : l ≤ r
            · have hl_le : l ≤ min (P + 1) (max l ((I.s i * u.1) / u.2 + 1)) :=
                le_min (by omega) (le_max_left _ _)
              omega
            · have h0 : r - l = 0 := by omega
              have h0' : r - min (P + 1) (max l ((I.s i * u.1) / u.2 + 1)) = 0 := by
                have : r ≤ min (P + 1) (max l ((I.s i * u.1) / u.2 + 1)) :=
                  le_min hub (le_trans (Nat.le_of_not_le hlr) (le_max_left _ _))
                omega
              omega
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper_i i
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hwLe_fin] at hsum
        have hW' : (cands.map Prod.snd).sum =
            ∑ i : Fin I.m, ((st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1) := hW_eq
        rw [hW'] at hwLe
        omega
      refine ⟨by simp, fun i => by rw [hivs'_get i]; exact Nat.min_le_left _ _,
        hinv_den, hinv_mat_len, hinv_mat_rows, hinv_feas, hinv_mk, ?_, hshrink⟩
      intro i L hLP hy hlt_best
      obtain ⟨hlL, hLr⟩ := hinv_cand i L hLP hy hlt_best
      obtain ⟨y, hy_feas, hy_mk⟩ := hy
      have hu_lt_y := hchk y hy_feas
      have hu_lt_L : (u.1 : ℝ) / (u.2 : ℝ) < (L : ℝ) / (I.s i : ℝ) :=
        lt_of_lt_of_le hu_lt_y hy_mk
      rw [div_lt_div_iff₀ (Nat.cast_pos.mpr huDen_pos) (Nat.cast_pos.mpr (I.hs i))] at hu_lt_L
      have hmul_lt : I.s i * u.1 < L * u.2 := by
        have : u.1 * I.s i < L * u.2 := by exact_mod_cast hu_lt_L
        linarith [mul_comm u.1 (I.s i)]
      have hdiv_lt : (I.s i * u.1) / u.2 < L := (Nat.div_lt_iff_lt_mul huDen_pos).mpr hmul_lt
      rw [hivs'_get i]
      exact ⟨le_trans (Nat.min_le_right _ _) (max_le hlL (Nat.succ_le_of_lt hdiv_lt)),
        by rw [Nat.min_eq_right (hinv_ub i)]; exact hLr⟩

private theorem solveRawHighMultPad_spec_aux (I : HighMultInstance) {pBound pad : ℕ}
    (hpBound : ∀ k : Fin I.d, I.p k ≤ pBound)
    (hpad_cfg : (pBound ^ 4) ^ (I.d + 1) ≤ pad)
    (hpad_W : (8 * (I.d + 2) * pBound ^ 4 * (pBound ^ 4 + pBound + I.d + 2) + 1) ^ (I.d + 2) ≤ pad)
    (hpad_T : I.m + 2 * (I.d + 2) * I.m * pBound ^ 4 ≤ pad) :
    ∃ mat : List (List ℕ),
      solveRawHighMultPad I.toRaw pad = some mat ∧
      mat.length = I.m ∧
      (∀ row ∈ mat, row.length = I.d) ∧
      I.IsOptimalSchedule (fun i k => (mat.getD i.val []).getD k.val 0) := by
  let P := I.totalProcTime
  let psL := List.ofFn I.p
  let multsL := List.ofFn I.mult
  let speedsL := List.ofFn I.s
  have hmap_fst : (List.ofFn fun k : Fin I.d => (I.p k, I.mult k)).map Prod.fst = psL := by
    refine List.ext_getElem (by simp [psL]) fun k h1 h2 => by simp [psL]
  have hmap_snd : (List.ofFn fun k : Fin I.d => (I.p k, I.mult k)).map Prod.snd = multsL := by
    refine List.ext_getElem (by simp [multsL]) fun k h1 h2 => by simp [multsL]
  have hne_jt : (List.ofFn fun k : Fin I.d => (I.p k, I.mult k)).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; intro h
    have := congrArg List.length h; simp at this; have := I.hd; omega
  have hne_s : speedsL.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; intro h
    have := congrArg List.length h; simp [speedsL] at this; have := I.hm; omega
  have hP_eq : dotNat psL multsL = P := by
    dsimp only [P, psL, multsL]
    rw [dotNat_ofFn, I.totalProcTime_eq]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  let initIvs := List.replicate I.m (0, P + 1)
  let initMat := (List.range I.m).map fun i => if i == 0 then multsL else List.replicate I.d 0
  let initSt : WMState := (initIvs, ((P, speedsL.getD 0 1), initMat))
  let stepFn := wmStep psL multsL speedsL P pad
  let b := (I.m * (P + 1)).size
  have hs0 : speedsL.getD 0 1 = I.s ⟨0, I.hm⟩ := by
    rw [list_getD_eq_getElem speedsL (by simp [speedsL, I.hm]) 1]; simp [speedsL]
  -- Base invariant for `initSt`
  have hinit_len : initSt.1.length = I.m := by simp [initSt, initIvs]
  have hinit_ub : ∀ i : Fin I.m, (initSt.1.getD i.val (0, 0)).2 ≤ P + 1 := fun i => by
    dsimp only [initSt, initIvs]
    rw [list_getD_eq_getElem _ (by simp [i.isLt]) (0, 0)]; simp
  have hinit_den : 0 < initSt.2.1.2 := by dsimp only [initSt]; rw [hs0]; exact I.hs ⟨0, I.hm⟩
  have hinit_mat_len : initSt.2.2.length = I.m := by simp [initSt, initMat]
  have hinit_mat_rows : ∀ row ∈ initSt.2.2, row.length = I.d := by
    intro row hrow
    rcases List.mem_map.mp hrow with ⟨i, _, rfl⟩
    split_ifs <;> simp [multsL]
  have hinit_get : ∀ (i : Fin I.m) (k : Fin I.d),
      (initSt.2.2.getD i.val []).getD k.val 0 = if i.val = 0 then I.mult k else 0 := by
    intro i k
    dsimp only [initSt, initMat]
    rw [list_getD_eq_getElem _ (by simp [i.isLt]) []]
    simp only [List.getElem_map, List.getElem_range]
    by_cases h0 : i.val = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      rw [list_getD_eq_getElem multsL (by simp [multsL, k.isLt]) 0]; simp [multsL]
    · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte, h0]
      rw [list_getD_eq_getElem _ (by simp [k.isLt]) 0]; simp
  have hinit_feas : I.IsFeasibleAssignment (fun i k => (initSt.2.2.getD i.val []).getD k.val 0) :=
    (I.isFeasibleAssignment_iff _).mpr fun k => by
      simp_rw [hinit_get _ k]
      have hfilt : (∑ i : Fin I.m, if i.val = 0 then I.mult k else 0) =
          ∑ i : Fin I.m, if i = ⟨0, I.hm⟩ then I.mult k else 0 :=
        Finset.sum_congr rfl fun i _ => by simp [Fin.ext_iff]
      rw [hfilt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hinit_mk : I.makespan (fun i k => (initSt.2.2.getD i.val []).getD k.val 0) ≤
      (initSt.2.1.1 : ℝ) / (initSt.2.1.2 : ℝ) := by
    rw [I.makespan_le_iff]
    intro i
    rw [I.intLoad_eq]
    simp_rw [hinit_get i]
    dsimp only [initSt]
    rw [hs0]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]
      have hi0 : i = ⟨0, I.hm⟩ := Fin.ext h0
      subst hi0
      have hsum : (∑ k : Fin I.d, I.p k * I.mult k) = P := by
        dsimp only [P]; rw [I.totalProcTime_eq]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hsum]
    · simp only [h0, ↓reduceIte, mul_zero, Finset.sum_const_zero, Nat.cast_zero, zero_div]
      positivity
  have hinit_cand : ∀ (i : Fin I.m) (L : ℕ), L ≤ P →
      (∃ y : Fin I.m → Fin I.d → ℕ, I.IsFeasibleAssignment y ∧
        I.makespan y ≤ (L : ℝ) / (I.s i : ℝ)) →
      (L : ℝ) / (I.s i : ℝ) < (initSt.2.1.1 : ℝ) / (initSt.2.1.2 : ℝ) →
      (initSt.1.getD i.val (0, 0)).1 ≤ L ∧ L < (initSt.1.getD i.val (0, 0)).2 := by
    intro i L hLP _ _
    dsimp only [initSt, initIvs]
    rw [list_getD_eq_getElem _ (by simp [i.isLt]) (0, 0)]
    simp only [List.getElem_replicate]
    omega
  -- Inductive invariant for `stepFn^[t] initSt`
  let W : WMState → ℕ := fun st =>
    ∑ i : Fin I.m, ((st.1.getD i.val (0, 0)).2 - (st.1.getD i.val (0, 0)).1)
  have hW_init : W initSt = I.m * (P + 1) := by
    dsimp only [W, initSt, initIvs]
    have hterm : ∀ i : Fin I.m,
        ((List.replicate I.m (0, P + 1)).getD i.val (0, 0)).2 -
          ((List.replicate I.m (0, P + 1)).getD i.val (0, 0)).1 = P + 1 := fun i => by
      rw [list_getD_eq_getElem _ (by simp [i.isLt]) (0, 0)]; simp
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hiter : ∀ t : ℕ,
      let st := stepFn^[t] initSt
      st.1.length = I.m ∧
      (∀ i : Fin I.m, (st.1.getD i.val (0, 0)).2 ≤ P + 1) ∧
      0 < st.2.1.2 ∧
      st.2.2.length = I.m ∧
      (∀ row ∈ st.2.2, row.length = I.d) ∧
      I.IsFeasibleAssignment (fun i k => (st.2.2.getD i.val []).getD k.val 0) ∧
      I.makespan (fun i k => (st.2.2.getD i.val []).getD k.val 0) ≤
        (st.2.1.1 : ℝ) / (st.2.1.2 : ℝ) ∧
      (∀ (i : Fin I.m) (L : ℕ), L ≤ P →
        (∃ y : Fin I.m → Fin I.d → ℕ, I.IsFeasibleAssignment y ∧
          I.makespan y ≤ (L : ℝ) / (I.s i : ℝ)) →
        (L : ℝ) / (I.s i : ℝ) < (st.2.1.1 : ℝ) / (st.2.1.2 : ℝ) →
        (st.1.getD i.val (0, 0)).1 ≤ L ∧ L < (st.1.getD i.val (0, 0)).2) ∧
      4 ^ t * W st ≤ 3 ^ t * W initSt := by
    intro t
    induction t with
    | zero =>
      exact ⟨hinit_len, hinit_ub, hinit_den, hinit_mat_len, hinit_mat_rows, hinit_feas, hinit_mk,
        hinit_cand, by simp⟩
    | succ t ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih
      have hnext := wm_inv_step I hpBound hpad_cfg hpad_W hpad_T (stepFn^[t] initSt)
        h1 h2 h3 h4 h5 h6 h7 h8
      rw [Function.iterate_succ_apply']
      obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hnext
      refine ⟨n1, n2, n3, n4, n5, n6, n7, n8, ?_⟩
      have hmul1 : 4 ^ t * (4 * W (stepFn (stepFn^[t] initSt))) ≤
          4 ^ t * (3 * W (stepFn^[t] initSt)) := Nat.mul_le_mul_left (4 ^ t) n9
      have hmul2 : 3 * (4 ^ t * W (stepFn^[t] initSt)) ≤ 3 * (3 ^ t * W initSt) :=
        Nat.mul_le_mul_left 3 h9
      calc 4 ^ (t + 1) * W (stepFn (stepFn^[t] initSt))
          = 4 ^ t * (4 * W (stepFn (stepFn^[t] initSt))) := by ring
        _ ≤ 4 ^ t * (3 * W (stepFn^[t] initSt)) := hmul1
        _ = 3 * (4 ^ t * W (stepFn^[t] initSt)) := by ring
        _ ≤ 3 * (3 ^ t * W initSt) := hmul2
        _ = 3 ^ (t + 1) * W initSt := by ring
  obtain ⟨_, _, _, hf_len, hf_rows, hf_feas, hf_mk, hf_cand, hf_W⟩ := hiter (3 * b)
  set finalSt := stepFn^[3 * b] initSt
  have hW_zero : W finalSt = 0 := by
    have hpow_le : 2 ^ b * (3 ^ 3) ^ b ≤ (4 ^ 3) ^ b := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by decide : 2 * 3 ^ 3 ≤ 4 ^ 3) b
    have h4pow : 4 ^ (3 * b) = (4 ^ 3) ^ b := Nat.pow_mul 4 3 b
    have h3pow : 3 ^ (3 * b) = (3 ^ 3) ^ b := Nat.pow_mul 3 3 b
    rw [h4pow, h3pow] at hf_W
    have h2W : 2 ^ b * W finalSt ≤ W initSt := by
      have hmul : 2 ^ b * (3 ^ 3) ^ b * W finalSt ≤ (3 ^ 3) ^ b * W initSt :=
        (Nat.mul_le_mul_right (W finalSt) hpow_le).trans hf_W
      have hpos3 : 0 < (3 ^ 3) ^ b := Nat.pow_pos (by decide : 0 < 3 ^ 3)
      have hmul' : (3 ^ 3) ^ b * (2 ^ b * W finalSt) ≤ (3 ^ 3) ^ b * W initSt := by
        linarith
      exact Nat.le_of_mul_le_mul_left hmul' hpos3
    have hlt2 : W initSt < 2 ^ b := by
      rw [hW_init]; exact Nat.lt_size_self (I.m * (P + 1))
    by_contra hne
    have hge1 : 1 ≤ W finalSt := Nat.pos_of_ne_zero hne
    have : 2 ^ b ≤ 2 ^ b * W finalSt := Nat.le_mul_of_pos_right (2 ^ b) hge1
    omega
  have hsolve_eq : solveRawHighMultPad I.toRaw pad = some finalSt.2.2 := by
    unfold solveRawHighMultPad
    rw [I.toRaw_eq]
    have hne_s' : (List.ofFn I.s).isEmpty = false := hne_s
    simp only [hne_jt, hne_s', Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      hmap_fst, hmap_snd, List.length_ofFn, hP_eq]
    dsimp only [finalSt, stepFn, initSt, initIvs, initMat, b, psL, multsL, speedsL]
    simp only [List.length_ofFn]
  refine ⟨finalSt.2.2, hsolve_eq, hf_len, hf_rows,
    (I.isOptimalSchedule_iff _).mpr ⟨hf_feas, fun y hy => ?_⟩⟩
  by_contra hlt_y
  have hlt_y' : I.makespan y < I.makespan (fun i k => (finalSt.2.2.getD i.val []).getD k.val 0) :=
    not_le.mp hlt_y
  have hlt_best : I.makespan y < (finalSt.2.1.1 : ℝ) / (finalSt.2.1.2 : ℝ) :=
    lt_of_lt_of_le hlt_y' hf_mk
  -- Realize `I.makespan y` on some machine `i*`
  have hne_univ : (Finset.univ : Finset (Fin I.m)).Nonempty := by
    have : Nonempty (Fin I.m) := I.nonempty_machines; exact Finset.univ_nonempty
  obtain ⟨iStar, _, hiStar⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin I.m => (I.intLoad y i : ℝ) / (I.s i : ℝ)) hne_univ
  have hmk_eq : I.makespan y = (I.intLoad y iStar : ℝ) / (I.s iStar : ℝ) :=
    le_antisymm
      ((I.makespan_le_iff y).mpr fun i => hiStar i (Finset.mem_univ i))
      ((I.makespan_le_iff y).mp (le_refl _) iStar)
  rw [hmk_eq] at hlt_best
  obtain ⟨hlL, hLr⟩ := hf_cand iStar (I.intLoad y iStar)
    (I.intLoad_le_totalProcTime hy iStar) ⟨y, hy, hmk_eq.le⟩ hlt_best
  have hle_W : (finalSt.1.getD iStar.val (0, 0)).2 - (finalSt.1.getD iStar.val (0, 0)).1 ≤
      W finalSt :=
    Finset.single_le_sum
      (f := fun i : Fin I.m => (finalSt.1.getD i.val (0, 0)).2 - (finalSt.1.getD i.val (0, 0)).1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ iStar)
  omega

/-- **Exact Optimality of `solveRawHighMultPad` (`main.tex:612-635`)**:
Whenever `pad` satisfies the `(d + 1)` configuration and Multi-Choice ILP state-space bounds of `I`,
`solveRawHighMultPad I.toRaw pad` returns `some mat` defining an optimal schedule for `I`. -/
theorem solveRawHighMultPad_spec (I : HighMultInstance) {pad : ℕ}
    (hpad_cfg : (I.pMax ^ 4) ^ (I.d + 1) ≤ pad)
    (hpad_W : (8 * (I.d + 2) * I.pMax ^ 4 * (I.pMax ^ 4 + I.pMax + I.d + 2) + 1) ^ (I.d + 2) ≤ pad)
    (hpad_T : I.m + 2 * (I.d + 2) * I.m * I.pMax ^ 4 ≤ pad) :
    ∃ mat : List (List ℕ),
      solveRawHighMultPad I.toRaw pad = some mat ∧
      mat.length = I.m ∧
      (∀ row ∈ mat, row.length = I.d) ∧
      I.IsOptimalSchedule (fun i k => (mat.getD i.val []).getD k.val 0) :=
  solveRawHighMultPad_spec_aux I I.le_pMax hpad_cfg hpad_W hpad_T

/-- **Exact Optimality of `solveRawUniformPad` (`main.tex:161-164, 597-611`)**:
Whenever `pad` satisfies the `(numDistinct + 1)` configuration and Multi-Choice ILP bounds of `I`,
`solveRawUniformPad I.toRaw pad` returns `some σL` defining an optimal schedule
`σ : Fin I.n → Fin I.m` for `I` (`I.IsOptimalSchedule σ`). -/
theorem solveRawUniformPad_spec (I : UniformMachineInstance) {pad : ℕ}
    (hpad_cfg : (I.pMax ^ 4) ^ (I.numDistinct + 1) ≤ pad)
    (hpad_W : (8 * (I.numDistinct + 2) * I.pMax ^ 4 *
        (I.pMax ^ 4 + I.pMax + I.numDistinct + 2) + 1) ^ (I.numDistinct + 2) ≤ pad)
    (hpad_T : I.m + 2 * (I.numDistinct + 2) * I.m * I.pMax ^ 4 ≤ pad) :
    ∃ σL : List ℕ,
      solveRawUniformPad I.toRaw pad = some σL ∧
      σL.length = I.n ∧
      ∃ hlt : ∀ j : Fin I.n, σL.getD j.val 0 < I.m,
        I.IsOptimalSchedule (fun j => ⟨σL.getD j.val 0, hlt j⟩) := by
  let psL := List.ofFn I.p
  let ds := rawDistinctSizes psL
  obtain ⟨hds_nd, hds_mem⟩ := rawDistinctSizes_spec psL
  have hds_toFinset : ds.toFinset = I.distinctSizes := by
    ext v
    rw [List.mem_toFinset, hds_mem v, I.mem_distinctSizes]
    exact List.mem_ofFn
  have hds_len : ds.length = I.numDistinct := by
    rw [← I.card_distinctSizes, ← hds_toFinset, List.toFinset_card_of_nodup hds_nd]
  let pHM : Fin ds.length → ℕ := fun k => ds[k.val]
  let multHM : Fin ds.length → ℕ := fun k => psL.count (pHM k)
  have hpHM_pos : ∀ k : Fin ds.length, 0 < pHM k := fun k => by
    have hmem : pHM k ∈ psL := (hds_mem _).mp (List.getElem_mem k.isLt)
    rcases List.mem_ofFn.mp hmem with ⟨j, hj⟩
    rw [← hj]; exact I.hp j
  have hpHM_inj : Function.Injective pHM := fun k₁ k₂ h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hds_nd).mp h)
  have hpHM_le : ∀ k : Fin ds.length, pHM k ≤ I.pMax := fun k => by
    have hmem : pHM k ∈ psL := (hds_mem _).mp (List.getElem_mem k.isLt)
    rcases List.mem_ofFn.mp hmem with ⟨j, hj⟩
    rw [← hj]; exact I.le_pMax j
  let hmI : HighMultInstance :=
    { d := ds.length, m := I.m, p := pHM, mult := multHM, s := I.s,
      hd := hds_len ▸ I.numDistinct_pos, hm := I.hm, hp := hpHM_pos, hs := I.hs, hinj := hpHM_inj }
  have hjt_eq : (ds.map fun v => (v, psL.count v)) = List.ofFn fun k : Fin hmI.d =>
      (hmI.p k, hmI.mult k) := by
    refine List.ext_getElem (by simp [hmI]) fun k h1 h2 => by simp [hmI, pHM, multHM]
  have hne_ps : psL.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; intro h
    have := congrArg List.length h; simp [psL] at this; have := I.hm; have := I.hmn; omega
  have hne_s : (List.ofFn I.s).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; intro h
    have := congrArg List.length h; simp at this; have := I.hm; omega
  obtain ⟨mat, hhm_some, hmat_len, _, hmat_opt⟩ :=
    solveRawHighMultPad_spec_aux hmI (pBound := I.pMax) (pad := pad) hpHM_le
      (by change (I.pMax ^ 4) ^ (ds.length + 1) ≤ pad; rw [hds_len]; exact hpad_cfg)
      (by
        change (8 * (ds.length + 2) * I.pMax ^ 4 *
          (I.pMax ^ 4 + I.pMax + ds.length + 2) + 1) ^ (ds.length + 2) ≤ pad
        rw [hds_len]; exact hpad_W)
      (by
        change I.m + 2 * (ds.length + 2) * I.m * I.pMax ^ 4 ≤ pad
        rw [hds_len]; exact hpad_T)
  obtain ⟨hmat_feas, hmat_min⟩ := (hmI.isOptimalSchedule_iff _).mp hmat_opt
  have hmat_col := (hmI.isFeasibleAssignment_iff _).mp hmat_feas
  dsimp only [hmI] at hmat_len hmat_col
  obtain ⟨hσ_len, hlt, hload_eq⟩ := rawAssignFromMatrix_spec I.p mat hmat_len hmat_col
  let σL := rawAssignFromMatrix psL ds mat
  have hsolve_eq : solveRawUniformPad I.toRaw pad = some σL := by
    unfold solveRawUniformPad
    rw [I.toRaw_eq]
    have hne_ps' : (List.ofFn I.p).isEmpty = false := hne_ps
    simp only [hne_ps', hne_s, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    change (match solveRawHighMultPad (ds.map fun v => (v, psL.count v), List.ofFn I.s) pad with
      | none => none | some mat => some (rawAssignFromMatrix psL ds mat)) = some σL
    rw [hjt_eq, ← hmI.toRaw_eq, hhm_some]
  refine ⟨σL, hsolve_eq, hσ_len, hlt, (I.isOptimalSchedule_iff _).mpr fun τ => ?_⟩
  let σ : Fin I.n → Fin I.m := fun j => ⟨σL.getD j.val 0, hlt j⟩
  -- Build the multiplicity matrix `y` corresponding to `τ`
  have hcount_eq_card : ∀ k : Fin ds.length,
      multHM k = (Finset.univ.filter fun j : Fin I.n => I.p j = pHM k).card := by
    intro k
    dsimp only [multHM, psL]
    have hgen : ∀ {r : ℕ} (f : Fin r → ℕ) (v : ℕ),
        (List.ofFn f).count v = (Finset.univ.filter fun j : Fin r => f j = v).card := by
      intro r; induction r with
      | zero => intro f v; simp
      | succ r ih =>
        intro f v; rw [List.ofFn_succ, List.count_cons, Fin.card_filter_univ_succ]
        by_cases h0 : f 0 = v <;> simp [h0, ih (fun j => f j.succ) v, Nat.add_comm]
    exact hgen I.p (pHM k)
  let y : Fin I.m → Fin ds.length → ℕ := fun i k =>
    (Finset.univ.filter fun j : Fin I.n => τ j = i ∧ I.p j = pHM k).card
  have hy_feas : hmI.IsFeasibleAssignment y := (hmI.isFeasibleAssignment_iff y).mpr fun k => by
    dsimp only [hmI, y]
    rw [hcount_eq_card k, ← Finset.card_biUnion]
    · congr 1; ext j; simp
    · intro i₁ _ i₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  have hy_load : ∀ i : Fin I.m, hmI.intLoad y i = I.intLoad τ i := fun i => by
    rw [hmI.intLoad_eq, I.intLoad_eq]
    dsimp only [hmI]
    let typeJ : Fin I.n → Fin ds.length := fun j =>
      ⟨ds.idxOf (I.p j), List.idxOf_lt_length_iff.mpr
        ((hds_mem _).mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
    rw [← Finset.sum_fiberwise (Finset.univ.filter fun j => τ j = i) typeJ I.p]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfilt : (Finset.univ.filter fun j => τ j = i).filter (fun j => typeJ j = k) =
        Finset.univ.filter fun j : Fin I.n => τ j = i ∧ I.p j = pHM k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, typeJ]
      refine and_congr_right fun _ => ⟨fun hidx => ?_, fun hpeq => ?_⟩
      · have hlt' := List.idxOf_lt_length_iff.mpr ((hds_mem _).mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))
        have hget : ds[ds.idxOf (I.p j)]'hlt' = I.p j := List.getElem_idxOf hlt'
        simpa [pHM, hidx] using hget.symm
      · have hlt' := List.idxOf_lt_length_iff.mpr ((hds_mem _).mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))
        exact (List.Nodup.getElem_inj_iff hds_nd).mp (by rw [List.getElem_idxOf hlt']; exact hpeq)
    rw [hfilt]
    have hconst : ∑ j ∈ Finset.univ.filter fun j : Fin I.n => τ j = i ∧ I.p j = pHM k, I.p j =
        ∑ _j ∈ Finset.univ.filter fun j : Fin I.n => τ j = i ∧ I.p j = pHM k, pHM k :=
      Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2.2
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hmk_σ_le : I.makespan σ ≤ hmI.makespan (fun i k => (mat.getD i.val []).getD k.val 0) := by
    rw [I.makespan_le_iff]
    intro i
    have hi_load : I.intLoad σ i = hmI.intLoad (fun i k => (mat.getD i.val []).getD k.val 0) i := by
      rw [I.intLoad_eq, hmI.intLoad_eq]
      exact hload_eq i
    rw [hi_load]
    exact (hmI.makespan_le_iff (fun i k => (mat.getD i.val []).getD k.val 0)).mp (le_refl _) i
  have hmk_y_le : hmI.makespan y ≤ I.makespan τ := by
    rw [hmI.makespan_le_iff]
    intro i
    dsimp only [hmI]
    rw [hy_load i]
    exact (I.makespan_le_iff τ).mp (le_refl _) i
  exact (hmk_σ_le.trans (hmat_min y hy_feas)).trans hmk_y_le

/-- Any median returned by `wmPickMedian` comes from an element of `cands`. -/
theorem wmPickMedian_mem {cands : List ((ℕ × ℕ) × ℕ)} {totalW : ℕ} {u : ℕ × ℕ}
    (h : wmPickMedian cands totalW = some u) : ∃ c ∈ cands, c.1 = u := by
  unfold wmPickMedian at h
  generalize hgood : (cands.filter fun c => _) = good at h
  cases good with
  | nil => simp at h
  | cons c rest =>
    simp only [Option.some.injEq] at h
    have hmem : c ∈ cands.filter (fun c =>
        let wLe := ((cands.filter fun c' => ratLe c'.1 c.1).map Prod.snd).sum
        let wGe := ((cands.filter fun c' => ratLe c.1 c'.1).map Prod.snd).sum
        decide (totalW ≤ 2 * wLe) && decide (totalW ≤ 2 * wGe)) := by
      rw [hgood]; exact List.mem_cons_self
    exact ⟨c, (List.mem_filter.mp hmem).1, h⟩

theorem wmPickMedian_eq_head (cands : List ((ℕ × ℕ) × ℕ)) (totalW : ℕ) :
    let good := cands.filter fun c =>
      let wLe := ((cands.filter fun c' => ratLe c'.1 c.1).map Prod.snd).sum
      let wGe := ((cands.filter fun c' => ratLe c.1 c'.1).map Prod.snd).sum
      decide (totalW ≤ 2 * wLe) && decide (totalW ≤ 2 * wGe)
    wmPickMedian cands totalW =
      if good.isEmpty then none else some (good.headD ((0, 0), 0)).1 := by
  unfold wmPickMedian
  dsimp only
  cases cands.filter (fun c => _) <;> rfl

theorem wmStep_eq_match (ps mults speeds : List ℕ) (P pad : ℕ) (st : WMState) :
    let ivs := st.1
    let best := st.2
    let m := speeds.length
    let cands : List ((ℕ × ℕ) × ℕ) :=
      ((List.range m).filter fun i =>
        let iv := ivs.getD i (0, 0)
        decide (iv.1 < iv.2)).map fun i =>
          let iv := ivs.getD i (0, 0)
          (((iv.1 + iv.2) / 2, speeds.getD i 1), iv.2 - iv.1)
    let totalW := (cands.map Prod.snd).sum
    wmStep ps mults speeds P pad st =
      match wmPickMedian cands totalW with
      | none => st
      | some u =>
        if u.2 == 0 then st
        else
          match rawCheckHMThresholdPad ps mults speeds u.1 u.2 pad with
          | some mat =>
            let ivs' := (List.range m).map fun i =>
              let iv := ivs.getD i (0, 0)
              let si := speeds.getD i 1
              (min (P + 1) iv.1, min (P + 1) (min iv.2 ((si * u.1 + u.2 - 1) / u.2)))
            let best' :=
              if u.1 * best.1.2 < best.1.1 * u.2 then ((u.1, u.2), mat) else best
            (ivs', best')
          | none =>
            let ivs' := (List.range m).map fun i =>
              let iv := ivs.getD i (0, 0)
              let si := speeds.getD i 1
              (min (P + 1) (max iv.1 ((si * u.1) / u.2 + 1)), min (P + 1) iv.2)
            (ivs', best) := by rfl

theorem solveRawHighMultPad_eq_ite (raw : RawHighMultInput) (pad : ℕ) :
    solveRawHighMultPad raw pad =
      if raw.1.isEmpty || raw.2.isEmpty then none
      else
        let ps := raw.1.map Prod.fst
        let mults := raw.1.map Prod.snd
        let P := dotNat ps mults
        let initIvs := List.replicate raw.2.length (0, P + 1)
        let initMat := (List.range raw.2.length).map fun i =>
          if i == 0 then mults else List.replicate ps.length 0
        let initSt : WMState := (initIvs, ((P, raw.2.getD 0 1), initMat))
        let finalSt := (wmStep ps mults raw.2 P pad)^[3 * (raw.2.length * (P + 1)).size] initSt
        some finalSt.2.2 := by rfl

theorem solveRawUniformPad_eq_ite (raw : RawUniformInput) (pad : ℕ) :
    solveRawUniformPad raw pad =
      if raw.1.isEmpty || raw.2.isEmpty then none
      else
        let ds := rawDistinctSizes raw.1
        let jobTypes := ds.map fun v => (v, raw.1.count v)
        match solveRawHighMultPad (jobTypes, raw.2) pad with
        | none => none
        | some mat => some (rawAssignFromMatrix raw.1 ds mat) := by rfl

end Papers.arxiv_2501_04859
