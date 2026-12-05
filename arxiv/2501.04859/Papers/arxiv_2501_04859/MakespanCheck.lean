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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dummy-Job Threshold Feasibility Reduction (`main.tex:598-611`)

This module reduces threshold feasibility for Makespan Minimization on Uniform Machines to
high-multiplicity Multiway Partitioning (`solveRawHMPartitionPad`):
given a rational threshold `num / den`, `rawCheckHMThresholdPad` caps target loads at
`T_i := min (⌊s_i * num / den⌋, P)` where `P = ∑_k n_k p_k`, adds `dummy := ∑_i T_i - P` unit-size
jobs (reusing size `1` if already present, or appending `(1, dummy)`), solves high-multiplicity
Multiway Partitioning, and strips the `dummy` unit-size jobs via `stripDummyCol`.

## Main definitions

* `Papers.arxiv_2501_04859.stripDummyCol`, `Papers.arxiv_2501_04859.rawCheckHMThresholdPad`

## Main results

* `Papers.arxiv_2501_04859.rawCheckHMThresholdPad_spec`: exact equivalence between threshold
  feasibility (`makespan ≤ num / den`) and the dummy-job Multiway Partitioning reduction.
-/

public section

namespace Papers.arxiv_2501_04859

private theorem list_getD_eq_getElem {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length)
    (d : α) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-! ### 1. Dummy-Job Threshold Feasibility Check (`main.tex:598-611`) -/

/-- Greedily subtract `dummy` units from column `colIdx` across the rows of multiplicity matrix
`mat`, returning a matrix of identical shape whose `colIdx`-column sum drops by
`min dummy (∑ row[colIdx])` while all other entries stay unchanged. -/
@[expose]
def stripDummyCol (mat : List (List ℕ)) (colIdx dummy : ℕ) : List (List ℕ) :=
  (mat.foldl (fun (acc : List (List ℕ) × ℕ) (row : List ℕ) =>
    let cur := row.getD colIdx 0
    let take := min cur acc.2
    let row' := (List.range row.length).map fun k =>
      if k == colIdx then cur - take else row.getD k 0
    (acc.1 ++ [row'], acc.2 - take)) ([], dummy)).1

/-- **Dummy-Job Reduction (`main.tex:598-611`)**: test whether a high-multiplicity instance with
distinct positive job sizes `ps`, multiplicities `mults`, and machine speeds `speeds` admits a
schedule of makespan at most `num / den`, returning a feasible multiplicity matrix if so. -/
@[expose]
def rawCheckHMThresholdPad (ps mults speeds : List ℕ) (num den pad : ℕ) :
    Option (List (List ℕ)) :=
  if ps.isEmpty || speeds.isEmpty || (den == 0) || (ps.length != mults.length) then
    none
  else
    let P := dotNat ps mults
    let Ts := speeds.map fun s => min ((s * num) / den) P
    let sumT := Ts.sum
    if sumT < P then
      none
    else
      let dummy := sumT - P
      let idx1 := ps.idxOf 1
      if idx1 < ps.length then
        let mults' := (List.range mults.length).map fun k =>
          if k == idx1 then mults.getD k 0 + dummy else mults.getD k 0
        match solveRawHMPartitionPad ps mults' Ts pad with
        | none => none
        | some mat => some (stripDummyCol mat idx1 dummy)
      else
        match solveRawHMPartitionPad (ps ++ [1]) (mults ++ [dummy]) Ts pad with
        | none => none
        | some mat => some (mat.map fun row => row.take ps.length)

private theorem stripDummyCol_spec (mat : List (List ℕ)) (d colIdx dummy : ℕ)
    (hrows : ∀ row ∈ mat, row.length = d) (hcol : colIdx < d)
    (hdummy : dummy ≤ (mat.map fun row => row.getD colIdx 0).sum) :
    let mat' := stripDummyCol mat colIdx dummy
    mat'.length = mat.length ∧
    (∀ row ∈ mat', row.length = d) ∧
    (∀ i < mat.length, ∀ k < d, k ≠ colIdx →
      (mat'.getD i []).getD k 0 = (mat.getD i []).getD k 0) ∧
    (∀ i < mat.length,
      (mat'.getD i []).getD colIdx 0 ≤ (mat.getD i []).getD colIdx 0) ∧
    (mat'.map fun row => row.getD colIdx 0).sum + dummy =
      (mat.map fun row => row.getD colIdx 0).sum := by
  let step : List (List ℕ) × ℕ → List ℕ → List (List ℕ) × ℕ := fun acc row =>
    let cur := row.getD colIdx 0
    let take := min cur acc.2
    let row' := (List.range row.length).map fun k =>
      if k == colIdx then cur - take else row.getD k 0
    (acc.1 ++ [row'], acc.2 - take)
  have hgen : ∀ (l pref : List (List ℕ)) (rem : ℕ),
      (∀ row ∈ pref, row.length = d) →
      (∀ row ∈ l, row.length = d) →
      let res := l.foldl step (pref, rem)
      res.1.length = pref.length + l.length ∧
      (∀ row ∈ res.1, row.length = d) ∧
      (∀ i < pref.length, res.1.getD i [] = pref.getD i []) ∧
      (∀ i < l.length, ∀ k < d, k ≠ colIdx →
        (res.1.getD (pref.length + i) []).getD k 0 = (l.getD i []).getD k 0) ∧
      (∀ i < l.length,
        (res.1.getD (pref.length + i) []).getD colIdx 0 ≤ (l.getD i []).getD colIdx 0) ∧
      res.2 = rem - (l.map fun row => row.getD colIdx 0).sum ∧
      ((res.1.drop pref.length).map fun row => row.getD colIdx 0).sum + (rem - res.2) =
        (l.map fun row => row.getD colIdx 0).sum := by
    intro l
    induction l with
    | nil =>
      intro pref rem hpref _
      refine ⟨by simp, hpref, fun _ _ => rfl, fun _ h => by simp at h,
        fun _ h => by simp at h, by simp, by simp⟩
    | cons row rest ih =>
      intro pref rem hpref hl
      have hrow_len : row.length = d := hl row (by simp)
      have hrest : ∀ r ∈ rest, r.length = d := fun r hr => hl r (by simp [hr])
      let cur := row.getD colIdx 0
      let take := min cur rem
      let row' := (List.range row.length).map fun k =>
        if k == colIdx then cur - take else row.getD k 0
      have hrow'_len : row'.length = d := by simp [row', hrow_len]
      have hpref' : ∀ r ∈ pref ++ [row'], r.length = d := by
        intro r hr
        rcases List.mem_append.mp hr with h1 | h2
        · exact hpref r h1
        · rw [List.mem_singleton.mp h2]; exact hrow'_len
      have hstep_eq : step (pref, rem) row = (pref ++ [row'], rem - take) := rfl
      have hfold : (row :: rest).foldl step (pref, rem) =
          rest.foldl step (pref ++ [row'], rem - take) := by
        rw [List.foldl_cons, hstep_eq]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (pref ++ [row']) (rem - take) hpref' hrest
      have hrow'_get : ∀ k < d,
          row'.getD k 0 = if k == colIdx then cur - take else row.getD k 0 := by
        intro k hk
        rw [list_getD_eq_getElem row' (by rw [hrow'_len]; exact hk) 0]
        simp [row', hrow_len, hk]
      have hrow'_col : row'.getD colIdx 0 = cur - take := by
        simpa using hrow'_get colIdx hcol
      have hdrop_split :
          ((rest.foldl step (pref ++ [row'], rem - take)).1.drop pref.length) =
            row' ::
              (rest.foldl step (pref ++ [row'], rem - take)).1.drop (pref ++ [row']).length := by
        have hlen_ge : pref.length < (rest.foldl step (pref ++ [row'], rem - take)).1.length := by
          rw [h1, List.length_append, List.length_singleton]; omega
        have hhead :
            (rest.foldl step (pref ++ [row'], rem - take)).1[pref.length]'hlen_ge = row' := by
          have hget := h3 pref.length (by simp)
          rw [list_getD_eq_getElem _ hlen_ge []] at hget
          rw [hget, list_getD_eq_getElem (pref ++ [row']) (by simp) []]
          simp
        rw [List.drop_eq_getElem_cons hlen_ge, hhead]
        simp [List.length_append]
      rw [hfold]
      refine ⟨by rw [h1, List.length_append, List.length_singleton, List.length_cons]; omega,
        h2, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [h3 i (by simp; omega)]
        rw [list_getD_eq_getElem (pref ++ [row']) (by simp; omega) [],
          list_getD_eq_getElem pref hi []]
        exact List.getElem_append_left hi
      · intro i hi k hk hkne
        cases i with
        | zero =>
          rw [Nat.add_zero, h3 pref.length (by simp)]
          rw [list_getD_eq_getElem (pref ++ [row']) (by simp) []]
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
          rw [hrow'_get k hk, beq_eq_false_iff_ne.mpr hkne]
          simp
        | succ i' =>
          have hi' : i' < rest.length := by simpa using hi
          have heq : pref.length + (i' + 1) = (pref ++ [row']).length + i' := by
            rw [List.length_append, List.length_singleton]; omega
          rw [heq, h4 i' hi' k hk hkne]
          simp
      · intro i hi
        cases i with
        | zero =>
          rw [Nat.add_zero, h3 pref.length (by simp)]
          rw [list_getD_eq_getElem (pref ++ [row']) (by simp) []]
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
          rw [hrow'_col]
          exact Nat.sub_le cur take
        | succ i' =>
          have hi' : i' < rest.length := by simpa using hi
          have heq : pref.length + (i' + 1) = (pref ++ [row']).length + i' := by
            rw [List.length_append, List.length_singleton]; omega
          rw [heq]
          exact h5 i' hi'
      · rw [h6, List.map_cons, List.sum_cons]
        dsimp only [take, cur]
        omega
      · rw [hdrop_split, List.map_cons, List.sum_cons, hrow'_col, List.map_cons, List.sum_cons]
        have hrem_le : (rest.foldl step (pref ++ [row'], rem - take)).2 ≤ rem - take := by
          rw [h6]; exact Nat.sub_le _ _
        have htake_le : take ≤ cur := Nat.min_le_left _ _
        have htake_le' : take ≤ rem := Nat.min_le_right _ _
        omega
  obtain ⟨h1, h2, _, h4, h5, h6, h7⟩ := hgen mat [] dummy (fun _ h => by simp at h) hrows
  have hres2 : (mat.foldl step ([], dummy)).2 = 0 := by rw [h6]; omega
  rw [hres2, Nat.sub_zero, List.length_nil, List.drop_zero] at h7
  exact ⟨by simpa [stripDummyCol, step] using h1, h2,
    fun i hi k hk hne => by simpa [stripDummyCol, step] using h4 i hi k hk hne,
    fun i hi => by simpa [stripDummyCol, step] using h5 i hi, h7⟩

/-- **Exact specification of the dummy-job reduction (`main.tex:598-611`)**:
Whenever `pad` satisfies the `d + 1` configuration and Multi-Choice ILP bounds for `pBound` with
`∀ k, I.p k ≤ pBound`, `rawCheckHMThresholdPad` returns a feasible schedule of makespan at most
`num / den` if and only if one exists. -/
theorem rawCheckHMThresholdPad_spec (I : HighMultInstance) {pBound pad num den : ℕ}
    (hpBound : ∀ k : Fin I.d, I.p k ≤ pBound) (hden : 0 < den)
    (hpad_cfg : (pBound ^ 4) ^ (I.d + 1) ≤ pad)
    (hpad_W : (8 * (I.d + 2) * pBound ^ 4 * (pBound ^ 4 + pBound + I.d + 2) + 1) ^ (I.d + 2) ≤ pad)
    (hpad_T : I.m + 2 * (I.d + 2) * I.m * pBound ^ 4 ≤ pad) :
    match rawCheckHMThresholdPad (List.ofFn I.p) (List.ofFn I.mult) (List.ofFn I.s)
        num den pad with
    | some mat =>
      mat.length = I.m ∧
      (∀ row ∈ mat, row.length = I.d) ∧
      I.IsFeasibleAssignment (fun i k => (mat.getD i.val []).getD k.val 0) ∧
      I.makespan (fun i k => (mat.getD i.val []).getD k.val 0) ≤ (num : ℝ) / (den : ℝ)
    | none =>
      ∀ y : Fin I.m → Fin I.d → ℕ, I.IsFeasibleAssignment y →
        (num : ℝ) / (den : ℝ) < I.makespan y := by
  let psL := List.ofFn I.p
  let multsL := List.ofFn I.mult
  let speedsL := List.ofFn I.s
  let P := I.totalProcTime
  let Tfn : Fin I.m → ℕ := fun i => min ((I.s i * num) / den) P
  let TsL := List.ofFn Tfn
  have hP_eq : dotNat psL multsL = P := by
    dsimp only [P, psL, multsL]
    rw [dotNat_ofFn, I.totalProcTime_eq]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hTs_eq : (speedsL.map fun s => min ((s * num) / den) P) = TsL := by
    refine List.ext_getElem (by simp [speedsL, TsL]) fun i h1 h2 => by simp [speedsL, TsL, Tfn]
  have hsumT_eq : TsL.sum = ∑ i : Fin I.m, Tfn i := List.sum_ofFn
  have hpBound_pos : 0 < pBound :=
    Nat.lt_of_lt_of_le (I.hp ⟨0, I.hd⟩) (hpBound ⟨0, I.hd⟩)
  have hne_p : psL.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; intro h
    have := congrArg List.length h; simp [psL] at this; have := I.hd; omega
  have hne_s : speedsL.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; intro h
    have := congrArg List.length h; simp [speedsL] at this; have := I.hm; omega
  have hden_ne : (den == 0) = false := beq_eq_false_iff_ne.mpr hden.ne'
  have hlen_eq : (psL.length != multsL.length) = false := by simp [psL, multsL]
  have hguard : (psL.isEmpty || speedsL.isEmpty || (den == 0) ||
      (psL.length != multsL.length)) = false := by
    simp [hne_p, hne_s, hden_ne, hlen_eq]
  unfold rawCheckHMThresholdPad
  dsimp only [psL, multsL, speedsL] at hguard hP_eq hTs_eq
  simp only [hguard, Bool.false_eq_true, ↓reduceIte, hP_eq, hTs_eq, hsumT_eq]
  by_cases hsum_lt : (∑ i : Fin I.m, Tfn i) < P
  · simp only [hsum_lt, ↓reduceIte]
    intro y hy
    by_contra hle
    have hle' : I.makespan y ≤ (num : ℝ) / (den : ℝ) := not_lt.mp hle
    have hcap := (I.makespan_le_div_iff y hden).mp hle'
    have hleT : ∀ i : Fin I.m, I.intLoad y i ≤ Tfn i := fun i =>
      le_min (hcap i) (I.intLoad_le_totalProcTime hy i)
    have hsum_le : P ≤ ∑ i : Fin I.m, Tfn i := by
      dsimp only [P]; rw [← I.sum_intLoad hy]; exact Finset.sum_le_sum fun i _ => hleT i
    omega
  · simp only [hsum_lt, ↓reduceIte]
    have hP_le_sumT : P ≤ ∑ i : Fin I.m, Tfn i := Nat.le_of_not_lt hsum_lt
    let dummy := (∑ i : Fin I.m, Tfn i) - P
    by_cases h1mem : (List.ofFn I.p).idxOf 1 < (List.ofFn I.p).length
    · -- Case A: size `1` is already present at index `k1`
      simp only [h1mem, ↓reduceIte]
      have hk1_lt : psL.idxOf 1 < I.d := by simpa [psL] using h1mem
      let k1 : Fin I.d := ⟨psL.idxOf 1, hk1_lt⟩
      have hp_k1 : I.p k1 = 1 := by
        have hget := List.getElem_idxOf h1mem
        rw [List.getElem_ofFn] at hget
        exact hget
      let mult' : Fin I.d → ℕ := fun k => if k = k1 then I.mult k + dummy else I.mult k
      have hmult'_eq : ((List.range (List.ofFn I.mult).length).map fun k =>
          if k == (List.ofFn I.p).idxOf 1 then (List.ofFn I.mult).getD k 0 + dummy
          else (List.ofFn I.mult).getD k 0) =
          List.ofFn mult' := by
        refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
        have hk : k < I.d := by simpa using hk2
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        rw [list_getD_eq_getElem (List.ofFn I.mult) (by simp [hk]) 0]
        simp only [List.getElem_ofFn, mult', k1, psL]
        by_cases hkeq : k = (List.ofFn I.p).idxOf 1
        · simp [hkeq]
        · have hfne : (⟨k, hk⟩ : Fin I.d) ≠ ⟨(List.ofFn I.p).idxOf 1, hk1_lt⟩ :=
            fun h => hkeq (congrArg Fin.val h)
          simp [hkeq, hfne]
      have hsum_hm : ∑ k : Fin I.d, mult' k * I.p k = ∑ i : Fin I.m, Tfn i := by
        have hsplit : ∑ k : Fin I.d, mult' k * I.p k =
            (∑ k : Fin I.d, I.mult k * I.p k) + dummy * I.p k1 := by
          have hite : ∀ k : Fin I.d,
              mult' k * I.p k = I.mult k * I.p k + if k = k1 then dummy * I.p k1 else 0 := by
            intro k; dsimp only [mult']; split_ifs with h
            · subst h; ring
            · ring
          simp_rw [hite, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsplit, hp_k1, mul_one, ← I.totalProcTime_eq]
        dsimp only [dummy, P]
        omega
      let hmP : HMPartitionInstance :=
        { d := I.d, m := I.m, p := I.p, mult := mult', T := Tfn,
          hd := I.hd, hm := I.hm, hp := I.hp, hinj := I.hinj, hsum := hsum_hm }
      have hhm_pMax : hmP.pMax ≤ pBound := by
        rw [hmP.pMax_eq]; exact Finset.sup_le fun k _ => hpBound k
      have hp4 : hmP.pMax ^ 4 ≤ pBound ^ 4 := Nat.pow_le_pow_left hhm_pMax 4
      have hspec := solveRawHMPartitionPad_spec hmP (pad := pad)
        (by
          change (hmP.pMax ^ 4) ^ I.d ≤ pad
          exact ((Nat.pow_le_pow_left hp4 _).trans
            (Nat.pow_le_pow_right (Nat.one_le_pow 4 pBound hpBound_pos) (Nat.le_succ I.d))).trans
            hpad_cfg)
        (by
          change (8 * (I.d + 1) * hmP.pMax ^ 4 *
              (hmP.pMax ^ 4 + hmP.pMax + I.d + 1) + 1) ^ (I.d + 1) ≤ pad
          have hbase : 8 * (I.d + 1) * hmP.pMax ^ 4 *
                (hmP.pMax ^ 4 + hmP.pMax + I.d + 1) + 1 ≤
              8 * (I.d + 2) * pBound ^ 4 * (pBound ^ 4 + pBound + I.d + 2) + 1 :=
            Nat.add_le_add_right
              (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.le_succ _)) hp4)
                (by omega)) 1
          exact ((Nat.pow_le_pow_left hbase _).trans
            (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))).trans hpad_W)
        (by
          change I.m + 2 * (I.d + 1) * I.m * hmP.pMax ^ 4 ≤ pad
          have hm1 : 2 * (I.d + 1) * I.m * hmP.pMax ^ 4 ≤ 2 * (I.d + 2) * I.m * pBound ^ 4 :=
            Nat.mul_le_mul
              (Nat.mul_le_mul_right I.m (Nat.mul_le_mul_left 2 (Nat.le_succ _))) hp4
          exact (Nat.add_le_add_left hm1 I.m).trans hpad_T)
      rw [hmult'_eq]
      cases hsol : solveRawHMPartitionPad psL (List.ofFn mult') TsL pad with
      | none =>
        rw [hsol] at hspec
        dsimp only
        intro y hy
        by_contra hle
        have hle' : I.makespan y ≤ (num : ℝ) / (den : ℝ) := not_lt.mp hle
        have hcap := (I.makespan_le_div_iff y hden).mp hle'
        have hleT : ∀ i : Fin I.m, I.intLoad y i ≤ Tfn i := fun i =>
          le_min (hcap i) (I.intLoad_le_totalProcTime hy i)
        let slack : Fin I.m → ℕ := fun i => Tfn i - I.intLoad y i
        have hsum_slack : ∑ i : Fin I.m, slack i = dummy := by
          have hadd : (∑ i : Fin I.m, slack i) + ∑ i : Fin I.m, I.intLoad y i =
              ∑ i : Fin I.m, Tfn i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hleT i)
          rw [I.sum_intLoad hy] at hadd
          dsimp only [dummy, P]; omega
        let x' : Fin I.m → Fin I.d → ℕ := fun i k => y i k + if k = k1 then slack i else 0
        have hx'_feas : hmP.IsFeasibleMatrix x' := (hmP.isFeasibleMatrix_iff x').mpr ⟨?_, ?_⟩
        · exact hspec x' hx'_feas
        · intro k
          dsimp only [hmP, x', mult']
          rw [Finset.sum_add_distrib, (I.isFeasibleAssignment_iff y).mp hy k]
          by_cases hkk : k = k1
          · simp [hkk, hsum_slack]
          · simp [hkk]
        · intro i
          dsimp only [hmP, x']
          rw [matLoad_eq]
          have hmul : ∀ k : Fin I.d,
              I.p k * (y i k + if k = k1 then slack i else 0) =
                I.p k * y i k + if k = k1 then I.p k1 * slack i else 0 := by
            intro k; split_ifs with h
            · subst h; ring
            · ring
          simp_rw [hmul, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            hp_k1, one_mul, ← I.intLoad_eq]
          exact Nat.add_sub_of_le (hleT i)
      | some mat =>
        rw [hsol] at hspec
        dsimp only
        obtain ⟨hmat_len, hmat_rows, hmat_feas⟩ := hspec
        obtain ⟨hmat_col, hmat_load⟩ := (hmP.isFeasibleMatrix_iff _).mp hmat_feas
        dsimp only [hmP] at hmat_len hmat_rows hmat_col hmat_load
        have hcol_sum_eq : (mat.map fun row => row.getD k1.val 0).sum = I.mult k1 + dummy := by
          have hof : (mat.map fun row => row.getD k1.val 0) =
              List.ofFn fun i : Fin I.m => (mat.getD i.val []).getD k1.val 0 := by
            refine List.ext_getElem (by simp [hmat_len]) fun i h1 h2 => ?_
            have hi : i < mat.length := by simpa using h1
            simp only [List.getElem_map, List.getElem_ofFn]
            rw [list_getD_eq_getElem mat hi []]
          rw [hof, List.sum_ofFn, hmat_col k1]
          simp [mult']
        obtain ⟨hsm_len, hsm_rows, hsm_other, hsm_col, hsm_sum⟩ :=
          stripDummyCol_spec mat I.d k1.val dummy hmat_rows k1.isLt (by omega)
        set mat' := stripDummyCol mat k1.val dummy
        have hmat'_len : mat'.length = I.m := hsm_len.trans hmat_len
        refine ⟨hmat'_len, hsm_rows, (I.isFeasibleAssignment_iff _).mpr ?_,
          (I.makespan_le_div_iff _ hden).mpr ?_⟩
        · intro k
          by_cases hkk : k = k1
          · subst hkk
            have hof : (mat'.map fun row => row.getD k1.val 0) =
                List.ofFn fun i : Fin I.m => (mat'.getD i.val []).getD k1.val 0 := by
              refine List.ext_getElem (by simp [hmat'_len]) fun i h1 h2 => ?_
              have hi : i < mat'.length := by simpa using h1
              simp only [List.getElem_map, List.getElem_ofFn]
              rw [list_getD_eq_getElem mat' hi []]
            rw [hof, List.sum_ofFn] at hsm_sum
            omega
          · have hneq : k.val ≠ k1.val := fun h => hkk (Fin.ext h)
            have hcongr : ∑ i : Fin I.m, (mat'.getD i.val []).getD k.val 0 =
                ∑ i : Fin I.m, (mat.getD i.val []).getD k.val 0 :=
              Finset.sum_congr rfl fun i _ =>
                hsm_other i.val (by omega) k.val k.isLt hneq
            rw [hcongr, hmat_col k]
            simp [mult', hkk]
        · intro i
          rw [I.intLoad_eq]
          have hle_mat : (∑ k : Fin I.d, I.p k * (mat'.getD i.val []).getD k.val 0) ≤
              ∑ k : Fin I.d, I.p k * (mat.getD i.val []).getD k.val 0 := by
            refine Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left (I.p k) ?_
            by_cases hkk : k.val = k1.val
            · rw [hkk]; exact hsm_col i.val (by omega)
            · exact (hsm_other i.val (by omega) k.val k.isLt hkk).le
          calc (∑ k : Fin I.d, I.p k * (mat'.getD i.val []).getD k.val 0)
              ≤ matLoad I.p (fun i k => (mat.getD i.val []).getD k.val 0) i := by
                rw [matLoad_eq]; exact hle_mat
            _ = Tfn i := hmat_load i
            _ ≤ (I.s i * num) / den := Nat.min_le_left _ _
    · -- Case B: size `1` is not in `psL`; append `(1, dummy)` as column `I.d`
      simp only [h1mem, ↓reduceIte]
      have h1_not_mem : ∀ k : Fin I.d, I.p k ≠ 1 := by
        intro k heq
        have hmem : 1 ∈ List.ofFn I.p := List.mem_ofFn.mpr ⟨k, heq⟩
        exact h1mem (List.idxOf_lt_length_iff.mpr hmem)
      let p' : Fin (I.d + 1) → ℕ := fun k => if h : k.val < I.d then I.p ⟨k.val, h⟩ else 1
      let mult' : Fin (I.d + 1) → ℕ := fun k => if h : k.val < I.d then I.mult ⟨k.val, h⟩ else dummy
      have hp'_ofFn : List.ofFn p' = psL ++ [1] := by
        refine List.ext_getElem (by simp [psL]) fun k hk1 hk2 => ?_
        have hk : k < I.d + 1 := by simpa using hk1
        rw [List.getElem_ofFn]
        by_cases hlt : k < I.d
        · rw [List.getElem_append_left (by simp [psL, hlt])]
          simp [p', hlt, psL]
        · have heq : k = I.d := by omega
          rw [List.getElem_append_right (by simp [psL]; omega)]
          simp [p', psL, heq]
      have hmult'_ofFn : List.ofFn mult' = multsL ++ [dummy] := by
        refine List.ext_getElem (by simp [multsL]) fun k hk1 hk2 => ?_
        have hk : k < I.d + 1 := by simpa using hk1
        rw [List.getElem_ofFn]
        by_cases hlt : k < I.d
        · rw [List.getElem_append_left (by simp [multsL, hlt])]
          simp [mult', hlt, multsL]
        · have heq : k = I.d := by omega
          rw [List.getElem_append_right (by simp [multsL]; omega)]
          simp [mult', multsL, heq]
      have hp'_pos : ∀ k : Fin (I.d + 1), 0 < p' k := fun k => by
        dsimp only [p']; split_ifs with h
        · exact I.hp ⟨k.val, h⟩
        · exact Nat.one_pos
      have hp'_inj : Function.Injective p' := by
        intro k₁ k₂ heq
        dsimp only [p'] at heq
        by_cases h1 : k₁.val < I.d <;> by_cases h2 : k₂.val < I.d <;>
          simp only [h1, h2, ↓reduceDIte] at heq
        · exact Fin.ext (congrArg (Fin.val (n := I.d)) (I.hinj heq))
        · exact absurd heq (h1_not_mem ⟨k₁.val, h1⟩)
        · exact absurd heq.symm (h1_not_mem ⟨k₂.val, h2⟩)
        · exact Fin.ext (by omega)
      have hsum_hm : ∑ k : Fin (I.d + 1), mult' k * p' k = ∑ i : Fin I.m, Tfn i := by
        rw [Fin.sum_univ_castSucc]
        have hinit : (∑ k : Fin I.d, mult' k.castSucc * p' k.castSucc) = P := by
          dsimp only [P]; rw [I.totalProcTime_eq]
          refine Finset.sum_congr rfl fun k _ => by simp [mult', p', k.isLt]
        have hlast : mult' (Fin.last I.d) * p' (Fin.last I.d) = dummy := by
          simp [mult', p']
        rw [hinit, hlast]
        dsimp only [dummy, P]; omega
      let hmP : HMPartitionInstance :=
        { d := I.d + 1, m := I.m, p := p', mult := mult', T := Tfn,
          hd := Nat.succ_pos I.d, hm := I.hm, hp := hp'_pos, hinj := hp'_inj, hsum := hsum_hm }
      have hhm_pMax : hmP.pMax ≤ pBound := by
        rw [hmP.pMax_eq]
        refine Finset.sup_le fun k _ => ?_
        dsimp only [hmP, p']
        split_ifs with h
        · exact hpBound ⟨k.val, h⟩
        · exact hpBound_pos
      have hp4 : hmP.pMax ^ 4 ≤ pBound ^ 4 := Nat.pow_le_pow_left hhm_pMax 4
      have hspec := solveRawHMPartitionPad_spec hmP (pad := pad)
        (by
          change (hmP.pMax ^ 4) ^ (I.d + 1) ≤ pad
          exact (Nat.pow_le_pow_left hp4 _).trans hpad_cfg)
        (by
          change (8 * (I.d + 1 + 1) * hmP.pMax ^ 4 *
              (hmP.pMax ^ 4 + hmP.pMax + (I.d + 1) + 1) + 1) ^ (I.d + 1 + 1) ≤ pad
          have hbase : 8 * (I.d + 1 + 1) * hmP.pMax ^ 4 *
                (hmP.pMax ^ 4 + hmP.pMax + (I.d + 1) + 1) + 1 ≤
              8 * (I.d + 2) * pBound ^ 4 * (pBound ^ 4 + pBound + I.d + 2) + 1 :=
            Nat.add_le_add_right
              (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp4) (by omega)) 1
          exact (Nat.pow_le_pow_left hbase _).trans hpad_W)
        (by
          change I.m + 2 * (I.d + 1 + 1) * I.m * hmP.pMax ^ 4 ≤ pad
          exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hp4) I.m).trans hpad_T)
      rw [← hp'_ofFn, ← hmult'_ofFn]
      cases hsol : solveRawHMPartitionPad (List.ofFn p') (List.ofFn mult') TsL pad with
      | none =>
        rw [hsol] at hspec
        dsimp only
        intro y hy
        by_contra hle
        have hle' : I.makespan y ≤ (num : ℝ) / (den : ℝ) := not_lt.mp hle
        have hcap := (I.makespan_le_div_iff y hden).mp hle'
        have hleT : ∀ i : Fin I.m, I.intLoad y i ≤ Tfn i := fun i =>
          le_min (hcap i) (I.intLoad_le_totalProcTime hy i)
        let slack : Fin I.m → ℕ := fun i => Tfn i - I.intLoad y i
        have hsum_slack : ∑ i : Fin I.m, slack i = dummy := by
          have hadd : (∑ i : Fin I.m, slack i) + ∑ i : Fin I.m, I.intLoad y i =
              ∑ i : Fin I.m, Tfn i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hleT i)
          rw [I.sum_intLoad hy] at hadd
          dsimp only [dummy, P]; omega
        let x' : Fin I.m → Fin (I.d + 1) → ℕ := fun i k =>
          if h : k.val < I.d then y i ⟨k.val, h⟩ else slack i
        have hx'_feas : hmP.IsFeasibleMatrix x' := (hmP.isFeasibleMatrix_iff x').mpr ⟨?_, ?_⟩
        · exact hspec x' hx'_feas
        · intro k
          dsimp only [hmP, x', mult']
          split_ifs with h
          · exact (I.isFeasibleAssignment_iff y).mp hy ⟨k.val, h⟩
          · exact hsum_slack
        · intro i
          dsimp only [hmP]
          rw [matLoad_eq, Fin.sum_univ_castSucc]
          have hinit : (∑ k : Fin I.d, p' k.castSucc * x' i k.castSucc) = I.intLoad y i := by
            rw [I.intLoad_eq]
            exact Finset.sum_congr rfl fun k _ => by simp [p', x', k.isLt]
          have hlast : p' (Fin.last I.d) * x' i (Fin.last I.d) = slack i := by
            simp [p', x']
          rw [hinit, hlast]
          exact Nat.add_sub_of_le (hleT i)
      | some mat =>
        rw [hsol] at hspec
        dsimp only
        obtain ⟨hmat_len, hmat_rows, hmat_feas⟩ := hspec
        obtain ⟨hmat_col, hmat_load⟩ := (hmP.isFeasibleMatrix_iff _).mp hmat_feas
        dsimp only [hmP] at hmat_len hmat_rows hmat_col hmat_load
        have hget_take : ∀ (i : Fin I.m) (k : Fin I.d),
            ((mat.map fun row => row.take (List.ofFn I.p).length).getD i.val []).getD k.val 0 =
              (mat.getD i.val []).getD k.val 0 := by
          intro i k
          have hi_lt : i.val < mat.length := by omega
          rw [list_getD_eq_getElem _ (by simp [hi_lt]) [],
            list_getD_eq_getElem mat hi_lt []]
          simp only [List.getElem_map]
          have hrow_len : mat[i.val].length = I.d + 1 := hmat_rows _ (List.getElem_mem hi_lt)
          rw [list_getD_eq_getElem _ (by simp [hrow_len, k.isLt]) 0,
            list_getD_eq_getElem _ (by omega) 0, List.getElem_take]
        refine ⟨by simp [hmat_len], ?_, (I.isFeasibleAssignment_iff _).mpr ?_,
          (I.makespan_le_div_iff _ hden).mpr ?_⟩
        · intro row hrow
          rcases List.mem_map.mp hrow with ⟨r, hr, rfl⟩
          have hrlen := hmat_rows r hr
          simp [hrlen]
        · intro k
          simp_rw [hget_take _ k]
          simpa [mult', k.isLt] using hmat_col k.castSucc
        · intro i
          rw [I.intLoad_eq]
          simp_rw [hget_take i]
          have hload_i := hmat_load i
          rw [matLoad_eq, Fin.sum_univ_castSucc] at hload_i
          have hinit : (∑ k : Fin I.d, p' k.castSucc *
              (mat.getD i.val []).getD k.castSucc.val 0) =
              ∑ k : Fin I.d, I.p k * (mat.getD i.val []).getD k.val 0 :=
            Finset.sum_congr rfl fun k _ => by simp [p', k.isLt]
          rw [hinit] at hload_i
          have hle_T : (∑ k : Fin I.d, I.p k * (mat.getD i.val []).getD k.val 0) ≤ Tfn i := by
            omega
          exact hle_T.trans (Nat.min_le_left _ _)

theorem stripDummyCol_eq_foldl (mat : List (List ℕ)) (colIdx dummy : ℕ) :
    stripDummyCol mat colIdx dummy =
      (mat.foldl (fun (acc : List (List ℕ) × ℕ) (row : List ℕ) =>
        let cur := row.getD colIdx 0
        let take := min cur acc.2
        let row' := (List.range row.length).map fun k =>
          if k == colIdx then cur - take else row.getD k 0
        (acc.1 ++ [row'], acc.2 - take)) ([], dummy)).1 := by rfl

theorem rawCheckHMThresholdPad_eq_ite (ps mults speeds : List ℕ) (num den pad : ℕ) :
    rawCheckHMThresholdPad ps mults speeds num den pad =
      if ps.isEmpty || speeds.isEmpty || (den == 0) || (ps.length != mults.length) then none
      else
        let P := dotNat ps mults
        let Ts := speeds.map fun s => min ((s * num) / den) P
        let sumT := Ts.sum
        if sumT < P then none
        else
          let dummy := sumT - P
          let idx1 := ps.idxOf 1
          if idx1 < ps.length then
            let mults' := (List.range mults.length).map fun k =>
              if k == idx1 then mults.getD k 0 + dummy else mults.getD k 0
            match solveRawHMPartitionPad ps mults' Ts pad with
            | none => none
            | some mat => some (stripDummyCol mat idx1 dummy)
          else
            match solveRawHMPartitionPad (ps ++ [1]) (mults ++ [dummy]) Ts pad with
            | none => none
            | some mat => some (mat.map fun row => row.take ps.length) := by rfl

end Papers.arxiv_2501_04859
