module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Auvray, Julien David, Richard
   Groult, Thierry Lecroq, "Cartesian Forest Matching", arXiv:2506.02704,
   https://arxiv.org/abs/2506.02704. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.GroupWithZero.Nat
public import Papers.arxiv_2506_02704.SkippedNumber

import Mathlib.Tactic.Ring

/-!
# Exact Cartesian Forest Matching and Algorithm 1 (`arXiv:2506.02704`, §3)

Formalizes the worked example (`main.tex:396-399`), incremental Parent-Distance window
updates (`updateParentDistance`), Algorithm 1 (`algo:meta`, `main.tex:402-420`), Proposition
(`main.tex:423-440`), and `O(mn)` worst-case time / `O(m)` space complexity via `TimeM`.
-/

public section

namespace Papers.arxiv_2506_02704

open Cslib.Algorithms.Lean

/-! ### Worked Example (`main.tex:396-399`) and Algorithm 1 (`algo:meta`, `main.tex:402-440`) -/

private def evalLastBefore (x : List ℕ) (pred : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if hk : k < x.length then
      if pred x[k] then k + 1 else evalLastBefore x pred k
    else evalLastBefore x pred k

private theorem evalLastBefore_le_iff (x : List ℕ) (pred : ℕ → Bool) (k m : ℕ) :
    evalLastBefore x pred k ≤ m ↔
      ∀ j : Fin x.length, j.val < k → pred x[j] = true → j.val + 1 ≤ m := by
  induction k with
  | zero =>
    simp [evalLastBefore]
  | succ k ih =>
    unfold evalLastBefore
    by_cases hk : k < x.length
    · simp only [hk, ↓reduceDIte]
      by_cases hp : pred x[k] = true
      · simp only [hp, ↓reduceIte]
        constructor
        · intro hkm j hj _
          omega
        · intro hall
          exact hall ⟨k, hk⟩ (Nat.lt_succ_self k) hp
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, ih]
        constructor
        · intro hall j hj hpj
          have hjk : j.val < k := by
            by_contra hge
            have hjeq : j.val = k := by omega
            have : x[j] = x[k] := by simp [hjeq]
            rw [this] at hpj
            exact hp hpj
          exact hall j hjk hpj
        · intro hall j hj hpj
          exact hall j (by omega) hpj
    · simp only [hk, ↓reduceDIte, ih]
      constructor
      · intro hall j hj hpj
        exact hall j (by omega) hpj
      · intro hall j hj hpj
        exact hall j (by omega) hpj

private def evalPD (x : List ℕ) : List ℤ :=
  List.ofFn fun h : Fin x.length =>
    let sm := evalLastBefore x (fun v => decide (v < x[h])) h.val
    let eq := evalLastBefore x (fun v => decide (v = x[h])) h.val
    if sm > eq then ((h.val + 1 : ℕ) : ℤ) - (sm : ℤ)
    else if sm < eq then -(((h.val + 1 : ℕ) : ℤ) - (eq : ℤ))
    else 0

private theorem evalPD_eq_parentDistance (x : List ℕ) : evalPD x = parentDistance x := by
  refine List.ext_getElem (by simp [evalPD]) ?_
  intro i hi1 hi2
  have hi : i < x.length := by simpa using hi2
  let hi' : Fin x.length := ⟨i, hi⟩
  simp only [evalPD, List.getElem_ofFn, parentDistance_getElem, parentDistanceAt_eq]
  have hsm : evalLastBefore x (fun v => decide (v < x[hi'])) i = smallIdx x hi' := by
    refine le_antisymm ?_ ?_
    · rw [evalLastBefore_le_iff]
      intro j hj hlt
      exact le_smallIdx (x := x) (h := hi') (j := j) hj (of_decide_eq_true hlt)
    · rw [smallIdx_le_iff]
      intro j hj hlt
      have hle := (evalLastBefore_le_iff x (fun v => decide (v < x[hi'])) i _).mp (le_refl _)
      exact hle j hj (decide_eq_true hlt)
  have heq : evalLastBefore x (fun v => decide (v = x[hi'])) i = equalIdx x hi' := by
    refine le_antisymm ?_ ?_
    · rw [evalLastBefore_le_iff]
      intro j hj hveq
      exact le_equalIdx (x := x) (h := hi') (j := j) hj (of_decide_eq_true hveq)
    · rw [equalIdx_le_iff]
      intro j hj hveq
      have hle := (evalLastBefore_le_iff x (fun v => decide (v = x[hi'])) i _).mp (le_refl _)
      exact hle j hj (decide_eq_true hveq)
  change (if evalLastBefore x (fun v => decide (v < x[hi'])) i >
        evalLastBefore x (fun v => decide (v = x[hi'])) i then
      ((i + 1 : ℕ) : ℤ) - (evalLastBefore x (fun v => decide (v < x[hi'])) i : ℤ)
    else if evalLastBefore x (fun v => decide (v < x[hi'])) i <
        evalLastBefore x (fun v => decide (v = x[hi'])) i then
      -(((i + 1 : ℕ) : ℤ) - (evalLastBefore x (fun v => decide (v = x[hi'])) i : ℤ))
    else 0) = _
  rw [hsm, heq]

private def evalFactor (x : List ℕ) (i m : ℕ) : List ℕ :=
  (x.drop i).take m

private theorem evalFactor_eq_factor (x : List ℕ) (i m : ℕ) (h : i + m ≤ x.length) :
    evalFactor x i m = factor x i m := by
  refine List.ext_getElem (by
    rw [factor_length h]; simp only [evalFactor, List.length_take, List.length_drop]; omega) ?_
  intro k hk1 hk2
  rw [factor_getElem]
  simp [evalFactor]

/-- Exact verification of the worked example (`main.tex:396-399`): for
`t = (5, 7, 3, 6, 3, 7, 2, 8, 2, 4, 3, 3)` and `p = (2, 3, 1, 4, 1, 5)`, the exact 1-based
matching positions are `[1, 5]` (two occurrences). -/
theorem example_cfm_matches :
    let t : List ℕ := [5, 7, 3, 6, 3, 7, 2, 8, 2, 4, 3, 3]
    let p : List ℕ := [2, 3, 1, 4, 1, 5]
    cfmOccurrences p t = [1, 5] ∧ cfmCount p t = 2 := by
  intro t p
  have h1 : cfmOccurrences p t =
      (List.range 7).filterMap fun j =>
        if evalPD (evalFactor t j 6) = evalPD p then some (j + 1) else none := by
    have hle : p.length ≤ t.length := by decide
    rw [cfmOccurrences_of_le hle]
    have hlen : t.length - p.length + 1 = 7 := by decide
    rw [hlen]
    refine List.filterMap_congr fun j hj => ?_
    have hjlt : j < 7 := List.mem_range.mp hj
    have hfac : evalFactor t j 6 = factor t j p.length :=
      evalFactor_eq_factor t j 6 (by simp [t]; omega)
    have hiff : (cartesianForest (factor t j p.length) = cartesianForest p) ↔
        (evalPD (evalFactor t j 6) = evalPD p) := by
      rw [hfac, evalPD_eq_parentDistance, evalPD_eq_parentDistance]
      exact (parentDistance_eq_iff _ _).symm
    simp only [hiff]
  have hcomp :
      ((List.range 7).filterMap fun j =>
        if evalPD (evalFactor t j 6) = evalPD p then some (j + 1) else none) =
      [1, 5] := by
    decide
  rw [cfmCount_eq_length, h1, hcomp]
  exact ⟨rfl, rfl⟩

/-- Incremental left-drop update of a Parent-Distance table: removing the first element of
`a :: w` turns every entry `PD[k]` with `|PD[k]| = k` (referencing position 1) into `0`,
leaving all other entries unchanged. -/
def dropFirstPD (pd : List ℤ) : List ℤ :=
  (pd.drop 1).zipIdx.map fun ⟨v, idx⟩ =>
    if v.natAbs = idx + 1 then 0 else v

/-- Computing the final Parent-Distance entry when appending `b` to `w`. -/
def appendLastPD {α : Type*} [LinearOrder α] (w : List α) (b : α) : ℤ :=
  let m := w.length
  let sm := (Finset.univ.filter fun j : Fin m => w[j] < b).sup (fun j => j.val + 1)
  let eq := (Finset.univ.filter fun j : Fin m => w[j] = b).sup (fun j => j.val + 1)
  if sm > eq then ((m + 1 : ℕ) : ℤ) - (sm : ℤ)
  else if sm < eq then -(((m + 1 : ℕ) : ℤ) - (eq : ℤ))
  else 0

/-- Incremental O(m) sliding-window update of `PD` from `a :: w` to `w ++ [b]`
(Algorithm 1 line 7, `main.tex:417`). -/
def updateParentDistance {α : Type*} [LinearOrder α] (pd : List ℤ) (w : List α) (b : α) :
    List ℤ :=
  dropFirstPD pd ++ [appendLastPD w b]

/-- Correctness of `dropFirstPD`: `dropFirstPD (parentDistance (a :: w)) = parentDistance w`. -/
theorem dropFirstPD_parentDistance {α : Type*} [LinearOrder α] (a : α) (w : List α) :
    dropFirstPD (parentDistance (a :: w)) = parentDistance w := by
  refine List.ext_getElem (by simp [dropFirstPD]) ?_
  intro i hi1 hi2
  have hi : i < w.length := by simpa using hi2
  simp only [dropFirstPD, List.getElem_map, List.getElem_zipIdx, List.getElem_drop, zero_add,
    Nat.one_add, parentDistance_getElem]
  set h : Fin (a :: w).length := ⟨i + 1, by simp; omega⟩
  set hw : Fin w.length := ⟨i, hi⟩
  have hsm_cases :
      (smallIdx w hw = 0 → smallIdx (a :: w) h = if a < w[hw] then 1 else 0) ∧
      (smallIdx w hw ≠ 0 → smallIdx (a :: w) h = smallIdx w hw + 1) := by
    refine ⟨?_, ?_⟩
    · intro h0
      split_ifs with haw
      · refine le_antisymm ?_ (le_smallIdx (j := ⟨0, by simp⟩) (by change 0 < i + 1; omega)
          (by simpa [h, hw] using haw))
        rw [smallIdx_le_iff]
        intro j hj hlt
        cases jval : j.val with
        | zero => omega
        | succ k =>
          have hk : k < i := by change j.val < i + 1 at hj; omega
          have hlt' : w[k]'(by omega) < w[hw] := by
            have : (a :: w)[j] = w[k]'(by omega) := by simp [jval]
            simpa [this, h, hw] using hlt
          have := le_smallIdx (j := ⟨k, by omega⟩) (h := hw) hk hlt'
          omega
      · refine Nat.eq_zero_of_le_zero ((smallIdx_le_iff _ _ 0).mpr fun j hj hlt => ?_)
        cases jval : j.val with
        | zero =>
          have : (a :: w)[j] = a := by simp [jval]
          exact absurd (by simpa [this, h, hw] using hlt) haw
        | succ k =>
          have hk : k < i := by change j.val < i + 1 at hj; omega
          have hlt' : w[k]'(by omega) < w[hw] := by
            have : (a :: w)[j] = w[k]'(by omega) := by simp [jval]
            simpa [this, h, hw] using hlt
          have := le_smallIdx (j := ⟨k, by omega⟩) (h := hw) hk hlt'
          omega
    · intro hne
      cases hs : smallIdx w hw with
      | zero => exact absurd hs hne
      | succ k =>
        obtain ⟨hk', hki, hkw, _⟩ := spec_of_smallIdx_eq_succ hs
        have hki' : k < i := hki
        refine le_antisymm ?_ (le_smallIdx (j := ⟨k + 1, by simp; omega⟩)
          (by change k + 1 < i + 1; omega) (by simpa [h, hw] using hkw))
        rw [smallIdx_le_iff]
        intro j hj hlt
        cases jval : j.val with
        | zero => omega
        | succ m =>
          have hm : m < i := by change j.val < i + 1 at hj; omega
          have hlt' : w[m]'(by omega) < w[hw] := by
            have : (a :: w)[j] = w[m]'(by omega) := by simp [jval]
            simpa [this, h, hw] using hlt
          have hle := le_smallIdx (j := ⟨m, by omega⟩) (h := hw) hm hlt'
          rw [hs] at hle
          change m + 1 ≤ k + 1 at hle
          omega
  have heq_cases :
      (equalIdx w hw = 0 → equalIdx (a :: w) h = if a = w[hw] then 1 else 0) ∧
      (equalIdx w hw ≠ 0 → equalIdx (a :: w) h = equalIdx w hw + 1) := by
    refine ⟨?_, ?_⟩
    · intro h0
      split_ifs with haw
      · refine le_antisymm ?_ (le_equalIdx (j := ⟨0, by simp⟩) (by change 0 < i + 1; omega)
          (by simpa [h, hw] using haw))
        rw [equalIdx_le_iff]
        intro j hj hveq
        cases jval : j.val with
        | zero => omega
        | succ k =>
          have hk : k < i := by change j.val < i + 1 at hj; omega
          have hveq' : w[k]'(by omega) = w[hw] := by
            have : (a :: w)[j] = w[k]'(by omega) := by simp [jval]
            simpa [this, h, hw] using hveq
          have := le_equalIdx (j := ⟨k, by omega⟩) (h := hw) hk hveq'
          omega
      · refine Nat.eq_zero_of_le_zero ((equalIdx_le_iff _ _ 0).mpr fun j hj hveq => ?_)
        cases jval : j.val with
        | zero =>
          have : (a :: w)[j] = a := by simp [jval]
          exact absurd (by simpa [this, h, hw] using hveq) haw
        | succ k =>
          have hk : k < i := by change j.val < i + 1 at hj; omega
          have hveq' : w[k]'(by omega) = w[hw] := by
            have : (a :: w)[j] = w[k]'(by omega) := by simp [jval]
            simpa [this, h, hw] using hveq
          have := le_equalIdx (j := ⟨k, by omega⟩) (h := hw) hk hveq'
          omega
    · intro hne
      cases hs : equalIdx w hw with
      | zero => exact absurd hs hne
      | succ k =>
        obtain ⟨hk', hki, hkw, _⟩ := spec_of_equalIdx_eq_succ hs
        have hki' : k < i := hki
        refine le_antisymm ?_ (le_equalIdx (j := ⟨k + 1, by simp; omega⟩)
          (by change k + 1 < i + 1; omega) (by simpa [h, hw] using hkw))
        rw [equalIdx_le_iff]
        intro j hj hveq
        cases jval : j.val with
        | zero => omega
        | succ m =>
          have hm : m < i := by change j.val < i + 1 at hj; omega
          have hveq' : w[m]'(by omega) = w[hw] := by
            have : (a :: w)[j] = w[m]'(by omega) := by simp [jval]
            simpa [this, h, hw] using hveq
          have hle := le_equalIdx (j := ⟨m, by omega⟩) (h := hw) hm hveq'
          rw [hs] at hle
          change m + 1 ≤ k + 1 at hle
          omega
  have hsm_le := smallIdx_le w hw
  have heq_le := equalIdx_le w hw
  by_cases hzero : smallIdx w hw = 0 ∧ equalIdx w hw = 0
  · have hpdw : parentDistanceAt w hw = 0 := by rw [parentDistanceAt_eq, hzero.1, hzero.2]; simp
    rw [hpdw]
    have hsm1 : smallIdx (a :: w) h = if a < w[i] then 1 else 0 := hsm_cases.1 hzero.1
    have heq1 : equalIdx (a :: w) h = if a = w[i] then 1 else 0 := heq_cases.1 hzero.2
    have hhv : h.val = i + 1 := rfl
    have hpd_val : parentDistanceAt (a :: w) h =
        if a < w[i] then ((i + 1 : ℕ) : ℤ)
        else if a = w[i] then -((i + 1 : ℕ) : ℤ)
        else 0 := by
      rw [parentDistanceAt_eq, hsm1, heq1, hhv]
      rcases lt_trichotomy a w[i] with hlt | heq' | hgt
      · have hne' : a ≠ w[i] := ne_of_lt hlt
        simp only [hlt, hne', ↓reduceIte, gt_iff_lt, Nat.zero_lt_one]
        omega
      · simp only [heq', ↓reduceIte, gt_iff_lt, lt_self_iff_false, Nat.zero_lt_one]
        omega
      · have hnotlt : ¬(a < w[i]) := not_lt.mpr (le_of_lt hgt)
        have hne' : a ≠ w[i] := ne_of_gt hgt
        simp only [hnotlt, hne', ↓reduceIte, gt_iff_lt, lt_self_iff_false]
    rw [hpd_val]
    by_cases hlt : a < w[i]
    · simp only [hlt, ↓reduceIte, Int.natAbs_natCast]
    · by_cases heq' : a = w[i]
      · simp only [heq', lt_self_iff_false, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
      · simp only [hlt, heq', ↓reduceIte, Int.natAbs_zero, show (0 : ℕ) ≠ i + 1 by omega]
  · have hpd_eq : parentDistanceAt (a :: w) h = parentDistanceAt w hw := by
      rw [parentDistanceAt_eq, parentDistanceAt_eq]
      by_cases hs0 : smallIdx w hw = 0
      · have he0 : equalIdx w hw ≠ 0 := fun h' => hzero ⟨hs0, h'⟩
        have hsm1 := hsm_cases.1 hs0
        have heq1 := heq_cases.2 he0
        have hlt1 : smallIdx (a :: w) h < equalIdx (a :: w) h := by
          rw [hsm1, heq1]; split_ifs <;> omega
        have hlt2 : smallIdx w hw < equalIdx w hw := by omega
        simp only [show ¬(smallIdx (a :: w) h > equalIdx (a :: w) h) by omega, hlt1,
          show ¬(smallIdx w hw > equalIdx w hw) by omega, hlt2, ↓reduceIte]
        change -(((i + 1 + 1 : ℕ) : ℤ) - (equalIdx (a :: w) h : ℤ)) =
          -(((i + 1 : ℕ) : ℤ) - (equalIdx w hw : ℤ))
        rw [heq1]; omega
      · have hsm1 := hsm_cases.2 hs0
        by_cases he0 : equalIdx w hw = 0
        · have heq1 := heq_cases.1 he0
          have hgt1 : smallIdx (a :: w) h > equalIdx (a :: w) h := by
            rw [hsm1, heq1]; split_ifs <;> omega
          have hgt2 : smallIdx w hw > equalIdx w hw := by omega
          simp only [hgt1, hgt2, ↓reduceIte]
          change ((i + 1 + 1 : ℕ) : ℤ) - (smallIdx (a :: w) h : ℤ) =
            ((i + 1 : ℕ) : ℤ) - (smallIdx w hw : ℤ)
          rw [hsm1]; omega
        · have heq1 := heq_cases.2 he0
          have hne_se : smallIdx w hw ≠ equalIdx w hw := fun h' =>
            hzero ((smallIdx_eq_equalIdx_iff w hw).mp h')
          by_cases hgt : smallIdx w hw > equalIdx w hw
          · have hgt1 : smallIdx (a :: w) h > equalIdx (a :: w) h := by omega
            simp only [hgt1, hgt, ↓reduceIte]
            change ((i + 1 + 1 : ℕ) : ℤ) - (smallIdx (a :: w) h : ℤ) =
              ((i + 1 : ℕ) : ℤ) - (smallIdx w hw : ℤ)
            rw [hsm1]; omega
          · have hlt : smallIdx w hw < equalIdx w hw := by omega
            have hlt1 : smallIdx (a :: w) h < equalIdx (a :: w) h := by omega
            simp only [show ¬(smallIdx (a :: w) h > equalIdx (a :: w) h) by omega, hlt1,
              hgt, hlt, ↓reduceIte]
            change -(((i + 1 + 1 : ℕ) : ℤ) - (equalIdx (a :: w) h : ℤ)) =
              -(((i + 1 : ℕ) : ℤ) - (equalIdx w hw : ℤ))
            rw [heq1]; omega
    have hnatAbs_ne : (parentDistanceAt w hw).natAbs ≠ i + 1 := by
      rw [parentDistanceAt_eq]
      have hsm_le' : smallIdx w hw ≤ i := hsm_le
      have heq_le' : equalIdx w hw ≤ i := heq_le
      have hhwv : hw.val = i := rfl
      rw [hhwv]
      split_ifs with h1 h2 <;> omega
    rw [hpd_eq]
    simp only [hnatAbs_ne, ↓reduceIte]

/-- Correctness of `updateParentDistance`: updating `PD(a :: w)` with `b` yields
`PD(w ++ [b])`. -/
theorem updateParentDistance_eq {α : Type*} [LinearOrder α] (a : α) (w : List α) (b : α) :
    updateParentDistance (parentDistance (a :: w)) w b = parentDistance (w ++ [b]) := by
  rw [updateParentDistance, dropFirstPD_parentDistance]
  refine List.ext_getElem (by simp) ?_
  intro i hi1 hi2
  by_cases hlt : i < w.length
  · rw [List.getElem_append_left (by simpa using hlt), parentDistance_getElem,
      parentDistance_getElem]
    exact (parentDistanceAt_append_left w [b] ⟨i, hlt⟩).symm
  · have hi_eq : i = w.length := by simp at hi2; omega
    subst hi_eq
    rw [List.getElem_append_right (by simp), parentDistance_getElem]
    simp only [length_parentDistance, Nat.sub_self, List.getElem_singleton]
    have hsm : smallIdx (w ++ [b]) ⟨w.length, by simp⟩ =
        (Finset.univ.filter fun j : Fin w.length => w[j] < b).sup (fun j => j.val + 1) := by
      refine le_antisymm ?_ ?_
      · rw [smallIdx_le_iff]
        intro j hj hlt'
        have hjw : j.val < w.length := hj
        have hltw : w[j.val] < b := by
          simpa [List.getElem_append_left hjw, List.getElem_append_right] using hlt'
        exact Finset.le_sup (f := fun k : Fin w.length => k.val + 1)
          (Finset.mem_filter.mpr
            ⟨Finset.mem_univ (⟨j.val, hjw⟩ : Fin w.length), by simpa using hltw⟩)
      · rw [Finset.sup_le_iff]
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact le_smallIdx (x := w ++ [b]) (h := ⟨w.length, by simp⟩)
          (j := ⟨j.val, by simp; omega⟩) (by change j.val < w.length; exact j.isLt)
          (by simpa [List.getElem_append_left j.isLt, List.getElem_append_right] using hj)
    have heq : equalIdx (w ++ [b]) ⟨w.length, by simp⟩ =
        (Finset.univ.filter fun j : Fin w.length => w[j] = b).sup (fun j => j.val + 1) := by
      refine le_antisymm ?_ ?_
      · rw [equalIdx_le_iff]
        intro j hj hveq'
        have hjw : j.val < w.length := hj
        have hveqw : w[j.val] = b := by
          simpa [List.getElem_append_left hjw, List.getElem_append_right] using hveq'
        exact Finset.le_sup (f := fun k : Fin w.length => k.val + 1)
          (Finset.mem_filter.mpr
            ⟨Finset.mem_univ (⟨j.val, hjw⟩ : Fin w.length), by simpa using hveqw⟩)
      · rw [Finset.sup_le_iff]
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact le_equalIdx (x := w ++ [b]) (h := ⟨w.length, by simp⟩)
          (j := ⟨j.val, by simp; omega⟩) (by change j.val < w.length; exact j.isLt)
          (by simpa [List.getElem_append_left j.isLt, List.getElem_append_right] using hj)
    rw [parentDistanceAt_eq, appendLastPD, hsm, heq]

/-- Algorithm 1 (`algo:meta`, `main.tex:402-420`), parameterized by a linear representation
`ln` (`parentDistance` or `skippedNumber`), returning the list of 1-based matching positions
and the occurrence count `occ`. -/
def metaAlgorithmPositions {α β : Type*}
    (lnA : List α → List ℤ) (lnB : List β → List ℤ)
    (p : List α) (t : List β) : List ℕ :=
  if p.length ≤ t.length then
    let lnp := lnA p
    (List.range (t.length - p.length + 1)).filterMap fun j =>
      if lnp = lnB (factor t j p.length) then some (j + 1) else none
  else []

/-- Occurrence-count version of Algorithm 1 (`algo:meta`, `main.tex:402-420`). -/
def metaAlgorithm {α β : Type*}
    (lnA : List α → List ℤ) (lnB : List β → List ℤ)
    (p : List α) (t : List β) : ℕ :=
  (metaAlgorithmPositions lnA lnB p t).length

/-- Explicit `filterMap` characterization of `metaAlgorithmPositions` when `p.length ≤ t.length`. -/
theorem metaAlgorithmPositions_of_le {α β : Type*}
    (lnA : List α → List ℤ) (lnB : List β → List ℤ)
    {p : List α} {t : List β} (hle : p.length ≤ t.length) :
    metaAlgorithmPositions lnA lnB p t =
      (List.range (t.length - p.length + 1)).filterMap fun j =>
        if lnA p = lnB (factor t j p.length) then some (j + 1) else none := by
  simp only [metaAlgorithmPositions, hle, ↓reduceIte]

/-- `metaAlgorithmPositions` is empty when `t.length < p.length`. -/
theorem metaAlgorithmPositions_of_gt {α β : Type*}
    (lnA : List α → List ℤ) (lnB : List β → List ℤ)
    {p : List α} {t : List β} (hgt : t.length < p.length) :
    metaAlgorithmPositions lnA lnB p t = [] := by
  have hnot : ¬p.length ≤ t.length := by omega
  simp only [metaAlgorithmPositions, hnot, ↓reduceIte]

/-- `metaAlgorithm` equals `(metaAlgorithmPositions ...).length`. -/
theorem metaAlgorithm_eq_length {α β : Type*}
    (lnA : List α → List ℤ) (lnB : List β → List ℤ) (p : List α) (t : List β) :
    metaAlgorithm lnA lnB p t = (metaAlgorithmPositions lnA lnB p t).length := by rfl

/-- **Proposition** (`main.tex:423-440`) for the Parent-Distance representation: Algorithm 1
using `PD` solves the CFM problem (exact positions and exact occurrence count). -/
theorem proposition_metaAlgorithm_pd {α β : Type*} [LinearOrder α] [LinearOrder β]
    (p : List α) (t : List β) :
    metaAlgorithmPositions parentDistance parentDistance p t = cfmOccurrences p t ∧
      metaAlgorithm parentDistance parentDistance p t = cfmCount p t := by
  have hpos : metaAlgorithmPositions parentDistance parentDistance p t = cfmOccurrences p t := by
    by_cases hle : p.length ≤ t.length
    · rw [metaAlgorithmPositions_of_le _ _ hle, cfmOccurrences_of_le hle]
      refine List.filterMap_congr fun j _ => ?_
      have hiff : (parentDistance p = parentDistance (factor t j p.length)) ↔
          (cartesianForest (factor t j p.length) = cartesianForest p) := by
        rw [parentDistance_eq_iff, eq_comm]
      simp [hiff]
    · have hgt : t.length < p.length := by omega
      rw [metaAlgorithmPositions_of_gt _ _ hgt, cfmOccurrences_of_gt hgt]
  exact ⟨hpos, by rw [metaAlgorithm_eq_length, cfmCount_eq_length, hpos]⟩

/-- **Proposition** (`main.tex:423-440`) for the Skipped-Number representation: Algorithm 1
using `SN` solves the CFM problem (exact positions and exact occurrence count). -/
theorem proposition_metaAlgorithm_sn {α β : Type*} [LinearOrder α] [LinearOrder β]
    (p : List α) (t : List β) :
    metaAlgorithmPositions skippedNumber skippedNumber p t = cfmOccurrences p t ∧
      metaAlgorithm skippedNumber skippedNumber p t = cfmCount p t := by
  have hpos : metaAlgorithmPositions skippedNumber skippedNumber p t = cfmOccurrences p t := by
    by_cases hle : p.length ≤ t.length
    · rw [metaAlgorithmPositions_of_le _ _ hle, cfmOccurrences_of_le hle]
      refine List.filterMap_congr fun j _ => ?_
      have hiff : (skippedNumber p = skippedNumber (factor t j p.length)) ↔
          (cartesianForest (factor t j p.length) = cartesianForest p) := by
        rw [skippedNumber_eq_iff, eq_comm]
      simp [hiff]
    · have hgt : t.length < p.length := by omega
      rw [metaAlgorithmPositions_of_gt _ _ hgt, cfmOccurrences_of_gt hgt]
  exact ⟨hpos, by rw [metaAlgorithm_eq_length, cfmCount_eq_length, hpos]⟩

/-- Incremental `TimeM`-instrumented loop for Algorithm 1 using `updateParentDistance`,
tracking `O(m)` comparison + update cost per window and `O(m)` working table size
(`main.tex:436-437`). -/
def metaAlgorithmPDLoop {α : Type*} [LinearOrder α] (m : ℕ) (pdp : List ℤ) (t : List α) :
    (j steps : ℕ) → List ℤ → TimeM ℕ ℕ
  | _, 0, _ => pure 0
  | j, steps + 1, pdx => do
    TimeM.tick (m + 1)
    let hit := if pdp = pdx then 1 else 0
    let pdNext :=
      if hj : 1 ≤ m ∧ j + m < t.length then
        updateParentDistance pdx (factor t (j + 1) (m - 1)) t[j + m]
      else pdx
    TimeM.tick (2 * m + 1)
    let rest ← metaAlgorithmPDLoop m pdp t (j + 1) steps pdNext
    pure (hit + rest)

/-- `TimeM`-instrumented Algorithm 1 (`algo:meta`) using incremental Parent-Distance updates. -/
def metaAlgorithmPDTimeM {α : Type*} [LinearOrder α] (p t : List α) : TimeM ℕ ℕ :=
  if p.length ≤ t.length then do
    TimeM.tick (2 * p.length * p.length + 1)
    let pdp := parentDistance p
    let pd0 := parentDistance (factor t 0 p.length)
    metaAlgorithmPDLoop p.length pdp t 0 (t.length - p.length + 1) pd0
  else pure 0

/-- Factor sliding identity: dropping the first element of `factor t j m` and appending
`t[j + m]` equals `factor t (j + 1) m`. -/
private theorem factor_slide {α : Type*} (t : List α) (j m : ℕ) (hm : 1 ≤ m)
    (hj : j + m < t.length) :
    factor t j m = t[j] :: factor t (j + 1) (m - 1) ∧
    factor t (j + 1) m = factor t (j + 1) (m - 1) ++ [t[j + m]] := by
  refine ⟨?_, ?_⟩
  · refine List.ext_getElem (by
      rw [factor_length (by omega), List.length_cons, factor_length (by omega)]; omega) ?_
    intro k hk1 hk2
    cases k with
    | zero => simp [factor_getElem]
    | succ k' =>
      simp only [factor_getElem, List.getElem_cons_succ]
      congr 1; omega
  · refine List.ext_getElem (by
      rw [factor_length (by omega), List.length_append, List.length_singleton,
        factor_length (by omega)]; omega) ?_
    intro k hk1 hk2
    rw [factor_getElem]
    by_cases hlt : k < m - 1
    · rw [List.getElem_append_left (by rw [factor_length (by omega)]; exact hlt), factor_getElem]
    · have hkeq : k = m - 1 := by rw [factor_length (by omega)] at hk1; omega
      subst hkeq
      have hfl : (factor t (j + 1) (m - 1)).length = m - 1 := factor_length (by omega)
      rw [List.getElem_append_right (by rw [hfl])]
      simp only [hfl, Nat.sub_self, List.getElem_singleton]
      congr 1; omega

/-- Correctness and `O(mn)` worst-case time complexity of `metaAlgorithmPDTimeM`
(`main.tex:423-437`). -/
theorem metaAlgorithmPDTimeM_spec {α : Type*} [LinearOrder α] (p t : List α) :
    (metaAlgorithmPDTimeM p t).ret = cfmCount p t ∧
      (metaAlgorithmPDTimeM p t).time ≤
        5 * p.length * t.length + 2 * t.length + 3 * p.length + 3 := by
  by_cases hle : p.length ≤ t.length
  · have hloop : ∀ (steps j : ℕ), j + steps ≤ t.length - p.length + 1 →
        (metaAlgorithmPDLoop p.length (parentDistance p) t j steps
          (parentDistance (factor t j p.length))).ret =
          ((List.range steps).filterMap fun k =>
            if parentDistance p = parentDistance (factor t (j + k) p.length)
            then some (j + k + 1) else none).length ∧
        (metaAlgorithmPDLoop p.length (parentDistance p) t j steps
          (parentDistance (factor t j p.length))).time =
          steps * (3 * p.length + 2) := by
      intro steps
      induction steps with
      | zero =>
        intro j _
        simp [metaAlgorithmPDLoop]
      | succ s ih =>
        intro j hjs
        rw [metaAlgorithmPDLoop]
        simp only [TimeM.ret_bind, TimeM.ret_pure,
          TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
        have hstep_call :
            (metaAlgorithmPDLoop p.length (parentDistance p) t (j + 1) s
              (if hj : 1 ≤ p.length ∧ j + p.length < t.length then
                updateParentDistance (parentDistance (factor t j p.length))
                  (factor t (j + 1) (p.length - 1)) t[j + p.length]
              else parentDistance (factor t j p.length))).ret =
            ((List.range s).filterMap fun k =>
              if parentDistance p = parentDistance (factor t (j + 1 + k) p.length)
              then some (j + 1 + k + 1) else none).length ∧
            (metaAlgorithmPDLoop p.length (parentDistance p) t (j + 1) s
              (if hj : 1 ≤ p.length ∧ j + p.length < t.length then
                updateParentDistance (parentDistance (factor t j p.length))
                  (factor t (j + 1) (p.length - 1)) t[j + p.length]
              else parentDistance (factor t j p.length))).time =
            s * (3 * p.length + 2) := by
          cases s with
          | zero => simp [metaAlgorithmPDLoop]
          | succ s' =>
            have hpd_next :
                (if hj : 1 ≤ p.length ∧ j + p.length < t.length then
                  updateParentDistance (parentDistance (factor t j p.length))
                    (factor t (j + 1) (p.length - 1)) t[j + p.length]
                else parentDistance (factor t j p.length)) =
                parentDistance (factor t (j + 1) p.length) := by
              by_cases hm0 : p.length = 0
              · have hnot : ¬(1 ≤ p.length ∧ j + p.length < t.length) := by omega
                have hfac1 : factor t j p.length = [] :=
                  List.eq_nil_of_length_eq_zero (by rw [hm0, factor_length (by omega)])
                have hfac2 : factor t (j + 1) p.length = [] :=
                  List.eq_nil_of_length_eq_zero (by rw [hm0, factor_length (by omega)])
                simp only [hnot, ↓reduceDIte, hfac1, hfac2]
              · have hj : 1 ≤ p.length ∧ j + p.length < t.length := ⟨by omega, by omega⟩
                split_ifs
                have ⟨h1, h2⟩ := factor_slide t j p.length hj.1 hj.2
                rw [h1, updateParentDistance_eq, ← h2]
            rw [hpd_next]
            exact ih (j + 1) (by omega)
        have hrange : (List.range (s + 1)).filterMap
            (fun k => if parentDistance p = parentDistance (factor t (j + k) p.length)
              then some (j + k + 1) else none) =
            (if parentDistance p = parentDistance (factor t j p.length) then [j + 1] else []) ++
            (List.range s).filterMap
              (fun k => if parentDistance p = parentDistance (factor t (j + 1 + k) p.length)
                then some (j + 1 + k + 1) else none) := by
          rw [List.range_succ_eq_map, List.filterMap_cons]
          simp only [Nat.add_zero]
          split_ifs with heq
          · simp only [List.singleton_append, List.cons.injEq, true_and, List.filterMap_map]
            refine List.filterMap_congr fun k _ => ?_
            simp only [Function.comp_apply, Nat.succ_eq_add_one]
            have h1 : j + (k + 1) = j + 1 + k := by omega
            rw [h1]
          · simp only [List.nil_append, List.filterMap_map]
            refine List.filterMap_congr fun k _ => ?_
            simp only [Function.comp_apply, Nat.succ_eq_add_one]
            have h1 : j + (k + 1) = j + 1 + k := by omega
            rw [h1]
        refine ⟨?_, ?_⟩
        · rw [hstep_call.1, hrange, List.length_append]
          split_ifs <;> simp [Nat.add_comm]
        · rw [hstep_call.2]
          ring
    have h0 := hloop (t.length - p.length + 1) 0 (by omega)
    have hret : (metaAlgorithmPDTimeM p t).ret = cfmCount p t := by
      simp only [metaAlgorithmPDTimeM, hle, ↓reduceIte, TimeM.ret_bind, h0.1,
        zero_add]
      have hprop := (proposition_metaAlgorithm_pd p t).2
      rw [← hprop, metaAlgorithm, metaAlgorithmPositions]
      simp only [hle, ↓reduceIte]
    have htime : (metaAlgorithmPDTimeM p t).time ≤
        5 * p.length * t.length + 2 * t.length + 3 * p.length + 3 := by
      simp only [metaAlgorithmPDTimeM, hle, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, h0.2]
      have h1 : 2 * p.length * p.length ≤ 2 * p.length * t.length := by
        have := Nat.mul_le_mul_left (2 * p.length) hle
        simpa [Nat.mul_assoc] using this
      have h2 : (t.length - p.length + 1) * (3 * p.length + 2) ≤
          (t.length + 1) * (3 * p.length + 2) := Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 * p.length * t.length + 1 + (t.length + 1) * (3 * p.length + 2) =
          5 * p.length * t.length + 2 * t.length + 3 * p.length + 3 := by ring
      omega
    exact ⟨hret, htime⟩
  · have hgt : t.length < p.length := by omega
    rw [cfmCount_eq_length, cfmOccurrences_of_gt hgt]
    simp [metaAlgorithmPDTimeM, hle]


end Papers.arxiv_2506_02704
