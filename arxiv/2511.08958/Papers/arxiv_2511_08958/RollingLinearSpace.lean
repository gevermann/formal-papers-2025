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

public import Papers.arxiv_2511_08958.Defs
import Mathlib.Tactic.Linarith

/-!
# Section 2.6: Analysis of `LCBS_Rolling` and Linear-Space Streaming LCBS DP

This module formalizes Section 2.6 (`sec:lcbs-rolling`, `main.tex:639-773`) of `arXiv:2511.08958`:

* The single-row Hunt–Szymanski LCIS update (`lcisUpdateRow`) and its forward-sweep invariant
  (`lcisSweepPrefix_eq_incLenCol`, establishing the positive forward half of Lemma
  `main.tex:725-727`).
* Exact transcription of literal Algorithm 4 (`lcbsRollingLiteral`, `main.tex:693-722`) with
  unconditional disproofs under standard Lean axioms of:
  - the reversed-sweep pre-update invariant in Lemma (`main.tex:725-731`)
    (`rolling_reverse_lemma_refuted_off_by_one`, `rolling_reverse_lemma_refuted_index_order`), and
  - correctness of `LCBS_Rolling` in Theorem (`main.tex:739-742`), showing both underestimation
    (`lcbsRollingLiteral_refuted_underestimate`) and overestimation
    (`lcbsRollingLiteral_refuted_overestimate`).
* A constructive companion algorithm (`lcbsLinearSpace`) maintaining two rolling arrays `inc` and
  `bit` of length `min n m` in a single forward sweep, proving that `lcbsLength A B` is genuinely
  computable in exact `nm + min(n, m)` steps and `2 * min(n, m)` auxiliary words.
-/

public section

namespace Papers.arxiv_2511_08958

open Cslib.Algorithms.Lean
open scoped List

/-! ### Single-Row LCIS Update and Forward-Sweep Invariant (`main.tex:704-706, 725-727`) -/

section RollingLiteral

variable {α : Type*} [LinearOrder α]

/-- Inner loop of `LCIS_UpdateRow(a, B, row)` scanning `j = 0 .. m - 1`. -/
private def lcisUpdateRowLoop (a : α) (B : List α) :
    (k : ℕ) → k ≤ B.length → ℕ → (Fin B.length → ℕ) → TimeM Resource (Fin B.length → ℕ)
  | 0, _, _, row => pure row
  | k + 1, hk, best, row => do
    let j : Fin B.length := ⟨B.length - (k + 1), by omega⟩
    let row' : Fin B.length → ℕ :=
      if a = B[j] then
        if best + 1 > row j then Function.update row j (best + 1) else row
      else row
    let best' : ℕ :=
      if B[j] < a then
        if row' j > best then row' j else best
      else best
    tickRes 1 B.length
    lcisUpdateRowLoop a B k (by omega) best' row'

/-- Single-row LCIS update (`LCIS_UpdateRow`, `main.tex:705, 716`). -/
def lcisUpdateRow (a : α) (B : List α) (row : Fin B.length → ℕ) :
    TimeM Resource (Fin B.length → ℕ) :=
  lcisUpdateRowLoop a B B.length le_rfl 0 row

/-- Running `lcisUpdateRow` over the first `r` rows `A[0 .. r - 1]` starting from zero. -/
def lcisSweepPrefix (A B : List α) :
    (r : ℕ) → r ≤ A.length → TimeM Resource (Fin B.length → ℕ)
  | 0, _ => pure (fun _ ↦ 0)
  | r + 1, hr => do
    let prev ← lcisSweepPrefix A B r (by omega)
    lcisUpdateRow A[r] B prev

private theorem lcisUpdateRowLoop_inv (A B : List α) (i : Fin A.length) :
    ∀ (k : ℕ) (hk : k ≤ B.length) (best : ℕ) (row : Fin B.length → ℕ),
      (∀ j : Fin B.length, j.val < B.length - k → row j = incLenCol A B (i.val + 1) j) →
      (∀ j : Fin B.length, B.length - k ≤ j.val → row j = incLenCol A B i.val j) →
      best = (Finset.univ.filter (fun col : Fin B.length ↦
        col.val < B.length - k ∧ B[col] < A[i])).sup (incLenCol A B i.val) →
      ∀ j : Fin B.length,
        (lcisUpdateRowLoop A[i] B k hk best row).ret j = incLenCol A B (i.val + 1) j := by
  intro k
  induction k with
  | zero =>
    intro _ _ row hlt _ _ j
    simp only [lcisUpdateRowLoop, TimeM.ret_pure]
    exact hlt j (by omega)
  | succ k ih =>
    intro hk best row hlt hge hbest
    simp only [lcisUpdateRowLoop, TimeM.ret_bind]
    set c := B.length - (k + 1)
    have hc_lt : c < B.length := by omega
    have hc_succ : B.length - k = c + 1 := by omega
    set j : Fin B.length := ⟨c, hc_lt⟩
    have hj_val : j.val = c := rfl
    set row' : Fin B.length → ℕ :=
      if A[i] = B[j] then
        if best + 1 > row j then Function.update row j (best + 1) else row
      else row
    set best' : ℕ :=
      if B[j] < A[i] then
        if row' j > best then row' j else best
      else best
    have hmatch : ∀ h : A[i] = B[j], best + 1 = incLenEndingAt A B ⟨i, j, h⟩ := by
      intro h
      rw [incLenEndingAt_eq_succ_sup_incLenCol A B ⟨i, j, h⟩, hbest, Nat.add_comm]
      congr 1
    have hrow'_ne : ∀ col : Fin B.length, col ≠ j → row' col = row col := by
      intro col hne
      simp only [row']
      split_ifs
      · exact Function.update_of_ne hne _ _
      · rfl
      · rfl
    have hrow'_j : row' j = incLenCol A B (i.val + 1) j := by
      rw [incLenCol_succ A B i j]
      simp only [row']
      have hcur : row j = incLenCol A B i.val j := hge j (le_refl c)
      by_cases heq : A[i] = B[j]
      · simp only [heq, ↓reduceIte, ↓reduceDIte]
        split_ifs with hgt
        · rw [Function.update_self, hmatch heq]
          rw [hcur, hmatch heq] at hgt
          exact (max_eq_right (le_of_lt hgt)).symm
        · rw [hcur] at hgt ⊢
          rw [hmatch heq] at hgt
          exact (max_eq_left (Nat.le_of_not_lt hgt)).symm
      · simp only [heq, ↓reduceIte, ↓reduceDIte]
        exact hcur
    have hrow'_lt_val : B[j] < A[i] → row' j = incLenCol A B i.val j := by
      intro hblt
      have hne : A[i] ≠ B[j] := ne_of_gt hblt
      simp only [row', hne, ↓reduceIte]
      exact hge j (le_refl c)
    apply ih (by omega) best' row'
    · intro col hcol
      rw [hc_succ] at hcol
      rcases Nat.lt_succ_iff_lt_or_eq.mp hcol with hlt' | heq'
      · have hne : col ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt'
        rw [hrow'_ne col hne]
        exact hlt col hlt'
      · have hcj : col = j := Fin.ext heq'
        subst hcj
        exact hrow'_j
    · intro col hcol
      rw [hc_succ] at hcol
      have hne : col ≠ j := fun h ↦ by subst h; omega
      rw [hrow'_ne col hne]
      exact hge col (by omega)
    · rw [hc_succ]
      have hsplit : Finset.univ.filter (fun col : Fin B.length ↦ col.val < c + 1 ∧ B[col] < A[i]) =
          (if B[j] < A[i] then {j} else ∅) ∪
            Finset.univ.filter (fun col : Fin B.length ↦ col.val < c ∧ B[col] < A[i]) := by
        ext col
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        split_ifs with hblt
        · simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨hc1, hbc⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hc1 with h | h
            · exact Or.inr ⟨h, hbc⟩
            · exact Or.inl (Fin.ext h)
          · rintro (rfl | ⟨h, hbc⟩)
            · exact ⟨Nat.lt_succ_self _, hblt⟩
            · exact ⟨Nat.lt_succ_of_lt h, hbc⟩
        · simp only [Finset.notMem_empty, false_or]
          constructor
          · rintro ⟨hc1, hbc⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hc1 with h | h
            · exact ⟨h, hbc⟩
            · exact absurd (by simpa [j, h] using hbc) hblt
          · rintro ⟨h, hbc⟩
            exact ⟨Nat.lt_succ_of_lt h, hbc⟩
      rw [hsplit, Finset.sup_union, ← hbest]
      simp only [best']
      by_cases hblt : B[j] < A[i]
      · simp only [hblt, ↓reduceIte, Finset.sup_singleton, hrow'_lt_val hblt]
        split_ifs with hgt
        · exact (max_eq_left (le_of_lt hgt)).symm
        · exact (max_eq_right (Nat.le_of_not_lt hgt)).symm
      · simp only [hblt, ↓reduceIte, Finset.sup_empty, bot_sup_eq]

/-- **Positive forward-sweep half of Lemma (`main.tex:725-727`)**: after processing the first `r`
rows of `A` (`r = i + 1`), `up[j]` equals `incLenCol A B r j` (the maximum length of a common
strictly increasing subsequence of `A[0..i]` and `B[0..j]` ending at `B[j]`). -/
theorem lcisSweepPrefix_eq_incLenCol (A B : List α) :
    ∀ (r : ℕ) (hr : r ≤ A.length) (j : Fin B.length),
      (lcisSweepPrefix A B r hr).ret j = incLenCol A B r j := by
  intro r
  induction r with
  | zero =>
    intro _ j
    simp [lcisSweepPrefix]
  | succ r ih =>
    intro hr j
    simp only [lcisSweepPrefix, TimeM.ret_bind, lcisUpdateRow]
    have hprev := ih (by omega)
    exact lcisUpdateRowLoop_inv A B ⟨r, hr⟩ B.length le_rfl 0
      (lcisSweepPrefix A B r (by omega)).ret
      (fun col hcol ↦ by simp at hcol)
      (fun col _ ↦ hprev col)
      (by simp) j

/-- Exact behavior of the reversed sweep: after `r` steps on `(A.reverse, B.reverse)`, entry `jr`
stores `decLenCol A B (A.length - r) (jr.rev)`. -/
theorem lcisSweepPrefix_reverse_eq_decLenCol (A B : List α) {r : ℕ} (hr : r ≤ A.length)
    (jr : Fin B.reverse.length) :
    (lcisSweepPrefix A.reverse B.reverse r (by simpa using hr)).ret jr =
      decLenCol A B (A.length - r) (jr.rev.cast List.length_reverse) := by
  rw [lcisSweepPrefix_eq_incLenCol A.reverse B.reverse r (by simpa using hr) jr]
  have hdec := decLenCol_eq_incLenCol_reverse A B (r := A.length - r) (Nat.sub_le _ _)
    (jr.rev.cast List.length_reverse)
  rw [hdec]
  have hsub : A.length - (A.length - r) = r := by omega
  have hj_eq : ((jr.rev.cast List.length_reverse).rev.cast List.length_reverse.symm) = jr := by
    ext
    simp only [Fin.val_cast, Fin.val_rev, List.length_reverse]
    have : jr.val < B.length := by simpa [List.length_reverse] using jr.isLt
    omega
  rw [hsub, hj_eq]

/-! ### Literal Algorithm 4 (`LCBS_Rolling`, `main.tex:693-722`) and Case-2 Refutations -/

/-- Reverse sweep loop of literal Algorithm 4 (`main.tex:707-717`): reads `up[j] + down[j] - 1`
using the completed `up` row and the pre-update `down` row (in unreversed `j`-order), then calls
`LCIS_UpdateRow(A^r[i_r], B^r, down)`. -/
private def rollingRevLoop (A B : List α) (up : Fin B.length → ℕ) :
    (r : ℕ) → r ≤ A.length → (Fin B.reverse.length → ℕ) → ℕ → TimeM Resource ℕ
  | 0, _, _, bestLen => pure bestLen
  | r + 1, hr, down, bestLen => do
    let ir : ℕ := A.length - (r + 1)
    have hir : ir < A.reverse.length := by rw [List.length_reverse]; omega
    let bestLen' :=
      (List.finRange B.length).foldl (fun acc j ↦
        let jr : Fin B.reverse.length := j.cast List.length_reverse.symm
        let cand := up j + down jr - 1
        if cand > acc then cand else acc) bestLen
    tickRes B.length (2 * B.length)
    let down' ← lcisUpdateRow (A.reverse[ir]'hir) B.reverse down
    rollingRevLoop A B up r (by omega) down' bestLen'

/-- Literal Algorithm 4 (`LCBS_Rolling`, `main.tex:693-722`) computing `bestLen`. -/
def lcbsRollingLiteral (A B : List α) : TimeM Resource ℕ := do
  let up ← lcisSweepPrefix A B A.length le_rfl
  rollingRevLoop A B up A.length le_rfl (fun _ ↦ 0) 0

/-- **Case 2 Refutation of Lemma (`main.tex:725-731`) — Off-by-one pre-update failure**:
at `i_r = 0` (`i = n - 1`), before updating row `0` of the reversed sweep, `down[j]` is `0` for all
`j`. On `A = [1]`, `B = [1]` (`n = m = 1`), `down[0] = 0` while `decLenCol [1] [1] 0 0 = 1`. -/
theorem rolling_reverse_lemma_refuted_off_by_one :
    let A : List ℕ := [1]
    let B : List ℕ := [1]
    let j0 : Fin B.length := ⟨0, by decide⟩
    let jr0 : Fin B.reverse.length := ⟨0, by decide⟩
    (lcisSweepPrefix A.reverse B.reverse 0 (Nat.zero_le _)).ret jr0 = 0 ∧
      decLenCol A B 0 j0 = 1 := by
  refine ⟨rfl, ?_⟩
  rw [decLenCol_eq_incLenCol_reverse _ _ (Nat.zero_le _),
    ← lcisSweepPrefix_eq_incLenCol _ _ _ (by decide)]
  decide

/-- **Case 2 Refutation of Lemma (`main.tex:725-731`) — Unmirrored column-index failure**:
on `A = [1, 2]`, `B = [2, 1]` (`n = m = 2`), after processing row `i_r = 0` of `(A^r, B^r)`
(`A^r[0] = 2`, `B^r = [1, 2]`), `down[0] = 0` and `down[1] = 1`, whereas in original coordinates
`decLenCol A B 1 0 = 1` and `decLenCol A B 1 1 = 0`. Thus `down[j]` tracks `B[m - 1 - j]`,
not `B[j]`. -/
theorem rolling_reverse_lemma_refuted_index_order :
    let A : List ℕ := [1, 2]
    let B : List ℕ := [2, 1]
    let down1 := (lcisSweepPrefix A.reverse B.reverse 1 (by decide)).ret
    down1 ⟨0, by decide⟩ = 0 ∧ decLenCol A B 1 ⟨0, by decide⟩ = 1 ∧
      down1 ⟨1, by decide⟩ = 1 ∧ decLenCol A B 1 ⟨1, by decide⟩ = 0 := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · rw [decLenCol_eq_incLenCol_reverse _ _ (by decide),
      ← lcisSweepPrefix_eq_incLenCol _ _ _ (by decide)]
    decide
  · rw [decLenCol_eq_incLenCol_reverse _ _ (by decide),
      ← lcisSweepPrefix_eq_incLenCol _ _ _ (by decide)]
    decide

/-- **Case 2 Refutation of Theorem (`main.tex:739-742`) — Underestimation**:
literal Algorithm 4 (`LCBS_Rolling`) outputs `0` on `A = [1], B = [1]` (true LCBS length `1`) and
outputs `1` on `A = [1, 2], B = [1, 2]` (true LCBS length `2`, satisfying `n ≥ m > 0`). -/
theorem lcbsRollingLiteral_refuted_underestimate :
    ((lcbsRollingLiteral ([1] : List ℕ) [1]).ret = 0 ∧ lcbsLength ([1] : List ℕ) [1] = 1) ∧
    ((lcbsRollingLiteral ([1, 2] : List ℕ) [1, 2]).ret = 1 ∧
      lcbsLength ([1, 2] : List ℕ) [1, 2] = 2) := by
  refine ⟨⟨by decide, le_antisymm (lcbsLength_le_right _ _) ?_⟩,
    ⟨by decide, le_antisymm (lcbsLength_le_right _ _) ?_⟩⟩
  · exact (isCommonBitonicSubseq_of_sublist (isBitonic_singleton 1)
      (by decide) (by decide) : IsCommonBitonicSubseq ([1] : List ℕ) [1] [1]).length_le_lcbsLength
  · exact (isCommonBitonicSubseq_of_sublist (isBitonic_of_pairwise_lt (by decide))
      (by decide) (by decide) :
        IsCommonBitonicSubseq ([1, 2] : List ℕ) [1, 2] [1, 2]).length_le_lcbsLength

/-- **Case 2 Refutation of Theorem (`main.tex:739-742`) — Overestimation**:
on `A = [1, 2, 1, 2]` and `B = [2, 1, 2]` (`n = 4 ≥ m = 3`), literal Algorithm 4 (`LCBS_Rolling`)
combines the completed `up[2] = 2` with `down[2] = 2` and outputs `bestLen = 3`, even though
`B = [2, 1, 2]` is not bitonic and `lcbsLength [1, 2, 1, 2] [2, 1, 2] = 2`. -/
theorem lcbsRollingLiteral_refuted_overestimate :
    (lcbsRollingLiteral ([1, 2, 1, 2] : List ℕ) [2, 1, 2]).ret = 3 ∧
      lcbsLength ([1, 2, 1, 2] : List ℕ) [2, 1, 2] = 2 := by
  refine ⟨by decide, le_antisymm ?_ ?_⟩
  · obtain ⟨l, hl, hlen⟩ := exists_isCommonBitonicSubseq_length_eq ([1, 2, 1, 2] : List ℕ) [2, 1, 2]
    rw [← hlen]
    by_contra hgt
    have hge3 : 3 ≤ l.length := by omega
    have hle3 : l.length ≤ 3 := hl.length_le_right
    have heq3 : l.length = 3 := le_antisymm hle3 hge3
    have hl_eq : l = [2, 1, 2] := hl.sublist_right.eq_of_length heq3
    rw [hl_eq] at hl
    rcases isBitonic_iff.mp hl.isBitonic with hnil | ⟨pre, suf, p, hsplit, hinc, hdec⟩
    · simp at hnil
    · rcases pre with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩
      · simp only [List.nil_append, List.cons.injEq] at hsplit
        rcases hsplit with ⟨rfl, rfl⟩
        have : (1 : ℕ) > 2 :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp hdec).2).1 2 (by simp)
        omega
      · simp only [List.singleton_append, List.cons.injEq] at hsplit
        rcases hsplit with ⟨rfl, rfl, rfl⟩
        have : (2 : ℕ) < 1 := (List.pairwise_cons.mp hinc).1 1 (by simp)
        omega
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsplit
        rcases hsplit with ⟨rfl, rfl, rfl, rfl⟩
        have : (2 : ℕ) < 1 := (List.pairwise_cons.mp hinc).1 1 (by simp)
        omega
      · have := congrArg List.length hsplit
        simp at this
  · exact (isCommonBitonicSubseq_of_sublist (isBitonic_of_pairwise_lt (by decide))
      (by decide) (by decide) :
        IsCommonBitonicSubseq ([1, 2, 1, 2] : List ℕ) [2, 1, 2] [1, 2]).length_le_lcbsLength

/-- **Case 2 Refutation of Lemma (`main.tex:725-731`)**: the reversed-pass invariant claimed for
Algorithm 4 (`down[j] = decLenCol A B i j` prior to updating row `i_r = n - 1 - i`) is false in
general, even for `n = m = 1`. -/
theorem rolling_reverse_lemma_refuted :
    ¬ (∀ (A B : List ℕ) (i : Fin A.length) (j : Fin B.length),
      (lcisSweepPrefix A.reverse B.reverse (A.length - 1 - i.val)
        (by rw [List.length_reverse]; omega)).ret
        ⟨j.val, by simp⟩ = decLenCol A B i.val j) := by
  intro h
  have h0 := h [1] [1] ⟨0, by decide⟩ ⟨0, by decide⟩
  have href := rolling_reverse_lemma_refuted_off_by_one
  exact absurd (href.1.symm.trans (h0.trans href.2)) (by decide)

/-- **Case 2 Refutation of Theorem (`main.tex:739-742`)**: literal Algorithm 4 (`LCBS_Rolling`)
does not compute `lcbsLength A B` for all inputs satisfying the standing hypotheses
`n ≥ m ≥ 1`. -/
theorem lcbsRollingLiteral_refuted :
    ¬ (∀ (A B : List ℕ), B.length ≤ A.length → 1 ≤ B.length →
      (lcbsRollingLiteral A B).ret = lcbsLength A B) := by
  intro h
  have h0 := h [1] [1] (by decide) (by decide)
  have href := lcbsRollingLiteral_refuted_underestimate.1
  exact absurd (href.1.symm.trans (h0.trans href.2)) (by decide)

/-- Joint non-vacuity witness for the standing hypotheses of Section 2.6 (`LinearOrder α`,
`n ≥ m ≥ 3`, with a genuine strict rise-and-fall common bitonic subsequence). -/
theorem rolling_standing_hypotheses_nonvacuous :
    exampleB.length ≤ exampleA.length ∧ 3 ≤ exampleB.length ∧
      IsCommonBitonicSubseq exampleA exampleB [1, 3, 5, 4] ∧
      lcbsLength exampleA exampleB = 4 :=
  ⟨by decide, by decide, example_witness_isCommonBitonicSubseq, lcbsLength_example⟩

end RollingLiteral

/-! ### Constructive Companion: Sound `Θ(nm)`-Time, `Θ(min(n, m))`-Space Streaming DP -/

section SoundLinearSpace

variable {α : Type*} [LinearOrder α]

/-- Two-row column loop updating `(inc, bit)` in a single pass `j = 0 .. m - 1` for symbol `a`. -/
private def lcbsStreamColLoop (a : α) (B : List α) :
    (k : ℕ) → k ≤ B.length → ℕ → ℕ → (Fin B.length → ℕ) → (Fin B.length → ℕ) →
      TimeM Resource ((Fin B.length → ℕ) × (Fin B.length → ℕ))
  | 0, _, _, _, inc, bit => pure (inc, bit)
  | k + 1, hk, bestInc, bestBit, inc, bit => do
    let j : Fin B.length := ⟨B.length - (k + 1), by omega⟩
    let inc' :=
      if a = B[j] then Function.update inc j (max (inc j) (bestInc + 1)) else inc
    let bit' :=
      if a = B[j] then
        Function.update bit j (max (bit j) (max (bestInc + 1) (bestBit + 1)))
      else bit
    let bestInc' := if B[j] < a then max bestInc (inc' j) else bestInc
    let bestBit' := if a < B[j] then max bestBit (bit' j) else bestBit
    tickRes 1 (2 * B.length)
    lcbsStreamColLoop a B k (by omega) bestInc' bestBit' inc' bit'

/-- Outer loop of the two-row streaming LCBS DP over rows `0 .. r - 1` of `A`. -/
private def lcbsStreamRows (A B : List α) :
    (r : ℕ) → r ≤ A.length → TimeM Resource ((Fin B.length → ℕ) × (Fin B.length → ℕ))
  | 0, _ => do
    recordSpace (2 * B.length)
    pure (fun _ ↦ 0, fun _ ↦ 0)
  | r + 1, hr => do
    let (inc, bit) ← lcbsStreamRows A B r (by omega)
    lcbsStreamColLoop A[r] B B.length le_rfl 0 0 inc bit

/-- Scan the final `bit` row of length `m` to extract its maximum. -/
private def maxRowScan (m : ℕ) (row : Fin m → ℕ) :
    (k : ℕ) → k ≤ m → ℕ → TimeM Resource ℕ
  | 0, _, acc => pure acc
  | k + 1, hk, acc => do
    let j : Fin m := ⟨m - (k + 1), by omega⟩
    tickRes 1 (2 * m)
    maxRowScan m row k (by omega) (max acc (row j))

/-- Core two-row linear-space LCBS-length algorithm using `2 * B.length` auxiliary words. -/
private def lcbsLinearSpaceCore (A B : List α) : TimeM Resource ℕ := do
  let (_, bit) ← lcbsStreamRows A B A.length le_rfl
  maxRowScan B.length bit B.length le_rfl 0

/-- **Sound linear-space LCBS-length algorithm**: computes `lcbsLength A B` in exact
`nm + min(n, m)` steps and `2 * min(n, m)` auxiliary words by orienting the shorter sequence along
the columns and maintaining two rolling arrays `(inc, bit)`. -/
def lcbsLinearSpace (A B : List α) : TimeM Resource ℕ :=
  if B.length ≤ A.length then lcbsLinearSpaceCore A B else lcbsLinearSpaceCore B A

private theorem lcbsStreamColLoop_inv (A B : List α) (i : Fin A.length) :
    ∀ (k : ℕ) (hk : k ≤ B.length) (bestInc bestBit : ℕ)
      (inc bit : Fin B.length → ℕ),
      (∀ j : Fin B.length, j.val < B.length - k → inc j = incLenCol A B (i.val + 1) j) →
      (∀ j : Fin B.length, B.length - k ≤ j.val → inc j = incLenCol A B i.val j) →
      (∀ j : Fin B.length, j.val < B.length - k → bit j = bitLenCol A B (i.val + 1) j) →
      (∀ j : Fin B.length, B.length - k ≤ j.val → bit j = bitLenCol A B i.val j) →
      bestInc = (Finset.univ.filter (fun col : Fin B.length ↦
        col.val < B.length - k ∧ B[col] < A[i])).sup (incLenCol A B i.val) →
      bestBit = (Finset.univ.filter (fun col : Fin B.length ↦
        col.val < B.length - k ∧ A[i] < B[col])).sup (bitLenCol A B i.val) →
      let res := (lcbsStreamColLoop A[i] B k hk bestInc bestBit inc bit).ret
      (∀ j : Fin B.length, res.1 j = incLenCol A B (i.val + 1) j) ∧
      (∀ j : Fin B.length, res.2 j = bitLenCol A B (i.val + 1) j) := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ inc bit hinc_lt _ hbit_lt _ _ _
    simp only [lcbsStreamColLoop]
    exact ⟨fun j ↦ hinc_lt j (by omega), fun j ↦ hbit_lt j (by omega)⟩
  | succ k ih =>
    intro hk bestInc bestBit inc bit hinc_lt hinc_ge hbit_lt hbit_ge hbestInc hbestBit
    simp only [lcbsStreamColLoop, TimeM.ret_bind]
    set c := B.length - (k + 1)
    have hc_lt : c < B.length := by omega
    have hc_succ : B.length - k = c + 1 := by omega
    set j : Fin B.length := ⟨c, hc_lt⟩
    have hj_val : j.val = c := rfl
    set inc' := if A[i] = B[j] then Function.update inc j (max (inc j) (bestInc + 1)) else inc
    set bit' := if A[i] = B[j] then
      Function.update bit j (max (bit j) (max (bestInc + 1) (bestBit + 1))) else bit
    set bestInc' := if B[j] < A[i] then max bestInc (inc' j) else bestInc
    set bestBit' := if A[i] < B[j] then max bestBit (bit' j) else bestBit
    have hinc'_ne : ∀ col : Fin B.length, col ≠ j → inc' col = inc col := by
      intro col hne
      simp only [inc']
      split_ifs
      · exact Function.update_of_ne hne _ _
      · rfl
    have hbit'_ne : ∀ col : Fin B.length, col ≠ j → bit' col = bit col := by
      intro col hne
      simp only [bit']
      split_ifs
      · exact Function.update_of_ne hne _ _
      · rfl
    have hinc'_j : inc' j = incLenCol A B (i.val + 1) j := by
      rw [incLenCol_succ A B i j]
      simp only [inc']
      by_cases heq : A[i] = B[j]
      · simp only [heq, ↓reduceIte, ↓reduceDIte, Function.update_self]
        rw [hinc_ge j (le_refl c), incLenEndingAt_eq_succ_sup_incLenCol A B ⟨i, j, heq⟩,
          hbestInc, Nat.add_comm 1]
        congr 2
      · simp only [heq, ↓reduceIte, ↓reduceDIte]
        exact hinc_ge j (le_refl c)
    have hbit'_j : bit' j = bitLenCol A B (i.val + 1) j := by
      rw [bitLenCol_succ A B i j]
      simp only [bit']
      by_cases heq : A[i] = B[j]
      · simp only [heq, ↓reduceIte, ↓reduceDIte, Function.update_self]
        rw [hbit_ge j (le_refl c), bitLenEndingAt_eq_succ_max_sup_col A B ⟨i, j, heq⟩,
          hbestInc, hbestBit]
        dsimp only
        have h1 : (Finset.univ.filter (fun col : Fin B.length ↦ col.val < c ∧ B[col] < A[i])).sup
            (incLenCol A B i.val) =
            (Finset.univ.filter (fun col : Fin B.length ↦ col < j ∧ B[col] < A[i])).sup
              (incLenCol A B i.val) := rfl
        have h2 : (Finset.univ.filter (fun col : Fin B.length ↦ col.val < c ∧ A[i] < B[col])).sup
            (bitLenCol A B i.val) =
            (Finset.univ.filter (fun col : Fin B.length ↦ col < j ∧ A[i] < B[col])).sup
              (bitLenCol A B i.val) := rfl
        rw [h1, h2]
        congr 1
        omega
      · simp only [heq, ↓reduceIte, ↓reduceDIte]
        exact hbit_ge j (le_refl c)
    have hinc'_lt_val : B[j] < A[i] → inc' j = incLenCol A B i.val j := by
      intro hlt; have hne : A[i] ≠ B[j] := ne_of_gt hlt
      simp only [inc', hne, ↓reduceIte]; exact hinc_ge j (le_refl c)
    have hbit'_gt_val : A[i] < B[j] → bit' j = bitLenCol A B i.val j := by
      intro hlt; have hne : A[i] ≠ B[j] := ne_of_lt hlt
      simp only [bit', hne, ↓reduceIte]; exact hbit_ge j (le_refl c)
    have hpair := ih (by omega) bestInc' bestBit' inc' bit'
      (fun col hcol ↦ by
        rw [hc_succ] at hcol
        rcases Nat.lt_succ_iff_lt_or_eq.mp hcol with h | h
        · rw [hinc'_ne col (fun hc ↦ by subst hc; exact Nat.lt_irrefl _ h)]
          exact hinc_lt col h
        · have hcj : col = j := Fin.ext h; subst hcj; exact hinc'_j)
      (fun col hcol ↦ by
        rw [hc_succ] at hcol
        rw [hinc'_ne col (fun hc ↦ by subst hc; omega)]
        exact hinc_ge col (by omega))
      (fun col hcol ↦ by
        rw [hc_succ] at hcol
        rcases Nat.lt_succ_iff_lt_or_eq.mp hcol with h | h
        · rw [hbit'_ne col (fun hc ↦ by subst hc; exact Nat.lt_irrefl _ h)]
          exact hbit_lt col h
        · have hcj : col = j := Fin.ext h; subst hcj; exact hbit'_j)
      (fun col hcol ↦ by
        rw [hc_succ] at hcol
        rw [hbit'_ne col (fun hc ↦ by subst hc; omega)]
        exact hbit_ge col (by omega))
      (by
        rw [hc_succ]
        have hsplit : Finset.univ.filter (fun col : Fin B.length ↦
            col.val < c + 1 ∧ B[col] < A[i]) =
            (if B[j] < A[i] then {j} else ∅) ∪
              Finset.univ.filter (fun col : Fin B.length ↦ col.val < c ∧ B[col] < A[i]) := by
          ext col
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          split_ifs with hlt
          · simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨hc1, hbc⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hc1 with h | h
              · exact Or.inr ⟨h, hbc⟩
              · exact Or.inl (Fin.ext h)
            · rintro (rfl | ⟨h, hbc⟩)
              · exact ⟨Nat.lt_succ_self _, hlt⟩
              · exact ⟨Nat.lt_succ_of_lt h, hbc⟩
          · simp only [Finset.notMem_empty, false_or]
            constructor
            · rintro ⟨hc1, hbc⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hc1 with h | h
              · exact ⟨h, hbc⟩
              · exact absurd (by simpa [j, h] using hbc) hlt
            · rintro ⟨h, hbc⟩
              exact ⟨Nat.lt_succ_of_lt h, hbc⟩
        rw [hsplit, Finset.sup_union, ← hbestInc]
        simp only [bestInc']
        split_ifs with hlt
        · rw [Finset.sup_singleton, hinc'_lt_val hlt, max_comm]
        · rw [Finset.sup_empty, bot_sup_eq])
      (by
        rw [hc_succ]
        have hsplit : Finset.univ.filter (fun col : Fin B.length ↦
            col.val < c + 1 ∧ A[i] < B[col]) =
            (if A[i] < B[j] then {j} else ∅) ∪
              Finset.univ.filter (fun col : Fin B.length ↦ col.val < c ∧ A[i] < B[col]) := by
          ext col
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          split_ifs with hlt
          · simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨hc1, hbc⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hc1 with h | h
              · exact Or.inr ⟨h, hbc⟩
              · exact Or.inl (Fin.ext h)
            · rintro (rfl | ⟨h, hbc⟩)
              · exact ⟨Nat.lt_succ_self _, hlt⟩
              · exact ⟨Nat.lt_succ_of_lt h, hbc⟩
          · simp only [Finset.notMem_empty, false_or]
            constructor
            · rintro ⟨hc1, hbc⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hc1 with h | h
              · exact ⟨h, hbc⟩
              · exact absurd (by simpa [j, h] using hbc) hlt
            · rintro ⟨h, hbc⟩
              exact ⟨Nat.lt_succ_of_lt h, hbc⟩
        rw [hsplit, Finset.sup_union, ← hbestBit]
        simp only [bestBit']
        split_ifs with hlt
        · rw [Finset.sup_singleton, hbit'_gt_val hlt, max_comm]
        · rw [Finset.sup_empty, bot_sup_eq])
    simpa [inc', bit', bestInc', bestBit'] using hpair

private theorem lcbsStreamRows_inv (A B : List α) :
    ∀ (r : ℕ) (hr : r ≤ A.length),
      (∀ j : Fin B.length, (lcbsStreamRows A B r hr).ret.1 j = incLenCol A B r j) ∧
      (∀ j : Fin B.length, (lcbsStreamRows A B r hr).ret.2 j = bitLenCol A B r j) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp [lcbsStreamRows]
  | succ r ih =>
    intro hr
    simp only [lcbsStreamRows, TimeM.ret_bind]
    have hprev := ih (by omega)
    exact lcbsStreamColLoop_inv A B ⟨r, hr⟩ B.length le_rfl 0 0
      (lcbsStreamRows A B r (by omega)).ret.1 (lcbsStreamRows A B r (by omega)).ret.2
      (fun _ h ↦ by simp at h) (fun j _ ↦ hprev.1 j)
      (fun _ h ↦ by simp at h) (fun j _ ↦ hprev.2 j)
      (by simp) (by simp)

private theorem maxRowScan_ret (m : ℕ) (row : Fin m → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m) (acc : ℕ),
      (maxRowScan m row k hk acc).ret =
        max acc ((Finset.univ.filter (fun j : Fin m ↦ m - k ≤ j.val)).sup row) := by
  intro k
  induction k with
  | zero =>
    intro _ acc
    simp [maxRowScan]
  | succ k ih =>
    intro hk acc
    simp only [maxRowScan, TimeM.ret_bind]
    rw [ih (by omega) (max acc (row ⟨m - (k + 1), by omega⟩))]
    set j0 : Fin m := ⟨m - (k + 1), by omega⟩
    have hsplit : Finset.univ.filter (fun j : Fin m ↦ m - (k + 1) ≤ j.val) =
        insert j0 (Finset.univ.filter (fun j : Fin m ↦ m - k ≤ j.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j0]
      omega
    rw [hsplit, Finset.sup_insert]
    exact Nat.max_assoc acc (row j0) _

private theorem lcbsStreamColLoop_time_space (a : α) (B : List α) :
    ∀ (k : ℕ) (hk : k ≤ B.length) (bestInc bestBit : ℕ)
      (inc bit : Fin B.length → ℕ),
      (lcbsStreamColLoop a B k hk bestInc bestBit inc bit).time.time = k ∧
      (lcbsStreamColLoop a B k hk bestInc bestBit inc bit).time.peakSpace ≤ 2 * B.length := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _; simp [lcbsStreamColLoop]
  | succ k ih =>
    intro hk bestInc bestBit inc bit
    simp only [lcbsStreamColLoop, TimeM.time_bind, time_tickRes, Resource.add_time,
      Resource.add_peakSpace]
    set j : Fin B.length := ⟨B.length - (k + 1), by omega⟩
    set inc' := if a = B[j] then Function.update inc j (max (inc j) (bestInc + 1)) else inc
    set bit' := if a = B[j] then
      Function.update bit j (max (bit j) (max (bestInc + 1) (bestBit + 1))) else bit
    set bestInc' := if B[j] < a then max bestInc (inc' j) else bestInc
    set bestBit' := if a < B[j] then max bestBit (bit' j) else bestBit
    have hrec := ih (by omega) bestInc' bestBit' inc' bit'
    exact ⟨by omega, max_le le_rfl hrec.2⟩

private theorem lcbsStreamRows_time_space (A B : List α) :
    ∀ (r : ℕ) (hr : r ≤ A.length),
      (lcbsStreamRows A B r hr).time.time = r * B.length ∧
      (lcbsStreamRows A B r hr).time.peakSpace = 2 * B.length := by
  intro r
  induction r with
  | zero => intro _; simp [lcbsStreamRows]
  | succ r ih =>
    intro hr
    simp only [lcbsStreamRows, TimeM.time_bind, Resource.add_time, Resource.add_peakSpace]
    have hprev := ih (by omega)
    have hcol := lcbsStreamColLoop_time_space A[r] B B.length le_rfl 0 0
      (lcbsStreamRows A B r (by omega)).ret.1 (lcbsStreamRows A B r (by omega)).ret.2
    exact ⟨by rw [hprev.1, hcol.1, Nat.succ_mul], by rw [hprev.2]; exact max_eq_left hcol.2⟩

private theorem maxRowScan_time_space (m : ℕ) (row : Fin m → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m) (acc : ℕ),
      (maxRowScan m row k hk acc).time.time = k ∧
      (maxRowScan m row k hk acc).time.peakSpace ≤ 2 * m := by
  intro k
  induction k with
  | zero => intro _ _; simp [maxRowScan]
  | succ k ih =>
    intro hk acc
    simp only [maxRowScan, TimeM.time_bind, time_tickRes, Resource.add_time,
      Resource.add_peakSpace]
    have hrec := ih (by omega) (max acc (row ⟨m - (k + 1), by omega⟩))
    exact ⟨by omega, max_le le_rfl hrec.2⟩

/-- Exact correctness of `lcbsLinearSpace`: outputs `lcbsLength A B` for all sequences `A, B`. -/
theorem lcbsLinearSpace_correct (A B : List α) :
    (lcbsLinearSpace A B).ret = lcbsLength A B := by
  have hcore : ∀ (X Y : List α), (lcbsLinearSpaceCore X Y).ret = lcbsLength X Y := by
    intro X Y
    simp only [lcbsLinearSpaceCore, TimeM.ret_bind]
    rw [maxRowScan_ret Y.length _ Y.length le_rfl 0, Nat.zero_max, Nat.sub_self]
    have hall : Finset.univ.filter (fun j : Fin Y.length ↦ 0 ≤ j.val) = Finset.univ := by
      ext j; simp
    rw [hall, lcbsLength_eq_sup_bitLenCol]
    refine Finset.sup_congr rfl fun j _ ↦ ?_
    exact (lcbsStreamRows_inv X Y X.length le_rfl).2 j
  simp only [lcbsLinearSpace]
  split_ifs
  · exact hcore A B
  · rw [hcore B A, lcbsLength_comm]

/-- Exact tight time and auxiliary space bounds for `lcbsLinearSpace`:
`time = n * m + min(n, m)` (`Θ(nm)`) and `peakSpace = 2 * min(n, m)` (`Θ(min(n, m))`). -/
theorem lcbsLinearSpace_time_space (A B : List α) :
    (lcbsLinearSpace A B).time.time = A.length * B.length + min A.length B.length ∧
    (lcbsLinearSpace A B).time.peakSpace = 2 * min A.length B.length := by
  have hcore : ∀ (X Y : List α),
      (lcbsLinearSpaceCore X Y).time.time = X.length * Y.length + Y.length ∧
      (lcbsLinearSpaceCore X Y).time.peakSpace = 2 * Y.length := by
    intro X Y
    simp only [lcbsLinearSpaceCore, TimeM.time_bind, Resource.add_time, Resource.add_peakSpace]
    have hrows := lcbsStreamRows_time_space X Y X.length le_rfl
    have hscan := maxRowScan_time_space Y.length
      (lcbsStreamRows X Y X.length le_rfl).ret.2 Y.length le_rfl 0
    exact ⟨by rw [hrows.1, hscan.1], by rw [hrows.2]; exact max_eq_left hscan.2⟩
  simp only [lcbsLinearSpace]
  split_ifs with hle
  · rw [min_eq_right hle]
    exact hcore A B
  · have hlt : A.length ≤ B.length := le_of_lt (Nat.lt_of_not_ge hle)
    rw [min_eq_left hlt, Nat.mul_comm]
    exact hcore B A

/-- Verification of `lcbsLinearSpace` on the paper's running example (`main.tex:294-318`). -/
theorem lcbsLinearSpace_example : (lcbsLinearSpace exampleA exampleB).ret = 4 := by
  rw [lcbsLinearSpace_correct, lcbsLength_example]

end SoundLinearSpace

end Papers.arxiv_2511_08958
