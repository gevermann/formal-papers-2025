module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Upper Bounds for Sequence
   Saturation", arXiv:2512.17683, https://arxiv.org/abs/2512.17683. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.SequenceSaturation.GreedyCyclic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Saturation for Three-Letter Sequences and Generalized Alternations

Formalization of the recursive three-letter sequence construction $s[n]$, its universal
$u$-semisaturation, the exact cyclic length formula in terms of pair-transition counters
$(f_0, f_1, f_2)$ together with a concrete counterexample to the unweighted typo on $f_2(u)$, the
linear saturation theorem $\mathrm{Sat}(n, u) = O(n)$ for strongly unbalanced three-letter
patterns, the accompanying infinite and finite example families, and the linear saturation bound
for generalized three-letter alternations $abcabc\dots$ from Shihan Kanungo, *Upper Bounds for
Sequence Saturation* (`arXiv:2512.17683`).

All declarations compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_17683

open Combinatorics.SequenceSaturation
open scoped List

/-! ### 1. Recursive Three-Letter Sequence Construction -/

/-- Substitution mapping `0, 1, 2 : Fin 3` to three chosen natural-number letters `x, y, z`. -/
def threeLetterSubst (x y z : ℕ) (t : Fin 3) : ℕ :=
  if t = 0 then x else if t = 1 then y else z

/-- Unapplied definitional unfolding of `threeLetterSubst`. -/
theorem threeLetterSubst_def (x y z : ℕ) :
    threeLetterSubst x y z = fun t : Fin 3 ↦ if t = 0 then x else if t = 1 then y else z := by
  rfl

@[grind =]
theorem threeLetterSubst_apply (x y z : ℕ) (t : Fin 3) :
    threeLetterSubst x y z t = if t = 0 then x else if t = 1 then y else z := by rfl

@[simp, grind =]
theorem threeLetterSubst_zero (x y z : ℕ) : threeLetterSubst x y z 0 = x := by rfl

@[simp, grind =]
theorem threeLetterSubst_one (x y z : ℕ) : threeLetterSubst x y z 1 = y := by rfl

@[simp, grind =]
theorem threeLetterSubst_two (x y z : ℕ) : threeLetterSubst x y z 2 = z := by rfl

private lemma injective_threeLetterSubst {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective (threeLetterSubst x y z) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [threeLetterSubst]

private lemma threeLetterSubst_mem_iff {x y z w : ℕ} {t : Fin 3} :
    threeLetterSubst x y z t = w → w = x ∨ w = y ∨ w = z := by
  fin_cases t <;> simp [threeLetterSubst] <;> omega

private lemma threeLetterSubst_id (t : Fin 3) : threeLetterSubst 0 1 2 t = t.1 := by
  fin_cases t <;> rfl

/-- Recursive construction $s[n]$ over `{0, …, n - 1}` extending the greedy three-letter cyclic
word by overlapping blocks of length `greedyCyclicLength u` on the last two letters plus `n - 1`. -/
noncomputable def threeLetterSatSeq {β : Type*} (u : List β) : ℕ → List ℕ
  | 0 => []
  | 1 => [0]
  | 2 => [0, 1]
  | 3 => cyclicWordNat 3 (greedyCyclicLength u)
  | n + 4 =>
    let prev := threeLetterSatSeq u (n + 3)
    let x := (prev[prev.length - 2]?).getD 0
    let y := (prev[prev.length - 1]?).getD 0
    prev ++ ((cyclicWord 3 (greedyCyclicLength u)).drop 2).map (threeLetterSubst x y (n + 3))

@[simp, grind =]
theorem threeLetterSatSeq_zero {β : Type*} (u : List β) : threeLetterSatSeq u 0 = [] := by rfl

@[simp, grind =]
theorem threeLetterSatSeq_one {β : Type*} (u : List β) : threeLetterSatSeq u 1 = [0] := by rfl

@[simp, grind =]
theorem threeLetterSatSeq_two {β : Type*} (u : List β) : threeLetterSatSeq u 2 = [0, 1] := by rfl

@[simp, grind =]
theorem threeLetterSatSeq_three {β : Type*} (u : List β) :
    threeLetterSatSeq u 3 = cyclicWordNat 3 (greedyCyclicLength u) := by rfl

/-- When `u` has three distinct letters, `threeLetterSatSeq u 3` coincides with the `ℕ`-cast of
`greedyCyclicWord u`. -/
theorem threeLetterSatSeq_three_eq_map_greedyCyclicWord {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) :
    threeLetterSatSeq u 3 = (greedyCyclicWord u).map Fin.val := by
  have hpos : 0 < distinctLetterCount u := by omega
  have : NeZero (distinctLetterCount u) := ⟨Nat.ne_of_gt hpos⟩
  rw [threeLetterSatSeq_three, greedyCyclicWord_eq_cyclicWord u, map_val_cyclicWord, hdist]

/-- Step unfolding of `threeLetterSatSeq u (n + 1)` for `3 ≤ n`. -/
theorem threeLetterSatSeq_succ {β : Type*} (u : List β) {n : ℕ} (hn : 3 ≤ n) :
    threeLetterSatSeq u (n + 1) =
      let prev := threeLetterSatSeq u n
      let x := (prev[prev.length - 2]?).getD 0
      let y := (prev[prev.length - 1]?).getD 0
      prev ++ ((cyclicWord 3 (greedyCyclicLength u)).drop 2).map (threeLetterSubst x y n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 3 k]
  rfl

/-- Every entry of `threeLetterSatSeq u n` lies strictly below `n`. -/
theorem threeLetterSatSeq_mem_lt {β : Type*} {u : List β} :
    ∀ {n a : ℕ}, a ∈ threeLetterSatSeq u n → a < n
  | 0, _, ha => by simp at ha
  | 1, a, ha => by simp at ha; omega
  | 2, a, ha => by simp at ha; omega
  | 3, a, ha => by
    rw [threeLetterSatSeq_three, cyclicWordNat_def, List.mem_map] at ha
    obtain ⟨i, _, rfl⟩ := ha
    exact Nat.mod_lt i (by omega)
  | n + 4, a, ha => by
    change a ∈ _ ++ _ at ha
    rw [List.mem_append] at ha
    rcases ha with hprev | hnew
    · exact Nat.lt_succ_of_lt (threeLetterSatSeq_mem_lt hprev)
    · rw [List.mem_map] at hnew
      obtain ⟨t, _, rfl⟩ := hnew
      have hget_lt : ∀ idx : ℕ,
          ((threeLetterSatSeq u (n + 3))[idx]?).getD 0 < n + 4 := fun idx ↦ by
        by_cases hlt : idx < (threeLetterSatSeq u (n + 3)).length
        · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
          exact Nat.lt_succ_of_lt (threeLetterSatSeq_mem_lt (List.getElem_mem hlt))
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
          omega
      rcases threeLetterSubst_mem_iff (t := t) rfl with h | h | h
      · rw [h]; exact hget_lt _
      · rw [h]; exact hget_lt _
      · omega

/-- Exact length formula for `threeLetterSatSeq u n` for every `3 ≤ n`. -/
theorem length_threeLetterSatSeq {β : Type*} (u : List β) {n : ℕ} (hn : 3 ≤ n) :
    (threeLetterSatSeq u n).length =
      greedyCyclicLength u + (n - 3) * (greedyCyclicLength u - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simp [length_cyclicWordNat]
  | succ k ih =>
    have hk3 : 3 ≤ 3 + k := by omega
    rw [show 3 + (k + 1) = (3 + k) + 1 by omega, threeLetterSatSeq_succ u hk3]
    simp only [List.length_append, List.length_map, List.length_drop, length_cyclicWord,
      ih hk3]
    rw [show 3 + k + 1 - 3 = k + 1 by omega, show 3 + k - 3 = k by omega, Nat.add_mul, one_mul]
    omega

private def threeLetterBlock (L x y z : ℕ) : List ℕ :=
  (cyclicWord 3 L).map (threeLetterSubst x y z)

private lemma length_threeLetterBlock (L x y z : ℕ) :
    (threeLetterBlock L x y z).length = L := by
  simp [threeLetterBlock]

private lemma getElem_threeLetterBlock (L x y z i : ℕ) (hi : i < L) :
    (threeLetterBlock L x y z)[i]'(by simp [threeLetterBlock, hi]) =
      threeLetterSubst x y z ⟨i % 3, Nat.mod_lt i (by omega)⟩ := by
  simp [threeLetterBlock, getElem_cyclicWord]

private lemma threeLetterBlock_eq_pair_append {L : ℕ} (hL : 2 ≤ L) (x y z : ℕ) :
    threeLetterBlock L x y z =
      [x, y] ++ ((cyclicWord 3 L).drop 2).map (threeLetterSubst x y z) := by
  have htake : (cyclicWord 3 L).take 2 = [0, 1] := by
    rw [cyclicWord_take, Nat.min_eq_left hL, cyclicWord_def]; decide
  conv_lhs => rw [threeLetterBlock, ← List.take_append_drop 2 (cyclicWord 3 L)]
  rw [List.map_append, htake]; rfl

private lemma threeLetterBlock_zero_one_two (L : ℕ) :
    threeLetterBlock L 0 1 2 = cyclicWordNat 3 L := by
  rw [threeLetterBlock, ← map_val_cyclicWord]; congr 1; ext t; exact threeLetterSubst_id t

private lemma isSeqIso_threeLetterBlock {L x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    IsSeqIso (cyclicWord 3 L) (threeLetterBlock L x y z) :=
  isSeqIso_map_of_injective (injective_threeLetterSubst hxy hxz hyz) (cyclicWord 3 L)

private lemma list_eq_take_append_last_two {α : Type*} {s : List α} (hs : 2 ≤ s.length) :
    s = s.take (s.length - 2) ++ [s[s.length - 2]'(by omega), s[s.length - 1]'(by omega)] := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  by_cases hlt : i < s.length - 2
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  · rw [List.getElem_append_right (by simp; omega)]
    have hlen_take : (s.take (s.length - 2)).length = s.length - 2 :=
      List.length_take_of_le (by omega)
    rcases (by omega : i - (s.length - 2) = 0 ∨ i - (s.length - 2) = 1) with h0 | h1
    · simp [hlen_take, h0]; congr 1; omega
    · simp [hlen_take, h1]; congr 1; omega

private lemma threeLetterSatSeq_succ_eq_take_append_block {β : Type*} {u : List β}
    (hL : 2 ≤ greedyCyclicLength u) {n : ℕ} (hn : 3 ≤ n) :
    threeLetterSatSeq u (n + 1) =
      (threeLetterSatSeq u n).take ((threeLetterSatSeq u n).length - 2) ++
        threeLetterBlock (greedyCyclicLength u)
          ((threeLetterSatSeq u n)[(threeLetterSatSeq u n).length - 2]'
            (by rw [length_threeLetterSatSeq u hn]; omega))
          ((threeLetterSatSeq u n)[(threeLetterSatSeq u n).length - 1]'
            (by rw [length_threeLetterSatSeq u hn]; omega)) n := by
  have hprev : 2 ≤ (threeLetterSatSeq u n).length := by rw [length_threeLetterSatSeq u hn]; omega
  rw [threeLetterSatSeq_succ u hn]; dsimp only
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    Option.getD_some, Option.getD_some, threeLetterBlock_eq_pair_append hL,
    ← List.append_assoc, ← list_eq_take_append_last_two hprev]

private lemma isRSparse_overlap {α : Type*} {r : ℕ} {p m q : List α}
    (hm : r - 1 ≤ m.length) (hpm : IsRSparse r (p ++ m)) (hmq : IsRSparse r (m ++ q)) :
    IsRSparse r (p ++ m ++ q) := by
  rw [isRSparse_iff_forall_lt] at hpm hmq ⊢
  intro i j hij hdiff
  rw [Fin.getElem_fin, Fin.getElem_fin]
  by_cases hj : j.1 < (p ++ m).length
  · have hi : i.1 < (p ++ m).length := lt_trans hij hj
    rw [List.getElem_append_left hi, List.getElem_append_left hj]
    exact hpm ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij hdiff
  · have hi_ge : p.length ≤ i.1 := by
      have : p.length + m.length ≤ j.1 := by simpa using Nat.le_of_not_lt hj
      have : j.1 - i.1 < r := hdiff; omega
    have hj_ge : p.length ≤ j.1 := le_trans hi_ge (le_of_lt hij)
    have hj_assoc : j.1 < (p ++ (m ++ q)).length := by simpa [List.append_assoc] using j.isLt
    have hi_assoc : i.1 < (p ++ (m ++ q)).length := lt_trans hij hj_assoc
    have hlen : j.1 - p.length < (m ++ q).length := by simp at hj_assoc ⊢; omega
    have h1 : (p ++ m ++ q)[i.1]'i.isLt = (m ++ q)[i.1 - p.length]'(by omega) :=
      (show (p ++ m ++ q)[i.1]'i.isLt = (p ++ (m ++ q))[i.1]'hi_assoc by
        congr 1; exact List.append_assoc p m q).trans (List.getElem_append_right hi_ge)
    have h2 : (p ++ m ++ q)[j.1]'j.isLt = (m ++ q)[j.1 - p.length]'hlen :=
      (show (p ++ m ++ q)[j.1]'j.isLt = (p ++ (m ++ q))[j.1]'hj_assoc by
        congr 1; exact List.append_assoc p m q).trans (List.getElem_append_right hj_ge)
    rw [h1, h2]
    exact hmq ⟨i.1 - p.length, by omega⟩ ⟨j.1 - p.length, hlen⟩
      (by change i.1 - p.length < j.1 - p.length; have : i.1 < j.1 := hij; omega)
      (by change (j.1 - p.length) - (i.1 - p.length) < r; have : j.1 - i.1 < r := hdiff; omega)

/-- Every sequence `threeLetterSatSeq u n` is `3`-sparse. -/
theorem isRSparse_threeLetterSatSeq {β : Type*} (u : List β) :
    ∀ n : ℕ, IsRSparse 3 (threeLetterSatSeq u n)
  | 0 => by simp
  | 1 => by rw [threeLetterSatSeq_one, isRSparse_iff_nodup_of_length_le (by simp)]; simp
  | 2 => by rw [threeLetterSatSeq_two, isRSparse_iff_nodup_of_length_le (by simp)]; decide
  | 3 => by rw [threeLetterSatSeq_three]; exact isRSparse_cyclicWordNat 3 _
  | n + 4 => by
    by_cases hL : 2 ≤ greedyCyclicLength u
    · have hn : 3 ≤ n + 3 := by omega
      have ih := isRSparse_threeLetterSatSeq u (n + 3)
      have hprev : 2 ≤ (threeLetterSatSeq u (n + 3)).length := by
        rw [length_threeLetterSatSeq u hn]; omega
      let x := (threeLetterSatSeq u (n + 3))[(threeLetterSatSeq u (n + 3)).length - 2]'(by omega)
      let y := (threeLetterSatSeq u (n + 3))[(threeLetterSatSeq u (n + 3)).length - 1]'(by omega)
      have hxy : x ≠ y := (isRSparse_iff_forall_lt.mp ih)
        ⟨(threeLetterSatSeq u (n + 3)).length - 2, by omega⟩
        ⟨(threeLetterSatSeq u (n + 3)).length - 1, by omega⟩
        (by change _ - 2 < _ - 1; omega) (by change (_ - 1) - (_ - 2) < 3; omega)
      have hxz : x ≠ n + 3 := ne_of_lt (threeLetterSatSeq_mem_lt (List.getElem_mem _))
      have hyz : y ≠ n + 3 := ne_of_lt (threeLetterSatSeq_mem_lt (List.getElem_mem _))
      have hblock_sp : IsRSparse 3 (threeLetterBlock (greedyCyclicLength u) x y (n + 3)) :=
        (isRSparse_cyclicWord 3 _).of_isSeqIso (isSeqIso_threeLetterBlock hxy hxz hyz)
      rw [show n + 4 = (n + 3) + 1 by omega, threeLetterSatSeq_succ_eq_take_append_block hL hn]
      change IsRSparse 3 ((threeLetterSatSeq u (n + 3)).take _ ++
        threeLetterBlock (greedyCyclicLength u) x y (n + 3))
      rw [threeLetterBlock_eq_pair_append hL, ← List.append_assoc]
      refine isRSparse_overlap (r := 3) (by simp) ?_ ?_
      · simpa [x, y] using (list_eq_take_append_last_two hprev ▸ ih)
      · rwa [← threeLetterBlock_eq_pair_append hL]
    · have hdrop : (cyclicWord 3 (greedyCyclicLength u)).drop 2 = [] :=
        List.drop_eq_nil_of_le (by rw [length_cyclicWord]; omega)
      rw [show n + 4 = (n + 3) + 1 by omega, threeLetterSatSeq_succ u (by omega)]
      simp [hdrop, isRSparse_threeLetterSatSeq u (n + 3)]

/-- Canonical `Fin n`-valued version of `threeLetterSatSeq u n`. -/
noncomputable def threeLetterSatSeqFin {β : Type*} (u : List β) (n : ℕ) : List (Fin n) :=
  (threeLetterSatSeq u n).pmap Fin.mk fun _ hx ↦ threeLetterSatSeq_mem_lt hx

/-- Definitional unfolding of `threeLetterSatSeqFin`. -/
theorem threeLetterSatSeqFin_def {β : Type*} (u : List β) (n : ℕ) :
    threeLetterSatSeqFin u n =
      (threeLetterSatSeq u n).pmap Fin.mk fun _ hx ↦ threeLetterSatSeq_mem_lt hx := by rfl

@[simp, grind =]
theorem map_val_threeLetterSatSeqFin {β : Type*} (u : List β) (n : ℕ) :
    (threeLetterSatSeqFin u n).map Fin.val = threeLetterSatSeq u n := by
  rw [threeLetterSatSeqFin_def, List.map_pmap]; exact List.pmap_eq_self.mpr fun _ _ ↦ rfl

@[simp, grind =]
theorem length_threeLetterSatSeqFin {β : Type*} (u : List β) (n : ℕ) :
    (threeLetterSatSeqFin u n).length = (threeLetterSatSeq u n).length := by
  simp [threeLetterSatSeqFin_def]

theorem isSeqIso_threeLetterSatSeqFin {β : Type*} (u : List β) (n : ℕ) :
    IsSeqIso (threeLetterSatSeqFin u n) (threeLetterSatSeq u n) := by
  rw [← map_val_threeLetterSatSeqFin u n]; exact isSeqIso_map_of_injective Fin.val_injective _

/-! ### 2. Universal Semisaturation of $s[n]$ -/

private lemma isRSparse_two_cons_cyclicWord (L : ℕ) :
    IsRSparse 3 ((2 : Fin 3) :: cyclicWord 3 L) := by
  rw [isRSparse_iff_forall_lt]; intro i j hij hdiff heq
  have hi_val : ∀ k : ℕ, (hk : k < ((2 : Fin 3) :: cyclicWord 3 L).length) →
      (((2 : Fin 3) :: cyclicWord 3 L)[k]'hk).1 = (k + 2) % 3 := fun k hk ↦ by
    rcases k with _ | k
    · rfl
    · simp only [List.length_cons, length_cyclicWord] at hk
      simp only [List.getElem_cons_succ, getElem_cyclicWord]; omega
  have heq_val := congrArg Fin.val heq
  simp only [Fin.getElem_fin] at heq_val
  rw [hi_val i.1 i.isLt, hi_val j.1 j.isLt] at heq_val
  have : i.1 < j.1 := hij; have : j.1 - i.1 < 3 := hdiff; omega

private lemma containsSeqCopy_two_cons_threeLetterBlock {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) {x y z : ℕ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ContainsSeqCopy (z :: threeLetterBlock (greedyCyclicLength u) x y z) u := by
  have hpos : 0 < distinctLetterCount u := by omega
  let L := greedyCyclicLength u
  have hiso1 : IsSeqIso ((2 : Fin 3) :: cyclicWord 3 L) (cyclicWord 3 (L + 1)) := by
    simpa [length_cyclicWord] using isSeqIso_cyclicWord_of_isRSparse 3
      (isRSparse_two_cons_cyclicWord L)
  have hc := containsSeqCopy_cyclicWordNat_greedyCyclicLength_add_one
    (distinctLetterCount_pos_iff.mp hpos)
  rw [hdist] at hc
  have hcont_cons : ContainsSeqCopy ((2 : Fin 3) :: cyclicWord 3 L) u :=
    (ContainsSeqCopy.congr_left hiso1).mpr
      ((ContainsSeqCopy.congr_left (isSeqIso_cyclicWord_cyclicWordNat 3 (L + 1))).mpr hc)
  change ContainsSeqCopy (((2 : Fin 3) :: cyclicWord 3 L).map (threeLetterSubst x y z)) u
  exact (containsSeqCopy_map_of_injOn
    (fun _ _ _ _ h ↦ injective_threeLetterSubst hxy hxz hyz h)).mpr hcont_cons

private lemma containsSeqCopy_threeLetterBlock_append_missing {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) {x y z : ℕ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ContainsSeqCopy
      (threeLetterBlock (greedyCyclicLength u) x y z ++
        [threeLetterSubst x y z ⟨greedyCyclicLength u % 3, Nat.mod_lt _ (by omega)⟩]) u := by
  let L := greedyCyclicLength u
  have hmap : threeLetterBlock L x y z ++
      [threeLetterSubst x y z ⟨L % 3, Nat.mod_lt _ (by omega)⟩] =
      threeLetterBlock (L + 1) x y z := by simp [threeLetterBlock, cyclicWord_succ]
  rw [hmap]
  have hc := containsSeqCopy_cyclicWordNat_greedyCyclicLength_add_one
    (distinctLetterCount_pos_iff.mp (by omega : 0 < distinctLetterCount u))
  rw [hdist] at hc
  exact (ContainsSeqCopy.congr_left (isSeqIso_threeLetterBlock hxy hxz hyz)).mp
    ((ContainsSeqCopy.congr_left (isSeqIso_cyclicWord_cyclicWordNat 3 (L + 1))).mpr hc)

private lemma isSeqSaturated_threeLetterBlock {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) {x y z : ℕ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    IsSeqSaturated ({x, y, z} : Set ℕ) u (threeLetterBlock (greedyCyclicLength u) x y z) := by
  have hpos : 0 < distinctLetterCount u := by omega
  have : NeZero (distinctLetterCount u) := ⟨Nat.ne_of_gt hpos⟩
  let L := greedyCyclicLength u
  let f := threeLetterSubst x y z
  have hf : Function.Injective f := injective_threeLetterSubst hxy hxz hyz
  have hsat0 : IsSeqSaturated Set.univ u (cyclicWord 3 L) := by
    have hs := isSeqSaturated_greedyCyclicWord (distinctLetterCount_pos_iff.mp hpos)
    rw [greedyCyclicWord_eq_cyclicWord u] at hs
    let e : Fin (distinctLetterCount u) ≃ Fin 3 := finCongr hdist
    have hmap : (cyclicWord (distinctLetterCount u) L).map e = cyclicWord 3 L :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp [getElem_cyclicWord, e, hdist]
    exact hmap ▸ hs.map_equiv e (by simp)
  refine ⟨⟨hsat0.1.1.map_of_injOn (fun _ _ _ _ h ↦ hf h), ?_, ?_⟩,
    (avoidsSeq_map_of_injOn (fun _ _ _ _ h ↦ hf h)).mpr hsat0.2⟩
  · intro w hw; rw [threeLetterBlock, List.mem_map] at hw; obtain ⟨t, _, rfl⟩ := hw
    fin_cases t <;> simp
  · intro i a ha
    obtain ⟨t, rfl⟩ : ∃ t : Fin 3, f t = a := by
      rcases ha with rfl | rfl | rfl <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
    let i₀ : Fin ((cyclicWord 3 L).length + 1) := ⟨i.1, by simpa [threeLetterBlock] using i.isLt⟩
    have hmap : (insertAt (cyclicWord 3 L) i₀ t).map f =
        insertAt (threeLetterBlock L x y z) i (f t) := by
      simp only [insertAt_def, threeLetterBlock, List.map_append, List.map_cons, List.map_take,
        List.map_drop, i₀]; rfl
    have hinj : Set.InjOn f {w | w ∈ insertAt (cyclicWord 3 L) i₀ t} := fun _ _ _ _ h ↦ hf h
    rcases hsat0.1.2.2 i₀ t trivial with hnot_sp | hcont
    · exact Or.inl fun hsp ↦ hnot_sp (hsp.of_isSeqIso (hmap ▸ (isSeqIso_of_injOn hinj).symm))
    · exact Or.inr (by rw [← hmap, containsSeqCopy_map_of_injOn hinj]; exact hcont)

private lemma sublist_cons_insertAt_append {α : Type*} {p b : List α}
    {i : Fin ((p ++ b).length + 1)} {a : α} (hi : i.1 ≤ p.length) :
    a :: b <+ insertAt (p ++ b) i a := by
  rw [show i = ⟨i.1, i.isLt⟩ from rfl,
    insertAt_append_left (s₁ := p) (s₂ := b) (i := ⟨i.1, Nat.lt_succ_of_le hi⟩) a, insertAt_def]
  exact List.singleton_append.symm ▸
    ((List.cons_sublist_cons.mpr (List.nil_sublist _)).trans
      (List.sublist_append_right _ _)).append (List.Sublist.refl b)

private lemma sublist_concat_insertAt_append {α : Type*} {s q : List α}
    {i : Fin ((s ++ q).length + 1)} {a : α} (hi : s.length ≤ i.1) :
    s ++ [a] <+ insertAt (s ++ q) i a := by
  let j : Fin (q.length + 1) := ⟨i.1 - s.length, by have := i.isLt; simp at this; omega⟩
  rw [show i = ⟨s.length + j.1, by simp; omega⟩ by ext; simp [j]; omega,
    insertAt_append_right (s₁ := s) (s₂ := q) (i := j) a, insertAt_def]
  exact (List.Sublist.refl s).append
    ((List.cons_sublist_cons.mpr (List.nil_sublist _)).trans (List.sublist_append_right _ _))

private lemma semisat_and_append_of_three_le {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (hL : 3 ≤ greedyCyclicLength u) :
    ∀ n : ℕ, 3 ≤ n →
      IsSeqSemisaturated (Set.Iio n) u (threeLetterSatSeq u n) ∧
        ∀ a < n,
          a ≠ ((threeLetterSatSeq u n)[(threeLetterSatSeq u n).length - 2]?).getD 0 →
          a ≠ ((threeLetterSatSeq u n)[(threeLetterSatSeq u n).length - 1]?).getD 0 →
          ContainsSeqCopy (threeLetterSatSeq u n ++ [a]) u := by
  intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    have hsat3 : IsSeqSaturated (Set.Iio 3) u (threeLetterSatSeq u 3) := by
      have hset : ({0, 1, 2} : Set ℕ) = Set.Iio 3 := by ext m; simp; omega
      rw [← hset, threeLetterSatSeq_three, ← threeLetterBlock_zero_one_two]
      exact isSeqSaturated_threeLetterBlock hdist (by omega) (by omega) (by omega)
    refine ⟨hsat3.1, fun a ha hx hy ↦ ?_⟩
    rw [threeLetterSatSeq_three] at hx hy ⊢
    have hlen := length_cyclicWordNat 3 (greedyCyclicLength u)
    rw [List.getElem?_eq_getElem (by rw [hlen]; omega), Option.getD_some,
      getElem_cyclicWordNat, hlen] at hx hy
    rw [show a = greedyCyclicLength u % 3 by omega, ← cyclicWordNat_succ]
    have hc := containsSeqCopy_cyclicWordNat_greedyCyclicLength_add_one
      (distinctLetterCount_pos_iff.mp (by omega : 0 < distinctLetterCount u))
    rwa [hdist] at hc
  | succ k ih =>
    have hn3 : 3 ≤ 3 + k := by omega
    obtain ⟨ih_sat, ih_app⟩ := ih hn3
    let m := 3 + k
    rw [show 3 + (k + 1) = m + 1 by omega]
    have hprev_len : 3 ≤ (threeLetterSatSeq u m).length := by
      rw [length_threeLetterSatSeq u hn3]; omega
    let prev := threeLetterSatSeq u m; let L := greedyCyclicLength u
    let x := prev[prev.length - 2]'(by dsimp [prev]; omega)
    let y := prev[prev.length - 1]'(by dsimp [prev]; omega)
    have hx_getD : (prev[prev.length - 2]?).getD 0 = x := by
      rw [List.getElem?_eq_getElem (by dsimp [prev]; omega), Option.getD_some]
    have hy_getD : (prev[prev.length - 1]?).getD 0 = y := by
      rw [List.getElem?_eq_getElem (by dsimp [prev]; omega), Option.getD_some]
    have hxy : x ≠ y := (isRSparse_iff_forall_lt.mp (isRSparse_threeLetterSatSeq u m))
      ⟨prev.length - 2, by dsimp [prev]; omega⟩ ⟨prev.length - 1, by dsimp [prev]; omega⟩
      (by change prev.length - 2 < prev.length - 1; dsimp [prev]; omega)
      (by change (prev.length - 1) - (prev.length - 2) < 3; dsimp [prev]; omega)
    have hxz : x ≠ m := ne_of_lt (threeLetterSatSeq_mem_lt (List.getElem_mem _))
    have hyz : y ≠ m := ne_of_lt (threeLetterSatSeq_mem_lt (List.getElem_mem _))
    let P := prev.take (prev.length - 2); let B := threeLetterBlock L x y m
    let Q := ((cyclicWord 3 L).drop 2).map (threeLetterSubst x y m)
    have hnext_PB : threeLetterSatSeq u (m + 1) = P ++ B :=
      threeLetterSatSeq_succ_eq_take_append_block (by omega) hn3
    have hnext_prevQ : threeLetterSatSeq u (m + 1) = prev ++ Q := by
      rw [threeLetterSatSeq_succ u hn3]; dsimp only; rw [hx_getD, hy_getD]
    have hnext_len_PB : (threeLetterSatSeq u (m + 1)).length = P.length + B.length := by
      rw [hnext_PB, List.length_append]
    have hB_sat := isSeqSaturated_threeLetterBlock (u := u) hdist hxy hxz hyz
    have hins_B : ∀ (i : Fin ((threeLetterSatSeq u (m + 1)).length + 1)) (a : ℕ),
        P.length ≤ i.1 → a ∈ ({x, y, m} : Set ℕ) →
        ¬ IsRSparse 3 (insertAt (threeLetterSatSeq u (m + 1)) i a) ∨
          ContainsSeqCopy (insertAt (threeLetterSatSeq u (m + 1)) i a) u := fun i a hi_ge haB ↦ by
      let j : Fin (B.length + 1) := ⟨i.1 - P.length, by have := i.isLt; omega⟩
      have hins_eq : insertAt (threeLetterSatSeq u (m + 1)) i a = P ++ insertAt B j a := by
        simpa [insertAt_def, hnext_PB, j, Nat.add_sub_of_le hi_ge] using
          insertAt_append_right (s₁ := P) (s₂ := B) (i := j) a
      rw [hins_eq]
      rcases hB_sat.1.2.2 j a haB with hnot_sp | hcont
      · rw [hdist] at hnot_sp; exact Or.inl fun hsp ↦ hnot_sp (by simpa using hsp.drop P.length)
      · exact Or.inr (hcont.mono_sublist (List.sublist_append_right P _))
    refine ⟨⟨by rw [hdist]; exact isRSparse_threeLetterSatSeq u (m + 1),
      fun a ha ↦ threeLetterSatSeq_mem_lt ha, fun i a ha ↦ ?_⟩, fun a ha_lt hx_ne hy_ne ↦ ?_⟩
    · rw [hdist]; have ha_lt : a < m + 1 := ha
      by_cases ham : a = m
      · rw [ham]
        by_cases hiP : P.length ≤ i.1
        · exact hins_B i m hiP (by simp)
        · right
          let i' : Fin ((P ++ B).length + 1) :=
            ⟨i.1, by have := i.isLt; simp [hnext_len_PB] at *; omega⟩
          have hins_eq : insertAt (threeLetterSatSeq u (m + 1)) i m = insertAt (P ++ B) i' m := by
            simp [insertAt_def, hnext_PB, i']
          rw [hins_eq]
          exact (containsSeqCopy_two_cons_threeLetterBlock hdist hxy hxz hyz).mono_sublist
            (sublist_cons_insertAt_append (Nat.le_of_not_ge hiP))
      · have ha_m : a < m := by omega
        by_cases hi_prev : i.1 ≤ prev.length
        · let j : Fin (prev.length + 1) := ⟨i.1, Nat.lt_succ_of_le hi_prev⟩
          have hins_eq : insertAt (threeLetterSatSeq u (m + 1)) i a = insertAt prev j a ++ Q := by
            simpa [insertAt_def, hnext_prevQ, j] using
              insertAt_append_left (s₁ := prev) (s₂ := Q) (i := j) a
          rw [hins_eq]
          rcases ih_sat.2.2 j a ha_m with hnot_sp | hcont
          · rw [hdist] at hnot_sp
            exact Or.inl fun hsp ↦ hnot_sp (by simpa using hsp.take (insertAt prev j a).length)
          · exact Or.inr (hcont.mono_sublist (List.sublist_append_left _ Q))
        · have hi_gt : prev.length < i.1 := Nat.lt_of_not_ge hi_prev
          have hP_len : P.length = prev.length - 2 :=
            List.length_take_of_le (by dsimp [prev]; omega)
          by_cases haxy : a = x ∨ a = y
          · rcases haxy with rfl | rfl <;> exact hins_B i _ (by omega) (by simp)
          · push Not at haxy; right
            have hnext_len_prevQ :
                (threeLetterSatSeq u (m + 1)).length = prev.length + Q.length := by
              rw [hnext_prevQ, List.length_append]
            let i' : Fin ((prev ++ Q).length + 1) := ⟨i.1, by have := i.isLt; simp; omega⟩
            have hins_eq : insertAt (threeLetterSatSeq u (m + 1)) i a =
                insertAt (prev ++ Q) i' a := by simp [insertAt_def, hnext_prevQ, i']
            rw [hins_eq]
            exact (ih_app a ha_m (hx_getD.symm ▸ haxy.1) (hy_getD.symm ▸ haxy.2)).mono_sublist
              (sublist_concat_insertAt_append (le_of_lt hi_gt))
    · have hB_len : B.length = L := length_threeLetterBlock L x y m
      have hL3 : 3 ≤ L := hL
      have hlast : ∀ c ∈ ({1, 2} : Set ℕ),
          ((threeLetterSatSeq u (m + 1))[(threeLetterSatSeq u (m + 1)).length - c]?).getD 0 =
            threeLetterSubst x y m ⟨(L - c) % 3, Nat.mod_lt _ (by omega)⟩ := fun c hc ↦ by
        rcases hc with rfl | rfl
        · rw [hnext_PB, List.length_append, hB_len, List.getElem?_append_right (by omega),
            show P.length + L - 1 - P.length = L - 1 by omega,
            List.getElem?_eq_getElem (by rw [hB_len]; omega), Option.getD_some]
          exact getElem_threeLetterBlock L x y m _ (by omega)
        · rw [hnext_PB, List.length_append, hB_len, List.getElem?_append_right (by omega),
            show P.length + L - 2 - P.length = L - 2 by omega,
            List.getElem?_eq_getElem (by rw [hB_len]; omega), Option.getD_some]
          exact getElem_threeLetterBlock L x y m _ (by omega)
      rw [hlast 2 (by simp)] at hx_ne; rw [hlast 1 (by simp)] at hy_ne
      by_cases ha_mem : a = x ∨ a = y ∨ a = m
      · obtain ⟨t, rfl⟩ : ∃ t : Fin 3, threeLetterSubst x y m t = a := by
          rcases ha_mem with rfl | rfl | rfl <;>
            first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
        have ht1 : t.1 ≠ (L - 2) % 3 := fun h ↦ hx_ne (congrArg _ (Fin.ext h))
        have ht2 : t.1 ≠ (L - 1) % 3 := fun h ↦ hy_ne (congrArg _ (Fin.ext h))
        have ha_eq : threeLetterSubst x y m t =
            threeLetterSubst x y m ⟨L % 3, Nat.mod_lt _ (by omega)⟩ := by
          congr 1; ext; dsimp only
          have ht_lt := t.isLt
          have hmod_cases : L % 3 = 0 ∨ L % 3 = 1 ∨ L % 3 = 2 := by omega
          rcases hmod_cases with hm | hm | hm
          · have h1 : (L - 2) % 3 = 1 := by omega
            have h2 : (L - 1) % 3 = 2 := by omega
            omega
          · have h1 : (L - 2) % 3 = 2 := by omega
            have h2 : (L - 1) % 3 = 0 := by omega
            omega
          · have h1 : (L - 2) % 3 = 0 := by omega
            have h2 : (L - 1) % 3 = 1 := by omega
            omega
        rw [hnext_PB, List.append_assoc, ha_eq]
        exact (containsSeqCopy_threeLetterBlock_append_missing hdist hxy hxz hyz).mono_sublist
          (List.sublist_append_right P _)
      · push Not at ha_mem
        have hsub : prev ++ [a] <+ threeLetterSatSeq u (m + 1) ++ [a] :=
          hnext_prevQ ▸ (List.sublist_append_left prev Q).append (List.Sublist.refl [a])
        exact (ih_app a (by omega) (hx_getD.symm ▸ ha_mem.1)
          (hy_getD.symm ▸ ha_mem.2.1)).mono_sublist hsub

private lemma isSeqIso_of_length_three_distinct {α β : Type*} {s : List α} {u : List β}
    (hs_len : s.length = 3) (hs_nd : s.Nodup)
    (hu_len : u.length = 3) (hu_dist : distinctLetterCount u = 3) :
    IsSeqIso u s := by
  have hu_nd : u.Nodup := by
    classical
    have hd_len : u.dedup.length = u.length := by
      rw [← distinctLetterCount_eq_dedup_length, hu_dist, hu_len]
    exact List.Sublist.eq_of_length (List.dedup_sublist u) hd_len ▸ List.nodup_dedup u
  have hlen : u.length = s.length := hu_len.trans hs_len.symm
  refine ⟨hlen, fun i j ↦ ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩⟩
  · exact congrArg (fun k : Fin u.length ↦ s[Fin.cast hlen k])
      (List.nodup_iff_injective_getElem.mp hu_nd heq)
  · have hij := (List.nodup_iff_injective_getElem.mp hs_nd) heq
    exact congrArg (fun k : Fin u.length ↦ u[k]) (Fin.ext (by simpa using congrArg Fin.val hij))

/-- For every pattern `u` with three distinct letters and every `n : ℕ`, `threeLetterSatSeq u n`
is `u`-semisaturated over `{0, …, n - 1}`. -/
theorem isSeqSemisaturated_threeLetterSatSeq {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (n : ℕ) :
    IsSeqSemisaturated (Set.Iio n) u (threeLetterSatSeq u n) := by
  match n with
  | 0 => exact ⟨by rw [hdist]; simp, by simp, fun _ _ ha ↦ by simp at ha⟩
  | 1 =>
    refine ⟨by rw [hdist]; exact isRSparse_threeLetterSatSeq u 1,
      fun a ha ↦ threeLetterSatSeq_mem_lt ha, fun i a ha ↦ Or.inl ?_⟩
    have ha0 : a = 0 := by simp at ha; omega
    subst ha0
    have hi_lt : i.1 < 2 := by simpa [threeLetterSatSeq_one] using i.isLt
    rw [hdist, insertAt_def]; generalize i.1 = k at hi_lt ⊢
    rw [threeLetterSatSeq_one, isRSparse_iff_nodup_of_length_le (by simp; omega)]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> decide
  | 2 =>
    refine ⟨by rw [hdist]; exact isRSparse_threeLetterSatSeq u 2,
      fun a ha ↦ threeLetterSatSeq_mem_lt ha, fun i a ha ↦ Or.inl ?_⟩
    have ha01 : a = 0 ∨ a = 1 := by simp at ha; omega
    have hi_lt : i.1 < 3 := by simpa [threeLetterSatSeq_two] using i.isLt
    rw [hdist, insertAt_def]; generalize i.1 = k at hi_lt ⊢
    rw [threeLetterSatSeq_two, isRSparse_iff_nodup_of_length_le (by simp; omega)]
    rcases ha01 with rfl | rfl <;> rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2)
      with rfl | rfl | rfl <;> decide
  | n + 3 =>
    by_cases hL : 3 ≤ greedyCyclicLength u
    · exact (semisat_and_append_of_three_le hdist hL (n + 3) (by omega)).1
    · have hL2 : greedyCyclicLength u = 2 := by
        have := distinctLetterCount_sub_one_le_greedyCyclicLength u; omega
      have hu_len : u.length = 3 := by
        have := distinctLetterCount_le_length u; have := length_le_greedyCyclicLength_add_one u
        omega
      have hseq_eq : threeLetterSatSeq u (n + 3) = [0, 1] := by
        induction n with
        | zero => rw [Nat.zero_add, threeLetterSatSeq_three, hL2, cyclicWordNat_def]; decide
        | succ k ih =>
          rw [show k + 1 + 3 = (k + 3) + 1 by omega, threeLetterSatSeq_succ u (by omega)]
          have hdrop : (cyclicWord 3 (greedyCyclicLength u)).drop 2 = [] := by
            rw [hL2, cyclicWord_def]; decide
          simp [hdrop, ih]
      rw [hseq_eq]
      refine ⟨by rw [hdist, isRSparse_iff_nodup_of_length_le (by simp)]; decide,
        fun a ha ↦ by
          simp only [Set.mem_Iio, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; omega,
        fun i a ha ↦ ?_⟩
      rw [hdist]
      by_cases ha01 : a = 0 ∨ a = 1
      · left; rw [isRSparse_iff_nodup_of_length_le (by simp)]
        rcases ha01 with rfl | rfl <;> fin_cases i <;> decide
      · right; push Not at ha01
        have hnd : (insertAt ([0, 1] : List ℕ) i a).Nodup := by
          fin_cases i <;> simp [insertAt_def, ha01.1, ha01.2, Ne.symm ha01.1, Ne.symm ha01.2]
        exact ⟨insertAt [0, 1] i a, List.Sublist.refl _,
          isSeqIso_of_length_three_distinct (by simp) hnd hu_len hdist⟩

/-- `Fin n`-alphabet formulation of universal `u`-semisaturation for `threeLetterSatSeqFin u n`. -/
theorem isSeqSemisaturated_threeLetterSatSeqFin {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (n : ℕ) :
    IsSeqSemisaturated Set.univ u (threeLetterSatSeqFin u n) := by
  have hs := isSeqSemisaturated_threeLetterSatSeq hdist n
  refine ⟨(hs.1).of_isSeqIso (isSeqIso_threeLetterSatSeqFin u n).symm, fun _ _ ↦ trivial,
    fun i a _ ↦ ?_⟩
  let i₀ : Fin ((threeLetterSatSeq u n).length + 1) := ⟨i.1, by simpa using i.isLt⟩
  have hmap : (insertAt (threeLetterSatSeqFin u n) i a).map Fin.val =
      insertAt (threeLetterSatSeq u n) i₀ a.1 := by
    simp [insertAt_def, List.map_take, List.map_drop, i₀]
  have hinj : Set.InjOn (Fin.val : Fin n → ℕ) {w | w ∈ insertAt (threeLetterSatSeqFin u n) i a} :=
    fun _ _ _ _ h ↦ Fin.val_injective h
  rcases hs.2.2 i₀ a.1 a.isLt with hnot_sp | hcont
  · exact Or.inl fun hsp ↦ hnot_sp (hmap ▸ hsp.map_of_injOn hinj)
  · exact Or.inr (by rwa [← containsSeqCopy_map_of_injOn hinj, hmap])

/-! ### 3. Pair-Transition Counters and Greedy Cyclic Length Formula -/

/-- Count of consecutive index pairs `i, i + 1` in `u` matching `(a, b)`, `(b, c)`, or `(c, a)`. -/
noncomputable def cyclicPairCountAux {β : Type*} (a b c : β) (u : List β) : ℕ :=
  Set.ncard {i : Fin (u.length - 1) |
    (u[i.1]'(by omega) = a ∧ u[i.1 + 1]'(by omega) = b) ∨
      (u[i.1]'(by omega) = b ∧ u[i.1 + 1]'(by omega) = c) ∨
      (u[i.1]'(by omega) = c ∧ u[i.1 + 1]'(by omega) = a)}

/-- Definitional unfolding of `cyclicPairCountAux`. -/
theorem cyclicPairCountAux_def {β : Type*} (a b c : β) (u : List β) :
    cyclicPairCountAux a b c u =
      Set.ncard {i : Fin (u.length - 1) |
        (u[i.1]'(by omega) = a ∧ u[i.1 + 1]'(by omega) = b) ∨
          (u[i.1]'(by omega) = b ∧ u[i.1 + 1]'(by omega) = c) ∨
          (u[i.1]'(by omega) = c ∧ u[i.1 + 1]'(by omega) = a)} := by rfl

/-- Forward cyclic consecutive-pair counter $f_0(u)$ relative to `(u[0], u[1], u[2])`. -/
noncomputable def cyclicForwardCount {β : Type*} (u : List β) : ℕ :=
  if h : 3 ≤ u.length then
    cyclicPairCountAux (u[0]'(by omega)) (u[1]'(by omega)) (u[2]'(by omega)) u
  else 0

/-- Definitional unfolding of `cyclicForwardCount`. -/
theorem cyclicForwardCount_def {β : Type*} (u : List β) :
    cyclicForwardCount u =
      if h : 3 ≤ u.length then
        cyclicPairCountAux (u[0]'(by omega)) (u[1]'(by omega)) (u[2]'(by omega)) u
      else 0 := by rfl

/-- Backward cyclic consecutive-pair counter $f_1(u)$ relative to `(u[0], u[1], u[2])`. -/
noncomputable def cyclicBackwardCount {β : Type*} (u : List β) : ℕ :=
  if h : 3 ≤ u.length then
    cyclicPairCountAux (u[0]'(by omega)) (u[2]'(by omega)) (u[1]'(by omega)) u
  else 0

/-- Definitional unfolding of `cyclicBackwardCount`. -/
theorem cyclicBackwardCount_def {β : Type*} (u : List β) :
    cyclicBackwardCount u =
      if h : 3 ≤ u.length then
        cyclicPairCountAux (u[0]'(by omega)) (u[2]'(by omega)) (u[1]'(by omega)) u
      else 0 := by rfl

/-- Consecutive equal-letter pair counter $f_2(u)$. -/
noncomputable def equalPairCount {β : Type*} (u : List β) : ℕ :=
  Set.ncard {i : Fin (u.length - 1) | u[i.1]'(by omega) = u[i.1 + 1]'(by omega)}

/-- Definitional unfolding of `equalPairCount`. -/
theorem equalPairCount_def {β : Type*} (u : List β) :
    equalPairCount u =
      Set.ncard {i : Fin (u.length - 1) | u[i.1]'(by omega) = u[i.1 + 1]'(by omega)} := by rfl

private lemma ncard_fin_pred_eq_card_filter {m : ℕ} (P : Fin m → Prop) [DecidablePred P] :
    Set.ncard {i : Fin m | P i} = (Finset.univ.filter P).card := by
  have heq : ({i : Fin m | P i} : Set (Fin m)) = ↑(Finset.univ.filter P) := by ext i; simp
  rw [heq, Set.ncard_coe_finset]

private lemma ncard_fin_congr {m n : ℕ} (hm : m = n) {P : Fin m → Prop} {Q : Fin n → Prop}
    (hPQ : ∀ i : Fin m, P i ↔ Q (finCongr hm i)) :
    Set.ncard {i : Fin m | P i} = Set.ncard {j : Fin n | Q j} := by
  subst hm; congr 1; ext i; exact hPQ i

private lemma nodup_three_iff {β : Type*} {a b c : β} :
    [a, b, c].Nodup ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simp [List.nodup_cons, and_assoc]

private lemma cyclicForwardCount_of_three_le {β : Type*} {u : List β} (hlen : 3 ≤ u.length) :
    cyclicForwardCount u =
      cyclicPairCountAux (u[0]'(by omega)) (u[1]'(by omega)) (u[2]'(by omega)) u := by
  rw [cyclicForwardCount_def]; split_ifs; rfl

private lemma cyclicBackwardCount_of_three_le {β : Type*} {u : List β} (hlen : 3 ≤ u.length) :
    cyclicBackwardCount u =
      cyclicPairCountAux (u[0]'(by omega)) (u[2]'(by omega)) (u[1]'(by omega)) u := by
  rw [cyclicBackwardCount_def]; split_ifs; rfl

private lemma cyclicForwardCount_congr {β γ : Type*} {u : List β} {w : List γ}
    (hiso : IsSeqIso u w) : cyclicForwardCount u = cyclicForwardCount w := by
  have hlen := hiso.length_eq
  rw [cyclicForwardCount_def, cyclicForwardCount_def]
  by_cases h3 : 3 ≤ u.length
  · have h3' : 3 ≤ w.length := hlen ▸ h3
    simp only [h3, h3', ↓reduceDIte, cyclicPairCountAux_def]
    refine ncard_fin_congr (by omega) fun i ↦ ?_
    have h0 : u[i.1]'(by omega) = u[0]'(by omega) ↔ w[i.1]'(by omega) = w[0]'(by omega) :=
      hiso.2 ⟨i.1, by omega⟩ ⟨0, by omega⟩
    have h1 : u[i.1]'(by omega) = u[1]'(by omega) ↔ w[i.1]'(by omega) = w[1]'(by omega) :=
      hiso.2 ⟨i.1, by omega⟩ ⟨1, by omega⟩
    have h2 : u[i.1]'(by omega) = u[2]'(by omega) ↔ w[i.1]'(by omega) = w[2]'(by omega) :=
      hiso.2 ⟨i.1, by omega⟩ ⟨2, by omega⟩
    have h0' : u[i.1 + 1]'(by omega) = u[0]'(by omega) ↔ w[i.1 + 1]'(by omega) = w[0]'(by omega) :=
      hiso.2 ⟨i.1 + 1, by omega⟩ ⟨0, by omega⟩
    have h1' : u[i.1 + 1]'(by omega) = u[1]'(by omega) ↔ w[i.1 + 1]'(by omega) = w[1]'(by omega) :=
      hiso.2 ⟨i.1 + 1, by omega⟩ ⟨1, by omega⟩
    have h2' : u[i.1 + 1]'(by omega) = u[2]'(by omega) ↔ w[i.1 + 1]'(by omega) = w[2]'(by omega) :=
      hiso.2 ⟨i.1 + 1, by omega⟩ ⟨2, by omega⟩
    simp only [finCongr_apply, Fin.val_cast]
    rw [h0, h1, h2, h0', h1', h2']
  · have h3' : ¬ 3 ≤ w.length := hlen ▸ h3
    simp [h3, h3']

private lemma cyclicBackwardCount_congr {β γ : Type*} {u : List β} {w : List γ}
    (hiso : IsSeqIso u w) : cyclicBackwardCount u = cyclicBackwardCount w := by
  have hlen := hiso.length_eq
  rw [cyclicBackwardCount_def, cyclicBackwardCount_def]
  by_cases h3 : 3 ≤ u.length
  · have h3' : 3 ≤ w.length := hlen ▸ h3
    simp only [h3, h3', ↓reduceDIte, cyclicPairCountAux_def]
    refine ncard_fin_congr (by omega) fun i ↦ ?_
    have h0 : u[i.1]'(by omega) = u[0]'(by omega) ↔ w[i.1]'(by omega) = w[0]'(by omega) :=
      hiso.2 ⟨i.1, by omega⟩ ⟨0, by omega⟩
    have h1 : u[i.1]'(by omega) = u[1]'(by omega) ↔ w[i.1]'(by omega) = w[1]'(by omega) :=
      hiso.2 ⟨i.1, by omega⟩ ⟨1, by omega⟩
    have h2 : u[i.1]'(by omega) = u[2]'(by omega) ↔ w[i.1]'(by omega) = w[2]'(by omega) :=
      hiso.2 ⟨i.1, by omega⟩ ⟨2, by omega⟩
    have h0' : u[i.1 + 1]'(by omega) = u[0]'(by omega) ↔ w[i.1 + 1]'(by omega) = w[0]'(by omega) :=
      hiso.2 ⟨i.1 + 1, by omega⟩ ⟨0, by omega⟩
    have h1' : u[i.1 + 1]'(by omega) = u[1]'(by omega) ↔ w[i.1 + 1]'(by omega) = w[1]'(by omega) :=
      hiso.2 ⟨i.1 + 1, by omega⟩ ⟨1, by omega⟩
    have h2' : u[i.1 + 1]'(by omega) = u[2]'(by omega) ↔ w[i.1 + 1]'(by omega) = w[2]'(by omega) :=
      hiso.2 ⟨i.1 + 1, by omega⟩ ⟨2, by omega⟩
    simp only [finCongr_apply, Fin.val_cast]
    rw [h0, h1, h2, h0', h1', h2']
  · have h3' : ¬ 3 ≤ w.length := hlen ▸ h3
    simp [h3, h3']

private lemma equalPairCount_congr {β γ : Type*} {u : List β} {w : List γ}
    (hiso : IsSeqIso u w) : equalPairCount u = equalPairCount w := by
  have hlen := hiso.length_eq
  refine ncard_fin_congr (by omega) fun i ↦ ?_
  simp only [finCongr_apply, Fin.val_cast]
  exact hiso.2 ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩

private lemma threeLetterSatSeq_congr {β γ : Type*} {u : List β} {w : List γ}
    (hiso : IsSeqIso u w) : ∀ n : ℕ, threeLetterSatSeq u n = threeLetterSatSeq w n
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => by simp [greedyCyclicLength_congr hiso]
  | n + 4 => by
    have ih := threeLetterSatSeq_congr hiso (n + 3)
    rw [show n + 4 = (n + 3) + 1 by omega, threeLetterSatSeq_succ u (by omega),
      threeLetterSatSeq_succ w (by omega), ih, greedyCyclicLength_congr hiso]

private lemma mem_first_three_of_distinctLetterCount_eq_three {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (hlen : 3 ≤ u.length)
    (hnd : [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup)
    {x : β} (hx : x ∈ u) :
    x = u[0]'(by omega) ∨ x = u[1]'(by omega) ∨ x = u[2]'(by omega) := by
  classical
  let S : Finset β := ([u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)] : List β).toFinset
  have hS_card : S.card = 3 := List.toFinset_card_of_nodup hnd
  have hsub : S ⊆ u.toFinset := fun w hw ↦ by
    simp only [S, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _)
  have hu_card : u.toFinset.card = 3 := by rwa [← distinctLetterCount_eq_toFinset_card]
  have hS_eq : S = u.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hxS : x ∈ S := by rw [hS_eq]; exact List.mem_toFinset.mpr hx
  simpa [S] using hxS

private lemma exists_normFin3 {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (hlen : 3 ≤ u.length)
    (hnd : [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup) :
    ∃ (w : List (Fin 3)) (hw : 3 ≤ w.length),
      IsSeqIso u w ∧ w.length = u.length ∧
      w[0]'(by omega) = 0 ∧ w[1]'(by omega) = 1 ∧ w[2]'(by omega) = 2 := by
  classical
  obtain ⟨hab, hac, hbc⟩ := nodup_three_iff.mp hnd
  let phi : β → Fin 3 := fun x ↦
    if x = u[0]'(by omega) then 0 else if x = u[1]'(by omega) then 1 else 2
  have hval0 : phi (u[0]'(by omega)) = 0 := by simp [phi]
  have hval1 : phi (u[1]'(by omega)) = 1 := by simp [phi, Ne.symm hab]
  have hval2 : phi (u[2]'(by omega)) = 2 := by simp [phi, Ne.symm hac, Ne.symm hbc]
  have hinj : Set.InjOn phi {x | x ∈ u} := fun x hx y hy hxy ↦ by
    rcases mem_first_three_of_distinctLetterCount_eq_three hdist hlen hnd hx with rfl | rfl | rfl
      <;> rcases mem_first_three_of_distinctLetterCount_eq_three hdist hlen hnd hy
        with rfl | rfl | rfl
      <;> simp only [hval0, hval1, hval2] at hxy
      <;> first | rfl | nomatch hxy
  exact ⟨u.map phi, by simp [hlen], isSeqIso_of_injOn hinj, by simp,
    by simp [hval0], by simp [hval1], by simp [hval2]⟩

private lemma fin3_pair_cases (x y : Fin 3) :
    ((x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 2 ∨ x = 2 ∧ y = 0) ↔ (y.1 + 3 - x.1) % 3 = 1) ∧
    ((x = 0 ∧ y = 2 ∨ x = 2 ∧ y = 1 ∨ x = 1 ∧ y = 0) ↔ (y.1 + 3 - x.1) % 3 = 2) ∧
    ((x = y) ↔ (y.1 + 3 - x.1) % 3 = 0) := by
  fin_cases x <;> fin_cases y <;> decide

/-- Every consecutive pair in a three-letter sequence `u` starting with three distinct letters is
either forward-cyclic, backward-cyclic, or equal, so `f_0(u) + f_1(u) + f_2(u) = u.length - 1`. -/
theorem f0_add_f1_add_f2_eq {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (hlen : 3 ≤ u.length)
    (hnd : [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup) :
    cyclicForwardCount u + cyclicBackwardCount u + equalPairCount u = u.length - 1 := by
  obtain ⟨w, hw3, hiso, hlen0, h0, h1, h2⟩ := exists_normFin3 hdist hlen hnd
  rw [cyclicForwardCount_congr hiso, cyclicBackwardCount_congr hiso, equalPairCount_congr hiso,
    ← hlen0, cyclicForwardCount_of_three_le hw3, cyclicBackwardCount_of_three_le hw3, h0, h1, h2,
    cyclicPairCountAux_def, cyclicPairCountAux_def, equalPairCount_def,
    ncard_fin_pred_eq_card_filter, ncard_fin_pred_eq_card_filter, ncard_fin_pred_eq_card_filter]
  let m : Fin (w.length - 1) → ℕ := fun i ↦
    ((w[i.1 + 1]'(by omega)).1 + 3 - (w[i.1]'(by omega)).1) % 3
  have hF0 : Finset.univ.filter (fun i : Fin (w.length - 1) ↦
      (w[i.1]'(by omega) = 0 ∧ w[i.1 + 1]'(by omega) = 1) ∨
        (w[i.1]'(by omega) = 1 ∧ w[i.1 + 1]'(by omega) = 2) ∨
        (w[i.1]'(by omega) = 2 ∧ w[i.1 + 1]'(by omega) = 0)) =
      Finset.univ.filter (fun i ↦ m i = 1) := by
    ext i; simp [(fin3_pair_cases _ _).1, m]
  have hF1 : Finset.univ.filter (fun i : Fin (w.length - 1) ↦
      (w[i.1]'(by omega) = 0 ∧ w[i.1 + 1]'(by omega) = 2) ∨
        (w[i.1]'(by omega) = 2 ∧ w[i.1 + 1]'(by omega) = 1) ∨
        (w[i.1]'(by omega) = 1 ∧ w[i.1 + 1]'(by omega) = 0)) =
      Finset.univ.filter (fun i ↦ m i = 2) := by
    ext i; simp [(fin3_pair_cases _ _).2.1, m]
  have hF2 : Finset.univ.filter (fun i : Fin (w.length - 1) ↦
      w[i.1]'(by omega) = w[i.1 + 1]'(by omega)) =
      Finset.univ.filter (fun i ↦ m i = 0) := by
    ext i; simp [(fin3_pair_cases _ _).2.2, m]
  rw [hF0, hF1, hF2]
  have hdisj12 : Disjoint (Finset.univ.filter fun i ↦ m i = 1)
      (Finset.univ.filter fun i ↦ m i = 2) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hdisj120 : Disjoint
      ((Finset.univ.filter fun i ↦ m i = 1) ∪ (Finset.univ.filter fun i ↦ m i = 2))
      (Finset.univ.filter fun i ↦ m i = 0) := by
    rw [Finset.disjoint_left]; intro i hi h0'
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi h0'
    omega
  have huniv : (Finset.univ.filter fun i ↦ m i = 1) ∪
      (Finset.univ.filter fun i ↦ m i = 2) ∪
      (Finset.univ.filter fun i ↦ m i = 0) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, m]
    omega
  rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj120, huniv]
  simp

private def stepCost (x y : Fin 3) : ℕ :=
  if x = y then 3 else if (y.1 + 3 - x.1) % 3 = 1 then 1 else 2

private lemma stepCost_pos (x y : Fin 3) : 1 ≤ stepCost x y := by
  fin_cases x <;> fin_cases y <;> decide

private lemma add_stepCost_mod_three (p : ℕ) (x y : Fin 3) (hp : p % 3 = x.1) :
    (p + stepCost x y) % 3 = y.1 := by
  fin_cases x <;> fin_cases y <;> dsimp [stepCost] at * <;> omega

private lemma stepCost_le_sub {p q : ℕ} (hpq : p < q) :
    stepCost ⟨p % 3, Nat.mod_lt p (by omega)⟩ ⟨q % 3, Nat.mod_lt q (by omega)⟩ ≤ q - p := by
  dsimp [stepCost]
  split_ifs with h1
  · have : p % 3 = q % 3 := congrArg Fin.val h1; omega
  · omega
  · omega

private lemma sum_range_stepCost_le {d : ℕ} (v : ℕ → Fin 3) (pos : ℕ → ℕ)
    (hmono : ∀ k < d, pos k < pos (k + 1))
    (hmod : ∀ k ≤ d, pos k % 3 = (v k).1) :
    (Finset.range d).sum (fun k ↦ stepCost (v k) (v (k + 1))) ≤ pos d - pos 0 := by
  have hmono_le : ∀ m ≤ d, pos 0 ≤ pos m := fun m hm ↦ by
    induction m with
    | zero => exact le_rfl
    | succ t iht => exact le_trans (iht (by omega)) (le_of_lt (hmono t (by omega)))
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun k hk ↦ hmono k (by omega)) (fun k hk ↦ hmod k (by omega))
      (fun m hm ↦ hmono_le m (by omega))
    have hvd : (⟨pos d % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = v d :=
      Fin.ext (hmod d (by omega))
    have hvd1 : (⟨pos (d + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = v (d + 1) :=
      Fin.ext (hmod (d + 1) (by omega))
    have h2 : stepCost (v d) (v (d + 1)) ≤ pos (d + 1) - pos d := by
      rw [← hvd, ← hvd1]; exact stepCost_le_sub (hmono d (by omega))
    have := hmono_le d (by omega); have := hmono d (by omega); omega

private def greedyPos (v : List (Fin 3)) : ℕ → ℕ
  | 0 => if h : 0 < v.length then (v[0]'h).1 else 0
  | k + 1 =>
    greedyPos v k +
      if h : k + 1 < v.length then stepCost (v[k]'(by omega)) (v[k + 1]'h) else 1

private lemma greedyPos_strictMono (v : List (Fin 3)) : StrictMono (greedyPos v) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  dsimp [greedyPos]; split_ifs with h
  · have := stepCost_pos (v[k]'(by omega)) (v[k + 1]'h); omega
  · omega

private lemma greedyPos_mod_three {v : List (Fin 3)} :
    ∀ k : ℕ, (hk : k < v.length) → greedyPos v k % 3 = (v[k]'hk).1
  | 0, hk => by simp only [greedyPos, hk, ↓reduceDIte]; exact Nat.mod_eq_of_lt (v[0]'hk).isLt
  | k + 1, hk => by
    simp only [greedyPos, hk, ↓reduceDIte]
    exact add_stepCost_mod_three _ _ _ (greedyPos_mod_three k (by omega))

private lemma greedyPos_last_eq_sum {v : List (Fin 3)} (hv : 1 ≤ v.length) :
    greedyPos v (v.length - 1) =
      (v[0]'(by omega)).1 +
        (Finset.univ : Finset (Fin (v.length - 1))).sum
          fun i ↦ stepCost (v[i.1]'(by omega)) (v[i.1 + 1]'(by omega)) := by
  have haux : ∀ d ≤ v.length - 1,
      greedyPos v d = (v[0]'(by omega)).1 + (Finset.range d).sum fun k ↦
        if h : k + 1 < v.length then stepCost (v[k]'(by omega)) (v[k + 1]'h) else 0 := by
    intro d hd
    induction d with
    | zero => simp [greedyPos, show 0 < v.length by omega]
    | succ d ih =>
      have hd1 : d + 1 < v.length := by omega
      rw [Finset.sum_range_succ, ← Nat.add_assoc, ← ih (by omega)]; simp [greedyPos, hd1]
  rw [haux (v.length - 1) le_rfl, ← Fin.sum_univ_eq_sum_range]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [show i.1 + 1 < v.length by omega]

private lemma sublist_cyclicWord_greedy {v : List (Fin 3)} (hv : 1 ≤ v.length) :
    v <+ cyclicWord 3
      ((v[0]'(by omega)).1 + 1 +
        (Finset.univ : Finset (Fin (v.length - 1))).sum
          fun i ↦ stepCost (v[i.1]'(by omega)) (v[i.1 + 1]'(by omega))) := by
  let M := (v[0]'(by omega)).1 + 1 +
    (Finset.univ : Finset (Fin (v.length - 1))).sum
      fun i ↦ stepCost (v[i.1]'(by omega)) (v[i.1 + 1]'(by omega))
  have hlast : greedyPos v (v.length - 1) + 1 = M := by rw [greedyPos_last_eq_sum hv]; omega
  have hlt_M : ∀ i : Fin v.length, greedyPos v i.1 < M := fun i ↦ by
    have := (greedyPos_strictMono v).monotone (by omega : i.1 ≤ v.length - 1); omega
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  refine ⟨OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨greedyPos v i.1, by rw [length_cyclicWord]; exact hlt_M i⟩)
    (fun i j hij ↦ (greedyPos_strictMono v) hij), fun i ↦ ?_⟩
  change v[i.1] = (cyclicWord 3 M)[greedyPos v i.1]'_
  rw [getElem_cyclicWord]
  exact Fin.ext (greedyPos_mod_three i.1 i.isLt).symm

private lemma stepCost_map_fin3 (va vb vc x y : Fin 3)
    (hvab : va ≠ vb) (hvac : va ≠ vc) (hvbc : vb ≠ vc) :
    let σ : Fin 3 → Fin 3 := fun t ↦ if t = 0 then va else if t = 1 then vb else vc
    stepCost (σ x) (σ y) =
      if (vb.1 + 3 - va.1) % 3 = 1 then
        1 + (if (y.1 + 3 - x.1) % 3 = 2 then 1 else 0) + 2 * (if x = y then 1 else 0)
      else
        1 + (if (y.1 + 3 - x.1) % 3 = 1 then 1 else 0) + 2 * (if x = y then 1 else 0) := by
  fin_cases va <;> fin_cases vb <;> fin_cases vc <;> fin_cases x <;> fin_cases y <;>
    simp_all [stepCost]

private lemma sum_stepCost_normFin3 {w v : List (Fin 3)} (hlen : 3 ≤ w.length)
    (hw0 : w[0]'(by omega) = 0) (hw1 : w[1]'(by omega) = 1) (hw2 : w[2]'(by omega) = 2)
    (hiso : IsSeqIso w v) :
    have _ : w.length = v.length := hiso.length_eq
    ((Finset.univ : Finset (Fin (w.length - 1))).sum
        fun i ↦ stepCost (v[i.1]'(by omega)) (v[i.1 + 1]'(by omega))) =
      if ((v[1]'(by omega)).1 + 3 - (v[0]'(by omega)).1) % 3 = 1 then
        (w.length - 1) + cyclicBackwardCount w + 2 * equalPairCount w
      else
        (w.length - 1) + cyclicForwardCount w + 2 * equalPairCount w := by
  intro hv_len
  let va := v[0]'(by omega); let vb := v[1]'(by omega); let vc := v[2]'(by omega)
  have hvab : va ≠ vb := fun h ↦ by
    have := (hiso.2 ⟨0, by omega⟩ ⟨1, by omega⟩).mpr h; simp [hw0, hw1] at this
  have hvac : va ≠ vc := fun h ↦ by
    have := (hiso.2 ⟨0, by omega⟩ ⟨2, by omega⟩).mpr h; simp [hw0, hw2] at this
  have hvbc : vb ≠ vc := fun h ↦ by
    have := (hiso.2 ⟨1, by omega⟩ ⟨2, by omega⟩).mpr h; simp [hw1, hw2] at this
  let σ : Fin 3 → Fin 3 := fun t ↦ if t = 0 then va else if t = 1 then vb else vc
  have hv_eq : ∀ k : Fin w.length, v[k.1]'(hv_len ▸ k.isLt) = σ (w[k.1]'k.isLt) := fun k ↦ by
    rcases (show w[k.1] = 0 ∨ w[k.1] = 1 ∨ w[k.1] = 2 by
      generalize w[k.1] = t; fin_cases t <;> simp) with hk | hk | hk
    · rw [hk]; exact (hiso.2 k ⟨0, by omega⟩).mp (hk.trans hw0.symm)
    · rw [hk]; exact (hiso.2 k ⟨1, by omega⟩).mp (hk.trans hw1.symm)
    · rw [hk]; exact (hiso.2 k ⟨2, by omega⟩).mp (hk.trans hw2.symm)
  have hcard0 : (Finset.univ.filter fun i : Fin (w.length - 1) ↦
      ((w[i.1 + 1]'(by omega)).1 + 3 - (w[i.1]'(by omega)).1) % 3 = 1).card =
      cyclicForwardCount w := by
    rw [cyclicForwardCount_of_three_le hlen, hw0, hw1, hw2, cyclicPairCountAux_def,
      ncard_fin_pred_eq_card_filter]
    congr 1; ext i; simp [(fin3_pair_cases _ _).1]
  have hcard1 : (Finset.univ.filter fun i : Fin (w.length - 1) ↦
      ((w[i.1 + 1]'(by omega)).1 + 3 - (w[i.1]'(by omega)).1) % 3 = 2).card =
      cyclicBackwardCount w := by
    rw [cyclicBackwardCount_of_three_le hlen, hw0, hw1, hw2, cyclicPairCountAux_def,
      ncard_fin_pred_eq_card_filter]
    congr 1; ext i; simp [(fin3_pair_cases _ _).2.1]
  have hcard2 : (Finset.univ.filter fun i : Fin (w.length - 1) ↦
      w[i.1]'(by omega) = w[i.1 + 1]'(by omega)).card = equalPairCount w := by
    rw [equalPairCount_def, ncard_fin_pred_eq_card_filter]
  have hstep : ∀ i : Fin (w.length - 1),
      stepCost (v[i.1]'(by omega)) (v[i.1 + 1]'(by omega)) =
        stepCost (σ (w[i.1]'(by omega))) (σ (w[i.1 + 1]'(by omega))) := fun i ↦ by
    rw [hv_eq ⟨i.1, by omega⟩, hv_eq ⟨i.1 + 1, by omega⟩]
  simp_rw [hstep]
  split_ifs with horient
  · have hterm : ∀ i : Fin (w.length - 1),
        stepCost (σ (w[i.1]'(by omega))) (σ (w[i.1 + 1]'(by omega))) =
          1 + (if ((w[i.1 + 1]'(by omega)).1 + 3 - (w[i.1]'(by omega)).1) % 3 = 2 then 1 else 0) +
            2 * (if w[i.1]'(by omega) = w[i.1 + 1]'(by omega) then 1 else 0) := fun i ↦ by
      have ht := stepCost_map_fin3 va vb vc (w[i.1]'(by omega)) (w[i.1 + 1]'(by omega))
        hvab hvac hvbc
      simpa [σ, va, vb, horient] using ht
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id, hcard1, hcard2]
  · have hterm : ∀ i : Fin (w.length - 1),
        stepCost (σ (w[i.1]'(by omega))) (σ (w[i.1 + 1]'(by omega))) =
          1 + (if ((w[i.1 + 1]'(by omega)).1 + 3 - (w[i.1]'(by omega)).1) % 3 = 1 then 1 else 0) +
            2 * (if w[i.1]'(by omega) = w[i.1 + 1]'(by omega) then 1 else 0) := fun i ↦ by
      have ht := stepCost_map_fin3 va vb vc (w[i.1]'(by omega)) (w[i.1 + 1]'(by omega))
        hvab hvac hvbc
      simpa [σ, va, vb, horient] using ht
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id, hcard0, hcard2]

/-- Exact greedy cyclic length formula for any three-letter pattern `u` starting with three
distinct letters:
`greedyCyclicLength u = u.length - 1 + 2 * equalPairCount u +
  min (cyclicForwardCount u) (cyclicBackwardCount u)`. -/
theorem greedyCyclicLength_threeLetter_eq {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (hlen : 3 ≤ u.length)
    (hnd : [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup) :
    greedyCyclicLength u =
      u.length - 1 + 2 * equalPairCount u +
        min (cyclicForwardCount u) (cyclicBackwardCount u) := by
  obtain ⟨w, hw_len, hiso_norm, hlen0, hw0, hw1, hw2⟩ := exists_normFin3 hdist hlen hnd
  rw [greedyCyclicLength_congr hiso_norm, equalPairCount_congr hiso_norm,
    cyclicForwardCount_congr hiso_norm, cyclicBackwardCount_congr hiso_norm, ← hlen0]
  have hw_dist : distinctLetterCount w = 3 := hiso_norm.distinctLetterCount_eq.symm.trans hdist
  have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine le_antisymm ?_ ?_
  · have hbound : ∀ (σ : Fin 3 → Fin 3), Function.Injective σ → σ 0 = 0 →
        greedyCyclicLength w ≤
          if (σ 1).1 = 1 then (w.length - 1) + cyclicBackwardCount w + 2 * equalPairCount w
          else (w.length - 1) + cyclicForwardCount w + 2 * equalPairCount w := by
      intro σ hσ hσ0
      have hiso : IsSeqIso w (w.map σ) := isSeqIso_map_of_injective hσ w
      have hsub := sublist_cyclicWord_greedy (v := w.map σ) (by simp; omega)
      have hsum := sum_stepCost_normFin3 hw_len hw0 hw1 hw2 hiso
      have hv0 : ((w.map σ)[0]'(by simp; omega)).1 = 0 := by
        rw [List.getElem_map, show w[0]'(by omega) = 0 from hw0, hσ0]; rfl
      have hv1 : (w.map σ)[1]'(by simp; omega) = σ 1 := by
        rw [List.getElem_map, show w[1]'(by omega) = 1 from hw1]
      have hsum_eq : ((Finset.univ : Finset (Fin ((w.map σ).length - 1))).sum
          fun i ↦ stepCost ((w.map σ)[i.1]'(by have := i.isLt; simp at this ⊢; omega))
            ((w.map σ)[i.1 + 1]'(by have := i.isLt; simp at this ⊢; omega))) =
          if (σ 1).1 = 1 then (w.length - 1) + cyclicBackwardCount w + 2 * equalPairCount w
          else (w.length - 1) + cyclicForwardCount w + 2 * equalPairCount w := by
        have heq_sum := Finset.sum_equiv (finCongr (show (w.map σ).length - 1 = w.length - 1
          by simp)) (s := Finset.univ) (t := Finset.univ)
          (f := fun i ↦ stepCost ((w.map σ)[i.1]'(by have := i.isLt; simp at this ⊢; omega))
            ((w.map σ)[i.1 + 1]'(by have := i.isLt; simp at this ⊢; omega)))
          (g := fun i ↦ stepCost ((w.map σ)[i.1]'(by simp; omega))
            ((w.map σ)[i.1 + 1]'(by simp; omega))) (by simp) (by simp)
        have hmod : ((σ 1).1 + 3 - 0) % 3 = (σ 1).1 := by
          generalize σ 1 = t; fin_cases t <;> rfl
        rw [heq_sum, hsum, hv0, hv1, hmod]
      rw [hv0, hsum_eq, Nat.zero_add] at hsub
      have hc : ContainsSeqCopy (cyclicWordNat (distinctLetterCount w)
          (1 + if (σ 1).1 = 1 then (w.length - 1) + cyclicBackwardCount w + 2 * equalPairCount w
               else (w.length - 1) + cyclicForwardCount w + 2 * equalPairCount w)) w := by
        rw [hw_dist]
        exact (ContainsSeqCopy.congr_left (isSeqIso_cyclicWord_cyclicWordNat 3 _)).mp
          ⟨w.map σ, hsub, hiso⟩
      have hnot : ¬ (1 + if (σ 1).1 = 1 then
          (w.length - 1) + cyclicBackwardCount w + 2 * equalPairCount w
          else (w.length - 1) + cyclicForwardCount w + 2 * equalPairCount w) ≤
          greedyCyclicLength w := fun hle ↦ ((avoidsSeq_cyclicWordNat_iff hw_ne _).mpr hle) hc
      omega
    have hb1 := hbound id Function.injective_id rfl
    have hb2 := hbound (fun t ↦ if t = 0 then 0 else if t = 1 then 2 else 1)
      (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all) rfl
    simp only [id_eq, Fin.val_one, ↓reduceIte,
      show (1 : Fin 3) = 0 ↔ False by decide, ↓reduceIte,
      show (2 : Fin 3).1 = 1 ↔ False by decide] at hb1 hb2
    omega
  · let M := greedyCyclicLength w + 1
    have hc := containsSeqCopy_cyclicWordNat_greedyCyclicLength_add_one hw_ne
    rw [hw_dist] at hc
    obtain ⟨v, hv_sub, hiso⟩ :=
      (ContainsSeqCopy.congr_left (isSeqIso_cyclicWord_cyclicWordNat 3 M)).mpr hc
    have hv_len : v.length = w.length := hiso.length_eq.symm
    obtain ⟨g, hg⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hv_sub
    let vfn : ℕ → Fin 3 := fun k ↦ if hk : k < v.length then v[k]'hk else 0
    let posfn : ℕ → ℕ := fun k ↦ if hk : k < v.length then (g ⟨k, hk⟩).1 else M + k
    have hmono : ∀ k < w.length - 1, posfn k < posfn (k + 1) := fun k hk ↦ by
      simp only [posfn, show k < v.length by omega, show k + 1 < v.length by omega, ↓reduceDIte]
      exact g.strictMono (by change k < k + 1; omega)
    have hmod : ∀ k ≤ w.length - 1, posfn k % 3 = (vfn k).1 := fun k hk ↦ by
      have hk0 : k < v.length := by omega
      simp only [posfn, vfn, hk0, ↓reduceDIte]
      have hgk := hg ⟨k, hk0⟩
      simp only [List.get_eq_getElem, getElem_cyclicWord] at hgk
      exact (congrArg Fin.val hgk).symm
    have htele := sum_range_stepCost_le vfn posfn hmono hmod
    have hsum_eq : (Finset.range (w.length - 1)).sum (fun k ↦ stepCost (vfn k) (vfn (k + 1))) =
        (Finset.univ : Finset (Fin (w.length - 1))).sum
          fun i ↦ stepCost (v[i.1]'(by omega)) (v[i.1 + 1]'(by omega)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [vfn, show i.1 < v.length by omega, show i.1 + 1 < v.length by omega]
    have hlast_lt : posfn (w.length - 1) < M := by
      have hk0 : w.length - 1 < v.length := by omega
      simp only [posfn, hk0, ↓reduceDIte]
      simpa [length_cyclicWord] using (g ⟨w.length - 1, hk0⟩).isLt
    rw [hsum_eq, sum_stepCost_normFin3 hw_len hw0 hw1 hw2 hiso] at htele
    split_ifs at htele <;> omega

/-- Concrete three-letter word `abccab` (`[0, 1, 2, 2, 0, 1]`) has `greedyCyclicLength = 7`,
whereas omitting the factor `2` on `equalPairCount` yields `6`. -/
theorem greedyCyclicLength_abccab_counterexample :
    let u : List (Fin 3) := [0, 1, 2, 2, 0, 1]
    greedyCyclicLength u = 7 ∧
      u.length - 1 + equalPairCount u + min (cyclicForwardCount u) (cyclicBackwardCount u) = 6 ∧
      greedyCyclicLength u ≠
        u.length - 1 + equalPairCount u + min (cyclicForwardCount u) (cyclicBackwardCount u) := by
  dsimp only
  have hdist : distinctLetterCount ([0, 1, 2, 2, 0, 1] : List (Fin 3)) = 3 := by
    rw [distinctLetterCount_eq_toFinset_card]; decide
  have hlen : 3 ≤ ([0, 1, 2, 2, 0, 1] : List (Fin 3)).length := by decide
  have hnd : ([(0 : Fin 3), 1, 2]).Nodup := by decide
  have hf0 : cyclicForwardCount ([0, 1, 2, 2, 0, 1] : List (Fin 3)) = 4 := by
    rw [cyclicForwardCount_of_three_le (by decide), cyclicPairCountAux_def,
      ncard_fin_pred_eq_card_filter]; decide
  have hf1 : cyclicBackwardCount ([0, 1, 2, 2, 0, 1] : List (Fin 3)) = 0 := by
    rw [cyclicBackwardCount_of_three_le (by decide), cyclicPairCountAux_def,
      ncard_fin_pred_eq_card_filter]; decide
  have hf2 : equalPairCount ([0, 1, 2, 2, 0, 1] : List (Fin 3)) = 1 := by
    rw [equalPairCount_def, ncard_fin_pred_eq_card_filter]; decide
  have hL : greedyCyclicLength ([0, 1, 2, 2, 0, 1] : List (Fin 3)) = 7 := by
    rw [greedyCyclicLength_threeLetter_eq hdist hlen hnd, hf0, hf1, hf2]; rfl
  refine ⟨hL, ?_, ?_⟩ <;> rw [hf0, hf1, hf2] <;> simp [hL]

/-- Reversal preserves `equalPairCount`. -/
theorem equalPairCount_reverse {β : Type*} (u : List β) :
    equalPairCount u.reverse = equalPairCount u := by
  by_cases h2 : 2 ≤ u.length
  · rw [equalPairCount_def, equalPairCount_def]
    let revIdx : Fin (u.reverse.length - 1) ≃ Fin (u.length - 1) :=
      { toFun := fun i ↦ ⟨u.length - 2 - i.1, by simp at i; omega⟩
        invFun := fun j ↦ ⟨u.length - 2 - j.1, by simp; omega⟩
        left_inv := fun i ↦ Fin.ext (by dsimp; have := i.isLt; simp at this; omega)
        right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
    classical
    rw [ncard_fin_pred_eq_card_filter, ncard_fin_pred_eq_card_filter]
    refine Finset.card_equiv revIdx fun i ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_reverse, revIdx,
      Equiv.coe_fn_mk]
    have hi : i.1 < u.length - 1 := by simpa using i.isLt
    have hidx1 : u.length - 1 - (i.1 + 1) = u.length - 2 - i.1 := by omega
    have hidx2 : u.length - 1 - i.1 = u.length - 2 - i.1 + 1 := by omega
    simp_rw [hidx1, hidx2]
    exact eq_comm
  · rw [equalPairCount_def, equalPairCount_def]
    have hemp1 : ({i : Fin (u.reverse.length - 1) |
        u.reverse[i.1]'(by omega) = u.reverse[i.1 + 1]'(by omega)}) = ∅ :=
      Set.eq_empty_of_forall_notMem fun i _ ↦ by have := i.isLt; simp at this; omega
    have hemp2 : ({i : Fin (u.length - 1) |
        u[i.1]'(by omega) = u[i.1 + 1]'(by omega)}) = ∅ :=
      Set.eq_empty_of_forall_notMem fun i _ ↦ by have := i.isLt; omega
    rw [hemp1, hemp2]; simp

private lemma rev_cyclic_pair_iff (ra rb rc x y : Fin 3)
    (hrev : (rc, rb, ra) = (0, 1, 2) ∨ (rc, rb, ra) = (1, 2, 0) ∨ (rc, rb, ra) = (2, 0, 1)) :
    (((y = ra ∧ x = rb) ∨ (y = rb ∧ x = rc) ∨ (y = rc ∧ x = ra)) ↔
      ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0))) ∧
    (((y = ra ∧ x = rc) ∨ (y = rc ∧ x = rb) ∨ (y = rb ∧ x = ra)) ↔
      ((x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) := by
  fin_cases ra <;> fin_cases rb <;> fin_cases rc <;> fin_cases x <;> fin_cases y <;> simp_all

/-- Reversal preserves `cyclicForwardCount` whenever the last three letters of `u` form a positive
cyclic shift of `(u[0], u[1], u[2])`. -/
theorem cyclicForwardCount_reverse {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (hlen : 3 ≤ u.length)
    (hnd : [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup)
    (hend : (u[u.length - 3]'(by omega), u[u.length - 2]'(by omega), u[u.length - 1]'(by omega)) ∈
      ({(u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)),
        (u[1]'(by omega), u[2]'(by omega), u[0]'(by omega)),
        (u[2]'(by omega), u[0]'(by omega), u[1]'(by omega))} : Set (β × β × β))) :
    cyclicForwardCount u.reverse = cyclicForwardCount u := by
  obtain ⟨w, hw_len, hiso, hlen0, hw0, hw1, hw2⟩ := exists_normFin3 hdist hlen hnd
  rw [cyclicForwardCount_congr hiso.reverse, cyclicForwardCount_congr hiso]
  have hrev_len : 3 ≤ w.reverse.length := by simp; omega
  have hend_w : (w[w.length - 3]'(by omega), w[w.length - 2]'(by omega),
      w[w.length - 1]'(by omega)) = (0, 1, 2) ∨
      (w[w.length - 3]'(by omega), w[w.length - 2]'(by omega),
      w[w.length - 1]'(by omega)) = (1, 2, 0) ∨
      (w[w.length - 3]'(by omega), w[w.length - 2]'(by omega),
      w[w.length - 1]'(by omega)) = (2, 0, 1) := by
    have hw_sub : ∀ (c : ℕ) (hc1 : u.length - c < u.length) (hc2 : w.length - c < w.length)
        (k : ℕ) (hk : k < u.length) (t : Fin 3),
        u[u.length - c]'hc1 = u[k]'hk → w[k]'(hlen0 ▸ hk) = t → w[w.length - c]'hc2 = t := by
      intro c hc1 hc2 k hk t hu ht
      have hw_eq : w[w.length - c]'hc2 = w[u.length - c]'(hlen0 ▸ hc1) := by congr 1; omega
      exact hw_eq.trans (((hiso.2 ⟨u.length - c, hc1⟩ ⟨k, hk⟩).mp hu).trans ht)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hend
    rcases hend with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · left; simp only [Prod.mk.injEq]
      exact ⟨hw_sub 3 _ _ 0 _ 0 e1 hw0, hw_sub 2 _ _ 1 _ 1 e2 hw1, hw_sub 1 _ _ 2 _ 2 e3 hw2⟩
    · right; left; simp only [Prod.mk.injEq]
      exact ⟨hw_sub 3 _ _ 1 _ 1 e1 hw1, hw_sub 2 _ _ 2 _ 2 e2 hw2, hw_sub 1 _ _ 0 _ 0 e3 hw0⟩
    · right; right; simp only [Prod.mk.injEq]
      exact ⟨hw_sub 3 _ _ 2 _ 2 e1 hw2, hw_sub 2 _ _ 0 _ 0 e2 hw0, hw_sub 1 _ _ 1 _ 1 e3 hw1⟩
  rw [cyclicForwardCount_of_three_le hrev_len, cyclicForwardCount_of_three_le hw_len,
    hw0, hw1, hw2, cyclicPairCountAux_def, cyclicPairCountAux_def,
    ncard_fin_pred_eq_card_filter, ncard_fin_pred_eq_card_filter]
  let revIdx : Fin (w.reverse.length - 1) ≃ Fin (w.length - 1) :=
    { toFun := fun i ↦ ⟨w.length - 2 - i.1, by simp at i; omega⟩
      invFun := fun j ↦ ⟨w.length - 2 - j.1, by simp; omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp; have := i.isLt; simp at this; omega)
      right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
  refine Finset.card_equiv revIdx fun i ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_reverse, revIdx,
    Equiv.coe_fn_mk]
  have hi : i.1 < w.length - 1 := by simpa using i.isLt
  have hidx1 : w.length - 1 - (i.1 + 1) = w.length - 2 - i.1 := by omega
  have hidx2 : w.length - 1 - i.1 = w.length - 2 - i.1 + 1 := by omega
  have hr0 : w.length - 1 - 0 = w.length - 1 := by omega
  have hr1 : w.length - 1 - 1 = w.length - 2 := by omega
  have hr2 : w.length - 1 - 2 = w.length - 3 := by omega
  simp_rw [hidx1, hidx2, hr0, hr1, hr2]
  exact (rev_cyclic_pair_iff _ _ _ _ _ hend_w).1

/-- Reversal preserves `cyclicBackwardCount` whenever the last three letters of `u` form a
positive cyclic shift of `(u[0], u[1], u[2])`. -/
theorem cyclicBackwardCount_reverse {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (hlen : 3 ≤ u.length)
    (hnd : [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup)
    (hend : (u[u.length - 3]'(by omega), u[u.length - 2]'(by omega), u[u.length - 1]'(by omega)) ∈
      ({(u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)),
        (u[1]'(by omega), u[2]'(by omega), u[0]'(by omega)),
        (u[2]'(by omega), u[0]'(by omega), u[1]'(by omega))} : Set (β × β × β))) :
    cyclicBackwardCount u.reverse = cyclicBackwardCount u := by
  have hsum := f0_add_f1_add_f2_eq hdist hlen hnd
  have hrev_dist : distinctLetterCount u.reverse = 3 := (distinctLetterCount_reverse u).trans hdist
  have hrev_len : 3 ≤ u.reverse.length := by simp; omega
  have hrev_nd :
      [u.reverse[0]'(by omega), u.reverse[1]'(by omega), u.reverse[2]'(by omega)].Nodup := by
    simp only [List.getElem_reverse, show u.length - 1 - 0 = u.length - 1 by omega,
      show u.length - 1 - 1 = u.length - 2 by omega,
      show u.length - 1 - 2 = u.length - 3 by omega]
    obtain ⟨hab, hac, hbc⟩ := nodup_three_iff.mp hnd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hend
    rcases hend with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
      rw [e1, e2, e3, nodup_three_iff] <;>
      exact ⟨by tauto, by tauto, by tauto⟩
  have hsum_rev := f0_add_f1_add_f2_eq hrev_dist hrev_len hrev_nd
  rw [List.length_reverse, cyclicForwardCount_reverse hdist hlen hnd hend,
    equalPairCount_reverse] at hsum_rev
  omega

end Papers.arxiv_2512_17683

