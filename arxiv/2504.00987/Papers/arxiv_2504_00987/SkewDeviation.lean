module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Zhang, Jiayu Shen, Niraj Kumar,
   Marco Pistoia, "New Improvements in Solving Large LABS Instances Using Massively
   Parallelizable Memetic Tabu Search", arXiv:2504.00987, https://arxiv.org/abs/2504.00987.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00987.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Rotate
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A: Deviation from Skew-Symmetry, Sequence Operators, and Insertion–Deletion Duality

This module formalizes Appendix A (`sec:analysis_deviation_skew_symmetry`, `main.tex:470-502`,
Eqs. (5)–(9)) of `arXiv:2504.00987`.

## Main definitions

* `Papers.«arxiv-2504.00987».nonSkewCount`: count of non-skew-symmetric pairs
  $n_{\mathrm{non\text{-}skew}}(S)$ for odd-length sequences $N = 2m + 1$ (Eq. (5)).
* `listRot`, `listIns`, `listDel`, `appendFront`, `appendBack`, `deleteFront`, `deleteBack`,
  `EndRotStep`, `InsDelRotStep`: variable-length sequence operators and one-step transition
  relations (Eqs. (6)–(8), `main.tex:478-490`).
* `seqRot`, `seqIns`, `seqDel`: fixed-length `Fin`-indexed rotation, insertion, and deletion
  operators (Eqs. (6)–(8)).
* `oddSkewDeviation`: rotational skew-symmetry deviation $d_{\mathrm{odd}}(S)$ for odd-length
  sequences (`main.tex:452-454`, Table 1 odd rows).
* `evenDelSkewDeviation`, `evenInsSkewDeviation`, `evenSkewDeviation`: the deletion branch
  $d_{\mathrm{del}}(S)$, insertion branch $d_{\mathrm{ins}}(S)$, and full Eq. (9) metric
  $d(S) = \min(d_{\mathrm{ins}}(S), d_{\mathrm{del}}(S))$ (`eq:n_non-skew_1-ins_del`,
  `main.tex:494`).

## Main results

* `two_mul_nonSkewCount_eq_sum_abs`, `nonSkewCount_eq_zero_iff`, `nonSkewCount_le`,
  `nonSkewCount_seqNeg`, `nonSkewCount_seqRev`, `nonSkewCount_seqAltNeg`: exact Eq. (5)
  absolute-difference formula, zero-characterization, upper bound, and full LABS-symmetry
  invariance.
* `endRotReachable_iff_insDelRotReachable`: exact equivalence between compositions of
  `{appendFront, appendBack, deleteFront, deleteBack, Rot}` and compositions of `{Ins, Del, Rot}`
  (`main.tex:484`).
* `evenInsSkewDeviation_eq_evenDelSkewDeviation_seqAltNeg`: **Insertion–Deletion Duality Theorem**
  showing $d_{\mathrm{ins}}(S) = d_{\mathrm{del}}(\mathrm{seqAltNeg}(S))$ for every even-length
  binary sequence $S \in \{-1, 1\}^{2m+2}$.
* `evenSkewDeviation_seqAltNeg`, `evenSkewDeviation_seqNeg`, `evenSkewDeviation_seqRot`:
  symmetry and rotational invariance of Eq. (9)'s deviation metric $d(S)$.
-/

public section

namespace Papers.arxiv_2504_00987

/-! ### 1. Non-Skew-Symmetric Pair Count $n_{\mathrm{non\text{-}skew}}(S)$ (Eq. (5)) -/

/-- Number of non-skew-symmetric pairs $n_{\mathrm{non\text{-}skew}}(S)$ for an odd-length
sequence $S \in \mathbb{Z}^{2m+1}$ (Eq. (5), `main.tex:474`). -/
def nonSkewCount {m : ℕ} (x : Fin (2 * m + 1) → ℤ) : ℕ :=
  (Finset.univ.filter (fun i : Fin m ↦
    x ⟨m + (i.1 + 1), by omega⟩ ≠ (-1 : ℤ) ^ (i.1 + 1) * x ⟨m - (i.1 + 1), by omega⟩)).card

/-- Explicit `Finset.card` characterization of `nonSkewCount`. -/
theorem nonSkewCount_eq_card {m : ℕ} (x : Fin (2 * m + 1) → ℤ) :
    nonSkewCount x =
      (Finset.univ.filter (fun i : Fin m ↦
        x ⟨m + (i.1 + 1), by omega⟩ ≠
          (-1 : ℤ) ^ (i.1 + 1) * x ⟨m - (i.1 + 1), by omega⟩)).card := by
  rfl

private lemma neg_one_pow_mul_self_int (a : ℕ) : (-1 : ℤ) ^ a * (-1 : ℤ) ^ a = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma neg_one_pow_parity_int {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  have ha : (-1 : ℤ) ^ a = (-1 : ℤ) ^ (a % 2) := by
    conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have hb : (-1 : ℤ) ^ b = (-1 : ℤ) ^ (b % 2) := by
    conv_lhs => rw [← Nat.div_add_mod b 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [ha, hb, h]

private lemma neg_one_pow_isBinary_int (a : ℕ) : (-1 : ℤ) ^ a = 1 ∨ (-1 : ℤ) ^ a = -1 := by
  rcases Nat.even_or_odd a with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact Or.inl (by rw [← two_mul, pow_mul, neg_one_sq, one_pow])
  · exact Or.inr (by rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul])

/-- Exact Eq. (5) identity (`main.tex:474`): for any binary sequence $S \in \{-1, 1\}^{2m+1}$,
$2 \, n_{\mathrm{non\text{-}skew}}(S) = \sum_{i=1}^{m} |s_{m+1+i} - (-1)^i s_{m+1-i}|$. -/
theorem two_mul_nonSkewCount_eq_sum_abs {m : ℕ} {x : Fin (2 * m + 1) → ℤ} (hx : IsBinarySeq x) :
    (2 * nonSkewCount x : ℤ) =
      ∑ i : Fin m,
        |x ⟨m + (i.1 + 1), by omega⟩ - (-1 : ℤ) ^ (i.1 + 1) * x ⟨m - (i.1 + 1), by omega⟩| := by
  dsimp only [nonSkewCount]
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := CodingTheory.isBinarySeq_iff.mp hx ⟨m + (i.1 + 1), by omega⟩
  have h2 := CodingTheory.isBinarySeq_iff.mp hx ⟨m - (i.1 + 1), by omega⟩
  have h3 := neg_one_pow_isBinary_int (i.1 + 1)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    simp [h1, h2, h3]

/-- Real-valued Eq. (5) identity (`main.tex:474`):
$n_{\mathrm{non\text{-}skew}}(S) = \frac{1}{2} \sum_{i=1}^m |s_{m+1+i} - (-1)^i s_{m+1-i}|$. -/
theorem nonSkewCount_eq_half_sum_abs {m : ℕ} {x : Fin (2 * m + 1) → ℤ} (hx : IsBinarySeq x) :
    (nonSkewCount x : ℝ) =
      (1 / 2 : ℝ) * ∑ i : Fin m,
        |((x ⟨m + (i.1 + 1), by omega⟩ : ℤ) : ℝ) -
          (-1 : ℝ) ^ (i.1 + 1) * ((x ⟨m - (i.1 + 1), by omega⟩ : ℤ) : ℝ)| := by
  have hZ := two_mul_nonSkewCount_eq_sum_abs hx
  have hR : ((2 * nonSkewCount x : ℤ) : ℝ) =
      ((∑ i : Fin m,
        |x ⟨m + (i.1 + 1), by omega⟩ -
          (-1 : ℤ) ^ (i.1 + 1) * x ⟨m - (i.1 + 1), by omega⟩| : ℤ) : ℝ) := by
    exact_mod_cast hZ
  push_cast at hR
  linarith

/-- Upper bound $n_{\mathrm{non\text{-}skew}}(S) \le m = (N - 1) / 2$. -/
theorem nonSkewCount_le {m : ℕ} (x : Fin (2 * m + 1) → ℤ) : nonSkewCount x ≤ m := by
  dsimp only [nonSkewCount]
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m))
    (fun i : Fin m ↦
      x ⟨m + (i.1 + 1), by omega⟩ ≠ (-1 : ℤ) ^ (i.1 + 1) * x ⟨m - (i.1 + 1), by omega⟩)

/-- An odd-length sequence is skew-symmetric iff $n_{\mathrm{non\text{-}skew}}(S) = 0$
(`main.tex:472-476`). -/
theorem nonSkewCount_eq_zero_iff {m : ℕ} {x : Fin (2 * m + 1) → ℤ} :
    nonSkewCount x = 0 ↔ IsSkewSymmetricSeq x := by
  dsimp only [nonSkewCount]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff, isSkewSymmetricSeq_iff]
  constructor
  · intro h
    refine ⟨⟨m, rfl⟩, fun i hi ↦ ?_⟩
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Nat.add_zero, Nat.sub_zero, pow_zero, one_mul]
    · have him : i - 1 < m := by omega
      have h0 := h (Finset.mem_univ ⟨i - 1, him⟩)
      push Not at h0
      have h1 : (⟨(2 * m + 1) / 2 + i, hi⟩ : Fin (2 * m + 1)) =
          ⟨m + (i - 1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨(2 * m + 1) / 2 - i, by omega⟩ : Fin (2 * m + 1)) =
          ⟨m - (i - 1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      have h3 : i - 1 + 1 = i := by omega
      rw [h1, h2]
      simpa only [h3] using h0
  · rintro ⟨_, h⟩ i _
    push Not
    have hi : (2 * m + 1) / 2 + (i.1 + 1) < 2 * m + 1 := by omega
    have hrel := h (i.1 + 1) hi
    have h1 : (⟨(2 * m + 1) / 2 + (i.1 + 1), hi⟩ : Fin (2 * m + 1)) =
        ⟨m + (i.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
    have h2 : (⟨(2 * m + 1) / 2 - (i.1 + 1), by omega⟩ : Fin (2 * m + 1)) =
        ⟨m - (i.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1, h2] at hrel
    exact hrel

/-- Complementation preserves $n_{\mathrm{non\text{-}skew}}(S)$. -/
@[simp]
theorem nonSkewCount_seqNeg {m : ℕ} (x : Fin (2 * m + 1) → ℤ) :
    nonSkewCount (seqNeg x) = nonSkewCount x := by
  dsimp only [nonSkewCount]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, CodingTheory.seqNeg_apply, mul_neg,
    ne_eq, neg_inj]

/-- Reversal preserves $n_{\mathrm{non\text{-}skew}}(S)$. -/
@[simp]
theorem nonSkewCount_seqRev {m : ℕ} (x : Fin (2 * m + 1) → ℤ) :
    nonSkewCount (seqRev x) = nonSkewCount x := by
  dsimp only [nonSkewCount]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, CodingTheory.seqRev_apply, ne_eq]
  have hr1 : (⟨m + (i.1 + 1), by omega⟩ : Fin (2 * m + 1)).rev = ⟨m - (i.1 + 1), by omega⟩ := by
    apply Fin.ext; simp [Fin.val_rev]; omega
  have hr2 : (⟨m - (i.1 + 1), by omega⟩ : Fin (2 * m + 1)).rev = ⟨m + (i.1 + 1), by omega⟩ := by
    apply Fin.ext; simp [Fin.val_rev]; omega
  rw [hr1, hr2]
  constructor
  · intro hne heq
    apply hne
    rw [heq, ← mul_assoc, neg_one_pow_mul_self_int, one_mul]
  · intro hne heq
    apply hne
    rw [heq, ← mul_assoc, neg_one_pow_mul_self_int, one_mul]

/-- Alternating negation preserves $n_{\mathrm{non\text{-}skew}}(S)$ on odd-length sequences. -/
@[simp]
theorem nonSkewCount_seqAltNeg {m : ℕ} (x : Fin (2 * m + 1) → ℤ) :
    nonSkewCount (seqAltNeg x) = nonSkewCount x := by
  dsimp only [nonSkewCount]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, CodingTheory.seqAltNeg_apply, ne_eq]
  have hpar : (-1 : ℤ) ^ (m + (i.1 + 1)) = (-1 : ℤ) ^ (m - (i.1 + 1)) :=
    neg_one_pow_parity_int (by omega)
  have hnz : (-1 : ℤ) ^ (m - (i.1 + 1)) ≠ 0 := by
    rcases neg_one_pow_isBinary_int (m - (i.1 + 1)) with h | h <;> simp [h]
  rw [hpar, ← mul_assoc, mul_comm ((-1 : ℤ) ^ (i.1 + 1)) ((-1 : ℤ) ^ (m - (i.1 + 1))), mul_assoc]
  exact (mul_right_inj' hnz).ne

/-! ### 2. Sequence Operators and Composition Equivalence (Eqs. (6)–(8), `main.tex:478-490`) -/

/-- Cyclic left rotation $\mathrm{Rot}(s; r)$ moving the first $r$ elements to the end
(Eq. (6), `main.tex:480`). -/
def listRot {α : Type*} (s : List α) (r : ℕ) : List α :=
  s.rotate r

/-- Insertion $\mathrm{Ins}(s; i, \xi)$ inserting $\xi$ after the first $i$ elements
(Eq. (7), `main.tex:486`). -/
def listIns {α : Type*} (s : List α) (i : ℕ) (ξ : α) : List α :=
  s.take i ++ [ξ] ++ s.drop i

/-- Deletion $\mathrm{Del}(s; i)$ removing the $i$-th element ($0$-indexed)
(Eq. (8), `main.tex:489`). -/
def listDel {α : Type*} (s : List α) (i : ℕ) : List α :=
  s.take i ++ s.drop (i + 1)

/-- Append element at the beginning of a sequence (`main.tex:478`). -/
def appendFront {α : Type*} (ξ : α) (s : List α) : List α :=
  ξ :: s

/-- Append element at the end of a sequence (`main.tex:478`). -/
def appendBack {α : Type*} (ξ : α) (s : List α) : List α :=
  s ++ [ξ]

/-- Delete the first element of a sequence (`main.tex:478`). -/
def deleteFront {α : Type*} (s : List α) : List α :=
  s.tail

/-- Delete the last element of a sequence (`main.tex:478`). -/
def deleteBack {α : Type*} (s : List α) : List α :=
  s.dropLast

/-- Arbitrary-location insertion factors as rotation, back-append, and inverse rotation
(`main.tex:484`). -/
theorem listIns_eq_rot_appendBack_rot {α : Type*} (s : List α) {i : ℕ} (hi : i ≤ s.length)
    (ξ : α) :
    listIns s i ξ = listRot (appendBack ξ (listRot s i)) (s.length - i) := by
  dsimp only [listIns, listRot, appendBack]
  have hrot1 : s.rotate i = s.drop i ++ s.take i := List.rotate_eq_drop_append_take hi
  rw [hrot1]
  have hassoc : (s.drop i ++ s.take i) ++ [ξ] = s.drop i ++ (s.take i ++ [ξ]) :=
    List.append_assoc _ _ _
  rw [hassoc]
  have hlen : (s.drop i).length = s.length - i := List.length_drop
  have hle : s.length - i ≤ (s.drop i ++ (s.take i ++ [ξ])).length := by
    simp
  rw [List.rotate_eq_drop_append_take hle, ← hlen, List.drop_left, List.take_left]

/-- Arbitrary-location deletion factors as rotation, front-deletion, and inverse rotation
(`main.tex:484`). -/
theorem listDel_eq_rot_deleteFront_rot {α : Type*} (s : List α) {i : ℕ} (hi : i < s.length) :
    listDel s i = listRot (deleteFront (listRot s i)) (s.length - 1 - i) := by
  dsimp only [listDel, listRot, deleteFront]
  have hrot1 : s.rotate i = s.drop i ++ s.take i :=
    List.rotate_eq_drop_append_take (Nat.le_of_lt hi)
  have hdrop : s.drop i = s[i] :: s.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [hrot1, hdrop, List.cons_append, List.tail_cons]
  have hlen : (s.drop (i + 1)).length = s.length - 1 - i := by
    rw [List.length_drop]; omega
  have hle : s.length - 1 - i ≤ (s.drop (i + 1) ++ s.take i).length := by
    simp; omega
  rw [List.rotate_eq_drop_append_take hle, ← hlen, List.drop_left, List.take_left]

/-- Single-step relation generated by end append/delete operators and rotation (`main.tex:484`). -/
inductive EndRotStep {α : Type*} : List α → List α → Prop
  | appendFront (s : List α) (ξ : α) : EndRotStep s (appendFront ξ s)
  | appendBack (s : List α) (ξ : α) : EndRotStep s (appendBack ξ s)
  | deleteFront (s : List α) (hs : s ≠ []) : EndRotStep s (deleteFront s)
  | deleteBack (s : List α) (hs : s ≠ []) : EndRotStep s (deleteBack s)
  | rot (s : List α) (r : ℕ) : EndRotStep s (listRot s r)

/-- Single-step relation generated by arbitrary-location insertion/deletion and rotation
(`main.tex:484`). -/
inductive InsDelRotStep {α : Type*} : List α → List α → Prop
  | ins (s : List α) (i : ℕ) (hi : i ≤ s.length) (ξ : α) : InsDelRotStep s (listIns s i ξ)
  | del (s : List α) (i : ℕ) (hi : i < s.length) : InsDelRotStep s (listDel s i)
  | rot (s : List α) (r : ℕ) : InsDelRotStep s (listRot s r)

private lemma endRotStep_to_insDelRotStep {α : Type*} {u v : List α} (h : EndRotStep u v) :
    InsDelRotStep u v := by
  cases h with
  | appendFront ξ =>
    have heq : appendFront ξ u = listIns u 0 ξ := by simp [appendFront, listIns]
    rw [heq]
    exact InsDelRotStep.ins u 0 (Nat.zero_le _) ξ
  | appendBack ξ =>
    have heq : appendBack ξ u = listIns u u.length ξ := by simp [appendBack, listIns]
    rw [heq]
    exact InsDelRotStep.ins u u.length le_rfl ξ
  | deleteFront hu =>
    have hpos : 0 < u.length := List.length_pos_iff.mpr hu
    have heq : deleteFront u = listDel u 0 := by
      cases u with
      | nil => exact absurd rfl hu
      | cons a tl => simp [deleteFront, listDel]
    rw [heq]
    exact InsDelRotStep.del u 0 hpos
  | deleteBack hu =>
    have hpos : 0 < u.length := List.length_pos_iff.mpr hu
    have hlt : u.length - 1 < u.length := by omega
    have heq : deleteBack u = listDel u (u.length - 1) := by
      dsimp only [deleteBack, listDel]
      have hdrop : u.drop (u.length - 1 + 1) = [] := by
        rw [List.drop_eq_nil_iff]; omega
      rw [hdrop, List.append_nil, List.dropLast_eq_take]
    rw [heq]
    exact InsDelRotStep.del u (u.length - 1) hlt
  | rot r =>
    exact InsDelRotStep.rot u r

private lemma insDelRotStep_to_endRotReachable {α : Type*} {u v : List α}
    (h : InsDelRotStep u v) : Relation.ReflTransGen EndRotStep u v := by
  cases h with
  | ins i hi ξ =>
    rw [listIns_eq_rot_appendBack_rot u hi ξ]
    exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (EndRotStep.rot u i))
        (EndRotStep.appendBack _ ξ))
      (EndRotStep.rot _ _)
  | del i hi =>
    rw [listDel_eq_rot_deleteFront_rot u hi]
    have hne : listRot u i ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [listRot, List.length_rotate, List.length_nil] at hlen
      omega
    exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (EndRotStep.rot u i))
        (EndRotStep.deleteFront _ hne))
      (EndRotStep.rot _ _)
  | rot r =>
    exact Relation.ReflTransGen.single (EndRotStep.rot u r)

/-- Exact operator composition equivalence (Appendix A, `main.tex:484`): compositions of end
sequence operators (appending/deleting at the beginning or end) and rotation generate the exact
same reachability relation as compositions of arbitrary-location insertion/deletion and rotation. -/
theorem endRotReachable_iff_insDelRotReachable {α : Type*} (s t : List α) :
    Relation.ReflTransGen EndRotStep s t ↔ Relation.ReflTransGen InsDelRotStep s t := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact ih.trans (Relation.ReflTransGen.single (endRotStep_to_insDelRotStep hstep))
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.trans (insDelRotStep_to_endRotReachable hstep)

/-! ### 3. Fixed-Length `Fin` Operators and Deviation Metrics (Eqs. (6)–(9)) -/

/-- Fixed-length cyclic left rotation $\mathrm{Rot}(x; r)_k = x_{(k+r) \bmod n}$ (Eq. (6)). -/
def seqRot {n : ℕ} {α : Type*} (x : Fin n → α) (r : ℕ) : Fin n → α :=
  fun k ↦ x ⟨(k.1 + r) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := k.2; omega))⟩

/-- Pointwise evaluation of `seqRot`. -/
theorem seqRot_apply {n : ℕ} {α : Type*} (x : Fin n → α) (r : ℕ) (k : Fin n) :
    seqRot x r k =
      x ⟨(k.1 + r) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := k.2; omega))⟩ := by
  rfl

@[simp]
theorem seqRot_zero {n : ℕ} {α : Type*} (x : Fin n → α) : seqRot x 0 = x := by
  ext k
  simp [seqRot, Nat.mod_eq_of_lt k.2]

theorem seqRot_add {n : ℕ} {α : Type*} (x : Fin n → α) (r₁ r₂ : ℕ) :
    seqRot (seqRot x r₁) r₂ = seqRot x (r₁ + r₂) := by
  ext k
  dsimp only [seqRot]
  congr 1
  apply Fin.ext
  dsimp
  have h1 : ((k.1 + r₂) % n + r₁) % n = (k.1 + r₂ + r₁) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, add_assoc, add_comm r₂ r₁, ← add_assoc]

theorem seqRot_mod {n : ℕ} {α : Type*} (x : Fin n → α) (r : ℕ) :
    seqRot x (r % n) = seqRot x r := by
  ext k
  dsimp only [seqRot]
  congr 1
  apply Fin.ext
  dsimp
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem isBinarySeq_seqRot {n : ℕ} {R : Type*} [One R] [Neg R] {x : Fin n → R}
    (hx : IsBinarySeq x) (r : ℕ) : IsBinarySeq (seqRot x r) := by
  rw [isBinarySeq_iff] at hx ⊢
  intro k
  exact hx _

/-- Complementation commutes with cyclic rotation. -/
theorem seqRot_seqNeg {n : ℕ} {R : Type*} [Neg R] (x : Fin n → R) (r : ℕ) :
    seqRot (seqNeg x) r = seqNeg (seqRot x r) := by
  ext k
  simp [seqRot, CodingTheory.seqNeg_apply]

/-- For even length $2m + 2$, rotating $\mathrm{seqAltNeg}(x)$ by $r$ equals $(-1)^r$ times
$\mathrm{seqAltNeg}(\mathrm{seqRot}(x, r))$. -/
theorem seqRot_seqAltNeg_even {m : ℕ} (x : Fin (2 * m + 2) → ℤ) (r : ℕ) :
    seqRot (seqAltNeg x) r =
      if r % 2 = 0 then seqAltNeg (seqRot x r) else seqNeg (seqAltNeg (seqRot x r)) := by
  ext k
  have hmod : ((k.1 + r) % (2 * m + 2)) % 2 = (k.1 + r) % 2 := by
    have hdvd : 2 ∣ 2 * m + 2 := ⟨m + 1, by omega⟩
    exact Nat.mod_mod_of_dvd (k.1 + r) hdvd
  split_ifs with hr
  · simp only [seqRot, CodingTheory.seqAltNeg_apply]
    congr 1
    exact neg_one_pow_parity_int (by omega)
  · simp only [seqRot, CodingTheory.seqNeg_apply, CodingTheory.seqAltNeg_apply]
    have hpar : (-1 : ℤ) ^ ((k.1 + r) % (2 * m + 2)) = -((-1 : ℤ) ^ k.1) := by
      have hm : ((k.1 + r) % (2 * m + 2)) % 2 = (k.1 + 1) % 2 := by omega
      rw [neg_one_pow_parity_int hm, pow_add, pow_one, mul_neg_one]
    rw [hpar, neg_mul]

/-- Fixed-length insertion $\mathrm{Ins}(x; i, \xi)$ at position $i \in \{0, \dots, n\}$
(Eq. (7)). -/
def seqIns {n : ℕ} {α : Type*} (x : Fin n → α) (i : Fin (n + 1)) (ξ : α) : Fin (n + 1) → α :=
  fun k ↦
    if h1 : k.1 < i.1 then x ⟨k.1, by omega⟩
    else if h2 : k.1 = i.1 then ξ
    else x ⟨k.1 - 1, by omega⟩

/-- Fixed-length deletion $\mathrm{Del}(x; i)$ at position $i \in \{0, \dots, n\}$ (Eq. (8)). -/
def seqDel {n : ℕ} {α : Type*} (x : Fin (n + 1) → α) (i : Fin (n + 1)) : Fin n → α :=
  fun k ↦
    if h : k.1 < i.1 then x ⟨k.1, by omega⟩
    else x ⟨k.1 + 1, by omega⟩

/-- Pointwise evaluation of `seqDel`. -/
theorem seqDel_apply {n : ℕ} {α : Type*} (x : Fin (n + 1) → α) (i : Fin (n + 1)) (k : Fin n) :
    seqDel x i k = if k.1 < i.1 then x ⟨k.1, by omega⟩ else x ⟨k.1 + 1, by omega⟩ := by
  rfl

/-- Complementation commutes with `seqDel`. -/
theorem seqDel_seqNeg {n : ℕ} {R : Type*} [Neg R] (x : Fin (n + 1) → R) (i : Fin (n + 1)) :
    seqDel (seqNeg x) i = seqNeg (seqDel x i) := by
  ext k
  simp only [seqNeg_apply, seqDel]
  split_ifs <;> rfl

/-- Complementation commutes with `seqIns` (negating $\xi$ as well). -/
theorem seqIns_seqNeg {n : ℕ} {R : Type*} [Neg R] (x : Fin n → R) (i : Fin (n + 1)) (ξ : R) :
    seqIns (seqNeg x) i (-ξ) = seqNeg (seqIns x i ξ) := by
  ext k
  simp only [seqNeg_apply, seqIns]
  split_ifs <;> rfl

/-- Rotational skew-symmetry deviation for odd-length sequences $S \in \mathbb{Z}^{2m+1}$
(`main.tex:452-454`, Table 1 odd rows):
$d_{\mathrm{odd}}(S) = \min_{r} n_{\mathrm{non\text{-}skew}}(\mathrm{Rot}(S; r))$. -/
def oddSkewDeviation {m : ℕ} (x : Fin (2 * m + 1) → ℤ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun r : Fin (2 * m + 1) ↦ nonSkewCount (seqRot x r.1))

/-- Deletion branch of Eq. (9) (`eq:n_non-skew_1-ins_del`, `main.tex:494`) for even-length
sequences $S \in \mathbb{Z}^{2m+2}$:
$d_{\mathrm{del}}(S) = \min_{r, i}
  n_{\mathrm{non\text{-}skew}}(\mathrm{Del}(\mathrm{Rot}(S; r); i))$. -/
def evenDelSkewDeviation {m : ℕ} (x : Fin (2 * m + 2) → ℤ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun p : Fin (2 * m + 2) × Fin (2 * m + 2) ↦
      nonSkewCount (seqDel (seqRot x p.1.1) p.2))

/-- Insertion branch of Eq. (9) (`eq:n_non-skew_1-ins_del`, `main.tex:494`) for even-length
sequences $S \in \mathbb{Z}^{2m+2}$:
$d_{\mathrm{ins}}(S) = \min_{r, i, \xi \in \{-1, 1\}}
  n_{\mathrm{non\text{-}skew}}(\mathrm{Ins}(\mathrm{Rot}(S; r); i, \xi))$. -/
def evenInsSkewDeviation {m : ℕ} (x : Fin (2 * m + 2) → ℤ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun p : Fin (2 * m + 2) × Fin (2 * m + 3) × Bool ↦
      nonSkewCount (m := m + 1)
        (seqIns (seqRot x p.1.1) p.2.1 (if p.2.2 then 1 else -1)))

/-- Full Eq. (9) deviation from skew-symmetry (`eq:n_non-skew_1-ins_del`, `main.tex:494`) for
even-length sequences: $d(S) = \min(d_{\mathrm{ins}}(S), d_{\mathrm{del}}(S))$. -/
def evenSkewDeviation {m : ℕ} (x : Fin (2 * m + 2) → ℤ) : ℕ :=
  min (evenInsSkewDeviation x) (evenDelSkewDeviation x)

/-- Upper-bound characterization of `oddSkewDeviation`. -/
theorem oddSkewDeviation_le {m : ℕ} (x : Fin (2 * m + 1) → ℤ) (r : Fin (2 * m + 1)) :
    oddSkewDeviation x ≤ nonSkewCount (seqRot x r.1) :=
  Finset.inf'_le _ (Finset.mem_univ r)

/-- Lower-bound characterization of `oddSkewDeviation`. -/
theorem le_oddSkewDeviation_iff {m : ℕ} {x : Fin (2 * m + 1) → ℤ} {a : ℕ} :
    a ≤ oddSkewDeviation x ↔ ∀ r : Fin (2 * m + 1), a ≤ nonSkewCount (seqRot x r.1) := by
  rw [oddSkewDeviation, Finset.le_inf'_iff]
  simp

/-- Upper-bound characterization of `evenDelSkewDeviation`. -/
theorem evenDelSkewDeviation_le {m : ℕ} (x : Fin (2 * m + 2) → ℤ)
    (r i : Fin (2 * m + 2)) :
    evenDelSkewDeviation x ≤ nonSkewCount (seqDel (seqRot x r.1) i) :=
  Finset.inf'_le _ (Finset.mem_univ (r, i))

/-- Lower-bound characterization of `evenDelSkewDeviation`. -/
theorem le_evenDelSkewDeviation_iff {m : ℕ} {x : Fin (2 * m + 2) → ℤ} {a : ℕ} :
    a ≤ evenDelSkewDeviation x ↔
      ∀ r i : Fin (2 * m + 2), a ≤ nonSkewCount (seqDel (seqRot x r.1) i) := by
  rw [evenDelSkewDeviation, Finset.le_inf'_iff]
  simp

/-- Upper-bound characterization of `evenInsSkewDeviation`. -/
theorem evenInsSkewDeviation_le {m : ℕ} (x : Fin (2 * m + 2) → ℤ)
    (r : Fin (2 * m + 2)) (i : Fin (2 * m + 3)) (b : Bool) :
    evenInsSkewDeviation x ≤
      nonSkewCount (m := m + 1) (seqIns (seqRot x r.1) i (if b then 1 else -1)) :=
  Finset.inf'_le _ (Finset.mem_univ (r, i, b))

/-! ### 4. Insertion–Deletion Duality Theorem and Symmetry Invariance -/

private lemma nonSkewCount_ins_center_ge_succ {m : ℕ} {w : Fin (2 * m + 2) → ℤ}
    (hw : IsBinarySeq w) (ξ₀ : ℤ) :
    ∃ b : Bool,
      nonSkewCount (m := m + 1) (seqIns w ⟨m + 2, by omega⟩ (if b then 1 else -1)) ≤
        nonSkewCount (m := m + 1) (seqIns w ⟨m + 1, by omega⟩ ξ₀) := by
  let target : ℤ := -w ⟨m, by omega⟩
  have htarget : target = 1 ∨ target = -1 := by
    rcases CodingTheory.isBinarySeq_iff.mp hw ⟨m, by omega⟩ with h | h
    · exact Or.inr (by simp [target, h])
    · exact Or.inl (by simp [target, h])
  let b : Bool := decide (target = 1)
  have hb : (if b then (1 : ℤ) else -1) = target := by
    rcases htarget with h | h <;> simp [b, h]
  refine ⟨b, ?_⟩
  dsimp only [nonSkewCount]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  by_cases hj0 : j.1 = 0
  · exfalso
    apply hj
    have hidx1 : (⟨m + 1 + (j.1 + 1), by omega⟩ : Fin (2 * m + 3)) = ⟨m + 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx2 : (⟨m + 1 - (j.1 + 1), by omega⟩ : Fin (2 * m + 3)) = ⟨m, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1, hidx2, hj0]
    have hlt1 : ¬(m + 2 < m + 2) := by omega
    have hlt2 : m < m + 2 := by omega
    simp only [seqIns, hlt1, hlt2, ↓reduceDIte, hb, target]
    norm_num
  · have hlt1 : ¬(m + 1 + (j.1 + 1) < m + 2) := by omega
    have hne1 : m + 1 + (j.1 + 1) ≠ m + 2 := by omega
    have hlt2 : m + 1 - (j.1 + 1) < m + 2 := by omega
    have hlt1' : ¬(m + 1 + (j.1 + 1) < m + 1) := by omega
    have hne1' : m + 1 + (j.1 + 1) ≠ m + 1 := by omega
    have hlt2' : m + 1 - (j.1 + 1) < m + 1 := by omega
    simp only [seqIns, hlt1, hne1, hlt2, ↓reduceDIte] at hj
    simp only [seqIns, hlt1', hne1', hlt2', ↓reduceDIte]
    exact hj

private lemma nonSkewCount_ins_right_eq_del_left {m : ℕ} {w : Fin (2 * m + 2) → ℤ}
    (hw : IsBinarySeq w) {d : ℕ} (hd : d < m + 1) :
    (∃ b : Bool,
      nonSkewCount (m := m + 1) (seqIns w ⟨2 * m + 2 - d, by omega⟩ (if b then 1 else -1)) =
        nonSkewCount (seqDel (seqAltNeg w) ⟨d, by omega⟩)) ∧
    ∀ b : Bool,
      nonSkewCount (seqDel (seqAltNeg w) ⟨d, by omega⟩) ≤
        nonSkewCount (m := m + 1) (seqIns w ⟨2 * m + 2 - d, by omega⟩ (if b then 1 else -1)) := by
  let p : Fin (2 * m + 3) := ⟨2 * m + 2 - d, by omega⟩
  let t₀ : Fin (m + 1) := ⟨m - d, by omega⟩
  have ht₀_eq : m + 1 + (t₀.1 + 1) = p.1 := by dsimp [t₀, p]; omega
  let Sdel : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦
    seqDel (seqAltNeg w) ⟨d, by omega⟩ ⟨m + (j.1 + 1), by omega⟩ ≠
      (-1 : ℤ) ^ (j.1 + 1) * seqDel (seqAltNeg w) ⟨d, by omega⟩ ⟨m - (j.1 + 1), by omega⟩)
  let emb : Fin m → Fin (m + 1) := fun j ↦
    if j.1 < m - d then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
  have hemb_inj : Function.Injective emb := by
    intro j₁ j₂ h
    dsimp only [emb] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (by simpa using congrArg Fin.val h)
    · have hv := congrArg Fin.val h; dsimp at hv; omega
    · have hv := congrArg Fin.val h; dsimp at hv; omega
    · exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)
  have hemb_surj : ∀ t : Fin (m + 1), t ≠ t₀ → ∃ j : Fin m, emb j = t := by
    intro t ht
    have htv : t.1 ≠ m - d := fun h ↦ ht (Fin.ext h)
    by_cases hlt : t.1 < m - d
    · refine ⟨⟨t.1, by omega⟩, ?_⟩
      dsimp only [emb]; simp [hlt]
    · refine ⟨⟨t.1 - 1, by omega⟩, ?_⟩
      have hnot : ¬(t.1 - 1 < m - d) := by omega
      dsimp only [emb]; simp only [hnot, ↓reduceIte]; exact Fin.ext (by dsimp; omega)
  have hmatch : ∀ (ξ : ℤ) (j : Fin m),
      (seqIns w p ξ ⟨m + 1 + ((emb j).1 + 1), by omega⟩ ≠
        (-1 : ℤ) ^ ((emb j).1 + 1) * seqIns w p ξ ⟨m + 1 - ((emb j).1 + 1), by omega⟩) ↔
      (seqDel (seqAltNeg w) ⟨d, by omega⟩ ⟨m + (j.1 + 1), by omega⟩ ≠
        (-1 : ℤ) ^ (j.1 + 1) *
          seqDel (seqAltNeg w) ⟨d, by omega⟩ ⟨m - (j.1 + 1), by omega⟩) := by
    intro ξ j
    have hRdel : ¬(m + (j.1 + 1) < d) := by omega
    by_cases hlt : j.1 < m - d
    · have he : (emb j).1 = j.1 := by dsimp [emb]; simp [hlt]
      have h1 : m + 1 + ((emb j).1 + 1) < p.1 := by dsimp [p]; omega
      have h2 : m + 1 - ((emb j).1 + 1) < p.1 := by dsimp [p]; omega
      have hLdel : ¬(m - (j.1 + 1) < d) := by omega
      simp only [seqIns, seqDel, h1, h2, hRdel, hLdel, ↓reduceDIte, CodingTheory.seqAltNeg_apply]
      have idx1 : (⟨m + 1 + ((emb j).1 + 1), by omega⟩ : Fin (2 * m + 2)) =
          ⟨m + (j.1 + 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have idx2 : (⟨m + 1 - ((emb j).1 + 1), by omega⟩ : Fin (2 * m + 2)) =
          ⟨m - (j.1 + 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [idx1, idx2, he]
      have hpar : (-1 : ℤ) ^ (m + (j.1 + 1) + 1) = (-1 : ℤ) ^ (m - (j.1 + 1) + 1) :=
        neg_one_pow_parity_int (by omega)
      have hnz : (-1 : ℤ) ^ (m - (j.1 + 1) + 1) ≠ 0 := by
        rcases neg_one_pow_isBinary_int (m - (j.1 + 1) + 1) with h | h <;> simp [h]
      rw [hpar, ← mul_assoc,
        mul_comm ((-1 : ℤ) ^ (j.1 + 1)) ((-1 : ℤ) ^ (m - (j.1 + 1) + 1)), mul_assoc]
      exact (mul_right_inj' hnz).ne.symm
    · have he : (emb j).1 = j.1 + 1 := by dsimp [emb]; simp [hlt]
      have h1 : ¬(m + 1 + ((emb j).1 + 1) < p.1) := by dsimp [p]; omega
      have h1ne : m + 1 + ((emb j).1 + 1) ≠ p.1 := by dsimp [p]; omega
      have h2 : m + 1 - ((emb j).1 + 1) < p.1 := by dsimp [p]; omega
      have hLdel : m - (j.1 + 1) < d := by omega
      simp only [seqIns, seqDel, h1, h1ne, h2, hRdel, hLdel, ↓reduceDIte,
        CodingTheory.seqAltNeg_apply]
      have idx1 : (⟨m + 1 + ((emb j).1 + 1) - 1, by omega⟩ : Fin (2 * m + 2)) =
          ⟨m + (j.1 + 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have idx2 : (⟨m + 1 - ((emb j).1 + 1), by omega⟩ : Fin (2 * m + 2)) =
          ⟨m - (j.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [idx1, idx2, he]
      have hpar : (-1 : ℤ) ^ (m + (j.1 + 1) + 1) * (-1 : ℤ) ^ (j.1 + 1 + 1) =
          (-1 : ℤ) ^ (j.1 + 1) * (-1 : ℤ) ^ (m - (j.1 + 1)) := by
        rw [← pow_add, ← pow_add]
        exact neg_one_pow_parity_int (by omega)
      constructor
      · intro hne heq
        apply hne
        have hm := congrArg (fun z ↦ (-1 : ℤ) ^ (m + (j.1 + 1) + 1) * z) heq
        rw [← mul_assoc, neg_one_pow_mul_self_int, one_mul] at hm
        rw [hm]
        have hcoeff :
            (-1 : ℤ) ^ (m + (j.1 + 1) + 1) * ((-1 : ℤ) ^ (j.1 + 1) * (-1 : ℤ) ^ (m - (j.1 + 1))) =
              (-1 : ℤ) ^ (j.1 + 1 + 1) := by
          rw [← hpar, ← mul_assoc, neg_one_pow_mul_self_int, one_mul]
        calc
          (-1 : ℤ) ^ (m + (j.1 + 1) + 1) *
              ((-1 : ℤ) ^ (j.1 + 1) * ((-1 : ℤ) ^ (m - (j.1 + 1)) * w ⟨m - (j.1 + 1), by omega⟩))
            = ((-1 : ℤ) ^ (m + (j.1 + 1) + 1) *
                ((-1 : ℤ) ^ (j.1 + 1) * (-1 : ℤ) ^ (m - (j.1 + 1)))) *
                w ⟨m - (j.1 + 1), by omega⟩ := by ring
          _ = (-1 : ℤ) ^ (j.1 + 1 + 1) * w ⟨m - (j.1 + 1), by omega⟩ := by rw [hcoeff]
      · intro hne heq
        apply hne
        rw [heq, ← mul_assoc, hpar, mul_assoc]
  have hge : ∀ (ξ : ℤ),
      nonSkewCount (seqDel (seqAltNeg w) ⟨d, by omega⟩) ≤
        nonSkewCount (m := m + 1) (seqIns w p ξ) := by
    intro ξ
    dsimp only [nonSkewCount]
    have hsub : Sdel.image emb ⊆ Finset.univ.filter (fun t : Fin (m + 1) ↦
        seqIns w p ξ ⟨m + 1 + (t.1 + 1), by omega⟩ ≠
          (-1 : ℤ) ^ (t.1 + 1) * seqIns w p ξ ⟨m + 1 - (t.1 + 1), by omega⟩) := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
      simp only [Sdel, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (hmatch ξ j).mpr hj
    calc
      Sdel.card = (Sdel.image emb).card := (Finset.card_image_of_injective Sdel hemb_inj).symm
      _ ≤ _ := Finset.card_le_card hsub
  refine ⟨?_, fun b ↦ hge _⟩
  let target : ℤ := (-1 : ℤ) ^ (t₀.1 + 1) * w ⟨d, by omega⟩
  have htarget : target = 1 ∨ target = -1 := by
    rcases neg_one_pow_isBinary_int (t₀.1 + 1) with h1 | h1 <;>
      rcases CodingTheory.isBinarySeq_iff.mp hw ⟨d, by omega⟩ with h2 | h2 <;>
      simp [target, h1, h2]
  let b : Bool := decide (target = 1)
  have hb : (if b then (1 : ℤ) else -1) = target := by
    rcases htarget with h | h <;> simp [b, h]
  refine ⟨b, le_antisymm ?_ (hge _)⟩
  dsimp only [nonSkewCount]
  have heq_set :
      Finset.univ.filter (fun t : Fin (m + 1) ↦
        seqIns w p (if b then 1 else -1) ⟨m + 1 + (t.1 + 1), by omega⟩ ≠
          (-1 : ℤ) ^ (t.1 + 1) *
            seqIns w p (if b then 1 else -1) ⟨m + 1 - (t.1 + 1), by omega⟩) ⊆
      Sdel.image emb := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have htne : t ≠ t₀ := by
      intro heqt
      subst heqt
      apply ht
      have hidx1 : (⟨m + 1 + (t₀.1 + 1), by omega⟩ : Fin (2 * m + 3)) = p := Fin.ext ht₀_eq
      have hidx2 : (⟨m + 1 - (t₀.1 + 1), by omega⟩ : Fin (2 * m + 3)) = ⟨d, by omega⟩ :=
        Fin.ext (by dsimp [t₀]; omega)
      rw [hidx1, hidx2]
      have hlt1 : ¬(p.1 < p.1) := by omega
      have hlt2 : d < p.1 := by dsimp [p]; omega
      simp only [seqIns, hlt1, hlt2, ↓reduceDIte, hb, target]
    obtain ⟨j, rfl⟩ := hemb_surj t htne
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, (hmatch _ j).mp ht⟩, rfl⟩
  calc
    _ ≤ (Sdel.image emb).card := Finset.card_le_card heq_set
    _ = Sdel.card := Finset.card_image_of_injective Sdel hemb_inj

private lemma seqDel_seqRev_eq_seqRev_seqDel {n : ℕ} {α : Type*} (x : Fin (n + 1) → α)
    (i : Fin (n + 1)) :
    seqDel (seqRev x) i = seqRev (seqDel x i.rev) := by
  ext k
  simp only [seqRev_apply, seqDel]
  have hrevk : k.rev.1 = n - 1 - k.1 := by simp [Fin.val_rev]; omega
  have hrevi : i.rev.1 = n - i.1 := by simp [Fin.val_rev]
  split_ifs with h1 h2
  · omega
  · congr 1; apply Fin.ext; simp [Fin.val_rev]; omega
  · congr 1; apply Fin.ext; simp [Fin.val_rev]
  · omega

private lemma seqIns_seqRev_eq_seqRev_seqIns {n : ℕ} {α : Type*} (x : Fin n → α)
    (i : Fin (n + 1)) (ξ : α) :
    seqIns (seqRev x) i ξ = seqRev (seqIns x i.rev ξ) := by
  ext k
  simp only [seqRev_apply, seqIns]
  have hrevk : k.rev.1 = n - k.1 := by simp [Fin.val_rev]
  have hrevi : i.rev.1 = n - i.1 := by simp [Fin.val_rev]
  split_ifs
  · omega
  · omega
  · congr 1; apply Fin.ext; simp [Fin.val_rev]; omega
  · omega
  · rfl
  · omega
  · congr 1; apply Fin.ext; simp [Fin.val_rev]; omega
  · omega
  · omega

private lemma seqAltNeg_seqRev_even {m : ℕ} (x : Fin (2 * m + 2) → ℤ) :
    seqAltNeg (seqRev x) = seqNeg (seqRev (seqAltNeg x)) := by
  ext i
  simp only [CodingTheory.seqAltNeg_apply, CodingTheory.seqRev_apply, CodingTheory.seqNeg_apply]
  have hpar : (-1 : ℤ) ^ i.rev.1 = -((-1 : ℤ) ^ i.1) := by
    have hr : i.rev.1 = 2 * m + 2 - (i.1 + 1) := Fin.val_rev i
    have hm : (2 * m + 2 - (i.1 + 1)) % 2 = (i.1 + 1) % 2 := by omega
    rw [hr, neg_one_pow_parity_int hm, pow_add, pow_one, mul_neg_one]
  rw [hpar, neg_mul, neg_neg]

private lemma nonSkewCount_ins_left_eq_del_right {m : ℕ} {w : Fin (2 * m + 2) → ℤ}
    (hw : IsBinarySeq w) {d : ℕ} (hd : m + 1 ≤ d) (hdlt : d < 2 * m + 2) :
    (∃ b : Bool,
      nonSkewCount (m := m + 1) (seqIns w ⟨2 * m + 1 - d, by omega⟩ (if b then 1 else -1)) =
        nonSkewCount (seqDel (seqAltNeg w) ⟨d, hdlt⟩)) ∧
    ∀ b : Bool,
      nonSkewCount (seqDel (seqAltNeg w) ⟨d, hdlt⟩) ≤
        nonSkewCount (m := m + 1) (seqIns w ⟨2 * m + 1 - d, by omega⟩ (if b then 1 else -1)) := by
  let d' : ℕ := 2 * m + 1 - d
  have hd' : d' < m + 1 := by omega
  have hrev := nonSkewCount_ins_right_eq_del_left hw.seqRev hd'
  have hdel_eq :
      nonSkewCount (seqDel (seqAltNeg (seqRev w)) ⟨d', by omega⟩) =
        nonSkewCount (seqDel (seqAltNeg w) ⟨d, hdlt⟩) := by
    rw [seqAltNeg_seqRev_even, seqDel_seqNeg, nonSkewCount_seqNeg, seqDel_seqRev_eq_seqRev_seqDel,
      nonSkewCount_seqRev]
    have hidx : (⟨d', by omega⟩ : Fin (2 * m + 2)).rev = ⟨d, hdlt⟩ := by
      apply Fin.ext; simp [Fin.val_rev, d']; omega
    rw [hidx]
  have hins_eq : ∀ b : Bool,
      nonSkewCount (m := m + 1)
          (seqIns (seqRev w) ⟨2 * m + 2 - d', by omega⟩ (if b then 1 else -1)) =
        nonSkewCount (m := m + 1)
          (seqIns w ⟨2 * m + 1 - d, by omega⟩ (if b then 1 else -1)) := by
    intro b
    rw [seqIns_seqRev_eq_seqRev_seqIns, nonSkewCount_seqRev]
    have hidx : (⟨2 * m + 2 - d', by omega⟩ : Fin (2 * m + 3)).rev =
        ⟨2 * m + 1 - d, by omega⟩ := by
      apply Fin.ext; simp [Fin.val_rev, d']; omega
    rw [hidx]
  constructor
  · rcases hrev.1 with ⟨b, hb⟩
    exact ⟨b, by rw [← hins_eq b, hb, hdel_eq]⟩
  · intro b
    rw [← hdel_eq, ← hins_eq b]
    exact hrev.2 b

/-- Without rotation, minimizing `nonSkewCount` over all single insertions into an even-length
binary word $w \in \{-1, 1\}^{2m+2}$ equals minimizing over all single deletions from
$\mathrm{seqAltNeg}(w)$. -/
theorem min_ins_eq_min_del_seqAltNeg {m : ℕ} {w : Fin (2 * m + 2) → ℤ} (hw : IsBinarySeq w) :
    Finset.univ.inf' Finset.univ_nonempty
      (fun p : Fin (2 * m + 3) × Bool ↦
        nonSkewCount (m := m + 1) (seqIns w p.1 (if p.2 then 1 else -1))) =
    Finset.univ.inf' Finset.univ_nonempty
      (fun d : Fin (2 * m + 2) ↦ nonSkewCount (seqDel (seqAltNeg w) d)) := by
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro d _
    by_cases hd : d.1 < m + 1
    · obtain ⟨b, hb⟩ := (nonSkewCount_ins_right_eq_del_left hw hd).1
      have hfin : (⟨d.1, by omega⟩ : Fin (2 * m + 2)) = d := Fin.ext rfl
      rw [hfin] at hb
      rw [← hb]
      let p : Fin (2 * m + 3) := ⟨2 * m + 2 - d.1, by omega⟩
      exact Finset.inf'_le _ (Finset.mem_univ (p, b))
    · obtain ⟨b, hb⟩ := (nonSkewCount_ins_left_eq_del_right hw (by omega) d.2).1
      have hfin : (⟨d.1, d.2⟩ : Fin (2 * m + 2)) = d := Fin.ext rfl
      rw [hfin] at hb
      rw [← hb]
      let p : Fin (2 * m + 3) := ⟨2 * m + 1 - d.1, by omega⟩
      exact Finset.inf'_le _ (Finset.mem_univ (p, b))
  · rw [Finset.le_inf'_iff]
    rintro ⟨p, b⟩ _
    by_cases hp1 : p.1 < m + 1
    · let d : Fin (2 * m + 2) := ⟨2 * m + 1 - p.1, by omega⟩
      have hd_ge : m + 1 ≤ d.1 := by dsimp [d]; omega
      have hle := (nonSkewCount_ins_left_eq_del_right hw hd_ge d.2).2 b
      have hp_eq : (⟨2 * m + 1 - d.1, by omega⟩ : Fin (2 * m + 3)) = p :=
        Fin.ext (by dsimp [d]; omega)
      rw [hp_eq] at hle
      exact le_trans (Finset.inf'_le _ (Finset.mem_univ d)) hle
    · by_cases hp2 : p.1 = m + 1
      · obtain ⟨b', hb'⟩ := nonSkewCount_ins_center_ge_succ hw (if b then 1 else -1)
        have hp_eq : (⟨m + 1, by omega⟩ : Fin (2 * m + 3)) = p := Fin.ext hp2.symm
        rw [hp_eq] at hb'
        have hle := (nonSkewCount_ins_right_eq_del_left hw (by omega : m < m + 1)).2 b'
        have hidx : (⟨2 * m + 2 - m, by omega⟩ : Fin (2 * m + 3)) = ⟨m + 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at hle
        exact le_trans (Finset.inf'_le _ (Finset.mem_univ (⟨m, by omega⟩ : Fin (2 * m + 2))))
          (le_trans hle hb')
      · let d : Fin (2 * m + 2) := ⟨2 * m + 2 - p.1, by omega⟩
        have hd_lt : d.1 < m + 1 := by dsimp [d]; omega
        have hle := (nonSkewCount_ins_right_eq_del_left hw hd_lt).2 b
        have hp_eq : (⟨2 * m + 2 - d.1, by omega⟩ : Fin (2 * m + 3)) = p :=
          Fin.ext (by dsimp [d]; omega)
        rw [hp_eq] at hle
        exact le_trans (Finset.inf'_le _ (Finset.mem_univ d)) hle

/-- **Insertion–Deletion Duality Theorem**: for every even-length binary sequence
$S \in \{-1, 1\}^{2m+2}$, the insertion branch of Eq. (9) equals the deletion branch of
$\mathrm{seqAltNeg}(S)$: $d_{\mathrm{ins}}(S) = d_{\mathrm{del}}(\mathrm{seqAltNeg}(S))$. -/
theorem evenInsSkewDeviation_eq_evenDelSkewDeviation_seqAltNeg {m : ℕ}
    {x : Fin (2 * m + 2) → ℤ} (hx : IsBinarySeq x) :
    evenInsSkewDeviation x = evenDelSkewDeviation (seqAltNeg x) := by
  have hrot_del : ∀ r : Fin (2 * m + 2),
      Finset.univ.inf' Finset.univ_nonempty
        (fun p : Fin (2 * m + 3) × Bool ↦
          nonSkewCount (m := m + 1) (seqIns (seqRot x r.1) p.1 (if p.2 then 1 else -1))) =
      Finset.univ.inf' Finset.univ_nonempty
        (fun d : Fin (2 * m + 2) ↦ nonSkewCount (seqDel (seqRot (seqAltNeg x) r.1) d)) := by
    intro r
    rw [min_ins_eq_min_del_seqAltNeg (isBinarySeq_seqRot hx r.1)]
    rw [seqRot_seqAltNeg_even]
    split_ifs
    · rfl
    · congr 1
      ext d
      rw [seqDel_seqNeg, nonSkewCount_seqNeg]
  apply le_antisymm
  · rw [evenDelSkewDeviation, Finset.le_inf'_iff]
    rintro ⟨r, d⟩ _
    have h1 : Finset.univ.inf' Finset.univ_nonempty
        (fun p : Fin (2 * m + 3) × Bool ↦
          nonSkewCount (m := m + 1) (seqIns (seqRot x r.1) p.1 (if p.2 then 1 else -1))) ≤
        nonSkewCount (seqDel (seqRot (seqAltNeg x) r.1) d) := by
      rw [hrot_del r]
      exact Finset.inf'_le _ (Finset.mem_univ d)
    have h2 : evenInsSkewDeviation x ≤
        Finset.univ.inf' Finset.univ_nonempty
          (fun p : Fin (2 * m + 3) × Bool ↦
            nonSkewCount (m := m + 1) (seqIns (seqRot x r.1) p.1 (if p.2 then 1 else -1))) := by
      rw [Finset.le_inf'_iff]
      rintro ⟨i, b⟩ _
      exact evenInsSkewDeviation_le x r i b
    exact le_trans h2 h1
  · rw [evenInsSkewDeviation, Finset.le_inf'_iff]
    rintro ⟨r, i, b⟩ _
    have h1 : Finset.univ.inf' Finset.univ_nonempty
        (fun d : Fin (2 * m + 2) ↦ nonSkewCount (seqDel (seqRot (seqAltNeg x) r.1) d)) ≤
        nonSkewCount (m := m + 1) (seqIns (seqRot x r.1) i (if b then 1 else -1)) := by
      rw [← hrot_del r]
      exact Finset.inf'_le _ (Finset.mem_univ (i, b))
    have h2 : evenDelSkewDeviation (seqAltNeg x) ≤
        Finset.univ.inf' Finset.univ_nonempty
          (fun d : Fin (2 * m + 2) ↦ nonSkewCount (seqDel (seqRot (seqAltNeg x) r.1) d)) := by
      rw [Finset.le_inf'_iff]
      intro d _
      exact evenDelSkewDeviation_le (seqAltNeg x) r d
    exact le_trans h2 h1

/-- Dual form of Insertion–Deletion Duality:
$d_{\mathrm{del}}(S) = d_{\mathrm{ins}}(\mathrm{seqAltNeg}(S))$. -/
theorem evenDelSkewDeviation_eq_evenInsSkewDeviation_seqAltNeg {m : ℕ}
    {x : Fin (2 * m + 2) → ℤ} (hx : IsBinarySeq x) :
    evenDelSkewDeviation x = evenInsSkewDeviation (seqAltNeg x) := by
  rw [evenInsSkewDeviation_eq_evenDelSkewDeviation_seqAltNeg hx.seqAltNeg]
  simp only [CodingTheory.seqAltNeg_seqAltNeg]

/-- Eq. (9)'s deviation metric $d(S)$ equals
$\min(d_{\mathrm{del}}(S), d_{\mathrm{del}}(\mathrm{seqAltNeg}(S)))$ on every even-length
binary sequence. -/
theorem evenSkewDeviation_eq_min_del_alt {m : ℕ} {x : Fin (2 * m + 2) → ℤ}
    (hx : IsBinarySeq x) :
    evenSkewDeviation x = min (evenDelSkewDeviation x) (evenDelSkewDeviation (seqAltNeg x)) := by
  rw [evenSkewDeviation, evenInsSkewDeviation_eq_evenDelSkewDeviation_seqAltNeg hx, min_comm]

/-- Eq. (9)'s deviation metric $d(S)$ is invariant under alternating negation (`seqAltNeg`). -/
theorem evenSkewDeviation_seqAltNeg {m : ℕ} {x : Fin (2 * m + 2) → ℤ} (hx : IsBinarySeq x) :
    evenSkewDeviation (seqAltNeg x) = evenSkewDeviation x := by
  rw [evenSkewDeviation_eq_min_del_alt hx.seqAltNeg, evenSkewDeviation_eq_min_del_alt hx]
  simp only [CodingTheory.seqAltNeg_seqAltNeg]
  rw [min_comm]

/-- Deletion branch $d_{\mathrm{del}}(S)$ is invariant under complementation (`seqNeg`). -/
theorem evenDelSkewDeviation_seqNeg {m : ℕ} (x : Fin (2 * m + 2) → ℤ) :
    evenDelSkewDeviation (seqNeg x) = evenDelSkewDeviation x := by
  dsimp only [evenDelSkewDeviation]
  congr 1
  ext ⟨r, d⟩
  rw [seqRot_seqNeg, seqDel_seqNeg, nonSkewCount_seqNeg]

/-- Eq. (9)'s deviation metric $d(S)$ is invariant under complementation (`seqNeg`). -/
theorem evenSkewDeviation_seqNeg {m : ℕ} {x : Fin (2 * m + 2) → ℤ} (hx : IsBinarySeq x) :
    evenSkewDeviation (seqNeg x) = evenSkewDeviation x := by
  have hcomm : seqAltNeg (seqNeg x) = seqNeg (seqAltNeg x) := by
    ext i; simp [CodingTheory.seqAltNeg_apply, CodingTheory.seqNeg_apply]
  rw [evenSkewDeviation_eq_min_del_alt hx.seqNeg, evenSkewDeviation_eq_min_del_alt hx,
    evenDelSkewDeviation_seqNeg, hcomm, evenDelSkewDeviation_seqNeg]

/-- Deletion branch $d_{\mathrm{del}}(S)$ is invariant under cyclic rotation (`seqRot`). -/
theorem evenDelSkewDeviation_seqRot {m : ℕ} (x : Fin (2 * m + 2) → ℤ) (r₀ : ℕ) :
    evenDelSkewDeviation (seqRot x r₀) = evenDelSkewDeviation x := by
  apply le_antisymm
  · conv_rhs => rw [evenDelSkewDeviation]
    rw [Finset.le_inf'_iff]
    rintro ⟨r, d⟩ _
    let r' : Fin (2 * m + 2) :=
      ⟨(r.1 + (2 * m + 2 - r₀ % (2 * m + 2))) % (2 * m + 2), Nat.mod_lt _ (by omega)⟩
    have hrot : seqRot (seqRot x r₀) r'.1 = seqRot x r.1 := by
      rw [seqRot_add, ← seqRot_mod x (r₀ + r'.1)]
      have hmod : (r₀ + r'.1) % (2 * m + 2) = r.1 := by
        dsimp only [r']
        have hlt : r.1 < 2 * m + 2 := r.2
        have hrm : r₀ % (2 * m + 2) < 2 * m + 2 := Nat.mod_lt _ (by omega)
        have h1 : (r₀ + (r.1 + (2 * m + 2 - r₀ % (2 * m + 2))) % (2 * m + 2)) % (2 * m + 2) =
            (r₀ % (2 * m + 2) + (r.1 + (2 * m + 2 - r₀ % (2 * m + 2)))) % (2 * m + 2) := by
          rw [Nat.add_mod r₀, Nat.mod_mod]
          symm
          rw [Nat.add_mod (r₀ % (2 * m + 2)), Nat.mod_mod]
        rw [h1]
        have h2 : r₀ % (2 * m + 2) + (r.1 + (2 * m + 2 - r₀ % (2 * m + 2))) =
            r.1 + (2 * m + 2) := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [hmod]
    rw [← hrot]
    exact evenDelSkewDeviation_le (seqRot x r₀) r' d
  · conv_rhs => rw [evenDelSkewDeviation]
    rw [Finset.le_inf'_iff]
    rintro ⟨r, d⟩ _
    let r' : Fin (2 * m + 2) := ⟨(r₀ + r.1) % (2 * m + 2), Nat.mod_lt _ (by omega)⟩
    have hrot : seqRot (seqRot x r₀) r.1 = seqRot x r'.1 := by
      rw [seqRot_add, ← seqRot_mod x (r₀ + r.1)]
    rw [hrot]
    exact evenDelSkewDeviation_le x r' d

/-- Eq. (9)'s deviation metric $d(S)$ is invariant under cyclic rotation (`seqRot`). -/
theorem evenSkewDeviation_seqRot {m : ℕ} {x : Fin (2 * m + 2) → ℤ} (hx : IsBinarySeq x)
    (r₀ : ℕ) :
    evenSkewDeviation (seqRot x r₀) = evenSkewDeviation x := by
  rw [evenSkewDeviation_eq_min_del_alt (isBinarySeq_seqRot hx r₀),
    evenSkewDeviation_eq_min_del_alt hx, evenDelSkewDeviation_seqRot]
  have halt : evenDelSkewDeviation (seqAltNeg (seqRot x r₀)) =
      evenDelSkewDeviation (seqAltNeg x) := by
    have h := seqRot_seqAltNeg_even x r₀
    by_cases hr : r₀ % 2 = 0
    · simp only [hr, ↓reduceIte] at h
      rw [← h, evenDelSkewDeviation_seqRot]
    · simp only [hr, ↓reduceIte] at h
      have hneg := congrArg seqNeg h
      simp only [CodingTheory.seqNeg_seqNeg] at hneg
      rw [← hneg, evenDelSkewDeviation_seqNeg, evenDelSkewDeviation_seqRot]
  rw [halt]

/-- Odd-length rotational deviation $d_{\mathrm{odd}}(S)$ is invariant under complementation. -/
theorem oddSkewDeviation_seqNeg {m : ℕ} (x : Fin (2 * m + 1) → ℤ) :
    oddSkewDeviation (seqNeg x) = oddSkewDeviation x := by
  dsimp only [oddSkewDeviation]
  congr 1
  ext r
  rw [seqRot_seqNeg, nonSkewCount_seqNeg]

end Papers.arxiv_2504_00987
