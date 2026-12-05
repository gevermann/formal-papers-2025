module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaimei Huang, Sherry H. F. Yan, "Further
   results on $r$-Euler-Mahonian statistics", arXiv:2501.12083,
   https://arxiv.org/abs/2501.12083v1, DOI: https://doi.org/10.1016/j.aam.2025.102882. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12083.DomainLabel
public import Papers.arxiv_2501_12083.Step1Counting

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

/-!
# Shared Permutation Transport, Word-Inversion, and Step-3/4 Rotation Helpers

This module collects the file-shared list-permutation transport operations (`permOfListPerm`,
`moveIdxPerm`), `gGapLevelExcWord`/`gGapLevelNexcWord` inversion-count identities, Step-1 shift
excedance characterizations, and Step-3/4 left-rotation machinery (`leftAddExcl`, `rotDownList`,
`rotDownPerm`, `wordInvCount_gapLevelExcWord_rotDownPerm_mul`) used across the construction of
$\alpha_{n,g,\ell}$, $\beta_{n,g,\ell}$, $\beta^*_{n,g,\ell}$, $\gamma_{n,g,\ell}$, and
$\delta_{n,g,\ell}$.

## Main declarations

* `mem_formPerm_iff_of_nodup`, `image_perm_eq_of_mapsTo`, `head_sort_eq_min'`,
  `getLast_sort_eq_max'`, `head_reverse_sort_eq_max'`, `getLast_reverse_sort_eq_min'`,
  `reverse_sort_getElem_succ_eq_max'`: finite set sort and `formPerm` helpers.
* `permOfListPerm`, `perm_moveIdxList`, `moveIdxPerm`: `Equiv.Perm` transport along `List.Perm`.
* `wordInvCount_gapLevelExcWord_eq_card`, `wordInvCount_gapLevelNexcWord_eq_card`,
  `wordInvCount_insert_between`, `wordInvCount_moveMinToEnd`, `wordInvCount_moveMinTo`:
  subword inversion formulas.
* `shiftAddLevelCycle_image_excl_add`, `mem_excp_shiftAddLevelVal_iff`,
  `mem_excp_add_shiftAddLevelVal_iff`, `shiftAddLevelVal_lt_min_iff`,
  `mem_gapLevelExcp_level_of_ge`, `card_filter_lt_of_ge_level`: Step-1 shift excedance API.
* `leftAddExcl`, `rotDownList`, `rotDownPerm`, `gapLevelExcp_rotDownPerm_mul`,
  `wordInvCount_gapLevelExcWord_rotDownPerm_mul`: shared left-rotation invariance and inversion
  formula.

## Source correspondence

- `main.tex` (`arXiv:2501.12083v1`):
  - L503--517, L693--714, L903--938, L1562--1581: shared list/cycle rotations and
    word-inversion counting across $\alpha$, $\beta$, $\gamma$, and $\beta^*$.

## Formalization Notes

None for the definitions and theorems in this module.
-/

public section

namespace Papers.arxiv_2501_12083

open Equiv

/-! ### Section 1: Cycle, Finset-Sort, and Pairwise Inversion Helpers -/

section CycleSortHelpers

/-- Membership in `l` is invariant under `l.formPerm` when `l.Nodup`. -/
theorem mem_formPerm_iff_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (z : α) : l.formPerm z ∈ l ↔ z ∈ l := by
  constructor <;> intro hz
  · by_contra hnot; rw [List.formPerm_apply_of_notMem hnot] at hz; exact hnot hz
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    rw [List.formPerm_apply_getElem l hl k hk]
    exact List.getElem_mem (Nat.mod_lt (k + 1) (lt_of_le_of_lt (Nat.zero_le k) hk))

/-- A finite set `T` mapped into itself by a permutation `σ` satisfies `T.image σ = T`. -/
theorem image_perm_eq_of_mapsTo {α : Type*} [DecidableEq α] (σ : Perm α)
    (T : Finset α) (h : ∀ a ∈ T, σ a ∈ T) : T.image σ = T :=
  Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr h)
    (Finset.card_image_of_injective T σ.injective).ge

/-- Reversing the ascending sort of a finite set yields a strictly decreasing list. -/
theorem reverse_sort_sortedGT {α : Type*} [LinearOrder α] (T : Finset α) :
    ((T.sort (· ≤ ·)).reverse).SortedGT :=
  (Finset.sortedLT_sort T).reverse

/-- The head of `T.sort (· ≤ ·)` equals `T.min'` for nonempty `T`. -/
theorem head_sort_eq_min' {α : Type*} [LinearOrder α] (T : Finset α) (hne : T.Nonempty) :
    (T.sort (· ≤ ·)).head (by
      rcases hne with ⟨a, ha⟩
      exact List.ne_nil_of_mem ((Finset.mem_sort (· ≤ ·)).mpr ha)) = T.min' hne := by
  have hneL : T.sort (· ≤ ·) ≠ [] := by
    rcases hne with ⟨a, ha⟩
    exact List.ne_nil_of_mem ((Finset.mem_sort (· ≤ ·)).mpr ha)
  apply le_antisymm
  · obtain ⟨k, _, hkeq⟩ := List.getElem_of_mem
      ((Finset.mem_sort (· ≤ ·)).mpr (Finset.min'_mem T hne))
    rw [List.head_eq_getElem_zero hneL]
    exact ((Finset.sortedLT_sort T).strictMono_get.monotone
      (Fin.le_def.mpr (Nat.zero_le k))).trans_eq hkeq
  · exact Finset.min'_le T _ ((Finset.mem_sort (· ≤ ·)).mp (List.head_mem hneL))

/-- The last element of `T.sort (· ≤ ·)` equals `T.max'` for nonempty `T`. -/
theorem getLast_sort_eq_max' {α : Type*} [LinearOrder α] (T : Finset α) (hne : T.Nonempty) :
    (T.sort (· ≤ ·)).getLast (by
      rcases hne with ⟨a, ha⟩
      exact List.ne_nil_of_mem ((Finset.mem_sort (· ≤ ·)).mpr ha)) = T.max' hne := by
  have hneL : T.sort (· ≤ ·) ≠ [] := by
    rcases hne with ⟨a, ha⟩
    exact List.ne_nil_of_mem ((Finset.mem_sort (· ≤ ·)).mpr ha)
  apply le_antisymm
  · exact Finset.le_max' T _ ((Finset.mem_sort (· ≤ ·)).mp (List.getLast_mem hneL))
  · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem
      ((Finset.mem_sort (· ≤ ·)).mpr (Finset.max'_mem T hne))
    rw [List.getLast_eq_getElem hneL, ← hkeq]
    exact (Finset.sortedLT_sort T).strictMono_get.monotone
      (Fin.le_def.mpr (Nat.le_sub_one_of_lt hk))

/-- The head of `(T.sort (· ≤ ·)).reverse` equals `T.max'` for nonempty `T`. -/
theorem head_reverse_sort_eq_max' {α : Type*} [LinearOrder α] (T : Finset α)
    (hne : T.Nonempty) :
    ((T.sort (· ≤ ·)).reverse).head (by
      rcases hne with ⟨a, ha⟩
      exact List.ne_nil_of_mem (List.mem_reverse.mpr ((Finset.mem_sort (· ≤ ·)).mpr ha))) =
      T.max' hne := by
  rw [List.head_reverse]; exact getLast_sort_eq_max' T hne

/-- The last element of `(T.sort (· ≤ ·)).reverse` equals `T.min'` for nonempty `T`. -/
theorem getLast_reverse_sort_eq_min' {α : Type*} [LinearOrder α] (T : Finset α)
    (hne : T.Nonempty) :
    ((T.sort (· ≤ ·)).reverse).getLast (by
      rcases hne with ⟨a, ha⟩
      exact List.ne_nil_of_mem (List.mem_reverse.mpr ((Finset.mem_sort (· ≤ ·)).mpr ha))) =
      T.min' hne := by
  rw [List.getLast_reverse]; exact head_sort_eq_min' T hne

/-- The `(k + 1)`-th entry of `(T.sort (· ≤ ·)).reverse` is the largest element of `T`
strictly below the `k`-th entry. -/
theorem reverse_sort_getElem_succ_eq_max' {α : Type*} [LinearOrder α] (T : Finset α)
    {k : ℕ} (hk : k + 1 < (T.sort (· ≤ ·)).reverse.length) :
    let r := (T.sort (· ≤ ·)).reverse
    r[k + 1] = (T.filter fun y ↦ y < r[k]).max' ⟨r[k + 1], Finset.mem_filter.mpr
      ⟨(Finset.mem_sort (· ≤ ·)).mp (List.mem_reverse.mp (List.getElem_mem hk)),
        (List.pairwise_iff_getElem.mp (reverse_sort_sortedGT T).pairwise) k (k + 1)
          (by omega) hk (Nat.lt_succ_self k)⟩⟩ := by
  dsimp only
  set r := (T.sort (· ≤ ·)).reverse
  have hr_gt := List.pairwise_iff_getElem.mp (reverse_sort_sortedGT T).pairwise
  apply le_antisymm
  · exact Finset.le_max' _ _ (Finset.mem_filter.mpr
      ⟨(Finset.mem_sort (· ≤ ·)).mp (List.mem_reverse.mp (List.getElem_mem hk)),
        hr_gt k (k + 1) (by omega) hk (Nat.lt_succ_self k)⟩)
  · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    obtain ⟨hyT, hylt⟩ := Finset.mem_filter.mp hy
    obtain ⟨n, hn, hneq⟩ := List.getElem_of_mem
      (List.mem_reverse.mpr ((Finset.mem_sort (· ≤ ·)).mpr hyT))
    have hkn : k < n := by
      by_contra hnot
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hnot) with rfl | hnk
      · exact lt_irrefl _ (hneq ▸ hylt)
      · exact lt_asymm hylt (hneq ▸ hr_gt n k hn (by omega) hnk)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkn) with heq | hkn'
    · have : k + 1 = n := heq; subst this; exact le_of_eq hneq.symm
    · exact le_of_lt (hneq ▸ hr_gt (k + 1) n hk hn hkn')

/-- Word inversion count of `((List.finRange n).filter P).map f` as a filtered pair count. -/
theorem wordInvCount_map_filter_finRange {n : ℕ} {α : Type*} [LinearOrder α]
    (P : Fin n → Bool) (f : Fin n → α) :
    (((List.finRange n).filter P).map f).wordInvCount =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        P p.1 = true ∧ P p.2 = true ∧ p.1 < p.2 ∧ f p.2 < f p.1).card := by
  let L := (List.finRange n).filter P
  have hLs : L.SortedLT := List.sortedLT_iff_pairwise.mpr
    ((List.sortedLT_finRange n).pairwise.filter _)
  rw [List.wordInvCount_def, List.wordInversions_def]
  refine Finset.card_bij
    (fun (ij : Fin (L.map f).length × Fin (L.map f).length) _ ↦
      (L[ij.1.val]'(by have := ij.1.isLt; simp only [List.length_map] at this; exact this),
       L[ij.2.val]'(by have := ij.2.isLt; simp only [List.length_map] at this; exact this)))
    (fun ij hij ↦ by
      simp only [Finset.mem_inversions, Finset.mem_univ, true_and, List.get_eq_getElem,
        List.getElem_map] at hij
      have h1 := List.getElem_mem (show ij.1.val < L.length by
        have := ij.1.isLt; simp only [List.length_map] at this; exact this)
      have h2 := List.getElem_mem (show ij.2.val < L.length by
        have := ij.2.isLt; simp only [List.length_map] at this; exact this)
      simp only [L, List.mem_filter, List.mem_finRange, true_and] at h1 h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2,
        hLs.getElem_lt_getElem_of_lt hij.1, hij.2⟩)
    (fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      exact Prod.ext (Fin.ext (hLs.nodup.getElem_inj_iff.mp h1))
        (Fin.ext (hLs.nodup.getElem_inj_iff.mp h2)))
    (fun ⟨a, b⟩ hab ↦ by
      obtain ⟨_, haP, hbP, hab_lt, hfab⟩ := Finset.mem_filter.mp hab
      obtain ⟨ia, hia, haeq⟩ := List.getElem_of_mem
        (show a ∈ L from List.mem_filter.mpr ⟨List.mem_finRange a, haP⟩)
      obtain ⟨ib, hib, hbeq⟩ := List.getElem_of_mem
        (show b ∈ L from List.mem_filter.mpr ⟨List.mem_finRange b, hbP⟩)
      have hiab : ia < ib := Nat.lt_of_not_ge fun hge ↦ not_le_of_gt hab_lt (by
        have hle := hLs.strictMono_get.monotone (show (⟨ib, hib⟩ : Fin _) ≤ ⟨ia, hia⟩ from hge)
        change L[ib] ≤ L[ia] at hle; rwa [hbeq, haeq] at hle)
      refine ⟨(⟨ia, by simp [L, hia]⟩, ⟨ib, by simp [L, hib]⟩), ?_, Prod.ext haeq hbeq⟩
      simp only [Finset.mem_inversions, Finset.mem_univ, true_and, List.get_eq_getElem,
        List.getElem_map, Fin.lt_def]
      dsimp only [L] at haeq hbeq
      exact ⟨hiab, by rw [haeq, hbeq]; exact hfab⟩)

/-- Inversion count of `τ.gGapLevelExcWord g L` as a filtered pair cardinality. -/
theorem wordInvCount_gapLevelExcWord_eq_card {N : ℕ} (τ : Perm (Fin N)) (g L : ℕ) :
    (τ.gGapLevelExcWord g L).wordInvCount =
      ((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
        p.1 < p.2 ∧ p.1 ∈ τ.gGapLevelExcedanceLetterPos g L ∧
          p.2 ∈ τ.gGapLevelExcedanceLetterPos g L ∧ τ p.2 < τ p.1).card := by
  rw [Perm.gGapLevelExcWord_def, wordInvCount_map_filter_finRange]
  congr 1; ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    decide_eq_true_eq]; tauto

/-- Inversion count of `τ.gGapLevelNexcWord g L` as a filtered pair cardinality. -/
theorem wordInvCount_gapLevelNexcWord_eq_card {N : ℕ} (τ : Perm (Fin N)) (g L : ℕ) :
    (τ.gGapLevelNexcWord g L).wordInvCount =
      ((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
        p.1 < p.2 ∧ p.1 ∉ τ.gGapLevelExcedanceLetterPos g L ∧
          p.2 ∉ τ.gGapLevelExcedanceLetterPos g L ∧ τ p.2 < τ p.1).card := by
  rw [Perm.gGapLevelNexcWord_def, wordInvCount_map_filter_finRange]
  congr 1; ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    decide_eq_true_eq]; tauto

/-- Inversion count of `u ++ a :: v` decomposed by inserting `a` between `u` and `v`. -/
theorem wordInvCount_insert_between {α : Type*} [LinearOrder α] (u v : List α) (a : α) :
    (u ++ a :: v).wordInvCount =
      (u ++ v).wordInvCount + u.countP (fun y ↦ decide (a < y)) +
        v.countP (fun y ↦ decide (y < a)) := by
  rw [List.wordInvCount_append, List.wordInvCount_append, List.wordInvCount_cons]
  have hs : (u.map fun x ↦ (a :: v).countP (· < x)).sum =
      u.countP (fun y ↦ decide (a < y)) + (u.map fun x ↦ v.countP (· < x)).sum := by
    induction u with
    | nil => simp
    | cons b u ih =>
      rw [List.map_cons, List.sum_cons, ih, List.countP_cons, List.countP_cons,
        List.map_cons, List.sum_cons]
      omega
  rw [hs]; omega

private lemma insertIdx_eq_take_drop {α : Type*} (w : List α) {i : ℕ} (hi : i ≤ w.length)
    (x : α) : w.insertIdx i x = w.take i ++ x :: w.drop i := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    cases w with
    | nil => simp only [List.length_nil] at hi; omega
    | cons a w =>
      simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append]
      exact congrArg (a :: ·) (ih w (by simpa using hi))

/-- Moving a strict minimum `w[p]` to the opposite position `w.length - 1 - p` and replacing it
with a strict maximum `y` preserves `wordInvCount`. -/
theorem wordInvCount_moveMinToEnd {α : Type*} [LinearOrder α] (w : List α) {p : ℕ}
    (hp : p < w.length) (y : α) (hmin : ∀ z ∈ w.eraseIdx p, w[p] < z)
    (hmax : ∀ z ∈ w.eraseIdx p, z < y) :
    ((w.eraseIdx p).insertIdx (w.length - 1 - p) y).wordInvCount = w.wordInvCount := by
  have hlen : (w.eraseIdx p).length = w.length - 1 := by
    rw [List.length_eraseIdx, ite_eq_left hp]
  have hp_le : p ≤ (w.eraseIdx p).length := by omega
  have hq_le : w.length - 1 - p ≤ (w.eraseIdx p).length := by omega
  have hw_eq : w = (w.eraseIdx p).take p ++ w[p] :: (w.eraseIdx p).drop p := by
    conv_lhs => rw [← List.insertIdx_eraseIdx_getElem hp]
    exact insertIdx_eq_take_drop _ hp_le _
  have hy_eq : (w.eraseIdx p).insertIdx (w.length - 1 - p) y =
      (w.eraseIdx p).take (w.length - 1 - p) ++ y :: (w.eraseIdx p).drop (w.length - 1 - p) :=
    insertIdx_eq_take_drop _ hq_le _
  have hc1 : ((w.eraseIdx p).take p).countP (fun z ↦ decide (w[p] < z)) = p := by
    rw [List.countP_eq_length_filter, List.filter_eq_self.mpr fun z hz ↦
        decide_eq_true (hmin z (List.mem_of_mem_take hz)), List.length_take_of_le hp_le]
  have hc2 : ((w.eraseIdx p).drop p).countP (fun z ↦ decide (z < w[p])) = 0 := by
    rw [List.countP_eq_zero]; intro z hz
    simp only [decide_eq_true_eq, not_lt]; exact (hmin z (List.mem_of_mem_drop hz)).le
  have hc3 : ((w.eraseIdx p).take (w.length - 1 - p)).countP (fun z ↦ decide (y < z)) = 0 := by
    rw [List.countP_eq_zero]; intro z hz
    simp only [decide_eq_true_eq, not_lt]; exact (hmax z (List.mem_of_mem_take hz)).le
  have hc4 : ((w.eraseIdx p).drop (w.length - 1 - p)).countP (fun z ↦ decide (z < y)) = p := by
    rw [List.countP_eq_length_filter, List.filter_eq_self.mpr fun z hz ↦
        decide_eq_true (hmax z (List.mem_of_mem_drop hz)), List.length_drop]; omega
  conv_rhs => rw [hw_eq]
  rw [hy_eq, wordInvCount_insert_between, wordInvCount_insert_between,
    List.take_append_drop, List.take_append_drop, hc1, hc2, hc3, hc4]; omega

/-- Moving a strict minimum `w[p]` from index `p` to index `q` shifts `wordInvCount` by
`q - p` (expressed additively as `new + p = old + q`). -/
theorem wordInvCount_moveMinTo {α : Type*} [LinearOrder α] (w : List α) {p q : ℕ}
    (hp : p < w.length) (hq : q < w.length) (hmin : ∀ z ∈ w.eraseIdx p, w[p] < z) :
    ((w.eraseIdx p).insertIdx q w[p]).wordInvCount + p = w.wordInvCount + q := by
  have hlen : (w.eraseIdx p).length = w.length - 1 := by
    rw [List.length_eraseIdx, ite_eq_left hp]
  have hp_le : p ≤ (w.eraseIdx p).length := by omega
  have hq_le : q ≤ (w.eraseIdx p).length := by omega
  have hw_eq : w = (w.eraseIdx p).take p ++ w[p] :: (w.eraseIdx p).drop p := by
    conv_lhs => rw [← List.insertIdx_eraseIdx_getElem hp]
    exact insertIdx_eq_take_drop _ hp_le _
  have hq_eq : (w.eraseIdx p).insertIdx q w[p] =
      (w.eraseIdx p).take q ++ w[p] :: (w.eraseIdx p).drop q :=
    insertIdx_eq_take_drop _ hq_le _
  have htake : ∀ k ≤ (w.eraseIdx p).length,
      ((w.eraseIdx p).take k).countP (fun z ↦ decide (w[p] < z)) = k := fun k hk ↦ by
    rw [List.countP_eq_length_filter, List.filter_eq_self.mpr fun z hz ↦
        decide_eq_true (hmin z (List.mem_of_mem_take hz)), List.length_take_of_le hk]
  have hdrop : ∀ k : ℕ,
      ((w.eraseIdx p).drop k).countP (fun z ↦ decide (z < w[p])) = 0 := fun k ↦ by
    rw [List.countP_eq_zero]; intro z hz
    simp only [decide_eq_true_eq, not_lt]; exact (hmin z (List.mem_of_mem_drop hz)).le
  conv_rhs => rw [hw_eq]
  rw [hq_eq, wordInvCount_insert_between, wordInvCount_insert_between,
    List.take_append_drop, List.take_append_drop, htake q hq_le, htake p hp_le, hdrop q, hdrop p]
  omega

end CycleSortHelpers

/-! ### Section 2: List-Permutation Transport (`permOfListPerm`, `moveIdxPerm`) -/

section ListPermTransport

private def listMapFun {α : Type*} [DecidableEq α] (L₁ L₂ : List α)
    (hlen : L₁.length = L₂.length) (a : α) : α :=
  if h : a ∈ L₁ then L₂[L₁.idxOf a]'(hlen ▸ List.idxOf_lt_length_of_mem h) else a

private lemma listMapFun_left_inv {α : Type*} [DecidableEq α] (L₁ L₂ : List α)
    (h1 : L₁.Nodup) (hp : L₁.Perm L₂) (a : α) :
    listMapFun L₂ L₁ hp.length_eq.symm (listMapFun L₁ L₂ hp.length_eq a) = a := by
  have h2 : L₂.Nodup := hp.nodup_iff.mp h1
  by_cases ha : a ∈ L₁
  · have hi : L₁.idxOf a < L₁.length := List.idxOf_lt_length_of_mem ha
    have hmem : L₂[L₁.idxOf a]'(hp.length_eq ▸ hi) ∈ L₂ := List.getElem_mem _
    simp only [listMapFun, dite_eq_left ha, dite_eq_left hmem,
      h2.idxOf_getElem (L₁.idxOf a) (hp.length_eq ▸ hi), List.getElem_idxOf hi]
  · have ha2 : a ∉ L₂ := mt hp.mem_iff.mpr ha
    simp only [listMapFun, dite_eq_right ha, dite_eq_right ha2]

/-- Permutation on `α` mapping `L₁[i] ↦ L₂[i]` and fixing elements outside `L₁`, given
`L₁.Nodup` and `L₁.Perm L₂`. -/
def permOfListPerm {α : Type*} [DecidableEq α] (L₁ L₂ : List α) (h1 : L₁.Nodup)
    (hp : L₁.Perm L₂) : Perm α :=
  Equiv.mk (listMapFun L₁ L₂ hp.length_eq) (listMapFun L₂ L₁ hp.length_eq.symm)
    (listMapFun_left_inv L₁ L₂ h1 hp)
    (listMapFun_left_inv L₂ L₁ (hp.nodup_iff.mp h1) hp.symm)

/-- Definitional expansion of `permOfListPerm`. -/
theorem permOfListPerm_def {α : Type*} [DecidableEq α] (L₁ L₂ : List α) (h1 : L₁.Nodup)
    (hp : L₁.Perm L₂) (a : α) :
    permOfListPerm L₁ L₂ h1 hp a =
      if h : a ∈ L₁ then L₂[L₁.idxOf a]'(hp.length_eq ▸ List.idxOf_lt_length_of_mem h)
      else a := by rfl

/-- `permOfListPerm L₁ L₂` maps `L₁[i]` to `L₂[i]`. -/
@[simp, grind =]
theorem permOfListPerm_apply_getElem {α : Type*} [DecidableEq α] (L₁ L₂ : List α)
    (h1 : L₁.Nodup) (hp : L₁.Perm L₂) {i : ℕ} (hi : i < L₁.length) :
    permOfListPerm L₁ L₂ h1 hp L₁[i] = L₂[i]'(hp.length_eq ▸ hi) := by
  rw [permOfListPerm_def, dite_eq_left (List.getElem_mem hi)]
  simp_rw [h1.idxOf_getElem i hi]

/-- `permOfListPerm L₁ L₂` fixes elements outside `L₁`. -/
@[simp, grind =]
theorem permOfListPerm_apply_of_notMem {α : Type*} [DecidableEq α] (L₁ L₂ : List α)
    (h1 : L₁.Nodup) (hp : L₁.Perm L₂) {a : α} (ha : a ∉ L₁) :
    permOfListPerm L₁ L₂ h1 hp a = a := by
  rw [permOfListPerm_def, dite_eq_right ha]

/-- Membership in `L₁` is invariant under `permOfListPerm L₁ L₂`. -/
theorem permOfListPerm_mem_iff {α : Type*} [DecidableEq α] (L₁ L₂ : List α)
    (h1 : L₁.Nodup) (hp : L₁.Perm L₂) (a : α) :
    permOfListPerm L₁ L₂ h1 hp a ∈ L₁ ↔ a ∈ L₁ := by
  by_cases ha : a ∈ L₁
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [permOfListPerm_apply_getElem]
    exact ⟨fun _ ↦ List.getElem_mem hi, fun _ ↦ hp.mem_iff.mpr (List.getElem_mem _)⟩
  · rw [permOfListPerm_apply_of_notMem _ _ _ _ ha]

/-- The inverse of `permOfListPerm L₁ L₂` is `permOfListPerm L₂ L₁`. -/
@[simp, grind =]
theorem permOfListPerm_symm {α : Type*} [DecidableEq α] (L₁ L₂ : List α)
    (h1 : L₁.Nodup) (hp : L₁.Perm L₂) :
    (permOfListPerm L₁ L₂ h1 hp).symm =
      permOfListPerm L₂ L₁ (hp.nodup_iff.mp h1) hp.symm := by rfl

/-- Moving entry `q` of a nodup list `L` to index `q'` produces a list permutation of `L`. -/
theorem perm_moveIdxList {α : Type*} (L : List α) (hL : L.Nodup) {q q' : ℕ}
    (hq : q < L.length) (hq' : q' < L.length) :
    L.Perm ((L.eraseIdx q).insertIdx q' L[q]) := by
  classical
  have hle : q' ≤ (L.eraseIdx q).length := by
    rw [List.length_eraseIdx, ite_eq_left hq]; omega
  have h1 : ((L.eraseIdx q).insertIdx q' L[q]).Perm (L[q] :: L.eraseIdx q) :=
    List.perm_insertIdx _ _ hle
  have h2 : L.Perm (L[q] :: L.eraseIdx q) := by
    rw [← hL.erase_getElem q hq]; exact List.perm_cons_erase (List.getElem_mem hq)
  exact h2.trans h1.symm

/-- Permutation moving the entry at index `q` of `L` to index `q'` while preserving the relative
order of all remaining entries. -/
def moveIdxPerm {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup) (q q' : ℕ)
    (hq : q < L.length) (hq' : q' < L.length) : Perm α :=
  permOfListPerm L ((L.eraseIdx q).insertIdx q' L[q]) hL (perm_moveIdxList L hL hq hq')

/-- Definitional expansion of `moveIdxPerm`. -/
theorem moveIdxPerm_def {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup) (q q' : ℕ)
    (hq : q < L.length) (hq' : q' < L.length) :
    moveIdxPerm L hL q q' hq hq' =
      permOfListPerm L ((L.eraseIdx q).insertIdx q' L[q]) hL
        (perm_moveIdxList L hL hq hq') := by rfl

/-- `moveIdxPerm L hL q q'` maps `L[r]` to `((L.eraseIdx q).insertIdx q' L[q])[r]`. -/
@[simp, grind =]
theorem moveIdxPerm_apply_getElem {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup)
    {q q' r : ℕ} (hq : q < L.length) (hq' : q' < L.length) (hr : r < L.length) :
    moveIdxPerm L hL q q' hq hq' L[r] =
      ((L.eraseIdx q).insertIdx q' L[q])[r]'((perm_moveIdxList L hL hq hq').length_eq ▸ hr) := by
  rw [moveIdxPerm_def]; exact permOfListPerm_apply_getElem _ _ hL _ hr

/-- `moveIdxPerm L hL q q'` maps `L[q']` to `L[q]`. -/
@[grind =]
theorem moveIdxPerm_apply_target {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup)
    {q q' : ℕ} (hq : q < L.length) (hq' : q' < L.length) :
    moveIdxPerm L hL q q' hq hq' L[q'] = L[q] := by
  rw [moveIdxPerm_apply_getElem L hL hq hq' hq', List.getElem_insertIdx_self]

/-- `moveIdxPerm L hL q q'` fixes elements outside `L`. -/
@[simp, grind =]
theorem moveIdxPerm_apply_of_notMem {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup)
    {q q' : ℕ} (hq : q < L.length) (hq' : q' < L.length) {a : α} (ha : a ∉ L) :
    moveIdxPerm L hL q q' hq hq' a = a := by
  rw [moveIdxPerm_def]; exact permOfListPerm_apply_of_notMem _ _ hL _ ha

/-- Multiplying `moveIdxPerm L hL q q'` by `moveIdxPerm L hL q' q` yields `1`. -/
theorem moveIdxPerm_mul_symm {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup)
    {q q' : ℕ} (hq : q < L.length) (hq' : q' < L.length) :
    moveIdxPerm L hL q q' hq hq' * moveIdxPerm L hL q' q hq' hq = 1 := by
  ext a; rw [Perm.mul_apply, Perm.one_apply]
  by_cases ha : a ∈ L
  · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ha
    rw [moveIdxPerm_apply_getElem L hL hq' hq hr, List.getElem_insertIdx]
    split_ifs with h1 h2
    · rw [List.getElem_eraseIdx]; split_ifs with h3
      · rw [moveIdxPerm_apply_getElem L hL hq hq' (by omega), List.getElem_insertIdx,
          dite_eq_left h3, List.getElem_eraseIdx, dite_eq_left h1]
      · rw [moveIdxPerm_apply_getElem L hL hq hq' (by omega), List.getElem_insertIdx,
          dite_eq_right (by omega), dite_eq_right (by omega),
          List.getElem_eraseIdx, dite_eq_left (by omega)]
        congr 1
    · rw [moveIdxPerm_apply_target]; congr 1; exact h2.symm
    · rw [List.getElem_eraseIdx]; split_ifs with h3
      · rw [moveIdxPerm_apply_getElem L hL hq hq' (by omega), List.getElem_insertIdx,
          dite_eq_left h3, List.getElem_eraseIdx, dite_eq_right (by omega)]
        congr 1; omega
      · rw [moveIdxPerm_apply_getElem L hL hq hq' (by omega), List.getElem_insertIdx,
          dite_eq_right (by omega), dite_eq_right (by omega),
          List.getElem_eraseIdx, dite_eq_right (by omega)]
        congr 1; omega
  · rw [moveIdxPerm_apply_of_notMem L hL hq' hq ha,
      moveIdxPerm_apply_of_notMem L hL hq hq' ha]

/-- The inverse of `moveIdxPerm L hL q q'` is `moveIdxPerm L hL q' q`. -/
theorem moveIdxPerm_symm {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup)
    {q q' : ℕ} (hq : q < L.length) (hq' : q' < L.length) :
    (moveIdxPerm L hL q q' hq hq').symm = moveIdxPerm L hL q' q hq' hq := by
  ext x; apply (moveIdxPerm L hL q q' hq hq').injective
  rw [Equiv.apply_symm_apply]
  exact (DFunLike.congr_fun (moveIdxPerm_mul_symm L hL hq hq') x).symm

end ListPermTransport

/-! ### Section 3: Step-1 Value Shift and Level-Comparison Helpers -/

section Step1Helpers

variable {m : ℕ}

/-- `shiftAddLevelCycle π g ℓ` preserves
`insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb)`. -/
theorem shiftAddLevelCycle_image_excl_add (π : Perm (Fin m)) (g ℓ : ℕ) :
    (insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb)).image
        (shiftAddLevelCycle π g ℓ) =
      insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb) := by
  let T := insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb)
  have hmem : ∀ z : Fin (m + 1), z ∈ π.gapLevelLiuCycleList g (g + ℓ) 0 ↔ z ∈ T := fun z ↦ by
    simp only [T, Perm.mem_gapLevelLiuCycleList_iff, Perm.mem_gapLevelLiuTail_iff, Fin.val_zero,
      Nat.zero_le, and_true, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply, eq_comm]
  have hsorted : (π.gapLevelLiuCycleList g (g + ℓ) 0).SortedLT :=
    π.sortedLT_gapLevelLiuCycleList g (g + ℓ) 0
  refine image_perm_eq_of_mapsTo _ T fun z hz ↦ ?_
  rw [shiftAddLevelCycle_def, ← hmem, mem_formPerm_iff_of_nodup hsorted.nodup, hmem]
  exact hz

/-- Characterization of `(g, ℓ)`-excedance positions via `shiftAddLevelVal`. -/
theorem mem_excp_shiftAddLevelVal_iff (π : Perm (Fin m)) (g ℓ : ℕ) (i : Fin m) :
    (i.val + g ≤ (shiftAddLevelVal π g ℓ i).val ∧ ℓ ≤ (shiftAddLevelVal π g ℓ i).val + 1) ↔
      i ∈ π.gGapLevelExcedanceLetterPos g ℓ := by
  rw [Perm.mem_gGapLevelExcedanceLetterPos_iff]
  by_cases hi : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)
  · have hv : π i ∈ π.gGapLevelExcl g (g + ℓ) :=
      (Perm.mem_gGapLevelExcl_iff π g (g + ℓ) _).mpr ⟨i, hi, rfl⟩
    have hlt := castSucc_lt_shiftAddLevelCycle_of_mem π g ℓ hv
    rw [← shiftAddLevelVal_def] at hlt
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hi
    have h1 : (π i).val < (shiftAddLevelVal π g ℓ i).val := hlt
    simp [show i.val + g ≤ (shiftAddLevelVal π g ℓ i).val by omega,
      show ℓ ≤ (shiftAddLevelVal π g ℓ i).val + 1 by omega, hi.1,
      show ℓ ≤ (π i).val + 1 by omega]
  · rw [shiftAddLevelVal_of_not_excp π g ℓ hi, Fin.val_castSucc]

/-- Characterization of `(g, g + ℓ)`-excedance positions via `shiftAddLevelVal`. -/
theorem mem_excp_add_shiftAddLevelVal_iff (π : Perm (Fin m)) (g ℓ : ℕ) (i : Fin m) :
    (i.val + g ≤ (shiftAddLevelVal π g ℓ i).val ∧
        g + ℓ ≤ (shiftAddLevelVal π g ℓ i).val + 1) ↔
      i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) := by
  rw [Perm.mem_gGapLevelExcedanceLetterPos_iff]
  by_cases hi : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)
  · have hv : π i ∈ π.gGapLevelExcl g (g + ℓ) :=
      (Perm.mem_gGapLevelExcl_iff π g (g + ℓ) _).mpr ⟨i, hi, rfl⟩
    have hlt := castSucc_lt_shiftAddLevelCycle_of_mem π g ℓ hv
    rw [← shiftAddLevelVal_def] at hlt
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hi
    have h1 : (π i).val < (shiftAddLevelVal π g ℓ i).val := hlt
    simp [show i.val + g ≤ (shiftAddLevelVal π g ℓ i).val by omega,
      show g + ℓ ≤ (shiftAddLevelVal π g ℓ i).val + 1 by omega, hi.1, hi.2]
  · rw [shiftAddLevelVal_of_not_excp π g ℓ hi, Fin.val_castSucc]

/-- Under `g + ℓ ≤ m + 1`, `shiftAddLevelVal π g ℓ i < minAddLevelLetter π g ℓ` holds iff
`(π i).val + 1 < g + ℓ`. -/
theorem shiftAddLevelVal_lt_min_iff {π : Perm (Fin m)} {g ℓ : ℕ}
    (hn : g + ℓ ≤ m + 1) {i : Fin m} (hi : i ∈ π.gGapLevelExcedanceLetterPos g ℓ) :
    shiftAddLevelVal π g ℓ i < minAddLevelLetter π g ℓ ↔ (π i).val + 1 < g + ℓ := by
  have het := add_le_minAddLevelLetter_val_succ π hn
  by_cases hi2 : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)
  · have hv : π i ∈ π.gGapLevelExcl g (g + ℓ) :=
      (Perm.mem_gGapLevelExcl_iff π g (g + ℓ) _).mpr ⟨i, hi2, rfl⟩
    have hlt := minAddLevelLetter_lt_shiftAddLevelCycle_of_mem π g ℓ hv
    rw [← shiftAddLevelVal_def] at hlt
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hi2
    exact ⟨fun h ↦ absurd (lt_trans h hlt) (lt_irrefl _), fun h ↦ by omega⟩
  · rw [shiftAddLevelVal_of_not_excp π g ℓ hi2]
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hi hi2
    exact ⟨fun _ ↦ by omega, fun hlt ↦ Fin.lt_def.mpr (by dsimp; omega)⟩

/-- At positions `ℓ - 1 ≤ j.val` with `L ≤ g + ℓ`, `g`-gap `L`-level excedance membership
agrees with `(g, g + ℓ)`-excedance membership. -/
theorem mem_gapLevelExcp_level_of_ge {N g ℓ L : ℕ} (_hg : 1 ≤ g) (_hℓ : 1 ≤ ℓ)
    (_hL₁ : ℓ ≤ L) (hL₂ : L ≤ g + ℓ) (τ : Perm (Fin N)) {j : Fin N} (hj : ℓ - 1 ≤ j.val) :
    j ∈ τ.gGapLevelExcedanceLetterPos g L ↔ j ∈ τ.gGapLevelExcedanceLetterPos g (g + ℓ) := by
  rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff]
  omega

/-- Number of `g`-gap `L`-level excedance positions at or right of `ℓ - 1` equals
`τ.gGapLevelExcedanceCount g ℓ` when `ℓ ≤ L ≤ g + ℓ`. -/
theorem card_filter_lt_of_ge_level {N g ℓ L : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (τ : Perm (Fin N)) (hL₁ : ℓ ≤ L) (hL₂ : L ≤ g + ℓ) :
    ((τ.gGapLevelExcedanceLetterPos g L).filter fun i : Fin N ↦ ℓ - 1 ≤ i.val).card =
      τ.gGapLevelExcedanceCount g ℓ := by
  rw [Perm.gGapLevelExcedanceCount_eq_card_filter_excedanceLetterPos]
  congr 1; ext i; simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hiL, hiℓ⟩
    exact ⟨(mem_gapLevelExcp_level_of_ge hg hℓ le_rfl (by omega) τ hiℓ).mpr
      ((mem_gapLevelExcp_level_of_ge hg hℓ hL₁ hL₂ τ hiℓ).mp hiL), by omega⟩
  · rintro ⟨hiℓ, hle⟩
    have hiℓ' : ℓ - 1 ≤ i.val := by omega
    exact ⟨(mem_gapLevelExcp_level_of_ge hg hℓ hL₁ hL₂ τ hiℓ').mpr
      ((mem_gapLevelExcp_level_of_ge hg hℓ le_rfl (by omega) τ hiℓ').mp hiℓ), hiℓ'⟩

end Step1Helpers

/-! ### Section 4: Shared Left-Rotation Machinery and Word-Inversion Formula -/

section RotDown

variable {m : ℕ}

/-- The finset of $(g, g+\ell)$-excedance letters of `θ` occurring strictly left of `ℓ - 1`. -/
def leftAddExcl (θ : Perm (Fin (m + 1))) (g ℓ : ℕ) : Finset (Fin (m + 1)) :=
  (Finset.univ.filter fun i : Fin (m + 1) ↦
    i.val + 1 < ℓ ∧ i ∈ θ.gGapLevelExcedanceLetterPos g (g + ℓ)).image θ

/-- Definitional expansion of `leftAddExcl`. -/
theorem leftAddExcl_def (θ : Perm (Fin (m + 1))) (g ℓ : ℕ) :
    leftAddExcl θ g ℓ =
      (Finset.univ.filter fun i : Fin (m + 1) ↦
        i.val + 1 < ℓ ∧ i ∈ θ.gGapLevelExcedanceLetterPos g (g + ℓ)).image θ := by rfl

/-- Membership characterization for `leftAddExcl`. -/
@[grind =]
theorem mem_leftAddExcl_iff (θ : Perm (Fin (m + 1))) (g ℓ : ℕ) (v : Fin (m + 1)) :
    v ∈ leftAddExcl θ g ℓ ↔
      ∃ i : Fin (m + 1),
        (i.val + 1 < ℓ ∧ i ∈ θ.gGapLevelExcedanceLetterPos g (g + ℓ)) ∧ θ i = v := by
  simp only [leftAddExcl_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Decreasing list `[e'_m, ..., e'_1]` of `leftAddExcl θ g ℓ`. -/
def rotDownList (θ : Perm (Fin (m + 1))) (g ℓ : ℕ) : List (Fin (m + 1)) :=
  ((leftAddExcl θ g ℓ).sort (· ≤ ·)).reverse

/-- Definitional expansion of `rotDownList`. -/
theorem rotDownList_def (θ : Perm (Fin (m + 1))) (g ℓ : ℕ) :
    rotDownList θ g ℓ = ((leftAddExcl θ g ℓ).sort (· ≤ ·)).reverse := by rfl

/-- The cyclic rotation permutation mapping `e'_j ↦ e'_{j-1}` and `e'_1 ↦ e'_m` on
`leftAddExcl θ g ℓ`. -/
def rotDownPerm (θ : Perm (Fin (m + 1))) (g ℓ : ℕ) : Perm (Fin (m + 1)) :=
  (rotDownList θ g ℓ).formPerm

/-- Definitional expansion of `rotDownPerm`. -/
theorem rotDownPerm_def (θ : Perm (Fin (m + 1))) (g ℓ : ℕ) :
    rotDownPerm θ g ℓ = (rotDownList θ g ℓ).formPerm := by rfl

/-- `rotDownPerm θ g ℓ` fixes letters outside `leftAddExcl θ g ℓ`. -/
theorem rotDownPerm_apply_of_notMem (θ : Perm (Fin (m + 1))) (g ℓ : ℕ) {v : Fin (m + 1)}
    (hv : v ∉ leftAddExcl θ g ℓ) : rotDownPerm θ g ℓ v = v := by
  rw [rotDownPerm_def]
  exact List.formPerm_apply_of_notMem (by simpa [rotDownList_def, Finset.mem_sort] using hv)

/-- `rotDownPerm θ g ℓ` maps `leftAddExcl θ g ℓ` onto itself. -/
theorem rotDownPerm_image_leftAddExcl (θ : Perm (Fin (m + 1))) (g ℓ : ℕ) :
    (leftAddExcl θ g ℓ).image (rotDownPerm θ g ℓ) = leftAddExcl θ g ℓ := by
  refine image_perm_eq_of_mapsTo _ _ fun v hv ↦ ?_
  have hmem : v ∈ rotDownList θ g ℓ ↔ v ∈ leftAddExcl θ g ℓ := by
    simp [rotDownList_def, Finset.mem_sort]
  have hmem' : ∀ w, w ∈ rotDownList θ g ℓ ↔ w ∈ leftAddExcl θ g ℓ := fun w ↦ by
    simp [rotDownList_def, Finset.mem_sort]
  have hnodup : (rotDownList θ g ℓ).Nodup := by
    rw [rotDownList_def]; exact (reverse_sort_sortedGT (leftAddExcl θ g ℓ)).nodup
  rw [rotDownPerm_def]
  exact (hmem' _).mp ((mem_formPerm_iff_of_nodup hnodup v).mpr (hmem.mpr hv))

/-- `rotDownPerm θ g ℓ` preserves membership in `leftAddExcl θ g ℓ`. -/
theorem rotDownPerm_apply_mem (θ : Perm (Fin (m + 1))) (g ℓ : ℕ) {v : Fin (m + 1)}
    (hv : v ∈ leftAddExcl θ g ℓ) : rotDownPerm θ g ℓ v ∈ leftAddExcl θ g ℓ := by
  rw [← rotDownPerm_image_leftAddExcl θ g ℓ]; exact Finset.mem_image_of_mem _ hv

/-- `rotDownPerm θ g ℓ` maps the minimum of `leftAddExcl θ g ℓ` to its maximum. -/
theorem rotDownPerm_apply_min' (θ : Perm (Fin (m + 1))) (g ℓ : ℕ)
    (hne : (leftAddExcl θ g ℓ).Nonempty) :
    rotDownPerm θ g ℓ ((leftAddExcl θ g ℓ).min' hne) = (leftAddExcl θ g ℓ).max' hne := by
  rw [rotDownPerm_def]
  set r := rotDownList θ g ℓ
  have hneR : r ≠ [] := by
    rcases hne with ⟨a, ha⟩
    exact List.ne_nil_of_mem (by simpa [r, rotDownList_def, Finset.mem_sort] using ha)
  have hnodup : r.Nodup := by
    rw [show r = rotDownList θ g ℓ from rfl, rotDownList_def]
    exact (reverse_sort_sortedGT (leftAddExcl θ g ℓ)).nodup
  have hlen : 0 < r.length := List.length_pos_of_ne_nil hneR
  have hlast : r[r.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) =
      (leftAddExcl θ g ℓ).min' hne := by
    rw [← List.getLast_eq_getElem hneR]; exact getLast_reverse_sort_eq_min' _ hne
  have hhead : r[0]'hlen = (leftAddExcl θ g ℓ).max' hne := by
    rw [← List.head_eq_getElem_zero hneR]; exact head_reverse_sort_eq_max' _ hne
  rw [← hlast,
    List.formPerm_apply_getElem r hnodup (r.length - 1) (Nat.sub_lt hlen Nat.zero_lt_one)]
  have hmod : (r.length - 1 + 1) % r.length = 0 := by rw [Nat.sub_add_cancel hlen, Nat.mod_self]
  simp_rw [hmod]; exact hhead

/-- `rotDownPerm θ g ℓ` is strictly monotone on `leftAddExcl θ g ℓ` away from its minimum. -/
theorem rotDownPerm_strictMonoOn_ne_min' (θ : Perm (Fin (m + 1))) (g ℓ : ℕ)
    (hne : (leftAddExcl θ g ℓ).Nonempty) {a b : Fin (m + 1)}
    (ha : a ∈ leftAddExcl θ g ℓ) (hb : b ∈ leftAddExcl θ g ℓ)
    (ha_ne : a ≠ (leftAddExcl θ g ℓ).min' hne) (hb_ne : b ≠ (leftAddExcl θ g ℓ).min' hne)
    (hab : a < b) :
    rotDownPerm θ g ℓ a < rotDownPerm θ g ℓ b := by
  rw [rotDownPerm_def]
  set r := rotDownList θ g ℓ
  have hgt : r.Pairwise (· > ·) := by
    rw [show r = rotDownList θ g ℓ from rfl, rotDownList_def]
    exact (reverse_sort_sortedGT (leftAddExcl θ g ℓ)).pairwise
  have hr_gt := List.pairwise_iff_getElem.mp hgt
  have hnodup : r.Nodup := by
    rw [show r = rotDownList θ g ℓ from rfl, rotDownList_def]
    exact (reverse_sort_sortedGT (leftAddExcl θ g ℓ)).nodup
  have haR : a ∈ r := by simpa [r, rotDownList_def, Finset.mem_sort] using ha
  have hbR : b ∈ r := by simpa [r, rotDownList_def, Finset.mem_sort] using hb
  obtain ⟨ka, hka, hka_eq⟩ := List.getElem_of_mem haR
  obtain ⟨kb, hkb, hkb_eq⟩ := List.getElem_of_mem hbR
  have hneR : r ≠ [] := List.ne_nil_of_mem haR
  have hlast : r[r.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hneR) Nat.zero_lt_one) =
      (leftAddExcl θ g ℓ).min' hne := by
    rw [← List.getLast_eq_getElem hneR]; exact getLast_reverse_sort_eq_min' _ hne
  have hka1 : ka + 1 < r.length := by
    by_contra hnot; have hk : ka = r.length - 1 := by omega
    subst hk; exact ha_ne (hka_eq.symm.trans hlast)
  have hkb1 : kb + 1 < r.length := by
    by_contra hnot; have hk : kb = r.length - 1 := by omega
    subst hk; exact hb_ne (hkb_eq.symm.trans hlast)
  have hkb_lt_ka : kb < ka := by
    by_contra hnot
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hnot) with rfl | hkab
    · exact hab.ne (hka_eq.symm.trans hkb_eq)
    · exact lt_asymm hab (hka_eq ▸ hkb_eq ▸ hr_gt ka kb hka hkb hkab)
  rw [← hka_eq, ← hkb_eq, List.formPerm_apply_lt_getElem r hnodup ka hka1,
    List.formPerm_apply_lt_getElem r hnodup kb hkb1]
  exact hr_gt (kb + 1) (ka + 1) hkb1 hka1 (Nat.succ_lt_succ hkb_lt_ka)

/-- Left-rotating `leftAddExcl θ g ℓ` via `rotDownPerm θ g ℓ` preserves
`gGapLevelExcedanceLetterPos g L` for `ℓ ≤ L ≤ g + ℓ`. -/
theorem gapLevelExcp_rotDownPerm_mul (θ : Perm (Fin (m + 1))) {g ℓ L : ℕ}
    (_hL₁ : ℓ ≤ L) (hL₂ : L ≤ g + ℓ) :
    (rotDownPerm θ g ℓ * θ).gGapLevelExcedanceLetterPos g L =
      θ.gGapLevelExcedanceLetterPos g L := by
  let τ := rotDownPerm θ g ℓ * θ
  ext j
  by_cases hj : j.val + 1 < ℓ ∧ j ∈ θ.gGapLevelExcedanceLetterPos g (g + ℓ)
  · have hjθ : j ∈ θ.gGapLevelExcedanceLetterPos g L := by
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at *
      exact ⟨hj.2.1, le_trans hL₂ hj.2.2⟩
    have hjτ_mem : τ j ∈ leftAddExcl θ g ℓ := by
      rw [Perm.mul_apply]
      exact rotDownPerm_apply_mem θ g ℓ ((mem_leftAddExcl_iff θ g ℓ _).mpr ⟨j, hj, rfl⟩)
    obtain ⟨k, hk, hkeq⟩ := (mem_leftAddExcl_iff θ g ℓ _).mp hjτ_mem
    have hk_excp := (Perm.mem_gGapLevelExcedanceLetterPos_iff θ g (g + ℓ) k).mp hk.2
    have hjk : j.val + g ≤ (τ j).val ∧ L ≤ (τ j).val + 1 := by
      have h1 : k.val + g ≤ (τ j).val := hkeq ▸ hk_excp.1
      have h2 : g + ℓ ≤ (τ j).val + 1 := hkeq ▸ hk_excp.2
      exact ⟨by omega, le_trans hL₂ h2⟩
    simp only [hjθ, iff_true, Perm.mem_gGapLevelExcedanceLetterPos_iff]
    exact hjk
  · have hnot : θ j ∉ leftAddExcl θ g ℓ := by
      rw [mem_leftAddExcl_iff]; rintro ⟨i, hi, hieq⟩
      have := θ.injective hieq; subst this; exact hj hi
    have hτj : τ j = θ j := by
      rw [Perm.mul_apply, rotDownPerm_apply_of_notMem θ g ℓ hnot]
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff,
      Perm.mem_gGapLevelExcedanceLetterPos_iff, hτj]

/-- Word-inversion balance identity under left-rotation `rotDownPerm θ g ℓ * θ`. -/
theorem wordInvCount_gapLevelExcWord_rotDownPerm_mul (θ : Perm (Fin (m + 1))) {g ℓ L : ℕ}
    (_hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hL₁ : ℓ ≤ L) (hL₂ : L ≤ g + ℓ)
    {pos : Fin (m + 1)} (hpos_lt : pos.val + 1 < ℓ)
    (hpos_excp : pos ∈ θ.gGapLevelExcedanceLetterPos g (g + ℓ))
    (hpos_min : θ pos = (leftAddExcl θ g ℓ).min'
      ⟨θ pos, (mem_leftAddExcl_iff θ g ℓ _).mpr ⟨pos, ⟨hpos_lt, hpos_excp⟩, rfl⟩⟩) :
    let L_add :=
      (θ.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun j : Fin (m + 1) ↦ j.val + 1 < ℓ
    ((rotDownPerm θ g ℓ * θ).gGapLevelExcWord g L).wordInvCount +
        (L_add.filter fun j ↦ j < pos).card =
      (θ.gGapLevelExcWord g L).wordInvCount + (L_add.filter fun j ↦ pos < j).card := by
  intro L_add
  let τ := rotDownPerm θ g ℓ * θ
  have hne : (leftAddExcl θ g ℓ).Nonempty :=
    ⟨θ pos, (mem_leftAddExcl_iff θ g ℓ _).mpr ⟨pos, ⟨hpos_lt, hpos_excp⟩, rfl⟩⟩
  have hτ_excp : τ.gGapLevelExcedanceLetterPos g L = θ.gGapLevelExcedanceLetterPos g L :=
    gapLevelExcp_rotDownPerm_mul θ hL₁ hL₂
  have hL_add_sub : L_add ⊆ θ.gGapLevelExcedanceLetterPos g L := fun j hj ↦ by
    have hj' := (Finset.mem_filter.mp hj).1
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hj' ⊢
    exact ⟨hj'.1, le_trans hL₂ hj'.2⟩
  have hmem_L_iff : ∀ j : Fin (m + 1), j ∈ L_add ↔ θ j ∈ leftAddExcl θ g ℓ := fun j ↦ by
    simp only [L_add, Finset.mem_filter, mem_leftAddExcl_iff, θ.injective.eq_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j, ⟨h2, h1⟩, rfl⟩, by rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩; exact ⟨hi2, hi1⟩⟩
  have hτ_not_L : ∀ j ∉ L_add, τ j = θ j := fun j hj ↦ by
    rw [Perm.mul_apply, rotDownPerm_apply_of_notMem θ g ℓ ((hmem_L_iff j).not.mp hj)]
  have hτ_in_L : ∀ j ∈ L_add, τ j ∈ leftAddExcl θ g ℓ := fun j hj ↦ by
    rw [Perm.mul_apply]; exact rotDownPerm_apply_mem θ g ℓ ((hmem_L_iff j).mp hj)
  have hlt_of_left_notMem : ∀ j ∈ θ.gGapLevelExcedanceLetterPos g L, j ∉ L_add → j.val + 1 < ℓ →
      ∀ w ∈ leftAddExcl θ g ℓ, θ j < w := by
    intro j hjE hjN hjℓ w hw
    have hj_not : j ∉ θ.gGapLevelExcedanceLetterPos g (g + ℓ) := fun hm ↦
      hjN (Finset.mem_filter.mpr ⟨hm, hjℓ⟩)
    obtain ⟨k, hk, rfl⟩ := (mem_leftAddExcl_iff θ g ℓ w).mp hw
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hjE hj_not hk
    have hkj := hk.2
    have hlt_val : (θ j).val + 1 < g + ℓ := by omega
    exact Fin.lt_def.mpr (by omega)
  have hge_of_not_L : ∀ j ∈ θ.gGapLevelExcedanceLetterPos g L, j ∉ L_add → ¬ j.val + 1 < ℓ →
      ℓ - 1 ≤ j.val ∧ j ∈ θ.gGapLevelExcedanceLetterPos g (g + ℓ) := by
    intro j hjE _ hjℓ
    have hge : ℓ - 1 ≤ j.val := by omega
    refine ⟨hge, ?_⟩
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hjE ⊢
    exact ⟨hjE.1, by omega⟩
  let Iθ := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦
    p.1 < p.2 ∧ p.1 ∈ θ.gGapLevelExcedanceLetterPos g L ∧
      p.2 ∈ θ.gGapLevelExcedanceLetterPos g L ∧ θ p.2 < θ p.1
  let Iτ := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦
    p.1 < p.2 ∧ p.1 ∈ τ.gGapLevelExcedanceLetterPos g L ∧
      p.2 ∈ τ.gGapLevelExcedanceLetterPos g L ∧ τ p.2 < τ p.1
  let samePred : Fin (m + 1) × Fin (m + 1) → Prop := fun p ↦
    (p.1 ∉ L_add ∧ p.2 ∉ L_add) ∨ (p.1 ∈ L_add ∧ p.2 ∈ L_add ∧ p.1 ≠ pos ∧ p.2 ≠ pos) ∨
      (p.1 ∈ L_add ∧ p.2 ∉ L_add ∧ p.2.val + 1 < ℓ)
  have hsame_iff : ∀ p : Fin (m + 1) × Fin (m + 1), samePred p →
      (p ∈ Iτ ↔ p ∈ Iθ) := fun p hs ↦ by
    simp only [Iτ, Iθ, Finset.mem_filter, Finset.mem_univ, true_and, hτ_excp]
    refine and_congr_right fun h12 ↦ and_congr_right fun hp1E ↦ and_congr_right fun hp2E ↦ ?_
    rcases hs with ⟨h1N, h2N⟩ | ⟨h1L, h2L, h1p, h2p⟩ | ⟨h1L, h2N, h2ℓ⟩
    · rw [hτ_not_L p.1 h1N, hτ_not_L p.2 h2N]
    · have h1m : θ p.1 ∈ leftAddExcl θ g ℓ := (hmem_L_iff p.1).mp h1L
      have h2m : θ p.2 ∈ leftAddExcl θ g ℓ := (hmem_L_iff p.2).mp h2L
      have h1ne : θ p.1 ≠ (leftAddExcl θ g ℓ).min' hne := fun h ↦
        h1p (θ.injective (h.trans hpos_min.symm))
      have h2ne : θ p.2 ≠ (leftAddExcl θ g ℓ).min' hne := fun h ↦
        h2p (θ.injective (h.trans hpos_min.symm))
      constructor <;> intro hlt
      · by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt'
        · exact h12.ne (θ.injective heq)
        · exact lt_asymm hlt (by
            simpa [τ, Perm.mul_apply] using
              rotDownPerm_strictMonoOn_ne_min' θ g ℓ hne h1m h2m h1ne h2ne hlt')
      · simpa [τ, Perm.mul_apply] using
          rotDownPerm_strictMonoOn_ne_min' θ g ℓ hne h2m h1m h2ne h1ne hlt
    · have hltθ : θ p.2 < θ p.1 :=
        hlt_of_left_notMem p.2 hp2E h2N h2ℓ (θ p.1) ((hmem_L_iff p.1).mp h1L)
      have hltτ : τ p.2 < τ p.1 := by
        rw [hτ_not_L p.2 h2N]
        exact hlt_of_left_notMem p.2 hp2E h2N h2ℓ (τ p.1) (hτ_in_L p.1 h1L)
      simp [hltθ, hltτ]
  let A_eq_θ := Iθ.filter samePred
  let A_eq_τ := Iτ.filter samePred
  have hA_eq : A_eq_τ.card = A_eq_θ.card := by
    congr 1; ext p; simp only [A_eq_τ, A_eq_θ, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hsame_iff p h2).mp h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(hsame_iff p h2).mpr h1, h2⟩⟩
  let B_θ := Iθ.filter fun p ↦ p.1 ∈ L_add ∧ p.2 ∉ L_add ∧ ¬ p.2.val + 1 < ℓ
  let B_τ := Iτ.filter fun p ↦ p.1 ∈ L_add ∧ p.2 ∉ L_add ∧ ¬ p.2.val + 1 < ℓ
  have hτ_L_iff : ∀ j : Fin (m + 1), j ∈ L_add ↔ τ j ∈ leftAddExcl θ g ℓ := fun j ↦ by
    constructor
    · exact hτ_in_L j
    · intro hm; by_contra hN; rw [hτ_not_L j hN] at hm; exact hN ((hmem_L_iff j).mpr hm)
  have hB_eq : B_τ.card = B_θ.card := by
    refine (Finset.card_bij (fun p _ ↦ (τ.symm (θ p.1), p.2))
      (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (θ.injective (τ.symm.injective (Prod.ext_iff.mp h).1))
        (Prod.ext_iff.mp h).2)
      (fun q hq ↦ ?_)).symm
    · obtain ⟨hpI, h1L, h2N, h2ℓ⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, _, hp1E, hp2E, hval⟩ := Finset.mem_filter.mp hpI
      let a' := τ.symm (θ p.1)
      have ha'L : a' ∈ L_add := by
        rw [hτ_L_iff]; dsimp [a']; rw [Equiv.apply_symm_apply]; exact (hmem_L_iff p.1).mp h1L
      have ha'_lt : a' < p.2 := Fin.lt_def.mpr (by
        have := (Finset.mem_filter.mp ha'L).2; omega)
      have ha'_E : a' ∈ τ.gGapLevelExcedanceLetterPos g L := hτ_excp ▸ hL_add_sub ha'L
      have hval' : τ p.2 < τ a' := by
        dsimp [a']; rw [Equiv.apply_symm_apply, hτ_not_L p.2 h2N]; exact hval
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'_lt, ha'_E,
        hτ_excp ▸ hp2E, hval'⟩, ha'L, h2N, h2ℓ⟩
    · obtain ⟨hqI, h1L, h2N, h2ℓ⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, _, hq1E, hq2E, hval⟩ := Finset.mem_filter.mp hqI
      let a := θ.symm (τ q.1)
      have haL : a ∈ L_add := by
        rw [hmem_L_iff]; dsimp [a]; rw [Equiv.apply_symm_apply]; exact (hτ_L_iff q.1).mp h1L
      have ha_lt : a < q.2 := Fin.lt_def.mpr (by
        have := (Finset.mem_filter.mp haL).2; omega)
      have ha_E : a ∈ θ.gGapLevelExcedanceLetterPos g L := hL_add_sub haL
      have hval' : θ q.2 < θ a := by
        dsimp [a]; rw [Equiv.apply_symm_apply, ← hτ_not_L q.2 h2N]; exact hval
      have hmap : (τ.symm (θ a), q.2) = q :=
        Prod.ext (by dsimp [a]; rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]) rfl
      exact ⟨(a, q.2), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_lt, ha_E, hτ_excp ▸ hq2E, hval'⟩,
          haL, h2N, h2ℓ⟩, hmap⟩
  let P_lt_θ := Iθ.filter fun p ↦ p.1 ∈ L_add ∧ p.2 = pos
  let P_lt_τ := Iτ.filter fun p ↦ p.1 ∈ L_add ∧ p.2 = pos
  let P_gt_θ := Iθ.filter fun p ↦ p.1 = pos ∧ p.2 ∈ L_add
  let P_gt_τ := Iτ.filter fun p ↦ p.1 = pos ∧ p.2 ∈ L_add
  have hP_lt_θ : P_lt_θ.card = (L_add.filter fun j ↦ j < pos).card := by
    refine Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ by
        obtain ⟨hpI, h1L, rfl⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨h1L, (Finset.mem_filter.mp hpI).2.1⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext heq
        ((Finset.mem_filter.mp hp₁).2.2.trans (Finset.mem_filter.mp hp₂).2.2.symm))
      (fun j hj ↦ by
        obtain ⟨hjL, hjlt⟩ := Finset.mem_filter.mp hj
        have hjm : θ j ∈ leftAddExcl θ g ℓ := (hmem_L_iff j).mp hjL
        have hjne : θ j ≠ θ pos := fun h ↦ hjlt.ne (θ.injective h)
        have hlt_v : θ pos < θ j := lt_of_le_of_ne (hpos_min ▸ Finset.min'_le _ _ hjm) hjne.symm
        exact ⟨(j, pos), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt,
          hL_add_sub hjL, hL_add_sub (Finset.mem_filter.mpr ⟨hpos_excp, hpos_lt⟩), hlt_v⟩,
          hjL, rfl⟩, rfl⟩)
  have hP_lt_τ : P_lt_τ.card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hpI hmem
    obtain ⟨h1L, h2eq⟩ := hmem
    obtain ⟨_, _, _, _, hval⟩ := Finset.mem_filter.mp hpI
    have hmax : τ pos = (leftAddExcl θ g ℓ).max' hne := by
      rw [Perm.mul_apply, hpos_min]; exact rotDownPerm_apply_min' θ g ℓ hne
    rw [h2eq, hmax] at hval
    exact not_le_of_gt hval (Finset.le_max' _ _ (hτ_in_L p.1 h1L))
  have hP_gt_θ : P_gt_θ.card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hpI hmem
    obtain ⟨h1eq, h2L⟩ := hmem
    obtain ⟨_, _, _, _, hval⟩ := Finset.mem_filter.mp hpI
    rw [h1eq, hpos_min] at hval
    exact not_le_of_gt hval (Finset.min'_le _ _ ((hmem_L_iff p.2).mp h2L))
  have hP_gt_τ : P_gt_τ.card = (L_add.filter fun j ↦ pos < j).card := by
    refine Finset.card_bij (fun p _ ↦ p.2)
      (fun p hp ↦ by
        obtain ⟨hpI, rfl, h2L⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨h2L, (Finset.mem_filter.mp hpI).2.1⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext
        ((Finset.mem_filter.mp hp₁).2.1.trans (Finset.mem_filter.mp hp₂).2.1.symm) heq)
      (fun j hj ↦ by
        obtain ⟨hjL, hjgt⟩ := Finset.mem_filter.mp hj
        have hmax : τ pos = (leftAddExcl θ g ℓ).max' hne := by
          rw [Perm.mul_apply, hpos_min]; exact rotDownPerm_apply_min' θ g ℓ hne
        have hjne : τ j ≠ τ pos := fun h ↦ hjgt.ne' (τ.injective h)
        have hlt_v : τ j < τ pos := lt_of_le_of_ne
          (hmax ▸ Finset.le_max' _ _ (hτ_in_L j hjL)) hjne
        exact ⟨(pos, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjgt,
          hτ_excp ▸ hL_add_sub (Finset.mem_filter.mpr ⟨hpos_excp, hpos_lt⟩),
          hτ_excp ▸ hL_add_sub hjL, hlt_v⟩, rfl, hjL⟩, rfl⟩)
  have hsplit : ∀ (f : Perm (Fin (m + 1))) (If : Finset (Fin (m + 1) × Fin (m + 1)))
      (hf_excp : If = (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦
        p.1 < p.2 ∧ p.1 ∈ f.gGapLevelExcedanceLetterPos g L ∧
          p.2 ∈ f.gGapLevelExcedanceLetterPos g L ∧ f p.2 < f p.1)
      (hf_L : ∀ j, j ∈ L_add → f j ∈ leftAddExcl θ g ℓ)
      (hf_not_L : ∀ j, j ∉ L_add → f j = θ j),
      If.card = (If.filter samePred).card +
        (If.filter fun p ↦ p.1 ∈ L_add ∧ p.2 ∉ L_add ∧ ¬ p.2.val + 1 < ℓ).card +
        (If.filter fun p ↦ p.1 ∈ L_add ∧ p.2 = pos).card +
        (If.filter fun p ↦ p.1 = pos ∧ p.2 ∈ L_add).card := fun f If hf_excp hf_L hf_not_L ↦ by
    let F0 := If.filter samePred
    let F1 := If.filter fun p ↦ p.1 ∈ L_add ∧ p.2 ∉ L_add ∧ ¬ p.2.val + 1 < ℓ
    let F2 := If.filter fun p ↦ p.1 ∈ L_add ∧ p.2 = pos
    let F3 := If.filter fun p ↦ p.1 = pos ∧ p.2 ∈ L_add
    have hd01 : Disjoint F0 F1 := Finset.disjoint_left.mpr fun p h0 h1 ↦ by
      have hs := (Finset.mem_filter.mp h0).2
      obtain ⟨hp1, hp2N, hp2ℓ⟩ := (Finset.mem_filter.mp h1).2
      rcases hs with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> contradiction
    have hd02 : Disjoint F0 F2 := Finset.disjoint_left.mpr fun p h0 h2 ↦ by
      have hs := (Finset.mem_filter.mp h0).2
      obtain ⟨hp1, h2eq⟩ := (Finset.mem_filter.mp h2).2
      have hposL : pos ∈ L_add := Finset.mem_filter.mpr ⟨hpos_excp, hpos_lt⟩
      dsimp only [samePred] at hs; rw [h2eq] at hs
      rcases hs with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h, _⟩
      · exact h hposL
      · exact h rfl
      · exact h hposL
    have hd03 : Disjoint F0 F3 := Finset.disjoint_left.mpr fun p h0 h3 ↦ by
      have hs := (Finset.mem_filter.mp h0).2
      obtain ⟨h1eq, hp2⟩ := (Finset.mem_filter.mp h3).2
      have hposL : pos ∈ L_add := Finset.mem_filter.mpr ⟨hpos_excp, hpos_lt⟩
      dsimp only [samePred] at hs; rw [h1eq] at hs
      rcases hs with ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩
      · exact h hposL
      · exact h rfl
      · exact h hp2
    have hd12 : Disjoint F1 F2 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have hp2N := (Finset.mem_filter.mp h1).2.2.1
      have h2eq := (Finset.mem_filter.mp h2).2.2
      exact hp2N (h2eq ▸ Finset.mem_filter.mpr ⟨hpos_excp, hpos_lt⟩)
    have hd13 : Disjoint F1 F3 := Finset.disjoint_left.mpr fun p h1 h3 ↦ by
      have hp2N := (Finset.mem_filter.mp h1).2.2.1
      have hp2L := (Finset.mem_filter.mp h3).2.2
      exact hp2N hp2L
    have hd23 : Disjoint F2 F3 := Finset.disjoint_left.mpr fun p h2 h3 ↦ by
      have hpI := (Finset.mem_filter.mp h2).1
      rw [hf_excp] at hpI
      have h12 := (Finset.mem_filter.mp hpI).2.1
      rw [(Finset.mem_filter.mp h2).2.2, (Finset.mem_filter.mp h3).2.1] at h12
      exact lt_irrefl _ h12
    have hun : If = F0 ∪ F1 ∪ F2 ∪ F3 := by
      ext p; simp only [F0, F1, F2, F3, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        have hp' := hp; rw [hf_excp] at hp'
        obtain ⟨_, h12, hp1E, hp2E, hval⟩ := Finset.mem_filter.mp hp'
        by_cases h1L : p.1 ∈ L_add
        · by_cases h2L : p.2 ∈ L_add
          · by_cases h2p : p.2 = pos
            · exact Or.inl (Or.inr ⟨hp, h1L, h2p⟩)
            · by_cases h1p : p.1 = pos
              · exact Or.inr ⟨hp, h1p, h2L⟩
              · exact Or.inl (Or.inl (Or.inl ⟨hp, Or.inr (Or.inl ⟨h1L, h2L, h1p, h2p⟩)⟩))
          · by_cases h2ℓ : p.2.val + 1 < ℓ
            · exact Or.inl (Or.inl (Or.inl ⟨hp, Or.inr (Or.inr ⟨h1L, h2L, h2ℓ⟩)⟩))
            · exact Or.inl (Or.inl (Or.inr ⟨hp, h1L, h2L, h2ℓ⟩))
        · by_cases h2L : p.2 ∈ L_add
          · exfalso
            have h1_lt : p.1.val + 1 < ℓ := by
              have := (Finset.mem_filter.mp h2L).2; have : p.1.val < p.2.val := h12; omega
            have hp1E_θ : p.1 ∈ θ.gGapLevelExcedanceLetterPos g L := by
              rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, ← hf_not_L p.1 h1L]
              exact (Perm.mem_gGapLevelExcedanceLetterPos_iff f g L p.1).mp hp1E
            have hlt_v := hlt_of_left_notMem p.1 hp1E_θ h1L h1_lt (f p.2) (hf_L p.2 h2L)
            rw [hf_not_L p.1 h1L] at hval; exact not_lt_of_gt hval hlt_v
          · exact Or.inl (Or.inl (Or.inl ⟨hp, Or.inl ⟨h1L, h2L⟩⟩))
      · rintro (((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    conv_lhs => rw [hun]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.card_union_of_disjoint hd01]
  have hθ_eq := hsplit θ Iθ rfl (fun j hj ↦ (hmem_L_iff j).mp hj) (fun _ _ ↦ rfl)
  have hτ_eq := hsplit τ Iτ rfl hτ_in_L hτ_not_L
  rw [wordInvCount_gapLevelExcWord_eq_card τ g L, wordInvCount_gapLevelExcWord_eq_card θ g L]
  change Iτ.card + (L_add.filter fun j ↦ j < pos).card =
    Iθ.card + (L_add.filter fun j ↦ pos < j).card
  rw [hτ_eq, hθ_eq]
  change A_eq_τ.card + B_τ.card + P_lt_τ.card + P_gt_τ.card +
      (L_add.filter fun j ↦ j < pos).card =
    A_eq_θ.card + B_θ.card + P_lt_θ.card + P_gt_θ.card +
      (L_add.filter fun j ↦ pos < j).card
  rw [hA_eq, hB_eq, hP_lt_θ, hP_lt_τ, hP_gt_θ, hP_gt_τ]
  omega

end RotDown

end Papers.arxiv_2501_12083

