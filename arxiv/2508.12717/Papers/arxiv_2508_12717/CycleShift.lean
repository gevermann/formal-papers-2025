module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shao-Hua Liu, "New $r$-Euler-Mahonian
   Statistics Involving Denert's Statistic", arXiv:2508.12717, https://arxiv.org/abs/2508.12717,
   DOI: https://doi.org/10.37236/15094. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.EulerMahonian.Denert
public import PaperLib.Combinatorics.Enumerative.EulerMahonian.RawlingsCriterion
public import Mathlib.GroupTheory.Perm.List

/-!
# Sorted Position Lists and `List.formPerm` Evaluation Primitives

This module provides last-element deletion (`removeLastPerm`), position-sorted and value-sorted
lists of finite subsets of `Fin m` (`sortedPosList`, `sortedByValPosList`), and `List.formPerm`
pointwise evaluation lemmas under standard Lean axioms for `arXiv:2508.12717`
(`New_r_Euler_Mahonian_statistics.tex`).

## Main declarations

* `Papers.arxiv_2508_12717.insertLast_last_apply_castSucc`,
  `Papers.arxiv_2508_12717.insertLast_last_apply_last`,
  `Papers.arxiv_2508_12717.removeLastPerm`,
  `Papers.arxiv_2508_12717.removeLastPerm_apply_castSucc`,
  `Papers.arxiv_2508_12717.removeLastPerm_insertMaxPerm`: last-element embedding and deletion.
* `Papers.arxiv_2508_12717.sortedPosList`,
  `Papers.arxiv_2508_12717.sortedPosList_eq_of_pairwise_lt`,
  `Papers.arxiv_2508_12717.sortedByValPosList`: position-sorted and `σ`-value-sorted lists of a
  finset `S : Finset (Fin m)`.
* `Papers.arxiv_2508_12717.formPerm_reverse_apply_head`,
  `Papers.arxiv_2508_12717.formPerm_reverse_apply_getElem_succ`,
  `Papers.arxiv_2508_12717.formPerm_append_singleton_apply_lt`,
  `Papers.arxiv_2508_12717.formPerm_append_singleton_apply_last_xs`,
  `Papers.arxiv_2508_12717.formPerm_append_singleton_apply_right`: `List.formPerm` evaluation.

## Source correspondence

- `New_r_Euler_Mahonian_statistics.tex`: sorted excedance-letter
  and non-excedance-letter list indexing and cyclic permutation primitives in Sections 2 and 4.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_12717

open Equiv Equiv.Perm

/-! ### Last-slot embedding helpers for `insertMaxPerm (Fin.last m)` -/

section InsertLastHelpers

/-- Evaluating `insertMaxPerm (Fin.last m) σ` at `i.castSucc` yields `(σ i).castSucc`. -/
theorem insertLast_last_apply_castSucc {m : ℕ} (σ : Perm (Fin m)) (i : Fin m) :
    insertMaxPerm (Fin.last m) σ i.castSucc = (σ i).castSucc :=
  insertMaxPerm_last_apply_castSucc σ i

/-- Evaluating `insertMaxPerm (Fin.last m) σ` at `Fin.last m` yields `Fin.last m`. -/
theorem insertLast_last_apply_last {m : ℕ} (σ : Perm (Fin m)) :
    insertMaxPerm (Fin.last m) σ (Fin.last m) = Fin.last m :=
  insertMaxPerm_apply_self (Fin.last m) σ

/-- Delete the maximum value `Fin.last m` from `w : Perm (Fin (m + 1))` at position
`w.symm (Fin.last m)`, returning the induced permutation in `Perm (Fin m)`. -/
def removeLastPerm {m : ℕ} (w : Perm (Fin (m + 1))) : Perm (Fin m) where
  toFun j := (w ((w.symm (Fin.last m)).succAbove j)).castPred fun heq ↦
    Fin.succAbove_ne (w.symm (Fin.last m)) j
      (w.injective (heq.trans (w.apply_symm_apply (Fin.last m)).symm))
  invFun k :=
    if h : w.symm k.castSucc < w.symm (Fin.last m) then
      (w.symm k.castSucc).castPred (Fin.ne_last_of_lt h)
    else
      (w.symm k.castSucc).pred (Fin.ne_zero_of_lt (lt_of_le_of_ne (not_lt.mp h)
        (Ne.symm fun heq ↦ (Fin.castSucc_lt_last k).ne (w.symm.injective heq))))
  left_inv j := by
    dsimp only
    simp only [Fin.castSucc_castPred, Equiv.symm_apply_apply]
    rcases lt_or_ge j.castSucc (w.symm (Fin.last m)) with h | h
    · have hsa := Fin.succAbove_of_castSucc_lt (w.symm (Fin.last m)) j h
      rw [dite_eq_left (by simpa [hsa] using h)]
      simp [hsa]
    · have hsa := Fin.succAbove_of_le_castSucc (w.symm (Fin.last m)) j h
      rw [dite_eq_right (by rw [hsa, not_lt]; exact Fin.le_trans h (Fin.castSucc_le_succ j))]
      simp [hsa]
  right_inv k := Fin.castSucc_inj.mp (by
    let z := w.symm (Fin.last m)
    have hne : w.symm k.castSucc ≠ z := fun heq ↦
      (Fin.castSucc_lt_last k).ne (w.symm.injective heq)
    have hsa :
        z.succAbove (if h : w.symm k.castSucc < z then
            (w.symm k.castSucc).castPred (Fin.ne_last_of_lt h)
          else (w.symm k.castSucc).pred (Fin.ne_zero_of_lt
            (lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)))) = w.symm k.castSucc := by
      split_ifs with h
      · rw [Fin.succAbove_of_castSucc_lt, Fin.castSucc_castPred]; simpa using h
      · rw [Fin.succAbove_of_le_castSucc, Fin.succ_pred]
        rw [Fin.le_castSucc_iff, Fin.succ_pred]; exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
    dsimp only
    rw [Fin.castSucc_castPred]
    change w (z.succAbove _) = k.castSucc
    rw [hsa, w.apply_symm_apply])

/-- Evaluating `removeLastPerm w` at `j : Fin m` in `Fin (m + 1)` recovers `w` at
`(w.symm (Fin.last m)).succAbove j`. -/
@[simp, grind =]
theorem removeLastPerm_apply_castSucc {m : ℕ} (w : Perm (Fin (m + 1))) (j : Fin m) :
    (removeLastPerm w j).castSucc = w ((w.symm (Fin.last m)).succAbove j) := by
  dsimp only [removeLastPerm, Equiv.coe_fn_mk]
  exact Fin.castSucc_castPred _ _

/-- Deleting `Fin.last m` after `insertMaxPerm p σ` recovers `σ`. -/
@[simp, grind =]
theorem removeLastPerm_insertMaxPerm {m : ℕ} (p : Fin (m + 1)) (σ : Perm (Fin m)) :
    removeLastPerm (insertMaxPerm p σ) = σ :=
  Equiv.Perm.ext fun j ↦ Fin.castSucc_inj.mp (by
    rw [removeLastPerm_apply_castSucc, insertMaxPerm_symm_last, insertMaxPerm_apply_succAbove])

end InsertLastHelpers

/-! ### Sorted position lists on `Fin m` -/

section SortedPosLists

variable {m : ℕ}

/-- The list of elements of `S : Finset (Fin m)` sorted in strictly increasing position order. -/
def sortedPosList (S : Finset (Fin m)) : List (Fin m) :=
  S.sort (· ≤ ·)

/-- Definitional expansion of `sortedPosList`. -/
lemma sortedPosList_def (S : Finset (Fin m)) :
    sortedPosList S = S.sort (· ≤ ·) := rfl

/-- `sortedPosList S` has no duplicate elements. -/
@[simp]
theorem nodup_sortedPosList (S : Finset (Fin m)) : (sortedPosList S).Nodup := by
  rw [sortedPosList_def]
  exact S.sort_nodup (· ≤ ·)

/-- Membership in `sortedPosList S` holds iff `i ∈ S`. -/
@[simp, grind =]
theorem mem_sortedPosList_iff (S : Finset (Fin m)) (i : Fin m) :
    i ∈ sortedPosList S ↔ i ∈ S := by
  rw [sortedPosList_def]
  exact S.mem_sort (· ≤ ·)

/-- Converting `sortedPosList S` back to a finset recovers `S`. -/
@[simp, grind =]
theorem toFinset_sortedPosList (S : Finset (Fin m)) : (sortedPosList S).toFinset = S := by
  rw [sortedPosList_def]
  exact S.sort_toFinset (· ≤ ·)

/-- The length of `sortedPosList S` equals `S.card`. -/
@[simp, grind =]
theorem length_sortedPosList (S : Finset (Fin m)) : (sortedPosList S).length = S.card := by
  rw [sortedPosList_def]
  exact S.length_sort (· ≤ ·)

/-- `sortedPosList S` is strictly increasing (`List.Pairwise (· < ·)`). -/
theorem pairwise_lt_sortedPosList (S : Finset (Fin m)) :
    (sortedPosList S).Pairwise (· < ·) := by
  rw [sortedPosList_def]
  exact S.sortedLT_sort.pairwise

/-- Any strictly increasing list whose `toFinset` equals `S` is `S.sort (· ≤ ·)`. -/
theorem sortedPosList_eq_of_pairwise_lt {α : Type*} [LinearOrder α]
    {S : Finset α} {L : List α} (hpair : L.Pairwise (· < ·)) (hmem : L.toFinset = S) :
    S.sort (· ≤ ·) = L := by
  rw [← hmem]; exact (List.toFinset_sort (· ≤ ·) (hpair.imp ne_of_lt)).mpr (hpair.imp le_of_lt)

/-- Any strictly increasing list on `Fin m` with the same membership as `S` equals
`sortedPosList S`. -/
theorem sortedPosList_eq_of_mem_iff {S : Finset (Fin m)} {L : List (Fin m)}
    (hpair : L.Pairwise (· < ·)) (hmem : ∀ x, x ∈ L ↔ x ∈ S) : sortedPosList S = L := by
  rw [sortedPosList_def]; exact sortedPosList_eq_of_pairwise_lt hpair (by ext x; simp [hmem x])

/-- The list of positions in `S : Finset (Fin m)` ordered by increasing `σ`-value. -/
def sortedByValPosList (σ : Perm (Fin m)) (S : Finset (Fin m)) : List (Fin m) :=
  ((S.image σ).sort (· ≤ ·)).map σ.symm

/-- Definitional expansion of `sortedByValPosList`. -/
lemma sortedByValPosList_def (σ : Perm (Fin m)) (S : Finset (Fin m)) :
    sortedByValPosList σ S = ((S.image σ).sort (· ≤ ·)).map σ.symm := rfl

/-- `sortedByValPosList σ S` has no duplicate elements. -/
@[simp]
theorem nodup_sortedByValPosList (σ : Perm (Fin m)) (S : Finset (Fin m)) :
    (sortedByValPosList σ S).Nodup := by
  rw [sortedByValPosList_def]
  exact ((S.image σ).sort_nodup (· ≤ ·)).map σ.symm.injective

/-- Membership in `sortedByValPosList σ S` holds iff `i ∈ S`. -/
@[simp, grind =]
theorem mem_sortedByValPosList_iff (σ : Perm (Fin m)) (S : Finset (Fin m)) (i : Fin m) :
    i ∈ sortedByValPosList σ S ↔ i ∈ S := by
  rw [sortedByValPosList_def, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Finset.mem_sort, Finset.mem_image] at hv
    rcases hv with ⟨j, hj, hjv⟩
    rw [← hjv, σ.symm_apply_apply]
    exact hj
  · intro hi
    refine ⟨σ i, ?_, σ.symm_apply_apply i⟩
    rw [Finset.mem_sort]
    exact Finset.mem_image_of_mem σ hi

/-- Converting `sortedByValPosList σ S` back to a finset recovers `S`. -/
@[simp, grind =]
theorem toFinset_sortedByValPosList (σ : Perm (Fin m)) (S : Finset (Fin m)) :
    (sortedByValPosList σ S).toFinset = S := by
  ext i
  simp

/-- The length of `sortedByValPosList σ S` equals `S.card`. -/
@[simp, grind =]
theorem length_sortedByValPosList (σ : Perm (Fin m)) (S : Finset (Fin m)) :
    (sortedByValPosList σ S).length = S.card := by
  rw [sortedByValPosList_def, List.length_map, Finset.length_sort,
    Finset.card_image_of_injective _ σ.injective]

/-- Mapping `σ` over `sortedByValPosList σ S` yields a strictly increasing list. -/
theorem pairwise_lt_map_sortedByValPosList (σ : Perm (Fin m)) (S : Finset (Fin m)) :
    ((sortedByValPosList σ S).map σ).Pairwise (· < ·) := by
  rw [sortedByValPosList_def, List.map_map]
  have hcomp : (⇑σ ∘ ⇑σ.symm) = id := funext σ.apply_symm_apply
  rw [hcomp, List.map_id]
  exact (S.image σ).sortedLT_sort.pairwise

/-- Any list `L` on `Fin m` whose `σ`-image is strictly increasing and whose membership coincides
with `S` equals `sortedByValPosList σ S`. -/
theorem sortedByValPosList_eq_of_mem_iff (σ : Perm (Fin m))
    {S : Finset (Fin m)} {L : List (Fin m)}
    (hpair : (L.map σ).Pairwise (· < ·)) (hmem : ∀ x, x ∈ L ↔ x ∈ S) :
    sortedByValPosList σ S = L := by
  rw [sortedByValPosList_def]
  have hmap : (L.map σ).toFinset = S.image σ := by
    ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    exact ⟨fun ⟨x, hx, he⟩ ↦ ⟨x, (hmem x).mp hx, he⟩,
      fun ⟨x, hx, he⟩ ↦ ⟨x, (hmem x).mpr hx, he⟩⟩
  rw [sortedPosList_eq_of_pairwise_lt hpair hmap, List.map_map,
    show (⇑σ.symm ∘ ⇑σ) = id from funext σ.symm_apply_apply, List.map_id]

/-- Mapping `Fin.castSucc` over a strictly increasing list preserves strict monotonicity. -/
theorem pairwise_lt_map_castSucc {L : List (Fin m)} (h : L.Pairwise (· < ·)) :
    (L.map Fin.castSucc).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem] at h ⊢
  intro i j hi hj hij; simp only [List.length_map] at hi hj
  simpa only [List.getElem_map, Fin.castSucc_lt_castSucc_iff] using h i j hi hj hij

/-- Appending `Fin.last m` to `L.map Fin.castSucc` preserves strict monotonicity. -/
theorem pairwise_lt_append_last {L : List (Fin m)} (h : L.Pairwise (· < ·)) :
    (L.map Fin.castSucc ++ [Fin.last m]).Pairwise (· < ·) :=
  List.pairwise_append.mpr ⟨pairwise_lt_map_castSucc h, List.pairwise_singleton _ _,
    fun _ ha _ hb ↦ by
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      rw [List.mem_singleton.mp hb]; exact Fin.castSucc_lt_last x⟩

/-- Order-preserving embeddings agreeing on `S` preserve restricted inversion counts. -/
theorem card_inversions_map_of_lt (e : Fin m ↪ Fin (m + 1))
    (he : ∀ i j : Fin m, e i < e j ↔ i < j) (S : Finset (Fin m))
    (σ : Perm (Fin m)) (w : Perm (Fin (m + 1))) (hw : ∀ i ∈ S, w (e i) = (σ i).castSucc) :
    ((S.map e).inversions w).card = (S.inversions σ).card := by
  refine (Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_).symm
  · rintro ⟨i, j⟩ hp; rw [Finset.mem_inversions] at hp ⊢
    refine ⟨Finset.mem_map.mpr ⟨i, hp.1, rfl⟩, Finset.mem_map.mpr ⟨j, hp.2.1, rfl⟩,
      (he i j).mpr hp.2.2.1, ?_⟩
    rw [hw i hp.1, hw j hp.2.1, Fin.castSucc_lt_castSucc_iff]; exact hp.2.2.2
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq; exact Prod.ext (e.injective heq.1) (e.injective heq.2)
  · rintro ⟨a, b⟩ hab; rw [Finset.mem_inversions] at hab
    rcases Finset.mem_map.mp hab.1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hab.2.1 with ⟨j, hj, rfl⟩
    have hwij := hab.2.2.2; rw [hw i hi, hw j hj, Fin.castSucc_lt_castSucc_iff] at hwij
    exact ⟨(i, j), Finset.mem_inversions.mpr ⟨hi, hj, (he i j).mp hab.2.2.1, hwij⟩, rfl⟩

/-- If `i ∉ S` and `L` has the same membership as `S`, then `i.castSucc ∉ L.map Fin.castSucc ++
[Fin.last m]`. -/
theorem not_mem_map_castSucc_append_last {S : Finset (Fin m)}
    {L : List (Fin m)} (hmem : ∀ x, x ∈ L ↔ x ∈ S) {i : Fin m} (hi : i ∉ S) :
    i.castSucc ∉ L.map Fin.castSucc ++ [Fin.last m] := fun hm ↦ by
  rw [List.mem_append, List.mem_map, List.mem_singleton] at hm
  rcases hm with ⟨x, hx, heq⟩ | hlast
  · exact hi ((Fin.castSucc_inj.mp heq) ▸ (hmem x).mp hx)
  · exact (Fin.castSucc_lt_last i).ne hlast

/-- Converting `L.map Fin.castSucc` to a finset matches `S.map Fin.castSuccEmb` when `L` and `S`
have identical membership. -/
theorem map_castSucc_toFinset_eq {S : Finset (Fin m)}
    {L : List (Fin m)} (hmem : ∀ x, x ∈ L ↔ x ∈ S) :
    (L.map Fin.castSucc).toFinset = S.map Fin.castSuccEmb := by
  ext k; rw [Finset.mem_map, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨x, hx, he⟩ ↦ ⟨x, (hmem x).mp hx, he⟩,
    fun ⟨x, hx, he⟩ ↦ ⟨x, (hmem x).mpr hx, he⟩⟩

end SortedPosLists

/-! ### `List.formPerm` evaluation and cycle-shift inversion primitives -/

section FormPermEval

variable {α : Type*} [DecidableEq α]

/-- The reverse cycle `(x :: xs).reverse.formPerm` sends `x` to the last element of `x :: xs`. -/
theorem formPerm_reverse_apply_head (x : α) (xs : List α) :
    (x :: xs).reverse.formPerm x = (x :: xs).getLast (List.cons_ne_nil x xs) := by
  rw [List.formPerm_reverse, Equiv.Perm.inv_eq_iff_eq]
  exact (List.formPerm_apply_getLast x xs).symm

/-- For a duplicate-free list `L`, `L.reverse.formPerm` sends `L[i + 1]` to `L[i]`. -/
theorem formPerm_reverse_apply_getElem_succ (L : List α) (hnd : L.Nodup) {i : ℕ}
    (hi : i + 1 < L.length) :
    L.reverse.formPerm L[i + 1] = L[i] := by
  rw [List.formPerm_reverse, Equiv.Perm.inv_eq_iff_eq]
  exact (List.formPerm_apply_lt_getElem L hnd i hi).symm

/-- When `(xs ++ [u]).Nodup` and `i + 1 < xs.length`, `(xs ++ [u]).formPerm` maps `xs[i]` to
`xs[i + 1]`. -/
theorem formPerm_append_singleton_apply_lt (xs : List α) (u : α) (hnd : (xs ++ [u]).Nodup)
    {i : ℕ} (hi : i + 1 < xs.length) :
    (xs ++ [u]).formPerm xs[i] = xs[i + 1] := by
  have h1 : i < xs.length := Nat.lt_of_succ_lt hi
  have h2 : i + 1 < (xs ++ [u]).length := by simp; omega
  have h := List.formPerm_apply_lt_getElem (xs ++ [u]) hnd i h2
  simpa [List.getElem_append_left h1, List.getElem_append_left hi] using h

/-- When `(xs ++ [u]).Nodup` and `xs ≠ []`, `(xs ++ [u]).formPerm` maps `xs.getLast hx` to `u`. -/
theorem formPerm_append_singleton_apply_last_xs (xs : List α) (u : α)
    (hnd : (xs ++ [u]).Nodup) (hx : xs ≠ []) :
    (xs ++ [u]).formPerm (xs.getLast hx) = u := by
  have hpos : 0 < xs.length := List.length_pos_of_ne_nil hx
  have hlt : xs.length - 1 < xs.length := Nat.sub_lt hpos Nat.one_pos
  have hlen : xs.length - 1 + 1 < (xs ++ [u]).length := by simp; omega
  have h := List.formPerm_apply_lt_getElem (xs ++ [u]) hnd (xs.length - 1) hlen
  rw [List.getElem_append_left hlt, ← List.getLast_eq_getElem hx] at h
  have hr : (xs ++ [u])[xs.length - 1 + 1] = u := by
    rw [List.getElem_append_right (by omega)]
    simp [Nat.sub_add_cancel hpos]
  exact h.trans hr

/-- When `xs ≠ []`, `(xs ++ [u]).formPerm` maps `u` to `xs.head hx`. -/
theorem formPerm_append_singleton_apply_right (xs : List α) (u : α) (hx : xs ≠ []) :
    (xs ++ [u]).formPerm u = xs.head hx := by
  rcases xs with _ | ⟨y, ys⟩
  · exact absurd rfl hx
  · exact List.formPerm_cons_concat_apply_last y u ys

end FormPermEval

end Papers.arxiv_2508_12717
