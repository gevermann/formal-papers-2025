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

public import Papers.arxiv_2501_12083.ListPermHelpers

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

/-!
# Unified Step 1--3 Construction for $\beta_{n,g,\ell}$ and $\beta^*_{n,g,\ell}$

This module isolates the parameterized Step 2 prefix-cycle construction (`prefixCycleList`,
`prefixPermMid`) and Step 3 left-rotation construction (`betaGen`) over arbitrary qualifying
prefix index sets `S : Finset (Fin m)` and starting indices `x : Fin m`, reusing
`ListPermHelpers` for Step 1 value shifting and Step 3 rotation machinery.

## Main declarations

* `prefixCycleList`, `prefixCycleList_def`, `mem_prefixCycleList_iff`, `nodup_prefixCycleList`,
  `formPerm_prefixCycleList_apply_of_notMem`, `formPerm_prefixCycleList_apply_self`,
  `formPerm_prefixCycleList_apply_level`, `formPerm_prefixCycleList_apply_of_mem_gt`.
* `prefixPermMid`, `prefixPermMid_def`, `shiftAddLevelVal_eq_castSucc_of_mem`,
  `prefixPermMid_apply_self`, `prefixPermMid_apply_level`, `prefixPermMid_apply_of_mem_gt`,
  `prefixPermMid_apply_succAbove_of_not_cycle`, `prefixPermMid_apply_castSucc_of_lt_notMem`,
  `prefixPermMid_apply_succ_of_ge`, `not_mem_gapLevelExcp_prefixPermMid_level`,
  `mem_gapLevelExcp_prefixPermMid_self`, `mem_gapLevelExcp_prefixPermMid_succ_iff`,
  `mem_gapLevelExcp_add_prefixPermMid_iff`, `gapLevelExcl_add_prefixPermMid`,
  `gapLevelExcp_prefixPermMid_eq_of_level`.
* `betaGen`, `betaGen_def`, `leftAddExcl_prefixPermMid_nonempty`,
  `prefixPermMid_apply_self_eq_min'`, `betaGen_apply_of_not_left_excp`, `betaGen_apply_of_ge`,
  `betaGen_apply_self`, `betaGen_gapLevelExcp_add`, `betaGen_gapLevelExcl_add`,
  `leftAddExcl_betaGen`, `rotDownPerm_betaGen`, `maxLeftExcpPos_betaGen`, `betaGen_gapLevelExc`,
  `betaGen_inPermSet`, `betaGen_not_inPermSet1`, `betaGen_gapLevelExcp_level`.

## Source correspondence

- `main.tex` (`arXiv:2501.12083v1`):
  - L693--714, L733--779, L841--880, L1561--1607: unified Step 1--3 construction.

## Formalization Notes

None for the definitions and theorems in this module.
-/

public section

namespace Papers.arxiv_2501_12083

open Equiv

/-! ### Section 1: Parameterized Step 2 Prefix-Cycle List -/

section PrefixCycle

variable {m : ℕ}

/-- The Step 2 cycle list `[ℓ₀, i_k, ..., i_{y+1}, x]` formed from `ℓ₀` and the elements of `S`
at or after `x` in decreasing order. -/
def prefixCycleList (S : Finset (Fin m)) (x : Fin m) (ℓ₀ : Fin (m + 1)) : List (Fin (m + 1)) :=
  ℓ₀ :: (((S.filter fun i ↦ x.val ≤ i.val).sort (· ≤ ·)).reverse.map Fin.castSucc)

theorem prefixCycleList_def (S : Finset (Fin m)) (x : Fin m) (ℓ₀ : Fin (m + 1)) :
    prefixCycleList S x ℓ₀ =
      ℓ₀ :: (((S.filter fun i ↦ x.val ≤ i.val).sort (· ≤ ·)).reverse.map Fin.castSucc) := by
  rfl

@[simp, grind =]
theorem mem_prefixCycleList_iff (S : Finset (Fin m)) (x : Fin m) (ℓ₀ z : Fin (m + 1)) :
    z ∈ prefixCycleList S x ℓ₀ ↔ z = ℓ₀ ∨ ∃ i ∈ S, x.val ≤ i.val ∧ i.castSucc = z := by
  simp [prefixCycleList_def, Finset.mem_sort, and_assoc]

/-- Duplicate-freeness of `prefixCycleList S x ℓ₀` when `S` lies strictly below `ℓ₀`. -/
theorem nodup_prefixCycleList (S : Finset (Fin m)) (x : Fin m) (ℓ₀ : Fin (m + 1))
    (hS_lt : ∀ i ∈ S, i.castSucc < ℓ₀) : (prefixCycleList S x ℓ₀).Nodup := by
  rw [prefixCycleList_def, List.nodup_cons]
  refine ⟨fun hm ↦ ?_, ((reverse_sort_sortedGT _).nodup).map (Fin.castSucc_injective _)⟩
  simp only [List.mem_map, List.mem_reverse, Finset.mem_sort, Finset.mem_filter] at hm
  rcases hm with ⟨i, ⟨hiS, _⟩, hieq⟩
  exact (hS_lt i hiS).ne hieq

private lemma prefixCycleList_tail_ne_nil (S : Finset (Fin m)) {x : Fin m} (hxS : x ∈ S) :
    ((S.filter fun i ↦ x.val ≤ i.val).sort (· ≤ ·)).reverse ≠ [] :=
  List.ne_nil_of_mem (List.mem_reverse.mpr
    ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hxS, le_rfl⟩)))

/-- `(prefixCycleList S x ℓ₀).formPerm` fixes every element not in `prefixCycleList S x ℓ₀`. -/
theorem formPerm_prefixCycleList_apply_of_notMem (S : Finset (Fin m)) (x : Fin m)
    (ℓ₀ : Fin (m + 1)) {z : Fin (m + 1)} (hz : z ∉ prefixCycleList S x ℓ₀) :
    (prefixCycleList S x ℓ₀).formPerm z = z :=
  List.formPerm_apply_of_notMem hz

/-- `(prefixCycleList S x ℓ₀).formPerm` maps `x.castSucc` to `ℓ₀`. -/
theorem formPerm_prefixCycleList_apply_self (S : Finset (Fin m)) {x : Fin m}
    (ℓ₀ : Fin (m + 1)) (hS_lt : ∀ i ∈ S, i.castSucc < ℓ₀) (hxS : x ∈ S) :
    (prefixCycleList S x ℓ₀).formPerm x.castSucc = ℓ₀ := by
  set U := S.filter fun i ↦ x.val ≤ i.val
  set R := (U.sort (· ≤ ·)).reverse
  have hneR : R ≠ [] := prefixCycleList_tail_ne_nil S hxS
  have hU_ne : U.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxS, le_rfl⟩⟩
  have hmin : U.min' hU_ne = x :=
    le_antisymm (Finset.min'_le U x (Finset.mem_filter.mpr ⟨hxS, le_rfl⟩))
      (Finset.le_min' _ _ _ fun i hi ↦ (Finset.mem_filter.mp hi).2)
  have hlastR : R[R.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hneR) Nat.zero_lt_one) =
      x := by
    rw [← List.getLast_eq_getElem hneR, getLast_reverse_sort_eq_min' U hU_ne, hmin]
  have hlen : (prefixCycleList S x ℓ₀).length = R.length + 1 := by
    simp [prefixCycleList_def, R, U]
  have idx_lt : R.length < (prefixCycleList S x ℓ₀).length := by omega
  have hget : (prefixCycleList S x ℓ₀)[R.length]'idx_lt = x.castSucc := by
    have h1 : 1 ≤ R.length := List.length_pos_of_ne_nil hneR
    rw [← Option.some.injEq, ← List.getElem?_eq_getElem idx_lt, prefixCycleList_def,
      show R.length = (R.length - 1) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_map, List.getElem?_eq_getElem (Nat.sub_lt h1 Nat.zero_lt_one),
      Option.map_some, hlastR]
  rw [← hget, List.formPerm_apply_getElem _ (nodup_prefixCycleList S x ℓ₀ hS_lt) R.length idx_lt]
  have hmod : (R.length + 1) % (prefixCycleList S x ℓ₀).length = 0 := by
    rw [hlen, Nat.mod_self]
  simp_rw [hmod]
  change (ℓ₀ :: R.map Fin.castSucc)[0]'_ = ℓ₀
  rfl

/-- `(prefixCycleList S x ℓ₀).formPerm` maps `ℓ₀` to `(S.max' ⟨x, hxS⟩).castSucc`. -/
theorem formPerm_prefixCycleList_apply_level (S : Finset (Fin m)) {x : Fin m}
    (ℓ₀ : Fin (m + 1)) (hS_lt : ∀ i ∈ S, i.castSucc < ℓ₀) (hxS : x ∈ S) :
    (prefixCycleList S x ℓ₀).formPerm ℓ₀ = (S.max' ⟨x, hxS⟩).castSucc := by
  set U := S.filter fun i ↦ x.val ≤ i.val
  set R := (U.sort (· ≤ ·)).reverse
  have hneR : R ≠ [] := prefixCycleList_tail_ne_nil S hxS
  have hU_ne : U.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxS, le_rfl⟩⟩
  have hmax : U.max' hU_ne = S.max' ⟨x, hxS⟩ :=
    le_antisymm (Finset.le_max' S _ (Finset.mem_filter.mp (Finset.max'_mem U hU_ne)).1)
      (Finset.le_max' U _ (Finset.mem_filter.mpr
        ⟨Finset.max'_mem S ⟨x, hxS⟩, Finset.le_max' S x hxS⟩))
  have hheadR : R[0]'(List.length_pos_of_ne_nil hneR) = S.max' ⟨x, hxS⟩ := by
    rw [← List.head_eq_getElem_zero hneR, head_reverse_sort_eq_max' U hU_ne, hmax]
  have hlen : 1 + 1 ≤ (prefixCycleList S x ℓ₀).length := by
    have := List.length_pos_of_ne_nil hneR
    have hlenR : (prefixCycleList S x ℓ₀).length = R.length + 1 := by
      simp [prefixCycleList_def, R, U]
    omega
  have h0 : (prefixCycleList S x ℓ₀)[0]'(by omega) = ℓ₀ := by simp [prefixCycleList_def]
  have hfp := List.formPerm_apply_lt_getElem (prefixCycleList S x ℓ₀)
    (nodup_prefixCycleList S x ℓ₀ hS_lt) 0 hlen
  rw [h0] at hfp
  rw [hfp, ← Option.some.injEq, ← List.getElem?_eq_getElem hlen, prefixCycleList_def,
    List.getElem?_cons_succ, List.getElem?_map,
    List.getElem?_eq_getElem (List.length_pos_of_ne_nil hneR), Option.map_some, hheadR]

/-- For `i ∈ S` with `x < i`, `(prefixCycleList S x ℓ₀).formPerm` maps `i.castSucc` to the
predecessor of `i` inside `S`. -/
theorem formPerm_prefixCycleList_apply_of_mem_gt (S : Finset (Fin m)) {x i : Fin m}
    (ℓ₀ : Fin (m + 1)) (hS_lt : ∀ j ∈ S, j.castSucc < ℓ₀) (hxS : x ∈ S) (hiS : i ∈ S)
    (hxi : x < i) :
    (prefixCycleList S x ℓ₀).formPerm i.castSucc =
      ((S.filter fun j ↦ j < i).max' ⟨x, Finset.mem_filter.mpr ⟨hxS, hxi⟩⟩).castSucc := by
  set U := S.filter fun j ↦ x.val ≤ j.val
  set R := (U.sort (· ≤ ·)).reverse
  have hneR : R ≠ [] := prefixCycleList_tail_ne_nil S hxS
  have hU_ne : U.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxS, le_rfl⟩⟩
  have hiR : i ∈ R := List.mem_reverse.mpr
    ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hiS, le_of_lt hxi⟩))
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hiR
  have hk1 : k + 1 < R.length := by
    by_contra hnot; have hk_eq : k = R.length - 1 := by omega
    subst hk_eq; rw [← List.getLast_eq_getElem hneR, getLast_reverse_sort_eq_min' U hU_ne] at hkeq
    have hmin : U.min' hU_ne = x :=
      le_antisymm (Finset.min'_le U x (Finset.mem_filter.mpr ⟨hxS, le_rfl⟩))
        (Finset.le_min' _ _ _ fun j hj ↦ (Finset.mem_filter.mp hj).2)
    rw [hmin] at hkeq; exact hxi.ne hkeq
  have hlen : (k + 1) + 1 < (prefixCycleList S x ℓ₀).length := by
    have hlenR : (prefixCycleList S x ℓ₀).length = R.length + 1 := by
      simp [prefixCycleList_def, R, U]
    omega
  have hget : (prefixCycleList S x ℓ₀)[k + 1]'(by omega) = i.castSucc := by
    rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), prefixCycleList_def,
      List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hk,
      Option.map_some, hkeq]
  rw [← hget, List.formPerm_apply_lt_getElem _ (nodup_prefixCycleList S x ℓ₀ hS_lt) (k + 1) hlen]
  have hnext : (prefixCycleList S x ℓ₀)[k + 2]'hlen = (R[k + 1]'hk1).castSucc := by
    rw [← Option.some.injEq, ← List.getElem?_eq_getElem hlen, prefixCycleList_def,
      List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hk1, Option.map_some]
  have hmax_lt := reverse_sort_getElem_succ_eq_max' U hk1
  change R[k + 1] = (U.filter fun y ↦ y < R[k]).max' _ at hmax_lt
  rw [hnext, Fin.castSucc_inj, hmax_lt]
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun j hj ↦ Finset.le_max' _ _ ?_
    obtain ⟨hjU, hjlt⟩ := Finset.mem_filter.mp hj
    rw [hkeq] at hjlt
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hjU).1, hjlt⟩
  · refine Finset.max'_le _ _ _ fun j hj ↦ ?_
    obtain ⟨hjS, hjlt⟩ := Finset.mem_filter.mp hj
    rw [← hkeq] at hjlt hxi
    by_cases hxj : x.val ≤ j.val
    · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hjS, hxj⟩, hjlt⟩)
    · exact le_trans (le_of_lt (Nat.lt_of_not_ge hxj))
        (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxS, le_rfl⟩, hxi⟩))

end PrefixCycle

/-! ### Section 2: Intermediate Step 1+2 Permutation `prefixPermMid` -/

section PrefixPermMid

variable {m : ℕ}

/-- The intermediate Step 1+2 permutation $\theta$ parameterized by `(S, x)`. -/
noncomputable def prefixPermMid (π : Perm (Fin m)) (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1)
    (S : Finset (Fin m)) (x : Fin m) : Perm (Fin (m + 1)) :=
  shiftAddLevelCycle π g ℓ * Perm.insertMaxPerm ⟨ℓ - 1, by omega⟩ π *
    (prefixCycleList S x ⟨ℓ - 1, by omega⟩).formPerm

theorem prefixPermMid_def (π : Perm (Fin m)) (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1)
    (S : Finset (Fin m)) (x : Fin m) :
    prefixPermMid π g ℓ hn S x =
      shiftAddLevelCycle π g ℓ * Perm.insertMaxPerm ⟨ℓ - 1, by omega⟩ π *
        (prefixCycleList S x ⟨ℓ - 1, by omega⟩).formPerm := by rfl

section MidEval

variable {π : Perm (Fin m)} {g ℓ : ℕ} {hn : g + ℓ ≤ m + 1} {S : Finset (Fin m)} {x : Fin m}

private lemma castSucc_lt_level_of_mem (hℓ : 1 ≤ ℓ)
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) :
    ∀ i ∈ S, i.castSucc < (⟨ℓ - 1, by omega⟩ : Fin (m + 1)) := fun i hiS ↦
  Fin.lt_def.mpr (by have := (hS i hiS).1; dsimp; omega)

/-- For `i ∈ S`, `shiftAddLevelVal π g ℓ i` fixes `(π i).castSucc`. -/
theorem shiftAddLevelVal_eq_castSucc_of_mem
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) {i : Fin m} (hiS : i ∈ S) :
    shiftAddLevelVal π g ℓ i = (π i).castSucc := by
  refine shiftAddLevelVal_of_not_excp π g ℓ fun hm ↦ ?_
  rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hm; have := (hS i hiS).2; omega

/-- Evaluation of `prefixPermMid` at `x.castSucc`: equals `minAddLevelLetter π g ℓ`. -/
theorem prefixPermMid_apply_self (hℓ : 1 ≤ ℓ)
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) (hxS : x ∈ S) :
    prefixPermMid π g ℓ hn S x x.castSucc = minAddLevelLetter π g ℓ := by
  rw [prefixPermMid_def, Perm.mul_apply, Perm.mul_apply,
    formPerm_prefixCycleList_apply_self S ⟨ℓ - 1, by omega⟩
      (castSucc_lt_level_of_mem (hn := hn) hℓ hS) hxS,
    Perm.insertMaxPerm_apply_self, minAddLevelLetter_def]

/-- Evaluation of `prefixPermMid` at the level position `ℓ - 1`. -/
theorem prefixPermMid_apply_level (hℓ : 1 ≤ ℓ)
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) (hxS : x ∈ S) :
    prefixPermMid π g ℓ hn S x ⟨ℓ - 1, by omega⟩ = (π (S.max' ⟨x, hxS⟩)).castSucc := by
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hmax_mem : S.max' ⟨x, hxS⟩ ∈ S := Finset.max'_mem S ⟨x, hxS⟩
  have hmax_lt : (S.max' ⟨x, hxS⟩).castSucc < ℓ₀ :=
    castSucc_lt_level_of_mem (hn := hn) hℓ hS _ hmax_mem
  rw [prefixPermMid_def, Perm.mul_apply, Perm.mul_apply,
    formPerm_prefixCycleList_apply_level S ℓ₀ (castSucc_lt_level_of_mem (hn := hn) hℓ hS) hxS,
    ← Fin.succAbove_of_castSucc_lt ℓ₀ _ hmax_lt, Perm.insertMaxPerm_apply_succAbove,
    ← shiftAddLevelVal_def, shiftAddLevelVal_eq_castSucc_of_mem hS hmax_mem]

/-- Evaluation of `prefixPermMid` at `i.castSucc` for `i ∈ S` with `x < i`. -/
theorem prefixPermMid_apply_of_mem_gt (hℓ : 1 ≤ ℓ)
    (hS : ∀ j ∈ S, j.val + 1 < ℓ ∧ (π j).val + 1 < g + ℓ) (hxS : x ∈ S)
    {i : Fin m} (hiS : i ∈ S) (hxi : x < i) :
    prefixPermMid π g ℓ hn S x i.castSucc =
      (π ((S.filter fun j ↦ j < i).max'
        ⟨x, Finset.mem_filter.mpr ⟨hxS, hxi⟩⟩)).castSucc := by
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  let prev := (S.filter fun j ↦ j < i).max' ⟨x, Finset.mem_filter.mpr ⟨hxS, hxi⟩⟩
  have hprev_mem : prev ∈ S := (Finset.mem_filter.mp (Finset.max'_mem _ _)).1
  have hprev_lt : prev.castSucc < ℓ₀ := castSucc_lt_level_of_mem (hn := hn) hℓ hS _ hprev_mem
  rw [prefixPermMid_def, Perm.mul_apply, Perm.mul_apply,
    formPerm_prefixCycleList_apply_of_mem_gt S ℓ₀ (castSucc_lt_level_of_mem (hn := hn) hℓ hS)
      hxS hiS hxi,
    ← Fin.succAbove_of_castSucc_lt ℓ₀ prev hprev_lt, Perm.insertMaxPerm_apply_succAbove,
    ← shiftAddLevelVal_def, shiftAddLevelVal_eq_castSucc_of_mem hS hprev_mem]

/-- Evaluation of `prefixPermMid` at `ℓ₀.succAbove i` when `¬ (i ∈ S ∧ x ≤ i)` and `S` lies
strictly left of `ℓ - 1`. -/
theorem prefixPermMid_apply_succAbove_of_not_cycle (hS_lt : ∀ j ∈ S, j.val + 1 < ℓ)
    {i : Fin m} (hi : ¬ (i ∈ S ∧ x ≤ i)) :
    prefixPermMid π g ℓ hn S x ((⟨ℓ - 1, by omega⟩ : Fin (m + 1)).succAbove i) =
      shiftAddLevelVal π g ℓ i := by
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hnot : ℓ₀.succAbove i ∉ prefixCycleList S x ℓ₀ := by
    rw [mem_prefixCycleList_iff]; rintro (heq | ⟨j, hjS, hxj, hjeq⟩)
    · exact ℓ₀.succAbove_ne i heq
    · rcases lt_or_ge i.castSucc ℓ₀ with hlt | hle
      · rw [Fin.succAbove_of_castSucc_lt ℓ₀ i hlt, Fin.castSucc_inj] at hjeq
        subst hjeq; exact hi ⟨hjS, hxj⟩
      · rw [Fin.succAbove_of_le_castSucc ℓ₀ i hle] at hjeq
        have hv := congrArg Fin.val hjeq
        have hj_lt := hS_lt j hjS
        have hi_ge : ℓ - 1 ≤ i.val := hle
        simp only [Fin.val_castSucc, Fin.val_succ] at hv
        omega
  rw [prefixPermMid_def, Perm.mul_apply, Perm.mul_apply,
    formPerm_prefixCycleList_apply_of_notMem S x ℓ₀ hnot, Perm.insertMaxPerm_apply_succAbove,
    ← shiftAddLevelVal_def]

/-- Evaluation of `prefixPermMid` at `i.castSucc` when `i.val + 1 < ℓ` and `¬ (i ∈ S ∧ x ≤ i)`. -/
theorem prefixPermMid_apply_castSucc_of_lt_notMem
    {i : Fin m} (hi_lt : i.val + 1 < ℓ) (hi : ¬ (i ∈ S ∧ x ≤ i)) :
    prefixPermMid π g ℓ hn S x i.castSucc = shiftAddLevelVal π g ℓ i := by
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hilt : i.castSucc < ℓ₀ := Fin.lt_def.mpr (by dsimp [ℓ₀]; omega)
  have hnot : i.castSucc ∉ prefixCycleList S x ℓ₀ := by
    rw [mem_prefixCycleList_iff]; rintro (heq | ⟨j, hjS, hxj, hjeq⟩)
    · exact hilt.ne heq
    · rw [Fin.castSucc_inj] at hjeq; subst hjeq; exact hi ⟨hjS, hxj⟩
  rw [prefixPermMid_def, Perm.mul_apply, Perm.mul_apply,
    formPerm_prefixCycleList_apply_of_notMem S x ℓ₀ hnot,
    ← Fin.succAbove_of_castSucc_lt ℓ₀ i hilt, Perm.insertMaxPerm_apply_succAbove,
    ← shiftAddLevelVal_def]

/-- Evaluation of `prefixPermMid` at `i.succ` when `ℓ - 1 ≤ i.val` and `S` lies strictly left of
`ℓ - 1`. -/
theorem prefixPermMid_apply_succ_of_ge (hS_lt : ∀ j ∈ S, j.val + 1 < ℓ)
    {i : Fin m} (hi_ge : ℓ - 1 ≤ i.val) :
    prefixPermMid π g ℓ hn S x i.succ = shiftAddLevelVal π g ℓ i := by
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hile : ℓ₀ ≤ i.castSucc := Fin.le_def.mpr (by dsimp [ℓ₀]; exact hi_ge)
  rw [← Fin.succAbove_of_le_castSucc ℓ₀ i hile]
  exact prefixPermMid_apply_succAbove_of_not_cycle hS_lt fun ⟨hjS, _⟩ ↦ by
    have := hS_lt i hjS; omega

/-- The level index `ℓ - 1` is not a `(g, ℓ)`-excedance place of `prefixPermMid`. -/
theorem not_mem_gapLevelExcp_prefixPermMid_level (hℓ : 1 ≤ ℓ)
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) (hxS : x ∈ S) :
    (⟨ℓ - 1, by omega⟩ : Fin (m + 1)) ∉
      (prefixPermMid π g ℓ hn S x).gGapLevelExcedanceLetterPos g ℓ := by
  rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, prefixPermMid_apply_level hℓ hS hxS,
    Fin.val_castSucc]
  have := (hS _ (Finset.max'_mem S ⟨x, hxS⟩)).2; dsimp; omega

/-- Position `x.castSucc` is a `(g, g + ℓ)`-excedance place of `prefixPermMid`. -/
theorem mem_gapLevelExcp_prefixPermMid_self (hℓ : 1 ≤ ℓ)
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) (hxS : x ∈ S) :
    x.castSucc ∈ (prefixPermMid π g ℓ hn S x).gGapLevelExcedanceLetterPos g (g + ℓ) := by
  rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, prefixPermMid_apply_self hℓ hS hxS]
  have hmin := add_le_minAddLevelLetter_val_succ π hn
  have hxlt := (hS x hxS).1; dsimp; omega

/-- Right of `ℓ - 1`, `(g, ℓ)`-excedance places of `prefixPermMid` correspond via `Fin.succ` to
`(g, ℓ)`-excedance places of `π`. -/
theorem mem_gapLevelExcp_prefixPermMid_succ_iff (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hS_lt : ∀ j ∈ S, j.val + 1 < ℓ) {i : Fin m} (hi_ge : ℓ - 1 ≤ i.val) :
    i.succ ∈ (prefixPermMid π g ℓ hn S x).gGapLevelExcedanceLetterPos g ℓ ↔
      i ∈ π.gGapLevelExcedanceLetterPos g ℓ := by
  rw [mem_gapLevelExcp_level_of_ge hg hℓ le_rfl (by omega) _ (by rw [Fin.val_succ]; omega),
    mem_gapLevelExcp_level_of_ge hg hℓ le_rfl (by omega) π hi_ge,
    Perm.mem_gGapLevelExcedanceLetterPos_iff, prefixPermMid_apply_succ_of_ge hS_lt hi_ge]
  have hiff := mem_excp_add_shiftAddLevelVal_iff π g ℓ i
  simp only [Fin.val_succ]; constructor
  · intro ⟨h1, h2⟩; exact hiff.mp ⟨by omega, h2⟩
  · intro hiE
    have hvE : π i ∈ π.gGapLevelExcl g (g + ℓ) :=
      (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hiE, rfl⟩
    have hgt : (π i).val < (shiftAddLevelVal π g ℓ i).val := by
      rw [shiftAddLevelVal_def]; exact castSucc_lt_shiftAddLevelCycle_of_mem π g ℓ hvE
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE
    exact ⟨by omega, by omega⟩

/-- Exact description of `(prefixPermMid π g ℓ hn S x).gGapLevelExcedanceLetterPos g (g + ℓ)`. -/
theorem mem_gapLevelExcp_add_prefixPermMid_iff (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) (hxS : x ∈ S)
    (j : Fin (m + 1)) :
    j ∈ (prefixPermMid π g ℓ hn S x).gGapLevelExcedanceLetterPos g (g + ℓ) ↔
      j = x.castSucc ∨
        ∃ i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ),
          (⟨ℓ - 1, by omega⟩ : Fin (m + 1)).succAbove i = j := by
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  rcases eq_or_ne j ℓ₀ with rfl | hjℓ
  · constructor
    · intro hm
      have hnot := not_mem_gapLevelExcp_prefixPermMid_level (hn := hn) (S := S) hℓ hS hxS
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hm hnot
      dsimp [ℓ₀] at hm
      exact absurd (show (⟨ℓ - 1, by omega⟩ : Fin (m + 1)).val + g ≤ _ ∧ _ from
        ⟨hm.1, by omega⟩) hnot
    · rintro (heq | ⟨i, _, hi_eq⟩)
      · have := (hS x hxS).1; have hv := congrArg Fin.val heq; dsimp [ℓ₀] at hv; omega
      · exact absurd hi_eq (ℓ₀.succAbove_ne i)
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjℓ
    rcases lt_or_ge i.castSucc ℓ₀ with hilt | hile
    · rw [Fin.succAbove_of_castSucc_lt ℓ₀ i hilt]
      have hilt' : i.val + 1 < ℓ := by
        have : i.val < ℓ₀.val := hilt; dsimp [ℓ₀] at this; omega
      have h_inj : ∀ k ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ),
          ℓ₀.succAbove k = i.castSucc → k = i :=
        fun k _ hk ↦ ℓ₀.succAbove_right_injective
          (hk.trans (Fin.succAbove_of_castSucc_lt ℓ₀ i hilt).symm)
      by_cases hiS : i ∈ S
      · have hi_not : i ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ) := by
          rw [Perm.mem_gGapLevelExcedanceLetterPos_iff]; have := (hS i hiS).2; omega
        rcases lt_trichotomy i x with hix | rfl | hxi
        · rw [Perm.mem_gGapLevelExcedanceLetterPos_iff,
            prefixPermMid_apply_castSucc_of_lt_notMem hilt' fun h ↦ not_le_of_gt hix h.2,
            shiftAddLevelVal_eq_castSucc_of_mem hS hiS, Fin.val_castSucc, Fin.val_castSucc]
          have := (hS i hiS).2
          refine ⟨fun h ↦ by omega, ?_⟩
          rintro (heq | ⟨k, hk, hkeq⟩)
          · exact absurd (Fin.castSucc_inj.mp heq) hix.ne
          · exact absurd (h_inj k hk hkeq ▸ hk) hi_not
        · simp [mem_gapLevelExcp_prefixPermMid_self hℓ hS hxS]
        · rw [Perm.mem_gGapLevelExcedanceLetterPos_iff,
            prefixPermMid_apply_of_mem_gt hℓ hS hxS hiS hxi, Fin.val_castSucc]
          set W := S.filter fun j ↦ j < i
          have hW_ne : W.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxS, hxi⟩⟩
          have hprev_lt := (hS _ (Finset.mem_filter.mp (Finset.max'_mem W hW_ne)).1).2
          dsimp only [W] at hprev_lt
          refine ⟨fun h ↦ by dsimp at h; omega, ?_⟩
          rintro (heq | ⟨k, hk, hkeq⟩)
          · exact absurd (Fin.castSucc_inj.mp heq) hxi.ne'
          · exact absurd (h_inj k hk hkeq ▸ hk) hi_not
      · have hiff :
            i.castSucc ∈ (prefixPermMid π g ℓ hn S x).gGapLevelExcedanceLetterPos g (g + ℓ) ↔
              i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) := by
          rw [Perm.mem_gGapLevelExcedanceLetterPos_iff,
            prefixPermMid_apply_castSucc_of_lt_notMem hilt' fun h ↦ hiS h.1, Fin.val_castSucc]
          exact mem_excp_add_shiftAddLevelVal_iff π g ℓ i
        rw [hiff]
        refine ⟨fun hiE ↦ Or.inr ⟨i, hiE, Fin.succAbove_of_castSucc_lt ℓ₀ i hilt⟩, ?_⟩
        rintro (heq | ⟨k, hk, hkeq⟩)
        · exact absurd heq (fun h ↦ hiS (Fin.castSucc_inj.mp h ▸ hxS))
        · exact h_inj k hk hkeq ▸ hk
    · rw [Fin.succAbove_of_le_castSucc ℓ₀ i hile]
      have hi_ge : ℓ - 1 ≤ i.val := hile
      have hne_x : i.succ ≠ x.castSucc := fun h ↦ by
        have := (hS x hxS).1; have hv := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
      have hiff : i.succ ∈ (prefixPermMid π g ℓ hn S x).gGapLevelExcedanceLetterPos g (g + ℓ) ↔
          i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) := by
        rw [← mem_gapLevelExcp_level_of_ge hg hℓ le_rfl (by omega) _
            (by rw [Fin.val_succ]; omega),
          ← mem_gapLevelExcp_level_of_ge hg hℓ le_rfl (by omega) π hi_ge]
        exact mem_gapLevelExcp_prefixPermMid_succ_iff hg hℓ (fun j hj ↦ (hS j hj).1) hi_ge
      rw [hiff]
      refine ⟨fun hiE ↦ Or.inr ⟨i, hiE, Fin.succAbove_of_le_castSucc ℓ₀ i hile⟩, ?_⟩
      rintro (heq | ⟨k, hk, hkeq⟩)
      · exact absurd heq hne_x
      · exact (ℓ₀.succAbove_right_injective
          (hkeq.trans (Fin.succAbove_of_le_castSucc ℓ₀ i hile).symm)) ▸ hk

/-- Fact $5'$-style characterization of the `(g, g + ℓ)`-excedance letters of `prefixPermMid`. -/
theorem gapLevelExcl_add_prefixPermMid (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) (hxS : x ∈ S) :
    (prefixPermMid π g ℓ hn S x).gGapLevelExcl g (g + ℓ) =
      insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb) := by
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  let T := insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb)
  have hpre : ((prefixPermMid π g ℓ hn S x).gGapLevelExcedanceLetterPos g (g + ℓ)).image
      (prefixPermMid π g ℓ hn S x) = T.image (shiftAddLevelCycle π g ℓ) := by
    ext w; simp only [Finset.mem_image, mem_gapLevelExcp_add_prefixPermMid_iff hg hℓ hS hxS]
    constructor
    · rintro ⟨j, rfl | ⟨i, hiE, rfl⟩, rfl⟩
      · exact ⟨Fin.last m, Finset.mem_insert_self _ _, by
          rw [prefixPermMid_apply_self hℓ hS hxS, minAddLevelLetter_def]⟩
      · have hi_not : ¬ (i ∈ S ∧ x ≤ i) := fun ⟨hiS, _⟩ ↦ by
          rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE; have := (hS i hiS).2; omega
        refine ⟨(π i).castSucc, Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨π i, (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hiE, rfl⟩, rfl⟩), ?_⟩
        rw [prefixPermMid_apply_succAbove_of_not_cycle (fun j hj ↦ (hS j hj).1) hi_not,
          shiftAddLevelVal_def]
    · rintro ⟨u, huT, rfl⟩
      rcases Finset.mem_insert.mp huT with rfl | huM
      · exact ⟨x.castSucc, Or.inl rfl, by
          rw [prefixPermMid_apply_self hℓ hS hxS, minAddLevelLetter_def]⟩
      · obtain ⟨v, hvE, rfl⟩ := Finset.mem_map.mp huM
        obtain ⟨i, hiE, rfl⟩ := (Perm.mem_gGapLevelExcl_iff _ _ _ _).mp hvE
        have hi_not : ¬ (i ∈ S ∧ x ≤ i) := fun ⟨hiS, _⟩ ↦ by
          rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE; have := (hS i hiS).2; omega
        exact ⟨ℓ₀.succAbove i, Or.inr ⟨i, hiE, rfl⟩, by
          rw [prefixPermMid_apply_succAbove_of_not_cycle (fun j hj ↦ (hS j hj).1) hi_not,
            shiftAddLevelVal_def, Fin.castSuccEmb_apply]⟩
  rw [Perm.gGapLevelExcl_def, hpre, shiftAddLevelCycle_image_excl_add]

/-- Characterization of `(prefixPermMid π g ℓ hn S x).gGapLevelExcedanceLetterPos g L` for
`ℓ ≤ L ≤ g + ℓ` when `S` matches the prefix non-excedance indices at level `L`. -/
theorem gapLevelExcp_prefixPermMid_eq_of_level (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) (hxS : x ∈ S)
    {L : ℕ} (hL₁ : ℓ ≤ L) (hL₂ : L ≤ g + ℓ)
    (hSL : ∀ i : Fin m, i.val + 1 < ℓ → (i ∈ S ↔ i ∉ π.gGapLevelExcedanceLetterPos g L)) :
    (prefixPermMid π g ℓ hn S x).gGapLevelExcedanceLetterPos g L =
      insert x.castSucc
        ((π.gGapLevelExcedanceLetterPos g L).map
          (⟨ℓ - 1, by omega⟩ : Fin (m + 1)).succAboveEmb) := by
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  ext j; simp only [Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply]
  rcases eq_or_ne j ℓ₀ with rfl | hjℓ
  · constructor
    · intro hm
      have hnot := not_mem_gapLevelExcp_prefixPermMid_level (hn := hn) (S := S) hℓ hS hxS
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hm hnot
      dsimp [ℓ₀] at hm
      exact absurd (show (⟨ℓ - 1, by omega⟩ : Fin (m + 1)).val + g ≤ _ ∧ _ from
        ⟨hm.1, by omega⟩) hnot
    · rintro (heq | ⟨i, _, hi_eq⟩)
      · have := (hS x hxS).1; have hv := congrArg Fin.val heq; dsimp [ℓ₀] at hv; omega
      · exact absurd hi_eq (ℓ₀.succAbove_ne i)
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjℓ
    rcases lt_or_ge i.castSucc ℓ₀ with hilt | hile
    · rw [Fin.succAbove_of_castSucc_lt ℓ₀ i hilt]
      have hilt' : i.val + 1 < ℓ := by
        have : i.val < ℓ₀.val := hilt; dsimp [ℓ₀] at this; omega
      have h_inj : ∀ k ∈ π.gGapLevelExcedanceLetterPos g L, ℓ₀.succAbove k = i.castSucc → k = i :=
        fun k _ hk ↦
          ℓ₀.succAbove_right_injective (hk.trans (Fin.succAbove_of_castSucc_lt ℓ₀ i hilt).symm)
      by_cases hiS : i ∈ S
      · have hi_notL : i ∉ π.gGapLevelExcedanceLetterPos g L := (hSL i hilt').mp hiS
        rcases lt_trichotomy i x with hix | rfl | hxi
        · rw [Perm.mem_gGapLevelExcedanceLetterPos_iff,
            prefixPermMid_apply_castSucc_of_lt_notMem hilt' fun h ↦ not_le_of_gt hix h.2,
            shiftAddLevelVal_eq_castSucc_of_mem hS hiS]
          refine ⟨fun h ↦
            absurd ((Perm.mem_gGapLevelExcedanceLetterPos_iff π g L i).mpr h) hi_notL, ?_⟩
          rintro (heq | ⟨k, hk, hkeq⟩)
          · exact absurd (Fin.castSucc_inj.mp heq) hix.ne
          · exact absurd (h_inj k hk hkeq ▸ hk) hi_notL
        · have hx_in : i.castSucc ∈
              (prefixPermMid π g ℓ hn S i).gGapLevelExcedanceLetterPos g L := by
            have := mem_gapLevelExcp_prefixPermMid_self (hn := hn) hℓ hS hxS
            rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at this ⊢; omega
          simp [hx_in]
        · rw [Perm.mem_gGapLevelExcedanceLetterPos_iff,
            prefixPermMid_apply_of_mem_gt hℓ hS hxS hiS hxi]
          simp only [Fin.val_castSucc]
          set W := S.filter fun w ↦ w < i
          have hW_ne : W.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxS, hxi⟩⟩
          have hprev_mem : W.max' hW_ne ∈ S := (Finset.mem_filter.mp (Finset.max'_mem W hW_ne)).1
          have hprev_lt : W.max' hW_ne < i := (Finset.mem_filter.mp (Finset.max'_mem W hW_ne)).2
          have hprev_notL : W.max' hW_ne ∉ π.gGapLevelExcedanceLetterPos g L :=
            (hSL _ (hS _ hprev_mem).1).mp hprev_mem
          rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hprev_notL
          dsimp only [W] at hprev_lt hprev_notL
          refine ⟨fun ⟨h1, h2⟩ ↦ absurd ⟨by
              have : ((S.filter fun w ↦ w < i).max' hW_ne).val < i.val := hprev_lt
              have heq_w : (S.filter fun j ↦ j < i).max' ⟨x, Finset.mem_filter.mpr ⟨hxS, hxi⟩⟩ =
                  (S.filter fun w ↦ w < i).max' hW_ne := rfl
              rw [heq_w] at h1
              omega, h2⟩ hprev_notL, ?_⟩
          rintro (heq | ⟨k, hk, hkeq⟩)
          · exact absurd (Fin.castSucc_inj.mp heq) hxi.ne'
          · exact absurd (h_inj k hk hkeq ▸ hk) hi_notL
      · have hi_inL : i ∈ π.gGapLevelExcedanceLetterPos g L := by
          by_contra hnot; exact hiS ((hSL i hilt').mpr hnot)
        have h_in_θ : i.castSucc ∈
            (prefixPermMid π g ℓ hn S x).gGapLevelExcedanceLetterPos g L := by
          rw [Perm.mem_gGapLevelExcedanceLetterPos_iff,
            prefixPermMid_apply_castSucc_of_lt_notMem hilt' fun h ↦ hiS h.1, Fin.val_castSucc]
          by_cases hi_add : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)
          · have := (mem_excp_add_shiftAddLevelVal_iff π g ℓ i).mpr hi_add; omega
          · rw [shiftAddLevelVal_of_not_excp π g ℓ hi_add, Fin.val_castSucc]
            simpa [Fin.val_castSucc] using
              (Perm.mem_gGapLevelExcedanceLetterPos_iff π g L i).mp hi_inL
        simp only [h_in_θ, true_iff]
        exact Or.inr ⟨i, hi_inL, Fin.succAbove_of_castSucc_lt ℓ₀ i hilt⟩
    · rw [Fin.succAbove_of_le_castSucc ℓ₀ i hile]
      have hi_ge : ℓ - 1 ≤ i.val := hile
      have hne_x : i.succ ≠ x.castSucc := fun h ↦ by
        have := (hS x hxS).1; have hv := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
      have hiff : i.succ ∈ (prefixPermMid π g ℓ hn S x).gGapLevelExcedanceLetterPos g L ↔
          i ∈ π.gGapLevelExcedanceLetterPos g L := by
        rw [mem_gapLevelExcp_level_of_ge hg hℓ hL₁ hL₂ _ (by rw [Fin.val_succ]; omega),
          mem_gapLevelExcp_level_of_ge hg hℓ hL₁ hL₂ π hi_ge,
          ← mem_gapLevelExcp_level_of_ge hg hℓ le_rfl (by omega) _
            (by rw [Fin.val_succ]; omega),
          ← mem_gapLevelExcp_level_of_ge hg hℓ le_rfl (by omega) π hi_ge]
        exact mem_gapLevelExcp_prefixPermMid_succ_iff hg hℓ (fun j hj ↦ (hS j hj).1) hi_ge
      rw [hiff]
      refine ⟨fun hiE ↦ Or.inr ⟨i, hiE, Fin.succAbove_of_le_castSucc ℓ₀ i hile⟩, ?_⟩
      rintro (heq | ⟨k, hk, hkeq⟩)
      · exact absurd heq hne_x
      · exact (ℓ₀.succAbove_right_injective
          (hkeq.trans (Fin.succAbove_of_le_castSucc ℓ₀ i hile).symm)) ▸ hk

end MidEval

end PrefixPermMid

/-! ### Section 3: Unified Step 1+2+3 Permutation `betaGen` and Codomain Properties -/

section BetaGen

variable {m : ℕ}

/-- The unified Step 1+2+3 permutation $\tau$ parameterized by `(S, x)`. -/
noncomputable def betaGen (π : Perm (Fin m)) (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1)
    (S : Finset (Fin m)) (x : Fin m) : Perm (Fin (m + 1)) :=
  rotDownPerm (prefixPermMid π g ℓ hn S x) g ℓ * prefixPermMid π g ℓ hn S x

theorem betaGen_def (π : Perm (Fin m)) (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1)
    (S : Finset (Fin m)) (x : Fin m) :
    betaGen π g ℓ hn S x =
      rotDownPerm (prefixPermMid π g ℓ hn S x) g ℓ * prefixPermMid π g ℓ hn S x := by rfl

section BetaGenProps

variable {π : Perm (Fin m)} {g ℓ : ℕ} {hn : g + ℓ ≤ m + 1} {S : Finset (Fin m)} {x : Fin m}

/-- Nonemptiness of `leftAddExcl (prefixPermMid π g ℓ hn S x) g ℓ`. -/
theorem leftAddExcl_prefixPermMid_nonempty (hℓ : 1 ≤ ℓ)
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) (hxS : x ∈ S) :
    (leftAddExcl (prefixPermMid π g ℓ hn S x) g ℓ).Nonempty :=
  ⟨prefixPermMid π g ℓ hn S x x.castSucc,
    (mem_leftAddExcl_iff _ g ℓ _).mpr ⟨x.castSucc, ⟨by simpa using (hS x hxS).1,
      mem_gapLevelExcp_prefixPermMid_self hℓ hS hxS⟩, rfl⟩⟩

/-- `prefixPermMid` maps `x.castSucc` to the minimum of `leftAddExcl (prefixPermMid ...) g ℓ`. -/
theorem prefixPermMid_apply_self_eq_min' (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) (hxS : x ∈ S) :
    prefixPermMid π g ℓ hn S x x.castSucc =
      (leftAddExcl (prefixPermMid π g ℓ hn S x) g ℓ).min'
        (leftAddExcl_prefixPermMid_nonempty hℓ hS hxS) := by
  let θ := prefixPermMid π g ℓ hn S x
  apply le_antisymm
  · refine Finset.le_min' _ _ _ fun v hv ↦ ?_
    obtain ⟨j, ⟨_, hjE⟩, rfl⟩ := (mem_leftAddExcl_iff θ g ℓ v).mp hv
    have hv_excl : θ j ∈ θ.gGapLevelExcl g (g + ℓ) :=
      (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨j, hjE, rfl⟩
    rw [gapLevelExcl_add_prefixPermMid hg hℓ hS hxS, Finset.mem_insert, Finset.mem_map] at hv_excl
    rw [prefixPermMid_apply_self hℓ hS hxS]
    rcases hv_excl with hv_last | ⟨w, hwE, hv_cast⟩
    · rw [hv_last]; exact Fin.le_last _
    · rw [Fin.castSuccEmb_apply] at hv_cast
      rw [← hv_cast, minAddLevelLetter_eq_min' π ⟨w, hwE⟩, Fin.castSucc_le_castSucc_iff]
      exact Finset.min'_le _ _ hwE
  · exact Finset.min'_le _ _ ((mem_leftAddExcl_iff θ g ℓ _).mpr
      ⟨x.castSucc, ⟨by simpa using (hS x hxS).1,
        mem_gapLevelExcp_prefixPermMid_self hℓ hS hxS⟩, rfl⟩)

/-- `betaGen` agrees with `prefixPermMid` outside left `(g, g + ℓ)`-excedance places. -/
theorem betaGen_apply_of_not_left_excp (j : Fin (m + 1))
    (hj : ¬ (j.val + 1 < ℓ ∧
      j ∈ (prefixPermMid π g ℓ hn S x).gGapLevelExcedanceLetterPos g (g + ℓ))) :
    betaGen π g ℓ hn S x j = prefixPermMid π g ℓ hn S x j := by
  rw [betaGen_def, Perm.mul_apply]
  refine rotDownPerm_apply_of_notMem _ g ℓ fun hm ↦ ?_
  obtain ⟨i, ⟨hi1, hi2⟩, hieq⟩ := (mem_leftAddExcl_iff _ g ℓ _).mp hm
  have := (prefixPermMid π g ℓ hn S x).injective hieq; subst this; exact hj ⟨hi1, hi2⟩

/-- `betaGen` agrees with `prefixPermMid` at all positions `ℓ - 1 ≤ j.val`. -/
theorem betaGen_apply_of_ge {j : Fin (m + 1)} (hj : ℓ - 1 ≤ j.val) :
    betaGen π g ℓ hn S x j = prefixPermMid π g ℓ hn S x j :=
  betaGen_apply_of_not_left_excp j fun ⟨h, _⟩ ↦ by omega

/-- `betaGen` maps `x.castSucc` to the maximum of `leftAddExcl (prefixPermMid ...) g ℓ`. -/
theorem betaGen_apply_self (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) (hxS : x ∈ S) :
    betaGen π g ℓ hn S x x.castSucc =
      (leftAddExcl (prefixPermMid π g ℓ hn S x) g ℓ).max'
        (leftAddExcl_prefixPermMid_nonempty hℓ hS hxS) := by
  rw [betaGen_def, Perm.mul_apply, prefixPermMid_apply_self_eq_min' hg hℓ hS hxS]
  exact rotDownPerm_apply_min' _ g ℓ _

/-- `betaGen` and `prefixPermMid` have identical `(g, g + ℓ)`-excedance places. -/
theorem betaGen_gapLevelExcp_add :
    (betaGen π g ℓ hn S x).gGapLevelExcedanceLetterPos g (g + ℓ) =
      (prefixPermMid π g ℓ hn S x).gGapLevelExcedanceLetterPos g (g + ℓ) := by
  rw [betaGen_def]; exact gapLevelExcp_rotDownPerm_mul _ (Nat.le_add_left ℓ g) le_rfl

/-- `betaGen` and `prefixPermMid` have identical `(g, g + ℓ)`-excedance letters. -/
theorem betaGen_gapLevelExcl_add :
    (betaGen π g ℓ hn S x).gGapLevelExcl g (g + ℓ) =
      (prefixPermMid π g ℓ hn S x).gGapLevelExcl g (g + ℓ) := by
  let θ := prefixPermMid π g ℓ hn S x
  ext v; simp only [Perm.mem_gGapLevelExcl_iff, betaGen_gapLevelExcp_add]
  constructor
  · rintro ⟨j, hjE, rfl⟩
    by_cases hjℓ : j.val + 1 < ℓ
    · have hv : betaGen π g ℓ hn S x j ∈ leftAddExcl θ g ℓ := by
        rw [betaGen_def, Perm.mul_apply]
        exact rotDownPerm_apply_mem θ g ℓ ((mem_leftAddExcl_iff θ g ℓ _).mpr ⟨j, ⟨hjℓ, hjE⟩, rfl⟩)
      obtain ⟨k, ⟨_, hkE⟩, hkeq⟩ := (mem_leftAddExcl_iff θ g ℓ _).mp hv
      exact ⟨k, hkE, hkeq⟩
    · exact ⟨j, hjE, (betaGen_apply_of_not_left_excp j fun ⟨h, _⟩ ↦ hjℓ h).symm⟩
  · rintro ⟨j, hjE, rfl⟩
    by_cases hjℓ : j.val + 1 < ℓ
    · have hv_mem : θ j ∈ leftAddExcl θ g ℓ :=
        (mem_leftAddExcl_iff θ g ℓ _).mpr ⟨j, ⟨hjℓ, hjE⟩, rfl⟩
      rw [← rotDownPerm_image_leftAddExcl θ g ℓ, Finset.mem_image] at hv_mem
      obtain ⟨u, hu, hueq⟩ := hv_mem
      obtain ⟨k, ⟨_, hkE⟩, hkeq⟩ := (mem_leftAddExcl_iff θ g ℓ u).mp hu
      exact ⟨k, hkE, by rw [betaGen_def, Perm.mul_apply, hkeq, hueq]⟩
    · exact ⟨j, hjE, betaGen_apply_of_not_left_excp j fun ⟨h, _⟩ ↦ hjℓ h⟩

/-- `leftAddExcl` is invariant under passing from `prefixPermMid` to `betaGen`. -/
theorem leftAddExcl_betaGen :
    leftAddExcl (betaGen π g ℓ hn S x) g ℓ = leftAddExcl (prefixPermMid π g ℓ hn S x) g ℓ := by
  let θ := prefixPermMid π g ℓ hn S x
  ext v; simp only [mem_leftAddExcl_iff, betaGen_gapLevelExcp_add]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [betaGen_def, Perm.mul_apply]
    exact (mem_leftAddExcl_iff θ g ℓ _).mp
      (rotDownPerm_apply_mem θ g ℓ ((mem_leftAddExcl_iff θ g ℓ _).mpr ⟨i, hi, rfl⟩))
  · rintro ⟨i, hi, hieq⟩
    have hv_mem : v ∈ leftAddExcl θ g ℓ := (mem_leftAddExcl_iff θ g ℓ _).mpr ⟨i, hi, hieq⟩
    rw [← rotDownPerm_image_leftAddExcl θ g ℓ, Finset.mem_image] at hv_mem
    obtain ⟨u, hu, hueq⟩ := hv_mem
    obtain ⟨k, hk, hkeq⟩ := (mem_leftAddExcl_iff θ g ℓ u).mp hu
    exact ⟨k, hk, by rw [betaGen_def, Perm.mul_apply, hkeq, hueq]⟩

/-- `rotDownPerm` is identical for `betaGen` and `prefixPermMid`. -/
theorem rotDownPerm_betaGen :
    rotDownPerm (betaGen π g ℓ hn S x) g ℓ = rotDownPerm (prefixPermMid π g ℓ hn S x) g ℓ := by
  rw [rotDownPerm_def, rotDownPerm_def, rotDownList_def, rotDownList_def, leftAddExcl_betaGen]

/-- The largest left `(g, ℓ)`-excedance letter of `betaGen` sits at `x.castSucc`. -/
theorem maxLeftExcpPos_betaGen (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) (hxS : x ∈ S)
    (hne : (leftExcpSet g ℓ (betaGen π g ℓ hn S x)).Nonempty) :
    maxLeftExcpPos g ℓ (betaGen π g ℓ hn S x) hne = x.castSucc := by
  let θ := prefixPermMid π g ℓ hn S x
  let τ := betaGen π g ℓ hn S x
  have hne_add := leftAddExcl_prefixPermMid_nonempty (hn := hn) hℓ hS hxS
  have hx_mem : x.castSucc ∈ leftExcpSet g ℓ τ := by
    rw [mem_leftExcpSet_iff]
    have hxE : x.castSucc ∈ τ.gGapLevelExcedanceLetterPos g (g + ℓ) := by
      rw [betaGen_gapLevelExcp_add]; exact mem_gapLevelExcp_prefixPermMid_self hℓ hS hxS
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hxE ⊢
    exact ⟨⟨hxE.1, by omega⟩, by simpa using (hS x hxS).1⟩
  have hle : ∀ i ∈ leftExcpSet g ℓ τ, τ i ≤ τ x.castSucc := fun i hi ↦ by
    rw [mem_leftExcpSet_iff] at hi
    by_cases hgl : g + ℓ ≤ (τ i).val + 1
    · have hiE : i ∈ τ.gGapLevelExcedanceLetterPos g (g + ℓ) := by
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hi ⊢; exact ⟨hi.1.1, hgl⟩
      have hmem : τ i ∈ leftAddExcl θ g ℓ := by
        rw [← leftAddExcl_betaGen (hn := hn)]
        exact (mem_leftAddExcl_iff τ g ℓ _).mpr ⟨i, ⟨hi.2, hiE⟩, rfl⟩
      rw [betaGen_apply_self hg hℓ hS hxS]
      exact Finset.le_max' _ _ hmem
    · have hmin := add_le_minAddLevelLetter_val_succ π hn
      have hle_min : (leftAddExcl θ g ℓ).min' hne_add ≤ (leftAddExcl θ g ℓ).max' hne_add :=
        Finset.min'_le _ _ (Finset.max'_mem _ hne_add)
      rw [← prefixPermMid_apply_self_eq_min' hg hℓ hS hxS,
        prefixPermMid_apply_self hℓ hS hxS] at hle_min
      have hle_val : (minAddLevelLetter π g ℓ).val ≤
          ((leftAddExcl (prefixPermMid π g ℓ hn S x) g ℓ).max' hne_add).val :=
        Fin.le_def.mp hle_min
      rw [betaGen_apply_self hg hℓ hS hxS]
      exact Fin.le_def.mpr (by omega)
  have hmax_eq : ((leftExcpSet g ℓ τ).image τ).max' (hne.image τ) = τ x.castSucc :=
    le_antisymm (Finset.max'_le _ _ _ fun v hv ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv; exact hle i hi)
      (Finset.le_max' _ _ (Finset.mem_image_of_mem τ hx_mem))
  rw [maxLeftExcpPos_def, hmax_eq, Equiv.symm_apply_apply]

/-- `betaGen` preserves `gGapLevelExcedanceCount g ℓ`. -/
theorem betaGen_gapLevelExc (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) (hxS : x ∈ S) :
    (betaGen π g ℓ hn S x).gGapLevelExcedanceCount g ℓ = π.gGapLevelExcedanceCount g ℓ := by
  let θ := prefixPermMid π g ℓ hn S x
  let τ := betaGen π g ℓ hn S x
  have hℓ_lt : ℓ - 1 < m + 1 := by omega
  have hgt_mem : ∀ j : Fin (m + 1), j.val + g ≤ (τ j).val → ℓ ≤ j.val + 1 →
      ℓ - 1 < j.val := fun j hgap hlev ↦ by
    refine lt_of_le_of_ne (by omega) fun heq ↦ ?_
    have hj_eq : j = ⟨ℓ - 1, hℓ_lt⟩ := Fin.ext heq.symm
    have hnot := not_mem_gapLevelExcp_prefixPermMid_level (hn := hn) (S := S) hℓ hS hxS
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hnot
    have h1 : τ ⟨ℓ - 1, hℓ_lt⟩ = θ ⟨ℓ - 1, hℓ_lt⟩ := betaGen_apply_of_ge (by dsimp; omega)
    rw [hj_eq] at hgap hlev
    rw [h1] at hgap
    dsimp [θ] at hgap
    dsimp at hgap hlev
    exact hnot ⟨hgap, by omega⟩
  rw [Perm.gGapLevelExcedanceCount_def, Perm.gGapLevelExcedanceCount_def]
  refine Finset.card_bij (fun j hj ↦ ⟨j.val - 1, by
      have := ((Perm.mem_gGapLevelExcedanceSet_iff _ _ _ _).mp hj).2; omega⟩)
    (fun j hj ↦ by
      obtain ⟨hgap, hlev⟩ := (Perm.mem_gGapLevelExcedanceSet_iff _ _ _ _).mp hj
      have hgt := hgt_mem j hgap hlev
      let i : Fin m := ⟨j.val - 1, by omega⟩
      have hisucc : i.succ = j := Fin.ext (by dsimp [i]; omega)
      have hjE : j ∈ θ.gGapLevelExcedanceLetterPos g ℓ := by
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff,
          ← betaGen_apply_of_ge (π := π) (g := g) (ℓ := ℓ) (hn := hn) (S := S) (x := x)
            (by omega)]
        exact ⟨hgap, by omega⟩
      have hiE := (mem_gapLevelExcp_prefixPermMid_succ_iff hg hℓ
        (fun j hj ↦ (hS j hj).1) (by dsimp [i]; omega)).mp (hisucc ▸ hjE)
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE
      exact (Perm.mem_gGapLevelExcedanceSet_iff _ _ _ _).mpr ⟨hiE.1, by dsimp [i]; omega⟩)
    (fun a ha b hb h ↦ by
      obtain ⟨hga, hla⟩ := (Perm.mem_gGapLevelExcedanceSet_iff _ _ _ _).mp ha
      obtain ⟨hgb, hlb⟩ := (Perm.mem_gGapLevelExcedanceSet_iff _ _ _ _).mp hb
      have h1 := hgt_mem a hga hla; have h2 := hgt_mem b hgb hlb
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
    (fun i hi ↦ by
      obtain ⟨hgap, hlev⟩ := (Perm.mem_gGapLevelExcedanceSet_iff _ _ _ _).mp hi
      have hiE : i ∈ π.gGapLevelExcedanceLetterPos g ℓ :=
        (Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ i).mpr ⟨hgap, by omega⟩
      have hjE := (mem_gapLevelExcp_prefixPermMid_succ_iff (hn := hn) hg hℓ (S := S) (x := x)
        (fun j hj ↦ (hS j hj).1) (by omega)).mpr hiE
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hjE
      have h_mem : i.succ ∈ (betaGen π g ℓ hn S x).gGapLevelExcedanceSet g ℓ := by
        refine (Perm.mem_gGapLevelExcedanceSet_iff _ _ _ _).mpr
          ⟨?_, by rw [Fin.val_succ]; omega⟩
        rw [betaGen_apply_of_ge (by rw [Fin.val_succ]; omega)]
        exact hjE.1
      refine ⟨i.succ, h_mem, Fin.ext (by simp)⟩)

/-- `betaGen π g ℓ hn S x` lies in `InPermSet g ℓ`. -/
theorem betaGen_inPermSet (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) (hxS : x ∈ S) :
    InPermSet g ℓ (betaGen π g ℓ hn S x) := by
  let θ := prefixPermMid π g ℓ hn S x
  let τ := betaGen π g ℓ hn S x
  have hℓ_lt : ℓ - 1 < m + 1 := by omega
  rw [inPermSet_iff]
  intro z hz hgf
  have hτz : τ z = θ z := betaGen_apply_of_ge hz
  have hne_level : g + ℓ ≤ (τ z).val + 1 → ℓ - 1 < z.val := fun hgl ↦
    lt_of_le_of_ne hz fun heq ↦ by
      have hzeq : z = ⟨ℓ - 1, hℓ_lt⟩ := Fin.ext heq.symm
      rw [hzeq] at hgl
      have hτ_lev : τ ⟨ℓ - 1, hℓ_lt⟩ = θ ⟨ℓ - 1, hℓ_lt⟩ := betaGen_apply_of_ge (by dsimp; omega)
      rw [hτ_lev, prefixPermMid_apply_level hℓ hS hxS, Fin.val_castSucc] at hgl
      have := (hS _ (Finset.max'_mem S ⟨x, hxS⟩)).2; omega
  have hExcl : τ.gGapLevelExcl g (g + ℓ) =
      insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb) := by
    rw [betaGen_gapLevelExcl_add, gapLevelExcl_add_prefixPermMid hg hℓ hS hxS]
  rw [Perm.isGapLevelGrandeFixedAt_iff] at hgf
  rcases hgf with ⟨hlast, hge⟩ | ⟨heq, hlev⟩ | ⟨hzE, hfor⟩
  · have hlast_v : (τ z).val = m := by dsimp [τ]; omega
    have hz_gt := hne_level (by omega)
    let i : Fin m := ⟨z.val - 1, by omega⟩
    have hisucc : i.succ = z := Fin.ext (by dsimp [i]; omega)
    have hlast_mem : τ i.succ = Fin.last m := Fin.ext (by rw [hisucc]; simpa using hlast_v)
    rw [betaGen_apply_of_ge (by rw [Fin.val_succ]; dsimp [i]; omega)] at hlast_mem
    rw [prefixPermMid_apply_succ_of_ge (fun j hj ↦ (hS j hj).1) (by dsimp [i]; omega)]
      at hlast_mem
    by_cases hiE : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)
    · rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE; have := (π i).isLt
      have hz_val : z.val = i.val + 1 := by dsimp [i]; omega
      omega
    · rw [shiftAddLevelVal_of_not_excp π g ℓ hiE] at hlast_mem
      exact Fin.castSucc_ne_last (π i) hlast_mem
  · have hz_gt := hne_level hlev
    let i : Fin m := ⟨z.val - 1, by omega⟩
    have hisucc : i.succ = z := Fin.ext (by dsimp [i]; omega)
    rw [← hisucc] at heq hlev
    rw [betaGen_apply_of_ge (by rw [Fin.val_succ]; dsimp [i]; omega)] at heq hlev
    rw [prefixPermMid_apply_succ_of_ge (fun j hj ↦ (hS j hj).1) (by dsimp [i]; omega)] at heq hlev
    simp only [Fin.val_succ] at heq
    by_cases hiE : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)
    · have hvE : π i ∈ π.gGapLevelExcl g (g + ℓ) :=
        (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hiE, rfl⟩
      have hgt : (π i).val < (shiftAddLevelVal π g ℓ i).val := by
        rw [shiftAddLevelVal_def]; exact castSucc_lt_shiftAddLevelCycle_of_mem π g ℓ hvE
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE
      omega
    · rw [shiftAddLevelVal_of_not_excp π g ℓ hiE, Fin.val_castSucc] at heq hlev
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE
      omega
  · have hz_gt :=
      hne_level ((Perm.mem_gGapLevelExcedanceLetterPos_iff τ g (g + ℓ) z).mp hzE).2
    let i : Fin m := ⟨z.val - 1, by omega⟩
    have hisucc : i.succ = z := Fin.ext (by dsimp [i]; omega)
    have hzE' : i.succ ∈ θ.gGapLevelExcedanceLetterPos g (g + ℓ) := by
      have : z ∈ τ.gGapLevelExcedanceLetterPos g (g + ℓ) := hzE
      rw [betaGen_gapLevelExcp_add, ← hisucc] at this; exact this
    have hiE : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) := by
      rw [← mem_gapLevelExcp_level_of_ge hg hℓ le_rfl (by omega) π (by dsimp [i]; omega),
        ← mem_gapLevelExcp_prefixPermMid_succ_iff hg hℓ (S := S) (x := x)
          (fun j hj ↦ (hS j hj).1) (by dsimp [i]; omega),
        mem_gapLevelExcp_level_of_ge hg hℓ le_rfl (by omega) _
          (by rw [Fin.val_succ]; dsimp [i]; omega)]
      exact hzE'
    have hw_mem : (π i).castSucc ∈ τ.gGapLevelExcl g (g + ℓ) := by
      rw [hExcl]; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
        ⟨π i, (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hiE, rfl⟩, rfl⟩)
    have hgt : (π i).val < (shiftAddLevelVal π g ℓ i).val := by
      rw [shiftAddLevelVal_def]
      exact castSucc_lt_shiftAddLevelCycle_of_mem π g ℓ
        ((Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hiE, rfl⟩)
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE
    have hτ_val : τ z = shiftAddLevelVal π g ℓ i := by
      rw [hτz, ← hisucc, prefixPermMid_apply_succ_of_ge (fun j hj ↦ (hS j hj).1)
        (by dsimp [i]; omega)]
    have hi_le : z.val + g ≤ (π i).castSucc.val + 1 := by
      have hz_val : z.val = i.val + 1 := by dsimp [i]; omega
      rw [Fin.val_castSucc]; omega
    exact hfor (π i).castSucc hw_mem ⟨hi_le, by rw [hτ_val]; exact hgt⟩

/-- `betaGen π g ℓ hn S x` does not belong to `InPermSet1 g ℓ hn`. -/
theorem betaGen_not_inPermSet1 (hℓ : 1 ≤ ℓ)
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) (hxS : x ∈ S) :
    ¬ InPermSet1 g ℓ hn (betaGen π g ℓ hn S x) := by
  rw [inPermSet1_iff]; rintro ⟨_, hge⟩
  rw [betaGen_apply_of_ge (by dsimp; omega), prefixPermMid_apply_level hℓ hS hxS,
    Fin.val_castSucc] at hge
  have := (hS _ (Finset.max'_mem S ⟨x, hxS⟩)).2; omega

/-- `betaGen` and `prefixPermMid` have identical `(g, L)`-excedance places for `ℓ ≤ L ≤ g + ℓ`. -/
theorem betaGen_gapLevelExcp_level {L : ℕ} (hL₁ : ℓ ≤ L) (hL₂ : L ≤ g + ℓ) :
    (betaGen π g ℓ hn S x).gGapLevelExcedanceLetterPos g L =
      (prefixPermMid π g ℓ hn S x).gGapLevelExcedanceLetterPos g L := by
  rw [betaGen_def]; exact gapLevelExcp_rotDownPerm_mul _ hL₁ hL₂

end BetaGenProps

end BetaGen

end Papers.arxiv_2501_12083
