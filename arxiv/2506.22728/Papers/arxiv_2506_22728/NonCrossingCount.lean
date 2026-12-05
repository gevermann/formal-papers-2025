module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Umezaki, Hiroki Shibata, Dominik
   Köppl, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, "Counting Distinct (Non-)Crossing
   Substrings in Optimal Time", arXiv:2506.22728, https://arxiv.org/abs/2506.22728. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2506_22728.Defs
public import Papers.arxiv_2506_22728.QueryModels

import CslibFrontier.Algorithms.Lean.ZFunction.Basic
import CslibFrontier.Foundations.Data.List.CommonPrefix
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computing `NN(w, k)` for All Positions via LPnF/LNF Tables (Section 5)

This module formalizes Section 5 (`sec:N`) of Umezaki et al. (`arXiv:2506.22728`):

## Main definitions

* `prefSubstr` (`A_x`), `suffSubstr` (`B_x`), `rho` (`ρ_x`), `lambda` (`λ_x`).
* `allNonCrossingCounts`: the array `[NN(w, 1), ..., NN(w, n)]`.
* `computeNonCrossingFromTablesM`: Algorithm 3 (`alg:all-N`) in `Cslib.Algorithms.Lean.TimeM ℕ`.
* `NonCrossingPreproc`: specification structure for LPnF/LNF + `NN(w, 1)` preprocessing.
* `renameUnorderedM`: left-to-right equality-testing renaming algorithm in `FreeM (EqStepOp n)`.
* `computeNonCrossingUnorderedM`: unconditional `O(n^2)`-time, `O(n)`-space equality-testing
  algorithm computing all `NN(w, k)` over any unordered alphabet.

## Main results

* `card_union_right_step`, `card_union_left_step`, `nonCrossingCount_recurrence`:
  exact step recurrence `NN(w, x + 1) = NN(w, x) + λ_x - ρ_x` (`main.tex:997-1010`).
* `computeNonCrossingFromTablesM_ret`, `computeNonCrossingFromTablesM_time_le`,
  `theo_N_from_LPnF`: Theorem `theo:N_from_LPnF` (`O(n)` additional time and space,
  total `T_LPnF(n) + O(n)`).
* `theo_N_linearly_sortable`: Corollary `theo:N-linearly-sortable`.
* `theo_N_general_ordered`: Corollary `theo:N-general-ordered`.
* `renameUnorderedM_spec`, `coro_N_general_unordered_upper`,
  `coro_N_general_unordered_from_linear`: Corollary `coro:N-general-unordered-upper`.
-/

public section

namespace Papers.arxiv_2506_22728

open Finset Cslib Cslib.Algorithms.Lean

/-! ### Prefix/suffix substring sets and step recurrence (`theo:N_from_LPnF` proof) -/

/-- `A_x = Substr(w[1..x])`: non-empty substrings of the prefix of length `x` (`main.tex:958`). -/
def prefSubstr {α : Type*} [DecidableEq α] (w : List α) (x : ℕ) : Finset (List α) :=
  nonemptySubstr (slice w 1 x)

/-- `B_x = Substr(w[x..n])`: non-empty substrings of the suffix starting at `x`
(`main.tex:958`). -/
def suffSubstr {α : Type*} [DecidableEq α] (w : List α) (x : ℕ) : Finset (List α) :=
  nonemptySubstr (slice w x w.length)

/-- Number `ρ_x = n - x - max(LPnF_w[x+1], LNF_w[x+1])` of substrings removed in the step
`A_x ∪ B_{x+1} ↦ A_x ∪ B_{x+2}` (`main.tex:999`). -/
def rho {α : Type*} [DecidableEq α] (w : List α) (x : ℕ) : ℕ :=
  w.length - x - max (lpnf w (x + 1)) (lnf w (x + 1))

/-- Number `λ_x = x - max(LPnF_{w^R}[n-x+1], LNF_{w^R}[n-x+1])` of substrings added in the step
`A_{x-1} ∪ B_{x+1} ↦ A_x ∪ B_{x+1}` (`main.tex:1004`). -/
def lambda {α : Type*} [DecidableEq α] (w : List α) (x : ℕ) : ℕ :=
  x - max (lpnf w.reverse (w.length - x + 1)) (lnf w.reverse (w.length - x + 1))

/-- List `[NN(w, 1), ..., NN(w, n)]` of all non-crossing distinct substring counts. -/
def allNonCrossingCounts {α : Type*} [DecidableEq α] (w : List α) : List ℕ :=
  (List.range w.length).map fun i => nonCrossingCount w (i + 1)

@[simp]
theorem length_allNonCrossingCounts {α : Type*} [DecidableEq α] (w : List α) :
    (allNonCrossingCounts w).length = w.length := by
  simp only [allNonCrossingCounts, List.length_map, List.length_range]

theorem getElem_allNonCrossingCounts {α : Type*} [DecidableEq α] (w : List α) {i : ℕ}
    (hi : i < (allNonCrossingCounts w).length) :
    (allNonCrossingCounts w)[i]'hi = nonCrossingCount w (i + 1) := by
  simp only [allNonCrossingCounts, List.getElem_map, List.getElem_range]

theorem nonCrossingCount_eq_card_union {α : Type*} [DecidableEq α] (w : List α) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ w.length) :
    nonCrossingCount w k = (prefSubstr w (k - 1) ∪ suffSubstr w (k + 1)).card := by
  rw [nonCrossingCount_eq_card, nonCrossingSet_eq_union w hk1 hkn]
  rfl

private theorem suffSubstr_subset_succ {α : Type*} [DecidableEq α] (w : List α) {x : ℕ}
    (hx1 : 1 ≤ x) (hxn : x < w.length) :
    suffSubstr w (x + 2) ⊆ suffSubstr w (x + 1) := by
  intro s hs
  unfold suffSubstr at hs ⊢
  rw [mem_nonemptySubstr_iff_infix] at hs ⊢
  refine ⟨hs.1, hs.2.trans ?_⟩
  by_cases hx2 : x + 2 ≤ w.length
  · rw [slice_length_eq_drop w (by omega), slice_length_eq_drop w (by omega)]
    have hdrop : w.drop (x + 1) = (w.drop x).drop 1 := by rw [List.drop_drop]
    rw [show x + 2 - 1 = x + 1 by omega, show x + 1 - 1 = x by omega, hdrop]
    exact (List.drop_suffix 1 (w.drop x)).isInfix
  · rw [slice_of_gt w (by omega)]
    exact List.nil_prefix.isInfix

/-- Right-step difference identity:
`|A_x ∪ B_{x+1}| = |A_x ∪ B_{x+2}| + ρ_x` (`main.tex:968-991`). -/
theorem card_union_right_step {α : Type*} [DecidableEq α] (w : List α) {x : ℕ}
    (hx1 : 1 ≤ x) (hxn : x < w.length) :
    (prefSubstr w x ∪ suffSubstr w (x + 1)).card =
      (prefSubstr w x ∪ suffSubstr w (x + 2)).card + rho w x := by
  have hsub : prefSubstr w x ∪ suffSubstr w (x + 2) ⊆ prefSubstr w x ∪ suffSubstr w (x + 1) :=
    union_subset_union_right (suffSubstr_subset_succ w hx1 hxn)
  rw [← Finset.card_sdiff_add_card_eq_card hsub, Nat.add_comm]
  congr 1
  set m := max (lpnf w (x + 1)) (lnf w (x + 1))
  have hm_le : m ≤ w.length - x := by
    have h1 := lpnf_le w (i := x + 1) (by omega) (by omega)
    have h2 := lnf_le w (i := x + 1) (by omega) (by omega)
    dsimp only [m]
    omega
  have hdiff_eq :
      (prefSubstr w x ∪ suffSubstr w (x + 1)) \ (prefSubstr w x ∪ suffSubstr w (x + 2)) =
        (Finset.Icc (m + 1) (w.length - x)).image fun ℓ => slice w (x + 1) (x + ℓ) := by
    ext s
    rw [mem_sdiff, mem_union, mem_union, mem_image]
    constructor
    · rintro ⟨hs_in, hs_not⟩
      push Not at hs_not
      rcases hs_not with ⟨hnotA, hnotB2⟩
      have hsB1 : s ∈ suffSubstr w (x + 1) := hs_in.resolve_left hnotA
      unfold suffSubstr at hsB1
      rw [mem_nonemptySubstr_iff] at hsB1
      rcases hsB1 with ⟨a, b, ha, hab, hb, rfl⟩
      have hlen_suf : (slice w (x + 1) w.length).length = w.length - x := by
        rw [length_slice w (by omega) (by omega) le_rfl]; omega
      have hb' : b ≤ w.length - x := by omega
      have ha1 : a = 1 := by
        by_contra hane
        apply hnotB2
        unfold suffSubstr
        rw [mem_nonemptySubstr_iff]
        have hx2 : x + 2 ≤ w.length := by omega
        have hlen_suf2 : (slice w (x + 2) w.length).length = w.length - (x + 1) := by
          rw [length_slice w (by omega) hx2 le_rfl]; omega
        refine ⟨a - 1, b - 1, by omega, by omega, by omega, ?_⟩
        rw [slice_slice w (by omega) hx2 le_rfl (by omega) (by omega) (by omega),
          slice_slice w (by omega) (by omega) le_rfl ha hab (by omega)]
        congr 1 <;> omega
      subst ha1
      have hslice_eq : slice (slice w (x + 1) w.length) 1 b = slice w (x + 1) (x + b) := by
        rw [slice_slice w (by omega) (by omega) le_rfl le_rfl hab (by omega)]
        congr 1; omega
      rw [hslice_eq] at hnotA hnotB2 ⊢
      refine ⟨b, mem_Icc.mpr ⟨?_, hb'⟩, rfl⟩
      have hnot_lpnf : ¬ (b ≤ lpnf w (x + 1)) := by
        rw [← slice_mem_prefix_iff_le_lpnf w (i := x + 1) (ℓ := b) (by omega) (by omega)
          hab (by omega)]
        unfold prefSubstr at hnotA
        simpa only [show x + 1 + b - 1 = x + b by omega, show x + 1 - 1 = x by omega] using hnotA
      have hnot_lnf : ¬ (b ≤ lnf w (x + 1)) := by
        rw [← slice_mem_suffix_iff_le_lnf w (i := x + 1) (ℓ := b) (by omega) (by omega)
          hab (by omega)]
        unfold suffSubstr at hnotB2
        simpa only [show x + 1 + b - 1 = x + b by omega,
          show x + 1 + 1 = x + 2 by omega] using hnotB2
      dsimp only [m]
      omega
    · rintro ⟨ℓ, hℓ, rfl⟩
      rw [mem_Icc] at hℓ
      have hℓ1 : 1 ≤ ℓ := by omega
      have hℓle : ℓ ≤ w.length - x := hℓ.2
      refine ⟨Or.inr ?_, ?_⟩
      · unfold suffSubstr
        rw [mem_nonemptySubstr_iff]
        have hlen_suf : (slice w (x + 1) w.length).length = w.length - x := by
          rw [length_slice w (by omega) (by omega) le_rfl]; omega
        refine ⟨1, ℓ, le_rfl, hℓ1, by omega, ?_⟩
        rw [slice_slice w (by omega) (by omega) le_rfl le_rfl hℓ1 (by omega)]
        congr 1; omega
      · push Not
        constructor
        · intro hA
          unfold prefSubstr at hA
          have hle := (slice_mem_prefix_iff_le_lpnf w (i := x + 1) (ℓ := ℓ) (by omega) (by omega)
            hℓ1 (by omega)).mp (by
              simpa only [show x + 1 + ℓ - 1 = x + ℓ by omega,
                show x + 1 - 1 = x by omega] using hA)
          dsimp only [m] at hℓ
          omega
        · intro hB2
          unfold suffSubstr at hB2
          have hle := (slice_mem_suffix_iff_le_lnf w (i := x + 1) (ℓ := ℓ) (by omega) (by omega)
            hℓ1 (by omega)).mp (by
              simpa only [show x + 1 + ℓ - 1 = x + ℓ by omega,
                show x + 1 + 1 = x + 2 by omega] using hB2)
          dsimp only [m] at hℓ
          omega
  rw [hdiff_eq, Finset.card_image_of_injOn]
  · rw [Nat.card_Icc]
    unfold rho
    dsimp only [m]
    omega
  · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
    rw [mem_coe, mem_Icc] at hℓ₁ hℓ₂
    have hlen := congrArg List.length heq
    rw [length_slice w (by omega) (by omega) (by omega),
      length_slice w (by omega) (by omega) (by omega)] at hlen
    omega

/-- Reversal symmetry connecting `(prefSubstr w, suffSubstr w)` to
`(suffSubstr w^R, prefSubstr w^R)`. -/
private theorem prefSubstr_eq_image_reverse_suffSubstr {α : Type*} [DecidableEq α] (w : List α)
    {x : ℕ} (hx : x ≤ w.length) :
    prefSubstr w x = (suffSubstr w.reverse (w.length + 1 - x)).image List.reverse := by
  unfold prefSubstr suffSubstr
  by_cases hx0 : x = 0
  · subst hx0
    rw [slice_of_gt w Nat.zero_lt_one, slice_of_gt w.reverse (by simp), nonemptySubstr_nil,
      image_empty]
  · have hx1 : 1 ≤ x := by omega
    have hrev : slice w.reverse (w.length + 1 - x) w.reverse.length = (slice w 1 x).reverse := by
      rw [List.length_reverse, slice_reverse w (by omega) (by omega) le_rfl]
      congr 2 <;> omega
    rw [hrev, nonemptySubstr_reverse, image_image]
    have hid : List.reverse ∘ List.reverse = (id : List α → List α) := by
      funext s; exact List.reverse_reverse s
    rw [hid, image_id]

private theorem suffSubstr_eq_image_reverse_prefSubstr {α : Type*} [DecidableEq α] (w : List α)
    {x : ℕ} (hx1 : 1 ≤ x) (hx : x ≤ w.length + 1) :
    suffSubstr w x = (prefSubstr w.reverse (w.length + 1 - x)).image List.reverse := by
  unfold prefSubstr suffSubstr
  by_cases hxn : x ≤ w.length
  · have hrev : slice w.reverse 1 (w.length + 1 - x) = (slice w x w.length).reverse := by
      rw [slice_reverse w le_rfl (by omega) (by omega)]
      congr 2
      omega
    rw [hrev, nonemptySubstr_reverse, image_image]
    have hid : List.reverse ∘ List.reverse = (id : List α → List α) := by
      funext s; exact List.reverse_reverse s
    rw [hid, image_id]
  · have hx_eq : x = w.length + 1 := by omega
    subst hx_eq
    rw [slice_of_gt w (by omega), Nat.sub_self, slice_of_gt w.reverse Nat.zero_lt_one,
      nonemptySubstr_nil, image_empty]

/-- Left-step difference identity:
`|A_x ∪ B_{x+1}| = |A_{x-1} ∪ B_{x+1}| + λ_x` (`main.tex:993-1006`). -/
theorem card_union_left_step {α : Type*} [DecidableEq α] (w : List α) {x : ℕ}
    (hx1 : 1 ≤ x) (hxn : x < w.length) :
    (prefSubstr w x ∪ suffSubstr w (x + 1)).card =
      (prefSubstr w (x - 1) ∪ suffSubstr w (x + 1)).card + lambda w x := by
  set v := w.reverse
  have hvlen : v.length = w.length := List.length_reverse
  set y := w.length - x
  have hy1 : 1 ≤ y := by omega
  have hyv : y < v.length := by omega
  have h1 : prefSubstr w x ∪ suffSubstr w (x + 1) =
      (prefSubstr v y ∪ suffSubstr v (y + 1)).image List.reverse := by
    rw [image_union, union_comm]
    congr 1
    · rw [suffSubstr_eq_image_reverse_prefSubstr w (by omega) (by omega)]
      congr 2; omega
    · rw [prefSubstr_eq_image_reverse_suffSubstr w (by omega)]
      congr 2; omega
  have h2 : prefSubstr w (x - 1) ∪ suffSubstr w (x + 1) =
      (prefSubstr v y ∪ suffSubstr v (y + 2)).image List.reverse := by
    rw [image_union, union_comm]
    congr 1
    · rw [suffSubstr_eq_image_reverse_prefSubstr w (by omega) (by omega)]
      congr 2; omega
    · rw [prefSubstr_eq_image_reverse_suffSubstr w (by omega)]
      congr 2; omega
  rw [h1, h2, Finset.card_image_of_injective _ List.reverse_injective,
    Finset.card_image_of_injective _ List.reverse_injective]
  have hstep := card_union_right_step v hy1 hyv
  rw [hstep]
  congr 1
  unfold rho lambda
  dsimp only [v, y]
  rw [List.length_reverse]
  have heq1 : w.length - (w.length - x) = x := by omega
  have heq2 : w.length - x + 1 = w.length - x + 1 := rfl
  rw [heq1]

/-- **Exact step recurrence for `NN(w, k)`** in `ℕ` (`main.tex:1009`):
`NN(w, x + 1) + ρ_x = NN(w, x) + λ_x` for `1 ≤ x < |w|`. -/
theorem nonCrossingCount_recurrence_nat {α : Type*} [DecidableEq α] (w : List α) {x : ℕ}
    (hx1 : 1 ≤ x) (hxn : x < w.length) :
    nonCrossingCount w (x + 1) + rho w x = nonCrossingCount w x + lambda w x := by
  rw [nonCrossingCount_eq_card_union w (by omega) (by omega),
    nonCrossingCount_eq_card_union w hx1 (by omega),
    Nat.add_sub_cancel, ← card_union_right_step w hx1 hxn, card_union_left_step w hx1 hxn]

/-- **Exact step recurrence for `NN(w, k)`** in `ℤ` (`main.tex:1009`):
`NN(w, x + 1) = NN(w, x) + λ_x - ρ_x` for `1 ≤ x < |w|`. -/
theorem nonCrossingCount_recurrence {α : Type*} [DecidableEq α] (w : List α) {x : ℕ}
    (hx1 : 1 ≤ x) (hxn : x < w.length) :
    (nonCrossingCount w (x + 1) : ℤ) =
      (nonCrossingCount w x : ℤ) + (lambda w x : ℤ) - (rho w x : ℤ) := by
  have h := nonCrossingCount_recurrence_nat w hx1 hxn
  omega

/-! ### Algorithm 3 (`alg:all-N`) and Theorem `theo:N_from_LPnF` -/

/-- Auxiliary scan loop for Algorithm 3 (`alg:all-N`, `main.tex:1020-1025`). -/
private def allNLoopM (n : ℕ) (lpnfW lnfW lpnfRev lnfRev : Array ℕ)
    (x cur : ℕ) (acc : Array ℕ) : TimeM ℕ (Array ℕ) :=
  if x < n then
    let rVal := n - x - max (lpnfW.getD x 0) (lnfW.getD x 0)
    let lVal := x - max (lpnfRev.getD (n - x) 0) (lnfRev.getD (n - x) 0)
    let next := cur + lVal - rVal
    TimeM.tick 1 >>= fun _ =>
      allNLoopM n lpnfW lnfW lpnfRev lnfRev (x + 1) next (acc.push next)
  else
    pure acc
termination_by n - x

/-- **Algorithm 3** (`alg:all-N`, `main.tex:1014-1027`): given `n = |w|`, the tables
`LPnF_w, LNF_w, LPnF_{w^R}, LNF_{w^R}`, and `NN(w, 1)`, computes all values
`[NN(w, 1), ..., NN(w, n)]` in `O(n)` time and `O(n)` space. -/
def computeNonCrossingFromTablesM (n : ℕ) (lpnfW lnfW lpnfRev lnfRev : Array ℕ) (nn1 : ℕ) :
    TimeM ℕ (Array ℕ) :=
  TimeM.tick 1 >>= fun _ =>
    if n = 0 then pure #[] else allNLoopM n lpnfW lnfW lpnfRev lnfRev 1 nn1 #[nn1]

private theorem allNLoopM_time (n : ℕ) (lpnfW lnfW lpnfRev lnfRev : Array ℕ)
    (x cur : ℕ) (acc : Array ℕ) :
    (allNLoopM n lpnfW lnfW lpnfRev lnfRev x cur acc).time = n - x := by
  fun_induction allNLoopM n lpnfW lnfW lpnfRev lnfRev x cur acc with
  | case1 x cur acc hx rVal lVal next ih =>
    rw [TimeM.time_bind, TimeM.time_tick, ih]
    omega
  | case2 x cur acc hx =>
    rw [TimeM.time_pure]
    omega

private theorem allNLoopM_ret {α : Type*} [DecidableEq α] (w : List α)
    (lpnfW lnfW lpnfRev lnfRev : Array ℕ)
    (h1 : lpnfW.toList = lpnfTable w) (h2 : lnfW.toList = lnfTable w)
    (h3 : lpnfRev.toList = lpnfTable w.reverse) (h4 : lnfRev.toList = lnfTable w.reverse)
    (x cur : ℕ) (acc : Array ℕ)
    (hx1 : 1 ≤ x) (hxn : x ≤ w.length)
    (hcur : cur = nonCrossingCount w x)
    (hacc : acc.toList = (allNonCrossingCounts w).take x) :
    (allNLoopM w.length lpnfW lnfW lpnfRev lnfRev x cur acc).ret.toList =
      allNonCrossingCounts w := by
  fun_induction allNLoopM w.length lpnfW lnfW lpnfRev lnfRev x cur acc with
  | case2 x cur acc hx =>
    rw [TimeM.ret_pure, hacc]
    have hxeq : x = w.length := by omega
    rw [hxeq, ← length_allNonCrossingCounts w, List.take_length]
  | case1 x cur acc hx rVal lVal next ih =>
    rw [TimeM.ret_bind]
    have hget_lpnfW : lpnfW.getD x 0 = lpnf w (x + 1) := by
      have hsz : x < lpnfW.size := by
        rw [← Array.length_toList, h1, length_lpnfTable]; exact hx
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some,
        ← Array.getElem_toList hsz]
      have hx' : x < (lpnfTable w).length := by rw [length_lpnfTable]; exact hx
      rw [← getElem_lpnfTable w hx']
      congr 1
    have hget_lnfW : lnfW.getD x 0 = lnf w (x + 1) := by
      have hsz : x < lnfW.size := by
        rw [← Array.length_toList, h2, length_lnfTable]; exact hx
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some,
        ← Array.getElem_toList hsz]
      have hx' : x < (lnfTable w).length := by rw [length_lnfTable]; exact hx
      rw [← getElem_lnfTable w hx']
      congr 1
    have hget_lpnfRev : lpnfRev.getD (w.length - x) 0 = lpnf w.reverse (w.length - x + 1) := by
      have hsz : w.length - x < lpnfRev.size := by
        rw [← Array.length_toList, h3, length_lpnfTable, List.length_reverse]; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some,
        ← Array.getElem_toList hsz]
      have hx' : w.length - x < (lpnfTable w.reverse).length := by
        rw [length_lpnfTable, List.length_reverse]; omega
      rw [← getElem_lpnfTable w.reverse hx']
      congr 1
    have hget_lnfRev : lnfRev.getD (w.length - x) 0 = lnf w.reverse (w.length - x + 1) := by
      have hsz : w.length - x < lnfRev.size := by
        rw [← Array.length_toList, h4, length_lnfTable, List.length_reverse]; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some,
        ← Array.getElem_toList hsz]
      have hx' : w.length - x < (lnfTable w.reverse).length := by
        rw [length_lnfTable, List.length_reverse]; omega
      rw [← getElem_lnfTable w.reverse hx']
      congr 1
    have hrVal : rVal = rho w x := by
      dsimp only [rVal, rho]; rw [hget_lpnfW, hget_lnfW]
    have hlVal : lVal = lambda w x := by
      dsimp only [lVal, lambda]; rw [hget_lpnfRev, hget_lnfRev]
    have hrec := nonCrossingCount_recurrence_nat w hx1 hx
    have hnext : next = nonCrossingCount w (x + 1) := by
      dsimp only [next]; rw [hcur, hrVal, hlVal]; omega
    have hacc' : (acc.push next).toList = (allNonCrossingCounts w).take (x + 1) := by
      rw [Array.toList_push, hacc, List.take_add_one,
        List.getElem?_eq_getElem (by rw [length_allNonCrossingCounts]; exact hx),
        Option.toList_some, getElem_allNonCrossingCounts, hnext]
    exact ih (by omega) (by omega) hnext hacc'

/-- **Theorem `theo:N_from_LPnF` (correctness)** (`main.tex:952-955`): Algorithm 3 returns the
exact array `[NN(w, 1), ..., NN(w, n)]`. -/
theorem computeNonCrossingFromTablesM_ret {α : Type*} [DecidableEq α] (w : List α)
    (lpnfW lnfW lpnfRev lnfRev : Array ℕ) (nn1 : ℕ)
    (h1 : lpnfW.toList = lpnfTable w) (h2 : lnfW.toList = lnfTable w)
    (h3 : lpnfRev.toList = lpnfTable w.reverse) (h4 : lnfRev.toList = lnfTable w.reverse)
    (hnn1 : 0 < w.length → nn1 = nonCrossingCount w 1) :
    (computeNonCrossingFromTablesM w.length lpnfW lnfW lpnfRev lnfRev nn1).ret.toList =
      allNonCrossingCounts w := by
  unfold computeNonCrossingFromTablesM
  rw [TimeM.ret_bind]
  split_ifs with h0
  · rw [TimeM.ret_pure, Array.toList_empty]
    have hnil : w = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    rfl
  · have hpos : 0 < w.length := Nat.pos_of_ne_zero h0
    refine allNLoopM_ret w lpnfW lnfW lpnfRev lnfRev h1 h2 h3 h4 1 nn1 #[nn1]
      le_rfl hpos (hnn1 hpos) ?_
    rw [List.take_one, List.head?_eq_getElem?,
      List.getElem?_eq_getElem (by rw [length_allNonCrossingCounts]; exact hpos),
      Option.toList_some, getElem_allNonCrossingCounts, ← hnn1 hpos]

/-- **Theorem `theo:N_from_LPnF` (linear time)** (`main.tex:952-955`): Algorithm 3 performs at most
`n` unit-cost steps (and at most `1` when `n = 0`). -/
theorem computeNonCrossingFromTablesM_time_le (n : ℕ)
    (lpnfW lnfW lpnfRev lnfRev : Array ℕ) (nn1 : ℕ) :
    (computeNonCrossingFromTablesM n lpnfW lnfW lpnfRev lnfRev nn1).time ≤ n + 1 := by
  unfold computeNonCrossingFromTablesM
  rw [TimeM.time_bind, TimeM.time_tick]
  split_ifs with h0
  · rw [TimeM.time_pure]; omega
  · rw [allNLoopM_time]; omega

/-- **Theorem `theo:N_from_LPnF` (linear output/working space)** (`main.tex:952-955`): the output
array has exact size `n`. -/
theorem computeNonCrossingFromTablesM_size {α : Type*} [DecidableEq α] (w : List α)
    (lpnfW lnfW lpnfRev lnfRev : Array ℕ) (nn1 : ℕ)
    (h1 : lpnfW.toList = lpnfTable w) (h2 : lnfW.toList = lnfTable w)
    (h3 : lpnfRev.toList = lpnfTable w.reverse) (h4 : lnfRev.toList = lnfTable w.reverse)
    (hnn1 : 0 < w.length → nn1 = nonCrossingCount w 1) :
    (computeNonCrossingFromTablesM w.length lpnfW lnfW lpnfRev lnfRev nn1).ret.size =
      w.length := by
  rw [← Array.length_toList,
    computeNonCrossingFromTablesM_ret w lpnfW lnfW lpnfRev lnfRev nn1 h1 h2 h3 h4 hnn1,
    length_allNonCrossingCounts]

/-- Output bundle of LPnF/LNF + `NN(w, 1)` preprocessing (`main.tex:948-955`). -/
structure NonCrossingPreprocOut where
  /-- `LPnF_w` array. -/
  lpnfW : Array ℕ
  /-- `LNF_w` array. -/
  lnfW : Array ℕ
  /-- `LPnF_{w^R}` array. -/
  lpnfRev : Array ℕ
  /-- `LNF_{w^R}` array. -/
  lnfRev : Array ℕ
  /-- Initial value `NN(w, 1)`. -/
  nn1 : ℕ

/-- Correctness specification for a preprocessing algorithm computing `(LPnF_w, LNF_w, LPnF_{w^R},
LNF_{w^R}, NN(w, 1))` in time `T(n)` (`main.tex:948-955`). -/
@[expose] def IsValidNonCrossingPreproc {α : Type*} [DecidableEq α]
    (preproc : List α → TimeM ℕ NonCrossingPreprocOut) (T : ℕ → ℕ) : Prop :=
  ∀ w : List α,
    let out := (preproc w).ret
    out.lpnfW.toList = lpnfTable w ∧
    out.lnfW.toList = lnfTable w ∧
    out.lpnfRev.toList = lpnfTable w.reverse ∧
    out.lnfRev.toList = lnfTable w.reverse ∧
    (0 < w.length → out.nn1 = nonCrossingCount w 1) ∧
    (preproc w).time ≤ T w.length

/-- Full parameterized algorithm for `NN(w, 1..n)`: run `preproc` followed by Algorithm 3. -/
def computeNonCrossingViaPreprocM {α : Type*}
    (preproc : List α → TimeM ℕ NonCrossingPreprocOut) (w : List α) : TimeM ℕ (Array ℕ) :=
  preproc w >>= fun out =>
    computeNonCrossingFromTablesM w.length out.lpnfW out.lnfW out.lpnfRev out.lnfRev out.nn1

/-- **Theorem `theo:N_from_LPnF` (parameterized total time)** (`main.tex:954`):
given any valid LPnF/LNF + `NN(w, 1)` preprocessor running in `T_LPnF(n)` time, all values
`NN(w, k)` (`1 ≤ k ≤ n`) are computed in `T_LPnF(n) + n + 1` time. -/
theorem theo_N_from_LPnF {α : Type*} [DecidableEq α]
    {preproc : List α → TimeM ℕ NonCrossingPreprocOut} {T : ℕ → ℕ}
    (hpre : IsValidNonCrossingPreproc preproc T) (w : List α) :
    (computeNonCrossingViaPreprocM preproc w).ret.toList = allNonCrossingCounts w ∧
    (computeNonCrossingViaPreprocM preproc w).time ≤ T w.length + w.length + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, htime⟩ := hpre w
  unfold computeNonCrossingViaPreprocM
  refine ⟨?_, ?_⟩
  · rw [TimeM.ret_bind]
    exact computeNonCrossingFromTablesM_ret w _ _ _ _ _ h1 h2 h3 h4 h5
  · rw [TimeM.time_bind]
    have hstep := computeNonCrossingFromTablesM_time_le w.length
      (preproc w).ret.lpnfW (preproc w).ret.lnfW (preproc w).ret.lpnfRev
      (preproc w).ret.lnfRev (preproc w).ret.nn1
    omega

/-- **Corollary `theo:N-linearly-sortable`** (`main.tex:1033-1036`): if `T_LPnF(n) = O(n)`, then
all values `NN(w, k)` (`1 ≤ k ≤ n`) can be computed in `O(n)` time and `O(n)` space. -/
theorem theo_N_linearly_sortable {α : Type*} [DecidableEq α]
    {preproc : List α → TimeM ℕ NonCrossingPreprocOut} {C C₀ : ℕ}
    (hpre : IsValidNonCrossingPreproc preproc fun n => C * n + C₀) (w : List α) :
    (computeNonCrossingViaPreprocM preproc w).ret.toList = allNonCrossingCounts w ∧
    (computeNonCrossingViaPreprocM preproc w).time ≤ (C + 1) * w.length + (C₀ + 1) := by
  obtain ⟨hret, htime⟩ := theo_N_from_LPnF hpre w
  refine ⟨hret, ?_⟩
  have : (C + 1) * w.length + (C₀ + 1) = C * w.length + C₀ + w.length + 1 := by ring
  omega

/-- **Corollary `theo:N-general-ordered`** (`main.tex:1043-1046`): if LPnF/LNF preprocessing for
`w` and `w^R` together with `NN(w, 1)` takes `O(n log n)` time, then all values `NN(w, k)`
(`1 ≤ k ≤ n`) can be computed in `O(n log n)` time and `O(n)` space. -/
theorem theo_N_general_ordered {α : Type*} [DecidableEq α]
    {preproc : List α → TimeM ℕ NonCrossingPreprocOut} {C C₀ : ℕ}
    (hpre : IsValidNonCrossingPreproc preproc fun n => C * n * (Nat.log 2 n + 1) + C₀)
    (w : List α) :
    (computeNonCrossingViaPreprocM preproc w).ret.toList = allNonCrossingCounts w ∧
    (computeNonCrossingViaPreprocM preproc w).time ≤
      (C + 1) * w.length * (Nat.log 2 w.length + 1) + (C₀ + 1) := by
  obtain ⟨hret, htime⟩ := theo_N_from_LPnF hpre w
  refine ⟨hret, ?_⟩
  have hlog : w.length ≤ w.length * (Nat.log 2 w.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

/-! ### Corollary `coro:N-general-unordered-upper`: equality-testing renaming & `O(n^2)` bound -/

/-- Search for `idx` in the list `reps` of distinct representatives seen so far using equality
tests only (`main.tex:1065-1067`). -/
private def findRepM {n : ℕ} (idx : Fin n) (reps : Array (Fin n)) (j : ℕ) :
    FreeM (EqStepOp n) (Option ℕ) :=
  if hj : j < reps.size then
    askEqStep idx (reps[j]'hj) >>= fun eq =>
      if eq then pure (some j) else findRepM idx reps (j + 1)
  else
    tickStep >>= fun _ => pure none
termination_by reps.size - j

private theorem findRepM_eval {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (idx : Fin n) (reps : Array (Fin n)) (j : ℕ) :
    (∀ r, (findRepM idx reps j).eval (eqStepOracle w) = some r →
        ∃ hr : r < reps.size, j ≤ r ∧ w idx = w (reps[r]'hr)) ∧
    ((findRepM idx reps j).eval (eqStepOracle w) = none →
        ∀ r, j ≤ r → (hr : r < reps.size) → w idx ≠ w (reps[r]'hr)) := by
  fun_induction findRepM idx reps j with
  | case1 j hj ih =>
    simp only [FreeM.eval_bind, eval_askEqStep]
    split_ifs with heq
    · have heq' : w idx = w (reps[j]'hj) := of_decide_eq_true heq
      rw [FreeM.eval_pure]
      refine ⟨fun r hr => ?_, fun h => by cases h⟩
      injection hr with hr
      subst hr
      exact ⟨hj, le_rfl, heq'⟩
    · have hne' : w idx ≠ w (reps[j]'hj) := of_decide_eq_false (Bool.eq_false_iff.mpr heq)
      rcases ih with ⟨hsome, hnone⟩
      refine ⟨fun r hr => ?_, fun h r hr1 hr2 => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hsome r hr
        exact ⟨h1, by omega, h3⟩
      · by_cases hrj : r = j
        · subst hrj; exact hne'
        · exact hnone h r (by omega) hr2
  | case2 j hj =>
    simp only [FreeM.eval_bind, FreeM.eval_pure]
    exact ⟨fun _ h => (by cases h), fun _ _ hr1 hr2 => by omega⟩

private theorem findRepM_ramStepCount_le {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (idx : Fin n) (reps : Array (Fin n)) (j : ℕ) :
    ramStepCount w (findRepM idx reps j) ≤ reps.size - j + 1 := by
  fun_induction findRepM idx reps j with
  | case1 j hj ih =>
    rw [ramStepCount_bind, ramStepCount_askEqStep, eval_askEqStep]
    split_ifs
    · rw [ramStepCount_pure]; omega
    · omega
  | case2 j hj =>
    rw [ramStepCount_bind, ramStepCount_tickStep, ramStepCount_pure]
    omega

/-- Left-to-right renaming loop mapping `w : Fin n → α` into `[0, σ - 1]` using equality tests
only (`main.tex:1065-1068`). -/
private def renameLoopM (n : ℕ) (i : ℕ) (reps : Array (Fin n)) (out : Array ℕ) :
    FreeM (EqStepOp n) (Array ℕ × Array (Fin n)) :=
  if hi : i < n then
    findRepM ⟨i, hi⟩ reps 0 >>= fun found =>
      match found with
      | some r => tickStep >>= fun _ => renameLoopM n (i + 1) reps (out.push r)
      | none =>
          tickStep >>= fun _ => renameLoopM n (i + 1) (reps.push ⟨i, hi⟩) (out.push reps.size)
  else
    pure (out, reps)
termination_by n - i

/-- **Left-to-right equality-testing renaming** (`main.tex:1065-1068`): renames an arbitrary
length-`n` unordered-alphabet string into an integer string over `[0, σ - 1]` using at most
`O(n * σ) ⊆ O(n^2)` equality tests and `O(n)` working space. -/
def renameUnorderedM (n : ℕ) : FreeM (EqStepOp n) (Array ℕ) :=
  renameLoopM n 0 #[] #[] >>= fun p => pure p.1

/-- Number `σ(w)` of distinct characters occurring in `w : Fin n → α` (`main.tex:277`). -/
def distinctCharCount {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α) : ℕ :=
  (Finset.univ.image w).card

private theorem renameLoopM_spec {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (i : ℕ) (reps : Array (Fin n)) (out : Array ℕ)
    (hi : i ≤ n) (hout_sz : out.size = i)
    (hreps_nodup : ∀ a b, (ha : a < reps.size) → (hb : b < reps.size) →
      w (reps[a]'ha) = w (reps[b]'hb) → a = b)
    (hout_lt : ∀ k, (hk : k < i) → out[k]'(hout_sz ▸ hk) < reps.size)
    (hout_eq : ∀ k, (hk : k < i) →
      w ⟨k, by omega⟩ = w (reps[out[k]'(hout_sz ▸ hk)]'(hout_lt k hk))) :
    let res := (renameLoopM n i reps out).eval (eqStepOracle w)
    res.1.size = n ∧
    res.2.size ≤ distinctCharCount w ∧
    (∀ k, (hk : k < res.1.size) → res.1[k]'hk < res.2.size) ∧
    (∀ j k, (hj : j < res.1.size) → (hj' : j < n) → (hk : k < res.1.size) → (hk' : k < n) →
      res.1[j]'hj = res.1[k]'hk ↔ w ⟨j, hj'⟩ = w ⟨k, hk'⟩) ∧
    ramStepCount w (renameLoopM n i reps out) ≤ (n - i) * (distinctCharCount w + 2) := by
  have hreps_le_sigma : ∀ (rs : Array (Fin n)),
      (∀ a b, (ha : a < rs.size) → (hb : b < rs.size) →
        w (rs[a]'ha) = w (rs[b]'hb) → a = b) →
      rs.size ≤ distinctCharCount w := by
    intro rs hnd
    unfold distinctCharCount
    have hcard : (Finset.univ : Finset (Fin rs.size)).card ≤ (Finset.univ.image w).card := by
      refine Finset.card_le_card_of_injOn (fun a : Fin rs.size => w (rs[a.1]'a.2))
        (fun a _ => mem_image.mpr ⟨rs[a.1]'a.2, mem_univ _, rfl⟩)
        (fun a _ b _ heq => Fin.ext (hnd a.1 b.1 a.2 b.2 heq))
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  fun_induction renameLoopM n i reps out with
  | case2 i reps out hni =>
    have hieq : i = n := by omega
    subst hieq
    simp only [FreeM.eval_pure, ramStepCount_pure]
    refine ⟨hout_sz, hreps_le_sigma reps hreps_nodup, fun k hk => hout_lt k (hout_sz ▸ hk),
      fun j k hj hj' hk hk' => ?_, Nat.zero_le _⟩
    constructor
    · intro hEq
      rw [hout_eq j hj', hout_eq k hk']
      congr 1
      simp only [hEq]
    · intro hEq
      rw [hout_eq j hj', hout_eq k hk'] at hEq
      exact hreps_nodup _ _ (hout_lt j hj') (hout_lt k hk') hEq
  | case1 i reps out hlt ih1 ih2 =>
    have hfind := findRepM_eval w ⟨i, hlt⟩ reps 0
    have hfind_step := findRepM_ramStepCount_le w ⟨i, hlt⟩ reps 0
    have hreps_sz : reps.size ≤ distinctCharCount w := hreps_le_sigma reps hreps_nodup
    let P : Array ℕ × Array (Fin n) → Prop := fun res =>
      res.1.size = n ∧
      res.2.size ≤ distinctCharCount w ∧
      (∀ k, (hk : k < res.1.size) → res.1[k]'hk < res.2.size) ∧
      (∀ j k, (hj : j < res.1.size) → (hj' : j < n) → (hk : k < res.1.size) → (hk' : k < n) →
        res.1[j]'hj = res.1[k]'hk ↔ w ⟨j, hj'⟩ = w ⟨k, hk'⟩)
    suffices hgoal :
        P ((findRepM ⟨i, hlt⟩ reps 0 >>= fun found =>
          match found with
          | some r => tickStep >>= fun _ => renameLoopM n (i + 1) reps (out.push r)
          | none =>
              tickStep >>= fun _ =>
                renameLoopM n (i + 1) (reps.push ⟨i, hlt⟩) (out.push reps.size)).eval
          (eqStepOracle w)) ∧
        ramStepCount w (findRepM ⟨i, hlt⟩ reps 0 >>= fun found =>
          match found with
          | some r => tickStep >>= fun _ => renameLoopM n (i + 1) reps (out.push r)
          | none =>
              tickStep >>= fun _ =>
                renameLoopM n (i + 1) (reps.push ⟨i, hlt⟩) (out.push reps.size)) ≤
          (n - i) * (distinctCharCount w + 2) by
      exact ⟨hgoal.1.1, hgoal.1.2.1, hgoal.1.2.2.1, hgoal.1.2.2.2, hgoal.2⟩
    rcases Option.eq_none_or_eq_some
        ((findRepM ⟨i, hlt⟩ reps 0).eval (eqStepOracle w)) with hres | ⟨r, hres⟩
    · have hnone := hfind.2 hres
      have heval_eq :
          (findRepM ⟨i, hlt⟩ reps 0 >>= fun found =>
            match found with
            | some r => tickStep >>= fun _ => renameLoopM n (i + 1) reps (out.push r)
            | none =>
                tickStep >>= fun _ =>
                  renameLoopM n (i + 1) (reps.push ⟨i, hlt⟩) (out.push reps.size)).eval
            (eqStepOracle w) =
          (renameLoopM n (i + 1) (reps.push ⟨i, hlt⟩) (out.push reps.size)).eval
            (eqStepOracle w) := by
        rw [FreeM.eval_bind, hres, FreeM.eval_bind]
      have hram_eq :
          ramStepCount w (findRepM ⟨i, hlt⟩ reps 0 >>= fun found =>
            match found with
            | some r => tickStep >>= fun _ => renameLoopM n (i + 1) reps (out.push r)
            | none =>
                tickStep >>= fun _ =>
                  renameLoopM n (i + 1) (reps.push ⟨i, hlt⟩) (out.push reps.size)) =
          ramStepCount w (findRepM ⟨i, hlt⟩ reps 0) + 1 +
            ramStepCount w (renameLoopM n (i + 1) (reps.push ⟨i, hlt⟩) (out.push reps.size)) := by
        rw [ramStepCount_bind, hres, ramStepCount_bind, ramStepCount_tickStep, Nat.add_assoc]
      rw [heval_eq, hram_eq]
      set reps' := reps.push ⟨i, hlt⟩
      have hreps'_sz : reps'.size = reps.size + 1 := Array.size_push _
      have hreps'_nodup : ∀ a b, (ha : a < reps'.size) → (hb : b < reps'.size) →
          w (reps'[a]'ha) = w (reps'[b]'hb) → a = b := by
        intro a b ha hb heq
        by_cases ha_old : a < reps.size <;> by_cases hb_old : b < reps.size
        · simp only [reps', Array.getElem_push, ha_old, hb_old, ↓reduceDIte] at heq
          exact hreps_nodup a b ha_old hb_old heq
        · simp only [reps', Array.getElem_push, ha_old, hb_old, ↓reduceDIte] at heq
          exact (hnone a (Nat.zero_le a) ha_old heq.symm).elim
        · simp only [reps', Array.getElem_push, ha_old, hb_old, ↓reduceDIte] at heq
          exact (hnone b (Nat.zero_le b) hb_old heq).elim
        · omega
      have hout_sz' : (out.push reps.size).size = i + 1 := by rw [Array.size_push, hout_sz]
      have hout_lt' : ∀ k, (hk : k < i + 1) →
          (out.push reps.size)[k]'(hout_sz' ▸ hk) < reps'.size := by
        intro k hk
        rw [Array.getElem_push]
        split_ifs with hki
        · have := hout_lt k (by omega); omega
        · omega
      have hout_eq' : ∀ k, (hk : k < i + 1) →
          w ⟨k, by omega⟩ =
            w (reps'[(out.push reps.size)[k]'(hout_sz' ▸ hk)]'(hout_lt' k hk)) := by
        intro k hk
        by_cases hki : k < i
        · have h1 : (out.push reps.size)[k]'(hout_sz' ▸ hk) = out[k]'(hout_sz ▸ hki) := by
            simp only [Array.getElem_push, show k < out.size by omega, ↓reduceDIte]
          simp only [h1, reps', Array.getElem_push, hout_lt k hki, ↓reduceDIte]
          exact hout_eq k hki
        · have hkeq : k = i := by omega
          subst hkeq
          have h1 : (out.push reps.size)[k]'(hout_sz' ▸ hk) = reps.size := by
            simp only [Array.getElem_push, show ¬ k < out.size by omega, ↓reduceDIte]
          simp only [h1, reps', Array.getElem_push, lt_irrefl, ↓reduceDIte]
      obtain ⟨hsz, hsig, hlt_all, hrel, hsteps⟩ :=
        ih2 (by omega) hout_sz' hreps'_nodup hout_lt' hout_eq'
      refine ⟨⟨hsz, hsig, hlt_all, hrel⟩, ?_⟩
      have hsub : n - i = (n - (i + 1)) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]
      omega
    · obtain ⟨hr_lt, _, hr_eq⟩ := hfind.1 r hres
      have heval_eq :
          (findRepM ⟨i, hlt⟩ reps 0 >>= fun found =>
            match found with
            | some r => tickStep >>= fun _ => renameLoopM n (i + 1) reps (out.push r)
            | none =>
                tickStep >>= fun _ =>
                  renameLoopM n (i + 1) (reps.push ⟨i, hlt⟩) (out.push reps.size)).eval
            (eqStepOracle w) =
          (renameLoopM n (i + 1) reps (out.push r)).eval (eqStepOracle w) := by
        rw [FreeM.eval_bind, hres, FreeM.eval_bind]
      have hram_eq :
          ramStepCount w (findRepM ⟨i, hlt⟩ reps 0 >>= fun found =>
            match found with
            | some r => tickStep >>= fun _ => renameLoopM n (i + 1) reps (out.push r)
            | none =>
                tickStep >>= fun _ =>
                  renameLoopM n (i + 1) (reps.push ⟨i, hlt⟩) (out.push reps.size)) =
          ramStepCount w (findRepM ⟨i, hlt⟩ reps 0) + 1 +
            ramStepCount w (renameLoopM n (i + 1) reps (out.push r)) := by
        rw [ramStepCount_bind, hres, ramStepCount_bind, ramStepCount_tickStep, Nat.add_assoc]
      rw [heval_eq, hram_eq]
      have hout_sz' : (out.push r).size = i + 1 := by rw [Array.size_push, hout_sz]
      have hout_lt' : ∀ k, (hk : k < i + 1) → (out.push r)[k]'(hout_sz' ▸ hk) < reps.size := by
        intro k hk
        rw [Array.getElem_push]
        split_ifs with hki
        · exact hout_lt k (by omega)
        · exact hr_lt
      have hout_eq' : ∀ k, (hk : k < i + 1) →
          w ⟨k, by omega⟩ = w (reps[(out.push r)[k]'(hout_sz' ▸ hk)]'(hout_lt' k hk)) := by
        intro k hk
        by_cases hki : k < i
        · have h1 : (out.push r)[k]'(hout_sz' ▸ hk) = out[k]'(hout_sz ▸ hki) := by
            simp only [Array.getElem_push, show k < out.size by omega, ↓reduceDIte]
          simp only [h1]
          exact hout_eq k hki
        · have hkeq : k = i := by omega
          subst hkeq
          have h1 : (out.push r)[k]'(hout_sz' ▸ hk) = r := by
            simp only [Array.getElem_push, show ¬ k < out.size by omega, ↓reduceDIte]
          simp only [h1]
          exact hr_eq
      obtain ⟨hsz, hsig, hlt_all, hrel, hsteps⟩ :=
        ih1 r (by omega) hout_sz' hreps_nodup hout_lt' hout_eq'
      refine ⟨⟨hsz, hsig, hlt_all, hrel⟩, ?_⟩
      have hsub : n - i = (n - (i + 1)) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]
      omega

/-- Specification of `renameUnorderedM`: produces an alphabet-isomorphic integer string in
`[0, σ(w) - 1]` using at most `n * (σ(w) + 2) ≤ n * (n + 2)` RAM steps and equality tests. -/
theorem renameUnorderedM_spec {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α) :
    let renamed := (renameUnorderedM n).eval (eqStepOracle w)
    ∃ hsz : renamed.size = n,
      (∀ k, (hk : k < n) → renamed[k]'(hsz.symm ▸ hk) < distinctCharCount w) ∧
      (∀ j k, (hj : j < n) → (hk : k < n) →
        renamed[j]'(hsz.symm ▸ hj) = renamed[k]'(hsz.symm ▸ hk) ↔ w ⟨j, hj⟩ = w ⟨k, hk⟩) ∧
      ramStepCount w (renameUnorderedM n) ≤ n * (distinctCharCount w + 2) ∧
      eqQueryCount w (renameUnorderedM n) ≤ n * (distinctCharCount w + 2) := by
  have hloop := renameLoopM_spec w 0 #[] #[] (Nat.zero_le n) rfl
    (fun a _ ha => by simp at ha) (fun k hk => by omega) (fun k hk => by omega)
  rcases hloop with ⟨hsz, hsig, hlt, hrel, hsteps⟩
  have hsteps' : ramStepCount w (renameLoopM n 0 #[] #[]) ≤ n * (distinctCharCount w + 2) := by
    simpa only [Nat.sub_zero] using hsteps
  unfold renameUnorderedM
  have hram : ramStepCount w (renameLoopM n 0 #[] #[] >>= fun p => pure p.1) =
      ramStepCount w (renameLoopM n 0 #[] #[]) := by
    rw [ramStepCount_bind, ramStepCount_pure, Nat.add_zero]
  have hq : eqQueryCount w (renameLoopM n 0 #[] #[] >>= fun p => pure p.1) ≤
      n * (distinctCharCount w + 2) :=
    (eqQueryCount_le_ramStepCount w _).trans (hram.le.trans hsteps')
  simp only [FreeM.eval_bind, FreeM.eval_pure]
  exact ⟨hsz, fun k hk => (hlt k (hsz.symm ▸ hk)).trans_le hsig,
    fun j k hj hk => hrel j k (hsz.symm ▸ hj) hj (hsz.symm ▸ hk) hk, hram.le.trans hsteps', hq⟩

/-- Direct `O(n^2)`-time, `O(n)`-space LPnF/LNF + `NN(w, 1)` computation on `w : List ℕ` via
`O(n)` Z-scans (`Cslib.Algorithms.Lean.ZFunction.zArray`), avoiding external axioms. -/
private def zPrefixLcp (a b : List ℕ) : Array ℕ :=
  Cslib.Algorithms.Lean.ZFunction.zArray
    ((a.map some ++ [none] ++ b.map some).toArray)

private theorem getElem_zPrefixLcp (a b : List ℕ) {t : ℕ} (ht : t < b.length) :
    (zPrefixLcp a b).getD (a.length + 1 + t) 0 = List.lcpLen a (b.drop t) := by
  set s := (a.map some ++ [none] ++ b.map some).toArray
  have hsz : a.length + 1 + t < (Cslib.Algorithms.Lean.ZFunction.zArray s).size := by
    rw [Cslib.Algorithms.Lean.ZFunction.size_zArray]
    simp only [s, List.size_toArray, List.length_append, List.length_map, List.length_singleton]
    omega
  rw [zPrefixLcp, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some,
    Cslib.Algorithms.Lean.ZFunction.getElem_zArray]
  have hslist : s.toList = a.map some ++ [none] ++ b.map some := rfl
  rw [hslist]
  have hdrop : (a.map some ++ [none] ++ b.map some).drop (a.length + 1 + t) =
      (b.drop t).map some := by
    rw [show a.map some ++ [none] ++ b.map some = (a.map some ++ [none]) ++ b.map some from rfl,
      List.drop_append]
    have hlen_l : (a.map some ++ [none]).length = a.length + 1 := by simp
    rw [List.drop_eq_nil_of_le (by omega), List.nil_append, hlen_l, Nat.add_sub_cancel_left,
      List.map_drop]
  rw [hdrop]
  have hlcp_some : ∀ (u v : List ℕ),
      List.lcpLen (u.map some ++ none :: b.map some) (v.map some) = List.lcpLen u v := by
    intro u
    induction u with
    | nil =>
      intro v
      cases v with
      | nil => simp [List.lcpLen_nil_right]
      | cons c v => simp [List.lcpLen_cons_cons]
    | cons d u ih =>
      intro v
      cases v with
      | nil => simp [List.lcpLen_nil_right]
      | cons c v =>
        simp only [List.map_cons, List.cons_append, List.lcpLen_cons_cons, Option.some.injEq]
        split_ifs <;> simp [ih]
  simpa only [List.append_assoc, List.singleton_append] using hlcp_some a (b.drop t)

private def maxLoop (arr : Array ℕ) (start stop cur : ℕ) : TimeM ℕ ℕ :=
  if start < stop then
    TimeM.tick 1 >>= fun _ => maxLoop arr (start + 1) stop (max cur (arr.getD start 0))
  else
    pure cur
termination_by stop - start

private theorem maxLoop_time (arr : Array ℕ) (start stop cur : ℕ) :
    (maxLoop arr start stop cur).time = stop - start := by
  fun_induction maxLoop arr start stop cur with
  | case1 start cur h ih => rw [TimeM.time_bind, TimeM.time_tick, ih]; omega
  | case2 start cur h => rw [TimeM.time_pure]; omega

private theorem maxLoop_ret (arr : Array ℕ) (start stop cur : ℕ) :
    (maxLoop arr start stop cur).ret ≥ cur ∧
    (∀ j, start ≤ j → j < stop → arr.getD j 0 ≤ (maxLoop arr start stop cur).ret) ∧
    ((maxLoop arr start stop cur).ret = cur ∨
      ∃ j, start ≤ j ∧ j < stop ∧ (maxLoop arr start stop cur).ret = arr.getD j 0) := by
  fun_induction maxLoop arr start stop cur with
  | case2 start cur h =>
    rw [TimeM.ret_pure]
    exact ⟨le_rfl, fun j hj1 hj2 => by omega, Or.inl rfl⟩
  | case1 start cur h ih =>
    rw [TimeM.ret_bind]
    rcases ih with ⟨hge, hall, hex⟩
    refine ⟨(le_max_left _ _).trans hge, fun j hj1 hj2 => ?_, ?_⟩
    · by_cases hjeq : j = start
      · subst hjeq; exact (le_max_right _ _).trans hge
      · exact hall j (by omega) hj2
    · rcases hex with heq | ⟨j, hj1, hj2, heq⟩
      · rcases max_choice cur (arr.getD start 0) with hm | hm
        · left; omega
        · right; exact ⟨start, le_rfl, h, by omega⟩
      · right; exact ⟨j, by omega, hj2, heq⟩

/-- Compute `LPnF_w[i]` and `LNF_w[i]` for a single 1-based position `i` (`1 ≤ i ≤ n`) using two
linear Z-scans in `O(n)` time and `O(n)` space. -/
private def lpnfLnfAtM (w : List ℕ) (i : ℕ) : TimeM ℕ (ℕ × ℕ) :=
  let suf := w.drop (i - 1)
  let pref := w.take (i - 1)
  let zPrev := zPrefixLcp suf pref
  let zNext := zPrefixLcp suf (w.drop i)
  TimeM.tick (4 * w.length + 2) >>= fun _ =>
    maxLoop zPrev (suf.length + 1) (suf.length + 1 + pref.length) 0 >>= fun a =>
      maxLoop zNext (suf.length + 1) (suf.length + 1 + (w.length - i)) 0 >>= fun b =>
        pure (a, b)

private theorem lpnfLnfAtM_time_le (w : List ℕ) {i : ℕ} (hi : 1 ≤ i) (hil : i ≤ w.length) :
    (lpnfLnfAtM w i).time ≤ 6 * w.length + 2 := by
  unfold lpnfLnfAtM
  simp only [TimeM.time_bind, TimeM.time_tick, maxLoop_time, TimeM.time_pure]
  rw [List.length_take]
  omega

private theorem lpnfLnfAtM_ret (w : List ℕ) {i : ℕ} (hi : 1 ≤ i) (hil : i ≤ w.length) :
    (lpnfLnfAtM w i).ret = (lpnf w i, lnf w i) := by
  unfold lpnfLnfAtM
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  set suf := w.drop (i - 1)
  set pref := w.take (i - 1)
  set zPrev := zPrefixLcp suf pref
  set zNext := zPrefixLcp suf (w.drop i)
  have hsuf_len : suf.length = w.length + 1 - i := by simp [suf]; omega
  have hpref_len : pref.length = i - 1 := by simp [pref]; omega
  have h_lcp_pref : ∀ t, t < pref.length →
      List.lcpLen suf (pref.drop t) ≤ lpnf w i := by
    intro t ht
    set ℓ := List.lcpLen suf (pref.drop t)
    by_cases hℓ0 : ℓ = 0
    · omega
    · have hℓ1 : 1 ≤ ℓ := by omega
      have hℓle : ℓ ≤ suf.length := List.lcpLen_le_length_left _ _
      have htake : suf.take ℓ = (pref.drop t).take ℓ :=
        (List.le_lcpLen_iff.mp (le_refl ℓ)).2.2
      rw [← slice_mem_prefix_iff_le_lpnf w hi hil hℓ1 (by omega)]
      rw [mem_nonemptySubstr_iff_infix]
      refine ⟨slice_ne_nil w hi (by omega) (by omega), ?_⟩
      have hslice_eq : slice w i (i + ℓ - 1) = (pref.drop t).take ℓ := by
        rw [slice_eq_take_drop w hi (by omega), show i + ℓ - 1 + 1 - i = ℓ by omega]
        exact htake
      rw [hslice_eq, slice_one_eq_take]
      exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  have ha_eq :
      (maxLoop zPrev (suf.length + 1) (suf.length + 1 + pref.length) 0).ret = lpnf w i := by
    have ha_spec := maxLoop_ret zPrev (suf.length + 1) (suf.length + 1 + pref.length) 0
    apply le_antisymm
    · rcases ha_spec.2.2 with h0 | ⟨j, hj1, hj2, heq⟩
      · rw [h0]; exact Nat.zero_le _
      · rw [heq]
        set t := j - (suf.length + 1)
        have hj_eq : j = suf.length + 1 + t := by omega
        rw [hj_eq, getElem_zPrefixLcp suf pref (by omega)]
        exact h_lcp_pref t (by omega)
    · by_cases h0 : lpnf w i = 0
      · omega
      · have hℓ1 : 1 ≤ lpnf w i := by omega
        have hℓle := lpnf_le w hi hil
        have hmem := (slice_mem_prefix_iff_le_lpnf w hi hil hℓ1 hℓle).mpr le_rfl
        rw [slice_one_eq_take, mem_nonemptySubstr_iff_infix] at hmem
        rcases hmem.2 with ⟨u, v, huv⟩
        change u ++ slice w i (i + lpnf w i - 1) ++ v = pref at huv
        have hlen_sl : (slice w i (i + lpnf w i - 1)).length = lpnf w i := by
          rw [length_slice w hi (by omega) (by omega)]; omega
        have hlen_uv : u.length + lpnf w i + v.length = pref.length := by
          have := congrArg List.length huv
          rw [List.length_append, List.length_append, hlen_sl] at this
          exact this
        have hu_lt : u.length < pref.length := by omega
        have hle_lcp : lpnf w i ≤ List.lcpLen suf (pref.drop u.length) := by
          rw [List.le_lcpLen_iff]
          refine ⟨by omega, by rw [List.length_drop]; omega, ?_⟩
          have htake_rhs : (pref.drop u.length).take (lpnf w i) = slice w i (i + lpnf w i - 1) := by
            rw [← huv, List.append_assoc, List.drop_left' rfl]
            exact List.take_left' hlen_sl
          rw [htake_rhs, slice_eq_take_drop w hi (by omega)]
          congr 1; omega
        have hbound := ha_spec.2.1 (suf.length + 1 + u.length) (by omega) (by omega)
        rw [getElem_zPrefixLcp suf pref hu_lt] at hbound
        omega
  have h_lcp_next : ∀ t, t < (w.drop i).length →
      List.lcpLen suf ((w.drop i).drop t) ≤ lnf w i := by
    intro t ht
    set ℓ := List.lcpLen suf ((w.drop i).drop t)
    by_cases hℓ0 : ℓ = 0
    · omega
    · have hℓ1 : 1 ≤ ℓ := by omega
      have hℓle : ℓ ≤ suf.length := List.lcpLen_le_length_left _ _
      have htake : suf.take ℓ = ((w.drop i).drop t).take ℓ :=
        (List.le_lcpLen_iff.mp (le_refl ℓ)).2.2
      rw [← slice_mem_suffix_iff_le_lnf w hi hil hℓ1 (by omega)]
      rw [mem_nonemptySubstr_iff_infix]
      refine ⟨slice_ne_nil w hi (by omega) (by omega), ?_⟩
      have hslice_eq : slice w i (i + ℓ - 1) = ((w.drop i).drop t).take ℓ := by
        rw [slice_eq_take_drop w hi (by omega), show i + ℓ - 1 + 1 - i = ℓ by omega]
        exact htake
      rw [hslice_eq, slice_length_eq_drop w (by omega), Nat.add_sub_cancel]
      exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  have hb_eq :
      (maxLoop zNext (suf.length + 1) (suf.length + 1 + (w.length - i)) 0).ret = lnf w i := by
    have hb_spec := maxLoop_ret zNext (suf.length + 1) (suf.length + 1 + (w.length - i)) 0
    apply le_antisymm
    · rcases hb_spec.2.2 with h0 | ⟨j, hj1, hj2, heq⟩
      · rw [h0]; exact Nat.zero_le _
      · rw [heq]
        set t := j - (suf.length + 1)
        have hj_eq : j = suf.length + 1 + t := by omega
        have ht : t < (w.drop i).length := by rw [List.length_drop]; omega
        rw [hj_eq, getElem_zPrefixLcp suf (w.drop i) ht]
        exact h_lcp_next t ht
    · by_cases h0 : lnf w i = 0
      · omega
      · have hℓ1 : 1 ≤ lnf w i := by omega
        have hℓle := lnf_le w hi hil
        have hmem := (slice_mem_suffix_iff_le_lnf w hi hil hℓ1 hℓle).mpr le_rfl
        rw [slice_length_eq_drop w (by omega), Nat.add_sub_cancel,
          mem_nonemptySubstr_iff_infix] at hmem
        rcases hmem.2 with ⟨u, v, huv⟩
        have hlen_sl : (slice w i (i + lnf w i - 1)).length = lnf w i := by
          rw [length_slice w hi (by omega) (by omega)]; omega
        have hlen_uv : u.length + lnf w i + v.length = (w.drop i).length := by
          have := congrArg List.length huv
          rw [List.length_append, List.length_append, hlen_sl] at this
          exact this
        have hu_lt : u.length < (w.drop i).length := by omega
        have hle_lcp : lnf w i ≤ List.lcpLen suf ((w.drop i).drop u.length) := by
          rw [List.le_lcpLen_iff]
          refine ⟨by omega, by rw [List.length_drop]; omega, ?_⟩
          have htake_rhs :
              ((w.drop i).drop u.length).take (lnf w i) = slice w i (i + lnf w i - 1) := by
            rw [← huv, List.append_assoc, List.drop_left' rfl]
            exact List.take_left' hlen_sl
          rw [htake_rhs, slice_eq_take_drop w hi (by omega)]
          congr 1; omega
        have hbound := hb_spec.2.1 (suf.length + 1 + u.length) (by omega)
          (by rw [List.length_drop] at hu_lt; omega)
        rw [getElem_zPrefixLcp suf (w.drop i) hu_lt] at hbound
        omega
  exact Prod.ext ha_eq hb_eq

/-- Compute `(LPnF_w, LNF_w)` and `|Substr^+(w[2..n])| = NN(w, 1)` for `w : List ℕ` in `O(n^2)`
time and `O(n)` space using `n` linear Z-scans. -/
private def buildTablesLoopM (w : List ℕ) (i : ℕ) (aLpnf aLnf : Array ℕ) (nn1Acc : ℕ) :
    TimeM ℕ (Array ℕ × Array ℕ × ℕ) :=
  if i ≤ w.length then
    lpnfLnfAtM w i >>= fun pq =>
      let contrib := if i ≥ 2 then (w.length + 1 - i) - pq.2 else 0
      buildTablesLoopM w (i + 1) (aLpnf.push pq.1) (aLnf.push pq.2) (nn1Acc + contrib)
  else
    pure (aLpnf, aLnf, nn1Acc)
termination_by w.length + 1 - i

private theorem card_suffSubstr_step {α : Type*} [DecidableEq α] (w : List α) {i : ℕ}
    (hi : 1 ≤ i) (hil : i ≤ w.length) :
    (suffSubstr w i).card = (suffSubstr w (i + 1)).card + (w.length + 1 - i - lnf w i) := by
  have hsub : suffSubstr w (i + 1) ⊆ suffSubstr w i := by
    intro s hs
    unfold suffSubstr at hs ⊢
    rw [mem_nonemptySubstr_iff_infix] at hs ⊢
    refine ⟨hs.1, hs.2.trans ?_⟩
    by_cases hi1 : i + 1 ≤ w.length
    · rw [slice_length_eq_drop w (by omega), slice_length_eq_drop w hi]
      have hdrop : w.drop i = (w.drop (i - 1)).drop 1 := by rw [List.drop_drop]; congr 1; omega
      rw [Nat.add_sub_cancel, hdrop]
      exact (List.drop_suffix 1 _).isInfix
    · rw [slice_of_gt w (by omega)]
      exact List.nil_prefix.isInfix
  rw [← Finset.card_sdiff_add_card_eq_card hsub, Nat.add_comm]
  congr 1
  have hdiff :
      suffSubstr w i \ suffSubstr w (i + 1) =
        (Finset.Icc (lnf w i + 1) (w.length + 1 - i)).image fun ℓ => slice w i (i + ℓ - 1) := by
    ext s
    rw [mem_sdiff, mem_image]
    constructor
    · rintro ⟨hs1, hs2⟩
      unfold suffSubstr at hs1
      rw [mem_nonemptySubstr_iff] at hs1
      rcases hs1 with ⟨a, b, ha, hab, hb, rfl⟩
      have hlen_suf : (slice w i w.length).length = w.length + 1 - i := by
        rw [length_slice w hi hil le_rfl]
      have hb' : b ≤ w.length + 1 - i := by omega
      have ha1 : a = 1 := by
        by_contra hane
        apply hs2
        unfold suffSubstr
        rw [mem_nonemptySubstr_iff]
        have hi1 : i + 1 ≤ w.length := by omega
        have hlen_suf2 : (slice w (i + 1) w.length).length = w.length - i := by
          rw [length_slice w (by omega) hi1 le_rfl]; omega
        refine ⟨a - 1, b - 1, by omega, by omega, by omega, ?_⟩
        rw [slice_slice w (by omega) hi1 le_rfl (by omega) (by omega) (by omega),
          slice_slice w hi hil le_rfl ha hab (by omega)]
        congr 1 <;> omega
      subst ha1
      have hslice_eq : slice (slice w i w.length) 1 b = slice w i (i + b - 1) := by
        rw [slice_slice w hi hil le_rfl le_rfl hab (by omega)]
        rw [Nat.add_sub_cancel]
      rw [hslice_eq] at hs2 ⊢
      refine ⟨b, mem_Icc.mpr ⟨?_, hb'⟩, rfl⟩
      have hnot := mt (slice_mem_suffix_iff_le_lnf w hi hil hab hb').mpr hs2
      omega
    · rintro ⟨ℓ, hℓ, rfl⟩
      rw [mem_Icc] at hℓ
      have hℓ1 : 1 ≤ ℓ := by omega
      refine ⟨?_, mt (slice_mem_suffix_iff_le_lnf w hi hil hℓ1 hℓ.2).mp (by omega)⟩
      unfold suffSubstr
      rw [mem_nonemptySubstr_iff]
      have hlen_suf : (slice w i w.length).length = w.length + 1 - i := by
        rw [length_slice w hi hil le_rfl]
      refine ⟨1, ℓ, le_rfl, hℓ1, by omega, ?_⟩
      rw [slice_slice w hi hil le_rfl le_rfl hℓ1 (by omega), Nat.add_sub_cancel]
  rw [hdiff, Finset.card_image_of_injOn]
  · rw [Nat.card_Icc]
    have := lnf_le w hi hil
    omega
  · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
    rw [mem_coe, mem_Icc] at hℓ₁ hℓ₂
    have hlen := congrArg List.length heq
    rw [length_slice w hi (by omega) (by omega), length_slice w hi (by omega) (by omega)] at hlen
    omega

private theorem buildTablesLoopM_spec (w : List ℕ) (i : ℕ) (aLpnf aLnf : Array ℕ) (nn1Acc : ℕ)
    (hi1 : 1 ≤ i) (hi : i ≤ w.length + 1)
    (h1 : aLpnf.toList = (lpnfTable w).take (i - 1))
    (h2 : aLnf.toList = (lnfTable w).take (i - 1)) :
    let r := (buildTablesLoopM w i aLpnf aLnf nn1Acc).ret
    r.1.toList = lpnfTable w ∧
    r.2.1.toList = lnfTable w ∧
    r.2.2 = nn1Acc + (if i ≤ 2 then (suffSubstr w 2).card else (suffSubstr w i).card) ∧
    (buildTablesLoopM w i aLpnf aLnf nn1Acc).time ≤ (w.length + 1 - i) * (6 * w.length + 2) := by
  fun_induction buildTablesLoopM w i aLpnf aLnf nn1Acc with
  | case2 i aLpnf aLnf nn1Acc hni =>
    have hieq : i = w.length + 1 := by omega
    subst hieq
    rw [TimeM.ret_pure, TimeM.time_pure]
    have htake1 : (lpnfTable w).take w.length = lpnfTable w := by
      rw [← length_lpnfTable w, List.take_length]
    have htake2 : (lnfTable w).take w.length = lnfTable w := by
      rw [← length_lnfTable w, List.take_length]
    refine ⟨by simpa [htake1] using h1, by simpa [htake2] using h2, ?_, Nat.zero_le _⟩
    split_ifs with hle2
    · have hempty : suffSubstr w 2 = ∅ := by
        unfold suffSubstr; rw [slice_of_gt w (by omega), nonemptySubstr_nil]
      rw [hempty, card_empty, Nat.add_zero]
    · have hempty : suffSubstr w (w.length + 1) = ∅ := by
        unfold suffSubstr; rw [slice_of_gt w (by omega), nonemptySubstr_nil]
      rw [hempty, card_empty, Nat.add_zero]
  | case1 i aLpnf aLnf nn1Acc hil ih =>
    rw [TimeM.ret_bind, TimeM.time_bind]
    have hret_at := lpnfLnfAtM_ret w hi1 hil
    have htime_at := lpnfLnfAtM_time_le w hi1 hil
    have h1' : (aLpnf.push (lpnfLnfAtM w i).ret.1).toList = (lpnfTable w).take i := by
      rw [Array.toList_push, h1, hret_at, show i = (i - 1) + 1 by omega, List.take_add_one,
        List.getElem?_eq_getElem (by rw [length_lpnfTable]; omega), Option.toList_some,
        getElem_lpnfTable, show i - 1 + 1 = i by omega]
    have h2' : (aLnf.push (lpnfLnfAtM w i).ret.2).toList = (lnfTable w).take i := by
      rw [Array.toList_push, h2, hret_at, show i = (i - 1) + 1 by omega, List.take_add_one,
        List.getElem?_eq_getElem (by rw [length_lnfTable]; omega), Option.toList_some,
        getElem_lnfTable, show i - 1 + 1 = i by omega]
    obtain ⟨hr1, hr2, hr3, htime_rec⟩ := ih (lpnfLnfAtM w i).ret (by omega) (by omega) h1' h2'
    dsimp only at hr1 hr2 hr3 htime_rec ⊢
    simp only [dite_eq_ite] at hr1 hr2 hr3 htime_rec
    refine ⟨hr1, hr2, ?_, ?_⟩
    · rw [hr3, hret_at]
      dsimp only
      by_cases hi2 : i = 1
      · subst hi2
        simp only [Nat.not_succ_le_self, ↓reduceIte, Nat.add_zero, show (1 : ℕ) + 1 ≤ 2 by omega,
          show (1 : ℕ) ≤ 2 by omega]
      · have hge2 : 2 ≤ i := by omega
        have hstep := card_suffSubstr_step w hi1 hil
        by_cases hi_eq2 : i = 2
        · subst hi_eq2
          simp only [le_refl, ↓reduceIte, show ¬ (3 ≤ 2) by omega]
          omega
        · simp only [hge2, ↓reduceIte, show ¬ (i + 1 ≤ 2) by omega, show ¬ (i ≤ 2) by omega]
          omega
    · have hsub : w.length + 1 - i = (w.length + 1 - (i + 1)) + 1 := by omega
      calc
        (lpnfLnfAtM w i).time +
            (buildTablesLoopM w (i + 1) (aLpnf.push (lpnfLnfAtM w i).ret.1)
              (aLnf.push (lpnfLnfAtM w i).ret.2)
              (nn1Acc + if i ≥ 2 then w.length + 1 - i - (lpnfLnfAtM w i).ret.2 else 0)).time
          ≤ (6 * w.length + 2) + (w.length + 1 - (i + 1)) * (6 * w.length + 2) :=
              Nat.add_le_add htime_at htime_rec
        _ = (w.length + 1 - i) * (6 * w.length + 2) := by
              rw [hsub, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Unconditional `O(n^2)`-time, `O(n)`-space LPnF/LNF + `NN(w, 1)` preprocessor on `List ℕ`. -/
def quadraticPreprocM (w : List ℕ) : TimeM ℕ NonCrossingPreprocOut :=
  buildTablesLoopM w 1 #[] #[] 0 >>= fun rW =>
    buildTablesLoopM w.reverse 1 #[] #[] 0 >>= fun rR =>
      pure ⟨rW.1, rW.2.1, rR.1, rR.2.1, rW.2.2⟩

theorem quadraticPreprocM_valid :
    IsValidNonCrossingPreproc quadraticPreprocM fun n => 12 * n * n + 4 * n := by
  intro w
  unfold quadraticPreprocM
  simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
  have h1 := buildTablesLoopM_spec w 1 #[] #[] 0 le_rfl (by omega) (by simp) (by simp)
  have h2 := buildTablesLoopM_spec w.reverse 1 #[] #[] 0 le_rfl (by omega) (by simp) (by simp)
  refine ⟨h1.1, h1.2.1, h2.1, h2.2.1, fun hw => ?_, ?_⟩
  · rw [h1.2.2.1]
    simp only [Nat.one_le_ofNat, ↓reduceIte, Nat.zero_add]
    rw [nonCrossingCount_eq_card_union w le_rfl hw]
    have hp0 : prefSubstr w 0 = ∅ := by
      unfold prefSubstr; rw [slice_of_gt w Nat.zero_lt_one, nonemptySubstr_nil]
    rw [Nat.sub_self, hp0, empty_union]
  · have ht1 := h1.2.2.2
    have ht2 := h2.2.2.2
    rw [List.length_reverse] at ht2
    simp only [Nat.add_sub_cancel] at ht1 ht2
    nlinarith

/-- **Unconditional equality-testing algorithm** for Corollary `coro:N-general-unordered-upper`:
renames the input string via `renameUnorderedM` in `O(n * σ) ⊆ O(n^2)` equality tests, runs
`quadraticPreprocM` and Algorithm 3 on the integer string, and returns `[NN(w, 1), ..., NN(w, n)]`
in `O(n^2)` total RAM time and `O(n)` space. -/
def computeNonCrossingUnorderedM (n : ℕ) : FreeM (EqStepOp n) (Array ℕ) :=
  renameUnorderedM n >>= fun renamed =>
    liftTimeM (computeNonCrossingViaPreprocM quadraticPreprocM renamed.toList)

/-- **Corollary `coro:N-general-unordered-upper` (unconditional)** (`main.tex:1061-1071`):
over any general unordered alphabet in the equality-testing model, all values `NN(w, k)`
(`1 ≤ k ≤ n`) can be computed in `O(n^2)` time, `O(n * σ) ⊆ O(n^2)` equality tests, and
`O(n)` space. -/
theorem coro_N_general_unordered_upper {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α) :
    ((computeNonCrossingUnorderedM n).eval (eqStepOracle w)).toList =
      allNonCrossingCounts (List.ofFn w) ∧
    eqQueryCount w (computeNonCrossingUnorderedM n) ≤ n * (distinctCharCount w + 2) ∧
    ramStepCount w (computeNonCrossingUnorderedM n) ≤ 13 * n * n + 7 * n + 1 := by
  unfold computeNonCrossingUnorderedM
  obtain ⟨hsz, _, hrel, hram_ren, hq_ren⟩ := renameUnorderedM_spec w
  set renamed := (renameUnorderedM n).eval (eqStepOracle w)
  have hlen : (List.ofFn w).length = renamed.toList.length := by
    rw [List.length_ofFn, Array.length_toList, hsz]
  have hrel_list : ∀ (i j : ℕ) (hi : i < (List.ofFn w).length) (hj : j < (List.ofFn w).length),
      (List.ofFn w)[i]'hi = (List.ofFn w)[j]'hj ↔
        renamed.toList[i]'(hlen ▸ hi) = renamed.toList[j]'(hlen ▸ hj) := by
    intro i j hi hj
    rw [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn, Array.getElem_toList]
    exact (hrel i j hi hj).symm
  obtain ⟨hret, htime⟩ := theo_N_from_LPnF quadraticPreprocM_valid renamed.toList
  have hsig_le : distinctCharCount w ≤ n := by
    unfold distinctCharCount
    calc
      (Finset.univ.image w).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [FreeM.eval_bind, eval_liftTimeM, hret]
    refine List.ext_getElem (by rw [length_allNonCrossingCounts, length_allNonCrossingCounts, hlen])
      fun i h1 h2 => ?_
    rw [getElem_allNonCrossingCounts, getElem_allNonCrossingCounts]
    rw [length_allNonCrossingCounts] at h1
    exact (nonCrossingCount_eq_of_eq_rel hlen hrel_list (by omega) (by omega)).symm
  · rw [eqQueryCount_bind, eqQueryCount_liftTimeM, Nat.add_zero]
    exact hq_ren
  · rw [ramStepCount_bind, ramStepCount_liftTimeM]
    have hrl : renamed.toList.length = n := by rw [Array.length_toList, hsz]
    rw [hrl] at htime
    nlinarith

/-- **Corollary `coro:N-general-unordered-upper` (via linear-time integer preprocessor)**
(`main.tex:1068-1070`): composing `renameUnorderedM` with any `O(n)`-time LPnF/LNF preprocessor
on `List ℕ` yields an `O(n * σ + n) ⊆ O(n^2)` equality-testing algorithm for all `NN(w, k)`. -/
theorem coro_N_general_unordered_from_linear {n : ℕ} {α : Type*} [DecidableEq α]
    {preproc : List ℕ → TimeM ℕ NonCrossingPreprocOut} {C C₀ : ℕ}
    (hpre : IsValidNonCrossingPreproc preproc fun m => C * m + C₀) (w : Fin n → α) :
    let alg : FreeM (EqStepOp n) (Array ℕ) :=
      renameUnorderedM n >>= fun renamed =>
        liftTimeM (computeNonCrossingViaPreprocM preproc renamed.toList)
    (alg.eval (eqStepOracle w)).toList = allNonCrossingCounts (List.ofFn w) ∧
    eqQueryCount w alg ≤ n * (distinctCharCount w + 2) ∧
    ramStepCount w alg ≤ n * (distinctCharCount w + 2) + (C + 1) * n + (C₀ + 1) := by
  intro alg
  obtain ⟨hsz, _, hrel, hram_ren, hq_ren⟩ := renameUnorderedM_spec w
  set renamed := (renameUnorderedM n).eval (eqStepOracle w)
  have hlen : (List.ofFn w).length = renamed.toList.length := by
    rw [List.length_ofFn, Array.length_toList, hsz]
  have hrel_list : ∀ (i j : ℕ) (hi : i < (List.ofFn w).length) (hj : j < (List.ofFn w).length),
      (List.ofFn w)[i]'hi = (List.ofFn w)[j]'hj ↔
        renamed.toList[i]'(hlen ▸ hi) = renamed.toList[j]'(hlen ▸ hj) := by
    intro i j hi hj
    rw [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn, Array.getElem_toList]
    exact (hrel i j hi hj).symm
  obtain ⟨hret, htime⟩ := theo_N_linearly_sortable hpre renamed.toList
  have hrl : renamed.toList.length = n := by rw [Array.length_toList, hsz]
  rw [hrl] at htime
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [alg]
    rw [FreeM.eval_bind, eval_liftTimeM, hret]
    refine List.ext_getElem (by rw [length_allNonCrossingCounts, length_allNonCrossingCounts, hlen])
      fun i h1 h2 => ?_
    rw [getElem_allNonCrossingCounts, getElem_allNonCrossingCounts]
    rw [length_allNonCrossingCounts] at h1
    exact (nonCrossingCount_eq_of_eq_rel hlen hrel_list (by omega) (by omega)).symm
  · dsimp only [alg]
    rw [eqQueryCount_bind, eqQueryCount_liftTimeM, Nat.add_zero]
    exact hq_ren
  · dsimp only [alg]
    rw [ramStepCount_bind, ramStepCount_liftTimeM]
    dsimp only [renamed] at htime
    omega

end Papers.arxiv_2506_22728
