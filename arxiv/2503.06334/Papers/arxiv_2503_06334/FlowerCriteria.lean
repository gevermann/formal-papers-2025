module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Stephenson, "A discrete Schwarzian
   derivative via circle packing", arXiv:2503.06334, https://arxiv.org/abs/2503.06334. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06334.FlowerLayout
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# General Un-branched Flowers, Univalence Criteria, and Branched Flowers

Formalization of Sections 4.4.5–4.6 of Kenneth Stephenson's "A discrete Schwarzian derivative via
circle packing" (`arXiv:2503.06334`): inductive flower-continuant radius formulas (`E:sqrs`,
`E:ftnl`, `E:qr`, `E:rur`, `E:2srR`), Theorem 4.5 and (`E:final3`),
Observations (i)–(v) (shift/reversal invariance, `ℚ(√3)`-rationality, nested `flowerU` identities
`E:mus`, parameter spaces `\ccV_n`, `\ccC`, `\ccF_n`, `\ccU_n`), Theorem 4.6
with conditions `(A)` and `(B)`, and Section 4.6 branched flowers (explicit admissible branched
5-flower and degenerate branched 4-flower limit). Verified under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_06334

open Complex OnePoint Set SphericalPacking

/-! ### Private Helpers -/

private lemma finNext_eq_mk {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (k : ℕ) (hk : k < n)
    (h : (i.1 + 1) % n = k) : finNext hn i = ⟨k, hk⟩ := by ext; rw [finNext_val, h]
private lemma finPrev_eq_mk {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (k : ℕ) (hk : k < n)
    (h : (i.1 + n - 1) % n = k) : finPrev hn i = ⟨k, hk⟩ := by ext; rw [finPrev_val, h]
private lemma finShift_cancel {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (i : Fin n) :
    finShift hn k (finShift hn (n - k % n) i) = i := by
  ext; simp only [finShift_val, Nat.mod_add_mod]
  have hlt : k % n < n := Nat.mod_lt k (by omega); have hdiv := Nat.div_add_mod k n
  rw [show i.1 + (n - k % n) + k = i.1 + (k / n + 1) * n by
      rw [add_mul, one_mul, mul_comm (k / n) n]; omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
private lemma list_getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (h1 : i < l₁.length) (h2 : i < l₂.length) : l₁[i]'h1 = l₂[i]'h2 := by subst h; rfl
private lemma flowerComplete_getElem_last_eq (xs : List ℝ) :
    (flowerComplete xs)[xs.length + 2]'(by simp) = flowerC xs / Real.sqrt 3 := by
  simp [flowerComplete_def]
private lemma flowerComplete_getElem_mid_eq (xs : List ℝ) {i : ℕ} (hi0 : 1 ≤ i)
    (hi : i ≤ xs.length) :
    (flowerComplete xs)[i]'(by simp; omega) = xs[i - 1]'(by omega) := by
  have h : (flowerComplete xs)[i]? = xs[i - 1]? := by
    rw [flowerComplete_def, List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp; omega)]; simp
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by omega)] at h
  exact Option.some.inj h

/-! ### Part 1: Parameter-Vector Bridges (§4.4.5) -/

/-- The `n - 3` independent parameters `[u₁, …, u_{n-3}]` extracted from `u : Fin n → ℝ`. -/
def flowerParams {n : ℕ} (hn : 4 ≤ n) (u : Fin n → ℝ) : List ℝ :=
  List.ofFn fun i : Fin (n - 3) ↦ u ⟨i.1 + 1, by omega⟩
theorem flowerParams_def {n : ℕ} (hn : 4 ≤ n) (u : Fin n → ℝ) :
    flowerParams hn u = List.ofFn fun i : Fin (n - 3) ↦ u ⟨i.1 + 1, by omega⟩ := by rfl
@[simp] theorem flowerParams_length {n : ℕ} (hn : 4 ≤ n) (u : Fin n → ℝ) :
    (flowerParams hn u).length = n - 3 := by simp [flowerParams_def]
@[simp] theorem flowerParams_getElem {n : ℕ} (hn : 4 ≤ n) (u : Fin n → ℝ) (i : ℕ)
    (hi : i < (flowerParams hn u).length) :
    (flowerParams hn u)[i] = u ⟨i + 1, by have := flowerParams_length hn u; omega⟩ := by
  simp [flowerParams_def]
theorem flowerParams_ne_nil {n : ℕ} (hn : 4 ≤ n) (u : Fin n → ℝ) : flowerParams hn u ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, flowerParams_length]; omega

/-- Full list `[u₀, …, u_{n-1}]` associated to `u : Fin n → ℝ`. -/
def flowerUList {n : ℕ} (_hn : 4 ≤ n) (u : Fin n → ℝ) : List ℝ := List.ofFn u
theorem flowerUList_def {n : ℕ} (hn : 4 ≤ n) (u : Fin n → ℝ) :
    flowerUList hn u = List.ofFn u := by rfl
@[simp] theorem flowerUList_length {n : ℕ} (hn : 4 ≤ n) (u : Fin n → ℝ) :
    (flowerUList hn u).length = n := by simp [flowerUList_def]
@[simp] theorem flowerUList_getElem {n : ℕ} (hn : 4 ≤ n) (u : Fin n → ℝ) (i : ℕ)
    (hi : i < (flowerUList hn u).length) :
    (flowerUList hn u)[i] = u ⟨i, by have := flowerUList_length hn u; omega⟩ := by
  simp [flowerUList_def]
theorem flowerUList_injective {n : ℕ} (hn : 4 ≤ n) : Function.Injective (flowerUList hn) := by
  intro u v h; ext i; have hi : i.1 < (flowerUList hn u).length := by simp [i.2]
  simpa [flowerUList_def, List.getElem?_eq_getElem hi] using
    congr_arg (fun l : List ℝ ↦ l[i.1]?) h

/-- Cyclic shift of `u : Fin n → ℝ`, shifting coordinate `k` to index `0`. -/
def cyclicShiftU {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  fun i ↦ u (finShift hn k i)
theorem cyclicShiftU_def {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ) (k : ℕ) :
    cyclicShiftU hn u k = fun i ↦ u (finShift hn k i) := by rfl
@[simp] theorem cyclicShiftU_apply {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    cyclicShiftU hn u k i = u (finShift hn k i) := by rfl
@[simp] theorem cyclicShiftU_zero {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ) :
    cyclicShiftU hn u 0 = u := by ext i; simp
theorem cyclicShiftU_add {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ) (k₁ k₂ : ℕ) :
    cyclicShiftU hn (cyclicShiftU hn u k₁) k₂ = cyclicShiftU hn u (k₂ + k₁) := by
  ext i; simp only [cyclicShiftU_apply]; congr 1; ext
  simp [finShift_val, Nat.mod_add_mod, add_assoc]

/-- Reversal `i ↦ u (n - 1 - i)` of `u : Fin n → ℝ`. -/
def reverseU {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ) : Fin n → ℝ := fun i ↦ u (finRev hn i)
theorem reverseU_def {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ) :
    reverseU hn u = fun i ↦ u (finRev hn i) := by rfl
@[simp] theorem reverseU_apply {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ) (i : Fin n) :
    reverseU hn u i = u (finRev hn i) := by rfl
@[simp] theorem reverseU_reverseU {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ) :
    reverseU hn (reverseU hn u) = u := by ext i; simp

theorem flowerUList_cyclicShiftU {n : ℕ} (hn : 4 ≤ n) (u : Fin n → ℝ) (k : ℕ) :
    flowerUList hn (cyclicShiftU (by omega) u k) = (flowerUList hn u).rotate k := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  rw [flowerUList_getElem, cyclicShiftU_apply, List.getElem_rotate, flowerUList_getElem]
  congr 1; ext; simp [finShift_val]
theorem flowerUList_reverseU {n : ℕ} (hn : 4 ≤ n) (u : Fin n → ℝ) :
    flowerUList hn (reverseU (by omega) u) = (flowerUList hn u).reverse := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  rw [flowerUList_getElem, reverseU_apply, List.getElem_reverse, flowerUList_getElem]
  congr 1; ext; simp [finRev_val]
theorem flowerParams_eq_tail_take {n : ℕ} (hn : 4 ≤ n) (u : Fin n → ℝ) :
    flowerParams hn u = (flowerUList hn u).tail.take (n - 3) := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
  rw [flowerParams_getElem, List.getElem_take, List.getElem_tail, flowerUList_getElem]
theorem flowerParams_cyclicShiftU_one {n : ℕ} (hn : 4 ≤ n) (u : Fin n → ℝ) :
    flowerParams hn (cyclicShiftU (by omega) u 1) =
      (flowerParams hn u).tail ++ [u ⟨n - 2, by omega⟩] := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
  rw [flowerParams_length] at h1; rw [flowerParams_getElem, cyclicShiftU_apply]
  by_cases hi : i < n - 4
  · rw [List.getElem_append_left (by simp; omega), List.getElem_tail, flowerParams_getElem]
    congr 1; ext; simp [finShift_val, Nat.mod_eq_of_lt (by omega : i + 1 + 1 < n)]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_tail, flowerParams_length, List.getElem_singleton]
    congr 1; ext; simp [finShift_val, show i = n - 4 by omega, show n - 4 + 1 + 1 = n - 2 by omega,
      Nat.mod_eq_of_lt (by omega : n - 2 < n)]

private lemma flowerUList_eq_flowerComplete_of_ends {n : ℕ} (hn : 4 ≤ n) (p : Fin n → ℝ)
    (h0 : p ⟨0, by omega⟩ = (flowerComplete (flowerParams hn p))[0]'(by simp))
    (hpen : p ⟨n - 2, by omega⟩ =
      (flowerComplete (flowerParams hn p))[(flowerParams hn p).length + 1]'(by simp))
    (hlast : p ⟨n - 1, by omega⟩ =
      (flowerComplete (flowerParams hn p))[(flowerParams hn p).length + 2]'(by simp)) :
    flowerUList hn p = flowerComplete (flowerParams hn p) := by
  have hlen : (flowerParams hn p).length = n - 3 := flowerParams_length hn p
  refine List.ext_getElem (by simp [hlen]; omega) fun i h1 h2 ↦ ?_
  have hi : i < n := by simpa using h1
  rw [flowerUList_getElem]
  by_cases hi0 : i = 0
  · subst hi0; exact h0
  · by_cases hipen : i = n - 2
    · subst hipen; simpa [hlen, show n - 3 + 1 = n - 2 by omega] using hpen
    · by_cases hilast : i = n - 1
      · subst hilast; simpa [hlen, show n - 3 + 2 = n - 1 by omega] using hlast
      · rw [flowerComplete_getElem_mid_eq _ (by omega) (by rw [hlen]; omega),
          flowerParams_getElem hn p (i - 1) (by rw [hlen]; omega)]
        congr 1; ext; dsimp; omega

/-! ### Part 2: Inductive Radius Formulas and Final-Three Labels -/

/-- Quasi-recursive normalized radius relation for `3 ≤ j ≤ n - 1`. -/
theorem normRad_recurrence_qr {n : ℕ} (hn : 4 ≤ n) {F : ClosedFlower n (by omega)}
    (hF : F.IsUnbranched) {j : ℕ} (hj1 : 3 ≤ j) (hj2 : j ≤ n - 1) :
    1 / Real.sqrt (F.normRad ⟨j, by omega⟩) =
      Real.sqrt 3 * F.uParam ⟨j - 1, by omega⟩ / Real.sqrt (F.normRad ⟨j - 1, by omega⟩) -
        1 / Real.sqrt (F.normRad ⟨j - 2, by omega⟩) := by
  have hmid := ClosedFlower.uParam_mid_of_isUnbranched hF (j := j - 1) (by omega) (by omega)
  have hr0 := ClosedFlower.normRad_pos hF ⟨j - 2, by omega⟩ (by dsimp; omega)
  have hr1 := ClosedFlower.normRad_pos hF ⟨j - 1, by omega⟩ (by dsimp; omega)
  have hr2 := ClosedFlower.normRad_pos hF ⟨j, by omega⟩ (by dsimp; omega)
  rw [show (⟨j - 1 + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ by ext; simp; omega,
    show (⟨j - 1 - 1, by omega⟩ : Fin n) = ⟨j - 2, by omega⟩ by ext; simp; omega,
    Real.sqrt_div hr1.le, Real.sqrt_div hr1.le] at hmid
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hs0 : Real.sqrt (F.normRad ⟨j - 2, by omega⟩) ≠ 0 := by positivity
  have hs1 : Real.sqrt (F.normRad ⟨j - 1, by omega⟩) ≠ 0 := by positivity
  have hs2 : Real.sqrt (F.normRad ⟨j, by omega⟩) ≠ 0 := by positivity
  field_simp [h3, hs0, hs1, hs2] at hmid ⊢; linarith

/-- Mid-petal parameter formula in terms of adjacent normalized radii for `2 ≤ j ≤ n - 2`. -/
theorem uParam_eq_sqrt_ratio_rur {n : ℕ} (hn : 4 ≤ n) {F : ClosedFlower n (by omega)}
    (hF : F.IsUnbranched) {j : ℕ} (hj1 : 2 ≤ j) (hj2 : j ≤ n - 2) :
    F.uParam ⟨j, by omega⟩ =
      (Real.sqrt (F.normRad ⟨j, by omega⟩ / F.normRad ⟨j - 1, by omega⟩) +
        Real.sqrt (F.normRad ⟨j, by omega⟩ / F.normRad ⟨j + 1, by omega⟩)) / Real.sqrt 3 := by
  rw [ClosedFlower.uParam_mid_of_isUnbranched hF (j := j) (by omega) (by omega), add_comm]

/-- Adjacent tangency-point displacement formula for `1 ≤ j ≤ n - 2`. -/
theorem delta_eq_two_mul_sqrt_prod {n : ℕ} (hn : 4 ≤ n) {F : ClosedFlower n (by omega)}
    (hF : F.IsUnbranched) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ n - 2) :
    F.normTang ⟨j + 1, by omega⟩ - F.normTang ⟨j, by omega⟩ =
      2 * Real.sqrt (F.normRad ⟨j, by omega⟩ * F.normRad ⟨j + 1, by omega⟩) :=
  ClosedFlower.normTang_succ_sub hF hj1 (by omega)

private lemma take_succ_eq_append {xs : List ℝ} {k : ℕ} (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]; simp

private lemma dropLast_take_succ {xs : List ℝ} {k : ℕ} (hk : k + 1 ≤ xs.length) :
    (xs.take (k + 1)).dropLast = xs.take k := by
  rw [List.dropLast_eq_take, List.length_take, Nat.min_eq_left hk, Nat.add_sub_cancel,
    List.take_take, Nat.min_eq_left (Nat.le_succ k)]

private lemma inv_sqrt_normRad_eq_flowerC_all {n : ℕ} (hn : 4 ≤ n) {F : ClosedFlower n (by omega)}
    (hF : F.IsUnbranched) : ∀ {j : ℕ} (_hj1 : 1 ≤ j) (hj2 : j ≤ n - 2),
      1 / Real.sqrt (F.normRad ⟨j, by omega⟩) =
        flowerC ((flowerParams hn F.uParam).take (j - 1)) := by
  set xs := flowerParams hn F.uParam; intro j
  induction j using Nat.strong_induction_on with | ind j ih =>
  intro hj1 hj2; match j with
  | 0 => omega
  | 1 => simp [ClosedFlower.normRad_one]
  | 2 =>
    have h2 := (ClosedFlower.normTang_two_of_isUnbranched hF).2
    have hu1 := (ClosedFlower.isAdmissible_iff_uParam_pos F).mp hF.isAdmissible ⟨1, by omega⟩
    have htake : xs.take 1 = [F.uParam ⟨1, by omega⟩] := by
      rw [take_succ_eq_append (by simp [xs]; omega)]; simp [xs]
    rw [show 2 - 1 = 1 by rfl, htake, flowerC_one, h2, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hu1.le, one_div_one_div]
  | k + 3 =>
    have hqr := normRad_recurrence_qr hn hF (j := k + 3) (by omega) (by omega)
    have hih1 := ih (k + 2) (by omega) (by omega) (by omega)
    have hih2 := ih (k + 1) (by omega) (by omega) (by omega)
    have hne : xs.take (k + 1) ≠ [] := by rw [← List.length_pos_iff_ne_nil]; simp [xs]; omega
    rw [show k + 3 - 1 = k + 2 by omega, take_succ_eq_append (by simp [xs]; omega),
      flowerC_append_singleton hne, dropLast_take_succ (by simp [xs]; omega),
      flowerParams_getElem hn F.uParam (k + 1) (by simp; omega)]
    rw [show k + 2 - 1 = k + 1 by omega] at hih1; rw [show k + 1 - 1 = k by omega] at hih2
    rw [hqr, show (⟨k + 3 - 1, by omega⟩ : Fin n) = ⟨k + 2, by omega⟩ from rfl,
      show (⟨k + 3 - 2, by omega⟩ : Fin n) = ⟨k + 1, by omega⟩ from rfl,
      mul_div_assoc, ← mul_one_div, hih1, hih2]; ring

/-- Reciprocal square-root radius formula and flower-continuant positivity for `2 ≤ j ≤ n - 2`. -/
theorem inv_sqrt_normRad_eq_flowerC {n : ℕ} (hn : 4 ≤ n) {F : ClosedFlower n (by omega)}
    (hF : F.IsUnbranched) {j : ℕ} (hj1 : 2 ≤ j) (hj2 : j ≤ n - 2) :
    1 / Real.sqrt (F.normRad ⟨j, by omega⟩) = flowerC ((flowerParams hn F.uParam).take (j - 1)) ∧
      0 < flowerC ((flowerParams hn F.uParam).take (j - 1)) := by
  have heq := inv_sqrt_normRad_eq_flowerC_all hn hF (by omega : 1 ≤ j) hj2
  have hpos := ClosedFlower.normRad_pos hF ⟨j, by omega⟩ (by dsimp; omega)
  exact ⟨heq, by rw [← heq]; positivity⟩

/-- Every un-branched `n`-flower satisfies the flower-continuant positivity constraints. -/
theorem flowerCTailPos_of_isUnbranched {n : ℕ} (hn : 4 ≤ n) {F : ClosedFlower n (by omega)}
    (hF : F.IsUnbranched) : flowerCTailPos (flowerParams hn F.uParam) := by
  rw [flowerCTailPos_def]; intro k hk; rw [flowerParams_length] at hk
  cases k with
  | zero => simp
  | succ m => exact (inv_sqrt_normRad_eq_flowerC hn hF (j := m + 2) (by omega) (by omega)).2

private lemma normTang_eq_sum_inv_flowerC {n : ℕ} (hn : 4 ≤ n) {F : ClosedFlower n (by omega)}
    (hF : F.IsUnbranched) : ∀ {j : ℕ} (_hj1 : 1 ≤ j) (hj2 : j ≤ n - 2),
      F.normTang ⟨j, by omega⟩ = ∑ m ∈ Finset.range (j - 1),
        2 / (flowerC ((flowerParams hn F.uParam).take m) *
          flowerC ((flowerParams hn F.uParam).take (m + 1))) := by
  intro j; induction j with
  | zero => intro h; omega
  | succ k ih =>
    intro hk1 hk2; cases k with
    | zero => simp [ClosedFlower.normTang_one]
    | succ m =>
      have hsub := delta_eq_two_mul_sqrt_prod hn hF (j := m + 1) (by omega) (by omega)
      have hr1 := ClosedFlower.normRad_pos hF ⟨m + 1, by omega⟩ (by dsimp; omega)
      have hsr := fun (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ n - 2) ↦ by
        simpa using congr_arg Inv.inv (inv_sqrt_normRad_eq_flowerC_all hn hF h1 h2)
      have hih := ih (by omega) (by omega); simp only [Nat.add_sub_cancel] at hih
      rw [show m + 1 + 1 - 1 = m + 1 by omega, Finset.sum_range_succ, ← hih]
      rw [Real.sqrt_mul hr1.le, hsr (m + 1) (by omega) (by omega),
        show (⟨m + 1 + 1, by omega⟩ : Fin n) = ⟨m + 2, by omega⟩ from rfl,
        hsr (m + 2) (by omega) (by omega), Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
        at hsub
      linear_combination hsub

/-- Full parameter list of an un-branched `n`-flower equals `flowerComplete` of its `n - 3`
independent parameters. -/
theorem flowerUList_eq_flowerComplete {n : ℕ} (hn : 4 ≤ n) {F : ClosedFlower n (by omega)}
    (hF : F.IsUnbranched) :
    flowerUList hn F.uParam = flowerComplete (flowerParams hn F.uParam) := by
  set xs := flowerParams hn F.uParam with hxs
  have hlen : xs.length = n - 3 := flowerParams_length hn F.uParam
  have hxs_ne := flowerParams_ne_nil hn F.uParam; have hpos := flowerCTailPos_of_isUnbranched hn hF
  have hr_pen := ClosedFlower.normRad_pos hF ⟨n - 2, by omega⟩ (by dsimp; omega)
  have hsr_pen : Real.sqrt (F.normRad ⟨n - 2, by omega⟩) = 1 / flowerC xs := by
    have h := inv_sqrt_normRad_eq_flowerC_all hn hF (j := n - 2) (by omega) le_rfl
    rw [show n - 2 - 1 = xs.length by omega, List.take_length] at h; simpa using congr_arg Inv.inv h
  have hsr_prev : Real.sqrt (F.normRad ⟨n - 3, by omega⟩) = 1 / flowerC xs.dropLast := by
    have h := inv_sqrt_normRad_eq_flowerC_all hn hF (j := n - 3) (by omega) (by omega)
    rw [List.dropLast_eq_take, hlen]
    simpa [show n - 3 - 1 = n - 4 by omega] using congr_arg Inv.inv h
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hfc : flowerC xs ≠ 0 := hpos.ne_zero
  refine flowerUList_eq_flowerComplete_of_ends hn F.uParam ?_ ?_ ?_
  · rw [flowerComplete_getElem_zero, ← hxs]
    have ht_pen := normTang_eq_sum_inv_flowerC hn hF (j := n - 2) (by omega) le_rfl
    have hsub := delta_eq_two_mul_sqrt_prod hn hF (j := n - 2) (by omega) le_rfl
    rw [show (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ by ext; simp; omega,
      ClosedFlower.normRad_last hF, mul_one, hsr_pen] at hsub
    have h2sum : (∑ m ∈ Finset.range (n - 2 - 1),
        2 / (flowerC (xs.take m) * flowerC (xs.take (m + 1)))) =
        2 * (flowerC xs.tail / flowerC xs) := by
      rw [show n - 2 - 1 = xs.length by omega, ← sum_inv_flowerC_range_length hxs_ne hpos,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [h2sum] at ht_pen
    have ht_last : F.normTang ⟨n - 1, by omega⟩ = 2 * (1 + flowerC xs.tail) / flowerC xs := by
      field_simp [hfc] at ht_pen hsub ⊢; linarith
    rw [ClosedFlower.uParam_zero_of_isUnbranched hF, ht_last]; field_simp [h3, hfc]
  · rw [flowerComplete_getElem_penult, ← hxs]
    have h := uParam_eq_sqrt_ratio_rur hn hF (j := n - 2) (by omega) le_rfl
    rw [show (⟨n - 2 - 1, by omega⟩ : Fin n) = ⟨n - 3, by omega⟩ by ext; simp; omega,
      show (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ by ext; simp; omega,
      ClosedFlower.normRad_last hF, div_one, Real.sqrt_div hr_pen.le, hsr_pen, hsr_prev] at h
    have hfd : flowerC xs.dropLast ≠ 0 := hpos.dropLast_pos.ne'
    rw [h, flowerU_def]; field_simp [h3, hfc, hfd]; ring
  · rw [flowerComplete_getElem_last_eq, ← hxs, ClosedFlower.uParam_last_of_isUnbranched hF, hsr_pen]
    field_simp [h3, hfc]

/-- Rational formulas determining the final three labels `u_{n-2}`, `u_{n-1}`, `u_0` of an
un-branched `n`-flower. -/
theorem uParam_final3_of_isUnbranched {n : ℕ} (hn : 4 ≤ n) {F : ClosedFlower n (by omega)}
    (hF : F.IsUnbranched) :
    let xs := flowerParams hn F.uParam
    F.uParam ⟨n - 2, by omega⟩ = flowerU xs ∧
      F.uParam ⟨n - 1, by omega⟩ = flowerU (xs.tail ++ [F.uParam ⟨n - 2, by omega⟩]) ∧
      F.uParam ⟨0, by omega⟩ = flowerU (flowerParams hn (cyclicShiftU (by omega) F.uParam 2)) := by
  intro xs; have hcomp := flowerUList_eq_flowerComplete hn hF
  have hlen : xs.length = n - 3 := flowerParams_length hn F.uParam
  have hxs_ne := flowerParams_ne_nil hn F.uParam; have hpos := flowerCTailPos_of_isUnbranched hn hF
  have hpen : F.uParam ⟨n - 2, by omega⟩ = flowerU xs := by
    have h := list_getElem_eq_of_eq hcomp (i := n - 2) (by simp; omega) (by simp; omega)
    rw [flowerUList_getElem] at h
    exact h.trans (by simpa [hlen, show n - 3 + 1 = n - 2 by omega] using
      flowerComplete_getElem_penult xs)
  refine ⟨hpen, ?_, ?_⟩
  · have h := list_getElem_eq_of_eq hcomp (i := n - 1) (by simp; omega) (by simp; omega)
    rw [flowerUList_getElem] at h; rw [hpen]
    exact h.trans (by simpa [hlen, show n - 3 + 2 = n - 1 by omega] using
      flowerComplete_getElem_last hxs_ne hpos)
  · have h := list_getElem_eq_of_eq hcomp (i := 0) (by simp; omega) (by simp)
    rw [flowerUList_getElem] at h
    have hget := flowerComplete_getElem_mod_eq_flowerU hxs_ne hpos 0
    simp only [Nat.zero_mod, zero_add] at hget
    rw [h, hget, ← hcomp, ← flowerUList_cyclicShiftU, hlen, ← flowerParams_eq_tail_take]

/-- Explicit formula for `u_0` in terms of `xs.tail.tail` when `n ≥ 5`. -/
theorem uParam_zero_eq_flowerU_of_five_le {n : ℕ} (hn5 : 5 ≤ n) {F : ClosedFlower n (by omega)}
    (hF : F.IsUnbranched) :
    let xs := flowerParams (by omega : 4 ≤ n) F.uParam
    F.uParam ⟨0, by omega⟩ =
      flowerU (xs.tail.tail ++ [F.uParam ⟨n - 2, by omega⟩, F.uParam ⟨n - 1, by omega⟩]) := by
  intro xs; have hn : 4 ≤ n := by omega
  have hcomp := flowerUList_eq_flowerComplete hn hF
  obtain ⟨h1, h2, _⟩ := uParam_final3_of_isUnbranched hn hF
  have h0 := flowerComplete_getElem_zero_two_le (xs := xs) (by simp [xs]; omega)
    (flowerCTailPos_of_isUnbranched hn hF)
  rw [← h1, ← h2] at h0
  have h := list_getElem_eq_of_eq hcomp (i := 0) (by simp; omega) (by simp)
  rw [flowerUList_getElem] at h; exact h.trans h0

/-! ### Part 3: Converse Construction and Theorem 4.5 -/

private def paramRad {n : ℕ} (xs : List ℝ) (j : ℕ) : ℝ :=
  if j < n - 1 then 1 / (flowerC (xs.take (j - 1))) ^ 2 else 1
private lemma paramRad_pos {n : ℕ} {xs : List ℝ} (hlen : xs.length = n - 3)
    (hpos : flowerCTailPos xs) (j : ℕ) : 0 < paramRad (n := n) xs j := by
  unfold paramRad; split_ifs with hj
  · have := (flowerCTailPos_def xs).mp hpos (j - 1) (by omega); positivity
  · exact zero_lt_one
private lemma sqrt_paramRad_lt {n : ℕ} {xs : List ℝ} (hlen : xs.length = n - 3)
    (hpos : flowerCTailPos xs) {j : ℕ} (hj : j < n - 1) :
    Real.sqrt (paramRad (n := n) xs j) = 1 / flowerC (xs.take (j - 1)) := by
  unfold paramRad; simp only [hj, ↓reduceIte]
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_sq ((flowerCTailPos_def xs).mp hpos (j - 1) (by omega)).le]
private def paramTang {n : ℕ} (xs : List ℝ) (j : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (j - 1),
    2 * Real.sqrt (paramRad (n := n) xs (m + 1) * paramRad (n := n) xs (m + 2))
private lemma paramTang_succ {n : ℕ} (xs : List ℝ) {j : ℕ} (hj : 1 ≤ j) :
    paramTang (n := n) xs (j + 1) = paramTang (n := n) xs j +
      2 * Real.sqrt (paramRad (n := n) xs j * paramRad (n := n) xs (j + 1)) := by
  unfold paramTang
  rw [show j + 1 - 1 = (j - 1) + 1 by omega, Finset.sum_range_succ,
    show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega]
private lemma paramTang_strictMono {n : ℕ} {xs : List ℝ} (hlen : xs.length = n - 3)
    (hpos : flowerCTailPos xs) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    paramTang (n := n) xs i < paramTang (n := n) xs j := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hstep : paramTang (n := n) xs k < paramTang (n := n) xs (k + 1) := by
      rw [paramTang_succ xs (by omega)]
      have h1 := paramRad_pos hlen hpos k; have h2 := paramRad_pos hlen hpos (k + 1)
      linarith [show (0 : ℝ) < 2 * Real.sqrt (paramRad (n := n) xs k *
        paramRad (n := n) xs (k + 1)) by positivity]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · exact hstep
    · exact lt_trans (ih hlt) hstep

/-- Direct construction of a normalized un-branched closed `n`-flower realizing parameters `xs`
satisfying `flowerCTailPos xs`. -/
def unbranchedFlowerOfParams {n : ℕ} (hn : 4 ≤ n) (xs : List ℝ) (hlen : xs.length = n - 3)
    (hpos : flowerCTailPos xs) : ClosedFlower n (by omega) where
  center := normCenter
  petal i := if i.1 = 0 then normC0 else
    normPetal (paramTang (n := n) xs i.1) (paramRad (n := n) xs i.1) (paramRad_pos hlen hpos i.1)
  tangCenter i := by
    split_ifs
    · exact normCenter_areTangent_normC0
    · exact normCenter_areTangent_normPetal _ (paramRad_pos hlen hpos i.1)
  tangAdj i := by
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceIte, show (finNext (by omega : 3 ≤ n) i).1 = 1 by
          simp [finNext_val, h0, Nat.mod_eq_of_lt (by omega : 1 < n)], show (1 : ℕ) ≠ 0 by omega]
      rw [show normPetal (paramTang (n := n) xs 1) (paramRad (n := n) xs 1)
          (paramRad_pos hlen hpos 1) = normC1 by
        rw [normC1_def, normPetal_eq_iff]; simp [paramTang, paramRad, show 1 < n - 1 by omega]]
      exact normC0_areTangent_normC1
    · by_cases hlast : i.1 = n - 1
      · simp only [hlast, show n - 1 ≠ 0 by omega, ↓reduceIte,
          show (finNext (by omega : 3 ≤ n) i).1 = 0 by
            simp [finNext_val, hlast, show n - 1 + 1 = n by omega]]
        exact ((normC0_areTangent_normPetal_iff _ (paramRad_pos hlen hpos (n - 1))).mpr
          (by simp [paramRad])).symm
      · simp only [h0, ↓reduceIte, show (finNext (by omega : 3 ≤ n) i).1 = i.1 + 1 by
            simp [finNext_val, Nat.mod_eq_of_lt (by omega : i.1 + 1 < n)],
          show i.1 + 1 ≠ 0 by omega]
        rw [normPetal_areTangent_iff, paramTang_succ xs (by omega), add_sub_cancel_left, mul_pow,
          Real.sq_sqrt (mul_nonneg (paramRad_pos hlen hpos i.1).le
            (paramRad_pos hlen hpos (i.1 + 1)).le)]; ring

theorem unbranchedFlowerOfParams_isUnbranchedNormalized {n : ℕ} (hn : 4 ≤ n) (xs : List ℝ)
    (hlen : xs.length = n - 3) (hpos : flowerCTailPos xs) :
    (unbranchedFlowerOfParams hn xs hlen hpos).IsUnbranchedNormalized := by
  refine ⟨⟨rfl, by simp [unbranchedFlowerOfParams], ?_⟩,
    fun i ↦ paramTang (n := n) xs i.1, fun i ↦ paramRad (n := n) xs i.1,
    fun i _ ↦ paramRad_pos hlen hpos i.1, fun i hi ↦ by simp [unbranchedFlowerOfParams, hi],
    fun i j hi hij ↦ paramTang_strictMono hlen hpos hi hij⟩
  simp [unbranchedFlowerOfParams, normC1_def, paramTang, paramRad, show 1 < n - 1 by omega]

theorem unbranchedFlowerOfParams_isUnbranched {n : ℕ} (hn : 4 ≤ n) (xs : List ℝ)
    (hlen : xs.length = n - 3) (hpos : flowerCTailPos xs) :
    (unbranchedFlowerOfParams hn xs hlen hpos).IsUnbranched :=
  (unbranchedFlowerOfParams_isUnbranchedNormalized hn xs hlen hpos).isUnbranched

private lemma unbranchedFlowerOfParams_normData {n : ℕ} (hn : 4 ≤ n) (xs : List ℝ)
    (hlen : xs.length = n - 3) (hpos : flowerCTailPos xs) {i : Fin n} (hi : i.1 ≠ 0) :
    (unbranchedFlowerOfParams hn xs hlen hpos).normTang i = paramTang (n := n) xs i.1 ∧
      (unbranchedFlowerOfParams hn xs hlen hpos).normRad i = paramRad (n := n) xs i.1 := by
  have hp := ClosedFlower.petal_eq_normPetal
    (unbranchedFlowerOfParams_isUnbranchedNormalized hn xs hlen hpos) i hi
  have hdef : (unbranchedFlowerOfParams hn xs hlen hpos).petal i =
      normPetal (paramTang (n := n) xs i.1) (paramRad (n := n) xs i.1)
        (paramRad_pos hlen hpos i.1) := by simp [unbranchedFlowerOfParams, hi]
  exact (normPetal_eq_iff _ _).mp (hp.symm.trans hdef)

theorem flowerParams_unbranchedFlowerOfParams {n : ℕ} (hn : 4 ≤ n) (xs : List ℝ)
    (hlen : xs.length = n - 3) (hpos : flowerCTailPos xs) :
    flowerParams hn (unbranchedFlowerOfParams hn xs hlen hpos).uParam = xs := by
  set F := unbranchedFlowerOfParams hn xs hlen hpos
  have hU := unbranchedFlowerOfParams_isUnbranched hn xs hlen hpos
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 ↦ ?_
  rw [flowerParams_getElem]; cases i with
  | zero =>
    have ht2 : F.normTang ⟨2, by omega⟩ = (2 : ℝ) / (Real.sqrt 3 * xs[0]) := by
      rw [(unbranchedFlowerOfParams_normData hn xs hlen hpos (by dsimp; omega)).1,
        paramTang_succ xs le_rfl, show paramTang (n := n) xs 1 = 0 by simp [paramTang], zero_add,
        Real.sqrt_mul (paramRad_pos hlen hpos 1).le,
        sqrt_paramRad_lt hlen hpos (by omega : 1 < n - 1),
        sqrt_paramRad_lt hlen hpos (by omega : 2 < n - 1),
        show 2 - 1 = 1 by rfl, take_succ_eq_append h2]
      simp [flowerC_one]; ring
    have hx0 : xs[0] ≠ 0 := (pos_of_mem_of_flowerCTailPos hpos (List.getElem_mem h2)).ne'
    rw [(ClosedFlower.uParam_one_of_isUnbranched hU).1, ht2]; field_simp [h3, hx0]
  | succ k =>
    have hmid := uParam_eq_sqrt_ratio_rur hn hU (j := k + 2) (by omega) (by omega)
    have hrad := fun (j : Fin n) (hj : j.1 ≠ 0) ↦
      (unbranchedFlowerOfParams_normData hn xs hlen hpos hj).2
    rw [Real.sqrt_div (ClosedFlower.normRad_pos hU _ (by dsimp; omega)).le,
      Real.sqrt_div (ClosedFlower.normRad_pos hU _ (by dsimp; omega)).le,
      hrad ⟨k + 2, by omega⟩ (by dsimp; omega), hrad ⟨k + 2 - 1, by omega⟩ (by dsimp; omega),
      hrad ⟨k + 2 + 1, by omega⟩ (by dsimp; omega),
      sqrt_paramRad_lt hlen hpos (by omega : k + 2 < n - 1),
      sqrt_paramRad_lt hlen hpos (by omega : k + 2 - 1 < n - 1),
      sqrt_paramRad_lt hlen hpos (by omega : k + 2 + 1 < n - 1)] at hmid
    have hne : xs.take (k + 1) ≠ [] := by rw [← List.length_pos_iff_ne_nil]; simp; omega
    have hrec := flowerC_append_singleton hne xs[k + 1]
    rw [← take_succ_eq_append h2, dropLast_take_succ (by omega)] at hrec
    have hc := fun m (hm : m ≤ xs.length) ↦ ((flowerCTailPos_def xs).mp hpos m hm).ne'
    rw [hmid]; simp only [show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
      show k + 2 + 1 - 1 = k + 2 by omega]
    field_simp [h3, hc k (by omega), hc (k + 1) (by omega), hc (k + 2) (by omega)]
    linear_combination hrec

/-- Un-branched closed `n`-flower criterion: parameters `xs` of length `n - 3` (`n ≥ 4`) extend
to an un-branched `n`-flower iff `flowerCTailPos xs`, and for every such flower its full label
equals `flowerComplete xs` and uniquely determines the final three labels. -/
theorem theorem_unbranched {n : ℕ} (hn : 4 ≤ n) (xs : List ℝ) (hlen : xs.length = n - 3) :
    ((∃ F : ClosedFlower n (by omega), F.IsUnbranched ∧ flowerParams hn F.uParam = xs) ↔
      flowerCTailPos xs) ∧
    ∀ (F : ClosedFlower n (by omega)), F.IsUnbranched → flowerParams hn F.uParam = xs →
      flowerUList hn F.uParam = flowerComplete xs ∧
      F.uParam ⟨n - 2, by omega⟩ = flowerU xs ∧
      F.uParam ⟨n - 1, by omega⟩ = flowerU (xs.tail ++ [F.uParam ⟨n - 2, by omega⟩]) ∧
      F.uParam ⟨0, by omega⟩ = flowerU (flowerParams hn (cyclicShiftU (by omega) F.uParam 2)) := by
  refine ⟨⟨fun ⟨F, hU, hxs⟩ ↦ hxs ▸ flowerCTailPos_of_isUnbranched hn hU, fun hpos ↦
    ⟨unbranchedFlowerOfParams hn xs hlen hpos,
      unbranchedFlowerOfParams_isUnbranched hn xs hlen hpos,
      flowerParams_unbranchedFlowerOfParams hn xs hlen hpos⟩⟩, fun F hU hxs ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := uParam_final3_of_isUnbranched hn hU
  exact ⟨hxs ▸ flowerUList_eq_flowerComplete hn hU, hxs ▸ h1, hxs ▸ h2, h3⟩

/-! ### Part 4: Shift/Reversal Invariance, Observations (i)–(v), and Parameter Spaces -/

private def stdThreeFlower : ClosedFlower 3 (le_refl 3) where
  center := normCenter; petal := ![normC0, normC1, normPetal 2 1 zero_lt_one]
  tangCenter i := by
    fin_cases i
    · exact normCenter_areTangent_normC0
    · simpa [normC1_def] using normCenter_areTangent_normPetal 0 zero_lt_one
    · exact normCenter_areTangent_normPetal 2 zero_lt_one
  tangAdj i := by
    fin_cases i
    · rw [finNext_eq_mk (le_refl 3) _ 1 (by omega) (by decide)]; exact normC0_areTangent_normC1
    · rw [finNext_eq_mk (le_refl 3) _ 2 (by omega) (by decide)]; dsimp only; rw [normC1_def]
      exact (normPetal_areTangent_iff 0 2 zero_lt_one zero_lt_one).mpr (by norm_num)
    · rw [finNext_eq_mk (le_refl 3) _ 0 (by omega) (by decide)]
      exact ((normC0_areTangent_normPetal_iff 2 zero_lt_one).mpr rfl).symm

private lemma stdThreeFlower_isUnbranched : stdThreeFlower.IsUnbranched :=
  ClosedFlower.IsUnbranchedNormalized.isUnbranched
    ⟨⟨rfl, rfl, rfl⟩, ![0, 0, 2], ![1, 1, 1], fun i _ ↦ by fin_cases i <;> exact zero_lt_one,
      fun i hi ↦ by fin_cases i <;> simp [stdThreeFlower, normC1_def] at hi ⊢,
      fun i j hi hij ↦ by fin_cases i <;> fin_cases j <;> simp at hi hij ⊢⟩

private lemma schwarzian_eq_of_uParam_eq {n : ℕ} {hn : 3 ≤ n} {F G : ClosedFlower n hn}
    (hu : F.uParam = G.uParam) : F.schwarzian = G.schwarzian := funext fun i ↦ by
  have h := congr_fun hu i; rw [ClosedFlower.uParam_def, ClosedFlower.uParam_def] at h; linarith

private lemma isUnbranched_of_uParam_eq {n : ℕ} {hn : 3 ≤ n} {F G : ClosedFlower n hn}
    (hG : G.IsUnbranched) (hu : F.uParam = G.uParam) : F.IsUnbranched := by
  obtain ⟨m, hm, _⟩ :=
    ClosedFlower.existsUnique_psl_smul_of_schwarzian_eq (schwarzian_eq_of_uParam_eq hu)
  rw [← hm, ClosedFlower.isUnbranched_smul]; exact hG

private lemma isUnbranched_of_flowerComplete_eq {n : ℕ} (hn : 4 ≤ n) {F : ClosedFlower n (by omega)}
    {ys : List ℝ} (hlen : ys.length = n - 3) (hpos : flowerCTailPos ys)
    (heq : flowerUList hn F.uParam = flowerComplete ys) : F.IsUnbranched := by
  have hU := unbranchedFlowerOfParams_isUnbranched hn ys hlen hpos
  have hG := flowerUList_eq_flowerComplete hn hU
  rw [flowerParams_unbranchedFlowerOfParams] at hG
  exact isUnbranched_of_uParam_eq hU (flowerUList_injective hn (heq.trans hG.symm))

private lemma isUnbranched_rotate_mp {n : ℕ} {hn : 3 ≤ n} {F : ClosedFlower n hn}
    (hF : F.IsUnbranched) (k : ℕ) : (F.rotate k).IsUnbranched := by
  by_cases hn3 : n = 3
  · subst hn3
    exact isUnbranched_of_uParam_eq stdThreeFlower_isUnbranched (funext fun i ↦
      (lemma_3f ((ClosedFlower.isAdmissible_rotate F k).mpr hF.isAdmissible) i).2.trans
        (lemma_3f stdThreeFlower_isUnbranched.isAdmissible i).2.symm)
  · have hn4 : 4 ≤ n := by omega
    obtain ⟨hrot, hlen, hpos'⟩ := rotate_flowerComplete (flowerParams_ne_nil hn4 F.uParam)
      (flowerCTailPos_of_isUnbranched hn4 hF) k
    refine isUnbranched_of_flowerComplete_eq hn4 (hlen.trans (flowerParams_length hn4 F.uParam))
      hpos' ?_
    rw [show (F.rotate k).uParam = cyclicShiftU hn F.uParam k from
        funext fun i ↦ ClosedFlower.uParam_rotate F k i,
      flowerUList_cyclicShiftU, flowerUList_eq_flowerComplete hn4 hF, hrot]

private lemma isUnbranched_reverse_mp {n : ℕ} {hn : 3 ≤ n} {F : ClosedFlower n hn}
    (hF : F.IsUnbranched) : F.reverse.IsUnbranched := by
  by_cases hn3 : n = 3
  · subst hn3
    exact isUnbranched_of_uParam_eq stdThreeFlower_isUnbranched (funext fun i ↦
      (lemma_3f ((ClosedFlower.isAdmissible_reverse F).mpr hF.isAdmissible) i).2.trans
        (lemma_3f stdThreeFlower_isUnbranched.isAdmissible i).2.symm)
  · have hn4 : 4 ≤ n := by omega
    obtain ⟨ys, hlen, hpos', hrot⟩ := rotate_reverse_flowerComplete
      (flowerParams_ne_nil hn4 F.uParam) (flowerCTailPos_of_isUnbranched hn4 hF) 0
    rw [List.rotate_zero] at hrot
    refine isUnbranched_of_flowerComplete_eq hn4 (hlen.trans (flowerParams_length hn4 F.uParam))
      hpos' ?_
    rw [show F.reverse.uParam = reverseU hn F.uParam from
        funext fun i ↦ ClosedFlower.uParam_reverse F i,
      flowerUList_reverseU, flowerUList_eq_flowerComplete hn4 hF, hrot]

/-- Cyclic rotation preserves `IsUnbranched`. -/
@[simp] theorem ClosedFlower.isUnbranched_rotate {n : ℕ} {hn : 3 ≤ n} (F : ClosedFlower n hn)
    (k : ℕ) : (F.rotate k).IsUnbranched ↔ F.IsUnbranched := by
  refine ⟨fun h ↦ ?_, fun h ↦ isUnbranched_rotate_mp h k⟩
  have h' := isUnbranched_rotate_mp h (n - k % n)
  rwa [(ClosedFlower.ext (by simp)
    (funext fun i ↦ by rw [rotate_petal, rotate_petal, finShift_cancel]) :
    (F.rotate k).rotate (n - k % n) = F)] at h'

/-- Reversal preserves `IsUnbranched`. -/
@[simp] theorem ClosedFlower.isUnbranched_reverse {n : ℕ} {hn : 3 ≤ n} (F : ClosedFlower n hn) :
    F.reverse.IsUnbranched ↔ F.IsUnbranched := by
  refine ⟨fun h ↦ ?_, fun h ↦ isUnbranched_reverse_mp h⟩
  have h' := isUnbranched_reverse_mp h
  rwa [(ClosedFlower.ext
    (by rw [reverse_center, reverse_center, GeneralizedDisc.conjReflect_conjReflect])
    (funext fun i ↦ by
      rw [reverse_petal, reverse_petal, finRev_finRev, GeneralizedDisc.conjReflect_conjReflect]) :
    F.reverse.reverse = F)] at h'

/-- Every entry `u_j` of an un-branched `n`-flower equals `flowerU` of its `n - 3` preceding
entries, and also `flowerU` of the reverse of its `n - 3` following entries. -/
theorem observation_i_uParam_eq_flowerU {n : ℕ} (hn : 4 ≤ n) {F : ClosedFlower n (by omega)}
    (hF : F.IsUnbranched) (j : Fin n) :
    F.uParam j = flowerU (flowerParams hn (cyclicShiftU (by omega) F.uParam (j.1 + 2))) ∧
      F.uParam j = flowerU (List.ofFn fun i : Fin (n - 3) ↦
        F.uParam (finShift (by omega) (j.1 + 1) ⟨i.1, by omega⟩)).reverse := by
  have hcomp := flowerUList_eq_flowerComplete hn hF
  have hpos := flowerCTailPos_of_isUnbranched hn hF; have hne := flowerParams_ne_nil hn F.uParam
  have hlen : (flowerParams hn F.uParam).length = n - 3 := flowerParams_length hn F.uParam
  constructor
  · have h0 := list_getElem_eq_of_eq hcomp (i := j.1) (by simp [j.2]) (by simp [hlen]; omega)
    rw [flowerUList_getElem] at h0
    have h := flowerComplete_getElem_mod_eq_flowerU hne hpos j.1
    simp only [flowerComplete_length, hlen, show n - 3 + 3 = n by omega,
      Nat.mod_eq_of_lt j.2] at h
    rw [show F.uParam j = _ from h0, h, ← hcomp, ← flowerUList_cyclicShiftU,
      ← flowerParams_eq_tail_take]
  · have hlt : n - 1 - j.1 < n := by omega
    have h0 := list_getElem_eq_of_eq (congr_arg List.reverse hcomp) (i := n - 1 - j.1)
      (by simp [hlt]) (by simp [hlen]; omega)
    rw [List.getElem_reverse, flowerUList_getElem] at h0
    simp only [flowerUList_length, show n - 1 - (n - 1 - j.1) = j.1 by omega] at h0
    have h := flowerComplete_reverse_getElem_mod_eq_flowerU hne hpos (n - 1 - j.1)
    simp only [List.length_reverse, flowerComplete_length, hlen, show n - 3 + 3 = n by omega,
      Nat.mod_eq_of_lt hlt] at h
    rw [show F.uParam j = _ from h0, h, ← hcomp]; congr 1
    refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
    rw [List.getElem_take, List.getElem_tail, List.getElem_rotate, List.getElem_reverse,
      flowerUList_getElem, List.getElem_reverse, List.getElem_ofFn]
    congr 1; ext; simp only [List.length_reverse, flowerUList_length, finShift_val,
      List.length_ofFn]
    have hi : i < n - 3 := by simp at h2; omega
    by_cases hlt2 : i + 2 < j.1
    · rw [show i + 1 + (n - 1 - j.1 + 2) = n - j.1 + i + 2 by omega, Nat.mod_eq_of_lt (by omega),
        show n - 3 - 1 - i + (j.1 + 1) = (j.1 - i - 3) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show i + 1 + (n - 1 - j.1 + 2) = (i + 2 - j.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), show n - 3 - 1 - i + (j.1 + 1) = n - 3 - i + j.1 by omega,
        Nat.mod_eq_of_lt (by omega)]; omega

/-- If `u₁, …, u_{n-3}` of an un-branched `n`-flower lie in `ℚ(√3)`, then all `u_j`, `s_j`,
`1 / √r_j`, `r_j`, and `t_j` lie in `ℚ(√3)`. -/
theorem adjoin_sqrt_three_of_isUnbranched {n : ℕ} (hn : 4 ≤ n) {F : ClosedFlower n (by omega)}
    (hF : F.IsUnbranched)
    (hmem : ∀ i : Fin (n - 3),
      F.uParam ⟨i.1 + 1, by omega⟩ ∈ Algebra.adjoin ℚ ({Real.sqrt 3} : Set ℝ)) :
    let K := Algebra.adjoin ℚ ({Real.sqrt 3} : Set ℝ)
    (∀ j : Fin n, F.uParam j ∈ K ∧ F.schwarzian j ∈ K) ∧
      ∀ j : Fin n, 1 ≤ j.1 →
        1 / Real.sqrt (F.normRad j) ∈ K ∧ F.normRad j ∈ K ∧ F.normTang j ∈ K := by
  intro K; set xs := flowerParams hn F.uParam
  have hxs_mem : ∀ x ∈ xs, x ∈ K := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [flowerParams_getElem]; exact hmem ⟨i, by simp [xs] at hi; omega⟩
  have hpos := flowerCTailPos_of_isUnbranched hn hF
  have h3_mem : Real.sqrt 3 ∈ K := Algebra.subset_adjoin rfl
  have hinv_sr : ∀ j : ℕ, 1 ≤ j → (hj : j < n) → 1 / Real.sqrt (F.normRad ⟨j, hj⟩) ∈ K := by
    intro j hj1 hj2; by_cases hlast : j = n - 1
    · rw [show (⟨j, hj2⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext hlast,
        ClosedFlower.normRad_last hF, Real.sqrt_one, div_one]; exact Subalgebra.one_mem K
    · rw [inv_sqrt_normRad_eq_flowerC_all hn hF hj1 (by omega)]
      exact flowerC_mem_adjoin_sqrt_three fun x hx ↦ hxs_mem x (List.mem_of_mem_take hx)
  have hsr : ∀ j : ℕ, 1 ≤ j → (hj : j < n) → Real.sqrt (F.normRad ⟨j, hj⟩) ∈ K := fun j h1 h2 ↦ by
    have hr := ClosedFlower.normRad_pos hF ⟨j, h2⟩ (by dsimp; omega)
    simpa only [one_div, inv_inv] using inv_mem_adjoin_sqrt_three (hinv_sr j h1 h2) (by positivity)
  have hrad : ∀ j : ℕ, 1 ≤ j → (hj : j < n) → F.normRad ⟨j, hj⟩ ∈ K := fun j h1 h2 ↦ by
    rw [← Real.sq_sqrt (ClosedFlower.normRad_pos hF ⟨j, h2⟩ (by dsimp; omega)).le]
    exact Subalgebra.pow_mem K (hsr j h1 h2) 2
  have htang : ∀ j : ℕ, 1 ≤ j → (hj : j < n) → F.normTang ⟨j, hj⟩ ∈ K := by
    intro j; induction j with
    | zero => intro h; omega
    | succ k ih =>
      intro hk1 hk2; cases k with
      | zero => rw [ClosedFlower.normTang_one]; exact Subalgebra.zero_mem K
      | succ m =>
        have hsub := delta_eq_two_mul_sqrt_prod hn hF (j := m + 1) (by omega) (by omega)
        rw [Real.sqrt_mul (ClosedFlower.normRad_pos hF ⟨m + 1, by omega⟩ (by dsimp; omega)).le]
          at hsub
        rw [show F.normTang ⟨m + 2, hk2⟩ = F.normTang ⟨m + 1, by omega⟩ +
            (2 : ℚ) * (Real.sqrt (F.normRad ⟨m + 1, by omega⟩) *
              Real.sqrt (F.normRad ⟨m + 2, hk2⟩)) by push_cast; linarith]
        exact Subalgebra.add_mem K (ih (by omega) (by omega))
          (Subalgebra.mul_mem K (Subalgebra.algebraMap_mem K 2)
            (Subalgebra.mul_mem K (hsr (m + 1) (by omega) (by omega)) (hsr (m + 2) (by omega) hk2)))
  have hu : ∀ j : Fin n, F.uParam j ∈ K := by
    intro j; by_cases h0 : j.1 = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext h0, ClosedFlower.uParam_zero_of_isUnbranched hF,
        div_eq_mul_inv]
      exact Subalgebra.mul_mem K (htang (n - 1) (by omega) (by omega))
        (inv_mem_adjoin_sqrt_three (Subalgebra.mul_mem K (by simp) h3_mem) (by positivity))
    · by_cases hlast : j.1 = n - 1
      · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext hlast,
          ClosedFlower.uParam_last_of_isUnbranched hF, div_eq_mul_inv, one_mul, mul_inv]
        exact Subalgebra.mul_mem K (inv_mem_adjoin_sqrt_three h3_mem (by positivity))
          (by simpa [one_div] using hinv_sr (n - 2) (by omega) (by omega))
      · by_cases hpen : j.1 = n - 2
        · rw [show j = ⟨n - 2, by omega⟩ from Fin.ext hpen,
            (uParam_final3_of_isUnbranched hn hF).1]
          exact flowerU_mem_adjoin_sqrt_three hxs_mem hpos.ne_zero
        · rw [show j = ⟨(j.1 - 1) + 1, by omega⟩ by ext; dsimp; omega]
          exact hmem ⟨j.1 - 1, by omega⟩
  refine ⟨fun j ↦ ⟨hu j, ?_⟩,
    fun j hj ↦ ⟨hinv_sr j.1 hj j.2, hrad j.1 hj j.2, htang j.1 hj j.2⟩⟩
  rw [show F.schwarzian j = 1 - F.uParam j by rw [ClosedFlower.uParam_def]; ring]
  exact Subalgebra.sub_mem K (Subalgebra.one_mem K) (hu j)

/-- Nested `flowerU` identities expressing `u_{n-2}`, `u_{n-1}`, and `u_0` purely in terms of
`u₁, …, u_{n-3}` for `n ≥ 5`. -/
theorem observation_v_nested_flowerU {n : ℕ} (hn5 : 5 ≤ n) {F : ClosedFlower n (by omega)}
    (hF : F.IsUnbranched) :
    let xs := flowerParams (by omega : 4 ≤ n) F.uParam
    F.uParam ⟨n - 2, by omega⟩ = flowerU xs ∧
      F.uParam ⟨n - 1, by omega⟩ = flowerU (xs.tail ++ [flowerU xs]) ∧
      F.uParam ⟨0, by omega⟩ =
        flowerU (xs.tail.tail ++ [flowerU xs, flowerU (xs.tail ++ [flowerU xs])]) := by
  intro xs; obtain ⟨h1, h2, _⟩ := uParam_final3_of_isUnbranched (by omega : 4 ≤ n) hF
  have h0 := uParam_zero_eq_flowerU_of_five_le hn5 hF
  rw [h1] at h2 h0; rw [h2] at h0; exact ⟨h1, h2, h0⟩

/-- Algebraic variety of parameter vectors cut out by the three rational `flowerU` relations. -/
def flowerVariety (n : ℕ) (hn : 4 ≤ n) : Set (Fin n → ℝ) :=
  {p | flowerC (flowerParams hn p) ≠ 0 ∧
    flowerC ((flowerParams hn p).tail ++ [flowerU (flowerParams hn p)]) ≠ 0 ∧
    p ⟨n - 2, by omega⟩ = flowerU (flowerParams hn p) ∧
    p ⟨n - 1, by omega⟩ = flowerU ((flowerParams hn p).tail ++ [flowerU (flowerParams hn p)]) ∧
    if 5 ≤ n then
      flowerC ((flowerParams hn p).tail.tail ++ [flowerU (flowerParams hn p),
        flowerU ((flowerParams hn p).tail ++ [flowerU (flowerParams hn p)])]) ≠ 0 ∧
      p ⟨0, by omega⟩ = flowerU ((flowerParams hn p).tail.tail ++ [flowerU (flowerParams hn p),
        flowerU ((flowerParams hn p).tail ++ [flowerU (flowerParams hn p)])])
    else
      flowerC [flowerU ((flowerParams hn p).tail ++ [flowerU (flowerParams hn p)])] ≠ 0 ∧
      p ⟨0, by omega⟩ =
        flowerU [flowerU ((flowerParams hn p).tail ++ [flowerU (flowerParams hn p)])]}
theorem flowerVariety_def (n : ℕ) (hn : 4 ≤ n) :
    flowerVariety n hn =
      {p | flowerC (flowerParams hn p) ≠ 0 ∧
        flowerC ((flowerParams hn p).tail ++ [flowerU (flowerParams hn p)]) ≠ 0 ∧
        p ⟨n - 2, by omega⟩ = flowerU (flowerParams hn p) ∧
        p ⟨n - 1, by omega⟩ =
          flowerU ((flowerParams hn p).tail ++ [flowerU (flowerParams hn p)]) ∧
        if 5 ≤ n then
          flowerC ((flowerParams hn p).tail.tail ++ [flowerU (flowerParams hn p),
            flowerU ((flowerParams hn p).tail ++ [flowerU (flowerParams hn p)])]) ≠ 0 ∧
          p ⟨0, by omega⟩ =
            flowerU ((flowerParams hn p).tail.tail ++ [flowerU (flowerParams hn p),
              flowerU ((flowerParams hn p).tail ++ [flowerU (flowerParams hn p)])])
        else
          flowerC [flowerU ((flowerParams hn p).tail ++ [flowerU (flowerParams hn p)])] ≠ 0 ∧
          p ⟨0, by omega⟩ =
            flowerU [flowerU ((flowerParams hn p).tail ++ [flowerU (flowerParams hn p)])]} := by
  rfl

/-- The three `0 / 0 = 0` denominator-zero vectors at `n = 5` are excluded from
`flowerVariety 5`. -/
theorem flowerVariety_five_spurious_not_mem :
    (![0, 1, -1 / Real.sqrt 3, -1 / Real.sqrt 3, 0] : Fin 5 → ℝ) ∉
      flowerVariety 5 (by omega) ∧
    (![0, 1, -1 / Real.sqrt 3, -1 / Real.sqrt 3, -1 - 1 / Real.sqrt 3] : Fin 5 → ℝ) ∉
      flowerVariety 5 (by omega) ∧
    (![0, 0, 1, -1 / Real.sqrt 3, -1 / Real.sqrt 3] : Fin 5 → ℝ) ∉
      flowerVariety 5 (by omega) := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hU_one_neg : flowerU [1, -1 / Real.sqrt 3] = -1 / Real.sqrt 3 := by
    rw [flowerU_two]
    have hpos : 0 < Real.sqrt 3 := by positivity
    have hmul : 3 * 1 * (-1 / Real.sqrt 3) = -Real.sqrt 3 := by
      field_simp [h3]; nlinarith [h3sq]
    have hdenom : 3 * 1 * (-1 / Real.sqrt 3) - 1 ≠ 0 := by linarith
    rw [div_eq_iff hdenom]; field_simp [h3]; nlinarith [h3sq]
  have hU_zero_one : flowerU [0, 1] = -1 / Real.sqrt 3 := by
    rw [flowerU_two]
    have hdenom : (3 : ℝ) * 0 * 1 - 1 ≠ 0 := by norm_num
    rw [div_eq_iff hdenom]; ring
  have hC_zero : flowerC [-1 / Real.sqrt 3, -1 / Real.sqrt 3] = 0 := by
    rw [flowerC_two]; field_simp [h3]; nlinarith [h3sq]
  have hnot12 (a b : ℝ) :
      (![a, 1, -1 / Real.sqrt 3, -1 / Real.sqrt 3, b] : Fin 5 → ℝ) ∉
        flowerVariety 5 (by omega) := by
    intro hmem
    rw [flowerVariety_def] at hmem
    have hden := hmem.2.1
    have hp : flowerParams (by omega)
        (![a, 1, -1 / Real.sqrt 3, -1 / Real.sqrt 3, b] : Fin 5 → ℝ) =
          [1, -1 / Real.sqrt 3] := by
      simp [flowerParams_def, List.ofFn_succ]
    rw [hp] at hden
    simp only [List.tail_cons, List.cons_append, List.nil_append, hU_one_neg, hC_zero] at hden
    exact hden rfl
  refine ⟨hnot12 0 0, hnot12 0 (-1 - 1 / Real.sqrt 3), ?_⟩
  intro hmem
  rw [flowerVariety_def] at hmem
  have hite := hmem.2.2.2.2
  simp only [le_refl, ↓reduceIte] at hite
  have hden := hite.1
  have hp : flowerParams (by omega)
      (![0, 0, 1, -1 / Real.sqrt 3, -1 / Real.sqrt 3] : Fin 5 → ℝ) = [0, 1] := by
    simp [flowerParams_def, List.ofFn_succ]
  rw [hp] at hden
  simp only [List.tail_cons, List.cons_append, List.nil_append, hU_zero_one, hU_one_neg,
    hC_zero] at hden
  exact hden rfl

/-- Positive constraint cone of strictly positive parameter vectors satisfying `flowerCTailPos`. -/
def flowerConstraintCone (n : ℕ) (hn : 4 ≤ n) : Set (Fin n → ℝ) :=
  {p | (∀ i : Fin n, 0 < p i) ∧ flowerCTailPos (flowerParams hn p)}
theorem flowerConstraintCone_def (n : ℕ) (hn : 4 ≤ n) :
    flowerConstraintCone n hn =
      {p | (∀ i : Fin n, 0 < p i) ∧ flowerCTailPos (flowerParams hn p)} := by rfl

/-- Parameter space of un-branched `n`-flowers (`flowerVariety ∩ flowerConstraintCone`). -/
def unbranchedFlowerSpace (n : ℕ) (hn : 4 ≤ n) : Set (Fin n → ℝ) :=
  flowerVariety n hn ∩ flowerConstraintCone n hn
theorem unbranchedFlowerSpace_def (n : ℕ) (hn : 4 ≤ n) :
    unbranchedFlowerSpace n hn = flowerVariety n hn ∩ flowerConstraintCone n hn := by rfl

/-- Parameter space of univalent `n`-flowers. -/
def univalentFlowerSpace (n : ℕ) (hn : 4 ≤ n) : Set (Fin n → ℝ) :=
  {p | ∃ F : ClosedFlower n (by omega), F.IsUnbranched ∧ F.IsUnivalent ∧ F.uParam = p}
theorem univalentFlowerSpace_def (n : ℕ) (hn : 4 ≤ n) :
    univalentFlowerSpace n hn =
      {p | ∃ F : ClosedFlower n (by omega), F.IsUnbranched ∧ F.IsUnivalent ∧ F.uParam = p} := by rfl

/-- `p ∈ unbranchedFlowerSpace n hn` iff `p = F.uParam` for some un-branched `n`-flower `F`. -/
theorem mem_unbranchedFlowerSpace_iff {n : ℕ} (hn : 4 ≤ n) (p : Fin n → ℝ) :
    p ∈ unbranchedFlowerSpace n hn ↔
      ∃ F : ClosedFlower n (by omega), F.IsUnbranched ∧ F.uParam = p := by
  set xs := flowerParams hn p; have hlen : xs.length = n - 3 := flowerParams_length hn p
  have hxs_ne := flowerParams_ne_nil hn p
  have hxs_four : ∀ q : Fin n → ℝ, ¬5 ≤ n → flowerParams hn q = [q ⟨1, by omega⟩] := fun q hn5 ↦
    List.ext_getElem (by simp; omega) fun k _ hk2 ↦ by
      obtain rfl : k = 0 := by simp at hk2; omega
      simp
  constructor
  · rintro ⟨⟨_, _, hp_pen, hp_last, hite⟩, hp_pos, hpos⟩
    refine ⟨unbranchedFlowerOfParams hn xs hlen hpos,
      unbranchedFlowerOfParams_isUnbranched hn xs hlen hpos, flowerUList_injective hn ?_⟩
    rw [flowerUList_eq_flowerComplete hn (unbranchedFlowerOfParams_isUnbranched hn xs hlen hpos),
      flowerParams_unbranchedFlowerOfParams]
    refine (flowerUList_eq_flowerComplete_of_ends hn p ?_
      (hp_pen.trans (flowerComplete_getElem_penult xs).symm)
      (hp_last.trans (flowerComplete_getElem_last hxs_ne hpos).symm)).symm
    rw [flowerComplete_getElem_zero]; by_cases hn5 : 5 ≤ n
    · simp only [hn5, ↓reduceIte] at hite
      exact hite.2.trans (flowerU_tail_tail_append_two (xs := xs) (by omega) hpos)
    · simp only [hn5, ↓reduceIte] at hite
      rw [hite.2, hxs_four p hn5]; exact flowerU_singleton_step (hp_pos ⟨1, by omega⟩).ne'
  · rintro ⟨F, hU, rfl⟩
    have hpos := flowerCTailPos_of_isUnbranched hn hU
    obtain ⟨h1, h2, _⟩ := uParam_final3_of_isUnbranched hn hU
    have hadm := (ClosedFlower.isAdmissible_iff_uParam_pos F).mp hU.isAdmissible
    refine ⟨⟨hpos.ne_zero,
      (flowerC_tail_append_flowerU_pos (flowerParams_ne_nil hn F.uParam) hpos).ne',
      h1, by rwa [← h1], ?_⟩, hadm, hpos⟩
    split_ifs with hn5
    · have h0 : F.uParam ⟨0, by omega⟩ = flowerU ((flowerParams hn F.uParam).tail.tail ++
          [flowerU (flowerParams hn F.uParam),
            flowerU ((flowerParams hn F.uParam).tail ++
              [flowerU (flowerParams hn F.uParam)])]) :=
        (observation_v_nested_flowerU hn5 hU).2.2
      refine ⟨fun hc ↦ ?_, h0⟩
      rw [flowerU_def, hc, mul_zero, div_zero] at h0
      exact (hadm ⟨0, by omega⟩).ne' h0
    · have h0 : F.uParam ⟨0, by omega⟩ = flowerU [flowerU
          ((flowerParams hn F.uParam).tail ++ [flowerU (flowerParams hn F.uParam)])] := by
        have hcomp := list_getElem_eq_of_eq (flowerUList_eq_flowerComplete hn hU)
          (i := 0) (by simp; omega) (by simp)
        rw [flowerUList_getElem, flowerComplete_getElem_zero] at hcomp
        rw [hcomp, hxs_four F.uParam hn5, flowerU_singleton_step (hadm ⟨1, by omega⟩).ne']
      refine ⟨fun hc ↦ ?_, h0⟩
      rw [flowerU_def, hc, mul_zero, div_zero] at h0
      exact (hadm ⟨0, by omega⟩).ne' h0

theorem univalentFlowerSpace_subset_unbranchedFlowerSpace (n : ℕ) (hn : 4 ≤ n) :
    univalentFlowerSpace n hn ⊆ unbranchedFlowerSpace n hn :=
  fun p ⟨F, hU, _, hp⟩ ↦ (mem_unbranchedFlowerSpace_iff hn p).mpr ⟨F, hU, hp⟩

/-- Cyclic shifts preserve `unbranchedFlowerSpace`. -/
theorem cyclicShiftU_mem_unbranchedFlowerSpace_iff {n : ℕ} (hn : 4 ≤ n) (p : Fin n → ℝ) (k : ℕ) :
    cyclicShiftU (by omega) p k ∈ unbranchedFlowerSpace n hn ↔
      p ∈ unbranchedFlowerSpace n hn := by
  simp only [mem_unbranchedFlowerSpace_iff]
  exact ⟨fun ⟨F, hU, hF⟩ ↦ ⟨F.rotate (n - k % n), (ClosedFlower.isUnbranched_rotate F _).mpr hU,
      funext fun i ↦ by rw [ClosedFlower.uParam_rotate, congr_fun hF, cyclicShiftU_apply,
        finShift_cancel]⟩,
    fun ⟨F, hU, hF⟩ ↦ ⟨F.rotate k, (ClosedFlower.isUnbranched_rotate F k).mpr hU,
      funext fun i ↦ by rw [ClosedFlower.uParam_rotate, ← hF]; rfl⟩⟩

/-- Reversal preserves `unbranchedFlowerSpace`. -/
theorem reverseU_mem_unbranchedFlowerSpace_iff {n : ℕ} (hn : 4 ≤ n) (p : Fin n → ℝ) :
    reverseU (by omega) p ∈ unbranchedFlowerSpace n hn ↔ p ∈ unbranchedFlowerSpace n hn := by
  simp only [mem_unbranchedFlowerSpace_iff]
  exact ⟨fun ⟨F, hU, hF⟩ ↦ ⟨F.reverse, (ClosedFlower.isUnbranched_reverse F).mpr hU,
      funext fun i ↦ by rw [ClosedFlower.uParam_reverse, congr_fun hF]; simp⟩,
    fun ⟨F, hU, hF⟩ ↦ ⟨F.reverse, (ClosedFlower.isUnbranched_reverse F).mpr hU,
      funext fun i ↦ by rw [ClosedFlower.uParam_reverse, ← hF]; rfl⟩⟩

/-- Cyclic shifts preserve `univalentFlowerSpace`. -/
theorem cyclicShiftU_mem_univalentFlowerSpace_iff {n : ℕ} (hn : 4 ≤ n) (p : Fin n → ℝ) (k : ℕ) :
    cyclicShiftU (by omega) p k ∈ univalentFlowerSpace n hn ↔
      p ∈ univalentFlowerSpace n hn := by
  simp only [univalentFlowerSpace_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨F, hU, hV, hF⟩ ↦ ⟨F.rotate (n - k % n),
      (ClosedFlower.isUnbranched_rotate F _).mpr hU, (ClosedFlower.isUnivalent_rotate F _).mpr hV,
      funext fun i ↦ by rw [ClosedFlower.uParam_rotate, congr_fun hF, cyclicShiftU_apply,
        finShift_cancel]⟩,
    fun ⟨F, hU, hV, hF⟩ ↦ ⟨F.rotate k, (ClosedFlower.isUnbranched_rotate F k).mpr hU,
      (ClosedFlower.isUnivalent_rotate F k).mpr hV,
      funext fun i ↦ by rw [ClosedFlower.uParam_rotate, ← hF]; rfl⟩⟩

/-- Reversal preserves `univalentFlowerSpace`. -/
theorem reverseU_mem_univalentFlowerSpace_iff {n : ℕ} (hn : 4 ≤ n) (p : Fin n → ℝ) :
    reverseU (by omega) p ∈ univalentFlowerSpace n hn ↔ p ∈ univalentFlowerSpace n hn := by
  simp only [univalentFlowerSpace_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨F, hU, hV, hF⟩ ↦ ⟨F.reverse, (ClosedFlower.isUnbranched_reverse F).mpr hU,
      (ClosedFlower.isUnivalent_reverse F).mpr hV, funext fun i ↦ by
        rw [ClosedFlower.uParam_reverse, congr_fun hF]; simp⟩,
    fun ⟨F, hU, hV, hF⟩ ↦ ⟨F.reverse, (ClosedFlower.isUnbranched_reverse F).mpr hU,
      (ClosedFlower.isUnivalent_reverse F).mpr hV, funext fun i ↦ by
        rw [ClosedFlower.uParam_reverse, ← hF]; rfl⟩⟩

/-! ### Part 5: Univalent Flowers and Theorem 4.6 -/

/-- Condition `(A)`: `1 / √3 ≤ u_j ≤ (n - 2) / √3` for all `j : Fin n`. -/
def UnivalentCondA {n : ℕ} (_hn : 4 ≤ n) (p : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, 1 / Real.sqrt 3 ≤ p j ∧ p j ≤ ((n - 2 : ℕ) : ℝ) / Real.sqrt 3
theorem UnivalentCondA_def {n : ℕ} (hn : 4 ≤ n) (p : Fin n → ℝ) :
    UnivalentCondA hn p ↔
      ∀ j : Fin n, 1 / Real.sqrt 3 ≤ p j ∧ p j ≤ ((n - 2 : ℕ) : ℝ) / Real.sqrt 3 := Iff.rfl

/-- Normalized petal radius `r_j(p)` associated to `p : Fin n → ℝ`. -/
def normRadOfParam {n : ℕ} (hn : 4 ≤ n) (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j.1 = 0 then 0 else
    if j.1 < n - 1 then 1 / (flowerC ((flowerParams hn p).take (j.1 - 1))) ^ 2 else 1
theorem normRadOfParam_def {n : ℕ} (hn : 4 ≤ n) (p : Fin n → ℝ) (j : Fin n) :
    normRadOfParam hn p j = if j.1 = 0 then 0 else
      if j.1 < n - 1 then 1 / (flowerC ((flowerParams hn p).take (j.1 - 1))) ^ 2 else 1 := by rfl

theorem normRadOfParam_eq_normRad {n : ℕ} (hn : 4 ≤ n) {F : ClosedFlower n (by omega)}
    (hF : F.IsUnbranched) (j : Fin n) : normRadOfParam hn F.uParam j = F.normRad j := by
  have hj2 := j.2; rw [normRadOfParam_def]; by_cases h0 : j.1 = 0
  · simp only [h0, ↓reduceIte]
    rw [show j = ⟨0, by omega⟩ from Fin.ext h0, ClosedFlower.normRad_def,
      F.normalize_isNormalized.2.1, normC0_def, GeneralizedDisc.alpha_lowerHalfPlaneAt, div_zero]
  · simp only [h0, ↓reduceIte]; by_cases hlt : j.1 < n - 1
    · simp only [hlt, ↓reduceIte]
      have heq := inv_sqrt_normRad_eq_flowerC_all hn hF (j := j.1) (by omega) (by omega)
      rw [← heq, div_pow, one_pow, Real.sq_sqrt (ClosedFlower.normRad_pos hF j h0).le,
        one_div_one_div]
    · simp only [hlt, ↓reduceIte]
      rw [show j = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega), ClosedFlower.normRad_last hF]

/-- Condition `(B)`: normalized radii `r_j` under every cyclic shift satisfy `r_j ≤ 1` for
`2 ≤ j ≤ n - 2`. -/
def UnivalentCondB {n : ℕ} (hn : 4 ≤ n) (p : Fin n → ℝ) : Prop :=
  ∀ k : Fin n, ∀ j : Fin n, 2 ≤ j.1 → j.1 ≤ n - 2 →
    normRadOfParam hn (cyclicShiftU (by omega) p k.1) j ≤ 1
theorem UnivalentCondB_def {n : ℕ} (hn : 4 ≤ n) (p : Fin n → ℝ) :
    UnivalentCondB hn p ↔ ∀ k : Fin n, ∀ j : Fin n, 2 ≤ j.1 → j.1 ≤ n - 2 →
      normRadOfParam hn (cyclicShiftU (by omega) p k.1) j ≤ 1 := Iff.rfl

private lemma disjoint_openDisc_of_normalize {n : ℕ} {hn : 3 ≤ n} (F : ClosedFlower n hn)
    (a b : Fin n) (h : Disjoint (F.normalize.petal a).openDisc (F.normalize.petal b).openDisc) :
    Disjoint (F.petal a).openDisc (F.petal b).openDisc := by
  obtain ⟨m, hm, _⟩ := F.existsUnique_psl_smul_normalized
  rw [← (show m • F = F.normalize by
    rw [← ClosedFlower.normalize_smul F m, ClosedFlower.normalize_eq_self_of_isNormalized _ hm])]
    at h
  simp only [ClosedFlower.smul_petal, GeneralizedDisc.openDisc_psl_smul, Set.disjoint_left,
    Set.mem_smul_set_iff_inv_smul_mem] at h ⊢
  exact fun p h1 h2 ↦ h (a := m • p) (by simpa using h1) (by simpa using h2)

/-- An un-branched `n`-flower (`n ≥ 4`) is univalent iff its `u`-parameter vector satisfies
conditions `(A)` and `(B)`. -/
theorem isUnivalent_iff_condA_condB {n : ℕ} (hn : 4 ≤ n) {F : ClosedFlower n (by omega)}
    (hF : F.IsUnbranched) :
    F.IsUnivalent ↔ UnivalentCondA hn F.uParam ∧ UnivalentCondB hn F.uParam := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hGu_eq : ∀ k : ℕ, (F.rotate k).uParam = cyclicShiftU (by omega) F.uParam k :=
    fun k ↦ funext fun i ↦ ClosedFlower.uParam_rotate F k i
  constructor
  · intro hUniv
    have hB : UnivalentCondB hn F.uParam := fun k j hj1 hj2 ↦ by
      set G := F.rotate k.1; have hGU := (ClosedFlower.isUnbranched_rotate F k.1).mpr hF
      have hGV := (ClosedFlower.isUnivalent_normalize G).mpr
        ((ClosedFlower.isUnivalent_rotate F k.1).mpr hUniv)
      rw [← hGu_eq k.1, normRadOfParam_eq_normRad hn hGU]
      have hdisj := hGV ⟨0, by omega⟩ j
        (fun he ↦ by have := congr_arg Fin.val he; dsimp at this; omega)
      rw [G.normalize_isNormalized.2.1,
        ClosedFlower.normalize_petal_eq_normPetal hGU j (by omega)] at hdisj
      exact (normC0_disjoint_normPetal_iff _ _).mp hdisj
    refine ⟨fun k ↦ ?_, hB⟩
    set G := F.rotate k.1; have hGU := (ClosedFlower.isUnbranched_rotate F k.1).mpr hF
    have hGV := (ClosedFlower.isUnivalent_normalize G).mpr
      ((ClosedFlower.isUnivalent_rotate F k.1).mpr hUniv)
    have ht_last : G.normTang ⟨n - 1, by omega⟩ = 2 * Real.sqrt 3 * F.uParam k := by
      rw [ClosedFlower.normTang_last hGU, ClosedFlower.uParam_rotate]
      congr 2; ext; simp [finShift_val, Nat.mod_eq_of_lt k.2]
    constructor
    · have hdisj := hGV ⟨1, by omega⟩ ⟨n - 1, by omega⟩
        (fun he ↦ by have := congr_arg Fin.val he; dsimp at this; omega)
      rw [G.normalize_isNormalized.2.2, normC1_def,
        ClosedFlower.normalize_petal_eq_normPetal hGU ⟨n - 1, by omega⟩ (by dsimp; omega)] at hdisj
      have hle := (normPetal_disjoint_iff 0 _ zero_lt_one _).mp hdisj
      rw [ClosedFlower.normRad_last hGU, sub_zero, mul_one, mul_one] at hle
      have ht_pos := ClosedFlower.normTang_strictMono hGU (i := ⟨1, by omega⟩)
        (j := ⟨n - 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
      rw [ClosedFlower.normTang_one] at ht_pos; rw [div_le_iff₀ h3]; nlinarith
    · have hr_le : ∀ j : Fin n, 1 ≤ j.1 → G.normRad j ≤ 1 := fun j hj ↦ by
        by_cases h1 : j.1 = 1
        · rw [show j = ⟨1, by omega⟩ from Fin.ext h1, ClosedFlower.normRad_one]
        · by_cases hlast : j.1 = n - 1
          · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext hlast, ClosedFlower.normRad_last hGU]
          · rw [← normRadOfParam_eq_normRad hn hGU, hGu_eq k.1]; exact hB k j (by omega) (by omega)
      have htel : ∀ {m : ℕ} (hm : m ≤ n - 2), G.normTang ⟨m + 1, by omega⟩ ≤ 2 * (m : ℝ) := by
        intro m; induction m with
        | zero => intro _; simp [ClosedFlower.normTang_one]
        | succ r ih =>
          intro hr
          have hsub := delta_eq_two_mul_sqrt_prod hn hGU (j := r + 1) (by omega) (by omega)
          have hr1 := hr_le ⟨r + 1, by omega⟩ (by dsimp; omega)
          have hr2 := hr_le ⟨r + 2, by omega⟩ (by dsimp; omega)
          have hr2p := (ClosedFlower.normRad_pos hGU ⟨r + 2, by omega⟩ (by dsimp; omega)).le
          have hsq : Real.sqrt (G.normRad ⟨r + 1, by omega⟩ * G.normRad ⟨r + 2, by omega⟩) ≤ 1 :=
            Real.sqrt_le_one.mpr (by nlinarith)
          have := ih (by omega); push_cast; linarith
      have hbound := htel le_rfl
      rw [show (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ by ext; simp; omega,
        ht_last] at hbound; rw [le_div_iff₀ h3]; linarith
  · rintro ⟨hA, hB⟩ a b hab
    obtain ⟨d, hd_lt, hd_pos, hshift⟩ :
        ∃ d : ℕ, ∃ hd : d < n, 0 < d ∧ finShift (by omega : 3 ≤ n) a.1 ⟨d, hd⟩ = b := by
      refine ⟨(b.1 + n - a.1) % n, Nat.mod_lt _ (by omega), ?_, ?_⟩
      · by_contra h0; push Not at h0; have hba : (b.1 + n - a.1) % n = 0 := Nat.le_zero.mp h0
        exact hab (Fin.ext (show b.1 = a.1 by
          by_cases hle : a.1 ≤ b.1
          · rw [show b.1 + n - a.1 = (b.1 - a.1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hba; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hba; omega).symm)
      · ext; simp only [finShift_val, Nat.mod_add_mod]
        rw [show b.1 + n - a.1 + a.1 = b.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
    by_cases hd1 : d = 1
    · exact (show finNext (by omega : 3 ≤ n) a = b by
          rw [← hshift]; ext; simp [finNext_val, finShift_val, hd1, add_comm]) ▸
        (F.tangAdj a).disjoint
    · by_cases hdn : d = n - 1
      · have hb : b = finPrev (by omega : 3 ≤ n) a := by
          rw [← hshift]; ext; simp [finShift_val, finPrev_val, hdn,
            show n - 1 + a.1 = a.1 + n - 1 by omega]
        exact (show finNext (by omega : 3 ≤ n) b = a by rw [hb, finNext_finPrev]) ▸
          (F.tangAdj b).disjoint.symm
      · by_cases hd2 : d = 2
        · set m := finNext (by omega : 3 ≤ n) a; set G := F.rotate m.1
          have hGU := (ClosedFlower.isUnbranched_rotate F m.1).mpr hF
          have hGp1 : G.petal ⟨1, by omega⟩ = F.petal b := by
            rw [ClosedFlower.rotate_petal]; congr 1; rw [← hshift]; ext
            simp only [finShift_val, m, finNext_val, Nat.add_mod_mod, hd2]; ring_nf
          have hGplast : G.petal ⟨n - 1, by omega⟩ = F.petal a := by
            rw [ClosedFlower.rotate_petal]; congr 1; ext
            simp only [finShift_val, m, finNext_val, Nat.add_mod_mod]
            rw [show n - 1 + (a.1 + 1) = a.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
          have hlo := (hA m).1; rw [div_le_iff₀ h3] at hlo
          have ht_ge : 2 ≤ G.normTang ⟨n - 1, by omega⟩ := by
            rw [ClosedFlower.normTang_last hGU, ClosedFlower.uParam_rotate]
            rw [show finShift (by omega : 3 ≤ n) m.1 ⟨0, by omega⟩ = m by
              ext; simp [finShift_val, Nat.mod_eq_of_lt m.2]]; linarith
          have hdisj := disjoint_openDisc_of_normalize G ⟨1, by omega⟩ ⟨n - 1, by omega⟩ (by
            rw [G.normalize_isNormalized.2.2, normC1_def,
              ClosedFlower.normalize_petal_eq_normPetal hGU ⟨n - 1, by omega⟩ (by dsimp; omega),
              normPetal_disjoint_iff, ClosedFlower.normRad_last hGU, sub_zero, mul_one, mul_one]
            nlinarith)
          rw [hGp1, hGplast] at hdisj; exact hdisj.symm
        · set G := F.rotate a.1; have hGU := (ClosedFlower.isUnbranched_rotate F a.1).mpr hF
          have hGp0 : G.petal ⟨0, by omega⟩ = F.petal a := by
            rw [ClosedFlower.rotate_petal]; congr 1; ext; simp [finShift_val, Nat.mod_eq_of_lt a.2]
          have hGpd : G.petal ⟨d, hd_lt⟩ = F.petal b := by rw [ClosedFlower.rotate_petal, hshift]
          have hr_le : G.normRad ⟨d, hd_lt⟩ ≤ 1 := by
            rw [← normRadOfParam_eq_normRad hn hGU, hGu_eq a.1]
            exact hB a ⟨d, hd_lt⟩ (by dsimp; omega) (by dsimp; omega)
          have hdisj := disjoint_openDisc_of_normalize G ⟨0, by omega⟩ ⟨d, hd_lt⟩ (by
            rw [G.normalize_isNormalized.2.1,
              ClosedFlower.normalize_petal_eq_normPetal hGU ⟨d, hd_lt⟩ (by dsimp; omega),
              normC0_disjoint_normPetal_iff]; exact hr_le)
          rwa [hGp0, hGpd] at hdisj

/-- Univalence criterion for `n ≥ 4`: `p ∈ univalentFlowerSpace n hn` iff `p` satisfies
conditions `(A)` and `(B)`. -/
theorem theorem_univalent {n : ℕ} (hn : 4 ≤ n) {p : Fin n → ℝ}
    (hp : p ∈ unbranchedFlowerSpace n hn) :
    p ∈ univalentFlowerSpace n hn ↔ UnivalentCondA hn p ∧ UnivalentCondB hn p := by
  obtain ⟨F, hU, rfl⟩ := (mem_unbranchedFlowerSpace_iff hn p).mp hp; constructor
  · rintro ⟨G, _, hGV, hGp⟩
    obtain ⟨m, hm, _⟩ :=
      ClosedFlower.existsUnique_psl_smul_of_schwarzian_eq (schwarzian_eq_of_uParam_eq hGp)
    exact (isUnivalent_iff_condA_condB hn hU).mp
      (by rw [← ClosedFlower.isUnivalent_smul F m, hm]; exact hGV)
  · exact fun hAB ↦ ⟨F, hU, (isUnivalent_iff_condA_condB hn hU).mpr hAB, rfl⟩

/-! ### Part 6: Branched Flowers (§4.6) -/

/-- Explicit normalized admissible branched 5-flower with `u₁ = u₂ = 1 / 2`, `r₂ = 4 / 3`,
`r₃ = 16`, `t₂ = 4 / √3`, `t₃ = -4 √3 < 0 = t₁`, and `t₄ = 8 - 4 √3 > 0`. -/
def branchedFiveFlower : ClosedFlower 5 (by omega) where
  center := normCenter
  petal := ![normC0, normC1, normPetal (4 / Real.sqrt 3) (4 / 3) (by norm_num),
    normPetal (-4 * Real.sqrt 3) 16 (by norm_num), normPetal (8 - 4 * Real.sqrt 3) 1 zero_lt_one]
  tangCenter i := by
    fin_cases i <;>
      first | exact normCenter_areTangent_normC0
            | exact by simpa [normC1_def] using normCenter_areTangent_normPetal 0 zero_lt_one
            | exact normCenter_areTangent_normPetal _ (by norm_num)
  tangAdj i := by
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases i
    · rw [finNext_eq_mk (by omega) _ 1 (by omega) (by decide)]; exact normC0_areTangent_normC1
    · rw [finNext_eq_mk (by omega) _ 2 (by omega) (by decide)]; dsimp only; rw [normC1_def]
      exact (normPetal_areTangent_iff _ _ zero_lt_one (by norm_num)).mpr
        (by field_simp [h3]; nlinarith [h3sq])
    · rw [finNext_eq_mk (by omega) _ 3 (by omega) (by decide)]; dsimp only
      exact (normPetal_areTangent_iff _ _ (by norm_num) (by norm_num)).mpr
        (by field_simp [h3]; nlinarith [h3sq, sq_nonneg (Real.sqrt 3 ^ 2 - 3)])
    · rw [finNext_eq_mk (by omega) _ 4 (by omega) (by decide)]; dsimp only
      exact (normPetal_areTangent_iff _ _ (by norm_num) zero_lt_one).mpr (by ring)
    · rw [finNext_eq_mk (by omega) _ 0 (by omega) (by decide)]
      exact ((normC0_areTangent_normPetal_iff _ zero_lt_one).mpr rfl).symm

/-- Existence of an explicit normalized admissible branched 5-flower. -/
theorem exists_branched_admissible_fiveFlower :
    ∃ F : ClosedFlower 5 (by omega), F.IsNormalized ∧ F.IsAdmissible ∧ ¬F.IsUnbranched ∧
      F.uParam 1 = 1 / 2 ∧ F.uParam 2 = 1 / 2 := by
  set F := branchedFiveFlower; have hN : F.IsNormalized := ⟨rfl, rfl, rfl⟩
  have h3 : 0 < Real.sqrt 3 := by positivity
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h43 : Real.sqrt (4 / 3) = 2 / Real.sqrt 3 := by rw [Real.sqrt_div (by norm_num), h4]
  have hnx := fun (i : Fin 5) (k : ℕ) (hk : k < 5) h ↦ finNext_eq_mk (by omega : 3 ≤ 5) i k hk h
  have hpv := fun (i : Fin 5) (k : ℕ) (hk : k < 5) h ↦ finPrev_eq_mk (by omega : 3 ≤ 5) i k hk h
  have hu0 : F.uParam 0 = (8 - 4 * Real.sqrt 3) / (2 * Real.sqrt 3) := by
    have h := sit1_intrinsicSchwarzian (P := (F.patch 0).flip) (t := 8 - 4 * Real.sqrt 3)
      (by rw [GeometricPatch.faceF_flip]
          exact TangentTriple.ext (by simp [F, branchedFiveFlower])
            (by simp [F, branchedFiveFlower])
            (by simp [F, hnx 0 1 (by omega) (by decide), branchedFiveFlower]))
      (by rw [GeometricPatch.flip_def]; dsimp only
          rw [ClosedFlower.patch_ca, hpv 0 4 (by omega) (by decide)]; rfl)
    rw [GeometricPatch.intrinsicSchwarzian_flip, ← ClosedFlower.schwarzian_def] at h
    rw [ClosedFlower.uParam_def, h]; ring
  have hu1 : F.uParam 1 = 1 / 2 := by
    have h := (sit2_intrinsicSchwarzian (P := F.patch 1) (t := 4 / Real.sqrt 3) (r := 4 / 3)
      (by norm_num)
      (TangentTriple.ext (by simp [F, branchedFiveFlower]) (by simp [F, branchedFiveFlower])
        (by simp [F, hpv 1 0 (by omega) (by decide), branchedFiveFlower]))
      (by rw [ClosedFlower.patch_cb, hnx 1 2 (by omega) (by decide)]; rfl)).1
    rw [← ClosedFlower.schwarzian_def, ← ClosedFlower.uParam_def] at h
    rw [h]; field_simp [h3.ne']; norm_num
  have hu2 : F.uParam 2 = 1 / 2 := by
    have h := sit34_intrinsicSchwarzian (P := F.patch 2) (t₀ := 4 / Real.sqrt 3) (r := 1)
      (R := 4 / 3) (ρ := 16) (σ := 1) (τ := -1) zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (TangentTriple.ext (by simp [F, branchedFiveFlower]) (by simp [F, branchedFiveFlower])
        (by rw [GeometricPatch.faceF_d2, ClosedFlower.patch_ca, hpv 2 1 (by omega) (by decide),
              sit34Face_d2]
            change normC1 = normPetal _ 1 zero_lt_one
            rw [normC1_def, normPetal_eq_iff, one_mul, h43]; exact ⟨by ring, rfl⟩))
      (by rw [ClosedFlower.patch_cb, hnx 2 3 (by omega) (by decide)]
          change normPetal (-4 * Real.sqrt 3) 16 (by norm_num) = normPetal _ 16 (by norm_num)
          rw [normPetal_eq_iff, Real.sqrt_mul (by norm_num), h43, h16]
          exact ⟨by field_simp [h3.ne']; nlinarith [h3sq], rfl⟩)
    rw [← ClosedFlower.schwarzian_def, ← ClosedFlower.uParam_def, div_one, h43,
      show (4 / 3 : ℝ) / 16 = 1 / 12 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one,
      show (12 : ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num), h4] at h
    rw [h]; field_simp [h3.ne']; nlinarith [h3sq]
  have hu3 : F.uParam 3 = (4 - 2 * Real.sqrt 3) / Real.sqrt 3 := by
    have h := sit34_intrinsicSchwarzian (P := F.patch 3) (t₀ := -4 * Real.sqrt 3) (r := 4 / 3)
      (R := 16) (ρ := 1) (σ := -1) (τ := 1) (by norm_num) (by norm_num) zero_lt_one
      (by norm_num) (by norm_num)
      (TangentTriple.ext (by simp [F, branchedFiveFlower]) (by simp [F, branchedFiveFlower])
        (by rw [GeometricPatch.faceF_d2, ClosedFlower.patch_ca, hpv 3 2 (by omega) (by decide),
              sit34Face_d2]
            change normPetal (4 / Real.sqrt 3) (4 / 3) (by norm_num) =
              normPetal _ (4 / 3) (by norm_num)
            rw [normPetal_eq_iff, Real.sqrt_mul (by norm_num), h43, h16]
            exact ⟨by field_simp [h3.ne']; nlinarith [h3sq], rfl⟩))
      (by rw [ClosedFlower.patch_cb, hnx 3 4 (by omega) (by decide)]
          change normPetal (8 - 4 * Real.sqrt 3) 1 zero_lt_one = normPetal _ 1 zero_lt_one
          rw [normPetal_eq_iff, mul_one, mul_one, h16]; exact ⟨by ring, rfl⟩)
    rw [← ClosedFlower.schwarzian_def, ← ClosedFlower.uParam_def, div_one, h16,
      show (16 : ℝ) / (4 / 3) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num), h4] at h
    rw [h]; ring
  have hu4 : F.uParam 4 = 1 / (4 * Real.sqrt 3) := by
    have h := sit2_reverse_intrinsicSchwarzian (P := F.patch 4) (t := 8 - 4 * Real.sqrt 3) (r := 16)
      (σ := 1) (by norm_num) (by norm_num) (by simp [F, branchedFiveFlower])
      (by simp [F, branchedFiveFlower])
      (by rw [ClosedFlower.patch_ca, hpv 4 3 (by omega) (by decide)]
          change normPetal (-4 * Real.sqrt 3) 16 (by norm_num) = normPetal _ 16 (by norm_num)
          rw [normPetal_eq_iff, h16]; exact ⟨by ring, rfl⟩)
      (by simp [F, hnx 4 0 (by omega) (by decide), branchedFiveFlower])
    rw [← ClosedFlower.schwarzian_def, ← ClosedFlower.uParam_def, h16] at h; rw [h]; ring
  refine ⟨F, hN, (ClosedFlower.isAdmissible_iff_uParam_pos F).mpr fun i ↦ ?_, fun hU ↦ ?_, hu1, hu2⟩
  · fin_cases i
    · change 0 < F.uParam 0; rw [hu0]; exact div_pos (by nlinarith [h3sq]) (by positivity)
    · change 0 < F.uParam 1; rw [hu1]; norm_num
    · change 0 < F.uParam 2; rw [hu2]; norm_num
    · change 0 < F.uParam 3; rw [hu3]; exact div_pos (by nlinarith [h3sq]) h3
    · change 0 < F.uParam 4; rw [hu4]; positivity
  · have hlt := ClosedFlower.normTang_strictMono hU (i := ⟨1, by omega⟩) (j := ⟨3, by omega⟩)
      (by dsimp; omega) (by dsimp; omega)
    rw [ClosedFlower.normTang_one] at hlt
    have hp3 := ClosedFlower.normalize_petal_eq_normPetal hU ⟨3, by omega⟩ (by dsimp; omega)
    rw [ClosedFlower.normalize_eq_self_of_isNormalized F hN] at hp3
    linarith [((normPetal_eq_iff _ _).mp hp3.symm).1]

/-- Degenerate branched 4-flower `{normCenter; normC0, normC1, normC0, normC1}` at `s = 1`. -/
def degenerateBranchedFourFlower : ClosedFlower 4 (by omega) where
  center := normCenter; petal := ![normC0, normC1, normC0, normC1]
  tangCenter i := by
    fin_cases i <;>
      first | exact normCenter_areTangent_normC0
            | exact by simpa [normC1_def] using normCenter_areTangent_normPetal 0 zero_lt_one
  tangAdj i := by
    fin_cases i
    · rw [finNext_eq_mk (by omega) _ 1 (by omega) (by decide)]; exact normC0_areTangent_normC1
    · rw [finNext_eq_mk (by omega) _ 2 (by omega) (by decide)]; exact normC0_areTangent_normC1.symm
    · rw [finNext_eq_mk (by omega) _ 3 (by omega) (by decide)]; exact normC0_areTangent_normC1
    · rw [finNext_eq_mk (by omega) _ 0 (by omega) (by decide)]; exact normC0_areTangent_normC1.symm

/-- Degenerate branched 4-flower limit: along `fourFlower u hu`, as `u → 0⁺`, `u' = 2 / (3 u) → +∞`;
at the non-admissible boundary `s = 1` (`u = 0`), `patchSample 1` identifies `cb = ca` and
`degenerateBranchedFourFlower` has `c₀ = c₂`, `c₁ = c₃`, and `s_i = 1` (`u_i = 0`) on every
spoke. -/
theorem degenerate_branched_fourFlower_limit :
    (∀ (u : ℝ) (hu : 0 < u),
      (fourFlower u hu).uParam 1 = u ∧ (fourFlower u hu).uParam 2 = 2 / (3 * u)) ∧
    Filter.Tendsto (fun u : ℝ ↦ 2 / (3 * u)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
    (patchSample 1).cb = baseCa ∧
    (patchOfFaceAndSchwarzian sit2Face 1).cb = normC0 ∧
    degenerateBranchedFourFlower.petal 0 = degenerateBranchedFourFlower.petal 2 ∧
    degenerateBranchedFourFlower.petal 1 = degenerateBranchedFourFlower.petal 3 ∧
    (∀ i : Fin 4, degenerateBranchedFourFlower.schwarzian i = 1 ∧
      degenerateBranchedFourFlower.uParam i = 0) ∧
    ¬degenerateBranchedFourFlower.IsAdmissible := by
  have h4 : ∀ (u : ℝ) (hu : 0 < u),
      (fourFlower u hu).uParam 1 = u ∧ (fourFlower u hu).uParam 2 = 2 / (3 * u) := fun u hu ↦ by
    have hpos : flowerCTailPos [u] := (flowerCTailPos_def _).mpr fun k hk ↦ by
      simp only [List.length_singleton] at hk; interval_cases k
      · simp
      · simp only [List.take_succ_cons, List.take_zero, flowerC_one]; positivity
    set G := unbranchedFlowerOfParams (n := 4) (le_refl 4) [u] rfl hpos
    have hGU := unbranchedFlowerOfParams_isUnbranched (le_refl 4) [u] rfl hpos
    have hGu1 : G.uParam 1 = u := by
      have hp := flowerParams_unbranchedFlowerOfParams (le_refl 4) [u] rfl hpos
      have h := list_getElem_eq_of_eq hp (i := 0) (by simp) (by simp)
      rwa [flowerParams_getElem] at h
    have hu1 : (fourFlower u hu).uParam 1 = u := by
      rw [← (show G.normalize = fourFlower u hu by
          convert normalize_eq_fourFlower hGU using 1; congr 1; exact hGu1.symm),
        ClosedFlower.uParam_normalize_apply, hGu1]
    have hprod := (lemma_4f_parameters (fourFlower_isUnbranchedNormalized u hu).isUnbranched).2.2
    rw [hu1] at hprod; exact ⟨hu1, by field_simp [hu.ne'] at hprod ⊢; linarith⟩
  have htend :
      Filter.Tendsto (fun u : ℝ ↦ 2 / (3 * u)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    rw [show (fun u : ℝ ↦ 2 / (3 * u)) = fun u : ℝ ↦ (2 / 3 : ℝ) * u⁻¹ by ext u; ring]
    exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero
  have hnx := fun (i : Fin 4) (k : ℕ) (hk : k < 4) h ↦ finNext_eq_mk (by omega : 3 ≤ 4) i k hk h
  have hpv := fun (i : Fin 4) (k : ℕ) (hk : k < 4) h ↦ finPrev_eq_mk (by omega : 3 ≤ 4) i k hk h
  have hsch : ∀ i : Fin 4, degenerateBranchedFourFlower.schwarzian i = 1 ∧
      degenerateBranchedFourFlower.uParam i = 0 := by
    have hs0 : degenerateBranchedFourFlower.schwarzian 0 = 1 := by
      have h := sit1_intrinsicSchwarzian (P := (degenerateBranchedFourFlower.patch 0).flip) (t := 0)
        (by rw [GeometricPatch.faceF_flip]; apply TangentTriple.ext <;>
          simp [hnx 0 1 (by omega) (by decide), degenerateBranchedFourFlower])
        (by rw [GeometricPatch.flip_def]; dsimp only
            rw [ClosedFlower.patch_ca, hpv 0 3 (by omega) (by decide)]
            change normC1 = normPetal 0 1 zero_lt_one; rw [normC1_def])
      rw [GeometricPatch.intrinsicSchwarzian_flip, ← ClosedFlower.schwarzian_def] at h
      simpa using h
    have hs1 : degenerateBranchedFourFlower.schwarzian 1 = 1 := by
      have hF : (degenerateBranchedFourFlower.patch 1).faceF = sit2Face := by
        apply TangentTriple.ext <;>
          simp [hpv 1 0 (by omega) (by decide), degenerateBranchedFourFlower]
      have hP : degenerateBranchedFourFlower.patch 1 = patchOfFaceAndSchwarzian sit2Face 1 :=
        GeometricPatch.ext
          (by rw [← GeometricPatch.faceF_d0, hF, ← GeometricPatch.faceF_d0,
            patchOfFaceAndSchwarzian_faceF])
          (by rw [← GeometricPatch.faceF_d1, hF, ← GeometricPatch.faceF_d1,
            patchOfFaceAndSchwarzian_faceF])
          (by rw [← GeometricPatch.faceF_d2, hF, ← GeometricPatch.faceF_d2,
            patchOfFaceAndSchwarzian_faceF])
          (by rw [ClosedFlower.patch_cb, hnx 1 2 (by omega) (by decide),
            sit2_patchOfFaceAndSchwarzian_cb_one]; rfl)
      rw [ClosedFlower.schwarzian_def, hP, patchOfFaceAndSchwarzian_intrinsicSchwarzian]
    have h02 : degenerateBranchedFourFlower.patch 2 = degenerateBranchedFourFlower.patch 0 := by
      apply GeometricPatch.ext <;> simp [hpv 2 1 (by omega) (by decide),
        hpv 0 3 (by omega) (by decide), hnx 2 3 (by omega) (by decide),
        hnx 0 1 (by omega) (by decide), degenerateBranchedFourFlower]
    have h13 : degenerateBranchedFourFlower.patch 3 = degenerateBranchedFourFlower.patch 1 := by
      apply GeometricPatch.ext <;> simp [hpv 3 2 (by omega) (by decide),
        hpv 1 0 (by omega) (by decide), hnx 3 0 (by omega) (by decide),
        hnx 1 2 (by omega) (by decide), degenerateBranchedFourFlower]
    have hs : ∀ i : Fin 4, degenerateBranchedFourFlower.schwarzian i = 1 := fun i ↦ by
      fin_cases i
      · exact hs0
      · exact hs1
      · simpa [ClosedFlower.schwarzian_def, h02] using hs0
      · simpa [ClosedFlower.schwarzian_def, h13] using hs1
    exact fun i ↦ ⟨hs i, by rw [ClosedFlower.uParam_def, hs i]; norm_num⟩
  exact ⟨h4, htend, patchSample_one, sit2_patchOfFaceAndSchwarzian_cb_one, rfl, rfl, hsch,
    fun hAdm ↦ by linarith [(ClosedFlower.isAdmissible_iff_uParam_pos _).mp hAdm 0, (hsch 0).2]⟩

end Papers.arxiv_2503_06334
