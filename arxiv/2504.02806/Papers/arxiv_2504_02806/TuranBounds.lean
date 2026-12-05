module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Vertex-Based Localization of Turán's Theorem", arXiv:2504.02806,
   https://arxiv.org/abs/2504.02806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 1 Turán Bounds, Floor-Turán Class, and Regular Turán Graphs

This module formalizes the Section 1 Turán-type bounds and extremal graph classes from
*Vertex-Based Localization of Turán's Theorem* (`arXiv:2504.02806`), proved under standard Lean
axioms on Mathlib's `SimpleGraph.turanGraph` and `SimpleGraph.turanNumber`, together with the
real-valued Turán edge bounds from `PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability`.

## Main declarations

- `IsFloorTuranPair`, `isFloorTuranPair_iff_nat_sq`, `isFloorTuranPair_iff_paper`: arithmetic
  condition characterizing when `turanNumber n r` equals `⌊n^2 * (r - 1) / (2 * r)⌋`.
- `turanNumber_eq_paper_binom`, `turanNumber_eq_paper_real`, `turanNumber_le_floor_nat`,
  `floor_mul_sq_sub_one_div_two_mul_eq`, `turanNumber_eq_floor_iff`,
  `turanNumber_eq_intFloor_iff`: exact formulas and floor-equality criteria for `turanNumber n r`.
- `IsFloorTuranGraph`, `IsRegularTuranGraph`: the floor-Turán extremal class `𝒮` and the class
  of regular Turán graphs, with isomorphism-invariance and basic instances (`⊥`, `⊤`).
- `turanGraph_cliqueNum_eq`, `exists_isNClique_turanGraph_mem`,
  `nonempty_iso_turanGraph_of_finpartition`, `nonempty_iso_turanGraph_of_parts`,
  `card_le_of_parts`, `isRegularTuranGraph_of_equal_parts`: clique and equipartition criteria for
  identifying Turán graphs.
- `turan_theorem`, `floor_turan_le`, `floor_turan_real_le`, `floor_turan_theorem`,
  `floor_turan_eq_iff_isFloorTuranGraph`, `weak_turan_theorem`,
  `weak_turan_eq_imp_isRegularTuranGraph`: the classical, floor, and weak Turán theorems.

## Source correspondence

- `\label{no. of edges}`, `\label{defnS}`: `IsFloorTuranPair`,
  `turanNumber_eq_paper_binom`, `turanNumber_eq_paper_real`, `turanNumber_eq_floor_iff`,
  `isFloorTuranPair_iff_paper`, `IsFloorTuranGraph`.
- `\label{th:Turan}`: `turan_theorem`.
- `\label{fturan_rem}`: `floor_turan_le`, `floor_turan_real_le`.
- `\label{fturan}`: `floor_turan_theorem`, `floor_turan_eq_iff_isFloorTuranGraph`.
- `\label{wturan}`: `weak_turan_theorem`, `weak_turan_eq_imp_isRegularTuranGraph`,
  `IsRegularTuranGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_02806

open Finset Fintype SimpleGraph

/-! ### 1. Floor-Turán Pair Predicate and Turán Number Formulas -/

/-- A pair `(n, r)` lies in the floor-Turán extremal regime when `0 < r` and
`(n % r) * (r - n % r) < 2 * r`, which holds if and only if
`turanNumber n r = n ^ 2 * (r - 1) / (2 * r)`. -/
def IsFloorTuranPair (n r : ℕ) : Prop :=
  0 < r ∧ (n % r) * (r - n % r) < 2 * r

theorem isFloorTuranPair_def (n r : ℕ) :
    IsFloorTuranPair n r ↔ 0 < r ∧ (n % r) * (r - n % r) < 2 * r :=
  Iff.rfl

@[simp, grind =]
theorem isFloorTuranPair_iff (n r : ℕ) :
    IsFloorTuranPair n r ↔ 0 < r ∧ (n % r) * (r - n % r) < 2 * r :=
  Iff.rfl

/-- Natural-number square characterization of `IsFloorTuranPair n r` for `0 < r`. -/
theorem isFloorTuranPair_iff_nat_sq {n r : ℕ} (hr : 0 < r) :
    IsFloorTuranPair n r ↔ n % r ≤ 2 ∨ r * (n % r - 2) < (n % r) ^ 2 := by
  set s := n % r
  have hs_lt : s < r := Nat.mod_lt n hr
  rw [isFloorTuranPair_iff]
  change 0 < r ∧ s * (r - s) < 2 * r ↔ s ≤ 2 ∨ r * (s - 2) < s ^ 2
  constructor
  · rintro ⟨-, hlt⟩
    by_cases hs2 : s ≤ 2
    · exact Or.inl hs2
    · right
      have hs_gt : 2 < s := Nat.lt_of_not_ge hs2
      zify [hs_lt.le, hs_gt.le] at hlt ⊢
      nlinarith
  · intro h
    refine ⟨hr, ?_⟩
    rcases h with hs2 | hsq
    · have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases hs_cases with hs0 | hs1 | hs2'
      · rw [hs0]; simpa using Nat.mul_pos (by decide : 0 < 2) hr
      · rw [hs1]; omega
      · rw [hs2']; omega
    · by_cases hs2 : s ≤ 2
      · have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases hs_cases with hs0 | hs1 | hs2'
        · rw [hs0]; simpa using Nat.mul_pos (by decide : 0 < 2) hr
        · rw [hs1]; omega
        · rw [hs2']; omega
      · have hs_gt : 2 < s := Nat.lt_of_not_ge hs2
        zify [hs_lt.le, hs_gt.le] at hsq ⊢
        nlinarith

/-- Real-valued characterization of `IsFloorTuranPair n r` for `0 < r`:
either `n % r ≤ 2` or `(r : ℝ) < (n % r) ^ 2 / (n % r - 2)`. -/
theorem isFloorTuranPair_iff_paper {n r : ℕ} (hr : 0 < r) :
    IsFloorTuranPair n r ↔
      n % r ≤ 2 ∨ (r : ℝ) < ((n % r : ℕ) : ℝ) ^ 2 / (((n % r : ℕ) : ℝ) - 2) := by
  rw [isFloorTuranPair_iff_nat_sq hr]
  by_cases hs2 : n % r ≤ 2
  · simp [hs2]
  · have hs_gt : 2 < n % r := Nat.lt_of_not_ge hs2
    have hsub_pos : (0 : ℝ) < ((n % r : ℕ) : ℝ) - 2 := by
      have : (2 : ℝ) < ((n % r : ℕ) : ℝ) := by exact_mod_cast hs_gt
      linarith
    simp only [hs2, false_or]
    rw [lt_div_iff₀ hsub_pos]
    have hcast : ((r * (n % r - 2) : ℕ) : ℝ) = (r : ℝ) * (((n % r : ℕ) : ℝ) - 2) := by
      have hs_ge : 2 ≤ n % r := hs_gt.le
      push_cast [hs_ge]
      ring
    constructor
    · intro h
      have h' : ((r * (n % r - 2) : ℕ) : ℝ) < (((n % r) ^ 2 : ℕ) : ℝ) := Nat.cast_lt.mpr h
      rw [hcast, Nat.cast_pow] at h'
      exact h'
    · intro h
      rw [← hcast, ← Nat.cast_pow] at h
      exact Nat.cast_lt.mp h

private lemma two_mul_r_dvd_sq_sub_mul {n r : ℕ} (hr : 0 < r) :
    2 * r ∣ (n ^ 2 - (n % r) ^ 2) * (r - 1) := by
  set s := n % r
  set q := n / r
  have hs_le_n : s ≤ n := Nat.mod_le n r
  have hs2_le_n2 : s ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hs_le_n 2
  have hr1 : 1 ≤ r := hr
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self (r : ℤ)
  have h_dvd_int : (2 * (r : ℤ)) ∣ ((n : ℤ) ^ 2 - (s : ℤ) ^ 2) * ((r : ℤ) - 1) := by
    refine ⟨(q : ℤ) * s * ((r : ℤ) - 1) + (q : ℤ) ^ 2 * k, ?_⟩
    have hnq : (n : ℤ) = (r : ℤ) * q + s := by exact_mod_cast (Nat.div_add_mod n r).symm
    rw [hnq]
    linear_combination (q : ℤ) ^ 2 * (r : ℤ) * hk
  apply Int.ofNat_dvd.mp
  push_cast [hs2_le_n2, hr1]
  exact h_dvd_int

private lemma two_mul_r_mul_turanNumber_add_mod {n r : ℕ} (hr : 0 < r) :
    2 * r * turanNumber n r + (n % r) * (r - n % r) = n ^ 2 * (r - 1) := by
  set s := n % r
  have hs_lt : s < r := Nat.mod_lt n hr
  have hs_le_n : s ≤ n := Nat.mod_le n r
  have hs2_le_n2 : s ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hs_le_n 2
  have hr1 : 1 ≤ r := hr
  have hdvd := two_mul_r_dvd_sq_sub_mul (n := n) hr
  have h_choose : 2 * s.choose 2 = s * (s - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
  have h_card : 2 * r * turanNumber n r = (n ^ 2 - s ^ 2) * (r - 1) + r * (s * (s - 1)) := by
    rw [turanNumber_eq, mul_add, Nat.mul_div_cancel' hdvd,
      show 2 * r * s.choose 2 = r * (2 * s.choose 2) by ring, h_choose]
  have hs_mul_sub : s * (s - 1) = s ^ 2 - s := by
    cases s with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have : (m + 1) * m = (m + 1) ^ 2 - (m + 1) := by
        have hsq : (m + 1) ^ 2 = (m + 1) * m + (m + 1) := by ring
        omega
      exact this
  have h_card' : 2 * r * turanNumber n r = (n ^ 2 - s ^ 2) * (r - 1) + r * (s ^ 2 - s) := by
    rw [h_card, hs_mul_sub]
  have hs_le_s2 : s ≤ s ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) s
  zify [hs_lt.le, hs2_le_n2, hr1, hs_le_s2] at h_card' ⊢
  linarith

/-- Exact real-valued formula for `turanNumber n r` (`0 < r`) in terms of `n`, `r`,
and `n % r`. -/
theorem turanNumber_eq_paper_real {n r : ℕ} (hr : 0 < r) :
    (turanNumber n r : ℝ) =
      ((r : ℝ) - 1) / (2 * (r : ℝ)) * ((n : ℝ) ^ 2 - ((n % r : ℕ) : ℝ) ^ 2) +
        ((n % r).choose 2 : ℝ) := by
  set s := n % r
  have hs_le_n : s ≤ n := Nat.mod_le n r
  have hs2_le_n2 : s ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hs_le_n 2
  have hr1 : 1 ≤ r := hr
  have hdvd := two_mul_r_dvd_sq_sub_mul (n := n) hr
  have hnat : 2 * r * (turanNumber n r - s.choose 2) = (n ^ 2 - s ^ 2) * (r - 1) := by
    rw [turanNumber_eq, Nat.add_sub_cancel, Nat.mul_div_cancel' hdvd]
  have hle : s.choose 2 ≤ turanNumber n r := by
    rw [turanNumber_eq]
    exact Nat.le_add_left _ _
  have hreal : (2 * (r : ℝ)) * ((turanNumber n r : ℝ) - (s.choose 2 : ℝ)) =
      ((n : ℝ) ^ 2 - (s : ℝ) ^ 2) * ((r : ℝ) - 1) := by
    have h1 := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast [hle, hs2_le_n2, hr1] at h1
    exact h1
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  apply mul_left_cancel₀ (show (2 * (r : ℝ)) ≠ 0 by positivity)
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  linarith

/-- Binomial formula for the Turán number of `n` vertices and `r > 0` parts. -/
theorem turanNumber_eq_paper_binom {n r : ℕ} (hr : 0 < r) :
    (turanNumber n r : ℝ) =
      (n.choose 2 : ℝ) - ((n % r : ℕ) : ℝ) * (((n / r + 1).choose 2 : ℝ)) -
        ((r - n % r : ℕ) : ℝ) * (((n / r).choose 2 : ℝ)) := by
  have hs_lt : n % r < r := Nat.mod_lt n hr
  have hchoose : ∀ k : ℕ, 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    intro k
    have hk : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    have hk' := congrArg (Nat.cast (R := ℝ)) hk
    cases k with
    | zero => simp
    | succ m =>
      push_cast at hk' ⊢
      linarith
  have hreal := turanNumber_eq_paper_real (n := n) hr
  have hnq : (n : ℝ) = (r : ℝ) * ((n / r : ℕ) : ℝ) + ((n % r : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n r).symm
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hrs : ((r - n % r : ℕ) : ℝ) = (r : ℝ) - ((n % r : ℕ) : ℝ) := by
    push_cast [hs_lt.le]
    rfl
  rw [hreal, hrs]
  apply mul_left_cancel₀ (show (2 * (r : ℝ)) ≠ 0 by positivity)
  have hcn := hchoose n
  have hcq1 := hchoose (n / r + 1)
  have hcq := hchoose (n / r)
  have hcs := hchoose (n % r)
  push_cast at hcq1
  field_simp [hr_ne]
  rw [hnq] at hcn ⊢
  linear_combination (r : ℝ) * hcs - (r : ℝ) * hcn + (r : ℝ) * ((n % r : ℕ) : ℝ) * hcq1 +
    (r : ℝ) * ((r : ℝ) - ((n % r : ℕ) : ℝ)) * hcq

/-- Natural-number floor upper bound on `turanNumber n r` for `0 < r`. -/
theorem turanNumber_le_floor_nat {n r : ℕ} (hr : 0 < r) :
    turanNumber n r ≤ n ^ 2 * (r - 1) / (2 * r) := by
  rw [Nat.le_div_iff_mul_le (by positivity)]
  calc
    turanNumber n r * (2 * r) ≤ 2 * r * turanNumber n r + n % r * (r - n % r) := by
      rw [mul_comm]
      exact Nat.le_add_right _ _
    _ = n ^ 2 * (r - 1) := two_mul_r_mul_turanNumber_add_mod hr

/-- Equality between the integer floor of `n^2 * (r - 1) / (2 * r)` and natural division
for `0 < r`. -/
theorem floor_mul_sq_sub_one_div_two_mul_eq {n r : ℕ} (hr : 0 < r) :
    Int.floor (((n : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ))) =
      ((n ^ 2 * (r - 1) / (2 * r) : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have hr1 : 1 ≤ r := hr
  have hdiv_le : n ^ 2 * (r - 1) / (2 * r) * (2 * r) ≤ n ^ 2 * (r - 1) :=
    Nat.div_mul_le_self _ _
  have hlt_div : n ^ 2 * (r - 1) < (n ^ 2 * (r - 1) / (2 * r) + 1) * (2 * r) := by
    have hdm := Nat.div_add_mod (n ^ 2 * (r - 1)) (2 * r)
    have hmod := Nat.mod_lt (n ^ 2 * (r - 1)) (by positivity : 0 < 2 * r)
    nlinarith
  have hr_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  constructor
  · rw [le_div_iff₀ hr_pos]
    have h1 : ((n ^ 2 * (r - 1) / (2 * r) * (2 * r) : ℕ) : ℝ) ≤
        ((n ^ 2 * (r - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hdiv_le
    push_cast [hr1] at h1
    exact h1
  · rw [div_lt_iff₀ hr_pos]
    have h2 : ((n ^ 2 * (r - 1) : ℕ) : ℝ) <
        (((n ^ 2 * (r - 1) / (2 * r) + 1) * (2 * r) : ℕ) : ℝ) := Nat.cast_lt.mpr hlt_div
    push_cast [hr1] at h2
    exact h2

/-- Characterization of when `turanNumber n r` attains the natural floor bound
`n ^ 2 * (r - 1) / (2 * r)`. -/
theorem turanNumber_eq_floor_iff {n r : ℕ} (hr : 0 < r) :
    turanNumber n r = n ^ 2 * (r - 1) / (2 * r) ↔ IsFloorTuranPair n r := by
  conv_lhs => rw [← two_mul_r_mul_turanNumber_add_mod hr]
  rw [Nat.mul_add_div (by positivity : 0 < 2 * r), isFloorTuranPair_iff]
  simp only [hr, true_and, Nat.left_eq_add, Nat.div_eq_zero_iff]
  omega

/-- Characterization of when `(turanNumber n r : ℤ)` attains the real floor bound
`⌊n ^ 2 * (r - 1) / (2 * r)⌋`. -/
theorem turanNumber_eq_intFloor_iff {n r : ℕ} (hr : 0 < r) :
    (turanNumber n r : ℤ) = Int.floor (((n : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ))) ↔
      IsFloorTuranPair n r := by
  rw [floor_mul_sq_sub_one_div_two_mul_eq hr, Int.ofNat_inj, turanNumber_eq_floor_iff hr]

/-! ### 2. The Floor-Turán Class `IsFloorTuranGraph` and Regular Turán Graphs -/

/-- A finite simple graph `G` belongs to the floor-Turán extremal class `𝒮` if it is
isomorphic to `turanGraph (Fintype.card V) r` for some `r > 0` satisfying
`IsFloorTuranPair (Fintype.card V) r`. -/
def IsFloorTuranGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ r : ℕ, 0 < r ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r) ∧
    IsFloorTuranPair (Fintype.card V) r

theorem isFloorTuranGraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsFloorTuranGraph G ↔
      ∃ r : ℕ, 0 < r ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r) ∧
        IsFloorTuranPair (Fintype.card V) r :=
  Iff.rfl

@[simp, grind =]
theorem isFloorTuranGraph_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsFloorTuranGraph G ↔
      ∃ r : ℕ, 0 < r ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r) ∧
        (Fintype.card V % r) * (r - Fintype.card V % r) < 2 * r := by
  constructor
  · rintro ⟨r, hr, hiso, hp⟩
    exact ⟨r, hr, hiso, hp.2⟩
  · rintro ⟨r, hr, hiso, hlt⟩
    exact ⟨r, hr, hiso, hr, hlt⟩

/-- `IsFloorTuranGraph` is preserved under graph isomorphism. -/
theorem IsFloorTuranGraph.congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsFloorTuranGraph G → IsFloorTuranGraph H := by
  rintro ⟨r, hr, ⟨f⟩, hp⟩
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  refine ⟨r, hr, ⟨⟨(e.symm.toEquiv.trans f.toEquiv).trans (finCongr hcard), ?_⟩⟩, ?_⟩
  · intro x y
    change (turanGraph (Fintype.card W) r).Adj (finCongr hcard (f (e.symm x)))
      (finCongr hcard (f (e.symm y))) ↔ H.Adj x y
    simp only [turanGraph_adj, finCongr_apply, Fin.val_cast]
    rw [← turanGraph_adj, f.map_rel_iff, e.symm.map_rel_iff]
  · rwa [← hcard]

theorem Iso.isFloorTuranGraph_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsFloorTuranGraph G ↔ IsFloorTuranGraph H :=
  ⟨IsFloorTuranGraph.congr e, IsFloorTuranGraph.congr e.symm⟩

/-- On a nonempty finite vertex type, any graph in `IsFloorTuranGraph` is realized by a
parameter `r` satisfying `1 ≤ r ≤ Fintype.card V`. -/
theorem isFloorTuranGraph_iff_exists_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} :
    IsFloorTuranGraph G ↔
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ Fintype.card V ∧
        Nonempty (G ≃g turanGraph (Fintype.card V) r) ∧
        IsFloorTuranPair (Fintype.card V) r := by
  constructor
  · rintro ⟨r, hr, ⟨f⟩, hp⟩
    by_cases hrn : r ≤ Fintype.card V
    · exact ⟨r, hr, hrn, ⟨f⟩, hp⟩
    · have hle : Fintype.card V ≤ r := Nat.le_of_not_ge hrn
      have htop : turanGraph (Fintype.card V) r = turanGraph (Fintype.card V) (Fintype.card V) := by
        rw [turanGraph_eq_top.mpr (Or.inr hle), turanGraph_eq_top.mpr (Or.inr le_rfl)]
      refine ⟨Fintype.card V, Fintype.card_pos, le_rfl, ⟨f.trans (by rw [htop])⟩, ?_⟩
      refine ⟨Fintype.card_pos, ?_⟩
      simp [Nat.mul_pos (by decide : 0 < 2) Fintype.card_pos]
  · rintro ⟨r, hr, -, hiso, hp⟩
    exact ⟨r, hr, hiso, hp⟩

/-- Every edgeless finite graph belongs to `IsFloorTuranGraph` (witnessed by `r = 1`). -/
theorem isFloorTuranGraph_bot {V : Type*} [Fintype V] :
    IsFloorTuranGraph (⊥ : SimpleGraph V) := by
  refine ⟨1, Nat.one_pos, ⟨⟨Fintype.equivFin V, ?_⟩⟩, Nat.one_pos, by simp [Nat.mod_one]⟩
  intro u v
  simp [turanGraph_one]

/-- Every complete finite graph belongs to `IsFloorTuranGraph`. -/
theorem isFloorTuranGraph_top {V : Type*} [Fintype V] :
    IsFloorTuranGraph (⊤ : SimpleGraph V) := by
  let r := max (Fintype.card V) 1
  have hr : 0 < r := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have hle : Fintype.card V ≤ r := le_max_left _ _
  have htop : turanGraph (Fintype.card V) r = ⊤ := turanGraph_eq_top.mpr (Or.inr hle)
  refine ⟨r, hr, ⟨⟨Fintype.equivFin V, ?_⟩⟩, hr, ?_⟩
  · intro u v
    rw [htop]
    simp [(Fintype.equivFin V).apply_eq_iff_eq]
  · by_cases hn : Fintype.card V = 0
    · simp [r, hn]
    · have hr_eq : r = Fintype.card V := max_eq_left (Nat.pos_of_ne_zero hn)
      rw [hr_eq, Nat.mod_self]
      simpa using Nat.mul_pos (by decide : 0 < 2) (Nat.pos_of_ne_zero hn)

/-- A graph isomorphic to `turanGraph n r` with `IsFloorTuranPair n r` belongs to
`IsFloorTuranGraph`. -/
theorem isFloorTuranGraph_of_iso_turanGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n r : ℕ} (e : G ≃g turanGraph n r) (hp : IsFloorTuranPair n r) :
    IsFloorTuranGraph G := by
  have hcard : Fintype.card V = n :=
    (Fintype.card_congr e.toEquiv).trans (Fintype.card_fin n)
  refine ⟨r, hp.1, ⟨⟨e.toEquiv.trans (finCongr hcard.symm), ?_⟩⟩, ?_⟩
  · intro x y
    change (turanGraph (Fintype.card V) r).Adj (finCongr hcard.symm (e x))
      (finCongr hcard.symm (e y)) ↔ G.Adj x y
    simp only [turanGraph_adj, finCongr_apply, Fin.val_cast]
    rw [← turanGraph_adj, e.map_rel_iff]
  · rwa [hcard]

/-- A finite simple graph `G` is a regular Turán graph if it is isomorphic to
`turanGraph (Fintype.card V) r` for some `r > 0` dividing `Fintype.card V`. -/
def IsRegularTuranGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ r : ℕ, 0 < r ∧ r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r)

theorem isRegularTuranGraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsRegularTuranGraph G ↔
      ∃ r : ℕ, 0 < r ∧ r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r) :=
  Iff.rfl

@[simp, grind =]
theorem isRegularTuranGraph_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsRegularTuranGraph G ↔
      ∃ r : ℕ, 0 < r ∧ r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r) :=
  Iff.rfl

/-- `IsRegularTuranGraph` is preserved under graph isomorphism. -/
theorem IsRegularTuranGraph.congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsRegularTuranGraph G → IsRegularTuranGraph H := by
  rintro ⟨r, hr, hdvd, ⟨f⟩⟩
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  refine ⟨r, hr, hcard ▸ hdvd, ⟨⟨(e.symm.toEquiv.trans f.toEquiv).trans (finCongr hcard), ?_⟩⟩⟩
  intro x y
  change (turanGraph (Fintype.card W) r).Adj (finCongr hcard (f (e.symm x)))
    (finCongr hcard (f (e.symm y))) ↔ H.Adj x y
  simp only [turanGraph_adj, finCongr_apply, Fin.val_cast]
  rw [← turanGraph_adj, f.map_rel_iff, e.symm.map_rel_iff]

theorem Iso.isRegularTuranGraph_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsRegularTuranGraph G ↔ IsRegularTuranGraph H :=
  ⟨IsRegularTuranGraph.congr e, IsRegularTuranGraph.congr e.symm⟩

/-- Every regular Turán graph belongs to `IsFloorTuranGraph`. -/
theorem IsRegularTuranGraph.isFloorTuranGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsRegularTuranGraph G) : IsFloorTuranGraph G := by
  rcases hG with ⟨r, hr, hdvd, hiso⟩
  refine ⟨r, hr, hiso, hr, ?_⟩
  rw [Nat.mod_eq_zero_of_dvd hdvd, zero_mul]
  exact Nat.mul_pos (by decide : 0 < 2) hr

/-- On a nonempty finite vertex type, any regular Turán graph is realized by a divisor `r`
satisfying `1 ≤ r ≤ Fintype.card V`. -/
theorem isRegularTuranGraph_iff_exists_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} :
    IsRegularTuranGraph G ↔
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ Fintype.card V ∧ r ∣ Fintype.card V ∧
        Nonempty (G ≃g turanGraph (Fintype.card V) r) := by
  constructor
  · rintro ⟨r, hr, hdvd, hiso⟩
    exact ⟨r, hr, Nat.le_of_dvd Fintype.card_pos hdvd, hdvd, hiso⟩
  · rintro ⟨r, hr, -, hdvd, hiso⟩
    exact ⟨r, hr, hdvd, hiso⟩

/-- Every edgeless finite graph is a regular Turán graph (`r = 1`). -/
theorem isRegularTuranGraph_bot {V : Type*} [Fintype V] :
    IsRegularTuranGraph (⊥ : SimpleGraph V) := by
  refine ⟨1, Nat.one_pos, one_dvd _, ⟨⟨Fintype.equivFin V, ?_⟩⟩⟩
  intro u v
  simp [turanGraph_one]

/-- Every complete finite graph is a regular Turán graph. -/
theorem isRegularTuranGraph_top {V : Type*} [Fintype V] :
    IsRegularTuranGraph (⊤ : SimpleGraph V) := by
  let r := max (Fintype.card V) 1
  have hr : 0 < r := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have hle : Fintype.card V ≤ r := le_max_left _ _
  have hdvd : r ∣ Fintype.card V := by
    by_cases hn : Fintype.card V = 0
    · simp [hn]
    · rw [show r = Fintype.card V from max_eq_left (Nat.pos_of_ne_zero hn)]
  have htop : turanGraph (Fintype.card V) r = ⊤ := turanGraph_eq_top.mpr (Or.inr hle)
  refine ⟨r, hr, hdvd, ⟨⟨Fintype.equivFin V, ?_⟩⟩⟩
  intro u v
  rw [htop]
  simp [(Fintype.equivFin V).apply_eq_iff_eq]

/-! ### 3. Turán Graph Clique and Equipartition Infrastructure -/

/-- For `1 ≤ r ≤ n`, the clique number of `turanGraph n r` equals `r`. -/
theorem turanGraph_cliqueNum_eq {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (turanGraph n r).cliqueNum = r := by
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨s, hs⟩ := (turanGraph n r).exists_isNClique_cliqueNum
    have hsub_le : r + 1 ≤ #s := hs.card_eq.symm ▸ hlt
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hsub_le
    exact turanGraph_cliqueFree (n := n) hr t ⟨hs.isClique.subset ht_sub, ht_card⟩
  · let s : Finset (Fin n) := Finset.univ.map ⟨Fin.castLE hrn, Fin.castLE_injective hrn⟩
    have hcl : (turanGraph n r).IsClique (s : Set (Fin n)) := by
      intro x hx y hy hne
      simp only [s, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_univ,
        true_and] at hx hy
      rcases hx with ⟨a, rfl⟩
      rcases hy with ⟨b, rfl⟩
      rw [turanGraph_adj]
      change a.1 % r ≠ b.1 % r
      rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2]
      intro hab
      exact hne (Fin.ext hab)
    calc
      r = #s := by simp [s]
      _ ≤ (turanGraph n r).cliqueNum := hcl.card_le_cliqueNum

/-- For `1 ≤ r ≤ n`, every vertex `v` of `turanGraph n r` lies in an `r`-clique. -/
theorem exists_isNClique_turanGraph_mem {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (v : Fin n) :
    ∃ s : Finset (Fin n), v ∈ s ∧ (turanGraph n r).IsNClique r s := by
  let f : Fin r → Fin n := fun j ↦
    if j.1 = v.1 % r then v else ⟨j.1, lt_of_lt_of_le j.2 hrn⟩
  have hf_mod : ∀ j : Fin r, (f j).1 % r = j.1 := by
    intro j
    dsimp only [f]
    split_ifs with hj
    · exact hj.symm
    · exact Nat.mod_eq_of_lt j.2
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    apply Fin.ext
    rw [← hf_mod j₁, ← hf_mod j₂, h]
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨⟨v.1 % r, Nat.mod_lt _ hr⟩, Finset.mem_univ _, ?_⟩
    simp [f]
  · intro x hx y hy hne
    simp only [Finset.coe_image, Finset.mem_coe, Finset.mem_univ, true_and,
      Set.mem_image] at hx hy
    rcases hx with ⟨j₁, rfl⟩
    rcases hy with ⟨j₂, rfl⟩
    rw [turanGraph_adj, hf_mod j₁, hf_mod j₂]
    intro hmod
    exact hne (congrArg f (Fin.ext hmod))
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- Any equipartition of `V` into `r` parts such that `G` is the complete multipartite graph
on those parts yields an isomorphism `G ≃g turanGraph (Fintype.card V) r`. -/
theorem nonempty_iso_turanGraph_of_finpartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (P : Finpartition (Finset.univ : Finset V))
    (hparts : #P.parts = r) (heq : P.IsEquipartition)
    (hadj : ∀ x y : V, G.Adj x y ↔ P.part x ≠ P.part y) :
    Nonempty (G ≃g turanGraph (Fintype.card V) r) := by
  obtain ⟨zm, zp⟩ := heq.exists_partPreservingEquiv
  let e : V ≃ Fin (Fintype.card V) :=
    ((Equiv.subtypeUnivEquiv Finset.mem_univ).symm.trans zm).trans (finCongr Finset.card_univ)
  refine ⟨e, ?_⟩
  intro x y
  rw [turanGraph_adj]
  have hpart := zp ⟨x, Finset.mem_univ x⟩ ⟨y, Finset.mem_univ y⟩
  have heq_adj : G.Adj x y ↔ P.part x ≠ P.part y := hadj x y
  rw [heq_adj, ne_eq, ne_eq, not_iff_not, hpart, hparts]
  rfl

/-- An indexed family of pairwise disjoint nonempty parts covering `V` has at most
`Fintype.card V` parts. -/
theorem card_le_of_parts {V : Type*} [Fintype V] {ι : Type*} [Fintype ι]
    (P : ι → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hne : ∀ i, (P i).Nonempty) : Fintype.card ι ≤ Fintype.card V := by
  choose f hf using hne
  refine Fintype.card_le_of_injective f ?_
  intro i j hij
  by_contra hne_ij
  exact (Finset.disjoint_left.mp (hdisj hne_ij)) (hf i) (hij ▸ hf j)

/-- An indexed family of pairwise disjoint nonempty parts covering `V`, whose sizes differ by
at most `1`, such that `G` is complete multipartite on those parts yields an isomorphism
`G ≃g turanGraph (Fintype.card V) (Fintype.card ι)`. -/
theorem nonempty_iso_turanGraph_of_parts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ι : Type*} [Fintype ι]
    (P : ι → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (huniv : Finset.univ.biUnion P = Finset.univ)
    (hne : ∀ i, (P i).Nonempty)
    (hequit : ∀ i j, (P i).card ≤ (P j).card + 1)
    (hadj : ∀ i j, ∀ x ∈ P i, ∀ y ∈ P j, G.Adj x y ↔ i ≠ j) :
    Nonempty (G ≃g turanGraph (Fintype.card V) (Fintype.card ι)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hemptyV : IsEmpty V := ⟨fun v ↦ by
      have hv : v ∈ Finset.univ.biUnion P := huniv.symm ▸ Finset.mem_univ v
      rcases Finset.mem_biUnion.mp hv with ⟨i, -, -⟩
      exact isEmptyElim i⟩
    have hcard0 : Fintype.card V = 0 := Fintype.card_eq_zero
    have hcardι0 : Fintype.card ι = 0 := Fintype.card_eq_zero
    rw [hcard0, hcardι0]
    refine ⟨Equiv.equivOfIsEmpty V (Fin 0), fun {x} ↦ isEmptyElim x⟩
  · have hP_inj : Function.Injective P := by
      intro i j hij
      by_contra hne_ij
      obtain ⟨x, hx⟩ := hne i
      exact (Finset.disjoint_left.mp (hdisj hne_ij)) hx (hij ▸ hx)
    let FP : Finpartition (Finset.univ : Finset V) :=
      Finpartition.ofExistsUnique (Finset.univ.image P)
        (fun p _ ↦ Finset.subset_univ p)
        (fun a _ ↦ by
          have ha : a ∈ Finset.univ.biUnion P := huniv.symm ▸ Finset.mem_univ a
          rcases Finset.mem_biUnion.mp ha with ⟨i, -, hai⟩
          refine ⟨P i, ⟨Finset.mem_image_of_mem P (Finset.mem_univ i), hai⟩, ?_⟩
          rintro t ⟨ht, hat⟩
          rcases Finset.mem_image.mp ht with ⟨j, -, rfl⟩
          by_cases hij : i = j
          · rw [hij]
          · exact False.elim ((Finset.disjoint_left.mp (hdisj hij)) hai hat))
        (by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro i hi
          exact (hne i).ne_empty hi)
    have hparts : #FP.parts = Fintype.card ι := by
      change #(Finset.univ.image P) = Fintype.card ι
      rw [Finset.card_image_of_injective _ hP_inj, Finset.card_univ]
    have heq : FP.IsEquipartition := by
      by_contra hnot
      rw [Finpartition.not_isEquipartition] at hnot
      rcases hnot with ⟨a, ha, b, hb, hlt⟩
      change a ∈ Finset.univ.image P at ha
      change b ∈ Finset.univ.image P at hb
      rcases Finset.mem_image.mp ha with ⟨i, -, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨j, -, rfl⟩
      exact absurd (hequit i j) (not_le_of_gt hlt)
    have hadj_fp : ∀ x y : V, G.Adj x y ↔ FP.part x ≠ FP.part y := by
      intro x y
      have hx : x ∈ Finset.univ.biUnion P := huniv.symm ▸ Finset.mem_univ x
      have hy : y ∈ Finset.univ.biUnion P := huniv.symm ▸ Finset.mem_univ y
      rcases Finset.mem_biUnion.mp hx with ⟨i, -, hxi⟩
      rcases Finset.mem_biUnion.mp hy with ⟨j, -, hyj⟩
      have hpx : FP.part x = P i :=
        FP.part_eq_of_mem (Finset.mem_image_of_mem P (Finset.mem_univ i)) hxi
      have hpy : FP.part y = P j :=
        FP.part_eq_of_mem (Finset.mem_image_of_mem P (Finset.mem_univ j)) hyj
      rw [hpx, hpy, hadj i j x hxi y hyj, hP_inj.ne_iff]
    exact nonempty_iso_turanGraph_of_finpartition FP hparts heq hadj_fp

/-- A complete multipartite graph on an indexed family of pairwise disjoint nonempty equal-size
parts covering `V` (with nonempty index type) is a regular Turán graph. -/
theorem isRegularTuranGraph_of_equal_parts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (huniv : Finset.univ.biUnion P = Finset.univ)
    (hne : ∀ i, (P i).Nonempty)
    (hequal : ∀ i j, (P i).card = (P j).card)
    (hadj : ∀ i j, ∀ x ∈ P i, ∀ y ∈ P j, G.Adj x y ↔ i ≠ j) :
    IsRegularTuranGraph G := by
  let i₀ : ι := Classical.arbitrary ι
  have hdvd : Fintype.card ι ∣ Fintype.card V := by
    refine ⟨(P i₀).card, ?_⟩
    calc
      Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ = (Finset.univ.biUnion P).card := by rw [huniv]
      _ = ∑ i : ι, (P i).card :=
        Finset.card_biUnion fun i _ j _ hij ↦ hdisj hij
      _ = ∑ _i : ι, (P i₀).card :=
        Finset.sum_congr rfl fun i _ ↦ hequal i i₀
      _ = Fintype.card ι * (P i₀).card := by simp
  refine ⟨Fintype.card ι, Fintype.card_pos, hdvd, ?_⟩
  exact nonempty_iso_turanGraph_of_parts P hdisj huniv hne
    (fun i j ↦ (hequal i j).le.trans (Nat.le_succ _)) hadj

/-! ### 4. Section 1 Turán Theorems -/

/-- **Turán's theorem**: any `K_{r+1}`-free finite simple graph `G` (`r > 0`) has at most
`turanNumber (Fintype.card V) r` edges, with equality if and only if `G` is isomorphic to
`turanGraph (Fintype.card V) r`. -/
theorem turan_theorem {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hr : 0 < r) (hcf : G.CliqueFree (r + 1)) :
    #G.edgeFinset ≤ turanNumber (Fintype.card V) r ∧
      (#G.edgeFinset = turanNumber (Fintype.card V) r ↔
        Nonempty (G ≃g turanGraph (Fintype.card V) r)) := by
  refine ⟨hcf.card_edgeFinset_le, ?_⟩
  constructor
  · intro heq
    have hmax : G.IsTuranMaximal r :=
      ⟨hcf, fun G' _ hG' ↦ hG'.card_edgeFinset_le.trans_eq heq.symm⟩
    exact (isTuranMaximal_iff_nonempty_iso_turanGraph hr).mp hmax
  · rintro ⟨e⟩
    simpa [turanNumber] using e.card_edgeFinset_eq

/-- Floor-Turán edge upper bound in `ℕ`: every `K_{r+1}`-free graph on `n` vertices (`r > 0`)
has at most `n ^ 2 * (r - 1) / (2 * r)` edges. -/
theorem floor_turan_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hr : 0 < r) (hcf : G.CliqueFree (r + 1)) :
    #G.edgeFinset ≤ Fintype.card V ^ 2 * (r - 1) / (2 * r) :=
  hcf.card_edgeFinset_le.trans (turanNumber_le_floor_nat hr)

/-- Floor-Turán edge upper bound in `ℝ` using `Int.floor`. -/
theorem floor_turan_real_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hr : 0 < r) (hcf : G.CliqueFree (r + 1)) :
    (G.edgeFinset.card : ℝ) ≤
      Int.floor (((Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ))) := by
  rw [floor_mul_sq_sub_one_div_two_mul_eq hr]
  exact_mod_cast floor_turan_le hr hcf

/-- **Floor-Turán theorem**: a `K_{r+1}`-free graph `G` (`r > 0`) on `n` vertices has at most
`n ^ 2 * (r - 1) / (2 * r)` edges, with equality if and only if
`G ≃g turanGraph n r` and `IsFloorTuranPair n r`. -/
theorem floor_turan_theorem {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hr : 0 < r) (hcf : G.CliqueFree (r + 1)) :
    #G.edgeFinset ≤ Fintype.card V ^ 2 * (r - 1) / (2 * r) ∧
      (#G.edgeFinset = Fintype.card V ^ 2 * (r - 1) / (2 * r) ↔
        Nonempty (G ≃g turanGraph (Fintype.card V) r) ∧
          IsFloorTuranPair (Fintype.card V) r) := by
  refine ⟨floor_turan_le hr hcf, ?_⟩
  have h1 : #G.edgeFinset ≤ turanNumber (Fintype.card V) r := hcf.card_edgeFinset_le
  have h2 : turanNumber (Fintype.card V) r ≤ Fintype.card V ^ 2 * (r - 1) / (2 * r) :=
    turanNumber_le_floor_nat hr
  constructor
  · intro heq
    have h_eq1 : #G.edgeFinset = turanNumber (Fintype.card V) r := by omega
    have h_eq2 : turanNumber (Fintype.card V) r = Fintype.card V ^ 2 * (r - 1) / (2 * r) := by
      omega
    exact ⟨(turan_theorem hr hcf).2.mp h_eq1, (turanNumber_eq_floor_iff hr).mp h_eq2⟩
  · rintro ⟨hiso, hp⟩
    rw [(turan_theorem hr hcf).2.mpr hiso, (turanNumber_eq_floor_iff hr).mpr hp]

private lemma iso_cliqueNum_le {V W : Type*} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.cliqueNum ≤ H.cliqueNum := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  let s' : Finset W := s.map e.toEquiv.toEmbedding
  have hcl : H.IsClique (s' : Set W) := by
    intro x hx y hy hne
    simp only [s', Finset.coe_map, Set.mem_image, Finset.mem_coe,
      Function.Embedding.coeFn_mk] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    change H.Adj (e a) (e b)
    rw [e.map_rel_iff]
    exact hs.isClique ha hb fun hab ↦ hne (congrArg e hab)
  have hcard : s'.card = G.cliqueNum := by simp [s', hs.card_eq]
  exact hcard ▸ hcl.card_le_cliqueNum

private lemma iso_cliqueNum_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.cliqueNum = H.cliqueNum :=
  le_antisymm (iso_cliqueNum_le e) (iso_cliqueNum_le e.symm)

/-- When `1 ≤ r ≤ Fintype.card V`, a `K_{r+1}`-free graph `G` attains the floor-Turán bound
`n ^ 2 * (r - 1) / (2 * r)` if and only if `G ≃g turanGraph n r` and `IsFloorTuranGraph G`. -/
theorem floor_turan_eq_iff_isFloorTuranGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 0 < r) (hrn : r ≤ Fintype.card V)
    (hcf : G.CliqueFree (r + 1)) :
    #G.edgeFinset = Fintype.card V ^ 2 * (r - 1) / (2 * r) ↔
      Nonempty (G ≃g turanGraph (Fintype.card V) r) ∧ IsFloorTuranGraph G := by
  rw [(floor_turan_theorem hr hcf).2]
  constructor
  · rintro ⟨hiso, hp⟩
    exact ⟨hiso, r, hr, hiso, hp⟩
  · rintro ⟨⟨e⟩, hFTG⟩
    have : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le hr hrn)
    obtain ⟨r', hr', hr'n, ⟨e'⟩, hp'⟩ := isFloorTuranGraph_iff_exists_le.mp hFTG
    have hclq : (turanGraph (Fintype.card V) r).cliqueNum =
        (turanGraph (Fintype.card V) r').cliqueNum :=
      iso_cliqueNum_eq (e.symm.trans e')
    rw [turanGraph_cliqueNum_eq hr hrn, turanGraph_cliqueNum_eq hr' hr'n] at hclq
    subst hclq
    exact ⟨⟨e⟩, hp'⟩

/-- **Weak Turán theorem**: a `K_{r+1}`-free finite simple graph `G` (`r > 0`) on `n` vertices has
at most `n ^ 2 * (r - 1) / (2 * r)` edges as a real number, with equality if and only if
`G ≃g turanGraph n r` and `r ∣ n`. -/
theorem weak_turan_theorem {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hr : 0 < r) (hcf : G.CliqueFree (r + 1)) :
    (G.edgeFinset.card : ℝ) ≤
        ((Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) ∧
      ((G.edgeFinset.card : ℝ) =
          ((Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) ↔
        Nonempty (G ≃g turanGraph (Fintype.card V) r) ∧ r ∣ Fintype.card V) := by
  set n := Fintype.card V
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have hform : (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) =
      ((n : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) := by
    field_simp [hr_ne]
  have h1 : (G.edgeFinset.card : ℝ) ≤ ((turanGraph n r).edgeFinset.card : ℝ) := by
    exact_mod_cast hcf.card_edgeFinset_le
  have h2 : ((turanGraph n r).edgeFinset.card : ℝ) ≤
      ((n : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) :=
    hform ▸ card_edgeFinset_turanGraph_le_real n r hr
  refine ⟨h1.trans h2, ?_⟩
  constructor
  · intro heq
    have heq1 : (G.edgeFinset.card : ℝ) = ((turanGraph n r).edgeFinset.card : ℝ) := by linarith
    have heq2 : ((turanGraph n r).edgeFinset.card : ℝ) =
        (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) := by linarith
    have heq1_nat : #G.edgeFinset = turanNumber n r := by exact_mod_cast heq1
    exact ⟨(turan_theorem hr hcf).2.mp heq1_nat,
      (card_edgeFinset_turanGraph_eq_iff_dvd n r hr).mp heq2⟩
  · rintro ⟨hiso, hdvd⟩
    have heq1_nat : #G.edgeFinset = turanNumber n r := (turan_theorem hr hcf).2.mpr hiso
    have heq1 : (G.edgeFinset.card : ℝ) = ((turanGraph n r).edgeFinset.card : ℝ) := by
      exact_mod_cast heq1_nat
    have heq2 : ((turanGraph n r).edgeFinset.card : ℝ) =
        (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) :=
      (card_edgeFinset_turanGraph_eq_iff_dvd n r hr).mpr hdvd
    linarith

/-- Any `K_{r+1}`-free graph (`r > 0`) attaining equality in the real-valued weak Turán bound
is a regular Turán graph. -/
theorem weak_turan_eq_imp_isRegularTuranGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 0 < r) (hcf : G.CliqueFree (r + 1))
    (heq : (G.edgeFinset.card : ℝ) =
      ((Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ))) :
    IsRegularTuranGraph G := by
  obtain ⟨hiso, hdvd⟩ := (weak_turan_theorem hr hcf).2.mp heq
  exact ⟨r, hr, hdvd, hiso⟩

end Papers.arxiv_2504_02806
