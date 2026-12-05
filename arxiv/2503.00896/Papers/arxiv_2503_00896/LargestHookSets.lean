

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, Lihong Yang, "A Self-Conjugate
   Partition Analog of $(t,t+1)$-Core Partitions with Distinct Parts", arXiv:2503.00896,
   https://arxiv.org/abs/2503.00896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00896.LargestLemmas

/-!
# Extremal Main-Diagonal Hook Sets for $\mathcal{DS}(t)$ (`arXiv:2503.00896`)

Lean 4 formalization of the extremal hook-set construction and uniqueness proof from Section 3 of
Huan Xiong and Lihong Yang,
*A Self-Conjugate Partition Analog of $(t, t+1)$-Core Partitions with Distinct Parts*
(`main.tex`, lines 840–1183):

1. **Canonical split-hook family**: `YoungDiagram.splitPrefix`, `YoungDiagram.splitSuffix`,
   `YoungDiagram.splitHooks`, `YoungDiagram.optimalSplitParams`, and
   `YoungDiagram.optimalMaxHooks` construct the maximizing main-diagonal hook sets from a $4$-step
   prefix of length $\ell$ and a $6$-step suffix of length $m$.
2. **Rational sum formulas**: For $t \ge 6$, `optimalMaxHooks t` belongs to `dsHookSets t` and
   evaluates over $\mathbb{Q}$ to the three floor expressions of `Theorem \ref{largest}`.
3. **Extremality and uniqueness**: For $t \ge 6$, `optimalMaxHooks t` is the unique hook set in
   `dsHookSets t` maximizing the element sum
   (`YoungDiagram.eq_optimalMaxHooks_of_largest_dsHookSets`,
   `YoungDiagram.existsUnique_largest_dsHookSets`).

## Main declarations

- `YoungDiagram.splitPrefix`, `YoungDiagram.splitSuffix`, `YoungDiagram.splitHooks`,
  `YoungDiagram.optimalSplitParams`, `YoungDiagram.optimalMaxHooks`.
- `YoungDiagram.optimalMaxHooks_mem_dsHookSets`,
  `YoungDiagram.sum_optimalMaxHooks_caseOne`, `YoungDiagram.sum_optimalMaxHooks_caseTwo`,
  `YoungDiagram.sum_optimalMaxHooks_caseThree`.
- `YoungDiagram.eq_optimalMaxHooks_of_largest_dsHookSets`,
  `YoungDiagram.existsUnique_largest_dsHookSets`.

## Source correspondence

- `main.tex`:
  - Section 3 proof of `Theorem \ref{largest}` (lines 840–1183, hook-set construction and
    uniqueness for $t \ge 6$): `YoungDiagram.splitPrefix`, `YoungDiagram.splitSuffix`,
    `YoungDiagram.splitHooks`, `YoungDiagram.optimalSplitParams`, `YoungDiagram.optimalMaxHooks`,
    `YoungDiagram.eq_optimalMaxHooks_of_largest_dsHookSets`,
    `YoungDiagram.existsUnique_largest_dsHookSets`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2503_00896

private theorem two_mul_add_one_div_twelve (t : ℕ) : (2 * t + 1) / 12 = t / 6 := by omega

private theorem floor_two_mul_add_one_div_twelve (t : ℕ) :
    Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) = ((t / 6 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff, Int.cast_natCast]
  have h1 : (12 : ℚ) * ((t / 6 : ℕ) : ℚ) ≤ ((2 * t + 1 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 12 * (t / 6) ≤ 2 * t + 1)
  have h2 : ((2 * t + 1 : ℕ) : ℚ) < (12 : ℚ) * (((t / 6 : ℕ) : ℚ) + 1) := by
    exact_mod_cast (by omega : 2 * t + 1 < 12 * (t / 6 + 1))
  exact ⟨(le_div_iff₀ (by norm_num)).mpr (by linarith),
    (div_lt_iff₀ (by norm_num)).mpr (by linarith)⟩

namespace YoungDiagram
open _root_.YoungDiagram

/-! ### Part 1: Canonical Split Hook Sets (`4`-Prefix and `6`-Suffix) -/

/-- The `4`-step upper prefix `{2 * t - 1 - 4 * i | i < ℓ}` of main diagonal hook lengths. -/
def splitPrefix (t ℓ : ℕ) : Finset ℕ :=
  (Finset.range ℓ).image fun i ↦ 2 * t - 1 - 4 * i

/-- Definitional formula for `YoungDiagram.splitPrefix`. -/
theorem splitPrefix_def (t ℓ : ℕ) :
    splitPrefix t ℓ = (Finset.range ℓ).image fun i ↦ 2 * t - 1 - 4 * i := rfl

/-- Membership characterization for `YoungDiagram.splitPrefix`. -/
@[simp, grind =]
theorem mem_splitPrefix_iff {t ℓ x : ℕ} :
    x ∈ splitPrefix t ℓ ↔ ∃ i < ℓ, 2 * t - 1 - 4 * i = x := by
  simp [splitPrefix_def]

/-- Cardinality of `YoungDiagram.splitPrefix t ℓ` when `4 * ℓ ≤ 2 * t + 2`. -/
theorem card_splitPrefix {t ℓ : ℕ} (h : 4 * ℓ ≤ 2 * t + 2) : (splitPrefix t ℓ).card = ℓ := by
  rw [splitPrefix_def, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj heq
  rw [Finset.coe_range, Set.mem_Iio] at hi hj
  dsimp only at heq; omega

/-- Integer sum of `YoungDiagram.splitPrefix t ℓ` when `4 * ℓ ≤ 2 * t + 2`. -/
theorem sum_splitPrefix_int {t ℓ : ℕ} (h : 4 * ℓ ≤ 2 * t + 2) :
    (∑ x ∈ splitPrefix t ℓ, (x : ℤ)) = (ℓ : ℤ) * (2 * (t : ℤ) + 1 - 2 * (ℓ : ℤ)) := by
  induction ℓ with
  | zero => simp [splitPrefix_def]
  | succ k ih =>
    have hk : 4 * k ≤ 2 * t + 2 := by omega
    have hsplit : splitPrefix t (k + 1) = insert (2 * t - 1 - 4 * k) (splitPrefix t k) := by
      rw [splitPrefix_def, Finset.range_add_one, Finset.image_insert]; rfl
    have hnot : 2 * t - 1 - 4 * k ∉ splitPrefix t k := by
      rw [mem_splitPrefix_iff]; rintro ⟨i, hi, heq⟩; omega
    rw [hsplit, Finset.sum_insert hnot, Nat.cast_add, ih hk]
    have hcast : ((2 * t - 1 - 4 * k : ℕ) : ℤ) = 2 * (t : ℤ) - 1 - 4 * (k : ℤ) := by omega
    rw [hcast]; push_cast; ring

/-- The `6`-step suffix `{2 * t + 3 - 4 * ℓ - 6 * (j + 1) | j < m}` of main diagonal hooks. -/
def splitSuffix (t ℓ m : ℕ) : Finset ℕ :=
  (Finset.range m).image fun j ↦ 2 * t + 3 - 4 * ℓ - 6 * (j + 1)

/-- Definitional formula for `YoungDiagram.splitSuffix`. -/
theorem splitSuffix_def (t ℓ m : ℕ) :
    splitSuffix t ℓ m = (Finset.range m).image fun j ↦ 2 * t + 3 - 4 * ℓ - 6 * (j + 1) := rfl

/-- Membership characterization for `YoungDiagram.splitSuffix`. -/
@[simp, grind =]
theorem mem_splitSuffix_iff {t ℓ m x : ℕ} :
    x ∈ splitSuffix t ℓ m ↔ ∃ j < m, 2 * t + 3 - 4 * ℓ - 6 * (j + 1) = x := by
  simp [splitSuffix_def]

/-- Cardinality of `YoungDiagram.splitSuffix t ℓ m` when `4 * ℓ + 6 * m ≤ 2 * t + 2`. -/
theorem card_splitSuffix {t ℓ m : ℕ} (h : 4 * ℓ + 6 * m ≤ 2 * t + 2) :
    (splitSuffix t ℓ m).card = m := by
  rw [splitSuffix_def, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj heq
  rw [Finset.coe_range, Set.mem_Iio] at hi hj
  dsimp only at heq; omega

/-- Integer sum of `YoungDiagram.splitSuffix t ℓ m` when `4 * ℓ + 6 * m ≤ 2 * t + 2`. -/
theorem sum_splitSuffix_int {t ℓ m : ℕ} (h : 4 * ℓ + 6 * m ≤ 2 * t + 2) :
    (∑ x ∈ splitSuffix t ℓ m, (x : ℤ)) =
      (m : ℤ) * (2 * (t : ℤ) - 4 * (ℓ : ℤ) - 3 * (m : ℤ)) := by
  induction m with
  | zero => simp [splitSuffix_def]
  | succ k ih =>
    have hk : 4 * ℓ + 6 * k ≤ 2 * t + 2 := by omega
    have hsplit : splitSuffix t ℓ (k + 1) =
        insert (2 * t + 3 - 4 * ℓ - 6 * (k + 1)) (splitSuffix t ℓ k) := by
      rw [splitSuffix_def, Finset.range_add_one, Finset.image_insert]; rfl
    have hnot : 2 * t + 3 - 4 * ℓ - 6 * (k + 1) ∉ splitSuffix t ℓ k := by
      rw [mem_splitSuffix_iff]; rintro ⟨j, hj, heq⟩; omega
    rw [hsplit, Finset.sum_insert hnot, Nat.cast_add, ih hk]
    have hcast :
        ((2 * t + 3 - 4 * ℓ - 6 * (k + 1) : ℕ) : ℤ) =
          2 * (t : ℤ) + 3 - 4 * (ℓ : ℤ) - 6 * ((k : ℤ) + 1) := by omega
    rw [hcast]; push_cast; ring

/-- Combined split hook set consisting of the `4`-step prefix of length `ℓ` and `6`-step suffix of
length `m`. -/
def splitHooks (t ℓ m : ℕ) : Finset ℕ := splitPrefix t ℓ ∪ splitSuffix t ℓ m

/-- Definitional formula for `YoungDiagram.splitHooks`. -/
theorem splitHooks_def (t ℓ m : ℕ) :
    splitHooks t ℓ m = splitPrefix t ℓ ∪ splitSuffix t ℓ m := rfl

/-- Membership characterization for `YoungDiagram.splitHooks`. -/
@[simp, grind =]
theorem mem_splitHooks_iff {t ℓ m x : ℕ} :
    x ∈ splitHooks t ℓ m ↔ x ∈ splitPrefix t ℓ ∨ x ∈ splitSuffix t ℓ m := by
  simp [splitHooks_def]

/-- Disjointness of `splitPrefix t ℓ` and `splitSuffix t ℓ m` when `4 * ℓ + 6 * m ≤ 2 * t + 2`. -/
theorem disjoint_splitPrefix_splitSuffix {t ℓ m : ℕ} (h : 4 * ℓ + 6 * m ≤ 2 * t + 2) :
    Disjoint (splitPrefix t ℓ) (splitSuffix t ℓ m) := by
  refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  rw [mem_splitPrefix_iff] at hx1; rw [mem_splitSuffix_iff] at hx2
  rcases hx1 with ⟨i, hi, rfl⟩; rcases hx2 with ⟨j, hj, heq⟩; omega

/-- Cardinality of `YoungDiagram.splitHooks t ℓ m` when `4 * ℓ + 6 * m ≤ 2 * t + 2`. -/
theorem card_splitHooks {t ℓ m : ℕ} (h : 4 * ℓ + 6 * m ≤ 2 * t + 2) :
    (splitHooks t ℓ m).card = ℓ + m := by
  rw [splitHooks_def, Finset.card_union_of_disjoint (disjoint_splitPrefix_splitSuffix h),
    card_splitPrefix (by omega), card_splitSuffix h]

/-- Integer sum of `YoungDiagram.splitHooks t ℓ m` when `4 * ℓ + 6 * m ≤ 2 * t + 2`. -/
theorem sum_splitHooks_int {t ℓ m : ℕ} (h : 4 * ℓ + 6 * m ≤ 2 * t + 2) :
    (∑ x ∈ splitHooks t ℓ m, (x : ℤ)) =
      (ℓ : ℤ) * (2 * (t : ℤ) + 1 - 2 * (ℓ : ℤ)) +
        (m : ℤ) * (2 * (t : ℤ) - 4 * (ℓ : ℤ) - 3 * (m : ℤ)) := by
  rw [splitHooks_def, Finset.sum_union (disjoint_splitPrefix_splitSuffix h),
    sum_splitPrefix_int (by omega), sum_splitSuffix_int h]

/-- Every element of `YoungDiagram.splitHooks t ℓ m` is strictly positive when
`4 * ℓ + 6 * m ≤ 2 * t + 2`. -/
theorem pos_of_mem_splitHooks {t ℓ m x : ℕ} (h : 4 * ℓ + 6 * m ≤ 2 * t + 2)
    (hx : x ∈ splitHooks t ℓ m) : 0 < x := by
  rw [mem_splitHooks_iff, mem_splitPrefix_iff, mem_splitSuffix_iff] at hx
  rcases hx with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ <;> omega

private theorem splitHooks_subset_of_le {t ℓ m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    splitHooks t ℓ m₁ ⊆ splitHooks t ℓ m₂ := by
  intro x hx
  rw [mem_splitHooks_iff, mem_splitSuffix_iff] at hx ⊢
  rcases hx with hp | ⟨j, hj, rfl⟩
  · exact Or.inl hp
  · exact Or.inr ⟨j, lt_of_lt_of_le hj hm, rfl⟩

private theorem splitHooks_mem_dsHookSets_of_bounds {t ℓ m : ℕ} (ht : 6 ≤ t)
    (hpref : 4 * ℓ ≤ t + 1) (hsuff : 8 * ℓ + 6 * m ≤ 2 * t + 2)
    (hres : (t - ℓ) % 3 = 2 ∨ m = 0) :
    splitHooks t ℓ m ∈ dsHookSets t := by
  have hbound : 4 * ℓ + 6 * m ≤ 2 * t + 2 := by omega
  have hlow : ∀ y ∈ splitHooks t ℓ m, 4 * ℓ + 1 ≤ y := by
    intro y hy
    rw [mem_splitHooks_iff, mem_splitPrefix_iff, mem_splitSuffix_iff] at hy
    rcases hy with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ <;> omega
  have hmod3 : ∀ y ∈ splitSuffix t ℓ m, y ≠ t ∧ y ≠ t + 1 := by
    intro y hy
    rw [mem_splitSuffix_iff] at hy; rcases hy with ⟨j, hj, rfl⟩
    rcases hres with hmod | rfl
    · exact ⟨by omega, by omega⟩
    · omega
  rw [mem_dsHookSets_iff, isDSHookSet_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hyx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [mem_splitHooks_iff, mem_splitPrefix_iff] at hx
    rcases hx with ⟨i, hi, rfl⟩ | hy
    · rw [mem_qSet_iff]
      exact ⟨by omega, ⟨t - 1 - 2 * i, by omega⟩, by omega, by omega⟩
    · have hne := hmod3 x hy
      rw [mem_splitSuffix_iff] at hy; rcases hy with ⟨j, hj, rfl⟩
      rw [mem_qSet_iff]
      exact ⟨by omega, ⟨t + 1 - 2 * ℓ - 3 * (j + 1), by omega⟩, hne.1, hne.2⟩
  · rw [mem_splitHooks_iff, mem_splitPrefix_iff, mem_splitSuffix_iff] at hx hy
    rcases hx with ⟨i₁, hi₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ <;>
      rcases hy with ⟨i₂, hi₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ <;> omega
  · have hlowx := hlow x hx; have hlowy := hlow y hy
    rw [mem_splitHooks_iff] at hx hy
    rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
    · rw [mem_splitPrefix_iff] at hx1 hy1
      rcases hx1 with ⟨i₁, hi₁, rfl⟩; rcases hy1 with ⟨i₂, hi₂, rfl⟩; omega
    · rw [mem_splitPrefix_iff] at hx1; rcases hx1 with ⟨i, hi, rfl⟩; omega
    · rw [mem_splitPrefix_iff] at hy1; rcases hy1 with ⟨i, hi, rfl⟩; omega
    · rw [mem_splitSuffix_iff] at hx2 hy2
      rcases hx2 with ⟨j₁, hj₁, rfl⟩; rcases hy2 with ⟨j₂, hj₂, rfl⟩
      rcases hres with hmod | rfl
      · exact ⟨by omega, by omega⟩
      · omega

/-- Optimal `(ℓ, m)` split parameters for the largest-size partition in $\mathcal{DS}(t)$ when
`6 ≤ t` (returning `(0, 0)` for `t < 6`). -/
def optimalSplitParams (t : ℕ) : ℕ × ℕ :=
  if t < 6 then (0, 0)
  else
    let q := (2 * t + 1) / 12
    if (t - q) % 3 = 2 then (q, (t + 1 - 4 * q) / 3)
    else if (t - q) % 3 = 1 then
      if t = 8 ∨ t = 12 then (q + 1, 0) else (q + 2, (t - 7 - 4 * q) / 3)
    else (q + 1, (t - 3 - 4 * q) / 3)

/-- Definitional formula for `YoungDiagram.optimalSplitParams`. -/
theorem optimalSplitParams_def (t : ℕ) :
    optimalSplitParams t =
      if t < 6 then (0, 0)
      else
        let q := (2 * t + 1) / 12
        if (t - q) % 3 = 2 then (q, (t + 1 - 4 * q) / 3)
        else if (t - q) % 3 = 1 then
          if t = 8 ∨ t = 12 then (q + 1, 0) else (q + 2, (t - 7 - 4 * q) / 3)
        else (q + 1, (t - 3 - 4 * q) / 3) := rfl

/-- Canonical maximizing hook set for $\mathcal{DS}(t)$ (`6 ≤ t`) constructed from
`YoungDiagram.optimalSplitParams`. -/
def optimalMaxHooks (t : ℕ) : Finset ℕ :=
  splitHooks t (optimalSplitParams t).1 (optimalSplitParams t).2

/-- Definitional formula for `YoungDiagram.optimalMaxHooks`. -/
theorem optimalMaxHooks_def (t : ℕ) :
    optimalMaxHooks t = splitHooks t (optimalSplitParams t).1 (optimalSplitParams t).2 := rfl

private theorem optimalSplitParams_bounds {t : ℕ} (ht : 6 ≤ t) :
    4 * (optimalSplitParams t).1 ≤ t + 1 ∧
      8 * (optimalSplitParams t).1 + 6 * (optimalSplitParams t).2 ≤ 2 * t + 2 ∧
      ((t - (optimalSplitParams t).1) % 3 = 2 ∨ (optimalSplitParams t).2 = 0) := by
  rw [optimalSplitParams_def, ite_eq_right (by omega)]
  dsimp only
  rw [two_mul_add_one_div_twelve]
  set q := t / 6
  split_ifs with h2 h1 h812
  · dsimp only; refine ⟨by omega, by omega, Or.inl (by omega)⟩
  · dsimp only; refine ⟨by omega, by omega, Or.inr rfl⟩
  · dsimp only
    have h4q7 : 4 * q + 7 ≤ t := by omega
    refine ⟨by omega, by omega, Or.inl (by omega)⟩
  · dsimp only
    have h4q3 : 4 * q + 3 ≤ t := by omega
    refine ⟨by omega, by omega, Or.inl (by omega)⟩

private theorem eight_mul_add_six_mul_optimalSplitParams_eq {t : ℕ} (ht : 6 ≤ t)
    (hne : t ≠ 8 ∧ t ≠ 12) :
    8 * (optimalSplitParams t).1 + 6 * (optimalSplitParams t).2 = 2 * t + 2 := by
  rw [optimalSplitParams_def, ite_eq_right (by omega)]
  dsimp only; rw [two_mul_add_one_div_twelve]
  split_ifs with h2 h1 h812
  · dsimp only; omega
  · exfalso; exact h812.elim hne.1 hne.2
  · dsimp only; omega
  · dsimp only; omega

/-- For `6 ≤ t`, `YoungDiagram.optimalMaxHooks t` belongs to `YoungDiagram.dsHookSets t`. -/
theorem optimalMaxHooks_mem_dsHookSets {t : ℕ} (ht : 6 ≤ t) :
    optimalMaxHooks t ∈ dsHookSets t := by
  obtain ⟨h1, h2, h3⟩ := optimalSplitParams_bounds ht
  exact splitHooks_mem_dsHookSets_of_bounds ht h1 h2 h3

private theorem sum_optimalMaxHooks_rat_eq {t : ℕ} (ht : 6 ≤ t) :
    (∑ h ∈ optimalMaxHooks t, (h : ℚ)) =
      ((optimalSplitParams t).1 : ℚ) * (2 * (t : ℚ) + 1 - 2 * ((optimalSplitParams t).1 : ℚ)) +
        ((optimalSplitParams t).2 : ℚ) *
          (2 * (t : ℚ) - 4 * ((optimalSplitParams t).1 : ℚ) -
            3 * ((optimalSplitParams t).2 : ℚ)) := by
  obtain ⟨_, h2, _⟩ := optimalSplitParams_bounds ht
  have hsum := sum_splitHooks_int (by omega : 4 * (optimalSplitParams t).1 +
    6 * (optimalSplitParams t).2 ≤ 2 * t + 2)
  rw [← optimalMaxHooks_def] at hsum
  have hcast : ((∑ h ∈ optimalMaxHooks t, (h : ℤ) : ℤ) : ℚ) =
      ∑ h ∈ optimalMaxHooks t, (h : ℚ) := by
    rw [Int.cast_sum]; simp only [Int.cast_natCast]
  rw [← hcast, hsum]; push_cast; ring

private theorem rat_sub_div_three_eq {a b : ℕ} (hle : b ≤ a) (hdvd : 3 ∣ (a - b)) :
    (((a - b) / 3 : ℕ) : ℚ) = ((a : ℚ) - (b : ℚ)) / 3 := by
  have hm : 3 * ((a - b) / 3) = a - b := Nat.mul_div_cancel' hdvd
  have h1 : ((a - b : ℕ) : ℚ) = (a : ℚ) - (b : ℚ) := Nat.cast_sub hle
  have hmQ : (3 : ℚ) * (((a - b) / 3 : ℕ) : ℚ) = (a : ℚ) - (b : ℚ) := by
    rw [← h1]; exact_mod_cast hm
  linarith

/-- Rational sum formula for `YoungDiagram.optimalMaxHooks t` in Case (1) (`(t - t / 6) % 3 = 2`).
-/
theorem sum_optimalMaxHooks_caseOne {t : ℕ} (ht : 6 ≤ t) (hmod : (t - t / 6) % 3 = 2) :
    (∑ h ∈ optimalMaxHooks t, (h : ℚ)) =
      (1 / 3 : ℚ) * ((t : ℚ) - 1) *
          ((t : ℚ) + 1 - 4 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) +
        (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ) *
          (2 * (t : ℚ) + 1 - 2 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) := by
  have hpar : (optimalSplitParams t).1 = t / 6 ∧
      (optimalSplitParams t).2 = (t + 1 - 4 * (t / 6)) / 3 := by
    rw [optimalSplitParams_def, ite_eq_right (by omega)]; dsimp only
    rw [two_mul_add_one_div_twelve, ite_eq_left hmod]; exact ⟨rfl, rfl⟩
  have hmQ : ((optimalSplitParams t).2 : ℚ) = ((t : ℚ) + 1 - 4 * ((t / 6 : ℕ) : ℚ)) / 3 := by
    rw [hpar.2, rat_sub_div_three_eq (by omega) (by omega)]; push_cast; ring
  have hq_fl : (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ) = ((t / 6 : ℕ) : ℚ) := by
    rw [floor_two_mul_add_one_div_twelve]; norm_cast
  rw [sum_optimalMaxHooks_rat_eq ht, hq_fl, hpar.1, hmQ]; ring

/-- Rational sum formula for `YoungDiagram.optimalMaxHooks t` in Case (2) (`(t - t / 6) % 3 = 1`).
-/
theorem sum_optimalMaxHooks_caseTwo {t : ℕ} (ht : 6 ≤ t) (hmod : (t - t / 6) % 3 = 1) :
    (∑ h ∈ optimalMaxHooks t, (h : ℚ)) =
      (1 / 3 : ℚ) * ((t : ℚ) - 1) *
          ((t : ℚ) - 7 - 4 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) +
        ((Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ) + 2) *
          (2 * (t : ℚ) - 3 - 2 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) := by
  have hq_fl : (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ) = ((t / 6 : ℕ) : ℚ) := by
    rw [floor_two_mul_add_one_div_twelve]; norm_cast
  rw [sum_optimalMaxHooks_rat_eq ht, hq_fl]
  by_cases h812 : t = 8 ∨ t = 12
  · rcases h812 with rfl | rfl
    · have hp : optimalSplitParams 8 = (2, 0) := by decide
      rw [hp]; norm_num
    · have hp : optimalSplitParams 12 = (3, 0) := by decide
      rw [hp]; norm_num
  · have hpar : (optimalSplitParams t).1 = t / 6 + 2 ∧
        (optimalSplitParams t).2 = (t - 7 - 4 * (t / 6)) / 3 := by
      rw [optimalSplitParams_def, ite_eq_right (by omega)]; dsimp only
      rw [two_mul_add_one_div_twelve, ite_eq_right (by omega), ite_eq_left hmod,
        ite_eq_right h812]
      exact ⟨rfl, rfl⟩
    have hle : 4 * (t / 6) + 7 ≤ t := by omega
    have hmQ : ((optimalSplitParams t).2 : ℚ) = ((t : ℚ) - 7 - 4 * ((t / 6 : ℕ) : ℚ)) / 3 := by
      rw [hpar.2, rat_sub_div_three_eq (by omega) (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hpar.1, hmQ]; push_cast; ring

/-- Rational sum formula for `YoungDiagram.optimalMaxHooks t` in Case (3) (`(t - t / 6) % 3 = 0`).
-/
theorem sum_optimalMaxHooks_caseThree {t : ℕ} (ht : 6 ≤ t) (hmod : (t - t / 6) % 3 = 0) :
    (∑ h ∈ optimalMaxHooks t, (h : ℚ)) =
      (1 / 3 : ℚ) * ((t : ℚ) - 1) *
          ((t : ℚ) - 3 - 4 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) +
        ((Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ) + 1) *
          (2 * (t : ℚ) - 1 - 2 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) := by
  have hpar : (optimalSplitParams t).1 = t / 6 + 1 ∧
      (optimalSplitParams t).2 = (t - 3 - 4 * (t / 6)) / 3 := by
    rw [optimalSplitParams_def, ite_eq_right (by omega)]; dsimp only
    rw [two_mul_add_one_div_twelve, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩
  have hle : 4 * (t / 6) + 3 ≤ t := by omega
  have hmQ : ((optimalSplitParams t).2 : ℚ) = ((t : ℚ) - 3 - 4 * ((t / 6 : ℕ) : ℚ)) / 3 := by
    rw [hpar.2, rat_sub_div_three_eq (by omega) (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hq_fl : (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ) = ((t / 6 : ℕ) : ℚ) := by
    rw [floor_two_mul_add_one_div_twelve]; norm_cast
  rw [sum_optimalMaxHooks_rat_eq ht, hq_fl, hpar.1, hmQ]; push_cast; ring

/-! ### Part 2: Extremality and Uniqueness on `dsHookSets t` (`6 ≤ t`) -/

private theorem exists_split_of_largest_dsHookSets {t : ℕ} (ht : 6 ≤ t) {S : Finset ℕ}
    (hS : S ∈ dsHookSets t) (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y) :
    ∃ ℓ : ℕ, t / 6 ≤ ℓ ∧ ℓ ≤ t / 6 + 2 ∧ 1 ≤ ℓ ∧ ℓ ≤ S.card ∧
      4 * ℓ + 6 * (S.card - ℓ) ≤ 2 * t - 2 ∧
      S = splitHooks t ℓ (S.card - ℓ) ∧ (∀ y ∈ S, 4 * ℓ + 1 ≤ y) := by
  have h2 := two_le_card_of_largest_dsHookSets ht hS hmax
  have h0 := betaDescElem_zero_of_largest_dsHookSets (by omega) hS hmax (by omega)
  have hex : ∃ ℓ : ℕ, ∃ hℓ1 : 1 ≤ ℓ, ∃ hℓS : ℓ ≤ S.card,
      (∀ i, ∀ hi : i + 1 < ℓ,
        betaDescElem S ⟨i, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hi) hℓS⟩ -
          betaDescElem S ⟨i + 1, Nat.lt_of_lt_of_le hi hℓS⟩ = 4) ∧
      (∀ i, ℓ - 1 ≤ i → ∀ hi : i + 1 < S.card,
        betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ = 6) := by
    by_cases hall4 : ∀ i, ∀ hi : i + 1 < S.card,
        betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ = 4
    · exact ⟨S.card, by omega, le_rfl, fun i hi ↦ hall4 i (by omega),
        fun _ _ _ ↦ False.elim (by omega)⟩
    · push Not at hall4
      have hex6 : ∃ i : ℕ, ∃ hi : i + 1 < S.card,
          betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ = 6 := by
        obtain ⟨i, hi, hne4⟩ := hall4
        exact ⟨i, hi, (diff_eq_four_or_six_of_largest_dsHookSets ht hS hmax hi).resolve_left hne4⟩
      classical
      let j := Nat.find hex6
      obtain ⟨hj1, hj6⟩ := Nat.find_spec hex6
      refine ⟨j + 1, by omega, by omega, fun i hi ↦ ?_, fun i hli hi ↦ ?_⟩
      · have hiS : i + 1 < S.card := by omega
        have hnot6 : betaDescElem S ⟨i, Nat.lt_of_succ_lt hiS⟩ -
            betaDescElem S ⟨i + 1, hiS⟩ ≠ 6 := fun h6 ↦ Nat.find_min hex6 (by omega) ⟨hiS, h6⟩
        exact (diff_eq_four_or_six_of_largest_dsHookSets ht hS hmax hiS).resolve_right hnot6
      · rcases eq_or_lt_of_le (show j ≤ i from by omega) with rfl | hlt
        · exact hj6
        · exact diff_eq_six_of_lt_of_largest ht hS hmax hj1 hj6 hlt hi
  obtain ⟨ℓ, hℓ1, hℓS, h4, h6⟩ := hex
  obtain ⟨hlo, hhi⟩ := diff_split_bounds_of_largest_dsHookSets ht hS hmax hℓ1 hℓS h4 h6
  rw [two_mul_add_one_div_twelve] at hlo hhi
  set m := S.card - ℓ
  have hlast_mem : betaDescElem S ⟨S.card - 1, by omega⟩ ∈ S := betaDescElem_mem S _
  have h5 := (five_le_of_mem_largest_dsHookSets (by omega) hS hmax hlast_mem).1
  have hbound : 4 * ℓ + 6 * m ≤ 2 * t - 2 := by
    by_cases hm0 : m = 0
    · rw [hm0, mul_zero, add_zero]
      have hlt_last : S.card - 1 < ℓ := by omega
      have hprev := betaDescElem_of_lt_split hℓ1 hℓS h0 h4 hlt_last
      have h5' := h5; rw [hprev] at h5'
      have hidx : S.card - 1 + 1 = ℓ := by omega
      omega
    · have hle_last : ℓ ≤ S.card - 1 := by omega
      have hlast_eq := betaDescElem_of_split_le hℓ1 hℓS h0 h4 h6 hle_last (by omega)
      have h5p := (five_le_of_mem_largest_dsHookSets (by omega) hS hmax
        (betaDescElem_mem S ⟨ℓ - 1, by omega⟩)).1
      have hp := betaDescElem_of_lt_split hℓ1 hℓS h0 h4 (i := ℓ - 1) (by omega)
      have hsub1 : S.card - 1 + 1 - ℓ = m := by omega
      rw [hsub1] at hlast_eq; omega
  have hS_eq : S = splitHooks t ℓ m := by
    ext y
    constructor
    · intro hy
      obtain ⟨r, rfl⟩ := exists_betaDescElem_eq hy
      rw [mem_splitHooks_iff, mem_splitPrefix_iff, mem_splitSuffix_iff]
      rcases lt_or_ge (r : ℕ) ℓ with hr | hr
      · refine Or.inl ⟨r.1, hr, ?_⟩
        rw [betaDescElem_of_lt_split hℓ1 hℓS h0 h4 hr]; omega
      · refine Or.inr ⟨r.1 - ℓ, by omega, ?_⟩
        rw [betaDescElem_of_split_le hℓ1 hℓS h0 h4 h6 hr r.isLt,
          show r.1 - ℓ + 1 = r.1 + 1 - ℓ by omega]
    · intro hy
      rw [mem_splitHooks_iff, mem_splitPrefix_iff, mem_splitSuffix_iff] at hy
      rcases hy with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · have hiS : i < S.card := by omega
        have heq := betaDescElem_of_lt_split hℓ1 hℓS h0 h4 hi
        rw [show 2 * t - 1 - 4 * i = 2 * t + 3 - 4 * (i + 1) by omega, ← heq]
        exact betaDescElem_mem S ⟨i, hiS⟩
      · have hjS : ℓ + j < S.card := by omega
        have heq := betaDescElem_of_split_le hℓ1 hℓS h0 h4 h6 (i := ℓ + j) (by omega) hjS
        rw [show ℓ + j + 1 - ℓ = j + 1 by omega] at heq
        rw [← heq]; exact betaDescElem_mem S ⟨ℓ + j, hjS⟩
  have hlow : ∀ y ∈ S, 4 * ℓ + 1 ≤ y := fun y hy ↦ by
    by_contra! hylt
    have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)
    obtain ⟨ky, _⟩ := odd_of_mem_dsHookSets hS hy
    let r := ky / 2
    have hr_lt : r < ℓ := by omega
    have hr_mem : betaDescElem S ⟨r, Nat.lt_of_lt_of_le hr_lt hℓS⟩ ∈ S := betaDescElem_mem S _
    have hr_eq := betaDescElem_of_lt_split hℓ1 hℓS h0 h4 hr_lt
    have := hds.2.2 y hy _ hr_mem; omega
  exact ⟨ℓ, hlo, hhi, hℓ1, hℓS, hbound, hS_eq, hlow⟩

private theorem two_add_le_of_mem_splitSuffix_of_ne_two {t ℓ m : ℕ}
    (hS : splitHooks t ℓ m ∈ dsHookSets t)
    (hlow : ∀ y ∈ splitHooks t ℓ m, 4 * ℓ + 1 ≤ y) (hℓt : ℓ ≤ t)
    (hne2 : (t - ℓ) % 3 ≠ 2) {y : ℕ} (hy : y ∈ splitSuffix t ℓ m) : t + 2 ≤ y := by
  by_contra! hylt
  have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)
  have hyS : y ∈ splitHooks t ℓ m := mem_splitHooks_iff.mpr (Or.inr hy)
  have hyq := mem_qSet_iff.mp (hds.1 hyS)
  have hy_le : y ≤ t - 1 := by omega
  have hlowy := hlow y hyS
  rw [mem_splitSuffix_iff] at hy
  obtain ⟨j, hj, rfl⟩ := hy
  set y := 2 * t + 3 - 4 * ℓ - 6 * (j + 1)
  have hy_eq : y + 4 * ℓ + 6 * (j + 1) = 2 * t + 3 := by omega
  rcases (by omega : (t - ℓ) % 3 = 0 ∨ (t - ℓ) % 3 = 1) with h0 | h1
  · have hy_le3 : y ≤ t - 3 := by omega
    set z := 2 * t - y
    have hz_ge : t + 3 ≤ z := by omega
    have hz_le : z ≤ 2 * t - 3 - 4 * ℓ := by omega
    have hz_mod : (2 * t + 3 - 4 * ℓ - z) % 6 = 0 := by omega
    have hj' : (2 * t + 3 - 4 * ℓ - z) / 6 - 1 < m := by omega
    have hz_eq : 2 * t + 3 - 4 * ℓ - 6 * ((2 * t + 3 - 4 * ℓ - z) / 6 - 1 + 1) = z := by omega
    have hzS : z ∈ splitHooks t ℓ m :=
      mem_splitHooks_iff.mpr (Or.inr (mem_splitSuffix_iff.mpr ⟨_, hj', hz_eq⟩))
    exact (hds.2.2 y hyS z hzS).1 (by omega)
  · set z := 2 * t + 2 - y
    have hz_ge : t + 3 ≤ z := by omega
    have hz_le : z ≤ 2 * t - 3 - 4 * ℓ := by omega
    have hz_mod : (2 * t + 3 - 4 * ℓ - z) % 6 = 0 := by omega
    have hj' : (2 * t + 3 - 4 * ℓ - z) / 6 - 1 < m := by omega
    have hz_eq : 2 * t + 3 - 4 * ℓ - 6 * ((2 * t + 3 - 4 * ℓ - z) / 6 - 1 + 1) = z := by omega
    have hzS : z ∈ splitHooks t ℓ m :=
      mem_splitHooks_iff.mpr (Or.inr (mem_splitSuffix_iff.mpr ⟨_, hj', hz_eq⟩))
    exact (hds.2.2 y hyS z hzS).2 (by omega)

private theorem not_isDSHookSet_splitPrefix_of_gt {t ℓ : ℕ} (ht : 6 ≤ t) (hℓhi : ℓ ≤ t / 6 + 2)
    (hgt : t + 2 ≤ 4 * ℓ) : splitPrefix t ℓ ∉ dsHookSets t := by
  intro hmem
  have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hmem)
  have hmem_last : 2 * t + 3 - 4 * ℓ ∈ splitPrefix t ℓ :=
    mem_splitPrefix_iff.mpr ⟨ℓ - 1, by omega, by omega⟩
  have hq_last := mem_qSet_iff.mp (hds.1 hmem_last)
  by_cases h43 : 4 * ℓ ≤ t + 3
  · omega
  · have ht12 : t ≤ 12 := by omega
    have hmem_prev : 2 * t + 7 - 4 * ℓ ∈ splitPrefix t ℓ :=
      mem_splitPrefix_iff.mpr ⟨ℓ - 2, by omega, by omega⟩
    have hq_prev := mem_qSet_iff.mp (hds.1 hmem_prev)
    have hsum := hds.2.2 _ hmem_last _ hmem_prev
    omega

private theorem twelve_mul_splitHooks_le_Q {t ℓ m : ℕ} (ht : 6 ≤ t)
    (h4ℓ : 4 * ℓ ≤ t + 1) (hm6 : 6 * m ≤ t + 1 - 4 * ℓ) :
    12 * ((ℓ : ℤ) * (2 * (t : ℤ) + 1 - 2 * (ℓ : ℤ)) +
      (m : ℤ) * (2 * (t : ℤ) - 4 * (ℓ : ℤ) - 3 * (m : ℤ))) ≤
      3 * (t : ℤ) ^ 2 + 2 * (t : ℤ) - 1 + 8 * (ℓ : ℤ) * (t : ℤ) + 12 * (ℓ : ℤ) -
        8 * (ℓ : ℤ) ^ 2 := by
  set T : ℤ := (t : ℤ)
  set L : ℤ := (ℓ : ℤ)
  set X : ℤ := 6 * (m : ℤ)
  set U : ℤ := T + 1 - 4 * L
  have hT6 : (6 : ℤ) ≤ T := by dsimp [T]; exact_mod_cast ht
  have hU_nn : 0 ≤ U := by dsimp [U]; omega
  have hX_nn : 0 ≤ X := by dsimp [X]; omega
  have hXU : X ≤ U := by dsimp [X, U]; omega
  have hdiff : U * (4 * T - 8 * L - U) - X * (4 * T - 8 * L - X) =
      (U - X) * (4 * T - 8 * L - U - X) := by ring
  have hpos : 0 ≤ 4 * T - 8 * L - U - X := by dsimp [U, X] at *; omega
  have hle : X * (4 * T - 8 * L - X) ≤ U * (4 * T - 8 * L - U) := by
    have := mul_nonneg (sub_nonneg.mpr hXU) hpos
    linarith
  have hid1 : 12 * (L * (2 * T + 1 - 2 * L) + (m : ℤ) * (2 * T - 4 * L - 3 * (m : ℤ))) =
      12 * L * (2 * T + 1 - 2 * L) + X * (4 * T - 8 * L - X) := by dsimp [X]; ring
  have hid2 : 12 * L * (2 * T + 1 - 2 * L) + U * (4 * T - 8 * L - U) =
      3 * T ^ 2 + 2 * T - 1 + 8 * L * T + 12 * L - 8 * L ^ 2 := by dsimp [U]; ring
  linarith

private theorem twelve_mul_opt_sub_Q_pos {t ℓ : ℕ} (ht : 18 ≤ t)
    (hℓ_lo : t / 6 ≤ ℓ) (hℓ_hi : ℓ ≤ t / 6 + 2) (hℓ_ne : ℓ ≠ (optimalSplitParams t).1) :
    3 * (t : ℤ) ^ 2 + 2 * (t : ℤ) - 1 + 8 * (ℓ : ℤ) * (t : ℤ) + 12 * (ℓ : ℤ) - 8 * (ℓ : ℤ) ^ 2 <
      12 * (∑ h ∈ optimalMaxHooks t, (h : ℤ)) := by
  have hq3 : 3 ≤ t / 6 := by omega
  set q : ℕ := t / 6
  set r : ℕ := t % 6
  have htr : t = 6 * q + r := by omega
  have hcast_sum : ((∑ h ∈ optimalMaxHooks t, (h : ℤ) : ℤ) : ℚ) =
      ∑ h ∈ optimalMaxHooks t, (h : ℚ) := by
    rw [Int.cast_sum]; simp only [Int.cast_natCast]
  have hopt_sum : 12 * (∑ h ∈ optimalMaxHooks t, (h : ℤ)) =
      if (t - q) % 3 = 2 then
        4 * ((t : ℤ) - 1) * ((t : ℤ) + 1 - 4 * (q : ℤ)) +
          12 * (q : ℤ) * (2 * (t : ℤ) + 1 - 2 * (q : ℤ))
      else if (t - q) % 3 = 1 then
        4 * ((t : ℤ) - 1) * ((t : ℤ) - 7 - 4 * (q : ℤ)) +
          12 * ((q : ℤ) + 2) * (2 * (t : ℤ) - 3 - 2 * (q : ℤ))
      else
        4 * ((t : ℤ) - 1) * ((t : ℤ) - 3 - 4 * (q : ℤ)) +
          12 * ((q : ℤ) + 1) * (2 * (t : ℤ) - 1 - 2 * (q : ℤ)) := by
    have hfl : (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ) = (q : ℚ) := by
      rw [floor_two_mul_add_one_div_twelve]; norm_cast
    by_cases h2 : (t - q) % 3 = 2
    · rw [ite_eq_left h2]
      have hq := sum_optimalMaxHooks_caseOne (by omega) h2
      rw [hfl, ← hcast_sum] at hq
      have hq12 : ((12 * ∑ h ∈ optimalMaxHooks t, (h : ℤ) : ℤ) : ℚ) =
          (((4 * ((t : ℤ) - 1) * ((t : ℤ) + 1 - 4 * (q : ℤ)) +
            12 * (q : ℤ) * (2 * (t : ℤ) + 1 - 2 * (q : ℤ)) : ℤ) : ℚ)) := by
        push_cast; linarith
      exact_mod_cast hq12
    · rw [ite_eq_right h2]
      by_cases h1 : (t - q) % 3 = 1
      · rw [ite_eq_left h1]
        have hq := sum_optimalMaxHooks_caseTwo (by omega) h1
        rw [hfl, ← hcast_sum] at hq
        have hq12 : ((12 * ∑ h ∈ optimalMaxHooks t, (h : ℤ) : ℤ) : ℚ) =
            (((4 * ((t : ℤ) - 1) * ((t : ℤ) - 7 - 4 * (q : ℤ)) +
              12 * ((q : ℤ) + 2) * (2 * (t : ℤ) - 3 - 2 * (q : ℤ)) : ℤ) : ℚ)) := by
          push_cast; linarith
        exact_mod_cast hq12
      · rw [ite_eq_right h1]
        have h0 : (t - q) % 3 = 0 := by omega
        have hq := sum_optimalMaxHooks_caseThree (by omega) h0
        rw [hfl, ← hcast_sum] at hq
        have hq12 : ((12 * ∑ h ∈ optimalMaxHooks t, (h : ℤ) : ℤ) : ℚ) =
            (((4 * ((t : ℤ) - 1) * ((t : ℤ) - 3 - 4 * (q : ℤ)) +
              12 * ((q : ℤ) + 1) * (2 * (t : ℤ) - 1 - 2 * (q : ℤ)) : ℤ) : ℚ)) := by
          push_cast; linarith
        exact_mod_cast hq12
  have hℓ_cases : ℓ = q ∨ ℓ = q + 1 ∨ ℓ = q + 2 := by omega
  have hpar : (optimalSplitParams t).1 =
      if (t - q) % 3 = 2 then q else if (t - q) % 3 = 1 then q + 2 else q + 1 := by
    rw [optimalSplitParams_def, ite_eq_right (by omega)]; dsimp only
    rw [two_mul_add_one_div_twelve]
    split_ifs with h2 h1 h812
    · rfl
    · omega
    · rfl
    · rfl
  rw [hpar] at hℓ_ne
  rw [hopt_sum]
  set Q : ℤ := (q : ℤ)
  set R : ℤ := (r : ℤ)
  have hTR : (t : ℤ) = 6 * Q + R := by dsimp [Q, R]; exact_mod_cast htr
  have hQ3 : 3 ≤ Q := by dsimp [Q]; exact_mod_cast hq3
  have hR0 : 0 ≤ R := by omega
  by_cases h2 : (t - q) % 3 = 2
  · rw [ite_eq_left h2] at hℓ_ne ⊢
    rcases hℓ_cases with rfl | rfl | rfl
    · exact absurd rfl hℓ_ne
    · rw [Nat.cast_add, Nat.cast_one, hTR]
      have hpoly : 4 * (6 * Q + R - 1) * (6 * Q + R + 1 - 4 * Q) +
          12 * Q * (2 * (6 * Q + R) + 1 - 2 * Q) -
          (3 * (6 * Q + R) ^ 2 + 2 * (6 * Q + R) - 1 + 8 * (Q + 1) * (6 * Q + R) +
            12 * (Q + 1) - 8 * (Q + 1) ^ 2) =
          20 * Q ^ 2 + (12 * R - 28) * Q + R ^ 2 - 10 * R - 7 := by ring
      have hpos : 0 < 20 * Q ^ 2 + (12 * R - 28) * Q + R ^ 2 - 10 * R - 7 := by nlinarith
      linarith
    · rw [Nat.cast_add, Nat.cast_ofNat, hTR]
      have hpoly : 4 * (6 * Q + R - 1) * (6 * Q + R + 1 - 4 * Q) +
          12 * Q * (2 * (6 * Q + R) + 1 - 2 * Q) -
          (3 * (6 * Q + R) ^ 2 + 2 * (6 * Q + R) - 1 + 8 * (Q + 2) * (6 * Q + R) +
            12 * (Q + 2) - 8 * (Q + 2) ^ 2) =
          20 * Q ^ 2 + (12 * R - 60) * Q + R ^ 2 - 18 * R + 5 := by ring
      have hpos : 0 < 20 * Q ^ 2 + (12 * R - 60) * Q + R ^ 2 - 18 * R + 5 := by nlinarith
      linarith
  · rw [ite_eq_right h2] at hℓ_ne ⊢
    by_cases h1 : (t - q) % 3 = 1
    · rw [ite_eq_left h1] at hℓ_ne ⊢
      rcases hℓ_cases with rfl | rfl | rfl
      · rw [hTR]
        have hpoly : 4 * (6 * Q + R - 1) * (6 * Q + R - 7 - 4 * Q) +
            12 * (Q + 2) * (2 * (6 * Q + R) - 3 - 2 * Q) -
            (3 * (6 * Q + R) ^ 2 + 2 * (6 * Q + R) - 1 + 8 * Q * (6 * Q + R) +
              12 * Q - 8 * Q ^ 2) =
            20 * Q ^ 2 + (12 * R + 4) * Q + R ^ 2 + 14 * R - 43 := by ring
        have hpos : 0 < 20 * Q ^ 2 + (12 * R + 4) * Q + R ^ 2 + 14 * R - 43 := by nlinarith
        linarith
      · rw [Nat.cast_add, Nat.cast_one, hTR]
        have hpoly : 4 * (6 * Q + R - 1) * (6 * Q + R - 7 - 4 * Q) +
            12 * (Q + 2) * (2 * (6 * Q + R) - 3 - 2 * Q) -
            (3 * (6 * Q + R) ^ 2 + 2 * (6 * Q + R) - 1 + 8 * (Q + 1) * (6 * Q + R) +
              12 * (Q + 1) - 8 * (Q + 1) ^ 2) =
            20 * Q ^ 2 + (12 * R - 28) * Q + R ^ 2 + 6 * R - 47 := by ring
        have hpos : 0 < 20 * Q ^ 2 + (12 * R - 28) * Q + R ^ 2 + 6 * R - 47 := by nlinarith
        linarith
      · exact absurd rfl hℓ_ne
    · rw [ite_eq_right h1] at hℓ_ne ⊢
      rcases hℓ_cases with rfl | rfl | rfl
      · rw [hTR]
        have hpoly : 4 * (6 * Q + R - 1) * (6 * Q + R - 3 - 4 * Q) +
            12 * (Q + 1) * (2 * (6 * Q + R) - 1 - 2 * Q) -
            (3 * (6 * Q + R) ^ 2 + 2 * (6 * Q + R) - 1 + 8 * Q * (6 * Q + R) +
              12 * Q - 8 * Q ^ 2) =
            20 * Q ^ 2 + (12 * R + 4) * Q + R ^ 2 + 6 * R + 1 := by ring
        have hpos : 0 < 20 * Q ^ 2 + (12 * R + 4) * Q + R ^ 2 + 6 * R + 1 := by nlinarith
        linarith
      · exact absurd rfl hℓ_ne
      · rw [Nat.cast_add, Nat.cast_ofNat, hTR]
        have hpoly : 4 * (6 * Q + R - 1) * (6 * Q + R - 3 - 4 * Q) +
            12 * (Q + 1) * (2 * (6 * Q + R) - 1 - 2 * Q) -
            (3 * (6 * Q + R) ^ 2 + 2 * (6 * Q + R) - 1 + 8 * (Q + 2) * (6 * Q + R) +
              12 * (Q + 2) - 8 * (Q + 2) ^ 2) =
            20 * Q ^ 2 + (12 * R - 60) * Q + R ^ 2 - 10 * R + 9 := by ring
        have hpos : 0 < 20 * Q ^ 2 + (12 * R - 60) * Q + R ^ 2 - 10 * R + 9 := by nlinarith
        linarith

private theorem splitHooks_sum_lt_optimal_small {t ℓ m : ℕ} (ht : 6 ≤ t) (ht17 : t ≤ 17)
    (h4ℓ : 4 * ℓ ≤ t + 1) (hm6 : 6 * m ≤ t + 1 - 4 * ℓ)
    (hℓ_lo : t / 6 ≤ ℓ) (hℓ_hi : ℓ ≤ t / 6 + 2) (hℓ_ne : ℓ ≠ (optimalSplitParams t).1) :
    (ℓ : ℤ) * (2 * (t : ℤ) + 1 - 2 * (ℓ : ℤ)) +
      (m : ℤ) * (2 * (t : ℤ) - 4 * (ℓ : ℤ) - 3 * (m : ℤ)) <
      ∑ h ∈ optimalMaxHooks t, (h : ℤ) := by
  have hall : ∀ t ∈ Finset.Icc 6 17, ∀ ℓ ∈ Finset.Icc (t / 6) (t / 6 + 2),
      ℓ ≠ (optimalSplitParams t).1 → 4 * ℓ ≤ t + 1 → ∀ m ∈ Finset.range 3,
      6 * m ≤ t + 1 - 4 * ℓ →
      (ℓ : ℤ) * (2 * (t : ℤ) + 1 - 2 * (ℓ : ℤ)) +
        (m : ℤ) * (2 * (t : ℤ) - 4 * (ℓ : ℤ) - 3 * (m : ℤ)) <
        ∑ h ∈ optimalMaxHooks t, (h : ℤ) := by
    decide
  have hm3 : m < 3 := by omega
  exact hall t (Finset.mem_Icc.mpr ⟨ht, ht17⟩) ℓ (Finset.mem_Icc.mpr ⟨hℓ_lo, hℓ_hi⟩)
    hℓ_ne h4ℓ m (Finset.mem_range.mpr hm3) hm6

/-- For `6 ≤ t`, any hook set `S ∈ dsHookSets t` maximizing `∑ y ∈ S, y` equals
`YoungDiagram.optimalMaxHooks t`. -/
theorem eq_optimalMaxHooks_of_largest_dsHookSets {t : ℕ} (ht : 6 ≤ t) {S : Finset ℕ}
    (hS : S ∈ dsHookSets t) (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y) :
    S = optimalMaxHooks t := by
  obtain ⟨ℓ, hℓ_lo, hℓ_hi, hℓ1, hℓS, hbound, hS_eq, hlow⟩ :=
    exists_split_of_largest_dsHookSets ht hS hmax
  set m := S.card - ℓ
  rw [hS_eq] at hS hmax hlow ⊢
  have hsum_opt : ∑ y ∈ optimalMaxHooks t, y ≤ ∑ y ∈ splitHooks t ℓ m, y :=
    hmax _ (optimalMaxHooks_mem_dsHookSets ht)
  have hℓ_eq : ℓ = (optimalSplitParams t).1 := by
    by_contra hne
    have hsum_lt : ∑ y ∈ splitHooks t ℓ m, y < ∑ y ∈ optimalMaxHooks t, y := by
      have hbound46 : 4 * ℓ + 6 * m ≤ 2 * t + 2 := by
        change 4 * ℓ + 6 * (S.card - ℓ) ≤ 2 * t + 2; omega
      have hsum_int := sum_splitHooks_int hbound46
      suffices hlt_int : ((∑ y ∈ splitHooks t ℓ m, y : ℕ) : ℤ) <
          ((∑ y ∈ optimalMaxHooks t, y : ℕ) : ℤ) from Nat.cast_lt.mp hlt_int
      push_cast
      rw [hsum_int]
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · have hsplit0 : splitHooks t ℓ m = splitPrefix t ℓ := by
          rw [hm0]; simp [splitHooks_def, splitSuffix_def]
        rw [hsplit0] at hS
        have h4ℓ : 4 * ℓ ≤ t + 1 := by
          by_contra! hgt
          exact not_isDSHookSet_splitPrefix_of_gt ht (by omega) (by omega) hS
        have hsum_rhs : (ℓ : ℤ) * (2 * (t : ℤ) + 1 - 2 * (ℓ : ℤ)) +
            (m : ℤ) * (2 * (t : ℤ) - 4 * (ℓ : ℤ) - 3 * (m : ℤ)) =
            (ℓ : ℤ) * (2 * (t : ℤ) + 1 - 2 * (ℓ : ℤ)) +
              ((0 : ℕ) : ℤ) * (2 * (t : ℤ) - 4 * (ℓ : ℤ) - 3 * ((0 : ℕ) : ℤ)) := by
          rw [hm0]
        rw [hsum_rhs]
        rcases lt_or_ge t 18 with ht17 | ht18
        · exact splitHooks_sum_lt_optimal_small ht (by omega) h4ℓ (by omega) hℓ_lo hℓ_hi hne
        · have hQ := twelve_mul_splitHooks_le_Q (m := 0) ht h4ℓ (by omega)
          have hoptQ := twelve_mul_opt_sub_Q_pos ht18 hℓ_lo hℓ_hi hne
          linarith
      · have hfirst : 2 * t - 3 - 4 * ℓ ∈ splitSuffix t ℓ m :=
          mem_splitSuffix_iff.mpr ⟨0, hmpos, by omega⟩
        have hlow1 := hlow (2 * t - 3 - 4 * ℓ) (mem_splitHooks_iff.mpr (Or.inr hfirst))
        have h4ℓ : 4 * ℓ ≤ t + 1 := by omega
        have hℓt : ℓ ≤ t := by omega
        have hne2 : (t - ℓ) % 3 ≠ 2 := by
          have hpar : (optimalSplitParams t).1 =
              if (t - t / 6) % 3 = 2 then t / 6
              else if (t - t / 6) % 3 = 1 then
                if t = 8 ∨ t = 12 then t / 6 + 1 else t / 6 + 2
              else t / 6 + 1 := by
            rw [optimalSplitParams_def, ite_eq_right (by omega)]; dsimp only
            rw [two_mul_add_one_div_twelve]
            split_ifs <;> rfl
          rw [hpar] at hne
          by_cases h8 : t = 8
          · subst h8; omega
          · by_cases h12 : t = 12
            · subst h12; omega
            · split_ifs at hne with h2 h1 <;> omega
        have hlast_mem : 2 * t + 3 - 4 * ℓ - 6 * m ∈ splitSuffix t ℓ m :=
          mem_splitSuffix_iff.mpr ⟨m - 1, by omega, by rw [Nat.sub_add_cancel hmpos]⟩
        have hlast_ge := two_add_le_of_mem_splitSuffix_of_ne_two hS hlow hℓt hne2 hlast_mem
        have hm6 : 6 * m ≤ t + 1 - 4 * ℓ := by omega
        rcases lt_or_ge t 18 with ht17 | ht18
        · exact splitHooks_sum_lt_optimal_small ht (by omega) h4ℓ hm6 hℓ_lo hℓ_hi hne
        · have hQ := twelve_mul_splitHooks_le_Q ht h4ℓ hm6
          have hoptQ := twelve_mul_opt_sub_Q_pos ht18 hℓ_lo hℓ_hi hne
          linarith
    omega
  subst hℓ_eq
  have hm_le : m ≤ (optimalSplitParams t).2 := by
    by_cases hm0 : m = 0
    · omega
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      have h812 : ¬ (t = 8 ∨ t = 12) := by
        rintro (rfl | rfl)
        · have hfirst : 2 * 8 - 3 - 4 * (optimalSplitParams 8).1 ∈
              splitSuffix 8 (optimalSplitParams 8).1 m :=
            mem_splitSuffix_iff.mpr ⟨0, hmpos, rfl⟩
          have hlow1 := hlow _ (mem_splitHooks_iff.mpr (Or.inr hfirst))
          have hp : (optimalSplitParams 8).1 = 2 := by decide
          rw [hp] at hlow1; omega
        · have hfirst : 2 * 12 - 3 - 4 * (optimalSplitParams 12).1 ∈
              splitSuffix 12 (optimalSplitParams 12).1 m :=
            mem_splitSuffix_iff.mpr ⟨0, hmpos, rfl⟩
          have hlow1 := hlow _ (mem_splitHooks_iff.mpr (Or.inr hfirst))
          have hp : (optimalSplitParams 12).1 = 3 := by decide
          rw [hp] at hlow1; omega
      have hlast_mem : 2 * t + 3 - 4 * (optimalSplitParams t).1 - 6 * m ∈
          splitSuffix t (optimalSplitParams t).1 m :=
        mem_splitSuffix_iff.mpr ⟨m - 1, by omega, by rw [Nat.sub_add_cancel hmpos]⟩
      have hlow_last := hlow _ (mem_splitHooks_iff.mpr (Or.inr hlast_mem))
      have heq8 := eight_mul_add_six_mul_optimalSplitParams_eq ht (by tauto)
      omega
  have hsub : splitHooks t (optimalSplitParams t).1 m ⊆ optimalMaxHooks t :=
    splitHooks_subset_of_le hm_le
  have hsdiff_zero :
      ∑ x ∈ optimalMaxHooks t \ splitHooks t (optimalSplitParams t).1 m, x = 0 := by
    have := Finset.sum_sdiff (f := fun x : ℕ ↦ x) hsub
    omega
  have hsdiff_empty : optimalMaxHooks t \ splitHooks t (optimalSplitParams t).1 m = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hpos : 0 < x := by
      have hx_opt := (Finset.mem_sdiff.mp hx).1
      obtain ⟨_, h2, _⟩ := optimalSplitParams_bounds ht
      exact pos_of_mem_splitHooks (by omega) hx_opt
    have hle : x ≤ ∑ y ∈ optimalMaxHooks t \ splitHooks t (optimalSplitParams t).1 m, y :=
      Finset.single_le_sum (f := fun y : ℕ ↦ y) (fun _ _ ↦ Nat.zero_le _) hx
    omega
  exact Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hsdiff_empty)

/-- For `6 ≤ t`, there exists a unique hook set in `YoungDiagram.dsHookSets t` maximizing the
element sum. -/
theorem existsUnique_largest_dsHookSets {t : ℕ} (ht : 6 ≤ t) :
    ∃! S : Finset ℕ, S ∈ dsHookSets t ∧ ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y := by
  refine ⟨optimalMaxHooks t, ⟨optimalMaxHooks_mem_dsHookSets ht, fun T hT ↦ ?_⟩,
    fun S ⟨hS, hmax⟩ ↦ eq_optimalMaxHooks_of_largest_dsHookSets ht hS hmax⟩
  obtain ⟨S₀, hS₀, hmax₀⟩ := Finset.exists_max_image (dsHookSets t) (fun U ↦ ∑ y ∈ U, y)
    (dsHookSets_nonempty t)
  rw [eq_optimalMaxHooks_of_largest_dsHookSets ht hS₀ hmax₀] at hmax₀
  exact hmax₀ T hT

end YoungDiagram

end Papers.arxiv_2503_00896

end
