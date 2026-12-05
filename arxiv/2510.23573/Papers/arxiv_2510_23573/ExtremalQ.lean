module

/- Source paper attribution (adapted work):
Kyle Celano, Abigail Ollson, Niraj Velankar, and Jun Yan,
"An Erdős–Szekeres type result for words with repeats", arXiv:2510.23573,
https://arxiv.org/abs/2510.23573 (Discrete Mathematics & Theoretical Computer Science,
vol. 28:1, Permutation Patterns 2025, DOI: 10.46298/dmtcs.16801, 2026).
Copyright © 2026 Kyle Celano, Abigail Ollson, Niraj Velankar, and Jun Yan.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
(CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
source paper; no endorsement by the original authors or licensor is implied.
See README.md. -/

public import Papers.arxiv_2510_23573.Characterizations
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Extremal Word Construction `q` and Avoidance Properties (`arXiv:2510.23573`)

Formalization of the Section 3 extremal building block `q` (and its Section 4 asymmetric
generalization) and Lemma `\label{claim: p and r concat containment}` from Celano, Ollson,
Velankar, and Yan, *An Erdős–Szekeres type result for words with repeats* (`arXiv:2510.23573`).

## Main declarations

- `Papers.arxiv_2510_23573.asymT`, `Papers.arxiv_2510_23573.asymP`,
  `Papers.arxiv_2510_23573.asymR`, `Papers.arxiv_2510_23573.asymR'`,
  `Papers.arxiv_2510_23573.asymQ`, `Papers.arxiv_2510_23573.symExtremalQ`:
  building blocks, invariants (`length_*`, `wordMax_*`, `pos_of_mem_*`, `count_*`,
  `repeatCount_asymQ`, `repeatCount_symExtremalQ`), and Section 3 benchmarks.
- `Papers.arxiv_2510_23573.asymR_avoids_inc`, `Papers.arxiv_2510_23573.asymR_avoids_dec`,
  `Papers.arxiv_2510_23573.length_le_of_sublist_asymR_isNonDecreasing`,
  `Papers.arxiv_2510_23573.length_le_of_sublist_asymR_isNonIncreasing`:
  monotonicity bounds on `asymR`.
- `Papers.arxiv_2510_23573.asymQ_avoids_const_three`,
  `Papers.arxiv_2510_23573.asymQ_avoids_doublePattern_one`,
  `Papers.arxiv_2510_23573.asymQ_avoids_biMonotonePattern_id_id`,
  `Papers.arxiv_2510_23573.asymQ_avoids_biMonotonePattern_id_rev`,
  `Papers.arxiv_2510_23573.asymQ_avoids_biMonotonePattern_rev_id`,
  `Papers.arxiv_2510_23573.asymQ_avoids_biMonotonePattern_rev_rev`,
  `Papers.arxiv_2510_23573.asymQ_avoids_asymmetricRepeatPattern`,
  `Papers.arxiv_2510_23573.symExtremalQ_avoids`:
  avoidance of `0³`, `(0011)^e`, and all four `biMonotonePattern` orientations.

## Source correspondence

- `final.tex` (lines 251–416, 474–483): Section 3 benchmarks
  (lines 258–263), building blocks and `r` monotonicity bound (lines 304–348), Lemma
  `\label{claim: p and r concat containment}` (lines 391–416), and asymmetric Theorem
  `\label{thm:asym}` lower bound (lines 474–483).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_23573

open List

section BuildingBlocks

private lemma pos_of_mem_singleton_one : ∀ x ∈ ([1] : List ℕ), 0 < x := fun _ hx ↦ by
  simp only [mem_singleton] at hx; omega

private lemma wordMax_singleton_one : ([1] : List ℕ).wordMax = 1 := by simp

private lemma count_singleton_one (x : ℕ) :
    ([1] : List ℕ).count x = if x ∈ Finset.Icc 1 1 then 1 else 0 := by
  simp only [count_singleton, Finset.mem_Icc, beq_iff_eq]; split_ifs <;> omega

private lemma count_wordDirectSumPow_of_Icc {w : List ℕ} {L : ℕ}
    (hw_pos : ∀ y ∈ w, 0 < y) (hw_max : w.wordMax = L)
    (hw_cnt : ∀ x : ℕ, w.count x = if x ∈ Finset.Icc 1 L then 1 else 0) (m x : ℕ) :
    (w.wordDirectSumPow m).count x = if x ∈ Finset.Icc 1 (m * L) then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [wordDirectSumPow_succ, count_wordDirectSum_of_pos hw_pos, wordMax_wordDirectSumPow,
      hw_max, ih, hw_cnt]
    simp only [Finset.mem_Icc, Nat.add_mul, Nat.one_mul]; split_ifs <;> omega

private lemma count_wordSkewSumPow_of_Icc {w : List ℕ} {L : ℕ}
    (hw_pos : ∀ y ∈ w, 0 < y) (hw_max : w.wordMax = L)
    (hw_cnt : ∀ x : ℕ, w.count x = if x ∈ Finset.Icc 1 L then 1 else 0) (m x : ℕ) :
    (w.wordSkewSumPow m).count x = if x ∈ Finset.Icc 1 (m * L) then 1 else 0 := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hpos_m : ∀ y ∈ w.wordSkewSumPow m, 0 < y := fun _ hy ↦
      pos_of_mem_wordSkewSumPow hw_pos m hy
    rw [wordSkewSumPow_succ, count_wordSkewSum_of_pos hpos_m, hw_max, hw_cnt, ih]
    simp only [Finset.mem_Icc, Nat.add_mul, Nat.one_mul]; split_ifs <;> omega

/-- Increasing block `t = 12⋯y₁` of length `y₁`. -/
def asymT (y₁ : ℕ) : List ℕ := ([1] : List ℕ).wordDirectSumPow y₁

/-- Definitional equation for `asymT`. -/
theorem asymT_def (y₁ : ℕ) : asymT y₁ = ([1] : List ℕ).wordDirectSumPow y₁ := by rfl

/-- Increasing block `p = 12⋯(y₁y₂)` of length `y₁ * y₂`. -/
def asymP (y₁ y₂ : ℕ) : List ℕ := ([1] : List ℕ).wordDirectSumPow (y₁ * y₂)

/-- Definitional equation for `asymP`. -/
theorem asymP_def (y₁ y₂ : ℕ) : asymP y₁ y₂ = ([1] : List ℕ).wordDirectSumPow (y₁ * y₂) := by rfl

/-- Skew-summed block `r = t^{\ominus y₂}` of length `y₁ * y₂`. -/
def asymR (y₁ y₂ : ℕ) : List ℕ := (asymT y₁).wordSkewSumPow y₂

/-- Definitional equation for `asymR`. -/
theorem asymR_def (y₁ y₂ : ℕ) : asymR y₁ y₂ = (asymT y₁).wordSkewSumPow y₂ := by rfl

/-- Nested block `r' = (r^{\ominus z₂})^{\oplus z₁}` of length `y₁ * y₂ * z₁ * z₂`. -/
def asymR' (y₁ y₂ z₁ z₂ : ℕ) : List ℕ :=
  ((asymR y₁ y₂).wordSkewSumPow z₂).wordDirectSumPow z₁

/-- Definitional equation for `asymR'`. -/
theorem asymR'_def (y₁ y₂ z₁ z₂ : ℕ) :
    asymR' y₁ y₂ z₁ z₂ = ((asymR y₁ y₂).wordSkewSumPow z₂).wordDirectSumPow z₁ := by rfl

/-- Asymmetric extremal building block `q = p^{\ominus (z₁ z₂)} ++ r'`. -/
def asymQ (y₁ y₂ z₁ z₂ : ℕ) : List ℕ :=
  (asymP y₁ y₂).wordSkewSumPow (z₁ * z₂) ++ asymR' y₁ y₂ z₁ z₂

/-- Definitional equation for `asymQ`. -/
theorem asymQ_def (y₁ y₂ z₁ z₂ : ℕ) :
    asymQ y₁ y₂ z₁ z₂ = (asymP y₁ y₂).wordSkewSumPow (z₁ * z₂) ++ asymR' y₁ y₂ z₁ z₂ := by rfl

/-- Symmetric Section 3 extremal building block `q` at uniform parameter `n`. -/
def symExtremalQ (n : ℕ) : List ℕ := asymQ n n n n

/-- Definitional equation for `symExtremalQ`. -/
theorem symExtremalQ_def (n : ℕ) : symExtremalQ n = asymQ n n n n := by rfl

/-- Length of `asymT y₁`. -/
@[simp, grind =] theorem length_asymT (y₁ : ℕ) : (asymT y₁).length = y₁ := by
  rw [asymT_def, length_wordDirectSumPow, length_singleton, Nat.mul_one]

/-- Length of `asymP y₁ y₂`. -/
@[simp, grind =] theorem length_asymP (y₁ y₂ : ℕ) : (asymP y₁ y₂).length = y₁ * y₂ := by
  rw [asymP_def, length_wordDirectSumPow, length_singleton, Nat.mul_one]

/-- Length of `asymR y₁ y₂`. -/
@[simp, grind =] theorem length_asymR (y₁ y₂ : ℕ) : (asymR y₁ y₂).length = y₁ * y₂ := by
  rw [asymR_def, length_wordSkewSumPow, length_asymT, Nat.mul_comm]

/-- Length of `asymR' y₁ y₂ z₁ z₂`. -/
@[simp, grind =] theorem length_asymR' (y₁ y₂ z₁ z₂ : ℕ) :
    (asymR' y₁ y₂ z₁ z₂).length = y₁ * y₂ * z₁ * z₂ := by
  rw [asymR'_def, length_wordDirectSumPow, length_wordSkewSumPow, length_asymR]; ring

/-- Length of `asymQ y₁ y₂ z₁ z₂`. -/
@[simp, grind =] theorem length_asymQ (y₁ y₂ z₁ z₂ : ℕ) :
    (asymQ y₁ y₂ z₁ z₂).length = 2 * (y₁ * y₂ * z₁ * z₂) := by
  rw [asymQ_def, length_append, length_wordSkewSumPow, length_asymP, length_asymR']; ring

/-- Length of `symExtremalQ n`. -/
@[simp, grind =] theorem length_symExtremalQ (n : ℕ) : (symExtremalQ n).length = 2 * n ^ 4 := by
  rw [symExtremalQ_def, length_asymQ]; ring

/-- Maximum letter of `asymT y₁`. -/
@[simp, grind =] theorem wordMax_asymT (y₁ : ℕ) : (asymT y₁).wordMax = y₁ := by
  rw [asymT_def, wordMax_wordDirectSumPow, wordMax_singleton_one, Nat.mul_one]

/-- Maximum letter of `asymP y₁ y₂`. -/
@[simp, grind =] theorem wordMax_asymP (y₁ y₂ : ℕ) : (asymP y₁ y₂).wordMax = y₁ * y₂ := by
  rw [asymP_def, wordMax_wordDirectSumPow, wordMax_singleton_one, Nat.mul_one]

/-- Maximum letter of `asymR y₁ y₂`. -/
@[simp, grind =] theorem wordMax_asymR (y₁ y₂ : ℕ) : (asymR y₁ y₂).wordMax = y₁ * y₂ := by
  rw [asymR_def, wordMax_wordSkewSumPow, wordMax_asymT, Nat.mul_comm]

/-- Maximum letter of `asymR' y₁ y₂ z₁ z₂`. -/
@[simp, grind =] theorem wordMax_asymR' (y₁ y₂ z₁ z₂ : ℕ) :
    (asymR' y₁ y₂ z₁ z₂).wordMax = y₁ * y₂ * z₁ * z₂ := by
  rw [asymR'_def, wordMax_wordDirectSumPow, wordMax_wordSkewSumPow, wordMax_asymR]; ring

/-- Maximum letter of `asymQ y₁ y₂ z₁ z₂`. -/
@[simp, grind =] theorem wordMax_asymQ (y₁ y₂ z₁ z₂ : ℕ) :
    (asymQ y₁ y₂ z₁ z₂).wordMax = y₁ * y₂ * z₁ * z₂ := by
  rw [asymQ_def, wordMax_append, wordMax_wordSkewSumPow, wordMax_asymP, wordMax_asymR',
    show z₁ * z₂ * (y₁ * y₂) = y₁ * y₂ * z₁ * z₂ by ring, max_self]

/-- Maximum letter of `symExtremalQ n`. -/
@[simp, grind =] theorem wordMax_symExtremalQ (n : ℕ) : (symExtremalQ n).wordMax = n ^ 4 := by
  rw [symExtremalQ_def, wordMax_asymQ]; ring

/-- Every letter of `asymT y₁` is strictly positive. -/
theorem pos_of_mem_asymT {y₁ x : ℕ} (hx : x ∈ asymT y₁) : 0 < x :=
  pos_of_mem_wordDirectSumPow pos_of_mem_singleton_one y₁ (asymT_def y₁ ▸ hx)

/-- Every letter of `asymP y₁ y₂` is strictly positive. -/
theorem pos_of_mem_asymP {y₁ y₂ x : ℕ} (hx : x ∈ asymP y₁ y₂) : 0 < x :=
  pos_of_mem_wordDirectSumPow pos_of_mem_singleton_one (y₁ * y₂) (asymP_def y₁ y₂ ▸ hx)

/-- Every letter of `asymR y₁ y₂` is strictly positive. -/
theorem pos_of_mem_asymR {y₁ y₂ x : ℕ} (hx : x ∈ asymR y₁ y₂) : 0 < x :=
  pos_of_mem_wordSkewSumPow (fun _ h ↦ pos_of_mem_asymT h) y₂ (asymR_def y₁ y₂ ▸ hx)

/-- Every letter of `asymR' y₁ y₂ z₁ z₂` is strictly positive. -/
theorem pos_of_mem_asymR' {y₁ y₂ z₁ z₂ x : ℕ} (hx : x ∈ asymR' y₁ y₂ z₁ z₂) : 0 < x :=
  pos_of_mem_wordDirectSumPow (fun _ h ↦ pos_of_mem_wordSkewSumPow
    (fun _ h' ↦ pos_of_mem_asymR h') z₂ h) z₁ (asymR'_def y₁ y₂ z₁ z₂ ▸ hx)

/-- Every letter of `asymQ y₁ y₂ z₁ z₂` is strictly positive. -/
theorem pos_of_mem_asymQ {y₁ y₂ z₁ z₂ x : ℕ} (hx : x ∈ asymQ y₁ y₂ z₁ z₂) : 0 < x := by
  rw [asymQ_def, mem_append] at hx
  exact hx.elim (fun h ↦ pos_of_mem_wordSkewSumPow (fun _ h' ↦ pos_of_mem_asymP h') (z₁ * z₂) h)
    pos_of_mem_asymR'

/-- Every letter of `symExtremalQ n` is strictly positive. -/
theorem pos_of_mem_symExtremalQ {n x : ℕ} (hx : x ∈ symExtremalQ n) : 0 < x :=
  pos_of_mem_asymQ (symExtremalQ_def n ▸ hx)

/-- Exact letter multiplicity in `asymT y₁`. -/
@[simp, grind =] theorem count_asymT (y₁ x : ℕ) :
    (asymT y₁).count x = if x ∈ Finset.Icc 1 y₁ then 1 else 0 := by
  rw [asymT_def]; simpa only [Nat.mul_one] using count_wordDirectSumPow_of_Icc
    pos_of_mem_singleton_one wordMax_singleton_one count_singleton_one y₁ x

/-- Exact letter multiplicity in `asymP y₁ y₂`. -/
@[simp, grind =] theorem count_asymP (y₁ y₂ x : ℕ) :
    (asymP y₁ y₂).count x = if x ∈ Finset.Icc 1 (y₁ * y₂) then 1 else 0 := by
  rw [asymP_def]; simpa only [Nat.mul_one] using count_wordDirectSumPow_of_Icc
    pos_of_mem_singleton_one wordMax_singleton_one count_singleton_one (y₁ * y₂) x

/-- Exact letter multiplicity in `asymR y₁ y₂`. -/
@[simp, grind =] theorem count_asymR (y₁ y₂ x : ℕ) :
    (asymR y₁ y₂).count x = if x ∈ Finset.Icc 1 (y₁ * y₂) then 1 else 0 := by
  rw [asymR_def, count_wordSkewSumPow_of_Icc (fun _ h ↦ pos_of_mem_asymT h)
    (wordMax_asymT y₁) (count_asymT y₁) y₂ x, Nat.mul_comm]

/-- Exact letter multiplicity in `asymR' y₁ y₂ z₁ z₂`. -/
@[simp, grind =] theorem count_asymR' (y₁ y₂ z₁ z₂ x : ℕ) :
    (asymR' y₁ y₂ z₁ z₂).count x = if x ∈ Finset.Icc 1 (y₁ * y₂ * z₁ * z₂) then 1 else 0 := by
  rw [asymR'_def, count_wordDirectSumPow_of_Icc
    (fun _ h ↦ pos_of_mem_wordSkewSumPow (fun _ h' ↦ pos_of_mem_asymR h') z₂ h)
    (by rw [wordMax_wordSkewSumPow, wordMax_asymR])
    (count_wordSkewSumPow_of_Icc (fun _ h ↦ pos_of_mem_asymR h) (wordMax_asymR y₁ y₂)
      (count_asymR y₁ y₂) z₂) z₁ x, show z₁ * (z₂ * (y₁ * y₂)) = y₁ * y₂ * z₁ * z₂ by ring]

private def asymLeft (y₁ y₂ z₁ z₂ : ℕ) : List ℕ := (asymP y₁ y₂).wordSkewSumPow (z₁ * z₂)

private lemma length_asymLeft (y₁ y₂ z₁ z₂ : ℕ) :
    (asymLeft y₁ y₂ z₁ z₂).length = y₁ * y₂ * z₁ * z₂ := by
  rw [asymLeft, length_wordSkewSumPow, length_asymP]; ring

private lemma count_asymLeft (y₁ y₂ z₁ z₂ x : ℕ) :
    (asymLeft y₁ y₂ z₁ z₂).count x = if x ∈ Finset.Icc 1 (y₁ * y₂ * z₁ * z₂) then 1 else 0 := by
  rw [asymLeft, count_wordSkewSumPow_of_Icc (fun _ h ↦ pos_of_mem_asymP h) (wordMax_asymP y₁ y₂)
    (count_asymP y₁ y₂) (z₁ * z₂) x, show z₁ * z₂ * (y₁ * y₂) = y₁ * y₂ * z₁ * z₂ by ring]

/-- Exact letter multiplicity in `asymQ y₁ y₂ z₁ z₂`. -/
@[simp, grind =] theorem count_asymQ (y₁ y₂ z₁ z₂ x : ℕ) :
    (asymQ y₁ y₂ z₁ z₂).count x = if x ∈ Finset.Icc 1 (y₁ * y₂ * z₁ * z₂) then 2 else 0 := by
  rw [asymQ_def, count_append]
  change (asymLeft y₁ y₂ z₁ z₂).count x + (asymR' y₁ y₂ z₁ z₂).count x = _
  rw [count_asymLeft, count_asymR']; split_ifs <;> omega

/-- Exact letter multiplicity in `symExtremalQ n`. -/
@[simp, grind =] theorem count_symExtremalQ (n x : ℕ) :
    (symExtremalQ n).count x = if x ∈ Finset.Icc 1 (n ^ 4) then 2 else 0 := by
  rw [symExtremalQ_def, count_asymQ, show n * n * n * n = n ^ 4 by ring]

/-- Distinct letter set of `asymQ y₁ y₂ z₁ z₂`. -/
@[simp, grind =] theorem toFinset_asymQ (y₁ y₂ z₁ z₂ : ℕ) :
    (asymQ y₁ y₂ z₁ z₂).toFinset = Finset.Icc 1 (y₁ * y₂ * z₁ * z₂) := by
  ext x; rw [mem_toFinset, ← count_pos_iff, count_asymQ]; split_ifs with hx <;> simp [hx]

/-- Repeat count of `asymQ y₁ y₂ z₁ z₂` equals `y₁ * y₂ * z₁ * z₂`. -/
@[simp, grind =] theorem repeatCount_asymQ (y₁ y₂ z₁ z₂ : ℕ) :
    (asymQ y₁ y₂ z₁ z₂).repeatCount = y₁ * y₂ * z₁ * z₂ := by
  rw [repeatCount_eq_length_sub_card_toFinset, length_asymQ, toFinset_asymQ, Nat.card_Icc]; omega

/-- Repeat count of `symExtremalQ n` equals `n ^ 4`. -/
@[simp, grind =] theorem repeatCount_symExtremalQ (n : ℕ) :
    (symExtremalQ n).repeatCount = n ^ 4 := by
  rw [symExtremalQ_def, repeatCount_asymQ]; ring

end BuildingBlocks

section Section3Benchmarks

/-- Benchmark (Section 3): `21^{\oplus 3} = 214365`. -/
theorem wordDirectSumPow_benchmark_21 :
    ([2, 1] : List ℕ).wordDirectSumPow 3 = [2, 1, 4, 3, 6, 5] := by decide

/-- Benchmark (Section 3): `12^{\ominus 3} = 563412`. -/
theorem wordSkewSumPow_benchmark_12 :
    ([1, 2] : List ℕ).wordSkewSumPow 3 = [5, 6, 3, 4, 1, 2] := by decide

/-- Benchmark (Section 3): `asymR 3 3 = [7, 8, 9, 4, 5, 6, 1, 2, 3]`. -/
theorem asymR_three : asymR 3 3 = [7, 8, 9, 4, 5, 6, 1, 2, 3] := by
  rw [asymR_def, asymT_def]; decide

end Section3Benchmarks

section AsymRBounds

private lemma div_sub_one_skew {P a q Z : ℕ} (hP : 0 < P) (ha : a < P) :
    (a + 1 + (Z - 1 - q) * P - 1) / P = Z - 1 - q := by
  rw [show a + 1 + (Z - 1 - q) * P - 1 = a + (Z - 1 - q) * P by omega,
    Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt ha, Nat.zero_add]

private lemma no_strictMono_fin_succ {m : ℕ} (g : Fin (m + 1) → Fin m) (hg : StrictMono g) :
    False := by
  have hle := Fintype.card_le_of_injective g hg.injective; simp at hle

private lemma nodup_asymR (y₁ y₂ : ℕ) : (asymR y₁ y₂).Nodup :=
  List.nodup_iff_count_le_one.mpr fun x ↦ by rw [count_asymR]; split_ifs <;> omega

private lemma asymR_getElem_range {y₁ y₂ i : ℕ} (hi : i < (asymR y₁ y₂).length) :
    1 ≤ (asymR y₁ y₂)[i] ∧ (asymR y₁ y₂)[i] ≤ y₁ * y₂ := by
  have hcnt := List.count_pos_iff.mpr (List.getElem_mem hi)
  rw [count_asymR] at hcnt; split_ifs at hcnt with hmem <;> [exact Finset.mem_Icc.mp hmem; omega]

private lemma getElem_wordDirectSumPow_one (m i : ℕ)
    (hi : i < (([1] : List ℕ).wordDirectSumPow m).length) :
    (([1] : List ℕ).wordDirectSumPow m)[i] = i + 1 := by
  have hget := get_wordDirectSumPow (by decide : 0 < ([1] : List ℕ).length) m ⟨i, hi⟩
  rw [get_eq_getElem] at hget
  simpa [length_singleton, wordMax_singleton_one, Nat.add_comm] using hget

private lemma getElem_asymR (y₁ y₂ i : ℕ) (hi : i < (asymR y₁ y₂).length) :
    (asymR y₁ y₂)[i] = i % y₁ + 1 + (y₂ - 1 - i / y₁) * y₁ := by
  have hi_mul : i < y₁ * y₂ := length_asymR y₁ y₂ ▸ hi
  have hy₁ : 0 < y₁ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi_mul
  have hget := get_wordSkewSumPow (length_asymT y₁ ▸ hy₁) y₂ ⟨i, asymR_def y₁ y₂ ▸ hi⟩
  simp only [get_eq_getElem, length_asymT, wordMax_asymT] at hget
  have hT : (asymT y₁)[i % y₁]'(by rw [length_asymT]; exact Nat.mod_lt _ hy₁) = i % y₁ + 1 := by
    simpa only [asymT_def] using getElem_wordDirectSumPow_one y₁ (i % y₁) _
  change ((asymT y₁).wordSkewSumPow y₂)[i]'(asymR_def y₁ y₂ ▸ hi) = _; rw [hget, hT]

/-- No strictly increasing embedding of length `y₁ + 1` exists in `asymR y₁ y₂`. -/
theorem asymR_strictMono_false (y₁ y₂ : ℕ) (f : Fin (y₁ + 1) ↪o Fin (asymR y₁ y₂).length) :
    ¬ StrictMono (fun k ↦ (asymR y₁ y₂).get (f k)) := by
  intro hmono
  have h0_lt := Nat.lt_of_lt_of_eq (f 0).isLt (length_asymR y₁ y₂)
  have hy₁ : 0 < y₁ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h0_lt
  refine no_strictMono_fin_succ (fun k ↦ ⟨(f k).val % y₁, Nat.mod_lt _ hy₁⟩) fun k₁ k₂ hk ↦ ?_
  have hqi : (f k₁).val / y₁ < y₂ := (Nat.div_lt_iff_lt_mul hy₁).mpr
    (Nat.mul_comm y₂ y₁ ▸ Nat.lt_of_lt_of_eq (f k₁).isLt (length_asymR y₁ y₂))
  have hqj : (f k₂).val / y₁ < y₂ := (Nat.div_lt_iff_lt_mul hy₁).mpr
    (Nat.mul_comm y₂ y₁ ▸ Nat.lt_of_lt_of_eq (f k₂).isLt (length_asymR y₁ y₂))
  have hval_lt : (asymR y₁ y₂)[(f k₁).val] < (asymR y₁ y₂)[(f k₂).val] := by
    simpa only [get_eq_getElem] using hmono hk
  have hdiv_le := Nat.div_le_div_right (c := y₁) (Nat.sub_le_sub_right hval_lt.le 1)
  rw [getElem_asymR, getElem_asymR, div_sub_one_skew hy₁ (Nat.mod_lt _ hy₁),
    div_sub_one_skew hy₁ (Nat.mod_lt _ hy₁)] at hdiv_le
  have hq_eq : (f k₁).val / y₁ = (f k₂).val / y₁ :=
    le_antisymm (Nat.div_le_div_right (f.strictMono hk).le) (by omega)
  have hdm₁ := Nat.div_add_mod (f k₁).val y₁; have hdm₂ := Nat.div_add_mod (f k₂).val y₁
  have hf_lt : (f k₁).val < (f k₂).val := f.strictMono hk
  rw [hq_eq] at hdm₁; change (f k₁).val % y₁ < (f k₂).val % y₁; omega

/-- No strictly decreasing embedding of length `y₂ + 1` exists in `asymR y₁ y₂`. -/
theorem asymR_strictAnti_false (y₁ y₂ : ℕ) (f : Fin (y₂ + 1) ↪o Fin (asymR y₁ y₂).length) :
    ¬ StrictAnti (fun k ↦ (asymR y₁ y₂).get (f k)) := by
  intro hanti
  have h0_lt := Nat.lt_of_lt_of_eq (f 0).isLt (length_asymR y₁ y₂)
  have hy₁ : 0 < y₁ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h0_lt
  refine no_strictMono_fin_succ (fun k ↦ ⟨(f k).val / y₁, (Nat.div_lt_iff_lt_mul hy₁).mpr
    (Nat.mul_comm y₂ y₁ ▸ Nat.lt_of_lt_of_eq (f k).isLt (length_asymR y₁ y₂))⟩)
    fun k₁ k₂ hk ↦ ?_
  change (f k₁).val / y₁ < (f k₂).val / y₁
  refine lt_of_le_of_ne (Nat.div_le_div_right (f.strictMono hk).le) fun hq_eq ↦ ?_
  have hdm₁ := Nat.div_add_mod (f k₁).val y₁; have hdm₂ := Nat.div_add_mod (f k₂).val y₁
  have hf_lt : (f k₁).val < (f k₂).val := f.strictMono hk
  rw [hq_eq] at hdm₁; have hmod : (f k₁).val % y₁ < (f k₂).val % y₁ := by omega
  have hgt : (asymR y₁ y₂)[(f k₁).val] < (asymR y₁ y₂)[(f k₂).val] := by
    rw [getElem_asymR, getElem_asymR, hq_eq]; omega
  exact (hanti hk).not_gt (by simpa only [get_eq_getElem] using hgt)

/-- `asymR y₁ y₂` avoids the strictly increasing pattern of length `y₁ + 1`. -/
theorem asymR_avoids_inc (y₁ y₂ : ℕ) :
    ¬ (asymR y₁ y₂).ContainsPattern (List.range (y₁ + 1)) := by
  rw [containsPattern_range_iff]; rintro ⟨f, hmono⟩; exact asymR_strictMono_false y₁ y₂ f hmono

/-- `asymR y₁ y₂` avoids the strictly decreasing pattern of length `y₂ + 1`. -/
theorem asymR_avoids_dec (y₁ y₂ : ℕ) :
    ¬ (asymR y₁ y₂).ContainsPattern (List.range (y₂ + 1)).reverse := by
  rw [containsPattern_range_reverse_iff]
  rintro ⟨f, hanti⟩; exact asymR_strictAnti_false y₁ y₂ f hanti

/-- Any non-decreasing subword of `asymR y₁ y₂` has length at most `y₁`. -/
theorem length_le_of_sublist_asymR_isNonDecreasing {y₁ y₂ : ℕ} {u : List ℕ}
    (hu : u <+ asymR y₁ y₂) (hnd : IsNonDecreasing u) : u.length ≤ y₁ := by
  by_contra hlt
  have hinc := isStrictlyIncreasing_sublist (List.take_sublist (y₁ + 1) u)
    (isStrictlyIncreasing_of_isNonDecreasing_nodup hnd ((nodup_asymR y₁ y₂).sublist hu))
  exact asymR_avoids_inc y₁ y₂ (containsPattern_range_iff_exists_sublist.mpr
    ⟨u.take (y₁ + 1), (List.take_sublist _ _).trans hu, by simp [Nat.lt_of_not_ge hlt], hinc⟩)

/-- Any non-increasing subword of `asymR y₁ y₂` has length at most `y₂`. -/
theorem length_le_of_sublist_asymR_isNonIncreasing {y₁ y₂ : ℕ} {u : List ℕ}
    (hu : u <+ asymR y₁ y₂) (hni : IsNonIncreasing u) : u.length ≤ y₂ := by
  by_contra hlt
  have hdec := isStrictlyDecreasing_sublist (List.take_sublist (y₂ + 1) u)
    (isStrictlyDecreasing_of_isNonIncreasing_nodup hni ((nodup_asymR y₁ y₂).sublist hu))
  exact asymR_avoids_dec y₁ y₂ (containsPattern_range_reverse_iff_exists_sublist.mpr
    ⟨u.take (y₂ + 1), (List.take_sublist _ _).trans hu, by simp [Nat.lt_of_not_ge hlt], hdec⟩)

end AsymRBounds

section AsymQAvoidance

private lemma nodup_asymLeft (y₁ y₂ z₁ z₂ : ℕ) : (asymLeft y₁ y₂ z₁ z₂).Nodup :=
  List.nodup_iff_count_le_one.mpr fun x ↦ by rw [count_asymLeft]; split_ifs <;> omega

private lemma nodup_asymR' (y₁ y₂ z₁ z₂ : ℕ) : (asymR' y₁ y₂ z₁ z₂).Nodup :=
  List.nodup_iff_count_le_one.mpr fun x ↦ by rw [count_asymR']; split_ifs <;> omega

private lemma asymQ_getElem_left {y₁ y₂ z₁ z₂ i : ℕ} (hi : i < y₁ * y₂ * z₁ * z₂)
    (hiQ : i < (asymQ y₁ y₂ z₁ z₂).length) :
    (asymQ y₁ y₂ z₁ z₂)[i] = (asymLeft y₁ y₂ z₁ z₂)[i]'(length_asymLeft y₁ y₂ z₁ z₂ ▸ hi) := by
  have happ : asymQ y₁ y₂ z₁ z₂ = asymLeft y₁ y₂ z₁ z₂ ++ asymR' y₁ y₂ z₁ z₂ := asymQ_def ..
  simp only [happ, List.getElem_append_left (length_asymLeft y₁ y₂ z₁ z₂ ▸ hi)]

private lemma asymQ_getElem_right {y₁ y₂ z₁ z₂ i : ℕ} (hle : y₁ * y₂ * z₁ * z₂ ≤ i)
    (hiQ : i < (asymQ y₁ y₂ z₁ z₂).length) :
    (asymQ y₁ y₂ z₁ z₂)[i] = (asymR' y₁ y₂ z₁ z₂)[i - y₁ * y₂ * z₁ * z₂]'(by
      have := Nat.lt_of_lt_of_eq hiQ (length_asymQ y₁ y₂ z₁ z₂); rw [length_asymR']; omega) := by
  have happ : asymQ y₁ y₂ z₁ z₂ = asymLeft y₁ y₂ z₁ z₂ ++ asymR' y₁ y₂ z₁ z₂ := asymQ_def ..
  simp only [happ, List.getElem_append_right (length_asymLeft y₁ y₂ z₁ z₂ ▸ hle), length_asymLeft]

private lemma asymQ_split_of_lt_of_get_eq {y₁ y₂ z₁ z₂ : ℕ}
    {i j : Fin (asymQ y₁ y₂ z₁ z₂).length} (hij : i < j)
    (heq : (asymQ y₁ y₂ z₁ z₂).get i = (asymQ y₁ y₂ z₁ z₂).get j) :
    i.val < y₁ * y₂ * z₁ * z₂ ∧ y₁ * y₂ * z₁ * z₂ ≤ j.val := by
  simp only [get_eq_getElem] at heq
  refine ⟨by by_contra hi_ge; have hle := Nat.le_of_not_lt hi_ge
             rw [asymQ_getElem_right hle i.isLt,
               asymQ_getElem_right (hle.trans hij.le) j.isLt] at heq
             have hidx := ((nodup_asymR' y₁ y₂ z₁ z₂).getElem_inj_iff).mp heq
             have hij_v : i.val < j.val := hij; omega,
    by by_contra hj_lt; have hlt := Nat.lt_of_not_ge hj_lt
       rw [asymQ_getElem_left (Nat.lt_trans hij hlt) i.isLt,
         asymQ_getElem_left hlt j.isLt] at heq
       exact hij.ne (Fin.ext (((nodup_asymLeft y₁ y₂ z₁ z₂).getElem_inj_iff).mp heq))⟩

private lemma asymLeft_pos_of_fin {y₁ y₂ z₁ z₂ : ℕ} (i : Fin (asymLeft y₁ y₂ z₁ z₂).length) :
    0 < y₁ * y₂ ∧ i.val / (y₁ * y₂) < z₁ * z₂ := by
  have hi : i.val < y₁ * y₂ * (z₁ * z₂) :=
    Nat.mul_assoc (y₁ * y₂) z₁ z₂ ▸ Nat.lt_of_lt_of_eq i.isLt (length_asymLeft y₁ y₂ z₁ z₂)
  have hP : 0 < y₁ * y₂ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi
  exact ⟨hP, (Nat.div_lt_iff_lt_mul hP).mpr (by rwa [Nat.mul_comm])⟩

private lemma getElem_asymLeft {y₁ y₂ z₁ z₂ i : ℕ} (hi : i < (asymLeft y₁ y₂ z₁ z₂).length) :
    (asymLeft y₁ y₂ z₁ z₂)[i] =
      i % (y₁ * y₂) + 1 + (z₁ * z₂ - 1 - i / (y₁ * y₂)) * (y₁ * y₂) := by
  have hP := (asymLeft_pos_of_fin ⟨i, hi⟩).1
  have hget := get_wordSkewSumPow (length_asymP y₁ y₂ ▸ hP) (z₁ * z₂) ⟨i, hi⟩
  simp only [get_eq_getElem, length_asymP, wordMax_asymP] at hget
  have hP_lt : (asymP y₁ y₂)[i % (y₁ * y₂)]'(by
      rw [length_asymP]; exact Nat.mod_lt _ hP) = i % (y₁ * y₂) + 1 := by
    simpa only [asymP_def] using getElem_wordDirectSumPow_one (y₁ * y₂) (i % (y₁ * y₂)) _
  exact hget.trans (by rw [hP_lt])

private lemma asymLeft_block_order {y₁ y₂ z₁ z₂ : ℕ} {i j : Fin (asymLeft y₁ y₂ z₁ z₂).length}
    (hij : i < j) :
    ((asymLeft y₁ y₂ z₁ z₂).get i < (asymLeft y₁ y₂ z₁ z₂).get j →
      ((asymLeft y₁ y₂ z₁ z₂).get i - 1) / (y₁ * y₂) =
        ((asymLeft y₁ y₂ z₁ z₂).get j - 1) / (y₁ * y₂)) ∧
    ((asymLeft y₁ y₂ z₁ z₂).get j < (asymLeft y₁ y₂ z₁ z₂).get i →
      ((asymLeft y₁ y₂ z₁ z₂).get i - 1) / (y₁ * y₂) ≠
        ((asymLeft y₁ y₂ z₁ z₂).get j - 1) / (y₁ * y₂)) := by
  obtain ⟨hP, hqi⟩ := asymLeft_pos_of_fin i; have hqj := (asymLeft_pos_of_fin j).2
  simp only [get_eq_getElem]
  have hd (k : Fin (asymLeft y₁ y₂ z₁ z₂).length) :
      ((asymLeft y₁ y₂ z₁ z₂)[k.val] - 1) / (y₁ * y₂) = z₁ * z₂ - 1 - k.val / (y₁ * y₂) := by
    rw [getElem_asymLeft k.isLt, div_sub_one_skew hP (Nat.mod_lt _ hP)]
  have hq_le := Nat.div_le_div_right (c := y₁ * y₂) hij.le
  refine ⟨fun hlt ↦ ?_, fun hgt heq ↦ ?_⟩
  · have hdiv := Nat.div_le_div_right (c := y₁ * y₂) (Nat.sub_le_sub_right hlt.le 1)
    rw [hd i, hd j] at hdiv ⊢; omega
  · rw [hd i, hd j] at heq
    have hq_eq : i.val / (y₁ * y₂) = j.val / (y₁ * y₂) := by omega
    have hdm₁ := Nat.div_add_mod i.val (y₁ * y₂); have hdm₂ := Nat.div_add_mod j.val (y₁ * y₂)
    have hij_v : i.val < j.val := hij; rw [hq_eq] at hdm₁
    have hlt : (asymLeft y₁ y₂ z₁ z₂)[i.val] < (asymLeft y₁ y₂ z₁ z₂)[j.val] := by
      rw [getElem_asymLeft i.isLt, getElem_asymLeft j.isLt, hq_eq]; omega
    omega

private lemma asymR'_get_div_mod {y₁ y₂ z₁ z₂ : ℕ} (j : Fin (asymR' y₁ y₂ z₁ z₂).length) :
    0 < y₁ * y₂ ∧ 0 < z₁ ∧ 0 < z₂ ∧
    (j.val % (y₁ * y₂ * z₂)) / (y₁ * y₂) < z₂ ∧
    (((asymR' y₁ y₂ z₁ z₂).get j - 1) / (y₁ * y₂)) / z₂ = j.val / (y₁ * y₂ * z₂) ∧
    (((asymR' y₁ y₂ z₁ z₂).get j - 1) / (y₁ * y₂)) % z₂ =
      z₂ - 1 - (j.val % (y₁ * y₂ * z₂)) / (y₁ * y₂) ∧
    ∀ hjR : j.val % (y₁ * y₂) < (asymR y₁ y₂).length,
      (asymR' y₁ y₂ z₁ z₂).get j =
        (y₁ * y₂) * (((asymR' y₁ y₂ z₁ z₂).get j - 1) / (y₁ * y₂)) +
          (asymR y₁ y₂)[j.val % (y₁ * y₂)]'hjR := by
  have hj_lt := Nat.lt_of_lt_of_eq j.isLt (length_asymR' y₁ y₂ z₁ z₂)
  have hP : 0 < y₁ * y₂ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hj_lt
  have hz₁ : 0 < z₁ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hj_lt
  have hz₂ : 0 < z₂ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hj_lt
  have hW_pos : 0 < y₁ * y₂ * z₂ := Nat.mul_pos hP hz₂
  have hv_lt : (j.val % (y₁ * y₂ * z₂)) / (y₁ * y₂) < z₂ := (Nat.div_lt_iff_lt_mul hP).mpr
    (Nat.mul_comm (y₁ * y₂) z₂ ▸ Nat.mod_lt _ hW_pos)
  let inner := (asymR y₁ y₂).wordSkewSumPow z₂
  have hinner_len : inner.length = y₁ * y₂ * z₂ := by
    rw [length_wordSkewSumPow, length_asymR]; ring
  have hget₁ :=
    get_wordDirectSumPow (hinner_len ▸ hW_pos) z₁ ⟨j.val, asymR'_def y₁ y₂ z₁ z₂ ▸ j.isLt⟩
  simp only [inner, get_eq_getElem, hinner_len, wordMax_wordSkewSumPow, wordMax_asymR] at hget₁
  have hget₂ := get_wordSkewSumPow (length_asymR y₁ y₂ ▸ hP) z₂
    ⟨j.val % (y₁ * y₂ * z₂), hinner_len.symm ▸ Nat.mod_lt j.val hW_pos⟩
  simp only [get_eq_getElem, length_asymR, wordMax_asymR,
    Nat.mod_mod_of_dvd j.val (dvd_mul_right (y₁ * y₂) z₂)] at hget₂
  have hr_lt : j.val % (y₁ * y₂) < (asymR y₁ y₂).length :=
    (length_asymR y₁ y₂).symm ▸ Nat.mod_lt _ hP
  obtain ⟨hr_lo, hr_hi⟩ := asymR_getElem_range hr_lt
  have hsub : (asymR' y₁ y₂ z₁ z₂).get j - 1 = ((asymR y₁ y₂)[j.val % (y₁ * y₂)]'hr_lt - 1) +
      ((j.val / (y₁ * y₂ * z₂)) * z₂ + (z₂ - 1 - (j.val % (y₁ * y₂ * z₂)) / (y₁ * y₂))) *
        (y₁ * y₂) := by
    change ((inner.wordDirectSumPow z₁)[j.val]'(asymR'_def y₁ y₂ z₁ z₂ ▸ j.isLt)) - 1 = _
    rw [hget₁, show z₂ * (y₁ * y₂) = y₁ * y₂ * z₂ by ring, hget₂, show (j.val / (y₁ * y₂ * z₂)) *
      (y₁ * y₂ * z₂) = (j.val / (y₁ * y₂ * z₂)) * z₂ * (y₁ * y₂) by ring, Nat.add_mul]; omega
  have hr_sub_lt : (asymR y₁ y₂)[j.val % (y₁ * y₂)]'hr_lt - 1 < y₁ * y₂ := by omega
  have hdiv : ((asymR' y₁ y₂ z₁ z₂).get j - 1) / (y₁ * y₂) =
      (j.val / (y₁ * y₂ * z₂)) * z₂ + (z₂ - 1 - (j.val % (y₁ * y₂ * z₂)) / (y₁ * y₂)) := by
    rw [hsub, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hr_sub_lt, Nat.zero_add]
  have hlt_z₂ : z₂ - 1 - (j.val % (y₁ * y₂ * z₂)) / (y₁ * y₂) < z₂ :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hz₂ zero_lt_one)
  refine ⟨hP, hz₁, hz₂, hv_lt, ?_, ?_, fun _ ↦ ?_⟩
  · rw [hdiv, Nat.mul_comm _ z₂, Nat.mul_add_div hz₂, Nat.div_eq_of_lt hlt_z₂, Nat.add_zero]
  · rw [hdiv, Nat.mul_comm _ z₂, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_z₂]
  · have hmod : ((asymR' y₁ y₂ z₁ z₂).get j - 1) % (y₁ * y₂) + 1 =
        (asymR y₁ y₂)[j.val % (y₁ * y₂)]'hr_lt := by
      rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_sub_lt]; omega
    have hdm := Nat.div_add_mod ((asymR' y₁ y₂ z₁ z₂).get j - 1) (y₁ * y₂)
    have hpos : 1 ≤ (asymR' y₁ y₂ z₁ z₂).get j := pos_of_mem_asymR' (List.get_mem _ _)
    omega

private lemma asymR'_of_const_div {y₁ y₂ z₁ z₂ m C : ℕ}
    (pos₂ : Fin (m + 1) ↪o Fin (asymR' y₁ y₂ z₁ z₂).length)
    (hC : ∀ b : Fin (m + 1), ((asymR' y₁ y₂ z₁ z₂).get (pos₂ b) - 1) / (y₁ * y₂) = C) :
    ∃ f : Fin (m + 1) ↪o Fin (asymR y₁ y₂).length, ∀ b : Fin (m + 1),
      (asymR' y₁ y₂ z₁ z₂).get (pos₂ b) = y₁ * y₂ * C + (asymR y₁ y₂).get (f b) := by
  have hP := (asymR'_get_div_mod (pos₂ 0)).1
  refine ⟨OrderEmbedding.ofStrictMono (fun b ↦
    ⟨(pos₂ b).val % (y₁ * y₂), (length_asymR y₁ y₂).symm ▸ Nat.mod_lt _ hP⟩)
    fun b₁ b₂ hb ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨-, -, -, hv₁, hu₁, hm₁, -⟩ := asymR'_get_div_mod (pos₂ b₁)
    obtain ⟨-, -, -, hv₂, hu₂, hm₂, -⟩ := asymR'_get_div_mod (pos₂ b₂)
    have hB := (hC b₁).trans (hC b₂).symm
    have hu_eq : (pos₂ b₁).val / (y₁ * y₂ * z₂) = (pos₂ b₂).val / (y₁ * y₂ * z₂) := by
      rw [← hu₁, ← hu₂, hB]
    have hv_eq : ((pos₂ b₁).val % (y₁ * y₂ * z₂)) / (y₁ * y₂) =
        ((pos₂ b₂).val % (y₁ * y₂ * z₂)) / (y₁ * y₂) := by
      have hm := congrArg (· % z₂) hB; rw [hm₁, hm₂] at hm; omega
    have hdmW₁ := Nat.div_add_mod (pos₂ b₁).val (y₁ * y₂ * z₂)
    have hdmW₂ := Nat.div_add_mod (pos₂ b₂).val (y₁ * y₂ * z₂)
    have hdmP₁ := Nat.div_add_mod ((pos₂ b₁).val % (y₁ * y₂ * z₂)) (y₁ * y₂)
    have hdmP₂ := Nat.div_add_mod ((pos₂ b₂).val % (y₁ * y₂ * z₂)) (y₁ * y₂)
    rw [hu_eq] at hdmW₁
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right (y₁ * y₂) z₂), hv_eq] at hdmP₁
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right (y₁ * y₂) z₂)] at hdmP₂
    have hj_lt : (pos₂ b₁).val < (pos₂ b₂).val := pos₂.strictMono hb
    change (pos₂ b₁).val % (y₁ * y₂) < (pos₂ b₂).val % (y₁ * y₂); omega
  · have hr : (pos₂ b).val % (y₁ * y₂) < (asymR y₁ y₂).length :=
      (length_asymR y₁ y₂).symm ▸ Nat.mod_lt _ hP
    have heq := (asymR'_get_div_mod (pos₂ b)).2.2.2.2.2.2 hr
    rw [hC b] at heq; simp only [get_eq_getElem] at heq ⊢; exact heq

private lemma asymR'_outer_lt_of_div_lt {y₁ y₂ z₁ z₂ : ℕ}
    {j₁ j₂ : Fin (asymR' y₁ y₂ z₁ z₂).length} (hj : j₁ < j₂)
    (hB : ((asymR' y₁ y₂ z₁ z₂).get j₁ - 1) / (y₁ * y₂) <
      ((asymR' y₁ y₂ z₁ z₂).get j₂ - 1) / (y₁ * y₂)) :
    j₁.val / (y₁ * y₂ * z₂) < j₂.val / (y₁ * y₂ * z₂) := by
  obtain ⟨-, -, hz₂, hv₁, hu₁, hm₁, -⟩ := asymR'_get_div_mod j₁
  obtain ⟨-, -, -, hv₂, hu₂, hm₂, -⟩ := asymR'_get_div_mod j₂
  refine lt_of_le_of_ne (Nat.div_le_div_right hj.le) fun hu_eq ↦ ?_
  have hdm₁ := Nat.div_add_mod j₁.val (y₁ * y₂ * z₂)
  have hdm₂ := Nat.div_add_mod j₂.val (y₁ * y₂ * z₂)
  have hj_v : j₁.val < j₂.val := hj; rw [hu_eq] at hdm₁
  have hv_le := Nat.div_le_div_right (c := y₁ * y₂) (show j₁.val % (y₁ * y₂ * z₂) ≤
    j₂.val % (y₁ * y₂ * z₂) by omega)
  have hdmB₁ := Nat.div_add_mod (((asymR' y₁ y₂ z₁ z₂).get j₁ - 1) / (y₁ * y₂)) z₂
  have hdmB₂ := Nat.div_add_mod (((asymR' y₁ y₂ z₁ z₂).get j₂ - 1) / (y₁ * y₂)) z₂
  rw [hu₁, hu_eq, hm₁] at hdmB₁; rw [hu₂, hm₂] at hdmB₂; omega

private lemma asymR'_inner_lt_of_div_gt {y₁ y₂ z₁ z₂ : ℕ}
    {j₁ j₂ : Fin (asymR' y₁ y₂ z₁ z₂).length} (hj : j₁ < j₂)
    (hB : ((asymR' y₁ y₂ z₁ z₂).get j₂ - 1) / (y₁ * y₂) <
      ((asymR' y₁ y₂ z₁ z₂).get j₁ - 1) / (y₁ * y₂)) :
    (j₁.val % (y₁ * y₂ * z₂)) / (y₁ * y₂) < (j₂.val % (y₁ * y₂ * z₂)) / (y₁ * y₂) := by
  obtain ⟨-, -, hz₂, hv₁, hu₁, hm₁, -⟩ := asymR'_get_div_mod j₁
  obtain ⟨-, -, -, hv₂, hu₂, hm₂, -⟩ := asymR'_get_div_mod j₂
  have hle₁ := Nat.div_le_div_right (c := y₁ * y₂ * z₂) hj.le
  have hle₂ := Nat.div_le_div_right (c := z₂) hB.le
  rw [hu₁, hu₂] at hle₂
  have hu_eq : j₁.val / (y₁ * y₂ * z₂) = j₂.val / (y₁ * y₂ * z₂) := le_antisymm hle₁ hle₂
  have hdmB₁ := Nat.div_add_mod (((asymR' y₁ y₂ z₁ z₂).get j₁ - 1) / (y₁ * y₂)) z₂
  have hdmB₂ := Nat.div_add_mod (((asymR' y₁ y₂ z₁ z₂).get j₂ - 1) / (y₁ * y₂)) z₂
  rw [hu₁, hu_eq, hm₁] at hdmB₁; rw [hu₂, hm₂] at hdmB₂; omega

private lemma biMonotonePattern_split_asymQ {y₁ y₂ z₁ z₂ m : ℕ} {e₁ e₂ : WordDir}
    (h : (asymQ y₁ y₂ z₁ z₂).ContainsPattern (biMonotonePattern m e₁ e₂)) :
    ∃ (u : Fin (m + 1) → ℕ)
      (pos₁ : Fin (m + 1) ↪o Fin (asymLeft y₁ y₂ z₁ z₂).length)
      (pos₂ : Fin (m + 1) ↪o Fin (asymR' y₁ y₂ z₁ z₂).length),
      StrictMono u ∧
      (∀ a : Fin (m + 1), (asymLeft y₁ y₂ z₁ z₂).get (pos₁ a) = u (e₁.applyFin a)) ∧
      (∀ b : Fin (m + 1), (asymR' y₁ y₂ z₁ z₂).get (pos₂ b) = u (e₂.applyFin b)) := by
  rw [containsPattern_biMonotonePattern_iff] at h
  rcases h with ⟨u, p₁, p₂, hu, hsep, hp₁, hp₂⟩
  let M := y₁ * y₂ * z₁ * z₂
  have hp₁_lt : ∀ a, (p₁ a).val < M := fun a ↦ (asymQ_split_of_lt_of_get_eq
    (hsep a (e₂.applyFin (e₁.applyFin a))) (by rw [hp₁, hp₂, WordDir.applyFin_applyFin])).1
  have hp₂_ge : ∀ b, M ≤ (p₂ b).val := fun b ↦ (asymQ_split_of_lt_of_get_eq
    (hsep (e₁.applyFin (e₂.applyFin b)) b) (by rw [hp₁, hp₂, WordDir.applyFin_applyFin])).2
  let pos₁ : Fin (m + 1) ↪o Fin (asymLeft y₁ y₂ z₁ z₂).length := OrderEmbedding.ofStrictMono
    (fun a ↦ ⟨(p₁ a).val, (length_asymLeft y₁ y₂ z₁ z₂).symm ▸ hp₁_lt a⟩)
    fun _ _ ha ↦ p₁.strictMono ha
  let pos₂ : Fin (m + 1) ↪o Fin (asymR' y₁ y₂ z₁ z₂).length := OrderEmbedding.ofStrictMono
    (fun b ↦ ⟨(p₂ b).val - M, by
      have hb := Nat.lt_of_lt_of_eq (p₂ b).isLt (length_asymQ y₁ y₂ z₁ z₂)
      rw [length_asymR']; omega⟩)
    fun b₁ b₂ hb ↦ by
      have := hp₂_ge b₁; have hlt : (p₂ b₁).val < (p₂ b₂).val := p₂.strictMono hb
      change (p₂ b₁).val - M < (p₂ b₂).val - M; omega
  refine ⟨u, pos₁, pos₂, hu, fun a ↦ ?_, fun b ↦ ?_⟩
  · have hgi := asymQ_getElem_left (hp₁_lt a) (p₁ a).isLt
    simp only [get_eq_getElem] at hp₁ ⊢; exact hgi.symm.trans (hp₁ a)
  · have hgj := asymQ_getElem_right (hp₂_ge b) (p₂ b).isLt
    simp only [get_eq_getElem] at hp₂ ⊢; exact hgj.symm.trans (hp₂ b)

private lemma asymQ_biMonotone_id_block_const {y₁ y₂ z₁ z₂ m : ℕ}
    (u : Fin (m + 1) → ℕ) (pos₁ : Fin (m + 1) ↪o Fin (asymLeft y₁ y₂ z₁ z₂).length)
    (hu : StrictMono u)
    (hget₁ : ∀ a : Fin (m + 1), (asymLeft y₁ y₂ z₁ z₂).get (pos₁ a) = u a)
    (k : Fin (m + 1)) : (u k - 1) / (y₁ * y₂) = (u 0 - 1) / (y₁ * y₂) := by
  rcases eq_or_ne k 0 with rfl | hne
  · rfl
  · have hk : 0 < k := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
    have h := (asymLeft_block_order (pos₁.strictMono hk)).1 (by rw [hget₁, hget₁]; exact hu hk)
    rw [hget₁, hget₁] at h; exact h.symm

private lemma asymQ_biMonotone_rev_block_inj {y₁ y₂ z₁ z₂ m : ℕ}
    (u : Fin (m + 1) → ℕ) (pos₁ : Fin (m + 1) ↪o Fin (asymLeft y₁ y₂ z₁ z₂).length)
    (hu : StrictMono u)
    (hget₁ : ∀ a : Fin (m + 1), (asymLeft y₁ y₂ z₁ z₂).get (pos₁ a) = u a.rev)
    {k₁ k₂ : Fin (m + 1)} (hk : k₁ < k₂) :
    (u k₁ - 1) / (y₁ * y₂) ≠ (u k₂ - 1) / (y₁ * y₂) := by
  have h := (asymLeft_block_order (pos₁.strictMono (Fin.rev_lt_rev.mpr hk))).2
    (by rw [hget₁, hget₁, Fin.rev_rev, Fin.rev_rev]; exact hu hk)
  rw [hget₁, hget₁, Fin.rev_rev, Fin.rev_rev] at h; exact Ne.symm h

/-- `asymQ y₁ y₂ z₁ z₂` avoids `0³`. -/
theorem asymQ_avoids_const_three (y₁ y₂ z₁ z₂ : ℕ) :
    ¬ (asymQ y₁ y₂ z₁ z₂).ContainsPattern (constPattern 3) := by
  rw [containsPattern_constPattern_succ_iff]
  rintro ⟨x, -, hcnt⟩; rw [count_asymQ] at hcnt; split_ifs at hcnt <;> omega

/-- `asymQ y₁ y₂ z₁ z₂` avoids `0011` and `1100`. -/
theorem asymQ_avoids_doublePattern_one (y₁ y₂ z₁ z₂ : ℕ) (e : WordDir) :
    ¬ (asymQ y₁ y₂ z₁ z₂).ContainsPattern (doublePattern 1 e) := by
  rw [containsPattern_doublePattern_iff]
  rintro ⟨v, p₀, p₁, h01, hsep, hval, -⟩
  have hge := (asymQ_split_of_lt_of_get_eq (h01 0) ((hval 0).1.trans (hval 0).2.symm)).2
  have hlt := (asymQ_split_of_lt_of_get_eq (h01 1) ((hval 1).1.trans (hval 1).2.symm)).1
  have hsep01 : (p₁ 0).val < (p₀ 1).val := hsep 0 1 (by decide); omega

/-- `asymQ y₁ y₂ z₁ z₂` avoids `(01⋯y₁)(01⋯y₁)`. -/
theorem asymQ_avoids_biMonotonePattern_id_id (y₁ y₂ z₁ z₂ : ℕ) :
    ¬ (asymQ y₁ y₂ z₁ z₂).ContainsPattern (biMonotonePattern y₁ .id .id) := by
  intro h
  obtain ⟨u, pos₁, pos₂, hu, hget₁, hget₂⟩ := biMonotonePattern_split_asymQ h
  simp only [WordDir.applyFin_id] at hget₁ hget₂
  obtain ⟨f, hf⟩ := asymR'_of_const_div pos₂ fun b ↦ by
    rw [hget₂, asymQ_biMonotone_id_block_const u pos₁ hu hget₁ b]
  refine asymR_strictMono_false y₁ y₂ f fun b₁ b₂ hb ↦ ?_
  have hlt : (asymR' y₁ y₂ z₁ z₂).get (pos₂ b₁) < (asymR' y₁ y₂ z₁ z₂).get (pos₂ b₂) := by
    rw [hget₂, hget₂]; exact hu hb
  rw [hf b₁, hf b₂] at hlt; exact Nat.add_lt_add_iff_left.mp hlt

/-- `asymQ y₁ y₂ z₁ z₂` avoids `(01⋯y₂)(y₂⋯10)`. -/
theorem asymQ_avoids_biMonotonePattern_id_rev (y₁ y₂ z₁ z₂ : ℕ) :
    ¬ (asymQ y₁ y₂ z₁ z₂).ContainsPattern (biMonotonePattern y₂ .id .rev) := by
  intro h
  obtain ⟨u, pos₁, pos₂, hu, hget₁, hget₂⟩ := biMonotonePattern_split_asymQ h
  simp only [WordDir.applyFin_id, WordDir.applyFin_rev] at hget₁ hget₂
  obtain ⟨f, hf⟩ := asymR'_of_const_div pos₂ fun b ↦ by
    rw [hget₂, asymQ_biMonotone_id_block_const u pos₁ hu hget₁ b.rev]
  refine asymR_strictAnti_false y₁ y₂ f fun b₁ b₂ hb ↦ ?_
  have hlt : (asymR' y₁ y₂ z₁ z₂).get (pos₂ b₂) < (asymR' y₁ y₂ z₁ z₂).get (pos₂ b₁) := by
    rw [hget₂, hget₂]; exact hu (Fin.rev_lt_rev.mpr hb)
  rw [hf b₁, hf b₂] at hlt; exact Nat.add_lt_add_iff_left.mp hlt

/-- `asymQ y₁ y₂ z₁ z₂` avoids `(z₁⋯10)(01⋯z₁)`. -/
theorem asymQ_avoids_biMonotonePattern_rev_id (y₁ y₂ z₁ z₂ : ℕ) :
    ¬ (asymQ y₁ y₂ z₁ z₂).ContainsPattern (biMonotonePattern z₁ .rev .id) := by
  intro h
  obtain ⟨u, pos₁, pos₂, hu, hget₁, hget₂⟩ := biMonotonePattern_split_asymQ h
  simp only [WordDir.applyFin_rev, WordDir.applyFin_id] at hget₁ hget₂
  obtain ⟨hP, -, hz₂, -⟩ := asymR'_get_div_mod (pos₂ 0)
  let g : Fin (z₁ + 1) → Fin z₁ := fun b ↦ ⟨(pos₂ b).val / (y₁ * y₂ * z₂),
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos hP hz₂)).mpr (by
      rw [show z₁ * (y₁ * y₂ * z₂) = y₁ * y₂ * z₁ * z₂ by ring]
      exact Nat.lt_of_lt_of_eq (pos₂ b).isLt (length_asymR' y₁ y₂ z₁ z₂))⟩
  refine no_strictMono_fin_succ g fun b₁ b₂ hb ↦ ?_
  have hlt_val : (asymR' y₁ y₂ z₁ z₂).get (pos₂ b₁) < (asymR' y₁ y₂ z₁ z₂).get (pos₂ b₂) := by
    rw [hget₂, hget₂]; exact hu hb
  exact asymR'_outer_lt_of_div_lt (pos₂.strictMono hb)
    (lt_of_le_of_ne (Nat.div_le_div_right (Nat.sub_le_sub_right hlt_val.le 1))
      (by rw [hget₂, hget₂]; exact asymQ_biMonotone_rev_block_inj u pos₁ hu hget₁ hb))

/-- `asymQ y₁ y₂ z₁ z₂` avoids `(z₂⋯10)(z₂⋯10)`. -/
theorem asymQ_avoids_biMonotonePattern_rev_rev (y₁ y₂ z₁ z₂ : ℕ) :
    ¬ (asymQ y₁ y₂ z₁ z₂).ContainsPattern (biMonotonePattern z₂ .rev .rev) := by
  intro h
  obtain ⟨u, pos₁, pos₂, hu, hget₁, hget₂⟩ := biMonotonePattern_split_asymQ h
  simp only [WordDir.applyFin_rev] at hget₁ hget₂
  let g : Fin (z₂ + 1) → Fin z₂ := fun b ↦
    ⟨((pos₂ b).val % (y₁ * y₂ * z₂)) / (y₁ * y₂), (asymR'_get_div_mod (pos₂ b)).2.2.2.1⟩
  refine no_strictMono_fin_succ g fun b₁ b₂ hb ↦ ?_
  have hlt_val : (asymR' y₁ y₂ z₁ z₂).get (pos₂ b₂) < (asymR' y₁ y₂ z₁ z₂).get (pos₂ b₁) := by
    rw [hget₂, hget₂]; exact hu (Fin.rev_lt_rev.mpr hb)
  exact asymR'_inner_lt_of_div_gt (pos₂.strictMono hb)
    (lt_of_le_of_ne (Nat.div_le_div_right (Nat.sub_le_sub_right hlt_val.le 1)) (by
      rw [hget₂, hget₂]
      exact asymQ_biMonotone_rev_block_inj u pos₁ hu hget₁ (Fin.rev_lt_rev.mpr hb)))

/-- `asymQ y₁ y₂ z₁ z₂` avoids all seven asymmetric unavoidable repeat patterns at
`(k, x₁, x₂, y₁, y₂, z₁, z₂) = (1, 1, 1, y₁, y₂, z₁, z₂)`. -/
theorem asymQ_avoids_asymmetricRepeatPattern (y₁ y₂ z₁ z₂ : ℕ) :
    ¬ ContainsAsymmetricRepeatPattern 1 1 1 y₁ y₂ z₁ z₂ (asymQ y₁ y₂ z₁ z₂) := by
  rw [containsAsymmetricRepeatPattern_iff]
  rintro (h | h | h | h | h | h | h)
  · exact asymQ_avoids_const_three y₁ y₂ z₁ z₂ h
  · exact asymQ_avoids_doublePattern_one y₁ y₂ z₁ z₂ .id h
  · exact asymQ_avoids_doublePattern_one y₁ y₂ z₁ z₂ .rev h
  · exact asymQ_avoids_biMonotonePattern_id_id y₁ y₂ z₁ z₂ h
  · exact asymQ_avoids_biMonotonePattern_id_rev y₁ y₂ z₁ z₂ h
  · exact asymQ_avoids_biMonotonePattern_rev_id y₁ y₂ z₁ z₂ h
  · exact asymQ_avoids_biMonotonePattern_rev_rev y₁ y₂ z₁ z₂ h

/-- The Section 3 building block `symExtremalQ n` avoids `0³`, `0011`, `1100`, and
`(01⋯n)^{e₁}(01⋯n)^{e₂}` for all `e₁, e₂ : WordDir`. -/
theorem symExtremalQ_avoids (n : ℕ) :
    ¬ (symExtremalQ n).ContainsPattern (constPattern 3) ∧
      (∀ e : WordDir, ¬ (symExtremalQ n).ContainsPattern (doublePattern 1 e)) ∧
      (∀ e₁ e₂ : WordDir, ¬ (symExtremalQ n).ContainsPattern (biMonotonePattern n e₁ e₂)) := by
  refine ⟨asymQ_avoids_const_three n n n n, fun e ↦ asymQ_avoids_doublePattern_one n n n n e, ?_⟩
  intro e₁ e₂; cases e₁ <;> cases e₂
  · exact asymQ_avoids_biMonotonePattern_id_id n n n n
  · exact asymQ_avoids_biMonotonePattern_id_rev n n n n
  · exact asymQ_avoids_biMonotonePattern_rev_id n n n n
  · exact asymQ_avoids_biMonotonePattern_rev_rev n n n n

end AsymQAvoidance

end Papers.arxiv_2510_23573

end
