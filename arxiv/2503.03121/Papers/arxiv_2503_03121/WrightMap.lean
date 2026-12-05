module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunsoo Cho, Eunmi Kim, Ae Ja Yee, "The
   Littlewood decomposition via colored Frobenius partitions", arXiv:2503.03121,
   https://arxiv.org/abs/2503.03121, DOI: https://doi.org/10.1007/s11139-025-01186-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.Abacus
public import PaperLib.Combinatorics.Young.FrobeniusSymbol

import Mathlib.Tactic.Linarith
import TauCeti.Data.Fin.StrictAnti

/-!
# Wright's Map and Two-Rowed Arrays

This module formalizes Wright's combinatorial bijection for Jacobi's triple product identity
between two-rowed arrays of strictly decreasing nonnegative integers of arbitrary row lengths and
pairs `(w, μ)` of an integer charge (determining a signed staircase partition) and an ordinary
Young diagram, together with its shifted $\beta$-set / Maya set representation, weight
identities, corner count formula, and worked examples. All declarations live in
`namespace Papers.arxiv_2503_03121`.

## Main declarations

- `arrayCharge`, `wrightStaircase`:
  the imbalance `u - v` of a two-rowed array `(A, B)` and the associated staircase partition
  `wrightStaircase w` with `2 * (wrightStaircase w).card = w * (w + 1)`
  (`card_wrightStaircase_int`, `card_wrightStaircase_eq_div`).
- `wrightPartition`:
  Wright's explicit partition `μ` associated with a two-rowed array `(A, B)`, with exact row
  formulas `rowLen_wrightPartition_lt`, `intCast_rowLen_wrightPartition_lt`, and
  `rowLen_wrightPartition_ge`.
- `shiftedBetaSet_transpose`, `shiftedBetaSet_wrightPartition`,
  `mem_shiftedBetaSet_wrightPartition_iff`, `shiftedBetaSet_zero_eq_frobenius`,
  `wrightPartition_frobenius`, `wrightPartition_swap`, `wrightPartition_eq_bot_iff`:
  the shifted $\beta$-set / Maya set bridge identifying `(wrightPartition A B).shiftedBetaSet`
  at charge `arrayCharge A B` with
  `{z : ℤ | (0 < z ∧ (z - 1).toNat ∈ A) ∨ (z ≤ 0 ∧ (-z).toNat ∉ B)}`.
- `wrightTopOf`, `wrightBotOf`, `wrightEquiv`:
  explicit inverse maps `Finset ℕ × Finset ℕ ≃ ℤ × YoungDiagram`.
- `two_mul_card_wrightPartition_int`, `card_wrightPartition_int`,
  `card_wrightStaircase_add_card_wrightPartition`:
  exact weight formulas for Wright's bijection.
- `hookCount_one_wrightPartition`:
  characterization of cells of hook length `1` (corners) of `wrightPartition A B`.
- `wrightMap_fig2_1`, `wrightMap_fig2_2`:
  worked examples from the source paper.

## Source correspondence

Source file:
`Littlewood_decomposition_via_colored_Frobenius_partitions_re.tex`
(`arXiv:2503.03121`, Section 2.2 `\label{sec2.2}` and Section 3.1 size computation):
- `\label{sec2.2}` (Jacobi's triple product identity and Wright's map):
  `arrayCharge`, `wrightStaircase`, `card_wrightStaircase_int`, `card_wrightStaircase_eq_div`,
  `wrightStaircase_zero`, `wrightStaircase_neg_one`, `wrightPartition`,
  `rowLen_wrightPartition_lt`, `intCast_rowLen_wrightPartition_lt`, `rowLen_wrightPartition_ge`,
  `wrightTopOf`, `wrightBotOf`, `wrightEquiv`, `card_wrightStaircase_add_card_wrightPartition`.
- `\label{fig2.1}`: `wrightMap_fig2_1`.
- `\label{fig2.2}`: `wrightMap_fig2_2`.
- Section 3.1 weight formula: `two_mul_card_wrightPartition_int`, `card_wrightPartition_int`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2503_03121

/-! ### Two-rowed arrays, charge, and Wright's signed staircase -/

/-- The charge (row-count imbalance) `A.card - B.card` of a two-rowed array `(A, B)`. -/
def arrayCharge (A B : Finset ℕ) : ℤ :=
  (A.card : ℤ) - (B.card : ℤ)

/-- Definitional formula for `arrayCharge`. -/
theorem arrayCharge_def (A B : Finset ℕ) :
    arrayCharge A B = (A.card : ℤ) - (B.card : ℤ) := rfl

/-- The charge of the empty two-rowed array `(∅, ∅)` is `0`. -/
@[simp, grind =]
theorem arrayCharge_empty : arrayCharge ∅ ∅ = 0 := by
  simp [arrayCharge_def]

/-- Swapping the two rows of `(A, B)` negates `arrayCharge`. -/
theorem arrayCharge_swap (A B : Finset ℕ) :
    arrayCharge B A = -arrayCharge A B := by
  simp only [arrayCharge_def]
  omega

/-- The staircase diagram associated with an integer charge `w = u - v` under Wright's map:
`(w, w - 1, ..., 1)` when `0 ≤ w` and `(-w - 1, ..., 1)` when `w < 0`. -/
def wrightStaircase (w : ℤ) : YoungDiagram :=
  YoungDiagram.staircase (if 0 ≤ w then w.toNat else (-w).toNat - 1)

/-- Definitional formula for `wrightStaircase`. -/
theorem wrightStaircase_def (w : ℤ) :
    wrightStaircase w = YoungDiagram.staircase (if 0 ≤ w then w.toNat else (-w).toNat - 1) :=
  rfl

private theorem two_mul_card_staircase_int (k : ℕ) :
    2 * ((YoungDiagram.staircase k).card : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [YoungDiagram.card_staircase] at ih ⊢
    rw [Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
    push_cast
    linarith

/-- Twice the number of cells of `wrightStaircase w` equals `w * (w + 1)` over `ℤ`. -/
theorem card_wrightStaircase_int (w : ℤ) :
    2 * ((wrightStaircase w).card : ℤ) = w * (w + 1) := by
  rw [wrightStaircase_def]
  split_ifs with hw
  · rw [two_mul_card_staircase_int, Int.toNat_of_nonneg hw]
  · rw [two_mul_card_staircase_int]
    have hpos : 1 ≤ (-w).toNat := by omega
    have hcast : (((-w).toNat - 1 : ℕ) : ℤ) = -w - 1 := by omega
    rw [hcast]
    ring

/-- The number of cells of `wrightStaircase w` equals `w * (w + 1) / 2` over `ℤ`. -/
theorem card_wrightStaircase_eq_div (w : ℤ) :
    ((wrightStaircase w).card : ℤ) = w * (w + 1) / 2 := by
  have h := card_wrightStaircase_int w
  omega

/-- At charge `0`, `wrightStaircase` is the empty diagram `⊥`. -/
@[simp, grind =]
theorem wrightStaircase_zero : wrightStaircase 0 = ⊥ := by
  simp [wrightStaircase_def]

/-- At charge `-1`, `wrightStaircase` is the empty diagram `⊥`. -/
@[simp, grind =]
theorem wrightStaircase_neg_one : wrightStaircase (-1) = ⊥ := by
  simp [wrightStaircase_def]

/-! ### Explicit definition of Wright's map -/

/-- Antitonicity of the explicit row-length function defining `wrightPartition`. -/
theorem antitone_wrightPartition (A B : Finset ℕ) :
    Antitone (fun i : Fin (A.card + (YoungDiagram.ofBetaSet B).rowLen 0) ↦
      if hi : (i : ℕ) < A.card then
        YoungDiagram.betaDescElem A ⟨i, hi⟩ + (i : ℕ) + 1 + B.card - A.card
      else
        (YoungDiagram.ofBetaSet B).transpose.rowLen ((i : ℕ) - A.card)) := by
  intro i₁ i₂ hij
  have hi₁₂ : (i₁ : ℕ) ≤ (i₂ : ℕ) := Fin.le_def.mp hij
  dsimp only
  by_cases h₁ : (i₁ : ℕ) < A.card <;> by_cases h₂ : (i₂ : ℕ) < A.card
  · simp only [h₁, ↓reduceDIte, h₂]
    have hstep := (YoungDiagram.strictAnti_betaDescElem A).add_sub_le_nat
      (Fin.le_def.mpr hi₁₂ : (⟨i₁, h₁⟩ : Fin A.card) ≤ ⟨i₂, h₂⟩)
    have hle := YoungDiagram.le_betaDescElem A ⟨i₁, h₁⟩
    have hle₂ := YoungDiagram.le_betaDescElem A ⟨i₂, h₂⟩
    dsimp only at hstep hle hle₂
    omega
  · simp only [h₁, ↓reduceDIte, h₂]
    have hle := YoungDiagram.le_betaDescElem A ⟨i₁, h₁⟩
    have hcol : (YoungDiagram.ofBetaSet B).transpose.rowLen ((i₂ : ℕ) - A.card) ≤ B.card := by
      calc
        (YoungDiagram.ofBetaSet B).transpose.rowLen ((i₂ : ℕ) - A.card)
            ≤ (YoungDiagram.ofBetaSet B).transpose.rowLen 0 :=
          YoungDiagram.rowLen_anti _ 0 _ (Nat.zero_le _)
        _ = (YoungDiagram.ofBetaSet B).colLen 0 := YoungDiagram.rowLen_transpose _ 0
        _ ≤ B.card := YoungDiagram.colLen_zero_ofBetaSet_le B
    dsimp only at hle
    omega
  · omega
  · simp only [h₁, ↓reduceDIte, h₂]
    exact YoungDiagram.rowLen_anti _ _ _ (Nat.sub_le_sub_right hi₁₂ A.card)

/-- The ordinary partition (Young diagram) `μ` produced by Wright's map on a two-rowed array
`(A, B)`: its first `u = A.card` rows have lengths `a_i + (i + 1) + v - u`, and its remaining
rows are those of `(YoungDiagram.ofBetaSet B).transpose`. -/
def wrightPartition (A B : Finset ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun i : Fin (A.card + (YoungDiagram.ofBetaSet B).rowLen 0) ↦
      if hi : (i : ℕ) < A.card then
        YoungDiagram.betaDescElem A ⟨i, hi⟩ + (i : ℕ) + 1 + B.card - A.card
      else
        (YoungDiagram.ofBetaSet B).transpose.rowLen ((i : ℕ) - A.card))
    (antitone_wrightPartition A B)

/-- Definitional formula for `wrightPartition`. -/
theorem wrightPartition_def (A B : Finset ℕ) :
    wrightPartition A B =
      YoungDiagram.ofRowLensFin
        (fun i : Fin (A.card + (YoungDiagram.ofBetaSet B).rowLen 0) ↦
          if hi : (i : ℕ) < A.card then
            YoungDiagram.betaDescElem A ⟨i, hi⟩ + (i : ℕ) + 1 + B.card - A.card
          else
            (YoungDiagram.ofBetaSet B).transpose.rowLen ((i : ℕ) - A.card))
        (antitone_wrightPartition A B) := rfl

/-- For `i < A.card`, row `i` of `wrightPartition A B` has length
`betaDescElem A ⟨i, hi⟩ + i + 1 + B.card - A.card`. -/
@[simp]
theorem rowLen_wrightPartition_lt {A B : Finset ℕ} {i : ℕ} (hi : i < A.card) :
    (wrightPartition A B).rowLen i =
      YoungDiagram.betaDescElem A ⟨i, hi⟩ + i + 1 + B.card - A.card := by
  have hi' : i < A.card + (YoungDiagram.ofBetaSet B).rowLen 0 :=
    lt_of_lt_of_le hi (Nat.le_add_right _ _)
  rw [wrightPartition_def, YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi'⟩]
  exact dite_eq_left hi

/-- Integer-cast row-length formula for `wrightPartition A B` at `i < A.card`:
`((wrightPartition A B).rowLen i : ℤ) = betaDescElem A ⟨i, hi⟩ + (i + 1) - arrayCharge A B`. -/
theorem intCast_rowLen_wrightPartition_lt {A B : Finset ℕ} {i : ℕ} (hi : i < A.card) :
    ((wrightPartition A B).rowLen i : ℤ) =
      (YoungDiagram.betaDescElem A ⟨i, hi⟩ : ℤ) + (i + 1 : ℤ) - arrayCharge A B := by
  rw [rowLen_wrightPartition_lt hi, arrayCharge_def]
  have hle := YoungDiagram.le_betaDescElem A ⟨i, hi⟩
  dsimp only at hle
  omega

/-- For `A.card ≤ i`, row `i` of `wrightPartition A B` equals
`(YoungDiagram.ofBetaSet B).transpose.rowLen (i - A.card)`. -/
@[simp]
theorem rowLen_wrightPartition_ge {A B : Finset ℕ} {i : ℕ} (hi : A.card ≤ i) :
    (wrightPartition A B).rowLen i = (YoungDiagram.ofBetaSet B).transpose.rowLen (i - A.card) := by
  by_cases hi' : i < A.card + (YoungDiagram.ofBetaSet B).rowLen 0
  · rw [wrightPartition_def, YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi'⟩]
    exact dite_eq_right (not_lt.mpr hi)
  · have hle : A.card + (YoungDiagram.ofBetaSet B).rowLen 0 ≤ i := not_lt.mp hi'
    rw [wrightPartition_def, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hle]
    symm
    refine YoungDiagram.rowLen_eq_zero_of_colLen_le ?_
    rw [YoungDiagram.colLen_transpose]
    omega

/-! ### Shifted $\beta$-set / Maya set bridge and inverse maps -/

private theorem exists_colGap_of_notMem_range_intBetaNumber (μ : YoungDiagram) {y : ℤ}
    (hy : y ∉ Set.range μ.intBetaNumber) :
    ∃ k : ℕ, y = (k : ℤ) + 1 - (μ.colLen k : ℤ) := by
  classical
  have hex : ∃ i : ℕ, μ.intBetaNumber i ≤ y :=
    ⟨μ.colLen 0 + (-y).toNat, by
      rw [μ.intBetaNumber_eq_neg_of_colLen_le (Nat.le_add_right _ _)]
      omega⟩
  let i₀ := Nat.find hex
  have hi₀ : μ.intBetaNumber i₀ < y :=
    lt_of_le_of_ne (Nat.find_spec hex) fun h ↦ hy ⟨i₀, h⟩
  rw [YoungDiagram.intBetaNumber_apply] at hi₀
  let k := (y + (i₀ : ℤ) - 1).toNat
  have hk : (k : ℤ) = y + (i₀ : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
  have hcol_le : μ.colLen k ≤ i₀ :=
    not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr
      (by rw [YoungDiagram.mem_iff_lt_rowLen]; omega))
  have hi₀_le : i₀ ≤ μ.colLen k := by
    rcases Nat.eq_zero_or_pos i₀ with h0 | hpos
    · omega
    · have hprev : y < μ.intBetaNumber (i₀ - 1) :=
        lt_of_not_ge (Nat.find_min hex (by omega : i₀ - 1 < i₀))
      rw [YoungDiagram.intBetaNumber_apply] at hprev
      have hmem : (i₀ - 1, k) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      have hlt := YoungDiagram.mem_iff_lt_colLen.mp hmem
      omega
  have hcol : μ.colLen k = i₀ := le_antisymm hcol_le hi₀_le
  exact ⟨k, by omega⟩

/-- Transposition negates the shifted $\beta$-set charge and replaces the Maya set by its reflected
complement `z ↦ 1 - z`. -/
theorem shiftedBetaSet_transpose (μ : YoungDiagram) (w : ℤ) :
    μ.transpose.shiftedBetaSet (-w) = {z : ℤ | 1 - z ∉ μ.shiftedBetaSet w} := by
  ext z
  simp only [YoungDiagram.mem_shiftedBetaSet_iff, YoungDiagram.intBetaNumber_apply,
    YoungDiagram.rowLen_transpose, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk⟩ ⟨i, hi⟩
    have hne := μ.rowLen_add_colLen_ne_add_add_one i k
    omega
  · intro hnot
    have hy : 1 - z - w ∉ Set.range μ.intBetaNumber := by
      rintro ⟨i, hi⟩
      exact hnot ⟨i, by rw [YoungDiagram.intBetaNumber_apply] at hi; omega⟩
    obtain ⟨k, hk⟩ := exists_colGap_of_notMem_range_intBetaNumber μ hy
    exact ⟨k, by omega⟩

private theorem mem_iff_exists_betaDescElem {A : Finset ℕ} {a : ℕ} :
    a ∈ A ↔ ∃ i : Fin A.card, YoungDiagram.betaDescElem A i = a := by
  constructor
  · intro ha
    have himg : Finset.univ.image (YoungDiagram.betaDescElem A) = A := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · exact Finset.image_subset_iff.mpr fun i _ ↦ YoungDiagram.betaDescElem_mem A i
      · rw [Finset.card_image_of_injective _ (YoungDiagram.strictAnti_betaDescElem A).injective,
          Finset.card_fin]
    rw [← himg, Finset.mem_image] at ha
    obtain ⟨i, _, hi⟩ := ha
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact YoungDiagram.betaDescElem_mem A i

private theorem exists_colLen_sub_eq_iff (B : Finset ℕ) (b : ℕ) :
    (∃ k : ℕ, ((YoungDiagram.ofBetaSet B).colLen k : ℤ) - ((B.card : ℤ) + (k : ℤ)) =
        -(b : ℤ)) ↔ b ∉ B := by
  constructor
  · rintro ⟨k, hk⟩ hb
    obtain ⟨j, hj⟩ := mem_iff_exists_betaDescElem.mp hb
    have hrow := YoungDiagram.rowLen_ofBetaSet_lt B j.isLt
    have hle := YoungDiagram.le_betaDescElem B j
    have hcol := YoungDiagram.colLen_zero_ofBetaSet_le B
    have hcolk : (YoungDiagram.ofBetaSet B).colLen k ≤ (YoungDiagram.ofBetaSet B).colLen 0 :=
      (YoungDiagram.ofBetaSet B).colLen_anti 0 k k.zero_le
    have hne := (YoungDiagram.ofBetaSet B).rowLen_add_colLen_ne_add_add_one j k
    change (YoungDiagram.ofBetaSet B).rowLen j =
      YoungDiagram.betaDescElem B j - (B.card - 1 - (j : ℕ)) at hrow
    omega
  · intro hb
    have hy : (b : ℤ) - (B.card : ℤ) + 1 ∉ Set.range (YoungDiagram.ofBetaSet B).intBetaNumber := by
      rintro ⟨j, hj⟩
      by_cases hlt : j < B.card
      · have hrow := YoungDiagram.rowLen_ofBetaSet_lt B hlt
        have hle := YoungDiagram.le_betaDescElem B ⟨j, hlt⟩
        rw [YoungDiagram.intBetaNumber_apply] at hj
        dsimp only at hle
        change (YoungDiagram.ofBetaSet B).rowLen j =
          YoungDiagram.betaDescElem B ⟨j, hlt⟩ - (B.card - 1 - j) at hrow
        exact hb (by
          have : YoungDiagram.betaDescElem B ⟨j, hlt⟩ = b := by omega
          exact this ▸ YoungDiagram.betaDescElem_mem B ⟨j, hlt⟩)
      · have hcol : (YoungDiagram.ofBetaSet B).colLen 0 ≤ j :=
          (YoungDiagram.colLen_zero_ofBetaSet_le B).trans (not_lt.mp hlt)
        rw [(YoungDiagram.ofBetaSet B).intBetaNumber_eq_neg_of_colLen_le hcol] at hj
        omega
    obtain ⟨k, hk⟩ := exists_colGap_of_notMem_range_intBetaNumber (YoungDiagram.ofBetaSet B) hy
    exact ⟨k, by omega⟩

/-- **Shifted $\beta$-set characterization of Wright's map**: at charge `w = arrayCharge A B`,
the shifted $\beta$-set of `wrightPartition A B` encodes `A` on positive integers and the
complement of `B` on nonpositive integers. -/
theorem shiftedBetaSet_wrightPartition (A B : Finset ℕ) :
    (wrightPartition A B).shiftedBetaSet (arrayCharge A B) =
      {z : ℤ | (0 < z ∧ (z - 1).toNat ∈ A) ∨ (z ≤ 0 ∧ (-z).toNat ∉ B)} := by
  ext z
  rw [YoungDiagram.mem_shiftedBetaSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hlt : i < A.card
    · left
      rw [YoungDiagram.intBetaNumber_apply, intCast_rowLen_wrightPartition_lt hlt] at hi
      have hz : 0 < z := by omega
      refine ⟨hz, ?_⟩
      have heq : (z - 1).toNat = YoungDiagram.betaDescElem A ⟨i, hlt⟩ := by omega
      exact heq ▸ YoungDiagram.betaDescElem_mem A ⟨i, hlt⟩
    · right
      have hge : A.card ≤ i := not_lt.mp hlt
      rw [YoungDiagram.intBetaNumber_apply, rowLen_wrightPartition_ge hge,
        YoungDiagram.rowLen_transpose, arrayCharge_def] at hi
      have hcol : (YoungDiagram.ofBetaSet B).colLen (i - A.card) ≤ B.card :=
        ((YoungDiagram.ofBetaSet B).colLen_anti 0 _ (Nat.zero_le _)).trans
          (YoungDiagram.colLen_zero_ofBetaSet_le B)
      have hz : z ≤ 0 := by omega
      refine ⟨hz, ?_⟩
      refine (exists_colLen_sub_eq_iff B (-z).toNat).mp ⟨i - A.card, ?_⟩
      omega
  · rintro (⟨hz, ha⟩ | ⟨hz, hb⟩)
    · obtain ⟨j, hj⟩ := mem_iff_exists_betaDescElem.mp ha
      refine ⟨j.1, ?_⟩
      rw [YoungDiagram.intBetaNumber_apply, intCast_rowLen_wrightPartition_lt j.isLt, hj]
      omega
    · obtain ⟨k, hk⟩ := (exists_colLen_sub_eq_iff B (-z).toNat).mpr hb
      refine ⟨A.card + k, ?_⟩
      rw [YoungDiagram.intBetaNumber_apply, rowLen_wrightPartition_ge (Nat.le_add_right A.card k),
        Nat.add_sub_cancel_left, YoungDiagram.rowLen_transpose, arrayCharge_def]
      omega

/-- Membership characterization for `(wrightPartition A B).shiftedBetaSet (arrayCharge A B)`. -/
@[grind =]
theorem mem_shiftedBetaSet_wrightPartition_iff {A B : Finset ℕ} {z : ℤ} :
    z ∈ (wrightPartition A B).shiftedBetaSet (arrayCharge A B) ↔
      (0 < z ∧ (z - 1).toNat ∈ A) ∨ (z ≤ 0 ∧ (-z).toNat ∉ B) := by
  rw [shiftedBetaSet_wrightPartition, Set.mem_ofPred_eq]

/-- At charge `0`, the shifted $\beta$-set of any Young diagram `μ` encodes `μ.frobeniusTop` on
positive integers and the complement of `μ.frobeniusBot` on nonpositive integers. -/
theorem shiftedBetaSet_zero_eq_frobenius (μ : YoungDiagram) :
    μ.shiftedBetaSet 0 =
      {z : ℤ | (0 < z ∧ (z - 1).toNat ∈ μ.frobeniusTop) ∨
        (z ≤ 0 ∧ (-z).toNat ∉ μ.frobeniusBot)} := by
  have hpos : ∀ {ν : YoungDiagram} {a : ℕ},
      (a : ℤ) + 1 ∈ ν.shiftedBetaSet 0 ↔ a ∈ ν.frobeniusTop := by
    intro ν a
    rw [YoungDiagram.mem_shiftedBetaSet_iff, YoungDiagram.mem_frobeniusTop_iff]
    constructor
    · rintro ⟨i, hi⟩
      rw [YoungDiagram.intBetaNumber_apply, add_zero] at hi
      have hmem : (i, i) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      have hid : i < ν.durfee := YoungDiagram.lt_durfee_iff.mpr hmem
      refine ⟨i, hid, ?_⟩
      rw [YoungDiagram.frobeniusArm_eq_rowLen_sub]
      omega
    · rintro ⟨i, hi, ha⟩
      refine ⟨i, ?_⟩
      rw [YoungDiagram.intBetaNumber_apply, add_zero]
      have hmem := YoungDiagram.lt_durfee_iff.mp hi
      have hrow := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      rw [YoungDiagram.frobeniusArm_eq_rowLen_sub] at ha
      omega
  ext z
  change z ∈ μ.shiftedBetaSet 0 ↔
    (0 < z ∧ (z - 1).toNat ∈ μ.frobeniusTop) ∨ (z ≤ 0 ∧ (-z).toNat ∉ μ.frobeniusBot)
  rcases lt_or_ge 0 z with hz | hz
  · have hfalse : ¬ z ≤ 0 := not_le.mpr hz
    rw [or_iff_left (fun h ↦ hfalse h.1), and_iff_right hz]
    have heq : z = ((z - 1).toNat : ℤ) + 1 := by omega
    conv_lhs => rw [heq]
    exact hpos
  · have hfalse : ¬ 0 < z := not_lt.mpr hz
    rw [or_iff_right (fun h ↦ hfalse h.1), and_iff_right hz]
    have htr : z ∈ μ.shiftedBetaSet 0 ↔ 1 - z ∉ μ.transpose.shiftedBetaSet 0 := by
      have h := shiftedBetaSet_transpose μ.transpose 0
      rw [YoungDiagram.transpose_transpose, neg_zero] at h
      rw [h, Set.mem_ofPred_eq]
    have heq : 1 - z = ((-z).toNat : ℤ) + 1 := by omega
    rw [htr, heq, hpos, YoungDiagram.frobeniusTop_transpose]

/-- Applying Wright's map to the Frobenius symbol `(μ.frobeniusTop, μ.frobeniusBot)` recovers
`μ`. -/
@[simp, grind =]
theorem wrightPartition_frobenius (μ : YoungDiagram) :
    wrightPartition μ.frobeniusTop μ.frobeniusBot = μ := by
  have hchg : arrayCharge μ.frobeniusTop μ.frobeniusBot = 0 := by
    rw [arrayCharge_def, YoungDiagram.card_frobeniusTop, YoungDiagram.card_frobeniusBot, sub_self]
  have hβ : (wrightPartition μ.frobeniusTop μ.frobeniusBot).shiftedBetaSet 0 =
      μ.shiftedBetaSet 0 := by
    calc
      (wrightPartition μ.frobeniusTop μ.frobeniusBot).shiftedBetaSet 0
          = (wrightPartition μ.frobeniusTop μ.frobeniusBot).shiftedBetaSet
              (arrayCharge μ.frobeniusTop μ.frobeniusBot) := by rw [hchg]
      _ = {z : ℤ | (0 < z ∧ (z - 1).toNat ∈ μ.frobeniusTop) ∨
            (z ≤ 0 ∧ (-z).toNat ∉ μ.frobeniusBot)} := shiftedBetaSet_wrightPartition _ _
      _ = μ.shiftedBetaSet 0 := (shiftedBetaSet_zero_eq_frobenius μ).symm
  exact (YoungDiagram.shiftedBetaSet_inj.mp hβ).2

/-- On the empty two-rowed array `(∅, ∅)`, `wrightPartition` equals `⊥`. -/
@[simp, grind =]
theorem wrightPartition_empty : wrightPartition ∅ ∅ = ⊥ := by
  simpa using wrightPartition_frobenius (⊥ : YoungDiagram)

/-- Swapping `A` and `B` transposes `wrightPartition`. -/
theorem wrightPartition_swap (A B : Finset ℕ) :
    wrightPartition B A = (wrightPartition A B).transpose := by
  have hβ : (wrightPartition B A).shiftedBetaSet (arrayCharge B A) =
      (wrightPartition A B).transpose.shiftedBetaSet (-arrayCharge A B) := by
    rw [shiftedBetaSet_transpose, shiftedBetaSet_wrightPartition]
    ext z
    simp only [Set.mem_ofPred_eq, mem_shiftedBetaSet_wrightPartition_iff, not_or, not_and,
      not_not]
    constructor
    · rintro (⟨hz, hb⟩ | ⟨hz, ha⟩)
      · refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
        rwa [show (- (1 - z)).toNat = (z - 1).toNat by omega]
      · refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
        rwa [show ((1 - z) - 1).toNat = (-z).toNat by omega]
    · rintro ⟨h₁, h₂⟩
      rcases lt_or_ge 0 z with hz | hz
      · left
        refine ⟨hz, ?_⟩
        have hb := h₂ (by omega)
        rwa [show (- (1 - z)).toNat = (z - 1).toNat by omega] at hb
      · right
        refine ⟨hz, ?_⟩
        intro ha
        have ha' : ((1 - z) - 1).toNat ∈ A := by
          rwa [show ((1 - z) - 1).toNat = (-z).toNat by omega]
        exact h₁ (by omega) ha'
  rw [← arrayCharge_swap A B] at hβ
  exact (YoungDiagram.shiftedBetaSet_inj.mp hβ).2

/-- Characterization of when `wrightPartition A B` is the empty diagram `⊥`. -/
theorem wrightPartition_eq_bot_iff (A B : Finset ℕ) :
    wrightPartition A B = ⊥ ↔
      if 0 ≤ arrayCharge A B then A = Finset.range (arrayCharge A B).toNat ∧ B = ∅
      else A = ∅ ∧ B = Finset.range (-arrayCharge A B).toNat := by
  set w := arrayCharge A B
  have hβ : wrightPartition A B = ⊥ ↔
      (wrightPartition A B).shiftedBetaSet w = (⊥ : YoungDiagram).shiftedBetaSet w :=
    ⟨fun h ↦ h ▸ rfl, fun h ↦ (YoungDiagram.shiftedBetaSet_inj.mp h).2⟩
  rw [hβ, shiftedBetaSet_wrightPartition, YoungDiagram.shiftedBetaSet_bot]
  simp only [Set.ext_iff, Set.mem_ofPred_eq]
  split_ifs with hw
  · constructor
    · intro h
      refine ⟨Finset.ext fun a ↦ ?_, Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ ?_⟩
      · have ha := h ((a : ℤ) + 1)
        have h1 : 0 < (a : ℤ) + 1 := by omega
        have h2 : ¬ ((a : ℤ) + 1 ≤ 0) := by omega
        simp only [h1, true_and, h2, false_and, or_false] at ha
        rw [show (((a : ℤ) + 1 - 1).toNat) = a by omega] at ha
        rw [ha, Finset.mem_range]
        exact ⟨fun hlt ↦ by omega, fun hlt ↦ by omega⟩
      · have hb' := (h (-(b : ℤ))).mpr (by omega)
        have h1 : ¬ (0 < -(b : ℤ)) := by omega
        have h2 : -(b : ℤ) ≤ 0 := by omega
        simp only [h1, false_and, h2, true_and, false_or] at hb'
        rw [show (-(-(b : ℤ))).toNat = b by omega] at hb'
        exact hb' hb
    · rintro ⟨hA, hB⟩ z
      rw [hA, hB]
      simp only [Finset.mem_range, Finset.notMem_empty, not_false_eq_true, and_true]
      omega
  · constructor
    · intro h
      refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_, Finset.ext fun b ↦ ?_⟩
      · have ha' := (h ((a : ℤ) + 1)).mp (Or.inl ⟨by omega, by simpa using ha⟩)
        omega
      · have hb := h (-(b : ℤ))
        have h1 : ¬ (0 < -(b : ℤ)) := by omega
        have h2 : -(b : ℤ) ≤ 0 := by omega
        simp only [h1, false_and, h2, true_and, false_or] at hb
        rw [show (-(-(b : ℤ))).toNat = b by omega] at hb
        rw [Finset.mem_range]
        exact ⟨fun hmem ↦ by
          by_contra hge
          exact hb.mpr (by omega) hmem, fun hlt ↦ by
          by_contra hnot
          have := hb.mp hnot
          omega⟩
    · rintro ⟨hA, hB⟩ z
      rw [hA, hB]
      simp only [Finset.notMem_empty, and_false, false_or, Finset.mem_range]
      omega

/-- The top row `A` recovered from an integer charge `w` and Young diagram `μ` under the inverse
of Wright's map: `{a : ℕ | (a : ℤ) + 1 ∈ μ.shiftedBetaSet w}`. -/
def wrightTopOf (w : ℤ) (μ : YoungDiagram) : Finset ℕ :=
  ((Finset.range (max (μ.colLen 0) w.toNat)).filter fun i ↦ 0 < μ.intBetaNumber i + w).image
    fun i ↦ (μ.intBetaNumber i + w - 1).toNat

/-- Definitional formula for `wrightTopOf`. -/
theorem wrightTopOf_def (w : ℤ) (μ : YoungDiagram) :
    wrightTopOf w μ =
      ((Finset.range (max (μ.colLen 0) w.toNat)).filter fun i ↦ 0 < μ.intBetaNumber i + w).image
        fun i ↦ (μ.intBetaNumber i + w - 1).toNat := rfl

/-- Membership characterization for `wrightTopOf`: `a ∈ wrightTopOf w μ` if and
only if `(a : ℤ) + 1 ∈ μ.shiftedBetaSet w`. -/
@[simp, grind =]
theorem mem_wrightTopOf_iff {w : ℤ} {μ : YoungDiagram} {a : ℕ} :
    a ∈ wrightTopOf w μ ↔ (a : ℤ) + 1 ∈ μ.shiftedBetaSet w := by
  rw [wrightTopOf_def, Finset.mem_image, YoungDiagram.mem_shiftedBetaSet_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    exact ⟨i, by omega⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by omega⟩, by omega⟩
    by_cases hlt : i < μ.colLen 0
    · exact lt_of_lt_of_le hlt (le_max_left _ _)
    · have hcol : μ.colLen 0 ≤ i := not_lt.mp hlt
      rw [μ.intBetaNumber_eq_neg_of_colLen_le hcol] at hi
      exact lt_of_lt_of_le (by omega : i < w.toNat) (le_max_right _ _)

/-- The bottom row `B` recovered from an integer charge `w` and Young diagram `μ` under the
inverse of Wright's map: `{b : ℕ | -(b : ℤ) ∉ μ.shiftedBetaSet w}`. -/
def wrightBotOf (w : ℤ) (μ : YoungDiagram) : Finset ℕ :=
  wrightTopOf (-w) μ.transpose

/-- Definitional formula for `wrightBotOf`. -/
theorem wrightBotOf_def (w : ℤ) (μ : YoungDiagram) :
    wrightBotOf w μ = wrightTopOf (-w) μ.transpose := rfl

/-- Membership characterization for `wrightBotOf`: `b ∈ wrightBotOf w μ` if and
only if `-(b : ℤ) ∉ μ.shiftedBetaSet w`. -/
@[simp, grind =]
theorem mem_wrightBotOf_iff {w : ℤ} {μ : YoungDiagram} {b : ℕ} :
    b ∈ wrightBotOf w μ ↔ -(b : ℤ) ∉ μ.shiftedBetaSet w := by
  rw [wrightBotOf_def, mem_wrightTopOf_iff, shiftedBetaSet_transpose, Set.mem_ofPred_eq]
  rw [show 1 - ((b : ℤ) + 1) = -(b : ℤ) by ring]

/-- Recovering the top row from `(arrayCharge A B, wrightPartition A B)` gives `A`. -/
@[simp, grind =]
theorem wrightTopOf_wrightPartition (A B : Finset ℕ) :
    wrightTopOf (arrayCharge A B) (wrightPartition A B) = A := by
  ext a
  rw [mem_wrightTopOf_iff, mem_shiftedBetaSet_wrightPartition_iff]
  constructor
  · rintro (⟨_, ha⟩ | ⟨h, _⟩)
    · rwa [show ((a : ℤ) + 1 - 1).toNat = a by omega] at ha
    · omega
  · intro ha
    left
    exact ⟨by omega, by rwa [show ((a : ℤ) + 1 - 1).toNat = a by omega]⟩

/-- Recovering the bottom row from `(arrayCharge A B, wrightPartition A B)` gives `B`. -/
@[simp, grind =]
theorem wrightBotOf_wrightPartition (A B : Finset ℕ) :
    wrightBotOf (arrayCharge A B) (wrightPartition A B) = B := by
  ext b
  rw [mem_wrightBotOf_iff, mem_shiftedBetaSet_wrightPartition_iff]
  push Not
  constructor
  · rintro ⟨_, h⟩
    have hb := h (by omega)
    rwa [show (-(-(b : ℤ))).toNat = b by omega] at hb
  · intro hb
    exact ⟨fun h ↦ by omega, fun _ ↦ by rwa [show (-(-(b : ℤ))).toNat = b by omega]⟩

private theorem shiftedBetaSet_wrightPartition_wrightTopOf_wrightBotOf (w : ℤ) (μ : YoungDiagram) :
    (wrightPartition (wrightTopOf w μ) (wrightBotOf w μ)).shiftedBetaSet
        (arrayCharge (wrightTopOf w μ) (wrightBotOf w μ)) =
      μ.shiftedBetaSet w := by
  ext z
  rw [mem_shiftedBetaSet_wrightPartition_iff]
  constructor
  · rintro (⟨hz, ha⟩ | ⟨hz, hb⟩)
    · rw [mem_wrightTopOf_iff] at ha
      rwa [show (((z - 1).toNat : ℤ) + 1) = z by omega] at ha
    · rw [mem_wrightBotOf_iff, not_not] at hb
      rwa [show -((-z).toNat : ℤ) = z by omega] at hb
  · intro hz
    rcases lt_or_ge 0 z with hpos | hnonpos
    · left
      refine ⟨hpos, mem_wrightTopOf_iff.mpr ?_⟩
      rwa [show (((z - 1).toNat : ℤ) + 1) = z by omega]
    · right
      refine ⟨hnonpos, fun hb ↦ ?_⟩
      rw [mem_wrightBotOf_iff] at hb
      exact hb (by rwa [show -((-z).toNat : ℤ) = z by omega])

/-- The charge of `(wrightTopOf w μ, wrightBotOf w μ)` equals `w`. -/
@[simp, grind =]
theorem arrayCharge_wrightTopOf_wrightBotOf (w : ℤ) (μ : YoungDiagram) :
    arrayCharge (wrightTopOf w μ) (wrightBotOf w μ) = w :=
  (YoungDiagram.shiftedBetaSet_inj.mp
    (shiftedBetaSet_wrightPartition_wrightTopOf_wrightBotOf w μ)).1

/-- Applying `wrightPartition` to `(wrightTopOf w μ, wrightBotOf w μ)` recovers `μ`. -/
@[simp, grind =]
theorem wrightPartition_wrightTopOf_wrightBotOf (w : ℤ) (μ : YoungDiagram) :
    wrightPartition (wrightTopOf w μ) (wrightBotOf w μ) = μ :=
  (YoungDiagram.shiftedBetaSet_inj.mp
    (shiftedBetaSet_wrightPartition_wrightTopOf_wrightBotOf w μ)).2

/-- **Wright's bijection** between two-rowed arrays `(A, B) : Finset ℕ × Finset ℕ` and pairs
`(w, μ) : ℤ × YoungDiagram`. -/
def wrightEquiv : Finset ℕ × Finset ℕ ≃ ℤ × YoungDiagram where
  toFun p := (arrayCharge p.1 p.2, wrightPartition p.1 p.2)
  invFun q := (wrightTopOf q.1 q.2, wrightBotOf q.1 q.2)
  left_inv p := Prod.ext (wrightTopOf_wrightPartition p.1 p.2) (wrightBotOf_wrightPartition p.1 p.2)
  right_inv q :=
    Prod.ext (arrayCharge_wrightTopOf_wrightBotOf q.1 q.2)
      (wrightPartition_wrightTopOf_wrightBotOf q.1 q.2)

/-- Forward evaluation of `wrightEquiv`. -/
@[simp, grind =]
theorem wrightEquiv_apply (p : Finset ℕ × Finset ℕ) :
    wrightEquiv p = (arrayCharge p.1 p.2, wrightPartition p.1 p.2) := rfl

/-- Inverse evaluation of `wrightEquiv`. -/
@[simp, grind =]
theorem wrightEquiv_symm_apply (q : ℤ × YoungDiagram) :
    wrightEquiv.symm q = (wrightTopOf q.1 q.2, wrightBotOf q.1 q.2) := rfl

/-! ### Weight identities -/

private theorem sum_betaDescElem (A : Finset ℕ) :
    ∑ i : Fin A.card, YoungDiagram.betaDescElem A i = ∑ a ∈ A, a := by
  have himg : Finset.univ.image (YoungDiagram.betaDescElem A) = A := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · exact Finset.image_subset_iff.mpr fun i _ ↦ YoungDiagram.betaDescElem_mem A i
    · rw [Finset.card_image_of_injective _ (YoungDiagram.strictAnti_betaDescElem A).injective,
        Finset.card_fin]
  have hsum : ∑ a ∈ Finset.univ.image (YoungDiagram.betaDescElem A), a =
      ∑ i : Fin A.card, YoungDiagram.betaDescElem A i :=
    Finset.sum_image fun i _ j _ hij ↦ (YoungDiagram.strictAnti_betaDescElem A).injective hij
  rw [himg] at hsum
  exact hsum.symm

private theorem two_mul_sum_range_sub_one_sub (n : ℕ) :
    2 * ((∑ i ∈ Finset.range n, (n - 1 - i) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcongr : ∑ k ∈ Finset.range n, (n - (k + 1)) = ∑ k ∈ Finset.range n, (n - 1 - k) :=
      Finset.sum_congr rfl fun k _ ↦ by omega
    rw [Finset.sum_range_succ', Nat.add_sub_cancel, Nat.sub_zero, hcongr, Nat.cast_add,
      Nat.cast_succ]
    ring_nf at ih ⊢
    linarith

private theorem two_mul_card_ofBetaSet_int (B : Finset ℕ) :
    2 * ((YoungDiagram.ofBetaSet B).card : ℤ) =
      2 * (∑ b ∈ B, (b : ℤ)) - (B.card : ℤ) * ((B.card : ℤ) - 1) := by
  rw [YoungDiagram.ofBetaSet_def, YoungDiagram.card_ofRowLensFin]
  have hcast : ((∑ r : Fin B.card,
        (YoungDiagram.betaDescElem B r - (B.card - 1 - (r : ℕ))) : ℕ) : ℤ) =
      ∑ r : Fin B.card, ((YoungDiagram.betaDescElem B r : ℤ) -
        ((B.card - 1 - (r : ℕ) : ℕ) : ℤ)) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact Nat.cast_sub (YoungDiagram.le_betaDescElem B r)
  have hcastB : ((∑ b ∈ B, b : ℕ) : ℤ) = ∑ b ∈ B, (b : ℤ) := Nat.cast_sum B _
  have hsum_shift : (∑ r : Fin B.card, ((B.card - 1 - (r : ℕ) : ℕ) : ℤ)) =
      ((∑ i ∈ Finset.range B.card, (B.card - 1 - i) : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun r ↦ B.card - 1 - r) B.card]
  rw [hcast, Finset.sum_sub_distrib, ← Nat.cast_sum, sum_betaDescElem, hcastB, hsum_shift]
  have hst := two_mul_sum_range_sub_one_sub B.card
  omega

/-- Doubled integer cell count of `wrightPartition A B`:
`2 * (wrightPartition A B).card = 2 * ∑ a ∈ A, a + 2 * ∑ b ∈ B, b + 2 * B.card - w * (w - 1)`
where `w = arrayCharge A B`. -/
theorem two_mul_card_wrightPartition_int (A B : Finset ℕ) :
    2 * ((wrightPartition A B).card : ℤ) =
      2 * (∑ a ∈ A, (a : ℤ)) + 2 * (∑ b ∈ B, (b : ℤ)) + 2 * (B.card : ℤ) -
        arrayCharge A B * (arrayCharge A B - 1) := by
  have hcol : (wrightPartition A B).colLen 0 ≤ A.card + (YoungDiagram.ofBetaSet B).rowLen 0 := by
    rw [wrightPartition_def]
    exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  rw [YoungDiagram.card_eq_sum_range_rowLen _ hcol, Finset.sum_range_add]
  have htop : 2 * ((∑ i ∈ Finset.range A.card, (wrightPartition A B).rowLen i : ℕ) : ℤ) =
      2 * (∑ a ∈ A, (a : ℤ)) + (A.card : ℤ) * ((A.card : ℤ) + 1) -
        2 * (A.card : ℤ) * arrayCharge A B := by
    have hsum : ∑ i ∈ Finset.range A.card, ((wrightPartition A B).rowLen i : ℤ) =
        ∑ i : Fin A.card, ((YoungDiagram.betaDescElem A i : ℤ) + ((i : ℕ) + 1 : ℤ) -
          arrayCharge A B) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ ((wrightPartition A B).rowLen i : ℤ)) A.card]
      exact Finset.sum_congr rfl fun i _ ↦ intCast_rowLen_wrightPartition_lt i.isLt
    have hcastA : ((∑ a ∈ A, a : ℕ) : ℤ) = ∑ a ∈ A, (a : ℤ) := Nat.cast_sum A _
    have hcast_id : (∑ i ∈ Finset.range A.card, (i : ℤ)) =
        ((∑ i ∈ Finset.range A.card, i : ℕ) : ℤ) := (Nat.cast_sum (Finset.range A.card) _).symm
    rw [Nat.cast_sum, hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Nat.cast_sum, sum_betaDescElem, hcastA,
      Fin.sum_univ_eq_sum_range (fun i ↦ ((i : ℤ) + 1)) A.card, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hcast_id]
    have hst : 2 * ((∑ x ∈ Finset.range A.card, x : ℕ) : ℤ) =
        (A.card : ℤ) * ((A.card : ℤ) - 1) := by
      rw [← Finset.sum_range_reflect (fun i ↦ i) A.card]
      exact two_mul_sum_range_sub_one_sub A.card
    linarith
  have hbot : ∑ i ∈ Finset.range ((YoungDiagram.ofBetaSet B).rowLen 0),
        (wrightPartition A B).rowLen (A.card + i) = (YoungDiagram.ofBetaSet B).card := by
    have hcongr : ∑ i ∈ Finset.range ((YoungDiagram.ofBetaSet B).rowLen 0),
          (wrightPartition A B).rowLen (A.card + i) =
        ∑ i ∈ Finset.range ((YoungDiagram.ofBetaSet B).transpose.colLen 0),
          (YoungDiagram.ofBetaSet B).transpose.rowLen i := by
      rw [YoungDiagram.colLen_transpose]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [rowLen_wrightPartition_ge (Nat.le_add_right A.card i), Nat.add_sub_cancel_left]
    rw [hcongr, ← YoungDiagram.card_eq_sum_range_rowLen _ le_rfl, YoungDiagram.card_transpose]
  have hbot2 := two_mul_card_ofBetaSet_int B
  have hcast : ((∑ i ∈ Finset.range A.card, (wrightPartition A B).rowLen i +
        ∑ i ∈ Finset.range ((YoungDiagram.ofBetaSet B).rowLen 0),
          (wrightPartition A B).rowLen (A.card + i) : ℕ) : ℤ) =
      ((∑ i ∈ Finset.range A.card, (wrightPartition A B).rowLen i : ℕ) : ℤ) +
        ((YoungDiagram.ofBetaSet B).card : ℤ) := by
    rw [hbot, Nat.cast_add]
  rw [hcast, mul_add, htop, hbot2, arrayCharge_def]
  ring

/-- Integer cell count of `wrightPartition A B`:
`(wrightPartition A B).card = ∑ a ∈ A, a + ∑ b ∈ B, b + B.card - w * (w - 1) / 2`
where `w = arrayCharge A B`. -/
theorem card_wrightPartition_int (A B : Finset ℕ) :
    ((wrightPartition A B).card : ℤ) =
      (∑ a ∈ A, (a : ℤ)) + (∑ b ∈ B, (b : ℤ)) + (B.card : ℤ) -
        arrayCharge A B * (arrayCharge A B - 1) / 2 := by
  have h := two_mul_card_wrightPartition_int A B
  omega

/-- **Wright's weight-preservation identity**:
`(wrightStaircase (arrayCharge A B)).card + (wrightPartition A B).card` equals
`A.card + ∑ a ∈ A, a + ∑ b ∈ B, b`. -/
theorem card_wrightStaircase_add_card_wrightPartition (A B : Finset ℕ) :
    (wrightStaircase (arrayCharge A B)).card + (wrightPartition A B).card =
      A.card + (∑ a ∈ A, a) + ∑ b ∈ B, b := by
  have h1 := card_wrightStaircase_int (arrayCharge A B)
  have h2 := two_mul_card_wrightPartition_int A B
  have hchg : arrayCharge A B = (A.card : ℤ) - (B.card : ℤ) := arrayCharge_def A B
  have hint :
      2 * (((wrightStaircase (arrayCharge A B)).card + (wrightPartition A B).card : ℕ) : ℤ) =
        2 * ((A.card + (∑ a ∈ A, a) + ∑ b ∈ B, b : ℕ) : ℤ) := by
    push_cast
    linarith
  omega

/-! ### Hook-length-1 / corner characterization -/

private noncomputable def wrightGapFinset (μ : YoungDiagram) (w : ℤ) : Finset ℤ := by
  classical
  exact (Abacus.mayaCutoffFinset (μ.shiftedBetaSet w)
    (w - (μ.colLen 0 : ℤ)) ((μ.rowLen 0 : ℤ) + w)).filter fun x ↦ x - 1 ∉ μ.shiftedBetaSet w

private theorem mem_wrightGapFinset_iff {μ : YoungDiagram} {w x : ℤ} :
    x ∈ wrightGapFinset μ w ↔ x ∈ μ.shiftedBetaSet w ∧ x - 1 ∉ μ.shiftedBetaSet w := by
  classical
  rw [wrightGapFinset, Finset.mem_filter, Abacus.mem_mayaCutoffFinset]
  constructor
  · rintro ⟨⟨_, hx⟩, hnot⟩
    exact ⟨hx, hnot⟩
  · rintro ⟨hx, hnot⟩
    refine ⟨⟨?_, hx⟩, hnot⟩
    rw [YoungDiagram.mem_shiftedBetaSet_iff] at hx
    obtain ⟨i, rfl⟩ := hx
    have hi : i < μ.colLen 0 := by
      by_contra hge
      have hcol : μ.colLen 0 ≤ i := not_lt.mp hge
      apply hnot
      rw [YoungDiagram.mem_shiftedBetaSet_iff]
      refine ⟨i + 1, ?_⟩
      rw [μ.intBetaNumber_eq_neg_of_colLen_le hcol,
        μ.intBetaNumber_eq_neg_of_colLen_le (hcol.trans (Nat.le_succ i))]
      push_cast
      ring
    have hrow1 : 1 ≤ μ.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
    have hrow0 : μ.rowLen i ≤ μ.rowLen 0 := μ.rowLen_anti 0 i i.zero_le
    rw [YoungDiagram.intBetaNumber_apply]
    omega

private theorem hookCount_one_eq_card_wrightGapFinset (μ : YoungDiagram) (w : ℤ) :
    μ.hookCount 1 = (wrightGapFinset μ w).card := by
  rw [YoungDiagram.hookCount_eq_card_betaSet_filter]
  refine Finset.card_bij (fun h _ ↦ (h : ℤ) - (μ.colLen 0 : ℤ) + 1 + w) ?_ ?_ ?_
  · intro h hh
    rw [Finset.mem_filter, YoungDiagram.mem_betaSet_iff] at hh
    obtain ⟨⟨i, hi, rfl⟩, h1, hnot⟩ := hh
    rw [mem_wrightGapFinset_iff]
    have hx : ((μ.firstColHook i : ℕ) : ℤ) - (μ.colLen 0 : ℤ) + 1 + w =
        μ.intBetaNumber i + w := by
      rw [YoungDiagram.firstColHook_eq_rowLen_add hi, YoungDiagram.intBetaNumber_apply]
      omega
    rw [hx]
    refine ⟨YoungDiagram.mem_shiftedBetaSet_iff.mpr ⟨i, rfl⟩, ?_⟩
    intro hmem
    rw [YoungDiagram.mem_shiftedBetaSet_iff] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hk_lt : k < μ.colLen 0 := by
      by_contra hge
      rw [μ.intBetaNumber_eq_neg_of_colLen_le (not_lt.mp hge)] at hk
      omega
    apply hnot
    rw [YoungDiagram.mem_betaSet_iff]
    refine ⟨k, hk_lt, ?_⟩
    rw [YoungDiagram.firstColHook_eq_rowLen_add hk_lt]
    rw [YoungDiagram.intBetaNumber_apply] at hk
    omega
  · intro h₁ _ h₂ _ heq
    omega
  · intro x hx
    rw [mem_wrightGapFinset_iff, YoungDiagram.mem_shiftedBetaSet_iff] at hx
    obtain ⟨⟨i, rfl⟩, hnot⟩ := hx
    have hi : i < μ.colLen 0 := by
      by_contra hge
      have hcol : μ.colLen 0 ≤ i := not_lt.mp hge
      apply hnot
      rw [YoungDiagram.mem_shiftedBetaSet_iff]
      refine ⟨i + 1, ?_⟩
      rw [μ.intBetaNumber_eq_neg_of_colLen_le hcol,
        μ.intBetaNumber_eq_neg_of_colLen_le (hcol.trans (Nat.le_succ i))]
      push_cast
      ring
    have hri : 1 ≤ μ.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
    refine ⟨μ.firstColHook i, Finset.mem_filter.mpr ⟨YoungDiagram.firstColHook_mem_betaSet hi,
      μ.firstColHook_pos i, ?_⟩, ?_⟩
    · intro hmem
      rw [YoungDiagram.mem_betaSet_iff] at hmem
      obtain ⟨k, hk, heq⟩ := hmem
      apply hnot
      rw [YoungDiagram.mem_shiftedBetaSet_iff]
      refine ⟨k, ?_⟩
      rw [YoungDiagram.firstColHook_eq_rowLen_add hi,
        YoungDiagram.firstColHook_eq_rowLen_add hk] at heq
      rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.intBetaNumber_apply]
      omega
    · rw [YoungDiagram.firstColHook_eq_rowLen_add hi, YoungDiagram.intBetaNumber_apply]
      omega

/-- **Corner / hook-length-1 formula for Wright's map**: the number of cells of hook length `1` in
`wrightPartition A B` equals `(if 0 ∈ A ∧ 0 ∈ B then 1 else 0)` plus the counts of positive
elements `a ∈ A` with `a - 1 ∉ A` and positive elements `b ∈ B` with `b - 1 ∉ B`. -/
theorem hookCount_one_wrightPartition (A B : Finset ℕ) :
    (wrightPartition A B).hookCount 1 =
      (if 0 ∈ A ∧ 0 ∈ B then 1 else 0) +
        (A.filter fun a ↦ 0 < a ∧ a - 1 ∉ A).card +
        (B.filter fun b ↦ 0 < b ∧ b - 1 ∉ B).card := by
  classical
  set G := wrightGapFinset (wrightPartition A B) (arrayCharge A B)
  rw [hookCount_one_eq_card_wrightGapFinset (wrightPartition A B) (arrayCharge A B)]
  have hsplit1 : G.card = (G.filter (· = 1)).card + (G.filter (· ≠ 1)).card :=
    (Finset.card_filter_add_card_filter_not (s := G) (· = 1)).symm
  have hsplit2 : (G.filter (· ≠ 1)).card =
      ((G.filter (· ≠ 1)).filter (2 ≤ ·)).card +
        ((G.filter (· ≠ 1)).filter (· ≤ 0)).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := G.filter (· ≠ 1)) (2 ≤ ·)]
    congr 2
    ext x
    simp only [Finset.mem_filter, and_assoc]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have hpart1 : (G.filter (· = 1)).card = if 0 ∈ A ∧ 0 ∈ B then 1 else 0 := by
    split_ifs with h0
    · rw [Finset.card_eq_one]
      refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun x hx ↦ ?_⟩⟩
      · rw [Finset.mem_filter]
        refine ⟨mem_wrightGapFinset_iff.mpr ⟨?_, ?_⟩, rfl⟩
        · exact mem_shiftedBetaSet_wrightPartition_iff.mpr (Or.inl ⟨by omega, by simpa using h0.1⟩)
        · rw [mem_shiftedBetaSet_wrightPartition_iff]
          rintro (⟨hlt, _⟩ | ⟨_, hb⟩)
          · omega
          · exact hb (by simpa using h0.2)
      · exact (Finset.mem_filter.mp hx).2
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx heq
      subst heq
      rw [mem_wrightGapFinset_iff, mem_shiftedBetaSet_wrightPartition_iff,
        mem_shiftedBetaSet_wrightPartition_iff] at hx
      rcases hx with ⟨(⟨_, ha⟩ | ⟨hle, _⟩), hnot⟩
      · have h0A : 0 ∈ A := by simpa using ha
        have h0B : 0 ∈ B := by
          by_contra hb
          exact hnot (Or.inr ⟨by omega, by simpa using hb⟩)
        exact h0 ⟨h0A, h0B⟩
      · omega
  have hpart2 : ((G.filter (· ≠ 1)).filter (2 ≤ ·)).card =
      (A.filter fun a ↦ 0 < a ∧ a - 1 ∉ A).card := by
    refine Finset.card_bij (fun x _ ↦ (x - 1).toNat) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_filter, mem_wrightGapFinset_iff,
        mem_shiftedBetaSet_wrightPartition_iff, mem_shiftedBetaSet_wrightPartition_iff] at hx
      rcases hx with ⟨⟨⟨hx_mem, hx_not⟩, _⟩, hx2⟩
      rcases hx_mem with ⟨_, ha⟩ | ⟨hle, _⟩
      · refine Finset.mem_filter.mpr ⟨ha, by omega, fun ha' ↦ hx_not ?_⟩
        refine Or.inl ⟨by omega, ?_⟩
        rwa [show ((x - 1 - 1).toNat) = (x - 1).toNat - 1 by omega]
      · omega
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_filter] at hx₁ hx₂
      omega
    · intro a ha
      rw [Finset.mem_filter] at ha
      refine ⟨(a : ℤ) + 1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, by omega⟩, by omega⟩,
        by omega⟩
      rw [mem_wrightGapFinset_iff, mem_shiftedBetaSet_wrightPartition_iff,
        mem_shiftedBetaSet_wrightPartition_iff]
      refine ⟨Or.inl ⟨by omega, by simpa using ha.1⟩, ?_⟩
      rintro (⟨_, ha'⟩ | ⟨hle, _⟩)
      · exact ha.2.2 (by rwa [show (((a : ℤ) + 1 - 1 - 1).toNat) = a - 1 by omega] at ha')
      · omega
  have hpart3 : ((G.filter (· ≠ 1)).filter (· ≤ 0)).card =
      (B.filter fun b ↦ 0 < b ∧ b - 1 ∉ B).card := by
    refine Finset.card_bij (fun x _ ↦ (1 - x).toNat) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_filter, mem_wrightGapFinset_iff,
        mem_shiftedBetaSet_wrightPartition_iff, mem_shiftedBetaSet_wrightPartition_iff] at hx
      rcases hx with ⟨⟨⟨hx_mem, hx_not⟩, _⟩, hx0⟩
      rcases hx_mem with ⟨hlt, _⟩ | ⟨_, hb⟩
      · omega
      · have hb1 : (1 - x).toNat ∈ B := by
          by_contra hb'
          exact hx_not (Or.inr ⟨by omega, by rwa [show (-(x - 1)).toNat = (1 - x).toNat by omega]⟩)
        refine Finset.mem_filter.mpr ⟨hb1, by omega, ?_⟩
        rwa [show (1 - x).toNat - 1 = (-x).toNat by omega]
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_filter] at hx₁ hx₂
      omega
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨1 - (b : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, by omega⟩, by omega⟩,
        by omega⟩
      rw [mem_wrightGapFinset_iff, mem_shiftedBetaSet_wrightPartition_iff,
        mem_shiftedBetaSet_wrightPartition_iff]
      refine ⟨Or.inr ⟨by omega, ?_⟩, ?_⟩
      · rw [show (-(1 - (b : ℤ))).toNat = b - 1 by omega]
        exact hb.2.2
      · rintro (⟨hlt, _⟩ | ⟨_, hb'⟩)
        · omega
        · apply hb'
          rw [show (-(1 - (b : ℤ) - 1)).toNat = b by omega]
          exact hb.1
  rw [hsplit1, hsplit2, hpart1, hpart2, hpart3, add_assoc]

/-! ### Worked examples from Figures 2.1 and 2.2 -/

private theorem betaDescElem_eq_of_strictAnti {B : Finset ℕ} {k : ℕ} (hk : B.card = k)
    (f : Fin k → ℕ) (hf_mem : ∀ i, f i ∈ B) (hf_anti : StrictAnti f) (i : Fin B.card) :
    YoungDiagram.betaDescElem B i = f (Fin.cast hk i) := by
  have hfun : (fun j : Fin B.card ↦ f (Fin.cast hk (Fin.rev j))) =
      ⇑(B.orderEmbOfFin rfl) := by
    refine Finset.orderEmbOfFin_unique rfl (fun j ↦ hf_mem _) (fun j₁ j₂ hlt ↦ ?_)
    exact hf_anti (Fin.rev_lt_rev.mpr hlt)
  have hcongr := congrFun hfun (Fin.rev i)
  rw [Fin.rev_rev] at hcongr
  simpa [YoungDiagram.betaDescElem_apply] using hcongr.symm

private theorem rowLens_staircase (r : ℕ) :
    (YoungDiagram.staircase r).rowLens = (List.range r).map (fun i ↦ r - i) := by
  rw [YoungDiagram.rowLens, YoungDiagram.colLen_zero_staircase]
  refine List.map_congr_left fun i hi ↦ ?_
  rw [YoungDiagram.staircase_def, YoungDiagram.rowLen_shiftedStaircase,
    ite_eq_left_iff.mpr fun h ↦ absurd (List.mem_range.mp hi) h, zero_add]

private theorem rowLens_eq_of_rowLen_eq {μ : YoungDiagram} {L : List ℕ}
    (hL_pos : ∀ x ∈ L, 0 < x) (hL_sorted : L.SortedGE)
    (hrow : ∀ i : ℕ, μ.rowLen i = L.getD i 0) :
    μ.rowLens = L := by
  have hμ : μ = YoungDiagram.ofRowLens L hL_sorted := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [hrow i, ← YoungDiagram.getD_rowLens,
      YoungDiagram.rowLens_ofRowLens_eq_self hL_pos]
  rw [hμ, YoungDiagram.rowLens_ofRowLens_eq_self hL_pos]

private theorem rowLen_transpose_ofBetaSet_eq {B : Finset ℕ} {k : ℕ} (hk : B.card = k)
    (f : Fin k → ℕ) (hf_mem : ∀ i, f i ∈ B) (hf_anti : StrictAnti f) (j : ℕ) :
    (YoungDiagram.ofBetaSet B).transpose.rowLen j =
      (Finset.univ.filter fun i : Fin k ↦ j < f i - (k - 1 - (i : ℕ))).card := by
  rw [YoungDiagram.rowLen_transpose, YoungDiagram.ofBetaSet_def, YoungDiagram.colLen_ofRowLensFin]
  refine Finset.card_bij (fun i _ ↦ Fin.cast hk i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [betaDescElem_eq_of_strictAnti hk f hf_mem hf_anti i] at hi
    simpa [hk] using hi
  · intro i₁ _ i₂ _ heq
    exact Fin.cast_injective hk heq
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨Fin.cast hk.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    rw [betaDescElem_eq_of_strictAnti hk f hf_mem hf_anti (Fin.cast hk.symm i)]
    simpa [hk] using hi

/-- Worked example for `u > v`: `(A, B) = ({6, 5, 3, 2, 0}, {4, 2, 1})` maps to staircase
`(2, 1)` and partition `(5, 5, 4, 4, 3, 3, 1)`. -/
theorem wrightMap_fig2_1 :
    let A : Finset ℕ := {6, 5, 3, 2, 0}
    let B : Finset ℕ := {4, 2, 1}
    (wrightPartition A B).rowLens = [5, 5, 4, 4, 3, 3, 1] ∧
      (wrightStaircase (arrayCharge A B)).rowLens = [2, 1] := by
  let A : Finset ℕ := {6, 5, 3, 2, 0}
  let B : Finset ℕ := {4, 2, 1}
  have hA_card : A.card = 5 := by decide
  have hB_card : B.card = 3 := by decide
  let fA : Fin 5 → ℕ := ![6, 5, 3, 2, 0]
  let fB : Fin 3 → ℕ := ![4, 2, 1]
  have hfA_anti : StrictAnti fA := by decide
  have hfB_anti : StrictAnti fB := by decide
  have hcolB : ∀ j, (YoungDiagram.ofBetaSet B).transpose.rowLen j =
      (Finset.univ.filter fun i : Fin 3 ↦ j < fB i - (3 - 1 - (i : ℕ))).card :=
    fun j ↦ rowLen_transpose_ofBetaSet_eq hB_card fB (by decide) hfB_anti j
  constructor
  · refine rowLens_eq_of_rowLen_eq (by decide) (by decide) fun i ↦ ?_
    rcases i with _ | _ | _ | _ | _ | _ | _ | i
    · have hi : 0 < A.card := by omega
      rw [rowLen_wrightPartition_lt hi,
        betaDescElem_eq_of_strictAnti hA_card fA (by decide) hfA_anti ⟨0, hi⟩]
      change fA 0 + 0 + 1 + B.card - A.card = 5
      rw [hA_card, hB_card]
      decide
    · have hi : 1 < A.card := by omega
      rw [rowLen_wrightPartition_lt hi,
        betaDescElem_eq_of_strictAnti hA_card fA (by decide) hfA_anti ⟨1, hi⟩]
      change fA 1 + 1 + 1 + B.card - A.card = 5
      rw [hA_card, hB_card]
      decide
    · have hi : 2 < A.card := by omega
      rw [rowLen_wrightPartition_lt hi,
        betaDescElem_eq_of_strictAnti hA_card fA (by decide) hfA_anti ⟨2, hi⟩]
      change fA 2 + 2 + 1 + B.card - A.card = 4
      rw [hA_card, hB_card]
      decide
    · have hi : 3 < A.card := by omega
      rw [rowLen_wrightPartition_lt hi,
        betaDescElem_eq_of_strictAnti hA_card fA (by decide) hfA_anti ⟨3, hi⟩]
      change fA 3 + 3 + 1 + B.card - A.card = 4
      rw [hA_card, hB_card]
      decide
    · have hi : 4 < A.card := by omega
      rw [rowLen_wrightPartition_lt hi,
        betaDescElem_eq_of_strictAnti hA_card fA (by decide) hfA_anti ⟨4, hi⟩]
      change fA 4 + 4 + 1 + B.card - A.card = 3
      rw [hA_card, hB_card]
      decide
    · rw [rowLen_wrightPartition_ge (by omega : A.card ≤ 5), hA_card, hcolB]
      decide
    · rw [rowLen_wrightPartition_ge (by omega : A.card ≤ 6), hA_card, hcolB]
      decide
    · rw [rowLen_wrightPartition_ge (by omega : A.card ≤ i + 7), hA_card, hcolB]
      have h0 : (Finset.univ.filter fun r : Fin 3 ↦ i + 7 - 5 < fB r - (3 - 1 - (r : ℕ))).card =
          0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _
        fin_cases r <;> dsimp [fB] <;> omega
      rw [h0]
      rfl
  · have hchg : arrayCharge A B = 2 := by
      rw [arrayCharge_def, hA_card, hB_card]
      decide
    rw [hchg, wrightStaircase_def]
    simp only [Int.reduceLE, ↓reduceIte, Int.reduceToNat, rowLens_staircase]
    decide

/-- Worked example for `u < v`: `(A, B) = ({4, 2, 1}, {6, 5, 3, 2, 0})` maps to staircase
`(1)` and partition `(7, 6, 6, 4, 2)`. -/
theorem wrightMap_fig2_2 :
    let A : Finset ℕ := {4, 2, 1}
    let B : Finset ℕ := {6, 5, 3, 2, 0}
    (wrightPartition A B).rowLens = [7, 6, 6, 4, 2] ∧
      (wrightStaircase (arrayCharge A B)).rowLens = [1] := by
  let A : Finset ℕ := {4, 2, 1}
  let B : Finset ℕ := {6, 5, 3, 2, 0}
  have hA_card : A.card = 3 := by decide
  have hB_card : B.card = 5 := by decide
  let fA : Fin 3 → ℕ := ![4, 2, 1]
  let fB : Fin 5 → ℕ := ![6, 5, 3, 2, 0]
  have hfA_anti : StrictAnti fA := by decide
  have hfB_anti : StrictAnti fB := by decide
  have hcolB : ∀ j, (YoungDiagram.ofBetaSet B).transpose.rowLen j =
      (Finset.univ.filter fun i : Fin 5 ↦ j < fB i - (5 - 1 - (i : ℕ))).card :=
    fun j ↦ rowLen_transpose_ofBetaSet_eq hB_card fB (by decide) hfB_anti j
  constructor
  · refine rowLens_eq_of_rowLen_eq (by decide) (by decide) fun i ↦ ?_
    rcases i with _ | _ | _ | _ | _ | i
    · have hi : 0 < A.card := by omega
      rw [rowLen_wrightPartition_lt hi,
        betaDescElem_eq_of_strictAnti hA_card fA (by decide) hfA_anti ⟨0, hi⟩]
      change fA 0 + 0 + 1 + B.card - A.card = 7
      rw [hA_card, hB_card]
      decide
    · have hi : 1 < A.card := by omega
      rw [rowLen_wrightPartition_lt hi,
        betaDescElem_eq_of_strictAnti hA_card fA (by decide) hfA_anti ⟨1, hi⟩]
      change fA 1 + 1 + 1 + B.card - A.card = 6
      rw [hA_card, hB_card]
      decide
    · have hi : 2 < A.card := by omega
      rw [rowLen_wrightPartition_lt hi,
        betaDescElem_eq_of_strictAnti hA_card fA (by decide) hfA_anti ⟨2, hi⟩]
      change fA 2 + 2 + 1 + B.card - A.card = 6
      rw [hA_card, hB_card]
      decide
    · rw [rowLen_wrightPartition_ge (by omega : A.card ≤ 3), hA_card, hcolB]
      decide
    · rw [rowLen_wrightPartition_ge (by omega : A.card ≤ 4), hA_card, hcolB]
      decide
    · rw [rowLen_wrightPartition_ge (by omega : A.card ≤ i + 5), hA_card, hcolB]
      have h0 : (Finset.univ.filter fun r : Fin 5 ↦ i + 5 - 3 < fB r - (5 - 1 - (r : ℕ))).card =
          0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _
        fin_cases r <;> dsimp [fB] <;> omega
      rw [h0]
      rfl
  · have hchg : arrayCharge A B = -2 := by
      rw [arrayCharge_def, hA_card, hB_card]
      decide
    rw [hchg, wrightStaircase_def]
    simp only [Int.reduceLE, ↓reduceIte, Int.reduceNeg, Int.reduceToNat, Nat.add_one_sub_one,
      rowLens_staircase]
    decide

end Papers.arxiv_2503_03121
