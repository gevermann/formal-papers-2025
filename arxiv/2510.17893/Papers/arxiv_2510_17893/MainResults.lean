module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Liu, Vadim Ponomarenko, "A Closed Form
   for the Pulsar Sequence", arXiv:2510.17893 (v1), https://arxiv.org/abs/2510.17893. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2510_17893.Sequence

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed Form for the Pulsar Sequence (Main Results)

Formalization of all six main results (`Lemma 1` through `Corollary 6`) in Section "New Main
Results" of Liu and Ponomarenko (`arXiv:2510.17893v1`, `main.tex`,
lines 602–795), together with an explicit `N = 5` Pulsar puzzle witness (`main.tex`, lines
186–190).

## Main declarations

- `Papers.arxiv_2510_17893.first_col_eq_last_col_sub_one` (`Lemma 1`, line 606): in rows
  `2 ≤ j ≤ N` of any Pulsar puzzle of size `N`, the first-column entry is one less than the
  last-column entry.
- `Papers.arxiv_2510_17893.pulsarSeq_self` (`Theorem 2`, line 638): `p(N, N) = 1` for `N ≥ 1`.
- `Papers.arxiv_2510_17893.pulsarSeq_one` (`Theorem 3`, line 651): `p(N, 1) = N` for `N ≥ 1`.
- `Papers.arxiv_2510_17893.first_col_eq_penultimate_col_add_one` &
  `Papers.arxiv_2510_17893.pulsarSeq_recurrence` (`Theorem 4`, line 663): in rows `3 ≤ j ≤ N - 1`,
  the first-column entry is one greater than the `(N - 1)`-th column entry, and
  `p(a, b) = p(a - 2, a - b) + 1` for `a ≥ 3` and `2 ≤ b ≤ a - 1`.
- `Papers.arxiv_2510_17893.pulsarStep`, `Papers.arxiv_2510_17893.pulsarSeq_closedForm`,
  `Papers.arxiv_2510_17893.pulsarSeq_closedForm_of_eq`, &
  `Papers.arxiv_2510_17893.pulsarSeq_closedForm_exists_step` (`Theorem 5`, line 721): closed-form
  expression `p(a, b) = (a + 1) * (1 + (-1)^n) / 2 - b * (-1)^n` with
  `n = (a - 1) / 2 - |b - (a + 1) / 2|`.
- `Papers.arxiv_2510_17893.pulsarThreshold` & `Papers.arxiv_2510_17893.pulsarSeq_altFormula`
  (`Corollary 6`, line 775): modular parity formula `p(a, b) = a + 1 - b` when
  `b ≡ q(a, b) [MOD 2]` and `b` otherwise, where `q(a, b) = if 2 * b < a + 1 then 1 else a`.
- `Papers.arxiv_2510_17893.exists_nondegenerate_pulsarPuzzle_witness`: explicit non-vacuity
  witness on the `5 × 5` Pulsar puzzle (`Fin 5`), verifying its boundary and interior entries.

## Source correspondence

Section "New Main Results" (`main.tex`, lines 602–795):
- Lemma 1 (line 606): `first_col_eq_last_col_sub_one`.
- Theorem 2 (line 638): `pulsarSeq_self`.
- Theorem 3 (line 651): `pulsarSeq_one`.
- Theorem 4 (line 663): `first_col_eq_penultimate_col_add_one`, `pulsarSeq_recurrence`.
- Theorem 5 (line 721): `pulsarStep`, `pulsarStep_eq_rat`,
  `pulsarSeq_closedForm`, `pulsarSeq_closedForm_of_eq`, `pulsarSeq_closedForm_exists_step`.
- Corollary 6 (line 775): `pulsarThreshold`, `pulsarSeq_altFormula`.
- Explicit `N = 5` solved grid (`main.tex`, lines 186–190):
  `exists_nondegenerate_pulsarPuzzle_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_17893

/-! ### Lemma 1: First-to-Last Column Gap -/

/-- **Lemma 1** (`\label{lem:first-last-gap}`, `main.tex` line 606): in each row `j` with
`2 ≤ j ≤ N` of a Pulsar puzzle `L` of size `N`, the entry in the first column (`col = 0`) is
one less than the entry in the last column (`col = N - 1`) of the same row. -/
theorem first_col_eq_last_col_sub_one {N j : ℕ} {L : LatinSquare (Fin N)}
    (hL : IsPulsarPuzzle L) (hj1 : 2 ≤ j) (hj2 : j ≤ N) :
    (L ⟨j - 1, by omega⟩ ⟨0, by omega⟩).val + 1 =
      (L ⟨j - 1, by omega⟩ ⟨N - 1, by omega⟩).val := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hN : 1 ≤ m + 2 := by omega
  have hL_eq : L = pulsarPuzzle (m + 2) hN := eq_pulsarPuzzle_of_isPulsarPuzzle hN hL
  subst hL_eq
  have hp_cell : pulsarCell (m + 1) (m + 1) (j - 1) =
      (⟨j - 1, by omega⟩, ⟨0, by omega⟩) := by
    simp only [pulsarCell_succ_self]
    ext
    · dsimp only
      rw [Nat.mod_eq_of_lt (by omega)]
    · rfl
  have hp_eq := pulsarSeq_eq_pulsarPuzzle hN (a := m + 1) (b := j - 1)
    (by omega) (by omega) (by omega)
  have hp_cell_cast1 : (⟨(pulsarCell (m + 2 - 1) (m + 1) (j - 1)).1.val, by
        have := (pulsarCell (m + 2 - 1) (m + 1) (j - 1)).1.isLt; omega⟩ : Fin (m + 2)) =
      ⟨j - 1, by omega⟩ := by
    have hsub : m + 2 - 1 = m + 1 := by omega
    have h1 := congrArg (fun k ↦ (pulsarCell k (m + 1) (j - 1)).1.val) hsub
    have h2 := congrArg (fun p ↦ p.1.val) hp_cell
    exact Fin.ext (h1.trans h2)
  have hp_cell_cast2 : (⟨(pulsarCell (m + 2 - 1) (m + 1) (j - 1)).2.val, by
        have := (pulsarCell (m + 2 - 1) (m + 1) (j - 1)).2.isLt; omega⟩ : Fin (m + 2)) =
      ⟨0, by omega⟩ := by
    have hsub : m + 2 - 1 = m + 1 := by omega
    have h1 := congrArg (fun k ↦ (pulsarCell k (m + 1) (j - 1)).2.val) hsub
    have h2 := congrArg (fun p ↦ p.2.val) hp_cell
    exact Fin.ext (h1.trans h2)
  rw [hp_cell_cast1, hp_cell_cast2] at hp_eq
  have hd_cell : dualCell (m + 1) (m + 1) (m + 3 - j) =
      (⟨j - 1, by omega⟩, ⟨m + 1, by omega⟩) := by
    have hne : m + 1 ≠ m + 2 := by omega
    simp only [dualCell_succ_of_ne hne]
    cases m with
    | zero =>
      have hj_eq : j = 2 := by omega
      subst hj_eq
      rfl
    | succ k =>
      simp only [dualCell_succ_self]
      ext
      · simp only [rotCW_fst_val]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · simp
  have hd_eq : dualSeq (m + 2) (m + 1) (m + 3 - j) =
      (pulsarPuzzle (m + 2) hN ⟨j - 1, by omega⟩ ⟨m + 1, by omega⟩).val + 1 := by
    rw [dualSeq_succ, hd_cell]
  have hdual := dualSeq_eq hN (a := m + 1) (b := m + 3 - j)
    (by omega) (by omega) (by omega)
  have hsymm := pulsarSeq_symm_sum (a := m + 1) (b := j - 1) (by omega) (by omega)
  have hsymm_idx : m + 1 + 1 - (j - 1) = m + 3 - j := by omega
  rw [hsymm_idx] at hsymm
  have hp_le := (pulsarSeq_bounds (a := m + 1) (b := m + 3 - j) (by omega) (by omega)).2
  have hlast_eq : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ := Fin.ext rfl
  rw [hlast_eq]
  omega

/-! ### Theorems 2 and 3: Extreme Diagonal and First-Column Values -/

/-- **Theorem 2** (`\label{thm:rightmost}`, `main.tex` line 638): for each positive integer `N`,
`p(N, N) = 1`. -/
theorem pulsarSeq_self {N : ℕ} (hN : 1 ≤ N) :
    pulsarSeq N N = 1 := by
  rw [pulsarSeq_eq_colUncircledCount hN (le_refl N)]
  have hlast : colUncircledCount N ⟨N - 1, by omega⟩ = 0 := by
    change (Finset.univ.filter (fun r : Fin N ↦
      isCircled N r ⟨N - 1, by omega⟩ = false)).card = 0
    rw [Finset.card_eq_zero]
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isCircled_last_col N hN r, Bool.true_eq_false, Finset.notMem_empty]
  rw [hlast]

/-- **Theorem 3** (`main.tex` line 651): for each positive integer `N`, `p(N, 1) = N`. -/
theorem pulsarSeq_one {N : ℕ} (hN : 1 ≤ N) :
    pulsarSeq N 1 = N := by
  have hsymm := pulsarSeq_symm_sum (a := N) (b := 1) (by omega) hN
  have hidx : N + 1 - 1 = N := Nat.add_sub_cancel N 1
  rw [hidx, pulsarSeq_self hN] at hsymm
  omega

/-! ### Theorem 4: Penultimate-Column Gap and Two-Step Recurrence -/

/-- **Theorem 4 (second part)** (`main.tex` line 663): for all integers `a ≥ 3` and
`2 ≤ b ≤ a - 1`, `p(a, b) = p(a - 2, a - b) + 1`. -/
theorem pulsarSeq_recurrence {a b : ℕ} (ha : 3 ≤ a) (hb1 : 2 ≤ b) (hb2 : b ≤ a - 1) :
    pulsarSeq a b = pulsarSeq (a - 2) (a - b) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 3 := ⟨a - 3, by omega⟩
  rw [pulsarSeq_eq_colUncircledCount (by omega) (by omega),
    pulsarSeq_eq_colUncircledCount (by omega) (by omega)]
  let c' : Fin (k + 2) := ⟨b - 2, by omega⟩
  have hc : (⟨b - 1, by omega⟩ : Fin (k + 3)) =
      ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ := by
    ext; dsimp only [c']; omega
  rw [hc, colUncircledCount_succ]
  let r' : Fin (k + 1) := ⟨k + 2 - b, by omega⟩
  have hr : (⟨k + 1 - c'.val, by omega⟩ : Fin (k + 2)) =
      ⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ := by
    ext; dsimp only [c', r']; omega
  rw [hr, rowUncircledCount_succ]
  have hcol_eq : colUncircledCount (k + 3 - 2) ⟨k + 3 - b - 1, by omega⟩ =
      colUncircledCount (k + 1) r' :=
    congrArg (colUncircledCount (k + 1)) (Fin.ext (by dsimp only [r']; omega))
  rw [hcol_eq]
  omega

/-- **Theorem 4 (first part)** (`main.tex` line 663): in rows `3 ≤ j ≤ N - 1` of an `N`-sized
Pulsar puzzle `L`, values in the first column (`col = 0`) are one greater than values in the
`(N - 1)`-th column (`col = N - 2`) of the same row. -/
theorem first_col_eq_penultimate_col_add_one {N j : ℕ} {L : LatinSquare (Fin N)}
    (hL : IsPulsarPuzzle L) (hj1 : 3 ≤ j) (hj2 : j ≤ N - 1) :
    (L ⟨j - 1, by omega⟩ ⟨0, by omega⟩).val =
      (L ⟨j - 1, by omega⟩ ⟨N - 2, by omega⟩).val + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 4 := ⟨N - 4, by omega⟩
  have hN : 1 ≤ m + 4 := by omega
  have hL_eq : L = pulsarPuzzle (m + 4) hN := eq_pulsarPuzzle_of_isPulsarPuzzle hN hL
  subst hL_eq
  have hp1_cell : pulsarCell (m + 3) (m + 3) (j - 1) =
      (⟨j - 1, by omega⟩, ⟨0, by omega⟩) := by
    simp only [pulsarCell_succ_self]
    ext
    · dsimp only
      rw [Nat.mod_eq_of_lt (by omega)]
    · rfl
  have hp1 := pulsarSeq_eq_pulsarPuzzle hN (a := m + 3) (b := j - 1)
    (by omega) (by omega) (by omega)
  have hp1_c1 : (⟨(pulsarCell (m + 4 - 1) (m + 3) (j - 1)).1.val, by
        have := (pulsarCell (m + 4 - 1) (m + 3) (j - 1)).1.isLt; omega⟩ : Fin (m + 4)) =
      ⟨j - 1, by omega⟩ := by
    have hsub : m + 4 - 1 = m + 3 := by omega
    have h1 := congrArg (fun k ↦ (pulsarCell k (m + 3) (j - 1)).1.val) hsub
    have h2 := congrArg (fun p ↦ p.1.val) hp1_cell
    exact Fin.ext (h1.trans h2)
  have hp1_c2 : (⟨(pulsarCell (m + 4 - 1) (m + 3) (j - 1)).2.val, by
        have := (pulsarCell (m + 4 - 1) (m + 3) (j - 1)).2.isLt; omega⟩ : Fin (m + 4)) =
      ⟨0, by omega⟩ := by
    have hsub : m + 4 - 1 = m + 3 := by omega
    have h1 := congrArg (fun k ↦ (pulsarCell k (m + 3) (j - 1)).2.val) hsub
    have h2 := congrArg (fun p ↦ p.2.val) hp1_cell
    exact Fin.ext (h1.trans h2)
  rw [hp1_c1, hp1_c2] at hp1
  have hp2_cell : pulsarCell (m + 3) (m + 1) (m + 4 - j) =
      (⟨j - 1, by omega⟩, ⟨m + 2, by omega⟩) := by
    have hne1 : m + 1 ≠ m + 3 := by omega
    have hne2 : m + 1 ≠ m + 2 := by omega
    simp only [pulsarCell_succ_of_ne hne1, pulsarCell_succ_of_ne hne2, pulsarCell_succ_self]
    ext
    · simp only [rotCW_fst_val, rotCW_snd_val]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [rotCW_snd_val, rotCW_fst_val]
      omega
  have hp2 := pulsarSeq_eq_pulsarPuzzle hN (a := m + 1) (b := m + 4 - j)
    (by omega) (by omega) (by omega)
  have hp2_c1 : (⟨(pulsarCell (m + 4 - 1) (m + 1) (m + 4 - j)).1.val, by
        have := (pulsarCell (m + 4 - 1) (m + 1) (m + 4 - j)).1.isLt; omega⟩ : Fin (m + 4)) =
      ⟨j - 1, by omega⟩ := by
    have hsub : m + 4 - 1 = m + 3 := by omega
    have h1 := congrArg (fun k ↦ (pulsarCell k (m + 1) (m + 4 - j)).1.val) hsub
    have h2 := congrArg (fun p ↦ p.1.val) hp2_cell
    exact Fin.ext (h1.trans h2)
  have hp2_c2 : (⟨(pulsarCell (m + 4 - 1) (m + 1) (m + 4 - j)).2.val, by
        have := (pulsarCell (m + 4 - 1) (m + 1) (m + 4 - j)).2.isLt; omega⟩ : Fin (m + 4)) =
      ⟨m + 2, by omega⟩ := by
    have hsub : m + 4 - 1 = m + 3 := by omega
    have h1 := congrArg (fun k ↦ (pulsarCell k (m + 1) (m + 4 - j)).2.val) hsub
    have h2 := congrArg (fun p ↦ p.2.val) hp2_cell
    exact Fin.ext (h1.trans h2)
  rw [hp2_c1, hp2_c2] at hp2
  have hrec := pulsarSeq_recurrence (a := m + 3) (b := j - 1) (by omega) (by omega) (by omega)
  have hsub1 : m + 3 - 2 = m + 1 := by omega
  have hsub2 : m + 3 - (j - 1) = m + 4 - j := by omega
  rw [hsub1, hsub2] at hrec
  have hpen_eq : (⟨m + 4 - 2, by omega⟩ : Fin (m + 4)) = ⟨m + 2, by omega⟩ := Fin.ext rfl
  rw [hpen_eq]
  omega

/-! ### Theorem 5: Closed-Form Expression for `p(a, b)` -/

/-- The step count `n = (a - 1) / 2 - |b - (a + 1) / 2|` appearing as the exponent of `-1` in
Theorem 5, expressed in exact integer arithmetic. -/
@[expose] def pulsarStep (a b : ℕ) : ℕ :=
  ((a - 1) - Int.natAbs (2 * (b : ℤ) - ((a : ℤ) + 1))) / 2

lemma pulsarStep_of_two_mul_le {a b : ℕ} (hb : 1 ≤ b) (hba : 2 * b ≤ a + 1) :
    pulsarStep a b = b - 1 := by
  have hneg : 2 * (b : ℤ) - ((a : ℤ) + 1) ≤ 0 := by omega
  have habs : Int.natAbs (2 * (b : ℤ) - ((a : ℤ) + 1)) = a + 1 - 2 * b := by omega
  simp only [pulsarStep, habs]
  omega

lemma pulsarStep_of_two_mul_ge {a b : ℕ} (hba : b ≤ a) (hge : a + 1 ≤ 2 * b) :
    pulsarStep a b = a - b := by
  have hpos : 0 ≤ 2 * (b : ℤ) - ((a : ℤ) + 1) := by omega
  have habs : Int.natAbs (2 * (b : ℤ) - ((a : ℤ) + 1)) = 2 * b - (a + 1) := by omega
  simp only [pulsarStep, habs]
  omega

/-- Rational identity verifying `pulsarStep a b = (a - 1) / 2 - |b - (a + 1) / 2|` in `ℚ` for all
`1 ≤ b ≤ a`. -/
theorem pulsarStep_eq_rat {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    (pulsarStep a b : ℚ) = ((a : ℚ) - 1) / 2 - |(b : ℚ) - ((a : ℚ) + 1) / 2| := by
  by_cases hle : 2 * b ≤ a + 1
  · rw [pulsarStep_of_two_mul_le hb hle]
    have hnonpos : (b : ℚ) - ((a : ℚ) + 1) / 2 ≤ 0 := by
      have : (2 : ℚ) * b ≤ a + 1 := by exact_mod_cast hle
      linarith
    rw [abs_of_nonpos hnonpos]
    have hb1 : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := Nat.cast_sub hb
    rw [hb1]
    ring
  · rw [pulsarStep_of_two_mul_ge hba (by omega)]
    have hnonneg : 0 ≤ (b : ℚ) - ((a : ℚ) + 1) / 2 := by
      have : (a : ℚ) + 1 ≤ 2 * b := by exact_mod_cast (show a + 1 ≤ 2 * b by omega)
      linarith
    rw [abs_of_nonneg hnonneg]
    have hab : ((a - b : ℕ) : ℚ) = (a : ℚ) - (b : ℚ) := Nat.cast_sub hba
    rw [hab]
    ring

lemma pulsarStep_recurrence {a b : ℕ} (ha : 3 ≤ a) (hb1 : 2 ≤ b) (hb2 : b ≤ a - 1) :
    pulsarStep a b = pulsarStep (a - 2) (a - b) + 1 := by
  by_cases hle : 2 * b ≤ a + 1
  · rw [pulsarStep_of_two_mul_le (by omega) hle,
      pulsarStep_of_two_mul_ge (by omega) (by omega)]
    omega
  · rw [pulsarStep_of_two_mul_ge (by omega) (by omega),
      pulsarStep_of_two_mul_le (by omega) (by omega)]
    omega

/-- Parity form of Theorem 5: `p(a, b)` equals `a + 1 - b` when `pulsarStep a b` is even and `b`
when `pulsarStep a b` is odd. -/
theorem pulsarSeq_eq_parity {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    pulsarSeq a b = if Even (pulsarStep a b) then a + 1 - b else b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases hba_eq : b = a
    · subst hba_eq
      rw [pulsarSeq_self hb, pulsarStep_of_two_mul_ge (le_refl b) (by omega)]
      simp
    · by_cases hb1 : b = 1
      · subst hb1
        rw [pulsarSeq_one (by omega), pulsarStep_of_two_mul_le (le_refl 1) (by omega)]
        simp
      · have ha3 : 3 ≤ a := by omega
        have hb2 : b ≤ a - 1 := by omega
        rw [pulsarSeq_recurrence ha3 (by omega) hb2,
          ih (a - 2) (by omega) (b := a - b) (by omega) (by omega),
          pulsarStep_recurrence ha3 (by omega) hb2]
        by_cases hev : Even (pulsarStep (a - 2) (a - b))
        · have hodd : ¬ Even (pulsarStep (a - 2) (a - b) + 1) := by
            rw [Nat.even_add_one]
            exact not_not.mpr hev
          simp only [hev, hodd, ↓reduceIte]
          omega
        · have hev' : Even (pulsarStep (a - 2) (a - b) + 1) := by
            rw [Nat.even_add_one]
            exact hev
          simp only [hev, hev', ↓reduceIte]
          omega

/-- **Theorem 5** (`\label{thm:closeform}`, `main.tex` line 721): for all integers `a ≥ 1` and
`1 ≤ b ≤ a`,
`p(a, b) = (a + 1) * (1 + (-1)^n) / 2 - b * (-1)^n`, where `n = (a - 1) / 2 - |b - (a + 1) / 2|`.
-/
theorem pulsarSeq_closedForm {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    (pulsarSeq a b : ℚ) =
      ((a : ℚ) + 1) * (1 + (-1 : ℚ) ^ pulsarStep a b) / 2 -
        (b : ℚ) * (-1 : ℚ) ^ pulsarStep a b := by
  rw [pulsarSeq_eq_parity hb hba]
  rcases Nat.even_or_odd (pulsarStep a b) with hev | hodd
  · simp only [hev, ↓reduceIte, hev.neg_one_pow]
    have hcast : ((a + 1 - b : ℕ) : ℚ) = (a : ℚ) + 1 - (b : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hcast]
    ring
  · have hnot : ¬ Even (pulsarStep a b) := Nat.not_even_iff_odd.mpr hodd
    simp only [hnot, ↓reduceIte, hodd.neg_one_pow]
    ring

/-- **Theorem 5 (direct exponent equality form)** (`\label{thm:closeform}`, `main.tex` line 721):
for any `1 ≤ b ≤ a` and `n : ℕ` satisfying `n = (a - 1) / 2 - |b - (a + 1) / 2|` in `ℚ`,
`p(a, b) = (a + 1) * (1 + (-1)^n) / 2 - b * (-1)^n`. -/
theorem pulsarSeq_closedForm_of_eq {a b n : ℕ} (hb : 1 ≤ b) (hba : b ≤ a)
    (hn : (n : ℚ) = ((a : ℚ) - 1) / 2 - |(b : ℚ) - ((a : ℚ) + 1) / 2|) :
    (pulsarSeq a b : ℚ) =
      ((a : ℚ) + 1) * (1 + (-1 : ℚ) ^ n) / 2 - (b : ℚ) * (-1 : ℚ) ^ n := by
  have hn_eq : n = pulsarStep a b :=
    Nat.cast_injective (hn.trans (pulsarStep_eq_rat hb hba).symm)
  rw [hn_eq]
  exact pulsarSeq_closedForm hb hba

/-- **Theorem 5 (existential exponent form)** (`\label{thm:closeform}`, `main.tex` line 721):
for all `1 ≤ b ≤ a`, there exists a natural number `n` equal to
`(a - 1) / 2 - |b - (a + 1) / 2|` in `ℚ` such that
`p(a, b) = (a + 1) * (1 + (-1)^n) / 2 - b * (-1)^n`. -/
theorem pulsarSeq_closedForm_exists_step {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    ∃ n : ℕ, (n : ℚ) = ((a : ℚ) - 1) / 2 - |(b : ℚ) - ((a : ℚ) + 1) / 2| ∧
      (pulsarSeq a b : ℚ) =
        ((a : ℚ) + 1) * (1 + (-1 : ℚ) ^ n) / 2 - (b : ℚ) * (-1 : ℚ) ^ n :=
  ⟨pulsarStep a b, pulsarStep_eq_rat hb hba, pulsarSeq_closedForm hb hba⟩

/-! ### Corollary 6: Modular Parity Formula -/

/-- Threshold parity selector `q(a, b) = if 2 * b < a + 1 then 1 else a` from Corollary 6. -/
@[expose] def pulsarThreshold (a b : ℕ) : ℕ :=
  if 2 * b < a + 1 then 1 else a

/-- **Corollary 6** (`main.tex` line 775): for all `1 ≤ b ≤ a`, `p(a, b) = a + 1 - b` when
`b ≡ q(a, b) [MOD 2]` and `p(a, b) = b` otherwise, where
`q(a, b) = if 2 * b < a + 1 then 1 else a`. -/
theorem pulsarSeq_altFormula {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    pulsarSeq a b =
      if b ≡ pulsarThreshold a b [MOD 2] then a + 1 - b else b := by
  rw [pulsarSeq_eq_parity hb hba]
  by_cases hlt : 2 * b < a + 1
  · have hq : pulsarThreshold a b = 1 := by simp only [pulsarThreshold, hlt, ↓reduceIte]
    rw [hq, pulsarStep_of_two_mul_le hb (by omega)]
    have hiff : Even (b - 1) ↔ b ≡ 1 [MOD 2] := by
      rw [Nat.ModEq, Nat.even_iff]
      omega
    by_cases hev : Even (b - 1)
    · have hmod : b ≡ 1 [MOD 2] := hiff.mp hev
      simp only [hev, hmod, ↓reduceIte]
    · have hmod : ¬ b ≡ 1 [MOD 2] := fun h ↦ hev (hiff.mpr h)
      simp only [hev, hmod, ↓reduceIte]
  · have hq : pulsarThreshold a b = a := by simp only [pulsarThreshold, hlt, ↓reduceIte]
    rw [hq, pulsarStep_of_two_mul_ge hba (by omega)]
    have hiff : Even (a - b) ↔ b ≡ a [MOD 2] := by
      rw [Nat.ModEq, Nat.even_iff]
      omega
    by_cases hev : Even (a - b)
    · have hmod : b ≡ a [MOD 2] := hiff.mp hev
      simp only [hev, hmod, ↓reduceIte]
    · have hmod : ¬ b ≡ a [MOD 2] := fun h ↦ hev (hiff.mpr h)
      simp only [hev, hmod, ↓reduceIte]

/-! ### Explicit Initial Values of the Pulsar Sequence (`main.tex` lines 625–632) -/

example : pulsarSeq 4 2 = 2 := by
  rw [pulsarSeq_altFormula (by omega) (by omega)]; decide

example : pulsarSeq 4 3 = 3 := by
  rw [pulsarSeq_altFormula (by omega) (by omega)]; decide

example : pulsarSeq 5 3 = 3 := by
  rw [pulsarSeq_altFormula (by omega) (by omega)]; decide

example : pulsarSeq 6 3 = 4 := by
  rw [pulsarSeq_altFormula (by omega) (by omega)]; decide

example : pulsarSeq 6 4 = 3 := by
  rw [pulsarSeq_altFormula (by omega) (by omega)]; decide

example : pulsarSeq 6 5 = 5 := by
  rw [pulsarSeq_altFormula (by omega) (by omega)]; decide

/-! ### Explicit `N = 5` Non-Vacuity Witness (`main.tex` lines 186–190) -/

/-- Explicit non-vacuity witness on the `5 × 5` Pulsar puzzle (`Fin 5`, `main.tex` lines 186–190):
there exists a `LatinSquare (Fin 5)` satisfying `IsPulsarPuzzle` whose first-column, last-column,
and penultimate-column entries match the solved `N = 5` grid. -/
theorem exists_nondegenerate_pulsarPuzzle_witness :
    ∃ L : LatinSquare (Fin 5), IsPulsarPuzzle L ∧
      (L ⟨1, by omega⟩ ⟨0, by omega⟩).val + 1 = 4 ∧
      (L ⟨2, by omega⟩ ⟨0, by omega⟩).val + 1 = 2 ∧
      (L ⟨3, by omega⟩ ⟨0, by omega⟩).val + 1 = 3 ∧
      (L ⟨4, by omega⟩ ⟨0, by omega⟩).val + 1 = 1 ∧
      (L ⟨1, by omega⟩ ⟨4, by omega⟩).val + 1 = 5 ∧
      (L ⟨2, by omega⟩ ⟨4, by omega⟩).val + 1 = 3 ∧
      (L ⟨3, by omega⟩ ⟨4, by omega⟩).val + 1 = 4 ∧
      (L ⟨4, by omega⟩ ⟨4, by omega⟩).val + 1 = 2 ∧
      (L ⟨2, by omega⟩ ⟨3, by omega⟩).val + 1 = 1 ∧
      (L ⟨3, by omega⟩ ⟨3, by omega⟩).val + 1 = 2 := by
  have h5 : 1 ≤ 5 := by omega
  let L := pulsarPuzzle 5 h5
  have hL : IsPulsarPuzzle L := isPulsarPuzzle_pulsarPuzzle 5 h5
  have hcol0 : ∀ (b : ℕ), 1 ≤ b → ∀ (_ : b ≤ 4),
      (L ⟨b, by omega⟩ ⟨0, by omega⟩).val + 1 = pulsarSeq 4 b := by
    intro b hb1 hb4
    have hp := pulsarSeq_eq_pulsarPuzzle h5 (a := 4) hb1 hb4 (by omega)
    have hcell : pulsarCell 4 4 b = (⟨b, by omega⟩, ⟨0, by omega⟩) := by
      simp only [pulsarCell_succ_self]
      ext
      · dsimp only
        exact Nat.mod_eq_of_lt (by omega)
      · rfl
    have hc1 : (⟨(pulsarCell (5 - 1) 4 b).1.val, by
          have := (pulsarCell (5 - 1) 4 b).1.isLt; omega⟩ : Fin 5) =
        ⟨b, by omega⟩ :=
      Fin.ext (congrArg (fun p ↦ p.1.val) hcell)
    have hc2 : (⟨(pulsarCell (5 - 1) 4 b).2.val, by
          have := (pulsarCell (5 - 1) 4 b).2.isLt; omega⟩ : Fin 5) =
        ⟨0, by omega⟩ :=
      Fin.ext (congrArg (fun p ↦ p.2.val) hcell)
    rw [hc1, hc2] at hp
    exact hp.symm
  have hp41 : pulsarSeq 4 1 = 4 := by rw [pulsarSeq_altFormula (by omega) (by omega)]; decide
  have hp42 : pulsarSeq 4 2 = 2 := by rw [pulsarSeq_altFormula (by omega) (by omega)]; decide
  have hp43 : pulsarSeq 4 3 = 3 := by rw [pulsarSeq_altFormula (by omega) (by omega)]; decide
  have hp44 : pulsarSeq 4 4 = 1 := by rw [pulsarSeq_altFormula (by omega) (by omega)]; decide
  have h10 : (L ⟨1, by omega⟩ ⟨0, by omega⟩).val + 1 = 4 :=
    (hcol0 1 (by omega) (by omega)).trans hp41
  have h20 : (L ⟨2, by omega⟩ ⟨0, by omega⟩).val + 1 = 2 :=
    (hcol0 2 (by omega) (by omega)).trans hp42
  have h30 : (L ⟨3, by omega⟩ ⟨0, by omega⟩).val + 1 = 3 :=
    (hcol0 3 (by omega) (by omega)).trans hp43
  have h40 : (L ⟨4, by omega⟩ ⟨0, by omega⟩).val + 1 = 1 :=
    (hcol0 4 (by omega) (by omega)).trans hp44
  have h14 : (L ⟨1, by omega⟩ ⟨4, by omega⟩).val + 1 = 5 := by
    have h : (L ⟨1, by omega⟩ ⟨0, by omega⟩).val + 1 =
        (L ⟨1, by omega⟩ ⟨4, by omega⟩).val :=
      first_col_eq_last_col_sub_one hL (j := 2) (by omega) (by omega)
    omega
  have h24 : (L ⟨2, by omega⟩ ⟨4, by omega⟩).val + 1 = 3 := by
    have h : (L ⟨2, by omega⟩ ⟨0, by omega⟩).val + 1 =
        (L ⟨2, by omega⟩ ⟨4, by omega⟩).val :=
      first_col_eq_last_col_sub_one hL (j := 3) (by omega) (by omega)
    omega
  have h34 : (L ⟨3, by omega⟩ ⟨4, by omega⟩).val + 1 = 4 := by
    have h : (L ⟨3, by omega⟩ ⟨0, by omega⟩).val + 1 =
        (L ⟨3, by omega⟩ ⟨4, by omega⟩).val :=
      first_col_eq_last_col_sub_one hL (j := 4) (by omega) (by omega)
    omega
  have h44 : (L ⟨4, by omega⟩ ⟨4, by omega⟩).val + 1 = 2 := by
    have h : (L ⟨4, by omega⟩ ⟨0, by omega⟩).val + 1 =
        (L ⟨4, by omega⟩ ⟨4, by omega⟩).val :=
      first_col_eq_last_col_sub_one hL (j := 5) (by omega) (by omega)
    omega
  have h23 : (L ⟨2, by omega⟩ ⟨3, by omega⟩).val + 1 = 1 := by
    have h : (L ⟨2, by omega⟩ ⟨0, by omega⟩).val =
        (L ⟨2, by omega⟩ ⟨3, by omega⟩).val + 1 :=
      first_col_eq_penultimate_col_add_one hL (j := 3) (by omega) (by omega)
    omega
  have h33 : (L ⟨3, by omega⟩ ⟨3, by omega⟩).val + 1 = 2 := by
    have h : (L ⟨3, by omega⟩ ⟨0, by omega⟩).val =
        (L ⟨3, by omega⟩ ⟨3, by omega⟩).val + 1 :=
      first_col_eq_penultimate_col_add_one hL (j := 4) (by omega) (by omega)
    omega
  exact ⟨L, hL, h10, h20, h30, h40, h14, h24, h34, h44, h23, h33⟩

end Papers.arxiv_2510_17893
