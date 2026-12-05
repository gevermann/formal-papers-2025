module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck, "Combinatorial proofs of
   totals of some statistics on Catalan words", arXiv:2512.07008,
   https://arxiv.org/abs/2512.07008v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck,
"Combinatorial proofs of totals of some statistics on Catalan words",
arXiv:2512.07008 (v1), https://arxiv.org/abs/2512.07008v1.
Original paper copyright (c) 2025 Mark Shattuck, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2512_07008/README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Reflection
public import Papers.arxiv_2512_07008.WordStatistics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Central

/-!
# Run Statistics and Bargraph Exterior Corner Totals (Table 1 Rows 5–8)

Combinatorial proofs of Table 1 Rows 5–8 and the Narayana-total remarks from Mark Shattuck,
*"Combinatorial proofs of totals of some statistics on Catalan words"* (`arXiv:2512.07008v1`,
Section 2.3, `Comb_proofs.tex`, lines 88–94 and 176–199):

- **Marked Dyck path factor counts and run totals (Section 2.3, lines 178–191)**:
  `card_markedDyckPath_UU`, `card_markedDyckPath_UDU`, `card_markedDyckPath_DDU`,
  Eq. `(5)` (`centralBinom_eq_weakasce1`), unit-splitting bijection (`unitSplitEquiv`),
  `choose_two_sub_two_eq_add_catalan`, and Table 1 Rows 5–6
  (`sum_runsOfDescents_eq`, `sum_runsOfWeakAscents_eq`).
- **Bargraph exterior corners and Narayana remarks (Section 2.3, lines 192–198)**:
  `BargraphStep`, `bargraphSteps`, `CatalanWord.cornersHU`, `CatalanWord.cornersDH`,
  `CatalanWord.cornersHU_eq_ascents`, `CatalanWord.cornersDH_eq_descents`, Table 1 Rows 7–8
  (`sum_cornersHU_eq`, `sum_cornersDH_eq`), and valley-to-peak identities (`sum_runsOfAscents_eq`,
  `sum_runsOfWeakDescents_eq`).

## Main declarations

- `Papers.arxiv_2512_07008.card_markedDyckPath_UU`, `card_markedDyckPath_UU_of_lt`,
  `card_markedDyckPath_UDU`, `card_markedDyckPath_UDU_of_lt`, `card_markedDyckPath_DDU`,
  `card_markedDyckPath_DDU_of_lt`, `centralBinom_eq_weakasce1`, `sum_runsOfDescents_eq`.
- `Papers.arxiv_2512_07008.splitUnitStep`, `unitSplitToDyck`, `unitSplitFromDyck`,
  `unitSplitEquiv`, `choose_two_sub_two_eq_add_catalan`, `sum_runsOfWeakAscents_eq`.
- `Papers.arxiv_2512_07008.BargraphStep`, `verticalStepSegment`, `bargraphSteps`,
  `CatalanWord.cornersHU`, `CatalanWord.cornersDH`, `CatalanWord.cornersHU_eq_ascents`,
  `CatalanWord.cornersDH_eq_descents`, `sum_cornersHU_eq`, `sum_cornersDH_eq`,
  `sum_runsOfAscents_eq`, `sum_runsOfWeakDescents_eq`.

## Source correspondence (`arXiv:2512.07008v1`, `Comb_proofs.tex`)

- Table 1 Row 5 & Section 2.3 (lines 88, 178–185; Eq. `(5)` `\eqref{weakasce1}`):
  `card_markedDyckPath_UU`, `card_markedDyckPath_UDU`, `centralBinom_eq_weakasce1`,
  `sum_runsOfDescents_eq`.
- Table 1 Row 6 & Section 2.3 (lines 90, 186–191): `card_markedDyckPath_DDU`, `unitSplitEquiv`,
  `choose_two_sub_two_eq_add_catalan`, `sum_runsOfWeakAscents_eq`.
- Table 1 Rows 7–8 & Section 2.3 Remarks (lines 92–94, 192–198): `BargraphStep`, `bargraphSteps`,
  `CatalanWord.cornersHU`, `CatalanWord.cornersDH`, `sum_cornersHU_eq`, `sum_cornersDH_eq`,
  `sum_runsOfAscents_eq`, `sum_runsOfWeakDescents_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset
open Combinatorics
open DyckStep (U D)

namespace Papers.arxiv_2512_07008

/-! ### Section 2.3: Marked Dyck Path Counts, `\eqref{weakasce1}`, and Run Totals -/

private def markedDyckPathEquivLeftmostMin (n h₀ : ℕ) (τ : List DyckStep)
    (hlen : τ.length ≤ 2 * n) (hτ : 0 ≤ (h₀ : ℤ) + minPrefixHeight τ)
    (hleft : ∀ x : MarkedDyckPath n τ, (h₀ : ℤ) ≤ dyckHeight x.left) :
    MarkedDyckPath n τ ≃
      {w : StepPath (2 * n - τ.length + 1) (dyckHeight τ - 1) //
        minPrefixHeight w.1 ≤ -(h₀ : ℤ) - 1} :=
  Equiv.trans
    { toFun := fun x ↦ ⟨(x.left, x.right), by
        dsimp only; have hl := x.length_eq; simp only [List.length_append] at hl
        exact ⟨by omega, x.isDyck, hleft x⟩⟩
      invFun := fun p ↦ ⟨p.1.1, p.1.2, p.2.2.1, by
        have hl := p.2.1; simp only [List.length_append]; omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
    (markedFactorLeftmostMinEquiv (2 * n - τ.length) h₀ τ hτ)

private theorem card_stepPath_choose_sub {a k : ℕ} {b : ℤ} (hb : |b| ≤ (a : ℤ))
    (hpar : Even ((a : ℤ) - b)) (hk : k ≤ a) (hdiff : ((a : ℤ) - b).toNat / 2 = a - k) :
    Fintype.card (StepPath a b) = a.choose k := by
  rw [card_stepPath_eq_choose_down hb hpar, hdiff, Nat.choose_symm hk]

private theorem choose_sub_add_choose_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a - 1).choose (b - 1) + (a - 1).choose b = a.choose b := by
  rw [show a = (a - 1) + 1 by omega, show b = (b - 1) + 1 by omega]
  exact (Nat.choose_succ_succ (a - 1) (b - 1)).symm

/-- Total number of `uu` occurrences across `D_n` equals `(2 * n - 1).choose (n - 2)` (`2 ≤ n`). -/
theorem card_markedDyckPath_UU {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (MarkedDyckPath n [U, U]) = (2 * n - 1).choose (n - 2) := by
  rw [Fintype.card_congr (markedDyckPathEquivLeftmostMin n 0 [U, U] (by simp; omega) (by simp)
      fun x ↦ x.dyckHeight_left_nonneg),
    show 2 * n - ([U, U] : List DyckStep).length + 1 = 2 * n - 1 by simp; omega,
    show dyckHeight [U, U] - 1 = (1 : ℤ) by simp [dyckHeight_def],
    show -((0 : ℕ) : ℤ) - 1 = -1 by omega, card_stepPath_minPrefixHeight_le (by omega) (by omega),
    show (2 : ℤ) * (-1) - 1 = -3 by omega]
  exact card_stepPath_choose_sub (by simp; omega) ⟨n + 1, by omega⟩ (by omega) (by omega)

/-- For `n < 2`, `MarkedDyckPath n [U, U]` is empty (`Fintype.card = 0`). -/
theorem card_markedDyckPath_UU_of_lt {n : ℕ} (hn : n < 2) :
    Fintype.card (MarkedDyckPath n [U, U]) = 0 :=
  @Fintype.card_eq_zero _ _ ⟨fun x ↦ by
    have hl := x.length_eq; simp only [List.length_append, List.length_cons, List.length_nil] at hl
    have hd := ((isDyckList_def _).mp x.isDyck).1
    simp [dyckHeight_def] at hd
    have h1 := count_U_add_count_D x.left; have h2 := count_U_add_count_D x.right
    omega⟩

/-- Total number of `udu` occurrences across `D_n` equals `(2 * n - 2).choose (n - 2)` (`2 ≤ n`). -/
theorem card_markedDyckPath_UDU {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (MarkedDyckPath n [U, D, U]) = (2 * n - 2).choose (n - 2) := by
  rw [Fintype.card_congr (markedDyckPathEquivLeftmostMin n 0 [U, D, U] (by simp; omega) (by simp)
      fun x ↦ x.dyckHeight_left_nonneg),
    show 2 * n - ([U, D, U] : List DyckStep).length + 1 = 2 * n - 2 by simp; omega,
    show dyckHeight [U, D, U] - 1 = (0 : ℤ) by simp [dyckHeight_def],
    show -((0 : ℕ) : ℤ) - 1 = -1 by omega, card_stepPath_minPrefixHeight_le (by omega) (by omega),
    show (2 : ℤ) * (-1) - 0 = -2 by omega]
  exact card_stepPath_choose_sub (by simp; omega) ⟨n, by omega⟩ (by omega) (by omega)

/-- For `n < 2`, `MarkedDyckPath n [U, D, U]` is empty (`Fintype.card = 0`). -/
theorem card_markedDyckPath_UDU_of_lt {n : ℕ} (hn : n < 2) :
    Fintype.card (MarkedDyckPath n [U, D, U]) = 0 :=
  @Fintype.card_eq_zero _ _ ⟨fun x ↦ by
    have hl := x.length_eq; simp only [List.length_append, List.length_cons, List.length_nil] at hl
    omega⟩

private theorem two_le_dyckHeight_left_of_DDU {n : ℕ} (x : MarkedDyckPath n [D, D, U]) :
    2 ≤ dyckHeight x.left := by
  have hpre := ((isDyckList_def _).mp x.isDyck).2 (x.left.length + 2)
  have htake : (x.left ++ [D, D, U] ++ x.right).take (x.left.length + 2) = x.left ++ [D, D] := by
    rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega)]; simp
  rw [htake, dyckHeight_append, dyckHeight_cons_D, dyckHeight_cons_D, dyckHeight_nil] at hpre
  omega

/-- Total number of `ddu` occurrences across `D_n` equals `(2 * n - 2).choose (n - 3)` (`3 ≤ n`). -/
theorem card_markedDyckPath_DDU {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (MarkedDyckPath n [D, D, U]) = (2 * n - 2).choose (n - 3) := by
  rw [Fintype.card_congr (markedDyckPathEquivLeftmostMin n 2 [D, D, U] (by simp; omega) (by simp)
      two_le_dyckHeight_left_of_DDU),
    show 2 * n - ([D, D, U] : List DyckStep).length + 1 = 2 * n - 2 by simp; omega,
    show dyckHeight [D, D, U] - 1 = (-2 : ℤ) by simp [dyckHeight_def],
    show -((2 : ℕ) : ℤ) - 1 = -3 by omega, card_stepPath_minPrefixHeight_le (by omega) (by omega),
    show (2 : ℤ) * (-3) - (-2) = -4 by omega]
  exact card_stepPath_choose_sub (by simp; omega) ⟨n + 1, by omega⟩ (by omega) (by omega)

/-- For `n < 3`, `MarkedDyckPath n [D, D, U]` is empty (`Fintype.card = 0`). -/
theorem card_markedDyckPath_DDU_of_lt {n : ℕ} (hn : n < 3) :
    Fintype.card (MarkedDyckPath n [D, D, U]) = 0 :=
  @Fintype.card_eq_zero _ _ ⟨fun x ↦ by
    have hl := x.length_eq; simp only [List.length_append, List.length_cons, List.length_nil] at hl
    have h2 := two_le_dyckHeight_left_of_DDU x
    have hU := count_U_add_count_D x.left; rw [dyckHeight_def] at h2; omega⟩

private theorem dyckWord_ne_zero_of_semilength_pos {p : DyckWord} (hp : 1 ≤ p.semilength) :
    p ≠ 0 := fun h0 ↦ by rw [h0, DyckWord.semilength_zero] at hp; omega

private theorem dyckWord_getLast_eq_D {p : DyckWord} (hp : p ≠ 0) :
    p.toList.getLast (DyckWord.toList_ne_nil.mpr hp) = D := by
  have h0 := ((isDyckList_def _).mp
    ((isDyckList_mirrorList p.toList).mpr (isDyckList_toList p))).2 1
  rw [mirrorList_def, List.take_one, List.head?_map, List.head?_reverse,
    List.getLast?_eq_getLast_of_ne_nil (DyckWord.toList_ne_nil.mpr hp)] at h0
  cases hg : p.toList.getLast (DyckWord.toList_ne_nil.mpr hp) <;> simp_all [dyckHeight_def]

private def stepPathOneNonnegEquivDyck (n : ℕ) (hn : 1 ≤ n) :
    {w : StepPath (2 * n - 1) 1 // 0 ≤ minPrefixHeight w.1} ≃
      {p : DyckWord // p.semilength = n} where
  toFun w := ⟨⟨w.1.1 ++ [D], by
      have hd := w.1.2.2; simp [dyckHeight_def] at hd ⊢; omega,
      fun i ↦ by
        by_cases hi : i ≤ w.1.1.length
        · rw [List.take_append_of_le_length hi]
          have h := le_minPrefixHeight_iff.mp w.2 i; rw [dyckHeight_def] at h; omega
        · rw [List.take_of_length_le (by simp; omega)]
          have hd := w.1.2.2; simp [dyckHeight_def] at hd ⊢; omega⟩, by
      change (w.1.1 ++ [D]).count U = n
      have h1 := count_U_add_count_D w.1.1; have h2 := w.1.2.2
      rw [w.1.2.1] at h1; rw [dyckHeight_def] at h2
      simp; omega⟩
  invFun p :=
    have hp_ne := dyckWord_ne_zero_of_semilength_pos (by omega : 1 ≤ p.1.semilength)
    have hdrop : p.1.toList.dropLast ++ [D] = p.1.toList := by
      simpa [dyckWord_getLast_eq_D hp_ne] using
        List.dropLast_append_getLast (DyckWord.toList_ne_nil.mpr hp_ne)
    ⟨⟨p.1.toList.dropLast, by
        have hl := p.1.two_mul_semilength_eq_length; rw [p.2] at hl; simp [hl], by
        have hd := ((isDyckList_def _).mp (isDyckList_toList p.1)).1
        rw [← hdrop, dyckHeight_append, dyckHeight_cons_D, dyckHeight_nil] at hd; omega⟩, by
      dsimp only; refine le_minPrefixHeight_iff.mpr fun i ↦ ?_
      have hpre := ((isDyckList_def _).mp (isDyckList_toList p.1)).2 i; rw [← hdrop] at hpre
      by_cases hi : i ≤ p.1.toList.dropLast.length
      · rwa [List.take_append_of_le_length hi] at hpre
      · rw [List.take_of_length_le (by omega)]
        have hd := ((isDyckList_def _).mp (isDyckList_toList p.1)).1
        rw [← hdrop, dyckHeight_append, dyckHeight_cons_D, dyckHeight_nil] at hd; omega⟩
  left_inv w := Subtype.ext (Subtype.ext (by simp))
  right_inv p := by
    apply Subtype.ext; apply DyckWord.ext
    have hp_ne := dyckWord_ne_zero_of_semilength_pos (by omega : 1 ≤ p.1.semilength)
    change p.1.toList.dropLast ++ [D] = p.1.toList
    simpa [dyckWord_getLast_eq_D hp_ne] using
      List.dropLast_append_getLast (DyckWord.toList_ne_nil.mpr hp_ne)

/-- Central binomial decomposition identity: for `2 ≤ n`,
`(2 * n).choose n = (2 * n - 2).choose (n - 1) + catalan n + (2 * n - 1).choose (n - 2) +`
`(2 * n - 2).choose (n - 2)`. -/
theorem centralBinom_eq_weakasce1 {n : ℕ} (hn : 2 ≤ n) :
    (2 * n).choose n =
      (2 * n - 2).choose (n - 1) + catalan n +
        (2 * n - 1).choose (n - 2) + (2 * n - 2).choose (n - 2) := by
  have hsym' : (2 * n - 1).choose (n + 1) = (2 * n - 1).choose (n - 2) := by
    have h := Nat.choose_symm (n := 2 * n - 1) (k := n - 2) (by omega)
    rwa [show 2 * n - 1 - (n - 2) = n + 1 by omega] at h
  have h1 : (2 * n - 1).choose (n - 1) - (2 * n - 1).choose (n - 2) = catalan n := by
    have hc := card_stepPath_le_minPrefixHeight (a := 2 * n - 1) (b := 1) (c := 0)
      (by omega) (by omega)
    rw [Fintype.card_congr (stepPathOneNonnegEquivDyck n (by omega)),
      DyckWord.card_dyckWord_semilength_eq_catalan, show (2 : ℤ) * 0 - 2 - 1 = -3 by omega,
      card_stepPath_eq_choose_down (b := 1) (by simp; omega) ⟨n - 1, by omega⟩,
      show (((2 * n - 1 : ℕ) : ℤ) - 1).toNat / 2 = n - 1 by omega,
      card_stepPath_eq_choose_down (b := -3) (by simp; omega) ⟨n + 1, by omega⟩,
      show (((2 * n - 1 : ℕ) : ℤ) - (-3)).toNat / 2 = n + 1 by omega, hsym'] at hc
    exact hc.symm
  have hle : (2 * n - 1).choose (n - 2) ≤ (2 * n - 1).choose (n - 1) := by
    have hsub := card_stepPath_le_of_reflectBelow (a := 2 * n - 1) (b := 1) (c := -1)
      (by omega) (by omega)
    rw [show (2 : ℤ) * (-1) - 1 = -3 by omega,
      card_stepPath_eq_choose_down (b := -3) (by simp; omega) ⟨n + 1, by omega⟩,
      show (((2 * n - 1 : ℕ) : ℤ) - (-3)).toNat / 2 = n + 1 by omega,
      card_stepPath_eq_choose_down (b := 1) (by simp; omega) ⟨n - 1, by omega⟩,
      show (((2 * n - 1 : ℕ) : ℤ) - 1).toNat / 2 = n - 1 by omega, hsym'] at hsub
    exact hsub
  have hpas1 := choose_sub_add_choose_eq (a := 2 * n - 1) (b := n - 1) (by omega) (by omega)
  rw [show 2 * n - 1 - 1 = 2 * n - 2 by omega, show n - 1 - 1 = n - 2 by omega] at hpas1
  have hpas2 := choose_sub_add_choose_eq (a := 2 * n) (b := n) (by omega) (by omega)
  have hsym : (2 * n - 1).choose n = (2 * n - 1).choose (n - 1) := by
    have h := Nat.choose_symm (n := 2 * n - 1) (k := n - 1) (by omega)
    rwa [show 2 * n - 1 - (n - 1) = n by omega] at h
  omega

/-- Total number of runs of descents across `CatalanWord n` (`1 ≤ n`) equals
`(2 * n).choose n - (2 * n - 2).choose (n - 1)`. -/
theorem sum_runsOfDescents_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ w : CatalanWord n, w.runsOfDescents = (2 * n).choose n - (2 * n - 2).choose (n - 1) := by
  simp_rw [CatalanWord.runsOfDescents_eq hn, CatalanWord.ascents_eq_factorCount_UU,
    CatalanWord.levels_eq_factorCount_UDU]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    card_catalanWord, smul_eq_mul, mul_one,
    Equiv.sum_comp (catalanWordEquivDyck n) (fun p ↦ factorCount [U, U] p.1.toList),
    Equiv.sum_comp (catalanWordEquivDyck n) (fun p ↦ factorCount [U, D, U] p.1.toList),
    ← card_markedDyckPath_eq_sum n [U, U], ← card_markedDyckPath_eq_sum n [U, D, U]]
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [card_markedDyckPath_UU_of_lt (by omega), card_markedDyckPath_UDU_of_lt (by omega),
      catalan_eq_centralBinom_div]; decide
  · rw [card_markedDyckPath_UU hgt, card_markedDyckPath_UDU hgt]
    have hw := centralBinom_eq_weakasce1 hgt; omega

/-- Constructs a `DyckWord` from a `List DyckStep` satisfying `IsDyckList`. -/
def dyckListToDyckWord (l : List DyckStep) (hl : IsDyckList l) : DyckWord where
  toList := l
  count_U_eq_count_D := by have h := ((isDyckList_def l).mp hl).1; rw [dyckHeight_def] at h; omega
  count_D_le_count_U i := by
    have h := ((isDyckList_def l).mp hl).2 i; rw [dyckHeight_def] at h; omega

/-- Splits a balanced path with minimum prefix height `-1` at its leftmost `-1`-visit. -/
theorem splitUnitStep (l : List DyckStep) (hlen : l.length % 2 = 0)
    (hdy : dyckHeight l = 0) (hmin : minPrefixHeight l = -1) :
    let sp := (splitLeftmostMin l).1.dropLast
    let l' := (splitLeftmostMin l).2.tail
    l = sp ++ [D, U] ++ l' ∧ IsDyckList sp ∧
    l'.length % 2 = 0 ∧ dyckHeight l' = 0 ∧ -1 ≤ minPrefixHeight l' ∧
    splitLeftmostMin l = (sp ++ [D], U :: l') := by
  obtain ⟨u, hu⟩ := exists_eq_append_D_of_minPrefixHeight_lt_zero (l := l) (by omega)
  have happ := splitLeftmostMin_append_eq l
  have hfst := dyckHeight_splitLeftmostMin_fst l
  rw [hu, dyckHeight_append, dyckHeight_cons_D, dyckHeight_nil] at hfst
  have hu_dy : IsDyckList u := by
    refine isDyckList_iff_minPrefixHeight.mpr ⟨by omega, le_antisymm (minPrefixHeight_le_zero u) ?_⟩
    refine le_minPrefixHeight_iff.mpr fun i ↦ ?_
    by_cases hi : i < u.length
    · have hlt := lt_dyckHeight_take_splitLeftmostMin_fst l (i := i) (by simp [hu]; omega)
      rw [hu, List.take_append_of_le_length hi.le] at hlt; omega
    · rw [List.take_of_length_le (by omega)]; omega
  have hsnd_dy : dyckHeight (splitLeftmostMin l).2 = 1 := by
    rw [← happ, dyckHeight_append, hu, dyckHeight_append, dyckHeight_cons_D, dyckHeight_nil] at hdy
    omega
  have hsnd_min := zero_le_minPrefixHeight_splitLeftmostMin_snd l
  cases hsnd : (splitLeftmostMin l).2 with
  | nil => simp [hsnd] at hsnd_dy
  | cons s l' => cases s with
    | D =>
      rw [hsnd, minPrefixHeight_cons_D] at hsnd_min
      have hmr := min_le_right (0 : ℤ) (minPrefixHeight l' - 1)
      have := minPrefixHeight_le_zero l'
      omega
    | U =>
      rw [hsnd, dyckHeight_cons_U] at hsnd_dy; rw [hsnd, minPrefixHeight_cons_U] at hsnd_min
      have hu_len : u.length = 2 * u.count U := by
        have := count_U_add_count_D u; have h0 := ((isDyckList_def u).mp hu_dy).1
        rw [dyckHeight_def] at h0; omega
      have htot_len : u.length + 2 + l'.length = l.length := by
        have := congrArg List.length happ; rw [hu, hsnd] at this; simp at this; omega
      have hpair : splitLeftmostMin l = (u ++ [D], U :: l') := Prod.ext hu hsnd
      dsimp only; rw [hu, List.dropLast_concat, List.tail_cons]
      refine ⟨?_, hu_dy, by omega, by omega, by omega, hpair⟩
      rw [← happ, hu, hsnd]; simp [List.append_assoc]

/-- Forward map of the unit-splitting bijection decomposing a path at each `-1`-visit. -/
def unitSplitToDyck (l : List DyckStep) : DyckWord :=
  if h : l.length % 2 = 0 ∧ dyckHeight l = 0 ∧ -1 ≤ minPrefixHeight l then
    if h0 : 0 ≤ minPrefixHeight l then
      (dyckListToDyckWord l (isDyckList_iff_minPrefixHeight.mpr
        ⟨h.2.1, le_antisymm (minPrefixHeight_le_zero l) h0⟩)).nest
    else
      have hspec := splitUnitStep l h.1 h.2.1 (by omega)
      have hlt : (splitLeftmostMin l).2.tail.length < l.length := by
        have heq := congrArg List.length hspec.1
        simp only [List.length_append, List.length_cons, List.length_nil] at heq; omega
      (dyckListToDyckWord (splitLeftmostMin l).1.dropLast hspec.2.1).nest +
        unitSplitToDyck (splitLeftmostMin l).2.tail
  else 0
termination_by l.length
decreasing_by exact hlt

/-- Inverse map of the unit-splitting bijection assembling nested prime Dyck components. -/
def unitSplitFromDyck (q : DyckWord) : List DyckStep :=
  if hq : q = 0 then []
  else if q.outsidePart = 0 then q.insidePart.toList
  else
    have hlt : q.outsidePart.semilength < q.semilength := by
      have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hq; omega
    q.insidePart.toList ++ [D, U] ++ unitSplitFromDyck q.outsidePart
termination_by q.semilength

private theorem semilength_pos_of_ne_zero {p : DyckWord} (hp : p ≠ 0) : 1 ≤ p.semilength := by
  by_contra h0
  have hl := p.two_mul_semilength_eq_length
  have hnil : p.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact hp (DyckWord.ext hnil)

/-- Semilength invariant of `unitSplitToDyck`. -/
theorem semilength_unitSplitToDyck :
    ∀ (k : ℕ) (l : List DyckStep), l.length = k →
      ∀ (m : ℕ), l.length = 2 * m → dyckHeight l = 0 → -1 ≤ minPrefixHeight l →
        (unitSplitToDyck l).semilength = m + 1 := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro l rfl m hm hdy hmin
    conv_lhs => unfold unitSplitToDyck
    rw [dite_eq_left ⟨by omega, hdy, hmin⟩]
    by_cases h0 : 0 ≤ minPrefixHeight l
    · rw [dite_eq_left h0, DyckWord.semilength_nest]
      change l.count U + 1 = m + 1; have := count_U_add_count_D l; rw [dyckHeight_def] at hdy; omega
    · rw [dite_eq_right h0]
      have hspec := splitUnitStep l (by omega) hdy (by omega)
      set sp := (splitLeftmostMin l).1.dropLast; set l' := (splitLeftmostMin l).2.tail
      have hlt : l'.length < l.length := by
        have heq := congrArg List.length hspec.1
        simp only [List.length_append, List.length_cons, List.length_nil] at heq; omega
      have hl'2 := hspec.2.2.1
      rw [DyckWord.semilength_add, DyckWord.semilength_nest,
        ih l'.length hlt l' rfl (l'.length / 2) (by omega) hspec.2.2.2.1 hspec.2.2.2.2.1]
      have hsp_len : sp.length = 2 * sp.count U := by
        have := count_U_add_count_D sp; have h0' := ((isDyckList_def sp).mp hspec.2.1).1
        rw [dyckHeight_def] at h0'; omega
      have htot := congrArg List.length hspec.1
      simp only [List.length_append, List.length_cons, List.length_nil] at htot
      change sp.count U + 1 + (l'.length / 2 + 1) = m + 1; omega

/-- Length, height, and prefix-minimum invariants of `unitSplitFromDyck`. -/
theorem unitSplitFromDyck_props :
    ∀ (s : ℕ) (q : DyckWord), q.semilength = s → ∀ (m : ℕ), q.semilength = m + 1 →
      (unitSplitFromDyck q).length = 2 * m ∧ dyckHeight (unitSplitFromDyck q) = 0 ∧
      -1 ≤ minPrefixHeight (unitSplitFromDyck q) := by
  intro s; induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro q rfl m hm
    have hq := dyckWord_ne_zero_of_semilength_pos (by omega : 1 ≤ q.semilength)
    rw [unitSplitFromDyck, dite_eq_right hq]; split_ifs with hout
    · have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hq
      rw [hout, DyckWord.semilength_zero, hm] at hsum
      have hl := q.insidePart.two_mul_semilength_eq_length
      have hd := isDyckList_iff_minPrefixHeight.mp (isDyckList_toList q.insidePart)
      exact ⟨by omega, hd.1, by omega⟩
    · have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hq
      have hout_pos := semilength_pos_of_ne_zero hout
      obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' hout_pos
      obtain ⟨ihL, ihH, ihM⟩ := ih q.outsidePart.semilength (by omega) q.outsidePart rfl m' hm'
      have hinL := q.insidePart.two_mul_semilength_eq_length
      have hinD := isDyckList_iff_minPrefixHeight.mp (isDyckList_toList q.insidePart)
      simp only [List.length_append, List.length_cons, List.length_nil,
        dyckHeight_append, dyckHeight_cons_D, dyckHeight_cons_U, dyckHeight_nil,
        minPrefixHeight_append, minPrefixHeight_cons_D, minPrefixHeight_cons_U, minPrefixHeight_nil]
      refine ⟨by omega, by omega, by omega⟩

/-- Left inverse property of `unitSplitToDyck` and `unitSplitFromDyck`. -/
theorem unitSplit_left_inv :
    ∀ (k : ℕ) (l : List DyckStep), l.length = k →
      l.length % 2 = 0 → dyckHeight l = 0 → -1 ≤ minPrefixHeight l →
        unitSplitFromDyck (unitSplitToDyck l) = l := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro l rfl hm hdy hmin
    conv_lhs => unfold unitSplitToDyck
    rw [dite_eq_left ⟨hm, hdy, hmin⟩]
    by_cases h0 : 0 ≤ minPrefixHeight l
    · rw [dite_eq_left h0, unitSplitFromDyck,
        dite_eq_right DyckWord.nest_ne_zero,
        ite_eq_left DyckWord.outsidePart_nest, DyckWord.insidePart_nest]
      rfl
    · rw [dite_eq_right h0]
      have hspec := splitUnitStep l hm hdy (by omega)
      set sp := (splitLeftmostMin l).1.dropLast; set l' := (splitLeftmostMin l).2.tail
      have hlt : l'.length < l.length := by
        have heq := congrArg List.length hspec.1
        simp only [List.length_append, List.length_cons, List.length_nil] at heq; omega
      have hne : unitSplitToDyck l' ≠ 0 := fun h0' ↦ by
        have hs := semilength_unitSplitToDyck l'.length l' rfl (l'.length / 2)
          (by have := hspec.2.2.1; omega) hspec.2.2.2.1 hspec.2.2.2.2.1
        rw [h0', DyckWord.semilength_zero] at hs; omega
      rw [unitSplitFromDyck, dite_eq_right (fun hsum0 ↦ by
          have := congrArg DyckWord.semilength hsum0
          rw [DyckWord.semilength_add, DyckWord.semilength_nest, DyckWord.semilength_zero] at this
          omega),
        ite_eq_right (by rw [DyckWord.outsidePart_add DyckWord.nest_ne_zero,
          DyckWord.outsidePart_nest, zero_add]; exact hne),
        DyckWord.insidePart_add DyckWord.nest_ne_zero, DyckWord.insidePart_nest,
        DyckWord.outsidePart_add DyckWord.nest_ne_zero, DyckWord.outsidePart_nest, zero_add,
        ih l'.length hlt l' rfl hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2.1]
      exact hspec.1.symm

/-- Right inverse property of `unitSplitToDyck` and `unitSplitFromDyck`. -/
theorem unitSplit_right_inv :
    ∀ (s : ℕ) (q : DyckWord), q.semilength = s → ∀ (m : ℕ), q.semilength = m + 1 →
      unitSplitToDyck (unitSplitFromDyck q) = q := by
  intro s; induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro q rfl m hm
    have hq := dyckWord_ne_zero_of_semilength_pos (by omega : 1 ≤ q.semilength)
    obtain ⟨hL, hH, hM⟩ := unitSplitFromDyck_props q.semilength q rfl m hm
    rw [unitSplitFromDyck, dite_eq_right hq]; split_ifs with hout
    · have hinD := isDyckList_iff_minPrefixHeight.mp (isDyckList_toList q.insidePart)
      have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hq
      rw [hout, DyckWord.semilength_zero, hm] at hsum
      have hinL := q.insidePart.two_mul_semilength_eq_length
      conv_lhs => unfold unitSplitToDyck
      rw [dite_eq_left ⟨by omega, hinD.1, by omega⟩, dite_eq_left (by omega)]
      have hdy_eq : ∀ hπ, dyckListToDyckWord q.insidePart.toList hπ = q.insidePart :=
        fun _ ↦ DyckWord.ext rfl
      rw [hdy_eq]
      have heq := DyckWord.nest_insidePart_add_outsidePart hq; rwa [hout, add_zero] at heq
    · have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hq
      have hout_pos := semilength_pos_of_ne_zero hout
      obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' hout_pos
      have ih_eq := ih q.outsidePart.semilength (by omega) q.outsidePart rfl m' hm'
      obtain ⟨_, _, houtM⟩ :=
        unitSplitFromDyck_props q.outsidePart.semilength q.outsidePart rfl m' hm'
      have hunf : unitSplitFromDyck q =
          q.insidePart.toList ++ [D, U] ++ unitSplitFromDyck q.outsidePart := by
        rw [unitSplitFromDyck, dite_eq_right hq, ite_eq_right hout]
      rw [hunf] at hL hH hM
      have hinD := isDyckList_iff_minPrefixHeight.mp (isDyckList_toList q.insidePart)
      have hneg : minPrefixHeight
          (q.insidePart.toList ++ [D, U] ++ unitSplitFromDyck q.outsidePart) = -1 := by
        simp only [minPrefixHeight_append, minPrefixHeight_cons_D, minPrefixHeight_cons_U,
          minPrefixHeight_nil, dyckHeight_append, dyckHeight_cons_D, dyckHeight_cons_U,
          dyckHeight_nil, hinD.1, hinD.2, min_def]
        split_ifs <;> omega
      have hlm : splitLeftmostMin
          (q.insidePart.toList ++ [D, U] ++ unitSplitFromDyck q.outsidePart) =
          (q.insidePart.toList ++ [D], U :: unitSplitFromDyck q.outsidePart) := by
        refine splitLeftmostMin_eq_of_spec (by simp [List.append_assoc]) (fun i hi ↦ ?_) ?_
        · simp only [List.length_append, List.length_singleton] at hi
          rw [List.take_append_of_le_length (by omega), dyckHeight_append, hinD.1,
            dyckHeight_cons_D, dyckHeight_nil]
          have := ((isDyckList_def _).mp (isDyckList_toList q.insidePart)).2 i; omega
        · simp only [minPrefixHeight_cons_U, min_def]; split_ifs <;> omega
      conv_lhs => unfold unitSplitToDyck
      dsimp only
      rw [dite_eq_left ⟨by omega, hH, hM⟩, dite_eq_right (by omega)]
      simp only [hlm, List.dropLast_concat, List.tail_cons]
      have hdy_eq : ∀ hπ, dyckListToDyckWord q.insidePart.toList hπ = q.insidePart :=
        fun _ ↦ DyckWord.ext rfl
      rw [hdy_eq, ih_eq]
      exact DyckWord.nest_insidePart_add_outsidePart hq

/-- Unit-splitting bijection (`1 ≤ n`) between balanced paths of length `2 * n - 2` staying in
`{y ≥ -1}` and Dyck words of semilength `n`. -/
def unitSplitEquiv (n : ℕ) (hn : 1 ≤ n) :
    {w : StepPath (2 * n - 2) 0 // -1 ≤ minPrefixHeight w.1} ≃
      {p : DyckWord // p.semilength = n} where
  toFun w := ⟨unitSplitToDyck w.1.1, by
    have hs := semilength_unitSplitToDyck w.1.1.length w.1.1 rfl (n - 1)
      (by have := w.1.2.1; omega) w.1.2.2 w.2
    omega⟩
  invFun p :=
    have h := unitSplitFromDyck_props p.1.semilength p.1 rfl (n - 1) (by omega)
    ⟨⟨unitSplitFromDyck p.1, by omega, h.2.1⟩, h.2.2⟩
  left_inv w := Subtype.ext (Subtype.ext (unitSplit_left_inv w.1.1.length w.1.1 rfl
    (by have := w.1.2.1; omega) w.1.2.2 w.2))
  right_inv p := Subtype.ext (unitSplit_right_inv p.1.semilength p.1 rfl (n - 1) (by omega))

/-- Binomial identity `(2 * n - 2).choose (n - 1) = (2 * n - 2).choose (n - 3) + catalan n`
(`3 ≤ n`) proved via `unitSplitEquiv`. -/
theorem choose_two_sub_two_eq_add_catalan {n : ℕ} (hn : 3 ≤ n) :
    (2 * n - 2).choose (n - 1) = (2 * n - 2).choose (n - 3) + catalan n := by
  have hsym : (2 * n - 2).choose (n + 1) = (2 * n - 2).choose (n - 3) := by
    have h := Nat.choose_symm (n := 2 * n - 2) (k := n - 3) (by omega)
    rwa [show 2 * n - 2 - (n - 3) = n + 1 by omega] at h
  have hc := card_stepPath_le_minPrefixHeight (a := 2 * n - 2) (b := 0) (c := -1)
    (by omega) (by omega)
  rw [Fintype.card_congr (unitSplitEquiv n (by omega)),
    DyckWord.card_dyckWord_semilength_eq_catalan, show (2 : ℤ) * (-1) - 2 - 0 = -4 by omega,
    card_stepPath_eq_choose_down (b := 0) (by simp) ⟨n - 1, by omega⟩,
    show (((2 * n - 2 : ℕ) : ℤ) - 0).toNat / 2 = n - 1 by omega,
    card_stepPath_eq_choose_down (b := -4) (by simp; omega) ⟨n + 1, by omega⟩,
    show (((2 * n - 2 : ℕ) : ℤ) - (-4)).toNat / 2 = n + 1 by omega, hsym] at hc
  have hle := card_stepPath_le_of_reflectBelow (a := 2 * n - 2) (b := 0) (c := -2)
    (by omega) (by omega)
  rw [show (2 : ℤ) * (-2) - 0 = -4 by omega,
    card_stepPath_eq_choose_down (b := -4) (by simp; omega) ⟨n + 1, by omega⟩,
    show (((2 * n - 2 : ℕ) : ℤ) - (-4)).toNat / 2 = n + 1 by omega,
    card_stepPath_eq_choose_down (b := 0) (by simp) ⟨n - 1, by omega⟩,
    show (((2 * n - 2 : ℕ) : ℤ) - 0).toNat / 2 = n - 1 by omega, hsym] at hle
  omega

/-- Total number of runs of weak ascents across `CatalanWord n` (`1 ≤ n`) equals
`(2 * n - 2).choose (n - 1)`. -/
theorem sum_runsOfWeakAscents_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ w : CatalanWord n, w.runsOfWeakAscents = (2 * n - 2).choose (n - 1) := by
  simp_rw [CatalanWord.runsOfWeakAscents_eq hn, CatalanWord.descents_eq_factorCount_DDU]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_catalanWord,
    smul_eq_mul, mul_one,
    Equiv.sum_comp (catalanWordEquivDyck n) (fun p ↦ factorCount [D, D, U] p.1.toList),
    ← card_markedDyckPath_eq_sum n [D, D, U]]
  rcases lt_or_ge n 3 with hlt | hge
  · rw [card_markedDyckPath_DDU_of_lt hlt, add_zero]
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [catalan_eq_centralBinom_div]; decide
    · have : n = 2 := by omega
      subst this; rw [catalan_eq_centralBinom_div]; decide
  · rw [card_markedDyckPath_DDU hge, add_comm]
    exact (choose_two_sub_two_eq_add_catalan hge).symm

/-! ### Section 2.3 Remarks: Bargraph Exterior Corners and Narayana Totals -/

/-- Step alphabet of the upper boundary of a bargraph: `up = (0, 1)`, `down = (0, -1)`,
`horiz = (1, 0)`. -/
inductive BargraphStep : Type
  | up
  | down
  | horiz
  deriving DecidableEq, Repr

/-- Vertical step segment between adjacent bargraph column heights `a` and `b`. -/
def verticalStepSegment (a b : ℕ) : List BargraphStep :=
  if a < b then [BargraphStep.up] else List.replicate (a - b) BargraphStep.down

/-- Definitional characterization of `verticalStepSegment`. -/
theorem verticalStepSegment_def (a b : ℕ) :
    verticalStepSegment a b =
      if a < b then [BargraphStep.up] else List.replicate (a - b) BargraphStep.down := rfl

/-- Upper-boundary step sequence `bargraphSteps w` of the bargraph `b(w)` from `(0, 0)` to
`(n, 0)`. -/
def bargraphSteps {n : ℕ} (w : CatalanWord n) : List BargraphStep :=
  match n with
  | 0 => []
  | m + 1 =>
    [BargraphStep.up, BargraphStep.horiz] ++
      ((List.finRange m).map fun i ↦
        verticalStepSegment (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩) ++
          [BargraphStep.horiz]).flatten ++
      List.replicate (w ⟨m, by omega⟩) BargraphStep.down

/-- Definitional characterization of `bargraphSteps`. -/
theorem bargraphSteps_def {n : ℕ} (w : CatalanWord n) :
    bargraphSteps w = match n with
      | 0 => []
      | m + 1 =>
        [BargraphStep.up, BargraphStep.horiz] ++
          ((List.finRange m).map fun i ↦
            verticalStepSegment (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩) ++
              [BargraphStep.horiz]).flatten ++
          List.replicate (w ⟨m, by omega⟩) BargraphStep.down := by cases n <;> rfl

namespace CatalanWord

/-- Number of exterior corners of type `hu` (`[horiz, up]`) in the bargraph of `w`. -/
def cornersHU {n : ℕ} (w : CatalanWord n) : ℕ :=
  factorCount [BargraphStep.horiz, BargraphStep.up] (bargraphSteps w)

/-- Definitional characterization of `CatalanWord.cornersHU`. -/
theorem cornersHU_def {n : ℕ} (w : CatalanWord n) :
    w.cornersHU = factorCount [BargraphStep.horiz, BargraphStep.up] (bargraphSteps w) := rfl

/-- Number of exterior corners of type `dh` (`[down, horiz]`) in the bargraph of `w`. -/
def cornersDH {n : ℕ} (w : CatalanWord n) : ℕ :=
  factorCount [BargraphStep.down, BargraphStep.horiz] (bargraphSteps w)

/-- Definitional characterization of `CatalanWord.cornersDH`. -/
theorem cornersDH_def {n : ℕ} (w : CatalanWord n) :
    w.cornersDH = factorCount [BargraphStep.down, BargraphStep.horiz] (bargraphSteps w) := rfl

end CatalanWord

/-- Three-way case split on `verticalStepSegment` along adjacent entries of a Catalan word. -/
theorem verticalStepSegment_cases {n : ℕ} (w : CatalanWord n) {i : ℕ} (hi : i + 1 < n) :
    (w ⟨i, by omega⟩ < w ⟨i + 1, hi⟩ ∧
      verticalStepSegment (w ⟨i, by omega⟩) (w ⟨i + 1, hi⟩) = [BargraphStep.up]) ∨
    (w ⟨i, by omega⟩ = w ⟨i + 1, hi⟩ ∧
      verticalStepSegment (w ⟨i, by omega⟩) (w ⟨i + 1, hi⟩) = []) ∨
    (w ⟨i + 1, hi⟩ < w ⟨i, by omega⟩ ∧ ∃ d : ℕ,
      verticalStepSegment (w ⟨i, by omega⟩) (w ⟨i + 1, hi⟩) =
        List.replicate (d + 1) BargraphStep.down) := by
  have hs := w.step_le i hi
  simp only [verticalStepSegment]; split_ifs with hlt
  · exact Or.inl ⟨hlt, rfl⟩
  · by_cases heq : w ⟨i, by omega⟩ = w ⟨i + 1, hi⟩
    · exact Or.inr (Or.inl ⟨heq, by simp [heq]⟩)
    · refine Or.inr (Or.inr ⟨by omega, w ⟨i, by omega⟩ - w ⟨i + 1, hi⟩ - 1, ?_⟩); congr 1; omega

private theorem not_cons_prefix_cons {α : Type*} {a b : α} (hab : a ≠ b) (l₁ l₂ : List α) :
    ¬ (a :: l₁ <+: b :: l₂) := by
  rintro ⟨r, hr⟩; exact hab (List.cons.inj hr).1

/-- Predicate characterizing a valid vertical step block between consecutive bargraph columns. -/
def IsVertBlock (v : List BargraphStep) : Prop :=
  v = [BargraphStep.up] ∨ v = [] ∨ ∃ d : ℕ, v = List.replicate (d + 1) BargraphStep.down

/-- Suffix of `bargraphSteps w` following the initial `up` step. -/
def bargraphBody (vs : List (List BargraphStep)) (k : ℕ) : List BargraphStep :=
  BargraphStep.horiz :: ((vs.map (· ++ [BargraphStep.horiz])).flatten ++
    List.replicate k BargraphStep.down)

/-- Definitional characterization of `bargraphBody`. -/
theorem bargraphBody_def (vs : List (List BargraphStep)) (k : ℕ) :
    bargraphBody vs k =
      BargraphStep.horiz :: ((vs.map (· ++ [BargraphStep.horiz])).flatten ++
        List.replicate k BargraphStep.down) := rfl

private theorem factorCount_horiz_downs (k : ℕ) :
    factorCount [BargraphStep.horiz, BargraphStep.up]
        (BargraphStep.horiz :: List.replicate k BargraphStep.down) = 0 ∧
      factorCount [BargraphStep.down, BargraphStep.horiz]
        (BargraphStep.horiz :: List.replicate k BargraphStep.down) = 0 := by
  have hnot : ∀ m, ¬ ([BargraphStep.horiz] <+: List.replicate m BargraphStep.down) := by
    intro m; rintro ⟨r, hr⟩; cases m <;> cases hr
  have hrep : ∀ m, factorCount [BargraphStep.horiz, BargraphStep.up]
        (List.replicate m BargraphStep.down) = 0 ∧
      factorCount [BargraphStep.down, BargraphStep.horiz]
        (List.replicate m BargraphStep.down) = 0 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      cases m with
      | zero => simp [factorCount_cons]
      | succ m =>
        simp only [List.replicate_succ, factorCount_cons] at ih ⊢
        simp [hnot]; omega
  cases k with
  | zero => simp [factorCount_cons]
  | succ k =>
    have hk := hrep (k + 1)
    simp only [List.replicate_succ, factorCount_cons] at hk ⊢
    simp [hnot]; omega

/-- Exact counts of `hu` corners, `dh` corners, `horiz` steps, and `up` steps in `bargraphBody`. -/
theorem factorCount_bargraphBody (vs : List (List BargraphStep))
    (hvs : ∀ v ∈ vs, IsVertBlock v) (k : ℕ) :
    factorCount [BargraphStep.horiz, BargraphStep.up] (bargraphBody vs k) =
      vs.count [BargraphStep.up] ∧
    factorCount [BargraphStep.down, BargraphStep.horiz] (bargraphBody vs k) =
      (vs.filter (fun v ↦ v ≠ [BargraphStep.up] ∧ v ≠ [])).length ∧
    (bargraphBody vs k).count BargraphStep.horiz = 1 + vs.length ∧
    (bargraphBody vs k).count BargraphStep.up = vs.count [BargraphStep.up] := by
  induction vs with
  | nil =>
    exact ⟨(factorCount_horiz_downs k).1, (factorCount_horiz_downs k).2,
      by simp [bargraphBody, List.count_replicate], by simp [bargraphBody, List.count_replicate]⟩
  | cons v vs ih =>
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih fun u hu ↦ hvs u (List.mem_cons_of_mem _ hu)
    have hbody : bargraphBody (v :: vs) k = BargraphStep.horiz :: (v ++ bargraphBody vs k) := by
      simp [bargraphBody, List.append_assoc]
    rcases hvs v (List.mem_cons_self ..) with rfl | rfl | ⟨d, rfl⟩
    · rw [hbody, List.singleton_append, factorCount_cons, ite_eq_left (by simp),
        factorCount_cons, ite_eq_right (not_cons_prefix_cons (by decide) _ _), zero_add, ih1,
        factorCount_cons, ite_eq_right (not_cons_prefix_cons (by decide) _ _), zero_add,
        factorCount_cons, ite_eq_right (not_cons_prefix_cons (by decide) _ _), zero_add, ih2]
      simp [ih3, ih4, Nat.add_comm]
    · rw [hbody, List.nil_append, factorCount_cons,
        ite_eq_right (fun ⟨r, h⟩ ↦ by
          have := (List.cons.inj (List.cons.inj h).2).1; cases this), zero_add,
        factorCount_cons, ite_eq_right (not_cons_prefix_cons (by decide) _ _), zero_add,
        ih1, ih2]
      simp [ih3, ih4, Nat.add_comm]
    · have hdown : ∀ (m : ℕ) (r : List BargraphStep),
          factorCount [BargraphStep.horiz, BargraphStep.up]
            (List.replicate (m + 1) BargraphStep.down ++ r) =
          factorCount [BargraphStep.horiz, BargraphStep.up] r ∧
          factorCount [BargraphStep.down, BargraphStep.horiz]
            (List.replicate (m + 1) BargraphStep.down ++ r) =
          (if [BargraphStep.down, BargraphStep.horiz] <+: BargraphStep.down :: r then 1 else 0) +
            factorCount [BargraphStep.down, BargraphStep.horiz] r := by
        intro m r; induction m with
        | zero =>
          simp only [List.replicate, List.cons_append, List.nil_append]
          rw [factorCount_cons, ite_eq_right (not_cons_prefix_cons (by decide) _ _), zero_add,
            factorCount_cons]
          exact ⟨rfl, rfl⟩
        | succ m ihm =>
          rw [List.replicate_succ, List.cons_append, factorCount_cons,
            ite_eq_right (not_cons_prefix_cons (by decide) _ _), zero_add, ihm.1,
            factorCount_cons,
            ite_eq_right (fun ⟨t, h⟩ ↦ by
              have := (List.cons.inj (List.cons.inj h).2).1; cases this),
            zero_add, ihm.2]
          exact ⟨rfl, rfl⟩
      rw [hbody, factorCount_cons,
        ite_eq_right (fun ⟨t, h⟩ ↦ by
          have := (List.cons.inj (List.cons.inj h).2).1; cases this), zero_add,
        factorCount_cons, ite_eq_right (not_cons_prefix_cons (by decide) _ _), zero_add,
        (hdown d (bargraphBody vs k)).1, (hdown d (bargraphBody vs k)).2,
        ite_eq_left (by simp [bargraphBody]), ih1, ih2]
      simp [List.replicate_succ, ih3, ih4, Nat.add_comm, List.count_replicate]

private theorem length_filter_eq_sum_ite {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length = (l.map fun x ↦ if p x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons x t ih => cases hpx : p x <;> simp [hpx, ih, Nat.add_comm]

private theorem bargraphSteps_counts {n : ℕ} (w : CatalanWord n) :
    w.cornersHU = w.ascents ∧ w.cornersDH = w.descents := by
  cases n with
  | zero => simp [CatalanWord.cornersHU_def, CatalanWord.cornersDH_def, bargraphSteps_def,
      CatalanWord.ascents_def, CatalanWord.descents_def]
  | succ m =>
    let vs := (List.finRange m).map fun i ↦
      verticalStepSegment (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩)
    have hvs : ∀ v ∈ vs, IsVertBlock v := by
      intro v hv; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
      rcases verticalStepSegment_cases w (i := i.1) (by omega) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, d, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨d, h⟩)
    have hsteps : bargraphSteps w = BargraphStep.up :: bargraphBody vs (w ⟨m, by omega⟩) := by
      rw [bargraphSteps_def]; dsimp only [bargraphBody, vs]
      rw [List.map_map]; simp only [List.cons_append, List.nil_append]; rfl
    obtain ⟨hHU, hDH, _, _⟩ := factorCount_bargraphBody vs hvs (w ⟨m, by omega⟩)
    rw [CatalanWord.cornersHU_def, CatalanWord.cornersDH_def, hsteps, factorCount_cons,
      ite_eq_right (not_cons_prefix_cons (by decide) _ _), zero_add,
      factorCount_cons, ite_eq_right (not_cons_prefix_cons (by decide) _ _), zero_add, hHU, hDH]
    refine ⟨?_, ?_⟩
    · rw [CatalanWord.ascents_def, Finset.card_filter, List.count_eq_length_filter,
        length_filter_eq_sum_ite]; simp only [vs, List.map_map, Function.comp_def, beq_iff_eq]
      rw [← Fin.sum_ofFn, List.ofFn_eq_map]; congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      rcases verticalStepSegment_cases w (i := i.1) (by omega) with
        ⟨hlt, heq⟩ | ⟨h0, heq⟩ | ⟨hgt, _, heq⟩ <;> rw [heq]
      · simp; omega
      · simp; omega
      · simp [List.replicate_succ, show ¬ (w ⟨i.1, by omega⟩ < w ⟨i.1 + 1, by omega⟩) by omega]
    · rw [CatalanWord.descents_def, Finset.card_filter, length_filter_eq_sum_ite]
      simp only [vs, List.map_map, Function.comp_def, decide_eq_true_eq]
      rw [← Fin.sum_ofFn, List.ofFn_eq_map]; congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      rcases verticalStepSegment_cases w (i := i.1) (by omega) with
        ⟨hlt, heq⟩ | ⟨h0, heq⟩ | ⟨hgt, _, heq⟩ <;> rw [heq]
      · simp [show ¬ (w ⟨i.1 + 1, by omega⟩ < w ⟨i.1, by omega⟩) by omega]
      · simp [show ¬ (w ⟨i.1 + 1, by omega⟩ < w ⟨i.1, by omega⟩) by omega]
      · simp [List.replicate_succ, hgt]

/-- Exterior corners of type `hu` in `bargraphSteps w` equal the ascents of `w`. -/
theorem CatalanWord.cornersHU_eq_ascents {n : ℕ} (w : CatalanWord n) :
    w.cornersHU = w.ascents := (bargraphSteps_counts w).1

/-- Exterior corners of type `dh` in `bargraphSteps w` equal the descents of `w`. -/
theorem CatalanWord.cornersDH_eq_descents {n : ℕ} (w : CatalanWord n) :
    w.cornersDH = w.descents := (bargraphSteps_counts w).2

/-- Total number of `hu` exterior corners across `CatalanWord n` (`2 ≤ n`) equals
`(2 * n - 1).choose (n - 2)`. -/
theorem sum_cornersHU_eq {n : ℕ} (hn : 2 ≤ n) :
    ∑ w : CatalanWord n, w.cornersHU = (2 * n - 1).choose (n - 2) := by
  simp_rw [CatalanWord.cornersHU_eq_ascents, CatalanWord.ascents_eq_factorCount_UU]
  rw [Equiv.sum_comp (catalanWordEquivDyck n) (fun p ↦ factorCount [U, U] p.1.toList),
    ← card_markedDyckPath_eq_sum n [U, U]]
  exact card_markedDyckPath_UU hn

/-- Total number of `dh` exterior corners across `CatalanWord n` (`3 ≤ n`) equals
`(2 * n - 2).choose (n - 3)`. -/
theorem sum_cornersDH_eq {n : ℕ} (hn : 3 ≤ n) :
    ∑ w : CatalanWord n, w.cornersDH = (2 * n - 2).choose (n - 3) := by
  simp_rw [CatalanWord.cornersDH_eq_descents, CatalanWord.descents_eq_factorCount_DDU]
  rw [Equiv.sum_comp (catalanWordEquivDyck n) (fun p ↦ factorCount [D, D, U] p.1.toList),
    ← card_markedDyckPath_eq_sum n [D, D, U]]
  exact card_markedDyckPath_DDU hn

private theorem factorCount_DU_list (l : List DyckStep) :
    factorCount [D, U] l =
      (if [D, U] <+: l then 1 else 0) + factorCount [D, D, U] l + factorCount [U, D, U] l := by
  induction l with
  | nil => simp
  | cons s t ih => cases s with
    | U =>
      have hp : ([U, D, U] <+: U :: t) ↔ ([D, U] <+: t) :=
        ⟨fun ⟨r, h⟩ ↦ ⟨r, (List.cons.inj h).2⟩, fun ⟨r, h⟩ ↦ ⟨r, congrArg (U :: ·) h⟩⟩
      rw [factorCount_cons, ite_eq_right (not_cons_prefix_cons (by decide) [U] t), zero_add, ih,
        factorCount_cons [D, D, U], ite_eq_right (not_cons_prefix_cons (by decide) [D, U] t),
        zero_add, factorCount_cons [U, D, U], if_congr hp rfl rfl]; omega
    | D =>
      have hp : ([D, D, U] <+: D :: t) ↔ ([D, U] <+: t) :=
        ⟨fun ⟨r, h⟩ ↦ ⟨r, (List.cons.inj h).2⟩, fun ⟨r, h⟩ ↦ ⟨r, congrArg (D :: ·) h⟩⟩
      rw [factorCount_cons, ih, factorCount_cons [D, D, U],
        factorCount_cons [U, D, U],
        ite_eq_right (not_cons_prefix_cons (by decide : U ≠ D) [D, U] t),
        zero_add, if_congr hp rfl rfl]; omega

private theorem factorCount_UD_sub_DU (l : List DyckStep) :
    factorCount [U, D] l + (if l.head? = some D then 1 else 0) =
      factorCount [D, U] l + (if l.getLast? = some D then 1 else 0) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih => cases l with
    | nil => simp
    | cons s₁ t₁ => cases t₁ with
      | nil => cases s₁ <;> simp [factorCount_cons]
      | cons s₂ t₂ =>
        have hih := ih (s₂ :: t₂).length (by simp [← hn]) (s₂ :: t₂) rfl
        have hlast : (s₁ :: s₂ :: t₂).getLast? = (s₂ :: t₂).getLast? := by simp
        cases s₁ <;> cases s₂ <;>
          simp only [factorCount_cons, List.cons_prefix_cons, List.nil_prefix, and_self,
            reduceCtorEq, and_false, false_and, ↓reduceIte, zero_add, List.head?_cons,
            Option.some.injEq, hlast] at hih ⊢ <;> omega

/-- Translation of `1 + w.descents + w.levels` to valleys (`du`) in `catalanWordEquivDyck n w`. -/
theorem one_add_descents_add_levels_eq {n : ℕ} (w : CatalanWord n) :
    1 + w.descents + w.levels = 1 + factorCount [D, U] (catalanWordEquivDyck n w).1.toList := by
  rw [CatalanWord.descents_eq_factorCount_DDU, CatalanWord.levels_eq_factorCount_UDU,
    factorCount_DU_list]
  have hnot : ¬ ([D, U] <+: (catalanWordEquivDyck n w).1.toList) := by
    rintro ⟨r, hr⟩
    have h0 := ((isDyckList_def _).mp (isDyckList_toList (catalanWordEquivDyck n w).1)).2 1
    rw [← hr] at h0; simp [dyckHeight_def] at h0
  rw [ite_eq_right hnot, zero_add]; omega

/-- In any nonempty Dyck word (`1 ≤ p.semilength`), `1 + (# du) = (# ud)`. -/
theorem one_add_factorCount_DU_eq_factorCount_UD {n : ℕ} (hn : 1 ≤ n)
    (p : {p : DyckWord // p.semilength = n}) :
    1 + factorCount [D, U] p.1.toList = factorCount [U, D] p.1.toList := by
  have hp_ne := dyckWord_ne_zero_of_semilength_pos (by omega : 1 ≤ p.1.semilength)
  have hhead : p.1.toList.head? ≠ some D := by
    rw [List.head?_eq_some_head (DyckWord.toList_ne_nil.mpr hp_ne),
      DyckWord.head_eq_U p.1 (DyckWord.toList_ne_nil.mpr hp_ne)]; decide
  have hlast : p.1.toList.getLast? = some D := by
    rw [List.getLast?_eq_getLast_of_ne_nil (DyckWord.toList_ne_nil.mpr hp_ne),
      dyckWord_getLast_eq_D hp_ne]
  have h := factorCount_UD_sub_DU p.1.toList
  rw [ite_eq_right hhead, ite_eq_left hlast] at h; omega

/-- Total number of runs of strict ascents across `CatalanWord n` (`1 ≤ n`) equals
`(2 * n - 1).choose n`. -/
theorem sum_runsOfAscents_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ w : CatalanWord n, w.runsOfAscents = (2 * n - 1).choose n := by
  have hper (w : CatalanWord n) :
      w.runsOfAscents = factorCount [U, D] (catalanWordEquivDyck n w).1.toList := by
    rw [CatalanWord.runsOfAscents_eq hn, one_add_descents_add_levels_eq,
      one_add_factorCount_DU_eq_factorCount_UD hn]
  simp_rw [hper]
  rw [Equiv.sum_comp (catalanWordEquivDyck n) (fun p ↦ factorCount [U, D] p.1.toList),
    ← card_markedDyckPath_eq_sum n [U, D]]
  have heq : Fintype.card {w : StepPath (2 * n - 1) (-1) // minPrefixHeight w.1 ≤ -1} =
      Fintype.card (StepPath (2 * n - 1) (-1)) :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun w ↦ by
      have := minPrefixHeight_le_dyckHeight w.1; rw [w.2.2] at this; omega)
  rw [Fintype.card_congr (markedDyckPathEquivLeftmostMin n 0 [U, D] (by simp; omega) (by simp)
      fun x ↦ x.dyckHeight_left_nonneg),
    show 2 * n - ([U, D] : List DyckStep).length + 1 = 2 * n - 1 by simp; omega,
    show dyckHeight [U, D] - 1 = (-1 : ℤ) by simp [dyckHeight_def],
    show -((0 : ℕ) : ℤ) - 1 = -1 by omega, heq,
    card_stepPath_eq_choose_down (by simp; omega) ⟨n, by omega⟩,
    show (((2 * n - 1 : ℕ) : ℤ) - (-1)).toNat / 2 = n by omega]

/-- Total number of runs of weak descents across `CatalanWord n` (`1 ≤ n`) equals
`(2 * n - 1).choose n`. -/
theorem sum_runsOfWeakDescents_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ w : CatalanWord n, w.runsOfWeakDescents = (2 * n - 1).choose n := by
  simp_rw [CatalanWord.runsOfWeakDescents_eq hn, CatalanWord.ascents_eq_factorCount_UU]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_catalanWord,
    smul_eq_mul, mul_one,
    Equiv.sum_comp (catalanWordEquivDyck n) (fun p ↦ factorCount [U, U] p.1.toList),
    ← card_markedDyckPath_eq_sum n [U, U]]
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [card_markedDyckPath_UU_of_lt (by omega), catalan_eq_centralBinom_div]; decide
  · rw [card_markedDyckPath_UU hgt]
    have hw := centralBinom_eq_weakasce1 hgt
    have hpas1 := choose_sub_add_choose_eq (a := 2 * n - 1) (b := n - 1) (by omega) (by omega)
    rw [show 2 * n - 1 - 1 = 2 * n - 2 by omega, show n - 1 - 1 = n - 2 by omega] at hpas1
    have hpas2 := choose_sub_add_choose_eq (a := 2 * n) (b := n) (by omega) (by omega)
    have hsym : (2 * n - 1).choose n = (2 * n - 1).choose (n - 1) := by
      have h := Nat.choose_symm (n := 2 * n - 1) (k := n - 1) (by omega)
      rwa [show 2 * n - 1 - (n - 1) = n by omega] at h
    omega

end Papers.arxiv_2512_07008
