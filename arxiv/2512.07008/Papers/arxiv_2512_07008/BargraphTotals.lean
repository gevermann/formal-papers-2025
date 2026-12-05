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

public import Papers.arxiv_2512_07008.RunTotals

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Central

/-!
# Bargraph Semi-Perimeter and Area Totals (Table 1 Rows 9–10)

Combinatorial proofs of Table 1 Rows 9–10 from Mark Shattuck, *"Combinatorial proofs of totals of
some statistics on Catalan words"* (`arXiv:2512.07008v1`, Section 4, `Comb_proofs.tex`, lines 96–98
and 260–300):

- **Bargraph semi-perimeter (Section 4.1, lines 264–283)**: Eq. `(10)`
  (`CatalanWord.bargraphSemiPerimeter_eq`), Eq. `(11)` (`choose_two_mul_add_one_eq`),
  `two_dvd_choose_sub_centralBinom`, and Table 1 Row 9 (`sum_bargraphSemiPerimeter_eq`).
- **Bargraph area (Section 4.2, lines 284–300)**: `CatalanWord.bargraphArea_eq_upStepHeightSum`,
  the area bijection (`areaBijection`), `card_negHeightStepPath`,
  `two_dvd_four_pow_sub_centralBinom`, and Table 1 Row 10 (`sum_bargraphArea_eq`).

## Main declarations

- `Papers.arxiv_2512_07008.CatalanWord.bargraphSemiPerimeter`, `choose_two_mul_add_one_eq`,
  `two_dvd_choose_sub_centralBinom`, `sum_bargraphSemiPerimeter_eq`.
- `Papers.arxiv_2512_07008.CatalanWord.bargraphArea`, `upStepHeightSum`,
  `CatalanWord.bargraphArea_eq_upStepHeightSum`, `MarkedDyckUpWithChoice`, `NegHeightStepPath`,
  `splitFirstHit`, `areaBijection`, `card_negHeightStepPath`,
  `two_dvd_four_pow_sub_centralBinom`, `sum_bargraphArea_eq`.

## Source correspondence (`arXiv:2512.07008v1`, `Comb_proofs.tex`)

- Table 1 Row 9 & Section 4.1 (lines 96, 264–283; Eq. `(10)` `\eqref{semie1}`, Eq. `(11)`
  `\eqref{semie2}`): `CatalanWord.bargraphSemiPerimeter`, `CatalanWord.bargraphSemiPerimeter_eq`,
  `choose_two_mul_add_one_eq`, `two_dvd_choose_sub_centralBinom`, `sum_bargraphSemiPerimeter_eq`.
- Table 1 Row 10 & Section 4.2 (lines 98, 284–300; Eq. `(12)` `\eqref{areae1}`, Eq. `(13)`
  `\eqref{areae2}`): `CatalanWord.bargraphArea`, `upStepHeightSum`,
  `CatalanWord.bargraphArea_eq_upStepHeightSum`, `MarkedDyckUpWithChoice`, `NegHeightStepPath`,
  `areaBijection`, `card_negHeightStepPath`, `two_dvd_four_pow_sub_centralBinom`,
  `sum_bargraphArea_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset
open Combinatorics
open DyckStep (U D)

namespace Papers.arxiv_2512_07008

/-! ### Section 4.1: Bargraph Semi-Perimeter and Table 1 Row 9 -/

private theorem not_cons_prefix_cons {α : Type*} {a b : α} (hab : a ≠ b) (l₁ l₂ : List α) :
    ¬ (a :: l₁ <+: b :: l₂) := by
  rintro ⟨r, hr⟩; exact hab (List.cons.inj hr).1

private theorem choose_sub_add_choose_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a - 1).choose (b - 1) + (a - 1).choose b = a.choose b := by
  rw [show a = (a - 1) + 1 by omega, show b = (b - 1) + 1 by omega]
  exact (Nat.choose_succ_succ (a - 1) (b - 1)).symm

namespace CatalanWord

/-- Semi-perimeter of the bargraph `b(w)`: half the total perimeter of `b(w)` including its
bottom edge of length `n` along the `x`-axis (`0` when `n = 0`). -/
def bargraphSemiPerimeter {n : ℕ} (w : CatalanWord n) : ℕ :=
  (n + (bargraphSteps w).length) / 2

/-- Definitional characterization of `CatalanWord.bargraphSemiPerimeter`. -/
theorem bargraphSemiPerimeter_def {n : ℕ} (w : CatalanWord n) :
    w.bargraphSemiPerimeter = (n + (bargraphSteps w).length) / 2 := rfl

end CatalanWord

private theorem bargraphSteps_up_eq_down {n : ℕ} (w : CatalanWord n) :
    (bargraphSteps w).count BargraphStep.up = (bargraphSteps w).count BargraphStep.down := by
  cases n with
  | zero => simp [bargraphSteps_def]
  | succ m =>
    have hnet : ∀ k (hk : k ≤ m),
        let segs := ((List.finRange k).map fun i : Fin k ↦
          verticalStepSegment (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩) ++
            [BargraphStep.horiz]).flatten
        1 + (segs.count BargraphStep.up : ℤ) - (segs.count BargraphStep.down : ℤ) =
          (w ⟨k, by omega⟩ : ℤ) := by
      intro k; induction k with
      | zero =>
        intro hk; dsimp only; rw [List.finRange_zero, List.map_nil, List.flatten_nil]
        have hw0 : w ⟨0, by omega⟩ = 1 := w.first_eq_one (by omega)
        change (1 : ℤ) + 0 - 0 = (w ⟨0, by omega⟩ : ℤ); omega
      | succ k ih =>
        intro hk; obtain hprev := ih (Nat.le_of_succ_le hk)
        have hrange : List.finRange (k + 1) =
            (List.finRange k).map Fin.castSucc ++ [Fin.last k] := List.finRange_succ_last
        dsimp only at hprev ⊢; rw [hrange, List.map_append, List.flatten_append,
          List.count_append, List.count_append, List.map_map]
        have hmap : ((List.finRange k).map ((fun i : Fin (k + 1) ↦
            verticalStepSegment (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩) ++
              [BargraphStep.horiz]) ∘ Fin.castSucc)).flatten =
            ((List.finRange k).map fun i : Fin k ↦
              verticalStepSegment (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩) ++
                [BargraphStep.horiz]).flatten := rfl
        rw [hmap]; simp only [List.map_singleton, List.flatten_singleton, List.count_append,
          Fin.val_last]
        rcases verticalStepSegment_cases w (i := k) (by omega) with
          ⟨hlt, heq⟩ | ⟨h0, heq⟩ | ⟨hgt, _, heq⟩
        · have hs := w.step_le k (by omega); rw [heq]; simp; omega
        · rw [heq]; simp; omega
        · have hsub : verticalStepSegment (w ⟨k, by omega⟩) (w ⟨k + 1, by omega⟩) =
              List.replicate (w ⟨k, by omega⟩ - w ⟨k + 1, by omega⟩) BargraphStep.down := by
            rw [verticalStepSegment_def,
              ite_eq_right (show ¬ (w ⟨k, by omega⟩ < w ⟨k + 1, by omega⟩) by omega)]
          rw [hsub, List.count_replicate, List.count_replicate]; simp; omega
    have hfull := hnet m le_rfl
    simp [bargraphSteps_def, List.count_append, List.count_replicate] at hfull ⊢
    omega

/-- Semi-perimeter identity: for `1 ≤ n`, `w.bargraphSemiPerimeter = n + 1 + w.ascents`. -/
theorem CatalanWord.bargraphSemiPerimeter_eq {n : ℕ} (hn : 1 ≤ n) (w : CatalanWord n) :
    w.bargraphSemiPerimeter = n + 1 + w.ascents := by
  cases n with
  | zero => omega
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
      rw [bargraphSteps_def, bargraphBody_def]; dsimp only [vs]
      rw [List.map_map]; simp only [List.cons_append, List.nil_append]; rfl
    obtain ⟨_, _, hH, hU⟩ := factorCount_bargraphBody vs hvs (w ⟨m, by omega⟩)
    have hlen : ∀ l : List BargraphStep,
        l.length =
          l.count BargraphStep.horiz + l.count BargraphStep.up + l.count BargraphStep.down := by
      intro l; induction l with | nil => rfl | cons s _ ih => cases s <;> simp <;> omega
    have hUD := bargraphSteps_up_eq_down w
    rw [hsteps, List.count_cons_self,
      List.count_cons_of_ne (by decide : BargraphStep.up ≠ BargraphStep.down)] at hUD
    have hHU := w.cornersHU_eq_ascents
    rw [CatalanWord.cornersHU_def, hsteps, factorCount_cons,
      ite_eq_right (not_cons_prefix_cons (by decide) _ _), zero_add,
      (factorCount_bargraphBody vs hvs (w ⟨m, by omega⟩)).1] at hHU
    rw [CatalanWord.bargraphSemiPerimeter_def, hsteps, List.length_cons, hlen, hH, hU]
    have hvs_len : vs.length = m := by simp [vs]
    omega

/-- Binomial identity: for `1 ≤ n`,
`(2 * n + 1).choose n = 2 * (2 * n).choose (n - 1) + catalan n`. -/
theorem choose_two_mul_add_one_eq {n : ℕ} (hn : 1 ≤ n) :
    (2 * n + 1).choose n = 2 * (2 * n).choose (n - 1) + catalan n := by
  let eSplit : StepPath (2 * n + 1) 1 ≃ StepPath (2 * n) 2 ⊕ StepPath (2 * n) 0 :=
    { toFun := fun p ↦
        have hne : p.1 ≠ [] := fun h0 ↦ by have := p.2.1; rw [h0] at this; simp at this
        have happ := List.dropLast_append_getLast hne
        match hs : p.1.getLast hne with
        | D => Sum.inl ⟨p.1.dropLast, by have := p.2.1; simp [this], by
            have hd := p.2.2; rw [← happ, hs, dyckHeight_append, dyckHeight_cons_D,
              dyckHeight_nil] at hd; omega⟩
        | U => Sum.inr ⟨p.1.dropLast, by have := p.2.1; simp [this], by
            have hd := p.2.2; rw [← happ, hs, dyckHeight_append, dyckHeight_cons_U,
              dyckHeight_nil] at hd; omega⟩
      invFun := fun s ↦ match s with
        | Sum.inl q => ⟨q.1 ++ [D], by simp [q.2.1], by simp [dyckHeight_append, q.2.2]⟩
        | Sum.inr q => ⟨q.1 ++ [U], by simp [q.2.1], by simp [dyckHeight_append, q.2.2]⟩
      left_inv := fun p ↦ by
        apply Subtype.ext; dsimp only
        have hne : p.1 ≠ [] := fun h0 ↦ by have := p.2.1; rw [h0] at this; simp at this
        have happ := List.dropLast_append_getLast hne
        split <;> rename_i q hs
        · split at hs <;> rename_i hlast <;> cases hs
          dsimp only; rw [← hlast]; exact happ
        · split at hs <;> rename_i hlast <;> cases hs
          dsimp only; rw [← hlast]; exact happ
      right_inv := fun s ↦ by
        rcases s with q | q <;> dsimp only <;> split <;> rename_i hs
        · simp
        · rw [List.getLast_concat] at hs; cases hs
        · rw [List.getLast_concat] at hs; cases hs
        · simp }
  have hc := Fintype.card_congr eSplit
  rw [Fintype.card_sum, card_stepPath_eq_choose_down (b := 1) (by simp) ⟨n, by omega⟩,
    show (((2 * n + 1 : ℕ) : ℤ) - 1).toNat / 2 = n by omega,
    card_stepPath_eq_choose_down (b := 2) (by simp; omega) ⟨n - 1, by omega⟩,
    show (((2 * n : ℕ) : ℤ) - 2).toNat / 2 = n - 1 by omega,
    card_stepPath_eq_choose_down (b := 0) (by simp) ⟨n, by omega⟩,
    show (((2 * n : ℕ) : ℤ) - 0).toNat / 2 = n by omega] at hc
  have h0 : (2 * n).choose n = catalan n + (2 * n).choose (n - 1) := by
    have hball := card_stepPath_le_minPrefixHeight (a := 2 * n) (b := 0) (c := 0)
      (le_refl 0) (le_refl 0)
    have hle := card_stepPath_le_of_reflectBelow (a := 2 * n) (b := 0) (c := -1)
      (by omega) (by omega)
    rw [Fintype.card_congr (dyckWordSemilengthEquivStepPath n).symm,
      DyckWord.card_dyckWord_semilength_eq_catalan, show (2 : ℤ) * 0 - 2 - 0 = -2 by omega]
      at hball
    rw [show (2 : ℤ) * (-1) - 0 = -2 by omega] at hle
    rw [card_stepPath_eq_choose_down (b := 0) (by simp) ⟨n, by omega⟩,
      show (((2 * n : ℕ) : ℤ) - 0).toNat / 2 = n by omega,
      card_stepPath_eq_choose_down (b := -2) (by simp; omega) ⟨n + 1, by omega⟩,
      show (((2 * n : ℕ) : ℤ) - (-2)).toNat / 2 = n + 1 by omega] at hball hle
    have hsym : (2 * n).choose (n + 1) = (2 * n).choose (n - 1) := by
      have h := Nat.choose_symm (n := 2 * n) (k := n - 1) (by omega)
      rwa [show 2 * n - (n - 1) = n + 1 by omega] at h
    omega
  omega

private theorem two_mul_sum_bargraphSemiPerimeter {n : ℕ} (hn : 1 ≤ n) :
    2 * ∑ w : CatalanWord n, w.bargraphSemiPerimeter =
      (2 * n + 2).choose (n + 1) - (2 * n).choose n := by
  simp_rw [CatalanWord.bargraphSemiPerimeter_eq hn, CatalanWord.ascents_eq_factorCount_UU]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_catalanWord,
    smul_eq_mul, Equiv.sum_comp (catalanWordEquivDyck n) (fun p ↦ factorCount [U, U] p.1.toList),
    ← card_markedDyckPath_eq_sum n [U, U]]
  have hcat : (n + 1) * catalan n = (2 * n).choose n := by
    rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [card_markedDyckPath_UU_of_lt (by omega), catalan_eq_centralBinom_div]; decide
  · rw [card_markedDyckPath_UU hgt, Nat.mul_comm (catalan n), hcat]
    have hpas1 := choose_sub_add_choose_eq (a := 2 * n) (b := n - 1) (by omega) (by omega)
    rw [show n - 1 - 1 = n - 2 by omega] at hpas1
    have hpas2 := choose_sub_add_choose_eq (a := 2 * n) (b := n) (by omega) (by omega)
    have hsym1 : (2 * n - 1).choose n = (2 * n - 1).choose (n - 1) := by
      have h := Nat.choose_symm (n := 2 * n - 1) (k := n - 1) (by omega)
      rwa [show 2 * n - 1 - (n - 1) = n by omega] at h
    have hsym2 : (2 * n).choose (n + 1) = (2 * n).choose (n - 1) := by
      have h := Nat.choose_symm (n := 2 * n) (k := n - 1) (by omega)
      rwa [show 2 * n - (n - 1) = n + 1 by omega] at h
    have hpas3 := (Nat.choose_succ_succ (2 * n) (n - 1)).symm
    have hpas4 := (Nat.choose_succ_succ (2 * n) n).symm
    have hpas5 := (Nat.choose_succ_succ (2 * n + 1) n).symm
    simp only [Nat.succ_eq_add_one] at hpas3 hpas4 hpas5
    rw [show n - 1 + 1 = n by omega] at hpas3
    have h1 : (2 * n).choose (n - 1) = (2 * n - 1).choose (n - 2) + (2 * n - 1).choose n := by
      linarith
    have h2 : (2 * n).choose n = 2 * (2 * n - 1).choose n := by linarith
    have h3 : (2 * n + 1).choose n = (2 * n + 1).choose (n + 1) := by linarith
    have h4 : (2 * n + 2).choose (n + 1) = 2 * (2 * n + 1).choose n := by linarith
    omega

/-- Exact divisibility `2 ∣ (2 * n + 2).choose (n + 1) - (2 * n).choose n` (`1 ≤ n`). -/
theorem two_dvd_choose_sub_centralBinom {n : ℕ} (hn : 1 ≤ n) :
    2 ∣ (2 * n + 2).choose (n + 1) - (2 * n).choose n :=
  ⟨∑ w : CatalanWord n, w.bargraphSemiPerimeter, (two_mul_sum_bargraphSemiPerimeter hn).symm⟩

/-- Total bargraph semi-perimeter across `CatalanWord n` (`1 ≤ n`) equals
`((2 * n + 2).choose (n + 1) - (2 * n).choose n) / 2`. -/
theorem sum_bargraphSemiPerimeter_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ w : CatalanWord n, w.bargraphSemiPerimeter =
      ((2 * n + 2).choose (n + 1) - (2 * n).choose n) / 2 := by
  rw [← two_mul_sum_bargraphSemiPerimeter hn]; omega

/-! ### Section 4.2: Bargraph Area, Area Bijection, and Area Total -/

namespace CatalanWord

/-- First-quadrant area subtended by the bargraph `b(w)`, equal to the sum of all letters of `w`. -/
def bargraphArea {n : ℕ} (w : CatalanWord n) : ℕ := ∑ i : Fin n, w i

/-- Definitional characterization of `CatalanWord.bargraphArea`. -/
theorem bargraphArea_def {n : ℕ} (w : CatalanWord n) :
    w.bargraphArea = ∑ i : Fin n, w i := rfl

end CatalanWord

/-- Sum `φ(π)` of the final heights of all `U` steps in `l : List DyckStep` starting at `0`. -/
def upStepHeightSum (l : List DyckStep) : ℕ := (upStepFinalHeights l 0).sum

/-- Definitional characterization of `upStepHeightSum`. -/
theorem upStepHeightSum_def (l : List DyckStep) :
    upStepHeightSum l = (upStepFinalHeights l 0).sum := rfl

/-- Area of `w : CatalanWord n` equals `upStepHeightSum (catalanWordEquivDyck n w).1.toList`. -/
theorem CatalanWord.bargraphArea_eq_upStepHeightSum {n : ℕ} (w : CatalanWord n) :
    w.bargraphArea = upStepHeightSum (catalanWordEquivDyck n w).1.toList := by
  rw [CatalanWord.bargraphArea_def, upStepHeightSum_def,
    upStepFinalHeights_catalanWordEquivDyck, List.sum_ofFn]

/-- Marked Dyck paths `D_n^*` with a distinguished `U` step of final height
`m = (dyckHeight x.left).toNat + 1` and a choice `j ∈ {0, ..., m - 1}`. -/
@[ext] structure MarkedDyckUpWithChoice (n : ℕ) where
  /-- Underlying Dyck path of semilength `n` with a marked `U` step. -/
  path : MarkedDyckPath n [U]
  /-- Index `j < m` where `m = (dyckHeight path.left).toNat + 1` is the marked `U` height. -/
  choice : Fin ((dyckHeight path.left).toNat + 1)
  deriving DecidableEq

/-- Computable `Fintype` instance on `MarkedDyckUpWithChoice n`. -/
instance instFintypeMarkedDyckUpWithChoice (n : ℕ) : Fintype (MarkedDyckUpWithChoice n) :=
  Fintype.ofEquiv (Σ x : MarkedDyckPath n [U], Fin ((dyckHeight x.left).toNat + 1))
    ⟨fun s ↦ ⟨s.1, s.2⟩, fun y ↦ ⟨y.path, y.choice⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem sum_upStepFinalHeights_eq_filter (l : List DyckStep) (h : ℕ)
    (hneg : negDownCount (h : ℤ) l = 0) :
    (upStepFinalHeights l h).sum =
      ∑ i : Fin (l.length + 1),
        if [U] <+: l.drop i.1 then ((h : ℤ) + dyckHeight (l.take i.1)).toNat + 1 else 0 := by
  induction l generalizing h with
  | nil => simp
  | cons s t ih =>
    simp only [List.length_cons]; rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.drop_zero, List.take_zero, dyckHeight_nil, add_zero,
      Int.toNat_natCast, Fin.val_succ, List.drop_succ_cons]
    cases s with
    | U =>
      rw [negDownCount_cons_U, show (h : ℤ) + 1 = ((h + 1 : ℕ) : ℤ) by omega] at hneg
      rw [upStepFinalHeights_cons_U, List.sum_cons, ite_eq_left (by simp), ih (h + 1) hneg]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ if_congr Iff.rfl ?_ rfl
      rw [List.take_succ_cons, dyckHeight_cons_U]; congr 1; omega
    | D =>
      rw [negDownCount_cons_D] at hneg; split_ifs at hneg
      · omega
      · rw [zero_add, show (h : ℤ) - 1 = ((h - 1 : ℕ) : ℤ) by omega] at hneg
        rw [upStepFinalHeights_cons_D, ite_eq_right (by simp), zero_add, ih (h - 1) hneg]
        refine Finset.sum_congr rfl fun i _ ↦ if_congr Iff.rfl ?_ rfl
        rw [List.take_succ_cons, dyckHeight_cons_D]; congr 1; omega

private theorem card_markedDyckUpWithChoice_eq_sum (n : ℕ) :
    Fintype.card (MarkedDyckUpWithChoice n) =
      ∑ p : {p : DyckWord // p.semilength = n}, upStepHeightSum p.1.toList := by
  let e : MarkedDyckUpWithChoice n ≃
      Σ x : MarkedDyckPath n [U], Fin ((dyckHeight x.left).toNat + 1) :=
    ⟨fun y ↦ ⟨y.path, y.choice⟩, fun s ↦ ⟨s.1, s.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  rw [← Equiv.sum_comp (markedDyckPathEquivSigma n [U]).symm
      (fun x ↦ (dyckHeight x.left).toNat + 1), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [markedDyckPathEquivSigma_symm_apply_left]
  rw [upStepHeightSum_def, sum_upStepFinalHeights_eq_filter p.1.toList 0
      ((isDyckList_iff_negDownCount_eq_zero _).mp (isDyckList_toList p.1)).2]
  simp only [Nat.cast_zero, zero_add]
  rw [← Finset.sum_filter,
    ← Finset.sum_subtype (Finset.univ.filter fun i : Fin (p.1.toList.length + 1) ↦
      [U] <+: p.1.toList.drop i.1) (fun _ ↦ by simp) (fun i ↦
      (dyckHeight (p.1.toList.take i.1)).toNat + 1)]

/-- Unrestricted lattice paths `L_n` of length `2 * n` ending strictly below the `x`-axis. -/
abbrev NegHeightStepPath (n : ℕ) : Type :=
  {w : List DyckStep // w.length = 2 * n ∧ dyckHeight w < 0}

/-- Computable `Fintype` instance on `NegHeightStepPath n`. -/
scoped instance instFintypeNegHeightStepPath (n : ℕ) : Fintype (NegHeightStepPath n) :=
  Fintype.ofEquiv {v : Fin (2 * n) → Bool //
      dyckHeight ((List.ofFn v).map staircaseToDyckStep) < 0}
    { toFun := fun v ↦ ⟨(List.ofFn v.1).map staircaseToDyckStep, by simp, v.2⟩
      invFun := fun p ↦ ⟨fun i ↦ dyckToStaircaseStep (p.1[i.1]'(by have := p.2.1; omega)), by
        have hl : (List.ofFn fun i : Fin (2 * n) ↦ dyckToStaircaseStep
            (p.1[i.1]'(by have := p.2.1; omega))).map staircaseToDyckStep = p.1 :=
          List.ext_getElem (by simp [p.2.1]) fun j _ _ ↦ by simp
        rw [hl]; exact p.2.2⟩
      left_inv := fun v ↦ Subtype.ext (funext fun i ↦ by simp)
      right_inv := fun p ↦ Subtype.ext (List.ext_getElem (by simp [p.2.1]) fun j _ _ ↦ by simp) }

/-- Splits `l : List DyckStep` at the first vertex attaining signed height `c : ℤ`. -/
def splitFirstHit (c : ℤ) : List DyckStep → List DyckStep × List DyckStep
  | [] => ([], [])
  | U :: t =>
    if c = 0 then ([], U :: t)
    else let p := splitFirstHit (c - 1) t; (U :: p.1, p.2)
  | D :: t =>
    if c = 0 then ([], D :: t)
    else let p := splitFirstHit (c + 1) t; (D :: p.1, p.2)

/-- Definitional characterization of `splitFirstHit`. -/
theorem splitFirstHit_def (c : ℤ) (l : List DyckStep) :
    splitFirstHit c l = match l with
      | [] => ([], [])
      | U :: t => if c = 0 then ([], U :: t)
          else let p := splitFirstHit (c - 1) t; (U :: p.1, p.2)
      | D :: t => if c = 0 then ([], D :: t)
          else let p := splitFirstHit (c + 1) t; (D :: p.1, p.2) := by
  cases l with | nil => rfl | cons s _ => cases s <;> rfl

@[simp] private theorem splitFirstHit_zero (l : List DyckStep) : splitFirstHit 0 l = ([], l) := by
  cases l with | nil => rfl | cons s _ => cases s <;> rfl

private theorem splitFirstHit_append_eq (c : ℤ) (l : List DyckStep) :
    (splitFirstHit c l).1 ++ (splitFirstHit c l).2 = l := by
  induction l generalizing c with
  | nil => rfl
  | cons s t ih => cases s <;> simp only [splitFirstHit] <;> split_ifs <;> simp [ih]

private theorem dyckHeight_splitFirstHit_fst {c : ℤ} {l : List DyckStep} (hc : c ≤ 0)
    (hmin : minPrefixHeight l ≤ c) : dyckHeight (splitFirstHit c l).1 = c := by
  induction l generalizing c with
  | nil => simp [splitFirstHit_def] at hmin ⊢; omega
  | cons s t ih =>
    by_cases hc0 : c = 0
    · subst hc0; simp
    · cases s with
      | U =>
        simp only [minPrefixHeight_cons_U] at hmin
        simp only [splitFirstHit, hc0, ↓reduceIte, dyckHeight_cons_U]
        rw [ih (by omega) (by omega)]; omega
      | D =>
        simp only [minPrefixHeight_cons_D] at hmin
        simp only [splitFirstHit, hc0, ↓reduceIte, dyckHeight_cons_D]
        rw [ih (by omega) (by omega)]; omega

private theorem lt_dyckHeight_take_splitFirstHit_fst {c : ℤ} {l : List DyckStep} (hc : c ≤ 0)
    (hmin : minPrefixHeight l ≤ c) {i : ℕ} (hi : i < (splitFirstHit c l).1.length) :
    c < dyckHeight ((splitFirstHit c l).1.take i) := by
  induction l generalizing c i with
  | nil => simp [splitFirstHit] at hi
  | cons s t ih =>
    by_cases hc0 : c = 0
    · subst hc0; simp only [splitFirstHit_zero, List.length_nil] at hi; omega
    · cases s with
      | U =>
        simp only [minPrefixHeight_cons_U] at hmin
        simp only [splitFirstHit, hc0, ↓reduceIte, List.length_cons] at hi ⊢
        cases i with | zero => simp; omega | succ j =>
          have hj := ih (by omega) (by omega) (Nat.lt_of_succ_lt_succ hi)
          simp only [List.take_succ_cons, dyckHeight_cons_U]; omega
      | D =>
        simp only [minPrefixHeight_cons_D] at hmin
        simp only [splitFirstHit, hc0, ↓reduceIte, List.length_cons] at hi ⊢
        cases i with | zero => simp; omega | succ j =>
          have hj := ih (by omega) (by omega) (Nat.lt_of_succ_lt_succ hi)
          simp only [List.take_succ_cons, dyckHeight_cons_D]; omega

private theorem exists_eq_append_D_splitFirstHit {c : ℤ} {l : List DyckStep} (hc : c < 0)
    (hmin : minPrefixHeight l ≤ c) :
    ∃ u : List DyckStep, (splitFirstHit c l).1 = u ++ [D] := by
  induction l generalizing c with
  | nil => simp at hmin; omega
  | cons s t ih =>
    have hc0 : c ≠ 0 := by omega
    cases s with
    | U =>
      simp only [minPrefixHeight_cons_U] at hmin
      obtain ⟨u, hu⟩ := ih (c := c - 1) (by omega) (by omega)
      exact ⟨U :: u, by simp [splitFirstHit, hc0, hu]⟩
    | D =>
      by_cases hc1 : c = -1
      · subst hc1; exact ⟨[], by simp [splitFirstHit]⟩
      · simp only [minPrefixHeight_cons_D] at hmin
        obtain ⟨u, hu⟩ := ih (c := c + 1) (by omega) (by omega)
        exact ⟨D :: u, by simp [splitFirstHit, hc0, hu]⟩

private theorem splitFirstHit_neg_spec {c : ℤ} {l : List DyckStep} (hc : c < 0)
    (hmin : minPrefixHeight l ≤ c) :
    l = (splitFirstHit c l).1.dropLast ++ [D] ++ (splitFirstHit c l).2 ∧
    dyckHeight (splitFirstHit c l).1.dropLast = c + 1 ∧
    c + 1 ≤ minPrefixHeight (splitFirstHit c l).1.dropLast := by
  obtain ⟨A', hA'⟩ := exists_eq_append_D_splitFirstHit hc hmin
  have hdrop : (splitFirstHit c l).1.dropLast = A' := by rw [hA', List.dropLast_concat]
  have hf := dyckHeight_splitFirstHit_fst hc.le hmin
  rw [hA', dyckHeight_append, dyckHeight_cons_D, dyckHeight_nil] at hf
  have happ : A' ++ [D] ++ (splitFirstHit c l).2 = l := by
    have := splitFirstHit_append_eq c l; simpa [hA', List.append_assoc] using this
  rw [hdrop]; refine ⟨happ.symm, by omega, le_minPrefixHeight_iff.mpr fun i ↦ ?_⟩
  by_cases hi : i < A'.length
  · have hlt := lt_dyckHeight_take_splitFirstHit_fst hc.le hmin (i := i) (by simp [hA']; omega)
    rw [hA', List.take_append_of_le_length hi.le] at hlt; omega
  · rw [List.take_of_length_le (by omega)]; omega

private theorem splitFirstHit_eq_of_spec {c : ℤ} {l l₁ l₂ : List DyckStep} (hc : c ≤ 0)
    (hl : l = l₁ ++ l₂) (hd : dyckHeight l₁ = c)
    (h₁ : ∀ i < l₁.length, c < dyckHeight (l₁.take i)) :
    splitFirstHit c l = (l₁, l₂) := by
  have hmin : minPrefixHeight l ≤ c :=
    (minPrefixHeight_le_iff_exists hc).mpr ⟨l₁.length, by simp [hl], by
      rw [hl, List.take_append_of_le_length le_rfl, List.take_length, hd]⟩
  have happ : (splitFirstHit c l).1 ++ (splitFirstHit c l).2 = l₁ ++ l₂ := by
    rw [splitFirstHit_append_eq, hl]
  have hlen : (splitFirstHit c l).1.length = l₁.length := by
    rcases lt_trichotomy (splitFirstHit c l).1.length l₁.length with hlt | heq | hgt
    · have ht := congrArg (fun x ↦ dyckHeight (x.take (splitFirstHit c l).1.length)) happ
      rw [List.take_append_of_le_length le_rfl, List.take_length,
        List.take_append_of_le_length hlt.le, dyckHeight_splitFirstHit_fst hc hmin] at ht
      exact absurd ht (h₁ _ hlt).ne
    · exact heq
    · have ht := congrArg (fun x ↦ dyckHeight (x.take l₁.length)) happ
      rw [List.take_append_of_le_length hgt.le, List.take_append_of_le_length le_rfl,
        List.take_length, hd] at ht
      have hstrict := lt_dyckHeight_take_splitFirstHit_fst hc hmin hgt
      rw [ht] at hstrict; exact absurd rfl hstrict.ne
  obtain ⟨e₁, e₂⟩ := List.append_inj happ hlen
  exact Prod.ext e₁ e₂

private theorem area_forward_props {n : ℕ} (y : MarkedDyckUpWithChoice n) :
    y.path.right = (splitFirstHit (-(y.choice.1 : ℤ) - 1) y.path.right).1.dropLast ++ [D] ++
      (splitFirstHit (-(y.choice.1 : ℤ) - 1) y.path.right).2 ∧
    dyckHeight (splitFirstHit (-(y.choice.1 : ℤ) - 1) y.path.right).1.dropLast =
      -(y.choice.1 : ℤ) ∧
    -(y.choice.1 : ℤ) ≤
      minPrefixHeight (splitFirstHit (-(y.choice.1 : ℤ) - 1) y.path.right).1.dropLast ∧
    dyckHeight (splitFirstHit (-(y.choice.1 : ℤ) - 1) y.path.right).2 =
      (y.choice.1 : ℤ) - dyckHeight y.path.left ∧
    minPrefixHeight (splitFirstHit (-(y.choice.1 : ℤ) - 1) y.path.right).2 =
      dyckHeight (splitFirstHit (-(y.choice.1 : ℤ) - 1) y.path.right).2 := by
  obtain ⟨htot, hm_all⟩ := isDyckList_iff_minPrefixHeight.mp y.path.isDyck
  simp only [dyckHeight_append, dyckHeight_cons_U, dyckHeight_nil,
    minPrefixHeight_append, minPrefixHeight_cons_U, minPrefixHeight_nil] at htot hm_all
  have hl_nn := y.path.dyckHeight_left_nonneg
  have htoNat : ((dyckHeight y.path.left).toNat : ℤ) = dyckHeight y.path.left :=
    Int.toNat_of_nonneg hl_nn
  have hm_l := minPrefixHeight_le_zero y.path.left
  have hj_lt : (y.choice.1 : ℤ) < dyckHeight y.path.left + 1 := by
    have hlt := Int.ofNat_lt.mpr y.choice.isLt
    push_cast [htoNat] at hlt; exact hlt
  have h1 := (le_min_iff.mp hm_all.ge).2
  have hr_le := minPrefixHeight_le_dyckHeight y.path.right
  have hmin_r : minPrefixHeight y.path.right ≤ -(y.choice.1 : ℤ) - 1 := by omega
  obtain ⟨happ, hAdy, hAmin⟩ := splitFirstHit_neg_spec (c := -(y.choice.1 : ℤ) - 1)
    (l := y.path.right) (by omega) hmin_r
  have hγ_dy : dyckHeight (splitFirstHit (-(y.choice.1 : ℤ) - 1) y.path.right).2 =
      (y.choice.1 : ℤ) - dyckHeight y.path.left := by
    have h := htot; rw [happ, dyckHeight_append, dyckHeight_append, dyckHeight_cons_D,
      dyckHeight_nil] at h; omega
  refine ⟨happ, by omega, by omega, hγ_dy, le_antisymm (minPrefixHeight_le_dyckHeight _) ?_⟩
  · have hm := hm_all; rw [happ, minPrefixHeight_append, minPrefixHeight_append,
      minPrefixHeight_cons_D, minPrefixHeight_nil, dyckHeight_append, dyckHeight_cons_D,
      dyckHeight_nil] at hm
    have hm1 : 0 ≤ dyckHeight y.path.left + 1 +
        min (min (minPrefixHeight (splitFirstHit (-(y.choice.1 : ℤ) - 1) y.path.right).1.dropLast)
          (dyckHeight (splitFirstHit (-(y.choice.1 : ℤ) - 1) y.path.right).1.dropLast +
            min 0 (0 - 1)))
        (dyckHeight (splitFirstHit (-(y.choice.1 : ℤ) - 1) y.path.right).1.dropLast + (0 - 1) +
          minPrefixHeight (splitFirstHit (-(y.choice.1 : ℤ) - 1) y.path.right).2) := by
      have := (le_min_iff.mp hm.ge).2; omega
    have hmin_r2 := min_le_right
      (min (minPrefixHeight (splitFirstHit (-(y.choice.1 : ℤ) - 1) y.path.right).1.dropLast)
        (dyckHeight (splitFirstHit (-(y.choice.1 : ℤ) - 1) y.path.right).1.dropLast +
          min 0 (0 - 1)))
      (dyckHeight (splitFirstHit (-(y.choice.1 : ℤ) - 1) y.path.right).1.dropLast + (0 - 1) +
        minPrefixHeight (splitFirstHit (-(y.choice.1 : ℤ) - 1) y.path.right).2)
    omega

private theorem area_backward_props {n : ℕ} (w : NegHeightStepPath n) :
    let j : ℕ := ((-dyckHeight w.1).toNat - 2) / 2
    let sp1 := splitFirstHit (-(j : ℤ) - 1) w.1
    let sp2 := splitLeftmostMin sp1.2
    let R_α := sp2.1.dropLast
    let m : ℕ := (-minPrefixHeight sp1.2).toNat
    w.1 = sp1.1.dropLast ++ [D] ++ R_α ++ [D] ++ sp2.2 ∧
    j < m ∧ (dyckHeight (mirrorList R_α)).toNat + 1 = m ∧
    dyckHeight sp1.1.dropLast = -(j : ℤ) ∧ -(j : ℤ) ≤ minPrefixHeight sp1.1.dropLast ∧
    dyckHeight R_α = -((m : ℤ) - 1) ∧ dyckHeight R_α ≤ minPrefixHeight R_α ∧
    dyckHeight sp2.2 = (m : ℤ) - (j : ℤ) - 1 ∧ minPrefixHeight sp2.2 = 0 := by
  have hlen := w.2.1; have hneg := w.2.2
  have hev : Even (dyckHeight w.1) := by
    have h := congrArg (fun x : ℕ ↦ (x : ℤ)) (count_U_add_count_D w.1)
    rw [hlen] at h; push_cast at h; rw [dyckHeight_def]
    refine ⟨(w.1.count U : ℤ) - (n : ℤ), by omega⟩
  obtain ⟨k, hk⟩ := hev
  set j : ℕ := ((-dyckHeight w.1).toNat - 2) / 2
  have hj_eq : dyckHeight w.1 = -2 * (j : ℤ) - 2 := by omega
  have hmin1 : minPrefixHeight w.1 ≤ -(j : ℤ) - 1 := by
    have := minPrefixHeight_le_dyckHeight w.1; omega
  obtain ⟨happ1, hAdy, hAmin⟩ := splitFirstHit_neg_spec (c := -(j : ℤ) - 1) (l := w.1)
    (by omega) hmin1
  have hrem_dy : dyckHeight (splitFirstHit (-(j : ℤ) - 1) w.1).2 = -(j : ℤ) - 1 := by
    have h := hj_eq; rw [happ1, dyckHeight_append, dyckHeight_append, dyckHeight_cons_D,
      dyckHeight_nil] at h; omega
  have hrem_min : minPrefixHeight (splitFirstHit (-(j : ℤ) - 1) w.1).2 ≤ -(j : ℤ) - 1 := by
    have := minPrefixHeight_le_dyckHeight (splitFirstHit (-(j : ℤ) - 1) w.1).2; omega
  set m : ℕ := (-minPrefixHeight (splitFirstHit (-(j : ℤ) - 1) w.1).2).toNat
  have hm_eq : minPrefixHeight (splitFirstHit (-(j : ℤ) - 1) w.1).2 = -(m : ℤ) := by omega
  obtain ⟨R', hR'⟩ := exists_eq_append_D_of_minPrefixHeight_lt_zero
    (l := (splitFirstHit (-(j : ℤ) - 1) w.1).2) (by omega)
  have hdrop2 : (splitLeftmostMin (splitFirstHit (-(j : ℤ) - 1) w.1).2).1.dropLast = R' := by
    rw [hR', List.dropLast_concat]
  have hf2 := dyckHeight_splitLeftmostMin_fst (splitFirstHit (-(j : ℤ) - 1) w.1).2
  rw [hR', dyckHeight_append, dyckHeight_cons_D, dyckHeight_nil] at hf2
  have happ2 : R' ++ [D] ++ (splitLeftmostMin (splitFirstHit (-(j : ℤ) - 1) w.1).2).2 =
      (splitFirstHit (-(j : ℤ) - 1) w.1).2 := by
    have := splitLeftmostMin_append_eq (splitFirstHit (-(j : ℤ) - 1) w.1).2
    simpa [hR', List.append_assoc] using this
  dsimp only [m] at *
  rw [hdrop2]
  refine ⟨?_, by omega, by rw [dyckHeight_mirrorList]; omega, by omega, by omega,
    by omega, le_minPrefixHeight_iff.mpr fun i ↦ ?_, ?_,
    le_antisymm (minPrefixHeight_le_zero _) (zero_le_minPrefixHeight_splitLeftmostMin_snd _)⟩
  · conv_lhs => rw [happ1, ← happ2]
    simp [List.append_assoc]
  · by_cases hi : i < R'.length
    · have hlt := lt_dyckHeight_take_splitLeftmostMin_fst (splitFirstHit (-(j : ℤ) - 1) w.1).2
        (i := i) (by simp [hR']; omega)
      rw [hR', List.take_append_of_le_length hi.le] at hlt; omega
    · rw [List.take_of_length_le (by omega)]
  · have h := hrem_dy; rw [← happ2, dyckHeight_append, dyckHeight_append, dyckHeight_cons_D,
      dyckHeight_nil] at h; omega

/-- Bijection `MarkedDyckUpWithChoice n ≃ NegHeightStepPath n` mapping marked Dyck paths with
choice `j < m` to `2n`-step lattice paths ending at height `-2j - 2 < 0`. -/
def areaBijection (n : ℕ) : MarkedDyckUpWithChoice n ≃ NegHeightStepPath n where
  toFun y :=
    let sp := splitFirstHit (-(y.choice.1 : ℤ) - 1) y.path.right
    ⟨sp.1.dropLast ++ [D] ++ mirrorList y.path.left ++ [D] ++ mirrorList sp.2, by
      obtain ⟨hR, _⟩ := area_forward_props y
      have hlen := y.path.length_eq; rw [hR] at hlen
      dsimp only [sp]
      simp only [List.length_append, List.length_cons, List.length_nil, mirrorList_length]
        at hlen ⊢; omega, by
      obtain ⟨_, hA, _, hγ, _⟩ := area_forward_props y
      dsimp only [sp]
      simp only [dyckHeight_append, dyckHeight_cons_D, dyckHeight_nil, dyckHeight_mirrorList]
      omega⟩
  invFun w :=
    let j : ℕ := ((-dyckHeight w.1).toNat - 2) / 2
    let sp1 := splitFirstHit (-(j : ℤ) - 1) w.1
    let sp2 := splitLeftmostMin sp1.2
    let α := mirrorList sp2.1.dropLast
    let β := sp1.1.dropLast ++ [D] ++ mirrorList sp2.2
    ⟨⟨α, β, by
        obtain ⟨_, _, _, hA_dy, hA_min, hR_dy, hR_min, hS_dy, hS_min⟩ := area_backward_props w
        refine isDyckList_iff_minPrefixHeight.mpr ⟨?_, ?_⟩
        · dsimp only [α, β, sp1, sp2, j]
          simp only [dyckHeight_append, dyckHeight_cons_U, dyckHeight_cons_D,
            dyckHeight_nil, dyckHeight_mirrorList]; omega
        · dsimp only [α, β, sp1, sp2, j]
          simp only [minPrefixHeight_append, minPrefixHeight_cons_U, minPrefixHeight_cons_D,
            minPrefixHeight_nil, minPrefixHeight_mirrorList, dyckHeight_append, dyckHeight_cons_U,
            dyckHeight_cons_D, dyckHeight_nil, dyckHeight_mirrorList, min_def]
          split_ifs <;> omega, by
        obtain ⟨hw, _⟩ := area_backward_props w
        have hlen := w.2.1; rw [hw] at hlen
        dsimp only [α, β, sp1, sp2, j]
        simp only [List.length_append, List.length_cons, List.length_nil, mirrorList_length]
          at hlen ⊢; omega⟩,
      ⟨j, by
        obtain ⟨_, hjm, hm_eq, _⟩ := area_backward_props w
        dsimp only [α, sp2, sp1, j] at hm_eq ⊢; omega⟩⟩
  left_inv y := by
    obtain ⟨hR, hA_dy, hA_min, hγ_dy, hγ_min⟩ := area_forward_props y
    obtain ⟨_, hm_all⟩ := isDyckList_iff_minPrefixHeight.mp y.path.isDyck
    simp only [minPrefixHeight_append, minPrefixHeight_cons_U, minPrefixHeight_nil] at hm_all
    have hm_l : minPrefixHeight y.path.left = 0 := by
      have := minPrefixHeight_le_zero y.path.left; omega
    have hl_nn := y.path.dyckHeight_left_nonneg
    have htoNat : ((dyckHeight y.path.left).toNat : ℤ) = dyckHeight y.path.left :=
      Int.toNat_of_nonneg hl_nn
    have hj_lt : (y.choice.1 : ℤ) < dyckHeight y.path.left + 1 := by
      have hlt := Int.ofNat_lt.mpr y.choice.isLt
      push_cast [htoNat] at hlt; exact hlt
    set c : ℤ := -(y.choice.1 : ℤ) - 1
    set A := (splitFirstHit c y.path.right).1.dropLast
    set γ := (splitFirstHit c y.path.right).2
    set out := A ++ [D] ++ mirrorList y.path.left ++ [D] ++ mirrorList γ
    have hout_dy : dyckHeight out = -2 * (y.choice.1 : ℤ) - 2 := by
      simp only [out, dyckHeight_append, dyckHeight_cons_D, dyckHeight_nil, dyckHeight_mirrorList]
      omega
    have hj_rec : ((-dyckHeight (A ++ [D] ++ mirrorList y.path.left ++ [D] ++
        mirrorList γ)).toNat - 2) / 2 = y.choice.1 := by
      change ((-dyckHeight out).toNat - 2) / 2 = y.choice.1; omega
    have hsp1 : splitFirstHit c out =
        (A ++ [D], mirrorList y.path.left ++ [D] ++ mirrorList γ) := by
      refine splitFirstHit_eq_of_spec (by omega) (by simp [out, List.append_assoc])
        (by simp [dyckHeight_append]; omega) fun i hi ↦ ?_
      simp only [List.length_append, List.length_singleton] at hi
      rw [List.take_append_of_le_length (by omega)]
      have := minPrefixHeight_le_dyckHeight_take A i; omega
    have hsp2 : splitLeftmostMin (mirrorList y.path.left ++ [D] ++ mirrorList γ) =
        (mirrorList y.path.left ++ [D], mirrorList γ) := by
      refine splitLeftmostMin_eq_of_spec rfl (fun i hi ↦ ?_) ?_
      · simp only [List.length_append, List.length_singleton] at hi
        rw [List.take_append_of_le_length (by omega), dyckHeight_append, dyckHeight_mirrorList]
        have hle := minPrefixHeight_le_dyckHeight_take (mirrorList y.path.left) i
        rw [minPrefixHeight_mirrorList, hm_l] at hle
        simp only [dyckHeight_cons_D, dyckHeight_nil]; omega
      · rw [minPrefixHeight_mirrorList, hγ_min, sub_self]
    have hleft : mirrorList (splitLeftmostMin (splitFirstHit
        (-(((((-dyckHeight out).toNat - 2) / 2 : ℕ) : ℤ)) - 1) out).2).1.dropLast =
        y.path.left := by
      rw [hj_rec, hsp1, hsp2]; simp
    have hright : (splitFirstHit
        (-(((((-dyckHeight out).toNat - 2) / 2 : ℕ) : ℤ)) - 1) out).1.dropLast ++ [D] ++
        mirrorList (splitLeftmostMin (splitFirstHit
          (-(((((-dyckHeight out).toNat - 2) / 2 : ℕ) : ℤ)) - 1) out).2).2 =
        y.path.right := by
      rw [hj_rec, hsp1, hsp2]; simp [hR]
    apply MarkedDyckUpWithChoice.ext
    · ext1
      · exact hleft
      · exact hright
    · refine (Fin.heq_ext_iff (congrArg
        (fun p : MarkedDyckPath n [U] ↦ (dyckHeight p.left).toNat + 1)
        (MarkedDyckPath.ext hleft hright))).mpr ?_
      dsimp only; exact hj_rec
  right_inv w := by
    obtain ⟨hw, _, _, hA_dy, hA_min, _, _, _, _⟩ := area_backward_props w
    set j : ℕ := ((-dyckHeight w.1).toNat - 2) / 2
    set c : ℤ := -(j : ℤ) - 1
    set A := (splitFirstHit c w.1).1.dropLast
    set S := (splitLeftmostMin (splitFirstHit c w.1).2).2
    have hsp_b : splitFirstHit c (A ++ [D] ++ mirrorList S) = (A ++ [D], mirrorList S) := by
      refine splitFirstHit_eq_of_spec (by omega) (by simp [List.append_assoc])
        (by simp [dyckHeight_append]; omega) fun i hi ↦ ?_
      simp only [List.length_append, List.length_singleton] at hi
      rw [List.take_append_of_le_length (by omega)]
      have := minPrefixHeight_le_dyckHeight_take A i; omega
    apply Subtype.ext; dsimp only [j, c, A, S]
    rw [hsp_b]; simp only [List.dropLast_concat, mirrorList_mirrorList]; exact hw.symm

private theorem four_pow_eq_centralBinom_add_two_mul_card (n : ℕ) :
    4 ^ n = (2 * n).choose n + 2 * Fintype.card (NegHeightStepPath n) := by
  have hrt : ∀ (l : List DyckStep) (hl : l.length = 2 * n),
      (List.ofFn fun i : Fin (2 * n) ↦ dyckToStaircaseStep (l[i.1]'(by omega))).map
        staircaseToDyckStep = l :=
    fun l hl ↦ List.ext_getElem (by simp [hl]) fun j _ _ ↦ by simp
  let eSplit : (Fin (2 * n) → Bool) ≃
      StepPath (2 * n) 0 ⊕ (NegHeightStepPath n ⊕ NegHeightStepPath n) :=
    { toFun := fun f ↦
        let l := (List.ofFn f).map staircaseToDyckStep
        if h0 : dyckHeight l = 0 then Sum.inl ⟨l, by simp [l], h0⟩
        else if hlt : dyckHeight l < 0 then Sum.inr (Sum.inl ⟨l, by simp [l], hlt⟩)
        else Sum.inr (Sum.inr ⟨l.map PaperLib.DyckStep.flip, by simp [l],
          by rw [dyckHeight_map_flip]; omega⟩)
      invFun := fun s ↦
        let l := match s with
          | Sum.inl p => p.1
          | Sum.inr (Sum.inl p) => p.1
          | Sum.inr (Sum.inr p) => p.1.map PaperLib.DyckStep.flip
        fun i ↦ dyckToStaircaseStep (l[i.1]'(by rcases s with p | p | p <;> simp [l, p.2.1]))
      left_inv := fun f ↦ funext fun i ↦ by dsimp only; split_ifs <;> simp
      right_inv := fun s ↦ by
        rcases s with p | p | p
        · have hl := hrt p.1 p.2.1
          dsimp only; rw [dite_eq_left (by simp only [hl]; exact p.2.2)]
          exact congrArg Sum.inl (Subtype.ext hl)
        · have hl := hrt p.1 p.2.1; have hne : dyckHeight p.1 ≠ 0 := by have := p.2.2; omega
          dsimp only; rw [dite_eq_right (by simp only [hl]; exact hne),
            dite_eq_left (by simp only [hl]; exact p.2.2)]
          exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext hl)
        · have hl := hrt (p.1.map PaperLib.DyckStep.flip) (by simp [p.2.1])
          have hpos : 0 < dyckHeight (p.1.map PaperLib.DyckStep.flip) := by
            rw [dyckHeight_map_flip]; have := p.2.2; omega
          dsimp only; rw [dite_eq_right (by simp only [hl]; omega),
            dite_eq_right (by simp only [hl]; omega)]
          apply congrArg (Sum.inr ∘ Sum.inr); apply Subtype.ext; dsimp only
          rw [hl]; simp [List.map_map, Function.comp_def] }
  have hcard := Fintype.card_congr eSplit
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul,
    Fintype.card_sum, Fintype.card_sum,
    card_stepPath_eq_choose_down (by simp) ⟨n, by omega⟩,
    show (((2 * n : ℕ) : ℤ) - 0).toNat / 2 = n by omega] at hcard
  change 4 ^ n = _ at hcard; omega

/-- Cardinality of `NegHeightStepPath n` (`|L_n| = (4 ^ n - (2 * n).choose n) / 2`). -/
theorem card_negHeightStepPath (n : ℕ) :
    Fintype.card (NegHeightStepPath n) = (4 ^ n - (2 * n).choose n) / 2 := by
  have h := four_pow_eq_centralBinom_add_two_mul_card n; omega

/-- Exact divisibility `2 ∣ 4 ^ n - (2 * n).choose n` for all `n : ℕ`. -/
theorem two_dvd_four_pow_sub_centralBinom (n : ℕ) :
    2 ∣ 4 ^ n - (2 * n).choose n :=
  ⟨Fintype.card (NegHeightStepPath n), by
    have h := four_pow_eq_centralBinom_add_two_mul_card n; omega⟩

/-- Total bargraph area across `CatalanWord n` equals `(4 ^ n - (2 * n).choose n) / 2` for all
`n : ℕ`. -/
theorem sum_bargraphArea_eq (n : ℕ) :
    ∑ w : CatalanWord n, w.bargraphArea = (4 ^ n - (2 * n).choose n) / 2 := by
  simp_rw [CatalanWord.bargraphArea_eq_upStepHeightSum]
  rw [Equiv.sum_comp (catalanWordEquivDyck n) (fun p ↦ upStepHeightSum p.1.toList),
    ← card_markedDyckUpWithChoice_eq_sum, Fintype.card_congr (areaBijection n),
    card_negHeightStepPath]

end Papers.arxiv_2512_07008
