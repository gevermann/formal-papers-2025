module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Kaur and M. Rana, "Partitions with unique
   largest part and their generating functions", arXiv:2506.11447 (v1),
   https://arxiv.org/abs/2506.11447v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Partition
public import Mathlib.RingTheory.PowerSeries.Expand
public import Papers.arxiv_2506_11447.Basic
public import Papers.arxiv_2506_11447.FormalQSeriesBridge

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Papers.arxiv_2506_11447.Peeling

/-!
# Formal Power Series Generating Functions for Partitions with Unique Largest Part

Formal `R⟦X⟧` generating functions over commutative rings `R` for `\Lambda`-partitions and their
five restricted variants `\Lambda_d`, `\Lambda_o`, `\Lambda_{od}`, `\Lambda_3`, and `\Lambda_6`
(Theorems 1–4 and the repaired Theorems 5–6), proved via `PowerSeries.expand` and Euler infinite
products under standard Lean axioms.

## Main declarations

- Formal `PowerSeries` series and coefficient APIs over `[CommRing R]`:
  - `Papers.arxiv_2506_11447.uniqueLargestSeries`,
    `Papers.arxiv_2506_11447.uniqueLargestDistinctSeries`,
    `Papers.arxiv_2506_11447.uniqueLargestOddSeries`,
    `Papers.arxiv_2506_11447.uniqueLargestOddDistinctSeries`,
    `Papers.arxiv_2506_11447.uniqueLargestModThreeDistinctSeries`,
    `Papers.arxiv_2506_11447.uniqueLargestModSixSeries`, with `_def`, `coeff_*`, and
    `constantCoeff_*` lemmas.
- `PowerSeries.expand 2` generating identities:
  - `Papers.arxiv_2506_11447.uniqueLargestSeries_eq_expand_sub`,
    `Papers.arxiv_2506_11447.uniqueLargestDistinctSeries_eq_expand_sub`,
    `Papers.arxiv_2506_11447.uniqueLargestOddSeries_eq_expand_sub`,
    `Papers.arxiv_2506_11447.uniqueLargestOddDistinctSeries_eq_expand_sub`,
    `Papers.arxiv_2506_11447.uniqueLargestModThreeDistinctSeries_eq_expand_sub`,
    `Papers.arxiv_2506_11447.uniqueLargestModSixSeries_eq_expand_sub`.
- Infinite `tprod` identities over `[CommRing R] [TopologicalSpace R] [T2Space R]`:
  - `Papers.arxiv_2506_11447.uniqueLargestSeries_eq_tprod_sub`,
    `Papers.arxiv_2506_11447.uniqueLargestDistinctSeries_eq_tprod_sub`,
    `Papers.arxiv_2506_11447.uniqueLargestOddSeries_eq_tprod_sub`,
    `Papers.arxiv_2506_11447.uniqueLargestOddDistinctSeries_eq_tprod_sub`,
    `Papers.arxiv_2506_11447.uniqueLargestModThreeDistinctSeries_eq_tprod_sub`,
    `Papers.arxiv_2506_11447.uniqueLargestModSixSeries_eq_tprod_sub`.

## Source correspondence

Source file: `JIS.tex` (`arXiv:2506.11447v1`):

- `\label{theorem1}` (lines 64–67, 99–108): `uniqueLargestSeries_eq_expand_sub`,
  `uniqueLargestSeries_eq_tprod_sub`.
- `\label{theorem2}` (lines 75–78, 109–123): `uniqueLargestDistinctSeries_eq_expand_sub`,
  `uniqueLargestDistinctSeries_eq_tprod_sub`.
- `\label{theorem3}` (lines 79–82, 124–141): `uniqueLargestOddSeries_eq_expand_sub`,
  `uniqueLargestOddSeries_eq_tprod_sub`.
- `\label{theorem3a}` (lines 83–86, 142–158): `uniqueLargestOddDistinctSeries_eq_expand_sub`,
  `uniqueLargestOddDistinctSeries_eq_tprod_sub`.
- `\label{theorem4}` (lines 89–92, 189–202; repaired with `- 1`):
  `uniqueLargestModThreeDistinctSeries_eq_expand_sub`,
  `uniqueLargestModThreeDistinctSeries_eq_tprod_sub`.
- `\label{theorem5}` (lines 94–97, 204–220; repaired with `- 1`):
  `uniqueLargestModSixSeries_eq_expand_sub`, `uniqueLargestModSixSeries_eq_tprod_sub`.

## Formalization Notes

- In `\label{theorem4}` (lines 91, 200–201) and `\label{theorem5}` (lines 96, 219), the source
  omits `- 1` because `dp_3(0) = p_6(0) = 1` is dropped when rewriting `\sum_{n ≥ 1}` as the
  infinite product starting at `n = 0`. Both the `expand` and `tprod` formal theorems here include
  `- 1`.
-/

@[expose] public section

namespace Papers.arxiv_2506_11447

open Nat.Partition PaperLib.Nat.Partition
open scoped Finset PowerSeries PowerSeries.WithPiTopology

section FormalPowerSeries

variable (R : Type*) [CommRing R]

/-- Formal generating series `\sum_{n ≥ 0} \rho(n) X^n` over `R`. -/
noncomputable def uniqueLargestSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (uniqueLargestCount n : R)

/-- Definitional expansion of `uniqueLargestSeries`. -/
theorem uniqueLargestSeries_def :
    uniqueLargestSeries R = PowerSeries.mk fun n ↦ (uniqueLargestCount n : R) :=
  rfl

/-- Coefficient evaluation for `uniqueLargestSeries`. -/
@[simp, grind =]
theorem coeff_uniqueLargestSeries (n : ℕ) :
    (uniqueLargestSeries R).coeff n = (uniqueLargestCount n : R) :=
  PowerSeries.coeff_mk n _

/-- Formal generating series `\sum_{n ≥ 0} \rho_d(n) X^n` over `R`. -/
noncomputable def uniqueLargestDistinctSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (uniqueLargestDistinctCount n : R)

/-- Definitional expansion of `uniqueLargestDistinctSeries`. -/
theorem uniqueLargestDistinctSeries_def :
    uniqueLargestDistinctSeries R = PowerSeries.mk fun n ↦ (uniqueLargestDistinctCount n : R) :=
  rfl

/-- Coefficient evaluation for `uniqueLargestDistinctSeries`. -/
@[simp, grind =]
theorem coeff_uniqueLargestDistinctSeries (n : ℕ) :
    (uniqueLargestDistinctSeries R).coeff n = (uniqueLargestDistinctCount n : R) :=
  PowerSeries.coeff_mk n _

/-- Formal generating series `\sum_{n ≥ 0} \rho_o(n) X^n` over `R`. -/
noncomputable def uniqueLargestOddSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (uniqueLargestOddCount n : R)

/-- Definitional expansion of `uniqueLargestOddSeries`. -/
theorem uniqueLargestOddSeries_def :
    uniqueLargestOddSeries R = PowerSeries.mk fun n ↦ (uniqueLargestOddCount n : R) :=
  rfl

/-- Coefficient evaluation for `uniqueLargestOddSeries`. -/
@[simp, grind =]
theorem coeff_uniqueLargestOddSeries (n : ℕ) :
    (uniqueLargestOddSeries R).coeff n = (uniqueLargestOddCount n : R) :=
  PowerSeries.coeff_mk n _

/-- Formal generating series `\sum_{n ≥ 0} \rho_{od}(n) X^n` over `R`. -/
noncomputable def uniqueLargestOddDistinctSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (uniqueLargestOddDistinctCount n : R)

/-- Definitional expansion of `uniqueLargestOddDistinctSeries`. -/
theorem uniqueLargestOddDistinctSeries_def :
    uniqueLargestOddDistinctSeries R =
      PowerSeries.mk fun n ↦ (uniqueLargestOddDistinctCount n : R) :=
  rfl

/-- Coefficient evaluation for `uniqueLargestOddDistinctSeries`. -/
@[simp, grind =]
theorem coeff_uniqueLargestOddDistinctSeries (n : ℕ) :
    (uniqueLargestOddDistinctSeries R).coeff n = (uniqueLargestOddDistinctCount n : R) :=
  PowerSeries.coeff_mk n _

/-- Formal generating series `\sum_{n ≥ 0} \rho_3(n) X^n` over `R`. -/
noncomputable def uniqueLargestModThreeDistinctSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (uniqueLargestModThreeDistinctCount n : R)

/-- Definitional expansion of `uniqueLargestModThreeDistinctSeries`. -/
theorem uniqueLargestModThreeDistinctSeries_def :
    uniqueLargestModThreeDistinctSeries R =
      PowerSeries.mk fun n ↦ (uniqueLargestModThreeDistinctCount n : R) :=
  rfl

/-- Coefficient evaluation for `uniqueLargestModThreeDistinctSeries`. -/
@[simp, grind =]
theorem coeff_uniqueLargestModThreeDistinctSeries (n : ℕ) :
    (uniqueLargestModThreeDistinctSeries R).coeff n =
      (uniqueLargestModThreeDistinctCount n : R) :=
  PowerSeries.coeff_mk n _

/-- Formal generating series `\sum_{n ≥ 0} \rho_6(n) X^n` over `R`. -/
noncomputable def uniqueLargestModSixSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (uniqueLargestModSixCount n : R)

/-- Definitional expansion of `uniqueLargestModSixSeries`. -/
theorem uniqueLargestModSixSeries_def :
    uniqueLargestModSixSeries R = PowerSeries.mk fun n ↦ (uniqueLargestModSixCount n : R) :=
  rfl

/-- Coefficient evaluation for `uniqueLargestModSixSeries`. -/
@[simp, grind =]
theorem coeff_uniqueLargestModSixSeries (n : ℕ) :
    (uniqueLargestModSixSeries R).coeff n = (uniqueLargestModSixCount n : R) :=
  PowerSeries.coeff_mk n _

private lemma expand_two_of_odd_zero {f : R⟦X⟧} {g : R⟦X⟧}
    (hodd : ∀ m, f.coeff (2 * m + 1) = 0)
    (heven : ∀ m, f.coeff (2 * m) = g.coeff m) :
    f = PowerSeries.expand 2 (NeZero.ne 2) g := by
  ext n
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [heven, PowerSeries.coeff_expand_mul]
  · rw [hodd, PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by omega)]

private lemma coeff_expand_one_sub_inv (k : ℕ) (hk : k ≠ 0) (n : ℕ) :
    (PowerSeries.expand k hk (PowerSeries.mk 1 : R⟦X⟧)).coeff n = if k ∣ n then 1 else 0 := by
  rw [PowerSeries.coeff_expand]
  simp

private lemma coeff_X_pow_mul_expand_one_sub_inv (a k : ℕ) (hk : k ≠ 0) (n : ℕ) :
    ((PowerSeries.X : R⟦X⟧) ^ a * PowerSeries.expand k hk (PowerSeries.mk 1 : R⟦X⟧)).coeff n =
      if a ≤ n ∧ k ∣ (n - a) then 1 else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · simp [coeff_expand_one_sub_inv, h2.2]
  · simp [coeff_expand_one_sub_inv, show ¬ k ∣ n - a from fun hd ↦ h2 ⟨h1, hd⟩]
  · exact absurd h2.1 h1
  · rfl

private lemma expand_two_X_pow_mul_expand_one_sub_inv (a k : ℕ) (hk : k ≠ 0) :
    (PowerSeries.X : R⟦X⟧) ^ (2 * a) *
        PowerSeries.expand (2 * k) (mul_ne_zero two_ne_zero hk) (PowerSeries.mk 1 : R⟦X⟧) =
      PowerSeries.expand 2 (NeZero.ne 2)
        ((PowerSeries.X : R⟦X⟧) ^ a * PowerSeries.expand k hk (PowerSeries.mk 1 : R⟦X⟧)) := by
  rw [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul, mul_comm 2 a]
  congr 1
  ext n
  rw [PowerSeries.coeff_expand, PowerSeries.coeff_expand]
  split_ifs with h1 h2 h2
  · simp [PowerSeries.coeff_expand, show k ∣ n / 2 from (Nat.dvd_div_iff_mul_dvd h2).mpr h1]
  · exact absurd (dvd_trans (dvd_mul_right 2 k) h1) h2
  · simp [PowerSeries.coeff_expand, show ¬ k ∣ n / 2 from fun hdiv ↦ h1 (by
      calc 2 * k ∣ 2 * (n / 2) := Nat.mul_dvd_mul_left 2 hdiv
        _ = n := Nat.mul_div_cancel' h2)]
  · rfl

/-- Constant coefficient of `uniqueLargestSeries R` is `0`. -/
@[simp]
theorem constantCoeff_uniqueLargestSeries :
    PowerSeries.constantCoeff (uniqueLargestSeries R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_uniqueLargestSeries,
    uniqueLargestCount_zero, Nat.cast_zero]

/-- Constant coefficient of `uniqueLargestDistinctSeries R` is `0`. -/
@[simp]
theorem constantCoeff_uniqueLargestDistinctSeries :
    PowerSeries.constantCoeff (uniqueLargestDistinctSeries R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_uniqueLargestDistinctSeries,
    uniqueLargestDistinctCount_zero, Nat.cast_zero]

/-- Constant coefficient of `uniqueLargestOddSeries R` is `0`. -/
@[simp]
theorem constantCoeff_uniqueLargestOddSeries :
    PowerSeries.constantCoeff (uniqueLargestOddSeries R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_uniqueLargestOddSeries,
    uniqueLargestOddCount_zero, Nat.cast_zero]

/-- Constant coefficient of `uniqueLargestOddDistinctSeries R` is `0`. -/
@[simp]
theorem constantCoeff_uniqueLargestOddDistinctSeries :
    PowerSeries.constantCoeff (uniqueLargestOddDistinctSeries R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_uniqueLargestOddDistinctSeries,
    uniqueLargestOddDistinctCount_zero, Nat.cast_zero]

/-- Constant coefficient of `uniqueLargestModThreeDistinctSeries R` is `0`. -/
@[simp]
theorem constantCoeff_uniqueLargestModThreeDistinctSeries :
    PowerSeries.constantCoeff (uniqueLargestModThreeDistinctSeries R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_uniqueLargestModThreeDistinctSeries,
    uniqueLargestModThreeDistinctCount_zero, Nat.cast_zero]

/-- Constant coefficient of `uniqueLargestModSixSeries R` is `0`. -/
@[simp]
theorem constantCoeff_uniqueLargestModSixSeries :
    PowerSeries.constantCoeff (uniqueLargestModSixSeries R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_uniqueLargestModSixSeries,
    uniqueLargestModSixCount_zero, Nat.cast_zero]

/-- Formal generating-series identity for `\Lambda`-partitions over any commutative ring `R`:
`uniqueLargestSeries R = (X^2; X^2)_∞⁻¹ - (1 - X^2)⁻¹`. -/
theorem uniqueLargestSeries_eq_expand_sub :
    uniqueLargestSeries R =
      PowerSeries.expand 2 (NeZero.ne 2) (partitionSeries R) -
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.mk 1 : R⟦X⟧) := by
  rw [← map_sub]
  refine expand_two_of_odd_zero R (fun m ↦ by simp) (fun m ↦ ?_)
  rw [coeff_uniqueLargestSeries, natCast_uniqueLargestCount_two_mul R m, map_sub,
    coeff_partitionSeries, PowerSeries.coeff_mk, Pi.one_apply]

/-- Formal generating-series identity for `\Lambda_d`-partitions over any commutative ring `R`:
`uniqueLargestDistinctSeries R = (-X^2; X^2)_∞ - (1 - X^2)⁻¹`. -/
theorem uniqueLargestDistinctSeries_eq_expand_sub :
    uniqueLargestDistinctSeries R =
      PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.mk fun m ↦ (#(distincts m) : R)) -
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.mk 1 : R⟦X⟧) := by
  rw [← map_sub]
  refine expand_two_of_odd_zero R (fun m ↦ by simp) (fun m ↦ ?_)
  rw [coeff_uniqueLargestDistinctSeries, natCast_uniqueLargestDistinctCount_two_mul R m, map_sub,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, Pi.one_apply]

private lemma odd_sub_series_eq_expand_two :
    (PowerSeries.X : R⟦X⟧) ^ 2 * PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.mk 1 : R⟦X⟧) + 1 =
      PowerSeries.expand 2 (NeZero.ne 2)
        (PowerSeries.mk fun m : ℕ ↦ if m = 0 ∨ Odd m then (1 : R) else 0) := by
  rw [show (PowerSeries.X : R⟦X⟧) ^ 2 *
      PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.mk 1 : R⟦X⟧) =
      PowerSeries.expand 2 (NeZero.ne 2)
        ((PowerSeries.X : R⟦X⟧) ^ 1 *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.mk 1 : R⟦X⟧)) from
      expand_two_X_pow_mul_expand_one_sub_inv R 1 2 (NeZero.ne 2),
    ← map_one (PowerSeries.expand 2 (NeZero.ne 2)), ← map_add]
  congr 1
  ext m
  rw [map_add, coeff_X_pow_mul_expand_one_sub_inv R 1 2 (NeZero.ne 2) m,
    PowerSeries.coeff_one, PowerSeries.coeff_mk]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hdvd : 1 ≤ m ∧ 2 ∣ m - 1 ↔ Odd m := by rw [Nat.odd_iff]; omega
    simp only [hm, ↓reduceIte, add_zero, false_or, hdvd]

/-- Formal generating-series identity for `\Lambda_o`-partitions over any commutative ring `R`:
`uniqueLargestOddSeries R = (X^2; X^4)_∞⁻¹ - X^2 / (1 - X^4) - 1`. -/
theorem uniqueLargestOddSeries_eq_expand_sub :
    uniqueLargestOddSeries R =
      PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.mk fun m ↦ (#(odds m) : R)) -
        (PowerSeries.X : R⟦X⟧) ^ 2 * PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.mk 1 : R⟦X⟧) -
        1 := by
  rw [sub_sub, add_comm _ 1, add_comm 1 _, odd_sub_series_eq_expand_two R, ← map_sub]
  refine expand_two_of_odd_zero R (fun m ↦ by simp) (fun m ↦ ?_)
  rw [coeff_uniqueLargestOddSeries, natCast_uniqueLargestOddCount_two_mul R m, map_sub,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]

/-- Formal generating-series identity for `\Lambda_{od}`-partitions over any commutative ring `R`:
`uniqueLargestOddDistinctSeries R = (-X^2; X^4)_∞ - X^2 / (1 - X^4) - 1`. -/
theorem uniqueLargestOddDistinctSeries_eq_expand_sub :
    uniqueLargestOddDistinctSeries R =
      PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.mk fun m ↦ (#(oddDistincts m) : R)) -
        (PowerSeries.X : R⟦X⟧) ^ 2 * PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.mk 1 : R⟦X⟧) -
        1 := by
  rw [sub_sub, odd_sub_series_eq_expand_two R, ← map_sub]
  refine expand_two_of_odd_zero R (fun m ↦ by simp) (fun m ↦ ?_)
  rw [coeff_uniqueLargestOddDistinctSeries, natCast_uniqueLargestOddDistinctCount_two_mul R m,
    map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

/-- Repaired formal generating-series identity for `\Lambda_3`-partitions over any commutative ring
`R`, including `- 1`. -/
theorem uniqueLargestModThreeDistinctSeries_eq_expand_sub :
    uniqueLargestModThreeDistinctSeries R =
      PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.mk fun m ↦ (#(modThreeDistincts m) : R)) -
        (PowerSeries.X : R⟦X⟧) ^ 2 * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.mk 1 : R⟦X⟧) +
        (PowerSeries.X : R⟦X⟧) ^ 6 * PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.mk 1 : R⟦X⟧) -
        1 := by
  have hsub :
      1 + (PowerSeries.X : R⟦X⟧) ^ 2 *
            PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.mk 1 : R⟦X⟧) -
          (PowerSeries.X : R⟦X⟧) ^ 6 *
            PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.mk 1 : R⟦X⟧) =
        PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.mk fun m : ℕ ↦ if m = 0 ∨ ¬ 3 ∣ m then (1 : R) else 0) := by
    rw [show (PowerSeries.X : R⟦X⟧) ^ 2 *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.mk 1 : R⟦X⟧) =
        PowerSeries.expand 2 (NeZero.ne 2)
          ((PowerSeries.X : R⟦X⟧) ^ 1 *
            PowerSeries.expand 1 one_ne_zero (PowerSeries.mk 1 : R⟦X⟧)) from
        expand_two_X_pow_mul_expand_one_sub_inv R 1 1 one_ne_zero,
      show (PowerSeries.X : R⟦X⟧) ^ 6 *
        PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.mk 1 : R⟦X⟧) =
        PowerSeries.expand 2 (NeZero.ne 2)
          ((PowerSeries.X : R⟦X⟧) ^ 3 *
            PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.mk 1 : R⟦X⟧)) from
        expand_two_X_pow_mul_expand_one_sub_inv R 3 3 (NeZero.ne 3),
      ← map_one (PowerSeries.expand 2 (NeZero.ne 2)), ← map_add, ← map_sub]
    congr 1
    ext m
    rw [map_sub, map_add, PowerSeries.coeff_one,
      coeff_X_pow_mul_expand_one_sub_inv R 1 1 one_ne_zero m,
      coeff_X_pow_mul_expand_one_sub_inv R 3 3 (NeZero.ne 3) m, PowerSeries.coeff_mk]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have h1 : 1 ≤ m ∧ 1 ∣ m - 1 := ⟨Nat.pos_of_ne_zero hm, one_dvd _⟩
      simp only [hm, ↓reduceIte, zero_add, h1, and_self, false_or]
      by_cases h3 : 3 ∣ m
      · have h3' : 3 ≤ m ∧ 3 ∣ m - 3 := ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h3, by omega⟩
        simp [h3, h3']
      · have h3' : ¬ (3 ≤ m ∧ 3 ∣ m - 3) := by
          intro ⟨hle, hd⟩
          have hd' : 3 ∣ (m - 3) + 3 := dvd_add hd (dvd_refl 3)
          rw [Nat.sub_add_cancel hle] at hd'
          exact h3 hd'
        simp only [h3, not_false_eq_true, ↓reduceIte, h3', sub_zero]
  rw [show PowerSeries.expand 2 (NeZero.ne 2)
        (PowerSeries.mk fun m ↦ (#(modThreeDistincts m) : R)) -
      (PowerSeries.X : R⟦X⟧) ^ 2 * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.mk 1 : R⟦X⟧) +
      (PowerSeries.X : R⟦X⟧) ^ 6 * PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.mk 1 : R⟦X⟧) -
      1 =
      PowerSeries.expand 2 (NeZero.ne 2)
        (PowerSeries.mk fun m ↦ (#(modThreeDistincts m) : R)) -
      (1 + (PowerSeries.X : R⟦X⟧) ^ 2 *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.mk 1 : R⟦X⟧) -
        (PowerSeries.X : R⟦X⟧) ^ 6 *
          PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.mk 1 : R⟦X⟧)) by ring]
  rw [hsub, ← map_sub]
  refine expand_two_of_odd_zero R (fun m ↦ by simp) (fun m ↦ ?_)
  rw [coeff_uniqueLargestModThreeDistinctSeries,
    natCast_uniqueLargestModThreeDistinctCount_two_mul R m, map_sub,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]

/-- Repaired formal generating-series identity for `\Lambda_6`-partitions over any commutative ring
`R`, including `- 1`. -/
theorem uniqueLargestModSixSeries_eq_expand_sub :
    uniqueLargestModSixSeries R =
      PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.mk fun m ↦ (#(modSixOneOrFive m) : R)) -
        ((PowerSeries.X : R⟦X⟧) ^ 2 + PowerSeries.X ^ 10) *
          PowerSeries.expand 12 (NeZero.ne 12) (PowerSeries.mk 1 : R⟦X⟧) -
        1 := by
  have hsub :
      1 + ((PowerSeries.X : R⟦X⟧) ^ 2 + PowerSeries.X ^ 10) *
          PowerSeries.expand 12 (NeZero.ne 12) (PowerSeries.mk 1 : R⟦X⟧) =
        PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.mk fun m : ℕ ↦ if m = 0 ∨ m % 6 = 1 ∨ m % 6 = 5 then (1 : R) else 0) := by
    rw [add_mul,
      show (PowerSeries.X : R⟦X⟧) ^ 2 *
        PowerSeries.expand 12 (NeZero.ne 12) (PowerSeries.mk 1 : R⟦X⟧) =
        PowerSeries.expand 2 (NeZero.ne 2)
          ((PowerSeries.X : R⟦X⟧) ^ 1 *
            PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.mk 1 : R⟦X⟧)) from
        expand_two_X_pow_mul_expand_one_sub_inv R 1 6 (NeZero.ne 6),
      show (PowerSeries.X : R⟦X⟧) ^ 10 *
        PowerSeries.expand 12 (NeZero.ne 12) (PowerSeries.mk 1 : R⟦X⟧) =
        PowerSeries.expand 2 (NeZero.ne 2)
          ((PowerSeries.X : R⟦X⟧) ^ 5 *
            PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.mk 1 : R⟦X⟧)) from
        expand_two_X_pow_mul_expand_one_sub_inv R 5 6 (NeZero.ne 6),
      ← map_one (PowerSeries.expand 2 (NeZero.ne 2)), ← map_add, ← map_add]
    congr 1
    ext m
    rw [map_add, map_add, PowerSeries.coeff_one,
      coeff_X_pow_mul_expand_one_sub_inv R 1 6 (NeZero.ne 6) m,
      coeff_X_pow_mul_expand_one_sub_inv R 5 6 (NeZero.ne 6) m, PowerSeries.coeff_mk]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp only [hm, ↓reduceIte, zero_add, false_or]
      have hm6 : m % 6 = 1 ∨ m % 6 = 5 ∨ (m % 6 ≠ 1 ∧ m % 6 ≠ 5) := by omega
      rcases hm6 with h | h | ⟨h1, h5⟩
      · have hd1 : 1 ≤ m ∧ 6 ∣ m - 1 := ⟨by omega, by omega⟩
        have hd5 : ¬ (5 ≤ m ∧ 6 ∣ m - 5) := by omega
        simp [h, hd1, hd5]
      · have hd1 : ¬ (1 ≤ m ∧ 6 ∣ m - 1) := by omega
        have hd5 : 5 ≤ m ∧ 6 ∣ m - 5 := ⟨by omega, by omega⟩
        simp [h, hd1, hd5]
      · have hd1 : ¬ (1 ≤ m ∧ 6 ∣ m - 1) := by omega
        have hd5 : ¬ (5 ≤ m ∧ 6 ∣ m - 5) := by omega
        simp [h1, h5, hd1, hd5]
  rw [sub_sub, add_comm (((PowerSeries.X : R⟦X⟧) ^ 2 + PowerSeries.X ^ 10) *
      PowerSeries.expand 12 (NeZero.ne 12) (PowerSeries.mk 1 : R⟦X⟧)) 1,
    hsub, ← map_sub]
  refine expand_two_of_odd_zero R (fun m ↦ by simp) (fun m ↦ ?_)
  rw [coeff_uniqueLargestModSixSeries, natCast_uniqueLargestModSixCount_two_mul R m, map_sub,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]

end FormalPowerSeries

section FormalInfiniteProducts

variable (R : Type*) [CommRing R]

private lemma tprod_one_sub_X_pow_step_dvd (c b : ℕ) (hc : c ≠ 0) :
    ∀ d, ∃ B, ∀ i, B ≤ i →
      (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ (1 - PowerSeries.X ^ (c * i + b)) - 1 :=
  fun d ↦ ⟨d + 1, fun i hi ↦ by
    have hle : d + 1 ≤ c * i + b := by
      have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
      omega
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (pow_dvd_pow _ hle)⟩

private lemma tprod_one_add_X_pow_step_dvd (c b : ℕ) (hc : c ≠ 0) :
    ∀ d, ∃ B, ∀ i, B ≤ i →
      (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ (1 + PowerSeries.X ^ (c * i + b)) - 1 :=
  fun d ↦ ⟨d + 1, fun i hi ↦ by
    have hle : d + 1 ≤ c * i + b := by
      have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
      omega
    rw [add_sub_cancel_left]
    exact pow_dvd_pow _ hle⟩

private lemma multipliable_of_step [TopologicalSpace R] {g : ℕ → R⟦X⟧}
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g i - 1) :
    Multipliable g := by
  choose B hB using hg
  exact (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun d ↦ Finset.range (B d)) fun d i hi ↦
      hB d i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))).multipliable

variable [TopologicalSpace R] [T2Space R]

/-- Formal infinite-product identity for `\Lambda`-partitions over `[CommRing R]`:
`uniqueLargestSeries R * ∏' n, (1 - X^(2n+2)) = 1 - (1 - X^2)⁻¹ * ∏' n, (1 - X^(2n+2))`. -/
theorem uniqueLargestSeries_eq_tprod_sub :
    uniqueLargestSeries R * (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 2))) =
      1 - PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.mk 1 : R⟦X⟧) *
        ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 2)) := by
  have hpart : partitionSeries R * (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (n + 1))) = 1 := by
    rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow R]
    exact partitionSeries_mul_pentagonalSeries R
  have hexp := congrArg (PowerSeries.expand 2 (NeZero.ne 2)) hpart
  have hm := multipliable_of_step R (tprod_one_sub_X_pow_step_dvd R 1 1 one_ne_zero)
  have hm' : Multipliable (fun n : ℕ ↦ (1 - (PowerSeries.X : R⟦X⟧) ^ (n + 1))) := by
    simpa only [one_mul] using hm
  rw [map_mul, map_one, PowerSeries.expand_tprod hm'] at hexp
  have htprod :
      (∏' n : ℕ, PowerSeries.expand 2 (NeZero.ne 2) (1 - (PowerSeries.X : R⟦X⟧) ^ (n + 1))) =
        ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 2)) :=
    tprod_congr fun n ↦ by
      rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
      congr 2
  rw [htprod] at hexp
  rw [uniqueLargestSeries_eq_expand_sub, sub_mul, hexp]

/-- Formal infinite-product identity for `\Lambda_d`-partitions over `[CommRing R]` with
Hausdorff topology: `uniqueLargestDistinctSeries R = ∏' n, (1 + X^(2n+2)) - (1 - X^2)⁻¹`. -/
theorem uniqueLargestDistinctSeries_eq_tprod_sub :
    uniqueLargestDistinctSeries R =
      (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 2))) -
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.mk 1 : R⟦X⟧) := by
  rw [uniqueLargestDistinctSeries_eq_expand_sub]
  have hprod : (PowerSeries.mk fun m ↦ (#(distincts m) : R)) =
      ∏' i : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1)) := by
    rw [show (fun m ↦ (#(distincts m) : R)) =
        fun m ↦ (#(restricted m (fun _ ↦ True) ∩ distincts m) : R) by
      funext m; simp [restricted]]
    rw [powerSeriesMk_card_restricted_inter_distincts_eq_tprod R (fun _ ↦ True)]
    simp
  have hm := multipliable_of_step R (tprod_one_add_X_pow_step_dvd R 1 1 one_ne_zero)
  have hm' : Multipliable (fun i : ℕ ↦ (1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1))) := by
    simpa only [one_mul] using hm
  rw [hprod, PowerSeries.expand_tprod hm']
  congr 1
  exact tprod_congr fun n ↦ by
    rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
    congr 2

/-- Formal infinite-product identity for `\Lambda_o`-partitions over `[CommRing R]` with
Hausdorff topology:
`uniqueLargestOddSeries R * ∏' n, (1 - X^(4n+2)) = 1 - (X^2/(1 - X^4) + 1) * ∏' n, (1 - X^(4n+2))`.
-/
theorem uniqueLargestOddSeries_eq_tprod_sub :
    uniqueLargestOddSeries R * (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (4 * n + 2))) =
      1 - ((PowerSeries.X : R⟦X⟧) ^ 2 *
          PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.mk 1 : R⟦X⟧) + 1) *
        ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (4 * n + 2)) := by
  have heuler :
      (PowerSeries.mk fun m ↦ (#(odds m) : R)) =
        PowerSeries.mk fun m ↦ (#(distincts m) : R) := by
    ext m
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, card_odds_eq_card_distincts]
  have hprod_d : (PowerSeries.mk fun m ↦ (#(distincts m) : R)) *
      (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) = 1 := by
    rw [show (fun m ↦ (#(distincts m) : R)) =
        fun m ↦ (#(restricted m (fun _ ↦ True) ∩ distincts m) : R) by
      funext m; simp [restricted]]
    rw [powerSeriesMk_card_restricted_inter_distincts_eq_tprod R (fun _ ↦ True)]
    simp only [ite_true]
    exact PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd
  rw [← heuler] at hprod_d
  have hexp := congrArg (PowerSeries.expand 2 (NeZero.ne 2)) hprod_d
  have hm := multipliable_of_step R (tprod_one_sub_X_pow_step_dvd R 2 1 two_ne_zero)
  rw [map_mul, map_one, PowerSeries.expand_tprod hm] at hexp
  have htprod :
      (∏' n : ℕ, PowerSeries.expand 2 (NeZero.ne 2) (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) =
        ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (4 * n + 2)) :=
    tprod_congr fun n ↦ by
      rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
      congr 2
      omega
  rw [htprod] at hexp
  rw [uniqueLargestOddSeries_eq_expand_sub, sub_sub, sub_mul, hexp]

/-- Formal infinite-product identity for `\Lambda_{od}`-partitions over `[CommRing R]` with
Hausdorff topology: `uniqueLargestOddDistinctSeries R = ∏' n, (1 + X^(4n+2)) - X^2/(1 - X^4) - 1`.
-/
theorem uniqueLargestOddDistinctSeries_eq_tprod_sub :
    uniqueLargestOddDistinctSeries R =
      (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (4 * n + 2))) -
        (PowerSeries.X : R⟦X⟧) ^ 2 * PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.mk 1 : R⟦X⟧) -
        1 := by
  rw [uniqueLargestOddDistinctSeries_eq_expand_sub]
  have hprod : (PowerSeries.mk fun m ↦ (#(oddDistincts m) : R)) =
      ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1)) := by
    rw [show (fun m ↦ (#(oddDistincts m) : R)) =
        fun m ↦ (#(restricted m (fun x ↦ ¬ Even x) ∩ distincts m) : R) by
      funext m; rfl]
    rw [powerSeriesMk_card_restricted_inter_distincts_eq_tprod R (fun x ↦ ¬ Even x)]
    have hg : ∀ d, ∃ B, ∀ i, B ≤ i →
        (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
          (if ¬ Even (i + 1) then 1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1) else 1) - 1 :=
      fun d ↦ ⟨d + 1, fun i hi ↦ by
        split_ifs
        · simp
        · rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)⟩
    rw [PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 2) hg, Finset.prod_range_succ,
      Finset.prod_range_one]
    have h0 : (∏' k : ℕ, if ¬ Even (2 * k + 0 + 1) then
        1 + (PowerSeries.X : R⟦X⟧) ^ (2 * k + 0 + 1) else 1) =
        ∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * k + 1)) :=
      tprod_congr fun k ↦ by
        have hodd : ¬ Even (2 * k + 0 + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, by omega⟩
        simp [hodd]
    have h1 : (∏' k : ℕ, if ¬ Even (2 * k + 1 + 1) then
        1 + (PowerSeries.X : R⟦X⟧) ^ (2 * k + 1 + 1) else 1) = (1 : R⟦X⟧) := by
      have hcon : (fun k : ℕ ↦ if ¬ Even (2 * k + 1 + 1) then
          1 + (PowerSeries.X : R⟦X⟧) ^ (2 * k + 1 + 1) else 1) = fun _ ↦ (1 : R⟦X⟧) := by
        funext k
        have hev : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
        simp [hev]
      rw [hcon, tprod_one]
    rw [h0, h1, mul_one]
  have hm := multipliable_of_step R (tprod_one_add_X_pow_step_dvd R 2 1 two_ne_zero)
  rw [hprod, PowerSeries.expand_tprod hm]
  congr 2
  exact tprod_congr fun n ↦ by
    rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
    congr 2
    omega

/-- Repaired formal infinite-product identity for `\Lambda_3`-partitions over `[CommRing R]` with
Hausdorff topology, including `- 1`. -/
theorem uniqueLargestModThreeDistinctSeries_eq_tprod_sub :
    uniqueLargestModThreeDistinctSeries R =
      (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (6 * n + 2))) *
          (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (6 * n + 4))) -
        (PowerSeries.X : R⟦X⟧) ^ 2 * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.mk 1 : R⟦X⟧) +
        (PowerSeries.X : R⟦X⟧) ^ 6 * PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.mk 1 : R⟦X⟧) -
        1 := by
  rw [uniqueLargestModThreeDistinctSeries_eq_expand_sub]
  have hprod : (PowerSeries.mk fun m ↦ (#(modThreeDistincts m) : R)) =
      (∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (3 * k + 1))) *
        (∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (3 * k + 2))) := by
    rw [show (fun m ↦ (#(modThreeDistincts m) : R)) =
        fun m ↦ (#(restricted m (fun x ↦ x % 3 = 1 ∨ x % 3 = 2) ∩ distincts m) : R) by
      funext m; rfl]
    rw [powerSeriesMk_card_restricted_inter_distincts_eq_tprod R (fun x ↦ x % 3 = 1 ∨ x % 3 = 2)]
    have hg : ∀ d, ∃ B, ∀ i, B ≤ i →
        (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
          (if (i + 1) % 3 = 1 ∨ (i + 1) % 3 = 2 then
            1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1) else 1) - 1 :=
      fun d ↦ ⟨d + 1, fun i hi ↦ by
        split_ifs
        · rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)
        · simp⟩
    rw [PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 3) hg,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    have h0 : (∏' k : ℕ, if (3 * k + 0 + 1) % 3 = 1 ∨ (3 * k + 0 + 1) % 3 = 2 then
        1 + (PowerSeries.X : R⟦X⟧) ^ (3 * k + 0 + 1) else 1) =
        ∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (3 * k + 1)) :=
      tprod_congr fun k ↦ by split_ifs with h <;> [simp; omega]
    have h1 : (∏' k : ℕ, if (3 * k + 1 + 1) % 3 = 1 ∨ (3 * k + 1 + 1) % 3 = 2 then
        1 + (PowerSeries.X : R⟦X⟧) ^ (3 * k + 1 + 1) else 1) =
        ∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (3 * k + 2)) :=
      tprod_congr fun k ↦ by split_ifs with h <;> [rfl; omega]
    have h2 : (∏' k : ℕ, if (3 * k + 2 + 1) % 3 = 1 ∨ (3 * k + 2 + 1) % 3 = 2 then
        1 + (PowerSeries.X : R⟦X⟧) ^ (3 * k + 2 + 1) else 1) = (1 : R⟦X⟧) := by
      have hcon : (fun k : ℕ ↦ if (3 * k + 2 + 1) % 3 = 1 ∨ (3 * k + 2 + 1) % 3 = 2 then
          1 + (PowerSeries.X : R⟦X⟧) ^ (3 * k + 2 + 1) else 1) = fun _ ↦ (1 : R⟦X⟧) := by
        funext k; split_ifs with h <;> [omega; rfl]
      rw [hcon, tprod_one]
    rw [h0, h1, h2, mul_one]
  have hm1 := multipliable_of_step R (tprod_one_add_X_pow_step_dvd R 3 1 (by decide))
  have hm2 := multipliable_of_step R (tprod_one_add_X_pow_step_dvd R 3 2 (by decide))
  rw [hprod, map_mul, PowerSeries.expand_tprod hm1, PowerSeries.expand_tprod hm2]
  have ha :
      (∏' k : ℕ, PowerSeries.expand 2 (NeZero.ne 2) (1 + (PowerSeries.X : R⟦X⟧) ^ (3 * k + 1))) =
        ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (6 * n + 2)) :=
    tprod_congr fun n ↦ by
      rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
      congr 2; omega
  have hb :
      (∏' k : ℕ, PowerSeries.expand 2 (NeZero.ne 2) (1 + (PowerSeries.X : R⟦X⟧) ^ (3 * k + 2))) =
        ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (6 * n + 4)) :=
    tprod_congr fun n ↦ by
      rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
      congr 2; omega
  rw [ha, hb]

/-- Repaired formal infinite-product identity for `\Lambda_6`-partitions over `[CommRing R]` with
Hausdorff topology, including `- 1`. -/
theorem uniqueLargestModSixSeries_eq_tprod_sub :
    uniqueLargestModSixSeries R *
        ((∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (12 * n + 2))) *
          (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (12 * n + 10)))) =
      1 - (((PowerSeries.X : R⟦X⟧) ^ 2 + PowerSeries.X ^ 10) *
          PowerSeries.expand 12 (NeZero.ne 12) (PowerSeries.mk 1 : R⟦X⟧) + 1) *
        ((∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (12 * n + 2))) *
          (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (12 * n + 10)))) := by
  have hmod : (PowerSeries.mk fun m ↦ (#(modSixOneOrFive m) : R)) *
      ((∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * n + 1))) *
        (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * n + 5)))) = 1 := by
    have heq : (PowerSeries.mk fun m ↦ (#(modSixOneOrFive m) : R)) =
        PowerSeries.mk fun m ↦
          (#(restricted m (fun x ↦ x % 3 = 1 ∨ x % 3 = 2) ∩ distincts m) : R) := by
      ext m
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        card_restricted_mod_three_inter_distincts_eq_card_modSixOneOrFive]
    rw [heq, powerSeriesMk_card_restricted_inter_distincts_eq_tprod R
      (fun x ↦ x % 3 = 1 ∨ x % 3 = 2)]
    let P1 : R⟦X⟧ := ∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (3 * k + 1))
    let P2 : R⟦X⟧ := ∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (3 * k + 2))
    let P3 : R⟦X⟧ := ∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (3 * k + 3))
    let Q1 : R⟦X⟧ := ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 1))
    let Q3 : R⟦X⟧ := ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 3))
    let Q5 : R⟦X⟧ := ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 5))
    have hg : ∀ d, ∃ B, ∀ i, B ≤ i →
        (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
          (if (i + 1) % 3 = 1 ∨ (i + 1) % 3 = 2 then
            1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1) else 1) - 1 :=
      fun d ↦ ⟨d + 1, fun i hi ↦ by
        split_ifs
        · rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)
        · simp⟩
    have hsplit : (∏' i : ℕ, if (i + 1) % 3 = 1 ∨ (i + 1) % 3 = 2 then
        1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1) else 1) = P1 * P2 := by
      rw [PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 3) hg,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
      have h0 : (∏' k : ℕ, if (3 * k + 0 + 1) % 3 = 1 ∨ (3 * k + 0 + 1) % 3 = 2 then
          1 + (PowerSeries.X : R⟦X⟧) ^ (3 * k + 0 + 1) else 1) = P1 :=
        tprod_congr fun k ↦ by split_ifs with h <;> [simp; omega]
      have h1 : (∏' k : ℕ, if (3 * k + 1 + 1) % 3 = 1 ∨ (3 * k + 1 + 1) % 3 = 2 then
          1 + (PowerSeries.X : R⟦X⟧) ^ (3 * k + 1 + 1) else 1) = P2 :=
        tprod_congr fun k ↦ by split_ifs with h <;> [rfl; omega]
      have h2 : (∏' k : ℕ, if (3 * k + 2 + 1) % 3 = 1 ∨ (3 * k + 2 + 1) % 3 = 2 then
          1 + (PowerSeries.X : R⟦X⟧) ^ (3 * k + 2 + 1) else 1) = (1 : R⟦X⟧) := by
        have hcon : (fun k : ℕ ↦ if (3 * k + 2 + 1) % 3 = 1 ∨ (3 * k + 2 + 1) % 3 = 2 then
            1 + (PowerSeries.X : R⟦X⟧) ^ (3 * k + 2 + 1) else 1) = fun _ ↦ (1 : R⟦X⟧) := by
          funext k; split_ifs with h <;> [omega; rfl]
        rw [hcon, tprod_one]
      rw [h0, h1, h2, mul_one]
    have hP_all : P1 * P2 * P3 = ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (n + 1)) := by
      have hsp := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3)
        (g := fun i : ℕ ↦ 1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1))
        (by simpa only [one_mul] using tprod_one_add_X_pow_step_dvd R 1 1 one_ne_zero)
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsp
      rw [hsp]
    have hQ_all : Q1 * Q3 * Q5 = ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1)) := by
      have hsp := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3)
        (g := fun i : ℕ ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (2 * i + 1))
        (tprod_one_sub_X_pow_step_dvd R 2 1 two_ne_zero)
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsp
      rw [hsp]
      congr 1
      · congr 1
        · exact tprod_congr fun k ↦ by congr 2; omega
        · exact tprod_congr fun k ↦ by congr 2; omega
      · exact tprod_congr fun k ↦ by congr 2; omega
    have hP3Q3 : P3 * Q3 = 1 := by
      have heu := congrArg (PowerSeries.expand 3 (NeZero.ne 3))
        (PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd (R := R))
      have hm_add := multipliable_of_step R
        (tprod_one_add_X_pow_step_dvd R 1 1 one_ne_zero)
      have hm_add' : Multipliable fun n : ℕ ↦ (1 + (PowerSeries.X : R⟦X⟧) ^ (n + 1)) := by
        simpa only [one_mul] using hm_add
      have hm_sub := multipliable_of_step R
        (tprod_one_sub_X_pow_step_dvd R 2 1 two_ne_zero)
      rw [map_mul, map_one, PowerSeries.expand_tprod hm_add',
        PowerSeries.expand_tprod hm_sub] at heu
      have hP3_eq : (∏' n : ℕ, PowerSeries.expand 3 (NeZero.ne 3)
          (1 + (PowerSeries.X : R⟦X⟧) ^ (n + 1))) = P3 :=
        tprod_congr fun k ↦ by
          rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
            show 3 * (k + 1) = 3 * k + 3 by omega]
      have hQ3_eq : (∏' n : ℕ, PowerSeries.expand 3 (NeZero.ne 3)
          (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) = Q3 :=
        tprod_congr fun k ↦ by
          rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
            show 3 * (2 * k + 1) = 6 * k + 3 by omega]
      rwa [hP3_eq, hQ3_eq] at heu
    calc (∏' i : ℕ, if (i + 1) % 3 = 1 ∨ (i + 1) % 3 = 2 then
          1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1) else 1) * (Q1 * Q5)
        = (P1 * P2) * (Q1 * Q5) * (P3 * Q3) := by rw [hsplit, hP3Q3, mul_one]
      _ = (P1 * P2 * P3) * (Q1 * Q3 * Q5) := by ring
      _ = 1 := by rw [hP_all, hQ_all]; exact PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd
  have hexp := congrArg (PowerSeries.expand 2 (NeZero.ne 2)) hmod
  have hm1 := multipliable_of_step R (tprod_one_sub_X_pow_step_dvd R 6 1 (by decide))
  have hm5 := multipliable_of_step R (tprod_one_sub_X_pow_step_dvd R 6 5 (by decide))
  rw [map_mul, map_mul, map_one, PowerSeries.expand_tprod hm1, PowerSeries.expand_tprod hm5] at hexp
  have ha :
      (∏' n : ℕ, PowerSeries.expand 2 (NeZero.ne 2) (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * n + 1))) =
        ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (12 * n + 2)) :=
    tprod_congr fun n ↦ by
      rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
      congr 2; omega
  have hb :
      (∏' n : ℕ, PowerSeries.expand 2 (NeZero.ne 2) (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * n + 5))) =
        ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (12 * n + 10)) :=
    tprod_congr fun n ↦ by
      rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
      congr 2; omega
  rw [ha, hb] at hexp
  rw [uniqueLargestModSixSeries_eq_expand_sub, sub_sub, sub_mul, hexp]

end FormalInfiniteProducts

end Papers.arxiv_2506_11447
