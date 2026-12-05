module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. S. Gireesh, HemanthKumar B, "On
   $7^k$-regular partitions modulo powers of $7$", arXiv:2503.02366,
   https://arxiv.org/abs/2503.02366. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import PaperLib.RingTheory.LaurentSeries.Units

import Mathlib.FieldTheory.KummerExtension
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# 7-Dissection of Euler's Pentagonal Series and Garvan's Degree-7 Modular Equation

This module establishes the $7$-dissection of Euler's pentagonal series
`PowerSeries.pentagonalSeries ℤ` and derives Garvan's degree-7 modular equation in formal Laurent
series `ℤ⸨X⸩` under standard Lean axioms.

## Main declarations

* `dissect_seven_two_pentagonalSeries`, `dissect_seven_three_pentagonalSeries`,
  `dissect_seven_four_pentagonalSeries`, `dissect_seven_six_pentagonalSeries`,
  `pentagonalSeries_seven_dissection`: the $7$-dissection of `PowerSeries.pentagonalSeries ℤ`.
* `dissect_seven_two_jacobiCubeSeries`, `dissect_seven_four_jacobiCubeSeries`,
  `dissect_seven_five_jacobiCubeSeries`, `dissect_seven_six_jacobiCubeSeries`: the $7$-dissection
  of `PowerSeries.jacobiCubeSeries ℤ` and resulting cubic relations among the dissection
  components.
* `pentagonalSeries_dissect_S3_identity`: the cubic-quartic identity
  $F_0^3 F_1 + X F_1^3 F_5 + X^2 F_0 F_5^3 + 8 X F_2^4 = -f_1^4$ in `ℤ⟦X⟧`.
* `xiUnit`, `garvanTUnit`, `xiSeries`, `xiInv`, `garvanT`, `garvanTInv`: bundled Laurent units
  and series for $\xi = f_1 / (q^2 f_{49})$, $\xi^{-1}$, $T = f_7^4 / (q^7 f_{49}^4)$, and $T^{-1}$,
  with leading-order and mod-$7$ support properties.
* `garvan_modular_equation`, `xiInv_pow_seven_eq`: Garvan's degree-7 modular equation and its monic
  degree-7 polynomial identity for $\xi^{-1}$ over $\mathbb{Z}[T^{-1}]$.

## Source correspondence

Corresponds to the degree-7 modular equation of Garvan ([FG, (2.11)]) underlying Section 2
(`Preliminaries`, equations `\eqref{Gu1}`--`\eqref{Gu2}`) of
`main.tex`.

## Formalization Notes

None.
-/

public section

open scoped LaurentSeries PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2503_02366

/-! ### 1. Arithmetic of Pentagonal and Triangular Numbers Modulo 7 -/

private lemma two_mul_pentagonal_emod_seven (k : ℤ) :
    (2 * (pentagonal k : ℤ)) % 7 = (k % 7 * (3 * (k % 7) - 1)) % 7 := by
  have h2 := two_mul_natCast_pentagonal k
  have hk : k = 7 * (k / 7) + k % 7 := by omega
  have hmul : k * (3 * k - 1) =
      7 * (21 * (k / 7) ^ 2 + 6 * (k / 7) * (k % 7) - k / 7) +
        (k % 7) * (3 * (k % 7) - 1) := by
    conv_lhs => rw [hk]
    ring
  rw [h2, hmul]
  set A := 21 * (k / 7) ^ 2 + 6 * (k / 7) * (k % 7) - k / 7
  omega

private lemma pentagonal_mod_seven (k : ℤ) :
    pentagonal k % 7 = 0 ∨ pentagonal k % 7 = 1 ∨ pentagonal k % 7 = 2 ∨ pentagonal k % 7 = 5 := by
  have hmod := two_mul_pentagonal_emod_seven k
  have hr0 : 0 ≤ k % 7 := Int.emod_nonneg k (by decide)
  have hr7 : k % 7 < 7 := Int.emod_lt_of_pos k (by decide)
  set r := k % 7
  interval_cases r <;> omega

private lemma pentagonal_mod_seven_eq_two_iff (k : ℤ) : pentagonal k % 7 = 2 ↔ k % 7 = 6 := by
  have hmod := two_mul_pentagonal_emod_seven k
  have hr0 : 0 ≤ k % 7 := Int.emod_nonneg k (by decide)
  have hr7 : k % 7 < 7 := Int.emod_lt_of_pos k (by decide)
  set r := k % 7
  interval_cases r <;> omega

private lemma pentagonal_seven_mul_sub_one (m : ℤ) :
    pentagonal (7 * m - 1) = 49 * pentagonal m + 2 := by
  have h1 := two_mul_natCast_pentagonal (7 * m - 1)
  have h2 := two_mul_natCast_pentagonal m
  have hmul : 2 * (pentagonal (7 * m - 1) : ℤ) = 2 * (49 * (pentagonal m : ℤ) + 2) := by
    rw [h1]
    calc (7 * m - 1) * (3 * (7 * m - 1) - 1)
        = 49 * (m * (3 * m - 1)) + 4 := by ring
      _ = 49 * (2 * (pentagonal m : ℤ)) + 4 := by rw [h2]
      _ = 2 * (49 * (pentagonal m : ℤ) + 2) := by ring
  omega

private lemma negOnePow_seven_mul_sub_one (m : ℤ) :
    Int.negOnePow (7 * m - 1) = -Int.negOnePow m := by
  rw [show (7 * m - 1 : ℤ) = 2 * (3 * m - 1) + (m + 1) by ring, Int.negOnePow_add,
    Int.negOnePow_two_mul, one_mul, Int.negOnePow_add, Int.negOnePow_one, mul_neg_one]

private lemma two_mul_tri_mod_seven (k : ℕ) :
    (2 * (k * (k + 1) / 2)) % 7 = (k % 7 * (k % 7 + 1)) % 7 := by
  have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  have hk : k = 7 * (k / 7) + k % 7 := by omega
  have hmul : k * (k + 1) =
      7 * (7 * (k / 7) ^ 2 + 2 * (k / 7) * (k % 7) + k / 7) + (k % 7) * (k % 7 + 1) := by
    conv_lhs => rw [hk]
    ring
  rw [h2, hmul]
  set A := 7 * (k / 7) ^ 2 + 2 * (k / 7) * (k % 7) + k / 7
  omega

private lemma tri_mod_seven (k : ℕ) :
    (k * (k + 1) / 2) % 7 = 0 ∨ (k * (k + 1) / 2) % 7 = 1 ∨
      (k * (k + 1) / 2) % 7 = 3 ∨ (k * (k + 1) / 2) % 7 = 6 := by
  have hmod := two_mul_tri_mod_seven k
  have hr7 : k % 7 < 7 := Nat.mod_lt k (by decide)
  set r := k % 7
  interval_cases r <;> omega

private lemma tri_mod_seven_eq_six_iff (k : ℕ) :
    (k * (k + 1) / 2) % 7 = 6 ↔ k % 7 = 3 := by
  have hmod := two_mul_tri_mod_seven k
  have hr7 : k % 7 < 7 := Nat.mod_lt k (by decide)
  set r := k % 7
  interval_cases r <;> omega

private lemma tri_seven_mul_add_three (m : ℕ) :
    (7 * m + 3) * (7 * m + 3 + 1) / 2 = 49 * (m * (m + 1) / 2) + 6 := by
  have h1 : 2 * ((7 * m + 3) * (7 * m + 3 + 1) / 2) = (7 * m + 3) * (7 * m + 3 + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (7 * m + 3)))
  have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
  have h3 : 2 * ((7 * m + 3) * (7 * m + 3 + 1) / 2) = 2 * (49 * (m * (m + 1) / 2) + 6) := by
    rw [h1]
    conv_rhs => rw [Nat.mul_add, mul_left_comm 2 49, h2]
    ring
  omega

/-! ### 2. 7-Dissection of `pentagonalSeries ℤ` and `jacobiCubeSeries ℤ` -/

private lemma dissect_seven_pentagonal_eq_zero {r : ℕ} (hr : r = 3 ∨ r = 4 ∨ r = 6) :
    PowerSeries.dissect 7 r (PowerSeries.pentagonalSeries ℤ) = 0 := by
  ext n
  rw [PowerSeries.coeff_dissect, map_zero]
  refine PowerSeries.coeff_pentagonalSeries_eq_zero ℤ ?_
  rintro ⟨k, hk⟩
  have hmod := congrArg (· % 7) hk
  rw [Nat.mul_add_mod] at hmod
  rcases pentagonal_mod_seven k with h0 | h1 | h2 | h5 <;> rcases hr with rfl | rfl | rfl <;> omega

/-- The $(7, 3)$-dissection of Euler's pentagonal series vanishes. -/
theorem dissect_seven_three_pentagonalSeries :
    PowerSeries.dissect 7 3 (PowerSeries.pentagonalSeries ℤ) = 0 :=
  dissect_seven_pentagonal_eq_zero (Or.inl rfl)

/-- The $(7, 4)$-dissection of Euler's pentagonal series vanishes. -/
theorem dissect_seven_four_pentagonalSeries :
    PowerSeries.dissect 7 4 (PowerSeries.pentagonalSeries ℤ) = 0 :=
  dissect_seven_pentagonal_eq_zero (Or.inr (Or.inl rfl))

/-- The $(7, 6)$-dissection of Euler's pentagonal series vanishes. -/
theorem dissect_seven_six_pentagonalSeries :
    PowerSeries.dissect 7 6 (PowerSeries.pentagonalSeries ℤ) = 0 :=
  dissect_seven_pentagonal_eq_zero (Or.inr (Or.inr rfl))

/-- The $(7, 2)$-dissection of `pentagonalSeries ℤ` equals `-expand 7 _ (pentagonalSeries ℤ)`. -/
theorem dissect_seven_two_pentagonalSeries :
    PowerSeries.dissect 7 2 (PowerSeries.pentagonalSeries ℤ) =
      -PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℤ) := by
  ext n
  rw [PowerSeries.coeff_dissect, map_neg]
  by_cases hdvd : 7 ∣ n
  · obtain ⟨a, rfl⟩ := hdvd
    rw [PowerSeries.coeff_expand_mul]
    by_cases ha : a ∈ Set.range pentagonal
    · obtain ⟨m, rfl⟩ := ha
      rw [show 7 * (7 * pentagonal m) + 2 = pentagonal (7 * m - 1) by
          rw [pentagonal_seven_mul_sub_one]; ring,
        PowerSeries.coeff_pentagonalSeries_pentagonal,
        PowerSeries.coeff_pentagonalSeries_pentagonal, negOnePow_seven_mul_sub_one,
        Units.val_neg, Int.cast_neg]
    · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ ha, neg_zero]
      refine PowerSeries.coeff_pentagonalSeries_eq_zero ℤ ?_
      rintro ⟨k, hk⟩
      have hmod2 : pentagonal k % 7 = 2 := by omega
      have hk6 := (pentagonal_mod_seven_eq_two_iff k).mp hmod2
      have hk_eq : k = 7 * (k / 7 + 1) - 1 := by omega
      rw [hk_eq, pentagonal_seven_mul_sub_one] at hk
      exact ha ⟨k / 7 + 1, by omega⟩
  · rw [PowerSeries.coeff_expand_of_not_dvd 7 (NeZero.ne 7) _ hdvd, neg_zero]
    refine PowerSeries.coeff_pentagonalSeries_eq_zero ℤ ?_
    rintro ⟨k, hk⟩
    have hmod2 : pentagonal k % 7 = 2 := by omega
    have hk6 := (pentagonal_mod_seven_eq_two_iff k).mp hmod2
    have hk_eq : k = 7 * (k / 7 + 1) - 1 := by omega
    rw [hk_eq, pentagonal_seven_mul_sub_one] at hk
    exact hdvd ⟨pentagonal (k / 7 + 1), by omega⟩

private lemma pentagonal_zero_eq : pentagonal 0 = 0 := by simp [pentagonal_def]

private lemma pentagonal_one_eq : pentagonal 1 = 1 := by simp [pentagonal_def]

/-- The constant coefficient of the $(7, 0)$-dissection of `pentagonalSeries ℤ` is `1`. -/
theorem constantCoeff_dissect_seven_zero_pentagonalSeries :
    PowerSeries.constantCoeff (PowerSeries.dissect 7 0 (PowerSeries.pentagonalSeries ℤ)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_dissect, mul_zero,
    zero_add, ← pentagonal_zero_eq, PowerSeries.coeff_pentagonalSeries_pentagonal,
    Int.negOnePow_zero, Units.val_one, Int.cast_one]

/-- The constant coefficient of the $(7, 1)$-dissection of `pentagonalSeries ℤ` is `-1`. -/
theorem constantCoeff_dissect_seven_one_pentagonalSeries :
    PowerSeries.constantCoeff (PowerSeries.dissect 7 1 (PowerSeries.pentagonalSeries ℤ)) = -1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_dissect, mul_zero,
    zero_add, ← pentagonal_one_eq, PowerSeries.coeff_pentagonalSeries_pentagonal,
    Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]

/-- Complete $7$-dissection expansion of Euler's pentagonal series in `ℤ⟦X⟧`. -/
theorem pentagonalSeries_seven_dissection :
    PowerSeries.pentagonalSeries ℤ =
      PowerSeries.expand 7 (NeZero.ne 7)
        (PowerSeries.dissect 7 0 (PowerSeries.pentagonalSeries ℤ)) +
      PowerSeries.X * PowerSeries.expand 7 (NeZero.ne 7)
        (PowerSeries.dissect 7 1 (PowerSeries.pentagonalSeries ℤ)) +
      PowerSeries.X ^ 2 * PowerSeries.expand 7 (NeZero.ne 7)
        (PowerSeries.dissect 7 2 (PowerSeries.pentagonalSeries ℤ)) +
      PowerSeries.X ^ 5 * PowerSeries.expand 7 (NeZero.ne 7)
        (PowerSeries.dissect 7 5 (PowerSeries.pentagonalSeries ℤ)) := by
  have h := PowerSeries.eq_sum_expand_dissect (NeZero.ne 7) (PowerSeries.pentagonalSeries ℤ)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  rw [dissect_seven_three_pentagonalSeries, dissect_seven_four_pentagonalSeries,
    dissect_seven_six_pentagonalSeries, map_zero, mul_zero, add_zero, pow_zero, one_mul] at h
  exact h.trans (by ring)

private lemma dissect_seven_jacobiCube_eq_zero {r : ℕ} (hr : r = 2 ∨ r = 4 ∨ r = 5) :
    PowerSeries.dissect 7 r (PowerSeries.jacobiCubeSeries ℤ) = 0 := by
  ext n
  rw [PowerSeries.coeff_dissect, map_zero]
  refine PowerSeries.coeff_jacobiCubeSeries_eq_zero ℤ fun k hk ↦ ?_
  have hmod := congrArg (· % 7) hk
  rw [Nat.mul_add_mod] at hmod
  rcases tri_mod_seven k with h0 | h1 | h3 | h6 <;> rcases hr with rfl | rfl | rfl <;> omega

/-- The $(7, 2)$-dissection of `jacobiCubeSeries ℤ` vanishes. -/
theorem dissect_seven_two_jacobiCubeSeries :
    PowerSeries.dissect 7 2 (PowerSeries.jacobiCubeSeries ℤ) = 0 :=
  dissect_seven_jacobiCube_eq_zero (Or.inl rfl)

/-- The $(7, 4)$-dissection of `jacobiCubeSeries ℤ` vanishes. -/
theorem dissect_seven_four_jacobiCubeSeries :
    PowerSeries.dissect 7 4 (PowerSeries.jacobiCubeSeries ℤ) = 0 :=
  dissect_seven_jacobiCube_eq_zero (Or.inr (Or.inl rfl))

/-- The $(7, 5)$-dissection of `jacobiCubeSeries ℤ` vanishes. -/
theorem dissect_seven_five_jacobiCubeSeries :
    PowerSeries.dissect 7 5 (PowerSeries.jacobiCubeSeries ℤ) = 0 :=
  dissect_seven_jacobiCube_eq_zero (Or.inr (Or.inr rfl))

/-- The $(7, 6)$-dissection of `jacobiCubeSeries ℤ` equals
`-7 * expand 7 _ (jacobiCubeSeries ℤ)`. -/
theorem dissect_seven_six_jacobiCubeSeries :
    PowerSeries.dissect 7 6 (PowerSeries.jacobiCubeSeries ℤ) =
      PowerSeries.C (-7 : ℤ) *
        PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.jacobiCubeSeries ℤ) := by
  ext n
  rw [PowerSeries.coeff_dissect, PowerSeries.coeff_C_mul]
  by_cases hdvd : 7 ∣ n
  · obtain ⟨a, rfl⟩ := hdvd
    rw [PowerSeries.coeff_expand_mul]
    by_cases ha : ∃ m : ℕ, m * (m + 1) / 2 = a
    · obtain ⟨m, rfl⟩ := ha
      rw [show 7 * (7 * (m * (m + 1) / 2)) + 6 = (7 * m + 3) * (7 * m + 3 + 1) / 2 by
          rw [tri_seven_mul_add_three]; ring,
        PowerSeries.coeff_jacobiCubeSeries_tri, PowerSeries.coeff_jacobiCubeSeries_tri]
      have hpar : (-1 : ℤ) ^ (7 * m + 3) = -(-1 : ℤ) ^ m := by
        rw [show 7 * m + 3 = 2 * (3 * m + 1) + (m + 1) by omega, pow_add, pow_mul]
        norm_num [pow_succ]
      rw [hpar]
      push_cast
      ring
    · push Not at ha
      rw [PowerSeries.coeff_jacobiCubeSeries_eq_zero ℤ ha, mul_zero]
      refine PowerSeries.coeff_jacobiCubeSeries_eq_zero ℤ fun k hk ↦ ?_
      have hmod6 : (k * (k + 1) / 2) % 7 = 6 := by omega
      have hk3 := (tri_mod_seven_eq_six_iff k).mp hmod6
      have hk_eq : k = 7 * (k / 7) + 3 := by omega
      rw [hk_eq, tri_seven_mul_add_three] at hk
      exact ha (k / 7) (by omega)
  · rw [PowerSeries.coeff_expand_of_not_dvd 7 (NeZero.ne 7) _ hdvd, mul_zero]
    refine PowerSeries.coeff_jacobiCubeSeries_eq_zero ℤ fun k hk ↦ ?_
    have hmod6 : (k * (k + 1) / 2) % 7 = 6 := by omega
    have hk3 := (tri_mod_seven_eq_six_iff k).mp hmod6
    have hk_eq : k = 7 * (k / 7) + 3 := by omega
    rw [hk_eq, tri_seven_mul_add_three] at hk
    exact hdvd ⟨k / 7 * (k / 7 + 1) / 2, by omega⟩

private lemma dissect_X_pow_mul_expand {R : Type*} [CommRing R] {m r j : ℕ} (hm : m ≠ 0)
    (hr : r < m) (hj : j < m) (g : R⟦X⟧) :
    PowerSeries.dissect m r ((PowerSeries.X : R⟦X⟧) ^ j * PowerSeries.expand m hm g) =
      if j = r then g else 0 := by
  rw [PowerSeries.dissect_mul_expand hm hr]
  split_ifs with hjr
  · subst hjr
    rw [← mul_one ((PowerSeries.X : R⟦X⟧) ^ j), PowerSeries.dissect_X_pow_mul,
      PowerSeries.dissect_one_zero hm, one_mul]
  · suffices h0 : PowerSeries.dissect m r ((PowerSeries.X : R⟦X⟧) ^ j) = 0 by rw [h0, zero_mul]
    ext n
    rw [PowerSeries.coeff_dissect, map_zero, PowerSeries.coeff_X_pow]
    split_ifs with heq
    · have hmod := congrArg (· % m) heq
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hj] at hmod
      exact absurd hmod.symm hjr
    · rfl

private lemma dissect_seven_cube_expand (F₀ F₁ F₂ F₅ : ℤ⟦X⟧) :
    (PowerSeries.dissect 7 2 ((PowerSeries.expand 7 (NeZero.ne 7) F₀ +
        PowerSeries.X * PowerSeries.expand 7 (NeZero.ne 7) F₁ +
        PowerSeries.X ^ 2 * PowerSeries.expand 7 (NeZero.ne 7) F₂ +
        PowerSeries.X ^ 5 * PowerSeries.expand 7 (NeZero.ne 7) F₅) ^ 3) =
      3 * (F₀ ^ 2 * F₂ + F₀ * F₁ ^ 2 + PowerSeries.X * F₂ ^ 2 * F₅)) ∧
    (PowerSeries.dissect 7 4 ((PowerSeries.expand 7 (NeZero.ne 7) F₀ +
        PowerSeries.X * PowerSeries.expand 7 (NeZero.ne 7) F₁ +
        PowerSeries.X ^ 2 * PowerSeries.expand 7 (NeZero.ne 7) F₂ +
        PowerSeries.X ^ 5 * PowerSeries.expand 7 (NeZero.ne 7) F₅) ^ 3) =
      3 * (F₀ * F₂ ^ 2 + F₁ ^ 2 * F₂ + PowerSeries.X * F₁ * F₅ ^ 2)) ∧
    (PowerSeries.dissect 7 5 ((PowerSeries.expand 7 (NeZero.ne 7) F₀ +
        PowerSeries.X * PowerSeries.expand 7 (NeZero.ne 7) F₁ +
        PowerSeries.X ^ 2 * PowerSeries.expand 7 (NeZero.ne 7) F₂ +
        PowerSeries.X ^ 5 * PowerSeries.expand 7 (NeZero.ne 7) F₅) ^ 3) =
      3 * (F₀ ^ 2 * F₅ + F₁ * F₂ ^ 2 + PowerSeries.X * F₂ * F₅ ^ 2)) ∧
    (PowerSeries.dissect 7 6 ((PowerSeries.expand 7 (NeZero.ne 7) F₀ +
        PowerSeries.X * PowerSeries.expand 7 (NeZero.ne 7) F₁ +
        PowerSeries.X ^ 2 * PowerSeries.expand 7 (NeZero.ne 7) F₂ +
        PowerSeries.X ^ 5 * PowerSeries.expand 7 (NeZero.ne 7) F₅) ^ 3) =
      6 * (F₀ * F₁ * F₅) + F₂ ^ 3) := by
  let E := PowerSeries.expand 7 (NeZero.ne 7) (R := ℤ)
  set A₀ := E F₀; set A₁ := E F₁; set A₂ := E F₂; set A₅ := E F₅
  have hX7 : (PowerSeries.X : ℤ⟦X⟧) ^ 7 = E PowerSeries.X :=
    (PowerSeries.expand_X 7 (NeZero.ne 7)).symm
  have hX2 : (PowerSeries.X : ℤ⟦X⟧) ^ 14 = E (PowerSeries.X ^ 2) := by
    rw [map_pow, ← hX7, ← pow_mul]
  have hcube :
      (A₀ + PowerSeries.X * A₁ + PowerSeries.X ^ 2 * A₂ + PowerSeries.X ^ 5 * A₅) ^ 3 =
        PowerSeries.X ^ 0 * E (F₀ ^ 3 + PowerSeries.X * (6 * F₀ * F₂ * F₅ + 3 * F₁ ^ 2 * F₅)) +
        PowerSeries.X ^ 1 * E (3 * F₀ ^ 2 * F₁ + PowerSeries.X * (6 * F₁ * F₂ * F₅) +
          PowerSeries.X ^ 2 * F₅ ^ 3) +
        PowerSeries.X ^ 2 * E (3 * (F₀ ^ 2 * F₂ + F₀ * F₁ ^ 2 + PowerSeries.X * F₂ ^ 2 * F₅)) +
        PowerSeries.X ^ 3 * E (6 * F₀ * F₁ * F₂ + F₁ ^ 3 + PowerSeries.X * (3 * F₀ * F₅ ^ 2)) +
        PowerSeries.X ^ 4 * E (3 * (F₀ * F₂ ^ 2 + F₁ ^ 2 * F₂ + PowerSeries.X * F₁ * F₅ ^ 2)) +
        PowerSeries.X ^ 5 * E (3 * (F₀ ^ 2 * F₅ + F₁ * F₂ ^ 2 + PowerSeries.X * F₂ * F₅ ^ 2)) +
        PowerSeries.X ^ 6 * E (6 * (F₀ * F₁ * F₅) + F₂ ^ 3) := by
    simp only [A₀, A₁, A₂, A₅, map_add, map_mul, map_pow, map_ofNat, ← hX7, ← hX2]
    ring
  have hdis : ∀ (r : ℕ) (_ : r < 7) (G₀ G₁ G₂ G₃ G₄ G₅ G₆ : ℤ⟦X⟧),
      PowerSeries.dissect 7 r (
        PowerSeries.X ^ 0 * E G₀ + PowerSeries.X ^ 1 * E G₁ + PowerSeries.X ^ 2 * E G₂ +
        PowerSeries.X ^ 3 * E G₃ + PowerSeries.X ^ 4 * E G₄ + PowerSeries.X ^ 5 * E G₅ +
        PowerSeries.X ^ 6 * E G₆) =
        (if 0 = r then G₀ else 0) + (if 1 = r then G₁ else 0) + (if 2 = r then G₂ else 0) +
        (if 3 = r then G₃ else 0) + (if 4 = r then G₄ else 0) + (if 5 = r then G₅ else 0) +
        (if 6 = r then G₆ else 0) := by
    intro r hr G₀ G₁ G₂ G₃ G₄ G₅ G₆
    dsimp only [E]
    simp only [PowerSeries.dissect_add]
    rw [dissect_X_pow_mul_expand (NeZero.ne 7) hr (by decide : 0 < 7),
      dissect_X_pow_mul_expand (NeZero.ne 7) hr (by decide : 1 < 7),
      dissect_X_pow_mul_expand (NeZero.ne 7) hr (by decide : 2 < 7),
      dissect_X_pow_mul_expand (NeZero.ne 7) hr (by decide : 3 < 7),
      dissect_X_pow_mul_expand (NeZero.ne 7) hr (by decide : 4 < 7),
      dissect_X_pow_mul_expand (NeZero.ne 7) hr (by decide : 5 < 7),
      dissect_X_pow_mul_expand (NeZero.ne 7) hr (by decide : 6 < 7)]
  change (PowerSeries.dissect 7 2
      ((A₀ + PowerSeries.X * A₁ + PowerSeries.X ^ 2 * A₂ + PowerSeries.X ^ 5 * A₅) ^ 3) = _) ∧ _
  rw [hcube]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [rw [hdis 2 (by decide)]; rw [hdis 4 (by decide)];
    rw [hdis 5 (by decide)]; rw [hdis 6 (by decide)]] <;> simp

private lemma int_three_ne_zero_ps : (3 : ℤ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg PowerSeries.constantCoeff h
  rw [map_ofNat] at this
  norm_num at this

private lemma int_six_ne_zero_ps : (6 : ℤ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg PowerSeries.constantCoeff h
  rw [map_ofNat] at this
  norm_num at this

/-- Cubic relation from the $(7, 6)$-dissection of `(pentagonalSeries ℤ) ^ 3`:
$F_0 F_1 F_5 = F_2^3$. -/
theorem pentagonalSeries_dissect_rel_six :
    PowerSeries.dissect 7 0 (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.dissect 7 1 (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.dissect 7 5 (PowerSeries.pentagonalSeries ℤ) -
      PowerSeries.dissect 7 2 (PowerSeries.pentagonalSeries ℤ) ^ 3 = 0 := by
  have h1 := congrArg (PowerSeries.dissect 7 6)
    (PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries ℤ)
  rw [dissect_seven_six_jacobiCubeSeries] at h1
  have hF2 : PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.jacobiCubeSeries ℤ) =
      -PowerSeries.dissect 7 2 (PowerSeries.pentagonalSeries ℤ) ^ 3 := by
    rw [← PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries ℤ, map_pow,
      dissect_seven_two_pentagonalSeries]
    ring
  rw [hF2, show PowerSeries.C (-7 : ℤ) = -7 by simp] at h1
  conv_lhs at h1 => rw [pentagonalSeries_seven_dissection]
  rw [(dissect_seven_cube_expand _ _ _ _).2.2.2] at h1
  have h6 : 6 * (PowerSeries.dissect 7 0 (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.dissect 7 1 (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.dissect 7 5 (PowerSeries.pentagonalSeries ℤ) -
      PowerSeries.dissect 7 2 (PowerSeries.pentagonalSeries ℤ) ^ 3) = 0 := by
    linear_combination h1
  exact mul_left_cancel₀ int_six_ne_zero_ps (by rw [h6, mul_zero])

/-- Cubic relation from the $(7, 2)$-dissection of `(pentagonalSeries ℤ) ^ 3`:
$F_0^2 F_2 + F_0 F_1^2 + X F_2^2 F_5 = 0$. -/
theorem pentagonalSeries_dissect_rel_two :
    PowerSeries.dissect 7 0 (PowerSeries.pentagonalSeries ℤ) ^ 2 *
        PowerSeries.dissect 7 2 (PowerSeries.pentagonalSeries ℤ) +
      PowerSeries.dissect 7 0 (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.dissect 7 1 (PowerSeries.pentagonalSeries ℤ) ^ 2 +
      PowerSeries.X * PowerSeries.dissect 7 2 (PowerSeries.pentagonalSeries ℤ) ^ 2 *
        PowerSeries.dissect 7 5 (PowerSeries.pentagonalSeries ℤ) = 0 := by
  have h1 := congrArg (PowerSeries.dissect 7 2)
    (PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries ℤ)
  rw [dissect_seven_two_jacobiCubeSeries] at h1
  conv_lhs at h1 => rw [pentagonalSeries_seven_dissection]
  rw [(dissect_seven_cube_expand _ _ _ _).1] at h1
  exact mul_left_cancel₀ int_three_ne_zero_ps (by rw [h1, mul_zero])

/-- Cubic relation from the $(7, 4)$-dissection of `(pentagonalSeries ℤ) ^ 3`:
$F_0 F_2^2 + F_1^2 F_2 + X F_1 F_5^2 = 0$. -/
theorem pentagonalSeries_dissect_rel_four :
    PowerSeries.dissect 7 0 (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.dissect 7 2 (PowerSeries.pentagonalSeries ℤ) ^ 2 +
      PowerSeries.dissect 7 1 (PowerSeries.pentagonalSeries ℤ) ^ 2 *
        PowerSeries.dissect 7 2 (PowerSeries.pentagonalSeries ℤ) +
      PowerSeries.X * PowerSeries.dissect 7 1 (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.dissect 7 5 (PowerSeries.pentagonalSeries ℤ) ^ 2 = 0 := by
  have h1 := congrArg (PowerSeries.dissect 7 4)
    (PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries ℤ)
  rw [dissect_seven_four_jacobiCubeSeries] at h1
  conv_lhs at h1 => rw [pentagonalSeries_seven_dissection]
  rw [(dissect_seven_cube_expand _ _ _ _).2.1] at h1
  exact mul_left_cancel₀ int_three_ne_zero_ps (by rw [h1, mul_zero])

/-- Cubic relation from the $(7, 5)$-dissection of `(pentagonalSeries ℤ) ^ 3`:
$F_0^2 F_5 + F_1 F_2^2 + X F_2 F_5^2 = 0$. -/
theorem pentagonalSeries_dissect_rel_five :
    PowerSeries.dissect 7 0 (PowerSeries.pentagonalSeries ℤ) ^ 2 *
        PowerSeries.dissect 7 5 (PowerSeries.pentagonalSeries ℤ) +
      PowerSeries.dissect 7 1 (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.dissect 7 2 (PowerSeries.pentagonalSeries ℤ) ^ 2 +
      PowerSeries.X * PowerSeries.dissect 7 2 (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.dissect 7 5 (PowerSeries.pentagonalSeries ℤ) ^ 2 = 0 := by
  have h1 := congrArg (PowerSeries.dissect 7 5)
    (PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries ℤ)
  rw [dissect_seven_five_jacobiCubeSeries] at h1
  conv_lhs at h1 => rw [pentagonalSeries_seven_dissection]
  rw [(dissect_seven_cube_expand _ _ _ _).2.2.1] at h1
  exact mul_left_cancel₀ int_three_ne_zero_ps (by rw [h1, mul_zero])

/-! ### 3. $7 \times 7$ Multiplication Matrix Determinant and Cofactor Identities -/

private def row7 {A : Type*} (a0 a1 a2 a3 a4 a5 a6 : A) : Fin 7 → A :=
  Fin.cases a0 <| Fin.cases a1 <| Fin.cases a2 <| Fin.cases a3 <|
    Fin.cases a4 <| Fin.cases a5 <| Fin.cases a6 Fin.elim0

private def multMat7 {A : Type*} [CommRing A] (F₀ F₁ F₅ q w : A) :
    Matrix (Fin 7) (Fin 7) A :=
  Matrix.of <|
    Fin.cases (row7 (-F₀) 0 (-(q * F₅)) 0 0 (q * w) (-(q * F₁))) <|
    Fin.cases (row7 (-F₁) (-F₀) 0 (-(q * F₅)) 0 0 (q * w)) <|
    Fin.cases (row7 w (-F₁) (-F₀) 0 (-(q * F₅)) 0 0) <|
    Fin.cases (row7 0 w (-F₁) (-F₀) 0 (-(q * F₅)) 0) <|
    Fin.cases (row7 0 0 w (-F₁) (-F₀) 0 (-(q * F₅))) <|
    Fin.cases (row7 (-F₅) 0 0 w (-F₁) (-F₀) 0) <|
    Fin.cases (row7 0 (-F₅) 0 0 w (-F₁) (-F₀)) Fin.elim0

private def polyS3 {A : Type*} [CommRing A] (F₀ F₁ F₅ q : A) : A :=
  F₀ ^ 3 * F₁ + q * F₁ ^ 3 * F₅ + q ^ 2 * F₀ * F₅ ^ 3

private def polyW2 {A : Type*} [CommRing A] (F₀ F₁ F₅ q : A) : A :=
  F₀ ^ 2 * F₁ ^ 3 + q * F₀ ^ 3 * F₅ ^ 2 + q ^ 2 * F₁ ^ 2 * F₅ ^ 3

private def polyW1 {A : Type*} [CommRing A] (F₀ F₁ F₅ q : A) : A :=
  F₀ ^ 5 * F₅ + F₀ * F₁ ^ 5 + q * F₀ ^ 2 * F₁ ^ 2 * F₅ ^ 2 + q ^ 3 * F₁ * F₅ ^ 5

private def polyW0 {A : Type*} [CommRing A] (F₀ F₁ F₅ q : A) : A :=
  F₀ ^ 7 + q * F₁ ^ 7 + q ^ 5 * F₅ ^ 7 + 7 * q * F₀ ^ 4 * F₁ ^ 2 * F₅ +
    7 * q ^ 2 * F₀ * F₁ ^ 4 * F₅ ^ 2 + 7 * q ^ 3 * F₀ ^ 2 * F₁ * F₅ ^ 4

private lemma det_fin_three_succ {A : Type*} [CommRing A] (M : Matrix (Fin 3) (Fin 3) A) :
    M.det =
      M 0 0 * (M (Fin.succ 0) (Fin.succ 0) * M (Fin.succ (Fin.succ 0)) (Fin.succ (Fin.succ 0)) -
        M (Fin.succ 0) (Fin.succ (Fin.succ 0)) * M (Fin.succ (Fin.succ 0)) (Fin.succ 0)) -
      M 0 (Fin.succ 0) * (M (Fin.succ 0) 0 * M (Fin.succ (Fin.succ 0)) (Fin.succ (Fin.succ 0)) -
        M (Fin.succ 0) (Fin.succ (Fin.succ 0)) * M (Fin.succ (Fin.succ 0)) 0) +
      M 0 (Fin.succ (Fin.succ 0)) * (M (Fin.succ 0) 0 * M (Fin.succ (Fin.succ 0)) (Fin.succ 0) -
        M (Fin.succ 0) (Fin.succ 0) * M (Fin.succ (Fin.succ 0)) 0) := by
  have h1 : (1 : Fin 3) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 3) = Fin.succ (Fin.succ 0) := rfl
  rw [Matrix.det_fin_three, h1, h2]
  ring

private lemma det_fin_four {A : Type*} [CommRing A] (M : Matrix (Fin 4) (Fin 4) A) :
    M.det =
      let i0 : Fin 4 := 0
      let i1 : Fin 4 := Fin.succ 0
      let i2 : Fin 4 := Fin.succ (Fin.succ 0)
      let i3 : Fin 4 := Fin.succ (Fin.succ (Fin.succ 0))
      M i0 i0 * (M i1 i1 * (M i2 i2 * M i3 i3 - M i2 i3 * M i3 i2) -
        M i1 i2 * (M i2 i1 * M i3 i3 - M i2 i3 * M i3 i1) +
        M i1 i3 * (M i2 i1 * M i3 i2 - M i2 i2 * M i3 i1)) -
      M i0 i1 * (M i1 i0 * (M i2 i2 * M i3 i3 - M i2 i3 * M i3 i2) -
        M i1 i2 * (M i2 i0 * M i3 i3 - M i2 i3 * M i3 i0) +
        M i1 i3 * (M i2 i0 * M i3 i2 - M i2 i2 * M i3 i0)) +
      M i0 i2 * (M i1 i0 * (M i2 i1 * M i3 i3 - M i2 i3 * M i3 i1) -
        M i1 i1 * (M i2 i0 * M i3 i3 - M i2 i3 * M i3 i0) +
        M i1 i3 * (M i2 i0 * M i3 i1 - M i2 i1 * M i3 i0)) -
      M i0 i3 * (M i1 i0 * (M i2 i1 * M i3 i2 - M i2 i2 * M i3 i1) -
        M i1 i1 * (M i2 i0 * M i3 i2 - M i2 i2 * M i3 i0) +
        M i1 i2 * (M i2 i0 * M i3 i1 - M i2 i1 * M i3 i0)) := by
  simp only [Matrix.det_succ_row_zero (n := 3), det_fin_three_succ, Matrix.submatrix_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, pow_zero, pow_succ,
    Fin.zero_succAbove, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, mul_neg, neg_mul,
    neg_neg, mul_one, one_mul, add_zero]
  ring

private lemma det_fin_six_expand {A : Type*} [CommRing A] (M : Matrix (Fin 6) (Fin 6) A) :
    M.det = ∑ j : Fin 6, (-1 : A) ^ (j : ℕ) * M 0 j *
      ∑ k : Fin 5, (-1 : A) ^ (k : ℕ) * M (Fin.succ 0) (j.succAbove k) *
        ((M.submatrix Fin.succ j.succAbove).submatrix Fin.succ k.succAbove).det := by
  rw [Matrix.det_succ_row_zero (n := 5)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.det_succ_row_zero (n := 4)]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp only [Matrix.submatrix_apply]

private lemma det_multMat7_minors {A : Type*} [CommRing A] (F₀ F₁ F₅ q w : A) :
    ((multMat7 F₀ F₁ F₅ q w).submatrix Fin.succ (0 : Fin 7).succAbove).det =
      F₅ ^ 3 * q ^ 3 * w ^ 3 + 2 * F₁ * F₅ * q ^ 2 * w ^ 4 + F₁ ^ 4 * F₅ ^ 2 * q ^ 2 +
        F₁ ^ 5 * q * w + 2 * F₀ * F₁ * F₅ ^ 4 * q ^ 3 + 2 * F₀ * F₁ ^ 2 * F₅ ^ 2 * q ^ 2 * w +
        4 * F₀ * F₁ ^ 3 * q * w ^ 2 + 6 * F₀ ^ 2 * F₅ ^ 2 * q ^ 2 * w ^ 2 +
        3 * F₀ ^ 2 * F₁ * q * w ^ 3 + 4 * F₀ ^ 3 * F₁ ^ 2 * F₅ * q +
        5 * F₀ ^ 4 * F₅ * q * w + F₀ ^ 6 ∧
    ((multMat7 F₀ F₁ F₅ q w).submatrix Fin.succ
        (Fin.succ (Fin.succ 0) : Fin 7).succAbove).det =
      F₅ ^ 6 * q ^ 4 + 5 * F₁ * F₅ ^ 4 * q ^ 3 * w + 6 * F₁ ^ 2 * F₅ ^ 2 * q ^ 2 * w ^ 2 +
        F₁ ^ 3 * q * w ^ 3 + 3 * F₀ * F₅ ^ 2 * q ^ 2 * w ^ 3 + 2 * F₀ * F₁ * q * w ^ 4 +
        2 * F₀ * F₁ ^ 4 * F₅ * q + 4 * F₀ ^ 2 * F₁ * F₅ ^ 3 * q ^ 2 +
        2 * F₀ ^ 2 * F₁ ^ 2 * F₅ * q * w + 4 * F₀ ^ 3 * F₅ * q * w ^ 2 +
        F₀ ^ 4 * F₁ ^ 2 + F₀ ^ 5 * w ∧
    ((multMat7 F₀ F₁ F₅ q w).submatrix Fin.succ
        (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) : Fin 7).succAbove).det =
      -(q * w ^ 6) + F₁ * F₅ ^ 5 * q ^ 3 + 4 * F₁ ^ 2 * F₅ ^ 3 * q ^ 2 * w +
        3 * F₁ ^ 3 * F₅ * q * w ^ 2 + 3 * F₀ * F₅ ^ 3 * q ^ 2 * w ^ 2 +
        8 * F₀ * F₁ * F₅ * q * w ^ 3 + F₀ * F₁ ^ 5 + F₀ ^ 2 * F₁ ^ 2 * F₅ ^ 2 * q +
        4 * F₀ ^ 2 * F₁ ^ 3 * w + 4 * F₀ ^ 3 * F₅ ^ 2 * q * w +
        3 * F₀ ^ 3 * F₁ * w ^ 2 + F₀ ^ 5 * F₅ ∧
    ((multMat7 F₀ F₁ F₅ q w).submatrix Fin.succ
        (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) :
          Fin 7).succAbove).det =
      F₅ ^ 5 * q ^ 3 * w + 4 * F₁ * F₅ ^ 3 * q ^ 2 * w ^ 2 +
        3 * F₁ ^ 2 * F₅ * q * w ^ 3 + F₁ ^ 6 + 2 * F₀ * F₅ * q * w ^ 4 +
        4 * F₀ * F₁ ^ 3 * F₅ ^ 2 * q + 5 * F₀ * F₁ ^ 4 * w +
        F₀ ^ 2 * F₅ ^ 4 * q ^ 2 + 2 * F₀ ^ 2 * F₁ * F₅ ^ 2 * q * w +
        6 * F₀ ^ 2 * F₁ ^ 2 * w ^ 2 + F₀ ^ 3 * w ^ 3 + 2 * F₀ ^ 4 * F₁ * F₅ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [det_fin_six_expand]
    dsimp only [multMat7]
    simp only [det_fin_four, Matrix.submatrix_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.zero_succAbove, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Matrix.of_apply,
      row7, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ, pow_zero, pow_succ,
      mul_neg, neg_mul, neg_neg, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    ring

private lemma det_multMat7 {A : Type*} [CommRing A] (F₀ F₁ F₅ q w : A) :
    (multMat7 F₀ F₁ F₅ q w).det =
      q ^ 2 * w ^ 7 - 14 * q ^ 2 * (F₀ * F₁ * F₅) * w ^ 4 - 7 * q * polyS3 F₀ F₁ F₅ q * w ^ 3 -
        14 * q * polyW2 F₀ F₁ F₅ q * w ^ 2 - 7 * q * polyW1 F₀ F₁ F₅ q * w -
        polyW0 F₀ F₁ F₅ q := by
  obtain ⟨hm0, hm2, hm5, hm6⟩ := det_multMat7_minors F₀ F₁ F₅ q w
  dsimp only [polyS3, polyW2, polyW1, polyW0]
  rw [Matrix.det_succ_row_zero (n := 6)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, pow_zero, pow_succ]
  rw [hm0, hm2, hm5, hm6]
  dsimp only [multMat7]
  simp only [Matrix.of_apply, row7, Fin.cases_zero, Fin.cases_succ, mul_neg, neg_mul, neg_neg,
    mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  ring

private def polyE6 {A : Type*} [CommRing A] (F₀ F₁ F₂ F₅ : A) : A :=
  F₀ * F₁ * F₅ - F₂ ^ 3

private def polyE2 {A : Type*} [CommRing A] (F₀ F₁ F₂ F₅ q : A) : A :=
  F₀ ^ 2 * F₂ + F₀ * F₁ ^ 2 + q * F₂ ^ 2 * F₅

private def polyE4 {A : Type*} [CommRing A] (F₀ F₁ F₂ F₅ q : A) : A :=
  F₀ * F₂ ^ 2 + F₁ ^ 2 * F₂ + q * F₁ * F₅ ^ 2

private def polyE5 {A : Type*} [CommRing A] (F₀ F₁ F₂ F₅ q : A) : A :=
  F₀ ^ 2 * F₅ + F₁ * F₂ ^ 2 + q * F₂ * F₅ ^ 2

private lemma polyW2_eq_of_rel {A : Type*} [CommRing A] (F₀ F₁ F₂ F₅ q : A) :
    polyW2 F₀ F₁ F₅ q + F₂ * polyS3 F₀ F₁ F₅ q + 3 * q * F₂ ^ 5 =
      -(3 * q * F₂ ^ 2) * polyE6 F₀ F₁ F₂ F₅ + F₀ * F₁ * polyE2 F₀ F₁ F₂ F₅ q +
        q * F₁ * F₅ * polyE4 F₀ F₁ F₂ F₅ q + q * F₀ * F₅ * polyE5 F₀ F₁ F₂ F₅ q := by
  dsimp only [polyW2, polyS3, polyE6, polyE2, polyE4, polyE5]
  ring

private lemma polyW1_eq_of_rel {A : Type*} [CommRing A] (F₀ F₁ F₂ F₅ q : A) :
    polyW1 F₀ F₁ F₅ q - 4 * q * F₂ ^ 6 =
      (4 * q * F₂ ^ 3 + 2 * q * F₀ * F₁ * F₅) * polyE6 F₀ F₁ F₂ F₅ +
        (F₁ ^ 3 - q * F₀ * F₅ ^ 2 - F₀ * F₁ * F₂) * polyE2 F₀ F₁ F₂ F₅ q +
        (q ^ 2 * F₅ ^ 3 - q * F₁ * F₂ * F₅) * polyE4 F₀ F₁ F₂ F₅ q +
        F₀ ^ 3 * polyE5 F₀ F₁ F₂ F₅ q := by
  dsimp only [polyW1, polyE6, polyE2, polyE4, polyE5]
  ring

private lemma polyW0_mul_eq_of_rel {A : Type*} [CommRing A] (F₀ F₁ F₂ F₅ q : A) :
    F₂ * polyW0 F₀ F₁ F₅ q + polyS3 F₀ F₁ F₅ q ^ 2 -
        5 * q * F₂ ^ 4 * polyS3 F₀ F₁ F₅ q + 9 * q ^ 2 * F₂ ^ 8 =
      (-(9 * q ^ 2 * F₂ ^ 5) + 3 * q ^ 3 * F₁ ^ 2 * F₅ ^ 3 + 4 * q ^ 2 * F₁ ^ 3 * F₂ * F₅ +
          8 * q ^ 3 * F₀ * F₂ * F₅ ^ 3 - 6 * q ^ 2 * F₀ * F₁ * F₂ ^ 2 * F₅ +
          2 * q * F₀ ^ 2 * F₁ ^ 3 + 2 * q ^ 2 * F₀ ^ 3 * F₅ ^ 2 + 8 * q * F₀ ^ 3 * F₁ * F₂) *
          polyE6 F₀ F₁ F₂ F₅ +
        (-(q ^ 3 * F₁ * F₅ ^ 4) + 3 * q ^ 2 * F₁ ^ 2 * F₂ * F₅ ^ 2 - q * F₁ ^ 3 * F₂ ^ 2 +
          3 * q ^ 2 * F₀ * F₂ ^ 2 * F₅ ^ 2 + 3 * q * F₀ * F₁ * F₂ ^ 3 -
          q * F₀ ^ 3 * F₂ * F₅ + F₀ ^ 5) * polyE2 F₀ F₁ F₂ F₅ q +
        q * F₁ ^ 5 * polyE4 F₀ F₁ F₂ F₅ q + q ^ 4 * F₅ ^ 5 * polyE5 F₀ F₁ F₂ F₅ q := by
  dsimp only [polyW0, polyS3, polyE6, polyE2, polyE4, polyE5]
  ring

private lemma mul_det_multMat7_of_rels {A : Type*} [CommRing A] {F₀ F₁ F₂ F₅ q : A} (w : A)
    (h6 : polyE6 F₀ F₁ F₂ F₅ = 0) (h2 : polyE2 F₀ F₁ F₂ F₅ q = 0)
    (h4 : polyE4 F₀ F₁ F₂ F₅ q = 0) (h5 : polyE5 F₀ F₁ F₂ F₅ q = 0) :
    F₂ * (multMat7 F₀ F₁ F₅ q w).det =
      F₂ * (q ^ 2 * w ^ 7 - 14 * q ^ 2 * F₂ ^ 3 * w ^ 4 -
          7 * q * polyS3 F₀ F₁ F₅ q * w ^ 3 -
          14 * q * (-(F₂ * polyS3 F₀ F₁ F₅ q) - 3 * q * F₂ ^ 5) * w ^ 2 -
          7 * q * (4 * q * F₂ ^ 6) * w) +
        (polyS3 F₀ F₁ F₅ q ^ 2 - 5 * q * F₂ ^ 4 * polyS3 F₀ F₁ F₅ q + 9 * q ^ 2 * F₂ ^ 8) := by
  have hF015 : F₀ * F₁ * F₅ = F₂ ^ 3 := by
    have := h6; dsimp only [polyE6] at this; exact sub_eq_zero.mp this
  have hW2 : polyW2 F₀ F₁ F₅ q = -(F₂ * polyS3 F₀ F₁ F₅ q) - 3 * q * F₂ ^ 5 := by
    have h := polyW2_eq_of_rel F₀ F₁ F₂ F₅ q
    rw [h6, h2, h4, h5] at h
    linear_combination h
  have hW1 : polyW1 F₀ F₁ F₅ q = 4 * q * F₂ ^ 6 := by
    have h := polyW1_eq_of_rel F₀ F₁ F₂ F₅ q
    rw [h6, h2, h4, h5] at h
    linear_combination h
  have hW0 : F₂ * polyW0 F₀ F₁ F₅ q =
      -(polyS3 F₀ F₁ F₅ q ^ 2 - 5 * q * F₂ ^ 4 * polyS3 F₀ F₁ F₅ q + 9 * q ^ 2 * F₂ ^ 8) := by
    have h := polyW0_mul_eq_of_rel F₀ F₁ F₂ F₅ q
    rw [h6, h2, h4, h5] at h
    linear_combination h
  rw [det_multMat7, hF015, hW2, hW1]
  linear_combination -hW0

private lemma mul_det_multMat7_at_neg {A : Type*} [CommRing A] {F₀ F₁ F₂ F₅ q : A}
    (h6 : polyE6 F₀ F₁ F₂ F₅ = 0) (h2 : polyE2 F₀ F₁ F₂ F₅ q = 0)
    (h4 : polyE4 F₀ F₁ F₂ F₅ q = 0) (h5 : polyE5 F₀ F₁ F₂ F₅ q = 0) :
    F₂ * (multMat7 F₀ F₁ F₅ q (-F₂)).det = (polyS3 F₀ F₁ F₅ q + 8 * q * F₂ ^ 4) ^ 2 := by
  rw [mul_det_multMat7_of_rels (-F₂) h6 h2 h4 h5]
  ring

private lemma mul_det_multMat7_at_xi_T {A : Type*} [CommRing A] {F₀ F₁ F₂ F₅ q w xi T : A}
    (h6 : polyE6 F₀ F₁ F₂ F₅ = 0) (h2 : polyE2 F₀ F₁ F₂ F₅ q = 0)
    (h4 : polyE4 F₀ F₁ F₂ F₅ q = 0) (h5 : polyE5 F₀ F₁ F₂ F₅ q = 0)
    (hw : w = -(F₂ * (xi + 1))) (hS : polyS3 F₀ F₁ F₅ q = -(q * F₂ ^ 4 * (T + 8))) :
    F₂ * (multMat7 F₀ F₁ F₅ q w).det =
      q ^ 2 * F₂ ^ 8 *
        (T ^ 2 - T * (49 * xi + 35 * xi ^ 2 + 7 * xi ^ 3) -
          (343 * xi + 343 * xi ^ 2 + 147 * xi ^ 3 + 49 * xi ^ 4 +
            21 * xi ^ 5 + 7 * xi ^ 6 + xi ^ 7)) := by
  rw [mul_det_multMat7_of_rels w h6 h2 h4 h5, hw, hS]
  ring

private lemma vecMul_multMat7 {A : Type*} [CommRing A] (F₀ F₁ F₅ q w z : A) (hz : z ^ 7 = q) :
    Matrix.vecMul (fun i : Fin 7 ↦ z ^ (i : ℕ)) (multMat7 F₀ F₁ F₅ q w) =
      (w * z ^ 2 - F₀ - F₁ * z - F₅ * z ^ 5) • (fun i : Fin 7 ↦ z ^ (i : ℕ)) := by
  rw [← hz]
  ext j
  have hj : j = 0 ∨ j = Fin.succ 0 ∨ j = Fin.succ (Fin.succ 0) ∨
      j = Fin.succ (Fin.succ (Fin.succ 0)) ∨
      j = Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))) ∨
      j = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) ∨
      j = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) := by
    fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
        Fin.sum_univ_zero, multMat7, row7, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        Fin.val_zero, Fin.val_succ, mul_zero, add_zero, zero_add]
      norm_num
      ring

private lemma map_multMat7 {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (F₀ F₁ F₅ q w : A) :
    (multMat7 F₀ F₁ F₅ q w).map f = multMat7 (f F₀) (f F₁) (f F₅) (f q) (f w) := by
  ext i j
  have hi : i = 0 ∨ i = Fin.succ 0 ∨ i = Fin.succ (Fin.succ 0) ∨
      i = Fin.succ (Fin.succ (Fin.succ 0)) ∨
      i = Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))) ∨
      i = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) ∨
      i = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) := by
    fin_cases i <;> simp
  have hj : j = 0 ∨ j = Fin.succ 0 ∨ j = Fin.succ (Fin.succ 0) ∨
      j = Fin.succ (Fin.succ (Fin.succ 0)) ∨
      j = Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))) ∨
      j = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) ∨
      j = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) := by
    fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Matrix.map_apply, multMat7, row7, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      map_neg, map_mul, map_zero]

/-! ### 4. Norm Product via 7th Roots of Unity and the $S_3$ Quartic Identity -/

private lemma mapC_pentagonalSeries :
    PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.pentagonalSeries ℂ := by
  ext n
  rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal,
      PowerSeries.coeff_pentagonalSeries_pentagonal]
    simp
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero _ hn,
      PowerSeries.coeff_pentagonalSeries_eq_zero _ hn, map_zero]

private lemma rescale_expand_of_pow_eq_one {R : Type*} [CommRing R] {a : R} {m : ℕ}
    (hm : m ≠ 0) (ha : a ^ m = 1) (g : R⟦X⟧) :
    PowerSeries.rescale a (PowerSeries.expand m hm g) = PowerSeries.expand m hm g := by
  ext n
  rw [PowerSeries.coeff_rescale]
  by_cases hd : m ∣ n
  · obtain ⟨k, rfl⟩ := hd
    rw [PowerSeries.coeff_expand_mul, pow_mul, ha, one_pow, one_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd m hm _ hd, mul_zero]

private lemma prod_range_seven_one_sub_C_mul {μ : ℂ} (hμ : IsPrimitiveRoot μ 7) (Y : ℂ⟦X⟧) :
    ∏ r ∈ Finset.range 7, (1 - PowerSeries.C (μ ^ r) * Y) = 1 - Y ^ 7 := by
  have hinv : IsPrimitiveRoot μ⁻¹ 7 := hμ.inv
  have hpoly : (Polynomial.X ^ 7 - 1 : Polynomial ℂ) =
      ∏ r ∈ Finset.range 7, (Polynomial.X - Polynomial.C (μ⁻¹ ^ r)) := by
    simpa using X_pow_sub_C_eq_prod hinv (by decide : 0 < 7) (one_pow 7)
  have hprod_mu : ∏ r ∈ Finset.range 7, μ ^ r = 1 := by
    rw [Finset.prod_pow_eq_pow_sum, show ∑ r ∈ Finset.range 7, r = 7 * 3 by decide,
      pow_mul, hμ.pow_eq_one, one_pow]
  have hpoly2 : (1 - Polynomial.X ^ 7 : Polynomial ℂ) =
      ∏ r ∈ Finset.range 7, (1 - Polynomial.C (μ ^ r) * Polynomial.X) := by
    have hfac : ∀ r ∈ Finset.range 7,
        (1 - Polynomial.C (μ ^ r) * Polynomial.X) =
          -(Polynomial.C (μ ^ r) * (Polynomial.X - Polynomial.C (μ⁻¹ ^ r))) := by
      intro r _
      have hmul : μ ^ r * μ⁻¹ ^ r = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (hμ.ne_zero (by decide)), one_pow]
      calc (1 - Polynomial.C (μ ^ r) * Polynomial.X)
          = Polynomial.C (μ ^ r * μ⁻¹ ^ r) - Polynomial.C (μ ^ r) * Polynomial.X := by
              rw [hmul, map_one]
        _ = -(Polynomial.C (μ ^ r) * (Polynomial.X - Polynomial.C (μ⁻¹ ^ r))) := by
              rw [map_mul]; ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_neg, Finset.card_range,
      show (-1 : Polynomial ℂ) ^ 7 = -1 by norm_num, Finset.prod_mul_distrib,
      ← map_prod, hprod_mu, map_one, one_mul, ← hpoly]
    ring
  have hev := congrArg (Polynomial.eval₂RingHom PowerSeries.C Y) hpoly2.symm
  simpa only [map_prod, map_sub, map_one, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X, Polynomial.eval₂_C] using hev

private lemma tprod_one_sub_C_mul_X_pow (a : ℂ) :
    (∏' n : ℕ, (1 - (PowerSeries.C a * PowerSeries.X : ℂ⟦X⟧) ^ (n + 1))) =
      PowerSeries.rescale a (PowerSeries.pentagonalSeries ℂ) := by
  refine HasProd.tprod_eq ?_
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℂ d] with s hs
  have hmap : ∏ n ∈ s, (1 - (PowerSeries.C a * PowerSeries.X : ℂ⟦X⟧) ^ (n + 1)) =
      PowerSeries.rescale a (∏ n ∈ s, (1 - (PowerSeries.X : ℂ⟦X⟧) ^ (n + 1))) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [map_sub, map_one, map_pow, PowerSeries.rescale_X]
  rw [hmap, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, hs]

private lemma X_pow_dvd_prod_sub_one {R : Type*} [CommRing R] {s : Finset ℕ}
    {f : ℕ → R⟦X⟧} {d : ℕ} (hf : ∀ r ∈ s, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ f r - 1) :
    (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ (∏ r ∈ s, f r) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha,
      show f a * (∏ r ∈ t, f r) - 1 =
        (f a - 1) * (∏ r ∈ t, f r) + ((∏ r ∈ t, f r) - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hf a (Finset.mem_insert_self a t)) _)
      (ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))

private lemma tprod_prod_range_eq_prod_range_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (k : ℕ) (f : ℕ → ℕ → R⟦X⟧)
    (hf : ∀ r d, ∃ B, ∀ i, B ≤ i → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ f r i - 1) :
    (∏ r ∈ Finset.range k, ∏' i : ℕ, f r i) =
      ∏' i : ℕ, ∏ r ∈ Finset.range k, f r i := by
  induction k with
  | zero => simp only [Finset.prod_range_zero, tprod_one]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, PowerSeries.tprod_mul_tprod]
    · refine congrArg tprod (funext fun i ↦ (Finset.prod_range_succ _ k).symm)
    · intro d
      choose B hB using fun r : Fin k ↦ hf r d
      refine ⟨Finset.univ.sup B, fun i hi ↦ X_pow_dvd_prod_sub_one fun r hr ↦ ?_⟩
      have hrk : r < k := Finset.mem_range.mp hr
      exact hB ⟨r, hrk⟩ i ((Finset.le_sup (Finset.mem_univ (⟨r, hrk⟩ : Fin k))).trans hi)
    · exact hf k

private lemma tprod_pow_const {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (k : ℕ) (g : ℕ → R⟦X⟧)
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g i - 1) :
    (∏' i : ℕ, g i) ^ k = ∏' i : ℕ, g i ^ k := by
  have h := tprod_prod_range_eq_prod_range_tprod k (fun _ i ↦ g i) (fun _ ↦ hg)
  simpa only [Finset.prod_const, Finset.card_range] using h

private lemma expand_49_pentagonalSeries_mul_prod_rescale {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7) :
    PowerSeries.expand 49 (NeZero.ne 49) (PowerSeries.pentagonalSeries ℂ) *
        (∏ r ∈ Finset.range 7, PowerSeries.rescale (ζ ^ r) (PowerSeries.pentagonalSeries ℂ)) =
      PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℂ) ^ 8 := by
  let g : ℕ → ℕ → ℂ⟦X⟧ := fun r i ↦ 1 - (PowerSeries.C (ζ ^ r) * PowerSeries.X) ^ (i + 1)
  have hg_dvd : ∀ r d, ∃ B, ∀ i, B ≤ i → (PowerSeries.X : ℂ⟦X⟧) ^ (d + 1) ∣ g r i - 1 := by
    intro r d
    refine ⟨d + 1, fun i hi ↦ ?_⟩
    rw [show g r i - 1 = -(PowerSeries.C (ζ ^ r) ^ (i + 1) * (PowerSeries.X : ℂ⟦X⟧) ^ (i + 1)) by
      dsimp [g]; rw [mul_pow]; ring]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (PowerSeries.X : ℂ⟦X⟧) (by omega)) _)
  have hprod_res :
      (∏ r ∈ Finset.range 7, PowerSeries.rescale (ζ ^ r) (PowerSeries.pentagonalSeries ℂ)) =
        ∏' i : ℕ, ∏ r ∈ Finset.range 7, g r i := by
    calc (∏ r ∈ Finset.range 7, PowerSeries.rescale (ζ ^ r) (PowerSeries.pentagonalSeries ℂ))
        = ∏ r ∈ Finset.range 7, ∏' i : ℕ, g r i :=
            Finset.prod_congr rfl fun r _ ↦ (tprod_one_sub_C_mul_X_pow (ζ ^ r)).symm
      _ = ∏' i : ℕ, ∏ r ∈ Finset.range 7, g r i :=
            tprod_prod_range_eq_prod_range_tprod 7 g hg_dvd
  have hG_dvd : ∀ d, ∃ B, ∀ i, B ≤ i →
      (PowerSeries.X : ℂ⟦X⟧) ^ (d + 1) ∣ (∏ r ∈ Finset.range 7, g r i) - 1 := by
    intro d
    choose B hB using fun r : Fin 7 ↦ hg_dvd r d
    refine ⟨Finset.univ.sup B, fun i hi ↦ X_pow_dvd_prod_sub_one fun r hr ↦ ?_⟩
    have hr7 : r < 7 := Finset.mem_range.mp hr
    exact hB ⟨r, hr7⟩ i ((Finset.le_sup (Finset.mem_univ (⟨r, hr7⟩ : Fin 7))).trans hi)
  have hsplit := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := ℂ) (NeZero.ne 7) hG_dvd
  have hF7_dvd : ∀ d, ∃ B, ∀ i, B ≤ i →
      (PowerSeries.X : ℂ⟦X⟧) ^ (d + 1) ∣
        (1 - (PowerSeries.X : ℂ⟦X⟧) ^ (7 * (i + 1))) - 1 := fun d ↦
    ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (PowerSeries.X : ℂ⟦X⟧) (by omega))⟩
  have h6_eq : (∏' m : ℕ, (1 - (PowerSeries.X : ℂ⟦X⟧) ^ (7 * (7 * m + 6 + 1)))) =
      PowerSeries.expand 49 (NeZero.ne 49) (PowerSeries.pentagonalSeries ℂ) := by
    rw [PowerSeries.expand_pentagonalSeries_eq_tprod (R := ℂ) (NeZero.ne 49)]
    exact congrArg tprod (funext fun m ↦ by rw [show 7 * (7 * m + 6 + 1) = 49 * (m + 1) by ring])
  have hF7_eq : PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℂ) =
      (∏ j ∈ Finset.range 6,
        ∏' m : ℕ, (1 - (PowerSeries.X : ℂ⟦X⟧) ^ (7 * (7 * m + j + 1)))) *
      PowerSeries.expand 49 (NeZero.ne 49) (PowerSeries.pentagonalSeries ℂ) := by
    rw [PowerSeries.expand_pentagonalSeries_eq_tprod (R := ℂ) (NeZero.ne 7),
      PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := ℂ) (NeZero.ne 7) hF7_dvd,
      Finset.prod_range_succ, h6_eq]
  have hnondiv : ∀ j ∈ Finset.range 6,
      (∏' m : ℕ, ∏ r ∈ Finset.range 7, g r (7 * m + j)) =
        ∏' m : ℕ, (1 - (PowerSeries.X : ℂ⟦X⟧) ^ (7 * (7 * m + j + 1))) := by
    intro j hj
    have hj6 : j < 6 := Finset.mem_range.mp hj
    refine congrArg tprod (funext fun m ↦ ?_)
    have hcop : Nat.Coprime (7 * m + j + 1) 7 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr (by omega)).symm
    have hprim : IsPrimitiveRoot (ζ ^ (7 * m + j + 1)) 7 := hζ.pow_of_coprime _ hcop
    have hrewrite : ∏ r ∈ Finset.range 7, g r (7 * m + j) =
        ∏ r ∈ Finset.range 7,
          (1 - PowerSeries.C ((ζ ^ (7 * m + j + 1)) ^ r) *
            (PowerSeries.X : ℂ⟦X⟧) ^ (7 * m + j + 1)) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      dsimp [g]
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm r (7 * m + j + 1)]
    rw [hrewrite, prod_range_seven_one_sub_C_mul hprim, ← pow_mul,
      show (7 * m + j + 1) * 7 = 7 * (7 * m + j + 1) by ring]
  have hdiv6 : (∏' m : ℕ, ∏ r ∈ Finset.range 7, g r (7 * m + 6)) =
      PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℂ) ^ 7 := by
    have hinner : ∀ m : ℕ,
        (∏ r ∈ Finset.range 7, g r (7 * m + 6)) =
          (1 - (PowerSeries.X : ℂ⟦X⟧) ^ (7 * (m + 1))) ^ 7 := fun m ↦ by
      have hconst : ∀ r ∈ Finset.range 7,
          g r (7 * m + 6) = 1 - (PowerSeries.X : ℂ⟦X⟧) ^ (7 * (m + 1)) := fun r _ ↦ by
        dsimp [g]
        rw [mul_pow, ← map_pow, show 7 * m + 6 + 1 = 7 * (m + 1) by omega,
          pow_mul, ← pow_mul ζ r 7, mul_comm r 7, pow_mul ζ 7 r, hζ.pow_eq_one]
        simp only [one_pow, map_one, one_mul]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_range]
    rw [congrArg tprod (funext hinner), ← tprod_pow_const 7 _ hF7_dvd,
      PowerSeries.expand_pentagonalSeries_eq_tprod (R := ℂ) (NeZero.ne 7)]
  rw [hprod_res, hsplit, Finset.prod_range_succ, Finset.prod_congr rfl hnondiv, hdiv6]
  calc PowerSeries.expand 49 (NeZero.ne 49) (PowerSeries.pentagonalSeries ℂ) *
        ((∏ j ∈ Finset.range 6,
            ∏' m : ℕ, (1 - (PowerSeries.X : ℂ⟦X⟧) ^ (7 * (7 * m + j + 1)))) *
          PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℂ) ^ 7)
      = ((∏ j ∈ Finset.range 6,
            ∏' m : ℕ, (1 - (PowerSeries.X : ℂ⟦X⟧) ^ (7 * (7 * m + j + 1)))) *
          PowerSeries.expand 49 (NeZero.ne 49) (PowerSeries.pentagonalSeries ℂ)) *
          PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℂ) ^ 7 := by ring
    _ = PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℂ) ^ 8 := by
        rw [← hF7_eq]; ring

private lemma expand_injective_ps {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    Function.Injective (PowerSeries.expand m hm (R := R)) := fun _ _ h ↦ by
  ext n; simpa only [PowerSeries.coeff_expand_mul] using congrArg (PowerSeries.coeff (m * n)) h

/-- The $S_3$ quartic identity in `ℤ⟦X⟧`:
$F_0^3 F_1 + X F_1^3 F_5 + X^2 F_0 F_5^3 + 8 X F_2^4 = -f_1^4$,
where $F_r = \mathrm{dissect}\ 7\ r\ (\mathrm{pentagonalSeries}\ \mathbb{Z})$ and
$f_1 = \mathrm{pentagonalSeries}\ \mathbb{Z}$. -/
theorem pentagonalSeries_dissect_S3_identity :
    (PowerSeries.dissect 7 0 (PowerSeries.pentagonalSeries ℤ) ^ 3 *
        PowerSeries.dissect 7 1 (PowerSeries.pentagonalSeries ℤ) +
      PowerSeries.X * PowerSeries.dissect 7 1 (PowerSeries.pentagonalSeries ℤ) ^ 3 *
        PowerSeries.dissect 7 5 (PowerSeries.pentagonalSeries ℤ) +
      PowerSeries.X ^ 2 * PowerSeries.dissect 7 0 (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.dissect 7 5 (PowerSeries.pentagonalSeries ℤ) ^ 3) +
      8 * PowerSeries.X * PowerSeries.dissect 7 2 (PowerSeries.pentagonalSeries ℤ) ^ 4 =
      -(PowerSeries.pentagonalSeries ℤ ^ 4) := by
  let f₁ : ℤ⟦X⟧ := PowerSeries.pentagonalSeries ℤ
  let F₀ : ℤ⟦X⟧ := PowerSeries.dissect 7 0 f₁
  let F₁ : ℤ⟦X⟧ := PowerSeries.dissect 7 1 f₁
  let F₂ : ℤ⟦X⟧ := PowerSeries.dissect 7 2 f₁
  let F₅ : ℤ⟦X⟧ := PowerSeries.dissect 7 5 f₁
  let E₇ := PowerSeries.expand 7 (NeZero.ne 7) (R := ℤ)
  let M_Z : Matrix (Fin 7) (Fin 7) ℤ⟦X⟧ :=
    -multMat7 (E₇ F₀) (E₇ F₁) (E₇ F₅) (PowerSeries.X ^ 7) (-E₇ F₂)
  let mapC := PowerSeries.map (Int.castRingHom ℂ)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
  have hζ : IsPrimitiveRoot ζ 7 := Complex.isPrimitiveRoot_exp 7 (by decide)
  let vC : Fin 7 → ℂ⟦X⟧ := fun i ↦ PowerSeries.C (ζ ^ (i : ℕ)) * PowerSeries.X
  let V : Matrix (Fin 7) (Fin 7) ℂ⟦X⟧ := Matrix.vandermonde vC
  let M_C : Matrix (Fin 7) (Fin 7) ℂ⟦X⟧ := M_Z.map mapC
  let D : Matrix (Fin 7) (Fin 7) ℂ⟦X⟧ :=
    Matrix.diagonal fun i : Fin 7 ↦
      PowerSeries.rescale (ζ ^ (i : ℕ)) (PowerSeries.pentagonalSeries ℂ)
  have hv7 : ∀ i : Fin 7, vC i ^ 7 = (PowerSeries.X : ℂ⟦X⟧) ^ 7 := fun i ↦ by
    dsimp [vC]
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (i : ℕ) 7, pow_mul, hζ.pow_eq_one,
      one_pow, map_one, one_mul]
  have hVM : V * M_C = D * V := by
    refine Matrix.ext fun i j ↦ ?_
    have hvec := congrFun
      (vecMul_multMat7 (mapC (E₇ F₀)) (mapC (E₇ F₁)) (mapC (E₇ F₅))
        ((PowerSeries.X : ℂ⟦X⟧) ^ 7) (-mapC (E₇ F₂)) (vC i) (hv7 i)) j
    have hrow : (V * M_C) i j =
        -(Matrix.vecMul (fun k : Fin 7 ↦ vC i ^ (k : ℕ))
          (multMat7 (mapC (E₇ F₀)) (mapC (E₇ F₁)) (mapC (E₇ F₅))
            ((PowerSeries.X : ℂ⟦X⟧) ^ 7) (-mapC (E₇ F₂))) j) := by
      have hM_C : M_C = -multMat7 (mapC (E₇ F₀)) (mapC (E₇ F₁)) (mapC (E₇ F₅))
          ((PowerSeries.X : ℂ⟦X⟧) ^ 7) (-mapC (E₇ F₂)) := by
        dsimp only [M_C, M_Z]
        rw [Matrix.map_neg _ (fun a ↦ map_neg mapC a), map_multMat7, map_neg, map_pow,
          PowerSeries.map_X]
      rw [hM_C, Matrix.mul_neg, Matrix.neg_apply]
      rfl
    have hdiss : PowerSeries.rescale (ζ ^ (i : ℕ)) (PowerSeries.pentagonalSeries ℂ) =
        mapC (E₇ F₀) + mapC (E₇ F₁) * vC i + mapC (E₇ F₂) * vC i ^ 2 +
          mapC (E₇ F₅) * vC i ^ 5 := by
      have h7 : (ζ ^ (i : ℕ)) ^ 7 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      have hd := congrArg (PowerSeries.rescale (ζ ^ (i : ℕ)) ∘ mapC)
        pentagonalSeries_seven_dissection
      dsimp only [Function.comp_apply, mapC, f₁] at hd
      simp only [map_add, map_mul, map_pow] at hd
      rw [mapC_pentagonalSeries, PowerSeries.map_X, PowerSeries.rescale_X] at hd
      have hre : ∀ g : ℤ⟦X⟧,
          PowerSeries.rescale (ζ ^ (i : ℕ)) (mapC (E₇ g)) = mapC (E₇ g) := fun g ↦ by
        dsimp only [E₇, mapC]
        rw [PowerSeries.map_expand]
        exact rescale_expand_of_pow_eq_one (NeZero.ne 7) h7 _
      dsimp only [F₀, F₁, F₂, F₅, f₁, mapC] at hre ⊢
      rw [hre _, hre _, hre _, hre _] at hd
      rw [hd]
      dsimp only [vC]
      ring
    rw [hrow, hvec, Pi.smul_apply, smul_eq_mul]
    dsimp only [D, V]
    rw [Matrix.diagonal_mul, Matrix.vandermonde_apply, hdiss]
    ring
  have hdetVM := congrArg Matrix.det hVM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdetVM
  have hv_inj : Function.Injective vC := fun a b hab ↦ by
    have hcoeff := congrArg (PowerSeries.coeff 1) hab
    simp only [vC, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_true, mul_one] at hcoeff
    exact Fin.ext (hζ.pow_inj a.isLt b.isLt hcoeff)
  have hdetV_ne : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  have hMC_det : M_C.det =
      ∏ r ∈ Finset.range 7, PowerSeries.rescale (ζ ^ r) (PowerSeries.pentagonalSeries ℂ) := by
    have hcancel : V.det * M_C.det = V.det * ∏ i : Fin 7,
        PowerSeries.rescale (ζ ^ (i : ℕ)) (PowerSeries.pentagonalSeries ℂ) := by
      rw [hdetVM, mul_comm]
    rw [mul_left_cancel₀ hdetV_ne hcancel, Fin.prod_univ_eq_prod_range (fun r ↦
      PowerSeries.rescale (ζ ^ r) (PowerSeries.pentagonalSeries ℂ)) 7]
  have hf49_C : mapC (E₇ (-F₂)) =
      PowerSeries.expand 49 (NeZero.ne 49) (PowerSeries.pentagonalSeries ℂ) := by
    dsimp only [E₇, F₂, f₁, mapC]
    rw [dissect_seven_two_pentagonalSeries, neg_neg, PowerSeries.map_expand,
      PowerSeries.map_expand, mapC_pentagonalSeries, ← PowerSeries.expand_mul]
  have hRHS_C : mapC (E₇ (-F₂)) * M_C.det =
      mapC (PowerSeries.expand 7 (NeZero.ne 7) (f₁ ^ 8)) := by
    rw [hf49_C, hMC_det, expand_49_pentagonalSeries_mul_prod_rescale hζ]
    dsimp only [f₁, mapC]
    rw [PowerSeries.map_expand, map_pow, mapC_pentagonalSeries, ← map_pow]
  have hMZ_det : E₇ (-F₂) * M_Z.det =
      E₇ ((polyS3 F₀ F₁ F₅ PowerSeries.X + 8 * PowerSeries.X * F₂ ^ 4) ^ 2) := by
    have hdet_neg : M_Z.det =
        -(multMat7 (E₇ F₀) (E₇ F₁) (E₇ F₅) (PowerSeries.X ^ 7) (-E₇ F₂)).det := by
      dsimp [M_Z]; rw [Matrix.det_neg, Fintype.card_fin]; norm_num
    have h6 : polyE6 (E₇ F₀) (E₇ F₁) (E₇ F₂) (E₇ F₅) = 0 := by
      dsimp only [polyE6]; rw [← map_mul, ← map_mul, ← map_pow, ← map_sub]
      simpa [F₀, F₁, F₂, F₅, f₁] using congrArg E₇ pentagonalSeries_dissect_rel_six
    have h2 : polyE2 (E₇ F₀) (E₇ F₁) (E₇ F₂) (E₇ F₅) (PowerSeries.X ^ 7) = 0 := by
      dsimp only [polyE2]; rw [← PowerSeries.expand_X 7 (NeZero.ne 7)]
      simpa [E₇, F₀, F₁, F₂, F₅, f₁] using congrArg E₇ pentagonalSeries_dissect_rel_two
    have h4 : polyE4 (E₇ F₀) (E₇ F₁) (E₇ F₂) (E₇ F₅) (PowerSeries.X ^ 7) = 0 := by
      dsimp only [polyE4]; rw [← PowerSeries.expand_X 7 (NeZero.ne 7)]
      simpa [E₇, F₀, F₁, F₂, F₅, f₁] using congrArg E₇ pentagonalSeries_dissect_rel_four
    have h5 : polyE5 (E₇ F₀) (E₇ F₁) (E₇ F₂) (E₇ F₅) (PowerSeries.X ^ 7) = 0 := by
      dsimp only [polyE5]; rw [← PowerSeries.expand_X 7 (NeZero.ne 7)]
      simpa [E₇, F₀, F₁, F₂, F₅, f₁] using congrArg E₇ pentagonalSeries_dissect_rel_five
    have hmul := mul_det_multMat7_at_neg h6 h2 h4 h5
    rw [map_neg, hdet_neg, neg_mul_neg, hmul, ← PowerSeries.expand_X 7 (NeZero.ne 7)]
    dsimp only [polyS3, E₇]
    simp only [map_add, map_mul, map_pow, map_ofNat]
  have hC_eq : mapC (E₇ ((polyS3 F₀ F₁ F₅ PowerSeries.X + 8 * PowerSeries.X * F₂ ^ 4) ^ 2)) =
      mapC (PowerSeries.expand 7 (NeZero.ne 7) (f₁ ^ 8)) := by
    have hdetC : mapC M_Z.det = M_C.det := by
      dsimp only [M_C]; exact RingHom.map_det mapC M_Z
    rw [← hMZ_det, map_mul, hdetC, hRHS_C]
  have hZ_eq : E₇ ((polyS3 F₀ F₁ F₅ PowerSeries.X + 8 * PowerSeries.X * F₂ ^ 4) ^ 2) =
      E₇ (f₁ ^ 8) :=
    PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective hC_eq
  have hsq : (polyS3 F₀ F₁ F₅ PowerSeries.X + 8 * PowerSeries.X * F₂ ^ 4) ^ 2 = (f₁ ^ 4) ^ 2 := by
    have h0 := expand_injective_ps (NeZero.ne 7) hZ_eq
    rwa [show f₁ ^ 8 = (f₁ ^ 4) ^ 2 by ring] at h0
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
  · exfalso
    have hcc := congrArg PowerSeries.constantCoeff heq
    simp only [polyS3, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_mul, mul_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero, F₀, F₁, f₁,
      constantCoeff_dissect_seven_zero_pentagonalSeries,
      constantCoeff_dissect_seven_one_pentagonalSeries,
      PowerSeries.constantCoeff_pentagonalSeries] at hcc
    norm_num at hcc
  · exact hneg

/-! ### 5. Laurent Series Units `xiUnit`, `garvanTUnit` and Order/Support Properties -/

/-- The unit $\xi = f_1 / (q^2 f_{49}) \in \mathbb{Z}\⸨X\⸩^\times$. -/
@[expose] noncomputable def xiUnit : ℤ⸨X⸩ˣ where
  val := HahnSeries.single (-2) 1 *
    ((PowerSeries.pentagonalSeries ℤ *
      PowerSeries.invOfUnit (PowerSeries.expand 49 (NeZero.ne 49)
        (PowerSeries.pentagonalSeries ℤ)) 1 : ℤ⟦X⟧) : ℤ⸨X⸩)
  inv := HahnSeries.single 2 1 *
    ((PowerSeries.expand 49 (NeZero.ne 49) (PowerSeries.pentagonalSeries ℤ) *
      PowerSeries.invOfUnit (PowerSeries.pentagonalSeries ℤ) 1 : ℤ⟦X⟧) : ℤ⸨X⸩)
  val_inv := by
    have h1 := PowerSeries.mul_invOfUnit (PowerSeries.pentagonalSeries ℤ) 1 (by simp)
    have h49 := PowerSeries.mul_invOfUnit
      (PowerSeries.expand 49 (NeZero.ne 49) (PowerSeries.pentagonalSeries ℤ)) 1
      (by simp [PowerSeries.constantCoeff_expand])
    calc _ = (HahnSeries.single (-2) 1 * HahnSeries.single 2 (1 : ℤ)) *
          ((((PowerSeries.pentagonalSeries ℤ *
              PowerSeries.invOfUnit (PowerSeries.pentagonalSeries ℤ) 1) *
            (PowerSeries.expand 49 (NeZero.ne 49) (PowerSeries.pentagonalSeries ℤ) *
              PowerSeries.invOfUnit (PowerSeries.expand 49 (NeZero.ne 49)
                (PowerSeries.pentagonalSeries ℤ)) 1) : ℤ⟦X⟧)) : ℤ⸨X⸩) := by
          simp only [PowerSeries.coe_mul]; ring
      _ = 1 := by
          rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one,
            one_mul, h1, h49, one_mul, PowerSeries.coe_one]
  inv_val := by
    have h1 := PowerSeries.mul_invOfUnit (PowerSeries.pentagonalSeries ℤ) 1 (by simp)
    have h49 := PowerSeries.mul_invOfUnit
      (PowerSeries.expand 49 (NeZero.ne 49) (PowerSeries.pentagonalSeries ℤ)) 1
      (by simp [PowerSeries.constantCoeff_expand])
    calc _ = (HahnSeries.single 2 1 * HahnSeries.single (-2) (1 : ℤ)) *
          ((((PowerSeries.pentagonalSeries ℤ *
              PowerSeries.invOfUnit (PowerSeries.pentagonalSeries ℤ) 1) *
            (PowerSeries.expand 49 (NeZero.ne 49) (PowerSeries.pentagonalSeries ℤ) *
              PowerSeries.invOfUnit (PowerSeries.expand 49 (NeZero.ne 49)
                (PowerSeries.pentagonalSeries ℤ)) 1) : ℤ⟦X⟧)) : ℤ⸨X⸩) := by
          simp only [PowerSeries.coe_mul]; ring
      _ = 1 := by
          rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one,
            one_mul, h1, h49, one_mul, PowerSeries.coe_one]

/-- The unit $T = f_7^4 / (q^7 f_{49}^4) \in \mathbb{Z}\⸨X\⸩^\times$. -/
@[expose] noncomputable def garvanTUnit : ℤ⸨X⸩ˣ where
  val := HahnSeries.single (-7) 1 *
    ((PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℤ ^ 4 *
      PowerSeries.invOfUnit (PowerSeries.expand 7 (NeZero.ne 7)
        (PowerSeries.pentagonalSeries ℤ) ^ 4) 1) : ℤ⟦X⟧) : ℤ⸨X⸩)
  inv := HahnSeries.single 7 1 *
    ((PowerSeries.expand 7 (NeZero.ne 7)
      (PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℤ) ^ 4 *
        PowerSeries.invOfUnit (PowerSeries.pentagonalSeries ℤ ^ 4) 1) : ℤ⟦X⟧) : ℤ⸨X⸩)
  val_inv := by
    have h1 := PowerSeries.mul_invOfUnit (PowerSeries.pentagonalSeries ℤ ^ 4) 1 (by simp)
    have h7 := PowerSeries.mul_invOfUnit
      (PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℤ) ^ 4) 1
      (by simp [PowerSeries.constantCoeff_expand])
    calc _ = (HahnSeries.single (-7) 1 * HahnSeries.single 7 (1 : ℤ)) *
          ((PowerSeries.expand 7 (NeZero.ne 7)
            ((PowerSeries.pentagonalSeries ℤ ^ 4 *
                PowerSeries.invOfUnit (PowerSeries.pentagonalSeries ℤ ^ 4) 1) *
              (PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℤ) ^ 4 *
                PowerSeries.invOfUnit (PowerSeries.expand 7 (NeZero.ne 7)
                  (PowerSeries.pentagonalSeries ℤ) ^ 4) 1)) : ℤ⟦X⟧) : ℤ⸨X⸩) := by
          simp only [map_mul]; ring
      _ = 1 := by
          rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one,
            one_mul, h1, h7, one_mul, map_one, PowerSeries.coe_one]
  inv_val := by
    have h1 := PowerSeries.mul_invOfUnit (PowerSeries.pentagonalSeries ℤ ^ 4) 1 (by simp)
    have h7 := PowerSeries.mul_invOfUnit
      (PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℤ) ^ 4) 1
      (by simp [PowerSeries.constantCoeff_expand])
    calc _ = (HahnSeries.single 7 1 * HahnSeries.single (-7) (1 : ℤ)) *
          ((PowerSeries.expand 7 (NeZero.ne 7)
            ((PowerSeries.pentagonalSeries ℤ ^ 4 *
                PowerSeries.invOfUnit (PowerSeries.pentagonalSeries ℤ ^ 4) 1) *
              (PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℤ) ^ 4 *
                PowerSeries.invOfUnit (PowerSeries.expand 7 (NeZero.ne 7)
                  (PowerSeries.pentagonalSeries ℤ) ^ 4) 1)) : ℤ⟦X⟧) : ℤ⸨X⸩) := by
          simp only [map_mul]; ring
      _ = 1 := by
          rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one,
            one_mul, h1, h7, one_mul, map_one, PowerSeries.coe_one]

/-- The Laurent series $\xi = f_1 / (q^2 f_{49})$. -/
@[expose] noncomputable def xiSeries : ℤ⸨X⸩ := (xiUnit : ℤ⸨X⸩)

/-- Definitional unfolding of `xiSeries`. -/
theorem xiSeries_def : xiSeries = (xiUnit : ℤ⸨X⸩) := rfl

/-- The inverse Laurent series $\xi^{-1} = q^2 f_{49} / f_1$. -/
@[expose] noncomputable def xiInv : ℤ⸨X⸩ := ((xiUnit⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)

/-- Definitional unfolding of `xiInv`. -/
theorem xiInv_def : xiInv = ((xiUnit⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := rfl

/-- The Laurent series $T = f_7^4 / (q^7 f_{49}^4)$. -/
@[expose] noncomputable def garvanT : ℤ⸨X⸩ := (garvanTUnit : ℤ⸨X⸩)

/-- Definitional unfolding of `garvanT`. -/
theorem garvanT_def : garvanT = (garvanTUnit : ℤ⸨X⸩) := rfl

/-- The inverse Laurent series $T^{-1} = q^7 f_{49}^4 / f_7^4$. -/
@[expose] noncomputable def garvanTInv : ℤ⸨X⸩ := ((garvanTUnit⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)

/-- Definitional unfolding of `garvanTInv`. -/
theorem garvanTInv_def : garvanTInv = ((garvanTUnit⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := rfl

@[simp, grind =] theorem xiSeries_mul_xiInv : xiSeries * xiInv = 1 := Units.mul_inv xiUnit
@[simp, grind =] theorem xiInv_mul_xiSeries : xiInv * xiSeries = 1 := Units.inv_mul xiUnit
@[simp, grind =] theorem garvanT_mul_garvanTInv : garvanT * garvanTInv = 1 :=
  Units.mul_inv garvanTUnit
@[simp, grind =] theorem garvanTInv_mul_garvanT : garvanTInv * garvanT = 1 :=
  Units.inv_mul garvanTUnit

/-- Clearing the denominator of $\xi$: $\xi \cdot q^2 f_{49} = f_1$ in `ℤ⸨X⸩`. -/
theorem xiSeries_mul_denom :
    xiSeries * (HahnSeries.single 2 1 *
        (PowerSeries.expand 49 (NeZero.ne 49) (PowerSeries.pentagonalSeries ℤ) : ℤ⸨X⸩)) =
      (PowerSeries.pentagonalSeries ℤ : ℤ⸨X⸩) := by
  have h49 := PowerSeries.mul_invOfUnit
    (PowerSeries.expand 49 (NeZero.ne 49) (PowerSeries.pentagonalSeries ℤ)) 1
    (by simp [PowerSeries.constantCoeff_expand])
  calc xiSeries * (HahnSeries.single 2 1 *
          (PowerSeries.expand 49 (NeZero.ne 49) (PowerSeries.pentagonalSeries ℤ) : ℤ⸨X⸩))
      = (HahnSeries.single (-2) 1 * HahnSeries.single 2 (1 : ℤ)) *
          ((PowerSeries.pentagonalSeries ℤ *
            (PowerSeries.expand 49 (NeZero.ne 49) (PowerSeries.pentagonalSeries ℤ) *
              PowerSeries.invOfUnit (PowerSeries.expand 49 (NeZero.ne 49)
                (PowerSeries.pentagonalSeries ℤ)) 1) : ℤ⟦X⟧) : ℤ⸨X⸩) := by
        dsimp only [xiSeries, xiUnit]
        simp only [PowerSeries.coe_mul]
        ring
    _ = (PowerSeries.pentagonalSeries ℤ : ℤ⸨X⸩) := by
        rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one,
          one_mul, h49, mul_one]

/-- Clearing the denominator of $T$: $T \cdot q^7 f_{49}^4 = f_7^4$ in `ℤ⸨X⸩`. -/
theorem garvanT_mul_denom :
    garvanT * (HahnSeries.single 7 1 *
        (PowerSeries.expand 49 (NeZero.ne 49) (PowerSeries.pentagonalSeries ℤ) : ℤ⸨X⸩) ^ 4) =
      (PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℤ) : ℤ⸨X⸩) ^ 4 := by
  have h7 := PowerSeries.mul_invOfUnit
    (PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℤ) ^ 4) 1
    (by simp [PowerSeries.constantCoeff_expand])
  have hf49 : PowerSeries.expand 49 (NeZero.ne 49) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.expand 7 (NeZero.ne 7)
        (PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℤ)) := by
    rw [← PowerSeries.expand_mul]
  calc garvanT * (HahnSeries.single 7 1 *
          (PowerSeries.expand 49 (NeZero.ne 49) (PowerSeries.pentagonalSeries ℤ) : ℤ⸨X⸩) ^ 4)
      = (HahnSeries.single (-7) 1 * HahnSeries.single 7 (1 : ℤ)) *
          ((PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℤ ^ 4) *
            PowerSeries.expand 7 (NeZero.ne 7)
              (PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℤ) ^ 4 *
                PowerSeries.invOfUnit (PowerSeries.expand 7 (NeZero.ne 7)
                  (PowerSeries.pentagonalSeries ℤ) ^ 4) 1) : ℤ⟦X⟧) : ℤ⸨X⸩) := by
        dsimp only [garvanT, garvanTUnit]
        rw [hf49]
        simp only [map_mul, map_pow]
        ring
    _ = (PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries ℤ) : ℤ⸨X⸩) ^ 4 := by
        rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one,
          one_mul, h7, map_one, mul_one, map_pow, PowerSeries.coe_pow]

private lemma coeff_single_mul_ps_lt (k : ℤ) (g : ℤ⟦X⟧) :
    ∀ m : ℤ, m < k → (HahnSeries.single k (1 : ℤ) * (g : ℤ⸨X⸩)).coeff m = 0 := by
  intro m hm
  simp [HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, show m - k < 0 by omega]

private lemma coeff_single_mul_ps_eq (k : ℤ) {g : ℤ⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 1) :
    (HahnSeries.single k (1 : ℤ) * (g : ℤ⸨X⸩)).coeff k = 1 := by
  simp [HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, hg]

private lemma coeff_single_mul_expand_seven_not_dvd {g : ℤ⟦X⟧} {k : ℤ} (hk : (7 : ℤ) ∣ k) :
    ∀ m : ℤ, ¬ (7 : ℤ) ∣ m →
      (HahnSeries.single k (1 : ℤ) *
        ((PowerSeries.expand 7 (NeZero.ne 7) g : ℤ⟦X⟧) : ℤ⸨X⸩)).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with hlt
  · rfl
  · have hndvd : ¬ 7 ∣ (m - k).natAbs := fun hd ↦ by
      apply hm
      have h1 : (7 : ℤ) ∣ (m - k) := by
        rcases Int.natAbs_eq (m - k) with heq | heq
        · rw [heq]; exact Int.natCast_dvd_natCast.mpr hd
        · rw [heq]; exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hd)
      have hm_eq : m = (m - k) + k := by omega
      rw [hm_eq]; exact dvd_add h1 hk
    exact PowerSeries.coeff_expand_of_not_dvd 7 (NeZero.ne 7) g hndvd

/-- Every coefficient of $\xi^{-1}$ at exponent $m < 2$ vanishes. -/
theorem coeff_xiInv_lt_two : ∀ m : ℤ, m < 2 → xiInv.coeff m = 0 :=
  coeff_single_mul_ps_lt 2 _

/-- The coefficient of $\xi^{-1}$ at exponent $2$ equals $1$. -/
theorem coeff_xiInv_two : xiInv.coeff 2 = 1 :=
  coeff_single_mul_ps_eq 2 (by simp [PowerSeries.constantCoeff_expand])

/-- Every coefficient of $\xi$ at exponent $m < -2$ vanishes. -/
theorem coeff_xiSeries_lt_neg_two : ∀ m : ℤ, m < -2 → xiSeries.coeff m = 0 :=
  coeff_single_mul_ps_lt (-2) _

/-- The coefficient of $\xi$ at exponent $-2$ equals $1$. -/
theorem coeff_xiSeries_neg_two : xiSeries.coeff (-2) = 1 :=
  coeff_single_mul_ps_eq (-2) (by simp)

/-- $T$ is supported exclusively on exponents divisible by $7$. -/
theorem coeff_garvanT_eq_zero_of_not_dvd :
    ∀ m : ℤ, ¬ (7 : ℤ) ∣ m → garvanT.coeff m = 0 :=
  coeff_single_mul_expand_seven_not_dvd (by decide)

/-- $T^{-1}$ is supported exclusively on exponents divisible by $7$. -/
theorem coeff_garvanTInv_eq_zero_of_not_dvd :
    ∀ m : ℤ, ¬ (7 : ℤ) ∣ m → garvanTInv.coeff m = 0 :=
  coeff_single_mul_expand_seven_not_dvd (by decide)

/-- Every coefficient of $T$ at exponent $m < -7$ vanishes. -/
theorem coeff_garvanT_lt_neg_seven : ∀ m : ℤ, m < -7 → garvanT.coeff m = 0 :=
  coeff_single_mul_ps_lt (-7) _

/-- The coefficient of $T$ at exponent $-7$ equals $1$. -/
theorem coeff_garvanT_neg_seven : garvanT.coeff (-7) = 1 :=
  coeff_single_mul_ps_eq (-7) (by simp [PowerSeries.constantCoeff_expand])

/-- Every coefficient of $T^{-1}$ at exponent $m < 7$ vanishes. -/
theorem coeff_garvanTInv_lt_seven : ∀ m : ℤ, m < 7 → garvanTInv.coeff m = 0 :=
  coeff_single_mul_ps_lt 7 _

/-- The coefficient of $T^{-1}$ at exponent $7$ equals $1$. -/
theorem coeff_garvanTInv_seven : garvanTInv.coeff 7 = 1 :=
  coeff_single_mul_ps_eq 7 (by simp [PowerSeries.constantCoeff_expand])

/-! ### 6. Garvan's Degree-7 Modular Equation in `ℤ⸨X⸩` -/

private lemma garvan_modular_equation_alg {A : Type*} [CommRing A]
    {a₀ a₁ a₂ a₅ q₀ q f₁L f₇L f₄₉L xi T : A}
    (hq : q = q₀ ^ 7) (ha₂ : a₂ = -f₄₉L)
    (hxi : xi * (q₀ ^ 2 * f₄₉L) = f₁L) (hT : T * (q * f₄₉L ^ 4) = f₇L ^ 4)
    (hdis : f₁L = a₀ + a₁ * q₀ + a₂ * q₀ ^ 2 + a₅ * q₀ ^ 5)
    (h6 : polyE6 a₀ a₁ a₂ a₅ = 0) (h2 : polyE2 a₀ a₁ a₂ a₅ q = 0)
    (h4 : polyE4 a₀ a₁ a₂ a₅ q = 0) (h5 : polyE5 a₀ a₁ a₂ a₅ q = 0)
    (hS3_id : polyS3 a₀ a₁ a₅ q + 8 * q * a₂ ^ 4 = -(f₇L ^ 4))
    (hq_unit : IsUnit q) (ha₂_unit : IsUnit a₂) :
    T ^ 2 = T * (49 * xi + 35 * xi ^ 2 + 7 * xi ^ 3) +
      (343 * xi + 343 * xi ^ 2 + 147 * xi ^ 3 + 49 * xi ^ 4 +
        21 * xi ^ 5 + 7 * xi ^ 6 + xi ^ 7) := by
  let w : A := -(a₂ * (xi + 1))
  have hw_mul : w * q₀ ^ 2 = f₁L - a₂ * q₀ ^ 2 := by
    have hrew : w * q₀ ^ 2 = xi * (q₀ ^ 2 * f₄₉L) - a₂ * q₀ ^ 2 := by
      dsimp [w]; rw [ha₂]; ring
    rw [hrew, hxi]
  have hv_ann : Matrix.vecMul (fun i : Fin 7 ↦ q₀ ^ (i : ℕ)) (multMat7 a₀ a₁ a₅ q w) = 0 := by
    rw [vecMul_multMat7 a₀ a₁ a₅ q w q₀ hq.symm]
    have hscal : w * q₀ ^ 2 - a₀ - a₁ * q₀ - a₅ * q₀ ^ 5 = 0 := by rw [hw_mul, hdis]; ring
    rw [hscal, zero_smul]
  have hdet_zero : (multMat7 a₀ a₁ a₅ q w).det = 0 := by
    have hadj := congrArg (fun u : Fin 7 → A ↦
      Matrix.vecMul u (multMat7 a₀ a₁ a₅ q w).adjugate 0) hv_ann
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.zero_vecMul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.val_zero, pow_zero,
      mul_one] at hadj
    exact hadj
  have hS3 : polyS3 a₀ a₁ a₅ q = -(q * a₂ ^ 4 * (T + 8)) := by
    have ha2_4 : a₂ ^ 4 = f₄₉L ^ 4 := by rw [ha₂]; ring
    have hrew : -(q * a₂ ^ 4 * (T + 8)) = -(T * (q * f₄₉L ^ 4)) - 8 * q * a₂ ^ 4 := by
      rw [ha2_4]; ring
    rw [hrew, hT]
    linear_combination hS3_id
  have hmul_det := mul_det_multMat7_at_xi_T (xi := xi) h6 h2 h4 h5 rfl hS3
  rw [hdet_zero, mul_zero] at hmul_det
  have hlead_unit : IsUnit (q ^ 2 * a₂ ^ 8) := (hq_unit.pow 2).mul (ha₂_unit.pow 8)
  have hvanish :
      T ^ 2 - T * (49 * xi + 35 * xi ^ 2 + 7 * xi ^ 3) -
        (343 * xi + 343 * xi ^ 2 + 147 * xi ^ 3 + 49 * xi ^ 4 +
          21 * xi ^ 5 + 7 * xi ^ 6 + xi ^ 7) = 0 :=
    hlead_unit.mul_left_cancel (by rw [← hmul_det, mul_zero])
  linear_combination hvanish

private lemma xiInv_pow_seven_eq_alg {A : Type*} [CommRing A] {T Tinv xi xiInv : A}
    (hT : T * Tinv = 1) (hxi : xi * xiInv = 1)
    (heq : T ^ 2 = T * (49 * xi + 35 * xi ^ 2 + 7 * xi ^ 3) +
      (343 * xi + 343 * xi ^ 2 + 147 * xi ^ 3 + 49 * xi ^ 4 +
        21 * xi ^ 5 + 7 * xi ^ 6 + xi ^ 7)) :
    xiInv ^ 7 =
      (49 * Tinv + 343 * Tinv ^ 2) * xiInv ^ 6 +
        (35 * Tinv + 343 * Tinv ^ 2) * xiInv ^ 5 +
        (7 * Tinv + 147 * Tinv ^ 2) * xiInv ^ 4 +
        49 * Tinv ^ 2 * xiInv ^ 3 + 21 * Tinv ^ 2 * xiInv ^ 2 +
        7 * Tinv ^ 2 * xiInv + Tinv ^ 2 := by
  have h := congrArg (· * (Tinv ^ 2 * xiInv ^ 7)) heq
  have hL : T ^ 2 * (Tinv ^ 2 * xiInv ^ 7) = xiInv ^ 7 := by
    calc T ^ 2 * (Tinv ^ 2 * xiInv ^ 7) = (T * Tinv) ^ 2 * xiInv ^ 7 := by ring
      _ = xiInv ^ 7 := by rw [hT, one_pow, one_mul]
  have hR : (T * (49 * xi + 35 * xi ^ 2 + 7 * xi ^ 3) +
      (343 * xi + 343 * xi ^ 2 + 147 * xi ^ 3 + 49 * xi ^ 4 +
        21 * xi ^ 5 + 7 * xi ^ 6 + xi ^ 7)) * (Tinv ^ 2 * xiInv ^ 7) =
      (49 * (T * Tinv) * Tinv * (xi * xiInv) * xiInv ^ 6 +
        35 * (T * Tinv) * Tinv * (xi * xiInv) ^ 2 * xiInv ^ 5 +
        7 * (T * Tinv) * Tinv * (xi * xiInv) ^ 3 * xiInv ^ 4) +
        (343 * Tinv ^ 2 * (xi * xiInv) * xiInv ^ 6 +
          343 * Tinv ^ 2 * (xi * xiInv) ^ 2 * xiInv ^ 5 +
          147 * Tinv ^ 2 * (xi * xiInv) ^ 3 * xiInv ^ 4 +
          49 * Tinv ^ 2 * (xi * xiInv) ^ 4 * xiInv ^ 3 +
          21 * Tinv ^ 2 * (xi * xiInv) ^ 5 * xiInv ^ 2 +
          7 * Tinv ^ 2 * (xi * xiInv) ^ 6 * xiInv + Tinv ^ 2 * (xi * xiInv) ^ 7) := by ring
  rw [← hL, h, hR, hT, hxi]
  ring

/-- **Garvan's degree-7 modular equation** in `ℤ⸨X⸩`:
$T^2 = T(49\xi + 35\xi^2 + 7\xi^3) +
(343\xi + 343\xi^2 + 147\xi^3 + 49\xi^4 + 21\xi^5 + 7\xi^6 + \xi^7)$. -/
theorem garvan_modular_equation :
    garvanT ^ 2 =
      garvanT * (49 * xiSeries + 35 * xiSeries ^ 2 + 7 * xiSeries ^ 3) +
        (343 * xiSeries + 343 * xiSeries ^ 2 + 147 * xiSeries ^ 3 +
          49 * xiSeries ^ 4 + 21 * xiSeries ^ 5 + 7 * xiSeries ^ 6 + xiSeries ^ 7) := by
  let f₁ : ℤ⟦X⟧ := PowerSeries.pentagonalSeries ℤ
  let E₇ : ℤ⟦X⟧ →+* ℤ⟦X⟧ := (PowerSeries.expand 7 (NeZero.ne 7) (R := ℤ)).toRingHom
  let Φ : ℤ⟦X⟧ →+* ℤ⸨X⸩ := (HahnSeries.ofPowerSeries ℤ ℤ).comp E₇
  have hq : Φ PowerSeries.X = ((PowerSeries.X : ℤ⟦X⟧) : ℤ⸨X⸩) ^ 7 := by
    dsimp [Φ, E₇]; rw [PowerSeries.expand_X, map_pow]
  have ha2 : Φ (PowerSeries.dissect 7 2 f₁) =
      -((PowerSeries.expand 49 (NeZero.ne 49) f₁ : ℤ⟦X⟧) : ℤ⸨X⸩) := by
    dsimp [Φ, E₇, f₁]
    rw [dissect_seven_two_pentagonalSeries, map_neg, map_neg, ← PowerSeries.expand_mul]
  have hq0_eq : ((PowerSeries.X : ℤ⟦X⟧) : ℤ⸨X⸩) = HahnSeries.single 1 1 := PowerSeries.coe_X
  have hq_single : Φ PowerSeries.X = HahnSeries.single 7 1 := by
    rw [hq, hq0_eq, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]; rfl
  have hq02 : ((PowerSeries.X : ℤ⟦X⟧) : ℤ⸨X⸩) ^ 2 = HahnSeries.single 2 1 := by
    rw [hq0_eq, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]; rfl
  have hxi : xiSeries * (((PowerSeries.X : ℤ⟦X⟧) : ℤ⸨X⸩) ^ 2 *
      ((PowerSeries.expand 49 (NeZero.ne 49) f₁ : ℤ⟦X⟧) : ℤ⸨X⸩)) = (f₁ : ℤ⸨X⸩) := by
    rw [hq02]; exact xiSeries_mul_denom
  have hT : garvanT * (Φ PowerSeries.X *
      ((PowerSeries.expand 49 (NeZero.ne 49) f₁ : ℤ⟦X⟧) : ℤ⸨X⸩) ^ 4) = Φ f₁ ^ 4 := by
    rw [hq_single]; exact garvanT_mul_denom
  have hdis : (f₁ : ℤ⸨X⸩) =
      Φ (PowerSeries.dissect 7 0 f₁) +
        Φ (PowerSeries.dissect 7 1 f₁) * ((PowerSeries.X : ℤ⟦X⟧) : ℤ⸨X⸩) +
        Φ (PowerSeries.dissect 7 2 f₁) * ((PowerSeries.X : ℤ⟦X⟧) : ℤ⸨X⸩) ^ 2 +
        Φ (PowerSeries.dissect 7 5 f₁) * ((PowerSeries.X : ℤ⟦X⟧) : ℤ⸨X⸩) ^ 5 := by
    have h := congrArg (HahnSeries.ofPowerSeries ℤ ℤ) pentagonalSeries_seven_dissection
    simp only [map_add, map_mul, map_pow] at h
    rw [h]
    dsimp only [Φ, E₇, f₁]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      mul_comm ((PowerSeries.X : ℤ⟦X⟧) : ℤ⸨X⸩),
      mul_comm (((PowerSeries.X : ℤ⟦X⟧) : ℤ⸨X⸩) ^ 2),
      mul_comm (((PowerSeries.X : ℤ⟦X⟧) : ℤ⸨X⸩) ^ 5)]
  refine garvan_modular_equation_alg hq ha2 hxi hT hdis ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa [polyE6, f₁, map_sub, map_mul, map_pow, map_zero] using
      congrArg Φ pentagonalSeries_dissect_rel_six
  · simpa [polyE2, f₁, map_add, map_mul, map_pow, map_zero] using
      congrArg Φ pentagonalSeries_dissect_rel_two
  · simpa [polyE4, f₁, map_add, map_mul, map_pow, map_zero] using
      congrArg Φ pentagonalSeries_dissect_rel_four
  · simpa [polyE5, f₁, map_add, map_mul, map_pow, map_zero] using
      congrArg Φ pentagonalSeries_dissect_rel_five
  · simpa [polyS3, f₁, map_add, map_mul, map_pow, map_neg, map_ofNat] using
      congrArg Φ pentagonalSeries_dissect_S3_identity
  · rw [hq_single, ← LaurentSeries.val_singleUnit]; exact (LaurentSeries.singleUnit ℤ 7).isUnit
  · rw [ha2]; exact IsUnit.neg ((PowerSeries.isUnit_expand_pentagonalSeries ℤ
      (NeZero.ne 49)).map (HahnSeries.ofPowerSeries ℤ ℤ))

/-- Monic degree-7 relation for $\xi^{-1}$ over $\mathbb{Z}[T^{-1}]$ in `ℤ⸨X⸩`:
$\xi^{-7} = (49 T^{-1} + 343 T^{-2}) \xi^{-6} + \dots + T^{-2}$. -/
theorem xiInv_pow_seven_eq :
    xiInv ^ 7 =
      (49 * garvanTInv + 343 * garvanTInv ^ 2) * xiInv ^ 6 +
        (35 * garvanTInv + 343 * garvanTInv ^ 2) * xiInv ^ 5 +
        (7 * garvanTInv + 147 * garvanTInv ^ 2) * xiInv ^ 4 +
        49 * garvanTInv ^ 2 * xiInv ^ 3 +
        21 * garvanTInv ^ 2 * xiInv ^ 2 +
        7 * garvanTInv ^ 2 * xiInv +
        garvanTInv ^ 2 :=
  xiInv_pow_seven_eq_alg garvanT_mul_garvanTInv xiSeries_mul_xiInv garvan_modular_equation

end Papers.arxiv_2503_02366
