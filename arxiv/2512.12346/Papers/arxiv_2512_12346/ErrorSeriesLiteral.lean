module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Aritram Dhar, "On
   Glaisher's Partition Theorem", arXiv:2512.12346, https://arxiv.org/abs/2512.12346. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2512_12346.FormalQPochhammer
public import Papers.arxiv_2512_12346.Partitions
public import Papers.arxiv_2512_12346.PartitionCGeneratingFunction
public import Papers.arxiv_2512_12346.AndrewsKumarYeeIdentity

import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Literal `v3` Eq. (1.7) Error Series and Counterexamples

In `arXiv:2512.12346v3`, `(q^m; q^m)_\infty / (q^m; q^m)_j = (q^{m(j+1)}; q^m)_\infty` from
Section 2 is misprinted with base $q$ as `(q^{m(n+1)}; q)_\infty` in eq. `(1.7)`
(`Andrews-Kumar-Yee_generalization_v1.tex:133`) and line 202. This module defines the literal
base-$q$ expressions and proves standard-Lean-axioms counterexamples showing that Theorems 1.4,
1.5, and 1.7 fail under the literal print, together with a non-vacuity witness at $(2, 2)$.

## Main declarations

* `errorPowerSeriesLiteral`, `glaisherELiteral`, `errorSeriesLiteral`.
* `glaisherELiteral_two_zero`, `glaisherELiteral_two_one`, `glaisherELiteral_two_two`,
  `glaisherELiteral_two_three`, `glaisherELiteral_three_four`.
* `not_theorem_1_4_literal`, `not_theorem_1_4_literal_gt_one`,
  `theorem_1_4_literal_nonvacuous`, `not_theorem_1_5_literal`, `not_theorem_1_7_literal`.
-/

public section

namespace Papers.arxiv_2512_12346

open Finset Filter
open scoped PowerSeries PowerSeries.WithPiTopology Topology

/-! ### 3. Literal v3 eq. (1.7) and counterexamples -/

/-- Literal formal power series from the base-$q$ print of eq. `(1.7)` in `arXiv:2512.12346v3`:
$$\varepsilon_m^{\mathrm{lit}}(X) = \sum_{n=0}^{\infty} X^{m n} (X^{m(n+1)}; X)_\infty
\sum_{j=1}^{m-1} (\zeta_m^j X^{n+1}; X)_\infty^{-1}.$$ -/
noncomputable def errorPowerSeriesLiteral (m : ℕ) : ℂ⟦X⟧ :=
  ∑' n : ℕ, PowerSeries.X ^ (m * n) * qPochhammerInfPS (1 : ℂ) (m * (n + 1)) 1 *
    ∑ j ∈ Finset.Icc 1 (m - 1), PowerSeries.invOfUnit (qPochhammerInfPS (zeta m ^ j) (n + 1) 1) 1

/-- Definitional unfolding of `errorPowerSeriesLiteral`. -/
theorem errorPowerSeriesLiteral_def (m : ℕ) : errorPowerSeriesLiteral m =
    ∑' n : ℕ, PowerSeries.X ^ (m * n) * qPochhammerInfPS (1 : ℂ) (m * (n + 1)) 1 *
      ∑ j ∈ Finset.Icc 1 (m - 1),
        PowerSeries.invOfUnit (qPochhammerInfPS (zeta m ^ j) (n + 1) 1) 1 := by
  rw [errorPowerSeriesLiteral]

/-- Coefficient $E_m^{\mathrm{lit}}(n)$ of $X^n$ in `errorPowerSeriesLiteral m`. -/
noncomputable def glaisherELiteral (m n : ℕ) : ℂ :=
  PowerSeries.coeff n (errorPowerSeriesLiteral m)

/-- Definitional unfolding of `glaisherELiteral`. -/
theorem glaisherELiteral_def (m n : ℕ) :
    glaisherELiteral m n = PowerSeries.coeff n (errorPowerSeriesLiteral m) := by
  rw [glaisherELiteral]

/-- Literal complex analytic series from base-$q$ eq. `(1.7)` in `arXiv:2512.12346v3`. -/
noncomputable def errorSeriesLiteral (m : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (m * n) * TauCeti.qPochhammerInf (q ^ (m * (n + 1))) q *
    ∑ j ∈ Finset.Icc 1 (m - 1), (TauCeti.qPochhammerInf (zeta m ^ j * q ^ (n + 1)) q)⁻¹

/-- Definitional unfolding of `errorSeriesLiteral`. -/
theorem errorSeriesLiteral_def (m : ℕ) (q : ℂ) : errorSeriesLiteral m q =
    ∑' n : ℕ, q ^ (m * n) * TauCeti.qPochhammerInf (q ^ (m * (n + 1))) q *
      ∑ j ∈ Finset.Icc 1 (m - 1), (TauCeti.qPochhammerInf (zeta m ^ j * q ^ (n + 1)) q)⁻¹ := by
  rw [errorSeriesLiteral]

private theorem glaisherELiteral_eq_sum_range_coeff {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    glaisherELiteral m d = ∑ n ∈ Finset.range (d / m + 1), PowerSeries.coeff d
      (PowerSeries.X ^ (m * n) * qPochhammerInfPS (1 : ℂ) (m * (n + 1)) 1 *
        ∑ j ∈ Finset.Icc 1 (m - 1),
          PowerSeries.invOfUnit (qPochhammerInfPS (zeta m ^ j) (n + 1) 1) 1) := by
  rw [glaisherELiteral_def, errorPowerSeriesLiteral_def]
  exact coeff_tsum_of_X_pow_dvd hm _ (fun _ ↦ dvd_mul_of_dvd_left (dvd_mul_right _ _) _) d

private theorem coeff_qPochhammerInfPS_of_lt (a : ℂ) {s d : ℕ} (hs : 1 ≤ s) (hds : d < s) :
    PowerSeries.coeff d (qPochhammerInfPS a s 1) = if d = 0 then 1 else 0 := by
  rw [coeff_qPochhammerInfPS a hs le_rfl d,
    PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (n := d)
      (s := Finset.range (d + 1)) (t := (∅ : Finset ℕ)) (Finset.empty_subset _)
      (g := fun i : ℕ ↦ (1 : ℂ⟦X⟧) - PowerSeries.C a * PowerSeries.X ^ (s + 1 * i))
      fun i _ ↦ by
        rw [sub_sub_cancel_left, dvd_neg]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _,
    Finset.prod_empty, PowerSeries.coeff_one]

private theorem coeff_zero_qPochhammerInfPS (a : ℂ) {s : ℕ} (hs : 1 ≤ s) :
    PowerSeries.coeff 0 (qPochhammerInfPS a s 1) = 1 := by
  rw [coeff_qPochhammerInfPS_of_lt a hs hs]; rfl

private theorem coeff_qPochhammerInfPS_shift (a : ℂ) {s : ℕ} (hs : 1 ≤ s) (d : ℕ) :
    PowerSeries.coeff d (qPochhammerInfPS a s 1) =
      PowerSeries.coeff d (qPochhammerInfPS a (s + 1) 1) -
        if s ≤ d then a * PowerSeries.coeff (d - s) (qPochhammerInfPS a (s + 1) 1) else 0 := by
  rw [qPochhammerInfPS_shift a hs le_rfl, sub_mul, one_mul, map_sub, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']; split_ifs <;> ring

private theorem coeff_qPochhammerInfPS_add_of_le (a : ℂ) :
    ∀ t s : ℕ, 1 ≤ s → t ≤ s → PowerSeries.coeff (s + t) (qPochhammerInfPS a s 1) = -a
  | 0, s, hs, _ => by
    rw [add_zero, coeff_qPochhammerInfPS_shift a hs s, Nat.sub_self,
      coeff_zero_qPochhammerInfPS a (by omega),
      coeff_qPochhammerInfPS_of_lt a (by omega) (by omega)]
    simp only [le_refl, ↓reduceIte, show s ≠ 0 by omega]; ring
  | t + 1, s, hs, _ => by
    rw [coeff_qPochhammerInfPS_shift a hs (s + (t + 1)), show s + (t + 1) = (s + 1) + t by omega,
      coeff_qPochhammerInfPS_add_of_le a t (s + 1) (by omega) (by omega),
      show (s + 1) + t - s = t + 1 by omega, coeff_qPochhammerInfPS_of_lt a (by omega) (by omega)]
    simp only [show s ≤ s + 1 + t by omega, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte]; ring

private theorem coeff_three_qPochhammerInfPS_one (a : ℂ) :
    PowerSeries.coeff 3 (qPochhammerInfPS a 1 1) = a ^ 2 - a := by
  rw [coeff_qPochhammerInfPS_shift a le_rfl 3, coeff_qPochhammerInfPS_add_of_le a 1 2 (by omega)
    (by omega), show (3 : ℕ) - 1 = 2 from rfl, coeff_qPochhammerInfPS_add_of_le a 0 2 (by omega)
    (by omega)]; split_ifs <;> first | contradiction | omega | ring

private theorem coeff_four_qPochhammerInfPS_one (a : ℂ) :
    PowerSeries.coeff 4 (qPochhammerInfPS a 1 1) = a ^ 2 - a := by
  rw [coeff_qPochhammerInfPS_shift a le_rfl 4, coeff_qPochhammerInfPS_add_of_le a 2 2 (by omega)
    le_rfl, show (4 : ℕ) - 1 = 3 from rfl, coeff_qPochhammerInfPS_add_of_le a 1 2 (by omega)
    (by omega)]; split_ifs <;> first | contradiction | omega | ring

private theorem coeff_zero_invOfUnit (f : ℂ⟦X⟧) :
    PowerSeries.coeff 0 (PowerSeries.invOfUnit f 1) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit,
    inv_one, Units.val_one]

private theorem coeff_mul_one (f g : ℂ⟦X⟧) : PowerSeries.coeff 1 (f * g) = PowerSeries.coeff 0 f *
    PowerSeries.coeff 1 g + PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]

private theorem coeff_mul_two (f g : ℂ⟦X⟧) : PowerSeries.coeff 2 (f * g) =
    PowerSeries.coeff 0 f * PowerSeries.coeff 2 g + PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ← add_assoc]

private theorem coeff_mul_three (f g : ℂ⟦X⟧) : PowerSeries.coeff 3 (f * g) =
    PowerSeries.coeff 0 f * PowerSeries.coeff 3 g + PowerSeries.coeff 1 f * PowerSeries.coeff 2 g +
      PowerSeries.coeff 2 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 3 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    ← add_assoc, ← add_assoc]

private theorem coeff_mul_four (f g : ℂ⟦X⟧) : PowerSeries.coeff 4 (f * g) =
    PowerSeries.coeff 0 f * PowerSeries.coeff 4 g + PowerSeries.coeff 1 f * PowerSeries.coeff 3 g +
      PowerSeries.coeff 2 f * PowerSeries.coeff 2 g +
      PowerSeries.coeff 3 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 4 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ← add_assoc, ← add_assoc, ← add_assoc]

private theorem mul_invOfUnit_coeff (f : ℂ⟦X⟧) (hf : PowerSeries.constantCoeff f = 1) {d : ℕ}
    (hd : 1 ≤ d) : PowerSeries.coeff d (f * PowerSeries.invOfUnit f 1) = 0 := by
  rw [PowerSeries.mul_invOfUnit f 1 (by rw [hf, Units.val_one]), PowerSeries.coeff_one,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

private theorem coeff_one_invOfUnit_qPochhammerInfPS_one (a : ℂ) :
    PowerSeries.coeff 1 (PowerSeries.invOfUnit (qPochhammerInfPS a 1 1) 1) = a := by
  have h := mul_invOfUnit_coeff _ (constantCoeff_qPochhammerInfPS a le_rfl le_rfl) le_rfl
  rw [coeff_mul_one, coeff_zero_qPochhammerInfPS a le_rfl, coeff_qPochhammerInfPS_add_of_le a 0 1
    le_rfl (by omega), coeff_zero_invOfUnit] at h; linear_combination h

private theorem coeff_two_invOfUnit_qPochhammerInfPS_one (a : ℂ) :
    PowerSeries.coeff 2 (PowerSeries.invOfUnit (qPochhammerInfPS a 1 1) 1) = a ^ 2 + a := by
  have h := mul_invOfUnit_coeff _ (constantCoeff_qPochhammerInfPS a le_rfl le_rfl) (d := 2)
    (by omega)
  rw [coeff_mul_two, coeff_zero_qPochhammerInfPS a le_rfl, coeff_qPochhammerInfPS_add_of_le a 0 1
    le_rfl (by omega), coeff_qPochhammerInfPS_add_of_le a 1 1 le_rfl le_rfl,
    coeff_one_invOfUnit_qPochhammerInfPS_one, coeff_zero_invOfUnit] at h; linear_combination h

private theorem coeff_three_invOfUnit_qPochhammerInfPS_one (a : ℂ) :
    PowerSeries.coeff 3 (PowerSeries.invOfUnit (qPochhammerInfPS a 1 1) 1) = a ^ 3 + a ^ 2 + a := by
  have h := mul_invOfUnit_coeff _ (constantCoeff_qPochhammerInfPS a le_rfl le_rfl) (d := 3)
    (by omega)
  rw [coeff_mul_three, coeff_zero_qPochhammerInfPS a le_rfl, coeff_qPochhammerInfPS_add_of_le a 0 1
    le_rfl (by omega), coeff_qPochhammerInfPS_add_of_le a 1 1 le_rfl le_rfl,
    coeff_three_qPochhammerInfPS_one, coeff_two_invOfUnit_qPochhammerInfPS_one,
    coeff_one_invOfUnit_qPochhammerInfPS_one, coeff_zero_invOfUnit] at h; linear_combination h

private theorem coeff_four_invOfUnit_qPochhammerInfPS_one (a : ℂ) :
    PowerSeries.coeff 4 (PowerSeries.invOfUnit (qPochhammerInfPS a 1 1) 1) =
      a ^ 4 + a ^ 3 + 2 * a ^ 2 + a := by
  have h := mul_invOfUnit_coeff _ (constantCoeff_qPochhammerInfPS a le_rfl le_rfl) (d := 4)
    (by omega)
  rw [coeff_mul_four, coeff_zero_qPochhammerInfPS a le_rfl, coeff_qPochhammerInfPS_add_of_le a 0 1
    le_rfl (by omega), coeff_qPochhammerInfPS_add_of_le a 1 1 le_rfl le_rfl,
    coeff_three_qPochhammerInfPS_one, coeff_four_qPochhammerInfPS_one,
    coeff_three_invOfUnit_qPochhammerInfPS_one, coeff_two_invOfUnit_qPochhammerInfPS_one,
    coeff_one_invOfUnit_qPochhammerInfPS_one, coeff_zero_invOfUnit] at h; linear_combination h

private theorem coeff_one_invOfUnit_qPochhammerInfPS_two (a : ℂ) :
    PowerSeries.coeff 1 (PowerSeries.invOfUnit (qPochhammerInfPS a 2 1) 1) = 0 := by
  have h := mul_invOfUnit_coeff _
    (constantCoeff_qPochhammerInfPS a (s := 2) (by omega) le_rfl) le_rfl
  rw [coeff_mul_one, coeff_zero_qPochhammerInfPS a (s := 2) (by omega),
    coeff_qPochhammerInfPS_of_lt a (s := 2) (d := 1) (by omega) (by omega),
    coeff_zero_invOfUnit] at h
  simp only [one_ne_zero, ↓reduceIte] at h; linear_combination h

private theorem zeta_two : zeta 2 = -1 := by
  have h2 := zeta_pow_ne_one (m := 2) (j := 1) le_rfl (by omega)
  rw [pow_one] at h2
  exact (sq_eq_one_iff.mp (zeta_pow_self (m := 2) (by omega))).resolve_left h2

/-- Evaluation of literal `v3` eq. `(1.7)` at $(2, 0)$: $E_2^{\mathrm{lit}}(0) = 1$. -/
theorem glaisherELiteral_two_zero : glaisherELiteral 2 0 = 1 := by
  rw [glaisherELiteral_eq_sum_range_coeff (m := 2) (by omega) 0, show 0 / 2 + 1 = 1 from rfl,
    Finset.range_one, Finset.sum_singleton,
    show Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) by decide]
  simp only [Finset.sum_singleton, pow_one, zeta_two, mul_zero, pow_zero, one_mul, zero_add,
    mul_one]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    constantCoeff_qPochhammerInfPS 1 (by omega) le_rfl,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_invOfUnit, mul_one]

/-- Evaluation of literal `v3` eq. `(1.7)` at $(2, 1)$: $E_2^{\mathrm{lit}}(1) = -1$. -/
theorem glaisherELiteral_two_one : glaisherELiteral 2 1 = -1 := by
  rw [glaisherELiteral_eq_sum_range_coeff (m := 2) (by omega) 1, show 1 / 2 + 1 = 1 from rfl,
    Finset.range_one, Finset.sum_singleton,
    show Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) by decide]
  simp only [Finset.sum_singleton, pow_one, zeta_two, mul_zero, pow_zero, one_mul, zero_add,
    mul_one]
  rw [coeff_mul_one, coeff_zero_qPochhammerInfPS 1 (by omega),
    coeff_one_invOfUnit_qPochhammerInfPS_one (-1),
    coeff_qPochhammerInfPS_of_lt 1 (by omega) (by omega), coeff_zero_invOfUnit]
  simp only [one_ne_zero, ↓reduceIte]; norm_num

/-- Evaluation of literal `v3` eq. `(1.7)` at $(2, 2)$: $E_2^{\mathrm{lit}}(2) = 0$. -/
theorem glaisherELiteral_two_two : glaisherELiteral 2 2 = 0 := by
  rw [glaisherELiteral_eq_sum_range_coeff (m := 2) (by omega) 2, show 2 / 2 + 1 = 2 from rfl,
    Finset.sum_range_succ, Finset.range_one,
    show Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) by decide]
  simp only [Finset.sum_singleton, pow_one, zeta_two, mul_zero, pow_zero, one_mul, mul_one]
  have h0 : PowerSeries.coeff 2 (qPochhammerInfPS (1 : ℂ) (2 * (0 + 1)) 1 *
      PowerSeries.invOfUnit (qPochhammerInfPS (-1 : ℂ) (0 + 1) 1) 1) = -1 := by
    rw [coeff_mul_two, coeff_zero_qPochhammerInfPS 1 (by omega),
      coeff_two_invOfUnit_qPochhammerInfPS_one (-1), coeff_qPochhammerInfPS_of_lt 1 (by omega)
        (by omega), coeff_one_invOfUnit_qPochhammerInfPS_one (-1),
      coeff_qPochhammerInfPS_add_of_le 1 0 2 (by omega) (by omega), coeff_zero_invOfUnit]
    simp only [one_ne_zero, ↓reduceIte]; norm_num
  have h1 : PowerSeries.coeff 2 (PowerSeries.X ^ 2 * qPochhammerInfPS (1 : ℂ) (2 * (1 + 1)) 1 *
      PowerSeries.invOfUnit (qPochhammerInfPS (-1 : ℂ) (1 + 1) 1) 1) = 1 := by
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul']; split_ifs
    · rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        constantCoeff_qPochhammerInfPS 1 (by omega) le_rfl,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_invOfUnit, mul_one]
    · omega
  rw [h0, h1]; norm_num

/-- Evaluation of literal `v3` eq. `(1.7)` at $(2, 3)$: $E_2^{\mathrm{lit}}(3) = -1$. -/
theorem glaisherELiteral_two_three : glaisherELiteral 2 3 = -1 := by
  rw [glaisherELiteral_eq_sum_range_coeff (m := 2) (by omega) 3, show 3 / 2 + 1 = 2 from rfl,
    Finset.sum_range_succ, Finset.range_one,
    show Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) by decide]
  simp only [Finset.sum_singleton, pow_one, zeta_two, mul_zero, pow_zero, one_mul, mul_one]
  have h0 : PowerSeries.coeff 3 (qPochhammerInfPS (1 : ℂ) (2 * (0 + 1)) 1 *
      PowerSeries.invOfUnit (qPochhammerInfPS (-1 : ℂ) (0 + 1) 1) 1) = -1 := by
    rw [coeff_mul_three, coeff_zero_qPochhammerInfPS 1 (by omega),
      coeff_three_invOfUnit_qPochhammerInfPS_one (-1), coeff_qPochhammerInfPS_of_lt 1 (by omega)
        (by omega), coeff_two_invOfUnit_qPochhammerInfPS_one (-1), coeff_qPochhammerInfPS_add_of_le
        1 0 2 (by omega) (by omega), coeff_one_invOfUnit_qPochhammerInfPS_one (-1),
      coeff_qPochhammerInfPS_add_of_le 1 1 2 (by omega) (by omega), coeff_zero_invOfUnit]
    simp only [one_ne_zero, ↓reduceIte]; norm_num
  have h1 : PowerSeries.coeff 3 (PowerSeries.X ^ 2 * qPochhammerInfPS (1 : ℂ) (2 * (1 + 1)) 1 *
      PowerSeries.invOfUnit (qPochhammerInfPS (-1 : ℂ) (1 + 1) 1) 1) = 0 := by
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul']; split_ifs
    · rw [show 3 - 2 = 1 from rfl, coeff_mul_one, coeff_zero_qPochhammerInfPS 1 (by omega),
        coeff_one_invOfUnit_qPochhammerInfPS_two (-1), coeff_qPochhammerInfPS_of_lt 1 (by omega)
          (by omega), coeff_zero_invOfUnit]
      simp only [one_ne_zero, ↓reduceIte]; norm_num
    · omega
  rw [h0, h1, add_zero]

private theorem sum_zeta_three_pow_eval (r : ℕ) :
    ∑ j ∈ ({1, 2} : Finset ℕ), (zeta 3 ^ j) ^ r = if 3 ∣ r then 2 else -1 := by
  have hrew : ∑ j ∈ ({1, 2} : Finset ℕ), (zeta 3 ^ j) ^ r = chi 3 r := by
    rw [← show Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) by decide, chi_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, ← zpow_natCast, Nat.cast_mul]
  rw [hrew, chi_eq_ite (by omega) (r : ℤ)]; simp only [Int.ofNat_dvd]; norm_num

/-- Evaluation of literal `v3` eq. `(1.7)` at $(3, 4)$: $E_3^{\mathrm{lit}}(4) = -3$. -/
theorem glaisherELiteral_three_four : glaisherELiteral 3 4 = -3 := by
  rw [glaisherELiteral_eq_sum_range_coeff (m := 3) (by omega) 4, show 4 / 3 + 1 = 2 from rfl,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, one_mul,
    mul_one]
  have h0 : PowerSeries.coeff 4 (qPochhammerInfPS (1 : ℂ) (3 * (0 + 1)) 1 *
      ∑ j ∈ Finset.Icc 1 (3 - 1),
        PowerSeries.invOfUnit (qPochhammerInfPS (zeta 3 ^ j) (0 + 1) 1) 1) = -3 := by
    rw [show (0 : ℕ) + 1 = 1 from rfl, show 3 * 1 = 3 from rfl,
      show Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) by decide, coeff_mul_four,
      coeff_zero_qPochhammerInfPS 1 (by omega),
      coeff_qPochhammerInfPS_of_lt 1 (by omega) (show 1 < 3 by omega),
      coeff_qPochhammerInfPS_of_lt 1 (by omega) (show 2 < 3 by omega),
      show PowerSeries.coeff 3 (qPochhammerInfPS (1 : ℂ) 3 1) = -1 from
        coeff_qPochhammerInfPS_add_of_le 1 0 3 (by omega) (by omega),
      show PowerSeries.coeff 4 (qPochhammerInfPS (1 : ℂ) 3 1) = -1 from
        coeff_qPochhammerInfPS_add_of_le 1 1 3 (by omega) (by omega)]
    have hpow1 : ∑ j ∈ ({1, 2} : Finset ℕ), zeta 3 ^ j = -1 := by
      have h := sum_zeta_three_pow_eval 1
      simp only [pow_one, show ¬ (3 : ℕ) ∣ 1 by omega, ↓reduceIte] at h; exact h
    simp only [show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, zero_mul,
      one_mul, add_zero, map_sum, coeff_zero_invOfUnit, coeff_one_invOfUnit_qPochhammerInfPS_one,
      coeff_four_invOfUnit_qPochhammerInfPS_one, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_pair (by decide : (1 : ℕ) ≠ 2), nsmul_eq_mul, mul_one,
      sum_zeta_three_pow_eval, hpow1, show ¬ (3 : ℕ) ∣ 2 by omega, dvd_refl 3,
      show ¬ (3 : ℕ) ∣ 4 by omega]; norm_num
  have h1 : PowerSeries.coeff 4 (PowerSeries.X ^ 3 * qPochhammerInfPS (1 : ℂ) (3 * (1 + 1)) 1 *
      ∑ j ∈ Finset.Icc 1 (3 - 1),
        PowerSeries.invOfUnit (qPochhammerInfPS (zeta 3 ^ j) (1 + 1) 1) 1) = 0 := by
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul']; split_ifs
    · rw [show 4 - 3 = 1 from rfl, show 3 * (1 + 1) = 6 from rfl, show (1 : ℕ) + 1 = 2 from rfl,
        coeff_mul_one, coeff_zero_qPochhammerInfPS 1 (by omega),
        coeff_qPochhammerInfPS_of_lt 1 (by omega) (show 1 < 6 by omega)]
      simp only [map_sum, coeff_one_invOfUnit_qPochhammerInfPS_two, Finset.sum_const_zero,
        mul_zero, zero_mul, add_zero, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
    · omega
  rw [h0, h1, add_zero]

/-- Counterexample to literal `v3` Theorem 1.4 under $n > 1$ at $(2, 3)$. -/
theorem not_theorem_1_4_literal_gt_one :
    ¬ ∀ (m : ℕ), 2 ≤ m → ∀ (n : ℕ), 1 < n →
      (glaisherC m n : ℂ) = ((glaisherD m n : ℂ) + glaisherELiteral m n) / m := by
  intro h
  have hCD : (2 : ℂ) * (glaisherC 2 3 : ℂ) = (glaisherD 2 3 : ℂ) := by
    exact_mod_cast two_mul_glaisherC_two_succ_eq_glaisherD_two_succ (n := 2) (by omega)
  have hmul := congrArg (· * (2 : ℂ)) (h 2 le_rfl 3 (by omega))
  rw [Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0),
    glaisherELiteral_two_three] at hmul
  have h0 : (0 : ℂ) = -1 := by linear_combination hmul - hCD
  norm_num at h0

/-- Counterexample to literal `v3` Theorem 1.4 at $(2, 3)$. -/
theorem not_theorem_1_4_literal : ¬ ∀ (m : ℕ), 2 ≤ m → ∀ (n : ℕ),
    (glaisherC m n : ℂ) = ((glaisherD m n : ℂ) + glaisherELiteral m n) / m :=
  fun h ↦ not_theorem_1_4_literal_gt_one fun m hm n _ ↦ h m hm n

/-- Non-vacuity witness for literal `v3` Theorem 1.4 at $(m, n) = (2, 2)$. -/
theorem theorem_1_4_literal_nonvacuous : ∃ m n : ℕ, 2 ≤ m ∧ 1 < n ∧
    (glaisherC m n : ℂ) = ((glaisherD m n : ℂ) + glaisherELiteral m n) / m := by
  refine ⟨2, 2, le_rfl, by omega, ?_⟩
  have hCD : (2 : ℂ) * (glaisherC 2 2 : ℂ) = (glaisherD 2 2 : ℂ) := by
    exact_mod_cast two_mul_glaisherC_two_succ_eq_glaisherD_two_succ (n := 1) le_rfl
  rw [glaisherELiteral_two_two, add_zero, Nat.cast_ofNat]
  exact eq_div_of_mul_eq (by norm_num) (by rw [mul_comm, hCD])

/-- Counterexample to Theorem 1.5 under literal `v3` eq. `(1.7)` at $X^4$. -/
theorem not_theorem_1_5_literal :
    ¬ (errorPowerSeriesLiteral 3 = 2 - PowerSeries.X - 2 * PowerSeries.X ^ 2 +
      ∑' k : ℕ, (-1 : ℂ⟦X⟧) ^ (k + 2) * PowerSeries.C (chi 3 ((k : ℤ) + 1)) *
        (PowerSeries.X : ℂ⟦X⟧) ^ ((k + 3).choose 2 + 1)) := by
  intro h; have hc := congrArg (PowerSeries.coeff 4) h
  have hdvd : ∀ k : ℕ, (PowerSeries.X : ℂ⟦X⟧) ^ (1 * k) ∣ (-1 : ℂ⟦X⟧) ^ (k + 2) *
      PowerSeries.C (chi 3 ((k : ℤ) + 1)) * (PowerSeries.X : ℂ⟦X⟧) ^ ((k + 3).choose 2 + 1) := by
    refine fun k ↦ dvd_mul_of_dvd_right (pow_dvd_pow _ ?_) _
    rw [one_mul]; induction k with
    | zero => omega
    | succ k _ =>
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]; omega
  have hge6 : ∀ r : ℕ, 6 ≤ (r + 4).choose 2 := fun r ↦ by
    rw [Nat.choose_two_right, show r + 4 - 1 = r + 3 by omega]
    have : 12 ≤ (r + 4) * (r + 3) := by nlinarith
    omega
  have h2C : (2 : ℂ⟦X⟧) = PowerSeries.C 2 := (map_ofNat (PowerSeries.C : ℂ →+* ℂ⟦X⟧) 2).symm
  rw [← glaisherELiteral_def, glaisherELiteral_three_four, map_add, map_sub, map_sub, h2C,
    PowerSeries.coeff_C, PowerSeries.coeff_X, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    coeff_tsum_of_X_pow_dvd le_rfl _ hdvd 4, Nat.div_one] at hc
  have hsum : (∑ k ∈ Finset.range (4 + 1), PowerSeries.coeff 4 ((-1 : ℂ⟦X⟧) ^ (k + 2) *
      PowerSeries.C (chi 3 ((k : ℤ) + 1)) * (PowerSeries.X : ℂ⟦X⟧) ^ ((k + 3).choose 2 + 1))) =
      -1 := by
    rw [Finset.sum_eq_single 0]
    · have hchi1 : chi 3 (((0 : ℕ) : ℤ) + 1) = -1 := by
        rw [Nat.cast_zero, zero_add, chi_eq_ite (by omega) 1,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      have hpow4 : ((0 : ℕ) + 3).choose 2 + 1 = 4 := by decide
      rw [show (-1 : ℂ⟦X⟧) ^ (0 + 2) = 1 by rw [zero_add, sq, neg_mul_neg, one_mul], one_mul,
        hpow4, PowerSeries.coeff_C_mul_X_pow, hchi1]
      simp only [↓reduceIte]
    · intro k _ hk0
      have h5 : 5 ≤ (k + 3).choose 2 + 1 := by
        have h6 := hge6 (k - 1); rw [show k - 1 + 4 = k + 3 by omega] at h6; omega
      exact (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (pow_dvd_pow _ h5) _)) 4 (by omega)
    · exact fun h0 ↦ absurd (Finset.mem_range.mpr (by omega)) h0
  rw [hsum] at hc
  simp only [show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
    ↓reduceIte] at hc
  norm_num at hc

/-- Counterexample to literal `v3` Theorem 1.7 at $(2, 2)$. -/
theorem not_theorem_1_7_literal :
    ¬ ∀ (m : ℕ), 2 ≤ m → ∀ (n : ℕ), 1 ≤ n → (glaisherA m n : ℂ) =
      (∑ k ∈ Finset.Icc 1 (m - 2), (glaisherBMod m k n : ℂ)) +
        ((glaisherD m (n + 1) : ℂ) + glaisherELiteral m (n + 1)) / m := by
  intro h; have h22 := h 2 le_rfl 2 (by omega)
  obtain ⟨h1, h2⟩ := glaisherA_eq_sum_glaisherBMod_add_glaisherC_succ (m := 2) le_rfl (n := 2)
    (by omega)
  have hAC : (glaisherA 2 2 : ℂ) = (∑ k ∈ Finset.Icc 1 (2 - 2), (glaisherBMod 2 k 2 : ℂ)) +
      (glaisherC 2 3 : ℂ) := by exact_mod_cast h1.trans h2
  have hCD : (2 : ℂ) * (glaisherC 2 3 : ℂ) = (glaisherD 2 3 : ℂ) := by
    exact_mod_cast two_mul_glaisherC_two_succ_eq_glaisherD_two_succ (n := 2) (by omega)
  rw [hAC, show (2 : ℕ) + 1 = 3 from rfl, glaisherELiteral_two_three, Nat.cast_ofNat] at h22
  have hmul := congrArg (· * (2 : ℂ)) (add_left_cancel h22)
  rw [div_mul_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)] at hmul
  have h0 : (0 : ℂ) = -1 := by linear_combination hmul - hCD
  norm_num at h0

end Papers.arxiv_2512_12346
