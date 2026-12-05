module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Sellers, "Elementary Proofs and
   Generalizations of Recent Congruences of Thejitha and Fathima", arXiv:2510.01572,
   https://arxiv.org/abs/2510.01572. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01572.Basic

import Mathlib.Data.ZMod.Basic

/-!
# Characteristic-$3$ Dissections for Odd-Colored Partition Series

Formalization of the Section 4 generating-function $3$-dissections and $27$-dissections over
`ZMod 3` from James A. Sellers, *"Elementary Proofs and Generalizations of Recent Congruences of
Thejitha and Fathima"* (`arXiv:2510.01572`). All results are proved under standard Lean axioms.

## Main declarations

* **Characteristic-$3$ unit-power and $D$-series dissection helpers**: `fUnit_zpow_three`,
  `DSeries_three_dissect_mod_three`, and `dissect 3 r` extraction lemmas for
  `expand 3 _ g * (f_2 * f_1⁻¹^2)`, `expand 3 _ g * (f_2^2 * f_1⁻¹)`, and
  `expand 3 _ g * DSeries R`.
* **Equation `\eqref{3n1_mod3}`**: `dissect_three_one_a5_mod_three`.
* **Theorem 4.1 dissections (`0 ≤ t ≤ 8`)**: `dissect_27_mod3_divisibility_zero`.
* **Unnumbered Section 4 internal congruence dissections (`0 ≤ t ≤ 8`)**: `rShift`, `sShift`, and
  `dissect_27_eq_dissect_3_mod_three`.

## Source correspondence

Corresponds to `Thejitha_Fathima_ElementaryProofs_Oct1_2025.tex`
(`arXiv:2510.01572`), Section 4 (lines 255–1098): the `\eqref{3n1_mod3}` identity for $a_5$, all
nine cases $0 \le t \le 8$ of Theorem `\ref{thm:mod3_divisibilities}` (including $t = 0$ via
$D(q)$), and all nine cases $0 \le t \le 8$ of the internal congruence theorem (fixing the minor
intermediate typo $a_{26}(n) \to a_{26}(3n)$ in the $t = 8$ proof).
-/

public section

namespace Papers.arxiv_2510_01572

open PowerSeries

/-! ### Unit-Power and $3$-Dissection Helpers in Characteristic $3$ -/

private lemma dissect_mul_add {R : Type*} [Semiring R] (m₁ m₂ r₁ r₂ : ℕ) (f : R⟦X⟧) :
    PowerSeries.dissect (m₁ * m₂) (m₁ * r₂ + r₁) f =
      PowerSeries.dissect m₂ r₂ (PowerSeries.dissect m₁ r₁ f) := by
  ext n
  simp only [PowerSeries.coeff_dissect]
  rw [show m₁ * (m₂ * n + r₂) + r₁ = m₁ * m₂ * n + (m₁ * r₂ + r₁) by ring]

/-- Cube identity for `fUnit` in characteristic $3$: $f_a^3 = f_{3a}$ as integer powers. -/
theorem fUnit_zpow_three {R : Type*} [CommRing R] [CharP R 3] {a : ℕ} (ha : a ≠ 0) :
    fUnit R a ha ^ (3 : ℤ) = fUnit R (a * 3) (mul_ne_zero ha (NeZero.ne 3)) := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
  simpa only [one_mul, pow_one] using fUnit_expand_prime (by decide : Nat.Prime 3) ha 1

/-- Characteristic-$3$ $3$-dissection of $D(X)$: $D(X) = D(X^9) + X Y(X^3)$. -/
theorem DSeries_three_dissect_mod_three {R : Type*} [CommRing R] [CharP R 3] :
    DSeries R = PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) +
      PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) (YSeries R) := by
  set Z : R⟦X⟧ := PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) (YSeries R)
  have h3Z : (3 : ℕ) • Z = 0 := by
    rw [nsmul_eq_mul, ← map_natCast PowerSeries.C 3, CharP.cast_eq_zero R 3, map_zero, zero_mul]
  have hD := DSeries_three_dissect R
  calc
    DSeries R
      = PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) - (2 : ℕ) • Z := hD
    _ = PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) - (2 : ℕ) • Z + (3 : ℕ) • Z := by
        rw [h3Z, add_zero]
    _ = PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) + Z := by
        rw [show (3 : ℕ) • Z = (2 : ℕ) • Z + Z by rw [succ_nsmul], ← add_assoc, sub_add_cancel]

private lemma DUnit_inv_eq {R : Type*} [CommRing R] :
    (DUnit R)⁻¹ = (fUnit R 1 one_ne_zero)⁻¹ ^ 2 * fUnit R 2 (NeZero.ne 2) := by
  have hD : DUnit R = fUnit R 1 one_ne_zero ^ 2 * (fUnit R 2 (NeZero.ne 2))⁻¹ := by
    apply Units.ext
    simp [DSeries_eq_fUnit]
  rw [hD, mul_inv_rev, inv_inv, inv_pow, mul_comm]

private lemma YUnit_eq {R : Type*} [CommRing R] :
    YUnit R = fUnit R 1 one_ne_zero * fUnit R 6 (NeZero.ne 6) ^ 2 *
      (fUnit R 2 (NeZero.ne 2))⁻¹ * (fUnit R 3 (NeZero.ne 3))⁻¹ := by
  apply Units.ext
  simp [YSeries_eq_fUnit]

private lemma f2_div_f1_sq_expand_form {R : Type*} [CommRing R] [CharP R 3] :
    ((fUnit R 2 (NeZero.ne 2) * (fUnit R 1 one_ne_zero)⁻¹ ^ 2 : (R⟦X⟧)ˣ) : R⟦X⟧) =
      PowerSeries.expand 3 (NeZero.ne 3)
          (((fUnit R 1 one_ne_zero)⁻¹ ^ 2 * fUnit R 2 (NeZero.ne 2) *
            fUnit R 3 (NeZero.ne 3) ^ 4 *
            (fUnit R 6 (NeZero.ne 6))⁻¹ ^ 2 : (R⟦X⟧)ˣ) : R⟦X⟧) +
        PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3)
          ((2 : R) • (((fUnit R 1 one_ne_zero)⁻¹ * fUnit R 3 (NeZero.ne 3) *
            fUnit R 6 (NeZero.ne 6) : (R⟦X⟧)ˣ) : R⟦X⟧)) +
        PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3)
          (((fUnit R 2 (NeZero.ne 2))⁻¹ * (fUnit R 3 (NeZero.ne 3))⁻¹ ^ 2 *
            fUnit R 6 (NeZero.ne 6) ^ 4 : (R⟦X⟧)ˣ) : R⟦X⟧) := by
  have h9 : PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) =
      PowerSeries.expand 3 (NeZero.ne 3)
        ((expandDUnit R 3 (NeZero.ne 3) : (R⟦X⟧)ˣ) : R⟦X⟧) := by
    rw [expandDUnit_val]
    exact PowerSeries.expand_mul 3 (NeZero.ne 3) 3 (NeZero.ne 3) (DSeries R)
  have hinv : (((expandDUnit R 3 (NeZero.ne 3))⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) =
      PowerSeries.expand 3 (NeZero.ne 3) (((DUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) := by
    refine (Units.isUnit (expandDUnit R 3 (NeZero.ne 3))).mul_left_cancel ?_
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, expandDUnit_val, ← DUnit_val,
      ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hD3 : expandDUnit R 3 (NeZero.ne 3) =
      fUnit R 3 (NeZero.ne 3) ^ 2 * (fUnit R 6 (NeZero.ne 6))⁻¹ := by
    simpa only [show 3 * 2 = 6 by decide] using expandDUnit_eq_fUnit R 3 (NeZero.ne 3)
  have hu0 : expandDUnit R 3 (NeZero.ne 3) ^ 2 * (DUnit R)⁻¹ =
      (fUnit R 1 one_ne_zero)⁻¹ ^ 2 * fUnit R 2 (NeZero.ne 2) *
        fUnit R 3 (NeZero.ne 3) ^ 4 * (fUnit R 6 (NeZero.ne 6))⁻¹ ^ 2 := by
    rw [hD3, DUnit_inv_eq, mul_pow, ← pow_mul, inv_pow]
    ac_rfl
  have hu1 : expandDUnit R 3 (NeZero.ne 3) * YUnit R * (DUnit R)⁻¹ =
      (fUnit R 1 one_ne_zero)⁻¹ * fUnit R 3 (NeZero.ne 3) * fUnit R 6 (NeZero.ne 6) := by
    rw [hD3, YUnit_eq, DUnit_inv_eq]
    have h1 : fUnit R 1 one_ne_zero * (fUnit R 1 one_ne_zero)⁻¹ ^ 2 =
        (fUnit R 1 one_ne_zero)⁻¹ := by
      rw [sq, ← mul_assoc, mul_inv_cancel, one_mul]
    have h2 : (fUnit R 2 (NeZero.ne 2))⁻¹ * fUnit R 2 (NeZero.ne 2) = 1 := inv_mul_cancel _
    have h3 : fUnit R 3 (NeZero.ne 3) ^ 2 * (fUnit R 3 (NeZero.ne 3))⁻¹ =
        fUnit R 3 (NeZero.ne 3) := by
      rw [sq, mul_assoc, mul_inv_cancel, mul_one]
    have h6 : (fUnit R 6 (NeZero.ne 6))⁻¹ * fUnit R 6 (NeZero.ne 6) ^ 2 =
        fUnit R 6 (NeZero.ne 6) := by
      rw [sq, ← mul_assoc, inv_mul_cancel, one_mul]
    calc
      _ = (fUnit R 1 one_ne_zero * (fUnit R 1 one_ne_zero)⁻¹ ^ 2) *
            ((fUnit R 2 (NeZero.ne 2))⁻¹ * fUnit R 2 (NeZero.ne 2)) *
            (fUnit R 3 (NeZero.ne 3) ^ 2 * (fUnit R 3 (NeZero.ne 3))⁻¹) *
            ((fUnit R 6 (NeZero.ne 6))⁻¹ * fUnit R 6 (NeZero.ne 6) ^ 2) := by ac_rfl
      _ = _ := by rw [h1, h2, h3, h6, mul_one]
  have hu2 : YUnit R ^ 2 * (DUnit R)⁻¹ =
      (fUnit R 2 (NeZero.ne 2))⁻¹ * (fUnit R 3 (NeZero.ne 3))⁻¹ ^ 2 *
        fUnit R 6 (NeZero.ne 6) ^ 4 := by
    rw [YUnit_eq, DUnit_inv_eq]
    have hrearr : ∀ a b c d e f : (R⟦X⟧)ˣ,
        a * b * c * d * (e * f) = (a * e) * (c * f) * d * b :=
      fun _ _ _ _ _ _ ↦ by ac_rfl
    have h1 : fUnit R 1 one_ne_zero ^ 2 * (fUnit R 1 one_ne_zero)⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel, one_pow]
    have h2 : (fUnit R 2 (NeZero.ne 2))⁻¹ ^ 2 * fUnit R 2 (NeZero.ne 2) =
        (fUnit R 2 (NeZero.ne 2))⁻¹ := by
      rw [sq, mul_assoc, inv_mul_cancel, mul_one]
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, show 2 * 2 = 4 by decide, hrearr, h1, h2, one_mul]
  rw [f2_div_f1_sq_three_dissect_mod_three, h9, hinv, add_mul, add_mul]
  have ht0 :
      PowerSeries.expand 3 (NeZero.ne 3)
          ((expandDUnit R 3 (NeZero.ne 3) : (R⟦X⟧)ˣ) : R⟦X⟧) ^ 2 *
          PowerSeries.expand 3 (NeZero.ne 3) (((DUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) =
        PowerSeries.expand 3 (NeZero.ne 3)
          (((fUnit R 1 one_ne_zero)⁻¹ ^ 2 * fUnit R 2 (NeZero.ne 2) *
            fUnit R 3 (NeZero.ne 3) ^ 4 *
            (fUnit R 6 (NeZero.ne 6))⁻¹ ^ 2 : (R⟦X⟧)ˣ) : R⟦X⟧) := by
    rw [← map_pow, ← map_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, hu0]
  have ht1 :
      (2 : R) • (PowerSeries.X *
          PowerSeries.expand 3 (NeZero.ne 3)
            ((expandDUnit R 3 (NeZero.ne 3) : (R⟦X⟧)ˣ) : R⟦X⟧) *
          PowerSeries.expand 3 (NeZero.ne 3) (YSeries R)) *
          PowerSeries.expand 3 (NeZero.ne 3) (((DUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) =
        PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3)
          ((2 : R) • (((fUnit R 1 one_ne_zero)⁻¹ * fUnit R 3 (NeZero.ne 3) *
            fUnit R 6 (NeZero.ne 6) : (R⟦X⟧)ˣ) : R⟦X⟧)) := by
    rw [smul_mul_assoc, mul_assoc PowerSeries.X, mul_assoc PowerSeries.X,
      ← mul_smul_comm (2 : R) PowerSeries.X, ← YUnit_val, ← map_mul, ← map_mul, ← map_smul,
      ← Units.val_mul, ← Units.val_mul, hu1]
  have ht2 :
      PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) (YSeries R) ^ 2 *
          PowerSeries.expand 3 (NeZero.ne 3) (((DUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) =
        PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3)
          (((fUnit R 2 (NeZero.ne 2))⁻¹ * (fUnit R 3 (NeZero.ne 3))⁻¹ ^ 2 *
            fUnit R 6 (NeZero.ne 6) ^ 4 : (R⟦X⟧)ˣ) : R⟦X⟧) := by
    rw [mul_assoc (PowerSeries.X ^ 2), ← YUnit_val, ← map_pow, ← map_mul,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul, hu2]
  rw [ht0, ht1, ht2]

private lemma expand_mul_f2_div_f1_sq_eq {R : Type*} [CommRing R] [CharP R 3] (g : R⟦X⟧) :
    PowerSeries.expand 3 (NeZero.ne 3) g *
        ((fUnit R 2 (NeZero.ne 2) * (fUnit R 1 one_ne_zero)⁻¹ ^ 2 : (R⟦X⟧)ˣ) : R⟦X⟧) =
      PowerSeries.expand 3 (NeZero.ne 3) (g *
          (((fUnit R 1 one_ne_zero)⁻¹ ^ 2 * fUnit R 2 (NeZero.ne 2) *
            fUnit R 3 (NeZero.ne 3) ^ 4 *
            (fUnit R 6 (NeZero.ne 6))⁻¹ ^ 2 : (R⟦X⟧)ˣ) : R⟦X⟧)) +
        PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) (g *
          ((2 : R) • (((fUnit R 1 one_ne_zero)⁻¹ * fUnit R 3 (NeZero.ne 3) *
            fUnit R 6 (NeZero.ne 6) : (R⟦X⟧)ˣ) : R⟦X⟧))) +
        PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) (g *
          (((fUnit R 2 (NeZero.ne 2))⁻¹ * (fUnit R 3 (NeZero.ne 3))⁻¹ ^ 2 *
            fUnit R 6 (NeZero.ne 6) ^ 4 : (R⟦X⟧)ˣ) : R⟦X⟧)) := by
  rw [f2_div_f1_sq_expand_form, mul_add, mul_add, ← map_mul,
    mul_left_comm (PowerSeries.expand 3 (NeZero.ne 3) g) PowerSeries.X, ← map_mul,
    mul_left_comm (PowerSeries.expand 3 (NeZero.ne 3) g) (PowerSeries.X ^ 2), ← map_mul]

/-- $0$-residue extraction from `expand 3 _ g * (f_2 * f_1⁻¹^2)` in characteristic $3$. -/
theorem dissect_three_zero_expand_mul_f2_div_f1_sq {R : Type*} [CommRing R] [CharP R 3]
    (g : R⟦X⟧) :
    PowerSeries.dissect 3 0 (PowerSeries.expand 3 (NeZero.ne 3) g *
        ((fUnit R 2 (NeZero.ne 2) * (fUnit R 1 one_ne_zero)⁻¹ ^ 2 : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      g * (((fUnit R 1 one_ne_zero)⁻¹ ^ 2 * fUnit R 2 (NeZero.ne 2) *
        fUnit R 3 (NeZero.ne 3) ^ 4 * (fUnit R 6 (NeZero.ne 6))⁻¹ ^ 2 : (R⟦X⟧)ˣ) : R⟦X⟧) :=
  PowerSeries.dissect_three_zero_of_eq (expand_mul_f2_div_f1_sq_eq g)

/-- $1$-residue extraction from `expand 3 _ g * (f_2 * f_1⁻¹^2)` in characteristic $3$. -/
theorem dissect_three_one_expand_mul_f2_div_f1_sq {R : Type*} [CommRing R] [CharP R 3]
    (g : R⟦X⟧) :
    PowerSeries.dissect 3 1 (PowerSeries.expand 3 (NeZero.ne 3) g *
        ((fUnit R 2 (NeZero.ne 2) * (fUnit R 1 one_ne_zero)⁻¹ ^ 2 : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      g * ((2 : R) • (((fUnit R 1 one_ne_zero)⁻¹ * fUnit R 3 (NeZero.ne 3) *
        fUnit R 6 (NeZero.ne 6) : (R⟦X⟧)ˣ) : R⟦X⟧)) :=
  PowerSeries.dissect_three_one_of_eq (expand_mul_f2_div_f1_sq_eq g)

/-- $2$-residue extraction from `expand 3 _ g * (f_2 * f_1⁻¹^2)` in characteristic $3$. -/
theorem dissect_three_two_expand_mul_f2_div_f1_sq {R : Type*} [CommRing R] [CharP R 3]
    (g : R⟦X⟧) :
    PowerSeries.dissect 3 2 (PowerSeries.expand 3 (NeZero.ne 3) g *
        ((fUnit R 2 (NeZero.ne 2) * (fUnit R 1 one_ne_zero)⁻¹ ^ 2 : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      g * (((fUnit R 2 (NeZero.ne 2))⁻¹ * (fUnit R 3 (NeZero.ne 3))⁻¹ ^ 2 *
        fUnit R 6 (NeZero.ne 6) ^ 4 : (R⟦X⟧)ˣ) : R⟦X⟧) :=
  PowerSeries.dissect_three_two_of_eq (expand_mul_f2_div_f1_sq_eq g)

private lemma f2_sq_div_f1_expand_form {R : Type*} [CommRing R] :
    ((fUnit R 2 (NeZero.ne 2) ^ 2 * (fUnit R 1 one_ne_zero)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) =
      PowerSeries.expand 3 (NeZero.ne 3)
          (((fUnit R 1 one_ne_zero)⁻¹ * fUnit R 2 (NeZero.ne 2) *
            fUnit R 3 (NeZero.ne 3) ^ 2 * (fUnit R 6 (NeZero.ne 6))⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) +
        PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3)
          (((fUnit R 3 (NeZero.ne 3))⁻¹ * fUnit R 6 (NeZero.ne 6) ^ 2 : (R⟦X⟧)ˣ) : R⟦X⟧) +
        PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) (0 : R⟦X⟧) := by
  have h0 : expandUnits R 3 (NeZero.ne 3)
      ((fUnit R 1 one_ne_zero)⁻¹ * fUnit R 2 (NeZero.ne 2) *
        fUnit R 3 (NeZero.ne 3) ^ 2 * (fUnit R 6 (NeZero.ne 6))⁻¹) =
      fUnit R 6 (NeZero.ne 6) * fUnit R 9 (NeZero.ne 9) ^ 2 *
        (fUnit R 3 (NeZero.ne 3))⁻¹ * (fUnit R 18 (NeZero.ne 18))⁻¹ := by
    simp only [map_mul, map_inv, map_pow, expandUnits_fUnit]
    ac_rfl
  have h1 : expandUnits R 3 (NeZero.ne 3)
      ((fUnit R 3 (NeZero.ne 3))⁻¹ * fUnit R 6 (NeZero.ne 6) ^ 2) =
      fUnit R 18 (NeZero.ne 18) ^ 2 * (fUnit R 9 (NeZero.ne 9))⁻¹ := by
    simp only [map_mul, map_inv, map_pow, expandUnits_fUnit]
    rw [mul_comm]
  rw [f2_sq_div_f1_three_dissect, map_zero, mul_zero, add_zero, ← expandUnits_val, h0,
    ← expandUnits_val, h1]

private lemma expand_mul_f2_sq_div_f1_eq {R : Type*} [CommRing R] (g : R⟦X⟧) :
    PowerSeries.expand 3 (NeZero.ne 3) g *
        ((fUnit R 2 (NeZero.ne 2) ^ 2 * (fUnit R 1 one_ne_zero)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) =
      PowerSeries.expand 3 (NeZero.ne 3) (g *
          (((fUnit R 1 one_ne_zero)⁻¹ * fUnit R 2 (NeZero.ne 2) *
            fUnit R 3 (NeZero.ne 3) ^ 2 *
            (fUnit R 6 (NeZero.ne 6))⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)) +
        PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) (g *
          (((fUnit R 3 (NeZero.ne 3))⁻¹ * fUnit R 6 (NeZero.ne 6) ^ 2 : (R⟦X⟧)ˣ) : R⟦X⟧)) +
        PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) (0 : R⟦X⟧) := by
  rw [f2_sq_div_f1_expand_form, mul_add, mul_add, ← map_mul,
    mul_left_comm (PowerSeries.expand 3 (NeZero.ne 3) g) PowerSeries.X, ← map_mul,
    mul_left_comm (PowerSeries.expand 3 (NeZero.ne 3) g) (PowerSeries.X ^ 2), ← map_mul,
    mul_zero]

/-- $0$-residue extraction from `expand 3 _ g * (f_2^2 * f_1⁻¹)`. -/
theorem dissect_three_zero_expand_mul_f2_sq_div_f1 {R : Type*} [CommRing R] (g : R⟦X⟧) :
    PowerSeries.dissect 3 0 (PowerSeries.expand 3 (NeZero.ne 3) g *
        ((fUnit R 2 (NeZero.ne 2) ^ 2 * (fUnit R 1 one_ne_zero)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      g * (((fUnit R 1 one_ne_zero)⁻¹ * fUnit R 2 (NeZero.ne 2) *
        fUnit R 3 (NeZero.ne 3) ^ 2 * (fUnit R 6 (NeZero.ne 6))⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) :=
  PowerSeries.dissect_three_zero_of_eq (expand_mul_f2_sq_div_f1_eq g)

/-- $1$-residue extraction from `expand 3 _ g * (f_2^2 * f_1⁻¹)`. -/
theorem dissect_three_one_expand_mul_f2_sq_div_f1 {R : Type*} [CommRing R] (g : R⟦X⟧) :
    PowerSeries.dissect 3 1 (PowerSeries.expand 3 (NeZero.ne 3) g *
        ((fUnit R 2 (NeZero.ne 2) ^ 2 * (fUnit R 1 one_ne_zero)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      g * (((fUnit R 3 (NeZero.ne 3))⁻¹ * fUnit R 6 (NeZero.ne 6) ^ 2 : (R⟦X⟧)ˣ) : R⟦X⟧) :=
  PowerSeries.dissect_three_one_of_eq (expand_mul_f2_sq_div_f1_eq g)

/-- $2$-residue extraction from `expand 3 _ g * (f_2^2 * f_1⁻¹)` vanishes identically. -/
theorem dissect_three_two_expand_mul_f2_sq_div_f1 {R : Type*} [CommRing R] (g : R⟦X⟧) :
    PowerSeries.dissect 3 2 (PowerSeries.expand 3 (NeZero.ne 3) g *
        ((fUnit R 2 (NeZero.ne 2) ^ 2 * (fUnit R 1 one_ne_zero)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)) = 0 :=
  PowerSeries.dissect_three_two_of_eq (expand_mul_f2_sq_div_f1_eq g)

private lemma DSeries_expand_form {R : Type*} [CommRing R] [CharP R 3] :
    DSeries R =
      PowerSeries.expand 3 (NeZero.ne 3)
          ((fUnit R 3 (NeZero.ne 3) ^ 2 * (fUnit R 6 (NeZero.ne 6))⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) +
        PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) (YSeries R) +
        PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) (0 : R⟦X⟧) := by
  have hD3 : PowerSeries.expand 9 (NeZero.ne 9) (DSeries R) =
      PowerSeries.expand 3 (NeZero.ne 3)
        ((fUnit R 3 (NeZero.ne 3) ^ 2 * (fUnit R 6 (NeZero.ne 6))⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) := by
    rw [PowerSeries.expand_mul 3 (NeZero.ne 3) 3 (NeZero.ne 3) (DSeries R), ← expandDUnit_val]
    have h6 := expandDUnit_eq_fUnit R 3 (NeZero.ne 3)
    simp only [show 3 * 2 = 6 by decide] at h6
    rw [h6]
  rw [DSeries_three_dissect_mod_three, hD3, map_zero, mul_zero, add_zero]

private lemma expand_mul_DSeries_eq {R : Type*} [CommRing R] [CharP R 3] (g : R⟦X⟧) :
    PowerSeries.expand 3 (NeZero.ne 3) g * DSeries R =
      PowerSeries.expand 3 (NeZero.ne 3) (g *
          ((fUnit R 3 (NeZero.ne 3) ^ 2 * (fUnit R 6 (NeZero.ne 6))⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)) +
        PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) (g * YSeries R) +
        PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) (0 : R⟦X⟧) := by
  rw [DSeries_expand_form, mul_add, mul_add, ← map_mul,
    mul_left_comm (PowerSeries.expand 3 (NeZero.ne 3) g) PowerSeries.X, ← map_mul,
    mul_left_comm (PowerSeries.expand 3 (NeZero.ne 3) g) (PowerSeries.X ^ 2), ← map_mul,
    mul_zero]

/-- $0$-residue extraction from `expand 3 _ g * DSeries R` in characteristic $3$. -/
theorem dissect_three_zero_expand_mul_DSeries {R : Type*} [CommRing R] [CharP R 3] (g : R⟦X⟧) :
    PowerSeries.dissect 3 0 (PowerSeries.expand 3 (NeZero.ne 3) g * DSeries R) =
      g * ((fUnit R 3 (NeZero.ne 3) ^ 2 * (fUnit R 6 (NeZero.ne 6))⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) :=
  PowerSeries.dissect_three_zero_of_eq (expand_mul_DSeries_eq g)

/-- $2$-residue extraction from `expand 3 _ g * DSeries R` vanishes in characteristic $3$. -/
theorem dissect_three_two_expand_mul_DSeries {R : Type*} [CommRing R] [CharP R 3] (g : R⟦X⟧) :
    PowerSeries.dissect 3 2 (PowerSeries.expand 3 (NeZero.ne 3) g * DSeries R) = 0 :=
  PowerSeries.dissect_three_two_of_eq (expand_mul_DSeries_eq g)

/-! ### Private `f_1^a f_2^b` Exponent Machinery over `ZMod 3` -/

private noncomputable def f12Unit (a b : ℤ) : ((ZMod 3)⟦X⟧)ˣ :=
  fUnit (ZMod 3) 1 one_ne_zero ^ a * fUnit (ZMod 3) 2 (NeZero.ne 2) ^ b

private noncomputable def f12Pow (a b : ℤ) : (ZMod 3)⟦X⟧ :=
  (f12Unit a b : (ZMod 3)⟦X⟧)

private lemma fUnit_three_eq :
    fUnit (ZMod 3) 3 (NeZero.ne 3) = fUnit (ZMod 3) 1 one_ne_zero ^ (3 : ℤ) :=
  (fUnit_zpow_three one_ne_zero).symm

private lemma fUnit_six_eq :
    fUnit (ZMod 3) 6 (NeZero.ne 6) = fUnit (ZMod 3) 2 (NeZero.ne 2) ^ (3 : ℤ) :=
  (fUnit_zpow_three (NeZero.ne 2)).symm

private lemma f12Unit_add (a₁ b₁ a₂ b₂ : ℤ) :
    f12Unit a₁ b₁ * f12Unit a₂ b₂ = f12Unit (a₁ + a₂) (b₁ + b₂) := by
  dsimp only [f12Unit]
  rw [zpow_add, zpow_add]
  ac_rfl

private lemma f12Unit_inv (a b : ℤ) : (f12Unit a b)⁻¹ = f12Unit (-a) (-b) := by
  dsimp only [f12Unit]
  rw [mul_inv_rev, mul_comm, ← zpow_neg, ← zpow_neg]

private lemma f12Unit_pow (a b : ℤ) (n : ℕ) : f12Unit a b ^ n = f12Unit (a * n) (b * n) := by
  dsimp only [f12Unit]
  rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]

private lemma fUnit_one_eq_f12Unit : fUnit (ZMod 3) 1 one_ne_zero = f12Unit 1 0 := by
  simp [f12Unit]

private lemma fUnit_two_eq_f12Unit : fUnit (ZMod 3) 2 (NeZero.ne 2) = f12Unit 0 1 := by
  simp [f12Unit]

private lemma fUnit_three_eq_f12Unit : fUnit (ZMod 3) 3 (NeZero.ne 3) = f12Unit 3 0 := by
  rw [fUnit_three_eq]; simp [f12Unit]

private lemma fUnit_six_eq_f12Unit : fUnit (ZMod 3) 6 (NeZero.ne 6) = f12Unit 0 3 := by
  rw [fUnit_six_eq]; simp [f12Unit]

private lemma f12Unit_congr {a₁ b₁ a₂ b₂ : ℤ} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f12Unit a₁ b₁ = f12Unit a₂ b₂ := by
  subst ha; subst hb; rfl

private lemma f12Pow_mul (a₁ b₁ a₂ b₂ : ℤ) :
    f12Pow a₁ b₁ * f12Pow a₂ b₂ = f12Pow (a₁ + a₂) (b₁ + b₂) := by
  dsimp only [f12Pow]
  rw [← Units.val_mul, f12Unit_add]

private lemma f12Pow_congr {a₁ b₁ a₂ b₂ : ℤ} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f12Pow a₁ b₁ = f12Pow a₂ b₂ := by
  subst ha; subst hb; rfl

private lemma expand_three_f12Pow (a b : ℤ) :
    PowerSeries.expand 3 (NeZero.ne 3) (f12Pow a b) = f12Pow (3 * a) (3 * b) := by
  dsimp only [f12Pow, f12Unit]
  rw [← expandUnits_val, map_mul, map_zpow, map_zpow, expandUnits_fUnit, expandUnits_fUnit]
  refine congrArg Units.val ?_
  have h1 : fUnit (ZMod 3) (3 * 1) (mul_ne_zero (NeZero.ne 3) one_ne_zero) =
      fUnit (ZMod 3) 1 one_ne_zero ^ (3 : ℤ) := fUnit_three_eq
  have h2 : fUnit (ZMod 3) (3 * 2) (mul_ne_zero (NeZero.ne 3) (NeZero.ne 2)) =
      fUnit (ZMod 3) 2 (NeZero.ne 2) ^ (3 : ℤ) := fUnit_six_eq
  rw [h1, h2, ← zpow_mul, ← zpow_mul]

private lemma f12Pow_eq_expand_mul {a b p q c d : ℤ}
    (ha : a = 3 * p + c) (hb : b = 3 * q + d) :
    f12Pow a b = PowerSeries.expand 3 (NeZero.ne 3) (f12Pow p q) * f12Pow c d := by
  subst ha; subst hb
  rw [expand_three_f12Pow, f12Pow_mul]

private lemma f12Pow_f2_div_f1_sq :
    ((fUnit (ZMod 3) 2 (NeZero.ne 2) *
      (fUnit (ZMod 3) 1 one_ne_zero)⁻¹ ^ 2 : ((ZMod 3)⟦X⟧)ˣ) : (ZMod 3)⟦X⟧) =
      f12Pow (-2) 1 := by
  refine congrArg Units.val ?_
  simp only [fUnit_one_eq_f12Unit, fUnit_two_eq_f12Unit, f12Unit_inv, f12Unit_pow, f12Unit_add]
  exact f12Unit_congr (by omega) (by omega)

private lemma f12Pow_f2_sq_div_f1 :
    ((fUnit (ZMod 3) 2 (NeZero.ne 2) ^ 2 *
      (fUnit (ZMod 3) 1 one_ne_zero)⁻¹ : ((ZMod 3)⟦X⟧)ˣ) : (ZMod 3)⟦X⟧) =
      f12Pow (-1) 2 := by
  refine congrArg Units.val ?_
  simp only [fUnit_one_eq_f12Unit, fUnit_two_eq_f12Unit, f12Unit_inv, f12Unit_pow, f12Unit_add]
  exact f12Unit_congr (by omega) (by omega)

private lemma f12Pow_DSeries : DSeries (ZMod 3) = f12Pow 2 (-1) := by
  rw [DSeries_eq_fUnit]
  refine congrArg Units.val ?_
  simp only [fUnit_one_eq_f12Unit, fUnit_two_eq_f12Unit, f12Unit_inv, f12Unit_pow, f12Unit_add]
  exact f12Unit_congr (by omega) (by omega)

private lemma oddColoredPartitionSeries_mod_three_eq (t : ℕ) :
    oddColoredPartitionSeries (ZMod 3) (3 * t + 2) =
      PowerSeries.expand 3 (NeZero.ne 3) (f12Pow (-(t : ℤ)) (t : ℤ)) * f12Pow (-2) 1 := by
  rw [oddColoredPartitionSeries_eq_fUnit (by omega : 1 ≤ 3 * t + 2), expand_three_f12Pow,
    f12Pow_mul]
  refine congrArg Units.val ?_
  rw [show 3 * t + 2 - 1 = 3 * t + 1 by omega]
  simp only [fUnit_one_eq_f12Unit, fUnit_two_eq_f12Unit, f12Unit_inv, f12Unit_pow, f12Unit_add]
  exact f12Unit_congr (by omega) (by omega)

private lemma dissect_three_zero_f12Pow_f2_div_f1_sq (a b : ℤ) :
    PowerSeries.dissect 3 0 (PowerSeries.expand 3 (NeZero.ne 3) (f12Pow a b) * f12Pow (-2) 1) =
      f12Pow (a + 10) (b - 5) := by
  rw [← f12Pow_f2_div_f1_sq, dissect_three_zero_expand_mul_f2_div_f1_sq]
  have hrhs :
      (((fUnit (ZMod 3) 1 one_ne_zero)⁻¹ ^ 2 * fUnit (ZMod 3) 2 (NeZero.ne 2) *
          fUnit (ZMod 3) 3 (NeZero.ne 3) ^ 4 *
          (fUnit (ZMod 3) 6 (NeZero.ne 6))⁻¹ ^ 2 : ((ZMod 3)⟦X⟧)ˣ) : (ZMod 3)⟦X⟧) =
        f12Pow 10 (-5) := by
    refine congrArg Units.val ?_
    simp only [fUnit_one_eq_f12Unit, fUnit_two_eq_f12Unit, fUnit_three_eq_f12Unit,
      fUnit_six_eq_f12Unit, f12Unit_inv, f12Unit_pow, f12Unit_add]
    exact f12Unit_congr (by omega) (by omega)
  rw [hrhs, f12Pow_mul]
  exact f12Pow_congr rfl (by omega)

private lemma dissect_three_one_f12Pow_f2_div_f1_sq (a b : ℤ) :
    PowerSeries.dissect 3 1 (PowerSeries.expand 3 (NeZero.ne 3) (f12Pow a b) * f12Pow (-2) 1) =
      (2 : ZMod 3) • f12Pow (a + 2) (b + 3) := by
  rw [← f12Pow_f2_div_f1_sq, dissect_three_one_expand_mul_f2_div_f1_sq, mul_smul_comm]
  have hrhs :
      (((fUnit (ZMod 3) 1 one_ne_zero)⁻¹ * fUnit (ZMod 3) 3 (NeZero.ne 3) *
        fUnit (ZMod 3) 6 (NeZero.ne 6) : ((ZMod 3)⟦X⟧)ˣ) : (ZMod 3)⟦X⟧) = f12Pow 2 3 := by
    refine congrArg Units.val ?_
    simp only [fUnit_one_eq_f12Unit, fUnit_three_eq_f12Unit, fUnit_six_eq_f12Unit,
      f12Unit_inv, f12Unit_add]
    exact f12Unit_congr (by omega) (by omega)
  rw [hrhs, f12Pow_mul]

private lemma dissect_three_two_f12Pow_f2_div_f1_sq (a b : ℤ) :
    PowerSeries.dissect 3 2 (PowerSeries.expand 3 (NeZero.ne 3) (f12Pow a b) * f12Pow (-2) 1) =
      f12Pow (a - 6) (b + 11) := by
  rw [← f12Pow_f2_div_f1_sq, dissect_three_two_expand_mul_f2_div_f1_sq]
  have hrhs :
      (((fUnit (ZMod 3) 2 (NeZero.ne 2))⁻¹ * (fUnit (ZMod 3) 3 (NeZero.ne 3))⁻¹ ^ 2 *
        fUnit (ZMod 3) 6 (NeZero.ne 6) ^ 4 : ((ZMod 3)⟦X⟧)ˣ) : (ZMod 3)⟦X⟧) =
        f12Pow (-6) 11 := by
    refine congrArg Units.val ?_
    simp only [fUnit_two_eq_f12Unit, fUnit_three_eq_f12Unit, fUnit_six_eq_f12Unit,
      f12Unit_inv, f12Unit_pow, f12Unit_add]
    exact f12Unit_congr (by omega) (by omega)
  rw [hrhs, f12Pow_mul]
  exact f12Pow_congr (by omega) rfl

private lemma dissect_three_zero_f12Pow_f2_sq_div_f1 (a b : ℤ) :
    PowerSeries.dissect 3 0 (PowerSeries.expand 3 (NeZero.ne 3) (f12Pow a b) * f12Pow (-1) 2) =
      f12Pow (a + 5) (b - 2) := by
  rw [← f12Pow_f2_sq_div_f1, dissect_three_zero_expand_mul_f2_sq_div_f1]
  have hrhs :
      (((fUnit (ZMod 3) 1 one_ne_zero)⁻¹ * fUnit (ZMod 3) 2 (NeZero.ne 2) *
          fUnit (ZMod 3) 3 (NeZero.ne 3) ^ 2 *
          (fUnit (ZMod 3) 6 (NeZero.ne 6))⁻¹ : ((ZMod 3)⟦X⟧)ˣ) : (ZMod 3)⟦X⟧) =
        f12Pow 5 (-2) := by
    refine congrArg Units.val ?_
    simp only [fUnit_one_eq_f12Unit, fUnit_two_eq_f12Unit, fUnit_three_eq_f12Unit,
      fUnit_six_eq_f12Unit, f12Unit_inv, f12Unit_pow, f12Unit_add]
    exact f12Unit_congr (by omega) (by omega)
  rw [hrhs, f12Pow_mul]
  exact f12Pow_congr rfl (by omega)

private lemma dissect_three_one_f12Pow_f2_sq_div_f1 (a b : ℤ) :
    PowerSeries.dissect 3 1 (PowerSeries.expand 3 (NeZero.ne 3) (f12Pow a b) * f12Pow (-1) 2) =
      f12Pow (a - 3) (b + 6) := by
  rw [← f12Pow_f2_sq_div_f1, dissect_three_one_expand_mul_f2_sq_div_f1]
  have hrhs :
      (((fUnit (ZMod 3) 3 (NeZero.ne 3))⁻¹ *
        fUnit (ZMod 3) 6 (NeZero.ne 6) ^ 2 : ((ZMod 3)⟦X⟧)ˣ) : (ZMod 3)⟦X⟧) =
        f12Pow (-3) 6 := by
    refine congrArg Units.val ?_
    simp only [fUnit_three_eq_f12Unit, fUnit_six_eq_f12Unit, f12Unit_inv, f12Unit_pow,
      f12Unit_add]
    exact f12Unit_congr (by omega) (by omega)
  rw [hrhs, f12Pow_mul]
  exact f12Pow_congr (by omega) rfl

private lemma dissect_three_two_f12Pow_f2_sq_div_f1 (a b : ℤ) :
    PowerSeries.dissect 3 2 (PowerSeries.expand 3 (NeZero.ne 3) (f12Pow a b) * f12Pow (-1) 2) =
      0 := by
  rw [← f12Pow_f2_sq_div_f1, dissect_three_two_expand_mul_f2_sq_div_f1]

private lemma dissect_three_zero_f12Pow_DSeries (a b : ℤ) :
    PowerSeries.dissect 3 0 (PowerSeries.expand 3 (NeZero.ne 3) (f12Pow a b) * f12Pow 2 (-1)) =
      f12Pow (a + 6) (b - 3) := by
  rw [← f12Pow_DSeries, dissect_three_zero_expand_mul_DSeries]
  have hrhs :
      ((fUnit (ZMod 3) 3 (NeZero.ne 3) ^ 2 *
        (fUnit (ZMod 3) 6 (NeZero.ne 6))⁻¹ : ((ZMod 3)⟦X⟧)ˣ) : (ZMod 3)⟦X⟧) = f12Pow 6 (-3) := by
    refine congrArg Units.val ?_
    simp only [fUnit_three_eq_f12Unit, fUnit_six_eq_f12Unit, f12Unit_inv, f12Unit_pow,
      f12Unit_add]
    exact f12Unit_congr (by omega) (by omega)
  rw [hrhs, f12Pow_mul]
  exact f12Pow_congr rfl (by omega)

private lemma dissect_three_two_f12Pow_DSeries (a b : ℤ) :
    PowerSeries.dissect 3 2 (PowerSeries.expand 3 (NeZero.ne 3) (f12Pow a b) * f12Pow 2 (-1)) =
      0 := by
  rw [← f12Pow_DSeries, dissect_three_two_expand_mul_DSeries]

/-! ### Section 4: `\eqref{3n1_mod3}`, Theorem 4.1, and Theorem 4.2 Dissections -/

/-- Characteristic-$3$ $(3, 1)$-dissection for $a_5$:
$\sum_{n \ge 0} a_5(3n + 1) X^n \equiv 2 f_1 f_2 f_6 \pmod{3}$. -/
theorem dissect_three_one_a5_mod_three :
    PowerSeries.dissect 3 1 (oddColoredPartitionSeries (ZMod 3) 5) =
      (2 : ZMod 3) • ((fUnit (ZMod 3) 1 one_ne_zero * fUnit (ZMod 3) 2 (NeZero.ne 2) *
        fUnit (ZMod 3) 6 (NeZero.ne 6) : ((ZMod 3)⟦X⟧)ˣ) : (ZMod 3)⟦X⟧) := by
  change PowerSeries.dissect 3 1 (oddColoredPartitionSeries (ZMod 3) (3 * 1 + 2)) = _
  rw [oddColoredPartitionSeries_mod_three_eq 1, Nat.cast_one,
    dissect_three_one_f12Pow_f2_div_f1_sq (-1) 1]
  refine congrArg ((2 : ZMod 3) • ·) (congrArg Units.val ?_)
  simp only [fUnit_one_eq_f12Unit, fUnit_two_eq_f12Unit, fUnit_six_eq_f12Unit, f12Unit_add]
  exact f12Unit_congr (by omega) (by omega)

private lemma two_smul_two_smul (f : (ZMod 3)⟦X⟧) :
    (2 : ZMod 3) • ((2 : ZMod 3) • f) = f := by
  rw [smul_smul, show (2 : ZMod 3) * 2 = 1 by decide, one_smul]

private noncomputable def dissectNineTarget (t : ℕ) : (ZMod 3)⟦X⟧ :=
  match t with
  | 0 => PowerSeries.expand 3 (NeZero.ne 3) (f12Pow 4 (-2)) * f12Pow 2 (-1)
  | 1 => (2 : ZMod 3) • (PowerSeries.expand 3 (NeZero.ne 3) (f12Pow 4 (-2)) * f12Pow (-1) 2)
  | 2 => PowerSeries.expand 3 (NeZero.ne 3) (f12Pow 3 (-1)) * f12Pow (-1) 2
  | 3 => (2 : ZMod 3) • (PowerSeries.expand 3 (NeZero.ne 3) (f12Pow 2 0) * f12Pow (-1) 2)
  | 4 => PowerSeries.expand 3 (NeZero.ne 3) (f12Pow 1 1) * f12Pow (-1) 2
  | 5 => (2 : ZMod 3) • (PowerSeries.expand 3 (NeZero.ne 3) (f12Pow 0 2) * f12Pow (-1) 2)
  | 6 => PowerSeries.expand 3 (NeZero.ne 3) (f12Pow (-1) 3) * f12Pow (-1) 2
  | 7 => (2 : ZMod 3) • (PowerSeries.expand 3 (NeZero.ne 3) (f12Pow (-2) 4) * f12Pow (-1) 2)
  | 8 => PowerSeries.expand 3 (NeZero.ne 3) (f12Pow (-3) 5) * f12Pow (-1) 2
  | _ + 9 => 0

private lemma dissect_nine_a_mod_three (t : ℕ) (ht : t ≤ 8) :
    PowerSeries.dissect 9 t (oddColoredPartitionSeries (ZMod 3) (3 * t + 2)) =
      dissectNineTarget t := by
  have hmod : t = 3 * (t / 3) + t % 3 := (Nat.div_add_mod t 3).symm
  rw [show (9 : ℕ) = 3 * 3 by decide]
  nth_rw 1 [hmod]
  rw [dissect_mul_add, oddColoredPartitionSeries_mod_three_eq t]
  have htcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by
    omega
  rcases htcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.zero_mod, Nat.zero_div, Nat.cast_zero, neg_zero, dissectNineTarget]
    rw [dissect_three_zero_f12Pow_f2_div_f1_sq 0 0,
      f12Pow_eq_expand_mul (p := 4) (q := -2) (c := -2) (d := 1) (by omega) (by omega),
      dissect_three_zero_f12Pow_f2_div_f1_sq 4 (-2),
      f12Pow_eq_expand_mul (p := 4) (q := -2) (c := 2) (d := -1) (by omega) (by omega)]
  · simp only [show (1 : ℕ) % 3 = 1 by decide, show (1 : ℕ) / 3 = 0 by decide, Nat.cast_one,
      dissectNineTarget]
    rw [dissect_three_one_f12Pow_f2_div_f1_sq (-1) 1,
      f12Pow_eq_expand_mul (p := 1) (q := 1) (c := -2) (d := 1) (by omega) (by omega),
      PowerSeries.dissect_smul, dissect_three_zero_f12Pow_f2_div_f1_sq 1 1,
      f12Pow_eq_expand_mul (p := 4) (q := -2) (c := -1) (d := 2) (by omega) (by omega)]
  · simp only [show (2 : ℕ) % 3 = 2 by decide, show (2 : ℕ) / 3 = 0 by decide, Nat.cast_ofNat,
      dissectNineTarget]
    rw [dissect_three_two_f12Pow_f2_div_f1_sq (-2) 2,
      f12Pow_eq_expand_mul (p := -2) (q := 4) (c := -2) (d := 1) (by omega) (by omega),
      dissect_three_zero_f12Pow_f2_div_f1_sq (-2) 4,
      f12Pow_eq_expand_mul (p := 3) (q := -1) (c := -1) (d := 2) (by omega) (by omega)]
  · simp only [show (3 : ℕ) % 3 = 0 by decide, show (3 : ℕ) / 3 = 1 by decide, Nat.cast_ofNat,
      dissectNineTarget]
    rw [dissect_three_zero_f12Pow_f2_div_f1_sq (-3) 3,
      f12Pow_eq_expand_mul (p := 3) (q := -1) (c := -2) (d := 1) (by omega) (by omega),
      dissect_three_one_f12Pow_f2_div_f1_sq 3 (-1),
      f12Pow_eq_expand_mul (p := 2) (q := 0) (c := -1) (d := 2) (by omega) (by omega)]
  · simp only [show (4 : ℕ) % 3 = 1 by decide, show (4 : ℕ) / 3 = 1 by decide, Nat.cast_ofNat,
      dissectNineTarget]
    rw [dissect_three_one_f12Pow_f2_div_f1_sq (-4) 4,
      f12Pow_eq_expand_mul (p := 0) (q := 2) (c := -2) (d := 1) (by omega) (by omega),
      PowerSeries.dissect_smul, dissect_three_one_f12Pow_f2_div_f1_sq 0 2, two_smul_two_smul,
      f12Pow_eq_expand_mul (p := 1) (q := 1) (c := -1) (d := 2) (by omega) (by omega)]
  · simp only [show (5 : ℕ) % 3 = 2 by decide, show (5 : ℕ) / 3 = 1 by decide, Nat.cast_ofNat,
      dissectNineTarget]
    rw [dissect_three_two_f12Pow_f2_div_f1_sq (-5) 5,
      f12Pow_eq_expand_mul (p := -3) (q := 5) (c := -2) (d := 1) (by omega) (by omega),
      dissect_three_one_f12Pow_f2_div_f1_sq (-3) 5,
      f12Pow_eq_expand_mul (p := 0) (q := 2) (c := -1) (d := 2) (by omega) (by omega)]
  · simp only [show (6 : ℕ) % 3 = 0 by decide, show (6 : ℕ) / 3 = 2 by decide, Nat.cast_ofNat,
      dissectNineTarget]
    rw [dissect_three_zero_f12Pow_f2_div_f1_sq (-6) 6,
      f12Pow_eq_expand_mul (p := 2) (q := 0) (c := -2) (d := 1) (by omega) (by omega),
      dissect_three_two_f12Pow_f2_div_f1_sq 2 0,
      f12Pow_eq_expand_mul (p := -1) (q := 3) (c := -1) (d := 2) (by omega) (by omega)]
  · simp only [show (7 : ℕ) % 3 = 1 by decide, show (7 : ℕ) / 3 = 2 by decide, Nat.cast_ofNat,
      dissectNineTarget]
    rw [dissect_three_one_f12Pow_f2_div_f1_sq (-7) 7,
      f12Pow_eq_expand_mul (p := -1) (q := 3) (c := -2) (d := 1) (by omega) (by omega),
      PowerSeries.dissect_smul, dissect_three_two_f12Pow_f2_div_f1_sq (-1) 3,
      f12Pow_eq_expand_mul (p := -2) (q := 4) (c := -1) (d := 2) (by omega) (by omega)]
  · simp only [show (8 : ℕ) % 3 = 2 by decide, show (8 : ℕ) / 3 = 2 by decide, Nat.cast_ofNat,
      dissectNineTarget]
    rw [dissect_three_two_f12Pow_f2_div_f1_sq (-8) 8,
      f12Pow_eq_expand_mul (p := -4) (q := 6) (c := -2) (d := 1) (by omega) (by omega),
      dissect_three_two_f12Pow_f2_div_f1_sq (-4) 6,
      f12Pow_eq_expand_mul (p := -3) (q := 5) (c := -1) (d := 2) (by omega) (by omega)]

/-- Generating-function $27$-dissections over `ZMod 3`: for $0 \le t \le 8$, the
$(27, 18 + t)$-dissection of $\sum_{n \ge 0} a_{3t+2}(n) X^n$ vanishes modulo $3$. -/
theorem dissect_27_mod3_divisibility_zero (t : ℕ) (ht : t ≤ 8) :
    PowerSeries.dissect 27 (18 + t) (oddColoredPartitionSeries (ZMod 3) (3 * t + 2)) = 0 := by
  rw [show (27 : ℕ) = 9 * 3 by decide, show 18 + t = 9 * 2 + t by omega,
    dissect_mul_add, dissect_nine_a_mod_three t ht]
  have htcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by
    omega
  rcases htcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dissect_three_two_f12Pow_DSeries 4 (-2)
  · dsimp only [dissectNineTarget]
    rw [PowerSeries.dissect_smul, dissect_three_two_f12Pow_f2_sq_div_f1 4 (-2), smul_zero]
  · exact dissect_three_two_f12Pow_f2_sq_div_f1 3 (-1)
  · dsimp only [dissectNineTarget]
    rw [PowerSeries.dissect_smul, dissect_three_two_f12Pow_f2_sq_div_f1 2 0, smul_zero]
  · exact dissect_three_two_f12Pow_f2_sq_div_f1 1 1
  · dsimp only [dissectNineTarget]
    rw [PowerSeries.dissect_smul, dissect_three_two_f12Pow_f2_sq_div_f1 0 2, smul_zero]
  · exact dissect_three_two_f12Pow_f2_sq_div_f1 (-1) 3
  · dsimp only [dissectNineTarget]
    rw [PowerSeries.dissect_smul, dissect_three_two_f12Pow_f2_sq_div_f1 (-2) 4, smul_zero]
  · exact dissect_three_two_f12Pow_f2_sq_div_f1 (-3) 5

/-- Residue shift $r_t$: $r_t = t$ if $t$ is even, and $r_t = t + 9$ if $t$ is odd. -/
def rShift (t : ℕ) : ℕ :=
  if Even t then t else t + 9

/-- Definitional formula for `rShift`. -/
theorem rShift_def (t : ℕ) : rShift t = if Even t then t else t + 9 := by
  rfl

/-- `rShift t = t` for even `t`. -/
@[simp] theorem rShift_even {t : ℕ} (ht : Even t) : rShift t = t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- `rShift t = t + 9` for odd `t`. -/
@[simp] theorem rShift_odd {t : ℕ} (ht : Odd t) : rShift t = t + 9 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ht)

/-- Residue shift $s_t$: $s_t = 0$ if $t$ is even, and $s_t = 1$ if $t$ is odd. -/
def sShift (t : ℕ) : ℕ :=
  if Even t then 0 else 1

/-- Definitional formula for `sShift`. -/
theorem sShift_def (t : ℕ) : sShift t = if Even t then 0 else 1 := by
  rfl

/-- `sShift t = 0` for even `t`. -/
@[simp] theorem sShift_even {t : ℕ} (ht : Even t) : sShift t = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- `sShift t = 1` for odd `t`. -/
@[simp] theorem sShift_odd {t : ℕ} (ht : Odd t) : sShift t = 1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ht)

private lemma rShift_eq_nine_mul_sShift_add (t : ℕ) : rShift t = 9 * sShift t + t := by
  rcases Nat.even_or_odd t with ht | ht
  · rw [rShift_even ht, sShift_even ht, mul_zero, zero_add]
  · rw [rShift_odd ht, sShift_odd ht]; omega

/-- Internal congruence dissections over `ZMod 3`: for $0 \le t \le 8$, the
$(27, r_t)$-dissection of $\sum_{n \ge 0} a_{3t+2}(n) X^n$ equals its
$(3, s_t)$-dissection modulo $3$. -/
theorem dissect_27_eq_dissect_3_mod_three (t : ℕ) (ht : t ≤ 8) :
    PowerSeries.dissect 27 (rShift t) (oddColoredPartitionSeries (ZMod 3) (3 * t + 2)) =
      PowerSeries.dissect 3 (sShift t) (oddColoredPartitionSeries (ZMod 3) (3 * t + 2)) := by
  rw [show (27 : ℕ) = 9 * 3 by decide, rShift_eq_nine_mul_sShift_add t,
    dissect_mul_add, dissect_nine_a_mod_three t ht]
  have htcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by
    omega
  rcases htcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [dissectNineTarget]
    rw [sShift_even (by decide), dissect_three_zero_f12Pow_DSeries 4 (-2),
      oddColoredPartitionSeries_mod_three_eq 0, Nat.cast_zero, neg_zero,
      dissect_three_zero_f12Pow_f2_div_f1_sq 0 0]
    exact f12Pow_congr (by omega) (by omega)
  · dsimp only [dissectNineTarget]
    rw [sShift_odd (by decide), PowerSeries.dissect_smul,
      dissect_three_one_f12Pow_f2_sq_div_f1 4 (-2),
      oddColoredPartitionSeries_mod_three_eq 1, Nat.cast_one,
      dissect_three_one_f12Pow_f2_div_f1_sq (-1) 1]
    exact congrArg ((2 : ZMod 3) • ·) (f12Pow_congr (by omega) (by omega))
  · dsimp only [dissectNineTarget]
    rw [sShift_even (by decide), dissect_three_zero_f12Pow_f2_sq_div_f1 3 (-1),
      oddColoredPartitionSeries_mod_three_eq 2, Nat.cast_ofNat,
      dissect_three_zero_f12Pow_f2_div_f1_sq (-2) 2]
    exact f12Pow_congr (by omega) (by omega)
  · dsimp only [dissectNineTarget]
    rw [sShift_odd (by decide), PowerSeries.dissect_smul,
      dissect_three_one_f12Pow_f2_sq_div_f1 2 0,
      oddColoredPartitionSeries_mod_three_eq 3, Nat.cast_ofNat,
      dissect_three_one_f12Pow_f2_div_f1_sq (-3) 3]
    exact congrArg ((2 : ZMod 3) • ·) (f12Pow_congr (by omega) (by omega))
  · dsimp only [dissectNineTarget]
    rw [sShift_even (by decide), dissect_three_zero_f12Pow_f2_sq_div_f1 1 1,
      oddColoredPartitionSeries_mod_three_eq 4, Nat.cast_ofNat,
      dissect_three_zero_f12Pow_f2_div_f1_sq (-4) 4]
    exact f12Pow_congr (by omega) (by omega)
  · dsimp only [dissectNineTarget]
    rw [sShift_odd (by decide), PowerSeries.dissect_smul,
      dissect_three_one_f12Pow_f2_sq_div_f1 0 2,
      oddColoredPartitionSeries_mod_three_eq 5, Nat.cast_ofNat,
      dissect_three_one_f12Pow_f2_div_f1_sq (-5) 5]
    exact congrArg ((2 : ZMod 3) • ·) (f12Pow_congr (by omega) (by omega))
  · dsimp only [dissectNineTarget]
    rw [sShift_even (by decide), dissect_three_zero_f12Pow_f2_sq_div_f1 (-1) 3,
      oddColoredPartitionSeries_mod_three_eq 6, Nat.cast_ofNat,
      dissect_three_zero_f12Pow_f2_div_f1_sq (-6) 6]
    exact f12Pow_congr (by omega) (by omega)
  · dsimp only [dissectNineTarget]
    rw [sShift_odd (by decide), PowerSeries.dissect_smul,
      dissect_three_one_f12Pow_f2_sq_div_f1 (-2) 4,
      oddColoredPartitionSeries_mod_three_eq 7, Nat.cast_ofNat,
      dissect_three_one_f12Pow_f2_div_f1_sq (-7) 7]
    exact congrArg ((2 : ZMod 3) • ·) (f12Pow_congr (by omega) (by omega))
  · dsimp only [dissectNineTarget]
    rw [sShift_even (by decide), dissect_three_zero_f12Pow_f2_sq_div_f1 (-3) 5,
      oddColoredPartitionSeries_mod_three_eq 8, Nat.cast_ofNat,
      dissect_three_zero_f12Pow_f2_div_f1_sq (-8) 8]
    exact f12Pow_congr (by omega) (by omega)

end Papers.arxiv_2510_01572
