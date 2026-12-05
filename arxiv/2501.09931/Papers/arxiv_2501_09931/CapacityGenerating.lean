module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck, "Further Results for the
   Capacity Statistic Distribution on Compositions of 1's and 2's", arXiv:2501.09931 (v1),
   https://arxiv.org/abs/2501.09931. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2501_09931.CapacityRecurrences

/-!
# Bivariate and Column Generating Functions for Capacity on $\mathcal{B}_n$

Rational generating functions for the bivariate capacity distribution $F(x, y)$ and column
generating functions $\sum_{n \ge k} w(n, k) x^n$, together with the explicit formula
$w(n, 0) = 1 + \lfloor n^2 / 4 \rfloor$, following Mark Shattuck, *Further Results for the
Capacity Statistic Distribution on Compositions of 1's and 2's* (`arXiv:2501.09931v1`), formalized
under standard Lean axioms.

## Main declarations

* `capBivGenSeries_mul_denom`, `capBivGenSeries_eq`, `map_eval_one_capBivGenSeries`: rational
  denominator relation and closed form for the bivariate capacity generating series $F(x, y)$, and
  its specialization $F(x, 1) = (1 - x - x^2)^{-1}$.
* `capColGenSeries`, `capColGenSeries_def`, `coeff_capColGenSeries`: column generating series
  $\sum_{n \ge 0} w(n, k) x^n$ of the capacity numbers $w(n, k)$.
* `capColGenSeries_zero`, `w_zero_right`, `capColGenSeries_eq`: rational generating functions for
  $w(n, 0)$ and $w(n, k)$ (`1 ≤ k`), and the explicit formula
  $w(n, 0) = 1 + \lfloor n^2 / 4 \rfloor$.

## Source correspondence

* Section 2.2 (`main.tex`, lines 175–198, 279): `capColGenSeries`, `capColGenSeries_eq`,
  `capColGenSeries_zero`, `capBivGenSeries_mul_denom`, `capBivGenSeries_eq`,
  `map_eval_one_capBivGenSeries`, `w_zero_right`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09931

/-! ### Bivariate and column generating functions and $w(n, 0)$ -/

/-- Rational denominator relation for the bivariate capacity generating series $F(x, y)$:
$F(x, y) (1 - x)^2 (1 - x y - x^2) = 1 - (1 + y) x + y x^2 + (1 - y) x^3$. -/
theorem capBivGenSeries_mul_denom (R : Type*) [CommRing R] :
    capBivGenSeries R *
        ((1 - PowerSeries.X) ^ 2 *
          (1 - PowerSeries.C Polynomial.X * PowerSeries.X - PowerSeries.X ^ 2)) =
      1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X +
        PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 +
        PowerSeries.C (1 - Polynomial.X) * PowerSeries.X ^ 3 := by
  have hexp :
      ((1 - (PowerSeries.X : PowerSeries (Polynomial R))) ^ 2 *
          (1 - PowerSeries.C Polynomial.X * PowerSeries.X - PowerSeries.X ^ 2)) =
        1 - PowerSeries.C (2 + Polynomial.X) * PowerSeries.X +
          PowerSeries.C (2 * Polynomial.X) * PowerSeries.X ^ 2 +
          PowerSeries.C (2 - Polynomial.X) * PowerSeries.X ^ 3 - PowerSeries.X ^ 4 := by
    let p : PowerSeries (Polynomial R) := PowerSeries.C Polynomial.X
    have hp2 : PowerSeries.C (2 + Polynomial.X) = 2 + p := by rw [map_add, map_ofNat]
    have hp2m : PowerSeries.C (2 * Polynomial.X) = 2 * p := by rw [map_mul, map_ofNat]
    have hp2s : PowerSeries.C (2 - Polynomial.X) = 2 - p := by rw [map_sub, map_ofNat]
    rw [hp2, hp2m, hp2s]; ring
  rw [hexp]
  apply PowerSeries.ext; intro n
  have hmul_Xk : ∀ (c : Polynomial R) (k : ℕ),
      PowerSeries.coeff n (capBivGenSeries R * (PowerSeries.C c * PowerSeries.X ^ k)) =
        if k ≤ n then c * capDistPoly R (n - k) else 0 := by
    intro c k
    rw [← mul_assoc, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_C,
      coeff_capBivGenSeries, mul_comm c]
  have hmul_X1 : ∀ (c : Polynomial R),
      PowerSeries.coeff n (capBivGenSeries R * (PowerSeries.C c * PowerSeries.X)) =
        if 1 ≤ n then c * capDistPoly R (n - 1) else 0 := fun c ↦ by simpa using hmul_Xk c 1
  have hC_Xk : ∀ (c : Polynomial R) (k : ℕ),
      PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ k) =
        if n = k then c else 0 := fun c k ↦ PowerSeries.coeff_C_mul_X_pow c k n
  have hC_X1 : ∀ (c : Polynomial R),
      PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X) =
        if n = 1 then c else 0 := fun c ↦ by simpa using hC_Xk c 1
  rw [mul_sub, mul_add, mul_add, mul_sub, mul_one]
  simp only [map_sub (PowerSeries.coeff n), map_add (PowerSeries.coeff n), hmul_X1, hmul_Xk,
    hC_X1, hC_Xk, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one, coeff_capBivGenSeries]
  rcases n with _ | _ | _ | _ | m
  · simp [capDistPoly_zero]
  · simp [capDistPoly_zero, capDistPoly_one]; ring
  · simp [capDistPoly_one, capDistPoly_two]; ring
  · simp [capDistPoly_zero, capDistPoly_one, capDistPoly_two, capDistPoly_three]; ring
  · have hrec := capDistPoly_rec_four R (n := m + 4) (by omega)
    rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega] at hrec
    have hm1 : 1 ≤ m + 4 := by omega
    have hm2 : 2 ≤ m + 4 := by omega
    have hm3 : 3 ≤ m + 4 := by omega
    have hm4 : 4 ≤ m + 4 := by omega
    have hne0 : m + 4 ≠ 0 := by omega
    have hne1 : m + 4 ≠ 1 := by omega
    have hne2 : m + 4 ≠ 2 := by omega
    have hne3 : m + 4 ≠ 3 := by omega
    simp only [show m + 1 + 1 + 1 + 1 = m + 4 from rfl, hm1, hm2, hm3, hm4, ↓reduceIte,
      hne0, hne1, hne2, hne3, add_zero, sub_zero,
      show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
    linear_combination hrec

/-- Rational formula for the bivariate capacity generating series $F(x, y)$ over any commutative
ring `R`. -/
theorem capBivGenSeries_eq (R : Type*) [CommRing R] :
    capBivGenSeries R =
      (1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X +
          PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 +
          PowerSeries.C (1 - Polynomial.X) * PowerSeries.X ^ 3) *
        PowerSeries.invOfUnit
          ((1 - PowerSeries.X) ^ 2 *
            (1 - PowerSeries.C Polynomial.X * PowerSeries.X - PowerSeries.X ^ 2)) 1 := by
  let D : PowerSeries (Polynomial R) :=
    (1 - PowerSeries.X) ^ 2 *
      (1 - PowerSeries.C Polynomial.X * PowerSeries.X - PowerSeries.X ^ 2)
  have hD0 : PowerSeries.constantCoeff D = (1 : (Polynomial R)ˣ) := by simp [D]
  calc
    capBivGenSeries R = capBivGenSeries R * (D * PowerSeries.invOfUnit D 1) := by
      rw [PowerSeries.mul_invOfUnit D 1 hD0, mul_one]
    _ = (capBivGenSeries R * D) * PowerSeries.invOfUnit D 1 := by rw [← mul_assoc]
    _ = _ := by rw [capBivGenSeries_mul_denom R]

/-- Specializing $F(x, y)$ at $y = 1$ yields the Fibonacci generating series
$(1 - x - x^2)^{-1}$. -/
theorem map_eval_one_capBivGenSeries (R : Type*) [CommRing R] :
    PowerSeries.map (Polynomial.evalRingHom (1 : R)) (capBivGenSeries R) =
      PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X ^ 2) 1 := by
  let D₁ : PowerSeries R := 1 - PowerSeries.X - PowerSeries.X ^ 2
  have hD₁ : PowerSeries.constantCoeff D₁ = (1 : Rˣ) := by simp [D₁]
  have hmul : PowerSeries.map (Polynomial.evalRingHom (1 : R)) (capBivGenSeries R) * D₁ = 1 := by
    let U : PowerSeries R := (1 - PowerSeries.X) ^ 2
    have hU : PowerSeries.constantCoeff U = (1 : Rˣ) := by simp [U]
    have hm := congrArg (PowerSeries.map (Polynomial.evalRingHom (1 : R)))
      (capBivGenSeries_mul_denom R)
    simp only [map_mul, map_add, map_sub, map_pow, map_one, PowerSeries.map_X,
      PowerSeries.map_C] at hm
    have hUD : PowerSeries.map (Polynomial.evalRingHom (1 : R)) (capBivGenSeries R) * (U * D₁) =
        U := by
      convert hm using 2
      · simp [U, D₁]
      · simp [U]; ring
    calc
      PowerSeries.map (Polynomial.evalRingHom (1 : R)) (capBivGenSeries R) * D₁
        = PowerSeries.map (Polynomial.evalRingHom (1 : R)) (capBivGenSeries R) * D₁ *
            (U * PowerSeries.invOfUnit U 1) := by
          rw [PowerSeries.mul_invOfUnit U 1 hU, mul_one]
      _ = (PowerSeries.map (Polynomial.evalRingHom (1 : R)) (capBivGenSeries R) *
            (U * D₁)) * PowerSeries.invOfUnit U 1 := by ring
      _ = U * PowerSeries.invOfUnit U 1 := by rw [hUD]
      _ = 1 := PowerSeries.mul_invOfUnit U 1 hU
  calc
    PowerSeries.map (Polynomial.evalRingHom (1 : R)) (capBivGenSeries R)
      = PowerSeries.map (Polynomial.evalRingHom (1 : R)) (capBivGenSeries R) *
          (D₁ * PowerSeries.invOfUnit D₁ 1) := by
        rw [PowerSeries.mul_invOfUnit D₁ 1 hD₁, mul_one]
    _ = (PowerSeries.map (Polynomial.evalRingHom (1 : R)) (capBivGenSeries R) * D₁) *
          PowerSeries.invOfUnit D₁ 1 := by rw [← mul_assoc]
    _ = PowerSeries.invOfUnit D₁ 1 := by rw [hmul, one_mul]

/-- Column generating series $\sum_{n \ge 0} w(n, k) x^n = \sum_{n \ge k} w(n, k) x^n$ of the
capacity numbers $w(n, k)$ over a commutative semiring `R`. -/
def capColGenSeries (R : Type*) [CommSemiring R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (w n k : R)

/-- Unfolding equation for `capColGenSeries`. -/
theorem capColGenSeries_def (R : Type*) [CommSemiring R] (k : ℕ) :
    capColGenSeries R k = PowerSeries.mk fun n ↦ (w n k : R) := by rfl

/-- Extracting `[x^n]` of `capColGenSeries R k` yields `(w n k : R)`. -/
@[simp, grind =] theorem coeff_capColGenSeries (R : Type*) [CommSemiring R] (k n : ℕ) :
    PowerSeries.coeff n (capColGenSeries R k) = (w n k : R) := by
  rw [capColGenSeries_def, PowerSeries.coeff_mk]

/-- Rational generating function for zero-capacity `{1, 2}`-compositions:
$\sum_{n \ge 0} w(n, 0) x^n = \frac{1 - x + x^3}{(1 - x)^2 (1 - x^2)}$. -/
theorem capColGenSeries_zero (R : Type*) [CommRing R] :
    capColGenSeries R 0 =
      (1 - PowerSeries.X + PowerSeries.X ^ 3) *
        PowerSeries.invOfUnit ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)) 1 := by
  let φ : Polynomial R →+* R := Polynomial.evalRingHom 0
  have hmap : PowerSeries.map φ (capBivGenSeries R) = capColGenSeries R 0 := by
    apply PowerSeries.ext; intro n
    simp only [PowerSeries.coeff_map, coeff_capBivGenSeries, coeff_capColGenSeries, φ,
      Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero, coeff_capDistPoly]
  let D₀ : PowerSeries R := (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)
  have hD₀ : PowerSeries.constantCoeff D₀ = (1 : Rˣ) := by simp [D₀]
  have hmul : capColGenSeries R 0 * D₀ = 1 - PowerSeries.X + PowerSeries.X ^ 3 := by
    have hm := congrArg (PowerSeries.map φ) (capBivGenSeries_mul_denom R)
    rw [map_mul, hmap] at hm
    simpa [D₀, φ] using hm
  calc
    capColGenSeries R 0 = capColGenSeries R 0 * (D₀ * PowerSeries.invOfUnit D₀ 1) := by
      rw [PowerSeries.mul_invOfUnit D₀ 1 hD₀, mul_one]
    _ = (capColGenSeries R 0 * D₀) * PowerSeries.invOfUnit D₀ 1 := by rw [← mul_assoc]
    _ = _ := by rw [hmul]

/-- Explicit count of zero-capacity `{1, 2}`-compositions:
$w(n, 0) = 1 + \lfloor n^2 / 4 \rfloor$ for all `n : ℕ`. -/
theorem w_zero_right (n : ℕ) : w n 0 = 1 + n ^ 2 / 4 := by
  have hrec : ∀ m, (w (m + 4) 0 : ℤ) - 2 * w (m + 3) 0 + 2 * w (m + 1) 0 - w m 0 = 0 := by
    intro m
    have hc := congrArg (fun p ↦ p.coeff 0) (capDistPoly_rec_four ℤ (n := m + 4) (by omega))
    have hexp :
        (2 + Polynomial.X) * capDistPoly ℤ (m + 4 - 1) -
          2 * Polynomial.X * capDistPoly ℤ (m + 4 - 2) -
          (2 - Polynomial.X) * capDistPoly ℤ (m + 4 - 3) + capDistPoly ℤ (m + 4 - 4) =
        2 * capDistPoly ℤ (m + 3) - 2 * capDistPoly ℤ (m + 1) + capDistPoly ℤ m +
          Polynomial.X * (capDistPoly ℤ (m + 3) - 2 * capDistPoly ℤ (m + 2) +
            capDistPoly ℤ (m + 1)) := by
      rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
        show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]; ring
    rw [hexp] at hc
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_X_mul_zero, coeff_capDistPoly] at hc
    linarith
  have hw0 : w 0 0 = 1 := by
    have h := congrArg (fun p : Polynomial ℕ ↦ p.coeff 0) (capDistPoly_zero ℕ)
    rw [coeff_capDistPoly] at h; simpa using h
  have hw1 : w 1 0 = 1 := by
    have h := congrArg (fun p : Polynomial ℕ ↦ p.coeff 0) (capDistPoly_one ℕ)
    rw [coeff_capDistPoly] at h; simpa using h
  have hw2 : w 2 0 = 2 := by
    have h := congrArg (fun p : Polynomial ℕ ↦ p.coeff 0) (capDistPoly_two ℕ)
    rw [coeff_capDistPoly] at h; simpa using h
  have hw3 : w 3 0 = 3 := by
    have h := congrArg (fun p : Polynomial ℕ ↦ p.coeff 0) (capDistPoly_three ℕ)
    rw [coeff_capDistPoly] at h; simpa using h
  suffices hstrong : ∀ N, ∀ m ≤ N, w m 0 = 1 + m ^ 2 / 4 from hstrong n n le_rfl
  intro N
  induction N with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by omega
    rw [hw0]; decide
  | succ N ih =>
    intro m hm
    rcases le_or_gt m N with hle | hgt
    · exact ih m hle
    · obtain rfl : m = N + 1 := by omega
      rcases N with _ | _ | _ | m'
      · rw [hw1]; decide
      · rw [hw2]; decide
      · rw [hw3]; decide
      · have hr := hrec m'
        have ih0 := ih m' (by omega)
        have ih1 := ih (m' + 1) (by omega)
        have ih3 := ih (m' + 3) (by omega)
        have hstep : w (m' + 4) 0 = 2 * w (m' + 3) 0 + w m' 0 - 2 * w (m' + 1) 0 := by omega
        have hsq : ∀ t : ℕ, (t + 2) ^ 2 / 4 = t ^ 2 / 4 + t + 1 := fun t ↦ by
          rw [show (t + 2) ^ 2 = t ^ 2 + 4 * (t + 1) by ring]; omega
        rw [show m' + 3 + 1 = m' + 4 from rfl, hstep, ih3, ih0, ih1,
          show m' + 4 = (m' + 2) + 2 by omega, hsq (m' + 2), hsq m',
          show m' + 3 = (m' + 1) + 2 by omega, hsq (m' + 1)]
        omega

private lemma capColGenSeries_rec_step (R : Type*) [CommRing R] (j : ℕ) :
    capColGenSeries R (j + 1) * ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)) -
      capColGenSeries R j * (PowerSeries.X * (1 - PowerSeries.X) ^ 2) =
    if j = 0 then -PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 3 else 0 := by
  apply PowerSeries.ext; intro n
  have hrec : ∀ m, 4 ≤ m →
      (w m (j + 1) : R) - 2 * w (m - 1) (j + 1) + 2 * w (m - 3) (j + 1) - w (m - 4) (j + 1) -
        (w (m - 1) j - 2 * w (m - 2) j + w (m - 3) j) = 0 := by
    intro m hm4
    have hc := congrArg (fun p ↦ p.coeff (j + 1)) (capDistPoly_rec_four R hm4)
    have hexp :
        (2 + Polynomial.X) * capDistPoly R (m - 1) -
          2 * Polynomial.X * capDistPoly R (m - 2) -
          (2 - Polynomial.X) * capDistPoly R (m - 3) + capDistPoly R (m - 4) =
        (2 * capDistPoly R (m - 1) - 2 * capDistPoly R (m - 3) + capDistPoly R (m - 4)) +
          Polynomial.X * (capDistPoly R (m - 1) - 2 * capDistPoly R (m - 2) +
            capDistPoly R (m - 3)) := by ring
    rw [hexp] at hc
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
      Polynomial.coeff_ofNat_mul, coeff_capDistPoly] at hc
    linear_combination hc
  have hexp1 : ((1 - (PowerSeries.X : PowerSeries R)) ^ 2 * (1 - PowerSeries.X ^ 2)) =
      1 - PowerSeries.C 2 * PowerSeries.X ^ 1 + PowerSeries.C 2 * PowerSeries.X ^ 3 -
        PowerSeries.X ^ 4 := by
    simp only [map_ofNat, pow_one]; ring
  have hexp2 : (PowerSeries.X : PowerSeries R) * (1 - PowerSeries.X) ^ 2 =
      PowerSeries.X ^ 1 - PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
    simp only [map_ofNat, pow_one]; ring
  rw [hexp1, hexp2]
  have hmul_c : ∀ (i : ℕ) (c : R) (m : ℕ),
      PowerSeries.coeff n (capColGenSeries R i * (PowerSeries.C c * PowerSeries.X ^ m)) =
        if m ≤ n then c * (w (n - m) i : R) else 0 := by
    intro i c m
    rw [← mul_assoc, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_C,
      coeff_capColGenSeries, mul_comm c]
  rw [mul_sub, mul_add, mul_sub, mul_one, mul_add, mul_sub]
  simp only [map_sub (PowerSeries.coeff n), map_add (PowerSeries.coeff n), hmul_c,
    PowerSeries.coeff_mul_X_pow', coeff_capColGenSeries]
  rcases n with _ | _ | _ | _ | m
  · have hw0 : w 0 (j + 1) = 0 := w_eq_zero_of_gt (by omega)
    by_cases hj0 : j = 0
    · subst hj0; simp [hw0]
    · simp [hj0, hw0]
  · have hw1 : w 1 (j + 1) = 0 := w_eq_zero_of_pos_of_lt (by omega) (by omega)
    have hw0 : w 0 (j + 1) = 0 := w_eq_zero_of_gt (by omega)
    by_cases hj0 : j = 0
    · subst hj0; simp [hw1, hw0, w_zero_right 0, PowerSeries.coeff_X]
    · simp [hj0, hw1, hw0, w_eq_zero_of_gt (show 0 < j by omega)]
  · have hw2 : w 2 (j + 1) = 0 := w_eq_zero_of_pos_of_lt (by omega) (by omega)
    have hw1 : w 1 (j + 1) = 0 := w_eq_zero_of_pos_of_lt (by omega) (by omega)
    by_cases hj0 : j = 0
    · subst hj0; simp [hw2, hw1, w_zero_right 1, w_zero_right 0, PowerSeries.coeff_X]; ring
    · have hw1j : w 1 j = 0 := w_eq_zero_of_pos_of_lt (by omega) (by omega)
      have hw0j : w 0 j = 0 := w_eq_zero_of_gt (by omega)
      simp [hj0, hw2, hw1, hw1j, hw0j]
  · have hw3 : w 3 (j + 1) = 0 := w_eq_zero_of_pos_of_lt (by omega) (by omega)
    have hw2 : w 2 (j + 1) = 0 := w_eq_zero_of_pos_of_lt (by omega) (by omega)
    have hw0 : w 0 (j + 1) = 0 := w_eq_zero_of_gt (by omega)
    by_cases hj0 : j = 0
    · subst hj0
      simp [hw3, hw2, hw0, w_zero_right 2, w_zero_right 1, w_zero_right 0, PowerSeries.coeff_X]
    · have hw2j : w 2 j = 0 := w_eq_zero_of_pos_of_lt (by omega) (by omega)
      have hw1j : w 1 j = 0 := w_eq_zero_of_pos_of_lt (by omega) (by omega)
      have hw0j : w 0 j = 0 := w_eq_zero_of_gt (by omega)
      simp [hj0, hw3, hw2, hw0, hw2j, hw1j, hw0j]
  · have hr := hrec (m + 4) (by omega)
    rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega] at hr
    have hm1 : 1 ≤ m + 4 := by omega
    have hm2 : 2 ≤ m + 4 := by omega
    have hm3 : 3 ≤ m + 4 := by omega
    have hm4 : 4 ≤ m + 4 := by omega
    have hne2 : m + 4 ≠ 2 := by omega
    have hne3 : m + 4 ≠ 3 := by omega
    have hrhs : PowerSeries.coeff (m + 4)
        (if j = 0 then (-PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 3 : PowerSeries R)
         else 0) = 0 := by
      have hne1 : m + 4 ≠ 1 := by omega
      by_cases hj0 : j = 0 <;> simp [hj0, PowerSeries.coeff_X_pow, PowerSeries.coeff_X,
        hne1, hne2, hne3]
    simp only [show m + 1 + 1 + 1 + 1 = m + 4 from rfl, hm1, hm2, hm3, hm4, ↓reduceIte,
      show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, hrhs]
    linear_combination hr

/-- Column generating function for positive capacity `1 ≤ k`:
$\sum_{n \ge k} w(n, k) x^n = \frac{x^{k+4}}{(1 - x)^2 (1 - x^2)^{k+1}}$. -/
theorem capColGenSeries_eq (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    capColGenSeries R k =
      PowerSeries.X ^ (k + 4) *
        PowerSeries.invOfUnit ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) ^ (k + 1)) 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hprod : ∀ d : ℕ,
      capColGenSeries R (d + 1) *
          ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) ^ (d + 2)) =
        PowerSeries.X ^ (d + 5) := by
    intro d
    induction d with
    | zero =>
      have h0 : capColGenSeries R 0 * ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)) =
          1 - PowerSeries.X + PowerSeries.X ^ 3 := by
        let D₀ : PowerSeries R := (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)
        have hD₀ : PowerSeries.constantCoeff D₀ = (1 : Rˣ) := by simp [D₀]
        rw [capColGenSeries_zero R, mul_assoc, PowerSeries.invOfUnit_mul D₀ 1 hD₀, mul_one]
      have hstep := capColGenSeries_rec_step R 0
      simp only [↓reduceIte] at hstep
      have h1 := eq_add_of_sub_eq hstep
      calc
        capColGenSeries R 1 * ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) ^ 2)
          = (capColGenSeries R 1 * ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2))) *
              (1 - PowerSeries.X ^ 2) := by ring
        _ = (-PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 3 +
              capColGenSeries R 0 * (PowerSeries.X * (1 - PowerSeries.X) ^ 2)) *
              (1 - PowerSeries.X ^ 2) := by rw [h1]
        _ = (-PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 2) +
              PowerSeries.X * (capColGenSeries R 0 *
                ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2))) := by ring
        _ = (-PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 2) +
              PowerSeries.X * (1 - PowerSeries.X + PowerSeries.X ^ 3) := by rw [h0]
        _ = PowerSeries.X ^ 5 := by ring
    | succ d ih =>
      have hstep := capColGenSeries_rec_step R (d + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hstep
      have h1 := sub_eq_zero.mp hstep
      calc
        capColGenSeries R (d + 2) * ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) ^ (d + 3))
          = (capColGenSeries R (d + 1 + 1) *
              ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2))) *
              (1 - PowerSeries.X ^ 2) ^ (d + 2) := by ring
        _ = (capColGenSeries R (d + 1) * (PowerSeries.X * (1 - PowerSeries.X) ^ 2)) *
              (1 - PowerSeries.X ^ 2) ^ (d + 2) := by rw [h1]
        _ = PowerSeries.X * (capColGenSeries R (d + 1) *
              ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) ^ (d + 2))) := by ring
        _ = PowerSeries.X * PowerSeries.X ^ (d + 5) := by rw [ih]
        _ = PowerSeries.X ^ (d + 1 + 5) := by ring
  let Dk : PowerSeries R := (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) ^ (m + 1 + 1)
  have hDk : PowerSeries.constantCoeff Dk = (1 : Rˣ) := by simp [Dk]
  calc
    capColGenSeries R (m + 1)
      = capColGenSeries R (m + 1) * (Dk * PowerSeries.invOfUnit Dk 1) := by
        rw [PowerSeries.mul_invOfUnit Dk 1 hDk, mul_one]
    _ = (capColGenSeries R (m + 1) * Dk) * PowerSeries.invOfUnit Dk 1 := by rw [← mul_assoc]
    _ = PowerSeries.X ^ (m + 1 + 4) * PowerSeries.invOfUnit Dk 1 := by
        rw [show m + 1 + 4 = m + 5 from rfl, ← hprod m]

end Papers.arxiv_2501_09931
