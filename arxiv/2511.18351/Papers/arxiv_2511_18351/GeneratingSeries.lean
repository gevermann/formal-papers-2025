module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Voalaza Mahavily Romuald Aubert, Benjamin
   Randrianirina, "Explicit Formulas and Combinatorial Interpretation of Triangular Arrays",
   arXiv:2511.18351, https://arxiv.org/abs/2511.18351. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18351.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Tactic.Ring

/-!
# Generating Series and Differential Equations for Triangular Arrays

Formalization of the generating-series results in Section 2 and Section 4.1 of Aubert and
Randrianirina, *Explicit Formulas and Combinatorial Interpretation of Triangular Arrays*
(`arXiv:2511.18351`).

## Main declarations

- **Row and column generating series API**: `coeff_rowGenPoly`, `coeff_rowGenPoly_of_init`,
  `rowGenPoly_zero_eq_C`, `rowGenPoly_zero`, `coeff_colGenSeries_of_lt`,
  `colGenSeries_zero_constantCoeff`, `colGenSeries_succ_constantCoeff`, and formal inverse lemmas
  for `invOneSubCmulX`.
- **Section 2 ODEs**: `rowGenPoly_succ_ode`, `colGenSeries_succ_ode`, `colGenSeries_zero_ode`.
- **Product formulas and `r`-Whitney specializations**: `rowGenPoly_eq_prod_of_a1_b1_zero`,
  `colGenSeries_eq_of_a2_b2_zero`, `colGenSeries_mul_prod_eq_of_a2_b2_zero`,
  `rowGenPoly_rWhitneyFirst`, `colGenSeries_rWhitneySecond`, `colGenSeries_rWhitneySecond_mul_prod`.
- **Section 4.1 (`b = 1`) specialization**: `rowGenPoly_b_one_ode`, `colGenSeries_b_one_ode`,
  `colGenSeries_b_one_zero_ode`.

## Source correspondence

Source file:
`Explicit_Formulas_for_Triangular_Arrays_via_Weighted_Paths.tex`
(compiled lines 619--671 and 848--864):

- Section 2 definitions and theorem (lines 619--629): `rowGenPoly`, `colGenSeries`,
  `rowGenPoly_succ_ode`, `colGenSeries_succ_ode`, `colGenSeries_zero_ode`.
- Section 2 corollary and examples (lines 649--671): `rowGenPoly_eq_prod_of_a1_b1_zero`,
  `colGenSeries_eq_of_a2_b2_zero`, `rowGenPoly_rWhitneyFirst`, `colGenSeries_rWhitneySecond`.
- Section 4.1 unit-step specialization (lines 848--864): `rowGenPoly_b_one_ode`,
  `colGenSeries_b_one_ode`, `colGenSeries_b_one_zero_ode`.
-/

public section

namespace Papers.arxiv_2511_18351

open Finset Polynomial
open scoped PowerSeries

/-! ### 1. Row and Column Generating Series -/

section GeneratingSeriesAPI

@[simp, grind =]
theorem coeff_rowGenPoly {R : Type*} [Semiring R] (T : ℕ → ℕ → R) (n k : ℕ) :
    (rowGenPoly T n).coeff k = if k ≤ n then T n k else 0 := by
  rw [rowGenPoly_def, Polynomial.finsetSum_coeff]
  have hsum :
      (∑ i ∈ Finset.range (n + 1), (C (T n i) * X ^ i).coeff k) =
        ∑ i ∈ Finset.range (n + 1), if i = k then T n i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    simp [eq_comm]
  rw [hsum, Finset.sum_ite_eq']
  simp

theorem coeff_rowGenPoly_of_init {R : Type*} [Semiring R] {T : ℕ → ℕ → R}
    (hT : IsTriangularInit T) (n k : ℕ) : (rowGenPoly T n).coeff k = T n k := by
  rw [coeff_rowGenPoly]
  split_ifs with h
  · rfl
  · exact (hT.2 n k (Nat.lt_of_not_ge h)).symm

@[simp, grind =]
theorem rowGenPoly_zero_eq_C {R : Type*} [Semiring R] (T : ℕ → ℕ → R) :
    rowGenPoly T 0 = C (T 0 0) := by
  simp [rowGenPoly_def]

/-- Initial row polynomial `rowGenPoly T 0 = 1` when `T 0 0 = 1`. -/
theorem rowGenPoly_zero {R : Type*} [Semiring R] {T : ℕ → ℕ → R} (hT : T 0 0 = 1) :
    rowGenPoly T 0 = 1 := by
  rw [rowGenPoly_zero_eq_C, hT, map_one]

/-- Vanishing of subdiagonal coefficients of `colGenSeries T k` under `IsTriangularInit T`. -/
theorem coeff_colGenSeries_of_lt {R : Type*} [Semiring R] {T : ℕ → ℕ → R}
    (hT : IsTriangularInit T) {n k : ℕ} (hnk : n < k) :
    PowerSeries.coeff n (colGenSeries T k) = 0 := by
  rw [coeff_colGenSeries, hT.2 n k hnk]

/-- Constant term of the zeroth column series is `1` when `T 0 0 = 1`. -/
theorem colGenSeries_zero_constantCoeff {R : Type*} [Semiring R] {T : ℕ → ℕ → R}
    (hT : T 0 0 = 1) : PowerSeries.constantCoeff (colGenSeries T 0) = 1 := by
  rw [constantCoeff_colGenSeries, hT]

theorem colGenSeries_succ_constantCoeff {R : Type*} [Semiring R] {T : ℕ → ℕ → R}
    (hT : IsTriangularInit T) (k : ℕ) :
    PowerSeries.constantCoeff (colGenSeries T (k + 1)) = 0 := by
  rw [constantCoeff_colGenSeries, hT.zero_succ]

@[simp]
theorem constantCoeff_invOneSubCmulX {R : Type*} [CommRing R] (c : R) :
    PowerSeries.constantCoeff (invOneSubCmulX c) = 1 := by
  rw [invOneSubCmulX_def, PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one]

@[simp]
theorem one_sub_C_mul_X_mul_invOneSubCmulX {R : Type*} [CommRing R] (c : R) :
    (1 - PowerSeries.C c * PowerSeries.X) * invOneSubCmulX c = 1 := by
  refine PowerSeries.mul_invOfUnit (1 - PowerSeries.C c * PowerSeries.X) 1 ?_
  simp

@[simp]
theorem invOneSubCmulX_mul_one_sub_C_mul_X {R : Type*} [CommRing R] (c : R) :
    invOneSubCmulX c * (1 - PowerSeries.C c * PowerSeries.X) = 1 := by
  rw [mul_comm, one_sub_C_mul_X_mul_invOneSubCmulX]

@[simp, grind =]
theorem coeff_invOneSubCmulX {R : Type*} [CommRing R] (c : R) (n : ℕ) :
    PowerSeries.coeff n (invOneSubCmulX c) = c ^ n := by
  induction n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_invOneSubCmulX, pow_zero]
  | succ m ih =>
    have hcoeff := congrArg (PowerSeries.coeff (m + 1)) (one_sub_C_mul_X_mul_invOneSubCmulX c)
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hcoeff
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hcoeff
    rw [sub_eq_zero] at hcoeff
    rw [hcoeff, ih, pow_succ']

end GeneratingSeriesAPI

/-! ### 2. Generating-Series Differential Equations -/

section GeneratingODEs

private theorem coeff_X_sq_mul_poly_deriv {R : Type*} [CommRing R] (p : R[X]) (j : ℕ) :
    (X ^ 2 * Polynomial.derivative p).coeff (j + 1) = (j : R) * p.coeff j := by
  cases j with
  | zero =>
    rw [zero_add, Nat.cast_zero, zero_mul, sq, mul_assoc, Polynomial.coeff_X_mul,
      Polynomial.coeff_X_mul_zero]
  | succ j' =>
    rw [show j' + 1 + 1 = j' + 2 from rfl, sq, mul_assoc, Polynomial.coeff_X_mul,
      Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

private theorem coeff_X_sq_mul_ps_deriv {R : Type*} [CommRing R] (f : R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff (m + 1) (PowerSeries.X ^ 2 * PowerSeries.derivative f) =
      (m : R) * PowerSeries.coeff m f := by
  cases m with
  | zero =>
    rw [zero_add, Nat.cast_zero, zero_mul, sq, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_X_mul]
  | succ m' =>
    rw [show m' + 1 + 1 = m' + 2 from rfl, sq, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

private theorem gkpCoeff_zero_zero_one (R : Type*) [Semiring R] :
    gkpCoeff (0 : R) 0 1 = fun _ _ ↦ 1 := by
  funext _ _
  simp [gkpCoeff_apply]

/-- Row generating polynomial recurrence ODE for a six-parameter GKP array. -/
theorem rowGenPoly_succ_ode {R : Type*} [CommRing R] {a₂ a₁ a₀ b₂ b₁ b₀ : R}
    {T : ℕ → ℕ → R} (hT : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (gkpCoeff b₂ b₁ b₀) T)
    (n : ℕ) :
    rowGenPoly T (n + 1) =
      (C (b₂ * (n + 1 : R) + b₁ + b₀) * X + C (a₂ * (n + 1 : R) + a₀)) * rowGenPoly T n +
        (C b₁ * X ^ 2 + C a₁ * X) * Polynomial.derivative (rowGenPoly T n) := by
  ext k
  rw [coeff_rowGenPoly_of_init hT.1 (n + 1) k, add_mul, add_mul]
  simp only [mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  cases k with
  | zero =>
    have hX2 : ((X : R[X]) ^ 2 * Polynomial.derivative (rowGenPoly T n)).coeff 0 = 0 := by
      rw [sq, mul_assoc, Polynomial.coeff_X_mul_zero]
    rw [Polynomial.coeff_X_mul_zero, mul_zero, zero_add, hX2, mul_zero, zero_add,
      Polynomial.coeff_X_mul_zero, mul_zero, add_zero, coeff_rowGenPoly_of_init hT.1 n 0,
      hT.2.1 n, gkpCoeff_apply]
    push_cast
    ring
  | succ j =>
    rw [Polynomial.coeff_X_mul, coeff_X_sq_mul_poly_deriv, Polynomial.coeff_X_mul,
      Polynomial.coeff_derivative, coeff_rowGenPoly_of_init hT.1 n j,
      coeff_rowGenPoly_of_init hT.1 n (j + 1), hT.2.2 n j, gkpCoeff_apply, gkpCoeff_apply]
    push_cast
    ring

/-- Column generating power series recurrence ODE for `k + 1` in a six-parameter GKP array. -/
theorem colGenSeries_succ_ode {R : Type*} [CommRing R] {a₂ a₁ a₀ b₂ b₁ b₀ : R}
    {T : ℕ → ℕ → R} (hT : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (gkpCoeff b₂ b₁ b₀) T)
    (k : ℕ) :
    (1 - PowerSeries.C (a₂ + a₁ * (k + 1 : R) + a₀) * PowerSeries.X) * colGenSeries T (k + 1) =
      PowerSeries.C a₂ * PowerSeries.X ^ 2 * PowerSeries.derivative (colGenSeries T (k + 1)) +
        PowerSeries.C b₂ * PowerSeries.X ^ 2 * PowerSeries.derivative (colGenSeries T k) +
        PowerSeries.C (b₂ + b₁ * (k + 1 : R) + b₀) * PowerSeries.X * colGenSeries T k := by
  ext n
  simp only [sub_mul, one_mul, mul_assoc, LinearMap.map_sub, LinearMap.map_add,
    PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    have hX2a :
        PowerSeries.coeff 0
          (PowerSeries.X ^ 2 * PowerSeries.derivative (colGenSeries T (k + 1))) = 0 := by
      rw [sq, mul_assoc, PowerSeries.coeff_zero_X_mul]
    have hX2b :
        PowerSeries.coeff 0
          (PowerSeries.X ^ 2 * PowerSeries.derivative (colGenSeries T k)) = 0 := by
      rw [sq, mul_assoc, PowerSeries.coeff_zero_X_mul]
    rw [PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, coeff_colGenSeries, hT.1.zero_succ k,
      hX2a, hX2b, PowerSeries.coeff_zero_X_mul, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_X_sq_mul_ps_deriv, coeff_X_sq_mul_ps_deriv,
      PowerSeries.coeff_succ_X_mul, coeff_colGenSeries, coeff_colGenSeries, coeff_colGenSeries,
      hT.2.2 m k, gkpCoeff_apply, gkpCoeff_apply]
    push_cast
    ring

/-- Boundary column generating power series ODE at `k = 0` for a six-parameter GKP array. -/
theorem colGenSeries_zero_ode {R : Type*} [CommRing R] {a₂ a₁ a₀ b₂ b₁ b₀ : R}
    {T : ℕ → ℕ → R} (hT : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (gkpCoeff b₂ b₁ b₀) T) :
    (1 - PowerSeries.C (a₂ + a₀) * PowerSeries.X) * colGenSeries T 0 =
      1 + PowerSeries.C a₂ * PowerSeries.X ^ 2 * PowerSeries.derivative (colGenSeries T 0) := by
  ext n
  simp only [sub_mul, one_mul, mul_assoc, LinearMap.map_sub, LinearMap.map_add,
    PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    have hX2 :
        PowerSeries.coeff 0
          (PowerSeries.X ^ 2 * PowerSeries.derivative (colGenSeries T 0)) = 0 := by
      rw [sq, mul_assoc, PowerSeries.coeff_zero_X_mul]
    rw [PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, coeff_colGenSeries, hT.1.1,
      PowerSeries.coeff_one, ite_eq_left rfl, hX2, mul_zero, add_zero]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, ite_eq_right m.succ_ne_zero, zero_add,
      coeff_X_sq_mul_ps_deriv, coeff_colGenSeries, coeff_colGenSeries, hT.2.1 m, gkpCoeff_apply]
    push_cast
    ring

end GeneratingODEs

/-! ### 3. Closed-Form Generating Series and `r`-Whitney Specializations -/

section ClosedForms

private theorem prod_Icc_one_succ {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 (n + 1), f i = (∏ i ∈ Finset.Icc 1 n, f i) * f (n + 1) := by
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.prod_insert (by simp), mul_comm]

private theorem prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, f i = ∏ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_Icc_one_succ, Finset.prod_range_succ, ih]

/-- Closed product formula for `rowGenPoly` when `a₁ = 0` and `b₁ = 0`. -/
theorem rowGenPoly_eq_prod_of_a1_b1_zero {R : Type*} [CommRing R] {a₂ a₀ b₂ b₀ : R}
    {T : ℕ → ℕ → R} (hT : IsTriangularRec (gkpCoeff a₂ 0 a₀) (gkpCoeff b₂ 0 b₀) T)
    (n : ℕ) :
    rowGenPoly T n =
      ∏ i ∈ Finset.Icc 1 n, (C (b₂ * (i : R) + b₀) * X + C (a₂ * (i : R) + a₀)) := by
  induction n with
  | zero =>
    rw [rowGenPoly_zero hT.1.1, show Finset.Icc 1 0 = ∅ from by ext; simp, Finset.prod_empty]
  | succ n ih =>
    have hode := rowGenPoly_succ_ode hT n
    simp only [map_zero, zero_mul, add_zero] at hode
    rw [hode, ih, prod_Icc_one_succ, mul_comm]
    push_cast
    rfl

/-- Closed product formula for `colGenSeries` when `a₂ = 0` and `b₂ = 0`. -/
theorem colGenSeries_eq_of_a2_b2_zero {R : Type*} [CommRing R] {a₁ a₀ b₁ b₀ : R}
    {T : ℕ → ℕ → R} (hT : IsTriangularRec (gkpCoeff 0 a₁ a₀) (gkpCoeff 0 b₁ b₀) T)
    (k : ℕ) :
    colGenSeries T k =
      invOneSubCmulX a₀ *
        ∏ i ∈ Finset.Icc 1 k,
          (PowerSeries.C (b₁ * (i : R) + b₀) * PowerSeries.X *
            invOneSubCmulX (a₁ * (i : R) + a₀)) := by
  induction k with
  | zero =>
    have h0 : (1 - PowerSeries.C a₀ * PowerSeries.X) * colGenSeries T 0 = 1 := by
      simpa using colGenSeries_zero_ode hT
    have hinv : colGenSeries T 0 = invOneSubCmulX a₀ := by
      calc
        colGenSeries T 0 = 1 * colGenSeries T 0 := (one_mul _).symm
        _ = (invOneSubCmulX a₀ * (1 - PowerSeries.C a₀ * PowerSeries.X)) * colGenSeries T 0 := by
          rw [invOneSubCmulX_mul_one_sub_C_mul_X]
        _ = invOneSubCmulX a₀ * ((1 - PowerSeries.C a₀ * PowerSeries.X) * colGenSeries T 0) :=
          mul_assoc _ _ _
        _ = invOneSubCmulX a₀ := by rw [h0, mul_one]
    rw [hinv, show Finset.Icc 1 0 = ∅ from by ext; simp, Finset.prod_empty, mul_one]
  | succ k ih =>
    have hk :
        (1 - PowerSeries.C (a₁ * (k + 1 : R) + a₀) * PowerSeries.X) * colGenSeries T (k + 1) =
          PowerSeries.C (b₁ * (k + 1 : R) + b₀) * PowerSeries.X * colGenSeries T k := by
      simpa using colGenSeries_succ_ode hT k
    have hstep :
        colGenSeries T (k + 1) =
          invOneSubCmulX (a₁ * (k + 1 : R) + a₀) *
            (PowerSeries.C (b₁ * (k + 1 : R) + b₀) * PowerSeries.X * colGenSeries T k) := by
      calc
        colGenSeries T (k + 1) = 1 * colGenSeries T (k + 1) := (one_mul _).symm
        _ = (invOneSubCmulX (a₁ * (k + 1 : R) + a₀) *
              (1 - PowerSeries.C (a₁ * (k + 1 : R) + a₀) * PowerSeries.X)) *
              colGenSeries T (k + 1) := by
          rw [invOneSubCmulX_mul_one_sub_C_mul_X]
        _ = invOneSubCmulX (a₁ * (k + 1 : R) + a₀) *
              ((1 - PowerSeries.C (a₁ * (k + 1 : R) + a₀) * PowerSeries.X) *
                colGenSeries T (k + 1)) := mul_assoc _ _ _
        _ = _ := by rw [hk]
    rw [hstep, ih, prod_Icc_one_succ]
    push_cast
    ring

/-- Cleared-denominator product identity for `colGenSeries` when `a₂ = 0` and `b₂ = 0`. -/
theorem colGenSeries_mul_prod_eq_of_a2_b2_zero {R : Type*} [CommRing R] {a₁ a₀ b₁ b₀ : R}
    {T : ℕ → ℕ → R} (hT : IsTriangularRec (gkpCoeff 0 a₁ a₀) (gkpCoeff 0 b₁ b₀) T)
    (k : ℕ) :
    (1 - PowerSeries.C a₀ * PowerSeries.X) *
        (∏ i ∈ Finset.Icc 1 k, (1 - PowerSeries.C (a₁ * (i : R) + a₀) * PowerSeries.X)) *
        colGenSeries T k =
      PowerSeries.X ^ k * ∏ i ∈ Finset.Icc 1 k, PowerSeries.C (b₁ * (i : R) + b₀) := by
  rw [colGenSeries_eq_of_a2_b2_zero hT k]
  calc
    (1 - PowerSeries.C a₀ * PowerSeries.X) *
        (∏ i ∈ Finset.Icc 1 k, (1 - PowerSeries.C (a₁ * (i : R) + a₀) * PowerSeries.X)) *
        (invOneSubCmulX a₀ *
          ∏ i ∈ Finset.Icc 1 k,
            (PowerSeries.C (b₁ * (i : R) + b₀) * PowerSeries.X *
              invOneSubCmulX (a₁ * (i : R) + a₀)))
      = ((1 - PowerSeries.C a₀ * PowerSeries.X) * invOneSubCmulX a₀) *
          ∏ i ∈ Finset.Icc 1 k,
            ((1 - PowerSeries.C (a₁ * (i : R) + a₀) * PowerSeries.X) *
              (PowerSeries.C (b₁ * (i : R) + b₀) * PowerSeries.X *
                invOneSubCmulX (a₁ * (i : R) + a₀))) := by
        rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    _ = 1 * ∏ i ∈ Finset.Icc 1 k, (PowerSeries.C (b₁ * (i : R) + b₀) * PowerSeries.X) := by
        rw [one_sub_C_mul_X_mul_invOneSubCmulX]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        calc
          (1 - PowerSeries.C (a₁ * (i : R) + a₀) * PowerSeries.X) *
              (PowerSeries.C (b₁ * (i : R) + b₀) * PowerSeries.X *
                invOneSubCmulX (a₁ * (i : R) + a₀))
            = (PowerSeries.C (b₁ * (i : R) + b₀) * PowerSeries.X) *
                ((1 - PowerSeries.C (a₁ * (i : R) + a₀) * PowerSeries.X) *
                  invOneSubCmulX (a₁ * (i : R) + a₀)) := by ring
          _ = PowerSeries.C (b₁ * (i : R) + b₀) * PowerSeries.X := by
              rw [one_sub_C_mul_X_mul_invOneSubCmulX, mul_one]
    _ = PowerSeries.X ^ k * ∏ i ∈ Finset.Icc 1 k, PowerSeries.C (b₁ * (i : R) + b₀) := by
        rw [one_mul, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
          Nat.add_sub_cancel, mul_comm]

/-- Row generating polynomial of the signed `r`-Whitney numbers of the first kind. -/
theorem rowGenPoly_rWhitneyFirst {R : Type*} [CommRing R] (m r : R) (n : ℕ) :
    rowGenPoly (rWhitneyFirst m r) n = ∏ i ∈ Finset.range n, (X - C (r + m * (i : R))) := by
  have hrec : IsTriangularRec (gkpCoeff (-m) 0 (m - r)) (gkpCoeff 0 0 1) (rWhitneyFirst m r) := by
    rw [rWhitneyFirst_def, gkpCoeff_zero_zero_one]
    exact gkpUnitArray_isTriangularRec (-m) 0 (m - r)
  rw [rowGenPoly_eq_prod_of_a1_b1_zero hrec n, prod_Icc_one_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcoeff : (-m) * ((i + 1 : ℕ) : R) + (m - r) = -(r + m * (i : R)) := by
    push_cast
    ring
  rw [zero_mul, zero_add, map_one, one_mul, hcoeff, map_neg, sub_eq_add_neg]

/-- Column generating power series of the `r`-Whitney numbers of the second kind. -/
theorem colGenSeries_rWhitneySecond {R : Type*} [CommRing R] (m r : R) (k : ℕ) :
    colGenSeries (rWhitneySecond m r) k =
      PowerSeries.X ^ k * ∏ i ∈ Finset.range (k + 1), invOneSubCmulX (m * (i : R) + r) := by
  have hrec : IsTriangularRec (gkpCoeff 0 m r) (gkpCoeff 0 0 1) (rWhitneySecond m r) := by
    rw [rWhitneySecond_def, gkpCoeff_zero_zero_one]
    exact gkpUnitArray_isTriangularRec 0 m r
  rw [colGenSeries_eq_of_a2_b2_zero hrec k, prod_Icc_one_eq_prod_range]
  have hprod :
      (∏ i ∈ Finset.range k,
          (PowerSeries.C (0 * ((i + 1 : ℕ) : R) + 1) * PowerSeries.X *
            invOneSubCmulX (m * ((i + 1 : ℕ) : R) + r))) =
        PowerSeries.X ^ k *
          ∏ i ∈ Finset.range k, invOneSubCmulX (m * ((i + 1 : ℕ) : R) + r) := by
    simp only [zero_mul, zero_add, map_one, one_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range]
  rw [hprod, Finset.prod_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_add]
  ring

/-- Cleared-denominator product identity for `colGenSeries (rWhitneySecond m r) k`. -/
theorem colGenSeries_rWhitneySecond_mul_prod {R : Type*} [CommRing R] (m r : R) (k : ℕ) :
    (∏ i ∈ Finset.range (k + 1), (1 - PowerSeries.C (m * (i : R) + r) * PowerSeries.X)) *
        colGenSeries (rWhitneySecond m r) k =
      PowerSeries.X ^ k := by
  rw [colGenSeries_rWhitneySecond]
  calc
    (∏ i ∈ Finset.range (k + 1), (1 - PowerSeries.C (m * (i : R) + r) * PowerSeries.X)) *
        (PowerSeries.X ^ k * ∏ i ∈ Finset.range (k + 1), invOneSubCmulX (m * (i : R) + r))
      = PowerSeries.X ^ k *
          ∏ i ∈ Finset.range (k + 1),
            ((1 - PowerSeries.C (m * (i : R) + r) * PowerSeries.X) *
              invOneSubCmulX (m * (i : R) + r)) := by
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
    _ = PowerSeries.X ^ k := by
        simp_rw [one_sub_C_mul_X_mul_invOneSubCmulX]
        simp

end ClosedForms

/-! ### 4. Unit-Step Specialization (`b = 1`) -/

section UnitStepGeneratingSeries

/-- Row generating polynomial ODE in the unit-step specialization `b = 1`. -/
theorem rowGenPoly_b_one_ode {R : Type*} [CommRing R] {a₂ a₁ a₀ : R} {F : ℕ → ℕ → R}
    (hF : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (fun _ _ ↦ 1) F) (n : ℕ) :
    rowGenPoly F (n + 1) =
      (X + C (a₂ * (n + 1 : R) + a₀)) * rowGenPoly F n +
        C a₁ * X * Polynomial.derivative (rowGenPoly F n) := by
  have hF' : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (gkpCoeff 0 0 1) F := by
    rw [gkpCoeff_zero_zero_one]
    exact hF
  simpa using rowGenPoly_succ_ode hF' n

/-- Column generating power series ODE for `k + 1` in the unit-step specialization `b = 1`. -/
theorem colGenSeries_b_one_ode {R : Type*} [CommRing R] {a₂ a₁ a₀ : R} {F : ℕ → ℕ → R}
    (hF : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (fun _ _ ↦ 1) F) (k : ℕ) :
    (1 - PowerSeries.C (a₂ + a₁ * (k + 1 : R) + a₀) * PowerSeries.X) * colGenSeries F (k + 1) =
      PowerSeries.X * colGenSeries F k +
        PowerSeries.C a₂ * PowerSeries.X ^ 2 * PowerSeries.derivative (colGenSeries F (k + 1)) := by
  have hF' : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (gkpCoeff 0 0 1) F := by
    rw [gkpCoeff_zero_zero_one]
    exact hF
  have hode := colGenSeries_succ_ode hF' k
  simp only [zero_mul, map_zero, add_zero, zero_add, map_one, one_mul] at hode
  rw [hode, add_comm]

/-- Boundary column generating power series ODE at `k = 0` for `b = 1`. -/
theorem colGenSeries_b_one_zero_ode {R : Type*} [CommRing R] {a₂ a₁ a₀ : R} {F : ℕ → ℕ → R}
    (hF : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (fun _ _ ↦ 1) F) :
    (1 - PowerSeries.C (a₂ + a₀) * PowerSeries.X) * colGenSeries F 0 =
      1 + PowerSeries.C a₂ * PowerSeries.X ^ 2 * PowerSeries.derivative (colGenSeries F 0) := by
  have hF' : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (gkpCoeff 0 0 1) F := by
    rw [gkpCoeff_zero_zero_one]
    exact hF
  exact colGenSeries_zero_ode hF'

end UnitStepGeneratingSeries

/-! ### 5. Non-Vacuity, Concrete Evaluations, and Errata Witnesses -/

section ConcreteChecks

theorem rowGenPoly_rWhitneyFirst_two_three_three :
    rowGenPoly (rWhitneyFirst (2 : ℤ) 3) 3 = X ^ 3 - C 15 * X ^ 2 + C 71 * X - C 105 := by
  rw [rowGenPoly_rWhitneyFirst, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  norm_num
  ring

theorem colGenSeries_rWhitneySecond_two_three_two_coeffs :
    PowerSeries.coeff 2 (colGenSeries (rWhitneySecond (2 : ℤ) 3) 2) = 1 ∧
      PowerSeries.coeff 3 (colGenSeries (rWhitneySecond (2 : ℤ) 3) 2) = 15 ∧
      PowerSeries.coeff 4 (colGenSeries (rWhitneySecond (2 : ℤ) 3) 2) = 154 := by
  simp [rWhitneySecond_apply, gkpUnitArray_apply, gkpCoeff_apply]

theorem colGenSeries_rWhitneySecond_two_three_prod_coeffs :
    PowerSeries.coeff 2
        (PowerSeries.X ^ 2 * ∏ i ∈ Finset.range 3, invOneSubCmulX (2 * (i : ℤ) + 3)) = 1 ∧
      PowerSeries.coeff 3
        (PowerSeries.X ^ 2 * ∏ i ∈ Finset.range 3, invOneSubCmulX (2 * (i : ℤ) + 3)) = 15 ∧
      PowerSeries.coeff 4
        (PowerSeries.X ^ 2 * ∏ i ∈ Finset.range 3, invOneSubCmulX (2 * (i : ℤ) + 3)) = 154 := by
  rw [← colGenSeries_rWhitneySecond]
  exact colGenSeries_rWhitneySecond_two_three_two_coeffs

theorem exists_nondegenerate_ode_witness :
    ∃ (T : ℕ → ℕ → ℤ),
      IsTriangularRec (gkpCoeff 5 3 2) (gkpCoeff 13 11 7) T ∧
        (rowGenPoly T 2).coeff 1 = 773 ∧
        PowerSeries.coeff 3 (colGenSeries T 2) = 91779 := by
  refine ⟨gkpArray 5 3 2 13 11 7, gkpArray_isTriangularRec 5 3 2 13 11 7, ?_, ?_⟩
  · simp [gkpArray_apply, gkpCoeff_apply]
  · simp [gkpArray_apply, gkpCoeff_apply]

/-- Counterexample showing the un-repaired `k`-indexed formula for `a₂ = b₂ = 0` fails when
`a₁ = 1, a₀ = 1, b₁ = 1, b₀ = 1` at `k = 2`. -/
theorem erratum_a2_b2_zero_counterexample :
    let T := gkpArray (0 : ℤ) 1 1 0 1 1
    (∀ n k, gkpCoeff (0 : ℤ) 1 1 n k ≠ 0) ∧
      PowerSeries.coeff 3 (colGenSeries T 2) ≠
        PowerSeries.coeff 3
          (invOneSubCmulX (1 : ℤ) *
            ∏ _ ∈ Finset.Icc 1 2,
              (PowerSeries.C ((1 : ℤ) * 2 + 1) * PowerSeries.X *
                invOneSubCmulX ((1 : ℤ) * 2 + 1))) := by
  intro T
  refine ⟨fun n k ↦ ?_, ?_⟩
  · have hpos : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    simp only [gkpCoeff_apply, zero_mul, zero_add, one_mul]
    omega
  have h1 : PowerSeries.coeff 3 (colGenSeries T 2) = 36 := by
    simp [T, gkpArray_apply, gkpCoeff_apply]
  have h2 :
      PowerSeries.coeff 3
          (invOneSubCmulX (1 : ℤ) *
            ∏ _ ∈ Finset.Icc 1 2,
              (PowerSeries.C ((1 : ℤ) * 2 + 1) * PowerSeries.X *
                invOneSubCmulX ((1 : ℤ) * 2 + 1))) = 63 := by
    rw [Finset.prod_const, Nat.card_Icc, show 2 + 1 - 1 = 2 from rfl, mul_pow, mul_pow,
      show (PowerSeries.C ((1 : ℤ) * 2 + 1)) ^ 2 = PowerSeries.C 9 from by
        rw [← map_pow]; norm_num,
      show invOneSubCmulX (1 : ℤ) *
          (PowerSeries.C 9 * PowerSeries.X ^ 2 * invOneSubCmulX ((1 : ℤ) * 2 + 1) ^ 2) =
          PowerSeries.C 9 * (PowerSeries.X ^ 2 *
            (invOneSubCmulX 1 * invOneSubCmulX 3 ^ 2)) by ring_nf,
      PowerSeries.coeff_C_mul, show (3 : ℕ) = 1 + 2 from rfl,
      PowerSeries.coeff_X_pow_mul, sq]
    simp_rw [PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ]
  omega

/-- Counterexample showing the un-repaired `r`-Whitney second-kind column formula fails at
`m = 2, r = 3, k = 2`. -/
theorem erratum_rWhitneySecond_counterexample :
    (∀ n k, gkpCoeff (0 : ℤ) 2 3 n k ≠ 0 ∧ (1 : ℤ) ≠ 0) ∧
      PowerSeries.coeff 3 (colGenSeries (rWhitneySecond (2 : ℤ) 3) 2) ≠
        PowerSeries.coeff 3
          ((PowerSeries.X * invOneSubCmulX ((2 : ℤ) * 2 + 3)) ^ 3) := by
  refine ⟨fun n k ↦ ⟨?_, one_ne_zero⟩, ?_⟩
  · have hpos : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    simp only [gkpCoeff_apply, zero_mul, zero_add]
    omega
  have h1 : PowerSeries.coeff 3 (colGenSeries (rWhitneySecond (2 : ℤ) 3) 2) = 15 :=
    colGenSeries_rWhitneySecond_two_three_two_coeffs.2.1
  have h2 :
      PowerSeries.coeff 3 ((PowerSeries.X * invOneSubCmulX ((2 : ℤ) * 2 + 3)) ^ 3) = 1 := by
    rw [mul_pow, show (3 : ℕ) = 0 + 3 from rfl, PowerSeries.coeff_X_pow_mul]
    simp [pow_succ, PowerSeries.coeff_mul]
  omega

/-- Counterexample showing the un-repaired Section 4.1 column equation fails for
`gkpUnitArray (2 : ℤ) 1 1` at `k = 0` (`k + 1 = 1`). -/
theorem erratum_b_one_ode_counterexample :
    let F := gkpUnitArray (2 : ℤ) 1 1
    (∀ n k, gkpCoeff (2 : ℤ) 1 1 n k ≠ 0 ∧ (1 : ℤ) ≠ 0) ∧
      (1 - PowerSeries.C ((1 : ℤ) + 1 * 1 + 1)) * colGenSeries F 1 ≠
        PowerSeries.X * colGenSeries F 0 +
          PowerSeries.C 2 * PowerSeries.X ^ 2 * PowerSeries.derivative (colGenSeries F 1) := by
  intro F
  refine ⟨fun n k ↦ ⟨?_, one_ne_zero⟩, ?_⟩
  · have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    simp only [gkpCoeff_apply, one_mul]
    omega
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  have hC : (1 - PowerSeries.C ((1 : ℤ) + 1 * 1 + 1) : ℤ⟦X⟧) = PowerSeries.C (-2) := by
    rw [← map_one PowerSeries.C, ← map_sub]
    norm_num
  rw [hC, PowerSeries.coeff_C_mul] at h1
  simp [F, gkpUnitArray_apply, sq, mul_assoc] at h1

end ConcreteChecks

end Papers.arxiv_2511_18351
