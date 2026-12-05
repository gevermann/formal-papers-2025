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

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2501_09931.InternalEven
public import Papers.arxiv_2501_09931.CapacityGenerating
public import Papers.arxiv_2501_09931.BinaryBlocks

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diagonal Capacity Sum, Total Capacity Formula, and Asymptotic Average

Formalization of the diagonal water-capacity identity, the closed formula for total capacity
(Theorem 2), and its asymptotic average for Mark Shattuck, *Further Results for the Capacity
Statistic Distribution on Compositions of 1's and 2's* (`arXiv:2501.09931v1`), proved under standard
Lean axioms.

## Main declarations

* `sum_diagonal_w_eq_d`, `sum_diagonal_w_eq_d_Icc`: diagonal sum identity
  $\sum_{k=0}^n w(n - k, k) = d(n)$.
* `eval_one_partialDerivY_capBivGenSeries`: specialization
  $\frac{\partial}{\partial y} F(x, y)\big|_{y=1} = x^5 (1 - x)^{-2} (1 - x - x^2)^{-2}$.
* `five_mul_coeff_invOfUnit_one_sub_X_mul_fib_sq`, `coeff_invOfUnit_one_sub_X_mul_fib_sq`:
  explicit coefficient extraction for `(1 - x)^{-2} (1 - x - x^2)^{-2}` in `ℤ` and `ℚ`.
* `five_mul_sum_cap`, `sum_cap_eq_div_five`: Theorem 2 giving the total capacity
  $\sum_{k=1}^n k w(n, k) = \frac{(n + 1) L_{n+1} - f_n}{5} - 2 f_{n+1} + n + 2$.
* `tendsto_avgCap_div_n`: asymptotic average capacity limit
  $\frac{1}{n f_n} \sum_{k=1}^n k w(n, k) \to \frac{1}{\sqrt{5}}$ as $n \to \infty$.

## Source correspondence

* Section 2.1 (`main.tex`, line 137): `sum_diagonal_w_eq_d`, `sum_diagonal_w_eq_d_Icc`.
* Section 2.2, Theorem 2 (`totcapth`) and equations `(8)`–`(9)` (`totcap`, `n+5tot`,
  `main.tex`, lines 223–247): `eval_one_partialDerivY_capBivGenSeries`,
  `five_mul_coeff_invOfUnit_one_sub_X_mul_fib_sq`, `coeff_invOfUnit_one_sub_X_mul_fib_sq`,
  `five_mul_sum_cap`, `sum_cap_eq_div_five`.
* Section 2.2, Remark (`main.tex`, line 249): `tendsto_avgCap_div_n`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09931

/-! ### Internal power-series and derivative helpers -/

private lemma eq_mul_invOfUnit_of_mul_eq {R : Type*} [CommRing R] {A B U : PowerSeries R}
    (hU : PowerSeries.constantCoeff U = 1) (h : A * U = B) :
    A = B * PowerSeries.invOfUnit U 1 := by
  calc
    A = A * (U * PowerSeries.invOfUnit U 1) := by rw [PowerSeries.mul_invOfUnit U 1 hU, mul_one]
    _ = B * PowerSeries.invOfUnit U 1 := by rw [← mul_assoc, h]

private lemma invOfUnit_mul_eq {R : Type*} [CommRing R] {U V : PowerSeries R}
    (hU : PowerSeries.constantCoeff U = 1) (hV : PowerSeries.constantCoeff V = 1) :
    PowerSeries.invOfUnit (U * V) 1 = PowerSeries.invOfUnit U 1 * PowerSeries.invOfUnit V 1 := by
  symm; refine (eq_mul_invOfUnit_of_mul_eq (by simp [hU, hV]) ?_).trans (one_mul _)
  calc
    PowerSeries.invOfUnit U 1 * PowerSeries.invOfUnit V 1 * (U * V)
      = (PowerSeries.invOfUnit U 1 * U) * (PowerSeries.invOfUnit V 1 * V) := by ring
    _ = 1 := by rw [PowerSeries.invOfUnit_mul U 1 hU, PowerSeries.invOfUnit_mul V 1 hV, one_mul]

private lemma partialDerivY_X_pow (R : Type*) [CommSemiring R] (m : ℕ) :
    partialDerivY R (PowerSeries.X ^ m) = 0 := by
  induction m with
  | zero =>
    rw [pow_zero, show (1 : PowerSeries (Polynomial R)) = PowerSeries.C 1 by simp,
      partialDerivY_C, Polynomial.derivative_one, map_zero]
  | succ m ih =>
    rw [pow_succ, partialDerivY_mul, ih, partialDerivY_X, zero_mul, mul_zero, add_zero]

private lemma partialDerivY_C_mul_X_pow (R : Type*) [CommSemiring R] (q : Polynomial R) (m : ℕ) :
    partialDerivY R (PowerSeries.C q * PowerSeries.X ^ m) =
      PowerSeries.C q.derivative * PowerSeries.X ^ m := by
  rw [partialDerivY_mul, partialDerivY_C, partialDerivY_X_pow, mul_zero, add_zero]

private lemma sum_antidiagonal_eq_range {M : Type*} [AddCommMonoid M] (m : ℕ)
    (f : ℕ × ℕ → M) :
    (∑ p ∈ Finset.antidiagonal m, f p) = ∑ i ∈ Finset.range (m + 1), f (i, m - i) := by
  refine Finset.sum_bij (fun p _ ↦ p.1)
    (fun p hp ↦ Finset.mem_range.mpr (by have := Finset.mem_antidiagonal.mp hp; omega))
    (fun p₁ hp₁ p₂ hp₂ h ↦ by
      have := Finset.mem_antidiagonal.mp hp₁; have := Finset.mem_antidiagonal.mp hp₂
      ext <;> omega)
    (fun i hi ↦ ⟨(i, m - i),
      Finset.mem_antidiagonal.mpr (by have := Finset.mem_range.mp hi; omega), rfl⟩)
    fun p hp ↦ by have := Finset.mem_antidiagonal.mp hp; congr 1; ext <;> [rfl; omega]

/-! ### Section 2.1: Diagonal capacity sum $\sum_{k=0}^n w(n - k, k) = d(n)$ -/

/-- Diagonal sum identity $\sum_{k=0}^n w(n - k, k) = d(n)$ over `Finset.range (n + 1)`. -/
theorem sum_diagonal_w_eq_d (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), w (n - k) k = d n := by
  let u : PowerSeries ℤ := 1 - PowerSeries.X ^ 2
  have hu : PowerSeries.constantCoeff u = 1 := by simp [u]
  let t : PowerSeries ℤ := PowerSeries.X ^ 2 * PowerSeries.invOfUnit u 1
  let D₀ : PowerSeries ℤ := (1 - PowerSeries.X) ^ 2 * u
  have hD₀ : PowerSeries.constantCoeff D₀ = 1 := by simp [D₀, u]
  let A : PowerSeries ℤ := PowerSeries.invOfUnit D₀ 1
  let D : PowerSeries ℤ := (1 - PowerSeries.X) ^ 2 * (1 - 2 * PowerSeries.X ^ 2)
  have hD : PowerSeries.constantCoeff D = 1 := by simp [D]
  have htu : t * u = PowerSeries.X ^ 2 := by
    calc
      t * u = PowerSeries.X ^ 2 * (PowerSeries.invOfUnit u 1 * u) := by dsimp [t]; ring
      _ = PowerSeries.X ^ 2 := by rw [PowerSeries.invOfUnit_mul u 1 hu, mul_one]
  have h1tu : (1 - t) * u = 1 - 2 * PowerSeries.X ^ 2 := by
    rw [sub_mul, one_mul, htu]; dsimp [u]; ring
  have h1t : 1 - t = (1 - 2 * PowerSeries.X ^ 2) * PowerSeries.invOfUnit u 1 :=
    eq_mul_invOfUnit_of_mul_eq hu h1tu
  have hinv_pow : ∀ k : ℕ,
      PowerSeries.invOfUnit ((1 - PowerSeries.X : PowerSeries ℤ) ^ 2 * u ^ (k + 1)) 1 =
        A * PowerSeries.invOfUnit u 1 ^ k := by
    intro k
    symm
    refine (eq_mul_invOfUnit_of_mul_eq (by simp [u]) ?_).trans (one_mul _)
    calc
      A * PowerSeries.invOfUnit u 1 ^ k * ((1 - PowerSeries.X) ^ 2 * u ^ (k + 1))
        = (A * D₀) * (PowerSeries.invOfUnit u 1 * u) ^ k := by
          dsimp [D₀]; rw [pow_succ', mul_pow]; ring
      _ = 1 := by
          rw [PowerSeries.invOfUnit_mul D₀ 1 hD₀, PowerSeries.invOfUnit_mul u 1 hu, one_pow,
            one_mul]
  have hterm : ∀ k : ℕ,
      PowerSeries.X ^ (k + 1) * capColGenSeries ℤ (k + 1) =
        PowerSeries.X ^ 4 * A * t ^ (k + 1) := by
    intro k
    rw [capColGenSeries_eq ℤ (k := k + 1) (by omega), hinv_pow (k + 1)]
    calc
      PowerSeries.X ^ (k + 1) *
          (PowerSeries.X ^ (k + 1 + 4) * (A * PowerSeries.invOfUnit u 1 ^ (k + 1)))
        = PowerSeries.X ^ 4 * A * (PowerSeries.X ^ 2 * PowerSeries.invOfUnit u 1) ^ (k + 1) := by
          rw [mul_pow, ← pow_mul]; ring
      _ = PowerSeries.X ^ 4 * A * t ^ (k + 1) := rfl
  let S : PowerSeries ℤ := ∑ k ∈ Finset.range (n + 1), PowerSeries.X ^ k * capColGenSeries ℤ k
  have hS_split :
      S = (1 - PowerSeries.X + PowerSeries.X ^ 3) * A +
          PowerSeries.X ^ 4 * A * t * ∑ k ∈ Finset.range n, t ^ k := by
    dsimp [S]
    rw [Finset.sum_range_succ', pow_zero, one_mul, capColGenSeries_zero ℤ, add_comm]
    simp_rw [hterm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']; ring
  have hgeom : ∀ m : ℕ, (1 - t) * ∑ k ∈ Finset.range m, t ^ k = 1 - t ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hSD : S * D = (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * (1 - PowerSeries.X) -
      PowerSeries.X ^ 4 * t ^ (n + 1) := by
    have hmul_1t : S * (1 - t) =
        A * ((1 - PowerSeries.X + PowerSeries.X ^ 3) * (1 - t) + PowerSeries.X ^ 4 * t) -
          PowerSeries.X ^ 4 * A * t ^ (n + 1) := by
      rw [hS_split, add_mul]
      have hsub : PowerSeries.X ^ 4 * A * t * (∑ k ∈ Finset.range n, t ^ k) * (1 - t) =
          PowerSeries.X ^ 4 * A * t - PowerSeries.X ^ 4 * A * t ^ (n + 1) := by
        calc
          PowerSeries.X ^ 4 * A * t * (∑ k ∈ Finset.range n, t ^ k) * (1 - t)
            = PowerSeries.X ^ 4 * A * t * ((1 - t) * ∑ k ∈ Finset.range n, t ^ k) := by ring
          _ = PowerSeries.X ^ 4 * A * t * (1 - t ^ n) := by rw [hgeom n]
          _ = PowerSeries.X ^ 4 * A * t - PowerSeries.X ^ 4 * A * t ^ (n + 1) := by
              rw [pow_succ]; ring
      rw [hsub]; ring
    have hD_eq : D = (1 - t) * D₀ := by
      dsimp [D, D₀]; rw [← h1tu]; ring
    have hAD₀ : A * D₀ = 1 := PowerSeries.invOfUnit_mul D₀ 1 hD₀
    have hnum : ((1 - PowerSeries.X + PowerSeries.X ^ 3) * (1 - t) + PowerSeries.X ^ 4 * t) =
        (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * (1 - PowerSeries.X) := by
      rw [h1t]
      calc
        (1 - PowerSeries.X + PowerSeries.X ^ 3) *
            ((1 - 2 * PowerSeries.X ^ 2) * PowerSeries.invOfUnit u 1) +
            PowerSeries.X ^ 4 * (PowerSeries.X ^ 2 * PowerSeries.invOfUnit u 1)
          = ((1 - PowerSeries.X + PowerSeries.X ^ 3) * (1 - 2 * PowerSeries.X ^ 2) +
              PowerSeries.X ^ 6) * PowerSeries.invOfUnit u 1 := by ring
        _ = (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * (1 - PowerSeries.X) *
              (u * PowerSeries.invOfUnit u 1) := by
            dsimp [u]; ring
        _ = (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * (1 - PowerSeries.X) := by
            rw [PowerSeries.mul_invOfUnit u 1 hu, mul_one]
    calc
      S * D = (S * (1 - t)) * D₀ := by rw [hD_eq, mul_assoc]
      _ = (A * D₀) * ((1 - PowerSeries.X + PowerSeries.X ^ 3) * (1 - t) +
            PowerSeries.X ^ 4 * t) - PowerSeries.X ^ 4 * (A * D₀) * t ^ (n + 1) := by
          rw [hmul_1t]; ring
      _ = (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * (1 - PowerSeries.X) -
            PowerSeries.X ^ 4 * t ^ (n + 1) := by rw [hAD₀, one_mul, mul_one, hnum]
  have hEv : internalEvenGenSeries ℤ * D =
      (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * (1 - PowerSeries.X) := by
    have h0 := congrArg (· * (1 - PowerSeries.X)) (internalEvenGenSeries_mul_denom ℤ)
    calc
      internalEvenGenSeries ℤ * D
        = internalEvenGenSeries ℤ *
            (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) *
            (1 - PowerSeries.X) := by dsimp [D]; ring
      _ = (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * (1 - PowerSeries.X) := h0
  have hdiff : (S - internalEvenGenSeries ℤ) * D =
      PowerSeries.X ^ (2 * n + 6) * (-(PowerSeries.invOfUnit u 1 ^ (n + 1))) := by
    rw [sub_mul, hSD, hEv]
    calc
      (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * (1 - PowerSeries.X) -
          PowerSeries.X ^ 4 * t ^ (n + 1) -
          (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * (1 - PowerSeries.X)
        = -(PowerSeries.X ^ 4 * (PowerSeries.X ^ 2 * PowerSeries.invOfUnit u 1) ^ (n + 1)) := by
          ring
      _ = PowerSeries.X ^ (2 * n + 6) * (-(PowerSeries.invOfUnit u 1 ^ (n + 1))) := by
          rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add,
            show 4 + 2 * (n + 1) = 2 * n + 6 by omega]
          ring
  have hrem : S - internalEvenGenSeries ℤ =
      PowerSeries.X ^ (2 * n + 6) *
        (-(PowerSeries.invOfUnit u 1 ^ (n + 1)) * PowerSeries.invOfUnit D 1) := by
    rw [eq_mul_invOfUnit_of_mul_eq hD hdiff, mul_assoc]
  have hcoeff := congrArg (PowerSeries.coeff n) hrem
  rw [map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), sub_eq_zero] at hcoeff
  rw [map_sum] at hcoeff
  have hS_coeff :
      ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff n (PowerSeries.X ^ k * capColGenSeries ℤ k) =
        ∑ k ∈ Finset.range (n + 1), (w (n - k) k : ℤ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), coeff_capColGenSeries]
  rw [hS_coeff, coeff_internalEvenGenSeries] at hcoeff
  exact_mod_cast hcoeff

/-- Diagonal sum identity $\sum_{k=0}^n w(n - k, k) = d(n)$ over `Finset.Icc 0 n`. -/
theorem sum_diagonal_w_eq_d_Icc (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, w (n - k) k = d n := by
  rw [← Nat.range_succ_eq_Icc_zero, sum_diagonal_w_eq_d]

/-! ### Section 2.2: Generating function of total capacity and Theorem 2 -/

/-- Differentiating $F(x, y)$ with respect to $y$ and setting $y = 1$ yields
$\frac{\partial}{\partial y} F(x, y)\big|_{y=1} = \frac{x^5}{(1 - x)^2 (1 - x - x^2)^2}$. -/
theorem eval_one_partialDerivY_capBivGenSeries (R : Type*) [CommRing R] :
    PowerSeries.map (Polynomial.evalRingHom (1 : R))
        (partialDerivY R (capBivGenSeries R)) =
      PowerSeries.X ^ 5 *
        PowerSeries.invOfUnit
          ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1 := by
  let evalOne : PowerSeries (Polynomial R) →+* PowerSeries R :=
    PowerSeries.map (Polynomial.evalRingHom (1 : R))
  let Y : Polynomial R := Polynomial.X
  let F := capBivGenSeries R
  let D : PowerSeries (Polynomial R) :=
    (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.C Y * PowerSeries.X - PowerSeries.X ^ 2)
  let N : PowerSeries (Polynomial R) :=
    1 - PowerSeries.C (1 + Y) * PowerSeries.X + PowerSeries.C Y * PowerSeries.X ^ 2 +
      PowerSeries.C (1 - Y) * PowerSeries.X ^ 3
  have hFD : F * D = N := capBivGenSeries_mul_denom R
  have hdFD := congrArg (partialDerivY R) hFD
  rw [partialDerivY_mul] at hdFD
  have hev_eq : evalOne (partialDerivY R F) * evalOne D +
      evalOne F * evalOne (partialDerivY R D) = evalOne (partialDerivY R N) := by
    rw [← map_mul, ← map_mul, ← map_add, hdFD]
  have hev_X : evalOne PowerSeries.X = PowerSeries.X := PowerSeries.map_X _
  have hev_C : ∀ q : Polynomial R, evalOne (PowerSeries.C q) = PowerSeries.C (q.eval 1) :=
    PowerSeries.map_C _
  have hev_D : evalOne D = (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X - PowerSeries.X ^ 2) := by
    dsimp [D, Y]
    simp only [map_mul, map_sub, map_one, map_pow, hev_C, hev_X, Polynomial.eval_X, map_one,
      one_mul]
  have hev_F : evalOne F * (1 - PowerSeries.X - PowerSeries.X ^ 2) = 1 := by
    change PowerSeries.map (Polynomial.evalRingHom (1 : R)) (capBivGenSeries R) * _ = 1
    rw [map_eval_one_capBivGenSeries R, PowerSeries.invOfUnit_mul _ 1 (by simp)]
  have hdD : evalOne (partialDerivY R D) = -(1 - PowerSeries.X) ^ 2 * PowerSeries.X := by
    have h0 : partialDerivY R ((1 - PowerSeries.X : PowerSeries (Polynomial R)) ^ 2) = 0 := by
      have hbase : partialDerivY R (1 - PowerSeries.X : PowerSeries (Polynomial R)) = 0 := by
        rw [show (1 : PowerSeries (Polynomial R)) - PowerSeries.X =
            PowerSeries.C 1 - PowerSeries.X from rfl,
          LinearMap.map_sub, partialDerivY_C, partialDerivY_X, Polynomial.derivative_one,
          map_zero, sub_zero]
      rw [sq, partialDerivY_mul, hbase, zero_mul, mul_zero, add_zero]
    have h1 : partialDerivY R (1 - PowerSeries.C Y * PowerSeries.X - PowerSeries.X ^ 2) =
        -PowerSeries.X := by
      rw [show (1 : PowerSeries (Polynomial R)) - PowerSeries.C Y * PowerSeries.X -
            PowerSeries.X ^ 2 =
          PowerSeries.C 1 - PowerSeries.C Y * PowerSeries.X ^ 1 - PowerSeries.X ^ 2 by simp,
        LinearMap.map_sub, LinearMap.map_sub, partialDerivY_C, partialDerivY_C_mul_X_pow,
        partialDerivY_X_pow, Polynomial.derivative_one, map_zero]
      simp [Y]
    rw [show D = (1 - PowerSeries.X) ^ 2 *
        (1 - PowerSeries.C Y * PowerSeries.X - PowerSeries.X ^ 2) from rfl,
      partialDerivY_mul, h0, zero_mul, zero_add, h1]
    simp only [map_mul, map_pow, map_sub, map_one, map_neg, hev_X]; ring
  have hdN : evalOne (partialDerivY R N) =
      -PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by
    have hN_eq : N = PowerSeries.C 1 - PowerSeries.C (1 + Y) * PowerSeries.X ^ 1 +
        PowerSeries.C Y * PowerSeries.X ^ 2 + PowerSeries.C (1 - Y) * PowerSeries.X ^ 3 := by
      simp [N]
    have hd1 : (1 + Y).derivative = 1 := by simp [Y]
    have hd2 : Y.derivative = 1 := by simp [Y]
    have hd3 : (1 - Y).derivative = -1 := by simp [Y]
    rw [hN_eq, LinearMap.map_add, LinearMap.map_add, LinearMap.map_sub, partialDerivY_C,
      Polynomial.derivative_one, map_zero, partialDerivY_C_mul_X_pow, partialDerivY_C_mul_X_pow,
      partialDerivY_C_mul_X_pow, hd1, hd2, hd3]
    simp only [map_add, map_sub, map_neg, map_one, map_mul, map_pow, map_zero, hev_X]
    ring
  rw [hev_D, hdD, hdN] at hev_eq
  refine eq_mul_invOfUnit_of_mul_eq (by simp) ?_
  have hmul := congrArg (· * (1 - PowerSeries.X - PowerSeries.X ^ 2)) hev_eq
  have hlhs :
      (evalOne (partialDerivY R F) *
          ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X - PowerSeries.X ^ 2)) +
        evalOne F * (-(1 - PowerSeries.X) ^ 2 * PowerSeries.X)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2) =
      evalOne (partialDerivY R F) *
          ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) -
        (evalOne F * (1 - PowerSeries.X - PowerSeries.X ^ 2)) *
          ((1 - PowerSeries.X) ^ 2 * PowerSeries.X) := by ring
  rw [hlhs, hev_F, one_mul, sub_eq_iff_eq_add] at hmul
  rw [hmul]; ring

private lemma coeff_invOfUnit_one_sub_X (R : Type*) [CommRing R] (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries R) 1) = 1 := by
  have heq : PowerSeries.mk (fun _ ↦ (1 : R)) =
      PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries R) 1 := by
    refine (eq_mul_invOfUnit_of_mul_eq (by simp) ?_).trans (one_mul _)
    ext d; rcases d with _ | d
    · simp
    · rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, sub_self, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero d)]
  rw [← heq, PowerSeries.coeff_mk]

private lemma coeff_invOfUnit_fib (R : Type*) [CommRing R] (m : ℕ) :
    PowerSeries.coeff m
        (PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries R) 1) =
      (fibSeq m : R) := by
  have h := congrArg (PowerSeries.coeff m) (map_eval_one_capBivGenSeries R)
  rw [PowerSeries.coeff_map, coeff_capBivGenSeries, Polynomial.coe_evalRingHom,
    eval_one_capDistPoly] at h
  exact h.symm

private lemma coeff_invOfUnit_one_sub_X_mul_fib (R : Type*) [CommRing R] (m : ℕ) :
    PowerSeries.coeff m
        (PowerSeries.invOfUnit
          ((1 - PowerSeries.X : PowerSeries R) * (1 - PowerSeries.X - PowerSeries.X ^ 2)) 1) =
      (fibSeq (m + 2) : R) - 1 := by
  rw [invOfUnit_mul_eq (by simp) (by simp), PowerSeries.coeff_mul, sum_antidiagonal_eq_range]
  simp_rw [coeff_invOfUnit_one_sub_X, coeff_invOfUnit_fib, one_mul]
  have hrev : (∑ i ∈ Finset.range (m + 1), (fibSeq (m - i) : R)) =
      ∑ i ∈ Finset.range (m + 1), (fibSeq i : R) := by
    refine Finset.sum_bij (fun i _ ↦ m - i)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
      (fun j hj ↦ ⟨m - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩)
      fun _ _ ↦ rfl
  rw [hrev, ← Nat.cast_sum, sum_fibSeq_range m, Nat.cast_sub (fibSeq_pos (m + 2)), Nat.cast_one]

/-- Integer coefficient formula for `((1 - x)^2 (1 - x - x^2)^2)^{-1}` scaled by `5`:
$5 [x^m] \frac{1}{(1 - x)^2 (1 - x - x^2)^2} =
(m + 6) L_{m+6} - f_{m+5} - 10 f_{m+6} + 5 m + 35$. -/
theorem five_mul_coeff_invOfUnit_one_sub_X_mul_fib_sq (m : ℕ) :
    5 * PowerSeries.coeff m
        (PowerSeries.invOfUnit
          ((1 - PowerSeries.X : PowerSeries ℤ) ^ 2 *
            (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1) =
      ((m : ℤ) + 6) * Nat.lucas (m + 6) - fibSeq (m + 5) - 10 * fibSeq (m + 6) + 5 * m + 35 := by
  let U : PowerSeries ℤ := (1 - PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2)
  have hU : PowerSeries.constantCoeff U = 1 := by simp [U]
  have hsq : (1 - PowerSeries.X : PowerSeries ℤ) ^ 2 *
      (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 = U * U := by dsimp [U]; ring
  rw [hsq, invOfUnit_mul_eq hU hU, PowerSeries.coeff_mul, sum_antidiagonal_eq_range]
  simp_rw [U, coeff_invOfUnit_one_sub_X_mul_fib]
  have hshift :
      (∑ i ∈ Finset.range (m + 1),
          ((fibSeq (i + 2) : ℤ) - 1) * ((fibSeq (m - i + 2) : ℤ) - 1)) =
        ∑ j ∈ Finset.range (m + 5), ((fibSeq j : ℤ) - 1) * ((fibSeq (m + 4 - j) : ℤ) - 1) := by
    symm
    rw [show m + 5 = (m + 3) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      show m + 3 = (m + 1) + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.sub_self, show m + 4 - (m + 1 + 1 + 1) = 1 by omega, fibSeq_zero, fibSeq_one,
      Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [show k + 1 + 1 = k + 2 by omega, show m + 4 - (k + 2) = m - k + 2 by omega]
  rw [hshift]
  have hexp :
      (∑ j ∈ Finset.range (m + 5), ((fibSeq j : ℤ) - 1) * ((fibSeq (m + 4 - j) : ℤ) - 1)) =
        (∑ j ∈ Finset.range (m + 5), (fibSeq j : ℤ) * fibSeq (m + 4 - j)) -
          (∑ j ∈ Finset.range (m + 5), (fibSeq j : ℤ)) -
          (∑ j ∈ Finset.range (m + 5), (fibSeq (m + 4 - j) : ℤ)) +
          ∑ _j ∈ Finset.range (m + 5), (1 : ℤ) := by
    have hbody : ∀ j : ℕ,
        ((fibSeq j : ℤ) - 1) * ((fibSeq (m + 4 - j) : ℤ) - 1) =
          (fibSeq j : ℤ) * fibSeq (m + 4 - j) - fibSeq j - fibSeq (m + 4 - j) + 1 := fun j ↦ by
      ring
    simp_rw [hbody, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hrev : (∑ j ∈ Finset.range (m + 5), (fibSeq (m + 4 - j) : ℤ)) =
      ∑ j ∈ Finset.range (m + 5), (fibSeq j : ℤ) := by
    refine Finset.sum_bij (fun j _ ↦ m + 4 - j)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
      (fun k hk ↦ ⟨m + 4 - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
        by have := Finset.mem_range.mp hk; omega⟩)
      fun _ _ ↦ rfl
  have hsum_f : (∑ j ∈ Finset.range (m + 5), (fibSeq j : ℤ)) = fibSeq (m + 6) - 1 := by
    rw [← Nat.cast_sum, sum_fibSeq_range (m + 4), Nat.cast_sub (fibSeq_pos (m + 6)), Nat.cast_one]
  have hconv := five_mul_sum_fibSeq_conv (m + 5)
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 + 1 = m + 6 by omega] at hconv
  rw [hexp, hrev, hsum_f, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast at hconv ⊢
  linarith

/-- Rational coefficient formula for `((1 - x)^2 (1 - x - x^2)^2)^{-1}`:
$[x^m] \frac{1}{(1 - x)^2 (1 - x - x^2)^2} =
\frac{(m + 6) L_{m+6} - f_{m+5}}{5} - 2 (f_{m+6} - 1) + m + 5$. -/
theorem coeff_invOfUnit_one_sub_X_mul_fib_sq (m : ℕ) :
    PowerSeries.coeff m
        (PowerSeries.invOfUnit
          ((1 - PowerSeries.X : PowerSeries ℚ) ^ 2 *
            (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1) =
      (((m : ℚ) + 6) * Nat.lucas (m + 6) - fibSeq (m + 5)) / 5 -
        2 * ((fibSeq (m + 6) : ℚ) - 1) + m + 5 := by
  let Dℤ : PowerSeries ℤ := (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2
  let Dℚ : PowerSeries ℚ :=
    (1 - PowerSeries.X : PowerSeries ℚ) ^ 2 * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2
  have hDℚ1 : PowerSeries.constantCoeff Dℚ = 1 := by simp [Dℚ]
  have hDℚ : PowerSeries.map (Int.castRingHom ℚ) Dℤ = Dℚ := by
    simp only [Dℤ, Dℚ, map_mul, map_pow, map_sub, map_one, PowerSeries.map_X]
  have hinv_map : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.invOfUnit Dℤ 1) =
      PowerSeries.invOfUnit Dℚ 1 := by
    refine (eq_mul_invOfUnit_of_mul_eq hDℚ1 ?_).trans (one_mul _)
    rw [← hDℚ, ← map_mul, PowerSeries.invOfUnit_mul Dℤ 1 (by simp [Dℤ]), map_one]
  have hcoeff : PowerSeries.coeff m (PowerSeries.invOfUnit Dℚ 1) =
      ((PowerSeries.coeff m (PowerSeries.invOfUnit Dℤ 1) : ℤ) : ℚ) := by
    rw [← hinv_map, PowerSeries.coeff_map, Int.coe_castRingHom]
  have h5 := congrArg (Int.cast (R := ℚ)) (five_mul_coeff_invOfUnit_one_sub_X_mul_fib_sq m)
  push_cast at h5
  rw [hcoeff]
  linarith

/-- Total capacity weighted by `5` in `ℤ`:
$5 \sum_{k=1}^n k w(n, k) = (n + 1) L_{n+1} - f_n - 10 f_{n+1} + 5 n + 10$. -/
theorem five_mul_sum_cap (n : ℕ) :
    5 * ∑ k ∈ Finset.Icc 1 n, (k : ℤ) * w n k =
      ((n : ℤ) + 1) * Nat.lucas (n + 1) - fibSeq n - 10 * fibSeq (n + 1) + 5 * n + 10 := by
  by_cases hn5 : 5 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn5
    have hcoeff := congrArg (PowerSeries.coeff (m + 5)) (eval_one_partialDerivY_capBivGenSeries ℤ)
    rw [PowerSeries.coeff_map, Polynomial.coe_evalRingHom, coeff_partialDerivY,
      coeff_capBivGenSeries, eval_one_derivative_capDistPoly ℤ (m + 5),
      PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel] at hcoeff
    have h5 := five_mul_coeff_invOfUnit_one_sub_X_mul_fib_sq m
    rw [← hcoeff] at h5
    rw [h5, show m + 5 + 1 = m + 6 by omega]
    push_cast
    ring
  · have hsum0 : ∑ k ∈ Finset.Icc 1 n, (k : ℤ) * w n k = 0 := by
      rw [← eval_one_derivative_capDistPoly ℤ n, capDistPoly_of_le_four ℤ (by omega),
        Polynomial.derivative_natCast, Polynomial.eval_zero]
    rw [hsum0, mul_zero]
    have hL : ∀ k, Nat.lucas (k + 1) = Nat.fib k + Nat.fib (k + 2) :=
      Nat.lucas_succ_eq_fib_add_fib_add_two
    have hf : ∀ k, fibSeq k = Nat.fib (k + 1) := fun _ ↦ rfl
    interval_cases n <;> simp only [hL, hf] <;> decide

/-- Total capacity of all members of $\mathcal{B}_n$ in `ℚ`:
$\sum_{k=1}^n k w(n, k) = \frac{(n + 1) L_{n+1} - f_n}{5} - 2 f_{n+1} + n + 2$. -/
theorem sum_cap_eq_div_five (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℚ) * w n k) =
      (((n : ℚ) + 1) * Nat.lucas (n + 1) - fibSeq n) / 5 - 2 * fibSeq (n + 1) + n + 2 := by
  have h5 := congrArg (Int.cast (R := ℚ)) (five_mul_sum_cap n)
  push_cast at h5
  linarith

/-! ### Section 2.2 Remark: Asymptotic average capacity -/

/-- Linear lower bound `n ≤ fibSeq n` for all `n : ℕ`. -/
theorem nat_le_fibSeq (n : ℕ) : n ≤ fibSeq n := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih0 ih1 =>
    rw [fibSeq_add_two]
    rcases n with _ | m
    · simp
    · omega

private lemma tendsto_fibSeq_succ_div :
    Filter.Tendsto (fun n ↦ (fibSeq (n + 1) : ℝ) / fibSeq n)
      Filter.atTop (nhds Real.goldenRatio) := by
  let φ := Real.goldenRatio
  let ψ := Real.goldenConj
  have habs : |ψ / φ| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.mpr Real.goldenRatio_ne_zero),
      abs_of_pos Real.goldenRatio_pos, abs_lt]
    exact ⟨by linarith [Real.neg_one_lt_goldenConj, Real.one_lt_goldenRatio],
      by linarith [Real.goldenConj_neg, Real.one_lt_goldenRatio]⟩
  have hr : Filter.Tendsto (fun n : ℕ ↦ (ψ / φ) ^ (n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).comp (Filter.tendsto_add_atTop_nat 1)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (φ - ψ * (ψ / φ) ^ (n + 1)) / (1 - (ψ / φ) ^ (n + 1)))
      Filter.atTop (nhds ((φ - ψ * 0) / (1 - 0))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hr)).div
      (tendsto_const_nhds.sub hr) (by norm_num)
  rw [mul_zero, sub_zero, sub_zero, div_one] at hlim
  refine hlim.congr fun n ↦ ?_
  have hfn : (fibSeq n : ℝ) = (φ ^ (n + 1) - ψ ^ (n + 1)) / Real.sqrt 5 :=
    Real.coe_fib_eq (n + 1)
  have hfn1 : (fibSeq (n + 1) : ℝ) = (φ ^ (n + 2) - ψ ^ (n + 2)) / Real.sqrt 5 :=
    Real.coe_fib_eq (n + 2)
  have hphi_pow : φ ^ (n + 1) ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  have hdenom : 1 - (ψ / φ) ^ (n + 1) ≠ 0 := by
    intro hzero
    have hdiff : φ ^ (n + 1) - ψ ^ (n + 1) = 0 := by
      rw [div_pow, one_sub_div hphi_pow] at hzero
      exact (div_eq_zero_iff.mp hzero).resolve_right hphi_pow
    have hfpos : (0 : ℝ) < fibSeq n := Nat.cast_pos.mpr (fibSeq_pos n)
    rw [hfn, hdiff, zero_div] at hfpos
    exact lt_irrefl 0 hfpos
  rw [hfn, hfn1, div_pow, div_div_div_cancel_right₀ (by positivity)]
  field_simp [hphi_pow, hdenom]
  ring

private lemma tendsto_fibSeq_pred_div :
    Filter.Tendsto (fun n ↦ (fibSeq (n - 1) : ℝ) / fibSeq n)
      Filter.atTop (nhds Real.goldenRatio⁻¹) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  simpa using tendsto_fibSeq_succ_div.inv₀ Real.goldenRatio_ne_zero

/-- Asymptotic average water capacity on $\mathcal{B}_n$:
$\frac{1}{n f_n} \sum_{k=1}^n k w(n, k) \to \frac{1}{\sqrt{5}}$ as $n \to \infty$. -/
theorem tendsto_avgCap_div_n :
    Filter.Tendsto
      (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * w n k) / ((n : ℝ) * fibSeq n))
      Filter.atTop (nhds (1 / Real.sqrt 5)) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hinv_f : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / fibSeq n) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · exact Filter.Eventually.of_forall fun _ ↦ by positivity
    · refine (Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr (nat_le_fibSeq n))
  have hcoeff : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (5 * n))
      Filter.atTop (nhds (1 / 5)) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 + (1 : ℝ) / n) / 5)
        Filter.atTop (nhds ((1 + 0) / 5)) :=
      (tendsto_const_nhds.add hinv).div_const 5
    rw [add_zero] at h0
    refine h0.congr' ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hfib_sum : Filter.Tendsto
      (fun n ↦ (fibSeq (n + 1) : ℝ) / fibSeq n + (fibSeq (n - 1) : ℝ) / fibSeq n)
      Filter.atTop (nhds (Real.sqrt 5)) := by
    have hsum := tendsto_fibSeq_succ_div.add tendsto_fibSeq_pred_div
    rwa [Real.inv_goldenRatio, ← sub_eq_add_neg, Real.goldenRatio_sub_goldenConj] at hsum
  have hterm1 : Filter.Tendsto
      (fun n : ℕ ↦ (((n : ℝ) + 1) / (5 * n)) *
        ((fibSeq (n + 1) : ℝ) / fibSeq n + (fibSeq (n - 1) : ℝ) / fibSeq n))
      Filter.atTop (nhds (1 / Real.sqrt 5)) := by
    have hmul := hcoeff.mul hfib_sum
    have heq : (1 / 5 : ℝ) * Real.sqrt 5 = 1 / Real.sqrt 5 := by
      rw [one_div_mul_eq_div, div_eq_div_iff (by norm_num) (by positivity)]
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    rwa [heq] at hmul
  have hterm2 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (5 * n)) Filter.atTop (nhds 0) := by
    simpa [one_div, mul_inv, mul_comm] using (tendsto_const_nhds (x := (1 / 5 : ℝ))).mul hinv
  have hterm3 : Filter.Tendsto
      (fun n : ℕ ↦ (2 / (n : ℝ)) * ((fibSeq (n + 1) : ℝ) / fibSeq n)) Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / n) Filter.atTop (nhds (2 * 0)) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul hinv
    simpa using h2.mul tendsto_fibSeq_succ_div
  have hterm4 : Filter.Tendsto
      (fun n : ℕ ↦ (1 + (2 : ℝ) / n) * ((1 : ℝ) / fibSeq n)) Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun n : ℕ ↦ 1 + (2 : ℝ) / n) Filter.atTop (nhds (1 + 2 * 0)) := by
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv)
    simpa using h2.mul hinv_f
  have hcomb := ((hterm1.sub hterm2).sub hterm3).add hterm4
  rw [sub_zero, sub_zero, add_zero] at hcomb
  refine hcomb.congr' ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hsum := congrArg (Rat.cast (K := ℝ)) (sum_cap_eq_div_five n)
  have hL : (Nat.lucas (n + 1) : ℝ) = (fibSeq (n + 1) : ℝ) + (fibSeq (n - 1) : ℝ) := by
    exact_mod_cast lucas_eq_fibSeq_add (show 2 ≤ n + 1 by omega)
  push_cast at hsum
  dsimp only
  rw [hsum, hL]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : (fibSeq n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fibSeq_pos n).ne'
  field_simp [hn0, hf0]
  ring

end Papers.arxiv_2501_09931
