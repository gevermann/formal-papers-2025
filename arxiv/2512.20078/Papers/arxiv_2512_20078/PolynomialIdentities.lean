module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hyunseok Lee,
   Kyo-Shin Hwang, "Degenerate Euler- Seidel Method for degenerate Bernoulli, Euler, and
   Genocchi polynomials", arXiv:2512.20078 (v1), https://arxiv.org/abs/2512.20078. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20078.DegenerateEulerSeidel
public import Papers.arxiv_2512_20078.LowDegreeNumbers

/-!
# Shift Identities and Low-Index Euler--Seidel Matrices for Degenerate Polynomials

This module formalizes the polynomial shift identities (Theorems 3.3, 3.4, and 3.5) and all
explicit low-index entries of the three sample degenerate Euler--Seidel matrices printed in
Section 3 of `arXiv:2512.20078v1` for Carlitz degenerate Bernoulli, degenerate Euler, and
degenerate Genocchi polynomials.

## Main declarations

- `Papers.arxiv_2512_20078.thm_3_3`: degenerate Bernoulli shift identity
  $\beta_{n,\lambda}(x + 1 - \lambda) = n(x - \lambda)_{n-1,\lambda} +
  \beta_{n,\lambda}(x - \lambda)$
- `Papers.arxiv_2512_20078.thm_3_4`: degenerate Euler shift identity
  $\mathcal{E}_{n,\lambda}(x + 1 - \lambda) = 2(x - \lambda)_{n,\lambda} -
  \mathcal{E}_{n,\lambda}(x - \lambda)$
- `Papers.arxiv_2512_20078.thm_3_5`: degenerate Genocchi shift identity
  $\mathcal{G}_{n,\lambda}(x + 1 - \lambda) = 2n(x - \lambda)_{n-1,\lambda} -
  \mathcal{G}_{n,\lambda}(x - \lambda)$
- Explicit low-index degenerate Euler--Seidel matrix entries for degenerate Bernoulli, degenerate
  Euler, and degenerate Genocchi polynomials (`degenerateEulerSeidel_degenerateBernoulli_*`,
  `degenerateEulerSeidel_degenerateEuler_*`, `degenerateEulerSeidel_degenerateGenocchi_*`)

## Source correspondence

Source: `arXiv:2512.20078`
(`No.12_Degenerate_Euler-Seidel_matheod_for_degnerate_Bernoulli_and_Euler_polynomials.tex`,
`arXiv:2512.20078v1`):
- Equations `\eqref{32}`--`\eqref{36}` and Theorem 3.3:
  `degenerateEulerSeidel_degenerateBernoulli_eq_add`,
  `degenerateEulerSeidel_degenerateBernoulli_eq_sub`, `thm_3_3`, and the 6 printed entries of the
  degenerate Bernoulli Euler--Seidel matrix
- Equations `\eqref{37}`--`\eqref{42}` and Theorem 3.4:
  `degenerateEulerSeidel_degenerateEuler_eq_add`,
  `degenerateEulerSeidel_degenerateEuler_eq_sub`, `thm_3_4`, and the 6 printed entries of the
  degenerate Euler Euler--Seidel matrix in `\eqref{42}`
- Equations `\eqref{43}`--`\eqref{48}` and Theorem 3.5:
  `degenerateEulerSeidel_degenerateGenocchi_eq_add`,
  `degenerateEulerSeidel_degenerateGenocchi_eq_sub`, `thm_3_5`, and the 8 printed entries of the
  degenerate Genocchi Euler--Seidel matrix in `\eqref{48}`

## Formalization notes

- In the unnumbered matrix display following Theorem 3.3 (line 418), the $(2, 1)$ entry for the
  degenerate Bernoulli Euler--Seidel matrix is printed as
  $x^3 + \frac{1-3\lambda}{2}x^2 + \frac{6\lambda^2 - 5\lambda - 1}{2}x +
  \frac{4\lambda^3 - 3\lambda^2 - 1}{6}$;
  applying `\eqref{25}` yields the exact entry
  $x^3 + \frac{1-3\lambda}{2}x^2 + \frac{\lambda - 1}{2}x +
  \frac{3\lambda^3 - 10\lambda^2 + 9\lambda - 2}{12}$, proved in
  `degenerateEulerSeidel_degenerateBernoulli_two_one`.
- In Equation `\eqref{42}` (line 471), the $(2, 1)$ entry for the degenerate Euler Euler--Seidel
  matrix is printed as
  $x^3 + (\frac{1}{2} + \lambda)x^2 + (2\lambda^2 - 1)x -
  \frac{1}{4}(1 - 6\lambda + 2\lambda^2)$;
  applying `\eqref{25}` yields the exact entry
  $x^3 + (\frac{1}{2} - 3\lambda)x^2 + (2\lambda^2 - 1)x +
  \frac{-4\lambda^2 + 6\lambda - 1}{4}$,
  proved in `degenerateEulerSeidel_degenerateEuler_two_one`.
-/

public section

namespace Papers.arxiv_2512_20078

open Combinatorics Finset
open scoped PowerSeries

/-! ### Shift identities for degenerate Bernoulli, Euler, and Genocchi polynomials -/

section PolynomialIdentities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Final sequence of the degenerate Euler--Seidel matrix for initial sequence
$a_{0,n} = \beta_{n,\lambda}(x)$ evaluated as $\beta_{n,\lambda}(x + 1 - \lambda)$. -/
theorem degenerateEulerSeidel_degenerateBernoulli_eq_add (lam x : R) (n : ℕ) :
    degenerateEulerSeidel lam (fun k ↦ Bernoulli.degenerateBernoulli lam x k) n 0 =
      Bernoulli.degenerateBernoulli lam (x + 1 - lam) n := by
  have hseries :
      expGenSeries (fun k ↦
        degenerateEulerSeidel lam (fun m ↦ Bernoulli.degenerateBernoulli lam x m) k 0) =
      PowerSeries.degenerateBernoulliSeries lam (x + 1 - lam) := by
    have ha : expGenSeries (fun m ↦ Bernoulli.degenerateBernoulli lam x m) =
        PowerSeries.degenerateBernoulliSeries lam x := by
      ext m; simp [coeff_expGenSeries, Algebra.smul_def]
    rw [thm_3_2_formal, ha, mul_comm, show x + 1 - lam = x + (1 - lam) by ring,
      PowerSeries.degenerateBernoulliSeries_add]
  have hc := congr_arg (fun f ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n f) hseries
  rw [coeff_expGenSeries, Algebra.smul_def, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul,
    ← Bernoulli.degenerateBernoulli_def] at hc
  exact hc

/-- Final sequence of the degenerate Euler--Seidel matrix for initial sequence
$a_{0,n} = \beta_{n,\lambda}(x)$ evaluated as
$n(x - \lambda)_{n-1,\lambda} + \beta_{n,\lambda}(x - \lambda)$. -/
theorem degenerateEulerSeidel_degenerateBernoulli_eq_sub (lam x : R) (n : ℕ) :
    degenerateEulerSeidel lam (fun k ↦ Bernoulli.degenerateBernoulli lam x k) n 0 =
      (n : R) * degenerateDescFactorial lam (x - lam) (n - 1) +
        Bernoulli.degenerateBernoulli lam (x - lam) n := by
  have hsplit : PowerSeries.degExp lam (1 - lam) =
      ((PowerSeries.degExp lam 1 - 1) + 1) * PowerSeries.degExp lam (-lam) := by
    rw [sub_add_cancel, ← PowerSeries.degExp_add, show (1 : R) + -lam = 1 - lam by ring]
  have hseries :
      expGenSeries (fun k ↦
        degenerateEulerSeidel lam (fun m ↦ Bernoulli.degenerateBernoulli lam x m) k 0) =
      PowerSeries.X * PowerSeries.degExp lam (x - lam) +
        PowerSeries.degenerateBernoulliSeries lam (x - lam) := by
    have ha : expGenSeries (fun m ↦ Bernoulli.degenerateBernoulli lam x m) =
        PowerSeries.degenerateBernoulliSeries lam x := by
      ext m; simp [coeff_expGenSeries, Algebra.smul_def]
    rw [thm_3_2_formal, ha, hsplit, show x - lam = x + -lam by ring]
    calc
      ((PowerSeries.degExp lam 1 - 1 + 1) * PowerSeries.degExp lam (-lam)) *
          PowerSeries.degenerateBernoulliSeries lam x
          = (PowerSeries.degenerateBernoulliSeries lam x * (PowerSeries.degExp lam 1 - 1)) *
              PowerSeries.degExp lam (-lam) +
            PowerSeries.degenerateBernoulliSeries lam x * PowerSeries.degExp lam (-lam) := by ring
      _ = (PowerSeries.X * PowerSeries.degExp lam x) * PowerSeries.degExp lam (-lam) +
            PowerSeries.degenerateBernoulliSeries lam (x + -lam) := by
          rw [PowerSeries.degenerateBernoulliSeries_mul_degExp_sub_one,
            PowerSeries.degenerateBernoulliSeries_add]
      _ = PowerSeries.X * PowerSeries.degExp lam (x + -lam) +
            PowerSeries.degenerateBernoulliSeries lam (x + -lam) := by
          rw [mul_assoc, ← PowerSeries.degExp_add]
  have hc := congr_arg (fun f ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n f) hseries
  rw [coeff_expGenSeries, Algebra.smul_def, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul,
    map_add, mul_add, ← Bernoulli.degenerateBernoulli_def] at hc
  rw [hc]
  congr 1
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_degExp, Algebra.smul_def,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, map_mul, mul_assoc,
      ← mul_assoc (algebraMap ℚ R (m.factorial : ℚ)), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one, one_mul,
      map_add, map_natCast, map_one, Nat.add_sub_cancel, Nat.cast_add_one]

/-- Shift identity for Carlitz degenerate Bernoulli polynomials:
$\beta_{n,\lambda}(x + 1 - \lambda) = n(x - \lambda)_{n-1,\lambda} +
\beta_{n,\lambda}(x - \lambda)$. -/
theorem thm_3_3 (lam x : R) (n : ℕ) :
    Bernoulli.degenerateBernoulli lam (x + 1 - lam) n =
      (n : R) * degenerateDescFactorial lam (x - lam) (n - 1) +
        Bernoulli.degenerateBernoulli lam (x - lam) n :=
  (degenerateEulerSeidel_degenerateBernoulli_eq_add lam x n).symm.trans
    (degenerateEulerSeidel_degenerateBernoulli_eq_sub lam x n)

/-- Final sequence of the degenerate Euler--Seidel matrix for initial sequence
$a_{0,n} = \mathcal{E}_{n,\lambda}(x)$ evaluated as $\mathcal{E}_{n,\lambda}(x + 1 - \lambda)$. -/
theorem degenerateEulerSeidel_degenerateEuler_eq_add (lam x : R) (n : ℕ) :
    degenerateEulerSeidel lam (fun k ↦ (Polynomial.degenerateEuler lam k).eval x) n 0 =
      (Polynomial.degenerateEuler lam n).eval (x + 1 - lam) := by
  have hseries :
      expGenSeries (fun k ↦
        degenerateEulerSeidel lam
          (fun m ↦ (Polynomial.degenerateEuler lam m).eval x) k 0) =
      PowerSeries.degenerateEulerPoly lam (x + 1 - lam) := by
    have ha : expGenSeries (fun m ↦ (Polynomial.degenerateEuler lam m).eval x) =
        PowerSeries.degenerateEulerPoly lam x := by
      ext m; simp [coeff_expGenSeries, PowerSeries.coeff_degenerateEulerPoly]
    rw [thm_3_2_formal, ha, mul_comm, show x + 1 - lam = x + (1 - lam) by ring,
      degenerateEulerPoly_add]
  have hc := congr_arg (fun f ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n f) hseries
  rw [coeff_expGenSeries, Algebra.smul_def, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul,
    map_natCast (algebraMap ℚ R) n.factorial,
    PowerSeries.factorial_mul_coeff_degenerateEulerPoly] at hc
  exact hc

/-- Final sequence of the degenerate Euler--Seidel matrix for initial sequence
$a_{0,n} = \mathcal{E}_{n,\lambda}(x)$ evaluated as
$2(x - \lambda)_{n,\lambda} - \mathcal{E}_{n,\lambda}(x - \lambda)$. -/
theorem degenerateEulerSeidel_degenerateEuler_eq_sub (lam x : R) (n : ℕ) :
    degenerateEulerSeidel lam (fun k ↦ (Polynomial.degenerateEuler lam k).eval x) n 0 =
      2 * degenerateDescFactorial lam (x - lam) n -
        (Polynomial.degenerateEuler lam n).eval (x - lam) := by
  have hsplit : PowerSeries.degExp lam (1 - lam) =
      ((PowerSeries.degExp lam 1 + 1) - 1) * PowerSeries.degExp lam (-lam) := by
    rw [add_sub_cancel_right, ← PowerSeries.degExp_add, show (1 : R) + -lam = 1 - lam by ring]
  have hseries :
      expGenSeries (fun k ↦
        degenerateEulerSeidel lam
          (fun m ↦ (Polynomial.degenerateEuler lam m).eval x) k 0) =
      (2 : R⟦X⟧) * PowerSeries.degExp lam (x - lam) -
        PowerSeries.degenerateEulerPoly lam (x - lam) := by
    have ha : expGenSeries (fun m ↦ (Polynomial.degenerateEuler lam m).eval x) =
        PowerSeries.degenerateEulerPoly lam x := by
      ext m; simp [coeff_expGenSeries, PowerSeries.coeff_degenerateEulerPoly]
    rw [thm_3_2_formal, ha, hsplit, show x - lam = x + -lam by ring]
    calc
      (((PowerSeries.degExp lam 1 + 1) - 1) * PowerSeries.degExp lam (-lam)) *
          PowerSeries.degenerateEulerPoly lam x
          = ((PowerSeries.degExp lam 1 + 1) * PowerSeries.degenerateEulerPoly lam x) *
              PowerSeries.degExp lam (-lam) -
            PowerSeries.degenerateEulerPoly lam x * PowerSeries.degExp lam (-lam) := by ring
      _ = ((2 : R⟦X⟧) * PowerSeries.degExp lam x) * PowerSeries.degExp lam (-lam) -
            PowerSeries.degenerateEulerPoly lam (x + -lam) := by
          rw [PowerSeries.degExp_add_one_mul_degenerateEulerPoly, degenerateEulerPoly_add]
      _ = (2 : R⟦X⟧) * PowerSeries.degExp lam (x + -lam) -
            PowerSeries.degenerateEulerPoly lam (x + -lam) := by
          rw [mul_assoc, ← PowerSeries.degExp_add]
  have hc := congr_arg (fun f ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n f) hseries
  rw [coeff_expGenSeries, Algebra.smul_def, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul,
    map_sub, mul_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_degExp, Algebra.smul_def,
    mul_left_comm (algebraMap ℚ R (n.factorial : ℚ)) 2,
    ← mul_assoc (algebraMap ℚ R (n.factorial : ℚ)), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul,
    map_natCast (algebraMap ℚ R) n.factorial,
    PowerSeries.factorial_mul_coeff_degenerateEulerPoly] at hc
  exact hc

/-- Shift identity for degenerate Euler polynomials:
$\mathcal{E}_{n,\lambda}(x + 1 - \lambda) = 2(x - \lambda)_{n,\lambda} -
\mathcal{E}_{n,\lambda}(x - \lambda)$. -/
theorem thm_3_4 (lam x : R) (n : ℕ) :
    (Polynomial.degenerateEuler lam n).eval (x + 1 - lam) =
      2 * degenerateDescFactorial lam (x - lam) n -
        (Polynomial.degenerateEuler lam n).eval (x - lam) :=
  (degenerateEulerSeidel_degenerateEuler_eq_add lam x n).symm.trans
    (degenerateEulerSeidel_degenerateEuler_eq_sub lam x n)

/-- Final sequence of the degenerate Euler--Seidel matrix for initial sequence
$a_{0,n} = \mathcal{G}_{n,\lambda}(x)$ evaluated as $\mathcal{G}_{n,\lambda}(x + 1 - \lambda)$. -/
theorem degenerateEulerSeidel_degenerateGenocchi_eq_add (lam x : R) (n : ℕ) :
    degenerateEulerSeidel lam (fun k ↦ degenerateGenocchi lam x k) n 0 =
      degenerateGenocchi lam (x + 1 - lam) n := by
  have hseries :
      expGenSeries (fun k ↦
        degenerateEulerSeidel lam (fun m ↦ degenerateGenocchi lam x m) k 0) =
      degenerateGenocchiSeries lam (x + 1 - lam) := by
    have ha : expGenSeries (fun m ↦ degenerateGenocchi lam x m) =
        degenerateGenocchiSeries lam x := by
      ext m; simp [coeff_expGenSeries, Algebra.smul_def]
    rw [thm_3_2_formal, ha, mul_comm, show x + 1 - lam = x + (1 - lam) by ring,
      degenerateGenocchiSeries_add]
  have hc := congr_arg (fun f ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n f) hseries
  rw [coeff_expGenSeries, Algebra.smul_def, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul,
    ← degenerateGenocchi_def] at hc
  exact hc

/-- Final sequence of the degenerate Euler--Seidel matrix for initial sequence
$a_{0,n} = \mathcal{G}_{n,\lambda}(x)$ evaluated as
$2n(x - \lambda)_{n-1,\lambda} - \mathcal{G}_{n,\lambda}(x - \lambda)$. -/
theorem degenerateEulerSeidel_degenerateGenocchi_eq_sub (lam x : R) (n : ℕ) :
    degenerateEulerSeidel lam (fun k ↦ degenerateGenocchi lam x k) n 0 =
      2 * (n : R) * degenerateDescFactorial lam (x - lam) (n - 1) -
        degenerateGenocchi lam (x - lam) n := by
  have hsplit : PowerSeries.degExp lam (1 - lam) =
      ((PowerSeries.degExp lam 1 + 1) - 1) * PowerSeries.degExp lam (-lam) := by
    rw [add_sub_cancel_right, ← PowerSeries.degExp_add, show (1 : R) + -lam = 1 - lam by ring]
  have hseries :
      expGenSeries (fun k ↦
        degenerateEulerSeidel lam (fun m ↦ degenerateGenocchi lam x m) k 0) =
      (2 : R⟦X⟧) * PowerSeries.X * PowerSeries.degExp lam (x - lam) -
        degenerateGenocchiSeries lam (x - lam) := by
    have ha : expGenSeries (fun m ↦ degenerateGenocchi lam x m) =
        degenerateGenocchiSeries lam x := by
      ext m; simp [coeff_expGenSeries, Algebra.smul_def]
    rw [thm_3_2_formal, ha, hsplit, show x - lam = x + -lam by ring]
    calc
      (((PowerSeries.degExp lam 1 + 1) - 1) * PowerSeries.degExp lam (-lam)) *
          degenerateGenocchiSeries lam x
          = ((PowerSeries.degExp lam 1 + 1) * degenerateGenocchiSeries lam x) *
              PowerSeries.degExp lam (-lam) -
            degenerateGenocchiSeries lam x * PowerSeries.degExp lam (-lam) := by ring
      _ = ((2 : R⟦X⟧) * PowerSeries.X * PowerSeries.degExp lam x) * PowerSeries.degExp lam (-lam) -
            degenerateGenocchiSeries lam (x + -lam) := by
          rw [degExp_add_one_mul_degenerateGenocchiSeries, degenerateGenocchiSeries_add]
      _ = (2 : R⟦X⟧) * PowerSeries.X * PowerSeries.degExp lam (x + -lam) -
            degenerateGenocchiSeries lam (x + -lam) := by
          rw [mul_assoc ((2 : R⟦X⟧) * PowerSeries.X), ← PowerSeries.degExp_add]
  have hc := congr_arg (fun f ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n f) hseries
  rw [coeff_expGenSeries, Algebra.smul_def, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul,
    map_sub, mul_sub, ← degenerateGenocchi_def] at hc
  rw [hc]
  congr 1
  cases n with
  | zero => simp
  | succ m =>
    rw [mul_assoc (2 : R⟦X⟧), PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_degExp, Algebra.smul_def, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add_one, map_mul, mul_assoc (algebraMap ℚ R (↑m + 1)),
      mul_left_comm (algebraMap ℚ R (m.factorial : ℚ)) 2,
      mul_left_comm (algebraMap ℚ R (↑m + 1)) 2,
      ← mul_assoc (algebraMap ℚ R (m.factorial : ℚ)), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one, one_mul,
      map_add, map_natCast, map_one, Nat.add_sub_cancel]
    push_cast
    ring

/-- Shift identity for degenerate Genocchi polynomials:
$\mathcal{G}_{n,\lambda}(x + 1 - \lambda) = 2n(x - \lambda)_{n-1,\lambda} -
\mathcal{G}_{n,\lambda}(x - \lambda)$. -/
theorem thm_3_5 (lam x : R) (n : ℕ) :
    degenerateGenocchi lam (x + 1 - lam) n =
      2 * (n : R) * degenerateDescFactorial lam (x - lam) (n - 1) -
        degenerateGenocchi lam (x - lam) n :=
  (degenerateEulerSeidel_degenerateGenocchi_eq_add lam x n).symm.trans
    (degenerateEulerSeidel_degenerateGenocchi_eq_sub lam x n)

end PolynomialIdentities

/-! ### Explicit low-index degenerate Euler--Seidel matrix entries -/

section MatrixExamples

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private lemma degenerateEulerSeidel_two_one_eq (lam : R) (a : ℕ → R) :
    degenerateEulerSeidel lam a 2 1 =
      a 3 + 2 * a 2 + (1 - lam) * a 1 := by
  simp only [degenerateEulerSeidel_succ, degenerateEulerSeidel_zero]
  ring

/-- The $(0, 0)$ entry of the degenerate Euler--Seidel matrix for degenerate Bernoulli polynomials:
$1$. -/
theorem degenerateEulerSeidel_degenerateBernoulli_zero_zero (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ Bernoulli.degenerateBernoulli lam x k) 0 0 = 1 := by
  simp [degenerateEulerSeidel_zero, Bernoulli.degenerateBernoulli_zero]

/-- The $(0, 1)$ entry of the degenerate Euler--Seidel matrix for degenerate Bernoulli polynomials:
$x - \frac{1 - \lambda}{2}$. -/
theorem degenerateEulerSeidel_degenerateBernoulli_zero_one (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ Bernoulli.degenerateBernoulli lam x k) 0 1 =
      x - algebraMap ℚ R (1 / 2) * (1 - lam) := by
  rw [degenerateEulerSeidel_zero, Bernoulli.degenerateBernoulli_one]
  ring

/-- The $(1, 0)$ entry of the degenerate Euler--Seidel matrix for degenerate Bernoulli polynomials:
$x + \frac{1 - \lambda}{2}$. -/
theorem degenerateEulerSeidel_degenerateBernoulli_one_zero (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ Bernoulli.degenerateBernoulli lam x k) 1 0 =
      x + algebraMap ℚ R (1 / 2) * (1 - lam) := by
  rw [degenerateEulerSeidel_succ, degenerateEulerSeidel_degenerateBernoulli_zero_zero,
    degenerateEulerSeidel_degenerateBernoulli_zero_one]
  have h2_1 : (2 : R) * algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  push_cast
  linear_combination (lam - 1) * h2_1

/-- The $(1, 1)$ entry of the degenerate Euler--Seidel matrix for degenerate Bernoulli polynomials:
$x^2 - \frac{\lambda^2 - 3\lambda + 2}{6}$. -/
theorem degenerateEulerSeidel_degenerateBernoulli_one_one (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ Bernoulli.degenerateBernoulli lam x k) 1 1 =
      x ^ 2 - algebraMap ℚ R (1 / 6) * (lam ^ 2 - 3 * lam + 2) := by
  rw [degenerateEulerSeidel_succ, degenerateEulerSeidel_degenerateBernoulli_zero_one,
    degenerateEulerSeidel_zero, Bernoulli.degenerateBernoulli_eq_sum_choose]
  have h2_1 : (2 : R) * algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have h12 : algebraMap ℚ R (1 / 2 : ℚ) = 3 * algebraMap ℚ R (1 / 6 : ℚ) := by
    rw [← map_ofNat (algebraMap ℚ R) 3, ← map_mul]; congr 1; norm_num
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
    Nat.cast_one, Nat.sub_zero, Nat.sub_self,
    degenerateDescFactorial_succ, degenerateDescFactorial_zero,
    Bernoulli.degenerateBernoulliNum_zero, Bernoulli.degenerateBernoulliNum_one,
    one_div, zero_add, one_mul, mul_one]
  rw [Bernoulli.degenerateBernoulliNum_two]
  norm_num [Nat.choose]
  have hx : 2 * x * (algebraMap ℚ R (1 / 2 : ℚ) * (lam - 1)) = x * (lam - 1) := by
    linear_combination (x * (lam - 1)) * h2_1
  rw [hx, h12]
  ring

/-- The $(2, 0)$ entry of the degenerate Euler--Seidel matrix for degenerate Bernoulli polynomials:
$x^2 + (1 - 2\lambda)x + \frac{1 - 6\lambda + 5\lambda^2}{6}$. -/
theorem degenerateEulerSeidel_degenerateBernoulli_two_zero (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ Bernoulli.degenerateBernoulli lam x k) 2 0 =
      x ^ 2 + (1 - 2 * lam) * x + algebraMap ℚ R (1 / 6) * (1 - 6 * lam + 5 * lam ^ 2) := by
  rw [degenerateEulerSeidel_succ, degenerateEulerSeidel_degenerateBernoulli_one_zero,
    degenerateEulerSeidel_degenerateBernoulli_one_one]
  have h12 : algebraMap ℚ R (1 / 2 : ℚ) = 3 * algebraMap ℚ R (1 / 6 : ℚ) := by
    rw [← map_ofNat (algebraMap ℚ R) 3, ← map_mul]; congr 1; norm_num
  push_cast
  rw [h12]
  ring

/-- The $(2, 1)$ entry of the degenerate Euler--Seidel matrix for degenerate Bernoulli polynomials:
$x^3 + \frac{1 - 3\lambda}{2}x^2 + \frac{\lambda - 1}{2}x +
\frac{3\lambda^3 - 10\lambda^2 + 9\lambda - 2}{12}$. -/
theorem degenerateEulerSeidel_degenerateBernoulli_two_one (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ Bernoulli.degenerateBernoulli lam x k) 2 1 =
      x ^ 3 + algebraMap ℚ R (1 / 2) * (1 - 3 * lam) * x ^ 2 +
        algebraMap ℚ R (1 / 2) * (lam - 1) * x +
        algebraMap ℚ R (1 / 12) * (3 * lam ^ 3 - 10 * lam ^ 2 + 9 * lam - 2) := by
  rw [degenerateEulerSeidel_two_one_eq]
  have h12_1 : (12 : R) * algebraMap ℚ R (1 / 12 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 12, ← map_mul]; norm_num
  have h12 : algebraMap ℚ R (1 / 2 : ℚ) = 6 * algebraMap ℚ R (1 / 12 : ℚ) := by
    rw [← map_ofNat (algebraMap ℚ R) 6, ← map_mul]; congr 1; norm_num
  have h16 : algebraMap ℚ R (1 / 6 : ℚ) = 2 * algebraMap ℚ R (1 / 12 : ℚ) := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; congr 1; norm_num
  have h14 : algebraMap ℚ R (1 / 4 : ℚ) = 3 * algebraMap ℚ R (1 / 12 : ℚ) := by
    rw [← map_ofNat (algebraMap ℚ R) 3, ← map_mul]; congr 1; norm_num
  simp only [Bernoulli.degenerateBernoulli_eq_sum_choose, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right, Nat.cast_one,
    Nat.sub_zero, Nat.sub_self,
    degenerateDescFactorial_succ, degenerateDescFactorial_zero,
    Bernoulli.degenerateBernoulliNum_zero, Bernoulli.degenerateBernoulliNum_one,
    Bernoulli.degenerateBernoulliNum_two, degenerateBernoulliNum_three, one_div,
    zero_add, one_mul, mul_one]
  norm_num [Nat.choose]
  rw [h12, h16, h14]
  linear_combination
    (-2 * x ^ 2 + 3 * x ^ 2 * lam - x - 2 * x * lam ^ 2 + 3 * x * lam) * h12_1

/-- The $(0, 0)$ entry of the degenerate Euler--Seidel matrix for degenerate Euler polynomials:
$1$. -/
theorem degenerateEulerSeidel_degenerateEuler_zero_zero (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ (Polynomial.degenerateEuler lam k).eval x) 0 0 = 1 := by
  simp [degenerateEulerSeidel_zero, Polynomial.degenerateEuler_zero, Polynomial.eval_one]

/-- The $(0, 1)$ entry of the degenerate Euler--Seidel matrix for degenerate Euler polynomials:
$x - \frac{1}{2}$. -/
theorem degenerateEulerSeidel_degenerateEuler_zero_one (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ (Polynomial.degenerateEuler lam k).eval x) 0 1 =
      x - algebraMap ℚ R (1 / 2) := by
  rw [degenerateEulerSeidel_zero, eval_degenerateEuler_eq_sum_choose]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
    Nat.cast_one, Nat.sub_zero, Nat.sub_self,
    degenerateDescFactorial_succ, degenerateDescFactorial_zero,
    Bernoulli.degenerateEulerNumber_zero, Bernoulli.degenerateEulerNumber_one,
    one_div, zero_add, one_mul, mul_one]
  norm_num [Nat.choose]
  ring

/-- The $(1, 0)$ entry of the degenerate Euler--Seidel matrix for degenerate Euler polynomials:
$x + \frac{1}{2} - \lambda$. -/
theorem degenerateEulerSeidel_degenerateEuler_one_zero (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ (Polynomial.degenerateEuler lam k).eval x) 1 0 =
      x + algebraMap ℚ R (1 / 2) - lam := by
  rw [degenerateEulerSeidel_succ, degenerateEulerSeidel_degenerateEuler_zero_zero,
    degenerateEulerSeidel_degenerateEuler_zero_one]
  have h2_1 : (2 : R) * algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  push_cast
  linear_combination (-1 : R) * h2_1

/-- The $(1, 1)$ entry of the degenerate Euler--Seidel matrix for degenerate Euler polynomials:
$x^2 - \lambda x + \frac{\lambda - 1}{2}$. -/
theorem degenerateEulerSeidel_degenerateEuler_one_one (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ (Polynomial.degenerateEuler lam k).eval x) 1 1 =
      x ^ 2 - lam * x + algebraMap ℚ R (1 / 2) * (lam - 1) := by
  rw [degenerateEulerSeidel_succ, degenerateEulerSeidel_degenerateEuler_zero_one,
    degenerateEulerSeidel_zero, eval_degenerateEuler_eq_sum_choose]
  have h2_1 : (2 : R) * algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
    Nat.cast_one, Nat.sub_zero, Nat.sub_self,
    degenerateDescFactorial_succ, degenerateDescFactorial_zero,
    Bernoulli.degenerateEulerNumber_zero, Bernoulli.degenerateEulerNumber_one,
    one_div, zero_add, one_mul, mul_one]
  rw [Bernoulli.degenerateEulerNumber_two]
  norm_num [Nat.choose]
  linear_combination (-x) * h2_1

/-- The $(2, 0)$ entry of the degenerate Euler--Seidel matrix for degenerate Euler polynomials:
$x^2 + (1 - 3\lambda)x + \frac{4\lambda^2 - 3\lambda}{2}$. -/
theorem degenerateEulerSeidel_degenerateEuler_two_zero (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ (Polynomial.degenerateEuler lam k).eval x) 2 0 =
      x ^ 2 + (1 - 3 * lam) * x + algebraMap ℚ R (1 / 2) * (4 * lam ^ 2 - 3 * lam) := by
  rw [degenerateEulerSeidel_succ, degenerateEulerSeidel_degenerateEuler_one_zero,
    degenerateEulerSeidel_degenerateEuler_one_one]
  have h2_1 : (2 : R) * algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  push_cast
  linear_combination (-2 * lam ^ 2 + lam) * h2_1

/-- The $(2, 1)$ entry of the degenerate Euler--Seidel matrix for degenerate Euler polynomials:
$x^3 + \left(\frac{1}{2} - 3\lambda\right)x^2 + (2\lambda^2 - 1)x +
\frac{-4\lambda^2 + 6\lambda - 1}{4}$. -/
theorem degenerateEulerSeidel_degenerateEuler_two_one (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ (Polynomial.degenerateEuler lam k).eval x) 2 1 =
      x ^ 3 + (algebraMap ℚ R (1 / 2) - 3 * lam) * x ^ 2 + (2 * lam ^ 2 - 1) * x +
        algebraMap ℚ R (1 / 4) * (-4 * lam ^ 2 + 6 * lam - 1) := by
  rw [degenerateEulerSeidel_two_one_eq]
  have h4_1 : (4 : R) * algebraMap ℚ R (1 / 4 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 4, ← map_mul]; norm_num
  have h12 : algebraMap ℚ R (1 / 2 : ℚ) = 2 * algebraMap ℚ R (1 / 4 : ℚ) := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; congr 1; norm_num
  simp only [eval_degenerateEuler_eq_sum_choose, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right, Nat.cast_one,
    Nat.sub_zero, Nat.sub_self,
    degenerateDescFactorial_succ, degenerateDescFactorial_zero,
    Bernoulli.degenerateEulerNumber_zero, Bernoulli.degenerateEulerNumber_one,
    Bernoulli.degenerateEulerNumber_two, degenerateEulerNumber_three,
    one_div, zero_add, one_mul, mul_one]
  norm_num [Nat.choose]
  rw [h12]
  linear_combination (-2 * x + 3 * x * lam - 2 * x ^ 2 + lam ^ 2) * h4_1

/-- The $(0, 0)$ entry of the degenerate Euler--Seidel matrix for degenerate Genocchi polynomials:
$0$. -/
theorem degenerateEulerSeidel_degenerateGenocchi_zero_zero (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ degenerateGenocchi lam x k) 0 0 = 0 := by
  simp [degenerateEulerSeidel_zero, degenerateGenocchi_zero]

/-- The $(0, 1)$ entry of the degenerate Euler--Seidel matrix for degenerate Genocchi polynomials:
$1$. -/
theorem degenerateEulerSeidel_degenerateGenocchi_zero_one (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ degenerateGenocchi lam x k) 0 1 = 1 := by
  rw [degenerateEulerSeidel_zero, degenerateGenocchi_succ_eq_mul_degenerateEuler,
    Polynomial.degenerateEuler_zero, Polynomial.eval_one]
  norm_num

/-- The $(0, 2)$ entry of the degenerate Euler--Seidel matrix for degenerate Genocchi polynomials:
$2x - 1$. -/
theorem degenerateEulerSeidel_degenerateGenocchi_zero_two (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ degenerateGenocchi lam x k) 0 2 = 2 * x - 1 := by
  rw [degenerateEulerSeidel_zero, show (2 : ℕ) = 1 + 1 from rfl,
    degenerateGenocchi_succ_eq_mul_degenerateEuler,
    ← degenerateEulerSeidel_zero lam (fun k ↦ (Polynomial.degenerateEuler lam k).eval x) 1,
    degenerateEulerSeidel_degenerateEuler_zero_one]
  have h2_1 : (2 : R) * algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  push_cast
  linear_combination (-1 : R) * h2_1

/-- The $(1, 0)$ entry of the degenerate Euler--Seidel matrix for degenerate Genocchi polynomials:
$1$. -/
theorem degenerateEulerSeidel_degenerateGenocchi_one_zero (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ degenerateGenocchi lam x k) 1 0 = 1 := by
  rw [degenerateEulerSeidel_succ, degenerateEulerSeidel_degenerateGenocchi_zero_zero,
    degenerateEulerSeidel_degenerateGenocchi_zero_one]
  ring

/-- The $(1, 1)$ entry of the degenerate Euler--Seidel matrix for degenerate Genocchi polynomials:
$2x$. -/
theorem degenerateEulerSeidel_degenerateGenocchi_one_one (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ degenerateGenocchi lam x k) 1 1 = 2 * x := by
  rw [degenerateEulerSeidel_succ, degenerateEulerSeidel_degenerateGenocchi_zero_one,
    degenerateEulerSeidel_degenerateGenocchi_zero_two]
  ring

/-- The $(2, 0)$ entry of the degenerate Euler--Seidel matrix for degenerate Genocchi polynomials:
$2x + 1 - 2\lambda$. -/
theorem degenerateEulerSeidel_degenerateGenocchi_two_zero (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ degenerateGenocchi lam x k) 2 0 =
      2 * x + 1 - 2 * lam := by
  rw [degenerateEulerSeidel_succ, degenerateEulerSeidel_degenerateGenocchi_one_zero,
    degenerateEulerSeidel_degenerateGenocchi_one_one]
  push_cast
  ring

/-- The $(2, 1)$ entry of the degenerate Euler--Seidel matrix for degenerate Genocchi polynomials:
$3x^2 + (1 - 3\lambda)x - 1 + \frac{1}{2}\lambda$. -/
theorem degenerateEulerSeidel_degenerateGenocchi_two_one (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ degenerateGenocchi lam x k) 2 1 =
      3 * x ^ 2 + (1 - 3 * lam) * x - 1 + algebraMap ℚ R (1 / 2) * lam := by
  rw [degenerateEulerSeidel_two_one_eq]
  have h2_1 : (2 : R) * algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have h32 : algebraMap ℚ R (3 / 2 : ℚ) = 3 * algebraMap ℚ R (1 / 2 : ℚ) := by
    rw [← map_ofNat (algebraMap ℚ R) 3, ← map_mul]; congr 1; norm_num
  simp only [degenerateGenocchi_eq_sum_choose, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right, Nat.cast_one,
    Nat.sub_zero, Nat.sub_self,
    degenerateDescFactorial_succ, degenerateDescFactorial_zero,
    degenerateGenocchiNum_zero, degenerateGenocchiNum_one, degenerateGenocchiNum_two,
    degenerateGenocchiNum_three, one_div, zero_add, add_zero, mul_zero, zero_mul, one_mul, mul_one]
  norm_num [Nat.choose]
  rw [h32]
  linear_combination lam * h2_1

/-- The $(3, 0)$ entry of the degenerate Euler--Seidel matrix for degenerate Genocchi polynomials:
$3x^2 + 3(1 - 3\lambda)x + 6\lambda^2 - \frac{9}{2}\lambda$. -/
theorem degenerateEulerSeidel_degenerateGenocchi_three_zero (lam x : R) :
    degenerateEulerSeidel lam (fun k ↦ degenerateGenocchi lam x k) 3 0 =
      3 * x ^ 2 + 3 * (1 - 3 * lam) * x + 6 * lam ^ 2 - algebraMap ℚ R (9 / 2) * lam := by
  rw [degenerateEulerSeidel_degenerateGenocchi_eq_add, degenerateGenocchi_eq_sum_choose]
  have h2_1 : (2 : R) * algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have h32 : algebraMap ℚ R (3 / 2 : ℚ) = 3 * algebraMap ℚ R (1 / 2 : ℚ) := by
    rw [← map_ofNat (algebraMap ℚ R) 3, ← map_mul]; congr 1; norm_num
  have h92 : algebraMap ℚ R (9 / 2 : ℚ) = 9 * algebraMap ℚ R (1 / 2 : ℚ) := by
    rw [← map_ofNat (algebraMap ℚ R) 9, ← map_mul]; congr 1; norm_num
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
    Nat.cast_one, Nat.sub_zero, Nat.sub_self,
    degenerateDescFactorial_succ, degenerateDescFactorial_zero,
    degenerateGenocchiNum_zero, degenerateGenocchiNum_one, degenerateGenocchiNum_two,
    degenerateGenocchiNum_three, zero_add, add_zero, mul_zero, zero_mul, one_mul, mul_one]
  norm_num [Nat.choose]
  rw [h32, h92]
  linear_combination (6 * lam) * h2_1

end MatrixExamples

end Papers.arxiv_2512_20078
