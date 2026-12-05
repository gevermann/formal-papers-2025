module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragan Stankov, "Approximation of the
   number of nonunimodular zeros of a self-reciprocal polynomial", arXiv:2509.01015,
   https://arxiv.org/abs/2509.01015. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Reverse
public import PaperLib.Analysis.MvPolynomial.TorusGelfond.MahlerMeasure
public import Papers.arxiv_2509_01015.BivariatePoly

import PaperLib.NumberTheory.MahlerMeasure.BoydLawton
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.VecNotation

/-!
# Boyd–Mossinghoff Bivariate Families and Stankov's Shifted Family

This module formalizes the five Boyd–Mossinghoff families of bivariate polynomials quadratic in
`y`, Stankov's shifted family `P(k, m, x, y)`, its partial derivatives, switched `y`-degree,
bivariate reciprocity, concrete compiled examples and discrepancy witnesses between the two
conventions, and invariance of the bivariate Mahler measure under variable switching.

## Main declarations

* `polyP`, `polyQ`, `polyR`, `polyS`, `polyT` with `_def` and `eval_*` lemmas.
* `polyPStankov`, `aeval_shift_polyP`, `polyPStankov_one_eq_polyP`,
  `eval_polyPStankov_eq_eval_polyP`, `specializePow_polyPStankov_eq_polyP`.
* `pderiv_zero_polyPStankov`, `pderiv_one_polyPStankov`,
  `natDegree_toPolyY_switchVars_polyPStankov`, `isBivarReciprocal_polyPStankov`.
* Concrete `(2, 3)` and `(2, 1)` identities and discrepancy witnesses.
* `mahlerMeasure_switchVars`, `logMahlerMeasure_switchVars`, `mahlerMeasure_P23InvC`,
  `tendsto_mahlerMeasure_specializePow`, `tendsto_logMahlerMeasure_specializePow`,
  `tendsto_mahlerMeasure_specializePow_switchVars`,
  `limUnder_mahlerMeasure_specializePow_switchVars`.

## Source correspondence

* `ApproxMahlerCR.tex` (`arXiv:2509.01015`):
  * Section 1 (`\eqref{BLF}`, line 207): `tendsto_mahlerMeasure_specializePow`,
    `tendsto_logMahlerMeasure_specializePow`.
  * Section 2.1 (`\label{def:PQRST}` and examples after `\label{def:switch}`).
  * Section 2.2 (CAP-method formulas for `P(k, m, x, y)`, `Px`, `Py`, and degree `2k + m - 3`).
  * Section 3 (line 662, invariance of the bivariate Mahler measure and its Boyd–Lawton limit under
    variable switching).
-/

public section

namespace Papers.arxiv_2509_01015

open Filter Finset Topology
open scoped Polynomial
open MvPolynomial (X C)

section BoydMossinghoff

/-- The Boyd–Mossinghoff family `P_{a,b}(x, y)`, quadratic in `y`. -/
noncomputable def polyP (a b : ℕ) : MvPolynomial (Fin 2) ℤ :=
  X 0 ^ (a - b) * ((∑ j ∈ range a, X 0 ^ j) + (∑ j ∈ range b, X 0 ^ j) * X 1) +
    X 0 ^ (b - a) * (∑ j ∈ range a, X 0 ^ j) * X 1 ^ 2

/-- Unfolding identity for `polyP`. -/
theorem polyP_def (a b : ℕ) :
    polyP a b = X 0 ^ (a - b) * ((∑ j ∈ range a, X 0 ^ j) + (∑ j ∈ range b, X 0 ^ j) * X 1) +
      X 0 ^ (b - a) * (∑ j ∈ range a, X 0 ^ j) * X 1 ^ 2 := by rfl

/-- Evaluation formula for `polyP`. -/
@[simp]
theorem eval_polyP (a b : ℕ) (x y : ℤ) :
    MvPolynomial.eval ![x, y] (polyP a b) =
      x ^ (a - b) * ((∑ j ∈ range a, x ^ j) + (∑ j ∈ range b, x ^ j) * y) +
        x ^ (b - a) * (∑ j ∈ range a, x ^ j) * y ^ 2 := by simp [polyP, map_sum]

/-- The Boyd–Mossinghoff family `Q_{a,b}(x, y)`, quadratic in `y`. -/
noncomputable def polyQ (a b : ℕ) : MvPolynomial (Fin 2) ℤ :=
  X 0 ^ (a - b) * (1 + X 0 ^ a + (1 + X 0 ^ b) * X 1) + X 0 ^ (b - a) * (1 + X 0 ^ a) * X 1 ^ 2

/-- Unfolding identity for `polyQ`. -/
theorem polyQ_def (a b : ℕ) :
    polyQ a b = X 0 ^ (a - b) * (1 + X 0 ^ a + (1 + X 0 ^ b) * X 1) +
      X 0 ^ (b - a) * (1 + X 0 ^ a) * X 1 ^ 2 := by rfl

/-- Evaluation formula for `polyQ`. -/
@[simp]
theorem eval_polyQ (a b : ℕ) (x y : ℤ) :
    MvPolynomial.eval ![x, y] (polyQ a b) =
      x ^ (a - b) * (1 + x ^ a + (1 + x ^ b) * y) + x ^ (b - a) * (1 + x ^ a) * y ^ 2 := by
  simp [polyQ]

/-- The Boyd–Mossinghoff family `R_{a,b}(x, y)`, quadratic in `y`. -/
noncomputable def polyR (a b : ℕ) : MvPolynomial (Fin 2) ℤ :=
  X 0 ^ (a - b) * (1 + X 0 ^ a + (1 - X 0 ^ b) * X 1) - X 0 ^ (b - a) * (1 + X 0 ^ a) * X 1 ^ 2

/-- Unfolding identity for `polyR`. -/
theorem polyR_def (a b : ℕ) :
    polyR a b = X 0 ^ (a - b) * (1 + X 0 ^ a + (1 - X 0 ^ b) * X 1) -
      X 0 ^ (b - a) * (1 + X 0 ^ a) * X 1 ^ 2 := by rfl

/-- Evaluation formula for `polyR`. -/
@[simp]
theorem eval_polyR (a b : ℕ) (x y : ℤ) :
    MvPolynomial.eval ![x, y] (polyR a b) =
      x ^ (a - b) * (1 + x ^ a + (1 - x ^ b) * y) - x ^ (b - a) * (1 + x ^ a) * y ^ 2 := by
  simp [polyR]

/-- The Boyd–Mossinghoff family `S_{a,b,ε}(x, y)`, quadratic in `y`. -/
noncomputable def polyS (a b : ℕ) (ε : ℤ) : MvPolynomial (Fin 2) ℤ :=
  1 + (X 0 ^ a + C ε) * (X 0 ^ b + C ε) * X 1 + X 0 ^ (a + b) * X 1 ^ 2

/-- Unfolding identity for `polyS`. -/
theorem polyS_def (a b : ℕ) (ε : ℤ) :
    polyS a b ε =
      1 + (X 0 ^ a + C ε) * (X 0 ^ b + C ε) * X 1 + X 0 ^ (a + b) * X 1 ^ 2 := by rfl

/-- Evaluation formula for `polyS`. -/
@[simp]
theorem eval_polyS (a b : ℕ) (ε x y : ℤ) :
    MvPolynomial.eval ![x, y] (polyS a b ε) =
      1 + (x ^ a + ε) * (x ^ b + ε) * y + x ^ (a + b) * y ^ 2 := by simp [polyS]

/-- The Boyd–Mossinghoff family `T(x, y) = y f(x) + f^*(x)` associated to `f ∈ ℤ[X]`. -/
noncomputable def polyT (f : ℤ[X]) : MvPolynomial (Fin 2) ℤ :=
  X 1 * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℤ) f +
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℤ) f.reverse

/-- Unfolding identity for `polyT`. -/
theorem polyT_def (f : ℤ[X]) :
    polyT f = X 1 * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℤ) f +
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℤ) f.reverse := by rfl

private lemma eval_aeval_X_zero (p : ℤ[X]) (x y : ℤ) :
    MvPolynomial.eval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℤ) p) = p.eval x := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hmap : (MvPolynomial.eval ![x, y]).comp (algebraMap ℤ (MvPolynomial (Fin 2) ℤ)) =
      RingHom.id ℤ := by ext; simp
  rw [hmap]
  simp only [MvPolynomial.eval_X, Matrix.cons_val_zero]
  rfl

/-- Evaluation formula for `polyT`. -/
@[simp]
theorem eval_polyT (f : ℤ[X]) (x y : ℤ) :
    MvPolynomial.eval ![x, y] (polyT f) = y * f.eval x + f.reverse.eval x := by
  simp [polyT, eval_aeval_X_zero]

end BoydMossinghoff

section StankovFamily

/-- Stankov's shifted bivariate family
`P(k, m, x, y) = ∑_{j=0}^{k-1} x^j + y ∑_{j=k-1}^{k+m-2} x^j + y^2 ∑_{j=k+m-2}^{2k+m-3} x^j`. -/
noncomputable def polyPStankov (k m : ℕ) : MvPolynomial (Fin 2) ℤ :=
  (∑ j ∈ range k, X 0 ^ j) + X 1 * (∑ j ∈ Ico (k - 1) (k + m - 1), X 0 ^ j) +
    X 1 ^ 2 * (∑ j ∈ Ico (k + m - 2) (2 * k + m - 2), X 0 ^ j)

/-- Unfolding identity for `polyPStankov`. -/
theorem polyPStankov_def (k m : ℕ) :
    polyPStankov k m =
      (∑ j ∈ range k, X 0 ^ j) + X 1 * (∑ j ∈ Ico (k - 1) (k + m - 1), X 0 ^ j) +
        X 1 ^ 2 * (∑ j ∈ Ico (k + m - 2) (2 * k + m - 2), X 0 ^ j) := by rfl

/-- Evaluation formula for `polyPStankov`. -/
@[simp]
theorem eval_polyPStankov (k m : ℕ) (x y : ℤ) :
    MvPolynomial.eval ![x, y] (polyPStankov k m) =
      (∑ j ∈ range k, x ^ j) + y * (∑ j ∈ Ico (k - 1) (k + m - 1), x ^ j) +
        y ^ 2 * (∑ j ∈ Ico (k + m - 2) (2 * k + m - 2), x ^ j) := by simp [polyPStankov, map_sum]

/-- For `1 ≤ a ≤ b`, Stankov's shifted polynomial `polyPStankov a b` is obtained from `polyP a b`
by substituting `y ↦ x^{a - 1} y`. -/
theorem aeval_shift_polyP {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    MvPolynomial.aeval ![X 0, X 0 ^ (a - 1) * X 1] (polyP a b) = polyPStankov a b := by
  have hab0 : a - b = 0 := Nat.sub_eq_zero_of_le hab
  have hlen1 : a + b - 1 - (a - 1) = b := by omega
  have hlen2 : 2 * a + b - 2 - (a + b - 2) = a := by omega
  have hexp2 : b - a + 2 * (a - 1) = a + b - 2 := by omega
  rw [polyP, polyPStankov, hab0, pow_zero, one_mul]
  simp only [map_add, map_mul, map_pow, map_sum, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, hlen1, hlen2]
  have h1 : (∑ j ∈ range b, X 0 ^ j : MvPolynomial (Fin 2) ℤ) * (X 0 ^ (a - 1) * X 1) =
      X 1 * ∑ j ∈ range b, X 0 ^ (a - 1 + j) := by
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
  have h2 : (X 0 ^ (b - a) * ∑ j ∈ range a, X 0 ^ j : MvPolynomial (Fin 2) ℤ) *
        (X 0 ^ (a - 1) * X 1) ^ 2 =
      X 1 ^ 2 * ∑ j ∈ range a, X 0 ^ (a + b - 2 + j) := by
    rw [mul_sum, mul_sum, sum_mul]
    exact sum_congr rfl fun j _ ↦ by rw [mul_pow, ← pow_mul, pow_add, ← hexp2, pow_add]; ring
  rw [h1, h2]

/-- When `k = 1` and `m ≥ 1`, Stankov's shifted family coincides with `polyP 1 m`. -/
theorem polyPStankov_one_eq_polyP {m : ℕ} (hm : 1 ≤ m) :
    polyPStankov 1 m = polyP 1 m := by
  have h := aeval_shift_polyP (a := 1) (b := m) le_rfl hm
  rw [Nat.sub_self, pow_zero, one_mul] at h
  have hid : (MvPolynomial.aeval ![X 0, X 1] :
      MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ) = AlgHom.id ℤ _ := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
  rw [hid] at h
  exact h.symm

/-- For `1 ≤ a ≤ b`, evaluating `polyPStankov a b` at `(x, y)` agrees with evaluating `polyP a b`
at `(x, x^{a - 1} y)`. -/
theorem eval_polyPStankov_eq_eval_polyP {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (x y : ℤ) :
    MvPolynomial.eval ![x, y] (polyPStankov a b) =
      MvPolynomial.eval ![x, x ^ (a - 1) * y] (polyP a b) := by
  rw [← aeval_shift_polyP ha hab]
  have hhom : (MvPolynomial.eval ![x, y]).comp
      (MvPolynomial.aeval ![X 0, X 0 ^ (a - 1) * X 1] :
        MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ).toRingHom =
      MvPolynomial.eval ![x, x ^ (a - 1) * y] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; fin_cases i <;> simp
  exact RingHom.congr_fun hhom (polyP a b)

/-- For `1 ≤ a ≤ b`, the monomial specialization `P(a, b, x, x^n)` equals the shifted
specialization `P_{a,b}(x, x^{n + a - 1})`. -/
theorem specializePow_polyPStankov_eq_polyP {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (n : ℕ) :
    specializePow n (polyPStankov a b) = specializePow (n + a - 1) (polyP a b) := by
  rw [← aeval_shift_polyP ha hab, specializePow_def, specializePow_def]
  have hhom : (MvPolynomial.aeval ![Polynomial.X, Polynomial.X ^ n] :
        MvPolynomial (Fin 2) ℤ →ₐ[ℤ] ℤ[X]).comp
      (MvPolynomial.aeval ![X 0, X 0 ^ (a - 1) * X 1] :
        MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.aeval ![Polynomial.X, Polynomial.X ^ (n + a - 1)] := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i
    · simp
    · have hexp : a - 1 + n = n + a - 1 := by omega
      simp [← pow_add, hexp]
  exact AlgHom.congr_fun hhom (polyP a b)

/-- Explicit partial derivative `∂P(k, m, x, y)/∂x` of Stankov's shifted family. -/
theorem pderiv_zero_polyPStankov (k m : ℕ) :
    MvPolynomial.pderiv 0 (polyPStankov k m) =
      (∑ j ∈ Ico 1 k, (j : MvPolynomial (Fin 2) ℤ) * X 0 ^ (j - 1)) +
      X 1 * (∑ j ∈ Ico (k - 1) (k + m - 1), (j : MvPolynomial (Fin 2) ℤ) * X 0 ^ (j - 1)) +
      X 1 ^ 2 * (∑ j ∈ Ico (k + m - 2) (2 * k + m - 2),
        (j : MvPolynomial (Fin 2) ℤ) * X 0 ^ (j - 1)) := by
  have hp0 : ∀ s : Finset ℕ,
      MvPolynomial.pderiv (0 : Fin 2) (∑ j ∈ s, (X 0 : MvPolynomial (Fin 2) ℤ) ^ j) =
        ∑ j ∈ s, (j : MvPolynomial (Fin 2) ℤ) * X 0 ^ (j - 1) := fun s ↦ by
    rw [map_sum]
    exact sum_congr rfl fun j _ ↦ by
      rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
  have hrange : (∑ j ∈ range k, (j : MvPolynomial (Fin 2) ℤ) * X 0 ^ (j - 1)) =
      ∑ j ∈ Ico 1 k, (j : MvPolynomial (Fin 2) ℤ) * X 0 ^ (j - 1) := by
    cases k with
    | zero => simp
    | succ k' =>
      rw [← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot (Nat.succ_pos k')]; simp
  have hx1 : MvPolynomial.pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) ℤ) = 0 :=
    MvPolynomial.pderiv_X_of_ne (by decide)
  have hx1sq : MvPolynomial.pderiv (0 : Fin 2) ((X 1 : MvPolynomial (Fin 2) ℤ) ^ 2) = 0 := by
    rw [MvPolynomial.pderiv_pow, hx1, mul_zero]
  rw [polyPStankov, map_add, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
    hx1, hx1sq, zero_mul, zero_mul, zero_add, zero_add, hp0, hp0, hp0, hrange]

/-- Explicit partial derivative `∂P(k, m, x, y)/∂y` of Stankov's shifted family. -/
theorem pderiv_one_polyPStankov (k m : ℕ) :
    MvPolynomial.pderiv 1 (polyPStankov k m) =
      (∑ j ∈ Ico (k - 1) (k + m - 1), X 0 ^ j) +
      2 * X 1 * (∑ j ∈ Ico (k + m - 2) (2 * k + m - 2), X 0 ^ j) := by
  have hp1 : ∀ s : Finset ℕ,
      MvPolynomial.pderiv (1 : Fin 2) (∑ j ∈ s, (X 0 : MvPolynomial (Fin 2) ℤ) ^ j) = 0 :=
    fun s ↦ by
      rw [map_sum]
      exact sum_eq_zero fun j _ ↦ by
        rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide), mul_zero]
  have hx1sq :
      MvPolynomial.pderiv (1 : Fin 2) ((X 1 : MvPolynomial (Fin 2) ℤ) ^ 2) = 2 * X 1 := by
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]; simp
  rw [polyPStankov, map_add, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X_self, hx1sq, hp1, hp1, hp1]
  simp

private lemma toPolyY_switchVars_polyPStankov (k m : ℕ) :
    toPolyY (switchVars (polyPStankov k m)) =
      (∑ j ∈ range k, (Polynomial.X : ℤ[X][X]) ^ j) +
        Polynomial.C (Polynomial.X : ℤ[X]) *
          (∑ j ∈ Ico (k - 1) (k + m - 1), (Polynomial.X : ℤ[X][X]) ^ j) +
        Polynomial.C ((Polynomial.X : ℤ[X]) ^ 2) *
          (∑ j ∈ Ico (k + m - 2) (2 * k + m - 2), (Polynomial.X : ℤ[X][X]) ^ j) := by
  have hsw : ∀ s : Finset ℕ,
      switchVars (∑ j ∈ s, (X 0 : MvPolynomial (Fin 2) ℤ) ^ j) = ∑ j ∈ s, X 1 ^ j := fun s ↦ by
    rw [switchVars_def, map_sum]
    exact sum_congr rfl fun j _ ↦ by rw [← switchVars_def, switchVars_pow, switchVars_X_zero]
  have hpy : ∀ s : Finset ℕ,
      toPolyY (∑ j ∈ s, (X 1 : MvPolynomial (Fin 2) ℤ) ^ j) =
        ∑ j ∈ s, (Polynomial.X : ℤ[X][X]) ^ j := fun s ↦ by
    rw [toPolyY_def, map_sum]
    exact sum_congr rfl fun j _ ↦ by rw [← toPolyY_def, toPolyY_pow, toPolyY_X_one]
  rw [polyPStankov, switchVars_add, switchVars_add, switchVars_mul, switchVars_mul,
    switchVars_pow, switchVars_X_one, hsw, hsw, hsw, toPolyY_add, toPolyY_add,
    toPolyY_mul, toPolyY_mul, toPolyY_pow, toPolyY_X_zero, hpy, hpy, hpy, map_pow]

/-- For `1 ≤ k` and `1 ≤ m`, the `y`-degree of `P^×(k, m, x, y)` is `2 * k + m - 3`. -/
theorem natDegree_toPolyY_switchVars_polyPStankov {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (toPolyY (switchVars (polyPStankov k m))).natDegree = 2 * k + m - 3 := by
  have hcoeff : ∀ d : ℕ, (toPolyY (switchVars (polyPStankov k m))).coeff d =
      (if d < k then (1 : ℤ[X]) else 0) +
      (if k - 1 ≤ d ∧ d < k + m - 1 then (Polynomial.X : ℤ[X]) else 0) +
      (if k + m - 2 ≤ d ∧ d < 2 * k + m - 2 then (Polynomial.X : ℤ[X]) ^ 2 else 0) := fun d ↦ by
    have hsum : ∀ s : Finset ℕ,
        (∑ j ∈ s, (Polynomial.X : ℤ[X][X]) ^ j).coeff d = if d ∈ s then (1 : ℤ[X]) else 0 :=
      fun s ↦ by rw [← Polynomial.lcoeff_apply, map_sum]; simp [Polynomial.coeff_X_pow]
    rw [toPolyY_switchVars_polyPStankov]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, hsum, mem_range, mem_Ico,
      mul_ite, mul_one, mul_zero]
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd
    have hlt : ¬ d < k ∧ ¬ d < k + m - 1 ∧ ¬ d < 2 * k + m - 2 := by omega
    simp [hcoeff d, hlt.1, hlt.2.1, hlt.2.2]
  · refine Polynomial.le_natDegree_of_ne_zero fun hzero ↦ ?_
    have h2 := congr_arg (fun p : ℤ[X] ↦ p.coeff 2) hzero
    rw [hcoeff (2 * k + m - 3)] at h2
    have hmem : k + m - 2 ≤ 2 * k + m - 3 ∧ 2 * k + m - 3 < 2 * k + m - 2 := by omega
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmem hn] at h2
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at h2
    have hc1 : (if 2 * k + m - 3 < k then (1 : ℤ[X]) else 0).coeff 2 = 0 := by
      split_ifs <;> simp [Polynomial.coeff_one]
    have hc2 : (if k - 1 ≤ 2 * k + m - 3 ∧ 2 * k + m - 3 < k + m - 1
        then (Polynomial.X : ℤ[X]) else 0).coeff 2 = 0 := by
      split_ifs <;> simp [Polynomial.coeff_X]
    rw [hc1, hc2] at h2; norm_num at h2

private lemma bivarExp_eq_iff (a b i j : ℕ) : bivarExp a b = bivarExp i j ↔ a = i ∧ b = j := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
  simp only [bivarExp_zero, bivarExp_one] at h0 h1
  exact ⟨h0, h1⟩

private lemma bivarExp_eta (α : Fin 2 →₀ ℕ) : bivarExp (α 0) (α 1) = α := by
  ext l; fin_cases l <;> simp [bivarExp_def]

private lemma coeff_X_one_pow_mul_sum_X_zero_pow (s : Finset ℕ) (c i j : ℕ) :
    (X 1 ^ c * ∑ r ∈ s, (X 0 : MvPolynomial (Fin 2) ℤ) ^ r).coeff (bivarExp i j) =
      if j = c ∧ i ∈ s then 1 else 0 := by
  rw [mul_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ r : ℕ,
      (X 1 ^ c * (X 0 : MvPolynomial (Fin 2) ℤ) ^ r).coeff (bivarExp i j) =
        if r = i ∧ c = j then 1 else 0 := fun r ↦ by
    have hmon : X 1 ^ c * (X 0 : MvPolynomial (Fin 2) ℤ) ^ r =
        MvPolynomial.monomial (bivarExp r c) 1 := by
      rw [mul_comm, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, bivarExp_def]
    rw [hmon, MvPolynomial.coeff_monomial]; simp only [bivarExp_eq_iff]
  simp_rw [hterm]
  by_cases hj : j = c
  · subst hj; simp
  · have hcj : c ≠ j := fun h ↦ hj h.symm
    simp [hj, hcj]

/-- Explicit coefficient formula for `polyPStankov k m` at `x^i y^j`. -/
theorem coeff_polyPStankov (k m i j : ℕ) :
    (polyPStankov k m).coeff (bivarExp i j) =
      (if j = 0 ∧ i < k then 1 else 0) +
      (if j = 1 ∧ k - 1 ≤ i ∧ i < k + m - 1 then 1 else 0) +
      (if j = 2 ∧ k + m - 2 ≤ i ∧ i < 2 * k + m - 2 then 1 else 0) := by
  have hadd : ∀ p q : MvPolynomial (Fin 2) ℤ,
      (p + q).coeff (bivarExp i j) = p.coeff (bivarExp i j) + q.coeff (bivarExp i j) :=
    fun p q ↦ DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) (bivarExp i j)
  rw [polyPStankov, hadd, hadd]
  have h0 := coeff_X_one_pow_mul_sum_X_zero_pow (range k) 0 i j
  have h1 := coeff_X_one_pow_mul_sum_X_zero_pow (Ico (k - 1) (k + m - 1)) 1 i j
  have h2 := coeff_X_one_pow_mul_sum_X_zero_pow (Ico (k + m - 2) (2 * k + m - 2)) 2 i j
  simp only [pow_zero, one_mul, mem_range] at h0
  simp only [pow_one, mem_Ico] at h1
  simp only [mem_Ico] at h2
  rw [h0, h1, h2]

private lemma top_mem_support_polyPStankov {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    bivarExp (2 * k + m - 3) 2 ∈ (polyPStankov k m).support := by
  rw [MvPolynomial.mem_support_iff, coeff_polyPStankov]
  have h3 : k + m - 2 ≤ 2 * k + m - 3 ∧ 2 * k + m - 3 < 2 * k + m - 2 := by omega
  simp [h3]

/-- For `1 ≤ k` and `1 ≤ m`, the `x`-degree of `polyPStankov k m` is `2 * k + m - 3`. -/
theorem degreeOf_zero_polyPStankov {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (polyPStankov k m).degreeOf 0 = 2 * k + m - 3 := by
  apply le_antisymm
  · rw [MvPolynomial.degreeOf_le_iff]
    intro α hα
    rw [← bivarExp_eta α, MvPolynomial.mem_support_iff, coeff_polyPStankov] at hα
    by_contra hlt; push Not at hlt
    have h : ¬ α 0 < k ∧ ¬ α 0 < k + m - 1 ∧ ¬ α 0 < 2 * k + m - 2 := by omega
    simp [h.1, h.2.1, h.2.2] at hα
  · simpa using MvPolynomial.le_degreeOf_of_mem_support 0 (top_mem_support_polyPStankov hk hm)

/-- For `1 ≤ k` and `1 ≤ m`, the `y`-degree of `polyPStankov k m` is `2`. -/
theorem degreeOf_one_polyPStankov {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (polyPStankov k m).degreeOf 1 = 2 := by
  apply le_antisymm
  · rw [MvPolynomial.degreeOf_le_iff]
    intro α hα
    rw [← bivarExp_eta α, MvPolynomial.mem_support_iff, coeff_polyPStankov] at hα
    by_contra hlt; push Not at hlt
    have h : α 1 ≠ 0 ∧ α 1 ≠ 1 ∧ α 1 ≠ 2 := by omega
    simp [h.1, h.2.1, h.2.2] at hα
  · simpa using MvPolynomial.le_degreeOf_of_mem_support 1 (top_mem_support_polyPStankov hk hm)

/-- For `1 ≤ k` and `1 ≤ m`, Stankov's shifted polynomial `polyPStankov k m` is bivariate
reciprocal. -/
theorem isBivarReciprocal_polyPStankov {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    IsBivarReciprocal (polyPStankov k m) := by
  rw [isBivarReciprocal_iff, degreeOf_zero_polyPStankov hk hm, degreeOf_one_polyPStankov hk hm]
  intro i hi j hj
  rw [coeff_polyPStankov, coeff_polyPStankov]
  have h1 : (j = 0 ∧ i < k) ↔
      (2 - j = 2 ∧ k + m - 2 ≤ 2 * k + m - 3 - i ∧ 2 * k + m - 3 - i < 2 * k + m - 2) := by omega
  have h2 : (j = 1 ∧ k - 1 ≤ i ∧ i < k + m - 1) ↔
      (2 - j = 1 ∧ k - 1 ≤ 2 * k + m - 3 - i ∧ 2 * k + m - 3 - i < k + m - 1) := by omega
  have h3 : (j = 2 ∧ k + m - 2 ≤ i ∧ i < 2 * k + m - 2) ↔
      (2 - j = 0 ∧ 2 * k + m - 3 - i < k) := by omega
  simp only [h1, h2, h3]; ring

end StankovFamily

section ExamplesAndDiscrepancy

/-- Expanded form of `polyPStankov 2 3`. -/
theorem polyPStankov_two_three :
    polyPStankov 2 3 =
      1 + X 0 + X 1 * X 0 + X 1 * X 0 ^ 2 + X 1 * X 0 ^ 3 +
        X 1 ^ 2 * X 0 ^ 3 + X 1 ^ 2 * X 0 ^ 4 := by
  simp [polyPStankov, sum_Ico_eq_sum_range, sum_range_succ]; ring

/-- Switching variables in `polyPStankov 2 3` yields the target quartic `P23Inv`. -/
theorem switchVars_polyPStankov_two_three : switchVars (polyPStankov 2 3) = P23Inv := by
  rw [polyPStankov_two_three, P23Inv_def]; simp

/-- Expanded form of `polyPStankov 2 1`. -/
theorem polyPStankov_two_one :
    polyPStankov 2 1 = 1 + X 0 + X 1 * X 0 + X 1 ^ 2 * X 0 + X 1 ^ 2 * X 0 ^ 2 := by
  simp [polyPStankov, sum_Ico_eq_sum_range, sum_range_succ]; ring

/-- Switching variables in `polyPStankov 2 1` yields `polyPStankov 1 3`. -/
theorem switchVars_polyPStankov_two_one : switchVars (polyPStankov 2 1) = polyPStankov 1 3 := by
  rw [polyPStankov_two_one]; simp [polyPStankov, sum_range_succ]; ring

/-- Switching variables in `polyPStankov 2 1` also yields `polyP 1 3`. -/
theorem switchVars_polyPStankov_two_one_eq_polyP : switchVars (polyPStankov 2 1) = polyP 1 3 := by
  rw [switchVars_polyPStankov_two_one, polyPStankov_one_eq_polyP (by omega)]

/-- Expanded form of the literal Boyd–Mossinghoff polynomial `polyP 2 3`. -/
theorem polyP_two_three_eq :
    polyP 2 3 =
      1 + X 0 + X 1 + X 0 * X 1 + X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 2 := by
  simp [polyP, sum_range_succ]; ring

/-- The literal Boyd–Mossinghoff polynomial `polyP 2 3` is symmetric in `x` and `y`. -/
theorem switchVars_polyP_two_three_eq_self : switchVars (polyP 2 3) = polyP 2 3 := by
  rw [polyP_two_three_eq]; simp; ring

/-- The literal table formula `polyP 2 3` differs from Stankov's shifted `polyPStankov 2 3`. -/
theorem polyP_two_three_ne_polyPStankov_two_three : polyP 2 3 ≠ polyPStankov 2 3 := fun h ↦ by
  have hev := congr_arg (MvPolynomial.eval ![0, 1]) h
  rw [polyP_two_three_eq, polyPStankov_two_three] at hev; norm_num at hev

/-- Switching variables in the literal `polyP 2 3` does not produce `P23Inv`. -/
theorem switchVars_polyP_two_three_ne_P23Inv : switchVars (polyP 2 3) ≠ P23Inv := fun h ↦ by
  have hev := congr_arg (MvPolynomial.eval ![1, 0]) h
  rw [switchVars_polyP_two_three_eq_self, polyP_two_three_eq, P23Inv_def] at hev; norm_num at hev

/-- Switching variables in the literal `polyP 2 1` does not equal `polyP 1 3`. -/
theorem switchVars_polyP_two_one_ne_polyP_one_three : switchVars (polyP 2 1) ≠ polyP 1 3 :=
  fun h ↦ by
    have hev := congr_arg (MvPolynomial.eval ![0, 0]) h
    simp only [eval_switchVars, eval_polyP] at hev; norm_num at hev

end ExamplesAndDiscrepancy

section MahlerMeasureInvariance

/-- Switching the two variables of a bivariate complex polynomial leaves its logarithmic Mahler
measure invariant. -/
theorem logMahlerMeasure_switchVars (P : MvPolynomial (Fin 2) ℂ) :
    (switchVars P).logMahlerMeasure = P.logMahlerMeasure := by
  rw [switchVars_def]
  exact MvPolynomial.logMahlerMeasure_renameEquiv (Equiv.swap (0 : Fin 2) 1) P

/-- Switching the two variables of a bivariate complex polynomial leaves its Mahler measure
invariant. -/
theorem mahlerMeasure_switchVars (P : MvPolynomial (Fin 2) ℂ) :
    (switchVars P).mahlerMeasure = P.mahlerMeasure := by
  rw [switchVars_def]
  exact MvPolynomial.mahlerMeasure_renameEquiv (Equiv.swap (0 : Fin 2) 1) P

/-- The target quartic `P23InvC` and Stankov's quadratic `polyPStankov 2 3` have the same
Mahler measure. -/
theorem mahlerMeasure_P23InvC :
    P23InvC.mahlerMeasure =
      (MvPolynomial.map (Int.castRingHom ℂ) (polyPStankov 2 3)).mahlerMeasure := by
  rw [P23InvC_def, ← switchVars_polyPStankov_two_three, map_switchVars]
  exact mahlerMeasure_switchVars _

private lemma specializePow_eq_kroneckerSubst {R : Type*} [CommRing R] (n : ℕ)
    (P : MvPolynomial (Fin 2) R) :
    specializePow n P = MvPolynomial.kroneckerSubst ![1, n] P := by
  rw [specializePow_def, MvPolynomial.kroneckerSubst_def]
  congr 1
  ext i
  fin_cases i <;> simp

private lemma tendsto_boydHeight_pair_one_nat :
    Filter.Tendsto (fun n : ℕ ↦ MvPolynomial.boydHeight (fun i : Fin 2 ↦ ((![1, n] i : ℕ) : ℤ)))
      Filter.atTop (nhds ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro N
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with n hn
  have hvec : (fun i : Fin 2 ↦ ((![1, n] i : ℕ) : ℤ)) = MvPolynomial.geomIntVec 2 n := by
    ext i
    fin_cases i <;> simp [MvPolynomial.geomIntVec_apply]
  rw [hvec]
  exact (Nat.cast_lt.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) hn)).trans_le
    (MvPolynomial.le_boydHeight_geomIntVec (by omega))

/-- Boyd–Lawton formula `\eqref{BLF}` (Section 1, line 207): for any bivariate polynomial
`P(x, y) ∈ ℂ[x, y]`, the Mahler measure `M(P(x, x^n))` converges to `M(P(x, y))` as `n → ∞`. -/
theorem tendsto_mahlerMeasure_specializePow (P : MvPolynomial (Fin 2) ℂ) :
    Filter.Tendsto (fun n : ℕ ↦ (specializePow n P).mahlerMeasure)
      Filter.atTop (nhds P.mahlerMeasure) := by
  simp_rw [specializePow_eq_kroneckerSubst]
  exact MvPolynomial.tendsto_mahlerMeasure_kroneckerSubst_of_tendsto P
    tendsto_boydHeight_pair_one_nat

/-- Logarithmic Boyd–Lawton formula for nonzero `P(x, y) ∈ ℂ[x, y]`:
`m(P(x, x^n)) → m(P(x, y))` as `n → ∞`. -/
theorem tendsto_logMahlerMeasure_specializePow {P : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ (specializePow n P).logMahlerMeasure)
      Filter.atTop (nhds P.logMahlerMeasure) := by
  simp_rw [specializePow_eq_kroneckerSubst]
  exact MvPolynomial.tendsto_logMahlerMeasure_kroneckerSubst_of_tendsto hP
    tendsto_boydHeight_pair_one_nat

/-- Boyd–Lawton convergence for the switched polynomial `P^×(x, x^n)` to `M(P(x, y))`
(Section 3, line 662). -/
theorem tendsto_mahlerMeasure_specializePow_switchVars (P : MvPolynomial (Fin 2) ℂ) :
    Filter.Tendsto (fun n : ℕ ↦ (specializePow n (switchVars P)).mahlerMeasure)
      Filter.atTop (nhds P.mahlerMeasure) := by
  rw [← mahlerMeasure_switchVars P]
  exact tendsto_mahlerMeasure_specializePow (switchVars P)

/-- Switching variables leaves the Boyd–Lawton limit `\lim_{n → ∞} M(P(x, x^n))` invariant
(Section 3, line 662). -/
theorem limUnder_mahlerMeasure_specializePow_switchVars (P : MvPolynomial (Fin 2) ℂ) :
    limUnder Filter.atTop (fun n : ℕ ↦ (specializePow n (switchVars P)).mahlerMeasure) =
      limUnder Filter.atTop (fun n : ℕ ↦ (specializePow n P).mahlerMeasure) := by
  rw [(tendsto_mahlerMeasure_specializePow_switchVars P).limUnder_eq,
    (tendsto_mahlerMeasure_specializePow P).limUnder_eq]

end MahlerMeasureInvariance

end Papers.arxiv_2509_01015
