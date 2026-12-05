module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kovalyov,
   "Multidimensional moment problem and diagonal Schur algorithm",
   arXiv:2501.05853 (2025-01-10), https://arxiv.org/abs/2501.05853.
   Original paper copyright (c) 2025 Ivan Kovalyov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2501_05853.StieltjesPolynomials

import Mathlib.Tactic.FinCases

/-!
# S-Fractions, J-Fractions, Seidel–Stern Contraction, and Stieltjes Disc Bounds

This module builds on `Papers.arxiv-2501.05853.StieltjesPolynomials` to formalize S-fraction and
J-fraction evaluators on `OnePoint ℂ`, their resolvent matrix factorizations, the Seidel–Stern
contraction connecting constant S-fractions to J-fractions, upper-half-plane disc invariance, and
negative-real-axis monotonicity of Stieltjes convergents (`arXiv:2501.05853v1`).

## Main declarations (inside `namespace Papers.«arxiv-2501.05853»`)

* `oddSFraction`, `evenSFraction`, `jFraction`: continued-fraction evaluators on `OnePoint ℂ` and
  their exact equivalence with the Möbius action of resolvent matrices
  (`oddSFraction_eq_mobiusAct_resolventMatrix`, `evenSFraction_eq_mobiusAct_resolventMatrix`,
  `jFraction_eq_mobiusAct_jResolventMatrix`).
* `jPolyP`, `jPolyQ`, `contractedJA`, `contractedJB`, `bTilde`: J-fraction orthogonal polynomials
  of the first and second kinds and Seidel–Stern contraction identities relating constant S-fraction
  atoms $(m_j, l_j)$ to J-fraction atoms $(a_i, b_i)$ and series terms at `0`.
* `InClosedUHPOrInfty`: preservation of $\overline{\mathbb{C}_+} \cup \{\infty\}$ (and mapping
  into bounded discs in the open upper half-plane) under positive-atom step and resolvent
  matrices, together with negative-real-axis lower bounds, gap identity, and strict
  monotonicity/antitonicity of even and odd Stieltjes convergents.

## Source correspondence

* `\label{5p.eq:3.6*9}`, `\label{20.3.8}`, `\label{20.4.7}` — `oddSFraction`
* `\label{5p.eq:f1}`, `\label{20.3.14}` — `evenSFraction`
* `\label{14.int.th_2}`, `\label{20.3.5}`, `\label{20.4.4}` — `jFraction`
* `\label{20.3.prp3.5}`, `\label{20.3.prp3.8}` —
  `oddSFraction_eq_mobiusAct_resolventMatrix`, `evenSFraction_eq_mobiusAct_resolventMatrix`
* `\label{20.3.eert_2}` — `jPolyP_eval_zero_sq_div_bTilde`, `jPolyQ_eval_zero_sq_div_bTilde`

## Formalization notes

* In `\eqref{20.4.13}` and `\eqref{20.4.13p.r1}` of `arXiv:2501.05853v1`, the final two partial
  denominators of the even $d_{j_1,\dots,j_n}$-diagonal S-fraction concatenate the odd remainder
  term $+ 1 / \tau$ with a spurious extra factor $\prod_{j=1}^n z_j$ on $l_N$; the intended even
  S-fraction structure matching `\eqref{5p.eq:f1}`, `\eqref{20.3.14}`, and `\eqref{20.3.prp4.8}` is
  given by `evenSFraction`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_05853

open scoped OnePoint
open Polynomial Matrix

/-! ### 1. S-Fraction & J-Fraction Evaluators and Resolvent Factorizations -/

private def sFractionFold (m l : ℕ → Polynomial ℝ) : ℕ → ℂ → OnePoint ℂ → OnePoint ℂ
  | 0, _, u => u
  | j + 1, w, u =>
    sFractionFold m l j w
      (onePointInv (onePointAdd (-w * Polynomial.aeval w (m (j + 1)))
        (onePointInv (onePointAdd (Polynomial.aeval w (l (j + 1))) u))))

private lemma sFractionFold_eq_mobiusAct_resolventMatrix (m l : ℕ → Polynomial ℝ) (j : ℕ)
    (w : ℂ) (u : OnePoint ℂ) :
    sFractionFold m l j w u = mobiusAct (resolventMatrix m l (2 * j) w) u := by
  induction j generalizing u with
  | zero => simp [sFractionFold]
  | succ j ih =>
    rw [sFractionFold, ih, ← mobiusAct_stepMatrixL, ← mobiusAct_stepMatrixM]
    have hdL : (stepMatrixL (l (j + 1)) w).det ≠ 0 := by simp
    have hdML : (stepMatrixM (m (j + 1)) w * stepMatrixL (l (j + 1)) w).det ≠ 0 := by
      simp [Matrix.det_mul]
    rw [← mobiusAct_mul hdL, ← mobiusAct_mul hdML, ← Matrix.mul_assoc,
      ← resolventMatrix_two_mul_add_one, ← resolventMatrix_two_mul_add_two]
    rfl

/-- Odd S-fraction evaluator (`N` steps of `m` and `N - 1` steps of `l`, terminated by `1 / τ`). -/
def oddSFraction (m l : ℕ → Polynomial ℝ) : ℕ → ℂ → OnePoint ℂ → OnePoint ℂ
  | 0, _, τ => τ
  | j + 1, w, τ =>
    sFractionFold m l j w
      (onePointInv (onePointAdd (-w * Polynomial.aeval w (m (j + 1))) (onePointInv τ)))

/-- Defining formula for `oddSFraction` via `0`, `1`, and `j + 2` steps. -/
theorem oddSFraction_def (m l : ℕ → Polynomial ℝ) (N : ℕ) (w : ℂ) (τ : OnePoint ℂ) :
    oddSFraction m l N w τ =
      match N with
      | 0 => τ
      | 1 => onePointInv (onePointAdd (-w * Polynomial.aeval w (m 1)) (onePointInv τ))
      | j + 2 =>
        oddSFraction m l (j + 1) w
          (onePointAdd (Polynomial.aeval w (l (j + 1)))
            (onePointInv
              (onePointAdd (-w * Polynomial.aeval w (m (j + 2))) (onePointInv τ)))) := by
  rcases N with _ | _ | j <;> simp [oddSFraction, sFractionFold]

@[simp, grind =]
theorem oddSFraction_zero (m l : ℕ → Polynomial ℝ) (w : ℂ) (τ : OnePoint ℂ) :
    oddSFraction m l 0 w τ = τ := by simp [oddSFraction]

@[simp, grind =]
theorem oddSFraction_one (m l : ℕ → Polynomial ℝ) (w : ℂ) (τ : OnePoint ℂ) :
    oddSFraction m l 1 w τ =
      onePointInv (onePointAdd (-w * Polynomial.aeval w (m 1)) (onePointInv τ)) := by
  simp [oddSFraction, sFractionFold]

/-- For every `N ≥ 1`, the odd S-fraction coincides with the Möbius action of $W_{2N-1}(w)$. -/
theorem oddSFraction_eq_mobiusAct_resolventMatrix (m l : ℕ → Polynomial ℝ) {N : ℕ} (hN : 1 ≤ N)
    (w : ℂ) (τ : OnePoint ℂ) :
    oddSFraction m l N w τ = mobiusAct (resolventMatrix m l (2 * N - 1) w) τ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [oddSFraction, sFractionFold_eq_mobiusAct_resolventMatrix, ← mobiusAct_stepMatrixM]
  have hdM : (stepMatrixM (m (j + 1)) w).det ≠ 0 := by simp
  rw [← mobiusAct_mul hdM, ← resolventMatrix_two_mul_add_one,
    show 2 * (j + 1) - 1 = 2 * j + 1 by omega]

/-- Even S-fraction evaluator (`N` steps of `m` and `N` steps of `l`, terminated by
`l_N(w) + τ`). -/
def evenSFraction (m l : ℕ → Polynomial ℝ) (N : ℕ) (w : ℂ) (τ : OnePoint ℂ) : OnePoint ℂ :=
  sFractionFold m l N w τ

/-- Defining formula for `evenSFraction`. -/
theorem evenSFraction_def (m l : ℕ → Polynomial ℝ) (N : ℕ) (w : ℂ) (τ : OnePoint ℂ) :
    evenSFraction m l N w τ =
      match N with
      | 0 => τ
      | j + 1 =>
        evenSFraction m l j w
          (onePointInv (onePointAdd (-w * Polynomial.aeval w (m (j + 1)))
            (onePointInv (onePointAdd (Polynomial.aeval w (l (j + 1))) τ)))) := by cases N <;> rfl

@[simp, grind =]
theorem evenSFraction_zero (m l : ℕ → Polynomial ℝ) (w : ℂ) (τ : OnePoint ℂ) :
    evenSFraction m l 0 w τ = τ := by simp [evenSFraction, sFractionFold]

/-- Recursive step connecting `evenSFraction` at `j + 1` to `evenSFraction` at `j`. -/
theorem evenSFraction_succ (m l : ℕ → Polynomial ℝ) (j : ℕ) (w : ℂ) (τ : OnePoint ℂ) :
    evenSFraction m l (j + 1) w τ =
      evenSFraction m l j w
        (onePointInv (onePointAdd (-w * Polynomial.aeval w (m (j + 1)))
          (onePointInv (onePointAdd (Polynomial.aeval w (l (j + 1))) τ)))) := by
  simp only [evenSFraction, sFractionFold]

/-- For every `N ≥ 1`, the even S-fraction coincides with the Möbius action of $W_{2N}(w)$. -/
theorem evenSFraction_eq_mobiusAct_resolventMatrix (m l : ℕ → Polynomial ℝ) {N : ℕ} (hN : 1 ≤ N)
    (w : ℂ) (τ : OnePoint ℂ) :
    evenSFraction m l N w τ = mobiusAct (resolventMatrix m l (2 * N) w) τ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact sFractionFold_eq_mobiusAct_resolventMatrix m l (j + 1) w τ

/-- Single J-fraction step $u \mapsto \frac{-b}{a(w) + u}$ on `OnePoint ℂ`. -/
def jStep (a : Polynomial ℝ) (b : ℝ) (w : ℂ) (u : OnePoint ℂ) : OnePoint ℂ :=
  mobiusAct (Matrix.of ![![0, -(b : ℂ)], ![1, Polynomial.aeval w a]]) u

/-- Defining formula for `jStep`. -/
theorem jStep_def (a : Polynomial ℝ) (b : ℝ) (w : ℂ) (u : OnePoint ℂ) :
    jStep a b w u = mobiusAct (Matrix.of ![![0, -(b : ℂ)], ![1, Polynomial.aeval w a]]) u := by
  simp only [jStep]

@[simp, grind =]
theorem jStep_infty (a : Polynomial ℝ) (b : ℝ) (w : ℂ) :
    jStep a b w ∞ = ((0 : ℂ) : OnePoint ℂ) := by
  rw [jStep_def, mobiusAct_infty_eq_div (by simp)]; simp

/-- On a finite point `z` with `a(w) + z ≠ 0`, `jStep a b w ↑z = ↑(-b / (a(w) + z))`. -/
@[grind =]
theorem jStep_coe_of_ne_zero {a : Polynomial ℝ} (b : ℝ) {w z : ℂ}
    (hz : Polynomial.aeval w a + z ≠ 0) :
    jStep a b w (z : OnePoint ℂ) = ((-(b : ℂ) / (Polynomial.aeval w a + z) : ℂ) : OnePoint ℂ) := by
  have hd : (1 : ℂ) * z + Polynomial.aeval w a ≠ 0 := by simpa [add_comm] using hz
  rw [jStep_def, mobiusAct_coe_eq_div (by simpa using hd)]; simp [add_comm]

/-- J-fraction evaluator of depth `N` (`0`-indexed atoms `(a_0, b_0), ..., (a_{N-1}, b_{N-1})`). -/
def jFraction (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) : ℕ → ℂ → OnePoint ℂ → OnePoint ℂ
  | 0, _, τ => τ
  | i + 1, w, τ => jFraction a b i w (jStep (a i) (b i) w τ)

/-- Defining formula for `jFraction`. -/
theorem jFraction_def (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) (N : ℕ) (w : ℂ) (τ : OnePoint ℂ) :
    jFraction a b N w τ =
      match N with
      | 0 => τ
      | i + 1 => jFraction a b i w (jStep (a i) (b i) w τ) := by cases N <;> rfl

@[simp, grind =]
theorem jFraction_zero (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) (w : ℂ) (τ : OnePoint ℂ) :
    jFraction a b 0 w τ = τ := by simp [jFraction]

@[simp, grind =]
theorem jFraction_succ (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) (i : ℕ) (w : ℂ) (τ : OnePoint ℂ) :
    jFraction a b (i + 1) w τ = jFraction a b i w (jStep (a i) (b i) w τ) := by
  simp only [jFraction]

private def jPolyPair (yZero yOne : Polynomial ℝ) (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) :
    ℕ → Polynomial ℝ × Polynomial ℝ
  | 0 => (yZero, yOne)
  | i + 1 =>
    let prev := jPolyPair yZero yOne a b i
    (prev.2, a (i + 1) * prev.2 - Polynomial.C (b (i + 1)) * prev.1)

/-- J-fraction orthogonal polynomials $P_i$ of the first kind. -/
def jPolyP (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) (i : ℕ) : Polynomial ℝ :=
  (jPolyPair 1 (a 0) a b i).1

/-- Defining formula for `jPolyP`. -/
theorem jPolyP_def (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) (i : ℕ) :
    jPolyP a b i =
      match i with
      | 0 => 1
      | 1 => a 0
      | k + 2 => a (k + 1) * jPolyP a b (k + 1) - Polynomial.C (b (k + 1)) * jPolyP a b k := by
  rcases i with _ | _ | k <;> simp [jPolyP, jPolyPair]

@[simp, grind =]
theorem jPolyP_zero (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) : jPolyP a b 0 = 1 := by
  simp [jPolyP, jPolyPair]

@[simp, grind =]
theorem jPolyP_one (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) : jPolyP a b 1 = a 0 := by
  simp [jPolyP, jPolyPair]

@[simp, grind =]
theorem jPolyP_succ_succ (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) (i : ℕ) :
    jPolyP a b (i + 2) =
      a (i + 1) * jPolyP a b (i + 1) - Polynomial.C (b (i + 1)) * jPolyP a b i := by
  rw [jPolyP_def]

/-- J-fraction polynomials $Q_i$ of the second kind. -/
def jPolyQ (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) (i : ℕ) : Polynomial ℝ :=
  (jPolyPair 0 (-Polynomial.C (b 0)) a b i).1

/-- Defining formula for `jPolyQ`. -/
theorem jPolyQ_def (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) (i : ℕ) :
    jPolyQ a b i =
      match i with
      | 0 => 0
      | 1 => -Polynomial.C (b 0)
      | k + 2 => a (k + 1) * jPolyQ a b (k + 1) - Polynomial.C (b (k + 1)) * jPolyQ a b k := by
  rcases i with _ | _ | k <;> simp [jPolyQ, jPolyPair]

@[simp, grind =]
theorem jPolyQ_zero (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) : jPolyQ a b 0 = 0 := by
  simp [jPolyQ, jPolyPair]

@[simp, grind =]
theorem jPolyQ_one (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) :
    jPolyQ a b 1 = -Polynomial.C (b 0) := by simp [jPolyQ, jPolyPair]

@[simp, grind =]
theorem jPolyQ_succ_succ (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) (i : ℕ) :
    jPolyQ a b (i + 2) =
      a (i + 1) * jPolyQ a b (i + 1) - Polynomial.C (b (i + 1)) * jPolyQ a b i := by
  rw [jPolyQ_def]

/-- J-fraction resolvent matrix product of depth `N` (`0`-indexed). -/
def jResolventMatrix (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | i + 1, w =>
    jResolventMatrix a b i w * Matrix.of ![![0, -(b i : ℂ)], ![1, Polynomial.aeval w (a i)]]

/-- Defining formula for `jResolventMatrix`. -/
theorem jResolventMatrix_def (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) (N : ℕ) (w : ℂ) :
    jResolventMatrix a b N w =
      match N with
      | 0 => 1
      | i + 1 =>
        jResolventMatrix a b i w *
          Matrix.of ![![0, -(b i : ℂ)], ![1, Polynomial.aeval w (a i)]] := by cases N <;> rfl

@[simp, grind =]
theorem jResolventMatrix_zero (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) (w : ℂ) :
    jResolventMatrix a b 0 w = 1 := by simp [jResolventMatrix]

@[simp, grind =]
theorem jResolventMatrix_succ (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) (i : ℕ) (w : ℂ) :
    jResolventMatrix a b (i + 1) w =
      jResolventMatrix a b i w *
        Matrix.of ![![0, -(b i : ℂ)], ![1, Polynomial.aeval w (a i)]] := by
  simp only [jResolventMatrix]

/-- Representation of `jResolventMatrix` in terms of `jPolyP` and `jPolyQ` for all `N ≥ 1`. -/
theorem jResolventMatrix_eq (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) (w : ℂ) :
    jResolventMatrix a b N w =
      Matrix.of ![![Polynomial.aeval w (jPolyQ a b (N - 1)),
                    Polynomial.aeval w (jPolyQ a b N)],
                  ![Polynomial.aeval w (jPolyP a b (N - 1)),
                    Polynomial.aeval w (jPolyP a b N)]] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction k with
  | zero =>
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [jResolventMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two]
  | succ k ih =>
    rw [jResolventMatrix_succ, ih (Nat.succ_le_succ (Nat.zero_le k))]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, show k + 1 - 1 = k by omega,
        show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 = k + 2 by omega,
        jPolyQ_succ_succ, jPolyP_succ_succ] <;> ring

/-- When `b r ≠ 0` for all `r < N`, `jFraction a b N w τ` coincides with `jResolventMatrix`. -/
theorem jFraction_eq_mobiusAct_jResolventMatrix (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) (N : ℕ)
    (hb : ∀ r < N, b r ≠ 0) (w : ℂ) (τ : OnePoint ℂ) :
    jFraction a b N w τ = mobiusAct (jResolventMatrix a b N w) τ := by
  induction N generalizing τ with
  | zero => simp
  | succ i ih =>
    rw [jFraction_succ, ih (fun r hr ↦ hb r (Nat.lt_succ_of_lt hr)), jStep_def,
      jResolventMatrix_succ]
    have hdet : (Matrix.of ![![0, -(b i : ℂ)], ![1, Polynomial.aeval w (a i)]]).det ≠ 0 := by
      simp [Matrix.det_fin_two, hb i (Nat.lt_succ_self i)]
    rw [mobiusAct_mul hdet]

/-! ### 2. Seidel–Stern Contraction Relating S-Fractions and J-Fractions -/

/-- Contracted J-fraction scalar parameter sequence $b_i$ associated to constant S-fraction atoms
`mConst, lConst : ℕ → ℝ` (`1`-indexed). -/
def contractedJB (mConst lConst : ℕ → ℝ) : ℕ → ℝ
  | 0 => (mConst 1)⁻¹
  | i + 1 => (mConst (i + 1) * mConst (i + 2) * (lConst (i + 1)) ^ 2)⁻¹

/-- Defining formula for `contractedJB`. -/
theorem contractedJB_def (mConst lConst : ℕ → ℝ) (i : ℕ) :
    contractedJB mConst lConst i =
      match i with
      | 0 => (mConst 1)⁻¹
      | k + 1 => (mConst (k + 1) * mConst (k + 2) * (lConst (k + 1)) ^ 2)⁻¹ := by cases i <;> rfl

@[simp, grind =]
theorem contractedJB_zero (mConst lConst : ℕ → ℝ) :
    contractedJB mConst lConst 0 = (mConst 1)⁻¹ := by simp [contractedJB]

@[simp, grind =]
theorem contractedJB_succ (mConst lConst : ℕ → ℝ) (i : ℕ) :
    contractedJB mConst lConst (i + 1) =
      (mConst (i + 1) * mConst (i + 2) * (lConst (i + 1)) ^ 2)⁻¹ := by simp [contractedJB]

/-- Contracted J-fraction linear polynomial sequence $a_i(X)$ associated to constant S-fraction
atoms `mConst, lConst : ℕ → ℝ` (`1`-indexed). -/
def contractedJA (mConst lConst : ℕ → ℝ) : ℕ → Polynomial ℝ
  | 0 => Polynomial.X - Polynomial.C (mConst 1 * lConst 1)⁻¹
  | i + 1 =>
    Polynomial.X -
      Polynomial.C ((mConst (i + 2) * lConst (i + 1))⁻¹ + (mConst (i + 2) * lConst (i + 2))⁻¹)

/-- Defining formula for `contractedJA`. -/
theorem contractedJA_def (mConst lConst : ℕ → ℝ) (i : ℕ) :
    contractedJA mConst lConst i =
      match i with
      | 0 => Polynomial.X - Polynomial.C (mConst 1 * lConst 1)⁻¹
      | k + 1 =>
        Polynomial.X -
          Polynomial.C
            ((mConst (k + 2) * lConst (k + 1))⁻¹ + (mConst (k + 2) * lConst (k + 2))⁻¹) := by
  cases i <;> rfl

@[simp, grind =]
theorem contractedJA_zero (mConst lConst : ℕ → ℝ) :
    contractedJA mConst lConst 0 = Polynomial.X - Polynomial.C (mConst 1 * lConst 1)⁻¹ := by
  simp [contractedJA]

@[simp, grind =]
theorem contractedJA_succ (mConst lConst : ℕ → ℝ) (i : ℕ) :
    contractedJA mConst lConst (i + 1) =
      Polynomial.X -
        Polynomial.C
          ((mConst (i + 2) * lConst (i + 1))⁻¹ + (mConst (i + 2) * lConst (i + 2))⁻¹) := by
  simp [contractedJA]

/-- Cumulative product $\tilde{b}_i = \prod_{r=0}^i b_r$ of `contractedJB`. -/
def bTilde (mConst lConst : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∏ r ∈ Finset.range (i + 1), contractedJB mConst lConst r

/-- Defining formula for `bTilde`. -/
theorem bTilde_def (mConst lConst : ℕ → ℝ) (i : ℕ) :
    bTilde mConst lConst i = ∏ r ∈ Finset.range (i + 1), contractedJB mConst lConst r := by
  simp only [bTilde]

/-- Normalization scaling factor $s_i = (-1)^i \prod_{r=1}^i (m_r l_r)^{-1}$. -/
def contractionScale (mConst lConst : ℕ → ℝ) (i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * ∏ r ∈ Finset.Icc 1 i, (mConst r * lConst r)⁻¹

/-- Defining formula for `contractionScale`. -/
theorem contractionScale_def (mConst lConst : ℕ → ℝ) (i : ℕ) :
    contractionScale mConst lConst i =
      (-1 : ℝ) ^ i * ∏ r ∈ Finset.Icc 1 i, (mConst r * lConst r)⁻¹ := by
  simp only [contractionScale]

@[simp, grind =]
theorem contractionScale_zero (mConst lConst : ℕ → ℝ) :
    contractionScale mConst lConst 0 = 1 := by simp [contractionScale]

/-- Recursive step for `contractionScale`. -/
theorem contractionScale_succ (mConst lConst : ℕ → ℝ) (i : ℕ) :
    contractionScale mConst lConst (i + 1) =
      -(mConst (i + 1) * lConst (i + 1))⁻¹ * contractionScale mConst lConst i := by
  classical
  rw [contractionScale_def, contractionScale_def]
  have hIcc : Finset.Icc 1 (i + 1) = Insert.insert (i + 1) (Finset.Icc 1 i) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp), pow_succ]; ring

/-- Nonvanishing of `contractionScale` when all atoms $m_j, l_j$ (`j ≥ 1`) are nonzero. -/
theorem contractionScale_ne_zero {mConst lConst : ℕ → ℝ}
    (hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0) (i : ℕ) :
    contractionScale mConst lConst i ≠ 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [contractionScale_succ]
    have h1 := hml (i + 1) (Nat.succ_le_succ (Nat.zero_le i))
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero h1.1 h1.2))) ih

/-- Closed-form identity $\tilde{b}_i = m_{i+1}^{-1} s_i^2$ when $m_j, l_j \ne 0$ (`j ≥ 1`). -/
theorem bTilde_eq_inv_mul_contractionScale_sq {mConst lConst : ℕ → ℝ}
    (hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0) (i : ℕ) :
    bTilde mConst lConst i = (mConst (i + 1))⁻¹ * (contractionScale mConst lConst i) ^ 2 := by
  induction i with
  | zero => simp [bTilde]
  | succ i ih =>
    rw [bTilde_def, Finset.prod_range_succ, ← bTilde_def, ih, contractedJB_succ,
      contractionScale_succ]
    field_simp [(hml (i + 1) (by omega)).1, (hml (i + 1) (by omega)).2, (hml (i + 2) (by omega)).1]

private lemma stieltjes_even_three_term {mConst lConst : ℕ → ℝ}
    (hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0) (y : ℕ → Polynomial ℝ)
    (hy_even : ∀ k, y (2 * k + 2) = y (2 * k) + Polynomial.C (lConst (k + 1)) * y (2 * k + 1))
    (hy_odd : ∀ k, y (2 * k + 3) =
      y (2 * k + 1) - Polynomial.X * Polynomial.C (mConst (k + 2)) * y (2 * k + 2)) (i : ℕ) :
    Polynomial.C (contractionScale mConst lConst (i + 2)) * y (2 * (i + 2)) =
      contractedJA mConst lConst (i + 1) *
          (Polynomial.C (contractionScale mConst lConst (i + 1)) * y (2 * (i + 1))) -
        Polynomial.C (contractedJB mConst lConst (i + 1)) *
          (Polynomial.C (contractionScale mConst lConst i) * y (2 * i)) := by
  have hm1 : mConst (i + 1) ≠ 0 := (hml (i + 1) (by omega)).1
  have hl1 : lConst (i + 1) ≠ 0 := (hml (i + 1) (by omega)).2
  have hm2 : mConst (i + 2) ≠ 0 := (hml (i + 2) (by omega)).1
  have hl2 : lConst (i + 2) ≠ 0 := (hml (i + 2) (by omega)).2
  have hy2i1 : y (2 * i + 1) = Polynomial.C (lConst (i + 1))⁻¹ * (y (2 * i + 2) - y (2 * i)) := by
    have hsub : Polynomial.C (lConst (i + 1)) * y (2 * i + 1) = y (2 * i + 2) - y (2 * i) := by
      linear_combination (hy_even i).symm
    calc
      y (2 * i + 1) = Polynomial.C (lConst (i + 1))⁻¹ *
          (Polynomial.C (lConst (i + 1)) * y (2 * i + 1)) := by
        rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hl1, Polynomial.C_1, one_mul]
      _ = Polynomial.C (lConst (i + 1))⁻¹ * (y (2 * i + 2) - y (2 * i)) := by rw [hsub]
  rw [show 2 * (i + 2) = 2 * (i + 1) + 2 by omega, hy_even (i + 1),
    show 2 * (i + 1) + 1 = 2 * i + 3 by omega, hy_odd i,
    show 2 * (i + 1) = 2 * i + 2 by omega, hy2i1, contractionScale_succ mConst lConst (i + 1),
    contractionScale_succ mConst lConst i, contractedJA_succ, contractedJB_succ]
  set s := contractionScale mConst lConst i
  have hsX : -(mConst (i + 2) * lConst (i + 2))⁻¹ * (-(mConst (i + 1) * lConst (i + 1))⁻¹ * s) *
      lConst (i + 2) * (-mConst (i + 2)) = -(mConst (i + 1) * lConst (i + 1))⁻¹ * s := by
    field_simp [hm2, hl2]
  have hsY2 : -(mConst (i + 2) * lConst (i + 2))⁻¹ * (-(mConst (i + 1) * lConst (i + 1))⁻¹ * s) *
      (1 + lConst (i + 2) * (lConst (i + 1))⁻¹) =
      -((mConst (i + 2) * lConst (i + 1))⁻¹ + (mConst (i + 2) * lConst (i + 2))⁻¹) *
        (-(mConst (i + 1) * lConst (i + 1))⁻¹ * s) := by field_simp [hm2, hl2, hm1, hl1]; ring
  have hsY0 : -(mConst (i + 2) * lConst (i + 2))⁻¹ * (-(mConst (i + 1) * lConst (i + 1))⁻¹ * s) *
      (-lConst (i + 2) * (lConst (i + 1))⁻¹) =
      -(mConst (i + 1) * mConst (i + 2) * lConst (i + 1) ^ 2)⁻¹ * s := by
    field_simp [hm2, hl2, hm1, hl1]
  have step1 : Polynomial.C (-(mConst (i + 2) * lConst (i + 2))⁻¹ *
        (-(mConst (i + 1) * lConst (i + 1))⁻¹ * s)) *
      (y (2 * i + 2) + Polynomial.C (lConst (i + 2)) *
        (Polynomial.C (lConst (i + 1))⁻¹ * (y (2 * i + 2) - y (2 * i)) -
          Polynomial.X * Polynomial.C (mConst (i + 2)) * y (2 * i + 2))) =
      Polynomial.X * Polynomial.C (-(mConst (i + 2) * lConst (i + 2))⁻¹ *
          (-(mConst (i + 1) * lConst (i + 1))⁻¹ * s) * lConst (i + 2) * (-mConst (i + 2))) *
        y (2 * i + 2) +
      Polynomial.C (-(mConst (i + 2) * lConst (i + 2))⁻¹ *
          (-(mConst (i + 1) * lConst (i + 1))⁻¹ * s) *
          (1 + lConst (i + 2) * (lConst (i + 1))⁻¹)) * y (2 * i + 2) +
      Polynomial.C (-(mConst (i + 2) * lConst (i + 2))⁻¹ *
          (-(mConst (i + 1) * lConst (i + 1))⁻¹ * s) *
          (-lConst (i + 2) * (lConst (i + 1))⁻¹)) * y (2 * i) := by
    simp only [Polynomial.C_neg, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_1]; ring
  rw [step1, hsX, hsY2, hsY0]
  simp only [Polynomial.C_neg, Polynomial.C_add, Polynomial.C_mul]
  ring

private lemma jPolyP_contracted_pair {mConst lConst : ℕ → ℝ}
    (hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0) (i : ℕ) :
    let m := fun j ↦ Polynomial.C (mConst j)
    let l := fun j ↦ Polynomial.C (lConst j)
    jPolyP (contractedJA mConst lConst) (contractedJB mConst lConst) i =
      Polynomial.C (contractionScale mConst lConst i) * stieltjesPPlus m l (2 * i) ∧
    jPolyP (contractedJA mConst lConst) (contractedJB mConst lConst) (i + 1) =
      Polynomial.C (contractionScale mConst lConst (i + 1)) *
        stieltjesPPlus m l (2 * (i + 1)) := by
  intro m l
  induction i with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [jPolyP_one, contractedJA_zero, contractionScale_succ, contractionScale_zero, mul_one,
      show 2 * (0 + 1) = 2 * 0 + 2 by rfl, stieltjesPPlus_even_succ, stieltjesPPlus_zero,
      stieltjesPPlus_one]
    dsimp [m, l]
    have hmul : -(mConst 1 * lConst 1)⁻¹ * lConst 1 * (-mConst 1) = 1 := by
      field_simp [(hml 1 le_rfl).1, (hml 1 le_rfl).2]
    calc
      Polynomial.X - Polynomial.C (mConst 1 * lConst 1)⁻¹ =
          Polynomial.C (-(mConst 1 * lConst 1)⁻¹ * lConst 1 * (-mConst 1)) * Polynomial.X -
            Polynomial.C (mConst 1 * lConst 1)⁻¹ := by rw [hmul, Polynomial.C_1, one_mul]
      _ = Polynomial.C (-(mConst 1 * lConst 1)⁻¹) *
            (1 + Polynomial.C (lConst 1) * (-Polynomial.X * Polynomial.C (mConst 1))) := by
        simp only [Polynomial.C_neg, Polynomial.C_mul]; ring
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    rw [jPolyP_succ_succ, ih.2, ih.1]
    exact (stieltjes_even_three_term hml (stieltjesPPlus m l)
      (stieltjesPPlus_even_succ m l) (stieltjesPPlus_odd_succ m l) i).symm

/-- Seidel–Stern polynomial contraction identity of the first kind: for nonzero constant S-fraction
atoms `mConst, lConst`, `jPolyP` equals `contractionScale i` times $P_{2i}^+$. -/
theorem jPolyP_contracted_eq_scale_mul_stieltjesPPlus {mConst lConst : ℕ → ℝ}
    (hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0) (i : ℕ) :
    jPolyP (contractedJA mConst lConst) (contractedJB mConst lConst) i =
      Polynomial.C (contractionScale mConst lConst i) *
        stieltjesPPlus (fun j ↦ Polynomial.C (mConst j)) (fun j ↦ Polynomial.C (lConst j))
          (2 * i) :=
  (jPolyP_contracted_pair hml i).1

private lemma jPolyQ_contracted_pair {mConst lConst : ℕ → ℝ}
    (hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0) (i : ℕ) :
    let m := fun j ↦ Polynomial.C (mConst j)
    let l := fun j ↦ Polynomial.C (lConst j)
    jPolyQ (contractedJA mConst lConst) (contractedJB mConst lConst) i =
      Polynomial.C (contractionScale mConst lConst i) * stieltjesQPlus m l (2 * i) ∧
    jPolyQ (contractedJA mConst lConst) (contractedJB mConst lConst) (i + 1) =
      Polynomial.C (contractionScale mConst lConst (i + 1)) *
        stieltjesQPlus m l (2 * (i + 1)) := by
  intro m l
  induction i with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [jPolyQ_one, contractedJB_zero, contractionScale_succ, contractionScale_zero, mul_one,
      show 2 * (0 + 1) = 2 * 0 + 2 by rfl, stieltjesQPlus_even_succ, stieltjesQPlus_zero,
      stieltjesQPlus_one]
    dsimp [l]
    have hmul : -(mConst 1 * lConst 1)⁻¹ * lConst 1 = -(mConst 1)⁻¹ := by
      field_simp [(hml 1 le_rfl).1, (hml 1 le_rfl).2]
    simp only [zero_add, mul_one, ← Polynomial.C_mul, ← Polynomial.C_neg, hmul]
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    rw [jPolyQ_succ_succ, ih.2, ih.1]
    exact (stieltjes_even_three_term hml (stieltjesQPlus m l)
      (stieltjesQPlus_even_succ m l) (stieltjesQPlus_odd_succ m l) i).symm

/-- Seidel–Stern polynomial contraction identity of the second kind: for nonzero constant S-fraction
atoms `mConst, lConst`, `jPolyQ` equals `contractionScale i` times $Q_{2i}^+$. -/
theorem jPolyQ_contracted_eq_scale_mul_stieltjesQPlus {mConst lConst : ℕ → ℝ}
    (hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0) (i : ℕ) :
    jPolyQ (contractedJA mConst lConst) (contractedJB mConst lConst) i =
      Polynomial.C (contractionScale mConst lConst i) *
        stieltjesQPlus (fun j ↦ Polynomial.C (mConst j)) (fun j ↦ Polynomial.C (lConst j))
          (2 * i) :=
  (jPolyQ_contracted_pair hml i).1

/-- Exact Seidel–Stern contraction equivalence at `τ = 0`: for every `N : ℕ` and `w : ℂ`, the
`N`-th convergent of the contracted J-fraction equals the `N`-th even S-fraction convergent at
`τ = 0`. -/
theorem jFraction_contracted_zero_eq_evenSFraction_zero {mConst lConst : ℕ → ℝ}
    (hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0) (N : ℕ) (w : ℂ) :
    jFraction (contractedJA mConst lConst) (contractedJB mConst lConst) N w
        ((0 : ℂ) : OnePoint ℂ) =
      evenSFraction (fun j ↦ Polynomial.C (mConst j)) (fun j ↦ Polynomial.C (lConst j))
        N w ((0 : ℂ) : OnePoint ℂ) := by
  cases N with
  | zero => simp
  | succ k =>
    have hN : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hb : ∀ r < k + 1, contractedJB mConst lConst r ≠ 0 := by
      intro r _; cases r with
      | zero => exact inv_ne_zero (hml 1 le_rfl).1
      | succ r =>
        rw [contractedJB_succ]
        have h1 := hml (r + 1) (by omega); have h2 := hml (r + 2) (by omega)
        exact inv_ne_zero (mul_ne_zero (mul_ne_zero h1.1 h2.1) (pow_ne_zero 2 h1.2))
    rw [jFraction_eq_mobiusAct_jResolventMatrix _ _ (k + 1) hb w ((0 : ℂ) : OnePoint ℂ),
      jResolventMatrix_eq _ _ hN w,
      evenSFraction_eq_mobiusAct_resolventMatrix _ _ hN w ((0 : ℂ) : OnePoint ℂ),
      resolventMatrix_even _ _ hN w,
      jPolyP_contracted_eq_scale_mul_stieltjesPPlus hml (k + 1),
      jPolyQ_contracted_eq_scale_mul_stieltjesQPlus hml (k + 1)]
    set s : ℂ := (contractionScale mConst lConst (k + 1) : ℂ)
    have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (contractionScale_ne_zero hml (k + 1))
    set pVal : ℂ := Polynomial.aeval w (stieltjesPPlus (fun j ↦ Polynomial.C (mConst j))
      (fun j ↦ Polynomial.C (lConst j)) (2 * (k + 1)))
    have hp_aeval : Polynomial.aeval w (Polynomial.C (contractionScale mConst lConst (k + 1)) *
        stieltjesPPlus (fun j ↦ Polynomial.C (mConst j)) (fun j ↦ Polynomial.C (lConst j))
          (2 * (k + 1))) = s * pVal := by simp [s, pVal]
    have hq_aeval : Polynomial.aeval w (Polynomial.C (contractionScale mConst lConst (k + 1)) *
        stieltjesQPlus (fun j ↦ Polynomial.C (mConst j)) (fun j ↦ Polynomial.C (lConst j))
          (2 * (k + 1))) = s * Polynomial.aeval w (stieltjesQPlus
        (fun j ↦ Polynomial.C (mConst j)) (fun j ↦ Polynomial.C (lConst j)) (2 * (k + 1))) := by
      simp [s]
    rw [hp_aeval, hq_aeval]
    by_cases hp0 : pVal = 0
    · rw [mobiusAct_coe_of_eq_zero (by simp [hp0]), mobiusAct_coe_of_eq_zero (by simp [hp0])]
    · rw [mobiusAct_coe_eq_div (by simpa using mul_ne_zero hs hp0),
        mobiusAct_coe_eq_div (by simpa using hp0)]
      simp [mul_div_mul_left _ _ hs]

/-- Exact series-term identity $\frac{(P_i(0))^2}{\tilde{b}_i} = m_{i+1}$. -/
theorem jPolyP_eval_zero_sq_div_bTilde {mConst lConst : ℕ → ℝ}
    (hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0) (i : ℕ) :
    ((jPolyP (contractedJA mConst lConst) (contractedJB mConst lConst) i).eval 0) ^ 2 /
        bTilde mConst lConst i = mConst (i + 1) := by
  rw [jPolyP_contracted_eq_scale_mul_stieltjesPPlus hml i, Polynomial.eval_mul, Polynomial.eval_C,
    stieltjesPPlus_even_eval_zero, mul_one, bTilde_eq_inv_mul_contractionScale_sq hml i]
  field_simp [contractionScale_ne_zero hml i, (hml (i + 1) (by omega)).1]

/-- Exact series-term identity $\frac{(Q_i(0))^2}{\tilde{b}_i} = m_{i+1} (\sum_{r=1}^i l_r)^2$. -/
theorem jPolyQ_eval_zero_sq_div_bTilde {mConst lConst : ℕ → ℝ}
    (hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0) (i : ℕ) :
    ((jPolyQ (contractedJA mConst lConst) (contractedJB mConst lConst) i).eval 0) ^ 2 /
        bTilde mConst lConst i =
      mConst (i + 1) * (∑ r ∈ Finset.Icc 1 i, lConst r) ^ 2 := by
  rw [jPolyQ_contracted_eq_scale_mul_stieltjesQPlus hml i, Polynomial.eval_mul, Polynomial.eval_C,
    stieltjesQPlus_even_eval_zero, bTilde_eq_inv_mul_contractionScale_sq hml i]
  simp only [Polynomial.eval_C]
  field_simp [contractionScale_ne_zero hml i, (hml (i + 1) (by omega)).1]

/-! ### 3. Positive-Atom Stieltjes Upper-Half-Plane Invariance and Negative-Axis Monotonicity -/

/-- Membership in $\overline{\mathbb{C}_+} \cup \{\infty\}$ on `OnePoint ℂ`. -/
def InClosedUHPOrInfty (u : OnePoint ℂ) : Prop :=
  u = ∞ ∨ ∃ z : ℂ, u = ↑z ∧ 0 ≤ z.im

/-- Defining equivalence for `InClosedUHPOrInfty`. -/
@[simp, grind =]
theorem inClosedUHPOrInfty_iff (u : OnePoint ℂ) :
    InClosedUHPOrInfty u ↔ u = ∞ ∨ ∃ z : ℂ, u = ↑z ∧ 0 ≤ z.im := Iff.rfl

/-- The point at infinity belongs to `InClosedUHPOrInfty`. -/
theorem inClosedUHPOrInfty_infty : InClosedUHPOrInfty ∞ := Or.inl rfl

/-- A finite complex point `↑z` belongs to `InClosedUHPOrInfty` iff `0 ≤ z.im`. -/
theorem inClosedUHPOrInfty_coe_iff (z : ℂ) :
    InClosedUHPOrInfty (z : OnePoint ℂ) ↔ 0 ≤ z.im := by simp [InClosedUHPOrInfty]

private lemma im_inv_nonpos_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : z⁻¹.im ≤ 0 := by
  rw [Complex.inv_im]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (Complex.normSq_nonneg z)

/-- Any real constant translation `stepMatrixL (C l) w` (`l : ℝ`) preserves `InClosedUHPOrInfty`. -/
theorem stepMatrixL_const_preserves_closedUHP (l : ℝ) (w : ℂ) {u : OnePoint ℂ}
    (hu : InClosedUHPOrInfty u) :
    InClosedUHPOrInfty (mobiusAct (stepMatrixL (Polynomial.C l) w) u) := by
  rw [mobiusAct_stepMatrixL]
  rcases hu with rfl | ⟨z, rfl, hz⟩
  · simp
  · rw [onePointAdd_coe, inClosedUHPOrInfty_coe_iff]
    have haeval : Polynomial.aeval w (Polynomial.C l) = (l : ℂ) := by simp
    rw [haeval, Complex.add_im, Complex.ofReal_im, zero_add]; exact hz

/-- For `0 < m`, `0 < w.im`, and any `u` in `InClosedUHPOrInfty` with `u ≠ ↑0`, the step matrix
`stepMatrixM (C m) w` maps `u` to a finite `↑z` with `0 < z.im` and `‖z‖ ≤ (m * w.im)⁻¹`. -/
theorem stepMatrixM_const_maps_to_openUHP_disc {m : ℝ} (hm : 0 < m) {w : ℂ} (hw : 0 < w.im)
    {u : OnePoint ℂ} (hu : InClosedUHPOrInfty u) (hu0 : u ≠ ((0 : ℂ) : OnePoint ℂ)) :
    ∃ z : ℂ, mobiusAct (stepMatrixM (Polynomial.C m) w) u = ↑z ∧
      0 < z.im ∧ ‖z‖ ≤ (m * w.im)⁻¹ := by
  rw [mobiusAct_stepMatrixM]
  have haeval : Polynomial.aeval w (Polynomial.C m) = (m : ℂ) := by simp
  rw [haeval]
  have hmim : 0 < m * w.im := mul_pos hm hw
  have hv_ex : ∃ v : ℂ, onePointInv u = ↑v ∧ v.im ≤ 0 := by
    rcases hu with rfl | ⟨ζ, rfl, hζ⟩
    · exact ⟨0, onePointInv_infty, by simp⟩
    · exact ⟨ζ⁻¹, onePointInv_coe_of_ne_zero (fun h ↦ hu0 (by simp [h])),
        im_inv_nonpos_of_im_nonneg hζ⟩
  obtain ⟨v, hv_eq, hvim⟩ := hv_ex
  rw [hv_eq, onePointAdd_coe]
  set ξ : ℂ := -w * (m : ℂ) + v
  have hξim : ξ.im ≤ -(m * w.im) := by
    have hwim : (-w * (m : ℂ)).im = -(m * w.im) := by
      rw [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    linarith [Complex.add_im (-w * (m : ℂ)) v]
  have hξneg : ξ.im < 0 := by linarith
  have hξne : ξ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hξneg; exact lt_irrefl 0 hξneg
  refine ⟨ξ⁻¹, onePointInv_coe_of_ne_zero hξne, ?_, ?_⟩
  · rw [Complex.inv_im]; exact div_pos (neg_pos.mpr hξneg) (Complex.normSq_pos.mpr hξne)
  · rw [norm_inv]
    have hnorm : m * w.im ≤ ‖ξ‖ := by
      calc
        m * w.im ≤ -ξ.im := by linarith
        _ = (-ξ).im := by simp
        _ ≤ |(-ξ).im| := le_abs_self (-ξ).im
        _ ≤ ‖-ξ‖ := Complex.abs_im_le_norm (-ξ)
        _ = ‖ξ‖ := norm_neg ξ
    exact inv_anti₀ hmim hnorm

/-- On all of `InClosedUHPOrInfty`, `stepMatrixM (C m) w` (`0 < m`, `0 < w.im`) maps `u` to a
finite complex point `↑z` with `0 ≤ z.im` and `‖z‖ ≤ (m * w.im)⁻¹`. -/
theorem stepMatrixM_const_maps_to_closedUHP_disc {m : ℝ} (hm : 0 < m) {w : ℂ} (hw : 0 < w.im)
    {u : OnePoint ℂ} (hu : InClosedUHPOrInfty u) :
    ∃ z : ℂ, mobiusAct (stepMatrixM (Polynomial.C m) w) u = ↑z ∧
      0 ≤ z.im ∧ ‖z‖ ≤ (m * w.im)⁻¹ := by
  by_cases hu0 : u = ((0 : ℂ) : OnePoint ℂ)
  · subst hu0
    refine ⟨0, ?_, le_rfl, ?_⟩
    · rw [mobiusAct_stepMatrixM, onePointInv_zero, onePointAdd_infty, onePointInv_infty]
    · rw [norm_zero]; exact inv_nonneg.mpr (mul_nonneg hm.le hw.le)
  · obtain ⟨z, hz, hzim, hznorm⟩ := stepMatrixM_const_maps_to_openUHP_disc hm hw hu hu0
    exact ⟨z, hz, hzim.le, hznorm⟩

/-- For positive constant S-fraction atoms and `0 < w.im`, every finite resolvent matrix
`resolventMatrix ... k w` (`k ≥ 3`) maps all of `InClosedUHPOrInfty` into `{↑z | 0 < z.im}` inside
the Stieltjes disc `‖z‖ ≤ (mConst 1 * w.im)⁻¹`. -/
theorem resolventMatrix_const_maps_to_openUHP_disc_of_three_le {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {w : ℂ} (hw : 0 < w.im)
    {k : ℕ} (hk : 3 ≤ k) {u : OnePoint ℂ} (hu : InClosedUHPOrInfty u) :
    ∃ z : ℂ, mobiusAct
        (resolventMatrix (fun j ↦ Polynomial.C (mConst j)) (fun j ↦ Polynomial.C (lConst j)) k w)
        u = ↑z ∧ 0 < z.im ∧ ‖z‖ ≤ (mConst 1 * w.im)⁻¹ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction r generalizing u with
  | zero =>
    change ∃ z : ℂ, mobiusAct
        (resolventMatrix (fun j ↦ Polynomial.C (mConst j)) (fun j ↦ Polynomial.C (lConst j)) 3 w)
        u = ↑z ∧ 0 < z.im ∧ ‖z‖ ≤ (mConst 1 * w.im)⁻¹
    rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, resolventMatrix_two_mul_add_one,
      show (2 * 1 : ℕ) = 2 * 0 + 2 by rfl, resolventMatrix_two_mul_add_two,
      show (2 * 0 + 1 : ℕ) = 2 * 0 + 1 by rfl, resolventMatrix_two_mul_add_one,
      resolventMatrix_zero, one_mul, mobiusAct_mul (by simp), mobiusAct_mul (by simp)]
    obtain ⟨v, hv_eq, hvim, _⟩ :=
      stepMatrixM_const_maps_to_closedUHP_disc (hpos 2 (by omega)).1 hw hu
    rw [hv_eq, mobiusAct_stepMatrixL, onePointAdd_coe]
    have haeval : Polynomial.aeval w (Polynomial.C (lConst 1)) = (lConst 1 : ℂ) := by simp
    rw [haeval]
    set v1 : ℂ := (lConst 1 : ℂ) + v
    have hv1_im : 0 ≤ v1.im := by rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hvim
    have hv1_ne : v1 ≠ 0 := by
      intro h0
      have hv_re : v = -((lConst 1 : ℂ)) := eq_neg_of_add_eq_zero_right h0
      have hzim_eq : v.im = 0 := by rw [hv_re, Complex.neg_im, Complex.ofReal_im, neg_zero]
      have hv0 : v = 0 := by
        by_contra hv_ne
        have hu0 : u ≠ ((0 : ℂ) : OnePoint ℂ) := fun hu_eq ↦ by
          rw [hu_eq, mobiusAct_stepMatrixM, onePointInv_zero, onePointAdd_infty,
            onePointInv_infty] at hv_eq
          exact hv_ne (OnePoint.coe_eq_coe.mp hv_eq.symm)
        obtain ⟨v', hv'_eq, hv'_im, _⟩ :=
          stepMatrixM_const_maps_to_openUHP_disc (hpos 2 (by omega)).1 hw hu hu0
        rw [hv_eq, OnePoint.coe_eq_coe] at hv'_eq; subst hv'_eq; linarith
      have h0' : (lConst 1 : ℂ) + 0 = 0 := by simpa [v1, hv0] using h0
      rw [add_zero, Complex.ofReal_eq_zero] at h0'
      exact (hpos 1 le_rfl).2.ne' h0'
    refine stepMatrixM_const_maps_to_openUHP_disc (hpos 1 le_rfl).1 hw
      ((inClosedUHPOrInfty_coe_iff v1).mpr hv1_im) ?_
    simpa [OnePoint.coe_eq_coe] using hv1_ne
  | succ r ih =>
    have hstep : resolventMatrix (fun j ↦ Polynomial.C (mConst j))
        (fun j ↦ Polynomial.C (lConst j)) (r + 1 + 3) w =
        if (r + 3) % 2 = 0 then
          resolventMatrix (fun j ↦ Polynomial.C (mConst j)) (fun j ↦ Polynomial.C (lConst j))
            (r + 3) w * stepMatrixM (Polynomial.C (mConst ((r + 3) / 2 + 1))) w
        else
          resolventMatrix (fun j ↦ Polynomial.C (mConst j)) (fun j ↦ Polynomial.C (lConst j))
            (r + 3) w * stepMatrixL (Polynomial.C (lConst ((r + 3) / 2 + 1))) w := by
      rw [show r + 1 + 3 = (r + 3) + 1 by omega, resolventMatrix_def]
    rw [hstep]
    split_ifs with hmod
    · rw [mobiusAct_mul (by simp)]
      obtain ⟨ζ, hζ, hζim, _⟩ :=
        stepMatrixM_const_maps_to_closedUHP_disc (hpos _ (Nat.succ_pos _)).1 hw hu
      rw [hζ]; exact ih ((inClosedUHPOrInfty_coe_iff ζ).mpr hζim) (by omega)
    · rw [mobiusAct_mul (by simp)]
      exact ih (stepMatrixL_const_preserves_closedUHP (lConst ((r + 3) / 2 + 1)) w hu) (by omega)

/-- For positive constant S-fraction atoms and `0 < w.im`, every resolvent matrix
`resolventMatrix ... k w` (`k ≥ 1`) maps `u = ↑0` (`k ≥ 2`), `u = ∞`, or `u = ↑ζ` (`0 < ζ.im`)
into `{↑z | 0 < z.im}` inside the Stieltjes disc `‖z‖ ≤ (mConst 1 * w.im)⁻¹`. -/
theorem resolventMatrix_const_maps_to_openUHP_disc {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {w : ℂ} (hw : 0 < w.im)
    {k : ℕ} (hk : 1 ≤ k) {u : OnePoint ℂ}
    (hu : (∃ ζ : ℂ, u = ↑ζ ∧ 0 < ζ.im) ∨ u = ∞ ∨ (2 ≤ k ∧ u = ((0 : ℂ) : OnePoint ℂ))) :
    ∃ z : ℂ, mobiusAct
        (resolventMatrix (fun j ↦ Polynomial.C (mConst j)) (fun j ↦ Polynomial.C (lConst j)) k w)
        u = ↑z ∧ 0 < z.im ∧ ‖z‖ ≤ (mConst 1 * w.im)⁻¹ := by
  have hu_closed : InClosedUHPOrInfty u := by
    rcases hu with ⟨ζ, rfl, hζ⟩ | rfl | ⟨_, rfl⟩
    · exact (inClosedUHPOrInfty_coe_iff ζ).mpr hζ.le
    · exact inClosedUHPOrInfty_infty
    · exact (inClosedUHPOrInfty_coe_iff 0).mpr le_rfl
  rcases Nat.lt_trichotomy k 2 with hk1 | rfl | hk3
  · obtain rfl : k = 1 := by omega
    have hu0 : u ≠ ((0 : ℂ) : OnePoint ℂ) := by
      rcases hu with ⟨ζ, rfl, hζ⟩ | rfl | ⟨h2, _⟩
      · intro h; rw [OnePoint.coe_eq_coe.mp h, Complex.zero_im] at hζ; exact lt_irrefl 0 hζ
      · simp
      · omega
    rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, resolventMatrix_two_mul_add_one,
      resolventMatrix_zero, one_mul]
    exact stepMatrixM_const_maps_to_openUHP_disc (hpos 1 le_rfl).1 hw hu_closed hu0
  · rw [show (2 : ℕ) = 2 * 0 + 2 by rfl, resolventMatrix_two_mul_add_two,
      show (2 * 0 + 1 : ℕ) = 2 * 0 + 1 by rfl, resolventMatrix_two_mul_add_one,
      resolventMatrix_zero, one_mul, mobiusAct_mul (by simp)]
    have hLclosed := stepMatrixL_const_preserves_closedUHP (lConst 1) w hu_closed
    have hLne0 : mobiusAct (stepMatrixL (Polynomial.C (lConst 1)) w) u ≠
        ((0 : ℂ) : OnePoint ℂ) := by
      rw [mobiusAct_stepMatrixL]
      have haeval : Polynomial.aeval w (Polynomial.C (lConst 1)) = (lConst 1 : ℂ) := by simp
      rw [haeval]
      rcases hu with ⟨ζ, rfl, hζ⟩ | rfl | ⟨_, rfl⟩
      · rw [onePointAdd_coe, ne_eq, OnePoint.coe_eq_coe]; intro h0
        have him := congr_arg Complex.im h0
        rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.zero_im] at him; linarith
      · simp
      · rw [onePointAdd_coe, add_zero, ne_eq, OnePoint.coe_eq_coe, Complex.ofReal_eq_zero]
        exact (hpos 1 le_rfl).2.ne'
    exact stepMatrixM_const_maps_to_openUHP_disc (hpos 1 le_rfl).1 hw hLclosed hLne0
  · exact resolventMatrix_const_maps_to_openUHP_disc_of_three_le hpos hw hk3 hu_closed

private lemma stieltjesPPlus_neg_eval_pair {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {x : ℝ} (hx : 0 < x) (j : ℕ) :
    let m := fun r ↦ Polynomial.C (mConst r)
    let l := fun r ↦ Polynomial.C (lConst r)
    (stieltjesPPlus m l (2 * j)).eval (-x) ≥
      1 + (if j = 0 then 0 else x * mConst 1 * ∑ r ∈ Finset.Icc 1 j, lConst r) ∧
    (stieltjesPPlus m l (2 * j + 1)).eval (-x) ≥
      x * ∑ r ∈ Finset.Icc 1 (j + 1), mConst r := by
  classical
  intro m l
  induction j with
  | zero =>
    refine ⟨by simp, ?_⟩
    simp only [Finset.Icc_self, Finset.sum_singleton, mul_zero, zero_add, stieltjesPPlus_one,
      Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_C, m]
    nlinarith
  | succ j ih =>
    have hev : (stieltjesPPlus m l (2 * (j + 1))).eval (-x) ≥
        1 + x * mConst 1 * ∑ r ∈ Finset.Icc 1 (j + 1), lConst r := by
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, stieltjesPPlus_even_succ]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, l]
      have hl_pos : 0 < lConst (j + 1) := (hpos (j + 1) (by omega)).2
      have hsum_m : mConst 1 ≤ ∑ r ∈ Finset.Icc 1 (j + 1), mConst r :=
        Finset.single_le_sum (fun r hr ↦ (hpos r (Finset.mem_Icc.mp hr).1).1.le) (by simp)
      have hterm1 : x * mConst 1 * lConst (j + 1) ≤
          lConst (j + 1) * (stieltjesPPlus m l (2 * j + 1)).eval (-x) := by
        have hstep : x * mConst 1 ≤ (stieltjesPPlus m l (2 * j + 1)).eval (-x) := by
          have := mul_le_mul_of_nonneg_left hsum_m hx.le; linarith [ih.2]
        nlinarith
      have hIcc : Finset.Icc 1 (j + 1) = Insert.insert (j + 1) (Finset.Icc 1 j) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      by_cases hj : j = 0
      · subst hj
        have h0 : (stieltjesPPlus m l 0).eval (-x) = 1 := by simp
        have hmt : Finset.Icc 1 0 = ∅ := by ext r; simp
        simp only [mul_zero, zero_add] at hterm1
        rw [show 2 * 0 = 0 by rfl, h0, hmt, Finset.sum_empty, add_zero]; linarith
      · simp only [hj, ↓reduceIte] at ih
        have hdist : 1 + x * mConst 1 * (lConst (j + 1) + ∑ r ∈ Finset.Icc 1 j, lConst r) =
            (1 + x * mConst 1 * ∑ r ∈ Finset.Icc 1 j, lConst r) + x * mConst 1 * lConst (j + 1) :=
          by ring
        linarith [ih.1]
    refine ⟨by simpa using hev, ?_⟩
    rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega, stieltjesPPlus_odd_succ]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, m]
    have hm_pos : 0 < mConst (j + 2) := (hpos (j + 2) (by omega)).1
    have hp_ge1 : 1 ≤ (stieltjesPPlus m l (2 * (j + 1))).eval (-x) := by
      have hnonneg : 0 ≤ x * mConst 1 * ∑ r ∈ Finset.Icc 1 (j + 1), lConst r :=
        mul_nonneg (mul_nonneg hx.le (hpos 1 le_rfl).1.le)
          (Finset.sum_nonneg fun r hr ↦ (hpos r (Finset.mem_Icc.mp hr).1).2.le)
      linarith
    have hIcc : Finset.Icc 1 (j + 1 + 1) = Insert.insert (j + 2) (Finset.Icc 1 (j + 1)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have h1 : 1 ≤ (stieltjesPPlus m l (2 * j + 2)).eval (-x) := by
      simpa [show 2 * (j + 1) = 2 * j + 2 by omega] using hp_ge1
    have hmul : x * mConst (j + 2) ≤
        -(-x * mConst (j + 2) * (stieltjesPPlus m l (2 * j + 2)).eval (-x)) := by
      have h2 : 0 ≤ x * mConst (j + 2) := mul_nonneg hx.le hm_pos.le; nlinarith
    linarith [ih.2]

/-- Negative-real-axis lower bound for even-index Stieltjes polynomials (`j ≥ 1`, `x > 0`):
$P_{2j}^+(-x) \ge 1 + x m_1 \sum_{r=1}^j l_r$. -/
theorem stieltjesPPlus_even_eval_neg_ge {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {x : ℝ} (hx : 0 < x) {j : ℕ} (hj : 1 ≤ j) :
    1 + x * mConst 1 * ∑ r ∈ Finset.Icc 1 j, lConst r ≤
      (stieltjesPPlus (fun r ↦ Polynomial.C (mConst r)) (fun r ↦ Polynomial.C (lConst r))
        (2 * j)).eval (-x) := by
  have hj0 : j ≠ 0 := by omega
  simpa [hj0] using (stieltjesPPlus_neg_eval_pair hpos hx j).1

/-- Negative-real-axis lower bound for odd-index Stieltjes polynomials (`j ≥ 1`, `x > 0`):
$P_{2j-1}^+(-x) \ge x \sum_{r=1}^j m_r$. -/
theorem stieltjesPPlus_odd_eval_neg_ge {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {x : ℝ} (hx : 0 < x) {j : ℕ} (hj : 1 ≤ j) :
    x * ∑ r ∈ Finset.Icc 1 j, mConst r ≤
      (stieltjesPPlus (fun r ↦ Polynomial.C (mConst r)) (fun r ↦ Polynomial.C (lConst r))
        (2 * j - 1)).eval (-x) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega]
  exact (stieltjesPPlus_neg_eval_pair hpos hx r).2

/-- Strict positivity of $P_{2j}^+(-x)$ (`j : ℕ`) and $P_{2j-1}^+(-x)$ (`j ≥ 1`) for `x > 0`. -/
theorem stieltjesPPlus_eval_neg_pos {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {x : ℝ} (hx : 0 < x) :
    (∀ j : ℕ, 0 < (stieltjesPPlus (fun r ↦ Polynomial.C (mConst r))
        (fun r ↦ Polynomial.C (lConst r)) (2 * j)).eval (-x)) ∧
      (∀ j ≥ 1, 0 < (stieltjesPPlus (fun r ↦ Polynomial.C (mConst r))
        (fun r ↦ Polynomial.C (lConst r)) (2 * j - 1)).eval (-x)) := by
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · cases j with
    | zero => simp
    | succ j =>
      have hnonneg : 0 ≤ x * mConst 1 * ∑ r ∈ Finset.Icc 1 (j + 1), lConst r :=
        mul_nonneg (mul_nonneg hx.le (hpos 1 le_rfl).1.le)
          (Finset.sum_nonneg fun r hr ↦ (hpos r (Finset.mem_Icc.mp hr).1).2.le)
      linarith [stieltjesPPlus_even_eval_neg_ge hpos hx (Nat.succ_le_succ (Nat.zero_le j))]
  · have hsum_pos : 0 < ∑ r ∈ Finset.Icc 1 j, mConst r :=
      Finset.sum_pos (fun r hr ↦ (hpos r (Finset.mem_Icc.mp hr).1).1) ⟨1, by simp [hj]⟩
    linarith [stieltjesPPlus_odd_eval_neg_ge hpos hx hj, mul_pos hx hsum_pos]

/-- Gap identity on the negative real axis (`N ≥ 1`, `x > 0`):
$\frac{Q_{2N-1}^+(-x)}{P_{2N-1}^+(-x)} - \frac{Q_{2N}^+(-x)}{P_{2N}^+(-x)} =
  (P_{2N-1}^+(-x) P_{2N}^+(-x))^{-1}$. -/
theorem stieltjes_convergent_gap_neg {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {x : ℝ} (hx : 0 < x)
    {N : ℕ} (hN : 1 ≤ N) :
    let m := fun r ↦ Polynomial.C (mConst r)
    let l := fun r ↦ Polynomial.C (lConst r)
    (stieltjesQPlus m l (2 * N - 1)).eval (-x) / (stieltjesPPlus m l (2 * N - 1)).eval (-x) -
        (stieltjesQPlus m l (2 * N)).eval (-x) / (stieltjesPPlus m l (2 * N)).eval (-x) =
      ((stieltjesPPlus m l (2 * N - 1)).eval (-x) * (stieltjesPPlus m l (2 * N)).eval (-x))⁻¹ := by
  intro m l
  have hp_pos := stieltjesPPlus_eval_neg_pos hpos hx
  have hw := congr_arg (Polynomial.eval (-x)) (stieltjes_wronskian_even_poly m l hN)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one] at hw
  rw [div_sub_div _ _ (hp_pos.2 N hN).ne' (hp_pos.1 N).ne',
    mul_comm ((stieltjesPPlus m l (2 * N - 1)).eval (-x)) ((stieltjesQPlus m l (2 * N)).eval (-x)),
    hw, one_div]

/-- Strict monotonicity of even Stieltjes convergents on the negative real axis (`x > 0`):
$Q_{2j}^+(-x) / P_{2j}^+(-x) < Q_{2j+2}^+(-x) / P_{2j+2}^+(-x)$ for all `j : ℕ`. -/
theorem stieltjes_even_convergent_strictMono {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {x : ℝ} (hx : 0 < x) (j : ℕ) :
    let m := fun r ↦ Polynomial.C (mConst r)
    let l := fun r ↦ Polynomial.C (lConst r)
    (stieltjesQPlus m l (2 * j)).eval (-x) / (stieltjesPPlus m l (2 * j)).eval (-x) <
      (stieltjesQPlus m l (2 * (j + 1))).eval (-x) /
        (stieltjesPPlus m l (2 * (j + 1))).eval (-x) := by
  intro m l
  have hp := stieltjesPPlus_eval_neg_pos hpos hx
  have hp0 : 0 < (stieltjesPPlus m l (2 * j)).eval (-x) := hp.1 j
  have hp2 : 0 < (stieltjesPPlus m l (2 * (j + 1))).eval (-x) := hp.1 (j + 1)
  have hl_pos : 0 < lConst (j + 1) := (hpos (j + 1) (by omega)).2
  have hw : (stieltjesQPlus m l (2 * j + 1)).eval (-x) * (stieltjesPPlus m l (2 * j)).eval (-x) -
      (stieltjesQPlus m l (2 * j)).eval (-x) * (stieltjesPPlus m l (2 * j + 1)).eval (-x) = 1 := by
    have h := congr_arg (Polynomial.eval (-x))
      (stieltjes_wronskian_odd_poly m l (Nat.succ_le_succ (Nat.zero_le j)))
    simpa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
      show 2 * (j + 1) - 2 = 2 * j by omega] using h
  have hdiff :
      (stieltjesQPlus m l (2 * (j + 1))).eval (-x) / (stieltjesPPlus m l (2 * (j + 1))).eval (-x) -
        (stieltjesQPlus m l (2 * j)).eval (-x) / (stieltjesPPlus m l (2 * j)).eval (-x) =
      lConst (j + 1) / ((stieltjesPPlus m l (2 * j)).eval (-x) *
        (stieltjesPPlus m l (2 * (j + 1))).eval (-x)) := by
    have hq_ev : (stieltjesQPlus m l (2 * (j + 1))).eval (-x) =
        (stieltjesQPlus m l (2 * j)).eval (-x) +
          lConst (j + 1) * (stieltjesQPlus m l (2 * j + 1)).eval (-x) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, stieltjesQPlus_even_succ]; simp [l]
    have hp_ev : (stieltjesPPlus m l (2 * (j + 1))).eval (-x) =
        (stieltjesPPlus m l (2 * j)).eval (-x) +
          lConst (j + 1) * (stieltjesPPlus m l (2 * j + 1)).eval (-x) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, stieltjesPPlus_even_succ]; simp [l]
    rw [hq_ev, hp_ev]
    have hp2' : (stieltjesPPlus m l (2 * j)).eval (-x) +
        lConst (j + 1) * (stieltjesPPlus m l (2 * j + 1)).eval (-x) ≠ 0 := by
      rw [← hp_ev]; exact hp2.ne'
    field_simp [hp0.ne', hp2']; linear_combination lConst (j + 1) * hw
  have hrhs : 0 < lConst (j + 1) / ((stieltjesPPlus m l (2 * j)).eval (-x) *
      (stieltjesPPlus m l (2 * (j + 1))).eval (-x)) := div_pos hl_pos (mul_pos hp0 hp2)
  linarith

/-- Strict antitonicity of odd Stieltjes convergents on the negative real axis (`x > 0`, `j ≥ 1`):
$Q_{2j+1}^+(-x) / P_{2j+1}^+(-x) < Q_{2j-1}^+(-x) / P_{2j-1}^+(-x)$. -/
theorem stieltjes_odd_convergent_strictAnti {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {x : ℝ} (hx : 0 < x) {j : ℕ} (hj : 1 ≤ j) :
    let m := fun r ↦ Polynomial.C (mConst r)
    let l := fun r ↦ Polynomial.C (lConst r)
    (stieltjesQPlus m l (2 * j + 1)).eval (-x) / (stieltjesPPlus m l (2 * j + 1)).eval (-x) <
      (stieltjesQPlus m l (2 * j - 1)).eval (-x) / (stieltjesPPlus m l (2 * j - 1)).eval (-x) := by
  intro m l
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hp := stieltjesPPlus_eval_neg_pos hpos hx
  have hp1 : 0 < (stieltjesPPlus m l (2 * r + 1)).eval (-x) := by
    simpa [show 2 * (r + 1) - 1 = 2 * r + 1 by omega] using
      hp.2 (r + 1) (Nat.succ_le_succ (Nat.zero_le r))
  have hp3 : 0 < (stieltjesPPlus m l (2 * r + 3)).eval (-x) := by
    simpa [show 2 * (r + 2) - 1 = 2 * r + 3 by omega] using hp.2 (r + 2) (by omega)
  have hm_pos : 0 < mConst (r + 2) := (hpos (r + 2) (by omega)).1
  have hw : (stieltjesQPlus m l (2 * r + 1)).eval (-x) *
        (stieltjesPPlus m l (2 * r + 2)).eval (-x) -
      (stieltjesQPlus m l (2 * r + 2)).eval (-x) *
        (stieltjesPPlus m l (2 * r + 1)).eval (-x) = 1 := by
    have h := congr_arg (Polynomial.eval (-x))
      (stieltjes_wronskian_even_poly m l (Nat.succ_le_succ (Nat.zero_le r)))
    simpa [show 2 * (r + 1) - 1 = 2 * r + 1 by omega,
      show 2 * (r + 1) = 2 * r + 2 by omega] using h
  rw [show 2 * (r + 1) + 1 = 2 * r + 3 by omega, show 2 * (r + 1) - 1 = 2 * r + 1 by omega]
  have hdiff :
      (stieltjesQPlus m l (2 * r + 1)).eval (-x) / (stieltjesPPlus m l (2 * r + 1)).eval (-x) -
        (stieltjesQPlus m l (2 * r + 3)).eval (-x) / (stieltjesPPlus m l (2 * r + 3)).eval (-x) =
      (x * mConst (r + 2)) / ((stieltjesPPlus m l (2 * r + 1)).eval (-x) *
        (stieltjesPPlus m l (2 * r + 3)).eval (-x)) := by
    have hq_odd : (stieltjesQPlus m l (2 * r + 3)).eval (-x) =
        (stieltjesQPlus m l (2 * r + 1)).eval (-x) +
          x * mConst (r + 2) * (stieltjesQPlus m l (2 * r + 2)).eval (-x) := by
      rw [stieltjesQPlus_odd_succ]; simp only [Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, m]; ring
    have hp_odd : (stieltjesPPlus m l (2 * r + 3)).eval (-x) =
        (stieltjesPPlus m l (2 * r + 1)).eval (-x) +
          x * mConst (r + 2) * (stieltjesPPlus m l (2 * r + 2)).eval (-x) := by
      rw [stieltjesPPlus_odd_succ]; simp only [Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, m]; ring
    rw [hq_odd, hp_odd]
    have hp3' : (stieltjesPPlus m l (2 * r + 1)).eval (-x) +
        x * mConst (r + 2) * (stieltjesPPlus m l (2 * r + 2)).eval (-x) ≠ 0 := by
      rw [← hp_odd]; exact hp3.ne'
    field_simp [hp1.ne', hp3']; linear_combination x * mConst (r + 2) * hw
  have hrhs : 0 < (x * mConst (r + 2)) / ((stieltjesPPlus m l (2 * r + 1)).eval (-x) *
      (stieltjesPPlus m l (2 * r + 3)).eval (-x)) := div_pos (mul_pos hx hm_pos) (mul_pos hp1 hp3)
  linarith

end Papers.arxiv_2501_05853

end

end
