module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Ramaharo, "The bracket polynomial of
   the Celtic link shadow $CK_4^{2n}$", arXiv:2508.10410, https://arxiv.org/abs/2508.10410.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10410.CelticRecursion
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed-Form Bracket Polynomial, Generating Function, and Coefficients of $CK_4^{2n}$

Formalization of Section 3 (Theorem 3.3, matrix recurrence (3.11), generating function (3.12),
and Table 1) of Franck Ramaharo, *The bracket polynomial of the Celtic link shadow $CK_4^{2n}$*
(`arXiv:2508.10410`).

## Main definitions

* `Papers.arxiv_2508_10410.celticStatesMatrix2`: the $2 \times 2$ states matrix
  $M = \begin{pmatrix} x^2 + 3x + 3 & x + 1 \\ x + 2 & x + 1 \end{pmatrix}$.
* `Papers.arxiv_2508_10410.celticGeneratingSeries`: the formal generating function
  $\mathit{CK}(x, y) = \sum_{n \ge 1} \langle \mathit{CK}_4^{2n} \rangle y^n$ in
  `PowerSeries (Polynomial ℤ)`.

## Main results

* `Papers.arxiv_2508_10410.celticBracket_matrix_form`: matrix power formula
  (3.11) expressing
  $(\langle \mathit{CK}_4^{2(n+1)} \rangle,
    \langle V_2^{2n+1} \mathit{CK}_4^{2(n+1)} \rangle)^\intercal$
  as $M(x)^n (x^2 + x, x)^\intercal$.
* `Papers.arxiv_2508_10410.celticStatesMatrix2_charpoly` and
  `celticStatesMatrix2_charpoly_factored`: characteristic polynomial
  $\chi(M, \lambda) = (\lambda - \frac{p - q}{2})(\lambda - \frac{p + q}{2})$.
* `Papers.arxiv_2508_10410.shadowBracket_celticShadow_closedForm` and
  `shadowBracket_celticShadow_real_closedForm`: Theorem 3.3 (Equation (3.10)) and its
  companion closed form for $\langle V_2^{2n-1} \mathit{CK}_4^{2n} \rangle$.
* `Papers.arxiv_2508_10410.celticGeneratingSeries_rational_eq` and
  `celticGeneratingSeries_pq_eq`: generating function identities (Equations (3.12)–(3.13)).
* `Papers.arxiv_2508_10410.shadowBracket_celticShadow_table1`: exact polynomial expansions of
  $\langle \mathit{CK}_4^{2n} \rangle$ for $n = 1, \dots, 7$ (Table 1).
-/

public section

namespace Papers.arxiv_2508_10410

open Polynomial Matrix

section MatrixFormAndRecurrence

/-- The $2 \times 2$ states matrix
$M(x) = \begin{pmatrix} x^2 + 3x + 3 & x + 1 \\ x + 2 & x + 1 \end{pmatrix}$
governing the coupled recursion of $\langle \mathit{CK}_4^{2n} \rangle$ and
$\langle V_2^{2n-1} \mathit{CK}_4^{2n} \rangle$ (`main.tex:289-316`). -/
@[expose] def celticStatesMatrix2 {R : Type*} [CommRing R] (x : R) : Matrix (Fin 2) (Fin 2) R :=
  !![x ^ 2 + 3 * x + 3, x + 1; x + 2, x + 1]

theorem celticStatesMatrix2_def {R : Type*} [CommRing R] (x : R) :
    celticStatesMatrix2 x = !![x ^ 2 + 3 * x + 3, x + 1; x + 2, x + 1] := rfl

/-- Initial state vector $\begin{pmatrix} x^2 + x \\ x \end{pmatrix}$ at $n = 1$
($\mathit{CK}_4^2$). -/
@[expose] def celticInitVec2 {R : Type*} [CommRing R] (x : R) : Fin 2 → R :=
  ![x ^ 2 + x, x]

theorem celticInitVec2_def {R : Type*} [CommRing R] (x : R) :
    celticInitVec2 x = ![x ^ 2 + x, x] := rfl

/-- Coupled state vector
$\begin{pmatrix} \langle \mathit{CK}_4^{2(n+1)} \rangle \\
\langle V_2^{2n+1} \mathit{CK}_4^{2(n+1)} \rangle \end{pmatrix}$. -/
@[expose] noncomputable def celticStateVec2 (n : ℕ) : Fin 2 → Polynomial ℤ :=
  ![shadowBracket (celticShadow n), shadowBracket (v21Celtic n)]

theorem celticStateVec2_zero : celticStateVec2 0 = celticInitVec2 Polynomial.X := by
  funext i
  match i with
  | 0 => exact shadowBracket_celticShadow_zero
  | 1 => exact shadowBracket_v21Celtic_zero

theorem celticStateVec2_succ (n : ℕ) :
    celticStateVec2 (n + 1) = (celticStatesMatrix2 Polynomial.X).mulVec (celticStateVec2 n) := by
  funext i
  match i with
  | 0 =>
    simp only [celticStateVec2, celticStatesMatrix2_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      shadowBracket_celticShadow_succ, shadowBracket_v21Celtic_succ]
    ring
  | 1 =>
    simp only [celticStateVec2, celticStatesMatrix2_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      shadowBracket_v21Celtic_succ]
    ring

/-- Matrix power form (Equation (3.11), valid for all $n \ge 0$, corresponding to
$\mathit{CK}_4^{2(n+1)}$ for $n + 1 \ge 1$). -/
theorem celticBracket_matrix_form (n : ℕ) :
    celticStateVec2 n =
      (celticStatesMatrix2 Polynomial.X ^ n).mulVec (celticInitVec2 Polynomial.X) := by
  induction n with
  | zero => simp [celticStateVec2_zero]
  | succ n ih =>
    rw [celticStateVec2_succ, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Second-order scalar linear recurrence for $\langle \mathit{CK}_4^{2(n+1)} \rangle$:
$\langle \mathit{CK}_4^{2(n+3)} \rangle = (x + 2)^2 \langle \mathit{CK}_4^{2(n+2)} \rangle -
(x + 1)^3 \langle \mathit{CK}_4^{2(n+1)} \rangle$. -/
theorem shadowBracket_celticShadow_rec2 (n : ℕ) :
    shadowBracket (celticShadow (n + 2)) =
      (Polynomial.X + 2) ^ 2 * shadowBracket (celticShadow (n + 1)) -
        (Polynomial.X + 1) ^ 3 * shadowBracket (celticShadow n) := by
  have h1 := shadowBracket_celticShadow_succ (n + 1)
  have h0 := shadowBracket_celticShadow_succ n
  have hv1 := shadowBracket_v21Celtic_succ (n + 1)
  calc
    shadowBracket (celticShadow (n + 2))
      = (Polynomial.X + 1) ^ 2 * shadowBracket (celticShadow (n + 1)) +
          ((Polynomial.X + 1) * shadowBracket (v21Celtic (n + 1)) +
            (Polynomial.X + 2) * shadowBracket (celticShadow (n + 1))) := by rw [h1, hv1]
    _ = ((Polynomial.X + 1) ^ 2 + (Polynomial.X + 2)) * shadowBracket (celticShadow (n + 1)) +
          (Polynomial.X + 1) *
            ((Polynomial.X + 1) ^ 2 * shadowBracket (celticShadow n) +
              shadowBracket (v21Celtic (n + 1))) -
          (Polynomial.X + 1) ^ 3 * shadowBracket (celticShadow n) := by ring
    _ = ((Polynomial.X + 1) ^ 2 + (Polynomial.X + 2)) * shadowBracket (celticShadow (n + 1)) +
          (Polynomial.X + 1) * shadowBracket (celticShadow (n + 1)) -
          (Polynomial.X + 1) ^ 3 * shadowBracket (celticShadow n) := by rw [← h0]
    _ = (Polynomial.X + 2) ^ 2 * shadowBracket (celticShadow (n + 1)) -
          (Polynomial.X + 1) ^ 3 * shadowBracket (celticShadow n) := by ring

/-- Second-order scalar linear recurrence for
$\langle V_2^{2n+1} \mathit{CK}_4^{2(n+1)} \rangle$. -/
theorem shadowBracket_v21Celtic_rec2 (n : ℕ) :
    shadowBracket (v21Celtic (n + 2)) =
      (Polynomial.X + 2) ^ 2 * shadowBracket (v21Celtic (n + 1)) -
        (Polynomial.X + 1) ^ 3 * shadowBracket (v21Celtic n) := by
  have h1 := shadowBracket_v21Celtic_succ (n + 1)
  have h0 := shadowBracket_v21Celtic_succ n
  have hc0 := shadowBracket_celticShadow_succ n
  calc
    shadowBracket (v21Celtic (n + 2))
      = (Polynomial.X + 1) * shadowBracket (v21Celtic (n + 1)) +
          (Polynomial.X + 2) * shadowBracket (celticShadow (n + 1)) := h1
    _ = (Polynomial.X + 1) * shadowBracket (v21Celtic (n + 1)) +
          (Polynomial.X + 2) *
            ((Polynomial.X + 1) ^ 2 * shadowBracket (celticShadow n) +
              shadowBracket (v21Celtic (n + 1))) := by rw [hc0]
    _ = ((Polynomial.X + 1) + (Polynomial.X + 2)) * shadowBracket (v21Celtic (n + 1)) +
          (Polynomial.X + 1) ^ 2 *
            ((Polynomial.X + 1) * shadowBracket (v21Celtic n) +
              (Polynomial.X + 2) * shadowBracket (celticShadow n)) -
          (Polynomial.X + 1) ^ 3 * shadowBracket (v21Celtic n) := by ring
    _ = ((Polynomial.X + 1) + (Polynomial.X + 2)) * shadowBracket (v21Celtic (n + 1)) +
          (Polynomial.X + 1) ^ 2 * shadowBracket (v21Celtic (n + 1)) -
          (Polynomial.X + 1) ^ 3 * shadowBracket (v21Celtic n) := by rw [← h0]
    _ = (Polynomial.X + 2) ^ 2 * shadowBracket (v21Celtic (n + 1)) -
          (Polynomial.X + 1) ^ 3 * shadowBracket (v21Celtic n) := by ring

end MatrixFormAndRecurrence

section CharacteristicPolynomialAndClosedForm

/-- Characteristic polynomial of the $2 \times 2$ states matrix $M(x)$:
$\chi(M(x), \lambda) = \lambda^2 - (x + 2)^2 \lambda + (x + 1)^3$. -/
theorem celticStatesMatrix2_charpoly {R : Type*} [CommRing R] (x : R) :
    (celticStatesMatrix2 x).charpoly =
      Polynomial.X ^ 2 - Polynomial.C ((x + 2) ^ 2) * Polynomial.X +
        Polynomial.C ((x + 1) ^ 3) := by
  rw [Matrix.charpoly, Matrix.det_fin_two, celticStatesMatrix2_def]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ (0 : Fin 2) (1 : Fin 2) (by decide),
    Matrix.charmatrix_apply_ne _ (1 : Fin 2) (0 : Fin 2) (by decide),
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_add, map_mul, map_pow, map_ofNat, map_one]
  ring

/-- Factored characteristic polynomial
$\chi(M, \lambda) = (\lambda - \frac{p - q}{2})(\lambda - \frac{p + q}{2})$
where $p = x^2 + 4x + 4$ and $q^2 = x^4 + 4x^3 + 12x^2 + 20x + 12$ (`main.tex:318-320`). -/
theorem celticStatesMatrix2_charpoly_factored {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x q : R) (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) :
    let p := x ^ 2 + 4 * x + 4
    (celticStatesMatrix2 x).charpoly =
      (Polynomial.X - Polynomial.C ((p - q) * ⅟2)) *
        (Polynomial.X - Polynomial.C ((p + q) * ⅟2)) := by
  intro p
  rw [celticStatesMatrix2_charpoly]
  have hsum : (p - q) * ⅟2 + (p + q) * ⅟2 = (x + 2) ^ 2 := by
    calc
      (p - q) * ⅟2 + (p + q) * ⅟2 = p * (2 * ⅟2) := by dsimp only [p]; ring
      _ = (x + 2) ^ 2 := by rw [mul_invOf_self]; dsimp only [p]; ring
  have hprod : ((p - q) * ⅟2) * ((p + q) * ⅟2) = (x + 1) ^ 3 := by
    calc
      ((p - q) * ⅟2) * ((p + q) * ⅟2) = (p ^ 2 - q ^ 2) * (⅟2 * ⅟2) := by ring
      _ = ((x + 1) ^ 3 * (2 * ⅟2)) * (2 * ⅟2) := by
          rw [hq]; dsimp only [p]; ring
      _ = (x + 1) ^ 3 := by rw [mul_invOf_self, mul_one, mul_one]
  rw [← hsum, ← hprod]
  simp only [map_add, map_mul]
  ring

private theorem root_quad_eq {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x q : R) (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (ε : R)
    (hε : ε ^ 2 = 1) :
    let p := x ^ 2 + 4 * x + 4
    let μ := (p + ε * q) * ⅟2
    μ ^ 2 = (x + 2) ^ 2 * μ - (x + 1) ^ 3 := by
  intro p μ
  have h1 : 4 * μ ^ 2 = (p + ε * q) ^ 2 * (2 * ⅟2) * (2 * ⅟2) := by
    dsimp only [μ]; ring
  rw [mul_invOf_self, mul_one, mul_one] at h1
  have h2 : 4 * μ ^ 2 = 4 * ((x + 2) ^ 2 * μ - (x + 1) ^ 3) := by
    have h4μ : 4 * μ = 2 * (p + ε * q) * (2 * ⅟2) := by dsimp only [μ]; ring
    rw [mul_invOf_self, mul_one] at h4μ
    calc
      4 * μ ^ 2 = p ^ 2 + 2 * p * ε * q + ε ^ 2 * q ^ 2 := by rw [h1]; ring
      _ = p ^ 2 + 2 * p * ε * q + 1 * (x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) := by
          rw [hε, hq]
      _ = (x + 2) ^ 2 * (2 * (p + ε * q)) - 4 * (x + 1) ^ 3 := by dsimp only [p]; ring
      _ = 4 * ((x + 2) ^ 2 * μ - (x + 1) ^ 3) := by rw [← h4μ]; ring
  calc
    μ ^ 2 = (4 * μ ^ 2) * (⅟2 * ⅟2) := by
      have : μ ^ 2 = μ ^ 2 * (2 * ⅟2) * (2 * ⅟2) := by rw [mul_invOf_self, mul_one, mul_one]
      calc
        μ ^ 2 = μ ^ 2 * (2 * ⅟2) * (2 * ⅟2) := this
        _ = (4 * μ ^ 2) * (⅟2 * ⅟2) := by ring
    _ = (4 * ((x + 2) ^ 2 * μ - (x + 1) ^ 3)) * (⅟2 * ⅟2) := by rw [h2]
    _ = ((x + 2) ^ 2 * μ - (x + 1) ^ 3) * (2 * ⅟2) * (2 * ⅟2) := by ring
    _ = (x + 2) ^ 2 * μ - (x + 1) ^ 3 := by rw [mul_invOf_self, mul_one, mul_one]

private theorem binom_rec2 {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x q : R) (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (A B : R) (n : ℕ) :
    let p := x ^ 2 + 4 * x + 4
    let f : ℕ → R := fun k ↦ A * ((p + q) * ⅟2) ^ k + B * ((p - q) * ⅟2) ^ k
    f (n + 2) = (x + 2) ^ 2 * f (n + 1) - (x + 1) ^ 3 * f n := by
  intro p f
  have hplus := root_quad_eq x q hq 1 (one_pow 2)
  have hminus := root_quad_eq x q hq (-1) (neg_one_sq)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hplus hminus
  dsimp only [f, p] at hplus hminus ⊢
  calc
    A * ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ (n + 2) +
        B * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ (n + 2)
      = A * ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ n * ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ 2 +
        B * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ n * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ 2 := by ring
    _ = A * ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ n *
          ((x + 2) ^ 2 * ((x ^ 2 + 4 * x + 4 + q) * ⅟2) - (x + 1) ^ 3) +
        B * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ n *
          ((x + 2) ^ 2 * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) - (x + 1) ^ 3) := by rw [hplus, hminus]
    _ = (x + 2) ^ 2 *
          (A * ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ (n + 1) +
            B * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ (n + 1)) -
        (x + 1) ^ 3 *
          (A * ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ n +
            B * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ n) := by ring

private theorem rec2_unique {R : Type*} [CommRing R] (c₁ c₂ : R) (u v : ℕ → R)
    (hu : ∀ n, u (n + 2) = c₁ * u (n + 1) + c₂ * u n)
    (hv : ∀ n, v (n + 2) = c₁ * v (n + 1) + c₂ * v n)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (n : ℕ) : u n = v n := by
  have hpair : ∀ k, u k = v k ∧ u (k + 1) = v (k + 1) := by
    intro k; induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hu k, hv k, ih.1, ih.2]
  exact (hpair n).1

/-- Theorem 3.3 (Equation (3.10), denominator-cleared form over any commutative ring
with `2` invertible and $q^2 = x^4 + 4x^3 + 12x^2 + 20x + 12$): for $n \ge 0$ (representing
$\mathit{CK}_4^{2(n+1)}$),
$$2q \langle \mathit{CK}_4^{2(n+1)} \rangle = (x^2 + x)\left((x^2 + 2x + 4 + q)
\left(\frac{p + q}{2}\right)^n - (x^2 + 2x + 4 - q)\left(\frac{p - q}{2}\right)^n\right).$$ -/
theorem shadowBracket_celticShadow_closedForm_mul {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x q : R) (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (n : ℕ) :
    let p := x ^ 2 + 4 * x + 4
    2 * q * Polynomial.aeval x (shadowBracket (celticShadow n)) =
      (x ^ 2 + x) *
        ((x ^ 2 + 2 * x + 4 + q) * ((p + q) * ⅟2) ^ n -
          (x ^ 2 + 2 * x + 4 - q) * ((p - q) * ⅟2) ^ n) := by
  intro p
  have hrec := rec2_unique ((x + 2) ^ 2) (-((x + 1) ^ 3))
    (fun k ↦ 2 * q * Polynomial.aeval x (shadowBracket (celticShadow k)))
    (fun k ↦ ((x ^ 2 + x) * (x ^ 2 + 2 * x + 4 + q)) * ((p + q) * ⅟2) ^ k +
      (-((x ^ 2 + x) * (x ^ 2 + 2 * x + 4 - q))) * ((p - q) * ⅟2) ^ k)
    (fun k ↦ by
      rw [shadowBracket_celticShadow_rec2]
      simp only [map_sub, map_mul, map_pow, map_add, Polynomial.aeval_X, map_ofNat, map_one]
      ring)
    (fun k ↦ by
      have hb := binom_rec2 x q hq ((x ^ 2 + x) * (x ^ 2 + 2 * x + 4 + q))
        (-((x ^ 2 + x) * (x ^ 2 + 2 * x + 4 - q))) k
      dsimp only [p] at hb ⊢
      rw [hb]; ring)
    (by
      rw [shadowBracket_celticShadow_zero]
      simp only [map_add, map_pow, Polynomial.aeval_X]
      ring)
    (by
      have h1 : shadowBracket (celticShadow 1) =
          (Polynomial.X + 1) ^ 2 * (Polynomial.X ^ 2 + Polynomial.X) +
            ((Polynomial.X + 1) * Polynomial.X +
              (Polynomial.X + 2) * (Polynomial.X ^ 2 + Polynomial.X)) := by
        rw [shadowBracket_celticShadow_succ, shadowBracket_v21Celtic_succ,
          shadowBracket_celticShadow_zero, shadowBracket_v21Celtic_zero]
      rw [h1]
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat, map_one, pow_one]
      have h22 : (2 : R) * ⅟2 = 1 := mul_invOf_self 2
      calc
        2 * q * ((x + 1) ^ 2 * (x ^ 2 + x) + ((x + 1) * x + (x + 2) * (x ^ 2 + x)))
          = (2 * q * (x ^ 4 + 4 * x ^ 3 + 7 * x ^ 2 + 4 * x)) * (2 * ⅟2) := by
              rw [h22, mul_one]; ring
        _ = (x ^ 2 + x) * (x ^ 2 + 2 * x + 4 + q) * ((p + q) * ⅟2) +
            -((x ^ 2 + x) * (x ^ 2 + 2 * x + 4 - q)) * ((p - q) * ⅟2) := by
            dsimp only [p]; ring)
    n
  rw [hrec]; ring

/-- Theorem 3.3 (Equation (3.10), divided form when `2` and `q` are invertible):
$$\langle \mathit{CK}_4^{2(n+1)} \rangle = \frac{1}{2q}(x^2 + x)\left((x^2 + 2x + 4 + q)
\left(\frac{p + q}{2}\right)^n - (x^2 + 2x + 4 - q)\left(\frac{p - q}{2}\right)^n\right).$$ -/
theorem shadowBracket_celticShadow_closedForm {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x q : R) [Invertible q] (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (n : ℕ) :
    let p := x ^ 2 + 4 * x + 4
    Polynomial.aeval x (shadowBracket (celticShadow n)) =
      (⅟(2 : R) * ⅟q) * (x ^ 2 + x) *
        ((x ^ 2 + 2 * x + 4 + q) * ((p + q) * ⅟2) ^ n -
          (x ^ 2 + 2 * x + 4 - q) * ((p - q) * ⅟2) ^ n) := by
  intro p
  have hm := shadowBracket_celticShadow_closedForm_mul x q hq n
  dsimp only [p] at hm ⊢
  calc
    Polynomial.aeval x (shadowBracket (celticShadow n))
      = (⅟q * q) * ((⅟(2 : R) * 2) * Polynomial.aeval x (shadowBracket (celticShadow n))) := by
        rw [invOf_mul_self, invOf_mul_self, one_mul, one_mul]
    _ = (⅟(2 : R) * ⅟q) * (2 * q * Polynomial.aeval x (shadowBracket (celticShadow n))) := by
        ring
    _ = (⅟(2 : R) * ⅟q) * (x ^ 2 + x) *
          ((x ^ 2 + 2 * x + 4 + q) * ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ n -
            (x ^ 2 + 2 * x + 4 - q) * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ n) := by
        rw [hm]; ring

/-- Companion closed-form expression for $\langle V_2^{2n+1} \mathit{CK}_4^{2(n+1)} \rangle$
(`main.tex:326`). -/
theorem shadowBracket_v21Celtic_closedForm_mul {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x q : R) (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (n : ℕ) :
    let p := x ^ 2 + 4 * x + 4
    2 * q * Polynomial.aeval x (shadowBracket (v21Celtic n)) =
      x *
        ((x ^ 2 + 4 * x + 2 + q) * ((p + q) * ⅟2) ^ n -
          (x ^ 2 + 4 * x + 2 - q) * ((p - q) * ⅟2) ^ n) := by
  intro p
  have hrec := rec2_unique ((x + 2) ^ 2) (-((x + 1) ^ 3))
    (fun k ↦ 2 * q * Polynomial.aeval x (shadowBracket (v21Celtic k)))
    (fun k ↦ (x * (x ^ 2 + 4 * x + 2 + q)) * ((p + q) * ⅟2) ^ k +
      (-(x * (x ^ 2 + 4 * x + 2 - q))) * ((p - q) * ⅟2) ^ k)
    (fun k ↦ by
      rw [shadowBracket_v21Celtic_rec2]
      simp only [map_sub, map_mul, map_pow, map_add, Polynomial.aeval_X, map_ofNat, map_one]
      ring)
    (fun k ↦ by
      have hb := binom_rec2 x q hq (x * (x ^ 2 + 4 * x + 2 + q))
        (-(x * (x ^ 2 + 4 * x + 2 - q))) k
      dsimp only [p] at hb ⊢
      rw [hb]; ring)
    (by
      rw [shadowBracket_v21Celtic_zero]
      simp only [Polynomial.aeval_X]
      ring)
    (by
      rw [shadowBracket_v21Celtic_succ, shadowBracket_v21Celtic_zero,
        shadowBracket_celticShadow_zero]
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat, map_one, pow_one]
      have h22 : (2 : R) * ⅟2 = 1 := mul_invOf_self 2
      calc
        2 * q * ((x + 1) * x + (x + 2) * (x ^ 2 + x))
          = (2 * q * ((x + 1) * x + (x + 2) * (x ^ 2 + x))) * (2 * ⅟2) := by rw [h22, mul_one]
        _ = x * (x ^ 2 + 4 * x + 2 + q) * ((p + q) * ⅟2) +
            -(x * (x ^ 2 + 4 * x + 2 - q)) * ((p - q) * ⅟2) := by dsimp only [p]; ring)
    n
  rw [hrec]; ring

/-- Over `ℝ`, the discriminant $x^4 + 4x^3 + 12x^2 + 20x + 12 = (x + 1)^4 + 2(x + 1)^2 + (2x + 3)^2$
is strictly positive for every $x \in \mathbb{R}$, so Theorem 3.3 holds unconditionally on `ℝ`
with $q = \sqrt{x^4 + 4x^3 + 12x^2 + 20x + 12}$. -/
theorem shadowBracket_celticShadow_real_closedForm (x : ℝ) (n : ℕ) :
    let p := x ^ 2 + 4 * x + 4
    let q := Real.sqrt (x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12)
    Polynomial.aeval x (shadowBracket (celticShadow n)) =
      (1 / (2 * q)) * (x ^ 2 + x) *
        ((x ^ 2 + 2 * x + 4 + q) * ((p + q) / 2) ^ n -
          (x ^ 2 + 2 * x + 4 - q) * ((p - q) / 2) ^ n) := by
  intro p q
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hpos : 0 < x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12 := by
    have hsum : x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12 =
        (x + 1) ^ 4 + 2 * (x + 1) ^ 2 + (2 * x + 3) ^ 2 := by ring
    rw [hsum]
    by_cases hx : x = -1
    · subst hx; norm_num
    · have h1 : 0 < (x + 1) ^ 2 := sq_pos_of_ne_zero (by intro h; apply hx; linarith)
      have h0 : 0 ≤ (x + 1) ^ 4 := by positivity
      have h2 : 0 ≤ (2 * x + 3) ^ 2 := sq_nonneg _
      linarith
  have hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12 :=
    Real.sq_sqrt hpos.le
  have hq_ne : q ≠ 0 := by dsimp only [q]; exact (Real.sqrt_pos.mpr hpos).ne'
  have hm := shadowBracket_celticShadow_closedForm_mul x q hq n
  dsimp only [p] at hm ⊢
  have hinv2 : (⅟(2 : ℝ)) = (2 : ℝ)⁻¹ := invOf_eq_inv (2 : ℝ)
  rw [hinv2, ← div_eq_mul_inv, ← div_eq_mul_inv] at hm
  calc
    Polynomial.aeval x (shadowBracket (celticShadow n))
      = (1 / (2 * q)) * (2 * q * Polynomial.aeval x (shadowBracket (celticShadow n))) := by
        rw [one_div, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hq_ne), one_mul]
    _ = (1 / (2 * q)) * (x ^ 2 + x) *
          ((x ^ 2 + 2 * x + 4 + q) * ((x ^ 2 + 4 * x + 4 + q) / 2) ^ n -
            (x ^ 2 + 2 * x + 4 - q) * ((x ^ 2 + 4 * x + 4 - q) / 2) ^ n) := by
        rw [hm]; ring

end CharacteristicPolynomialAndClosedForm

section GeneratingFunctionAndTable1

/-- The formal generating function
$\mathit{CK}(x, y) := \sum_{n \ge 1} \langle \mathit{CK}_4^{2n} \rangle y^n$
in `PowerSeries (Polynomial ℤ)` (`main.tex:330`). -/
noncomputable def celticGeneratingSeries : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦ match n with
    | 0 => 0
    | k + 1 => shadowBracket (celticShadow k)

@[simp] theorem coeff_celticGeneratingSeries_zero :
    PowerSeries.coeff 0 celticGeneratingSeries = 0 :=
  PowerSeries.coeff_mk 0 _

@[simp] theorem coeff_celticGeneratingSeries_succ (k : ℕ) :
    PowerSeries.coeff (k + 1) celticGeneratingSeries = shadowBracket (celticShadow k) :=
  PowerSeries.coeff_mk (k + 1) _

/-- Rational generating function identity (`main.tex:337`):
$(1 - (x + 2)^2 y + (x + 1)^3 y^2) \mathit{CK}(x, y) = x(x + 1) y (1 - x y)$
in `PowerSeries (Polynomial ℤ)`. -/
theorem celticGeneratingSeries_rational_eq :
    (PowerSeries.C 1 - PowerSeries.C ((Polynomial.X + 2) ^ 2) * PowerSeries.X +
        PowerSeries.C ((Polynomial.X + 1) ^ 3) * PowerSeries.X ^ 2) *
      celticGeneratingSeries =
      PowerSeries.C (Polynomial.X * (Polynomial.X + 1)) * PowerSeries.X -
        PowerSeries.C (Polynomial.X ^ 2 * (Polynomial.X + 1)) * PowerSeries.X ^ 2 := by
  refine PowerSeries.ext fun m ↦ ?_
  simp only [sub_mul, add_mul, mul_assoc, sq, map_sub, map_add, PowerSeries.coeff_C_mul]
  cases m with
  | zero =>
    simp only [PowerSeries.coeff_zero_X_mul, coeff_celticGeneratingSeries_zero,
      PowerSeries.coeff_X, Nat.zero_ne_one, ↓reduceIte, mul_zero, sub_zero, add_zero]
  | succ m =>
    cases m with
    | zero =>
      simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul,
        coeff_celticGeneratingSeries_succ, coeff_celticGeneratingSeries_zero,
        PowerSeries.coeff_X, Nat.zero_ne_one, ↓reduceIte, mul_zero, sub_zero, add_zero,
        shadowBracket_celticShadow_zero]
      ring
    | succ k =>
      cases k with
      | zero =>
        simp only [PowerSeries.coeff_succ_X_mul, coeff_celticGeneratingSeries_succ,
          coeff_celticGeneratingSeries_zero, PowerSeries.coeff_X, Nat.reduceEqDiff, ↓reduceIte,
          shadowBracket_celticShadow_succ, shadowBracket_v21Celtic_succ,
          shadowBracket_celticShadow_zero, shadowBracket_v21Celtic_zero, mul_zero, mul_one,
          add_zero]
        ring
      | succ j =>
        simp only [PowerSeries.coeff_succ_X_mul, coeff_celticGeneratingSeries_succ,
          PowerSeries.coeff_X]
        have h1 : j + 1 + 1 + 1 ≠ 1 := by omega
        have h2 : j + 1 + 1 ≠ 1 := by omega
        simp only [h1, h2, ↓reduceIte, mul_zero, sub_zero, add_zero,
          shadowBracket_celticShadow_rec2]
        ring

/-- Factored generating function identity (Equation (3.12), `main.tex:332`) in `PowerSeries R`
over any commutative ring `R` with $q^2 = x^4 + 4x^3 + 12x^2 + 20x + 12$:
$(2 - (p - q)Y)(2 - (p + q)Y) \mathit{CK}_x(Y) = 2xY(x + 1)((x^2 + 2x + 4 - p)Y + 2)$. -/
theorem celticGeneratingSeries_pq_eq {R : Type*} [CommRing R] (x q : R)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) :
    let p := x ^ 2 + 4 * x + 4
    let CKx : PowerSeries R :=
      PowerSeries.map (Polynomial.eval₂RingHom (Int.castRingHom R) x) celticGeneratingSeries
    (PowerSeries.C 2 - PowerSeries.C (p - q) * PowerSeries.X) *
        (PowerSeries.C 2 - PowerSeries.C (p + q) * PowerSeries.X) * CKx =
      PowerSeries.C (2 * x * (x + 1)) * PowerSeries.X *
        (PowerSeries.C (x ^ 2 + 2 * x + 4 - p) * PowerSeries.X + PowerSeries.C 2) := by
  intro p CKx
  have hmap := congr_arg (PowerSeries.map (Polynomial.eval₂RingHom (Int.castRingHom R) x))
    celticGeneratingSeries_rational_eq
  simp only [map_sub, map_add, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X] at hmap
  have hφx : (Polynomial.eval₂RingHom (Int.castRingHom R) x) Polynomial.X = x := by
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hφ1 : (Polynomial.eval₂RingHom (Int.castRingHom R) x) 1 = 1 := map_one _
  have hφ2 : (Polynomial.eval₂RingHom (Int.castRingHom R) x) 2 = 2 := map_ofNat _ 2
  simp only [hφx, hφ1, hφ2, ← map_add PowerSeries.C, ← map_pow PowerSeries.C,
    ← map_mul PowerSeries.C] at hmap
  have hscaled := congr_arg (PowerSeries.C (4 : R) * ·) hmap
  have hlhs : (PowerSeries.C 2 - PowerSeries.C (p - q) * PowerSeries.X) *
      (PowerSeries.C 2 - PowerSeries.C (p + q) * PowerSeries.X) =
      PowerSeries.C (4 : R) *
        (PowerSeries.C 1 - PowerSeries.C ((x + 2) ^ 2) * PowerSeries.X +
          PowerSeries.C ((x + 1) ^ 3) * PowerSeries.X ^ 2) := by
    have h4 : (PowerSeries.C (4 : R) : PowerSeries R) = PowerSeries.C 2 * PowerSeries.C 2 := by
      rw [← map_mul]; norm_num
    have hmid : PowerSeries.C (4 * (x + 2) ^ 2) =
        PowerSeries.C 2 * PowerSeries.C (p + q) + PowerSeries.C (p - q) * PowerSeries.C 2 := by
      rw [← map_mul, ← map_mul, ← map_add]; congr 1; dsimp only [p]; ring
    have htop : PowerSeries.C (4 * (x + 1) ^ 3) =
        PowerSeries.C (p - q) * PowerSeries.C (p + q) := by
      rw [← map_mul]; congr 1
      calc
        4 * (x + 1) ^ 3 = p ^ 2 - q ^ 2 := by rw [hq]; dsimp only [p]; ring
        _ = (p - q) * (p + q) := by ring
    calc
      (PowerSeries.C 2 - PowerSeries.C (p - q) * PowerSeries.X) *
          (PowerSeries.C 2 - PowerSeries.C (p + q) * PowerSeries.X)
        = PowerSeries.C 2 * PowerSeries.C 2 -
            (PowerSeries.C 2 * PowerSeries.C (p + q) + PowerSeries.C (p - q) * PowerSeries.C 2) *
              PowerSeries.X +
            (PowerSeries.C (p - q) * PowerSeries.C (p + q)) * PowerSeries.X ^ 2 := by
          simp only [sub_mul, mul_sub, add_mul, sq]
          have hc1 : PowerSeries.C (p - q) * PowerSeries.X * PowerSeries.C 2 =
              PowerSeries.C (p - q) * PowerSeries.C 2 * PowerSeries.X := by
            rw [mul_assoc, mul_comm PowerSeries.X, ← mul_assoc]
          have hc2 : PowerSeries.C (p - q) * PowerSeries.X *
              (PowerSeries.C (p + q) * PowerSeries.X) =
              PowerSeries.C (p - q) * PowerSeries.C (p + q) * (PowerSeries.X * PowerSeries.X) := by
            rw [mul_assoc, ← mul_assoc PowerSeries.X, mul_comm PowerSeries.X, mul_assoc,
              ← mul_assoc]
          rw [← mul_assoc (PowerSeries.C 2), hc1, hc2]
          abel
      _ = PowerSeries.C 4 - PowerSeries.C (4 * (x + 2) ^ 2) * PowerSeries.X +
            PowerSeries.C (4 * (x + 1) ^ 3) * PowerSeries.X ^ 2 := by rw [← h4, ← hmid, ← htop]
      _ = PowerSeries.C (4 : R) *
            (PowerSeries.C 1 - PowerSeries.C ((x + 2) ^ 2) * PowerSeries.X +
              PowerSeries.C ((x + 1) ^ 3) * PowerSeries.X ^ 2) := by
          simp only [mul_sub, mul_add, mul_one, ← mul_assoc, ← map_mul]
  have hrhs : PowerSeries.C (2 * x * (x + 1)) * PowerSeries.X *
      (PowerSeries.C (x ^ 2 + 2 * x + 4 - p) * PowerSeries.X + PowerSeries.C 2) =
      PowerSeries.C (4 : R) *
        (PowerSeries.C (x * (x + 1)) * PowerSeries.X -
          PowerSeries.C (x ^ 2 * (x + 1)) * PowerSeries.X ^ 2) := by
    have hr1 : PowerSeries.C (4 * (x * (x + 1))) =
        PowerSeries.C (2 * x * (x + 1)) * PowerSeries.C 2 := by
      rw [← map_mul]; congr 1; ring
    have hr2 : PowerSeries.C (4 * (x ^ 2 * (x + 1))) =
        -(PowerSeries.C (2 * x * (x + 1)) * PowerSeries.C (x ^ 2 + 2 * x + 4 - p)) := by
      rw [← map_mul, ← map_neg]; congr 1; dsimp only [p]; ring
    calc
      PowerSeries.C (2 * x * (x + 1)) * PowerSeries.X *
          (PowerSeries.C (x ^ 2 + 2 * x + 4 - p) * PowerSeries.X + PowerSeries.C 2)
        = (PowerSeries.C (2 * x * (x + 1)) * PowerSeries.C 2) * PowerSeries.X +
            (PowerSeries.C (2 * x * (x + 1)) * PowerSeries.C (x ^ 2 + 2 * x + 4 - p)) *
              PowerSeries.X ^ 2 := by
          rw [mul_add, sq PowerSeries.X]
          have ha1 : PowerSeries.C (2 * x * (x + 1)) * PowerSeries.X *
              (PowerSeries.C (x ^ 2 + 2 * x + 4 - p) * PowerSeries.X) =
              PowerSeries.C (2 * x * (x + 1)) * PowerSeries.C (x ^ 2 + 2 * x + 4 - p) *
                (PowerSeries.X * PowerSeries.X) := by
            rw [mul_assoc, ← mul_assoc PowerSeries.X, mul_comm PowerSeries.X, mul_assoc,
              ← mul_assoc, ← mul_assoc, mul_assoc]
          have ha2 : PowerSeries.C (2 * x * (x + 1)) * PowerSeries.X * PowerSeries.C 2 =
              PowerSeries.C (2 * x * (x + 1)) * PowerSeries.C 2 * PowerSeries.X := by
            rw [mul_assoc, mul_comm PowerSeries.X, ← mul_assoc]
          rw [ha1, ha2, add_comm]
      _ = PowerSeries.C (4 * (x * (x + 1))) * PowerSeries.X -
            PowerSeries.C (4 * (x ^ 2 * (x + 1))) * PowerSeries.X ^ 2 := by
          rw [← hr1, hr2, neg_mul, sub_neg_eq_add]
      _ = PowerSeries.C (4 : R) *
            (PowerSeries.C (x * (x + 1)) * PowerSeries.X -
              PowerSeries.C (x ^ 2 * (x + 1)) * PowerSeries.X ^ 2) := by
          simp only [mul_sub, ← mul_assoc, ← map_mul]
  dsimp only [CKx]
  calc
    (PowerSeries.C 2 - PowerSeries.C (p - q) * PowerSeries.X) *
        (PowerSeries.C 2 - PowerSeries.C (p + q) * PowerSeries.X) *
          PowerSeries.map (Polynomial.eval₂RingHom (Int.castRingHom R) x) celticGeneratingSeries
      = PowerSeries.C (4 : R) *
          ((PowerSeries.C 1 - PowerSeries.C ((x + 2) ^ 2) * PowerSeries.X +
              PowerSeries.C ((x + 1) ^ 3) * PowerSeries.X ^ 2) *
            PowerSeries.map (Polynomial.eval₂RingHom (Int.castRingHom R) x)
              celticGeneratingSeries) := by
          rw [hlhs, mul_assoc]
    _ = PowerSeries.C (4 : R) *
          (PowerSeries.C (x * (x + 1)) * PowerSeries.X -
            PowerSeries.C (x ^ 2 * (x + 1)) * PowerSeries.X ^ 2) := hscaled
    _ = PowerSeries.C (2 * x * (x + 1)) * PowerSeries.X *
          (PowerSeries.C (x ^ 2 + 2 * x + 4 - p) * PowerSeries.X + PowerSeries.C 2) :=
          hrhs.symm

private theorem shadowBracket_celticShadow_row1 :
    shadowBracket (celticShadow 0) = Polynomial.X ^ 2 + Polynomial.X :=
  shadowBracket_celticShadow_zero

private theorem shadowBracket_celticShadow_row2 :
    shadowBracket (celticShadow 1) =
      Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 + 4 * Polynomial.X := by
  rw [shadowBracket_celticShadow_succ, shadowBracket_v21Celtic_succ,
    shadowBracket_celticShadow_zero, shadowBracket_v21Celtic_zero]
  ring

private theorem shadowBracket_celticShadow_row3 :
    shadowBracket (celticShadow 2) =
      Polynomial.X ^ 6 + 7 * Polynomial.X ^ 5 + 23 * Polynomial.X ^ 4 +
        42 * Polynomial.X ^ 3 + 40 * Polynomial.X ^ 2 + 15 * Polynomial.X := by
  rw [shadowBracket_celticShadow_rec2 0, shadowBracket_celticShadow_row2,
    shadowBracket_celticShadow_row1]
  ring

private theorem shadowBracket_celticShadow_row4 :
    shadowBracket (celticShadow 3) =
      Polynomial.X ^ 8 + 10 * Polynomial.X ^ 7 + 48 * Polynomial.X ^ 6 +
        140 * Polynomial.X ^ 5 + 262 * Polynomial.X ^ 4 + 306 * Polynomial.X ^ 3 +
        201 * Polynomial.X ^ 2 + 56 * Polynomial.X := by
  rw [shadowBracket_celticShadow_rec2 1, shadowBracket_celticShadow_row3,
    shadowBracket_celticShadow_row2]
  ring

private theorem shadowBracket_celticShadow_row5 :
    shadowBracket (celticShadow 4) =
      Polynomial.X ^ 10 + 13 * Polynomial.X ^ 9 + 82 * Polynomial.X ^ 8 +
        325 * Polynomial.X ^ 7 + 881 * Polynomial.X ^ 6 + 1672 * Polynomial.X ^ 5 +
        2189 * Polynomial.X ^ 4 + 1877 * Polynomial.X ^ 3 + 943 * Polynomial.X ^ 2 +
        209 * Polynomial.X := by
  rw [shadowBracket_celticShadow_rec2 2, shadowBracket_celticShadow_row4,
    shadowBracket_celticShadow_row3]
  ring

private theorem shadowBracket_celticShadow_row6 :
    shadowBracket (celticShadow 5) =
      Polynomial.X ^ 12 + 16 * Polynomial.X ^ 11 + 125 * Polynomial.X ^ 10 +
        624 * Polynomial.X ^ 9 + 2194 * Polynomial.X ^ 8 + 5660 * Polynomial.X ^ 7 +
        10841 * Polynomial.X ^ 6 + 15276 * Polynomial.X ^ 5 + 15368 * Polynomial.X ^ 4 +
        10412 * Polynomial.X ^ 3 + 4239 * Polynomial.X ^ 2 + 780 * Polynomial.X := by
  rw [shadowBracket_celticShadow_rec2 3, shadowBracket_celticShadow_row5,
    shadowBracket_celticShadow_row4]
  ring

private theorem shadowBracket_celticShadow_row7 :
    shadowBracket (celticShadow 6) =
      Polynomial.X ^ 14 + 19 * Polynomial.X ^ 13 + 177 * Polynomial.X ^ 12 +
        1064 * Polynomial.X ^ 11 + 4579 * Polynomial.X ^ 10 + 14817 * Polynomial.X ^ 9 +
        36885 * Polynomial.X ^ 8 + 71107 * Polynomial.X ^ 7 + 105495 * Polynomial.X ^ 6 +
        118175 * Polynomial.X ^ 5 + 96501 * Polynomial.X ^ 4 + 54051 * Polynomial.X ^ 3 +
        18506 * Polynomial.X ^ 2 + 2911 * Polynomial.X := by
  rw [shadowBracket_celticShadow_rec2 4, shadowBracket_celticShadow_row6,
    shadowBracket_celticShadow_row5]
  ring

/-- Table 1 (`main.tex:345-354`): exact expansions of
$\langle \mathit{CK}_4^{2n} \rangle$ for $n = 1, \dots, 7$ (`celticShadow 0` through
`celticShadow 6`). -/
theorem shadowBracket_celticShadow_table1 :
    shadowBracket (celticShadow 0) = Polynomial.X ^ 2 + Polynomial.X ∧
    shadowBracket (celticShadow 1) =
      Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 + 4 * Polynomial.X ∧
    shadowBracket (celticShadow 2) =
      Polynomial.X ^ 6 + 7 * Polynomial.X ^ 5 + 23 * Polynomial.X ^ 4 +
        42 * Polynomial.X ^ 3 + 40 * Polynomial.X ^ 2 + 15 * Polynomial.X ∧
    shadowBracket (celticShadow 3) =
      Polynomial.X ^ 8 + 10 * Polynomial.X ^ 7 + 48 * Polynomial.X ^ 6 +
        140 * Polynomial.X ^ 5 + 262 * Polynomial.X ^ 4 + 306 * Polynomial.X ^ 3 +
        201 * Polynomial.X ^ 2 + 56 * Polynomial.X ∧
    shadowBracket (celticShadow 4) =
      Polynomial.X ^ 10 + 13 * Polynomial.X ^ 9 + 82 * Polynomial.X ^ 8 +
        325 * Polynomial.X ^ 7 + 881 * Polynomial.X ^ 6 + 1672 * Polynomial.X ^ 5 +
        2189 * Polynomial.X ^ 4 + 1877 * Polynomial.X ^ 3 + 943 * Polynomial.X ^ 2 +
        209 * Polynomial.X ∧
    shadowBracket (celticShadow 5) =
      Polynomial.X ^ 12 + 16 * Polynomial.X ^ 11 + 125 * Polynomial.X ^ 10 +
        624 * Polynomial.X ^ 9 + 2194 * Polynomial.X ^ 8 + 5660 * Polynomial.X ^ 7 +
        10841 * Polynomial.X ^ 6 + 15276 * Polynomial.X ^ 5 + 15368 * Polynomial.X ^ 4 +
        10412 * Polynomial.X ^ 3 + 4239 * Polynomial.X ^ 2 + 780 * Polynomial.X ∧
    shadowBracket (celticShadow 6) =
      Polynomial.X ^ 14 + 19 * Polynomial.X ^ 13 + 177 * Polynomial.X ^ 12 +
        1064 * Polynomial.X ^ 11 + 4579 * Polynomial.X ^ 10 + 14817 * Polynomial.X ^ 9 +
        36885 * Polynomial.X ^ 8 + 71107 * Polynomial.X ^ 7 + 105495 * Polynomial.X ^ 6 +
        118175 * Polynomial.X ^ 5 + 96501 * Polynomial.X ^ 4 + 54051 * Polynomial.X ^ 3 +
        18506 * Polynomial.X ^ 2 + 2911 * Polynomial.X :=
  ⟨shadowBracket_celticShadow_row1, shadowBracket_celticShadow_row2,
    shadowBracket_celticShadow_row3, shadowBracket_celticShadow_row4,
    shadowBracket_celticShadow_row5, shadowBracket_celticShadow_row6,
    shadowBracket_celticShadow_row7⟩

end GeneratingFunctionAndTable1

end Papers.arxiv_2508_10410
