module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Yingrui Zhang, "Hankel
   determinants for convolution powers of Motzkin numbers", arXiv:2502.21050,
   https://arxiv.org/abs/2502.21050. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Generating Function Hankel Determinants and Motzkin Convolution Powers

This module formalizes the core definitions and functional equations from Section 1 and Section 3
of Ying Wang and Yingrui Zhang, *"Hankel determinants for convolution powers of Motzkin numbers"*
(`arXiv:2502.21050v1`):

* `Papers.«arxiv-2502.21050».seriesHankelMatrix` and `Papers.«arxiv-2502.21050».hankelDet`:
  the $n \times n$ Hankel matrix $(a_{i+j})_{0 \le i, j \le n-1}$ and Hankel determinant
  $H_n(A(x)) = \det(a_{i+j})_{0 \le i, j \le n-1}$ of a formal power series
  $A(x) = \sum_{n \ge 0} a_n x^n$ (`main.tex:141-142`), built on `Matrix.hankel`.
* `Papers.«arxiv-2502.21050».motzkinPowSeries` and `Papers.«arxiv-2502.21050».motzkinConv`:
  the $r$-th convolution power $F(x, r) = M(x)^r = \sum_{n \ge 0} M_n^{(r)} x^n$ of the Motzkin
  generating function `PowerSeries.motzkinSeries` (`main.tex:162-170`), together with the
  Catalan-binomial identity $M_n = \sum_{k \ge 0} \binom{n}{2k} C_k$ (`main.tex:163`,
  `motzkin_eq_sum_choose_catalan`).
* Quadratic functional equations satisfied by $F(x, r) = M(x)^r$ for $r \in \{1, 2, 3, 4, 5, 6, 7\}$
  (`main.tex:386` for $r = 3$, `main.tex:434` for $r = 4$, and general Chebyshev polynomial
  recurrence $Q_{r+1}(x) = (1 - x) Q_r(x) - x^2 Q_{r-1}(x)$).

## Main declarations

* `Papers.«arxiv-2502.21050».seriesHankelMatrix`
* `Papers.«arxiv-2502.21050».hankelDet`
* `Papers.«arxiv-2502.21050».motzkinPowSeries`
* `Papers.«arxiv-2502.21050».motzkinConv`
* `Papers.«arxiv-2502.21050».motzkinHullPoly`
* `Papers.«arxiv-2502.21050».motzkinPowSeries_functional_eq_three`
* `Papers.«arxiv-2502.21050».motzkinPowSeries_functional_eq_four`
-/

public section

noncomputable section

namespace Papers.arxiv_2502_21050

open Matrix PowerSeries
open scoped BigOperators

section HankelBasic

variable {R : Type*} [CommRing R]

/-! ### 1. Hankel Matrices and Hankel Determinants of Formal Power Series -/

/-- The $n \times n$ Hankel matrix $(a_{i+j})_{0 \le i, j \le n-1}$ associated with a formal power
series $A(x) = \sum_{n \ge 0} a_n x^n \in R⟦X⟧$ (`main.tex:141-142`). -/
def seriesHankelMatrix (n : ℕ) (A : R⟦X⟧) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ PowerSeries.coeff (i.1 + j.1) A

/-- Definitional expansion of `seriesHankelMatrix`. -/
theorem seriesHankelMatrix_def (n : ℕ) (A : R⟦X⟧) :
    seriesHankelMatrix n A = Matrix.of fun i j ↦ PowerSeries.coeff (i.1 + j.1) A := by
  rfl

/-- Entrywise evaluation of `seriesHankelMatrix`. -/
@[simp]
theorem seriesHankelMatrix_apply (n : ℕ) (A : R⟦X⟧) (i j : Fin n) :
    seriesHankelMatrix n A i j = PowerSeries.coeff (i.1 + j.1) A := by
  rfl

/-- The Hankel matrix of a formal power series is symmetric. -/
theorem isSymm_seriesHankelMatrix (n : ℕ) (A : R⟦X⟧) :
    (seriesHankelMatrix n A).IsSymm := by
  ext i j
  simp [add_comm]

/-- Scalar multiplication on a formal power series scales its Hankel matrix. -/
@[simp]
theorem seriesHankelMatrix_smul (n : ℕ) (c : R) (A : R⟦X⟧) :
    seriesHankelMatrix n (c • A) = c • seriesHankelMatrix n A := by
  ext i j
  simp

/-- Multiplying by `PowerSeries.C c` scales the Hankel matrix by `c`. -/
@[simp]
theorem seriesHankelMatrix_C_mul (n : ℕ) (c : R) (A : R⟦X⟧) :
    seriesHankelMatrix n (PowerSeries.C c * A) = c • seriesHankelMatrix n A := by
  rw [← PowerSeries.smul_eq_C_mul, seriesHankelMatrix_smul]

/-- The $n$-th Hankel determinant $H_n(A(x)) = \det(a_{i+j})_{0 \le i, j \le n-1}$ of a formal
power series $A(x) = \sum_{n \ge 0} a_n x^n \in R⟦X⟧$ (`main.tex:141-142`). -/
def hankelDet (n : ℕ) (A : R⟦X⟧) : R :=
  (seriesHankelMatrix n A).det

/-- Definitional expansion of `hankelDet`. -/
theorem hankelDet_def (n : ℕ) (A : R⟦X⟧) :
    hankelDet n A = (seriesHankelMatrix n A).det := by
  rfl

/-- By definition, $H_0(A(x)) = 1$ (`main.tex:142`). -/
@[simp]
theorem hankelDet_zero (A : R⟦X⟧) : hankelDet 0 A = 1 := by
  simp [hankelDet]

/-- The order-$1$ Hankel determinant $H_1(A(x))$ is the constant term $a_0 = A(0)$. -/
@[simp]
theorem hankelDet_one (A : R⟦X⟧) : hankelDet 1 A = PowerSeries.constantCoeff A := by
  simp [hankelDet]

/-- The order-$2$ Hankel determinant $H_2(A(x))$ equals $a_0 a_2 - a_1^2$. -/
theorem hankelDet_two (A : R⟦X⟧) :
    hankelDet 2 A =
      PowerSeries.constantCoeff A * PowerSeries.coeff 2 A - (PowerSeries.coeff 1 A) ^ 2 := by
  rw [hankelDet, Matrix.det_fin_two]
  simp [sq]

/-- When $A(0) = 0$, the order-$2$ Hankel determinant $H_2(A(x))$ equals $-a_1^2$. -/
theorem hankelDet_two_of_constantCoeff_eq_zero {A : R⟦X⟧}
    (h0 : PowerSeries.constantCoeff A = 0) :
    hankelDet 2 A = -(PowerSeries.coeff 1 A) ^ 2 := by
  rw [hankelDet_two, h0, zero_mul, zero_sub]

/-- Scaling a formal power series by $c$ scales $H_n$ by $c^n$
(`main.tex:363`, Proposition 10(i)). -/
theorem hankelDet_smul (n : ℕ) (c : R) (A : R⟦X⟧) :
    hankelDet n (c • A) = c ^ n * hankelDet n A := by
  simp [hankelDet]

/-- Multiplying a formal power series by `PowerSeries.C c` scales $H_n$ by $c^n$. -/
theorem hankelDet_C_mul (n : ℕ) (c : R) (A : R⟦X⟧) :
    hankelDet n (PowerSeries.C c * A) = c ^ n * hankelDet n A := by
  rw [← PowerSeries.smul_eq_C_mul, hankelDet_smul]

/-- If all coefficients of $A(x)$ below degree $d$ vanish, then $H_n(A(x)) = 0$ for every
$1 \le n \le d$, because the top row of the $n \times n$ Hankel matrix is identically zero. -/
theorem hankelDet_eq_zero_of_coeff_eq_zero {d n : ℕ} {A : R⟦X⟧}
    (hn1 : 1 ≤ n) (hnd : n ≤ d) (hA : ∀ k < d, PowerSeries.coeff k A = 0) :
    hankelDet n A = 0 := by
  rw [hankelDet]
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn1⟩
  refine Matrix.det_eq_zero_of_row_eq_zero (0 : Fin n) (fun j ↦ ?_)
  simp only [seriesHankelMatrix_apply, Fin.val_zero, zero_add]
  exact hA j.1 (lt_of_lt_of_le j.2 hnd)

/-- A power series of the form $X^d F_0(x)$ has $H_n(X^d F_0(x)) = 0$ for $1 \le n \le d$. -/
theorem hankelDet_X_pow_mul_eq_zero {d n : ℕ} (F₀ : R⟦X⟧) (hn1 : 1 ≤ n) (hnd : n ≤ d) :
    hankelDet n (PowerSeries.X ^ d * F₀) = 0 := by
  refine hankelDet_eq_zero_of_coeff_eq_zero hn1 hnd (fun k hk ↦ ?_)
  have hnot : ¬ d ≤ k := not_le_of_gt hk
  simp [PowerSeries.coeff_X_pow_mul', hnot]

/-- Any scaled multiple $c \cdot X^d F_0(x)$ has $H_n = 0$ for $1 \le n \le d$. -/
theorem hankelDet_C_mul_X_pow_mul_eq_zero {d n : ℕ} (c : R) (F₀ : R⟦X⟧)
    (hn1 : 1 ≤ n) (hnd : n ≤ d) :
    hankelDet n (PowerSeries.C c * (PowerSeries.X ^ d * F₀)) = 0 := by
  rw [hankelDet_C_mul, hankelDet_X_pow_mul_eq_zero F₀ hn1 hnd, mul_zero]

/-- Two power series whose coefficients agree up to degree $2n - 2$ have identical $n \times n$
Hankel matrices. -/
theorem seriesHankelMatrix_congr {n : ℕ} {A B : R⟦X⟧}
    (h : ∀ k < 2 * n - 1, PowerSeries.coeff k A = PowerSeries.coeff k B) :
    seriesHankelMatrix n A = seriesHankelMatrix n B := by
  ext i j
  simp only [seriesHankelMatrix_apply]
  apply h
  omega

/-- Two power series whose coefficients agree up to degree $2n - 2$ have equal $n$-th Hankel
determinants. -/
theorem hankelDet_congr {n : ℕ} {A B : R⟦X⟧}
    (h : ∀ k < 2 * n - 1, PowerSeries.coeff k A = PowerSeries.coeff k B) :
    hankelDet n A = hankelDet n B := by
  rw [hankelDet, hankelDet, seriesHankelMatrix_congr h]

end HankelBasic

/-! ### 2. Convolution Powers of Motzkin Numbers -/

/-- The generating function $F(x, r) = M(x)^r$ of the $r$-th convolution power of the Motzkin
numbers (`main.tex:167-170`), on the canonical shared carrier `PowerSeries.motzkinSeries`. -/
def motzkinPowSeries (R : Type*) [CommRing R] (r : ℕ) : R⟦X⟧ :=
  (PowerSeries.motzkinSeries R) ^ r

/-- Definitional expansion of `motzkinPowSeries`. -/
theorem motzkinPowSeries_def (R : Type*) [CommRing R] (r : ℕ) :
    motzkinPowSeries R r = (PowerSeries.motzkinSeries R) ^ r := by
  rfl

/-- At $r = 0$, $F(x, 0) = 1$. -/
@[simp]
theorem motzkinPowSeries_zero (R : Type*) [CommRing R] :
    motzkinPowSeries R 0 = 1 :=
  pow_zero _

/-- At $r = 1$, $F(x, 1) = M(x)$ (`main.tex:170-173`). -/
@[simp]
theorem motzkinPowSeries_one (R : Type*) [CommRing R] :
    motzkinPowSeries R 1 = PowerSeries.motzkinSeries R :=
  pow_one _

/-- Successor law $F(x, r + 1) = F(x, r) M(x)$. -/
theorem motzkinPowSeries_succ (R : Type*) [CommRing R] (r : ℕ) :
    motzkinPowSeries R (r + 1) = motzkinPowSeries R r * PowerSeries.motzkinSeries R :=
  pow_succ _ r

/-- Constant term of $F(x, r)$ is $1$ for every $r \in \mathbb{N}$. -/
@[simp]
theorem constantCoeff_motzkinPowSeries (R : Type*) [CommRing R] (r : ℕ) :
    PowerSeries.constantCoeff (motzkinPowSeries R r) = 1 := by
  simp [motzkinPowSeries]

/-- Ring homomorphisms preserve `motzkinPowSeries`. -/
theorem map_motzkinPowSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : ℕ) :
    (motzkinPowSeries R r).map f = motzkinPowSeries S r := by
  simp [motzkinPowSeries, PowerSeries.map_motzkinSeries]

/-- The $r$-th convolution power $M_n^{(r)} = [x^n] M(x)^r$ of the Motzkin numbers
(`main.tex:167`). -/
def motzkinConv (r n : ℕ) : ℕ :=
  PowerSeries.coeff n ((PowerSeries.motzkinSeries ℕ) ^ r)

/-- Definitional expansion of `motzkinConv`. -/
theorem motzkinConv_def (r n : ℕ) :
    motzkinConv r n = PowerSeries.coeff n ((PowerSeries.motzkinSeries ℕ) ^ r) := by
  rfl

/-- Generating function identity $\sum_{n \ge 0} M_n^{(r)} x^n = M(x)^r = F(x, r)$
(`main.tex:167`, Equation (1)) in any commutative ring $R$. -/
@[simp]
theorem coeff_motzkinPowSeries (R : Type*) [CommRing R] (r n : ℕ) :
    PowerSeries.coeff n (motzkinPowSeries R r) = (motzkinConv r n : R) := by
  have hmap : (((PowerSeries.motzkinSeries ℕ) ^ r).map (Nat.castRingHom R)) =
      motzkinPowSeries R r := by
    simp [motzkinPowSeries, PowerSeries.map_motzkinSeries]
  rw [← hmap, PowerSeries.coeff_map, Nat.coe_castRingHom, motzkinConv]

/-- At $r = 1$, $M_n^{(1)} = M_n$ is the $n$-th Motzkin number. -/
@[simp]
theorem motzkinConv_one (n : ℕ) : motzkinConv 1 n = Nat.motzkin n := by
  simp [motzkinConv]

/-- The Motzkin numbers satisfy $M_n = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} C_k$,
where $C_k$ is the $k$-th Catalan number (`main.tex:163`). -/
private theorem motzkin_eq_sum_choose_catalan (n : ℕ) :
    Nat.motzkin n = ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * catalan k :=
  Nat.motzkin_eq_sum_choose_mul_catalan n

/-- The Hankel determinant $H_n(F(x, r)) = \det(M_{i+j}^{(r)})_{0 \le i, j \le n-1}$
(`main.tex:162`). -/
theorem hankelDet_motzkinPowSeries_eq_det_motzkinConv (R : Type*) [CommRing R] (r n : ℕ) :
    hankelDet n (motzkinPowSeries R r) =
      (Matrix.of fun i j : Fin n ↦ (motzkinConv r (i.1 + j.1) : R)).det := by
  rw [hankelDet]
  refine congrArg Matrix.det ?_
  ext i j
  simp

/-! ### 3. Quadratic Functional Equations for $F(x, r) = M(x)^r$ -/

/-- The fundamental quadratic equation $M(x)(1 - x - x^2 M(x)) = 1$ for $F(x, 1) = M(x)$. -/
theorem motzkinSeries_mul_one_sub_X_sub_X_sq (R : Type*) [CommRing R] :
    PowerSeries.motzkinSeries R *
      (1 - PowerSeries.X - PowerSeries.X ^ 2 * PowerSeries.motzkinSeries R) = 1 := by
  have h := PowerSeries.motzkinSeries_eq (R := R)
  linear_combination -h

/-- The Chebyshev-Motzkin polynomial sequence $Q_r(x) \in R⟦X⟧$ defined by
$Q_0(x) = 2$, $Q_1(x) = 1 - x$, and $Q_{r+2}(x) = (1 - x) Q_{r+1}(x) - x^2 Q_r(x)$, for which
$M(x)^r Q_r(x) = 1 + x^{2r} M(x)^{2r}$ for all $r \ge 0$. -/
def motzkinHullPoly (R : Type*) [CommRing R] : ℕ → R⟦X⟧
  | 0 => 2
  | 1 => 1 - PowerSeries.X
  | r + 2 => (1 - PowerSeries.X) * motzkinHullPoly R (r + 1) -
      PowerSeries.X ^ 2 * motzkinHullPoly R r

@[simp]
theorem motzkinHullPoly_zero (R : Type*) [CommRing R] :
    motzkinHullPoly R 0 = 2 := by
  rfl

@[simp]
theorem motzkinHullPoly_one (R : Type*) [CommRing R] :
    motzkinHullPoly R 1 = 1 - PowerSeries.X := by
  rfl

theorem motzkinHullPoly_add_two (R : Type*) [CommRing R] (r : ℕ) :
    motzkinHullPoly R (r + 2) =
      (1 - PowerSeries.X) * motzkinHullPoly R (r + 1) -
        PowerSeries.X ^ 2 * motzkinHullPoly R r := by
  rfl

/-- For every $r \in \mathbb{N}$, the $r$-th Motzkin convolution power $F(x, r) = M(x)^r$
satisfies the quadratic functional equation
$F(x, r) \bigl(Q_r(x) - x^{2r} F(x, r)\bigr) = 1$. -/
theorem motzkinPowSeries_mul_motzkinHullPoly (R : Type*) [CommRing R] :
    ∀ r : ℕ, motzkinPowSeries R r * motzkinHullPoly R r =
      1 + PowerSeries.X ^ (2 * r) * (motzkinPowSeries R r) ^ 2
  | 0 => by
    simp [motzkinPowSeries]
    ring
  | 1 => by
    have h := PowerSeries.motzkinSeries_eq (R := R)
    simp only [motzkinPowSeries_one, motzkinHullPoly_one, Nat.mul_one]
    linear_combination -h
  | r + 2 => by
    have hr1 := motzkinPowSeries_mul_motzkinHullPoly R (r + 1)
    have hr0 := motzkinPowSeries_mul_motzkinHullPoly R r
    have hM := PowerSeries.motzkinSeries_eq (R := R)
    simp only [motzkinPowSeries_def, motzkinHullPoly_add_two] at hr1 hr0 ⊢
    have hM1 : (PowerSeries.motzkinSeries R) ^ (r + 1) =
        (PowerSeries.motzkinSeries R) ^ r * PowerSeries.motzkinSeries R := pow_succ _ r
    have hM2 : (PowerSeries.motzkinSeries R) ^ (r + 2) =
        (PowerSeries.motzkinSeries R) ^ r * (PowerSeries.motzkinSeries R) ^ 2 := pow_add _ r 2
    have hX1 : (PowerSeries.X : R⟦X⟧) ^ (2 * (r + 1)) =
        (PowerSeries.X : R⟦X⟧) ^ (2 * r) * PowerSeries.X ^ 2 := by
      rw [Nat.mul_add, Nat.mul_one, pow_add]
    have hX2 : (PowerSeries.X : R⟦X⟧) ^ (2 * (r + 2)) =
        (PowerSeries.X : R⟦X⟧) ^ (2 * r) * PowerSeries.X ^ 4 := by
      rw [Nat.mul_add, pow_add]
    rw [hM1, hX1] at hr1
    rw [hM2, hX2]
    linear_combination
      -(PowerSeries.motzkinSeries R) ^ r * PowerSeries.motzkinSeries R *
          motzkinHullPoly R (r + 1) * hM +
      (1 + PowerSeries.X ^ 2 * (PowerSeries.motzkinSeries R) ^ 2) * hr1 -
      PowerSeries.X ^ 2 * (PowerSeries.motzkinSeries R) ^ 2 * hr0

/-- Quadratic functional equation for $F(x, r) = M(x)^r$:
$F(x, r) \bigl(Q_r(x) - x^{2r} F(x, r)\bigr) = 1$. -/
theorem motzkinPowSeries_functional_eq (R : Type*) [CommRing R] (r : ℕ) :
    motzkinPowSeries R r *
      (motzkinHullPoly R r - PowerSeries.X ^ (2 * r) * motzkinPowSeries R r) = 1 := by
  have h := motzkinPowSeries_mul_motzkinHullPoly R r
  linear_combination h

/-- Functional equation for $F(x, 2) = M(x)^2$:
$F(x, 2) \bigl(1 - 2x - x^2 - x^4 F(x, 2)\bigr) = 1$. -/
theorem motzkinPowSeries_functional_eq_two (R : Type*) [CommRing R] :
    motzkinPowSeries R 2 *
      (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 -
        PowerSeries.X ^ 4 * motzkinPowSeries R 2) = 1 := by
  have h := motzkinPowSeries_functional_eq R 2
  have hQ : motzkinHullPoly R 2 = 1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 := by
    simp only [motzkinHullPoly_add_two, Nat.zero_add, motzkinHullPoly_one, motzkinHullPoly_zero]
    ring
  rw [hQ] at h
  exact h

/-- Functional equation for $F(x, 3) = M(x)^3$ (`main.tex:386`):
$F(x, 3) = \frac{1}{1 - 3x + 2x^3 - x^6 F(x, 3)}$, written in cleared form
$F(x, 3) \bigl(1 - 3x + 2x^3 - x^6 F(x, 3)\bigr) = 1$. -/
theorem motzkinPowSeries_functional_eq_three (R : Type*) [CommRing R] :
    motzkinPowSeries R 3 *
      (1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 3 -
        PowerSeries.X ^ 6 * motzkinPowSeries R 3) = 1 := by
  have h := motzkinPowSeries_functional_eq R 3
  have hQ : motzkinHullPoly R 3 = 1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 3 := by
    simp only [motzkinHullPoly_add_two, Nat.zero_add, motzkinHullPoly_one, motzkinHullPoly_zero]
    ring
  rw [hQ] at h
  exact h

/-- Functional equation for $F(x, 4) = M(x)^4$ (`main.tex:434`):
$F(x, 4) = -\frac{1}{F(x, 4) x^8 + x^4 - 4x^3 - 2x^2 + 4x - 1}$, written in cleared form
$F(x, 4) \bigl(1 - 4x + 2x^2 + 4x^3 - x^4 - x^8 F(x, 4)\bigr) = 1$. -/
theorem motzkinPowSeries_functional_eq_four (R : Type*) [CommRing R] :
    motzkinPowSeries R 4 *
      (1 - 4 * PowerSeries.X + 2 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 -
        PowerSeries.X ^ 4 - PowerSeries.X ^ 8 * motzkinPowSeries R 4) = 1 := by
  have h := motzkinPowSeries_functional_eq R 4
  have hQ : motzkinHullPoly R 4 =
      1 - 4 * PowerSeries.X + 2 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 -
        PowerSeries.X ^ 4 := by
    simp only [motzkinHullPoly_add_two, Nat.zero_add, motzkinHullPoly_one, motzkinHullPoly_zero]
    ring
  rw [hQ] at h
  exact h

/-- Functional equation for $F(x, 5) = M(x)^5$:
$F(x, 5) \bigl(1 - 5x + 5x^2 + 5x^3 - 5x^4 - x^5 - x^{10} F(x, 5)\bigr) = 1$. -/
theorem motzkinPowSeries_functional_eq_five (R : Type*) [CommRing R] :
    motzkinPowSeries R 5 *
      (1 - 5 * PowerSeries.X + 5 * PowerSeries.X ^ 2 + 5 * PowerSeries.X ^ 3 -
        5 * PowerSeries.X ^ 4 - PowerSeries.X ^ 5 -
        PowerSeries.X ^ 10 * motzkinPowSeries R 5) = 1 := by
  have h := motzkinPowSeries_functional_eq R 5
  have hQ : motzkinHullPoly R 5 =
      1 - 5 * PowerSeries.X + 5 * PowerSeries.X ^ 2 + 5 * PowerSeries.X ^ 3 -
        5 * PowerSeries.X ^ 4 - PowerSeries.X ^ 5 := by
    simp only [motzkinHullPoly_add_two, Nat.zero_add, motzkinHullPoly_one, motzkinHullPoly_zero]
    ring
  rw [hQ] at h
  exact h

/-- Functional equation for $F(x, 6) = M(x)^6$:
$F(x, 6) \bigl(1 - 6x + 9x^2 + 4x^3 - 12x^4 + 2x^6 - x^{12} F(x, 6)\bigr) = 1$. -/
theorem motzkinPowSeries_functional_eq_six (R : Type*) [CommRing R] :
    motzkinPowSeries R 6 *
      (1 - 6 * PowerSeries.X + 9 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 -
        12 * PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 6 -
        PowerSeries.X ^ 12 * motzkinPowSeries R 6) = 1 := by
  have h := motzkinPowSeries_functional_eq R 6
  have hQ : motzkinHullPoly R 6 =
      1 - 6 * PowerSeries.X + 9 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 -
        12 * PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 6 := by
    simp only [motzkinHullPoly_add_two, Nat.zero_add, motzkinHullPoly_one, motzkinHullPoly_zero]
    ring
  rw [hQ] at h
  exact h

/-- Functional equation for $F(x, 7) = M(x)^7$:
$F(x, 7) \bigl(1 - 7x + 14x^2 - 21x^4 + 7x^5 + 7x^6 - x^7 - x^{14} F(x, 7)\bigr) = 1$. -/
theorem motzkinPowSeries_functional_eq_seven (R : Type*) [CommRing R] :
    motzkinPowSeries R 7 *
      (1 - 7 * PowerSeries.X + 14 * PowerSeries.X ^ 2 - 21 * PowerSeries.X ^ 4 +
        7 * PowerSeries.X ^ 5 + 7 * PowerSeries.X ^ 6 - PowerSeries.X ^ 7 -
        PowerSeries.X ^ 14 * motzkinPowSeries R 7) = 1 := by
  have h := motzkinPowSeries_functional_eq R 7
  have hQ : motzkinHullPoly R 7 =
      1 - 7 * PowerSeries.X + 14 * PowerSeries.X ^ 2 - 21 * PowerSeries.X ^ 4 +
        7 * PowerSeries.X ^ 5 + 7 * PowerSeries.X ^ 6 - PowerSeries.X ^ 7 := by
    simp only [motzkinHullPoly_add_two, Nat.zero_add, motzkinHullPoly_one, motzkinHullPoly_zero]
    ring
  rw [hQ] at h
  exact h

end Papers.arxiv_2502_21050

end

