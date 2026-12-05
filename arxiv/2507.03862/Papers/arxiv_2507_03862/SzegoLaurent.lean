module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Vinet, Alexei Zhedanov, "Eigenvalue
   equations for sieved polynomials or proving Askey right again", arXiv:2507.03862,
   https://arxiv.org/abs/2507.03862. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2507_03862.OpucCmv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Szegő Orthogonal Polynomials on the Real Line and CMV–Szegő Transformations

Formalizes Section 3.2.2 of Vinet and Zhedanov, *Eigenvalue equations for sieved polynomials or
proving Askey right again* (`arXiv:2507.03862`):

* **Szegő polynomials of the first and second kind**: $P_n(x)$ (`szegoP`, Eqs. (3.9)–(3.10)) and
  $Q_n(x)$ (`szegoQ`, Eq. (3.13)), their
  monicity and exact degrees (`szegoP_monic`, `szegoQ_monic`), and their symmetric Laurent
  embedding $F(z + z^{-1})$ (`toSymLaurent`, `toSymLaurent_szegoP_succ`, `toSymLaurent_szegoQ`).
* **Three-term recurrences**: $P_{n+1}(x) + b_n P_n(x) + u_n P_{n-1}(x) = x P_n(x)$
  (`szegoP_three_term`, `szegoRecU`, `szegoRecB`,
  Eqs. (3.11)–(3.12)) and $Q_{n+1}(x) + \tilde{b}_n Q_n(x) + \tilde{u}_n Q_{n-1}(x) = x Q_n(x)$
  (`szegoQ_three_term`, `szegoRecTildeU`, `szegoRecTildeB`,
  Eqs. (3.14)–(3.15)).
* **Real-line Szegő weights on $[-2, 2]$**: `szegoRealWeight`, `szegoSecondWeight`,
  `realLineInner`, and the Jacobian relation $\sqrt{4 - (2\cos\theta)^2} = 2|\sin\theta|$
  (`\label{rho_sym}`, Eqs. (3.5), (3.16)–(3.18)).
* **Christoffel, Geronimus, and inverse CMV–Szegő bridges**: double Christoffel transforms
  (`szegoQ_christoffel`, `szegoQ_christoffel_short`,
  Eqs. (3.19)–(3.20)), the Geronimus transformation (`szegoP_geronimus`, Eq. (3.21)),
  and the forward and inverse CMV–Szegő maps (`cmvPsi_odd_eq_szego`, `cmvPsi_even_eq_szego`,
  `szegoP_eq_cmvPsi`, `szegoQ_eq_cmvPsi`, Eqs. (3.22)–(3.23)).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2507_03862

open Finset MeasureTheory Polynomial
open scoped LaurentPolynomial

/-! ### Section 3.2.2: The Szegő Polynomials $P_n$ and $Q_n$ -/

/-- Extended Verblunsky sequence with the boundary convention $a_{-1} = -1$ (Section 3.2.2):
`verblunskyExt a 0 = -1` and `verblunskyExt a (m + 1) = a m`. -/
def verblunskyExt (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => -1
  | m + 1 => a m

@[simp, grind =]
theorem verblunskyExt_zero (a : ℕ → ℂ) : verblunskyExt a 0 = -1 := rfl

@[simp, grind =]
theorem verblunskyExt_succ (a : ℕ → ℂ) (m : ℕ) : verblunskyExt a (m + 1) = a m := rfl

/-- Coupled first-order step generating the monic Szegő polynomial pair $(P_{n+1}(X), Q_n(X))$ in
$\mathbb{C}[X]$ (Section 3.2.2). -/
def szegoPQ (a : ℕ → ℂ) : ℕ → ℂ[X] × ℂ[X]
  | 0 => (X - C (2 * a 0), 1)
  | n + 1 =>
    let P := (szegoPQ a n).1
    let Q := (szegoPQ a n).2
    (C ((1 - a (2 * n + 1)) / 2) * (X - C (2 * a (2 * n + 2))) * P +
        C ((1 + a (2 * n + 1)) / 2) * (X ^ 2 - C 4) * Q,
      C ((1 - a (2 * n + 1)) / 2) * P +
        C ((1 + a (2 * n + 1)) / 2) * (X + C (2 * a (2 * n + 2))) * Q)

/-- The monic Szegő polynomials of the first kind $P_n(x) \in \mathbb{C}[X]$ (`\label{P_Phi}`,
Eqs. (3.9)–(3.10)). -/
def szegoP (a : ℕ → ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | n + 1 => (szegoPQ a n).1

/-- The monic companion Szegő polynomials of the second kind $Q_n(x) \in \mathbb{C}[X]$
(`\label{Q_Sz}`, Eq. (3.13)). -/
def szegoQ (a : ℕ → ℂ) (n : ℕ) : ℂ[X] := (szegoPQ a n).2

@[simp, grind =]
theorem szegoP_zero (a : ℕ → ℂ) : szegoP a 0 = 1 := rfl

@[simp, grind =]
theorem szegoQ_zero (a : ℕ → ℂ) : szegoQ a 0 = 1 := rfl

theorem szegoP_one (a : ℕ → ℂ) : szegoP a 1 = X - C (2 * a 0) := rfl

theorem szegoP_succ_succ (a : ℕ → ℂ) (n : ℕ) :
    szegoP a (n + 2) =
      C ((1 - a (2 * n + 1)) / 2) * (X - C (2 * a (2 * n + 2))) * szegoP a (n + 1) +
        C ((1 + a (2 * n + 1)) / 2) * (X ^ 2 - C 4) * szegoQ a n := rfl

theorem szegoQ_succ (a : ℕ → ℂ) (n : ℕ) :
    szegoQ a (n + 1) =
      C ((1 - a (2 * n + 1)) / 2) * szegoP a (n + 1) +
        C ((1 + a (2 * n + 1)) / 2) * (X + C (2 * a (2 * n + 2))) * szegoQ a n := rfl

theorem poly_eq_of_two_mul_eq {p q : ℂ[X]} (h : C 2 * p = C 2 * q) : p = q := by
  have h2 : (C (1 / 2 : ℂ) : ℂ[X]) * C 2 = 1 := by rw [← map_mul]; norm_num
  linear_combination C (1 / 2 : ℂ) * h - (p - q) * h2

theorem laurent_eq_of_two_mul_eq {p q : LaurentPolynomial ℂ}
    (h : LaurentPolynomial.C 2 * p = LaurentPolynomial.C 2 * q) : p = q := by
  have h2 : (LaurentPolynomial.C (1 / 2 : ℂ) : LaurentPolynomial ℂ) *
      LaurentPolynomial.C 2 = 1 := by rw [← map_mul]; norm_num
  linear_combination LaurentPolynomial.C (1 / 2 : ℂ) * h - (p - q) * h2

private lemma two_mul_szegoP_succ_succ (a : ℕ → ℂ) (n : ℕ) :
    C 2 * szegoP a (n + 2) =
      (1 - C (a (2 * n + 1))) * (X - C 2 * C (a (2 * n + 2))) * szegoP a (n + 1) +
        (1 + C (a (2 * n + 1))) * (X ^ 2 - C 2 * C 2) * szegoQ a n := by
  have h1 : C (2 : ℂ) * C ((1 - a (2 * n + 1)) / 2) = 1 - C (a (2 * n + 1)) := by
    rw [← map_mul, mul_div_cancel₀ _ two_ne_zero, map_sub, map_one]
  have h2 : C (2 : ℂ) * C ((1 + a (2 * n + 1)) / 2) = 1 + C (a (2 * n + 1)) := by
    rw [← map_mul, mul_div_cancel₀ _ two_ne_zero, map_add, map_one]
  have h4 : (C 4 : ℂ[X]) = C 2 * C 2 := by rw [← map_mul]; norm_num
  rw [szegoP_succ_succ, map_mul, h4]
  linear_combination
    ((X - C 2 * C (a (2 * n + 2))) * szegoP a (n + 1)) * h1 +
      ((X ^ 2 - C 2 * C 2) * szegoQ a n) * h2

private lemma two_mul_szegoQ_succ (a : ℕ → ℂ) (n : ℕ) :
    C 2 * szegoQ a (n + 1) =
      (1 - C (a (2 * n + 1))) * szegoP a (n + 1) +
        (1 + C (a (2 * n + 1))) * (X + C 2 * C (a (2 * n + 2))) * szegoQ a n := by
  have h1 : C (2 : ℂ) * C ((1 - a (2 * n + 1)) / 2) = 1 - C (a (2 * n + 1)) := by
    rw [← map_mul, mul_div_cancel₀ _ two_ne_zero, map_sub, map_one]
  have h2 : C (2 : ℂ) * C ((1 + a (2 * n + 1)) / 2) = 1 + C (a (2 * n + 1)) := by
    rw [← map_mul, mul_div_cancel₀ _ two_ne_zero, map_add, map_one]
  rw [szegoQ_succ, map_mul]
  linear_combination (szegoP a (n + 1)) * h1 +
    ((X + C 2 * C (a (2 * n + 2))) * szegoQ a n) * h2

/-- The Szegő Laurent argument $x(z) = z + z^{-1}$ in $\mathbb{C}[T; T^{-1}]$ (`\label{P_x}`,
Eq. (3.10)). -/
def laurentX : LaurentPolynomial ℂ := LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)

theorem laurentX_def : laurentX = LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) := rfl

/-- The anti-symmetric factor $\phi(z) = z - z^{-1}$ in $\mathbb{C}[T; T^{-1}]$. -/
def laurentPhi : LaurentPolynomial ℂ := LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)

theorem laurentPhi_def : laurentPhi = LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) := rfl

@[simp, grind =]
theorem laurentEval_laurentX (z : ℂ) : laurentEval laurentX z = z + z⁻¹ := by simp [laurentX]

@[simp, grind =]
theorem laurentEval_laurentPhi (z : ℂ) : laurentEval laurentPhi z = z - z⁻¹ := by simp [laurentPhi]

@[simp, grind =]
theorem invert_laurentX : laurentX.invert = laurentX := by simp [laurentX, add_comm]

@[simp, grind =]
theorem invert_laurentPhi : laurentPhi.invert = -laurentPhi := by simp [laurentPhi, sub_eq_add_neg]

theorem laurentX_sq_sub_four : laurentX ^ 2 - LaurentPolynomial.C 4 = laurentPhi ^ 2 := by
  have h1 : (LaurentPolynomial.T 1 : LaurentPolynomial ℂ) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have h4 : (LaurentPolynomial.C 4 : LaurentPolynomial ℂ) = 4 := by
    simpa using (map_ofNat LaurentPolynomial.C 4)
  dsimp only [laurentX, laurentPhi]; rw [h4]; linear_combination 4 * h1

/-- Embedding a polynomial $F(x) \in \mathbb{C}[X]$ as a symmetric Laurent polynomial
$F(z + z^{-1}) \in \mathbb{C}[T; T^{-1}]$. -/
def toSymLaurent (F : ℂ[X]) : LaurentPolynomial ℂ := aeval laurentX F

@[simp, grind =]
theorem toSymLaurent_C (c : ℂ) : toSymLaurent (C c) = LaurentPolynomial.C c := by
  rw [toSymLaurent, aeval_C, LaurentPolynomial.C_eq_algebraMap]

@[simp, grind =]
theorem toSymLaurent_X : toSymLaurent X = laurentX := by simp [toSymLaurent]

@[simp, grind =]
theorem toSymLaurent_one : toSymLaurent 1 = 1 := by simp [toSymLaurent]

@[simp, grind =]
theorem toSymLaurent_add (F G : ℂ[X]) :
    toSymLaurent (F + G) = toSymLaurent F + toSymLaurent G := map_add _ F G

@[simp, grind =]
theorem toSymLaurent_sub (F G : ℂ[X]) :
    toSymLaurent (F - G) = toSymLaurent F - toSymLaurent G := map_sub _ F G

@[simp, grind =]
theorem toSymLaurent_mul (F G : ℂ[X]) :
    toSymLaurent (F * G) = toSymLaurent F * toSymLaurent G := map_mul _ F G

@[simp, grind =]
theorem toSymLaurent_pow (F : ℂ[X]) (n : ℕ) :
    toSymLaurent (F ^ n) = (toSymLaurent F) ^ n := map_pow _ F n

/-- Every polynomial in $x(z) = z + z^{-1}$ is invariant under $z \mapsto z^{-1}$
(Section 3.2.2). -/
@[simp, grind =]
theorem invert_toSymLaurent (F : ℂ[X]) : (toSymLaurent F).invert = toSymLaurent F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => rw [toSymLaurent_add, map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, toSymLaurent_mul, toSymLaurent_C, toSymLaurent_pow,
      toSymLaurent_X, map_mul, LaurentPolynomial.invert_C, map_pow, invert_laurentX]

theorem laurentEval_toSymLaurent (F : ℂ[X]) {z : ℂ} (hz : z ≠ 0) :
    laurentEval (toSymLaurent F) z = F.eval (z + z⁻¹) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => rw [toSymLaurent_add, laurentEval_add, hp, hq, eval_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, toSymLaurent_mul, toSymLaurent_C,
      laurentEval_C_mul, eval_mul, eval_C, eval_pow, eval_X]; congr 1
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, toSymLaurent_mul, toSymLaurent_X, laurentEval_mul _ _ hz, ih,
        laurentEval_laurentX, pow_succ]

/-- Simultaneous verification of the Szegő Laurent representations (`\label{P_Phi}`, Eq. (3.9),
and `\label{Q_Sz}`, Eq. (3.13)):
$P_{n+1}(z + z^{-1}) = \psi_{2n+1}(z) + \psi_{2n+1}(1/z)$ and
$(z - z^{-1}) Q_n(z + z^{-1}) = \psi_{2n+1}(z) - \psi_{2n+1}(1/z)$. -/
theorem toSymLaurent_szegoP_and_szegoQ (a : ℕ → ℂ) (n : ℕ) :
    toSymLaurent (szegoP a (n + 1)) = cmvPsi a (2 * n + 1) + (cmvPsi a (2 * n + 1)).invert ∧
      laurentPhi * toSymLaurent (szegoQ a n) =
        cmvPsi a (2 * n + 1) - (cmvPsi a (2 * n + 1)).invert := by
  induction n with
  | zero =>
    simp only [mul_zero, zero_add, szegoP_one, szegoQ_zero, toSymLaurent_sub, toSymLaurent_X,
      toSymLaurent_C, toSymLaurent_one, mul_one, cmvPsi_one, map_sub, LaurentPolynomial.invert_T,
      LaurentPolynomial.invert_C]
    constructor
    · dsimp only [laurentX]
      rw [show (2 * a 0 : ℂ) = a 0 + a 0 by ring, map_add]
      ring
    · dsimp only [laurentPhi]
      ring
  | succ m ih =>
    rcases ih with ⟨ihP, ihQ⟩
    have hstep1 := cmvPsi_even_step a m
    have hstep2 := cmvPsi_odd_step a (m + 1)
    have hodd : cmvPsi a (2 * (m + 1) + 1) =
        (LaurentPolynomial.T 1 +
            LaurentPolynomial.C (a (2 * m + 2)) * LaurentPolynomial.C (a (2 * m + 1))) *
          cmvPsi a (2 * m + 1) -
          (LaurentPolynomial.C (a (2 * m + 1)) * LaurentPolynomial.T 1 +
            LaurentPolynomial.C (a (2 * m + 2))) * (cmvPsi a (2 * m + 1)).invert := by
      rw [hstep2, hstep1, show a (2 * (m + 1)) = a (2 * m + 2) by rfl, map_sub, map_mul,
        laurent_invert_invert, LaurentPolynomial.invert_C]
      ring
    have hodd_inv : (cmvPsi a (2 * (m + 1) + 1)).invert =
        (LaurentPolynomial.T (-1) +
            LaurentPolynomial.C (a (2 * m + 2)) * LaurentPolynomial.C (a (2 * m + 1))) *
          (cmvPsi a (2 * m + 1)).invert -
          (LaurentPolynomial.C (a (2 * m + 1)) * LaurentPolynomial.T (-1) +
            LaurentPolynomial.C (a (2 * m + 2))) * cmvPsi a (2 * m + 1) := by
      have h := congrArg LaurentPolynomial.invert hodd
      simp only [map_sub, map_mul, map_add, LaurentPolynomial.invert_T,
        LaurentPolynomial.invert_C, laurent_invert_invert] at h
      exact h
    have hP2 := congrArg toSymLaurent (two_mul_szegoP_succ_succ a m)
    have hQ2 := congrArg toSymLaurent (two_mul_szegoQ_succ a m)
    have hsq : toSymLaurent (X ^ 2 - C 2 * C 2) = laurentPhi ^ 2 := by
      rw [← map_mul, show (2 * 2 : ℂ) = 4 by norm_num, toSymLaurent_sub, toSymLaurent_pow,
        toSymLaurent_X, toSymLaurent_C, laurentX_sq_sub_four]
    simp only [toSymLaurent_add, toSymLaurent_sub, toSymLaurent_mul, toSymLaurent_C,
      toSymLaurent_X, toSymLaurent_one, hsq] at hP2 hQ2
    have hphiQ : laurentPhi ^ 2 * toSymLaurent (szegoQ a m) =
        laurentPhi * (cmvPsi a (2 * m + 1) - (cmvPsi a (2 * m + 1)).invert) := by
      rw [sq, mul_assoc, ihQ]
    have hC2 : (LaurentPolynomial.C 2 : LaurentPolynomial ℂ) = 1 + 1 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
    constructor
    · apply laurent_eq_of_two_mul_eq
      rw [hP2, ihP,
        show (1 + LaurentPolynomial.C (a (2 * m + 1))) * laurentPhi ^ 2 *
            toSymLaurent (szegoQ a m) =
          (1 + LaurentPolynomial.C (a (2 * m + 1))) *
            (laurentPhi ^ 2 * toSymLaurent (szegoQ a m)) by ring,
        hphiQ, hodd_inv, hodd, hC2]
      dsimp only [laurentX, laurentPhi]
      ring
    · apply laurent_eq_of_two_mul_eq
      rw [show LaurentPolynomial.C 2 * (laurentPhi * toSymLaurent (szegoQ a (m + 1))) =
          laurentPhi * (LaurentPolynomial.C 2 * toSymLaurent (szegoQ a (m + 1))) by ring,
        hQ2, ihP,
        show laurentPhi * ((1 - LaurentPolynomial.C (a (2 * m + 1))) *
            (cmvPsi a (2 * m + 1) + (cmvPsi a (2 * m + 1)).invert) +
          (1 + LaurentPolynomial.C (a (2 * m + 1))) *
            (laurentX + LaurentPolynomial.C 2 * LaurentPolynomial.C (a (2 * m + 2))) *
            toSymLaurent (szegoQ a m)) =
          (1 - LaurentPolynomial.C (a (2 * m + 1))) * laurentPhi *
            (cmvPsi a (2 * m + 1) + (cmvPsi a (2 * m + 1)).invert) +
          (1 + LaurentPolynomial.C (a (2 * m + 1))) *
            (laurentX + LaurentPolynomial.C 2 * LaurentPolynomial.C (a (2 * m + 2))) *
            (laurentPhi * toSymLaurent (szegoQ a m)) by ring,
        ihQ, hodd_inv, hodd, hC2]
      dsimp only [laurentX, laurentPhi]
      ring

/-- Szegő representation $P_n(z + z^{-1}) = \psi_{2n-1}(z) + \psi_{2n-1}(1/z)$ for $n \ge 1$
(`\label{P_Phi}`, Eq. (3.9)). -/
theorem toSymLaurent_szegoP_succ (a : ℕ → ℂ) (n : ℕ) :
    toSymLaurent (szegoP a (n + 1)) =
      cmvPsi a (2 * n + 1) + (cmvPsi a (2 * n + 1)).invert :=
  (toSymLaurent_szegoP_and_szegoQ a n).1

/-- Szegő representation $(z - z^{-1}) Q_n(z + z^{-1}) = \psi_{2n+1}(z) - \psi_{2n+1}(1/z)$
(`\label{Q_Sz}`, Eq. (3.13)). -/
theorem toSymLaurent_szegoQ (a : ℕ → ℂ) (n : ℕ) :
    laurentPhi * toSymLaurent (szegoQ a n) =
      cmvPsi a (2 * n + 1) - (cmvPsi a (2 * n + 1)).invert :=
  (toSymLaurent_szegoP_and_szegoQ a n).2

/-- Pointwise identity $P_{n+1}(z + z^{-1}) = \psi_{2n+1}(z) + \psi_{2n+1}(z^{-1})$ for $z \ne 0$
(`\label{P_Phi}`, Eq. (3.9)). -/
theorem eval_szegoP_succ (a : ℕ → ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (szegoP a (n + 1)).eval (z + z⁻¹) =
      cmvPsiFun a (2 * n + 1) z + cmvPsiFun a (2 * n + 1) z⁻¹ := by
  rw [← laurentEval_toSymLaurent _ hz, toSymLaurent_szegoP_succ, laurentEval_add,
    laurentEval_invert, cmvPsiFun_def, cmvPsiFun_def]

/-- Pointwise identity $(z - z^{-1}) Q_n(z + z^{-1}) = \psi_{2n+1}(z) - \psi_{2n+1}(z^{-1})$ for
$z \ne 0$ (`\label{Q_Sz}`, Eq. (3.13)). -/
theorem eval_szegoQ (a : ℕ → ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (z - z⁻¹) * (szegoQ a n).eval (z + z⁻¹) =
      cmvPsiFun a (2 * n + 1) z - cmvPsiFun a (2 * n + 1) z⁻¹ := by
  rw [← laurentEval_laurentPhi, ← laurentEval_toSymLaurent _ hz, ← laurentEval_mul _ _ hz,
    toSymLaurent_szegoQ, laurentEval_sub, laurentEval_invert, cmvPsiFun_def, cmvPsiFun_def]

/-- Inverse map expressing $\psi_{2n+1}(z)$ in terms of $P_{n+1}(x(z))$ and $Q_n(x(z))$
(`\label{psi_PQ}`, Eq. (3.22a)). -/
theorem cmvPsi_odd_eq_szego (a : ℕ → ℂ) (n : ℕ) :
    cmvPsi a (2 * n + 1) =
      LaurentPolynomial.C (1 / 2 : ℂ) *
        (toSymLaurent (szegoP a (n + 1)) + laurentPhi * toSymLaurent (szegoQ a n)) := by
  apply laurent_eq_of_two_mul_eq
  have hP := toSymLaurent_szegoP_succ a n
  have hQ := toSymLaurent_szegoQ a n
  have h2 : (LaurentPolynomial.C 2 : LaurentPolynomial ℂ) *
      LaurentPolynomial.C (1 / 2 : ℂ) = 1 := by rw [← map_mul]; norm_num
  have hC2 : (LaurentPolynomial.C 2 : LaurentPolynomial ℂ) = 1 + 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  rw [hP, hQ, ← mul_assoc, h2, one_mul, hC2]; ring

/-- Inverse map expressing $\psi_{2(n+1)}(z)$ in terms of $P_{n+1}(x(z))$ and $Q_n(x(z))$
(`\label{psi_PQ}`, Eq. (3.22b)). -/
theorem cmvPsi_even_eq_szego (a : ℕ → ℂ) (n : ℕ) :
    cmvPsi a (2 * (n + 1)) =
      LaurentPolynomial.C (1 / 2 : ℂ) *
        (LaurentPolynomial.C (1 - a (2 * n + 1)) * toSymLaurent (szegoP a (n + 1)) -
          LaurentPolynomial.C (1 + a (2 * n + 1)) * laurentPhi * toSymLaurent (szegoQ a n)) := by
  rw [cmvPsi_even_step, cmvPsi_odd_eq_szego, map_mul, map_add, map_mul,
    LaurentPolynomial.invert_C, invert_toSymLaurent (szegoP a (n + 1)),
    invert_toSymLaurent (szegoQ a n), invert_laurentPhi]
  simp only [map_sub, map_add, map_one]; ring

/-- Expression of $P_{n+1}(x(z))$ in terms of $\psi_{2(n+1)}(z)$ and $\psi_{2n+1}(z)$
(`\label{PQ_psi}`, Eq. (3.23a)). -/
theorem szegoP_eq_cmvPsi (a : ℕ → ℂ) (n : ℕ) :
    toSymLaurent (szegoP a (n + 1)) =
      cmvPsi a (2 * (n + 1)) +
        LaurentPolynomial.C (1 + a (2 * n + 1)) * cmvPsi a (2 * n + 1) := by
  rw [toSymLaurent_szegoP_succ, cmvPsi_even_step, map_add, map_one]; ring

/-- Expression of $(z - z^{-1}) Q_n(x(z))$ in terms of $\psi_{2(n+1)}(z)$ and $\psi_{2n+1}(z)$
(`\label{PQ_psi}`, Eq. (3.23b)). -/
theorem szegoQ_eq_cmvPsi (a : ℕ → ℂ) (n : ℕ) :
    laurentPhi * toSymLaurent (szegoQ a n) =
      -cmvPsi a (2 * (n + 1)) +
        LaurentPolynomial.C (1 - a (2 * n + 1)) * cmvPsi a (2 * n + 1) := by
  rw [toSymLaurent_szegoQ, cmvPsi_even_step, map_sub, map_one]; ring

/-- Pointwise expression of $P_{n+1}(z + z^{-1})$ in terms of $\psi_{2n+2}(z)$ and $\psi_{2n+1}(z)$
(`\label{PQ_psi}`, Eq. (3.23a)). -/
theorem eval_szegoP_eq_cmvPsiFun (a : ℕ → ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (szegoP a (n + 1)).eval (z + z⁻¹) =
      cmvPsiFun a (2 * (n + 1)) z + (1 + a (2 * n + 1)) * cmvPsiFun a (2 * n + 1) z := by
  rw [← laurentEval_toSymLaurent _ hz, szegoP_eq_cmvPsi, laurentEval_add,
    laurentEval_C_mul, cmvPsiFun_def, cmvPsiFun_def]

/-- Pointwise expression of $(z - z^{-1}) Q_n(z + z^{-1})$ in terms of $\psi_{2n+2}(z)$ and
$\psi_{2n+1}(z)$ (`\label{PQ_psi}`, Eq. (3.23b)). -/
theorem eval_szegoQ_eq_cmvPsiFun (a : ℕ → ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (z - z⁻¹) * (szegoQ a n).eval (z + z⁻¹) =
      -cmvPsiFun a (2 * (n + 1)) z + (1 - a (2 * n + 1)) * cmvPsiFun a (2 * n + 1) z := by
  rw [← laurentEval_laurentPhi, ← laurentEval_toSymLaurent _ hz, ← laurentEval_mul _ _ hz,
    szegoQ_eq_cmvPsi, laurentEval_add, laurentEval_neg, laurentEval_C_mul, cmvPsiFun_def,
    cmvPsiFun_def]

/-- Degree and monicity of the Szegő polynomials $P_n(x)$ and $Q_n(x)$ (`\label{P_x}`,
Eq. (3.10)). -/
theorem natDegree_and_coeff_szegoPQ (a : ℕ → ℂ) (n : ℕ) :
    (szegoP a (n + 1)).natDegree ≤ n + 1 ∧ (szegoP a (n + 1)).coeff (n + 1) = 1 ∧
      (szegoQ a n).natDegree ≤ n ∧ (szegoQ a n).coeff n = 1 := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [szegoP_one]
      exact (natDegree_sub_le _ _).trans (max_le (by simp) (by rw [natDegree_C]; omega))
    · simp [szegoP_one]
    · simp [szegoQ_zero]
    · simp [szegoQ_zero]
  | succ m ih =>
    rcases ih with ⟨hdP, hcP, hdQ, hcQ⟩
    have hdX1 : (X - C (2 * a (2 * m + 2))).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by rw [natDegree_C]; omega))
    have hdX2 : (X + C (2 * a (2 * m + 2))).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (by rw [natDegree_C]; omega))
    have hdX4 : (X ^ 2 - C (4 : ℂ)).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by rw [natDegree_C]; omega))
    have hXP_coeff : ((X - C (2 * a (2 * m + 2))) * szegoP a (m + 1)).coeff (m + 2) = 1 := by
      rw [sub_mul, coeff_sub, show m + 2 = (m + 1) + 1 by omega, coeff_X_mul, hcP,
        coeff_C_mul, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdP), mul_zero, sub_zero]
    have hX4Q_coeff : ((X ^ 2 - C (4 : ℂ)) * szegoQ a m).coeff (m + 2) = 1 := by
      rw [sub_mul, coeff_sub, show m + 2 = m + 2 by rfl, coeff_X_pow_mul, hcQ,
        coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
    have hXQ_coeff : ((X + C (2 * a (2 * m + 2))) * szegoQ a m).coeff (m + 1) = 1 := by
      rw [add_mul, coeff_add, coeff_X_mul, hcQ, coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdQ), mul_zero, add_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [szegoP_succ_succ]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [mul_assoc]
        refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
      · rw [mul_assoc]
        refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
    · rw [szegoP_succ_succ, mul_assoc, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul,
        hXP_coeff, hX4Q_coeff]; ring
    · rw [szegoQ_succ]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans hdP
      · rw [mul_assoc]
        exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
    · rw [szegoQ_succ, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul, hcP, hXQ_coeff]; ring

theorem szegoP_monic (a : ℕ → ℂ) (n : ℕ) : (szegoP a n).Monic ∧ (szegoP a n).natDegree = n := by
  cases n with
  | zero => simp
  | succ m =>
    rcases natDegree_and_coeff_szegoPQ a m with ⟨hdP, hcP, _, _⟩
    have hdeg : (szegoP a (m + 1)).natDegree = m + 1 :=
      le_antisymm hdP (le_natDegree_of_ne_zero (hcP.symm ▸ one_ne_zero))
    exact ⟨by rw [Monic.def, leadingCoeff, hdeg, hcP], hdeg⟩

theorem szegoQ_monic (a : ℕ → ℂ) (n : ℕ) : (szegoQ a n).Monic ∧ (szegoQ a n).natDegree = n := by
  rcases natDegree_and_coeff_szegoPQ a n with ⟨_, _, hdQ, hcQ⟩
  have hdeg : (szegoQ a n).natDegree = n :=
    le_antisymm hdQ (le_natDegree_of_ne_zero (hcQ.symm ▸ one_ne_zero))
  exact ⟨by rw [Monic.def, leadingCoeff, hdeg, hcQ], hdeg⟩

/-- Recurrence coefficient $u_n = (1 + a_{2n-1})(1 - a_{2n-3})(1 - a_{2n-2}^2)$ for $P_n$
(`\label{xi_Sz}`, Eq. (3.12a), with $a_{-1} = -1$). -/
def szegoRecU (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  (1 + verblunskyExt a (2 * n)) * (1 - verblunskyExt a (2 * n - 2)) *
    (1 - (a (2 * n - 2)) ^ 2)

/-- Recurrence coefficient $b_n = a_{2n}(1 - a_{2n-1}) - a_{2n-2}(1 + a_{2n-1})$ for $P_n$
(`\label{xi_Sz}`, Eq. (3.12b), with $a_{-1} = -1$). -/
def szegoRecB (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a (2 * n) * (1 - verblunskyExt a (2 * n)) - a (2 * n - 2) * (1 + verblunskyExt a (2 * n))

theorem szegoRecB_def (a : ℕ → ℂ) (n : ℕ) :
    szegoRecB a n =
      a (2 * n) * (1 - verblunskyExt a (2 * n)) - a (2 * n - 2) * (1 + verblunskyExt a (2 * n)) :=
  rfl

/-- Recurrence coefficient $\tilde{u}_n = (1 + a_{2n-1})(1 - a_{2n+1})(1 - a_{2n}^2)$ for $Q_n$
(`\label{xi_Sz_Q}`, Eq. (3.15a)). -/
def szegoRecTildeU (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  (1 + verblunskyExt a (2 * n)) * (1 - a (2 * n + 1)) * (1 - (a (2 * n)) ^ 2)

theorem szegoRecTildeU_def (a : ℕ → ℂ) (n : ℕ) :
    szegoRecTildeU a n =
      (1 + verblunskyExt a (2 * n)) * (1 - a (2 * n + 1)) * (1 - (a (2 * n)) ^ 2) := rfl

/-- Recurrence coefficient $\tilde{b}_n = a_{2n}(1 - a_{2n+1}) - a_{2n+2}(1 + a_{2n+1})$ for $Q_n$
(`\label{xi_Sz_Q}`, Eq. (3.15b)). -/
def szegoRecTildeB (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a (2 * n) * (1 - a (2 * n + 1)) - a (2 * n + 2) * (1 + a (2 * n + 1))

theorem szegoRecTildeB_def (a : ℕ → ℂ) (n : ℕ) :
    szegoRecTildeB a n =
      a (2 * n) * (1 - a (2 * n + 1)) - a (2 * n + 2) * (1 + a (2 * n + 1)) := rfl

theorem szegoRecU_succ (a : ℕ → ℂ) (n : ℕ) :
    szegoRecU a (n + 1) =
      (1 + a (2 * n + 1)) * (1 - verblunskyExt a (2 * n)) * (1 - (a (2 * n)) ^ 2) := by
  rw [szegoRecU, show 2 * (n + 1) = (2 * n + 1) + 1 by omega, verblunskyExt_succ,
    show 2 * n + 1 + 1 - 2 = 2 * n by omega]

theorem szegoRecB_succ (a : ℕ → ℂ) (n : ℕ) :
    szegoRecB a (n + 1) =
      a (2 * n + 2) * (1 - a (2 * n + 1)) - a (2 * n) * (1 + a (2 * n + 1)) := by
  rw [szegoRecB, show 2 * (n + 1) = (2 * n + 1) + 1 by omega, verblunskyExt_succ,
    show 2 * n + 1 + 1 - 2 = 2 * n by omega]

/-- Double Christoffel transform expressing $(x^2 - 4) Q_{n-1}(x)$ in terms of $P_n(x)$ and
$P_{n-1}(x)$ (`\label{Q-->P}`, Eq. (3.20)). -/
theorem szegoQ_christoffel_short (a : ℕ → ℂ) (n : ℕ) :
    (X ^ 2 - C 4) * szegoQ a n =
      (X + C (2 * a (2 * n))) * szegoP a (n + 1) -
        C (2 * (1 - verblunskyExt a (2 * n)) * (1 - (a (2 * n)) ^ 2)) * szegoP a n := by
  have h4 : (C 4 : ℂ[X]) = C 2 * C 2 := by
    rw [← map_mul]; norm_num
  have hC2 : (C 2 : ℂ[X]) = 1 + 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  cases n with
  | zero =>
    rw [szegoP_one, szegoP_zero, szegoQ_zero, h4]
    simp only [mul_zero, verblunskyExt_zero, sub_neg_eq_add, mul_one,
      map_mul, map_sub, map_add, map_one, map_pow, hC2]
    ring
  | succ m =>
    apply poly_eq_of_two_mul_eq
    have hP := two_mul_szegoP_succ_succ a m
    have hQ := two_mul_szegoQ_succ a m
    rw [show 2 * (m + 1) = 2 * m + 2 by omega,
      show verblunskyExt a (2 * m + 2) = a (2 * m + 1) by rfl, h4]
    simp only [map_mul, map_sub, map_one, map_pow]
    linear_combination
      (X ^ 2 - C 2 * C 2) * hQ - (X + C 2 * C (a (2 * m + 2))) * hP

/-- Three-term recurrence relation for the Szegő polynomials $P_n(x)$ of the first kind:
$P_{n+2}(x) + b_{n+1} P_{n+1}(x) + u_{n+1} P_n(x) = x P_{n+1}(x)$ (`\label{rec_P_Sz}`, Eqs.
(3.11)–(3.12)). -/
theorem szegoP_three_term (a : ℕ → ℂ) (n : ℕ) :
    szegoP a (n + 2) + C (szegoRecB a (n + 1)) * szegoP a (n + 1) +
        C (szegoRecU a (n + 1)) * szegoP a n =
      X * szegoP a (n + 1) := by
  apply poly_eq_of_two_mul_eq
  have hP := two_mul_szegoP_succ_succ a n
  have hQ := szegoQ_christoffel_short a n
  have h4 : (C 4 : ℂ[X]) = C 2 * C 2 := by
    rw [← map_mul]; norm_num
  have hC2 : (C 2 : ℂ[X]) = 1 + 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  rw [h4] at hQ
  rw [szegoRecB_succ, szegoRecU_succ]
  simp only [map_mul, map_sub, map_add, map_one, map_pow, hC2] at hP hQ ⊢
  linear_combination hP + (1 + C (a (2 * n + 1))) * hQ

/-- Double Christoffel transform expressing $(x^2 - 4) Q_{n-1}(x)$ in terms of $P_{n+1}(x)$,
$P_n(x)$, and $P_{n-1}(x)$ (`\label{Q->P}`, Eq. (3.19)). -/
theorem szegoQ_christoffel (a : ℕ → ℂ) (n : ℕ) :
    (X ^ 2 - C 4) * szegoQ a n =
      szegoP a (n + 2) +
        C ((a (2 * n + 2) + a (2 * n)) * (1 - a (2 * n + 1))) * szegoP a (n + 1) -
        C ((1 - a (2 * n + 1)) * (1 - verblunskyExt a (2 * n)) *
          (1 - (a (2 * n)) ^ 2)) * szegoP a n := by
  have hshort := szegoQ_christoffel_short a n
  have hrec := szegoP_three_term a n
  have hC2 : (C 2 : ℂ[X]) = 1 + 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  rw [szegoRecB_succ, szegoRecU_succ] at hrec
  simp only [map_mul, map_sub, map_add, map_one, map_pow, hC2] at hshort hrec ⊢
  linear_combination hshort - hrec

/-- Auxiliary relation
$(X - 2 a_{2n}) Q_n(X) = P_{n+1}(X) + 2(1 + a_{2n-1})(1 - a_{2n}^2) Q_{n-1}(X)$
linking $Q_n$ and $P_{n+1}$. -/
private theorem szegoQ_mul_X_sub_eq_szegoP (a : ℕ → ℂ) (n : ℕ) :
    (X - C (2 * a (2 * n + 2))) * szegoQ a (n + 1) =
      szegoP a (n + 2) +
        C (2 * (1 + a (2 * n + 1)) * (1 - (a (2 * n + 2)) ^ 2)) * szegoQ a n := by
  apply poly_eq_of_two_mul_eq
  have hP := two_mul_szegoP_succ_succ a n
  have hQ := two_mul_szegoQ_succ a n
  simp only [map_mul, map_sub, map_add, map_one, map_pow]
  linear_combination (X - C 2 * C (a (2 * n + 2))) * hQ - hP

/-- The Geronimus transformation expressing $P_{n+2}(x)$ in terms of $Q_{n+2}(x)$, $Q_{n+1}(x)$,
and $Q_n(x)$ (`\label{PQG}`, Eq. (3.21)). -/
theorem szegoP_geronimus (a : ℕ → ℂ) (n : ℕ) :
    szegoP a (n + 2) =
      szegoQ a (n + 2) -
        C ((1 + a (2 * n + 3)) * (a (2 * n + 4) + a (2 * n + 2))) * szegoQ a (n + 1) -
        C ((1 + a (2 * n + 3)) * (1 + a (2 * n + 1)) * (1 - (a (2 * n + 2)) ^ 2)) *
          szegoQ a n := by
  apply poly_eq_of_two_mul_eq
  have hQ2 := two_mul_szegoQ_succ a (n + 1)
  have haux := szegoQ_mul_X_sub_eq_szegoP a n
  have hC2 : (C 2 : ℂ[X]) = 1 + 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
    show 2 * (n + 1) + 2 = 2 * n + 4 by omega,
    show n + 1 + 1 = n + 2 by omega] at hQ2
  simp only [map_mul, map_sub, map_add, map_one, map_pow] at hQ2 haux ⊢
  rw [hC2] at hQ2 haux ⊢
  linear_combination -hQ2 - (1 + C (a (2 * n + 3))) * haux

/-- Three-term recurrence relation for the companion Szegő polynomials $Q_n(x)$ of the second
kind: $Q_{n+2}(x) + \tilde{b}_{n+1} Q_{n+1}(x) + \tilde{u}_{n+1} Q_n(x) = x Q_{n+1}(x)$
(`\label{rec_Q_Sz}`, Eqs. (3.14)–(3.15)). -/
theorem szegoQ_three_term (a : ℕ → ℂ) (n : ℕ) :
    szegoQ a (n + 2) + C (szegoRecTildeB a (n + 1)) * szegoQ a (n + 1) +
        C (szegoRecTildeU a (n + 1)) * szegoQ a n =
      X * szegoQ a (n + 1) := by
  have hG := szegoP_geronimus a n
  have haux := szegoQ_mul_X_sub_eq_szegoP a n
  have hC2 : (C 2 : ℂ[X]) = 1 + 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  rw [szegoRecTildeB, szegoRecTildeU,
    show 2 * (n + 1) = 2 * n + 2 by omega,
    show 2 * n + 2 + 1 = 2 * n + 3 by omega,
    show 2 * n + 2 + 2 = 2 * n + 4 by omega,
    show verblunskyExt a (2 * n + 2) = a (2 * n + 1) by rfl]
  simp only [map_mul, map_sub, map_add, map_one, map_pow, hC2] at hG haux ⊢
  linear_combination -hG - haux

/-! ### Real-Line Szegő Weights and Orthogonality Pairing on $[-2, 2]$ -/

/-- Real-line Szegő weight $w(x) = \frac{\rho(\theta)}{\sqrt{4 - x^2}}$ on $(-2, 2)$ expressed
for a weight $\rho$ refactored as $\tilde{\rho}(2\cos\theta) = \rho(\theta)$ (`\label{w_rho}`,
Eq. (3.18)). -/
def szegoRealWeight (ρx : ℝ → ℝ) (x : ℝ) : ℝ :=
  ρx x / Real.sqrt (4 - x ^ 2)

/-- Companion Szegő weight $w_Q(x) = w(x)(4 - x^2)$ for the polynomials $Q_n(x)$ on $[-2, 2]$
(`\label{ort_Q}`, Eq. (3.17)). -/
def szegoSecondWeight (ρx : ℝ → ℝ) (x : ℝ) : ℝ :=
  szegoRealWeight ρx x * (4 - x ^ 2)

/-- Real-line orthogonality pairing $\int_{-2}^2 P(x) Q(x) w(x)\, dx$ on $[-2, 2]$
(`\label{ort_P}`, Eqs. (3.16)–(3.17)). -/
def realLineInner (w : ℝ → ℝ) (P Q : ℂ[X]) : ℂ :=
  ∫ x in (-2 : ℝ)..(2 : ℝ), P.eval (x : ℂ) * Q.eval (x : ℂ) * (w x : ℂ)

/-- Under the Szegő substitution $x = 2\cos\theta$, $\sqrt{4 - x^2} = 2|\sin\theta|$
(`\label{w_rho}`, Eq. (3.18)). -/
theorem sqrt_four_sub_two_cos_sq (θ : ℝ) :
    Real.sqrt (4 - (2 * Real.cos θ) ^ 2) = 2 * |Real.sin θ| := by
  have htrig : 4 - (2 * Real.cos θ) ^ 2 = (2 * Real.sin θ) ^ 2 := by
    linear_combination 4 * (Real.sin_sq_add_cos_sq θ).symm
  rw [htrig, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Recovering $\rho(\theta)$ from the Szegő real-line weight $w(2\cos\theta)$ when
$\sin\theta \ne 0$ (`\label{rho_sym}`, Eqs. (3.5) and (3.18)). -/
theorem szegoRealWeight_two_cos (ρx : ℝ → ℝ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    szegoRealWeight ρx (2 * Real.cos θ) * (2 * |Real.sin θ|) = ρx (2 * Real.cos θ) := by
  rw [szegoRealWeight, sqrt_four_sub_two_cos_sq]
  have hne : 2 * |Real.sin θ| ≠ 0 := mul_ne_zero two_ne_zero (abs_ne_zero.mpr hsin)
  exact div_mul_cancel₀ _ hne

/-! ### Euler Differential Operator $z \partial_z$ on Laurent Polynomials -/

/-- Algebraic Euler derivative $z \partial_z \left(\sum_k c_k z^k\right) = \sum_k k c_k z^k$ on
$\mathbb{C}[T; T^{-1}]$. -/
def laurentZDeriv (p : LaurentPolynomial ℂ) : LaurentPolynomial ℂ :=
  p.coeff.sum fun k c ↦ LaurentPolynomial.C ((k : ℂ) * c) * LaurentPolynomial.T k

@[simp, grind =]
theorem laurentZDeriv_zero : laurentZDeriv 0 = 0 := by simp [laurentZDeriv]

@[simp, grind =]
theorem laurentZDeriv_add (p q : LaurentPolynomial ℂ) :
    laurentZDeriv (p + q) = laurentZDeriv p + laurentZDeriv q := by
  simp [laurentZDeriv, Finsupp.sum_add_index, mul_add, add_mul]

@[simp, grind =]
theorem laurentZDeriv_C_mul_T (c : ℂ) (k : ℤ) :
    laurentZDeriv (LaurentPolynomial.C c * LaurentPolynomial.T k) =
      LaurentPolynomial.C ((k : ℂ) * c) * LaurentPolynomial.T k := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, laurentZDeriv]
  simp [-LaurentPolynomial.single_eq_C_mul_T]

@[simp, grind =]
theorem laurentZDeriv_T (k : ℤ) :
    laurentZDeriv (LaurentPolynomial.T k) =
      LaurentPolynomial.C (k : ℂ) * LaurentPolynomial.T k := by
  simpa using laurentZDeriv_C_mul_T 1 k

@[simp, grind =]
theorem laurentZDeriv_C (c : ℂ) : laurentZDeriv (LaurentPolynomial.C c) = 0 := by
  simpa using laurentZDeriv_C_mul_T c 0

@[simp, grind =]
theorem laurentZDeriv_one : laurentZDeriv 1 = 0 := laurentZDeriv_C 1

@[simp, grind =]
theorem laurentZDeriv_neg (p : LaurentPolynomial ℂ) :
    laurentZDeriv (-p) = -laurentZDeriv p := by
  have h := laurentZDeriv_add p (-p)
  rw [add_neg_cancel, laurentZDeriv_zero] at h; linear_combination -h

@[simp, grind =]
theorem laurentZDeriv_sub (p q : LaurentPolynomial ℂ) :
    laurentZDeriv (p - q) = laurentZDeriv p - laurentZDeriv q := by
  rw [sub_eq_add_neg, laurentZDeriv_add, laurentZDeriv_neg, sub_eq_add_neg]

theorem laurentZDeriv_C_mul (c : ℂ) (p : LaurentPolynomial ℂ) :
    laurentZDeriv (LaurentPolynomial.C c * p) = LaurentPolynomial.C c * laurentZDeriv p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, laurentZDeriv_add, hp, hq, laurentZDeriv_add, mul_add]
  | C_mul_T k a =>
    rw [← mul_assoc, ← map_mul, laurentZDeriv_C_mul_T, laurentZDeriv_C_mul_T,
      show (k : ℂ) * (c * a) = c * ((k : ℂ) * a) by ring, map_mul, mul_assoc]

theorem laurentZDeriv_mul (p q : LaurentPolynomial ℂ) :
    laurentZDeriv (p * q) = laurentZDeriv p * q + p * laurentZDeriv q := by
  induction p using LaurentPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [add_mul, laurentZDeriv_add, hp₁, hp₂, laurentZDeriv_add]; ring
  | C_mul_T k a =>
    induction q using LaurentPolynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ => rw [mul_add, laurentZDeriv_add, hq₁, hq₂, laurentZDeriv_add]; ring
    | C_mul_T m b =>
      have hmul :
          (LaurentPolynomial.C a * LaurentPolynomial.T k) *
            (LaurentPolynomial.C b * LaurentPolynomial.T m) =
            LaurentPolynomial.C (a * b) * LaurentPolynomial.T (k + m) := by
        rw [map_mul, LaurentPolynomial.T_add]; ring
      rw [hmul, laurentZDeriv_C_mul_T, laurentZDeriv_C_mul_T, laurentZDeriv_C_mul_T]; push_cast
      rw [show ((k : ℂ) + (m : ℂ)) * (a * b) = ((k : ℂ) * a) * b + a * ((m : ℂ) * b) by ring]
      simp only [map_add, map_mul, LaurentPolynomial.T_add]; ring

theorem laurentZDeriv_invert (p : LaurentPolynomial ℂ) :
    laurentZDeriv p.invert = -(laurentZDeriv p).invert := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, laurentZDeriv_add, hp, hq, laurentZDeriv_add, map_add, neg_add]
  | C_mul_T k a =>
    simp only [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
      laurentZDeriv_C_mul_T, Int.cast_neg, neg_mul, map_neg]

@[simp, grind =]
theorem laurentZDeriv_laurentX : laurentZDeriv laurentX = laurentPhi := by
  dsimp only [laurentX, laurentPhi]
  rw [laurentZDeriv_add, laurentZDeriv_T, laurentZDeriv_T]; simp [sub_eq_add_neg]

@[simp, grind =]
theorem laurentZDeriv_laurentPhi : laurentZDeriv laurentPhi = laurentX := by
  dsimp only [laurentX, laurentPhi]
  rw [laurentZDeriv_sub, laurentZDeriv_T, laurentZDeriv_T]; simp

@[simp, grind =]
theorem toSymLaurent_zero : toSymLaurent 0 = 0 := map_zero _

theorem laurentZDeriv_toSymLaurent (F : ℂ[X]) :
    laurentZDeriv (toSymLaurent F) = laurentPhi * toSymLaurent F.derivative := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [toSymLaurent_add, laurentZDeriv_add, hp, hq, derivative_add, toSymLaurent_add, mul_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, toSymLaurent_mul, toSymLaurent_C, derivative_C_mul,
      laurentZDeriv_C_mul, toSymLaurent_mul, toSymLaurent_C, mul_left_comm]
    congr 1
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, toSymLaurent_mul, toSymLaurent_X, laurentZDeriv_mul, ih,
        laurentZDeriv_laurentX, derivative_mul, derivative_X, mul_one,
        toSymLaurent_add, toSymLaurent_mul, toSymLaurent_X]
      ring

theorem hasDerivAt_laurentEval (p : LaurentPolynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (laurentEval p) (laurentEval (laurentZDeriv p) z / z) z := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [laurentZDeriv_add, laurentEval_add, add_div]
    exact (hp.add hq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ laurentEval_add p q w)
  | C_mul_T k a =>
    rw [laurentZDeriv_C_mul_T, laurentEval_C_mul_T]
    have hpow : (k : ℂ) * a * z ^ k / z = a * ((k : ℂ) * z ^ (k - 1)) := by
      rw [mul_div_assoc, div_eq_mul_inv, ← zpow_sub_one₀ hz]; ring
    rw [hpow]
    exact ((hasDerivAt_zpow k z (Or.inl hz)).const_mul a).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ laurentEval_C_mul_T a k w)

theorem deriv_laurentEval (p : LaurentPolynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    deriv (laurentEval p) z = laurentEval (laurentZDeriv p) z / z :=
  (hasDerivAt_laurentEval p hz).deriv

theorem z_mul_deriv_laurentEval (p : LaurentPolynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    z * deriv (laurentEval p) z = laurentEval (laurentZDeriv p) z := by
  rw [deriv_laurentEval p hz, mul_div_cancel₀ _ hz]

theorem z_sq_mul_deriv_deriv_laurentEval (p : LaurentPolynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ^ 2 * deriv (deriv (laurentEval p)) z =
      laurentEval (laurentZDeriv (laurentZDeriv p) - laurentZDeriv p) z := by
  have hev : deriv (laurentEval p) =ᶠ[nhds z]
      fun w ↦ laurentEval (laurentZDeriv p) w * w⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
    rw [deriv_laurentEval p hw, div_eq_mul_inv]
  have hd : HasDerivAt (deriv (laurentEval p))
      ((laurentEval (laurentZDeriv (laurentZDeriv p)) z / z) * z⁻¹ +
        laurentEval (laurentZDeriv p) z * (-(z ^ 2)⁻¹)) z :=
    ((hasDerivAt_laurentEval (laurentZDeriv p) hz).mul (hasDerivAt_inv hz)).congr_of_eventuallyEq
      hev
  rw [hd.deriv, laurentEval_sub]
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  field_simp [hz, hz2]
  ring

end Papers.arxiv_2507_03862
