

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Laurent, Paul Underwood, "A Cubic
   Composite Test", arXiv:2505.02167v1, https://arxiv.org/abs/2505.02167v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.QuadCubicClosed
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Basic.Real.Basic
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Depressed Cubic Discriminants, Real Roots, and Reducibility Classification (`arXiv:2505.02167`)

Formalization of Section 3 and the cubic reducibility classification of Section 10 of
Pierre Laurent and Paul Underwood, *A Cubic Composite Test* (`arXiv:2505.02167`,
`main.tex`), under standard Lean axioms.

## Main declarations

- **Parametric family $a(k) = 7 + k(k - 1)$**:
  - `CubicCompositeTest.paramA`, `CubicCompositeTest.paramA_def`,
    `CubicCompositeTest.paramA_zero`, `CubicCompositeTest.paramA_one`,
    `CubicCompositeTest.paramA_one_sub`, `CubicCompositeTest.seven_le_paramA`,
    `CubicCompositeTest.paramA_pos`, `CubicCompositeTest.paramA_ne_zero`,
    `CubicCompositeTest.odd_paramA`, `CubicCompositeTest.paramA_ne_eight`.
- **Cubic discriminants and Kronecker/Jacobi symbols (Section 3)**:
  - `CubicCompositeTest.toPoly_depressedCubic`,
    `CubicCompositeTest.cubicPoly_depressedCubic`,
    `CubicCompositeTest.cubicDisc_depressedCubic`,
    `CubicCompositeTest.cubicDisc_depressedCubic_factor`,
    `CubicCompositeTest.discr_depressedCubic`,
    `CubicCompositeTest.discr_depressedCubic_factor`,
    `CubicCompositeTest.four_mul_paramA_sub_twentySeven`,
    `CubicCompositeTest.four_mul_paramA_cast_sub_twentySeven`,
    `CubicCompositeTest.discr_depressedCubic_paramA`,
    `CubicCompositeTest.cubicDisc_depressedCubic_paramA`,
    `CubicCompositeTest.isSquare_discr_depressedCubic_paramA`,
    `CubicCompositeTest.isSquare_cubicDisc_depressedCubic_paramA`,
    `CubicCompositeTest.discr_depressedCubic_paramA_pos`.
  - `CubicCompositeTest.kroneckerSym_discr_depressedCubic`,
    `CubicCompositeTest.kroneckerSym_discr_depressedCubic_of_gcd_eq_one`,
    `CubicCompositeTest.jacobiSym_discr_depressedCubic`,
    `CubicCompositeTest.jacobiSym_discr_depressedCubic_of_gcd_eq_one`,
    `CubicCompositeTest.kroneckerSym_discr_paramA_nonneg`,
    `CubicCompositeTest.jacobiSym_discr_paramA_nonneg`,
    `CubicCompositeTest.kroneckerSym_discr_paramA_eq_one`,
    `CubicCompositeTest.jacobiSym_discr_paramA_eq_one`.
- **Three distinct real roots and sharpness witnesses (Section 3)**:
  - `CubicCompositeTest.depressedCubic_eq_prod_three_real_roots`,
    `CubicCompositeTest.splits_depressedCubic_real`,
    `CubicCompositeTest.card_roots_toFinset_depressedCubic_real`,
    `CubicCompositeTest.three_real_roots_paramA`,
    `CubicCompositeTest.splits_depressedCubic_paramA_real`,
    `CubicCompositeTest.card_roots_toFinset_depressedCubic_paramA_real`,
    `CubicCompositeTest.card_roots_toFinset_depressedCubic_twentySeven_div_four`,
    `CubicCompositeTest.card_roots_toFinset_depressedCubic_one`.
- **Cubic reducibility classification (Section 10)**:
  - `CubicCompositeTest.depressedCubic_eight_factorization`,
    `CubicCompositeTest.discrim_quad_eight`,
    `CubicCompositeTest.quad_eight_discriminant`,
    `CubicCompositeTest.irreducible_quad_eight`,
    `CubicCompositeTest.irreducible_quad_eight_int`,
    `CubicCompositeTest.not_irreducible_depressedCubic_rat_iff_eq_zero_or_eight`,
    `CubicCompositeTest.not_irreducible_depressedCubic_rat_iff`,
    `CubicCompositeTest.irreducible_depressedCubic_rat_iff`,
    `CubicCompositeTest.irreducible_depressedCubic_int_iff`,
    `CubicCompositeTest.irreducible_depressedCubic_paramA_rat`,
    `CubicCompositeTest.irreducible_depressedCubic_paramA_int`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3 (lines 52–63): `paramA`, discriminant identities, Kronecker/Jacobi symbol
  factorizations and non-negativity, and three distinct real roots via `intermediate_value_Icc`
  (plus sharpness witnesses at $a = 27/4$ and $a = 1$).
- Section 10 (lines 207–212): `depressedCubic_eight_factorization`, `discrim_quad_eight`,
  `quad_eight_discriminant`, `irreducible_quad_eight`, `not_irreducible_depressedCubic_rat_iff`,
  and irreducibility of $X^3 - a(k) X - a(k)$ over $\mathbb{Q}$ and $\mathbb{Z}$ for all
  $k \in \mathbb{Z}$.

-/

@[expose] public section

namespace Papers.arxiv_2505_02167

open Polynomial

section ParamA

/-- The quadratic parameter $a(k) = 7 + k(k - 1)$ used in the cubic composite test. -/
def paramA (k : ℤ) : ℤ := 7 + k * (k - 1)

/-- Definitional unfolding of `CubicCompositeTest.paramA`. -/
lemma paramA_def (k : ℤ) : paramA k = 7 + k * (k - 1) := rfl

/-- Evaluation of `CubicCompositeTest.paramA` at $k = 0$. -/
@[simp, grind =]
lemma paramA_zero : paramA 0 = 7 := by rw [paramA_def]; norm_num

/-- Evaluation of `CubicCompositeTest.paramA` at $k = 1$. -/
@[simp, grind =]
lemma paramA_one : paramA 1 = 7 := by rw [paramA_def]; norm_num

/-- Reflection symmetry $a(1 - k) = a(k)$ of `CubicCompositeTest.paramA`. -/
@[simp, grind =]
lemma paramA_one_sub (k : ℤ) : paramA (1 - k) = paramA k := by
  rw [paramA_def, paramA_def]; ring

/-- Lower bound $7 \le a(k)$ for all $k \in \mathbb{Z}$. -/
theorem seven_le_paramA (k : ℤ) : 7 ≤ paramA k := by
  rw [paramA_def]
  rcases le_or_gt k 0 with hk | hk <;> nlinarith

/-- Positivity $0 < a(k)$ for all $k \in \mathbb{Z}$. -/
theorem paramA_pos (k : ℤ) : 0 < paramA k := by
  linarith [seven_le_paramA k]

/-- Nonvanishing $a(k) \neq 0$ for all $k \in \mathbb{Z}$. -/
theorem paramA_ne_zero (k : ℤ) : paramA k ≠ 0 :=
  (paramA_pos k).ne'

/-- Parity of $a(k)$: $7 + k(k - 1)$ is odd for every $k \in \mathbb{Z}$. -/
theorem odd_paramA (k : ℤ) : Odd (paramA k) := by
  rw [paramA_def]
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨3 + m * (2 * m - 1), by ring⟩
  · exact ⟨3 + (2 * m + 1) * m, by ring⟩

/-- For every $k \in \mathbb{Z}$, $a(k) \neq 8$ because $a(k)$ is odd. -/
theorem paramA_ne_eight (k : ℤ) : paramA k ≠ 8 := by
  intro h8
  have hodd := odd_paramA k
  rw [h8] at hodd
  exact absurd hodd (by decide)

end ParamA

section Discriminant

/-- Conversion from `Cubic.mk 1 0 (-a) (-a)` to the depressed cubic polynomial
$X^3 - C(a) X - C(a)$ over any ring $R$. -/
lemma toPoly_depressedCubic {R : Type*} [Ring R] (a : R) :
    (Cubic.mk 1 0 (-a) (-a)).toPoly = X ^ 3 - C a * X - C a := by
  simp [Cubic.toPoly, sub_eq_add_neg]

/-- Conversion from `Polynomial.cubicPoly 1 0 (-a) (-a)` to the depressed cubic polynomial
$X^3 - C(a) X - C(a)$ over any commutative ring $R$. -/
lemma cubicPoly_depressedCubic {R : Type*} [CommRing R] (a : R) :
    Polynomial.cubicPoly 1 0 (-a) (-a) = X ^ 3 - C a * X - C a := by
  rw [Polynomial.cubicPoly_eq_toPoly, toPoly_depressedCubic]

/-- The cubic discriminant of $X^3 - a X - a$ equals $4 a^3 - 27 a^2$ over any commutative ring
$R$. -/
theorem cubicDisc_depressedCubic {R : Type*} [CommRing R] (a : R) :
    Polynomial.cubicDisc 1 0 (-a) (-a) = 4 * a ^ 3 - 27 * a ^ 2 := by
  rw [Polynomial.cubicDisc_def]
  ring

/-- Factored form $a^2 (4a - 27)$ of `Polynomial.cubicDisc 1 0 (-a) (-a)` over any commutative
ring $R$. -/
theorem cubicDisc_depressedCubic_factor {R : Type*} [CommRing R] (a : R) :
    Polynomial.cubicDisc 1 0 (-a) (-a) = a ^ 2 * (4 * a - 27) := by
  rw [cubicDisc_depressedCubic]
  ring

/-- The `Cubic.discr` of `⟨1, 0, -a, -a⟩` equals $4 a^3 - 27 a^2$ over any commutative ring
$R$. -/
theorem discr_depressedCubic {R : Type*} [CommRing R] (a : R) :
    (Cubic.mk 1 0 (-a) (-a)).discr = 4 * a ^ 3 - 27 * a ^ 2 := by
  rw [← Polynomial.cubicDisc_eq_discr, cubicDisc_depressedCubic]

/-- Factored form $a^2 (4a - 27)$ of `(Cubic.mk 1 0 (-a) (-a)).discr` over any commutative ring
$R$. -/
theorem discr_depressedCubic_factor {R : Type*} [CommRing R] (a : R) :
    (Cubic.mk 1 0 (-a) (-a)).discr = a ^ 2 * (4 * a - 27) := by
  rw [discr_depressedCubic]
  ring

/-- Identity $4 a(k) - 27 = (2k - 1)^2$ over $\mathbb{Z}$. -/
theorem four_mul_paramA_sub_twentySeven (k : ℤ) : 4 * paramA k - 27 = (2 * k - 1) ^ 2 := by
  rw [paramA_def]
  ring

/-- Identity $4 a(k) - 27 = (2k - 1)^2$ cast into any commutative ring $R$. -/
theorem four_mul_paramA_cast_sub_twentySeven {R : Type*} [CommRing R] (k : ℤ) :
    4 * (paramA k : R) - 27 = (2 * (k : R) - 1) ^ 2 := by
  have h := congrArg (Int.cast : ℤ → R) (four_mul_paramA_sub_twentySeven k)
  push_cast at h
  exact h

/-- The discriminant of $X^3 - a(k) X - a(k)$ equals $(a(k) (2k - 1))^2$ for every
$k \in \mathbb{Z}$. -/
theorem discr_depressedCubic_paramA (k : ℤ) :
    (Cubic.mk 1 0 (-(paramA k)) (-(paramA k))).discr = (paramA k * (2 * k - 1)) ^ 2 := by
  rw [discr_depressedCubic_factor, four_mul_paramA_sub_twentySeven]
  ring

/-- The `Polynomial.cubicDisc` of $X^3 - a(k) X - a(k)$ equals $(a(k) (2k - 1))^2$ for every
$k \in \mathbb{Z}$. -/
theorem cubicDisc_depressedCubic_paramA (k : ℤ) :
    Polynomial.cubicDisc 1 0 (-(paramA k)) (-(paramA k)) = (paramA k * (2 * k - 1)) ^ 2 := by
  rw [Polynomial.cubicDisc_eq_discr, discr_depressedCubic_paramA]

/-- The discriminant of $X^3 - a(k) X - a(k)$ is a perfect square in $\mathbb{Z}$ for every
$k \in \mathbb{Z}$. -/
theorem isSquare_discr_depressedCubic_paramA (k : ℤ) :
    IsSquare (Cubic.mk 1 0 (-(paramA k)) (-(paramA k))).discr := by
  rw [discr_depressedCubic_paramA, sq]
  exact ⟨paramA k * (2 * k - 1), rfl⟩

/-- The `Polynomial.cubicDisc` of $X^3 - a(k) X - a(k)$ is a perfect square in $\mathbb{Z}$ for
every $k \in \mathbb{Z}$. -/
theorem isSquare_cubicDisc_depressedCubic_paramA (k : ℤ) :
    IsSquare (Polynomial.cubicDisc 1 0 (-(paramA k)) (-(paramA k))) := by
  rw [Polynomial.cubicDisc_eq_discr]
  exact isSquare_discr_depressedCubic_paramA k

/-- Strict positivity of the discriminant of $X^3 - a(k) X - a(k)$ for every $k \in \mathbb{Z}$. -/
theorem discr_depressedCubic_paramA_pos (k : ℤ) :
    0 < (Cubic.mk 1 0 (-(paramA k)) (-(paramA k))).discr := by
  rw [discr_depressedCubic_paramA]
  refine sq_pos_of_ne_zero (mul_ne_zero (paramA_ne_zero k) ?_)
  omega

private lemma discr_depressedCubic_paramA_eq (k : ℤ) :
    4 * paramA k ^ 3 - 27 * paramA k ^ 2 = (paramA k * (2 * k - 1)) ^ 2 := by
  rw [← discr_depressedCubic, discr_depressedCubic_paramA]

end Discriminant

section QuadraticSymbols

/-- Kronecker symbol factorization for the depressed cubic discriminant:
$\left(\frac{4a^3 - 27a^2}{m}\right) = \left(\frac{a}{m}\right)^2 \left(\frac{4a - 27}{m}\right)$
for every nonzero $a \in \mathbb{Z}$ and every $m \in \mathbb{Z}$. -/
theorem kroneckerSym_discr_depressedCubic {a : ℤ} (ha : a ≠ 0) (m : ℤ) :
    TauCeti.kroneckerSym (4 * a ^ 3 - 27 * a ^ 2) m =
      TauCeti.kroneckerSym a m ^ 2 * TauCeti.kroneckerSym (4 * a - 27) m := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have h4a : 4 * a - 27 ≠ 0 := by omega
  rw [show 4 * a ^ 3 - 27 * a ^ 2 = a ^ 2 * (4 * a - 27) by ring,
    TauCeti.kroneckerSym_mul_left ha2 h4a m, TauCeti.kroneckerSym_pow_left]

/-- When $a \neq 0$ and $\gcd(a, m) = 1$, the Kronecker symbol of $4a^3 - 27a^2$ over $m$ reduces
to that of $4a - 27$. -/
theorem kroneckerSym_discr_depressedCubic_of_gcd_eq_one {a : ℤ} (ha : a ≠ 0) {m : ℤ}
    (hm : Int.gcd a m = 1) :
    TauCeti.kroneckerSym (4 * a ^ 3 - 27 * a ^ 2) m = TauCeti.kroneckerSym (4 * a - 27) m := by
  rw [kroneckerSym_discr_depressedCubic ha m, ← TauCeti.kroneckerSym_pow_left,
    TauCeti.kroneckerSym_sq_one hm, one_mul]

/-- Jacobi symbol factorization for the depressed cubic discriminant:
$J(4a^3 - 27a^2 \mid n) = J(a \mid n)^2 J(4a - 27 \mid n)$ for all $a \in \mathbb{Z}$ and
$n \in \mathbb{N}$. -/
theorem jacobiSym_discr_depressedCubic (a : ℤ) (n : ℕ) :
    jacobiSym (4 * a ^ 3 - 27 * a ^ 2) n =
      jacobiSym a n ^ 2 * jacobiSym (4 * a - 27) n := by
  rw [show 4 * a ^ 3 - 27 * a ^ 2 = a ^ 2 * (4 * a - 27) by ring,
    jacobiSym.mul_left, jacobiSym.pow_left]

/-- When $\gcd(a, n) = 1$, the Jacobi symbol of $4a^3 - 27a^2$ over $n$ reduces to that of
$4a - 27$. -/
theorem jacobiSym_discr_depressedCubic_of_gcd_eq_one {a : ℤ} {n : ℕ} (hn : Int.gcd a n = 1) :
    jacobiSym (4 * a ^ 3 - 27 * a ^ 2) n = jacobiSym (4 * a - 27) n := by
  rw [jacobiSym_discr_depressedCubic, jacobiSym.sq_one hn, one_mul]

/-- The Kronecker symbol of the discriminant of $X^3 - a(k) X - a(k)$ is never negative, for all
$k, m \in \mathbb{Z}$. -/
theorem kroneckerSym_discr_paramA_nonneg (k m : ℤ) :
    0 ≤ TauCeti.kroneckerSym (4 * paramA k ^ 3 - 27 * paramA k ^ 2) m := by
  rw [discr_depressedCubic_paramA_eq, TauCeti.kroneckerSym_pow_left]
  exact sq_nonneg _

/-- The Jacobi symbol of the discriminant of $X^3 - a(k) X - a(k)$ is never negative, for all
$k \in \mathbb{Z}$ and $n \in \mathbb{N}$. -/
theorem jacobiSym_discr_paramA_nonneg (k : ℤ) (n : ℕ) :
    0 ≤ jacobiSym (4 * paramA k ^ 3 - 27 * paramA k ^ 2) n := by
  rw [discr_depressedCubic_paramA_eq, jacobiSym.pow_left]
  exact sq_nonneg _

/-- When $\gcd(a(k)(2k - 1), m) = 1$, the Kronecker symbol of $4 a(k)^3 - 27 a(k)^2$ over $m$
equals $1$. -/
theorem kroneckerSym_discr_paramA_eq_one {k m : ℤ} (hm : Int.gcd (paramA k * (2 * k - 1)) m = 1) :
    TauCeti.kroneckerSym (4 * paramA k ^ 3 - 27 * paramA k ^ 2) m = 1 := by
  rw [discr_depressedCubic_paramA_eq]
  exact TauCeti.kroneckerSym_sq_one hm

/-- When $\gcd(a(k)(2k - 1), n) = 1$, the Jacobi symbol of $4 a(k)^3 - 27 a(k)^2$ over $n$ equals
$1$. -/
theorem jacobiSym_discr_paramA_eq_one {k : ℤ} {n : ℕ}
    (hn : Int.gcd (paramA k * (2 * k - 1)) n = 1) :
    jacobiSym (4 * paramA k ^ 3 - 27 * paramA k ^ 2) n = 1 := by
  rw [discr_depressedCubic_paramA_eq]
  exact jacobiSym.sq_one' hn

end QuadraticSymbols

section RealRoots

private lemma eval_depressedCubic_neg_self_lt_zero {a : ℝ} (ha : 27 / 4 < a) :
    (X ^ 3 - C a * X - C a).eval (-a) < 0 := by
  simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C]
  have h1 : 0 < a := by linarith
  have h2 : 0 < a ^ 2 - a + 1 := by nlinarith
  nlinarith [mul_pos h1 h2]

private lemma eval_depressedCubic_neg_crit_pos {a : ℝ} (ha : 27 / 4 < a) :
    0 < (X ^ 3 - C a * X - C a).eval (-Real.sqrt (a / 3)) := by
  set s : ℝ := Real.sqrt (a / 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = a / 3 := Real.sq_sqrt (by linarith)
  have heval : (X ^ 3 - C a * X - C a).eval (-s) = 2 * s ^ 3 - a := by
    simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    linear_combination (-s) * (3 * hs_sq)
  rw [heval, sub_pos]
  have hsq_lt : a ^ 2 < (2 * s ^ 3) ^ 2 := by
    have h4 : 4 * (s ^ 2) ^ 3 = 4 * a ^ 3 / 27 := by rw [hs_sq]; ring
    have h4a : 0 < 4 * a - 27 := by linarith
    have hdiff : 0 < a ^ 2 * (4 * a - 27) / 27 := by positivity
    nlinarith [show (2 * s ^ 3) ^ 2 = 4 * (s ^ 2) ^ 3 by ring]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt

private lemma eval_depressedCubic_self_pos {a : ℝ} (ha : 27 / 4 < a) :
    0 < (X ^ 3 - C a * X - C a).eval a := by
  simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C]
  nlinarith

private lemma exists_three_real_roots_of_gt {a : ℝ} (ha : 27 / 4 < a) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      (X ^ 3 - C a * X - C a).IsRoot r₁ ∧
      (X ^ 3 - C a * X - C a).IsRoot r₂ ∧
      (X ^ 3 - C a * X - C a).IsRoot r₃ := by
  let P : ℝ[X] := X ^ 3 - C a * X - C a
  let s : ℝ := Real.sqrt (a / 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = a / 3 := Real.sq_sqrt (by linarith)
  have hs_lt_a : s < a := by
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    rw [hs_sq]
    nlinarith
  have hneg_a : P.eval (-a) < 0 := eval_depressedCubic_neg_self_lt_zero ha
  have hneg_s : 0 < P.eval (-s) := eval_depressedCubic_neg_crit_pos ha
  have hzero : P.eval 0 < 0 := by
    dsimp [P]
    simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    nlinarith
  have hpos_a : 0 < P.eval a := eval_depressedCubic_self_pos ha
  have hmem1 : (0 : ℝ) ∈ P.eval '' Set.Icc (-a) (-s) :=
    intermediate_value_Icc (by linarith) P.continuous.continuousOn ⟨hneg_a.le, hneg_s.le⟩
  obtain ⟨r₁, hr₁_mem, hr₁_eval⟩ := hmem1
  have hmem2 : (0 : ℝ) ∈ (-P).eval '' Set.Icc (-s) 0 :=
    intermediate_value_Icc (by linarith) (-P).continuous.continuousOn
      (by simpa [eval_neg] using And.intro hneg_s.le hzero.le)
  obtain ⟨r₂, hr₂_mem, hr₂_eval⟩ := hmem2
  have hr₂_eval' : P.eval r₂ = 0 := by simpa [eval_neg] using hr₂_eval
  have hmem3 : (0 : ℝ) ∈ P.eval '' Set.Icc 0 a :=
    intermediate_value_Icc (by linarith) P.continuous.continuousOn ⟨hzero.le, hpos_a.le⟩
  obtain ⟨r₃, hr₃_mem, hr₃_eval⟩ := hmem3
  have hr₁_lt : r₁ < -s := lt_of_le_of_ne hr₁_mem.2 fun h ↦ by
    rw [h] at hr₁_eval; linarith
  have hr₂_gt : -s < r₂ := lt_of_le_of_ne hr₂_mem.1 fun h ↦ by
    rw [← h] at hr₂_eval'; linarith
  have hr₂_lt : r₂ < 0 := lt_of_le_of_ne hr₂_mem.2 fun h ↦ by
    rw [h] at hr₂_eval'; linarith
  have hr₃_gt : 0 < r₃ := lt_of_le_of_ne hr₃_mem.1 fun h ↦ by
    rw [← h] at hr₃_eval; linarith
  exact ⟨r₁, r₂, r₃, hr₁_lt.trans hr₂_gt, hr₂_lt.trans hr₃_gt, hr₁_eval, hr₂_eval', hr₃_eval⟩

private lemma depressedCubic_monic {R : Type*} [Ring R] (a : R) :
    (X ^ 3 - C a * X - C a).Monic := by
  rw [← toPoly_depressedCubic]
  exact Cubic.monic_of_a_eq_one'

private lemma depressedCubic_natDegree {R : Type*} [Ring R] [Nontrivial R] (a : R) :
    (X ^ 3 - C a * X - C a).natDegree = 3 := by
  rw [← toPoly_depressedCubic]
  exact Cubic.natDegree_of_a_ne_zero' one_ne_zero

private lemma depressedCubic_roots_eq_of_three_lt {a : ℝ} {r₁ r₂ r₃ : ℝ}
    (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (hr₁ : (X ^ 3 - C a * X - C a).IsRoot r₁)
    (hr₂ : (X ^ 3 - C a * X - C a).IsRoot r₂)
    (hr₃ : (X ^ 3 - C a * X - C a).IsRoot r₃) :
    (X ^ 3 - C a * X - C a).roots = {r₁, r₂, r₃} := by
  let P : ℝ[X] := X ^ 3 - C a * X - C a
  have hP0 : P ≠ 0 := (depressedCubic_monic a).ne_zero
  have hnd : ({r₁, r₂, r₃} : Multiset ℝ).Nodup := by
    change (r₁ ::ₘ r₂ ::ₘ {r₃}).Nodup
    rw [Multiset.nodup_cons, Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton,
      Multiset.mem_singleton]
    refine ⟨?_, ⟨h₂₃.ne, Multiset.nodup_singleton r₃⟩⟩
    rintro (rfl | rfl)
    · exact h₁₂.ne rfl
    · exact (h₁₂.trans h₂₃).ne rfl
  have hsub : ({r₁, r₂, r₃} : Multiset ℝ) ⊆ P.roots := by
    intro x hx
    change x ∈ (r₁ ::ₘ r₂ ::ₘ {r₃}) at hx
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (mem_roots hP0).mpr hr₁
    · exact (mem_roots hP0).mpr hr₂
    · exact (mem_roots hP0).mpr hr₃
  have hle : ({r₁, r₂, r₃} : Multiset ℝ) ≤ P.roots :=
    (Multiset.le_iff_subset hnd).mpr hsub
  have hcard : P.roots.card ≤ ({r₁, r₂, r₃} : Multiset ℝ).card := by
    change P.roots.card ≤ (r₁ ::ₘ r₂ ::ₘ {r₃}).card
    simpa only [Multiset.card_cons, Multiset.card_singleton] using
      (card_roots' P).trans_eq (depressedCubic_natDegree a)
  exact (Multiset.eq_of_le_of_card_le hle hcard).symm

/-- For every real $a > 27/4$, the depressed cubic $X^3 - a X - a$ factors over $\mathbb{R}$
into three linear factors with strictly increasing real roots $r_1 < r_2 < r_3$. -/
theorem depressedCubic_eq_prod_three_real_roots {a : ℝ} (ha : 27 / 4 < a) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      X ^ 3 - C a * X - C a = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  obtain ⟨r₁, r₂, r₃, h₁₂, h₂₃, hr₁, hr₂, hr₃⟩ := exists_three_real_roots_of_gt ha
  have hroots := depressedCubic_roots_eq_of_three_lt h₁₂ h₂₃ hr₁ hr₂ hr₃
  have hsplits : (X ^ 3 - C a * X - C a).Splits := by
    rw [splits_iff_card_roots, hroots, depressedCubic_natDegree]
    rfl
  refine ⟨r₁, r₂, r₃, h₁₂, h₂₃, ?_⟩
  conv_lhs => rw [hsplits.eq_prod_roots_of_monic (depressedCubic_monic a), hroots]
  change ((X - C r₁) ::ₘ (X - C r₂) ::ₘ {X - C r₃}).prod = _
  rw [Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_singleton, mul_assoc]

/-- For every real $a > 27/4$, $X^3 - a X - a$ splits over $\mathbb{R}$. -/
theorem splits_depressedCubic_real {a : ℝ} (ha : 27 / 4 < a) :
    (X ^ 3 - C a * X - C a : ℝ[X]).Splits := by
  obtain ⟨r₁, r₂, r₃, -, -, hfac⟩ := depressedCubic_eq_prod_three_real_roots ha
  rw [hfac]
  exact ((Splits.X_sub_C r₁).mul (Splits.X_sub_C r₂)).mul (Splits.X_sub_C r₃)

/-- For every real $a > 27/4$, $X^3 - a X - a$ has exactly $3$ distinct real roots. -/
theorem card_roots_toFinset_depressedCubic_real {a : ℝ} (ha : 27 / 4 < a) :
    (X ^ 3 - C a * X - C a : ℝ[X]).roots.toFinset.card = 3 := by
  obtain ⟨r₁, r₂, r₃, h₁₂, h₂₃, hfac⟩ := depressedCubic_eq_prod_three_real_roots ha
  have hne0 : (X - C r₁) * (X - C r₂) * (X - C r₃) ≠ 0 := by
    rw [← hfac]
    exact (depressedCubic_monic a).ne_zero
  rw [hfac, roots_mul hne0, roots_mul (mul_ne_zero (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂)),
    roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
  have hset : ({r₁} + {r₂} + {r₃} : Multiset ℝ).toFinset = {r₁, r₂, r₃} := by
    ext x
    simp
  rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h₂₃.ne]
  · simp [h₁₂.ne, (h₁₂.trans h₂₃).ne]

/-- For every $k \in \mathbb{Z}$, $X^3 - a(k) X - a(k)$ has three distinct real roots
$r_1 < r_2 < r_3$. -/
theorem three_real_roots_paramA (k : ℤ) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      X ^ 3 - C (paramA k : ℝ) * X - C (paramA k : ℝ) =
        (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  have hk : (27 / 4 : ℝ) < (paramA k : ℝ) := by
    have h7 : (7 : ℝ) ≤ (paramA k : ℝ) := by exact_mod_cast seven_le_paramA k
    linarith
  exact depressedCubic_eq_prod_three_real_roots hk

/-- For every $k \in \mathbb{Z}$, $X^3 - a(k) X - a(k)$ splits over $\mathbb{R}$. -/
theorem splits_depressedCubic_paramA_real (k : ℤ) :
    (X ^ 3 - C (paramA k : ℝ) * X - C (paramA k : ℝ)).Splits := by
  have hk : (27 / 4 : ℝ) < (paramA k : ℝ) := by
    have h7 : (7 : ℝ) ≤ (paramA k : ℝ) := by exact_mod_cast seven_le_paramA k
    linarith
  exact splits_depressedCubic_real hk

/-- For every $k \in \mathbb{Z}$, $X^3 - a(k) X - a(k)$ has $3$ distinct real roots. -/
theorem card_roots_toFinset_depressedCubic_paramA_real (k : ℤ) :
    (X ^ 3 - C (paramA k : ℝ) * X - C (paramA k : ℝ)).roots.toFinset.card = 3 := by
  have hk : (27 / 4 : ℝ) < (paramA k : ℝ) := by
    have h7 : (7 : ℝ) ≤ (paramA k : ℝ) := by exact_mod_cast seven_le_paramA k
    linarith
  exact card_roots_toFinset_depressedCubic_real hk

/-- Sharpness witness at $a = 27/4$: $X^3 - \frac{27}{4} X - \frac{27}{4}$ has exactly $2$
distinct real roots ($3$ and the double root $-3/2$). -/
theorem card_roots_toFinset_depressedCubic_twentySeven_div_four :
    (X ^ 3 - C (27 / 4 : ℝ) * X - C (27 / 4)).roots.toFinset.card = 2 := by
  have hfac :
      (X ^ 3 - C (27 / 4 : ℝ) * X - C (27 / 4)) =
        (X - C (3 : ℝ)) * (X - C (-3 / 2 : ℝ)) * (X - C (-3 / 2 : ℝ)) := by
    rw [Cubic.prod_X_sub_C_eq,
      show -(3 + -3 / 2 + -3 / 2 : ℝ) = 0 by norm_num,
      show (3 : ℝ) * (-3 / 2) + 3 * (-3 / 2) + (-3 / 2) * (-3 / 2) = -(27 / 4) by norm_num,
      show -((3 : ℝ) * (-3 / 2) * (-3 / 2)) = -(27 / 4) by norm_num,
      toPoly_depressedCubic]
  have hne0 : (X - C (3 : ℝ)) * (X - C (-3 / 2 : ℝ)) * (X - C (-3 / 2 : ℝ)) ≠ 0 := by
    rw [← hfac]
    exact (depressedCubic_monic (27 / 4 : ℝ)).ne_zero
  rw [hfac, roots_mul hne0,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero (3 : ℝ)) (X_sub_C_ne_zero (-3 / 2 : ℝ))),
    roots_X_sub_C, roots_X_sub_C]
  have hset : ({(3 : ℝ)} + {-3 / 2} + {-3 / 2} : Multiset ℝ).toFinset = {3, -3 / 2} := by
    ext x
    simp
  rw [hset, Finset.card_pair (by norm_num)]

/-- Sharpness witness at $a = 1$: $X^3 - X - 1$ has exactly $1$ real root. -/
theorem card_roots_toFinset_depressedCubic_one :
    (X ^ 3 - X - 1 : ℝ[X]).roots.toFinset.card = 1 := by
  let P : ℝ[X] := X ^ 3 - X - 1
  have hP_eq : P = X ^ 3 - C (1 : ℝ) * X - C 1 := by simp [P]
  have hP0 : P ≠ 0 := by
    rw [hP_eq]
    exact (depressedCubic_monic (1 : ℝ)).ne_zero
  have hlo : P.eval (5 / 4) < 0 := by
    dsimp [P]
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    norm_num
  have hhi : 0 < P.eval (4 / 3) := by
    dsimp [P]
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    norm_num
  obtain ⟨r, hr_mem, hr_eval⟩ :=
    intermediate_value_Icc (by norm_num : (5 / 4 : ℝ) ≤ 4 / 3)
      P.continuous.continuousOn ⟨hlo.le, hhi.le⟩
  have hr_cubic : r ^ 3 - r - 1 = 0 := by
    simpa [P] using hr_eval
  have hquad_pos : ∀ x : ℝ, 0 < x ^ 2 + r * x + (r ^ 2 - 1) := by
    intro x
    have hr_sq : 11 / 16 ≤ 3 * r ^ 2 - 4 := by
      have h54 : (5 / 4 : ℝ) ≤ r := hr_mem.1
      nlinarith
    have hid : 4 * (x ^ 2 + r * x + (r ^ 2 - 1)) = (2 * x + r) ^ 2 + (3 * r ^ 2 - 4) := by ring
    nlinarith [sq_nonneg (2 * x + r)]
  have hset : P.roots.toFinset = {r} := by
    ext x
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, Finset.mem_singleton]
    constructor
    · intro hx
      have hx_cubic : x ^ 3 - x - 1 = 0 := by simpa [P] using hx
      have hprod : (x - r) * (x ^ 2 + r * x + (r ^ 2 - 1)) = 0 := by
        linear_combination hx_cubic - hr_cubic
      rcases mul_eq_zero.mp hprod with hlin | hquad
      · exact sub_eq_zero.mp hlin
      · exact absurd hquad (hquad_pos x).ne'
    · rintro rfl
      exact hr_eval
  rw [hset, Finset.card_singleton]

end RealRoots

section ReducibilityClassification

/-- Explicit factorization of $X^3 - 8X - 8 = (X + 2)(X^2 - 2X - 4)$ over any commutative ring
$R$. -/
theorem depressedCubic_eight_factorization {R : Type*} [CommRing R] :
    (X ^ 3 - 8 * X - 8 : R[X]) = (X + 2) * (X ^ 2 - 2 * X - 4) := by
  ring

/-- The quadratic discriminant of $X^2 - 2X - 4$ equals $20$. -/
theorem discrim_quad_eight : discrim (1 : ℤ) (-2) (-4) = 20 := by
  rw [discrim]
  norm_num

/-- Explicit arithmetic evaluation $(-2)^2 - 4 \cdot 1 \cdot (-4) = 20$ of the discriminant of
$X^2 - 2X - 4$. -/
theorem quad_eight_discriminant : (-2 : ℤ) ^ 2 - 4 * 1 * (-4) = 20 := by
  rw [← discrim_quad_eight]
  rfl

private lemma quad_eight_monic {R : Type*} [Ring R] : (X ^ 2 - 2 * X - 4 : R[X]).Monic := by
  have h : (X ^ 2 - 2 * X - 4 : R[X]) = (Cubic.mk 0 1 (-2) (-4)).toPoly := by
    simp [Cubic.toPoly, sub_eq_add_neg, map_ofNat]
  rw [h]
  exact Cubic.monic_of_b_eq_one rfl rfl

private lemma quad_eight_natDegree {R : Type*} [Ring R] [Nontrivial R] :
    (X ^ 2 - 2 * X - 4 : R[X]).natDegree = 2 := by
  have h : (X ^ 2 - 2 * X - 4 : R[X]) = (Cubic.mk 0 1 (-2) (-4)).toPoly := by
    simp [Cubic.toPoly, sub_eq_add_neg, map_ofNat]
  rw [h]
  exact Cubic.natDegree_of_b_ne_zero rfl one_ne_zero

/-- The quadratic factor $X^2 - 2X - 4$ is irreducible over $\mathbb{Q}$. -/
theorem irreducible_quad_eight : Irreducible (X ^ 2 - 2 * X - 4 : ℚ[X]) := by
  have hdeg : (X ^ 2 - 2 * X - 4 : ℚ[X]).natDegree = 2 := quad_eight_natDegree
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have hp0 : (X ^ 2 - 2 * X - 4 : ℚ[X]) ≠ 0 := (quad_eight_monic (R := ℚ)).ne_zero
  rw [mem_roots hp0, IsRoot.def] at hr
  have hp_map : (X ^ 2 - 2 * X - 4 : ℤ[X]).map (algebraMap ℤ ℚ) =
      (X ^ 2 - 2 * X - 4 : ℚ[X]) := by
    simp
  have haeval : aeval r (X ^ 2 - 2 * X - 4 : ℤ[X]) = 0 := by
    rwa [← eval_map_algebraMap, hp_map]
  obtain ⟨m, rfl⟩ := isInteger_of_is_root_of_monic (quad_eight_monic (R := ℤ)) haeval
  have hmz : m ^ 2 - 2 * m - 4 = 0 := by
    have hq : ((m : ℤ) : ℚ) ^ 2 - 2 * (m : ℚ) - 4 = 0 := by
      simpa [eval_sub, eval_pow, eval_mul, eval_X, eval_ofNat] using hr
    exact_mod_cast hq
  have hsq : (m - 1) ^ 2 = 5 := by linarith
  have hbd : -3 < m - 1 ∧ m - 1 < 3 := ⟨by nlinarith, by nlinarith⟩
  rcases (by omega : m - 1 = -2 ∨ m - 1 = -1 ∨ m - 1 = 0 ∨ m - 1 = 1 ∨ m - 1 = 2) with
    hm | hm | hm | hm | hm <;> rw [hm] at hsq <;> norm_num at hsq

/-- The quadratic factor $X^2 - 2X - 4$ is irreducible over $\mathbb{Z}$. -/
theorem irreducible_quad_eight_int : Irreducible (X ^ 2 - 2 * X - 4 : ℤ[X]) := by
  rw [(quad_eight_monic (R := ℤ)).irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  simpa using irreducible_quad_eight

private lemma rat_root_depressedCubic_forces_zero_or_eight {a : ℤ} {r : ℚ}
    (hr : (X ^ 3 - C (a : ℚ) * X - C (a : ℚ)).IsRoot r) : a = 0 ∨ a = 8 := by
  have hp_map : (X ^ 3 - C a * X - C a : ℤ[X]).map (algebraMap ℤ ℚ) =
      (X ^ 3 - C (a : ℚ) * X - C (a : ℚ)) := by
    simp
  have haeval : aeval r (X ^ 3 - C a * X - C a : ℤ[X]) = 0 := by
    rw [← eval_map_algebraMap, hp_map]
    exact hr
  obtain ⟨m, rfl⟩ := isInteger_of_is_root_of_monic (depressedCubic_monic a) haeval
  have hmz : m ^ 3 = a * (m + 1) := by
    have hq : ((m : ℤ) : ℚ) ^ 3 - (a : ℚ) * (m : ℚ) - (a : ℚ) = 0 := by
      simpa [IsRoot.def] using hr
    have hz : m ^ 3 - a * m - a = 0 := by exact_mod_cast hq
    linarith
  set d : ℤ := m + 1
  have hm_eq : m = d - 1 := by omega
  have hd_eq : (d - 1) ^ 3 = a * d := by rwa [← hm_eq]
  have hd_dvd : d ∣ (d - 1) ^ 3 := ⟨a, by rw [hd_eq, mul_comm]⟩
  have h1_eq : (1 : ℤ) = d * (d ^ 2 - 3 * d + 3) - (d - 1) ^ 3 := by ring
  have hd_dvd_one : d ∣ 1 := by
    rw [h1_eq]
    exact dvd_sub (dvd_mul_right d _) hd_dvd
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd_dvd_one) with hd1 | hdneg1
  · left
    have h0 : (0 : ℤ) = a := by
      have h' := hd_eq
      rw [hd1] at h'
      linarith
    exact h0.symm
  · right
    have h' := hd_eq
    rw [hdneg1] at h'
    linarith

/-- Among all integer parameters $a \in \mathbb{Z}$, $X^3 - a X - a$ is reducible over $\mathbb{Q}$
if and only if $a = 0$ or $a = 8$. -/
theorem not_irreducible_depressedCubic_rat_iff_eq_zero_or_eight (a : ℤ) :
    ¬ Irreducible (X ^ 3 - C (a : ℚ) * X - C (a : ℚ)) ↔ a = 0 ∨ a = 8 := by
  have hdeg : (X ^ 3 - C (a : ℚ) * X - C (a : ℚ)).natDegree = 3 := depressedCubic_natDegree _
  have hp0 : (X ^ 3 - C (a : ℚ) * X - C (a : ℚ)) ≠ 0 := (depressedCubic_monic _).ne_zero
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  push Not
  constructor
  · rintro ⟨r, hr⟩
    rw [mem_roots hp0] at hr
    exact rat_root_depressedCubic_forces_zero_or_eight hr
  · rintro (rfl | rfl)
    · refine ⟨0, (mem_roots hp0).mpr ?_⟩
      simp
    · refine ⟨-2, (mem_roots hp0).mpr ?_⟩
      simp [IsRoot.def]
      norm_num

/-- Among nonzero integer parameters $a \in \mathbb{Z}$, $X^3 - a X - a$ is reducible over
$\mathbb{Q}$ if and only if $a = 8$. -/
theorem not_irreducible_depressedCubic_rat_iff {a : ℤ} (ha : a ≠ 0) :
    ¬ Irreducible (X ^ 3 - C (a : ℚ) * X - C (a : ℚ)) ↔ a = 8 := by
  rw [not_irreducible_depressedCubic_rat_iff_eq_zero_or_eight]
  exact ⟨fun h ↦ h.resolve_left ha, Or.inr⟩

/-- Among nonzero integer parameters $a \in \mathbb{Z}$, $X^3 - a X - a$ is irreducible over
$\mathbb{Q}$ if and only if $a \neq 8$. -/
theorem irreducible_depressedCubic_rat_iff {a : ℤ} (ha : a ≠ 0) :
    Irreducible (X ^ 3 - C (a : ℚ) * X - C (a : ℚ)) ↔ a ≠ 8 := by
  simpa using (not_irreducible_depressedCubic_rat_iff ha).not

/-- Among nonzero integer parameters $a \in \mathbb{Z}$, $X^3 - a X - a$ is irreducible over
$\mathbb{Z}$ if and only if $a \neq 8$. -/
theorem irreducible_depressedCubic_int_iff {a : ℤ} (ha : a ≠ 0) :
    Irreducible (X ^ 3 - C a * X - C a : ℤ[X]) ↔ a ≠ 8 := by
  rw [(depressedCubic_monic a).irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  have hmap : (X ^ 3 - C a * X - C a : ℤ[X]).map (algebraMap ℤ ℚ) =
      X ^ 3 - C (a : ℚ) * X - C (a : ℚ) := by
    simp
  rw [hmap]
  exact irreducible_depressedCubic_rat_iff ha

/-- For every $k \in \mathbb{Z}$, $X^3 - a(k) X - a(k)$ is irreducible over $\mathbb{Q}$. -/
theorem irreducible_depressedCubic_paramA_rat (k : ℤ) :
    Irreducible (X ^ 3 - C (paramA k : ℚ) * X - C (paramA k : ℚ)) :=
  (irreducible_depressedCubic_rat_iff (paramA_ne_zero k)).mpr (paramA_ne_eight k)

/-- For every $k \in \mathbb{Z}$, $X^3 - a(k) X - a(k)$ is irreducible over $\mathbb{Z}$. -/
theorem irreducible_depressedCubic_paramA_int (k : ℤ) :
    Irreducible (X ^ 3 - C (paramA k) * X - C (paramA k) : ℤ[X]) :=
  (irreducible_depressedCubic_int_iff (paramA_ne_zero k)).mpr (paramA_ne_eight k)

end ReducibilityClassification

end Papers.arxiv_2505_02167
