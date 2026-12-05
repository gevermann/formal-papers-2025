module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Spivey's type
   recurrence relation for Lah-Bell polynomials", arXiv:2503.10124,
   https://arxiv.org/abs/2503.10124v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Spivey-Type Recurrence for the $\lambda$-Analogue of $r$-Lah-Bell Polynomials

Formalization under standard Lean axioms of Section 3 of Taekyun Kim and Dae San Kim,
*Spivey's type recurrence relation for Lah-Bell polynomials* (`arXiv:2503.10124v1`), covering
degenerate rising factorials $\langle x \rangle_{n, \lambda}$, degenerate binomial coefficients
$\binom{x}{n}_\lambda$, the $\lambda$-analogue of $r$-Lah numbers $L_\lambda^r(n, k)$, their
closed formulas and formal/real exponential generating functions, the $\lambda$-analogue of
$r$-Lah-Bell polynomials $\mathrm{LB}_{n, \lambda}^{(r)}(x)$ and numbers
$\mathrm{LB}_{n, \lambda}^{(r)}$, their Dobinski-like series formula, and Spivey's type recurrence
with bivariate formal power-series identities.

## Main declarations

- `Papers.arxiv_2503_10124.degenerateAscFactorial`,
  `Papers.arxiv_2503_10124.degenerateAscPochhammer`,
  `Papers.arxiv_2503_10124.degenerateBinom`,
  `Papers.arxiv_2503_10124.degenerateBinomInt`: degenerate rising factorials, rising Pochhammer
  polynomials, and degenerate binomial coefficients on $\mathbb{N}$ and $\mathbb{Z}$.
- `Papers.arxiv_2503_10124.degRLahNumber`,
  `Papers.arxiv_2503_10124.degenerateAscPochhammer_comp_X_add_eq_sum_degRLahNumber`,
  `Papers.arxiv_2503_10124.degenerateAscFactorial_add_natCast_eq_sum_degRLahNumber`,
  `Papers.arxiv_2503_10124.eq_degRLahNumber_of_sum_degenerateDescPochhammer`: recursive
  definition of $L_\lambda^r(n, k)$, falling-Pochhammer basis expansion, and uniqueness.
- `Papers.arxiv_2503_10124.degRLahNumber_eq_choose_mul_degenerateAscFactorial`,
  `Papers.arxiv_2503_10124.degRLahNumber_eq_div_factorial_mul_degenerateBinom`,
  `Papers.arxiv_2503_10124.degRLahNumber_eq_div_factorial_mul_degenerateBinomInt`: closed
  formulas via degenerate rising factorials and degenerate binomial coefficients.
- `Papers.arxiv_2503_10124.degRLahNumber_egf_formal`,
  `Papers.arxiv_2503_10124.hasSum_degRLahNumber_shifted_div_factorial`,
  `Papers.arxiv_2503_10124.degRLahNumber_shifted_egf_tsum`,
  `Papers.arxiv_2503_10124.hasSum_degRLahNumber_div_factorial`,
  `Papers.arxiv_2503_10124.degRLahNumber_egf_tsum`: formal and convergent real exponential
  generating functions of $L_\lambda^r(n, k)$.
- `Papers.arxiv_2503_10124.degRLahBellPoly`,
  `Papers.arxiv_2503_10124.degRLahBellNumber`,
  `Papers.arxiv_2503_10124.degRLahBellPolynomial`,
  `Papers.arxiv_2503_10124.degRLahBellPoly_egf_formal`,
  `Papers.arxiv_2503_10124.hasSum_degRLahBellPoly_div_factorial`,
  `Papers.arxiv_2503_10124.degRLahBellPoly_egf_tsum`,
  `Papers.arxiv_2503_10124.hasSum_degRLahBellPoly_dobinski`,
  `Papers.arxiv_2503_10124.degRLahBellPoly_eq_exp_neg_mul_tsum`: $\lambda$-analogue of
  $r$-Lah-Bell polynomials and numbers, formal and real EGFs, and Dobinski-like series formula.
- `Papers.arxiv_2503_10124.degRLahBellPolynomial_succ`,
  `Papers.arxiv_2503_10124.degRLahBellPolynomial_add`,
  `Papers.arxiv_2503_10124.degRLahBellPoly_add`,
  `Papers.arxiv_2503_10124.degRLahBellNumber_add`,
  `Papers.arxiv_2503_10124.degRLahBellBivariateSeries_eq_taylor_shift`,
  `Papers.arxiv_2503_10124.degRLahBellBivariateSeries_eq_mul_rescale`,
  `Papers.arxiv_2503_10124.degRLahBellBivariateSeries_eq_mul_subst`: polynomial differential
  recurrence, Spivey's type recurrence, and bivariate formal power-series identities.

## Source correspondence

Source file: `main.tex` (Section 3, lines 345--440):

- Equations `(42)`--`(44)`: `degenerateDescFactorial` and `Real.degenerateExp` (`PaperLib`),
  `degenerateAscFactorial`, `degenerateAscPochhammer`, `degRLahNumber`,
  `degenerateAscPochhammer_comp_X_add_eq_sum_degRLahNumber`,
  `degenerateAscFactorial_add_natCast_eq_sum_degRLahNumber`,
  `eq_degRLahNumber_of_sum_degenerateDescPochhammer`.
- Equations `(45)`--`(48)` and Theorems 3.1--3.2:
  `hasSum_degenerateAscFactorial_add_natCast_egf`, `one_div_one_sub_rpow_add_natCast`,
  `degExp_neg_add_natCast_eq_mul_subst`, `degRLahNumber_egf_formal`,
  `degRLahNumber_egf_formal_real`, `hasSum_degRLahNumber_shifted_div_factorial`,
  `degRLahNumber_shifted_egf_tsum`, `hasSum_degRLahNumber_div_factorial`,
  `degRLahNumber_egf_tsum`, `degenerateBinom`, `degenerateBinomInt`,
  `degRLahNumber_eq_choose_mul_degenerateAscFactorial`,
  `degenerateDescFactorial_eq_degenerateAscFactorial_of_le`,
  `degRLahNumber_eq_smul_degenerateBinom`, `degRLahNumber_eq_smul_degenerateBinomInt`,
  `degRLahNumber_eq_div_factorial_mul_degenerateBinom`,
  `degRLahNumber_eq_div_factorial_mul_degenerateBinomInt`.
- Equations `(49)`--`(53)` and Theorems 3.3--3.4: `degRLahBellPoly`, `degRLahBellNumber`,
  `degRLahBellPolynomial`, `degRLahBellPoly_egf_formal`, `degRLahBellPoly_egf_formal_real`,
  `hasSum_degRLahBellPoly_div_factorial`, `degRLahBellPoly_egf_tsum`,
  `hasSum_degRLahBellPoly_dobinski`, `degRLahBellPoly_eq_exp_neg_mul_tsum`,
  `degRLahBellPolynomial_succ`, `degRLahBellPolynomial_add`, `degRLahBellPoly_add`,
  `degRLahBellPoly_add_ascPochhammer`, `degRLahBellNumber_add`,
  `degRLahBellBivariateSeries_eq_taylor_shift`, `degRLahBellBivariateSeries_eq_mul_rescale`,
  `degRLahBellBivariateSeries_eq_mul_subst`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Polynomial
open scoped Topology PowerSeries

namespace Papers.arxiv_2503_10124

section DegenerateRisingAndBinom

/-- The degenerate rising factorial
$\langle x \rangle_{n, \lambda} = \prod_{k=0}^{n-1} (x + k\lambda)$ in a commutative ring $A$. -/
def degenerateAscFactorial {A : Type*} [CommRing A] (lam x : A) (n : ℕ) : A :=
  ∏ k ∈ Finset.range n, (x + (k : A) * lam)
/-- Unfolding identity for `degenerateAscFactorial`. -/
theorem degenerateAscFactorial_def {A : Type*} [CommRing A] (lam x : A) (n : ℕ) :
    degenerateAscFactorial lam x n = ∏ k ∈ Finset.range n, (x + (k : A) * lam) := rfl
@[simp, grind =] theorem degenerateAscFactorial_zero {A : Type*} [CommRing A] (lam x : A) :
    degenerateAscFactorial lam x 0 = 1 := by simp [degenerateAscFactorial_def]
/-- Successor recurrence
$\langle x \rangle_{n + 1, \lambda} = \langle x \rangle_{n, \lambda} (x + n\lambda)$. -/
theorem degenerateAscFactorial_succ {A : Type*} [CommRing A] (lam x : A) (n : ℕ) :
    degenerateAscFactorial lam x (n + 1) =
      degenerateAscFactorial lam x n * (x + (n : A) * lam) := by
  simp [degenerateAscFactorial_def, Finset.prod_range_succ]
@[simp, grind =] theorem degenerateAscFactorial_one {A : Type*} [CommRing A] (lam x : A) :
    degenerateAscFactorial lam x 1 = x := by simp [degenerateAscFactorial_succ]
private lemma degenerateAscFactorial_succ_left {A : Type*} [CommRing A] (lam x : A) (n : ℕ) :
    degenerateAscFactorial lam x (n + 1) = x * degenerateAscFactorial lam (x + lam) n := by
  rw [degenerateAscFactorial_def, Finset.prod_range_succ', Nat.cast_zero, zero_mul, add_zero,
    mul_comm, degenerateAscFactorial_def]
  exact congrArg (x * ·) (Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring)
/-- The degenerate rising Pochhammer polynomial
$\langle X \rangle_{n, \lambda} = \prod_{k=0}^{n-1} (X + k\lambda) \in A[X]$. -/
noncomputable def degenerateAscPochhammer (A : Type*) [CommRing A] (lam : A) (n : ℕ) : A[X] :=
  ∏ k ∈ Finset.range n, (Polynomial.X + Polynomial.C ((k : A) * lam))
/-- Unfolding identity for `degenerateAscPochhammer`. -/
theorem degenerateAscPochhammer_def (A : Type*) [CommRing A] (lam : A) (n : ℕ) :
    degenerateAscPochhammer A lam n =
      ∏ k ∈ Finset.range n, (Polynomial.X + Polynomial.C ((k : A) * lam)) := rfl
@[simp, grind =] theorem degenerateAscPochhammer_zero {A : Type*} [CommRing A] (lam : A) :
    degenerateAscPochhammer A lam 0 = 1 := by simp [degenerateAscPochhammer_def]
/-- Successor recurrence
$\langle X \rangle_{n + 1, \lambda} = \langle X \rangle_{n, \lambda} (X + n\lambda)$ in $A[X]$. -/
theorem degenerateAscPochhammer_succ {A : Type*} [CommRing A] (lam : A) (n : ℕ) :
    degenerateAscPochhammer A lam (n + 1) =
      degenerateAscPochhammer A lam n * (Polynomial.X + Polynomial.C ((n : A) * lam)) := by
  simp [degenerateAscPochhammer_def, Finset.prod_range_succ]
@[simp, grind =] theorem degenerateAscPochhammer_one {A : Type*} [CommRing A] (lam : A) :
    degenerateAscPochhammer A lam 1 = Polynomial.X := by simp [degenerateAscPochhammer_succ]
@[simp, grind =] theorem eval_degenerateAscPochhammer {A : Type*} [CommRing A] (lam x : A)
    (n : ℕ) : (degenerateAscPochhammer A lam n).eval x = degenerateAscFactorial lam x n := by
  simp [degenerateAscPochhammer_def, degenerateAscFactorial_def, Polynomial.eval_prod]
/-- Duality $\langle x \rangle_{n, \lambda} = (x)_{n, -\lambda}$. -/
theorem degenerateAscFactorial_eq_degenerateDescFactorial_neg {A : Type*} [CommRing A] (lam x : A)
    (n : ℕ) : degenerateAscFactorial lam x n = degenerateDescFactorial (-lam) x n := by
  rw [degenerateAscFactorial_def, degenerateDescFactorial_def]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring
/-- Polynomial duality $\langle X \rangle_{n, \lambda} = (X)_{n, -\lambda}$ in $A[X]$. -/
theorem degenerateAscPochhammer_eq_degenerateDescPochhammer_neg {A : Type*} [CommRing A] (lam : A)
    (n : ℕ) : degenerateAscPochhammer A lam n = degenerateDescPochhammer A (-lam) n := by
  rw [degenerateAscPochhammer_def, degenerateDescPochhammer_def]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [mul_neg, map_neg, sub_neg_eq_add]
/-- Homogeneity scaling $c^n \langle x \rangle_{n, \lambda} = \langle cx \rangle_{n, c\lambda}$. -/
theorem pow_mul_degenerateAscFactorial {A : Type*} [CommRing A] (c lam x : A) (n : ℕ) :
    c ^ n * degenerateAscFactorial lam x n = degenerateAscFactorial (c * lam) (c * x) n := by
  rw [degenerateAscFactorial_eq_degenerateDescFactorial_neg, pow_mul_degenerateDescFactorial,
    degenerateAscFactorial_eq_degenerateDescFactorial_neg, mul_neg]
/-- Chu--Vandermonde addition identity for degenerate rising factorials. -/
theorem degenerateAscFactorial_add {A : Type*} [CommRing A] (lam x y : A) (n : ℕ) :
    degenerateAscFactorial lam (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : A) * degenerateAscFactorial lam x k *
          degenerateAscFactorial lam y (n - k) := by
  simp_rw [degenerateAscFactorial_eq_degenerateDescFactorial_neg]
  exact degenerateDescFactorial_add (-lam) x y n
@[simp, grind =] theorem degenerateAscFactorial_zero_left {A : Type*} [CommRing A] (x : A)
    (n : ℕ) : degenerateAscFactorial (0 : A) x n = x ^ n := by
  rw [degenerateAscFactorial_eq_degenerateDescFactorial_neg, neg_zero,
    degenerateDescFactorial_zero_left]
@[simp, grind =] theorem degenerateAscFactorial_one_left {A : Type*} [CommRing A] (x : A)
    (n : ℕ) : degenerateAscFactorial (1 : A) x n = (ascPochhammer A n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateAscFactorial_succ, ih, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, mul_one]
@[simp, grind =] theorem degenerateAscPochhammer_zero_left (A : Type*) [CommRing A] (n : ℕ) :
    degenerateAscPochhammer A 0 n = Polynomial.X ^ n := by simp [degenerateAscPochhammer_def]
@[simp, grind =] theorem degenerateAscPochhammer_one_left (A : Type*) [CommRing A] (n : ℕ) :
    degenerateAscPochhammer A 1 n = ascPochhammer A n := by
  induction n with
  | zero => simp [degenerateAscPochhammer_def]
  | succ n ih =>
    rw [degenerateAscPochhammer_succ, ih, ascPochhammer_succ_right, mul_one, map_natCast]
/-- Ring homomorphisms preserve degenerate rising factorials. -/
theorem RingHom.map_degenerateAscFactorial {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (lam x : A) (n : ℕ) :
    f (degenerateAscFactorial lam x n) = degenerateAscFactorial (f lam) (f x) n := by
  simp [degenerateAscFactorial_def, map_prod]
/-- The degenerate binomial coefficient $\binom{x}{n}_\lambda = \frac{(x)_{n, \lambda}}{n!}$. -/
def degenerateBinom {A : Type*} [CommRing A] [Algebra ℚ A] (lam x : A) (n : ℕ) : A :=
  (n.factorial : ℚ)⁻¹ • degenerateDescFactorial lam x n
/-- Unfolding identity for `degenerateBinom`. -/
theorem degenerateBinom_def {A : Type*} [CommRing A] [Algebra ℚ A] (lam x : A) (n : ℕ) :
    degenerateBinom lam x n = (n.factorial : ℚ)⁻¹ • degenerateDescFactorial lam x n := rfl
@[simp, grind =] theorem degenerateBinom_zero {A : Type*} [CommRing A] [Algebra ℚ A] (lam x : A) :
    degenerateBinom lam x 0 = 1 := by simp [degenerateBinom_def]
/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degenerateBinom`. -/
theorem RingHom.map_degenerateBinom {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B]
    [Algebra ℚ B] (f : A →+* B) (lam x : A) (n : ℕ) :
    f (degenerateBinom lam x n) = degenerateBinom (f lam) (f x) n := by
  simp [degenerateBinom_def, Algebra.smul_def, RingHom.map_rat_algebraMap,
    RingHom.map_degenerateDescFactorial]
/-- Integer-indexed degenerate binomial coefficient $\binom{x}{m}_\lambda$. -/
def degenerateBinomInt {A : Type*} [CommRing A] [Algebra ℚ A] (lam x : A) (m : ℤ) : A :=
  if 0 ≤ m then degenerateBinom lam x m.toNat else 0
/-- Unfolding identity for `degenerateBinomInt`. -/
theorem degenerateBinomInt_def {A : Type*} [CommRing A] [Algebra ℚ A] (lam x : A) (m : ℤ) :
    degenerateBinomInt lam x m = if 0 ≤ m then degenerateBinom lam x m.toNat else 0 := rfl
@[simp, grind =] theorem degenerateBinomInt_natCast {A : Type*} [CommRing A] [Algebra ℚ A]
    (lam x : A) (n : ℕ) : degenerateBinomInt lam x (n : ℤ) = degenerateBinom lam x n := by
  simp [degenerateBinomInt_def]
/-- Negative-index vanishing $\binom{x}{m}_\lambda = 0$ for $m < 0$. -/
theorem degenerateBinomInt_of_neg {A : Type*} [CommRing A] [Algebra ℚ A] {m : ℤ} (hm : m < 0)
    (lam x : A) : degenerateBinomInt lam x m = 0 := by
  rw [degenerateBinomInt_def, ite_eq_right (not_le.mpr hm)]

end DegenerateRisingAndBinom

section DegRLahNumbers

/-- The $\lambda$-analogue of the $r$-Lah number $L_\lambda^r(n, k)$ over a commutative ring $A$,
defined recursively by $L_\lambda^r(0, 0) = 1$, $L_\lambda^r(0, k + 1) = 0$,
$L_\lambda^r(n + 1, 0) = (r + n\lambda) L_\lambda^r(n, 0)$, and
$L_\lambda^r(n + 1, k + 1) = (r + (n + k + 1)\lambda) L_\lambda^r(n, k + 1) + L_\lambda^r(n, k)$. -/
def degRLahNumber {A : Type*} [CommRing A] (lam : A) (r : ℕ) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => ((r : A) + (n : A) * lam) * degRLahNumber lam r n 0
  | n + 1, k + 1 =>
      ((r : A) + ((n + k + 1 : ℕ) : A) * lam) * degRLahNumber lam r n (k + 1) +
        degRLahNumber lam r n k
/-- Pattern-matching unfolding of `degRLahNumber`. -/
theorem degRLahNumber_def {A : Type*} [CommRing A] (lam : A) (r n k : ℕ) :
    degRLahNumber lam r n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 => ((r : A) + (n : A) * lam) * degRLahNumber lam r n 0
      | n + 1, k + 1 =>
          ((r : A) + ((n + k + 1 : ℕ) : A) * lam) * degRLahNumber lam r n (k + 1) +
            degRLahNumber lam r n k := by cases n <;> cases k <;> rfl
/-- Base value $L_\lambda^r(0, 0) = 1$. -/
theorem degRLahNumber_zero_zero {A : Type*} [CommRing A] (lam : A) (r : ℕ) :
    degRLahNumber lam r 0 0 = 1 := rfl
@[simp, grind =] theorem degRLahNumber_zero_succ {A : Type*} [CommRing A] (lam : A) (r k : ℕ) :
    degRLahNumber lam r 0 (k + 1) = 0 := rfl
/-- Zeroth-column recurrence $L_\lambda^r(n + 1, 0) = (r + n\lambda) L_\lambda^r(n, 0)$. -/
theorem degRLahNumber_succ_zero {A : Type*} [CommRing A] (lam : A) (r n : ℕ) :
    degRLahNumber lam r (n + 1) 0 = ((r : A) + (n : A) * lam) * degRLahNumber lam r n 0 := rfl
/-- Interior triangular recurrence for `degRLahNumber`. -/
theorem degRLahNumber_succ_succ {A : Type*} [CommRing A] (lam : A) (r n k : ℕ) :
    degRLahNumber lam r (n + 1) (k + 1) =
      ((r : A) + ((n + k + 1 : ℕ) : A) * lam) * degRLahNumber lam r n (k + 1) +
        degRLahNumber lam r n k := rfl
/-- Vanishing above the main diagonal: $L_\lambda^r(n, k) = 0$ whenever $n < k$. -/
theorem degRLahNumber_eq_zero_of_lt {A : Type*} [CommRing A] (lam : A) (r : ℕ) {n k : ℕ}
    (h : n < k) : degRLahNumber lam r n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h; simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [degRLahNumber_succ_succ, ih (Nat.lt_of_succ_lt h), ih (Nat.lt_of_succ_lt_succ h)]; simp
@[simp, grind =] theorem degRLahNumber_self {A : Type*} [CommRing A] (lam : A) (r n : ℕ) :
    degRLahNumber lam r n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [degRLahNumber_succ_succ, degRLahNumber_eq_zero_of_lt lam r n.lt_succ_self, mul_zero,
      zero_add, ih]
/-- Zeroth-column evaluation $L_\lambda^r(n, 0) = \langle r \rangle_{n, \lambda}$. -/
theorem degRLahNumber_zero_right {A : Type*} [CommRing A] (lam : A) (r n : ℕ) :
    degRLahNumber lam r n 0 = degenerateAscFactorial lam (r : A) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [degRLahNumber_succ_zero, ih, degenerateAscFactorial_succ, mul_comm]
/-- Ring homomorphisms preserve `degRLahNumber`. -/
theorem RingHom.map_degRLahNumber {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (lam : A)
    (r n k : ℕ) : f (degRLahNumber lam r n k) = degRLahNumber (f lam) r n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [degRLahNumber_succ_zero, degRLahNumber_succ_succ, ih]
/-- At $\lambda = 1$ and $r = 0$, `degRLahNumber` recovers `Nat.lahNumber`. -/
theorem degRLahNumber_one_zero {A : Type*} [CommRing A] (n k : ℕ) :
    degRLahNumber (1 : A) 0 n k = (Nat.lahNumber n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => cases n <;> simp [degRLahNumber_succ_zero, ih 0]
    | succ k =>
      rw [degRLahNumber_succ_succ, ih (k + 1), ih k, Nat.lahNumber_succ_succ]; push_cast; ring
/-- Polynomial basis identity
$\langle X + r \rangle_{n, \lambda} = \sum_{k=0}^{n} L_\lambda^r(n, k)\, (X)_{k, \lambda}$. -/
theorem degenerateAscPochhammer_comp_X_add_eq_sum_degRLahNumber {A : Type*} [CommRing A]
    (lam : A) (r n : ℕ) :
    (degenerateAscPochhammer A lam n).comp (Polynomial.X + Polynomial.C (r : A)) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (degRLahNumber lam r n k) * degenerateDescPochhammer A lam k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateAscPochhammer_succ, Polynomial.mul_comp, ih, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.C_comp, Finset.sum_mul]
    have hstep : ∀ k : ℕ,
        (Polynomial.C (degRLahNumber lam r n k) * degenerateDescPochhammer A lam k) *
          (Polynomial.X + Polynomial.C (r : A) + Polynomial.C ((n : A) * lam)) =
          Polynomial.C (degRLahNumber lam r n k) * degenerateDescPochhammer A lam (k + 1) +
            Polynomial.C (((r : A) + ((n + k : ℕ) : A) * lam) * degRLahNumber lam r n k) *
              degenerateDescPochhammer A lam k := fun k ↦ by
      have hlin : Polynomial.X + Polynomial.C (r : A) + Polynomial.C ((n : A) * lam) =
          (Polynomial.X - Polynomial.C ((k : A) * lam)) +
            Polynomial.C ((r : A) + ((n + k : ℕ) : A) * lam) := by
        push_cast; simp only [map_add, map_mul]; ring
      rw [hlin, mul_add, mul_assoc, ← degenerateDescPochhammer_succ, map_mul]; ring
    simp_rw [hstep, Finset.sum_add_distrib]
    have htop : Polynomial.C (((r : A) + ((n + (n + 1) : ℕ) : A) * lam) *
        degRLahNumber lam r n (n + 1)) * degenerateDescPochhammer A lam (n + 1) = 0 := by
      simp [degRLahNumber_eq_zero_of_lt lam r n.lt_succ_self]
    rw [← add_zero (∑ x ∈ Finset.range (n + 1),
        Polynomial.C (((r : A) + ((n + x : ℕ) : A) * lam) * _) * _),
      ← htop, ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ' _ (n + 1),
      Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.add_zero, degRLahNumber_succ_zero, degRLahNumber_succ_succ, map_add, add_mul,
      Finset.sum_add_distrib, add_assoc]; abel
/-- Evaluation identity
$\langle x + r \rangle_{n, \lambda} = \sum_{k=0}^{n} L_\lambda^r(n, k)\, (x)_{k, \lambda}$. -/
theorem degenerateAscFactorial_add_natCast_eq_sum_degRLahNumber {A : Type*} [CommRing A]
    (lam : A) (r : ℕ) (x : A) (n : ℕ) :
    degenerateAscFactorial lam (x + (r : A)) n =
      ∑ k ∈ Finset.range (n + 1), degRLahNumber lam r n k * degenerateDescFactorial lam x k := by
  simpa [Polynomial.eval_comp, Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval x) (degenerateAscPochhammer_comp_X_add_eq_sum_degRLahNumber lam r n)
/-- Uniqueness of the expansion of $\langle X + r \rangle_{n, \lambda}$ in the monic falling
Pochhammer basis $\{(X)_{k, \lambda}\}_{0 \le k \le n}$. -/
theorem eq_degRLahNumber_of_sum_degenerateDescPochhammer {A : Type*} [CommRing A]
    {lam : A} {r n : ℕ} {c : ℕ → A}
    (hc : (degenerateAscPochhammer A lam n).comp (Polynomial.X + Polynomial.C (r : A)) =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * degenerateDescPochhammer A lam k) :
    ∀ k ≤ n, c k = degRLahNumber lam r n k := by
  have hdiff : ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (c k - degRLahNumber lam r n k) * degenerateDescPochhammer A lam k = 0 := by
    simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib, ← hc,
      degenerateAscPochhammer_comp_X_add_eq_sum_degRLahNumber, sub_self]
  suffices haux : ∀ d : ℕ, ∀ m ≤ n, n - m ≤ d → c m - degRLahNumber lam r n m = 0 from
    fun k hkn ↦ sub_eq_zero.mp (haux (n - k) k hkn le_rfl)
  intro d; induction d with
  | zero =>
    intro m hmn hm0; obtain rfl : m = n := by omega
    have hcoeff := congrArg (fun p : A[X] ↦ p.coeff m) hdiff
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      coeff_degenerateDescPochhammer, Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_range_succ] at hcoeff
    have hlow : ∑ k ∈ Finset.range m,
        (c k - degRLahNumber lam r m k) * degenerateStirlingFirst lam k m = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [degenerateStirlingFirst_eq_zero_of_lt lam (Finset.mem_range.mp hk), mul_zero]
    simpa [hlow, degenerateStirlingFirst_self] using hcoeff
  | succ d ih =>
    intro m hmn hmd
    have hcoeff := congrArg (fun p : A[X] ↦ p.coeff m) hdiff
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      coeff_degenerateDescPochhammer, Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single m] at hcoeff
    · simpa [degenerateStirlingFirst_self] using hcoeff
    · intro k hk hkm
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases lt_or_gt_of_ne hkm with hlt | hgt
      · rw [degenerateStirlingFirst_eq_zero_of_lt lam hlt, mul_zero]
      · rw [ih k hkn (by omega), zero_mul]
    · exact fun hm_mem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hm_mem
/-- Explicit closed formula
$L_\lambda^r(n, k) = \binom{n}{k} \langle r + k\lambda \rangle_{n - k, \lambda}$. -/
theorem degRLahNumber_eq_choose_mul_degenerateAscFactorial {A : Type*} [CommRing A]
    (lam : A) (r n k : ℕ) :
    degRLahNumber lam r n k =
      (n.choose k : A) * degenerateAscFactorial lam ((r : A) + (k : A) * lam) (n - k) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => rw [degRLahNumber_succ_zero, ih 0]; simp [degenerateAscFactorial_succ, mul_comm]
    | succ k =>
      rcases lt_trichotomy n k with hlt | rfl | hgt
      · rw [degRLahNumber_eq_zero_of_lt lam r (Nat.succ_lt_succ hlt),
          Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hlt)]; simp
      · simp
      · rw [degRLahNumber_succ_succ, ih (k + 1), ih k]
        set Q : A :=
          degenerateAscFactorial lam ((r : A) + ((k + 1 : ℕ) : A) * lam) (n - (k + 1))
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have hQ0 : degenerateAscFactorial lam ((r : A) + (k : A) * lam) (n - k) =
            ((r : A) + (k : A) * lam) * Q := by
          rw [hsub, degenerateAscFactorial_succ_left]; congr 2; push_cast; ring
        have hQ1 :
            degenerateAscFactorial lam ((r : A) + ((k + 1 : ℕ) : A) * lam) (n + 1 - (k + 1)) =
              Q * ((r : A) + (n : A) * lam) := by
          rw [Nat.succ_sub_succ_eq_sub, hsub, degenerateAscFactorial_succ]
          refine congrArg (Q * ·) ?_; rw [Nat.cast_sub (show k + 1 ≤ n by omega)]; push_cast; ring
        have hnat : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
          have h1 := Nat.add_one_mul_choose_eq n k
          have h2 := Nat.choose_succ_succ n k
          have h3 : (n - k) * n.choose k + k * n.choose k = n * n.choose k := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          rw [h2, Nat.add_mul] at h1; linarith
        have hkey : ((k : A) + 1) * (n.choose (k + 1) : A) =
            ((n : A) - (k : A)) * (n.choose k : A) := by
          simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (show k ≤ n by omega)] using
            congrArg (Nat.cast (R := A)) hnat
        rw [hQ0, hQ1, Nat.choose_succ_succ]; push_cast; linear_combination lam * Q * hkey
/-- Classical $\lambda = 0$ specialization $L_0^r(n, k) = \binom{n}{k} r^{n - k}$. -/
@[simp, grind =] theorem degRLahNumber_zero_left {A : Type*} [CommRing A] (r n k : ℕ) :
    degRLahNumber (0 : A) r n k = (n.choose k : A) * (r : A) ^ (n - k) := by
  rw [degRLahNumber_eq_choose_mul_degenerateAscFactorial]; simp
/-- Product-reversal identity
$(r + \lambda(n - 1))_{n - k, \lambda} = \langle r + k\lambda \rangle_{n - k, \lambda}$
for $k \le n$. -/
theorem degenerateDescFactorial_eq_degenerateAscFactorial_of_le {A : Type*} [CommRing A]
    (lam : A) (r : ℕ) {n k : ℕ} (hkn : k ≤ n) :
    degenerateDescFactorial lam ((r : A) + lam * ((n : A) - 1)) (n - k) =
      degenerateAscFactorial lam ((r : A) + (k : A) * lam) (n - k) := by
  rw [degenerateDescFactorial_def, degenerateAscFactorial_def, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hlt : j < n - k := Finset.mem_range.mp hj
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hkn]; push_cast; ring
/-- Degenerate binomial formula
$L_\lambda^r(n, k) = \frac{n!}{k!} \binom{r + \lambda(n - 1)}{n - k}_\lambda$ for $k \le n$. -/
theorem degRLahNumber_eq_smul_degenerateBinom {A : Type*} [CommRing A] [Algebra ℚ A] (lam : A)
    (r : ℕ) {n k : ℕ} (hkn : k ≤ n) :
    degRLahNumber lam r n k =
      ((n.factorial : ℚ) / (k.factorial : ℚ)) •
        degenerateBinom lam ((r : A) + lam * ((n : A) - 1)) (n - k) := by
  rw [degRLahNumber_eq_choose_mul_degenerateAscFactorial,
    ← degenerateDescFactorial_eq_degenerateAscFactorial_of_le lam r hkn, degenerateBinom_def,
    smul_smul]
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hq : (n.factorial : ℚ) / (k.factorial : ℚ) * ((n - k).factorial : ℚ)⁻¹ =
      (n.choose k : ℚ) := by field_simp [hk0, hnk0]; linarith
  rw [hq, Algebra.smul_def, map_natCast]
/-- Unconditional degenerate binomial formula via `degenerateBinomInt` at $n - k \in \mathbb{Z}$. -/
theorem degRLahNumber_eq_smul_degenerateBinomInt {A : Type*} [CommRing A] [Algebra ℚ A] (lam : A)
    (r n k : ℕ) :
    degRLahNumber lam r n k =
      ((n.factorial : ℚ) / (k.factorial : ℚ)) •
        degenerateBinomInt lam ((r : A) + lam * ((n : A) - 1)) ((n : ℤ) - (k : ℤ)) := by
  by_cases hkn : k ≤ n
  · rw [(Int.ofNat_sub hkn).symm, degenerateBinomInt_natCast]
    exact degRLahNumber_eq_smul_degenerateBinom lam r hkn
  · rw [degRLahNumber_eq_zero_of_lt lam r (Nat.lt_of_not_ge hkn),
      degenerateBinomInt_of_neg (by omega : (n : ℤ) - (k : ℤ) < 0), smul_zero]
/-- Real specialization of the degenerate binomial formula for $k \le n$. -/
theorem degRLahNumber_eq_div_factorial_mul_degenerateBinom (lam : ℝ) (r : ℕ) {n k : ℕ}
    (hkn : k ≤ n) :
    degRLahNumber lam r n k =
      (n.factorial : ℝ) / (k.factorial : ℝ) *
        degenerateBinom lam ((r : ℝ) + lam * ((n : ℝ) - 1)) (n - k) := by
  simpa [Algebra.smul_def] using degRLahNumber_eq_smul_degenerateBinom lam r hkn
/-- Unconditional real specialization of the degenerate binomial formula via
`degenerateBinomInt`. -/
theorem degRLahNumber_eq_div_factorial_mul_degenerateBinomInt (lam : ℝ) (r n k : ℕ) :
    degRLahNumber lam r n k =
      (n.factorial : ℝ) / (k.factorial : ℝ) *
        degenerateBinomInt lam ((r : ℝ) + lam * ((n : ℝ) - 1)) ((n : ℤ) - (k : ℤ)) := by
  simpa [Algebra.smul_def] using degRLahNumber_eq_smul_degenerateBinomInt lam r n k

end DegRLahNumbers

section DegRLahGenerating

private lemma degenerateAscFactorial_self {A : Type*} [CommRing A] (lam : A) (m : ℕ) :
    degenerateAscFactorial lam lam m = (m.factorial : A) * lam ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [degenerateAscFactorial_succ, ih, Nat.factorial_succ, pow_succ]; push_cast; ring
/-- Coefficient evaluation $[X^m]\, e_{-\lambda}^\lambda(X) = \lambda^m$. -/
@[simp high, grind =] theorem coeff_degExp_neg_self {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R)
    (m : ℕ) : PowerSeries.coeff m (PowerSeries.degExp (-lam) lam) = lam ^ m := by
  rw [PowerSeries.coeff_degExp, ← degenerateAscFactorial_eq_degenerateDescFactorial_neg,
    degenerateAscFactorial_self, Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R),
    ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one, one_mul]
/-- Multiplicative inverse identity $(1 - \lambda X)\, e_{-\lambda}^\lambda(X) = 1$. -/
theorem one_sub_C_mul_X_mul_degExp_neg_self {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    (1 - PowerSeries.C lam * PowerSeries.X) * PowerSeries.degExp (-lam) lam = 1 := by
  ext m; rw [sub_mul, one_mul, map_sub]
  cases m with
  | zero =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero,
      coeff_degExp_neg_self, pow_zero, PowerSeries.coeff_one]; simp
  | succ m =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_degExp_neg_self,
      coeff_degExp_neg_self, pow_succ', sub_self, PowerSeries.coeff_one]; simp
private lemma degExp_neg_natCast_mul_self {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R)
    (k : ℕ) : PowerSeries.degExp (-lam) ((k : R) * lam) = (PowerSeries.degExp (-lam) lam) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, PowerSeries.degExp_add, ih, pow_succ]
private lemma inv_factorial_mul_inv_factorial_eq_choose {n k : ℕ} (hkn : k ≤ n) :
    (k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹ =
      (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) := by
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hk0, hnk0, hn0]; linarith
/-- Formal exponential generating series
$\sum_{n=0}^{\infty} L_\lambda^r(n, k) \frac{X^n}{n!} =
\frac{1}{k!} \left(\frac{X}{1 - \lambda X}\right)^k e_{-\lambda}^r(X)$. -/
theorem degRLahNumber_egf_formal {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (r k : ℕ) :
    PowerSeries.mk (fun n ↦ (n.factorial : ℚ)⁻¹ • degRLahNumber lam r n k) =
      (k.factorial : ℚ)⁻¹ •
        ((PowerSeries.X * PowerSeries.degExp (-lam) lam) ^ k *
          PowerSeries.degExp (-lam) (r : R)) := by
  rw [mul_pow, mul_assoc, ← degExp_neg_natCast_mul_self lam k, ← PowerSeries.degExp_add,
    add_comm ((k : R) * lam) (r : R)]
  ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hkn
  · rw [PowerSeries.coeff_degExp, ← degenerateAscFactorial_eq_degenerateDescFactorial_neg,
      degRLahNumber_eq_choose_mul_degenerateAscFactorial, smul_smul,
      inv_factorial_mul_inv_factorial_eq_choose hkn, Algebra.smul_def, Algebra.smul_def,
      map_mul, map_natCast, mul_assoc]
  · rw [smul_zero, degRLahNumber_eq_zero_of_lt lam r (Nat.lt_of_not_ge hkn), smul_zero]
/-- Over $\mathbb{R}$ for $\lambda \neq 0$, `PowerSeries.degExp (-lam) x` equals the rescaled
binomial series $(1 - \lambda X)^{-x / \lambda}$. -/
theorem degExp_neg_eq_rescale_binomialSeries {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    PowerSeries.degExp (-lam) x =
      PowerSeries.rescale (-lam) (PowerSeries.binomialSeries ℝ (-(x / lam))) := by
  ext n; rw [PowerSeries.coeff_degExp, PowerSeries.coeff_rescale,
    PowerSeries.coeff_binomialSeries_eq_descPochhammer]
  simp only [Algebra.smul_def, eq_ratCast, Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [← degenerateDescFactorial_one_left (-(x / lam)) n, ← mul_assoc,
    mul_comm ((-lam) ^ n), mul_assoc, pow_mul_degenerateDescFactorial, mul_one]
  have hx : (-lam) * -(x / lam) = x := by field_simp [hlam]
  rw [hx]
/-- Formal exponential generating series over $\mathbb{R}$ for $\lambda \neq 0$ via
`PowerSeries.invOneSubPow` and `PowerSeries.binomialSeries`. -/
theorem degRLahNumber_egf_formal_real {lam : ℝ} (hlam : lam ≠ 0) (r k : ℕ) :
    PowerSeries.mk (fun n ↦ (n.factorial : ℚ)⁻¹ • degRLahNumber lam r n k) =
      (k.factorial : ℚ)⁻¹ •
        ((PowerSeries.X * PowerSeries.rescale lam (PowerSeries.invOneSubPow ℝ 1).val) ^ k *
          PowerSeries.rescale (-lam) (PowerSeries.binomialSeries ℝ (-(r : ℝ) / lam))) := by
  have hinv : PowerSeries.degExp (-lam) lam =
      PowerSeries.rescale lam (PowerSeries.invOneSubPow ℝ 1).val := by
    ext m; rw [coeff_degExp_neg_self, PowerSeries.coeff_rescale,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]; simp
  rw [degRLahNumber_egf_formal, hinv, degExp_neg_eq_rescale_binomialSeries hlam, neg_div]
/-- Formal substitution identity
$e_{-\lambda}^{x + r}(X) = e_{-\lambda}^r(X) \cdot
e_\lambda^x\!\left(\frac{X}{1 - \lambda X}\right)$. -/
theorem degExp_neg_add_natCast_eq_mul_subst {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R)
    (r : ℕ) :
    PowerSeries.degExp (-lam) (x + (r : R)) =
      PowerSeries.degExp (-lam) (r : R) *
        (PowerSeries.degExp lam x).subst (PowerSeries.X * PowerSeries.degExp (-lam) lam) := by
  let u : R⟦X⟧ := PowerSeries.X * PowerSeries.degExp (-lam) lam
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  ext n; rw [PowerSeries.coeff_degExp, ← degenerateAscFactorial_eq_degenerateDescFactorial_neg,
    degenerateAscFactorial_add_natCast_eq_sum_degRLahNumber, Finset.smul_sum]
  have hsub_coeff : ∀ m ≤ n, PowerSeries.coeff m ((PowerSeries.degExp lam x).subst u) =
      ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℚ)⁻¹ • degenerateDescFactorial lam x k) * PowerSeries.coeff m (u ^ k) := by
    intro m hmn; rw [PowerSeries.coeff_subst' hu]
    have hsupp : (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.degExp lam x) •
        PowerSeries.coeff m (u ^ k)).support ⊆ (Finset.range (n + 1) : Set ℕ) := by
      intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]
      by_contra hnk; have hmk : m < k := by omega
      have hzero : PowerSeries.coeff m (u ^ k) = 0 := by
        dsimp only [u]; rw [mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hmk)]
      exact hk (by simp [hzero])
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [PowerSeries.coeff_degExp, smul_eq_mul]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hcongr :
      ∑ j ∈ Finset.range (n + 1),
          PowerSeries.coeff j (PowerSeries.degExp (-lam) (r : R)) *
            PowerSeries.coeff (n - j) ((PowerSeries.degExp lam x).subst u) =
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          ((k.factorial : ℚ)⁻¹ • degenerateDescFactorial lam x k) *
            (PowerSeries.coeff j (PowerSeries.degExp (-lam) (r : R)) *
              PowerSeries.coeff (n - j) (u ^ k)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsub_coeff (n - j) (Nat.sub_le n j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change (∑ k ∈ Finset.range (n + 1), _) =
    ∑ j ∈ Finset.range (n + 1),
      PowerSeries.coeff j (PowerSeries.degExp (-lam) (r : R)) *
        PowerSeries.coeff (n - j) ((PowerSeries.degExp lam x).subst u)
  rw [hcongr, Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  have hconv : ∑ j ∈ Finset.range (n + 1),
      PowerSeries.coeff j (PowerSeries.degExp (-lam) (r : R)) *
        PowerSeries.coeff (n - j) (u ^ k) =
      PowerSeries.coeff n (u ^ k * PowerSeries.degExp (-lam) (r : R)) := by
    rw [mul_comm (u ^ k), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [hconv]
  have hegf := congrArg (PowerSeries.coeff n) (degRLahNumber_egf_formal lam r k)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_smul] at hegf; dsimp only [u]
  have hmul_k : ((k.factorial : ℚ)⁻¹ • degenerateDescFactorial lam x k) *
      PowerSeries.coeff n ((PowerSeries.X * PowerSeries.degExp (-lam) lam) ^ k *
        PowerSeries.degExp (-lam) (r : R)) =
      degenerateDescFactorial lam x k *
        ((k.factorial : ℚ)⁻¹ •
          PowerSeries.coeff n ((PowerSeries.X * PowerSeries.degExp (-lam) lam) ^ k *
            PowerSeries.degExp (-lam) (r : R))) := by simp only [Algebra.smul_def]; ring
  rw [hmul_k, ← hegf]; simp only [Algebra.smul_def]; ring
private lemma degenerateExp_neg_eq_one_div_rpow {lam t : ℝ} (hlam : lam ≠ 0) (ht : |lam * t| < 1)
    (y : ℝ) : Real.degenerateExp (-lam) y t = (1 / (1 - lam * t)) ^ (y / lam) := by
  have hpos : 0 < 1 - lam * t := by linarith [(abs_lt.mp ht).2]
  rw [Real.degenerateExp_of_ne_zero (neg_ne_zero.mpr hlam)]
  have hbase : 1 + -lam * t = (1 / (1 - lam * t))⁻¹ := by rw [one_div, inv_inv]; ring
  rw [hbase, div_neg, Real.inv_rpow (one_div_nonneg.mpr hpos.le),
    Real.rpow_neg (one_div_nonneg.mpr hpos.le), inv_inv]
/-- Convergent real Taylor expansion
$\sum_{n=0}^{\infty} \langle y \rangle_{n, \lambda} \frac{t^n}{n!} =
\left(\frac{1}{1 - \lambda t}\right)^{y / \lambda}$ for $\lambda \neq 0$ and $|\lambda t| < 1$. -/
theorem hasSum_degenerateAscFactorial_div_factorial {lam t : ℝ} (hlam : lam ≠ 0)
    (ht : |lam * t| < 1) (y : ℝ) :
    HasSum (fun n : ℕ ↦ degenerateAscFactorial lam y n * (t ^ n / (n.factorial : ℝ)))
      ((1 / (1 - lam * t)) ^ (y / lam)) := by
  have ht' : |(-lam) * t| < 1 := by simpa [abs_mul] using ht
  rw [← degenerateExp_neg_eq_one_div_rpow hlam ht y]
  exact (Real.hasSum_degenerateExp ht').congr_fun fun _ ↦ by
    rw [degenerateAscFactorial_eq_degenerateDescFactorial_neg]
/-- Convergent real series expansion of $\left(\frac{1}{1 - \lambda t}\right)^{(x + r) / \lambda}$
in terms of $\sum_{k=0}^{n} L_\lambda^r(n, k) (x)_{k, \lambda}$ for $\lambda \neq 0$ and
$|\lambda t| < 1$. -/
theorem hasSum_degenerateAscFactorial_add_natCast_egf {lam t : ℝ} (hlam : lam ≠ 0)
    (ht : |lam * t| < 1) (r : ℕ) (x : ℝ) :
    HasSum (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), degRLahNumber lam r n k * degenerateDescFactorial lam x k) *
          (t ^ n / (n.factorial : ℝ)))
      ((1 / (1 - lam * t)) ^ ((x + (r : ℝ)) / lam)) :=
  (hasSum_degenerateAscFactorial_div_factorial hlam ht (x + (r : ℝ))).congr_fun fun _ ↦ by
    rw [degenerateAscFactorial_add_natCast_eq_sum_degRLahNumber]
/-- `tsum` form of `hasSum_degenerateAscFactorial_add_natCast_egf` for $\lambda \neq 0$ and
$|\lambda t| < 1$. -/
theorem degenerateAscFactorial_add_natCast_egf_tsum {lam t : ℝ} (hlam : lam ≠ 0)
    (ht : |lam * t| < 1) (r : ℕ) (x : ℝ) :
    (1 / (1 - lam * t)) ^ ((x + (r : ℝ)) / lam) =
      ∑' n : ℕ,
        (∑ k ∈ Finset.range (n + 1), degRLahNumber lam r n k * degenerateDescFactorial lam x k) *
          (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_degenerateAscFactorial_add_natCast_egf hlam ht r x).tsum_eq.symm
/-- Real degenerate-exponential factorization
$\left(\frac{1}{1 - \lambda t}\right)^{(x + r) / \lambda} =
\left(\frac{1}{1 - \lambda t}\right)^{r / \lambda}
e_\lambda^x\!\left(\frac{t}{1 - \lambda t}\right)$ for $\lambda \neq 0$ and $|\lambda t| < 1$. -/
theorem one_div_one_sub_rpow_add_natCast {lam t : ℝ} (hlam : lam ≠ 0)
    (ht : |lam * t| < 1) (r : ℕ) (x : ℝ) :
    (1 / (1 - lam * t)) ^ ((x + (r : ℝ)) / lam) =
      (1 / (1 - lam * t)) ^ ((r : ℝ) / lam) *
        Real.degenerateExp lam x (t / (1 - lam * t)) := by
  have hpos : 0 < 1 - lam * t := by linarith [(abs_lt.mp ht).2]
  have hbase : 1 + lam * (t / (1 - lam * t)) = 1 / (1 - lam * t) := by
    field_simp [hpos.ne']; ring
  rw [Real.degenerateExp_of_ne_zero hlam, add_comm x (r : ℝ), add_div,
    Real.rpow_add (one_div_pos.mpr hpos), hbase]
/-- Convergent $k$-series expansion of $\left(\frac{1}{1 - \lambda t}\right)^{(x + r) / \lambda}$
for $\lambda \neq 0$, $|\lambda t| < 1$, and $\left|\lambda \frac{t}{1 - \lambda t}\right| < 1$. -/
theorem hasSum_degenerateDescFactorial_div_one_sub {lam t : ℝ} (hlam : lam ≠ 0)
    (ht : |lam * t| < 1) (hu : |lam * (t / (1 - lam * t))| < 1) (r : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦
        (1 / (1 - lam * t)) ^ ((r : ℝ) / lam) *
          (1 / (k.factorial : ℝ) * (t / (1 - lam * t)) ^ k * degenerateDescFactorial lam x k))
      ((1 / (1 - lam * t)) ^ ((x + (r : ℝ)) / lam)) := by
  rw [one_div_one_sub_rpow_add_natCast hlam ht r x]
  exact ((Real.hasSum_degenerateExp hu).mul_left
    ((1 / (1 - lam * t)) ^ ((r : ℝ) / lam))).congr_fun fun _ ↦ by ring
/-- Shifted convergent real exponential generating function of $L_\lambda^r(n, k)$ for
$\lambda \neq 0$ and $|\lambda t| < 1$. -/
theorem hasSum_degRLahNumber_shifted_div_factorial {lam t : ℝ} (hlam : lam ≠ 0)
    (ht : |lam * t| < 1) (r k : ℕ) :
    HasSum (fun m : ℕ ↦
        degRLahNumber lam r (k + m) k * (t ^ (k + m) / ((k + m).factorial : ℝ)))
      (1 / (k.factorial : ℝ) * (t / (1 - lam * t)) ^ k *
        (1 / (1 - lam * t)) ^ ((r : ℝ) / lam)) := by
  have hpos : 0 < 1 - lam * t := by linarith [(abs_lt.mp ht).2]
  have hbase := (hasSum_degenerateAscFactorial_div_factorial hlam ht
    ((r : ℝ) + (k : ℝ) * lam)).mul_left (t ^ k / (k.factorial : ℝ))
  have hexp : ((r : ℝ) + (k : ℝ) * lam) / lam = (k : ℝ) + (r : ℝ) / lam := by
    field_simp [hlam]; ring
  have hpow_div : t ^ k * (1 / (1 - lam * t)) ^ k = (t / (1 - lam * t)) ^ k := by
    rw [← mul_pow, mul_one_div]
  have hlim : t ^ k / (k.factorial : ℝ) *
      (1 / (1 - lam * t)) ^ (((r : ℝ) + (k : ℝ) * lam) / lam) =
      1 / (k.factorial : ℝ) * (t / (1 - lam * t)) ^ k *
        (1 / (1 - lam * t)) ^ ((r : ℝ) / lam) := by
    rw [hexp, Real.rpow_add (one_div_pos.mpr hpos), Real.rpow_natCast]
    calc t ^ k / (k.factorial : ℝ) *
          ((1 / (1 - lam * t)) ^ k * (1 / (1 - lam * t)) ^ ((r : ℝ) / lam))
        = 1 / (k.factorial : ℝ) * (t ^ k * (1 / (1 - lam * t)) ^ k) *
            (1 / (1 - lam * t)) ^ ((r : ℝ) / lam) := by ring
      _ = 1 / (k.factorial : ℝ) * (t / (1 - lam * t)) ^ k *
            (1 / (1 - lam * t)) ^ ((r : ℝ) / lam) := by rw [hpow_div]
  rw [hlim] at hbase; refine hbase.congr_fun fun m ↦ ?_
  rw [degRLahNumber_eq_choose_mul_degenerateAscFactorial, Nat.add_sub_cancel_left, pow_add]
  have hch : ((k + m).choose k : ℝ) * (k.factorial : ℝ) * (m.factorial : ℝ) =
      ((k + m).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m)
    rw [Nat.add_sub_cancel_left] at hnat; exact_mod_cast hnat
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hkm0 : ((k + m).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + m))
  field_simp [hk0, hm0, hkm0]
  linear_combination
    degenerateAscFactorial lam ((r : ℝ) + (k : ℝ) * lam) m * t ^ k * t ^ m * hch
/-- Shifted `tsum` form of the real exponential generating function of $L_\lambda^r(n, k)$ for
$\lambda \neq 0$ and $|\lambda t| < 1$. -/
theorem degRLahNumber_shifted_egf_tsum {lam t : ℝ} (hlam : lam ≠ 0) (ht : |lam * t| < 1)
    (r k : ℕ) :
    1 / (k.factorial : ℝ) * (t / (1 - lam * t)) ^ k *
        (1 / (1 - lam * t)) ^ ((r : ℝ) / lam) =
      ∑' m : ℕ, degRLahNumber lam r (k + m) k * (t ^ (k + m) / ((k + m).factorial : ℝ)) :=
  (hasSum_degRLahNumber_shifted_div_factorial hlam ht r k).tsum_eq.symm
/-- Unshifted convergent real exponential generating function of $L_\lambda^r(n, k)$ for
$\lambda \neq 0$ and $|\lambda t| < 1$. -/
theorem hasSum_degRLahNumber_div_factorial {lam t : ℝ} (hlam : lam ≠ 0) (ht : |lam * t| < 1)
    (r k : ℕ) :
    HasSum (fun n : ℕ ↦ degRLahNumber lam r n k * (t ^ n / (n.factorial : ℝ)))
      (1 / (k.factorial : ℝ) * (t / (1 - lam * t)) ^ k *
        (1 / (1 - lam * t)) ^ ((r : ℝ) / lam)) := by
  rw [← hasSum_nat_add_iff' k]
  have hlow : ∑ i ∈ Finset.range k, degRLahNumber lam r i k * (t ^ i / (i.factorial : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [degRLahNumber_eq_zero_of_lt lam r (Finset.mem_range.mp hi), zero_mul]
  rw [hlow, sub_zero]
  exact (hasSum_degRLahNumber_shifted_div_factorial hlam ht r k).congr_fun fun m ↦ by
    rw [add_comm m k]
/-- Unshifted `tsum` form of the real exponential generating function of $L_\lambda^r(n, k)$ for
$\lambda \neq 0$ and $|\lambda t| < 1$. -/
theorem degRLahNumber_egf_tsum {lam t : ℝ} (hlam : lam ≠ 0) (ht : |lam * t| < 1) (r k : ℕ) :
    1 / (k.factorial : ℝ) * (t / (1 - lam * t)) ^ k *
        (1 / (1 - lam * t)) ^ ((r : ℝ) / lam) =
      ∑' n : ℕ, degRLahNumber lam r n k * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_degRLahNumber_div_factorial hlam ht r k).tsum_eq.symm

end DegRLahGenerating

section DegRLahBell

/-- The $\lambda$-analogue of the $r$-Lah-Bell polynomial evaluated at $x \in A$,
$\mathrm{LB}_{n, \lambda}^{(r)}(x) = \sum_{k=0}^{n} L_\lambda^r(n, k)\, x^k$. -/
def degRLahBellPoly {A : Type*} [CommRing A] (lam : A) (r : ℕ) (x : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), degRLahNumber lam r n k * x ^ k
/-- Unfolding identity for `degRLahBellPoly`. -/
theorem degRLahBellPoly_def {A : Type*} [CommRing A] (lam : A) (r : ℕ) (x : A) (n : ℕ) :
    degRLahBellPoly lam r x n = ∑ k ∈ Finset.range (n + 1), degRLahNumber lam r n k * x ^ k := rfl
/-- The $\lambda$-analogue of the $r$-Lah-Bell number
$\mathrm{LB}_{n, \lambda}^{(r)} = \mathrm{LB}_{n, \lambda}^{(r)}(1)$. -/
def degRLahBellNumber {A : Type*} [CommRing A] (lam : A) (r n : ℕ) : A :=
  degRLahBellPoly lam r 1 n
/-- Unfolding identity for `degRLahBellNumber`. -/
theorem degRLahBellNumber_def {A : Type*} [CommRing A] (lam : A) (r n : ℕ) :
    degRLahBellNumber lam r n = degRLahBellPoly lam r 1 n := rfl
/-- Polynomial representation
$\mathrm{LB}_{n, \lambda}^{(r)}(X) = \sum_{k=0}^{n} L_\lambda^r(n, k)\, X^k \in A[X]$. -/
noncomputable def degRLahBellPolynomial (A : Type*) [CommRing A] (lam : A) (r n : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (degRLahNumber lam r n k) * Polynomial.X ^ k
/-- Unfolding identity for `degRLahBellPolynomial`. -/
theorem degRLahBellPolynomial_def (A : Type*) [CommRing A] (lam : A) (r n : ℕ) :
    degRLahBellPolynomial A lam r n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (degRLahNumber lam r n k) * Polynomial.X ^ k := rfl
@[simp, grind =] theorem degRLahBellPoly_zero {A : Type*} [CommRing A] (lam : A) (r : ℕ) (x : A) :
    degRLahBellPoly lam r x 0 = 1 := by simp [degRLahBellPoly_def]
/-- Degree-$1$ evaluation $\mathrm{LB}_{1, \lambda}^{(r)}(x) = r + x$. -/
theorem degRLahBellPoly_one {A : Type*} [CommRing A] (lam : A) (r : ℕ) (x : A) :
    degRLahBellPoly lam r x 1 = (r : A) + x := by
  rw [degRLahBellPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [degRLahNumber_succ_zero]
@[simp, grind =] theorem degRLahBellPoly_one_arg {A : Type*} [CommRing A] (lam : A) (r n : ℕ) :
    degRLahBellPoly lam r 1 n = degRLahBellNumber lam r n := rfl
@[simp, grind =] theorem degRLahBellNumber_zero {A : Type*} [CommRing A] (lam : A) (r : ℕ) :
    degRLahBellNumber lam r 0 = 1 := by rw [degRLahBellNumber_def, degRLahBellPoly_def]; simp
/-- Constant-term evaluation $\mathrm{LB}_{n, \lambda}^{(r)}(0) =
\langle r \rangle_{n, \lambda}$. -/
theorem degRLahBellPoly_zero_arg {A : Type*} [CommRing A] (lam : A) (r n : ℕ) :
    degRLahBellPoly lam r 0 n = degenerateAscFactorial lam (r : A) n := by
  rw [degRLahBellPoly_def, Finset.sum_range_succ']; simp [degRLahNumber_zero_right]
@[simp, grind =] theorem degRLahBellPolynomial_zero {A : Type*} [CommRing A] (lam : A) (r : ℕ) :
    degRLahBellPolynomial A lam r 0 = 1 := by simp [degRLahBellPolynomial_def]
@[simp, grind =] theorem eval_degRLahBellPolynomial {A : Type*} [CommRing A] (lam : A) (r : ℕ)
    (x : A) (n : ℕ) : (degRLahBellPolynomial A lam r n).eval x = degRLahBellPoly lam r x n := by
  simp [degRLahBellPolynomial_def, degRLahBellPoly_def, Polynomial.eval_finsetSum]
@[simp, grind =] theorem coeff_degRLahBellPolynomial {A : Type*} [CommRing A] (lam : A)
    (r n k : ℕ) : (degRLahBellPolynomial A lam r n).coeff k = degRLahNumber lam r n k := by
  rw [degRLahBellPolynomial_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (degRLahNumber_eq_zero_of_lt lam r (by omega)).symm
/-- Ring homomorphisms preserve `degRLahBellPoly`. -/
theorem RingHom.map_degRLahBellPoly {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (lam : A) (r : ℕ) (x : A) (n : ℕ) :
    f (degRLahBellPoly lam r x n) = degRLahBellPoly (f lam) r (f x) n := by
  simp [degRLahBellPoly_def, RingHom.map_degRLahNumber]
/-- Ring homomorphisms preserve `degRLahBellNumber`. -/
theorem RingHom.map_degRLahBellNumber {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (lam : A) (r n : ℕ) : f (degRLahBellNumber lam r n) = degRLahBellNumber (f lam) r n := by
  rw [degRLahBellNumber_def, degRLahBellNumber_def, RingHom.map_degRLahBellPoly, map_one]
/-- Classical $\lambda = 0$ specialization $\mathrm{LB}_{n, 0}^{(r)}(x) = (x + r)^n$. -/
@[simp, grind =] theorem degRLahBellPoly_zero_left {A : Type*} [CommRing A] (r : ℕ) (x : A)
    (n : ℕ) : degRLahBellPoly (0 : A) r x n = (x + (r : A)) ^ n := by
  rw [degRLahBellPoly_def, add_pow]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [degRLahNumber_zero_left]; ring
/-- Formal exponential generating series of $\mathrm{LB}_{n, \lambda}^{(r)}(x)$. -/
def degRLahBellSeries {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (r : ℕ) (x : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • degRLahBellPoly lam r x n
/-- Unfolding identity for `degRLahBellSeries`. -/
theorem degRLahBellSeries_def {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (r : ℕ) (x : R) :
    degRLahBellSeries lam r x =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • degRLahBellPoly lam r x n := rfl
@[simp, grind =] theorem coeff_degRLahBellSeries {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R)
    (r : ℕ) (x : R) (n : ℕ) :
    PowerSeries.coeff n (degRLahBellSeries lam r x) =
      (n.factorial : ℚ)⁻¹ • degRLahBellPoly lam r x n := PowerSeries.coeff_mk _ _
/-- Formal exponential generating identity
$\exp\!\left(\frac{x X}{1 - \lambda X}\right) e_{-\lambda}^r(X) =
\sum_{n=0}^{\infty} \mathrm{LB}_{n, \lambda}^{(r)}(x) \frac{X^n}{n!}$. -/
theorem degRLahBellPoly_egf_formal {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (r : ℕ)
    (x : R) :
    (PowerSeries.exp R).subst (PowerSeries.C x * PowerSeries.X * PowerSeries.degExp (-lam) lam) *
        PowerSeries.degExp (-lam) (r : R) = degRLahBellSeries lam r x := by
  let v : R⟦X⟧ := PowerSeries.X * PowerSeries.degExp (-lam) lam
  let u : R⟦X⟧ := PowerSeries.C x * v
  rw [show PowerSeries.C x * PowerSeries.X * PowerSeries.degExp (-lam) lam = u from mul_assoc _ _ _]
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u, v])
  ext n; rw [coeff_degRLahBellSeries, degRLahBellPoly_def, Finset.smul_sum]
  have hsub_coeff : ∀ m ≤ n, PowerSeries.coeff m ((PowerSeries.exp R).subst u) =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (PowerSeries.exp R) * PowerSeries.coeff m (u ^ k) := by
    intro m hmn; rw [PowerSeries.coeff_subst' hu]
    have hsupp : (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.exp R) •
        PowerSeries.coeff m (u ^ k)).support ⊆ (Finset.range (n + 1) : Set ℕ) := by
      intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]
      by_contra hnk; have hmk : m < k := by omega
      have hzero : PowerSeries.coeff m (u ^ k) = 0 := by
        dsimp only [u, v]; rw [mul_pow, mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hmk), mul_zero]
      exact hk (by simp [hzero])
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hcongr :
      ∑ j ∈ Finset.range (n + 1),
          PowerSeries.coeff j ((PowerSeries.exp R).subst u) *
            PowerSeries.coeff (n - j) (PowerSeries.degExp (-lam) (r : R)) =
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (PowerSeries.exp R) *
            (PowerSeries.coeff j (u ^ k) *
              PowerSeries.coeff (n - j) (PowerSeries.degExp (-lam) (r : R))) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hsub_coeff j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change (∑ j ∈ Finset.range (n + 1),
      PowerSeries.coeff j ((PowerSeries.exp R).subst u) *
        PowerSeries.coeff (n - j) (PowerSeries.degExp (-lam) (r : R))) = _
  rw [hcongr, Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  have hconv : ∑ j ∈ Finset.range (n + 1),
      PowerSeries.coeff j (u ^ k) *
        PowerSeries.coeff (n - j) (PowerSeries.degExp (-lam) (r : R)) =
      PowerSeries.coeff n (u ^ k * PowerSeries.degExp (-lam) (r : R)) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [hconv]; dsimp only [u]
  rw [mul_pow, ← map_pow, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_exp]
  have hegf := congrArg (PowerSeries.coeff n) (degRLahNumber_egf_formal lam r k)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_smul] at hegf; dsimp only [v]
  have hmul_k : algebraMap ℚ R (1 / (k.factorial : ℚ)) *
      (x ^ k * PowerSeries.coeff n (v ^ k * PowerSeries.degExp (-lam) (r : R))) =
      x ^ k * ((k.factorial : ℚ)⁻¹ •
        PowerSeries.coeff n (v ^ k * PowerSeries.degExp (-lam) (r : R))) := by
    simp only [Algebra.smul_def, one_div]; ring
  rw [hmul_k, ← hegf]; simp only [Algebra.smul_def]; ring
/-- Over $\mathbb{R}$ for $\lambda \neq 0$, formal EGF identity with
$\frac{x}{\lambda}\left((1 - \lambda X)^{-1} - 1\right)$. -/
theorem degRLahBellPoly_egf_formal_real {lam : ℝ} (hlam : lam ≠ 0) (r : ℕ) (x : ℝ) :
    (PowerSeries.exp ℝ).subst (PowerSeries.C (x / lam) * (PowerSeries.degExp (-lam) lam - 1)) *
        PowerSeries.degExp (-lam) (r : ℝ) = degRLahBellSeries lam r x := by
  have hsub : PowerSeries.degExp (-lam) lam - 1 =
      PowerSeries.C lam * PowerSeries.X * PowerSeries.degExp (-lam) lam := by
    linear_combination one_sub_C_mul_X_mul_degExp_neg_self lam
  have harg : PowerSeries.C (x / lam) * (PowerSeries.degExp (-lam) lam - 1) =
      PowerSeries.C x * PowerSeries.X * PowerSeries.degExp (-lam) lam := by
    rw [hsub, ← mul_assoc, ← mul_assoc, ← map_mul, div_mul_cancel₀ x hlam]
  rw [harg]; exact degRLahBellPoly_egf_formal lam r x
private lemma degRLahNumber_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (r n k : ℕ) :
    0 ≤ degRLahNumber lam r n k := by
  rw [degRLahNumber_eq_choose_mul_degenerateAscFactorial, degenerateAscFactorial_def]
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
private lemma abs_degenerateAscFactorial_le_real {a b lam : ℝ} (hb : 0 ≤ b) (hba : |a| ≤ b)
    (n : ℕ) : |degenerateAscFactorial lam a n| ≤ degenerateAscFactorial |lam| b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateAscFactorial_succ, degenerateAscFactorial_succ, abs_mul]
    have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    have hstep : |a + (n : ℝ) * lam| ≤ b + (n : ℝ) * |lam| := by
      calc |a + (n : ℝ) * lam|
          ≤ |a| + |(n : ℝ) * lam| := abs_add_le _ _
        _ = |a| + (n : ℝ) * |lam| := by rw [abs_mul, hn_abs]
        _ ≤ b + (n : ℝ) * |lam| := by linarith
    have hprod_nonneg : 0 ≤ degenerateAscFactorial |lam| b n := by
      rw [degenerateAscFactorial_def]; exact Finset.prod_nonneg fun _ _ ↦ by positivity
    exact mul_le_mul ih hstep (abs_nonneg _) hprod_nonneg
private lemma abs_degRLahNumber_le (lam : ℝ) (r n k : ℕ) :
    |degRLahNumber lam r n k| ≤ degRLahNumber |lam| r n k := by
  rw [degRLahNumber_eq_choose_mul_degenerateAscFactorial,
    degRLahNumber_eq_choose_mul_degenerateAscFactorial, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (n.choose k))]
  refine mul_le_mul_of_nonneg_left (abs_degenerateAscFactorial_le_real (by positivity) ?_ (n - k))
    (Nat.cast_nonneg _)
  have hr_abs : |(r : ℝ)| = (r : ℝ) := abs_of_nonneg (Nat.cast_nonneg r)
  have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
  calc |(r : ℝ) + (k : ℝ) * lam|
      ≤ |(r : ℝ)| + |(k : ℝ) * lam| := abs_add_le _ _
    _ = (r : ℝ) + (k : ℝ) * |lam| := by rw [hr_abs, abs_mul, hk_abs]
/-- Convergent real exponential generating function of $\mathrm{LB}_{n, \lambda}^{(r)}(x)$ for
$\lambda \neq 0$ and $|\lambda t| < 1$. -/
theorem hasSum_degRLahBellPoly_div_factorial {lam t : ℝ} (hlam : lam ≠ 0) (ht : |lam * t| < 1)
    (r : ℕ) (x : ℝ) :
    HasSum (fun n : ℕ ↦ degRLahBellPoly lam r x n * (t ^ n / (n.factorial : ℝ)))
      (Real.exp (x / lam * (1 / (1 - lam * t) - 1)) *
        (1 / (1 - lam * t)) ^ ((r : ℝ) / lam)) := by
  let mu : ℝ := |lam|
  have hmu_ne : mu ≠ 0 := abs_ne_zero.mpr hlam
  have hmu_lt : |(mu * |t|)| < 1 := by simpa [mu, abs_mul] using ht
  let f : ℕ × ℕ → ℝ := fun p ↦
    x ^ p.1 * (degRLahNumber lam r p.2 p.1 * (t ^ p.2 / (p.2.factorial : ℝ)))
  let g : ℕ × ℕ → ℝ := fun p ↦
    |x| ^ p.1 * (degRLahNumber mu r p.2 p.1 * (|t| ^ p.2 / (p.2.factorial : ℝ)))
  have hg_nonneg : ∀ p : ℕ × ℕ, 0 ≤ g p := fun p ↦
    mul_nonneg (pow_nonneg (abs_nonneg x) _)
      (mul_nonneg (degRLahNumber_nonneg (abs_nonneg lam) r p.2 p.1)
        (div_nonneg (pow_nonneg (abs_nonneg t) _) (Nat.cast_nonneg _)))
  have hg_col : ∀ k : ℕ, HasSum (fun n ↦ g (k, n))
      (|x| ^ k * (1 / (k.factorial : ℝ) * (|t| / (1 - mu * |t|)) ^ k *
        (1 / (1 - mu * |t|)) ^ ((r : ℝ) / mu))) := fun k ↦
    (hasSum_degRLahNumber_div_factorial hmu_ne hmu_lt r k).mul_left (|x| ^ k)
  have hg_outer : HasSum (fun k : ℕ ↦ ∑' n, g (k, n))
      (Real.exp (|x| * (|t| / (1 - mu * |t|))) *
        (1 / (1 - mu * |t|)) ^ ((r : ℝ) / mu)) := by
    have hexp := NormedSpace.expSeries_div_hasSum_exp (|x| * (|t| / (1 - mu * |t|)))
    rw [← Real.exp_eq_exp_ℝ] at hexp
    refine (hexp.mul_right ((1 / (1 - mu * |t|)) ^ ((r : ℝ) / mu))).congr_fun fun k ↦ ?_
    rw [(hg_col k).tsum_eq, mul_pow]; ring
  have hg_sum : Summable g :=
    (summable_prod_of_nonneg hg_nonneg).mpr ⟨fun k ↦ (hg_col k).summable, hg_outer.summable⟩
  have hf_bound : ∀ p : ℕ × ℕ, ‖f p‖ ≤ g p := fun p ↦ by
    have hfac_abs : |(p.2.factorial : ℝ)| = (p.2.factorial : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_div, abs_pow, hfac_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (abs_degRLahNumber_le lam r p.2 p.1) (by positivity))
      (pow_nonneg (abs_nonneg x) _)
  have hf_sum : Summable f := Summable.of_norm_bounded hg_sum hf_bound
  have hf_col : ∀ k : ℕ, HasSum (fun n ↦ f (k, n))
      (x ^ k * (1 / (k.factorial : ℝ) * (t / (1 - lam * t)) ^ k *
        (1 / (1 - lam * t)) ^ ((r : ℝ) / lam))) := fun k ↦
    (hasSum_degRLahNumber_div_factorial hlam ht r k).mul_left (x ^ k)
  have hpos : 0 < 1 - lam * t := by linarith [(abs_lt.mp ht).2]
  have hfrac : 1 / (1 - lam * t) - 1 = lam * (t / (1 - lam * t)) := by
    have h1 : (1 / (1 - lam * t) - 1) * (1 - lam * t) = lam * t := by
      rw [sub_mul, one_div_mul_cancel hpos.ne', one_mul]; ring
    exact (eq_div_iff hpos.ne').mpr h1 |>.trans (mul_div_assoc lam t _)
  have hexp_arg : x * (t / (1 - lam * t)) = x / lam * (1 / (1 - lam * t) - 1) := by
    rw [hfrac]; calc x * (t / (1 - lam * t))
        = (x * lam / lam) * (t / (1 - lam * t)) := by rw [mul_div_cancel_right₀ x hlam]
      _ = x / lam * (lam * (t / (1 - lam * t))) := by ring
  have hf_outer : HasSum (fun k : ℕ ↦ ∑' n, f (k, n))
      (Real.exp (x / lam * (1 / (1 - lam * t) - 1)) *
        (1 / (1 - lam * t)) ^ ((r : ℝ) / lam)) := by
    have hexp := NormedSpace.expSeries_div_hasSum_exp (x * (t / (1 - lam * t)))
    rw [← Real.exp_eq_exp_ℝ] at hexp
    have hexp' : HasSum (fun k : ℕ ↦
        (x * (t / (1 - lam * t))) ^ k / (k.factorial : ℝ) *
          (1 / (1 - lam * t)) ^ ((r : ℝ) / lam))
        (Real.exp (x / lam * (1 / (1 - lam * t) - 1)) *
          (1 / (1 - lam * t)) ^ ((r : ℝ) / lam)) := by
      rw [← hexp_arg]; exact hexp.mul_right _
    refine hexp'.congr_fun fun k ↦ ?_
    rw [(hf_col k).tsum_eq, mul_pow]; ring
  have hrow : ∀ n : ℕ, ∑' k : ℕ, f (k, n) =
      degRLahBellPoly lam r x n * (t ^ n / (n.factorial : ℝ)) := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · rw [degRLahBellPoly_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [f]; ring
    · intro k hk; rw [Finset.mem_range, not_lt] at hk; dsimp only [f]
      rw [degRLahNumber_eq_zero_of_lt lam r (Nat.lt_of_succ_le hk), zero_mul, mul_zero]
  have hcomm : ∑' n : ℕ, ∑' k : ℕ, f (k, n) = ∑' k : ℕ, ∑' n : ℕ, f (k, n) :=
    hf_sum.tsum_comm' (fun k ↦ (hf_col k).summable) (fun n ↦ hf_sum.prod_symm.prod_factor n)
  have htarget : HasSum (fun n : ℕ ↦ ∑' k : ℕ, f (k, n))
      (Real.exp (x / lam * (1 / (1 - lam * t) - 1)) *
        (1 / (1 - lam * t)) ^ ((r : ℝ) / lam)) := by
    have hprod := (hf_sum.prod_symm.prod).hasSum
    simp only [Prod.swap_prod_mk] at hprod
    rw [hcomm, hf_outer.tsum_eq] at hprod; exact hprod
  exact htarget.congr_fun fun n ↦ (hrow n).symm
/-- `tsum` form of `hasSum_degRLahBellPoly_div_factorial` for $\lambda \neq 0$ and
$|\lambda t| < 1$. -/
theorem degRLahBellPoly_egf_tsum {lam t : ℝ} (hlam : lam ≠ 0) (ht : |lam * t| < 1) (r : ℕ)
    (x : ℝ) :
    Real.exp (x / lam * (1 / (1 - lam * t) - 1)) * (1 / (1 - lam * t)) ^ ((r : ℝ) / lam) =
      ∑' n : ℕ, degRLahBellPoly lam r x n * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_degRLahBellPoly_div_factorial hlam ht r x).tsum_eq.symm
private lemma degenerateDescFactorial_mul_natCast (lam : ℝ) (k j : ℕ) :
    degenerateDescFactorial lam (lam * (k : ℝ)) j = lam ^ j * (k.descFactorial j : ℝ) := by
  have h1 : degenerateDescFactorial (1 : ℝ) (k : ℝ) j = (k.descFactorial j : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [degenerateDescFactorial_succ, ih, mul_one]
      by_cases hjk : j ≤ k
      · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hjk, mul_comm]
      · have hlt : k < j := Nat.lt_of_not_ge hjk
        rw [Nat.descFactorial_of_lt hlt, Nat.descFactorial_of_lt (Nat.lt_succ_of_lt hlt)]; simp
  rw [← h1, pow_mul_degenerateDescFactorial, mul_one]
private lemma hasSum_descFactorial_div_factorial_mul_pow (j : ℕ) (u : ℝ) :
    HasSum (fun k : ℕ ↦ (k.descFactorial j : ℝ) / (k.factorial : ℝ) * u ^ k)
      (u ^ j * Real.exp u) := by
  rw [← hasSum_nat_add_iff' j]
  have hlow : ∑ k ∈ Finset.range j, (k.descFactorial j : ℝ) / (k.factorial : ℝ) * u ^ k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hk), Nat.cast_zero, zero_div, zero_mul]
  rw [hlow, sub_zero]
  have hexp := NormedSpace.expSeries_div_hasSum_exp u
  rw [← Real.exp_eq_exp_ℝ] at hexp
  refine (hexp.mul_left (u ^ j)).congr_fun fun m ↦ ?_
  have hfac : (m.factorial : ℝ) * ((m + j).descFactorial j : ℝ) = ((m + j).factorial : ℝ) := by
    have hnat := Nat.factorial_mul_descFactorial (Nat.le_add_left j m)
    rw [Nat.add_sub_cancel] at hnat; exact_mod_cast hnat
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hmj0 : ((m + j).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + j))
  rw [pow_add]; field_simp [hm0, hmj0]; linear_combination u ^ j * u ^ m * hfac
/-- Dobinski-like convergent series of $\mathrm{LB}_{n, \lambda}^{(r)}(x)$ for $\lambda \neq 0$. -/
theorem hasSum_degRLahBellPoly_dobinski {lam : ℝ} (hlam : lam ≠ 0) (r n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦
        (degenerateAscFactorial lam (lam * (k : ℝ) + (r : ℝ)) n / (k.factorial : ℝ)) *
          (x / lam) ^ k)
      (Real.exp (x / lam) * degRLahBellPoly lam r x n) := by
  have hsum : HasSum (fun k : ℕ ↦
      ∑ j ∈ Finset.range (n + 1),
        (degRLahNumber lam r n j * lam ^ j) *
          ((k.descFactorial j : ℝ) / (k.factorial : ℝ) * (x / lam) ^ k))
      (∑ j ∈ Finset.range (n + 1),
        (degRLahNumber lam r n j * lam ^ j) * ((x / lam) ^ j * Real.exp (x / lam))) :=
    hasSum_sum fun j _ ↦ (hasSum_descFactorial_div_factorial_mul_pow j (x / lam)).mul_left _
  have hlim : (∑ j ∈ Finset.range (n + 1),
      (degRLahNumber lam r n j * lam ^ j) * ((x / lam) ^ j * Real.exp (x / lam))) =
      Real.exp (x / lam) * degRLahBellPoly lam r x n := by
    rw [degRLahBellPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : lam ^ j * (x / lam) ^ j = x ^ j := by rw [← mul_pow, mul_div_cancel₀ x hlam]
    calc (degRLahNumber lam r n j * lam ^ j) * ((x / lam) ^ j * Real.exp (x / lam))
        = Real.exp (x / lam) * (degRLahNumber lam r n j * (lam ^ j * (x / lam) ^ j)) := by ring
      _ = Real.exp (x / lam) * (degRLahNumber lam r n j * x ^ j) := by rw [hpow]
  rw [hlim] at hsum; refine hsum.congr_fun fun k ↦ ?_
  rw [degenerateAscFactorial_add_natCast_eq_sum_degRLahNumber, Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [degenerateDescFactorial_mul_natCast]; ring
/-- Dobinski-like `tsum` formula of $\mathrm{LB}_{n, \lambda}^{(r)}(x)$ for $\lambda \neq 0$. -/
theorem degRLahBellPoly_eq_exp_neg_mul_tsum {lam : ℝ} (hlam : lam ≠ 0) (r n : ℕ) (x : ℝ) :
    degRLahBellPoly lam r x n =
      Real.exp (-(x / lam)) *
        ∑' k : ℕ, (degenerateAscFactorial lam (lam * (k : ℝ) + (r : ℝ)) n / (k.factorial : ℝ)) *
          (x / lam) ^ k := by
  rw [(hasSum_degRLahBellPoly_dobinski hlam r n x).tsum_eq, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]

end DegRLahBell

section SpiveyRecurrence

private lemma X_mul_derivative_X_pow {A : Type*} [CommRing A] (j : ℕ) :
    (Polynomial.X : A[X]) * Polynomial.derivative ((Polynomial.X : A[X]) ^ j) =
      Polynomial.C (j : A) * Polynomial.X ^ j := by
  cases j with
  | zero => simp
  | succ j => rw [Polynomial.derivative_X_pow, map_natCast]; push_cast; ring
/-- Polynomial differential recurrence
$\mathrm{LB}_{n + 1, \lambda}^{(r)}(X) = (X + r + n\lambda)\, \mathrm{LB}_{n, \lambda}^{(r)}(X) +
\lambda X \frac{\mathrm{d}}{\mathrm{d}X} \mathrm{LB}_{n, \lambda}^{(r)}(X)$ in $A[X]$. -/
theorem degRLahBellPolynomial_succ {A : Type*} [CommRing A] (lam : A) (r n : ℕ) :
    degRLahBellPolynomial A lam r (n + 1) =
      (Polynomial.X + Polynomial.C ((r : A) + (n : A) * lam)) *
          degRLahBellPolynomial A lam r n +
        Polynomial.C lam * Polynomial.X *
          Polynomial.derivative (degRLahBellPolynomial A lam r n) := by
  ext m; cases m with
  | zero =>
    simp only [coeff_degRLahBellPolynomial, degRLahNumber_succ_zero, Polynomial.coeff_add,
      add_mul, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul, zero_add, mul_assoc]; simp
  | succ k =>
    simp only [coeff_degRLahBellPolynomial, degRLahNumber_succ_succ, Polynomial.coeff_add,
      add_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, mul_assoc,
      Polynomial.coeff_derivative, coeff_degRLahBellPolynomial]; push_cast; ring
private noncomputable def degRLahBellOp {A : Type*} [CommRing A] (lam : A) (r : ℕ) (P : A[X]) :
    A[X] :=
  (Polynomial.X + Polynomial.C (r : A)) * P +
    Polynomial.C lam * Polynomial.X * Polynomial.derivative P
private lemma degRLahBellOp_add {A : Type*} [CommRing A] (lam : A) (r : ℕ) (P Q : A[X]) :
    degRLahBellOp lam r (P + Q) = degRLahBellOp lam r P + degRLahBellOp lam r Q := by
  simp only [degRLahBellOp, map_add]; ring
private lemma degRLahBellOp_sum {A : Type*} [CommRing A] (lam : A) (r : ℕ) {ι : Type*}
    (s : Finset ι) (f : ι → A[X]) :
    degRLahBellOp lam r (∑ i ∈ s, f i) = ∑ i ∈ s, degRLahBellOp lam r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [degRLahBellOp]
  | insert a s ha ih => simp [Finset.sum_insert ha, degRLahBellOp_add, ih]
private lemma degRLahBellOp_C_mul {A : Type*} [CommRing A] (lam : A) (r : ℕ) (c : A) (P : A[X]) :
    degRLahBellOp lam r (Polynomial.C c * P) = Polynomial.C c * degRLahBellOp lam r P := by
  simp only [degRLahBellOp, Polynomial.derivative_C_mul]; ring
private lemma degRLahBellOp_X_pow_mul {A : Type*} [CommRing A] (lam : A) (r j : ℕ) (Q : A[X]) :
    degRLahBellOp lam r (Polynomial.X ^ j * Q) =
      Polynomial.X ^ j * (degRLahBellOp lam r Q + Polynomial.C ((j : A) * lam) * Q) := by
  simp only [degRLahBellOp, Polynomial.derivative_mul]
  calc (Polynomial.X + Polynomial.C (r : A)) * (Polynomial.X ^ j * Q) +
        Polynomial.C lam * Polynomial.X *
          (Polynomial.derivative (Polynomial.X ^ j) * Q +
            Polynomial.X ^ j * Polynomial.derivative Q)
      = Polynomial.X ^ j * ((Polynomial.X + Polynomial.C (r : A)) * Q +
          Polynomial.C lam * Polynomial.X * Polynomial.derivative Q) +
          Polynomial.C lam * (Polynomial.X * Polynomial.derivative (Polynomial.X ^ j)) * Q := by
        ring
    _ = Polynomial.X ^ j * ((Polynomial.X + Polynomial.C (r : A)) * Q +
          Polynomial.C lam * Polynomial.X * Polynomial.derivative Q +
          Polynomial.C ((j : A) * lam) * Q) := by rw [X_mul_derivative_X_pow, map_mul]; ring
/-- Spivey-type polynomial addition identity in $A[X]$. -/
theorem degRLahBellPolynomial_add {A : Type*} [CommRing A] (lam : A) (r m n : ℕ) :
    degRLahBellPolynomial A lam r (n + m) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : A) * degRLahNumber lam r m j *
            ((m + j).ascFactorial (n - k) : A) * lam ^ (n - k)) *
          Polynomial.X ^ j * degRLahBellPolynomial A lam r k := by
  induction n with
  | zero => simp [degRLahBellPolynomial_def]
  | succ n ih =>
    have hrec : ∀ l : ℕ, degRLahBellPolynomial A lam r (l + 1) =
        degRLahBellOp lam r (degRLahBellPolynomial A lam r l) +
          Polynomial.C ((l : A) * lam) * degRLahBellPolynomial A lam r l := fun l ↦ by
      rw [degRLahBellPolynomial_succ, degRLahBellOp]; simp only [map_add]; ring
    rw [Nat.succ_add, hrec (n + m), ih, degRLahBellOp_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [degRLahBellOp_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    let w : ℕ → ℕ → A := fun N k ↦
      (N.choose k : A) * degRLahNumber lam r m j *
        ((m + j).ascFactorial (N - k) : A) * lam ^ (N - k)
    have hterm : ∀ k ∈ Finset.range (n + 1),
        degRLahBellOp lam r (Polynomial.C (w n k) * Polynomial.X ^ j *
            degRLahBellPolynomial A lam r k) +
          Polynomial.C (((n + m : ℕ) : A) * lam) *
            (Polynomial.C (w n k) * Polynomial.X ^ j * degRLahBellPolynomial A lam r k) =
        Polynomial.C (w n k) * Polynomial.X ^ j * degRLahBellPolynomial A lam r (k + 1) +
          Polynomial.C ((n.choose k : A) * degRLahNumber lam r m j *
              ((m + j).ascFactorial (n + 1 - k) : A) * lam ^ (n + 1 - k)) *
            Polynomial.X ^ j * degRLahBellPolynomial A lam r k := fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hop : degRLahBellOp lam r (degRLahBellPolynomial A lam r k) =
          degRLahBellPolynomial A lam r (k + 1) -
            Polynomial.C ((k : A) * lam) * degRLahBellPolynomial A lam r k := by
        rw [hrec k]; abel
      rw [mul_assoc (Polynomial.C (w n k)), degRLahBellOp_C_mul, degRLahBellOp_X_pow_mul, hop]
      have hasc : ((m + j).ascFactorial (n + 1 - k) : A) * lam ^ (n + 1 - k) =
          ((m + j).ascFactorial (n - k) : A) * lam ^ (n - k) *
            ((((n + m : ℕ) : A) + (j : A) - (k : A)) * lam) := by
        rw [show n + 1 - k = (n - k) + 1 by omega, Nat.ascFactorial_succ, pow_succ, Nat.cast_mul]
        have hcast : ((m + j + (n - k) : ℕ) : A) = ((n + m : ℕ) : A) + (j : A) - (k : A) := by
          push_cast [Nat.cast_sub hkn]; ring
        rw [hcast]; ring
      dsimp only [w]
      have hc : Polynomial.C ((n.choose k : A) * degRLahNumber lam r m j *
            ((m + j).ascFactorial (n + 1 - k) : A) * lam ^ (n + 1 - k)) =
          Polynomial.C ((n.choose k : A) * degRLahNumber lam r m j *
            ((m + j).ascFactorial (n - k) : A) * lam ^ (n - k)) *
            (Polynomial.C (((n + m : ℕ) : A) * lam) + Polynomial.C ((j : A) * lam) -
              Polynomial.C ((k : A) * lam)) := by
        rw [← map_add, ← map_sub, ← map_mul]; congr 1
        linear_combination (n.choose k : A) * degRLahNumber lam r m j * hasc
      rw [hc]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      Finset.sum_range_succ _ n, Finset.sum_range_succ' _ n,
      Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ' _ n]
    simp only [w, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Nat.ascFactorial_zero,
      pow_zero, mul_one, Nat.choose_zero_right, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have hmid :
        (∑ k ∈ Finset.range n,
          Polynomial.C ((n.choose k : A) * degRLahNumber lam r m j *
              ((m + j).ascFactorial (n - k) : A) * lam ^ (n - k)) *
            Polynomial.X ^ j * degRLahBellPolynomial A lam r (k + 1)) +
        (∑ k ∈ Finset.range n,
          Polynomial.C ((n.choose (k + 1) : A) * degRLahNumber lam r m j *
              ((m + j).ascFactorial (n - k) : A) * lam ^ (n - k)) *
            Polynomial.X ^ j * degRLahBellPolynomial A lam r (k + 1)) =
        ∑ k ∈ Finset.range n,
          Polynomial.C (((n + 1).choose (k + 1) : A) * degRLahNumber lam r m j *
              ((m + j).ascFactorial (n - k) : A) * lam ^ (n - k)) *
            Polynomial.X ^ j * degRLahBellPolynomial A lam r (k + 1) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; simp only [add_mul, map_add]
    linear_combination hmid
/-- Spivey's type recurrence relation for the $\lambda$-analogue of $r$-Lah-Bell polynomials:
$\mathrm{LB}_{n + m, \lambda}^{(r)}(t) =
\sum_{j=0}^{m} \sum_{k=0}^{n} \binom{n}{k} L_\lambda^r(m, j) \langle m + j \rangle_{n - k}
t^j \lambda^{n - k} \mathrm{LB}_{k, \lambda}^{(r)}(t)$. -/
theorem degRLahBellPoly_add {A : Type*} [CommRing A] (lam : A) (r : ℕ) (t : A) (m n : ℕ) :
    degRLahBellPoly lam r t (n + m) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        (n.choose k : A) * degRLahNumber lam r m j * ((m + j).ascFactorial (n - k) : A) *
          t ^ j * lam ^ (n - k) * degRLahBellPoly lam r t k := by
  have h := congrArg (Polynomial.eval t) (degRLahBellPolynomial_add lam r m n)
  simp only [eval_degRLahBellPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at h
  rw [h]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Rising-Pochhammer formulation of Spivey's type recurrence using `ascPochhammer` at $m + j$. -/
theorem degRLahBellPoly_add_ascPochhammer {A : Type*} [CommRing A] (lam : A) (r : ℕ) (t : A)
    (m n : ℕ) :
    degRLahBellPoly lam r t (n + m) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        (n.choose k : A) * degRLahNumber lam r m j *
          (ascPochhammer A (n - k)).eval ((m + j : ℕ) : A) *
          t ^ j * lam ^ (n - k) * degRLahBellPoly lam r t k := by
  rw [degRLahBellPoly_add]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [ascPochhammer_nat_eq_natCast_ascFactorial]
/-- Spivey's type recurrence relation for the $\lambda$-analogue of $r$-Lah-Bell numbers. -/
theorem degRLahBellNumber_add {A : Type*} [CommRing A] (lam : A) (r m n : ℕ) :
    degRLahBellNumber lam r (n + m) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        (n.choose k : A) * degRLahNumber lam r m j * ((m + j).ascFactorial (n - k) : A) *
          lam ^ (n - k) * degRLahBellNumber lam r k := by
  have h := degRLahBellPoly_add lam r 1 m n; simp only [one_pow, mul_one] at h; exact h
/-- Bivariate formal exponential generating series in `PowerSeries (PowerSeries R)`. -/
noncomputable def degRLahBellBivariateSeries {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R)
    (r : ℕ) (t : R) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun m ↦
    (m.factorial : ℚ)⁻¹ •
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • degRLahBellPoly lam r t (n + m)
/-- Unfolding identity for `degRLahBellBivariateSeries`. -/
theorem degRLahBellBivariateSeries_def {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (r : ℕ)
    (t : R) :
    degRLahBellBivariateSeries lam r t =
      PowerSeries.mk fun m ↦
        (m.factorial : ℚ)⁻¹ •
          PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • degRLahBellPoly lam r t (n + m) := rfl
@[simp, grind =] theorem coeff_degRLahBellBivariateSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (r : ℕ) (t : R) (m n : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff m (degRLahBellBivariateSeries lam r t)) =
      ((m.factorial : ℚ)⁻¹ * (n.factorial : ℚ)⁻¹) • degRLahBellPoly lam r t (n + m) := by
  simp [degRLahBellBivariateSeries_def, smul_smul]
private lemma coeff_iterate_derivative {R : Type*} [CommRing R] (m : ℕ) (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.derivative (R := R))^[m] f) =
      ((n + m).descFactorial m : R) * PowerSeries.coeff (n + m) f := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have hdesc : (n + (m + 1)).descFactorial (m + 1) =
        (n + 1) * (n + (m + 1)).descFactorial m := by
      have h1 := Nat.factorial_mul_descFactorial (Nat.le_add_left (m + 1) n)
      have h2 := Nat.factorial_mul_descFactorial (Nat.le_add_left m (n + 1))
      rw [Nat.add_sub_cancel] at h1 h2; rw [show n + 1 + m = n + (m + 1) by omega] at h2
      refine Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) ?_
      calc n.factorial * (n + (m + 1)).descFactorial (m + 1)
          = (n + (m + 1)).factorial := h1
        _ = (n + 1).factorial * (n + (m + 1)).descFactorial m := h2.symm
        _ = n.factorial * ((n + 1) * (n + (m + 1)).descFactorial m) := by
            rw [Nat.factorial_succ]; ring
    rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ih (n + 1),
      show n + 1 + m = n + (m + 1) by omega, hdesc]; push_cast; ring
/-- Bivariate Taylor-shift derivative identity in `PowerSeries (PowerSeries R)`. -/
theorem degRLahBellBivariateSeries_eq_taylor_shift {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (r : ℕ) (t : R) :
    degRLahBellBivariateSeries lam r t =
      PowerSeries.mk fun m ↦
        (m.factorial : ℚ)⁻¹ •
          ((PowerSeries.derivative (R := R))^[m] (degRLahBellSeries lam r t)) := by
  ext m n; rw [coeff_degRLahBellBivariateSeries, PowerSeries.coeff_mk, PowerSeries.coeff_smul,
    coeff_iterate_derivative, coeff_degRLahBellSeries]
  have hdesc : ((n + m).descFactorial m : ℚ) * ((n + m).factorial : ℚ)⁻¹ =
      (n.factorial : ℚ)⁻¹ := by
    have hfac : (n.factorial : ℚ) * ((n + m).descFactorial m : ℚ) = ((n + m).factorial : ℚ) := by
      have hnat := Nat.factorial_mul_descFactorial (Nat.le_add_left m n)
      rw [Nat.add_sub_cancel] at hnat; exact_mod_cast hnat
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hnm0 : ((n + m).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + m))
    field_simp [hn0, hnm0]; linarith
  have hq : algebraMap ℚ R ((m.factorial : ℚ)⁻¹ * (n.factorial : ℚ)⁻¹) =
      algebraMap ℚ R (m.factorial : ℚ)⁻¹ *
        (((n + m).descFactorial m : R) * algebraMap ℚ R ((n + m).factorial : ℚ)⁻¹) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul, hdesc]
  simp only [Algebra.smul_def, hq]; ring
/-- Bivariate formal power-series factorization
$B(X, Y) = G(X) \cdot G_{C(\lambda), r, C(t) W}(W Y)$ in `PowerSeries (PowerSeries R)`. -/
theorem degRLahBellBivariateSeries_eq_mul_rescale {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (r : ℕ) (t : R) :
    degRLahBellBivariateSeries lam r t =
      PowerSeries.C (degRLahBellSeries lam r t) *
        PowerSeries.rescale (PowerSeries.degExp (-lam) lam)
          (degRLahBellSeries (PowerSeries.C lam) r
            (PowerSeries.C t * PowerSeries.degExp (-lam) lam)) := by
  let W : R⟦X⟧ := PowerSeries.degExp (-lam) lam
  have hW_pow_coeff : ∀ d l : ℕ,
      PowerSeries.coeff l (W ^ d) =
        (l.factorial : ℚ)⁻¹ • ((d.ascFactorial l : R) * lam ^ l) := by
    intro d l
    rw [(degExp_neg_natCast_mul_self lam d).symm, PowerSeries.coeff_degExp,
      ← degenerateAscFactorial_eq_degenerateDescFactorial_neg]
    congr 1; rw [degenerateAscFactorial_def]
    have hprod : ∏ k ∈ Finset.range l, ((d : R) * lam + (k : R) * lam) =
        (∏ k ∈ Finset.range l, ((d : R) + (k : R))) * lam ^ l := by
      have hcard : ∏ _k ∈ Finset.range l, lam = lam ^ l := by simp
      rw [← hcard, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
    have hasc : ∏ k ∈ Finset.range l, ((d : R) + (k : R)) = (d.ascFactorial l : R) := by
      clear hprod; induction l with
      | zero => simp
      | succ l ih =>
        rw [Finset.prod_range_succ, ih, Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add,
          mul_comm]
    rw [hprod, hasc]
  ext m n; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, coeff_degRLahBellSeries,
    coeff_degRLahBellBivariateSeries]
  have hpoly : degRLahBellPoly (PowerSeries.C lam) r (PowerSeries.C t * W) m =
      ∑ j ∈ Finset.range (m + 1), PowerSeries.C (degRLahNumber lam r m j * t ^ j) * W ^ j := by
    rw [degRLahBellPoly_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← RingHom.map_degRLahNumber PowerSeries.C lam r m j, mul_pow, ← map_pow, ← mul_assoc,
      ← map_mul]
  rw [hpoly]
  have hdist : degRLahBellSeries lam r t *
      (W ^ m * ((m.factorial : ℚ)⁻¹ •
        ∑ j ∈ Finset.range (m + 1), PowerSeries.C (degRLahNumber lam r m j * t ^ j) * W ^ j)) =
      (m.factorial : ℚ)⁻¹ •
        ∑ j ∈ Finset.range (m + 1),
          PowerSeries.C (degRLahNumber lam r m j * t ^ j) *
            (W ^ (m + j) * degRLahBellSeries lam r t) := by
    rw [mul_smul_comm, mul_smul_comm]; congr 1; rw [← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
  rw [hdist, PowerSeries.coeff_smul, map_sum, degRLahBellPoly_add, ← smul_smul, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, Finset.smul_sum]
  rw [(Finset.sum_range_reflect (fun l ↦
    degRLahNumber lam r m j * t ^ j *
      (PowerSeries.coeff l (W ^ (m + j)) *
        PowerSeries.coeff (n - l) (degRLahBellSeries lam r t))) (n + 1)).symm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hkn,
    hW_pow_coeff (m + j) (n - k), coeff_degRLahBellSeries]
  have hinv := inv_factorial_mul_inv_factorial_eq_choose hkn
  simp only [Algebra.smul_def]
  have hq : algebraMap ℚ R ((n - k).factorial : ℚ)⁻¹ * algebraMap ℚ R (k.factorial : ℚ)⁻¹ =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.choose k : R) := by
    rw [mul_comm, ← map_mul, hinv, map_mul, map_natCast]
  linear_combination
    degRLahNumber lam r m j * t ^ j * ((m + j).ascFactorial (n - k) : R) * lam ^ (n - k) *
      degRLahBellPoly lam r t k * hq.symm
private lemma coeff_C_mul_X_mul_pow_of_lt {S : Type*} [CommRing S] (c : S) (H : S⟦X⟧) {m k : ℕ}
    (hlt : m < k) : PowerSeries.coeff m ((PowerSeries.C c * PowerSeries.X * H) ^ k) = 0 := by
  rw [mul_assoc, mul_pow, mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt), mul_zero]
private lemma rescale_subst_C_mul_X_mul {S : Type*} [CommRing S] (W c : S) (F H : S⟦X⟧) :
    PowerSeries.rescale W (F.subst (PowerSeries.C c * PowerSeries.X * H)) =
      F.subst (PowerSeries.C (c * W) * PowerSeries.X * PowerSeries.rescale W H) := by
  let u1 : S⟦X⟧ := PowerSeries.C c * PowerSeries.X * H
  let u2 : S⟦X⟧ := PowerSeries.C (c * W) * PowerSeries.X * PowerSeries.rescale W H
  have hu1 : PowerSeries.HasSubst u1 := PowerSeries.HasSubst.of_constantCoeff_zero' (by
    dsimp only [u1]; rw [map_mul, map_mul, PowerSeries.constantCoeff_X, mul_zero, zero_mul])
  have hu2 : PowerSeries.HasSubst u2 := PowerSeries.HasSubst.of_constantCoeff_zero' (by
    dsimp only [u2]; rw [map_mul, map_mul, PowerSeries.constantCoeff_X, mul_zero, zero_mul])
  have hpow : ∀ k : ℕ, PowerSeries.rescale W (u1 ^ k) = u2 ^ k := by
    intro k; rw [map_pow]; congr 1; ext m; dsimp only [u1, u2]
    rw [PowerSeries.coeff_rescale, mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul]
    cases m with
    | zero => rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul]; simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale,
        pow_succ]; ring
  ext m; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_subst' hu1, PowerSeries.coeff_subst' hu2]
  have hsupp1 : (fun k : ℕ ↦ PowerSeries.coeff k F • PowerSeries.coeff m (u1 ^ k)).support ⊆
      (Finset.range (m + 1) : Set ℕ) := by
    intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]
    by_contra hmk
    exact hk (by rw [coeff_C_mul_X_mul_pow_of_lt c H (by omega), smul_zero])
  have hsupp2 : (fun k : ℕ ↦ PowerSeries.coeff k F • PowerSeries.coeff m (u2 ^ k)).support ⊆
      (Finset.range (m + 1) : Set ℕ) := by
    intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]
    by_contra hmk
    exact hk (by rw [coeff_C_mul_X_mul_pow_of_lt (c * W) _ (by omega), smul_zero])
  rw [finsum_eq_sum_of_support_subset _ hsupp1, finsum_eq_sum_of_support_subset _ hsupp2,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hpow k, PowerSeries.coeff_rescale, smul_eq_mul, smul_eq_mul]; ring
/-- Explicit exponential-substitution bivariate factorization in `PowerSeries (PowerSeries R)`. -/
theorem degRLahBellBivariateSeries_eq_mul_subst {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R)
    (r : ℕ) (t : R) :
    degRLahBellBivariateSeries lam r t =
      PowerSeries.C (degRLahBellSeries lam r t) *
        ((PowerSeries.exp (PowerSeries R)).subst
          (PowerSeries.C (PowerSeries.C t * (PowerSeries.degExp (-lam) lam) ^ 2) *
            PowerSeries.X *
            PowerSeries.degExp (-(PowerSeries.C lam * PowerSeries.degExp (-lam) lam))
              (PowerSeries.C lam * PowerSeries.degExp (-lam) lam)) *
          PowerSeries.degExp (-(PowerSeries.C lam * PowerSeries.degExp (-lam) lam))
            ((r : PowerSeries R) * PowerSeries.degExp (-lam) lam)) := by
  let W : R⟦X⟧ := PowerSeries.degExp (-lam) lam
  rw [degRLahBellBivariateSeries_eq_mul_rescale,
    ← degRLahBellPoly_egf_formal (PowerSeries.C lam) r (PowerSeries.C t * W), map_mul]
  congr 1
  have hscale_degExp : ∀ a b : R⟦X⟧,
      PowerSeries.rescale W (PowerSeries.degExp a b) = PowerSeries.degExp (W * a) (W * b) := by
    intro a b; ext m
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_degExp, PowerSeries.coeff_degExp,
      Algebra.smul_def, Algebra.smul_def, ← mul_assoc, mul_comm (W ^ m), mul_assoc,
      pow_mul_degenerateDescFactorial]
  congr 1
  · rw [rescale_subst_C_mul_X_mul, hscale_degExp, mul_assoc (PowerSeries.C t) W W, ← sq,
      mul_neg, mul_comm W (PowerSeries.C lam)]
  · rw [hscale_degExp, mul_neg, mul_comm W (PowerSeries.C lam), mul_comm W (r : R⟦X⟧)]

end SpiveyRecurrence

section Witnesses

/-- Explicit quadratic evaluation $\mathrm{LB}_{2, 2}^{(1)}(t) = 3 + 6t + t^2$ over $\mathbb{Q}$. -/
theorem degRLahBellPoly_two_one_two (t : ℚ) :
    degRLahBellPoly (2 : ℚ) 1 t 2 = 3 + 6 * t + t ^ 2 := by
  rw [degRLahBellPoly_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [degRLahNumber_succ_succ, degRLahNumber_succ_zero, degRLahNumber_zero_zero,
    degRLahNumber_zero_succ]
/-- Non-vacuity and guard-sharpness witness:
1. Explicit quadratic evaluation $\mathrm{LB}_{2, 2}^{(1)}(t) = 3 + 6t + t^2$ on $\mathbb{Q}$.
2. Strict separation $\mathrm{LB}_{2, 2}^{(1)} = 10 \neq 4 = \mathrm{LB}_{2, 0}^{(1)}$.
3. Divergence of the exponential generating series of $L_\lambda^r(n, k)$ at $|\lambda t| = 1$
   ($\lambda = 1, t = 1, r = 1, k = 0$), showing sharpness of $|\lambda t| < 1$. -/
theorem exists_degRLahBell_witness_and_sharpness :
    (∀ t : ℚ, degRLahBellPoly (2 : ℚ) 1 t 2 = 3 + 6 * t + t ^ 2) ∧
      degRLahBellNumber (2 : ℚ) 1 2 = 10 ∧
      degRLahBellNumber (0 : ℚ) 1 2 = 4 ∧
      degRLahBellNumber (2 : ℚ) 1 2 ≠ degRLahBellNumber (0 : ℚ) 1 2 ∧
      ¬ Summable (fun n : ℕ ↦
          degRLahNumber (1 : ℝ) 1 n 0 * ((1 : ℝ) ^ n / (n.factorial : ℝ))) := by
  have hnum2 : degRLahBellNumber (2 : ℚ) 1 2 = 10 := by
    rw [degRLahBellNumber_def, degRLahBellPoly_two_one_two]; norm_num
  have hnum0 : degRLahBellNumber (0 : ℚ) 1 2 = 4 := by
    rw [degRLahBellNumber_def, degRLahBellPoly_zero_left]; norm_num
  refine ⟨degRLahBellPoly_two_one_two, hnum2, hnum0, by rw [hnum2, hnum0]; norm_num, ?_⟩
  have hconst : (fun n : ℕ ↦
      degRLahNumber (1 : ℝ) 1 n 0 * ((1 : ℝ) ^ n / (n.factorial : ℝ))) = fun _ ↦ (1 : ℝ) := by
    funext n; rw [degRLahNumber_zero_right, Nat.cast_one]
    have hfac : degenerateAscFactorial (1 : ℝ) 1 n = (n.factorial : ℝ) := by
      rw [degenerateAscFactorial_self, one_pow, mul_one]
    have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hfac, one_pow, mul_div_cancel₀ _ hn0]
  rw [hconst]
  exact fun hs ↦ zero_ne_one (tendsto_nhds_unique hs.tendsto_atTop_zero tendsto_const_nhds)

end Witnesses

end Papers.arxiv_2503_10124
