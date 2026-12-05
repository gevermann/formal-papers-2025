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

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import PaperLib.RingTheory.WeylAlgebra.Hypergeometric
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Lah-Bell Polynomials, Differential Operators, and Spivey-Type Recurrence Relations

This module formalizes under standard Lean axioms the operator calculus and generating-function
identities for unsigned Lah numbers, Lah-Bell numbers, and Lah-Bell polynomials developed in the
first half of Taekyun Kim and Dae San Kim, *Spivey's type recurrence relation for Lah-Bell
polynomials* (`arXiv:2503.10124v1`).

## Main declarations

- `Papers.arxiv_2503_10124.lahNumber_eq_choose_mul_ascFactorial`,
  `Papers.arxiv_2503_10124.lahPow`, `Papers.arxiv_2503_10124.lahPow_eq_inv_factorial_smul_pow`,
  `Papers.arxiv_2503_10124.hasSum_lahNumber_div_factorial`,
  `Papers.arxiv_2503_10124.lahNumber_egf_tsum`: closed rising-factorial formula, formal
  exponential generating series in `R⟦X⟧`, and convergent real exponential generating series for
  unsigned Lah numbers `Nat.lahNumber`.
- `Papers.arxiv_2503_10124.lahBellNumber`, `Papers.arxiv_2503_10124.lahBellPoly`,
  `Papers.arxiv_2503_10124.lahBellPolynomial`: Lah-Bell numbers $\mathrm{LB}_n$, evaluated
  Lah-Bell polynomials $\mathrm{LB}_n(x)$, and formal polynomials $\mathrm{LB}_n(X) \in R[X]$.
- `Papers.arxiv_2503_10124.subst_exp_lahBellPoly`,
  `Papers.arxiv_2503_10124.hasSum_lahBellPoly_div_factorial`,
  `Papers.arxiv_2503_10124.lahBellPoly_egf_tsum`,
  `Papers.arxiv_2503_10124.hasSum_lahBellPoly_dobinski`,
  `Papers.arxiv_2503_10124.lahBellPoly_eq_exp_neg_mul_tsum`: formal and convergent real
  exponential generating functions and the Dobinski-like series formula for $\mathrm{LB}_n(x)$.
- `Papers.arxiv_2503_10124.smoothFunctions`, `Papers.arxiv_2503_10124.mulXOp`,
  `Papers.arxiv_2503_10124.derivOp`, `Papers.arxiv_2503_10124.eulerOp`,
  `Papers.arxiv_2503_10124.isWeylPair_mulXOp_derivOp`,
  `Papers.arxiv_2503_10124.derivOp_mul_mulXOp_pow_sub`,
  `Papers.arxiv_2503_10124.eulerOp_mul_mulXOp_pow`: smooth functions $C^\infty(\mathbb{R},
  \mathbb{R})$ and operators $X$, $D$, $XD$ satisfying $DX - XD = 1$.
- `Papers.arxiv_2503_10124.aeval_ascPochhammer_eulerOp_eq_sum_lahNumber`,
  `Papers.arxiv_2503_10124.inv_exp_mul_aeval_ascPochhammer_eulerOp_expSmooth`,
  `Papers.arxiv_2503_10124.ascPochhammer_aeval_add`,
  `Papers.arxiv_2503_10124.multichoose_add_eq_sum`,
  `Papers.arxiv_2503_10124.aeval_ascPochhammer_eulerOp_add`,
  `Papers.arxiv_2503_10124.lahBellPoly_add_real`,
  `Papers.arxiv_2503_10124.lahBellPolynomial_add`, `Papers.arxiv_2503_10124.lahBellPoly_add`,
  `Papers.arxiv_2503_10124.lahBellNumber_add`: normal-ordering, operational formula,
  Chu--Vandermonde identities, and Spivey-type recurrence relations for Lah-Bell polynomials and
  numbers.

## Source correspondence

Source file: `main.tex`, Section 1 and Section 2 (lines 83--235):

- Equations `(1)`--`(5)` (`\label{1}`--`\label{5}`) ↔
  `ascPochhammer_eq_sum_lahNumber_descPochhammer`, `Nat.factorial_mul_lahNumber`,
  `ascPochhammer_eval_eq_sum_lahNumber_descPochhammer`, `lahNumber_eq_choose_mul_ascFactorial`,
  `lahNumber_eq_div_factorial_mul_choose`, `hasSum_choose_add_sub_one_mul_pow`,
  `hasSum_multichoose_mul_pow`, `hasSum_ascPochhammer_div_factorial`,
  `hasSum_sum_lahNumber_descPochhammer_div_factorial`, `one_div_one_sub_rpow_eq_tsum_ascPochhammer`,
  `subst_binomialSeries_X_mul_invUnitsSub`, `hasSum_descPochhammer_mul_div_one_sub_pow`,
  `one_div_one_sub_rpow_eq_tsum_descPochhammer`, `lahPow_eq_inv_factorial_smul_pow`,
  `mk_lahNumber_div_factorial_eq`, `hasSum_lahNumber_div_factorial_add`, `lahNumber_egf_tsum_add`,
  `hasSum_lahNumber_div_factorial`, `lahNumber_egf_tsum`.
- Equations `(6)`--`(8)` (`\label{6}`--`\label{8}`) ↔ `lahBellNumber`, `lahBellPoly`,
  `lahBellPolynomial`, `subst_exp_lahBellPoly`, `hasSum_lahBellPoly_div_factorial`,
  `lahBellPoly_egf_tsum`, `hasSum_lahBellPoly_dobinski`, `lahBellPoly_eq_exp_neg_mul_tsum`,
  `lahBellPoly_eq_exp_neg_mul_tsum_ascPochhammer`.
- Equations `(9)`--`(11)` (`\label{9}`--`\label{11}`) ↔ `mulXOp`, `derivOp`, `eulerOp`,
  `derivOp_mul_mulXOp_sub_mulXOp_mul_derivOp`, `isWeylPair_mulXOp_derivOp`,
  `derivOp_mul_mulXOp_pow_sub`, `eulerOp_mul_mulXOp_pow`, `aeval_eulerOp_add_mul_mulXOp_pow`,
  `aeval_eulerOp_add_algebraMap_mul_mulXOp_pow`, `aeval_eulerOp_mul_mulXOp_pow`,
  `mulXOp_pow_mul_derivOp_pow_eq_aeval_descPochhammer`.
- Equations `(12)`--`(14)` and Theorem 2.1 (`\label{12}`--`\label{14}`) ↔
  `aeval_eulerOp_add_algebraMap_monomialSmooth`, `aeval_ascPochhammer_eulerOp_monomialSmooth`,
  `aeval_ascPochhammer_eulerOp_monomialSmooth_eq_sum`,
  `aeval_ascPochhammer_eulerOp_eq_sum_lahNumber`,
  `inv_exp_mul_aeval_ascPochhammer_eulerOp_expSmooth`.
- Equations `(15)`--`(21)` and Theorem 2.2 (`\label{15}`--`\label{21}`) ↔
  `ascPochhammer_aeval_add`, `ascPochhammer_eval_add`, `multichoose_add_eq_sum`,
  `choose_add_add_sub_one_eq_sum`, `aeval_ascPochhammer_add_eq_mul`,
  `aeval_ascPochhammer_eulerOp_add_eq_mul`,
  `aeval_ascPochhammer_eulerOp_add_natCast_mul_mulXOp_pow`, `aeval_ascPochhammer_eulerOp_add`,
  `lahBellPoly_add_real`, `lahBellPolynomial_add`, `lahBellPoly_add`, `lahBellNumber_add`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Polynomial
open scoped ContDiff

namespace Papers.arxiv_2503_10124

/-! ### Unsigned Lah number closed forms and generating series -/

/-- Evaluation of $X^{\overline{n}}$ in the falling Pochhammer basis over any ring $R$:
$x^{\overline{n}} = \sum_{k=0}^{n} L(n, k)\, x^{\underline{k}}$. -/
theorem ascPochhammer_eval_eq_sum_lahNumber_descPochhammer {R : Type*} [Ring R] (n : ℕ) (x : R) :
    (ascPochhammer R n).eval x =
      ∑ k ∈ Finset.range (n + 1), (Nat.lahNumber n k : R) * (descPochhammer R k).eval x := by
  have h := congrArg (Polynomial.eval x) (ascPochhammer_eq_sum_lahNumber_descPochhammer R n)
  simpa [Polynomial.eval_finsetSum] using h

/-- Closed rising-factorial formula $L(n, k) = \binom{n}{k} \langle k \rangle_{n - k}$ holding
unconditionally for all $n, k \in \mathbb{N}$. -/
theorem lahNumber_eq_choose_mul_ascFactorial (n k : ℕ) :
    Nat.lahNumber n k = n.choose k * k.ascFactorial (n - k) := by
  rcases n with _ | m
  · rcases k with _ | j <;> simp
  · rcases k with _ | j
    · rw [Nat.lahNumber_succ_zero, Nat.choose_zero_right, one_mul, Nat.sub_zero,
        ← ascPochhammer_nat_eq_ascFactorial, ascPochhammer_ne_zero_eval_zero ℕ (Nat.succ_ne_zero m)]
    · by_cases hjm : j ≤ m
      · rw [Nat.succ_sub_succ_eq_sub]
        have hasc : (j + 1).ascFactorial (m - j) = m.choose j * (m - j).factorial := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos j)
          calc
            j.factorial * (j + 1).ascFactorial (m - j)
                = (j + (m - j)).factorial := Nat.factorial_mul_ascFactorial j (m - j)
            _ = m.factorial := by rw [Nat.add_sub_of_le hjm]
            _ = m.choose j * j.factorial * (m - j).factorial :=
                (Nat.choose_mul_factorial_mul_factorial hjm).symm
            _ = j.factorial * (m.choose j * (m - j).factorial) := by ring
        apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (j + 1))
        calc
          (j + 1).factorial * Nat.lahNumber (m + 1) (j + 1)
              = (m + 1).factorial * m.choose j := Nat.factorial_succ_mul_lahNumber_succ m j
          _ = ((m + 1).choose (j + 1) * (j + 1).factorial * (m - j).factorial) * m.choose j := by
                have hch := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hjm)
                rw [Nat.succ_sub_succ_eq_sub] at hch
                rw [← hch]
          _ = (j + 1).factorial * ((m + 1).choose (j + 1) * (m.choose j * (m - j).factorial)) := by
                ring
          _ = (j + 1).factorial * ((m + 1).choose (j + 1) * (j + 1).ascFactorial (m - j)) := by
                rw [hasc]
      · have hlt : m + 1 < j + 1 := Nat.succ_lt_succ (Nat.lt_of_not_ge hjm)
        rw [Nat.lahNumber_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hlt, zero_mul]

/-- Divided factorial-binomial formula $L(n, k) = \frac{n!}{k!} \binom{n - 1}{k - 1}$ in any
characteristic-zero division ring $K$ for $n \ge 1$ and $k \ge 1$. -/
theorem lahNumber_eq_div_factorial_mul_choose (K : Type*) [DivisionRing K] [CharZero K]
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (Nat.lahNumber n k : K) =
      (n.factorial : K) / (k.factorial : K) * ((n - 1).choose (k - 1) : K) := by
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnat : (k.factorial : K) * (Nat.lahNumber n k : K) =
      (n.factorial : K) * ((n - 1).choose (k - 1) : K) := by
    exact_mod_cast Nat.factorial_mul_lahNumber hn hk
  calc
    (Nat.lahNumber n k : K)
        = ((k.factorial : K)⁻¹ * (k.factorial : K)) * (Nat.lahNumber n k : K) := by
          rw [inv_mul_cancel₀ hk0, one_mul]
    _ = (k.factorial : K)⁻¹ * ((n.factorial : K) * ((n - 1).choose (k - 1) : K)) := by
          rw [mul_assoc, hnat]
    _ = (n.factorial : K) / (k.factorial : K) * ((n - 1).choose (k - 1) : K) := by
          rw [← mul_assoc, (Nat.cast_commute k.factorial (n.factorial : K)).inv_left₀.eq,
            ← div_eq_mul_inv]

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} L(n, k) \frac{X^n}{n!} \in R\llbracket X \rrbracket$ of the unsigned Lah
numbers over a commutative $\mathbb{Q}$-algebra $R$. -/
def lahPow (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.lahNumber n k : ℚ) / (n.factorial : ℚ))

/-- Unfolding identity for `lahPow`. -/
theorem lahPow_def (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) :
    lahPow R k =
      PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.lahNumber n k : ℚ) / (n.factorial : ℚ)) := rfl

/-- Coefficient of $X^n$ in `lahPow R k`. -/
@[simp, grind =]
theorem coeff_lahPow {R : Type*} [CommRing R] [Algebra ℚ R] (k n : ℕ) :
    PowerSeries.coeff n (lahPow R k) =
      algebraMap ℚ R ((Nat.lahNumber n k : ℚ) / (n.factorial : ℚ)) :=
  PowerSeries.coeff_mk _ _

/-- Constant coefficient of `lahPow R k`. -/
@[simp]
theorem constantCoeff_lahPow {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    PowerSeries.constantCoeff (lahPow R k) = if k = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_lahPow]
  cases k <;> simp

private lemma invUnitsSub_one_eq_mk_one (R : Type*) [CommRing R] :
    PowerSeries.invUnitsSub (1 : Rˣ) = (PowerSeries.mk 1 : PowerSeries R) := by
  ext n; simp

/-- Formal exponential generating function identity
$\sum_{n=0}^{\infty} L(n, k) \frac{X^n}{n!} = \frac{1}{k!} \left(\frac{X}{1 - X}\right)^k$ in
$R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem lahPow_eq_inv_factorial_smul_pow {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    lahPow R k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) •
        (PowerSeries.X * PowerSeries.invUnitsSub (1 : Rˣ)) ^ k := by
  ext n
  rw [coeff_lahPow, PowerSeries.coeff_smul, smul_eq_mul, invUnitsSub_one_eq_mk_one, mul_pow]
  rcases k with _ | j
  · rcases n with _ | m <;> simp
  · rw [PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_X_pow_mul']
    split_ifs with hjn
    · rw [PowerSeries.coeff_mk, ← map_natCast (algebraMap ℚ R), ← map_mul]
      congr 1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjn
      rw [Nat.add_sub_cancel_left]
      have hfacq : ((j + 1).factorial : ℚ) * (Nat.lahNumber (j + m + 1) (j + 1) : ℚ) =
          ((j + m + 1).factorial : ℚ) * ((j + m).choose j : ℚ) := by
        exact_mod_cast Nat.factorial_succ_mul_lahNumber_succ (j + m) j
      have hj0 : ((j + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 1))
      have hjm0 : ((j + 1 + m).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 1 + m))
      have heq : j + 1 + m = j + m + 1 := by omega
      rw [heq] at hjm0 ⊢
      field_simp [hj0, hjm0]
      linarith
    · rw [mul_zero, Nat.lahNumber_eq_zero_of_lt (Nat.lt_of_not_ge hjn), Nat.cast_zero, zero_div,
        map_zero]

/-- Explicit `PowerSeries.mk` form of the formal exponential generating series of the unsigned Lah
numbers in $R\llbracket X \rrbracket$. -/
theorem mk_lahNumber_div_factorial_eq {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    (PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.lahNumber n k : ℚ) / (n.factorial : ℚ))) =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) •
        (PowerSeries.X * PowerSeries.invUnitsSub (1 : Rˣ)) ^ k :=
  lahPow_eq_inv_factorial_smul_pow k

private lemma negOnePow_smul_mul_neg_pow (r t : ℝ) (n : ℕ) :
    Int.negOnePow n • r * (-t) ^ n = r * t ^ n := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_negOnePow_natCast, smul_eq_mul,
    neg_eq_neg_one_mul t, mul_pow]
  calc
    (-1 : ℝ) ^ n * r * ((-1 : ℝ) ^ n * t ^ n)
        = r * (((-1 : ℝ) * (-1 : ℝ)) ^ n * t ^ n) := by rw [mul_pow]; ring
    _ = r * t ^ n := by norm_num

private lemma one_sub_rpow_neg_eq_div_rpow (x : ℝ) {t : ℝ} (hpos : 0 < 1 - t) :
    (1 - t) ^ (-x) = (1 / (1 - t)) ^ x := by
  rw [Real.rpow_neg (le_of_lt hpos), ← Real.inv_rpow (le_of_lt hpos), one_div]

/-- Analytic negative-binomial series
$\sum_{n=0}^{\infty} \binom{x + n - 1}{n} t^n = \left(\frac{1}{1 - t}\right)^x$ for
$x \in \mathbb{R}$ and $|t| < 1$. -/
theorem hasSum_choose_add_sub_one_mul_pow (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ Ring.choose (x + n - 1) n * t ^ n) ((1 / (1 - t)) ^ x) := by
  have hneg : |-t| < 1 := by simpa using ht
  have hpos : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  have h := Real.hasSum_choose_mul_pow (-x) hneg
  refine (h.congr_fun fun n ↦ ?_).trans_eq ?_
  · rw [Ring.choose_neg x n, negOnePow_smul_mul_neg_pow]
  · congr 1
    rw [← sub_eq_add_neg, one_sub_rpow_neg_eq_div_rpow x hpos]

/-- Analytic multichoose series
$\sum_{n=0}^{\infty} \mathrm{multichoose}(x, n)\, t^n = \left(\frac{1}{1 - t}\right)^x$ for
$x \in \mathbb{R}$ and $|t| < 1$. -/
theorem hasSum_multichoose_mul_pow (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ Ring.multichoose x n * t ^ n) ((1 / (1 - t)) ^ x) := by
  simpa [← Ring.multichoose_eq] using hasSum_choose_add_sub_one_mul_pow x ht

/-- Rising-factorial exponential generating series
$\sum_{n=0}^{\infty} \langle x \rangle_n \frac{t^n}{n!} = \left(\frac{1}{1 - t}\right)^x$ for
$x \in \mathbb{R}$ and $|t| < 1$. -/
theorem hasSum_ascPochhammer_div_factorial (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval x * (t ^ n / (n.factorial : ℝ)))
      ((1 / (1 - t)) ^ x) := by
  refine (hasSum_multichoose_mul_pow x ht).congr_fun fun n ↦ ?_
  have hfac : (n.factorial : ℝ) * Ring.multichoose x n = (ascPochhammer ℝ n).eval x := by
    rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval]
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← hfac]
  field_simp [hn0]

/-- Lah--falling-factorial expansion of the series for $\left(\frac{1}{1 - t}\right)^x$ on
$|t| < 1$:
$\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} L(n, k) (x)_k\right) \frac{t^n}{n!} =
\left(\frac{1}{1 - t}\right)^x$. -/
theorem hasSum_sum_lahNumber_descPochhammer_div_factorial (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), (Nat.lahNumber n k : ℝ) * (descPochhammer ℝ k).eval x) *
          (t ^ n / (n.factorial : ℝ)))
      ((1 / (1 - t)) ^ x) := by
  simpa [ascPochhammer_eval_eq_sum_lahNumber_descPochhammer] using
    hasSum_ascPochhammer_div_factorial x ht

/-- `tsum` form of $\left(\frac{1}{1 - t}\right)^x =
\sum_{n=0}^{\infty} \langle x \rangle_n \frac{t^n}{n!}$ for $x \in \mathbb{R}$ and $|t| < 1$. -/
theorem one_div_one_sub_rpow_eq_tsum_ascPochhammer (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    (1 / (1 - t)) ^ x = ∑' n : ℕ, (ascPochhammer ℝ n).eval x * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_ascPochhammer_div_factorial x ht).tsum_eq.symm

/-- Formal binomial composition identity
$\left(1 + \frac{X}{1 - X}\right)^x = (1 - X)^{-x}$ in $R\llbracket X \rrbracket$ over any
commutative $\mathbb{Q}$-algebra binomial ring $R$. -/
theorem subst_binomialSeries_X_mul_invUnitsSub {R : Type*} [CommRing R] [Algebra ℚ R]
    [BinomialRing R] (x : R) :
    (PowerSeries.binomialSeries R x).subst (PowerSeries.X * PowerSeries.invUnitsSub (1 : Rˣ)) =
      PowerSeries.rescale (-1 : R) (PowerSeries.binomialSeries R (-x)) := by
  let u : PowerSeries R := PowerSeries.X * PowerSeries.invUnitsSub (1 : Rˣ)
  have hu0 : MvPowerSeries.constantCoeff u = 0 := by
    rw [← PowerSeries.constantCoeff_eq, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu0
  ext n
  rw [PowerSeries.coeff_subst' hu, PowerSeries.coeff_rescale,
    PowerSeries.coeff_binomialSeries_eq_descPochhammer]
  have hsupp : (Function.support fun k : ℕ ↦
      PowerSeries.coeff k (PowerSeries.binomialSeries R x) • PowerSeries.coeff n (u ^ k)) ⊆
      ↑(Finset.range (n + 1)) := by
    intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnk
    apply hk
    have hlt : n < k := by omega
    rw [mul_pow (a := PowerSeries.X), PowerSeries.coeff_X_pow_mul',
      ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le_of_gt hlt)), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (PowerSeries.binomialSeries R x) • PowerSeries.coeff n (u ^ k) =
        algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          ∑ k ∈ Finset.range (n + 1), (Nat.lahNumber n k : R) * (descPochhammer R k).eval x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_binomialSeries_eq_descPochhammer, smul_eq_mul]
    have hlah := congrArg (PowerSeries.coeff n) (lahPow_eq_inv_factorial_smul_pow (R := R) k)
    rw [coeff_lahPow, PowerSeries.coeff_smul, smul_eq_mul] at hlah
    have hcomm :
        algebraMap ℚ R (1 / (k.factorial : ℚ)) * (descPochhammer R k).eval x *
            PowerSeries.coeff n (u ^ k) =
          (algebraMap ℚ R (1 / (k.factorial : ℚ)) * PowerSeries.coeff n (u ^ k)) *
            (descPochhammer R k).eval x := by ring
    rw [hcomm, ← hlah, ← mul_assoc]
    congr 1
    rw [one_div, ← map_natCast (algebraMap ℚ R), ← map_mul, div_eq_inv_mul]
  rw [hsum, ← ascPochhammer_eval_eq_sum_lahNumber_descPochhammer]
  have hneg := ascPochhammer_eval_neg_eq_descPochhammer R (-x) n
  rw [neg_neg] at hneg
  rw [hneg]
  ring

/-- Convergent binomial-quotient expansion
$\sum_{k=0}^{\infty} \frac{1}{k!} \left(\frac{t}{1 - t}\right)^k (x)_k =
\left(\frac{1}{1 - t}\right)^x$ for $x \in \mathbb{R}$ and $t < \frac{1}{2}$. -/
theorem hasSum_descPochhammer_mul_div_one_sub_pow (x : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    HasSum
      (fun k : ℕ ↦ 1 / (k.factorial : ℝ) * (t / (1 - t)) ^ k * (descPochhammer ℝ k).eval x)
      ((1 / (1 - t)) ^ x) := by
  have hpos : 0 < 1 - t := by linarith
  have hu : |t / (1 - t)| < 1 := by
    rw [abs_div, abs_of_pos hpos, div_lt_one hpos, abs_lt]
    constructor <;> linarith
  have h := Real.hasSum_choose_mul_pow x hu
  have h1 : 1 + t / (1 - t) = 1 / (1 - t) := by
    have hne : 1 - t ≠ 0 := ne_of_gt hpos
    field_simp [hne]; ring
  refine (h.congr_fun fun k ↦ ?_).trans_eq (by rw [h1])
  have hch : (k.factorial : ℝ) * Ring.choose x k = (descPochhammer ℝ k).eval x := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast]
      simp
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← hch]
  field_simp [hk0]

/-- `tsum` form of $\left(\frac{1}{1 - t}\right)^x =
\sum_{k=0}^{\infty} \frac{1}{k!} \left(\frac{t}{1 - t}\right)^k (x)_k$ for $x \in \mathbb{R}$ and
$t < \frac{1}{2}$. -/
theorem one_div_one_sub_rpow_eq_tsum_descPochhammer (x : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    (1 / (1 - t)) ^ x =
      ∑' k : ℕ, 1 / (k.factorial : ℝ) * (t / (1 - t)) ^ k * (descPochhammer ℝ k).eval x :=
  (hasSum_descPochhammer_mul_div_one_sub_pow x ht).tsum_eq.symm

/-- Shifted convergent exponential generating series
$\sum_{m=0}^{\infty} L(k + m, k) \frac{t^{k + m}}{(k + m)!} =
\frac{1}{k!} \left(\frac{t}{1 - t}\right)^k$ on $(-1, 1)$. -/
theorem hasSum_lahNumber_div_factorial_add (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun m : ℕ ↦ (Nat.lahNumber (k + m) k : ℝ) * (t ^ (k + m) / ((k + m).factorial : ℝ)))
      (1 / (k.factorial : ℝ) * (t / (1 - t)) ^ k) := by
  rcases k with _ | j
  · refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun ?_ |>.trans_eq (by simp)
    intro m; rcases m with _ | m <;> simp
  · have h := (hasSum_choose_add_sub_one_mul_pow ((j + 1 : ℕ) : ℝ) ht).mul_left
      (1 / ((j + 1).factorial : ℝ) * t ^ (j + 1))
    refine (h.congr_fun fun m ↦ ?_).trans_eq ?_
    · have hch : Ring.choose (((j + 1 : ℕ) : ℝ) + (m : ℝ) - 1) m = ((j + m).choose j : ℝ) := by
        have harg : ((j + 1 : ℕ) : ℝ) + (m : ℝ) - 1 = ((j + m : ℕ) : ℝ) := by push_cast; ring
        rw [harg, Ring.choose_natCast, Nat.choose_symm_add]
      rw [hch]
      have hfacr : ((j + 1).factorial : ℝ) * (Nat.lahNumber (j + m + 1) (j + 1) : ℝ) =
          ((j + m + 1).factorial : ℝ) * ((j + m).choose j : ℝ) := by
        exact_mod_cast Nat.factorial_succ_mul_lahNumber_succ (j + m) j
      have hj0 : ((j + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 1))
      have hjm0 : ((j + m + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + m + 1))
      have heq : j + 1 + m = j + m + 1 := by omega
      rw [pow_add t (j + 1) m, heq]
      field_simp [hj0, hjm0]
      calc
        (Nat.lahNumber (j + m + 1) (j + 1) : ℝ) * t ^ (j + 1) * t ^ m * ((j + 1).factorial : ℝ)
            = (((j + 1).factorial : ℝ) * (Nat.lahNumber (j + m + 1) (j + 1) : ℝ)) *
                (t ^ (j + 1) * t ^ m) := by ring
        _ = (((j + m + 1).factorial : ℝ) * ((j + m).choose j : ℝ)) * (t ^ (j + 1) * t ^ m) := by
              rw [hfacr]
        _ = t ^ (j + 1) * t ^ m * ((j + m + 1).factorial : ℝ) * ((j + m).choose j : ℝ) := by ring
    · congr 1
      rw [Real.rpow_natCast, div_pow, div_pow, one_pow]
      ring

/-- Shifted `tsum` exponential generating series
$\sum_{m=0}^{\infty} L(k + m, k) \frac{t^{k + m}}{(k + m)!} =
\frac{1}{k!} \left(\frac{t}{1 - t}\right)^k$ on $(-1, 1)$. -/
theorem lahNumber_egf_tsum_add (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    ∑' m : ℕ, (Nat.lahNumber (k + m) k : ℝ) * (t ^ (k + m) / ((k + m).factorial : ℝ)) =
      1 / (k.factorial : ℝ) * (t / (1 - t)) ^ k :=
  (hasSum_lahNumber_div_factorial_add k ht).tsum_eq

/-- Full-index convergent exponential generating series
$\sum_{n=0}^{\infty} L(n, k) \frac{t^n}{n!} = \frac{1}{k!} \left(\frac{t}{1 - t}\right)^k$ on
$(-1, 1)$. -/
theorem hasSum_lahNumber_div_factorial (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (Nat.lahNumber n k : ℝ) * (t ^ n / (n.factorial : ℝ)))
      (1 / (k.factorial : ℝ) * (t / (1 - t)) ^ k) := by
  have hzero :
      ∑ i ∈ Finset.range k, (Nat.lahNumber i k : ℝ) * (t ^ i / (i.factorial : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Nat.lahNumber_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul]
  rw [← add_zero (1 / (k.factorial : ℝ) * (t / (1 - t)) ^ k), ← hzero, ← hasSum_nat_add_iff k]
  simpa [add_comm] using hasSum_lahNumber_div_factorial_add k ht

/-- `tsum` exponential generating series
$\sum_{n=0}^{\infty} L(n, k) \frac{t^n}{n!} = \frac{1}{k!} \left(\frac{t}{1 - t}\right)^k$ on
$(-1, 1)$. -/
theorem lahNumber_egf_tsum (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    ∑' n : ℕ, (Nat.lahNumber n k : ℝ) * (t ^ n / (n.factorial : ℝ)) =
      1 / (k.factorial : ℝ) * (t / (1 - t)) ^ k :=
  (hasSum_lahNumber_div_factorial k ht).tsum_eq

/-! ### Lah-Bell numbers, Lah-Bell polynomials, EGF, and Dobinski-like formula -/

/-- The $n$-th Lah-Bell number $\mathrm{LB}_n = \sum_{k=0}^{n} L(n, k)$. -/
def lahBellNumber (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), Nat.lahNumber n k

/-- Unfolding identity for `lahBellNumber`. -/
theorem lahBellNumber_def (n : ℕ) :
    lahBellNumber n = ∑ k ∈ Finset.range (n + 1), Nat.lahNumber n k := rfl

/-- Base evaluation $\mathrm{LB}_0 = 1$. -/
@[simp, grind =]
theorem lahBellNumber_zero : lahBellNumber 0 = 1 := by simp [lahBellNumber_def]

/-- Evaluation $\mathrm{LB}_1 = 1$. -/
@[simp, grind =]
theorem lahBellNumber_one : lahBellNumber 1 = 1 := by
  simp [lahBellNumber_def, Finset.sum_range_succ]

/-- Evaluation $\mathrm{LB}_2 = 3$. -/
@[simp, grind =]
theorem lahBellNumber_two : lahBellNumber 2 = 3 := by
  simp [lahBellNumber_def, Finset.sum_range_succ]

/-- Evaluation $\mathrm{LB}_3 = 13$. -/
@[simp, grind =]
theorem lahBellNumber_three : lahBellNumber 3 = 13 := by
  simp [lahBellNumber_def, Finset.sum_range_succ]

/-- The $n$-th Lah-Bell polynomial $\mathrm{LB}_n(x) = \sum_{k=0}^{n} L(n, k) x^k$ evaluated at an
element $x$ of a semiring $R$. -/
def lahBellPoly {R : Type*} [Semiring R] (x : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), (Nat.lahNumber n k : R) * x ^ k

/-- Unfolding identity for `lahBellPoly`. -/
theorem lahBellPoly_def {R : Type*} [Semiring R] (x : R) (n : ℕ) :
    lahBellPoly x n = ∑ k ∈ Finset.range (n + 1), (Nat.lahNumber n k : R) * x ^ k := rfl

/-- Base evaluation $\mathrm{LB}_0(x) = 1$. -/
@[simp, grind =]
theorem lahBellPoly_zero {R : Type*} [Semiring R] (x : R) : lahBellPoly x 0 = 1 := by
  simp [lahBellPoly_def]

/-- Degree-$1$ evaluation $\mathrm{LB}_1(x) = x$. -/
@[simp, grind =]
theorem lahBellPoly_one {R : Type*} [Semiring R] (x : R) : lahBellPoly x 1 = x := by
  simp [lahBellPoly_def, Finset.sum_range_succ]

/-- Degree-$2$ evaluation $\mathrm{LB}_2(x) = 2 x + x^2$. -/
theorem lahBellPoly_two {R : Type*} [Semiring R] (x : R) :
    lahBellPoly x 2 = 2 * x + x ^ 2 := by
  simp [lahBellPoly_def, Finset.sum_range_succ]

/-- Specialization $\mathrm{LB}_n(1) = \mathrm{LB}_n$ recovering the Lah-Bell numbers at $x = 1$. -/
@[simp, grind =]
theorem lahBellPoly_one_arg {R : Type*} [Semiring R] (n : ℕ) :
    lahBellPoly (1 : R) n = (lahBellNumber n : R) := by
  simp [lahBellPoly_def, lahBellNumber_def]

/-- Evaluation $\mathrm{LB}_n(0) = \delta_{n, 0}$ at $x = 0$. -/
theorem lahBellPoly_zero_arg {R : Type*} [Semiring R] (n : ℕ) :
    lahBellPoly (0 : R) n = if n = 0 then 1 else 0 := by
  rcases n with _ | m
  · simp
  · rw [lahBellPoly_def, Finset.sum_range_succ']; simp

/-- Semiring homomorphisms preserve `lahBellPoly`. -/
theorem map_lahBellPoly {R S F : Type*} [Semiring R] [Semiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (x : R) (n : ℕ) :
    f (lahBellPoly x n) = lahBellPoly (f x) n := by
  simp [lahBellPoly_def, map_sum]

/-- `RingHom` specialization of `map_lahBellPoly`. -/
theorem RingHom.map_lahBellPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (x : R)
    (n : ℕ) : f (lahBellPoly x n) = lahBellPoly (f x) n :=
  Papers.arxiv_2503_10124.map_lahBellPoly f x n

/-- The $n$-th formal Lah-Bell polynomial
$\mathrm{LB}_n(X) = \sum_{k=0}^{n} L(n, k) X^k \in R[X]$ over a semiring $R$. -/
noncomputable def lahBellPolynomial (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (Nat.lahNumber n k : R) * Polynomial.X ^ k

/-- Unfolding identity for `lahBellPolynomial`. -/
theorem lahBellPolynomial_def (R : Type*) [Semiring R] (n : ℕ) :
    lahBellPolynomial R n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (Nat.lahNumber n k : R) * Polynomial.X ^ k := rfl

/-- Evaluating `lahBellPolynomial R n` at $x \in R$ gives `lahBellPoly x n`. -/
@[simp, grind =]
theorem eval_lahBellPolynomial {R : Type*} [Semiring R] (n : ℕ) (x : R) :
    (lahBellPolynomial R n).eval x = lahBellPoly x n := by
  simp [lahBellPolynomial_def, lahBellPoly_def, Polynomial.eval_finsetSum]

/-- The $k$-th coefficient of `lahBellPolynomial R n` is $L(n, k)$. -/
@[simp, grind =]
theorem coeff_lahBellPolynomial {R : Type*} [Semiring R] (n k : ℕ) :
    (lahBellPolynomial R n).coeff k = (Nat.lahNumber n k : R) := by
  rw [lahBellPolynomial_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · symm; simp [Nat.lahNumber_eq_zero_of_lt (by omega : n < k)]

/-- Algebra evaluation of `lahBellPolynomial R n` at $a \in A$ equals `lahBellPoly a n`. -/
@[simp, grind =]
theorem aeval_lahBellPolynomial {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (n : ℕ) (a : A) :
    Polynomial.aeval a (lahBellPolynomial R n) = lahBellPoly a n := by
  simp [lahBellPolynomial_def, lahBellPoly_def, map_sum]

/-- Mapping `lahBellPolynomial` along a semiring homomorphism. -/
@[simp]
theorem map_lahBellPolynomial {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (lahBellPolynomial R n).map f = lahBellPolynomial S n := by
  simp [lahBellPolynomial_def, Polynomial.map_sum]

/-- Formal exponential generating series
$\exp\!\left(x \left(\frac{1}{1 - X} - 1\right)\right) =
\sum_{n=0}^{\infty} \mathrm{LB}_n(x) \frac{X^n}{n!}$ in $R\llbracket X \rrbracket$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem subst_exp_lahBellPoly {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (PowerSeries.exp R).subst (PowerSeries.C x * (PowerSeries.invUnitsSub (1 : Rˣ) - 1)) =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * lahBellPoly x n := by
  have hinv_sub : (PowerSeries.invUnitsSub (1 : Rˣ) : PowerSeries R) - 1 =
      PowerSeries.X * PowerSeries.invUnitsSub (1 : Rˣ) := by
    rw [mul_comm, PowerSeries.invUnitsSub_mul_X, Units.val_one, map_one, mul_one]
  rw [hinv_sub]
  set b : PowerSeries R := PowerSeries.C x * (PowerSeries.X * PowerSeries.invUnitsSub (1 : Rˣ))
  have hb0 : MvPowerSeries.constantCoeff b = 0 := by
    dsimp [b]
    rw [← PowerSeries.constantCoeff_eq, map_mul, map_mul, PowerSeries.constantCoeff_X, zero_mul,
      mul_zero]
  have hb : PowerSeries.HasSubst b := PowerSeries.HasSubst.of_constantCoeff_zero hb0
  ext n
  rw [PowerSeries.coeff_subst' hb, PowerSeries.coeff_mk]
  have hsupp : (Function.support fun k : ℕ ↦
      PowerSeries.coeff k (PowerSeries.exp R) • PowerSeries.coeff n (b ^ k)) ⊆
      ↑(Finset.range (n + 1)) := by
    intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnk
    apply hk
    have hlt : n < k := by omega
    have hbpow : b ^ k = PowerSeries.X ^ k *
        (PowerSeries.C (x ^ k) * (PowerSeries.invUnitsSub (1 : Rˣ)) ^ k) := by
      dsimp [b]; rw [mul_pow, mul_pow, ← map_pow]; ring
    rw [hbpow, PowerSeries.coeff_X_pow_mul',
      ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le_of_gt hlt)), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp, lahBellPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbpow : b ^ k = (PowerSeries.X * PowerSeries.invUnitsSub (1 : Rˣ)) ^ k *
      PowerSeries.C (x ^ k) := by
    dsimp [b]; rw [mul_pow, ← map_pow]; ring
  rw [hbpow, PowerSeries.coeff_mul_C, PowerSeries.coeff_exp, smul_eq_mul, ← mul_assoc]
  have hlah := congrArg (PowerSeries.coeff n) (lahPow_eq_inv_factorial_smul_pow (R := R) k)
  rw [coeff_lahPow, PowerSeries.coeff_smul, smul_eq_mul] at hlah
  rw [← hlah, ← mul_assoc]
  congr 1
  rw [one_div, ← map_natCast (algebraMap ℚ R), ← map_mul, div_eq_inv_mul]

private lemma hasSum_pow_div_factorial_real (u : ℝ) :
    HasSum (fun k : ℕ ↦ u ^ k / (k.factorial : ℝ)) (Real.exp u) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp u

/-- Convergent real exponential generating function
$\sum_{n=0}^{\infty} \mathrm{LB}_n(x) \frac{t^n}{n!} =
\exp\!\left(x \left(\frac{1}{1 - t} - 1\right)\right)$ for all $x \in \mathbb{R}$ and $|t| < 1$. -/
theorem hasSum_lahBellPoly_div_factorial (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ lahBellPoly x n * (t ^ n / (n.factorial : ℝ)))
      (Real.exp (x * (1 / (1 - t) - 1))) := by
  let f : ℕ → ℕ → ℝ := fun k n ↦ (Nat.lahNumber n k : ℝ) * x ^ k * (t ^ n / (n.factorial : ℝ))
  have ht_abs : |(|t|)| < 1 := by simpa using ht
  have hnorm_row : ∀ k : ℕ, HasSum (fun n : ℕ ↦ ‖f k n‖)
      ((|x| * (|t| / (1 - |t|))) ^ k / (k.factorial : ℝ)) := by
    intro k
    have hk := (hasSum_lahNumber_div_factorial k ht_abs).mul_left (|x| ^ k)
    refine (hk.congr_fun fun n ↦ ?_).trans_eq ?_
    · rw [Real.norm_eq_abs]; dsimp only [f]
      rw [abs_mul, abs_mul, abs_div, abs_pow, abs_pow,
        abs_of_nonneg (a := (Nat.lahNumber n k : ℝ)) (Nat.cast_nonneg _),
        abs_of_nonneg (a := (n.factorial : ℝ)) (Nat.cast_nonneg _)]
      ring
    · congr 1; rw [mul_pow]; ring
  have hnorm_sum : Summable (fun p : ℕ × ℕ ↦ ‖Function.uncurry f p‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun k ↦ (hnorm_row k).summable, ?_⟩
    exact (hasSum_pow_div_factorial_real (|x| * (|t| / (1 - |t|)))).summable.congr
      fun k ↦ ((hnorm_row k).tsum_eq).symm
  have hf_sum : Summable (Function.uncurry f) := Summable.of_norm hnorm_sum
  have hcol_eq : ∀ n : ℕ, (∑' k : ℕ, f k n) = lahBellPoly x n * (t ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · simp only [f, lahBellPoly_def, Finset.sum_mul]
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk; dsimp [f]
      rw [Nat.lahNumber_eq_zero_of_lt (by omega : n < k), Nat.cast_zero, zero_mul, zero_mul]
  have hrow_eq : ∀ k : ℕ, HasSum (fun n : ℕ ↦ f k n)
      ((x * (t / (1 - t))) ^ k / (k.factorial : ℝ)) := by
    intro k
    refine ((hasSum_lahNumber_div_factorial k ht).mul_left (x ^ k)).congr_fun
      (fun n ↦ by dsimp [f]; ring) |>.trans_eq (by congr 1; rw [mul_pow]; ring)
  have hsummable_col : Summable (fun n : ℕ ↦ lahBellPoly x n * (t ^ n / (n.factorial : ℝ))) :=
    hf_sum.prod_symm.prod.congr hcol_eq
  rw [hsummable_col.hasSum_iff]
  calc
    (∑' n : ℕ, lahBellPoly x n * (t ^ n / (n.factorial : ℝ)))
        = ∑' n : ℕ, ∑' k : ℕ, f k n := tsum_congr fun n ↦ (hcol_eq n).symm
    _ = ∑' k : ℕ, ∑' n : ℕ, f k n := hf_sum.tsum_comm
    _ = ∑' k : ℕ, (x * (t / (1 - t))) ^ k / (k.factorial : ℝ) :=
          tsum_congr fun k ↦ (hrow_eq k).tsum_eq
    _ = Real.exp (x * (t / (1 - t))) := (hasSum_pow_div_factorial_real _).tsum_eq
    _ = Real.exp (x * (1 / (1 - t) - 1)) := by
          have hne : 1 - t ≠ 0 := by linarith [(abs_lt.mp ht).2]
          congr 2; field_simp [hne]; ring

/-- `tsum` exponential generating function
$\exp\!\left(x \left(\frac{1}{1 - t} - 1\right)\right) =
\sum_{n=0}^{\infty} \mathrm{LB}_n(x) \frac{t^n}{n!}$ for all $x \in \mathbb{R}$ and $|t| < 1$. -/
theorem lahBellPoly_egf_tsum (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    Real.exp (x * (1 / (1 - t) - 1)) =
      ∑' n : ℕ, lahBellPoly x n * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_lahBellPoly_div_factorial x ht).tsum_eq.symm

private lemma hasSum_descFactorial_div_factorial_mul_pow (x : ℝ) (j : ℕ) :
    HasSum (fun k : ℕ ↦ ((k.descFactorial j : ℝ) / (k.factorial : ℝ)) * x ^ k)
      (x ^ j * Real.exp x) := by
  have hzero :
      ∑ i ∈ Finset.range j, ((i.descFactorial j : ℝ) / (i.factorial : ℝ)) * x ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_div, zero_mul]
  rw [← add_zero (x ^ j * Real.exp x), ← hzero, ← hasSum_nat_add_iff j]
  refine ((hasSum_pow_div_factorial_real x).mul_left (x ^ j)).congr_fun fun m ↦ ?_
  have hdesc : (m + j).descFactorial j * m.factorial = (m + j).factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm j.factorial]
    simpa [Nat.add_sub_cancel] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j m)
  have hdescr : ((m + j).descFactorial j : ℝ) * (m.factorial : ℝ) = ((m + j).factorial : ℝ) := by
    exact_mod_cast hdesc
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hmj0 : ((m + j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + j))
  rw [pow_add x m j]
  field_simp [hm0, hmj0]
  calc
    ((m + j).descFactorial j : ℝ) * x ^ m * x ^ j * (m.factorial : ℝ)
        = (((m + j).descFactorial j : ℝ) * (m.factorial : ℝ)) * (x ^ m * x ^ j) := by ring
    _ = ((m + j).factorial : ℝ) * x ^ m * x ^ j := by rw [hdescr]; ring

/-- Convergent Dobinski-like series
$\sum_{k=0}^{\infty} e^{-x} \frac{\langle k \rangle_n}{k!} x^k = \mathrm{LB}_n(x)$ holding
unconditionally for all $x \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem hasSum_lahBellPoly_dobinski (x : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ Real.exp (-x) * (((k.ascFactorial n : ℝ) / (k.factorial : ℝ)) * x ^ k))
      (lahBellPoly x n) := by
  have hsum : HasSum (fun k : ℕ ↦ ((k.ascFactorial n : ℝ) / (k.factorial : ℝ)) * x ^ k)
      (Real.exp x * lahBellPoly x n) := by
    have hfin : HasSum
        (fun k : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
          (Nat.lahNumber n j : ℝ) * (((k.descFactorial j : ℝ) / (k.factorial : ℝ)) * x ^ k))
        (∑ j ∈ Finset.range (n + 1), (Nat.lahNumber n j : ℝ) * (x ^ j * Real.exp x)) :=
      hasSum_sum fun j _ ↦ (hasSum_descFactorial_div_factorial_mul_pow x j).mul_left _
    refine (hfin.congr_fun fun k ↦ ?_).trans_eq ?_
    · have h1 := ascPochhammer_eval_eq_sum_lahNumber_descPochhammer n (k : ℝ)
      rw [ascPochhammer_nat_eq_natCast_ascFactorial] at h1
      simp_rw [descPochhammer_eval_eq_descFactorial] at h1
      rw [h1, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · congr 1
      rw [lahBellPoly_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine (hsum.mul_left (Real.exp (-x))).trans_eq ?_
  congr 1
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Dobinski-like `tsum` formula
$\mathrm{LB}_n(x) = e^{-x} \sum_{k=0}^{\infty} \frac{\langle k \rangle_n}{k!} x^k$ for all
$x \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem lahBellPoly_eq_exp_neg_mul_tsum (x : ℝ) (n : ℕ) :
    lahBellPoly x n =
      Real.exp (-x) * ∑' k : ℕ, ((k.ascFactorial n : ℝ) / (k.factorial : ℝ)) * x ^ k := by
  rw [← tsum_mul_left]; exact (hasSum_lahBellPoly_dobinski x n).tsum_eq.symm

/-- Rising-Pochhammer `tsum` form of the Dobinski-like formula for $\mathrm{LB}_n(x)$ holding for
all $x \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem lahBellPoly_eq_exp_neg_mul_tsum_ascPochhammer (x : ℝ) (n : ℕ) :
    lahBellPoly x n =
      Real.exp (-x) *
        ∑' k : ℕ, ((ascPochhammer ℝ n).eval (k : ℝ) / (k.factorial : ℝ)) * x ^ k := by
  simp_rw [ascPochhammer_nat_eq_natCast_ascFactorial]; exact lahBellPoly_eq_exp_neg_mul_tsum x n

/-! ### Smooth function carrier and differential operators $X$, $D$, $XD$ -/

/-- The $\mathbb{R}$-subalgebra $C^\infty(\mathbb{R}, \mathbb{R})$ of smooth real-valued functions
on $\mathbb{R}$. -/
@[no_expose]
def smoothFunctions : Subalgebra ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | ContDiff ℝ ∞ f}
  mul_mem' hf hg := by rw [Set.mem_ofPred_eq] at hf hg ⊢; exact hf.mul hg
  one_mem' := by rw [Set.mem_ofPred_eq]; exact contDiff_const
  add_mem' hf hg := by rw [Set.mem_ofPred_eq] at hf hg ⊢; exact hf.add hg
  zero_mem' := by rw [Set.mem_ofPred_eq]; exact contDiff_const
  algebraMap_mem' _ := by rw [Set.mem_ofPred_eq]; exact contDiff_const

/-- Membership characterization for `smoothFunctions`. -/
@[simp, grind =]
theorem mem_smoothFunctions_iff {f : ℝ → ℝ} : f ∈ smoothFunctions ↔ ContDiff ℝ ∞ f := by rfl

private lemma contDiff_coe_smoothFunctions (f : smoothFunctions) : ContDiff ℝ ∞ (f : ℝ → ℝ) :=
  mem_smoothFunctions_iff.mp f.2

private lemma coe_sum_smoothFunctions {ι : Type*} (s : Finset ι) (g : ι → smoothFunctions)
    (x : ℝ) : (((∑ i ∈ s, g i : smoothFunctions) : ℝ → ℝ) x) = ∑ i ∈ s, (g i : ℝ → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih

@[simp]
private lemma end_mul_apply (T S : Module.End ℝ smoothFunctions) (f : smoothFunctions) :
    (T * S) f = T (S f) := rfl

@[simp]
private lemma end_one_apply (f : smoothFunctions) :
    (1 : Module.End ℝ smoothFunctions) f = f := rfl

/-- The smooth exponential function $x \mapsto e^x$ as an element of `smoothFunctions`. -/
noncomputable def expSmooth : smoothFunctions :=
  ⟨Real.exp, by rw [mem_smoothFunctions_iff]; exact Real.contDiff_exp⟩

/-- Unfolding identity for `expSmooth`. -/
theorem expSmooth_def : (expSmooth : ℝ → ℝ) = Real.exp := rfl

/-- Pointwise evaluation of `expSmooth`. -/
@[simp, grind =]
theorem expSmooth_apply (x : ℝ) : (expSmooth : ℝ → ℝ) x = Real.exp x := rfl

/-- The $m$-th smooth monomial $x \mapsto x^m$ as an element of `smoothFunctions`. -/
def monomialSmooth (m : ℕ) : smoothFunctions :=
  ⟨fun x ↦ x ^ m, by rw [mem_smoothFunctions_iff]; fun_prop⟩

/-- Unfolding identity for `monomialSmooth`. -/
theorem monomialSmooth_def (m : ℕ) : (monomialSmooth m : ℝ → ℝ) = fun x ↦ x ^ m := rfl

/-- Pointwise evaluation of `monomialSmooth m`. -/
@[simp, grind =]
theorem monomialSmooth_apply (m : ℕ) (x : ℝ) : (monomialSmooth m : ℝ → ℝ) x = x ^ m := rfl

/-- The coordinate-multiplication operator $X : f \mapsto (x \mapsto x f(x))$ on
`smoothFunctions`. -/
def mulXOp : Module.End ℝ smoothFunctions where
  toFun f := ⟨fun x ↦ x * (f : ℝ → ℝ) x, by
    rw [mem_smoothFunctions_iff]; exact contDiff_id.mul (contDiff_coe_smoothFunctions f)⟩
  map_add' f g := by ext x; exact mul_add x ((f : ℝ → ℝ) x) ((g : ℝ → ℝ) x)
  map_smul' c f := by ext x; exact mul_left_comm x c ((f : ℝ → ℝ) x)

/-- Unfolding identity for `mulXOp`. -/
theorem mulXOp_def (f : smoothFunctions) :
    (mulXOp f : ℝ → ℝ) = fun x ↦ x * (f : ℝ → ℝ) x := rfl

/-- Pointwise evaluation of `mulXOp`. -/
@[simp, grind =]
theorem mulXOp_apply (f : smoothFunctions) (x : ℝ) :
    (mulXOp f : ℝ → ℝ) x = x * (f : ℝ → ℝ) x := rfl

/-- Pointwise evaluation of powers `mulXOp ^ k`. -/
@[simp, grind =]
theorem mulXOp_pow_apply (k : ℕ) (f : smoothFunctions) (x : ℝ) :
    (((mulXOp ^ k) f : smoothFunctions) : ℝ → ℝ) x = x ^ k * (f : ℝ → ℝ) x := by
  induction k generalizing f with
  | zero => simp
  | succ k ih => rw [pow_succ', end_mul_apply, mulXOp_apply, ih, pow_succ', mul_assoc]

/-- The differentiation operator $D = \frac{\mathrm{d}}{\mathrm{d}x}$ on `smoothFunctions`. -/
noncomputable def derivOp : Module.End ℝ smoothFunctions where
  toFun f := ⟨deriv (f : ℝ → ℝ), by
    rw [mem_smoothFunctions_iff]
    exact (contDiff_infty_iff_deriv.mp (contDiff_coe_smoothFunctions f)).2⟩
  map_add' f g := by
    ext x
    exact deriv_add ((contDiff_infty_iff_deriv.mp (contDiff_coe_smoothFunctions f)).1 x)
      ((contDiff_infty_iff_deriv.mp (contDiff_coe_smoothFunctions g)).1 x)
  map_smul' c f := by
    ext x
    exact deriv_const_mul c ((contDiff_infty_iff_deriv.mp (contDiff_coe_smoothFunctions f)).1 x)

/-- Unfolding identity for `derivOp`. -/
theorem derivOp_def (f : smoothFunctions) : (derivOp f : ℝ → ℝ) = deriv (f : ℝ → ℝ) := rfl

/-- Pointwise evaluation of `derivOp`. -/
@[simp, grind =]
theorem derivOp_apply (f : smoothFunctions) (x : ℝ) :
    (derivOp f : ℝ → ℝ) x = deriv (f : ℝ → ℝ) x := rfl

/-- `derivOp` fixes `expSmooth`: $D(e^x) = e^x$. -/
@[simp, grind =]
theorem derivOp_expSmooth : derivOp expSmooth = expSmooth := by ext x; simp [expSmooth_def]

/-- Every power `derivOp ^ k` fixes `expSmooth`: $D^k(e^x) = e^x$. -/
@[simp, grind =]
theorem derivOp_pow_expSmooth (k : ℕ) : (derivOp ^ k) expSmooth = expSmooth := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', end_mul_apply, ih, derivOp_expSmooth]

/-- The Euler differential operator $XD = x \frac{\mathrm{d}}{\mathrm{d}x}$ on
`smoothFunctions`. -/
noncomputable def eulerOp : Module.End ℝ smoothFunctions := mulXOp * derivOp

/-- Unfolding identity for `eulerOp`. -/
theorem eulerOp_def : eulerOp = mulXOp * derivOp := rfl

/-- Pointwise evaluation of `eulerOp`. -/
@[simp, grind =]
theorem eulerOp_apply (f : smoothFunctions) (x : ℝ) :
    (eulerOp f : ℝ → ℝ) x = x * deriv (f : ℝ → ℝ) x := rfl

private lemma natCast_end_apply (d : ℕ) (f : smoothFunctions) :
    (d : Module.End ℝ smoothFunctions) f = (d : ℝ) • f := by
  induction d with
  | zero => simp
  | succ d ih => simp [LinearMap.add_apply, ih, add_smul]

/-- Heisenberg commutation relation $DX = XD + 1$ in `Module.End ℝ smoothFunctions`. -/
theorem derivOp_mul_mulXOp : derivOp * mulXOp = mulXOp * derivOp + 1 := by
  ext f x
  rw [end_mul_apply, LinearMap.add_apply, end_mul_apply, end_one_apply, Subalgebra.coe_add,
    Pi.add_apply, derivOp_apply, mulXOp_def, mulXOp_apply, derivOp_apply]
  have hd : HasDerivAt (fun y : ℝ ↦ y * (f : ℝ → ℝ) y)
      (1 * (f : ℝ → ℝ) x + x * deriv (f : ℝ → ℝ) x) x :=
    (hasDerivAt_id x).mul
      (((contDiff_infty_iff_deriv.mp (contDiff_coe_smoothFunctions f)).1 x).hasDerivAt)
  rw [hd.deriv]
  ring

/-- Canonical Weyl commutation relation $DX - XD = 1$ on `smoothFunctions`. -/
theorem derivOp_mul_mulXOp_sub_mulXOp_mul_derivOp : derivOp * mulXOp - mulXOp * derivOp = 1 :=
  sub_eq_of_eq_add' derivOp_mul_mulXOp

/-- `mulXOp` and `derivOp` form a rank-$1$ Weyl pair (`IsWeylPair`) in
`Module.End ℝ smoothFunctions`. -/
theorem isWeylPair_mulXOp_derivOp :
    IsWeylPair (fun _ : Unit ↦ mulXOp) (fun _ : Unit ↦ derivOp) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ (h rfl).elim, fun _ ↦ derivOp_mul_mulXOp⟩

/-- Power commutator identity $D X^k - X^k D = k X^{k - 1}$ in `Module.End ℝ smoothFunctions` for
all $k \in \mathbb{N}$. -/
theorem derivOp_mul_mulXOp_pow_sub (k : ℕ) :
    derivOp * mulXOp ^ k - mulXOp ^ k * derivOp = k • mulXOp ^ (k - 1) := by
  rw [isWeylPair_mulXOp_derivOp.d_mul_x_pow_self () k, add_sub_cancel_left]

/-- Euler shift commutation $(XD) X^k = X^k (XD + k)$ in `Module.End ℝ smoothFunctions` for all
$k \in \mathbb{N}$. -/
theorem eulerOp_mul_mulXOp_pow (k : ℕ) :
    eulerOp * mulXOp ^ k = mulXOp ^ k * (eulerOp + (k : Module.End ℝ smoothFunctions)) :=
  isWeylPair_mulXOp_derivOp.euler_mul_x_pow () k

/-! ### Reusable Euler operator polynomial identities and Lah-Bell operational formulas -/

/-- General polynomial shift commutation $p(XD + c) X^k = X^k p(XD + c + k)$ in
`Module.End ℝ smoothFunctions` for any $p \in \mathbb{R}[X]$ and any operator $c$ commuting with
`mulXOp`. -/
theorem aeval_eulerOp_add_mul_mulXOp_pow {c : Module.End ℝ smoothFunctions}
    (hc : Commute c mulXOp) (p : ℝ[X]) (k : ℕ) :
    Polynomial.aeval (eulerOp + c) p * mulXOp ^ k =
      mulXOp ^ k * Polynomial.aeval (eulerOp + c + (k : Module.End ℝ smoothFunctions)) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial d a =>
    have h1 : (eulerOp + c) * mulXOp ^ k =
        mulXOp ^ k * (eulerOp + c + (k : Module.End ℝ smoothFunctions)) := by
      rw [add_mul, eulerOp_mul_mulXOp_pow, (hc.pow_right k).eq, ← mul_add, add_right_comm]
    have hd : (eulerOp + c) ^ d * mulXOp ^ k =
        mulXOp ^ k * (eulerOp + c + (k : Module.End ℝ smoothFunctions)) ^ d := by
      induction d with
      | zero => simp
      | succ d ih => rw [pow_succ, mul_assoc, h1, ← mul_assoc, ih, mul_assoc, ← pow_succ]
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_assoc, hd, ← mul_assoc,
      (Algebra.commute_algebraMap_left a (mulXOp ^ k)).eq, mul_assoc]

/-- Scalar specialization $p(XD + r) X^k = X^k p(XD + r + k)$ for $r \in \mathbb{R}$ and
$p \in \mathbb{R}[X]$. -/
theorem aeval_eulerOp_add_algebraMap_mul_mulXOp_pow (r : ℝ) (p : ℝ[X]) (k : ℕ) :
    Polynomial.aeval (eulerOp + algebraMap ℝ (Module.End ℝ smoothFunctions) r) p * mulXOp ^ k =
      mulXOp ^ k *
        Polynomial.aeval
          (eulerOp + algebraMap ℝ (Module.End ℝ smoothFunctions) r +
            (k : Module.End ℝ smoothFunctions)) p :=
  aeval_eulerOp_add_mul_mulXOp_pow (Algebra.commute_algebraMap_left r mulXOp) p k

/-- Unshifted polynomial commutation $p(XD) X^k = X^k p(XD + k)$ for $p \in \mathbb{R}[X]$. -/
theorem aeval_eulerOp_mul_mulXOp_pow (p : ℝ[X]) (k : ℕ) :
    Polynomial.aeval eulerOp p * mulXOp ^ k =
      mulXOp ^ k * Polynomial.aeval (eulerOp + (k : Module.End ℝ smoothFunctions)) p := by
  simpa using aeval_eulerOp_add_mul_mulXOp_pow (Commute.zero_left mulXOp) p k

/-- Falling-Pochhammer operator identity $X^k D^k = (XD)_k$ in `Module.End ℝ smoothFunctions` for
all $k \in \mathbb{N}$. -/
theorem mulXOp_pow_mul_derivOp_pow_eq_aeval_descPochhammer (k : ℕ) :
    mulXOp ^ k * derivOp ^ k = Polynomial.aeval eulerOp (descPochhammer ℝ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd : mulXOp * derivOp ^ (k + 1) =
        derivOp ^ k * (eulerOp - (k : Module.End ℝ smoothFunctions)) := by
      rw [pow_succ', ← mul_assoc, ← eulerOp_def]
      exact isWeylPair_mulXOp_derivOp.euler_mul_d_pow () k
    calc
      mulXOp ^ (k + 1) * derivOp ^ (k + 1)
          = mulXOp ^ k * (mulXOp * derivOp ^ (k + 1)) := by rw [pow_succ, mul_assoc]
      _ = (mulXOp ^ k * derivOp ^ k) * (eulerOp - (k : Module.End ℝ smoothFunctions)) := by
            rw [hd, mul_assoc]
      _ = Polynomial.aeval eulerOp (descPochhammer ℝ k) *
            Polynomial.aeval eulerOp (Polynomial.X - (k : ℝ[X])) := by
            rw [ih, map_sub, Polynomial.aeval_X, map_natCast]
      _ = Polynomial.aeval eulerOp (descPochhammer ℝ (k + 1)) := by
            rw [← map_mul, ← descPochhammer_succ_right]

/-- Action of `derivOp` on `monomialSmooth m`. -/
theorem derivOp_monomialSmooth (m : ℕ) :
    derivOp (monomialSmooth m) = (m : ℝ) • monomialSmooth (m - 1) := by
  ext x
  rcases m with _ | m <;> simp [monomialSmooth_def]

/-- `monomialSmooth m` is an eigenvector of `eulerOp` with eigenvalue $m$. -/
@[simp, grind =]
theorem eulerOp_monomialSmooth (m : ℕ) :
    eulerOp (monomialSmooth m) = (m : ℝ) • monomialSmooth m := by
  ext x
  rcases m with _ | m
  · simp [monomialSmooth_def]
  · simp only [eulerOp_apply, monomialSmooth_def, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul,
      deriv_pow_field]
    push_cast; ring

/-- Action of $p(XD + r)$ on `monomialSmooth m` for any polynomial $p \in \mathbb{R}[X]$ and scalar
$r \in \mathbb{R}$. -/
theorem aeval_eulerOp_add_algebraMap_monomialSmooth (r : ℝ) (p : ℝ[X]) (m : ℕ) :
    Polynomial.aeval (eulerOp + algebraMap ℝ (Module.End ℝ smoothFunctions) r) p
      (monomialSmooth m) = p.eval ((m : ℝ) + r) • monomialSmooth m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial k a =>
    have hpow :
        ((eulerOp + algebraMap ℝ (Module.End ℝ smoothFunctions) r) ^ k) (monomialSmooth m) =
          ((m : ℝ) + r) ^ k • monomialSmooth m := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', end_mul_apply, ih, map_smul, LinearMap.add_apply, eulerOp_monomialSmooth,
          Module.algebraMap_end_apply, ← add_smul, smul_smul, pow_succ']
        congr 1; ring
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, end_mul_apply,
      Module.algebraMap_end_apply, hpow, smul_smul]

/-- Action of $\langle XD \rangle_n$ on `monomialSmooth m`:
$\langle XD \rangle_n (x^m) = \langle m \rangle_n x^m$. -/
theorem aeval_ascPochhammer_eulerOp_monomialSmooth (n m : ℕ) :
    Polynomial.aeval eulerOp (ascPochhammer ℝ n) (monomialSmooth m) =
      (m.ascFactorial n : ℝ) • monomialSmooth m := by
  have h := aeval_eulerOp_add_algebraMap_monomialSmooth 0 (ascPochhammer ℝ n) m
  simpa [ascPochhammer_nat_eq_natCast_ascFactorial] using h

/-- Normal-ordered operator identity
$\langle XD \rangle_n = \sum_{k=0}^{n} L(n, k) X^k D^k$ in `Module.End ℝ smoothFunctions`. -/
theorem aeval_ascPochhammer_eulerOp_eq_sum_lahNumber (n : ℕ) :
    Polynomial.aeval eulerOp (ascPochhammer ℝ n) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.lahNumber n k : Module.End ℝ smoothFunctions) * (mulXOp ^ k * derivOp ^ k) := by
  rw [ascPochhammer_eq_sum_lahNumber_descPochhammer ℝ n, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, ← mulXOp_pow_mul_derivOp_pow_eq_aeval_descPochhammer, Nat.cast_smul_eq_nsmul,
    nsmul_eq_mul]

/-- Monomial verification $\langle XD \rangle_n (x^m) = \sum_{k=0}^{n} L(n, k) X^k D^k (x^m)$. -/
theorem aeval_ascPochhammer_eulerOp_monomialSmooth_eq_sum (n m : ℕ) :
    Polynomial.aeval eulerOp (ascPochhammer ℝ n) (monomialSmooth m) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.lahNumber n k : ℝ) • ((mulXOp ^ k * derivOp ^ k) (monomialSmooth m)) := by
  rw [aeval_ascPochhammer_eulerOp_eq_sum_lahNumber, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [end_mul_apply, natCast_end_apply]

/-- Operational representation of the Lah-Bell polynomials:
$\frac{1}{e^x} \left(\langle XD \rangle_n e^x\right) = \mathrm{LB}_n(x)$ for all $n \in \mathbb{N}$
and $x \in \mathbb{R}$. -/
theorem inv_exp_mul_aeval_ascPochhammer_eulerOp_expSmooth (n : ℕ) (x : ℝ) :
    1 / Real.exp x *
        ((Polynomial.aeval eulerOp (ascPochhammer ℝ n) expSmooth : smoothFunctions) : ℝ → ℝ) x =
      lahBellPoly x n := by
  rw [aeval_ascPochhammer_eulerOp_eq_sum_lahNumber, LinearMap.sum_apply, coe_sum_smoothFunctions]
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          ((((Nat.lahNumber n k : Module.End ℝ smoothFunctions) * (mulXOp ^ k * derivOp ^ k))
            expSmooth : smoothFunctions) : ℝ → ℝ) x =
        ∑ k ∈ Finset.range (n + 1), (Nat.lahNumber n k : ℝ) * (x ^ k * Real.exp x) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [end_mul_apply, end_mul_apply, derivOp_pow_expSmooth, natCast_end_apply,
      Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul, mulXOp_pow_apply, expSmooth_apply]
  rw [hsum, lahBellPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp0 : Real.exp x ≠ 0 := Real.exp_ne_zero x
  field_simp [hexp0]

/-! ### Rising-factorial Chu--Vandermonde identities and Spivey-type recurrence -/

private lemma commute_aeval_of_commute {A : Type*} [Semiring A] {a b : A} (hab : Commute a b)
    (p : ℕ[X]) : Commute a (Polynomial.aeval b p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial, eq_natCast]
    exact (Nat.cast_commute c a).symm.mul_right (hab.pow_right k)

private lemma aeval_ascPochhammer_succ_apply {A : Type*} [Semiring A] (x : A) (m : ℕ) :
    Polynomial.aeval x (ascPochhammer ℕ m) * (x + (m : A)) =
      Polynomial.aeval x (ascPochhammer ℕ (m + 1)) := by
  rw [ascPochhammer_succ_right, map_mul, map_add, Polynomial.aeval_X, map_natCast]

/-- Chu--Vandermonde identity for rising Pochhammer polynomials evaluated at commuting elements
$a, b \in A$ in any $R$-algebra:
$(a + b)^{\overline{n}} = \sum_{k=0}^{n} \binom{n}{k} a^{\overline{k}} b^{\overline{n - k}}$. -/
theorem ascPochhammer_aeval_add {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {a b : A} (hab : Commute a b) (n : ℕ) :
    Polynomial.aeval (a + b) (ascPochhammer R n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : A) * Polynomial.aeval a (ascPochhammer R k) *
          Polynomial.aeval b (ascPochhammer R (n - k)) := by
  have hcast : ∀ (x : A) (m : ℕ),
      Polynomial.aeval x (ascPochhammer R m) = Polynomial.aeval x (ascPochhammer ℕ m) := by
    intro x m
    induction m with
    | zero => simp
    | succ m ih => simp [ascPochhammer_succ_right, ih]
  simp_rw [hcast]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, map_mul, map_add, Polynomial.aeval_X, map_natCast, ih,
      Finset.sum_mul]
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        (n.choose k : A) * Polynomial.aeval a (ascPochhammer ℕ k) *
            Polynomial.aeval b (ascPochhammer ℕ (n - k)) * (a + b + (n : A)) =
          (n.choose k : A) * (Polynomial.aeval a (ascPochhammer ℕ (k + 1)) *
              Polynomial.aeval b (ascPochhammer ℕ (n - k))) +
            (n.choose k : A) * (Polynomial.aeval a (ascPochhammer ℕ k) *
              Polynomial.aeval b (ascPochhammer ℕ (n - k + 1))) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hn_eq : (n : A) = (k : A) + ((n - k : ℕ) : A) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hkn]
      have hsum_ab : a + b + (n : A) = (a + (k : A)) + (b + ((n - k : ℕ) : A)) := by
        rw [hn_eq, add_assoc, add_assoc, add_left_comm b]
      have hcomm : Commute (Polynomial.aeval b (ascPochhammer ℕ (n - k))) (a + (k : A)) :=
        ((commute_aeval_of_commute hab (ascPochhammer ℕ (n - k))).symm).add_right
          (Nat.cast_commute k _).symm
      rw [hsum_ab, mul_add, mul_assoc ((n.choose k : A)), mul_assoc ((n.choose k : A)),
        mul_assoc (Polynomial.aeval a _), hcomm.eq, ← mul_assoc (Polynomial.aeval a _),
        aeval_ascPochhammer_succ_apply a k, mul_assoc ((n.choose k : A)),
        mul_assoc (Polynomial.aeval a _), aeval_ascPochhammer_succ_apply b (n - k)]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hs1 :
        ∑ k ∈ Finset.range (n + 1),
            (n.choose k : A) * (Polynomial.aeval a (ascPochhammer ℕ (k + 1)) *
              Polynomial.aeval b (ascPochhammer ℕ (n - k))) =
          ∑ k ∈ Finset.range (n + 2),
            ((if k = 0 then 0 else n.choose (k - 1)) : A) *
              (Polynomial.aeval a (ascPochhammer ℕ k) *
                Polynomial.aeval b (ascPochhammer ℕ (n + 1 - k))) := by
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.succ_sub_succ_eq_sub,
        Nat.sub_zero]
    have hs2 :
        ∑ k ∈ Finset.range (n + 1),
            (n.choose k : A) * (Polynomial.aeval a (ascPochhammer ℕ k) *
              Polynomial.aeval b (ascPochhammer ℕ (n - k + 1))) =
          ∑ k ∈ Finset.range (n + 2),
            (n.choose k : A) * (Polynomial.aeval a (ascPochhammer ℕ k) *
              Polynomial.aeval b (ascPochhammer ℕ (n + 1 - k))) := by
      rw [Finset.sum_range_succ _ (n + 1), Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n - k + 1 = n + 1 - k by omega]
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_mul, ← mul_assoc]
    congr 1
    rcases k with _ | k
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← Nat.cast_add,
        ← Nat.choose_succ_succ]

/-- Chu--Vandermonde identity for rising Pochhammer polynomials over any commutative semiring $R$:
$\langle x + y \rangle_n = \sum_{k=0}^{n} \binom{n}{k} \langle x \rangle_k
\langle y \rangle_{n - k}$. -/
theorem ascPochhammer_eval_add {R : Type*} [CommSemiring R] (x y : R) (n : ℕ) :
    (ascPochhammer R n).eval (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (ascPochhammer R k).eval x * (ascPochhammer R (n - k)).eval y := by
  simpa using ascPochhammer_aeval_add (R := R) (Commute.all x y) n

/-- Chu--Vandermonde identity for `Ring.multichoose` over any commutative binomial ring $R$:
$\mathrm{multichoose}(x + y, n) =
\sum_{k=0}^{n} \mathrm{multichoose}(x, k)\, \mathrm{multichoose}(y, n - k)$. -/
theorem multichoose_add_eq_sum {R : Type*} [CommRing R] [BinomialRing R] (x y : R) (n : ℕ) :
    Ring.multichoose (x + y) n =
      ∑ k ∈ Finset.range (n + 1), Ring.multichoose x k * Ring.multichoose y (n - k) := by
  have := BinomialRing.toHasUniqueDiv (R := R)
  apply nsmul_right_injective (Nat.factorial_ne_zero n)
  dsimp only
  rw [Ring.factorial_nsmul_multichoose_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval,
    ascPochhammer_eval_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  symm
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Nat.choose_mul_factorial_mul_factorial hkn, nsmul_eq_mul]
  push_cast
  have hx : (k.factorial : R) * Ring.multichoose x k = (ascPochhammer R k).eval x := by
    rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval]
  have hy : ((n - k).factorial : R) * Ring.multichoose y (n - k) =
      (ascPochhammer R (n - k)).eval y := by
    rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval]
  calc
    (n.choose k : R) * (k.factorial : R) * ((n - k).factorial : R) *
        (Ring.multichoose x k * Ring.multichoose y (n - k))
        = (n.choose k : R) * ((k.factorial : R) * Ring.multichoose x k) *
            (((n - k).factorial : R) * Ring.multichoose y (n - k)) := by ring
    _ = (n.choose k : R) * (ascPochhammer R k).eval x * (ascPochhammer R (n - k)).eval y := by
          rw [hx, hy]

/-- Negative-binomial Chu--Vandermonde identity
$\binom{x + y + n - 1}{n} = \sum_{k=0}^{n} \binom{x + k - 1}{k} \binom{y + n - k - 1}{n - k}$ over
any commutative binomial ring $R$. -/
theorem choose_add_add_sub_one_eq_sum {R : Type*} [CommRing R] [BinomialRing R] (x y : R)
    (n : ℕ) :
    Ring.choose (x + y + n - 1) n =
      ∑ k ∈ Finset.range (n + 1),
        Ring.choose (x + k - 1) k * Ring.choose (y + (n - k : ℕ) - 1) (n - k) := by
  simp_rw [← Ring.multichoose_eq]; exact multichoose_add_eq_sum x y n

/-- Multiplicative addition law
$\langle a \rangle_{n + m} = \langle a + m \rangle_n \langle a \rangle_m$ in any $R$-algebra $A$. -/
theorem aeval_ascPochhammer_add_eq_mul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (a : A) (m n : ℕ) :
    Polynomial.aeval a (ascPochhammer R (n + m)) =
      Polynomial.aeval (a + (m : A)) (ascPochhammer R n) *
        Polynomial.aeval a (ascPochhammer R m) := by
  rw [add_comm n m, ← ascPochhammer_mul R m n, mul_comm (ascPochhammer R m), map_mul,
    Polynomial.aeval_comp, map_add, Polynomial.aeval_X, map_natCast]

/-- Euler operator factorization
$\langle XD \rangle_{n + m} = \langle XD + m \rangle_n \langle XD \rangle_m$ and normal-ordered
expansion $\sum_{j=0}^{m} L(m, j) \langle XD + m \rangle_n X^j D^j$. -/
theorem aeval_ascPochhammer_eulerOp_add_eq_mul (m n : ℕ) :
    Polynomial.aeval eulerOp (ascPochhammer ℝ (n + m)) =
      Polynomial.aeval (eulerOp + (m : Module.End ℝ smoothFunctions)) (ascPochhammer ℝ n) *
        Polynomial.aeval eulerOp (ascPochhammer ℝ m) ∧
    Polynomial.aeval eulerOp (ascPochhammer ℝ (n + m)) =
      ∑ j ∈ Finset.range (m + 1),
        (Nat.lahNumber m j : Module.End ℝ smoothFunctions) *
          (Polynomial.aeval (eulerOp + (m : Module.End ℝ smoothFunctions)) (ascPochhammer ℝ n) *
            mulXOp ^ j * derivOp ^ j) := by
  have h1 := aeval_ascPochhammer_add_eq_mul (R := ℝ) eulerOp m n
  refine ⟨h1, ?_⟩
  rw [h1, aeval_ascPochhammer_eulerOp_eq_sum_lahNumber m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc,
    (Nat.cast_commute (Nat.lahNumber m j)
      (Polynomial.aeval (eulerOp + (m : Module.End ℝ smoothFunctions))
        (ascPochhammer ℝ n))).symm.eq]
  simp only [mul_assoc]

private lemma aeval_algebraMap_eq {A : Type*} [Semiring A] [Algebra ℝ A] (r : ℝ) (p : ℝ[X]) :
    Polynomial.aeval (algebraMap ℝ A r) p = algebraMap ℝ A (p.eval r) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp

/-- Shift-and-expand identity
$\langle XD + m \rangle_n X^j =
X^j \sum_{k=0}^{n} \binom{n}{k} \langle XD \rangle_k \langle m + j \rangle_{n - k}$ in
`Module.End ℝ smoothFunctions`. -/
theorem aeval_ascPochhammer_eulerOp_add_natCast_mul_mulXOp_pow (m n j : ℕ) :
    Polynomial.aeval (eulerOp + (m : Module.End ℝ smoothFunctions)) (ascPochhammer ℝ n) *
        mulXOp ^ j =
      mulXOp ^ j * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : Module.End ℝ smoothFunctions) *
          Polynomial.aeval eulerOp (ascPochhammer ℝ k) *
          ((m + j).ascFactorial (n - k) : Module.End ℝ smoothFunctions) := by
  rw [aeval_eulerOp_add_mul_mulXOp_pow (Nat.cast_commute m mulXOp), add_assoc, ← Nat.cast_add,
    ascPochhammer_aeval_add (Nat.cast_commute (m + j) eulerOp).symm n]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hcast : ((m + j : ℕ) : Module.End ℝ smoothFunctions) =
      algebraMap ℝ (Module.End ℝ smoothFunctions) ((m + j : ℕ) : ℝ) := by simp
  rw [hcast, aeval_algebraMap_eq, ascPochhammer_nat_eq_natCast_ascFactorial, map_natCast]

/-- Operator decomposition
$\langle XD \rangle_{n + m} = \sum_{j=0}^{m} \sum_{k=0}^{n} L(m, j) \binom{n}{k}
\langle m + j \rangle_{n - k} X^j \langle XD \rangle_k D^j$ in `Module.End ℝ smoothFunctions`. -/
theorem aeval_ascPochhammer_eulerOp_add (m n : ℕ) :
    Polynomial.aeval eulerOp (ascPochhammer ℝ (n + m)) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        (Nat.lahNumber m j : Module.End ℝ smoothFunctions) *
          (n.choose k : Module.End ℝ smoothFunctions) *
          ((m + j).ascFactorial (n - k) : Module.End ℝ smoothFunctions) *
          (mulXOp ^ j * Polynomial.aeval eulerOp (ascPochhammer ℝ k) * derivOp ^ j) := by
  rw [(aeval_ascPochhammer_eulerOp_add_eq_mul m n).2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [aeval_ascPochhammer_eulerOp_add_natCast_mul_mulXOp_pow, Finset.mul_sum, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc1 := Nat.cast_commute (n.choose k) (mulXOp ^ j)
  have hc2 := Nat.cast_commute ((m + j).ascFactorial (n - k))
    (mulXOp ^ j * Polynomial.aeval eulerOp (ascPochhammer ℝ k))
  calc
    (Nat.lahNumber m j : Module.End ℝ smoothFunctions) *
        (mulXOp ^ j * ((n.choose k : Module.End ℝ smoothFunctions) *
          Polynomial.aeval eulerOp (ascPochhammer ℝ k) *
          ((m + j).ascFactorial (n - k) : Module.End ℝ smoothFunctions)) * derivOp ^ j)
        = (Nat.lahNumber m j : Module.End ℝ smoothFunctions) *
            (((mulXOp ^ j * (n.choose k : Module.End ℝ smoothFunctions)) *
              Polynomial.aeval eulerOp (ascPochhammer ℝ k) *
              ((m + j).ascFactorial (n - k) : Module.End ℝ smoothFunctions)) * derivOp ^ j) := by
          simp only [mul_assoc]
    _ = (Nat.lahNumber m j : Module.End ℝ smoothFunctions) *
          (((n.choose k : Module.End ℝ smoothFunctions) *
            ((mulXOp ^ j * Polynomial.aeval eulerOp (ascPochhammer ℝ k)) *
              ((m + j).ascFactorial (n - k) : Module.End ℝ smoothFunctions))) * derivOp ^ j) := by
          rw [← hc1.eq]; simp only [mul_assoc]
    _ = (Nat.lahNumber m j : Module.End ℝ smoothFunctions) *
          (n.choose k : Module.End ℝ smoothFunctions) *
          ((m + j).ascFactorial (n - k) : Module.End ℝ smoothFunctions) *
          (mulXOp ^ j * Polynomial.aeval eulerOp (ascPochhammer ℝ k) * derivOp ^ j) := by
          rw [← hc2.eq]; simp only [mul_assoc]

/-- Spivey-type recurrence relation for real Lah-Bell polynomials:
$\mathrm{LB}_{n + m}(x) = \sum_{j=0}^{m} \sum_{k=0}^{n} \binom{n}{k} L(m, j)
\langle m + j \rangle_{n - k} x^j \mathrm{LB}_k(x)$ for all $m, n \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem lahBellPoly_add_real (m n : ℕ) (x : ℝ) :
    lahBellPoly x (n + m) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (Nat.lahNumber m j : ℝ) * ((m + j).ascFactorial (n - k) : ℝ) *
          x ^ j * lahBellPoly x k := by
  rw [← inv_exp_mul_aeval_ascPochhammer_eulerOp_expSmooth (n + m) x,
    aeval_ascPochhammer_eulerOp_add m n, LinearMap.sum_apply, coe_sum_smoothFunctions,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.sum_apply, coe_sum_smoothFunctions, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let c : ℕ := Nat.lahNumber m j * n.choose k * (m + j).ascFactorial (n - k)
  have hcast :
      (Nat.lahNumber m j : Module.End ℝ smoothFunctions) *
          (n.choose k : Module.End ℝ smoothFunctions) *
          ((m + j).ascFactorial (n - k) : Module.End ℝ smoothFunctions) =
        (c : Module.End ℝ smoothFunctions) := by simp [c]
  rw [hcast, end_mul_apply, end_mul_apply, end_mul_apply, derivOp_pow_expSmooth,
    natCast_end_apply, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul, mulXOp_pow_apply]
  have hk := inv_exp_mul_aeval_ascPochhammer_eulerOp_expSmooth k x
  calc
    1 / Real.exp x *
        ((c : ℝ) * (x ^ j *
          ((Polynomial.aeval eulerOp (ascPochhammer ℝ k) expSmooth : smoothFunctions) : ℝ → ℝ) x))
        = (c : ℝ) * x ^ j *
            (1 / Real.exp x *
              ((Polynomial.aeval eulerOp (ascPochhammer ℝ k) expSmooth : smoothFunctions) :
                ℝ → ℝ) x) := by ring
    _ = (c : ℝ) * x ^ j * lahBellPoly x k := by rw [hk]
    _ = (n.choose k : ℝ) * (Nat.lahNumber m j : ℝ) * ((m + j).ascFactorial (n - k) : ℝ) *
          x ^ j * lahBellPoly x k := by simp only [c, Nat.cast_mul]; ring

/-- Spivey-type polynomial identity for `lahBellPolynomial R` over any semiring $R$. -/
theorem lahBellPolynomial_add (R : Type*) [Semiring R] (m n : ℕ) :
    lahBellPolynomial R (n + m) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        Polynomial.C
          ((n.choose k * Nat.lahNumber m j * (m + j).ascFactorial (n - k) : ℕ) : R) *
          Polynomial.X ^ j * lahBellPolynomial R k := by
  have hreal : lahBellPolynomial ℝ (n + m) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        Polynomial.C
          ((n.choose k * Nat.lahNumber m j * (m + j).ascFactorial (n - k) : ℕ) : ℝ) *
          Polynomial.X ^ j * lahBellPolynomial ℝ k := by
    apply Polynomial.funext; intro x
    rw [eval_lahBellPolynomial, lahBellPoly_add_real m n x, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [eval_lahBellPolynomial]
  have hnat : lahBellPolynomial ℕ (n + m) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (n.choose k * Nat.lahNumber m j * (m + j).ascFactorial (n - k)) *
          Polynomial.X ^ j * lahBellPolynomial ℕ k := by
    ext d
    apply Nat.cast_injective (R := ℝ)
    have hd := congrArg (fun p : ℝ[X] ↦ p.coeff d) hreal
    have hmapL : lahBellPolynomial ℝ (n + m) =
        (lahBellPolynomial ℕ (n + m)).map (Nat.castRingHom ℝ) :=
      (map_lahBellPolynomial (Nat.castRingHom ℝ) (n + m)).symm
    have hmapR :
        (∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
          Polynomial.C
            ((n.choose k * Nat.lahNumber m j * (m + j).ascFactorial (n - k) : ℕ) : ℝ) *
            Polynomial.X ^ j * lahBellPolynomial ℝ k) =
          (∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
            Polynomial.C (n.choose k * Nat.lahNumber m j * (m + j).ascFactorial (n - k)) *
              Polynomial.X ^ j * lahBellPolynomial ℕ k).map (Nat.castRingHom ℝ) := by
      simp [Polynomial.map_sum, map_lahBellPolynomial]
    rw [hmapL, hmapR, Polynomial.coeff_map, Polynomial.coeff_map] at hd
    exact hd
  simpa [Polynomial.map_sum, map_lahBellPolynomial] using
    congrArg (Polynomial.map (Nat.castRingHom R)) hnat

/-- Spivey-type recurrence relation for `lahBellPoly` over any commutative semiring $R$:
$\mathrm{LB}_{n + m}(x) = \sum_{j=0}^{m} \sum_{k=0}^{n} \binom{n}{k} L(m, j)
\langle m + j \rangle_{n - k} x^j \mathrm{LB}_k(x)$. -/
theorem lahBellPoly_add {R : Type*} [CommSemiring R] (m n : ℕ) (x : R) :
    lahBellPoly x (n + m) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (Nat.lahNumber m j : R) * ((m + j).ascFactorial (n - k) : R) *
          x ^ j * lahBellPoly x k := by
  have h := congrArg (Polynomial.eval x) (lahBellPolynomial_add R m n)
  rw [eval_lahBellPolynomial, Polynomial.eval_finsetSum] at h
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [eval_lahBellPolynomial]

/-- Spivey-type recurrence relation for Lah-Bell numbers:
$\mathrm{LB}_{n + m} = \sum_{j=0}^{m} \sum_{k=0}^{n} \binom{n}{k} L(m, j)
\langle m + j \rangle_{n - k} \mathrm{LB}_k$ for all $m, n \in \mathbb{N}$. -/
theorem lahBellNumber_add (m n : ℕ) :
    lahBellNumber (n + m) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        n.choose k * Nat.lahNumber m j * (m + j).ascFactorial (n - k) * lahBellNumber k := by
  simpa using lahBellPoly_add (R := ℕ) m n 1

/-! ### Non-vacuity and boundary-sharpness benchmarks -/

/-- Concrete benchmark evaluations and hypothesis-sharpness checks for Lah-Bell numbers, Lah-Bell
polynomials, Weyl operators on `smoothFunctions`, and boundary divergence of the real Lah-Bell
exponential generating series at $t = 1$. -/
theorem lahBell_nonvacuity_and_sharpness :
    lahBellNumber 3 = 13 ∧
      lahBellPoly (2 : ℝ) 2 = 8 ∧
      derivOp * mulXOp ≠ mulXOp * derivOp ∧
      ¬ Summable (fun n : ℕ ↦ lahBellPoly (1 : ℝ) n * ((1 : ℝ) ^ n / (n.factorial : ℝ))) := by
  refine ⟨lahBellNumber_three, ?_, ?_, ?_⟩
  · rw [lahBellPoly_two]; norm_num
  · intro hcomm
    have h1 := derivOp_mul_mulXOp_sub_mulXOp_mul_derivOp
    rw [hcomm, sub_self] at h1
    have h0 := congrArg (fun T : Module.End ℝ smoothFunctions ↦
      ((T (monomialSmooth 0) : smoothFunctions) : ℝ → ℝ) 0) h1
    simp at h0
  · intro hsum
    have hshift : Summable
        (fun m : ℕ ↦
          lahBellPoly (1 : ℝ) (m + 1) * ((1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ))) :=
      (summable_nat_add_iff 1).mpr hsum
    have htend := hshift.tendsto_atTop_zero
    have hge : ∀ m : ℕ, 1 ≤
        lahBellPoly (1 : ℝ) (m + 1) * ((1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
      intro m
      rw [lahBellPoly_one_arg, one_pow, mul_one_div]
      have hle_nat : (m + 1).factorial ≤ lahBellNumber (m + 1) := by
        rw [lahBellNumber_def]
        have hmem : 1 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
        calc
          (m + 1).factorial = Nat.lahNumber (m + 1) 1 := (Nat.lahNumber_succ_one m).symm
          _ ≤ ∑ k ∈ Finset.range (m + 2), Nat.lahNumber (m + 1) k :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
      have hpos : (0 : ℝ) < ((m + 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))
      rw [le_div_iff₀ hpos, one_mul]
      exact_mod_cast hle_nat
    have hle : (1 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hge)
    linarith

end Papers.arxiv_2503_10124
