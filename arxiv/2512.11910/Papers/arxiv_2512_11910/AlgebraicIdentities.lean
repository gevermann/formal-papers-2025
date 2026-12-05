module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. L. Glasser, "Meromorphic Reduction in
   Integration", arXiv:2512.11910 (v1), https://arxiv.org/abs/2512.11910. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2512.11910/README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2512_11910.BranchCalculus
public import Papers.arxiv_2512_11910.Defs
public import Papers.arxiv_2512_11910.PolynomialIdentities

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Weight Polynomials and Main Integral Reduction Theorems

Computes the explicit weight polynomials `q_0, q_1, q_2, q_3, q_4` from the Newton–Girard power
sums `T_1, ..., T_5` (Equations (8)–(14)), proves exact degree preservation `deg q = deg p` and
reduction of non-negative weights and arbitrary poles to strictly positive weights and strictly
increasing poles, establishes the differential identity `∑_{j=0}^n x_j(u)^m x_j'(u) = q_m(u)`
(Equation (10)), and derives the main monomial, polynomial, and Cauchy–Schlömilch integral
reduction theorems (Equations (1)–(2), (10)–(14)).

## Main declarations

- `Papers.«arxiv-2512.11910».glasserWeightPoly_zero_eq` .. `glasserWeightPoly_four_eq`:
  explicit formulas for `q_0, ..., q_4`.
- `Papers.«arxiv-2512.11910».glasserPolyTransform_natDegree`: `deg q = deg p`.
- `Papers.«arxiv-2512.11910».glasserWeightPoly_nonneg_eq_reduced`: pole/weight reduction for
  arbitrary `b` and `0 ≤ a k`.
- `Papers.«arxiv-2512.11910».sum_branch_pow_mul_deriv_eq_weightPoly`: branch derivative identity
  (Equation (10)).
- `Papers.«arxiv-2512.11910».glasser_monomial_reduction`: monomial reduction (Equation (10)).
- `Papers.«arxiv-2512.11910».glasser_polynomial_reduction`: polynomial reduction (Equation (2)).
- `Papers.«arxiv-2512.11910».cauchy_schlomilch_integral`: Cauchy–Schlömilch identity
  (Equation (1)).

## Source correspondence

- `EIMT.tex` (`arXiv:2512.11910v1`), Section 1 (Equations (1)–(2))
  and Section 2 (Equations (10)–(14)).
-/

namespace Papers.arxiv_2512_11910

open Polynomial MeasureTheory Set Filter Topology

public section

private lemma degree_C_mul_le' (c : ℝ) (q : Polynomial ℝ) : (C c * q).degree ≤ q.degree :=
  (degree_mul_le _ _).trans (add_le_of_nonpos_left degree_C_le)

private lemma map_multiset_prod_X_sub_C (t : Multiset ℝ) :
    ((t.map (algebraMap ℝ ℂ)).map (fun z => X - C z)).prod =
      (t.map (fun c => X - C c)).prod.map (algebraMap ℝ ℂ) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, ih]

private lemma map_multiset_sum_pow (t : Multiset ℝ) (k : ℕ) :
    ((t.map (algebraMap ℝ ℂ)).map (fun z : ℂ => z ^ k)).sum =
      ((t.map (fun x : ℝ => x ^ k)).sum : ℂ) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Complex.coe_algebraMap,
      Complex.ofReal_add, Complex.ofReal_pow]
    rw [← Complex.coe_algebraMap, ih, Complex.coe_algebraMap]

private lemma glasserPowerSumPoly_one_eq (n : ℕ) (a b : Fin n → ℝ) :
    glasserPowerSumPoly n a b 1 = glasserRootEsymmPoly n a b 1 := by
  rw [glasserPowerSumPoly_succ]; simp

private lemma glasserPowerSumPoly_two_eq (n : ℕ) (a b : Fin n → ℝ) :
    glasserPowerSumPoly n a b 2 =
      (glasserRootEsymmPoly n a b 1) ^ 2 - C 2 * glasserRootEsymmPoly n a b 2 := by
  apply Polynomial.funext
  intro v
  rw [glasserPowerSumPoly_succ]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, pow_one, neg_one_mul]
  rw [glasserPowerSumPoly_one_eq]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C]
  ring

private lemma glasserPowerSumPoly_three_eq (n : ℕ) (a b : Fin n → ℝ) :
    glasserPowerSumPoly n a b 3 =
      (glasserRootEsymmPoly n a b 1) ^ 3 -
        C 3 * glasserRootEsymmPoly n a b 1 * glasserRootEsymmPoly n a b 2 +
        C 3 * glasserRootEsymmPoly n a b 3 := by
  apply Polynomial.funext
  intro v
  rw [glasserPowerSumPoly_succ]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc]
  simp only [Finset.mem_singleton, OfNat.one_ne_ofNat,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.sub_self,
    pow_zero, one_mul, eval_add, eval_sub, eval_mul, eval_pow, eval_C]
  norm_num [glasserPowerSumPoly_one_eq, glasserPowerSumPoly_two_eq]
  ring

private lemma glasserPowerSumPoly_four_eq (n : ℕ) (a b : Fin n → ℝ) :
    glasserPowerSumPoly n a b 4 =
      (glasserRootEsymmPoly n a b 1) ^ 4 -
        C 4 * (glasserRootEsymmPoly n a b 1) ^ 2 * glasserRootEsymmPoly n a b 2 +
        C 4 * glasserRootEsymmPoly n a b 1 * glasserRootEsymmPoly n a b 3 +
        C 2 * (glasserRootEsymmPoly n a b 2) ^ 2 -
        C 4 * glasserRootEsymmPoly n a b 4 := by
  apply Polynomial.funext
  intro v
  rw [glasserPowerSumPoly_succ]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.sub_self,
    pow_zero, one_mul, eval_add, eval_sub, eval_mul, eval_pow, eval_C]
  norm_num [glasserPowerSumPoly_one_eq, glasserPowerSumPoly_two_eq,
    glasserPowerSumPoly_three_eq]
  ring

private lemma glasserRootEsymmPoly_one_eq (n : ℕ) (a b : Fin n → ℝ) :
    glasserRootEsymmPoly n a b 1 = C (glasserCoeffBeta n b 1) + X := by
  apply Polynomial.funext
  intro v
  rw [glasserRootEsymmPoly_one_eval]
  simp only [eval_add, eval_C, eval_X]

private lemma glasserRootEsymmPoly_two_eq (n : ℕ) (a b : Fin n → ℝ) :
    glasserRootEsymmPoly n a b 2 =
      C (glasserCoeffBeta n b 2 - glasserCoeffAlpha n a 1) + C (glasserCoeffBeta n b 1) * X := by
  apply Polynomial.funext
  intro v
  rw [glasserRootEsymmPoly_two_eval]
  simp only [eval_add, eval_C, eval_mul, eval_X]
  ring

private lemma glasserRootEsymmPoly_three_eq (n : ℕ) (a b : Fin n → ℝ) :
    glasserRootEsymmPoly n a b 3 =
      C (glasserCoeffBeta n b 3 - glasserCoeffAlpha n a 1 * glasserCoeffBeta n b 1 +
        ∑ k : Fin n, a k * b k) + C (glasserCoeffBeta n b 2) * X := by
  apply Polynomial.funext
  intro v
  rw [glasserRootEsymmPoly_three_eval]
  simp only [eval_add, eval_C, eval_mul, eval_X]
  ring

private lemma glasserRootEsymmPoly_four_eq (n : ℕ) (a b : Fin n → ℝ) :
    glasserRootEsymmPoly n a b 4 =
      C (glasserCoeffBeta n b 4 - glasserCoeffAlpha n a 1 * glasserCoeffBeta n b 2 +
        glasserCoeffBeta n b 1 * ∑ k : Fin n, a k * b k - ∑ k : Fin n, a k * b k ^ 2) +
        C (glasserCoeffBeta n b 3) * X := by
  apply Polynomial.funext
  intro v
  rw [glasserRootEsymmPoly_four_eval]
  simp only [eval_add, eval_C, eval_mul, eval_X]
  ring

private lemma glasserRootEsymmPoly_deriv_eval (n : ℕ) (a b : Fin n → ℝ) {r : ℕ}
    (hr : 1 ≤ r) (u : ℝ) :
    (glasserRootEsymmPoly n a b r).derivative.eval u = glasserCoeffBeta n b (r - 1) := by
  by_cases hrn : r ≤ n + 1
  · rw [glasserRootEsymmPoly_of_mem_Icc n a b hr hrn]
    simp only [derivative_add, derivative_C, derivative_C_mul, derivative_X, zero_add, mul_one,
      eval_C]
  · rw [glasserRootEsymmPoly_of_gt n a b (by omega), derivative_zero, eval_zero,
      glasserCoeffBeta_def, Multiset.esymm_of_card_lt (by simp; omega)]

/-- Explicit algebraic formulas for the low-degree weight polynomials `q_0, q_1, q_2, q_3`
(Equations (11)–(14) of `EIMT.tex`). -/
theorem glasserWeightPoly_zero_eq (n : ℕ) (a b : Fin n → ℝ) :
    glasserWeightPoly n a b 0 = 1 := by
  apply Polynomial.funext; intro u
  rw [glasserWeightPoly_eval, glasserPowerSumPoly_one_eq, glasserRootEsymmPoly_one_eq]; simp

theorem glasserWeightPoly_one_eq (n : ℕ) (a b : Fin n → ℝ) :
    glasserWeightPoly n a b 1 = X := by
  apply Polynomial.funext; intro u
  rw [glasserWeightPoly_eval, glasserPowerSumPoly_two_eq,
    glasserRootEsymmPoly_one_eq, glasserRootEsymmPoly_two_eq]
  simp only [derivative_sub, derivative_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    derivative_add, derivative_C, derivative_X, derivative_C_mul, zero_add, mul_one,
    eval_sub, eval_mul, eval_add, eval_C, eval_X]
  ring

theorem glasserWeightPoly_two_eq (n : ℕ) (a b : Fin n → ℝ) :
    glasserWeightPoly n a b 2 = X ^ 2 + C (glasserCoeffAlpha n a 1) := by
  apply Polynomial.funext; intro u
  rw [glasserWeightPoly_eval, glasserPowerSumPoly_three_eq,
    glasserRootEsymmPoly_one_eq, glasserRootEsymmPoly_two_eq, glasserRootEsymmPoly_three_eq]
  simp only [derivative_add, derivative_sub, derivative_pow, derivative_mul, derivative_C,
    derivative_X, Nat.cast_ofNat, Nat.reduceSub, zero_add, mul_one,
    zero_mul, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  ring

theorem glasserWeightPoly_three_eq (n : ℕ) (a b : Fin n → ℝ) :
    glasserWeightPoly n a b 3 =
      X ^ 3 + C (2 * glasserCoeffAlpha n a 1) * X + C (∑ k : Fin n, a k * b k) := by
  apply Polynomial.funext; intro u
  rw [glasserWeightPoly_eval, glasserPowerSumPoly_four_eq,
    glasserRootEsymmPoly_one_eq, glasserRootEsymmPoly_two_eq, glasserRootEsymmPoly_three_eq]
  simp only [derivative_add, derivative_sub, derivative_pow, derivative_mul, derivative_C,
    derivative_X, Nat.cast_ofNat, zero_add, mul_one, zero_mul, eval_add, eval_sub, eval_mul,
    eval_pow, eval_C, eval_X, glasserRootEsymmPoly_deriv_eval n a b (r := 4) (by omega) u]
  ring

/-- Explicit formula for the degree-4 weight polynomial `q_4(u)`. -/
theorem glasserWeightPoly_four_eq (n : ℕ) (a b : Fin n → ℝ) :
    glasserWeightPoly n a b 4 =
      X ^ 4 + C (3 * glasserCoeffAlpha n a 1) * X ^ 2 +
        C (2 * ∑ k : Fin n, a k * b k) * X +
        C (glasserCoeffAlpha n a 1 ^ 2 + ∑ k : Fin n, a k * b k ^ 2) := by
  apply Polynomial.funext; intro u
  have hT5 : glasserPowerSumPoly n a b 5 =
      (glasserRootEsymmPoly n a b 1) ^ 5 -
        C 5 * (glasserRootEsymmPoly n a b 1) ^ 3 * glasserRootEsymmPoly n a b 2 +
        C 5 * (glasserRootEsymmPoly n a b 1) ^ 2 * glasserRootEsymmPoly n a b 3 +
        C 5 * glasserRootEsymmPoly n a b 1 * (glasserRootEsymmPoly n a b 2) ^ 2 -
        C 5 * glasserRootEsymmPoly n a b 1 * glasserRootEsymmPoly n a b 4 -
        C 5 * glasserRootEsymmPoly n a b 2 * glasserRootEsymmPoly n a b 3 +
        C 5 * glasserRootEsymmPoly n a b 5 := by
    apply Polynomial.funext; intro v
    rw [glasserPowerSumPoly_succ, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.sub_self,
      pow_zero, one_mul, eval_add, eval_sub, eval_mul, eval_pow, eval_C]
    norm_num [glasserPowerSumPoly_one_eq, glasserPowerSumPoly_two_eq,
      glasserPowerSumPoly_three_eq, glasserPowerSumPoly_four_eq]
    ring
  rw [glasserWeightPoly_eval, hT5, glasserRootEsymmPoly_one_eq, glasserRootEsymmPoly_two_eq,
    glasserRootEsymmPoly_three_eq, glasserRootEsymmPoly_four_eq]
  simp only [derivative_add, derivative_sub, derivative_pow, derivative_mul, derivative_C,
    derivative_X, Nat.cast_ofNat, zero_add, mul_one, zero_mul, eval_add, eval_sub, eval_mul,
    eval_pow, eval_C, eval_X, glasserRootEsymmPoly_deriv_eval n a b (r := 5) (by omega) u]
  ring

private lemma glasserPowerSumPoly_natDegree_and_leadingCoeff (n : ℕ) (a b : Fin n → ℝ) :
    ∀ k : ℕ, 1 ≤ k →
      (glasserPowerSumPoly n a b k).natDegree = k ∧
        (glasserPowerSumPoly n a b k).leadingCoeff = 1 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
    rw [glasserPowerSumPoly_succ]
    have hS1 : glasserRootEsymmPoly n a b 1 = X + C (glasserCoeffBeta n b 1) := by
      rw [glasserRootEsymmPoly_one_eq, add_comm]
    have hS_deg : ∀ r : ℕ, (glasserRootEsymmPoly n a b r).degree ≤ 1 := by
      intro r
      by_cases hr0 : r = 0
      · subst hr0; rw [glasserRootEsymmPoly_zero]
        exact degree_one_le.trans (WithBot.coe_le_coe.mpr zero_le_one)
      · by_cases hr_le : r ≤ n + 1
        · rw [glasserRootEsymmPoly_of_mem_Icc n a b (Nat.pos_of_ne_zero hr0) hr_le]
          exact (degree_add_le _ _).trans (max_le
            (degree_C_le.trans (WithBot.coe_le_coe.mpr zero_le_one))
            ((degree_C_mul_le' _ _).trans degree_X_le))
        · rw [glasserRootEsymmPoly_of_gt n a b (Nat.not_le.mp hr_le)]; simp
    cases m with
    | zero =>
      simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, zero_add, pow_zero,
        Nat.cast_zero, one_mul, map_one, hS1]
      exact ⟨natDegree_X_add_C _, monic_X_add_C _⟩
    | succ m' =>
      rw [show Finset.Icc 1 (m' + 1) = insert 1 (Finset.Icc 2 (m' + 1)) by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      simp only [Nat.sub_self, pow_zero, map_one, one_mul]
      obtain ⟨hdeg_prev, hlc_prev⟩ := ih (m' + 1) (by omega) (by omega)
      have h1_monic : (glasserRootEsymmPoly n a b 1).Monic := by
        rw [hS1]; exact monic_X_add_C _
      have hmain_monic : (glasserRootEsymmPoly n a b 1 *
          glasserPowerSumPoly n a b (m' + 1)).Monic :=
        h1_monic.mul (Monic.def.mpr hlc_prev)
      have hmain_deg : (glasserRootEsymmPoly n a b 1 *
          glasserPowerSumPoly n a b (m' + 1)).natDegree = m' + 2 := by
        rw [h1_monic.natDegree_mul (Monic.def.mpr hlc_prev), hS1, natDegree_X_add_C, hdeg_prev]
        omega
      let rest : Polynomial ℝ :=
        (∑ r ∈ Finset.Icc 2 (m' + 1),
          C ((-1 : ℝ) ^ (r - 1)) * glasserRootEsymmPoly n a b r *
            glasserPowerSumPoly n a b (m' + 2 - r)) +
        C ((-1 : ℝ) ^ (m' + 1) * (((m' + 1 : ℕ) : ℝ) + 1)) *
          glasserRootEsymmPoly n a b (m' + 2)
      have hrest_deg : rest.degree < (m' + 2 : WithBot ℕ) := by
        refine (degree_add_le _ _).trans_lt (max_lt ?_
          (((degree_C_mul_le' _ _).trans (hS_deg (m' + 2))).trans_lt (by norm_cast; omega)))
        refine (degree_sum_le _ _).trans_lt
          ((Finset.sup_lt_iff (WithBot.bot_lt_coe (m' + 2))).mpr fun r hr => ?_)
        rw [Finset.mem_Icc] at hr
        obtain ⟨hd_r, _⟩ := ih (m' + 2 - r) (by omega) (by omega)
        have h2 : (glasserPowerSumPoly n a b (m' + 2 - r)).degree ≤ (m' + 2 - r : ℕ) := by
          rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (by omega : 0 < _)), hd_r]
        calc
          (C ((-1 : ℝ) ^ (r - 1)) * glasserRootEsymmPoly n a b r *
              glasserPowerSumPoly n a b (m' + 2 - r)).degree ≤
            (C ((-1 : ℝ) ^ (r - 1)) * glasserRootEsymmPoly n a b r).degree +
              (glasserPowerSumPoly n a b (m' + 2 - r)).degree := degree_mul_le _ _
          _ ≤ 1 + ((m' + 2 - r : ℕ) : WithBot ℕ) :=
            add_le_add ((degree_C_mul_le' _ _).trans (hS_deg r)) h2
          _ < (m' + 2 : WithBot ℕ) := by norm_cast; omega
      have htotal_eq :
          glasserRootEsymmPoly n a b 1 * glasserPowerSumPoly n a b (m' + 1 + 1 - 1) +
            ∑ r ∈ Finset.Icc 2 (m' + 1),
              C ((-1 : ℝ) ^ (r - 1)) * glasserRootEsymmPoly n a b r *
                glasserPowerSumPoly n a b (m' + 1 + 1 - r) +
            C ((-1 : ℝ) ^ (m' + 1) * (((m' + 1 : ℕ) : ℝ) + 1)) *
              glasserRootEsymmPoly n a b (m' + 1 + 1) =
          glasserRootEsymmPoly n a b 1 * glasserPowerSumPoly n a b (m' + 1) + rest := by
        simp only [show m' + 1 + 1 - 1 = m' + 1 by omega,
          show ∀ r : ℕ, m' + 1 + 1 - r = m' + 2 - r from fun r => by omega]
        dsimp [rest]; ring
      rw [htotal_eq]
      have hlt_deg : rest.degree <
          (glasserRootEsymmPoly n a b 1 * glasserPowerSumPoly n a b (m' + 1)).degree := by
        rw [degree_eq_natDegree hmain_monic.ne_zero, hmain_deg]; exact hrest_deg
      exact ⟨(natDegree_add_eq_left_of_degree_lt hlt_deg).trans hmain_deg,
        by rw [add_comm, leadingCoeff_add_of_degree_lt hlt_deg]; exact hmain_monic⟩

private lemma glasserPowerSumPoly_succ_deriv_info (n : ℕ) (a b : Fin n → ℝ) (m : ℕ) :
    (glasserPowerSumPoly n a b (m + 1)).derivative.natDegree = m ∧
      (glasserPowerSumPoly n a b (m + 1)).derivative.leadingCoeff = (m : ℝ) + 1 := by
  obtain ⟨hdeg, hlc⟩ := glasserPowerSumPoly_natDegree_and_leadingCoeff n a b (m + 1) (by omega)
  have hcoeff_succ : (glasserPowerSumPoly n a b (m + 1)).coeff (m + 1) = 1 := by
    rw [leadingCoeff, hdeg] at hlc; exact hlc
  have hcoeff_m : (glasserPowerSumPoly n a b (m + 1)).derivative.coeff m = (m : ℝ) + 1 := by
    rw [coeff_derivative, hcoeff_succ, one_mul]
  have hdeg_d : (glasserPowerSumPoly n a b (m + 1)).derivative.natDegree = m := by
    apply le_antisymm
    · have hlt := natDegree_derivative_lt
        (show (glasserPowerSumPoly n a b (m + 1)).natDegree ≠ 0 by omega)
      omega
    · exact le_natDegree_of_ne_zero (by rw [hcoeff_m]; positivity)
  exact ⟨hdeg_d, by rw [leadingCoeff, hdeg_d, hcoeff_m]⟩

/-- Every weight polynomial `q_m` is monic of exact degree `m` (Section 1 of `EIMT.tex`). -/
theorem glasserWeightPoly_monic (n : ℕ) (a b : Fin n → ℝ) (m : ℕ) :
    (glasserWeightPoly n a b m).Monic := by
  obtain ⟨_, hlc⟩ := glasserPowerSumPoly_succ_deriv_info n a b m
  have h1 : (C (1 / ((m : ℝ) + 1))).leadingCoeff = 1 / ((m : ℝ) + 1) := leadingCoeff_C _
  rw [glasserWeightPoly_def, Monic, leadingCoeff_mul', h1, hlc]
  · exact one_div_mul_cancel (by positivity)
  · rw [h1, hlc]; positivity

theorem glasserWeightPoly_natDegree (n : ℕ) (a b : Fin n → ℝ) (m : ℕ) :
    (glasserWeightPoly n a b m).natDegree = m := by
  obtain ⟨hdeg, _⟩ := glasserPowerSumPoly_succ_deriv_info n a b m
  rw [glasserWeightPoly_def, natDegree_C_mul (by positivity), hdeg]

/-- The polynomial transform `p ↦ q` preserves polynomial degree (`deg q = deg p`)
(Section 1, Equation (2) of `EIMT.tex`). -/
theorem glasserPolyTransform_natDegree (n : ℕ) (a b : Fin n → ℝ) (p : Polynomial ℝ) :
    (glasserPolyTransform n a b p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · subst hp; simp [glasserPolyTransform_def]
  · rw [glasserPolyTransform_def, Polynomial.sum_def]
    have hmem : p.natDegree ∈ p.support := natDegree_mem_support_of_ne_zero hp
    rw [← Finset.add_sum_erase _ _ hmem]
    have hlead_term : (C (p.coeff p.natDegree) * glasserWeightPoly n a b p.natDegree).natDegree =
        p.natDegree := by
      have hlc : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp
      rw [natDegree_C_mul hlc, glasserWeightPoly_natDegree]
    have hlead_deg : (C (p.coeff p.natDegree) * glasserWeightPoly n a b p.natDegree).degree =
        (p.natDegree : WithBot ℕ) := by
      have hne : C (p.coeff p.natDegree) * glasserWeightPoly n a b p.natDegree ≠ 0 :=
        mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp))
          (glasserWeightPoly_monic n a b p.natDegree).ne_zero
      rw [degree_eq_natDegree hne, hlead_term]
    have hrest_deg : (∑ m ∈ p.support.erase p.natDegree,
        C (p.coeff m) * glasserWeightPoly n a b m).degree <
        (C (p.coeff p.natDegree) * glasserWeightPoly n a b p.natDegree).degree := by
      rw [hlead_deg]
      refine (degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe p.natDegree)).mpr fun m hm => ?_
      rw [Finset.mem_erase, mem_support_iff] at hm
      have hne_m : C (p.coeff m) * glasserWeightPoly n a b m ≠ 0 :=
        mul_ne_zero (C_ne_zero.mpr hm.2) (glasserWeightPoly_monic n a b m).ne_zero
      rw [degree_eq_natDegree hne_m, natDegree_C_mul hm.2, glasserWeightPoly_natDegree]
      exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne (le_natDegree_of_ne_zero hm.2) hm.1)
    rw [natDegree_add_eq_left_of_degree_lt hrest_deg, hlead_term]

/-- Reduction of non-negative weights and arbitrary poles `(n, a, b)` to strictly positive
weights and strictly increasing poles `(M, a', b')` preserving `glasserMap` a.e. and all
weight polynomials `glasserWeightPoly`. -/
theorem glasserWeightPoly_nonneg_eq_reduced (n : ℕ) (a b : Fin n → ℝ) (ha : ∀ k, 0 ≤ a k) :
    ∃ (M : ℕ) (a' b' : Fin M → ℝ),
      (∀ i, 0 < a' i) ∧ StrictMono b' ∧
        glasserMap n a b =ᵐ[volume] glasserMap M a' b' ∧
        ∀ m : ℕ, glasserWeightPoly n a b m = glasserWeightPoly M a' b' m := by
  classical
  let B : Finset ℝ := Finset.image b Finset.univ
  let S : Finset ℝ := B.filter (fun c => ∑ k : Fin n with b k = c, a k ≠ 0)
  let M : ℕ := S.card
  let emb : Fin M ↪o ℝ := S.orderEmbOfFin rfl
  let b' : Fin M → ℝ := fun i => emb i
  let a' : Fin M → ℝ := fun i => ∑ k : Fin n with b k = b' i, a k
  have hb' : StrictMono b' := emb.strictMono
  have ha' : ∀ i, 0 < a' i := fun i =>
    lt_of_le_of_ne (Finset.sum_nonneg fun k _ => ha k)
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl i)).2.symm
  have hmap_pt : ∀ x : ℝ, x ∉ B → glasserMap n a b x = glasserMap M a' b' x := by
    intro x _
    simp only [glasserMap_apply]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := B) (g := b)
      (fun k _ => Finset.mem_image_of_mem b (Finset.mem_univ k))]
    have hfib : ∀ c ∈ B, (∑ k : Fin n with b k = c, a k / (x - b k)) =
        (∑ k : Fin n with b k = c, a k) / (x - c) := fun c _ => by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    have hsub : S ⊆ B := Finset.filter_subset _ B
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_subset hsub]
    · symm
      refine Finset.sum_bij (s := Finset.univ) (t := S) (fun i _ => b' i)
        (fun i _ => Finset.orderEmbOfFin_mem S rfl i)
        (fun _ _ _ _ h => emb.injective h)
        (fun (c : ℝ) (hc : c ∈ S) => ?_) (fun _ _ => rfl)
      have hc_mem : c ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hc
      obtain ⟨i, rfl⟩ := hc_mem
      exact ⟨i, Finset.mem_univ i, rfl⟩
    · intro c hcB hcS
      simp only [S, Finset.mem_filter, hcB, true_and, not_not] at hcS
      rw [hcS, zero_div]
  have hmap_ae : glasserMap n a b =ᵐ[volume] glasserMap M a' b' :=
    (ae_iff.mpr (by simpa using B.measure_zero volume)).mono hmap_pt
  refine ⟨M, a', b', ha', hb', hmap_ae, fun m => ?_⟩
  let E : Multiset ℝ := Finset.univ.val.map b - Finset.univ.val.map b'
  have hle : Finset.univ.val.map b' ≤ Finset.univ.val.map b := by
    rw [Multiset.le_iff_count]
    intro c
    by_cases hc : c ∈ Finset.univ.val.map b'
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hc
      have hnodup : (Finset.univ.val.map b').Nodup :=
        (Finset.univ : Finset (Fin M)).nodup.map emb.injective
      have hc1 : (Finset.univ.val.map b').count (b' i) ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp hnodup (b' i)
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp
        (Finset.filter_subset _ B (Finset.orderEmbOfFin_mem S rfl i))
      have hc2 : 1 ≤ (Finset.univ.val.map b).count (b' i) :=
        Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, hk⟩)
      omega
    · rw [Multiset.count_eq_zero.mpr hc]; exact Nat.zero_le _
  have hE_add : E + Finset.univ.val.map b' = Finset.univ.val.map b :=
    Multiset.sub_add_cancel hle
  have hE_card : E.card + M = n := by
    have h := congrArg Multiset.card hE_add; simpa using h
  let Q : Polynomial ℝ := (E.map (fun c => X - C c)).prod
  have hchar_eq : ∀ u : ℝ, glasserCharPoly n a b u = Q * glasserCharPoly M a' b' u := by
    intro u
    by_contra hne
    have hdiff_ne : glasserCharPoly n a b u - Q * glasserCharPoly M a' b' u ≠ 0 :=
      sub_ne_zero.mpr hne
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset
      (B ∪ (glasserCharPoly n a b u - Q * glasserCharPoly M a' b' u).roots.toFinset)
    simp only [Finset.mem_union, Multiset.mem_toFinset, mem_roots', ne_eq, hdiff_ne,
      not_false_eq_true, IsRoot.def, true_and, not_or] at hx
    have hxb : ∀ k : Fin n, x ≠ b k := fun k h =>
      hx.1 (h ▸ Finset.mem_image_of_mem b (Finset.mem_univ k))
    have hxb' : ∀ i : Fin M, x ≠ b' i := fun i h =>
      hx.1 (h ▸ Finset.filter_subset _ B (Finset.orderEmbOfFin_mem S rfl i))
    have hprod_b : (∏ k : Fin n, (x - b k)) = Q.eval x * ∏ i : Fin M, (x - b' i) := by
      have h1 : (∏ k : Fin n, (x - b k)) = ((Finset.univ.val.map b).map (fun c => x - c)).prod := by
        rw [Multiset.map_map]; rfl
      have h2 : (∏ i : Fin M, (x - b' i)) =
          ((Finset.univ.val.map b').map (fun c => x - c)).prod := by
        rw [Multiset.map_map]; rfl
      have hQ : Q.eval x = (E.map (fun c => x - c)).prod := by
        simp [Q, eval_multiset_prod, Multiset.map_map]
      rw [h1, ← hE_add, Multiset.map_add, Multiset.prod_add, hQ, h2]
    apply hx.2
    rw [eval_sub, eval_mul, glasserCharPoly_eval_eq n a b u hxb,
      glasserCharPoly_eval_eq M a' b' u hxb', hmap_pt x hx.1, hprod_b]
    ring
  have hpow_eq : ∀ k : ℕ, glasserPowerSumPoly n a b k =
      glasserPowerSumPoly M a' b' k + C ((E.map (fun x : ℝ => x ^ k)).sum) := by
    intro k
    apply Polynomial.funext; intro u
    let P : Polynomial ℂ := glasserCharPolyComplex M a' b' u
    have hP_eq : P = (glasserCharPoly M a' b' u).map (algebraMap ℝ ℂ) :=
      (glasserCharPolyComplex_ofReal M a' b' u).symm
    have hP_monic : P.Monic := hP_eq ▸ (glasserCharPoly_monic M a' b' u).map (algebraMap ℝ ℂ)
    have hP_deg : P.natDegree = M + 1 := by
      rw [hP_eq, natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
        glasserCharPoly_natDegree]
    have hP_splits : P.Splits := IsAlgClosed.splits P
    have hP_card : P.roots.card = M + 1 :=
      (Polynomial.splits_iff_card_roots.mp hP_splits).trans hP_deg
    have hP_prod : (P.roots.map (fun z => X - C z)).prod = P :=
      (hP_splits.eq_prod_roots_of_monic hP_monic).symm
    let sAll : Multiset ℂ := E.map (algebraMap ℝ ℂ) + P.roots
    have hsAll_card : sAll.card = n + 1 := by
      simp only [sAll, Multiset.card_add, Multiset.card_map, hP_card]; omega
    have hsAll_prod : (sAll.map (fun z => X - C z)).prod = glasserCharPolyComplex n a b u := by
      rw [Multiset.map_add, Multiset.prod_add, map_multiset_prod_X_sub_C, hP_prod, hP_eq,
        ← Polynomial.map_mul, ← hchar_eq u, glasserCharPolyComplex_ofReal]
    have h1 := glasserCharPoly_complex_powerSum_eval sAll hsAll_card hsAll_prod k
    have h2 := glasserCharPoly_complex_powerSum_eval P.roots hP_card hP_prod k
    have hsum : (sAll.map (fun z : ℂ => z ^ k)).sum =
        ((E.map (fun x : ℝ => x ^ k)).sum : ℂ) + (P.roots.map (fun z : ℂ => z ^ k)).sum := by
      rw [Multiset.map_add, Multiset.sum_add, map_multiset_sum_pow]
    rw [hsum, ← h2, add_comm] at h1
    rw [eval_map, ← Complex.coe_algebraMap, eval₂_at_apply, Complex.coe_algebraMap] at h1
    rw [eval_map, ← Complex.coe_algebraMap, eval₂_at_apply, Complex.coe_algebraMap] at h1
    apply Complex.ofReal_injective
    simpa [eval_add, eval_C] using h1
  have hderiv : (glasserPowerSumPoly n a b (m + 1)).derivative =
      (glasserPowerSumPoly M a' b' (m + 1)).derivative := by
    rw [hpow_eq (m + 1), derivative_add, derivative_C, add_zero]
  rw [glasserWeightPoly_def, glasserWeightPoly_def, hderiv]

private lemma hasDerivAt_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (f' : ι → ℝ) (u : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) u) :
    HasDerivAt (fun v : ℝ => ∑ i ∈ s, f i v) (∑ i ∈ s, f' i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const u (0 : ℝ)
  | @insert k t hk ih =>
    have hfun : (fun v : ℝ => ∑ i ∈ insert k t, f i v) =
        fun v : ℝ => f k v + ∑ i ∈ t, f i v := by
      ext v; exact Finset.sum_insert hk
    rw [hfun, Finset.sum_insert hk]
    exact HasDerivAt.add (hf k (Finset.mem_insert_self k t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Core differential identity: `∑_{j=0}^n x_j(u)^m x_j'(u) = q_m(u)`
(Equation (10) of `EIMT.tex`). -/
theorem sum_branch_pow_mul_deriv_eq_weightPoly {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (m : ℕ) (u : ℝ) :
    (∑ j : Fin (n + 1),
      (glasserBranch a b ha hb j u) ^ m * deriv (glasserBranch a b ha hb j) u) =
      (glasserWeightPoly n a b m).eval u := by
  have h1 : HasDerivAt (fun v : ℝ => (glasserPowerSumPoly n a b (m + 1)).eval v)
      ((glasserPowerSumPoly n a b (m + 1)).derivative.eval u) u :=
    (glasserPowerSumPoly n a b (m + 1)).hasDerivAt u
  have h2 : HasDerivAt (fun v : ℝ => ∑ j : Fin (n + 1), (glasserBranch a b ha hb j v) ^ (m + 1))
      (∑ j : Fin (n + 1), ((m : ℝ) + 1) * (glasserBranch a b ha hb j u) ^ m *
        deriv (glasserBranch a b ha hb j) u) u := by
    refine hasDerivAt_finset_sum_real Finset.univ _ _ u fun j _ => ?_
    have hj := hasDerivAt_glasserBranch ha hb j u
    have hpow := hj.pow (m + 1)
    rw [hj.deriv]
    convert hpow using 1
    push_cast
    ring
  have heq_fn : (fun v : ℝ => (glasserPowerSumPoly n a b (m + 1)).eval v) =
      (fun v : ℝ => ∑ j : Fin (n + 1), (glasserBranch a b ha hb j v) ^ (m + 1)) := by
    ext v
    rw [glasserPowerSumPoly_eval ha hb (m + 1) v, glasserPowerSum_apply]
  rw [heq_fn] at h1
  have huniq := h1.unique h2
  rw [glasserWeightPoly_eval, huniq]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private lemma integrable_branch_mul_of_integrable {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) {g F : ℝ → ℝ}
    (hgF : Integrable (fun x : ℝ => g x * F (glasserMap n a b x))) (j : Fin (n + 1)) :
    Integrable (fun u : ℝ =>
      (g (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u) * F u) := by
  have hj := (integrableOn_glasserInterval_iff ha hb j
    (fun x : ℝ => g x * F (glasserMap n a b x))).mp hgF.integrableOn
  refine hj.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [glasserMap_glasserBranch]
  ring

private lemma integrable_finset_sum_general {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun x : ℝ => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    have hfun : (fun x : ℝ => ∑ i ∈ insert k t, f i x) =
        fun x : ℝ => f k x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hk
    rw [hfun]
    exact (hf k (Finset.mem_insert_self k t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ x : ℝ, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    have hfun : (fun x : ℝ => ∑ i ∈ insert k t, f i x) =
        fun x : ℝ => f k x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hk
    rw [hfun, Finset.sum_insert hk, integral_add (hf k (Finset.mem_insert_self k t))
      (integrable_finset_sum_general t f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- General branch-sum change-of-variables formula for `∫ x, g x * F (u(x))`. -/
theorem integral_mul_comp_glasserMap_eq_sum {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) {g F : ℝ → ℝ}
    (hgF : Integrable (fun x : ℝ => g x * F (glasserMap n a b x))) :
    ∫ x : ℝ, g x * F (glasserMap n a b x) =
      ∫ u : ℝ,
        (∑ j : Fin (n + 1),
          g (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u) * F u := by
  rw [integral_eq_sum_glasserInterval hb hgF]
  have hterm : ∀ j : Fin (n + 1),
      (∫ x in glasserInterval n b j, g x * F (glasserMap n a b x)) =
        ∫ u : ℝ,
          (g (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u) * F u := by
    intro j; rw [setIntegral_glasserInterval_eq ha hb j]
    congr 1 with u; rw [glasserMap_glasserBranch]; ring
  simp_rw [hterm]
  rw [← integral_finset_sum_real Finset.univ _
    (fun j _ => integrable_branch_mul_of_integrable ha hb hgF j)]
  congr 1 with u; rw [Finset.sum_mul]

private lemma sum_branch_poly_mul_deriv_eq_transform {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ k, 0 < a k) (hb : StrictMono b) (p : Polynomial ℝ) (u : ℝ) :
    (∑ j : Fin (n + 1),
      p.eval (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u) =
      (glasserPolyTransform n a b p).eval u := by
  rw [glasserPolyTransform_eval, Polynomial.sum_def]
  conv_lhs =>
    arg 2; ext j
    rw [eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [sum_branch_pow_mul_deriv_eq_weightPoly ha hb m u]

/-- Integrability of the transformed integrand `(glasserPolyTransform n a b p).eval u * F u`
under the single integrability hypothesis `Integrable (fun x => p.eval x * F (glasserMap n a b x))`.
-/
theorem integrable_glasserPolyTransform_of_integrable {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ k, 0 ≤ a k) (p : Polynomial ℝ) {F : ℝ → ℝ}
    (hF : Integrable (fun x : ℝ => p.eval x * F (glasserMap n a b x))) :
    Integrable (fun u : ℝ => (glasserPolyTransform n a b p).eval u * F u) := by
  obtain ⟨M, a', b', ha', hb', hmap, hq⟩ := glasserWeightPoly_nonneg_eq_reduced n a b ha
  have hF' : Integrable (fun x : ℝ => p.eval x * F (glasserMap M a' b' x)) := by
    refine hF.congr (hmap.mono fun x hx => ?_)
    dsimp only; rw [hx]
  have hsum : Integrable (fun u : ℝ =>
      (∑ j : Fin (M + 1),
        p.eval (glasserBranch a' b' ha' hb' j u) *
          deriv (glasserBranch a' b' ha' hb' j) u) * F u) := by
    simp_rw [Finset.sum_mul]
    exact integrable_finset_sum_general Finset.univ _
      (fun j _ => integrable_branch_mul_of_integrable ha' hb' hF' j)
  have hpoly : glasserPolyTransform n a b p = glasserPolyTransform M a' b' p := by
    simp only [glasserPolyTransform_def, hq]
  rw [hpoly]
  refine hsum.congr (Filter.Eventually.of_forall fun u => ?_)
  dsimp only; rw [sum_branch_poly_mul_deriv_eq_transform ha' hb' p u]

/-- Main polynomial reduction theorem (Equation (2) of `EIMT.tex`):
`∫ x, p(x) * F (u(x)) = ∫ u, q(u) * F u` where `q = glasserPolyTransform n a b p` satisfies
`q.natDegree = p.natDegree`. -/
theorem glasser_polynomial_reduction {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    (p : Polynomial ℝ) {F : ℝ → ℝ}
    (hF : Integrable (fun x : ℝ => p.eval x * F (glasserMap n a b x))) :
    ∫ x : ℝ, p.eval x * F (glasserMap n a b x) =
      ∫ u : ℝ, (glasserPolyTransform n a b p).eval u * F u := by
  obtain ⟨M, a', b', ha', hb', hmap, hq⟩ := glasserWeightPoly_nonneg_eq_reduced n a b ha
  have hF' : Integrable (fun x : ℝ => p.eval x * F (glasserMap M a' b' x)) := by
    refine hF.congr (hmap.mono fun x hx => ?_)
    dsimp only; rw [hx]
  have hpoly : glasserPolyTransform n a b p = glasserPolyTransform M a' b' p := by
    simp only [glasserPolyTransform_def, hq]
  have hint_eq : ∫ x : ℝ, p.eval x * F (glasserMap n a b x) =
      ∫ x : ℝ, p.eval x * F (glasserMap M a' b' x) := by
    refine integral_congr_ae (hmap.mono fun x hx => ?_)
    dsimp only; rw [hx]
  rw [hint_eq, integral_mul_comp_glasserMap_eq_sum ha' hb' hF', hpoly]
  congr 1 with u
  rw [sum_branch_poly_mul_deriv_eq_transform ha' hb' p u]

/-- Main monomial reduction theorem (Equation (10) of `EIMT.tex`):
`∫ x, x^m * F (u(x)) = ∫ u, q_m(u) * F u`. -/
theorem glasser_monomial_reduction {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    (m : ℕ) {F : ℝ → ℝ}
    (hF : Integrable (fun x : ℝ => x ^ m * F (glasserMap n a b x))) :
    ∫ x : ℝ, x ^ m * F (glasserMap n a b x) =
      ∫ u : ℝ, (glasserWeightPoly n a b m).eval u * F u := by
  have hred := glasser_polynomial_reduction ha (X ^ m)
    (by simpa only [eval_X_pow] using hF)
  have htr : glasserPolyTransform n a b (X ^ m) = glasserWeightPoly n a b m := by
    apply Polynomial.funext; intro u
    rw [glasserPolyTransform_eval, Polynomial.sum_def, support_X_pow, Finset.sum_singleton,
      coeff_X_pow_self, one_mul]
  rw [htr] at hred
  simpa only [eval_X_pow] using hred

/-- Degree-0 reduction identity: `∫ x, F (u(x)) = ∫ x, F x` (Equation (11) of `EIMT.tex`). -/
theorem glasser_integral_deg_zero {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    {F : ℝ → ℝ} (hF : Integrable (fun x : ℝ => F (glasserMap n a b x))) :
    ∫ x : ℝ, F (glasserMap n a b x) = ∫ x : ℝ, F x := by
  have h := glasser_monomial_reduction ha 0 (by simpa only [pow_zero, one_mul] using hF)
  rw [glasserWeightPoly_zero_eq] at h
  simpa only [pow_zero, one_mul, eval_one] using h

/-- Degree-1 reduction identity: `∫ x, x * F (u(x)) = ∫ x, x * F x`
(Equation (12) of `EIMT.tex`). -/
theorem glasser_integral_deg_one {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    {F : ℝ → ℝ} (hF : Integrable (fun x : ℝ => x * F (glasserMap n a b x))) :
    ∫ x : ℝ, x * F (glasserMap n a b x) = ∫ x : ℝ, x * F x := by
  have h := glasser_monomial_reduction ha 1 (by simpa using hF)
  rw [glasserWeightPoly_one_eq] at h
  simpa using h

/-- Degree-2 reduction identity: `∫ x, x^2 * F (u(x)) = ∫ x, (x^2 + α_1) * F x`
(Equation (13) of `EIMT.tex`). -/
theorem glasser_integral_deg_two {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    {F : ℝ → ℝ} (hF : Integrable (fun x : ℝ => x ^ 2 * F (glasserMap n a b x))) :
    ∫ x : ℝ, x ^ 2 * F (glasserMap n a b x) =
      ∫ x : ℝ, (x ^ 2 + ∑ k : Fin n, a k) * F x := by
  have h := glasser_monomial_reduction ha 2 hF
  rw [glasserWeightPoly_two_eq, glasserCoeffAlpha_one] at h
  simpa only [eval_add, eval_pow, eval_X, eval_C] using h

/-- Degree-3 reduction identity:
`∫ x, x^3 * F (u(x)) = ∫ x, (x^3 + 2 α_1 x + ∑_k a_k b_k) * F x`
(Equation (14) of `EIMT.tex`). -/
theorem glasser_integral_deg_three {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    {F : ℝ → ℝ} (hF : Integrable (fun x : ℝ => x ^ 3 * F (glasserMap n a b x))) :
    ∫ x : ℝ, x ^ 3 * F (glasserMap n a b x) =
      ∫ x : ℝ, (x ^ 3 + 2 * (∑ k : Fin n, a k) * x + ∑ k : Fin n, a k * b k) * F x := by
  have h := glasser_monomial_reduction ha 3 hF
  rw [glasserWeightPoly_three_eq, glasserCoeffAlpha_one] at h
  simpa only [eval_add, eval_mul, eval_pow, eval_X, eval_C] using h

/-- Integrability equivalence under Glasser's meromorphic transformation for non-negative
weights `a_k ≥ 0`. -/
theorem integrable_comp_glasserMap_iff {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    {F : ℝ → ℝ} :
    Integrable (fun x : ℝ => F (glasserMap n a b x)) ↔ Integrable F := by
  constructor
  · intro hF
    have h := integrable_glasserPolyTransform_of_integrable ha 1
      (by simpa only [eval_one, one_mul] using hF)
    have h1 : glasserPolyTransform n a b 1 = 1 := by
      apply Polynomial.funext; intro u
      rw [glasserPolyTransform_eval, ← C_1, sum_C_index (by simp)]
      simp [glasserWeightPoly_zero_eq]
    rw [h1] at h
    simpa only [eval_one, one_mul] using h
  · intro hF
    obtain ⟨M, a', b', ha', hb', hmap, _⟩ := glasserWeightPoly_nonneg_eq_reduced n a b ha
    have hint_pos : Integrable (fun x : ℝ => F (glasserMap M a' b' x)) := by
      rw [integrable_iff_integrableOn_glasserInterval hb']
      intro j
      rw [integrableOn_glasserInterval_iff ha' hb' j]
      let d : ℝ → ℝ := fun u =>
        (1 + ∑ k : Fin M, a' k / (glasserBranch a' b' ha' hb' j u - b' k) ^ 2)⁻¹
      have hd_eq : ∀ u, deriv (glasserBranch a' b' ha' hb' j) u = d u :=
        fun u => (hasDerivAt_glasserBranch ha' hb' j u).deriv
      have hsum_cont : Continuous (fun u : ℝ =>
          ∑ k : Fin M, a' k / (glasserBranch a' b' ha' hb' j u - b' k) ^ 2) := by
        induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert k s hk ih =>
          have heq_s : (fun u : ℝ => ∑ i ∈ insert k s,
              a' i / (glasserBranch a' b' ha' hb' j u - b' i) ^ 2) =
              fun u : ℝ => a' k / (glasserBranch a' b' ha' hb' j u - b' k) ^ 2 +
                ∑ i ∈ s, a' i / (glasserBranch a' b' ha' hb' j u - b' i) ^ 2 := by
            ext u; exact Finset.sum_insert hk
          rw [heq_s]
          refine (continuous_const.div
            (((continuous_glasserBranch ha' hb' j).sub continuous_const).pow 2)
            fun u => pow_ne_zero 2 (sub_ne_zero.mpr
              (notMem_range_of_mem_glasserInterval hb'
                (glasserBranch_mem_interval ha' hb' j u) k))).add ih
      have hd_cont : Continuous d := by
        refine Continuous.inv₀ (continuous_const.add hsum_cont) fun u => ne_of_gt ?_
        have hnn : 0 ≤ ∑ k : Fin M, a' k / (glasserBranch a' b' ha' hb' j u - b' k) ^ 2 :=
          Finset.sum_nonneg fun k _ => div_nonneg (le_of_lt (ha' k)) (sq_nonneg _)
        linarith
      have hd_bdd : ∀ᵐ u ∂volume, ‖d u‖ ≤ 1 := by
        refine Filter.Eventually.of_forall fun u => ?_
        have hnn : 0 ≤ ∑ k : Fin M, a' k / (glasserBranch a' b' ha' hb' j u - b' k) ^ 2 :=
          Finset.sum_nonneg fun k _ => div_nonneg (le_of_lt (ha' k)) (sq_nonneg _)
        rw [Real.norm_of_nonneg (inv_pos.mpr (by linarith)).le]
        exact inv_le_one_of_one_le₀ (by linarith)
      refine (hF.bdd_mul hd_cont.aestronglyMeasurable hd_bdd).congr
        (Filter.Eventually.of_forall fun u => ?_)
      simp only [hd_eq, glasserMap_glasserBranch]
    refine hint_pos.congr (hmap.symm.mono fun x hx => ?_)
    dsimp only; rw [hx]

/-- Classical Cauchy–Schlömilch identity `∫ x, F (x - 1 / x) = ∫ x, F x`
(Equation (1) of `EIMT.tex`, obtained as the `n = 1, a_0 = 1, b_0 = 0` specialization). -/
theorem cauchy_schlomilch_integral {F : ℝ → ℝ}
    (hF : Integrable (fun x : ℝ => F (x - 1 / x))) :
    ∫ x : ℝ, F (x - 1 / x) = ∫ x : ℝ, F x := by
  have hmap : glasserMap 1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) =
      fun x : ℝ => x - 1 / x := by
    ext x; simp [glasserMap_apply]
  have h := glasser_integral_deg_zero (n := 1) (a := fun _ => 1) (b := fun _ => 0)
    (fun _ => zero_le_one) (by rw [hmap]; exact hF)
  rwa [hmap] at h

/-- Classical Cauchy–Schlömilch identity assuming integrability of `F`
(Equation (1) of `EIMT.tex`). -/
theorem cauchy_schlomilch_integral_of_integrable {F : ℝ → ℝ} (hF : Integrable F) :
    ∫ x : ℝ, F (x - 1 / x) = ∫ x : ℝ, F x := by
  have hF' : Integrable (fun x : ℝ => F (glasserMap 1 (fun _ => 1) (fun _ => 0) x)) :=
    (integrable_comp_glasserMap_iff (n := 1) (a := fun _ => 1) (b := fun _ => 0)
      (fun _ => zero_le_one)).mpr hF
  have hmap : glasserMap 1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) =
      fun x : ℝ => x - 1 / x := by
    ext x; simp [glasserMap_apply]
  rw [hmap] at hF'
  exact cauchy_schlomilch_integral hF'

/-- Scaled Cauchy–Schlömilch identity `∫ x, F (a * x - b / x) = (1 / a) * ∫ x, F x`
for `a > 0` and `b ≥ 0` (Conclusion, Ref. [4] of `EIMT.tex`). -/
theorem cauchy_schlomilch_scaled_integral {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {F : ℝ → ℝ}
    (hF : Integrable (fun x : ℝ => F (a * x - b / x))) :
    ∫ x : ℝ, F (a * x - b / x) = (1 / a) * ∫ x : ℝ, F x := by
  let G : ℝ → ℝ := fun y => F (y - (a * b) / y)
  have hcomp : (fun x : ℝ => G (a * x)) = fun x : ℝ => F (a * x - b / x) := by
    ext x; dsimp only [G]
    by_cases hx : x = 0
    · subst hx; simp
    · rw [mul_div_mul_left b x ha.ne']
  have hG_int : Integrable G := by
    rw [← integrable_comp_mul_left_iff G ha.ne', hcomp]; exact hF
  have hint_mul : ∫ x : ℝ, F (a * x - b / x) = (1 / a) * ∫ y : ℝ, G y := by
    rw [← hcomp, MeasureTheory.Measure.integral_comp_mul_left G a, smul_eq_mul,
      abs_of_pos (inv_pos.mpr ha), one_div]
  have hG_eq : ∫ y : ℝ, G y = ∫ y : ℝ, F y := by
    have hmap : glasserMap 1 (fun _ : Fin 1 => a * b) (fun _ : Fin 1 => (0 : ℝ)) =
        fun y : ℝ => y - (a * b) / y := by
      ext y; simp [glasserMap_apply]
    have h := glasser_integral_deg_zero (n := 1) (a := fun _ => a * b) (b := fun _ => 0)
      (fun _ => mul_nonneg ha.le hb) (by rw [hmap]; exact hG_int)
    rwa [hmap] at h
  rw [hint_mul, hG_eq]

end

end Papers.arxiv_2512_11910
