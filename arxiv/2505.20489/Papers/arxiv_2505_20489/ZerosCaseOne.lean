module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke D. Edholm, Vikram T. Mathew,
   "Arithmetic properties and zeros of the Bergman kernel on a class of quotient domains",
   arXiv:2505.20489, https://arxiv.org/abs/2505.20489, DOI:
   https://doi.org/10.1007/s00209-026-04059-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2505_20489.NumeratorPolynomial

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Root Analysis and Asymptotics for the Case $m - n = 1$

This module formalizes Section 4.1 (prior to the Bergman-kernel corollary) of Luke D. Edholm and
Vikram T. Mathew, *Arithmetic properties and zeros of the Bergman kernel on a class of quotient
domains* (`main.tex`, `arXiv:2505.20489`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2505_20489.ceilL_caseOne`, `kappaIdx_caseOne`, `expE_caseOne`: closed forms for
  $L(j) = j + 1$, $\kappa(j) = \ell - j - 1$, and $E(j) = 0$ when $(m, n) = (\ell + 1, \ell)$ and
  $0 \le j < \ell$.
* `alpha0CaseOne`, `alpha1CaseOne`, `qTerm0_caseOne`--`qTerm4_caseOne`, `diagPolyQ_caseOne`:
  explicit quadratic form $Q_{\ell+1,\ell}(s) = \alpha_0(\ell) s^2 + \alpha_1(\ell) s +
  \alpha_0(\ell)$ with $\alpha_0(\ell) = \frac{1}{6}\ell(\ell+1)(\ell+2)$ and
  $\alpha_1(\ell) = \frac{1}{3}(\ell+1)(2\ell^2+4\ell+3)$.
* `rootCaseOne`, `rootCaseOneOuter`, `diagPolyQ_caseOne_factor`,
  `diagPolyQ_caseOne_no_unitCircle_roots`, `diagPolyQ_caseOne_existsUnique_root_puncturedBall`,
  `diagPolyQ_caseOne_card_roots_puncturedBall`: explicit real quadratic factorization, unit-circle
  nonvanishing, and unique root inside $\mathbb{D}^*$.
* `tendsto_rootCaseOne`, `neg_two_add_sqrt_three_mem_puncturedBall`: asymptotic convergence of the
  unique punctured-disk root to $-2 + \sqrt{3} \in \mathbb{D}^*$ as $\ell \to \infty$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.20489`):

* `\label{E:L(j)-k=1}`, `\label{P:k=1-form-of-poly}` (`main.tex:1094-1129`): `ceilL_caseOne`,
  `kappaIdx_caseOne`, `expE_caseOne`, `qTerm0_caseOne`--`qTerm4_caseOne`, `diagPolyQ_caseOne`.
* `\label{P:k=1-unique-root}`, `\label{E:Q-quadratic-factored}` (`main.tex:1131-1152`):
  `diagPolyQ_caseOne_factor`, `rootCaseOne_mul_outer`, `rootCaseOne_mem_Ioo`,
  `rootCaseOneOuter_lt_neg_one`, `diagPolyQ_caseOne_no_unitCircle_roots`,
  `diagPolyQ_caseOne_existsUnique_root_puncturedBall`, `diagPolyQ_caseOne_card_roots_puncturedBall`.
* `\label{R:k=1_Limits-of-roots}` (`main.tex:1154-1164`): `rootCaseOne`, `tendsto_rootCaseOne`,
  `neg_two_add_sqrt_three_mem_puncturedBall`.
-/

public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2505_20489

/-! ### 1. Modular Ceiling and Index Formulas for $(m, n) = (\ell + 1, \ell)$ -/

section CaseOneIndices

private lemma coprime_add_one_self (ℓ : ℕ) : Nat.Coprime (ℓ + 1) ℓ := by
  simp

/-- Closed form $L(j) = j + 1$ for $(m, n) = (\ell + 1, \ell)$ and $0 \le j < \ell$. -/
theorem ceilL_caseOne {ℓ : ℕ} {j : ℤ} (hj0 : 0 ≤ j) (hj : j < ℓ) :
    ceilL (ℓ + 1) ℓ j = j + 1 := by
  have hm : 0 < ℓ + 1 := Nat.succ_pos ℓ
  refine le_antisymm ?_ ?_
  · rw [ceilL_le_iff hm]
    push_cast
    nlinarith
  · by_contra hlt
    have hle : ceilL (ℓ + 1) ℓ j ≤ j := by omega
    rw [ceilL_le_iff hm] at hle
    push_cast at hle
    nlinarith

/-- Closed form $\kappa(j) = \ell - j - 1$ for $(m, n) = (\ell + 1, \ell)$ and $0 \le j < \ell$. -/
theorem kappaIdx_caseOne {ℓ : ℕ} {j : ℤ} (hj0 : 0 ≤ j) (hj : j < ℓ) :
    kappaIdx (ℓ + 1) ℓ j = (ℓ : ℤ) - j - 1 := by
  rw [kappaIdx_def, ceilL_caseOne hj0 hj]
  push_cast
  ring

/-- Closed form $E(j) = 0$ for $(m, n) = (\ell + 1, \ell)$ and $0 \le j < \ell$. -/
theorem expE_caseOne {ℓ : ℕ} {j : ℤ} (hj0 : 0 ≤ j) (hj : j < ℓ) :
    expE (ℓ + 1) ℓ j = 0 := by
  rw [expE_def, ceilL_caseOne hj0 hj]
  ring

end CaseOneIndices

/-! ### 2. Coefficient Formulas and Quadratic Form of $Q_{\ell+1,\ell}$ -/

section CaseOnePoly

/-- Leading and constant coefficient $\alpha_0(\ell) = \frac{1}{6}\ell(\ell + 1)(\ell + 2)$ of
$Q_{\ell+1,\ell}$. -/
def alpha0CaseOne (ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) * (ℓ + 1) * (ℓ + 2) / 6

/-- Definitional expansion of `alpha0CaseOne`. -/
theorem alpha0CaseOne_def (ℓ : ℕ) :
    alpha0CaseOne ℓ = (ℓ : ℝ) * (ℓ + 1) * (ℓ + 2) / 6 := by rfl

/-- Linear coefficient $\alpha_1(\ell) = \frac{1}{3}(\ell + 1)(2\ell^2 + 4\ell + 3)$ of
$Q_{\ell+1,\ell}$. -/
def alpha1CaseOne (ℓ : ℕ) : ℝ :=
  (ℓ + 1 : ℝ) * (2 * ℓ ^ 2 + 4 * ℓ + 3) / 3

/-- Definitional expansion of `alpha1CaseOne`. -/
theorem alpha1CaseOne_def (ℓ : ℕ) :
    alpha1CaseOne ℓ = (ℓ + 1 : ℝ) * (2 * ℓ ^ 2 + 4 * ℓ + 3) / 3 := by rfl

/-- Strict positivity $\alpha_0(\ell) > 0$ for $\ell > 0$. -/
theorem alpha0CaseOne_pos {ℓ : ℕ} (hℓ : 0 < ℓ) : 0 < alpha0CaseOne ℓ := by
  rw [alpha0CaseOne_def]
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  positivity

/-- Strict positivity $\alpha_1(\ell) > 0$ for all $\ell \in \mathbb{N}$. -/
theorem alpha1CaseOne_pos (ℓ : ℕ) : 0 < alpha1CaseOne ℓ := by
  rw [alpha1CaseOne_def]
  positivity

/-- Discriminant inequality $2\alpha_0(\ell) < \alpha_1(\ell)$ for all $\ell \in \mathbb{N}$. -/
theorem two_mul_alpha0CaseOne_lt_alpha1CaseOne (ℓ : ℕ) :
    2 * alpha0CaseOne ℓ < alpha1CaseOne ℓ := by
  rw [alpha0CaseOne_def, alpha1CaseOne_def]
  have hdiff :
      (ℓ + 1 : ℝ) * (2 * ℓ ^ 2 + 4 * ℓ + 3) / 3 - 2 * ((ℓ : ℝ) * (ℓ + 1) * (ℓ + 2) / 6) =
        ((ℓ : ℝ) + 1) * ((ℓ : ℝ) ^ 2 + 2 * ℓ + 3) / 3 := by
    ring
  have hpos : 0 < ((ℓ : ℝ) + 1) * ((ℓ : ℝ) ^ 2 + 2 * ℓ + 3) / 3 := by positivity
  linarith

private lemma sum_range_add_one_real (ℓ : ℕ) :
    ∑ j ∈ Finset.range ℓ, ((j : ℝ) + 1) = (ℓ : ℝ) * (ℓ + 1) / 2 := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_add_one_sq_real (ℓ : ℕ) :
    ∑ j ∈ Finset.range ℓ, ((j : ℝ) + 1) ^ 2 = (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 6 := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_sub_sq_real (ℓ : ℕ) :
    ∑ j ∈ Finset.range ℓ, ((ℓ : ℝ) - j) ^ 2 = (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 6 := by
  rw [← Finset.sum_range_reflect (fun j ↦ ((ℓ : ℝ) - j) ^ 2) ℓ]
  have hcongr :
      ∑ j ∈ Finset.range ℓ, ((ℓ : ℝ) - ((ℓ - 1 - j : ℕ) : ℝ)) ^ 2 =
        ∑ j ∈ Finset.range ℓ, ((j : ℝ) + 1) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < ℓ := Finset.mem_range.mp hj
    have hcast : ((ℓ - 1 - j : ℕ) : ℝ) = (ℓ : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    ring
  rw [hcongr, sum_range_add_one_sq_real]

private lemma sum_range_add_one_mul_sub_real (ℓ : ℕ) :
    ∑ j ∈ Finset.range ℓ, ((j : ℝ) + 1) * ((ℓ : ℝ) - j) = alpha0CaseOne ℓ := by
  rw [alpha0CaseOne_def]
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsplit :
        ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) - j) =
          (∑ j ∈ Finset.range k, ((j : ℝ) + 1) * ((k : ℝ) - j)) +
            ∑ j ∈ Finset.range k, ((j : ℝ) + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    rw [hsplit, ih, sum_range_add_one_real]
    push_cast
    ring

/-- Explicit formula $q_0(s) = (\ell + 1)^2 s$ for $(m, n) = (\ell + 1, \ell)$. -/
theorem qTerm0_caseOne (ℓ : ℕ) :
    qTerm0 (ℓ + 1) ℓ = Polynomial.C (((ℓ : ℝ) + 1) ^ 2) * Polynomial.X := by
  rw [qTerm0_def, Nat.add_sub_cancel_left, pow_one]
  push_cast
  rfl

/-- Summation formula $q_1(s) = \sum_{j=0}^{\ell-1} (j + 1)(\ell - j)$ for
$(m, n) = (\ell + 1, \ell)$. -/
theorem qTerm1_caseOne_sum (ℓ : ℕ) :
    qTerm1 (ℓ + 1) ℓ = Polynomial.C (∑ j ∈ Finset.range ℓ, ((j : ℝ) + 1) * ((ℓ : ℝ) - j)) := by
  rw [qTerm1_def, Nat.add_sub_cancel, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : (j : ℤ) < ℓ := Int.ofNat_lt.mpr (Finset.mem_range.mp hj)
  rw [kappaIdx_caseOne (Int.natCast_nonneg j) hjlt, expE_caseOne (Int.natCast_nonneg j) hjlt]
  simp only [Int.toNat_zero, pow_zero, mul_one]
  congr 1
  push_cast
  ring

/-- Closed form $q_1(s) = \alpha_0(\ell)$ for $(m, n) = (\ell + 1, \ell)$. -/
theorem qTerm1_caseOne (ℓ : ℕ) :
    qTerm1 (ℓ + 1) ℓ = Polynomial.C (alpha0CaseOne ℓ) := by
  rw [qTerm1_caseOne_sum, sum_range_add_one_mul_sub_real]

/-- Summation formula $q_2(s) = s \sum_{j=0}^{\ell-1} (j + 1)^2$ for
$(m, n) = (\ell + 1, \ell)$. -/
theorem qTerm2_caseOne_sum (ℓ : ℕ) :
    qTerm2 (ℓ + 1) ℓ = Polynomial.C (∑ j ∈ Finset.range ℓ, ((j : ℝ) + 1) ^ 2) * Polynomial.X := by
  rw [qTerm2_def, Nat.add_sub_cancel, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : (j : ℤ) < ℓ := Int.ofNat_lt.mpr (Finset.mem_range.mp hj)
  rw [kappaIdx_caseOne (Int.natCast_nonneg j) hjlt, expE_caseOne (Int.natCast_nonneg j) hjlt]
  simp only [Int.toNat_zero, zero_add, pow_one]
  congr 2
  push_cast
  ring

/-- Closed form $q_2(s) = \frac{1}{6}\ell(\ell + 1)(2\ell + 1) s$ for
$(m, n) = (\ell + 1, \ell)$. -/
theorem qTerm2_caseOne (ℓ : ℕ) :
    qTerm2 (ℓ + 1) ℓ = Polynomial.C ((ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 6) * Polynomial.X := by
  rw [qTerm2_caseOne_sum, sum_range_add_one_sq_real]

/-- Summation formula $q_3(s) = s \sum_{j=0}^{\ell-1} (\ell - j)^2$ for
$(m, n) = (\ell + 1, \ell)$. -/
theorem qTerm3_caseOne_sum (ℓ : ℕ) :
    qTerm3 (ℓ + 1) ℓ = Polynomial.C (∑ j ∈ Finset.range ℓ, ((ℓ : ℝ) - j) ^ 2) * Polynomial.X := by
  rw [qTerm3_def, Nat.add_sub_cancel, Nat.add_sub_cancel_left, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : (j : ℤ) < ℓ := Int.ofNat_lt.mpr (Finset.mem_range.mp hj)
  rw [kappaIdx_caseOne (Int.natCast_nonneg j) hjlt, expE_caseOne (Int.natCast_nonneg j) hjlt]
  simp only [Int.toNat_zero, zero_add, pow_one]
  congr 2
  push_cast
  ring

/-- Closed form $q_3(s) = \frac{1}{6}\ell(\ell + 1)(2\ell + 1) s$ for
$(m, n) = (\ell + 1, \ell)$. -/
theorem qTerm3_caseOne (ℓ : ℕ) :
    qTerm3 (ℓ + 1) ℓ = Polynomial.C ((ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 6) * Polynomial.X := by
  rw [qTerm3_caseOne_sum, sum_range_sub_sq_real]

/-- Summation formula $q_4(s) = s^2 \sum_{j=0}^{\ell-1} (\ell - j)(j + 1)$ for
$(m, n) = (\ell + 1, \ell)$. -/
theorem qTerm4_caseOne_sum (ℓ : ℕ) :
    qTerm4 (ℓ + 1) ℓ =
      Polynomial.C (∑ j ∈ Finset.range ℓ, ((ℓ : ℝ) - j) * ((j : ℝ) + 1)) * Polynomial.X ^ 2 := by
  rw [qTerm4_def, Nat.add_sub_cancel, Nat.add_sub_cancel_left, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : (j : ℤ) < ℓ := Int.ofNat_lt.mpr (Finset.mem_range.mp hj)
  rw [kappaIdx_caseOne (Int.natCast_nonneg j) hjlt, expE_caseOne (Int.natCast_nonneg j) hjlt]
  simp only [Int.toNat_zero, zero_add]
  congr 2
  push_cast
  ring

/-- Closed form $q_4(s) = \alpha_0(\ell) s^2$ for $(m, n) = (\ell + 1, \ell)$. -/
theorem qTerm4_caseOne (ℓ : ℕ) :
    qTerm4 (ℓ + 1) ℓ = Polynomial.C (alpha0CaseOne ℓ) * Polynomial.X ^ 2 := by
  rw [qTerm4_caseOne_sum]
  have hcomm :
      ∑ j ∈ Finset.range ℓ, ((ℓ : ℝ) - j) * ((j : ℝ) + 1) =
        ∑ j ∈ Finset.range ℓ, ((j : ℝ) + 1) * ((ℓ : ℝ) - j) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm, sum_range_add_one_mul_sub_real]

/-- Explicit quadratic representation
$Q_{\ell+1,\ell}(s) = \alpha_0(\ell) s^2 + \alpha_1(\ell) s + \alpha_0(\ell)$ for $\ell > 0$. -/
theorem diagPolyQ_caseOne {ℓ : ℕ} (hℓ : 0 < ℓ) :
    diagPolyQ (ℓ + 1) ℓ =
      Polynomial.C (alpha0CaseOne ℓ) * Polynomial.X ^ 2 +
        Polynomial.C (alpha1CaseOne ℓ) * Polynomial.X + Polynomial.C (alpha0CaseOne ℓ) := by
  rw [diagPolyQ_eq_qTerm hℓ (Nat.lt_succ_self ℓ) (coprime_add_one_self ℓ),
    qTerm0_caseOne, qTerm1_caseOne, qTerm2_caseOne, qTerm3_caseOne, qTerm4_caseOne]
  have hcoeff :
      ((ℓ : ℝ) + 1) ^ 2 + (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 6 +
          (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 6 = alpha1CaseOne ℓ := by
    rw [alpha1CaseOne_def]
    ring
  rw [← hcoeff, map_add, map_add]
  ring

end CaseOnePoly

/-! ### 3. Explicit Quadratic Factorization and Unique Root in $\mathbb{D}^*$ -/

section CaseOneRoots

/-- Interior quadratic root $r_1(\ell) \in (-1, 0)$ of $Q_{\ell+1,\ell}$. -/
noncomputable def rootCaseOne (ℓ : ℕ) : ℝ :=
  -((2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ)) +
    Real.sqrt (((2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ)) ^ 2 - 1)

/-- Definitional expansion of `rootCaseOne`. -/
theorem rootCaseOne_def (ℓ : ℕ) :
    rootCaseOne ℓ =
      -((2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ)) +
        Real.sqrt (((2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ)) ^ 2 - 1) := by rfl

/-- Exterior quadratic root $r_2(\ell) \in (-\infty, -1)$ of $Q_{\ell+1,\ell}$. -/
noncomputable def rootCaseOneOuter (ℓ : ℕ) : ℝ :=
  -((2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ)) -
    Real.sqrt (((2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ)) ^ 2 - 1)

/-- Definitional expansion of `rootCaseOneOuter`. -/
theorem rootCaseOneOuter_def (ℓ : ℕ) :
    rootCaseOneOuter ℓ =
      -((2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ)) -
        Real.sqrt (((2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ)) ^ 2 - 1) := by rfl

private lemma ratioCaseOne_eq_two_add {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ) =
      2 + 3 / ((ℓ : ℝ) ^ 2 + 2 * ℓ) := by
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hden : (ℓ : ℝ) ^ 2 + 2 * ℓ ≠ 0 := by positivity
  field_simp [hden]
  ring

private lemma two_lt_ratioCaseOne {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (2 : ℝ) < (2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ) := by
  rw [ratioCaseOne_eq_two_add hℓ]
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hpos : (0 : ℝ) < 3 / ((ℓ : ℝ) ^ 2 + 2 * ℓ) := by positivity
  linarith

private lemma alpha1CaseOne_eq_two_mul_alpha0CaseOne_mul_ratio {ℓ : ℕ} (hℓ : 0 < ℓ) :
    alpha1CaseOne ℓ =
      2 * alpha0CaseOne ℓ * ((2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ)) := by
  rw [alpha0CaseOne_def, alpha1CaseOne_def]
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hden : (ℓ : ℝ) ^ 2 + 2 * ℓ ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Vieta product identity $r_1(\ell) \cdot r_2(\ell) = 1$ for $\ell > 0$. -/
theorem rootCaseOne_mul_outer {ℓ : ℕ} (hℓ : 0 < ℓ) :
    rootCaseOne ℓ * rootCaseOneOuter ℓ = 1 := by
  rw [rootCaseOne_def, rootCaseOneOuter_def]
  have hgt : (2 : ℝ) < (2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ) :=
    two_lt_ratioCaseOne hℓ
  have hdisc : 0 ≤ ((2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ)) ^ 2 - 1 := by
    nlinarith
  have hsq := Real.sq_sqrt hdisc
  linear_combination -hsq

/-- Vieta sum identity $r_1(\ell) + r_2(\ell) = -\alpha_1(\ell) / \alpha_0(\ell)$ for $\ell > 0$. -/
theorem rootCaseOne_add_outer {ℓ : ℕ} (hℓ : 0 < ℓ) :
    rootCaseOne ℓ + rootCaseOneOuter ℓ = -(alpha1CaseOne ℓ / alpha0CaseOne ℓ) := by
  rw [rootCaseOne_def, rootCaseOneOuter_def, alpha1CaseOne_eq_two_mul_alpha0CaseOne_mul_ratio hℓ]
  have h0 : alpha0CaseOne ℓ ≠ 0 := (alpha0CaseOne_pos hℓ).ne'
  field_simp [h0]
  ring

/-- Exterior root bound $r_2(\ell) < -1$ for $\ell > 0$. -/
theorem rootCaseOneOuter_lt_neg_one {ℓ : ℕ} (hℓ : 0 < ℓ) :
    rootCaseOneOuter ℓ < -1 := by
  rw [rootCaseOneOuter_def]
  have hgt := two_lt_ratioCaseOne hℓ
  have hsq_nonneg :
      0 ≤ Real.sqrt (((2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ)) ^ 2 - 1) :=
    Real.sqrt_nonneg _
  linarith

/-- Interior root localization $-1 < r_1(\ell) < 0$ for $\ell > 0$. -/
theorem rootCaseOne_mem_Ioo {ℓ : ℕ} (hℓ : 0 < ℓ) :
    -1 < rootCaseOne ℓ ∧ rootCaseOne ℓ < 0 := by
  have hmul := rootCaseOne_mul_outer hℓ
  have houter := rootCaseOneOuter_lt_neg_one hℓ
  have hneg : rootCaseOne ℓ < 0 := by nlinarith
  have hgt_neg_one : -1 < rootCaseOne ℓ := by nlinarith
  exact ⟨hgt_neg_one, hneg⟩

/-- Distinctness of the two real roots: $r_2(\ell) < r_1(\ell)$ for $\ell > 0$. -/
theorem rootCaseOneOuter_lt_rootCaseOne {ℓ : ℕ} (hℓ : 0 < ℓ) :
    rootCaseOneOuter ℓ < rootCaseOne ℓ :=
  (rootCaseOneOuter_lt_neg_one hℓ).trans (rootCaseOne_mem_Ioo hℓ).1

/-- Explicit quadratic factorization
$Q_{\ell+1,\ell}(s) = \alpha_0(\ell)(s - r_1(\ell))(s - r_2(\ell))$ for $\ell > 0$. -/
theorem diagPolyQ_caseOne_factor {ℓ : ℕ} (hℓ : 0 < ℓ) :
    diagPolyQ (ℓ + 1) ℓ =
      Polynomial.C (alpha0CaseOne ℓ) * (Polynomial.X - Polynomial.C (rootCaseOne ℓ)) *
        (Polynomial.X - Polynomial.C (rootCaseOneOuter ℓ)) := by
  rw [diagPolyQ_caseOne hℓ]
  have hmul := rootCaseOne_mul_outer hℓ
  have hadd := rootCaseOne_add_outer hℓ
  have h0 : alpha0CaseOne ℓ ≠ 0 := (alpha0CaseOne_pos hℓ).ne'
  have hlin : alpha0CaseOne ℓ * (-(rootCaseOne ℓ + rootCaseOneOuter ℓ)) = alpha1CaseOne ℓ := by
    rw [hadd]
    field_simp [h0]
  have hconst : alpha0CaseOne ℓ * (rootCaseOne ℓ * rootCaseOneOuter ℓ) = alpha0CaseOne ℓ := by
    rw [hmul, mul_one]
  calc
    Polynomial.C (alpha0CaseOne ℓ) * Polynomial.X ^ 2 +
        Polynomial.C (alpha1CaseOne ℓ) * Polynomial.X + Polynomial.C (alpha0CaseOne ℓ)
      = Polynomial.C (alpha0CaseOne ℓ) * Polynomial.X ^ 2 +
          Polynomial.C (alpha0CaseOne ℓ * (-(rootCaseOne ℓ + rootCaseOneOuter ℓ))) * Polynomial.X +
          Polynomial.C (alpha0CaseOne ℓ * (rootCaseOne ℓ * rootCaseOneOuter ℓ)) := by
        rw [hlin, hconst]
    _ = Polynomial.C (alpha0CaseOne ℓ) * (Polynomial.X - Polynomial.C (rootCaseOne ℓ)) *
          (Polynomial.X - Polynomial.C (rootCaseOneOuter ℓ)) := by
        simp only [map_mul, map_neg, map_add]
        ring

/-- Complete complex root characterization of $Q_{\ell+1,\ell}$ for $\ell > 0$. -/
theorem diagPolyQ_caseOne_isRoot_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (z : ℂ) :
    ((diagPolyQ (ℓ + 1) ℓ).map (algebraMap ℝ ℂ)).IsRoot z ↔
      z = (rootCaseOne ℓ : ℂ) ∨ z = (rootCaseOneOuter ℓ : ℂ) := by
  rw [diagPolyQ_caseOne_factor hℓ, Polynomial.IsRoot.def]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    Complex.coe_algebraMap, mul_eq_zero, sub_eq_zero]
  have hα : ((alpha0CaseOne ℓ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (alpha0CaseOne_pos hℓ).ne'
  tauto

/-- The interior root $r_1(\ell)$ lies in the punctured unit disk $\mathbb{D}^*$ for $\ell > 0$. -/
theorem rootCaseOne_mem_puncturedBall {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ((rootCaseOne ℓ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
  obtain ⟨hgt, hlt⟩ := rootCaseOne_mem_Ioo hℓ
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨hgt, by linarith⟩
  · simp [Complex.ofReal_eq_zero, hlt.ne]

/-- The interior root $r_1(\ell)$ is a complex root of $Q_{\ell+1,\ell}$ for $\ell > 0$. -/
theorem diagPolyQ_caseOne_isRoot_rootCaseOne {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ((diagPolyQ (ℓ + 1) ℓ).map (algebraMap ℝ ℂ)).IsRoot ((rootCaseOne ℓ : ℝ) : ℂ) :=
  (diagPolyQ_caseOne_isRoot_iff hℓ _).mpr (Or.inl rfl)

/-- Nonvanishing of $Q_{\ell+1,\ell}$ on the unit circle $\{z \in \mathbb{C} : \|z\| = 1\}$ for
$\ell > 0$. -/
theorem diagPolyQ_caseOne_no_unitCircle_roots {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∀ z : ℂ, ‖z‖ = 1 → ¬ ((diagPolyQ (ℓ + 1) ℓ).map (algebraMap ℝ ℂ)).IsRoot z := by
  intro z hz hroot
  rcases (diagPolyQ_caseOne_isRoot_iff hℓ z).mp hroot with rfl | rfl
  · obtain ⟨hgt, hlt⟩ := rootCaseOne_mem_Ioo hℓ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hlt] at hz
    linarith
  · have houter := rootCaseOneOuter_lt_neg_one hℓ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at hz
    linarith

/-- Uniqueness of the root of $Q_{\ell+1,\ell}$ inside the punctured unit disk $\mathbb{D}^*$ for
$\ell > 0$. -/
theorem diagPolyQ_caseOne_existsUnique_root_puncturedBall {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃! z : ℂ, z ∈ Metric.ball (0 : ℂ) 1 \ {0} ∧
      ((diagPolyQ (ℓ + 1) ℓ).map (algebraMap ℝ ℂ)).IsRoot z := by
  refine ⟨(rootCaseOne ℓ : ℂ),
    ⟨rootCaseOne_mem_puncturedBall hℓ, diagPolyQ_caseOne_isRoot_rootCaseOne hℓ⟩, ?_⟩
  rintro z ⟨hzmem, hzroot⟩
  rcases (diagPolyQ_caseOne_isRoot_iff hℓ z).mp hzroot with rfl | rfl
  · rfl
  · exfalso
    have hball : ‖((rootCaseOneOuter ℓ : ℝ) : ℂ)‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hzmem.1
    have houter := rootCaseOneOuter_lt_neg_one hℓ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at hball
    linarith

/-- Exact multiplicity-counted root count of $Q_{\ell+1,\ell}$ inside $\mathbb{D}^*$ equals $1$
for $\ell > 0$. -/
theorem diagPolyQ_caseOne_card_roots_puncturedBall {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (@Multiset.filter ℂ (· ∈ Metric.ball (0 : ℂ) 1 \ {0}) (Classical.decPred _)
      ((diagPolyQ (ℓ + 1) ℓ).map (algebraMap ℝ ℂ)).roots).card = 1 := by
  have hcard := diagPolyQ_card_roots_puncturedBall_of_no_unitCircle_roots hℓ
    (Nat.lt_succ_self ℓ) (coprime_add_one_self ℓ) (diagPolyQ_caseOne_no_unitCircle_roots hℓ)
  simpa using hcard

end CaseOneRoots

/-! ### 4. Asymptotic Root Limits as $\ell \to \infty$ -/

section CaseOneLimits

private lemma tendsto_ratioCaseOne :
    Filter.Tendsto (fun ℓ : ℕ ↦ (2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ))
      Filter.atTop (nhds 2) := by
  have hsq : Filter.Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 2 + 2 * ℓ) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (f := fun ℓ : ℕ ↦ (ℓ : ℝ)) (fun ℓ ↦ ?_)
      tendsto_natCast_atTop_atTop
    have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    nlinarith
  have hdiv : Filter.Tendsto (fun ℓ : ℕ ↦ (3 : ℝ) / ((ℓ : ℝ) ^ 2 + 2 * ℓ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hlim : Filter.Tendsto (fun ℓ : ℕ ↦ (2 : ℝ) + 3 / ((ℓ : ℝ) ^ 2 + 2 * ℓ))
      Filter.atTop (nhds 2) := by
    simpa using tendsto_const_nhds.add hdiv
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with ℓ hℓ
  exact (ratioCaseOne_eq_two_add hℓ).symm

/-- Asymptotic convergence $\lim_{\ell \to \infty} r_1(\ell) = -2 + \sqrt{3}$ of the unique
punctured-disk root of $Q_{\ell+1,\ell}$. -/
theorem tendsto_rootCaseOne :
    Filter.Tendsto rootCaseOne Filter.atTop (nhds (-2 + Real.sqrt 3)) := by
  have hlim :
      Filter.Tendsto (fun ℓ : ℕ ↦
        -((2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ)) +
          Real.sqrt (((2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ)) ^ 2 - 1))
        Filter.atTop (nhds (-(2 : ℝ) + Real.sqrt ((2 : ℝ) ^ 2 - 1))) :=
    tendsto_ratioCaseOne.neg.add
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        ((tendsto_ratioCaseOne.pow 2).sub tendsto_const_nhds))
  have h3 : (2 : ℝ) ^ 2 - 1 = 3 := by norm_num
  rw [h3] at hlim
  exact hlim.congr fun ℓ ↦ (rootCaseOne_def ℓ).symm

/-- Asymptotic convergence $\lim_{\ell \to \infty} r_2(\ell) = -2 - \sqrt{3}$ of the exterior
root of $Q_{\ell+1,\ell}$. -/
theorem tendsto_rootCaseOneOuter :
    Filter.Tendsto rootCaseOneOuter Filter.atTop (nhds (-2 - Real.sqrt 3)) := by
  have hlim :
      Filter.Tendsto (fun ℓ : ℕ ↦
        -((2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ)) -
          Real.sqrt (((2 * (ℓ : ℝ) ^ 2 + 4 * ℓ + 3) / ((ℓ : ℝ) ^ 2 + 2 * ℓ)) ^ 2 - 1))
        Filter.atTop (nhds (-(2 : ℝ) - Real.sqrt ((2 : ℝ) ^ 2 - 1))) :=
    tendsto_ratioCaseOne.neg.sub
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        ((tendsto_ratioCaseOne.pow 2).sub tendsto_const_nhds))
  have h3 : (2 : ℝ) ^ 2 - 1 = 3 := by norm_num
  rw [h3] at hlim
  exact hlim.congr fun ℓ ↦ (rootCaseOneOuter_def ℓ).symm

/-- The limiting root $-2 + \sqrt{3}$ lies strictly inside the punctured unit disk
$\mathbb{D}^*$. -/
theorem neg_two_add_sqrt_three_mem_puncturedBall :
    ((-2 + Real.sqrt 3 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
  have hlow : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhigh : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · rw [Set.mem_singleton_iff, Complex.ofReal_eq_zero]
    linarith

end CaseOneLimits

end Papers.arxiv_2505_20489
