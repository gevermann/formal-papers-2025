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
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Root Analysis and Asymptotics for the Case $m - n = 2$

This module formalizes Section 4.2 (prior to the Bergman-kernel corollary) of Luke D. Edholm and
Vikram T. Mathew, *Arithmetic properties and zeros of the Bergman kernel on a class of quotient
domains* (`main.tex`, `arXiv:2505.20489`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2505_20489.coprime_two_mul_add_one_sub_one`, `ceilL_caseTwo_left`,
  `ceilL_caseTwo_right`, `kappaIdx_caseTwo_left`, `kappaIdx_caseTwo_right`, `expE_caseTwo_left`,
  `expE_caseTwo_right`: coprimality and piecewise closed forms of $L(j)$, $\kappa(j)$, and $E(j)$
  for $(m, n) = (2\ell + 1, 2\ell - 1)$.
* `alpha0CaseTwo`, `alpha1CaseTwo`, `alpha2CaseTwo`, `qTerm0_caseTwo`--`qTerm4_caseTwo`,
  `diagPolyQ_caseTwo`: explicit quartic form $Q_{2\ell+1,2\ell-1}(s) = \alpha_0(\ell)(1 + s^4) +
  \alpha_1(\ell)(s + s^3) + \alpha_2(\ell) s^2$.
* `monicCaseTwoPoly`, `diagPolyQ_caseTwo_eq_alpha0_mul_monic`, `cosQuadCaseTwo`,
  `eval_monicCaseTwoPoly_of_norm_eq_one`, `cosQuadCaseTwo_pos_of_mem_Icc`, `cosRootOneCaseTwo`,
  `cosRootTwoCaseTwo`, `cosQuadCaseTwo_one_complex_isRoot_iff`,
  `diagPolyQ_caseTwo_no_unitCircle_roots`, `diagPolyQ_caseTwo_card_roots_puncturedBall`,
  `diagPolyQ_caseTwo_exists_root_puncturedBall`: unit-circle reduction to $G_\ell(\cos\theta)$,
  exact root analysis of $G_\ell$, nonvanishing on $\{|z| = 1\}$, and exact multiplicity-counted
  root count $2$ inside $\mathbb{D}^*$.
* `tendsto_eval_monicCaseTwoPoly`, `rootCaseTwoA`, `rootCaseTwoB`, `monicCaseTwoPoly_factor_quad`,
  `rootCaseTwoA_lt_rootCaseTwoB`, `rootMultiplicity_diagPolyQ_five_three`, `tendsto_rootCaseTwoA`,
  `tendsto_rootCaseTwoB`: asymptotic polynomial limit $(s + 1)^2(s^2 + 4s + 1)$, explicit real
  interior roots for $\ell \ge 2$ (double root at $\ell = 2$, distinct for $\ell \ge 3$), and
  limits $-1$ and $-2 + \sqrt{3}$ as $\ell \to \infty$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.20489`):

* `\label{P:k=2-form-of-poly}`,
  `\label{E:q1_k=2}` (`main.tex:1184-1241`): piecewise index formulas, `qTerm0_caseTwo`--
  `qTerm4_caseTwo`, and `diagPolyQ_caseTwo`.
* Proposition on two roots in $\mathbb{D}^*$ and `\label{E:Q_k=2_step1}`,
  `\label{E:def-R_l(s)}` (`main.tex:1243-1291`): `monicCaseTwoPoly`, `cosQuadCaseTwo`,
  `eval_monicCaseTwoPoly_of_norm_eq_one`, `cosRootOneCaseTwo`, `cosRootTwoCaseTwo`,
  `diagPolyQ_caseTwo_no_unitCircle_roots`, `diagPolyQ_caseTwo_card_roots_puncturedBall`,
  `diagPolyQ_caseTwo_exists_root_puncturedBall`.
* `\label{R:k=2_Limits-of-roots}` (`main.tex:1293-1303`): `tendsto_eval_monicCaseTwoPoly`,
  `rootCaseTwoA`, `rootCaseTwoB`, `tendsto_rootCaseTwoA`, `tendsto_rootCaseTwoB` (noting the
  typographical display print of the $s^4$ term as $1$ in `main.tex:1298`).
-/

public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2505_20489

/-! ### 1. Coprimality and Piecewise Modular Indices for $(m, n) = (2\ell + 1, 2\ell - 1)$ -/

section CaseTwoIndices

/-- Consecutive odd integers $2\ell + 1$ and $2\ell - 1$ are coprime for $\ell > 0$. -/
theorem coprime_two_mul_add_one_sub_one {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Nat.Coprime (2 * ℓ + 1) (2 * ℓ - 1) := by
  refine Nat.coprime_of_dvd' fun p hp h1 h2 ↦ ?_
  have hsub : p ∣ (2 * ℓ + 1) - (2 * ℓ - 1) := Nat.dvd_sub h1 h2
  rw [show (2 * ℓ + 1) - (2 * ℓ - 1) = 2 by omega] at hsub
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hsub
  subst hp2
  obtain ⟨k, hk⟩ := h1
  omega

/-- Lower-half ceiling formula $L(j) = j + 1$ for $(m, n) = (2\ell + 1, 2\ell - 1)$ and
$0 \le j < \ell$. -/
theorem ceilL_caseTwo_left {ℓ : ℕ} {j : ℤ} (hj0 : 0 ≤ j) (hj : j < ℓ) :
    ceilL (2 * ℓ + 1) (2 * ℓ - 1) j = j + 1 := by
  have hm : 0 < 2 * ℓ + 1 := by omega
  have hcast_n : ((2 * ℓ - 1 : ℕ) : ℤ) = 2 * (ℓ : ℤ) - 1 := by omega
  have hcast_m : ((2 * ℓ + 1 : ℕ) : ℤ) = 2 * (ℓ : ℤ) + 1 := by omega
  refine le_antisymm ?_ ?_
  · rw [ceilL_le_iff hm, hcast_n, hcast_m]
    nlinarith
  · by_contra hlt
    have hle : ceilL (2 * ℓ + 1) (2 * ℓ - 1) j ≤ j := by omega
    rw [ceilL_le_iff hm, hcast_n, hcast_m] at hle
    nlinarith

/-- Lower-half modular index $\kappa(j) = 2\ell - 2 - 2j$ for $(m, n) = (2\ell + 1, 2\ell - 1)$
and $0 \le j < \ell$. -/
theorem kappaIdx_caseTwo_left {ℓ : ℕ} {j : ℤ} (hj0 : 0 ≤ j) (hj : j < ℓ) :
    kappaIdx (2 * ℓ + 1) (2 * ℓ - 1) j = 2 * (ℓ : ℤ) - 2 - 2 * j := by
  have hcast_n : ((2 * ℓ - 1 : ℕ) : ℤ) = 2 * (ℓ : ℤ) - 1 := by omega
  have hcast_m : ((2 * ℓ + 1 : ℕ) : ℤ) = 2 * (ℓ : ℤ) + 1 := by omega
  rw [kappaIdx_def, ceilL_caseTwo_left hj0 hj, hcast_n, hcast_m]
  ring

/-- Lower-half diagonal exponent $E(j) = 0$ for $(m, n) = (2\ell + 1, 2\ell - 1)$ and
$0 \le j < \ell$. -/
theorem expE_caseTwo_left {ℓ : ℕ} {j : ℤ} (hj0 : 0 ≤ j) (hj : j < ℓ) :
    expE (2 * ℓ + 1) (2 * ℓ - 1) j = 0 := by
  rw [expE_def, ceilL_caseTwo_left hj0 hj]
  ring

/-- Upper-half ceiling formula $L(j) = j$ for $(m, n) = (2\ell + 1, 2\ell - 1)$ and
$\ell \le j < 2\ell$. -/
theorem ceilL_caseTwo_right {ℓ : ℕ} {j : ℤ} (hj0 : (ℓ : ℤ) ≤ j) (hj : j < 2 * ℓ) :
    ceilL (2 * ℓ + 1) (2 * ℓ - 1) j = j := by
  have hm : 0 < 2 * ℓ + 1 := by omega
  have hcast_n : ((2 * ℓ - 1 : ℕ) : ℤ) = 2 * (ℓ : ℤ) - 1 := by omega
  have hcast_m : ((2 * ℓ + 1 : ℕ) : ℤ) = 2 * (ℓ : ℤ) + 1 := by omega
  refine le_antisymm ?_ ?_
  · rw [ceilL_le_iff hm, hcast_n, hcast_m]
    nlinarith
  · by_contra hlt
    have hle : ceilL (2 * ℓ + 1) (2 * ℓ - 1) j ≤ j - 1 := by omega
    rw [ceilL_le_iff hm, hcast_n, hcast_m] at hle
    nlinarith

/-- Upper-half modular index $\kappa(j) = 4\ell - 1 - 2j$ for $(m, n) = (2\ell + 1, 2\ell - 1)$
and $\ell \le j < 2\ell$. -/
theorem kappaIdx_caseTwo_right {ℓ : ℕ} {j : ℤ} (hj0 : (ℓ : ℤ) ≤ j) (hj : j < 2 * ℓ) :
    kappaIdx (2 * ℓ + 1) (2 * ℓ - 1) j = 4 * (ℓ : ℤ) - 1 - 2 * j := by
  have hcast_n : ((2 * ℓ - 1 : ℕ) : ℤ) = 2 * (ℓ : ℤ) - 1 := by omega
  have hcast_m : ((2 * ℓ + 1 : ℕ) : ℤ) = 2 * (ℓ : ℤ) + 1 := by omega
  rw [kappaIdx_def, ceilL_caseTwo_right hj0 hj, hcast_n, hcast_m]
  ring

/-- Upper-half diagonal exponent $E(j) = 1$ for $(m, n) = (2\ell + 1, 2\ell - 1)$ and
$\ell \le j < 2\ell$. -/
theorem expE_caseTwo_right {ℓ : ℕ} {j : ℤ} (hj0 : (ℓ : ℤ) ≤ j) (hj : j < 2 * ℓ) :
    expE (2 * ℓ + 1) (2 * ℓ - 1) j = 1 := by
  rw [expE_def, ceilL_caseTwo_right hj0 hj]
  ring

end CaseTwoIndices

/-! ### 2. Coefficient Formulas and Quartic Form of $Q_{2\ell+1,2\ell-1}$ -/

section CaseTwoPoly

/-- Outer coefficient $\alpha_0(\ell) = \frac{1}{6}\ell(\ell + 1)(2\ell + 1)$ of
$Q_{2\ell+1,2\ell-1}$. -/
def alpha0CaseTwo (ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 6

/-- Definitional expansion of `alpha0CaseTwo`. -/
theorem alpha0CaseTwo_def (ℓ : ℕ) :
    alpha0CaseTwo ℓ = (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 6 := by rfl

/-- Linear/cubic coefficient $\alpha_1(\ell) = \ell(\ell + 1)(2\ell + 1)$ of
$Q_{2\ell+1,2\ell-1}$. -/
def alpha1CaseTwo (ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1)

/-- Definitional expansion of `alpha1CaseTwo`. -/
theorem alpha1CaseTwo_def (ℓ : ℕ) :
    alpha1CaseTwo ℓ = (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) := by rfl

/-- Central quadratic coefficient $\alpha_2(\ell) = \frac{1}{3}(2\ell + 1)(5\ell^2 + 5\ell + 3)$
of $Q_{2\ell+1,2\ell-1}$. -/
def alpha2CaseTwo (ℓ : ℕ) : ℝ :=
  (2 * ℓ + 1 : ℝ) * (5 * ℓ ^ 2 + 5 * ℓ + 3) / 3

/-- Definitional expansion of `alpha2CaseTwo`. -/
theorem alpha2CaseTwo_def (ℓ : ℕ) :
    alpha2CaseTwo ℓ = (2 * ℓ + 1 : ℝ) * (5 * ℓ ^ 2 + 5 * ℓ + 3) / 3 := by rfl

/-- Strict positivity $\alpha_0(\ell) > 0$ for $\ell > 0$. -/
theorem alpha0CaseTwo_pos {ℓ : ℕ} (hℓ : 0 < ℓ) : 0 < alpha0CaseTwo ℓ := by
  rw [alpha0CaseTwo_def]
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  positivity

/-- Strict positivity $\alpha_1(\ell) > 0$ for $\ell > 0$. -/
theorem alpha1CaseTwo_pos {ℓ : ℕ} (hℓ : 0 < ℓ) : 0 < alpha1CaseTwo ℓ := by
  rw [alpha1CaseTwo_def]
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  positivity

/-- Strict positivity $\alpha_2(\ell) > 0$ for all $\ell \in \mathbb{N}$. -/
theorem alpha2CaseTwo_pos (ℓ : ℕ) : 0 < alpha2CaseTwo ℓ := by
  rw [alpha2CaseTwo_def]
  positivity

/-- Exact proportionality $\alpha_1(\ell) = 6 \alpha_0(\ell)$. -/
theorem alpha1CaseTwo_eq_six_mul (ℓ : ℕ) : alpha1CaseTwo ℓ = 6 * alpha0CaseTwo ℓ := by
  rw [alpha1CaseTwo_def, alpha0CaseTwo_def]
  ring

/-- Ratio formula $\alpha_2(\ell) = \alpha_0(\ell)(10 + 6/(\ell^2 + \ell))$ for $\ell > 0$. -/
theorem alpha2CaseTwo_eq_alpha0_mul {ℓ : ℕ} (hℓ : 0 < ℓ) :
    alpha2CaseTwo ℓ = alpha0CaseTwo ℓ * (10 + 6 / ((ℓ : ℝ) ^ 2 + ℓ)) := by
  rw [alpha2CaseTwo_def, alpha0CaseTwo_def]
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hden : (ℓ : ℝ) ^ 2 + ℓ ≠ 0 := by positivity
  field_simp [hden]
  ring

private lemma sum_range_nat_real (ℓ : ℕ) :
    ∑ k ∈ Finset.range ℓ, (k : ℝ) = (ℓ : ℝ) * (ℓ - 1) / 2 := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_nat_sq_real (ℓ : ℕ) :
    ∑ k ∈ Finset.range ℓ, (k : ℝ) ^ 2 = (ℓ : ℝ) * (ℓ - 1) * (2 * ℓ - 1) / 6 := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_add_one_sq_caseTwo (ℓ : ℕ) :
    ∑ j ∈ Finset.range ℓ, ((j : ℝ) + 1) ^ 2 = (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 6 := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_q1_left_caseTwo (ℓ : ℕ) :
    ∑ j ∈ Finset.range ℓ, ((j : ℝ) + 1) * (2 * (ℓ : ℝ) - 1 - 2 * j) =
      (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 6 := by
  have hexp :
      ∑ j ∈ Finset.range ℓ, ((j : ℝ) + 1) * (2 * (ℓ : ℝ) - 1 - 2 * j) =
        ∑ j ∈ Finset.range ℓ,
          ((2 * (ℓ : ℝ) - 1) + (2 * (ℓ : ℝ) - 3) * (j : ℝ) - 2 * (j : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, sum_range_nat_real, sum_range_nat_sq_real]
  ring

private lemma sum_q1_right_caseTwo (ℓ : ℕ) :
    ∑ k ∈ Finset.range ℓ, ((ℓ : ℝ) + k + 1) * (2 * (ℓ : ℝ) - 2 * k) =
      2 * (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 3 := by
  have hexp :
      ∑ k ∈ Finset.range ℓ, ((ℓ : ℝ) + k + 1) * (2 * (ℓ : ℝ) - 2 * k) =
        ∑ k ∈ Finset.range ℓ, (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) - 2 * (k : ℝ) - 2 * (k : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, sum_range_nat_real, sum_range_nat_sq_real]
  ring

private lemma sum_q2_right_caseTwo (ℓ : ℕ) :
    ∑ k ∈ Finset.range ℓ, ((ℓ : ℝ) + k + 1) * (2 * (k : ℝ) + 1) =
      (ℓ : ℝ) * (2 * ℓ + 1) * (5 * ℓ - 1) / 6 := by
  have hexp :
      ∑ k ∈ Finset.range ℓ, ((ℓ : ℝ) + k + 1) * (2 * (k : ℝ) + 1) =
        ∑ k ∈ Finset.range ℓ,
          (((ℓ : ℝ) + 1) + (2 * (ℓ : ℝ) + 3) * (k : ℝ) + 2 * (k : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, sum_range_nat_real, sum_range_nat_sq_real]
  ring

/-- Explicit formula $q_0(s) = (2\ell + 1)^2 s^2$ for $(m, n) = (2\ell + 1, 2\ell - 1)$ and
$\ell > 0$. -/
theorem qTerm0_caseTwo {ℓ : ℕ} (hℓ : 0 < ℓ) :
    qTerm0 (2 * ℓ + 1) (2 * ℓ - 1) = Polynomial.C ((2 * (ℓ : ℝ) + 1) ^ 2) * Polynomial.X ^ 2 := by
  rw [qTerm0_def, show (2 * ℓ + 1) - (2 * ℓ - 1) = 2 by omega]
  push_cast
  rfl

/-- Explicit formula for $q_1(s)$ when $(m, n) = (2\ell + 1, 2\ell - 1)$ and $\ell > 0$. -/
theorem qTerm1_caseTwo {ℓ : ℕ} (hℓ : 0 < ℓ) :
    qTerm1 (2 * ℓ + 1) (2 * ℓ - 1) =
      Polynomial.C ((ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 6) +
        Polynomial.C (2 * (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 3) * Polynomial.X := by
  rw [qTerm1_def, show 2 * ℓ + 1 - 1 = ℓ + ℓ by omega, Finset.sum_range_add]
  have hL :
      ∑ j ∈ Finset.range ℓ,
          Polynomial.C ((((j : ℤ) + 1) * (kappaIdx (2 * ℓ + 1) (2 * ℓ - 1) j + 1) : ℤ) : ℝ) *
            Polynomial.X ^ (expE (2 * ℓ + 1) (2 * ℓ - 1) j).toNat =
        Polynomial.C (∑ j ∈ Finset.range ℓ, ((j : ℝ) + 1) * (2 * (ℓ : ℝ) - 1 - 2 * j)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : (j : ℤ) < ℓ := Int.ofNat_lt.mpr (Finset.mem_range.mp hj)
    rw [kappaIdx_caseTwo_left (Int.natCast_nonneg j) hjlt,
      expE_caseTwo_left (Int.natCast_nonneg j) hjlt]
    simp only [Int.toNat_zero, pow_zero, mul_one]
    congr 1
    push_cast
    ring
  have hR :
      ∑ k ∈ Finset.range ℓ,
          Polynomial.C (((((ℓ + k : ℕ) : ℤ) + 1) *
              (kappaIdx (2 * ℓ + 1) (2 * ℓ - 1) (ℓ + k : ℕ) + 1) : ℤ) : ℝ) *
            Polynomial.X ^ (expE (2 * ℓ + 1) (2 * ℓ - 1) (ℓ + k : ℕ)).toNat =
        Polynomial.C (∑ k ∈ Finset.range ℓ, ((ℓ : ℝ) + k + 1) * (2 * (ℓ : ℝ) - 2 * k)) *
          Polynomial.X := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < ℓ := Finset.mem_range.mp hk
    have hge : (ℓ : ℤ) ≤ ((ℓ + k : ℕ) : ℤ) := by omega
    have hlt : ((ℓ + k : ℕ) : ℤ) < 2 * (ℓ : ℤ) := by omega
    rw [kappaIdx_caseTwo_right hge hlt, expE_caseTwo_right hge hlt]
    simp only [Int.toNat_one, pow_one]
    congr 2
    push_cast
    ring
  rw [hL, hR, sum_q1_left_caseTwo, sum_q1_right_caseTwo]

/-- Explicit formula for $q_2(s)$ when $(m, n) = (2\ell + 1, 2\ell - 1)$ and $\ell > 0$. -/
theorem qTerm2_caseTwo {ℓ : ℕ} (hℓ : 0 < ℓ) :
    qTerm2 (2 * ℓ + 1) (2 * ℓ - 1) =
      Polynomial.C ((ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 3) * Polynomial.X +
        Polynomial.C ((ℓ : ℝ) * (2 * ℓ + 1) * (5 * ℓ - 1) / 6) * Polynomial.X ^ 2 := by
  rw [qTerm2_def, show 2 * ℓ + 1 - 1 = ℓ + ℓ by omega, Finset.sum_range_add]
  have hL :
      ∑ j ∈ Finset.range ℓ,
          Polynomial.C ((((j : ℤ) + 1) *
              ((2 * ℓ + 1 : ℕ) - kappaIdx (2 * ℓ + 1) (2 * ℓ - 1) j - 1) : ℤ) : ℝ) *
            Polynomial.X ^ ((expE (2 * ℓ + 1) (2 * ℓ - 1) j).toNat + 1) =
        Polynomial.C (2 * ∑ j ∈ Finset.range ℓ, ((j : ℝ) + 1) ^ 2) * Polynomial.X := by
    rw [Finset.mul_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : (j : ℤ) < ℓ := Int.ofNat_lt.mpr (Finset.mem_range.mp hj)
    rw [kappaIdx_caseTwo_left (Int.natCast_nonneg j) hjlt,
      expE_caseTwo_left (Int.natCast_nonneg j) hjlt]
    simp only [Int.toNat_zero, zero_add, pow_one]
    congr 2
    push_cast
    ring
  have hR :
      ∑ k ∈ Finset.range ℓ,
          Polynomial.C (((((ℓ + k : ℕ) : ℤ) + 1) *
              ((2 * ℓ + 1 : ℕ) - kappaIdx (2 * ℓ + 1) (2 * ℓ - 1) (ℓ + k : ℕ) - 1) : ℤ) : ℝ) *
            Polynomial.X ^ ((expE (2 * ℓ + 1) (2 * ℓ - 1) (ℓ + k : ℕ)).toNat + 1) =
        Polynomial.C (∑ k ∈ Finset.range ℓ, ((ℓ : ℝ) + k + 1) * (2 * (k : ℝ) + 1)) *
          Polynomial.X ^ 2 := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < ℓ := Finset.mem_range.mp hk
    have hge : (ℓ : ℤ) ≤ ((ℓ + k : ℕ) : ℤ) := by omega
    have hlt : ((ℓ + k : ℕ) : ℤ) < 2 * (ℓ : ℤ) := by omega
    rw [kappaIdx_caseTwo_right hge hlt, expE_caseTwo_right hge hlt]
    simp only [Int.toNat_one]
    congr 2
    push_cast
    ring
  rw [hL, hR, sum_range_add_one_sq_caseTwo, sum_q2_right_caseTwo,
    show 2 * ((ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 6) =
      (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 3 by ring]

/-- Explicit formula for $q_3(s)$ when $(m, n) = (2\ell + 1, 2\ell - 1)$ and $\ell > 0$, obtained
by palindromic reflection from $q_2(s)$. -/
theorem qTerm3_caseTwo {ℓ : ℕ} (hℓ : 0 < ℓ) :
    qTerm3 (2 * ℓ + 1) (2 * ℓ - 1) =
      Polynomial.C ((ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 3) * Polynomial.X ^ 3 +
        Polynomial.C ((ℓ : ℝ) * (2 * ℓ + 1) * (5 * ℓ - 1) / 6) * Polynomial.X ^ 2 := by
  have href := reflect_qTerm2 (m := 2 * ℓ + 1) (n := 2 * ℓ - 1) (by omega) (by omega)
    (coprime_two_mul_add_one_sub_one hℓ)
  rw [show 2 * ((2 * ℓ + 1) - (2 * ℓ - 1)) = 4 by omega, qTerm2_caseTwo hℓ] at href
  have hX1 : Polynomial.C ((ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 3) * Polynomial.X =
      Polynomial.C ((ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 3) * Polynomial.X ^ 1 := by simp
  rw [← href, Polynomial.reflect_add, hX1, Polynomial.reflect_C_mul_X_pow,
    Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le (by decide : 1 ≤ 4),
    Polynomial.revAt_le (by decide : 2 ≤ 4)]

/-- Explicit formula for $q_4(s)$ when $(m, n) = (2\ell + 1, 2\ell - 1)$ and $\ell > 0$, obtained
by palindromic reflection from $q_1(s)$. -/
theorem qTerm4_caseTwo {ℓ : ℕ} (hℓ : 0 < ℓ) :
    qTerm4 (2 * ℓ + 1) (2 * ℓ - 1) =
      Polynomial.C ((ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 6) * Polynomial.X ^ 4 +
        Polynomial.C (2 * (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 3) * Polynomial.X ^ 3 := by
  have href := reflect_qTerm1 (m := 2 * ℓ + 1) (n := 2 * ℓ - 1) (by omega) (by omega)
    (coprime_two_mul_add_one_sub_one hℓ)
  rw [show 2 * ((2 * ℓ + 1) - (2 * ℓ - 1)) = 4 by omega, qTerm1_caseTwo hℓ] at href
  have hC0 : Polynomial.C ((ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 6) =
      Polynomial.C ((ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 6) * Polynomial.X ^ 0 := by simp
  have hX1 : Polynomial.C (2 * (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 3) * Polynomial.X =
      Polynomial.C (2 * (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 3) * Polynomial.X ^ 1 := by simp
  rw [hC0, hX1] at href
  rw [← href, Polynomial.reflect_add, Polynomial.reflect_C_mul_X_pow,
    Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le (by decide : 0 ≤ 4),
    Polynomial.revAt_le (by decide : 1 ≤ 4)]

/-- Explicit quartic representation
$Q_{2\ell+1,2\ell-1}(s) = \alpha_0(\ell)(1 + s^4) + \alpha_1(\ell)(s + s^3) +
\alpha_2(\ell) s^2$ for $\ell > 0$. -/
theorem diagPolyQ_caseTwo {ℓ : ℕ} (hℓ : 0 < ℓ) :
    diagPolyQ (2 * ℓ + 1) (2 * ℓ - 1) =
      Polynomial.C (alpha0CaseTwo ℓ) * (1 + Polynomial.X ^ 4) +
        Polynomial.C (alpha1CaseTwo ℓ) * (Polynomial.X + Polynomial.X ^ 3) +
        Polynomial.C (alpha2CaseTwo ℓ) * Polynomial.X ^ 2 := by
  rw [diagPolyQ_eq_qTerm (by omega) (by omega) (coprime_two_mul_add_one_sub_one hℓ),
    qTerm0_caseTwo hℓ, qTerm1_caseTwo hℓ, qTerm2_caseTwo hℓ, qTerm3_caseTwo hℓ, qTerm4_caseTwo hℓ]
  have ha0 : (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 6 = alpha0CaseTwo ℓ := rfl
  have ha1 :
      2 * (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 3 + (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 3 =
        alpha1CaseTwo ℓ := by
    rw [alpha1CaseTwo_def]
    ring
  have ha2 :
      (2 * (ℓ : ℝ) + 1) ^ 2 + (ℓ : ℝ) * (2 * ℓ + 1) * (5 * ℓ - 1) / 6 +
          (ℓ : ℝ) * (2 * ℓ + 1) * (5 * ℓ - 1) / 6 = alpha2CaseTwo ℓ := by
    rw [alpha2CaseTwo_def]
    ring
  rw [← ha0, ← ha1, ← ha2]
  simp only [map_add]
  ring

end CaseTwoPoly

/-! ### 3. Reduced Polynomial $s^2 R_\ell(s)$, Unit-Circle Quadratic $G_\ell$, and Two Roots -/

section CaseTwoUnitCircle

/-- Monic rescaled quartic $s^2 R_\ell(s) = 1 + 6s + (10 + 6/(\ell^2 + \ell))s^2 + 6s^3 + s^4$. -/
noncomputable def monicCaseTwoPoly (ℓ : ℕ) : ℝ[X] :=
  1 + Polynomial.C 6 * Polynomial.X +
    Polynomial.C (10 + 6 / ((ℓ : ℝ) ^ 2 + ℓ)) * Polynomial.X ^ 2 +
    Polynomial.C 6 * Polynomial.X ^ 3 + Polynomial.X ^ 4

/-- Definitional expansion of `monicCaseTwoPoly`. -/
theorem monicCaseTwoPoly_def (ℓ : ℕ) :
    monicCaseTwoPoly ℓ =
      1 + Polynomial.C 6 * Polynomial.X +
        Polynomial.C (10 + 6 / ((ℓ : ℝ) ^ 2 + ℓ)) * Polynomial.X ^ 2 +
        Polynomial.C 6 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by rfl

/-- Factorization $Q_{2\ell+1,2\ell-1}(s) = \alpha_0(\ell) \cdot (s^2 R_\ell(s))$
for $\ell > 0$. -/
theorem diagPolyQ_caseTwo_eq_alpha0_mul_monic {ℓ : ℕ} (hℓ : 0 < ℓ) :
    diagPolyQ (2 * ℓ + 1) (2 * ℓ - 1) =
      Polynomial.C (alpha0CaseTwo ℓ) * monicCaseTwoPoly ℓ := by
  rw [diagPolyQ_caseTwo hℓ, monicCaseTwoPoly_def, alpha1CaseTwo_eq_six_mul,
    alpha2CaseTwo_eq_alpha0_mul hℓ]
  simp only [map_mul, map_ofNat]
  ring

/-- Unit-circle reduced quadratic $G_\ell(x) = 4x^2 + 12x + (8 + 6/(\ell^2 + \ell))$. -/
def cosQuadCaseTwo (ℓ : ℕ) (x : ℝ) : ℝ :=
  4 * x ^ 2 + 12 * x + (8 + 6 / ((ℓ : ℝ) ^ 2 + ℓ))

/-- Definitional expansion of `cosQuadCaseTwo`. -/
theorem cosQuadCaseTwo_def (ℓ : ℕ) (x : ℝ) :
    cosQuadCaseTwo ℓ x = 4 * x ^ 2 + 12 * x + (8 + 6 / ((ℓ : ℝ) ^ 2 + ℓ)) := by rfl

private lemma sq_add_one_eq_two_re_mul_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z ^ 2 + 1 = 2 * (z.re : ℂ) * z := by
  have hnsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz, one_pow, Complex.normSq_apply] at h
    linarith [sq z.re, sq z.im]
  apply Complex.ext
  · simp [sq]
    linarith
  · simp [sq]
    ring

/-- Exact unit-circle reduction identity
$(s^2 R_\ell(s))|_{s=z} = z^2 G_\ell(\mathrm{Re}\, z)$ whenever $\|z\| = 1$. -/
theorem eval_monicCaseTwoPoly_of_norm_eq_one (ℓ : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ((monicCaseTwoPoly ℓ).map (algebraMap ℝ ℂ)).eval z =
      z ^ 2 * ((cosQuadCaseTwo ℓ z.re : ℝ) : ℂ) := by
  rw [monicCaseTwoPoly_def, cosQuadCaseTwo_def]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
    Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X,
    Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_div]
  have hrel := sq_add_one_eq_two_re_mul_of_norm_eq_one hz
  linear_combination (z ^ 2 + 2 * (z.re : ℂ) * z + 6 * z + 1) * hrel

/-- Strict positivity $G_\ell(x) > 0$ for all $x \in [-1, 1]$ and $\ell > 0$. -/
theorem cosQuadCaseTwo_pos_of_mem_Icc {ℓ : ℕ} (hℓ : 0 < ℓ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 < cosQuadCaseTwo ℓ x := by
  rw [cosQuadCaseTwo_def]
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hfrac : (0 : ℝ) < 6 / ((ℓ : ℝ) ^ 2 + ℓ) := by positivity
  have hge : 0 ≤ x + 1 := by linarith [hx.1]
  have hdecomp : 4 * x ^ 2 + 12 * x + 8 = 4 * (x + 1) ^ 2 + 4 * (x + 1) := by ring
  nlinarith

/-- Explicit complex roots $-\frac{3}{2} \pm i\frac{\sqrt{2}}{2}$ of $G_1(z) = 4z^2 + 12z + 11$. -/
theorem cosQuadCaseTwo_one_complex_isRoot_iff (w : ℂ) :
    4 * w ^ 2 + 12 * w + 11 = 0 ↔
      w = (-3 / 2 : ℂ) + (Real.sqrt 2 / 2 : ℝ) * Complex.I ∨
        w = (-3 / 2 : ℂ) - (Real.sqrt 2 / 2 : ℝ) * Complex.I := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hfac :
      4 * w ^ 2 + 12 * w + 11 =
        4 * (w - ((-3 / 2 : ℂ) + (Real.sqrt 2 / 2 : ℝ) * Complex.I)) *
          (w - ((-3 / 2 : ℂ) - (Real.sqrt 2 / 2 : ℝ) * Complex.I)) := by
    push_cast
    linear_combination (Real.sqrt 2 : ℂ) ^ 2 * Complex.I_sq - hsq
  rw [hfac]
  simp [mul_eq_zero, sub_eq_zero]

/-- Explicit value $G_1(x) = 4x^2 + 12x + 11$. -/
theorem cosQuadCaseTwo_one (x : ℝ) : cosQuadCaseTwo 1 x = 4 * x ^ 2 + 12 * x + 11 := by
  rw [cosQuadCaseTwo_def]
  norm_num

/-- Larger real root $r_1(\ell) = -\frac{3}{2} + \frac{1}{2}\sqrt{1 - 6/(\ell^2 + \ell)}$ of
$G_\ell$ for $\ell \ge 2$. -/
noncomputable def cosRootOneCaseTwo (ℓ : ℕ) : ℝ :=
  -3 / 2 + Real.sqrt (1 - 6 / ((ℓ : ℝ) ^ 2 + ℓ)) / 2

/-- Definitional expansion of `cosRootOneCaseTwo`. -/
theorem cosRootOneCaseTwo_def (ℓ : ℕ) :
    cosRootOneCaseTwo ℓ = -3 / 2 + Real.sqrt (1 - 6 / ((ℓ : ℝ) ^ 2 + ℓ)) / 2 := by rfl

/-- Smaller real root $r_2(\ell) = -\frac{3}{2} - \frac{1}{2}\sqrt{1 - 6/(\ell^2 + \ell)}$ of
$G_\ell$ for $\ell \ge 2$. -/
noncomputable def cosRootTwoCaseTwo (ℓ : ℕ) : ℝ :=
  -3 / 2 - Real.sqrt (1 - 6 / ((ℓ : ℝ) ^ 2 + ℓ)) / 2

/-- Definitional expansion of `cosRootTwoCaseTwo`. -/
theorem cosRootTwoCaseTwo_def (ℓ : ℕ) :
    cosRootTwoCaseTwo ℓ = -3 / 2 - Real.sqrt (1 - 6 / ((ℓ : ℝ) ^ 2 + ℓ)) / 2 := by rfl

private lemma disc_cosQuad_nonneg {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    0 ≤ 1 - 6 / ((ℓ : ℝ) ^ 2 + ℓ) := by
  have hℓR : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hden : (6 : ℝ) ≤ (ℓ : ℝ) ^ 2 + ℓ := by nlinarith
  have hle : 6 / ((ℓ : ℝ) ^ 2 + ℓ) ≤ 1 := (div_le_one (by linarith)).mpr hden
  linarith

private lemma disc_cosQuad_lt_one {ℓ : ℕ} (hℓ : 0 < ℓ) :
    1 - 6 / ((ℓ : ℝ) ^ 2 + ℓ) < 1 := by
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hpos : (0 : ℝ) < 6 / ((ℓ : ℝ) ^ 2 + ℓ) := by positivity
  linarith

private lemma disc_cosQuad_pos {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    0 < 1 - 6 / ((ℓ : ℝ) ^ 2 + ℓ) := by
  have hℓR : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hden : (6 : ℝ) < (ℓ : ℝ) ^ 2 + ℓ := by nlinarith
  have hlt : 6 / ((ℓ : ℝ) ^ 2 + ℓ) < 1 := (div_lt_one (by linarith)).mpr hden
  linarith

/-- Factorization $G_\ell(x) = 4(x - r_1(\ell))(x - r_2(\ell))$ for $\ell \ge 2$. -/
theorem cosQuadCaseTwo_eq_mul_roots {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x : ℝ) :
    cosQuadCaseTwo ℓ x = 4 * (x - cosRootOneCaseTwo ℓ) * (x - cosRootTwoCaseTwo ℓ) := by
  rw [cosQuadCaseTwo_def, cosRootOneCaseTwo_def, cosRootTwoCaseTwo_def]
  have hsq := Real.sq_sqrt (disc_cosQuad_nonneg hℓ)
  linear_combination hsq

/-- Localization $r_1(\ell) \in [-3/2, -1)$ for $\ell \ge 2$. -/
theorem cosRootOneCaseTwo_mem_Ico {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    cosRootOneCaseTwo ℓ ∈ Set.Ico (-3 / 2 : ℝ) (-1) := by
  rw [cosRootOneCaseTwo_def, Set.mem_Ico]
  have h0 : 0 ≤ Real.sqrt (1 - 6 / ((ℓ : ℝ) ^ 2 + ℓ)) := Real.sqrt_nonneg _
  have h1 : Real.sqrt (1 - 6 / ((ℓ : ℝ) ^ 2 + ℓ)) < 1 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [disc_cosQuad_lt_one (by omega : 0 < ℓ)])
  exact ⟨by linarith, by linarith⟩

/-- Localization $r_2(\ell) \in (-2, -3/2]$ for $\ell \ge 2$. -/
theorem cosRootTwoCaseTwo_mem_Ioc {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    cosRootTwoCaseTwo ℓ ∈ Set.Ioc (-2 : ℝ) (-3 / 2) := by
  rw [cosRootTwoCaseTwo_def, Set.mem_Ioc]
  have h0 : 0 ≤ Real.sqrt (1 - 6 / ((ℓ : ℝ) ^ 2 + ℓ)) := Real.sqrt_nonneg _
  have h1 : Real.sqrt (1 - 6 / ((ℓ : ℝ) ^ 2 + ℓ)) < 1 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [disc_cosQuad_lt_one (by omega : 0 < ℓ)])
  exact ⟨by linarith, by linarith⟩

/-- Coincident root value $r_1(2) = -3/2$. -/
theorem cosRootOneCaseTwo_two : cosRootOneCaseTwo 2 = -3 / 2 := by
  rw [cosRootOneCaseTwo_def]
  norm_num

/-- Coincident root value $r_2(2) = -3/2$. -/
theorem cosRootTwoCaseTwo_two : cosRootTwoCaseTwo 2 = -3 / 2 := by
  rw [cosRootTwoCaseTwo_def]
  norm_num

/-- Strict separation $r_2(\ell) < r_1(\ell)$ for $\ell \ge 3$. -/
theorem cosRootTwoCaseTwo_lt_cosRootOneCaseTwo {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    cosRootTwoCaseTwo ℓ < cosRootOneCaseTwo ℓ := by
  rw [cosRootTwoCaseTwo_def, cosRootOneCaseTwo_def]
  have hpos : 0 < Real.sqrt (1 - 6 / ((ℓ : ℝ) ^ 2 + ℓ)) :=
    Real.sqrt_pos.mpr (disc_cosQuad_pos hℓ)
  linarith

/-- Nonvanishing of $Q_{2\ell+1,2\ell-1}$ on the unit circle $\{z \in \mathbb{C} : \|z\| = 1\}$
for $\ell > 0$. -/
theorem diagPolyQ_caseTwo_no_unitCircle_roots {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∀ z : ℂ, ‖z‖ = 1 → ¬ ((diagPolyQ (2 * ℓ + 1) (2 * ℓ - 1)).map (algebraMap ℝ ℂ)).IsRoot z := by
  intro z hz hroot
  rw [Polynomial.IsRoot.def, diagPolyQ_caseTwo_eq_alpha0_mul_monic hℓ, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Complex.coe_algebraMap,
    eval_monicCaseTwoPoly_of_norm_eq_one ℓ hz] at hroot
  have hα : ((alpha0CaseTwo ℓ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (alpha0CaseTwo_pos hℓ).ne'
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hre_mem : z.re ∈ Set.Icc (-1 : ℝ) 1 := by
    have habs : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz.le
    exact abs_le.mp habs
  have hG : ((cosQuadCaseTwo ℓ z.re : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (cosQuadCaseTwo_pos_of_mem_Icc hℓ hre_mem).ne'
  exact mul_ne_zero hα (mul_ne_zero (pow_ne_zero 2 hz0) hG) hroot

/-- Exact multiplicity-counted root count of $Q_{2\ell+1,2\ell-1}$ inside $\mathbb{D}^*$ equals $2$
for $\ell > 0$. -/
theorem diagPolyQ_caseTwo_card_roots_puncturedBall {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (@Multiset.filter ℂ (· ∈ Metric.ball (0 : ℂ) 1 \ {0}) (Classical.decPred _)
      ((diagPolyQ (2 * ℓ + 1) (2 * ℓ - 1)).map (algebraMap ℝ ℂ)).roots).card = 2 := by
  have hcard := diagPolyQ_card_roots_puncturedBall_of_no_unitCircle_roots (m := 2 * ℓ + 1)
    (n := 2 * ℓ - 1) (by omega) (by omega) (coprime_two_mul_add_one_sub_one hℓ)
    (diagPolyQ_caseTwo_no_unitCircle_roots hℓ)
  simpa [show (2 * ℓ + 1) - (2 * ℓ - 1) = 2 by omega] using hcard

/-- Existence of a root of $Q_{2\ell+1,2\ell-1}$ inside the punctured unit disk $\mathbb{D}^*$ for
$\ell > 0$. -/
theorem diagPolyQ_caseTwo_exists_root_puncturedBall {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
      ((diagPolyQ (2 * ℓ + 1) (2 * ℓ - 1)).map (algebraMap ℝ ℂ)).IsRoot z := by
  have hpos : 0 < (@Multiset.filter ℂ (· ∈ Metric.ball (0 : ℂ) 1 \ {0}) (Classical.decPred _)
      ((diagPolyQ (2 * ℓ + 1) (2 * ℓ - 1)).map (algebraMap ℝ ℂ)).roots).card := by
    rw [diagPolyQ_caseTwo_card_roots_puncturedBall hℓ]
    decide
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  rw [@Multiset.mem_filter _ _ (Classical.decPred _)] at hz
  have hp0 : (diagPolyQ (2 * ℓ + 1) (2 * ℓ - 1)).map (algebraMap ℝ ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (diagPolyQ_ne_zero (by omega) (by omega)
      (coprime_two_mul_add_one_sub_one hℓ))
  exact ⟨z, hz.2, (Polynomial.mem_roots hp0).mp hz.1⟩

end CaseTwoUnitCircle

/-! ### 4. Asymptotic Polynomial Limit, Explicit Interior Roots, and Double Root at $\ell = 2$ -/

section CaseTwoLimits

private lemma tendsto_six_div_sq_add :
    Filter.Tendsto (fun ℓ : ℕ ↦ (6 : ℝ) / ((ℓ : ℝ) ^ 2 + ℓ)) Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 2 + ℓ) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (f := fun ℓ : ℕ ↦ (ℓ : ℝ)) (fun ℓ ↦ ?_)
      tendsto_natCast_atTop_atTop
    have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    nlinarith
  exact tendsto_const_nhds.div_atTop hsq

/-- Pointwise polynomial limit
$\lim_{\ell \to \infty} s^2 R_\ell(s) = (s + 1)^2(s^2 + 4s + 1)$ for every $s \in \mathbb{C}$. -/
theorem tendsto_eval_monicCaseTwoPoly (s : ℂ) :
    Filter.Tendsto (fun ℓ ↦ ((monicCaseTwoPoly ℓ).map (algebraMap ℝ ℂ)).eval s)
      Filter.atTop (nhds ((s + 1) ^ 2 * (s ^ 2 + 4 * s + 1))) := by
  have hfrac :
      Filter.Tendsto (fun ℓ : ℕ ↦ ((6 / ((ℓ : ℝ) ^ 2 + ℓ) : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_six_div_sq_add
  have hbase :
      Filter.Tendsto (fun ℓ : ℕ ↦
        (1 : ℂ) + 6 * s + (10 + ((6 / ((ℓ : ℝ) ^ 2 + ℓ) : ℝ) : ℂ)) * s ^ 2 + 6 * s ^ 3 + s ^ 4)
        Filter.atTop (nhds ((1 : ℂ) + 6 * s + (10 + 0) * s ^ 2 + 6 * s ^ 3 + s ^ 4)) :=
    (((tendsto_const_nhds.add ((tendsto_const_nhds.add hfrac).mul tendsto_const_nhds)).add
      tendsto_const_nhds).add tendsto_const_nhds)
  have hlim_eq :
      (1 : ℂ) + 6 * s + (10 + 0) * s ^ 2 + 6 * s ^ 3 + s ^ 4 =
        (s + 1) ^ 2 * (s ^ 2 + 4 * s + 1) := by
    ring
  rw [hlim_eq] at hbase
  refine hbase.congr fun ℓ ↦ ?_
  rw [monicCaseTwoPoly_def]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
    Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X,
    Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_ofNat]

/-- First real interior root $s_A(\ell) = r_1(\ell) + \sqrt{r_1(\ell)^2 - 1} \in (-1, 0)$ of
$Q_{2\ell+1,2\ell-1}$ for $\ell \ge 2$, converging to $-1$ as $\ell \to \infty$. -/
noncomputable def rootCaseTwoA (ℓ : ℕ) : ℝ :=
  cosRootOneCaseTwo ℓ + Real.sqrt ((cosRootOneCaseTwo ℓ) ^ 2 - 1)

/-- Definitional expansion of `rootCaseTwoA`. -/
theorem rootCaseTwoA_def (ℓ : ℕ) :
    rootCaseTwoA ℓ = cosRootOneCaseTwo ℓ + Real.sqrt ((cosRootOneCaseTwo ℓ) ^ 2 - 1) := by rfl

/-- Second real interior root $s_B(\ell) = r_2(\ell) + \sqrt{r_2(\ell)^2 - 1} \in (-1, 0)$ of
$Q_{2\ell+1,2\ell-1}$ for $\ell \ge 2$, converging to $-2 + \sqrt{3}$ as $\ell \to \infty$. -/
noncomputable def rootCaseTwoB (ℓ : ℕ) : ℝ :=
  cosRootTwoCaseTwo ℓ + Real.sqrt ((cosRootTwoCaseTwo ℓ) ^ 2 - 1)

/-- Definitional expansion of `rootCaseTwoB`. -/
theorem rootCaseTwoB_def (ℓ : ℕ) :
    rootCaseTwoB ℓ = cosRootTwoCaseTwo ℓ + Real.sqrt ((cosRootTwoCaseTwo ℓ) ^ 2 - 1) := by rfl

/-- Real quadratic factorization
$s^2 R_\ell(s) = (s^2 - 2 r_1(\ell) s + 1)(s^2 - 2 r_2(\ell) s + 1)$ for $\ell \ge 2$. -/
theorem monicCaseTwoPoly_factor_quad {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    monicCaseTwoPoly ℓ =
      (Polynomial.X ^ 2 - Polynomial.C (2 * cosRootOneCaseTwo ℓ) * Polynomial.X + 1) *
        (Polynomial.X ^ 2 - Polynomial.C (2 * cosRootTwoCaseTwo ℓ) * Polynomial.X + 1) := by
  have hsum : cosRootOneCaseTwo ℓ + cosRootTwoCaseTwo ℓ = -3 := by
    rw [cosRootOneCaseTwo_def, cosRootTwoCaseTwo_def]
    ring
  have hprod : 4 * (cosRootOneCaseTwo ℓ * cosRootTwoCaseTwo ℓ) = 8 + 6 / ((ℓ : ℝ) ^ 2 + ℓ) := by
    rw [cosRootOneCaseTwo_def, cosRootTwoCaseTwo_def]
    have hsq := Real.sq_sqrt (disc_cosQuad_nonneg hℓ)
    linear_combination -hsq
  have h6 : -(2 * cosRootOneCaseTwo ℓ + 2 * cosRootTwoCaseTwo ℓ) = 6 := by linarith
  have h10 : 2 + 4 * (cosRootOneCaseTwo ℓ * cosRootTwoCaseTwo ℓ) =
      10 + 6 / ((ℓ : ℝ) ^ 2 + ℓ) := by linarith
  rw [monicCaseTwoPoly_def, ← h10, ← h6]
  simp only [map_neg, map_add, map_mul, map_ofNat]
  ring

private lemma quad_eval_interior_root {r : ℝ} (hr : r < -1) :
    (r + Real.sqrt (r ^ 2 - 1)) ^ 2 - 2 * r * (r + Real.sqrt (r ^ 2 - 1)) + 1 = 0 := by
  have hsq : Real.sqrt (r ^ 2 - 1) ^ 2 = r ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  linear_combination hsq

private lemma interior_root_mem_Ioo {r : ℝ} (hr : r < -1) :
    -1 < r + Real.sqrt (r ^ 2 - 1) ∧ r + Real.sqrt (r ^ 2 - 1) < 0 := by
  have hsq : Real.sqrt (r ^ 2 - 1) ^ 2 = r ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have h0 : 0 ≤ Real.sqrt (r ^ 2 - 1) := Real.sqrt_nonneg _
  have hgt : -r - 1 < Real.sqrt (r ^ 2 - 1) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hlt : Real.sqrt (r ^ 2 - 1) < -r := (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  exact ⟨by linarith, by linarith⟩

/-- Interior localization $-1 < s_A(\ell) < 0$ for $\ell \ge 2$. -/
theorem rootCaseTwoA_mem_Ioo {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    -1 < rootCaseTwoA ℓ ∧ rootCaseTwoA ℓ < 0 := by
  rw [rootCaseTwoA_def]
  exact interior_root_mem_Ioo (cosRootOneCaseTwo_mem_Ico hℓ).2

/-- Interior localization $-1 < s_B(\ell) < 0$ for $\ell \ge 2$. -/
theorem rootCaseTwoB_mem_Ioo {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    -1 < rootCaseTwoB ℓ ∧ rootCaseTwoB ℓ < 0 := by
  rw [rootCaseTwoB_def]
  have hlt : cosRootTwoCaseTwo ℓ < -1 :=
    (cosRootTwoCaseTwo_mem_Ioc hℓ).2.trans_lt (by norm_num)
  exact interior_root_mem_Ioo hlt

/-- Punctured-unit-disk membership $s_A(\ell) \in \mathbb{D}^*$ for $\ell \ge 2$. -/
theorem rootCaseTwoA_mem_puncturedBall {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ((rootCaseTwoA ℓ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
  obtain ⟨hgt, hlt⟩ := rootCaseTwoA_mem_Ioo hℓ
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨hgt, by linarith⟩
  · simp [Complex.ofReal_eq_zero, hlt.ne]

/-- Punctured-unit-disk membership $s_B(\ell) \in \mathbb{D}^*$ for $\ell \ge 2$. -/
theorem rootCaseTwoB_mem_puncturedBall {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ((rootCaseTwoB ℓ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
  obtain ⟨hgt, hlt⟩ := rootCaseTwoB_mem_Ioo hℓ
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨hgt, by linarith⟩
  · simp [Complex.ofReal_eq_zero, hlt.ne]

/-- Complex root property $Q_{2\ell+1,2\ell-1}(s_A(\ell)) = 0$ for $\ell \ge 2$. -/
theorem diagPolyQ_caseTwo_isRoot_rootCaseTwoA {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ((diagPolyQ (2 * ℓ + 1) (2 * ℓ - 1)).map (algebraMap ℝ ℂ)).IsRoot
      ((rootCaseTwoA ℓ : ℝ) : ℂ) := by
  rw [Polynomial.IsRoot.def, diagPolyQ_caseTwo_eq_alpha0_mul_monic (by omega),
    monicCaseTwoPoly_factor_quad hℓ]
  have hreal : rootCaseTwoA ℓ ^ 2 - 2 * cosRootOneCaseTwo ℓ * rootCaseTwoA ℓ + 1 = 0 := by
    rw [rootCaseTwoA_def]
    exact quad_eval_interior_root (cosRootOneCaseTwo_mem_Ico hℓ).2
  have hC :
      ((Polynomial.X ^ 2 - Polynomial.C (2 * cosRootOneCaseTwo ℓ) * Polynomial.X + 1).map
        (algebraMap ℝ ℂ)).eval ((rootCaseTwoA ℓ : ℝ) : ℂ) = 0 := by
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_one, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, Complex.coe_algebraMap]
    exact_mod_cast hreal
  simp only [Polynomial.map_mul, Polynomial.eval_mul, hC, zero_mul, mul_zero]

/-- Complex root property $Q_{2\ell+1,2\ell-1}(s_B(\ell)) = 0$ for $\ell \ge 2$. -/
theorem diagPolyQ_caseTwo_isRoot_rootCaseTwoB {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ((diagPolyQ (2 * ℓ + 1) (2 * ℓ - 1)).map (algebraMap ℝ ℂ)).IsRoot
      ((rootCaseTwoB ℓ : ℝ) : ℂ) := by
  rw [Polynomial.IsRoot.def, diagPolyQ_caseTwo_eq_alpha0_mul_monic (by omega),
    monicCaseTwoPoly_factor_quad hℓ]
  have hlt : cosRootTwoCaseTwo ℓ < -1 :=
    (cosRootTwoCaseTwo_mem_Ioc hℓ).2.trans_lt (by norm_num)
  have hreal : rootCaseTwoB ℓ ^ 2 - 2 * cosRootTwoCaseTwo ℓ * rootCaseTwoB ℓ + 1 = 0 := by
    rw [rootCaseTwoB_def]
    exact quad_eval_interior_root hlt
  have hC :
      ((Polynomial.X ^ 2 - Polynomial.C (2 * cosRootTwoCaseTwo ℓ) * Polynomial.X + 1).map
        (algebraMap ℝ ℂ)).eval ((rootCaseTwoB ℓ : ℝ) : ℂ) = 0 := by
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_one, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, Complex.coe_algebraMap]
    exact_mod_cast hreal
  simp only [Polynomial.map_mul, Polynomial.eval_mul, hC, mul_zero]

/-- Strict ordering $s_A(\ell) < s_B(\ell)$ showing the two interior roots are distinct for
$\ell \ge 3$. -/
theorem rootCaseTwoA_lt_rootCaseTwoB {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    rootCaseTwoA ℓ < rootCaseTwoB ℓ := by
  rw [rootCaseTwoA_def, rootCaseTwoB_def]
  set a := cosRootTwoCaseTwo ℓ
  set b := cosRootOneCaseTwo ℓ
  have hab : a < b := cosRootTwoCaseTwo_lt_cosRootOneCaseTwo hℓ
  have hb : b < -1 := (cosRootOneCaseTwo_mem_Ico (by omega)).2
  have ha : a < -1 := hab.trans hb
  set u := Real.sqrt (a ^ 2 - 1)
  set v := Real.sqrt (b ^ 2 - 1)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by nlinarith)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by nlinarith)
  have hu_sq : u ^ 2 = a ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hv_sq : v ^ 2 = b ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hu_lt : u < -a := (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  have hv_lt : v < -b := (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  have hprod : (b - a) * (u + v) < (u - v) * (u + v) := by nlinarith
  nlinarith

/-- Explicit double-root value $s_A(2) = (-3 + \sqrt{5})/2$ at $\ell = 2$. -/
theorem rootCaseTwoA_two : rootCaseTwoA 2 = (-3 + Real.sqrt 5) / 2 := by
  rw [rootCaseTwoA_def, cosRootOneCaseTwo_two]
  have h5 : ((-3 / 2 : ℝ) ^ 2 - 1) = (5 : ℝ) / 4 := by norm_num
  rw [h5, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- Explicit double-root value $s_B(2) = (-3 + \sqrt{5})/2$ at $\ell = 2$. -/
theorem rootCaseTwoB_two : rootCaseTwoB 2 = (-3 + Real.sqrt 5) / 2 := by
  rw [rootCaseTwoB_def, cosRootTwoCaseTwo_two]
  have h5 : ((-3 / 2 : ℝ) ^ 2 - 1) = (5 : ℝ) / 4 := by norm_num
  rw [h5, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- Exact multiplicity $2$ of the interior double root $(-3 + \sqrt{5})/2$ in $Q_{5,3}(s)$
(corresponding to $\ell = 2$). -/
theorem rootMultiplicity_diagPolyQ_five_three :
    ((diagPolyQ 5 3).map (algebraMap ℝ ℂ)).rootMultiplicity
      (((-3 + Real.sqrt 5) / 2 : ℝ) : ℂ) = 2 := by
  set r₁ : ℂ := (((-3 + Real.sqrt 5) / 2 : ℝ) : ℂ)
  set r₂ : ℂ := (((-3 - Real.sqrt 5) / 2 : ℝ) : ℂ)
  have hsq5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hquad :
      (Polynomial.X ^ 2 + Polynomial.C (3 : ℂ) * Polynomial.X + 1 : ℂ[X]) =
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    have hr12 : -(r₁ + r₂) = 3 := by
      simp only [r₁, r₂]
      push_cast
      ring
    have hmul12 : r₁ * r₂ = 1 := by
      simp only [r₁, r₂]
      push_cast
      linear_combination (-1 / 4 : ℂ) * hsq5
    calc
      (Polynomial.X ^ 2 + Polynomial.C (3 : ℂ) * Polynomial.X + 1 : ℂ[X])
        = Polynomial.X ^ 2 + Polynomial.C (-(r₁ + r₂)) * Polynomial.X +
            Polynomial.C (r₁ * r₂) := by
          rw [hr12, hmul12, map_one]
      _ = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
          simp only [map_neg, map_add, map_mul]
          ring
  have hpoly :
      (diagPolyQ 5 3).map (algebraMap ℝ ℂ) =
        Polynomial.C ((alpha0CaseTwo 2 : ℝ) : ℂ) *
          (Polynomial.X - Polynomial.C r₁) ^ 2 * (Polynomial.X - Polynomial.C r₂) ^ 2 := by
    have hQ := diagPolyQ_caseTwo_eq_alpha0_mul_monic (ℓ := 2) (by decide)
    have hM := monicCaseTwoPoly_factor_quad (ℓ := 2) (by decide)
    rw [cosRootOneCaseTwo_two, cosRootTwoCaseTwo_two] at hM
    have hQ' : diagPolyQ 5 3 =
        Polynomial.C (alpha0CaseTwo 2) *
          (Polynomial.X ^ 2 + Polynomial.C (3 : ℝ) * Polynomial.X + 1) ^ 2 := by
      rw [show (5 : ℕ) = 2 * 2 + 1 by decide, show (3 : ℕ) = 2 * 2 - 1 by decide, hQ, hM]
      have h3 : (2 * (-3 / 2 : ℝ)) = -(3 : ℝ) := by norm_num
      rw [show Polynomial.X ^ 2 - Polynomial.C (2 * (-3 / 2 : ℝ)) * Polynomial.X + 1 =
        Polynomial.X ^ 2 + Polynomial.C (3 : ℝ) * Polynomial.X + 1 by
        rw [h3, map_neg]; ring]
      ring
    rw [hQ']
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_one, Complex.coe_algebraMap, Complex.ofReal_ofNat]
    rw [hquad]
    ring
  have hα : ((alpha0CaseTwo 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (alpha0CaseTwo_pos (by decide)).ne'
  have hne1 : (Polynomial.X - Polynomial.C r₁ : ℂ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero r₁
  have hne2 : (Polynomial.X - Polynomial.C r₂ : ℂ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero r₂
  have hne12 : r₁ ≠ r₂ := by
    intro heq
    have hreal : (-3 + Real.sqrt 5) / 2 = (-3 - Real.sqrt 5) / 2 :=
      Complex.ofReal_injective heq
    have hs5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hmult2 :
      Polynomial.rootMultiplicity r₁ ((Polynomial.X - Polynomial.C r₂ : ℂ[X]) ^ 2) = 0 := by
    rw [sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hne2 hne2),
      Polynomial.rootMultiplicity_X_sub_C, ite_eq_right_iff.mpr (fun h ↦ absurd h hne12)]
  rw [hpoly,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hα)
      (pow_ne_zero 2 hne1)) (pow_ne_zero 2 hne2)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hα)
      (pow_ne_zero 2 hne1)),
    Polynomial.rootMultiplicity_C, Polynomial.rootMultiplicity_X_sub_C_pow, hmult2]

private lemma tendsto_cosRootOneCaseTwo :
    Filter.Tendsto cosRootOneCaseTwo Filter.atTop (nhds (-1)) := by
  have hsqrt :
      Filter.Tendsto (fun ℓ : ℕ ↦ Real.sqrt (1 - 6 / ((ℓ : ℝ) ^ 2 + ℓ)))
        Filter.atTop (nhds (Real.sqrt (1 - 0))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub tendsto_six_div_sq_add)
  have hlim :
      Filter.Tendsto (fun ℓ : ℕ ↦ -3 / 2 + Real.sqrt (1 - 6 / ((ℓ : ℝ) ^ 2 + ℓ)) / 2)
        Filter.atTop (nhds (-3 / 2 + Real.sqrt (1 - 0) / 2)) :=
    tendsto_const_nhds.add (hsqrt.div_const 2)
  have hval : (-3 / 2 : ℝ) + Real.sqrt (1 - 0) / 2 = -1 := by norm_num
  rw [hval] at hlim
  exact hlim.congr fun ℓ ↦ (cosRootOneCaseTwo_def ℓ).symm

private lemma tendsto_cosRootTwoCaseTwo :
    Filter.Tendsto cosRootTwoCaseTwo Filter.atTop (nhds (-2)) := by
  have hsqrt :
      Filter.Tendsto (fun ℓ : ℕ ↦ Real.sqrt (1 - 6 / ((ℓ : ℝ) ^ 2 + ℓ)))
        Filter.atTop (nhds (Real.sqrt (1 - 0))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub tendsto_six_div_sq_add)
  have hlim :
      Filter.Tendsto (fun ℓ : ℕ ↦ -3 / 2 - Real.sqrt (1 - 6 / ((ℓ : ℝ) ^ 2 + ℓ)) / 2)
        Filter.atTop (nhds (-3 / 2 - Real.sqrt (1 - 0) / 2)) :=
    tendsto_const_nhds.sub (hsqrt.div_const 2)
  have hval : (-3 / 2 : ℝ) - Real.sqrt (1 - 0) / 2 = -2 := by norm_num
  rw [hval] at hlim
  exact hlim.congr fun ℓ ↦ (cosRootTwoCaseTwo_def ℓ).symm

/-- Asymptotic convergence $\lim_{\ell \to \infty} s_A(\ell) = -1$ (approaching the unit circle)
of the first interior root of $Q_{2\ell+1,2\ell-1}$. -/
theorem tendsto_rootCaseTwoA :
    Filter.Tendsto rootCaseTwoA Filter.atTop (nhds (-1)) := by
  have hlim :
      Filter.Tendsto (fun ℓ : ℕ ↦ cosRootOneCaseTwo ℓ + Real.sqrt ((cosRootOneCaseTwo ℓ) ^ 2 - 1))
        Filter.atTop (nhds ((-1 : ℝ) + Real.sqrt ((-1 : ℝ) ^ 2 - 1))) :=
    tendsto_cosRootOneCaseTwo.add
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        ((tendsto_cosRootOneCaseTwo.pow 2).sub tendsto_const_nhds))
  have hval : (-1 : ℝ) + Real.sqrt ((-1 : ℝ) ^ 2 - 1) = -1 := by norm_num
  rw [hval] at hlim
  exact hlim.congr fun ℓ ↦ (rootCaseTwoA_def ℓ).symm

/-- Asymptotic convergence $\lim_{\ell \to \infty} s_B(\ell) = -2 + \sqrt{3}$ (remaining inside
$\mathbb{D}^*$) of the second interior root of $Q_{2\ell+1,2\ell-1}$. -/
theorem tendsto_rootCaseTwoB :
    Filter.Tendsto rootCaseTwoB Filter.atTop (nhds (-2 + Real.sqrt 3)) := by
  have hlim :
      Filter.Tendsto (fun ℓ : ℕ ↦ cosRootTwoCaseTwo ℓ + Real.sqrt ((cosRootTwoCaseTwo ℓ) ^ 2 - 1))
        Filter.atTop (nhds ((-2 : ℝ) + Real.sqrt ((-2 : ℝ) ^ 2 - 1))) :=
    tendsto_cosRootTwoCaseTwo.add
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        ((tendsto_cosRootTwoCaseTwo.pow 2).sub tendsto_const_nhds))
  have hval : (-2 : ℝ) ^ 2 - 1 = 3 := by norm_num
  rw [hval] at hlim
  exact hlim.congr fun ℓ ↦ (rootCaseTwoB_def ℓ).symm

end CaseTwoLimits

end Papers.arxiv_2505_20489
