module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong-Hua Wang, Michael X. X. Zhong,
   "Congruences for sums of Delannoy numbers and polynomials", arXiv:2505.05728,
   https://arxiv.org/abs/2505.05728. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_05728/README.md.
-/

public import PaperLib.NumberTheory.Supercongruence.PadicCongruence
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2505_05728.DelannoySchroder
public import Papers.arxiv_2505_05728.PowerPartible

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Congruences for Sums of Delannoy Polynomials

Formalization of the Delannoy shift operator, power-partibility of central Delannoy polynomial
sequences, Abel–Zeilberger divisibility, adjoint binomial expansions, and modular congruences for
sums of central Delannoy polynomials weighted by even powers of `(2 * k + 1)` from Rong-Hua Wang
and Michael X. X. Zhong, *"Congruences for sums of Delannoy numbers and polynomials"*
(`arXiv:2505.05728`), proved under standard Lean axioms.

## Main declarations

- **Delannoy shift operator**: `delannoyShiftOp`, `delannoyShiftOp_def`,
  `delannoyShiftOp_coeff_zero`, `delannoyShiftOp_coeff_one`, `delannoyShiftOp_coeff_two`,
  `delannoyShiftOp_coeff_of_gt`, `delannoyShiftOp_isAnnihilator`, `delannoyShiftOp_adjoint_eval`,
  `delannoyShiftOp_isPowerPartible_one`, `delannoyShiftOp_isPowerPartible_neg_one`.
- **Abel–Zeilberger summation and divisibility**: `sum_delannoyAdjoint_mul`,
  `dvd_sum_delannoyAdjoint_mul`.
- **Adjoint binomial structure**: `eCoeff`, `eCoeff_def`, `even_eCoeff_two_mul`,
  `delannoyAdjoint_two_mul_add_three_pow`.
- **Rational reduction coefficients**: `cNumPoly`, `cNumPoly_def`, `cTildeNumPoly`,
  `cTildeNumPoly_def`, `cRat`, `cRat_def`, `cRat_zero`, `cRat_succ`, `cRat_one`, `cRat_two`,
  `cTildeRat`, `cTildeRat_def`, `cTildeRat_zero`, `cTildeRat_succ`, `cTildeRat_one`,
  `cTildeRat_two`, `isModIntegral_cRat`, `isModIntegral_cTildeRat`.
- **Modular congruences for sums of Delannoy polynomials**:
  `sum_odd_sq_pow_mul_delannoyPoly_modEq`,
  `sum_neg_one_pow_odd_sq_pow_mul_delannoyPoly_modEq`,
  `sum_odd_sq_pow_mul_delannoyPoly_prime_modEq`,
  `sum_neg_one_pow_odd_sq_pow_mul_delannoyPoly_prime_modEq`, and the explicit `v = 1` and `v = 2`
  corollaries.

## Source correspondence

- `Dn-20250509.tex`:
  - Section 2.2: `delannoyShiftOp`, `sum_delannoyAdjoint_mul`, `dvd_sum_delannoyAdjoint_mul`,
    `eCoeff`, `delannoyAdjoint_two_mul_add_three_pow`, `cRat`, `cTildeRat`.
  - Section 1 & Section 2.2: `sum_odd_sq_pow_mul_delannoyPoly_modEq`,
    `sum_neg_one_pow_odd_sq_pow_mul_delannoyPoly_modEq`,
    `sum_odd_sq_pow_mul_delannoyPoly_prime_modEq`,
    `sum_neg_one_pow_odd_sq_pow_mul_delannoyPoly_prime_modEq`, and explicit `v = 1, 2`
    specializations.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2505_05728

/-! ### The Delannoy Shift Operator and Power-Partibility -/

/-- Second-order polynomial shift operator
`L = (k + 2) * σ^2 - ε * (2 * k + 3) * (2 * z + 1) * σ + (k + 1)`
annihilating `k ↦ ε ^ k * D_k(z)` when `ε ^ 2 = 1`. -/
noncomputable def delannoyShiftOp (K : Type*) [CommRing K] (ε z : K) : ShiftOperator K where
  coeffs :=
    Finsupp.single 0 (Polynomial.X + 1) +
    Finsupp.single 1 (-Polynomial.C (ε * (2 * z + 1)) * (2 * Polynomial.X + 3)) +
    Finsupp.single 2 (Polynomial.X + 2)

/-- Definitional unfolding lemma for `delannoyShiftOp`. -/
theorem delannoyShiftOp_def (K : Type*) [CommRing K] (ε z : K) :
    delannoyShiftOp K ε z =
      ⟨Finsupp.single 0 (Polynomial.X + 1) +
        Finsupp.single 1 (-Polynomial.C (ε * (2 * z + 1)) * (2 * Polynomial.X + 3)) +
        Finsupp.single 2 (Polynomial.X + 2)⟩ := rfl

/-- Constant-shift coefficient `a_0(k) = k + 1` of `delannoyShiftOp`. -/
@[simp, grind =]
theorem delannoyShiftOp_coeff_zero {K : Type*} [CommRing K] (ε z : K) :
    (delannoyShiftOp K ε z).coeffs 0 = Polynomial.X + 1 := by simp [delannoyShiftOp_def]

/-- First-shift coefficient `a_1(k) = -ε * (2 * z + 1) * (2 * k + 3)` of `delannoyShiftOp`. -/
@[simp, grind =]
theorem delannoyShiftOp_coeff_one {K : Type*} [CommRing K] (ε z : K) :
    (delannoyShiftOp K ε z).coeffs 1 =
      -Polynomial.C (ε * (2 * z + 1)) * (2 * Polynomial.X + 3) := by simp [delannoyShiftOp_def]

/-- Second-shift coefficient `a_2(k) = k + 2` of `delannoyShiftOp`. -/
@[simp, grind =]
theorem delannoyShiftOp_coeff_two {K : Type*} [CommRing K] (ε z : K) :
    (delannoyShiftOp K ε z).coeffs 2 = Polynomial.X + 2 := by simp [delannoyShiftOp_def]

/-- Higher-shift coefficients `a_i(k)` of `delannoyShiftOp` vanish for `2 < i`. -/
@[simp]
theorem delannoyShiftOp_coeff_of_gt {K : Type*} [CommRing K] (ε z : K) {i : ℕ} (hi : 2 < i) :
    (delannoyShiftOp K ε z).coeffs i = 0 := by
  rw [delannoyShiftOp_def, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.single_eq_of_ne (by omega : i ≠ 0), Finsupp.single_eq_of_ne (by omega : i ≠ 1),
    Finsupp.single_eq_of_ne (by omega : i ≠ 2), add_zero, add_zero]

private lemma delannoyShiftOp_support {K : Type*} [CommRing K] (ε z : K) :
    ∀ i ∈ (delannoyShiftOp K ε z).coeffs.support, i ≤ 2 := by
  intro i hi; by_contra hlt; push Not at hlt
  exact (Finsupp.mem_support_iff.mp hi) (delannoyShiftOp_coeff_of_gt ε z hlt)

/-- When `ε ^ 2 = 1`, `delannoyShiftOp K ε z` annihilates the sequence
`k ↦ ε ^ k * (centralDelannoyPoly K k).eval z`. -/
theorem delannoyShiftOp_isAnnihilator {K : Type*} [CommRing K] (ε z : K) (hε : ε ^ 2 = 1) :
    (delannoyShiftOp K ε z).IsAnnihilator
      (fun k ↦ ε ^ k * (centralDelannoyPoly K k).eval z) := by
  rw [ShiftOperator.isAnnihilator_iff]; intro k; rw [(delannoyShiftOp K ε z).applySeq_apply]
  have hSub :
      (∑ i ∈ (delannoyShiftOp K ε z).coeffs.support,
        ((delannoyShiftOp K ε z).coeffs i).eval (k : K) *
          (ε ^ (k + i) * (centralDelannoyPoly K (k + i)).eval z)) =
      ∑ i ∈ Finset.range 3, ((delannoyShiftOp K ε z).coeffs i).eval (k : K) *
        (ε ^ (k + i) * (centralDelannoyPoly K (k + i)).eval z) :=
    Finset.sum_subset
      (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (delannoyShiftOp_support ε z i hi)))
      fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, Polynomial.eval_zero, zero_mul]
  rw [hSub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [delannoyShiftOp_coeff_zero, delannoyShiftOp_coeff_one, delannoyShiftOp_coeff_two,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one, add_zero]
  have hrec := centralDelannoyPoly_eval_recurrence (R := K) k z
  rw [pow_succ ε k, show ε ^ (k + 2) = ε ^ k by rw [pow_add, hε, mul_one]]
  linear_combination ε ^ k * hrec +
    (-(2 * (k : K) + 3) * (2 * z + 1) * ε ^ k * (centralDelannoyPoly K (k + 1)).eval z) * hε

/-- Pointwise evaluation formula for the formal adjoint `(delannoyShiftOp K ε z).adjoint x`. -/
theorem delannoyShiftOp_adjoint_eval {K : Type*} [CommRing K] (ε z : K) (x : K[X]) (k : K) :
    ((delannoyShiftOp K ε z).adjoint x).eval k =
      (k + 1) * x.eval k - ε * (2 * k + 1) * (2 * z + 1) * x.eval (k - 1) +
        k * x.eval (k - 2) := by
  rw [ShiftOperator.adjoint_apply]
  have hSub :
      (∑ i ∈ (delannoyShiftOp K ε z).coeffs.support,
        (((delannoyShiftOp K ε z).coeffs i) * x).comp (Polynomial.X - Polynomial.C (i : K))) =
      ∑ i ∈ Finset.range 3,
        (((delannoyShiftOp K ε z).coeffs i) * x).comp (Polynomial.X - Polynomial.C (i : K)) :=
    Finset.sum_subset
      (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (delannoyShiftOp_support ε z i hi)))
      fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, zero_mul, Polynomial.zero_comp]
  rw [hSub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [delannoyShiftOp_coeff_zero, delannoyShiftOp_coeff_one, delannoyShiftOp_coeff_two,
    Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  ring_nf

private lemma C_mul_X_add_C_eq {K : Type*} [CommRing K] {a₁ b₁ a₂ b₂ : K}
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁ =
      Polynomial.C a₂ * Polynomial.X + Polynomial.C b₂ := by rw [ha, hb]

private lemma linear_add_linear {K : Type*} [CommRing K] (a₁ b₁ a₂ b₂ : K) :
    (Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁) +
      (Polynomial.C a₂ * Polynomial.X + Polynomial.C b₂) =
      Polynomial.C (a₁ + a₂) * Polynomial.X + Polynomial.C (b₁ + b₂) := by
  rw [add_add_add_comm, ← add_mul, ← Polynomial.C_add, ← Polynomial.C_add]

private lemma comp_X_add_C_linear {K : Type*} [CommRing K] (a b c : K) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).comp (Polynomial.X + Polynomial.C c) =
      Polynomial.C a * Polynomial.X + Polynomial.C (a * c + b) := by
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
  rw [mul_add, ← Polynomial.C_mul, add_assoc, ← Polynomial.C_add]

private lemma comp_C_sub_X_linear {K : Type*} [CommRing K] (a b c : K) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).comp (Polynomial.C c - Polynomial.X) =
      Polynomial.C (-a) * Polynomial.X + Polynomial.C (a * c + b) := by
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
  rw [mul_sub, ← Polynomial.C_mul, sub_eq_add_neg, add_right_comm, ← Polynomial.C_add, ← neg_mul,
    ← Polynomial.C_neg, add_comm]

private lemma delannoyShiftOp_coeff_zero_linear {K : Type*} [CommRing K] (ε z : K) :
    (delannoyShiftOp K ε z).coeffs 0 = Polynomial.C 1 * Polynomial.X + Polynomial.C 1 := by
  simp [delannoyShiftOp_coeff_zero]

private lemma delannoyShiftOp_coeff_one_linear {K : Type*} [CommRing K] (ε z : K) :
    (delannoyShiftOp K ε z).coeffs 1 =
      Polynomial.C (-2 * ε * (2 * z + 1)) * Polynomial.X +
        Polynomial.C (-3 * ε * (2 * z + 1)) := by
  have h2 : (2 : K[X]) = Polynomial.C 2 := by rw [Polynomial.C_ofNat]
  have h3 : (3 : K[X]) = Polynomial.C 3 := by rw [Polynomial.C_ofNat]
  rw [delannoyShiftOp_coeff_one, h2, h3, mul_add, neg_mul, neg_mul, ← mul_assoc,
    ← Polynomial.C_mul, ← Polynomial.C_mul, ← neg_mul, ← Polynomial.C_neg, ← Polynomial.C_neg]
  exact C_mul_X_add_C_eq (by ring) (by ring)

private lemma delannoyShiftOp_coeff_two_linear {K : Type*} [CommRing K] (ε z : K) :
    (delannoyShiftOp K ε z).coeffs 2 = Polynomial.C 1 * Polynomial.X + Polynomial.C 2 := by
  simp [delannoyShiftOp_coeff_two, Polynomial.C_ofNat]

private lemma delannoyShiftOp_bPoly_two {K : Type*} [CommRing K] (ε z : K) :
    (delannoyShiftOp K ε z).bPoly 2 2 = Polynomial.X + 1 := by
  rw [ShiftOperator.bPoly_def, Finset.Icc_self, Finset.sum_singleton]; simp

private lemma delannoyShiftOp_bPoly_one {K : Type*} [CommRing K] (ε z : K) :
    (delannoyShiftOp K ε z).bPoly 2 1 =
      Polynomial.C (-2 * ε * (2 * z + 1) + 2) * Polynomial.X +
        Polynomial.C (-ε * (2 * z + 1) + 2) := by
  rw [ShiftOperator.bPoly_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp only [Nat.choose_self, Nat.cast_one, one_smul, Nat.reduceSub, Nat.cast_ofNat,
    Nat.choose_one_right, delannoyShiftOp_coeff_one_linear, delannoyShiftOp_coeff_zero_linear]
  rw [show ((1 : ℤ) - (2 : ℤ) : K) = -1 by norm_num, show ((2 : ℤ) - (2 : ℤ) : K) = 0 by norm_num,
    comp_X_add_C_linear, comp_X_add_C_linear, Polynomial.smul_eq_C_mul,
    mul_add (Polynomial.C (2 : K)), ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul,
    linear_add_linear]
  exact C_mul_X_add_C_eq (by ring) (by ring)

private lemma delannoyShiftOp_bPoly_zero {K : Type*} [CommRing K] (ε z : K) :
    (delannoyShiftOp K ε z).bPoly 2 0 =
      Polynomial.C (-2 * ε * (2 * z + 1) + 2) * Polynomial.X +
        Polynomial.C (-ε * (2 * z + 1) + 1) := by
  rw [ShiftOperator.bPoly_def, show Finset.Icc 0 2 = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero, Nat.cast_zero,
    Nat.cast_ofNat, Nat.reduceSub, Nat.sub_self, delannoyShiftOp_coeff_two_linear,
    delannoyShiftOp_coeff_one_linear, delannoyShiftOp_coeff_zero_linear]
  rw [show ((0 : ℤ) - (2 : ℤ) : K) = -2 by norm_num, show ((1 : ℤ) - (2 : ℤ) : K) = -1 by norm_num,
    show ((2 : ℤ) - (2 : ℤ) : K) = 0 by norm_num, comp_X_add_C_linear, comp_X_add_C_linear,
    comp_X_add_C_linear, linear_add_linear, linear_add_linear]
  exact C_mul_X_add_C_eq (by ring) (by ring)

private lemma delannoyShiftOp_isPowerPartible {K : Type*} [Field K] [CharZero K]
    (ε z : K) (hne : -2 * ε * (2 * z + 1) + 2 ≠ 0) :
    (delannoyShiftOp K ε z).IsPowerPartible 2 (-1 / 2) := by
  set L := delannoyShiftOp K ε z
  have ha2 : L.coeffs 2 ≠ 0 := fun h0 ↦ by
    have hev := congrArg (Polynomial.eval (0 : K)) h0; simp [L] at hev
  have hb0_deg : (L.bPoly 2 0).degree = (1 : ℕ) := by
    rw [delannoyShiftOp_bPoly_zero]
    exact (Polynomial.degree_add_eq_left_of_degree_lt (Polynomial.degree_C_le.trans_lt
      (by rw [Polynomial.degree_C_mul_X hne]; decide))).trans (Polynomial.degree_C_mul_X hne)
  have hb1_deg : (L.bPoly 2 1).degree ≤ (1 : ℕ) := by
    rw [delannoyShiftOp_bPoly_one]; exact (Polynomial.degree_add_le _ _).trans
      (max_le (Polynomial.degree_C_mul_X_le _) (Polynomial.degree_C_le.trans (by decide)))
  have hb2_deg : (L.bPoly 2 2).degree = (1 : ℕ) := by
    rw [delannoyShiftOp_bPoly_two]; exact Polynomial.degree_X_add_C 1
  have hopDeg : L.opDeg 2 = 1 := by
    rw [ShiftOperator.opDeg_def]
    set f : ℕ → WithBot ℤ := fun l ↦ (L.bPoly 2 l).degree.map fun n : ℕ ↦ (n : ℤ) - (l : ℤ)
    have hsup : (Finset.range 3).sup f = ((1 : ℤ) : WithBot ℤ) := by
      refine le_antisymm (Finset.sup_le fun l hl ↦ ?_)
        ((Finset.le_sup (f := f) (Finset.mem_range.mpr (by decide : 0 < 3))).trans_eq'
          (by simp [f, hb0_deg]))
      have hl3 : l < 3 := Finset.mem_range.mp hl
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
      · simp [f, hb0_deg]
      · dsimp only [f]; cases hdeg : (L.bPoly 2 1).degree with
        | bot => simp
        | coe d =>
          have hd1 : d ≤ 1 := WithBot.coe_le_coe.mp (hdeg ▸ hb1_deg)
          simp only [WithBot.map_coe, WithBot.coe_le_coe]; omega
      · simp [f, hb2_deg]
    rw [hsup]; rfl
  have hind : ∀ s : ℕ, (L.indicialPoly 2 (L.opDeg 2)).eval (s : K) ≠ 0 := by
    intro s
    rw [hopDeg, ShiftOperator.indicialPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hc0 : (L.bPoly 2 0).coeff 1 = -2 * ε * (2 * z + 1) + 2 := by
      rw [delannoyShiftOp_bPoly_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_succ, add_zero]
      split_ifs with h
      · exact rfl
      · exact absurd rfl h
    have hc1 : (L.bPoly 2 1).coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (Polynomial.natDegree_le_of_degree_le hb1_deg) (by decide))
    have hc2 : (L.bPoly 2 2).coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (Polynomial.natDegree_le_of_degree_le hb2_deg.le) (by decide))
    simp only [Nat.cast_zero, add_zero, show (0 : ℤ) ≤ 1 by decide, ↓reduceIte, Int.toNat_one,
      descPochhammer_zero, Nat.cast_one, show (1 + 1 : ℤ) = 2 by rfl,
      show (0 : ℤ) ≤ 2 by decide, show (2 : ℤ).toNat = 2 by rfl, Nat.cast_ofNat,
      show (1 + 2 : ℤ) = 3 by rfl, show (0 : ℤ) ≤ 3 by decide, show (3 : ℤ).toNat = 3 by rfl,
      hc0, hc1, hc2, zero_smul, add_zero, Polynomial.eval_smul, Polynomial.eval_one, smul_eq_mul,
      mul_one]
    exact hne
  refine ⟨⟨delannoyShiftOp_support ε z, ha2, hind⟩, by omega, fun i hi ↦ ?_⟩
  rw [hopDeg]; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · dsimp only [L]
    rw [Nat.sub_zero, delannoyShiftOp_coeff_zero_linear, delannoyShiftOp_coeff_two_linear,
      Int.toNat_one, pow_one, comp_X_add_C_linear, comp_C_sub_X_linear, Polynomial.smul_eq_C_mul,
      mul_add (Polynomial.C (-1 : K)), ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
    exact C_mul_X_add_C_eq (by ring) (by ring)
  · dsimp only [L]
    rw [show (2 : ℕ) - 1 = 1 from rfl, delannoyShiftOp_coeff_one_linear, Int.toNat_one, pow_one,
      comp_X_add_C_linear, comp_C_sub_X_linear, Polynomial.smul_eq_C_mul,
      mul_add (Polynomial.C (-1 : K)), ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
    exact C_mul_X_add_C_eq (by ring) (by ring)

/-- For `z ≠ 0`, `delannoyShiftOp K 1 z` is power-partible of order `2` with respect to `-1 / 2`
over any field `K` of characteristic zero. -/
theorem delannoyShiftOp_isPowerPartible_one {K : Type*} [Field K] [CharZero K]
    {z : K} (hz : z ≠ 0) : (delannoyShiftOp K 1 z).IsPowerPartible 2 (-1 / 2) := by
  refine delannoyShiftOp_isPowerPartible 1 z ?_
  rw [show (-2 : K) * 1 * (2 * z + 1) + 2 = -4 * z by ring]; exact mul_ne_zero (by norm_num) hz

/-- For `z ≠ -1`, `delannoyShiftOp K (-1) z` is power-partible of order `2` with respect to
`-1 / 2` over any field `K` of characteristic zero. -/
theorem delannoyShiftOp_isPowerPartible_neg_one {K : Type*} [Field K] [CharZero K]
    {z : K} (hz : z ≠ -1) : (delannoyShiftOp K (-1) z).IsPowerPartible 2 (-1 / 2) := by
  refine delannoyShiftOp_isPowerPartible (-1) z ?_
  have hz1 : z + 1 ≠ 0 := fun h ↦ hz (eq_neg_of_add_eq_zero_left h)
  rw [show (-2 : K) * (-1) * (2 * z + 1) + 2 = 4 * (z + 1) by ring]
  exact mul_ne_zero (by norm_num) hz1

/-! ### Abel–Zeilberger Summation and Divisibility -/

private lemma delannoyShiftOp_az_zero {K : Type*} [CommRing K] (ε z : K) (x : K[X]) (k : ℤ) :
    (delannoyShiftOp K ε z).abelZeilbergerCoeff 2 x 0 k =
      -ε * (2 * (k : K) + 1) * (2 * z + 1) * x.eval ((k - 1 : ℤ) : K) +
        (k : K) * x.eval ((k - 2 : ℤ) : K) := by
  rw [ShiftOperator.abelZeilbergerCoeff_def, Nat.sub_zero,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp only [zero_add, delannoyShiftOp_coeff_one, delannoyShiftOp_coeff_two, Polynomial.eval_mul,
    Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat, Int.cast_sub, Int.cast_one, Int.cast_ofNat]
  ring_nf

private lemma delannoyShiftOp_az_one {K : Type*} [CommRing K] (ε z : K) (x : K[X]) (k : ℤ) :
    (delannoyShiftOp K ε z).abelZeilbergerCoeff 2 x 1 k =
      ((k : K) + 1) * x.eval ((k - 1 : ℤ) : K) := by
  rw [ShiftOperator.abelZeilbergerCoeff_def, show 2 - 1 = 1 by rfl, Finset.Icc_self,
    Finset.sum_singleton]
  simp only [show 1 + 1 = 2 by rfl, delannoyShiftOp_coeff_two, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat, Int.cast_sub, Int.cast_one]
  ring_nf

/-- Abel–Zeilberger telescoping summation identity for `delannoyShiftOp K ε z`: for `1 ≤ n`
and `ε ^ 2 = 1`,
`∑ k < n, (L^* x)(k) * (ε^k D_k(z)) = n * (x(n-1) ε^{n-1} D_{n-1}(z) - x(n-2) ε^n D_n(z))`. -/
theorem sum_delannoyAdjoint_mul {K : Type*} [CommRing K] (ε z : K) (hε : ε ^ 2 = 1)
    (x : K[X]) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n,
      ((delannoyShiftOp K ε z).adjoint x).eval (k : K) *
        (ε ^ k * (centralDelannoyPoly K k).eval z) =
    (n : K) *
      (x.eval ((n - 1 : ℕ) : K) * (ε ^ (n - 1) * (centralDelannoyPoly K (n - 1)).eval z) -
        x.eval ((n - 2 : ℤ) : K) * (ε ^ n * (centralDelannoyPoly K n).eval z)) := by
  set L := delannoyShiftOp K ε z
  set F : ℕ → K := fun k ↦ ε ^ k * (centralDelannoyPoly K k).eval z
  rw [L.sum_adjoint_mul_seq_eq 2 (delannoyShiftOp_support ε z)
    (delannoyShiftOp_isAnnihilator ε z hε) x n, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hInit : L.abelZeilbergerCoeff 2 x 0 0 * F 0 + L.abelZeilbergerCoeff 2 x 1 0 * F 1 = 0 := by
    rw [delannoyShiftOp_az_zero, delannoyShiftOp_az_one,
      show F 0 = 1 by simp [F], show F 1 = ε * (2 * z + 1) by simp [F, centralDelannoyPoly_one]]
    simp only [Int.cast_zero, mul_zero, zero_add, zero_sub, Int.cast_neg, Int.cast_one]; ring
  rw [hInit, zero_sub, delannoyShiftOp_az_zero, delannoyShiftOp_az_one]
  have hAnn := delannoyShiftOp_isAnnihilator ε z hε (n - 1)
  rw [ShiftOperator.applySeq_apply] at hAnn
  have hSub :
      (∑ i ∈ L.coeffs.support, (L.coeffs i).eval ((n - 1 : ℕ) : K) * F (n - 1 + i)) =
      ∑ i ∈ Finset.range 3, (L.coeffs i).eval ((n - 1 : ℕ) : K) * F (n - 1 + i) :=
    Finset.sum_subset
      (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (delannoyShiftOp_support ε z i hi)))
      fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, Polynomial.eval_zero, zero_mul]
  rw [hSub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hAnn
  simp only [L, delannoyShiftOp_coeff_zero, delannoyShiftOp_coeff_one, delannoyShiftOp_coeff_two,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one, add_zero] at hAnn
  have hn1 : ((n - 1 : ℕ) : K) = (n : K) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hn1, show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at hAnn
  simp only [Int.cast_natCast, Int.cast_sub, Int.cast_one, Int.cast_ofNat, add_zero]
  rw [hn1]; linear_combination -x.eval ((n : K) - 1) * hAnn

/-- Divisibility by `n` for sums against the adjoint of `delannoyShiftOp ℤ ε z`. -/
theorem dvd_sum_delannoyAdjoint_mul (ε z : ℤ) (hε : ε ^ 2 = 1) (x : ℤ[X])
    {n : ℕ} (hn : 1 ≤ n) :
    (n : ℤ) ∣ ∑ k ∈ Finset.range n,
      ((delannoyShiftOp ℤ ε z).adjoint x).eval (k : ℤ) *
        (ε ^ k * (centralDelannoyPoly ℤ k).eval z) :=
  ⟨_, sum_delannoyAdjoint_mul ε z hε x hn⟩

/-! ### Adjoint Action on `(2 * X + 3)^s` and `eCoeff` -/

/-- Binomial power-of-two coefficient
`e^{(s)}_j = \binom{s}{2j} 2^{2j - 1} + \binom{s}{2j - 1} 2^{2j - 2}`. -/
def eCoeff (s j : ℕ) : ℕ :=
  s.choose (2 * j) * 2 ^ (2 * j - 1) + s.choose (2 * j - 1) * 2 ^ (2 * j - 2)

/-- Definitional unfolding lemma for `eCoeff`. -/
theorem eCoeff_def (s j : ℕ) :
    eCoeff s j = s.choose (2 * j) * 2 ^ (2 * j - 1) + s.choose (2 * j - 1) * 2 ^ (2 * j - 2) :=
  rfl

private lemma even_two_pow_of_ne_zero {m : ℕ} (hm : m ≠ 0) : Even (2 ^ m) :=
  ⟨2 ^ (m - 1), by rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)]⟩

/-- For `1 ≤ j`, `eCoeff (2 * v) j` is an even natural number. -/
theorem even_eCoeff_two_mul {v j : ℕ} (hj : 1 ≤ j) : Even (eCoeff (2 * v) j) := by
  rw [eCoeff_def]
  refine (even_two_pow_of_ne_zero (by omega)).mul_left _ |>.add ?_
  rcases eq_or_lt_of_le hj with rfl | hj2
  · simp only [Nat.reduceSub, Nat.choose_one_right, pow_zero, mul_one]; exact even_two_mul v
  · exact (even_two_pow_of_ne_zero (by omega)).mul_left _

private lemma two_mul_add_three_adjoint_rat (s : ℕ) :
    ((Polynomial.X + 1 : ℚ[X]) * (2 * Polynomial.X + 3) ^ s +
        Polynomial.X * (2 * Polynomial.X - 1) ^ s) =
      (2 * Polynomial.X + 1) ^ (s + 1) +
        2 * ∑ j ∈ Finset.Icc 1 ((s + 1) / 2),
          Polynomial.C (eCoeff s j : ℚ) * (2 * Polynomial.X + 1) ^ (s + 1 - 2 * j) := by
  set L : ℚ[X] := 2 * Polynomial.X + 1
  have hhalf : Polynomial.C (1 / 2 : ℚ) + Polynomial.C (1 / 2 : ℚ) = 1 := by
    rw [← Polynomial.C_add]; norm_num
  have h2C : Polynomial.C (1 / 2 : ℚ) * 2 = 1 := by
    rw [show (2 : ℚ[X]) = Polynomial.C 2 from rfl, ← Polynomial.C_mul]; norm_num
  have hhalfL : Polynomial.C (1 / 2 : ℚ) * (L + 1) + Polynomial.C (1 / 2 : ℚ) * (L - 1) = L := by
    linear_combination L * hhalf
  have hhalf1 : Polynomial.C (1 / 2 : ℚ) * (L + 1) - Polynomial.C (1 / 2 : ℚ) * (L - 1) = 1 := by
    linear_combination hhalf
  have hx1 : (Polynomial.X + 1 : ℚ[X]) = Polynomial.C (1 / 2) * (L + 1) := by
    calc (Polynomial.X + 1 : ℚ[X]) = (Polynomial.C (1 / 2 : ℚ) * 2) * Polynomial.X +
          (Polynomial.C (1 / 2 : ℚ) + Polynomial.C (1 / 2 : ℚ)) := by rw [h2C, hhalf]; ring
      _ = Polynomial.C (1 / 2) * (L + 1) := by dsimp only [L]; ring
  have hx0 : (Polynomial.X : ℚ[X]) = Polynomial.C (1 / 2) * (L - 1) := by
    calc (Polynomial.X : ℚ[X]) = (Polynomial.C (1 / 2 : ℚ) * 2) * Polynomial.X +
          (Polynomial.C (1 / 2 : ℚ) - Polynomial.C (1 / 2 : ℚ)) := by rw [h2C, sub_self]; ring
      _ = Polynomial.C (1 / 2) * (L - 1) := by dsimp only [L]; ring
  rw [show (2 * Polynomial.X + 3 : ℚ[X]) = 2 + L by dsimp only [L]; ring,
    show (2 * Polynomial.X - 1 : ℚ[X]) = (-2) + L by dsimp only [L]; ring,
    hx1, hx0, add_pow, add_pow, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hComb : ∀ k ∈ Finset.range (s + 1),
      Polynomial.C (1 / 2) * (L + 1) * ((2 : ℚ[X]) ^ k * L ^ (s - k) * (s.choose k : ℚ[X])) +
        Polynomial.C (1 / 2) * (L - 1) * ((-2 : ℚ[X]) ^ k * L ^ (s - k) * (s.choose k : ℚ[X])) =
      (s.choose k : ℚ[X]) * (2 : ℚ[X]) ^ k * L ^ (s - k) *
        (Polynomial.C (1 / 2) * (L + 1) + (-1 : ℚ[X]) ^ k * Polynomial.C (1 / 2) * (L - 1)) := by
    intro k _; rw [show (-2 : ℚ[X]) = (-1 : ℚ[X]) * 2 by ring, mul_pow]; ring
  rw [Finset.sum_congr rfl hComb, Finset.sum_range_succ']
  have hZero :
      (s.choose 0 : ℚ[X]) * (2 : ℚ[X]) ^ 0 * L ^ (s - 0) *
        (Polynomial.C (1 / 2) * (L + 1) + (-1 : ℚ[X]) ^ 0 * Polynomial.C (1 / 2) * (L - 1)) =
      L ^ (s + 1) := by
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul, hhalfL,
      pow_succ]
  rw [hZero, ← Finset.sum_filter_add_sum_filter_not (Finset.range s) (fun m ↦ ¬ Even m)]
  simp_rw [not_not]
  have hEven :
      (∑ m ∈ (Finset.range s).filter (fun m ↦ ¬ Even m),
        (s.choose (m + 1) : ℚ[X]) * (2 : ℚ[X]) ^ (m + 1) * L ^ (s - (m + 1)) *
          (Polynomial.C (1 / 2) * (L + 1) +
            (-1 : ℚ[X]) ^ (m + 1) * Polynomial.C (1 / 2) * (L - 1))) =
      2 * ∑ j ∈ Finset.Icc 1 ((s + 1) / 2),
        Polynomial.C ((s.choose (2 * j) * 2 ^ (2 * j - 1) : ℕ) : ℚ) * L ^ (s + 1 - 2 * j) := by
    have hSub :
        (∑ m ∈ (Finset.range s).filter (fun m ↦ ¬ Even m),
          (s.choose (m + 1) : ℚ[X]) * (2 : ℚ[X]) ^ (m + 1) * L ^ (s - (m + 1)) *
            (Polynomial.C (1 / 2) * (L + 1) +
              (-1 : ℚ[X]) ^ (m + 1) * Polynomial.C (1 / 2) * (L - 1))) =
        2 * ∑ j ∈ Finset.Icc 1 (s / 2),
          Polynomial.C ((s.choose (2 * j) * 2 ^ (2 * j - 1) : ℕ) : ℚ) * L ^ (s + 1 - 2 * j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij' (fun m _ ↦ (m + 2) / 2) (fun j _ ↦ 2 * j - 1)
        (fun m hm ↦ by
          rw [Finset.mem_filter, Finset.mem_range, Nat.not_even_iff_odd] at hm
          obtain ⟨r, rfl⟩ := hm.2; rw [Finset.mem_Icc]; omega)
        (fun j hj ↦ by
          rw [Finset.mem_Icc] at hj; rw [Finset.mem_filter, Finset.mem_range, Nat.not_even_iff_odd]
          exact ⟨by omega, ⟨j - 1, by omega⟩⟩)
        (fun m hm ↦ by
          rw [Finset.mem_filter, Nat.not_even_iff_odd] at hm; obtain ⟨r, rfl⟩ := hm.2; omega)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega) (fun m hm ↦ ?_)
      rw [Finset.mem_filter, Finset.mem_range, Nat.not_even_iff_odd] at hm; obtain ⟨r, rfl⟩ := hm.2
      rw [show (2 * r + 1 + 2) / 2 = r + 1 by omega, show 2 * r + 1 + 1 = 2 * (r + 1) by omega,
        show (-1 : ℚ[X]) ^ (2 * (r + 1)) = 1 by rw [pow_mul, neg_one_sq, one_pow], one_mul, hhalfL,
        show (2 : ℚ[X]) ^ (2 * (r + 1)) = 2 * (2 : ℚ[X]) ^ (2 * (r + 1) - 1) by
          rw [← pow_succ', show (2 * (r + 1) - 1) + 1 = 2 * (r + 1) by omega]]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, map_mul, map_pow, map_natCast,
        map_ofNat]
      calc (s.choose (2 * (r + 1)) : ℚ[X]) * (2 * (2 : ℚ[X]) ^ (2 * (r + 1) - 1)) *
            L ^ (s - 2 * (r + 1)) * L
          = 2 * ((s.choose (2 * (r + 1)) : ℚ[X]) * (2 : ℚ[X]) ^ (2 * (r + 1) - 1) *
              (L ^ (s - 2 * (r + 1)) * L)) := by ring
        _ = 2 * ((s.choose (2 * (r + 1)) : ℚ[X]) * (2 : ℚ[X]) ^ (2 * (r + 1) - 1) *
              L ^ (s + 1 - 2 * (r + 1))) := by
            rw [← pow_succ, show s - 2 * (r + 1) + 1 = s + 1 - 2 * (r + 1) by omega]
    rw [hSub]; congr 1
    refine Finset.sum_subset (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      fun j hj1 hj2 ↦ by
        rw [Finset.mem_Icc] at hj1 hj2; simp [Nat.choose_eq_zero_of_lt (by omega : s < 2 * j)]
  have hOdd :
      (∑ m ∈ (Finset.range s).filter Even,
        (s.choose (m + 1) : ℚ[X]) * (2 : ℚ[X]) ^ (m + 1) * L ^ (s - (m + 1)) *
          (Polynomial.C (1 / 2) * (L + 1) +
            (-1 : ℚ[X]) ^ (m + 1) * Polynomial.C (1 / 2) * (L - 1))) =
      2 * ∑ j ∈ Finset.Icc 1 ((s + 1) / 2),
        Polynomial.C ((s.choose (2 * j - 1) * 2 ^ (2 * j - 2) : ℕ) : ℚ) *
          L ^ (s + 1 - 2 * j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun m _ ↦ m / 2 + 1) (fun j _ ↦ 2 * j - 2)
      (fun m hm ↦ by
        rw [Finset.mem_filter, Finset.mem_range] at hm
        obtain ⟨r, rfl⟩ := hm.2; rw [Finset.mem_Icc]; omega)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by rw [show 2 * j - 2 = 2 * (j - 1) by omega]; exact even_two_mul (j - 1)⟩)
      (fun m hm ↦ by obtain ⟨r, rfl⟩ := (Finset.mem_filter.mp hm).2; omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega) (fun m hm ↦ ?_)
    obtain ⟨r, rfl⟩ := (Finset.mem_filter.mp hm).2
    rw [show (r + r) / 2 + 1 = r + 1 by omega, show r + r + 1 = 2 * (r + 1) - 1 by omega,
      show (-1 : ℚ[X]) ^ (2 * (r + 1) - 1) = -1 by
        rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow,
          one_mul],
      show Polynomial.C (1 / 2 : ℚ) * (L + 1) +
        (-1 : ℚ[X]) * Polynomial.C (1 / 2 : ℚ) * (L - 1) =
        Polynomial.C (1 / 2 : ℚ) * (L + 1) - Polynomial.C (1 / 2 : ℚ) * (L - 1) by ring,
      hhalf1, mul_one,
      show (2 : ℚ[X]) ^ (2 * (r + 1) - 1) = 2 * (2 : ℚ[X]) ^ (2 * (r + 1) - 2) by
        rw [← pow_succ', show (2 * (r + 1) - 2) + 1 = 2 * (r + 1) - 1 by omega],
      show s - (2 * (r + 1) - 1) = s + 1 - 2 * (r + 1) by omega]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, map_mul, map_pow, map_natCast,
      map_ofNat]; ring
  rw [hEven, hOdd, add_comm _ (L ^ (s + 1)), ← mul_add, ← Finset.sum_add_distrib]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [eCoeff_def]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, map_add, map_mul, map_pow,
    map_natCast, map_ofNat]; ring

/-- Explicit expansion of `(delannoyShiftOp K ε z).adjoint ((2 * X + 3) ^ s)` in powers of
`2 * X + 1`. -/
theorem delannoyAdjoint_two_mul_add_three_pow {K : Type*} [CommRing K] (ε z : K) (s : ℕ) :
    (delannoyShiftOp K ε z).adjoint ((2 * Polynomial.X + 3) ^ s) =
      Polynomial.C (-2 * ε * z - ε + 1) * (2 * Polynomial.X + 1) ^ (s + 1) +
        2 * ∑ j ∈ Finset.Icc 1 ((s + 1) / 2),
          Polynomial.C (eCoeff s j : K) * (2 * Polynomial.X + 1) ^ (s + 1 - 2 * j) := by
  have hInt :
      ((Polynomial.X + 1 : ℤ[X]) * (2 * Polynomial.X + 3) ^ s +
          Polynomial.X * (2 * Polynomial.X - 1) ^ s) =
        (2 * Polynomial.X + 1) ^ (s + 1) +
          2 * ∑ j ∈ Finset.Icc 1 ((s + 1) / 2),
            Polynomial.C (eCoeff s j : ℤ) * (2 * Polynomial.X + 1) ^ (s + 1 - 2 * j) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simpa [Polynomial.map_sum] using two_mul_add_three_adjoint_rat s
  have hK := congrArg (Polynomial.map (Int.castRingHom K)) hInt
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_sum, Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat,
    Polynomial.map_one, Int.coe_castRingHom, Int.cast_natCast] at hK
  rw [ShiftOperator.adjoint_apply]
  have hSub :
      (∑ i ∈ (delannoyShiftOp K ε z).coeffs.support,
        (((delannoyShiftOp K ε z).coeffs i) * (2 * Polynomial.X + 3) ^ s).comp
          (Polynomial.X - Polynomial.C (i : K))) =
      ∑ i ∈ Finset.range 3,
        (((delannoyShiftOp K ε z).coeffs i) * (2 * Polynomial.X + 3) ^ s).comp
          (Polynomial.X - Polynomial.C (i : K)) :=
    Finset.sum_subset
      (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (delannoyShiftOp_support ε z i hi)))
      fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, zero_mul, Polynomial.zero_comp]
  rw [hSub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [delannoyShiftOp_coeff_zero, delannoyShiftOp_coeff_one, delannoyShiftOp_coeff_two,
    Nat.cast_zero, Polynomial.C_0, sub_zero, Nat.cast_one, Nat.cast_ofNat, Polynomial.comp_X]
  have h2C : (2 : K[X]) = Polynomial.C 2 := by rw [Polynomial.C_ofNat]
  have h3C : (3 : K[X]) = Polynomial.C 3 := by rw [Polynomial.C_ofNat]
  have h1 : ((-Polynomial.C (ε * (2 * z + 1)) * (2 * Polynomial.X + 3)) *
      (2 * Polynomial.X + 3) ^ s).comp (Polynomial.X - Polynomial.C 1) =
      -Polynomial.C (ε * (2 * z + 1)) * (2 * Polynomial.X + 1) ^ (s + 1) := by
    rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.neg_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp,
      h2C, h3C, Polynomial.C_comp, Polynomial.C_comp]
    have hX1 : Polynomial.C (2 : K) * (Polynomial.X - Polynomial.C 1) + Polynomial.C 3 =
        2 * Polynomial.X + 1 := by
      rw [mul_sub, ← Polynomial.C_mul, sub_eq_add_neg, add_assoc, ← Polynomial.C_neg,
        ← Polynomial.C_add, h2C, ← Polynomial.C_1]; congr 2; ring
    rw [hX1, pow_succ', h2C]; ring
  have h2 : ((Polynomial.X + 2) * (2 * Polynomial.X + 3) ^ s).comp
      (Polynomial.X - Polynomial.C (2 : K)) = Polynomial.X * (2 * Polynomial.X - 1) ^ s := by
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.add_comp,
      Polynomial.mul_comp, Polynomial.X_comp, h2C, h3C, Polynomial.C_comp, Polynomial.C_comp]
    have hX2 : (Polynomial.X : K[X]) - Polynomial.C 2 + Polynomial.C 2 = Polynomial.X :=
      sub_add_cancel _ _
    have hX3 : Polynomial.C (2 : K) * (Polynomial.X - Polynomial.C 2) + Polynomial.C 3 =
        2 * Polynomial.X - 1 := by
      rw [mul_sub, ← Polynomial.C_mul, sub_eq_add_neg, add_assoc, ← Polynomial.C_neg,
        ← Polynomial.C_add, h2C, ← Polynomial.C_1, sub_eq_add_neg, ← Polynomial.C_neg]
      congr 2; ring
    rw [hX2, hX3, h2C]
  rw [h1, h2]
  have hLHS :
      (Polynomial.X + 1) * (2 * Polynomial.X + 3) ^ s +
        -Polynomial.C (ε * (2 * z + 1)) * (2 * Polynomial.X + 1) ^ (s + 1) +
        Polynomial.X * (2 * Polynomial.X - 1) ^ s =
      ((Polynomial.X + 1) * (2 * Polynomial.X + 3) ^ s +
        Polynomial.X * (2 * Polynomial.X - 1) ^ s) -
        Polynomial.C (ε * (2 * z + 1)) * (2 * Polynomial.X + 1) ^ (s + 1) := by ring
  rw [hLHS, hK]
  have hC : (2 * Polynomial.X + 1 : K[X]) ^ (s + 1) -
      Polynomial.C (ε * (2 * z + 1)) * (2 * Polynomial.X + 1) ^ (s + 1) =
      Polynomial.C (-2 * ε * z - ε + 1) * (2 * Polynomial.X + 1) ^ (s + 1) := by
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, map_one]; ring
  linear_combination hC

/-! ### Rational Reduction Coefficients `cRat` and `cTildeRat` -/

/-- Numerator polynomial `P_v(X) = X^v * c_v(X) ∈ ℤ[X]` for the non-alternating reduction
coefficients `c_v(z)`. -/
noncomputable def cNumPoly : ℕ → ℤ[X]
  | 0 => 1
  | v + 1 => ∑ j ∈ (Finset.Icc 1 (v + 1)).attach,
      Polynomial.C (eCoeff (2 * v + 1) j.1 : ℤ) * Polynomial.X ^ (j.1 - 1) *
        cNumPoly (v + 1 - j.1)
termination_by v => v
decreasing_by have hj := (Finset.mem_Icc.mp j.2).1; omega

/-- Constant case `cNumPoly 0 = 1`. -/
@[simp] theorem cNumPoly_zero : cNumPoly 0 = 1 := by rw [cNumPoly]

/-- Recurrence relation for `cNumPoly (v + 1)`. -/
theorem cNumPoly_succ (v : ℕ) :
    cNumPoly (v + 1) = ∑ j ∈ Finset.Icc 1 (v + 1),
      Polynomial.C (eCoeff (2 * v + 1) j : ℤ) * Polynomial.X ^ (j - 1) * cNumPoly (v + 1 - j) := by
  rw [cNumPoly]
  exact Finset.sum_attach (Finset.Icc 1 (v + 1)) fun j ↦
    Polynomial.C (eCoeff (2 * v + 1) j : ℤ) * Polynomial.X ^ (j - 1) * cNumPoly (v + 1 - j)

/-- Definitional unfolding lemma for `cNumPoly`. -/
theorem cNumPoly_def (v : ℕ) :
    cNumPoly v = match v with
      | 0 => 1
      | n + 1 => ∑ j ∈ Finset.Icc 1 (n + 1),
          Polynomial.C (eCoeff (2 * n + 1) j : ℤ) * Polynomial.X ^ (j - 1) *
            cNumPoly (n + 1 - j) := by
  cases v with | zero => exact cNumPoly_zero | succ n => exact cNumPoly_succ n

/-- Explicit value `cNumPoly 1 = 1`. -/
@[simp] theorem cNumPoly_one : cNumPoly 1 = 1 := by
  rw [cNumPoly_succ 0, Finset.Icc_self, Finset.sum_singleton]; simp [show eCoeff 1 1 = 1 from rfl]

/-- Explicit value `cNumPoly 2 = 4 * X + 9`. -/
@[simp] theorem cNumPoly_two : cNumPoly 2 = 4 * Polynomial.X + 9 := by
  rw [cNumPoly_succ 1, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    cNumPoly_one, cNumPoly_zero]
  simp [show eCoeff 3 1 = 9 from rfl, show eCoeff 3 2 = 4 from rfl]; ring

/-- Numerator polynomial `\tilde{P}_v(X) = (X + 1)^v * \tilde{c}_v(X) ∈ ℤ[X]` for the
alternating reduction coefficients `\tilde{c}_v(z)`. -/
noncomputable def cTildeNumPoly : ℕ → ℤ[X]
  | 0 => 1
  | v + 1 => -∑ j ∈ (Finset.Icc 1 (v + 1)).attach,
      Polynomial.C (eCoeff (2 * v + 1) j.1 : ℤ) * (Polynomial.X + 1) ^ (j.1 - 1) *
        cTildeNumPoly (v + 1 - j.1)
termination_by v => v
decreasing_by have hj := (Finset.mem_Icc.mp j.2).1; omega

/-- Constant case `cTildeNumPoly 0 = 1`. -/
@[simp] theorem cTildeNumPoly_zero : cTildeNumPoly 0 = 1 := by rw [cTildeNumPoly]

/-- Recurrence relation for `cTildeNumPoly (v + 1)`. -/
theorem cTildeNumPoly_succ (v : ℕ) :
    cTildeNumPoly (v + 1) = -∑ j ∈ Finset.Icc 1 (v + 1),
      Polynomial.C (eCoeff (2 * v + 1) j : ℤ) * (Polynomial.X + 1) ^ (j - 1) *
        cTildeNumPoly (v + 1 - j) := by
  rw [cTildeNumPoly]
  exact congrArg Neg.neg (Finset.sum_attach (Finset.Icc 1 (v + 1)) fun j ↦
    Polynomial.C (eCoeff (2 * v + 1) j : ℤ) * (Polynomial.X + 1) ^ (j - 1) *
      cTildeNumPoly (v + 1 - j))

/-- Definitional unfolding lemma for `cTildeNumPoly`. -/
theorem cTildeNumPoly_def (v : ℕ) :
    cTildeNumPoly v = match v with
      | 0 => 1
      | n + 1 => -∑ j ∈ Finset.Icc 1 (n + 1),
          Polynomial.C (eCoeff (2 * n + 1) j : ℤ) * (Polynomial.X + 1) ^ (j - 1) *
            cTildeNumPoly (n + 1 - j) := by
  cases v with | zero => exact cTildeNumPoly_zero | succ n => exact cTildeNumPoly_succ n

/-- Explicit value `cTildeNumPoly 1 = -1`. -/
@[simp] theorem cTildeNumPoly_one : cTildeNumPoly 1 = -1 := by
  rw [cTildeNumPoly_succ 0, Finset.Icc_self, Finset.sum_singleton]
  simp [show eCoeff 1 1 = 1 from rfl]

/-- Explicit value `cTildeNumPoly 2 = -(4 * X - 5)`. -/
@[simp] theorem cTildeNumPoly_two : cTildeNumPoly 2 = -(4 * Polynomial.X - 5) := by
  rw [cTildeNumPoly_succ 1, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    cTildeNumPoly_one, cTildeNumPoly_zero]
  simp [show eCoeff 3 1 = 9 from rfl, show eCoeff 3 2 = 4 from rfl]; ring

/-- Rational reduction coefficient `c_v(z) = P_v(z) / z^v ∈ ℚ` for non-alternating
Delannoy polynomial sums. -/
noncomputable def cRat (v : ℕ) (z : ℚ) : ℚ :=
  (cNumPoly v).eval₂ (Int.castRingHom ℚ) z / z ^ v

/-- Definitional unfolding lemma for `cRat`. -/
theorem cRat_def (v : ℕ) (z : ℚ) :
    cRat v z = (cNumPoly v).eval₂ (Int.castRingHom ℚ) z / z ^ v := rfl

/-- Base case `cRat 0 z = 1`. -/
@[simp] theorem cRat_zero (z : ℚ) : cRat 0 z = 1 := by simp [cRat_def]

/-- Recurrence relation
`cRat (v + 1) z = (1 / z) * ∑ j ∈ Icc 1 (v + 1), e^{(2v+1)}_j c_{v+1-j}(z)`. -/
theorem cRat_succ (v : ℕ) (z : ℚ) :
    cRat (v + 1) z =
      (1 / z) * ∑ j ∈ Finset.Icc 1 (v + 1),
        (eCoeff (2 * v + 1) j : ℚ) * cRat (v + 1 - j) z := by
  rw [cRat_def, cNumPoly_succ]; rcases eq_or_ne z 0 with rfl | hz
  · simp
  · simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, cRat_def]
    rw [Finset.sum_div, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjIcc := Finset.mem_Icc.mp hj
    have hpow : z ^ (v + 1) = z * z ^ (j - 1) * z ^ (v + 1 - j) := by
      rw [← pow_succ', ← pow_add, show (j - 1) + 1 + (v + 1 - j) = v + 1 by omega]
    rw [hpow, eq_intCast, Int.cast_natCast]; field_simp [hz]

/-- Explicit value `cRat 1 z = 1 / z`. -/
@[simp] theorem cRat_one (z : ℚ) : cRat 1 z = 1 / z := by simp [cRat_def]

/-- Explicit value `cRat 2 z = (4 * z + 9) / z ^ 2`. -/
@[simp] theorem cRat_two (z : ℚ) : cRat 2 z = (4 * z + 9) / z ^ 2 := by simp [cRat_def]

/-- Rational reduction coefficient `\tilde{c}_v(z) = \tilde{P}_v(z) / (z + 1)^v ∈ ℚ` for
alternating Delannoy polynomial sums. -/
noncomputable def cTildeRat (v : ℕ) (z : ℚ) : ℚ :=
  (cTildeNumPoly v).eval₂ (Int.castRingHom ℚ) z / (z + 1) ^ v

/-- Definitional unfolding lemma for `cTildeRat`. -/
theorem cTildeRat_def (v : ℕ) (z : ℚ) :
    cTildeRat v z = (cTildeNumPoly v).eval₂ (Int.castRingHom ℚ) z / (z + 1) ^ v := rfl

/-- Base case `cTildeRat 0 z = 1`. -/
@[simp] theorem cTildeRat_zero (z : ℚ) : cTildeRat 0 z = 1 := by simp [cTildeRat_def]

/-- Recurrence relation
`cTildeRat (v + 1) z = -(1 / (z + 1)) * ∑ j ∈ Icc 1 (v + 1), e^{(2v+1)}_j \tilde{c}_{v+1-j}(z)`. -/
theorem cTildeRat_succ (v : ℕ) (z : ℚ) :
    cTildeRat (v + 1) z =
      -(1 / (z + 1)) * ∑ j ∈ Finset.Icc 1 (v + 1),
        (eCoeff (2 * v + 1) j : ℚ) * cTildeRat (v + 1 - j) z := by
  rw [cTildeRat_def, cTildeNumPoly_succ]; rcases eq_or_ne (z + 1) 0 with hz | hz
  · rw [hz]; simp
  · simp only [Polynomial.eval₂_neg, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X,
      Polynomial.eval₂_one, cTildeRat_def]
    rw [neg_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjIcc := Finset.mem_Icc.mp hj
    have hpow : (z + 1) ^ (v + 1) = (z + 1) * (z + 1) ^ (j - 1) * (z + 1) ^ (v + 1 - j) := by
      rw [← pow_succ', ← pow_add, show (j - 1) + 1 + (v + 1 - j) = v + 1 by omega]
    rw [hpow, eq_intCast, Int.cast_natCast]; field_simp [hz]

/-- Explicit value `cTildeRat 1 z = -1 / (z + 1)`. -/
@[simp] theorem cTildeRat_one (z : ℚ) : cTildeRat 1 z = -1 / (z + 1) := by
  simp [cTildeRat_def, neg_div]

/-- Explicit value `cTildeRat 2 z = -(4 * z - 5) / (z + 1) ^ 2`. -/
@[simp] theorem cTildeRat_two (z : ℚ) : cTildeRat 2 z = -(4 * z - 5) / (z + 1) ^ 2 := by
  simp [cTildeRat_def]

private lemma eval₂_intCast_rat (p : ℤ[X]) (z : ℤ) :
    p.eval₂ (Int.castRingHom ℚ) (z : ℚ) = ((p.eval z : ℤ) : ℚ) := by
  have h := (Polynomial.hom_eval₂ p (RingHom.id ℤ) (Int.castRingHom ℚ) z).symm
  simp only [Polynomial.eval₂_id, eq_intCast] at h; exact h

private lemma isModIntegral_intCast_div_intCast_pow {M : ℕ} (a b : ℤ) (k : ℕ)
    (hb0 : b ≠ 0) (hcop : Nat.Coprime M b.natAbs) :
    Rat.IsModIntegral M ((a : ℚ) / (b : ℚ) ^ k) := by
  have hsignInt : Int.sign b ^ 2 = 1 := by
    rcases Int.sign_trichotomy b with h | h | h
    · rw [h]; norm_num
    · exact (hb0 (Int.sign_eq_zero_iff_zero.mp h)).elim
    · rw [h]; norm_num
  have hsignQ : (Int.sign b : ℚ) ^ 2 = 1 := by
    simpa using congrArg (Int.cast : ℤ → ℚ) hsignInt
  have hbQ : (b : ℚ) = (Int.sign b : ℚ) * (b.natAbs : ℚ) := by
    simpa using congrArg (Int.cast : ℤ → ℚ) (Int.sign_mul_natAbs b).symm
  have hsignInv : ((Int.sign b : ℚ) ^ k)⁻¹ = (Int.sign b : ℚ) ^ k :=
    inv_eq_of_mul_eq_one_left (by rw [← mul_pow, ← sq, hsignQ, one_pow])
  have hEq : (a : ℚ) / (b : ℚ) ^ k =
      ((a * (Int.sign b) ^ k : ℤ) : ℚ) / ((b.natAbs ^ k : ℕ) : ℚ) := by
    rw [hbQ, mul_pow, div_eq_mul_inv, mul_inv, hsignInv, Nat.cast_pow, Int.cast_mul, Int.cast_pow]
    ring
  exact (Rat.isModIntegral_and_dvd_num_of_eq_div
    (pow_ne_zero k (Int.natAbs_ne_zero.mpr hb0)) (hcop.symm.pow_left k) hEq).1

/-- For an integer `z ≠ 0` coprime to `M`, `cRat v z` is `M`-integral. -/
theorem isModIntegral_cRat {M : ℕ} (v : ℕ) {z : ℤ} (hz0 : z ≠ 0)
    (hcop : Nat.Coprime M z.natAbs) : Rat.IsModIntegral M (cRat v z) := by
  rw [cRat_def, eval₂_intCast_rat]
  exact isModIntegral_intCast_div_intCast_pow ((cNumPoly v).eval z) z v hz0 hcop

/-- For an integer `z ≠ -1` with `z + 1` coprime to `M`, `cTildeRat v z` is `M`-integral. -/
theorem isModIntegral_cTildeRat {M : ℕ} (v : ℕ) {z : ℤ} (hz1 : z ≠ -1)
    (hcop : Nat.Coprime M (z + 1).natAbs) : Rat.IsModIntegral M (cTildeRat v z) := by
  have hz1' : z + 1 ≠ 0 := fun h ↦ hz1 (eq_neg_of_add_eq_zero_left h)
  rw [cTildeRat_def, eval₂_intCast_rat, ← Int.cast_one, ← Int.cast_add]
  exact isModIntegral_intCast_div_intCast_pow ((cTildeNumPoly v).eval z) (z + 1) v hz1' hcop

/-! ### Congruences for Sums of Delannoy Polynomials -/

private lemma sum_eps_odd_sq_pow_mul_delannoyPoly_modEq
    {n : ℕ} (hn : 1 ≤ n) (ε : ℤ) (hε : ε ^ 2 = 1) (v : ℕ) (z : ℤ)
    (hm0 : 2 * ε * z + ε - 1 ≠ 0) (hcop : Nat.Coprime n (2 * ε * z + ε - 1).natAbs)
    (C : ℕ → ℚ) (hC0 : C 0 = 1)
    (hCsucc : ∀ r : ℕ, C (r + 1) = (2 / ((2 * ε * z + ε - 1 : ℤ) : ℚ)) *
      ∑ j ∈ Finset.Icc 1 (r + 1), (eCoeff (2 * r + 1) j : ℚ) * C (r + 1 - j)) :
    Rat.QModEq n
      (∑ k ∈ Finset.range n,
        ((ε ^ k * (2 * (k : ℤ) + 1) ^ (2 * v) *
          (centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ))
      (C v * ∑ k ∈ Finset.range n, ((ε ^ k * (centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ)) := by
  let S : ℕ → ℚ := fun r ↦ ∑ k ∈ Finset.range n,
    ((ε ^ k * (2 * (k : ℤ) + 1) ^ (2 * r) * (centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ)
  have hS0 : S 0 = ∑ k ∈ Finset.range n, ((ε ^ k * (centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ) :=
    Finset.sum_congr rfl fun k _ ↦ by simp
  rw [← hS0]; set m : ℤ := 2 * ε * z + ε - 1
  have hmInt : Rat.IsModIntegral n ((m : ℚ)⁻¹) := by
    have hEq : (m : ℚ)⁻¹ = ((Int.sign m : ℤ) : ℚ) / (m.natAbs : ℚ) := by
      have hmQ : (m : ℚ) = (Int.sign m : ℚ) * (m.natAbs : ℚ) := by
        simpa using congrArg (Int.cast : ℤ → ℚ) (Int.sign_mul_natAbs m).symm
      have hsignSq : (Int.sign m : ℚ) * (Int.sign m : ℚ) = 1 := by
        rcases Int.sign_trichotomy m with h | h | h
        · rw [h]; norm_num
        · exact (hm0 (Int.sign_eq_zero_iff_zero.mp h)).elim
        · rw [h]; norm_num
      rw [hmQ, mul_inv, inv_eq_of_mul_eq_one_left hsignSq, div_eq_mul_inv, mul_comm]
    exact (Rat.isModIntegral_and_dvd_num_of_eq_div
      (Int.natAbs_ne_zero.mpr hm0) hcop.symm hEq).1
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    cases v with
    | zero => rw [hC0, one_mul]
    | succ r =>
      have hStepZ :
          m * (∑ k ∈ Finset.range n,
            ε ^ k * (2 * (k : ℤ) + 1) ^ (2 * (r + 1)) * (centralDelannoyPoly ℤ k).eval z) ≡
          2 * ∑ j ∈ Finset.Icc 1 (r + 1), (eCoeff (2 * r + 1) j : ℤ) *
            (∑ k ∈ Finset.range n,
              ε ^ k * (2 * (k : ℤ) + 1) ^ (2 * (r + 1 - j)) *
                (centralDelannoyPoly ℤ k).eval z) [ZMOD n] := by
        rw [Int.modEq_iff_dvd]
        have hAdj := dvd_sum_delannoyAdjoint_mul ε z hε ((2 * Polynomial.X + 3) ^ (2 * r + 1)) hn
        have hSumEq :
            (∑ k ∈ Finset.range n,
              ((delannoyShiftOp ℤ ε z).adjoint ((2 * Polynomial.X + 3) ^ (2 * r + 1))).eval
                (k : ℤ) * (ε ^ k * (centralDelannoyPoly ℤ k).eval z)) =
            (2 * ∑ j ∈ Finset.Icc 1 (r + 1), (eCoeff (2 * r + 1) j : ℤ) *
              (∑ k ∈ Finset.range n,
                ε ^ k * (2 * (k : ℤ) + 1) ^ (2 * (r + 1 - j)) *
                  (centralDelannoyPoly ℤ k).eval z)) -
            m * (∑ k ∈ Finset.range n,
              ε ^ k * (2 * (k : ℤ) + 1) ^ (2 * (r + 1)) *
                (centralDelannoyPoly ℤ k).eval z) := by
          rw [delannoyAdjoint_two_mul_add_three_pow ε z (2 * r + 1),
            show (2 * r + 1 + 1) / 2 = r + 1 by omega, show 2 * r + 1 + 1 = 2 * (r + 1) by omega]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one,
            Polynomial.eval_finsetSum, Finset.mul_sum]
          rw [Finset.sum_congr rfl fun k _ ↦
            add_mul _ _ (ε ^ k * (centralDelannoyPoly ℤ k).eval z), Finset.sum_add_distrib]
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          have hT1 :
              (∑ k ∈ Finset.range n,
                (-2 * ε * z - ε + 1) * (2 * (k : ℤ) + 1) ^ (2 * (r + 1)) *
                  (ε ^ k * (centralDelannoyPoly ℤ k).eval z)) =
              -(∑ k ∈ Finset.range n,
                m * (ε ^ k * (2 * (k : ℤ) + 1) ^ (2 * (r + 1)) *
                  (centralDelannoyPoly ℤ k).eval z)) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [m]; ring
          have hT2 :
              (∑ j ∈ Finset.Icc 1 (r + 1), ∑ k ∈ Finset.range n,
                2 * ((eCoeff (2 * r + 1) j : ℤ) *
                  (2 * (k : ℤ) + 1) ^ (2 * (r + 1) - 2 * j)) *
                  (ε ^ k * (centralDelannoyPoly ℤ k).eval z)) =
              ∑ j ∈ Finset.Icc 1 (r + 1), ∑ k ∈ Finset.range n,
                2 * ((eCoeff (2 * r + 1) j : ℤ) *
                  (ε ^ k * (2 * (k : ℤ) + 1) ^ (2 * (r + 1 - j)) *
                    (centralDelannoyPoly ℤ k).eval z)) := by
            refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            have hjIcc := Finset.mem_Icc.mp hj
            rw [show 2 * (r + 1) - 2 * j = 2 * (r + 1 - j) by omega]; ring
          rw [hT1, hT2]; ring
        rwa [hSumEq] at hAdj
      have hStepQ : Rat.QModEq n ((m : ℚ) * S (r + 1))
          (2 * ∑ j ∈ Finset.Icc 1 (r + 1), (eCoeff (2 * r + 1) j : ℚ) * S (r + 1 - j)) := by
        simpa [S] using Rat.qModEq_intCast_iff.mpr hStepZ
      have hIH :
          Rat.QModEq n
            (2 * ∑ j ∈ Finset.Icc 1 (r + 1), (eCoeff (2 * r + 1) j : ℚ) * S (r + 1 - j))
            (2 * ∑ j ∈ Finset.Icc 1 (r + 1),
              (eCoeff (2 * r + 1) j : ℚ) * (C (r + 1 - j) * S 0)) :=
        Rat.QModEq.mul_left (Rat.isModIntegral_natCast n 2)
          (Rat.QModEq.sum (Finset.Icc 1 (r + 1)) fun j hj ↦
            Rat.QModEq.mul_left (Rat.isModIntegral_natCast n _)
              (ih (r + 1 - j) (by have := Finset.mem_Icc.mp hj; omega)))
      have hMul := (hStepQ.trans hIH).mul_left hmInt
      have hmQ0 : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm0
      have hL : (m : ℚ)⁻¹ * ((m : ℚ) * S (r + 1)) = S (r + 1) := by
        rw [← mul_assoc, inv_mul_cancel₀ hmQ0, one_mul]
      have hR : (m : ℚ)⁻¹ * (2 * ∑ j ∈ Finset.Icc 1 (r + 1),
          (eCoeff (2 * r + 1) j : ℚ) * (C (r + 1 - j) * S 0)) = C (r + 1) * S 0 := by
        rw [hCsucc r]; simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; ring
      rwa [hL, hR] at hMul

/-- Congruence modulo `n` for non-alternating sums of `(2 * k + 1)^(2 * v) * D_k(z)`. -/
theorem sum_odd_sq_pow_mul_delannoyPoly_modEq
    {n : ℕ} (hn : 1 ≤ n) (v : ℕ) {z : ℤ} (hz0 : z ≠ 0) (hcop : Nat.Coprime n (2 * z).natAbs) :
    Rat.QModEq n
      (∑ k ∈ Finset.range n,
        (((2 * (k : ℤ) + 1) ^ (2 * v) * (centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ))
      (cRat v z * ∑ k ∈ Finset.range n, (((centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ)) := by
  have hm0 : 2 * (1 : ℤ) * z + 1 - 1 ≠ 0 := by
    rw [show 2 * (1 : ℤ) * z + 1 - 1 = 2 * z by ring]; exact mul_ne_zero (by decide) hz0
  have hcop' : Nat.Coprime n (2 * (1 : ℤ) * z + 1 - 1).natAbs := by
    rwa [show 2 * (1 : ℤ) * z + 1 - 1 = 2 * z by ring]
  have hz0Q : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz0
  have hCsucc : ∀ r : ℕ, cRat (r + 1) (z : ℚ) =
      (2 / ((2 * (1 : ℤ) * z + 1 - 1 : ℤ) : ℚ)) *
        ∑ j ∈ Finset.Icc 1 (r + 1), (eCoeff (2 * r + 1) j : ℚ) * cRat (r + 1 - j) (z : ℚ) := by
    intro r; rw [cRat_succ r (z : ℚ),
      show ((2 * (1 : ℤ) * z + 1 - 1 : ℤ) : ℚ) = 2 * (z : ℚ) by push_cast; ring]
    field_simp [hz0Q]
  have h := sum_eps_odd_sq_pow_mul_delannoyPoly_modEq hn 1 (by decide) v z hm0 hcop'
    (fun r ↦ cRat r (z : ℚ)) (cRat_zero (z : ℚ)) hCsucc
  have hL : (∑ k ∈ Finset.range n,
      (((2 * (k : ℤ) + 1) ^ (2 * v) * (centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ)) =
      ∑ k ∈ Finset.range n,
        (((1 : ℤ) ^ k * (2 * (k : ℤ) + 1) ^ (2 * v) *
          (centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, one_mul]
  have hR : (∑ k ∈ Finset.range n, (((centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ)) =
      ∑ k ∈ Finset.range n, (((1 : ℤ) ^ k * (centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, one_mul]
  rw [hL, hR]; exact h

/-- Congruence modulo `n` for alternating sums of `(-1)^k * (2 * k + 1)^(2 * v) * D_k(z)`. -/
theorem sum_neg_one_pow_odd_sq_pow_mul_delannoyPoly_modEq
    {n : ℕ} (hn : 1 ≤ n) (v : ℕ) {z : ℤ} (hz1 : z ≠ -1)
    (hcop : Nat.Coprime n (2 * (z + 1)).natAbs) :
    Rat.QModEq n
      (∑ k ∈ Finset.range n,
        (((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) ^ (2 * v) *
          (centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ))
      (cTildeRat v z * ∑ k ∈ Finset.range n,
        (((-1 : ℤ) ^ k * (centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ)) := by
  have hz1' : z + 1 ≠ 0 := fun h ↦ hz1 (eq_neg_of_add_eq_zero_left h)
  have hz1Q : (z : ℚ) + 1 ≠ 0 := by exact_mod_cast hz1'
  have hm0 : 2 * (-1 : ℤ) * z + (-1) - 1 ≠ 0 := by
    rw [show 2 * (-1 : ℤ) * z + (-1) - 1 = -(2 * (z + 1)) by ring, neg_ne_zero]
    exact mul_ne_zero (by decide) hz1'
  have hcop' : Nat.Coprime n (2 * (-1 : ℤ) * z + (-1) - 1).natAbs := by
    rwa [show 2 * (-1 : ℤ) * z + (-1) - 1 = -(2 * (z + 1)) by ring, Int.natAbs_neg]
  have hCsucc : ∀ r : ℕ, cTildeRat (r + 1) (z : ℚ) =
      (2 / ((2 * (-1 : ℤ) * z + (-1) - 1 : ℤ) : ℚ)) *
        ∑ j ∈ Finset.Icc 1 (r + 1),
          (eCoeff (2 * r + 1) j : ℚ) * cTildeRat (r + 1 - j) (z : ℚ) := by
    intro r; rw [cTildeRat_succ r (z : ℚ),
      show ((2 * (-1 : ℤ) * z + (-1) - 1 : ℤ) : ℚ) = -2 * ((z : ℚ) + 1) by push_cast; ring]
    field_simp [hz1Q]
  exact sum_eps_odd_sq_pow_mul_delannoyPoly_modEq hn (-1) (by decide) v z hm0 hcop'
    (fun r ↦ cTildeRat r (z : ℚ)) (cTildeRat_zero (z : ℚ)) hCsucc

private lemma coprime_two_of_ne_two {p : ℕ} [hpFact : Fact p.Prime] (hp : p ≠ 2) :
    Nat.Coprime p 2 :=
  hpFact.out.coprime_iff_not_dvd.mpr fun hdvd ↦
    hp ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hpFact.out.ne_one)

/-- Congruence modulo an odd prime `p` for non-alternating sums of
`(2 * k + 1)^(2 * v) * D_k(z)`. -/
theorem sum_odd_sq_pow_mul_delannoyPoly_prime_modEq
    {p : ℕ} [hpFact : Fact p.Prime] (hp : p ≠ 2) (v : ℕ) {z : ℤ} (hz0 : z ≠ 0)
    (hcop : Nat.Coprime p z.natAbs) :
    Rat.QModEq p
      (∑ k ∈ Finset.range p,
        (((2 * (k : ℤ) + 1) ^ (2 * v) * (centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ))
      (cRat v z * (legendreSym p (-z) : ℚ)) := by
  have hcop2 : Nat.Coprime p (2 * z).natAbs := by
    rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl]
    exact (coprime_two_of_ne_two hp).mul_right hcop
  have h1 := sum_odd_sq_pow_mul_delannoyPoly_modEq hpFact.out.pos v hz0 hcop2
  have h2 := Rat.qModEq_intCast_iff.mpr (sum_centralDelannoyPoly_modEq_legendreSym hp z)
  rw [Int.cast_sum] at h2; exact h1.trans (h2.mul_left (isModIntegral_cRat v hz0 hcop))

/-- Congruence modulo an odd prime `p` for alternating sums of
`(-1)^k * (2 * k + 1)^(2 * v) * D_k(z)`. -/
theorem sum_neg_one_pow_odd_sq_pow_mul_delannoyPoly_prime_modEq
    {p : ℕ} [hpFact : Fact p.Prime] (hp : p ≠ 2) (v : ℕ) {z : ℤ} (hz1 : z ≠ -1)
    (hcop : Nat.Coprime p (z + 1).natAbs) :
    Rat.QModEq p
      (∑ k ∈ Finset.range p,
        (((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) ^ (2 * v) *
          (centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ))
      (cTildeRat v z * (legendreSym p (z + 1) : ℚ)) := by
  have hcop2 : Nat.Coprime p (2 * (z + 1)).natAbs := by
    rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl]
    exact (coprime_two_of_ne_two hp).mul_right hcop
  have h1 := sum_neg_one_pow_odd_sq_pow_mul_delannoyPoly_modEq hpFact.out.pos v hz1 hcop2
  have h2 := Rat.qModEq_intCast_iff.mpr
    (sum_neg_one_pow_mul_centralDelannoyPoly_modEq_legendreSym hp z)
  rw [Int.cast_sum] at h2; exact h1.trans (h2.mul_left (isModIntegral_cTildeRat v hz1 hcop))

/-- Explicit `v = 1` prime congruence
`∑ k < p, (2 * k + 1)^2 * D_k(z) ≡ (1 / z) * (-z | p) (mod p)`. -/
theorem sum_odd_sq_mul_delannoyPoly_prime_modEq
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {z : ℤ} (hz0 : z ≠ 0) (hcop : Nat.Coprime p z.natAbs) :
    Rat.QModEq p
      (∑ k ∈ Finset.range p,
        (((2 * (k : ℤ) + 1) ^ 2 * (centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ))
      ((1 / (z : ℚ)) * (legendreSym p (-z) : ℚ)) := by
  have h := sum_odd_sq_pow_mul_delannoyPoly_prime_modEq hp 1 hz0 hcop; rwa [cRat_one] at h

/-- Explicit `v = 2` prime congruence
`∑ k < p, (2 * k + 1)^4 * D_k(z) ≡ ((4 * z + 9) / z^2) * (-z | p) (mod p)`. -/
theorem sum_odd_fourth_mul_delannoyPoly_prime_modEq
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {z : ℤ} (hz0 : z ≠ 0) (hcop : Nat.Coprime p z.natAbs) :
    Rat.QModEq p
      (∑ k ∈ Finset.range p,
        (((2 * (k : ℤ) + 1) ^ 4 * (centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ))
      (((4 * (z : ℚ) + 9) / (z : ℚ) ^ 2) * (legendreSym p (-z) : ℚ)) := by
  have h := sum_odd_sq_pow_mul_delannoyPoly_prime_modEq hp 2 hz0 hcop; rwa [cRat_two] at h

/-- Explicit `v = 1` alternating prime congruence
`∑ k < p, (-1)^k * (2 * k + 1)^2 * D_k(z) ≡ (-1 / (z + 1)) * (z + 1 | p) (mod p)`. -/
theorem sum_neg_one_pow_odd_sq_mul_delannoyPoly_prime_modEq
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {z : ℤ} (hz1 : z ≠ -1)
    (hcop : Nat.Coprime p (z + 1).natAbs) :
    Rat.QModEq p
      (∑ k ∈ Finset.range p,
        (((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) ^ 2 *
          (centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ))
      ((-1 / ((z : ℚ) + 1)) * (legendreSym p (z + 1) : ℚ)) := by
  have h := sum_neg_one_pow_odd_sq_pow_mul_delannoyPoly_prime_modEq hp 1 hz1 hcop
  rwa [cTildeRat_one] at h

/-- Explicit `v = 2` alternating prime congruence
`∑ k < p, (-1)^k * (2 * k + 1)^4 * D_k(z) ≡ (-(4 * z - 5) / (z + 1)^2) * (z + 1 | p) (mod p)`. -/
theorem sum_neg_one_pow_odd_fourth_mul_delannoyPoly_prime_modEq
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {z : ℤ} (hz1 : z ≠ -1)
    (hcop : Nat.Coprime p (z + 1).natAbs) :
    Rat.QModEq p
      (∑ k ∈ Finset.range p,
        (((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) ^ 4 *
          (centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ))
      ((-(4 * (z : ℚ) - 5) / ((z : ℚ) + 1) ^ 2) * (legendreSym p (z + 1) : ℚ)) := by
  have h := sum_neg_one_pow_odd_sq_pow_mul_delannoyPoly_prime_modEq hp 2 hz1 hcop
  rwa [cTildeRat_two] at h

end Papers.arxiv_2505_05728

end
