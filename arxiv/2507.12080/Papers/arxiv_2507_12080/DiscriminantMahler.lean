/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrityunjoy Charan, Jaban Meher, and Siddhi
   Pathak, "Variant of Ramanujan polynomials and a conjecture of Maji & Sarkar",
   arXiv:2507.12080 (v1), https://arxiv.org/abs/2507.12080. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2507_12080.UnitCircleZeros
public import TauCeti.RingTheory.Polynomial.RootEnumeration

import PaperLib.NumberTheory.Height.Resultant
import Papers.arxiv_2507_12080.RealZeroBounds

/-!
# Mahler Measure, Discriminant Bounds, and Algebraic Remarks for Variant Ramanujan Polynomials

This module formalizes the concluding remarks of Section 5 of Charan, Meher, and Pathak
(`On_Maji-Sarkar_conjecture.tex`, arXiv:2507.12080):

1. **Rational model and algebraicity**: defines `ramanujanVariantPolyQ k ℓ : ℚ[X]` lifting
   `ramanujanVariantPoly k ℓ` and its even-`k` quotient `ramanujanVariantQuotQ k ℓ` factoring out
   `X - (-1)^ℓ`, proving that complex zeros of `R_{k,ℓ}`, `M_{k,ℓ}`, `R_{2k+1}` (including
   `alphaZero` and `betaZero`) are algebraic over `ℚ`.
2. **Exact Mahler measure**: proves `M(R_{k,ℓ}) = |a_{0,k,ℓ}| · α_{k,ℓ}` for all `k, ℓ ≥ 1`.
3. **Discriminant product and Mahler lower bound**: combines the root-product formula, Hadamard
   row-norm improvement from `α_{k,ℓ} > 1`, lower bound on `α_{k,ℓ}`, and localization intervals.
4. **Conditional irrationality and Salem-like structure**: defines `IsSalemLike` and shows
   irreducibility over `ℚ` yields `minpoly`, `Irrational`, and `IsSalemLike` (`2 ≤ k` for
   `ramanujanVariantPolyQ`, `4 ≤ k` for the even-`k` quotient `ramanujanVariantQuotQ`).
   (Unconditional concrete witnesses live in `AlgebraicWitnesses`.)

## Main declarations

* `Papers.arxiv_2507_12080.ramanujanVariantPolyQ`,
  `Papers.arxiv_2507_12080.ramanujanVariantPolyQ_def`,
  `Papers.arxiv_2507_12080.map_ramanujanVariantPolyQ_real`,
  `Papers.arxiv_2507_12080.map_ramanujanVariantPolyQ_complex`,
  `Papers.arxiv_2507_12080.natDegree_ramanujanVariantPolyQ`,
  `Papers.arxiv_2507_12080.isAlgebraic_of_aeval_ramanujanVariantPoly_eq_zero`,
  `Papers.arxiv_2507_12080.isAlgebraic_alphaZero`,
  `Papers.arxiv_2507_12080.isAlgebraic_of_aeval_monicEvenCounterpart_eq_zero`,
  `Papers.arxiv_2507_12080.isAlgebraic_betaZero`,
  `Papers.arxiv_2507_12080.isAlgebraic_of_aeval_classicalRamanujanPoly_eq_zero`,
  `Papers.arxiv_2507_12080.ramanujanVariantQuotQ`,
  `Papers.arxiv_2507_12080.mul_ramanujanVariantQuotQ`,
  `Papers.arxiv_2507_12080.natDegree_ramanujanVariantQuotQ`,
  `Papers.arxiv_2507_12080.aeval_alphaZero_ramanujanVariantQuotQ_eq_zero`.
* `Papers.arxiv_2507_12080.mahlerMeasure_ramanujanVariantPoly`,
  `Papers.arxiv_2507_12080.mahlerMeasure_ramanujanVariantPolyQ`,
  `Papers.arxiv_2507_12080.discr_ramanujanVariantPoly_eq_leadingCoeff_pow_mul_prod_roots_sub_sq`,
  `Papers.arxiv_2507_12080.norm_discr_ramanujanVariantPoly_le`,
  `Papers.arxiv_2507_12080.norm_discr_ramanujanVariantPoly_lt`,
  `Papers.arxiv_2507_12080.lower_le_alphaZero_of_isRootEnumeration`,
  `Papers.arxiv_2507_12080.lower_lt_alphaZero_of_isRootEnumeration`,
  `Papers.arxiv_2507_12080.alphaZero_mem_Ioo_concluding_of_two_le`,
  `Papers.arxiv_2507_12080.alphaZero_mem_Ioo_concluding_repaired_of_one`,
  `Papers.arxiv_2507_12080.alphaZero_mem_Ioo_concluding_msw_of_one`.
* `Papers.arxiv_2507_12080.IsSalemLike`, `Papers.arxiv_2507_12080.IsSalemLike.of_isSalem`,
  `Papers.arxiv_2507_12080.minpoly_alphaZero_of_irreducible`,
  `Papers.arxiv_2507_12080.irrational_alphaZero_of_irreducible`,
  `Papers.arxiv_2507_12080.isSalemLike_alphaZero_of_irreducible`,
  `Papers.arxiv_2507_12080.minpoly_alphaZero_of_even_irreducible`,
  `Papers.arxiv_2507_12080.irrational_alphaZero_of_even_irreducible`,
  `Papers.arxiv_2507_12080.isSalemLike_alphaZero_of_even_irreducible`.

## Source correspondence

* `On_Maji-Sarkar_conjecture.tex`, Section 5 (lines 1074–1104):
  * Lines 1078–1089: `mahlerMeasure_ramanujanVariantPoly`, `mahlerMeasure_ramanujanVariantPolyQ`,
    `norm_discr_ramanujanVariantPoly_le`, `norm_discr_ramanujanVariantPoly_lt`,
    `lower_le_alphaZero_of_isRootEnumeration`, `lower_lt_alphaZero_of_isRootEnumeration`.
  * Lines 1090–1099: `alphaZero_mem_Ioo_concluding_of_two_le`,
    `alphaZero_mem_Ioo_concluding_repaired_of_one`, `alphaZero_mem_Ioo_concluding_msw_of_one`.
  * Lines 1101–1104: `ramanujanVariantPolyQ`, `ramanujanVariantQuotQ`, `isAlgebraic_alphaZero`,
    `isAlgebraic_of_aeval_ramanujanVariantPoly_eq_zero`,
    `isAlgebraic_of_aeval_monicEvenCounterpart_eq_zero`, `isAlgebraic_betaZero`,
    `isAlgebraic_of_aeval_classicalRamanujanPoly_eq_zero`, `IsSalemLike`,
    `irrational_alphaZero_of_irreducible`, `irrational_alphaZero_of_even_irreducible`,
    `isSalemLike_alphaZero_of_irreducible`, `isSalemLike_alphaZero_of_even_irreducible`.

## Formalization Notes

* Lines 1088 and 1092 omit `|·|` around `\prod_{i < j} (\alpha_i - \alpha_j)^2` before raising
  to `1 / (2k)`; non-real conjugate pairs contribute negative factors `(z - \bar{z})^2 < 0`
  (witnessed at `(3, 1)` in `AlgebraicWitnesses.prod_roots_sub_sq_three_one_lt_zero`). Taking `‖·‖`
  repairs both.
* Lines 1090–1093 fail for `ℓ = 1`, `k ≥ 7` (`Errata.lean`), repaired via
  `alphaZero_lt_upper_of_two_le` (`2 ≤ ℓ`) and `alphaZero_lt_repaired_of_one` (`ℓ = 1`).
* Line 1101 asks if odd-`k` `R_{k,\ell}` is irreducible over `ℚ`; `(3, 1)` is reducible due to
  `X ^ 2 + X + 1` (`AlgebraicWitnesses.not_irreducible_ramanujanVariantPolyQ_three_one`).
-/

@[expose] public section

namespace Papers.arxiv_2507_12080

open Finset Polynomial

/-! ### Rational Model and Algebraicity of Zeros -/

section RationalModel

/-- The rational-coefficient model of the variant Ramanujan polynomial `R_{k,\ell}` over
`ℚ[X]`. -/
noncomputable def ramanujanVariantPolyQ (k ℓ : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (k + 2),
    C ((-1 : ℚ) ^ ((ℓ + 1) * j) *
      ((bernoulli (2 * j) / ((2 * j).factorial : ℚ)) *
        (bernoulli (2 * k + 2 - 2 * j) / ((2 * k + 2 - 2 * j).factorial : ℚ))) ^ ℓ) *
      X ^ j

/-- Definitional expansion of `Papers.arxiv_2507_12080.ramanujanVariantPolyQ`. -/
theorem ramanujanVariantPolyQ_def (k ℓ : ℕ) :
    ramanujanVariantPolyQ k ℓ =
      ∑ j ∈ Finset.range (k + 2),
        C ((-1 : ℚ) ^ ((ℓ + 1) * j) *
          ((bernoulli (2 * j) / ((2 * j).factorial : ℚ)) *
            (bernoulli (2 * k + 2 - 2 * j) / ((2 * k + 2 - 2 * j).factorial : ℚ))) ^ ℓ) *
          X ^ j :=
  rfl

/-- Mapping `ramanujanVariantPolyQ k ℓ` along `algebraMap ℚ ℝ` yields
`ramanujanVariantPoly k ℓ`. -/
@[simp]
theorem map_ramanujanVariantPolyQ_real (k ℓ : ℕ) :
    (ramanujanVariantPolyQ k ℓ).map (algebraMap ℚ ℝ) = ramanujanVariantPoly k ℓ := by
  rw [ramanujanVariantPolyQ_def, ramanujanVariantPoly_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    eq_ratCast]
  push_cast
  rfl

/-- Mapping `ramanujanVariantPolyQ k ℓ` along `algebraMap ℚ ℂ` coincides with mapping
`ramanujanVariantPoly k ℓ` along `algebraMap ℝ ℂ`. -/
@[simp]
theorem map_ramanujanVariantPolyQ_complex (k ℓ : ℕ) :
    (ramanujanVariantPolyQ k ℓ).map (algebraMap ℚ ℂ) =
      (ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ) := by
  rw [← map_ramanujanVariantPolyQ_real, Polynomial.map_map]
  rfl

/-- The rational polynomial `ramanujanVariantPolyQ k ℓ` has natural degree `k + 1`. -/
@[simp]
theorem natDegree_ramanujanVariantPolyQ (k ℓ : ℕ) :
    (ramanujanVariantPolyQ k ℓ).natDegree = k + 1 := by
  rw [← natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ ℝ))
    (ramanujanVariantPolyQ k ℓ)]
  simp

/-- The rational polynomial `ramanujanVariantPolyQ k ℓ` is nonzero. -/
theorem ramanujanVariantPolyQ_ne_zero (k ℓ : ℕ) : ramanujanVariantPolyQ k ℓ ≠ 0 := by
  intro h
  have hr : ramanujanVariantPoly k ℓ = 0 := by
    rw [← map_ramanujanVariantPolyQ_real, h, Polynomial.map_zero]
  exact ramanujanVariantPoly_ne_zero k ℓ hr

/-- The real cast of the leading coefficient of `ramanujanVariantPolyQ k ℓ` equals the leading
coefficient of `ramanujanVariantPoly k ℓ`. -/
theorem leadingCoeff_ramanujanVariantPolyQ_cast (k ℓ : ℕ) :
    ((ramanujanVariantPolyQ k ℓ).leadingCoeff : ℝ) = (ramanujanVariantPoly k ℓ).leadingCoeff := by
  rw [← map_ramanujanVariantPolyQ_real]
  simpa using (leadingCoeff_map_of_injective (RingHom.injective (algebraMap ℚ ℝ))
    (ramanujanVariantPolyQ k ℓ)).symm

/-- The leading coefficient of `ramanujanVariantPolyQ k ℓ` is nonzero. -/
theorem leadingCoeff_ramanujanVariantPolyQ_ne_zero (k ℓ : ℕ) :
    (ramanujanVariantPolyQ k ℓ).leadingCoeff ≠ 0 :=
  leadingCoeff_ne_zero.mpr (ramanujanVariantPolyQ_ne_zero k ℓ)

/-- For all `1 ≤ k` and `1 ≤ ℓ`, `ramanujanVariantPolyQ k ℓ` is separable over `ℚ`. -/
theorem separable_ramanujanVariantPolyQ {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (ramanujanVariantPolyQ k ℓ).Separable := by
  rw [← separable_map (algebraMap ℚ ℝ), map_ramanujanVariantPolyQ_real]
  exact separable_ramanujanVariantPoly hk hℓ

/-- Every complex zero of `ramanujanVariantPoly k ℓ` is algebraic over `ℚ`. -/
theorem isAlgebraic_of_aeval_ramanujanVariantPoly_eq_zero {k ℓ : ℕ} {z : ℂ}
    (hz : aeval z (ramanujanVariantPoly k ℓ) = 0) : IsAlgebraic ℚ z := by
  refine ⟨ramanujanVariantPolyQ k ℓ, ramanujanVariantPolyQ_ne_zero k ℓ, ?_⟩
  rw [aeval_def, eval₂_eq_eval_map, map_ramanujanVariantPolyQ_complex, ← eval₂_eq_eval_map]
  simpa [aeval_def] using hz

/-- For all `1 ≤ k` and `1 ≤ ℓ`, the largest real zero `alphaZero k ℓ` is algebraic over `ℚ`. -/
theorem isAlgebraic_alphaZero {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    IsAlgebraic ℚ (alphaZero k ℓ) := by
  refine ⟨ramanujanVariantPolyQ k ℓ, ramanujanVariantPolyQ_ne_zero k ℓ, ?_⟩
  rw [aeval_def, eval₂_eq_eval_map]
  change ((ramanujanVariantPolyQ k ℓ).map (algebraMap ℚ ℝ)).eval (alphaZero k ℓ) = 0
  rw [map_ramanujanVariantPolyQ_real]
  exact eval_alphaZero_ramanujanVariantPoly hk hℓ

/-- Every complex zero of `monicEvenCounterpart k ℓ` is algebraic over `ℚ`. -/
theorem isAlgebraic_of_aeval_monicEvenCounterpart_eq_zero {k ℓ : ℕ} {z : ℂ}
    (hz : aeval z (monicEvenCounterpart k ℓ) = 0) : IsAlgebraic ℚ z := by
  rw [aeval_monicEvenCounterpart_eq_zero_iff] at hz
  refine ⟨(ramanujanVariantPolyQ k ℓ).comp (X ^ 2), ?_, ?_⟩
  · intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    simp [natDegree_comp] at hdeg
  · rw [aeval_comp, map_pow, aeval_X, aeval_def, eval₂_eq_eval_map,
      map_ramanujanVariantPolyQ_complex, ← eval₂_eq_eval_map]
    simpa [aeval_def] using hz

/-- For all `1 ≤ k` and `1 ≤ ℓ`, the positive root `betaZero k ℓ` is algebraic over `ℚ`. -/
theorem isAlgebraic_betaZero {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    IsAlgebraic ℚ (betaZero k ℓ) := by
  refine ⟨(ramanujanVariantPolyQ k ℓ).comp (X ^ 2), ?_, ?_⟩
  · intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    simp [natDegree_comp] at hdeg
  · rw [aeval_comp, map_pow, aeval_X, ← alphaZero_def, aeval_def, eval₂_eq_eval_map]
    change ((ramanujanVariantPolyQ k ℓ).map (algebraMap ℚ ℝ)).eval (alphaZero k ℓ) = 0
    rw [map_ramanujanVariantPolyQ_real]
    exact eval_alphaZero_ramanujanVariantPoly hk hℓ

/-- Every complex zero of `classicalRamanujanPoly k` is algebraic over `ℚ`. -/
theorem isAlgebraic_of_aeval_classicalRamanujanPoly_eq_zero {k : ℕ} {z : ℂ}
    (hz : aeval z (classicalRamanujanPoly k) = 0) : IsAlgebraic ℚ z := by
  rw [aeval_classicalRamanujanPoly] at hz
  refine ⟨(ramanujanVariantPolyQ k 1).comp (X ^ 2), ?_, ?_⟩
  · intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    simp [natDegree_comp] at hdeg
  · rw [aeval_comp, map_pow, aeval_X, aeval_def, eval₂_eq_eval_map,
      map_ramanujanVariantPolyQ_complex, ← eval₂_eq_eval_map]
    simpa [aeval_def] using hz

/-- For every even `k` and every `ℓ`, `(-1 : ℚ) ^ ℓ` is a root of `ramanujanVariantPolyQ k ℓ`. -/
theorem eval_neg_one_pow_ramanujanVariantPolyQ_eq_zero {k ℓ : ℕ} (hk : Even k) :
    (ramanujanVariantPolyQ k ℓ).eval ((-1 : ℚ) ^ ℓ) = 0 := by
  rw [ramanujanVariantPolyQ_def, eval_finsetSum]
  let c : ℕ → ℚ := fun j ↦
    ((bernoulli (2 * j) / ((2 * j).factorial : ℚ)) *
      (bernoulli (2 * k + 2 - 2 * j) / ((2 * k + 2 - 2 * j).factorial : ℚ))) ^ ℓ
  have hsymm : ∀ j ≤ k + 1, c (k + 1 - j) = c j := fun j hj ↦ by
    dsimp only [c]
    have h1 : 2 * (k + 1 - j) = 2 * k + 2 - 2 * j := by omega
    have h2 : 2 * k + 2 - (2 * k + 2 - 2 * j) = 2 * j := by omega
    rw [h1, h2, mul_comm]
  have hpow : ∀ j : ℕ, (-1 : ℚ) ^ ((ℓ + 1) * j) * ((-1 : ℚ) ^ ℓ) ^ j = (-1 : ℚ) ^ j := by
    intro j
    rw [← pow_mul, ← pow_add, show (ℓ + 1) * j + ℓ * j = 2 * (ℓ * j) + j by ring, pow_add,
      pow_mul, neg_one_sq, one_pow, one_mul]
  have hsum : ∑ j ∈ Finset.range (k + 2),
      (C ((-1 : ℚ) ^ ((ℓ + 1) * j) * c j) * X ^ j).eval ((-1 : ℚ) ^ ℓ) =
      ∑ j ∈ Finset.range (k + 2), (-1 : ℚ) ^ j * c j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_mul, eval_C, eval_pow, eval_X]
    linear_combination c j * hpow j
  rw [hsum]
  set S : ℚ := ∑ j ∈ Finset.range (k + 2), (-1 : ℚ) ^ j * c j
  have hneg : S = -S := by
    dsimp only [S]
    conv_lhs => rw [← Finset.sum_range_reflect]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj_sub : k + 2 - 1 - j = k + 1 - j := by omega
    obtain ⟨m, rfl⟩ := hk
    have hsign : (-1 : ℚ) ^ (m + m + 1 - j) = -(-1 : ℚ) ^ j := by
      have hpow_j : (-1 : ℚ) ^ j * (-1 : ℚ) ^ (m + m + 1 - j) = -1 := by
        rw [← pow_add, show j + (m + m + 1 - j) = 2 * m + 1 by omega, pow_succ, pow_mul,
          neg_one_sq, one_pow, one_mul]
      have hj_sq : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination (-1 : ℚ) ^ j * hpow_j - (-1 : ℚ) ^ (m + m + 1 - j) * hj_sq
    rw [hj_sub, hsymm j hj_le, hsign, neg_mul]
  linarith

/-- For every even `k`, `X - C ((-1 : ℚ) ^ ℓ)` divides `ramanujanVariantPolyQ k ℓ` in `ℚ[X]`.
-/
theorem X_sub_C_dvd_ramanujanVariantPolyQ {k ℓ : ℕ} (hk : Even k) :
    X - C ((-1 : ℚ) ^ ℓ) ∣ ramanujanVariantPolyQ k ℓ :=
  dvd_iff_isRoot.mpr (eval_neg_one_pow_ramanujanVariantPolyQ_eq_zero hk)

/-- The rational quotient `ramanujanVariantPolyQ k ℓ /ₘ (X - C ((-1 : ℚ) ^ ℓ))` obtained by
dividing out the trivial rational root `(-1) ^ ℓ` present when `k` is even. -/
noncomputable def ramanujanVariantQuotQ (k ℓ : ℕ) : ℚ[X] :=
  ramanujanVariantPolyQ k ℓ /ₘ (X - C ((-1 : ℚ) ^ ℓ))

/-- Definitional expansion of `Papers.arxiv_2507_12080.ramanujanVariantQuotQ`. -/
theorem ramanujanVariantQuotQ_def (k ℓ : ℕ) :
    ramanujanVariantQuotQ k ℓ = ramanujanVariantPolyQ k ℓ /ₘ (X - C ((-1 : ℚ) ^ ℓ)) :=
  rfl

/-- For even `k`, `(X - C ((-1 : ℚ) ^ ℓ)) * ramanujanVariantQuotQ k ℓ = ramanujanVariantPolyQ k ℓ`.
-/
theorem mul_ramanujanVariantQuotQ {k ℓ : ℕ} (hk : Even k) :
    (X - C ((-1 : ℚ) ^ ℓ)) * ramanujanVariantQuotQ k ℓ = ramanujanVariantPolyQ k ℓ := by
  have h := modByMonic_add_div (ramanujanVariantPolyQ k ℓ) (X - C ((-1 : ℚ) ^ ℓ))
  rw [modByMonic_X_sub_C_eq_C_eval, eval_neg_one_pow_ramanujanVariantPolyQ_eq_zero hk, map_zero,
    zero_add] at h
  exact h

/-- For all `k` and `ℓ`, `ramanujanVariantQuotQ k ℓ` has natural degree `k`. -/
@[simp]
theorem natDegree_ramanujanVariantQuotQ (k ℓ : ℕ) :
    (ramanujanVariantQuotQ k ℓ).natDegree = k := by
  rw [ramanujanVariantQuotQ_def, natDegree_divByMonic _ (monic_X_sub_C _),
    natDegree_ramanujanVariantPolyQ, natDegree_X_sub_C]
  omega

/-- For even `k`, `ramanujanVariantQuotQ k ℓ` is nonzero. -/
theorem ramanujanVariantQuotQ_ne_zero {k ℓ : ℕ} (hk : Even k) :
    ramanujanVariantQuotQ k ℓ ≠ 0 := by
  intro h
  have hz := mul_ramanujanVariantQuotQ (ℓ := ℓ) hk
  rw [h, mul_zero] at hz
  exact ramanujanVariantPolyQ_ne_zero k ℓ hz.symm

/-- For even `k`, `ramanujanVariantQuotQ k ℓ` has the same leading coefficient as
`ramanujanVariantPolyQ k ℓ`. -/
theorem leadingCoeff_ramanujanVariantQuotQ {k ℓ : ℕ} (hk : Even k) :
    (ramanujanVariantQuotQ k ℓ).leadingCoeff = (ramanujanVariantPolyQ k ℓ).leadingCoeff := by
  have h := congrArg Polynomial.leadingCoeff (mul_ramanujanVariantQuotQ (ℓ := ℓ) hk)
  rwa [leadingCoeff_mul, (monic_X_sub_C _).leadingCoeff, one_mul] at h

/-- For even `k ≥ 1` and `1 ≤ ℓ`, `ramanujanVariantQuotQ k ℓ` is separable over `ℚ`. -/
theorem separable_ramanujanVariantQuotQ {k ℓ : ℕ} (hk1 : 1 ≤ k) (hk : Even k) (hℓ : 1 ≤ ℓ) :
    (ramanujanVariantQuotQ k ℓ).Separable :=
  (separable_ramanujanVariantPolyQ hk1 hℓ).of_dvd
    ⟨X - C ((-1 : ℚ) ^ ℓ), by rw [mul_comm, mul_ramanujanVariantQuotQ hk]⟩

/-- For even `k ≥ 1` and `1 ≤ ℓ`, `alphaZero k ℓ` is a root of `ramanujanVariantQuotQ k ℓ`. -/
theorem aeval_alphaZero_ramanujanVariantQuotQ_eq_zero {k ℓ : ℕ} (hk1 : 1 ≤ k) (hk : Even k)
    (hℓ : 1 ≤ ℓ) : aeval (alphaZero k ℓ) (ramanujanVariantQuotQ k ℓ) = 0 := by
  have hmul := congrArg (aeval (alphaZero k ℓ)) (mul_ramanujanVariantQuotQ (ℓ := ℓ) hk)
  have hpoly : aeval (alphaZero k ℓ) (ramanujanVariantPolyQ k ℓ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    change ((ramanujanVariantPolyQ k ℓ).map (algebraMap ℚ ℝ)).eval (alphaZero k ℓ) = 0
    rw [map_ramanujanVariantPolyQ_real]
    exact eval_alphaZero_ramanujanVariantPoly hk1 hℓ
  rw [map_mul, hpoly, mul_eq_zero] at hmul
  refine hmul.resolve_left ?_
  simp only [map_sub, aeval_X, map_pow, map_neg, map_one, sub_eq_zero]
  have h1 : 1 < alphaZero k ℓ := one_lt_alphaZero hk1 hℓ
  rcases neg_one_pow_eq_or ℝ ℓ with h | h <;> linarith

/-- For even `k ≥ 1` and `1 ≤ ℓ`, the complex roots of `ramanujanVariantQuotQ k ℓ` are precisely
the complex roots of `ramanujanVariantPoly k ℓ` other than `(-1 : ℂ) ^ ℓ`. -/
theorem mem_rootSet_ramanujanVariantQuotQ_iff {k ℓ : ℕ} (hk1 : 1 ≤ k) (hk : Even k) (hℓ : 1 ≤ ℓ)
    {z : ℂ} :
    z ∈ (ramanujanVariantQuotQ k ℓ).rootSet ℂ ↔
      aeval z (ramanujanVariantPoly k ℓ) = 0 ∧ z ≠ (-1 : ℂ) ^ ℓ := by
  have hquot_ne : ramanujanVariantQuotQ k ℓ ≠ 0 := ramanujanVariantQuotQ_ne_zero hk
  have hlin_ne : aeval z (X - C ((-1 : ℚ) ^ ℓ)) ≠ 0 ↔ z ≠ (-1 : ℂ) ^ ℓ := by
    simp [sub_eq_zero]
  have hpoly_eq : aeval z (ramanujanVariantPoly k ℓ) = aeval z (ramanujanVariantPolyQ k ℓ) := by
    rw [aeval_def, eval₂_eq_eval_map, ← map_ramanujanVariantPolyQ_complex, ← eval₂_eq_eval_map]
    rfl
  have hmul : aeval z (ramanujanVariantPoly k ℓ) =
      aeval z (X - C ((-1 : ℚ) ^ ℓ)) * aeval z (ramanujanVariantQuotQ k ℓ) := by
    have hz := congrArg (aeval z) (mul_ramanujanVariantQuotQ (ℓ := ℓ) hk)
    rw [map_mul] at hz
    exact hpoly_eq.trans hz.symm
  rw [mem_rootSet_of_ne hquot_ne]
  constructor
  · intro hz
    have hpoly : aeval z (ramanujanVariantPoly k ℓ) = 0 := by rw [hmul, hz, mul_zero]
    refine ⟨hpoly, ?_⟩
    intro hzeq
    have hdvd : (X - C ((-1 : ℂ) ^ ℓ)) ^ 2 ∣
        (ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ) := by
      have hfac :=
        congrArg (Polynomial.map (algebraMap ℚ ℂ)) (mul_ramanujanVariantQuotQ (ℓ := ℓ) hk)
      rw [Polynomial.map_mul, map_ramanujanVariantPolyQ_complex] at hfac
      have hsub1 : (X - C ((-1 : ℚ) ^ ℓ)).map (algebraMap ℚ ℂ) = X - C ((-1 : ℂ) ^ ℓ) := by
        simp
      have hroot : ((ramanujanVariantQuotQ k ℓ).map (algebraMap ℚ ℂ)).IsRoot ((-1 : ℂ) ^ ℓ) := by
        rw [IsRoot.def, ← eval₂_eq_eval_map]
        simpa [aeval_def, hzeq] using hz
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
      refine ⟨q, ?_⟩
      rw [← hfac, hsub1, hq]
      ring
    have hsqfree : Squarefree ((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)) :=
      (unit_circle_and_separable_ramanujanVariantPoly hk1 hℓ).2.squarefree
    have hunit : IsUnit (X - C ((-1 : ℂ) ^ ℓ)) :=
      hsqfree _ (by rwa [← sq])
    have hdeg0 := natDegree_eq_zero_of_isUnit hunit
    rw [natDegree_X_sub_C] at hdeg0
    exact one_ne_zero hdeg0
  · rintro ⟨hpoly, hne⟩
    rw [hmul, mul_eq_zero] at hpoly
    exact hpoly.resolve_left (hlin_ne.mpr hne)

end RationalModel

/-! ### Exact Mahler Measure of `ramanujanVariantPoly` -/

section MahlerMeasure

/-- Exact Mahler measure of `ramanujanVariantPoly k ℓ` over `ℂ` for `1 ≤ k` and `1 ≤ ℓ`:
`M(R_{k,ℓ}) = |a_{0,k,ℓ}| * alphaZero k ℓ`. -/
theorem mahlerMeasure_ramanujanVariantPoly {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    ((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).mahlerMeasure =
      |(ramanujanVariantPoly k ℓ).leadingCoeff| * alphaZero k ℓ := by
  let p : ℂ[X] := (ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)
  have hp_ne : p ≠ 0 := Polynomial.map_ne_zero (ramanujanVariantPoly_ne_zero k ℓ)
  have hunit_sep := unit_circle_and_separable_ramanujanVariantPoly hk hℓ
  have hnodup : p.roots.Nodup := nodup_roots hunit_sep.2
  have hα_root : p.IsRoot (alphaZero k ℓ : ℂ) :=
    (isRoot_map_iff Complex.ofReal_injective).mpr
      (isRoot_alphaZero_ramanujanVariantPoly hk hℓ)
  have hα_mem : (alphaZero k ℓ : ℂ) ∈ p.roots := (mem_roots hp_ne).mpr hα_root
  have hcons : p.roots = (alphaZero k ℓ : ℂ) ::ₘ p.roots.erase (alphaZero k ℓ : ℂ) :=
    (Multiset.cons_erase hα_mem).symm
  have hα_gt : 1 < alphaZero k ℓ := one_lt_alphaZero hk hℓ
  have hα_pos : 0 < alphaZero k ℓ := zero_lt_one.trans hα_gt
  have hrest_one :
      ((p.roots.erase (alphaZero k ℓ : ℂ)).map (fun z ↦ max 1 ‖z‖)).prod = 1 := by
    refine Multiset.prod_eq_one fun y hy ↦ ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
    have hz_ne : z ≠ (alphaZero k ℓ : ℂ) := by
      have hnd := hnodup
      rw [hcons, Multiset.nodup_cons] at hnd
      exact fun h ↦ hnd.1 (h ▸ hz)
    have hz_roots : z ∈ p.roots := Multiset.mem_of_mem_erase hz
    have hz_aeval : aeval z (ramanujanVariantPoly k ℓ) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact (mem_roots hp_ne).mp hz_roots
    rcases hunit_sep.1 z hz_aeval with rfl | rfl | hnorm1
    · exact absurd rfl hz_ne
    · have hnorm_le : ‖(alphaZero k ℓ : ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos]
        exact (inv_lt_one_of_one_lt₀ hα_gt).le
      exact max_eq_left hnorm_le
    · rw [hnorm1, max_self]
  have hprod : (p.roots.map (fun z ↦ max 1 ‖z‖)).prod = alphaZero k ℓ := by
    conv_lhs => rw [hcons, Multiset.map_cons, Multiset.prod_cons, hrest_one, mul_one]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos]
    exact max_eq_right hα_gt.le
  have hlc : ‖p.leadingCoeff‖ = |(ramanujanVariantPoly k ℓ).leadingCoeff| := by
    dsimp only [p]
    rw [leadingCoeff_map_of_injective Complex.ofReal_injective]
    change ‖((ramanujanVariantPoly k ℓ).leadingCoeff : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hlc, hprod]

/-- Norm-form version of `mahlerMeasure_ramanujanVariantPoly`:
`M(R_{k,ℓ}) = ‖a_{0,k,ℓ}‖ * ‖alphaZero k ℓ‖`. -/
theorem mahlerMeasure_ramanujanVariantPoly_eq_norm {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    ((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).mahlerMeasure =
      ‖(ramanujanVariantPoly k ℓ).leadingCoeff‖ * ‖alphaZero k ℓ‖ := by
  have hα_pos : 0 < alphaZero k ℓ := zero_lt_one.trans (one_lt_alphaZero hk hℓ)
  rw [mahlerMeasure_ramanujanVariantPoly hk hℓ, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hα_pos]

/-- Exact Mahler measure of the rational polynomial `ramanujanVariantPolyQ k ℓ` over `ℂ` for
`1 ≤ k` and `1 ≤ ℓ`. -/
theorem mahlerMeasure_ramanujanVariantPolyQ {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    ((ramanujanVariantPolyQ k ℓ).map (algebraMap ℚ ℂ)).mahlerMeasure =
      |((ramanujanVariantPolyQ k ℓ).leadingCoeff : ℝ)| * alphaZero k ℓ := by
  rw [map_ramanujanVariantPolyQ_complex, mahlerMeasure_ramanujanVariantPoly hk hℓ,
    leadingCoeff_ramanujanVariantPolyQ_cast]

end MahlerMeasure

/-! ### Discriminant Formula, Mahler Bound, and Concluding Localization Intervals -/

section DiscriminantAndBounds

/-- Every `ramanujanVariantPoly k ℓ` admits a complex root enumeration indexed by `Fin (k + 1)`.
-/
theorem exists_isRootEnumeration_ramanujanVariantPoly (k ℓ : ℕ) :
    ∃ r : Fin (k + 1) → ℂ, IsRootEnumeration (ramanujanVariantPoly k ℓ) r := by
  refine (exists_isRootEnumeration_iff_splits ?_).mpr (IsAlgClosed.splits _)
  rw [natDegree_map_eq_of_injective Complex.ofReal_injective, natDegree_ramanujanVariantPoly,
    Fintype.card_fin]

private lemma discr_map_complex_of_natDegree_eq {f : ℝ[X]} {n : ℕ} (hdeg : f.natDegree = n)
    {r : Fin n → ℂ} (hr : IsRootEnumeration f r) :
    (f.map (algebraMap ℝ ℂ)).discr =
      (f.leadingCoeff : ℂ) ^ (2 * n - 2) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2 := by
  subst hdeg
  have hdiscr := discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hr
  have hdeg_map : (f.map (algebraMap ℝ ℂ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective Complex.ofReal_injective _
  rwa [← discr_map_of_natDegree_eq (algebraMap ℝ ℂ) hdeg_map] at hdiscr

/-- Discriminant root-product formula for `ramanujanVariantPoly k ℓ` with respect to any complex
root enumeration `r : Fin (k + 1) → ℂ`. -/
theorem discr_ramanujanVariantPoly_eq_leadingCoeff_pow_mul_prod_roots_sub_sq {k ℓ : ℕ}
    {r : Fin (k + 1) → ℂ} (hr : IsRootEnumeration (ramanujanVariantPoly k ℓ) r) :
    ((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).discr =
      ((ramanujanVariantPoly k ℓ).leadingCoeff : ℂ) ^ (2 * k) *
        ∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2 := by
  simpa [show 2 * (k + 1) - 2 = 2 * k by omega] using
    discr_map_complex_of_natDegree_eq (natDegree_ramanujanVariantPoly k ℓ) hr

/-- For all `1 ≤ k` and `1 ≤ ℓ`, the complex discriminant of `ramanujanVariantPoly k ℓ` is
nonzero. -/
theorem discr_ramanujanVariantPoly_ne_zero {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    ((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).discr ≠ 0 :=
  (discr_ne_zero_iff (Polynomial.map_ne_zero (ramanujanVariantPoly_ne_zero k ℓ))).mpr
    (unit_circle_and_separable_ramanujanVariantPoly hk hℓ).2

/-- For all `1 ≤ k` and `1 ≤ ℓ`, the real discriminant of `ramanujanVariantPoly k ℓ` is nonzero.
-/
theorem discr_ramanujanVariantPoly_real_ne_zero {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (ramanujanVariantPoly k ℓ).discr ≠ 0 :=
  (discr_ne_zero_iff (ramanujanVariantPoly_ne_zero k ℓ)).mpr
    (separable_ramanujanVariantPoly hk hℓ)

/-- For all `1 ≤ k` and `1 ≤ ℓ`, the rational discriminant of `ramanujanVariantPolyQ k ℓ` is
nonzero. -/
theorem discr_ramanujanVariantPolyQ_ne_zero {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (ramanujanVariantPolyQ k ℓ).discr ≠ 0 :=
  (discr_ne_zero_iff (ramanujanVariantPolyQ_ne_zero k ℓ)).mpr
    (separable_ramanujanVariantPolyQ hk hℓ)

/-- Mahler's discriminant upper bound specialized to `ramanujanVariantPoly k ℓ` for `1 ≤ k` and
`1 ≤ ℓ`. -/
theorem norm_discr_ramanujanVariantPoly_le {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    ‖((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).discr‖ ≤
      ((k + 1 : ℝ) ^ (k + 1)) * (|(ramanujanVariantPoly k ℓ).leadingCoeff| * alphaZero k ℓ) ^
        (2 * k) := by
  let p : ℂ[X] := (ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)
  have hp_ne : p ≠ 0 := Polynomial.map_ne_zero (ramanujanVariantPoly_ne_zero k ℓ)
  have hdeg : p.natDegree = k + 1 := by
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective, natDegree_ramanujanVariantPoly]
  have hmahler := norm_discr_le_pow_mul_mahlerMeasure_pow hp_ne (by omega : 1 ≤ k + 1) hdeg
  rw [mahlerMeasure_ramanujanVariantPoly hk hℓ, show 2 * (k + 1) - 2 = 2 * k by omega] at hmahler
  simpa [p] using hmahler

private lemma norm_discr_lt_of_one_lt_norm_root {p : ℂ[X]} (hd : 2 ≤ p.natDegree)
    {z₀ : ℂ} (hz₀ : p.IsRoot z₀) (hnorm : 1 < ‖z₀‖) :
    ‖p.discr‖ < (p.natDegree : ℝ) ^ p.natDegree * p.mahlerMeasure ^ (2 * p.natDegree - 2) := by
  let n := p.natDegree
  have hn2 : 2 ≤ n := hd
  have hp0 : p ≠ 0 := by rintro rfl; simp [n] at hn2
  have hexists : ∃ r : Fin n → ℂ, IsRootEnumeration p r :=
    (exists_isRootEnumeration_iff_splits (by simp [n])).mpr
      (by rw [Algebra.algebraMap_self, Polynomial.map_id]; exact IsAlgClosed.splits p)
  obtain ⟨r, hr⟩ := hexists
  have hz₀_range : z₀ ∈ Set.range r := by
    rw [hr.range_eq_rootSet]
    exact (mem_rootSet_of_ne hp0).mpr (by simpa using hz₀)
  obtain ⟨i₀, hi₀⟩ := hz₀_range
  let w : Fin n → ℝ := fun i ↦ max 1 ‖r i‖
  have hw1 : ∀ i, 1 ≤ w i := fun i ↦ le_max_left 1 ‖r i‖
  have hwpos : ∀ i, 0 < w i := fun i ↦ zero_lt_one.trans_le (hw1 i)
  have hwi₀ : 1 < w i₀ := by simpa [w, hi₀] using lt_of_lt_of_le hnorm (le_max_right 1 ‖z₀‖)
  let W : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i k ↦ ((w i : ℂ)⁻¹) ^ (n - 1) * r i ^ (k : ℕ)
  have hV : Matrix.vandermonde r = Matrix.of fun i k ↦ (w i : ℂ) ^ (n - 1) * W i k := by
    ext i k
    have hwc : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hwpos i).ne'
    simp [W, Matrix.vandermonde_apply, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ hwc)]
  have hdetV : ‖(Matrix.vandermonde r).det‖ = (∏ i : Fin n, w i ^ (n - 1)) * ‖W.det‖ := by
    rw [hV, Matrix.det_mul_column, norm_mul, norm_prod]
    exact congrArg (· * ‖W.det‖) (Finset.prod_congr rfl fun i _ ↦ by
      simp [Complex.norm_real, abs_of_pos (hwpos i)])
  have hW_entry : ∀ i k : Fin n, ‖W i k‖ ≤ 1 := fun i k ↦ by
    have hk : (k : ℕ) ≤ n - 1 := by have := k.isLt; omega
    have hnormW : ‖W i k‖ = (w i)⁻¹ ^ (n - 1) * ‖r i‖ ^ (k : ℕ) := by
      simp [W, Complex.norm_real, abs_of_pos (hwpos i)]
    rw [hnormW]
    calc (w i)⁻¹ ^ (n - 1) * ‖r i‖ ^ (k : ℕ)
        ≤ (w i)⁻¹ ^ (n - 1) * w i ^ (k : ℕ) := by gcongr; exact le_max_right 1 ‖r i‖
      _ ≤ (w i)⁻¹ ^ (n - 1) * w i ^ (n - 1) := by gcongr; exact hw1 i
      _ = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (hwpos i).ne')]
  have hrow_le : ∀ i : Fin n, Real.sqrt (∑ k : Fin n, ‖W i k‖ ^ 2) ≤ Real.sqrt n := fun i ↦ by
    refine Real.sqrt_le_sqrt ?_
    calc ∑ k : Fin n, ‖W i k‖ ^ 2
        ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          simpa using pow_le_pow_left₀ (norm_nonneg _) (hW_entry i k) 2
      _ = n := by simp
  let k₀ : Fin n := ⟨0, by omega⟩
  have hWk₀ : ‖W i₀ k₀‖ < 1 := by
    have hnormW : ‖W i₀ k₀‖ = (w i₀)⁻¹ ^ (n - 1) := by
      simp [W, k₀, Complex.norm_real, abs_of_pos (hwpos i₀)]
    rw [hnormW, inv_pow]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hwi₀ (by omega))
  have hrow_i₀ : Real.sqrt (∑ k : Fin n, ‖W i₀ k‖ ^ 2) < Real.sqrt n := by
    refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
    have hlt_k₀ : ‖W i₀ k₀‖ ^ 2 < 1 := by
      simpa using pow_lt_pow_left₀ hWk₀ (norm_nonneg _) two_ne_zero
    have hle_k : ∀ k ∈ Finset.univ, ‖W i₀ k‖ ^ 2 ≤ (1 : ℝ) := fun k _ ↦ by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hW_entry i₀ k) 2
    calc ∑ k : Fin n, ‖W i₀ k‖ ^ 2
        < ∑ _k : Fin n, (1 : ℝ) :=
          Finset.sum_lt_sum hle_k ⟨k₀, Finset.mem_univ k₀, hlt_k₀⟩
      _ = n := by simp
  have hW_lt : ‖W.det‖ < Real.sqrt n ^ n := by
    have hprod_other :
        ∏ i ∈ Finset.univ.erase i₀, Real.sqrt (∑ k : Fin n, ‖W i k‖ ^ 2) ≤
          ∏ _i ∈ Finset.univ.erase i₀, Real.sqrt n := by
      gcongr with i _; exact (Real.sqrt_le_sqrt_iff (Nat.cast_nonneg _)).mp (hrow_le i)
    have hother_pos : 0 < ∏ _i ∈ Finset.univ.erase i₀, Real.sqrt n :=
      Finset.prod_pos fun _ _ ↦ Real.sqrt_pos.mpr (by positivity)
    calc ‖W.det‖
        ≤ ∏ i : Fin n, Real.sqrt (∑ k : Fin n, ‖W i k‖ ^ 2) := Matrix.norm_det_le_prod_row_l2 W
      _ = Real.sqrt (∑ k : Fin n, ‖W i₀ k‖ ^ 2) *
            ∏ i ∈ Finset.univ.erase i₀, Real.sqrt (∑ k : Fin n, ‖W i k‖ ^ 2) :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)).symm
      _ ≤ Real.sqrt (∑ k : Fin n, ‖W i₀ k‖ ^ 2) *
            ∏ _i ∈ Finset.univ.erase i₀, Real.sqrt n :=
          mul_le_mul_of_nonneg_left hprod_other (Real.sqrt_nonneg _)
      _ < Real.sqrt n * ∏ _i ∈ Finset.univ.erase i₀, Real.sqrt n :=
          mul_lt_mul_of_pos_right hrow_i₀ hother_pos
      _ = ∏ _i : Fin n, Real.sqrt n :=
          Finset.mul_prod_erase Finset.univ (fun _ : Fin n ↦ Real.sqrt n) (Finset.mem_univ i₀)
      _ = Real.sqrt n ^ n := by simp
  have hW_sq_lt : ‖W.det‖ ^ 2 < (n : ℝ) ^ n := by
    have hsq := pow_lt_pow_left₀ hW_lt (norm_nonneg _) two_ne_zero
    rwa [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  have hdiscr_eq :
      ‖p.discr‖ = ‖p.leadingCoeff‖ ^ (2 * n - 2) * ‖(Matrix.vandermonde r).det‖ ^ 2 := by
    have hd_eq := discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hr
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hd_eq
    rw [hd_eq, norm_mul, norm_pow, norm_prod, Matrix.det_vandermonde, norm_prod, ← Finset.prod_pow]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_prod, norm_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [norm_pow, norm_sub_rev]
  have hmahler_pow :
      p.mahlerMeasure ^ (2 * n - 2) =
        ‖p.leadingCoeff‖ ^ (2 * n - 2) * (∏ i : Fin n, w i ^ (n - 1)) ^ 2 := by
    have hroots : p.roots = Finset.univ.val.map r := by simpa [isRootEnumeration_iff] using hr
    have hM : p.mahlerMeasure = ‖p.leadingCoeff‖ * ∏ i : Fin n, w i := by
      rw [p.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hroots, Multiset.map_map,
        ← Finset.prod_eq_multiset_prod]; rfl
    rw [hM, show 2 * n - 2 = (n - 1) * 2 by omega, pow_mul, mul_pow, mul_pow,
      Finset.prod_pow, ← pow_mul]
  have hscale_pos :
      0 < ‖p.leadingCoeff‖ ^ (2 * n - 2) * (∏ i : Fin n, w i ^ (n - 1)) ^ 2 := by
    have hlc_pos : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp0)
    have hprod_pos : 0 < ∏ i : Fin n, w i ^ (n - 1) :=
      Finset.prod_pos fun i _ ↦ pow_pos (hwpos i) _
    positivity
  calc ‖p.discr‖
      = ‖p.leadingCoeff‖ ^ (2 * n - 2) * (∏ i : Fin n, w i ^ (n - 1)) ^ 2 * ‖W.det‖ ^ 2 := by
          rw [hdiscr_eq, hdetV, mul_pow]; ring
    _ < ‖p.leadingCoeff‖ ^ (2 * n - 2) * (∏ i : Fin n, w i ^ (n - 1)) ^ 2 * (n : ℝ) ^ n :=
        mul_lt_mul_of_pos_left hW_sq_lt hscale_pos
    _ = (n : ℝ) ^ n * p.mahlerMeasure ^ (2 * n - 2) := by rw [hmahler_pow]; ring

/-- Strict Mahler discriminant inequality for `ramanujanVariantPoly k ℓ` when `1 ≤ k` and `1 ≤ ℓ`,
strict because `1 < alphaZero k ℓ` makes the corresponding rescaled Vandermonde row strictly
sub-unit. -/
theorem norm_discr_ramanujanVariantPoly_lt {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    ‖((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).discr‖ <
      ((k + 1 : ℝ) ^ (k + 1)) * (|(ramanujanVariantPoly k ℓ).leadingCoeff| * alphaZero k ℓ) ^
        (2 * k) := by
  let p : ℂ[X] := (ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)
  have hdeg : p.natDegree = k + 1 := by
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective, natDegree_ramanujanVariantPoly]
  have hroot : p.IsRoot (alphaZero k ℓ : ℂ) :=
    (isRoot_map_iff Complex.ofReal_injective).mpr
      (isRoot_alphaZero_ramanujanVariantPoly hk hℓ)
  have hnorm : 1 < ‖(alphaZero k ℓ : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (alphaZero_pos hk hℓ)]
    exact one_lt_alphaZero hk hℓ
  have hlt := norm_discr_lt_of_one_lt_norm_root (by omega : 2 ≤ p.natDegree) hroot hnorm
  rw [hdeg, mahlerMeasure_ramanujanVariantPoly hk hℓ, show 2 * (k + 1) - 2 = 2 * k by omega] at hlt
  simpa [p] using hlt

/-- Strict discriminant lower bound on `alphaZero k ℓ` (with the mathematically required norm
`‖·‖` around the product of squared root differences) for `1 ≤ k` and `1 ≤ ℓ`. -/
theorem lower_lt_alphaZero_of_isRootEnumeration {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {r : Fin (k + 1) → ℂ} (hr : IsRootEnumeration (ramanujanVariantPoly k ℓ) r) :
    0 < ((k + 1 : ℝ) ^ (-(k + 1 : ℤ)) *
          ‖∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2‖) ^ (1 / (2 * (k : ℝ))) ∧
      ((k + 1 : ℝ) ^ (-(k + 1 : ℤ)) *
          ‖∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2‖) ^ (1 / (2 * (k : ℝ))) <
        alphaZero k ℓ := by
  let P : ℝ := ‖∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2‖
  have hdiscr_ne := discr_ramanujanVariantPoly_ne_zero hk hℓ
  have hnorm_eq :
      ‖((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).discr‖ =
        |(ramanujanVariantPoly k ℓ).leadingCoeff| ^ (2 * k) * P := by
    rw [discr_ramanujanVariantPoly_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hr, norm_mul,
      norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hP_pos : 0 < P := by
    by_contra hle
    have hP0 : P = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [hP0, mul_zero] at hnorm_eq
    exact hdiscr_ne (norm_eq_zero.mp hnorm_eq)
  have hk_pos : (0 : ℝ) < k + 1 := by positivity
  have hbase_pos : 0 < (k + 1 : ℝ) ^ (-(k + 1 : ℤ)) * P :=
    mul_pos (zpow_pos hk_pos _) hP_pos
  refine ⟨Real.rpow_pos_of_pos hbase_pos _, ?_⟩
  have hlc_pos : 0 < |(ramanujanVariantPoly k ℓ).leadingCoeff| :=
    abs_pos.mpr (leadingCoeff_ne_zero.mpr (ramanujanVariantPoly_ne_zero k ℓ))
  have hlt_discr := norm_discr_ramanujanVariantPoly_lt hk hℓ
  rw [hnorm_eq, mul_pow] at hlt_discr
  have hP_lt : P < (k + 1 : ℝ) ^ (k + 1) * alphaZero k ℓ ^ (2 * k) :=
    lt_of_mul_lt_mul_left (by linarith [hlt_discr]) (pow_pos hlc_pos _).le
  have hpow_lt : (k + 1 : ℝ) ^ (-(k + 1 : ℤ)) * P < alphaZero k ℓ ^ (2 * k) := by
    rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    calc ((k + 1 : ℝ) ^ (k + 1))⁻¹ * P
        < ((k + 1 : ℝ) ^ (k + 1))⁻¹ * ((k + 1 : ℝ) ^ (k + 1) * alphaZero k ℓ ^ (2 * k)) :=
          mul_lt_mul_of_pos_left hP_lt (inv_pos.mpr (pow_pos hk_pos _))
      _ = alphaZero k ℓ ^ (2 * k) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hk_pos.ne'), one_mul]
  have hrpow := Real.rpow_lt_rpow hbase_pos.le hpow_lt (by positivity : (0 : ℝ) < 1 / (2 * (k : ℝ)))
  have hα_pos : 0 < alphaZero k ℓ := alphaZero_pos hk hℓ
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrhs : (alphaZero k ℓ ^ (2 * k)) ^ (1 / (2 * (k : ℝ))) = alphaZero k ℓ := by
    rw [← Real.rpow_natCast _ (2 * k), ← Real.rpow_mul hα_pos.le]
    push_cast; rw [mul_one_div_cancel (by positivity), Real.rpow_one]
  rwa [hrhs] at hrpow

/-- Discriminant lower bound on `alphaZero k ℓ` (non-strict form) for `1 ≤ k` and `1 ≤ ℓ`. -/
theorem lower_le_alphaZero_of_isRootEnumeration {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {r : Fin (k + 1) → ℂ} (hr : IsRootEnumeration (ramanujanVariantPoly k ℓ) r) :
    ((k + 1 : ℝ) ^ (-(k + 1 : ℤ)) *
        ‖∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2‖) ^ (1 / (2 * (k : ℝ))) ≤
      alphaZero k ℓ :=
  (lower_lt_alphaZero_of_isRootEnumeration hk hℓ hr).2.le

private lemma concluding_upper_eq {k ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (2 * (riemannZeta 2).re) ^ ℓ *
        ((2 / (riemannZeta 2).re) *
          (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k)) =
      (2 : ℝ) ^ (ℓ + 1) * (riemannZeta 2).re ^ (ℓ - 1) *
        (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k) := by
  have hz2 : (riemannZeta 2).re ≠ 0 :=
    (zero_lt_one.trans (one_lt_riemannZeta_nat_re (n := 2) (by decide))).ne'
  rw [mul_pow, pow_succ]
  have hzpow : (riemannZeta 2).re ^ ℓ = (riemannZeta 2).re * (riemannZeta 2).re ^ (ℓ - 1) := by
    conv_lhs => rw [show ℓ = 1 + (ℓ - 1) by omega, pow_add, pow_one]
  rw [hzpow]
  field_simp

/-- Concluding localization interval for `alphaZero k ℓ` when `1 ≤ k` and `2 ≤ ℓ`, combining the
Mahler discriminant lower bound (with norm `‖·‖`) and the exponential upper bound. -/
theorem alphaZero_mem_Ioo_concluding_of_two_le {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ)
    {r : Fin (k + 1) → ℂ} (hr : IsRootEnumeration (ramanujanVariantPoly k ℓ) r) :
    alphaZero k ℓ ∈ Set.Ioo
      (((k + 1 : ℝ) ^ (-(k + 1 : ℤ)) *
        ‖∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2‖) ^ (1 / (2 * (k : ℝ))))
      ((2 : ℝ) ^ (ℓ + 1) * (riemannZeta 2).re ^ (ℓ - 1) *
        (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k)) :=
  ⟨(lower_lt_alphaZero_of_isRootEnumeration hk (by omega) hr).2,
    (concluding_upper_eq hℓ) ▸ alphaZero_lt_upper_of_two_le hk hℓ⟩

/-- Repaired concluding localization interval for `alphaZero k 1` (`1 ≤ k`), replacing the flawed
`ℓ = 1` upper bound with `4 * (1 + 3 / (4 * k))`. -/
theorem alphaZero_mem_Ioo_concluding_repaired_of_one {k : ℕ} (hk : 1 ≤ k)
    {r : Fin (k + 1) → ℂ} (hr : IsRootEnumeration (ramanujanVariantPoly k 1) r) :
    alphaZero k 1 ∈ Set.Ioo
      (((k + 1 : ℝ) ^ (-(k + 1 : ℤ)) *
        ‖∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2‖) ^ (1 / (2 * (k : ℝ))))
      (4 * (1 + 3 / (4 * (k : ℝ)))) :=
  ⟨(lower_lt_alphaZero_of_isRootEnumeration hk le_rfl hr).2, alphaZero_lt_repaired_of_one hk⟩

/-- Murty–Smyth–Wang concluding localization interval for `alphaZero k 1` (`1 ≤ k`) with uniform
upper endpoint `(22 / 10) ^ 2 = 4.84`. -/
theorem alphaZero_mem_Ioo_concluding_msw_of_one {k : ℕ} (hk : 1 ≤ k)
    {r : Fin (k + 1) → ℂ} (hr : IsRootEnumeration (ramanujanVariantPoly k 1) r) :
    alphaZero k 1 ∈ Set.Ioo
      (((k + 1 : ℝ) ^ (-(k + 1 : ℤ)) *
        ‖∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2‖) ^ (1 / (2 * (k : ℝ))))
      ((22 / 10 : ℝ) ^ 2) := by
  refine ⟨(lower_lt_alphaZero_of_isRootEnumeration hk le_rfl hr).2, ?_⟩
  rw [alphaZero_def]
  exact isRoot_sq_lt_of_one hk (isRoot_betaZero_monicEvenCounterpart hk le_rfl)

end DiscriminantAndBounds

/-! ### Conditional Irrationality and Salem-Like Galois-Conjugate Structure -/

section ConditionalSalemAndIrrationality

/-- A real number `β` is *Salem-like* if `1 < β`, `IsAlgebraic ℚ β`, every complex Galois
conjugate `γ ≠ (β : ℂ)` of `β` satisfies `‖γ‖ ≤ 1`, and at least one complex Galois conjugate
lies on the unit circle `‖γ‖ = 1` (omitting the algebraic-integer requirement of `Real.IsSalem`).
-/
def IsSalemLike (β : ℝ) : Prop :=
  1 < β ∧ IsAlgebraic ℚ β ∧
    (∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → ‖γ‖ ≤ 1) ∧
    ∃ γ ∈ (minpoly ℚ β).rootSet ℂ, ‖γ‖ = 1

/-- Definitional unfolding of `Papers.arxiv_2507_12080.IsSalemLike`. -/
theorem isSalemLike_iff {β : ℝ} :
    IsSalemLike β ↔
      1 < β ∧ IsAlgebraic ℚ β ∧
        (∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → ‖γ‖ ≤ 1) ∧
        ∃ γ ∈ (minpoly ℚ β).rootSet ℂ, ‖γ‖ = 1 :=
  Iff.rfl

/-- Every Salem number in the sense of `Real.IsSalem` is `IsSalemLike`. -/
theorem IsSalemLike.of_isSalem {β : ℝ} (hβ : Real.IsSalem β) : IsSalemLike β :=
  ⟨hβ.one_lt, hβ.isIntegral.tower_top.isAlgebraic,
    fun _ hγ hne ↦ hβ.norm_le_one hγ hne, hβ.exists_norm_eq_one⟩

private lemma irrational_of_two_le_natDegree_minpoly {x : ℝ}
    (hdeg : 2 ≤ (minpoly ℚ x).natDegree) : Irrational x := by
  rintro ⟨q, rfl⟩
  have h : minpoly ℚ (q : ℝ) = X - C q :=
    (minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C q)
      (by simp) (monic_X_sub_C q)).symm
  rw [h, natDegree_X_sub_C] at hdeg
  omega

private lemma monic_C_inv_mul_of_ne_zero {f : ℚ[X]} (hf : f ≠ 0) :
    (C f.leadingCoeff⁻¹ * f).Monic := by
  rw [mul_comm]
  exact monic_mul_leadingCoeff_inv hf

private lemma irreducible_C_inv_mul {f : ℚ[X]} (hf : f ≠ 0) (hirr : Irreducible f) :
    Irreducible (C f.leadingCoeff⁻¹ * f) := by
  have hu : IsUnit (C f.leadingCoeff⁻¹) :=
    isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hf)).isUnit
  exact (Associated.irreducible_iff ⟨hu.unit, by simp [mul_comm]⟩).mp hirr

/-- If `ramanujanVariantPolyQ k ℓ` is irreducible over `ℚ` (for `1 ≤ k`, `1 ≤ ℓ`), then the
minimal polynomial of `alphaZero k ℓ` over `ℚ` is its monic normalization. -/
theorem minpoly_alphaZero_of_irreducible {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hirr : Irreducible (ramanujanVariantPolyQ k ℓ)) :
    minpoly ℚ (alphaZero k ℓ) =
      C (ramanujanVariantPolyQ k ℓ).leadingCoeff⁻¹ * ramanujanVariantPolyQ k ℓ := by
  have hne := ramanujanVariantPolyQ_ne_zero k ℓ
  have hmonic := monic_C_inv_mul_of_ne_zero hne
  have hirr' := irreducible_C_inv_mul hne hirr
  have haeval_poly : aeval (alphaZero k ℓ) (ramanujanVariantPolyQ k ℓ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    change ((ramanujanVariantPolyQ k ℓ).map (algebraMap ℚ ℝ)).eval (alphaZero k ℓ) = 0
    rw [map_ramanujanVariantPolyQ_real]
    exact eval_alphaZero_ramanujanVariantPoly hk hℓ
  have haeval : aeval (alphaZero k ℓ)
      (C (ramanujanVariantPolyQ k ℓ).leadingCoeff⁻¹ * ramanujanVariantPolyQ k ℓ) = 0 := by
    rw [map_mul, haeval_poly, mul_zero]
  exact (minpoly.eq_of_irreducible_of_monic hirr' haeval hmonic).symm

/-- If `ramanujanVariantPolyQ k ℓ` is irreducible over `ℚ` (`1 ≤ k`, `1 ≤ ℓ`), then
`(minpoly ℚ (alphaZero k ℓ)).natDegree = k + 1`. -/
theorem natDegree_minpoly_alphaZero_of_irreducible {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hirr : Irreducible (ramanujanVariantPolyQ k ℓ)) :
    (minpoly ℚ (alphaZero k ℓ)).natDegree = k + 1 := by
  rw [minpoly_alphaZero_of_irreducible hk hℓ hirr]
  have hlc : (ramanujanVariantPolyQ k ℓ).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (leadingCoeff_ramanujanVariantPolyQ_ne_zero k ℓ)
  rw [natDegree_C_mul hlc, natDegree_ramanujanVariantPolyQ]

/-- If `ramanujanVariantPolyQ k ℓ` is irreducible over `ℚ` (`1 ≤ k`, `1 ≤ ℓ`), then `alphaZero k ℓ`
is irrational. -/
theorem irrational_alphaZero_of_irreducible {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hirr : Irreducible (ramanujanVariantPolyQ k ℓ)) :
    Irrational (alphaZero k ℓ) :=
  irrational_of_two_le_natDegree_minpoly
    (by rw [natDegree_minpoly_alphaZero_of_irreducible hk hℓ hirr]; omega)

private lemma exists_unitCircle_mem_rootSet_of_three_le {k ℓ : ℕ} (hk1 : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hmin_deg : 3 ≤ (minpoly ℚ (alphaZero k ℓ)).natDegree)
    (hsub : ∀ γ ∈ (minpoly ℚ (alphaZero k ℓ)).rootSet ℂ,
      aeval γ (ramanujanVariantPoly k ℓ) = 0) :
    (∀ γ ∈ (minpoly ℚ (alphaZero k ℓ)).rootSet ℂ, γ ≠ (alphaZero k ℓ : ℂ) → ‖γ‖ ≤ 1) ∧
      ∃ γ ∈ (minpoly ℚ (alphaZero k ℓ)).rootSet ℂ, ‖γ‖ = 1 := by
  have halg : IsAlgebraic ℚ (alphaZero k ℓ) := isAlgebraic_alphaZero hk1 hℓ
  have hsep : (minpoly ℚ (alphaZero k ℓ)).Separable :=
    (minpoly.irreducible halg.isIntegral).separable
  have hunit_sep := unit_circle_and_separable_ramanujanVariantPoly hk1 hℓ
  have hα_gt : 1 < alphaZero k ℓ := one_lt_alphaZero hk1 hℓ
  have hα_pos : 0 < alphaZero k ℓ := zero_lt_one.trans hα_gt
  have hbound : ∀ γ ∈ (minpoly ℚ (alphaZero k ℓ)).rootSet ℂ,
      γ ≠ (alphaZero k ℓ : ℂ) → ‖γ‖ ≤ 1 := by
    intro γ hγ hne
    rcases hunit_sep.1 γ (hsub γ hγ) with rfl | rfl | hnorm1
    · exact absurd rfl hne
    · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos]
      exact (inv_lt_one_of_one_lt₀ hα_gt).le
    · exact hnorm1.le
  refine ⟨hbound, ?_⟩
  classical
  have hcard_roots : Fintype.card ((minpoly ℚ (alphaZero k ℓ)).rootSet ℂ) =
      (minpoly ℚ (alphaZero k ℓ)).natDegree :=
    card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  let S : Finset ℂ := {(alphaZero k ℓ : ℂ), (alphaZero k ℓ : ℂ)⁻¹}
  have hS_le : S.card ≤ 2 := Finset.card_le_two
  let T : Finset ℂ := (Finset.univ : Finset ((minpoly ℚ (alphaZero k ℓ)).rootSet ℂ)).map
    ⟨Subtype.val, Subtype.val_injective⟩
  have hT_card : 3 ≤ T.card := by
    rw [Finset.card_map, Finset.card_univ, hcard_roots]
    exact hmin_deg
  have hnot_sub : ¬ T ⊆ S := fun hTS ↦ by
    have := (Finset.card_le_card hTS).trans hS_le
    omega
  obtain ⟨γ, hγT, hγS⟩ := Finset.not_subset.mp hnot_sub
  have hγ_mem : γ ∈ (minpoly ℚ (alphaZero k ℓ)).rootSet ℂ := by
    simpa [T] using hγT
  have hγ_ne1 : γ ≠ (alphaZero k ℓ : ℂ) := fun h ↦ hγS (by simp [S, h])
  have hγ_ne2 : γ ≠ (alphaZero k ℓ : ℂ)⁻¹ := fun h ↦ hγS (by simp [S, h])
  refine ⟨γ, hγ_mem, ?_⟩
  rcases hunit_sep.1 γ (hsub γ hγ_mem) with rfl | rfl | hnorm1
  · exact absurd rfl hγ_ne1
  · exact absurd rfl hγ_ne2
  · exact hnorm1

/-- If `2 ≤ k`, `1 ≤ ℓ`, and `ramanujanVariantPolyQ k ℓ` is irreducible over `ℚ` (for instance,
for odd `k ≥ 3`), then `alphaZero k ℓ` is `IsSalemLike`. -/
theorem isSalemLike_alphaZero_of_irreducible {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ)
    (hirr : Irreducible (ramanujanVariantPolyQ k ℓ)) :
    IsSalemLike (alphaZero k ℓ) := by
  have hk1 : 1 ≤ k := by omega
  have hdeg : 3 ≤ (minpoly ℚ (alphaZero k ℓ)).natDegree := by
    rw [natDegree_minpoly_alphaZero_of_irreducible hk1 hℓ hirr]
    omega
  have hsub : ∀ γ ∈ (minpoly ℚ (alphaZero k ℓ)).rootSet ℂ,
      aeval γ (ramanujanVariantPoly k ℓ) = 0 := by
    intro γ hγ
    have hγ' := aeval_eq_zero_of_mem_rootSet hγ
    rw [minpoly_alphaZero_of_irreducible hk1 hℓ hirr, map_mul, mul_eq_zero] at hγ'
    have hlc : aeval γ (C (ramanujanVariantPolyQ k ℓ).leadingCoeff⁻¹) ≠ 0 := by
      simp [leadingCoeff_ramanujanVariantPolyQ_ne_zero k ℓ]
    have hQ := hγ'.resolve_left hlc
    rw [aeval_def, eval₂_eq_eval_map, map_ramanujanVariantPolyQ_complex, ← eval₂_eq_eval_map] at hQ
    simpa [aeval_def] using hQ
  obtain ⟨hbound, hex⟩ := exists_unitCircle_mem_rootSet_of_three_le hk1 hℓ hdeg hsub
  exact ⟨one_lt_alphaZero hk1 hℓ, isAlgebraic_alphaZero hk1 hℓ, hbound, hex⟩

/-- If `k ≥ 1` is even, `1 ≤ ℓ`, and `ramanujanVariantQuotQ k ℓ` is irreducible over `ℚ`, then
`minpoly ℚ (alphaZero k ℓ)` is the monic normalization of `ramanujanVariantQuotQ k ℓ`. -/
theorem minpoly_alphaZero_of_even_irreducible {k ℓ : ℕ} (hk1 : 1 ≤ k) (hk : Even k) (hℓ : 1 ≤ ℓ)
    (hirr : Irreducible (ramanujanVariantQuotQ k ℓ)) :
    minpoly ℚ (alphaZero k ℓ) =
      C (ramanujanVariantQuotQ k ℓ).leadingCoeff⁻¹ * ramanujanVariantQuotQ k ℓ := by
  have hne := ramanujanVariantQuotQ_ne_zero (ℓ := ℓ) hk
  have hmonic := monic_C_inv_mul_of_ne_zero hne
  have hirr' := irreducible_C_inv_mul hne hirr
  have haeval : aeval (alphaZero k ℓ)
      (C (ramanujanVariantQuotQ k ℓ).leadingCoeff⁻¹ * ramanujanVariantQuotQ k ℓ) = 0 := by
    rw [map_mul, aeval_alphaZero_ramanujanVariantQuotQ_eq_zero hk1 hk hℓ, mul_zero]
  exact (minpoly.eq_of_irreducible_of_monic hirr' haeval hmonic).symm

/-- If `k ≥ 1` is even, `1 ≤ ℓ`, and `ramanujanVariantQuotQ k ℓ` is irreducible over `ℚ`, then
`(minpoly ℚ (alphaZero k ℓ)).natDegree = k`. -/
theorem natDegree_minpoly_alphaZero_of_even_irreducible {k ℓ : ℕ} (hk1 : 1 ≤ k) (hk : Even k)
    (hℓ : 1 ≤ ℓ) (hirr : Irreducible (ramanujanVariantQuotQ k ℓ)) :
    (minpoly ℚ (alphaZero k ℓ)).natDegree = k := by
  rw [minpoly_alphaZero_of_even_irreducible hk1 hk hℓ hirr]
  have hlc : (ramanujanVariantQuotQ k ℓ).leadingCoeff⁻¹ ≠ 0 := by
    rw [leadingCoeff_ramanujanVariantQuotQ hk]
    exact inv_ne_zero (leadingCoeff_ramanujanVariantPolyQ_ne_zero k ℓ)
  rw [natDegree_C_mul hlc, natDegree_ramanujanVariantQuotQ]

/-- If `k ≥ 1` is even, `1 ≤ ℓ`, and `ramanujanVariantQuotQ k ℓ` is irreducible over `ℚ`, then
`alphaZero k ℓ` is irrational. -/
theorem irrational_alphaZero_of_even_irreducible {k ℓ : ℕ} (hk1 : 1 ≤ k) (hk : Even k)
    (hℓ : 1 ≤ ℓ) (hirr : Irreducible (ramanujanVariantQuotQ k ℓ)) :
    Irrational (alphaZero k ℓ) := by
  have hk2 : 2 ≤ k := by
    obtain ⟨m, rfl⟩ := hk
    omega
  exact irrational_of_two_le_natDegree_minpoly
    (by rw [natDegree_minpoly_alphaZero_of_even_irreducible hk1 hk hℓ hirr]; exact hk2)

/-- If `k ≥ 4` is even, `1 ≤ ℓ`, and `ramanujanVariantQuotQ k ℓ` is irreducible over `ℚ`, then
`alphaZero k ℓ` is `IsSalemLike`. -/
theorem isSalemLike_alphaZero_of_even_irreducible {k ℓ : ℕ} (hk : 4 ≤ k) (hke : Even k)
    (hℓ : 1 ≤ ℓ) (hirr : Irreducible (ramanujanVariantQuotQ k ℓ)) :
    IsSalemLike (alphaZero k ℓ) := by
  have hk1 : 1 ≤ k := by omega
  have hdeg : 3 ≤ (minpoly ℚ (alphaZero k ℓ)).natDegree := by
    rw [natDegree_minpoly_alphaZero_of_even_irreducible hk1 hke hℓ hirr]
    omega
  have hsub : ∀ γ ∈ (minpoly ℚ (alphaZero k ℓ)).rootSet ℂ,
      aeval γ (ramanujanVariantPoly k ℓ) = 0 := by
    intro γ hγ
    have hγ' := aeval_eq_zero_of_mem_rootSet hγ
    rw [minpoly_alphaZero_of_even_irreducible hk1 hke hℓ hirr, map_mul, mul_eq_zero] at hγ'
    have hlc : aeval γ (C (ramanujanVariantQuotQ k ℓ).leadingCoeff⁻¹) ≠ 0 := by
      simp [leadingCoeff_ramanujanVariantQuotQ hke, leadingCoeff_ramanujanVariantPolyQ_ne_zero k ℓ]
    have hquot : γ ∈ (ramanujanVariantQuotQ k ℓ).rootSet ℂ :=
      (mem_rootSet_of_ne (ramanujanVariantQuotQ_ne_zero hke)).mpr (hγ'.resolve_left hlc)
    exact ((mem_rootSet_ramanujanVariantQuotQ_iff hk1 hke hℓ).mp hquot).1
  obtain ⟨hbound, hex⟩ := exists_unitCircle_mem_rootSet_of_three_le hk1 hℓ hdeg hsub
  exact ⟨one_lt_alphaZero hk1 hℓ, isAlgebraic_alphaZero hk1 hℓ, hbound, hex⟩

end ConditionalSalemAndIrrationality

end Papers.arxiv_2507_12080
