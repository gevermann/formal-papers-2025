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

public import Papers.arxiv_2507_12080.DiscriminantMahler

import Papers.arxiv_2507_12080.RealZeroBounds
import TauCeti.Algebra.Polynomial.SpecificDegree

/-!
# Unconditional Algebraic and Intended-Domain Witnesses for Variant Ramanujan Polynomials

This module formalizes unconditional concrete witnesses complementing Section 5 of Charan, Meher,
and Pathak (`On_Maji-Sarkar_conjecture.tex`, arXiv:2507.12080):

1. **Rational factorizations and minimal polynomials**: exact `ℚ[X]` factorizations and
   minimal polynomials for `ramanujanVariantPolyQ` at `(1, 1)`, `(3, 1)`, `(3, 2)`, and `(4, 1)`
   (plus the quotient `ramanujanVariantQuotQ 4 1`).
2. **Irreducibility, reducibility, and integrality witnesses**: irreducibility of `R_{1,1}` and
   `R_{3,2}`, reducibility of `R_{3,1}` over `ℚ` (answering Section 5 line 1101 negatively via the
   cyclotomic factor `X ^ 2 + X + 1`), irreducibility of the even-`k` quotient `R_{4,1}(X) / (X+1)`,
   unconditional degree-`4` non-integral `IsSalemLike` witnesses at `(3, 2)` and `(4, 1)`, and
   unconditional irrationality at `(1, 1)`, `(3, 1)`, `(3, 2)`, and `(4, 1)`.
3. **Discriminant sign erratum witness**: proves `discr < 0` and strict negativity of the
   un-normed complex root-difference product `∏_{i < j} (r i - r j)^2` at `(3, 1)`, demonstrating
   why norm bars `‖·‖` are essential at Section 5 lines 1088 and 1092.
4. **Joint intended-domain witnesses**: verifies all main hypotheses simultaneously at `(3, 3)`
   (odd `k`, odd `ℓ ≥ 3`) and `(4, 2)` (even `k`, even `ℓ ≥ 2`).

## Main declarations

* `Papers.arxiv_2507_12080.ramanujanVariantPolyQ_one_one`,
  `Papers.arxiv_2507_12080.irreducible_ramanujanVariantPolyQ_one_one`,
  `Papers.arxiv_2507_12080.minpoly_alphaZero_one_one`,
  `Papers.arxiv_2507_12080.isIntegral_alphaZero_one_one`,
  `Papers.arxiv_2507_12080.irrational_alphaZero_one_one`: `(1, 1)` algebraic-integer witness.
* `Papers.arxiv_2507_12080.ramanujanVariantPolyQ_three_one`,
  `Papers.arxiv_2507_12080.not_irreducible_ramanujanVariantPolyQ_three_one`,
  `Papers.arxiv_2507_12080.minpoly_alphaZero_three_one`,
  `Papers.arxiv_2507_12080.not_isIntegral_alphaZero_three_one`,
  `Papers.arxiv_2507_12080.irrational_alphaZero_three_one`,
  `Papers.arxiv_2507_12080.discr_ramanujanVariantPoly_three_one_lt_zero`,
  `Papers.arxiv_2507_12080.prod_roots_sub_sq_three_one_lt_zero`: `(3, 1)` reducibility,
  non-integrality, and negative discriminant / root-product erratum witnesses.
* `Papers.arxiv_2507_12080.ramanujanVariantPolyQ_four_one`,
  `Papers.arxiv_2507_12080.ramanujanVariantQuotQ_four_one`,
  `Papers.arxiv_2507_12080.irreducible_ramanujanVariantQuotQ_four_one`,
  `Papers.arxiv_2507_12080.minpoly_alphaZero_four_one`,
  `Papers.arxiv_2507_12080.isSalemLike_alphaZero_four_one`,
  `Papers.arxiv_2507_12080.not_isIntegral_alphaZero_four_one`,
  `Papers.arxiv_2507_12080.irrational_alphaZero_four_one`: unconditional even-`k` degree-`4`
  non-integral `IsSalemLike` witness at `(4, 1)`.
* `Papers.arxiv_2507_12080.ramanujanVariantPolyQ_three_two`,
  `Papers.arxiv_2507_12080.irreducible_ramanujanVariantPolyQ_three_two`,
  `Papers.arxiv_2507_12080.minpoly_alphaZero_three_two`,
  `Papers.arxiv_2507_12080.isSalemLike_alphaZero_three_two`,
  `Papers.arxiv_2507_12080.not_isIntegral_alphaZero_three_two`,
  `Papers.arxiv_2507_12080.irrational_alphaZero_three_two`: unconditional odd-`k` degree-`4`
  non-integral `IsSalemLike` witness at `(3, 2)`.
* `Papers.arxiv_2507_12080.witness_joint_three_three`,
  `Papers.arxiv_2507_12080.witness_joint_four_two`: joint intended-domain witnesses at `(3, 3)`
  and `(4, 2)`.

## Source correspondence

* `On_Maji-Sarkar_conjecture.tex`, Section 5 (lines 1085–1104):
  * Lines 1088, 1092 (missing norm bars): `discr_ramanujanVariantPoly_three_one_lt_zero`,
    `prod_roots_sub_sq_three_one_lt_zero`.
  * Lines 1101–1104 (rational irreducibility question, irrationality, Salem-like structure):
    `not_irreducible_ramanujanVariantPolyQ_three_one`,
    `irreducible_ramanujanVariantPolyQ_one_one`, `isIntegral_alphaZero_one_one`,
    `irreducible_ramanujanVariantPolyQ_three_two`, `isSalemLike_alphaZero_three_two`,
    `irreducible_ramanujanVariantQuotQ_four_one`, `isSalemLike_alphaZero_four_one`,
    `not_isIntegral_alphaZero_three_one`, `not_isIntegral_alphaZero_three_two`,
    `not_isIntegral_alphaZero_four_one`, `irrational_alphaZero_one_one`,
    `irrational_alphaZero_three_one`, `irrational_alphaZero_three_two`,
    `irrational_alphaZero_four_one`.
  * Joint non-vacuity across `2 ≤ ℓ`: `witness_joint_three_three`, `witness_joint_four_two`.

## Formalization Notes

* Section 5 lines 1088 and 1092 omit absolute-value bars around
  `\prod_{i < j} (\alpha_i - \alpha_j)^2` before taking `1 / (2k)` powers. At `(3, 1)`, this
  product is strictly negative real (`prod_roots_sub_sq_three_one_lt_zero`), so norm bars `‖·‖`
  (repaired in `DiscriminantMahler`) are essential.
* Section 5 line 1101 asks whether `R_{k,\ell}` is irreducible over `ℚ` when `k` is odd;
  `not_irreducible_ramanujanVariantPolyQ_three_one` shows `R_{3,1}` is reducible due to
  `X ^ 2 + X + 1`.
-/

@[expose] public section

namespace Papers.arxiv_2507_12080

open Finset Polynomial

section ConcreteWitnesses

private lemma bernoulli_four_q : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]

private lemma bernoulli_six_q : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one,
    bernoulli_two, bernoulli_four_q, bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide)] at h
  norm_num [Nat.choose] at h; linarith

private lemma bernoulli_eight_q : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one,
    bernoulli_two, bernoulli_four_q, bernoulli_six_q,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by decide)] at h
  norm_num [Nat.choose] at h; linarith

private lemma bernoulli_ten_q : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one,
    bernoulli_two, bernoulli_four_q, bernoulli_six_q, bernoulli_eight_q,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by decide),
    bernoulli_eq_zero_of_odd (by decide : Odd 9) (by decide)] at h
  norm_num [Nat.choose] at h; linarith

private lemma map_rat_inj : Function.Injective (algebraMap ℚ ℝ) := Rat.cast_injective

private lemma not_isIntegral_of_minpoly_coeff_den_ne_one {x : ℝ} {j : ℕ}
    (hden : ((minpoly ℚ x).coeff j).den ≠ 1) : ¬ IsIntegral ℤ x := by
  intro hint
  have h := congrArg (fun p : ℚ[X] ↦ (p.coeff j).den)
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint)
  rw [coeff_map, eq_intCast, Rat.den_intCast] at h
  exact hden h

/-- Explicit factorization `ramanujanVariantPolyQ 1 1 = C (-1 / 720) * (X ^ 2 - C 5 * X + 1)`.
-/
theorem ramanujanVariantPolyQ_one_one :
    ramanujanVariantPolyQ 1 1 = C (-1 / 720 : ℚ) * (X ^ 2 - C 5 * X + 1) := by
  refine Polynomial.map_injective (algebraMap ℚ ℝ) map_rat_inj ?_
  rw [map_ramanujanVariantPolyQ_real, ramanujanVariantPoly_one_one]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, eq_ratCast]
  norm_num

private lemma irreducible_quad_one_one : Irreducible (X ^ 2 - C 5 * X + 1 : ℚ[X]) := by
  have hdeg : (X ^ 2 - C 5 * X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun q hq ↦ ?_
  have heval : q ^ 2 - 5 * q + 1 = 0 := by simpa [IsRoot.def] using hq
  have hsq : IsSquare (21 : ℚ) := ⟨2 * q - 5, by linear_combination -4 * heval⟩
  rw [show (21 : ℚ) = ((21 : ℕ) : ℚ) by norm_num, Rat.isSquare_natCast_iff] at hsq
  obtain ⟨m, hm⟩ := hsq
  have hm5 : m < 5 := by nlinarith
  interval_cases m <;> norm_num at hm

/-- `ramanujanVariantPolyQ 1 1` is irreducible over `ℚ`. -/
theorem irreducible_ramanujanVariantPolyQ_one_one :
    Irreducible (ramanujanVariantPolyQ 1 1) := by
  rw [ramanujanVariantPolyQ_one_one]
  have hu : IsUnit (C (-1 / 720 : ℚ)) := isUnit_C.mpr (by norm_num)
  have hass : Associated (X ^ 2 - C 5 * X + 1 : ℚ[X])
      (C (-1 / 720 : ℚ) * (X ^ 2 - C 5 * X + 1)) := ⟨hu.unit, mul_comm _ _⟩
  exact hass.irreducible_iff.mp irreducible_quad_one_one

/-- Exact rational minimal polynomial `minpoly ℚ (alphaZero 1 1) = X ^ 2 - C 5 * X + 1`. -/
theorem minpoly_alphaZero_one_one :
    minpoly ℚ (alphaZero 1 1) = X ^ 2 - C 5 * X + 1 := by
  have hmonic : (X ^ 2 - C 5 * X + 1 : ℚ[X]).Monic := by monicity!
  have haeval : aeval (alphaZero 1 1) (X ^ 2 - C 5 * X + 1 : ℚ[X]) = 0 := by
    simp only [map_add, map_sub, map_pow, map_mul, aeval_X, map_ofNat, map_one]
    have hsq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
    rw [alphaZero_one_one]
    linear_combination hsq / 4
  exact (minpoly.eq_of_irreducible_of_monic irreducible_quad_one_one haeval hmonic).symm

/-- The root `alphaZero 1 1` is an algebraic integer (`IsIntegral ℤ`). -/
theorem isIntegral_alphaZero_one_one : IsIntegral ℤ (alphaZero 1 1) := by
  refine ⟨X ^ 2 - C 5 * X + 1, by monicity!, ?_⟩
  rw [eval₂_add, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, eval₂_X, eval₂_one,
    alphaZero_one_one]
  have hsq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  norm_num
  linear_combination hsq / 4

/-- Unconditional irrationality of `alphaZero 1 1`. -/
theorem irrational_alphaZero_one_one : Irrational (alphaZero 1 1) :=
  irrational_alphaZero_of_irreducible le_rfl le_rfl irreducible_ramanujanVariantPolyQ_one_one

/-- Explicit factorization
`ramanujanVariantPolyQ 3 1 = C (-1 / 3628800) * ((X ^ 2 + X + 1) * (C 3 * X ^ 2 - C 13 * X + C 3))`.
-/
theorem ramanujanVariantPolyQ_three_one :
    ramanujanVariantPolyQ 3 1 =
      C (-1 / 3628800 : ℚ) * ((X ^ 2 + X + 1) * (C 3 * X ^ 2 - C 13 * X + C 3)) := by
  refine Polynomial.map_injective (algebraMap ℚ ℝ) map_rat_inj ?_
  rw [map_ramanujanVariantPolyQ_real, ramanujanVariantPoly_three_one]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, eq_ratCast]
  norm_num

/-- Concrete counterexample showing `ramanujanVariantPolyQ 3 1` is reducible over `ℚ` due to
its cyclotomic factor `X ^ 2 + X + 1`. -/
theorem not_irreducible_ramanujanVariantPolyQ_three_one :
    ¬ Irreducible (ramanujanVariantPolyQ 3 1) := by
  intro hirr
  rw [ramanujanVariantPolyQ_three_one] at hirr
  have hd1 : (C (-1 / 3628800 : ℚ) * (X ^ 2 + X + 1)).natDegree = 2 := by
    rw [natDegree_C_mul (by norm_num)]; compute_degree!
  have hd2 : (C 3 * X ^ 2 - C 13 * X + C 3 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hmul :
      C (-1 / 3628800 : ℚ) * ((X ^ 2 + X + 1) * (C 3 * X ^ 2 - C 13 * X + C 3)) =
        (C (-1 / 3628800 : ℚ) * (X ^ 2 + X + 1)) * (C 3 * X ^ 2 - C 13 * X + C 3) := by ring
  rw [hmul] at hirr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu <;>
    · have h0 := natDegree_eq_zero_of_isUnit hu; omega

private lemma irreducible_quad_three_one :
    Irreducible (X ^ 2 - C (13 / 3 : ℚ) * X + 1 : ℚ[X]) := by
  have hdeg : (X ^ 2 - C (13 / 3 : ℚ) * X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun q hq ↦ ?_
  have heval : q ^ 2 - (13 / 3 : ℚ) * q + 1 = 0 := by simpa [IsRoot.def] using hq
  have hsq : IsSquare (133 : ℚ) := ⟨6 * q - 13, by linear_combination -36 * heval⟩
  rw [show (133 : ℚ) = ((133 : ℕ) : ℚ) by norm_num, Rat.isSquare_natCast_iff] at hsq
  obtain ⟨m, hm⟩ := hsq
  have hm12 : m < 12 := by nlinarith
  interval_cases m <;> norm_num at hm

/-- Exact rational minimal polynomial
`minpoly ℚ (alphaZero 3 1) = X ^ 2 - C (13 / 3) * X + 1`. -/
theorem minpoly_alphaZero_three_one :
    minpoly ℚ (alphaZero 3 1) = X ^ 2 - C (13 / 3 : ℚ) * X + 1 := by
  have hmonic : (X ^ 2 - C (13 / 3 : ℚ) * X + 1 : ℚ[X]).Monic := by monicity!
  have haeval : aeval (alphaZero 3 1) (X ^ 2 - C (13 / 3 : ℚ) * X + 1 : ℚ[X]) = 0 := by
    simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_one, eq_ratCast]
    have hsq : Real.sqrt 133 ^ 2 = 133 := Real.sq_sqrt (by norm_num)
    rw [alphaZero_three_one]; push_cast; linear_combination hsq / 36
  exact (minpoly.eq_of_irreducible_of_monic irreducible_quad_three_one haeval hmonic).symm

/-- Concrete witness that `alphaZero 3 1` is not an algebraic integer. -/
theorem not_isIntegral_alphaZero_three_one : ¬ IsIntegral ℤ (alphaZero 3 1) := by
  refine not_isIntegral_of_minpoly_coeff_den_ne_one (j := 1) ?_
  rw [minpoly_alphaZero_three_one]
  norm_num [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_one]

/-- Unconditional irrationality of `alphaZero 3 1`. -/
theorem irrational_alphaZero_three_one : Irrational (alphaZero 3 1) := by
  rintro ⟨q, hq⟩
  have hmin : minpoly ℚ (alphaZero 3 1) = X - C q :=
    (minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C q)
      (by simp [← hq]) (monic_X_sub_C q)).symm
  have hdeg := congrArg Polynomial.natDegree hmin
  rw [minpoly_alphaZero_three_one, natDegree_X_sub_C] at hdeg
  have hdeg2 : (X ^ 2 - C (13 / 3 : ℚ) * X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  omega

/-- The discriminant of `ramanujanVariantPoly 3 1` is strictly negative. -/
theorem discr_ramanujanVariantPoly_three_one_lt_zero :
    (ramanujanVariantPoly 3 1).discr < 0 := by
  have hc13 : C (13 : ℝ) = C 3 * C (13 / 3 : ℝ) := by rw [← C_mul]; norm_num
  have hc3 : C (-1 / 3628800 : ℝ) * C 3 = C (-1 / 1209600 : ℝ) := by rw [← C_mul]; norm_num
  have hfac : ramanujanVariantPoly 3 1 =
      C (-1 / 1209600 : ℝ) * ((X ^ 2 + X + 1) * (X ^ 2 - C (13 / 3 : ℝ) * X + 1)) := by
    rw [ramanujanVariantPoly_three_one, hc13]
    calc C (-1 / 3628800 : ℝ) *
            ((X ^ 2 + X + 1) * (C 3 * X ^ 2 - C 3 * C (13 / 3 : ℝ) * X + C 3))
        = (C (-1 / 3628800 : ℝ) * C 3) *
            ((X ^ 2 + X + 1) * (X ^ 2 - C (13 / 3 : ℝ) * X + 1)) := by ring
      _ = _ := by rw [hc3]
  let f : ℝ[X] := X ^ 2 + X + 1
  let g : ℝ[X] := X ^ 2 - C (13 / 3 : ℝ) * X + 1
  have hf_mon : f.Monic := by dsimp [f]; monicity!
  have hg_mon : g.Monic := by dsimp [g]; monicity!
  have hf_deg2 : f.degree = 2 := by dsimp [f]; compute_degree!
  have hg_deg2 : g.degree = 2 := by dsimp [g]; compute_degree!
  have hfg_deg : (f * g).natDegree = 4 := by
    rw [hf_mon.natDegree_mul' hg_mon.ne_zero]
    have hfd : f.natDegree = 2 := by dsimp [f]; compute_degree!
    have hgd : g.natDegree = 2 := by dsimp [g]; compute_degree!
    omega
  have hf_discr : f.discr = -3 := by
    rw [discr_eq_discrim_of_degree_eq_two hf_deg2, discrim]
    simp [f, coeff_X_pow, coeff_X, coeff_one]; norm_num
  have hg_discr : g.discr = 133 / 9 := by
    rw [discr_eq_discrim_of_degree_eq_two hg_deg2, discrim]
    simp [g, coeff_X_pow, coeff_X, coeff_one]; norm_num
  have hsep : (f * g).Separable := by
    have hsep_full := separable_ramanujanVariantPoly (k := 3) (ℓ := 1) (by decide) le_rfl
    rw [hfac] at hsep_full
    exact hsep_full.of_dvd ⟨C (-1 / 1209600 : ℝ), by ring⟩
  have hres_ne : f.resultant g ≠ 0 := fun hres0 ↦ by
    have hmul_discr := hf_mon.discr_mul hg_mon
    rw [hres0, zero_pow two_ne_zero, mul_zero] at hmul_discr
    exact (discr_ne_zero_iff (hf_mon.mul hg_mon).ne_zero).mpr hsep hmul_discr
  have hfg_discr : (f * g).discr < 0 := by
    rw [hf_mon.discr_mul hg_mon, hf_discr, hg_discr]
    have hres_pos : 0 < (f.resultant g) ^ 2 := sq_pos_of_ne_zero hres_ne
    nlinarith
  rw [hfac, TauCeti.discr_C_mul _ (by norm_num), hfg_deg]
  exact mul_neg_of_pos_of_neg (by norm_num) hfg_discr

/-- Concrete erratum witness showing why norm bars are needed around the discriminant
root-difference product: at `(k, ℓ) = (3, 1)`, the un-normed product
`∏_{i < j} (r i - r j) ^ 2` for any complex root enumeration `r` of `ramanujanVariantPoly 3 1`
is a strictly negative real number. -/
theorem prod_roots_sub_sq_three_one_lt_zero {r : Fin 4 → ℂ}
    (hr : IsRootEnumeration (ramanujanVariantPoly 3 1) r) :
    (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2).im = 0 ∧
      (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2).re < 0 := by
  have hdiscr := discr_ramanujanVariantPoly_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hr
  have hdeg_map :
      ((ramanujanVariantPoly 3 1).map (algebraMap ℝ ℂ)).natDegree =
        (ramanujanVariantPoly 3 1).natDegree :=
    natDegree_map_eq_of_injective Complex.ofReal_injective _
  rw [discr_map_of_natDegree_eq (algebraMap ℝ ℂ) hdeg_map] at hdiscr
  change ((ramanujanVariantPoly 3 1).discr : ℂ) = _ at hdiscr
  have hlc : (ramanujanVariantPoly 3 1).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ramanujanVariantPoly_ne_zero 3 1)
  have hpow_pos : 0 < (ramanujanVariantPoly 3 1).leadingCoeff ^ (2 * 3) := by
    rw [show 2 * 3 = 3 * 2 by ring, pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero 3 hlc)
  have hprod_eq :
      ∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2 =
        ((((ramanujanVariantPoly 3 1).leadingCoeff ^ (2 * 3))⁻¹ *
          (ramanujanVariantPoly 3 1).discr : ℝ) : ℂ) := by
    have hpow_c_ne : (((ramanujanVariantPoly 3 1).leadingCoeff : ℂ) ^ (2 * 3)) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hlc)
    apply mul_left_cancel₀ hpow_c_ne
    rw [← hdiscr]; push_cast; rw [← mul_assoc, mul_inv_cancel₀ hpow_c_ne, one_mul]
  rw [hprod_eq, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, mul_neg_of_pos_of_neg (inv_pos.mpr hpow_pos)
    discr_ramanujanVariantPoly_three_one_lt_zero⟩

/-- Explicit factorization of `ramanujanVariantPolyQ 4 1` as
`C (1 / 479001600) * ((X + 1) * (C 10 * X ^ 4 - C 43 * X ^ 3 + C 21 * X ^ 2 - C 43 * X + C 10))`.
-/
theorem ramanujanVariantPolyQ_four_one :
    ramanujanVariantPolyQ 4 1 =
      C (1 / 479001600 : ℚ) *
        ((X + 1) * (C 10 * X ^ 4 - C 43 * X ^ 3 + C 21 * X ^ 2 - C 43 * X + C 10)) := by
  rw [ramanujanVariantPolyQ_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [bernoulli_zero, bernoulli_two, bernoulli_four_q, bernoulli_six_q, bernoulli_eight_q,
    bernoulli_ten_q, Nat.factorial]
  simp only [← neg_mul]
  have h0 : C (1 / 47900160 : ℚ) = C (1 / 479001600 : ℚ) * C 10 := by rw [← C_mul]; norm_num
  have h1 : -C (1 / 14515200 : ℚ) = C (1 / 479001600 : ℚ) * (C 10 - C 43) := by
    rw [← C_sub, ← C_mul]; norm_num
  have h2 : -C (1 / 21772800 : ℚ) = C (1 / 479001600 : ℚ) * (C 21 - C 43) := by
    rw [← C_sub, ← C_mul]; norm_num
  rw [h0, h1, h2]; ring

/-- Explicit rational quotient at `(k, ℓ) = (4, 1)` factoring out `X + 1` from
`ramanujanVariantPolyQ 4 1`. -/
theorem ramanujanVariantQuotQ_four_one :
    ramanujanVariantQuotQ 4 1 =
      C (1 / 479001600 : ℚ) * (C 10 * X ^ 4 - C 43 * X ^ 3 + C 21 * X ^ 2 - C 43 * X + C 10) := by
  have hmul := mul_ramanujanVariantQuotQ (k := 4) (ℓ := 1) (by decide)
  rw [pow_one, C_neg, C_1, sub_neg_eq_add, ramanujanVariantPolyQ_four_one] at hmul
  have hlin : (X + 1 : ℚ[X]) ≠ 0 := by intro h; simpa using congrArg (eval 0) h
  exact mul_left_cancel₀ hlin (by rw [hmul]; ring)

private lemma mod13_eval_ne_zero :
    ∀ x : ZMod 13, x ^ 4 + 10 * x ^ 3 + 6 * x ^ 2 + 10 * x + 1 ≠ 0 := by decide

private lemma mod13_rem_ne_zero :
    ∀ a b : ZMod 13,
      10 - (a * (6 - b - a * (10 - a)) + b * (10 - a)) ≠ 0 ∨
        1 - b * (6 - b - a * (10 - a)) ≠ 0 := by decide

private lemma mod13_ten_ne_zero : (10 : ZMod 13) ≠ 0 := by decide

private lemma mod13_10_cast : Int.castRingHom (ZMod 13) 10 = 10 := by decide

private lemma mod13_43_cast : Int.castRingHom (ZMod 13) 43 = -(10 * 10) := by decide

private lemma mod13_21_cast : Int.castRingHom (ZMod 13) 21 = 10 * 6 := by decide

private lemma irreducible_quartic_four_one_zmod13 :
    Irreducible ((C 10 * X ^ 4 - C 43 * X ^ 3 + C 21 * X ^ 2 - C 43 * X + C 10 : ℤ[X]).map
      (Int.castRingHom (ZMod 13))) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  let P₁₃ : (ZMod 13)[X] := X ^ 4 + C 10 * X ^ 3 + C 6 * X ^ 2 + C 10 * X + 1
  have hmap : (C 10 * X ^ 4 - C 43 * X ^ 3 + C 21 * X ^ 2 - C 43 * X + C 10 : ℤ[X]).map
      (Int.castRingHom (ZMod 13)) = C 10 * P₁₃ := by
    rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X,
      mod13_10_cast, mod13_43_cast, mod13_21_cast]
    simp only [P₁₃, map_neg, map_mul]; ring
  have hmon : P₁₃.Monic := by dsimp [P₁₃]; monicity!
  have hdeg : P₁₃.natDegree = 4 := by dsimp [P₁₃]; compute_degree!
  have hroot : ∀ x : ZMod 13, ¬ P₁₃.IsRoot x := fun x hx ↦ by
    simp only [P₁₃, IsRoot.def, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one] at hx
    exact mod13_eval_ne_zero x hx
  have hquad : ∀ u v : ZMod 13, ¬ X ^ 2 + C u * X + C v ∣ P₁₃ := by
    intro u v hdvd
    let p : ZMod 13 := 10 - u
    let q : ZMod 13 := 6 - v - u * p
    let c₁ : ZMod 13 := 10 - (u * q + v * p)
    let c₀ : ZMod 13 := 1 - v * q
    have hid : P₁₃ = (X ^ 2 + C u * X + C v) * (X ^ 2 + C p * X + C q) +
        (C c₁ * X + C c₀) := by
      dsimp only [P₁₃, p, q, c₁, c₀]; simp only [map_sub, map_add, map_mul, map_ofNat, map_one]
      ring
    have hrem_dvd : X ^ 2 + C u * X + C v ∣ C c₁ * X + C c₀ := by
      have hd := dvd_sub hdvd (dvd_mul_right (X ^ 2 + C u * X + C v) (X ^ 2 + C p * X + C q))
      rwa [hid, add_sub_cancel_left] at hd
    have hqmon : (X ^ 2 + C u * X + C v : (ZMod 13)[X]).Monic := by monicity!
    have hqdeg : (X ^ 2 + C u * X + C v : (ZMod 13)[X]).natDegree = 2 := by compute_degree!
    have hrdeg : (C c₁ * X + C c₀ : (ZMod 13)[X]).natDegree ≤ 1 := by compute_degree
    have hzero : C c₁ * X + C c₀ = 0 := by
      by_contra hne; exact hqmon.not_dvd_of_natDegree_lt hne (by omega) hrem_dvd
    have hc1 : c₁ = 0 := by
      simpa [coeff_add, coeff_C_mul_X, coeff_C] using
        congrArg (fun g : (ZMod 13)[X] ↦ g.coeff 1) hzero
    have hc0 : c₀ = 0 := by
      simpa [coeff_add, coeff_C_mul_X, coeff_C] using
        congrArg (fun g : (ZMod 13)[X] ↦ g.coeff 0) hzero
    rcases mod13_rem_ne_zero u v with h1 | h0
    · exact h1 hc1
    · exact h0 hc0
  have hirrP : Irreducible P₁₃ :=
    hmon.irreducible_of_degree_le_five_of_not_isRoot_of_not_quadratic_dvd
      (by rw [hdeg]; decide) hroot hquad
  rw [hmap]
  have hu : IsUnit (C (10 : ZMod 13)) := isUnit_C.mpr mod13_ten_ne_zero.isUnit
  exact (Associated.irreducible_iff ⟨hu.unit, mul_comm _ _⟩).mp hirrP

private lemma quartic_four_one_isPrimitive :
    (C 10 * X ^ 4 - C 43 * X ^ 3 + C 21 * X ^ 2 - C 43 * X + C 10 : ℤ[X]).IsPrimitive := by
  let Q : ℤ[X] := C 10 * X ^ 4 - C 43 * X ^ 3 + C 21 * X ^ 2 - C 43 * X + C 10
  change Q.IsPrimitive; rw [isPrimitive_iff_isUnit_of_C_dvd]; rintro r ⟨p, hp⟩
  have hr4 : r ∣ (10 : ℤ) := ⟨p.coeff 4, by
    simpa [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_X] using congrArg (·.coeff 4) hp⟩
  have hr3 : r ∣ (-43 : ℤ) := ⟨p.coeff 3, by
    simpa [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_X] using congrArg (·.coeff 3) hp⟩
  have hnat : r.natAbs ∣ Nat.gcd 10 43 :=
    Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hr4) (by simpa using Int.natAbs_dvd_natAbs.mpr hr3)
  rw [show Nat.gcd 10 43 = 1 by decide] at hnat
  exact Int.isUnit_iff_natAbs_eq.mpr (Nat.eq_one_of_dvd_one hnat)

private lemma irreducible_quartic_four_one_int :
    Irreducible (C 10 * X ^ 4 - C 43 * X ^ 3 + C 21 * X ^ 2 - C 43 * X + C 10 : ℤ[X]) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  let Q : ℤ[X] := C 10 * X ^ 4 - C 43 * X ^ 3 + C 21 * X ^ 2 - C 43 * X + C 10
  have hdegQ : Q.natDegree = 4 := by dsimp [Q]; compute_degree!
  have hlcQ : Q.leadingCoeff = 10 := by
    rw [leadingCoeff, hdegQ]; dsimp [Q]; simp [coeff_X_pow, coeff_X]
  have hprimQ := isPrimitive_iff_isUnit_of_C_dvd.mp quartic_four_one_isPrimitive
  have hnot_unit : ¬ IsUnit Q := fun hu ↦ by have h0 := natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hnot_unit, fun A B hAB ↦ ?_⟩
  have hAB' : Q = A * B := hAB
  have hirr13 : Irreducible (Q.map (Int.castRingHom (ZMod 13))) :=
    irreducible_quartic_four_one_zmod13
  have hmap : Q.map (Int.castRingHom (ZMod 13)) =
      A.map (Int.castRingHom (ZMod 13)) * B.map (Int.castRingHom (ZMod 13)) := by
    rw [hAB', Polynomial.map_mul]
  have hlc_mul : A.leadingCoeff * B.leadingCoeff = 10 := by rw [← leadingCoeff_mul, ← hAB', hlcQ]
  have hlcA13 : (Int.castRingHom (ZMod 13)) A.leadingCoeff ≠ 0 := fun h0 ↦ by
    have hdvd : (13 : ℤ) ∣ A.leadingCoeff := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have h13 : (13 : ℤ) ∣ 10 := hlc_mul ▸ dvd_mul_of_dvd_left hdvd B.leadingCoeff; omega
  have hlcB13 : (Int.castRingHom (ZMod 13)) B.leadingCoeff ≠ 0 := fun h0 ↦ by
    have hdvd : (13 : ℤ) ∣ B.leadingCoeff := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have h13 : (13 : ℤ) ∣ 10 := hlc_mul ▸ dvd_mul_of_dvd_right hdvd A.leadingCoeff; omega
  rcases hirr13.isUnit_or_isUnit hmap with huA | huB
  · left
    have hA0 : A.natDegree = 0 := by
      rw [← natDegree_map_of_leadingCoeff_ne_zero _ hlcA13]; exact natDegree_eq_zero_of_isUnit huA
    obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp hA0
    exact isUnit_C.mpr (hprimQ a ⟨B, hAB'⟩)
  · right
    have hB0 : B.natDegree = 0 := by
      rw [← natDegree_map_of_leadingCoeff_ne_zero _ hlcB13]; exact natDegree_eq_zero_of_isUnit huB
    obtain ⟨b, rfl⟩ := Polynomial.natDegree_eq_zero.mp hB0
    exact isUnit_C.mpr (hprimQ b ⟨A, hAB'.trans (mul_comm A (C b))⟩)

/-- Unconditional irreducibility of `ramanujanVariantQuotQ 4 1` over `ℚ`. -/
theorem irreducible_ramanujanVariantQuotQ_four_one :
    Irreducible (ramanujanVariantQuotQ 4 1) := by
  let Q : ℤ[X] := C 10 * X ^ 4 - C 43 * X ^ 3 + C 21 * X ^ 2 - C 43 * X + C 10
  have hirrQ : Irreducible (Q.map (algebraMap ℤ ℚ)) :=
    quartic_four_one_isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp
      irreducible_quartic_four_one_int
  have hmapQ : Q.map (algebraMap ℤ ℚ) =
      C 10 * X ^ 4 - C 43 * X ^ 3 + C 21 * X ^ 2 - C 43 * X + C 10 := by
    dsimp only [Q]
    rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X]
    norm_num
  rw [hmapQ] at hirrQ
  rw [ramanujanVariantQuotQ_four_one]
  have hu : IsUnit (C (1 / 479001600 : ℚ)) := isUnit_C.mpr (by norm_num)
  exact (Associated.irreducible_iff ⟨hu.unit, mul_comm _ _⟩).mp hirrQ

/-- Exact rational minimal polynomial of `alphaZero 4 1` (degree `4`, non-integral coefficients).
-/
theorem minpoly_alphaZero_four_one :
    minpoly ℚ (alphaZero 4 1) =
      X ^ 4 - C (43 / 10 : ℚ) * X ^ 3 + C (21 / 10 : ℚ) * X ^ 2 - C (43 / 10 : ℚ) * X + 1 := by
  have hmin := minpoly_alphaZero_of_even_irreducible (k := 4) (ℓ := 1)
    (by decide) (by decide) le_rfl irreducible_ramanujanVariantQuotQ_four_one
  rw [hmin, ramanujanVariantQuotQ_four_one]
  have hlc : (C (1 / 479001600 : ℚ) *
      (C 10 * X ^ 4 - C 43 * X ^ 3 + C 21 * X ^ 2 - C 43 * X + C 10)).leadingCoeff =
      1 / 47900160 := by
    have hdeg : (C (1 / 479001600 : ℚ) *
        (C 10 * X ^ 4 - C 43 * X ^ 3 + C 21 * X ^ 2 - C 43 * X + C 10)).natDegree = 4 := by
      compute_degree!
    rw [leadingCoeff, hdeg]; simp [coeff_C_mul, coeff_X_pow]; norm_num
  rw [hlc]
  have hcinv : C (1 / 47900160 : ℚ)⁻¹ * C (1 / 479001600 : ℚ) = C (1 / 10 : ℚ) := by
    rw [← C_mul]; norm_num
  have h1 : C (1 / 10 : ℚ) * C (10 : ℚ) = 1 := by rw [← C_mul]; norm_num
  have h2 : C (1 / 10 : ℚ) * C (43 : ℚ) = C (43 / 10 : ℚ) := by rw [← C_mul]; norm_num
  have h3 : C (1 / 10 : ℚ) * C (21 : ℚ) = C (21 / 10 : ℚ) := by rw [← C_mul]; norm_num
  calc C (1 / 47900160 : ℚ)⁻¹ * (C (1 / 479001600 : ℚ) *
        (C 10 * X ^ 4 - C 43 * X ^ 3 + C 21 * X ^ 2 - C 43 * X + C 10))
      = (C (1 / 10 : ℚ) * C 10) * X ^ 4 - (C (1 / 10 : ℚ) * C 43) * X ^ 3 +
          (C (1 / 10 : ℚ) * C 21) * X ^ 2 - (C (1 / 10 : ℚ) * C 43) * X +
          (C (1 / 10 : ℚ) * C 10) := by rw [← mul_assoc, hcinv]; ring
    _ = _ := by rw [h1, h2, h3, one_mul]

/-- Unconditional degree-`4` non-integral Salem-like witness: `alphaZero 4 1` satisfies
`IsSalemLike`. -/
theorem isSalemLike_alphaZero_four_one : IsSalemLike (alphaZero 4 1) :=
  isSalemLike_alphaZero_of_even_irreducible (k := 4) (ℓ := 1)
    (by decide) (by decide) le_rfl irreducible_ramanujanVariantQuotQ_four_one

/-- Unconditional witness that `alphaZero 4 1` is not an algebraic integer. -/
theorem not_isIntegral_alphaZero_four_one : ¬ IsIntegral ℤ (alphaZero 4 1) := by
  refine not_isIntegral_of_minpoly_coeff_den_ne_one (j := 3) ?_
  rw [minpoly_alphaZero_four_one]
  norm_num [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]

/-- Unconditional irrationality of `alphaZero 4 1`. -/
theorem irrational_alphaZero_four_one : Irrational (alphaZero 4 1) :=
  irrational_alphaZero_of_even_irreducible (k := 4) (ℓ := 1)
    (by decide) (by decide) le_rfl irreducible_ramanujanVariantQuotQ_four_one

/-- Explicit rational formula for `ramanujanVariantPolyQ 3 2`:
`C (1 / 13168189440000) * (C 9 * X ^ 4 - C 100 * X ^ 3 + C 49 * X ^ 2 - C 100 * X + C 9)`. -/
theorem ramanujanVariantPolyQ_three_two :
    ramanujanVariantPolyQ 3 2 =
      C (1 / 13168189440000 : ℚ) *
        (C 9 * X ^ 4 - C 100 * X ^ 3 + C 49 * X ^ 2 - C 100 * X + C 9) := by
  rw [ramanujanVariantPolyQ_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [bernoulli_zero, bernoulli_two, bernoulli_four_q, bernoulli_six_q, bernoulli_eight_q,
    Nat.factorial]
  have h0 : C (1 / 1463132160000 : ℚ) = C (1 / 13168189440000 : ℚ) * C 9 := by
    rw [← C_mul]; norm_num
  have h1 : -C (1 / 131681894400 : ℚ) = C (1 / 13168189440000 : ℚ) * (-C 100) := by
    rw [mul_neg, ← C_mul, neg_inj]; norm_num
  have h2 : C (1 / 268738560000 : ℚ) = C (1 / 13168189440000 : ℚ) * C 49 := by
    rw [← C_mul]; norm_num
  simp only [← neg_mul]
  rw [h0, h1, h2]
  ring

private lemma mod11_eval_ne_zero :
    ∀ x : ZMod 11, x ^ 4 + 6 * x ^ 3 + 3 * x ^ 2 + 6 * x + 1 ≠ 0 := by decide

private lemma mod11_rem_ne_zero :
    ∀ u v : ZMod 11,
      6 - (u * (3 - v - u * (6 - u)) + v * (6 - u)) ≠ 0 ∨
        1 - v * (3 - v - u * (6 - u)) ≠ 0 := by decide

private lemma mod11_nine_ne_zero : (9 : ZMod 11) ≠ 0 := by decide

private lemma mod11_9_cast : Int.castRingHom (ZMod 11) 9 = 9 := by decide

private lemma mod11_100_cast : Int.castRingHom (ZMod 11) 100 = -(9 * 6) := by decide

private lemma mod11_49_cast : Int.castRingHom (ZMod 11) 49 = 9 * 3 := by decide

private lemma irreducible_quartic_three_two_zmod11 :
    Irreducible ((C 9 * X ^ 4 - C 100 * X ^ 3 + C 49 * X ^ 2 - C 100 * X + C 9 : ℤ[X]).map
      (Int.castRingHom (ZMod 11))) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P₁₁ : (ZMod 11)[X] := X ^ 4 + C 6 * X ^ 3 + C 3 * X ^ 2 + C 6 * X + 1
  have hmap : (C 9 * X ^ 4 - C 100 * X ^ 3 + C 49 * X ^ 2 - C 100 * X + C 9 : ℤ[X]).map
      (Int.castRingHom (ZMod 11)) = C 9 * P₁₁ := by
    rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X,
      mod11_9_cast, mod11_100_cast, mod11_49_cast]
    simp only [P₁₁, map_neg, map_mul]; ring
  have hmon : P₁₁.Monic := by dsimp [P₁₁]; monicity!
  have hdeg : P₁₁.natDegree = 4 := by dsimp [P₁₁]; compute_degree!
  have hroot : ∀ x : ZMod 11, ¬ P₁₁.IsRoot x := fun x hx ↦ by
    simp only [P₁₁, IsRoot.def, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one] at hx
    exact mod11_eval_ne_zero x hx
  have hquad : ∀ u v : ZMod 11, ¬ X ^ 2 + C u * X + C v ∣ P₁₁ := by
    intro u v hdvd
    let p : ZMod 11 := 6 - u
    let q : ZMod 11 := 3 - v - u * p
    let c₁ : ZMod 11 := 6 - (u * q + v * p)
    let c₀ : ZMod 11 := 1 - v * q
    have hid : P₁₁ = (X ^ 2 + C u * X + C v) * (X ^ 2 + C p * X + C q) +
        (C c₁ * X + C c₀) := by
      dsimp only [P₁₁, p, q, c₁, c₀]; simp only [map_sub, map_add, map_mul, map_ofNat, map_one]
      ring
    have hrem_dvd : X ^ 2 + C u * X + C v ∣ C c₁ * X + C c₀ := by
      have hd := dvd_sub hdvd (dvd_mul_right (X ^ 2 + C u * X + C v) (X ^ 2 + C p * X + C q))
      rwa [hid, add_sub_cancel_left] at hd
    have hqmon : (X ^ 2 + C u * X + C v : (ZMod 11)[X]).Monic := by monicity!
    have hqdeg : (X ^ 2 + C u * X + C v : (ZMod 11)[X]).natDegree = 2 := by compute_degree!
    have hrdeg : (C c₁ * X + C c₀ : (ZMod 11)[X]).natDegree ≤ 1 := by compute_degree
    have hzero : C c₁ * X + C c₀ = 0 := by
      by_contra hne; exact hqmon.not_dvd_of_natDegree_lt hne (by omega) hrem_dvd
    have hc1 : c₁ = 0 := by
      simpa [coeff_add, coeff_C_mul_X, coeff_C] using
        congrArg (fun g : (ZMod 11)[X] ↦ g.coeff 1) hzero
    have hc0 : c₀ = 0 := by
      simpa [coeff_add, coeff_C_mul_X, coeff_C] using
        congrArg (fun g : (ZMod 11)[X] ↦ g.coeff 0) hzero
    rcases mod11_rem_ne_zero u v with h1 | h0
    · exact h1 hc1
    · exact h0 hc0
  have hirrP : Irreducible P₁₁ :=
    hmon.irreducible_of_degree_le_five_of_not_isRoot_of_not_quadratic_dvd
      (by rw [hdeg]; decide) hroot hquad
  rw [hmap]
  have hu : IsUnit (C (9 : ZMod 11)) := isUnit_C.mpr mod11_nine_ne_zero.isUnit
  exact (Associated.irreducible_iff ⟨hu.unit, mul_comm _ _⟩).mp hirrP

private lemma quartic_three_two_isPrimitive :
    (C 9 * X ^ 4 - C 100 * X ^ 3 + C 49 * X ^ 2 - C 100 * X + C 9 : ℤ[X]).IsPrimitive := by
  let Q : ℤ[X] := C 9 * X ^ 4 - C 100 * X ^ 3 + C 49 * X ^ 2 - C 100 * X + C 9
  change Q.IsPrimitive; rw [isPrimitive_iff_isUnit_of_C_dvd]; rintro r ⟨p, hp⟩
  have hr4 : r ∣ (9 : ℤ) := ⟨p.coeff 4, by
    simpa [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_X] using congrArg (·.coeff 4) hp⟩
  have hr3 : r ∣ (-100 : ℤ) := ⟨p.coeff 3, by
    simpa [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_X] using congrArg (·.coeff 3) hp⟩
  have hnat : r.natAbs ∣ Nat.gcd 9 100 :=
    Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hr4) (by simpa using Int.natAbs_dvd_natAbs.mpr hr3)
  rw [show Nat.gcd 9 100 = 1 by decide] at hnat
  exact Int.isUnit_iff_natAbs_eq.mpr (Nat.eq_one_of_dvd_one hnat)

private lemma irreducible_quartic_three_two_int :
    Irreducible (C 9 * X ^ 4 - C 100 * X ^ 3 + C 49 * X ^ 2 - C 100 * X + C 9 : ℤ[X]) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let Q : ℤ[X] := C 9 * X ^ 4 - C 100 * X ^ 3 + C 49 * X ^ 2 - C 100 * X + C 9
  have hdegQ : Q.natDegree = 4 := by dsimp [Q]; compute_degree!
  have hlcQ : Q.leadingCoeff = 9 := by
    rw [leadingCoeff, hdegQ]; dsimp [Q]; simp [coeff_X_pow, coeff_X]
  have hprimQ := isPrimitive_iff_isUnit_of_C_dvd.mp quartic_three_two_isPrimitive
  have hnot_unit : ¬ IsUnit Q := fun hu ↦ by have h0 := natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hnot_unit, fun A B hAB ↦ ?_⟩
  have hAB' : Q = A * B := hAB
  have hirr11 : Irreducible (Q.map (Int.castRingHom (ZMod 11))) :=
    irreducible_quartic_three_two_zmod11
  have hmap : Q.map (Int.castRingHom (ZMod 11)) =
      A.map (Int.castRingHom (ZMod 11)) * B.map (Int.castRingHom (ZMod 11)) := by
    rw [hAB', Polynomial.map_mul]
  have hlc_mul : A.leadingCoeff * B.leadingCoeff = 9 := by rw [← leadingCoeff_mul, ← hAB', hlcQ]
  have hlcA11 : (Int.castRingHom (ZMod 11)) A.leadingCoeff ≠ 0 := fun h0 ↦ by
    have hdvd : (11 : ℤ) ∣ A.leadingCoeff := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have h11 : (11 : ℤ) ∣ 9 := hlc_mul ▸ dvd_mul_of_dvd_left hdvd B.leadingCoeff; omega
  have hlcB11 : (Int.castRingHom (ZMod 11)) B.leadingCoeff ≠ 0 := fun h0 ↦ by
    have hdvd : (11 : ℤ) ∣ B.leadingCoeff := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have h11 : (11 : ℤ) ∣ 9 := hlc_mul ▸ dvd_mul_of_dvd_right hdvd A.leadingCoeff; omega
  rcases hirr11.isUnit_or_isUnit hmap with huA | huB
  · left
    have hA0 : A.natDegree = 0 := by
      rw [← natDegree_map_of_leadingCoeff_ne_zero _ hlcA11]; exact natDegree_eq_zero_of_isUnit huA
    obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp hA0
    exact isUnit_C.mpr (hprimQ a ⟨B, hAB'⟩)
  · right
    have hB0 : B.natDegree = 0 := by
      rw [← natDegree_map_of_leadingCoeff_ne_zero _ hlcB11]; exact natDegree_eq_zero_of_isUnit huB
    obtain ⟨b, rfl⟩ := Polynomial.natDegree_eq_zero.mp hB0
    exact isUnit_C.mpr (hprimQ b ⟨A, hAB'.trans (mul_comm A (C b))⟩)

/-- Unconditional irreducibility of `ramanujanVariantPolyQ 3 2` over `ℚ`. -/
theorem irreducible_ramanujanVariantPolyQ_three_two :
    Irreducible (ramanujanVariantPolyQ 3 2) := by
  let Q : ℤ[X] := C 9 * X ^ 4 - C 100 * X ^ 3 + C 49 * X ^ 2 - C 100 * X + C 9
  have hirrQ : Irreducible (Q.map (algebraMap ℤ ℚ)) :=
    quartic_three_two_isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp
      irreducible_quartic_three_two_int
  have hmapQ : Q.map (algebraMap ℤ ℚ) =
      C 9 * X ^ 4 - C 100 * X ^ 3 + C 49 * X ^ 2 - C 100 * X + C 9 := by
    dsimp only [Q]
    rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X]
    norm_num
  rw [hmapQ] at hirrQ
  rw [ramanujanVariantPolyQ_three_two]
  have hu : IsUnit (C (1 / 13168189440000 : ℚ)) := isUnit_C.mpr (by norm_num)
  exact (Associated.irreducible_iff ⟨hu.unit, mul_comm _ _⟩).mp hirrQ

/-- Exact rational minimal polynomial of `alphaZero 3 2` (degree `4`, non-integral coefficients).
-/
theorem minpoly_alphaZero_three_two :
    minpoly ℚ (alphaZero 3 2) =
      X ^ 4 - C (100 / 9 : ℚ) * X ^ 3 + C (49 / 9 : ℚ) * X ^ 2 - C (100 / 9 : ℚ) * X + 1 := by
  have hmin := minpoly_alphaZero_of_irreducible (k := 3) (ℓ := 2)
    (by decide) (by decide) irreducible_ramanujanVariantPolyQ_three_two
  rw [hmin, ramanujanVariantPolyQ_three_two]
  have hlc : (C (1 / 13168189440000 : ℚ) *
      (C 9 * X ^ 4 - C 100 * X ^ 3 + C 49 * X ^ 2 - C 100 * X + C 9)).leadingCoeff =
      1 / 1463132160000 := by
    have hdeg : (C (1 / 13168189440000 : ℚ) *
        (C 9 * X ^ 4 - C 100 * X ^ 3 + C 49 * X ^ 2 - C 100 * X + C 9)).natDegree = 4 := by
      compute_degree!
    rw [leadingCoeff, hdeg]; simp [coeff_C_mul, coeff_X_pow]; norm_num
  rw [hlc]
  have hcinv : C (1 / 1463132160000 : ℚ)⁻¹ * C (1 / 13168189440000 : ℚ) = C (1 / 9 : ℚ) := by
    rw [← C_mul]; norm_num
  have h1 : C (1 / 9 : ℚ) * C (9 : ℚ) = 1 := by rw [← C_mul]; norm_num
  have h2 : C (1 / 9 : ℚ) * C (100 : ℚ) = C (100 / 9 : ℚ) := by rw [← C_mul]; norm_num
  have h3 : C (1 / 9 : ℚ) * C (49 : ℚ) = C (49 / 9 : ℚ) := by rw [← C_mul]; norm_num
  calc C (1 / 1463132160000 : ℚ)⁻¹ * (C (1 / 13168189440000 : ℚ) *
        (C 9 * X ^ 4 - C 100 * X ^ 3 + C 49 * X ^ 2 - C 100 * X + C 9))
      = (C (1 / 9 : ℚ) * C 9) * X ^ 4 - (C (1 / 9 : ℚ) * C 100) * X ^ 3 +
          (C (1 / 9 : ℚ) * C 49) * X ^ 2 - (C (1 / 9 : ℚ) * C 100) * X +
          (C (1 / 9 : ℚ) * C 9) := by rw [← mul_assoc, hcinv]; ring
    _ = _ := by rw [h1, h2, h3, one_mul]

/-- Unconditional odd-`k` non-integral Salem-like witness: `alphaZero 3 2` satisfies
`IsSalemLike`. -/
theorem isSalemLike_alphaZero_three_two : IsSalemLike (alphaZero 3 2) :=
  isSalemLike_alphaZero_of_irreducible (k := 3) (ℓ := 2)
    (by decide) (by decide) irreducible_ramanujanVariantPolyQ_three_two

/-- Unconditional witness that `alphaZero 3 2` is not an algebraic integer. -/
theorem not_isIntegral_alphaZero_three_two : ¬ IsIntegral ℤ (alphaZero 3 2) := by
  refine not_isIntegral_of_minpoly_coeff_den_ne_one (j := 3) ?_
  rw [minpoly_alphaZero_three_two]
  norm_num [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]

/-- Unconditional irrationality of `alphaZero 3 2`. -/
theorem irrational_alphaZero_three_two : Irrational (alphaZero 3 2) :=
  irrational_alphaZero_of_irreducible (k := 3) (ℓ := 2)
    (by decide) (by decide) irreducible_ramanujanVariantPolyQ_three_two

/-- Joint intended-domain witness at `(k, ℓ) = (3, 3)` (`3 ≤ k`, odd `k`, `2 ≤ ℓ`, odd `ℓ`):
jointly satisfies the odd-`ℓ` localization interval, the concluding discriminant localization
interval, the non-real unit-circle zero existence, the Mahler measure formula, and algebraicity
over `ℚ` of both `alphaZero 3 3` and `betaZero 3 3`. -/
theorem witness_joint_three_three :
    alphaZero 3 3 ∈ Set.Ioo
        ((2 * (riemannZeta 2).re * (riemannZeta (2 * 3 : ℕ)).re /
          (riemannZeta (2 * 3 + 2 : ℕ)).re) ^ 3)
        ((2 * (riemannZeta 2).re) ^ 3 * ((2 / (riemannZeta 2).re) *
          (1 + 3 * (((7 / 4 : ℝ) ^ 3 - 1) / (3 / 4)) / (4 : ℝ) ^ 3))) ∧
      (∃ r : Fin 4 → ℂ, IsRootEnumeration (ramanujanVariantPoly 3 3) r ∧
        alphaZero 3 3 ∈ Set.Ioo
          (((4 : ℝ) ^ (-(4 : ℤ)) *
            ‖∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2‖) ^ (1 / (2 * (3 : ℝ))))
          ((2 : ℝ) ^ (3 + 1) * (riemannZeta 2).re ^ (3 - 1) *
            (1 + 3 * (((7 / 4 : ℝ) ^ 3 - 1) / (3 / 4)) / (4 : ℝ) ^ 3))) ∧
      (∃ z : ℂ, aeval z (ramanujanVariantPoly 3 3) = 0 ∧ z.im ≠ 0 ∧ ‖z‖ = 1) ∧
      ((ramanujanVariantPoly 3 3).map (algebraMap ℝ ℂ)).mahlerMeasure =
        |(ramanujanVariantPoly 3 3).leadingCoeff| * alphaZero 3 3 ∧
      IsAlgebraic ℚ (alphaZero 3 3) ∧ IsAlgebraic ℚ (betaZero 3 3) := by
  obtain ⟨r, hr⟩ := exists_isRootEnumeration_ramanujanVariantPoly 3 3
  refine ⟨alphaZero_mem_Ioo_of_odd (k := 3) (ℓ := 3) (by decide) (by decide) (by decide),
    ⟨r, hr, ?_⟩, exists_nonreal_unitCircle_root_ramanujanVariantPoly (by decide) (by decide),
    mahlerMeasure_ramanujanVariantPoly (by decide) (by decide),
    isAlgebraic_alphaZero (by decide) (by decide), isAlgebraic_betaZero (by decide) (by decide)⟩
  simpa [show ((3 : ℝ) + 1) = 4 by norm_num, show -(3 + 1 : ℤ) = -4 by decide] using
    alphaZero_mem_Ioo_concluding_of_two_le (k := 3) (ℓ := 3) (by decide) (by decide) hr

/-- Joint intended-domain witness at `(k, ℓ) = (4, 2)` (even `4 ≤ k`, even `2 ≤ ℓ`): jointly
satisfies the vanishing at `1`, `1 < alphaZero 4 2`, the concluding discriminant localization
interval, non-real unit-circle zero existence, the Mahler measure formula, and algebraicity. -/
theorem witness_joint_four_two :
    (ramanujanVariantPoly 4 2).eval 1 = 0 ∧ 1 < alphaZero 4 2 ∧
      (∃ r : Fin 5 → ℂ, IsRootEnumeration (ramanujanVariantPoly 4 2) r ∧
        alphaZero 4 2 ∈ Set.Ioo
          (((5 : ℝ) ^ (-(5 : ℤ)) *
            ‖∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2‖) ^ (1 / (2 * (4 : ℝ))))
          ((2 : ℝ) ^ (2 + 1) * (riemannZeta 2).re ^ (2 - 1) *
            (1 + 3 * (((7 / 4 : ℝ) ^ 2 - 1) / (3 / 4)) / (4 : ℝ) ^ 4))) ∧
      (∃ z : ℂ, aeval z (ramanujanVariantPoly 4 2) = 0 ∧ z.im ≠ 0 ∧ ‖z‖ = 1) ∧
      ((ramanujanVariantPoly 4 2).map (algebraMap ℝ ℂ)).mahlerMeasure =
        |(ramanujanVariantPoly 4 2).leadingCoeff| * alphaZero 4 2 ∧
      IsAlgebraic ℚ (alphaZero 4 2) := by
  obtain ⟨r, hr⟩ := exists_isRootEnumeration_ramanujanVariantPoly 4 2
  refine ⟨eval_one_ramanujanVariantPoly_eq_zero (by decide) (by decide),
    one_lt_alphaZero (by decide) (by decide), ⟨r, hr, ?_⟩,
    exists_nonreal_unitCircle_root_ramanujanVariantPoly (by decide) (by decide),
    mahlerMeasure_ramanujanVariantPoly (by decide) (by decide),
    isAlgebraic_alphaZero (by decide) (by decide)⟩
  simpa [show ((4 : ℝ) + 1) = 5 by norm_num, show -(4 + 1 : ℤ) = -5 by decide] using
    alphaZero_mem_Ioo_concluding_of_two_le (k := 4) (ℓ := 2) (by decide) (by decide) hr

end ConcreteWitnesses

end Papers.arxiv_2507_12080
