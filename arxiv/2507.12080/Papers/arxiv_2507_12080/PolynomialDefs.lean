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

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.Harmonic.OddHarmonic

/-!
# Ramanujan Polynomials, Two-Parameter Variants, and Monic Even Counterparts

This module defines the classical Ramanujan polynomials `R_{2k+1}`, the two-parameter variant
polynomials `R_{k,\ell}`, the unsigned variant family `\widetilde{R}_{k,\ell}(x)` (equal to
`R_{k,\ell}(x)` for odd `\ell` and `R_{k,\ell}(-x)` for even `\ell`), and the monic even
counterparts `M_{k,\ell}(z)` over `ℝ[X]`, and establishes their basic coefficient, degree,
zeta-ratio, reciprocity, root-inversion, root-squaring, and separability properties.

## Main declarations

* `Papers.arxiv_2507_12080.bernoulli_two_mul_ne_zero`: nonvanishing of `B_{2m}` for `m ≠ 0`.
* `Papers.arxiv_2507_12080.classicalRamanujanPoly`: the classical Ramanujan polynomial `R_{2k+1}`.
* `Papers.arxiv_2507_12080.ramanujanVariantPoly`: the two-parameter variant polynomial
  `R_{k,\ell}`.
* `Papers.arxiv_2507_12080.ramanujanVariantTildePoly`: the unsigned variant family
  `\widetilde{R}_{k,\ell}(x)` matching the remark after Theorem 1.2 (`= R_{k,\ell}(x)` for odd
  `\ell` and `= R_{k,\ell}(-x)` for even `\ell`).
* `Papers.arxiv_2507_12080.monicEvenCounterpart`: the monic even counterpart `M_{k,\ell}(z)`.
* `Papers.arxiv_2507_12080.monicEvenCounterpart_eq_sum_zeta`: the zeta-ratio expansion of
  `M_{k,\ell}` for all `k, ℓ : ℕ`.
* `Papers.arxiv_2507_12080.reverse_ramanujanVariantPoly`,
  `Papers.arxiv_2507_12080.reverse_monicEvenCounterpart`,
  `Papers.arxiv_2507_12080.isSelfReciprocal_ramanujanVariantPoly`,
  `Papers.arxiv_2507_12080.isSelfReciprocal_monicEvenCounterpart`: reciprocity and
  anti-reciprocity identities.
* `Papers.arxiv_2507_12080.aeval_monicEvenCounterpart_eq_zero_iff`,
  `Papers.arxiv_2507_12080.eval_monicEvenCounterpart_eq_zero_iff`,
  `Papers.arxiv_2507_12080.separable_ramanujanVariantPoly_map_complex_iff`,
  `Papers.arxiv_2507_12080.card_le_two_mul_card_image_sq`,
  `Papers.arxiv_2507_12080.half_card_le_card_image_sq`,
  `Papers.arxiv_2507_12080.norm_eq_one_of_mem_image_sq`: root-squaring, simplicity transfer, and
  unit-circle cardinality bounds.

## Source correspondence

* `On_Maji-Sarkar_conjecture.tex`:
  * `\label{zeta-value-eqn}` (nonvanishing of `B_{2m}`):
    `Papers.arxiv_2507_12080.bernoulli_two_mul_ne_zero`
  * `\label{ramanujan-poly-def}` (`R_{2k+1}`):
    `Papers.arxiv_2507_12080.classicalRamanujanPoly`,
    `Papers.arxiv_2507_12080.classicalRamanujanPoly_def`,
    `Papers.arxiv_2507_12080.classicalRamanujanPoly_eq_comp_X_sq`,
    `Papers.arxiv_2507_12080.natDegree_classicalRamanujanPoly`,
    `Papers.arxiv_2507_12080.isSelfReciprocal_classicalRamanujanPoly`
  * `\label{ms-conj}` and Remark after Theorem 1.2 (`R_{k,\ell}` and `\widetilde{R}_{k,\ell}`):
    `Papers.arxiv_2507_12080.ramanujanVariantPoly`,
    `Papers.arxiv_2507_12080.ramanujanVariantPoly_def`,
    `Papers.arxiv_2507_12080.ramanujanVariantTildePoly`,
    `Papers.arxiv_2507_12080.ramanujanVariantTildePoly_def`,
    `Papers.arxiv_2507_12080.ramanujanVariantTildePoly_eq_ramanujanVariantPoly_of_odd`,
    `Papers.arxiv_2507_12080.ramanujanVariantTildePoly_eq_comp_neg_X_of_even`,
    `Papers.arxiv_2507_12080.reverse_ramanujanVariantPoly`
  * `\label{eq:M_{k,l}}` (`M_{k,\ell}`):
    `Papers.arxiv_2507_12080.monicEvenCounterpart`,
    `Papers.arxiv_2507_12080.monicEvenCounterpart_def`,
    `Papers.arxiv_2507_12080.monicEvenCounterpart_eq_sum_zeta`,
    `Papers.arxiv_2507_12080.monic_monicEvenCounterpart`,
    `Papers.arxiv_2507_12080.natDegree_monicEvenCounterpart`,
    `Papers.arxiv_2507_12080.monicEvenCounterpart_comp_neg_X`,
    `Papers.arxiv_2507_12080.reverse_monicEvenCounterpart`,
    `Papers.arxiv_2507_12080.aeval_monicEvenCounterpart_eq_zero_iff`,
    `Papers.arxiv_2507_12080.eval_monicEvenCounterpart_eq_zero_iff`,
    `Papers.arxiv_2507_12080.separable_ramanujanVariantPoly_map_complex_iff`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_12080

open Polynomial
open scoped BigOperators

section BernoulliNonvanishing

/-- For every nonzero natural number `m`, the even Bernoulli number `(bernoulli (2 * m) : ℝ)` is
nonzero. -/
theorem bernoulli_two_mul_ne_zero {m : ℕ} (hm : m ≠ 0) : (bernoulli (2 * m) : ℝ) ≠ 0 := by
  intro hzero
  have hpos : 0 < (riemannZeta ((2 * m : ℕ) : ℂ)).re :=
    Harmonic.riemannZeta_nat_re_pos (by omega)
  have hcast : ((2 * m : ℕ) : ℂ) = 2 * (m : ℂ) := by push_cast; ring
  have hformula := Harmonic.riemannZeta_two_mul_nat_re hm
  rw [hzero, mul_zero, zero_div] at hformula
  rw [hcast, hformula] at hpos
  exact lt_irrefl (0 : ℝ) hpos

private lemma bernoulli_two_mul_div_factorial_ne_zero (m : ℕ) :
    (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) ≠ 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · exact div_ne_zero (bernoulli_two_mul_ne_zero hm)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

end BernoulliNonvanishing

section Definitions

/-- The classical Ramanujan polynomial `R_{2k+1}(x)` for `k : ℕ`, defined as
`∑ j ∈ Finset.range (k + 2), C (B_{2j} * B_{2k+2-2j} / ((2j)! * (2k+2-2j)!)) * X ^ (2j)`. -/
noncomputable def classicalRamanujanPoly (k : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 2),
    C ((bernoulli (2 * j) : ℝ) * (bernoulli (2 * k + 2 - 2 * j) : ℝ) /
      (((2 * j).factorial : ℝ) * ((2 * k + 2 - 2 * j).factorial : ℝ))) * X ^ (2 * j)

/-- Definitional expansion of `Papers.arxiv_2507_12080.classicalRamanujanPoly`. -/
theorem classicalRamanujanPoly_def (k : ℕ) :
    classicalRamanujanPoly k =
      ∑ j ∈ Finset.range (k + 2),
        C ((bernoulli (2 * j) : ℝ) * (bernoulli (2 * k + 2 - 2 * j) : ℝ) /
          (((2 * j).factorial : ℝ) * ((2 * k + 2 - 2 * j).factorial : ℝ))) * X ^ (2 * j) :=
  rfl

/-- The two-parameter variant Ramanujan polynomial `R_{k,ℓ}(x)` for `k ℓ : ℕ`, defined as
`∑ j ∈ Finset.range (k + 2), C ((-1) ^ ((ℓ + 1) * j) * ((B_{2j}/(2j)!) *`
`(B_{2k+2-2j}/(2k+2-2j)!)) ^ ℓ) * X ^ j`. -/
noncomputable def ramanujanVariantPoly (k ℓ : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 2),
    C ((-1 : ℝ) ^ ((ℓ + 1) * j) *
      (((bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ)) *
        ((bernoulli (2 * k + 2 - 2 * j) : ℝ) / ((2 * k + 2 - 2 * j).factorial : ℝ))) ^ ℓ) *
      X ^ j

/-- Definitional expansion of `Papers.arxiv_2507_12080.ramanujanVariantPoly`. -/
theorem ramanujanVariantPoly_def (k ℓ : ℕ) :
    ramanujanVariantPoly k ℓ =
      ∑ j ∈ Finset.range (k + 2),
        C ((-1 : ℝ) ^ ((ℓ + 1) * j) *
          (((bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ)) *
            ((bernoulli (2 * k + 2 - 2 * j) : ℝ) /
              ((2 * k + 2 - 2 * j).factorial : ℝ))) ^ ℓ) *
          X ^ j :=
  rfl

/-- The unsigned variant Ramanujan polynomial `\widetilde{R}_{k,\ell}(x)`, defined directly as
`∑ j ∈ Finset.range (k + 2), C (((B_{2j}/(2j)!) * (B_{2k+2-2j}/(2k+2-2j)!)) ^ ℓ) * X ^ j`.
It equals `R_{k,\ell}(x)` when `ℓ` is odd and `R_{k,\ell}(-x)` when `ℓ` is even. -/
noncomputable def ramanujanVariantTildePoly (k ℓ : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 2),
    C ((((bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ)) *
      ((bernoulli (2 * k + 2 - 2 * j) : ℝ) / ((2 * k + 2 - 2 * j).factorial : ℝ))) ^ ℓ) *
      X ^ j

/-- Definitional expansion of `Papers.arxiv_2507_12080.ramanujanVariantTildePoly`. -/
theorem ramanujanVariantTildePoly_def (k ℓ : ℕ) :
    ramanujanVariantTildePoly k ℓ =
      ∑ j ∈ Finset.range (k + 2),
        C ((((bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ)) *
          ((bernoulli (2 * k + 2 - 2 * j) : ℝ) /
            ((2 * k + 2 - 2 * j).factorial : ℝ))) ^ ℓ) *
          X ^ j :=
  rfl

/-- The monic even counterpart `M_{k,ℓ}(z)` of `R_{k,ℓ}`, obtained by substituting `x = z ^ 2`
and normalizing by `(-1) ^ ((ℓ + 1) * (k + 1)) / (B_{2k+2} / (2k+2)!) ^ ℓ`. -/
noncomputable def monicEvenCounterpart (k ℓ : ℕ) : ℝ[X] :=
  C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) /
      ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) ^ ℓ) *
    (ramanujanVariantPoly k ℓ).comp (X ^ 2)

/-- Definitional expansion of `Papers.arxiv_2507_12080.monicEvenCounterpart`. -/
theorem monicEvenCounterpart_def (k ℓ : ℕ) :
    monicEvenCounterpart k ℓ =
      C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) /
          ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) ^ ℓ) *
        (ramanujanVariantPoly k ℓ).comp (X ^ 2) :=
  rfl

end Definitions

section VariantPolyProps

/-- For `j ≤ k + 1`, the `j`-th coefficient of `ramanujanVariantPoly k ℓ` is the corresponding
signed Bernoulli product power. -/
theorem coeff_ramanujanVariantPoly_of_le {k ℓ j : ℕ} (hj : j ≤ k + 1) :
    (ramanujanVariantPoly k ℓ).coeff j =
      (-1 : ℝ) ^ ((ℓ + 1) * j) *
        (((bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ)) *
          ((bernoulli (2 * k + 2 - 2 * j) : ℝ) /
            ((2 * k + 2 - 2 * j).factorial : ℝ))) ^ ℓ := by
  rw [ramanujanVariantPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j (fun _ _ hij ↦ ite_eq_right hij.symm)
    (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))),
    ite_eq_left rfl]

/-- For `k + 1 < j`, the `j`-th coefficient of `ramanujanVariantPoly k ℓ` vanishes. -/
theorem coeff_ramanujanVariantPoly_of_gt {k ℓ j : ℕ} (hj : k + 1 < j) :
    (ramanujanVariantPoly k ℓ).coeff j = 0 := by
  rw [ramanujanVariantPoly_def, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

/-- The constant coefficient of `ramanujanVariantPoly k ℓ` equals
`((B_{2k+2} / (2k+2)!) ^ ℓ)`. -/
@[simp, grind =]
theorem coeff_ramanujanVariantPoly_zero (k ℓ : ℕ) :
    (ramanujanVariantPoly k ℓ).coeff 0 =
      ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) ^ ℓ := by
  rw [coeff_ramanujanVariantPoly_of_le (Nat.zero_le _)]
  simp

/-- The top coefficient (in degree `k + 1`) of `ramanujanVariantPoly k ℓ` equals
`(-1) ^ ((ℓ + 1) * (k + 1)) * (B_{2k+2} / (2k+2)!) ^ ℓ`. -/
@[simp, grind =]
theorem coeff_ramanujanVariantPoly_top (k ℓ : ℕ) :
    (ramanujanVariantPoly k ℓ).coeff (k + 1) =
      (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) *
        ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) ^ ℓ := by
  rw [coeff_ramanujanVariantPoly_of_le le_rfl]
  have hsub : 2 * k + 2 - 2 * (k + 1) = 0 := by omega
  rw [hsub]
  simp [show 2 * (k + 1) = 2 * k + 2 by ring]

private lemma coeff_ramanujanVariantPoly_top_ne_zero (k ℓ : ℕ) :
    (ramanujanVariantPoly k ℓ).coeff (k + 1) ≠ 0 := by
  rw [coeff_ramanujanVariantPoly_top]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ ?_)
  have h := bernoulli_two_mul_div_factorial_ne_zero (k + 1)
  rwa [show 2 * (k + 1) = 2 * k + 2 by ring] at h

/-- The natural degree of `ramanujanVariantPoly k ℓ` is `k + 1` for all `k ℓ : ℕ`. -/
@[simp, grind =]
theorem natDegree_ramanujanVariantPoly (k ℓ : ℕ) :
    (ramanujanVariantPoly k ℓ).natDegree = k + 1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (coeff_ramanujanVariantPoly_top_ne_zero k ℓ)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  exact coeff_ramanujanVariantPoly_of_gt hj

/-- The polynomial `ramanujanVariantPoly k ℓ` is nonzero for all `k ℓ : ℕ`. -/
theorem ramanujanVariantPoly_ne_zero (k ℓ : ℕ) : ramanujanVariantPoly k ℓ ≠ 0 := by
  intro hzero
  have h := coeff_ramanujanVariantPoly_top_ne_zero k ℓ
  rw [hzero, coeff_zero] at h
  exact h rfl

/-- The leading coefficient of `ramanujanVariantPoly k ℓ` equals
`(-1) ^ ((ℓ + 1) * (k + 1)) * (B_{2k+2} / (2k+2)!) ^ ℓ`. -/
@[simp, grind =]
theorem leadingCoeff_ramanujanVariantPoly (k ℓ : ℕ) :
    (ramanujanVariantPoly k ℓ).leadingCoeff =
      (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) *
        ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) ^ ℓ := by
  rw [leadingCoeff, natDegree_ramanujanVariantPoly, coeff_ramanujanVariantPoly_top]

/-- The leading coefficient of `ramanujanVariantPoly k ℓ` is nonzero for all `k ℓ : ℕ`. -/
theorem leadingCoeff_ramanujanVariantPoly_ne_zero (k ℓ : ℕ) :
    (ramanujanVariantPoly k ℓ).leadingCoeff ≠ 0 :=
  leadingCoeff_ne_zero.mpr (ramanujanVariantPoly_ne_zero k ℓ)

/-- The constant evaluation `(ramanujanVariantPoly k ℓ).eval 0` is nonzero for all `k ℓ : ℕ`. -/
theorem eval_zero_ramanujanVariantPoly_ne_zero (k ℓ : ℕ) :
    (ramanujanVariantPoly k ℓ).eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_ramanujanVariantPoly_zero]
  refine pow_ne_zero _ ?_
  have h := bernoulli_two_mul_div_factorial_ne_zero (k + 1)
  rwa [show 2 * (k + 1) = 2 * k + 2 by ring] at h

end VariantPolyProps

section ClassicalAndTilde

/-- The classical Ramanujan polynomial `R_{2k+1}(x)` equals `R_{k,1}(x ^ 2)` for every `k : ℕ`. -/
theorem classicalRamanujanPoly_eq_comp_X_sq (k : ℕ) :
    classicalRamanujanPoly k = (ramanujanVariantPoly k 1).comp (X ^ 2) := by
  rw [classicalRamanujanPoly_def, ramanujanVariantPoly_def, sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comp, C_comp, X_pow_comp, ← pow_mul]
  congr 2
  have hsign : (-1 : ℝ) ^ ((1 + 1) * j) = 1 := by
    rw [show (1 + 1) * j = 2 * j by ring, pow_mul]
    norm_num
  rw [hsign, one_mul, pow_one, div_mul_div_comm]

/-- The natural degree of `classicalRamanujanPoly k` is `2 * k + 2`. -/
@[simp, grind =]
theorem natDegree_classicalRamanujanPoly (k : ℕ) :
    (classicalRamanujanPoly k).natDegree = 2 * k + 2 := by
  rw [classicalRamanujanPoly_eq_comp_X_sq, natDegree_comp, natDegree_ramanujanVariantPoly,
    natDegree_X_pow]
  ring

/-- The classical Ramanujan polynomial `classicalRamanujanPoly k` is nonzero for every `k : ℕ`. -/
theorem classicalRamanujanPoly_ne_zero (k : ℕ) : classicalRamanujanPoly k ≠ 0 := by
  rw [classicalRamanujanPoly_eq_comp_X_sq]
  intro h
  have hdeg := congrArg natDegree h
  rw [natDegree_comp, natDegree_ramanujanVariantPoly, natDegree_X_pow, natDegree_zero] at hdeg
  omega

/-- Evaluating `classicalRamanujanPoly k` at `x : ℝ` equals evaluating `ramanujanVariantPoly k 1`
at `x ^ 2`. -/
theorem eval_classicalRamanujanPoly (k : ℕ) (x : ℝ) :
    (classicalRamanujanPoly k).eval x = (ramanujanVariantPoly k 1).eval (x ^ 2) := by
  rw [classicalRamanujanPoly_eq_comp_X_sq, eval_comp, eval_pow, eval_X]

/-- Evaluating `classicalRamanujanPoly k` at `z : ℂ` via `aeval` equals evaluating
`ramanujanVariantPoly k 1` at `z ^ 2`. -/
theorem aeval_classicalRamanujanPoly (k : ℕ) (z : ℂ) :
    aeval z (classicalRamanujanPoly k) = aeval (z ^ 2) (ramanujanVariantPoly k 1) := by
  rw [classicalRamanujanPoly_eq_comp_X_sq, aeval_comp, map_pow, aeval_X]

/-- For `j ≤ k + 1`, the `(2 * j)`-th coefficient of `classicalRamanujanPoly k` is
`B_{2j} * B_{2k+2-2j} / ((2j)! * (2k+2-2j)!)`. -/
theorem coeff_classicalRamanujanPoly_two_mul_of_le {k j : ℕ} (hj : j ≤ k + 1) :
    (classicalRamanujanPoly k).coeff (2 * j) =
      (bernoulli (2 * j) : ℝ) * (bernoulli (2 * k + 2 - 2 * j) : ℝ) /
        (((2 * j).factorial : ℝ) * ((2 * k + 2 - 2 * j).factorial : ℝ)) := by
  rw [classicalRamanujanPoly_eq_comp_X_sq, ← expand_eq_comp_X_pow, coeff_expand_mul' two_pos,
    coeff_ramanujanVariantPoly_of_le hj]
  have hsign : (-1 : ℝ) ^ ((1 + 1) * j) = 1 := by
    rw [show (1 + 1) * j = 2 * j by ring, pow_mul]
    norm_num
  rw [hsign, one_mul, pow_one, div_mul_div_comm]

/-- Every odd-degree coefficient of `classicalRamanujanPoly k` vanishes. -/
theorem coeff_classicalRamanujanPoly_of_odd {k n : ℕ} (hn : Odd n) :
    (classicalRamanujanPoly k).coeff n = 0 := by
  rw [classicalRamanujanPoly_eq_comp_X_sq, ← expand_eq_comp_X_pow, coeff_expand two_pos,
    ite_eq_right (fun h ↦ (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h)) hn)]

/-- For `2 * k + 2 < n`, the `n`-th coefficient of `classicalRamanujanPoly k` vanishes. -/
theorem coeff_classicalRamanujanPoly_of_gt {k n : ℕ} (hn : 2 * k + 2 < n) :
    (classicalRamanujanPoly k).coeff n = 0 :=
  coeff_eq_zero_of_natDegree_lt ((natDegree_classicalRamanujanPoly k).symm ▸ hn)

/-- Single-fraction unsigned Bernoulli-product expansion of `ramanujanVariantTildePoly k ℓ`:
`∑ j ∈ Finset.range (k + 2), C ((B_{2j} * B_{2k+2-2j} / ((2j)! * (2k+2-2j)!)) ^ ℓ) * X ^ j`. -/
theorem ramanujanVariantTildePoly_eq_sum_div (k ℓ : ℕ) :
    ramanujanVariantTildePoly k ℓ =
      ∑ j ∈ Finset.range (k + 2),
        C (((bernoulli (2 * j) : ℝ) * (bernoulli (2 * k + 2 - 2 * j) : ℝ) /
          (((2 * j).factorial : ℝ) * ((2 * k + 2 - 2 * j).factorial : ℝ))) ^ ℓ) *
          X ^ j := by
  rw [ramanujanVariantTildePoly_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_mul_div_comm]

/-- Uniform substitution identity relating `ramanujanVariantTildePoly k ℓ` and
`ramanujanVariantPoly k ℓ`:
`ramanujanVariantTildePoly k ℓ = (ramanujanVariantPoly k ℓ).comp (C ((-1 : ℝ) ^ (ℓ + 1)) * X)`. -/
theorem ramanujanVariantTildePoly_eq_comp (k ℓ : ℕ) :
    ramanujanVariantTildePoly k ℓ =
      (ramanujanVariantPoly k ℓ).comp (C ((-1 : ℝ) ^ (ℓ + 1)) * X) := by
  rw [ramanujanVariantTildePoly_def, ramanujanVariantPoly_def, sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (C ((-1 : ℝ) ^ (ℓ + 1)) * X) ^ j =
      C ((-1 : ℝ) ^ ((ℓ + 1) * j)) * X ^ j := by
    rw [mul_pow, ← C_pow, ← pow_mul]
  rw [mul_comp, C_comp, X_pow_comp, hpow, ← mul_assoc, ← C_mul]
  congr 2
  have hsign : (-1 : ℝ) ^ ((ℓ + 1) * j) * (-1 : ℝ) ^ ((ℓ + 1) * j) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (((bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ)) *
        ((bernoulli (2 * k + 2 - 2 * j) : ℝ) /
          ((2 * k + 2 - 2 * j).factorial : ℝ))) ^ ℓ
      = ((-1 : ℝ) ^ ((ℓ + 1) * j) * (-1 : ℝ) ^ ((ℓ + 1) * j)) *
          (((bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ)) *
            ((bernoulli (2 * k + 2 - 2 * j) : ℝ) /
              ((2 * k + 2 - 2 * j).factorial : ℝ))) ^ ℓ := by
          rw [hsign, one_mul]
    _ = _ := by ring

/-- When `ℓ` is odd, `ramanujanVariantTildePoly k ℓ` equals `ramanujanVariantPoly k ℓ`. -/
theorem ramanujanVariantTildePoly_eq_ramanujanVariantPoly_of_odd {k ℓ : ℕ} (hℓ : Odd ℓ) :
    ramanujanVariantTildePoly k ℓ = ramanujanVariantPoly k ℓ := by
  rw [ramanujanVariantTildePoly_eq_comp, (hℓ.add_one).neg_one_pow, C_1, one_mul, comp_X]

/-- When `ℓ` is even, `ramanujanVariantTildePoly k ℓ` equals `(ramanujanVariantPoly k ℓ).comp (-X)`.
-/
theorem ramanujanVariantTildePoly_eq_comp_neg_X_of_even {k ℓ : ℕ} (hℓ : Even ℓ) :
    ramanujanVariantTildePoly k ℓ = (ramanujanVariantPoly k ℓ).comp (-X) := by
  rw [ramanujanVariantTildePoly_eq_comp, (hℓ.add_one).neg_one_pow, C_neg, C_1, neg_one_mul]

/-- The `j`-th coefficient of `ramanujanVariantTildePoly k ℓ` equals
`(-1) ^ ((ℓ + 1) * j) * (ramanujanVariantPoly k ℓ).coeff j`. -/
@[simp, grind =]
theorem coeff_ramanujanVariantTildePoly (k ℓ j : ℕ) :
    (ramanujanVariantTildePoly k ℓ).coeff j =
      (-1 : ℝ) ^ ((ℓ + 1) * j) * (ramanujanVariantPoly k ℓ).coeff j := by
  rw [ramanujanVariantTildePoly_eq_comp, comp_C_mul_X_coeff, ← pow_mul, mul_comm]

/-- Evaluating `ramanujanVariantTildePoly k ℓ` at `x : ℝ` yields
`(ramanujanVariantPoly k ℓ).eval ((-1) ^ (ℓ + 1) * x)`. -/
@[simp, grind =]
theorem eval_ramanujanVariantTildePoly (k ℓ : ℕ) (x : ℝ) :
    (ramanujanVariantTildePoly k ℓ).eval x =
      (ramanujanVariantPoly k ℓ).eval ((-1 : ℝ) ^ (ℓ + 1) * x) := by
  rw [ramanujanVariantTildePoly_eq_comp, eval_comp, eval_mul, eval_C, eval_X]

/-- For odd `ℓ`, `(ramanujanVariantTildePoly k ℓ).eval x = (ramanujanVariantPoly k ℓ).eval x`. -/
theorem eval_ramanujanVariantTildePoly_of_odd {k ℓ : ℕ} (hℓ : Odd ℓ) (x : ℝ) :
    (ramanujanVariantTildePoly k ℓ).eval x = (ramanujanVariantPoly k ℓ).eval x := by
  rw [ramanujanVariantTildePoly_eq_ramanujanVariantPoly_of_odd hℓ]

/-- For even `ℓ`, `(ramanujanVariantTildePoly k ℓ).eval x = (ramanujanVariantPoly k ℓ).eval (-x)`.
-/
theorem eval_ramanujanVariantTildePoly_of_even {k ℓ : ℕ} (hℓ : Even ℓ) (x : ℝ) :
    (ramanujanVariantTildePoly k ℓ).eval x = (ramanujanVariantPoly k ℓ).eval (-x) := by
  rw [ramanujanVariantTildePoly_eq_comp_neg_X_of_even hℓ, eval_comp, eval_neg, eval_X]

/-- Evaluating `ramanujanVariantTildePoly k ℓ` at `z : ℂ` via `aeval` yields
`aeval ((-1 : ℂ) ^ (ℓ + 1) * z) (ramanujanVariantPoly k ℓ)`. -/
@[simp, grind =]
theorem aeval_ramanujanVariantTildePoly (k ℓ : ℕ) (z : ℂ) :
    aeval z (ramanujanVariantTildePoly k ℓ) =
      aeval ((-1 : ℂ) ^ (ℓ + 1) * z) (ramanujanVariantPoly k ℓ) := by
  rw [ramanujanVariantTildePoly_eq_comp, aeval_comp, map_mul, aeval_C, aeval_X, map_pow,
    map_neg, map_one]

/-- For odd `ℓ`, `aeval z (ramanujanVariantTildePoly k ℓ) = aeval z (ramanujanVariantPoly k ℓ)`. -/
theorem aeval_ramanujanVariantTildePoly_of_odd {k ℓ : ℕ} (hℓ : Odd ℓ) (z : ℂ) :
    aeval z (ramanujanVariantTildePoly k ℓ) = aeval z (ramanujanVariantPoly k ℓ) := by
  rw [ramanujanVariantTildePoly_eq_ramanujanVariantPoly_of_odd hℓ]

/-- For even `ℓ`, `aeval z (ramanujanVariantTildePoly k ℓ) = aeval (-z) (ramanujanVariantPoly k ℓ)`.
-/
theorem aeval_ramanujanVariantTildePoly_of_even {k ℓ : ℕ} (hℓ : Even ℓ) (z : ℂ) :
    aeval z (ramanujanVariantTildePoly k ℓ) = aeval (-z) (ramanujanVariantPoly k ℓ) := by
  rw [ramanujanVariantTildePoly_eq_comp_neg_X_of_even hℓ, aeval_comp, map_neg, aeval_X]

/-- The natural degree of `ramanujanVariantTildePoly k ℓ` is `k + 1`. -/
@[simp, grind =]
theorem natDegree_ramanujanVariantTildePoly (k ℓ : ℕ) :
    (ramanujanVariantTildePoly k ℓ).natDegree = k + 1 := by
  rw [ramanujanVariantTildePoly_eq_comp, natDegree_comp, natDegree_ramanujanVariantPoly,
    natDegree_C_mul_X _ (pow_ne_zero _ (by norm_num)), mul_one]

/-- The polynomial `ramanujanVariantTildePoly k ℓ` is nonzero for all `k ℓ : ℕ`. -/
theorem ramanujanVariantTildePoly_ne_zero (k ℓ : ℕ) : ramanujanVariantTildePoly k ℓ ≠ 0 := by
  intro h0
  have hdeg := congrArg natDegree h0
  rw [natDegree_ramanujanVariantTildePoly, natDegree_zero] at hdeg
  omega

/-- A real number `x` is a root of `ramanujanVariantTildePoly k ℓ` if and only if
`(-1) ^ (ℓ + 1) * x` is a root of `ramanujanVariantPoly k ℓ`. -/
theorem eval_ramanujanVariantTildePoly_eq_zero_iff (k ℓ : ℕ) (x : ℝ) :
    (ramanujanVariantTildePoly k ℓ).eval x = 0 ↔
      (ramanujanVariantPoly k ℓ).eval ((-1 : ℝ) ^ (ℓ + 1) * x) = 0 := by
  rw [eval_ramanujanVariantTildePoly]

/-- A complex number `z` is a root of `ramanujanVariantTildePoly k ℓ` if and only if
`(-1 : ℂ) ^ (ℓ + 1) * z` is a root of `ramanujanVariantPoly k ℓ`. -/
theorem aeval_ramanujanVariantTildePoly_eq_zero_iff (k ℓ : ℕ) (z : ℂ) :
    aeval z (ramanujanVariantTildePoly k ℓ) = 0 ↔
      aeval ((-1 : ℂ) ^ (ℓ + 1) * z) (ramanujanVariantPoly k ℓ) = 0 := by
  rw [aeval_ramanujanVariantTildePoly]

end ClassicalAndTilde

section MonicEvenCounterpart

private lemma bernoulli_ratio_eq_neg_two_mul_zeta_ratio {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    ((bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ)) *
        ((bernoulli (2 * k + 2 - 2 * j) : ℝ) / ((2 * k + 2 - 2 * j).factorial : ℝ)) /
        ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) =
      -2 * ((riemannZeta ((2 * j : ℕ) : ℂ)).re *
        (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
        (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) := by
  have hj0 : j ≠ 0 := by omega
  have hm0 : k + 1 - j ≠ 0 := by omega
  have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
  have hz1 : (riemannZeta ((2 * j : ℕ) : ℂ)).re =
      (-1 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (2 * j - 1) * Real.pi ^ (2 * j) *
        ((bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ)) := by
    have h := Harmonic.riemannZeta_two_mul_nat_re hj0
    rw [show ((2 * j : ℕ) : ℂ) = 2 * (j : ℂ) by push_cast; ring, h, mul_div_assoc]
  have hz2 : (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re =
      (-1 : ℝ) ^ (k + 1 - j + 1) * (2 : ℝ) ^ (2 * (k + 1 - j) - 1) *
        Real.pi ^ (2 * (k + 1 - j)) *
        ((bernoulli (2 * k + 2 - 2 * j) : ℝ) / ((2 * k + 2 - 2 * j).factorial : ℝ)) := by
    have h := Harmonic.riemannZeta_two_mul_nat_re hm0
    have heq1 : ((2 * k + 2 - 2 * j : ℕ) : ℂ) = 2 * ((k + 1 - j : ℕ) : ℂ) := by
      have hn : 2 * k + 2 - 2 * j = 2 * (k + 1 - j) := by omega
      rw [hn]; push_cast; ring
    have heq2 : 2 * (k + 1 - j) = 2 * k + 2 - 2 * j := by omega
    rw [heq1, h, heq2, mul_div_assoc]
  have hz3 : (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re =
      (-1 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (2 * k + 1) * Real.pi ^ (2 * k + 2) *
        ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) := by
    have h := Harmonic.riemannZeta_two_mul_nat_re hk0
    have heq1 : ((2 * k + 2 : ℕ) : ℂ) = 2 * ((k + 1 : ℕ) : ℂ) := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega]; push_cast; ring
    rw [heq1, h, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      show 2 * (k + 1) = 2 * k + 2 by omega, show k + 1 + 1 = k + 2 by omega, mul_div_assoc]
  have hz3_ne : (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re ≠ 0 :=
    (Harmonic.riemannZeta_nat_re_pos (by omega)).ne'
  have hb3_ne : (bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ) ≠ 0 := by
    have h := bernoulli_two_mul_div_factorial_ne_zero (k + 1)
    rwa [show 2 * (k + 1) = 2 * k + 2 by ring] at h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2_sum : (2 : ℝ) ^ (2 * j - 1) * (2 : ℝ) ^ (2 * (k + 1 - j) - 1) = (2 : ℝ) ^ (2 * k) := by
    rw [← pow_add, show 2 * j - 1 + (2 * (k + 1 - j) - 1) = 2 * k by omega]
  have hpi_sum : Real.pi ^ (2 * j) * Real.pi ^ (2 * (k + 1 - j)) = Real.pi ^ (2 * k + 2) := by
    rw [← pow_add, show 2 * j + 2 * (k + 1 - j) = 2 * k + 2 by omega]
  have hsign_num : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (k + 1 - j + 1) = -((-1 : ℝ) ^ (k + 2)) := by
    rw [← pow_add]
    have hexp : j + 1 + (k + 1 - j + 1) = (k + 2) + 1 := by omega
    rw [hexp, pow_succ, mul_neg_one]
  rw [hz1, hz2, hz3]
  have hnum_eq :
      ((-1 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (2 * j - 1) * Real.pi ^ (2 * j) *
          ((bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ))) *
        ((-1 : ℝ) ^ (k + 1 - j + 1) * (2 : ℝ) ^ (2 * (k + 1 - j) - 1) *
          Real.pi ^ (2 * (k + 1 - j)) *
          ((bernoulli (2 * k + 2 - 2 * j) : ℝ) / ((2 * k + 2 - 2 * j).factorial : ℝ))) =
        -((-1 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (2 * k) * Real.pi ^ (2 * k + 2) *
          (((bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ)) *
            ((bernoulli (2 * k + 2 - 2 * j) : ℝ) / ((2 * k + 2 - 2 * j).factorial : ℝ)))) := by
    calc _ = ((-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (k + 1 - j + 1)) *
            ((2 : ℝ) ^ (2 * j - 1) * (2 : ℝ) ^ (2 * (k + 1 - j) - 1)) *
            (Real.pi ^ (2 * j) * Real.pi ^ (2 * (k + 1 - j))) *
            (((bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ)) *
              ((bernoulli (2 * k + 2 - 2 * j) : ℝ) /
                ((2 * k + 2 - 2 * j).factorial : ℝ))) := by ring
      _ = _ := by rw [hsign_num, h2_sum, hpi_sum]; ring
  rw [hnum_eq]
  have hpow2 : (2 : ℝ) ^ (2 * k + 1) = 2 * (2 : ℝ) ^ (2 * k) := by rw [pow_succ']
  rw [hpow2]
  have hden_ne : (-1 : ℝ) ^ (k + 2) * (2 * (2 : ℝ) ^ (2 * k)) * Real.pi ^ (2 * k + 2) *
      ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hb3_ne
    · exact pow_ne_zero _ (by norm_num)
    · exact mul_ne_zero two_ne_zero (pow_ne_zero _ two_ne_zero)
    · exact pow_ne_zero _ hpi
  field_simp [hb3_ne, hden_ne]

/-- Zeta-ratio formula for the monic even counterpart `M_{k,ℓ}(z)` for all `k, ℓ : ℕ`:
`M_{k,ℓ}` equals `X ^ (2k + 2) + (-1) ^ ((ℓ + 1)(k + 1))` minus `2 ^ ℓ` times the sum over
`j ∈ Finset.Icc 1 k` of
`(-1) ^ ((ℓ + 1)(k + j)) * (ζ(2j).re * ζ(2k+2-2j).re / ζ(2k+2).re) ^ ℓ * X ^ (2j)`. -/
theorem monicEvenCounterpart_eq_sum_zeta (k ℓ : ℕ) :
    monicEvenCounterpart k ℓ =
      X ^ (2 * k + 2) + C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1))) -
        C ((2 : ℝ) ^ ℓ) *
          ∑ j ∈ Finset.Icc 1 k,
            C ((-1 : ℝ) ^ ((ℓ + 1) * (k + j)) *
              ((riemannZeta ((2 * j : ℕ) : ℂ)).re *
                (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
                (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) ^ ℓ) *
              X ^ (2 * j) := by
  rw [monicEvenCounterpart_def, ramanujanVariantPoly_def, sum_comp, Finset.mul_sum]
  have hsplit : ∀ (f : ℕ → ℝ[X]),
      ∑ j ∈ Finset.range (k + 2), f j =
        f (k + 1) + f 0 + ∑ j ∈ Finset.Icc 1 k, f j := by
    intro f
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hIcc : ∑ j ∈ Finset.Icc 1 k, f j = ∑ i ∈ Finset.range k, f (i + 1) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [add_comm 1 i]
    rw [hIcc]
    ring
  rw [hsplit]
  have hb_ne : ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) ^ ℓ ≠ 0 := by
    refine pow_ne_zero _ ?_
    have h := bernoulli_two_mul_div_factorial_ne_zero (k + 1)
    rwa [show 2 * (k + 1) = 2 * k + 2 by ring] at h
  have htop :
      C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) /
          ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) ^ ℓ) *
        (C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) *
          (((bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ)) *
            ((bernoulli (2 * k + 2 - 2 * (k + 1)) : ℝ) /
              ((2 * k + 2 - 2 * (k + 1)).factorial : ℝ))) ^ ℓ) *
          X ^ (k + 1)).comp (X ^ 2) = X ^ (2 * k + 2) := by
    rw [mul_comp, C_comp, X_pow_comp, ← pow_mul, ← mul_assoc, ← C_mul]
    have hsub : 2 * k + 2 - 2 * (k + 1) = 0 := by omega
    rw [hsub, show 2 * (k + 1) = 2 * k + 2 by ring]
    simp only [bernoulli_zero, Rat.cast_one, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    have h1 : ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) /
        ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) ^ ℓ) *
        ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) *
          ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) ^ ℓ) = 1 := by
      field_simp [hb_ne]
      rw [← pow_mul, show (ℓ + 1) * (k + 1) * 2 = 2 * ((ℓ + 1) * (k + 1)) by ring, pow_mul,
        neg_one_sq, one_pow]
    rw [h1, map_one, one_mul]
  have hbot :
      C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) /
          ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) ^ ℓ) *
        (C ((-1 : ℝ) ^ ((ℓ + 1) * 0) *
          (((bernoulli (2 * 0) : ℝ) / ((2 * 0).factorial : ℝ)) *
            ((bernoulli (2 * k + 2 - 2 * 0) : ℝ) /
              ((2 * k + 2 - 2 * 0).factorial : ℝ))) ^ ℓ) *
          X ^ 0).comp (X ^ 2) = C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1))) := by
    simp only [mul_zero, bernoulli_zero, Rat.cast_one, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_zero, one_mul, Nat.sub_zero, mul_one, C_comp, ← C_mul]
    congr 1
    field_simp [hb_ne]
  have hmid :
      ∑ j ∈ Finset.Icc 1 k,
        C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) /
            ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) ^ ℓ) *
          (C ((-1 : ℝ) ^ ((ℓ + 1) * j) *
            (((bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ)) *
              ((bernoulli (2 * k + 2 - 2 * j) : ℝ) /
                ((2 * k + 2 - 2 * j).factorial : ℝ))) ^ ℓ) *
            X ^ j).comp (X ^ 2) =
        -(C ((2 : ℝ) ^ ℓ) *
          ∑ j ∈ Finset.Icc 1 k,
            C ((-1 : ℝ) ^ ((ℓ + 1) * (k + j)) *
              ((riemannZeta ((2 * j : ℕ) : ℂ)).re *
                (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
                (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) ^ ℓ) *
              X ^ (2 * j)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [mul_comp, C_comp, X_pow_comp, ← pow_mul, ← mul_assoc, ← C_mul]
    conv_rhs => rw [← mul_assoc (C (2 ^ ℓ)), ← C_mul, ← neg_mul, ← C_neg]
    congr 2
    have hratio := bernoulli_ratio_eq_neg_two_mul_zeta_ratio hj.1 hj.2
    have hdiv_pow :
        (((bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ)) *
            ((bernoulli (2 * k + 2 - 2 * j) : ℝ) /
              ((2 * k + 2 - 2 * j).factorial : ℝ))) ^ ℓ /
          ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) ^ ℓ =
          (-2) ^ ℓ * ((riemannZeta ((2 * j : ℕ) : ℂ)).re *
            (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
            (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) ^ ℓ := by
      rw [← div_pow, hratio, mul_pow]
    have hsign :
        (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) * (-1 : ℝ) ^ ((ℓ + 1) * j) * (-1 : ℝ) ^ ℓ =
          -((-1 : ℝ) ^ ((ℓ + 1) * (k + j))) := by
      rw [← pow_add, ← pow_add]
      have hexp : (ℓ + 1) * (k + 1) + (ℓ + 1) * j + ℓ =
          (ℓ + 1) * (k + j) + 2 * ℓ + 1 := by ring
      rw [hexp, pow_succ, pow_add, show (-1 : ℝ) ^ (2 * ℓ) = ((-1 : ℝ) ^ 2) ^ ℓ from pow_mul _ 2 ℓ,
        neg_one_sq, one_pow, mul_one, mul_neg_one]
    calc ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) /
            ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) ^ ℓ) *
          ((-1 : ℝ) ^ ((ℓ + 1) * j) *
            (((bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ)) *
              ((bernoulli (2 * k + 2 - 2 * j) : ℝ) /
                ((2 * k + 2 - 2 * j).factorial : ℝ))) ^ ℓ)
        = (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) * (-1 : ℝ) ^ ((ℓ + 1) * j) *
            ((((bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ)) *
              ((bernoulli (2 * k + 2 - 2 * j) : ℝ) /
                ((2 * k + 2 - 2 * j).factorial : ℝ))) ^ ℓ /
              ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) ^ ℓ) := by ring
      _ = (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) * (-1 : ℝ) ^ ((ℓ + 1) * j) *
            ((-2 : ℝ) ^ ℓ * ((riemannZeta ((2 * j : ℕ) : ℂ)).re *
              (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
              (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) ^ ℓ) := by rw [hdiv_pow]
      _ = ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) * (-1 : ℝ) ^ ((ℓ + 1) * j) * (-1 : ℝ) ^ ℓ) *
            ((2 : ℝ) ^ ℓ * ((riemannZeta ((2 * j : ℕ) : ℂ)).re *
              (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
              (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) ^ ℓ) := by
            rw [show (-2 : ℝ) = (-1 : ℝ) * 2 by ring, mul_pow]; ring
      _ = -((2 : ℝ) ^ ℓ * ((-1 : ℝ) ^ ((ℓ + 1) * (k + j)) *
            ((riemannZeta ((2 * j : ℕ) : ℂ)).re *
              (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
              (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) ^ ℓ)) := by rw [hsign]; ring
  rw [htop, hbot, hmid, ← sub_eq_add_neg]

private lemma inv_leadingCoeff_ramanujanVariantPoly (k ℓ : ℕ) :
    ((ramanujanVariantPoly k ℓ).leadingCoeff)⁻¹ =
      (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) /
        ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) ^ ℓ := by
  rw [leadingCoeff_ramanujanVariantPoly, mul_inv, div_eq_mul_inv]
  congr 1
  have hsq : (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) * (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  exact inv_eq_of_mul_eq_one_right hsq

private lemma monicEvenCounterpart_eq_C_inv_mul (k ℓ : ℕ) :
    monicEvenCounterpart k ℓ =
      C ((ramanujanVariantPoly k ℓ).leadingCoeff⁻¹) *
        (ramanujanVariantPoly k ℓ).comp (X ^ 2) := by
  rw [monicEvenCounterpart_def, inv_leadingCoeff_ramanujanVariantPoly]

/-- The polynomial `monicEvenCounterpart k ℓ` is monic for all `k ℓ : ℕ`. -/
@[simp]
theorem monic_monicEvenCounterpart (k ℓ : ℕ) : (monicEvenCounterpart k ℓ).Monic := by
  have hcomp_lc : ((ramanujanVariantPoly k ℓ).comp (X ^ 2)).leadingCoeff =
      (ramanujanVariantPoly k ℓ).leadingCoeff := by
    rw [leadingCoeff_comp (by simp), leadingCoeff_X_pow, one_pow, mul_one]
  have hmul_lc : (ramanujanVariantPoly k ℓ).leadingCoeff⁻¹ *
      ((ramanujanVariantPoly k ℓ).comp (X ^ 2)).leadingCoeff ≠ 0 := by
    rw [hcomp_lc, inv_mul_cancel₀ (leadingCoeff_ramanujanVariantPoly_ne_zero k ℓ)]
    exact one_ne_zero
  rw [monicEvenCounterpart_eq_C_inv_mul, Monic,
    leadingCoeff_mul' (by rwa [leadingCoeff_C]), leadingCoeff_C, hcomp_lc,
    inv_mul_cancel₀ (leadingCoeff_ramanujanVariantPoly_ne_zero k ℓ)]

/-- The natural degree of `monicEvenCounterpart k ℓ` is `2 * k + 2` for all `k ℓ : ℕ`. -/
@[simp, grind =]
theorem natDegree_monicEvenCounterpart (k ℓ : ℕ) :
    (monicEvenCounterpart k ℓ).natDegree = 2 * k + 2 := by
  rw [monicEvenCounterpart_eq_C_inv_mul,
    natDegree_C_mul (inv_ne_zero (leadingCoeff_ramanujanVariantPoly_ne_zero k ℓ)),
    natDegree_comp, natDegree_ramanujanVariantPoly, natDegree_X_pow]
  ring

/-- The polynomial `monicEvenCounterpart k ℓ` is nonzero for all `k ℓ : ℕ`. -/
theorem monicEvenCounterpart_ne_zero (k ℓ : ℕ) : monicEvenCounterpart k ℓ ≠ 0 :=
  (monic_monicEvenCounterpart k ℓ).ne_zero

/-- The constant coefficient of `monicEvenCounterpart k ℓ` equals `(-1) ^ ((ℓ + 1) * (k + 1))`. -/
@[simp, grind =]
theorem coeff_zero_monicEvenCounterpart (k ℓ : ℕ) :
    (monicEvenCounterpart k ℓ).coeff 0 = (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) := by
  rw [monicEvenCounterpart_def, coeff_C_mul, ← expand_eq_comp_X_pow,
    coeff_expand two_pos (ramanujanVariantPoly k ℓ) 0, ite_eq_left (dvd_zero 2), Nat.zero_div,
    coeff_ramanujanVariantPoly_zero]
  have hb_ne : ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) ^ ℓ ≠ 0 := by
    refine pow_ne_zero _ ?_
    have h := bernoulli_two_mul_div_factorial_ne_zero (k + 1)
    rwa [show 2 * (k + 1) = 2 * k + 2 by ring] at h
  exact div_mul_cancel₀ _ hb_ne

/-- Evaluating `monicEvenCounterpart k ℓ` at `0` yields `(-1) ^ ((ℓ + 1) * (k + 1))`. -/
@[simp, grind =]
theorem eval_zero_monicEvenCounterpart (k ℓ : ℕ) :
    (monicEvenCounterpart k ℓ).eval 0 = (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_monicEvenCounterpart]

/-- The constant evaluation `(monicEvenCounterpart k ℓ).eval 0` is nonzero for all `k ℓ : ℕ`. -/
theorem eval_zero_monicEvenCounterpart_ne_zero (k ℓ : ℕ) :
    (monicEvenCounterpart k ℓ).eval 0 ≠ 0 := by
  rw [eval_zero_monicEvenCounterpart]
  exact pow_ne_zero _ (by norm_num)

/-- Evaluating `monicEvenCounterpart k ℓ` at `x : ℝ` equals
`((ramanujanVariantPoly k ℓ).leadingCoeff)⁻¹ * (ramanujanVariantPoly k ℓ).eval (x ^ 2)`. -/
theorem eval_monicEvenCounterpart (k ℓ : ℕ) (x : ℝ) :
    (monicEvenCounterpart k ℓ).eval x =
      (ramanujanVariantPoly k ℓ).leadingCoeff⁻¹ * (ramanujanVariantPoly k ℓ).eval (x ^ 2) := by
  rw [monicEvenCounterpart_eq_C_inv_mul, eval_mul, eval_C, eval_comp, eval_pow, eval_X]

/-- Evaluating `monicEvenCounterpart k ℓ` at `z : ℂ` via `aeval` equals
`((ramanujanVariantPoly k ℓ).leadingCoeff : ℂ)⁻¹ * aeval (z ^ 2) (ramanujanVariantPoly k ℓ)`. -/
theorem aeval_monicEvenCounterpart (k ℓ : ℕ) (z : ℂ) :
    aeval z (monicEvenCounterpart k ℓ) =
      ((ramanujanVariantPoly k ℓ).leadingCoeff : ℂ)⁻¹ *
        aeval (z ^ 2) (ramanujanVariantPoly k ℓ) := by
  rw [monicEvenCounterpart_eq_C_inv_mul, map_mul, aeval_C, aeval_comp, map_pow, aeval_X,
    Complex.coe_algebraMap, Complex.ofReal_inv]

/-- The monic even counterpart `monicEvenCounterpart k ℓ` is an even polynomial:
`(monicEvenCounterpart k ℓ).comp (-X) = monicEvenCounterpart k ℓ`. -/
@[simp, grind =]
theorem monicEvenCounterpart_comp_neg_X (k ℓ : ℕ) :
    (monicEvenCounterpart k ℓ).comp (-X) = monicEvenCounterpart k ℓ := by
  rw [monicEvenCounterpart_def, mul_comp, C_comp, comp_assoc, X_pow_comp, neg_sq]

/-- Evaluating `monicEvenCounterpart k ℓ` at `-x` equals its evaluation at `x` for `x : ℝ`. -/
theorem eval_neg_monicEvenCounterpart (k ℓ : ℕ) (x : ℝ) :
    (monicEvenCounterpart k ℓ).eval (-x) = (monicEvenCounterpart k ℓ).eval x := by
  conv_rhs => rw [← monicEvenCounterpart_comp_neg_X k ℓ]
  rw [eval_comp, eval_neg, eval_X]

/-- Evaluating `monicEvenCounterpart k ℓ` at `-z` via `aeval` equals its evaluation at `z` for
`z : ℂ`. -/
theorem aeval_neg_monicEvenCounterpart (k ℓ : ℕ) (z : ℂ) :
    aeval (-z) (monicEvenCounterpart k ℓ) = aeval z (monicEvenCounterpart k ℓ) := by
  conv_rhs => rw [← monicEvenCounterpart_comp_neg_X k ℓ]
  rw [aeval_comp, map_neg, aeval_X]

/-- The `(2 * j)`-th coefficient of `monicEvenCounterpart k ℓ` equals
`(ramanujanVariantPoly k ℓ).leadingCoeff⁻¹ * (ramanujanVariantPoly k ℓ).coeff j`. -/
theorem coeff_monicEvenCounterpart_two_mul (k ℓ j : ℕ) :
    (monicEvenCounterpart k ℓ).coeff (2 * j) =
      (ramanujanVariantPoly k ℓ).leadingCoeff⁻¹ * (ramanujanVariantPoly k ℓ).coeff j := by
  rw [monicEvenCounterpart_eq_C_inv_mul, coeff_C_mul, ← expand_eq_comp_X_pow,
    coeff_expand_mul' two_pos]

/-- Every odd-degree coefficient of `monicEvenCounterpart k ℓ` vanishes. -/
theorem coeff_monicEvenCounterpart_of_odd {k ℓ n : ℕ} (hn : Odd n) :
    (monicEvenCounterpart k ℓ).coeff n = 0 := by
  rw [monicEvenCounterpart_eq_C_inv_mul, coeff_C_mul, ← expand_eq_comp_X_pow,
    coeff_expand two_pos,
    ite_eq_right (fun h ↦ (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h)) hn), mul_zero]

/-- For `2 * k + 2 < n`, the `n`-th coefficient of `monicEvenCounterpart k ℓ` vanishes. -/
theorem coeff_monicEvenCounterpart_of_gt {k ℓ n : ℕ} (hn : 2 * k + 2 < n) :
    (monicEvenCounterpart k ℓ).coeff n = 0 :=
  coeff_eq_zero_of_natDegree_lt ((natDegree_monicEvenCounterpart k ℓ).symm ▸ hn)

end MonicEvenCounterpart

section ReciprocityAndRoots

private lemma reverse_comp_X_sq {R : Type*} [CommRing R] (p : R[X]) :
    (p.comp (X ^ 2)).reverse = p.reverse.comp (X ^ 2) := by
  rw [← expand_eq_comp_X_pow, ← expand_eq_comp_X_pow]
  ext n
  rw [coeff_reverse, natDegree_expand]
  by_cases hn : n ≤ p.natDegree * 2
  · rw [revAt_le hn, coeff_expand two_pos, coeff_expand two_pos]
    by_cases h2 : 2 ∣ n
    · obtain ⟨j, rfl⟩ := h2
      have h2' : 2 ∣ p.natDegree * 2 - 2 * j := ⟨p.natDegree - j, by omega⟩
      rw [ite_eq_left h2', ite_eq_left (dvd_mul_right 2 j), Nat.mul_div_cancel_left _ two_pos,
        show (p.natDegree * 2 - 2 * j) / 2 = p.natDegree - j by omega,
        coeff_reverse, revAt_le (by omega)]
    · have h2' : ¬ 2 ∣ p.natDegree * 2 - n := by omega
      rw [ite_eq_right h2', ite_eq_right h2]
  · rw [not_le] at hn
    rw [revAt_eq_self_of_lt hn,
      coeff_eq_zero_of_natDegree_lt ((natDegree_expand 2 p).symm ▸ hn),
      coeff_eq_zero_of_natDegree_lt ((natDegree_expand 2 p.reverse).trans_lt
        (lt_of_le_of_lt (Nat.mul_le_mul_right 2 (reverse_natDegree_le p)) hn))]

/-- The polynomial reversal of `ramanujanVariantPoly k ℓ` satisfies
`(ramanujanVariantPoly k ℓ).reverse = C ((-1) ^ ((ℓ + 1) * (k + 1))) * ramanujanVariantPoly k ℓ`. -/
theorem reverse_ramanujanVariantPoly (k ℓ : ℕ) :
    (ramanujanVariantPoly k ℓ).reverse =
      C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1))) * ramanujanVariantPoly k ℓ := by
  ext n
  rw [coeff_reverse, coeff_C_mul, natDegree_ramanujanVariantPoly]
  by_cases hn : n ≤ k + 1
  · rw [revAt_le hn, coeff_ramanujanVariantPoly_of_le (Nat.sub_le _ _),
      coeff_ramanujanVariantPoly_of_le hn]
    have hsub1 : 2 * k + 2 - 2 * (k + 1 - n) = 2 * n := by omega
    have hsub2 : 2 * (k + 1 - n) = 2 * k + 2 - 2 * n := by omega
    rw [hsub1, hsub2, mul_comm ((bernoulli (2 * n) : ℝ) / ((2 * n).factorial : ℝ))]
    have hsign : (-1 : ℝ) ^ ((ℓ + 1) * (k + 1 - n)) =
        (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) * (-1 : ℝ) ^ ((ℓ + 1) * n) := by
      have hexp : (ℓ + 1) * (k + 1 - n) + 2 * ((ℓ + 1) * n) =
          (ℓ + 1) * (k + 1) + (ℓ + 1) * n := by
        zify [hn]
        ring
      calc (-1 : ℝ) ^ ((ℓ + 1) * (k + 1 - n))
          = (-1 : ℝ) ^ ((ℓ + 1) * (k + 1 - n)) * ((-1 : ℝ) ^ 2) ^ ((ℓ + 1) * n) := by
            norm_num
        _ = (-1 : ℝ) ^ ((ℓ + 1) * (k + 1 - n) + 2 * ((ℓ + 1) * n)) := by
            rw [← pow_mul, ← pow_add]
        _ = (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) * (-1 : ℝ) ^ ((ℓ + 1) * n) := by
            rw [hexp, pow_add]
    rw [hsign, mul_assoc]
  · rw [not_le] at hn
    rw [revAt_eq_self_of_lt hn, coeff_ramanujanVariantPoly_of_gt hn, mul_zero]

/-- When `(ℓ + 1) * (k + 1)` is even, `ramanujanVariantPoly k ℓ` is self-reciprocal. -/
theorem isSelfReciprocal_ramanujanVariantPoly {k ℓ : ℕ} (h : Even ((ℓ + 1) * (k + 1))) :
    (ramanujanVariantPoly k ℓ).IsSelfReciprocal := by
  rw [isSelfReciprocal_iff, reverse_ramanujanVariantPoly, h.neg_one_pow, C_1, one_mul]

/-- The polynomial reversal of `monicEvenCounterpart k ℓ` satisfies
`(monicEvenCounterpart k ℓ).reverse = C ((-1) ^ ((ℓ + 1) * (k + 1))) * monicEvenCounterpart k ℓ`. -/
theorem reverse_monicEvenCounterpart (k ℓ : ℕ) :
    (monicEvenCounterpart k ℓ).reverse =
      C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1))) * monicEvenCounterpart k ℓ := by
  rw [monicEvenCounterpart_eq_C_inv_mul, reverse_mul_of_domain, reverse_C, reverse_comp_X_sq,
    reverse_ramanujanVariantPoly, mul_comp, C_comp]
  ring

/-- When `(ℓ + 1) * (k + 1)` is even, `monicEvenCounterpart k ℓ` is self-reciprocal. -/
theorem isSelfReciprocal_monicEvenCounterpart {k ℓ : ℕ} (h : Even ((ℓ + 1) * (k + 1))) :
    (monicEvenCounterpart k ℓ).IsSelfReciprocal := by
  rw [isSelfReciprocal_iff, reverse_monicEvenCounterpart, h.neg_one_pow, C_1, one_mul]

/-- Every classical Ramanujan polynomial `classicalRamanujanPoly k` is self-reciprocal. -/
theorem isSelfReciprocal_classicalRamanujanPoly (k : ℕ) :
    (classicalRamanujanPoly k).IsSelfReciprocal := by
  rw [isSelfReciprocal_iff, classicalRamanujanPoly_eq_comp_X_sq, reverse_comp_X_sq,
    (isSelfReciprocal_ramanujanVariantPoly (even_two_mul (k + 1))).reverse_eq]

private lemma pow_mul_eval₂_inv_of_reverse {A : Type*} [Field A] (p : ℝ[X]) (f : ℝ →+* A)
    {s : ℝ} (hrev : p.reverse = C s * p) (hs : s ^ 2 = 1) {x : A} (hx : x ≠ 0) :
    x ^ p.natDegree * p.eval₂ f x⁻¹ = f s * p.eval₂ f x := by
  have h := eval₂_inv_reverse_mul_pow p f hx
  rw [hrev, eval₂_mul, eval₂_C] at h
  have hsq : f s * f s = 1 := by rw [← map_mul, ← sq, hs, map_one]
  calc x ^ p.natDegree * p.eval₂ f x⁻¹
      = f s * (f s * p.eval₂ f x⁻¹ * x ^ p.natDegree) := by
          rw [← mul_assoc, ← mul_assoc, hsq, one_mul]; ring
    _ = f s * p.eval₂ f x := by rw [h]

private lemma eval₂_inv_eq_zero_iff_of_reverse {A : Type*} [Field A] (p : ℝ[X]) (f : ℝ →+* A)
    {s : ℝ} (hrev : p.reverse = C s * p) (hs : s ≠ 0) {x : A} (hx : x ≠ 0) :
    p.eval₂ f x⁻¹ = 0 ↔ p.eval₂ f x = 0 := by
  have h := eval₂_inv_reverse_eq_zero_iff p f hx
  rw [hrev, eval₂_mul, eval₂_C, mul_eq_zero, or_iff_right ((map_ne_zero f).mpr hs)] at h
  exact h

private lemma neg_one_pow_sq (m : ℕ) : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- Functional equation for `ramanujanVariantPoly k ℓ` at nonzero `x : ℝ`:
`x ^ (k + 1) * (ramanujanVariantPoly k ℓ).eval x⁻¹` equals
`(-1) ^ ((ℓ + 1) * (k + 1)) * (ramanujanVariantPoly k ℓ).eval x`. -/
theorem pow_mul_eval_inv_ramanujanVariantPoly {k ℓ : ℕ} {x : ℝ} (hx : x ≠ 0) :
    x ^ (k + 1) * (ramanujanVariantPoly k ℓ).eval x⁻¹ =
      (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) * (ramanujanVariantPoly k ℓ).eval x := by
  have h := pow_mul_eval₂_inv_of_reverse (ramanujanVariantPoly k ℓ) (RingHom.id ℝ)
    (reverse_ramanujanVariantPoly k ℓ) (neg_one_pow_sq _) hx
  simpa [natDegree_ramanujanVariantPoly] using h

/-- For nonzero `x : ℝ`, `x⁻¹` is a root of `ramanujanVariantPoly k ℓ` if and only if `x` is. -/
theorem eval_inv_ramanujanVariantPoly_eq_zero_iff {k ℓ : ℕ} {x : ℝ} (hx : x ≠ 0) :
    (ramanujanVariantPoly k ℓ).eval x⁻¹ = 0 ↔ (ramanujanVariantPoly k ℓ).eval x = 0 :=
  eval₂_inv_eq_zero_iff_of_reverse (ramanujanVariantPoly k ℓ) (RingHom.id ℝ)
    (reverse_ramanujanVariantPoly k ℓ) (pow_ne_zero _ (by norm_num)) hx

/-- Functional equation for `ramanujanVariantPoly k ℓ` at nonzero `z : ℂ`:
`z ^ (k + 1) * aeval z⁻¹ (ramanujanVariantPoly k ℓ)` equals
`(-1) ^ ((ℓ + 1) * (k + 1)) * aeval z (ramanujanVariantPoly k ℓ)`. -/
theorem pow_mul_aeval_inv_ramanujanVariantPoly {k ℓ : ℕ} {z : ℂ} (hz : z ≠ 0) :
    z ^ (k + 1) * aeval z⁻¹ (ramanujanVariantPoly k ℓ) =
      (-1 : ℂ) ^ ((ℓ + 1) * (k + 1)) * aeval z (ramanujanVariantPoly k ℓ) := by
  have h := pow_mul_eval₂_inv_of_reverse (ramanujanVariantPoly k ℓ) (algebraMap ℝ ℂ)
    (reverse_ramanujanVariantPoly k ℓ) (neg_one_pow_sq _) hz
  simpa [natDegree_ramanujanVariantPoly, aeval_def] using h

/-- For nonzero `z : ℂ`, `z⁻¹` is a root of `ramanujanVariantPoly k ℓ` if and only if `z` is. -/
theorem aeval_inv_ramanujanVariantPoly_eq_zero_iff {k ℓ : ℕ} {z : ℂ} (hz : z ≠ 0) :
    aeval z⁻¹ (ramanujanVariantPoly k ℓ) = 0 ↔ aeval z (ramanujanVariantPoly k ℓ) = 0 :=
  eval₂_inv_eq_zero_iff_of_reverse (ramanujanVariantPoly k ℓ) (algebraMap ℝ ℂ)
    (reverse_ramanujanVariantPoly k ℓ) (pow_ne_zero _ (by norm_num)) hz

/-- Functional equation for `monicEvenCounterpart k ℓ` at nonzero `x : ℝ`:
`x ^ (2 * k + 2) * (monicEvenCounterpart k ℓ).eval x⁻¹` equals
`(-1) ^ ((ℓ + 1) * (k + 1)) * (monicEvenCounterpart k ℓ).eval x`. -/
theorem pow_mul_eval_inv_monicEvenCounterpart {k ℓ : ℕ} {x : ℝ} (hx : x ≠ 0) :
    x ^ (2 * k + 2) * (monicEvenCounterpart k ℓ).eval x⁻¹ =
      (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) * (monicEvenCounterpart k ℓ).eval x := by
  have h := pow_mul_eval₂_inv_of_reverse (monicEvenCounterpart k ℓ) (RingHom.id ℝ)
    (reverse_monicEvenCounterpart k ℓ) (neg_one_pow_sq _) hx
  simpa [natDegree_monicEvenCounterpart] using h

/-- For nonzero `x : ℝ`, `x⁻¹` is a root of `monicEvenCounterpart k ℓ` if and only if `x` is. -/
theorem eval_inv_monicEvenCounterpart_eq_zero_iff {k ℓ : ℕ} {x : ℝ} (hx : x ≠ 0) :
    (monicEvenCounterpart k ℓ).eval x⁻¹ = 0 ↔ (monicEvenCounterpart k ℓ).eval x = 0 :=
  eval₂_inv_eq_zero_iff_of_reverse (monicEvenCounterpart k ℓ) (RingHom.id ℝ)
    (reverse_monicEvenCounterpart k ℓ) (pow_ne_zero _ (by norm_num)) hx

/-- Functional equation for `monicEvenCounterpart k ℓ` at nonzero `z : ℂ`:
`z ^ (2 * k + 2) * aeval z⁻¹ (monicEvenCounterpart k ℓ)` equals
`(-1) ^ ((ℓ + 1) * (k + 1)) * aeval z (monicEvenCounterpart k ℓ)`. -/
theorem pow_mul_aeval_inv_monicEvenCounterpart {k ℓ : ℕ} {z : ℂ} (hz : z ≠ 0) :
    z ^ (2 * k + 2) * aeval z⁻¹ (monicEvenCounterpart k ℓ) =
      (-1 : ℂ) ^ ((ℓ + 1) * (k + 1)) * aeval z (monicEvenCounterpart k ℓ) := by
  have h := pow_mul_eval₂_inv_of_reverse (monicEvenCounterpart k ℓ) (algebraMap ℝ ℂ)
    (reverse_monicEvenCounterpart k ℓ) (neg_one_pow_sq _) hz
  simpa [natDegree_monicEvenCounterpart, aeval_def] using h

/-- For nonzero `z : ℂ`, `z⁻¹` is a root of `monicEvenCounterpart k ℓ` if and only if `z` is. -/
theorem aeval_inv_monicEvenCounterpart_eq_zero_iff {k ℓ : ℕ} {z : ℂ} (hz : z ≠ 0) :
    aeval z⁻¹ (monicEvenCounterpart k ℓ) = 0 ↔ aeval z (monicEvenCounterpart k ℓ) = 0 :=
  eval₂_inv_eq_zero_iff_of_reverse (monicEvenCounterpart k ℓ) (algebraMap ℝ ℂ)
    (reverse_monicEvenCounterpart k ℓ) (pow_ne_zero _ (by norm_num)) hz

/-- A complex number `z` is a root of `monicEvenCounterpart k ℓ` if and only if `z ^ 2` is a root
of `ramanujanVariantPoly k ℓ`. -/
theorem aeval_monicEvenCounterpart_eq_zero_iff (k ℓ : ℕ) (z : ℂ) :
    aeval z (monicEvenCounterpart k ℓ) = 0 ↔ aeval (z ^ 2) (ramanujanVariantPoly k ℓ) = 0 := by
  rw [aeval_monicEvenCounterpart, mul_eq_zero,
    or_iff_right (inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (leadingCoeff_ramanujanVariantPoly_ne_zero k ℓ)))]

/-- A real number `x` is a root of `monicEvenCounterpart k ℓ` if and only if `x ^ 2` is a root of
`ramanujanVariantPoly k ℓ`. -/
theorem eval_monicEvenCounterpart_eq_zero_iff (k ℓ : ℕ) (x : ℝ) :
    (monicEvenCounterpart k ℓ).eval x = 0 ↔ (ramanujanVariantPoly k ℓ).eval (x ^ 2) = 0 := by
  rw [eval_monicEvenCounterpart, mul_eq_zero,
    or_iff_right (inv_ne_zero (leadingCoeff_ramanujanVariantPoly_ne_zero k ℓ))]

/-- Over `ℂ`, `ramanujanVariantPoly k ℓ` is separable if and only if `monicEvenCounterpart k ℓ`
is separable. -/
theorem separable_ramanujanVariantPoly_map_complex_iff (k ℓ : ℕ) :
    ((ramanujanVariantPoly k ℓ).map (algebraMap ℝ ℂ)).Separable ↔
      ((monicEvenCounterpart k ℓ).map (algebraMap ℝ ℂ)).Separable := by
  have hu : IsUnit (C (ramanujanVariantPoly k ℓ).leadingCoeff⁻¹) :=
    isUnit_C.mpr (inv_ne_zero (leadingCoeff_ramanujanVariantPoly_ne_zero k ℓ)).isUnit
  rw [separable_map, separable_map, monicEvenCounterpart_eq_C_inv_mul,
    (associated_unit_mul_left ((ramanujanVariantPoly k ℓ).comp (X ^ 2))
      (C (ramanujanVariantPoly k ℓ).leadingCoeff⁻¹) hu).separable_iff,
    ← expand_eq_comp_X_pow, separable_def, separable_def, derivative_expand]
  have hX : IsCoprime (expand ℝ 2 (ramanujanVariantPoly k ℓ)) (2 * (X : ℝ[X])) := by
    have hcoeff : (expand ℝ 2 (ramanujanVariantPoly k ℓ)).coeff 0 ≠ 0 := by
      rw [coeff_expand two_pos, ite_eq_left (dvd_zero 2), Nat.zero_div, coeff_zero_eq_eval_zero]
      exact eval_zero_ramanujanVariantPoly_ne_zero k ℓ
    set P := expand ℝ 2 (ramanujanVariantPoly k ℓ)
    refine ⟨C (P.coeff 0)⁻¹, -(C ((P.coeff 0)⁻¹ * 2⁻¹) * P.divX), ?_⟩
    have hdiv : P - X * P.divX = C (P.coeff 0) :=
      sub_eq_of_eq_add' (X_mul_divX_add P).symm
    calc C (P.coeff 0)⁻¹ * P + (-(C ((P.coeff 0)⁻¹ * 2⁻¹) * P.divX)) * (2 * X)
        = C (P.coeff 0)⁻¹ * (P - C (2⁻¹ : ℝ) * C (2 : ℝ) * (X * P.divX)) := by
          rw [C_mul, ← C_ofNat 2]; ring
      _ = C (P.coeff 0)⁻¹ * (P - X * P.divX) := by
          rw [← C_mul, inv_mul_cancel₀ two_ne_zero, C_1, one_mul]
      _ = 1 := by rw [hdiv, ← C_mul, inv_mul_cancel₀ hcoeff, C_1]
  rw [show ((2 : ℕ) : ℝ[X]) * X ^ (2 - 1) = 2 * X by norm_num, IsCoprime.mul_right_iff,
    isCoprime_expand two_ne_zero, and_iff_left hX]

/-- Every finite set `S : Finset ℂ` has cardinality at most `2 * (S.image (· ^ 2)).card`. -/
theorem card_le_two_mul_card_image_sq (S : Finset ℂ) :
    S.card ≤ 2 * (S.image (· ^ 2)).card := by
  classical
  refine Finset.card_le_mul_card_image S 2 fun w _ ↦ ?_
  by_cases hne : (S.filter fun z ↦ z ^ 2 = w).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    rw [Finset.mem_filter] at hz₀
    have hsub : (S.filter fun z ↦ z ^ 2 = w) ⊆ ({z₀, -z₀} : Finset ℂ) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      have hsq : z ^ 2 = z₀ ^ 2 := hz.2.trans hz₀.2.symm
      rw [sq_eq_sq_iff_eq_or_eq_neg] at hsq
      simp [hsq]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le 2

/-- If `2 * m ≤ S.card` for `S : Finset ℂ`, then `m ≤ (S.image (· ^ 2)).card`. -/
theorem half_card_le_card_image_sq {S : Finset ℂ} {m : ℕ} (hm : 2 * m ≤ S.card) :
    m ≤ (S.image (· ^ 2)).card := by
  have h := card_le_two_mul_card_image_sq S
  omega

/-- If every element of `S : Finset ℂ` lies on the unit circle `‖z‖ = 1`, then every element of
`S.image (· ^ 2)` also lies on the unit circle `‖w‖ = 1`. -/
theorem norm_eq_one_of_mem_image_sq {S : Finset ℂ} (hS : ∀ z ∈ S, ‖z‖ = 1) {w : ℂ}
    (hw : w ∈ S.image (· ^ 2)) : ‖w‖ = 1 := by
  rw [Finset.mem_image] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  rw [norm_pow, hS z hz, one_pow]

end ReciprocityAndRoots

end Papers.arxiv_2507_12080
