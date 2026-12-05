module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiance Tian, Penghui Wang, Zeyou Zhu, "The norms for symmetric and antisymmetric tensor products of
the weighted shift operators", arXiv:2507.17181 (Canadian Journal of Mathematics, 2026-01-26,
DOI: https://doi.org/10.4153/s0008414x26101990), https://arxiv.org/abs/2507.17181.
Original paper copyright (c) 2026 Xiance Tian, Penghui Wang, and Zeyou Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2507_17181.SymmetricShift
public import Papers.arxiv_2507_17181.AntisymmetricShift

import Mathlib.Data.List.TFAE

/-!
# Main Theorem, Shift Examples, and Symmetric Tensor Norm Lower Bounds

Formalization of the main equivalence, classical shift examples, and general symmetric tensor
product norm lower bounds from
*The norms for symmetric and antisymmetric tensor products of the weighted shift operators*
(`Norms_of_symmetric_tensor_of_operators-final-version.tex`),
verified under standard Lean axioms.

## Main declarations

* Mixed forward/adjoint shift families: `Papers.arxiv_2507_17181.mixedSignedExp`,
  `Papers.arxiv_2507_17181.natAbs_mixedSignedExp`,
  `Papers.arxiv_2507_17181.mixedShiftFamily`,
  `Papers.arxiv_2507_17181.mixedShiftFamily_eq_weightedShiftPow`,
  `Papers.arxiv_2507_17181.norm_mixedShiftFamily`.
* Main equivalence & exact norm formula:
  `Papers.arxiv_2507_17181.isRegularWeight_iff_symTensorOp_eq_prod`,
  `Papers.arxiv_2507_17181.isRegularWeight_iff_symTensorOp_mixedShift_eq_prod`,
  `Papers.arxiv_2507_17181.isRegularWeight_iff_altTensorOp_mixedShift_eq_prod`,
  `Papers.arxiv_2507_17181.symTensorOp_mixedShift_eq_prod_iff_altTensorOp_mixedShift_eq_prod`,
  `Papers.arxiv_2507_17181.weightedShift_regularity_tfae`,
  `Papers.arxiv_2507_17181.symTensorOp_mixedShift_opNorm_eq_pow_of_isRegularWeight`,
  `Papers.arxiv_2507_17181.altTensorOp_mixedShift_opNorm_eq_pow_of_isRegularWeight`,
  `Papers.arxiv_2507_17181.symTensorOp_eq_altTensorOp_mixedShift_opNorm_of_isRegularWeight`.
* Classical shift examples: `Papers.arxiv_2507_17181.unilateralMixedShiftFamily`,
  `Papers.arxiv_2507_17181.norm_symTensorOp_unilateralMixedShiftFamily`,
  `Papers.arxiv_2507_17181.norm_altTensorOp_unilateralMixedShiftFamily`,
  `Papers.arxiv_2507_17181.bergmanShiftWeight`,
  `Papers.arxiv_2507_17181.tendsto_bergmanShiftWeight`,
  `Papers.arxiv_2507_17181.isRegularWeight_bergmanShiftWeight`,
  `Papers.arxiv_2507_17181.bddAbove_range_norm_bergmanShiftWeight`,
  `Papers.arxiv_2507_17181.norm_symTensorOp_bergmanShift_eq_one`,
  `Papers.arxiv_2507_17181.norm_altTensorOp_bergmanShift_eq_one`.
* Lower bounds for symmetric tensor products:
  `Papers.arxiv_2507_17181.norm_symTprod_ge_div_sqrt_factorial_mul_prod`,
  `Papers.arxiv_2507_17181.norm_symTprod_eq_div_sqrt_factorial_mul_prod_of_pairwise_ortho`,
  `Papers.arxiv_2507_17181.unitSphere_nonempty`,
  `Papers.arxiv_2507_17181.bddAbove_prod_norm_apply_unitSphere`,
  `Papers.arxiv_2507_17181.div_sqrt_factorial_mul_sSup_unitSphere_le_norm_symTensorOp`.
* Joint non-vacuity witness: `Papers.arxiv_2507_17181.main_results_joint_witness_lp`.

## Source correspondence

* Section 1 (`\label{thm1.1}`, lines 158–170): `isRegularWeight_iff_symTensorOp_eq_prod`,
  `isRegularWeight_iff_symTensorOp_mixedShift_eq_prod`,
  `isRegularWeight_iff_altTensorOp_mixedShift_eq_prod`,
  `symTensorOp_mixedShift_eq_prod_iff_altTensorOp_mixedShift_eq_prod`,
  `weightedShift_regularity_tfae`,
  `symTensorOp_mixedShift_opNorm_eq_pow_of_isRegularWeight`,
  `altTensorOp_mixedShift_opNorm_eq_pow_of_isRegularWeight`,
  `symTensorOp_eq_altTensorOp_mixedShift_opNorm_of_isRegularWeight`.
* Section 1 (Remark 1.4, lines 171–180): `unilateralMixedShiftFamily`,
  `norm_symTensorOp_unilateralMixedShiftFamily`, `norm_altTensorOp_unilateralMixedShiftFamily`,
  `bergmanShiftWeight`, `tendsto_bergmanShiftWeight`, `isRegularWeight_bergmanShiftWeight`,
  `norm_symTensorOp_bergmanShift_eq_one`, `norm_altTensorOp_bergmanShift_eq_one`.
* Section 4 (`\label{prop3.1}`, lines 1178–1220):
  `norm_symTprod_ge_div_sqrt_factorial_mul_prod`,
  `norm_symTprod_eq_div_sqrt_factorial_mul_prod_of_pairwise_ortho`,
  `unitSphere_nonempty`, `bddAbove_prod_norm_apply_unitSphere`,
  `div_sqrt_factorial_mul_sSup_unitSphere_le_norm_symTensorOp`.

## Formalization Notes

* For `\label{thm1.1}`, the reverse implications `(2) ⇒ (1)` and `(3) ⇒ (1)` proved in
  `SymmetricShift` and `AntisymmetricShift` use the unequal exponents `(l_1, l_2) = (1, 0)` in
  place of the equal-exponent step in the printed proof.
* For `\label{prop3.1}` (lines 1193–1194), the printed proof treats symmetric pure basis tensors
  `e_{i_1} ⊙ ... ⊙ e_{i_n}` as pairwise orthogonal across all tuples `(i_1, ..., i_n) ∈ ℕ^n`,
  whereas permutation-equivalent tuples produce equal symmetric pure tensors. The statement itself
  is true and is proved here via the exact inductive orthogonal decomposition in
  `InnerProductSpace.div_sqrt_factorial_mul_prod_norm_le_norm_symTprod`.
-/

public section

noncomputable section

open Filter InnerProductSpace
open scoped Finset InnerProduct InnerProductSpace Nat Topology

namespace Papers.arxiv_2507_17181

/-! ### Mixed forward/adjoint shift power family -/

section MixedShiftFamily

/-- Signed integer exponent corresponding to taking `l r` forward shift powers for indices
`r.1 < k` and `l r` adjoint shift powers for indices `k ≤ r.1`. -/
def mixedSignedExp {n : ℕ} (k : ℕ) (l : Fin n → ℕ) (r : Fin n) : ℤ :=
  if r.1 < k then (l r : ℤ) else -(l r : ℤ)

/-- Unfolding identity for `mixedSignedExp`. -/
theorem mixedSignedExp_def {n : ℕ} (k : ℕ) (l : Fin n → ℕ) (r : Fin n) :
    mixedSignedExp k l r = if r.1 < k then (l r : ℤ) else -(l r : ℤ) := by rfl

/-- The absolute value of `mixedSignedExp k l r` equals `l r`. -/
@[simp]
theorem natAbs_mixedSignedExp {n : ℕ} (k : ℕ) (l : Fin n → ℕ) (r : Fin n) :
    (mixedSignedExp k l r).natAbs = l r := by
  rw [mixedSignedExp_def]; split_ifs <;> simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Mixed tuple of forward weighted-shift powers (`r.1 < k`) followed by adjoint weighted-shift
powers (`k ≤ r.1`). -/
def mixedShiftFamily (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun m ↦ ‖α m‖)) {n : ℕ} (k : ℕ) (l : Fin n → ℕ) (r : Fin n) :
    H →L[ℂ] H :=
  if r.1 < k then weightedShift e α hα ^ l r else (weightedShift e α hα)† ^ l r

/-- Unfolding identity for `mixedShiftFamily`. -/
theorem mixedShiftFamily_def (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun m ↦ ‖α m‖)) {n : ℕ} (k : ℕ) (l : Fin n → ℕ) (r : Fin n) :
    mixedShiftFamily e α hα k l r =
      if r.1 < k then weightedShift e α hα ^ l r else (weightedShift e α hα)† ^ l r := by rfl

/-- Forward-index evaluation of `mixedShiftFamily`. -/
@[simp]
theorem mixedShiftFamily_of_lt (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun m ↦ ‖α m‖)) {n : ℕ} (k : ℕ) (l : Fin n → ℕ) {r : Fin n}
    (hr : r.1 < k) :
    mixedShiftFamily e α hα k l r = weightedShift e α hα ^ l r :=
  ite_eq_left_iff.mpr fun h ↦ absurd hr h

/-- Adjoint-index evaluation of `mixedShiftFamily`. -/
@[simp]
theorem mixedShiftFamily_of_ge (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun m ↦ ‖α m‖)) {n : ℕ} (k : ℕ) (l : Fin n → ℕ) {r : Fin n}
    (hr : k ≤ r.1) :
    mixedShiftFamily e α hα k l r = (weightedShift e α hα)† ^ l r :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hr)

/-- Every entry of `mixedShiftFamily` agrees with `weightedShiftPow` at `mixedSignedExp`,
including at zero exponents where `S^0 = (S†)^0 = 1`. -/
theorem mixedShiftFamily_eq_weightedShiftPow (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun m ↦ ‖α m‖)) {n : ℕ} (k : ℕ) (l : Fin n → ℕ) (r : Fin n) :
    mixedShiftFamily e α hα k l r = weightedShiftPow e α hα (mixedSignedExp k l r) := by
  rw [mixedShiftFamily_def, mixedSignedExp_def, weightedShiftPow_def]
  by_cases hr : r.1 < k
  · simp [hr]
  · by_cases hl : l r = 0
    · simp [hr, hl]
    · simp [hr, hl]

/-- Operator norm of each factor of `mixedShiftFamily`. -/
@[simp]
theorem norm_mixedShiftFamily (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun m ↦ ‖α m‖)) {n : ℕ} (k : ℕ) (l : Fin n → ℕ) (r : Fin n) :
    ‖mixedShiftFamily e α hα k l r‖ = ‖weightedShift e α hα ^ l r‖ := by
  rw [mixedShiftFamily_eq_weightedShiftPow, norm_weightedShiftPow, natAbs_mixedSignedExp]

end MixedShiftFamily

/-! ### Main regularity equivalence and exact operator norm -/

section MainEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma mixedShiftFamily_one_one_zero (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun m ↦ ‖α m‖)) :
    mixedShiftFamily e α hα 1 ![1, 0] = ![weightedShift e α hα, ContinuousLinearMap.id ℂ H] := by
  ext r x
  fin_cases r
  · rw [mixedShiftFamily_of_lt _ _ _ _ _ (by decide)]
    simp [pow_one]
  · rw [mixedShiftFamily_of_ge _ _ _ _ _ (by decide)]
    simp [pow_zero]

omit [CompleteSpace H] in
private lemma prod_norm_shiftPow_one_zero (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun m ↦ ‖α m‖)) :
    ∏ r : Fin 2, ‖weightedShift e α hα ^ (![1, 0] r)‖ = ‖weightedShift e α hα‖ := by
  have : Nontrivial H := ⟨⟨e 0, 0, e.orthonormal.ne_zero 0⟩⟩
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_one, pow_zero]
  change ‖weightedShift e α hα‖ * ‖ContinuousLinearMap.id ℂ H‖ = ‖weightedShift e α hα‖
  rw [ContinuousLinearMap.norm_id, mul_one]

/-- A convergent weight `α` is regular if and only if the symmetric tensor product norm of
arbitrary signed powers of `weightedShift e α hα` factors as the product of factor norms for all
`n ≥ 2`. -/
theorem isRegularWeight_iff_symTensorOp_eq_prod (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Filter.Tendsto α Filter.atTop (𝓝 μ)) :
    IsRegularWeight α ↔ ∀ (n : ℕ), 2 ≤ n → ∀ l : Fin n → ℤ,
      ‖InnerProductSpace.symTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖ =
        ∏ r : Fin n, ‖weightedShiftPow e α hα (l r)‖ :=
  ⟨fun hreg _ _ l ↦ symTensorOp_weightedShiftPow_opNorm_eq_of_isRegularWeight e hα htend hreg l,
    isRegularWeight_of_symTensorOp_eq_prod e hα htend⟩

/-- A convergent weight `α` is regular if and only if every mixed symmetric tensor product of
forward and adjoint powers of `weightedShift e α hα` has operator norm equal to the product of
the individual factor norms for all `n ≥ 2`. -/
theorem isRegularWeight_iff_symTensorOp_mixedShift_eq_prod (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Filter.Tendsto α Filter.atTop (𝓝 μ)) :
    IsRegularWeight α ↔ ∀ (n : ℕ), 2 ≤ n → ∀ (k : ℕ), k ≤ n → ∀ l : Fin n → ℕ,
      ‖InnerProductSpace.symTensorOp (mixedShiftFamily e α hα k l)‖ =
        ∏ r : Fin n, ‖weightedShift e α hα ^ l r‖ := by
  refine ⟨fun hreg n _ k _ l ↦ ?_, fun hprod ↦ ?_⟩
  · have hfam : mixedShiftFamily e α hα k l =
        fun r ↦ weightedShiftPow e α hα (mixedSignedExp k l r) :=
      funext fun r ↦ mixedShiftFamily_eq_weightedShiftPow e α hα k l r
    rw [hfam, symTensorOp_weightedShiftPow_opNorm_eq_of_isRegularWeight e hα htend hreg]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [norm_weightedShiftPow, natAbs_mixedSignedExp]
  · have h2 := hprod 2 le_rfl 1 (by decide) ![1, 0]
    rw [mixedShiftFamily_one_one_zero, prod_norm_shiftPow_one_zero] at h2
    exact isRegularWeight_of_symTensorOp_weightedShift_id_eq e hα htend h2

/-- A convergent weight `α` is regular if and only if every mixed antisymmetric tensor product of
forward and adjoint powers of `weightedShift e α hα` has operator norm equal to the product of
the individual factor norms for all `n ≥ 2`. -/
theorem isRegularWeight_iff_altTensorOp_mixedShift_eq_prod (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Filter.Tendsto α Filter.atTop (𝓝 μ)) :
    IsRegularWeight α ↔ ∀ (n : ℕ), 2 ≤ n → ∀ (k : ℕ), k ≤ n → ∀ l : Fin n → ℕ,
      ‖InnerProductSpace.altTensorOp (mixedShiftFamily e α hα k l)‖ =
        ∏ r : Fin n, ‖weightedShift e α hα ^ l r‖ := by
  refine ⟨fun hreg n _ k _ l ↦ ?_, fun hprod ↦ ?_⟩
  · have hfam : mixedShiftFamily e α hα k l =
        fun r ↦ weightedShiftPow e α hα (mixedSignedExp k l r) :=
      funext fun r ↦ mixedShiftFamily_eq_weightedShiftPow e α hα k l r
    rw [hfam, altTensorOp_weightedShiftPow_opNorm_eq_of_isRegularWeight e hα htend hreg]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [norm_weightedShiftPow, natAbs_mixedSignedExp]
  · by_contra hnot
    have h2 := hprod 2 le_rfl 1 (by decide) ![1, 0]
    rw [mixedShiftFamily_one_one_zero, prod_norm_shiftPow_one_zero] at h2
    exact (opNorm_altTensorOp_weightedShift_id_lt_of_not_isRegularWeight e hα htend hnot).ne h2

/-- Norm multiplicativity for all mixed symmetric tensor products of forward and adjoint powers of
a convergent weighted shift is equivalent to norm multiplicativity for all mixed antisymmetric
tensor products. -/
theorem symTensorOp_mixedShift_eq_prod_iff_altTensorOp_mixedShift_eq_prod
    (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ} (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Filter.Tendsto α Filter.atTop (𝓝 μ)) :
    (∀ (n : ℕ), 2 ≤ n → ∀ (k : ℕ), k ≤ n → ∀ l : Fin n → ℕ,
      ‖InnerProductSpace.symTensorOp (mixedShiftFamily e α hα k l)‖ =
        ∏ r : Fin n, ‖weightedShift e α hα ^ l r‖) ↔
    (∀ (n : ℕ), 2 ≤ n → ∀ (k : ℕ), k ≤ n → ∀ l : Fin n → ℕ,
      ‖InnerProductSpace.altTensorOp (mixedShiftFamily e α hα k l)‖ =
        ∏ r : Fin n, ‖weightedShift e α hα ^ l r‖) :=
  (isRegularWeight_iff_symTensorOp_mixedShift_eq_prod e hα htend).symm.trans
    (isRegularWeight_iff_altTensorOp_mixedShift_eq_prod e hα htend)

/-- TFAE equivalence characterizing weight regularity of a convergent weighted shift in terms of
multiplicativity of both symmetric and antisymmetric mixed tensor product operator norms. -/
theorem weightedShift_regularity_tfae (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Filter.Tendsto α Filter.atTop (𝓝 μ)) :
    List.TFAE
      [ IsRegularWeight α,
        ∀ (n : ℕ), 2 ≤ n → ∀ (k : ℕ), k ≤ n → ∀ l : Fin n → ℕ,
          ‖InnerProductSpace.symTensorOp (mixedShiftFamily e α hα k l)‖ =
            ∏ r : Fin n, ‖weightedShift e α hα ^ l r‖,
        ∀ (n : ℕ), 2 ≤ n → ∀ (k : ℕ), k ≤ n → ∀ l : Fin n → ℕ,
          ‖InnerProductSpace.altTensorOp (mixedShiftFamily e α hα k l)‖ =
            ∏ r : Fin n, ‖weightedShift e α hα ^ l r‖ ] := by
  tfae_have 1 ↔ 2 := isRegularWeight_iff_symTensorOp_mixedShift_eq_prod e hα htend
  tfae_have 1 ↔ 3 := isRegularWeight_iff_altTensorOp_mixedShift_eq_prod e hα htend
  tfae_finish

/-- Exact operator norm formula for a mixed symmetric tensor product of forward and adjoint powers
of a regular weighted shift converging to `μ`. -/
theorem symTensorOp_mixedShift_opNorm_eq_pow_of_isRegularWeight (e : HilbertBasis ℕ ℂ H)
    {α : ℕ → ℂ} (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Filter.Tendsto α Filter.atTop (𝓝 μ)) (hreg : IsRegularWeight α)
    {n : ℕ} (k : ℕ) (l : Fin n → ℕ) :
    ‖InnerProductSpace.symTensorOp (mixedShiftFamily e α hα k l)‖ =
      ‖μ‖ ^ ∑ r : Fin n, l r := by
  have hfam : mixedShiftFamily e α hα k l =
      fun r ↦ weightedShiftPow e α hα (mixedSignedExp k l r) :=
    funext fun r ↦ mixedShiftFamily_eq_weightedShiftPow e α hα k l r
  rw [hfam, symTensorOp_weightedShiftPow_opNorm_eq_pow_of_isRegularWeight e hα htend hreg]
  simp only [natAbs_mixedSignedExp]

/-- Exact operator norm formula for a mixed antisymmetric tensor product of forward and adjoint
powers of a regular weighted shift converging to `μ`. -/
theorem altTensorOp_mixedShift_opNorm_eq_pow_of_isRegularWeight (e : HilbertBasis ℕ ℂ H)
    {α : ℕ → ℂ} (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Filter.Tendsto α Filter.atTop (𝓝 μ)) (hreg : IsRegularWeight α)
    {n : ℕ} (k : ℕ) (l : Fin n → ℕ) :
    ‖InnerProductSpace.altTensorOp (mixedShiftFamily e α hα k l)‖ =
      ‖μ‖ ^ ∑ r : Fin n, l r := by
  have hfam : mixedShiftFamily e α hα k l =
      fun r ↦ weightedShiftPow e α hα (mixedSignedExp k l r) :=
    funext fun r ↦ mixedShiftFamily_eq_weightedShiftPow e α hα k l r
  rw [hfam, altTensorOp_weightedShiftPow_opNorm_eq_pow e hα htend hreg]
  simp only [natAbs_mixedSignedExp]

/-- For a regular weighted shift converging to `μ`, the symmetric and antisymmetric mixed tensor
product operator norms coincide and both equal `‖μ‖ ^ ∑ r, l r` (where `‖μ‖ = lim |α_i|`). -/
theorem symTensorOp_eq_altTensorOp_mixedShift_opNorm_of_isRegularWeight (e : HilbertBasis ℕ ℂ H)
    {α : ℕ → ℂ} (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Filter.Tendsto α Filter.atTop (𝓝 μ)) (hreg : IsRegularWeight α)
    {n : ℕ} (k : ℕ) (l : Fin n → ℕ) :
    ‖InnerProductSpace.symTensorOp (mixedShiftFamily e α hα k l)‖ =
      ‖InnerProductSpace.altTensorOp (mixedShiftFamily e α hα k l)‖ ∧
    ‖InnerProductSpace.altTensorOp (mixedShiftFamily e α hα k l)‖ =
      ‖μ‖ ^ ∑ r : Fin n, l r := by
  have hsym := symTensorOp_mixedShift_opNorm_eq_pow_of_isRegularWeight e hα htend hreg k l
  have halt := altTensorOp_mixedShift_opNorm_eq_pow_of_isRegularWeight e hα htend hreg k l
  exact ⟨hsym.trans halt.symm, halt⟩

end MainEquivalence

/-! ### Unilateral shift and weighted Bergman shift examples -/

section ShiftExamples

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Mixed tuple of forward powers (`r.1 < k`) and adjoint powers (`k ≤ r.1`) of the unilateral
forward shift `unilateralShift e`. -/
def unilateralMixedShiftFamily (e : HilbertBasis ℕ ℂ H) {n : ℕ} (k : ℕ) (l : Fin n → ℕ)
    (r : Fin n) : H →L[ℂ] H :=
  if r.1 < k then unilateralShift e ^ l r else (unilateralShift e)† ^ l r

/-- Unfolding identity for `unilateralMixedShiftFamily`. -/
theorem unilateralMixedShiftFamily_def (e : HilbertBasis ℕ ℂ H) {n : ℕ} (k : ℕ)
    (l : Fin n → ℕ) (r : Fin n) :
    unilateralMixedShiftFamily e k l r =
      if r.1 < k then unilateralShift e ^ l r else (unilateralShift e)† ^ l r := by rfl

private lemma unilateralMixedShiftFamily_eq_mixedShiftFamily (e : HilbertBasis ℕ ℂ H) {n : ℕ}
    (k : ℕ) (l : Fin n → ℕ) :
    unilateralMixedShiftFamily e k l =
      mixedShiftFamily e (fun _ ↦ 1) (bddAbove_range_norm_const 1) k l := by
  ext r x
  rw [unilateralMixedShiftFamily_def, mixedShiftFamily_def, unilateralShift_def]

/-- Any mixed symmetric tensor product of forward and adjoint powers of the unilateral shift has
operator norm `1`. -/
theorem norm_symTensorOp_unilateralMixedShiftFamily (e : HilbertBasis ℕ ℂ H) {n : ℕ} (k : ℕ)
    (l : Fin n → ℕ) :
    ‖InnerProductSpace.symTensorOp (unilateralMixedShiftFamily e k l)‖ = 1 := by
  rw [unilateralMixedShiftFamily_eq_mixedShiftFamily,
    symTensorOp_mixedShift_opNorm_eq_pow_of_isRegularWeight e (bddAbove_range_norm_const 1)
      tendsto_const_nhds isRegularWeight_const_one k l]
  simp

/-- Any mixed antisymmetric tensor product of forward and adjoint powers of the unilateral shift
has operator norm `1`. -/
theorem norm_altTensorOp_unilateralMixedShiftFamily (e : HilbertBasis ℕ ℂ H) {n : ℕ} (k : ℕ)
    (l : Fin n → ℕ) :
    ‖InnerProductSpace.altTensorOp (unilateralMixedShiftFamily e k l)‖ = 1 := by
  rw [unilateralMixedShiftFamily_eq_mixedShiftFamily,
    altTensorOp_mixedShift_opNorm_eq_pow_of_isRegularWeight e (bddAbove_range_norm_const 1)
      tendsto_const_nhds isRegularWeight_const_one k l]
  simp

/-- Weight sequence `m ↦ √((m + 1) / (m + 1 + γ))` of the weighted Bergman shift with parameter
`γ ≥ 0` (covering the Hardy shift at `γ = 0` and standard Bergman shift at `γ = 1`). -/
def bergmanShiftWeight (γ : ℝ) (m : ℕ) : ℂ :=
  Complex.ofReal (Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 1 + γ)))

/-- Unfolding identity for `bergmanShiftWeight`. -/
theorem bergmanShiftWeight_def (γ : ℝ) (m : ℕ) :
    bergmanShiftWeight γ m =
      Complex.ofReal (Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 1 + γ))) := by rfl

/-- For `γ ≥ 0`, the weighted Bergman shift weight converges to `1`. -/
theorem tendsto_bergmanShiftWeight {γ : ℝ} (hγ : 0 ≤ γ) :
    Filter.Tendsto (bergmanShiftWeight γ) Filter.atTop (𝓝 1) := by
  have hden : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) + 1 + γ) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop γ
      (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
  have hdiv : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / ((m : ℝ) + 1 + γ))
      Filter.atTop (𝓝 1) := by
    have hsub : Filter.Tendsto (fun m : ℕ ↦ 1 - γ / ((m : ℝ) + 1 + γ))
        Filter.atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
    rw [sub_zero] at hsub
    refine hsub.congr fun m ↦ ?_
    have hpos : (0 : ℝ) < (m : ℝ) + 1 + γ := by positivity
    field_simp [hpos.ne']
    ring
  have hsqrt : Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 1 + γ)))
      Filter.atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
  have hfun : bergmanShiftWeight γ =
      fun m : ℕ ↦ Complex.ofReal (Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 1 + γ))) :=
    funext (bergmanShiftWeight_def γ)
  rw [hfun]
  simpa only [Function.comp_def, Complex.ofReal_one] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp hsqrt

/-- For `γ ≥ 0`, the weighted Bergman shift weight sequence has bounded norm range. -/
theorem bddAbove_range_norm_bergmanShiftWeight {γ : ℝ} (hγ : 0 ≤ γ) :
    BddAbove (Set.range fun m ↦ ‖bergmanShiftWeight γ m‖) :=
  bddAbove_range_norm_of_tendsto (tendsto_bergmanShiftWeight hγ)

/-- For `γ ≥ 0`, the weighted Bergman shift weight sequence is regular. -/
theorem isRegularWeight_bergmanShiftWeight {γ : ℝ} (hγ : 0 ≤ γ) :
    IsRegularWeight (bergmanShiftWeight γ) := by
  refine (isRegularWeight_iff_norm_le (tendsto_bergmanShiftWeight hγ)).mpr fun m ↦ ?_
  rw [bergmanShiftWeight_def, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_one]
  exact Real.sqrt_le_one.mpr (by rw [div_le_one (by positivity)]; linarith)

/-- Any mixed symmetric tensor product of forward and adjoint powers of a weighted Bergman shift
with `γ ≥ 0` has operator norm `1`. -/
theorem norm_symTensorOp_bergmanShift_eq_one (e : HilbertBasis ℕ ℂ H) {γ : ℝ} (hγ : 0 ≤ γ)
    (hα : BddAbove (Set.range fun m ↦ ‖bergmanShiftWeight γ m‖)) {n : ℕ} (k : ℕ)
    (l : Fin n → ℕ) :
    ‖InnerProductSpace.symTensorOp (mixedShiftFamily e (bergmanShiftWeight γ) hα k l)‖ = 1 := by
  rw [symTensorOp_mixedShift_opNorm_eq_pow_of_isRegularWeight e hα
    (tendsto_bergmanShiftWeight hγ) (isRegularWeight_bergmanShiftWeight hγ) k l]
  simp

/-- Any mixed antisymmetric tensor product of forward and adjoint powers of a weighted Bergman shift
with `γ ≥ 0` has operator norm `1`. -/
theorem norm_altTensorOp_bergmanShift_eq_one (e : HilbertBasis ℕ ℂ H) {γ : ℝ} (hγ : 0 ≤ γ)
    (hα : BddAbove (Set.range fun m ↦ ‖bergmanShiftWeight γ m‖)) {n : ℕ} (k : ℕ)
    (l : Fin n → ℕ) :
    ‖InnerProductSpace.altTensorOp (mixedShiftFamily e (bergmanShiftWeight γ) hα k l)‖ = 1 := by
  rw [altTensorOp_mixedShift_opNorm_eq_pow_of_isRegularWeight e hα
    (tendsto_bergmanShiftWeight hγ) (isRegularWeight_bergmanShiftWeight hγ) k l]
  simp

end ShiftExamples

/-! ### Lower bounds for symmetric tensor products -/

section LowerBounds

/-- General lower bound `(n!)^(-1/2) * ∏ r, ‖x r‖ ≤ ‖symTprod ℂ x‖` on symmetric pure tensors.
-/
theorem norm_symTprod_ge_div_sqrt_factorial_mul_prod {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} (x : Fin n → H) :
    (Real.sqrt (n.factorial : ℝ))⁻¹ * ∏ r : Fin n, ‖x r‖ ≤
      ‖InnerProductSpace.symTprod ℂ x‖ :=
  InnerProductSpace.div_sqrt_factorial_mul_prod_norm_le_norm_symTprod x

/-- Sharpness of the symmetric pure-tensor lower bound on pairwise orthogonal families. -/
theorem norm_symTprod_eq_div_sqrt_factorial_mul_prod_of_pairwise_ortho {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} {x : Fin n → H}
    (horth : Pairwise fun r s ↦ ⟪x r, x s⟫_ℂ = 0) :
    ‖InnerProductSpace.symTprod ℂ x‖ =
      (Real.sqrt (n.factorial : ℝ))⁻¹ * ∏ r : Fin n, ‖x r‖ := by
  have hsum : ∑ σ : Equiv.Perm (Fin n), ∏ r : Fin n, ⟪x r, x (σ r)⟫_ℂ =
      ∏ r : Fin n, ⟪x r, x r⟫_ℂ := by
    refine Finset.sum_eq_single (1 : Equiv.Perm (Fin n)) (fun σ _ hσ ↦ ?_) (fun h ↦ absurd
      (Finset.mem_univ _) h)
    have hex : ∃ r : Fin n, σ r ≠ r := by
      by_contra hcon
      push Not at hcon
      exact hσ (Equiv.ext hcon)
    obtain ⟨r, hr⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ r) (horth hr.symm)
  have hinner_self : ∀ r : Fin n, ⟪x r, x r⟫_ℂ = ((‖x r‖ ^ 2 : ℝ) : ℂ) := fun r ↦ by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x r)]; push_cast; rfl
  have hsq : ‖InnerProductSpace.symTprod ℂ x‖ ^ 2 =
      ((Real.sqrt (n.factorial : ℝ))⁻¹ * ∏ r : Fin n, ‖x r‖) ^ 2 := by
    have hre : ‖InnerProductSpace.symTprod ℂ x‖ ^ 2 =
        RCLike.re ⟪InnerProductSpace.symTprod ℂ x, InnerProductSpace.symTprod ℂ x⟫_ℂ :=
      (inner_self_eq_norm_sq _).symm
    rw [hre, InnerProductSpace.inner_symTprod_symTprod, hsum]
    simp_rw [hinner_self]
    have hcoe : ((n.factorial : ℂ)⁻¹) * ∏ r : Fin n, ((‖x r‖ ^ 2 : ℝ) : ℂ) =
        (((n.factorial : ℝ)⁻¹ * ∏ r : Fin n, ‖x r‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcoe, RCLike.re_to_complex, Complex.ofReal_re, mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), Finset.prod_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- The unit sphere `{x : H | ‖x‖ = 1}` is nonempty in any nontrivial inner product space. -/
theorem unitSphere_nonempty {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] : ({x : H | ‖x‖ = 1}).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_⟩
  rw [Set.mem_ofPred_eq, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- The function `x ↦ ∏ r, ‖A r x‖` is bounded above on the unit sphere `{x : H | ‖x‖ = 1}`. -/
theorem bddAbove_prod_norm_apply_unitSphere {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} (A : Fin n → (H →L[ℂ] H)) :
    BddAbove ((fun x : H ↦ ∏ r : Fin n, ‖A r x‖) '' {x : H | ‖x‖ = 1}) := by
  refine ⟨∏ r : Fin n, ‖A r‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Set.mem_ofPred_eq] at hx
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦
    (ContinuousLinearMap.le_opNorm (A r) x).trans (by rw [hx, mul_one])

/-- Operator-norm lower bound `(n!)^(-1/2) * sup_{‖x‖=1} ∏ r, ‖A r x‖ ≤ ‖symTensorOp A‖` on any
nontrivial complex inner product space. -/
theorem div_sqrt_factorial_mul_sSup_unitSphere_le_norm_symTensorOp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] {n : ℕ}
    (A : Fin n → (H →L[ℂ] H)) :
    (Real.sqrt (n.factorial : ℝ))⁻¹ *
        sSup ((fun x : H ↦ ∏ r : Fin n, ‖A r x‖) '' {x : H | ‖x‖ = 1}) ≤
      ‖InnerProductSpace.symTensorOp A‖ := by
  have hsqrt_pos : 0 < Real.sqrt (n.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hne : ((fun x : H ↦ ∏ r : Fin n, ‖A r x‖) '' {x : H | ‖x‖ = 1}).Nonempty :=
    unitSphere_nonempty.image _
  have hsup : sSup ((fun x : H ↦ ∏ r : Fin n, ‖A r x‖) '' {x : H | ‖x‖ = 1}) ≤
      Real.sqrt (n.factorial : ℝ) * ‖InnerProductSpace.symTensorOp A‖ := by
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_ofPred_eq] at hx
    have hpt :=
      div_sqrt_factorial_mul_prod_norm_le_norm_symTensorOp_of_norm_eq_one A hx
    have hmul := mul_le_mul_of_nonneg_left hpt hsqrt_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at hmul
  have hinv := mul_le_mul_of_nonneg_left hsup (inv_nonneg.mpr hsqrt_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul] at hinv

end LowerBounds

/-! ### Joint intended-domain non-vacuity witness -/

section JointWitness

/-- Joint intended-domain non-vacuity witness on `lp (fun _ : ℕ ↦ ℂ) 2` instantiating the
standard Bergman shift (`γ = 1`) and verifying the main regularity equivalence, the unilateral and
Bergman shift evaluations, the symmetric pure-tensor lower bound with strict sharpness on
`![e 0, e 1]`, and the unit-sphere operator-norm lower bound simultaneously. -/
theorem main_results_joint_witness_lp :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let e : HilbertBasis ℕ ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
    let α : ℕ → ℂ := bergmanShiftWeight 1
    ∃ hα : BddAbove (Set.range fun m ↦ ‖α m‖),
      Filter.Tendsto α Filter.atTop (𝓝 1) ∧
      IsRegularWeight α ∧
      weightedShift e α hα ≠ unilateralShift e ∧
      (∀ (n : ℕ), 2 ≤ n → ∀ (k : ℕ), k ≤ n → ∀ l : Fin n → ℕ,
        ‖InnerProductSpace.symTensorOp (mixedShiftFamily e α hα k l)‖ =
          ∏ r : Fin n, ‖weightedShift e α hα ^ l r‖ ∧
        ‖InnerProductSpace.altTensorOp (mixedShiftFamily e α hα k l)‖ =
          ∏ r : Fin n, ‖weightedShift e α hα ^ l r‖) ∧
      (∀ {n : ℕ} (k : ℕ) (l : Fin n → ℕ),
        ‖InnerProductSpace.symTensorOp (mixedShiftFamily e α hα k l)‖ = 1 ∧
        ‖InnerProductSpace.altTensorOp (mixedShiftFamily e α hα k l)‖ = 1) ∧
      (∀ {n : ℕ} (k : ℕ) (l : Fin n → ℕ),
        ‖InnerProductSpace.symTensorOp (unilateralMixedShiftFamily e k l)‖ = 1 ∧
        ‖InnerProductSpace.altTensorOp (unilateralMixedShiftFamily e k l)‖ = 1) ∧
      ‖InnerProductSpace.symTprod ℂ ![e 0, e 1]‖ =
        (Real.sqrt ((2 : ℕ).factorial : ℝ))⁻¹ * ∏ r : Fin 2, ‖![e 0, e 1] r‖ ∧
      (Real.sqrt ((2 : ℕ).factorial : ℝ))⁻¹ * ∏ r : Fin 2, ‖![e 0, e 0] r‖ <
        ‖InnerProductSpace.symTprod ℂ ![e 0, e 0]‖ ∧
      BddAbove ((fun x : H ↦ ∏ r : Fin 2, ‖mixedShiftFamily e α hα 1 ![1, 1] r x‖) ''
        {x : H | ‖x‖ = 1}) ∧
      0 < sSup ((fun x : H ↦ ∏ r : Fin 2, ‖mixedShiftFamily e α hα 1 ![1, 1] r x‖) ''
        {x : H | ‖x‖ = 1}) ∧
      (Real.sqrt ((2 : ℕ).factorial : ℝ))⁻¹ *
          sSup ((fun x : H ↦ ∏ r : Fin 2, ‖mixedShiftFamily e α hα 1 ![1, 1] r x‖) ''
            {x : H | ‖x‖ = 1}) ≤
        ‖InnerProductSpace.symTensorOp (mixedShiftFamily e α hα 1 ![1, 1])‖ := by
  intro H e α
  have : Nontrivial H := ⟨⟨e 0, 0, e.orthonormal.ne_zero 0⟩⟩
  have hγ : (0 : ℝ) ≤ 1 := zero_le_one
  have htend : Filter.Tendsto α Filter.atTop (𝓝 1) := tendsto_bergmanShiftWeight hγ
  have hreg : IsRegularWeight α := isRegularWeight_bergmanShiftWeight hγ
  have hα : BddAbove (Set.range fun m ↦ ‖α m‖) := bddAbove_range_norm_bergmanShiftWeight hγ
  have horth01 : Pairwise fun r s : Fin 2 ↦ ⟪![e 0, e 1] r, ![e 0, e 1] s⟫_ℂ = 0 := by
    intro r s hrs
    fin_cases r <;> fin_cases s
    · exact absurd rfl hrs
    · exact e.orthonormal.inner_eq_zero (by decide)
    · exact e.orthonormal.inner_eq_zero (by decide)
    · exact absurd rfl hrs
  have hsharp := norm_symTprod_eq_div_sqrt_factorial_mul_prod_of_pairwise_ortho horth01
  have hconst_vec : (![e 0, e 0] : Fin 2 → H) = fun _ ↦ e 0 := by
    ext r; fin_cases r <;> rfl
  have hstrict : (Real.sqrt ((2 : ℕ).factorial : ℝ))⁻¹ * ∏ r : Fin 2, ‖![e 0, e 0] r‖ <
      ‖InnerProductSpace.symTprod ℂ ![e 0, e 0]‖ := by
    rw [hconst_vec, InnerProductSpace.norm_symTprod_const, Fin.prod_univ_two,
      e.orthonormal.norm_eq_one 0, one_pow, mul_one, mul_one, Nat.factorial_two, Nat.cast_ofNat]
    exact inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
  have hne_shift : weightedShift e α hα ≠ unilateralShift e := by
    intro heq
    have hn := congrArg (fun T : H →L[ℂ] H ↦ ‖T (e 0)‖) heq
    rw [weightedShift_basis, unilateralShift_basis, norm_smul, e.orthonormal.norm_eq_one,
      mul_one] at hn
    dsimp [α] at hn
    rw [bergmanShiftWeight_def, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hn
    rw [Real.sq_sqrt (by positivity), one_pow] at hsq
    norm_num at hsq
  let A : Fin 2 → (H →L[ℂ] H) := mixedShiftFamily e α hα 1 ![1, 1]
  have hAe1 : 0 < ∏ r : Fin 2, ‖A r (e 1)‖ := by
    rw [Fin.prod_univ_two]
    have h0 : A 0 (e 1) = α 1 • e 2 := by
      dsimp [A]
      rw [mixedShiftFamily_of_lt _ _ _ _ _ (by decide), Matrix.cons_val_zero, pow_one,
        weightedShift_basis]
    have h1 : A 1 (e 1) = star (α 0) • e 0 := by
      dsimp [A]
      rw [mixedShiftFamily_of_ge _ _ _ _ _ (by decide), Matrix.cons_val_one,
        Matrix.cons_val_fin_one, pow_one, weightedShift_adjoint_basis_succ]; rfl
    rw [h0, h1, norm_smul, norm_smul, norm_star, e.orthonormal.norm_eq_one,
      e.orthonormal.norm_eq_one, mul_one, mul_one]
    have hα0_pos : 0 < ‖α 0‖ := by
      dsimp [α]
      rw [bergmanShiftWeight_def, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_pos.mpr (by norm_num)
    have hα1_pos : 0 < ‖α 1‖ := by
      dsimp [α]
      rw [bergmanShiftWeight_def, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_pos.mpr (by norm_num)
    exact mul_pos hα1_pos hα0_pos
  have hsup_pos : 0 < sSup ((fun x : H ↦ ∏ r : Fin 2, ‖A r x‖) '' {x : H | ‖x‖ = 1}) :=
    lt_of_lt_of_le hAe1 (le_csSup (bddAbove_prod_norm_apply_unitSphere A)
      ⟨e 1, e.orthonormal.norm_eq_one 1, rfl⟩)
  refine ⟨hα, htend, hreg, hne_shift, ?_, ?_, ?_, hsharp, hstrict,
    bddAbove_prod_norm_apply_unitSphere A, hsup_pos,
    div_sqrt_factorial_mul_sSup_unitSphere_le_norm_symTensorOp A⟩
  · intro n hn k hk l
    exact ⟨(isRegularWeight_iff_symTensorOp_mixedShift_eq_prod e hα htend).mp hreg n hn k hk l,
      (isRegularWeight_iff_altTensorOp_mixedShift_eq_prod e hα htend).mp hreg n hn k hk l⟩
  · intro n k l
    exact ⟨norm_symTensorOp_bergmanShift_eq_one e hγ hα k l,
      norm_altTensorOp_bergmanShift_eq_one e hγ hα k l⟩
  · intro n k l
    exact ⟨norm_symTensorOp_unilateralMixedShiftFamily e k l,
      norm_altTensorOp_unilateralMixedShiftFamily e k l⟩

end JointWitness

end Papers.arxiv_2507_17181
