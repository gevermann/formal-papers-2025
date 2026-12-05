module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ann Paterson, Jennifer Pestana, Victorita
   Dolean, "An Iterative Block Matrix Inversion (IBMI) Algorithm for Symmetric Positive Definite
   Matrices with Applications to Covariance Matrices", arXiv:2502.06377,
   https://arxiv.org/abs/2502.06377, DOI: https://doi.org/10.1137/25m1732076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06377.Convergence

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Counterexamples for Theorem 3.2 Proof Steps (`arXiv:2502.06377`, §3)

This module constructs genuine `3 × 3` symmetric positive definite witnesses showing why two
intermediate steps in the printed proof of Theorem 3.2 in `Revised_IBMI_Paper.tex` (Section 3,
lines 640 and 652) require repair, while confirming that both parts of the theorem statement itself
hold (as proved in `Papers.arxiv_2502_06377.Convergence`).

## Main declarations

- `exists_posDef_twoBlockIterMatrix_l2_opNorm_gt_one`: a `3 × 3` SPD matrix `A` and two-block
  partition `(I₁, I₂)` with `‖M‖₂ ≥ 5 / 2 > 1` (so `‖M‖₂ ^ (2 * r) → +∞` and does not converge to
  `0`, refuting line 652), even though `ρ(M) < 1`, `‖M ^ r‖₂ ^ 2 → 0`, and IBMI converges to `A⁻¹`.
- `exists_posDef_twoBlock_error_l2_opNorm_strict_lt`: a `3 × 3` SPD matrix `A`, two-block partition
  `(I₁, I₂)`, and SPD initial guess `S₀` with strict inequality
  `‖H̃_{I₂}^{(1, 2)} - H_{I₂}‖₂ < ‖M ^ 1‖₂ ^ 2 * ‖H̃_{I₂}^{(0, 2)} - H_{I₂}‖₂` (refuting the
  equality `=` on line 640).

## Source correspondence

Corresponds to `Revised_IBMI_Paper.tex` (`arXiv:2502.06377`):
- Section 3, Theorem 3.2 proof, line 640 (`=` vs `≤` in the norm bound):
  `exists_posDef_twoBlock_error_l2_opNorm_strict_lt`.
- Section 3, Theorem 3.2 proof, line 652 (`‖M‖₂ ^ (2 * r) → 0` vs `‖M ^ r‖₂ ^ 2 → 0`):
  `exists_posDef_twoBlockIterMatrix_l2_opNorm_gt_one`.
-/

public section

namespace Papers.arxiv_2502_06377

open Filter Matrix
open scoped Matrix.Norms.L2Operator Topology

section ProofErrataCounterexamples

private noncomputable def counterexampleA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 1 / 2
    | 1, 0 => 1 / 2
    | 0, 2 => 1 / 20
    | 2, 0 => 1 / 20
    | 1, 1 => 1
    | 2, 2 => 1 / 100
    | _, _ => 0

private def counterexampleI₁ : Finset (Fin 3) := {0}
private def counterexampleI₂ : Finset (Fin 3) := {1, 2}

private lemma sum_subIn₁ (f : SubIn counterexampleI₁ → ℝ) :
    ∑ k : SubIn counterexampleI₁, f k = f ⟨0, by decide⟩ := by
  refine Fintype.sum_eq_single (⟨0, by decide⟩ : SubIn counterexampleI₁) fun x hx ↦ ?_
  exfalso
  exact hx (Subtype.ext (Finset.mem_singleton.mp x.2))

private lemma sum_subIn₂ (f : SubIn counterexampleI₂ → ℝ) :
    ∑ k : SubIn counterexampleI₂, f k = f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  have huniv :
      (Finset.univ : Finset (SubIn counterexampleI₂)) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨k, hk⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    fin_cases k <;> simp [counterexampleI₂] at hk ⊢
  rw [huniv, Finset.sum_pair (by decide)]

private lemma counterexampleA_isSymm : counterexampleA.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [counterexampleA]

private lemma counterexampleA_posDef : counterexampleA.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos counterexampleA_isSymm fun x hx ↦ ?_
  have hquad :
      star x ⬝ᵥ (counterexampleA *ᵥ x) =
        1 / 2 * (x 0) ^ 2 + (1 / 2 * x 0 + x 1) ^ 2 + (1 / 2 * x 0 + 1 / 10 * x 2) ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_three, star_trivial, counterexampleA,
      Matrix.of_apply]
    norm_num
    ring
  rw [hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2])
  rcases hne with h0 | h1 | h2
  · have hpos : 0 < 1 / 2 * (x 0) ^ 2 := by positivity
    nlinarith [sq_nonneg (1 / 2 * x 0 + x 1), sq_nonneg (1 / 2 * x 0 + 1 / 10 * x 2)]
  · by_cases h0 : x 0 = 0
    · rw [h0]
      have hpos : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (1 / 10 * x 2)]
    · have hpos : 0 < 1 / 2 * (x 0) ^ 2 := by positivity
      nlinarith [sq_nonneg (1 / 2 * x 0 + x 1), sq_nonneg (1 / 2 * x 0 + 1 / 10 * x 2)]
  · by_cases h0 : x 0 = 0
    · rw [h0]
      have hpos : 0 < (1 / 10 * x 2) ^ 2 := by positivity
      nlinarith [sq_nonneg (x 1)]
    · have hpos : 0 < 1 / 2 * (x 0) ^ 2 := by positivity
      nlinarith [sq_nonneg (1 / 2 * x 0 + x 1), sq_nonneg (1 / 2 * x 0 + 1 / 10 * x 2)]

private lemma counterexample_isPartitionTwo :
    IsPartitionTwo counterexampleI₁ counterexampleI₂ := by
  rw [isPartitionTwo_def]
  refine ⟨by decide, ?_⟩
  ext i
  fin_cases i <;> simp [counterexampleI₁, counterexampleI₂]

private lemma counterexample_inv_subIn₁ :
    (subIn counterexampleA counterexampleI₁)⁻¹ = 1 := by
  refine Matrix.inv_eq_right_inv ?_
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have hi0 : i = 0 := Finset.mem_singleton.mp hi
  have hj0 : j = 0 := Finset.mem_singleton.mp hj
  subst hi0; subst hj0
  rw [Matrix.mul_apply, sum_subIn₁, subIn_apply, Matrix.one_apply_eq]
  norm_num [counterexampleA]

private lemma counterexample_inv_subIn₂ :
    (subIn counterexampleA counterexampleI₂)⁻¹ =
      Matrix.of fun i j : SubIn counterexampleI₂ ↦
        if i = j then (if i.1 = 1 then (1 : ℝ) else 100) else 0 := by
  refine Matrix.inv_eq_right_inv ?_
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [Matrix.mul_apply, sum_subIn₂]
  simp only [subIn_apply, Matrix.of_apply, Matrix.one_apply, Subtype.mk.injEq]
  fin_cases i <;> fin_cases j <;>
    simp [counterexampleI₂, counterexampleA] at hi hj ⊢

private lemma counterexample_iterMatrix_apply (i j : SubIn counterexampleI₂) :
    twoBlockIterMatrix counterexampleA counterexampleI₁ counterexampleI₂ i j =
      if i.1 = 1 then (if j.1 = 1 then 1 / 4 else 1 / 40)
      else (if j.1 = 1 then 5 / 2 else 1 / 4) := by
  rw [twoBlockIterMatrix_def, counterexample_inv_subIn₁, counterexample_inv_subIn₂]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  simp only [Matrix.mul_apply, sum_subIn₁, sum_subIn₂, Matrix.of_apply, subCross_apply,
    Matrix.one_apply_eq, Subtype.mk.injEq]
  fin_cases i <;> fin_cases j <;>
    simp [counterexampleI₂, counterexampleA] at hi hj ⊢ <;> norm_num

private lemma counterexample_iterMatrix_norm_ge :
    (5 / 2 : ℝ) ≤ ‖twoBlockIterMatrix counterexampleA counterexampleI₁ counterexampleI₂‖ := by
  have h := norm_apply_le_l2_opNorm
    (twoBlockIterMatrix counterexampleA counterexampleI₁ counterexampleI₂)
    ⟨2, by decide⟩ ⟨1, by decide⟩
  rw [counterexample_iterMatrix_apply] at h
  norm_num [Real.norm_eq_abs] at h
  exact h

/-- **Non-contractive Euclidean operator norm witness**: there exists a `3 × 3` symmetric positive
definite matrix `A` and two-block partition `(I₁, I₂)` such that
`5 / 2 ≤ ‖twoBlockIterMatrix A I₁ I₂‖`, so `‖M‖₂ ^ (2 * r) → +∞` (and does not tend to `0`),
while `spectralRadius ℂ (M.map Complex.ofRealHom) < 1`, `‖M ^ r‖₂ → 0`, and the IBMI algorithm
nevertheless converges to `A⁻¹` from `S₀ = 1`. -/
theorem exists_posDef_twoBlockIterMatrix_l2_opNorm_gt_one :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (I₁ I₂ : Finset (Fin 3)),
      A.PosDef ∧ IsPartitionTwo I₁ I₂ ∧
        (5 / 2 : ℝ) ≤ ‖twoBlockIterMatrix A I₁ I₂‖ ∧
        Tendsto (fun r : ℕ ↦ ‖twoBlockIterMatrix A I₁ I₂‖ ^ (2 * r)) atTop atTop ∧
        ¬ Tendsto (fun r : ℕ ↦ ‖twoBlockIterMatrix A I₁ I₂‖ ^ (2 * r)) atTop (𝓝 0) ∧
        spectralRadius ℂ ((twoBlockIterMatrix A I₁ I₂).map Complex.ofRealHom) < 1 ∧
        Tendsto (fun r : ℕ ↦ ‖(twoBlockIterMatrix A I₁ I₂) ^ r‖ ^ 2) atTop (𝓝 0) ∧
        Tendsto (fun r : ℕ ↦ ibmiState A (twoBlockFamily I₁ I₂) 1 r 1) atTop (𝓝 A⁻¹) := by
  set M := twoBlockIterMatrix counterexampleA counterexampleI₁ counterexampleI₂
  have hgt : (1 : ℝ) < ‖M‖ := lt_of_lt_of_le (by norm_num) counterexample_iterMatrix_norm_ge
  have hmul : Tendsto (fun r : ℕ ↦ 2 * r) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hatTop : Tendsto (fun r : ℕ ↦ ‖M‖ ^ (2 * r)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hgt).comp hmul
  refine ⟨counterexampleA, counterexampleI₁, counterexampleI₂, counterexampleA_posDef,
    counterexample_isPartitionTwo, counterexample_iterMatrix_norm_ge, hatTop,
    not_tendsto_nhds_of_tendsto_atTop hatTop 0,
    spectralRadius_twoBlockIterMatrix_lt_one counterexampleA_posDef counterexample_isPartitionTwo,
    ?_, tendsto_twoBlock_ibmiState_one counterexampleA_posDef counterexample_isPartitionTwo 1⟩
  simpa only [zero_pow (by decide : 2 ≠ 0)] using
    (tendsto_l2_opNorm_twoBlockIterMatrix_pow counterexampleA_posDef
      counterexample_isPartitionTwo).pow 2

/-- **Strict submultiplicativity witness**: there exist a `3 × 3` symmetric positive definite matrix
`A`, two-block partition `(I₁, I₂)`, and SPD initial guess `S₀` for which
`‖H̃_{I₂}^{(1, 2)} - H_{I₂}‖₂ < ‖M ^ 1‖₂ ^ 2 * ‖H̃_{I₂}^{(0, 2)} - H_{I₂}‖₂`, showing that the
intermediate operator-norm estimate is a strict inequality in general. -/
theorem exists_posDef_twoBlock_error_l2_opNorm_strict_lt :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (I₁ I₂ : Finset (Fin 3))
      (S₀ : Matrix (SubOut (twoBlockFamily I₁ I₂ 0)) (SubOut (twoBlockFamily I₁ I₂ 0)) ℝ),
      A.PosDef ∧ IsPartitionTwo I₁ I₂ ∧ S₀.PosDef ∧
        ‖subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ 1 1) I₂ - subIn A⁻¹ I₂‖ <
          ‖(twoBlockIterMatrix A I₁ I₂) ^ 1‖ ^ 2 *
            ‖subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ 0 1) I₂ - subIn A⁻¹ I₂‖ := by
  let v : SubIn counterexampleI₂ → ℝ := fun i ↦ if i.1 = 1 then 1 else -10
  let E₀ : Matrix (SubIn counterexampleI₂) (SubIn counterexampleI₂) ℝ := vecMulVec v v
  let S₀_in : Matrix (SubIn counterexampleI₂) (SubIn counterexampleI₂) ℝ :=
    subIn counterexampleA⁻¹ counterexampleI₂ + E₀
  let e := subOutEquivIn₁ counterexample_isPartitionTwo
  let S₀ : Matrix (SubOut (twoBlockFamily counterexampleI₁ counterexampleI₂ 0))
      (SubOut (twoBlockFamily counterexampleI₁ counterexampleI₂ 0)) ℝ :=
    S₀_in.reindex e.symm e.symm
  have hE₀_psd : E₀.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j; simp [E₀, vecMulVec_apply, mul_comm]
    · have hq : star x ⬝ᵥ (E₀ *ᵥ x) = (v ⬝ᵥ x) ^ 2 := by
        simp only [dotProduct, mulVec, E₀, vecMulVec_apply, star_trivial, Finset.mul_sum,
          Finset.sum_mul, sq]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hq]
      exact sq_nonneg _
  have hS₀_in_pd : S₀_in.PosDef :=
    (posDef_subIn counterexampleA_posDef.inv counterexampleI₂).add_posSemidef hE₀_psd
  have hS₀_pd : S₀.PosDef := by
    change (S₀_in.reindex e.symm e.symm).PosDef
    simpa only [Matrix.reindex_apply, Equiv.symm_symm] using hS₀_in_pd.submatrix e.injective
  have hinit :
      subIn (ibmiState counterexampleA (twoBlockFamily counterexampleI₁ counterexampleI₂) S₀ 0 1)
          counterexampleI₂ -
        subIn counterexampleA⁻¹ counterexampleI₂ = E₀ := by
    have h0 :
        subIn (ibmiState counterexampleA (twoBlockFamily counterexampleI₁ counterexampleI₂) S₀ 0 1)
            counterexampleI₂ = S₀_in := by
      rw [subIn_eq_reindex_subOut₁ counterexample_isPartitionTwo]
      have hso :
          subOut (ibmiState counterexampleA (twoBlockFamily counterexampleI₁ counterexampleI₂)
              S₀ 0 1) counterexampleI₁ = S₀_in.reindex e.symm e.symm :=
        subOut_ibmiState_zero counterexampleA
          (twoBlockFamily counterexampleI₁ counterexampleI₂) S₀ 1
      change (subOut (ibmiState counterexampleA
        (twoBlockFamily counterexampleI₁ counterexampleI₂) S₀ 0 1) counterexampleI₁).reindex e e =
        S₀_in
      rw [hso]
      ext i j
      simp [Matrix.reindex_apply]
    rw [h0]
    simp [S₀_in]
  have hME₀ : twoBlockIterMatrix counterexampleA counterexampleI₁ counterexampleI₂ * E₀ = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.mul_apply, sum_subIn₂]
    simp only [counterexample_iterMatrix_apply, E₀, vecMulVec_apply, v, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp [counterexampleI₂] at hi hj ⊢ <;> norm_num
  have hE₀_norm : (1 : ℝ) ≤ ‖E₀‖ := by
    have h := norm_apply_le_l2_opNorm E₀ ⟨1, by decide⟩ ⟨1, by decide⟩
    simp only [E₀, vecMulVec_apply, v, ite_true, mul_one, Real.norm_eq_abs, abs_one] at h
    exact h
  have hM_norm : (5 / 2 : ℝ) ≤ ‖twoBlockIterMatrix counterexampleA counterexampleI₁
      counterexampleI₂‖ := counterexample_iterMatrix_norm_ge
  refine ⟨counterexampleA, counterexampleI₁, counterexampleI₂, S₀, counterexampleA_posDef,
    counterexample_isPartitionTwo, hS₀_pd, ?_⟩
  rw [twoBlock_subIn₂_error_eq counterexampleA_posDef counterexample_isPartitionTwo S₀ 1, hinit,
    pow_one, hME₀, Matrix.zero_mul, norm_zero]
  have hMpos : (0 : ℝ) < ‖twoBlockIterMatrix counterexampleA counterexampleI₁
      counterexampleI₂‖ ^ 2 := by nlinarith
  have hEpos : (0 : ℝ) < ‖E₀‖ := by linarith
  exact mul_pos hMpos hEpos

end ProofErrataCounterexamples

end Papers.arxiv_2502_06377
