/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Mingyao Cui, "Observation
   Matrix Design for Densifying MIMO Channel Estimation via 2D Ice Filling", arXiv:2510.08887
   (v1), https://arxiv.org/abs/2510.08887v1, DOI: https://doi.org/10.1109/TSP.2026.3657342. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_08887/README.md.
-/

public import Papers.arxiv_2510_08887.ChannelModel

import PaperLib.Analysis.Matrix.UnitarySVD
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Combiner Orthogonality Reduction & Mutual-Information Invariance

Formalization of the tall-SVD orthonormal polar-factor reduction and combiner-orthogonality
invariance for hybrid MIMO channel-estimation mutual information from Zhang and Cui,
*Observation Matrix Design for Densifying MIMO Channel Estimation via 2D Ice Filling*,
`arXiv:2510.08887v1` (DOI `10.1109/TSP.2026.3657342`), under standard Lean axioms.

## Main declarations

- **Orthogonal-projection expansion**: `channelMutualInfoBits_eq_sum_proj`,
  `exists_orthonormal_polar_factor`, `whiteNoiseMIBits_eq_channelMutualInfoBits_of_orthonormal`,
  `channelMutualInfoBits_eq_whiteNoiseMIBits_of_tall_svd`.
- **Optimality invariance**: `iSup_channelMutualInfoBits_fixedPrecoder_eq_orthonormal`,
  `iSup_channelMutualInfoBits_eq_orthonormal`.
- **Non-vacuity witness**: `exists_fin_two_channel_orthogonality_witness`.

## Source correspondence

- Section III.A & Appendix B (`lemma:Orth_W`, `appendix:Orth_W`, `eq:Orth_W_derivation`):
  Lemma 2 combiner-orthogonality constraint `W_qᴴ W_q = I_{N_RF}` preserving optimal mutual
  information `I(y; h)`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2510_08887

/-! ### Combiner Orthogonality Reduction (`lemma:Orth_W`, `eq:Orth_W_derivation`) -/

section CombinerOrthogonality

private lemma mul_nonsing_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma nonsing_inv_mul_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma cfc_sqrt_isHermitian {N_T N_R : ℕ}
    (M : Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ) : (CFC.sqrt M).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian

private lemma cfc_sqrt_posDef {N_T N_R : ℕ}
    {M : Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ} (hM : M.PosDef) :
    (CFC.sqrt M).PosDef := by
  have hpsd : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hunit : IsUnit (CFC.sqrt M) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    have hdet : M.det = 0 := by rw [← hsq, Matrix.det_mul, h0, mul_zero]
    exact ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit).ne_zero hdet
  exact hpsd.posDef_iff_isUnit.mpr hunit

/-- Orthogonal-projection decomposition of `channelMutualInfoBits`: for `σsq ≠ 0` and invertible
Gram blocks `(W q)ᴴ * W q`, `channelMutualInfoBits` equals
`log₂ Re det(I + (1/σ²) ∑_q ((v_q^* v_qᵀ) ⊗ (W_q (W_qᴴ W_q)⁻¹ W_qᴴ)) Σ_h)`. -/
theorem channelMutualInfoBits_eq_sum_proj {N_T N_R N_RF Q : ℕ}
    (SigmaH : Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ)
    {σsq : ℝ} (hσ : σsq ≠ 0) (v : Fin Q → Fin N_T → ℂ)
    {W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ} (hW : ∀ q, IsUnit ((W q)ᴴ * W q)) :
    channelMutualInfoBits SigmaH (obsBlockMatrix v W) (noiseCovMatrix σsq W) =
      Real.logb 2 ((1 + ((σsq : ℂ)⁻¹ • ∑ q : Fin Q,
        (Matrix.vecMulVec (star (v q)) (v q)) ⊗ₖ
          (W q * ((W q)ᴴ * W q)⁻¹ * (W q)ᴴ)) * SigmaH).det).re := by
  rw [channelMutualInfoBits_def]
  have hdet : (1 + (noiseCovMatrix σsq W)⁻¹ * (obsBlockMatrix v W)ᴴ * SigmaH *
      obsBlockMatrix v W).det =
      (1 + obsBlockMatrix v W * (noiseCovMatrix σsq W)⁻¹ *
        (obsBlockMatrix v W)ᴴ * SigmaH).det := by
    have h := Matrix.det_one_add_mul_comm
      ((noiseCovMatrix σsq W)⁻¹ * (obsBlockMatrix v W)ᴴ * SigmaH) (obsBlockMatrix v W)
    simpa [Matrix.mul_assoc] using h
  rw [hdet, obsBlockMatrix_mul_noiseCovMatrix_inv_mul_conjTranspose hσ v hW]

/-- Tall-SVD orthonormal polar factor: if `W : Matrix (Fin N_R) (Fin N_RF) ℂ` has full column
rank (`IsUnit (Wᴴ * W)`), then `N_RF ≤ N_R` and there exists an isometric matrix
`U : Matrix (Fin N_R) (Fin N_RF) ℂ` with `Uᴴ * U = 1` and `W * (Wᴴ * W)⁻¹ * Wᴴ = U * Uᴴ`. -/
theorem exists_orthonormal_polar_factor {N_R N_RF : ℕ}
    {W : Matrix (Fin N_R) (Fin N_RF) ℂ} (hW : IsUnit (Wᴴ * W)) :
    N_RF ≤ N_R ∧ ∃ U : Matrix (Fin N_R) (Fin N_RF) ℂ,
      Uᴴ * U = 1 ∧ W * (Wᴴ * W)⁻¹ * Wᴴ = U * Uᴴ := by
  have hle : N_RF ≤ N_R := by
    have hr1 : (Wᴴ * W).rank = N_RF := by
      simpa using Matrix.rank_of_isUnit (Wᴴ * W) hW
    have hr2 : (Wᴴ * W).rank ≤ W.rank := Matrix.rank_mul_le_right Wᴴ W
    have hr3 : W.rank ≤ N_R := Matrix.rank_le_height W
    omega
  refine ⟨hle, ?_⟩
  let e : Fin N_RF ⊕ Fin (N_R - N_RF) ≃ Fin N_R :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hle)).toEquiv
  let A : Matrix (Fin N_RF ⊕ Fin (N_R - N_RF)) (Fin N_RF) ℂ := W.submatrix e id
  obtain ⟨U_full, V, σ, _, hA⟩ := Matrix.exists_unitary_tall_svd A
  let U : Matrix (Fin N_R) (Fin N_RF) ℂ := U_full.1.submatrix e.symm Sum.inl
  have hU_left : U_full.1ᴴ * U_full.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U_full.2
  have hV_left :
      (V : Matrix (Fin N_RF) (Fin N_RF) ℂ)ᴴ * (V : Matrix (Fin N_RF) (Fin N_RF) ℂ) = 1 :=
    Unitary.coe_star_mul_self V
  have hU : Uᴴ * U = 1 := by
    ext i j
    have hmul := congrFun (congrFun hU_left (Sum.inl i)) (Sum.inl j)
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.one_apply, Sum.inl.injEq] at hmul ⊢
    rw [← hmul]
    exact e.symm.sum_comp fun r ↦ star (U_full.1 r (Sum.inl i)) * U_full.1 r (Sum.inl j)
  let D : Matrix (Fin N_RF) (Fin N_RF) ℂ := Matrix.diagonal fun i ↦ (σ i : ℂ)
  have hW_fac : W = U * D * (V : Matrix (Fin N_RF) (Fin N_RF) ℂ)ᴴ := by
    ext r c
    have hsub := congrArg (fun M : Matrix _ _ ℂ ↦ M (e.symm r) c) hA
    have hA_eq : A (e.symm r) c = W r c := by simp [A]
    have hUD : ∀ j,
        (∑ k, U_full.1 (e.symm r) k *
          (Matrix.diagonal fun i ↦ (σ i : ℂ)).fromRows
            (0 : Matrix (Fin (N_R - N_RF)) (Fin N_RF) ℂ) k j) =
          (∑ k, U r k * D k j) := fun j ↦ by
      simp [U, D]
    rw [hA_eq] at hsub
    rw [hsub]
    simp only [Matrix.mul_apply]
    congr 1; funext j; congr 1; exact hUD j
  have hgram : Aᴴ * A = Wᴴ * W := by
    ext i j
    simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    exact e.sum_comp fun r ↦ star (W r i) * W r j
  have hgram_svd : Wᴴ * W =
      (V : Matrix (Fin N_RF) (Fin N_RF) ℂ) * Matrix.diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : ℂ)) *
        (V : Matrix (Fin N_RF) (Fin N_RF) ℂ)ᴴ := by
    rw [← hgram]
    exact Matrix.conjTranspose_mul_self_of_tall_svd hU_left hA
  have hσ_ne : ∀ i, σ i ≠ 0 := by
    intro i hi
    have hD_unit : IsUnit (Matrix.diagonal fun k : Fin N_RF ↦ ((σ k ^ 2 : ℝ) : ℂ)) := by
      have hV_unit : IsUnit (V : Matrix (Fin N_RF) (Fin N_RF) ℂ) := Unitary.isUnit_coe
      have h1 : Matrix.diagonal (fun k : Fin N_RF ↦ ((σ k ^ 2 : ℝ) : ℂ)) =
          (V : Matrix _ _ ℂ)ᴴ * (Wᴴ * W) * (V : Matrix _ _ ℂ) := by
        rw [hgram_svd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV_left, Matrix.one_mul,
          Matrix.mul_assoc, hV_left, Matrix.mul_one]
      rw [h1]
      exact (hV_unit.star.mul hW).mul hV_unit
    have hdet0 : (Matrix.diagonal fun k : Fin N_RF ↦ ((σ k ^ 2 : ℝ) : ℂ)).det = 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    obtain ⟨u, hu⟩ := hD_unit
    have hdetu : IsUnit u.val.det := (Matrix.isUnit_iff_isUnit_det _).mp ⟨u, rfl⟩
    rw [← hu] at hdet0
    exact hdetu.ne_zero hdet0
  have hgram_inv : (Wᴴ * W)⁻¹ =
      (V : Matrix (Fin N_RF) (Fin N_RF) ℂ) *
        Matrix.diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : ℂ)⁻¹) *
        (V : Matrix (Fin N_RF) (Fin N_RF) ℂ)ᴴ := by
    rw [hgram_svd]
    exact Matrix.inv_unitary_mul_diagonal_mul_conjTranspose V fun i ↦
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hσ_ne i))
  have hD_mid : D * Matrix.diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : ℂ)⁻¹) * Dᴴ = 1 := by
    have hDH : Dᴴ = D := by
      simp [D, Matrix.diagonal_conjTranspose, Complex.conj_ofReal]
    rw [hDH, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    have hσc : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hσ_ne i)
    push_cast
    field_simp [hσc]
  refine ⟨U, hU, ?_⟩
  have hW_H : Wᴴ = (V : Matrix (Fin N_RF) (Fin N_RF) ℂ) * Dᴴ * Uᴴ := by
    rw [hW_fac, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  calc W * (Wᴴ * W)⁻¹ * Wᴴ
      = U * (D * ((V : Matrix _ _ ℂ)ᴴ * (V : Matrix _ _ ℂ)) *
          Matrix.diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : ℂ)⁻¹) *
          ((V : Matrix _ _ ℂ)ᴴ * (V : Matrix _ _ ℂ)) * Dᴴ) * Uᴴ := by
        rw [hgram_inv, hW_H]
        nth_rw 1 [hW_fac]
        simp only [Matrix.mul_assoc]
    _ = U * (D * Matrix.diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : ℂ)⁻¹) * Dᴴ) * Uᴴ := by
        rw [hV_left, Matrix.mul_one, Matrix.mul_one]
    _ = U * Uᴴ := by rw [hD_mid, Matrix.mul_one]

/-- When `U q` has orthonormal columns (`(U q)ᴴ * U q = 1`), `noiseCovMatrix σsq U = σ² I`
and `channelMutualInfoBits` simplifies to `whiteNoiseMIBits`. -/
theorem whiteNoiseMIBits_eq_channelMutualInfoBits_of_orthonormal {N_T N_R N_RF Q : ℕ}
    (SigmaH : Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ) (σsq : ℝ)
    (v : Fin Q → Fin N_T → ℂ) {U : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ}
    (hU : ∀ q, (U q)ᴴ * U q = 1) :
    channelMutualInfoBits SigmaH (obsBlockMatrix v U) (noiseCovMatrix σsq U) =
      whiteNoiseMIBits SigmaH σsq (obsBlockMatrix v U) := by
  have hXi : noiseCovMatrix σsq U = (σsq : ℂ) • 1 := by
    ext ⟨q₁, k₁⟩ ⟨q₂, k₂⟩
    simp only [noiseCovMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Prod.mk.injEq]
    by_cases hq : q₁ = q₂
    · subst hq; simp [hU q₁, Matrix.one_apply]
    · simp [hq]
  rw [hXi, channelMutualInfoBits_def, whiteNoiseMIBits_def]
  by_cases hσ : σsq = 0
  · subst hσ; simp [Matrix.inv_zero]
  · have hinv : ((σsq : ℂ) • (1 : Matrix (Fin Q × Fin N_RF) (Fin Q × Fin N_RF) ℂ))⁻¹ =
        (σsq : ℂ)⁻¹ • (1 : Matrix (Fin Q × Fin N_RF) (Fin Q × Fin N_RF) ℂ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hσ), one_smul, Matrix.one_mul]
    rw [hinv, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul]

/-- Every full-column-rank combiner family `W` admits an orthonormal polar factor family `U`
achieving the exact same mutual information under white noise `σ² I`. -/
theorem channelMutualInfoBits_eq_whiteNoiseMIBits_of_tall_svd {N_T N_R N_RF Q : ℕ}
    (SigmaH : Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ) {σsq : ℝ} (hσ : σsq ≠ 0)
    (v : Fin Q → Fin N_T → ℂ) {W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ}
    (hW : ∀ q, IsUnit ((W q)ᴴ * W q)) :
    ∃ U : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ,
      (∀ q, (U q)ᴴ * U q = 1) ∧
      channelMutualInfoBits SigmaH (obsBlockMatrix v W) (noiseCovMatrix σsq W) =
        whiteNoiseMIBits SigmaH σsq (obsBlockMatrix v U) ∧
      channelMutualInfoBits SigmaH (obsBlockMatrix v W) (noiseCovMatrix σsq W) =
        channelMutualInfoBits SigmaH (obsBlockMatrix v U) (noiseCovMatrix σsq U) := by
  choose _ U hU_orth hU_proj using fun q ↦ exists_orthonormal_polar_factor (hW q)
  have hU_unit : ∀ q, IsUnit ((U q)ᴴ * U q) := fun q ↦ by rw [hU_orth q]; exact isUnit_one
  have h1 := channelMutualInfoBits_eq_sum_proj SigmaH hσ v hW
  have h2 := channelMutualInfoBits_eq_sum_proj SigmaH hσ v hU_unit
  have hproj_eq : ∀ q, W q * ((W q)ᴴ * W q)⁻¹ * (W q)ᴴ = U q * ((U q)ᴴ * U q)⁻¹ * (U q)ᴴ :=
    fun q ↦ by rw [hU_orth q, inv_one, Matrix.mul_one, hU_proj q]
  simp_rw [hproj_eq] at h1
  refine ⟨U, hU_orth, ?_, h1.trans h2.symm⟩
  rw [h1, ← h2, whiteNoiseMIBits_eq_channelMutualInfoBits_of_orthonormal SigmaH σsq v hU_orth]

private lemma posSemidef_vecMulVec_star_self {n : Type*} [Finite n] (v : n → ℂ) :
    (Matrix.vecMulVec (star v) v).PosSemidef := by
  have heq : Matrix.vecMulVec (star v) v =
      Matrix.replicateCol (Fin 1) (star v) * (Matrix.replicateCol (Fin 1) (star v))ᴴ := by
    ext i j; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [heq]; exact Matrix.posSemidef_self_mul_conjTranspose _

private lemma vecMulVec_le_normSq_smul_one {N_T : ℕ} (u : Fin N_T → ℂ) {P : ℝ}
    (hP : ∑ i, Complex.normSq (u i) ≤ P) :
    Matrix.vecMulVec (star u) u ≤ (P : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ) := by
  rw [Matrix.le_iff]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, mul_comm]
    · simp [hij, Ne.symm hij, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, mul_comm]
  · have hcs : (∑ i : Fin N_T, ‖u i‖ * ‖x i‖) ^ 2 ≤
        (∑ i : Fin N_T, ‖u i‖ ^ 2) * (∑ i : Fin N_T, ‖x i‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖x i‖)
    have hnorm : ‖∑ i : Fin N_T, u i * x i‖ ^ 2 ≤ (∑ i : Fin N_T, ‖u i‖ * ‖x i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq (by simp only [norm_mul])) 2
    have hquad : (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * ((P : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ) -
          Matrix.vecMulVec (star u) u) i j * xj) =
        star (⇑x) ⬝ᵥ ((P : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ) -
          Matrix.vecMulVec (star u) u) *ᵥ (⇑x) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.one_mulVec, smul_eq_mul]
    have hx : star (⇑x) ⬝ᵥ (⇑x) = ((∑ i : Fin N_T, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hux : star (⇑x) ⬝ᵥ (Matrix.vecMulVec (star u) u) *ᵥ (⇑x) =
        ((‖∑ i : Fin N_T, u i * x i‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : star (⇑x) ⬝ᵥ (Matrix.vecMulVec (star u) u) *ᵥ (⇑x) =
          (∑ j : Fin N_T, u j * x j) * star (∑ i : Fin N_T, u i * x i) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
          star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hx, hux, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    refine RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr ?_)
    have hu : ∑ i : Fin N_T, ‖u i‖ ^ 2 ≤ P := by simpa [Complex.normSq_eq_norm_sq] using hP
    exact (hnorm.trans hcs).trans (mul_le_mul_of_nonneg_right hu (Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _))

private lemma proj_le_one_of_orthonormal {N_R N_RF : ℕ}
    {U : Matrix (Fin N_R) (Fin N_RF) ℂ} (hU : Uᴴ * U = 1) : U * Uᴴ ≤ 1 := by
  rw [Matrix.le_iff]
  have hidem : 1 - U * Uᴴ = (1 - U * Uᴴ) * (1 - U * Uᴴ)ᴴ := by
    have hH : (1 - U * Uᴴ)ᴴ = 1 - U * Uᴴ := by
      simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
    rw [hH, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ U Uᴴ, hU, Matrix.one_mul]
    simp [sub_eq_add_neg]
  rw [hidem]
  exact Matrix.posSemidef_self_mul_conjTranspose (1 - U * Uᴴ)

private lemma whiteNoiseMIBits_le_bound {N_T N_R N_RF Q : ℕ}
    {SigmaH : Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ} (hSigmaH : SigmaH.PosSemidef)
    {σsq P : ℝ} (hσ : 0 < σsq) {v : Fin Q → Fin N_T → ℂ}
    (hv : ∀ q, ∑ i, Complex.normSq (v q i) ≤ P)
    {U : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ} (hU : ∀ q, (U q)ᴴ * U q = 1) :
    whiteNoiseMIBits SigmaH σsq (obsBlockMatrix v U) ≤
      Real.logb 2 ((1 + (((Q : ℝ) * P / σsq : ℝ) : ℂ) • SigmaH).det).re := by
  have hU_unit : ∀ q, IsUnit ((U q)ᴴ * U q) := fun q ↦ by rw [hU q]; exact isUnit_one
  rw [← whiteNoiseMIBits_eq_channelMutualInfoBits_of_orthonormal SigmaH σsq v hU,
    channelMutualInfoBits_eq_sum_proj SigmaH hσ.ne' v hU_unit]
  have hproj : ∀ q, U q * ((U q)ᴴ * U q)⁻¹ * (U q)ᴴ = U q * (U q)ᴴ := fun q ↦ by
    rw [hU q, inv_one, Matrix.mul_one]
  simp_rw [hproj]
  let M : Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ :=
    (σsq : ℂ)⁻¹ • ∑ q : Fin Q, (Matrix.vecMulVec (star (v q)) (v q)) ⊗ₖ (U q * (U q)ᴴ)
  have hM_psd : M.PosSemidef := by
    have hterm : ∀ q, ((Matrix.vecMulVec (star (v q)) (v q)) ⊗ₖ (U q * (U q)ᴴ)).PosSemidef :=
      fun q ↦ (posSemidef_vecMulVec_star_self (v q)).kronecker
        (Matrix.posSemidef_self_mul_conjTranspose (U q))
    have hsum : (∑ q : Fin Q,
        (Matrix.vecMulVec (star (v q)) (v q)) ⊗ₖ (U q * (U q)ᴴ)).PosSemidef := by
      induction (Finset.univ : Finset (Fin Q)) using Finset.induction_on with
      | empty => simpa using Matrix.PosSemidef.zero
      | insert q s hqs ih => rw [Finset.sum_insert hqs]; exact (hterm q).add ih
    exact hsum.smul (by exact_mod_cast (inv_pos.mpr hσ).le)
  have hM_le : M ≤ (((Q : ℝ) * P / σsq : ℝ) : ℂ) • 1 := by
    rw [Matrix.le_iff]
    have hterm_le : ∀ q,
        (((P : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) ⊗ₖ (1 : Matrix (Fin N_R) (Fin N_R) ℂ) -
          Matrix.vecMulVec (star (v q)) (v q) ⊗ₖ (U q * (U q)ᴴ)).PosSemidef := fun q ↦ by
      have h1 : (((P : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) ⊗ₖ
          (1 : Matrix (Fin N_R) (Fin N_R) ℂ) -
          Matrix.vecMulVec (star (v q)) (v q) ⊗ₖ (U q * (U q)ᴴ)) =
          ((P : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ) - Matrix.vecMulVec (star (v q)) (v q)) ⊗ₖ
            (1 : Matrix (Fin N_R) (Fin N_R) ℂ) +
          Matrix.vecMulVec (star (v q)) (v q) ⊗ₖ
            ((1 : Matrix (Fin N_R) (Fin N_R) ℂ) - U q * (U q)ᴴ) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]; ring
      rw [h1]
      exact ((Matrix.le_iff.mp (vecMulVec_le_normSq_smul_one (v q) (hv q))).kronecker
        Matrix.PosSemidef.one).add ((posSemidef_vecMulVec_star_self (v q)).kronecker
          (Matrix.le_iff.mp (proj_le_one_of_orthonormal (hU q))))
    have hsum_le : (∑ q : Fin Q, (((P : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) ⊗ₖ
        (1 : Matrix (Fin N_R) (Fin N_R) ℂ) -
        Matrix.vecMulVec (star (v q)) (v q) ⊗ₖ (U q * (U q)ᴴ))).PosSemidef := by
      induction (Finset.univ : Finset (Fin Q)) using Finset.induction_on with
      | empty => simpa using Matrix.PosSemidef.zero
      | insert q s hqs ih => rw [Finset.sum_insert hqs]; exact (hterm_le q).add ih
    have hsum_eq : (σsq : ℂ)⁻¹ • ∑ q : Fin Q,
        (((P : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) ⊗ₖ (1 : Matrix (Fin N_R) (Fin N_R) ℂ) -
          Matrix.vecMulVec (star (v q)) (v q) ⊗ₖ (U q * (U q)ᴴ)) =
        (((Q : ℝ) * P / σsq : ℝ) : ℂ) • 1 - M := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [M, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      by_cases ha : a₁ = a₂
      · subst ha
        by_cases hb : b₁ = b₂
        · subst hb
          simp only [↓reduceIte, mul_one, and_self]
          push_cast
          ring
        · simp only [hb, ↓reduceIte, mul_zero, and_false, zero_sub]
          ring
      · simp only [ha, ↓reduceIte, mul_zero, zero_mul, false_and, zero_sub]
        ring
    rw [← hsum_eq]
    exact hsum_le.smul (by exact_mod_cast (inv_pos.mpr hσ).le)
  let S_half := CFC.sqrt SigmaH
  have hS_half : S_half.IsHermitian := cfc_sqrt_isHermitian SigmaH
  have hsand_psd : (1 + S_half * M * S_half).PosSemidef := by
    have h1 : (S_half * M * S_half).PosSemidef := by
      simpa only [hS_half.eq] using hM_psd.mul_mul_conjTranspose_same S_half
    exact Matrix.PosSemidef.one.add h1
  have hsand_le : 1 + S_half * M * S_half ≤ 1 + (((Q : ℝ) * P / σsq : ℝ) : ℂ) • SigmaH := by
    rw [Matrix.le_iff]
    have hdiff : (1 + (((Q : ℝ) * P / σsq : ℝ) : ℂ) • SigmaH) - (1 + S_half * M * S_half) =
        S_half * ((((Q : ℝ) * P / σsq : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) - M) * S_halfᴴ := by
      simp only [hS_half.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one]
      rw [CFC.sqrt_mul_sqrt_self SigmaH hSigmaH.nonneg]
      abel_nf
    rw [hdiff]
    exact (Matrix.le_iff.mp hM_le).mul_mul_conjTranspose_same S_half
  have hdet_le := hsand_psd.det_le_det hsand_le
  have hdet_swap : (1 + S_half * M * S_half).det = (1 + M * SigmaH).det := by
    simpa [S_half] using
      hSigmaH.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul M (-1)
  have h1le_sand : (1 : ℂ) ≤ (1 + S_half * M * S_half).det := by
    have h1 : (S_half * M * S_half).PosSemidef := by
      simpa only [hS_half.eq] using hM_psd.mul_mul_conjTranspose_same S_half
    exact h1.one_le_det_one_add
  rw [hdet_swap, Complex.le_def] at hdet_le h1le_sand
  simp only [Complex.one_re] at h1le_sand
  have hpos1 : 0 < ((1 + M * SigmaH).det).re := by linarith [h1le_sand.1]
  simpa [M] using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos1 hdet_le.1

private noncomputable def orthonormalEmbed {N_R N_RF : ℕ} (hRF : N_RF ≤ N_R) :
    Matrix (Fin N_R) (Fin N_RF) ℂ :=
  Matrix.of fun r k ↦ if r = Fin.castLE hRF k then 1 else 0

private lemma orthonormalEmbed_conjTranspose_mul_self {N_R N_RF : ℕ} (hRF : N_RF ≤ N_R) :
    (orthonormalEmbed hRF)ᴴ * orthonormalEmbed hRF = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, orthonormalEmbed, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.castLE hRF i)]
  · simp [Fin.castLE_inj]
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Fixed-precoder optimality invariance: for any precoder sequence `v`, optimizing `I(y; h)`
over all full-column-rank combiners `{W | ∀ q, IsUnit ((W q)ᴴ * W q)}` yields the exact same
supremum as optimizing over orthonormal combiners `{U | ∀ q, (U q)ᴴ * U q = 1}` under white
noise `σ² I`. -/
theorem iSup_channelMutualInfoBits_fixedPrecoder_eq_orthonormal {N_T N_R N_RF Q : ℕ}
    {SigmaH : Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ} (hSigmaH : SigmaH.PosSemidef)
    {σsq : ℝ} (hσ : 0 < σsq) (v : Fin Q → Fin N_T → ℂ) (hRF : N_RF ≤ N_R) :
    ⨆ (W : {W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ // ∀ q, IsUnit ((W q)ᴴ * W q)}),
        channelMutualInfoBits SigmaH (obsBlockMatrix v W.1) (noiseCovMatrix σsq W.1) =
      ⨆ (U : {U : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ // ∀ q, (U q)ᴴ * U q = 1}),
        whiteNoiseMIBits SigmaH σsq (obsBlockMatrix v U.1) := by
  let P : ℝ := ∑ q : Fin Q, ∑ i : Fin N_T, Complex.normSq (v q i)
  have hv : ∀ q, ∑ i : Fin N_T, Complex.normSq (v q i) ≤ P := fun q ↦
    Finset.single_le_sum (fun q' _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      (Finset.mem_univ q)
  have hne_U : Nonempty {U : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ // ∀ q, (U q)ᴴ * U q = 1} :=
    ⟨⟨fun _ ↦ orthonormalEmbed hRF, fun _ ↦ orthonormalEmbed_conjTranspose_mul_self hRF⟩⟩
  have hne_W : Nonempty {W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ //
      ∀ q, IsUnit ((W q)ᴴ * W q)} :=
    ⟨⟨fun _ ↦ orthonormalEmbed hRF, fun _ ↦ by
      rw [orthonormalEmbed_conjTranspose_mul_self hRF]; exact isUnit_one⟩⟩
  let B : ℝ := Real.logb 2 ((1 + (((Q : ℝ) * P / σsq : ℝ) : ℂ) • SigmaH).det).re
  have hbdd_U : BddAbove (Set.range fun U : {U : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ //
      ∀ q, (U q)ᴴ * U q = 1} ↦ whiteNoiseMIBits SigmaH σsq (obsBlockMatrix v U.1)) :=
    ⟨B, by rintro _ ⟨U, rfl⟩; exact whiteNoiseMIBits_le_bound hSigmaH hσ hv U.2⟩
  have hbdd_W : BddAbove (Set.range fun W : {W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ //
      ∀ q, IsUnit ((W q)ᴴ * W q)} ↦
      channelMutualInfoBits SigmaH (obsBlockMatrix v W.1) (noiseCovMatrix σsq W.1)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨W, rfl⟩
    dsimp only
    obtain ⟨U, hU, heq, _⟩ := channelMutualInfoBits_eq_whiteNoiseMIBits_of_tall_svd SigmaH hσ.ne'
      v W.2
    rw [heq]; exact whiteNoiseMIBits_le_bound hSigmaH hσ hv hU
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun W ↦ ?_
    obtain ⟨U, hU, heq, _⟩ := channelMutualInfoBits_eq_whiteNoiseMIBits_of_tall_svd SigmaH hσ.ne'
      v W.2
    rw [heq]; exact le_ciSup hbdd_U ⟨U, hU⟩
  · refine ciSup_le fun U ↦ ?_
    have hunit : ∀ q, IsUnit ((U.1 q)ᴴ * U.1 q) := fun q ↦ by rw [U.2 q]; exact isUnit_one
    rw [← whiteNoiseMIBits_eq_channelMutualInfoBits_of_orthonormal SigmaH σsq v U.2]
    exact le_ciSup hbdd_W ⟨U.1, hunit⟩

/-- Joint `(v, W)` optimality invariance: maximizing `I(y; h)` jointly over per-pilot
power-constrained precoders `‖v_q‖² = P` and full-column-rank combiners `W` equals maximizing
`whiteNoiseMIBits` over `‖v_q‖² = P` and orthonormal combiners `U_qᴴ U_q = I`. -/
theorem iSup_channelMutualInfoBits_eq_orthonormal {N_T N_R N_RF Q : ℕ} [NeZero N_T]
    {SigmaH : Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ} (hSigmaH : SigmaH.PosSemidef)
    {σsq P : ℝ} (hσ : 0 < σsq) (hP : 0 ≤ P) (hRF : N_RF ≤ N_R) :
    ⨆ (v : {v : Fin Q → Fin N_T → ℂ // ∀ q, ∑ i, Complex.normSq (v q i) = P}),
      ⨆ (W : {W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ // ∀ q, IsUnit ((W q)ᴴ * W q)}),
        channelMutualInfoBits SigmaH (obsBlockMatrix v.1 W.1) (noiseCovMatrix σsq W.1) =
      ⨆ (v : {v : Fin Q → Fin N_T → ℂ // ∀ q, ∑ i, Complex.normSq (v q i) = P}),
        ⨆ (U : {U : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ // ∀ q, (U q)ᴴ * U q = 1}),
          whiteNoiseMIBits SigmaH σsq (obsBlockMatrix v.1 U.1) := by
  have hne_v : Nonempty {v : Fin Q → Fin N_T → ℂ // ∀ q, ∑ i, Complex.normSq (v q i) = P} := by
    refine ⟨⟨fun _ i ↦ if i = 0 then (Real.sqrt P : ℂ) else 0, fun q ↦ ?_⟩⟩
    rw [Finset.sum_eq_single 0]
    · simp [Complex.normSq_ofReal, Real.mul_self_sqrt hP]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ 0) h
  let B : ℝ := Real.logb 2 ((1 + (((Q : ℝ) * P / σsq : ℝ) : ℂ) • SigmaH).det).re
  have hbdd_v_U : BddAbove (Set.range fun v : {v : Fin Q → Fin N_T → ℂ //
      ∀ q, ∑ i, Complex.normSq (v q i) = P} ↦
      ⨆ (U : {U : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ // ∀ q, (U q)ᴴ * U q = 1}),
        whiteNoiseMIBits SigmaH σsq (obsBlockMatrix v.1 U.1)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨v, rfl⟩
    have hne_U : Nonempty {U : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ // ∀ q, (U q)ᴴ * U q = 1} :=
      ⟨⟨fun _ ↦ orthonormalEmbed hRF, fun _ ↦ orthonormalEmbed_conjTranspose_mul_self hRF⟩⟩
    exact ciSup_le fun U ↦ whiteNoiseMIBits_le_bound hSigmaH hσ (fun q ↦ (v.2 q).le) U.2
  have hbdd_v_W : BddAbove (Set.range fun v : {v : Fin Q → Fin N_T → ℂ //
      ∀ q, ∑ i, Complex.normSq (v q i) = P} ↦
      ⨆ (W : {W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ // ∀ q, IsUnit ((W q)ᴴ * W q)}),
        channelMutualInfoBits SigmaH (obsBlockMatrix v.1 W.1) (noiseCovMatrix σsq W.1)) := by
    convert hbdd_v_U using 3
    exact iSup_channelMutualInfoBits_fixedPrecoder_eq_orthonormal hSigmaH hσ _ hRF
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun v ↦ ?_
    rw [iSup_channelMutualInfoBits_fixedPrecoder_eq_orthonormal hSigmaH hσ v.1 hRF]
    exact le_ciSup hbdd_v_U v
  · refine ciSup_le fun v ↦ ?_
    rw [← iSup_channelMutualInfoBits_fixedPrecoder_eq_orthonormal hSigmaH hσ v.1 hRF]
    exact le_ciSup hbdd_v_W v

private lemma channel_orthogonality_witness_of_posDef
    {SigmaH : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hSigmaH : SigmaH.PosDef) :
    ∃ (W₀ U₀ : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ) (v : Fin 1 → Fin 2 → ℂ),
      (W₀ 0)ᴴ * W₀ 0 ≠ 1 ∧
      IsUnit ((W₀ 0)ᴴ * W₀ 0) ∧
      (U₀ 0)ᴴ * U₀ 0 = 1 ∧
      W₀ 0 * ((W₀ 0)ᴴ * W₀ 0)⁻¹ * (W₀ 0)ᴴ = U₀ 0 * (U₀ 0)ᴴ ∧
      channelMutualInfoBits SigmaH (obsBlockMatrix v W₀) (noiseCovMatrix 1 W₀) =
        whiteNoiseMIBits SigmaH 1 (obsBlockMatrix v U₀) ∧
      0 < channelMutualInfoBits SigmaH (obsBlockMatrix v W₀) (noiseCovMatrix 1 W₀) := by
  let W_mat : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else Complex.I
  let W₀ : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ := fun _ ↦ W_mat
  let v : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, 0]
  have hW_gram : W_matᴴ * W_mat = ((2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j
    simp [W_mat, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_I]
    ring
  have hW_ne : W_matᴴ * W_mat ≠ 1 := by
    intro h; have h0 := congrFun (congrFun h 0) 0; rw [hW_gram] at h0; norm_num at h0
  have hW_unit : IsUnit (W_matᴴ * W_mat) := by
    rw [hW_gram]
    refine isUnit_iff_exists_inv.mpr ⟨((2⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ), ?_⟩
    ext i j; fin_cases i; fin_cases j; simp
  have hW_all : ∀ q : Fin 1, IsUnit ((W₀ q)ᴴ * W₀ q) := fun _ ↦ hW_unit
  obtain ⟨_, U_mat, hU_mat_orth, hU_mat_proj⟩ := exists_orthonormal_polar_factor hW_unit
  let U₁ : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ := fun _ ↦ U_mat
  have hU₁_orth : ∀ q : Fin 1, (U₁ q)ᴴ * U₁ q = 1 := fun _ ↦ hU_mat_orth
  have hU₁_unit : ∀ q : Fin 1, IsUnit ((U₁ q)ᴴ * U₁ q) := fun q ↦ by
    rw [hU₁_orth q]; exact isUnit_one
  have hMI_eq₁ : channelMutualInfoBits SigmaH (obsBlockMatrix v W₀) (noiseCovMatrix 1 W₀) =
      whiteNoiseMIBits SigmaH 1 (obsBlockMatrix v U₁) := by
    have h1 := channelMutualInfoBits_eq_sum_proj SigmaH one_ne_zero v hW_all
    have h2 := channelMutualInfoBits_eq_sum_proj SigmaH one_ne_zero v hU₁_unit
    have hproj_eq : ∀ q : Fin 1,
        W₀ q * ((W₀ q)ᴴ * W₀ q)⁻¹ * (W₀ q)ᴴ = U₁ q * ((U₁ q)ᴴ * U₁ q)⁻¹ * (U₁ q)ᴴ :=
      fun q ↦ by dsimp [W₀, U₁]; rw [hU_mat_orth, inv_one, Matrix.mul_one, hU_mat_proj]
    simp_rw [hproj_eq] at h1
    rw [h1, ← h2, whiteNoiseMIBits_eq_channelMutualInfoBits_of_orthonormal SigmaH 1 v hU₁_orth]
  have hMI_pos :
      0 < channelMutualInfoBits SigmaH (obsBlockMatrix v W₀) (noiseCovMatrix 1 W₀) := by
    rw [channelMutualInfoBits_eq_sum_proj SigmaH one_ne_zero v hW_all]
    let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      ((1 : ℝ) : ℂ)⁻¹ • ∑ q : Fin 1, (Matrix.vecMulVec (star (v q)) (v q)) ⊗ₖ
        (W₀ q * ((W₀ q)ᴴ * W₀ q)⁻¹ * (W₀ q)ᴴ)
    have hW_inv : (W_matᴴ * W_mat)⁻¹ = ((2⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hW_gram]; refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j; simp
    have hM_nz : M ≠ 0 := by
      intro h0
      have h00 := congrFun (congrFun h0 (0, 0)) (0, 0)
      simp only [M, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        W₀, v, hW_inv, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at h00
      norm_num [W_mat] at h00
    have hdet_gt : 1 < ((1 + M * SigmaH).det).re := by
      let S_half := CFC.sqrt SigmaH
      have hS_half : S_half.IsHermitian := cfc_sqrt_isHermitian SigmaH
      have hM_psd : M.PosSemidef := by
        have hP : (W_mat * (W_matᴴ * W_mat)⁻¹ * W_matᴴ).PosSemidef := by
          have h1 : (W_matᴴ * W_mat)⁻¹.PosSemidef := by
            rw [hW_inv]
            exact (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2⁻¹)).posSemidef
          exact h1.mul_mul_conjTranspose_same W_mat
        have hM_eq : M = (Matrix.vecMulVec (star (v 0)) (v 0)) ⊗ₖ
            (W_mat * (W_matᴴ * W_mat)⁻¹ * W_matᴴ) := by
          simp [M, W₀]
        rw [hM_eq]
        exact (posSemidef_vecMulVec_star_self (v 0)).kronecker hP
      let B := S_half * M * S_half
      have hB_psd : B.PosSemidef := by
        dsimp only [B]
        nth_rw 2 [← hS_half.eq]
        exact hM_psd.mul_mul_conjTranspose_same S_half
      have hB_nz : B ≠ 0 := by
        intro hB0
        have hS_unit : IsUnit S_half := (cfc_sqrt_posDef hSigmaH).isUnit
        have h1 := congrArg (fun Z ↦ S_half⁻¹ * Z * S_half⁻¹) hB0
        simp only [B, Matrix.mul_assoc] at h1
        rw [mul_nonsing_inv_of_isUnit hS_unit, Matrix.mul_one, ← Matrix.mul_assoc,
          nonsing_inv_mul_of_isUnit hS_unit, Matrix.one_mul, Matrix.zero_mul,
          Matrix.mul_zero] at h1
        exact hM_nz h1
      have hspec : ∃ i, 0 < hB_psd.isHermitian.eigenvalues i := by
        by_contra hall; push Not at hall
        have hzero : ∀ i, hB_psd.isHermitian.eigenvalues i = 0 := fun i ↦
          le_antisymm (hall i) (hB_psd.eigenvalues_nonneg i)
        have hBeq : B = 0 := by
          have hst := hB_psd.isHermitian.spectral_theorem
          have hdiag0 :
              (RCLike.ofReal ∘ hB_psd.isHermitian.eigenvalues : Fin 2 × Fin 2 → ℂ) = 0 := by
            ext i; simp [hzero i]
          rw [hdiag0] at hst
          simpa using hst
        exact hB_nz hBeq
      obtain ⟨i₀, hi₀⟩ := hspec
      have hdetB : (1 + B).det =
          ((∏ i : Fin 2 × Fin 2, (1 + hB_psd.isHermitian.eigenvalues i) : ℝ) : ℂ) := by
        have h1 : 1 + B = 1 - (-1 : ℂ) • B := by simp
        rw [h1, hB_psd.isHermitian.det_one_sub_smul]
        simp [Complex.ofReal_prod]
      have hprod_gt : 1 < ∏ i : Fin 2 × Fin 2, (1 + hB_psd.isHermitian.eigenvalues i) := by
        have hge : ∀ i, 1 ≤ 1 + hB_psd.isHermitian.eigenvalues i := fun i ↦
          le_add_of_nonneg_right (hB_psd.eigenvalues_nonneg i)
        have hgt : 1 < 1 + hB_psd.isHermitian.eigenvalues i₀ := by linarith
        suffices ∀ s : Finset (Fin 2 × Fin 2),
            (∀ i ∈ s, 1 ≤ 1 + hB_psd.isHermitian.eigenvalues i) →
            (i₀ ∈ s → 1 < ∏ i ∈ s, (1 + hB_psd.isHermitian.eigenvalues i)) ∧
              1 ≤ ∏ i ∈ s, (1 + hB_psd.isHermitian.eigenvalues i) from
          (this Finset.univ (fun i _ ↦ hge i)).1 (Finset.mem_univ i₀)
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          intro hs
          have ha1 : 1 ≤ 1 + hB_psd.isHermitian.eigenvalues a := hs a (Finset.mem_insert_self a s)
          obtain ⟨ih_lt, ih_le⟩ := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
          rw [Finset.prod_insert ha]
          refine ⟨fun hmem ↦ ?_, one_le_mul_of_one_le_of_one_le ha1 ih_le⟩
          rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact lt_of_lt_of_le hgt (le_mul_of_one_le_right (by linarith) ih_le)
          · exact lt_of_lt_of_le (ih_lt hmem') (le_mul_of_one_le_left (by linarith) ha1)
      have hswap : (1 + B).det = (1 + M * SigmaH).det := by
        simpa [B, S_half] using
          hSigmaH.posSemidef.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul M (-1)
      rw [← hswap, hdetB, Complex.ofReal_re]
      exact hprod_gt
    exact Real.logb_pos (by norm_num) hdet_gt
  exact ⟨W₀, U₁, v, hW_ne, hW_unit, hU₁_orth 0, hU_mat_proj, hMI_eq₁, hMI_pos⟩

private lemma exists_fin_two_posDef_cov :
    ∃ SigmaH : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, SigmaH.PosDef := by
  let M_tx : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i ≤ j then 1 else 0
  let M_rx : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i < j then Complex.I else 0
  let C_tx : Matrix (Fin 2) (Fin 2) ℂ := 1 + M_tx * M_txᴴ
  let C_rx : Matrix (Fin 2) (Fin 2) ℂ := 1 + M_rx * M_rxᴴ
  have hC_tx : C_tx.PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose _)
  have hC_rx : C_rx.PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose _)
  exact ⟨C_tx ⊗ₖ C_rx, hC_tx.kronecker hC_rx⟩

/-- Explicit `Fin 2` non-vacuity witness constructing a non-diagonal Hermitian positive-definite
Kronecker covariance `SigmaH`, a non-orthonormal tall full-column-rank combiner `W₀` with
`(W₀ 0)ᴴ * W₀ 0 ≠ 1` and `IsUnit ((W₀ 0)ᴴ * W₀ 0)`, its orthonormal polar factor `U₀`, exact
mutual-information equality, and strictly positive mutual information `0 < I(y; h)`. -/
theorem exists_fin_two_channel_orthogonality_witness :
    ∃ (SigmaH : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (W₀ U₀ : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ) (v : Fin 1 → Fin 2 → ℂ),
      SigmaH.PosDef ∧
      (W₀ 0)ᴴ * W₀ 0 ≠ 1 ∧
      IsUnit ((W₀ 0)ᴴ * W₀ 0) ∧
      (U₀ 0)ᴴ * U₀ 0 = 1 ∧
      W₀ 0 * ((W₀ 0)ᴴ * W₀ 0)⁻¹ * (W₀ 0)ᴴ = U₀ 0 * (U₀ 0)ᴴ ∧
      channelMutualInfoBits SigmaH (obsBlockMatrix v W₀) (noiseCovMatrix 1 W₀) =
        whiteNoiseMIBits SigmaH 1 (obsBlockMatrix v U₀) ∧
      0 < channelMutualInfoBits SigmaH (obsBlockMatrix v W₀) (noiseCovMatrix 1 W₀) := by
  obtain ⟨SigmaH, hSigmaH⟩ := exists_fin_two_posDef_cov
  obtain ⟨W₀, U₁, v, hw⟩ := channel_orthogonality_witness_of_posDef hSigmaH
  exact ⟨SigmaH, W₀, U₁, v, hSigmaH, hw⟩

end CombinerOrthogonality

end Papers.arxiv_2510_08887
