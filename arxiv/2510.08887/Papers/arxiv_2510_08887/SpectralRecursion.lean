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

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2510_08887.Defs

import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Recursion, Posterior Updates, and Eigenvalue Selection for 2DIF

Formalization of the spectral optimization at timeslot `t = 1`, the recursive mutual-information
increment, the Woodbury/Schur posterior covariance recursion, eigenvector preservation,
Kronecker spectral factorization, and eigenvector selection reduction from Zhang and Cui
(*Observation Matrix Design for Densifying MIMO Channel Estimation via 2D Ice Filling*,
`arXiv:2510.08887v1`, DOI `10.1109/TSP.2026.3657342`). All declarations live inside
`namespace Papers.arxiv_2510_08887`.

## Main declarations

- **Timeslot `t = 1` optimization**: `obsMatrix_conjTranspose_mul_kronecker_mul`,
  `whiteNoiseMIBits_kronecker_obsMatrix`, `eigenvalues₀_conjTranspose_mul_mul_le`,
  `whiteNoiseMIBits_kronecker_le_optimal`, `whiteNoiseMIBits_kronecker_eq_of_eigenvectors`,
  `eigenvalues₀_eq_of_unitary_diagonal_antitone`, `exists_optimal_timeslotOne_solution`.
- **Mutual-information increment & posterior recursion**: `posteriorKernel_of_isEmpty`,
  `posteriorKernel_posSemidef`, `posteriorKernel_isHermitian`,
  `posteriorKernel_submatrix_equiv`, `whiteNoiseMIBits_submatrix_equiv`,
  `det_one_add_fromCols`, `whiteNoiseMIBits_fromCols`,
  `obsBlockMatrix_submatrix_prodFinSuccEquiv`, `whiteNoiseMIBits_obsBlockMatrix_succ_sub`,
  `posteriorKernel_fromCols`, `posteriorKernel_obsBlockAppend`,
  `posteriorKernel_obsBlockMatrix_succ`.
- **Eigenvector preservation & Kronecker EVD**: `posteriorKernel_evd_embedding`,
  `posteriorKernel_evd_topK`, `kronecker_mem_unitaryGroup`,
  `kronecker_evd_eq_posteriorEigenKernel`, `posteriorEigenKernel_eq_conj_diagonal`,
  `posteriorEigenKernel_isHermitian`, `posteriorEigenKernel_posSemidef`,
  `posteriorKernel_posteriorEigenKernel`.
- **Eigenvector selection & `t = 0` equivalence**:
  `obsMatrix_conjTranspose_mul_posteriorEigenKernel_mul`, `whiteNoiseMIBits_posteriorEigenKernel`,
  `orthonormal_selected_precoder_combiner`, `whiteNoiseMIBits_posteriorEigenKernel_selected`,
  `whiteNoiseMIBits_posteriorEigenKernel_selected_eq_eigSelObjective`,
  `greedy2DIF_zero_eq_timeslotOne_opt`.

## Source correspondence

- Timeslot `t = 1` reformulation and optimal solution: `eq:problem_t_1_refor`,
  `eq:optimal_solution_1`, `eq:optimal_v_W_1`.
- Recursive MI increment: `eq:problem_t+1`, `appendix:MI_incre`.
- Posterior kernel recursion and eigenvector preservation: `eq:Sigma_t_recursion`,
  `lemma:Sigma_t_lambda`, `eq:Sigma_t_U_t`.
- Kronecker EVD factorization: `corollary:Sigma_h_aT_bR`, `eq:Sigma_h_T_R`.
- Eigenvector selection reduction and `t = 0` consistency: `lemma:eigen_selection`,
  `eq:problem_t+1_reorg`, `eq:f_v_W_t+1`, `eq:av_bW`, `eq:optimal_v_W_t+1`.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2510_08887

/-! ### Common Algebraic Helpers -/

private lemma sqrt_mul_sqrt_complex {P : ℝ} (hP : 0 ≤ P) :
    (Real.sqrt P : ℂ) * (Real.sqrt P : ℂ) = (P : ℂ) := by
  norm_cast
  exact Real.mul_self_sqrt hP

private lemma prod_ofReal_re {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∏ i : ι, (f i : ℂ)).re = ∏ i : ι, f i := by
  have h : (∏ i : ι, (f i : ℂ)) = ((∏ i : ι, f i : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.ofReal_re]

private lemma unitary_col_inner {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} (hU : Uᴴ * U = 1)
    (i j : Fin N) : (∑ r : Fin N, star (U r i) * U r j) = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
    congr_fun (congr_fun hU i) j

/-! ### 1. Timeslot `t = 1` Mutual Information Optimization -/

section TimeslotOne

/-- Algebraic factorization of the whitened Gram matrix `(v^* ⊗ W)ᴴ (Σ_T ⊗ Σ_R) (v^* ⊗ W)`
into `(vᵀ Σ_T v^*) • (Wᴴ Σ_R W)`. -/
theorem obsMatrix_conjTranspose_mul_kronecker_mul {N_T N_R N_RF : ℕ}
    (SigmaT : Matrix (Fin N_T) (Fin N_T) ℂ) (SigmaR : Matrix (Fin N_R) (Fin N_R) ℂ)
    (v : Fin N_T → ℂ) (W : Matrix (Fin N_R) (Fin N_RF) ℂ) :
    (obsMatrix v W)ᴴ * (SigmaT ⊗ₖ SigmaR) * obsMatrix v W =
      (star (star v) ⬝ᵥ (SigmaT *ᵥ star v)) • (Wᴴ * SigmaR * W) := by
  ext k₁ k₂
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, obsMatrix_apply,
    Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
    Pi.star_apply, star_mul', star_star]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2, a₂]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, a₁]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a₁, 2, b₂]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a₁ _
  apply Finset.sum_congr rfl; intro b₂ _
  apply Finset.sum_congr rfl; intro b₁ _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a₂ _
  ring

/-- White-noise mutual information on a Kronecker prior reduces to the transmit quadratic form
times the receive Gram matrix `Wᴴ Σ_R W`. -/
theorem whiteNoiseMIBits_kronecker_obsMatrix {N_T N_R N_RF : ℕ}
    (SigmaT : Matrix (Fin N_T) (Fin N_T) ℂ) (SigmaR : Matrix (Fin N_R) (Fin N_R) ℂ)
    (σsq : ℝ) (v : Fin N_T → ℂ) (W : Matrix (Fin N_R) (Fin N_RF) ℂ) :
    whiteNoiseMIBits (SigmaT ⊗ₖ SigmaR) σsq (obsMatrix v W) =
      Real.logb 2
        ((1 + ((σsq : ℂ)⁻¹ * (star (star v) ⬝ᵥ (SigmaT *ᵥ star v))) •
          (Wᴴ * SigmaR * W)).det).re := by
  rw [whiteNoiseMIBits_def, obsMatrix_conjTranspose_mul_kronecker_mul, smul_smul]

private lemma re_dotProduct_mulVec_of_posSemidef {α : Type*} [Fintype α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) (z : α → ℂ) :
    0 ≤ (star z ⬝ᵥ (A *ᵥ z)).re ∧ ((star z ⬝ᵥ (A *ᵥ z)).re : ℂ) = star z ⬝ᵥ (A *ᵥ z) := by
  have hnonneg : (0 : ℂ) ≤ star z ⬝ᵥ (A *ᵥ z) := hA.dotProduct_mulVec_nonneg z
  rw [Complex.nonneg_iff] at hnonneg
  exact ⟨hnonneg.1, Complex.ext rfl (by simpa using hnonneg.2)⟩

private lemma re_dotProduct_mulVec_le_eigenvalue₀ {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosSemidef) {P : ℝ} (hP : 0 ≤ P)
    {z : Fin N → ℂ} (hz : ∑ n : Fin N, Complex.normSq (z n) = P) :
    (star z ⬝ᵥ (A *ᵥ z)).re ≤
      P * hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  by_cases hP0 : P = 0
  · subst hP0
    have hz0 : z = 0 := by
      ext n
      have hle : Complex.normSq (z n) ≤ ∑ m : Fin N, Complex.normSq (z m) :=
        Finset.single_le_sum (fun m _ ↦ Complex.normSq_nonneg (z m)) (Finset.mem_univ n)
      exact Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg (z n)])
    simp [hz0]
  · have hPpos : 0 < P := lt_of_le_of_ne hP (Ne.symm hP0)
    let x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 z
    have hxnorm : ‖x‖ ^ 2 = P := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [x, Complex.normSq_eq_norm_sq] using hz
    let w : Fin 1 → EuclideanSpace ℂ (Fin N) := fun _ ↦ ((Real.sqrt P)⁻¹ : ℂ) • x
    have hw : Orthonormal ℂ w := by
      rw [orthonormal_iff_ite]
      intro i j
      obtain rfl : i = j := Subsingleton.elim i j
      simp only [↓reduceIte, inner_self_eq_norm_sq_to_K]
      have hnorm : ‖w i‖ ^ 2 = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg P),
          mul_pow, inv_pow, Real.sq_sqrt hP, hxnorm, inv_mul_cancel₀ hPpos.ne']
      calc
        (‖w i‖ : ℂ) ^ 2 = ((‖w i‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        _ = ((1 : ℝ) : ℂ) := congrArg Complex.ofReal hnorm
        _ = 1 := Complex.ofReal_one
    have hsym : (Matrix.toEuclideanLin A).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
    have hkf := LinearMap.IsSymmetric.sum_re_inner_apply_self_le_sum_eigenvalues
      hsym (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin N)) hw
    have hfilt :
        (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
          (j : ℕ) < Fintype.card (Fin 1)) = {⟨0, Fintype.card_pos⟩} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, Fintype.card_fin, Nat.lt_one_iff]
      exact ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    rw [hfilt, Finset.sum_singleton, Finset.univ_unique, Finset.sum_singleton] at hkf
    have hinner : RCLike.re ⟪Matrix.toEuclideanLin A (w 0), w 0⟫_ℂ =
        P⁻¹ * (star z ⬝ᵥ (A *ᵥ z)).re := by
      have hre : RCLike.re ⟪Matrix.toEuclideanLin A (w 0), w 0⟫_ℂ =
          RCLike.re ⟪w 0, Matrix.toEuclideanLin A (w 0)⟫_ℂ := by
        rw [(hsym (w 0) (w 0)).symm]
      rw [hre, EuclideanSpace.inner_eq_star_dotProduct]
      change RCLike.re ((Matrix.toLpLin 2 2 A (w 0)).ofLp ⬝ᵥ star (w 0).ofLp) = _
      rw [Matrix.toLpLin_apply]
      have hw0 : (w 0).ofLp = ((Real.sqrt P)⁻¹ : ℂ) • z := rfl
      rw [hw0, Matrix.mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul]
      have hz_eq : (A *ᵥ z) ⬝ᵥ star z = star z ⬝ᵥ (A *ᵥ z) := dotProduct_comm _ _
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, hz_eq, RCLike.re_eq_complex_re,
        ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, ← sq,
        Real.sq_sqrt hP, Complex.re_ofReal_mul]
    rw [hinner] at hkf
    have hmul := mul_le_mul_of_nonneg_left hkf hP
    rwa [← mul_assoc, mul_inv_cancel₀ hPpos.ne', one_mul] at hmul

private lemma det_one_add_smul_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {B : Matrix α α ℂ} (hB : B.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((1 + (c : ℂ) • B).det).re =
      ∏ k : Fin (Fintype.card α), (1 + c * hB.isHermitian.eigenvalues₀ k) ∧
      ((1 + (c : ℂ) • B).det).im = 0 ∧
      1 ≤ ((1 + (c : ℂ) • B).det).re := by
  have h1 : (1 + (c : ℂ) • B) = 1 - (-c : ℂ) • B := by simp [sub_eq_add_neg]
  have hdet : (1 + (c : ℂ) • B).det =
      ((∏ k : Fin (Fintype.card α), (1 + c * hB.isHermitian.eigenvalues₀ k) : ℝ) : ℂ) := by
    rw [h1, hB.isHermitian.det_one_sub_smul (-c : ℂ)]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card α))
    rw [← e.prod_comp]
    push_cast
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [neg_mul, sub_neg_eq_add]
    refine congrArg (fun x : ℝ ↦ (1 + (c : ℂ) * (x : ℂ))) ?_
    simp only [e, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq, Algebra.algebraMap_self,
      RingHom.id_apply]
  rw [hdet, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨rfl, rfl, ?_⟩
  induction (Finset.univ : Finset (Fin (Fintype.card α))) using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (mul_nonneg hc (hB.eigenvalues₀_nonneg a))) ih

/-- **Poincare eigenvalue interlacing** for isometric compression `Wᴴ A W` (`Wᴴ W = 1`):
the `k`-th largest eigenvalue of `Wᴴ A W` is at most the `k`-th largest eigenvalue of `A`. -/
theorem eigenvalues₀_conjTranspose_mul_mul_le {N_R N_RF : ℕ}
    {A : Matrix (Fin N_R) (Fin N_R) ℂ} (hA : A.IsHermitian)
    {W : Matrix (Fin N_R) (Fin N_RF) ℂ} (hW : Wᴴ * W = 1) (hRF : N_RF ≤ N_R)
    (k : Fin (Fintype.card (Fin N_RF))) :
    (Matrix.isHermitian_conjTranspose_mul_mul W hA).eigenvalues₀ k ≤
      hA.eigenvalues₀
        (Fin.cast (Fintype.card_fin N_R).symm
          (Fin.castLE hRF (Fin.cast (Fintype.card_fin N_RF) k))) := by
  have hinter := Matrix.Interlaces.conjTranspose_mul_mul hA hW
  have hle := hinter.eigenvaluesInc_le k.rev
  rw [Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀] at hle
  refine hle.trans (le_of_eq ?_)
  rw [← Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]
  congr 1
  ext
  have hk : (k : ℕ) < N_RF := by simpa using k.2
  simp only [Fin.val_rev, Fin.val_cast, Fin.val_castLE, Fintype.card_fin]
  omega

/-- **Timeslot `t = 1` mutual-information upper bound**: under `‖v‖² = P`, `Wᴴ W = I`,
and `N_RF ≤ N_R`, `whiteNoiseMIBits (Σ_T ⊗ Σ_R) σ² (v^* ⊗ W)` is bounded above by the sum over
the top `N_RF` eigenvalues of `Σ_R` scaled by `P * α_0 / σ²`. -/
theorem whiteNoiseMIBits_kronecker_le_optimal {N_T N_R N_RF : ℕ} [NeZero N_T]
    {SigmaT : Matrix (Fin N_T) (Fin N_T) ℂ} {SigmaR : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hT : SigmaT.PosSemidef) (hR : SigmaR.PosSemidef) {σsq P : ℝ} (hσ : 0 < σsq) (hP : 0 ≤ P)
    {v : Fin N_T → ℂ} (hv : ∑ n : Fin N_T, Complex.normSq (v n) = P)
    {W : Matrix (Fin N_R) (Fin N_RF) ℂ} (hW : Wᴴ * W = 1) (hRF : N_RF ≤ N_R) :
    whiteNoiseMIBits (SigmaT ⊗ₖ SigmaR) σsq (obsMatrix v W) ≤
      ∑ k : Fin N_RF,
        Real.logb 2
          (1 + P * hT.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
            hR.isHermitian.eigenvalues₀
              (Fin.cast (Fintype.card_fin N_R).symm (Fin.castLE hRF k)) / σsq) := by
  rw [whiteNoiseMIBits_kronecker_obsMatrix]
  have hstarv : ∑ n : Fin N_T, Complex.normSq (star (v n)) = P := by
    simpa [Complex.normSq_conj] using hv
  obtain ⟨hcT_nonneg, hcT_eq⟩ := re_dotProduct_mulVec_of_posSemidef hT (star v)
  let cT : ℝ := (star (star v) ⬝ᵥ (SigmaT *ᵥ star v)).re
  have hcT_le : cT ≤ P * hT.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    re_dotProduct_mulVec_le_eigenvalue₀ hT hP hstarv
  have hWRW : (Wᴴ * SigmaR * W).PosSemidef := hR.conjTranspose_mul_mul_same W
  have hscalar : ((σsq : ℂ)⁻¹ * (star (star v) ⬝ᵥ (SigmaT *ᵥ star v))) =
      ((σsq⁻¹ * cT : ℝ) : ℂ) := by
    rw [← hcT_eq]; push_cast; rfl
  rw [hscalar]
  obtain ⟨hdet_eq, -, -⟩ :=
    det_one_add_smul_posSemidef hWRW (mul_nonneg (inv_nonneg.mpr hσ.le) hcT_nonneg)
  rw [hdet_eq, Real.logb_prod _ _ fun k _ ↦ by
    have h1 : 0 ≤ σsq⁻¹ * cT * hWRW.isHermitian.eigenvalues₀ k :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hσ.le) hcT_nonneg) (hWRW.eigenvalues₀_nonneg k)
    linarith]
  let eRF : Fin N_RF ≃ Fin (Fintype.card (Fin N_RF)) := finCongr (Fintype.card_fin N_RF).symm
  rw [← eRF.sum_comp]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hμ_nonneg : 0 ≤ hWRW.isHermitian.eigenvalues₀ (eRF k) :=
    hWRW.eigenvalues₀_nonneg (eRF k)
  have hμ_le := eigenvalues₀_conjTranspose_mul_mul_le hR.isHermitian hW hRF (eRF k)
  have hα_nonneg : 0 ≤ hT.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    hT.eigenvalues₀_nonneg _
  have harg_pos : 0 < 1 + σsq⁻¹ * cT * hWRW.isHermitian.eigenvalues₀ (eRF k) := by
    have h1 : 0 ≤ σsq⁻¹ * cT * hWRW.isHermitian.eigenvalues₀ (eRF k) :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hσ.le) hcT_nonneg) hμ_nonneg
    linarith
  have hcast_eq : Fin.cast (Fintype.card_fin N_RF) (eRF k) = k := by
    ext; simp [eRF]
  rw [hcast_eq] at hμ_le
  rw [div_eq_inv_mul, mul_assoc]
  have hcT_mul : cT * hWRW.isHermitian.eigenvalues₀ (eRF k) ≤
      (P * hT.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) *
        hR.isHermitian.eigenvalues₀
          (Fin.cast (Fintype.card_fin N_R).symm (Fin.castLE hRF k)) :=
    mul_le_mul hcT_le hμ_le hμ_nonneg (mul_nonneg hP hα_nonneg)
  have hmul := mul_le_mul_of_nonneg_left hcT_mul (inv_nonneg.mpr hσ.le)
  dsimp only [cT] at harg_pos hmul ⊢
  rw [mul_assoc] at harg_pos hmul
  exact Real.logb_le_logb_of_le (by norm_num) harg_pos (by linarith)

/-- Closed-form mutual information attained by choosing `v₁ = √P a₀^*` and
`W₁ = [b₀, ..., b_{N_RF - 1}]` from unitary eigendecompositions of `Σ_T` and `Σ_R`. -/
theorem whiteNoiseMIBits_kronecker_eq_of_eigenvectors {N_T N_R N_RF : ℕ} [NeZero N_T]
    {SigmaT U_T : Matrix (Fin N_T) (Fin N_T) ℂ}
    {SigmaR U_R : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hUT : U_T ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    (hUR : U_R ∈ Matrix.unitaryGroup (Fin N_R) ℂ)
    {α : Fin N_T → ℝ} {β : Fin N_R → ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hST : SigmaT = U_T * Matrix.diagonal (fun i ↦ (α i : ℂ)) * U_Tᴴ)
    (hSR : SigmaR = U_R * Matrix.diagonal (fun j ↦ (β j : ℂ)) * U_Rᴴ)
    {σsq P : ℝ} (hσ : 0 < σsq) (hP : 0 ≤ P) (hRF : N_RF ≤ N_R) :
    let v_opt : Fin N_T → ℂ := fun i ↦ (Real.sqrt P : ℂ) * star (U_T i 0)
    let W_opt : Matrix (Fin N_R) (Fin N_RF) ℂ := Matrix.of fun r k ↦ U_R r (Fin.castLE hRF k)
    (∑ n : Fin N_T, Complex.normSq (v_opt n) = P) ∧
      W_optᴴ * W_opt = 1 ∧
      whiteNoiseMIBits (SigmaT ⊗ₖ SigmaR) σsq (obsMatrix v_opt W_opt) =
        ∑ k : Fin N_RF, Real.logb 2 (1 + P * α 0 * β (Fin.castLE hRF k) / σsq) := by
  intro v_opt W_opt
  have hcolT := unitary_col_inner (Matrix.mem_unitaryGroup_iff'.mp hUT)
  have hcolR := unitary_col_inner (Matrix.mem_unitaryGroup_iff'.mp hUR)
  have hv_norm : ∑ n : Fin N_T, Complex.normSq (v_opt n) = P := by
    have hsumU : ∑ n : Fin N_T, Complex.normSq (U_T n 0) = 1 := by
      apply Complex.ofReal_injective
      push_cast
      have hterm : ∀ n : Fin N_T,
          (Complex.normSq (U_T n 0) : ℂ) = star (U_T n 0) * U_T n 0 := fun n ↦ by
        rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
      simp_rw [hterm]
      exact hcolT 0 0
    simp only [v_opt, Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum,
      Real.mul_self_sqrt hP]
    simp_rw [Complex.star_def, Complex.normSq_conj]
    rw [hsumU, mul_one]
  have hW_orth : W_optᴴ * W_opt = 1 := by
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W_opt, Matrix.of_apply,
      Matrix.one_apply, hcolR]
    simp [Fin.ext_iff]
  refine ⟨hv_norm, hW_orth, ?_⟩
  rw [whiteNoiseMIBits_kronecker_obsMatrix]
  have hTform : star (star v_opt) ⬝ᵥ (SigmaT *ᵥ star v_opt) = (P * α 0 : ℂ) := by
    have hstarv : star v_opt = fun i ↦ (Real.sqrt P : ℂ) * U_T i 0 := by
      ext i; simp [v_opt, Complex.conj_ofReal]
    rw [star_star, hstarv, hST]
    have hUhv : U_Tᴴ *ᵥ (fun i ↦ (Real.sqrt P : ℂ) * U_T i 0) =
        fun i ↦ if i = 0 then (Real.sqrt P : ℂ) else 0 := by
      ext i
      simp only [Matrix.mulVec, Matrix.conjTranspose_apply, dotProduct, mul_left_comm,
        ← Finset.mul_sum, hcolT i 0]
      split_ifs <;> simp
    have hDUhv : (Matrix.diagonal (fun i ↦ (α i : ℂ)) * U_Tᴴ) *ᵥ
        (fun i ↦ (Real.sqrt P : ℂ) * U_T i 0) =
        fun i ↦ if i = 0 then (α 0 : ℂ) * (Real.sqrt P : ℂ) else 0 := by
      rw [← Matrix.mulVec_mulVec, hUhv]
      ext i
      simp only [Matrix.mulVec_diagonal]
      split_ifs with hi <;> simp [hi]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hDUhv]
    have hfin : (U_T *ᵥ fun i ↦ if i = 0 then (α 0 : ℂ) * (Real.sqrt P : ℂ) else 0) =
        fun r ↦ U_T r 0 * ((α 0 : ℂ) * (Real.sqrt P : ℂ)) := by
      ext r; simp [Matrix.mulVec, dotProduct]
    rw [hfin]
    simp only [dotProduct, v_opt]
    calc
      ∑ r : Fin N_T,
          (Real.sqrt P : ℂ) * star (U_T r 0) * (U_T r 0 * ((α 0 : ℂ) * (Real.sqrt P : ℂ)))
        = ((Real.sqrt P : ℂ) * (Real.sqrt P : ℂ)) * (α 0 : ℂ) *
            ∑ r : Fin N_T, star (U_T r 0) * U_T r 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = (P * α 0 : ℂ) := by rw [sqrt_mul_sqrt_complex hP, hcolT 0 0]; simp
  have hRform : W_optᴴ * SigmaR * W_opt =
      Matrix.diagonal (fun k : Fin N_RF ↦ (β (Fin.castLE hRF k) : ℂ)) := by
    rw [hSR]
    have hUhW : (U_Rᴴ * W_opt) = Matrix.of fun j (k : Fin N_RF) ↦
        if j = Fin.castLE hRF k then (1 : ℂ) else 0 := by
      ext j k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W_opt, Matrix.of_apply]
      exact hcolR j (Fin.castLE hRF k)
    have hWhU : (W_optᴴ * U_R) = Matrix.of fun (k : Fin N_RF) j ↦
        if Fin.castLE hRF k = j then (1 : ℂ) else 0 := by
      ext k j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W_opt, Matrix.of_apply]
      exact hcolR (Fin.castLE hRF k) j
    have hmat : W_optᴴ * (U_R * Matrix.diagonal (fun j ↦ (β j : ℂ)) * U_Rᴴ) * W_opt =
        (W_optᴴ * U_R) * Matrix.diagonal (fun j ↦ (β j : ℂ)) * (U_Rᴴ * W_opt) := by
      simp only [Matrix.mul_assoc]
    rw [hmat, hUhW, hWhU]
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, mul_ite, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases h1 : Fin.castLE hRF k₁ = Fin.castLE hRF k₂ <;> by_cases h2 : k₁ = k₂
    · subst h2; simp
    · exfalso; exact h2 (Fin.castLE_injective hRF h1)
    · exfalso; exact h1 (congrArg _ h2)
    · simp only [h1, h2, ↓reduceIte]
  have hdiag : (1 + ((σsq : ℂ)⁻¹ * (P * α 0 : ℂ)) •
      Matrix.diagonal (fun k : Fin N_RF ↦ (β (Fin.castLE hRF k) : ℂ))) =
      Matrix.diagonal fun k : Fin N_RF ↦
        ((1 + P * α 0 * β (Fin.castLE hRF k) / σsq : ℝ) : ℂ) := by
    ext k₁ k₂
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs with h
    · subst h; push_cast; ring
    · simp
  rw [hTform, hRform, hdiag, Matrix.det_diagonal, prod_ofReal_re]
  exact Real.logb_prod _ _ fun k _ ↦ by
    have hnonneg : 0 ≤ P * α 0 * β (Fin.castLE hRF k) / σsq :=
      div_nonneg (mul_nonneg (mul_nonneg hP (hα 0)) (hβ (Fin.castLE hRF k))) hσ.le
    linarith

/-- Uniqueness of descending eigenvalues under unitary diagonalization: if `A = U diag(α) Uᴴ`
with `U` unitary and `Antitone α`, then `hA.eigenvalues₀` agrees with `α`. -/
theorem eigenvalues₀_eq_of_unitary_diagonal_antitone {N : ℕ}
    {A U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {α : Fin N → ℝ} (hAnt : Antitone α)
    (hA : A = U * Matrix.diagonal (fun i ↦ (α i : ℂ)) * Uᴴ) (hHerm : A.IsHermitian)
    (k : Fin (Fintype.card (Fin N))) :
    hHerm.eigenvalues₀ k = α (Fin.cast (Fintype.card_fin N) k) := by
  let d : Fin N → ℝ := fun i ↦ α i.rev
  have hd : Monotone d := fun i j hij ↦ hAnt (Fin.rev_le_rev.mpr hij)
  let U' : Matrix (Fin N) (Fin N) ℂ := U.submatrix id Fin.rev
  have hU'_unit : (U'ᴴ)ᴴ * U'ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    ext i j
    have hu := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp hU) i) j
    simpa [U', Matrix.mul_apply, Matrix.conjTranspose_apply] using
      (Fin.rev_involutive.bijective.sum_comp (fun k ↦ U i k * star (U j k))).trans hu
  have hA' : (U'ᴴ)ᴴ * Matrix.diagonal (fun i ↦ (d i : ℂ)) * U'ᴴ = A := by
    rw [Matrix.conjTranspose_conjTranspose, hA]
    ext i j
    simp only [U', Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq, d, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact Fin.rev_involutive.bijective.sum_comp (fun x ↦ U i x * (α x : ℂ) * star (U j x))
  have hD : (Matrix.diagonal (fun i : Fin N ↦ (d i : ℂ))).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h1 : j = i <;> by_cases h2 : i = j
    · subst h2; simp
    · exfalso; exact h2 h1.symm
    · exfalso; exact h1 h2.symm
    · simp only [h1, h2, ↓reduceIte, star_zero]
  have hconj :=
    Matrix.IsHermitian.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hD hU'_unit k.rev
  have hdiag := Matrix.IsHermitian.eigenvaluesInc_diagonal hd hD k.rev
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hA'
    (Matrix.isHermitian_conjTranspose_mul_mul U'ᴴ hD) hHerm
  rw [← Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀ hHerm k, ← hcongr, hconj, hdiag]
  simp only [d]
  congr 1
  ext
  simp only [Fin.val_rev, Fin.val_cast, Fintype.card_fin]
  have hk : (k : ℕ) < N := by simpa using k.2
  omega

private lemma spectral_theorem_submatrix_equiv {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    let σ : Fin N ≃ Fin N :=
      (finCongr (Fintype.card_fin N).symm).trans
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
    let U : Matrix (Fin N) (Fin N) ℂ :=
      (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ).submatrix id σ
    U ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
      A = U * Matrix.diagonal (fun i ↦
        (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i) : ℂ)) * Uᴴ := by
  intro σ U
  have hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    have hu := congr_fun (congr_fun
      (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop) i) j
    simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      (σ.sum_comp (fun k ↦
        (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) i k *
          star ((hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) j k))).trans hu
  refine ⟨hU, ?_⟩
  have hsp := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hsp
  conv_lhs => rw [hsp]
  ext i j
  simp only [U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  refine (σ.sum_comp (fun k ↦
    (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) i k * (hA.eigenvalues k : ℂ) *
      star ((hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) j k))).symm.trans
    (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hev : hA.eigenvalues (σ k) = hA.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm k) :=
    hA.eigenvalues_apply_equivOfCardEq (Fin.cast (Fintype.card_fin N).symm k)
  rw [hev]

/-- **Attainability of the timeslot `t = 1` optimal MI**: for any PSD `Σ_T, Σ_R`, there exist
`v_opt` (`‖v_opt‖² = P`) and `W_opt` (`W_optᴴ W_opt = I`) attaining the exact upper bound. -/
theorem exists_optimal_timeslotOne_solution {N_T N_R N_RF : ℕ} [NeZero N_T]
    {SigmaT : Matrix (Fin N_T) (Fin N_T) ℂ} {SigmaR : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hT : SigmaT.PosSemidef) (hR : SigmaR.PosSemidef) {σsq P : ℝ} (hσ : 0 < σsq) (hP : 0 ≤ P)
    (hRF : N_RF ≤ N_R) :
    ∃ (v_opt : Fin N_T → ℂ) (W_opt : Matrix (Fin N_R) (Fin N_RF) ℂ),
      (∑ n : Fin N_T, Complex.normSq (v_opt n) = P) ∧
      W_optᴴ * W_opt = 1 ∧
      whiteNoiseMIBits (SigmaT ⊗ₖ SigmaR) σsq (obsMatrix v_opt W_opt) =
        ∑ k : Fin N_RF,
          Real.logb 2
            (1 + P * hT.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
              hR.isHermitian.eigenvalues₀
                (Fin.cast (Fintype.card_fin N_R).symm (Fin.castLE hRF k)) / σsq) := by
  obtain ⟨hUT, hST⟩ := spectral_theorem_submatrix_equiv hT.isHermitian
  obtain ⟨hUR, hSR⟩ := spectral_theorem_submatrix_equiv hR.isHermitian
  obtain ⟨hv, hW, hMI⟩ := whiteNoiseMIBits_kronecker_eq_of_eigenvectors hUT hUR
    (fun i ↦ hT.eigenvalues₀_nonneg _) (fun j ↦ hR.eigenvalues₀_nonneg _) hST hSR hσ hP hRF
  exact ⟨_, _, hv, hW, by simpa [Fin.cast] using hMI⟩

end TimeslotOne

/-! ### 2. Recursive Mutual-Information Increment & Posterior Covariance Recursion -/

section PosteriorAndMIIncrement

/-- At `t = 0` (empty observation index type), `posteriorKernel` equals the prior covariance. -/
theorem posteriorKernel_of_isEmpty {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [IsEmpty β] (SigmaH : Matrix α α ℂ) (σsq : ℝ) (Xbar : Matrix α β ℂ) :
    posteriorKernel SigmaH σsq Xbar = SigmaH := by
  ext i j
  simp [posteriorKernel_eq, Matrix.mul_apply]

private lemma posDef_conjTranspose_mul_add_smul {α β : Type*} [Fintype α] [Finite β]
    [DecidableEq β] {SigmaH : Matrix α α ℂ} (hSigma : SigmaH.PosSemidef) {σsq : ℝ}
    (hσ : 0 < σsq) (X : Matrix α β ℂ) :
    (Xᴴ * SigmaH * X + (σsq : ℂ) • (1 : Matrix β β ℂ)).PosDef :=
  have := Fintype.ofFinite β
  ((Matrix.PosDef.one (n := β) (R := ℂ)).smul
    (Complex.pos_iff.mpr ⟨hσ, rfl⟩)).posSemidef_add (hSigma.conjTranspose_mul_mul_same X)

private lemma posDef_one_add_inv_smul_conjTranspose_mul {α β : Type*} [Fintype α] [Finite β]
    [DecidableEq β] {SigmaH : Matrix α α ℂ} (hSigma : SigmaH.PosSemidef) {σsq : ℝ}
    (hσ : 0 < σsq) (X : Matrix α β ℂ) :
    ((1 : Matrix β β ℂ) + (σsq : ℂ)⁻¹ • (Xᴴ * SigmaH * X)).PosDef :=
  have := Fintype.ofFinite β
  (Matrix.PosDef.one (n := β) (R := ℂ)).add_posSemidef
    ((hSigma.conjTranspose_mul_mul_same X).smul
      (Complex.nonneg_iff.mpr ⟨by simp [hσ.le], by simp⟩))

/-- The posterior kernel `Σ_t` is positive semidefinite for any `Σ_h` PSD and `0 < σ²`
(via the block Schur-complement characterization on `(h, y)`). -/
theorem posteriorKernel_posSemidef {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {SigmaH : Matrix α α ℂ} (hSigma : SigmaH.PosSemidef) {σsq : ℝ} (hσ : 0 < σsq)
    (Xbar : Matrix α β ℂ) :
    (posteriorKernel SigmaH σsq Xbar).PosSemidef := by
  classical
  let D : Matrix β β ℂ := Xbarᴴ * SigmaH * Xbar + (σsq : ℂ) • 1
  have hD : D.PosDef := posDef_conjTranspose_mul_add_smul hSigma hσ Xbar
  let _ := hD.isUnit.invertible
  have hjoint : (Matrix.fromBlocks SigmaH (SigmaH * Xbar) (SigmaH * Xbar)ᴴ D).PosSemidef := by
    have hblock : Matrix.fromBlocks SigmaH (SigmaH * Xbar) (SigmaH * Xbar)ᴴ D =
        (Matrix.fromCols (1 : Matrix α α ℂ) Xbar)ᴴ * SigmaH *
          Matrix.fromCols (1 : Matrix α α ℂ) Xbar +
        (Matrix.fromCols (0 : Matrix β α ℂ) (1 : Matrix β β ℂ))ᴴ *
          ((σsq : ℂ) • (1 : Matrix β β ℂ)) *
          Matrix.fromCols (0 : Matrix β α ℂ) (1 : Matrix β β ℂ) := by
      have hH : (SigmaH * Xbar)ᴴ = Xbarᴴ * SigmaH := by
        rw [Matrix.conjTranspose_mul, hSigma.isHermitian.eq]
      rw [hH]
      ext (i | i) (j | j) <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, D, eq_comm]
    rw [hblock]
    exact (hSigma.conjTranspose_mul_mul_same _).add
      (((Matrix.PosSemidef.one (n := β) (R := ℂ)).smul
        (Complex.nonneg_iff.mpr ⟨by simp [hσ.le], by simp⟩)).conjTranspose_mul_mul_same _)
  have hschur := (Matrix.PosDef.fromBlocks₂₂ SigmaH (SigmaH * Xbar) hD).mp hjoint
  have hEq : posteriorKernel SigmaH σsq Xbar =
      SigmaH - SigmaH * Xbar * D⁻¹ * (SigmaH * Xbar)ᴴ := by
    rw [posteriorKernel_eq, Matrix.conjTranspose_mul, hSigma.isHermitian.eq]
    simp only [D, Matrix.mul_assoc]
  rwa [hEq]

/-- The posterior kernel `Σ_t` is Hermitian whenever `Σ_h` is Hermitian PSD and `0 < σ²`. -/
theorem posteriorKernel_isHermitian {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {SigmaH : Matrix α α ℂ} (hSigma : SigmaH.PosSemidef) {σsq : ℝ} (hσ : 0 < σsq)
    (Xbar : Matrix α β ℂ) :
    (posteriorKernel SigmaH σsq Xbar).IsHermitian :=
  (posteriorKernel_posSemidef hSigma hσ Xbar).isHermitian

/-- Column reindexing along an equivalence preserves `posteriorKernel`. -/
theorem posteriorKernel_submatrix_equiv {α β β' : Type*} [Fintype α] [Fintype β] [Fintype β']
    [DecidableEq β] [DecidableEq β'] (SigmaH : Matrix α α ℂ) (σsq : ℝ) (X : Matrix α β ℂ)
    (e : β' ≃ β) :
    posteriorKernel SigmaH σsq (X.submatrix id e) = posteriorKernel SigmaH σsq X := by
  simp only [posteriorKernel_eq]
  congr 1
  let M : Matrix β β ℂ := Xᴴ * SigmaH * X + (σsq : ℂ) • 1
  have hsubM : (X.submatrix id e)ᴴ * SigmaH * (X.submatrix id e) + (σsq : ℂ) • 1 =
      M.submatrix e e := by
    ext i j
    simp only [M, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      e.injective.eq_iff, Finset.sum_mul]
  rw [hsubM]
  have hinv : (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
    change (M.reindex e.symm e.symm)⁻¹ = M⁻¹.reindex e.symm e.symm
    exact Matrix.inv_reindex e.symm e.symm M
  rw [hinv]
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← e.sum_comp]
  refine congrArg (· * SigmaH k j) (Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [← e.sum_comp]

/-- Column reindexing along an equivalence preserves `whiteNoiseMIBits`. -/
theorem whiteNoiseMIBits_submatrix_equiv {α β β' : Type*} [Fintype α] [Fintype β] [Fintype β']
    [DecidableEq β] [DecidableEq β'] (Sigma : Matrix α α ℂ) (σsq : ℝ) (X : Matrix α β ℂ)
    (e : β' ≃ β) :
    whiteNoiseMIBits Sigma σsq (X.submatrix id e) = whiteNoiseMIBits Sigma σsq X := by
  simp only [whiteNoiseMIBits_def]
  have hmat : 1 + (σsq : ℂ)⁻¹ • ((X.submatrix id e)ᴴ * Sigma * (X.submatrix id e)) =
      (1 + (σsq : ℂ)⁻¹ • (Xᴴ * Sigma * X)).reindex e.symm e.symm := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, Matrix.reindex_apply,
      Equiv.symm_symm, smul_eq_mul, e.injective.eq_iff, Finset.sum_mul]
  rw [hmat, Matrix.det_reindex_self]

/-- **Schur-complement determinant factorization** for appending a block of observations:
`det(I + σ⁻² [X̄, Xₙ]ᴴ Σ [X̄, Xₙ]) = det(I + σ⁻² X̄ᴴ Σ X̄) * det(I + σ⁻² Xₙᴴ Σ_post Xₙ)`. -/
theorem det_one_add_fromCols {α β₁ β₂ : Type*} [Fintype α] [Fintype β₁] [Fintype β₂]
    [DecidableEq β₁] [DecidableEq β₂]
    {SigmaH : Matrix α α ℂ} (hSigma : SigmaH.PosSemidef) {σsq : ℝ} (hσ : 0 < σsq)
    (Xbar : Matrix α β₁ ℂ) (Xnext : Matrix α β₂ ℂ) :
    (1 + (σsq : ℂ)⁻¹ •
      ((Matrix.fromCols Xbar Xnext)ᴴ * SigmaH * Matrix.fromCols Xbar Xnext)).det =
      (1 + (σsq : ℂ)⁻¹ • (Xbarᴴ * SigmaH * Xbar)).det *
        (1 + (σsq : ℂ)⁻¹ • (Xnextᴴ * posteriorKernel SigmaH σsq Xbar * Xnext)).det := by
  let c : ℂ := (σsq : ℂ)⁻¹
  have hc0 : (σsq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hA : (1 + c • (Xbarᴴ * SigmaH * Xbar)).PosDef :=
    posDef_one_add_inv_smul_conjTranspose_mul hSigma hσ Xbar
  let _ := hA.isUnit.invertible
  have hblock :
      1 + c • ((Matrix.fromCols Xbar Xnext)ᴴ * SigmaH * Matrix.fromCols Xbar Xnext) =
        Matrix.fromBlocks
          (1 + c • (Xbarᴴ * SigmaH * Xbar))
          (c • (Xbarᴴ * SigmaH * Xnext))
          (c • (Xnextᴴ * SigmaH * Xbar))
          (1 + c • (Xnextᴴ * SigmaH * Xnext)) := by
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul,
      Matrix.fromRows_mul_fromCols]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [hblock, Matrix.det_fromBlocks₁₁]
  congr 2
  have hSinv : (Xbarᴴ * SigmaH * Xbar + (σsq : ℂ) • (1 : Matrix β₁ β₁ ℂ))⁻¹ =
      c • (1 + c • (Xbarᴴ * SigmaH * Xbar))⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    have hS_eq : Xbarᴴ * SigmaH * Xbar + (σsq : ℂ) • (1 : Matrix β₁ β₁ ℂ) =
        (σsq : ℂ) • (1 + c • (Xbarᴴ * SigmaH * Xbar)) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hc0, one_smul, add_comm]
    rw [hS_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)]
  rw [Matrix.invOf_eq_nonsing_inv, posteriorKernel_eq]
  simp only [c] at hSinv ⊢
  rw [hSinv]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc, smul_sub]
  abel

/-- Additive decomposition of `whiteNoiseMIBits` when appending a block of observations:
`I([X̄, Xₙ]) = I(X̄) + I_post(Xₙ)`. -/
theorem whiteNoiseMIBits_fromCols {α β₁ β₂ : Type*} [Fintype α] [Fintype β₁] [Fintype β₂]
    [DecidableEq β₁] [DecidableEq β₂]
    {SigmaH : Matrix α α ℂ} (hSigma : SigmaH.PosSemidef) {σsq : ℝ} (hσ : 0 < σsq)
    (Xbar : Matrix α β₁ ℂ) (Xnext : Matrix α β₂ ℂ) :
    whiteNoiseMIBits SigmaH σsq (Matrix.fromCols Xbar Xnext) =
      whiteNoiseMIBits SigmaH σsq Xbar +
        whiteNoiseMIBits (posteriorKernel SigmaH σsq Xbar) σsq Xnext := by
  simp only [whiteNoiseMIBits_def]
  rw [det_one_add_fromCols hSigma hσ Xbar Xnext]
  have hpost : (posteriorKernel SigmaH σsq Xbar).PosSemidef :=
    posteriorKernel_posSemidef hSigma hσ Xbar
  let M1 : Matrix β₁ β₁ ℂ := 1 + (((σsq⁻¹ : ℝ) : ℂ) • (Xbarᴴ * SigmaH * Xbar))
  let M2 : Matrix β₂ β₂ ℂ :=
    1 + (((σsq⁻¹ : ℝ) : ℂ) • (Xnextᴴ * posteriorKernel SigmaH σsq Xbar * Xnext))
  obtain ⟨-, hd1_im, hd1_ge⟩ :=
    det_one_add_smul_posSemidef (hSigma.conjTranspose_mul_mul_same Xbar) (inv_nonneg.mpr hσ.le)
  obtain ⟨-, hd2_im, hd2_ge⟩ :=
    det_one_add_smul_posSemidef (hpost.conjTranspose_mul_mul_same Xnext) (inv_nonneg.mpr hσ.le)
  have hd1_pos : 0 < M1.det.re := lt_of_lt_of_le zero_lt_one hd1_ge
  have hd2_pos : 0 < M2.det.re := lt_of_lt_of_le zero_lt_one hd2_ge
  have h1c : M1.det = (M1.det.re : ℂ) := Complex.ext rfl hd1_im
  have h2c : M2.det = (M2.det.re : ℂ) := Complex.ext rfl hd2_im
  rw [← Complex.ofReal_inv]
  change Real.logb 2 (M1.det * M2.det).re = Real.logb 2 M1.det.re + Real.logb 2 M2.det.re
  rw [h1c, h2c, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact Real.logb_mul hd1_pos.ne' hd2_pos.ne'

/-- Reindexing `obsBlockMatrix` over `t + 1` timeslots by `prodFinSuccEquiv` matches
`obsBlockAppend`. -/
theorem obsBlockMatrix_submatrix_prodFinSuccEquiv {N_T N_R N_RF t : ℕ}
    (v : Fin (t + 1) → Fin N_T → ℂ) (W : Fin (t + 1) → Matrix (Fin N_R) (Fin N_RF) ℂ) :
    (obsBlockMatrix v W).submatrix id (prodFinSuccEquiv t N_RF).symm =
      obsBlockAppend (obsBlockMatrix (fun q ↦ v q.castSucc) (fun q ↦ W q.castSucc))
        (obsMatrix (v (Fin.last t)) (W (Fin.last t))) := by
  ext ij s
  rcases s with ⟨q, k⟩ | k <;> simp

/-- **Recursive mutual-information increment `ΔI_{t+1}`**:
`I(ȳ_{t+1}; h) - I(ȳ_t; h) = log₂ det(I + σ⁻² X_{t+1}ᴴ Σ_t X_{t+1})`. -/
theorem whiteNoiseMIBits_obsBlockMatrix_succ_sub {N_T N_R N_RF t : ℕ}
    {SigmaH : Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ}
    (hSigma : SigmaH.PosSemidef) {σsq : ℝ} (hσ : 0 < σsq)
    (v : Fin (t + 1) → Fin N_T → ℂ) (W : Fin (t + 1) → Matrix (Fin N_R) (Fin N_RF) ℂ) :
    whiteNoiseMIBits SigmaH σsq (obsBlockMatrix v W) -
        whiteNoiseMIBits SigmaH σsq
          (obsBlockMatrix (fun q ↦ v q.castSucc) (fun q ↦ W q.castSucc)) =
      whiteNoiseMIBits
        (posteriorKernel SigmaH σsq
          (obsBlockMatrix (fun q ↦ v q.castSucc) (fun q ↦ W q.castSucc)))
        σsq (obsMatrix (v (Fin.last t)) (W (Fin.last t))) := by
  rw [← whiteNoiseMIBits_submatrix_equiv SigmaH σsq (obsBlockMatrix v W)
    (prodFinSuccEquiv t N_RF).symm, obsBlockMatrix_submatrix_prodFinSuccEquiv,
    obsBlockAppend_def, whiteNoiseMIBits_fromCols hSigma hσ]
  ring

/-- **Woodbury/Schur posterior covariance recursion**: updating the posterior kernel with
`[X̄, Xₙ]` in one batch equals updating `Σ_post(X̄)` sequentially with `Xₙ`, for any PSD `Σ_h`
and `0 < σ²`. -/
theorem posteriorKernel_fromCols {α β₁ β₂ : Type*} [Fintype α] [Fintype β₁] [Fintype β₂]
    [DecidableEq β₁] [DecidableEq β₂]
    {SigmaH : Matrix α α ℂ} (hSigma : SigmaH.PosSemidef) {σsq : ℝ} (hσ : 0 < σsq)
    (Xbar : Matrix α β₁ ℂ) (Xnext : Matrix α β₂ ℂ) :
    posteriorKernel SigmaH σsq (Matrix.fromCols Xbar Xnext) =
      posteriorKernel (posteriorKernel SigmaH σsq Xbar) σsq Xnext := by
  let A : Matrix β₁ β₁ ℂ := Xbarᴴ * SigmaH * Xbar + (σsq : ℂ) • 1
  let B : Matrix β₁ β₂ ℂ := Xbarᴴ * SigmaH * Xnext
  let C : Matrix β₂ β₁ ℂ := Xnextᴴ * SigmaH * Xbar
  let D : Matrix β₂ β₂ ℂ := Xnextᴴ * SigmaH * Xnext + (σsq : ℂ) • 1
  let Sigma' : Matrix α α ℂ := posteriorKernel SigmaH σsq Xbar
  let S' : Matrix β₂ β₂ ℂ := D - C * A⁻¹ * B
  have hA : A.PosDef := posDef_conjTranspose_mul_add_smul hSigma hσ Xbar
  have hS'_eq : S' = Xnextᴴ * Sigma' * Xnext + (σsq : ℂ) • 1 := by
    simp only [S', D, C, B, Sigma', posteriorKernel_eq, A, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
    abel
  have hS' : S'.PosDef := by
    rw [hS'_eq]
    exact posDef_conjTranspose_mul_add_smul (posteriorKernel_posSemidef hSigma hσ Xbar) hσ Xnext
  let _ := hA.isUnit.invertible
  let _ : Invertible (D - C * ⅟A * B) := by
    rw [Matrix.invOf_eq_nonsing_inv]
    exact hS'.isUnit.invertible
  have hM_eq : (Matrix.fromCols Xbar Xnext)ᴴ * SigmaH * Matrix.fromCols Xbar Xnext +
      (σsq : ℂ) • (1 : Matrix (β₁ ⊕ β₂) (β₁ ⊕ β₂) ℂ) = Matrix.fromBlocks A B C D := by
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul,
      Matrix.fromRows_mul_fromCols]
    ext (i | i) (j | j) <;> simp [A, B, C, D, Matrix.one_apply]
  have hM : (Matrix.fromBlocks A B C D).PosDef := by
    rw [← hM_eq]
    exact posDef_conjTranspose_mul_add_smul hSigma hσ (Matrix.fromCols Xbar Xnext)
  let _ := hM.isUnit.invertible
  have hinv : (Matrix.fromBlocks A B C D)⁻¹ =
      Matrix.fromBlocks (A⁻¹ + A⁻¹ * B * S'⁻¹ * C * A⁻¹) (-(A⁻¹ * B * S'⁻¹))
        (-(S'⁻¹ * C * A⁻¹)) S'⁻¹ := by
    simpa only [Matrix.invOf_eq_nonsing_inv, S'] using Matrix.invOf_fromBlocks₁₁_eq A B C D
  have hP : SigmaH * Matrix.fromCols Xbar Xnext * (Matrix.fromBlocks A B C D)⁻¹ *
      (Matrix.fromCols Xbar Xnext)ᴴ * SigmaH =
      SigmaH * Xbar * A⁻¹ * Xbarᴴ * SigmaH + Sigma' * Xnext * S'⁻¹ * Xnextᴴ * Sigma' := by
    let P₁ : Matrix α β₁ ℂ := SigmaH * Xbar
    let P₂ : Matrix α β₂ ℂ := SigmaH * Xnext
    have hL : SigmaH * Matrix.fromCols Xbar Xnext = Matrix.fromCols P₁ P₂ :=
      Matrix.mul_fromCols SigmaH Xbar Xnext
    have hR : (Matrix.fromCols Xbar Xnext)ᴴ * SigmaH =
        Matrix.fromRows (Xbarᴴ * SigmaH) (Xnextᴴ * SigmaH) := by
      rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul]
    rw [hL, hinv, Matrix.fromCols_mul_fromBlocks, Matrix.mul_assoc _ _ SigmaH, hR,
      Matrix.fromCols_mul_fromRows]
    have hQ1 : P₂ - P₁ * A⁻¹ * B = Sigma' * Xnext := by
      simp only [P₂, P₁, B, Sigma', posteriorKernel_eq, A, Matrix.sub_mul, Matrix.mul_assoc]
    have hQ2 : Xnextᴴ * SigmaH - C * A⁻¹ * (Xbarᴴ * SigmaH) = Xnextᴴ * Sigma' := by
      simp only [C, Sigma', posteriorKernel_eq, A, Matrix.mul_sub, Matrix.mul_assoc]
    have hexpand :
        (P₁ * (A⁻¹ + A⁻¹ * B * S'⁻¹ * C * A⁻¹) + P₂ * -(S'⁻¹ * C * A⁻¹)) * (Xbarᴴ * SigmaH) +
          (P₁ * -(A⁻¹ * B * S'⁻¹) + P₂ * S'⁻¹) * (Xnextᴴ * SigmaH) =
          P₁ * A⁻¹ * (Xbarᴴ * SigmaH) +
            (P₂ - P₁ * A⁻¹ * B) * S'⁻¹ * (Xnextᴴ * SigmaH - C * A⁻¹ * (Xbarᴴ * SigmaH)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [hexpand, hQ1, hQ2]
    simp only [P₁, Matrix.mul_assoc]
  rw [posteriorKernel_eq, hM_eq, hP, posteriorKernel_eq, ← hS'_eq]
  change SigmaH -
      (SigmaH * Xbar * A⁻¹ * Xbarᴴ * SigmaH + Sigma' * Xnext * S'⁻¹ * Xnextᴴ * Sigma') =
    Sigma' - Sigma' * Xnext * S'⁻¹ * Xnextᴴ * Sigma'
  simp only [Sigma', posteriorKernel_eq, A]
  abel

/-- Posterior covariance recursion specialized to `obsBlockAppend`. -/
theorem posteriorKernel_obsBlockAppend {N_T N_R N_RF t : ℕ}
    {SigmaH : Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ}
    (hSigma : SigmaH.PosSemidef) {σsq : ℝ} (hσ : 0 < σsq)
    (Xbar : Matrix (Fin N_T × Fin N_R) (Fin t × Fin N_RF) ℂ)
    (Xnext : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ) :
    posteriorKernel SigmaH σsq (obsBlockAppend Xbar Xnext) =
      posteriorKernel (posteriorKernel SigmaH σsq Xbar) σsq Xnext := by
  rw [obsBlockAppend_def, posteriorKernel_fromCols hSigma hσ]

/-- Posterior covariance recursion for `obsBlockMatrix` across consecutive timeslots. -/
theorem posteriorKernel_obsBlockMatrix_succ {N_T N_R N_RF t : ℕ}
    {SigmaH : Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ}
    (hSigma : SigmaH.PosSemidef) {σsq : ℝ} (hσ : 0 < σsq)
    (v : Fin (t + 1) → Fin N_T → ℂ) (W : Fin (t + 1) → Matrix (Fin N_R) (Fin N_RF) ℂ) :
    posteriorKernel SigmaH σsq (obsBlockMatrix v W) =
      posteriorKernel
        (posteriorKernel SigmaH σsq
          (obsBlockMatrix (fun q ↦ v q.castSucc) (fun q ↦ W q.castSucc)))
        σsq (obsMatrix (v (Fin.last t)) (W (Fin.last t))) := by
  rw [← posteriorKernel_submatrix_equiv SigmaH σsq (obsBlockMatrix v W)
    (prodFinSuccEquiv t N_RF).symm, obsBlockMatrix_submatrix_prodFinSuccEquiv,
    posteriorKernel_obsBlockAppend hSigma hσ]

end PosteriorAndMIIncrement

/-! ### 3. Eigenvector Preservation and Kronecker Spectral Factorization -/

section SpectralPreservation

/-- **Eigenvector preservation under selected eigen-columns**: when `Σ_t` has unitary spectral
decomposition `U diag(λ) Uᴴ` (`Uᴴ U = 1`, `λ ≥ 0`) and `X_{t+1} = √P U(:, s)`,
`posteriorKernel Σ_t σ² X_{t+1}` shares the eigenvector matrix `U` and maps each selected
eigenvalue `λ_i` to `iceStep P σ² λ_i` while preserving all unselected eigenvalues. -/
theorem posteriorKernel_evd_embedding {α : Type*} [Fintype α] [DecidableEq α] {N_RF : ℕ}
    {U : Matrix α α ℂ} (hU : Uᴴ * U = 1) {lam : α → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {σsq P : ℝ} (hσ : 0 < σsq) (hP : 0 ≤ P) (s : Fin N_RF ↪ α) :
    let Sigma : Matrix α α ℂ := U * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uᴴ
    let Xnext : Matrix α (Fin N_RF) ℂ := Matrix.of fun i k ↦ (Real.sqrt P : ℂ) * U i (s k)
    posteriorKernel Sigma σsq Xnext =
      U * Matrix.diagonal (fun i ↦
        if ∃ k, s k = i then (iceStep P σsq (lam i) : ℂ) else (lam i : ℂ)) * Uᴴ := by
  intro Sigma Xnext
  let D : Matrix α α ℂ := Matrix.diagonal (fun i ↦ (lam i : ℂ))
  let E : Matrix α (Fin N_RF) ℂ :=
    Matrix.of fun i k ↦ if i = s k then (Real.sqrt P : ℂ) else 0
  have hXE : Xnext = U * E := by
    ext i k
    simp [Xnext, E, Matrix.mul_apply, mul_ite, mul_comm (Real.sqrt P : ℂ)]
  have hSigmaX : Sigma * Xnext = U * (D * E) := by
    rw [hXE]
    calc
      (U * D * Uᴴ) * (U * E) = U * D * (Uᴴ * U) * E := by simp only [Matrix.mul_assoc]
      _ = U * (D * E) := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hXSigma : Xnextᴴ * Sigma = (Eᴴ * D) * Uᴴ := by
    rw [hXE, Matrix.conjTranspose_mul]
    calc
      (Eᴴ * Uᴴ) * (U * D * Uᴴ) = Eᴴ * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = (Eᴴ * D) * Uᴴ := by rw [hU, Matrix.mul_one]
  have hXSigmaX : Xnextᴴ * Sigma * Xnext =
      Matrix.diagonal (fun k : Fin N_RF ↦ (P * lam (s k) : ℂ)) := by
    rw [Matrix.mul_assoc Xnextᴴ Sigma Xnext, hSigmaX, hXE, Matrix.conjTranspose_mul]
    have hmid : (Eᴴ * Uᴴ) * (U * (D * E)) = Eᴴ * D * E := by
      calc
        (Eᴴ * Uᴴ) * (U * (D * E)) = Eᴴ * (Uᴴ * U) * (D * E) := by
          simp only [Matrix.mul_assoc]
        _ = Eᴴ * D * E := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmid]
    ext k₁ k₂
    simp only [E, D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases h1 : s k₂ = s k₁ <;> by_cases h2 : k₁ = k₂
    · subst h2
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      calc
        (Real.sqrt P : ℂ) * (lam (s k₁) : ℂ) * (Real.sqrt P : ℂ)
          = ((Real.sqrt P : ℂ) * (Real.sqrt P : ℂ)) * (lam (s k₁) : ℂ) := by ring
        _ = (P * lam (s k₁) : ℂ) := by rw [sqrt_mul_sqrt_complex hP]
    · exfalso; exact h2 (s.injective h1.symm)
    · exfalso; exact h1 (congrArg s h2.symm)
    · simp only [h1, h2, ↓reduceIte, star_zero, zero_mul]
  have hcapInv :
      (Xnextᴴ * Sigma * Xnext + (σsq : ℂ) • (1 : Matrix (Fin N_RF) (Fin N_RF) ℂ))⁻¹ =
        Matrix.diagonal (fun k : Fin N_RF ↦ ((P * lam (s k) + σsq : ℝ)⁻¹ : ℂ)) := by
    have hcap : Xnextᴴ * Sigma * Xnext + (σsq : ℂ) • (1 : Matrix (Fin N_RF) (Fin N_RF) ℂ) =
        Matrix.diagonal (fun k : Fin N_RF ↦ (P * lam (s k) + σsq : ℂ)) := by
      rw [hXSigmaX]
      ext k₁ k₂
      simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      split_ifs <;> simp [add_comm]
    rw [hcap]
    refine Matrix.inv_eq_right_inv ?_
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs with hk
    · subst hk
      have hpos_r : P * lam (s k₁) + σsq ≠ 0 := by linarith [mul_nonneg hP (hlam (s k₁))]
      have hpos : ((P * lam (s k₁) + σsq : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos_r
      push_cast at hpos ⊢
      exact mul_inv_cancel₀ hpos
    · simp
  have hEcapE : E * (Xnextᴴ * Sigma * Xnext + (σsq : ℂ) • 1)⁻¹ * Eᴴ =
      Matrix.diagonal (fun i ↦
        if ∃ k, s k = i then ((P / (P * lam i + σsq) : ℝ) : ℂ) else 0) := by
    rw [hcapInv]
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, E,
      Matrix.of_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [↓reduceIte]
      by_cases hex : ∃ k, s k = i₁
      · obtain ⟨k₀, hk₀⟩ := hex
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨k₀, hk₀⟩)), Finset.sum_eq_single k₀]
        · simp only [hk₀, ↓reduceIte]
          calc
            (Real.sqrt P : ℂ) * ((P * lam i₁ + σsq : ℝ)⁻¹ : ℂ) * star (Real.sqrt P : ℂ)
              = ((Real.sqrt P : ℂ) * (Real.sqrt P : ℂ)) * ((P * lam i₁ + σsq : ℝ)⁻¹ : ℂ) := by
                  rw [Complex.star_def, Complex.conj_ofReal]; ring
            _ = ((P / (P * lam i₁ + σsq) : ℝ) : ℂ) := by
                rw [sqrt_mul_sqrt_complex hP, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
                  div_eq_mul_inv]
        · intro k _ hkne
          have hne : i₁ ≠ s k := fun h ↦ hkne (s.injective (h.symm.trans hk₀.symm))
          simp [hne]
        · intro hk0; exact False.elim (hk0 (Finset.mem_univ k₀))
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hex h))]
        exact Finset.sum_eq_zero fun k _ ↦ by
          have hne : i₁ ≠ s k := fun h ↦ hex ⟨k, h.symm⟩
          simp [hne]
    · simp only [hi, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ by
        split_ifs with h1 h2
        · exfalso; exact hi (h1.trans h2.symm)
        · simp
        · simp
  let M : Matrix α α ℂ :=
    Matrix.diagonal fun i ↦ if ∃ k, s k = i then ((P / (P * lam i + σsq) : ℝ) : ℂ) else 0
  have hprod : Sigma * Xnext * (Xnextᴴ * Sigma * Xnext + (σsq : ℂ) • 1)⁻¹ * Xnextᴴ * Sigma =
      U * (D * M * D) * Uᴴ := by
    calc
      Sigma * Xnext * (Xnextᴴ * Sigma * Xnext + (σsq : ℂ) • 1)⁻¹ * Xnextᴴ * Sigma
        = (Sigma * Xnext) * (Xnextᴴ * Sigma * Xnext + (σsq : ℂ) • 1)⁻¹ * (Xnextᴴ * Sigma) := by
          simp only [Matrix.mul_assoc]
      _ = (U * (D * E)) * (Xnextᴴ * Sigma * Xnext + (σsq : ℂ) • 1)⁻¹ * ((Eᴴ * D) * Uᴴ) := by
          rw [hSigmaX, hXSigma]
      _ = U * (D * (E * (Xnextᴴ * Sigma * Xnext + (σsq : ℂ) • 1)⁻¹ * Eᴴ) * D) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (D * M * D) * Uᴴ := by rw [hEcapE]
  have hmid : D - D * M * D =
      Matrix.diagonal (fun i ↦
        if ∃ k, s k = i then (iceStep P σsq (lam i) : ℂ) else (lam i : ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, D, M, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hex : ∃ k, s k = i
      · simp only [hex, ↓reduceIte]
        have hden : P * lam i + σsq ≠ 0 := by linarith [mul_nonneg hP (hlam i)]
        have hden' : lam i * P + σsq ≠ 0 := by linarith [mul_nonneg hP (hlam i)]
        norm_cast
        rw [iceStep_def]
        field_simp [hden, hden']
        ring
      · simp [hex]
    · simp [hij]
  rw [posteriorKernel_eq, hprod]
  calc
    U * D * Uᴴ - U * (D * M * D) * Uᴴ
      = (U * D - U * (D * M * D)) * Uᴴ := by rw [Matrix.sub_mul]
    _ = U * (D - D * M * D) * Uᴴ := by rw [Matrix.mul_sub]
    _ = _ := by rw [hmid]

/-- Selecting the top `N_RF` eigenvectors of `Σ_t = U diag(λ) Uᴴ` updates only those `N_RF`
eigenvalues by `λ ↦ iceStep P σ² λ`. -/
theorem posteriorKernel_evd_topK {N N_RF : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} (hU : Uᴴ * U = 1)
    {lam : Fin N → ℝ} (hlam : ∀ i, 0 ≤ lam i) {σsq P : ℝ} (hσ : 0 < σsq) (hP : 0 ≤ P)
    (hRF : N_RF ≤ N) :
    let Sigma : Matrix (Fin N) (Fin N) ℂ := U * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uᴴ
    let Xnext : Matrix (Fin N) (Fin N_RF) ℂ :=
      Matrix.of fun i k ↦ (Real.sqrt P : ℂ) * U i (Fin.castLE hRF k)
    posteriorKernel Sigma σsq Xnext =
      U * Matrix.diagonal (fun i : Fin N ↦
        if (i : ℕ) < N_RF then (iceStep P σsq (lam i) : ℂ) else (lam i : ℂ)) * Uᴴ := by
  intro Sigma Xnext
  let s : Fin N_RF ↪ Fin N := ⟨Fin.castLE hRF, Fin.castLE_injective hRF⟩
  have hX : Xnext = Matrix.of fun i k ↦ (Real.sqrt P : ℂ) * U i (s k) := rfl
  rw [hX, posteriorKernel_evd_embedding hU hlam hσ hP s]
  congr 2
  ext i j
  simp only [Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    by_cases h1 : ∃ k, s k = i <;> by_cases h2 : (i : ℕ) < N_RF
    · simp only [h1, h2, ↓reduceIte]
    · exfalso; obtain ⟨k, rfl⟩ := h1; exact h2 k.2
    · exfalso; exact h1 ⟨⟨i.1, h2⟩, Fin.ext rfl⟩
    · simp only [h1, h2, ↓reduceIte]
  · simp [hij]

/-- The Kronecker product of two unitary matrices is unitary. -/
theorem kronecker_mem_unitaryGroup {N_T N_R : ℕ}
    {U_T : Matrix (Fin N_T) (Fin N_T) ℂ} {U_R : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hUT : U_T ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    (hUR : U_R ∈ Matrix.unitaryGroup (Fin N_R) ℂ) :
    U_T ⊗ₖ U_R ∈ Matrix.unitaryGroup (Fin N_T × Fin N_R) ℂ :=
  Matrix.kronecker_mem_unitary hUT hUR

/-- Given unitary eigendecompositions `Σ_T = U_T diag(α) U_Tᴴ` and `Σ_R = U_R diag(β) U_Rᴴ`,
the Kronecker prior `Σ_T ⊗ Σ_R` factors as `(U_T ⊗ U_R) diag(α ⊗ β) (U_T ⊗ U_R)ᴴ` and equals
`posteriorEigenKernel a b (α * β)` for the bases `a_i = U_T(:, i)` and `b_j = U_R(:, j)`. -/
theorem kronecker_evd_eq_posteriorEigenKernel {N_T N_R : ℕ}
    {SigmaT U_T : Matrix (Fin N_T) (Fin N_T) ℂ}
    {SigmaR U_R : Matrix (Fin N_R) (Fin N_R) ℂ}
    (α : Fin N_T → ℝ) (β : Fin N_R → ℝ)
    (hST : SigmaT = U_T * Matrix.diagonal (fun i ↦ (α i : ℂ)) * U_Tᴴ)
    (hSR : SigmaR = U_R * Matrix.diagonal (fun j ↦ (β j : ℂ)) * U_Rᴴ) :
    let a : Fin N_T → Fin N_T → ℂ := fun i k ↦ U_T k i
    let b : Fin N_R → Fin N_R → ℂ := fun j l ↦ U_R l j
    SigmaT ⊗ₖ SigmaR =
      (U_T ⊗ₖ U_R) * Matrix.diagonal (fun p : Fin N_T × Fin N_R ↦ (α p.1 * β p.2 : ℂ)) *
        (U_T ⊗ₖ U_R)ᴴ ∧
    SigmaT ⊗ₖ SigmaR = posteriorEigenKernel a b (fun i j ↦ α i * β j) := by
  intro a b
  have h1 : SigmaT ⊗ₖ SigmaR =
      (U_T ⊗ₖ U_R) * Matrix.diagonal (fun p : Fin N_T × Fin N_R ↦ (α p.1 * β p.2 : ℂ)) *
        (U_T ⊗ₖ U_R)ᴴ := by
    rw [hST, hSR, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
      Matrix.diagonal_kronecker_diagonal, Matrix.conjTranspose_kronecker]
  refine ⟨h1, ?_⟩
  rw [h1]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, posteriorEigenKernel_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [a, b, star_mul']; push_cast; ring

/-- Matrix factorization `posteriorEigenKernel a b lam = U₀ diag(lam) U₀ᴴ`. -/
theorem posteriorEigenKernel_eq_conj_diagonal {N_T N_R : ℕ}
    (a : Fin N_T → Fin N_T → ℂ) (b : Fin N_R → Fin N_R → ℂ) (lam : Fin N_T → Fin N_R → ℝ) :
    let U₀ : Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ :=
      (Matrix.of fun r i ↦ a i r) ⊗ₖ (Matrix.of fun r j ↦ b j r)
    posteriorEigenKernel a b lam =
      U₀ * Matrix.diagonal (fun p : Fin N_T × Fin N_R ↦ (lam p.1 p.2 : ℂ)) * U₀ᴴ := by
  intro U₀
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [posteriorEigenKernel_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, U₀, Matrix.kronecker_apply, Matrix.of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `posteriorEigenKernel a b lam` is Hermitian for any real eigenvalue table `lam`. -/
theorem posteriorEigenKernel_isHermitian {N_T N_R : ℕ}
    (a : Fin N_T → Fin N_T → ℂ) (b : Fin N_R → Fin N_R → ℂ) (lam : Fin N_T → Fin N_R → ℝ) :
    (posteriorEigenKernel a b lam).IsHermitian := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.conjTranspose_apply, posteriorEigenKernel_apply, star_sum, star_mul',
    Complex.conj_conj, Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `posteriorEigenKernel a b lam` is positive semidefinite whenever `0 ≤ lam i j`. -/
theorem posteriorEigenKernel_posSemidef {N_T N_R : ℕ}
    (a : Fin N_T → Fin N_T → ℂ) (b : Fin N_R → Fin N_R → ℂ) {lam : Fin N_T → Fin N_R → ℝ}
    (hlam : ∀ i j, 0 ≤ lam i j) :
    (posteriorEigenKernel a b lam).PosSemidef := by
  rw [posteriorEigenKernel_eq_conj_diagonal]
  have hdiag : (Matrix.diagonal fun p : Fin N_T × Fin N_R ↦ (lam p.1 p.2 : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun p ↦ Complex.nonneg_iff.mpr ⟨hlam p.1 p.2, rfl⟩
  exact hdiag.mul_mul_conjTranspose_same _

/-- Selecting `v = √P a_{n_T}^*` and `W = [b_{s(0)}, ..., b_{s(N_RF - 1)}]` updates
`posteriorEigenKernel a b lam` to `posteriorEigenKernel a b (updateEigenTable P σ² lam n_T S)`. -/
theorem posteriorKernel_posteriorEigenKernel {N_T N_R N_RF : ℕ}
    {a : Fin N_T → Fin N_T → ℂ} {b : Fin N_R → Fin N_R → ℂ}
    (ha : ∀ i₁ i₂, star (a i₁) ⬝ᵥ a i₂ = if i₁ = i₂ then 1 else 0)
    (hb : ∀ j₁ j₂, star (b j₁) ⬝ᵥ b j₂ = if j₁ = j₂ then 1 else 0)
    {lam : Fin N_T → Fin N_R → ℝ} (hlam : ∀ i j, 0 ≤ lam i j)
    {σsq P : ℝ} (hσ : 0 < σsq) (hP : 0 ≤ P) (nT : Fin N_T) (s : Fin N_RF ↪ Fin N_R) :
    let v : Fin N_T → ℂ := fun i ↦ (Real.sqrt P : ℂ) * star (a nT i)
    let W : Matrix (Fin N_R) (Fin N_RF) ℂ := Matrix.of fun r k ↦ b (s k) r
    posteriorKernel (posteriorEigenKernel a b lam) σsq (obsMatrix v W) =
      posteriorEigenKernel a b (updateEigenTable P σsq lam nT (Finset.univ.map s)) := by
  intro v W
  let U₀ : Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ :=
    (Matrix.of fun r i ↦ a i r) ⊗ₖ (Matrix.of fun r j ↦ b j r)
  have hU₀ : U₀ᴴ * U₀ = 1 := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [U₀, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.kronecker_apply, Matrix.one_apply, Prod.ext_iff]
    have hA : ((Matrix.of fun r i ↦ a i r)ᴴ * (Matrix.of fun r i ↦ a i r)) i₁ i₂ =
        if i₁ = i₂ then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using ha i₁ i₂
    have hB : ((Matrix.of fun r j ↦ b j r)ᴴ * (Matrix.of fun r j ↦ b j r)) j₁ j₂ =
        if j₁ = j₂ then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using hb j₁ j₂
    rw [hA, hB]
    split_ifs <;> simp_all
  let s' : Fin N_RF ↪ Fin N_T × Fin N_R :=
    ⟨fun k ↦ (nT, s k), fun k₁ k₂ h ↦ s.injective (congrArg Prod.snd h)⟩
  have hobs : obsMatrix v W =
      Matrix.of fun ij k ↦ (Real.sqrt P : ℂ) * U₀ ij (s' k) := by
    ext ⟨i, j⟩ k
    change obsMatrix v W (i, j) k = (Real.sqrt P : ℂ) * U₀ (i, j) (nT, s k)
    simp only [obsMatrix_apply, v, W, U₀, Matrix.of_apply, Matrix.kroneckerMap_apply,
      star_mul', Complex.conj_conj, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [posteriorEigenKernel_eq_conj_diagonal, hobs,
    posteriorKernel_evd_embedding hU₀ (fun p ↦ hlam p.1 p.2) hσ hP s',
    posteriorEigenKernel_eq_conj_diagonal]
  congr 2
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.diagonal_apply, updateEigenTable_apply, Finset.mem_map, Finset.mem_univ,
    true_and, s', Prod.ext_iff]
  split_ifs with hij h1 h2 h3
  · rfl
  · exfalso; obtain ⟨k, hk1, hk2⟩ := h1; exact h2 ⟨hk1.symm, k, hk2⟩
  · exfalso; obtain ⟨h1', k, hk2⟩ := h3; exact h1 ⟨k, h1'.symm, hk2⟩
  · rfl
  · rfl

end SpectralPreservation

/-! ### 4. Eigenvector Selection Reduction and `t = 0` Equivalence -/

section EigenvectorSelection

private lemma obsMatrix_conjTranspose_mul_vecMulVec_mul {N_T N_R N_RF : ℕ}
    (u : Fin N_T → ℂ) (w : Fin N_R → ℂ) (v : Fin N_T → ℂ) (W : Matrix (Fin N_R) (Fin N_RF) ℂ) :
    (obsMatrix v W)ᴴ *
        Matrix.vecMulVec (fun p : Fin N_T × Fin N_R ↦ u p.1 * w p.2)
          (star fun p : Fin N_T × Fin N_R ↦ u p.1 * w p.2) * obsMatrix v W =
      (Complex.normSq (star u ⬝ᵥ star v) : ℂ) •
        (Wᴴ * Matrix.vecMulVec w (star w) * W) := by
  ext k₁ k₂
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, obsMatrix_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
    star_mul', star_star, dotProduct, Complex.normSq_eq_conj_mul_self]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, x_1]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x_1 _
  conv_lhs => rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j₁ _
  apply Finset.sum_congr rfl; intro y _
  simp only [← Complex.star_def, star_star]
  ring

/-- Gram decomposition for `Σ_t = posteriorEigenKernel a b lam`:
`(v^* ⊗ W)ᴴ Σ_t (v^* ⊗ W) = ∑_{n_T, n_R} λ_{n_T, n_R} |a_{n_T}ᴴ v^*|² (Wᴴ b_{n_R} b_{n_R}ᴴ W)`. -/
theorem obsMatrix_conjTranspose_mul_posteriorEigenKernel_mul {N_T N_R N_RF : ℕ}
    (a : Fin N_T → Fin N_T → ℂ) (b : Fin N_R → Fin N_R → ℂ) (lam : Fin N_T → Fin N_R → ℝ)
    (v : Fin N_T → ℂ) (W : Matrix (Fin N_R) (Fin N_RF) ℂ) :
    (obsMatrix v W)ᴴ * posteriorEigenKernel a b lam * obsMatrix v W =
      ∑ nT : Fin N_T, ∑ nR : Fin N_R,
        ((lam nT nR * Complex.normSq (star (a nT) ⬝ᵥ star v) : ℝ) : ℂ) •
          (Wᴴ * Matrix.vecMulVec (b nR) (star (b nR)) * W) := by
  rw [posteriorEigenKernel_def]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun nT _ ↦ Finset.sum_congr rfl fun nR _ ↦ ?_
  rw [obsMatrix_conjTranspose_mul_vecMulVec_mul (a nT) (b nR) v W, smul_smul, Complex.ofReal_mul]

/-- Mutual-information increment objective evaluated at `Σ_t` in spectral outer-product form. -/
theorem whiteNoiseMIBits_posteriorEigenKernel {N_T N_R N_RF : ℕ}
    (a : Fin N_T → Fin N_T → ℂ) (b : Fin N_R → Fin N_R → ℂ) (lam : Fin N_T → Fin N_R → ℝ)
    (σsq : ℝ) (v : Fin N_T → ℂ) (W : Matrix (Fin N_R) (Fin N_RF) ℂ) :
    whiteNoiseMIBits (posteriorEigenKernel a b lam) σsq (obsMatrix v W) =
      Real.logb 2
        ((1 + (σsq : ℂ)⁻¹ • ∑ nT : Fin N_T, ∑ nR : Fin N_R,
          ((lam nT nR * Complex.normSq (star (a nT) ⬝ᵥ star v) : ℝ) : ℂ) •
            (Wᴴ * Matrix.vecMulVec (b nR) (star (b nR)) * W)).det).re := by
  rw [whiteNoiseMIBits_def, obsMatrix_conjTranspose_mul_posteriorEigenKernel_mul]

/-- Orthogonality Kronecker-delta identities for selected eigenvector precoder `v = √P a_{n_T}^*`
and combiner `W = [b_{s(0)}, ..., b_{s(N_RF - 1)}]`. -/
theorem orthonormal_selected_precoder_combiner {N_T N_R N_RF : ℕ}
    {a : Fin N_T → Fin N_T → ℂ} {b : Fin N_R → Fin N_R → ℂ}
    (ha : ∀ i₁ i₂, star (a i₁) ⬝ᵥ a i₂ = if i₁ = i₂ then 1 else 0)
    (hb : ∀ j₁ j₂, star (b j₁) ⬝ᵥ b j₂ = if j₁ = j₂ then 1 else 0)
    {P : ℝ} (hP : 0 ≤ P) (nT : Fin N_T) {s : Fin N_RF → Fin N_R} (hs : Function.Injective s) :
    let v : Fin N_T → ℂ := fun i ↦ (Real.sqrt P : ℂ) * star (a nT i)
    let W : Matrix (Fin N_R) (Fin N_RF) ℂ := Matrix.of fun r k ↦ b (s k) r
    (∑ n : Fin N_T, Complex.normSq (v n) = P) ∧
      Wᴴ * W = 1 ∧
      (∀ m : Fin N_T, star (a m) ⬝ᵥ star v = if m = nT then (Real.sqrt P : ℂ) else 0) ∧
      (∀ nR : Fin N_R, Wᴴ * Matrix.vecMulVec (b nR) (star (b nR)) * W =
        Matrix.diagonal fun k : Fin N_RF ↦ if s k = nR then (1 : ℂ) else 0) := by
  intro v W
  have hv_norm : ∑ n : Fin N_T, Complex.normSq (v n) = P := by
    have hsumA : ∑ n : Fin N_T, Complex.normSq (a nT n) = 1 := by
      apply Complex.ofReal_injective
      push_cast
      have hterm : ∀ n : Fin N_T,
          (Complex.normSq (a nT n) : ℂ) = star (a nT n) * a nT n := fun n ↦ by
        rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
      simp_rw [hterm]
      simpa [dotProduct] using ha nT nT
    simp only [v, Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum,
      Real.mul_self_sqrt hP]
    simp_rw [Complex.star_def, Complex.normSq_conj]
    rw [hsumA, mul_one]
  have hW_orth : Wᴴ * W = 1 := by
    ext k₁ k₂
    have := hb (s k₁) (s k₂)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, W, dotProduct, Matrix.one_apply,
      hs.eq_iff] using this
  have hav : ∀ m : Fin N_T,
      star (a m) ⬝ᵥ star v = if m = nT then (Real.sqrt P : ℂ) else 0 := by
    intro m
    have hstar : star v = fun i ↦ (Real.sqrt P : ℂ) * a nT i := by
      ext i; simp [v, Complex.conj_ofReal]
    rw [hstar]
    simp only [dotProduct, mul_left_comm, ← Finset.mul_sum]
    change (Real.sqrt P : ℂ) * (star (a m) ⬝ᵥ a nT) = _
    rw [ha m nT]
    split_ifs <;> simp
  have hbW : ∀ nR : Fin N_R,
      Wᴴ * Matrix.vecMulVec (b nR) (star (b nR)) * W =
        Matrix.diagonal fun k : Fin N_RF ↦ if s k = nR then (1 : ℂ) else 0 := by
    intro nR
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, W, Matrix.of_apply, Matrix.diagonal_apply]
    have hfactor :
        (∑ x : Fin N_R, (∑ x_1 : Fin N_R, star (b (s k₁) x_1) * (b nR x_1 * star (b nR x))) *
          b (s k₂) x) =
          (star (b (s k₁)) ⬝ᵥ b nR) * (star (b nR) ⬝ᵥ b (s k₂)) := by
      calc
        ∑ x : Fin N_R, (∑ x_1 : Fin N_R, star (b (s k₁) x_1) * (b nR x_1 * star (b nR x))) *
            b (s k₂) x
          = ∑ x : Fin N_R, ((star (b (s k₁)) ⬝ᵥ b nR) * (star (b nR x) * b (s k₂) x)) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              simp only [dotProduct, Pi.star_apply, Finset.sum_mul, mul_assoc]
        _ = (star (b (s k₁)) ⬝ᵥ b nR) * (star (b nR) ⬝ᵥ b (s k₂)) := by
              rw [← Finset.mul_sum]; rfl
    rw [hfactor, hb (s k₁) nR, hb nR (s k₂)]
    by_cases h1 : s k₁ = nR <;> by_cases h2 : nR = s k₂
    · obtain rfl := hs (h1.trans h2)
      simp [h1]
    · have hne : k₁ ≠ k₂ := fun h ↦ h2 (h ▸ h1.symm)
      simp [h1, h2, hne]
    · have hne : k₁ ≠ k₂ := fun h ↦ h1 (h ▸ h2.symm)
      have hne' : s k₁ ≠ s k₂ := fun h ↦ hne (hs h)
      simp [h2, hne, hne']
    · simp [h1, h2]
  exact ⟨hv_norm, hW_orth, hav, hbW⟩

/-- Evaluating `ΔI_{t+1}` at selected orthonormal eigenvectors `v = √P a_{n_T}^*` and
`W = [b_{s(0)}, ..., b_{s(N_RF - 1)}]` reduces the log-determinant to
`∑ k, log₂(1 + P λ^t_{n_T, s(k)} / σ²)`. -/
theorem whiteNoiseMIBits_posteriorEigenKernel_selected {N_T N_R N_RF : ℕ}
    {a : Fin N_T → Fin N_T → ℂ} {b : Fin N_R → Fin N_R → ℂ}
    (ha : ∀ i₁ i₂, star (a i₁) ⬝ᵥ a i₂ = if i₁ = i₂ then 1 else 0)
    (hb : ∀ j₁ j₂, star (b j₁) ⬝ᵥ b j₂ = if j₁ = j₂ then 1 else 0)
    {lam : Fin N_T → Fin N_R → ℝ} (hlam : ∀ i j, 0 ≤ lam i j)
    {σsq P : ℝ} (hσ : 0 < σsq) (hP : 0 ≤ P) (nT : Fin N_T)
    {s : Fin N_RF → Fin N_R} (hs : Function.Injective s) :
    let v : Fin N_T → ℂ := fun i ↦ (Real.sqrt P : ℂ) * star (a nT i)
    let W : Matrix (Fin N_R) (Fin N_RF) ℂ := Matrix.of fun r k ↦ b (s k) r
    whiteNoiseMIBits (posteriorEigenKernel a b lam) σsq (obsMatrix v W) =
      ∑ k : Fin N_RF, Real.logb 2 (1 + P * lam nT (s k) / σsq) := by
  intro v W
  obtain ⟨-, -, hav, hbW⟩ := orthonormal_selected_precoder_combiner ha hb hP nT hs
  have hbW' : ∀ nR : Fin N_R,
      Wᴴ * Matrix.vecMulVec (b nR) (star (b nR)) * W =
        Matrix.diagonal fun k : Fin N_RF ↦ if s k = nR then (1 : ℂ) else 0 := hbW
  rw [whiteNoiseMIBits_posteriorEigenKernel]
  have hsum :
      ∑ nT' : Fin N_T, ∑ nR : Fin N_R,
        ((lam nT' nR * Complex.normSq (star (a nT') ⬝ᵥ star v) : ℝ) : ℂ) •
          (Wᴴ * Matrix.vecMulVec (b nR) (star (b nR)) * W) =
        Matrix.diagonal fun k : Fin N_RF ↦ (P * lam nT (s k) : ℂ) := by
    have hinner : ∀ nT' : Fin N_T,
        (∑ nR : Fin N_R,
          ((lam nT' nR * Complex.normSq (star (a nT') ⬝ᵥ star v) : ℝ) : ℂ) •
            (Wᴴ * Matrix.vecMulVec (b nR) (star (b nR)) * W)) =
          if nT' = nT then Matrix.diagonal fun k : Fin N_RF ↦ (P * lam nT (s k) : ℂ) else 0 := by
      intro nT'
      rw [hav nT']
      split_ifs with hn
      · subst hn
        have hnsq : Complex.normSq ((Real.sqrt P : ℂ)) = P := by
          rw [Complex.normSq_ofReal, Real.mul_self_sqrt hP]
        simp_rw [hbW', hnsq]
        ext k₁ k₂
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
        split_ifs with hk
        · subst hk
          simp only [↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
          push_cast; ring
        · simp
      · simp
    simp_rw [hinner]
    simp
  have hdiag :
      (1 + (σsq : ℂ)⁻¹ • Matrix.diagonal fun k : Fin N_RF ↦ (P * lam nT (s k) : ℂ)) =
        Matrix.diagonal fun k : Fin N_RF ↦ ((1 + P * lam nT (s k) / σsq : ℝ) : ℂ) := by
    ext k₁ k₂
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs with hk
    · subst hk; push_cast; ring
    · simp
  rw [hsum, hdiag, Matrix.det_diagonal, prod_ofReal_re]
  exact Real.logb_prod _ _ fun k _ ↦ by
    have hnonneg : 0 ≤ P * lam nT (s k) / σsq := div_nonneg (mul_nonneg hP (hlam nT (s k))) hσ.le
    linarith

/-- `Finset` form of eigenvector selection objective matching `eigSelObjective`. -/
theorem whiteNoiseMIBits_posteriorEigenKernel_selected_eq_eigSelObjective {N_T N_R N_RF : ℕ}
    {a : Fin N_T → Fin N_T → ℂ} {b : Fin N_R → Fin N_R → ℂ}
    (ha : ∀ i₁ i₂, star (a i₁) ⬝ᵥ a i₂ = if i₁ = i₂ then 1 else 0)
    (hb : ∀ j₁ j₂, star (b j₁) ⬝ᵥ b j₂ = if j₁ = j₂ then 1 else 0)
    {lam : Fin N_T → Fin N_R → ℝ} (hlam : ∀ i j, 0 ≤ lam i j)
    {σsq P : ℝ} (hσ : 0 < σsq) (hP : 0 ≤ P) (nT : Fin N_T) (s : Fin N_RF ↪ Fin N_R) :
    let v : Fin N_T → ℂ := fun i ↦ (Real.sqrt P : ℂ) * star (a nT i)
    let W : Matrix (Fin N_R) (Fin N_RF) ℂ := Matrix.of fun r k ↦ b (s k) r
    whiteNoiseMIBits (posteriorEigenKernel a b lam) σsq (obsMatrix v W) =
      eigSelObjective P σsq lam nT (Finset.univ.map s) := by
  intro v W
  rw [whiteNoiseMIBits_posteriorEigenKernel_selected ha hb hlam hσ hP nT s.injective,
    eigSelObjective_def, Finset.sum_map]

private lemma eigSelRowOrderList_of_antitone {N_R : ℕ} {row : Fin N_R → ℝ} (hrow : Antitone row) :
    eigSelRowOrderList row = List.finRange N_R := by
  have : Std.Total (fun i j : Fin N_R ↦ row j < row i ∨ row i = row j ∧ i.1 ≤ j.1) :=
    ⟨fun i j ↦ by
      rcases lt_trichotomy (row j) (row i) with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · rcases le_total i.1 j.1 with hij | hji
        · exact Or.inl (Or.inr ⟨heq.symm, hij⟩)
        · exact Or.inr (Or.inr ⟨heq, hji⟩)
      · exact Or.inr (Or.inl hgt)⟩
  have : IsTrans (Fin N_R) (fun i j ↦ row j < row i ∨ row i = row j ∧ i.1 ≤ j.1) :=
    ⟨fun a b c hab hbc ↦ by
      rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
      · exact Or.inl (lt_trans h2 h1)
      · exact Or.inl (e2 ▸ h1)
      · exact Or.inl (e1.symm ▸ h2)
      · exact Or.inr ⟨e1.trans e2, le_trans l1 l2⟩⟩
  have : Std.Antisymm (fun i j : Fin N_R ↦ row j < row i ∨ row i = row j ∧ i.1 ≤ j.1) :=
    ⟨fun a b hab hba ↦ by
      rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hba with h2 | ⟨e2, l2⟩
      · exact False.elim (lt_asymm h1 h2)
      · exact False.elim (lt_irrefl _ (e2 ▸ h1))
      · exact False.elim (lt_irrefl _ (e1 ▸ h2))
      · exact Fin.ext (le_antisymm l1 l2)⟩
  have hdec :
      (fun i j : Fin N_R ↦
        @decide (row j < row i ∨ row i = row j ∧ i.1 ≤ j.1) (Classical.propDecidable _)) =
      (fun i j : Fin N_R ↦
        @decide (row j < row i ∨ row i = row j ∧ i.1 ≤ j.1) instDecidableOr) := by
    funext i j; congr 1
  rw [eigSelRowOrderList_def, hdec]
  refine List.mergeSort_eq_self (fun i j ↦ row j < row i ∨ row i = row j ∧ i.1 ≤ j.1) ?_
  rw [List.pairwise_iff_get]
  intro i j hij
  have hlt : (List.finRange N_R)[i] < (List.finRange N_R)[j] := by
    simpa [List.getElem_finRange] using hij
  rcases lt_or_eq_of_le (hrow hlt.le) with hlt' | heq'
  · exact Or.inl hlt'
  · exact Or.inr ⟨heq'.symm, hlt.le⟩

/-- **Consistency at `t = 0`**: when `λ⁰_{i, j} = α_i β_j` with descending nonnegative `α, β`,
the first-step greedy selection (`greedy2DIFPrecoder` and `greedy2DIFCombiner` at `t = 0`)
recovers the single-timeslot optimal solution `(v₁^opt, W₁^opt)`. -/
theorem greedy2DIF_zero_eq_timeslotOne_opt {N_T N_R N_RF : ℕ} [NeZero N_T]
    {α : Fin N_T → ℝ} {β : Fin N_R → ℝ}
    (hα_anti : Antitone α) (hβ_anti : Antitone β)
    (hα_nonneg : ∀ i, 0 ≤ α i) (hβ_nonneg : ∀ j, 0 ≤ β j)
    {P σsq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq) (hRF : N_RF ≤ N_R)
    (a : Fin N_T → Fin N_T → ℂ) (b : Fin N_R → Fin N_R → ℂ) :
    let lam₀ : Fin N_T → Fin N_R → ℝ := fun i j ↦ α i * β j
    eigSelBestTx P σsq lam₀ N_RF = 0 ∧
      eigSelReceiveList lam₀ N_RF 0 = (List.finRange N_R).take N_RF ∧
      greedy2DIFPrecoder P σsq N_RF a lam₀ 0 = (fun i ↦ (Real.sqrt P : ℂ) * star (a 0 i)) ∧
      greedy2DIFCombiner P σsq b lam₀ 0 hRF = Matrix.of fun r k ↦ b (Fin.castLE hRF k) r := by
  intro lam₀
  have hrow_anti : ∀ nT : Fin N_T, Antitone (lam₀ nT) := fun nT i j hij ↦
    mul_le_mul_of_nonneg_left (hβ_anti hij) (hα_nonneg nT)
  have hlist : ∀ nT : Fin N_T,
      eigSelReceiveList lam₀ N_RF nT = (List.finRange N_R).take N_RF := fun nT ↦ by
    rw [eigSelReceiveList_def, eigSelRowOrderList_of_antitone (hrow_anti nT)]
  have hchoice : ∀ nT : Fin N_T,
      eigSelReceiveChoice lam₀ N_RF nT = ((List.finRange N_R).take N_RF).toFinset := fun nT ↦ by
    rw [eigSelReceiveChoice_def, topKIndicesFin_def,
      eigSelRowOrderList_of_antitone (hrow_anti nT)]
  have hobj_le : ∀ nT : Fin N_T,
      eigSelObjective P σsq lam₀ nT (eigSelReceiveChoice lam₀ N_RF nT) ≤
        eigSelObjective P σsq lam₀ 0 (eigSelReceiveChoice lam₀ N_RF 0) := by
    intro nT
    rw [hchoice nT, hchoice 0, eigSelObjective_def, eigSelObjective_def]
    refine Finset.sum_le_sum fun nR _ ↦ ?_
    have hle : lam₀ nT nR ≤ lam₀ 0 nR :=
      mul_le_mul_of_nonneg_right (hα_anti (Fin.zero_le nT)) (hβ_nonneg nR)
    have harg_pos : 0 < 1 + (P * lam₀ nT nR) / σsq := by
      have hn : 0 ≤ (P * lam₀ nT nR) / σsq :=
        div_nonneg (mul_nonneg hP (mul_nonneg (hα_nonneg nT) (hβ_nonneg nR))) hσ.le
      linarith
    have hdiv : (P * lam₀ nT nR) / σsq ≤ (P * lam₀ 0 nR) / σsq :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hP) hσ.le
    exact Real.logb_le_logb_of_le (by norm_num) harg_pos (by linarith)
  have hbest : eigSelBestTx P σsq lam₀ N_RF = 0 := by
    rw [eigSelBestTx_def]
    let f : Fin N_T → Fin N_T → Fin N_T := fun best nT ↦
      if eigSelObjective P σsq lam₀ best (eigSelReceiveChoice lam₀ N_RF best) <
          eigSelObjective P σsq lam₀ nT (eigSelReceiveChoice lam₀ N_RF nT)
      then nT else best
    have hfold : ∀ (k : ℕ) (hk : k ≤ N_T), Fin.foldl k (fun best nT ↦
        f best ⟨nT.1, Nat.lt_of_lt_of_le nT.2 hk⟩) 0 = 0 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Fin.foldl_succ_last]
        have hprev := ih (Nat.le_of_succ_le hk)
        change f (Fin.foldl k (fun best nT ↦
          f best ⟨nT.1, Nat.lt_of_lt_of_le nT.2 (Nat.le_of_succ_le hk)⟩) 0) _ = 0
        rw [hprev]
        simp only [f, not_lt.mpr (hobj_le _), ↓reduceIte]
    simpa [f] using hfold N_T le_rfl
  refine ⟨hbest, hlist 0, ?_, ?_⟩
  · simp [greedy2DIFPrecoder_def, greedy2DIFState_zero, eigSelChoice_def, hbest]
  · rw [greedy2DIFCombiner_def, greedy2DIFState_zero, hbest]
    dsimp only
    rw [hlist 0]
    ext r k
    have hklen : k.1 < ((List.finRange N_R).take N_RF).length := by
      simp [List.length_take, List.length_finRange, Nat.min_eq_left hRF]
    simp only [Matrix.of_apply, hklen, ↓reduceDIte]
    have hkelt : ((List.finRange N_R).take N_RF)[k.1]'hklen = Fin.castLE hRF k := by
      ext
      simp [List.getElem_take, List.getElem_finRange]
    rw [hkelt]

end EigenvectorSelection

end Papers.arxiv_2510_08887
