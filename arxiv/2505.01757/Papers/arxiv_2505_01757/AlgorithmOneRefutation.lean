module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Mohammad
   Pirani, "On the Design of Resilient Distributed Single Time-Scale Estimators: A
   Graph-Theoretic Approach", arXiv:2505.01757 (v1), https://arxiv.org/abs/2505.01757. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01757.EstimatorDesign
public import Papers.arxiv_2505_01757.LemmaTwoRefutation
public import Papers.arxiv_2505_01757.EstimatorLMI

import PaperLib.Analysis.Matrix.SchurLoewner
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Refutation of Algorithm 1 Convergence (`arXiv:2505.01757v1`)

This module formalizes the convergence refutation for **Algorithm 1** (`link-rev3.tex:311-323`)
in Section 3.1 of `arXiv:2505.01757v1` under standard Lean axioms.

## Source correspondence

* Algorithm 1 (`alg_1`, `link-rev3.tex:311-323`), `algorithmOne_convergence_counterexample`: on
  the exact Kalman-observable instance `(W₂, A, C_loc)` of `lemma_two_hypotheses_nonvacuous`,
  there exists a strictly feasible initialization `(K₀ = 0, Q₀ = 20 • 1, R₀ = 20 • 1)`
  satisfying both `EqFourteenFeasible` and `(fromBlocks Q₀ 1 1 R₀).PosDef`, yet:
  1. every `EqFourteenFeasible` triple `(K_loc, Q, R)` satisfies `Q ≠ R⁻¹` and
     `12 < (Q * R).trace` (above `Fintype.card (Fin 2 × Fin 2) = 4`);
  2. every pair of `EqFourteenFeasible` iterates satisfies `9 < (Q₁ * R₂ + R₁ * Q₂).trace`
     (strictly above `2 * 4 = 8`), so cone-complementarity alternating minimization never
     reaches the complementarity minimum or stabilizes `errorTransitionMatrix W₂ A C_loc K_loc`.
-/

public section

namespace Papers.arxiv_2505_01757

open Matrix
open scoped Kronecker

section AlgorithmOneRefutation

private lemma trace_posSemidef_mul_posDef_nonneg {N : Type*} [Fintype N] {S R : Matrix N N ℝ}
    (hS : S.PosSemidef) (hR : R.PosDef) : 0 ≤ (S * R).trace := by
  classical
  obtain ⟨C, hC⟩ := hR.exists_generalLinearGroup_mul_transpose_eq
  have hconj : ((C : Matrix N N ℝ)ᵀ * S * (C : Matrix N N ℝ)).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.conjTranspose_mul_mul_same (C : Matrix N N ℝ)
  have htr : (S * R).trace = ((C : Matrix N N ℝ)ᵀ * S * (C : Matrix N N ℝ)).trace := by
    calc (S * R).trace
        = ((S * (C : Matrix N N ℝ)) * (C : Matrix N N ℝ)ᵀ).trace := by
          rw [← hC, Matrix.mul_assoc]
      _ = ((C : Matrix N N ℝ)ᵀ * S * (C : Matrix N N ℝ)).trace := by
          rw [Matrix.trace_mul_comm (S * (C : Matrix N N ℝ)) _, Matrix.mul_assoc]
  rw [htr]
  exact hconj.trace_nonneg

private lemma star_dotProduct_map_ofReal_mulVec {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (v : ι → ℂ) :
    star v ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ v) =
      (((fun i ↦ (v i).re) ⬝ᵥ (M *ᵥ fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ (M *ᵥ fun i ↦ (v i).im) : ℝ) : ℂ) := by
  let u : ι → ℝ := fun i ↦ (v i).re
  let y : ι → ℝ := fun i ↦ (v i).im
  have him_zero : (∑ i : ι, ∑ j : ι, M i j * (u i * y j - y i * u j)) = 0 := by
    have hsub :
        (∑ i : ι, ∑ j : ι, M i j * (u i * y j - y i * u j)) =
          (∑ i : ι, ∑ j : ι, M i j * (u i * y j)) -
            ∑ i : ι, ∑ j : ι, M i j * (y i * u j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub, sub_eq_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hM.apply i j]
    ring
  apply Complex.ext
  · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum,
      Complex.ofReal_re]
    have hsplit : ∀ i : ι,
        (∑ j : ι, (star (v i) * ((M.map Complex.ofRealHom) i j * v j)).re) =
          u i * (∑ j : ι, M i j * u j) + y i * (∑ j : ι, M i j * y j) := by
      intro i
      calc (∑ j : ι, (star (v i) * ((M.map Complex.ofRealHom) i j * v j)).re)
          = ∑ j : ι, (u i * (M i j * u j) + y i * (M i j * y j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [u, y, Complex.mul_re]
        _ = u i * (∑ j : ι, M i j * u j) + y i * (∑ j : ι, M i j * y j) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib]
    simp only [u, y, Finset.mul_sum]
  · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.im_sum,
      Complex.ofReal_im]
    calc (∑ i : ι, ∑ j : ι, (star (v i) * ((M.map Complex.ofRealHom) i j * v j)).im)
        = ∑ i : ι, ∑ j : ι, M i j * (u i * y j - y i * u j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp [u, y, Complex.mul_im, Complex.mul_re]
          ring
      _ = 0 := him_zero

private lemma re_star_dotProduct_map_ofReal_mulVec_pos {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) {v : ι → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ v)).re := by
  rw [star_dotProduct_map_ofReal_mulVec hM.isHermitian.isSymm, Complex.ofReal_re]
  let u : ι → ℝ := fun i ↦ (v i).re
  let y : ι → ℝ := fun i ↦ (v i).im
  by_cases hu : u = 0
  · have hy : y ≠ 0 := by
      intro hy0
      apply hv
      funext i
      apply Complex.ext
      · exact congr_fun hu i
      · exact congr_fun hy0 i
    have hu_nn : 0 ≤ u ⬝ᵥ (M *ᵥ u) := by
      simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg u
    have hy_pos : 0 < y ⬝ᵥ (M *ᵥ y) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_pos hy
    exact add_pos_of_nonneg_of_pos hu_nn hy_pos
  · have hu_pos : 0 < u ⬝ᵥ (M *ᵥ u) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_pos hu
    have hy_nn : 0 ≤ y ⬝ᵥ (M *ᵥ y) := by
      simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg y
    exact add_pos_of_pos_of_nonneg hu_pos hy_nn

private lemma star_mulVec_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) (x : β → ℂ) (y : α → ℂ) :
    star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Mᴴ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma mulVec_dotProduct_real {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : β → ℝ) (y : α → ℝ) :
    (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma conjTranspose_map_ofReal {m n : Type*} (M : Matrix m n ℝ) :
    (M.map Complex.ofRealHom)ᴴ = Mᵀ.map Complex.ofRealHom := by
  ext i j
  simp [Matrix.conjTranspose_apply, Complex.conj_ofReal]

private lemma exists_eigenvalue_gt_nine_of_eqFourteenFeasible
    (K_loc : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    {Q R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ}
    (hfeas : EqFourteenFeasible !![3 / 4, 1 / 4; 1 / 4, 3 / 4]
      ((10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ![!![1, 0], !![0, 1]] K_loc Q R) :
    ∃ (C : Matrix.GeneralLinearGroup (Fin 2 × Fin 2) ℝ) (i₀ : Fin 2 × Fin 2),
      let H := (C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)ᵀ * Q *
        (C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
      ∃ hH : H.IsHermitian,
        (C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) *
          (C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)ᵀ = R ∧
        (H - 1).PosSemidef ∧
        9 < hH.eigenvalues i₀ := by
  let W₂ : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]
  let A : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let C_loc : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := ![!![1, 0], !![0, 1]]
  let Â := errorTransitionMatrix W₂ A C_loc K_loc
  have hÂ_eig := lemma_two_blockDiag_exists_eig_gt_three K_loc
  dsimp only at hÂ_eig
  obtain ⟨μ, hμ_spec, hμ_norm⟩ := hÂ_eig
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ_spec
  obtain ⟨v, hv_ne, hÂv⟩ := hμ_spec
  rw [eqFourteenFeasible_iff] at hfeas
  rcases hfeas with ⟨hQ, hR, hlmi1, hlmi2⟩
  have hfb1 : fromBlocks Q Âᵀ Â R = fromBlocks Q Âᵀ (Âᵀ)ᴴ R := by simp
  rw [hfb1, Matrix.fromBlocks_posDef_iff_posDef_schurComplement,
    Matrix.schurComplement_eq_sub_transpose, Matrix.transpose_transpose] at hlmi1
  have hschur : (Q - Âᵀ * R⁻¹ * Â).PosDef := hlmi1.2
  let Qℂ := Q.map Complex.ofRealHom
  let Rinvℂ := R⁻¹.map Complex.ofRealHom
  let Âℂ := Â.map Complex.ofRealHom
  have hschur_eq : (Q - Âᵀ * R⁻¹ * Â).map Complex.ofRealHom = Qℂ - Âℂᴴ * Rinvℂ * Âℂ := by
    ext i j
    simp [Qℂ, Rinvℂ, Âℂ, Matrix.conjTranspose_apply, Matrix.mul_apply]
  have hpos_v : 0 < (star v ⬝ᵥ ((Qℂ - Âℂᴴ * Rinvℂ * Âℂ) *ᵥ v)).re := by
    have hre := re_star_dotProduct_map_ofReal_mulVec_pos hschur hv_ne
    rwa [hschur_eq] at hre
  have hquad_Â : star v ⬝ᵥ ((Âℂᴴ * Rinvℂ * Âℂ) *ᵥ v) =
      ((‖μ‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (Rinvℂ *ᵥ v)) := by
    calc star v ⬝ᵥ ((Âℂᴴ * Rinvℂ * Âℂ) *ᵥ v)
        = star v ⬝ᵥ (Âℂᴴ *ᵥ (Rinvℂ *ᵥ (Âℂ *ᵥ v))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = star (Âℂ *ᵥ v) ⬝ᵥ (Rinvℂ *ᵥ (Âℂ *ᵥ v)) := (star_mulVec_dotProduct Âℂ v _).symm
      _ = star (μ • v) ⬝ᵥ (Rinvℂ *ᵥ (μ • v)) := by rw [hÂv]
      _ = ((‖μ‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (Rinvℂ *ᵥ v)) := by
          rw [Matrix.mulVec_smul, star_smul, Complex.star_def, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.mul_conj', Complex.ofReal_pow]
  have hsub_v : star v ⬝ᵥ ((Qℂ - Âℂᴴ * Rinvℂ * Âℂ) *ᵥ v) =
      star v ⬝ᵥ (Qℂ *ᵥ v) - ((‖μ‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (Rinvℂ *ᵥ v)) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hquad_Â]
  rw [hsub_v, Complex.sub_re] at hpos_v
  have hRinv_re : (star v ⬝ᵥ (Rinvℂ *ᵥ v)).re =
      (fun i ↦ (v i).re) ⬝ᵥ (R⁻¹ *ᵥ fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ (R⁻¹ *ᵥ fun i ↦ (v i).im) := by
    dsimp only [Rinvℂ]
    rw [star_dotProduct_map_ofReal_mulVec hR.inv.isHermitian.isSymm, Complex.ofReal_re]
  have hQ_re : (star v ⬝ᵥ (Qℂ *ᵥ v)).re =
      (fun i ↦ (v i).re) ⬝ᵥ (Q *ᵥ fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ (Q *ᵥ fun i ↦ (v i).im) := by
    dsimp only [Qℂ]
    rw [star_dotProduct_map_ofReal_mulVec hQ.isHermitian.isSymm, Complex.ofReal_re]
  have h9r_lt_q : 9 * (star v ⬝ᵥ (Rinvℂ *ᵥ v)).re < (star v ⬝ᵥ (Qℂ *ᵥ v)).re := by
    have hr_pos : 0 < (star v ⬝ᵥ (Rinvℂ *ᵥ v)).re := by
      dsimp only [Rinvℂ]
      exact re_star_dotProduct_map_ofReal_mulVec_pos hR.inv hv_ne
    have hmul_re : (((‖μ‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (Rinvℂ *ᵥ v))).re =
        ‖μ‖ ^ 2 * (star v ⬝ᵥ (Rinvℂ *ᵥ v)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hmul_re] at hpos_v
    have h9 : (9 : ℝ) < ‖μ‖ ^ 2 := by nlinarith
    nlinarith
  obtain ⟨C, hC⟩ := hR.exists_generalLinearGroup_mul_transpose_eq
  let Cm : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    (C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
  let Cinv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    ((C⁻¹ : Matrix.GeneralLinearGroup (Fin 2 × Fin 2) ℝ) :
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
  have hC_mul : Cm * Cinv = 1 := by simp [Cm, Cinv]
  have hC_inv : Cinv * Cm = 1 := by simp [Cm, Cinv]
  let H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := Cmᵀ * Q * Cm
  have hH : H.IsHermitian := by
    simpa [H, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ.posSemidef.conjTranspose_mul_mul_same Cm |>.isHermitian
  have hRinv_eq : R⁻¹ = Cinvᵀ * Cinv := by
    refine Matrix.inv_eq_right_inv ?_
    calc R * (Cinvᵀ * Cinv)
        = Cm * (Cinv * Cm)ᵀ * Cinv := by
          rw [← hC, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc Cmᵀ]
      _ = Cm * Cinv := by rw [hC_inv, Matrix.transpose_one, Matrix.mul_one]
      _ = 1 := hC_mul
  have hH_sub : H - 1 = Cmᵀ * (Q - R⁻¹) * Cm := by
    have h1 : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) = Cmᵀ * R⁻¹ * Cm := by
      calc (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
          = (Cinv * Cm)ᵀ * (Cinv * Cm) := by rw [hC_inv, Matrix.transpose_one, Matrix.one_mul]
        _ = Cmᵀ * R⁻¹ * Cm := by
            rw [Matrix.transpose_mul, hRinv_eq]
            simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [H, Matrix.mul_sub, Matrix.sub_mul]
  have hH_ge_one : (H - 1).PosSemidef := by
    rw [hH_sub]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_sub_inv_of_coneComplementarity_lmi hR hlmi2).conjTranspose_mul_mul_same Cm
  let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (hH.eigenvectorUnitary : Matrix _ _ ℝ)
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_inv : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_diag : Uᵀ * H * U = Matrix.diagonal hH.eigenvalues := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at h
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def, Matrix.mul_assoc] using h
  let Cinvℂ := Cinv.map Complex.ofRealHom
  let w : Fin 2 × Fin 2 → ℂ := Cinvℂ *ᵥ v
  let Uℂ := U.map Complex.ofRealHom
  let z : Fin 2 × Fin 2 → ℂ := Uℂᴴ *ᵥ w
  have hUU : Uℂ * Uℂᴴ = 1 := by
    dsimp only [Uℂ]
    rw [conjTranspose_map_ofReal, ← Matrix.map_mul, hU_mul]
    ext i j; simp [Matrix.one_apply]
  have hRinvℂ : Cinvℂᴴ * Cinvℂ = Rinvℂ := by
    dsimp only [Cinvℂ, Rinvℂ]
    rw [conjTranspose_map_ofReal, ← Matrix.map_mul, ← hRinv_eq]
  have hz_norm : (star z ⬝ᵥ z).re = (star v ⬝ᵥ (Rinvℂ *ᵥ v)).re := by
    have hz_eq : star z ⬝ᵥ z = star v ⬝ᵥ (Rinvℂ *ᵥ v) := by
      calc star z ⬝ᵥ z
          = star (Uℂᴴ *ᵥ w) ⬝ᵥ (Uℂᴴ *ᵥ w) := rfl
        _ = star w ⬝ᵥ (Uℂ *ᵥ (Uℂᴴ *ᵥ w)) := by
            rw [star_mulVec_dotProduct, Matrix.conjTranspose_conjTranspose]
        _ = star w ⬝ᵥ w := by rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
        _ = star (Cinvℂ *ᵥ v) ⬝ᵥ (Cinvℂ *ᵥ v) := rfl
        _ = star v ⬝ᵥ (Cinvℂᴴ *ᵥ (Cinvℂ *ᵥ v)) := star_mulVec_dotProduct _ _ _
        _ = star v ⬝ᵥ (Rinvℂ *ᵥ v) := by rw [Matrix.mulVec_mulVec, hRinvℂ]
    rw [hz_eq]
  have hz_H : (∑ i : Fin 2 × Fin 2, hH.eigenvalues i * ‖z i‖ ^ 2) =
      (star v ⬝ᵥ (Qℂ *ᵥ v)).re := by
    let Hℂ := H.map Complex.ofRealHom
    have hH_eq : star z ⬝ᵥ (Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *ᵥ z) =
        star v ⬝ᵥ (Qℂ *ᵥ v) := by
      have hdiagℂ : Uℂᴴ * Hℂ * Uℂ = Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
        dsimp only [Uℂ, Hℂ]
        rw [conjTranspose_map_ofReal, ← Matrix.map_mul, ← Matrix.map_mul, hU_diag]
        ext i j
        by_cases hij : i = j <;> simp [hij, Complex.ofRealHom_eq_coe]
      have hmat : Cinvᵀ * H * Cinv = Q := by
        calc Cinvᵀ * H * Cinv
            = (Cm * Cinv)ᵀ * Q * (Cm * Cinv) := by
              dsimp only [H]
              rw [Matrix.transpose_mul]
              simp only [Matrix.mul_assoc]
          _ = Q := by rw [hC_mul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      have hH_map : Cinvℂᴴ * Hℂ * Cinvℂ = Qℂ := by
        dsimp only [Cinvℂ, Hℂ, Qℂ]
        rw [conjTranspose_map_ofReal, ← Matrix.map_mul, ← Matrix.map_mul, hmat]
      calc star z ⬝ᵥ (Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *ᵥ z)
          = star z ⬝ᵥ ((Uℂᴴ * Hℂ * Uℂ) *ᵥ z) := by rw [hdiagℂ]
        _ = star z ⬝ᵥ (Uℂᴴ *ᵥ (Hℂ *ᵥ (Uℂ *ᵥ z))) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = star (Uℂ *ᵥ z) ⬝ᵥ (Hℂ *ᵥ (Uℂ *ᵥ z)) := (star_mulVec_dotProduct Uℂ z _).symm
        _ = star w ⬝ᵥ (Hℂ *ᵥ w) := by
            have hUz : Uℂ *ᵥ z = w := by
              dsimp only [z]
              rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
            rw [hUz]
        _ = star v ⬝ᵥ (Cinvℂᴴ *ᵥ (Hℂ *ᵥ (Cinvℂ *ᵥ v))) := by
            dsimp only [w]
            exact star_mulVec_dotProduct Cinvℂ v _
        _ = star v ⬝ᵥ ((Cinvℂᴴ * Hℂ * Cinvℂ) *ᵥ v) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = star v ⬝ᵥ (Qℂ *ᵥ v) := by rw [hH_map]
    have hre : (star z ⬝ᵥ (Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *ᵥ z)).re =
        ∑ i : Fin 2 × Fin 2, hH.eigenvalues i * ‖z i‖ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnorm : (z i).re ^ 2 + (z i).im ^ 2 = ‖z i‖ ^ 2 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      have hterm_re : ((starRingEnd ℂ) (z i) * (↑(hH.eigenvalues i) * z i)).re =
          hH.eigenvalues i * ((z i).re ^ 2 + (z i).im ^ 2) := by
        simp [Complex.mul_re]
        ring
      rw [hterm_re, hnorm]
    rw [← hre, hH_eq]
  have hnorm_sum : (∑ i : Fin 2 × Fin 2, ‖z i‖ ^ 2) = (star z ⬝ᵥ z).re := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnorm : (z i).re ^ 2 + (z i).im ^ 2 = ‖z i‖ ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    have hterm_re : ((starRingEnd ℂ) (z i) * z i).re = (z i).re ^ 2 + (z i).im ^ 2 := by
      simp [Complex.mul_re]
      ring
    rw [hterm_re, hnorm]
  have hsum_pos :
      0 < ∑ i : Fin 2 × Fin 2, (hH.eigenvalues i - 9) * ‖z i‖ ^ 2 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hz_H, hnorm_sum, hz_norm]
    linarith
  have hex : ∃ i₀ : Fin 2 × Fin 2, 9 < hH.eigenvalues i₀ := by
    by_contra hnot
    push Not at hnot
    have hle : ∑ i : Fin 2 × Fin 2, (hH.eigenvalues i - 9) * ‖z i‖ ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hnot i))
        (sq_nonneg _)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  exact ⟨C, i₀, hH, hC, hH_ge_one, hi₀⟩

private lemma posSemidef_sub_rankOne_of_eigenvalue {N : Type*} [Fintype N] [DecidableEq N]
    {H : Matrix N N ℝ} (hH : H.IsHermitian) (hH_ge : (H - 1).PosSemidef) (i₀ : N)
    (hi₀ : 9 < hH.eigenvalues i₀) :
    let e₀ : N → ℝ := (hH.eigenvectorUnitary : Matrix N N ℝ) *ᵥ Pi.single i₀ 1
    (H - 1 - 8 • Matrix.vecMulVec e₀ e₀).PosSemidef := by
  intro e₀
  let U : Matrix N N ℝ := (hH.eigenvectorUnitary : Matrix N N ℝ)
  have hU_inv : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_diag : Uᵀ * H * U = Matrix.diagonal hH.eigenvalues := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at h
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def, Matrix.mul_assoc] using h
  have heig_ge : ∀ i : N, 1 ≤ hH.eigenvalues i := by
    intro i
    let ei : N → ℝ := U *ᵥ Pi.single i 1
    have hge := hH_ge.dotProduct_mulVec_nonneg ei
    simp only [star_trivial] at hge
    have h1 : ei ⬝ᵥ ei = 1 := by
      dsimp only [ei]
      rw [mulVec_dotProduct_real, Matrix.mulVec_mulVec, hU_inv, Matrix.one_mulVec]
      simp
    have hH_ei : H *ᵥ ei = hH.eigenvalues i • ei := by
      have hU_mul : U * Uᵀ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_mul_star_self hH.eigenvectorUnitary
      calc H *ᵥ ei
          = (U * (Uᵀ * H * U)) *ᵥ Pi.single i 1 := by
            dsimp only [ei]
            rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc U (Uᵀ * H) U,
              ← Matrix.mul_assoc U Uᵀ H, hU_mul, Matrix.one_mul]
        _ = U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ Pi.single i 1) := by
            rw [hU_diag, Matrix.mulVec_mulVec]
        _ = U *ᵥ (hH.eigenvalues i • Pi.single i 1) := by
            congr 1
            ext j
            by_cases hj : j = i <;> simp [Matrix.mulVec_diagonal, hj]
        _ = hH.eigenvalues i • ei := by
            rw [Matrix.mulVec_smul]
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hH_ei, dotProduct_smul,
      smul_eq_mul, h1, mul_one, sub_nonneg] at hge
    exact hge
  have hsymm : (H - 1 - 8 • Matrix.vecMulVec e₀ e₀).IsSymm :=
    (hH.isSymm.sub Matrix.isSymm_one).sub ((Matrix.posSemidef_vecMulVec_self_star e₀).smul
      (by norm_num) |>.isHermitian.isSymm)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
  simp only [star_trivial]
  let y : N → ℝ := Uᵀ *ᵥ x
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hx_eq : x = U *ᵥ y := by
    dsimp only [y]; rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
  have hdot_H : x ⬝ᵥ (H *ᵥ x) = ∑ i : N, hH.eigenvalues i * (y i) ^ 2 := by
    calc x ⬝ᵥ (H *ᵥ x)
        = y ⬝ᵥ ((Uᵀ * H * U) *ᵥ y) := by
          conv_lhs => rw [hx_eq]
          rw [mulVec_dotProduct_real, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = y ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ y) := by rw [hU_diag]
      _ = ∑ i : N, hH.eigenvalues i * (y i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hdot_one : x ⬝ᵥ x = ∑ i : N, (y i) ^ 2 := by
    calc x ⬝ᵥ x
        = y ⬝ᵥ ((Uᵀ * U) *ᵥ y) := by
          conv_lhs => rw [hx_eq]
          rw [mulVec_dotProduct_real, Matrix.mulVec_mulVec]
      _ = ∑ i : N, (y i) ^ 2 := by
          rw [hU_inv, Matrix.one_mulVec]
          simp [dotProduct, sq]
  have hdot_e₀ : x ⬝ᵥ (Matrix.vecMulVec e₀ e₀ *ᵥ x) = (y i₀) ^ 2 := by
    have he₀x : e₀ ⬝ᵥ x = y i₀ := by
      dsimp only [e₀, y, U]
      rw [mulVec_dotProduct_real]
      simp [dotProduct, Pi.single_apply]
    rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_comm x e₀, he₀x, sq]
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub, Matrix.one_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat, hdot_H, hdot_one, hdot_e₀]
  have hsplit : (∑ i : N, hH.eigenvalues i * (y i) ^ 2) - ∑ i : N, (y i) ^ 2 =
      ∑ i : N, (hH.eigenvalues i - 1) * (y i) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]
  have hterm_ge : 8 * (y i₀) ^ 2 ≤ (hH.eigenvalues i₀ - 1) * (y i₀) ^ 2 := by
    have := sq_nonneg (y i₀)
    nlinarith
  have hsing : (hH.eigenvalues i₀ - 1) * (y i₀) ^ 2 ≤
      ∑ i : N, (hH.eigenvalues i - 1) * (y i) ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (heig_ge i)) (sq_nonneg _))
      (Finset.mem_univ i₀)
  linarith

/-- **Refutation of Algorithm 1 Convergence (`link-rev3.tex:311-323`)**:
On the Kalman-observable instance `(W₂, A, C_loc)` of `lemma_two_hypotheses_nonvacuous`:
1. Strict initialization `(K₀ = 0, Q₀ = 20 • 1, R₀ = 20 • 1)` satisfies `EqFourteenFeasible`
   together with strict `(fromBlocks Q₀ 1 1 R₀).PosDef`.
2. Every `EqFourteenFeasible` triple `(K_loc, Q, R)` satisfies `Q ≠ R⁻¹` and
   `12 < (Q * R).trace` (far above `Fintype.card (Fin 2 × Fin 2) = 4`).
3. Every pair of `EqFourteenFeasible` iterates satisfies
   `9 < (Q₀ * R₁ + R₀ * Q₁).trace` (`> 2 * 4 = 8`), so Algorithm 1 can never reach the target
   complementarity value `8` or stabilize `errorTransitionMatrix`. -/
theorem algorithmOne_convergence_counterexample :
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]
    let A : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let C_loc : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := ![!![1, 0], !![0, 1]]
    let K₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let Q₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (20 : ℝ) • 1
    let R₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (20 : ℝ) • 1
    (EqFourteenFeasible W₂ A C_loc K₀ Q₀ R₀ ∧ (fromBlocks Q₀ 1 1 R₀).PosDef) ∧
      (∀ (K_loc : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
          (Q R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
        EqFourteenFeasible W₂ A C_loc K_loc Q R →
        Q ≠ R⁻¹ ∧ (12 : ℝ) < (Q * R).trace) ∧
      (∀ (K₁ K₂ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
          (Q₁ R₁ Q₂ R₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
        EqFourteenFeasible W₂ A C_loc K₁ Q₁ R₁ →
        EqFourteenFeasible W₂ A C_loc K₂ Q₂ R₂ →
        (9 : ℝ) < (Q₁ * R₂ + R₁ * Q₂).trace) := by
  intro W₂ A C_loc K₀ Q₀ R₀
  have hinit : EqFourteenFeasible W₂ A C_loc K₀ Q₀ R₀ ∧ (fromBlocks Q₀ 1 1 R₀).PosDef := by
    have hQ₀ : Q₀.PosDef := Matrix.PosDef.one.smul (by norm_num)
    have hR₀ : R₀.PosDef := Matrix.PosDef.one.smul (by norm_num)
    have hR₀inv : R₀⁻¹ = (1 / 20 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num
    have hcone_pd : (fromBlocks Q₀ 1 1 R₀).PosDef := by
      have hfb : fromBlocks Q₀ (1 : Matrix _ _ ℝ) 1 R₀ =
          fromBlocks Q₀ 1 (1 : Matrix _ _ ℝ)ᴴ R₀ := by simp
      rw [hfb, Matrix.fromBlocks_posDef_iff_posDef_schurComplement,
        Matrix.schurComplement_eq_sub_transpose, Matrix.transpose_one, Matrix.one_mul,
        Matrix.mul_one, hR₀inv]
      refine ⟨hR₀, ?_⟩
      have hdiff : Q₀ - (1 / 20 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) =
          (399 / 20 : ℝ) • 1 := by
        dsimp only [Q₀]; rw [← sub_smul]; norm_num
      rw [hdiff]
      exact Matrix.PosDef.one.smul (by norm_num)
    let Â₀ := errorTransitionMatrix W₂ A C_loc K₀
    have hÂ₀_eq : Â₀ = W₂ ⊗ₖ A := by
      dsimp only [Â₀]
      rw [errorTransitionMatrix_def]
      have hK₀ : blockDiag K₀ = 0 := by
        ext i j; simp [blockDiag_apply, K₀]
      simp [hK₀]
    have hlmi₁ : (fromBlocks Q₀ Â₀ᵀ Â₀ R₀).PosDef := by
      have hfb : fromBlocks Q₀ Â₀ᵀ Â₀ R₀ = fromBlocks Q₀ Â₀ᵀ (Â₀ᵀ)ᴴ R₀ := by simp
      rw [hfb, Matrix.fromBlocks_posDef_iff_posDef_schurComplement,
        Matrix.schurComplement_eq_sub_transpose, Matrix.transpose_transpose, hR₀inv]
      refine ⟨hR₀, ?_⟩
      have hsymm : (Q₀ - Â₀ᵀ * ((1 / 20 : ℝ) • 1) * Â₀).IsSymm :=
        hQ₀.isHermitian.isSymm.sub (by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
          exact ((Matrix.posSemidef_conjTranspose_mul_self Â₀).smul
            (by norm_num)).isHermitian.isSymm)
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
      simp only [star_trivial]
      have hsub_quad :
          x ⬝ᵥ ((Q₀ - Â₀ᵀ * ((1 / 20 : ℝ) • 1) * Â₀) *ᵥ x) =
            20 * (x ⬝ᵥ x) - (1 / 20) * ((Â₀ *ᵥ x) ⬝ᵥ (Â₀ *ᵥ x)) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.smul_mulVec (1 / 20 : ℝ) (Â₀ᵀ * Â₀) x, dotProduct_smul,
          smul_eq_mul, ← Matrix.mulVec_mulVec x Â₀ᵀ Â₀, ← mulVec_dotProduct_real Â₀ x (Â₀ *ᵥ x)]
        simp only [Q₀, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hÂ₀_mv : ∀ i j : Fin 2,
          (Â₀ *ᵥ x) (i, j) = 10 * (W₂ i 0 * x (0, j) + W₂ i 1 * x (1, j)) := by
        intro i j
        simp only [hÂ₀_eq, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.kroneckerMap_apply, A, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        fin_cases j <;> simp [Fin.isValue] <;> ring
      have hquad :
          x ⬝ᵥ ((Q₀ - Â₀ᵀ * ((1 / 20 : ℝ) • 1) * Â₀) *ᵥ x) =
            15 * (x (0, 0) ^ 2 + x (0, 1) ^ 2 + x (1, 0) ^ 2 + x (1, 1) ^ 2) +
              (15 / 8) * ((x (0, 0) - x (1, 0)) ^ 2 + (x (0, 1) - x (1, 1)) ^ 2) := by
        rw [hsub_quad]
        simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hÂ₀_mv, W₂,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hquad]
      have hsum_pos : 0 < x (0, 0) ^ 2 + x (0, 1) ^ 2 + x (1, 0) ^ 2 + x (1, 1) ^ 2 := by
        by_contra hle
        have h0 : x = 0 := by
          ext ⟨i, v⟩
          fin_cases i <;> fin_cases v <;> dsimp <;>
            nlinarith [sq_nonneg (x (0, 0)), sq_nonneg (x (0, 1)),
              sq_nonneg (x (1, 0)), sq_nonneg (x (1, 1))]
        exact hx h0
      nlinarith [sq_nonneg (x (0, 0) - x (1, 0)), sq_nonneg (x (0, 1) - x (1, 1))]
    exact ⟨eqFourteenFeasible_iff.mpr ⟨hQ₀, hR₀, hlmi₁, hcone_pd.posSemidef⟩, hcone_pd⟩
  refine ⟨hinit, fun K_loc Q R hfeas ↦ ?_, fun K₁ K₂ Q₁ R₁ Q₂ R₂ hfeas₁ hfeas₂ ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · intro hQR
      have hfeas' := eqFourteenFeasible_iff.mp hfeas
      have hstab : (errorTransitionMatrix W₂ A C_loc K_loc).IsSchurStable :=
        isSchurStable_of_lmi_eq_twelve hfeas'.2.1 hQR hfeas'.2.2.1
      exact lemma_two_blockDiag_not_schurStabilizable ⟨K_loc, hstab⟩
    · obtain ⟨C, i₀, hH, hC, hH_ge_one, hi₀⟩ :=
        exists_eigenvalue_gt_nine_of_eqFourteenFeasible K_loc hfeas
      let H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
        (C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)ᵀ * Q *
          (C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
      have htr : (Q * R).trace = H.trace := by
        dsimp only [H]
        rw [← hC, ← Matrix.mul_assoc,
          Matrix.trace_mul_comm (Q * (C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ))
            (C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)ᵀ,
          Matrix.mul_assoc]
      have heigs_ge : ∀ i : Fin 2 × Fin 2, 1 ≤ hH.eigenvalues i := by
        intro i
        let Um : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
          (hH.eigenvectorUnitary : Matrix _ _ ℝ)
        let ei : Fin 2 × Fin 2 → ℝ := Um *ᵥ Pi.single i 1
        have hU_inv : Umᵀ * Um = 1 := by
          simpa [Um, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial] using
            Unitary.coe_star_mul_self hH.eigenvectorUnitary
        have hU_mul : Um * Umᵀ = 1 := by
          simpa [Um, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial] using
            Unitary.coe_mul_star_self hH.eigenvectorUnitary
        have hU_diag : Umᵀ * H * Um = Matrix.diagonal hH.eigenvalues := by
          have h := hH.conjStarAlgAut_star_eigenvectorUnitary
          rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at h
          simpa [H, Um, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
            Function.comp_def, Matrix.mul_assoc] using h
        have h1 : ei ⬝ᵥ ei = 1 := by
          dsimp only [ei]
          rw [mulVec_dotProduct_real, Matrix.mulVec_mulVec, hU_inv, Matrix.one_mulVec]
          simp
        have hH_ei : H *ᵥ ei = hH.eigenvalues i • ei := by
          calc H *ᵥ ei
              = (Um * (Umᵀ * H * Um)) *ᵥ Pi.single i 1 := by
                dsimp only [ei]
                rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc Um (Umᵀ * H) Um,
                  ← Matrix.mul_assoc Um Umᵀ H, hU_mul, Matrix.one_mul]
            _ = Um *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ Pi.single i 1) := by
                rw [hU_diag, Matrix.mulVec_mulVec]
            _ = Um *ᵥ (hH.eigenvalues i • Pi.single i 1) := by
                congr 1
                ext j
                by_cases hj : j = i <;> simp [Matrix.mulVec_diagonal, hj]
            _ = hH.eigenvalues i • ei := by
                rw [Matrix.mulVec_smul]
        have hge := hH_ge_one.dotProduct_mulVec_nonneg ei
        simp only [star_trivial] at hge
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hH_ei, dotProduct_smul,
          smul_eq_mul, h1, mul_one, sub_nonneg] at hge
        exact hge
      have hH_tr : H.trace = ∑ i : Fin 2 × Fin 2, hH.eigenvalues i := by
        simpa using hH.trace_eq_sum_eigenvalues
      rw [htr, hH_tr, ← Finset.add_sum_erase Finset.univ hH.eigenvalues (Finset.mem_univ i₀)]
      have hrest : (3 : ℝ) ≤ ∑ i ∈ Finset.univ.erase i₀, hH.eigenvalues i := by
        have h3 : (Finset.univ.erase i₀ : Finset (Fin 2 × Fin 2)).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin]
        calc (3 : ℝ)
            = ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) := by simp [h3]
          _ ≤ ∑ i ∈ Finset.univ.erase i₀, hH.eigenvalues i :=
              Finset.sum_le_sum fun i _ ↦ heigs_ge i
      linarith
  · have hfeas₁' := eqFourteenFeasible_iff.mp hfeas₁
    have hfeas₂' := eqFourteenFeasible_iff.mp hfeas₂
    obtain ⟨C₁, i₀, hH₁, hC₁, hH₁_ge, hi₀⟩ :=
      exists_eigenvalue_gt_nine_of_eqFourteenFeasible K₁ hfeas₁
    let H₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      (C₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)ᵀ * Q₁ *
        (C₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    obtain ⟨C₂, hC₂⟩ := hfeas₂'.2.1.exists_generalLinearGroup_mul_transpose_eq
    let C₁m : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      (C₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    let C₁inv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      ((C₁⁻¹ : Matrix.GeneralLinearGroup (Fin 2 × Fin 2) ℝ) :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    let C₂m : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      (C₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    let C₂inv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      ((C₂⁻¹ : Matrix.GeneralLinearGroup (Fin 2 × Fin 2) ℝ) :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    have hC₁_mul : C₁m * C₁inv = 1 := by simp [C₁m, C₁inv]
    have hC₁_inv : C₁inv * C₁m = 1 := by simp [C₁m, C₁inv]
    have hC₂_mul : C₂m * C₂inv = 1 := by simp [C₂m, C₂inv]
    have hC₂_inv : C₂inv * C₂m = 1 := by simp [C₂m, C₂inv]
    let X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := C₁inv * C₂m
    let Xinv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := C₂inv * C₁m
    have hX_mul : X * Xinv = 1 := by
      dsimp only [X, Xinv]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc C₂m, hC₂_mul, Matrix.one_mul, hC₁_inv]
    have hX_inv : Xinv * X = 1 := by
      dsimp only [X, Xinv]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc C₁m, hC₁_mul, Matrix.one_mul, hC₂_inv]
    let T : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := X * Xᵀ
    let Tinv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := Xinvᵀ * Xinv
    have hTTinv : T * Tinv = 1 := by
      dsimp only [T, Tinv]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, ← Matrix.transpose_mul Xinv X, hX_inv,
        Matrix.transpose_one, Matrix.one_mul, hX_mul]
    have hT_pd : T.PosDef := Matrix.PosDef.mul_conjTranspose_self X fun u v huv ↦ by
      have h := congrArg (· ᵥ* Xinv) huv
      rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hX_mul, Matrix.vecMul_one,
        Matrix.vecMul_one] at h
    let hT := hT_pd.isHermitian
    let V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (hT.eigenvectorUnitary : Matrix _ _ ℝ)
    have hV_mul : V * Vᵀ = 1 := by
      simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hT.eigenvectorUnitary
    have hV_inv : Vᵀ * V = 1 := by
      simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hT.eigenvectorUnitary
    have hT_eq : T = V * Matrix.diagonal hT.eigenvalues * Vᵀ := by
      have h := hT.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Function.comp_def, Matrix.mul_assoc] using h
    have hV_diag : Vᵀ * T * V = Matrix.diagonal hT.eigenvalues := by
      have h := hT.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at h
      simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Function.comp_def, Matrix.mul_assoc] using h
    have ht_pos : ∀ j : Fin 2 × Fin 2, 0 < hT.eigenvalues j := by
      intro j
      let fj : Fin 2 × Fin 2 → ℝ := V *ᵥ Pi.single j 1
      have hfj_ne : fj ≠ 0 := by
        intro h0
        have h1 := congrArg (Vᵀ *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, hV_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        simpa using congr_fun h1 j
      have hq := hT_pd.dotProduct_mulVec_pos hfj_ne
      have hT_fj : T *ᵥ fj = hT.eigenvalues j • fj := by
        calc T *ᵥ fj
            = (V * (Vᵀ * T * V)) *ᵥ Pi.single j 1 := by
              dsimp only [fj]
              rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc V (Vᵀ * T) V,
                ← Matrix.mul_assoc V Vᵀ T, hV_mul, Matrix.one_mul]
          _ = V *ᵥ (Matrix.diagonal hT.eigenvalues *ᵥ Pi.single j 1) := by
              rw [hV_diag, Matrix.mulVec_mulVec]
          _ = V *ᵥ (hT.eigenvalues j • Pi.single j 1) := by
              congr 1
              ext a
              by_cases ha : a = j <;> simp [Matrix.mulVec_diagonal, ha]
          _ = hT.eigenvalues j • fj := by
              rw [Matrix.mulVec_smul]
      have hfj_norm : fj ⬝ᵥ fj = 1 := by
        dsimp only [fj]
        rw [mulVec_dotProduct_real, Matrix.mulVec_mulVec, hV_inv, Matrix.one_mulVec]
        simp
      simp only [star_trivial] at hq
      rwa [hT_fj, dotProduct_smul, smul_eq_mul, hfj_norm, mul_one] at hq
    have hTinv_diag : Vᵀ * Tinv * V = Matrix.diagonal (fun j ↦ (hT.eigenvalues j)⁻¹) := by
      have hmul : (Vᵀ * T * V) * (Vᵀ * Tinv * V) = 1 := by
        calc (Vᵀ * T * V) * (Vᵀ * Tinv * V)
            = Vᵀ * T * (V * Vᵀ) * Tinv * V := by simp only [Matrix.mul_assoc]
          _ = Vᵀ * (T * Tinv) * V := by rw [hV_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hTTinv, Matrix.mul_one, hV_inv]
      rw [hV_diag] at hmul
      have hdiag_inv : Matrix.diagonal hT.eigenvalues *
          Matrix.diagonal (fun j ↦ (hT.eigenvalues j)⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [(ht_pos i).ne']
        · simp [hij]
      have hleft : Matrix.diagonal (fun j ↦ (hT.eigenvalues j)⁻¹) *
          Matrix.diagonal hT.eigenvalues = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        simpa [Matrix.diagonal_mul_diagonal, mul_comm] using hdiag_inv
      calc Vᵀ * Tinv * V
          = (Matrix.diagonal (fun j ↦ (hT.eigenvalues j)⁻¹) *
              Matrix.diagonal hT.eigenvalues) * (Vᵀ * Tinv * V) := by
            rw [hleft, Matrix.one_mul]
        _ = Matrix.diagonal (fun j ↦ (hT.eigenvalues j)⁻¹) * (1 : Matrix _ _ ℝ) := by
            rw [Matrix.mul_assoc, hmul]
        _ = Matrix.diagonal (fun j ↦ (hT.eigenvalues j)⁻¹) := Matrix.mul_one _
    have hQ₁_eq : Q₁ = C₁invᵀ * H₁ * C₁inv := Eq.symm <| by
      calc C₁invᵀ * H₁ * C₁inv
          = (C₁m * C₁inv)ᵀ * Q₁ * (C₁m * C₁inv) := by
            dsimp only [H₁, C₁m]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Q₁ := by rw [hC₁_mul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hQ₁R₂ : (Q₁ * R₂).trace = (H₁ * T).trace := by
      rw [hQ₁_eq, ← hC₂]; change (C₁invᵀ * H₁ * C₁inv * (C₂m * C₂mᵀ)).trace = (H₁ * T).trace
      dsimp only [T, X]
      rw [Matrix.transpose_mul, Matrix.mul_assoc C₁invᵀ H₁ C₁inv,
        Matrix.mul_assoc C₁invᵀ (H₁ * C₁inv), Matrix.trace_mul_comm C₁invᵀ]
      simp only [Matrix.mul_assoc]
    have hR₂inv_eq : R₂⁻¹ = C₂invᵀ * C₂inv := by
      refine Matrix.inv_eq_right_inv ?_
      calc R₂ * (C₂invᵀ * C₂inv)
          = C₂m * (C₂inv * C₂m)ᵀ * C₂inv := by
            rw [← hC₂, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
              Matrix.mul_assoc C₂mᵀ]
        _ = C₂m * C₂inv := by rw [hC₂_inv, Matrix.transpose_one, Matrix.mul_one]
        _ = 1 := hC₂_mul
    have hR₂invR₁ : (R₂⁻¹ * R₁).trace = Tinv.trace := by
      rw [hR₂inv_eq, ← hC₁]; change (C₂invᵀ * C₂inv * (C₁m * C₁mᵀ)).trace = Tinv.trace
      dsimp only [Tinv, Xinv]
      rw [Matrix.transpose_mul, Matrix.trace_mul_comm (C₂invᵀ * C₂inv),
        Matrix.mul_assoc C₁m, Matrix.trace_mul_comm C₁m]; simp only [Matrix.mul_assoc]
    have hdecomp :
        (Q₁ * R₂ + R₁ * Q₂).trace =
          ((H₁ - 1) * T).trace + ((Q₂ - R₂⁻¹) * R₁).trace + T.trace + Tinv.trace := by
      have h1 : (Q₁ * R₂).trace = ((H₁ - 1) * T).trace + T.trace := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hQ₁R₂]
        ring
      have h2 : (R₁ * Q₂).trace = ((Q₂ - R₂⁻¹) * R₁).trace + Tinv.trace := by
        rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_comm Q₂ R₁, hR₂invR₁]
        ring
      rw [Matrix.trace_add, h1, h2]
      ring
    have hq₂_nonneg : 0 ≤ ((Q₂ - R₂⁻¹) * R₁).trace :=
      trace_posSemidef_mul_posDef_nonneg
        (posSemidef_sub_inv_of_coneComplementarity_lmi hfeas₂'.2.1 hfeas₂'.2.2.2) hfeas₁'.2.1
    have hT_tr : T.trace = ∑ j : Fin 2 × Fin 2, hT.eigenvalues j := by
      simpa using hT.trace_eq_sum_eigenvalues
    have hTinv_tr : Tinv.trace = ∑ j : Fin 2 × Fin 2, (hT.eigenvalues j)⁻¹ := by
      calc Tinv.trace
          = (Tinv * (V * Vᵀ)).trace := by rw [hV_mul, Matrix.mul_one]
        _ = (Vᵀ * Tinv * V).trace := by
            rw [Matrix.trace_mul_comm Tinv (V * Vᵀ), Matrix.mul_assoc V,
              Matrix.trace_mul_comm V, Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun j ↦ (hT.eigenvalues j)⁻¹)).trace := by rw [hTinv_diag]
        _ = ∑ j : Fin 2 × Fin 2, (hT.eigenvalues j)⁻¹ := by simp [Matrix.trace]
    let U₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      (hH₁.eigenvectorUnitary : Matrix _ _ ℝ)
    have hU₁_inv : U₁ᵀ * U₁ = 1 := by
      simpa [U₁, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hH₁.eigenvectorUnitary
    let e₀ : Fin 2 × Fin 2 → ℝ := U₁ *ᵥ Pi.single i₀ 1
    have he₀_norm : e₀ ⬝ᵥ e₀ = 1 := by
      dsimp only [e₀]
      rw [mulVec_dotProduct_real, Matrix.mulVec_mulVec, hU₁_inv, Matrix.one_mulVec]
      simp
    have hpsd_rank1 : (H₁ - 1 - 8 • Matrix.vecMulVec e₀ e₀).PosSemidef :=
      posSemidef_sub_rankOne_of_eigenvalue hH₁ hH₁_ge i₀ hi₀
    have hrank1_le : 8 * (Matrix.vecMulVec e₀ e₀ * T).trace ≤ ((H₁ - 1) * T).trace := by
      have hnn := trace_posSemidef_mul_posDef_nonneg hpsd_rank1 hT_pd
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, nsmul_eq_mul,
        Nat.cast_ofNat, sub_nonneg] at hnn
      exact hnn
    have hvec_tr : (Matrix.vecMulVec e₀ e₀ * T).trace = e₀ ⬝ᵥ (T *ᵥ e₀) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
        Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hT.isSymm.apply b a]
      ring
    let y : Fin 2 × Fin 2 → ℝ := Vᵀ *ᵥ e₀
    let s : Fin 2 × Fin 2 → ℝ := fun j ↦ y j ^ 2
    have he₀_T_eq : e₀ ⬝ᵥ (T *ᵥ e₀) = ∑ j : Fin 2 × Fin 2, hT.eigenvalues j * s j := by
      calc e₀ ⬝ᵥ (T *ᵥ e₀)
          = e₀ ⬝ᵥ ((V * Matrix.diagonal hT.eigenvalues * Vᵀ) *ᵥ e₀) := by rw [← hT_eq]
        _ = y ⬝ᵥ (Matrix.diagonal hT.eigenvalues *ᵥ y) := by
            dsimp only [y]
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm e₀,
              mulVec_dotProduct_real V, dotProduct_comm]
        _ = ∑ j : Fin 2 × Fin 2, hT.eigenvalues j * s j := by
            simp only [dotProduct, Matrix.mulVec_diagonal, s]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
    have hs_sum : ∑ j : Fin 2 × Fin 2, s j = 1 := by
      calc ∑ j : Fin 2 × Fin 2, s j
          = y ⬝ᵥ y := by simp [dotProduct, s, sq]
        _ = e₀ ⬝ᵥ ((V * Vᵀ) *ᵥ e₀) := by
            dsimp only [y]
            rw [mulVec_dotProduct_real Vᵀ e₀, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
        _ = 1 := by rw [hV_mul, Matrix.one_mulVec, he₀_norm]
    have hs_nonneg : ∀ j : Fin 2 × Fin 2, 0 ≤ s j := fun j ↦ sq_nonneg (y j)
    have hs_le_one : ∀ j : Fin 2 × Fin 2, s j ≤ 1 := fun j ↦
      (Finset.single_le_sum (fun k _ ↦ hs_nonneg k) (Finset.mem_univ j)).trans_eq hs_sum
    have hterm : ∀ j : Fin 2 × Fin 2,
        2 * (1 + 2 * s j) ≤ (1 + 8 * s j) * hT.eigenvalues j + (hT.eigenvalues j)⁻¹ := by
      intro j
      have ht : 0 < hT.eigenvalues j := ht_pos j
      have hs0 : 0 ≤ s j := hs_nonneg j
      have hs1 : 0 ≤ 1 - s j := sub_nonneg.mpr (hs_le_one j)
      have hsq : 0 ≤ ((1 + 2 * s j) * hT.eigenvalues j - 1) ^ 2 +
          4 * s j * (1 - s j) * (hT.eigenvalues j) ^ 2 := by positivity
      have hid :
          ((1 + 8 * s j) * hT.eigenvalues j + (hT.eigenvalues j)⁻¹ - 2 * (1 + 2 * s j)) *
            hT.eigenvalues j =
            ((1 + 2 * s j) * hT.eigenvalues j - 1) ^ 2 +
              4 * s j * (1 - s j) * (hT.eigenvalues j) ^ 2 := by
        field_simp [ht.ne']
        ring
      have hnonneg_mul :
          0 ≤ ((1 + 8 * s j) * hT.eigenvalues j + (hT.eigenvalues j)⁻¹ - 2 * (1 + 2 * s j)) *
            hT.eigenvalues j :=
        hid ▸ hsq
      have hdiv :
          0 ≤ ((1 + 8 * s j) * hT.eigenvalues j + (hT.eigenvalues j)⁻¹ - 2 * (1 + 2 * s j)) *
            hT.eigenvalues j / hT.eigenvalues j :=
        div_nonneg hnonneg_mul ht.le
      rw [mul_div_cancel_right₀ _ ht.ne'] at hdiv
      linarith
    have hsum_terms :
        (12 : ℝ) ≤ ∑ j : Fin 2 × Fin 2,
          ((1 + 8 * s j) * hT.eigenvalues j + (hT.eigenvalues j)⁻¹) := by
      have h12 :
          ∑ j : Fin 2 × Fin 2, 2 * (1 + 2 * s j) = (12 : ℝ) := by
        have h4 : (Finset.univ : Finset (Fin 2 × Fin 2)).card = 4 := by decide
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, h4, nsmul_eq_mul,
          ← Finset.mul_sum, hs_sum]
        norm_num
      exact h12 ▸ Finset.sum_le_sum fun j _ ↦ hterm j
    have hsum_eq :
        ∑ j : Fin 2 × Fin 2, ((1 + 8 * s j) * hT.eigenvalues j + (hT.eigenvalues j)⁻¹) =
          8 * (∑ j : Fin 2 × Fin 2, hT.eigenvalues j * s j) +
            (∑ j : Fin 2 × Fin 2, hT.eigenvalues j) +
            ∑ j : Fin 2 × Fin 2, (hT.eigenvalues j)⁻¹ := by
      simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
      have h8 :
          ∑ j : Fin 2 × Fin 2, 8 * s j * hT.eigenvalues j =
            8 * ∑ j : Fin 2 × Fin 2, hT.eigenvalues j * s j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h8]
      ring
    rw [hvec_tr, he₀_T_eq] at hrank1_le
    linarith

end AlgorithmOneRefutation

end Papers.arxiv_2505_01757
