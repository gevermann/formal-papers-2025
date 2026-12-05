module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "Old and New on
   Strongly Subadditive/Superadditive Functions", arXiv:2501.13695,
   https://arxiv.org/abs/2501.13695. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Gaussian Determinant Integral for Positive Semidefinite Matrices (Section 4)

Formalization of the Gaussian integral identity in Section 4 (p. 12) of Constantin P. Niculescu,
*Old and New on Strongly Subadditive/Superadditive Functions* (`arXiv:2501.13695`), under standard
Lean axioms:

- `gaussian_posSemidef_integral`: for any `n × n` real positive semidefinite matrix `A`,
  `∫ x : Fin n → ℝ, Real.exp (-(dotProduct x (A.mulVec x) + ∑ i, x i ^ 2))` equals
  `Real.pi ^ ((n : ℝ) / 2) / Real.sqrt (1 + A).det`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2501_13695

private lemma dotProduct_mulVec_mulVec {n : ℕ} (B M : Matrix (Fin n) (Fin n) ℝ)
    (hM : Mᵀ = M) (y : Fin n → ℝ) :
    dotProduct (B *ᵥ y) (M *ᵥ (B *ᵥ y)) = dotProduct y ((Bᵀ * M * B) *ᵥ y) := by
  calc dotProduct (B *ᵥ y) (M *ᵥ (B *ᵥ y))
      = dotProduct (B *ᵥ y) ((M * B) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct ((B *ᵥ y) ᵥ* (M * B)) y := Matrix.dotProduct_mulVec (B *ᵥ y) (M * B) y
    _ = dotProduct ((M * B)ᵀ *ᵥ (B *ᵥ y)) y := by rw [Matrix.mulVec_transpose]
    _ = dotProduct (((M * B)ᵀ * B) *ᵥ y) y := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct y ((Bᵀ * M * B) *ᵥ y) := by
        rw [Matrix.transpose_mul, hM, dotProduct_comm]

/-- **Gaussian determinant integral** (Section 4, p. 12): for any `n × n` real positive
semidefinite matrix `A`,
`∫ x : Fin n → ℝ, Real.exp (-(dotProduct x (A.mulVec x) + ∑ i, x i ^ 2))` equals
`Real.pi ^ ((n : ℝ) / 2) / Real.sqrt (1 + A).det`. -/
theorem gaussian_posSemidef_integral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    ∫ x : Fin n → ℝ, Real.exp (-(dotProduct x (A.mulVec x) + ∑ i, x i ^ 2)) =
      Real.pi ^ ((n : ℝ) / 2) / Real.sqrt (1 + A).det := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
  let ev : Fin n → ℝ := hA.isHermitian.eigenvalues
  have hstar_U : (star hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU_ortho1 : Uᵀ * U = 1 := by
    simpa [hstar_U] using Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hU_ortho2 : U * Uᵀ = 1 := by
    simpa [Unitary.coe_star, hstar_U] using
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hdiag : Uᵀ * A * U = Matrix.diagonal ev := by
    have h1 := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, hstar_U] at h1; exact h1
  have hdet_eq : (1 + A).det = ∏ i : Fin n, (1 + ev i) := by
    have hconj : Uᵀ * (1 + A) * U = Matrix.diagonal (fun i : Fin n ↦ 1 + ev i) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_ortho1, hdiag]
      ext i j; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs <;> ring
    have hdet1 : (Uᵀ * (1 + A) * U).det = (1 + A).det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_ortho1,
        Matrix.det_one, one_mul]
    rw [← hdet1, hconj, Matrix.det_diagonal]
  let T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun y ↦ WithLp.toLp 2 (U *ᵥ WithLp.ofLp y)
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul]
      invFun := fun y ↦ WithLp.toLp 2 (Uᵀ *ᵥ WithLp.ofLp y)
      left_inv := fun y ↦ by ext i; simp [Matrix.mulVec_mulVec, hU_ortho1]
      right_inv := fun y ↦ by ext i; simp [Matrix.mulVec_mulVec, hU_ortho2]
      norm_map' := fun y ↦ by
        have hsq : ‖WithLp.toLp 2 (U *ᵥ WithLp.ofLp y)‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs]
          have hdot1 : ∑ i : Fin n, (U *ᵥ WithLp.ofLp y) i ^ 2 =
              dotProduct (U *ᵥ WithLp.ofLp y) (1 *ᵥ (U *ᵥ WithLp.ofLp y)) := by
            simp [dotProduct, sq]
          have hdot2 : ∑ i : Fin n, y.ofLp i ^ 2 =
              dotProduct (WithLp.ofLp y) (WithLp.ofLp y) := by simp [dotProduct, sq]
          rw [hdot1, hdot2, dotProduct_mulVec_mulVec U 1 Matrix.transpose_one,
            Matrix.mul_one, hU_ortho1, Matrix.one_mulVec]
        change ‖WithLp.toLp 2 (U *ᵥ WithLp.ofLp y)‖ = ‖y‖
        nlinarith [norm_nonneg (WithLp.toLp 2 (U *ᵥ WithLp.ofLp y)), norm_nonneg y] }
  have hmp : MeasureTheory.MeasurePreserving (fun y : Fin n → ℝ ↦ U *ᵥ y)
      MeasureTheory.volume MeasureTheory.volume :=
    (PiLp.volume_preserving_ofLp (ι := Fin n)).comp
      (T.measurePreserving.comp (PiLp.volume_preserving_toLp (ι := Fin n)))
  let hhomeo : Homeomorph (Fin n → ℝ) (Fin n → ℝ) :=
    { toFun := fun y ↦ U *ᵥ y
      invFun := fun y ↦ Uᵀ *ᵥ y
      left_inv := fun y ↦ by simp [Matrix.mulVec_mulVec, hU_ortho1]
      right_inv := fun y ↦ by simp [Matrix.mulVec_mulVec, hU_ortho2]
      continuous_toFun := (Matrix.mulVecLin U).continuous_of_finiteDimensional
      continuous_invFun := (Matrix.mulVecLin Uᵀ).continuous_of_finiteDimensional }
  have hint_change :
      (∫ x : Fin n → ℝ, Real.exp (-(dotProduct x (A.mulVec x) + ∑ i, x i ^ 2))) =
      ∫ y : Fin n → ℝ,
        Real.exp (-(dotProduct (U *ᵥ y) (A.mulVec (U *ᵥ y)) + ∑ i, (U *ᵥ y) i ^ 2)) :=
    (hmp.integral_comp hhomeo.toMeasurableEquiv.measurableEmbedding _).symm
  have hquad_y : ∀ y : Fin n → ℝ,
      dotProduct (U *ᵥ y) (A.mulVec (U *ᵥ y)) + ∑ i, (U *ᵥ y) i ^ 2 =
        ∑ i : Fin n, (1 + ev i) * y i ^ 2 := by
    intro y
    have hA_symm : Aᵀ = A := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    have h1 : dotProduct (U *ᵥ y) (A.mulVec (U *ᵥ y)) = ∑ i : Fin n, ev i * y i ^ 2 := by
      rw [dotProduct_mulVec_mulVec U A hA_symm, hdiag]
      simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
    have h2 : ∑ i : Fin n, (U *ᵥ y) i ^ 2 = ∑ i : Fin n, y i ^ 2 := by
      have hd1 : ∑ i : Fin n, (U *ᵥ y) i ^ 2 = dotProduct (U *ᵥ y) (1 *ᵥ (U *ᵥ y)) := by
        simp [dotProduct, sq]
      have hd2 : ∑ i : Fin n, y i ^ 2 = dotProduct y y := by simp [dotProduct, sq]
      rw [hd1, hd2, dotProduct_mulVec_mulVec U 1 Matrix.transpose_one,
        Matrix.mul_one, hU_ortho1, Matrix.one_mulVec]
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hprod_fn :
      (fun y : Fin n → ℝ ↦
        Real.exp (-(dotProduct (U *ᵥ y) (A.mulVec (U *ᵥ y)) + ∑ i, (U *ᵥ y) i ^ 2))) =
      fun y : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-(1 + ev i) * y i ^ 2) := by
    ext y
    rw [hquad_y y, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
  rw [hint_change, hprod_fn]
  erw [MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin n ↦ (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (fun (i : Fin n) (t : ℝ) ↦ Real.exp (-(1 + ev i) * t ^ 2))]
  simp_rw [integral_gaussian]
  have hsqrt_prod : ∏ i : Fin n, Real.sqrt (Real.pi / (1 + ev i)) =
      Real.sqrt (∏ i : Fin n, (Real.pi / (1 + ev i))) :=
    (Real.sqrt_prod Finset.univ fun i _ ↦
      div_nonneg Real.pi_pos.le (by linarith [hA.eigenvalues_nonneg i])).symm
  rw [hsqrt_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← hdet_eq, Real.sqrt_div (pow_nonneg Real.pi_pos.le n), Real.sqrt_eq_rpow,
    ← Real.rpow_natCast Real.pi n, ← Real.rpow_mul Real.pi_pos.le]
  ring_nf

end Papers.arxiv_2501_13695
