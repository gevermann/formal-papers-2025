module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Xiangyu Chang, Xi Chen, "A
   Unified Zeroth-Order Optimization Framework via Oblivious Randomized Sketching",
   arXiv:2510.10945, https://arxiv.org/abs/2510.10945. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10945.ConvexQuadratic

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

/-!
# Hessian-Aware Zeroth-Order Optimization with Randomized Sketching

Formalizes Section 4 of Haishan Ye, Xiangyu Chang, and Xi Chen, *A Unified Zeroth-Order
Optimization Framework via Oblivious Randomized Sketching* (`arXiv:2510.10945`), under standard
Lean axioms:

* **Preconditioned matrix helpers**:
  `precondMat`, `invSqrt_symm`, `posDef_precondMat`, `trace_precondMat_eq`.
* **Lemma `lem:tg_prop`** (`Sec4_Hessian_Aware.tex:48-56`, `appendix.tex:125-149`):
  `hessianZoNoiseVec`, `hessianZoGradEst_eq_of_isConvexQuadratic`.
* **One-step descent and Theorem `thm:main1`** (`Sec4_Hessian_Aware.tex:65-80`,
  `appendix.tex:382-439`):
  `hessianZo_one_step_bound`, `thm_main1_step_of_events`, `thm_main1`, `thm_main1_two_delta`.
* **Corollary `cor:main1`** (`Sec4_Hessian_Aware.tex:82-92`, `appendix.tex:443-463`):
  `cor_main1_telescope`, `cor_main1_iter_bound`, `cor_main1_high_prob`,
  `cor_main1_complexity_bounds`.
-/

public section

namespace Papers.arxiv_2510_10945

noncomputable section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
open MeasureTheory Set

/-! ### 1. Preconditioned Matrix Helpers -/

/-- Preconditioned Hessian matrix `H^{-1/2} A H^{-1/2}` appearing in Section 4. -/
def precondMat {d : ℕ} (H A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (CFC.sqrt H)⁻¹ * A * (CFC.sqrt H)⁻¹

/-- Definitional unfolding of `precondMat`. -/
lemma precondMat_def {d : ℕ} (H A : Matrix (Fin d) (Fin d) ℝ) :
    precondMat H A = (CFC.sqrt H)⁻¹ * A * (CFC.sqrt H)⁻¹ := by rfl

/-- The inverse square root `(CFC.sqrt H)⁻¹` is symmetric for any real square matrix `H`. -/
theorem invSqrt_symm {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt H)⁻¹ᵀ = (CFC.sqrt H)⁻¹ := by
  have hsqrt_psd : (CFC.sqrt H).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hsym : (CFC.sqrt H)ᵀ = CFC.sqrt H := hsqrt_psd.isHermitian
  rw [Matrix.transpose_nonsing_inv, hsym]

/-- For a positive definite matrix `H`, `CFC.sqrt H` has invertible determinant. -/
private lemma isUnit_det_sqrt_of_posDef {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) : IsUnit (CFC.sqrt H).det := by
  have hsqrt_psd : (CFC.sqrt H).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hsym : (CFC.sqrt H)ᵀ = CFC.sqrt H := hsqrt_psd.isHermitian
  have hmul : CFC.sqrt H * CFC.sqrt H = H := by
    have h := hH.posSemidef.sqrt_mul_transpose_sqrt
    rwa [hsym] at h
  have hdet : (CFC.sqrt H).det * (CFC.sqrt H).det = H.det := by
    rw [← Matrix.det_mul, hmul]
  have hne : (CFC.sqrt H).det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet
    exact hH.det_pos.ne' hdet.symm
  exact isUnit_iff_ne_zero.mpr hne

/-- For positive definite `H`, `(CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹ = H⁻¹`. -/
private lemma invSqrt_mul_invSqrt {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) : (CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹ = H⁻¹ := by
  have hsqrt_psd : (CFC.sqrt H).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hsym : (CFC.sqrt H)ᵀ = CFC.sqrt H := hsqrt_psd.isHermitian
  have hmul : CFC.sqrt H * CFC.sqrt H = H := by
    have h := hH.posSemidef.sqrt_mul_transpose_sqrt
    rwa [hsym] at h
  have hu : IsUnit (CFC.sqrt H).det := isUnit_det_sqrt_of_posDef hH
  have hH_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hleft : ((CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹) * H = 1 := by
    calc ((CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹) * H
        = ((CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹) * (CFC.sqrt H * CFC.sqrt H) := by rw [hmul]
      _ = (CFC.sqrt H)⁻¹ * ((CFC.sqrt H)⁻¹ * CFC.sqrt H) * CFC.sqrt H := by
            simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt H)⁻¹ * 1 * CFC.sqrt H := by rw [Matrix.nonsing_inv_mul _ hu]
      _ = (CFC.sqrt H)⁻¹ * CFC.sqrt H := by rw [Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul _ hu
  calc (CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹
      = ((CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹) * (H * H⁻¹) := by
          rw [Matrix.mul_nonsing_inv H hH_unit, Matrix.mul_one]
    _ = (((CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹) * H) * H⁻¹ := by simp only [Matrix.mul_assoc]
    _ = H⁻¹ := by rw [hleft, Matrix.one_mul]

/-- The preconditioned matrix `precondMat H A = H^{-1/2} A H^{-1/2}` is positive definite
whenever both `H` and `A` are positive definite. -/
theorem posDef_precondMat {d : ℕ} {H A : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (hA : A.PosDef) : (precondMat H A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hsym : (CFC.sqrt H)⁻¹ᵀ = (CFC.sqrt H)⁻¹ := invSqrt_symm H
  have hAsym : Aᵀ = A := hA.isHermitian
  have hu : IsUnit (CFC.sqrt H).det := isUnit_det_sqrt_of_posDef hH
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, precondMat_def,
      Matrix.transpose_mul, Matrix.transpose_mul, hsym, hAsym, Matrix.mul_assoc]
  · intro x hx
    set y : Fin d → ℝ := (CFC.sqrt H)⁻¹ *ᵥ x
    have hy : y ≠ 0 := by
      intro hy0
      apply hx
      calc x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (CFC.sqrt H * (CFC.sqrt H)⁻¹) *ᵥ x := by rw [Matrix.mul_nonsing_inv _ hu]
        _ = CFC.sqrt H *ᵥ y := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hy0, Matrix.mulVec_zero]
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hy
    have heq : star x ⬝ᵥ (precondMat H A *ᵥ x) = star y ⬝ᵥ (A *ᵥ y) := by
      calc star x ⬝ᵥ (precondMat H A *ᵥ x)
          = x ⬝ᵥ ((CFC.sqrt H)⁻¹ *ᵥ (A *ᵥ ((CFC.sqrt H)⁻¹ *ᵥ x))) := by
              simp only [star_trivial, precondMat_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (x ᵥ* (CFC.sqrt H)⁻¹) ⬝ᵥ (A *ᵥ y) := by rw [Matrix.dotProduct_mulVec]
        _ = ((CFC.sqrt H)⁻¹ᵀ *ᵥ x) ⬝ᵥ (A *ᵥ y) := by rw [← Matrix.mulVec_transpose]
        _ = star y ⬝ᵥ (A *ᵥ y) := by simp only [hsym, star_trivial, y]
    rwa [heq]

/-- Cyclic trace identity: `tr(H^{-1/2} A H^{-1/2}) = tr(H⁻¹ A)` for positive definite `H`. -/
theorem trace_precondMat_eq {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (A : Matrix (Fin d) (Fin d) ℝ) :
    (precondMat H A).trace = (H⁻¹ * A).trace := by
  rw [precondMat_def, Matrix.trace_mul_cycle, invSqrt_mul_invSqrt hH]

/-! ### 2. Lemma `lem:tg_prop`: Structure of the Hessian-Aware Sketched Estimator -/

/-- Noise vector `ṽ ∈ ℝ^ℓ` in Lemma `lem:tg_prop` (`Sec4_Hessian_Aware.tex:55`), whose `i`-th
entry is `((f(x + α H^{-1/2} s_i) - φ(x + α H^{-1/2} s_i)) - (f(x - α H^{-1/2} s_i) -`
`φ(x - α H^{-1/2} s_i))) / (2 α)`. -/
def hessianZoNoiseVec {d ℓ : ℕ} (f φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin ℓ) :=
  WithLp.toLp 2 fun i : Fin ℓ ↦
    ((f (x + α • (CFC.sqrt H)⁻¹.toEuclideanLin (colVec S i)) -
        φ (x + α • (CFC.sqrt H)⁻¹.toEuclideanLin (colVec S i))) -
      (f (x - α • (CFC.sqrt H)⁻¹.toEuclideanLin (colVec S i)) -
        φ (x - α • (CFC.sqrt H)⁻¹.toEuclideanLin (colVec S i)))) / (2 * α)

/-- Definitional unfolding of `hessianZoNoiseVec`. -/
lemma hessianZoNoiseVec_def {d ℓ : ℕ} (f φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianZoNoiseVec f φ H S α x =
      WithLp.toLp 2 fun i : Fin ℓ ↦
        ((f (x + α • (CFC.sqrt H)⁻¹.toEuclideanLin (colVec S i)) -
            φ (x + α • (CFC.sqrt H)⁻¹.toEuclideanLin (colVec S i))) -
          (f (x - α • (CFC.sqrt H)⁻¹.toEuclideanLin (colVec S i)) -
            φ (x - α • (CFC.sqrt H)⁻¹.toEuclideanLin (colVec S i)))) / (2 * α) := by
  rfl

/-- Coordinate evaluation of `hessianZoNoiseVec`. -/
@[simp] lemma hessianZoNoiseVec_apply {d ℓ : ℕ} (f φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin ℓ) :
    (hessianZoNoiseVec f φ H S α x).ofLp i =
      ((f (x + α • (CFC.sqrt H)⁻¹.toEuclideanLin (colVec S i)) -
          φ (x + α • (CFC.sqrt H)⁻¹.toEuclideanLin (colVec S i))) -
        (f (x - α • (CFC.sqrt H)⁻¹.toEuclideanLin (colVec S i)) -
          φ (x - α • (CFC.sqrt H)⁻¹.toEuclideanLin (colVec S i)))) / (2 * α) := by
  rfl

/-- Column `i` of `B * S` equals `B` applied to column `i` of `S`. -/
private lemma colVec_mul_left {d ℓ : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (i : Fin ℓ) :
    colVec (B * S) i = B.toEuclideanLin (colVec S i) := by
  ext j
  simp [colVec_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- `hessianZoNoiseVec` equals `zoNoiseVec` with preconditioned sketching matrix
`(CFC.sqrt H)⁻¹ * S`. -/
private lemma hessianZoNoiseVec_eq_zoNoiseVec {d ℓ : ℕ}
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessianZoNoiseVec f φ H S α x = zoNoiseVec f φ ((CFC.sqrt H)⁻¹ * S) α x := by
  ext i
  simp [hessianZoNoiseVec_apply, zoNoiseVec_apply, colVec_mul_left]

/-- `hessianZoGradEst` equals `zoGradEst` with preconditioned sketching matrix
`(CFC.sqrt H)⁻¹ * S`. -/
private lemma hessianZoGradEst_eq_zoGradEst {d ℓ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessianZoGradEst f H S α x = zoGradEst f ((CFC.sqrt H)⁻¹ * S) α x := by
  rw [hessianZoGradEst_def, zoGradEst_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [colVec_mul_left]

/-- **Lemma `lem:tg_prop`** (`Sec4_Hessian_Aware.tex:48-56`, `appendix.tex:125-149`):
for a convex quadratic objective `φ` with bounded oracle noise `|f - φ| ≤ σ` and `α ≠ 0`,
`g̃(x) = H^{-1/2} S Sᵀ H^{-1/2} ∇φ(x) + H^{-1/2} S ṽ` where `ṽ = hessianZoNoiseVec f φ H S α x`
satisfies `‖ṽ‖ ^ 2 ≤ ℓ * σ ^ 2 / α ^ 2`. -/
theorem hessianZoGradEst_eq_of_isConvexQuadratic {d ℓ : ℕ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {A H : Matrix (Fin d) (Fin d) ℝ} {L σ α : ℝ}
    (hquad : IsConvexQuadratic φ A L) (hnoise : IsBoundedNoise f φ σ) (hα : α ≠ 0)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessianZoGradEst f H S α x =
        ((CFC.sqrt H)⁻¹ * S * Sᵀ * (CFC.sqrt H)⁻¹).toEuclideanLin (gradient φ x) +
          ((CFC.sqrt H)⁻¹ * S).toEuclideanLin (hessianZoNoiseVec f φ H S α x) ∧
      ‖hessianZoNoiseVec f φ H S α x‖ ^ 2 ≤ (ℓ : ℝ) * σ ^ 2 / α ^ 2 := by
  have h := zoGradEst_eq_of_isConvexQuadratic hquad hnoise hα ((CFC.sqrt H)⁻¹ * S) x
  rw [← hessianZoGradEst_eq_zoGradEst, ← hessianZoNoiseVec_eq_zoNoiseVec] at h
  have hmat : ((CFC.sqrt H)⁻¹ * S) * ((CFC.sqrt H)⁻¹ * S)ᵀ =
      (CFC.sqrt H)⁻¹ * S * Sᵀ * (CFC.sqrt H)⁻¹ := by
    rw [Matrix.transpose_mul, invSqrt_symm]
    simp only [Matrix.mul_assoc]
  rwa [hmat] at h

/-! ### 3. One-Step Descent and Theorem `thm:main1` -/

/-- Deterministic one-step quadratic descent bound for Hessian-aware ZOO
(`appendix.tex:386-400`): with `g_H = H^{-1/2} ∇φ(x)`, `M = H^{-1/2} A H^{-1/2}`, and
`ṽ = hessianZoNoiseVec f φ H S α x`,
`φ (x - η g̃(x)) ≤ φ x - (η / 2) ‖Sᵀ g_H‖^2 + η^2 ‖Sᵀ M S‖ ‖Sᵀ g_H‖^2 + (η / 2) ‖ṽ‖^2 +`
`η^2 ‖Sᵀ M S‖ ‖ṽ‖^2`. -/
theorem hessianZo_one_step_bound {d ℓ : ℕ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {A H : Matrix (Fin d) (Fin d) ℝ} {L σ α η : ℝ}
    (hquad : IsConvexQuadratic φ A L) (hnoise : IsBoundedNoise f φ σ)
    (hα : α ≠ 0) (hη : 0 ≤ η)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    φ (x - η • hessianZoGradEst f H S α x) ≤
      φ x - (η / 2) * ‖Sᵀ.toEuclideanLin ((CFC.sqrt H)⁻¹.toEuclideanLin (gradient φ x))‖ ^ 2 +
        η ^ 2 * ‖Sᵀ * precondMat H A * S‖ *
          ‖Sᵀ.toEuclideanLin ((CFC.sqrt H)⁻¹.toEuclideanLin (gradient φ x))‖ ^ 2 +
        (η / 2) * ‖hessianZoNoiseVec f φ H S α x‖ ^ 2 +
        η ^ 2 * ‖Sᵀ * precondMat H A * S‖ * ‖hessianZoNoiseVec f φ H S α x‖ ^ 2 := by
  have h := quadratic_one_step_bound hquad hnoise hα hη ((CFC.sqrt H)⁻¹ * S) x
  rw [← hessianZoGradEst_eq_zoGradEst, ← hessianZoNoiseVec_eq_zoNoiseVec] at h
  have hmat : ((CFC.sqrt H)⁻¹ * S)ᵀ * A * ((CFC.sqrt H)⁻¹ * S) = Sᵀ * precondMat H A * S := by
    rw [Matrix.transpose_mul, invSqrt_symm, precondMat_def]
    simp only [Matrix.mul_assoc]
  have hvec : ((CFC.sqrt H)⁻¹ * S)ᵀ.toEuclideanLin (gradient φ x) =
      Sᵀ.toEuclideanLin ((CFC.sqrt H)⁻¹.toEuclideanLin (gradient φ x)) := by
    rw [Matrix.transpose_mul, invSqrt_symm]
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rwa [hmat, hvec] at h

/-- Strict positivity of the trace of a positive definite `d × d` matrix with `0 < d`. -/
private lemma trace_pos_of_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hd : 0 < d) (hM : M.PosDef) : 0 < M.trace := by
  rw [Matrix.trace]
  refine Finset.sum_pos (fun i _ ↦ ?_) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
  let e : Fin d → ℝ := Pi.single i (1 : ℝ)
  have he : e ≠ 0 := by
    intro h0
    have := congr_fun h0 i
    simp [e] at this
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 he
  have hval : star e ⬝ᵥ (M *ᵥ e) = M i i := by
    simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
  rwa [hval] at hpos

/-- Positivity of the preconditioned denominator `‖precondMat H A‖ + (H⁻¹ * A).trace / k`. -/
private lemma precond_denom1_pos {d : ℕ} {H A : Matrix (Fin d) (Fin d) ℝ} {k : ℝ}
    (hd : 0 < d) (hH : H.PosDef) (hA : A.PosDef) (hk : 0 < k) :
    0 < ‖precondMat H A‖ + (H⁻¹ * A).trace / k := by
  have htr : 0 < (H⁻¹ * A).trace := by
    rw [← trace_precondMat_eq hH A]
    exact trace_pos_of_posDef hd (posDef_precondMat hH hA)
  have hnorm : 0 ≤ ‖precondMat H A‖ := norm_nonneg _
  have hdiv : 0 < (H⁻¹ * A).trace / k := div_pos htr hk
  linarith

/-- Positivity of the step-size denominator `5 * ‖precondMat H A‖ + (H⁻¹ * A).trace / k`. -/
private lemma precond_denom_pos {d : ℕ} {H A : Matrix (Fin d) (Fin d) ℝ} {k : ℝ}
    (hd : 0 < d) (hH : H.PosDef) (hA : A.PosDef) (hk : 0 < k) :
    0 < 5 * ‖precondMat H A‖ + (H⁻¹ * A).trace / k := by
  have h1 := precond_denom1_pos hd hH hA hk
  linarith [norm_nonneg (precondMat H A)]

/-- For `ρ • H ≼ A` with `H.PosDef`, `A.PosDef`, `0 < d`, `0 < ρ`, `0 < k`, the literal
Eq. `eq:main1` contraction rate `β = (ρ / 4) * (‖precondMat H A‖ + (H⁻¹ * A).trace / k)⁻¹`
satisfies `0 < β` and `β ≤ 1`. -/
private lemma hessian_contraction_rate_bounds {d : ℕ} {H A : Matrix (Fin d) (Fin d) ℝ}
    {ρ k : ℝ} (hd : 0 < d) (hH : H.PosDef) (hA : A.PosDef) (hρ : 0 < ρ)
    (hpreceq : (A - ρ • H).PosSemidef) (hk : 0 < k) :
    0 < (ρ / 4) * (‖precondMat H A‖ + (H⁻¹ * A).trace / k)⁻¹ ∧
      (ρ / 4) * (‖precondMat H A‖ + (H⁻¹ * A).trace / k)⁻¹ ≤ 1 := by
  have hD : 0 < ‖precondMat H A‖ + (H⁻¹ * A).trace / k := precond_denom1_pos hd hH hA hk
  refine ⟨by positivity, ?_⟩
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let y : EuclideanSpace ℝ (Fin d) := (CFC.sqrt H)⁻¹.toEuclideanLin e
  have hu : IsUnit (CFC.sqrt H).det := isUnit_det_sqrt_of_posDef hH
  have hHy : (CFC.sqrt H).toEuclideanLin y = e := by
    ext i
    simp [y, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu]
  have henergy_H : matrixEnergyNormSq H y = 1 := by
    rw [matrixEnergyNormSq_eq_norm_sqrt_sq hH.posSemidef, hHy, he, one_pow]
  have hρ_le_A : ρ ≤ matrixEnergyNormSq A y := by
    have hpsd := hpreceq.re_dotProduct_nonneg y.ofLp
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hpsd
    have h1 : y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) = matrixEnergyNormSq A y := by
      rw [matrixEnergyNormSq_def, EuclideanSpace.inner_eq_star_dotProduct]
      simp [star_trivial, Matrix.toLpLin_apply, dotProduct_comm]
    have h2 : y.ofLp ⬝ᵥ (H *ᵥ y.ofLp) = matrixEnergyNormSq H y := by
      rw [matrixEnergyNormSq_def, EuclideanSpace.inner_eq_star_dotProduct]
      simp [star_trivial, Matrix.toLpLin_apply, dotProduct_comm]
    rw [h1, h2, henergy_H, mul_one] at hpsd
    linarith
  have henergy_eq : matrixEnergyNormSq A y = matrixEnergyNormSq (precondMat H A) e := by
    rw [matrixEnergyNormSq_def, matrixEnergyNormSq_def,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, y, Matrix.toLpLin_apply, precondMat_def]
    calc (A *ᵥ ((CFC.sqrt H)⁻¹ *ᵥ e.ofLp)) ⬝ᵥ ((CFC.sqrt H)⁻¹ *ᵥ e.ofLp)
        = ((CFC.sqrt H)⁻¹ *ᵥ e.ofLp) ⬝ᵥ (A *ᵥ ((CFC.sqrt H)⁻¹ *ᵥ e.ofLp)) := dotProduct_comm _ _
      _ = ((CFC.sqrt H)⁻¹ᵀ *ᵥ e.ofLp) ⬝ᵥ (A *ᵥ ((CFC.sqrt H)⁻¹ *ᵥ e.ofLp)) := by
            rw [invSqrt_symm]
      _ = (e.ofLp ᵥ* (CFC.sqrt H)⁻¹) ⬝ᵥ (A *ᵥ ((CFC.sqrt H)⁻¹ *ᵥ e.ofLp)) := by
            rw [Matrix.mulVec_transpose]
      _ = e.ofLp ⬝ᵥ ((CFC.sqrt H)⁻¹ *ᵥ (A *ᵥ ((CFC.sqrt H)⁻¹ *ᵥ e.ofLp))) := by
            rw [← Matrix.dotProduct_mulVec]
      _ = (((CFC.sqrt H)⁻¹ * A * (CFC.sqrt H)⁻¹) *ᵥ e.ofLp) ⬝ᵥ e.ofLp := by
            rw [dotProduct_comm]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have henergy_le : matrixEnergyNormSq (precondMat H A) e ≤ ‖precondMat H A‖ := by
    rw [matrixEnergyNormSq_def]
    have hcs : ⟪e, (precondMat H A).toEuclideanLin e⟫ ≤
        ‖e‖ * ‖(precondMat H A).toEuclideanLin e‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hop := norm_toEuclideanLin_le (precondMat H A) e
    rw [he, one_mul] at hcs
    rw [he, mul_one] at hop
    exact hcs.trans hop
  have htr_nonneg : 0 ≤ (H⁻¹ * A).trace := by
    rw [← trace_precondMat_eq hH A]
    exact (posDef_precondMat hH hA).posSemidef.trace_nonneg
  have hdiv_nonneg : 0 ≤ (H⁻¹ * A).trace / k := div_nonneg htr_nonneg hk.le
  rw [← div_eq_mul_inv, div_le_one hD]
  linarith

/-- Sharp rank-one sketching lower bound: from the `(1/4, k)` sketching event on `rankOneMat hd v`,
`(3 / 4 - 1 / (4 * k)) * ‖v‖^2 ≤ ‖Sᵀ v‖^2`. -/
private lemma sketch_vec_norm_sq_sharp_lower_of_event {d ℓ : ℕ} {k : ℝ}
    (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin ℓ) ℝ)
    (hevt : ‖(rankOneMat hd v)ᵀ * S * Sᵀ * rankOneMat hd v -
        (rankOneMat hd v)ᵀ * rankOneMat hd v‖ ≤
      (1 / 4 : ℝ) * (‖rankOneMat hd v‖ ^ 2 + frobNormSq (rankOneMat hd v) / k)) :
    (3 / 4 - 1 / (4 * k)) * ‖v‖ ^ 2 ≤ ‖Sᵀ.toEuclideanLin v‖ ^ 2 := by
  rw [opNorm_rankOneMat_sketch_sub, opNorm_rankOneMat, frobNormSq_rankOneMat] at hevt
  have hpair := abs_le.mp hevt
  have hrewrite : (1 / 4 : ℝ) * (‖v‖ ^ 2 + ‖v‖ ^ 2 / k) =
      (1 / 4 + 1 / (4 * k)) * ‖v‖ ^ 2 := by ring
  linarith

/-- Sharp one-step quadratic expansion retaining the exact cross-term coefficient `1 - q`
for `q = η * ‖Sᵀ M S‖ ≤ 1 / 4`. -/
private lemma hessianZo_sharp_quad_bound {d ℓ : ℕ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {A H : Matrix (Fin d) (Fin d) ℝ} {L σ α η : ℝ}
    (hquad : IsConvexQuadratic φ A L) (hnoise : IsBoundedNoise f φ σ)
    (hα : α ≠ 0) (hη : 0 ≤ η) (S : Matrix (Fin d) (Fin ℓ) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hq_le : η * ‖Sᵀ * precondMat H A * S‖ ≤ 1 / 4) :
    let gH := (CFC.sqrt H)⁻¹.toEuclideanLin (gradient φ x)
    let u := Sᵀ.toEuclideanLin gH
    let v := hessianZoNoiseVec f φ H S α x
    let q := η * ‖Sᵀ * precondMat H A * S‖
    φ (x - η • hessianZoGradEst f H S α x) ≤
      φ x - η * (1 - q / 2) * ‖u‖ ^ 2 + η * (1 - q) * ‖u‖ * ‖v‖ + (η / 2) * q * ‖v‖ ^ 2 := by
  intro gH u v q
  have hquad_exp := (isConvexQuadratic_iff.mp hquad).2.2.2.2
  set g := hessianZoGradEst f H S α x
  set P := (CFC.sqrt H)⁻¹ * S
  have hg_eq : g = P.toEuclideanLin (u + v) := by
    have h1 := (hessianZoGradEst_eq_of_isConvexQuadratic hquad hnoise hα (H := H) S x).1
    rw [map_add]
    dsimp only [g, v]
    rw [h1]
    congr 1
    ext j
    simp [P, u, gH, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hstep := hquad_exp x (x - η • g)
  have hdiff : x - η • g - x = -(η • g) := sub_sub_cancel_left x _
  rw [hdiff, inner_neg_right, inner_smul_right, matrixEnergyNormSq_neg,
    matrixEnergyNormSq_smul] at hstep
  have hinner_adj (w : EuclideanSpace ℝ (Fin ℓ)) :
      ⟪gradient φ x, P.toEuclideanLin w⟫ = ⟪u, w⟫ := by
    have hPT : Pᵀ.toEuclideanLin (gradient φ x) = u := by
      rw [Matrix.transpose_mul, invSqrt_symm]
      ext i
      simp [u, gH, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [← hPT, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.toLpLin_apply]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have hinner_g : ⟪gradient φ x, g⟫ = ‖u‖ ^ 2 + ⟪u, v⟫ := by
    rw [hg_eq, hinner_adj, inner_add_right, real_inner_self_eq_norm_sq]
  have hPtAP : Pᵀ * A * P = Sᵀ * precondMat H A * S := by
    dsimp only [P]
    rw [Matrix.transpose_mul, invSqrt_symm, precondMat_def]
    simp only [Matrix.mul_assoc]
  have henergy : matrixEnergyNormSq A g ≤ ‖Sᵀ * precondMat H A * S‖ * ‖u + v‖ ^ 2 := by
    rw [hg_eq, ← hPtAP]
    exact matrixEnergyNormSq_mulVec_le A P (u + v)
  have hnorm_uv : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := norm_add_sq_real u v
  have hcs : -⟪u, v⟫ ≤ ‖u‖ * ‖v‖ := by
    have h1 := abs_real_inner_le_norm u v
    linarith [neg_le_abs ⟪u, v⟫]
  have hη2_eq : (1 / 2 : ℝ) * (η ^ 2 * (‖Sᵀ * precondMat H A * S‖ * ‖u + v‖ ^ 2)) =
      (η / 2) * q * (‖u‖ ^ 2 + 2 * ⟪u, v⟫ + ‖v‖ ^ 2) := by
    rw [hnorm_uv]; dsimp only [q]; ring
  have hquad_le : (1 / 2 : ℝ) * (η ^ 2 * matrixEnergyNormSq A g) ≤
      (η / 2) * q * (‖u‖ ^ 2 + 2 * ⟪u, v⟫ + ‖v‖ ^ 2) := by
    rw [← hη2_eq]
    gcongr
  have hcoeff_nn : 0 ≤ η * (1 - q) := mul_nonneg hη (by linarith)
  have hcross : -(η * (1 - q) * ⟪u, v⟫) ≤ η * (1 - q) * ‖u‖ * ‖v‖ := by
    calc -(η * (1 - q) * ⟪u, v⟫) = η * (1 - q) * (-⟪u, v⟫) := by ring
      _ ≤ η * (1 - q) * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left hcs hcoeff_nn
      _ = η * (1 - q) * ‖u‖ * ‖v‖ := by ring
  rw [hinner_g] at hstep
  linarith

/-- Pure algebraic quadratic-form inequality yielding the exact literal Eq. `eq:main1` contraction
rate (without factor `5` in the contraction denominator) from the step size
`η = (5 * m + tr / k)⁻¹`. -/
private lemma hessian_step_quad_form_ineq {m tr k q x y : ℝ}
    (hm : 0 < m) (hm_le : m ≤ tr) (hk : 1 ≤ k) (hq1 : q ≤ 1 / 4) :
    let D₁ := m + tr / k
    let η := (5 * m + tr / k)⁻¹
    let s := 3 / 4 - 1 / (4 * k);
    -η * (1 - q / 2) * x ^ 2 + η * (1 - q) * x * y + (η / 2) * q * y ^ 2 ≤
      -(8 * s * D₁)⁻¹ * x ^ 2 + 3 / (4 * D₁) * y ^ 2 := by
  intro D₁ η s
  set a : ℝ := k - 1
  set U : ℝ := tr / m - 1
  set r : ℝ := 1 / 4 - q
  have ha : 0 ≤ a := by linarith
  have hU : 0 ≤ U := by
    have : 1 ≤ tr / m := (one_le_div hm).mpr hm_le
    linarith
  have hr : 0 ≤ r := sub_nonneg.mpr hq1
  have hk_eq : k = 1 + a := by dsimp only [a]; ring
  have htr_eq : tr = m * (1 + U) := by dsimp only [U]; field_simp [hm.ne']; ring
  have hq_eq : q = 1 / 4 - r := by dsimp only [r]; ring
  have h3a : (0 : ℝ) < 3 * a + 2 := by linarith
  have hD1n : (0 : ℝ) < U + a + 2 := by linarith
  have hD5n : (0 : ℝ) < U + 5 * a + 6 := by linarith
  have ha1 : (0 : ℝ) < a + 1 := by linarith
  have hD1_eq : D₁ = m * (U + a + 2) / (a + 1) := by
    dsimp only [D₁]; rw [hk_eq, htr_eq]; field_simp [ha1.ne']; ring
  have hη_eq : η = (a + 1) / (m * (U + 5 * a + 6)) := by
    dsimp only [η]; rw [hk_eq, htr_eq]; field_simp [hm.ne', ha1.ne', hD5n.ne']; ring
  have hs_eq : s = (3 * a + 2) / (4 * (a + 1)) := by
    dsimp only [s]; rw [hk_eq]; field_simp [ha1.ne']; ring
  set A : ℝ := η * (1 - q / 2) - (8 * s * D₁)⁻¹
  set B : ℝ := η * (1 - q)
  set D : ℝ := 3 / (4 * D₁) - (η / 2) * q
  have hA_eq : A = (a + 1) * (12 * U * a * r + 17 * U * a + 8 * U * r + 10 * U +
      12 * a ^ 2 * r + a ^ 2 + 32 * a * r + 12 * a + 16 * r + 4) /
      (8 * m * (3 * a + 2) * (U + a + 2) * (U + 5 * a + 6)) := by
    dsimp only [A]; rw [hD1_eq, hη_eq, hs_eq, hq_eq]
    field_simp [hm.ne', ha1.ne', h3a.ne', hD1n.ne', hD5n.ne']; ring
  have hA_pos : 0 < A := by rw [hA_eq]; positivity
  have hdisc_eq : 4 * A * D - B ^ 2 = (a + 1) ^ 2 * (28 * U ^ 2 * a * r + 29 * U ^ 2 * a +
      16 * U ^ 2 * r + 16 * U ^ 2 + 168 * U * a ^ 2 * r + 222 * U * a ^ 2 + 320 * U * a * r +
      392 * U * a + 128 * U * r + 144 * U + 140 * a ^ 3 * r + a ^ 3 + 528 * a ^ 2 * r +
      128 * a ^ 2 + 592 * a * r + 172 * a + 192 * r + 32) /
      (8 * m ^ 2 * (3 * a + 2) * (U + a + 2) ^ 2 * (U + 5 * a + 6) ^ 2) := by
    dsimp only [A, B, D]; rw [hD1_eq, hη_eq, hs_eq, hq_eq]
    field_simp [hm.ne', ha1.ne', h3a.ne', hD1n.ne', hD5n.ne']; ring
  have hdisc_nn : 0 ≤ 4 * A * D - B ^ 2 := by rw [hdisc_eq]; positivity
  have hquad_nn : 0 ≤ A * x ^ 2 - B * x * y + D * y ^ 2 := by
    have h4 : 0 ≤ 4 * A * (A * x ^ 2 - B * x * y + D * y ^ 2) := by
      have hid : 4 * A * (A * x ^ 2 - B * x * y + D * y ^ 2) =
          (2 * A * x - B * y) ^ 2 + (4 * A * D - B ^ 2) * y ^ 2 := by ring
      rw [hid]; positivity
    nlinarith
  dsimp only [A, B, D] at hquad_nn
  linarith

/-- **Theorem `thm:main1` (deterministic one-step contraction, literal Eq. `eq:main1`)**
(`Sec4_Hessian_Aware.tex:65-80`, `appendix.tex:382-439`):
with step size `η = (5 * ‖precondMat H A‖ + (H⁻¹ * A).trace / k)⁻¹`, whenever the matrix-sketching
bound and the sharp rank-one gradient bound `(3 / 4 - 1 / (4 * k)) * ‖g_H‖^2 ≤ ‖Sᵀ g_H‖^2` hold
for `1 ≤ k`, the shifted suboptimality `φ (x - η g̃(x)) - φ xStar - 3 ℓ σ^2 / (ρ α^2)` contracts
by the exact Eq. `eq:main1` factor `1 - (ρ / 4) * (‖precondMat H A‖ + (H⁻¹ * A).trace / k)⁻¹`. -/
theorem thm_main1_step_of_events {d ℓ : ℕ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {A H : Matrix (Fin d) (Fin d) ℝ}
    {L σ ρ k α η : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hquad : IsConvexQuadratic φ A L) (hnoise : IsBoundedNoise f φ σ)
    (hd : 0 < d) (hA : A.PosDef) (hH : H.PosDef) (hρ : 0 < ρ)
    (hpreceq : (A - ρ • H).PosSemidef) (hmin : IsMinOn φ Set.univ xStar)
    (hk : 1 ≤ k) (hα : α ≠ 0)
    (hη : η = (5 * ‖precondMat H A‖ + (H⁻¹ * A).trace / k)⁻¹)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hmat : ‖Sᵀ * precondMat H A * S‖ ≤ 5 * ‖precondMat H A‖ / 4 + (H⁻¹ * A).trace / (4 * k))
    (hgrad : (3 / 4 - 1 / (4 * k)) * ‖(CFC.sqrt H)⁻¹.toEuclideanLin (gradient φ x)‖ ^ 2 ≤
      ‖Sᵀ.toEuclideanLin ((CFC.sqrt H)⁻¹.toEuclideanLin (gradient φ x))‖ ^ 2) :
    φ (x - η • hessianZoGradEst f H S α x) - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (ρ * α ^ 2) ≤
      (1 - (ρ / 4) * (‖precondMat H A‖ + (H⁻¹ * A).trace / k)⁻¹) *
        (φ x - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (ρ * α ^ 2)) := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  set M : Matrix (Fin d) (Fin d) ℝ := precondMat H A
  set gH : EuclideanSpace ℝ (Fin d) := (CFC.sqrt H)⁻¹.toEuclideanLin (gradient φ x)
  set D₁ : ℝ := ‖M‖ + (H⁻¹ * A).trace / k
  set D₅ : ℝ := 5 * ‖M‖ + (H⁻¹ * A).trace / k
  set s : ℝ := 3 / 4 - 1 / (4 * k)
  have hM_pd : M.PosDef := posDef_precondMat hH hA
  have hD₁_pos : 0 < D₁ := precond_denom1_pos hd hH hA hk_pos
  have hD₅_pos : 0 < D₅ := precond_denom_pos hd hH hA hk_pos
  have hη_pos : 0 < η := by rw [hη]; exact inv_pos.mpr hD₅_pos
  have hm_pos : 0 < ‖M‖ := norm_pos_iff.mpr fun h0 ↦
    (trace_pos_of_posDef hd hM_pd).ne' (by simp [h0])
  have hm_le_tr : ‖M‖ ≤ (H⁻¹ * A).trace := by
    rw [← trace_precondMat_eq hH A]
    exact opNorm_le_trace_of_posSemidef hM_pd.posSemidef
  have hq1 : η * ‖Sᵀ * M * S‖ ≤ 1 / 4 := by
    have hmat' : ‖Sᵀ * M * S‖ ≤ D₅ / 4 := by
      have : 5 * ‖M‖ / 4 + (H⁻¹ * A).trace / (4 * k) = D₅ / 4 := by simp only [D₅]; ring
      linarith
    have hηD₅ : η * D₅ = 1 := by rw [hη, inv_mul_cancel₀ hD₅_pos.ne']
    have h1 := mul_le_mul_of_nonneg_left hmat' hη_pos.le
    calc η * ‖Sᵀ * M * S‖ ≤ η * (D₅ / 4) := h1
      _ = (η * D₅) / 4 := by ring
      _ = 1 / 4 := by rw [hηD₅]
  have hquad_step := hessianZo_sharp_quad_bound hquad hnoise hα hη_pos.le (H := H) S x hq1
  have halg := hessian_step_quad_form_ineq hm_pos hm_le_tr hk hq1
    (x := ‖Sᵀ.toEuclideanLin gH‖) (y := ‖hessianZoNoiseVec f φ H S α x‖)
  rw [← hη] at halg
  have hs_pos : 0 < s := by
    have h1 : 1 / (4 * k) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    dsimp only [s]; linarith
  have hstep1 :
      φ (x - η • hessianZoGradEst f H S α x) ≤
        φ x - (8 * s * D₁)⁻¹ * ‖Sᵀ.toEuclideanLin gH‖ ^ 2 +
          3 / (4 * D₁) * ‖hessianZoNoiseVec f φ H S α x‖ ^ 2 := by
    linarith
  have hv_le : ‖hessianZoNoiseVec f φ H S α x‖ ^ 2 ≤ (ℓ : ℝ) * σ ^ 2 / α ^ 2 :=
    (hessianZoGradEst_eq_of_isConvexQuadratic hquad hnoise hα (H := H) S x).2
  have hpl : 2 * ρ * (φ x - φ xStar) ≤ ‖gH‖ ^ 2 :=
    norm_inv_sqrt_grad_sq_ge hquad hA hH hρ hpreceq hmin x
  have hgrad_term :
      (ρ / 4) * D₁⁻¹ * (φ x - φ xStar) ≤ (8 * s * D₁)⁻¹ * ‖Sᵀ.toEuclideanLin gH‖ ^ 2 := by
    have h1 : (8 * s * D₁)⁻¹ * (s * ‖gH‖ ^ 2) ≤ (8 * s * D₁)⁻¹ * ‖Sᵀ.toEuclideanLin gH‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hgrad (by positivity)
    have h2 : (8 * s * D₁)⁻¹ * (s * ‖gH‖ ^ 2) = (8 * D₁)⁻¹ * ‖gH‖ ^ 2 := by
      field_simp [hs_pos.ne', hD₁_pos.ne']
    have h3 : (ρ / 4) * D₁⁻¹ * (φ x - φ xStar) ≤ (8 * D₁)⁻¹ * ‖gH‖ ^ 2 := by
      have : (ρ / 4) * D₁⁻¹ * (φ x - φ xStar) = (8 * D₁)⁻¹ * (2 * ρ * (φ x - φ xStar)) := by
        field_simp [hD₁_pos.ne']; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hpl (by positivity)
    linarith
  have hnoise_term :
      3 / (4 * D₁) * ‖hessianZoNoiseVec f φ H S α x‖ ^ 2 ≤
        (3 * (ℓ : ℝ) * σ ^ 2 / (4 * α ^ 2)) * D₁⁻¹ := by
    have h1 : 3 / (4 * D₁) * ‖hessianZoNoiseVec f φ H S α x‖ ^ 2 ≤
        3 / (4 * D₁) * ((ℓ : ℝ) * σ ^ 2 / α ^ 2) :=
      mul_le_mul_of_nonneg_left hv_le (by positivity)
    have h2 : 3 / (4 * D₁) * ((ℓ : ℝ) * σ ^ 2 / α ^ 2) =
        (3 * (ℓ : ℝ) * σ ^ 2 / (4 * α ^ 2)) * D₁⁻¹ := by
      field_simp [hD₁_pos.ne']
    linarith
  have hpre :
      φ (x - η • hessianZoGradEst f H S α x) - φ xStar ≤
        (1 - (ρ / 4) * D₁⁻¹) * (φ x - φ xStar) + (3 * (ℓ : ℝ) * σ ^ 2 / (4 * α ^ 2)) * D₁⁻¹ := by
    linarith
  have hβ_pos : 0 < (ρ / 4) * D₁⁻¹ := by positivity
  have hshift := linear_contraction_shift hβ_pos hpre
  have hratio :
      ((3 * (ℓ : ℝ) * σ ^ 2 / (4 * α ^ 2)) * D₁⁻¹) / ((ρ / 4) * D₁⁻¹) =
        3 * (ℓ : ℝ) * σ ^ 2 / (ρ * α ^ 2) := by
    field_simp [hD₁_pos.ne', hρ.ne', hα]
  rwa [hratio] at hshift

/-- **Theorem `thm:main1` (literal Eq. `eq:main1`)** (`Sec4_Hessian_Aware.tex:65-80`,
`appendix.tex:382-439`, calibrated with `δ / (2 * T)` to yield probability at least `1 - δ / T`):
for a `(1/4, k, δ / (2 * T))`-oblivious sketching matrix `S`, the Hessian-aware one-step
contraction inequality `eq:main1` holds with probability at least `1 - δ / T`. -/
theorem thm_main1 {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {A H : Matrix (Fin d) (Fin d) ℝ}
    {L σ ρ k δ T α η : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hSm : Measurable S) (hT : 0 < T)
    (hS : IsObliviousSketch P S (1 / 4) k (δ / (2 * T)))
    (hquad : IsConvexQuadratic φ A L) (hnoise : IsBoundedNoise f φ σ)
    (hd : 0 < d) (hA : A.PosDef) (hH : H.PosDef) (hρ : 0 < ρ)
    (hpreceq : (A - ρ • H).PosSemidef) (hmin : IsMinOn φ Set.univ xStar)
    (hα : α ≠ 0)
    (hη : η = (5 * ‖precondMat H A‖ + (H⁻¹ * A).trace / k)⁻¹)
    (x : EuclideanSpace ℝ (Fin d)) :
    1 - δ / T ≤
      P.real {ω |
        φ (x - η • hessianZoGradEst f H (S ω) α x) - φ xStar -
            3 * (ℓ : ℝ) * σ ^ 2 / (ρ * α ^ 2) ≤
          (1 - (ρ / 4) * (‖precondMat H A‖ + (H⁻¹ * A).trace / k)⁻¹) *
            (φ x - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (ρ * α ^ 2))} := by
  have hk1 : 1 ≤ k := (isObliviousSketch_iff.mp hS).2.2.1
  set M := precondMat H A
  set gH := (CFC.sqrt H)⁻¹.toEuclideanLin (gradient φ x)
  have h1 := (isObliviousSketch_iff.mp hS).2.2.2.2 (CFC.sqrt M)
  have h2 := (isObliviousSketch_iff.mp hS).2.2.2.2 (rankOneMat hd gH)
  have hm2 := measurableSet_obliviousSketch_event hSm (rankOneMat hd gH)
    ((1 / 4 : ℝ) * (‖rankOneMat hd gH‖ ^ 2 + frobNormSq (rankOneMat hd gH) / k))
  have hinter := measureReal_inter_ge hm2 h1 h2
  have hsum : δ / (2 * T) + δ / (2 * T) = δ / T := by field_simp [hT.ne']; ring
  rw [hsum] at hinter
  refine hinter.trans (measureReal_mono ?_)
  rintro ω ⟨hω1, hω2⟩
  have hmat := opNorm_sketch_posSemidef_le_of_event (posDef_precondMat hH hA).posSemidef hω1
  have hcoeff : ((1 / 4 : ℝ) + 1) * ‖M‖ + (1 / 4 : ℝ) * M.trace / k =
      5 * ‖M‖ / 4 + (H⁻¹ * A).trace / (4 * k) := by
    rw [trace_precondMat_eq hH A]; ring
  rw [hcoeff] at hmat
  have hgrad := sketch_vec_norm_sq_sharp_lower_of_event hd gH (S ω) hω2
  exact thm_main1_step_of_events hquad hnoise hd hA hH hρ hpreceq hmin hk1 hα hη (S ω) x hmat hgrad

/-- **Theorem `thm:main1` (literal `δ / T` calibration yielding probability `1 - 2 * δ / T`)**:
if `S` is a `(1/4, k, δ / T)`-oblivious sketching matrix, the literal Eq. `eq:main1` Hessian-aware
one-step contraction inequality holds with probability at least `1 - 2 * δ / T`. -/
theorem thm_main1_two_delta {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {A H : Matrix (Fin d) (Fin d) ℝ}
    {L σ ρ k δ T α η : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hSm : Measurable S)
    (hS : IsObliviousSketch P S (1 / 4) k (δ / T))
    (hquad : IsConvexQuadratic φ A L) (hnoise : IsBoundedNoise f φ σ)
    (hd : 0 < d) (hA : A.PosDef) (hH : H.PosDef) (hρ : 0 < ρ)
    (hpreceq : (A - ρ • H).PosSemidef) (hmin : IsMinOn φ Set.univ xStar)
    (hα : α ≠ 0)
    (hη : η = (5 * ‖precondMat H A‖ + (H⁻¹ * A).trace / k)⁻¹)
    (x : EuclideanSpace ℝ (Fin d)) :
    1 - 2 * δ / T ≤
      P.real {ω |
        φ (x - η • hessianZoGradEst f H (S ω) α x) - φ xStar -
            3 * (ℓ : ℝ) * σ ^ 2 / (ρ * α ^ 2) ≤
          (1 - (ρ / 4) * (‖precondMat H A‖ + (H⁻¹ * A).trace / k)⁻¹) *
            (φ x - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (ρ * α ^ 2))} := by
  have hk1 : 1 ≤ k := (isObliviousSketch_iff.mp hS).2.2.1
  set M := precondMat H A
  set gH := (CFC.sqrt H)⁻¹.toEuclideanLin (gradient φ x)
  have h1 := (isObliviousSketch_iff.mp hS).2.2.2.2 (CFC.sqrt M)
  have h2 := (isObliviousSketch_iff.mp hS).2.2.2.2 (rankOneMat hd gH)
  have hm2 := measurableSet_obliviousSketch_event hSm (rankOneMat hd gH)
    ((1 / 4 : ℝ) * (‖rankOneMat hd gH‖ ^ 2 + frobNormSq (rankOneMat hd gH) / k))
  have hinter := measureReal_inter_ge hm2 h1 h2
  have hsum : δ / T + δ / T = 2 * δ / T := by ring
  rw [hsum] at hinter
  refine hinter.trans (measureReal_mono ?_)
  rintro ω ⟨hω1, hω2⟩
  have hmat := opNorm_sketch_posSemidef_le_of_event (posDef_precondMat hH hA).posSemidef hω1
  have hcoeff : ((1 / 4 : ℝ) + 1) * ‖M‖ + (1 / 4 : ℝ) * M.trace / k =
      5 * ‖M‖ / 4 + (H⁻¹ * A).trace / (4 * k) := by
    rw [trace_precondMat_eq hH A]; ring
  rw [hcoeff] at hmat
  have hgrad := sketch_vec_norm_sq_sharp_lower_of_event hd gH (S ω) hω2
  exact thm_main1_step_of_events hquad hnoise hd hA hH hρ hpreceq hmin hk1 hα hη (S ω) x hmat hgrad

/-! ### 4. Corollary `cor:main1`: Telescoping, High-Probability, and Complexity Bounds -/

/-- Auxiliary positive-part exponential telescoping for time-varying contraction rates. -/
private lemma cor_main1_telescope_max {d ℓ : ℕ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (S : ℕ → Matrix (Fin d) (Fin ℓ) ℝ)
    (ρ_seq η : ℕ → ℝ) {σ k α ρ β_min : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hρ : 0 < ρ) (hβ_min : 0 < β_min) :
    ∀ T : ℕ,
      (∀ t < T, ρ ≤ ρ_seq t) →
      (∀ t < T,
        β_min ≤ (ρ_seq t / 4) * (‖precondMat (H t) A‖ + ((H t)⁻¹ * A).trace / k)⁻¹ ∧
          (ρ_seq t / 4) * (‖precondMat (H t) A‖ + ((H t)⁻¹ * A).trace / k)⁻¹ ≤ 1) →
      (∀ t < T,
        φ (hessianZoIter f H S α η x₀ (t + 1)) - φ xStar -
            3 * (ℓ : ℝ) * σ ^ 2 / (ρ_seq t * α ^ 2) ≤
          (1 - (ρ_seq t / 4) * (‖precondMat (H t) A‖ + ((H t)⁻¹ * A).trace / k)⁻¹) *
            (φ (hessianZoIter f H S α η x₀ t) - φ xStar -
              3 * (ℓ : ℝ) * σ ^ 2 / (ρ_seq t * α ^ 2))) →
      max (φ (hessianZoIter f H S α η x₀ T) - φ xStar -
          3 * (ℓ : ℝ) * σ ^ 2 / (ρ * α ^ 2)) 0 ≤
        Real.exp (-(T : ℝ) * β_min) *
          max (φ x₀ - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (ρ * α ^ 2)) 0
  | 0, _, _, _ => by simp
  | T + 1, hρ_le, hβ_bounds, hsteps => by
      have hih := cor_main1_telescope_max H S ρ_seq η hρ hβ_min T
        (fun t ht ↦ hρ_le t (Nat.lt_succ_of_lt ht))
        (fun t ht ↦ hβ_bounds t (Nat.lt_succ_of_lt ht))
        (fun t ht ↦ hsteps t (Nat.lt_succ_of_lt ht))
      set C : ℝ := 3 * (ℓ : ℝ) * σ ^ 2 / (ρ * α ^ 2)
      set CT : ℝ := 3 * (ℓ : ℝ) * σ ^ 2 / (ρ_seq T * α ^ 2)
      set βT : ℝ := (ρ_seq T / 4) * (‖precondMat (H T) A‖ + ((H T)⁻¹ * A).trace / k)⁻¹
      set ΔT : ℝ := φ (hessianZoIter f H S α η x₀ T) - φ xStar
      set ΔT1 : ℝ := φ (hessianZoIter f H S α η x₀ (T + 1)) - φ xStar
      have hρT : ρ ≤ ρ_seq T := hρ_le T (Nat.lt_succ_self T)
      have hβT_ge : β_min ≤ βT := (hβ_bounds T (Nat.lt_succ_self T)).1
      have hβT_le : βT ≤ 1 := (hβ_bounds T (Nat.lt_succ_self T)).2
      have hstepT : ΔT1 - CT ≤ (1 - βT) * (ΔT - CT) := hsteps T (Nat.lt_succ_self T)
      have hCT_le_C : CT ≤ C := by
        by_cases hα0 : α = 0
        · simp [C, CT, hα0]
        · have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα0
          have hnum : 0 ≤ 3 * (ℓ : ℝ) * σ ^ 2 := by positivity
          exact div_le_div_of_nonneg_left hnum (mul_pos hρ hα2)
            (mul_le_mul_of_nonneg_right hρT hα2.le)
      have hstep_C : ΔT1 - C ≤ (1 - βT) * (ΔT - C) := by
        have hβT_nonneg : 0 ≤ βT := le_trans hβ_min.le hβT_ge
        have hdiff_nonneg : 0 ≤ C - CT := sub_nonneg.mpr hCT_le_C
        nlinarith
      have h1_sub_nonneg : 0 ≤ 1 - βT := by linarith
      have h1_sub_le : 1 - βT ≤ 1 - β_min := by linarith
      have h1_sub_exp : 1 - β_min ≤ Real.exp (-β_min) := by
        have := Real.add_one_le_exp (-β_min)
        linarith
      have hmax_step : max (ΔT1 - C) 0 ≤ Real.exp (-β_min) * max (ΔT - C) 0 := by
        refine max_le ?_ (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))
        calc ΔT1 - C
            ≤ (1 - βT) * (ΔT - C) := hstep_C
          _ ≤ (1 - βT) * max (ΔT - C) 0 :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) h1_sub_nonneg
          _ ≤ (1 - β_min) * max (ΔT - C) 0 :=
              mul_le_mul_of_nonneg_right h1_sub_le (le_max_right _ _)
          _ ≤ Real.exp (-β_min) * max (ΔT - C) 0 :=
              mul_le_mul_of_nonneg_right h1_sub_exp (le_max_right _ _)
      have hexp_mul :
          Real.exp (-β_min) * Real.exp (-(T : ℝ) * β_min) =
            Real.exp (-((T + 1 : ℕ) : ℝ) * β_min) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      calc max (ΔT1 - C) 0
          ≤ Real.exp (-β_min) * max (ΔT - C) 0 := hmax_step
        _ ≤ Real.exp (-β_min) *
              (Real.exp (-(T : ℝ) * β_min) * max (φ x₀ - φ xStar - C) 0) :=
            mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
        _ = (Real.exp (-β_min) * Real.exp (-(T : ℝ) * β_min)) *
              max (φ x₀ - φ xStar - C) 0 := by ring
        _ = Real.exp (-((T + 1 : ℕ) : ℝ) * β_min) * max (φ x₀ - φ xStar - C) 0 := by
            rw [hexp_mul]

/-- **Telescoping bound for Corollary `cor:main1`** (`Sec4_Hessian_Aware.tex:82-92`,
`appendix.tex:443-452`): for time-varying approximate Hessians `H t` and parameters `ρ_seq t` with
uniform lower bound `0 < ρ ≤ ρ_seq t` and contraction-rate floor `0 < β_min ≤ β_t ≤ 1`, `T` steps
of Algorithm 2 satisfy
`φ (x_T) - φ xStar - 3 ℓ σ^2 / (ρ α^2) ≤ exp (-T β_min) * max (φ x₀ - φ xStar - C) 0`. -/
theorem cor_main1_telescope {d ℓ : ℕ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (S : ℕ → Matrix (Fin d) (Fin ℓ) ℝ)
    (ρ_seq η : ℕ → ℝ) {σ k α ρ β_min : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hρ : 0 < ρ) (hβ_min : 0 < β_min) (T : ℕ)
    (hρ_le : ∀ t < T, ρ ≤ ρ_seq t)
    (hβ_bounds : ∀ t < T,
      β_min ≤ (ρ_seq t / 4) * (‖precondMat (H t) A‖ + ((H t)⁻¹ * A).trace / k)⁻¹ ∧
        (ρ_seq t / 4) * (‖precondMat (H t) A‖ + ((H t)⁻¹ * A).trace / k)⁻¹ ≤ 1)
    (hsteps : ∀ t < T,
      φ (hessianZoIter f H S α η x₀ (t + 1)) - φ xStar -
          3 * (ℓ : ℝ) * σ ^ 2 / (ρ_seq t * α ^ 2) ≤
        (1 - (ρ_seq t / 4) * (‖precondMat (H t) A‖ + ((H t)⁻¹ * A).trace / k)⁻¹) *
          (φ (hessianZoIter f H S α η x₀ t) - φ xStar -
            3 * (ℓ : ℝ) * σ ^ 2 / (ρ_seq t * α ^ 2))) :
    φ (hessianZoIter f H S α η x₀ T) - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (ρ * α ^ 2) ≤
      Real.exp (-(T : ℝ) * β_min) *
        max (φ x₀ - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (ρ * α ^ 2)) 0 :=
  (le_max_left _ _).trans
    (cor_main1_telescope_max H S ρ_seq η hρ hβ_min T hρ_le hβ_bounds hsteps)

/-- **Deterministic iteration-complexity guarantee for Corollary `cor:main1`**
(`Sec4_Hessian_Aware.tex:82-92`, `appendix.tex:443-458`): if `0 < ε` and
`(T : ℝ) ≥ β_min⁻¹ * Real.log (max (φ x₀ - φ xStar - C) ε / ε)`, then `T` contracting steps of
Algorithm 2 achieve `φ (x_T) - φ xStar ≤ ε + 3 ℓ σ^2 / (ρ α^2)`. -/
theorem cor_main1_iter_bound {d ℓ : ℕ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (S : ℕ → Matrix (Fin d) (Fin ℓ) ℝ)
    (ρ_seq η : ℕ → ℝ) {σ k α ρ β_min ε : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hρ : 0 < ρ) (hβ_min : 0 < β_min) (hε : 0 < ε) (T : ℕ)
    (hρ_le : ∀ t < T, ρ ≤ ρ_seq t)
    (hβ_bounds : ∀ t < T,
      β_min ≤ (ρ_seq t / 4) * (‖precondMat (H t) A‖ + ((H t)⁻¹ * A).trace / k)⁻¹ ∧
        (ρ_seq t / 4) * (‖precondMat (H t) A‖ + ((H t)⁻¹ * A).trace / k)⁻¹ ≤ 1)
    (hT_ge : β_min⁻¹ * Real.log
      (max (φ x₀ - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (ρ * α ^ 2)) ε / ε) ≤ (T : ℝ))
    (hsteps : ∀ t < T,
      φ (hessianZoIter f H S α η x₀ (t + 1)) - φ xStar -
          3 * (ℓ : ℝ) * σ ^ 2 / (ρ_seq t * α ^ 2) ≤
        (1 - (ρ_seq t / 4) * (‖precondMat (H t) A‖ + ((H t)⁻¹ * A).trace / k)⁻¹) *
          (φ (hessianZoIter f H S α η x₀ t) - φ xStar -
            3 * (ℓ : ℝ) * σ ^ 2 / (ρ_seq t * α ^ 2))) :
    φ (hessianZoIter f H S α η x₀ T) - φ xStar ≤
      ε + 3 * (ℓ : ℝ) * σ ^ 2 / (ρ * α ^ 2) := by
  set C : ℝ := 3 * (ℓ : ℝ) * σ ^ 2 / (ρ * α ^ 2)
  set M : ℝ := max (φ x₀ - φ xStar - C) ε
  have hM_pos : 0 < M := lt_of_lt_of_le hε (le_max_right _ _)
  have htel := cor_main1_telescope H S ρ_seq η hρ hβ_min T hρ_le hβ_bounds hsteps
  have hTβ : Real.log (M / ε) ≤ (T : ℝ) * β_min := by
    have hmul := mul_le_mul_of_nonneg_right hT_ge hβ_min.le
    have hcancel : (β_min⁻¹ * Real.log (M / ε)) * β_min = Real.log (M / ε) := by
      field_simp [hβ_min.ne']
    linarith
  have hexp_le : Real.exp (-(T : ℝ) * β_min) ≤ ε / M := by
    have hneg : -(T : ℝ) * β_min ≤ Real.log (ε / M) := by
      rw [Real.log_div hM_pos.ne' hε.ne'] at hTβ
      rw [Real.log_div hε.ne' hM_pos.ne']
      linarith
    calc Real.exp (-(T : ℝ) * β_min)
        ≤ Real.exp (Real.log (ε / M)) := Real.exp_le_exp.mpr hneg
      _ = ε / M := Real.exp_log (div_pos hε hM_pos)
  have hmax_le : max (φ x₀ - φ xStar - C) 0 ≤ M := max_le_max_left _ hε.le
  have hprod : Real.exp (-(T : ℝ) * β_min) * max (φ x₀ - φ xStar - C) 0 ≤ ε := by
    calc Real.exp (-(T : ℝ) * β_min) * max (φ x₀ - φ xStar - C) 0
        ≤ Real.exp (-(T : ℝ) * β_min) * M :=
          mul_le_mul_of_nonneg_left hmax_le (Real.exp_pos _).le
      _ ≤ (ε / M) * M := mul_le_mul_of_nonneg_right hexp_le hM_pos.le
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  linarith

/-- The `L2Operator` norm on `Matrix (Fin d) (Fin d) ℝ` is measurable. -/
private lemma measurable_l2OpNorm_matrix_h {d : ℕ} :
    Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ‖M‖) := by
  let L : (Fin d → Fin d → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of M)
      map_add' := fun M N ↦ by
        ext x i
        change (Matrix.toEuclideanLin (Matrix.of (M + N)) x).ofLp i =
          (Matrix.toEuclideanLin (Matrix.of M) x).ofLp i +
            (Matrix.toEuclideanLin (Matrix.of N) x).ofLp i
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M ↦ by
        ext x i
        change (Matrix.toEuclideanLin (Matrix.of (c • M)) x).ofLp i =
          c * (Matrix.toEuclideanLin (Matrix.of M) x).ofLp i
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum] }
  have hcont : Continuous (fun M : Fin d → Fin d → ℝ ↦ ‖L M‖) :=
    continuous_norm.comp L.continuous_of_finiteDimensional
  let e : (Fin d → Fin d → ℝ) ≃ᵐ Matrix (Fin d) (Fin d) ℝ :=
    Matrix.ofMeasurableEquiv (Fin d) (Fin d) ℝ
  have heq : (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ‖M‖) =
      (fun M : Fin d → Fin d → ℝ ↦ ‖L M‖) ∘ e.symm := by
    funext M
    simp only [Function.comp_apply, Matrix.l2_opNorm_def]
    congr 1
  rw [heq]
  exact hcont.measurable.comp e.symm.measurable

/-- Entrywise matrix product of measurable matrix-valued maps is measurable. -/
private lemma measurable_matrix_mul_h {Ω : Type*} [MeasurableSpace Ω] {m n p : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {B : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω * B ω) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦ (hA.eval_matrix).mul (hB.eval_matrix)

/-- Transpose of a measurable matrix-valued map is measurable. -/
private lemma measurable_matrix_transpose_h {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) :
    Measurable (fun ω ↦ (A ω)ᵀ) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ hA.eval_matrix

/-- Difference of two measurable matrix-valued maps is measurable. -/
private lemma measurable_matrix_sub_h {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {A B : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω - B ω) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ (hA.eval_matrix).sub (hB.eval_matrix)

/-- Measurability of `colVec` composed with a measurable matrix-valued map. -/
private lemma measurable_colVec_h {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ} (hS : Measurable S) (i : Fin ℓ) :
    Measurable (fun ω ↦ colVec (S ω) i) := by
  have hpi : Measurable (fun ω (j : Fin d) ↦ S ω j i) := by
    rw [measurable_pi_iff]
    intro j
    exact hS.eval_matrix
  have hcomp : Measurable (fun ω ↦ WithLp.toLp 2 (fun j : Fin d ↦ S ω j i)) :=
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp hpi
  simpa [colVec_def] using hcomp

/-- Measurability of `rankOneMat hd` composed with a measurable vector-valued map. -/
private lemma measurable_rankOneMat_h {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 0 < d)
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hv : Measurable v) :
    Measurable (fun ω ↦ rankOneMat hd (v ω)) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [rankOneMat_apply]
  split_ifs
  · exact (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp hv)
  · exact measurable_const

/-- Measurability of `frobNormSq` composed with a measurable matrix-valued map. -/
private lemma measurable_frobNormSq_h {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {M : Ω → Matrix (Fin m) (Fin n) ℝ} (hM : Measurable M) :
    Measurable (fun ω ↦ frobNormSq (M ω)) := by
  simp_rw [frobNormSq_def]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦
    Finset.measurable_sum Finset.univ fun _ _ ↦ (hM.eval_matrix).pow_const 2

/-- Continuity of `gradient φ` for a convex quadratic function `φ`. -/
private lemma continuous_gradient_of_isConvexQuadratic {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {A : Matrix (Fin d) (Fin d) ℝ} {L : ℝ}
    (hquad : IsConvexQuadratic φ A L) : Continuous (gradient φ) := by
  have hA_sym : Aᵀ = A := (isConvexQuadratic_iff.mp hquad).2.1.isHermitian
  have hquad_exp := (isConvexQuadratic_iff.mp hquad).2.2.2.2
  have haff (x : EuclideanSpace ℝ (Fin d)) :
      gradient φ x = gradient φ 0 + A.toEuclideanLin x := by
    apply ext_inner_right ℝ
    intro v
    have h1 := hquad_exp x (x + v)
    have h2 := hquad_exp 0 (x + v)
    have h3 := hquad_exp 0 x
    simp only [add_sub_cancel_left, sub_zero] at h1 h2 h3
    have hexpand : matrixEnergyNormSq A (x + v) =
        matrixEnergyNormSq A x + 2 * ⟪A.toEuclideanLin x, v⟫ + matrixEnergyNormSq A v := by
      simp only [matrixEnergyNormSq_def, map_add, inner_add_left, inner_add_right]
      have hsym : ⟪x, A.toEuclideanLin v⟫ = ⟪A.toEuclideanLin x, v⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, Matrix.toLpLin_apply]
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_sym,
          dotProduct_comm]
      rw [hsym, real_inner_comm v (A.toEuclideanLin x)]
      ring
    rw [inner_add_right] at h2
    rw [inner_add_left]
    linarith
  have heq : gradient φ = fun x ↦ gradient φ 0 + A.toEuclideanLin x := funext haff
  rw [heq]
  exact continuous_const.add A.toEuclideanLin.continuous_of_finiteDimensional

/-- Measurability of the `t`-th iterate `hessianZoIter` on the product space `Fin T → Ω`. -/
private lemma measurable_hessianZoIter_pi {Ω : Type*} [MeasurableSpace Ω] {d ℓ T : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ)
    {S : Fin T → Ω → Matrix (Fin d) (Fin ℓ) ℝ} (hSm : ∀ i, Measurable (S i))
    (α : ℝ) (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ t : ℕ, Measurable (fun ω : Fin T → Ω ↦
      hessianZoIter f H (fun s ↦ if h : s < T then S ⟨s, h⟩ (ω ⟨s, h⟩) else 0) α η x₀ t)
  | 0 => by
      simp only [hessianZoIter_zero]
      exact measurable_const
  | t + 1 => by
      have hxt := measurable_hessianZoIter_pi hf H hSm α η x₀ t
      simp only [hessianZoIter_succ]
      have hSt : Measurable (fun ω : Fin T → Ω ↦
          if h : t < T then S ⟨t, h⟩ (ω ⟨t, h⟩) else (0 : Matrix (Fin d) (Fin ℓ) ℝ)) := by
        split_ifs with h
        · exact (hSm ⟨t, h⟩).comp (measurable_pi_apply (⟨t, h⟩ : Fin T))
        · exact measurable_const
      have hPSt : Measurable (fun ω : Fin T → Ω ↦
          (CFC.sqrt (H t))⁻¹ *
            (if h : t < T then S ⟨t, h⟩ (ω ⟨t, h⟩) else (0 : Matrix (Fin d) (Fin ℓ) ℝ))) :=
        measurable_matrix_mul_h measurable_const hSt
      have hgrad : Measurable (fun ω : Fin T → Ω ↦
          hessianZoGradEst f (H t)
            (if h : t < T then S ⟨t, h⟩ (ω ⟨t, h⟩) else 0) α
            (hessianZoIter f H (fun s ↦ if h : s < T then S ⟨s, h⟩ (ω ⟨s, h⟩) else 0)
              α η x₀ t)) := by
        simp_rw [hessianZoGradEst_eq_zoGradEst, zoGradEst_def]
        refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
        have hcol := measurable_colVec_h hPSt i
        have hp : Measurable (fun ω : Fin T → Ω ↦
            f (hessianZoIter f H (fun s ↦ if h : s < T then S ⟨s, h⟩ (ω ⟨s, h⟩) else 0)
              α η x₀ t + α • colVec ((CFC.sqrt (H t))⁻¹ *
                (if h : t < T then S ⟨t, h⟩ (ω ⟨t, h⟩) else 0)) i)) :=
          hf.comp (hxt.add (hcol.const_smul α))
        have hm : Measurable (fun ω : Fin T → Ω ↦
            f (hessianZoIter f H (fun s ↦ if h : s < T then S ⟨s, h⟩ (ω ⟨s, h⟩) else 0)
              α η x₀ t - α • colVec ((CFC.sqrt (H t))⁻¹ *
                (if h : t < T then S ⟨t, h⟩ (ω ⟨t, h⟩) else 0)) i)) :=
          hf.comp (hxt.sub (hcol.const_smul α))
        exact ((hp.sub hm).div_const (2 * α)).smul hcol
      exact hxt.sub (hgrad.const_smul (η t))

/-- The `t`-th iterate `hessianZoIter` depends only on the sketching matrices at steps `s < t`. -/
private lemma hessianZoIter_congr_lt {d ℓ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (H : ℕ → Matrix (Fin d) (Fin d) ℝ)
    {S₁ S₂ : ℕ → Matrix (Fin d) (Fin ℓ) ℝ} (α : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ t : ℕ, (∀ s < t, S₁ s = S₂ s) →
      hessianZoIter f H S₁ α η x₀ t = hessianZoIter f H S₂ α η x₀ t
  | 0, _ => by simp only [hessianZoIter_zero]
  | t + 1, h => by
      have hih := hessianZoIter_congr_lt f H α η x₀ t fun s hs ↦ h s (Nat.lt_succ_of_lt hs)
      simp only [hessianZoIter_succ, hih, h t (Nat.lt_succ_self t)]

/-- **High-probability `T`-step bound for Corollary `cor:main1`**
(`Sec4_Hessian_Aware.tex:82-92`, `appendix.tex:443-458`):
for `T > 0` independent `(1/4, k, δ / (2 * T))`-oblivious sketching matrices on `Measure.pi μm`,
with probability at least `1 - δ`, Algorithm 2 achieves
`φ (x_T) - φ xStar ≤ ε + 3 ℓ σ^2 / (ρ α^2)`. -/
theorem cor_main1_high_prob {Ω : Type*} [MeasurableSpace Ω] {d ℓ T : ℕ}
    (μm : Fin T → Measure Ω) [∀ t, IsProbabilityMeasure (μm t)]
    {S : Fin T → Ω → Matrix (Fin d) (Fin ℓ) ℝ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (ρ_seq η : ℕ → ℝ)
    {L σ k δ α ρ β_min ε : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hT : 0 < T) (hf : Measurable f) (hSm : ∀ t, Measurable (S t))
    (hS : ∀ t, IsObliviousSketch (μm t) (S t) (1 / 4) k (δ / (2 * (T : ℝ))))
    (hquad : IsConvexQuadratic φ A L) (hnoise : IsBoundedNoise f φ σ)
    (hd : 0 < d) (hA : A.PosDef) (hmin : IsMinOn φ Set.univ xStar)
    (hα : α ≠ 0) (hε : 0 < ε) (hρ : 0 < ρ) (hβ_min : 0 < β_min)
    (hH : ∀ t < T, (H t).PosDef)
    (hρ_le : ∀ t < T, ρ ≤ ρ_seq t)
    (hpreceq : ∀ t < T, (A - ρ_seq t • H t).PosSemidef)
    (hη : ∀ t < T, η t = (5 * ‖precondMat (H t) A‖ + ((H t)⁻¹ * A).trace / k)⁻¹)
    (hβ_le : ∀ t < T,
      β_min ≤ (ρ_seq t / 4) * (‖precondMat (H t) A‖ + ((H t)⁻¹ * A).trace / k)⁻¹)
    (hT_ge : β_min⁻¹ * Real.log
      (max (φ x₀ - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (ρ * α ^ 2)) ε / ε) ≤ (T : ℝ)) :
    1 - δ ≤
      (Measure.pi μm).real {ω : Fin T → Ω |
        φ (hessianZoIter f H (fun s ↦ if h : s < T then S ⟨s, h⟩ (ω ⟨s, h⟩) else 0)
            α η x₀ T) - φ xStar ≤
          ε + 3 * (ℓ : ℝ) * σ ^ 2 / (ρ * α ^ 2)} := by
  cases T with
  | zero => exact absurd hT (Nat.lt_irrefl 0)
  | succ n =>
    have hT_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hk1 : 1 ≤ k := (isObliviousSketch_iff.mp (hS 0)).2.2.1
    have hk : 0 < k := lt_of_lt_of_le zero_lt_one hk1
    let Sseq : (Fin (n + 1) → Ω) → ℕ → Matrix (Fin d) (Fin ℓ) ℝ :=
      fun ω s ↦ if h : s < n + 1 then S ⟨s, h⟩ (ω ⟨s, h⟩) else 0
    let xIter : ℕ → (Fin (n + 1) → Ω) → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ hessianZoIter f H (Sseq ω) α η x₀ t
    let Mt : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ := fun t ↦ precondMat (H t.val) A
    let gHt : Fin (n + 1) → (Fin (n + 1) → Ω) → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ (CFC.sqrt (H t.val))⁻¹.toEuclideanLin (gradient φ (xIter t.val ω))
    let goodStep : Fin (n + 1) → Set (Fin (n + 1) → Ω) := fun t ↦
      {ω | ‖(CFC.sqrt (Mt t))ᵀ * S t (ω t) * (S t (ω t))ᵀ * CFC.sqrt (Mt t) -
            (CFC.sqrt (Mt t))ᵀ * CFC.sqrt (Mt t)‖ ≤
          (1 / 4 : ℝ) * (‖CFC.sqrt (Mt t)‖ ^ 2 + frobNormSq (CFC.sqrt (Mt t)) / k) ∧
        ‖(rankOneMat hd (gHt t ω))ᵀ * S t (ω t) * (S t (ω t))ᵀ *
            rankOneMat hd (gHt t ω) -
            (rankOneMat hd (gHt t ω))ᵀ * rankOneMat hd (gHt t ω)‖ ≤
          (1 / 4 : ℝ) * (‖rankOneMat hd (gHt t ω)‖ ^ 2 +
            frobNormSq (rankOneMat hd (gHt t ω)) / k)}
    have hgrad_cont : Continuous (gradient φ) := continuous_gradient_of_isConvexQuadratic hquad
    have hgood_meas (t : Fin (n + 1)) : MeasurableSet (goodStep t) := by
      have hSt : Measurable (fun ω : Fin (n + 1) → Ω ↦ S t (ω t)) :=
        (hSm t).comp (measurable_pi_apply t)
      have hm1 : MeasurableSet
          {ω : Fin (n + 1) → Ω |
            ‖(CFC.sqrt (Mt t))ᵀ * S t (ω t) * (S t (ω t))ᵀ * CFC.sqrt (Mt t) -
                (CFC.sqrt (Mt t))ᵀ * CFC.sqrt (Mt t)‖ ≤
              (1 / 4 : ℝ) * (‖CFC.sqrt (Mt t)‖ ^ 2 + frobNormSq (CFC.sqrt (Mt t)) / k)} :=
        measurableSet_obliviousSketch_event hSt (CFC.sqrt (Mt t)) _
      have hxt : Measurable (xIter t.val) :=
        measurable_hessianZoIter_pi hf H hSm α η x₀ t.val
      have hgHt : Measurable (gHt t) :=
        ((CFC.sqrt (H t.val))⁻¹.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
          hgrad_cont.measurable).comp hxt
      have hR : Measurable (fun ω : Fin (n + 1) → Ω ↦ rankOneMat hd (gHt t ω)) :=
        measurable_rankOneMat_h hd hgHt
      have hRT : Measurable (fun ω ↦ (rankOneMat hd (gHt t ω))ᵀ) :=
        measurable_matrix_transpose_h hR
      have hlhs : Measurable (fun ω ↦
          ‖(rankOneMat hd (gHt t ω))ᵀ * S t (ω t) * (S t (ω t))ᵀ *
              rankOneMat hd (gHt t ω) -
            (rankOneMat hd (gHt t ω))ᵀ * rankOneMat hd (gHt t ω)‖) :=
        measurable_l2OpNorm_matrix_h.comp <|
          measurable_matrix_sub_h
            (measurable_matrix_mul_h
              (measurable_matrix_mul_h (measurable_matrix_mul_h hRT hSt)
                (measurable_matrix_transpose_h hSt)) hR)
            (measurable_matrix_mul_h hRT hR)
      have hrhs : Measurable (fun ω ↦
          (1 / 4 : ℝ) * (‖rankOneMat hd (gHt t ω)‖ ^ 2 +
            frobNormSq (rankOneMat hd (gHt t ω)) / k)) :=
        measurable_const.mul
          (((measurable_l2OpNorm_matrix_h.comp hR).pow_const 2).add
            ((measurable_frobNormSq_h hR).div_const k))
      exact hm1.inter (measurableSet_le hlhs hrhs)
    have hgood_prob (t : Fin (n + 1)) :
        1 - δ / ((n + 1 : ℕ) : ℝ) ≤ (Measure.pi μm).real (goodStep t) := by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) t
      have hmp := measurePreserving_piFinSuccAbove μm t
      have hne : Nonempty Ω := Measure.nonempty_of_neZero (μm t)
      obtain ⟨u₀⟩ := hne
      let P_rest : Measure (Fin n → Ω) := Measure.pi (fun j : Fin n ↦ μm (t.succAbove j))
      have hpre_meas : MeasurableSet (e.symm ⁻¹' goodStep t) :=
        e.symm.measurable (hgood_meas t)
      have hmeas_eq : (Measure.pi μm) (goodStep t) =
          ∫⁻ y : Fin n → Ω,
            μm t ((fun u : Ω ↦ (u, y)) ⁻¹' (e.symm ⁻¹' goodStep t)) ∂P_rest := by
        have h1 : (Measure.pi μm) (goodStep t) =
            ((μm t).prod P_rest) (e.symm ⁻¹' goodStep t) := by
          have := hmp.symm.measure_preimage (hgood_meas t).nullMeasurableSet
          simpa [P_rest, e] using this.symm
        rw [h1, Measure.prod_apply_symm hpre_meas]
      have hslice_ge (y : Fin n → Ω) :
          ENNReal.ofReal (1 - δ / ((n + 1 : ℕ) : ℝ)) ≤
            μm t ((fun u : Ω ↦ (u, y)) ⁻¹' (e.symm ⁻¹' goodStep t)) := by
        set g_fix : EuclideanSpace ℝ (Fin d) := gHt t (e.symm (u₀, y))
        have hg_indep (u : Ω) : gHt t (e.symm (u, y)) = g_fix := by
          dsimp only [g_fix, gHt]
          congr 2
          refine hessianZoIter_congr_lt f H α η x₀ t.val fun s hs ↦ ?_
          have hsT : s < n + 1 := lt_trans hs t.isLt
          have hne_idx : (⟨s, hsT⟩ : Fin (n + 1)) ≠ t := by
            intro heq
            have : s = t.val := congr_arg Fin.val heq
            omega
          simp only [Sseq, hsT, ↓reduceDIte]
          congr 1
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne_idx
          rw [← hj]
          simp [e]
        have hslice_eq :
            ((fun u : Ω ↦ (u, y)) ⁻¹' (e.symm ⁻¹' goodStep t)) =
              {u : Ω | ‖(CFC.sqrt (Mt t))ᵀ * S t u * (S t u)ᵀ * CFC.sqrt (Mt t) -
                  (CFC.sqrt (Mt t))ᵀ * CFC.sqrt (Mt t)‖ ≤
                (1 / 4 : ℝ) * (‖CFC.sqrt (Mt t)‖ ^ 2 + frobNormSq (CFC.sqrt (Mt t)) / k)} ∩
              {u : Ω | ‖(rankOneMat hd g_fix)ᵀ * S t u * (S t u)ᵀ * rankOneMat hd g_fix -
                  (rankOneMat hd g_fix)ᵀ * rankOneMat hd g_fix‖ ≤
                (1 / 4 : ℝ) * (‖rankOneMat hd g_fix‖ ^ 2 +
                  frobNormSq (rankOneMat hd g_fix) / k)} := by
          ext u
          have ht_val : e.symm (u, y) t = u := by simp [e]
          simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, goodStep, ht_val,
            hg_indep u]
        rw [hslice_eq]
        have h1 := (isObliviousSketch_iff.mp (hS t)).2.2.2.2 (CFC.sqrt (Mt t))
        have h2 := (isObliviousSketch_iff.mp (hS t)).2.2.2.2 (rankOneMat hd g_fix)
        have hm2 : MeasurableSet
            {u : Ω | ‖(rankOneMat hd g_fix)ᵀ * S t u * (S t u)ᵀ * rankOneMat hd g_fix -
                (rankOneMat hd g_fix)ᵀ * rankOneMat hd g_fix‖ ≤
              (1 / 4 : ℝ) * (‖rankOneMat hd g_fix‖ ^ 2 +
                frobNormSq (rankOneMat hd g_fix) / k)} :=
          measurableSet_obliviousSketch_event (hSm t) (rankOneMat hd g_fix) _
        have hinter := measureReal_inter_ge hm2 h1 h2
        have hsum : δ / (2 * ((n + 1 : ℕ) : ℝ)) + δ / (2 * ((n + 1 : ℕ) : ℝ)) =
            δ / ((n + 1 : ℕ) : ℝ) := by
          field_simp [hT_pos.ne']; ring
        rw [hsum] at hinter
        calc ENNReal.ofReal (1 - δ / ((n + 1 : ℕ) : ℝ))
            ≤ ENNReal.ofReal ((μm t).real _) := ENNReal.ofReal_le_ofReal hinter
          _ = μm t _ := by
              rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hint_ge :
          ENNReal.ofReal (1 - δ / ((n + 1 : ℕ) : ℝ)) ≤ (Measure.pi μm) (goodStep t) := by
        rw [hmeas_eq]
        calc ENNReal.ofReal (1 - δ / ((n + 1 : ℕ) : ℝ))
            = ∫⁻ _y : Fin n → Ω, ENNReal.ofReal (1 - δ / ((n + 1 : ℕ) : ℝ)) ∂P_rest := by
                rw [lintegral_const, measure_univ, mul_one]
          _ ≤ ∫⁻ y : Fin n → Ω,
                μm t ((fun u : Ω ↦ (u, y)) ⁻¹' (e.symm ⁻¹' goodStep t)) ∂P_rest :=
                lintegral_mono hslice_ge
      by_cases hnonneg : 0 ≤ 1 - δ / ((n + 1 : ℕ) : ℝ)
      · rw [Measure.real, ← ENNReal.toReal_ofReal hnonneg]
        exact ENNReal.toReal_mono (measure_ne_top _ _) hint_ge
      · linarith [measureReal_nonneg (μ := Measure.pi μm) (s := goodStep t)]
    have hall := measureReal_iInter_ge (P := Measure.pi μm) hgood_meas hgood_prob
    have hsum_δ : ∑ _t : Fin (n + 1), δ / ((n + 1 : ℕ) : ℝ) = δ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hT_pos.ne']
    rw [hsum_δ] at hall
    refine hall.trans (measureReal_mono ?_)
    intro ω hω
    simp only [Set.mem_iInter] at hω
    have hβ_bounds (t : ℕ) (ht : t < n + 1) :
        β_min ≤ (ρ_seq t / 4) * (‖precondMat (H t) A‖ + ((H t)⁻¹ * A).trace / k)⁻¹ ∧
          (ρ_seq t / 4) * (‖precondMat (H t) A‖ + ((H t)⁻¹ * A).trace / k)⁻¹ ≤ 1 := by
      have hρt_pos : 0 < ρ_seq t := lt_of_lt_of_le hρ (hρ_le t ht)
      exact ⟨hβ_le t ht,
        (hessian_contraction_rate_bounds hd (hH t ht) hA hρt_pos (hpreceq t ht) hk).2⟩
    refine cor_main1_iter_bound H (Sseq ω) ρ_seq η hρ hβ_min hε (n + 1) hρ_le hβ_bounds hT_ge
      fun t ht ↦ ?_
    obtain ⟨hω1, hω2⟩ := hω ⟨t, ht⟩
    have hMt_pd : (precondMat (H t) A).PosDef := posDef_precondMat (hH t ht) hA
    have hmat := opNorm_sketch_posSemidef_le_of_event hMt_pd.posSemidef hω1
    have hcoeff : ((1 / 4 : ℝ) + 1) * ‖precondMat (H t) A‖ +
        (1 / 4 : ℝ) * (precondMat (H t) A).trace / k =
        5 * ‖precondMat (H t) A‖ / 4 + ((H t)⁻¹ * A).trace / (4 * k) := by
      rw [trace_precondMat_eq (hH t ht) A]
      ring
    rw [hcoeff] at hmat
    have hgrad := sketch_vec_norm_sq_sharp_lower_of_event hd (gHt ⟨t, ht⟩ ω)
      (S ⟨t, ht⟩ (ω ⟨t, ht⟩)) hω2
    have hρt_pos : 0 < ρ_seq t := lt_of_lt_of_le hρ (hρ_le t ht)
    have hstep := thm_main1_step_of_events hquad hnoise hd hA (hH t ht) hρt_pos
      (hpreceq t ht) hmin hk1 hα (hη t ht) (S ⟨t, ht⟩ (ω ⟨t, ht⟩)) (xIter t ω) hmat hgrad
    have hSt : Sseq ω t = S ⟨t, ht⟩ (ω ⟨t, ht⟩) := by simp only [Sseq, ht, ↓reduceDIte]
    rw [hessianZoIter_succ, hSt]
    exact hstep

/-- **Explicit iteration and query complexity bounds matching Eqs. `eq:TTT` and `eq:QQ`** of
Corollary `cor:main1` (`Sec4_Hessian_Aware.tex:82-92`, `appendix.tex:453-463`):
for `T > 0`, positive definite `A` and `H t` (`t < T`), `ρ_seq t > 0`, and sketch dimension
`(ℓ : ℝ) ≤ c * (k + Real.log ((T : ℝ) / δ))` with `Real.log ((T : ℝ) / δ) < k`,
the iteration threshold
`T₀ = max_{t < T} (ρ_t⁻¹ * (4 ‖H_t^{-1/2} A H_t^{-1/2}‖ + 4 tr(H_t⁻¹ A) / k)) * log (Δ₀ / ε)`
and query complexity `Q₀ = T₀ * ℓ` satisfy
`T₀ ≤ max_{t < T} (ρ_t⁻¹ * (4 ‖H_t^{-1/2} A H_t^{-1/2}‖ + 8 c tr(H_t⁻¹ A) / ℓ)) * log (Δ₀ / ε)`
and
`Q₀ ≤ max_{t < T} (ρ_t⁻¹ * (4 ℓ ‖H_t^{-1/2} A H_t^{-1/2}‖ + 8 c tr(H_t⁻¹ A))) * log (Δ₀ / ε)`. -/
theorem cor_main1_complexity_bounds {d ℓ T : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (ρ_seq : ℕ → ℝ)
    {k c δ Δ₀ ε : ℝ}
    (hT : 0 < T) (hA : A.PosDef) (hH : ∀ t : Fin T, (H t.val).PosDef)
    (hρ : ∀ t : Fin T, 0 < ρ_seq t.val) (hk : 0 < k) (hc : 0 < c) (hℓ : 0 < ℓ)
    (hlog_nonneg : 0 ≤ Real.log (Δ₀ / ε))
    (hℓ_bound : (ℓ : ℝ) ≤ c * (k + Real.log ((T : ℝ) / δ)))
    (hk_gt : Real.log ((T : ℝ) / δ) < k) :
    let hne : (Finset.univ : Finset (Fin T)).Nonempty :=
      ⟨⟨0, hT⟩, Finset.mem_univ _⟩
    let T₀ :=
      (Finset.univ.sup' hne fun t : Fin T ↦
        (ρ_seq t.val)⁻¹ * (4 * ‖precondMat (H t.val) A‖ + 4 * ((H t.val)⁻¹ * A).trace / k)) *
        Real.log (Δ₀ / ε)
    T₀ ≤
        (Finset.univ.sup' hne fun t : Fin T ↦
          (ρ_seq t.val)⁻¹ *
            (4 * ‖precondMat (H t.val) A‖ + 8 * c * ((H t.val)⁻¹ * A).trace / (ℓ : ℝ))) *
          Real.log (Δ₀ / ε) ∧
      T₀ * (ℓ : ℝ) ≤
        (Finset.univ.sup' hne fun t : Fin T ↦
          (ρ_seq t.val)⁻¹ *
            (4 * (ℓ : ℝ) * ‖precondMat (H t.val) A‖ + 8 * c * ((H t.val)⁻¹ * A).trace)) *
          Real.log (Δ₀ / ε) := by
  intro hne T₀
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hℓ_le_2ck : (ℓ : ℝ) ≤ 2 * c * k := by nlinarith
  have hinv_k : k⁻¹ ≤ 2 * c / (ℓ : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hk hℓ_pos]
    linarith
  have hterm_le (t : Fin T) :
      (ρ_seq t.val)⁻¹ * (4 * ‖precondMat (H t.val) A‖ + 4 * ((H t.val)⁻¹ * A).trace / k) ≤
        (ρ_seq t.val)⁻¹ *
          (4 * ‖precondMat (H t.val) A‖ + 8 * c * ((H t.val)⁻¹ * A).trace / (ℓ : ℝ)) := by
    have htr : 0 ≤ ((H t.val)⁻¹ * A).trace := by
      rw [← trace_precondMat_eq (hH t) A]
      exact (posDef_precondMat (hH t) hA).posSemidef.trace_nonneg
    have htr_div :
        4 * ((H t.val)⁻¹ * A).trace / k ≤ 8 * c * ((H t.val)⁻¹ * A).trace / (ℓ : ℝ) := by
      calc 4 * ((H t.val)⁻¹ * A).trace / k
          = 4 * ((H t.val)⁻¹ * A).trace * k⁻¹ := by ring
        _ ≤ 4 * ((H t.val)⁻¹ * A).trace * (2 * c / (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_k (by positivity)
        _ = 8 * c * ((H t.val)⁻¹ * A).trace / (ℓ : ℝ) := by ring
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (hρ t).le)
  have hsup_le :
      (Finset.univ.sup' hne fun t : Fin T ↦
        (ρ_seq t.val)⁻¹ * (4 * ‖precondMat (H t.val) A‖ + 4 * ((H t.val)⁻¹ * A).trace / k)) ≤
      (Finset.univ.sup' hne fun t : Fin T ↦
        (ρ_seq t.val)⁻¹ *
          (4 * ‖precondMat (H t.val) A‖ + 8 * c * ((H t.val)⁻¹ * A).trace / (ℓ : ℝ))) :=
    Finset.sup'_le hne _ fun t ht ↦
      (hterm_le t).trans
        (Finset.le_sup' (f := fun s : Fin T ↦
          (ρ_seq s.val)⁻¹ *
            (4 * ‖precondMat (H s.val) A‖ + 8 * c * ((H s.val)⁻¹ * A).trace / (ℓ : ℝ))) ht)
  have hT₀_le :
      T₀ ≤
        (Finset.univ.sup' hne fun t : Fin T ↦
          (ρ_seq t.val)⁻¹ *
            (4 * ‖precondMat (H t.val) A‖ + 8 * c * ((H t.val)⁻¹ * A).trace / (ℓ : ℝ))) *
          Real.log (Δ₀ / ε) :=
    mul_le_mul_of_nonneg_right hsup_le hlog_nonneg
  refine ⟨hT₀_le, ?_⟩
  have hsup_mul :
      (Finset.univ.sup' hne fun t : Fin T ↦
          (ρ_seq t.val)⁻¹ *
            (4 * ‖precondMat (H t.val) A‖ + 8 * c * ((H t.val)⁻¹ * A).trace / (ℓ : ℝ))) *
        (ℓ : ℝ) ≤
      (Finset.univ.sup' hne fun t : Fin T ↦
        (ρ_seq t.val)⁻¹ *
          (4 * (ℓ : ℝ) * ‖precondMat (H t.val) A‖ + 8 * c * ((H t.val)⁻¹ * A).trace)) := by
    have hle :
        (Finset.univ.sup' hne fun t : Fin T ↦
          (ρ_seq t.val)⁻¹ *
            (4 * ‖precondMat (H t.val) A‖ + 8 * c * ((H t.val)⁻¹ * A).trace / (ℓ : ℝ))) ≤
        (Finset.univ.sup' hne fun t : Fin T ↦
          (ρ_seq t.val)⁻¹ *
            (4 * (ℓ : ℝ) * ‖precondMat (H t.val) A‖ + 8 * c * ((H t.val)⁻¹ * A).trace)) /
          (ℓ : ℝ) := by
      refine Finset.sup'_le hne _ fun t ht ↦ ?_
      rw [le_div_iff₀ hℓ_pos]
      have heq :
          ((ρ_seq t.val)⁻¹ *
            (4 * ‖precondMat (H t.val) A‖ + 8 * c * ((H t.val)⁻¹ * A).trace / (ℓ : ℝ))) *
            (ℓ : ℝ) =
          (ρ_seq t.val)⁻¹ *
            (4 * (ℓ : ℝ) * ‖precondMat (H t.val) A‖ + 8 * c * ((H t.val)⁻¹ * A).trace) := by
        field_simp [hℓ_pos.ne']
      rw [heq]
      exact Finset.le_sup' (f := fun s : Fin T ↦
        (ρ_seq s.val)⁻¹ *
          (4 * (ℓ : ℝ) * ‖precondMat (H s.val) A‖ + 8 * c * ((H s.val)⁻¹ * A).trace)) ht
    exact (le_div_iff₀ hℓ_pos).mp hle
  calc T₀ * (ℓ : ℝ)
      ≤ ((Finset.univ.sup' hne fun t : Fin T ↦
          (ρ_seq t.val)⁻¹ *
            (4 * ‖precondMat (H t.val) A‖ + 8 * c * ((H t.val)⁻¹ * A).trace / (ℓ : ℝ))) *
          Real.log (Δ₀ / ε)) * (ℓ : ℝ) :=
        mul_le_mul_of_nonneg_right hT₀_le hℓ_pos.le
    _ = ((Finset.univ.sup' hne fun t : Fin T ↦
          (ρ_seq t.val)⁻¹ *
            (4 * ‖precondMat (H t.val) A‖ + 8 * c * ((H t.val)⁻¹ * A).trace / (ℓ : ℝ))) *
          (ℓ : ℝ)) * Real.log (Δ₀ / ε) := by ring
    _ ≤ (Finset.univ.sup' hne fun t : Fin T ↦
          (ρ_seq t.val)⁻¹ *
            (4 * (ℓ : ℝ) * ‖precondMat (H t.val) A‖ + 8 * c * ((H t.val)⁻¹ * A).trace)) *
          Real.log (Δ₀ / ε) :=
        mul_le_mul_of_nonneg_right hsup_mul hlog_nonneg

end

end Papers.arxiv_2510_10945
