module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Juhwan Lee,
   Jungwoo Lee, Jung-Bin Kim, Wonjae Shin, H. Vincent Poor, "Rate-Matching Framework for
   RSMA-Enabled Multibeam LEO Satellite Communications", arXiv:2502.05535 (v1),
   https://arxiv.org/abs/2502.05535v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_05535/README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Phase Perturbation Covariance Matrices and Expectations for RSMA LEO SATCOM

This module formalizes the imperfect channel phase-perturbation model, covariance matrices,
positive-semidefiniteness guarantees, quadratic-form expansions, and i.i.d. Gaussian phase
expectations for rate-splitting multiple access (RSMA) multibeam low Earth orbit (LEO) satellite
communications.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry` or custom axioms.

## Main declarations

* `Papers.arxiv_2502_05535.phaseErrorVec`, `Papers.arxiv_2502_05535.hadamardVec`,
  `Papers.arxiv_2502_05535.channelVector`: unit-modulus complex phase-perturbation vectors,
  vector Hadamard product, and perturbed satellite-to-user channel vectors.
* `Papers.arxiv_2502_05535.feedbackCovMatrix`, `Papers.arxiv_2502_05535.estimationCovMatrix`:
  second-order correlation matrices for channel feedback errors and channel estimation errors.
* `Papers.arxiv_2502_05535.outerProdMatrix`,
  `Papers.arxiv_2502_05535.effectiveFeedbackMatrix`,
  `Papers.arxiv_2502_05535.effectiveEstimationMatrix`,
  `Papers.arxiv_2502_05535.effectiveSelfInterfMatrix`, `Papers.arxiv_2502_05535.quadForm`:
  channel outer-product matrices, Hadamard-weighted effective covariance matrices, and Hermitian
  quadratic forms.
* `Papers.arxiv_2502_05535.posSemidef_feedbackCovMatrix`,
  `Papers.arxiv_2502_05535.posSemidef_estimationCovMatrix`,
  `Papers.arxiv_2502_05535.posSemidef_effectiveFeedbackMatrix`,
  `Papers.arxiv_2502_05535.posSemidef_effectiveEstimationMatrix`,
  `Papers.arxiv_2502_05535.posSemidef_effectiveSelfInterfMatrix`: positive semidefiniteness of
  the phase covariance matrices and their Schur products with the channel outer-product matrix.
* `Papers.arxiv_2502_05535.quadForm_effectiveFeedbackMatrix_eq`,
  `Papers.arxiv_2502_05535.quadForm_effectiveEstimationMatrix_eq`,
  `Papers.arxiv_2502_05535.quadForm_effectiveSelfInterfMatrix_eq`,
  `Papers.arxiv_2502_05535.quadForm_effectiveFeedbackMatrix_nonneg`,
  `Papers.arxiv_2502_05535.quadForm_effectiveSelfInterfMatrix_nonneg`,
  `Papers.arxiv_2502_05535.quadForm_effectiveFeedbackMatrix_self_pos`: explicit nonnegative
  decompositions and positivity of the effective quadratic forms.
* `Papers.arxiv_2502_05535.estimationCovMatrix_zero`,
  `Papers.arxiv_2502_05535.effectiveSelfInterfMatrix_zero_right`,
  `Papers.arxiv_2502_05535.quadForm_effectiveSelfInterfMatrix_zero_right`,
  `Papers.arxiv_2502_05535.feedbackCovMatrix_zero`,
  `Papers.arxiv_2502_05535.quadForm_effectiveFeedbackMatrix_zero`: specializations under perfect
  CSIR and perfect CSIT/CSIR.
* `Papers.arxiv_2502_05535.iidGaussianPhaseMeasure`,
  `Papers.arxiv_2502_05535.integral_phaseErrorVec_outer`,
  `Papers.arxiv_2502_05535.integral_phaseErrorVec_sub_one_outer`,
  `Papers.arxiv_2502_05535.integral_sq_inner_feedback`,
  `Papers.arxiv_2502_05535.integral_sq_inner_feedback_estimation`: i.i.d. zero-mean Gaussian
  product-measure expectations establishing the exact covariance matrices and ergodic quadratic-form
  identities.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2502.05535v1`):
* Section II-B: `phaseErrorVec`, `hadamardVec`, `channelVector`.
* Section II-C (`\label{RSC_Eq}`, `\label{Derv_1}`–`\label{Derv_8}`, Remark 1):
  `feedbackCovMatrix`, `estimationCovMatrix`, `outerProdMatrix`, `effectiveFeedbackMatrix`,
  `effectiveEstimationMatrix`, `effectiveSelfInterfMatrix`, `quadForm`,
  `integral_sq_inner_feedback`, `integral_sq_inner_feedback_estimation`, and the zero-variance
  specializations.
* Section III (Lemma 1): `posSemidef_effectiveFeedbackMatrix`,
  `posSemidef_effectiveEstimationMatrix`.
* Appendix A (`\label{APPENB1}`–`\label{APPENB7}`): `iidGaussianPhaseMeasure`,
  `integral_phaseErrorVec_outer`, `integral_phaseErrorVec_sub_one_outer`,
  `posSemidef_feedbackCovMatrix`, `posSemidef_estimationCovMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix ProbabilityTheory MeasureTheory
open scoped ComplexOrder ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2502_05535

/-! ### Channel Vectors, Covariance Matrices, and Quadratic Forms -/

/-- Unit-modulus complex phase-perturbation vector `m ↦ exp (I * θ m)` in `EuclideanSpace ℂ ι`. -/
noncomputable def phaseErrorVec {ι : Type*} (θ : ι → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun m ↦ Complex.exp (Complex.I * (θ m : ℂ))

/-- Definitional unfolding lemma for `phaseErrorVec`. -/
theorem phaseErrorVec_def {ι : Type*} (θ : ι → ℝ) :
    phaseErrorVec θ = WithLp.toLp 2 fun m ↦ Complex.exp (Complex.I * (θ m : ℂ)) :=
  rfl

/-- Coordinate evaluation of `phaseErrorVec`. -/
@[simp, grind =]
theorem phaseErrorVec_apply {ι : Type*} (θ : ι → ℝ) (m : ι) :
    phaseErrorVec θ m = Complex.exp (Complex.I * (θ m : ℂ)) :=
  rfl

/-- Entrywise Hadamard product of two vectors in `EuclideanSpace ℂ ι`. -/
def hadamardVec {ι : Type*} (u v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun m ↦ u.ofLp m * v.ofLp m

/-- Definitional unfolding lemma for `hadamardVec`. -/
theorem hadamardVec_def {ι : Type*} (u v : EuclideanSpace ℂ ι) :
    hadamardVec u v = WithLp.toLp 2 fun m ↦ u.ofLp m * v.ofLp m :=
  rfl

/-- Coordinate evaluation of `hadamardVec`. -/
@[simp, grind =]
theorem hadamardVec_apply {ι : Type*} (u v : EuclideanSpace ℂ ι) (m : ι) :
    hadamardVec u v m = u.ofLp m * v.ofLp m :=
  rfl

/-- Satellite-to-user channel vector under feedback phase error `θfb` and estimation phase error
`θce`, given by `hHat ⊙ phaseErrorVec θfb ⊙ phaseErrorVec θce`. -/
noncomputable def channelVector {ι : Type*} (hHat : EuclideanSpace ℂ ι) (θfb θce : ι → ℝ) :
    EuclideanSpace ℂ ι :=
  hadamardVec (hadamardVec hHat (phaseErrorVec θfb)) (phaseErrorVec θce)

/-- Definitional unfolding lemma for `channelVector`. -/
theorem channelVector_def {ι : Type*} (hHat : EuclideanSpace ℂ ι) (θfb θce : ι → ℝ) :
    channelVector hHat θfb θce =
      hadamardVec (hadamardVec hHat (phaseErrorVec θfb)) (phaseErrorVec θce) :=
  rfl

/-- Coordinate evaluation of `channelVector`. -/
@[simp, grind =]
theorem channelVector_apply {ι : Type*} (hHat : EuclideanSpace ℂ ι) (θfb θce : ι → ℝ) (m : ι) :
    channelVector hHat θfb θce m =
      hHat.ofLp m * Complex.exp (Complex.I * (θfb m : ℂ)) *
        Complex.exp (Complex.I * (θce m : ℂ)) :=
  rfl

/-- Decomposition of `channelVector` into the user's partially known channel `hHat ⊙ e_fb` plus
the receiver estimation-error perturbation `hHat ⊙ e_fb ⊙ (e_ce - 1)`. -/
theorem channelVector_eq_add {ι : Type*} (hHat : EuclideanSpace ℂ ι) (θfb θce : ι → ℝ) :
    channelVector hHat θfb θce =
      hadamardVec hHat (phaseErrorVec θfb) +
        hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
          (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)) := by
  ext m
  simp only [PiLp.add_apply, PiLp.sub_apply, channelVector_apply, hadamardVec_apply,
    phaseErrorVec_apply, Pi.one_apply]
  ring

/-- Under zero phase perturbations, `channelVector hHat 0 0` reduces to `hHat`. -/
@[simp, grind =]
theorem channelVector_zero_zero {ι : Type*} (hHat : EuclideanSpace ℂ ι) :
    channelVector hHat 0 0 = hHat := by
  ext m
  simp

/-- Second-order correlation matrix `exp (-δfb^2) • 1_{ι×ι} + (1 - exp (-δfb^2)) • I` of the
i.i.d. Gaussian feedback phase-perturbation vector. -/
noncomputable def feedbackCovMatrix (ι : Type*) [DecidableEq ι] (δfb : ℝ) :
    Matrix ι ι ℂ :=
  (Real.exp (-δfb ^ 2) : ℂ) • Matrix.of (fun _ _ : ι ↦ (1 : ℂ)) +
    ((1 - Real.exp (-δfb ^ 2) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)

/-- Definitional unfolding lemma for `feedbackCovMatrix`. -/
theorem feedbackCovMatrix_def (ι : Type*) [DecidableEq ι] (δfb : ℝ) :
    feedbackCovMatrix ι δfb =
      (Real.exp (-δfb ^ 2) : ℂ) • Matrix.of (fun _ _ : ι ↦ (1 : ℂ)) +
        ((1 - Real.exp (-δfb ^ 2) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) :=
  rfl

/-- Entrywise evaluation of `feedbackCovMatrix`. -/
@[simp, grind =]
theorem feedbackCovMatrix_apply {ι : Type*} [DecidableEq ι] (δfb : ℝ) (m n : ι) :
    feedbackCovMatrix ι δfb m n =
      (Real.exp (-δfb ^ 2) : ℂ) +
        if m = n then 1 - (Real.exp (-δfb ^ 2) : ℂ) else 0 := by
  simp [feedbackCovMatrix_def, Matrix.one_apply]

/-- Second-order correlation matrix
`(1 - exp (-δce^2 / 2))^2 • 1_{ι×ι} + (1 - exp (-δce^2)) • I` of the centered estimation
phase-perturbation vector `e_ce - 1`. -/
noncomputable def estimationCovMatrix (ι : Type*) [DecidableEq ι] (δce : ℝ) :
    Matrix ι ι ℂ :=
  (((1 - Real.exp (-δce ^ 2 / 2)) ^ 2 : ℝ) : ℂ) • Matrix.of (fun _ _ : ι ↦ (1 : ℂ)) +
    ((1 - Real.exp (-δce ^ 2) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)

/-- Definitional unfolding lemma for `estimationCovMatrix`. -/
theorem estimationCovMatrix_def (ι : Type*) [DecidableEq ι] (δce : ℝ) :
    estimationCovMatrix ι δce =
      (((1 - Real.exp (-δce ^ 2 / 2)) ^ 2 : ℝ) : ℂ) • Matrix.of (fun _ _ : ι ↦ (1 : ℂ)) +
        ((1 - Real.exp (-δce ^ 2) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) :=
  rfl

/-- Entrywise evaluation of `estimationCovMatrix`. -/
@[simp, grind =]
theorem estimationCovMatrix_apply {ι : Type*} [DecidableEq ι] (δce : ℝ) (m n : ι) :
    estimationCovMatrix ι δce m n =
      (1 - (Real.exp (-δce ^ 2 / 2) : ℂ)) ^ 2 +
        if m = n then 1 - (Real.exp (-δce ^ 2) : ℂ) else 0 := by
  simp [estimationCovMatrix_def, Matrix.one_apply]

/-- Rank-one Hermitian outer-product matrix `h * hᴴ` of a vector `h` in `EuclideanSpace ℂ ι`. -/
def outerProdMatrix {ι : Type*} (h : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.vecMulVec h.ofLp (star h.ofLp)

/-- Definitional unfolding lemma for `outerProdMatrix`. -/
theorem outerProdMatrix_def {ι : Type*} (h : EuclideanSpace ℂ ι) :
    outerProdMatrix h = Matrix.vecMulVec h.ofLp (star h.ofLp) :=
  rfl

/-- Entrywise evaluation of `outerProdMatrix`. -/
@[simp, grind =]
theorem outerProdMatrix_apply {ι : Type*} (h : EuclideanSpace ℂ ι) (m n : ι) :
    outerProdMatrix h m n = h.ofLp m * star (h.ofLp n) :=
  rfl

/-- Effective channel covariance matrix `outerProdMatrix hHat ⊙ feedbackCovMatrix ι δfb`
appearing in desired and inter-stream signal powers. -/
noncomputable def effectiveFeedbackMatrix {ι : Type*} [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δfb : ℝ) : Matrix ι ι ℂ :=
  outerProdMatrix hHat ⊙ feedbackCovMatrix ι δfb

/-- Definitional unfolding lemma for `effectiveFeedbackMatrix`. -/
theorem effectiveFeedbackMatrix_def {ι : Type*} [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δfb : ℝ) :
    effectiveFeedbackMatrix hHat δfb = outerProdMatrix hHat ⊙ feedbackCovMatrix ι δfb :=
  rfl

/-- Entrywise evaluation of `effectiveFeedbackMatrix`. -/
@[simp, grind =]
theorem effectiveFeedbackMatrix_apply {ι : Type*} [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δfb : ℝ) (m n : ι) :
    effectiveFeedbackMatrix hHat δfb m n =
      hHat.ofLp m * star (hHat.ofLp n) *
        ((Real.exp (-δfb ^ 2) : ℂ) +
          if m = n then 1 - (Real.exp (-δfb ^ 2) : ℂ) else 0) := by
  simp [effectiveFeedbackMatrix_def]

/-- Effective channel estimation-error matrix `outerProdMatrix hHat ⊙ estimationCovMatrix ι δce`. -/
noncomputable def effectiveEstimationMatrix {ι : Type*} [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δce : ℝ) : Matrix ι ι ℂ :=
  outerProdMatrix hHat ⊙ estimationCovMatrix ι δce

/-- Definitional unfolding lemma for `effectiveEstimationMatrix`. -/
theorem effectiveEstimationMatrix_def {ι : Type*} [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δce : ℝ) :
    effectiveEstimationMatrix hHat δce = outerProdMatrix hHat ⊙ estimationCovMatrix ι δce :=
  rfl

/-- Entrywise evaluation of `effectiveEstimationMatrix`. -/
@[simp, grind =]
theorem effectiveEstimationMatrix_apply {ι : Type*} [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δce : ℝ) (m n : ι) :
    effectiveEstimationMatrix hHat δce m n =
      hHat.ofLp m * star (hHat.ofLp n) *
        ((1 - (Real.exp (-δce ^ 2 / 2) : ℂ)) ^ 2 +
          if m = n then 1 - (Real.exp (-δce ^ 2) : ℂ) else 0) := by
  simp [effectiveEstimationMatrix_def]

/-- Effective residual self-interference matrix
`outerProdMatrix hHat ⊙ feedbackCovMatrix ι δfb ⊙ estimationCovMatrix ι δce`. -/
noncomputable def effectiveSelfInterfMatrix {ι : Type*} [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) : Matrix ι ι ℂ :=
  outerProdMatrix hHat ⊙ feedbackCovMatrix ι δfb ⊙ estimationCovMatrix ι δce

/-- Definitional unfolding lemma for `effectiveSelfInterfMatrix`. -/
theorem effectiveSelfInterfMatrix_def {ι : Type*} [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) :
    effectiveSelfInterfMatrix hHat δfb δce =
      outerProdMatrix hHat ⊙ feedbackCovMatrix ι δfb ⊙ estimationCovMatrix ι δce :=
  rfl

/-- Entrywise evaluation of `effectiveSelfInterfMatrix`. -/
@[simp, grind =]
theorem effectiveSelfInterfMatrix_apply {ι : Type*} [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (m n : ι) :
    effectiveSelfInterfMatrix hHat δfb δce m n =
      hHat.ofLp m * star (hHat.ofLp n) *
        ((Real.exp (-δfb ^ 2) : ℂ) +
          if m = n then 1 - (Real.exp (-δfb ^ 2) : ℂ) else 0) *
        ((1 - (Real.exp (-δce ^ 2 / 2) : ℂ)) ^ 2 +
          if m = n then 1 - (Real.exp (-δce ^ 2) : ℂ) else 0) := by
  simp [effectiveSelfInterfMatrix_def, mul_assoc]

/-- Real part of the complex quadratic form `pᴴ M p` for a matrix `M : Matrix ι ι ℂ` and vector
`p : EuclideanSpace ℂ ι`. -/
def quadForm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (p : EuclideanSpace ℂ ι) : ℝ :=
  (star p.ofLp ⬝ᵥ M.mulVec p.ofLp).re

/-- Definitional unfolding lemma for `quadForm`. -/
theorem quadForm_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (p : EuclideanSpace ℂ ι) :
    quadForm M p = (star p.ofLp ⬝ᵥ M.mulVec p.ofLp).re :=
  rfl

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, RCLike.conj_mul]
  norm_cast

/-- Quadratic form of the zero matrix vanishes. -/
@[simp, grind =]
theorem quadForm_zero {ι : Type*} [Fintype ι] (p : EuclideanSpace ℂ ι) :
    quadForm (0 : Matrix ι ι ℂ) p = 0 := by
  simp [quadForm_def]

/-- Quadratic form evaluated at the zero vector vanishes. -/
@[simp, grind =]
theorem quadForm_vec_zero {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    quadForm M (0 : EuclideanSpace ℂ ι) = 0 := by
  simp [quadForm_def]

/-- Additivity of `quadForm` in its matrix argument. -/
@[simp, grind =]
theorem quadForm_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (p : EuclideanSpace ℂ ι) :
    quadForm (A + B) p = quadForm A p + quadForm B p := by
  simp [quadForm_def, add_mulVec, dotProduct_add]

/-- Real scalar homogeneity of `quadForm` in its matrix argument. -/
@[simp, grind =]
theorem quadForm_smul_real {ι : Type*} [Fintype ι] (r : ℝ) (M : Matrix ι ι ℂ)
    (p : EuclideanSpace ℂ ι) :
    quadForm (r • M) p = r * quadForm M p := by
  rw [← Complex.coe_smul]
  simp [quadForm_def, smul_mulVec, dotProduct_smul]

/-- Quadratic form of a rank-one outer-product matrix `outerProdMatrix h` equals
`‖⟪h, p⟫_ℂ‖ ^ 2`. -/
@[simp, grind =]
theorem quadForm_outerProdMatrix {ι : Type*} [Fintype ι] (h p : EuclideanSpace ℂ ι) :
    quadForm (outerProdMatrix h) p = ‖⟪h, p⟫_ℂ‖ ^ 2 := by
  rw [quadForm_def]
  have hdot : star p.ofLp ⬝ᵥ (outerProdMatrix h).mulVec p.ofLp =
      star ⟪h, p⟫_ℂ * ⟪h, p⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Matrix.mulVec, outerProdMatrix_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hdot, star_mul_self_eq_norm_sq, Complex.ofReal_re]

/-- Quadratic form of the identity matrix equals `‖p‖ ^ 2`. -/
@[simp, grind =]
theorem quadForm_one {ι : Type*} [Fintype ι] [DecidableEq ι] (p : EuclideanSpace ℂ ι) :
    quadForm (1 : Matrix ι ι ℂ) p = ‖p‖ ^ 2 := by
  rw [quadForm_def, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, one_mulVec, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]

/-! ### Positive Semidefiniteness and Quadratic Form Expansions -/

private lemma posSemidef_smul_const_one {ι : Type*} {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) • Matrix.of (fun _ _ : ι ↦ (1 : ℂ))).PosSemidef := by
  have heq : (r : ℂ) • Matrix.of (fun _ _ : ι ↦ (1 : ℂ)) = fun _ _ : ι ↦ (r : ℂ) := by
    ext
    simp
  rw [heq]
  exact TauCeti.posSemidef_const_of_nonneg (Complex.zero_le_real.mpr hr)

/-- The rank-one outer-product matrix `outerProdMatrix h` is positive semidefinite. -/
theorem posSemidef_outerProdMatrix {ι : Type*} (h : EuclideanSpace ℂ ι) :
    (outerProdMatrix h).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star h.ofLp

/-- The feedback phase-perturbation correlation matrix `feedbackCovMatrix ι δfb` is positive
semidefinite for all real `δfb`. -/
theorem posSemidef_feedbackCovMatrix (ι : Type*) [Finite ι] [DecidableEq ι] (δfb : ℝ) :
    (feedbackCovMatrix ι δfb).PosSemidef := by
  cases nonempty_fintype ι
  rw [feedbackCovMatrix_def]
  have h1 : 0 ≤ Real.exp (-δfb ^ 2) := Real.exp_nonneg _
  have h2 : 0 ≤ 1 - Real.exp (-δfb ^ 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg δfb)))
  exact (posSemidef_smul_const_one h1).add
    (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr h2))

/-- The estimation phase-perturbation correlation matrix `estimationCovMatrix ι δce` is positive
semidefinite for all real `δce`. -/
theorem posSemidef_estimationCovMatrix (ι : Type*) [Finite ι] [DecidableEq ι] (δce : ℝ) :
    (estimationCovMatrix ι δce).PosSemidef := by
  cases nonempty_fintype ι
  rw [estimationCovMatrix_def]
  have h1 : 0 ≤ (1 - Real.exp (-δce ^ 2 / 2)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 1 - Real.exp (-δce ^ 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg δce)))
  exact (posSemidef_smul_const_one h1).add
    (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr h2))

/-- The effective feedback covariance matrix `effectiveFeedbackMatrix hHat δfb` is positive
semidefinite. -/
theorem posSemidef_effectiveFeedbackMatrix {ι : Type*} [Finite ι] [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δfb : ℝ) :
    (effectiveFeedbackMatrix hHat δfb).PosSemidef :=
  (posSemidef_outerProdMatrix hHat).hadamard (posSemidef_feedbackCovMatrix ι δfb)

/-- The effective estimation covariance matrix `effectiveEstimationMatrix hHat δce` is positive
semidefinite. -/
theorem posSemidef_effectiveEstimationMatrix {ι : Type*} [Finite ι] [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δce : ℝ) :
    (effectiveEstimationMatrix hHat δce).PosSemidef :=
  (posSemidef_outerProdMatrix hHat).hadamard (posSemidef_estimationCovMatrix ι δce)

/-- The effective self-interference covariance matrix `effectiveSelfInterfMatrix hHat δfb δce` is
positive semidefinite. -/
theorem posSemidef_effectiveSelfInterfMatrix {ι : Type*} [Finite ι] [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) :
    (effectiveSelfInterfMatrix hHat δfb δce).PosSemidef :=
  (posSemidef_effectiveFeedbackMatrix hHat δfb).hadamard (posSemidef_estimationCovMatrix ι δce)

private lemma hadamard_const_one_right {ι : Type*} (M : Matrix ι ι ℂ) :
    M ⊙ Matrix.of (fun _ _ : ι ↦ (1 : ℂ)) = M := by
  ext m n
  simp

private lemma quadForm_outerProd_hadamard_const_add_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hHat p : EuclideanSpace ℂ ι) (a b : ℝ) :
    quadForm (outerProdMatrix hHat ⊙
        ((a : ℂ) • Matrix.of (fun _ _ : ι ↦ (1 : ℂ)) + (b : ℂ) • (1 : Matrix ι ι ℂ))) p =
      a * ‖⟪hHat, p⟫_ℂ‖ ^ 2 + b * ∑ m : ι, ‖hHat.ofLp m‖ ^ 2 * ‖p.ofLp m‖ ^ 2 := by
  have hmat :
      outerProdMatrix hHat ⊙
          ((a : ℂ) • Matrix.of (fun _ _ : ι ↦ (1 : ℂ)) + (b : ℂ) • (1 : Matrix ι ι ℂ)) =
        (a : ℂ) • outerProdMatrix hHat +
          (b : ℂ) • Matrix.diagonal (fun m : ι ↦ ((‖hHat.ofLp m‖ ^ 2 : ℝ) : ℂ)) := by
    ext m n
    by_cases hmn : m = n
    · subst hmn
      simp only [Matrix.hadamard_apply, outerProdMatrix_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.diagonal_apply_eq]
      rw [mul_comm (hHat.ofLp m), star_mul_self_eq_norm_sq]
      ring
    · simp only [Matrix.hadamard_apply, outerProdMatrix_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply_ne hmn, smul_eq_mul, mul_one,
        mul_zero, add_zero, Matrix.diagonal, Matrix.of_apply, hmn, ↓reduceIte]
      ring
  simp only [Complex.coe_smul] at hmat ⊢
  rw [hmat, quadForm_add, quadForm_smul_real, quadForm_smul_real, quadForm_outerProdMatrix]
  congr 2
  rw [quadForm_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmul : star (p.ofLp m) * (((‖hHat.ofLp m‖ ^ 2 : ℝ) : ℂ) * p.ofLp m) =
      ((‖hHat.ofLp m‖ ^ 2 * ‖p.ofLp m‖ ^ 2 : ℝ) : ℂ) := by
    calc
      star (p.ofLp m) * (((‖hHat.ofLp m‖ ^ 2 : ℝ) : ℂ) * p.ofLp m) =
          ((‖hHat.ofLp m‖ ^ 2 : ℝ) : ℂ) * (star (p.ofLp m) * p.ofLp m) := by ring
      _ = ((‖hHat.ofLp m‖ ^ 2 : ℝ) : ℂ) * ((‖p.ofLp m‖ ^ 2 : ℝ) : ℂ) := by
          rw [star_mul_self_eq_norm_sq]
      _ = ((‖hHat.ofLp m‖ ^ 2 * ‖p.ofLp m‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hmul, Complex.ofReal_re]

/-- Explicit nonnegative decomposition of `quadForm (effectiveFeedbackMatrix hHat δfb) p` into
aligned beam power `‖⟪hHat, p⟫_ℂ‖ ^ 2` and entrywise power `∑ m, ‖hHat m‖ ^ 2 * ‖p m‖ ^ 2`. -/
theorem quadForm_effectiveFeedbackMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δfb : ℝ) (p : EuclideanSpace ℂ ι) :
    quadForm (effectiveFeedbackMatrix hHat δfb) p =
      Real.exp (-δfb ^ 2) * ‖⟪hHat, p⟫_ℂ‖ ^ 2 +
        (1 - Real.exp (-δfb ^ 2)) * ∑ m : ι, ‖hHat.ofLp m‖ ^ 2 * ‖p.ofLp m‖ ^ 2 := by
  rw [effectiveFeedbackMatrix_def, feedbackCovMatrix_def]
  exact quadForm_outerProd_hadamard_const_add_one hHat p
    (Real.exp (-δfb ^ 2)) (1 - Real.exp (-δfb ^ 2))

/-- Explicit nonnegative decomposition of `quadForm (effectiveEstimationMatrix hHat δce) p`. -/
theorem quadForm_effectiveEstimationMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δce : ℝ) (p : EuclideanSpace ℂ ι) :
    quadForm (effectiveEstimationMatrix hHat δce) p =
      (1 - Real.exp (-δce ^ 2 / 2)) ^ 2 * ‖⟪hHat, p⟫_ℂ‖ ^ 2 +
        (1 - Real.exp (-δce ^ 2)) * ∑ m : ι, ‖hHat.ofLp m‖ ^ 2 * ‖p.ofLp m‖ ^ 2 := by
  rw [effectiveEstimationMatrix_def, estimationCovMatrix_def]
  exact quadForm_outerProd_hadamard_const_add_one hHat p
    ((1 - Real.exp (-δce ^ 2 / 2)) ^ 2) (1 - Real.exp (-δce ^ 2))

/-- Explicit nonnegative decomposition of `quadForm (effectiveSelfInterfMatrix hHat δfb δce) p`. -/
theorem quadForm_effectiveSelfInterfMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (p : EuclideanSpace ℂ ι) :
    quadForm (effectiveSelfInterfMatrix hHat δfb δce) p =
      Real.exp (-δfb ^ 2) * (1 - Real.exp (-δce ^ 2 / 2)) ^ 2 * ‖⟪hHat, p⟫_ℂ‖ ^ 2 +
        ((1 - Real.exp (-δfb ^ 2)) * (1 - Real.exp (-δce ^ 2 / 2)) ^ 2 +
          (1 - Real.exp (-δce ^ 2))) * ∑ m : ι, ‖hHat.ofLp m‖ ^ 2 * ‖p.ofLp m‖ ^ 2 := by
  have hcov :
      feedbackCovMatrix ι δfb ⊙ estimationCovMatrix ι δce =
        ((Real.exp (-δfb ^ 2) * (1 - Real.exp (-δce ^ 2 / 2)) ^ 2 : ℝ) : ℂ) •
            Matrix.of (fun _ _ : ι ↦ (1 : ℂ)) +
          (((1 - Real.exp (-δfb ^ 2)) * (1 - Real.exp (-δce ^ 2 / 2)) ^ 2 +
              (1 - Real.exp (-δce ^ 2)) : ℝ) : ℂ) •
            (1 : Matrix ι ι ℂ) := by
    ext m n
    by_cases hmn : m = n
    · simp [hmn]
      ring
    · simp [hmn]
  rw [effectiveSelfInterfMatrix_def, Matrix.hadamard_assoc, hcov]
  exact quadForm_outerProd_hadamard_const_add_one hHat p
    (Real.exp (-δfb ^ 2) * (1 - Real.exp (-δce ^ 2 / 2)) ^ 2)
    ((1 - Real.exp (-δfb ^ 2)) * (1 - Real.exp (-δce ^ 2 / 2)) ^ 2 + (1 - Real.exp (-δce ^ 2)))

/-- Nonnegativity of `quadForm (effectiveFeedbackMatrix hHat δfb) p`. -/
theorem quadForm_effectiveFeedbackMatrix_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δfb : ℝ) (p : EuclideanSpace ℂ ι) :
    0 ≤ quadForm (effectiveFeedbackMatrix hHat δfb) p := by
  rw [quadForm_effectiveFeedbackMatrix_eq]
  have h1 : 0 ≤ 1 - Real.exp (-δfb ^ 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg δfb)))
  positivity

/-- Nonnegativity of `quadForm (effectiveSelfInterfMatrix hHat δfb δce) p`. -/
theorem quadForm_effectiveSelfInterfMatrix_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (p : EuclideanSpace ℂ ι) :
    0 ≤ quadForm (effectiveSelfInterfMatrix hHat δfb δce) p := by
  rw [quadForm_effectiveSelfInterfMatrix_eq]
  have h1 : 0 ≤ 1 - Real.exp (-δfb ^ 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg δfb)))
  have h2 : 0 ≤ 1 - Real.exp (-δce ^ 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg δce)))
  positivity

/-- Strict positivity of `quadForm (effectiveFeedbackMatrix hHat δfb) hHat` for any nonzero
channel estimate `hHat ≠ 0`. -/
theorem quadForm_effectiveFeedbackMatrix_self_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {hHat : EuclideanSpace ℂ ι} (hh : hHat ≠ 0) (δfb : ℝ) :
    0 < quadForm (effectiveFeedbackMatrix hHat δfb) hHat := by
  rw [quadForm_effectiveFeedbackMatrix_eq]
  have hnorm : 0 < ‖hHat‖ := norm_pos_iff.mpr hh
  have hinner : 0 < ‖⟪hHat, hHat⟫_ℂ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [hnorm]
  have hexp_pos : 0 < Real.exp (-δfb ^ 2) := Real.exp_pos _
  have h1 : 0 ≤ 1 - Real.exp (-δfb ^ 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg δfb)))
  have hsum : 0 ≤ ∑ m : ι, ‖hHat.ofLp m‖ ^ 2 * ‖hHat.ofLp m‖ ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  exact add_pos_of_pos_of_nonneg (mul_pos hexp_pos hinner) (mul_nonneg h1 hsum)

/-! ### Zero-Variance Specializations (Perfect CSIR and Perfect CSIT/CSIR) -/

/-- Under perfect CSIR (`δce = 0`), the estimation-error covariance matrix vanishes. -/
@[simp, grind =]
theorem estimationCovMatrix_zero (ι : Type*) [DecidableEq ι] :
    estimationCovMatrix ι 0 = 0 := by
  ext m n
  simp

/-- Under perfect CSIR (`δce = 0`), the effective residual self-interference matrix vanishes. -/
@[simp, grind =]
theorem effectiveSelfInterfMatrix_zero_right {ι : Type*} [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δfb : ℝ) :
    effectiveSelfInterfMatrix hHat δfb 0 = 0 := by
  rw [effectiveSelfInterfMatrix_def, estimationCovMatrix_zero, Matrix.hadamard_zero]

/-- Under perfect CSIR (`δce = 0`), the residual self-interference quadratic form vanishes. -/
theorem quadForm_effectiveSelfInterfMatrix_zero_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δfb : ℝ) (p : EuclideanSpace ℂ ι) :
    quadForm (effectiveSelfInterfMatrix hHat δfb 0) p = 0 := by
  rw [effectiveSelfInterfMatrix_zero_right, quadForm_zero]

/-- Under perfect CSIT (`δfb = 0`), the feedback-error covariance matrix equals the all-ones
matrix. -/
@[simp, grind =]
theorem feedbackCovMatrix_zero (ι : Type*) [DecidableEq ι] :
    feedbackCovMatrix ι 0 = Matrix.of (fun _ _ : ι ↦ (1 : ℂ)) := by
  ext m n
  simp

/-- Under perfect CSIT (`δfb = 0`), `quadForm (effectiveFeedbackMatrix hHat 0) p` reduces to
`‖⟪hHat, p⟫_ℂ‖ ^ 2`. -/
@[simp, grind =]
theorem quadForm_effectiveFeedbackMatrix_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (p : EuclideanSpace ℂ ι) :
    quadForm (effectiveFeedbackMatrix hHat 0) p = ‖⟪hHat, p⟫_ℂ‖ ^ 2 := by
  rw [effectiveFeedbackMatrix_def, feedbackCovMatrix_zero, hadamard_const_one_right,
    quadForm_outerProdMatrix]

/-! ### Gaussian Product-Measure Expectations -/

/-- Product probability measure on `ι → ℝ` of i.i.d. centered real Gaussian variables with
standard deviation `δ`. -/
noncomputable def iidGaussianPhaseMeasure (ι : Type*) [Fintype ι] (δ : NNReal) :
    Measure (ι → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 (δ ^ 2))

/-- Definitional unfolding lemma for `iidGaussianPhaseMeasure`. -/
theorem iidGaussianPhaseMeasure_def (ι : Type*) [Fintype ι] (δ : NNReal) :
    iidGaussianPhaseMeasure ι δ =
      MeasureTheory.Measure.pi (fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 (δ ^ 2)) :=
  rfl

/-- Zero-variance specialization of `iidGaussianPhaseMeasure` to a product of Dirac measures at
`0`. -/
@[simp, grind =]
theorem iidGaussianPhaseMeasure_zero (ι : Type*) [Fintype ι] :
    iidGaussianPhaseMeasure ι 0 =
      MeasureTheory.Measure.pi (fun _ : ι ↦ MeasureTheory.Measure.dirac 0) := by
  simp [iidGaussianPhaseMeasure_def]

noncomputable instance instIsProbabilityMeasureIidGaussianPhaseMeasure
    (ι : Type*) [Fintype ι] (δ : NNReal) :
    MeasureTheory.IsProbabilityMeasure (iidGaussianPhaseMeasure ι δ) := by
  rw [iidGaussianPhaseMeasure_def]
  infer_instance

private lemma integral_exp_I_mul_gaussianReal (δ : NNReal) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) ∂ProbabilityTheory.gaussianReal 0 (δ ^ 2) =
      Complex.exp (-(δ : ℂ) ^ 2 / 2) := by
  have hcf := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := δ ^ 2) (1 : ℝ)
  rw [MeasureTheory.charFun_apply_real] at hcf
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    one_pow, mul_one, NNReal.coe_pow, Complex.ofReal_pow] at hcf
  rw [← neg_div] at hcf
  simpa only [mul_comm Complex.I _] using hcf

private lemma integral_star_exp_I_mul_gaussianReal (δ : NNReal) :
    ∫ x : ℝ, star (Complex.exp (Complex.I * (x : ℂ)))
        ∂ProbabilityTheory.gaussianReal 0 (δ ^ 2) =
      Complex.exp (-(δ : ℂ) ^ 2 / 2) := by
  have hcf := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := δ ^ 2) (-1 : ℝ)
  rw [MeasureTheory.charFun_apply_real] at hcf
  simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul,
    zero_sub, neg_sq, one_pow, mul_one, NNReal.coe_pow, Complex.ofReal_pow] at hcf
  rw [← neg_div] at hcf
  rw [← hcf]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [RCLike.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring_nf

private lemma norm_phaseErrorVec_apply {ι : Type*} (θ : ι → ℝ) (m : ι) :
    ‖phaseErrorVec θ m‖ = 1 := by
  rw [phaseErrorVec_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (θ m)

private lemma integrable_phaseErrorVec_apply {ι : Type*} [Fintype ι] (δ : NNReal) (m : ι) :
    MeasureTheory.Integrable (fun θ : ι → ℝ ↦ phaseErrorVec θ m)
      (iidGaussianPhaseMeasure ι δ) := by
  refine MeasureTheory.Integrable.of_bound ?_ 1 (ae_of_all _ fun θ ↦ ?_)
  · refine Measurable.aestronglyMeasurable ?_
    simp only [phaseErrorVec_apply]
    fun_prop
  · rw [norm_phaseErrorVec_apply]

private lemma integrable_star_phaseErrorVec_apply {ι : Type*} [Fintype ι] (δ : NNReal) (n : ι) :
    MeasureTheory.Integrable (fun θ : ι → ℝ ↦ star (phaseErrorVec θ n))
      (iidGaussianPhaseMeasure ι δ) := by
  refine MeasureTheory.Integrable.of_bound ?_ 1 (ae_of_all _ fun θ ↦ ?_)
  · refine Measurable.aestronglyMeasurable ?_
    simp only [phaseErrorVec_apply]
    fun_prop
  · rw [norm_star, norm_phaseErrorVec_apply]

private lemma integrable_phaseErrorVec_mul_star {ι : Type*} [Fintype ι] (δ : NNReal) (m n : ι) :
    MeasureTheory.Integrable (fun θ : ι → ℝ ↦ phaseErrorVec θ m * star (phaseErrorVec θ n))
      (iidGaussianPhaseMeasure ι δ) := by
  refine MeasureTheory.Integrable.of_bound ?_ 1 (ae_of_all _ fun θ ↦ ?_)
  · exact ((integrable_phaseErrorVec_apply δ m).aemeasurable.mul
      (integrable_star_phaseErrorVec_apply δ n).aemeasurable).aestronglyMeasurable
  · rw [norm_mul, norm_star, norm_phaseErrorVec_apply, norm_phaseErrorVec_apply, mul_one]

private lemma integral_phaseErrorVec_apply {ι : Type*} [Fintype ι] (δ : NNReal) (m : ι) :
    ∫ θ : ι → ℝ, phaseErrorVec θ m ∂iidGaussianPhaseMeasure ι δ =
      Complex.exp (-(δ : ℂ) ^ 2 / 2) := by
  classical
  let f : ι → ℝ → ℂ := fun i x ↦ if i = m then Complex.exp (Complex.I * (x : ℂ)) else 1
  have hprod : ∀ θ : ι → ℝ, ∏ i : ι, f i (θ i) = phaseErrorVec θ m := by
    intro θ
    rw [Finset.prod_eq_single m (fun i _ hi ↦ by simp [f, hi])
      (fun hm ↦ absurd (Finset.mem_univ m) hm)]
    simp [f]
  simp_rw [← hprod, iidGaussianPhaseMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod]
  rw [Finset.prod_eq_single m]
  · simp [f, integral_exp_I_mul_gaussianReal]
  · intro i _ hi
    simp [f, hi]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

private lemma integral_star_phaseErrorVec_apply {ι : Type*} [Fintype ι] (δ : NNReal) (n : ι) :
    ∫ θ : ι → ℝ, star (phaseErrorVec θ n) ∂iidGaussianPhaseMeasure ι δ =
      Complex.exp (-(δ : ℂ) ^ 2 / 2) := by
  simp_rw [RCLike.star_def]
  rw [_root_.integral_conj, integral_phaseErrorVec_apply, ← Complex.exp_conj]
  congr 1
  rw [map_div₀, map_neg, map_pow, Complex.conj_ofReal, map_ofNat]

/-- Second-order correlation identity for the unit-modulus feedback phase-perturbation vector
under the i.i.d. Gaussian product measure `iidGaussianPhaseMeasure ι δfb`. -/
theorem integral_phaseErrorVec_outer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δfb : NNReal) (m n : ι) :
    ∫ θ : ι → ℝ, phaseErrorVec θ m * star (phaseErrorVec θ n)
        ∂iidGaussianPhaseMeasure ι δfb =
      feedbackCovMatrix ι δfb m n := by
  by_cases hmn : m = n
  · subst hmn
    have hone : ∀ θ : ι → ℝ, phaseErrorVec θ m * star (phaseErrorVec θ m) = 1 := by
      intro θ
      rw [mul_comm, star_mul_self_eq_norm_sq, norm_phaseErrorVec_apply, one_pow, Complex.ofReal_one]
    simp_rw [hone, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    simp
  · let f : ι → ℝ → ℂ := fun i x ↦
      if i = m then Complex.exp (Complex.I * (x : ℂ))
      else if i = n then star (Complex.exp (Complex.I * (x : ℂ)))
      else 1
    have hprod : ∀ θ : ι → ℝ,
        ∏ i : ι, f i (θ i) = phaseErrorVec θ m * star (phaseErrorVec θ n) := by
      intro θ
      have hn : n ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨Ne.symm hmn, Finset.mem_univ n⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (θ i)) (Finset.mem_univ m),
        ← Finset.mul_prod_erase (Finset.univ.erase m) (fun i ↦ f i (θ i)) hn]
      have hrest : ∏ i ∈ (Finset.univ.erase m).erase n, f i (θ i) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hi
        simp [f, hi.1, hi.2.1]
      rw [hrest, mul_one]
      simp [f, Ne.symm hmn]
    simp_rw [← hprod, iidGaussianPhaseMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod]
    have hn : n ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨Ne.symm hmn, Finset.mem_univ n⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      ← Finset.mul_prod_erase (Finset.univ.erase m) _ hn]
    have hrest :
        ∏ i ∈ (Finset.univ.erase m).erase n,
          ∫ x : ℝ, f i x ∂ProbabilityTheory.gaussianReal 0 (δfb ^ 2) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hi
      simp [f, hi.1, hi.2.1]
    rw [hrest, mul_one]
    simp only [f, ↓reduceIte, Ne.symm hmn, integral_exp_I_mul_gaussianReal,
      integral_star_exp_I_mul_gaussianReal]
    rw [← Complex.exp_add]
    have hexp :
        -(δfb : ℂ) ^ 2 / 2 + -(δfb : ℂ) ^ 2 / 2 = ((-(δfb : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hexp, ← Complex.ofReal_exp]
    simp [hmn]

/-- Second-order correlation identity for the centered estimation phase-perturbation vector
`phaseErrorVec θ - 1` under `iidGaussianPhaseMeasure ι δce`. -/
theorem integral_phaseErrorVec_sub_one_outer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δce : NNReal) (m n : ι) :
    ∫ θ : ι → ℝ, (phaseErrorVec θ m - 1) * star (phaseErrorVec θ n - 1)
        ∂iidGaussianPhaseMeasure ι δce =
      estimationCovMatrix ι δce m n := by
  have hexpand : ∀ θ : ι → ℝ,
      (phaseErrorVec θ m - 1) * star (phaseErrorVec θ n - 1) =
        phaseErrorVec θ m * star (phaseErrorVec θ n) -
          phaseErrorVec θ m - star (phaseErrorVec θ n) + 1 := by
    intro θ
    rw [star_sub, star_one]
    ring
  simp_rw [hexpand]
  have h1 := integrable_phaseErrorVec_mul_star (ι := ι) δce m n
  have h2 := integrable_phaseErrorVec_apply (ι := ι) δce m
  have h3 := integrable_star_phaseErrorVec_apply (ι := ι) δce n
  have h4 : MeasureTheory.Integrable (fun _ : ι → ℝ ↦ (1 : ℂ)) (iidGaussianPhaseMeasure ι δce) :=
    MeasureTheory.integrable_const 1
  have h12 :
      MeasureTheory.Integrable
        (fun θ : ι → ℝ ↦ phaseErrorVec θ m * star (phaseErrorVec θ n) - phaseErrorVec θ m)
        (iidGaussianPhaseMeasure ι δce) :=
    h1.sub h2
  have h123 :
      MeasureTheory.Integrable
        (fun θ : ι → ℝ ↦
          phaseErrorVec θ m * star (phaseErrorVec θ n) -
            phaseErrorVec θ m - star (phaseErrorVec θ n))
        (iidGaussianPhaseMeasure ι δce) :=
    h12.sub h3
  rw [MeasureTheory.integral_add h123 h4, MeasureTheory.integral_sub h12 h3,
    MeasureTheory.integral_sub h1 h2, integral_phaseErrorVec_outer, integral_phaseErrorVec_apply,
    integral_star_phaseErrorVec_apply, MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, one_smul]
  have hexp1 :
      Complex.exp (-(δce : ℂ) ^ 2 / 2) = (Real.exp (-(δce : ℝ) ^ 2 / 2) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hsq :
      (Real.exp (-(δce : ℝ) ^ 2 / 2) : ℂ) ^ 2 = (Real.exp (-(δce : ℝ) ^ 2) : ℂ) := by
    rw [← Complex.ofReal_pow, sq, ← Real.exp_add]
    congr 2
    ring
  by_cases hmn : m = n
  · simp only [feedbackCovMatrix_apply, estimationCovMatrix_apply, hmn, ↓reduceIte, hexp1,
      sub_sq, hsq]
    ring
  · simp only [feedbackCovMatrix_apply, estimationCovMatrix_apply, hmn, ↓reduceIte, hexp1,
      sub_sq, hsq]
    ring

private lemma integral_quadForm_outerProd_hadamard {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ))
    (v : (ι → ℝ) → ι → ℂ) (C M : Matrix ι ι ℂ) (p : EuclideanSpace ℂ ι)
    (hint : ∀ m n : ι, MeasureTheory.Integrable (fun θ ↦ v θ m * star (v θ n)) μ)
    (hcov : ∀ m n : ι, ∫ θ, v θ m * star (v θ n) ∂μ = C m n) :
    ∫ θ : ι → ℝ, quadForm (outerProdMatrix (WithLp.toLp 2 (v θ)) ⊙ M) p ∂μ =
      quadForm (C ⊙ M) p := by
  have hexpand : ∀ θ : ι → ℝ,
      quadForm (outerProdMatrix (WithLp.toLp 2 (v θ)) ⊙ M) p =
        Complex.reCLM
          (∑ m : ι, ∑ n : ι,
            (star (p.ofLp m) * M m n * p.ofLp n) * (v θ m * star (v θ n))) := by
    intro θ
    rw [quadForm_def]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, outerProdMatrix_apply,
      Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  simp_rw [hexpand]
  let g : ι → ι → (ι → ℝ) → ℂ := fun m n θ ↦
    (star (p.ofLp m) * M m n * p.ofLp n) * (v θ m * star (v θ n))
  have hint_term : ∀ m n : ι, MeasureTheory.Integrable (g m n) μ :=
    fun m n ↦ (hint m n).const_mul _
  have hint_row : ∀ m : ι, MeasureTheory.Integrable (fun θ : ι → ℝ ↦ ∑ n : ι, g m n θ) μ :=
    fun m ↦ MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ hint_term m n
  have hint_sum :
      MeasureTheory.Integrable (fun θ : ι → ℝ ↦ ∑ m : ι, ∑ n : ι, g m n θ) μ :=
    MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hint_row m
  rw [Complex.reCLM.integral_comp_comm hint_sum,
    MeasureTheory.integral_finsetSum Finset.univ (f := fun m θ ↦ ∑ n : ι, g m n θ)
      (fun m _ ↦ hint_row m)]
  rw [quadForm_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, Pi.star_apply, Finset.mul_sum]
  have hrow_int : ∀ m : ι,
      ∫ θ : ι → ℝ, ∑ n : ι, g m n θ ∂μ = ∑ n : ι, ∫ θ : ι → ℝ, g m n θ ∂μ :=
    fun m ↦ MeasureTheory.integral_finsetSum (Finset.univ : Finset ι) fun n _ ↦ hint_term m n
  rw [Complex.reCLM_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [hrow_int m]
  apply Finset.sum_congr rfl
  intro n _
  dsimp only [g]
  rw [MeasureTheory.integral_const_mul, hcov m n]
  ring

private lemma integral_quadForm_hadamard_outerProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hHat p : EuclideanSpace ℂ ι) (δ : NNReal) (M : Matrix ι ι ℂ) :
    ∫ θ : ι → ℝ,
        quadForm (outerProdMatrix (hadamardVec hHat (phaseErrorVec θ)) ⊙ M) p
        ∂iidGaussianPhaseMeasure ι δ =
      quadForm (outerProdMatrix hHat ⊙ feedbackCovMatrix ι δ ⊙ M) p := by
  have heq :
      (fun θ : ι → ℝ ↦
        quadForm (outerProdMatrix (hadamardVec hHat (phaseErrorVec θ)) ⊙ M) p) =
      fun θ : ι → ℝ ↦
        quadForm
          (outerProdMatrix (WithLp.toLp 2 fun m ↦ hHat.ofLp m * phaseErrorVec θ m) ⊙ M) p :=
    rfl
  rw [heq]
  refine integral_quadForm_outerProd_hadamard (iidGaussianPhaseMeasure ι δ)
    (fun θ m ↦ hHat.ofLp m * phaseErrorVec θ m) (outerProdMatrix hHat ⊙ feedbackCovMatrix ι δ) M p
    (fun m n ↦ ?_) (fun m n ↦ ?_)
  · have hmul :
        (fun θ : ι → ℝ ↦
          (hHat.ofLp m * phaseErrorVec θ m) * star (hHat.ofLp n * phaseErrorVec θ n)) =
        fun θ : ι → ℝ ↦
          outerProdMatrix hHat m n * (phaseErrorVec θ m * star (phaseErrorVec θ n)) := by
      ext θ
      rw [star_mul, outerProdMatrix_apply]
      ring
    rw [hmul]
    exact (integrable_phaseErrorVec_mul_star δ m n).const_mul _
  · have hmul :
        (fun θ : ι → ℝ ↦
          (hHat.ofLp m * phaseErrorVec θ m) * star (hHat.ofLp n * phaseErrorVec θ n)) =
        fun θ : ι → ℝ ↦
          outerProdMatrix hHat m n * (phaseErrorVec θ m * star (phaseErrorVec θ n)) := by
      ext θ
      rw [star_mul, outerProdMatrix_apply]
      ring
    rw [hmul, MeasureTheory.integral_const_mul, integral_phaseErrorVec_outer]
    rfl

/-- Ergodic signal-power identity under feedback phase perturbations
(`iidGaussianPhaseMeasure ι δfb`): the expectation of `‖⟪hHat ⊙ e_fb, p⟫_ℂ‖ ^ 2` equals
`quadForm (effectiveFeedbackMatrix hHat δfb) p`. -/
theorem integral_sq_inner_feedback {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δfb : NNReal) (p : EuclideanSpace ℂ ι) :
    ∫ θfb : ι → ℝ, ‖⟪hadamardVec hHat (phaseErrorVec θfb), p⟫_ℂ‖ ^ 2
        ∂iidGaussianPhaseMeasure ι δfb =
      quadForm (effectiveFeedbackMatrix hHat δfb) p := by
  have hrew : ∀ θfb : ι → ℝ,
      ‖⟪hadamardVec hHat (phaseErrorVec θfb), p⟫_ℂ‖ ^ 2 =
        quadForm (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙
          Matrix.of (fun _ _ : ι ↦ (1 : ℂ))) p := by
    intro θfb
    rw [hadamard_const_one_right, quadForm_outerProdMatrix]
  simp_rw [hrew]
  rw [integral_quadForm_hadamard_outerProd, hadamard_const_one_right, effectiveFeedbackMatrix_def]

/-- Ergodic residual self-interference power identity under independent feedback and estimation
phase perturbations: the iterated expectation of `‖⟪hHat ⊙ e_fb ⊙ (e_ce - 1), p⟫_ℂ‖ ^ 2` equals
`quadForm (effectiveSelfInterfMatrix hHat δfb δce) p`. -/
theorem integral_sq_inner_feedback_estimation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) (p : EuclideanSpace ℂ ι) :
    ∫ θfb : ι → ℝ, ∫ θce : ι → ℝ,
        ‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
            (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), p⟫_ℂ‖ ^ 2
        ∂iidGaussianPhaseMeasure ι δce ∂iidGaussianPhaseMeasure ι δfb =
      quadForm (effectiveSelfInterfMatrix hHat δfb δce) p := by
  have hinner : ∀ u : EuclideanSpace ℂ ι,
      ∫ θce : ι → ℝ,
          ‖⟪hadamardVec u (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), p⟫_ℂ‖ ^ 2
          ∂iidGaussianPhaseMeasure ι δce =
        quadForm (outerProdMatrix u ⊙ estimationCovMatrix ι δce) p := by
    intro u
    have hrew : ∀ θce : ι → ℝ,
        ‖⟪hadamardVec u (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), p⟫_ℂ‖ ^ 2 =
          quadForm
            (outerProdMatrix (WithLp.toLp 2 fun m ↦ u.ofLp m * (phaseErrorVec θce m - 1)) ⊙
              Matrix.of (fun _ _ : ι ↦ (1 : ℂ))) p := by
      intro θce
      rw [hadamard_const_one_right, quadForm_outerProdMatrix]
      rfl
    simp_rw [hrew]
    rw [integral_quadForm_outerProd_hadamard (iidGaussianPhaseMeasure ι δce)
      (fun θce m ↦ u.ofLp m * (phaseErrorVec θce m - 1))
      (outerProdMatrix u ⊙ estimationCovMatrix ι δce)
      (Matrix.of fun _ _ : ι ↦ (1 : ℂ)) p (fun m n ↦ ?_) (fun m n ↦ ?_),
      hadamard_const_one_right]
    · have hmul :
          (fun θce : ι → ℝ ↦
            (u.ofLp m * (phaseErrorVec θce m - 1)) *
              star (u.ofLp n * (phaseErrorVec θce n - 1))) =
          fun θce : ι → ℝ ↦
            outerProdMatrix u m n *
              (phaseErrorVec θce m * star (phaseErrorVec θce n) -
                phaseErrorVec θce m - star (phaseErrorVec θce n) + 1) := by
        ext θce
        rw [star_mul, star_sub, star_one, outerProdMatrix_apply]
        ring
      rw [hmul]
      exact ((((integrable_phaseErrorVec_mul_star δce m n).sub
        (integrable_phaseErrorVec_apply δce m)).sub
        (integrable_star_phaseErrorVec_apply δce n)).add
        (MeasureTheory.integrable_const 1)).const_mul _
    · have hmul :
          (fun θce : ι → ℝ ↦
            (u.ofLp m * (phaseErrorVec θce m - 1)) *
              star (u.ofLp n * (phaseErrorVec θce n - 1))) =
          fun θce : ι → ℝ ↦
            outerProdMatrix u m n *
              ((phaseErrorVec θce m - 1) * star (phaseErrorVec θce n - 1)) := by
        ext θce
        rw [star_mul, outerProdMatrix_apply]
        ring
      rw [hmul, MeasureTheory.integral_const_mul, integral_phaseErrorVec_sub_one_outer]
      rfl
  simp_rw [hinner]
  rw [integral_quadForm_hadamard_outerProd, effectiveSelfInterfMatrix_def]

end Papers.arxiv_2502_05535
