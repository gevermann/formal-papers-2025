module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Subspace Splitting Fast Sampling from Gaussian Posterior Distributions of Linear Inverse
   Problems", arXiv:2502.05703, https://arxiv.org/abs/2502.05703. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05703.BayesAndRto

/-!
# Standard Normal RTO Reduction and Concrete Non-Vacuity Witness

This module specializes the linear-Gaussian posterior and Randomize-Then-Optimize (RTO)
framework to standard normal prior and noise (`Γ = 1`, `Sₘ = 1`, `x₀ = 0`), proves the four-way
equivalence (`List.TFAE`) between the whitened RTO optimization problem, stacked least squares,
perturbed normal equations, and the affine RTO estimator, and gives a concrete non-diagonal
`Fin 2 × Fin 3` positive-definite witness from Section 2 (through Eq. `(11)`) of Calvetti and
Somersalo, *Subspace Splitting Fast Sampling from Gaussian Posterior Distributions of Linear
Inverse Problems* (`arXiv:2502.05703v1`, 2025).

## Main declarations

* `Papers.«arxiv-2502.05703».stdPosteriorCov`,
  `Papers.«arxiv-2502.05703».stdPosteriorMean`,
  `Papers.«arxiv-2502.05703».stackedVec`: whitened posterior covariance `(Aᵀ * A + 1)⁻¹`,
  whitened posterior mean `(Aᵀ * A + 1)⁻¹ Aᵀ b`, and vertical block-vector stacking.
* `Papers.«arxiv-2502.05703».stdRtoObjective_eq_norm_stackedVec_sq`,
  `Papers.«arxiv-2502.05703».stdRtoObjective_min_tfae`,
  `Papers.«arxiv-2502.05703».isMin_stdRtoObjective_iff_isLeastSquaresSol`,
  `Papers.«arxiv-2502.05703».isLeastSquaresSol_stacked_iff_normal_mulVec`,
  `Papers.«arxiv-2502.05703».isMin_stdRtoObjective_iff_normal_mulVec`,
  `Papers.«arxiv-2502.05703».hasLaw_stdRtoSample`: stacked least-squares identity, four-way
  variational equivalence, and standard-normal RTO posterior law.
* `Papers.«arxiv-2502.05703».exists_gaussianInverse_fin_two_three_witness`: concrete
  `Fin 2 × Fin 3` SPD non-diagonal witness on a product probability measure.

## Source correspondence

Corresponds to Section 2 (lines 275–309, through Eq. `(11)`) of
`FastGaussianSampler.tex` (`arXiv:2502.05703v1`):
* `\label{x_min}`, `\label{ATA perturbed}`: `stdPosteriorCov`, `stdPosteriorMean`, `stackedVec`,
  `stdRtoObjective_eq_norm_stackedVec_sq`, `stdRtoObjective_min_tfae`,
  `isMin_stdRtoObjective_iff_isLeastSquaresSol`,
  `isLeastSquaresSol_stacked_iff_normal_mulVec`, `isMin_stdRtoObjective_iff_normal_mulVec`,
  `hasLaw_stdRtoSample`.
-/

@[expose] public section

namespace Papers.arxiv_2502_05703

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace Real

/-! ### 1. Standard normal reduction (`Γ = 1`, `Sₘ = 1`, `x₀ = 0`) -/

section StandardNormal

variable {m n : ℕ}

/-- The posterior covariance `(Aᵀ * A + 1)⁻¹` in the whitened standard normal model
(`Γ = 1`, `Sₘ = 1`). -/
def stdPosteriorCov (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Aᵀ * A + 1)⁻¹

/-- Definitional formula for `stdPosteriorCov`. -/
theorem stdPosteriorCov_def (A : Matrix (Fin m) (Fin n) ℝ) :
    stdPosteriorCov A = (Aᵀ * A + 1)⁻¹ := rfl

/-- For the zero matrix, the whitened posterior covariance is the identity matrix. -/
@[simp, grind =]
theorem stdPosteriorCov_zero :
    stdPosteriorCov (0 : Matrix (Fin m) (Fin n) ℝ) = 1 := by
  simp [stdPosteriorCov]

/-- Specialization of `posteriorCov` at `Γ = 1` and `Sₘ = 1` equals `stdPosteriorCov`. -/
theorem posteriorCov_one_one (A : Matrix (Fin m) (Fin n) ℝ) :
    posteriorCov A (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) =
      stdPosteriorCov A := by
  rw [posteriorCov_one, stdPosteriorCov_def]

/-- `stdPosteriorCov A` is positive definite for every matrix `A`. -/
theorem posDef_stdPosteriorCov (A : Matrix (Fin m) (Fin n) ℝ) :
    (stdPosteriorCov A).PosDef := by
  rw [← posteriorCov_one_one]
  exact posDef_posteriorCov A Matrix.PosDef.one Matrix.PosDef.one

/-- The posterior mean `(Aᵀ * A + 1)⁻¹ Aᵀ b` in the whitened standard normal model
(`Γ = 1`, `Sₘ = 1`, `x₀ = 0`). -/
def stdPosteriorMean (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  (stdPosteriorCov A).toEuclideanLin (Aᵀ.toEuclideanLin b)

/-- Definitional formula for `stdPosteriorMean`. -/
theorem stdPosteriorMean_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    stdPosteriorMean A b = (stdPosteriorCov A).toEuclideanLin (Aᵀ.toEuclideanLin b) := rfl

/-- For the zero forward operator, the whitened posterior mean is zero. -/
@[simp, grind =]
theorem stdPosteriorMean_zero_left (b : EuclideanSpace ℝ (Fin m)) :
    stdPosteriorMean (0 : Matrix (Fin m) (Fin n) ℝ) b = 0 := by
  simp [stdPosteriorMean]

/-- For the zero observation, the whitened posterior mean is zero. -/
@[simp, grind =]
theorem stdPosteriorMean_zero_right (A : Matrix (Fin m) (Fin n) ℝ) :
    stdPosteriorMean A 0 = 0 := by
  simp [stdPosteriorMean]

/-- Specialization of `posteriorMean` at `Γ = 1`, `Sₘ = 1`, `x₀ = 0` equals
`stdPosteriorMean`. -/
theorem posteriorMean_one_one_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    posteriorMean A (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) 0 b =
      stdPosteriorMean A b := by
  simp [posteriorMean_def, stdPosteriorMean_def, stdPosteriorCov_def]

/-- Vertical stacking of two Euclidean vectors `u ∈ ℝᵐ` and `v ∈ ℝⁿ` into
`EuclideanSpace ℝ (Fin m ⊕ Fin n)`. -/
def stackedVec (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp)

/-- Definitional formula for `stackedVec`. -/
theorem stackedVec_def (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    stackedVec u v = WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp) := rfl

/-- First block coordinate evaluation of `stackedVec`. -/
@[simp, grind =]
theorem stackedVec_apply_inl (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n))
    (i : Fin m) : stackedVec u v (Sum.inl i) = u i := rfl

/-- Second block coordinate evaluation of `stackedVec`. -/
@[simp, grind =]
theorem stackedVec_apply_inr (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : stackedVec u v (Sum.inr j) = v j := rfl

/-- Difference of stacked vectors stacks the component differences. -/
@[simp, grind =]
theorem stackedVec_sub (u₁ u₂ : EuclideanSpace ℝ (Fin m)) (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    stackedVec u₁ v₁ - stackedVec u₂ v₂ = stackedVec (u₁ - u₂) (v₁ - v₂) := by
  ext (i | j) <;> simp

/-- Squared Euclidean norm of a stacked vector equals the sum of squared norms. -/
theorem norm_sq_stackedVec (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖stackedVec u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]
  simp

private lemma fromRows_one_toEuclideanLin (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.fromRows A (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x =
      stackedVec (A.toEuclideanLin x) x := by
  ext (i | j) <;> simp [Matrix.toLpLin_apply, Matrix.fromRows_mulVec]

/-- **Stacked least-squares residual identity**:
`‖b + η - A x‖² + ‖x - ν‖² = ‖[A; I] x - [b + η; ν]‖²`. -/
theorem stdRtoObjective_eq_norm_stackedVec_sq (A : Matrix (Fin m) (Fin n) ℝ)
    (b η : EuclideanSpace ℝ (Fin m)) (ν x : EuclideanSpace ℝ (Fin n)) :
    ‖b + η - A.toEuclideanLin x‖ ^ 2 + ‖x - ν‖ ^ 2 =
      ‖(Matrix.fromRows A (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x -
        stackedVec (b + η) ν‖ ^ 2 := by
  rw [fromRows_one_toEuclideanLin, stackedVec_sub, norm_sq_stackedVec, norm_sub_rev (b + η)]

/-- **Four-way equivalence (`List.TFAE`) for the whitened RTO optimization problem**:
minimizing `‖b + η - A x‖² + ‖x - ν‖²` is equivalent to solving the stacked least-squares
problem for `([A; I], [b + η; ν])`, to solving the perturbed normal equations
`(Aᵀ * A + 1) *ᵥ x = Aᵀ *ᵥ (b + η) + ν`, and to `x = stdPosteriorMean A (b + η) + C ν`. -/
theorem stdRtoObjective_min_tfae (A : Matrix (Fin m) (Fin n) ℝ)
    (b η : EuclideanSpace ℝ (Fin m)) (ν x : EuclideanSpace ℝ (Fin n)) :
    List.TFAE [
      ∀ y : EuclideanSpace ℝ (Fin n),
        ‖b + η - A.toEuclideanLin x‖ ^ 2 + ‖x - ν‖ ^ 2 ≤
          ‖b + η - A.toEuclideanLin y‖ ^ 2 + ‖y - ν‖ ^ 2,
      (Matrix.fromRows A (1 : Matrix (Fin n) (Fin n) ℝ)).IsLeastSquaresSol
        (stackedVec (b + η) ν) x,
      (Aᵀ * A + 1) *ᵥ x.ofLp = Aᵀ *ᵥ (b + η).ofLp + ν.ofLp,
      x = stdPosteriorMean A (b + η) + (stdPosteriorCov A).toEuclideanLin ν
    ] := by
  let M : Matrix (Fin m ⊕ Fin n) (Fin n) ℝ :=
    Matrix.fromRows A (1 : Matrix (Fin n) (Fin n) ℝ)
  let rhs : EuclideanSpace ℝ (Fin m ⊕ Fin n) := stackedVec (b + η) ν
  have h12 : (∀ y : EuclideanSpace ℝ (Fin n),
      ‖b + η - A.toEuclideanLin x‖ ^ 2 + ‖x - ν‖ ^ 2 ≤
        ‖b + η - A.toEuclideanLin y‖ ^ 2 + ‖y - ν‖ ^ 2) ↔
      M.IsLeastSquaresSol rhs x := by
    rw [Matrix.isLeastSquaresSol_iff]
    refine forall_congr' fun y ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← stdRtoObjective_eq_norm_stackedVec_sq, ← stdRtoObjective_eq_norm_stackedVec_sq]
  have hMtM : Mᴴ * M = Aᵀ * A + 1 := by
    simp only [M, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_fromRows,
      Matrix.transpose_one, Matrix.fromCols_mul_fromRows, Matrix.one_mul]
  have hMtrhs : Mᴴ *ᵥ rhs.ofLp = Aᵀ *ᵥ (b + η).ofLp + ν.ofLp := by
    simp only [M, rhs, stackedVec_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_fromRows, Matrix.transpose_one, WithLp.ofLp_toLp,
      Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec]
  have h23 : M.IsLeastSquaresSol rhs x ↔
      (Aᵀ * A + 1) *ᵥ x.ofLp = Aᵀ *ᵥ (b + η).ofLp + ν.ofLp := by
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, hMtM, hMtrhs]
  have hpos : (Aᵀ * A + 1).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posDef_conjTranspose_mul_self_add_smul_one A one_pos
  have hdet : IsUnit (Aᵀ * A + 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  have h34 : (Aᵀ * A + 1) *ᵥ x.ofLp = Aᵀ *ᵥ (b + η).ofLp + ν.ofLp ↔
      x = stdPosteriorMean A (b + η) + (stdPosteriorCov A).toEuclideanLin ν := by
    rw [← (WithLp.ofLp_injective 2).eq_iff]
    have hmean_ofLp : (stdPosteriorMean A (b + η) + (stdPosteriorCov A).toEuclideanLin ν).ofLp =
        (Aᵀ * A + 1)⁻¹ *ᵥ (Aᵀ *ᵥ (b + η).ofLp + ν.ofLp) := by
      simp [stdPosteriorMean_def, stdPosteriorCov_def, Matrix.ofLp_toLpLin, Matrix.mulVec_add]
    rw [hmean_ofLp]
    constructor
    · intro h
      calc
        x.ofLp = ((Aᵀ * A + 1)⁻¹ * (Aᵀ * A + 1)) *ᵥ x.ofLp := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        _ = (Aᵀ * A + 1)⁻¹ *ᵥ ((Aᵀ * A + 1) *ᵥ x.ofLp) := by rw [Matrix.mulVec_mulVec]
        _ = (Aᵀ * A + 1)⁻¹ *ᵥ (Aᵀ *ᵥ (b + η).ofLp + ν.ofLp) := by rw [h]
    · intro h
      calc
        (Aᵀ * A + 1) *ᵥ x.ofLp
            = ((Aᵀ * A + 1) * (Aᵀ * A + 1)⁻¹) *ᵥ (Aᵀ *ᵥ (b + η).ofLp + ν.ofLp) := by
              rw [h, Matrix.mulVec_mulVec]
        _ = Aᵀ *ᵥ (b + η).ofLp + ν.ofLp := by
            rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h34
  tfae_finish

/-- Equivalence between minimizing the whitened RTO objective and solving the stacked
least-squares problem. -/
theorem isMin_stdRtoObjective_iff_isLeastSquaresSol (A : Matrix (Fin m) (Fin n) ℝ)
    (b η : EuclideanSpace ℝ (Fin m)) (ν x : EuclideanSpace ℝ (Fin n)) :
    (∀ y : EuclideanSpace ℝ (Fin n),
        ‖b + η - A.toEuclideanLin x‖ ^ 2 + ‖x - ν‖ ^ 2 ≤
          ‖b + η - A.toEuclideanLin y‖ ^ 2 + ‖y - ν‖ ^ 2) ↔
      (Matrix.fromRows A (1 : Matrix (Fin n) (Fin n) ℝ)).IsLeastSquaresSol
        (stackedVec (b + η) ν) x :=
  (stdRtoObjective_min_tfae A b η ν x).out 1 2

/-- Equivalence between solving the stacked least-squares problem and the perturbed normal
equations `(Aᵀ * A + 1) *ᵥ x = Aᵀ *ᵥ (b + η) + ν`. -/
theorem isLeastSquaresSol_stacked_iff_normal_mulVec (A : Matrix (Fin m) (Fin n) ℝ)
    (b η : EuclideanSpace ℝ (Fin m)) (ν x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.fromRows A (1 : Matrix (Fin n) (Fin n) ℝ)).IsLeastSquaresSol
        (stackedVec (b + η) ν) x ↔
      (Aᵀ * A + 1) *ᵥ x.ofLp = Aᵀ *ᵥ (b + η).ofLp + ν.ofLp :=
  (stdRtoObjective_min_tfae A b η ν x).out 2 3

/-- Equivalence between minimizing the whitened RTO objective and solving the perturbed normal
equations `(Aᵀ * A + 1) *ᵥ x = Aᵀ *ᵥ (b + η) + ν`. -/
theorem isMin_stdRtoObjective_iff_normal_mulVec (A : Matrix (Fin m) (Fin n) ℝ)
    (b η : EuclideanSpace ℝ (Fin m)) (ν x : EuclideanSpace ℝ (Fin n)) :
    (∀ y : EuclideanSpace ℝ (Fin n),
        ‖b + η - A.toEuclideanLin x‖ ^ 2 + ‖x - ν‖ ^ 2 ≤
          ‖b + η - A.toEuclideanLin y‖ ^ 2 + ‖y - ν‖ ^ 2) ↔
      (Aᵀ * A + 1) *ᵥ x.ofLp = Aᵀ *ᵥ (b + η).ofLp + ν.ofLp :=
  (stdRtoObjective_min_tfae A b η ν x).out 1 3

/-- **Standard normal RTO posterior law**: if `η ~ N(0, I_m)` and `ν ~ N(0, I_n)` are
independent, then the unique solution `stdPosteriorMean A (b + η) + stdPosteriorCov A ν` of the
perturbed normal equations has law `N(stdPosteriorMean A b, stdPosteriorCov A)`. -/
theorem hasLaw_stdRtoSample (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → EuclideanSpace ℝ (Fin m)} {ν : Ω → EuclideanSpace ℝ (Fin n)}
    (hην : IndepFun η ν P)
    (hη : HasLaw η (multivariateGaussian 0 1) P)
    (hν : HasLaw ν (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ stdPosteriorMean A (b + η ω) + (stdPosteriorCov A).toEuclideanLin (ν ω))
      (multivariateGaussian (stdPosteriorMean A b) (stdPosteriorCov A)) P := by
  have h := hasLaw_rtoSample A Matrix.PosDef.one Matrix.PosDef.one 0 b hην hη hν
  simpa only [zero_add, posteriorMean_one_one_zero, posteriorCov_one_one,
    posteriorMean_def, posteriorCov_one, inv_one, map_zero, add_zero, Matrix.toLpLin_one,
    LinearMap.id_apply, stdPosteriorMean_def, stdPosteriorCov_def, map_add] using h

end StandardNormal

/-! ### 2. Concrete non-vacuity witness -/

section Witness

/-- **Concrete `Fin 2 × Fin 3` non-diagonal SPD witness** establishing non-vacuity of the prior
and noise positivity hypotheses, exact Woodbury agreement, MAP optimality, single-draw RTO
posterior law on `(N(0, Sₘ)).prod (N(0, Γ))`, and mutually independent 2-sample RTO law on the
product space. -/
theorem exists_gaussianInverse_fin_two_three_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
    let Γ : Matrix (Fin 3) (Fin 3) ℝ := 1 + Matrix.vecMulVec ![1, 1, 1] ![1, 1, 1]
    let Sₘ : Matrix (Fin 2) (Fin 2) ℝ := 1 + Matrix.vecMulVec ![1, 1] ![1, 1]
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, -1]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let P₀ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) :=
      (multivariateGaussian 0 Sₘ).prod (multivariateGaussian 0 Γ)
    let P₂ : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) :=
      Measure.pi fun _ : Fin 2 ↦ P₀
    A ≠ 0 ∧ Γ 0 1 ≠ 0 ∧ Sₘ 0 1 ≠ 0 ∧ Γ.PosDef ∧ Sₘ.PosDef ∧
      (posteriorCov A Γ Sₘ).PosDef ∧
      posteriorCov A Γ Sₘ = Γ - Γ * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹ * A * Γ ∧
      posteriorCov A Γ Sₘ =
        Matrix.of ![![(6 / 7 : ℝ), 5 / 14, -(1 / 14)],
                    ![5 / 14, 6 / 7, -(1 / 14)],
                    ![-(1 / 14), -(1 / 14), 5 / 7]] ∧
      posteriorMean A Γ Sₘ x₀ b = WithLp.toLp 2 ![(12 / 7 : ℝ), 5 / 7, -(1 / 7)] ∧
      IsLeast (Set.range (mapObjective A Γ Sₘ x₀ b))
        (mapObjective A Γ Sₘ x₀ b (posteriorMean A Γ Sₘ x₀ b)) ∧
      HasLaw (fun ω ↦ posteriorMean A Γ Sₘ (x₀ + ω.2) (b + ω.1))
        (multivariateGaussian (posteriorMean A Γ Sₘ x₀ b) (posteriorCov A Γ Sₘ)) P₀ ∧
      iIndepFun (fun j ω ↦ posteriorMean A Γ Sₘ (x₀ + (ω j).2) (b + (ω j).1)) P₂ ∧
      ∀ j : Fin 2, HasLaw (fun ω ↦ posteriorMean A Γ Sₘ (x₀ + (ω j).2) (b + (ω j).1))
        (multivariateGaussian (posteriorMean A Γ Sₘ x₀ b) (posteriorCov A Γ Sₘ)) P₂ := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
  let Γ : Matrix (Fin 3) (Fin 3) ℝ := 1 + Matrix.vecMulVec ![1, 1, 1] ![1, 1, 1]
  let Sₘ : Matrix (Fin 2) (Fin 2) ℝ := 1 + Matrix.vecMulVec ![1, 1] ![1, 1]
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, -1]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let P₀ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) :=
    (multivariateGaussian 0 Sₘ).prod (multivariateGaussian 0 Γ)
  let P₂ : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) :=
    Measure.pi fun _ : Fin 2 ↦ P₀
  have hA0 : A ≠ 0 := fun h ↦ by simpa [A] using congrFun₂ h 0 0
  have hΓ01 : Γ 0 1 ≠ 0 := by simp [Γ]
  have hS01 : Sₘ 0 1 ≠ 0 := by simp [Sₘ]
  have hΓ : Γ.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Γ]) fun x hx ↦ ?_
    simp only [Γ, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.add_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, ite_true, ite_false,
      Fin.reduceEq]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0])
    have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rcases hne with h0 | h1 | h2
      · positivity
      · positivity
      · positivity
    nlinarith [sq_nonneg (x 0 + x 1 + x 2)]
  have hS : Sₘ.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Sₘ]) fun x hx ↦ ?_
    simp only [Sₘ, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, ite_true, ite_false, Fin.reduceEq]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0])
    have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases hne with h0 | h1 <;> positivity
    nlinarith [sq_nonneg (x 0 + x 1)]
  have hCpos : (posteriorCov A Γ Sₘ).PosDef := posDef_posteriorCov A hΓ hS
  have hW : posteriorCov A Γ Sₘ = Γ - Γ * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹ * A * Γ :=
    posteriorCov_eq_woodbury A hΓ hS
  have hM : A * Γ * Aᵀ + Sₘ = Matrix.of ![![(8 : ℝ), 6], ![6, 8]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, Γ, Sₘ, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply, Matrix.vecMulVec_apply, Matrix.of_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue] <;>
      norm_num [Fin.ext_iff]
  have hMinv : (A * Γ * Aᵀ + Sₘ)⁻¹ =
      Matrix.of ![![(4 / 14 : ℝ), -(3 / 14)], ![-(3 / 14), 4 / 14]] := by
    rw [hM]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;>
      norm_num [Fin.ext_iff]
  let C_val : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(6 / 7 : ℝ), 5 / 14, -(1 / 14)],
                ![5 / 14, 6 / 7, -(1 / 14)],
                ![-(1 / 14), -(1 / 14), 5 / 7]]
  have hCval : posteriorCov A Γ Sₘ = C_val := by
    rw [hW, hMinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [A, Γ, C_val, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Matrix.of_apply,
        Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] <;>
      norm_num [Fin.ext_iff]
  have hμval : posteriorMean A Γ Sₘ x₀ b = WithLp.toLp 2 ![(12 / 7 : ℝ), 5 / 7, -(1 / 7)] := by
    rw [posteriorMean_eq_woodbury A hΓ hS x₀ b, hMinv]
    ext i; fin_cases i <;>
      simp only [A, Γ, x₀, b, Matrix.toLpLin_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Matrix.of_apply,
        Matrix.mulVec, dotProduct, PiLp.add_apply, PiLp.sub_apply,
        Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] <;>
      norm_num [Fin.ext_iff]
  have hind₀ : IndepFun (Prod.fst : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) → _)
      Prod.snd P₀ :=
    indepFun_prod measurable_id measurable_id
  have hη₀ : HasLaw (Prod.fst : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) → _)
      (multivariateGaussian 0 Sₘ) P₀ :=
    measurePreserving_fst.hasLaw
  have hν₀ : HasLaw (Prod.snd : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) → _)
      (multivariateGaussian 0 Γ) P₀ :=
    measurePreserving_snd.hasLaw
  have hrto₀ := hasLaw_rtoSample A hΓ hS x₀ b hind₀ hη₀ hν₀
  have hind₂ : iIndepFun (fun (j : Fin 2)
      (ω : Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) ↦
      ((ω j).1, (ω j).2)) P₂ :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hpair₂ (j : Fin 2) : HasLaw (fun ω ↦ ω j) P₀ P₂ :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ P₀) j).hasLaw
  have hη₂ (j : Fin 2) : HasLaw (fun ω ↦ (ω j).1) (multivariateGaussian 0 Sₘ) P₂ :=
    hη₀.fun_comp (hpair₂ j)
  have hν₂ (j : Fin 2) : HasLaw (fun ω ↦ (ω j).2) (multivariateGaussian 0 Γ) P₂ :=
    hν₀.fun_comp (hpair₂ j)
  have hην₂ (j : Fin 2) : IndepFun (fun ω ↦ (ω j).1) (fun ω ↦ (ω j).2) P₂ :=
    (indepFun_iff_hasLaw_prodMk_prod (hη₂ j) (hν₂ j)).mpr (hpair₂ j)
  have hrto₂ := iIndepFun_rtoSample_and_hasLaw
    (Ω := Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) (P := P₂)
    A hΓ hS x₀ b (fun j ω ↦ (ω j).1) (fun j ω ↦ (ω j).2) hind₂ hην₂ hη₂ hν₂
  exact ⟨hA0, hΓ01, hS01, hΓ, hS, hCpos, hW, hCval, hμval,
    isLeast_mapObjective A hΓ hS x₀ b, hrto₀, hrto₂.1, hrto₂.2⟩

end Witness

end

end Papers.arxiv_2502_05703
