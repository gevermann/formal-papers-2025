module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentinian Lungu, Joni Shaska, Ioannis Kontoyiannis, and Urbashi Mitra, "Bayesian causal
discovery: Posterior concentration and optimal detection", arXiv:2507.16529,
https://arxiv.org/abs/2507.16529. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_16529/README.md. -/

public import Papers.arxiv_2507_16529.Model
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Probability.GraphicalModel.Gaussian
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Bayesian SEM Posterior and Exact Gaussian Marginalization

Formalization of the Bayesian Gaussian likelihood, independent `N(0, σ_w^2)` weight prior,
node-wise block sufficient statistics, and exact Gaussian marginalization for the linear causal
model from Section 2.2 of Lungu, Shaska, Kontoyiannis, and Mitra (`arXiv:2507.16529`).

## Main declarations

- **Likelihood & weight prior**: `semLikelihood`,
  `semLikelihood_eq_prod_multivariateGaussianPDFReal`, `weightPriorPDF`, `integral_weightPriorPDF`.
- **Posterior blocks**: `semPosteriorPrecisionBlock`,
  `semPosteriorSigmaBlock`, `semPosteriorBBlock`, `semPosteriorMuBlock`, `semPosteriorTBlock`,
  `posDef_semPosteriorPrecisionBlock`, `posDef_semPosteriorSigmaBlock`,
  `weightMatrix_transpose_mul_weightMatrix_block`, `weightMatrix_transpose_mulVec_block`.
- **Marginal likelihood & posterior**: `semMarginalLikelihood`, `semPosterior`,
  `integrable_semLikelihood_mul_weightPriorPDF`, `semMarginalLikelihood_eq`,
  `semMarginalLikelihood_pos`, `semWeightPosteriorPDF_eq`, `semPosterior_pos`,
  `sum_semPosterior_eq_one`, `semPosterior_lt_one`.

## Source correspondence

- Section 2.2: `semLikelihood`, `weightPriorPDF`,
  `semPosteriorPrecisionBlock`,
  `semPosteriorSigmaBlock`, `semPosteriorBBlock`,
  `semPosteriorMuBlock`, `semPosteriorTBlock`,
  `semMarginalLikelihood`, `semPosterior`, `semMarginalLikelihood_eq`, `semWeightPosteriorPDF_eq`.

## Formalization Notes

- In Section 2.2, writing the posterior with `\propto`
  omits the model-dependent prior normalization factor `\sigma_w^{-\|S\|_0}`, which varies across
  graphs with different edge counts. `semMarginalLikelihood_eq` restores this exact factor.
-/

@[expose] public section

namespace Papers.arxiv_2507_16529

noncomputable section

open Digraph MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators CausalDAG Matrix RealInnerProductSpace

section BayesianMarginalization

variable {d n : ℕ}

/-- The i.i.d. Gaussian likelihood `∏ i, φ_{σ²}(x_i - A x_i)` for the linear SEM `X = A X + ε`.
-/
def semLikelihood (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin n, multivariateGaussianPDFReal 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (xs i - A.toEuclideanLin (xs i))

/-- Definitional equality for `semLikelihood`. -/
lemma semLikelihood_def (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    semLikelihood A σ xs =
      ∏ i : Fin n, multivariateGaussianPDFReal 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
        (xs i - A.toEuclideanLin (xs i)) := rfl

private lemma det_sq_smul_one_pos (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    0 < ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  positivity

/-- For any DAG-supported matrix `A` and `0 < σ`, `semLikelihood A σ xs` coincides with the product
of the exact `N(0, semCov A σ)` densities because `(1 - A).det = 1`. -/
theorem semLikelihood_eq_prod_multivariateGaussianPDFReal {D : CausalDAG d}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : ∀ j i, A j i ≠ 0 → D.1.Adj i j)
    {σ : ℝ} (hσ : 0 < σ) (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    semLikelihood A σ xs = ∏ i : Fin n, multivariateGaussianPDFReal 0 (semCov A σ) (xs i) := by
  rw [semLikelihood_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  dsimp only
  simp only [sub_zero]
  have hdet1 : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det = σ ^ (2 * d) := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← pow_mul]
  have hdet2 : (semCov A σ).det = σ ^ (2 * d) := det_semCov hA σ
  have hinv_id : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hσ.ne'), one_smul, Matrix.mul_one]
  have hdiff : xs i - A.toEuclideanLin (xs i) = (1 - A).toEuclideanLin (xs i) := by
    rw [map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply]
  have hquad : ⟪(1 - A).toEuclideanLin (xs i),
        (((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).toEuclideanLin
          ((1 - A).toEuclideanLin (xs i))⟫ =
      ⟪xs i, (semCov A σ)⁻¹.toEuclideanLin (xs i)⟫ := by
    rw [Matrix.inner_toEuclideanLin_toEuclideanLin, hinv_id,
      Matrix.conjTranspose_eq_transpose_of_trivial, mul_smul_comm, smul_mul_assoc,
      Matrix.mul_one, inv_semCov hA hσ.ne']
  rw [hdet1, hdet2, hdiff, hquad]

theorem semLikelihood_pos (A : Matrix (Fin d) (Fin d) ℝ) {σ : ℝ} (hσ : 0 < σ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) : 0 < semLikelihood A σ xs :=
  Finset.prod_pos fun _ _ ↦ multivariateGaussianPDFReal_pos (det_sq_smul_one_pos d hσ) _ _

theorem semLikelihood_nonneg (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) : 0 ≤ semLikelihood A σ xs :=
  Finset.prod_nonneg fun _ _ ↦ multivariateGaussianPDFReal_nonneg _ _ _

/-- The independent `N(0, σ_w^2)` prior density on all edge weights `w` of `D`. -/
def weightPriorPDF (D : CausalDAG d) (σw : ℝ) (w : ∀ j : Fin d, D.ParentIdx j → ℝ) : ℝ :=
  ∏ j : Fin d, ∏ p : D.ParentIdx j, gaussianPDFReal 0 (σw ^ 2).toNNReal (w j p)

/-- Definitional equality for `weightPriorPDF`. -/
lemma weightPriorPDF_def (D : CausalDAG d) (σw : ℝ) (w : ∀ j : Fin d, D.ParentIdx j → ℝ) :
    weightPriorPDF D σw w =
      ∏ j : Fin d, ∏ p : D.ParentIdx j, gaussianPDFReal 0 (σw ^ 2).toNNReal (w j p) := rfl

theorem weightPriorPDF_pos (D : CausalDAG d) {σw : ℝ} (hσw : 0 < σw)
    (w : ∀ j : Fin d, D.ParentIdx j → ℝ) : 0 < weightPriorPDF D σw w :=
  Finset.prod_pos fun j _ ↦ Finset.prod_pos fun p _ ↦
    gaussianPDFReal_pos 0 _ (w j p) (by
      rw [ne_eq, Real.toNNReal_eq_zero]
      linarith [sq_pos_of_pos hσw])

theorem weightPriorPDF_nonneg (D : CausalDAG d) (σw : ℝ)
    (w : ∀ j : Fin d, D.ParentIdx j → ℝ) : 0 ≤ weightPriorPDF D σw w :=
  Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _

/-- The edge-weight prior density `weightPriorPDF D σw` integrates to `1` whenever `0 < σw`. -/
theorem integral_weightPriorPDF (D : CausalDAG d) {σw : ℝ} (hσw : 0 < σw) :
    ∫ w : (j : Fin d) → D.ParentIdx j → ℝ, weightPriorPDF D σw w = 1 := by
  have hv : (σw ^ 2).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    linarith [sq_pos_of_pos hσw]
  simp only [weightPriorPDF_def]
  rw [integral_fintype_prod_volume_eq_prod
    (fun j (wj : D.ParentIdx j → ℝ) ↦ ∏ p : D.ParentIdx j, gaussianPDFReal 0 _ (wj p))]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [integral_fintype_prod_volume_eq_prod
    (fun (_ : D.ParentIdx j) (x : ℝ) ↦ gaussianPDFReal 0 (σw ^ 2).toNNReal x)]
  exact Finset.prod_eq_one fun _ _ ↦ integral_gaussianPDFReal_eq_one 0 hv

/-- Posterior precision block `(Σ_w^{(j)})⁻¹ = σ_w⁻² I + σ⁻² ∑ i, P_j(S, X_i) P_j(S, X_i)ᵀ` for
node `j`. -/
def semPosteriorPrecisionBlock (D : CausalDAG d) (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    Matrix (D.ParentIdx j) (D.ParentIdx j) ℝ :=
  (σw ^ 2)⁻¹ • (1 : Matrix (D.ParentIdx j) (D.ParentIdx j) ℝ) +
    (σ ^ 2)⁻¹ • ∑ i : Fin n,
      Matrix.vecMulVec (D.parentVec j (xs i)).ofLp (D.parentVec j (xs i)).ofLp

/-- Definitional equality for `semPosteriorPrecisionBlock`. -/
lemma semPosteriorPrecisionBlock_def (D : CausalDAG d) (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    semPosteriorPrecisionBlock D σ σw xs j =
      (σw ^ 2)⁻¹ • (1 : Matrix (D.ParentIdx j) (D.ParentIdx j) ℝ) +
        (σ ^ 2)⁻¹ • ∑ i : Fin n,
          Matrix.vecMulVec (D.parentVec j (xs i)).ofLp (D.parentVec j (xs i)).ofLp := rfl

/-- Posterior covariance block `Σ_w^{(j)}(S, X^n)` for node `j`. -/
def semPosteriorSigmaBlock (D : CausalDAG d) (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    Matrix (D.ParentIdx j) (D.ParentIdx j) ℝ :=
  (semPosteriorPrecisionBlock D σ σw xs j)⁻¹

/-- Definitional equality for `semPosteriorSigmaBlock`. -/
lemma semPosteriorSigmaBlock_def (D : CausalDAG d) (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    semPosteriorSigmaBlock D σ σw xs j = (semPosteriorPrecisionBlock D σ σw xs j)⁻¹ := rfl

/-- Linear sufficient statistic block `b^{(j)}(S, X^n) = σ⁻² ∑ i, X_i(j) P_j(S, X_i)`. -/
def semPosteriorBBlock (D : CausalDAG d) (σ : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    EuclideanSpace ℝ (D.ParentIdx j) :=
  (σ ^ 2)⁻¹ • ∑ i : Fin n, (xs i j) • D.parentVec j (xs i)

/-- Definitional equality for `semPosteriorBBlock`. -/
lemma semPosteriorBBlock_def (D : CausalDAG d) (σ : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    semPosteriorBBlock D σ xs j =
      (σ ^ 2)⁻¹ • ∑ i : Fin n, (xs i j) • D.parentVec j (xs i) := rfl

/-- Posterior mean block `μ_w^{(j)}(S, X^n) = Σ_w^{(j)}(S, X^n) b^{(j)}(S, X^n)`. -/
def semPosteriorMuBlock (D : CausalDAG d) (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    EuclideanSpace ℝ (D.ParentIdx j) :=
  (semPosteriorSigmaBlock D σ σw xs j).toEuclideanLin (semPosteriorBBlock D σ xs j)

/-- Definitional equality for `semPosteriorMuBlock`. -/
lemma semPosteriorMuBlock_def (D : CausalDAG d) (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    semPosteriorMuBlock D σ σw xs j =
      (semPosteriorSigmaBlock D σ σw xs j).toEuclideanLin (semPosteriorBBlock D σ xs j) := rfl

/-- Posterior quadratic exponent block `T^{(j)}(S, X^n) = ⟪b^{(j)}, Σ_w^{(j)} b^{(j)}⟫`. -/
def semPosteriorTBlock (D : CausalDAG d) (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℝ :=
  ⟪semPosteriorBBlock D σ xs j,
    (semPosteriorSigmaBlock D σ σw xs j).toEuclideanLin (semPosteriorBBlock D σ xs j)⟫

/-- Definitional equality for `semPosteriorTBlock`. -/
lemma semPosteriorTBlock_def (D : CausalDAG d) (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    semPosteriorTBlock D σ σw xs j =
      ⟪semPosteriorBBlock D σ xs j,
        (semPosteriorSigmaBlock D σ σw xs j).toEuclideanLin
          (semPosteriorBBlock D σ xs j)⟫ := rfl

/-- Whenever `0 < σw`, `semPosteriorPrecisionBlock D σ σw xs j` is positive definite. -/
theorem posDef_semPosteriorPrecisionBlock (D : CausalDAG d) (σ : ℝ) {σw : ℝ} (hσw : 0 < σw)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (semPosteriorPrecisionBlock D σ σw xs j).PosDef := by
  have h1 : ((σw ^ 2)⁻¹ • (1 : Matrix (D.ParentIdx j) (D.ParentIdx j) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (inv_pos.mpr (sq_pos_of_pos hσw))
  have h2 : ((σ ^ 2)⁻¹ • ∑ i : Fin n,
      Matrix.vecMulVec (D.parentVec j (xs i)).ofLp
        (D.parentVec j (xs i)).ofLp).PosSemidef := by
    refine (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_).smul (inv_nonneg.mpr (sq_nonneg σ))
    simpa only [star_trivial] using
      Matrix.posSemidef_vecMulVec_self_star (D.parentVec j (xs i)).ofLp
  rw [semPosteriorPrecisionBlock_def]
  exact h1.add_posSemidef h2

/-- Whenever `0 < σw`, `semPosteriorSigmaBlock D σ σw xs j` is positive definite. -/
theorem posDef_semPosteriorSigmaBlock (D : CausalDAG d) (σ : ℝ) {σw : ℝ} (hσw : 0 < σw)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (semPosteriorSigmaBlock D σ σw xs j).PosDef := by
  rw [semPosteriorSigmaBlock_def]
  exact (posDef_semPosteriorPrecisionBlock D σ hσw xs j).inv

/-- Inversion identity `(semPosteriorSigmaBlock D σ σw xs j)⁻¹ = semPosteriorPrecisionBlock ...`.
-/
theorem inv_semPosteriorSigmaBlock (D : CausalDAG d) (σ : ℝ) {σw : ℝ} (hσw : 0 < σw)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (semPosteriorSigmaBlock D σ σw xs j)⁻¹ = semPosteriorPrecisionBlock D σ σw xs j := by
  rw [semPosteriorSigmaBlock_def]
  exact Matrix.nonsing_inv_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (posDef_semPosteriorPrecisionBlock D σ hσw xs j).det_pos.ne')

theorem semPosteriorTBlock_nonneg (D : CausalDAG d) (σ : ℝ) {σw : ℝ} (hσw : 0 < σw)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    0 ≤ semPosteriorTBlock D σ σw xs j := by
  rw [semPosteriorTBlock_def]
  have hps := (posDef_semPosteriorSigmaBlock D σ hσw xs j).posSemidef
  have hmul : ((semPosteriorSigmaBlock D σ σw xs j).toEuclideanLin
      (semPosteriorBBlock D σ xs j)).ofLp =
      (semPosteriorSigmaBlock D σ σw xs j).mulVec (semPosteriorBBlock D σ xs j).ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (semPosteriorSigmaBlock D σ σw xs j)
        (semPosteriorBBlock D σ xs j)
  have hdot : ⟪semPosteriorBBlock D σ xs j,
      (semPosteriorSigmaBlock D σ σw xs j).toEuclideanLin (semPosteriorBBlock D σ xs j)⟫ =
      star (semPosteriorBBlock D σ xs j).ofLp ⬝ᵥ
        (semPosteriorSigmaBlock D σ σw xs j).mulVec (semPosteriorBBlock D σ xs j).ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, star_trivial]
    rw [hmul]
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  rw [hdot]
  exact hps.dotProduct_mulVec_nonneg _

/-- Block-diagonal decomposition of `σ_w⁻² I + σ⁻² ∑ i, M(S, X_i)ᵀ M(S, X_i)`: its
`(⟨j, p⟩, ⟨k, q⟩)` entry vanishes for `j ≠ k` and equals `semPosteriorPrecisionBlock ...` on the
diagonal `j = k`. -/
theorem weightMatrix_transpose_mul_weightMatrix_block (D : CausalDAG d) (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j k : Fin d)
    (p : D.ParentIdx j) (q : D.ParentIdx k) :
    ((σw ^ 2)⁻¹ • (1 : Matrix (Σ r : Fin d, D.ParentIdx r) (Σ r : Fin d, D.ParentIdx r) ℝ) +
      (σ ^ 2)⁻¹ • ∑ i : Fin n, (D.weightMatrix (xs i))ᵀ * D.weightMatrix (xs i))
        ⟨j, p⟩ ⟨k, q⟩ =
      if h : j = k then semPosteriorPrecisionBlock D σ σw xs j p (h ▸ q) else 0 := by
  classical
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.transpose_apply, CausalDAG.weightMatrix_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk
    simp only [dite_eq_left, Sigma.mk.inj_iff, heq_eq_eq, true_and,
      semPosteriorPrecisionBlock_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.sum_apply, Matrix.vecMulVec_apply, CausalDAG.parentVec_apply, smul_eq_mul]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hrj
      simp [Ne.symm hrj]
    · exact fun h ↦ (h (Finset.mem_univ j)).elim
  · have hne : (⟨j, p⟩ : Σ r, D.ParentIdx r) ≠ ⟨k, q⟩ := fun h ↦ hjk (congrArg Sigma.fst h)
    rw [dite_eq_right_of_eq_false (eq_false hjk)]
    simp only [hne, ↓reduceIte, mul_zero, zero_add]
    suffices h0 : ∑ i : Fin n, ∑ r : Fin d,
        (if j = r then xs i p.1 else 0) * (if k = r then xs i q.1 else 0) = 0 by
      rw [h0, mul_zero]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun r _ ↦ by
      split_ifs with hjr hkr
      · exact (hjk (hjr.trans hkr.symm)).elim
      · ring
      · ring
      · ring

/-- Block decomposition of `σ⁻² ∑ i, M(S, X_i)ᵀ X_i` into `semPosteriorBBlock D σ xs j`. -/
theorem weightMatrix_transpose_mulVec_block (D : CausalDAG d) (σ : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) (p : D.ParentIdx j) :
    ((σ ^ 2)⁻¹ • ∑ i : Fin n, (D.weightMatrix (xs i))ᵀ.mulVec (xs i).ofLp) ⟨j, p⟩ =
      semPosteriorBBlock D σ xs j p := by
  simp only [Pi.smul_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    CausalDAG.weightMatrix_apply, smul_eq_mul, semPosteriorBBlock_def]
  change (σ ^ 2)⁻¹ * ∑ i, ∑ r, (if j = r then (xs i).ofLp p.1 else 0) * (xs i).ofLp r =
    (σ ^ 2)⁻¹ * (∑ i, (xs i).ofLp j • D.parentVec j (xs i)).ofLp p
  have hsum_ofLp : (∑ i : Fin n, (xs i).ofLp j • D.parentVec j (xs i)).ofLp =
      ∑ i : Fin n, ((xs i).ofLp j • D.parentVec j (xs i)).ofLp :=
    map_sum (WithLp.linearEquiv 2 ℝ (D.ParentIdx j → ℝ)).toAddMonoidHom _ _
  rw [hsum_ofLp]
  simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, CausalDAG.parentVec_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro r _ hrj
    simp [Ne.symm hrj]
  · exact fun h ↦ (h (Finset.mem_univ j)).elim

/-- The marginal likelihood `∫ f(X^n | S, w) π(w | S) dw` of DAG `D` given observations `xs`. -/
def semMarginalLikelihood (D : CausalDAG d) (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ w : (j : Fin d) → D.ParentIdx j → ℝ,
    semLikelihood (D.semMatrix w) σ xs * weightPriorPDF D σw w

/-- Definitional equality for `semMarginalLikelihood`. -/
lemma semMarginalLikelihood_def (D : CausalDAG d) (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    semMarginalLikelihood D σ σw xs =
      ∫ w : (j : Fin d) → D.ParentIdx j → ℝ,
        semLikelihood (D.semMatrix w) σ xs * weightPriorPDF D σw w := rfl

/-- The posterior probability `π(S | X^n)` on `CausalDAG d` under the uniform prior on DAGs. -/
def semPosterior (D : CausalDAG d) (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  semMarginalLikelihood D σ σw xs / ∑ D' : CausalDAG d, semMarginalLikelihood D' σ σw xs

/-- Definitional equality for `semPosterior`. -/
lemma semPosterior_def (D : CausalDAG d) (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    semPosterior D σ σw xs =
      semMarginalLikelihood D σ σw xs / ∑ D' : CausalDAG d, semMarginalLikelihood D' σ σw xs :=
  rfl

private lemma integrable_and_integral_multivariateGaussianPDFReal {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (multivariateGaussianPDFReal m S) volume ∧
      ∫ x, multivariateGaussianPDFReal m S x = 1 := by
  have hlint : ∫⁻ x, ENNReal.ofReal (multivariateGaussianPDFReal m S x) = 1 := by
    have hwd : (volume.withDensity (multivariateGaussianPDF m S)) Set.univ = 1 := by
      rw [← multivariateGaussian_eq_withDensity hS m]
      exact measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hwd
    simpa [multivariateGaussianPDF_def] using hwd
  have hnonneg : ∀ x, 0 ≤ multivariateGaussianPDFReal m S x :=
    multivariateGaussianPDFReal_nonneg m S
  have hint : Integrable (multivariateGaussianPDFReal m S) volume := by
    refine ⟨(measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (fun x ↦ ‖multivariateGaussianPDFReal m S x‖ₑ) =
        fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal m S x) := by
      funext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg x)]
    rw [heq, hlint]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  have hof : ENNReal.ofReal (∫ x, multivariateGaussianPDFReal m S x) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnonneg), hlint, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnonneg) zero_le_one).mp hof

private lemma inner_semPosteriorPrecisionBlock_sub_bBlock (D : CausalDAG d) (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (u : EuclideanSpace ℝ (D.ParentIdx j)) :
    -(1 / (2 * σ ^ 2)) *
        ∑ i : Fin n, (⟪u, D.parentVec j (xs i)⟫ ^ 2 -
          2 * xs i j * ⟪u, D.parentVec j (xs i)⟫) -
      (1 / (2 * σw ^ 2)) * ‖u‖ ^ 2 =
      -⟪u, (semPosteriorPrecisionBlock D σ σw xs j).toEuclideanLin u⟫ / 2 +
        ⟪semPosteriorBBlock D σ xs j, u⟫ := by
  have hinner_vec : ∀ i : Fin n,
      ⟪u, (Matrix.vecMulVec (D.parentVec j (xs i)).ofLp
          (D.parentVec j (xs i)).ofLp).toEuclideanLin u⟫ =
        ⟪u, D.parentVec j (xs i)⟫ ^ 2 := fun i ↦ by
    have hmul : ((Matrix.vecMulVec (D.parentVec j (xs i)).ofLp
        (D.parentVec j (xs i)).ofLp).toEuclideanLin u).ofLp =
        (Matrix.vecMulVec (D.parentVec j (xs i)).ofLp
          (D.parentVec j (xs i)).ofLp).mulVec u.ofLp := by
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2)
          (Matrix.vecMulVec (D.parentVec j (xs i)).ofLp (D.parentVec j (xs i)).ofLp) u
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change ∑ p, ((Matrix.vecMulVec (D.parentVec j (xs i)).ofLp
        (D.parentVec j (xs i)).ofLp).toEuclideanLin u).ofLp p * u.ofLp p =
      (∑ p, (D.parentVec j (xs i)).ofLp p * u.ofLp p) ^ 2
    rw [hmul]
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    calc ∑ p, (∑ q, (D.parentVec j (xs i)).ofLp p *
            (D.parentVec j (xs i)).ofLp q * u.ofLp q) * u.ofLp p
        = ∑ p, ((D.parentVec j (xs i)).ofLp p * u.ofLp p) *
            ∑ q, (D.parentVec j (xs i)).ofLp q * u.ofLp q :=
          Finset.sum_congr rfl fun p _ ↦ by
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ = (∑ p, (D.parentVec j (xs i)).ofLp p * u.ofLp p) ^ 2 := by
          rw [← Finset.sum_mul, sq]
  have hprec : ⟪u, (semPosteriorPrecisionBlock D σ σw xs j).toEuclideanLin u⟫ =
      (σw ^ 2)⁻¹ * ‖u‖ ^ 2 + (σ ^ 2)⁻¹ * ∑ i : Fin n, ⟪u, D.parentVec j (xs i)⟫ ^ 2 := by
    rw [semPosteriorPrecisionBlock_def, map_add, map_smul, map_smul, map_sum,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      inner_add_right, inner_smul_right, inner_smul_right, Matrix.toLpLin_one,
      LinearMap.id_apply, real_inner_self_eq_norm_sq, inner_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ hinner_vec i
  have hb : ⟪semPosteriorBBlock D σ xs j, u⟫ =
      (σ ^ 2)⁻¹ * ∑ i : Fin n, xs i j * ⟪u, D.parentVec j (xs i)⟫ := by
    rw [semPosteriorBBlock_def, inner_smul_left, conj_trivial, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, conj_trivial, real_inner_comm]
  rw [hprec, hb]
  have hsum_split : ∑ i : Fin n,
      (⟪u, D.parentVec j (xs i)⟫ ^ 2 - 2 * xs i j * ⟪u, D.parentVec j (xs i)⟫) =
      (∑ i : Fin n, ⟪u, D.parentVec j (xs i)⟫ ^ 2) -
        2 * ∑ i : Fin n, xs i j * ⟪u, D.parentVec j (xs i)⟫ := by
    simp_rw [mul_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum_split]
  simp only [one_div, mul_inv_rev]
  ring

private lemma semLikelihood_factor_eq (D : CausalDAG d) {σ : ℝ} (hσ : 0 < σ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (w : ∀ j : Fin d, D.ParentIdx j → ℝ) :
    semLikelihood (D.semMatrix w) σ xs =
      (2 * π * σ ^ 2) ^ (-((n * d : ℕ) : ℝ) / 2) *
        Real.exp (-(∑ i : Fin n, ‖xs i‖ ^ 2) / (2 * σ ^ 2)) *
        ∏ j : Fin d, Real.exp (-(1 / (2 * σ ^ 2)) *
          ∑ i : Fin n, (⟪WithLp.toLp 2 (w j), D.parentVec j (xs i)⟫ ^ 2 -
            2 * xs i j * ⟪WithLp.toLp 2 (w j), D.parentVec j (xs i)⟫)) := by
  have hπσ : 0 < 2 * π * σ ^ 2 := by positivity
  have hdet_one : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det = σ ^ (2 * d) := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← pow_mul]
  have hinv_one : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hσ.ne'), one_smul, Matrix.mul_one]
  have hlik_fac : (2 * π) ^ (-(d : ℝ) / 2) *
      (((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) ^ (-(1 : ℝ) / 2) =
      (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) := by
    rw [hdet_one, ← Real.rpow_natCast σ (2 * d), ← Real.rpow_mul hσ.le]
    have h2 : σ ^ (-(d : ℝ)) = (σ ^ 2) ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]
      congr 1; ring
    rw [show ((2 * d : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -(d : ℝ) by push_cast; ring, h2,
      ← Real.mul_rpow (by positivity) (sq_nonneg σ)]
  have hlik_prod_fac : ((2 * π * σ ^ 2) ^ (-(d : ℝ) / 2)) ^ n =
      (2 * π * σ ^ 2) ^ (-((n * d : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hπσ.le]
    congr 1; push_cast; ring
  rw [semLikelihood_def]
  simp only [multivariateGaussianPDFReal_def, Fintype.card_fin, sub_zero, hlik_fac, hinv_one,
    map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, inner_smul_right,
    real_inner_self_eq_norm_sq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    hlik_prod_fac, ← Real.exp_sum]
  rw [mul_assoc ((2 * π * σ ^ 2) ^ (-((n * d : ℕ) : ℝ) / 2)), ← Real.exp_add]
  congr 2
  have hnorm_sq : ∀ i : Fin n, ‖xs i - (D.semMatrix w).toEuclideanLin (xs i)‖ ^ 2 =
      ‖xs i‖ ^ 2 + ∑ j : Fin d,
        (⟪WithLp.toLp 2 (w j), D.parentVec j (xs i)⟫ ^ 2 -
          2 * xs i j * ⟪WithLp.toLp 2 (w j), D.parentVec j (xs i)⟫) := fun i ↦ by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, CausalDAG.semMatrix_toEuclideanLin_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hconst (a : ℝ) : -((σ ^ 2)⁻¹ * a) / 2 = -(1 / (2 * σ ^ 2)) * a := by
    simp only [one_div, mul_inv_rev]; ring
  simp_rw [hconst, hnorm_sq, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), mul_add]
  simp only [one_div, mul_inv_rev]
  ring

private lemma weightPriorPDF_factor_eq (D : CausalDAG d) {σw : ℝ} (hσw : 0 < σw)
    (w : ∀ j : Fin d, D.ParentIdx j → ℝ) :
    weightPriorPDF D σw w =
      ∏ j : Fin d, (σw ^ (-(D.parentCount j : ℝ)) *
        (2 * π) ^ (-(D.parentCount j : ℝ) / 2) *
        Real.exp (-(1 / (2 * σw ^ 2)) * ‖WithLp.toLp 2 (w j)‖ ^ 2)) := by
  have hπ : 0 < 2 * π := by positivity
  rw [weightPriorPDF_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hv : ((σw ^ 2).toNNReal : ℝ) = σw ^ 2 := Real.coe_toNNReal _ (sq_nonneg σw)
  have hconst : (√(2 * π * σw ^ 2))⁻¹ ^ D.parentCount j =
      σw ^ (-(D.parentCount j : ℝ)) * (2 * π) ^ (-(D.parentCount j : ℝ) / 2) := by
    have h1 : (√(2 * π * σw ^ 2))⁻¹ = σw⁻¹ * (√(2 * π))⁻¹ := by
      rw [Real.sqrt_mul hπ.le, Real.sqrt_sq hσw.le, mul_inv_rev]
    rw [h1, mul_pow, inv_pow, Real.inv_sqrt_pow_eq_rpow hπ.le, ← Real.rpow_natCast σw,
      ← Real.rpow_neg hσw.le, D.parentCount_eq_card_parentIdx]
  simp only [gaussianPDFReal_def, sub_zero, hv]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← D.parentCount_eq_card_parentIdx, hconst, ← Real.exp_sum, PiLp.norm_sq_eq_of_L2]
  congr 2
  simp only [Real.norm_eq_abs, sq_abs, ← Finset.sum_div]
  rw [Finset.sum_neg_distrib]
  ring

/-- Exact factorization of the joint likelihood-prior integrand `semLikelihood * weightPriorPDF`
into the data-only prefactor times a product over `j : Fin d` of normalized multivariate Gaussian
densities `N(μ_w^{(j)}, Σ_w^{(j)})`. -/
theorem semLikelihood_mul_weightPriorPDF_eq (D : CausalDAG d) {σ σw : ℝ} (hσ : 0 < σ)
    (hσw : 0 < σw) (xs : Fin n → EuclideanSpace ℝ (Fin d))
    (w : ∀ j : Fin d, D.ParentIdx j → ℝ) :
    semLikelihood (D.semMatrix w) σ xs * weightPriorPDF D σw w =
      ((2 * π * σ ^ 2) ^ (-((n * d : ℕ) : ℝ) / 2) *
        Real.exp (-(∑ i : Fin n, ‖xs i‖ ^ 2) / (2 * σ ^ 2))) *
        ∏ j : Fin d,
          (σw ^ (-(D.parentCount j : ℝ)) *
            Real.exp (semPosteriorTBlock D σ σw xs j / 2) *
            Real.sqrt (semPosteriorSigmaBlock D σ σw xs j).det) *
            multivariateGaussianPDFReal (semPosteriorMuBlock D σ σw xs j)
              (semPosteriorSigmaBlock D σ σw xs j) (WithLp.toLp 2 (w j)) := by
  have hblock : ∀ j : Fin d,
      Real.exp (-(1 / (2 * σ ^ 2)) *
        ∑ i : Fin n, (⟪WithLp.toLp 2 (w j), D.parentVec j (xs i)⟫ ^ 2 -
          2 * xs i j * ⟪WithLp.toLp 2 (w j), D.parentVec j (xs i)⟫)) *
      (σw ^ (-(D.parentCount j : ℝ)) * (2 * π) ^ (-(D.parentCount j : ℝ) / 2) *
        Real.exp (-(1 / (2 * σw ^ 2)) * ‖WithLp.toLp 2 (w j)‖ ^ 2)) =
      (σw ^ (-(D.parentCount j : ℝ)) *
        Real.exp (semPosteriorTBlock D σ σw xs j / 2) *
        Real.sqrt (semPosteriorSigmaBlock D σ σw xs j).det) *
        multivariateGaussianPDFReal (semPosteriorMuBlock D σ σw xs j)
          (semPosteriorSigmaBlock D σ σw xs j) (WithLp.toLp 2 (w j)) := by
    intro j
    let Sj := semPosteriorSigmaBlock D σ σw xs j
    let bj := semPosteriorBBlock D σ xs j
    let μj := semPosteriorMuBlock D σ σw xs j
    let Aj := semPosteriorPrecisionBlock D σ σw xs j
    have hSj : Sj.PosDef := posDef_semPosteriorSigmaBlock D σ hσw xs j
    have hAj_inv : Sj⁻¹ = Aj := inv_semPosteriorSigmaBlock D σ hσw xs j
    have hμj_eq : Sj⁻¹.toEuclideanLin μj = bj := by
      have hmul : Sj⁻¹ * Sj = 1 := Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.mpr hSj.det_pos.ne')
      have hcomp := congrFun (congrArg DFunLike.coe
        (Matrix.toLpLin_mul_same (p := 2) Sj⁻¹ Sj)) bj
      simpa [μj, semPosteriorMuBlock_def, hmul] using hcomp.symm
    have hT_eq : ⟪μj, Sj⁻¹.toEuclideanLin μj⟫ = semPosteriorTBlock D σ σw xs j := by
      rw [hμj_eq, semPosteriorTBlock_def, real_inner_comm]
      rfl
    have hcomp_sq := gaussian_completion_of_square_sub hSj.inv.isHermitian
      (x := WithLp.toLp 2 (w j)) hμj_eq
    have hdet_cancel : Real.sqrt Sj.det * Sj.det ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.inv_sqrt_eq_rpow, mul_inv_cancel₀ (Real.sqrt_pos.mpr hSj.det_pos).ne']
    rw [multivariateGaussianPDFReal_def]
    dsimp only
    let E1 : ℝ := -(1 / (2 * σ ^ 2)) *
        ∑ i : Fin n, (⟪WithLp.toLp 2 (w j), D.parentVec j (xs i)⟫ ^ 2 -
          2 * xs i j * ⟪WithLp.toLp 2 (w j), D.parentVec j (xs i)⟫)
    let E2 : ℝ := -(1 / (2 * σw ^ 2)) * ‖WithLp.toLp 2 (w j)‖ ^ 2
    have hexp_alg : E1 + E2 = semPosteriorTBlock D σ σw xs j / 2 +
        -⟪WithLp.toLp 2 (w j) - μj, Sj⁻¹.toEuclideanLin (WithLp.toLp 2 (w j) - μj)⟫ / 2 := by
      have h1 := inner_semPosteriorPrecisionBlock_sub_bBlock D σ σw xs j
        (WithLp.toLp 2 (w j))
      change _ = -⟪WithLp.toLp 2 (w j), Aj.toEuclideanLin (WithLp.toLp 2 (w j))⟫ / 2 +
        ⟪bj, WithLp.toLp 2 (w j)⟫ at h1
      rw [← hAj_inv] at h1
      dsimp only [E1, E2]
      linarith
    calc Real.exp E1 * (σw ^ (-(D.parentCount j : ℝ)) * (2 * π) ^ (-(D.parentCount j : ℝ) / 2) *
          Real.exp E2)
        = σw ^ (-(D.parentCount j : ℝ)) * (2 * π) ^ (-(D.parentCount j : ℝ) / 2) *
            (Real.exp E1 * Real.exp E2) := by ring
      _ = σw ^ (-(D.parentCount j : ℝ)) * (2 * π) ^ (-(D.parentCount j : ℝ) / 2) *
            (Real.exp (semPosteriorTBlock D σ σw xs j / 2) *
              Real.exp (-⟪WithLp.toLp 2 (w j) - μj,
                Sj⁻¹.toEuclideanLin (WithLp.toLp 2 (w j) - μj)⟫ / 2)) := by
          rw [← Real.exp_add, ← Real.exp_add, hexp_alg]
      _ = (σw ^ (-(D.parentCount j : ℝ)) * Real.exp (semPosteriorTBlock D σ σw xs j / 2) *
            (Real.sqrt Sj.det * Sj.det ^ (-(1 : ℝ) / 2))) *
            (2 * π) ^ (-(Fintype.card (D.ParentIdx j) : ℝ) / 2) *
            Real.exp (-⟪WithLp.toLp 2 (w j) - μj,
              Sj⁻¹.toEuclideanLin (WithLp.toLp 2 (w j) - μj)⟫ / 2) := by
          rw [hdet_cancel, D.parentCount_eq_card_parentIdx]; ring
      _ = _ := by ring
  rw [semLikelihood_factor_eq D hσ xs w, weightPriorPDF_factor_eq D hσw w, mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ hblock j

/-- Integrability of `w ↦ semLikelihood (D.semMatrix w) σ xs * weightPriorPDF D σw w` against
Lebesgue measure whenever `0 < σ` and `0 < σw`. -/
theorem integrable_semLikelihood_mul_weightPriorPDF (D : CausalDAG d) {σ σw : ℝ} (hσ : 0 < σ)
    (hσw : 0 < σw) (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w : (j : Fin d) → D.ParentIdx j → ℝ ↦
      semLikelihood (D.semMatrix w) σ xs * weightPriorPDF D σw w) := by
  have heq : (fun w : (j : Fin d) → D.ParentIdx j → ℝ ↦
      semLikelihood (D.semMatrix w) σ xs * weightPriorPDF D σw w) =
      fun w ↦ ((2 * π * σ ^ 2) ^ (-((n * d : ℕ) : ℝ) / 2) *
        Real.exp (-(∑ i : Fin n, ‖xs i‖ ^ 2) / (2 * σ ^ 2))) *
        ∏ j : Fin d,
          (σw ^ (-(D.parentCount j : ℝ)) *
            Real.exp (semPosteriorTBlock D σ σw xs j / 2) *
            Real.sqrt (semPosteriorSigmaBlock D σ σw xs j).det) *
            multivariateGaussianPDFReal (semPosteriorMuBlock D σ σw xs j)
              (semPosteriorSigmaBlock D σ σw xs j) (WithLp.toLp 2 (w j)) :=
    funext (semLikelihood_mul_weightPriorPDF_eq D hσ hσw xs)
  rw [heq]
  refine Integrable.const_mul ?_ _
  have hvol : (volume : Measure ((j : Fin d) → D.ParentIdx j → ℝ)) =
      Measure.pi (fun j : Fin d ↦ (volume : Measure (D.ParentIdx j → ℝ))) :=
    volume_pi.symm
  rw [hvol]
  refine Integrable.fintype_prod_dep (f := fun j (wj : D.ParentIdx j → ℝ) ↦
    (σw ^ (-(D.parentCount j : ℝ)) *
      Real.exp (semPosteriorTBlock D σ σw xs j / 2) *
      Real.sqrt (semPosteriorSigmaBlock D σ σw xs j).det) *
      multivariateGaussianPDFReal (semPosteriorMuBlock D σ σw xs j)
        (semPosteriorSigmaBlock D σ σw xs j) (WithLp.toLp 2 wj)) fun j ↦ ?_
  have hint_euc := (integrable_and_integral_multivariateGaussianPDFReal
    (semPosteriorMuBlock D σ σw xs j) (posDef_semPosteriorSigmaBlock D σ hσw xs j)).1
  have hint_pi : Integrable (fun wj : D.ParentIdx j → ℝ ↦
      multivariateGaussianPDFReal (semPosteriorMuBlock D σ σw xs j)
        (semPosteriorSigmaBlock D σ σw xs j) (WithLp.toLp 2 wj)) volume :=
    ((PiLp.volume_preserving_toLp (D.ParentIdx j)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding).mpr hint_euc
  exact hint_pi.const_mul _

/-- **Exact Gaussian marginal likelihood formula** (Section 2.2, restoring the model-dependent
prior factor `σ_w^{-\|S\|_0}`): for `0 < σ` and `0 < σw`,
`semMarginalLikelihood D σ σw xs` equals
`(2π σ²)^{-nd/2} exp(-∑‖X_i‖²/(2σ²)) σ_w^{-\|S\|_0} exp(½ ∑ T^{(j)}) ∏ √det Σ_w^{(j)}`. -/
theorem semMarginalLikelihood_eq (D : CausalDAG d) {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    semMarginalLikelihood D σ σw xs =
      (2 * π * σ ^ 2) ^ (-((n * d : ℕ) : ℝ) / 2) *
        Real.exp (-(∑ i : Fin n, ‖xs i‖ ^ 2) / (2 * σ ^ 2)) *
        σw ^ (-(D.edgeCount : ℝ)) *
        Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, semPosteriorTBlock D σ σw xs j) *
        ∏ j : Fin d, Real.sqrt (semPosteriorSigmaBlock D σ σw xs j).det := by
  have heq : (fun w : (j : Fin d) → D.ParentIdx j → ℝ ↦
      semLikelihood (D.semMatrix w) σ xs * weightPriorPDF D σw w) =
      fun w ↦ ((2 * π * σ ^ 2) ^ (-((n * d : ℕ) : ℝ) / 2) *
        Real.exp (-(∑ i : Fin n, ‖xs i‖ ^ 2) / (2 * σ ^ 2))) *
        ∏ j : Fin d,
          (σw ^ (-(D.parentCount j : ℝ)) *
            Real.exp (semPosteriorTBlock D σ σw xs j / 2) *
            Real.sqrt (semPosteriorSigmaBlock D σ σw xs j).det) *
            multivariateGaussianPDFReal (semPosteriorMuBlock D σ σw xs j)
              (semPosteriorSigmaBlock D σ σw xs j) (WithLp.toLp 2 (w j)) :=
    funext (semLikelihood_mul_weightPriorPDF_eq D hσ hσw xs)
  rw [semMarginalLikelihood_def, heq, integral_const_mul,
    integral_fintype_prod_volume_eq_prod (fun j (wj : D.ParentIdx j → ℝ) ↦
      (σw ^ (-(D.parentCount j : ℝ)) *
        Real.exp (semPosteriorTBlock D σ σw xs j / 2) *
        Real.sqrt (semPosteriorSigmaBlock D σ σw xs j).det) *
        multivariateGaussianPDFReal (semPosteriorMuBlock D σ σw xs j)
          (semPosteriorSigmaBlock D σ σw xs j) (WithLp.toLp 2 wj))]
  have hfactor : ∀ j : Fin d,
      ∫ wj : D.ParentIdx j → ℝ,
        (σw ^ (-(D.parentCount j : ℝ)) *
          Real.exp (semPosteriorTBlock D σ σw xs j / 2) *
          Real.sqrt (semPosteriorSigmaBlock D σ σw xs j).det) *
          multivariateGaussianPDFReal (semPosteriorMuBlock D σ σw xs j)
            (semPosteriorSigmaBlock D σ σw xs j) (WithLp.toLp 2 wj) =
        σw ^ (-(D.parentCount j : ℝ)) *
          Real.exp (semPosteriorTBlock D σ σw xs j / 2) *
          Real.sqrt (semPosteriorSigmaBlock D σ σw xs j).det := fun j ↦ by
    rw [integral_const_mul]
    have hint1 : ∫ wj : D.ParentIdx j → ℝ,
        multivariateGaussianPDFReal (semPosteriorMuBlock D σ σw xs j)
          (semPosteriorSigmaBlock D σ σw xs j) (WithLp.toLp 2 wj) = 1 := by
      have hmp := (PiLp.volume_preserving_toLp (D.ParentIdx j)).integral_comp
        (MeasurableEquiv.toLp 2 (D.ParentIdx j → ℝ)).measurableEmbedding
        (multivariateGaussianPDFReal (semPosteriorMuBlock D σ σw xs j)
          (semPosteriorSigmaBlock D σ σw xs j))
      change ∫ wj : D.ParentIdx j → ℝ,
          multivariateGaussianPDFReal (semPosteriorMuBlock D σ σw xs j)
            (semPosteriorSigmaBlock D σ σw xs j) (WithLp.toLp 2 wj) = 1
      rw [hmp]
      exact (integrable_and_integral_multivariateGaussianPDFReal
        (semPosteriorMuBlock D σ σw xs j) (posDef_semPosteriorSigmaBlock D σ hσw xs j)).2
    rw [hint1, mul_one]
  simp_rw [hfactor, Finset.prod_mul_distrib]
  have hσw_pow : ∏ j : Fin d, σw ^ (-(D.parentCount j : ℝ)) = σw ^ (-(D.edgeCount : ℝ)) := by
    rw [← Real.rpow_sum_of_pos hσw]
    congr 1
    rw [Finset.sum_neg_distrib, ← Nat.cast_sum, D.sum_parentCount_eq_edgeCount]
  have hexp_sum : ∏ j : Fin d, Real.exp (semPosteriorTBlock D σ σw xs j / 2) =
      Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, semPosteriorTBlock D σ σw xs j) := by
    rw [← Real.exp_sum, ← Finset.sum_div]
    congr 1
    ring
  rw [hσw_pow, hexp_sum]
  ring

/-- The marginal likelihood of every DAG is strictly positive whenever `0 < σ` and `0 < σw`. -/
theorem semMarginalLikelihood_pos (D : CausalDAG d) {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) : 0 < semMarginalLikelihood D σ σw xs := by
  rw [semMarginalLikelihood_eq D hσ hσw xs]
  have hdet : ∀ j : Fin d, 0 < Real.sqrt (semPosteriorSigmaBlock D σ σw xs j).det := fun j ↦
    Real.sqrt_pos.mpr (posDef_semPosteriorSigmaBlock D σ hσw xs j).det_pos
  have hprod : 0 < ∏ j : Fin d, Real.sqrt (semPosteriorSigmaBlock D σ σw xs j).det :=
    Finset.prod_pos fun j _ ↦ hdet j
  positivity

/-- **Exact full conditional weight posterior density** (Section 2.2): given `D` and `xs`,
`f(X^n | S, w) π(w | S) / f(X^n | S)` equals the product over `j : Fin d` of normalized
multivariate Gaussian densities `N(μ_w^{(j)}, Σ_w^{(j)})`. -/
theorem semWeightPosteriorPDF_eq (D : CausalDAG d) {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (w : ∀ j : Fin d, D.ParentIdx j → ℝ) :
    semLikelihood (D.semMatrix w) σ xs * weightPriorPDF D σw w /
        semMarginalLikelihood D σ σw xs =
      ∏ j : Fin d, multivariateGaussianPDFReal (semPosteriorMuBlock D σ σw xs j)
        (semPosteriorSigmaBlock D σ σw xs j) (WithLp.toLp 2 (w j)) := by
  have hσw_pow : ∏ j : Fin d, σw ^ (-(D.parentCount j : ℝ)) = σw ^ (-(D.edgeCount : ℝ)) := by
    rw [← Real.rpow_sum_of_pos hσw]
    congr 1
    rw [Finset.sum_neg_distrib, ← Nat.cast_sum, D.sum_parentCount_eq_edgeCount]
  have hexp_sum : ∏ j : Fin d, Real.exp (semPosteriorTBlock D σ σw xs j / 2) =
      Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, semPosteriorTBlock D σ σw xs j) := by
    rw [← Real.exp_sum, ← Finset.sum_div]
    congr 1
    ring
  have hnum : semLikelihood (D.semMatrix w) σ xs * weightPriorPDF D σw w =
      semMarginalLikelihood D σ σw xs *
        ∏ j : Fin d, multivariateGaussianPDFReal (semPosteriorMuBlock D σ σw xs j)
          (semPosteriorSigmaBlock D σ σw xs j) (WithLp.toLp 2 (w j)) := by
    rw [semLikelihood_mul_weightPriorPDF_eq D hσ hσw xs w, semMarginalLikelihood_eq D hσ hσw xs,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      hσw_pow, hexp_sum]
    ring
  rw [hnum, mul_div_cancel_left₀ _ (semMarginalLikelihood_pos D hσ hσw xs).ne']

/-- The posterior probability of every DAG is strictly positive whenever `0 < σ` and `0 < σw`. -/
theorem semPosterior_pos (D : CausalDAG d) {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) : 0 < semPosterior D σ σw xs := by
  rw [semPosterior_def]
  have hden : 0 < ∑ D' : CausalDAG d, semMarginalLikelihood D' σ σw xs :=
    Finset.sum_pos (fun D' _ ↦ semMarginalLikelihood_pos D' hσ hσw xs) (CausalDAG.univ_nonempty d)
  exact div_pos (semMarginalLikelihood_pos D hσ hσw xs) hden

/-- The posterior probabilities over all DAGs in `CausalDAG d` sum to `1`. -/
theorem sum_semPosterior_eq_one {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ D : CausalDAG d, semPosterior D σ σw xs = 1 := by
  simp only [semPosterior_def, ← Finset.sum_div]
  have hden : ∑ D' : CausalDAG d, semMarginalLikelihood D' σ σw xs ≠ 0 :=
    (Finset.sum_pos (fun D' _ ↦ semMarginalLikelihood_pos D' hσ hσw xs)
      (CausalDAG.univ_nonempty d)).ne'
  exact div_self hden

/-- Whenever `2 ≤ d`, `0 < σ`, and `0 < σw`, every DAG receives posterior probability strictly
less than `1`. -/
theorem semPosterior_lt_one {D : CausalDAG d} (hd : 2 ≤ d) {σ σw : ℝ} (hσ : 0 < σ)
    (hσw : 0 < σw) (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    semPosterior D σ σw xs < 1 := by
  let _ : Nontrivial (CausalDAG d) :=
    Fintype.one_lt_card_iff_nontrivial.mp (CausalDAG.two_le_card_of_two_le hd)
  obtain ⟨D', hne⟩ := exists_ne D
  have hsum : ∑ D'' : CausalDAG d, semPosterior D'' σ σw xs = 1 :=
    sum_semPosterior_eq_one hσ hσw xs
  have hle : semPosterior D σ σw xs + semPosterior D' σ σw xs ≤
      ∑ D'' : CausalDAG d, semPosterior D'' σ σw xs := by
    have hsub : ({D, D'} : Finset (CausalDAG d)) ⊆ Finset.univ := Finset.subset_univ _
    have hle' := Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun x _ _ ↦ (semPosterior_pos x hσ hσw xs).le
    rwa [Finset.sum_pair hne.symm] at hle'
  linarith [semPosterior_pos D' hσ hσw xs]

end BayesianMarginalization

end

end Papers.arxiv_2507_16529
