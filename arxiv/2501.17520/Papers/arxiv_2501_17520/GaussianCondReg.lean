module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520, https://arxiv.org/abs/2501.17520v5. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17520.Defs
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian Conditional Regression and Additive Innovation (`arXiv:2501.17520`)

Gaussian single-coordinate conditional regression parameters (`gaussianCoordRegMean`,
`gaussianCoordRegSlope`, `gaussianCoordCondVar`), Gaussian residual law (`hasLaw_gaussianResidual`),
additive innovation for multivariate Gaussian vectors, and the shared
non-degenerate bivariate Gaussian witness carrier from Angel Reyero-Lobo, Pierre Neuvial, and
Bertrand Thirion, *Conditional Feature Importance revisited: Double Robustness, Efficiency and
Inference* (`aistat_sobol-CPI.tex`, `arXiv:2501.17520`).

## Main declarations

- **Gaussian conditional regression parameters and residual law**:
  `gaussianCoordRegMean`, `gaussianCoordRegSlope`, `gaussianCoordCondVar`,
  `gaussianCoordRegSlope_eq_submatrix_mul`, `gaussianCoordRegMean_eq_add_dotProduct`,
  `gaussianCoordRegSlope_of_posDef`, `gaussianCoordRegMean_of_posDef`,
  `gaussianCoordCondVar_of_posDef`, `gaussianCoordCondVar_nonneg`,
  `hasLaw_coordSplitCLM`, `hasLaw_gaussianResidual`.
- **Gaussian additive innovation**:
  `hasAdditiveInnovation_of_hasLaw_multivariateGaussian`.
- **Shared bivariate Gaussian carrier on `Fin 2`**:
  `bivariateGaussianCov`, `bivariateGaussianMeasure`, `bivariateGaussianCov_posDef`,
  `hasLaw_fst_bivariateGaussianMeasure`, `hasLaw_snd_bivariateGaussianMeasure`,
  `indepFun_fst_snd_bivariateGaussianMeasure`, `gaussianCoordCondVar_bivariateGaussianCov`,
  `bivariateGaussian_witness_hasAdditiveInnovation`, `bivariateGaussian_witness_hasAdditiveNoise`.

## Source correspondence

- `aistat_sobol-CPI.tex`:
  - Section 3.1 (`\label{lemma:GaussianAss}`, line 313) & Appendix C.1 (lines 809–819):
    `gaussianCoordRegMean`, `gaussianCoordRegSlope`, `gaussianCoordCondVar`,
    `hasLaw_gaussianResidual`, `hasAdditiveInnovation_of_hasLaw_multivariateGaussian`.
  - Section 3.2 (lines 440–442) & Appendix D.5 (lines 1031–1034):
    `gaussianCoordRegMean_of_posDef`, `gaussianCoordCondVar_of_posDef`,
    `gaussianCoordRegMean_zero_eq_dotProduct`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

@[expose] public section

namespace Papers.arxiv_2501_17520

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Topology

/-! ### 1. Gaussian conditional regression parameters and additive innovation -/

section GaussianCondReg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conditional expectation `E[X^j | X^{-j} = xMinus]` for a multivariate Gaussian `N(μ, S)`,
defined via `EuclideanSpace.gaussianCondMean` transported by `coordSplitEquiv j`. -/
noncomputable def gaussianCoordRegMean (j : ι) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (xMinus : EuclideanSpace ℝ {l : ι // l ≠ j}) : ℝ :=
  EuclideanSpace.gaussianCondMean (coordSplitCLM j μ)
    (S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm) xMinus ()

/-- Definitional equality for `gaussianCoordRegMean`. -/
theorem gaussianCoordRegMean_def (j : ι) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (xMinus : EuclideanSpace ℝ {l : ι // l ≠ j}) :
    gaussianCoordRegMean j μ S xMinus =
      EuclideanSpace.gaussianCondMean (coordSplitCLM j μ)
        (S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm) xMinus () := rfl

/-- Linear regression slope vector of `X^j` on `X^{-j}` for a multivariate Gaussian with
covariance `S`, defined via `EuclideanSpace.gaussianCondMean` transported by `coordSplitEquiv j`. -/
noncomputable def gaussianCoordRegSlope (j : ι) (S : Matrix ι ι ℝ)
    (l : {l : ι // l ≠ j}) : ℝ :=
  EuclideanSpace.gaussianCondMean (0 : EuclideanSpace ℝ (Unit ⊕ {l : ι // l ≠ j}))
    (S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm)
    (EuclideanSpace.single l 1) ()

/-- Definitional equality for `gaussianCoordRegSlope`. -/
theorem gaussianCoordRegSlope_def (j : ι) (S : Matrix ι ι ℝ) (l : {l : ι // l ≠ j}) :
    gaussianCoordRegSlope j S l =
      EuclideanSpace.gaussianCondMean (0 : EuclideanSpace ℝ (Unit ⊕ {l : ι // l ≠ j}))
        (S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm)
        (EuclideanSpace.single l 1) () := rfl

/-- Conditional variance `Var(X^j | X^{-j})` for a multivariate Gaussian with covariance `S`,
defined via `Matrix.gaussianCondCov` transported by `coordSplitEquiv j`. -/
noncomputable def gaussianCoordCondVar (j : ι) (S : Matrix ι ι ℝ) : ℝ :=
  Matrix.gaussianCondCov (S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm) () ()

/-- Definitional equality for `gaussianCoordCondVar`. -/
theorem gaussianCoordCondVar_def (j : ι) (S : Matrix ι ι ℝ) :
    gaussianCoordCondVar j S =
      Matrix.gaussianCondCov
        (S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm) () () := rfl

/-- Block-matrix formula for `gaussianCoordRegSlope`. -/
theorem gaussianCoordRegSlope_eq_submatrix_mul (j : ι) (S : Matrix ι ι ℝ)
    (l : {l : ι // l ≠ j}) :
    let SSplit := S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm
    gaussianCoordRegSlope j S l =
      (SSplit.submatrix Sum.inl Sum.inr *
        (SSplit.submatrix Sum.inr Sum.inr).covariancePseudoInverse) () l := by
  intro SSplit
  rw [gaussianCoordRegSlope_def, EuclideanSpace.gaussianCondMean_def]
  simp only [EuclideanSpace.sumEquivProd, map_zero, Prod.fst_zero, Prod.snd_zero, zero_add,
    sub_zero]
  change ((SSplit.submatrix Sum.inl Sum.inr *
      (SSplit.submatrix Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin
    (EuclideanSpace.single l (1 : ℝ))).ofLp () = _
  rw [Matrix.ofLp_toLpLin]
  change (∑ x : {l : ι // l ≠ j},
      (SSplit.submatrix Sum.inl Sum.inr *
        (SSplit.submatrix Sum.inr Sum.inr).covariancePseudoInverse) () x *
      (EuclideanSpace.single l (1 : ℝ)).ofLp x) = _
  simp [PiLp.single_apply]

/-- Explicit affine representation `μ j + (xMinus - dropCoord j μ) ⬝ᵥ slope` of
`gaussianCoordRegMean`. -/
theorem gaussianCoordRegMean_eq_add_dotProduct (j : ι) (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (xMinus : EuclideanSpace ℝ {l : ι // l ≠ j}) :
    gaussianCoordRegMean j μ S xMinus =
      μ j + (xMinus.ofLp - (dropCoord j μ).ofLp) ⬝ᵥ gaussianCoordRegSlope j S := by
  let SSplit := S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm
  let M := SSplit.submatrix Sum.inl Sum.inr *
    (SSplit.submatrix Sum.inr Sum.inr).covariancePseudoInverse
  rw [gaussianCoordRegMean_def, EuclideanSpace.gaussianCondMean_def]
  change (EuclideanSpace.sumEquivProd (coordSplitCLM j μ)).1 () +
      (M.toEuclideanLin (xMinus - (EuclideanSpace.sumEquivProd (coordSplitCLM j μ)).2)).ofLp () = _
  rw [sumEquivProd_coordSplitCLM_fst, sumEquivProd_coordSplitCLM_snd, Matrix.ofLp_toLpLin]
  congr 1
  simp only [dotProduct]
  change ∑ l : {l : ι // l ≠ j}, M () l * (xMinus.ofLp l - (dropCoord j μ).ofLp l) =
    ∑ l : {l : ι // l ≠ j},
      (xMinus.ofLp l - (dropCoord j μ).ofLp l) * gaussianCoordRegSlope j S l
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [gaussianCoordRegSlope_eq_submatrix_mul]
  exact mul_comm _ _

/-- Centered Gaussian conditional regression mean equals `xMinus.ofLp ⬝ᵥ slope`. -/
theorem gaussianCoordRegMean_zero_eq_dotProduct (j : ι) (S : Matrix ι ι ℝ)
    (xMinus : EuclideanSpace ℝ {l : ι // l ≠ j}) :
    gaussianCoordRegMean j 0 S xMinus = xMinus.ofLp ⬝ᵥ gaussianCoordRegSlope j S := by
  rw [gaussianCoordRegMean_eq_add_dotProduct]
  simp

/-- Measurability of `gaussianCoordRegMean j μ S`. -/
@[fun_prop]
theorem measurable_gaussianCoordRegMean (j : ι) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measurable (gaussianCoordRegMean j μ S) := by
  have h : gaussianCoordRegMean j μ S =
      fun xMinus ↦ μ j + (xMinus.ofLp - (dropCoord j μ).ofLp) ⬝ᵥ gaussianCoordRegSlope j S :=
    funext (gaussianCoordRegMean_eq_add_dotProduct j μ S)
  rw [h]
  refine measurable_const.add ?_
  simp only [dotProduct, Pi.sub_apply]
  exact Finset.measurable_sum _ fun l _ ↦
    (((measurable_eval_euclideanSpace l).sub measurable_const).mul measurable_const)

/-- Ordinary inverse formula for `gaussianCoordRegSlope` when the submatrix `S_{-j,-j}` is
positive definite. -/
theorem gaussianCoordRegSlope_of_posDef (j : ι) {S : Matrix ι ι ℝ}
    (hSMinus : (S.submatrix (Subtype.val : {l : ι // l ≠ j} → ι) Subtype.val).PosDef)
    (l : {l : ι // l ≠ j}) :
    gaussianCoordRegSlope j S l =
      ∑ k : {l : ι // l ≠ j}, S j k.1 * (S.submatrix Subtype.val Subtype.val)⁻¹ k l := by
  let SSplit := S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm
  have hSub22 : SSplit.submatrix Sum.inr Sum.inr = S.submatrix Subtype.val Subtype.val := by
    ext a b; rfl
  have hSub22PD : (SSplit.submatrix Sum.inr Sum.inr).PosDef := hSub22 ▸ hSMinus
  rw [gaussianCoordRegSlope_eq_submatrix_mul,
    Matrix.covariancePseudoInverse_of_posDef hSub22PD, hSub22, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Ordinary Schur-inverse formula for `gaussianCoordRegMean` when `S_{-j,-j}` is positive
definite. -/
theorem gaussianCoordRegMean_of_posDef (j : ι) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hSMinus : (S.submatrix (Subtype.val : {l : ι // l ≠ j} → ι) Subtype.val).PosDef)
    (xMinus : EuclideanSpace ℝ {l : ι // l ≠ j}) :
    gaussianCoordRegMean j μ S xMinus =
      μ j + ∑ l : {l : ι // l ≠ j},
        (xMinus l - μ l.1) *
          (∑ k : {l : ι // l ≠ j}, S j k.1 * (S.submatrix Subtype.val Subtype.val)⁻¹ k l) := by
  rw [gaussianCoordRegMean_eq_add_dotProduct]
  congr 1
  simp only [dotProduct, Pi.sub_apply, dropCoord_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [gaussianCoordRegSlope_of_posDef j hSMinus l]

/-- Ordinary Schur-complement formula for `gaussianCoordCondVar` when `S_{-j,-j}` is positive
definite. -/
theorem gaussianCoordCondVar_of_posDef (j : ι) {S : Matrix ι ι ℝ}
    (hSMinus : (S.submatrix (Subtype.val : {l : ι // l ≠ j} → ι) Subtype.val).PosDef) :
    gaussianCoordCondVar j S =
      S j j - ∑ k : {l : ι // l ≠ j}, ∑ l : {l : ι // l ≠ j},
        S j k.1 * (S.submatrix Subtype.val Subtype.val)⁻¹ k l * S l.1 j := by
  let SSplit := S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm
  have hSub22 : SSplit.submatrix Sum.inr Sum.inr = S.submatrix Subtype.val Subtype.val := by
    ext a b; rfl
  have hSub22PD : (SSplit.submatrix Sum.inr Sum.inr).PosDef := hSub22 ▸ hSMinus
  rw [gaussianCoordCondVar_def, Matrix.gaussianCondCov_of_posDef hSub22PD, hSub22]
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

/-- Nonnegativity of `gaussianCoordCondVar` when the covariance matrix `S` is positive
semidefinite. -/
theorem gaussianCoordCondVar_nonneg (j : ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    0 ≤ gaussianCoordCondVar j S := by
  have hSplit : (S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm).PosSemidef :=
    hS.submatrix _
  exact hSplit.gaussianCondCov.diag_nonneg

/-- Splitting a multivariate Gaussian random vector `X` via `coordSplitCLM j` yields a multivariate
Gaussian with the reindexed mean and covariance. -/
theorem hasLaw_coordSplitCLM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (j : ι) (hX : HasLaw X (multivariateGaussian μ S) P) (hS : S.PosSemidef) :
    HasLaw (fun ω ↦ coordSplitCLM j (X ω))
      (multivariateGaussian (coordSplitCLM j μ)
        (S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm)) P := by
  have hmap : (multivariateGaussian μ S).map (coordSplitCLM j) =
      multivariateGaussian (coordSplitCLM j μ)
        (S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm) := by
    change (multivariateGaussian μ S).map
        (fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 fun k ↦ x.ofLp ((coordSplitEquiv j).symm k)) =
      multivariateGaussian (WithLp.toLp 2 fun k ↦ μ.ofLp ((coordSplitEquiv j).symm k))
        (S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm)
    exact TauCeti.Probability.map_comp_multivariateGaussian μ hS (coordSplitEquiv j).symm
  exact (HasLaw.mk (coordSplitCLM j).continuous.measurable.aemeasurable hmap).fun_comp hX

private noncomputable def gaussianResidualTestVec (j : ι) (S : Matrix ι ι ℝ) :
    EuclideanSpace ℝ (Unit ⊕ {l : ι // l ≠ j}) :=
  WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) fun l ↦ -gaussianCoordRegSlope j S l)

private lemma gaussianResidual_eq_inner (j : ι) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    x j - gaussianCoordRegMean j μ S (dropCoord j x) =
      ⟪gaussianResidualTestVec j S, coordSplitCLM j x - coordSplitCLM j μ⟫ := by
  rw [gaussianCoordRegMean_eq_add_dotProduct, PiLp.inner_apply, Fintype.sum_sum_type,
    Fintype.sum_unique]
  simp only [gaussianResidualTestVec, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr,
    PiLp.sub_apply, coordSplitCLM_apply, coordSplitEquiv_symm_inl, coordSplitEquiv_symm_inr,
    RCLike.inner_apply, starRingEnd_apply, star_trivial, one_mul, dotProduct,
    Pi.sub_apply, dropCoord_apply, neg_mul, Finset.sum_neg_distrib, mul_comm]
  ring

private lemma mulVec_gaussianResidualTestVec_inr (j : ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (k : {l : ι // l ≠ j}) :
    let SSplit := S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm
    SSplit.mulVec (gaussianResidualTestVec j S).ofLp (Sum.inr k) = 0 := by
  intro SSplit
  have hSSplit : SSplit.PosSemidef := hS.submatrix _
  have hAB := hSSplit.toBlocks₁₂_mul_covariancePseudoInverse_mul
  have hentry : (SSplit.toBlocks₁₂ * SSplit.toBlocks₂₂.covariancePseudoInverse *
      SSplit.toBlocks₂₂) () k = SSplit.toBlocks₁₂ () k :=
    congrFun (congrFun hAB ()) k
  rw [Matrix.mul_assoc, Matrix.mul_apply] at hentry
  simp only [Matrix.toBlocks₁₂_eq_submatrix, Matrix.toBlocks₂₂_eq_submatrix] at hentry
  have hsymm22 : ∀ l : {l : ι // l ≠ j},
      SSplit.submatrix Sum.inr Sum.inr l k = SSplit (Sum.inr k) (Sum.inr l) := fun l ↦ by
    simpa using hSSplit.isHermitian.apply (Sum.inr k) (Sum.inr l)
  have hsymm12 : SSplit.submatrix Sum.inl Sum.inr () k = SSplit (Sum.inr k) (Sum.inl ()) := by
    simpa using hSSplit.isHermitian.apply (Sum.inr k) (Sum.inl ())
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    gaussianResidualTestVec, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, mul_one, mul_neg,
    Finset.sum_neg_distrib]
  rw [← hsymm12, ← hentry]
  change (∑ x : {l : ι // l ≠ j},
      SSplit (Sum.inl ()) (Sum.inr x) *
        ((SSplit.submatrix Sum.inr Sum.inr).covariancePseudoInverse *
          SSplit.submatrix Sum.inr Sum.inr) x k) +
      -(∑ l : {l : ι // l ≠ j}, SSplit (Sum.inr k) (Sum.inr l) * gaussianCoordRegSlope j S l) = 0
  have heq : (∑ x : {l : ι // l ≠ j},
      SSplit (Sum.inl ()) (Sum.inr x) *
        ((SSplit.submatrix Sum.inr Sum.inr).covariancePseudoInverse *
          SSplit.submatrix Sum.inr Sum.inr) x k) =
      ∑ l : {l : ι // l ≠ j}, SSplit (Sum.inr k) (Sum.inr l) * gaussianCoordRegSlope j S l := by
    simp_rw [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [gaussianCoordRegSlope_eq_submatrix_mul, hsymm22 l, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change SSplit (Sum.inl ()) (Sum.inr x) *
        ((SSplit.submatrix Sum.inr Sum.inr).covariancePseudoInverse x l *
          SSplit (Sum.inr k) (Sum.inr l)) =
      SSplit (Sum.inr k) (Sum.inr l) *
        (SSplit (Sum.inl ()) (Sum.inr x) *
          (SSplit.submatrix Sum.inr Sum.inr).covariancePseudoInverse x l)
    ring
  rw [heq]
  ring

private lemma dotProduct_mulVec_gaussianResidualTestVec (j : ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    let SSplit := S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm
    (gaussianResidualTestVec j S).ofLp ⬝ᵥ SSplit.mulVec (gaussianResidualTestVec j S).ofLp =
      gaussianCoordCondVar j S := by
  intro SSplit
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
  have hzero : ∑ k : {l : ι // l ≠ j},
      (gaussianResidualTestVec j S).ofLp (Sum.inr k) *
        SSplit.mulVec (gaussianResidualTestVec j S).ofLp (Sum.inr k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [mulVec_gaussianResidualTestVec_inr j hS k, mul_zero]
  rw [hzero, add_zero]
  simp only [gaussianResidualTestVec, PiLp.toLp_apply, Sum.elim_inl, one_mul,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inr,
    mul_neg, Finset.sum_neg_distrib]
  rw [gaussianCoordCondVar_def, Matrix.gaussianCondCov_def]
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply, Finset.sum_mul]
  change SSplit (Sum.inl ()) (Sum.inl ()) * 1 +
      -(∑ l : {l : ι // l ≠ j}, SSplit (Sum.inl ()) (Sum.inr l) * gaussianCoordRegSlope j S l) =
    S ((coordSplitEquiv j).symm (Sum.inl ())) ((coordSplitEquiv j).symm (Sum.inl ())) -
      ∑ x : {l : ι // l ≠ j}, ∑ i : {l : ι // l ≠ j},
        SSplit (Sum.inl ()) (Sum.inr i) *
          (SSplit.submatrix Sum.inr Sum.inr).covariancePseudoInverse i x *
          SSplit (Sum.inr x) (Sum.inl ())
  rw [mul_one, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [gaussianCoordRegSlope_eq_submatrix_mul]
  change -(SSplit (Sum.inl ()) (Sum.inr l) *
      (SSplit.submatrix Sum.inl Sum.inr *
        (SSplit.submatrix Sum.inr Sum.inr).covariancePseudoInverse) () l) =
    -(∑ x : {l : ι // l ≠ j},
        SSplit (Sum.inl ()) (Sum.inr x) *
          (SSplit.submatrix Sum.inr Sum.inr).covariancePseudoInverse x l *
          SSplit (Sum.inr l) (Sum.inl ()))
  rw [Matrix.mul_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsym : SSplit (Sum.inl ()) (Sum.inr l) = SSplit (Sum.inr l) (Sum.inl ()) :=
    ((hS.submatrix (coordSplitEquiv j).symm).isHermitian.apply (Sum.inl ()) (Sum.inr l)).symm
  rw [hsym]
  simp only [Matrix.submatrix_apply]
  ring

/-- The conditional regression residual `X^j - gaussianCoordRegMean j μ S (dropCoord j X)` of a
multivariate Gaussian `X ~ N(μ, S)` has centered univariate Gaussian law with variance
`gaussianCoordCondVar j S`. -/
theorem hasLaw_gaussianResidual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (j : ι) (hX : HasLaw X (multivariateGaussian μ S) P) (hS : S.PosSemidef) :
    HasLaw (fun ω ↦ X ω j - gaussianCoordRegMean j μ S (dropCoord j (X ω)))
      (gaussianReal 0 (.mk (gaussianCoordCondVar j S) (gaussianCoordCondVar_nonneg j hS))) P := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let SSplit := S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm
  have hSSplit : SSplit.PosSemidef := hS.submatrix _
  have hSplit := hasLaw_coordSplitCLM j hX hS
  let L : StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ {l : ι // l ≠ j})) :=
    innerSL ℝ (gaussianResidualTestVec j S)
  have hLlaw : HasLaw (fun z ↦ L z)
      (gaussianReal ⟪gaussianResidualTestVec j S, coordSplitCLM j μ⟫
        (.mk (gaussianCoordCondVar j S) (gaussianCoordCondVar_nonneg j hS)))
      (multivariateGaussian (coordSplitCLM j μ) SSplit) := by
    refine ⟨L.continuous.measurable.aemeasurable, ?_⟩
    rw [IsGaussian.map_eq_gaussianReal L,
      L.integral_comp_id_comm
        (IsGaussian.integrable_id (μ := multivariateGaussian (coordSplitCLM j μ) SSplit)),
      integral_id_multivariateGaussian]
    congr 1
    apply NNReal.coe_injective
    have hvar : Var[L; multivariateGaussian (coordSplitCLM j μ) SSplit] =
        gaussianCoordCondVar j S := by
      have hLfun : (L : EuclideanSpace ℝ (Unit ⊕ {l : ι // l ≠ j}) → ℝ) =
          fun u ↦ ⟪gaussianResidualTestVec j S, u⟫ := rfl
      rw [← covariance_self L.continuous.measurable.aemeasurable, hLfun,
        ← covarianceBilin_apply_eq_cov
          (IsGaussian.memLp_two_id (μ := multivariateGaussian (coordSplitCLM j μ) SSplit)),
        covarianceBilin_multivariateGaussian hSSplit]
      exact dotProduct_mulVec_gaussianResidualTestVec j hS
    rw [hvar, Real.coe_toNNReal _ (gaussianCoordCondVar_nonneg j hS)]
    rfl
  have hShift := gaussianReal_sub_const (hLlaw.comp hSplit)
    ⟪gaussianResidualTestVec j S, coordSplitCLM j μ⟫
  rw [sub_self] at hShift
  refine hShift.congr (.of_forall fun ω ↦ ?_)
  simp only [Function.comp_apply, L, innerSL_apply_apply]
  rw [← inner_sub_right, gaussianResidual_eq_inner]

/-- Every multivariate Gaussian random vector satisfies `HasAdditiveInnovation` at every coordinate
`j` with regression function `gaussianCoordRegMean j μ S`, including singular covariances. -/
theorem hasAdditiveInnovation_of_hasLaw_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (j : ι) (hX : HasLaw X (multivariateGaussian μ S) P) (hS : S.PosSemidef) :
    HasAdditiveInnovation P X j (gaussianCoordRegMean j μ S) := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hSplit := hasLaw_coordSplitCLM j hX hS
  have hRes := hSplit.indepFun_gaussianResidual
  have hProj : Measurable (fun v : EuclideanSpace ℝ Unit ↦ v ()) :=
    measurable_eval_euclideanSpace ()
  have hIndep : IndepFun (fun ω ↦ X ω j - gaussianCoordRegMean j μ S (dropCoord j (X ω)))
      (fun ω ↦ dropCoord j (X ω)) P := by
    convert hRes.comp hProj measurable_id using 1
    · funext ω
      simp only [Function.comp_apply, PiLp.sub_apply, sumEquivProd_coordSplitCLM_fst,
        gaussianCoordRegMean_def, EuclideanSpace.gaussianCondMean_def,
        sumEquivProd_coordSplitCLM_snd]
      change (X ω).ofLp j -
          ((coordSplitCLM j μ).ofLp (Sum.inl ()) +
            (Matrix.toEuclideanLin
                ((S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm).submatrix
                  Sum.inl Sum.inr *
                  ((S.submatrix (coordSplitEquiv j).symm (coordSplitEquiv j).symm).submatrix
                    Sum.inr Sum.inr).covariancePseudoInverse)
              (dropCoord j (X ω) - dropCoord j μ)).ofLp ()) = _
      rw [coordSplitCLM_apply, coordSplitEquiv_symm_inl]
      ring
    · funext ω
      rfl
  have hMeanZero : ∫ ω, (X ω j - gaussianCoordRegMean j μ S (dropCoord j (X ω))) ∂P = 0 :=
    (hasLaw_gaussianResidual j hX hS).integral_eq.trans integral_id_gaussianReal
  exact ⟨measurable_gaussianCoordRegMean j μ S, hIndep, hMeanZero⟩

end GaussianCondReg

/-! ### 2. Shared concrete bivariate Gaussian carrier on `Fin 2` -/

section BivariateWitness

/-- Concrete positive-definite bivariate covariance matrix on `Fin 2` with unit diagonal and
off-diagonal correlation `1 / 2`. -/
noncomputable def bivariateGaussianCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 : ℝ) else (1 / 2 : ℝ)

/-- Definitional equality for `bivariateGaussianCov`. -/
theorem bivariateGaussianCov_def :
    bivariateGaussianCov = Matrix.of fun i j ↦ if i = j then (1 : ℝ) else (1 / 2 : ℝ) := rfl

/-- Entrywise evaluation of `bivariateGaussianCov`. -/
@[simp, grind =]
theorem bivariateGaussianCov_apply (i j : Fin 2) :
    bivariateGaussianCov i j = if i = j then (1 : ℝ) else (1 / 2 : ℝ) := rfl

/-- Product probability measure on `EuclideanSpace ℝ (Fin 2) × ℝ` with
`X ~ N(0, bivariateGaussianCov)` and independent standard Gaussian noise `ε ~ N(0, 1)`. -/
noncomputable def bivariateGaussianMeasure : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  (multivariateGaussian 0 bivariateGaussianCov).prod (gaussianReal 0 1)

/-- `bivariateGaussianCov` is positive definite. -/
theorem bivariateGaussianCov_posDef : bivariateGaussianCov.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [bivariateGaussianCov]
  · have hquad : star x ⬝ᵥ bivariateGaussianCov.mulVec x =
        (x 0 + x 1 / 2) ^ 2 + (3 / 4 : ℝ) * x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        bivariateGaussianCov, Matrix.of_apply]
      norm_num
      ring
    rw [hquad]
    by_cases h1 : x 1 = 0
    · have h0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i
        · exact h0
        · exact h1
      nlinarith [sq_pos_iff.mpr h0]
    · nlinarith [sq_nonneg (x 0 + x 1 / 2), sq_pos_iff.mpr h1]

/-- First-coordinate projection on `bivariateGaussianMeasure` has law
`multivariateGaussian 0 bivariateGaussianCov`. -/
theorem hasLaw_fst_bivariateGaussianMeasure :
    HasLaw (Prod.fst : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 bivariateGaussianCov) bivariateGaussianMeasure :=
  ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩

/-- Second-coordinate projection on `bivariateGaussianMeasure` has law `gaussianReal 0 1`. -/
theorem hasLaw_snd_bivariateGaussianMeasure :
    HasLaw (Prod.snd : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
      (gaussianReal 0 1) bivariateGaussianMeasure :=
  ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩

/-- Independence of covariates `Prod.fst` and noise `Prod.snd` under `bivariateGaussianMeasure`. -/
theorem indepFun_fst_snd_bivariateGaussianMeasure :
    IndepFun (Prod.fst : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
      (Prod.snd : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) bivariateGaussianMeasure :=
  indepFun_prod measurable_id measurable_id

/-- Conditional variance of coordinate `0` given coordinate `1` under `bivariateGaussianCov`
equals `3 / 4`. -/
theorem gaussianCoordCondVar_bivariateGaussianCov :
    gaussianCoordCondVar 0 bivariateGaussianCov = 3 / 4 := by
  have hSubPD : (bivariateGaussianCov.submatrix (Subtype.val : {l : Fin 2 // l ≠ 0} → Fin 2)
      Subtype.val).PosDef :=
    bivariateGaussianCov_posDef.submatrix Subtype.val_injective
  rw [gaussianCoordCondVar_of_posDef 0 hSubPD]
  let M : Matrix {l : Fin 2 // l ≠ 0} {l : Fin 2 // l ≠ 0} ℝ :=
    bivariateGaussianCov.submatrix Subtype.val Subtype.val
  have hM : M = 1 := by
    ext a b
    have ha : a = ⟨1, by decide⟩ := by fin_cases a; rfl
    have hb : b = ⟨1, by decide⟩ := by fin_cases b; rfl
    subst ha hb
    simp [M, bivariateGaussianCov]
  have hinv : M⁻¹ ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 := by
    rw [hM, inv_one]
    rfl
  have hsum : ∑ k : {l : Fin 2 // l ≠ 0}, ∑ l : {l : Fin 2 // l ≠ 0},
      bivariateGaussianCov 0 k.1 * M⁻¹ k l * bivariateGaussianCov l.1 0 = 1 / 4 := by
    have huniv : (Finset.univ : Finset {l : Fin 2 // l ≠ 0}) = {⟨1, by decide⟩} := by
      ext a
      fin_cases a
      simp
    rw [huniv]
    simp [hinv, bivariateGaussianCov]
    norm_num
  change bivariateGaussianCov 0 0 -
      ∑ k : {l : Fin 2 // l ≠ 0}, ∑ l : {l : Fin 2 // l ≠ 0},
        bivariateGaussianCov 0 k.1 * M⁻¹ k l * bivariateGaussianCov l.1 0 = 3 / 4
  rw [hsum]
  simp [bivariateGaussianCov]
  norm_num

/-- Concrete witness: the bivariate Gaussian vector `X ~ N(0, bivariateGaussianCov)` satisfies
`HasAdditiveInnovation` at coordinate `0`. -/
theorem bivariateGaussian_witness_hasAdditiveInnovation :
    HasAdditiveInnovation bivariateGaussianMeasure Prod.fst 0
      (gaussianCoordRegMean 0 0 bivariateGaussianCov) :=
  hasAdditiveInnovation_of_hasLaw_multivariateGaussian 0 hasLaw_fst_bivariateGaussianMeasure
    bivariateGaussianCov_posDef.posSemidef

/-- Concrete witness: the linear model `Y = ⟪X, ![2, 1]⟫ + ε` over `bivariateGaussianMeasure`
satisfies `HasAdditiveNoise`. -/
theorem bivariateGaussian_witness_hasAdditiveNoise :
    let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    HasAdditiveNoise bivariateGaussianMeasure Prod.fst
      (fun p ↦ ⟪p.1, β⟫ + p.2) (fun x ↦ ⟪x, β⟫) := by
  intro β
  refine ⟨by fun_prop, ?_, ?_⟩
  · refine indepFun_fst_snd_bivariateGaussianMeasure.symm.congr (.of_forall fun p ↦ ?_) .rfl
    simp
  · have hInt : ∫ p : EuclideanSpace ℝ (Fin 2) × ℝ, p.2 ∂bivariateGaussianMeasure = 0 := by
      rw [hasLaw_snd_bivariateGaussianMeasure.integral_eq, integral_id_gaussianReal]
    simpa using hInt

end BivariateWitness

end Papers.arxiv_2501_17520

end
