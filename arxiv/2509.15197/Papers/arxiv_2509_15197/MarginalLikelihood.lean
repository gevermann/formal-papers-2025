module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamitra Chaudhuri, Yang Ni, and Anirban
   Bhattacharya, "Consistent causal discovery with equal error variances: a least-squares
   perspective" (arXiv listing: "Consistent Bayesian causal discovery for structural equation
   models with equal error variances"), arXiv:2509.15197 (2026-03-23 revision),
   https://arxiv.org/abs/2509.15197. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Papers.arxiv_2509_15197.RiskIdentifiability

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Empirical Least-Squares Residuals, Woodbury Identity, and Marginal Likelihood

Empirical regression quantities, orthogonal projection properties, Sherman–Morrison–Woodbury and
matrix determinant identities, and the closed-form marginal likelihood / Bayes factor formulas
(`arXiv:2509.15197`, Section 2, Section 3 Lemma 1 `\label{lem:marg_gam}`, and Appendix 1):

1. **Empirical design, projection, residual sum of squares, and total variance**: `sampleCol`,
   `parentDesignMatrix`, `parentProjectionMatrix`, `empiricalNodeRSS`, `empiricalTotalRSS`, and
   `empiricalTotalVar`, with `_def` and `_apply` APIs.
2. **Projection matrix, nested supergraph difference, and Schur-complement identities**:
   symmetry `transpose_parentProjectionMatrix`, idempotence `parentProjectionMatrix_mul_self`,
   design invariance `parentProjectionMatrix_mul_design`, rank-trace identity
   `trace_parentProjectionMatrix`, nonnegativity `empiricalNodeRSS_nonneg`, Schur-complement
   decomposition `empiricalNodeRSS_eq_schur`, and nested supergraph monotonicity and quadratic-form
   reduction `isUnit_det_gramMatrix_parentDesignMatrix_of_le`, `parentProjectionMatrix_mul_of_le`,
   `isSymm_parentProjectionMatrix_sub_of_le`, `idem_parentProjectionMatrix_sub_of_le`,
   `trace_parentProjectionMatrix_sub_of_le`, and `empiricalNodeRSS_sub_of_le_of_eq_add`.
3. **Woodbury and determinant identities**: `isUnit_gProj_add_one`,
   `woodbury_gProj_add_one_inv`, `det_gProj_add_one`, and `dotProduct_gProj_add_one_inv_mulVec`.
4. **Gaussian working likelihood, $g$-prior, and closed-form marginal likelihood**:
   `nodeWorkingLikelihood`, `workingLikelihood`, `gPriorNodeDensity`, `marginalLikelihood`,
   `integral_workingLikelihood_mul_gPrior_eq_prod`, `bayesFactor`, Appendix 1 Woodbury form
   (`marginalLikelihood_eq_woodbury_form`), Lemma 1 (`marginalLikelihood_eq`), positivity
   (`marginalLikelihood_pos`), unconditional nonnegativity (`marginalLikelihood_nonneg`), and
   `bayesFactor_eq`.

## Main declarations

- `Papers.arxiv_2509_15197.sampleCol`, `Papers.arxiv_2509_15197.parentDesignMatrix`,
  `Papers.arxiv_2509_15197.parentProjectionMatrix`,
  `Papers.arxiv_2509_15197.empiricalNodeRSS`, `Papers.arxiv_2509_15197.empiricalTotalRSS`,
  `Papers.arxiv_2509_15197.empiricalTotalVar`
- `Papers.arxiv_2509_15197.transpose_parentProjectionMatrix`,
  `Papers.arxiv_2509_15197.parentProjectionMatrix_mul_self`,
  `Papers.arxiv_2509_15197.parentProjectionMatrix_mul_design`,
  `Papers.arxiv_2509_15197.trace_parentProjectionMatrix`,
  `Papers.arxiv_2509_15197.empiricalNodeRSS_nonneg`,
  `Papers.arxiv_2509_15197.empiricalNodeRSS_eq_schur`,
  `Papers.arxiv_2509_15197.isUnit_det_gramMatrix_parentDesignMatrix_of_le`,
  `Papers.arxiv_2509_15197.parentProjectionMatrix_mul_of_le`,
  `Papers.arxiv_2509_15197.isSymm_parentProjectionMatrix_sub_of_le`,
  `Papers.arxiv_2509_15197.idem_parentProjectionMatrix_sub_of_le`,
  `Papers.arxiv_2509_15197.trace_parentProjectionMatrix_sub_of_le`,
  `Papers.arxiv_2509_15197.empiricalNodeRSS_sub_of_le_of_eq_add`
- `Papers.arxiv_2509_15197.isUnit_gProj_add_one`,
  `Papers.arxiv_2509_15197.woodbury_gProj_add_one_inv`,
  `Papers.arxiv_2509_15197.det_gProj_add_one`,
  `Papers.arxiv_2509_15197.dotProduct_gProj_add_one_inv_mulVec`
- `Papers.arxiv_2509_15197.nodeWorkingLikelihood`,
  `Papers.arxiv_2509_15197.workingLikelihood`, `Papers.arxiv_2509_15197.gPriorNodeDensity`,
  `Papers.arxiv_2509_15197.marginalLikelihood`,
  `Papers.arxiv_2509_15197.integral_workingLikelihood_mul_gPrior_eq_prod`,
  `Papers.arxiv_2509_15197.bayesFactor`,
  `Papers.arxiv_2509_15197.marginalLikelihood_eq_woodbury_form`,
  `Papers.arxiv_2509_15197.marginalLikelihood_eq`,
  `Papers.arxiv_2509_15197.marginalLikelihood_pos`,
  `Papers.arxiv_2509_15197.marginalLikelihood_nonneg`, `Papers.arxiv_2509_15197.bayesFactor_eq`

## Source correspondence

- `BCDBiometrika.tex`:
  - Section 2 (lines 291–297): `sampleCol`, `parentDesignMatrix`, `parentProjectionMatrix`,
    `empiricalNodeRSS`, `empiricalTotalRSS`.
  - Section 3 (`\eqref{eq:work_model}`, `\eqref{eq:prior_dist}`, `\eqref{eq:marg_m}`, lines
    304–391): `nodeWorkingLikelihood`, `workingLikelihood`,
    `gPriorNodeDensity`, `marginalLikelihood`, `integral_workingLikelihood_mul_gPrior_eq_prod`,
    `bayesFactor`, `empiricalTotalVar`, `marginalLikelihood_eq`, `marginalLikelihood_nonneg`,
    `bayesFactor_eq`.
  - Appendix 1 (`\eqref{eq:marg_theta}`, Woodbury and matrix determinant identities, lines 632–671):
    `woodbury_gProj_add_one_inv`, `det_gProj_add_one`, `dotProduct_gProj_add_one_inv_mulVec`,
    `marginalLikelihood_eq_woodbury_form`, `marginalLikelihood_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_15197

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

/-! ### 1. Empirical Design, Projection, Residual Sum of Squares, and Total Variance -/

section EmpiricalDefinitions

variable {n p : ℕ}

/-- Vector `X_{j,n} ∈ ℝ^n` of `n` sample observations of variable `j`. -/
def sampleCol (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : Fin n → ℝ :=
  fun i ↦ X i j

/-- Definitional unfolding of `sampleCol`. -/
lemma sampleCol_def (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    sampleCol X j = fun i ↦ X i j := rfl

/-- Entrywise evaluation of `sampleCol X j`. -/
@[simp, grind =]
theorem sampleCol_apply (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) (i : Fin n) :
    sampleCol X j i = X i j := rfl

/-- Euclidean self-inner product of `sampleCol X j`. -/
theorem dotProduct_sampleCol_self (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    sampleCol X j ⬝ᵥ sampleCol X j = ∑ i : Fin n, X i j ^ 2 := by
  simp [dotProduct, sampleCol_apply, sq]

/-- Design matrix `D_{j,n}^γ ∈ ℝ^{n × |pa^γ(j)|}` of parent observations of variable `j` under `γ`.
-/
def parentDesignMatrix (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p)) (j : Fin p) :
    Matrix (Fin n) ↥(parentFinset γ j) ℝ :=
  Matrix.of fun i k ↦ X i k.1

/-- Definitional unfolding of `parentDesignMatrix`. -/
lemma parentDesignMatrix_def (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p)) (j : Fin p) :
    parentDesignMatrix X γ j = Matrix.of fun i k ↦ X i k.1 := rfl

/-- Entrywise evaluation of `parentDesignMatrix X γ j`. -/
@[simp, grind =]
theorem parentDesignMatrix_apply (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p))
    (j : Fin p) (i : Fin n) (k : ↥(parentFinset γ j)) :
    parentDesignMatrix X γ j i k = X i k.1 := rfl

/-- Orthogonal projection matrix `P_{j,n}^γ = D (Dᵀ D)⁻¹ Dᵀ` onto the column space of
`D = parentDesignMatrix X γ j`. -/
noncomputable def parentProjectionMatrix (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p))
    (j : Fin p) : Matrix (Fin n) (Fin n) ℝ :=
  let D := parentDesignMatrix X γ j
  D * (gramMatrix D)⁻¹ * Dᵀ

/-- Definitional unfolding of `parentProjectionMatrix`. -/
lemma parentProjectionMatrix_def (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p))
    (j : Fin p) :
    parentProjectionMatrix X γ j =
      let D := parentDesignMatrix X γ j
      D * (gramMatrix D)⁻¹ * Dᵀ := rfl

/-- Nodewise empirical least-squares residual mean squared error
`R_{j,n}^γ = n⁻¹ X_{j,n}ᵀ (I_n - P_{j,n}^γ) X_{j,n}`. -/
noncomputable def empiricalNodeRSS (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p))
    (j : Fin p) : ℝ :=
  (n : ℝ)⁻¹ * (sampleCol X j ⬝ᵥ ((1 - parentProjectionMatrix X γ j) *ᵥ sampleCol X j))

/-- Definitional unfolding of `empiricalNodeRSS`. -/
lemma empiricalNodeRSS_def (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p)) (j : Fin p) :
    empiricalNodeRSS X γ j =
      (n : ℝ)⁻¹ * (sampleCol X j ⬝ᵥ ((1 - parentProjectionMatrix X γ j) *ᵥ sampleCol X j)) := rfl

/-- Total empirical least-squares residual criterion `R_n^γ = ∑_{j=1}^p R_{j,n}^γ`. -/
noncomputable def empiricalTotalRSS (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p)) : ℝ :=
  ∑ j : Fin p, empiricalNodeRSS X γ j

/-- Definitional unfolding of `empiricalTotalRSS`. -/
lemma empiricalTotalRSS_def (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p)) :
    empiricalTotalRSS X γ = ∑ j : Fin p, empiricalNodeRSS X γ j := rfl

/-- Total empirical second moment `V_n = n⁻¹ ∑_{j=1}^p X_{j,n}ᵀ X_{j,n}`. -/
noncomputable def empiricalTotalVar (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin p, (sampleCol X j ⬝ᵥ sampleCol X j)

/-- Definitional unfolding of `empiricalTotalVar`. -/
lemma empiricalTotalVar_def (X : Matrix (Fin n) (Fin p) ℝ) :
    empiricalTotalVar X = (n : ℝ)⁻¹ * ∑ j : Fin p, (sampleCol X j ⬝ᵥ sampleCol X j) := rfl

/-- Entrywise sum-of-squares expansion of `empiricalTotalVar X`. -/
theorem empiricalTotalVar_eq_sum_sq (X : Matrix (Fin n) (Fin p) ℝ) :
    empiricalTotalVar X = (n : ℝ)⁻¹ * ∑ j : Fin p, ∑ i : Fin n, X i j ^ 2 := by
  simp_rw [empiricalTotalVar_def, dotProduct_sampleCol_self]

/-- `empiricalTotalVar X` is always nonnegative. -/
theorem empiricalTotalVar_nonneg (X : Matrix (Fin n) (Fin p) ℝ) :
    0 ≤ empiricalTotalVar X := by
  rw [empiricalTotalVar_eq_sum_sq]
  positivity

end EmpiricalDefinitions

/-! ### 2. Projection Matrix, Nested Supergraph Difference, and Schur-Complement Identities -/

section ProjectionIdentities

variable {n p : ℕ}

private lemma dotProduct_mulVec_self_of_isSymm_of_idem {m : Type*} [Fintype m]
    {Q : Matrix m m ℝ} (hQsymm : Qᵀ = Q) (hQidem : Q * Q = Q) (v : m → ℝ) :
    v ⬝ᵥ (Q *ᵥ v) = (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) := by
  calc v ⬝ᵥ (Q *ᵥ v)
      = v ⬝ᵥ ((Q * Q) *ᵥ v) := by rw [hQidem]
    _ = v ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ v)) := by rw [hQsymm, Matrix.mulVec_mulVec]
    _ = (v ᵥ* Qᵀ) ⬝ᵥ (Q *ᵥ v) := Matrix.dotProduct_mulVec v Qᵀ (Q *ᵥ v)
    _ = (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) := by rw [Matrix.vecMul_transpose]

private lemma dotProduct_mulVec_nonneg_of_isSymm_of_idem {m : Type*} [Fintype m]
    {Q : Matrix m m ℝ} (hQsymm : Qᵀ = Q) (hQidem : Q * Q = Q) (v : m → ℝ) :
    0 ≤ v ⬝ᵥ (Q *ᵥ v) := by
  rw [dotProduct_mulVec_self_of_isSymm_of_idem hQsymm hQidem]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- `parentProjectionMatrix X γ j` is symmetric. -/
@[simp]
theorem transpose_parentProjectionMatrix (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p))
    (j : Fin p) :
    (parentProjectionMatrix X γ j)ᵀ = parentProjectionMatrix X γ j := by
  classical
  let D := parentDesignMatrix X γ j
  change (D * (gramMatrix D)⁻¹ * Dᵀ)ᵀ = D * (gramMatrix D)⁻¹ * Dᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, gramMatrix_transpose, Matrix.mul_assoc]

/-- Under full column rank (`IsUnit (gramMatrix D).det`), `parentProjectionMatrix X γ j` is
idempotent (`P * P = P`). -/
theorem parentProjectionMatrix_mul_self {X : Matrix (Fin n) (Fin p) ℝ} {γ : Digraph (Fin p)}
    {j : Fin p} (hD : IsUnit (gramMatrix (parentDesignMatrix X γ j)).det) :
    parentProjectionMatrix X γ j * parentProjectionMatrix X γ j =
      parentProjectionMatrix X γ j := by
  classical
  let D := parentDesignMatrix X γ j
  change (D * (gramMatrix D)⁻¹ * Dᵀ) * (D * (gramMatrix D)⁻¹ * Dᵀ) = D * (gramMatrix D)⁻¹ * Dᵀ
  calc (D * (gramMatrix D)⁻¹ * Dᵀ) * (D * (gramMatrix D)⁻¹ * Dᵀ)
      = D * ((gramMatrix D)⁻¹ * ((Dᵀ * D) * (gramMatrix D)⁻¹)) * Dᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D * ((gramMatrix D)⁻¹ * (gramMatrix D * (gramMatrix D)⁻¹)) * Dᵀ := by
          rw [← gramMatrix_def]
    _ = D * ((gramMatrix D)⁻¹ * 1) * Dᵀ := by rw [Matrix.mul_nonsing_inv _ hD]
    _ = D * (gramMatrix D)⁻¹ * Dᵀ := by rw [Matrix.mul_one]

/-- Under full column rank, `parentProjectionMatrix X γ j` fixes every column of
`parentDesignMatrix X γ j`. -/
theorem parentProjectionMatrix_mul_design {X : Matrix (Fin n) (Fin p) ℝ} {γ : Digraph (Fin p)}
    {j : Fin p} (hD : IsUnit (gramMatrix (parentDesignMatrix X γ j)).det) :
    parentProjectionMatrix X γ j * parentDesignMatrix X γ j = parentDesignMatrix X γ j := by
  classical
  let D := parentDesignMatrix X γ j
  change (D * (gramMatrix D)⁻¹ * Dᵀ) * D = D
  calc (D * (gramMatrix D)⁻¹ * Dᵀ) * D
      = D * ((gramMatrix D)⁻¹ * (Dᵀ * D)) := by simp only [Matrix.mul_assoc]
    _ = D * ((gramMatrix D)⁻¹ * gramMatrix D) := by rw [← gramMatrix_def]
    _ = D * (1 : Matrix ↥(parentFinset γ j) ↥(parentFinset γ j) ℝ) := by
          rw [Matrix.nonsing_inv_mul _ hD]
    _ = D := Matrix.mul_one D

/-- Under full column rank, the trace of `parentProjectionMatrix X γ j` equals
`(parentFinset γ j).card`. -/
theorem trace_parentProjectionMatrix {X : Matrix (Fin n) (Fin p) ℝ} {γ : Digraph (Fin p)}
    {j : Fin p} (hD : IsUnit (gramMatrix (parentDesignMatrix X γ j)).det) :
    Matrix.trace (parentProjectionMatrix X γ j) = (parentFinset γ j).card := by
  classical
  let D := parentDesignMatrix X γ j
  change Matrix.trace (D * (gramMatrix D)⁻¹ * Dᵀ) = (parentFinset γ j).card
  rw [Matrix.trace_mul_comm (D * (gramMatrix D)⁻¹) Dᵀ, ← Matrix.mul_assoc, ← gramMatrix_def,
    Matrix.mul_nonsing_inv _ hD, Matrix.trace_one, Fintype.card_coe]

/-- Under full column rank, `empiricalNodeRSS X γ j` is nonnegative. -/
theorem empiricalNodeRSS_nonneg {X : Matrix (Fin n) (Fin p) ℝ} {γ : Digraph (Fin p)}
    {j : Fin p} (hD : IsUnit (gramMatrix (parentDesignMatrix X γ j)).det) :
    0 ≤ empiricalNodeRSS X γ j := by
  rw [empiricalNodeRSS_def]
  refine mul_nonneg (by positivity) (dotProduct_mulVec_nonneg_of_isSymm_of_idem ?_ ?_ _)
  · rw [Matrix.transpose_sub, Matrix.transpose_one, transpose_parentProjectionMatrix]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      parentProjectionMatrix_mul_self hD]
    simp only [Matrix.one_mul]
    abel

/-- Schur-complement formula for `empiricalNodeRSS X γ j` in terms of the sample parent Gram
matrix `G = n⁻¹ Dᵀ D` and sample parent-response covariance vector `c = n⁻¹ Dᵀ X_{j,n}`. -/
theorem empiricalNodeRSS_eq_schur (hn : 0 < n) (X : Matrix (Fin n) (Fin p) ℝ)
    (γ : Digraph (Fin p)) (j : Fin p) :
    let G : Matrix ↥(parentFinset γ j) ↥(parentFinset γ j) ℝ :=
      (n : ℝ)⁻¹ • gramMatrix (parentDesignMatrix X γ j)
    let c : ↥(parentFinset γ j) → ℝ := fun k ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i k.1 * X i j
    empiricalNodeRSS X γ j = ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j ^ 2) - c ⬝ᵥ (G⁻¹ *ᵥ c) := by
  classical
  intro G c
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  let D := parentDesignMatrix X γ j
  let y := sampleCol X j
  have hc_eq : c = (n : ℝ)⁻¹ • (Dᵀ *ᵥ y) := by
    ext k
    simp [c, D, y, Matrix.mulVec, dotProduct]
  have hGinv : G⁻¹ = (n : ℝ) • (gramMatrix D)⁻¹ := by
    by_cases hD : IsUnit (gramMatrix D).det
    · let _ : Invertible (n : ℝ)⁻¹ := invertibleOfNonzero (inv_ne_zero hnR)
      have hsmul := Matrix.inv_smul (A := gramMatrix D) (n : ℝ)⁻¹ hD
      rw [invOf_eq_inv, inv_inv] at hsmul
      exact hsmul
    · have hG_not : ¬ IsUnit G.det := by
        rw [Matrix.det_smul, isUnit_iff_ne_zero]
        intro h0
        apply hD
        rw [isUnit_iff_ne_zero]
        intro hd
        exact h0 (mul_eq_zero_of_right _ hd)
      rw [Matrix.nonsing_inv_apply_not_isUnit G hG_not,
        Matrix.nonsing_inv_apply_not_isUnit (gramMatrix D) hD, smul_zero]
  have hquad : c ⬝ᵥ (G⁻¹ *ᵥ c) = (n : ℝ)⁻¹ * ((Dᵀ *ᵥ y) ⬝ᵥ ((gramMatrix D)⁻¹ *ᵥ (Dᵀ *ᵥ y))) := by
    rw [hc_eq, hGinv, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      mul_inv_cancel₀ hnR, one_smul, smul_dotProduct, smul_eq_mul]
  have hproj_quad :
      y ⬝ᵥ (parentProjectionMatrix X γ j *ᵥ y) =
        (Dᵀ *ᵥ y) ⬝ᵥ ((gramMatrix D)⁻¹ *ᵥ (Dᵀ *ᵥ y)) := by
    change y ⬝ᵥ ((D * (gramMatrix D)⁻¹ * Dᵀ) *ᵥ y) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hvec : y ᵥ* D = Dᵀ *ᵥ y := by
      rw [← Matrix.transpose_transpose D, Matrix.vecMul_transpose, Matrix.transpose_transpose]
    rw [hvec]
  rw [empiricalNodeRSS_def, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_sampleCol_self, hproj_quad, hquad, mul_sub]

private noncomputable def extendParentVec {γ₁ γ₂ : Digraph (Fin p)} (_hle : γ₁ ≤ γ₂) (j : Fin p)
    (v : ↥(parentFinset γ₁ j) → ℝ) : ↥(parentFinset γ₂ j) → ℝ :=
  fun k ↦ if hk : k.1 ∈ parentFinset γ₁ j then v ⟨k.1, hk⟩ else 0

private lemma parentDesignMatrix_mulVec_extendParentVec (X : Matrix (Fin n) (Fin p) ℝ)
    {γ₁ γ₂ : Digraph (Fin p)} (hle : γ₁ ≤ γ₂) (j : Fin p)
    (v : ↥(parentFinset γ₁ j) → ℝ) :
    parentDesignMatrix X γ₂ j *ᵥ extendParentVec hle j v = parentDesignMatrix X γ₁ j *ᵥ v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, parentDesignMatrix_apply, extendParentVec]
  exact sum_subtype_dite_subset (parentFinset_mono hle j) (fun x ↦ X i x) v

/-- Full column rank of `parentDesignMatrix X γ₂ j` inherits downward to every spanning subgraph
`γ₁ ≤ γ₂`. -/
theorem isUnit_det_gramMatrix_parentDesignMatrix_of_le {X : Matrix (Fin n) (Fin p) ℝ}
    {γ₁ γ₂ : Digraph (Fin p)} {j : Fin p} (hle : γ₁ ≤ γ₂)
    (hD₂ : IsUnit (gramMatrix (parentDesignMatrix X γ₂ j)).det) :
    IsUnit (gramMatrix (parentDesignMatrix X γ₁ j)).det := by
  classical
  rw [isUnit_det_gramMatrix_iff_injective] at hD₂ ⊢
  intro v₁ v₂ huv
  have hext : extendParentVec hle j v₁ = extendParentVec hle j v₂ := by
    apply hD₂
    rw [parentDesignMatrix_mulVec_extendParentVec, parentDesignMatrix_mulVec_extendParentVec, huv]
  ext k
  have hk := congrFun hext (parentInclusion hle j k)
  simpa [extendParentVec, k.2] using hk

private lemma parentProjectionMatrix_mul_design_of_le {X : Matrix (Fin n) (Fin p) ℝ}
    {γ₁ γ₂ : Digraph (Fin p)} {j : Fin p} (hle : γ₁ ≤ γ₂)
    (hD₂ : IsUnit (gramMatrix (parentDesignMatrix X γ₂ j)).det) :
    parentProjectionMatrix X γ₂ j * parentDesignMatrix X γ₁ j = parentDesignMatrix X γ₁ j := by
  ext i k
  have hcol : ∀ r : Fin n,
      parentDesignMatrix X γ₁ j r k = parentDesignMatrix X γ₂ j r (parentInclusion hle j k) :=
    fun _ ↦ rfl
  simp only [Matrix.mul_apply]
  simp_rw [hcol]
  exact congrFun (congrFun (parentProjectionMatrix_mul_design hD₂) i) (parentInclusion hle j k)

/-- For nested graphs `γ₁ ≤ γ₂`, `P_{j,n}^{γ₂} P_{j,n}^{γ₁} = P_{j,n}^{γ₁}`. -/
theorem parentProjectionMatrix_mul_of_le {X : Matrix (Fin n) (Fin p) ℝ}
    {γ₁ γ₂ : Digraph (Fin p)} {j : Fin p} (hle : γ₁ ≤ γ₂)
    (hD₂ : IsUnit (gramMatrix (parentDesignMatrix X γ₂ j)).det) :
    parentProjectionMatrix X γ₂ j * parentProjectionMatrix X γ₁ j =
      parentProjectionMatrix X γ₁ j := by
  classical
  let D₁ := parentDesignMatrix X γ₁ j
  change parentProjectionMatrix X γ₂ j * (D₁ * (gramMatrix D₁)⁻¹ * D₁ᵀ) =
    D₁ * (gramMatrix D₁)⁻¹ * D₁ᵀ
  calc parentProjectionMatrix X γ₂ j * (D₁ * (gramMatrix D₁)⁻¹ * D₁ᵀ)
      = (parentProjectionMatrix X γ₂ j * D₁) * (gramMatrix D₁)⁻¹ * D₁ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D₁ * (gramMatrix D₁)⁻¹ * D₁ᵀ := by
          rw [parentProjectionMatrix_mul_design_of_le hle hD₂]

/-- Symmetric product `P_{j,n}^{γ₁} P_{j,n}^{γ₂} = P_{j,n}^{γ₁}` for nested graphs `γ₁ ≤ γ₂`. -/
theorem parentProjectionMatrix_mul_of_le_symm {X : Matrix (Fin n) (Fin p) ℝ}
    {γ₁ γ₂ : Digraph (Fin p)} {j : Fin p} (hle : γ₁ ≤ γ₂)
    (hD₂ : IsUnit (gramMatrix (parentDesignMatrix X γ₂ j)).det) :
    parentProjectionMatrix X γ₁ j * parentProjectionMatrix X γ₂ j =
      parentProjectionMatrix X γ₁ j := by
  calc parentProjectionMatrix X γ₁ j * parentProjectionMatrix X γ₂ j
      = (parentProjectionMatrix X γ₁ j)ᵀ * (parentProjectionMatrix X γ₂ j)ᵀ := by
          rw [transpose_parentProjectionMatrix, transpose_parentProjectionMatrix]
    _ = (parentProjectionMatrix X γ₂ j * parentProjectionMatrix X γ₁ j)ᵀ :=
          (Matrix.transpose_mul _ _).symm
    _ = (parentProjectionMatrix X γ₁ j)ᵀ := by rw [parentProjectionMatrix_mul_of_le hle hD₂]
    _ = parentProjectionMatrix X γ₁ j := transpose_parentProjectionMatrix X γ₁ j

/-- The difference `P_{j,n}^{γ₂} - P_{j,n}^{γ₁}` is symmetric. -/
theorem isSymm_parentProjectionMatrix_sub_of_le (X : Matrix (Fin n) (Fin p) ℝ)
    (γ₁ γ₂ : Digraph (Fin p)) (j : Fin p) :
    (parentProjectionMatrix X γ₂ j - parentProjectionMatrix X γ₁ j)ᵀ =
      parentProjectionMatrix X γ₂ j - parentProjectionMatrix X γ₁ j := by
  rw [Matrix.transpose_sub, transpose_parentProjectionMatrix, transpose_parentProjectionMatrix]

/-- For nested graphs `γ₁ ≤ γ₂`, `P_{j,n}^{γ₂} - P_{j,n}^{γ₁}` is an orthogonal projection
(`Q * Q = Q`). -/
theorem idem_parentProjectionMatrix_sub_of_le {X : Matrix (Fin n) (Fin p) ℝ}
    {γ₁ γ₂ : Digraph (Fin p)} {j : Fin p} (hle : γ₁ ≤ γ₂)
    (hD₂ : IsUnit (gramMatrix (parentDesignMatrix X γ₂ j)).det) :
    (parentProjectionMatrix X γ₂ j - parentProjectionMatrix X γ₁ j) *
        (parentProjectionMatrix X γ₂ j - parentProjectionMatrix X γ₁ j) =
      parentProjectionMatrix X γ₂ j - parentProjectionMatrix X γ₁ j := by
  have hD₁ := isUnit_det_gramMatrix_parentDesignMatrix_of_le hle hD₂
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    parentProjectionMatrix_mul_self hD₂, parentProjectionMatrix_mul_of_le hle hD₂,
    parentProjectionMatrix_mul_of_le_symm hle hD₂, parentProjectionMatrix_mul_self hD₁]
  abel

/-- For nested graphs `γ₁ ≤ γ₂`,
`trace (P_{j,n}^{γ₂} - P_{j,n}^{γ₁}) = |pa^{γ₂}(j)| - |pa^{γ₁}(j)|`. -/
theorem trace_parentProjectionMatrix_sub_of_le {X : Matrix (Fin n) (Fin p) ℝ}
    {γ₁ γ₂ : Digraph (Fin p)} {j : Fin p} (hle : γ₁ ≤ γ₂)
    (hD₂ : IsUnit (gramMatrix (parentDesignMatrix X γ₂ j)).det) :
    Matrix.trace (parentProjectionMatrix X γ₂ j - parentProjectionMatrix X γ₁ j) =
      ((parentFinset γ₂ j).card : ℝ) - (parentFinset γ₁ j).card := by
  have hD₁ := isUnit_det_gramMatrix_parentDesignMatrix_of_le hle hD₂
  rw [Matrix.trace_sub, trace_parentProjectionMatrix hD₂, trace_parentProjectionMatrix hD₁]

private lemma empiricalNodeRSS_sub_eq_quad {X : Matrix (Fin n) (Fin p) ℝ}
    (γ₁ γ₂ : Digraph (Fin p)) (j : Fin p) :
    empiricalNodeRSS X γ₁ j - empiricalNodeRSS X γ₂ j =
      (n : ℝ)⁻¹ *
        (sampleCol X j ⬝ᵥ ((parentProjectionMatrix X γ₂ j - parentProjectionMatrix X γ₁ j) *ᵥ
          sampleCol X j)) := by
  rw [empiricalNodeRSS_def, empiricalNodeRSS_def, ← mul_sub, ← dotProduct_sub,
    ← Matrix.sub_mulVec]
  congr 3
  abel

/-- Enlarging the parent set (`γ₁ ≤ γ₂`) cannot increase `empiricalNodeRSS`. -/
theorem empiricalNodeRSS_sub_nonneg_of_le {X : Matrix (Fin n) (Fin p) ℝ}
    {γ₁ γ₂ : Digraph (Fin p)} {j : Fin p} (hle : γ₁ ≤ γ₂)
    (hD₂ : IsUnit (gramMatrix (parentDesignMatrix X γ₂ j)).det) :
    0 ≤ empiricalNodeRSS X γ₁ j - empiricalNodeRSS X γ₂ j := by
  rw [empiricalNodeRSS_sub_eq_quad]
  exact mul_nonneg (by positivity) (dotProduct_mulVec_nonneg_of_isSymm_of_idem
    (isSymm_parentProjectionMatrix_sub_of_le X γ₁ γ₂ j)
    (idem_parentProjectionMatrix_sub_of_le hle hD₂) _)

/-- When `γ₁ ≤ γ₂` and `X_{j,n} = D_{j,n}^{γ₁} β + ε`, the systematic component `D_{j,n}^{γ₁} β`
annihilates `P_{j,n}^{γ₂} - P_{j,n}^{γ₁}`, reducing `n (R_{j,n}^{γ₁} - R_{j,n}^{γ₂})` to the
nonnegative quadratic form `εᵀ (P_{j,n}^{γ₂} - P_{j,n}^{γ₁}) ε`. -/
theorem empiricalNodeRSS_sub_of_le_of_eq_add (hn : 0 < n) {X : Matrix (Fin n) (Fin p) ℝ}
    {γ₁ γ₂ : Digraph (Fin p)} {j : Fin p} (hle : γ₁ ≤ γ₂)
    (hD₂ : IsUnit (gramMatrix (parentDesignMatrix X γ₂ j)).det)
    (β : ↥(parentFinset γ₁ j) → ℝ) (ε : Fin n → ℝ)
    (hy : sampleCol X j = parentDesignMatrix X γ₁ j *ᵥ β + ε) :
    (n : ℝ) * (empiricalNodeRSS X γ₁ j - empiricalNodeRSS X γ₂ j) =
        ε ⬝ᵥ ((parentProjectionMatrix X γ₂ j - parentProjectionMatrix X γ₁ j) *ᵥ ε) ∧
      0 ≤ empiricalNodeRSS X γ₁ j - empiricalNodeRSS X γ₂ j := by
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hD₁ := isUnit_det_gramMatrix_parentDesignMatrix_of_le hle hD₂
  let Q := parentProjectionMatrix X γ₂ j - parentProjectionMatrix X γ₁ j
  let D₁ := parentDesignMatrix X γ₁ j
  have hQD₁ : Q * D₁ = 0 := by
    change (parentProjectionMatrix X γ₂ j - parentProjectionMatrix X γ₁ j) * D₁ = 0
    rw [Matrix.sub_mul, parentProjectionMatrix_mul_design_of_le hle hD₂,
      parentProjectionMatrix_mul_design hD₁, sub_self]
  have hQ_fit : Q *ᵥ (D₁ *ᵥ β) = 0 := by
    rw [Matrix.mulVec_mulVec, hQD₁, Matrix.zero_mulVec]
  have hQ_y : Q *ᵥ sampleCol X j = Q *ᵥ ε := by
    rw [hy, Matrix.mulVec_add, hQ_fit, zero_add]
  have hfit_orth : (D₁ *ᵥ β) ⬝ᵥ (Q *ᵥ ε) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      isSymm_parentProjectionMatrix_sub_of_le X γ₁ γ₂ j, hQ_fit, zero_dotProduct]
  refine ⟨?_, empiricalNodeRSS_sub_nonneg_of_le hle hD₂⟩
  rw [empiricalNodeRSS_sub_eq_quad, ← mul_assoc, mul_inv_cancel₀ hnR, one_mul]
  change sampleCol X j ⬝ᵥ (Q *ᵥ sampleCol X j) = ε ⬝ᵥ (Q *ᵥ ε)
  rw [hQ_y, hy, add_dotProduct, hfit_orth, zero_add]

end ProjectionIdentities

/-! ### 3. Woodbury and Determinant Identities (`arXiv:2509.15197`, Appendix 1) -/

section WoodburyAndDeterminant

variable {n p : ℕ}

/-- Invertibility of `g P_{j,n}^γ + I_n` for `0 < g` under full column rank. -/
theorem isUnit_gProj_add_one {g : ℝ} (hg : 0 < g) (X : Matrix (Fin n) (Fin p) ℝ)
    (γ : Digraph (Fin p)) (j : Fin p)
    (hD : IsUnit (gramMatrix (parentDesignMatrix X γ j)).det) :
    IsUnit (g • parentProjectionMatrix X γ j + 1) := by
  classical
  let D := parentDesignMatrix X γ j
  let G := gramMatrix D
  have hG : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr hD
  have hP : g • parentProjectionMatrix X γ j + 1 = 1 + g • (D * (G⁻¹ * Dᵀ)) := by
    rw [add_comm, parentProjectionMatrix_def, Matrix.mul_assoc]
  rw [hP, Matrix.isUnit_add_smul_mul_iff D (G⁻¹ * Dᵀ) hg.ne' isUnit_one]
  have hcap : g⁻¹ • (1 : Matrix ↥(parentFinset γ j) ↥(parentFinset γ j) ℝ) +
      (G⁻¹ * Dᵀ) * (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ * D = (g⁻¹ + 1) • 1 := by
    rw [inv_one, Matrix.mul_one, Matrix.mul_assoc, ← gramMatrix_def,
      Matrix.nonsing_inv_mul _ hD, add_smul, one_smul]
  rw [hcap]
  have hg1 : g⁻¹ + 1 ≠ 0 := by positivity
  exact ⟨⟨(g⁻¹ + 1) • 1, (g⁻¹ + 1)⁻¹ • 1,
    by simp [smul_smul, hg1], by simp [smul_smul, hg1]⟩, rfl⟩

/-- Woodbury matrix identity (`arXiv:2509.15197`, Appendix 1, line 648):
`(g P_{j,n}^γ + I_n)⁻¹ = (1 + g)⁻¹ (I_n + g (I_n - P_{j,n}^γ))`. -/
theorem woodbury_gProj_add_one_inv {g : ℝ} (hg : 0 < g) (X : Matrix (Fin n) (Fin p) ℝ)
    (γ : Digraph (Fin p)) (j : Fin p)
    (hD : IsUnit (gramMatrix (parentDesignMatrix X γ j)).det) :
    (g • parentProjectionMatrix X γ j + 1)⁻¹ =
      (1 + g)⁻¹ • (1 + g • (1 - parentProjectionMatrix X γ j)) := by
  have hg1 : 1 + g ≠ 0 := by linarith
  let P := parentProjectionMatrix X γ j
  let B : Matrix (Fin n) (Fin n) ℝ := (1 + g)⁻¹ • (1 + g • (1 - P))
  have hmul : (g • P + 1) * B = 1 := by
    calc (g • P + 1) * ((1 + g)⁻¹ • (1 + g • (1 - P)))
        = (1 + g)⁻¹ • ((g • P + 1) * (1 + g • (1 - P))) := Matrix.mul_smul _ _ _
      _ = (1 + g)⁻¹ • (g • P + (g * g) • (P * (1 - P)) + 1 + g • (1 - P)) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
          simp only [add_assoc]
      _ = (1 + g)⁻¹ • ((1 + g) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
          have hP0 : P * (1 - P) = 0 := by
            rw [Matrix.mul_sub, Matrix.mul_one, parentProjectionMatrix_mul_self hD, sub_self]
          rw [hP0, smul_zero, add_zero, smul_sub, add_smul, one_smul]
          congr 1
          abel
      _ = 1 := by rw [smul_smul, inv_mul_cancel₀ hg1, one_smul]
  exact Matrix.inv_eq_right_inv hmul

/-- Generalized matrix determinant lemma (`arXiv:2509.15197`, Appendix 1, line 655):
`det (g P_{j,n}^γ + I_n) = (1 + g) ^ |pa^γ(j)|`. -/
theorem det_gProj_add_one {g : ℝ} (hg : 0 < g) (X : Matrix (Fin n) (Fin p) ℝ)
    (γ : Digraph (Fin p)) (j : Fin p)
    (hD : IsUnit (gramMatrix (parentDesignMatrix X γ j)).det) :
    (g • parentProjectionMatrix X γ j + 1).det = (1 + g) ^ (parentFinset γ j).card := by
  classical
  let D := parentDesignMatrix X γ j
  let G := gramMatrix D
  have hP : g • parentProjectionMatrix X γ j + 1 = 1 + g • (D * (G⁻¹ * Dᵀ)) := by
    rw [add_comm, parentProjectionMatrix_def, Matrix.mul_assoc]
  rw [hP, Matrix.det_add_smul_mul_eq_mul_det D (G⁻¹ * Dᵀ) hg.ne' isUnit_one]
  have hcap : g⁻¹ • (1 : Matrix ↥(parentFinset γ j) ↥(parentFinset γ j) ℝ) +
      (G⁻¹ * Dᵀ) * (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ * D = (g⁻¹ + 1) • 1 := by
    rw [inv_one, Matrix.mul_one, Matrix.mul_assoc, ← gramMatrix_def,
      Matrix.nonsing_inv_mul _ hD, add_smul, one_smul]
  rw [hcap, Matrix.det_one, one_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_coe,
    ← mul_pow]
  congr 1
  field_simp [hg.ne']

/-- Quadratic form simplification (`arXiv:2509.15197`, Appendix 1, lines 664–666):
`X_{j,n}ᵀ (g P_{j,n}^γ + I_n)⁻¹ X_{j,n} = (1 + g)⁻¹ (X_{j,n}ᵀ X_{j,n} + g n R_{j,n}^γ)`. -/
theorem dotProduct_gProj_add_one_inv_mulVec {g : ℝ} (hg : 0 < g) (X : Matrix (Fin n) (Fin p) ℝ)
    (γ : Digraph (Fin p)) (j : Fin p)
    (hD : IsUnit (gramMatrix (parentDesignMatrix X γ j)).det) :
    sampleCol X j ⬝ᵥ ((g • parentProjectionMatrix X γ j + 1)⁻¹ *ᵥ sampleCol X j) =
      (1 + g)⁻¹ * (sampleCol X j ⬝ᵥ sampleCol X j + g * (n : ℝ) * empiricalNodeRSS X γ j) := by
  by_cases hn0 : n = 0
  · subst hn0; simp [sampleCol_def]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rw [woodbury_gProj_add_one_inv hg X γ j hD, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_add, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, empiricalNodeRSS_def]
  congr 2
  calc g * (sampleCol X j ⬝ᵥ ((1 - parentProjectionMatrix X γ j) *ᵥ sampleCol X j))
      = g * ((n : ℝ) * ((n : ℝ)⁻¹ *
          (sampleCol X j ⬝ᵥ ((1 - parentProjectionMatrix X γ j) *ᵥ sampleCol X j)))) := by
          rw [← mul_assoc (n : ℝ), mul_inv_cancel₀ hnR, one_mul]
    _ = g * (n : ℝ) *
          ((n : ℝ)⁻¹ * (sampleCol X j ⬝ᵥ ((1 - parentProjectionMatrix X γ j) *ᵥ sampleCol X j))) :=
          by ring

end WoodburyAndDeterminant

/-! ### 4. Working Likelihood, $g$-Prior, and Closed-Form Marginal Likelihood (Lemma 1) -/

section MarginalLikelihoodSection

variable {n p : ℕ}

/-- Nodewise Gaussian working likelihood factor for node `j` under candidate DAG `γ` with
parent coefficients `bj` and error variance `θ` (`arXiv:2509.15197`, `\eqref{eq:work_model}`). -/
noncomputable def nodeWorkingLikelihood (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p))
    (j : Fin p) (bj : ↥(parentFinset γ j) → ℝ) (θ : ℝ) : ℝ :=
  (2 * Real.pi * θ) ^ (-((n : ℝ) / 2)) *
    Real.exp (-(2 * θ)⁻¹ * ∑ i : Fin n, (X i j - (parentDesignMatrix X γ j *ᵥ bj) i) ^ 2)

/-- Definitional unfolding of `nodeWorkingLikelihood`. -/
lemma nodeWorkingLikelihood_def (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p))
    (j : Fin p) (bj : ↥(parentFinset γ j) → ℝ) (θ : ℝ) :
    nodeWorkingLikelihood X γ j bj θ =
      (2 * Real.pi * θ) ^ (-((n : ℝ) / 2)) *
        Real.exp (-(2 * θ)⁻¹ * ∑ i : Fin n, (X i j - (parentDesignMatrix X γ j *ᵥ bj) i) ^ 2) :=
  rfl

/-- Joint Gaussian working likelihood `ℓ(D_n | b^γ, θ, γ)` (`arXiv:2509.15197`,
`\eqref{eq:work_model}`). -/
noncomputable def workingLikelihood (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p))
    (b : (j : Fin p) → ↥(parentFinset γ j) → ℝ) (θ : ℝ) : ℝ :=
  (2 * Real.pi * θ) ^ (-((n * p : ℝ) / 2)) *
    Real.exp (-(2 * θ)⁻¹ * ∑ j : Fin p,
      ∑ i : Fin n, (X i j - (parentDesignMatrix X γ j *ᵥ b j) i) ^ 2)

/-- Definitional unfolding of `workingLikelihood`. -/
lemma workingLikelihood_def (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p))
    (b : (j : Fin p) → ↥(parentFinset γ j) → ℝ) (θ : ℝ) :
    workingLikelihood X γ b θ =
      (2 * Real.pi * θ) ^ (-((n * p : ℝ) / 2)) *
        Real.exp (-(2 * θ)⁻¹ * ∑ j : Fin p,
          ∑ i : Fin n, (X i j - (parentDesignMatrix X γ j *ᵥ b j) i) ^ 2) := rfl

/-- Factorization of `workingLikelihood X γ b θ` as a product over nodes `j : Fin p` when
`0 < θ`. -/
theorem workingLikelihood_eq_prod (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p))
    (b : (j : Fin p) → ↥(parentFinset γ j) → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    workingLikelihood X γ b θ = ∏ j : Fin p, nodeWorkingLikelihood X γ j (b j) θ := by
  have hbase : 0 ≤ 2 * Real.pi * θ := by positivity
  rw [workingLikelihood_def]
  simp_rw [nodeWorkingLikelihood_def, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hbase,
    ← Real.exp_sum, ← Finset.mul_sum]
  congr 2
  ring

/-- Zellner-type DAG `$g$-prior` density `π_{b,θ,j}^γ(b_j)` for node `j`, distributed as
`N(0, g θ (D_{j,n}^{γᵀ} D_{j,n}^γ)⁻¹)` (`arXiv:2509.15197`, `\eqref{eq:prior_dist}`). -/
noncomputable def gPriorNodeDensity (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p))
    (g θ : ℝ) (j : Fin p) (bj : ↥(parentFinset γ j) → ℝ) : ℝ :=
  let G := gramMatrix (parentDesignMatrix X γ j)
  (2 * Real.pi * g * θ) ^ (-(((parentFinset γ j).card : ℝ) / 2)) *
    Real.sqrt G.det *
    Real.exp (-(2 * g * θ)⁻¹ * (bj ⬝ᵥ (G *ᵥ bj)))

/-- Definitional unfolding of `gPriorNodeDensity`. -/
lemma gPriorNodeDensity_def (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p))
    (g θ : ℝ) (j : Fin p) (bj : ↥(parentFinset γ j) → ℝ) :
    gPriorNodeDensity X γ g θ j bj =
      let G := gramMatrix (parentDesignMatrix X γ j)
      (2 * Real.pi * g * θ) ^ (-(((parentFinset γ j).card : ℝ) / 2)) *
        Real.sqrt G.det *
        Real.exp (-(2 * g * θ)⁻¹ * (bj ⬝ᵥ (G *ᵥ bj))) := rfl

/-- Marginal likelihood (evidence) `m(D_n | γ)` obtained by integrating out `b^γ` under the
`$g$-prior` and `θ > 0` under the Jeffreys scale prior `π_θ(θ) ∝ θ⁻¹` (`arXiv:2509.15197`,
`\eqref{eq:marg_m}`). -/
noncomputable def marginalLikelihood (X : Matrix (Fin n) (Fin p) ℝ) (g : ℝ)
    (γ : Digraph (Fin p)) : ℝ :=
  ∫ θ in Set.Ioi (0 : ℝ),
    (∫ b : (j : Fin p) → ↥(parentFinset γ j) → ℝ,
      workingLikelihood X γ b θ * ∏ j : Fin p, gPriorNodeDensity X γ g θ j (b j)) * θ⁻¹

/-- Definitional unfolding of `marginalLikelihood`. -/
lemma marginalLikelihood_def (X : Matrix (Fin n) (Fin p) ℝ) (g : ℝ) (γ : Digraph (Fin p)) :
    marginalLikelihood X g γ =
      ∫ θ in Set.Ioi (0 : ℝ),
        (∫ b : (j : Fin p) → ↥(parentFinset γ j) → ℝ,
          workingLikelihood X γ b θ * ∏ j : Fin p, gPriorNodeDensity X γ g θ j (b j)) *
          θ⁻¹ := rfl

/-- Fubini factorization of the joint working likelihood and DAG `$g$-prior` integral over
`b : (j : Fin p) → ↥(parentFinset γ j) → ℝ` into a product of nodewise integrals when `0 < θ`. -/
theorem integral_workingLikelihood_mul_gPrior_eq_prod (X : Matrix (Fin n) (Fin p) ℝ)
    (γ : Digraph (Fin p)) (g : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (∫ b : (j : Fin p) → ↥(parentFinset γ j) → ℝ,
      workingLikelihood X γ b θ * ∏ j : Fin p, gPriorNodeDensity X γ g θ j (b j)) =
      ∏ j : Fin p, ∫ bj : ↥(parentFinset γ j) → ℝ,
        nodeWorkingLikelihood X γ j bj θ * gPriorNodeDensity X γ g θ j bj := by
  simp_rw [workingLikelihood_eq_prod X γ _ hθ, ← Finset.prod_mul_distrib]
  exact MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun j (bj : ↥(parentFinset γ j) → ℝ) ↦
      nodeWorkingLikelihood X γ j bj θ * gPriorNodeDensity X γ g θ j bj)

/-- Bayes factor `BF_n(γ₁, γ₂) = m(D_n | γ₁) / m(D_n | γ₂)` comparing candidate DAGs `γ₁` and
`γ₂` (`arXiv:2509.15197`, Section 3). -/
noncomputable def bayesFactor (X : Matrix (Fin n) (Fin p) ℝ) (g : ℝ)
    (γ₁ γ₂ : Digraph (Fin p)) : ℝ :=
  marginalLikelihood X g γ₁ / marginalLikelihood X g γ₂

/-- Definitional unfolding of `bayesFactor`. -/
lemma bayesFactor_def (X : Matrix (Fin n) (Fin p) ℝ) (g : ℝ) (γ₁ γ₂ : Digraph (Fin p)) :
    bayesFactor X g γ₁ γ₂ = marginalLikelihood X g γ₁ / marginalLikelihood X g γ₂ := rfl

private lemma node_quad_complete_square {g θ : ℝ} (hg : 0 < g) (hθ : 0 < θ)
    (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p)) (j : Fin p)
    (hD : IsUnit (gramMatrix (parentDesignMatrix X γ j)).det)
    (bj : ↥(parentFinset γ j) → ℝ) :
    let D := parentDesignMatrix X γ j
    let G := gramMatrix D
    let y := sampleCol X j
    let μ : ↥(parentFinset γ j) → ℝ := (g / (1 + g)) • (G⁻¹ *ᵥ (Dᵀ *ᵥ y))
    let M := ((1 + g) / (g * θ)) • G;
    -(2 * θ)⁻¹ * ∑ i : Fin n, (X i j - (D *ᵥ bj) i) ^ 2 +
        -(2 * g * θ)⁻¹ * (bj ⬝ᵥ (G *ᵥ bj)) =
      -(y ⬝ᵥ y + g * (y ⬝ᵥ ((1 - parentProjectionMatrix X γ j) *ᵥ y))) / (2 * (1 + g) * θ) +
        -(1 / 2 : ℝ) * ((bj - μ) ⬝ᵥ (M *ᵥ (bj - μ))) := by
  classical
  intro D G y μ M
  have hg1 : 0 < 1 + g := by linarith
  have hsum_sq :
      ∑ i : Fin n, (X i j - (D *ᵥ bj) i) ^ 2 =
        y ⬝ᵥ y - 2 * (bj ⬝ᵥ (Dᵀ *ᵥ y)) + bj ⬝ᵥ (G *ᵥ bj) := by
    have hdot : ∑ i : Fin n, (X i j - (D *ᵥ bj) i) ^ 2 = (y - D *ᵥ bj) ⬝ᵥ (y - D *ᵥ bj) := by
      simp [dotProduct, y, sq]
    have hcross : (D *ᵥ bj) ⬝ᵥ y = bj ⬝ᵥ (Dᵀ *ᵥ y) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec]
      have hvec : y ᵥ* D = Dᵀ *ᵥ y := by
        rw [← Matrix.transpose_transpose D, Matrix.vecMul_transpose, Matrix.transpose_transpose]
      rw [hvec, dotProduct_comm]
    have hquad : (D *ᵥ bj) ⬝ᵥ (D *ᵥ bj) = bj ⬝ᵥ (G *ᵥ bj) := by
      rw [Matrix.dotProduct_mulVec]
      have hvec : (D *ᵥ bj) ᵥ* D = Dᵀ *ᵥ (D *ᵥ bj) := by
        rw [← Matrix.transpose_transpose D, Matrix.vecMul_transpose, Matrix.transpose_transpose]
      rw [hvec, Matrix.mulVec_mulVec, ← gramMatrix_def, dotProduct_comm]
    rw [hdot, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y (D *ᵥ bj),
      hcross, hquad]
    ring
  have hG_symm : ∀ u v : ↥(parentFinset γ j) → ℝ, u ⬝ᵥ (G *ᵥ v) = v ⬝ᵥ (G *ᵥ u) := by
    intro u v
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, gramMatrix_transpose,
      dotProduct_comm]
  have hGμ : G *ᵥ μ = (g / (1 + g)) • (Dᵀ *ᵥ y) := by
    simp only [μ, Matrix.mulVec_smul]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hD, Matrix.one_mulVec]
  have hμGμ : μ ⬝ᵥ (G *ᵥ μ) = (g / (1 + g)) ^ 2 * (y ⬝ᵥ (parentProjectionMatrix X γ j *ᵥ y)) := by
    rw [hGμ]
    simp only [μ, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hproj : (Dᵀ *ᵥ y) ⬝ᵥ (G⁻¹ *ᵥ (Dᵀ *ᵥ y)) = y ⬝ᵥ (parentProjectionMatrix X γ j *ᵥ y) := by
      change (Dᵀ *ᵥ y) ⬝ᵥ (G⁻¹ *ᵥ (Dᵀ *ᵥ y)) = y ⬝ᵥ ((D * G⁻¹ * Dᵀ) *ᵥ y)
      rw [← Matrix.mulVec_mulVec y (D * G⁻¹) Dᵀ,
        ← Matrix.mulVec_mulVec (Dᵀ *ᵥ y) D G⁻¹, Matrix.dotProduct_mulVec y D]
      have hvec : y ᵥ* D = Dᵀ *ᵥ y := by
        rw [← Matrix.transpose_transpose D, Matrix.vecMul_transpose, Matrix.transpose_transpose]
      rw [hvec]
    rw [dotProduct_comm (G⁻¹ *ᵥ (Dᵀ *ᵥ y)) (Dᵀ *ᵥ y), hproj]
    ring
  have hM_quad :
      (bj - μ) ⬝ᵥ (M *ᵥ (bj - μ)) =
        ((1 + g) / (g * θ)) *
          (bj ⬝ᵥ (G *ᵥ bj) - 2 * (g / (1 + g)) * (bj ⬝ᵥ (Dᵀ *ᵥ y)) +
            (g / (1 + g)) ^ 2 * (y ⬝ᵥ (parentProjectionMatrix X γ j *ᵥ y))) := by
    simp only [M, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    have hμ_dot :
        μ ⬝ᵥ ((g / (1 + g)) • (Dᵀ *ᵥ y)) =
          (g / (1 + g)) ^ 2 * (y ⬝ᵥ (parentProjectionMatrix X γ j *ᵥ y)) := by
      rw [← hGμ, hμGμ]
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hG_symm μ bj,
      hGμ, hμ_dot, dotProduct_smul, smul_eq_mul]
    ring
  have hproj_sub :
      y ⬝ᵥ ((1 - parentProjectionMatrix X γ j) *ᵥ y) =
        y ⬝ᵥ y - y ⬝ᵥ (parentProjectionMatrix X γ j *ᵥ y) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  rw [hsum_sq, hM_quad, hproj_sub]
  field_simp [hg.ne', hθ.ne', hg1.ne']
  ring

private lemma integral_exp_neg_half_quadForm_posDef {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosDef) :
    ∫ s : V → ℝ, Real.exp (-(1 / 2 : ℝ) * dotProduct s (M *ᵥ s)) =
      Real.sqrt (2 * Real.pi) ^ Fintype.card V / Real.sqrt M.det := by
  set S : Matrix V V ℝ := M⁻¹
  have hdetM : 0 < M.det := hM.det_pos
  have hprob : (multivariateGaussian (0 : EuclideanSpace ℝ V) S) Set.univ = 1 := measure_univ
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hM.inv 0,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
  have htrans : ∫⁻ s : V → ℝ, TauCeti.Probability.multivariateGaussianPDF
      (0 : EuclideanSpace ℝ V) S (WithLp.toLp 2 s) = 1 :=
    ((PiLp.volume_preserving_toLp V).lintegral_comp
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S)).trans hprob
  set c : ℝ := (Real.sqrt (2 * Real.pi) ^ Fintype.card V)⁻¹ * Real.sqrt M.det
  have hc_pos : 0 < c := by positivity
  have hpi : (2 * Real.pi) ^ (-(Fintype.card V : ℝ) / 2) =
      (Real.sqrt (2 * Real.pi) ^ Fintype.card V)⁻¹ := by
    have h2pi : 0 ≤ 2 * Real.pi := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h2pi, ← Real.rpow_neg h2pi]
    congr 1; ring
  have hdet : S.det ^ (-(1 : ℝ) / 2) = Real.sqrt M.det := by
    rw [show S.det = M.det⁻¹ by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv'],
      Real.inv_rpow hdetM.le, ← Real.rpow_neg hdetM.le, Real.sqrt_eq_rpow]; congr 1; ring
  have hpdf : ∀ s : V → ℝ,
      TauCeti.Probability.multivariateGaussianPDF (0 : EuclideanSpace ℝ V) S (WithLp.toLp 2 s) =
        ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * dotProduct s (M *ᵥ s))) :=
    fun s ↦ by
      rw [TauCeti.Probability.multivariateGaussianPDF_def,
        TauCeti.Probability.multivariateGaussianPDFReal_def]; simp only [sub_zero]
      rw [Matrix.nonsing_inv_nonsing_inv M hdetM.ne'.isUnit, hpi, hdet,
        ← ENNReal.ofReal_mul hc_pos.le]; congr 1
      have hlin : (M.toEuclideanLin (WithLp.toLp 2 s)).ofLp = M *ᵥ s := by
        simpa only [Matrix.toLin'_apply] using
          Matrix.ofLp_toLpLin (p := 2) (q := 2) M (WithLp.toLp 2 s)
      have hinner :
          inner ℝ (WithLp.toLp 2 s) (M.toEuclideanLin (WithLp.toLp 2 s)) =
            dotProduct s (M *ᵥ s) := by
        rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [show (M.toEuclideanLin (WithLp.toLp 2 s)) i = (M *ᵥ s) i from congr_fun hlin i,
            mul_comm]
      rw [hinner]; change c * Real.exp (-dotProduct s (M *ᵥ s) / 2) = _; congr 2; ring
  simp_rw [hpdf] at htrans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at htrans
  have hce : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hlint : ∫⁻ s : V → ℝ, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * dotProduct s (M *ᵥ s))) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) ^ Fintype.card V / Real.sqrt M.det) := by
    have hdiv : ∫⁻ s : V → ℝ, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * dotProduct s (M *ᵥ s))) =
        (ENNReal.ofReal c)⁻¹ := by
      rw [← ENNReal.mul_right_inj hce ENNReal.ofReal_ne_top,
        ENNReal.mul_inv_cancel hce ENNReal.ofReal_ne_top]; exact htrans
    rw [hdiv, ← ENNReal.ofReal_inv_of_pos hc_pos]; congr 1
    simp only [c, mul_inv, inv_inv, div_eq_mul_inv]
  have hint : Integrable (fun s : V → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct s (M *ᵥ s))) := by
    refine ⟨(Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        (continuous_apply i).mul (continuous_finsetSum _ fun j _ ↦
          continuous_const.mul (continuous_apply j))))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]; simp_rw [Real.eNorm_eq_ofReal (Real.exp_nonneg _)]
    rw [hlint]; exact ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)] at hlint
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.exp_nonneg _)
    (by positivity)).mp hlint

private lemma integral_Ioi_inv_smul_comp_inv (h : ℝ → ℝ) :
    (∫ t : ℝ in Set.Ioi 0, t⁻¹ • h t⁻¹) = ∫ t : ℝ in Set.Ioi 0, t⁻¹ • h t := by
  rw [← integral_comp_rpow_Ioi (fun u : ℝ ↦ u⁻¹ • h u) (p := -1) (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := ht
  change t⁻¹ • h t⁻¹ = (|-1| * t ^ ((-1 : ℝ) - 1)) • ((t ^ (-1 : ℝ))⁻¹ • h (t ^ (-1 : ℝ)))
  rw [Real.rpow_neg_one, inv_inv, abs_neg, abs_one, one_mul, smul_smul]
  congr 1
  rw [show (-1 : ℝ) - 1 = -2 by norm_num, ← Real.rpow_add_one ht0.ne',
    show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]

private lemma integral_nodeWorkingLikelihood_mul_gPrior {g θ : ℝ} (hg : 0 < g) (hθ : 0 < θ)
    (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p)) (j : Fin p)
    (hD : IsUnit (gramMatrix (parentDesignMatrix X γ j)).det) :
    (∫ bj : ↥(parentFinset γ j) → ℝ,
      nodeWorkingLikelihood X γ j bj θ * gPriorNodeDensity X γ g θ j bj) =
      (2 * Real.pi * θ) ^ (-((n : ℝ) / 2)) *
        (1 + g) ^ (-(((parentFinset γ j).card : ℝ) / 2)) *
        Real.exp (-(sampleCol X j ⬝ᵥ sampleCol X j +
          g * (sampleCol X j ⬝ᵥ ((1 - parentProjectionMatrix X γ j) *ᵥ sampleCol X j))) /
          (2 * (1 + g) * θ)) := by
  classical
  let D := parentDesignMatrix X γ j
  let G := gramMatrix D
  let y := sampleCol X j
  let d : ℕ := (parentFinset γ j).card
  have hg1 : 0 < 1 + g := by linarith
  have hG_pos : G.PosDef :=
    (posDef_gramMatrix_iff_injective D).mpr ((isUnit_det_gramMatrix_iff_injective D).mp hD)
  have hG_det_pos : 0 < G.det := hG_pos.det_pos
  let c : ℝ := (1 + g) / (g * θ)
  have hc_pos : 0 < c := by positivity
  let M : Matrix ↥(parentFinset γ j) ↥(parentFinset γ j) ℝ := c • G
  have hM_pos : M.PosDef := hG_pos.smul hc_pos
  let μ : ↥(parentFinset γ j) → ℝ := (g / (1 + g)) • (G⁻¹ *ᵥ (Dᵀ *ᵥ y))
  let pre : ℝ :=
    (2 * Real.pi * θ) ^ (-((n : ℝ) / 2)) *
      (2 * Real.pi * g * θ) ^ (-((d : ℝ) / 2)) *
      Real.sqrt G.det *
      Real.exp (-(y ⬝ᵥ y + g * (y ⬝ᵥ ((1 - parentProjectionMatrix X γ j) *ᵥ y))) /
        (2 * (1 + g) * θ))
  have hint_eq :
      (fun bj : ↥(parentFinset γ j) → ℝ ↦
        nodeWorkingLikelihood X γ j bj θ * gPriorNodeDensity X γ g θ j bj) =
      fun bj ↦ pre * Real.exp (-(1 / 2 : ℝ) * ((bj - μ) ⬝ᵥ (M *ᵥ (bj - μ)))) := by
    ext bj
    rw [nodeWorkingLikelihood_def, gPriorNodeDensity_def]
    dsimp only [D, G, y, d, pre, M, μ, c]
    calc ((2 * Real.pi * θ) ^ (-((n : ℝ) / 2)) *
          Real.exp (-(2 * θ)⁻¹ * ∑ i : Fin n, (X i j - (parentDesignMatrix X γ j *ᵥ bj) i) ^ 2)) *
          ((2 * Real.pi * g * θ) ^ (-(((parentFinset γ j).card : ℝ) / 2)) *
            Real.sqrt (gramMatrix (parentDesignMatrix X γ j)).det *
            Real.exp (-(2 * g * θ)⁻¹ * (bj ⬝ᵥ (gramMatrix (parentDesignMatrix X γ j) *ᵥ bj))))
        = ((2 * Real.pi * θ) ^ (-((n : ℝ) / 2)) *
            (2 * Real.pi * g * θ) ^ (-(((parentFinset γ j).card : ℝ) / 2)) *
            Real.sqrt (gramMatrix (parentDesignMatrix X γ j)).det) *
            (Real.exp (-(2 * θ)⁻¹ * ∑ i : Fin n, (X i j - (parentDesignMatrix X γ j *ᵥ bj) i) ^ 2) *
              Real.exp (-(2 * g * θ)⁻¹ *
                (bj ⬝ᵥ (gramMatrix (parentDesignMatrix X γ j) *ᵥ bj)))) := by
          ring
      _ = ((2 * Real.pi * θ) ^ (-((n : ℝ) / 2)) *
            (2 * Real.pi * g * θ) ^ (-(((parentFinset γ j).card : ℝ) / 2)) *
            Real.sqrt (gramMatrix (parentDesignMatrix X γ j)).det) *
            Real.exp (-(2 * θ)⁻¹ * ∑ i : Fin n, (X i j - (parentDesignMatrix X γ j *ᵥ bj) i) ^ 2 +
              -(2 * g * θ)⁻¹ * (bj ⬝ᵥ (gramMatrix (parentDesignMatrix X γ j) *ᵥ bj))) := by
          rw [← Real.exp_add]
      _ = ((2 * Real.pi * θ) ^ (-((n : ℝ) / 2)) *
            (2 * Real.pi * g * θ) ^ (-(((parentFinset γ j).card : ℝ) / 2)) *
            Real.sqrt (gramMatrix (parentDesignMatrix X γ j)).det) *
            Real.exp (-(sampleCol X j ⬝ᵥ sampleCol X j +
              g * (sampleCol X j ⬝ᵥ ((1 - parentProjectionMatrix X γ j) *ᵥ sampleCol X j))) /
              (2 * (1 + g) * θ) +
              -(1 / 2 : ℝ) * ((bj - (g / (1 + g)) • ((gramMatrix (parentDesignMatrix X γ j))⁻¹ *ᵥ
                ((parentDesignMatrix X γ j)ᵀ *ᵥ sampleCol X j))) ⬝ᵥ
                ((((1 + g) / (g * θ)) • gramMatrix (parentDesignMatrix X γ j)) *ᵥ
                  (bj - (g / (1 + g)) • ((gramMatrix (parentDesignMatrix X γ j))⁻¹ *ᵥ
                    ((parentDesignMatrix X γ j)ᵀ *ᵥ sampleCol X j)))))) := by
          rw [node_quad_complete_square hg hθ X γ j hD bj]
      _ = _ := by rw [Real.exp_add]; ring
  rw [hint_eq, integral_const_mul,
    integral_sub_right_eq_self (fun s : ↥(parentFinset γ j) → ℝ ↦
      Real.exp (-(1 / 2 : ℝ) * (s ⬝ᵥ (M *ᵥ s)))) μ,
    integral_exp_neg_half_quadForm_posDef hM_pos, Fintype.card_coe]
  have hMdet_eq : M.det = c ^ d * G.det := by
    dsimp only [M, d]
    rw [Matrix.det_smul, Fintype.card_coe]
  have hMdet : Real.sqrt M.det = c ^ ((d : ℝ) / 2) * Real.sqrt G.det := by
    rw [hMdet_eq, Real.sqrt_mul (pow_nonneg hc_pos.le d), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hc_pos.le]
    congr 2
    ring
  have h2pi : Real.sqrt (2 * Real.pi) ^ d = (2 * Real.pi) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hsplit1 :
      (2 * Real.pi * g * θ) ^ (-((d : ℝ) / 2)) =
        (2 * Real.pi) ^ (-((d : ℝ) / 2)) * (g * θ) ^ (-((d : ℝ) / 2)) := by
    rw [show 2 * Real.pi * g * θ = (2 * Real.pi) * (g * θ) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
  have hsplit2 :
      c ^ ((d : ℝ) / 2) = (1 + g) ^ ((d : ℝ) / 2) * (g * θ) ^ (-((d : ℝ) / 2)) := by
    rw [show c = (1 + g) * (g * θ)⁻¹ by simp [c, div_eq_mul_inv],
      Real.mul_rpow hg1.le (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity)]
  dsimp only [pre]
  rw [hMdet, h2pi, hsplit1, hsplit2]
  have hsqrtG_ne : Real.sqrt G.det ≠ 0 := (Real.sqrt_pos.mpr hG_det_pos).ne'
  have h2pi_cancel : (2 * Real.pi) ^ (-((d : ℝ) / 2)) * (2 * Real.pi) ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
  have hgθ_ne : (g * θ) ^ (-((d : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hg1_rpow :
      ((1 + g) ^ ((d : ℝ) / 2))⁻¹ = (1 + g) ^ (-((d : ℝ) / 2)) :=
    (Real.rpow_neg hg1.le ((d : ℝ) / 2)).symm
  calc ((2 * Real.pi * θ) ^ (-((n : ℝ) / 2)) *
        ((2 * Real.pi) ^ (-((d : ℝ) / 2)) * (g * θ) ^ (-((d : ℝ) / 2))) *
        Real.sqrt G.det *
        Real.exp (-(y ⬝ᵥ y + g * (y ⬝ᵥ ((1 - parentProjectionMatrix X γ j) *ᵥ y))) /
          (2 * (1 + g) * θ))) *
        ((2 * Real.pi) ^ ((d : ℝ) / 2) /
          ((1 + g) ^ ((d : ℝ) / 2) * (g * θ) ^ (-((d : ℝ) / 2)) * Real.sqrt G.det))
      = (2 * Real.pi * θ) ^ (-((n : ℝ) / 2)) *
          ((2 * Real.pi) ^ (-((d : ℝ) / 2)) * (2 * Real.pi) ^ ((d : ℝ) / 2)) *
          ((g * θ) ^ (-((d : ℝ) / 2)) / (g * θ) ^ (-((d : ℝ) / 2))) *
          (Real.sqrt G.det / Real.sqrt G.det) *
          ((1 + g) ^ ((d : ℝ) / 2))⁻¹ *
          Real.exp (-(y ⬝ᵥ y + g * (y ⬝ᵥ ((1 - parentProjectionMatrix X γ j) *ᵥ y))) /
            (2 * (1 + g) * θ)) := by ring
    _ = _ := by
          rw [h2pi_cancel, div_self hgθ_ne, div_self hsqrtG_ne, hg1_rpow]
          ring

private lemma integral_Ioi_rpow_neg_sub_one_mul_exp_neg_div {α S : ℝ} (hα : 0 < α) (hS : 0 < S) :
    (∫ θ in Set.Ioi (0 : ℝ), θ ^ (-α - 1) * Real.exp (-S / θ)) = S ^ (-α) * Real.Gamma α := by
  let h : ℝ → ℝ := fun u ↦ u ^ α * Real.exp (-S * u)
  have hcongr : Set.EqOn (fun θ : ℝ ↦ θ ^ (-α - 1) * Real.exp (-S / θ))
      (fun θ : ℝ ↦ θ⁻¹ • h θ⁻¹) (Set.Ioi 0) := by
    intro θ hθ
    have hθ0 : 0 < θ := hθ
    change θ ^ (-α - 1) * Real.exp (-S / θ) = θ⁻¹ * (θ⁻¹ ^ α * Real.exp (-S * θ⁻¹))
    rw [Real.inv_rpow hθ0.le, ← Real.rpow_neg hθ0.le, ← Real.rpow_neg_one,
      ← mul_assoc, ← Real.rpow_add hθ0, div_eq_mul_inv, Real.rpow_neg_one]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_Ioi_inv_smul_comp_inv]
  have hcongr2 : Set.EqOn (fun u : ℝ ↦ u⁻¹ • h u)
      (fun u : ℝ ↦ u ^ (α - 1) * Real.exp (-(S * u))) (Set.Ioi 0) := by
    intro u hu
    have hu0 : 0 < u := hu
    change u⁻¹ * (u ^ α * Real.exp (-S * u)) = u ^ (α - 1) * Real.exp (-(S * u))
    rw [← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hu0, neg_add_eq_sub, neg_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr2,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hα hS, one_div, Real.inv_rpow hS.le,
    ← Real.rpow_neg hS.le]

private lemma integral_nodeWorkingLikelihood_mul_gPrior_woodbury {g θ : ℝ} (hg : 0 < g)
    (hθ : 0 < θ) (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p)) (j : Fin p)
    (hD : IsUnit (gramMatrix (parentDesignMatrix X γ j)).det) :
    (∫ bj : ↥(parentFinset γ j) → ℝ,
      nodeWorkingLikelihood X γ j bj θ * gPriorNodeDensity X γ g θ j bj) =
      (2 * Real.pi * θ) ^ (-((n : ℝ) / 2)) *
        (Real.sqrt (g • parentProjectionMatrix X γ j + 1).det)⁻¹ *
        Real.exp (-(2 * θ)⁻¹ *
          (sampleCol X j ⬝ᵥ ((g • parentProjectionMatrix X γ j + 1)⁻¹ *ᵥ sampleCol X j))) := by
  have hg1 : 0 < 1 + g := by linarith
  rw [integral_nodeWorkingLikelihood_mul_gPrior hg hθ X γ j hD]
  have hdet :
      (Real.sqrt (g • parentProjectionMatrix X γ j + 1).det)⁻¹ =
        (1 + g) ^ (-(((parentFinset γ j).card : ℝ) / 2)) := by
    rw [det_gProj_add_one hg X γ j hD, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hg1.le, ← Real.rpow_neg hg1.le]
    congr 1
    ring
  have hquad :
      -(2 * θ)⁻¹ *
          (sampleCol X j ⬝ᵥ ((g • parentProjectionMatrix X γ j + 1)⁻¹ *ᵥ sampleCol X j)) =
        -(sampleCol X j ⬝ᵥ sampleCol X j +
          g * (sampleCol X j ⬝ᵥ ((1 - parentProjectionMatrix X γ j) *ᵥ sampleCol X j))) /
          (2 * (1 + g) * θ) := by
    rw [dotProduct_gProj_add_one_inv_mulVec hg X γ j hD]
    by_cases hn0 : n = 0
    · subst hn0
      simp [sampleCol_def]
    · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      rw [empiricalNodeRSS_def]
      field_simp [hg1.ne', hθ.ne', hnR]
  rw [hdet, hquad]

/-- Intermediate Woodbury and matrix-determinant representation of `marginalLikelihood` after
integrating out `b^γ` and `θ` (`arXiv:2509.15197`, Appendix 1, `\eqref{eq:marg_theta}`). -/
theorem marginalLikelihood_eq_woodbury_form (hn : 0 < n) (hp : 0 < p) {g : ℝ} (hg : 0 < g)
    (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p))
    (hD : ∀ j : Fin p, IsUnit (gramMatrix (parentDesignMatrix X γ j)).det)
    (hpos : 0 < ∑ j : Fin p,
      sampleCol X j ⬝ᵥ ((g • parentProjectionMatrix X γ j + 1)⁻¹ *ᵥ sampleCol X j)) :
    marginalLikelihood X g γ =
      (Real.pi ^ (-((n * p : ℝ) / 2)) * Real.Gamma ((n * p : ℝ) / 2)) *
        (∑ j : Fin p,
          sampleCol X j ⬝ᵥ ((g • parentProjectionMatrix X γ j + 1)⁻¹ *ᵥ sampleCol X j)) ^
          (-((n * p : ℝ) / 2)) /
        ∏ j : Fin p, Real.sqrt (g • parentProjectionMatrix X γ j + 1).det := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let α : ℝ := (n * p : ℝ) / 2
  have hα : 0 < α := by positivity
  let Q : ℝ := ∑ j : Fin p,
    sampleCol X j ⬝ᵥ ((g • parentProjectionMatrix X γ j + 1)⁻¹ *ᵥ sampleCol X j)
  have hQ : 0 < Q := hpos
  let S : ℝ := Q / 2
  have hS : 0 < S := by positivity
  let Ddet : ℝ := ∏ j : Fin p, Real.sqrt (g • parentProjectionMatrix X γ j + 1).det
  let C : ℝ := (2 * Real.pi) ^ (-α) * Ddet⁻¹
  have houter :
      Set.EqOn
        (fun θ : ℝ ↦
          (∫ b : (j : Fin p) → ↥(parentFinset γ j) → ℝ,
            workingLikelihood X γ b θ * ∏ j : Fin p, gPriorNodeDensity X γ g θ j (b j)) * θ⁻¹)
        (fun θ : ℝ ↦ C * (θ ^ (-α - 1) * Real.exp (-S / θ)))
        (Set.Ioi 0) := by
    intro θ hθ
    have hθ0 : 0 < θ := hθ
    dsimp only
    rw [integral_workingLikelihood_mul_gPrior_eq_prod X γ g hθ0]
    simp_rw [integral_nodeWorkingLikelihood_mul_gPrior_woodbury hg hθ0 X γ _ (hD _),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hp1 :
        ((2 * Real.pi * θ) ^ (-((n : ℝ) / 2))) ^ p = (2 * Real.pi) ^ (-α) * θ ^ (-α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        Real.mul_rpow (by positivity) hθ0.le]
      congr 1 <;> (congr 1; dsimp only [α]; ring)
    have hp2 :
        (∏ j : Fin p, (Real.sqrt (g • parentProjectionMatrix X γ j + 1).det)⁻¹) = Ddet⁻¹ := by
      rw [Finset.prod_inv_distrib]
    have hp3 :
        (∏ j : Fin p,
          Real.exp (-(2 * θ)⁻¹ *
            (sampleCol X j ⬝ᵥ ((g • parentProjectionMatrix X γ j + 1)⁻¹ *ᵥ sampleCol X j)))) =
          Real.exp (-S / θ) := by
      rw [← Real.exp_sum, ← Finset.mul_sum]
      congr 1
      change -(2 * θ)⁻¹ * Q = -S / θ
      dsimp only [S]
      field_simp [hθ0.ne']
    have hθ_pow : θ ^ (-α) * θ⁻¹ = θ ^ (-α - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hθ0, sub_eq_add_neg]
    rw [hp1, hp2, hp3]
    dsimp only [C]
    calc ((2 * Real.pi) ^ (-α) * θ ^ (-α) * Ddet⁻¹ * Real.exp (-S / θ)) * θ⁻¹
        = ((2 * Real.pi) ^ (-α) * Ddet⁻¹) * ((θ ^ (-α) * θ⁻¹) * Real.exp (-S / θ)) := by ring
      _ = _ := by rw [hθ_pow]
  rw [marginalLikelihood_def, setIntegral_congr_fun measurableSet_Ioi houter, integral_const_mul,
    integral_Ioi_rpow_neg_sub_one_mul_exp_neg_div hα hS]
  have hS_pow : S ^ (-α) = Q ^ (-α) * (2 : ℝ) ^ α := by
    have hS_eq : S = Q * (2 : ℝ)⁻¹ := by dsimp only [S]; rw [div_eq_mul_inv]
    rw [hS_eq, Real.mul_rpow hQ.le (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), neg_neg]
  have h2pi_pow : (2 * Real.pi) ^ (-α) = (2 : ℝ) ^ (-α) * Real.pi ^ (-α) :=
    Real.mul_rpow (by positivity) Real.pi_pos.le
  have h2_cancel : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ α = 1 := by
    rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
  dsimp only [C]
  rw [hS_pow, h2pi_pow]
  calc ((2 : ℝ) ^ (-α) * Real.pi ^ (-α) * Ddet⁻¹) * (Q ^ (-α) * (2 : ℝ) ^ α * Real.Gamma α)
      = ((2 : ℝ) ^ (-α) * (2 : ℝ) ^ α) * (Real.pi ^ (-α) * Real.Gamma α) * Q ^ (-α) * Ddet⁻¹ := by
          ring
    _ = (Real.pi ^ (-((n * p : ℝ) / 2)) * Real.Gamma ((n * p : ℝ) / 2)) *
          Q ^ (-((n * p : ℝ) / 2)) / Ddet := by
          dsimp only [α]
          rw [h2_cancel, one_mul, ← div_eq_mul_inv]

/-- **Lemma 1**: closed-form marginal likelihood for candidate DAG `γ`
under the Gaussian working model and DAG `$g$-prior` + Jeffreys scale prior:
`m(D_n | γ) = ((π n)^(-np/2) Γ(np/2)) (V_n + g R_n^γ)^(-np/2) (1 + g)^((np - |γ|)/2)`. -/
theorem marginalLikelihood_eq (hn : 0 < n) (hp : 0 < p) {g : ℝ} (hg : 0 < g)
    (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p))
    (hD : ∀ j : Fin p, IsUnit (gramMatrix (parentDesignMatrix X γ j)).det)
    (hpos : 0 < empiricalTotalVar X + g * empiricalTotalRSS X γ) :
    marginalLikelihood X g γ =
      ((Real.pi * n) ^ (-((n * p : ℝ) / 2)) * Real.Gamma ((n * p : ℝ) / 2)) *
        (empiricalTotalVar X + g * empiricalTotalRSS X γ) ^ (-((n * p : ℝ) / 2)) *
        (1 + g) ^ (((n * p : ℝ) - γ.arcCount) / 2) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hg1 : 0 < 1 + g := by linarith
  let V := empiricalTotalVar X
  let R := empiricalTotalRSS X γ
  have hsum_quad :
      (∑ j : Fin p,
        sampleCol X j ⬝ᵥ ((g • parentProjectionMatrix X γ j + 1)⁻¹ *ᵥ sampleCol X j)) =
        (1 + g)⁻¹ * ((n : ℝ) * (V + g * R)) := by
    simp_rw [dotProduct_gProj_add_one_inv_mulVec hg X γ _ (hD _), ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hV : ∑ j : Fin p, (sampleCol X j ⬝ᵥ sampleCol X j) = (n : ℝ) * V := by
      dsimp only [V]
      rw [empiricalTotalVar_def, ← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul]
    have hR : ∑ j : Fin p, empiricalNodeRSS X γ j = R := rfl
    rw [hV, hR]
    ring
  have hpos_w :
      0 < ∑ j : Fin p,
        sampleCol X j ⬝ᵥ ((g • parentProjectionMatrix X γ j + 1)⁻¹ *ᵥ sampleCol X j) := by
    rw [hsum_quad]
    exact mul_pos (inv_pos.mpr hg1) (mul_pos hnR hpos)
  have hdet_prod :
      (∏ j : Fin p, Real.sqrt (g • parentProjectionMatrix X γ j + 1).det) =
        (1 + g) ^ ((γ.arcCount : ℝ) / 2) := by
    have hterm :
        ∀ j : Fin p,
          Real.sqrt (g • parentProjectionMatrix X γ j + 1).det =
            (1 + g) ^ (((parentFinset γ j).card : ℝ) / 2) := fun j ↦ by
      rw [det_gProj_add_one hg X γ j (hD j), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul hg1.le]
      congr 1
      ring
    simp_rw [hterm, ← Real.rpow_sum_of_pos hg1]
    congr 1
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_card_parentFinset]
  rw [marginalLikelihood_eq_woodbury_form hn hp hg X γ hD hpos_w, hsum_quad, hdet_prod]
  let α : ℝ := (n * p : ℝ) / 2
  have hquad_pow :
      ((1 + g)⁻¹ * ((n : ℝ) * (V + g * R))) ^ (-α) =
        (1 + g) ^ α * (n : ℝ) ^ (-α) * (V + g * R) ^ (-α) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hnR.le hpos.le, Real.inv_rpow hg1.le, ← Real.rpow_neg hg1.le, neg_neg]
    ring
  have hpin_pow : (Real.pi * n) ^ (-α) = Real.pi ^ (-α) * (n : ℝ) ^ (-α) :=
    Real.mul_rpow Real.pi_pos.le hnR.le
  have hg1_div :
      (1 + g) ^ α / (1 + g) ^ ((γ.arcCount : ℝ) / 2) =
        (1 + g) ^ (((n * p : ℝ) - γ.arcCount) / 2) := by
    rw [← Real.rpow_sub hg1]
    congr 1
    dsimp only [α]
    ring
  change (Real.pi ^ (-α) * Real.Gamma α) *
      ((1 + g)⁻¹ * ((n : ℝ) * (V + g * R))) ^ (-α) /
      (1 + g) ^ ((γ.arcCount : ℝ) / 2) =
    ((Real.pi * n) ^ (-α) * Real.Gamma α) * (V + g * R) ^ (-α) *
      (1 + g) ^ (((n * p : ℝ) - γ.arcCount) / 2)
  rw [hquad_pow, hpin_pow]
  calc (Real.pi ^ (-α) * Real.Gamma α) *
        ((1 + g) ^ α * (n : ℝ) ^ (-α) * (V + g * R) ^ (-α)) /
        (1 + g) ^ ((γ.arcCount : ℝ) / 2)
      = (Real.pi ^ (-α) * (n : ℝ) ^ (-α) * Real.Gamma α) * (V + g * R) ^ (-α) *
          ((1 + g) ^ α / (1 + g) ^ ((γ.arcCount : ℝ) / 2)) := by ring
    _ = _ := by rw [hg1_div]

/-- Strict positivity of `marginalLikelihood X g γ` under full parent-design rank and
`0 < empiricalTotalVar X + g * empiricalTotalRSS X γ`. -/
theorem marginalLikelihood_pos (hn : 0 < n) (hp : 0 < p) {g : ℝ} (hg : 0 < g)
    (X : Matrix (Fin n) (Fin p) ℝ) (γ : Digraph (Fin p))
    (hD : ∀ j : Fin p, IsUnit (gramMatrix (parentDesignMatrix X γ j)).det)
    (hpos : 0 < empiricalTotalVar X + g * empiricalTotalRSS X γ) :
    0 < marginalLikelihood X g γ := by
  rw [marginalLikelihood_eq hn hp hg X γ hD hpos]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hGamma : 0 < Real.Gamma ((n * p : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Unconditional nonnegativity of `marginalLikelihood X g γ` for all `X`, `γ`, `n`, `p`, and
`0 < g`. -/
theorem marginalLikelihood_nonneg {g : ℝ} (hg : 0 < g) (X : Matrix (Fin n) (Fin p) ℝ)
    (γ : Digraph (Fin p)) :
    0 ≤ marginalLikelihood X g γ := by
  rw [marginalLikelihood_def]
  refine setIntegral_nonneg measurableSet_Ioi fun θ hθ ↦ ?_
  have hθ0 : 0 < θ := hθ
  refine mul_nonneg (integral_nonneg fun b ↦ mul_nonneg ?_ (Finset.prod_nonneg fun j _ ↦ ?_))
    (inv_nonneg.mpr hθ0.le)
  · rw [workingLikelihood_def]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)
  · rw [gPriorNodeDensity_def]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _))
      (Real.exp_nonneg _)

/-- Closed-form Bayes factor `BF_n(γ₁, γ₂) = m(D_n | γ₁) / m(D_n | γ₂)` (`arXiv:2509.15197`,
Section 3). -/
theorem bayesFactor_eq (hn : 0 < n) (hp : 0 < p) {g : ℝ} (hg : 0 < g)
    (X : Matrix (Fin n) (Fin p) ℝ) (γ₁ γ₂ : Digraph (Fin p))
    (hD₁ : ∀ j : Fin p, IsUnit (gramMatrix (parentDesignMatrix X γ₁ j)).det)
    (hD₂ : ∀ j : Fin p, IsUnit (gramMatrix (parentDesignMatrix X γ₂ j)).det)
    (hpos₁ : 0 < empiricalTotalVar X + g * empiricalTotalRSS X γ₁)
    (hpos₂ : 0 < empiricalTotalVar X + g * empiricalTotalRSS X γ₂) :
    bayesFactor X g γ₁ γ₂ =
      ((empiricalTotalVar X + g * empiricalTotalRSS X γ₁) /
        (empiricalTotalVar X + g * empiricalTotalRSS X γ₂)) ^ (-((n * p : ℝ) / 2)) *
        (1 + g) ^ (((γ₂.arcCount : ℝ) - γ₁.arcCount) / 2) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hg1 : 0 < 1 + g := by linarith
  let normC : ℝ := (Real.pi * n) ^ (-((n * p : ℝ) / 2)) * Real.Gamma ((n * p : ℝ) / 2)
  have hGamma : 0 < Real.Gamma ((n * p : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hnorm_ne : normC ≠ 0 := by dsimp only [normC]; positivity
  have hexp :
      ((n * p : ℝ) - γ₁.arcCount) / 2 - ((n * p : ℝ) - γ₂.arcCount) / 2 =
        ((γ₂.arcCount : ℝ) - γ₁.arcCount) / 2 := by ring
  rw [bayesFactor_def, marginalLikelihood_eq hn hp hg X γ₁ hD₁ hpos₁,
    marginalLikelihood_eq hn hp hg X γ₂ hD₂ hpos₂]
  calc (normC * (empiricalTotalVar X + g * empiricalTotalRSS X γ₁) ^ (-((n * p : ℝ) / 2)) *
        (1 + g) ^ (((n * p : ℝ) - γ₁.arcCount) / 2)) /
      (normC * (empiricalTotalVar X + g * empiricalTotalRSS X γ₂) ^ (-((n * p : ℝ) / 2)) *
        (1 + g) ^ (((n * p : ℝ) - γ₂.arcCount) / 2))
      = (normC / normC) *
          ((empiricalTotalVar X + g * empiricalTotalRSS X γ₁) ^ (-((n * p : ℝ) / 2)) /
            (empiricalTotalVar X + g * empiricalTotalRSS X γ₂) ^ (-((n * p : ℝ) / 2))) *
          ((1 + g) ^ (((n * p : ℝ) - γ₁.arcCount) / 2) /
            (1 + g) ^ (((n * p : ℝ) - γ₂.arcCount) / 2)) := by ring
    _ = _ := by
          rw [div_self hnorm_ne, one_mul, ← Real.div_rpow hpos₁.le hpos₂.le,
            ← Real.rpow_sub hg1, hexp]

end MarginalLikelihoodSection

end Papers.arxiv_2509_15197
