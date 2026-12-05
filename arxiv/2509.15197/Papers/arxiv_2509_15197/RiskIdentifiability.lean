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

public import Papers.arxiv_2509_15197.StructuralModel
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.GraphicalModel.BayesianNetwork
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Population Covariance, Cholesky-Regression Duality, and Total-Risk Identifiability

Population covariance factorization, Pourahmadi's Cholesky-regression identity, and Theorem 1
(`arXiv:2509.15197`, Section 2 and Section 3):

1. **Population covariance and least-squares prediction risk**: `LinearEqualVarSEM.covMatrix`,
   factorization `LinearEqualVarSEM.covMatrix_eq`, positive definiteness
   `LinearEqualVarSEM.posDef_covMatrix`, determinant `LinearEqualVarSEM.det_covMatrix`, subset and
   parent prediction MSEs and attained minima (`LinearEqualVarSEM.subsetRisk`,
   `LinearEqualVarSEM.nodeRisk`, `LinearEqualVarSEM.totalRisk`), Schur-complement formulas
   `LinearEqualVarSEM.subsetRisk_eq_schur` and `LinearEqualVarSEM.nodeRisk_eq_schur`, and
   monotone risk reduction `LinearEqualVarSEM.subsetRisk_anti`.
2. **Pourahmadi's Cholesky-regression identity**: `prefixFinset`, `exists_causalOrder`,
   `LinearEqualVarSEM.permutedCovCholesky`, `LinearEqualVarSEM.prod_cholesky_diag_sq`,
   `LinearEqualVarSEM.cholesky_diag_sq_eq_subsetRisk`, and
   `LinearEqualVarSEM.cholesky_diag_sq_le_nodeRisk`.
3. **Total-risk minimization (Theorem 1)**: `LinearEqualVarSEM.nodeRisk_eq_of_le`,
   `LinearEqualVarSEM.totalRisk_ge`, `LinearEqualVarSEM.totalRisk_eq_iff`, and
   `LinearEqualVarSEM.totalRisk_gt_of_not_le`.
4. **Minimum non-supergraph log-risk gap `δ*` and non-Gaussian witnesses**:
   `LinearEqualVarSEM.excessLogRisk`, `LinearEqualVarSEM.minExcessLogRisk`,
   `LinearEqualVarSEM.minExcessLogRisk_pos`, and the 3-node `TauCeti.Probability.rademacherMeasure`
   witnesses `chainSEMFinThree` (incomplete chain DAG) and `completeSEMFinThree` (complete DAG).

## Main declarations

- `Papers.arxiv_2509_15197.LinearEqualVarSEM.covMatrix`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.covMatrix_eq`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.posDef_covMatrix`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.det_covMatrix`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.subsetRisk`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.nodeRisk`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.totalRisk`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.nodeRisk_eq_schur`
- `Papers.arxiv_2509_15197.prefixFinset`, `Papers.arxiv_2509_15197.exists_causalOrder`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.permutedCovCholesky`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.cholesky_diag_sq_eq_subsetRisk`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.cholesky_diag_sq_le_nodeRisk`
- `Papers.arxiv_2509_15197.LinearEqualVarSEM.nodeRisk_eq_of_le`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.totalRisk_ge`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.totalRisk_eq_iff`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.totalRisk_gt_of_not_le`
- `Papers.arxiv_2509_15197.LinearEqualVarSEM.excessLogRisk`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.minExcessLogRisk`,
  `Papers.arxiv_2509_15197.LinearEqualVarSEM.minExcessLogRisk_pos`,
  `Papers.arxiv_2509_15197.chainSEMFinThree`,
  `Papers.arxiv_2509_15197.completeSEMFinThree`

## Source correspondence

- `BCDBiometrika.tex`:
  - Section 2, covariance factorization (`\label{eq:cov_X}`, lines 264–268):
    `LinearEqualVarSEM.covMatrix`, `LinearEqualVarSEM.covMatrix_eq`,
    `LinearEqualVarSEM.posDef_covMatrix`.
  - Section 2, permuted Cholesky determinant (`\label{eq:det_cov_PX}`, lines 272–276):
    `LinearEqualVarSEM.det_covMatrix`, `LinearEqualVarSEM.det_covMatrix_submatrix`,
    `LinearEqualVarSEM.prod_cholesky_diag_sq`.
  - Section 2, Cholesky-regression inequality (`\label{ineq:W_r}`, lines 278–283):
    `prefixFinset`, `LinearEqualVarSEM.cholesky_diag_sq_eq_subsetRisk`,
    `LinearEqualVarSEM.cholesky_diag_sq_le_nodeRisk`.
  - Section 2, population risk minimization (`\label{thm:key_result}`, lines 250–288):
    `LinearEqualVarSEM.nodeRisk_dag`, `LinearEqualVarSEM.totalRisk_dag`,
    `LinearEqualVarSEM.nodeRisk_eq_of_le`, `LinearEqualVarSEM.totalRisk_ge`,
    `LinearEqualVarSEM.totalRisk_eq_iff`, `LinearEqualVarSEM.totalRisk_gt_of_not_le`.
  - Section 3, minimum non-supergraph log-risk gap (lines 416–417):
    `LinearEqualVarSEM.excessLogRisk`, `LinearEqualVarSEM.minExcessLogRisk`,
    `LinearEqualVarSEM.minExcessLogRisk_pos`, `LinearEqualVarSEM.minExcessLogRisk_le_excessLogRisk`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_15197

open MeasureTheory ProbabilityTheory Relation
open scoped BigOperators Matrix ENNReal

/-! ### 1. Population Covariance and Subset / Parent Regressions -/

namespace LinearEqualVarSEM

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}

/-- Population second-moment (covariance) matrix `Σ` with `(j, k)` entry
`∫ ω, M.obs j ω * M.obs k ω ∂P`. -/
noncomputable def covMatrix (M : LinearEqualVarSEM Ω P p) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k ↦ ∫ ω, M.obs j ω * M.obs k ω ∂P

/-- Definitional unfolding of `LinearEqualVarSEM.covMatrix`. -/
lemma covMatrix_def (M : LinearEqualVarSEM Ω P p) :
    M.covMatrix = Matrix.of fun j k ↦ ∫ ω, M.obs j ω * M.obs k ω ∂P := rfl

/-- Entrywise evaluation of `M.covMatrix`. -/
@[simp, grind =] theorem covMatrix_apply (M : LinearEqualVarSEM Ω P p) (j k : Fin p) :
    M.covMatrix j k = ∫ ω, M.obs j ω * M.obs k ω ∂P := rfl

/-- Symmetry `M.covMatrix j k = M.covMatrix k j`. -/
theorem covMatrix_symm (M : LinearEqualVarSEM Ω P p) (j k : Fin p) :
    M.covMatrix j k = M.covMatrix k j := by simp_rw [covMatrix_apply, mul_comm (M.obs j _)]

/-- `M.covMatrix` is symmetric (`M.covMatrixᵀ = M.covMatrix`). -/
@[simp] theorem transpose_covMatrix (M : LinearEqualVarSEM Ω P p) : M.covMatrixᵀ = M.covMatrix :=
  Matrix.ext fun j k ↦ M.covMatrix_symm k j

/-- Principal submatrix of `M.covMatrix` indexed by `S : Finset (Fin p)`. -/
noncomputable def covSubmatrix (M : LinearEqualVarSEM Ω P p) (S : Finset (Fin p)) :
    Matrix ↥S ↥S ℝ := M.covMatrix.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `LinearEqualVarSEM.covSubmatrix`. -/
lemma covSubmatrix_def (M : LinearEqualVarSEM Ω P p) (S : Finset (Fin p)) :
    M.covSubmatrix S = M.covMatrix.submatrix Subtype.val Subtype.val := rfl

/-- Entrywise evaluation of `M.covSubmatrix S`. -/
@[simp, grind =] theorem covSubmatrix_apply (M : LinearEqualVarSEM Ω P p) (S : Finset (Fin p))
    (k l : ↥S) : M.covSubmatrix S k l = M.covMatrix k.1 l.1 := rfl

/-- `M.covSubmatrix S` is symmetric. -/
@[simp] theorem transpose_covSubmatrix (M : LinearEqualVarSEM Ω P p) (S : Finset (Fin p)) :
    (M.covSubmatrix S)ᵀ = M.covSubmatrix S := Matrix.ext fun k l ↦ M.covMatrix_symm l.1 k.1

/-- Expected squared linear prediction error when predicting `M.obs j` from `S` via `β`. -/
noncomputable def subsetPredMSE (M : LinearEqualVarSEM Ω P p) (S : Finset (Fin p)) (j : Fin p)
    (β : ↥S → ℝ) : ℝ := ∫ ω, (M.obs j ω - ∑ k : ↥S, M.obs k.1 ω * β k) ^ 2 ∂P

/-- Definitional unfolding of `LinearEqualVarSEM.subsetPredMSE`. -/
lemma subsetPredMSE_def (M : LinearEqualVarSEM Ω P p) (S : Finset (Fin p)) (j : Fin p)
    (β : ↥S → ℝ) :
    M.subsetPredMSE S j β = ∫ ω, (M.obs j ω - ∑ k : ↥S, M.obs k.1 ω * β k) ^ 2 ∂P := rfl

/-- Minimum expected squared linear prediction error when predicting `M.obs j` from `S`. -/
noncomputable def subsetRisk (M : LinearEqualVarSEM Ω P p) (S : Finset (Fin p)) (j : Fin p) : ℝ :=
  sInf (Set.range (M.subsetPredMSE S j))

/-- Definitional unfolding of `LinearEqualVarSEM.subsetRisk`. -/
lemma subsetRisk_def (M : LinearEqualVarSEM Ω P p) (S : Finset (Fin p)) (j : Fin p) :
    M.subsetRisk S j = sInf (Set.range (M.subsetPredMSE S j)) := rfl

/-- Optimal population least-squares regression coefficients for predicting `M.obs j` from `S`. -/
noncomputable def optSubsetCoef (M : LinearEqualVarSEM Ω P p) (S : Finset (Fin p))
    (j : Fin p) : ↥S → ℝ := (M.covSubmatrix S)⁻¹ *ᵥ fun k : ↥S ↦ M.covMatrix k.1 j

/-- Definitional unfolding of `LinearEqualVarSEM.optSubsetCoef`. -/
lemma optSubsetCoef_def (M : LinearEqualVarSEM Ω P p) (S : Finset (Fin p)) (j : Fin p) :
    M.optSubsetCoef S j = (M.covSubmatrix S)⁻¹ *ᵥ fun k : ↥S ↦ M.covMatrix k.1 j := rfl

/-- Nodewise expected squared linear prediction error for node `j` under candidate graph `γ`. -/
noncomputable def nodePredMSE (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p)) (j : Fin p)
    (β : ↥(parentFinset γ j) → ℝ) : ℝ :=
  ∫ ω, (M.obs j ω - ∑ k : ↥(parentFinset γ j), M.obs k.1 ω * β k) ^ 2 ∂P

/-- Definitional unfolding of `LinearEqualVarSEM.nodePredMSE`. -/
lemma nodePredMSE_def (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p)) (j : Fin p)
    (β : ↥(parentFinset γ j) → ℝ) :
    M.nodePredMSE γ j β =
      ∫ ω, (M.obs j ω - ∑ k : ↥(parentFinset γ j), M.obs k.1 ω * β k) ^ 2 ∂P := rfl

/-- `M.nodePredMSE γ j` equals `M.subsetPredMSE (parentFinset γ j) j`. -/
theorem nodePredMSE_eq_subsetPredMSE (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p))
    (j : Fin p) : M.nodePredMSE γ j = M.subsetPredMSE (parentFinset γ j) j := rfl

/-- Nodewise minimum linear prediction risk `r_j^γ` for node `j` under candidate graph `γ`. -/
noncomputable def nodeRisk (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p)) (j : Fin p) : ℝ :=
  sInf (Set.range (M.nodePredMSE γ j))

/-- Definitional unfolding of `LinearEqualVarSEM.nodeRisk`. -/
lemma nodeRisk_def (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p)) (j : Fin p) :
    M.nodeRisk γ j = sInf (Set.range (M.nodePredMSE γ j)) := rfl

/-- `M.nodeRisk γ j` equals `M.subsetRisk (parentFinset γ j) j`. -/
theorem nodeRisk_eq_subsetRisk (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p)) (j : Fin p) :
    M.nodeRisk γ j = M.subsetRisk (parentFinset γ j) j := rfl

/-- Total population linear prediction risk `r^γ = ∑ j, r_j^γ` under candidate graph `γ`. -/
noncomputable def totalRisk (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p)) : ℝ :=
  ∑ j : Fin p, M.nodeRisk γ j

/-- Definitional unfolding of `LinearEqualVarSEM.totalRisk`. -/
lemma totalRisk_def (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p)) :
    M.totalRisk γ = ∑ j : Fin p, M.nodeRisk γ j := rfl

/-- Optimal population least-squares regression coefficients for `parentFinset γ j`. -/
noncomputable def optParentCoef (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p))
    (j : Fin p) : ↥(parentFinset γ j) → ℝ := M.optSubsetCoef (parentFinset γ j) j

/-- Definitional unfolding of `LinearEqualVarSEM.optParentCoef`. -/
lemma optParentCoef_def (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p)) (j : Fin p) :
    M.optParentCoef γ j = M.optSubsetCoef (parentFinset γ j) j := rfl

private noncomputable def optCoefMatrix (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k ↦ if h : k ∈ parentFinset γ j then M.optParentCoef γ j ⟨k, h⟩ else 0

private lemma optCoefMatrix_apply_of_not_adj (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)}
    {j k : Fin p} (hna : ¬ γ.Adj k j) : M.optCoefMatrix γ j k = 0 :=
  dite_eq_right fun hk ↦ hna (mem_parentFinset_iff.mp hk)

private lemma memLp_sum_obs_mul {ι : Type*} [Fintype ι] (M : LinearEqualVarSEM Ω P p)
    (idx : ι → Fin p) (c : ι → ℝ) : MemLp (fun ω ↦ ∑ k : ι, M.obs (idx k) ω * c k) 2 P :=
  memLp_finsetSum Finset.univ fun k _ ↦ (M.memLp_obs (idx k)).mul_const (c k)

end Definitions

section CovarianceAndRegression

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}

private lemma integral_sq_eq_cov_self {X : Ω → ℝ} (hX : MemLp X 2 P)
    (hm : ∫ ω, X ω ∂P = 0) : ∫ ω, X ω ^ 2 ∂P = covariance X X P := by
  have h := covariance_eq_sub hX hX
  rw [hm, mul_zero, sub_zero] at h; simp_rw [sq]; exact h.symm

private lemma mean_sum_obs_mul {ι : Type*} [Fintype ι] (M : LinearEqualVarSEM Ω P p)
    (idx : ι → Fin p) (c : ι → ℝ) : ∫ ω, (∑ k : ι, M.obs (idx k) ω * c k) ∂P = 0 := by
  rw [integral_finsetSum Finset.univ fun k _ ↦ (M.integrable_obs (idx k)).mul_const _]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_mul_const, M.mean_obs (idx k), zero_mul]

/-- Because `M.obs` is centered, `M.covMatrix j k = covariance (M.obs j) (M.obs k) P`. -/
theorem covMatrix_apply_eq_covariance (M : LinearEqualVarSEM Ω P p) (j k : Fin p) :
    M.covMatrix j k = covariance (M.obs j) (M.obs k) P := by
  rw [covariance_eq_sub (M.memLp_obs j) (M.memLp_obs k), M.mean_obs j, M.mean_obs k,
    mul_zero, sub_zero]; rfl

private lemma integral_sq_sum_obs {ι : Type*} [Fintype ι] (M : LinearEqualVarSEM Ω P p)
    (idx : ι → Fin p) (c : ι → ℝ) :
    ∫ ω, (∑ k : ι, M.obs (idx k) ω * c k) ^ 2 ∂P =
      ∑ k : ι, ∑ l : ι, (c k * c l) * M.covMatrix (idx k) (idx l) := by
  rw [integral_sq_eq_cov_self (M.memLp_sum_obs_mul idx c) (M.mean_sum_obs_mul idx c),
    covariance_fun_sum_fun_sum (fun k ↦ (M.memLp_obs (idx k)).mul_const _)
      (fun l ↦ (M.memLp_obs (idx l)).mul_const _)]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [covariance_mul_const_left, covariance_mul_const_right, ← M.covMatrix_apply_eq_covariance]
  ring

/-- Population covariance factorization `Σ = σ ^ 2 • ((1 - B*)⁻¹ * ((1 - B*)⁻¹)ᵀ)`
(`arXiv:2509.15197`, Equation `\eqref{eq:cov_X}`). -/
theorem covMatrix_eq (M : LinearEqualVarSEM Ω P p) :
    M.covMatrix = M.σ ^ 2 • ((1 - M.weightMatrix)⁻¹ * ((1 - M.weightMatrix)⁻¹)ᵀ) := by
  ext j k
  rw [M.covMatrix_apply_eq_covariance j k,
    funext (M.obs_apply_eq_sum_inv_mul_err j), funext (M.obs_apply_eq_sum_inv_mul_err k),
    covariance_fun_sum_fun_sum (fun a ↦ (M.memLp_err a).const_mul _)
      (fun b ↦ (M.memLp_err b).const_mul _)]
  have hrow : ∀ a : Fin p,
      ∑ b : Fin p, covariance (fun ω ↦ (1 - M.weightMatrix)⁻¹ j a * M.err a ω)
        (fun ω ↦ (1 - M.weightMatrix)⁻¹ k b * M.err b ω) P =
        (1 - M.weightMatrix)⁻¹ j a * (1 - M.weightMatrix)⁻¹ k a * M.σ ^ 2 := fun a ↦ by
    rw [Finset.sum_eq_single a]
    · rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_self (M.measurable_err a).aemeasurable, M.var_err a]; ring
    · intro b _ hba
      rw [covariance_const_mul_left, covariance_const_mul_right,
        (M.indep_err.indepFun (Ne.symm hba)).covariance_eq_zero (M.memLp_err a) (M.memLp_err b),
        mul_zero, mul_zero]
    · simp
  simp_rw [hrow]; simp [Matrix.mul_apply, ← Finset.sum_mul, mul_comm (M.σ ^ 2)]

/-- The population covariance matrix `M.covMatrix` is strictly positive definite. -/
theorem posDef_covMatrix (M : LinearEqualVarSEM Ω P p) : M.covMatrix.PosDef := by
  rw [M.covMatrix_eq]
  have hunit : IsUnit (1 - M.weightMatrix)⁻¹ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (M.det_one_sub_weightMatrix_inv.symm ▸ isUnit_one)
  have hgram : ((1 - M.weightMatrix)⁻¹ * ((1 - M.weightMatrix)⁻¹)ᵀ).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self (1 - M.weightMatrix)⁻¹
        (Matrix.vecMul_injective_of_isUnit hunit)
  exact hgram.smul (pow_pos M.σ_pos 2)

/-- Determinant identity `M.covMatrix.det = M.σ ^ (2 * p)`. -/
theorem det_covMatrix (M : LinearEqualVarSEM Ω P p) : M.covMatrix.det = M.σ ^ (2 * p) := by
  rw [M.covMatrix_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose,
    M.det_one_sub_weightMatrix_inv, mul_one, mul_one, ← pow_mul]

/-- Permuting rows and columns by `e : Fin p ≃ Fin p` preserves positive definiteness. -/
theorem posDef_covMatrix_submatrix (M : LinearEqualVarSEM Ω P p) (e : Fin p ≃ Fin p) :
    (M.covMatrix.submatrix e e).PosDef := M.posDef_covMatrix.submatrix e.injective

/-- Permuting rows and columns by `e : Fin p ≃ Fin p` preserves `det = M.σ ^ (2 * p)`. -/
theorem det_covMatrix_submatrix (M : LinearEqualVarSEM Ω P p) (e : Fin p ≃ Fin p) :
    (M.covMatrix.submatrix e e).det = M.σ ^ (2 * p) := by
  rw [Matrix.det_submatrix_equiv_self e M.covMatrix, M.det_covMatrix]

/-- Every principal submatrix `M.covSubmatrix S` is strictly positive definite. -/
theorem posDef_covSubmatrix (M : LinearEqualVarSEM Ω P p) (S : Finset (Fin p)) :
    (M.covSubmatrix S).PosDef := M.posDef_covMatrix.submatrix Subtype.val_injective

/-- Quadratic expansion of `M.subsetPredMSE S j β` in terms of `M.covMatrix` and `M.covSubmatrix S`.
-/
theorem subsetPredMSE_eq_quad (M : LinearEqualVarSEM Ω P p) (S : Finset (Fin p)) (j : Fin p)
    (β : ↥S → ℝ) :
    M.subsetPredMSE S j β =
      M.covMatrix j j - 2 * (β ⬝ᵥ fun k : ↥S ↦ M.covMatrix k.1 j) +
        β ⬝ᵥ (M.covSubmatrix S *ᵥ β) := by
  let L : Ω → ℝ := fun ω ↦ ∑ k : ↥S, M.obs k.1 ω * β k
  have hL_lp : MemLp L 2 P := M.memLp_sum_obs_mul Subtype.val β
  have hL_mean : ∫ ω, L ω ∂P = 0 := M.mean_sum_obs_mul Subtype.val β
  have hdiff_eq : (fun ω ↦ (M.obs j ω - L ω) ^ 2) = fun ω ↦ ((M.obs j - L) ω) ^ 2 := rfl
  have hdiff_mean : ∫ ω, (M.obs j - L) ω ∂P = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (M.integrable_obs j) (hL_lp.integrable one_le_two),
      M.mean_obs j, hL_mean, sub_zero]
  rw [subsetPredMSE_def, hdiff_eq, integral_sq_eq_cov_self ((M.memLp_obs j).sub hL_lp) hdiff_mean]
  change covariance (fun ω ↦ M.obs j ω - L ω) (fun ω ↦ M.obs j ω - L ω) P = _
  rw [covariance_fun_sub_fun_sub (M.memLp_obs j) hL_lp (M.memLp_obs j) hL_lp,
    covariance_comm L (M.obs j), ← M.covMatrix_apply_eq_covariance j j]
  have hcross : covariance (M.obs j) L P = β ⬝ᵥ fun k : ↥S ↦ M.covMatrix k.1 j := by
    dsimp only [L]
    rw [covariance_fun_sum_right (fun (k : ↥S) ↦ (M.memLp_obs k.1).mul_const _) (M.memLp_obs j)]
    simp only [dotProduct]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covariance_mul_const_right, ← M.covMatrix_apply_eq_covariance, M.covMatrix_symm j k.1,
      mul_comm]
  have hquad : covariance L L P = β ⬝ᵥ (M.covSubmatrix S *ᵥ β) := by
    rw [← integral_sq_eq_cov_self hL_lp hL_mean, M.integral_sq_sum_obs Subtype.val β]
    simp only [dotProduct, Matrix.mulVec, covSubmatrix_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hcross, hquad]; ring

/-- Completion-of-squares decomposition of `M.subsetPredMSE S j β` around `M.optSubsetCoef S j`. -/
theorem subsetPredMSE_eq_completed_square (M : LinearEqualVarSEM Ω P p) (S : Finset (Fin p))
    (j : Fin p) (β : ↥S → ℝ) :
    M.subsetPredMSE S j β =
      (M.covMatrix j j -
        (fun k : ↥S ↦ M.covMatrix j k.1) ⬝ᵥ
          ((M.covSubmatrix S)⁻¹ *ᵥ fun k : ↥S ↦ M.covMatrix k.1 j)) +
        (β - M.optSubsetCoef S j) ⬝ᵥ (M.covSubmatrix S *ᵥ (β - M.optSubsetCoef S j)) := by
  let A := M.covSubmatrix S; let b : ↥S → ℝ := fun k ↦ M.covMatrix k.1 j
  let β₀ := M.optSubsetCoef S j
  have hA : A.PosDef := M.posDef_covSubmatrix S
  have hAb : A *ᵥ β₀ = b := by
    change A *ᵥ (A⁻¹ *ᵥ b) = b
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hb_symm : (fun k : ↥S ↦ M.covMatrix j k.1) = b := funext fun k ↦ M.covMatrix_symm j k.1
  rw [M.subsetPredMSE_eq_quad S j β, hb_symm]
  change M.covMatrix j j - 2 * (β ⬝ᵥ b) + β ⬝ᵥ (A *ᵥ β) =
    (M.covMatrix j j - b ⬝ᵥ β₀) + (β - β₀) ⬝ᵥ (A *ᵥ (β - β₀))
  have hsymm_dot : ∀ u v : ↥S → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := fun u v ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, M.transpose_covSubmatrix S,
      dotProduct_comm]
  rw [← hAb, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    hsymm_dot β₀ β, dotProduct_comm (A *ᵥ β₀) β₀]; ring

/-- The minimum of `M.subsetPredMSE S j` over `β : ↥S → ℝ` is attained at `M.optSubsetCoef S j`. -/
theorem subsetPredMSE_optSubsetCoef_le (M : LinearEqualVarSEM Ω P p) (S : Finset (Fin p))
    (j : Fin p) (β : ↥S → ℝ) :
    M.subsetPredMSE S j (M.optSubsetCoef S j) ≤ M.subsetPredMSE S j β := by
  rw [M.subsetPredMSE_eq_completed_square S j (M.optSubsetCoef S j),
    M.subsetPredMSE_eq_completed_square S j β, sub_self, Matrix.mulVec_zero, dotProduct_zero,
    add_zero]
  have hnn : 0 ≤ (β - M.optSubsetCoef S j) ⬝ᵥ (M.covSubmatrix S *ᵥ (β - M.optSubsetCoef S j)) := by
    simpa using (M.posDef_covSubmatrix S).posSemidef.dotProduct_mulVec_nonneg
      (β - M.optSubsetCoef S j)
  linarith

/-- Evaluation of `M.subsetPredMSE S j` at `M.optSubsetCoef S j` equals `M.subsetRisk S j`. -/
theorem subsetPredMSE_optSubsetCoef (M : LinearEqualVarSEM Ω P p) (S : Finset (Fin p))
    (j : Fin p) : M.subsetPredMSE S j (M.optSubsetCoef S j) = M.subsetRisk S j := by
  have hleast : IsLeast (Set.range (M.subsetPredMSE S j))
      (M.subsetPredMSE S j (M.optSubsetCoef S j)) :=
    ⟨⟨M.optSubsetCoef S j, rfl⟩, by rintro _ ⟨β, rfl⟩; exact M.subsetPredMSE_optSubsetCoef_le S j β⟩
  exact hleast.csInf_eq.symm

/-- `M.subsetRisk S j` is the least element of `Set.range (M.subsetPredMSE S j)`. -/
theorem isLeast_range_subsetPredMSE (M : LinearEqualVarSEM Ω P p) (S : Finset (Fin p))
    (j : Fin p) : IsLeast (Set.range (M.subsetPredMSE S j)) (M.subsetRisk S j) := by
  rw [← M.subsetPredMSE_optSubsetCoef S j]
  exact ⟨⟨M.optSubsetCoef S j, rfl⟩,
    by rintro _ ⟨β, rfl⟩; exact M.subsetPredMSE_optSubsetCoef_le S j β⟩

/-- Schur-complement formula for `M.subsetRisk S j`. -/
theorem subsetRisk_eq_schur (M : LinearEqualVarSEM Ω P p) (S : Finset (Fin p)) (j : Fin p) :
    M.subsetRisk S j =
      M.covMatrix j j -
        (fun k : ↥S ↦ M.covMatrix j k.1) ⬝ᵥ
          ((M.covSubmatrix S)⁻¹ *ᵥ fun k : ↥S ↦ M.covMatrix k.1 j) := by
  rw [← M.subsetPredMSE_optSubsetCoef S j,
    M.subsetPredMSE_eq_completed_square S j (M.optSubsetCoef S j), sub_self,
    Matrix.mulVec_zero, dotProduct_zero, add_zero]

/-- Evaluation of `M.nodePredMSE γ j` at `M.optParentCoef γ j` equals `M.nodeRisk γ j`. -/
theorem nodePredMSE_optParentCoef (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p))
    (j : Fin p) : M.nodePredMSE γ j (M.optParentCoef γ j) = M.nodeRisk γ j :=
  M.subsetPredMSE_optSubsetCoef (parentFinset γ j) j

/-- `M.nodeRisk γ j` is the least element of `Set.range (M.nodePredMSE γ j)`. -/
theorem isLeast_range_nodePredMSE (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p))
    (j : Fin p) : IsLeast (Set.range (M.nodePredMSE γ j)) (M.nodeRisk γ j) :=
  M.isLeast_range_subsetPredMSE (parentFinset γ j) j

/-- Schur-complement formula for `M.nodeRisk γ j`. -/
theorem nodeRisk_eq_schur (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p)) (j : Fin p) :
    M.nodeRisk γ j =
      M.covMatrix j j -
        (fun k : ↥(parentFinset γ j) ↦ M.covMatrix j k.1) ⬝ᵥ
          ((M.covSubmatrix (parentFinset γ j))⁻¹ *ᵥ
            fun k : ↥(parentFinset γ j) ↦ M.covMatrix k.1 j) :=
  M.subsetRisk_eq_schur (parentFinset γ j) j

/-- Enlarging the predictor subset `S₁ ⊆ S₂` can only decrease `M.subsetRisk`. -/
theorem subsetRisk_anti (M : LinearEqualVarSEM Ω P p) {S₁ S₂ : Finset (Fin p)} (hS : S₁ ⊆ S₂)
    (j : Fin p) : M.subsetRisk S₂ j ≤ M.subsetRisk S₁ j := by
  let β₁ := M.optSubsetCoef S₁ j
  let β₂ : ↥S₂ → ℝ := fun k ↦ if hk : k.1 ∈ S₁ then β₁ ⟨k.1, hk⟩ else 0
  have heq : M.subsetPredMSE S₂ j β₂ = M.subsetPredMSE S₁ j β₁ := by
    simp only [subsetPredMSE_def]; congr with ω
    rw [sum_subtype_dite_subset hS (fun x ↦ M.obs x ω) β₁]
  calc M.subsetRisk S₂ j
      ≤ M.subsetPredMSE S₂ j β₂ := (M.isLeast_range_subsetPredMSE S₂ j).2 ⟨β₂, rfl⟩
    _ = M.subsetPredMSE S₁ j β₁ := heq
    _ = M.subsetRisk S₁ j := M.subsetPredMSE_optSubsetCoef S₁ j

/-- Block-determinant Schur-complement identity: bordering `M.covSubmatrix S` by node `j`
multiplies its determinant by `M.subsetRisk S j`. -/
theorem det_submatrix_sum_unit_eq_det_mul_subsetRisk (M : LinearEqualVarSEM Ω P p)
    (S : Finset (Fin p)) (j : Fin p) :
    (M.covMatrix.submatrix (Sum.elim (Subtype.val : ↥S → Fin p) (fun _ : Unit ↦ j))
      (Sum.elim (Subtype.val : ↥S → Fin p) (fun _ : Unit ↦ j))).det =
      (M.covSubmatrix S).det * M.subsetRisk S j := by
  let A : Matrix ↥S ↥S ℝ := M.covSubmatrix S
  let B : Matrix ↥S Unit ℝ := Matrix.of fun k _ ↦ M.covMatrix k.1 j
  let C : Matrix Unit ↥S ℝ := Matrix.of fun _ k ↦ M.covMatrix j k.1
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ M.covMatrix j j
  have hA : A.PosDef := M.posDef_covSubmatrix S
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hA.det_pos.ne'.isUnit
  have hblocks : M.covMatrix.submatrix (Sum.elim (Subtype.val : ↥S → Fin p) (fun _ : Unit ↦ j))
      (Sum.elim (Subtype.val : ↥S → Fin p) (fun _ : Unit ↦ j)) = Matrix.fromBlocks A B C D := by
    ext (k | _) (l | _) <;> rfl
  rw [hblocks, Matrix.det_fromBlocks₁₁ A B C D]; congr 1
  rw [Matrix.det_unique, Matrix.invOf_eq_nonsing_inv, M.subsetRisk_eq_schur S j]
  simp only [D, C, B, A, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, dotProduct,
    Matrix.mulVec]
  congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _

/-- Whenever `j ∉ S`, `M.subsetRisk S j` is strictly positive. -/
theorem subsetRisk_pos (M : LinearEqualVarSEM Ω P p) {S : Finset (Fin p)} {j : Fin p}
    (hj : j ∉ S) : 0 < M.subsetRisk S j := by
  let e : ↥S ⊕ Unit → Fin p := Sum.elim Subtype.val (fun _ ↦ j)
  have he : Function.Injective e := by
    rintro (k | ⟨⟩) (l | ⟨⟩) hkl
    · exact congrArg Sum.inl (Subtype.ext hkl)
    · change (k : Fin p) = j at hkl; exact (hj (hkl ▸ k.2)).elim
    · change j = (l : Fin p) at hkl; exact (hj (hkl.symm ▸ l.2)).elim
    · rfl
  have hdet_pos := (M.posDef_covMatrix.submatrix he).det_pos
  rw [M.det_submatrix_sum_unit_eq_det_mul_subsetRisk S j] at hdet_pos
  exact pos_of_mul_pos_right hdet_pos (M.posDef_covSubmatrix S).det_pos.le

/-- For any acyclic candidate graph `γ`, every nodewise risk `M.nodeRisk γ j` is strictly positive.
-/
theorem nodeRisk_pos (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)} (hγ : γ.IsAcyclic)
    (j : Fin p) : 0 < M.nodeRisk γ j :=
  M.subsetRisk_pos fun hj ↦ hγ.isLoopless.not_adj_self j (mem_parentFinset_iff.mp hj)

end CovarianceAndRegression

end LinearEqualVarSEM

/-! ### 2. Pourahmadi Cholesky-Regression Identity and Risk Minimization (Theorem 1) -/

section PourahmadiAndTheorem1

/-- Strict prefix finset `{σ i | i < m}` of nodes preceding position `m` along causal ordering `σ`.
-/
def prefixFinset {p : ℕ} (σ : Fin p ≃ Fin p) (m : Fin p) : Finset (Fin p) :=
  Finset.univ.image fun i : {i : Fin p // i < m} ↦ σ i.1

/-- Definitional unfolding of `prefixFinset`. -/
lemma prefixFinset_def {p : ℕ} (σ : Fin p ≃ Fin p) (m : Fin p) :
    prefixFinset σ m = Finset.univ.image fun i : {i : Fin p // i < m} ↦ σ i.1 := rfl

/-- Membership characterization for `prefixFinset σ m`. -/
@[simp, grind =] theorem mem_prefixFinset_iff {p : ℕ} {σ : Fin p ≃ Fin p} {m u : Fin p} :
    u ∈ prefixFinset σ m ↔ σ.symm u < m := by
  simp only [prefixFinset_def, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
  refine ⟨?_, fun h ↦ ⟨σ.symm u, h, σ.apply_symm_apply u⟩⟩
  rintro ⟨i, hi, rfl⟩; simpa using hi

/-- Every finite acyclic digraph on `Fin p` admits a causal-order bijection `σ : Fin p ≃ Fin p`
along which every directed edge strictly increases `σ.symm`. -/
theorem exists_causalOrder {p : ℕ} {γ : Digraph (Fin p)} (hγ : γ.IsAcyclic) :
    ∃ σ : Fin p ≃ Fin p, ∀ ⦃u v : Fin p⦄, γ.Adj u v → σ.symm u < σ.symm v := by
  obtain ⟨τ, hτ⟩ := Digraph.IsAcyclic.exists_isTopologicalOrdering hγ
  let e : Fin p ≃ Fin (Fintype.card (Fin p)) := (finCongr (Fintype.card_fin p)).symm
  refine ⟨e.trans τ, fun u v huv ↦ ?_⟩
  have hlt := ((Digraph.IsAcyclic.isTopologicalOrdering_iff_adj_imp_lt hγ).mp hτ) huv
  exact Fin.lt_def.mpr (by simpa [e, Equiv.symm_trans_apply] using Fin.lt_def.mp hlt)

/-- Along a causal ordering `σ` of `γ`, `parentFinset γ (σ m) ⊆ prefixFinset σ m`. -/
theorem parentFinset_subset_prefixFinset {p : ℕ} {γ : Digraph (Fin p)} {σ : Fin p ≃ Fin p}
    (hσ : ∀ ⦃u v : Fin p⦄, γ.Adj u v → σ.symm u < σ.symm v) (m : Fin p) :
    parentFinset γ (σ m) ⊆ prefixFinset σ m := fun u hu ↦ by
  rw [mem_prefixFinset_iff]; simpa using hσ (mem_parentFinset_iff.mp hu)

namespace LinearEqualVarSEM

section CholeskyRegression

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}

/-- Lower-triangular Cholesky factor `W` of `M.covMatrix.submatrix σ σ` with positive diagonal. -/
noncomputable def permutedCovCholesky (M : LinearEqualVarSEM Ω P p) (σ : Fin p ≃ Fin p) :
    Matrix (Fin p) (Fin p) ℝ :=
  let hpos := M.posDef_covMatrix_submatrix σ
  (TauCeti.cholesky
    ⟨⟨M.covMatrix.submatrix σ σ, Matrix.isHermitian_iff_isSelfAdjoint.mp hpos.1⟩, hpos⟩).1

/-- Definitional unfolding of `LinearEqualVarSEM.permutedCovCholesky`. -/
lemma permutedCovCholesky_def (M : LinearEqualVarSEM Ω P p) (σ : Fin p ≃ Fin p) :
    M.permutedCovCholesky σ =
      let hpos := M.posDef_covMatrix_submatrix σ
      (TauCeti.cholesky
        ⟨⟨M.covMatrix.submatrix σ σ, Matrix.isHermitian_iff_isSelfAdjoint.mp hpos.1⟩, hpos⟩).1 :=
  rfl

/-- `M.permutedCovCholesky σ` is lower triangular. -/
theorem isLowerTriangular_permutedCovCholesky (M : LinearEqualVarSEM Ω P p) (σ : Fin p ≃ Fin p) :
    (M.permutedCovCholesky σ).IsLowerTriangular := (TauCeti.cholesky _).2.1

/-- Every diagonal entry of `M.permutedCovCholesky σ` is strictly positive. -/
theorem permutedCovCholesky_diag_pos (M : LinearEqualVarSEM Ω P p) (σ : Fin p ≃ Fin p)
    (m : Fin p) : 0 < M.permutedCovCholesky σ m m := (TauCeti.cholesky _).2.2 m

/-- Cholesky factorization identity `W * Wᵀ = M.covMatrix.submatrix σ σ`. -/
@[simp] theorem permutedCovCholesky_mul_transpose (M : LinearEqualVarSEM Ω P p)
    (σ : Fin p ≃ Fin p) :
    M.permutedCovCholesky σ * (M.permutedCovCholesky σ)ᵀ = M.covMatrix.submatrix σ σ :=
  TauCeti.cholesky_mul_transpose _

private lemma det_leading_permutedCov_eq_prod_sq (M : LinearEqualVarSEM Ω P p)
    (σ : Fin p ≃ Fin p) {q : ℕ} (hq : q ≤ p) :
    ((M.covMatrix.submatrix σ σ).submatrix (Fin.castLE hq) (Fin.castLE hq)).det =
      ∏ i : Fin q, (M.permutedCovCholesky σ (Fin.castLE hq i) (Fin.castLE hq i)) ^ 2 := by
  rw [← M.permutedCovCholesky_mul_transpose σ,
    (M.isLowerTriangular_permutedCovCholesky σ).submatrix_castLE_mul_transpose hq,
    Matrix.det_mul, Matrix.det_transpose, ← sq]
  have hlow :
      ((M.permutedCovCholesky σ).submatrix (Fin.castLE hq) (Fin.castLE hq)).IsLowerTriangular :=
    fun i j (hij : i < j) ↦
      M.isLowerTriangular_permutedCovCholesky σ (Fin.lt_def.mpr (Fin.lt_def.mp hij))
  rw [Matrix.det_of_isLowerTriangular _ hlow, Finset.prod_pow]; rfl

/-- Product of squared Cholesky diagonal entries equals `M.σ ^ (2 * p)`
(`arXiv:2509.15197`, Equation `\eqref{eq:det_cov_PX}`). -/
theorem prod_cholesky_diag_sq (M : LinearEqualVarSEM Ω P p) (σ : Fin p ≃ Fin p) :
    (∏ m : Fin p, (M.permutedCovCholesky σ m m) ^ 2) = M.σ ^ (2 * p) := by
  simpa [M.det_covMatrix_submatrix σ] using (M.det_leading_permutedCov_eq_prod_sq σ le_rfl).symm

/-- Pourahmadi's Cholesky-regression identity: `(W m m) ^ 2` equals the subset prediction risk of
`σ m` given its causal-order predecessors `prefixFinset σ m` (`arXiv:2509.15197`,
Equation `\eqref{ineq:W_r}`). -/
theorem cholesky_diag_sq_eq_subsetRisk (M : LinearEqualVarSEM Ω P p) (σ : Fin p ≃ Fin p)
    (m : Fin p) : (M.permutedCovCholesky σ m m) ^ 2 = M.subsetRisk (prefixFinset σ m) (σ m) := by
  have hm0 : (m : ℕ) ≤ p := m.isLt.le; have hm1 : (m : ℕ) + 1 ≤ p := m.isLt
  let e_lt : Fin (m : ℕ) ≃ ↥(prefixFinset σ m) :=
    { toFun := fun i ↦ ⟨σ (Fin.castLE hm0 i),
        mem_prefixFinset_iff.mpr (by rw [Equiv.symm_apply_apply]; exact Fin.lt_def.mpr i.isLt)⟩
      invFun := fun u ↦ ⟨(σ.symm u.1 : ℕ), mem_prefixFinset_iff.mp u.2⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun u ↦ by ext; simp }
  let e_step : Fin ((m : ℕ) + 1) ≃ Fin (m : ℕ) ⊕ Unit :=
    { toFun := fun i ↦ if h : (i : ℕ) < (m : ℕ) then Sum.inl ⟨i, h⟩ else Sum.inr ()
      invFun := Sum.elim Fin.castSucc fun _ ↦ Fin.last (m : ℕ)
      left_inv := fun i ↦ by
        by_cases h : (i : ℕ) < (m : ℕ)
        · simp [h]
        · have hi : (i : ℕ) = (m : ℕ) := by omega
          ext; simp [hi]
      right_inv := by
        rintro (i | ⟨⟩)
        · simp [i.isLt]
        · simp }
  let e_le : Fin ((m : ℕ) + 1) ≃ ↥(prefixFinset σ m) ⊕ Unit :=
    e_step.trans (Equiv.sumCongr e_lt (Equiv.refl Unit))
  have hdet_m : (M.covSubmatrix (prefixFinset σ m)).det =
      ∏ i : Fin (m : ℕ), (M.permutedCovCholesky σ (Fin.castLE hm0 i) (Fin.castLE hm0 i)) ^ 2 := by
    rw [← Matrix.det_submatrix_equiv_self e_lt (M.covSubmatrix (prefixFinset σ m)),
      ← M.det_leading_permutedCov_eq_prod_sq σ hm0]; rfl
  have hsub_m1 : (M.covMatrix.submatrix σ σ).submatrix (Fin.castLE hm1) (Fin.castLE hm1) =
      (M.covMatrix.submatrix
        (Sum.elim (Subtype.val : ↥(prefixFinset σ m) → Fin p) (fun _ : Unit ↦ σ m))
        (Sum.elim (Subtype.val : ↥(prefixFinset σ m) → Fin p) (fun _ : Unit ↦ σ m))).submatrix
        e_le e_le := by
    have hmap : ∀ i : Fin ((m : ℕ) + 1),
        Sum.elim (Subtype.val : ↥(prefixFinset σ m) → Fin p) (fun _ : Unit ↦ σ m) (e_le i) =
          σ (Fin.castLE hm1 i) := fun i ↦ by
      by_cases h : (i : ℕ) < (m : ℕ)
      · simp [e_le, e_step, e_lt, h]; rfl
      · have hi : Fin.castLE hm1 i = m := by ext; simp; omega
        simp [e_le, e_step, h, hi]
    ext i j; simp [Matrix.submatrix_apply, hmap]
  have hdet_m1 := M.det_leading_permutedCov_eq_prod_sq σ hm1
  rw [hsub_m1, Matrix.det_submatrix_equiv_self e_le,
    M.det_submatrix_sum_unit_eq_det_mul_subsetRisk (prefixFinset σ m) (σ m),
    Fin.prod_univ_castSucc] at hdet_m1
  have hcast : ∀ i : Fin (m : ℕ), Fin.castLE hm1 i.castSucc = Fin.castLE hm0 i := fun _ ↦ rfl
  have hlast : Fin.castLE hm1 (Fin.last (m : ℕ)) = m := by ext; simp
  simp_rw [hcast, hlast, ← hdet_m] at hdet_m1
  exact mul_left_cancel₀ (M.posDef_covSubmatrix (prefixFinset σ m)).det_pos.ne' hdet_m1.symm

/-- Along any causal ordering `σ` of `γ`, `(W m m) ^ 2 ≤ M.nodeRisk γ (σ m)`
(`arXiv:2509.15197`, Equation `\eqref{ineq:W_r}`). -/
theorem cholesky_diag_sq_le_nodeRisk (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)}
    {σ : Fin p ≃ Fin p} (hσ : ∀ ⦃u v : Fin p⦄, γ.Adj u v → σ.symm u < σ.symm v) (m : Fin p) :
    (M.permutedCovCholesky σ m m) ^ 2 ≤ M.nodeRisk γ (σ m) := by
  rw [M.cholesky_diag_sq_eq_subsetRisk σ m, M.nodeRisk_eq_subsetRisk γ (σ m)]
  exact M.subsetRisk_anti (parentFinset_subset_prefixFinset hσ m) (σ m)

end CholeskyRegression

section Theorem1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}

/-- For every acyclic supergraph `γ ≥ M.dag`, the nodewise risk at node `j` equals `M.σ ^ 2`. -/
theorem nodeRisk_eq_of_le (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)}
    (hγ : γ.IsAcyclic) (hle : M.dag ≤ γ) (j : Fin p) : M.nodeRisk γ j = M.σ ^ 2 := by
  let βstar : ↥(parentFinset γ j) → ℝ := fun k ↦ M.weightMatrix j k.1
  have hsum_eq : ∀ ω : Ω,
      ∑ k : ↥(parentFinset γ j), M.obs k.1 ω * βstar k =
        ∑ k : ↥(parentFinset M.dag j), M.obs k.1 ω * M.coef j k := fun ω ↦
    sum_subtype_dite_subset (parentFinset_mono hle j) (fun x ↦ M.obs x ω) (M.coef j)
  have hmse : ∀ β : ↥(parentFinset γ j) → ℝ,
      M.nodePredMSE γ j β =
        (∫ ω, (∑ k : ↥(parentFinset γ j), M.obs k.1 ω * (βstar - β) k) ^ 2 ∂P) + M.σ ^ 2 := by
    intro β
    let Z : Ω → ℝ := fun ω ↦ ∑ k : ↥(parentFinset γ j), M.obs k.1 ω * (βstar - β) k
    have hZ_lp : MemLp Z 2 P := M.memLp_sum_obs_mul Subtype.val (βstar - β)
    have hZ_mean : ∫ ω, Z ω ∂P = 0 := M.mean_sum_obs_mul Subtype.val (βstar - β)
    have hdiff : (fun ω ↦ (M.obs j ω - ∑ k : ↥(parentFinset γ j), M.obs k.1 ω * β k) ^ 2) =
        fun ω ↦ ((Z + M.err j) ω) ^ 2 := funext fun ω ↦ by
      congr 1; rw [M.obs_eq j ω, ← hsum_eq ω]
      simp only [Z, Pi.add_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
    have hsum_mean : ∫ ω, (Z + M.err j) ω ∂P = 0 := by
      simp only [Pi.add_apply]
      rw [integral_add (hZ_lp.integrable one_le_two) ((M.memLp_err j).integrable one_le_two),
        hZ_mean, M.mean_err j, add_zero]
    have hcov0 :=
      (M.indepFun_sum_obs_parent_err hγ hle j (βstar - β)).covariance_eq_zero hZ_lp (M.memLp_err j)
    rw [nodePredMSE_def, hdiff, integral_sq_eq_cov_self (hZ_lp.add (M.memLp_err j)) hsum_mean,
      covariance_add_left hZ_lp (M.memLp_err j) (hZ_lp.add (M.memLp_err j)),
      covariance_add_right hZ_lp hZ_lp (M.memLp_err j),
      covariance_add_right (M.memLp_err j) hZ_lp (M.memLp_err j),
      covariance_comm (M.err j) Z, hcov0, ← integral_sq_eq_cov_self hZ_lp hZ_mean,
      covariance_self (M.measurable_err j).aemeasurable, M.var_err j]
    ring
  have hleast : IsLeast (Set.range (M.nodePredMSE γ j)) (M.σ ^ 2) :=
    ⟨⟨βstar, by rw [hmse βstar]; simp⟩, by
      rintro _ ⟨β, rfl⟩; rw [hmse β]
      exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)⟩
  exact hleast.csInf_eq

/-- Under the true DAG `M.dag`, every nodewise risk equals `M.σ ^ 2`. -/
@[simp] theorem nodeRisk_dag (M : LinearEqualVarSEM Ω P p) (j : Fin p) :
    M.nodeRisk M.dag j = M.σ ^ 2 := M.nodeRisk_eq_of_le M.isAcyclic_dag le_rfl j

/-- Under the true DAG `M.dag`, the total prediction risk equals `p * M.σ ^ 2`. -/
@[simp] theorem totalRisk_dag (M : LinearEqualVarSEM Ω P p) :
    M.totalRisk M.dag = (p : ℝ) * M.σ ^ 2 := by simp [totalRisk_def]

/-- For every acyclic supergraph `γ ≥ M.dag`, the total prediction risk equals `(p : ℝ) * M.σ ^ 2`.
-/
theorem totalRisk_eq_of_le (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)}
    (hγ : γ.IsAcyclic) (hle : M.dag ≤ γ) : M.totalRisk γ = (p : ℝ) * M.σ ^ 2 := by
  simp [totalRisk_def, M.nodeRisk_eq_of_le hγ hle]

private lemma geom_mean_cholesky_diag_sq (M : LinearEqualVarSEM Ω P p) (σ : Fin p ≃ Fin p)
    (hp : 0 < p) :
    ∏ m ∈ (Finset.univ : Finset (Fin p)),
      ((M.permutedCovCholesky σ m m) ^ 2) ^ ((p : ℝ)⁻¹) = M.σ ^ 2 := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let f : Fin p → ℝ := fun m ↦ (M.permutedCovCholesky σ m m) ^ 2
  have hf : ∀ m ∈ (Finset.univ : Finset (Fin p)), 0 ≤ f m := fun _ _ ↦ sq_nonneg _
  change ∏ m ∈ Finset.univ, f m ^ ((p : ℝ)⁻¹) = M.σ ^ 2
  rw [Real.finsetProd_rpow Finset.univ f hf ((p : ℝ)⁻¹)]; dsimp only [f]
  rw [M.prod_cholesky_diag_sq σ, pow_mul, ← Real.rpow_natCast (M.σ ^ 2) p,
    ← Real.rpow_mul (sq_nonneg M.σ), mul_inv_cancel₀ hpR.ne', Real.rpow_one]

private lemma mul_sigma_sq_le_sum_cholesky_diag_sq (M : LinearEqualVarSEM Ω P p)
    (σ : Fin p ≃ Fin p) (hp : 0 < p) :
    (p : ℝ) * M.σ ^ 2 ≤ ∑ m : Fin p, (M.permutedCovCholesky σ m m) ^ 2 := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin p ↦ (p : ℝ)⁻¹)
    (fun m ↦ (M.permutedCovCholesky σ m m) ^ 2) (fun _ _ ↦ inv_nonneg.mpr hpR.le)
    (by simp [hpR.ne']) (fun _ _ ↦ sq_nonneg _)
  rw [M.geom_mean_cholesky_diag_sq σ hp, ← Finset.mul_sum] at hamgm
  exact (le_inv_mul_iff₀ hpR).mp hamgm

private lemma eq_smul_one_of_posDef_of_diag_eq_of_det_eq {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q.PosDef) {c : ℝ} (hc : 0 < c) (hdiag : ∀ j : Fin p, Q j j = c ^ 2)
    (hdet : Q.det = c ^ (2 * p)) : Q = c ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  let A : TauCeti.PosDefMatrix p := ⟨⟨Q, Matrix.isHermitian_iff_isSelfAdjoint.mp hQ.1⟩, hQ⟩
  let C : Matrix (Fin p) (Fin p) ℝ := (TauCeti.cholesky A).1
  have hC_low : C.IsLowerTriangular := (TauCeti.cholesky A).2.1
  have hC_pos : ∀ j, 0 < C j j := (TauCeti.cholesky A).2.2
  have hCCt : C * Cᵀ = Q := TauCeti.cholesky_mul_transpose A
  have hC_prod : (∏ j : Fin p, C j j ^ 2) = ∏ _j : Fin p, c ^ 2 := by
    have hdetQ : (C * Cᵀ).det = c ^ (2 * p) := by rw [hCCt, hdet]
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_of_isLowerTriangular C hC_low,
      ← sq, ← Finset.prod_pow] at hdetQ
    simpa [pow_mul] using hdetQ
  have hrow_sum : ∀ j : Fin p, C j j ^ 2 + ∑ k ∈ Finset.univ.erase j, C j k ^ 2 = c ^ 2 := by
    intro j; have hjj : (C * Cᵀ) j j = c ^ 2 := by rw [hCCt, hdiag j]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq] at hjj
    rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hjj
  have hC_le : ∀ j : Fin p, C j j ^ 2 ≤ c ^ 2 := fun j ↦
    by linarith [hrow_sum j, Finset.sum_nonneg fun k (_ : k ∈ Finset.univ.erase j) ↦
      sq_nonneg (C j k)]
  have hC_diag_sq : ∀ j : Fin p, C j j ^ 2 = c ^ 2 := fun j ↦ by
    by_contra hne; have hlt : C j j ^ 2 < c ^ 2 := lt_of_le_of_ne (hC_le j) hne
    have hrest_pos : 0 < ∏ k ∈ Finset.univ.erase j, C k k ^ 2 :=
      Finset.prod_pos fun k _ ↦ pow_pos (hC_pos k) 2
    have hrest_le : ∏ k ∈ Finset.univ.erase j, C k k ^ 2 ≤ ∏ _k ∈ Finset.univ.erase j, c ^ 2 :=
      Finset.prod_le_prod₀ (fun k _ ↦ sq_nonneg _) (fun k _ ↦ hC_le k)
    have hprod_lt := (mul_lt_mul_of_pos_right hlt hrest_pos).trans_le
      (mul_le_mul_of_nonneg_left hrest_le (sq_nonneg c))
    rw [Finset.mul_prod_erase Finset.univ (fun k ↦ C k k ^ 2) (Finset.mem_univ j),
      Finset.mul_prod_erase Finset.univ (fun _ ↦ c ^ 2) (Finset.mem_univ j)] at hprod_lt
    exact hprod_lt.ne hC_prod
  have hC_eq : C = c • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    ext j k; by_cases hjk : j = k
    · subst hjk; have hval : C j j = c := by nlinarith [hC_diag_sq j, hC_pos j, hc]
      simp [hval]
    · have hsum0 : ∑ l ∈ Finset.univ.erase j, C j l ^ 2 = 0 := by
        linarith [hrow_sum j, hC_diag_sq j]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg (C j l)).mp hsum0
      have h0 := sq_eq_zero_iff.mp (hall k (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩))
      simp [hjk, h0]
  rw [← hCCt, hC_eq, Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul_comm,
    mul_one, ← sq]

/-- Every acyclic candidate graph `γ` has total prediction risk at least `M.totalRisk M.dag`
(`arXiv:2509.15197`, Theorem 1 `\label{thm:key_result}`, inequality part). -/
theorem totalRisk_ge (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)} (hγ : γ.IsAcyclic) :
    M.totalRisk M.dag ≤ M.totalRisk γ := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [totalRisk_def]
  obtain ⟨σ, hσ⟩ := exists_causalOrder hγ
  rw [M.totalRisk_dag, totalRisk_def, ← Equiv.sum_comp σ (fun j ↦ M.nodeRisk γ j)]
  exact (M.mul_sigma_sq_le_sum_cholesky_diag_sq σ hp).trans
    (Finset.sum_le_sum fun m _ ↦ M.cholesky_diag_sq_le_nodeRisk hσ m)

/-- An acyclic candidate graph `γ` achieves the minimum total prediction risk `M.totalRisk M.dag`
if and only if `γ` is a spanning supergraph of `M.dag` (`M.dag ≤ γ`)
(`arXiv:2509.15197`, Theorem 1 `\label{thm:key_result}`, equality characterization). -/
theorem totalRisk_eq_iff (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)}
    (hγ : γ.IsAcyclic) : M.totalRisk γ = M.totalRisk M.dag ↔ M.dag ≤ γ := by
  refine ⟨fun heq ↦ ?_, fun hle ↦ by rw [M.totalRisk_eq_of_le hγ hle, M.totalRisk_dag]⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact fun u _ _ ↦ u.elim0
  obtain ⟨σ, hσ⟩ := exists_causalOrder hγ
  have hsum_W_le : ∑ m : Fin p, (M.permutedCovCholesky σ m m) ^ 2 ≤ M.totalRisk γ := by
    rw [totalRisk_def, ← Equiv.sum_comp σ (fun j ↦ M.nodeRisk γ j)]
    exact Finset.sum_le_sum fun m _ ↦ M.cholesky_diag_sq_le_nodeRisk hσ m
  have hsum_W_ge := M.mul_sigma_sq_le_sum_cholesky_diag_sq σ hp
  rw [M.totalRisk_dag] at heq
  have hnode_eq : ∀ j : Fin p, M.nodeRisk γ j = M.σ ^ 2 := by
    have hsum_W_eq : ∑ m : Fin p, (M.permutedCovCholesky σ m m) ^ 2 = (p : ℝ) * M.σ ^ 2 :=
      le_antisymm (hsum_W_le.trans heq.le) hsum_W_ge
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    let w : Fin p → ℝ := fun _ ↦ (p : ℝ)⁻¹
    let z : Fin p → ℝ := fun m ↦ (M.permutedCovCholesky σ m m) ^ 2
    have hamgm_eq :
        ∏ m ∈ (Finset.univ : Finset (Fin p)), z m ^ w m =
          ∑ m ∈ (Finset.univ : Finset (Fin p)), w m * z m := by
      simp only [w, z]
      rw [M.geom_mean_cholesky_diag_sq σ hp, ← Finset.mul_sum, hsum_W_eq,
        inv_mul_cancel_left₀ hpR.ne']
    have hW_const := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' Finset.univ w z
      (fun _ _ ↦ inv_pos.mpr hpR) (by simp [w, hpR.ne']) (fun _ _ ↦ sq_nonneg _)).mp hamgm_eq
    have hW_eq_sigma : ∀ m : Fin p, (M.permutedCovCholesky σ m m) ^ 2 = M.σ ^ 2 := fun m ↦ by
      simpa [z, w, ← Finset.mul_sum, hsum_W_eq, inv_mul_cancel_left₀ hpR.ne'] using
        hW_const m (Finset.mem_univ m)
    have hdiff_zero :
        ∑ m : Fin p, (M.nodeRisk γ (σ m) - (M.permutedCovCholesky σ m m) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun j ↦ M.nodeRisk γ j), ← totalRisk_def,
        heq, hsum_W_eq, sub_self]
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      sub_nonneg.mpr (M.cholesky_diag_sq_le_nodeRisk hσ m)).mp hdiff_zero
    intro j; have hmj := hall_zero (σ.symm j) (Finset.mem_univ _)
    simp only [σ.apply_symm_apply, sub_eq_zero] at hmj
    rw [hmj, hW_eq_sigma]
  have hB_supp : ∀ j k, ¬ γ.Adj k j → M.optCoefMatrix γ j k = 0 :=
    fun _ _ ↦ M.optCoefMatrix_apply_of_not_adj
  have h1B_unit : IsUnit (1 - M.optCoefMatrix γ) := isUnit_one_sub_of_isAcyclic hγ hB_supp
  let Q : Matrix (Fin p) (Fin p) ℝ :=
    (1 - M.optCoefMatrix γ) * M.covMatrix * (1 - M.optCoefMatrix γ)ᵀ
  have hQ_pos : Q.PosDef := by
    simpa [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      M.posDef_covMatrix.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit h1B_unit)
  have hQ_det : Q.det = M.σ ^ (2 * p) := by
    dsimp only [Q]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_one_sub_of_isAcyclic hγ hB_supp,
      M.det_covMatrix, one_mul, mul_one]
  have hQ_diag : ∀ j : Fin p, Q j j = M.σ ^ 2 := by
    intro j; rw [← hnode_eq j, ← M.nodePredMSE_optParentCoef γ j, nodePredMSE_def]
    have hres : ∀ ω : Ω,
        M.obs j ω - ∑ k : ↥(parentFinset γ j), M.obs k.1 ω * M.optParentCoef γ j k =
          ∑ k : Fin p, M.obs k ω * (1 - M.optCoefMatrix γ) j k := fun ω ↦ by
      have hB_sum : ∑ k : Fin p, M.optCoefMatrix γ j k * M.obs k ω =
          ∑ k : ↥(parentFinset γ j), M.obs k.1 ω * M.optParentCoef γ j k :=
        sum_univ_dite_mul (parentFinset γ j) (M.optParentCoef γ j) (fun k ↦ M.obs k ω)
      have hvec : ((1 - M.optCoefMatrix γ) *ᵥ (fun k ↦ M.obs k ω)) j =
          M.obs j ω - ∑ k : ↥(parentFinset γ j), M.obs k.1 ω * M.optParentCoef γ j k := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
        simpa [Matrix.mulVec, dotProduct] using congrArg (M.obs j ω - ·) hB_sum
      rw [← hvec, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    simp_rw [hres]
    have hsq := M.integral_sq_sum_obs id (fun k ↦ (1 - M.optCoefMatrix γ) j k)
    simp only [id_eq] at hsq
    rw [hsq]; simp only [Q, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by rw [M.covMatrix_symm l k]; ring
  have hQ_eq := eq_smul_one_of_posDef_of_diag_eq_of_det_eq hQ_pos M.σ_pos hQ_diag hQ_det
  let Ainv := (1 - M.weightMatrix)⁻¹
  let U : Matrix (Fin p) (Fin p) ℝ := (1 - M.optCoefMatrix γ) * Ainv
  have hUUt : U * Uᵀ = 1 := by
    have hsmul : M.σ ^ 2 • (U * Uᵀ) = M.σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      calc M.σ ^ 2 • (U * Uᵀ)
          = (1 - M.optCoefMatrix γ) * (M.σ ^ 2 • (Ainv * Ainvᵀ)) * (1 - M.optCoefMatrix γ)ᵀ := by
            simp only [U, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = Q := by rw [← M.covMatrix_eq]
        _ = M.σ ^ 2 • 1 := hQ_eq
    exact smul_right_inj (pow_pos M.σ_pos 2).ne' |>.mp hsmul
  have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUUt
  have hgram : (1 - M.optCoefMatrix γ)ᵀ * (1 - M.optCoefMatrix γ) =
      (1 - M.weightMatrix)ᵀ * (1 - M.weightMatrix) := by
    have hA_mul : (1 - M.weightMatrix) * Ainv = 1 :=
      Matrix.mul_nonsing_inv _ M.isUnit_det_one_sub_weightMatrix
    have hA_mul' : Ainv * (1 - M.weightMatrix) = 1 := mul_eq_one_comm.mp hA_mul
    have hAt_mul : (1 - M.weightMatrix)ᵀ * Ainvᵀ = 1 := by
      have ht := congrArg Matrix.transpose hA_mul'
      rwa [Matrix.transpose_mul, Matrix.transpose_one] at ht
    calc (1 - M.optCoefMatrix γ)ᵀ * (1 - M.optCoefMatrix γ)
        = ((1 - M.weightMatrix)ᵀ * Ainvᵀ) * ((1 - M.optCoefMatrix γ)ᵀ * (1 - M.optCoefMatrix γ) *
            (Ainv * (1 - M.weightMatrix))) := by
          rw [hAt_mul, hA_mul', Matrix.one_mul, Matrix.mul_one]
      _ = (1 - M.weightMatrix)ᵀ * (Uᵀ * U) * (1 - M.weightMatrix) := by
          simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (1 - M.weightMatrix)ᵀ * (1 - M.weightMatrix) := by rw [hUtU, Matrix.mul_one]
  have hB_eq : M.optCoefMatrix γ = M.weightMatrix :=
    eq_of_isAcyclic_of_transpose_one_sub_mul_self_eq hγ M.isAcyclic_dag hB_supp
      (fun _ _ ↦ M.weightMatrix_apply_of_not_adj) hgram
  intro k j hadj
  have hne : M.optCoefMatrix γ j k ≠ 0 := hB_eq ▸ M.weightMatrix_ne_zero_iff.mpr hadj
  by_contra hna; exact hne (hB_supp j k hna)

/-- Strict excess risk for every acyclic non-supergraph: if `¬ M.dag ≤ γ`, then
`M.totalRisk M.dag < M.totalRisk γ`. -/
theorem totalRisk_gt_of_not_le (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)}
    (hγ : γ.IsAcyclic) (hnot : ¬ M.dag ≤ γ) : M.totalRisk M.dag < M.totalRisk γ :=
  lt_of_le_of_ne (M.totalRisk_ge hγ) fun heq ↦ hnot ((M.totalRisk_eq_iff hγ).mp heq.symm)

/-- When `0 < p`, every acyclic candidate graph `γ` has strictly positive total risk. -/
theorem totalRisk_pos (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)} (hγ : γ.IsAcyclic)
    (hp : 0 < p) : 0 < M.totalRisk γ :=
  (M.totalRisk_dag.symm ▸ mul_pos (Nat.cast_pos.mpr hp) (pow_pos M.σ_pos 2)).trans_le
    (M.totalRisk_ge hγ)

end Theorem1

/-! ### 3. Minimum Non-Supergraph Log-Risk Gap `δ*` -/

section ExcessLogRisk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}

/-- Excess log-risk `Real.log (M.totalRisk γ) - Real.log ((p : ℝ) * M.σ ^ 2)` of candidate graph
`γ` relative to `p * σ ^ 2`. -/
noncomputable def excessLogRisk (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p)) : ℝ :=
  Real.log (M.totalRisk γ) - Real.log ((p : ℝ) * M.σ ^ 2)

/-- Definitional unfolding of `LinearEqualVarSEM.excessLogRisk`. -/
lemma excessLogRisk_def (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p)) :
    M.excessLogRisk γ = Real.log (M.totalRisk γ) - Real.log ((p : ℝ) * M.σ ^ 2) := by rfl

/-- Minimum excess log-risk `δ*` over all acyclic non-supergraphs of `M.dag` (and `0` when
`M.dag = ⊥`) (`arXiv:2509.15197`, Theorem 2). -/
noncomputable def minExcessLogRisk (M : LinearEqualVarSEM Ω P p) : ℝ :=
  if h : (nonSupergraphFinset M.dag).Nonempty then
    (nonSupergraphFinset M.dag).inf' h fun γ ↦ M.excessLogRisk γ
  else 0

/-- Definitional unfolding of `LinearEqualVarSEM.minExcessLogRisk`. -/
lemma minExcessLogRisk_def (M : LinearEqualVarSEM Ω P p) :
    M.minExcessLogRisk =
      if h : (nonSupergraphFinset M.dag).Nonempty then
        (nonSupergraphFinset M.dag).inf' h fun γ ↦ M.excessLogRisk γ
      else 0 := by rfl

/-- `M.minExcessLogRisk` lower-bounds `M.excessLogRisk γ` on every acyclic non-supergraph `γ` of
`M.dag`. -/
theorem minExcessLogRisk_le_excessLogRisk (M : LinearEqualVarSEM Ω P p)
    {γ : AcyclicDigraph (Fin p)} (hnot : ¬ M.dag ≤ (γ : Digraph (Fin p))) :
    M.minExcessLogRisk ≤ M.excessLogRisk γ := by
  have hmem : γ ∈ nonSupergraphFinset M.dag := mem_nonSupergraphFinset_iff.mpr hnot
  rw [minExcessLogRisk_def, dite_eq_left ⟨γ, hmem⟩]
  exact Finset.inf'_le _ hmem

/-- Under a probability measure `P`, every acyclic non-supergraph `γ` of `M.dag` has strictly
positive excess log-risk. -/
theorem excessLogRisk_pos_of_not_le [IsProbabilityMeasure P] (M : LinearEqualVarSEM Ω P p)
    {γ : Digraph (Fin p)} (hγ : γ.IsAcyclic) (hnot : ¬ M.dag ≤ γ) : 0 < M.excessLogRisk γ := by
  have hne : M.dag ≠ ⊥ := fun hbot ↦ hnot (hbot ▸ bot_le)
  have hp : 0 < p :=
    lt_of_lt_of_le Nat.zero_lt_two (two_le_of_isAcyclic_of_ne_bot M.isAcyclic_dag hne)
  have hbase_pos : 0 < (p : ℝ) * M.σ ^ 2 := mul_pos (Nat.cast_pos.mpr hp) (pow_pos M.σ_pos 2)
  have hlt : (p : ℝ) * M.σ ^ 2 < M.totalRisk γ :=
    M.totalRisk_dag ▸ M.totalRisk_gt_of_not_le hγ hnot
  rw [excessLogRisk_def, sub_pos]; exact Real.log_lt_log hbase_pos hlt

/-- Whenever `M.dag ≠ ⊥`, the minimum non-supergraph log-risk gap `M.minExcessLogRisk` is strictly
positive (`arXiv:2509.15197`, Theorem 2). -/
theorem minExcessLogRisk_pos [IsProbabilityMeasure P] (M : LinearEqualVarSEM Ω P p)
    (hne : M.dag ≠ ⊥) : 0 < M.minExcessLogRisk := by
  have hnonempty : (nonSupergraphFinset M.dag).Nonempty :=
    nonSupergraphFinset_nonempty_iff.mpr hne
  rw [minExcessLogRisk_def, dite_eq_left hnonempty, Finset.lt_inf'_iff]
  exact fun γ hγ ↦ M.excessLogRisk_pos_of_not_le γ.isAcyclic (mem_nonSupergraphFinset_iff.mp hγ)

end ExcessLogRisk

end LinearEqualVarSEM

end PourahmadiAndTheorem1

/-! ### 4. Concrete Non-Gaussian Intended-Domain Witnesses (`Fin 3` Rademacher SEMs) -/

section WitnessFinThree

/-- The identity map belongs to `L²(TauCeti.Probability.rademacherMeasure)`. -/
theorem memLp_id_rademacherMeasure : MemLp id 2 TauCeti.Probability.rademacherMeasure :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
    (TauCeti.Probability.integrable_pow_rademacherMeasure 2)

/-- Directed 3-node chain `0 → 1 → 2` on `Fin 3`. -/
def chainDAGFinThree : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

/-- Definitional unfolding of `chainDAGFinThree`. -/
lemma chainDAGFinThree_def :
    chainDAGFinThree = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩ := by rfl

/-- Adjacency characterization for `chainDAGFinThree`. -/
@[simp, grind =] theorem chainDAGFinThree_adj (u v : Fin 3) :
    chainDAGFinThree.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by rfl

/-- `chainDAGFinThree` is acyclic. -/
theorem isAcyclic_chainDAGFinThree : chainDAGFinThree.IsAcyclic := by
  refine Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, ?_⟩
  rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- `chainDAGFinThree` is nonempty (`≠ ⊥`). -/
theorem chainDAGFinThree_ne_bot : chainDAGFinThree ≠ ⊥ := by
  intro hbot; have hadj : chainDAGFinThree.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  rw [hbot] at hadj; exact hadj

/-- `chainDAGFinThree` is not a complete DAG (neither `0 → 2` nor `2 → 0` is present). -/
theorem not_isCompleteDAG_chainDAGFinThree : ¬ IsCompleteDAG chainDAGFinThree := by
  intro hcomp; have hor := hcomp.adj_or_adj (by decide : (0 : Fin 3) ≠ 2)
  rw [chainDAGFinThree_adj, chainDAGFinThree_adj] at hor
  exact hor.elim (by decide) (by decide)

/-- Nonzero edge weights (`2` into node `1`, `-1` into node `2`) on `chainDAGFinThree`. -/
def chainCoefFinThree (j : Fin 3) (_ : ↥(parentFinset chainDAGFinThree j)) : ℝ :=
  if j = 1 then 2 else -1

/-- Definitional unfolding of `chainCoefFinThree`. -/
lemma chainCoefFinThree_def (j : Fin 3) (k : ↥(parentFinset chainDAGFinThree j)) :
    chainCoefFinThree j k = if j = 1 then 2 else -1 := by rfl

/-- Every parent edge weight in `chainCoefFinThree` is nonzero. -/
theorem chainCoefFinThree_ne_zero (j : Fin 3) (k : ↥(parentFinset chainDAGFinThree j)) :
    chainCoefFinThree j k ≠ 0 := by rw [chainCoefFinThree_def]; split_ifs <;> norm_num

/-- Concrete 3-node non-Gaussian linear equal-variance SEM on
`(Fin 3 → ℝ, ⨂ TauCeti.Probability.rademacherMeasure)` with true graph `0 → 1 → 2` and common unit
error variance. -/
noncomputable def chainSEMFinThree :
    LinearEqualVarSEM (Fin 3 → ℝ)
      (Measure.pi fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure) 3 :=
  LinearEqualVarSEM.ofProductMeasure
    chainDAGFinThree isAcyclic_chainDAGFinThree 1 one_pos
    chainCoefFinThree chainCoefFinThree_ne_zero
    (fun _ ↦ TauCeti.Probability.rademacherMeasure) (fun _ ↦ memLp_id_rademacherMeasure)
    (fun _ ↦ TauCeti.Probability.integral_id_rademacherMeasure)
    (fun _ ↦ TauCeti.Probability.variance_id_rademacherMeasure.trans (one_pow 2).symm)

/-- Definitional unfolding of `chainSEMFinThree`. -/
lemma chainSEMFinThree_def :
    chainSEMFinThree =
      LinearEqualVarSEM.ofProductMeasure
        chainDAGFinThree isAcyclic_chainDAGFinThree 1 one_pos
        chainCoefFinThree chainCoefFinThree_ne_zero
        (fun _ ↦ TauCeti.Probability.rademacherMeasure) (fun _ ↦ memLp_id_rademacherMeasure)
        (fun _ ↦ TauCeti.Probability.integral_id_rademacherMeasure)
        (fun _ ↦ TauCeti.Probability.variance_id_rademacherMeasure.trans (one_pow 2).symm) := by rfl

@[simp] theorem chainSEMFinThree_dag : chainSEMFinThree.dag = chainDAGFinThree := by rfl
@[simp] theorem chainSEMFinThree_σ : chainSEMFinThree.σ = 1 := by rfl

/-- `chainSEMFinThree` has a nonempty true DAG (`dag ≠ ⊥`). -/
theorem chainSEMFinThree_dag_ne_bot : chainSEMFinThree.dag ≠ ⊥ := chainDAGFinThree_ne_bot

/-- `chainSEMFinThree` has an incomplete true DAG (`¬ IsCompleteDAG dag`). -/
theorem not_isCompleteDAG_chainSEMFinThree_dag : ¬ IsCompleteDAG chainSEMFinThree.dag :=
  not_isCompleteDAG_chainDAGFinThree

/-- `chainSEMFinThree` has strictly positive minimum non-supergraph log-risk gap `δ* > 0`. -/
theorem chainSEMFinThree_minExcessLogRisk_pos : 0 < chainSEMFinThree.minExcessLogRisk :=
  chainSEMFinThree.minExcessLogRisk_pos chainSEMFinThree_dag_ne_bot

/-- Under `chainSEMFinThree`, the empty DAG `⊥` has strictly larger total prediction risk than the
true chain DAG. -/
theorem chainSEMFinThree_totalRisk_dag_lt_bot :
    chainSEMFinThree.totalRisk chainSEMFinThree.dag < chainSEMFinThree.totalRisk ⊥ :=
  chainSEMFinThree.totalRisk_gt_of_not_le Digraph.isAcyclic_bot fun hle ↦
    chainSEMFinThree_dag_ne_bot (le_antisymm hle bot_le)

/-- Complete 3-node DAG `0 → 1`, `0 → 2`, `1 → 2` (`u < v`) on `Fin 3`. -/
def completeDAGFinThree : Digraph (Fin 3) where
  Adj u v := u < v

/-- Definitional unfolding of `completeDAGFinThree`. -/
lemma completeDAGFinThree_def :
    completeDAGFinThree = ⟨fun u v ↦ u < v⟩ := by rfl

/-- Adjacency characterization for `completeDAGFinThree`. -/
@[simp, grind =] theorem completeDAGFinThree_adj (u v : Fin 3) :
    completeDAGFinThree.Adj u v ↔ u < v := by rfl

/-- `completeDAGFinThree` is acyclic. -/
theorem isAcyclic_completeDAGFinThree : completeDAGFinThree.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ huv ↦ huv⟩

/-- `completeDAGFinThree` is a complete DAG. -/
theorem isCompleteDAG_completeDAGFinThree : IsCompleteDAG completeDAGFinThree :=
  ⟨isAcyclic_completeDAGFinThree, fun _ _ hne ↦ lt_or_gt_of_ne hne⟩

/-- `completeDAGFinThree` is nonempty (`≠ ⊥`). -/
theorem completeDAGFinThree_ne_bot : completeDAGFinThree ≠ ⊥ :=
  isCompleteDAG_completeDAGFinThree.ne_bot_of_one_lt_card (by decide)

/-- Nonzero edge weights (`1` into node `1`, `-1` into node `2`) on `completeDAGFinThree`. -/
def completeCoefFinThree (j : Fin 3) (_ : ↥(parentFinset completeDAGFinThree j)) : ℝ :=
  if j = 1 then 1 else -1

/-- Definitional unfolding of `completeCoefFinThree`. -/
lemma completeCoefFinThree_def (j : Fin 3) (k : ↥(parentFinset completeDAGFinThree j)) :
    completeCoefFinThree j k = if j = 1 then 1 else -1 := by rfl

/-- Every parent edge weight in `completeCoefFinThree` is nonzero. -/
theorem completeCoefFinThree_ne_zero (j : Fin 3)
    (k : ↥(parentFinset completeDAGFinThree j)) :
    completeCoefFinThree j k ≠ 0 := by rw [completeCoefFinThree_def]; split_ifs <;> norm_num

/-- Concrete 3-node non-Gaussian linear equal-variance SEM on
`(Fin 3 → ℝ, ⨂ TauCeti.Probability.rademacherMeasure)` with complete true DAG `u < v` and common
unit error variance. -/
noncomputable def completeSEMFinThree :
    LinearEqualVarSEM (Fin 3 → ℝ)
      (Measure.pi fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure) 3 :=
  LinearEqualVarSEM.ofProductMeasure
    completeDAGFinThree isAcyclic_completeDAGFinThree 1 one_pos
    completeCoefFinThree completeCoefFinThree_ne_zero
    (fun _ ↦ TauCeti.Probability.rademacherMeasure) (fun _ ↦ memLp_id_rademacherMeasure)
    (fun _ ↦ TauCeti.Probability.integral_id_rademacherMeasure)
    (fun _ ↦ TauCeti.Probability.variance_id_rademacherMeasure.trans (one_pow 2).symm)

/-- Definitional unfolding of `completeSEMFinThree`. -/
lemma completeSEMFinThree_def :
    completeSEMFinThree =
      LinearEqualVarSEM.ofProductMeasure
        completeDAGFinThree isAcyclic_completeDAGFinThree 1 one_pos
        completeCoefFinThree completeCoefFinThree_ne_zero
        (fun _ ↦ TauCeti.Probability.rademacherMeasure) (fun _ ↦ memLp_id_rademacherMeasure)
        (fun _ ↦ TauCeti.Probability.integral_id_rademacherMeasure)
        (fun _ ↦ TauCeti.Probability.variance_id_rademacherMeasure.trans (one_pow 2).symm) := by rfl

/-- The underlying true DAG of `completeSEMFinThree` is `completeDAGFinThree`. -/
@[simp] theorem completeSEMFinThree_dag : completeSEMFinThree.dag = completeDAGFinThree := by rfl

/-- The common error standard deviation of `completeSEMFinThree` is `1`. -/
@[simp] theorem completeSEMFinThree_σ : completeSEMFinThree.σ = 1 := by rfl

/-- `completeSEMFinThree` has a complete true DAG (`IsCompleteDAG dag`). -/
theorem isCompleteDAG_completeSEMFinThree_dag : IsCompleteDAG completeSEMFinThree.dag :=
  isCompleteDAG_completeDAGFinThree

/-- `completeSEMFinThree` has strictly positive minimum non-supergraph log-risk gap `δ* > 0`. -/
theorem completeSEMFinThree_minExcessLogRisk_pos : 0 < completeSEMFinThree.minExcessLogRisk :=
  completeSEMFinThree.minExcessLogRisk_pos completeDAGFinThree_ne_bot

end WitnessFinThree

end Papers.arxiv_2509_15197
