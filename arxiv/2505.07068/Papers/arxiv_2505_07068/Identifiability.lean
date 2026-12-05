module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Sui Tang, "A Sparse Bayesian
   Learning Algorithm for Estimation of Interaction Kernels in Motsch-Tadmor Model",
   arXiv:2505.07068, https://arxiv.org/abs/2505.07068. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2505_07068.MotschTadmorODE
public import Papers.arxiv_2505_07068.VariationalLoss

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.YuWangSamworth.Eigenvector
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Identifiability, Strong Law of Large Numbers, Spectral Lower Bounds, and Perturbation

This module formalizes the stochastic identifiability analysis, population Gram matrix,
exploration-distance support condition, 1-sparse kernel characterization, congruence and
Davis--Kahan eigenvector perturbation bounds, and compiling disproofs of three source discrepancies
from Sections 2--3 of Jinchao Feng and Sui Tang, *A Sparse Bayesian Learning Algorithm for
Estimation of Interaction Kernels in Motsch--Tadmor Model* (`arXiv:2505.07068`,
`main_SBL.tex`).

## Main declarations

* **Trajectory sample to variational loss & Gram bridge**:
  `Papers.arxiv_2505_07068.regressionMatrix_mulVec_eq_zero_of_isFirstOrderMotschTadmorSolution`,
  `Papers.arxiv_2505_07068.empiricalLoss_eq_zero_of_isFirstOrderMotschTadmorSolution`,
  `Papers.arxiv_2505_07068.normalizedGramMatrix_mulVec_eq_zero_of_isFirstOrderMotschTadmorSolution`.
* **Stochastic trial & population Gram matrices and Repaired Proposition 2**:
  `Papers.arxiv_2505_07068.singleTrialRegressionMatrix`,
  `Papers.arxiv_2505_07068.singleTrialGramMatrix`,
  `Papers.arxiv_2505_07068.empiricalStochasticGram`,
  `Papers.arxiv_2505_07068.populationGramMatrix` (with `_def` and `@[simp, grind =]` `_apply` APIs),
  `Papers.arxiv_2505_07068.singleTrialGramMatrix_apply_eq_sum_inner`,
  `Papers.arxiv_2505_07068.empiricalStochasticGram_eq_normalizedGramMatrix`,
  `Papers.arxiv_2505_07068.populationGramMatrix_eq_integral_sum_inner`,
  `Papers.arxiv_2505_07068.populationGramMatrix_isSymm`,
  `Papers.arxiv_2505_07068.populationGramMatrix_posSemidef`,
  `Papers.arxiv_2505_07068.populationGramMatrix_mulVec_eq_zero_of_ae`,
  `Papers.arxiv_2505_07068.identifiable_up_to_smul_of_rank_eq_sub_one`,
  `Papers.arxiv_2505_07068.proposition2_slln`,
  `Papers.arxiv_2505_07068.proposition2_slln_and_identifiability`.
* **Congruence, spectral lower bounds, and Davis--Kahan perturbation**:
  `Papers.arxiv_2505_07068.congruence_min_eigenvalue_lower_bound`,
  `Papers.arxiv_2505_07068.symmetric_posSemidef_eigenvalues₀_eq_singularValue`,
  `Papers.arxiv_2505_07068.symmetric_posSemidef_smallestEigenvalue_eq_singularValue`,
  `Papers.arxiv_2505_07068.congruence_min_singularValue_lower_bound`,
  `Papers.arxiv_2505_07068.smallestEigenvalue_gap_of_rank_eq_sub_one`,
  `Papers.arxiv_2505_07068.davisKahan_minEigenvector_bound`,
  `Papers.arxiv_2505_07068.davisKahan_empiricalStochasticGram_asymptotic`.
* **Exploration measure, support zero-column, and 1-sparse characterization**:
  `Papers.arxiv_2505_07068.explorationDistanceMeasure`,
  `Papers.arxiv_2505_07068.explorationDistanceMeasure_isProbabilityMeasure`,
  `Papers.arxiv_2505_07068.populationGramMatrix_col_eq_zero_of_ae_explorationDistanceMeasure_zero`,
  `Papers.arxiv_2505_07068.populationGramMatrix_col_eq_zero_of_disjoint_support`,
  `Papers.arxiv_2505_07068.rank_le_sub_two_of_two_cols_eq_zero`,
  `Papers.arxiv_2505_07068.rank_eq_sub_one_iff_oneSparse`.
* **Counterexamples**:
  `Papers.arxiv_2505_07068.sourcePrintedPopulationGramMatrix`,
  `Papers.arxiv_2505_07068.erratum_prop2_wrong_sign_disproof`,
  `Papers.arxiv_2505_07068.erratum_prop2_rank_lt_sub_one_ill_posed`,
  `Papers.arxiv_2505_07068.erratum_piecewise_const_similarity_disproof`,
  `Papers.arxiv_2505_07068.erratum_piecewise_const_eigenvector_disproof`.

## Source correspondence

From `main_SBL.tex`:
- Section 2 (Proposition 2, SLLN and scale identifiability): `singleTrialRegressionMatrix`,
  `singleTrialGramMatrix`, `empiricalStochasticGram`, `populationGramMatrix`,
  `singleTrialGramMatrix_apply_eq_sum_inner`, `empiricalStochasticGram_eq_normalizedGramMatrix`,
  `populationGramMatrix_eq_integral_sum_inner`, `identifiable_up_to_smul_of_rank_eq_sub_one`,
  `proposition2_slln`, `proposition2_slln_and_identifiability`.
- Section 2 and Section 3.1 (exploration measure, outside-support zero columns, ill-posedness):
  `explorationDistanceMeasure`, `explorationDistanceMeasure_isProbabilityMeasure`,
  `populationGramMatrix_col_eq_zero_of_ae_explorationDistanceMeasure_zero`,
  `populationGramMatrix_col_eq_zero_of_disjoint_support`, `rank_le_sub_two_of_two_cols_eq_zero`.
- Section 2 (spectral gap, 1-sparse criterion, and Davis–Kahan perturbation):
  `symmetric_posSemidef_smallestEigenvalue_eq_singularValue`,
  `smallestEigenvalue_gap_of_rank_eq_sub_one`, `rank_eq_sub_one_iff_oneSparse`,
  `congruence_min_eigenvalue_lower_bound`, `congruence_min_singularValue_lower_bound`,
  `davisKahan_minEigenvector_bound`, `davisKahan_empiricalStochasticGram_asymptotic`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Topology ENNReal

namespace Papers.arxiv_2505_07068

/-! ### 1. Trajectory Sample to Variational Loss and Gram Bridge -/

section TrajectoryBridge

private lemma sum_smul_sub_eq_of_isFirstOrderMotschTadmorSolution {L N d K : ℕ}
    (ξ : Fin K → ℝ → ℝ) (c : Fin K → ℝ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (tSet : Set ℝ) (tGrid : Fin L → ℝ) (ht : ∀ l, tGrid l ∈ tSet)
    (hsol : IsFirstOrderMotschTadmorSolution
      (fun r ↦ ∑ k : Fin K, c k * ξ k r) x v tSet)
    (l : Fin L) (i : Fin N) :
    (∑ j : Fin N, ∑ k : Fin K,
      c k • ξ k ‖x (tGrid l) j - x (tGrid l) i‖ •
        (v (tGrid l) i - (x (tGrid l) j - x (tGrid l) i))) = 0 := by
  have hres := implicitFirstOrderResidual_eq_zero_of_isFirstOrderMotschTadmorSolution
    hsol (ht l) i
  rw [implicitFirstOrderResidual_apply] at hres
  refine Eq.trans ?_ hres
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [← smul_assoc, smul_eq_mul, ← Finset.sum_smul]

/-- Sampling a collection of exact first-order Motsch--Tadmor solutions along any time grid
`tGrid : Fin L → ℝ` inside `tSet` annihilates `regressionMatrix ξ xGrid vGrid *ᵥ c`
unconditionally (for all `M, L, N, d, K : ℕ`). -/
theorem regressionMatrix_mulVec_eq_zero_of_isFirstOrderMotschTadmorSolution
    {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ) (c : Fin K → ℝ)
    (x v : Fin M → ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (tSet : Set ℝ) (tGrid : Fin L → ℝ) (ht : ∀ l, tGrid l ∈ tSet)
    (hsol : ∀ m, IsFirstOrderMotschTadmorSolution
      (fun r ↦ ∑ k : Fin K, c k * ξ k r) (x m) (v m) tSet) :
    regressionMatrix ξ (fun m l ↦ x m (tGrid l)) (fun m l ↦ v m (tGrid l)) *ᵥ c = 0 := by
  ext ⟨m, l, i, α⟩
  rw [regressionMatrix_mulVec_apply, Pi.zero_apply]
  have h0 := sum_smul_sub_eq_of_isFirstOrderMotschTadmorSolution
    ξ c (x m) (v m) tSet tGrid ht (hsol m) l i
  simp [h0]

/-- Sampling exact first-order Motsch--Tadmor solutions along `tGrid` gives zero empirical loss. -/
theorem empiricalLoss_eq_zero_of_isFirstOrderMotschTadmorSolution
    {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ) (c : Fin K → ℝ)
    (x v : Fin M → ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (tSet : Set ℝ) (tGrid : Fin L → ℝ) (ht : ∀ l, tGrid l ∈ tSet)
    (hsol : ∀ m, IsFirstOrderMotschTadmorSolution
      (fun r ↦ ∑ k : Fin K, c k * ξ k r) (x m) (v m) tSet) :
    empiricalLoss ξ (fun m l ↦ x m (tGrid l)) (fun m l ↦ v m (tGrid l)) c = 0 := by
  rw [empiricalLoss_eq_inv_mul_norm_sq,
    regressionMatrix_mulVec_eq_zero_of_isFirstOrderMotschTadmorSolution ξ c x v tSet tGrid ht hsol]
  simp

/-- Sampling exact first-order Motsch--Tadmor solutions along `tGrid` places `c` in the kernel of
`normalizedGramMatrix` unconditionally. -/
theorem normalizedGramMatrix_mulVec_eq_zero_of_isFirstOrderMotschTadmorSolution
    {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ) (c : Fin K → ℝ)
    (x v : Fin M → ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (tSet : Set ℝ) (tGrid : Fin L → ℝ) (ht : ∀ l, tGrid l ∈ tSet)
    (hsol : ∀ m, IsFirstOrderMotschTadmorSolution
      (fun r ↦ ∑ k : Fin K, c k * ξ k r) (x m) (v m) tSet) :
    normalizedGramMatrix ξ (fun m l ↦ x m (tGrid l)) (fun m l ↦ v m (tGrid l)) *ᵥ c = 0 := by
  rw [normalizedGramMatrix_def, ProbabilityTheory.gramMatrix_def, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec,
    regressionMatrix_mulVec_eq_zero_of_isFirstOrderMotschTadmorSolution ξ c x v tSet tGrid ht hsol,
    Matrix.mulVec_zero, smul_zero]

end TrajectoryBridge

/-! ### 2. Stochastic Trial Gram Matrix, Population Gram Matrix, and Identifiability -/

section StochasticGram

/-- Single-trial regression matrix $\mathbf{A}^{(m)} \in \mathbb{R}^{(L N d) \times K}$ with
repaired relative-position difference `v l i - (x l j - x l i)`. -/
noncomputable def singleTrialRegressionMatrix {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin L × Fin N × Fin d) (Fin K) ℝ :=
  Matrix.of fun (l, i, α) k ↦
    (∑ j : Fin N, ξ k ‖x l j - x l i‖ • (v l i - (x l j - x l i))).ofLp α

lemma singleTrialRegressionMatrix_def {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    singleTrialRegressionMatrix ξ x v = Matrix.of fun (l, i, α) k ↦
      (∑ j : Fin N, ξ k ‖x l j - x l i‖ • (v l i - (x l j - x l i))).ofLp α := by
  rfl

@[simp, grind =]
lemma singleTrialRegressionMatrix_apply {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (l : Fin L) (i : Fin N) (α : Fin d) (k : Fin K) :
    singleTrialRegressionMatrix ξ x v (l, i, α) k =
      (∑ j : Fin N, ξ k ‖x l j - x l i‖ • (v l i - (x l j - x l i))).ofLp α := by
  rfl

private lemma ofLp_sum_eq {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    (∑ j ∈ s, f j).ofLp α = ∑ j ∈ s, (f j).ofLp α :=
  map_sum (EuclideanSpace.projₗ (𝕜 := ℝ) α) f s

/-- Entrywise expansion of `singleTrialRegressionMatrix ξ x v *ᵥ c`. -/
theorem singleTrialRegressionMatrix_mulVec_apply {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ)
    (l : Fin L) (i : Fin N) (α : Fin d) :
    (singleTrialRegressionMatrix ξ x v *ᵥ c) (l, i, α) =
      (∑ j : Fin N, ∑ k : Fin K,
        c k • ξ k ‖x l j - x l i‖ • (v l i - (x l j - x l i))).ofLp α := by
  simp only [Matrix.mulVec, dotProduct, singleTrialRegressionMatrix_apply]
  simp_rw [ofLp_sum_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- Single-trial normalized Gram matrix
$\frac{1}{N L} (\mathbf{A}^{(m)})^\top \mathbf{A}^{(m)} \in \mathbb{R}^{K \times K}$. -/
noncomputable def singleTrialGramMatrix {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin L → Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin K) (Fin K) ℝ :=
  ((N * L : ℝ))⁻¹ •
    ((singleTrialRegressionMatrix ξ x v)ᵀ * singleTrialRegressionMatrix ξ x v)

lemma singleTrialGramMatrix_def {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    singleTrialGramMatrix ξ x v =
      ((N * L : ℝ))⁻¹ •
        ((singleTrialRegressionMatrix ξ x v)ᵀ * singleTrialRegressionMatrix ξ x v) := by
  rfl

@[simp, grind =]
lemma singleTrialGramMatrix_apply {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (k₁ k₂ : Fin K) :
    singleTrialGramMatrix ξ x v k₁ k₂ =
      ((N * L : ℝ))⁻¹ *
        ((singleTrialRegressionMatrix ξ x v)ᵀ * singleTrialRegressionMatrix ξ x v) k₁ k₂ := by
  rfl

/-- `singleTrialGramMatrix ξ x v` is symmetric. -/
theorem singleTrialGramMatrix_isSymm {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    (singleTrialGramMatrix ξ x v).IsSymm := by
  rw [Matrix.IsSymm, singleTrialGramMatrix_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- `singleTrialGramMatrix ξ x v` is positive semidefinite. -/
theorem singleTrialGramMatrix_posSemidef {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    (singleTrialGramMatrix ξ x v).PosSemidef := by
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (singleTrialRegressionMatrix ξ x v)

/-- If `singleTrialRegressionMatrix ξ x v *ᵥ c = 0`, then `singleTrialGramMatrix ξ x v *ᵥ c = 0`. -/
theorem singleTrialGramMatrix_mulVec_eq_zero_of_mulVec_eq_zero {L N d K : ℕ}
    {ξ : Fin K → ℝ → ℝ} {x v : Fin L → Fin N → EuclideanSpace ℝ (Fin d)} {c : Fin K → ℝ}
    (hc : singleTrialRegressionMatrix ξ x v *ᵥ c = 0) :
    singleTrialGramMatrix ξ x v *ᵥ c = 0 := by
  rw [singleTrialGramMatrix_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero,
    smul_zero]

/-- Sampling a single exact first-order Motsch--Tadmor solution along `tGrid` annihilates
`singleTrialRegressionMatrix`. -/
theorem singleTrialRegressionMatrix_mulVec_eq_zero_of_isFirstOrderMotschTadmorSolution
    {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ) (c : Fin K → ℝ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (tSet : Set ℝ) (tGrid : Fin L → ℝ) (ht : ∀ l, tGrid l ∈ tSet)
    (hsol : IsFirstOrderMotschTadmorSolution
      (fun r ↦ ∑ k : Fin K, c k * ξ k r) x v tSet) :
    singleTrialRegressionMatrix ξ (fun l ↦ x (tGrid l)) (fun l ↦ v (tGrid l)) *ᵥ c = 0 := by
  ext ⟨l, i, α⟩
  rw [singleTrialRegressionMatrix_mulVec_apply, Pi.zero_apply]
  have hsum := sum_smul_sub_eq_of_isFirstOrderMotschTadmorSolution ξ c x v tSet tGrid ht hsol l i
  simp [hsum]

/-- Exact inner-product expansion (with repaired difference `x_j - x_i`) of
`singleTrialGramMatrix`. -/
theorem singleTrialGramMatrix_apply_eq_sum_inner {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (k₁ k₂ : Fin K) :
    singleTrialGramMatrix ξ x v k₁ k₂ =
      ((L * N : ℝ))⁻¹ * ∑ l : Fin L, ∑ i : Fin N, ∑ j : Fin N, ∑ j' : Fin N,
        ξ k₁ ‖x l j - x l i‖ * ξ k₂ ‖x l j' - x l i‖ *
          ⟪v l i - (x l j - x l i), v l i - (x l j' - x l i)⟫_ℝ := by
  rw [singleTrialGramMatrix_apply, mul_comm (N : ℝ) (L : ℝ)]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, singleTrialRegressionMatrix_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  set u := ∑ j : Fin N, ξ k₁ ‖x l j - x l i‖ • (v l i - (x l j - x l i))
  set w := ∑ j' : Fin N, ξ k₂ ‖x l j' - x l i‖ • (v l i - (x l j' - x l i))
  have hinner : ∑ α : Fin d, u.ofLp α * w.ofLp α = ⟪u, w⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  rw [hinner]
  dsimp only [u, w]
  rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  ring

/-- Empirical stochastic Gram matrix across `M` random trials,
$\frac{1}{M} \sum_{m=0}^{M-1} \frac{1}{NL} (\mathbf{A}^{(m)})^\top \mathbf{A}^{(m)}$. -/
noncomputable def empiricalStochasticGram {Ω : Type*} {L N d K : ℕ}
    (ξ : Fin K → ℝ → ℝ)
    (X V : ℕ → Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (M : ℕ) (ω : Ω) : Matrix (Fin K) (Fin K) ℝ :=
  (M : ℝ)⁻¹ • ∑ m ∈ Finset.range M, singleTrialGramMatrix ξ (X m ω) (V m ω)

lemma empiricalStochasticGram_def {Ω : Type*} {L N d K : ℕ}
    (ξ : Fin K → ℝ → ℝ)
    (X V : ℕ → Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (M : ℕ) (ω : Ω) :
    empiricalStochasticGram ξ X V M ω =
      (M : ℝ)⁻¹ • ∑ m ∈ Finset.range M, singleTrialGramMatrix ξ (X m ω) (V m ω) := by
  rfl

@[simp, grind =]
lemma empiricalStochasticGram_apply {Ω : Type*} {L N d K : ℕ}
    (ξ : Fin K → ℝ → ℝ)
    (X V : ℕ → Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (M : ℕ) (ω : Ω) (k₁ k₂ : Fin K) :
    empiricalStochasticGram ξ X V M ω k₁ k₂ =
      (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, singleTrialGramMatrix ξ (X m ω) (V m ω) k₁ k₂ := by
  simp [empiricalStochasticGram_def, Matrix.sum_apply]

/-- `empiricalStochasticGram ξ X V M ω` is symmetric. -/
theorem empiricalStochasticGram_isSymm {Ω : Type*} {L N d K : ℕ}
    (ξ : Fin K → ℝ → ℝ)
    (X V : ℕ → Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (M : ℕ) (ω : Ω) :
    (empiricalStochasticGram ξ X V M ω).IsSymm := by
  rw [Matrix.IsSymm, empiricalStochasticGram_def, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ (singleTrialGramMatrix_isSymm ξ (X m ω) (V m ω)).eq

/-- `empiricalStochasticGram ξ X V M ω` is positive semidefinite. -/
theorem empiricalStochasticGram_posSemidef {Ω : Type*} {L N d K : ℕ}
    (ξ : Fin K → ℝ → ℝ)
    (X V : ℕ → Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (M : ℕ) (ω : Ω) :
    (empiricalStochasticGram ξ X V M ω).PosSemidef := by
  rw [empiricalStochasticGram_def]
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  induction M with
  | zero => simp [Matrix.PosSemidef.zero]
  | succ M ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (singleTrialGramMatrix_posSemidef ξ (X M ω) (V M ω))

/-- Exact identification of `empiricalStochasticGram ξ X V M ω` with `normalizedGramMatrix` on
`Fin M`, valid unconditionally for all `M, L, N, d, K : ℕ`. -/
theorem empiricalStochasticGram_eq_normalizedGramMatrix {Ω : Type*} {L N d K : ℕ}
    (ξ : Fin K → ℝ → ℝ)
    (X V : ℕ → Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (M : ℕ) (ω : Ω) :
    empiricalStochasticGram ξ X V M ω =
      normalizedGramMatrix ξ (fun m : Fin M ↦ X m.1 ω) (fun m : Fin M ↦ V m.1 ω) := by
  ext k₁ k₂
  rw [empiricalStochasticGram_apply, normalizedGramMatrix_apply,
    ProbabilityTheory.gramMatrix_apply]
  have hprod : ∀ f : RowIdx M L N d → ℝ,
      (∑ r : RowIdx M L N d, f r) =
        ∑ m : Fin M, ∑ l : Fin L, ∑ i : Fin N, ∑ α : Fin d, f (m, l, i, α) := fun f ↦ by
    simp only [Fintype.sum_prod_type]
  rw [hprod]
  simp only [regressionMatrix_apply]
  have hsingle : ∀ m : ℕ, singleTrialGramMatrix ξ (X m ω) (V m ω) k₁ k₂ =
      ((N * L : ℝ))⁻¹ * ∑ l : Fin L, ∑ i : Fin N, ∑ α : Fin d,
        (∑ j : Fin N, ξ k₁ ‖X m ω l j - X m ω l i‖ •
          (V m ω l i - (X m ω l j - X m ω l i))).ofLp α *
        (∑ j : Fin N, ξ k₂ ‖X m ω l j - X m ω l i‖ •
          (V m ω l i - (X m ω l j - X m ω l i))).ofLp α := by
    intro m
    simp [singleTrialGramMatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hsingle, ← Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  have hinv : (M : ℝ)⁻¹ * ((N * L : ℝ))⁻¹ = ((N * M * L : ℝ))⁻¹ := by
    rw [← mul_inv, show (N : ℝ) * (M : ℝ) * (L : ℝ) = (M : ℝ) * ((N : ℝ) * (L : ℝ)) by ring]
  rw [← mul_assoc, hinv]

/-- Population Gram matrix $\mathbb{B} \in \mathbb{R}^{K \times K}$ with entry
$\mathbb{B}_{k_1, k_2} = \mathbb{E}_P[(\mathrm{singleTrialGramMatrix}\,\xi\,X_0\,V_0)_{k_1, k_2}]$.
-/
noncomputable def populationGramMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (X₀ V₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k₁ k₂ ↦ ∫ ω, singleTrialGramMatrix ξ (X₀ ω) (V₀ ω) k₁ k₂ ∂P

lemma populationGramMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (X₀ V₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    populationGramMatrix P ξ X₀ V₀ =
      Matrix.of fun k₁ k₂ ↦ ∫ ω, singleTrialGramMatrix ξ (X₀ ω) (V₀ ω) k₁ k₂ ∂P := by
  rfl

@[simp, grind =]
lemma populationGramMatrix_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (X₀ V₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (k₁ k₂ : Fin K) :
    populationGramMatrix P ξ X₀ V₀ k₁ k₂ =
      ∫ ω, singleTrialGramMatrix ξ (X₀ ω) (V₀ ω) k₁ k₂ ∂P := by
  rfl

/-- Exact integral-sum-inner-product formula for `populationGramMatrix` (with repaired difference
`x_j - x_i`) when each time slice is integrable. -/
theorem populationGramMatrix_eq_integral_sum_inner {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (X₀ V₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (k₁ k₂ : Fin K)
    (hint : ∀ l : Fin L, Integrable (fun ω ↦
      ∑ i : Fin N, ∑ j : Fin N, ∑ j' : Fin N,
        ξ k₁ ‖X₀ ω l j - X₀ ω l i‖ * ξ k₂ ‖X₀ ω l j' - X₀ ω l i‖ *
          ⟪V₀ ω l i - (X₀ ω l j - X₀ ω l i),
            V₀ ω l i - (X₀ ω l j' - X₀ ω l i)⟫_ℝ) P) :
    populationGramMatrix P ξ X₀ V₀ k₁ k₂ =
      ((L * N : ℝ))⁻¹ * ∑ l : Fin L, ∫ ω,
        ∑ i : Fin N, ∑ j : Fin N, ∑ j' : Fin N,
          ξ k₁ ‖X₀ ω l j - X₀ ω l i‖ * ξ k₂ ‖X₀ ω l j' - X₀ ω l i‖ *
            ⟪V₀ ω l i - (X₀ ω l j - X₀ ω l i),
              V₀ ω l i - (X₀ ω l j' - X₀ ω l i)⟫_ℝ ∂P := by
  rw [populationGramMatrix_apply]
  simp_rw [singleTrialGramMatrix_apply_eq_sum_inner, integral_const_mul]
  congr 1
  exact integral_finsetSum Finset.univ fun l _ ↦ hint l

/-- `populationGramMatrix P ξ X₀ V₀` is unconditionally symmetric. -/
theorem populationGramMatrix_isSymm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (X₀ V₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    (populationGramMatrix P ξ X₀ V₀).IsSymm := by
  ext k₁ k₂
  simp only [Matrix.transpose_apply, populationGramMatrix_apply]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact congrFun (congrFun (singleTrialGramMatrix_isSymm ξ (X₀ ω) (V₀ ω)).eq k₁) k₂

/-- When entrywise integrable, `populationGramMatrix P ξ X₀ V₀` is positive semidefinite. -/
theorem populationGramMatrix_posSemidef {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (X₀ V₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (hint : ∀ k₁ k₂, Integrable (fun ω ↦ singleTrialGramMatrix ξ (X₀ ω) (V₀ ω) k₁ k₂) P) :
    (populationGramMatrix P ξ X₀ V₀).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
  · simpa [Matrix.isHermitian_iff_isSymm] using populationGramMatrix_isSymm P ξ X₀ V₀
  · have hquad : star c ⬝ᵥ (populationGramMatrix P ξ X₀ V₀ *ᵥ c) =
        ∫ ω, c ⬝ᵥ (singleTrialGramMatrix ξ (X₀ ω) (V₀ ω) *ᵥ c) ∂P := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, populationGramMatrix_apply]
      have hterm : ∀ k₁ : Fin K,
          c k₁ * ∑ k₂ : Fin K, (∫ ω, singleTrialGramMatrix ξ (X₀ ω) (V₀ ω) k₁ k₂ ∂P) * c k₂ =
            ∫ ω, c k₁ * ∑ k₂ : Fin K, singleTrialGramMatrix ξ (X₀ ω) (V₀ ω) k₁ k₂ * c k₂ ∂P := by
        intro k₁
        have hint₂ : ∀ k₂ ∈ Finset.univ,
            Integrable (fun ω ↦ singleTrialGramMatrix ξ (X₀ ω) (V₀ ω) k₁ k₂ * c k₂) P :=
          fun k₂ _ ↦ (hint k₁ k₂).mul_const (c k₂)
        simp_rw [← integral_mul_const]
        rw [← integral_finsetSum Finset.univ hint₂, ← integral_const_mul]
      have hint₁ : ∀ k₁ ∈ Finset.univ, Integrable (fun ω ↦
          c k₁ * ∑ k₂ : Fin K, singleTrialGramMatrix ξ (X₀ ω) (V₀ ω) k₁ k₂ * c k₂) P :=
        fun k₁ _ ↦ (integrable_finsetSum _ fun k₂ _ ↦ (hint k₁ k₂).mul_const (c k₂)).const_mul _
      simp_rw [hterm]
      exact (integral_finsetSum Finset.univ hint₁).symm
    rw [hquad]
    refine integral_nonneg fun ω ↦ ?_
    change 0 ≤ c ⬝ᵥ (singleTrialGramMatrix ξ (X₀ ω) (V₀ ω) *ᵥ c)
    have hnn := (singleTrialGramMatrix_posSemidef ξ (X₀ ω) (V₀ ω)).dotProduct_mulVec_nonneg c
    simpa only [star_trivial] using hnn

/-- If `singleTrialGramMatrix ξ (X₀ ω) (V₀ ω) *ᵥ c = 0` almost surely and all entries are
integrable, then `populationGramMatrix P ξ X₀ V₀ *ᵥ c = 0`. -/
theorem populationGramMatrix_mulVec_eq_zero_of_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (X₀ V₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ)
    (hint : ∀ k₁ k₂, Integrable (fun ω ↦ singleTrialGramMatrix ξ (X₀ ω) (V₀ ω) k₁ k₂) P)
    (hae : ∀ᵐ ω ∂P, singleTrialGramMatrix ξ (X₀ ω) (V₀ ω) *ᵥ c = 0) :
    populationGramMatrix P ξ X₀ V₀ *ᵥ c = 0 := by
  ext k₁
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  simp_rw [populationGramMatrix_apply]
  have hint_prod : ∀ k₂ ∈ Finset.univ,
      Integrable (fun ω ↦ singleTrialGramMatrix ξ (X₀ ω) (V₀ ω) k₁ k₂ * c k₂) P :=
    fun k₂ _ ↦ (hint k₁ k₂).mul_const (c k₂)
  have hsum_int : ∑ k₂ : Fin K, (∫ ω, singleTrialGramMatrix ξ (X₀ ω) (V₀ ω) k₁ k₂ ∂P) * c k₂ =
      ∫ ω, (singleTrialGramMatrix ξ (X₀ ω) (V₀ ω) *ᵥ c) k₁ ∂P := by
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum Finset.univ hint_prod]
    rfl
  rw [hsum_int]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with ω hω
  exact congrFun hω k₁

private lemma rank_le_sub_one_of_mulVec_eq_zero {K : ℕ} {B : Matrix (Fin K) (Fin K) ℝ}
    {c : Fin K → ℝ} (hc : c ≠ 0) (hBc : B *ᵥ c = 0) : B.rank ≤ K - 1 := by
  have hdim := B.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker B.mulVecLin) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨c, LinearMap.mem_ker.mpr hBc⟩, by simpa⟩
  omega

/-- Identifiability up to a scaling factor: if `B : Matrix (Fin K) (Fin K) ℝ` has
`B.rank = K - 1` and `c₁ ≠ 0` lies in `ker B`, then every `c₂ ∈ ker B` is a scalar multiple of
`c₁`. -/
theorem identifiable_up_to_smul_of_rank_eq_sub_one {K : ℕ}
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.rank = K - 1)
    {c₁ c₂ : Fin K → ℝ} (hc₁ : c₁ ≠ 0) (h₁ : B *ᵥ c₁ = 0) (h₂ : B *ᵥ c₂ = 0) :
    ∃ α : ℝ, c₂ = α • c₁ := by
  have hdim := B.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, hB, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker B.mulVecLin) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨c₁, LinearMap.mem_ker.mpr h₁⟩, by simpa⟩
  have hker_one : Module.finrank ℝ (LinearMap.ker B.mulVecLin) = 1 := by omega
  have hmem₁ : c₁ ∈ LinearMap.ker B.mulVecLin := LinearMap.mem_ker.mpr h₁
  have hmem₂ : c₂ ∈ LinearMap.ker B.mulVecLin := LinearMap.mem_ker.mpr h₂
  have hspan : LinearMap.ker B.mulVecLin = Submodule.span ℝ {c₁} := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem₁)) ?_).symm
    rw [finrank_span_singleton hc₁, hker_one]
  rw [hspan, Submodule.mem_span_singleton] at hmem₂
  obtain ⟨α, hα⟩ := hmem₂
  exact ⟨α, hα.symm⟩

open scoped Matrix.Norms.Frobenius in
private lemma spectralNorm_le_sqrt_sum_sq {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    Matrix.spectralNorm A ≤ Real.sqrt (∑ k₁ : Fin K, ∑ k₂ : Fin K, A k₁ k₂ ^ 2) := by
  refine (Matrix.spectralNorm_le_frobenius_norm A).trans_eq ?_
  have hsq : ‖A‖ ^ 2 = ∑ k₁ : Fin K, ∑ k₂ : Fin K, A k₁ k₂ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ (sq (A k₁ k₂)).symm
  rw [← hsq, Real.sqrt_sq (norm_nonneg A)]

/-- Strong law of large numbers for `empiricalStochasticGram`: under pairwise independence,
identical distribution, and entrywise `L¹` integrability of the single-trial Gram matrix,
`empiricalStochasticGram` converges almost surely entrywise, in spectral norm, and in every
singular value to `populationGramMatrix`. -/
theorem proposition2_slln {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (X V : ℕ → Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·)
      fun m ω ↦ singleTrialGramMatrix ξ (X m ω) (V m ω)))
    (hident : ∀ m, IdentDistrib (fun ω ↦ singleTrialGramMatrix ξ (X m ω) (V m ω))
      (fun ω ↦ singleTrialGramMatrix ξ (X 0 ω) (V 0 ω)) P P)
    (hint : ∀ k₁ k₂, Integrable (fun ω ↦ singleTrialGramMatrix ξ (X 0 ω) (V 0 ω) k₁ k₂) P) :
    ∀ᵐ ω ∂P,
      (∀ k₁ k₂, Tendsto (fun M ↦ empiricalStochasticGram ξ X V M ω k₁ k₂) atTop
        (𝓝 (populationGramMatrix P ξ (X 0) (V 0) k₁ k₂))) ∧
      Tendsto (fun M ↦ Matrix.spectralNorm
        (empiricalStochasticGram ξ X V M ω - populationGramMatrix P ξ (X 0) (V 0)))
        atTop (𝓝 0) ∧
      (∀ j : ℕ, Tendsto (fun M ↦ (empiricalStochasticGram ξ X V M ω).singularValue j)
        atTop (𝓝 ((populationGramMatrix P ξ (X 0) (V 0)).singularValue j))) := by
  have hae_entry : ∀ k₁ k₂ : Fin K, ∀ᵐ ω ∂P,
      Tendsto (fun M ↦ empiricalStochasticGram ξ X V M ω k₁ k₂) atTop
        (𝓝 (populationGramMatrix P ξ (X 0) (V 0) k₁ k₂)) := by
    intro k₁ k₂
    have hcomp := strong_law_ae_real (μ := P)
      (fun m ω ↦ singleTrialGramMatrix ξ (X m ω) (V m ω) k₁ k₂) (hint k₁ k₂)
      (fun i j hij ↦ (hindep hij).comp Matrix.measurable_apply Matrix.measurable_apply)
      (fun m ↦ (hident m).comp Matrix.measurable_apply)
    filter_upwards [hcomp] with ω hω
    simpa only [empiricalStochasticGram_apply, populationGramMatrix_apply, inv_mul_eq_div,
      mul_comm] using hω
  have hae_all : ∀ᵐ ω ∂P, ∀ k₁ k₂ : Fin K,
      Tendsto (fun M ↦ empiricalStochasticGram ξ X V M ω k₁ k₂) atTop
        (𝓝 (populationGramMatrix P ξ (X 0) (V 0) k₁ k₂)) := by
    rw [ae_all_iff]
    intro k₁
    rw [ae_all_iff]
    exact hae_entry k₁
  filter_upwards [hae_all] with ω hω
  set B := populationGramMatrix P ξ (X 0) (V 0)
  have hspec : Tendsto
      (fun M ↦ Matrix.spectralNorm (empiricalStochasticGram ξ X V M ω - B)) atTop (𝓝 0) := by
    have hsq_zero : Tendsto (fun M ↦ Real.sqrt (∑ k₁ : Fin K, ∑ k₂ : Fin K,
        (empiricalStochasticGram ξ X V M ω k₁ k₂ - B k₁ k₂) ^ 2)) atTop (𝓝 0) := by
      have hsum_zero : Tendsto (fun M ↦ ∑ k₁ : Fin K, ∑ k₂ : Fin K,
          (empiricalStochasticGram ξ X V M ω k₁ k₂ - B k₁ k₂) ^ 2) atTop (𝓝 0) := by
        convert tendsto_finsetSum Finset.univ fun k₁ _ ↦
          tendsto_finsetSum Finset.univ fun k₂ _ ↦ by
            simpa only [sub_self, zero_pow two_ne_zero] using
              ((hω k₁ k₂).sub_const (B k₁ k₂)).pow 2
        simp
      simpa only [Real.sqrt_zero] using hsum_zero.sqrt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_zero
      (fun M ↦ Matrix.spectralNorm_nonneg _)
      (fun M ↦ spectralNorm_le_sqrt_sum_sq (empiricalStochasticGram ξ X V M ω - B))
  refine ⟨hω, hspec, fun j ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hspec
    (fun _ ↦ norm_nonneg _)
    (fun M ↦ by
      simpa only [Real.norm_eq_abs] using
        Matrix.abs_singularValue_sub_le (empiricalStochasticGram ξ X V M ω) B j)

/-- Stochastic Gram convergence and scale identifiability: under pairwise independence, identical
distribution, entrywise `L¹` integrability, `B.rank = K - 1`, and a.s. kernel membership
`singleTrialGramMatrix ... *ᵥ c_true = 0` for `c_true ≠ 0`:
1. Almost surely, `empiricalStochasticGram` converges entrywise, in spectral norm, and in all
   singular values to `populationGramMatrix`, and for all sufficiently large `M` has exact rank
   `K - 1` with 1-dimensional kernel spanned by `c_true`.
2. Unconditionally, `populationGramMatrix` annihilates `c_true` and identifies every null vector
   up to a scalar multiple of `c_true`. -/
theorem proposition2_slln_and_identifiability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (X V : ℕ → Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·)
      fun m ω ↦ singleTrialGramMatrix ξ (X m ω) (V m ω)))
    (hident : ∀ m, IdentDistrib (fun ω ↦ singleTrialGramMatrix ξ (X m ω) (V m ω))
      (fun ω ↦ singleTrialGramMatrix ξ (X 0 ω) (V 0 ω)) P P)
    (hint : ∀ k₁ k₂, Integrable (fun ω ↦ singleTrialGramMatrix ξ (X 0 ω) (V 0 ω) k₁ k₂) P)
    (hB_rank : (populationGramMatrix P ξ (X 0) (V 0)).rank = K - 1)
    {c_true : Fin K → ℝ} (hc_true : c_true ≠ 0)
    (hker : ∀ m, ∀ᵐ ω ∂P, singleTrialGramMatrix ξ (X m ω) (V m ω) *ᵥ c_true = 0) :
    (∀ᵐ ω ∂P,
      (∀ k₁ k₂, Tendsto (fun M ↦ empiricalStochasticGram ξ X V M ω k₁ k₂) atTop
        (𝓝 (populationGramMatrix P ξ (X 0) (V 0) k₁ k₂))) ∧
      Tendsto (fun M ↦ Matrix.spectralNorm
        (empiricalStochasticGram ξ X V M ω - populationGramMatrix P ξ (X 0) (V 0)))
        atTop (𝓝 0) ∧
      (∀ j : ℕ, Tendsto (fun M ↦ (empiricalStochasticGram ξ X V M ω).singularValue j)
        atTop (𝓝 ((populationGramMatrix P ξ (X 0) (V 0)).singularValue j))) ∧
      (∃ M₀ : ℕ, ∀ M ≥ M₀,
        (empiricalStochasticGram ξ X V M ω).rank = K - 1 ∧
        ∀ c : Fin K → ℝ, empiricalStochasticGram ξ X V M ω *ᵥ c = 0 →
          ∃ α : ℝ, c = α • c_true)) ∧
    (populationGramMatrix P ξ (X 0) (V 0) *ᵥ c_true = 0 ∧
      ∀ c : Fin K → ℝ, populationGramMatrix P ξ (X 0) (V 0) *ᵥ c = 0 →
        ∃ α : ℝ, c = α • c_true) := by
  set B := populationGramMatrix P ξ (X 0) (V 0)
  have hB_ker : B *ᵥ c_true = 0 :=
    populationGramMatrix_mulVec_eq_zero_of_ae P ξ (X 0) (V 0) c_true hint (hker 0)
  have hslln := proposition2_slln ξ X V hindep hident hint
  have hker_all : ∀ᵐ ω ∂P, ∀ m : ℕ, singleTrialGramMatrix ξ (X m ω) (V m ω) *ᵥ c_true = 0 :=
    ae_all_iff.mpr hker
  have hK : 1 ≤ K := by
    by_contra hK0
    have hKzero : K = 0 := by omega
    subst hKzero
    exact hc_true (funext fun i ↦ Fin.elim0 i)
  refine ⟨?_, hB_ker,
    fun c hc ↦ identifiable_up_to_smul_of_rank_eq_sub_one hB_rank hc_true hB_ker hc⟩
  filter_upwards [hslln, hker_all] with ω ⟨hω_entry, hω_spec, hω_sv⟩ hω_ker
  refine ⟨hω_entry, hω_spec, hω_sv, ?_⟩
  have hsample_ker : ∀ M : ℕ, empiricalStochasticGram ξ X V M ω *ᵥ c_true = 0 := fun M ↦ by
    rw [empiricalStochasticGram_def, Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp [hω_ker]
  have hrank_le : ∀ M : ℕ, (empiricalStochasticGram ξ X V M ω).rank ≤ K - 1 := fun M ↦
    rank_le_sub_one_of_mulVec_eq_zero hc_true (hsample_ker M)
  rcases eq_or_lt_of_le hK with rfl | hK2
  · refine ⟨0, fun M _ ↦ ?_⟩
    have hr : (empiricalStochasticGram ξ X V M ω).rank = 0 := Nat.le_zero.mp (hrank_le M)
    exact ⟨hr, fun c hc ↦ identifiable_up_to_smul_of_rank_eq_sub_one hr hc_true (hsample_ker M) hc⟩
  · have hσ_pos : 0 < B.singularValue (K - 2) :=
      Matrix.singularValue_pos_of_lt_rank (by rw [hB_rank]; omega)
    have hsv_ev : ∀ᶠ M in atTop,
        0 < (empiricalStochasticGram ξ X V M ω).singularValue (K - 2) :=
      (hω_sv (K - 2)).eventually (Ioi_mem_nhds hσ_pos)
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hsv_ev
    refine ⟨M₀, fun M hM ↦ ?_⟩
    have hlt : K - 2 < (empiricalStochasticGram ξ X V M ω).rank :=
      (Matrix.singularValue_pos_iff _ _).mp (hM₀ M hM)
    have hr : (empiricalStochasticGram ξ X V M ω).rank = K - 1 := by
      have := hrank_le M
      omega
    exact ⟨hr, fun c hc ↦ identifiable_up_to_smul_of_rank_eq_sub_one hr hc_true (hsample_ker M) hc⟩

end StochasticGram

/-! ### 3. Congruence Spectral Lower Bounds and Davis--Kahan Eigenvector Perturbation -/

section CongruenceAndDavisKahan

/-- Congruence spectral lower bound: if `B` is positive semidefinite and `c ≤ |d j|`
for all `j` (`0 ≤ c`), then `c ^ 2 * λ_min(B) ≤ λ_min(diag(d) * B * diag(d))`. -/
theorem congruence_min_eigenvalue_lower_bound {K : ℕ} (hK : 0 < K)
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.PosSemidef) {d : Fin K → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hd : ∀ j, c ≤ |d j|)
    (hC : (Matrix.diagonal d * B * Matrix.diagonal d).PosSemidef :=
      Matrix.PosSemidef.diagonal_mul_mul_diagonal hB d) :
    c ^ 2 * hB.isHermitian.eigenvalues₀
        ⟨K - 1, (Fintype.card_fin K).symm ▸ Nat.sub_lt hK Nat.one_pos⟩ ≤
      hC.isHermitian.eigenvalues₀
        ⟨K - 1, (Fintype.card_fin K).symm ▸ Nat.sub_lt hK Nat.one_pos⟩ := by
  have hne : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  simpa only [Fintype.card_fin] using
    Matrix.PosSemidef.sq_mul_eigenvalues₀_last_le_diagonal_mul_mul_diagonal hB hc hd hC

/-- Every sorted eigenvalue of a real symmetric positive-semidefinite matrix equals the
corresponding singular value. -/
theorem symmetric_posSemidef_eigenvalues₀_eq_singularValue {K : ℕ}
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.PosSemidef) (k : Fin (Fintype.card (Fin K))) :
    hB.isHermitian.eigenvalues₀ k = B.singularValue k.1 := by
  let A := B.toEuclideanLin
  have hT : A.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) = Fintype.card (Fin K) :=
    finrank_euclideanSpace
  let e := hT.eigenvectorBasis hn
  have he : ∀ i : Fin (Fintype.card (Fin K)),
      (LinearMap.adjoint A ∘ₗ A) (e i) = (hB.isHermitian.eigenvalues₀ i ^ 2) • e i := by
    intro i
    rw [LinearMap.IsSymmetric.adjoint_eq hT, LinearMap.comp_apply]
    have hAi : A (e i) = hB.isHermitian.eigenvalues₀ i • e i :=
      hT.apply_eigenvectorBasis hn i
    rw [hAi, map_smul, hAi, smul_smul, ← sq]
  have hanti : Antitone (fun i : Fin (Fintype.card (Fin K)) ↦
      hB.isHermitian.eigenvalues₀ i ^ 2) := fun i j hij ↦
    pow_le_pow_left₀ (Matrix.PosSemidef.eigenvalues₀_nonneg hB j)
      (hB.isHermitian.eigenvalues₀_antitone hij) 2
  have hsq := A.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hanti he k
  rw [← Matrix.singularValue_def] at hsq
  exact (sq_eq_sq₀ (Matrix.PosSemidef.eigenvalues₀_nonneg hB k)
    (B.singularValue_nonneg k.1)).mp hsq.symm

/-- For a real symmetric positive-semidefinite matrix of size `K ≥ 1`, its smallest eigenvalue
equals its `(K - 1)`-th singular value. -/
theorem symmetric_posSemidef_smallestEigenvalue_eq_singularValue {K : ℕ} (hK : 1 ≤ K)
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.PosSemidef) :
    hB.isHermitian.eigenvalues₀
        ⟨K - 1, (Fintype.card_fin K).symm ▸ Nat.sub_lt hK Nat.one_pos⟩ =
      B.singularValue (K - 1) :=
  symmetric_posSemidef_eigenvalues₀_eq_singularValue hB
    ⟨K - 1, (Fintype.card_fin K).symm ▸ Nat.sub_lt hK Nat.one_pos⟩

/-- Singular-value form of the congruence lower bound: if `B.PosSemidef` and `c ≤ |d j|`
for all `j` (`0 ≤ c`), then `c ^ 2 * σ_{K-1}(B) ≤ σ_{K-1}(diag(d) * B * diag(d))`. -/
theorem congruence_min_singularValue_lower_bound {K : ℕ} (hK : 1 ≤ K)
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.PosSemidef) {d : Fin K → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hd : ∀ j, c ≤ |d j|) :
    c ^ 2 * B.singularValue (K - 1) ≤
      (Matrix.diagonal d * B * Matrix.diagonal d).singularValue (K - 1) := by
  have hC : (Matrix.diagonal d * B * Matrix.diagonal d).PosSemidef :=
    Matrix.PosSemidef.diagonal_mul_mul_diagonal hB d
  rw [← symmetric_posSemidef_smallestEigenvalue_eq_singularValue hK hB,
    ← symmetric_posSemidef_smallestEigenvalue_eq_singularValue hK hC]
  exact congruence_min_eigenvalue_lower_bound hK hB hc hd hC

/-- Spectral gap helper for rank-`(K - 1)` positive-semidefinite matrices (`2 ≤ K`):
`0 < B.singularValue (K - 2)` and `B.singularValue (K - 2) ≤ λ_k(B) - λ_{K-1}(B)` for all
`k < K - 1`. -/
theorem smallestEigenvalue_gap_of_rank_eq_sub_one {K : ℕ} (hK : 2 ≤ K)
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.PosSemidef) (hrank : B.rank = K - 1) :
    0 < B.singularValue (K - 2) ∧
      ∀ k : Fin (Fintype.card (Fin K)), k.1 < K - 1 →
        B.singularValue (K - 2) ≤
          hB.isHermitian.eigenvalues₀ k -
            hB.isHermitian.eigenvalues₀
              ⟨K - 1, (Fintype.card_fin K).symm ▸ Nat.sub_lt (by omega) Nat.one_pos⟩ := by
  refine ⟨Matrix.singularValue_pos_of_lt_rank (by rw [hrank]; omega), fun k hk ↦ ?_⟩
  have hlast_zero :
      hB.isHermitian.eigenvalues₀
        ⟨K - 1, (Fintype.card_fin K).symm ▸ Nat.sub_lt (by omega) Nat.one_pos⟩ = 0 := by
    rw [symmetric_posSemidef_smallestEigenvalue_eq_singularValue (by omega) hB,
      Matrix.singularValue_eq_zero_of_rank_le (by omega)]
  let k2 : Fin (Fintype.card (Fin K)) :=
    ⟨K - 2, (Fintype.card_fin K).symm ▸ by omega⟩
  have hprev_le : hB.isHermitian.eigenvalues₀ k2 ≤ hB.isHermitian.eigenvalues₀ k :=
    hB.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
  rw [symmetric_posSemidef_eigenvalues₀_eq_singularValue hB k2] at hprev_le
  change B.singularValue (K - 2) ≤ hB.isHermitian.eigenvalues₀ k at hprev_le
  linarith

/-- Davis--Kahan minimal eigenvector perturbation bound: for real symmetric matrices
`B, Bhat : Matrix (Fin K) (Fin K) ℝ` (`1 ≤ K`) with unit bottom eigenvectors `u, uhat`, if
`0 < δ` bounds `λ_k(B) - λ_{K-1}(B)` from below for all `k < K - 1`, then there is a sign
`s ∈ {±1}` such that `‖s • uhat - u‖ ≤ 2 * √2 * Matrix.spectralNorm (Bhat - B) / δ`. -/
theorem davisKahan_minEigenvector_bound {K : ℕ} (hK : 1 ≤ K)
    {B Bhat : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsHermitian) (hBhat : Bhat.IsHermitian)
    {u uhat : EuclideanSpace ℝ (Fin K)} (hu : ‖u‖ = 1) (huhat : ‖uhat‖ = 1)
    (hBu : B.toEuclideanLin u =
      hB.eigenvalues₀ ⟨K - 1, (Fintype.card_fin K).symm ▸ Nat.sub_lt hK Nat.one_pos⟩ • u)
    (hBhatu : Bhat.toEuclideanLin uhat =
      hBhat.eigenvalues₀ ⟨K - 1, (Fintype.card_fin K).symm ▸ Nat.sub_lt hK Nat.one_pos⟩ • uhat)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ k : Fin (Fintype.card (Fin K)), k.1 < K - 1 →
      δ ≤ hB.eigenvalues₀ k -
        hB.eigenvalues₀ ⟨K - 1, (Fintype.card_fin K).symm ▸ Nat.sub_lt hK Nat.one_pos⟩) :
    ∃ s : ℝ, |s| = 1 ∧
      ‖s • uhat - u‖ ≤ 2 * Real.sqrt 2 * Matrix.spectralNorm (Bhat - B) / δ := by
  let j : Fin (Fintype.card (Fin K)) :=
    ⟨K - 1, (Fintype.card_fin K).symm ▸ Nat.sub_lt hK Nat.one_pos⟩
  have hgap' : ∀ k : Fin (Fintype.card (Fin K)), k ≠ j →
      δ ≤ |(Matrix.isSymmetric_toEuclideanLin_iff.mpr hB).eigenvalues finrank_euclideanSpace j -
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB).eigenvalues finrank_euclideanSpace k| := by
    intro k hkj
    have hklt : k.1 < K - 1 := by
      have hne : k.1 ≠ K - 1 := fun h ↦ hkj (Fin.ext h)
      have hkcard : k.1 < K := by simpa only [Fintype.card_fin] using k.isLt
      omega
    have hk := hgap k hklt
    change δ ≤ |hB.eigenvalues₀ j - hB.eigenvalues₀ k|
    have hnonpos : hB.eigenvalues₀ j - hB.eigenvalues₀ k ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos]
    linarith
  obtain ⟨s, hsnorm, hsle⟩ :=
    LinearMap.IsSymmetric.exists_norm_eq_one_and_norm_smul_sub_eigenvector_le
      (hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB)
      (hB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hBhat)
      (hn := finrank_euclideanSpace) (j := j) hu huhat hBu hBhatu hδ hgap'
  refine ⟨s, by simpa only [Real.norm_eq_abs] using hsnorm, ?_⟩
  simpa only [← map_sub, ← Matrix.spectralNorm_def] using hsle

/-- Finite-`M` asymptotic Davis--Kahan corollary: almost surely, every unit
bottom eigenvector of `empiricalStochasticGram ξ X V M ω` aligns with the unit bottom eigenvector
`u` of `populationGramMatrix P ξ (X 0) (V 0)` up to a sign `s ∈ {±1}` as `M → ∞`. -/
theorem davisKahan_empiricalStochasticGram_asymptotic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L N d K : ℕ} (hK : 1 ≤ K)
    (ξ : Fin K → ℝ → ℝ)
    (X V : ℕ → Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·)
      fun m ω ↦ singleTrialGramMatrix ξ (X m ω) (V m ω)))
    (hident : ∀ m, IdentDistrib (fun ω ↦ singleTrialGramMatrix ξ (X m ω) (V m ω))
      (fun ω ↦ singleTrialGramMatrix ξ (X 0 ω) (V 0 ω)) P P)
    (hint : ∀ k₁ k₂, Integrable (fun ω ↦ singleTrialGramMatrix ξ (X 0 ω) (V 0 ω) k₁ k₂) P)
    {u : EuclideanSpace ℝ (Fin K)} (hu : ‖u‖ = 1)
    (hBu : (populationGramMatrix P ξ (X 0) (V 0)).toEuclideanLin u =
      (populationGramMatrix_posSemidef P ξ (X 0) (V 0) hint).isHermitian.eigenvalues₀
        ⟨K - 1, (Fintype.card_fin K).symm ▸ Nat.sub_lt hK Nat.one_pos⟩ • u)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ k : Fin (Fintype.card (Fin K)), k.1 < K - 1 →
      δ ≤ (populationGramMatrix_posSemidef P ξ (X 0) (V 0) hint).isHermitian.eigenvalues₀ k -
        (populationGramMatrix_posSemidef P ξ (X 0) (V 0) hint).isHermitian.eigenvalues₀
          ⟨K - 1, (Fintype.card_fin K).symm ▸ Nat.sub_lt hK Nat.one_pos⟩) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ uhat : EuclideanSpace ℝ (Fin K),
      ‖uhat‖ = 1 →
      (empiricalStochasticGram ξ X V M ω).toEuclideanLin uhat =
        (empiricalStochasticGram_posSemidef ξ X V M ω).isHermitian.eigenvalues₀
          ⟨K - 1, (Fintype.card_fin K).symm ▸ Nat.sub_lt hK Nat.one_pos⟩ • uhat →
      ∃ s : ℝ, |s| = 1 ∧ ‖s • uhat - u‖ < ε := by
  set B := populationGramMatrix P ξ (X 0) (V 0)
  have hB : B.IsHermitian := (populationGramMatrix_posSemidef P ξ (X 0) (V 0) hint).isHermitian
  filter_upwards [proposition2_slln ξ X V hindep hident hint] with ω ⟨_, hspec, _⟩
  intro ε hε
  have hbound : Tendsto (fun M ↦ 2 * Real.sqrt 2 *
      Matrix.spectralNorm (empiricalStochasticGram ξ X V M ω - B) / δ) atTop (𝓝 0) := by
    have h := (hspec.const_mul (2 * Real.sqrt 2)).div_const δ
    simpa only [mul_zero, zero_div] using h
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hbound.eventually (Iio_mem_nhds hε))
  refine ⟨M₀, fun M hM uhat huhat hBhatu ↦ ?_⟩
  have hBhat := (empiricalStochasticGram_posSemidef ξ X V M ω).isHermitian
  obtain ⟨s, hs, hle⟩ := davisKahan_minEigenvector_bound hK hB hBhat hu huhat hBu hBhatu hδ hgap
  exact ⟨s, hs, hle.trans_lt (hM₀ M hM)⟩

end CongruenceAndDavisKahan

/-! ### 4. Exploration Distance Measure, Zero Columns, and 1-Sparse Identifiability -/

section ExplorationAndSparsity

/-- Pairwise exploration distance measure $\rho$ on $\mathbb{R}$:
$\rho = \frac{1}{L N^2} \sum_{\ell, i, j} \mathbb{E}_P[\delta_{\|\mathbf{x}_j(t_\ell) -
\mathbf{x}_i(t_\ell)\|}]$. -/
noncomputable def explorationDistanceMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L N d : ℕ} (X₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) : Measure ℝ :=
  ((L * N ^ 2 : ℝ≥0∞))⁻¹ • ∑ l : Fin L, ∑ i : Fin N, ∑ j : Fin N,
    Measure.map (fun ω ↦ ‖X₀ ω l j - X₀ ω l i‖) P

lemma explorationDistanceMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L N d : ℕ} (X₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    explorationDistanceMeasure P X₀ =
      ((L * N ^ 2 : ℝ≥0∞))⁻¹ • ∑ l : Fin L, ∑ i : Fin N, ∑ j : Fin N,
        Measure.map (fun ω ↦ ‖X₀ ω l j - X₀ ω l i‖) P := by
  rfl

@[simp, grind =]
lemma explorationDistanceMeasure_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L N d : ℕ} (X₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (s : Set ℝ) :
    explorationDistanceMeasure P X₀ s =
      ((L * N ^ 2 : ℝ≥0∞))⁻¹ * ∑ l : Fin L, ∑ i : Fin N, ∑ j : Fin N,
        Measure.map (fun ω ↦ ‖X₀ ω l j - X₀ ω l i‖) P s := by
  simp [explorationDistanceMeasure_def]

/-- When `0 < L`, `0 < N`, `P` is a probability measure, and every pairwise distance map is
a.e.-measurable, `explorationDistanceMeasure P X₀` is a probability measure on `ℝ`. -/
theorem explorationDistanceMeasure_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L N d : ℕ} (hL : 0 < L) (hN : 0 < N)
    (X₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (hmeas : ∀ l i j, AEMeasurable (fun ω ↦ ‖X₀ ω l j - X₀ ω l i‖) P) :
    IsProbabilityMeasure (explorationDistanceMeasure P X₀) := by
  refine ⟨?_⟩
  rw [explorationDistanceMeasure_apply]
  have hmap_univ : ∀ l i j,
      Measure.map (fun ω ↦ ‖X₀ ω l j - X₀ ω l i‖) P Set.univ = 1 := fun l i j ↦ by
    rw [Measure.map_apply_of_aemeasurable (hmeas l i j) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  simp_rw [hmap_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  rw [show (L : ℝ≥0∞) * (N : ℝ≥0∞) ^ 2 = (L : ℝ≥0∞) * ((N : ℝ≥0∞) * (N : ℝ≥0∞)) by ring]
  have hne0 : (L : ℝ≥0∞) * ((N : ℝ≥0∞) * (N : ℝ≥0∞)) ≠ 0 := by
    refine mul_ne_zero (Nat.cast_ne_zero.mpr hL.ne')
      (mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (Nat.cast_ne_zero.mpr hN.ne'))
  have hnetop : (L : ℝ≥0∞) * ((N : ℝ≥0∞) * (N : ℝ≥0∞)) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top L)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (ENNReal.natCast_ne_top N))
  exact ENNReal.inv_mul_cancel hne0 hnetop

private lemma ae_basis_eq_zero_of_ae_explorationDistanceMeasure_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {L N d : ℕ} (hL : 0 < L) (hN : 0 < N)
    (X₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (hmeas : ∀ l i j, AEMeasurable (fun ω ↦ ‖X₀ ω l j - X₀ ω l i‖) P)
    {f : ℝ → ℝ} (hzero : ∀ᵐ r ∂(explorationDistanceMeasure P X₀), f r = 0) :
    ∀ᵐ ω ∂P, ∀ l i j, f ‖X₀ ω l j - X₀ ω l i‖ = 0 := by
  obtain ⟨s, hs_sub, hs_meas, hs_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hzero)
  rw [explorationDistanceMeasure_apply] at hs_null
  have hLN0 : (L : ℝ≥0∞) * (N : ℝ≥0∞) ^ 2 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hL.ne')
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne'))
  have hLNtop : (L : ℝ≥0∞) * (N : ℝ≥0∞) ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top L)
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top N))
  have hsum_zero : ∑ l : Fin L, ∑ i : Fin N, ∑ j : Fin N,
      Measure.map (fun ω ↦ ‖X₀ ω l j - X₀ ω l i‖) P s = 0 := by
    have hmul := congrArg (((L : ℝ≥0∞) * (N : ℝ≥0∞) ^ 2) * ·) hs_null
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hLN0 hLNtop, one_mul, mul_zero] at hmul
  have hae_each : ∀ l i j, ∀ᵐ ω ∂P, f ‖X₀ ω l j - X₀ ω l i‖ = 0 := fun l i j ↦ by
    have hmap_zero : Measure.map (fun ω ↦ ‖X₀ ω l j - X₀ ω l i‖) P s = 0 := by
      have hl := (Finset.sum_eq_zero_iff.mp hsum_zero) l (Finset.mem_univ l)
      have hi := (Finset.sum_eq_zero_iff.mp hl) i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff.mp hi) j (Finset.mem_univ j)
    rw [Measure.map_apply_of_aemeasurable (hmeas l i j) hs_meas] at hmap_zero
    rw [ae_iff]
    exact measure_mono_null (fun ω hω ↦ hs_sub hω) hmap_zero
  rw [ae_all_iff]
  intro l
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  exact hae_each l i

/-- Zero-column theorem: if `ξ k = 0` almost everywhere with respect to
`explorationDistanceMeasure P X₀` (for `0 < L`, `0 < N`, and measurable pairwise distances), then
column `k` (and row `k`) of `populationGramMatrix P ξ X₀ V₀` vanishes identically, so
`rank ≤ K - 1` (`1 ≤ K`). -/
theorem populationGramMatrix_col_eq_zero_of_ae_explorationDistanceMeasure_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L N d K : ℕ}
    (hL : 0 < L) (hN : 0 < N) (ξ : Fin K → ℝ → ℝ)
    (X₀ V₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (hmeas : ∀ l i j, AEMeasurable (fun ω ↦ ‖X₀ ω l j - X₀ ω l i‖) P)
    {k : Fin K} (hzero : ∀ᵐ r ∂(explorationDistanceMeasure P X₀), ξ k r = 0) :
    (populationGramMatrix P ξ X₀ V₀).col k = 0 ∧
    (populationGramMatrix P ξ X₀ V₀).row k = 0 ∧
    (populationGramMatrix P ξ X₀ V₀).rank ≤ K - 1 := by
  have hae := ae_basis_eq_zero_of_ae_explorationDistanceMeasure_zero hL hN X₀ hmeas hzero
  have hcol : (populationGramMatrix P ξ X₀ V₀).col k = 0 := by
    ext k'
    rw [Matrix.col_apply, Pi.zero_apply, populationGramMatrix_apply]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with ω hω
    change singleTrialGramMatrix ξ (X₀ ω) (V₀ ω) k' k = 0
    rw [singleTrialGramMatrix_apply_eq_sum_inner]
    simp only [hω, mul_zero, zero_mul, Finset.sum_const_zero]
  have hrow : (populationGramMatrix P ξ X₀ V₀).row k = 0 := by
    ext k'
    rw [Matrix.row_apply, Pi.zero_apply]
    have hsymm := (populationGramMatrix_isSymm P ξ X₀ V₀).eq
    have hkk' : populationGramMatrix P ξ X₀ V₀ k k' =
        (populationGramMatrix P ξ X₀ V₀)ᵀ k k' := by
      rw [hsymm]
    rw [hkk', Matrix.transpose_apply]
    exact congrFun hcol k'
  refine ⟨hcol, hrow, ?_⟩
  have hmul : populationGramMatrix P ξ X₀ V₀ *ᵥ Pi.single k 1 = 0 := by
    ext k'
    rw [Matrix.mulVec_single_one, Pi.zero_apply]
    exact congrFun hcol k'
  exact rank_le_sub_one_of_mulVec_eq_zero (by simp) hmul

/-- Support-disjointness zero-column theorem: if `Function.support (ξ k)` is disjoint from
`(explorationDistanceMeasure P X₀).support`, then column `k` and row `k` of `populationGramMatrix`
vanish and `rank ≤ K - 1`. -/
theorem populationGramMatrix_col_eq_zero_of_disjoint_support
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L N d K : ℕ}
    (hL : 0 < L) (hN : 0 < N) (ξ : Fin K → ℝ → ℝ)
    (X₀ V₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (hmeas : ∀ l i j, AEMeasurable (fun ω ↦ ‖X₀ ω l j - X₀ ω l i‖) P)
    {k : Fin K}
    (hsupp : Disjoint (Function.support (ξ k)) (explorationDistanceMeasure P X₀).support) :
    (populationGramMatrix P ξ X₀ V₀).col k = 0 ∧
    (populationGramMatrix P ξ X₀ V₀).row k = 0 ∧
    (populationGramMatrix P ξ X₀ V₀).rank ≤ K - 1 := by
  refine populationGramMatrix_col_eq_zero_of_ae_explorationDistanceMeasure_zero
    hL hN ξ X₀ V₀ hmeas ?_
  filter_upwards [Measure.support_mem_ae] with r hr
  exact Function.notMem_support.mp (Set.disjoint_right.mp hsupp hr)

/-- If two distinct columns of `B : Matrix (Fin K) (Fin K) ℝ` vanish, then `B.rank ≤ K - 2`
(in particular `B.rank < K - 1` when `2 ≤ K`), giving essential ill-posedness. -/
theorem rank_le_sub_two_of_two_cols_eq_zero {K : ℕ} {B : Matrix (Fin K) (Fin K) ℝ}
    {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂) (h₁ : B.col k₁ = 0) (h₂ : B.col k₂ = 0) :
    B.rank ≤ K - 2 := by
  have hker₁ : Pi.single k₁ (1 : ℝ) ∈ LinearMap.ker B.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    exact h₁
  have hker₂ : Pi.single k₂ (1 : ℝ) ∈ LinearMap.ker B.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    exact h₂
  have hli : LinearIndependent ℝ
      (![⟨Pi.single k₁ (1 : ℝ), hker₁⟩, ⟨Pi.single k₂ (1 : ℝ), hker₂⟩] :
        Fin 2 → LinearMap.ker B.mulVecLin) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg0 : g 0 • Pi.single k₁ (1 : ℝ) + g 1 • Pi.single k₂ (1 : ℝ) = 0 := by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Submodule.coe_add, SetLike.val_smul, ZeroMemClass.coe_zero] using
        congrArg Subtype.val hg
    have hk₁ : g 0 = 0 := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
        Pi.single_eq_of_ne hne, mul_zero, add_zero, Pi.zero_apply] using congrFun hg0 k₁
    have hk₂ : g 1 = 0 := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
        Pi.single_eq_of_ne hne.symm, mul_zero, zero_add, Pi.zero_apply] using congrFun hg0 k₂
    fin_cases i <;> assumption
  have hcard : 2 ≤ Module.finrank ℝ (LinearMap.ker B.mulVecLin) := by
    simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank
  have hdim := B.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  omega

/-- 1-sparse identifiability criterion: if a nonzero 1-sparse coefficient vector
`c_true = c_true k₀ • Pi.single k₀ 1` lies in `ker B`, then `B.rank = K - 1` if and only if `k₀`
is the unique zero column of `B` and the remaining `K - 1` columns `B.col (skipIndex k₀ j)` are
linearly independent. -/
theorem rank_eq_sub_one_iff_oneSparse {K : ℕ} {B : Matrix (Fin K) (Fin K) ℝ}
    {k₀ : Fin K} {c_true : Fin K → ℝ}
    (hc_sparse : c_true = c_true k₀ • Pi.single k₀ 1) (hc_ne : c_true k₀ ≠ 0)
    (hBc : B *ᵥ c_true = 0) :
    B.rank = K - 1 ↔
      (∀ k : Fin K, B.col k = 0 ↔ k = k₀) ∧
      LinearIndependent ℝ (fun j : Fin (K - 1) ↦ B.col (skipIndex k₀ j)) := by
  have hcol₀ : B.col k₀ = 0 := by
    have h1 : B *ᵥ (c_true k₀ • Pi.single k₀ 1) = 0 := hc_sparse ▸ hBc
    rw [Matrix.mulVec_smul, Matrix.mulVec_single_one, smul_eq_zero] at h1
    exact h1.resolve_left hc_ne
  have hspan_eq : Submodule.span ℝ (Set.range (fun j : Fin (K - 1) ↦ B.col (skipIndex k₀ j))) =
      Submodule.span ℝ (Set.range B.col) := by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      exact ⟨skipIndex k₀ j, rfl⟩
    · rintro _ ⟨k, rfl⟩
      by_cases hkk : k = k₀
      · subst hkk
        rw [hcol₀]
        exact Submodule.zero_mem _
      · obtain ⟨j, hj⟩ := exists_skipIndex_eq_of_ne hkk
        exact Submodule.subset_span ⟨j, hj ▸ rfl⟩
  have hrank_eq : B.rank =
      Module.finrank ℝ (Submodule.span ℝ
        (Set.range (fun j : Fin (K - 1) ↦ B.col (skipIndex k₀ j)))) := by
    rw [Matrix.rank_eq_finrank_span_cols, hspan_eq]
  constructor
  · intro hrank
    have hli : LinearIndependent ℝ (fun j : Fin (K - 1) ↦ B.col (skipIndex k₀ j)) := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← hrank_eq, hrank,
        Fintype.card_fin]
    refine ⟨fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ hk ▸ hcol₀⟩, hli⟩
    by_contra hkk
    have hrank_le := rank_le_sub_two_of_two_cols_eq_zero hkk hk hcol₀
    have hpos : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ k₀)
    omega
  · rintro ⟨_, hli⟩
    rw [hrank_eq, ← Set.finrank, ← linearIndependent_iff_card_eq_finrank_span.mp hli,
      Fintype.card_fin]

end ExplorationAndSparsity

/-! ### 5. Compiling Counterexamples for Sign, Rank-Deficiency, and Congruence -/

section ErrataDisproofs

/-- Population Gram matrix variant with reversed position difference $\mathbf{r}_{ij} =
\mathbf{x}_i - \mathbf{x}_j$ inside $\langle \dot{\mathbf{x}}_i - \mathbf{r}_{ij},
\dot{\mathbf{x}}_i - \mathbf{r}_{ij'} \rangle$. -/
noncomputable def sourcePrintedPopulationGramMatrix {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (X₀ V₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k₁ k₂ ↦ ∫ ω, ((L * N : ℝ))⁻¹ *
    ∑ l : Fin L, ∑ i : Fin N, ∑ j : Fin N, ∑ j' : Fin N,
      ξ k₁ ‖X₀ ω l j - X₀ ω l i‖ * ξ k₂ ‖X₀ ω l j' - X₀ ω l i‖ *
        ⟪V₀ ω l i - (X₀ ω l i - X₀ ω l j),
          V₀ ω l i - (X₀ ω l i - X₀ ω l j')⟫_ℝ ∂P

lemma sourcePrintedPopulationGramMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (X₀ V₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    sourcePrintedPopulationGramMatrix P ξ X₀ V₀ =
      Matrix.of fun k₁ k₂ ↦ ∫ ω, ((L * N : ℝ))⁻¹ *
        ∑ l : Fin L, ∑ i : Fin N, ∑ j : Fin N, ∑ j' : Fin N,
          ξ k₁ ‖X₀ ω l j - X₀ ω l i‖ * ξ k₂ ‖X₀ ω l j' - X₀ ω l i‖ *
            ⟪V₀ ω l i - (X₀ ω l i - X₀ ω l j),
              V₀ ω l i - (X₀ ω l i - X₀ ω l j')⟫_ℝ ∂P := by
  rfl

@[simp, grind =]
lemma sourcePrintedPopulationGramMatrix_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (X₀ V₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (k₁ k₂ : Fin K) :
    sourcePrintedPopulationGramMatrix P ξ X₀ V₀ k₁ k₂ =
      ∫ ω, ((L * N : ℝ))⁻¹ *
        ∑ l : Fin L, ∑ i : Fin N, ∑ j : Fin N, ∑ j' : Fin N,
          ξ k₁ ‖X₀ ω l j - X₀ ω l i‖ * ξ k₂ ‖X₀ ω l j' - X₀ ω l i‖ *
            ⟪V₀ ω l i - (X₀ ω l i - X₀ ω l j),
              V₀ ω l i - (X₀ ω l i - X₀ ω l j')⟫_ℝ ∂P := by
  rfl

private noncomputable def e1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![r]

private lemma e1_sub (a b : ℝ) : e1 a - e1 b = e1 (a - b) := by
  ext k; fin_cases k; simp [e1]

private lemma e1_smul (c a : ℝ) : c • e1 a = e1 (c * a) := by
  ext k; fin_cases k; simp [e1]

private lemma norm_e1 (a : ℝ) : ‖e1 a‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [e1, Real.sqrt_sq_eq_abs]

private lemma inner_e1 (a b : ℝ) : ⟪e1 a, e1 b⟫_ℝ = a * b := by
  simp [e1, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private lemma e1_totalKernelWeight {N : ℕ} (φ : ℝ → ℝ) (x : Fin N → ℝ) (i : Fin N) :
    totalKernelWeight φ (fun j ↦ e1 (x j)) i = ∑ j : Fin N, φ |x j - x i| := by
  simp [totalKernelWeight_apply, e1_sub, norm_e1]

private lemma e1_motschTadmorRhs_eq {N : ℕ} (φ : ℝ → ℝ) (x : Fin N → ℝ) (i : Fin N) (v : ℝ)
    (hv : v = ∑ j : Fin N, (φ |x j - x i| / ∑ r : Fin N, φ |x r - x i|) * (x j - x i)) :
    e1 v = motschTadmorRhs φ (fun j ↦ e1 (x j)) i := by
  rw [hv, motschTadmorRhs_apply]
  simp_rw [asymmetricInfluence_apply, e1_totalKernelWeight, e1_sub, norm_e1, e1_smul]
  suffices h : ∀ (f : Fin N → ℝ), e1 (∑ j : Fin N, f j) = ∑ j : Fin N, e1 (f j) from h _
  intro f
  ext k
  fin_cases k
  simp [e1, ofLp_sum_eq]

private lemma not_similar_of_trace_ne {K : ℕ} {A B : Matrix (Fin K) (Fin K) ℝ}
    (hne : A.trace ≠ B.trace) :
    ¬ ∃ P_sim : Matrix (Fin K) (Fin K) ℝ, IsUnit P_sim ∧ A = P_sim * B * P_sim⁻¹ := by
  rintro ⟨P_sim, hP, heq⟩
  have hdet : IsUnit P_sim.det := (Matrix.isUnit_iff_isUnit_det P_sim).mp hP
  exact hne (by rw [heq, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul P_sim hdet, Matrix.one_mul])

private lemma diag_two_inv (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, hb]

private lemma posDef_fin_two {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hsymm : B.IsSymm) (hpos : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < star v ⬝ᵥ (B *ᵥ v)) :
    B.PosDef :=
  Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by simpa [Matrix.isHermitian_iff_isSymm] using hsymm, hpos⟩

/-- Counterexample to the reversed relative-position sign inside the population Gram matrix: along
an exact 2-agent Motsch--Tadmor configuration (`φ ≡ 1`, `c = ![1]`), `populationGramMatrix` vanishes
and annihilates `c`, whereas `sourcePrintedPopulationGramMatrix` (using `v_i - (x_i - x_j)`) is
strictly positive definite and fails to annihilate `c`. -/
theorem erratum_prop2_wrong_sign_disproof :
    let P : Measure Unit := Measure.dirac ()
    let ξ : Fin 1 → ℝ → ℝ := ![fun _ ↦ 1]
    let c : Fin 1 → ℝ := ![1]
    let X₀ : Unit → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]]
    let V₀ : Unit → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
    (∀ i : Fin 2,
      totalKernelWeight (fun r ↦ ∑ k : Fin 1, c k * ξ k r) (X₀ () 0) i ≠ 0 ∧
      V₀ () 0 i = motschTadmorRhs (fun r ↦ ∑ k : Fin 1, c k * ξ k r) (X₀ () 0) i) ∧
    populationGramMatrix P ξ X₀ V₀ *ᵥ c = 0 ∧
    (sourcePrintedPopulationGramMatrix P ξ X₀ V₀).PosDef ∧
    sourcePrintedPopulationGramMatrix P ξ X₀ V₀ *ᵥ c ≠ 0 := by
  dsimp only
  let P : Measure Unit := Measure.dirac ()
  let ξ : Fin 1 → ℝ → ℝ := ![fun _ ↦ 1]
  let c : Fin 1 → ℝ := ![1]
  let x1 : Fin 2 → ℝ := ![0, 2]
  let v1 : Fin 2 → ℝ := ![1, -1]
  let X₀ : Unit → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]]
  let V₀ : Unit → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
  have hXall : X₀ = fun _ _ j ↦ e1 (x1 j) := by ext _ _ j α; fin_cases j <;> rfl
  have hVall : V₀ = fun _ _ j ↦ e1 (v1 j) := by ext _ _ j α; fin_cases j <;> rfl
  have hode : ∀ i : Fin 2,
      totalKernelWeight (fun r ↦ ∑ k : Fin 1, c k * ξ k r) (X₀ () 0) i ≠ 0 ∧
      V₀ () 0 i = motschTadmorRhs (fun r ↦ ∑ k : Fin 1, c k * ξ k r) (X₀ () 0) i := by
    intro i; rw [hXall, hVall]
    refine ⟨by rw [e1_totalKernelWeight]; fin_cases i <;> norm_num [ξ, c, x1], ?_⟩
    refine e1_motschTadmorRhs_eq _ x1 i (v1 i) ?_; fin_cases i <;> norm_num [ξ, c, x1, v1]
  have hrep : populationGramMatrix P ξ X₀ V₀ *ᵥ c = 0 := by
    rw [hXall, hVall]; ext k; fin_cases k
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_one,
      populationGramMatrix_apply, P, integral_dirac, singleTrialGramMatrix_apply_eq_sum_inner,
      Nat.cast_one, Nat.cast_ofNat, one_mul, Fin.sum_univ_two, Fin.isValue, ξ, c, e1_sub,
      inner_e1, x1, v1]
    norm_num
  have hprinted_val : sourcePrintedPopulationGramMatrix P ξ X₀ V₀ =
      Matrix.of fun _ _ ↦ (16 : ℝ) := by
    rw [hXall, hVall]; ext k₁ k₂; fin_cases k₁; fin_cases k₂
    simp only [sourcePrintedPopulationGramMatrix_apply, P, integral_dirac, Matrix.of_apply,
      Nat.cast_one, Nat.cast_ofNat, one_mul, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue,
      ξ, e1_sub, inner_e1, x1, v1]
    norm_num
  have hposdef : (sourcePrintedPopulationGramMatrix P ξ X₀ V₀).PosDef := by
    rw [hprinted_val, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i; fin_cases j; rfl
    · have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_one, Matrix.of_apply]
      nlinarith [mul_self_pos.mpr hv0]
  have hmul_ne : sourcePrintedPopulationGramMatrix P ξ X₀ V₀ *ᵥ c ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 0; rw [hprinted_val] at h00; simp [c, Matrix.mulVec, dotProduct] at h00
  exact ⟨hode, hrep, hposdef, hmul_ne⟩

/-- Counterexample showing outside-support rank deficiency and loss of identifiability: on a
2-agent configuration with exploration distances `{0, 2}`, a continuous basis function `ξ 2`
supported on `(1/2, 3/2)` outside `supp(ρ) = {0, 2}` produces a zero column in
`B = populationGramMatrix`, so together with `c_true = ![1, 1, 0]` one obtains `B.rank = 1 < 3 - 1`
and two linearly independent null vectors (`¬ ∃ α, c_alt = α • c_true`). -/
theorem erratum_prop2_rank_lt_sub_one_ill_posed :
    let P : Measure Unit := Measure.dirac ()
    let ξ : Fin 3 → ℝ → ℝ := ![fun _ ↦ 1, fun r ↦ r, fun r ↦ max 0 (1 - 2 * |r - 1|)]
    let c_true : Fin 3 → ℝ := ![1, 1, 0]
    let c_alt : Fin 3 → ℝ := ![0, 0, 1]
    let X₀ : Unit → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]]
    let V₀ : Unit → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ ![WithLp.toLp 2 ![3 / 2], WithLp.toLp 2 ![-3 / 2]]
    let B := populationGramMatrix P ξ X₀ V₀
    (∀ i : Fin 2,
      totalKernelWeight (fun r ↦ ∑ k : Fin 3, c_true k * ξ k r) (X₀ () 0) i ≠ 0 ∧
      V₀ () 0 i = motschTadmorRhs (fun r ↦ ∑ k : Fin 3, c_true k * ξ k r) (X₀ () 0) i) ∧
    Disjoint (Function.support (ξ 2)) (explorationDistanceMeasure P X₀).support ∧
    B.col 2 = 0 ∧
    c_true ≠ 0 ∧ c_alt ≠ 0 ∧
    B *ᵥ c_true = 0 ∧ B *ᵥ c_alt = 0 ∧
    B.rank < 3 - 1 ∧
    ¬ ∃ α : ℝ, c_alt = α • c_true := by
  dsimp only
  let P : Measure Unit := Measure.dirac ()
  let ξ : Fin 3 → ℝ → ℝ := ![fun _ ↦ 1, fun r ↦ r, fun r ↦ max 0 (1 - 2 * |r - 1|)]
  let c_true : Fin 3 → ℝ := ![1, 1, 0]
  let c_alt : Fin 3 → ℝ := ![0, 0, 1]
  let x1 : Fin 2 → ℝ := ![0, 2]
  let v1 : Fin 2 → ℝ := ![3 / 2, -3 / 2]
  let X₀ : Unit → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]]
  let V₀ : Unit → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ ![WithLp.toLp 2 ![3 / 2], WithLp.toLp 2 ![-3 / 2]]
  let B := populationGramMatrix P ξ X₀ V₀
  have hXall : X₀ = fun _ _ j ↦ e1 (x1 j) := by ext _ _ j α; fin_cases j <;> rfl
  have hVall : V₀ = fun _ _ j ↦ e1 (v1 j) := by ext _ _ j α; fin_cases j <;> rfl
  have hode : ∀ i : Fin 2,
      totalKernelWeight (fun r ↦ ∑ k : Fin 3, c_true k * ξ k r) (X₀ () 0) i ≠ 0 ∧
      V₀ () 0 i = motschTadmorRhs (fun r ↦ ∑ k : Fin 3, c_true k * ξ k r) (X₀ () 0) i := by
    intro i; rw [hXall, hVall]
    refine ⟨by rw [e1_totalKernelWeight]; fin_cases i <;>
      norm_num [Fin.sum_univ_three, ξ, c_true, x1], ?_⟩
    refine e1_motschTadmorRhs_eq _ x1 i (v1 i) ?_
    fin_cases i <;> norm_num [Fin.sum_univ_three, ξ, c_true, x1, v1]
  have hsupp_sub : (explorationDistanceMeasure P X₀).support ⊆ ({0, 2} : Set ℝ) := by
    refine Measure.support_subset_of_isClosed (isClosed_singleton.union isClosed_singleton) ?_
    rw [mem_ae_iff, explorationDistanceMeasure_apply]
    have hmap_zero : ∀ l i j,
        Measure.map (fun ω ↦ ‖X₀ ω l j - X₀ ω l i‖) P ({0, 2} : Set ℝ)ᶜ = 0 := fun l i j ↦ by
      have hm : Measurable (fun ω : Unit ↦ ‖X₀ ω l j - X₀ ω l i‖) := measurable_of_finite _
      have hmc : MeasurableSet ({0, 2} : Set ℝ)ᶜ :=
        (isClosed_singleton.union isClosed_singleton).isOpen_compl.measurableSet
      rw [Measure.map_apply hm hmc]
      have hempty : (fun ω : Unit ↦ ‖X₀ ω l j - X₀ ω l i‖) ⁻¹' ({0, 2} : Set ℝ)ᶜ = ∅ := by
        ext ω; cases ω; fin_cases l; rw [hXall]
        fin_cases i <;> fin_cases j <;> simp [e1_sub, norm_e1, x1]
      rw [hempty, measure_empty]
    simp [hmap_zero]
  have hdisj : Disjoint (Function.support (ξ 2)) (explorationDistanceMeasure P X₀).support := by
    rw [Set.disjoint_right]; intro r hr; rcases hsupp_sub hr with rfl | rfl <;> norm_num [ξ]
  have hcol2 : B.col 2 = 0 :=
    (populationGramMatrix_col_eq_zero_of_disjoint_support (by decide) (by decide) ξ X₀ V₀
      (fun _ _ _ ↦ (measurable_of_finite _).aemeasurable) hdisj).1
  have hB_eq : B = Matrix.of ![![(1 : ℝ), -1, 0], ![-1, 1, 0], ![0, 0, 0]] := by
    dsimp only [B]; rw [hXall, hVall]
    ext k₁ k₂; fin_cases k₁ <;> fin_cases k₂ <;>
    · simp only [populationGramMatrix_apply, P, integral_dirac,
        singleTrialGramMatrix_apply_eq_sum_inner, Nat.cast_one, Nat.cast_ofNat, one_mul,
        Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, ξ, e1_sub, norm_e1, inner_e1, x1, v1,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have hc_true_ne : c_true ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [c_true] at h0
  have hc_alt_ne : c_alt ≠ 0 := fun h ↦ by have h2 := congrFun h 2; norm_num [c_alt] at h2
  have hBc_true : B *ᵥ c_true = 0 := by
    rw [hB_eq]; ext k; fin_cases k <;> simp [c_true, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hBc_alt : B *ᵥ c_alt = 0 := by
    have hc_eq : c_alt = Pi.single (2 : Fin 3) 1 := by ext i; fin_cases i <;> simp [c_alt]
    ext k; rw [hc_eq, Matrix.mulVec_single_one, Pi.zero_apply]; exact congrFun hcol2 k
  have hrank_lt : B.rank < 3 - 1 := by
    have hlin : LinearIndependent ℝ
        (![⟨c_true, LinearMap.mem_ker.mpr hBc_true⟩,
           ⟨c_alt, LinearMap.mem_ker.mpr hBc_alt⟩] : Fin 2 → LinearMap.ker B.mulVecLin) := by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have hg' : g 0 • c_true + g 1 • c_alt = 0 := by
        simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Submodule.coe_add, SetLike.val_smul, ZeroMemClass.coe_zero] using
          congrArg Subtype.val hg
      have h0 : g 0 = 0 := by simpa [c_true, c_alt] using congrFun hg' 0
      have h1 : g 1 = 0 := by simpa [c_true, c_alt] using congrFun hg' 2
      fin_cases i <;> assumption
    have hker : 2 ≤ Module.finrank ℝ (LinearMap.ker B.mulVecLin) := by
      simpa only [Fintype.card_fin] using hlin.fintype_card_le_finrank
    have hdim := B.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
    omega
  have hnot_smul : ¬ ∃ α : ℝ, c_alt = α • c_true := by
    rintro ⟨α, hα⟩; have h2 : (1 : ℝ) = 0 := by simpa [c_alt, c_true] using congrFun hα 2
    norm_num at h2
  exact ⟨hode, hdisj, hcol2, hc_true_ne, hc_alt_ne, hBc_true, hBc_alt, hrank_lt, hnot_smul⟩

/-- Counterexample separating diagonal congruence from similarity for piecewise-constant bases:
on a 3-agent Motsch--Tadmor system with kernel `φ(r) = 1 (r < 2), 2 (2 ≤ r)` and bases `ξ_pc`
vs `ξ_pw = φ · ξ_pc`, `B_pw = D * B_pc * D` and `B_pc = D⁻¹ * B_pw * D⁻¹` (`D = diag(1, 2)`) is
a diagonal congruence rather than a similarity: every similarity preserves trace, yet
`B_pc.trace ≠ B_pw.trace`. -/
theorem erratum_piecewise_const_similarity_disproof :
    let P : Measure Unit := Measure.dirac ()
    let φ : ℝ → ℝ := fun r ↦ if r < 2 then 1 else 2
    let ξ_pc : Fin 2 → ℝ → ℝ :=
      ![fun r ↦ if r < 2 then 1 else 0, fun r ↦ if 2 ≤ r then 1 else 0]
    let ξ_pw : Fin 2 → ℝ → ℝ := fun k r ↦ φ r * ξ_pc k r
    let X₀ : Unit → Fin 1 → Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1], WithLp.toLp 2 ![3]]
    let V₀ : Unit → Fin 1 → Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ ![WithLp.toLp 2 ![7 / 4], WithLp.toLp 2 ![3 / 4], WithLp.toLp 2 ![-2]]
    let B_pc := populationGramMatrix P ξ_pc X₀ V₀
    let B_pw := populationGramMatrix P ξ_pw X₀ V₀
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    (∀ i : Fin 3, totalKernelWeight φ (X₀ () 0) i ≠ 0 ∧
      V₀ () 0 i = motschTadmorRhs φ (X₀ () 0) i) ∧
    (∀ P_sim : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P_sim →
      (P_sim * B_pw * P_sim⁻¹).trace = B_pw.trace) ∧
    B_pw = D * B_pc * D ∧
    B_pc = D⁻¹ * B_pw * D⁻¹ ∧
    B_pc.trace ≠ B_pw.trace ∧
    ¬ ∃ P_sim : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P_sim ∧ B_pc = P_sim * B_pw * P_sim⁻¹ := by
  dsimp only
  let P : Measure Unit := Measure.dirac ()
  let φ : ℝ → ℝ := fun r ↦ if r < 2 then 1 else 2
  let ξ_pc : Fin 2 → ℝ → ℝ :=
    ![fun r ↦ if r < 2 then 1 else 0, fun r ↦ if 2 ≤ r then 1 else 0]
  let ξ_pw : Fin 2 → ℝ → ℝ := fun k r ↦ φ r * ξ_pc k r
  let x1 : Fin 3 → ℝ := ![0, 1, 3]
  let v1 : Fin 3 → ℝ := ![7 / 4, 3 / 4, -2]
  let X₀ : Unit → Fin 1 → Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1], WithLp.toLp 2 ![3]]
  let V₀ : Unit → Fin 1 → Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ ![WithLp.toLp 2 ![7 / 4], WithLp.toLp 2 ![3 / 4], WithLp.toLp 2 ![-2]]
  let B_pc := populationGramMatrix P ξ_pc X₀ V₀
  let B_pw := populationGramMatrix P ξ_pw X₀ V₀
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hXall : X₀ = fun _ _ j ↦ e1 (x1 j) := by ext _ _ j α; fin_cases j <;> rfl
  have hVall : V₀ = fun _ _ j ↦ e1 (v1 j) := by ext _ _ j α; fin_cases j <;> rfl
  have hode : ∀ i : Fin 3, totalKernelWeight φ (X₀ () 0) i ≠ 0 ∧
      V₀ () 0 i = motschTadmorRhs φ (X₀ () 0) i := by
    intro i; rw [hXall, hVall]
    refine ⟨by rw [e1_totalKernelWeight]; fin_cases i <;> norm_num [Fin.sum_univ_three, φ, x1], ?_⟩
    refine e1_motschTadmorRhs_eq φ x1 i (v1 i) ?_; fin_cases i <;>
      norm_num [Fin.sum_univ_three, φ, x1, v1]
  have hsim_trace : ∀ P_sim : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P_sim →
      (P_sim * B_pw * P_sim⁻¹).trace = B_pw.trace := fun P_sim hP ↦ by
    have hdet : IsUnit P_sim.det := (Matrix.isUnit_iff_isUnit_det P_sim).mp hP
    rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul P_sim hdet, Matrix.one_mul]
  have hBpc_eq : B_pc = Matrix.of ![![(11 / 2 : ℝ), -11 / 4], ![-11 / 4, 11 / 8]] := by
    dsimp only [B_pc]; rw [hXall, hVall]
    ext k₁ k₂; fin_cases k₁ <;> fin_cases k₂ <;>
    · simp only [populationGramMatrix_apply, P, integral_dirac,
        singleTrialGramMatrix_apply_eq_sum_inner, Nat.cast_one, Nat.cast_ofNat, one_mul,
        Fin.sum_univ_one, Fin.sum_univ_three, Fin.isValue, ξ_pc, e1_sub, norm_e1, inner_e1,
        x1, v1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
  have hBpw_eq : B_pw = Matrix.of ![![(11 / 2 : ℝ), -11 / 2], ![-11 / 2, 11 / 2]] := by
    dsimp only [B_pw]; rw [hXall, hVall]
    ext k₁ k₂; fin_cases k₁ <;> fin_cases k₂ <;>
    · simp only [populationGramMatrix_apply, P, integral_dirac,
        singleTrialGramMatrix_apply_eq_sum_inner, Nat.cast_one, Nat.cast_ofNat, one_mul,
        Fin.sum_univ_one, Fin.sum_univ_three, Fin.isValue, ξ_pw, ξ_pc, φ, e1_sub, norm_e1,
        inner_e1, x1, v1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
  have hcongr : B_pw = D * B_pc * D := by
    rw [hBpw_eq, hBpc_eq]; ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Matrix.diagonal] <;> norm_num
  have hDinv : D⁻¹ = Matrix.diagonal ![(1 : ℝ), 2⁻¹] := by
    simpa only [inv_one] using diag_two_inv 1 2 one_ne_zero two_ne_zero
  have hcongr_inv : B_pc = D⁻¹ * B_pw * D⁻¹ := by
    rw [hBpc_eq, hBpw_eq, hDinv]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal] <;> norm_num
  have htrace_ne : B_pc.trace ≠ B_pw.trace := by
    rw [hBpc_eq, hBpw_eq]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨hode, hsim_trace, hcongr, hcongr_inv, htrace_ne, not_similar_of_trace_ne htrace_ne⟩

/-- Counterexample showing eigenvector mismatch under diagonal congruence: for a positive-definite
matrix `B_pw = Matrix.of ![![2, 1], ![1, 2]]` with minimal eigenvector `u_min = ![1, -1]`
(`λ_min = 1`), diagonal congruence `B_pc = D⁻¹ * B_pw * D⁻¹` (`D = diag(1, 2)`) changes the trace
and neither `D *ᵥ u_min` nor `D⁻¹ *ᵥ u_min` is an eigenvector of `B_pc`. -/
theorem erratum_piecewise_const_eigenvector_disproof :
    let B_pw : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let B_pc : Matrix (Fin 2) (Fin 2) ℝ := D⁻¹ * B_pw * D⁻¹
    let u_min : Fin 2 → ℝ := ![1, -1]
    B_pw.PosDef ∧ B_pc.PosDef ∧
    B_pw *ᵥ u_min = (1 : ℝ) • u_min ∧
    (¬ ∃ P_sim : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P_sim ∧ B_pc = P_sim * B_pw * P_sim⁻¹) ∧
    (¬ ∃ lam : ℝ, B_pc *ᵥ (D *ᵥ u_min) = lam • (D *ᵥ u_min)) ∧
    (¬ ∃ lam : ℝ, B_pc *ᵥ (D⁻¹ *ᵥ u_min) = lam • (D⁻¹ *ᵥ u_min)) := by
  dsimp only
  let B_pw : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let B_pc : Matrix (Fin 2) (Fin 2) ℝ := D⁻¹ * B_pw * D⁻¹
  let u_min : Fin 2 → ℝ := ![1, -1]
  have hDinv : D⁻¹ = Matrix.diagonal ![(1 : ℝ), 2⁻¹] := by
    simpa only [inv_one] using diag_two_inv 1 2 one_ne_zero two_ne_zero
  have hBpc_eq : B_pc = Matrix.of ![![(2 : ℝ), 2⁻¹], ![2⁻¹, 2⁻¹]] := by
    simp only [B_pc, hDinv]; ext i j
    fin_cases i <;> fin_cases j <;> simp [B_pw, Matrix.mul_apply, Matrix.diagonal]
  have hBpw_pd : B_pw.PosDef := by
    refine posDef_fin_two (by ext i j; fin_cases i <;> fin_cases j <;> simp [B_pw]) fun v hv ↦ ?_
    have hsq : star v ⬝ᵥ (B_pw *ᵥ v) = (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
      simp [B_pw, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hsq]
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i <;> assumption); positivity
    · positivity
  have hBpc_pd : B_pc.PosDef := by
    rw [hBpc_eq]
    refine posDef_fin_two (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun v hv ↦ ?_
    have hsq : star v ⬝ᵥ (Matrix.of ![![(2 : ℝ), 2⁻¹], ![2⁻¹, 2⁻¹]] *ᵥ v) =
        v 0 ^ 2 + (v 0 + 2⁻¹ * v 1) ^ 2 + 4⁻¹ * v 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hsq]
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i <;> assumption); positivity
    · positivity
  have hu_eig : B_pw *ᵥ u_min = (1 : ℝ) • u_min := by
    ext i
    fin_cases i <;> simp [B_pw, u_min, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have htr : B_pc.trace ≠ B_pw.trace := by
    rw [hBpc_eq]
    simp only [B_pw, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hnot_D : ¬ ∃ lam : ℝ, B_pc *ᵥ (D *ᵥ u_min) = lam • (D *ᵥ u_min) := by
    rintro ⟨lam, hlam⟩; have h0 := congrFun hlam 0; have h1 := congrFun hlam 1
    rw [hBpc_eq] at h0 h1
    simp only [D, u_min, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
      one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul] at h0 h1
    linarith
  have hnot_Dinv : ¬ ∃ lam : ℝ, B_pc *ᵥ (D⁻¹ *ᵥ u_min) = lam • (D⁻¹ *ᵥ u_min) := by
    rintro ⟨lam, hlam⟩; have h0 := congrFun hlam 0; have h1 := congrFun hlam 1
    rw [hBpc_eq, hDinv] at h0 h1
    simp only [u_min, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
      one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul] at h0 h1
    linarith
  exact ⟨hBpw_pd, hBpc_pd, hu_eig, not_similar_of_trace_ne htr, hnot_D, hnot_Dinv⟩

end ErrataDisproofs

end Papers.arxiv_2505_07068
