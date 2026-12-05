module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas,
   "Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory",
   arXiv:2501.02866v1, https://arxiv.org/abs/2501.02866. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_02866.CovarianceSteering
public import Papers.arxiv_2501_02866.GmmPolicy

/-!
# Finite-Dimensional Linear and Bilinear Program Formulations of GMM Density Steering

Formalization of Section 5.A (Hard-Constrained GMM Steering LP Reduction), Section 5.B
(Soft-Constrained GMM Steering NLP and Bilinear Program Reduction), and Section 5.C
(Total-Cost-Constrained GMM Steering NLP and Bilinear Program Reduction) from Balci and Bakolas,
*Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory*
(`arXiv:2501.02866v1`) under standard Lean axioms.

## Main declarations

- **OMT trace bridge, weight recovery, and GMM constructor**:
  `Papers.arxiv_2501_02866.trace_transpose_mul_eq_discreteOMTObj`,
  `trace_mul_transpose_eq_discreteOMTObj`, `divWeights`, `isRowStochastic_divWeights`,
  `mkGaussianMixture`, `isWeightVec_of_mem_transportPolytope_right`,
  `posSemidef_of_fromBlocks_posSemidef_left`.
- **Section 5.A — Hard-constrained NLP and LP reduction**:
  `Papers.arxiv_2501_02866.IsHardNlpFeasible`, `hardNlpObj`,
  `isHardGmmPolicyFeasible_of_isHardNlpFeasible`, `expectedTotalCost_eq_hardNlpObj`,
  `hardLpCostMatrix`, `hardNlp_optimal_of_lp_minimizer`, `isLeast_hardNlpObj`.
- **Section 5.B — Soft-constrained NLP, bilinear program, and swapped-covariance counterexample**:
  `Papers.arxiv_2501_02866.SoftBlock1`, `SoftBlock2`, `SoftBilinearVars`, `IsSoftNlpFeasible`,
  `softNlpObj`, `softReducedObj`, `softBilinearObj`, `IsSoftBilinearBlock1Feasible`,
  `IsSoftBilinearBlock2Feasible`, `IsSoftBilinearFeasible`, `softBilinear_tight_bounds`,
  `exists_softBilinear_tight_update`, `softBilinear_of_softPolicy`, `softPolicy_of_softBilinear`,
  `softPolicy_optimal_of_softBilinear_isMinOn`, `IsSoftBilinearSwappedFeasible`,
  `theorem2_swapped_theta_counterexample`.
- **Section 5.C — Total-cost-constrained NLP, bilinear program, and counterexample**:
  `Papers.arxiv_2501_02866.IsTotalNlpFeasible`, `totalNlpObj`, `totalBilinearObj`,
  `IsTotalBilinearFeasible`, `totalBilinear_of_totalPolicy`, `totalPolicy_of_totalBilinear`,
  `totalPolicy_optimal_of_totalBilinear_isMinOn`, `IsTotalBilinearSwappedFeasible`,
  `theorem3_swapped_theta_counterexample`.

## Source correspondence

- `\label{ss:reduction-lp}`, `\eqref{eq:nlp-hard-GMM-density-steering}`,
  `\eqref{eq:nlp-hard-GMM-density-steering-objective}`,
  `\eqref{eq:hardLP}`: `IsHardNlpFeasible`, `hardNlpObj`, `hardLpCostMatrix`, `divWeights`,
  `isRowStochastic_divWeights`, `hardNlp_optimal_of_lp_minimizer`, `isLeast_hardNlpObj`.
- `\label{ss:reduction-soft-nlp}`, `\eqref{eq:nlp-soft-GMM-density-steering}`,
  `\eqref{eq:nlp-soft-GMM-density-steering-objective}`,
  `\eqref{eq:nlp-soft-GMM-density-steering-objective2}`,
  `\eqref{eq:softBilinear}`: `SoftBlock1`, `SoftBlock2`, `SoftBilinearVars`, `IsSoftNlpFeasible`,
  `softNlpObj`, `softReducedObj`, `softBilinearObj`, `IsSoftBilinearBlock1Feasible`,
  `IsSoftBilinearBlock2Feasible`, `IsSoftBilinearFeasible`, `softBilinear_tight_bounds`,
  `exists_softBilinear_tight_update`, `softBilinear_of_softPolicy`, `softPolicy_of_softBilinear`,
  `softPolicy_optimal_of_softBilinear_isMinOn`.
- `\label{ss:reduction-effort-nlp}`, `\eqref{eq:nlp-total-cost-GMM-density-steering}`,
  `\eqref{eq:totalBilinear}`: `IsTotalNlpFeasible`,
  `totalNlpObj`, `totalBilinearObj`, `IsTotalBilinearFeasible`, `totalBilinear_of_totalPolicy`,
  `totalPolicy_of_totalBilinear`, `totalPolicy_optimal_of_totalBilinear_isMinOn`.

## Formalization notes

- **Statement discrepancy in `\eqref{eq:softBilinear-constr2}` (`\label{theorem:soft-to-bilinear}`
  and `\label{theorem:totalBilinear}`, `arXiv:2501.02866v1`)**:
  Display `(21c)` writes $\mathrm{tr}(\Theta_6 \Sigma_i^0) + \mathrm{tr}(\Theta_7 \Sigma_j^N)$
  whereas Corollary 1 (`\eqref{eq:alternative-cov-steer-expr}`) pairs $\Theta_6$ with $\Sigma_j^N$
  and $\Theta_7$ with $\Sigma_i^0$, i.e., $\mathrm{tr}(\Theta_6 \Sigma_j^N) +
  \mathrm{tr}(\Theta_7 \Sigma_i^0)$ (`covSteeringSdpObj`). On the controllable 2D single
  integrator with unequal state/terminal weights, the literal swapped constraint strictly
  underestimates the true optimal soft-constrained value (`theorem2_swapped_theta_counterexample`)
  and renders an infeasible total-cost instance feasible (`theorem3_swapped_theta_counterexample`).
- **Display typo in `\eqref{eq:nlp-soft-GMM-density-steering-objective}` (`arXiv:2501.02866v1`,
  line 694)**: writes upper index $r - 1$ and $(\mu_i^0, \Sigma_i^0, \mu_j^N, \Sigma_j^N)$ in the
  Wasserstein sum, whereas `\label{prob:soft-GMM-density-steering}`,
  `\eqref{eq:nlp-soft-GMM-density-steering-constr-3}`, and
  `\eqref{eq:nlp-soft-GMM-density-steering-objective2}` uniquely specify $t - 1$ and
  $(\mu_i^N, \Sigma_i^N, \mu_j^d, \Sigma_j^d)$.
-/

public section
noncomputable section

open Convexity MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2501_02866

/-! ### 1. Matrix Trace OMT Bridge, Weight Recovery, and GMM Construction -/

section OmtAndWeightHelpers

/-- Trace identity $\mathrm{tr}(C^\top M) = \mathrm{discreteOMTObj}(C, M)$. -/
theorem trace_transpose_mul_eq_discreteOMTObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C M : Matrix ι κ ℝ) : (Cᵀ * M).trace = discreteOMTObj C M :=
  (discreteOMTObj_eq_trace_transpose_mul C M).symm

/-- Symmetric trace identity $\mathrm{tr}(M^\top C) = \mathrm{discreteOMTObj}(C, M)$. -/
theorem trace_mul_transpose_eq_discreteOMTObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C M : Matrix ι κ ℝ) : (Mᵀ * C).trace = discreteOMTObj C M := by
  rw [← Matrix.trace_transpose (Mᵀ * C), Matrix.transpose_mul, Matrix.transpose_transpose,
    trace_transpose_mul_eq_discreteOMTObj]

/-- Policy mode-transition weight recovery $\lambda_{i,j} = \tilde{\lambda}_{i,j} / p_i^0$. -/
def divWeights {r q : ℕ} (p₀ : Fin r → ℝ) (lamTilde : Matrix (Fin r) (Fin q) ℝ) :
    Matrix (Fin r) (Fin q) ℝ := Matrix.of fun i j ↦ lamTilde i j / p₀ i
theorem divWeights_def {r q : ℕ} (p₀ : Fin r → ℝ) (lamTilde : Matrix (Fin r) (Fin q) ℝ) :
    divWeights p₀ lamTilde = Matrix.of (fun i j ↦ lamTilde i j / p₀ i) := by rfl
@[simp, grind =] theorem divWeights_apply {r q : ℕ} (p₀ : Fin r → ℝ)
    (lamTilde : Matrix (Fin r) (Fin q) ℝ) (i : Fin r) (j : Fin q) :
    divWeights p₀ lamTilde i j = lamTilde i j / p₀ i := by rfl

/-- When `p₀` has strictly positive entries and `lamTilde ∈ transportPolytope p₀ pN`,
`divWeights p₀ lamTilde` is row-stochastic and recovers `lamTilde` upon left-multiplying by `p₀`. -/
theorem isRowStochastic_divWeights {r q : ℕ} {p₀ : Fin r → ℝ} {pN : Fin q → ℝ}
    {lamTilde : Matrix (Fin r) (Fin q) ℝ} (hp₀ : ∀ i, 0 < p₀ i)
    (hlam : lamTilde ∈ transportPolytope p₀ pN) :
    IsRowStochastic (divWeights p₀ lamTilde) ∧
      ∀ i j, p₀ i * divWeights p₀ lamTilde i j = lamTilde i j := by
  rw [mem_transportPolytope_iff] at hlam
  refine ⟨⟨fun i j ↦ div_nonneg (hlam.1 i j) (hp₀ i).le, fun i ↦ ?_⟩, fun i j ↦ ?_⟩
  · simp only [divWeights_apply, ← Finset.sum_div, hlam.2.1 i, div_self (hp₀ i).ne']
  · simp only [divWeights_apply, mul_div_cancel₀ _ (hp₀ i).ne']

/-- Right marginal of a coupling in `transportPolytope p₀ pN` is a valid `IsWeightVec` whenever
`p₀` is an `IsWeightVec`. -/
theorem isWeightVec_of_mem_transportPolytope_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p₀ : ι → ℝ} {pN : κ → ℝ} {M : Matrix ι κ ℝ} (hp₀ : IsWeightVec p₀)
    (hM : M ∈ transportPolytope p₀ pN) : IsWeightVec pN := by
  rw [mem_transportPolytope_iff] at hM
  refine ⟨fun j ↦ (hM.2.2 j) ▸ Finset.sum_nonneg fun i _ ↦ hM.1 i j, ?_⟩
  calc ∑ j, pN j = ∑ j, ∑ i, M i j := Finset.sum_congr rfl fun j _ ↦ (hM.2.2 j).symm
    _ = ∑ i, ∑ j, M i j := Finset.sum_comm
    _ = ∑ i, p₀ i := Finset.sum_congr rfl fun i _ ↦ hM.2.1 i
    _ = 1 := hp₀.sum_eq_one

/-- Constructor building a `GaussianMixture q n` from a real simplex weight vector `pN`,
component means `muN`, and positive-semidefinite component covariances `SigmaN`. -/
def mkGaussianMixture {q n : ℕ} {pN : Fin q → ℝ} (hpN : IsWeightVec pN)
    (muN : Fin q → EuclideanSpace ℝ (Fin n)) (SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hPSD : ∀ i, (SigmaN i).PosSemidef) : GaussianMixture q n where
  weights :=
    { weights := Finsupp.equivFunOnFinite.symm fun i ↦ ⟨pN i, hpN.nonneg i⟩
      nonneg := fun _ ↦ by simp
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, ← NNReal.coe_inj]
        push_cast; exact hpN.sum_eq_one }
  means := muN
  covs := SigmaN
  posSemidef := hPSD
theorem mkGaussianMixture_def {q n : ℕ} {pN : Fin q → ℝ} (hpN : IsWeightVec pN)
    (muN : Fin q → EuclideanSpace ℝ (Fin n)) (SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hPSD : ∀ i, (SigmaN i).PosSemidef) :
    (mkGaussianMixture hpN muN SigmaN hPSD).means = muN ∧
      (mkGaussianMixture hpN muN SigmaN hPSD).covs = SigmaN := by exact ⟨rfl, rfl⟩
@[grind =] theorem mkGaussianMixture_realWeights {q n : ℕ} {pN : Fin q → ℝ}
    (hpN : IsWeightVec pN) (muN : Fin q → EuclideanSpace ℝ (Fin n))
    (SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ) (hPSD : ∀ i, (SigmaN i).PosSemidef) (i : Fin q) :
    (mkGaussianMixture hpN muN SigmaN hPSD).realWeights i = pN i := by
  rw [GaussianMixture.realWeights_apply]; rfl
theorem mkGaussianMixture_realWeights_eq {q n : ℕ} {pN : Fin q → ℝ} (hpN : IsWeightVec pN)
    (muN : Fin q → EuclideanSpace ℝ (Fin n)) (SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hPSD : ∀ i, (SigmaN i).PosSemidef) :
    (mkGaussianMixture hpN muN SigmaN hPSD).realWeights = pN := by
  ext i; exact mkGaussianMixture_realWeights hpN muN SigmaN hPSD i
@[simp, grind =] theorem mkGaussianMixture_means {q n : ℕ} {pN : Fin q → ℝ} (hpN : IsWeightVec pN)
    (muN : Fin q → EuclideanSpace ℝ (Fin n)) (SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hPSD : ∀ i, (SigmaN i).PosSemidef) :
    (mkGaussianMixture hpN muN SigmaN hPSD).means = muN := by rfl
@[simp, grind =] theorem mkGaussianMixture_covs {q n : ℕ} {pN : Fin q → ℝ} (hpN : IsWeightVec pN)
    (muN : Fin q → EuclideanSpace ℝ (Fin n)) (SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hPSD : ∀ i, (SigmaN i).PosSemidef) :
    (mkGaussianMixture hpN muN SigmaN hPSD).covs = SigmaN := by rfl

/-- Top-left block of a positive-semidefinite symmetric block matrix is positive semidefinite. -/
theorem posSemidef_of_fromBlocks_posSemidef_left {ι κ : Type*}
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {D : Matrix κ κ ℝ}
    (h : (Matrix.fromBlocks A B Bᵀ D).PosSemidef) : A.PosSemidef := by
  have hsub : (Matrix.fromBlocks A B Bᵀ D).submatrix Sum.inl Sum.inl = A := by ext i j; rfl
  rw [← hsub]; exact h.submatrix Sum.inl

end OmtAndWeightHelpers

/-! ### 2. Hard-Constrained GMM Steering NLP and LP Reduction -/

section HardNlpAndLp

variable {N n m r q t : ℕ}

private lemma expectedTotalCost_gmmPolicyKernel_eq_sum_mean_add_cov
    (sys : LinearDynamics N n m) (cost : QuadraticCost N n m) {g₀ : GaussianMixture r n}
    (hg₀ : g₀.IsPosDef) {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    expectedTotalCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) =
      ∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j *
        (meanSteeringObj sys cost (g₀.means i) (uBar i j) +
          covSteeringObj sys cost (g₀.covs i) (L i j)) := by
  rw [expectedTotalCost_gmmPolicyKernel_eq_sum_kernel sys cost hg₀ hlam uBar L
    (fun i j ↦ affineFeedbackKernel (g₀.means i) (uBar i j) (L i j))
    (fun i j x₀ ↦ affineFeedbackKernel_apply (g₀.means i) (uBar i j) (L i j) x₀)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [expectedTotalCost_affineFeedbackKernel sys cost (g₀.means i) (g₀.posSemidef i)]

/-- Finite-dimensional NLP feasibility predicate for hard-constrained GMM density steering over
randomized policies in $\Pi_r$. -/
def IsHardNlpFeasible (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n)
    (gd : GaussianMixture t n) (lam : Matrix (Fin r) (Fin t) ℝ)
    (uBar : Fin r → Fin t → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin t → Matrix (Fin N × Fin m) (Fin n) ℝ) : Prop :=
  IsRowStochastic lam ∧ (∀ j, ∑ i, g₀.realWeights i * lam i j = gd.realWeights j) ∧
    (∀ i j, uBar i j ∈ meanSteeringFeasible sys (g₀.means i) (gd.means j)) ∧
    (∀ i j, L i j ∈ covSteeringFeasible sys (g₀.covs i) (gd.covs j))
theorem isHardNlpFeasible_def (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n)
    (gd : GaussianMixture t n) (lam : Matrix (Fin r) (Fin t) ℝ)
    (uBar : Fin r → Fin t → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin t → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    IsHardNlpFeasible sys g₀ gd lam uBar L =
      (IsRowStochastic lam ∧ (∀ j, ∑ i, g₀.realWeights i * lam i j = gd.realWeights j) ∧
        (∀ i j, uBar i j ∈ meanSteeringFeasible sys (g₀.means i) (gd.means j)) ∧
        (∀ i j, L i j ∈ covSteeringFeasible sys (g₀.covs i) (gd.covs j))) := by rfl
@[simp, grind =] theorem isHardNlpFeasible_iff {sys : LinearDynamics N n m}
    {g₀ : GaussianMixture r n} {gd : GaussianMixture t n} {lam : Matrix (Fin r) (Fin t) ℝ}
    {uBar : Fin r → Fin t → EuclideanSpace ℝ (Fin N × Fin m)}
    {L : Fin r → Fin t → Matrix (Fin N × Fin m) (Fin n) ℝ} :
    IsHardNlpFeasible sys g₀ gd lam uBar L ↔
      IsRowStochastic lam ∧ (∀ j, ∑ i, g₀.realWeights i * lam i j = gd.realWeights j) ∧
        (∀ i j, uBar i j ∈ meanSteeringFeasible sys (g₀.means i) (gd.means j)) ∧
        (∀ i j, L i j ∈ covSteeringFeasible sys (g₀.covs i) (gd.covs j)) := by rfl

/-- Finite-dimensional NLP objective $\mathcal{J}_1(\mathcal{S}_1)$ for hard-constrained GMM
density steering. -/
def hardNlpObj (sys : LinearDynamics N n m) (cost : QuadraticCost N n m) (g₀ : GaussianMixture r n)
    (lam : Matrix (Fin r) (Fin t) ℝ) (uBar : Fin r → Fin t → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin t → Matrix (Fin N × Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin t, g₀.realWeights i * lam i j *
    (meanSteeringObj sys cost (g₀.means i) (uBar i j) + covSteeringObj sys cost (g₀.covs i) (L i j))
theorem hardNlpObj_def (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (g₀ : GaussianMixture r n) (lam : Matrix (Fin r) (Fin t) ℝ)
    (uBar : Fin r → Fin t → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin t → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    hardNlpObj sys cost g₀ lam uBar L = ∑ i : Fin r, ∑ j : Fin t, g₀.realWeights i * lam i j *
      (meanSteeringObj sys cost (g₀.means i) (uBar i j) +
        covSteeringObj sys cost (g₀.covs i) (L i j)) := by rfl

/-- Any `IsHardNlpFeasible` parameter tuple induces a Markov policy `gmmPolicyKernel g₀ lam uBar L`
satisfying `IsHardGmmPolicyFeasible sys g₀ gd` when `g₀.IsPosDef`. -/
theorem isHardGmmPolicyFeasible_of_isHardNlpFeasible (sys : LinearDynamics N n m)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {gd : GaussianMixture t n}
    {lam : Matrix (Fin r) (Fin t) ℝ} {uBar : Fin r → Fin t → EuclideanSpace ℝ (Fin N × Fin m)}
    {L : Fin r → Fin t → Matrix (Fin N × Fin m) (Fin n) ℝ}
    (h : IsHardNlpFeasible sys g₀ gd lam uBar L) :
    IsHardGmmPolicyFeasible sys g₀ gd (gmmPolicyKernel g₀ lam uBar L) := by
  rw [isHardNlpFeasible_iff] at h
  exact isHardGmmPolicyFeasible_gmmPolicyKernel sys hg₀ h.1 uBar L (fun j ↦ (h.2.1 j).symm)
    (fun i j ↦ mem_meanSteeringFeasible_iff.mp (h.2.2.1 i j))
    (fun i j ↦ by rw [gmmClosedLoopMat_def]; exact mem_covSteeringFeasible_iff.mp (h.2.2.2 i j))

/-- Under `g₀.IsPosDef` and `IsRowStochastic lam`, the expected total quadratic cost of
`gmmPolicyKernel g₀ lam uBar L` equals `hardNlpObj sys cost g₀ lam uBar L`. -/
theorem expectedTotalCost_eq_hardNlpObj (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {lam : Matrix (Fin r) (Fin t) ℝ}
    (hlam : IsRowStochastic lam) (uBar : Fin r → Fin t → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin t → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    expectedTotalCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) =
      hardNlpObj sys cost g₀ lam uBar L := by
  rw [hardNlpObj_def]
  exact expectedTotalCost_gmmPolicyKernel_eq_sum_mean_add_cov sys cost hg₀ hlam uBar L

/-- Pairwise optimal Gaussian steering cost matrix $C_{i,j} = J_{\mathrm{mean}}^\star(\mu_i^0,
\mu_j^d) + J_{\mathrm{cov}}^\star(\Sigma_i^0, \Sigma_j^d)$ for the hard-constrained LP. -/
def hardLpCostMatrix (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) : Matrix (Fin r) (Fin t) ℝ :=
  Matrix.of fun i j ↦
    optMeanVal sys cost (g₀.means i) (gd.means j) + optCovVal sys cost (g₀.covs i) (gd.covs j)
theorem hardLpCostMatrix_def (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) :
    hardLpCostMatrix sys cost g₀ gd = Matrix.of (fun i j ↦
      optMeanVal sys cost (g₀.means i) (gd.means j) +
        optCovVal sys cost (g₀.covs i) (gd.covs j)) := by rfl
@[simp, grind =] theorem hardLpCostMatrix_apply (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (i : Fin r) (j : Fin t) : hardLpCostMatrix sys cost g₀ gd i j =
      optMeanVal sys cost (g₀.means i) (gd.means j) +
        optCovVal sys cost (g₀.covs i) (gd.covs j) := by rfl

/-- Reduction of hard-constrained GMM density steering over $\Pi_r$ to a discrete OMT linear
program: any LP minimizer `lamTildeStar` yields optimal mixing weights
`lamStar = divWeights g₀.realWeights lamTildeStar` and component controls `(uBarStar, LStar)` that
globally minimize `expectedTotalCost` over all `IsHardNlpFeasible` policies and attain
`discreteOMTVal (hardLpCostMatrix sys cost g₀ gd) g₀.realWeights gd.realWeights`. -/
theorem hardNlp_optimal_of_lp_minimizer {sys : LinearDynamics N n m} (hctrl : sys.IsControllable)
    (cost : QuadraticCost N n m) {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef)
    (hg₀w : g₀.IsPosWeights) (gd : GaussianMixture t n) {lamTildeStar : Matrix (Fin r) (Fin t) ℝ}
    (hmem : lamTildeStar ∈ transportPolytope g₀.realWeights gd.realWeights)
    (hmin : IsMinOn (fun M ↦ ((hardLpCostMatrix sys cost g₀ gd)ᵀ * M).trace)
      (transportPolytope g₀.realWeights gd.realWeights) lamTildeStar) :
    let lamStar := divWeights g₀.realWeights lamTildeStar
    let uBarStar := fun i j ↦ optMeanControl sys cost (g₀.means i) (gd.means j)
    ∃ LStar : Fin r → Fin t → Matrix (Fin N × Fin m) (Fin n) ℝ,
      (∀ i j, LStar i j ∈ covSteeringFeasible sys (g₀.covs i) (gd.covs j) ∧
        covSteeringObj sys cost (g₀.covs i) (LStar i j) =
          optCovVal sys cost (g₀.covs i) (gd.covs j)) ∧
      IsHardNlpFeasible sys g₀ gd lamStar uBarStar LStar ∧
      IsHardGmmPolicyFeasible sys g₀ gd (gmmPolicyKernel g₀ lamStar uBarStar LStar) ∧
      expectedTotalCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lamStar uBarStar LStar) =
        ((hardLpCostMatrix sys cost g₀ gd)ᵀ * lamTildeStar).trace ∧
      ((hardLpCostMatrix sys cost g₀ gd)ᵀ * lamTildeStar).trace =
        discreteOMTVal (hardLpCostMatrix sys cost g₀ gd) g₀.realWeights gd.realWeights ∧
      ∀ lam uBar L, IsHardNlpFeasible sys g₀ gd lam uBar L →
        expectedTotalCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lamStar uBarStar LStar) ≤
          expectedTotalCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) := by
  intro lamStar uBarStar
  choose LStar hLStar_feas hLStar_val using fun (i : Fin r) (j : Fin t) ↦
    (isLeast_covSteeringObj hctrl cost (hg₀ i) (gd.posSemidef j)).1
  obtain ⟨hlam_stoch, hlam_prod⟩ :=
    isRowStochastic_divWeights (GaussianMixture.isPosWeights_iff.mp hg₀w) hmem
  have hmem' := mem_transportPolytope_iff.mp hmem
  have hfeas : IsHardNlpFeasible sys g₀ gd lamStar uBarStar LStar := isHardNlpFeasible_iff.mpr
    ⟨hlam_stoch, fun j ↦ by dsimp only [lamStar]; simp_rw [hlam_prod _ j]; exact hmem'.2.2 j,
      fun i j ↦ optMeanControl_mem_meanSteeringFeasible hctrl cost (g₀.means i) (gd.means j),
      hLStar_feas⟩
  have hcostStar : expectedTotalCost sys cost g₀.toMeasure
      (gmmPolicyKernel g₀ lamStar uBarStar LStar) =
      ((hardLpCostMatrix sys cost g₀ gd)ᵀ * lamTildeStar).trace := by
    rw [expectedTotalCost_eq_hardNlpObj sys cost hg₀ hlam_stoch, hardNlpObj_def,
      trace_transpose_mul_eq_discreteOMTObj, discreteOMTObj_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [lamStar, uBarStar]
    rw [hlam_prod i j, hardLpCostMatrix_apply, ← optMeanVal_def, hLStar_val i j]
  have hmin_omt : IsMinOn (discreteOMTObj (hardLpCostMatrix sys cost g₀ gd))
      (transportPolytope g₀.realWeights gd.realWeights) lamTildeStar :=
    fun M hM ↦ by simpa only [← trace_transpose_mul_eq_discreteOMTObj] using hmin hM
  have hval_omt : ((hardLpCostMatrix sys cost g₀ gd)ᵀ * lamTildeStar).trace =
      discreteOMTVal (hardLpCostMatrix sys cost g₀ gd) g₀.realWeights gd.realWeights := by
    rw [trace_transpose_mul_eq_discreteOMTObj, discreteOMTVal_eq_of_isMinOn hmem hmin_omt]
  refine ⟨LStar, fun i j ↦ ⟨hLStar_feas i j, hLStar_val i j⟩, hfeas,
    isHardGmmPolicyFeasible_of_isHardNlpFeasible sys hg₀ hfeas, hcostStar, hval_omt, ?_⟩
  intro lam uBar L h
  rw [isHardNlpFeasible_iff] at h
  rw [hcostStar, expectedTotalCost_eq_hardNlpObj sys cost hg₀ h.1, hardNlpObj_def]
  let M := Matrix.of fun i j ↦ g₀.realWeights i * lam i j
  have hM_mem : M ∈ transportPolytope g₀.realWeights gd.realWeights := mem_transportPolytope_iff.mpr
    ⟨fun i j ↦ mul_nonneg (g₀.isWeightVec_realWeights.nonneg i) (h.1.1 i j),
      fun i ↦ by simp only [M, Matrix.of_apply, ← Finset.mul_sum, h.1.2 i, mul_one], h.2.1⟩
  calc ((hardLpCostMatrix sys cost g₀ gd)ᵀ * lamTildeStar).trace
      ≤ ((hardLpCostMatrix sys cost g₀ gd)ᵀ * M).trace := hmin hM_mem
    _ = ∑ i, ∑ j, g₀.realWeights i * lam i j * hardLpCostMatrix sys cost g₀ gd i j := by
        rw [trace_transpose_mul_eq_discreteOMTObj, discreteOMTObj_def]; rfl
    _ ≤ ∑ i, ∑ j, g₀.realWeights i * lam i j *
          (meanSteeringObj sys cost (g₀.means i) (uBar i j) +
            covSteeringObj sys cost (g₀.covs i) (L i j)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (g₀.isWeightVec_realWeights.nonneg i) (h.1.1 i j))
        rw [hardLpCostMatrix_apply]
        exact add_le_add ((isLeast_meanSteeringObj hctrl cost (g₀.means i) (gd.means j)).2
          ⟨uBar i j, h.2.2.1 i j, rfl⟩)
          ((isLeast_covSteeringObj hctrl cost (hg₀ i) (gd.posSemidef j)).2
            ⟨L i j, h.2.2.2 i j, rfl⟩)

/-- Global `IsLeast` characterization of hard-constrained GMM density steering over $\Pi_r$:
both `expectedTotalCost` and `hardNlpObj` attain the exact minimum
`discreteOMTVal (hardLpCostMatrix sys cost g₀ gd) g₀.realWeights gd.realWeights` over
`IsHardNlpFeasible`. -/
theorem isLeast_hardNlpObj {sys : LinearDynamics N n m} (hctrl : sys.IsControllable)
    (cost : QuadraticCost N n m) {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef)
    (hg₀w : g₀.IsPosWeights) (gd : GaussianMixture t n) :
    IsLeast ((fun S : Matrix (Fin r) (Fin t) ℝ ×
        (Fin r → Fin t → EuclideanSpace ℝ (Fin N × Fin m)) ×
        (Fin r → Fin t → Matrix (Fin N × Fin m) (Fin n) ℝ) ↦
      expectedTotalCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ S.1 S.2.1 S.2.2)) ''
      {S | IsHardNlpFeasible sys g₀ gd S.1 S.2.1 S.2.2})
      (discreteOMTVal (hardLpCostMatrix sys cost g₀ gd) g₀.realWeights gd.realWeights) ∧
    IsLeast ((fun S : Matrix (Fin r) (Fin t) ℝ ×
        (Fin r → Fin t → EuclideanSpace ℝ (Fin N × Fin m)) ×
        (Fin r → Fin t → Matrix (Fin N × Fin m) (Fin n) ℝ) ↦
      hardNlpObj sys cost g₀ S.1 S.2.1 S.2.2) ''
      {S | IsHardNlpFeasible sys g₀ gd S.1 S.2.1 S.2.2})
      (discreteOMTVal (hardLpCostMatrix sys cost g₀ gd) g₀.realWeights gd.realWeights) := by
  obtain ⟨lamTildeStar, hmem, hmin_omt⟩ := exists_isMinOn_discreteOMTObj
    (hardLpCostMatrix sys cost g₀ gd) g₀.isWeightVec_realWeights gd.isWeightVec_realWeights
  have hmin_tr : IsMinOn (fun M ↦ ((hardLpCostMatrix sys cost g₀ gd)ᵀ * M).trace)
      (transportPolytope g₀.realWeights gd.realWeights) lamTildeStar :=
    fun M hM ↦ by simpa only [trace_transpose_mul_eq_discreteOMTObj] using hmin_omt hM
  obtain ⟨LStar, -, hfeas, -, hcostStar, hval_omt, hle_all⟩ :=
    hardNlp_optimal_of_lp_minimizer hctrl cost hg₀ hg₀w gd hmem hmin_tr
  let SStar := (divWeights g₀.realWeights lamTildeStar,
    (fun i j ↦ optMeanControl sys cost (g₀.means i) (gd.means j), LStar))
  have hleast_exp : IsLeast ((fun S : Matrix (Fin r) (Fin t) ℝ ×
      (Fin r → Fin t → EuclideanSpace ℝ (Fin N × Fin m)) ×
      (Fin r → Fin t → Matrix (Fin N × Fin m) (Fin n) ℝ) ↦
    expectedTotalCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ S.1 S.2.1 S.2.2)) ''
    {S | IsHardNlpFeasible sys g₀ gd S.1 S.2.1 S.2.2})
    (discreteOMTVal (hardLpCostMatrix sys cost g₀ gd) g₀.realWeights gd.realWeights) :=
    ⟨⟨SStar, hfeas, hcostStar.trans hval_omt⟩,
      by rintro _ ⟨S, hS, rfl⟩; rw [← hval_omt, ← hcostStar]; exact hle_all S.1 S.2.1 S.2.2 hS⟩
  refine ⟨hleast_exp, ?_⟩
  rwa [Set.image_congr fun S hS ↦ (expectedTotalCost_eq_hardNlpObj sys cost hg₀
    (isHardNlpFeasible_iff.mp hS).1 S.2.1 S.2.2).symm]

end HardNlpAndLp

/-! ### 3. Block Decision Variable Structures for Soft and Total-Cost Bilinear Programs -/

section BlockStructures

/-- First BCD variable block $\mathcal{S}_{\mathrm{soft}}^1 = (C, T, \{L_{i,j}\}, \{Y_{i,j}\},
\{\mu_i^N, \Sigma_i^N\})$ shared by the soft and total-cost bilinear programs. -/
@[ext]
structure SoftBlock1 (r q t n : ℕ) where
  /-- Epigraph upper-bound matrix $C \in \mathbb{R}^{r \times q}$ on component steering costs. -/
  C : Matrix (Fin r) (Fin q) ℝ
  /-- Epigraph upper-bound matrix $T \in \mathbb{R}^{q \times t}$ on Gaussian Bures costs. -/
  T : Matrix (Fin q) (Fin t) ℝ
  /-- Auxiliary SDP matrices $L_{i,j} \in \mathbb{R}^{n \times n}$ for covariance steering. -/
  L : Fin r → Fin q → Matrix (Fin n) (Fin n) ℝ
  /-- Auxiliary SDP matrices $Y_{i,j} \in \mathbb{R}^{n \times n}$ for Bures-Wasserstein costs. -/
  Y : Fin q → Fin t → Matrix (Fin n) (Fin n) ℝ
  /-- Terminal GMM component mean vectors $\mu_i^N \in \mathbb{R}^n$. -/
  muN : Fin q → EuclideanSpace ℝ (Fin n)
  /-- Terminal GMM component covariance matrices $\Sigma_i^N \in \mathbb{R}^{n \times n}$. -/
  SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ

namespace SoftBlock1
variable {r q t n : ℕ}
instance instZero : Zero (SoftBlock1 r q t n) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance instAdd : Add (SoftBlock1 r q t n) :=
  ⟨fun x y ↦ ⟨x.C + y.C, x.T + y.T, x.L + y.L, x.Y + y.Y, x.muN + y.muN, x.SigmaN + y.SigmaN⟩⟩
instance instNeg : Neg (SoftBlock1 r q t n) :=
  ⟨fun x ↦ ⟨-x.C, -x.T, -x.L, -x.Y, -x.muN, -x.SigmaN⟩⟩
instance instSub : Sub (SoftBlock1 r q t n) :=
  ⟨fun x y ↦ ⟨x.C - y.C, x.T - y.T, x.L - y.L, x.Y - y.Y, x.muN - y.muN, x.SigmaN - y.SigmaN⟩⟩
instance instSMul : SMul ℝ (SoftBlock1 r q t n) :=
  ⟨fun c x ↦ ⟨c • x.C, c • x.T, c • x.L, c • x.Y, c • x.muN, c • x.SigmaN⟩⟩
section CoordSimp
variable (c : ℝ) (x y : SoftBlock1 r q t n)
@[simp, grind =] theorem zero_C : (0 : SoftBlock1 r q t n).C = 0 := by rfl
@[simp, grind =] theorem zero_T : (0 : SoftBlock1 r q t n).T = 0 := by rfl
@[simp, grind =] theorem zero_L : (0 : SoftBlock1 r q t n).L = 0 := by rfl
@[simp, grind =] theorem zero_Y : (0 : SoftBlock1 r q t n).Y = 0 := by rfl
@[simp, grind =] theorem zero_muN : (0 : SoftBlock1 r q t n).muN = 0 := by rfl
@[simp, grind =] theorem zero_SigmaN : (0 : SoftBlock1 r q t n).SigmaN = 0 := by rfl
@[simp, grind =] theorem add_C : (x + y).C = x.C + y.C := by rfl
@[simp, grind =] theorem add_T : (x + y).T = x.T + y.T := by rfl
@[simp, grind =] theorem add_L : (x + y).L = x.L + y.L := by rfl
@[simp, grind =] theorem add_Y : (x + y).Y = x.Y + y.Y := by rfl
@[simp, grind =] theorem add_muN : (x + y).muN = x.muN + y.muN := by rfl
@[simp, grind =] theorem add_SigmaN : (x + y).SigmaN = x.SigmaN + y.SigmaN := by rfl
@[simp, grind =] theorem neg_C : (-x).C = -x.C := by rfl
@[simp, grind =] theorem neg_T : (-x).T = -x.T := by rfl
@[simp, grind =] theorem neg_L : (-x).L = -x.L := by rfl
@[simp, grind =] theorem neg_Y : (-x).Y = -x.Y := by rfl
@[simp, grind =] theorem neg_muN : (-x).muN = -x.muN := by rfl
@[simp, grind =] theorem neg_SigmaN : (-x).SigmaN = -x.SigmaN := by rfl
@[simp, grind =] theorem sub_C : (x - y).C = x.C - y.C := by rfl
@[simp, grind =] theorem sub_T : (x - y).T = x.T - y.T := by rfl
@[simp, grind =] theorem sub_L : (x - y).L = x.L - y.L := by rfl
@[simp, grind =] theorem sub_Y : (x - y).Y = x.Y - y.Y := by rfl
@[simp, grind =] theorem sub_muN : (x - y).muN = x.muN - y.muN := by rfl
@[simp, grind =] theorem sub_SigmaN : (x - y).SigmaN = x.SigmaN - y.SigmaN := by rfl
@[simp, grind =] theorem smul_C : (c • x).C = c • x.C := by rfl
@[simp, grind =] theorem smul_T : (c • x).T = c • x.T := by rfl
@[simp, grind =] theorem smul_L : (c • x).L = c • x.L := by rfl
@[simp, grind =] theorem smul_Y : (c • x).Y = c • x.Y := by rfl
@[simp, grind =] theorem smul_muN : (c • x).muN = c • x.muN := by rfl
@[simp, grind =] theorem smul_SigmaN : (c • x).SigmaN = c • x.SigmaN := by rfl
end CoordSimp
/-- Coordinatewise `AddCommGroup` structure on `SoftBlock1 r q t n`. -/
instance instAddCommGroup : AddCommGroup (SoftBlock1 r q t n) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  add_comm _ _ := by ext <;> simp [add_comm]
/-- Coordinatewise real vector space structure on `SoftBlock1 r q t n`. -/
instance instModule : Module ℝ (SoftBlock1 r q t n) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp
end SoftBlock1

/-- Second BCD variable block $\mathcal{S}_{\mathrm{soft}}^2 = (\tilde{\lambda}, \beta, p_N)$
shared by the soft-constrained and total-cost-constrained bilinear programs. -/
@[ext]
structure SoftBlock2 (r q t : ℕ) where
  /-- Joint initial-to-terminal coupling matrix $\tilde{\lambda} \in \mathbb{R}^{r \times q}$. -/
  lamTilde : Matrix (Fin r) (Fin q) ℝ
  /-- Terminal-to-desired OMT coupling matrix $\beta \in \mathbb{R}^{q \times t}$. -/
  beta : Matrix (Fin q) (Fin t) ℝ
  /-- Terminal GMM weight vector $p_N \in \mathbb{R}^q$. -/
  pN : Fin q → ℝ

namespace SoftBlock2
variable {r q t : ℕ}
instance instZero : Zero (SoftBlock2 r q t) := ⟨⟨0, 0, 0⟩⟩
instance instAdd : Add (SoftBlock2 r q t) :=
  ⟨fun x y ↦ ⟨x.lamTilde + y.lamTilde, x.beta + y.beta, x.pN + y.pN⟩⟩
instance instNeg : Neg (SoftBlock2 r q t) := ⟨fun x ↦ ⟨-x.lamTilde, -x.beta, -x.pN⟩⟩
instance instSub : Sub (SoftBlock2 r q t) :=
  ⟨fun x y ↦ ⟨x.lamTilde - y.lamTilde, x.beta - y.beta, x.pN - y.pN⟩⟩
instance instSMul : SMul ℝ (SoftBlock2 r q t) := ⟨fun c x ↦ ⟨c • x.lamTilde, c • x.beta, c • x.pN⟩⟩
section CoordSimp
variable (c : ℝ) (x y : SoftBlock2 r q t)
@[simp, grind =] theorem zero_lamTilde : (0 : SoftBlock2 r q t).lamTilde = 0 := by rfl
@[simp, grind =] theorem zero_beta : (0 : SoftBlock2 r q t).beta = 0 := by rfl
@[simp, grind =] theorem zero_pN : (0 : SoftBlock2 r q t).pN = 0 := by rfl
@[simp, grind =] theorem add_lamTilde : (x + y).lamTilde = x.lamTilde + y.lamTilde := by rfl
@[simp, grind =] theorem add_beta : (x + y).beta = x.beta + y.beta := by rfl
@[simp, grind =] theorem add_pN : (x + y).pN = x.pN + y.pN := by rfl
@[simp, grind =] theorem neg_lamTilde : (-x).lamTilde = -x.lamTilde := by rfl
@[simp, grind =] theorem neg_beta : (-x).beta = -x.beta := by rfl
@[simp, grind =] theorem neg_pN : (-x).pN = -x.pN := by rfl
@[simp, grind =] theorem sub_lamTilde : (x - y).lamTilde = x.lamTilde - y.lamTilde := by rfl
@[simp, grind =] theorem sub_beta : (x - y).beta = x.beta - y.beta := by rfl
@[simp, grind =] theorem sub_pN : (x - y).pN = x.pN - y.pN := by rfl
@[simp, grind =] theorem smul_lamTilde : (c • x).lamTilde = c • x.lamTilde := by rfl
@[simp, grind =] theorem smul_beta : (c • x).beta = c • x.beta := by rfl
@[simp, grind =] theorem smul_pN : (c • x).pN = c • x.pN := by rfl
end CoordSimp
/-- Coordinatewise `AddCommGroup` structure on `SoftBlock2 r q t`. -/
instance instAddCommGroup : AddCommGroup (SoftBlock2 r q t) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  add_comm _ _ := by ext <;> simp [add_comm]
/-- Coordinatewise real vector space structure on `SoftBlock2 r q t`. -/
instance instModule : Module ℝ (SoftBlock2 r q t) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp
end SoftBlock2

/-- Combined decision variable tuple $\mathcal{S}_{\mathrm{soft}} = (\mathcal{S}_{\mathrm{soft}}^1,
\mathcal{S}_{\mathrm{soft}}^2)$ for the soft and total-cost bilinear programs. -/
@[ext]
structure SoftBilinearVars (r q t n : ℕ) where
  /-- First BCD coordinate block $(C, T, L, Y, \mu^N, \Sigma^N)$. -/
  b1 : SoftBlock1 r q t n
  /-- Second BCD coordinate block $(\tilde{\lambda}, \beta, p_N)$. -/
  b2 : SoftBlock2 r q t

namespace SoftBilinearVars
variable {r q t n : ℕ}
instance instZero : Zero (SoftBilinearVars r q t n) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (SoftBilinearVars r q t n) := ⟨fun x y ↦ ⟨x.b1 + y.b1, x.b2 + y.b2⟩⟩
instance instNeg : Neg (SoftBilinearVars r q t n) := ⟨fun x ↦ ⟨-x.b1, -x.b2⟩⟩
instance instSub : Sub (SoftBilinearVars r q t n) := ⟨fun x y ↦ ⟨x.b1 - y.b1, x.b2 - y.b2⟩⟩
instance instSMul : SMul ℝ (SoftBilinearVars r q t n) := ⟨fun c x ↦ ⟨c • x.b1, c • x.b2⟩⟩
section CoordSimp
variable (c : ℝ) (x y : SoftBilinearVars r q t n)
@[simp, grind =] theorem zero_b1 : (0 : SoftBilinearVars r q t n).b1 = 0 := by rfl
@[simp, grind =] theorem zero_b2 : (0 : SoftBilinearVars r q t n).b2 = 0 := by rfl
@[simp, grind =] theorem add_b1 : (x + y).b1 = x.b1 + y.b1 := by rfl
@[simp, grind =] theorem add_b2 : (x + y).b2 = x.b2 + y.b2 := by rfl
@[simp, grind =] theorem neg_b1 : (-x).b1 = -x.b1 := by rfl
@[simp, grind =] theorem neg_b2 : (-x).b2 = -x.b2 := by rfl
@[simp, grind =] theorem sub_b1 : (x - y).b1 = x.b1 - y.b1 := by rfl
@[simp, grind =] theorem sub_b2 : (x - y).b2 = x.b2 - y.b2 := by rfl
@[simp, grind =] theorem smul_b1 : (c • x).b1 = c • x.b1 := by rfl
@[simp, grind =] theorem smul_b2 : (c • x).b2 = c • x.b2 := by rfl
end CoordSimp
/-- Coordinatewise `AddCommGroup` structure on `SoftBilinearVars r q t n`. -/
instance instAddCommGroup : AddCommGroup (SoftBilinearVars r q t n) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  add_comm _ _ := by ext <;> simp [add_comm]
/-- Coordinatewise real vector space structure on `SoftBilinearVars r q t n`. -/
instance instModule : Module ℝ (SoftBilinearVars r q t n) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp
end SoftBilinearVars

end BlockStructures

/-! ### 4. Soft-Constrained GMM Steering NLP and Bilinear Program Reduction -/

section SoftNlpAndBilinear

variable {N n m r q t : ℕ}

/-- Finite-dimensional NLP feasibility predicate for soft-constrained GMM density steering over
randomized policies in $\Pi_r$ with `q`-component terminal Gaussian mixture parameters. -/
def IsSoftNlpFeasible (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n)
    (gd : GaussianMixture t n) (pN : Fin q → ℝ) (muN : Fin q → EuclideanSpace ℝ (Fin n))
    (SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ) (beta : Matrix (Fin q) (Fin t) ℝ)
    (lam : Matrix (Fin r) (Fin q) ℝ) (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) : Prop :=
  IsRowStochastic lam ∧ (∀ j, ∑ i, g₀.realWeights i * lam i j = pN j) ∧
    (∀ i j, uBar i j ∈ meanSteeringFeasible sys (g₀.means i) (muN j)) ∧
    (∀ i j, L i j ∈ covSteeringFeasible sys (g₀.covs i) (SigmaN j)) ∧
    beta ∈ transportPolytope pN gd.realWeights
theorem isSoftNlpFeasible_def (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n)
    (gd : GaussianMixture t n) (pN : Fin q → ℝ) (muN : Fin q → EuclideanSpace ℝ (Fin n))
    (SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ) (beta : Matrix (Fin q) (Fin t) ℝ)
    (lam : Matrix (Fin r) (Fin q) ℝ) (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    IsSoftNlpFeasible sys g₀ gd pN muN SigmaN beta lam uBar L =
      (IsRowStochastic lam ∧ (∀ j, ∑ i, g₀.realWeights i * lam i j = pN j) ∧
        (∀ i j, uBar i j ∈ meanSteeringFeasible sys (g₀.means i) (muN j)) ∧
        (∀ i j, L i j ∈ covSteeringFeasible sys (g₀.covs i) (SigmaN j)) ∧
        beta ∈ transportPolytope pN gd.realWeights) := by rfl
@[simp, grind =] theorem isSoftNlpFeasible_iff {sys : LinearDynamics N n m}
    {g₀ : GaussianMixture r n} {gd : GaussianMixture t n} {pN : Fin q → ℝ}
    {muN : Fin q → EuclideanSpace ℝ (Fin n)} {SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ}
    {beta : Matrix (Fin q) (Fin t) ℝ} {lam : Matrix (Fin r) (Fin q) ℝ}
    {uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m)}
    {L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ} :
    IsSoftNlpFeasible sys g₀ gd pN muN SigmaN beta lam uBar L ↔
      IsRowStochastic lam ∧ (∀ j, ∑ i, g₀.realWeights i * lam i j = pN j) ∧
        (∀ i j, uBar i j ∈ meanSteeringFeasible sys (g₀.means i) (muN j)) ∧
        (∀ i j, L i j ∈ covSteeringFeasible sys (g₀.covs i) (SigmaN j)) ∧
        beta ∈ transportPolytope pN gd.realWeights := by rfl

/-- Finite-dimensional NLP objective $\mathcal{J}_2(\mathcal{S}_2)$ for soft-constrained GMM
density steering, pairing `beta i j` with the terminal-to-desired Gaussian Bures cost
$W_{\mathcal{N}}^2(\mu_i^N, \Sigma_i^N, \mu_j^d, \Sigma_j^d)$ across `(i, j) : Fin q × Fin t`
(matching the coupling marginal constraint on $\beta$ and the reduced objective $\mathcal{J}_3$,
and resolving the inline subscript slip in the first display of $\mathcal{J}_2$). -/
def softNlpObj (sys : LinearDynamics N n m) (cost : QuadraticCost N n m) (κ : ℝ)
    (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) (muN : Fin q → EuclideanSpace ℝ (Fin n))
    (SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ) (beta : Matrix (Fin q) (Fin t) ℝ)
    (lam : Matrix (Fin r) (Fin q) ℝ) (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j *
      (meanSteeringObj sys cost (g₀.means i) (uBar i j) +
        covSteeringObj sys cost (g₀.covs i) (L i j)) +
    κ * ∑ i : Fin q, ∑ j : Fin t, beta i j *
      TauCeti.gaussianWassersteinSq (muN i) (gd.means j) (SigmaN i) (gd.covs j)
theorem softNlpObj_def (sys : LinearDynamics N n m) (cost : QuadraticCost N n m) (κ : ℝ)
    (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) (muN : Fin q → EuclideanSpace ℝ (Fin n))
    (SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ) (beta : Matrix (Fin q) (Fin t) ℝ)
    (lam : Matrix (Fin r) (Fin q) ℝ) (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    softNlpObj sys cost κ g₀ gd muN SigmaN beta lam uBar L =
      ∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j *
          (meanSteeringObj sys cost (g₀.means i) (uBar i j) +
            covSteeringObj sys cost (g₀.covs i) (L i j)) +
        κ * ∑ i : Fin q, ∑ j : Fin t, beta i j *
          TauCeti.gaussianWassersteinSq (muN i) (gd.means j) (SigmaN i) (gd.covs j) := by rfl

/-- Reduced finite-dimensional objective $\mathcal{J}_3(\mathcal{S}_2')$ obtained after solving
each component Gaussian mean and covariance steering subproblem analytically. -/
def softReducedObj (sys : LinearDynamics N n m) (cost : QuadraticCost N n m) (κ : ℝ)
    (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) (muN : Fin q → EuclideanSpace ℝ (Fin n))
    (SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ) (beta : Matrix (Fin q) (Fin t) ℝ)
    (lam : Matrix (Fin r) (Fin q) ℝ) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j *
      (optMeanVal sys cost (g₀.means i) (muN j) + optCovVal sys cost (g₀.covs i) (SigmaN j)) +
    κ * ∑ i : Fin q, ∑ j : Fin t, beta i j *
      TauCeti.gaussianWassersteinSq (muN i) (gd.means j) (SigmaN i) (gd.covs j)
theorem softReducedObj_def (sys : LinearDynamics N n m) (cost : QuadraticCost N n m) (κ : ℝ)
    (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) (muN : Fin q → EuclideanSpace ℝ (Fin n))
    (SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ) (beta : Matrix (Fin q) (Fin t) ℝ)
    (lam : Matrix (Fin r) (Fin q) ℝ) :
    softReducedObj sys cost κ g₀ gd muN SigmaN beta lam =
      ∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j *
          (optMeanVal sys cost (g₀.means i) (muN j) + optCovVal sys cost (g₀.covs i) (SigmaN j)) +
        κ * ∑ i : Fin q, ∑ j : Fin t, beta i j *
          TauCeti.gaussianWassersteinSq (muN i) (gd.means j) (SigmaN i) (gd.covs j) := by rfl

/-- Bilinear objective $\mathrm{tr}(C^\top \tilde{\lambda}) + \kappa \mathrm{tr}(T^\top \beta)$
of the soft-constrained GMM steering bilinear program. -/
def softBilinearObj (κ : ℝ) (S : SoftBilinearVars r q t n) : ℝ :=
  (S.b1.Cᵀ * S.b2.lamTilde).trace + κ * (S.b1.Tᵀ * S.b2.beta).trace
theorem softBilinearObj_def (κ : ℝ) (S : SoftBilinearVars r q t n) :
    softBilinearObj κ S =
      (S.b1.Cᵀ * S.b2.lamTilde).trace + κ * (S.b1.Tᵀ * S.b2.beta).trace := by rfl

/-- Convex SDP epigraph feasibility predicate on `SoftBlock1 r q t n`, pairing $\Theta_6$ with
terminal covariance $\Sigma_j^N$ and $\Theta_7$ with initial covariance $\Sigma_i^0$ via
`covSteeringSdpObj`. -/
def IsSoftBilinearBlock1Feasible (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) (b1 : SoftBlock1 r q t n) : Prop :=
  (∀ i j, optMeanVal sys cost (g₀.means i) (b1.muN j) +
      covSteeringSdpObj sys cost (g₀.covs i) (b1.SigmaN j) (b1.L i j) ≤ b1.C i j) ∧
    (∀ i j, b1.L i j ∈ twoSidedSdpFeasible (theta8Mat sys cost) (b1.SigmaN j) (g₀.covs i)) ∧
    (∀ i j, ‖gd.means j - b1.muN i‖ ^ 2 + (b1.SigmaN i).trace + (gd.covs j).trace +
      (b1.Y i j + (b1.Y i j)ᵀ).trace ≤ b1.T i j) ∧
    (∀ i j, (Matrix.fromBlocks (b1.SigmaN i) (b1.Y i j) (b1.Y i j)ᵀ (gd.covs j)).PosSemidef)
theorem isSoftBilinearBlock1Feasible_def (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) (b1 : SoftBlock1 r q t n) :
    IsSoftBilinearBlock1Feasible sys cost g₀ gd b1 =
      ((∀ i j, optMeanVal sys cost (g₀.means i) (b1.muN j) +
          covSteeringSdpObj sys cost (g₀.covs i) (b1.SigmaN j) (b1.L i j) ≤ b1.C i j) ∧
        (∀ i j, b1.L i j ∈ twoSidedSdpFeasible (theta8Mat sys cost) (b1.SigmaN j) (g₀.covs i)) ∧
        (∀ i j, ‖gd.means j - b1.muN i‖ ^ 2 + (b1.SigmaN i).trace + (gd.covs j).trace +
          (b1.Y i j + (b1.Y i j)ᵀ).trace ≤ b1.T i j) ∧
        (∀ i j, (Matrix.fromBlocks (b1.SigmaN i) (b1.Y i j) (b1.Y i j)ᵀ (gd.covs j)).PosSemidef)) :=
  by rfl
@[simp, grind =] theorem isSoftBilinearBlock1Feasible_iff {sys : LinearDynamics N n m}
    {cost : QuadraticCost N n m} {g₀ : GaussianMixture r n} {gd : GaussianMixture t n}
    {b1 : SoftBlock1 r q t n} :
    IsSoftBilinearBlock1Feasible sys cost g₀ gd b1 ↔
      (∀ i j, optMeanVal sys cost (g₀.means i) (b1.muN j) +
          covSteeringSdpObj sys cost (g₀.covs i) (b1.SigmaN j) (b1.L i j) ≤ b1.C i j) ∧
        (∀ i j, b1.L i j ∈ twoSidedSdpFeasible (theta8Mat sys cost) (b1.SigmaN j) (g₀.covs i)) ∧
        (∀ i j, ‖gd.means j - b1.muN i‖ ^ 2 + (b1.SigmaN i).trace + (gd.covs j).trace +
          (b1.Y i j + (b1.Y i j)ᵀ).trace ≤ b1.T i j) ∧
        (∀ i j, (Matrix.fromBlocks (b1.SigmaN i) (b1.Y i j) (b1.Y i j)ᵀ (gd.covs j)).PosSemidef) :=
  by rfl

/-- Every terminal covariance `b1.SigmaN i` in a feasible `SoftBlock1` is positive semidefinite. -/
theorem posSemidef_SigmaN_of_isSoftBilinearBlock1Feasible {sys : LinearDynamics N n m}
    {cost : QuadraticCost N n m} {g₀ : GaussianMixture r n} {gd : GaussianMixture t n}
    {b1 : SoftBlock1 r q t n} (hb1 : IsSoftBilinearBlock1Feasible sys cost g₀ gd b1) (i : Fin q) :
    (b1.SigmaN i).PosSemidef :=
  posSemidef_of_fromBlocks_posSemidef_left
    ((isSoftBilinearBlock1Feasible_iff.mp hb1).2.2.2 i ⟨0, gd.r_pos⟩)

/-- Linear transportation-polytope feasibility predicate on `SoftBlock2 r q t`. -/
def IsSoftBilinearBlock2Feasible (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (b2 : SoftBlock2 r q t) : Prop :=
  b2.lamTilde ∈ transportPolytope g₀.realWeights b2.pN ∧
    b2.beta ∈ transportPolytope b2.pN gd.realWeights
theorem isSoftBilinearBlock2Feasible_def (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (b2 : SoftBlock2 r q t) : IsSoftBilinearBlock2Feasible g₀ gd b2 =
      (b2.lamTilde ∈ transportPolytope g₀.realWeights b2.pN ∧
        b2.beta ∈ transportPolytope b2.pN gd.realWeights) := by rfl
@[simp, grind =] theorem isSoftBilinearBlock2Feasible_iff {g₀ : GaussianMixture r n}
    {gd : GaussianMixture t n} {b2 : SoftBlock2 r q t} :
    IsSoftBilinearBlock2Feasible g₀ gd b2 ↔
      b2.lamTilde ∈ transportPolytope g₀.realWeights b2.pN ∧
        b2.beta ∈ transportPolytope b2.pN gd.realWeights := by rfl

/-- Terminal weight vector `b2.pN` of any feasible `SoftBlock2` forms a valid `IsWeightVec`. -/
theorem isWeightVec_pN_of_isSoftBilinearBlock2Feasible {g₀ : GaussianMixture r n}
    {gd : GaussianMixture t n} {b2 : SoftBlock2 r q t}
    (hb2 : IsSoftBilinearBlock2Feasible g₀ gd b2) : IsWeightVec b2.pN :=
  isWeightVec_of_mem_transportPolytope_right g₀.isWeightVec_realWeights
    (isSoftBilinearBlock2Feasible_iff.mp hb2).1

/-- Joint feasibility predicate for the soft-constrained GMM steering bilinear program. -/
def IsSoftBilinearFeasible (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) (S : SoftBilinearVars r q t n) : Prop :=
  IsSoftBilinearBlock1Feasible sys cost g₀ gd S.b1 ∧ IsSoftBilinearBlock2Feasible g₀ gd S.b2
theorem isSoftBilinearFeasible_def (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) (S : SoftBilinearVars r q t n) :
    IsSoftBilinearFeasible sys cost g₀ gd S =
      (IsSoftBilinearBlock1Feasible sys cost g₀ gd S.b1 ∧
        IsSoftBilinearBlock2Feasible g₀ gd S.b2) := by rfl
@[simp, grind =] theorem isSoftBilinearFeasible_iff {sys : LinearDynamics N n m}
    {cost : QuadraticCost N n m} {g₀ : GaussianMixture r n} {gd : GaussianMixture t n}
    {S : SoftBilinearVars r q t n} : IsSoftBilinearFeasible sys cost g₀ gd S ↔
      IsSoftBilinearBlock1Feasible sys cost g₀ gd S.b1 ∧
        IsSoftBilinearBlock2Feasible g₀ gd S.b2 := by rfl

/-- Epigraph lower-bound inequalities on `b1.C i j` and `b1.T i j` for any feasible `SoftBlock1`. -/
theorem softBilinear_tight_bounds {sys : LinearDynamics N n m} {cost : QuadraticCost N n m}
    {g₀ : GaussianMixture r n} {gd : GaussianMixture t n} {b1 : SoftBlock1 r q t n}
    (hb1 : IsSoftBilinearBlock1Feasible sys cost g₀ gd b1) :
    (∀ i j, optMeanVal sys cost (g₀.means i) (b1.muN j) +
        optCovVal sys cost (g₀.covs i) (b1.SigmaN j) ≤ b1.C i j) ∧
      (∀ i j, TauCeti.gaussianWassersteinSq (b1.muN i) (gd.means j) (b1.SigmaN i) (gd.covs j) ≤
        b1.T i j) := by
  have hPSD := posSemidef_SigmaN_of_isSoftBilinearBlock1Feasible hb1
  rw [isSoftBilinearBlock1Feasible_iff] at hb1
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · linarith [hb1.1 i j, (isLeast_covSteeringSdpObj sys cost (g₀.posSemidef i) (hPSD j)).2
      ⟨b1.L i j, hb1.2.1 i j, rfl⟩]
  · linarith [hb1.2.2.1 i j, (isLeast_bures_sdp_epigraph (b1.muN i) (gd.means j) (hPSD i)
      (gd.posSemidef j)).2 ⟨b1.Y i j, hb1.2.2.2 i j, rfl⟩]

/-- Tightness attainment: for any terminal component means `muN` and positive-semidefinite
covariances `SigmaN`, there exist `(C, T, L, Y)` forming a feasible `SoftBlock1` with exact
equality $C_{i,j} = J_{\mathrm{mean}}^\star + J_{\mathrm{cov}}^\star$ and
$T_{i,j} = W_{\mathcal{N}}^2$. -/
theorem exists_softBilinear_tight_update (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (muN : Fin q → EuclideanSpace ℝ (Fin n)) (SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hPSD : ∀ i, (SigmaN i).PosSemidef) :
    ∃ b1 : SoftBlock1 r q t n, b1.muN = muN ∧ b1.SigmaN = SigmaN ∧
      IsSoftBilinearBlock1Feasible sys cost g₀ gd b1 ∧
      (∀ i j, b1.C i j = optMeanVal sys cost (g₀.means i) (muN j) +
        optCovVal sys cost (g₀.covs i) (SigmaN j)) ∧
      (∀ i j, b1.T i j =
        TauCeti.gaussianWassersteinSq (muN i) (gd.means j) (SigmaN i) (gd.covs j)) := by
  choose L hL_feas hL_val using fun (i : Fin r) (j : Fin q) ↦
    (isLeast_covSteeringSdpObj sys cost (g₀.posSemidef i) (hPSD j)).1
  choose Y hY_feas hY_val using fun (i : Fin q) (j : Fin t) ↦
    (isLeast_bures_sdp_epigraph (muN i) (gd.means j) (hPSD i) (gd.posSemidef j)).1
  dsimp only at hL_val hY_val
  let C := Matrix.of fun i j ↦
    optMeanVal sys cost (g₀.means i) (muN j) + optCovVal sys cost (g₀.covs i) (SigmaN j)
  let T := Matrix.of fun i j ↦
    TauCeti.gaussianWassersteinSq (muN i) (gd.means j) (SigmaN i) (gd.covs j)
  refine ⟨⟨C, T, L, Y, muN, SigmaN⟩, rfl, rfl, isSoftBilinearBlock1Feasible_iff.mpr
    ⟨fun i j ↦ ?_, hL_feas, fun i j ↦ ?_, hY_feas⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · dsimp only [C]; rw [Matrix.of_apply, hL_val i j]
  · dsimp only [T]; rw [Matrix.of_apply, hY_val i j]

/-- Forward reduction for soft-constrained GMM steering: any policy in $\Pi_r$ steering `g₀`
componentwise to `gN` lifts to a feasible bilinear tuple `S` with
`softBilinearObj κ S ≤ softGmmPolicyObjective sys cost κ g₀ gN gd (gmmPolicyKernel g₀ lam uBar L)`.
-/
theorem softBilinear_of_softPolicy {sys : LinearDynamics N n m} (hctrl : sys.IsControllable)
    (cost : QuadraticCost N n m) (κ : ℝ) {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef)
    (gN : GaussianMixture q n) (gd : GaussianMixture t n) {lam : Matrix (Fin r) (Fin q) ℝ}
    (hlam : IsRowStochastic lam) {uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m)}
    {L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ}
    (hweights : ∀ j, gN.realWeights j = ∑ i, g₀.realWeights i * lam i j)
    (hmeans : ∀ i j, uBar i j ∈ meanSteeringFeasible sys (g₀.means i) (gN.means j))
    (hcovs : ∀ i j, L i j ∈ covSteeringFeasible sys (g₀.covs i) (gN.covs j)) :
    ∃ S : SoftBilinearVars r q t n,
      S.b1.muN = gN.means ∧ S.b1.SigmaN = gN.covs ∧ S.b2.pN = gN.realWeights ∧
      IsSoftBilinearFeasible sys cost g₀ gd S ∧
      (S.b1.Cᵀ * S.b2.lamTilde).trace ≤
        expectedTotalCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) ∧
      (S.b1.Tᵀ * S.b2.beta).trace = gmmWassersteinSq gN gd ∧
      softBilinearObj κ S ≤
        softGmmPolicyObjective sys cost κ g₀ gN gd (gmmPolicyKernel g₀ lam uBar L) := by
  obtain ⟨b1, hmu, hSig, hb1_feas, hC_eq, hT_eq⟩ :=
    exists_softBilinear_tight_update sys cost g₀ gd gN.means gN.covs gN.posSemidef
  obtain ⟨beta, hbeta_mem, -, hbeta_val⟩ := exists_isMinOn_gmmWassersteinSq gN gd
  let lamTilde := Matrix.of fun i j ↦ g₀.realWeights i * lam i j
  have hlamTilde_mem : lamTilde ∈ transportPolytope g₀.realWeights gN.realWeights :=
    mem_transportPolytope_iff.mpr
      ⟨fun i j ↦ mul_nonneg (g₀.isWeightVec_realWeights.nonneg i) (hlam.1 i j),
        fun i ↦ by simp only [lamTilde, Matrix.of_apply, ← Finset.mul_sum, hlam.2 i, mul_one],
        fun j ↦ (hweights j).symm⟩
  let S : SoftBilinearVars r q t n := ⟨b1, ⟨lamTilde, beta, gN.realWeights⟩⟩
  have hfeas : IsSoftBilinearFeasible sys cost g₀ gd S := isSoftBilinearFeasible_iff.mpr
    ⟨hb1_feas, isSoftBilinearBlock2Feasible_iff.mpr ⟨hlamTilde_mem, hbeta_mem⟩⟩
  have htrC : (S.b1.Cᵀ * S.b2.lamTilde).trace ≤
      expectedTotalCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) := by
    rw [trace_transpose_mul_eq_discreteOMTObj, discreteOMTObj_def,
      expectedTotalCost_gmmPolicyKernel_eq_sum_mean_add_cov sys cost hg₀ hlam uBar L]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    dsimp only [S, lamTilde]; rw [Matrix.of_apply, hC_eq i j]
    exact mul_le_mul_of_nonneg_left (add_le_add
      ((isLeast_meanSteeringObj hctrl cost (g₀.means i) (gN.means j)).2
        ⟨uBar i j, hmeans i j, rfl⟩)
      ((isLeast_covSteeringObj hctrl cost (hg₀ i) (gN.posSemidef j)).2 ⟨L i j, hcovs i j, rfl⟩))
      (mul_nonneg (g₀.isWeightVec_realWeights.nonneg i) (hlam.1 i j))
  have htrT : (S.b1.Tᵀ * S.b2.beta).trace = gmmWassersteinSq gN gd := by
    rw [trace_transpose_mul_eq_discreteOMTObj, hbeta_val, discreteOMTObj_def, discreteOMTObj_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [S]; rw [hT_eq i j, gmmCostMatrix_apply]
  refine ⟨S, hmu, hSig, rfl, hfeas, htrC, htrT, ?_⟩
  rw [softBilinearObj_def, softGmmPolicyObjective_def, htrT]; linarith

/-- Reverse policy extraction for soft-constrained GMM steering: any feasible bilinear tuple `S`
induces a terminal `GaussianMixture q n` and policy `gmmPolicyKernel g₀ lam uBar L_gain` steering
`g₀.toMeasure` to `gN.toMeasure` with objective bounded above by `softReducedObj` and
`softBilinearObj κ S`. -/
theorem softPolicy_of_softBilinear {sys : LinearDynamics N n m} (hctrl : sys.IsControllable)
    (cost : QuadraticCost N n m) {κ : ℝ} (hκ : 0 ≤ κ) {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef)
    (hg₀w : g₀.IsPosWeights) (gd : GaussianMixture t n) {S : SoftBilinearVars r q t n}
    (hS : IsSoftBilinearFeasible sys cost g₀ gd S) :
    let hpN := isWeightVec_pN_of_isSoftBilinearBlock2Feasible (isSoftBilinearFeasible_iff.mp hS).2
    let hPSD := posSemidef_SigmaN_of_isSoftBilinearBlock1Feasible
      (isSoftBilinearFeasible_iff.mp hS).1
    let gN := mkGaussianMixture hpN S.b1.muN S.b1.SigmaN hPSD
    let lam := divWeights g₀.realWeights S.b2.lamTilde
    let uBar := fun i j ↦ optMeanControl sys cost (g₀.means i) (S.b1.muN j)
    ∃ L_gain : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ,
      IsSoftNlpFeasible sys g₀ gd S.b2.pN S.b1.muN S.b1.SigmaN S.b2.beta lam uBar L_gain ∧
      terminalStateLaw sys g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L_gain) = gN.toMeasure ∧
      expectedTotalCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L_gain) ≤
        (S.b1.Cᵀ * S.b2.lamTilde).trace ∧
      gmmWassersteinSq gN gd ≤ (S.b1.Tᵀ * S.b2.beta).trace ∧
      softGmmPolicyObjective sys cost κ g₀ gN gd (gmmPolicyKernel g₀ lam uBar L_gain) ≤
        softReducedObj sys cost κ g₀ gd S.b1.muN S.b1.SigmaN S.b2.beta lam ∧
      softReducedObj sys cost κ g₀ gd S.b1.muN S.b1.SigmaN S.b2.beta lam ≤
        softBilinearObj κ S := by
  intro hpN hPSD gN lam uBar
  obtain ⟨hb1, hb2⟩ := isSoftBilinearFeasible_iff.mp hS
  obtain ⟨hC_bd, hT_bd⟩ := softBilinear_tight_bounds hb1
  obtain ⟨hlamTilde, hbeta⟩ := isSoftBilinearBlock2Feasible_iff.mp hb2
  obtain ⟨hlam_stoch, hlam_prod⟩ :=
    isRowStochastic_divWeights (GaussianMixture.isPosWeights_iff.mp hg₀w) hlamTilde
  choose L_gain hL_feas hL_val using fun (i : Fin r) (j : Fin q) ↦
    (isLeast_covSteeringObj hctrl cost (hg₀ i) (hPSD j)).1
  have hlamTilde' := mem_transportPolytope_iff.mp hlamTilde
  have hbeta' := mem_transportPolytope_iff.mp hbeta
  have hweights : ∀ j, ∑ i, g₀.realWeights i * lam i j = S.b2.pN j := fun j ↦ by
    dsimp only [lam]; simp_rw [hlam_prod _ j]; exact hlamTilde'.2.2 j
  have hnlp : IsSoftNlpFeasible sys g₀ gd S.b2.pN S.b1.muN S.b1.SigmaN S.b2.beta lam uBar L_gain :=
    isSoftNlpFeasible_iff.mpr ⟨hlam_stoch, hweights,
      fun i j ↦ optMeanControl_mem_meanSteeringFeasible hctrl cost (g₀.means i) (S.b1.muN j),
      hL_feas, hbeta⟩
  have hterm : terminalStateLaw sys g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L_gain) =
      gN.toMeasure := by
    refine terminalStateLaw_gmmPolicyKernel sys hg₀ hlam_stoch uBar L_gain
      (fun j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_)
    · rw [mkGaussianMixture_realWeights]; exact (hweights j).symm
    · rw [mkGaussianMixture_means]; exact mem_meanSteeringFeasible_iff.mp
        (optMeanControl_mem_meanSteeringFeasible hctrl cost (g₀.means i) (S.b1.muN j))
    · rw [mkGaussianMixture_covs, gmmClosedLoopMat_def]
      exact mem_covSteeringFeasible_iff.mp (hL_feas i j)
  have hexp_eq : expectedTotalCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L_gain) =
      ∑ i, ∑ j, g₀.realWeights i * lam i j *
        (optMeanVal sys cost (g₀.means i) (S.b1.muN j) +
          optCovVal sys cost (g₀.covs i) (S.b1.SigmaN j)) := by
    rw [expectedTotalCost_gmmPolicyKernel_eq_sum_mean_add_cov sys cost hg₀ hlam_stoch uBar L_gain]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [uBar]; rw [← optMeanVal_def, hL_val i j]
  have hexp_le : expectedTotalCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L_gain) ≤
      (S.b1.Cᵀ * S.b2.lamTilde).trace := by
    rw [hexp_eq, trace_transpose_mul_eq_discreteOMTObj, discreteOMTObj_def]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    dsimp only [lam]; rw [hlam_prod i j]
    exact mul_le_mul_of_nonneg_left (hC_bd i j) (hlamTilde'.1 i j)
  have hbeta_gN : S.b2.beta ∈ transportPolytope gN.realWeights gd.realWeights :=
    (mkGaussianMixture_realWeights_eq hpN S.b1.muN S.b1.SigmaN hPSD).symm ▸ hbeta
  have hwass_le_sum : gmmWassersteinSq gN gd ≤ ∑ i, ∑ j, S.b2.beta i j *
      TauCeti.gaussianWassersteinSq (S.b1.muN i) (gd.means j) (S.b1.SigmaN i) (gd.covs j) := by
    rw [gmmWassersteinSq_def]; refine (discreteOMTVal_le_of_mem hbeta_gN).trans_eq ?_
    rw [discreteOMTObj_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [gmmCostMatrix_apply, mkGaussianMixture_means, mkGaussianMixture_covs]
  have hsum_le_trT : ∑ i, ∑ j, S.b2.beta i j *
        TauCeti.gaussianWassersteinSq (S.b1.muN i) (gd.means j) (S.b1.SigmaN i) (gd.covs j) ≤
      (S.b1.Tᵀ * S.b2.beta).trace := by
    rw [trace_transpose_mul_eq_discreteOMTObj, discreteOMTObj_def]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hT_bd i j) (hbeta'.1 i j)
  refine ⟨L_gain, hnlp, hterm, hexp_le, hwass_le_sum.trans hsum_le_trT, ?_, ?_⟩
  · rw [softGmmPolicyObjective_def, softReducedObj_def, hexp_eq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hwass_le_sum hκ)
  · rw [softReducedObj_def, softBilinearObj_def, ← hexp_eq]
    exact add_le_add hexp_le (mul_le_mul_of_nonneg_left hsum_le_trT hκ)

/-- Optimality equivalence for soft-constrained GMM density steering: at any global minimizer
`SStar` of `softBilinearObj κ` over `IsSoftBilinearFeasible`, the extracted policy in $\Pi_r$
achieves exact value `softBilinearObj κ SStar` and globally minimizes `softGmmPolicyObjective`
over all component-steering policies in $\Pi_r$. -/
theorem softPolicy_optimal_of_softBilinear_isMinOn {sys : LinearDynamics N n m}
    (hctrl : sys.IsControllable) (cost : QuadraticCost N n m) {κ : ℝ} (hκ : 0 ≤ κ)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) (hg₀w : g₀.IsPosWeights)
    (gd : GaussianMixture t n) {SStar : SoftBilinearVars r q t n}
    (hfeas : IsSoftBilinearFeasible sys cost g₀ gd SStar)
    (hmin : IsMinOn (softBilinearObj κ) {S | IsSoftBilinearFeasible sys cost g₀ gd S} SStar) :
    let hpN := isWeightVec_pN_of_isSoftBilinearBlock2Feasible
      (isSoftBilinearFeasible_iff.mp hfeas).2
    let hPSD := posSemidef_SigmaN_of_isSoftBilinearBlock1Feasible
      (isSoftBilinearFeasible_iff.mp hfeas).1
    let gNStar := mkGaussianMixture hpN SStar.b1.muN SStar.b1.SigmaN hPSD
    let lamStar := divWeights g₀.realWeights SStar.b2.lamTilde
    let uBarStar := fun i j ↦ optMeanControl sys cost (g₀.means i) (SStar.b1.muN j)
    ∃ LStar : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ,
      terminalStateLaw sys g₀.toMeasure (gmmPolicyKernel g₀ lamStar uBarStar LStar) =
        gNStar.toMeasure ∧
      softGmmPolicyObjective sys cost κ g₀ gNStar gd
          (gmmPolicyKernel g₀ lamStar uBarStar LStar) = softBilinearObj κ SStar ∧
      ∀ (gN : GaussianMixture q n) (lam : Matrix (Fin r) (Fin q) ℝ)
        (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
        (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ),
        IsRowStochastic lam →
        (∀ j, gN.realWeights j = ∑ i, g₀.realWeights i * lam i j) →
        (∀ i j, uBar i j ∈ meanSteeringFeasible sys (g₀.means i) (gN.means j)) →
        (∀ i j, L i j ∈ covSteeringFeasible sys (g₀.covs i) (gN.covs j)) →
        softGmmPolicyObjective sys cost κ g₀ gNStar gd
            (gmmPolicyKernel g₀ lamStar uBarStar LStar) ≤
          softGmmPolicyObjective sys cost κ g₀ gN gd (gmmPolicyKernel g₀ lam uBar L) := by
  intro hpN hPSD gNStar lamStar uBarStar
  obtain ⟨LStar, hnlp, hterm, -, -, hle_red, hred_le⟩ :=
    softPolicy_of_softBilinear hctrl cost hκ hg₀ hg₀w gd hfeas
  have hnlp' := isSoftNlpFeasible_iff.mp hnlp
  obtain ⟨S', -, -, -, hS'_feas, -, -, hS'_le⟩ :=
    softBilinear_of_softPolicy hctrl cost κ hg₀ gNStar gd hnlp'.1
      (fun j ↦ by rw [mkGaussianMixture_realWeights]; exact (hnlp'.2.1 j).symm)
      (fun i j ↦ by rw [mkGaussianMixture_means]; exact hnlp'.2.2.1 i j)
      (fun i j ↦ by rw [mkGaussianMixture_covs]; exact hnlp'.2.2.2.1 i j)
  have heq : softGmmPolicyObjective sys cost κ g₀ gNStar gd
      (gmmPolicyKernel g₀ lamStar uBarStar LStar) = softBilinearObj κ SStar :=
    le_antisymm (hle_red.trans hred_le) ((hmin hS'_feas).trans hS'_le)
  refine ⟨LStar, hterm, heq, fun gN lam uBar L hlam hw hm hc ↦ ?_⟩
  obtain ⟨S, -, -, -, hS_feas, -, -, hS_le⟩ :=
    softBilinear_of_softPolicy hctrl cost κ hg₀ gN gd hlam hw hm hc
  rw [heq]; exact (hmin hS_feas).trans hS_le

end SoftNlpAndBilinear

/-! ### 5. Total-Cost-Constrained GMM Steering NLP and Bilinear Program Reduction -/

section TotalNlpAndBilinear

variable {N n m r q t : ℕ}

/-- Finite-dimensional NLP feasibility predicate for total-cost-constrained GMM density steering
over $\Pi_r$. -/
def IsTotalNlpFeasible (sys : LinearDynamics N n m) (cost : QuadraticCost N n m) (κ : ℝ)
    (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) (pN : Fin q → ℝ)
    (muN : Fin q → EuclideanSpace ℝ (Fin n)) (SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (beta : Matrix (Fin q) (Fin t) ℝ) (lam : Matrix (Fin r) (Fin q) ℝ)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) : Prop :=
  IsSoftNlpFeasible sys g₀ gd pN muN SigmaN beta lam uBar L ∧
    ∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j *
      (meanSteeringObj sys cost (g₀.means i) (uBar i j) +
        covSteeringObj sys cost (g₀.covs i) (L i j)) ≤ κ
theorem isTotalNlpFeasible_def (sys : LinearDynamics N n m) (cost : QuadraticCost N n m) (κ : ℝ)
    (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) (pN : Fin q → ℝ)
    (muN : Fin q → EuclideanSpace ℝ (Fin n)) (SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (beta : Matrix (Fin q) (Fin t) ℝ) (lam : Matrix (Fin r) (Fin q) ℝ)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    IsTotalNlpFeasible sys cost κ g₀ gd pN muN SigmaN beta lam uBar L =
      (IsSoftNlpFeasible sys g₀ gd pN muN SigmaN beta lam uBar L ∧
        ∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j *
          (meanSteeringObj sys cost (g₀.means i) (uBar i j) +
            covSteeringObj sys cost (g₀.covs i) (L i j)) ≤ κ) := by rfl
@[simp, grind =] theorem isTotalNlpFeasible_iff {sys : LinearDynamics N n m}
    {cost : QuadraticCost N n m} {κ : ℝ} {g₀ : GaussianMixture r n} {gd : GaussianMixture t n}
    {pN : Fin q → ℝ} {muN : Fin q → EuclideanSpace ℝ (Fin n)}
    {SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ} {beta : Matrix (Fin q) (Fin t) ℝ}
    {lam : Matrix (Fin r) (Fin q) ℝ} {uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m)}
    {L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ} :
    IsTotalNlpFeasible sys cost κ g₀ gd pN muN SigmaN beta lam uBar L ↔
      IsSoftNlpFeasible sys g₀ gd pN muN SigmaN beta lam uBar L ∧
        ∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j *
          (meanSteeringObj sys cost (g₀.means i) (uBar i j) +
            covSteeringObj sys cost (g₀.covs i) (L i j)) ≤ κ := by rfl

/-- Finite-dimensional NLP objective $\mathcal{J}_4(\mathcal{S}_2)$ for total-cost-constrained GMM
density steering. -/
def totalNlpObj (gd : GaussianMixture t n) (muN : Fin q → EuclideanSpace ℝ (Fin n))
    (SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ) (beta : Matrix (Fin q) (Fin t) ℝ) : ℝ :=
  ∑ i : Fin q, ∑ j : Fin t, beta i j *
    TauCeti.gaussianWassersteinSq (muN i) (gd.means j) (SigmaN i) (gd.covs j)
theorem totalNlpObj_def (gd : GaussianMixture t n) (muN : Fin q → EuclideanSpace ℝ (Fin n))
    (SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ) (beta : Matrix (Fin q) (Fin t) ℝ) :
    totalNlpObj gd muN SigmaN beta = ∑ i : Fin q, ∑ j : Fin t, beta i j *
      TauCeti.gaussianWassersteinSq (muN i) (gd.means j) (SigmaN i) (gd.covs j) := by rfl

/-- Bilinear objective $\mathrm{tr}(T^\top \beta)$ of the total-cost-constrained GMM steering
bilinear program. -/
def totalBilinearObj (S : SoftBilinearVars r q t n) : ℝ := (S.b1.Tᵀ * S.b2.beta).trace
theorem totalBilinearObj_def (S : SoftBilinearVars r q t n) :
    totalBilinearObj S = (S.b1.Tᵀ * S.b2.beta).trace := by rfl

/-- Feasibility predicate for the total-cost-constrained GMM steering bilinear program. -/
def IsTotalBilinearFeasible (sys : LinearDynamics N n m) (cost : QuadraticCost N n m) (κ : ℝ)
    (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) (S : SoftBilinearVars r q t n) : Prop :=
  IsSoftBilinearFeasible sys cost g₀ gd S ∧ (S.b1.Cᵀ * S.b2.lamTilde).trace ≤ κ
theorem isTotalBilinearFeasible_def (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (κ : ℝ) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n) (S : SoftBilinearVars r q t n) :
    IsTotalBilinearFeasible sys cost κ g₀ gd S =
      (IsSoftBilinearFeasible sys cost g₀ gd S ∧ (S.b1.Cᵀ * S.b2.lamTilde).trace ≤ κ) := by rfl
@[simp, grind =] theorem isTotalBilinearFeasible_iff {sys : LinearDynamics N n m}
    {cost : QuadraticCost N n m} {κ : ℝ} {g₀ : GaussianMixture r n} {gd : GaussianMixture t n}
    {S : SoftBilinearVars r q t n} : IsTotalBilinearFeasible sys cost κ g₀ gd S ↔
      IsSoftBilinearFeasible sys cost g₀ gd S ∧ (S.b1.Cᵀ * S.b2.lamTilde).trace ≤ κ := by rfl

/-- Forward reduction for total-cost-constrained GMM steering: any policy in $\Pi_r$ steering `g₀`
componentwise to `gN` with `expectedTotalCost ≤ κ` lifts to a feasible `S` satisfying
`IsTotalBilinearFeasible` and `totalBilinearObj S = gmmWassersteinSq gN gd`. -/
theorem totalBilinear_of_totalPolicy {sys : LinearDynamics N n m} (hctrl : sys.IsControllable)
    (cost : QuadraticCost N n m) (κ : ℝ) {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef)
    (gN : GaussianMixture q n) (gd : GaussianMixture t n) {lam : Matrix (Fin r) (Fin q) ℝ}
    (hlam : IsRowStochastic lam) {uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m)}
    {L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ}
    (hweights : ∀ j, gN.realWeights j = ∑ i, g₀.realWeights i * lam i j)
    (hmeans : ∀ i j, uBar i j ∈ meanSteeringFeasible sys (g₀.means i) (gN.means j))
    (hcovs : ∀ i j, L i j ∈ covSteeringFeasible sys (g₀.covs i) (gN.covs j))
    (hcost : expectedTotalCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) ≤ κ) :
    ∃ S : SoftBilinearVars r q t n,
      S.b1.muN = gN.means ∧ S.b1.SigmaN = gN.covs ∧ S.b2.pN = gN.realWeights ∧
      IsTotalBilinearFeasible sys cost κ g₀ gd S ∧
      totalBilinearObj S = gmmWassersteinSq gN gd := by
  obtain ⟨S, hmu, hSig, hpN, hS_soft, htrC, htrT, -⟩ :=
    softBilinear_of_softPolicy hctrl cost 0 hg₀ gN gd hlam hweights hmeans hcovs
  exact ⟨S, hmu, hSig, hpN, isTotalBilinearFeasible_iff.mpr ⟨hS_soft, htrC.trans hcost⟩, htrT⟩

/-- Reverse policy extraction for total-cost-constrained GMM steering: any `S` satisfying
`IsTotalBilinearFeasible` yields `gN` and a policy `gmmPolicyKernel g₀ lam uBar L_gain` satisfying
`IsTotalCostGmmPolicyFeasible sys cost κ g₀ gN` and `gmmWassersteinSq gN gd ≤ totalBilinearObj S`.
-/
theorem totalPolicy_of_totalBilinear {sys : LinearDynamics N n m} (hctrl : sys.IsControllable)
    (cost : QuadraticCost N n m) (κ : ℝ) {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef)
    (hg₀w : g₀.IsPosWeights) (gd : GaussianMixture t n) {S : SoftBilinearVars r q t n}
    (hS : IsTotalBilinearFeasible sys cost κ g₀ gd S) :
    let hpN := isWeightVec_pN_of_isSoftBilinearBlock2Feasible
      (isSoftBilinearFeasible_iff.mp (isTotalBilinearFeasible_iff.mp hS).1).2
    let hPSD := posSemidef_SigmaN_of_isSoftBilinearBlock1Feasible
      (isSoftBilinearFeasible_iff.mp (isTotalBilinearFeasible_iff.mp hS).1).1
    let gN := mkGaussianMixture hpN S.b1.muN S.b1.SigmaN hPSD
    let lam := divWeights g₀.realWeights S.b2.lamTilde
    let uBar := fun i j ↦ optMeanControl sys cost (g₀.means i) (S.b1.muN j)
    ∃ L_gain : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ,
      IsTotalNlpFeasible sys cost κ g₀ gd S.b2.pN S.b1.muN S.b1.SigmaN S.b2.beta lam uBar L_gain ∧
      IsTotalCostGmmPolicyFeasible sys cost κ g₀ gN (gmmPolicyKernel g₀ lam uBar L_gain) ∧
      gmmWassersteinSq gN gd ≤ totalNlpObj gd S.b1.muN S.b1.SigmaN S.b2.beta ∧
      totalNlpObj gd S.b1.muN S.b1.SigmaN S.b2.beta ≤ totalBilinearObj S := by
  intro hpN hPSD gN lam uBar
  obtain ⟨hS_soft, htrC_κ⟩ := isTotalBilinearFeasible_iff.mp hS
  obtain ⟨L_gain, hnlp_soft, hterm, hexp_le, -, -, -⟩ :=
    softPolicy_of_softBilinear hctrl cost le_rfl hg₀ hg₀w gd hS_soft
  have hlam_stoch := (isSoftNlpFeasible_iff.mp hnlp_soft).1
  have hexp_κ := hexp_le.trans htrC_κ
  have hnlp_tot :
      IsTotalNlpFeasible sys cost κ g₀ gd S.b2.pN S.b1.muN S.b1.SigmaN S.b2.beta lam uBar L_gain :=
    isTotalNlpFeasible_iff.mpr ⟨hnlp_soft, by
      rwa [← expectedTotalCost_gmmPolicyKernel_eq_sum_mean_add_cov sys cost hg₀ hlam_stoch
        uBar L_gain]⟩
  have hpol_feas :
      IsTotalCostGmmPolicyFeasible sys cost κ g₀ gN (gmmPolicyKernel g₀ lam uBar L_gain) :=
    isTotalCostGmmPolicyFeasible_iff.mpr
      ⟨isMarkovKernel_gmmPolicyKernel hg₀ hlam_stoch uBar L_gain,
        memLp_two_jointPolicyMeasure_gmmPolicyKernel hg₀ hlam_stoch uBar L_gain, hterm, hexp_κ⟩
  obtain ⟨hb1, hb2⟩ := isSoftBilinearFeasible_iff.mp hS_soft
  obtain ⟨-, hT_bd⟩ := softBilinear_tight_bounds hb1
  have hbeta := (isSoftBilinearBlock2Feasible_iff.mp hb2).2
  have hbeta_gN : S.b2.beta ∈ transportPolytope gN.realWeights gd.realWeights := by
    rwa [mkGaussianMixture_realWeights_eq]
  refine ⟨L_gain, hnlp_tot, hpol_feas, ?_, ?_⟩
  · rw [gmmWassersteinSq_def, totalNlpObj_def]
    refine (discreteOMTVal_le_of_mem hbeta_gN).trans_eq ?_
    rw [discreteOMTObj_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [gmmCostMatrix_apply, mkGaussianMixture_means, mkGaussianMixture_covs]
  · rw [totalNlpObj_def, totalBilinearObj_def, trace_transpose_mul_eq_discreteOMTObj,
      discreteOMTObj_def]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hT_bd i j) ((mem_transportPolytope_iff.mp hbeta).1 i j)

/-- Optimality equivalence for total-cost-constrained GMM density steering: any global minimizer
`SStar` of `totalBilinearObj` over `IsTotalBilinearFeasible` yields a feasible policy in $\Pi_r$
achieving `gmmWassersteinSq gNStar gd = totalBilinearObj SStar` and globally minimizing
`gmmWassersteinSq` over all total-cost-feasible component-steering policies in $\Pi_r$. -/
theorem totalPolicy_optimal_of_totalBilinear_isMinOn {sys : LinearDynamics N n m}
    (hctrl : sys.IsControllable) (cost : QuadraticCost N n m) (κ : ℝ)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) (hg₀w : g₀.IsPosWeights)
    (gd : GaussianMixture t n) {SStar : SoftBilinearVars r q t n}
    (hfeas : IsTotalBilinearFeasible sys cost κ g₀ gd SStar)
    (hmin : IsMinOn totalBilinearObj {S | IsTotalBilinearFeasible sys cost κ g₀ gd S} SStar) :
    let hpN := isWeightVec_pN_of_isSoftBilinearBlock2Feasible
      (isSoftBilinearFeasible_iff.mp (isTotalBilinearFeasible_iff.mp hfeas).1).2
    let hPSD := posSemidef_SigmaN_of_isSoftBilinearBlock1Feasible
      (isSoftBilinearFeasible_iff.mp (isTotalBilinearFeasible_iff.mp hfeas).1).1
    let gNStar := mkGaussianMixture hpN SStar.b1.muN SStar.b1.SigmaN hPSD
    let lamStar := divWeights g₀.realWeights SStar.b2.lamTilde
    let uBarStar := fun i j ↦ optMeanControl sys cost (g₀.means i) (SStar.b1.muN j)
    ∃ LStar : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ,
      IsTotalCostGmmPolicyFeasible sys cost κ g₀ gNStar
        (gmmPolicyKernel g₀ lamStar uBarStar LStar) ∧
      gmmWassersteinSq gNStar gd = totalBilinearObj SStar ∧
      ∀ (gN : GaussianMixture q n) (lam : Matrix (Fin r) (Fin q) ℝ)
        (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
        (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ),
        IsRowStochastic lam →
        (∀ j, gN.realWeights j = ∑ i, g₀.realWeights i * lam i j) →
        (∀ i j, uBar i j ∈ meanSteeringFeasible sys (g₀.means i) (gN.means j)) →
        (∀ i j, L i j ∈ covSteeringFeasible sys (g₀.covs i) (gN.covs j)) →
        expectedTotalCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) ≤ κ →
        gmmWassersteinSq gNStar gd ≤ gmmWassersteinSq gN gd := by
  intro hpN hPSD gNStar lamStar uBarStar
  obtain ⟨LStar, hnlp_tot, hpol_feas, hw_le, htot_le⟩ :=
    totalPolicy_of_totalBilinear hctrl cost κ hg₀ hg₀w gd hfeas
  have hnlp_soft := isSoftNlpFeasible_iff.mp (isTotalNlpFeasible_iff.mp hnlp_tot).1
  obtain ⟨S', -, -, -, hS'_feas, hS'_eq⟩ :=
    totalBilinear_of_totalPolicy hctrl cost κ hg₀ gNStar gd hnlp_soft.1
      (fun j ↦ by rw [mkGaussianMixture_realWeights]; exact (hnlp_soft.2.1 j).symm)
      (fun i j ↦ by rw [mkGaussianMixture_means]; exact hnlp_soft.2.2.1 i j)
      (fun i j ↦ by rw [mkGaussianMixture_covs]; exact hnlp_soft.2.2.2.1 i j)
      (isTotalCostGmmPolicyFeasible_iff.mp hpol_feas).2.2.2
  have heq : gmmWassersteinSq gNStar gd = totalBilinearObj SStar :=
    le_antisymm (hw_le.trans htot_le) ((hmin hS'_feas).trans_eq hS'_eq)
  refine ⟨LStar, hpol_feas, heq, fun gN lam uBar L hlam hw hm hc hcost ↦ ?_⟩
  obtain ⟨S, -, -, -, hS_feas, hS_eq⟩ :=
    totalBilinear_of_totalPolicy hctrl cost κ hg₀ gN gd hlam hw hm hc hcost
  rw [heq, ← hS_eq]; exact hmin hS_feas

end TotalNlpAndBilinear

/-! ### 6. Literal Swapped-Covariance Predicates and Counterexamples -/

section SwappedThetaCounterexamples

/-- Literal unswapped epigraph feasibility predicate where the covariance steering inequality pairs
$\Theta_6$ with $\Sigma_i^0$ and $\Theta_7$ with $\Sigma_j^N$ instead of `covSteeringSdpObj`. -/
def IsSoftBilinearSwappedFeasible {N n m r q t : ℕ} (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (S : SoftBilinearVars r q t n) : Prop :=
  (∀ i j, optMeanVal sys cost (g₀.means i) (S.b1.muN j) +
      ((theta6Mat sys cost * g₀.covs i).trace + (theta7Mat sys cost * S.b1.SigmaN j).trace +
        (S.b1.L i j + (S.b1.L i j)ᵀ).trace) ≤ S.b1.C i j) ∧
    (∀ i j, S.b1.L i j ∈ twoSidedSdpFeasible (theta8Mat sys cost) (S.b1.SigmaN j) (g₀.covs i)) ∧
    (∀ i j, ‖gd.means j - S.b1.muN i‖ ^ 2 + (S.b1.SigmaN i).trace + (gd.covs j).trace +
      (S.b1.Y i j + (S.b1.Y i j)ᵀ).trace ≤ S.b1.T i j) ∧
    (∀ i j, (Matrix.fromBlocks (S.b1.SigmaN i) (S.b1.Y i j) (S.b1.Y i j)ᵀ (gd.covs j)).PosSemidef) ∧
    IsSoftBilinearBlock2Feasible g₀ gd S.b2
theorem isSoftBilinearSwappedFeasible_def {N n m r q t : ℕ} (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (S : SoftBilinearVars r q t n) :
    IsSoftBilinearSwappedFeasible sys cost g₀ gd S =
      ((∀ i j, optMeanVal sys cost (g₀.means i) (S.b1.muN j) +
          ((theta6Mat sys cost * g₀.covs i).trace + (theta7Mat sys cost * S.b1.SigmaN j).trace +
            (S.b1.L i j + (S.b1.L i j)ᵀ).trace) ≤ S.b1.C i j) ∧
        (∀ i j, S.b1.L i j ∈
          twoSidedSdpFeasible (theta8Mat sys cost) (S.b1.SigmaN j) (g₀.covs i)) ∧
        (∀ i j, ‖gd.means j - S.b1.muN i‖ ^ 2 + (S.b1.SigmaN i).trace + (gd.covs j).trace +
          (S.b1.Y i j + (S.b1.Y i j)ᵀ).trace ≤ S.b1.T i j) ∧
        (∀ i j, (Matrix.fromBlocks (S.b1.SigmaN i) (S.b1.Y i j) (S.b1.Y i j)ᵀ
          (gd.covs j)).PosSemidef) ∧ IsSoftBilinearBlock2Feasible g₀ gd S.b2) := by rfl
@[simp, grind =] theorem isSoftBilinearSwappedFeasible_iff {N n m r q t : ℕ}
    {sys : LinearDynamics N n m} {cost : QuadraticCost N n m}
    {g₀ : GaussianMixture r n} {gd : GaussianMixture t n} {S : SoftBilinearVars r q t n} :
    IsSoftBilinearSwappedFeasible sys cost g₀ gd S ↔
      (∀ i j, optMeanVal sys cost (g₀.means i) (S.b1.muN j) +
          ((theta6Mat sys cost * g₀.covs i).trace + (theta7Mat sys cost * S.b1.SigmaN j).trace +
            (S.b1.L i j + (S.b1.L i j)ᵀ).trace) ≤ S.b1.C i j) ∧
        (∀ i j, S.b1.L i j ∈
          twoSidedSdpFeasible (theta8Mat sys cost) (S.b1.SigmaN j) (g₀.covs i)) ∧
        (∀ i j, ‖gd.means j - S.b1.muN i‖ ^ 2 + (S.b1.SigmaN i).trace + (gd.covs j).trace +
          (S.b1.Y i j + (S.b1.Y i j)ᵀ).trace ≤ S.b1.T i j) ∧
        (∀ i j, (Matrix.fromBlocks (S.b1.SigmaN i) (S.b1.Y i j) (S.b1.Y i j)ᵀ
          (gd.covs j)).PosSemidef) ∧ IsSoftBilinearBlock2Feasible g₀ gd S.b2 := by rfl

/-- Literal unswapped total-cost bilinear feasibility predicate. -/
def IsTotalBilinearSwappedFeasible {N n m r q t : ℕ} (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) (κ : ℝ) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (S : SoftBilinearVars r q t n) : Prop :=
  IsSoftBilinearSwappedFeasible sys cost g₀ gd S ∧ (S.b1.Cᵀ * S.b2.lamTilde).trace ≤ κ
theorem isTotalBilinearSwappedFeasible_def {N n m r q t : ℕ} (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) (κ : ℝ) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (S : SoftBilinearVars r q t n) : IsTotalBilinearSwappedFeasible sys cost κ g₀ gd S =
      (IsSoftBilinearSwappedFeasible sys cost g₀ gd S ∧
        (S.b1.Cᵀ * S.b2.lamTilde).trace ≤ κ) := by rfl
@[simp, grind =] theorem isTotalBilinearSwappedFeasible_iff {N n m r q t : ℕ}
    {sys : LinearDynamics N n m} {cost : QuadraticCost N n m} {κ : ℝ}
    {g₀ : GaussianMixture r n} {gd : GaussianMixture t n} {S : SoftBilinearVars r q t n} :
    IsTotalBilinearSwappedFeasible sys cost κ g₀ gd S ↔
      IsSoftBilinearSwappedFeasible sys cost g₀ gd S ∧
        (S.b1.Cᵀ * S.b2.lamTilde).trace ≤ κ := by rfl

private def ceSys : LinearDynamics 1 2 2 := singleIntegrator2D 1 1
private def ceCost : QuadraticCost 1 2 2 where
  R := fun _ ↦ 1
  Q := fun k ↦ if k.val = 0 then (2 : ℝ) • 1 else 0
  xRef := 0
  posDef_R := fun _ ↦ Matrix.PosDef.one
  posSemidef_Q := fun _ ↦ by
    split_ifs
    · exact Matrix.PosSemidef.one.smul (by norm_num)
    · exact Matrix.PosSemidef.zero

private lemma ce_operators : theta6Mat ceSys ceCost = 1 ∧ theta7Mat ceSys ceCost = (3 : ℝ) • 1 ∧
    theta8Mat ceSys ceCost = -1 := by
  have hr : rStack ceCost = 1 := by
    ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩; fin_cases k₁; fin_cases k₂; simp [rStack_apply, ceCost, Matrix.one_apply]
  have hqh : qStack ceCost * huMat ceSys = 0 := by
    ext ⟨p₁, i⟩ ⟨q₁, j⟩; fin_cases q₁; rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, qStack_apply, huMat_apply]
    fin_cases p₁ <;> simp [ceCost]
  have hM : meanCovWeightMat ceSys ceCost = 1 := by
    rw [meanCovWeightMat_def, Matrix.mul_assoc, hqh, Matrix.mul_zero, add_zero, hr]
  have hG : controllabilityGramian ceSys = 1 := by simp [ceSys]
  have hBBt : bnMat ceSys * (bnMat ceSys)ᵀ = 1 := by rw [bnMat_mul_transpose, hG]
  have hBtB : (bnMat ceSys)ᵀ * bnMat ceSys = 1 := by
    ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩; fin_cases k₁; fin_cases k₂; rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, bnMat_apply, ceSys, zero_add,
      stateTransition_singleIntegrator2D, singleIntegrator2D_B, Matrix.one_mul, one_smul,
      Fin.sum_univ_two, Matrix.one_apply]; fin_cases i₁ <;> fin_cases i₂ <;> norm_num
  have hP : nullProjMat ceSys ceCost = 0 := by
    rw [nullProjMat_def]; dsimp only; rw [hM, inv_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, hBBt, inv_one, Matrix.mul_one, hBtB, sub_self]
  have h1 : theta1Mat ceSys ceCost = 1 := by rw [theta1Mat_def, hP, Matrix.zero_mul, sub_zero]
  have h2 : theta2Mat ceSys ceCost = 0 := by
    rw [theta2Mat_def, hP, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  have h4 : theta4Mat ceSys ceCost = (bnMat ceSys)ᵀ := by
    rw [theta4Mat_def, h1, h2, Matrix.one_mul, add_zero, theta3Mat_def, hG, inv_one,
      Matrix.mul_one]; simp [ceSys]
  have h6 : theta6Mat ceSys ceCost = 1 := by
    rw [theta6Mat_def, hG, inv_one, Matrix.transpose_one, h1, Matrix.transpose_one, hM]
    simp only [Matrix.one_mul, Matrix.mul_one, hBBt]
  have h8 : theta8Mat ceSys ceCost = -1 := by
    rw [theta8Mat_def, Matrix.mul_assoc (theta5Mat ceSys ceCost)ᵀ, hqh, Matrix.mul_zero, zero_sub,
      h4, Matrix.transpose_transpose, hr, Matrix.mul_one, h1, Matrix.mul_one, hG, inv_one,
      Matrix.mul_one, Matrix.neg_mul, hBBt]
  have h7 : theta7Mat ceSys ceCost = (3 : ℝ) • 1 := by
    have hq5 : qStack ceCost * theta5Mat ceSys ceCost = qStack ceCost * gammaMat ceSys := by
      rw [theta5Mat_def, Matrix.mul_sub, ← Matrix.mul_assoc, hqh, Matrix.zero_mul, sub_zero]
    have hhq : (huMat ceSys)ᵀ * qStack ceCost = 0 := by
      have ht := congrArg Matrix.transpose hqh
      rwa [Matrix.transpose_mul, (isSymm_qStack ceCost).eq, Matrix.transpose_zero] at ht
    have h5q5 : (theta5Mat ceSys ceCost)ᵀ * qStack ceCost * theta5Mat ceSys ceCost =
        (gammaMat ceSys)ᵀ * qStack ceCost * gammaMat ceSys := by
      rw [Matrix.mul_assoc, hq5, theta5Mat_def, Matrix.transpose_sub, Matrix.sub_mul,
        Matrix.transpose_mul, Matrix.mul_assoc (theta4Mat ceSys ceCost)ᵀ,
        ← Matrix.mul_assoc (huMat ceSys)ᵀ, hhq, Matrix.zero_mul, Matrix.mul_zero, sub_zero,
        Matrix.mul_assoc]
    rw [theta7Mat_def, h4, Matrix.transpose_transpose, hr, Matrix.mul_one, hBBt, h5q5]
    ext i j; rw [Matrix.add_apply, Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.mul_apply,
      Matrix.transpose_apply, gammaMat_apply, qStack_apply, ceSys,
      stateTransition_singleIntegrator2D, ceCost, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num
  exact ⟨h6, h7, h8⟩

private lemma trace_add_two_nonneg_of_fromBlocks_posSemidef {S L : Matrix (Fin 2) (Fin 2) ℝ}
    {c : ℝ} (h : (Matrix.fromBlocks S L Lᵀ (c • 1)).PosSemidef) :
    0 ≤ S.trace + (L + Lᵀ).trace + 2 * c := by
  have hdiag : ∀ i : Fin 2, 0 ≤ S i i + 2 * L i i + c := fun i ↦ by
    let v : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (Pi.single i 1) (Pi.single i 1)
    have hv := h.dotProduct_mulVec_nonneg v; rw [star_trivial] at hv
    fin_cases i <;>
      · simp only [v, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
          Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.single_apply] at hv
        norm_num at hv ⊢; linarith
  have h0 := hdiag 0; have h1 := hdiag 1
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.transpose_apply]; linarith

private lemma ce_hp1 : IsWeightVec (fun _ : Fin 1 ↦ (1 : ℝ)) := ⟨fun _ ↦ zero_le_one, by simp⟩
private def ceG0 : GaussianMixture 1 2 := mkGaussianMixture ce_hp1 0 (fun _ ↦ (4 : ℝ) • 1)
  (fun _ ↦ Matrix.PosSemidef.one.smul (by norm_num))
private def ceGd : GaussianMixture 1 2 := mkGaussianMixture ce_hp1 0 (fun _ ↦ 1)
  (fun _ ↦ Matrix.PosSemidef.one)
private def ceSwapVars : SoftBilinearVars 1 1 1 2 where
  b1 := { C := (6 : ℝ) • 1, T := 0, L := fun _ _ ↦ (-2 : ℝ) • 1, Y := fun _ _ ↦ -1,
          muN := 0, SigmaN := fun _ ↦ 1 }
  b2 := { lamTilde := 1, beta := 1, pN := fun _ ↦ 1 }

private lemma ceSwapVars_swappedFeasible :
    IsSoftBilinearSwappedFeasible ceSys ceCost ceG0 ceGd ceSwapVars := by
  obtain ⟨h6, h7, h8⟩ := ce_operators
  have hctrl : ceSys.IsControllable := isControllable_singleIntegrator2D (by decide) one_ne_zero
  have h0_feas : (0 : EuclideanSpace ℝ (Fin 1 × Fin 2)) ∈ meanSteeringFeasible ceSys 0 0 := by
    simp [mem_meanSteeringFeasible_iff]
  have hxref0 : xRefStack ceCost = 0 := by ext ⟨k, i⟩; simp [xRefStack_def, stackState_def, ceCost]
  have hmean0 : optMeanVal ceSys ceCost 0 0 = 0 := le_antisymm
    (by simpa [meanSteeringObj_def, hxref0] using
      (isLeast_meanSteeringObj hctrl ceCost 0 0).2 ⟨0, h0_feas, rfl⟩)
    (by rw [optMeanVal_def]; exact meanSteeringObj_nonneg ceSys ceCost 0 _)
  rw [isSoftBilinearSwappedFeasible_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, ?_⟩
  · fin_cases i; fin_cases j
    simp only [ceG0, ceSwapVars, mkGaussianMixture_means, mkGaussianMixture_covs, Pi.zero_apply,
      hmean0, h6, h7]; norm_num [Matrix.trace, Fin.sum_univ_two]
  · fin_cases i; fin_cases j; rw [mem_twoSidedSdpFeasible_iff, h8]
    simp only [ceSwapVars, ceG0, mkGaussianMixture_covs, Matrix.mul_neg,
      Matrix.transpose_neg, Matrix.transpose_one, Matrix.mul_one, neg_neg]
    let F : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks 1 0 ((-2 : ℝ) • 1) 0
    have hF : F * Fᴴ = Matrix.fromBlocks 1 ((-2 : ℝ) • 1) ((-2 : ℝ) • 1)ᵀ ((4 : ℝ) • 1) := by
      ext x y; rcases x with ix | ix <;> rcases y with iy | iy <;>
        simp [F, Matrix.fromBlocks_multiply, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.fromBlocks_transpose, smul_smul]
      norm_num
    rw [← hF]; exact Matrix.posSemidef_self_mul_conjTranspose F
  · fin_cases i; fin_cases j
    simp only [ceGd, ceSwapVars, mkGaussianMixture_means, mkGaussianMixture_covs, Pi.zero_apply,
      sub_self, norm_zero, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply]; norm_num
  · fin_cases i; fin_cases j; simp only [ceSwapVars, ceGd, mkGaussianMixture_covs]
    let F : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks 1 0 (-1) 0
    have hF : F * Fᴴ = Matrix.fromBlocks 1 (-1) (-1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ 1 := by
      ext x y; rcases x with ix | ix <;> rcases y with iy | iy <;>
        simp [F, Matrix.fromBlocks_multiply, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.fromBlocks_transpose]
    rw [← hF]; exact Matrix.posSemidef_self_mul_conjTranspose F
  · rw [isSoftBilinearBlock2Feasible_iff]; refine ⟨?_, ?_⟩ <;>
      · rw [mem_transportPolytope_iff]; refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
        all_goals (try fin_cases i); (try fin_cases j); simp [ceSwapVars, ceG0, ceGd]

private lemma ce_true_lower_bounds {S : SoftBilinearVars 1 1 1 2}
    (hS : IsSoftBilinearFeasible ceSys ceCost ceG0 ceGd S) :
    16 ≤ (S.b1.Cᵀ * S.b2.lamTilde).trace ∧ 0 ≤ (S.b1.Tᵀ * S.b2.beta).trace := by
  obtain ⟨h6, h7, h8⟩ := ce_operators
  obtain ⟨hb1, hb2⟩ := isSoftBilinearFeasible_iff.mp hS
  rw [isSoftBilinearBlock1Feasible_iff] at hb1
  obtain ⟨hlam, hbeta⟩ := isSoftBilinearBlock2Feasible_iff.mp hb2
  have hlam00 : S.b2.lamTilde 0 0 = 1 := by
    simpa [Fin.sum_univ_one, ceG0] using (mem_transportPolytope_iff.mp hlam).2.1 0
  have hbeta00 : S.b2.beta 0 0 = 1 := by
    simpa [Fin.sum_univ_one, ceGd] using (mem_transportPolytope_iff.mp hbeta).2.2 0
  have hbdL := trace_add_two_nonneg_of_fromBlocks_posSemidef (c := 4)
    (by simpa [h8, ceG0] using mem_twoSidedSdpFeasible_iff.mp (hb1.2.1 0 0))
  have hC00 := hb1.1 0 0; rw [covSteeringSdpObj_def, h6, h7] at hC00
  simp only [ceG0, mkGaussianMixture_means, mkGaussianMixture_covs, Pi.zero_apply,
    Matrix.one_mul] at hC00
  have htr24 : (((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((4 : ℝ) • 1)).trace = 24 := by
    norm_num [Matrix.trace, Fin.sum_univ_two]
  have hmean_nn : 0 ≤ optMeanVal ceSys ceCost 0 (S.b1.muN 0) := by
    rw [optMeanVal_def]; exact meanSteeringObj_nonneg ceSys ceCost 0 _
  have hbdY := trace_add_two_nonneg_of_fromBlocks_posSemidef (c := 1)
    (by simpa [ceGd] using hb1.2.2.2 0 0)
  have hT00 := hb1.2.2.1 0 0
  simp only [ceGd, mkGaussianMixture_means, mkGaussianMixture_covs, Pi.zero_apply] at hT00
  have htr2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
    norm_num [Matrix.trace, Fin.sum_univ_two]
  have hC16 : 16 ≤ S.b1.C 0 0 := by linarith
  have hT0 : 0 ≤ S.b1.T 0 0 := by linarith [sq_nonneg ‖(0 : EuclideanSpace ℝ (Fin 2)) - S.b1.muN 0‖]
  exact ⟨by simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one, hlam00] using hC16,
    by simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one, hbeta00] using hT0⟩

private lemma ce_props :
    ceSys.IsControllable ∧ ceG0.IsPosDef ∧ ceG0.IsPosWeights ∧ ceGd.IsPosDef :=
  ⟨isControllable_singleIntegrator2D (by decide) one_ne_zero,
    GaussianMixture.isPosDef_iff.mpr fun _ ↦ by
      simp only [ceG0, mkGaussianMixture_covs]; exact Matrix.PosDef.one.smul (by norm_num),
    GaussianMixture.isPosWeights_iff.mpr fun _ ↦ by simp [ceG0],
    GaussianMixture.isPosDef_iff.mpr fun _ ↦ by
      simp only [ceGd, mkGaussianMixture_covs]; exact Matrix.PosDef.one⟩

/-- Genuine-carrier counterexample showing that the literal swapped covariance terms in the
soft-constrained bilinear program strictly underestimate the true optimal value (`6 < 16`) on the
controllable 2D single integrator. -/
theorem theorem2_swapped_theta_counterexample :
    ∃ (sys : LinearDynamics 1 2 2) (cost : QuadraticCost 1 2 2)
      (g₀ gd : GaussianMixture 1 2) (S_swap : SoftBilinearVars 1 1 1 2),
      sys.IsControllable ∧ g₀.IsPosDef ∧ g₀.IsPosWeights ∧ gd.IsPosDef ∧
      IsSoftBilinearSwappedFeasible sys cost g₀ gd S_swap ∧ softBilinearObj 1 S_swap = 6 ∧
      (∀ S : SoftBilinearVars 1 1 1 2,
        IsSoftBilinearFeasible sys cost g₀ gd S → 16 ≤ softBilinearObj 1 S) ∧
      (∀ (gN : GaussianMixture 1 2) (lam : Matrix (Fin 1) (Fin 1) ℝ)
        (uBar : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1 × Fin 2))
        (L : Fin 1 → Fin 1 → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ),
        IsRowStochastic lam → (∀ j, gN.realWeights j = ∑ i, g₀.realWeights i * lam i j) →
        (∀ i j, uBar i j ∈ meanSteeringFeasible sys (g₀.means i) (gN.means j)) →
        (∀ i j, L i j ∈ covSteeringFeasible sys (g₀.covs i) (gN.covs j)) →
        16 ≤ softGmmPolicyObjective sys cost 1 g₀ gN gd (gmmPolicyKernel g₀ lam uBar L)) := by
  obtain ⟨hctrl, hg₀, hg₀w, hgd⟩ := ce_props
  have hS_bd : ∀ S : SoftBilinearVars 1 1 1 2,
      IsSoftBilinearFeasible ceSys ceCost ceG0 ceGd S → 16 ≤ softBilinearObj 1 S := fun S hS ↦ by
    obtain ⟨hC, hT⟩ := ce_true_lower_bounds hS; rw [softBilinearObj_def]; linarith
  refine ⟨ceSys, ceCost, ceG0, ceGd, ceSwapVars, hctrl, hg₀, hg₀w, hgd,
    ceSwapVars_swappedFeasible, by norm_num [softBilinearObj_def, ceSwapVars, Matrix.trace], hS_bd,
    fun gN lam uBar L hlam hw hm hc ↦ ?_⟩
  obtain ⟨S, -, -, -, hS_feas, -, -, hS_le⟩ :=
    softBilinear_of_softPolicy hctrl ceCost 1 hg₀ gN ceGd hlam hw hm hc
  exact (hS_bd S hS_feas).trans hS_le

/-- Genuine-carrier counterexample showing that the literal swapped covariance terms in the
total-cost-constrained bilinear program admit a zero-Wasserstein feasible solution at budget
`κ = 10` whereas no true feasible policy or bilinear solution exists (`16 > 10`). -/
theorem theorem3_swapped_theta_counterexample :
    ∃ (sys : LinearDynamics 1 2 2) (cost : QuadraticCost 1 2 2)
      (g₀ gd : GaussianMixture 1 2) (S_swap : SoftBilinearVars 1 1 1 2),
      sys.IsControllable ∧ g₀.IsPosDef ∧ g₀.IsPosWeights ∧ gd.IsPosDef ∧
      IsTotalBilinearSwappedFeasible sys cost 10 g₀ gd S_swap ∧ totalBilinearObj S_swap = 0 ∧
      (¬ ∃ S : SoftBilinearVars 1 1 1 2, IsTotalBilinearFeasible sys cost 10 g₀ gd S) ∧
      (¬ ∃ (gN : GaussianMixture 1 2) (lam : Matrix (Fin 1) (Fin 1) ℝ)
        (uBar : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1 × Fin 2))
        (L : Fin 1 → Fin 1 → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ),
        IsRowStochastic lam ∧ (∀ j, gN.realWeights j = ∑ i, g₀.realWeights i * lam i j) ∧
        (∀ i j, uBar i j ∈ meanSteeringFeasible sys (g₀.means i) (gN.means j)) ∧
        (∀ i j, L i j ∈ covSteeringFeasible sys (g₀.covs i) (gN.covs j)) ∧
        IsTotalCostGmmPolicyFeasible sys cost 10 g₀ gN (gmmPolicyKernel g₀ lam uBar L)) := by
  obtain ⟨hctrl, hg₀, hg₀w, hgd⟩ := ce_props
  have hno_S : ¬ ∃ S : SoftBilinearVars 1 1 1 2,
      IsTotalBilinearFeasible ceSys ceCost 10 ceG0 ceGd S := by
    rintro ⟨S, hS⟩; obtain ⟨hS_soft, hle10⟩ := isTotalBilinearFeasible_iff.mp hS
    linarith [(ce_true_lower_bounds hS_soft).1]
  refine ⟨ceSys, ceCost, ceG0, ceGd, ceSwapVars, hctrl, hg₀, hg₀w, hgd,
    isTotalBilinearSwappedFeasible_iff.mpr ⟨ceSwapVars_swappedFeasible,
      by norm_num [ceSwapVars, Matrix.trace]⟩,
    by simp [totalBilinearObj_def, ceSwapVars], hno_S, ?_⟩
  rintro ⟨gN, lam, uBar, L, hlam, hw, hm, hc, hpol⟩
  obtain ⟨S, -, -, -, hS_feas, -⟩ := totalBilinear_of_totalPolicy hctrl ceCost 10 hg₀ gN ceGd hlam
    hw hm hc (isTotalCostGmmPolicyFeasible_iff.mp hpol).2.2.2
  exact hno_S ⟨S, hS_feas⟩

end SwappedThetaCounterexamples
end Papers.arxiv_2501_02866
end
end
