module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braghadeesh Lakshminarayanan, Cristian R.
   Rojas, "On Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven Parameter
   Estimation", arXiv:2508.18201 (v1), https://arxiv.org/abs/2508.18201. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Papers.arxiv_2508_18201.QuantileConvergence

/-!
# Continuous Feature Mapping and Second-Stage Ordinary Least-Squares Estimator

This module formalizes the first part of Section 3.2.2 (`Strong consistency of the TS estimator`)
of Braghadeesh Lakshminarayanan and Cristian R. Rojas, *"On Asymptotic Analysis of the Two-Stage
Approach: Towards Data-Driven Parameter Estimation"* (`arXiv:2508.18201v1`), under standard Lean
axioms:

1. **Continuous-Mapping Preservation and Feature Convergence**: `tendsto_comp_ae_of_continuousAt`,
   `tendsto_comp_ae_of_continuous`, `tendsto_feature_firstStageCompression_ae`,
   `tendsto_twoStageEstimator_ae`, and `tendsto_multivariateTwoStageEstimator_ae`.
2. **Second-Stage Least-Squares Objective and Closed-Form Estimator $\hat{\boldsymbol{\beta}}$**:
   `tsFeatureDesignMatrix`, `tsTrainingObjective`, `tsSumGramMatrix`, `tsSumCrossVec`,
   `tsEmpiricalGramMatrix`, `tsEmpiricalCrossVec`, `tsBetaHat` bridged to
   `ProbabilityTheory.multipleOlsEstimate`, normal-equation optimality and uniqueness
   (`isMinOn_tsTrainingObjective_tsBetaHat`, `isMinOn_tsTrainingObjective_iff_eq_tsBetaHat`), and
   $1/m$-normalization invariance (`tsBetaHat_eq_empirical_inv_mulVec`).

## Main declarations

- `Papers.«arxiv-2508.18201».tendsto_comp_ae_of_continuous`,
  `Papers.«arxiv-2508.18201».tendsto_feature_firstStageCompression_ae`,
  `Papers.«arxiv-2508.18201».tendsto_twoStageEstimator_ae`,
  `Papers.«arxiv-2508.18201».tendsto_multivariateTwoStageEstimator_ae`
- `Papers.«arxiv-2508.18201».tsFeatureDesignMatrix`,
  `Papers.«arxiv-2508.18201».tsTrainingObjective`, `Papers.«arxiv-2508.18201».tsSumGramMatrix`,
  `Papers.«arxiv-2508.18201».tsEmpiricalGramMatrix`, `Papers.«arxiv-2508.18201».tsBetaHat`
- `Papers.«arxiv-2508.18201».isMinOn_tsTrainingObjective_tsBetaHat`,
  `Papers.«arxiv-2508.18201».isMinOn_tsTrainingObjective_iff_eq_tsBetaHat`,
  `Papers.«arxiv-2508.18201».tsBetaHat_eq_empirical_inv_mulVec`

## Source correspondence

- Section 3.2.2 (`\label{subsec: strong consistency of the TS}`): `\label{eq: TS_opt}`,
  `\label{eq: beta_N_M}`, `\label{lemma: a.s. converegence continuous function}`,
  `\label{eq: J_convergence}`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset Matrix
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_18201

/-! ### Section 3.2.2: Lemma 2 (Continuous Mapping) and Feature-Map Almost-Sure Convergence
(`\label{lemma: a.s. converegence continuous function}`, `\label{eq: J_convergence}`) -/

/-- If `X N ω → X_lim ω` almost surely under `P` and `J` is almost surely continuous at `X_lim ω`,
then `J (X N ω) → J (X_lim ω)` almost surely under `P`. -/
theorem tendsto_comp_ae_of_continuousAt {Ω E F : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [TopologicalSpace F] (P : Measure Ω) {X : ℕ → Ω → E} {X_lim : Ω → E} {J : E → F}
    (hX : ∀ᵐ ω ∂P, Tendsto (fun N ↦ X N ω) atTop (𝓝 (X_lim ω)))
    (hJ : ∀ᵐ ω ∂P, ContinuousAt J (X_lim ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ J (X N ω)) atTop (𝓝 (J (X_lim ω))) := by
  filter_upwards [hX, hJ] with ω hXω hJω using hJω.tendsto.comp hXω

/-- **Continuous-mapping preservation of almost-sure convergence.** If `J : E → F` is continuous
and `X N ω → X_lim ω` almost surely under `P`, then `J (X N ω) → J (X_lim ω)` almost surely. -/
theorem tendsto_comp_ae_of_continuous {Ω E F : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [TopologicalSpace F] (P : Measure Ω) {X : ℕ → Ω → E} {X_lim : Ω → E} {J : E → F}
    (hJ : Continuous J) (hX : ∀ᵐ ω ∂P, Tendsto (fun N ↦ X N ω) atTop (𝓝 (X_lim ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ J (X N ω)) atTop (𝓝 (J (X_lim ω))) :=
  tendsto_comp_ae_of_continuousAt P hX (ae_of_all P fun _ ↦ hJ.continuousAt)

/-- If `X N ω → x_lim` almost surely under `P` and `J` is continuous at `x_lim`, then
`J (X N ω) → J x_lim` almost surely under `P`. -/
theorem tendsto_comp_const_ae_of_continuousAt {Ω E F : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [TopologicalSpace F] (P : Measure Ω) {X : ℕ → Ω → E} {x_lim : E}
    {J : E → F} (hJ : ContinuousAt J x_lim)
    (hX : ∀ᵐ ω ∂P, Tendsto (fun N ↦ X N ω) atTop (𝓝 x_lim)) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ J (X N ω)) atTop (𝓝 (J x_lim)) :=
  tendsto_comp_ae_of_continuousAt P hX (ae_of_all P fun _ ↦ hJ)

/-- For pairwise independent, identically distributed real observations `Y` under `P` with
`HasStrictQuantileAt` at all first-stage quantile levels and `J` continuous at the target quantile
vector, `J (firstStageCompression n (fun j ↦ Y j ω))` converges almost surely to that target. -/
theorem tendsto_feature_firstStageCompression_ae_of_continuousAt_of_pairwise_indepFun
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    {n p : ℕ} (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (h_indep : Pairwise (fun i j ↦ Y i ⟂ᵢ[P] Y j)) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (h_strict : ∀ k : Fin n, HasStrictQuantileAt (P.map (Y 0)) (quantileLevel n k))
    (hJ : ContinuousAt J (targetQuantileVec n (P.map (Y 0)))) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ J (firstStageCompression n (fun j : Fin N ↦ Y j ω))) atTop
      (𝓝 (J (targetQuantileVec n (P.map (Y 0))))) :=
  tendsto_comp_const_ae_of_continuousAt P hJ
    (tendsto_firstStageCompression_ae_of_pairwise_indepFun P n h_indep h_ident h_strict)

/-- For pairwise independent, identically distributed real observations `Y` under `P` with
`HasStrictQuantileAt` at all first-stage levels and continuous `J`, the compressed feature vector
`J (firstStageCompression n (fun j ↦ Y j ω))` converges almost surely to its population target. -/
theorem tendsto_feature_firstStageCompression_ae_of_pairwise_indepFun
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    {n p : ℕ} (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (h_indep : Pairwise (fun i j ↦ Y i ⟂ᵢ[P] Y j)) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (h_strict : ∀ k : Fin n, HasStrictQuantileAt (P.map (Y 0)) (quantileLevel n k))
    (hJ : Continuous J) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ J (firstStageCompression n (fun j : Fin N ↦ Y j ω))) atTop
      (𝓝 (J (targetQuantileVec n (P.map (Y 0))))) :=
  tendsto_feature_firstStageCompression_ae_of_continuousAt_of_pairwise_indepFun
    P J h_indep h_ident h_strict hJ.continuousAt

/-- For i.i.d. real observations `Y` under `P` with `HasStrictQuantileAt` at all first-stage
quantile levels and `J` continuous at `targetQuantileVec n (P.map (Y 0))`, the compressed feature
vector converges almost surely to `J (targetQuantileVec n (P.map (Y 0)))`. -/
theorem tendsto_feature_firstStageCompression_ae_of_continuousAt
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    {n p : ℕ} (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (h_strict : ∀ k : Fin n, HasStrictQuantileAt (P.map (Y 0)) (quantileLevel n k))
    (hJ : ContinuousAt J (targetQuantileVec n (P.map (Y 0)))) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ J (firstStageCompression n (fun j : Fin N ↦ Y j ω))) atTop
      (𝓝 (J (targetQuantileVec n (P.map (Y 0))))) :=
  tendsto_feature_firstStageCompression_ae_of_continuousAt_of_pairwise_indepFun
    P J (fun _ _ hij ↦ h_indep.indepFun hij) h_ident h_strict hJ

/-- **Almost-sure convergence of the second-stage feature vector.** For i.i.d. real observations `Y`
under `P` satisfying `HasStrictQuantileAt` at every first-stage level and continuous `J`,
$\boldsymbol{J}(\boldsymbol{h}_N(\boldsymbol{y}_N)) \xrightarrow{\mathrm{a.s.}}
\boldsymbol{J}(\boldsymbol{h}(\boldsymbol{\gamma}_n))$ as $N \to \infty$. -/
theorem tendsto_feature_firstStageCompression_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    {n p : ℕ} (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (h_strict : ∀ k : Fin n, HasStrictQuantileAt (P.map (Y 0)) (quantileLevel n k))
    (hJ : Continuous J) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ J (firstStageCompression n (fun j : Fin N ↦ Y j ω))) atTop
      (𝓝 (J (targetQuantileVec n (P.map (Y 0))))) :=
  tendsto_feature_firstStageCompression_ae_of_continuousAt P J h_indep h_ident h_strict
    hJ.continuousAt

/-- Continuity of `secondStageModel J β` when `J` is continuous. -/
@[fun_prop] theorem continuous_secondStageModel {n p : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (hJ : Continuous J)
    (β : EuclideanSpace ℝ (Fin p)) : Continuous (secondStageModel J β) := continuous_const.inner hJ

/-- Continuity of `multivariateSecondStageModel J B` when `J` is continuous. -/
@[fun_prop] theorem continuous_multivariateSecondStageModel {n p d : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (hJ : Continuous J)
    (B : Matrix (Fin p) (Fin d) ℝ) : Continuous (multivariateSecondStageModel J B) := by
  rw [multivariateSecondStageModel_def]
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun l ↦ ?_)
  simp only [mulVec, dotProduct, transpose_apply]
  exact continuous_finsetSum _ fun r _ ↦ continuous_const.mul
    ((continuous_apply r).comp ((EuclideanSpace.equiv (Fin p) ℝ).continuous.comp hJ))

/-- For i.i.d. real observations `Y` under `P` with `HasStrictQuantileAt` at all first-stage levels
and continuous `J`, `twoStageEstimator J β` converges almost surely to
`⟪β, J (targetQuantileVec n (P.map (Y 0)))⟫`. -/
theorem tendsto_twoStageEstimator_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {n p : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p))
    (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (h_strict : ∀ k : Fin n, HasStrictQuantileAt (P.map (Y 0)) (quantileLevel n k))
    (hJ : Continuous J) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ twoStageEstimator J β (fun j : Fin N ↦ Y j ω)) atTop
      (𝓝 ⟪β, J (targetQuantileVec n (P.map (Y 0)))⟫) := by
  filter_upwards [tendsto_feature_firstStageCompression_ae P J h_indep h_ident h_strict hJ]
    with ω hω using Tendsto.inner tendsto_const_nhds hω

/-- For i.i.d. real observations `Y` under `P` with `HasStrictQuantileAt` at all first-stage levels
and continuous `J`, `multivariateTwoStageEstimator J B` converges almost surely to
`multivariateSecondStageModel J B (targetQuantileVec n (P.map (Y 0)))`. -/
theorem tendsto_multivariateTwoStageEstimator_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {n p d : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (B : Matrix (Fin p) (Fin d) ℝ)
    (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (h_strict : ∀ k : Fin n, HasStrictQuantileAt (P.map (Y 0)) (quantileLevel n k))
    (hJ : Continuous J) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ multivariateTwoStageEstimator J B (fun j : Fin N ↦ Y j ω)) atTop
      (𝓝 (multivariateSecondStageModel J B (targetQuantileVec n (P.map (Y 0))))) :=
  tendsto_comp_const_ae_of_continuousAt P
    (continuous_multivariateSecondStageModel hJ B).continuousAt
    (tendsto_firstStageCompression_ae P n h_indep h_ident h_strict)

/-! ### Section 3.2.2: Second-Stage Least-Squares Objective and Finite-Sample OLS Estimator
(`\label{eq: TS_opt}`, `\label{eq: beta_N_M}`) -/

/-- Training design matrix $\boldsymbol{\Phi} \in \mathbb{R}^{m \times p}$ with rows `Φ i`. -/
def tsFeatureDesignMatrix {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin m) (Fin p) ℝ := Matrix.of fun i r ↦ Φ i r
/-- Unfolding of `tsFeatureDesignMatrix`. -/
theorem tsFeatureDesignMatrix_def {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p)) :
    tsFeatureDesignMatrix Φ = Matrix.of fun i r ↦ Φ i r := rfl
@[simp, grind =] theorem tsFeatureDesignMatrix_apply {m p : ℕ}
    (Φ : Fin m → EuclideanSpace ℝ (Fin p)) (i : Fin m) (r : Fin p) :
    tsFeatureDesignMatrix Φ i r = Φ i r := rfl

/-- The `i`-th entry of `tsFeatureDesignMatrix Φ *ᵥ β.ofLp` equals `⟪β, Φ i⟫`. -/
theorem tsFeatureDesignMatrix_mulVec {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (i : Fin m) :
    (tsFeatureDesignMatrix Φ *ᵥ β.ofLp) i = ⟪β, Φ i⟫ := by
  rw [mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- The `r`-th entry of `(tsFeatureDesignMatrix Φ)ᵀ *ᵥ θ_tr` equals `∑ i, θ_tr i * Φ i r`. -/
theorem tsFeatureDesignMatrix_transpose_mulVec {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p))
    (θ_tr : Fin m → ℝ) (r : Fin p) :
    ((tsFeatureDesignMatrix Φ)ᵀ *ᵥ θ_tr) r = ∑ i : Fin m, θ_tr i * Φ i r := by
  rw [mulVec, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Second-stage empirical least-squares training objective**
$\frac{1}{m} \sum_{i=1}^m (\tilde{\theta}_i - \langle \boldsymbol{\beta}, \boldsymbol{\Phi}_i
\rangle_{\mathbb{R}})^2$. -/
def tsTrainingObjective {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p)) (θ_tr : Fin m → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m, (θ_tr i - ⟪β, Φ i⟫) ^ 2
/-- Unfolding of `tsTrainingObjective`. -/
theorem tsTrainingObjective_def {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p)) (θ_tr : Fin m → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    tsTrainingObjective Φ θ_tr β = (m : ℝ)⁻¹ * ∑ i : Fin m, (θ_tr i - ⟪β, Φ i⟫) ^ 2 := rfl
@[simp, grind =] theorem tsTrainingObjective_apply {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p))
    (θ_tr : Fin m → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    tsTrainingObjective Φ θ_tr β = (m : ℝ)⁻¹ * ∑ i : Fin m, (θ_tr i - ⟪β, Φ i⟫) ^ 2 := rfl

/-- The empirical least-squares objective `tsTrainingObjective` is nonnegative. -/
theorem tsTrainingObjective_nonneg {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p))
    (θ_tr : Fin m → ℝ) (β : EuclideanSpace ℝ (Fin p)) : 0 ≤ tsTrainingObjective Φ θ_tr β :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (θ_tr i - ⟪β, Φ i⟫))

/-- `tsTrainingObjective Φ θ_tr β` equals `(m : ℝ)⁻¹` times
`ProbabilityTheory.olsObjective (tsFeatureDesignMatrix Φ) θ_tr β.ofLp`. -/
theorem tsTrainingObjective_eq_inv_mul_olsObjective {m p : ℕ}
    (Φ : Fin m → EuclideanSpace ℝ (Fin p)) (θ_tr : Fin m → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    tsTrainingObjective Φ θ_tr β =
      (m : ℝ)⁻¹ * ProbabilityTheory.olsObjective (tsFeatureDesignMatrix Φ) θ_tr β.ofLp := by
  simp_rw [tsTrainingObjective_def, ProbabilityTheory.olsObjective_def,
    tsFeatureDesignMatrix_mulVec]

/-- On compressed training samples, `tsTrainingObjective` equals the average scalar squared loss of
`twoStageEstimator J β`. -/
theorem tsTrainingObjective_comp_firstStageCompression {n p m N : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (y_tr : Fin m → Fin N → ℝ)
    (θ_tr : Fin m → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    tsTrainingObjective (fun i ↦ J (firstStageCompression n (y_tr i))) θ_tr β =
      (m : ℝ)⁻¹ * ∑ i : Fin m, scalarSquaredLoss (θ_tr i) (twoStageEstimator J β (y_tr i)) := rfl

/-- Unnormalized finite-sample feature Gram matrix $\sum_{i=1}^m \boldsymbol{\Phi}_i
\boldsymbol{\Phi}_i^{\top} \in \mathbb{R}^{p \times p}$. -/
def tsSumGramMatrix {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun r s ↦ ∑ i : Fin m, Φ i r * Φ i s
/-- Unfolding of `tsSumGramMatrix`. -/
theorem tsSumGramMatrix_def {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p)) :
    tsSumGramMatrix Φ = Matrix.of fun r s ↦ ∑ i : Fin m, Φ i r * Φ i s := rfl
@[simp, grind =] theorem tsSumGramMatrix_apply {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p))
    (r s : Fin p) : tsSumGramMatrix Φ r s = ∑ i : Fin m, Φ i r * Φ i s := rfl

/-- `tsSumGramMatrix Φ` coincides with `ProbabilityTheory.gramMatrix (tsFeatureDesignMatrix Φ)`. -/
theorem tsSumGramMatrix_eq_gramMatrix {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p)) :
    tsSumGramMatrix Φ = ProbabilityTheory.gramMatrix (tsFeatureDesignMatrix Φ) := by
  ext r s; simp [tsSumGramMatrix_apply, ProbabilityTheory.gramMatrix_apply]

/-- `tsSumGramMatrix Φ` is symmetric. -/
theorem tsSumGramMatrix_isSymm {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p)) :
    (tsSumGramMatrix Φ).IsSymm := by
  rw [tsSumGramMatrix_eq_gramMatrix]; exact ProbabilityTheory.gramMatrix_isSymm _

/-- `tsSumGramMatrix Φ` is positive semidefinite. -/
theorem tsSumGramMatrix_posSemidef {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p)) :
    (tsSumGramMatrix Φ).PosSemidef := by
  rw [tsSumGramMatrix_eq_gramMatrix]; exact ProbabilityTheory.gramMatrix_posSemidef _

/-- Unnormalized finite-sample feature-parameter cross-moment vector
$\sum_{i=1}^m \tilde{\theta}_i \boldsymbol{\Phi}_i \in \mathbb{R}^p$. -/
def tsSumCrossVec {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p)) (θ_tr : Fin m → ℝ) :
    Fin p → ℝ := fun r ↦ ∑ i : Fin m, θ_tr i * Φ i r
/-- Unfolding of `tsSumCrossVec`. -/
theorem tsSumCrossVec_def {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p)) (θ_tr : Fin m → ℝ) :
    tsSumCrossVec Φ θ_tr = fun r ↦ ∑ i : Fin m, θ_tr i * Φ i r := rfl
@[simp, grind =] theorem tsSumCrossVec_apply {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p))
    (θ_tr : Fin m → ℝ) (r : Fin p) : tsSumCrossVec Φ θ_tr r = ∑ i : Fin m, θ_tr i * Φ i r := rfl

/-- `tsSumCrossVec Φ θ_tr` coincides with `(tsFeatureDesignMatrix Φ)ᵀ *ᵥ θ_tr`. -/
theorem tsSumCrossVec_eq_transpose_mulVec {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p))
    (θ_tr : Fin m → ℝ) : tsSumCrossVec Φ θ_tr = (tsFeatureDesignMatrix Φ)ᵀ *ᵥ θ_tr := by
  ext r; rw [tsSumCrossVec_apply, tsFeatureDesignMatrix_transpose_mulVec]

/-- Normalized empirical feature Gram matrix
$\frac{1}{m} \sum_{i=1}^m \boldsymbol{\Phi}_i \boldsymbol{\Phi}_i^{\top}$. -/
def tsEmpiricalGramMatrix {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ := (m : ℝ)⁻¹ • tsSumGramMatrix Φ
/-- Unfolding of `tsEmpiricalGramMatrix`. -/
theorem tsEmpiricalGramMatrix_def {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p)) :
    tsEmpiricalGramMatrix Φ = (m : ℝ)⁻¹ • tsSumGramMatrix Φ := rfl
@[simp, grind =] theorem tsEmpiricalGramMatrix_apply {m p : ℕ}
    (Φ : Fin m → EuclideanSpace ℝ (Fin p)) (r s : Fin p) :
    tsEmpiricalGramMatrix Φ r s = (m : ℝ)⁻¹ * ∑ i : Fin m, Φ i r * Φ i s := rfl

/-- For `0 < m`, `tsSumGramMatrix Φ = (m : ℝ) • tsEmpiricalGramMatrix Φ`. -/
theorem tsSumGramMatrix_eq_smul_tsEmpiricalGramMatrix {m p : ℕ} (hm : 0 < m)
    (Φ : Fin m → EuclideanSpace ℝ (Fin p)) :
    tsSumGramMatrix Φ = (m : ℝ) • tsEmpiricalGramMatrix Φ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [tsEmpiricalGramMatrix_def, smul_smul, mul_inv_cancel₀ hm_ne, one_smul]

/-- `tsEmpiricalGramMatrix Φ` is symmetric. -/
theorem tsEmpiricalGramMatrix_isSymm {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p)) :
    (tsEmpiricalGramMatrix Φ).IsSymm := by ext r s; simp [tsEmpiricalGramMatrix_apply, mul_comm]

/-- Normalized empirical feature-parameter cross-moment vector
$\frac{1}{m} \sum_{i=1}^m \tilde{\theta}_i \boldsymbol{\Phi}_i$. -/
def tsEmpiricalCrossVec {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p)) (θ_tr : Fin m → ℝ) :
    Fin p → ℝ := (m : ℝ)⁻¹ • tsSumCrossVec Φ θ_tr
/-- Unfolding of `tsEmpiricalCrossVec`. -/
theorem tsEmpiricalCrossVec_def {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p))
    (θ_tr : Fin m → ℝ) : tsEmpiricalCrossVec Φ θ_tr = (m : ℝ)⁻¹ • tsSumCrossVec Φ θ_tr := rfl
@[simp, grind =] theorem tsEmpiricalCrossVec_apply {m p : ℕ}
    (Φ : Fin m → EuclideanSpace ℝ (Fin p)) (θ_tr : Fin m → ℝ) (r : Fin p) :
    tsEmpiricalCrossVec Φ θ_tr r = (m : ℝ)⁻¹ * ∑ i : Fin m, θ_tr i * Φ i r := rfl

/-- **Closed-form finite-sample ordinary least-squares coefficient estimator**
$\hat{\boldsymbol{\beta}} = (\sum_{i=1}^m \boldsymbol{\Phi}_i \boldsymbol{\Phi}_i^{\top})^{-1}
(\sum_{i=1}^m \tilde{\theta}_i \boldsymbol{\Phi}_i) \in \mathbb{R}^p$. -/
def tsBetaHat {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p)) (θ_tr : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 ((tsSumGramMatrix Φ)⁻¹ *ᵥ tsSumCrossVec Φ θ_tr)
/-- Unfolding of `tsBetaHat`. -/
theorem tsBetaHat_def {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p)) (θ_tr : Fin m → ℝ) :
    tsBetaHat Φ θ_tr = WithLp.toLp 2 ((tsSumGramMatrix Φ)⁻¹ *ᵥ tsSumCrossVec Φ θ_tr) := rfl
@[simp, grind =] theorem tsBetaHat_apply {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p))
    (θ_tr : Fin m → ℝ) (r : Fin p) :
    tsBetaHat Φ θ_tr r = ((tsSumGramMatrix Φ)⁻¹ *ᵥ tsSumCrossVec Φ θ_tr) r := rfl

/-- `(tsBetaHat Φ θ_tr).ofLp` equals
`ProbabilityTheory.multipleOlsEstimate (tsFeatureDesignMatrix Φ) θ_tr`. -/
theorem tsBetaHat_eq_multipleOlsEstimate {m p : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin p))
    (θ_tr : Fin m → ℝ) : (tsBetaHat Φ θ_tr).ofLp =
      ProbabilityTheory.multipleOlsEstimate (tsFeatureDesignMatrix Φ) θ_tr := by
  rw [tsBetaHat_def, ProbabilityTheory.multipleOlsEstimate_def,
    tsSumGramMatrix_eq_gramMatrix, tsSumCrossVec_eq_transpose_mulVec]

/-- When `tsSumGramMatrix Φ` has unit determinant, `tsBetaHat Φ θ_tr` satisfies the normal system
`tsSumGramMatrix Φ *ᵥ (tsBetaHat Φ θ_tr).ofLp = tsSumCrossVec Φ θ_tr`. -/
theorem tsSumGramMatrix_mulVec_tsBetaHat {m p : ℕ} {Φ : Fin m → EuclideanSpace ℝ (Fin p)}
    (hΦ : IsUnit (tsSumGramMatrix Φ).det) (θ_tr : Fin m → ℝ) :
    tsSumGramMatrix Φ *ᵥ (tsBetaHat Φ θ_tr).ofLp = tsSumCrossVec Φ θ_tr := by
  rw [tsBetaHat_eq_multipleOlsEstimate, tsSumGramMatrix_eq_gramMatrix,
    tsSumCrossVec_eq_transpose_mulVec]
  exact ProbabilityTheory.gramMatrix_mulVec_multipleOlsEstimate
    (by rwa [← tsSumGramMatrix_eq_gramMatrix]) θ_tr

/-- For `0 < m`, `β` globally minimizes `tsTrainingObjective Φ θ_tr` on `Set.univ` if and only if
`tsSumGramMatrix Φ *ᵥ β.ofLp = tsSumCrossVec Φ θ_tr`. -/
theorem isMinOn_tsTrainingObjective_iff_normalEq {m p : ℕ} (hm : 0 < m)
    (Φ : Fin m → EuclideanSpace ℝ (Fin p)) (θ_tr : Fin m → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (tsTrainingObjective Φ θ_tr) Set.univ β ↔
      tsSumGramMatrix Φ *ᵥ β.ofLp = tsSumCrossVec Φ θ_tr := by
  have hm_pos : 0 < (m : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hm)
  rw [tsSumGramMatrix_eq_gramMatrix, tsSumCrossVec_eq_transpose_mulVec,
    ← ProbabilityTheory.isMinOn_olsObjective_iff_normalEq]
  refine ⟨fun hmin b _ ↦ ?_, fun hmin b _ ↦ ?_⟩
  · have hle : tsTrainingObjective Φ θ_tr β ≤ tsTrainingObjective Φ θ_tr (WithLp.toLp 2 b) :=
      hmin (Set.mem_univ _)
    rw [tsTrainingObjective_eq_inv_mul_olsObjective,
      tsTrainingObjective_eq_inv_mul_olsObjective] at hle
    exact le_of_mul_le_mul_left hle hm_pos
  · change tsTrainingObjective Φ θ_tr β ≤ tsTrainingObjective Φ θ_tr b
    rw [tsTrainingObjective_eq_inv_mul_olsObjective, tsTrainingObjective_eq_inv_mul_olsObjective]
    exact mul_le_mul_of_nonneg_left (hmin (Set.mem_univ b.ofLp)) hm_pos.le

/-- **Global optimality of `tsBetaHat` for `tsTrainingObjective`.** When `tsSumGramMatrix Φ` has
unit determinant, `tsBetaHat Φ θ_tr` minimizes `tsTrainingObjective Φ θ_tr` on `Set.univ`. -/
theorem isMinOn_tsTrainingObjective_tsBetaHat {m p : ℕ} {Φ : Fin m → EuclideanSpace ℝ (Fin p)}
    (hΦ : IsUnit (tsSumGramMatrix Φ).det) (θ_tr : Fin m → ℝ) :
    IsMinOn (tsTrainingObjective Φ θ_tr) Set.univ (tsBetaHat Φ θ_tr) := by
  intro β _; change tsTrainingObjective Φ θ_tr (tsBetaHat Φ θ_tr) ≤ tsTrainingObjective Φ θ_tr β
  rw [tsTrainingObjective_eq_inv_mul_olsObjective, tsTrainingObjective_eq_inv_mul_olsObjective,
    tsBetaHat_eq_multipleOlsEstimate]
  exact mul_le_mul_of_nonneg_left (ProbabilityTheory.olsObjective_multipleOlsEstimate_le
    (by rwa [← tsSumGramMatrix_eq_gramMatrix]) θ_tr β.ofLp) (inv_nonneg.mpr (Nat.cast_nonneg m))

/-- **Uniqueness of the global minimizer `tsBetaHat` of `tsTrainingObjective`.** When `0 < m` and
`tsSumGramMatrix Φ` has unit determinant, `β` minimizes `tsTrainingObjective Φ θ_tr` on `Set.univ`
if and only if `β = tsBetaHat Φ θ_tr`. -/
theorem isMinOn_tsTrainingObjective_iff_eq_tsBetaHat {m p : ℕ} (hm : 0 < m)
    {Φ : Fin m → EuclideanSpace ℝ (Fin p)} (hΦ : IsUnit (tsSumGramMatrix Φ).det)
    (θ_tr : Fin m → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (tsTrainingObjective Φ θ_tr) Set.univ β ↔ β = tsBetaHat Φ θ_tr := by
  rw [isMinOn_tsTrainingObjective_iff_normalEq hm, tsSumGramMatrix_eq_gramMatrix,
    tsSumCrossVec_eq_transpose_mulVec, ← ProbabilityTheory.isMinOn_olsObjective_iff_normalEq,
    ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate
      (by rwa [← tsSumGramMatrix_eq_gramMatrix]), ← tsBetaHat_eq_multipleOlsEstimate]
  exact ⟨fun h ↦ (WithLp.ofLp_injective 2) h, fun h ↦ congrArg WithLp.ofLp h⟩

/-- **Scale invariance of `tsBetaHat` under $1/m$ normalization.** For `0 < m`, replacing
`tsSumGramMatrix` and `tsSumCrossVec` by `tsEmpiricalGramMatrix` and `tsEmpiricalCrossVec` leaves
`tsBetaHat Φ θ_tr` unchanged. -/
theorem tsBetaHat_eq_empirical_inv_mulVec {m p : ℕ} (hm : 0 < m)
    (Φ : Fin m → EuclideanSpace ℝ (Fin p)) (θ_tr : Fin m → ℝ) :
    tsBetaHat Φ θ_tr =
      WithLp.toLp 2 ((tsEmpiricalGramMatrix Φ)⁻¹ *ᵥ tsEmpiricalCrossVec Φ θ_tr) := by
  have hc : ((m : ℝ)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
  have h_smul : (m : ℝ)⁻¹ • tsSumGramMatrix Φ =
      tsSumGramMatrix Φ * ((m : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
    rw [Matrix.mul_smul, Matrix.mul_one]
  have h_inv : ((m : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
      ((m : ℝ)⁻¹)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) :=
    Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_mul, one_smul])
  rw [tsBetaHat_def, tsEmpiricalGramMatrix_def, tsEmpiricalCrossVec_def, h_smul,
    Matrix.mul_inv_rev, h_inv, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- For `0 < m`, `IsUnit (tsSumGramMatrix Φ)` holds iff `IsUnit (tsEmpiricalGramMatrix Φ)` holds. -/
theorem isUnit_tsSumGramMatrix_iff_isUnit_tsEmpiricalGramMatrix {m p : ℕ} (hm : 0 < m)
    (Φ : Fin m → EuclideanSpace ℝ (Fin p)) :
    IsUnit (tsSumGramMatrix Φ) ↔ IsUnit (tsEmpiricalGramMatrix Φ) := by
  have hm_ne : ((m : ℝ)⁻¹ : ℝ) ^ p ≠ 0 :=
    pow_ne_zero p (inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne'))
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, tsEmpiricalGramMatrix_def,
    Matrix.det_smul, Fintype.card_fin, isUnit_iff_ne_zero, isUnit_iff_ne_zero, mul_ne_zero_iff,
    and_iff_right hm_ne]


end Papers.arxiv_2508_18201

end
