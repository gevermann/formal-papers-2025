module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Meza, Rahul Singh, "Canonical
   correlation regression with noisy data", arXiv:2512.22697 (v1),
   https://arxiv.org/abs/2512.22697v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22697.SubspaceAndSVD
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Model, Assumptions, and Canonical Correlation Regression Estimators

This module formalizes the linear instrumental variable model with noisy covariates and noisy
instruments, the spectral regime assumptions, the canonical correlation regression (CCR) family of
spectrally regularized two-stage least squares estimators, the four motivating special cases
(Oracle 2SLS, PCA-2SLS, Whiten-2SLS, and CCA-2SLS), and the covariate-space orthogonal projectors
used to decompose mean square error under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_22697.nsr`, `Papers.arxiv_2512_22697.condNum`,
  `Papers.arxiv_2512_22697.genCondNum`, `Papers.arxiv_2512_22697.subspaceOverlap`,
  `Papers.arxiv_2512_22697.oracleWeightedCorr`, `Papers.arxiv_2512_22697.weightedCorr`,
  `Papers.arxiv_2512_22697.ccrRegressor`, `Papers.arxiv_2512_22697.minNormLeastSquares`,
  `Papers.arxiv_2512_22697.ccrEstimator`: noise-to-signal ratios, condition numbers, overlap
  matrices, and CCR estimator $\widehat{\beta} = \widecheck{P}^\dagger Y$.
* `Papers.arxiv_2512_22697.piRow`, `Papers.arxiv_2512_22697.piNull`,
  `Papers.arxiv_2512_22697.piPerp`, `Papers.arxiv_2512_22697.piNullOracle`,
  `Papers.arxiv_2512_22697.piPerpOracle`: empirical and oracle covariate-space projectors.
* `Papers.arxiv_2512_22697.IsBoundedMinNormTarget`,
  `Papers.arxiv_2512_22697.IsIndepBoundedDisturbance`,
  `Papers.arxiv_2512_22697.HasZeroMeanDisturbance`,
  `Papers.arxiv_2512_22697.IsLowRankIVPair`,
  `Papers.arxiv_2512_22697.HasFullSubspaceOverlap`,
  `Papers.arxiv_2512_22697.HasLowNoiseToSignal`,
  `Papers.arxiv_2512_22697.HasWellConditionedWeights`,
  `Papers.arxiv_2512_22697.HasDominantWeightConditioning`,
  `Papers.arxiv_2512_22697.HasLowCovariateNoiseRatio`,
  `Papers.arxiv_2512_22697.HasLimitedWeightingBias`,
  `Papers.arxiv_2512_22697.HasRestrictedEigenvalue`,
  `Papers.arxiv_2512_22697.HasRankAtLeastEight`: model and spectral regime assumptions.
* `Papers.arxiv_2512_22697.oracle_twoSLS_regressor_eq`,
  `Papers.arxiv_2512_22697.oracle_twoSLS_noiseless_recovery`,
  `Papers.arxiv_2512_22697.pca_twoSLS_regressor_eq`,
  `Papers.arxiv_2512_22697.whiten_twoSLS_regressor_eq`,
  `Papers.arxiv_2512_22697.cca_twoSLS_regressor_eq`: algebraic identifications for Oracle 2SLS,
  PCA-2SLS, Whiten-2SLS, and CCA-2SLS as instances of canonical correlation regression.

## Source correspondence

Corresponds to `arXiv:2512.22697v1`, Sections `\label{sec:model}`, and
`\label{sec:theory}` (`2_model.tex`, `3_algo.tex`, `4_upper.tex`, and `A_proofs.tex`):
* Assumption `\label{ass:bounded_beta}`: `IsBoundedMinNormTarget`.
* Assumption `\label{ass:var_bounded}`: `IsIndepBoundedDisturbance`, `HasZeroMeanDisturbance`.
* Assumption `\label{ass:rank}`: `IsLowRankIVPair`, `IsRankCompactSVD`.
* Assumption `\label{ass:full-overlap}`: `HasFullSubspaceOverlap`.
* Assumption `\label{ass:small-noise}`: `HasLowNoiseToSignal`.
* Example `\label{ex:oracle}`: `oracle_twoSLS_regressor_eq`, `oracle_twoSLS_noiseless_recovery`.
* Example `\label{ex:pca}`: `pca_twoSLS_regressor_eq`.
* Example `\label{ex:whiten}`: `whiten_twoSLS_regressor_eq`.
* Example `\label{ex:cca}`: `cca_twoSLS_regressor_eq`.
* Definition (`3_algo.tex:94-100`): `ccrRegressor`, `ccrEstimator`.
* Assumptions `\label{ass:tilting-spectrum}`, `\label{ass:rank8}`:
  `HasWellConditionedWeights`, `HasDominantWeightConditioning`, `HasLowCovariateNoiseRatio`,
  `HasLimitedWeightingBias`, `HasRestrictedEigenvalue`, `HasRankAtLeastEight`.

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on conditional mean orthogonality
under `\label{ass:var_bounded}`, truncated vs. full overlap rank in `\label{ass:full-column-rank}`,
and the lower-bound conditioning direction `HasDominantWeightConditioning` for
`\label{cor:projected-dominated}`.
-/

public section

namespace Papers.arxiv_2512_22697

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix

/-! ### 1. Spectral Quantities, CCR Estimators, and Covariate Space Projectors -/

/-- Noise-to-signal ratio $\mathrm{NSR} = \|H\|_2^2 / \sigma_r(A)^2$ at target rank $r$. -/
noncomputable def nsr {m d : ℕ} (A H : Matrix (Fin m) (Fin d) ℝ) (r : ℕ) : ℝ :=
  (Matrix.spectralNorm H / A.singularValue (r - 1)) ^ 2

theorem nsr_def {m d : ℕ} (A H : Matrix (Fin m) (Fin d) ℝ) (r : ℕ) :
    nsr A H r = (Matrix.spectralNorm H / A.singularValue (r - 1)) ^ 2 := by rfl

theorem nsr_nonneg {m d : ℕ} (A H : Matrix (Fin m) (Fin d) ℝ) (r : ℕ) : 0 ≤ nsr A H r :=
  sq_nonneg _

/-- Condition number $\kappa(A) = \sigma_1(A) / \sigma_r(A)$ relative to rank $r$. -/
noncomputable def condNum {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (r : ℕ) : ℝ :=
  A.singularValue 0 / A.singularValue (r - 1)

theorem condNum_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (r : ℕ) :
    condNum A r = A.singularValue 0 / A.singularValue (r - 1) := by rfl

/-- Generalized condition number $\kappa(A, A') = \sigma_1(A) / \sigma_{r'}(A')$. -/
noncomputable def genCondNum {m₁ d₁ m₂ d₂ : ℕ} (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (A' : Matrix (Fin m₂) (Fin d₂) ℝ) (r' : ℕ) : ℝ :=
  A.singularValue 0 / A'.singularValue (r' - 1)

theorem genCondNum_def {m₁ d₁ m₂ d₂ : ℕ} (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (A' : Matrix (Fin m₂) (Fin d₂) ℝ) (r' : ℕ) :
    genCondNum A A' r' = A.singularValue 0 / A'.singularValue (r' - 1) := by rfl

/-- Subspace overlap matrix $\widetilde{U}^\top U \in \mathbb{R}^{\ell \times k}$ whose singular
values are the canonical correlations between the two column subspaces. -/
def subspaceOverlap {n ℓ k : ℕ} (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin ℓ) (Fin k) ℝ :=
  U_Wᵀ * U_X

theorem subspaceOverlap_def {n ℓ k : ℕ} (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) : subspaceOverlap U_W U_X = U_Wᵀ * U_X := by rfl

@[simp] theorem subspaceOverlap_apply {n ℓ k : ℕ} (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) (i : Fin ℓ) (j : Fin k) :
    subspaceOverlap U_W U_X i j = (U_Wᵀ * U_X) i j := by rfl

/-- Oracle weighted canonical correlation matrix
$\Delta_* = (\widetilde{U}_*^\top U_*) \Sigma_*$. -/
def oracleWeightedCorr {n p q k ℓ : ℕ} (DX : Matrix.CompactSVD n p k)
    (DW : Matrix.CompactSVD n q ℓ) : Matrix (Fin ℓ) (Fin k) ℝ :=
  (DW.Uᵀ * DX.U) * Matrix.diagonal DX.s

theorem oracleWeightedCorr_def {n p q k ℓ : ℕ} (DX : Matrix.CompactSVD n p k)
    (DW : Matrix.CompactSVD n q ℓ) :
    oracleWeightedCorr DX DW = (DW.Uᵀ * DX.U) * Matrix.diagonal DX.s := by rfl

/-- Empirical weighted canonical correlation matrix
$\Delta(A_L, A_R) = A_L (\widetilde{U}_\ell^\top U_k) A_R \in \mathbb{R}^{\ell \times k}$. -/
def weightedCorr {n ℓ k : ℕ} (U_W : Matrix (Fin n) (Fin ℓ) ℝ) (U_X : Matrix (Fin n) (Fin k) ℝ)
    (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ) (A_R : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin ℓ) (Fin k) ℝ :=
  A_L * (U_Wᵀ * U_X) * A_R

theorem weightedCorr_def {n ℓ k : ℕ} (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) :
    weightedCorr U_W U_X A_L A_R = A_L * (U_Wᵀ * U_X) * A_R := by rfl

/-- First-stage projected regressor matrix
$\widecheck{P} = \widetilde{U}_\ell A_L (\widetilde{U}_\ell^\top U_k) A_R V_k^\top$
of canonical correlation regression. -/
def ccrRegressor {n p ℓ k : ℕ} (U_W : Matrix (Fin n) (Fin ℓ) ℝ) (U_X : Matrix (Fin n) (Fin k) ℝ)
    (V_X : Matrix (Fin p) (Fin k) ℝ) (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  U_W * weightedCorr U_W U_X A_L A_R * V_Xᵀ

theorem ccrRegressor_def {n p ℓ k : ℕ} (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) (V_X : Matrix (Fin p) (Fin k) ℝ)
    (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ) (A_R : Matrix (Fin k) (Fin k) ℝ) :
    ccrRegressor U_W U_X V_X A_L A_R = U_W * weightedCorr U_W U_X A_L A_R * V_Xᵀ := by rfl

/-- Minimal-$\ell_2$-norm second-stage least-squares estimator
$\widehat{\beta} = \widecheck{P}^\dagger Y$. -/
noncomputable def minNormLeastSquares {n p : ℕ} (Pcheck : Matrix (Fin n) (Fin p) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  Pcheck.pinv.toEuclideanLin Y

theorem minNormLeastSquares_def {n p : ℕ} (Pcheck : Matrix (Fin n) (Fin p) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) :
    minNormLeastSquares Pcheck Y = Pcheck.pinv.toEuclideanLin Y := by rfl

/-- Canonical correlation regression estimator $\widehat{\beta} = \widecheck{P}^\dagger Y$ with
diagonal weighting matrices $A_L$ and $A_R$. -/
noncomputable def ccrEstimator {n p ℓ k : ℕ} (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) (V_X : Matrix (Fin p) (Fin k) ℝ)
    (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ) (A_R : Matrix (Fin k) (Fin k) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  minNormLeastSquares (ccrRegressor U_W U_X V_X A_L A_R) Y

theorem ccrEstimator_def {n p ℓ k : ℕ} (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) (V_X : Matrix (Fin p) (Fin k) ℝ)
    (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ) (A_R : Matrix (Fin k) (Fin k) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) :
    ccrEstimator U_W U_X V_X A_L A_R Y =
      (ccrRegressor U_W U_X V_X A_L A_R).pinv.toEuclideanLin Y := by rfl

/-- Covariate row-space projector $\Pi_{\mathrm{row}} = V_k \mathrm{proj}_\Delta V_k^\top$. -/
noncomputable def piRow {p ℓ k : ℕ} (V_k : Matrix (Fin p) (Fin k) ℝ)
    (Δ : Matrix (Fin ℓ) (Fin k) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  V_k * rowProj Δ * V_kᵀ

theorem piRow_def {p ℓ k : ℕ} (V_k : Matrix (Fin p) (Fin k) ℝ)
    (Δ : Matrix (Fin ℓ) (Fin k) ℝ) : piRow V_k Δ = V_k * rowProj Δ * V_kᵀ := by rfl

/-- Uninformative in-span projector
$\Pi_{\mathrm{null}} = V_k (I_k - \mathrm{proj}_\Delta) V_k^\top$. -/
noncomputable def piNull {p ℓ k : ℕ} (V_k : Matrix (Fin p) (Fin k) ℝ)
    (Δ : Matrix (Fin ℓ) (Fin k) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  V_k * (1 - rowProj Δ) * V_kᵀ

theorem piNull_def {p ℓ k : ℕ} (V_k : Matrix (Fin p) (Fin k) ℝ)
    (Δ : Matrix (Fin ℓ) (Fin k) ℝ) : piNull V_k Δ = V_k * (1 - rowProj Δ) * V_kᵀ := by rfl

/-- Orthogonal rejection projector $\Pi_\perp = I_p - V_k V_k^\top$. -/
def piPerp {p k : ℕ} (V_k : Matrix (Fin p) (Fin k) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  1 - V_k * V_kᵀ

theorem piPerp_def {p k : ℕ} (V_k : Matrix (Fin p) (Fin k) ℝ) :
    piPerp V_k = 1 - V_k * V_kᵀ := by rfl

/-- Oracle null-space projector
$\Pi^*_{\mathrm{null}} = V_* (I_k - \mathrm{proj}_{\Delta_*}) V_*^\top$. -/
noncomputable def piNullOracle {n p q k ℓ : ℕ} (DX : Matrix.CompactSVD n p k)
    (DW : Matrix.CompactSVD n q ℓ) : Matrix (Fin p) (Fin p) ℝ :=
  piNull DX.V (oracleWeightedCorr DX DW)

theorem piNullOracle_def {n p q k ℓ : ℕ} (DX : Matrix.CompactSVD n p k)
    (DW : Matrix.CompactSVD n q ℓ) :
    piNullOracle DX DW = DX.V * (1 - rowProj (oracleWeightedCorr DX DW)) * DX.Vᵀ := by rfl

/-- Oracle orthogonal complement projector $\Pi^*_\perp = I_p - V_* V_*^\top$. -/
def piPerpOracle {n p k : ℕ} (DX : Matrix.CompactSVD n p k) : Matrix (Fin p) (Fin p) ℝ :=
  piPerp DX.V

theorem piPerpOracle_def {n p k : ℕ} (DX : Matrix.CompactSVD n p k) :
    piPerpOracle DX = 1 - DX.V * DX.Vᵀ := by rfl

/-! ### 2. Standing and Spectral Regime Assumptions -/

/-- Parameter-class assumption: $\beta^*$ is the minimal-$\ell_2$-norm element satisfying
$X \beta^* = X \beta_0$, bounded in $\ell_2$ norm by radius $B > 0$. -/
def IsBoundedMinNormTarget {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ βStar : EuclideanSpace ℝ (Fin p)) (B : ℝ) : Prop :=
  X.toEuclideanLin βStar = X.toEuclideanLin β₀ ∧
    (∀ β : EuclideanSpace ℝ (Fin p), X.toEuclideanLin β = X.toEuclideanLin β₀ →
      ‖βStar‖ ≤ ‖β‖) ∧
    0 < B ∧ ‖βStar‖ ≤ B

@[simp] theorem isBoundedMinNormTarget_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {β₀ βStar : EuclideanSpace ℝ (Fin p)} {B : ℝ} :
    IsBoundedMinNormTarget X β₀ βStar B ↔
      X.toEuclideanLin βStar = X.toEuclideanLin β₀ ∧
      (∀ β : EuclideanSpace ℝ (Fin p), X.toEuclideanLin β = X.toEuclideanLin β₀ →
        ‖βStar‖ ≤ ‖β‖) ∧
      0 < B ∧ ‖βStar‖ ≤ B := by exact Iff.rfl

theorem IsRankCompactSVD.isCompactSVD {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {A : Matrix (Fin m) (Fin d) ℝ} (h : IsRankCompactSVD D A) : D.IsCompactSVD A :=
  (isRankCompactSVD_iff.mp h).1

theorem IsRankCompactSVD.antitone_s {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {A : Matrix (Fin m) (Fin d) ℝ} (h : IsRankCompactSVD D A) : Antitone D.s :=
  (isRankCompactSVD_iff.mp h).2.1

theorem IsRankCompactSVD.s_pos {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {A : Matrix (Fin m) (Fin d) ℝ} (h : IsRankCompactSVD D A) (i : Fin r) : 0 < D.s i :=
  (isRankCompactSVD_iff.mp h).2.2 i

theorem IsRankCompactSVD.isOrthonormalCols_U {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {A : Matrix (Fin m) (Fin d) ℝ} (h : IsRankCompactSVD D A) : D.U.IsOrthonormalCols :=
  ((Matrix.CompactSVD.isCompactSVD_def D A).mp h.isCompactSVD).1

theorem IsRankCompactSVD.isOrthonormalCols_V {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {A : Matrix (Fin m) (Fin d) ℝ} (h : IsRankCompactSVD D A) : D.V.IsOrthonormalCols :=
  ((Matrix.CompactSVD.isCompactSVD_def D A).mp h.isCompactSVD).2.1

theorem IsRankCompactSVD.eq_eval {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {A : Matrix (Fin m) (Fin d) ℝ} (h : IsRankCompactSVD D A) : A = D.eval :=
  ((Matrix.CompactSVD.isCompactSVD_def D A).mp h.isCompactSVD).2.2.2

theorem IsTruncatedCompactSVD.isOrthonormalCols_U {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {Z : Matrix (Fin m) (Fin d) ℝ} (h : IsTruncatedCompactSVD D Z) : D.U.IsOrthonormalCols :=
  ((Matrix.CompactSVD.isCompactSVD_def D D.eval).mp h.isCompactSVD_eval).1

theorem IsTruncatedCompactSVD.isOrthonormalCols_V {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {Z : Matrix (Fin m) (Fin d) ℝ} (h : IsTruncatedCompactSVD D Z) : D.V.IsOrthonormalCols :=
  ((Matrix.CompactSVD.isCompactSVD_def D D.eval).mp h.isCompactSVD_eval).2.1

private theorem conjTranspose_real_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) : Aᴴ = Aᵀ := by
  ext i j; simp [Matrix.conjTranspose_apply]

/-- Unique characterization of the minimal-norm target parameter as
$\beta^* = X^\dagger (X \beta_0)$, which therefore lies in the row space of $X$. -/
theorem IsBoundedMinNormTarget.eq_rowProj_beta0 {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {β₀ βStar : EuclideanSpace ℝ (Fin p)} {B : ℝ}
    (h : IsBoundedMinNormTarget X β₀ βStar B) :
    βStar = (rowProj X).toEuclideanLin β₀ := by
  let β_proj : EuclideanSpace ℝ (Fin p) := (rowProj X).toEuclideanLin β₀
  have hmul_np : ∀ (A : Matrix (Fin n) (Fin p) ℝ) (M : Matrix (Fin p) (Fin p) ℝ)
      (v : EuclideanSpace ℝ (Fin p)),
      (A * M).toEuclideanLin v = A.toEuclideanLin (M.toEuclideanLin v) := fun A M v ↦ by
    ext i; exact (congrFun (Matrix.mulVec_mulVec v.ofLp A M) i).symm
  have hXproj : X.toEuclideanLin β_proj = X.toEuclideanLin β₀ := by
    rw [← hmul_np, self_mul_rowProj]
  have hle : ‖βStar‖ ≤ ‖β_proj‖ := h.2.1 β_proj hXproj
  have horth : ⟪β_proj, βStar - β_proj⟫_ℝ = 0 := by
    have hdiff : X.toEuclideanLin (βStar - β_proj) = 0 := by
      rw [map_sub, h.1, hXproj, sub_self]
    have hconj : (rowProj X)ᴴ = rowProj X := by
      rw [conjTranspose_real_eq, rowProj_transpose]
    calc ⟪(rowProj X).toEuclideanLin β₀, βStar - β_proj⟫_ℝ
        = ⟪β₀, (rowProj X)ᴴ.toEuclideanLin (βStar - β_proj)⟫_ℝ := by
          rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      _ = ⟪β₀, (X.pinv * X).toEuclideanLin (βStar - β_proj)⟫_ℝ := by rw [hconj, rowProj_def]
      _ = ⟪β₀, X.pinv.toEuclideanLin (X.toEuclideanLin (βStar - β_proj))⟫_ℝ := by
          congr 1; ext i
          exact (congrFun (Matrix.mulVec_mulVec (βStar - β_proj).ofLp X.pinv X) i).symm
      _ = 0 := by rw [hdiff, map_zero, inner_zero_right]
  have hpyth : ‖βStar‖ ^ 2 = ‖β_proj‖ ^ 2 + ‖βStar - β_proj‖ ^ 2 := by
    have heq : βStar = β_proj + (βStar - β_proj) := (add_sub_cancel β_proj βStar).symm
    nth_rw 1 [heq]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hle_sq : ‖βStar‖ ^ 2 ≤ ‖β_proj‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hzero : ‖βStar - β_proj‖ = 0 := by
    nlinarith [sq_nonneg ‖βStar - β_proj‖, norm_nonneg (βStar - β_proj)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Under the minimal-norm target assumption, $\Pi^*_\perp \beta^* = 0$. -/
theorem IsBoundedMinNormTarget.piPerpOracle_apply_eq_zero {n p k : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} {DX : Matrix.CompactSVD n p k}
    {β₀ βStar : EuclideanSpace ℝ (Fin p)} {B : ℝ}
    (hDX : IsRankCompactSVD DX X) (hβ : IsBoundedMinNormTarget X β₀ βStar B) :
    (piPerpOracle DX).toEuclideanLin βStar = 0 := by
  rw [hβ.eq_rowProj_beta0, hDX.rowProj_eq, piPerpOracle_def]
  have hVtV : DX.Vᵀ * DX.V = 1 := Matrix.isOrthonormalCols_iff.mp hDX.isOrthonormalCols_V
  have hprod : (1 - DX.V * DX.Vᵀ) * (DX.V * DX.Vᵀ) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc DX.V, ← Matrix.mul_assoc DX.Vᵀ,
      hVtV, Matrix.one_mul, sub_self]
  have hmul : ((1 - DX.V * DX.Vᵀ) * (DX.V * DX.Vᵀ)).toEuclideanLin β₀ =
      (1 - DX.V * DX.Vᵀ).toEuclideanLin ((DX.V * DX.Vᵀ).toEuclideanLin β₀) := by
    ext i
    exact (congrFun (Matrix.mulVec_mulVec β₀.ofLp (1 - DX.V * DX.Vᵀ) (DX.V * DX.Vᵀ)) i).symm
  rw [← hmul, hprod, map_zero, LinearMap.zero_apply]

/-- Structural disturbance law conditional on $(X, W, H_X, H_W)$: coordinates
$\varepsilon_1^*, \dots, \varepsilon_n^*$ are mutually independent with integrable squares bounded
by $\bar\sigma^2$. -/
def IsIndepBoundedDisturbance {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) {n : ℕ}
    (ε : Ω → EuclideanSpace ℝ (Fin n)) (σBar : ℝ) : Prop :=
  IsProbabilityMeasure ℙ ∧ 0 ≤ σBar ∧
    iIndepFun (fun i ω ↦ ε ω i) ℙ ∧
    (∀ i : Fin n, MemLp (fun ω ↦ ε ω i) 2 ℙ) ∧
    ∀ i : Fin n, ∫ ω, (ε ω i) ^ 2 ∂ℙ ≤ σBar ^ 2

@[simp] theorem isIndepBoundedDisturbance_iff {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {n : ℕ} {ε : Ω → EuclideanSpace ℝ (Fin n)} {σBar : ℝ} :
    IsIndepBoundedDisturbance ℙ ε σBar ↔
      IsProbabilityMeasure ℙ ∧ 0 ≤ σBar ∧
      iIndepFun (fun i ω ↦ ε ω i) ℙ ∧
      (∀ i : Fin n, MemLp (fun ω ↦ ε ω i) 2 ℙ) ∧
      ∀ i : Fin n, ∫ ω, (ε ω i) ^ 2 ∂ℙ ≤ σBar ^ 2 := by exact Iff.rfl

/-- Zero conditional mean condition $\mathbb{E}[\varepsilon_i^* \mid X, W, H_X, H_W] = 0$ on the
conditioned disturbance law. -/
def HasZeroMeanDisturbance {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) {n : ℕ}
    (ε : Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, ∫ ω, ε ω i ∂ℙ = 0

@[simp] theorem hasZeroMeanDisturbance_iff {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {n : ℕ} {ε : Ω → EuclideanSpace ℝ (Fin n)} :
    HasZeroMeanDisturbance ℙ ε ↔ ∀ i : Fin n, ∫ ω, ε ω i ∂ℙ = 0 := by exact Iff.rfl

/-- Low-rank signal assumption: $\mathrm{rank}(X) = k \le \min(n, p)$,
$\mathrm{rank}(W) = \ell \le \min(n, q)$, and $1 \le k \le \ell$. -/
def IsLowRankIVPair {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (k ℓ : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ ℓ ∧ k ≤ min n p ∧ ℓ ≤ min n q ∧ X.rank = k ∧ W.rank = ℓ

@[simp] theorem isLowRankIVPair_iff {n p q : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {W : Matrix (Fin n) (Fin q) ℝ} {k ℓ : ℕ} :
    IsLowRankIVPair X W k ℓ ↔
      1 ≤ k ∧ k ≤ ℓ ∧ k ≤ min n p ∧ ℓ ≤ min n q ∧ X.rank = k ∧ W.rank = ℓ := by exact Iff.rfl

/-- Relevant-instrument overlap assumption:
$\widetilde{U}_*^\top U_* \in \mathbb{R}^{\ell \times k}$ has full column rank $k$. -/
def HasFullSubspaceOverlap {n ℓ k : ℕ} (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  (U_Wᵀ * U_X).rank = k

@[simp] theorem hasFullSubspaceOverlap_iff {n ℓ k : ℕ} {U_W : Matrix (Fin n) (Fin ℓ) ℝ}
    {U_X : Matrix (Fin n) (Fin k) ℝ} :
    HasFullSubspaceOverlap U_W U_X ↔ (U_Wᵀ * U_X).rank = k := by exact Iff.rfl

/-- Equivalence between full column rank of $\widetilde{U}_*^\top U_*$ and positivity of its
$k$-th singular value when $1 \le k \le \ell$. -/
theorem hasFullSubspaceOverlap_iff_singularValue_pos {n ℓ k : ℕ}
    {U_W : Matrix (Fin n) (Fin ℓ) ℝ} {U_X : Matrix (Fin n) (Fin k) ℝ} (hk : 1 ≤ k) :
    HasFullSubspaceOverlap U_W U_X ↔ 0 < (U_Wᵀ * U_X).singularValue (k - 1) := by
  rw [hasFullSubspaceOverlap_iff, Matrix.singularValue_pos_iff]
  have hle : (U_Wᵀ * U_X).rank ≤ k := by
    simpa using Matrix.rank_le_width (U_Wᵀ * U_X)
  omega

/-- Under full subspace overlap and positive singular values of $X$, the oracle weighted
correlation matrix $\Delta_* = (\widetilde{U}_*^\top U_*) \Sigma_*$ has full column rank $k$,
so $\Pi^*_{\mathrm{null}} = 0$. -/
theorem oracleWeightedCorr_rank_eq {n p q k ℓ : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {DX : Matrix.CompactSVD n p k} (DW : Matrix.CompactSVD n q ℓ)
    (hDX : IsRankCompactSVD DX X) (hover : HasFullSubspaceOverlap DW.U DX.U) :
    (oracleWeightedCorr DX DW).rank = k := by
  rw [oracleWeightedCorr_def]
  have hpos := hDX.s_pos
  have hdet : IsUnit (Matrix.diagonal DX.s).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne'
  have hle1 : ((DW.Uᵀ * DX.U) * Matrix.diagonal DX.s).rank ≤ (DW.Uᵀ * DX.U).rank :=
    Matrix.rank_mul_le_left _ _
  have hle2 : (DW.Uᵀ * DX.U).rank ≤ ((DW.Uᵀ * DX.U) * Matrix.diagonal DX.s).rank := by
    calc (DW.Uᵀ * DX.U).rank
        = (((DW.Uᵀ * DX.U) * Matrix.diagonal DX.s) * (Matrix.diagonal DX.s)⁻¹).rank := by
          rw [Matrix.mul_assoc, (Matrix.diagonal DX.s).mul_nonsing_inv hdet, Matrix.mul_one]
      _ ≤ ((DW.Uᵀ * DX.U) * Matrix.diagonal DX.s).rank := Matrix.rank_mul_le_left _ _
  rw [hasFullSubspaceOverlap_iff] at hover
  omega

theorem piNullOracle_eq_zero {n p q k ℓ : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {DX : Matrix.CompactSVD n p k} (DW : Matrix.CompactSVD n q ℓ)
    (hDX : IsRankCompactSVD DX X) (hover : HasFullSubspaceOverlap DW.U DX.U) :
    piNullOracle DX DW = 0 := by
  rw [piNullOracle_def, rowProj_eq_one_of_rank_eq (oracleWeightedCorr_rank_eq DW hDX hover),
    sub_self, Matrix.mul_zero, Matrix.zero_mul]

/-- Low noise-to-signal ratio assumption: $\|H_X\|_2 \le c_0 \sigma_k(X)$ and
$\|H_W\|_2 \le c_0 \sigma_\ell(W)$. -/
def HasLowNoiseToSignal {n p q : ℕ} (X H_X : Matrix (Fin n) (Fin p) ℝ)
    (W H_W : Matrix (Fin n) (Fin q) ℝ) (k ℓ : ℕ) (c₀ : ℝ) : Prop :=
  0 ≤ c₀ ∧
    Matrix.spectralNorm H_X ≤ c₀ * X.singularValue (k - 1) ∧
    Matrix.spectralNorm H_W ≤ c₀ * W.singularValue (ℓ - 1)

@[simp] theorem hasLowNoiseToSignal_iff {n p q : ℕ} {X H_X : Matrix (Fin n) (Fin p) ℝ}
    {W H_W : Matrix (Fin n) (Fin q) ℝ} {k ℓ : ℕ} {c₀ : ℝ} :
    HasLowNoiseToSignal X H_X W H_W k ℓ c₀ ↔
      0 ≤ c₀ ∧
      Matrix.spectralNorm H_X ≤ c₀ * X.singularValue (k - 1) ∧
      Matrix.spectralNorm H_W ≤ c₀ * W.singularValue (ℓ - 1) := by exact Iff.rfl

/-- Positive definite diagonal weighting pair $(A_L, A_R)$ of sizes $\ell \times \ell$ and
$k \times k$. -/
def IsPosDiagWeights {ℓ k : ℕ} (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  (∃ dL : Fin ℓ → ℝ, (∀ i, 0 < dL i) ∧ A_L = Matrix.diagonal dL) ∧
  (∃ dR : Fin k → ℝ, (∀ j, 0 < dR j) ∧ A_R = Matrix.diagonal dR)

@[simp] theorem isPosDiagWeights_iff {ℓ k : ℕ} {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {A_R : Matrix (Fin k) (Fin k) ℝ} :
    IsPosDiagWeights A_L A_R ↔
      (∃ dL : Fin ℓ → ℝ, (∀ i, 0 < dL i) ∧ A_L = Matrix.diagonal dL) ∧
      (∃ dR : Fin k → ℝ, (∀ j, 0 < dR j) ∧ A_R = Matrix.diagonal dR) := by exact Iff.rfl

/-- Well-conditioned weights condition as stated with upper order:
$\frac{\kappa(A_L)}{\sigma_{\min}(A_R)} \le C_6 \frac{\kappa(W)}{\sigma_{\min}(X)}$. -/
def HasWellConditionedWeights {n p q ℓ k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) (C₆ : ℝ) : Prop :=
  0 < C₆ ∧
    condNum A_L ℓ / A_R.singularValue (k - 1) ≤
      C₆ * (condNum W ℓ / X.singularValue (k - 1))

@[simp] theorem hasWellConditionedWeights_iff {n p q ℓ k : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {W : Matrix (Fin n) (Fin q) ℝ} {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {A_R : Matrix (Fin k) (Fin k) ℝ} {C₆ : ℝ} :
    HasWellConditionedWeights X W A_L A_R C₆ ↔
      0 < C₆ ∧
      condNum A_L ℓ / A_R.singularValue (k - 1) ≤
        C₆ * (condNum W ℓ / X.singularValue (k - 1)) := by exact Iff.rfl

/-- Lower-bound weight-conditioning relation ensuring the projected weighting bias dominates
the remaining subspace error:
$\frac{\kappa(W)}{\sigma_{\min}(X)} \le C_6 \frac{\kappa(A_L)}{c \, \sigma_{\min}(A_R)}$. -/
def HasDominantWeightConditioning {n p q ℓ k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) (c C₆ : ℝ) : Prop :=
  0 < c ∧ 0 < C₆ ∧
    condNum W ℓ / X.singularValue (k - 1) ≤
      C₆ * (condNum A_L ℓ / (c * A_R.singularValue (k - 1)))

@[simp] theorem hasDominantWeightConditioning_iff {n p q ℓ k : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {W : Matrix (Fin n) (Fin q) ℝ} {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {A_R : Matrix (Fin k) (Fin k) ℝ} {c C₆ : ℝ} :
    HasDominantWeightConditioning X W A_L A_R c C₆ ↔
      0 < c ∧ 0 < C₆ ∧
      condNum W ℓ / X.singularValue (k - 1) ≤
        C₆ * (condNum A_L ℓ / (c * A_R.singularValue (k - 1))) := by exact Iff.rfl

/-- Low covariate noise-to-signal condition ensuring weighting bias dominates conditioning bias
($\sigma_{\max}(A_R) / \sigma_{\max}(X) \le C_7 \sqrt{1 + \mathrm{NSR}_W / \mathrm{NSR}_X}$
with nonzero $\mathrm{NSR}_X$). -/
def HasLowCovariateNoiseRatio {n p q k : ℕ} (X H_X : Matrix (Fin n) (Fin p) ℝ)
    (W H_W : Matrix (Fin n) (Fin q) ℝ) (A_R : Matrix (Fin k) (Fin k) ℝ) (ℓ : ℕ)
    (C₇ : ℝ) : Prop :=
  0 < C₇ ∧ 0 < nsr X H_X k ∧
    A_R.singularValue 0 / X.singularValue 0 ≤
      C₇ * Real.sqrt (1 + nsr W H_W ℓ / nsr X H_X k)

@[simp] theorem hasLowCovariateNoiseRatio_iff {n p q k : ℕ}
    {X H_X : Matrix (Fin n) (Fin p) ℝ} {W H_W : Matrix (Fin n) (Fin q) ℝ}
    {A_R : Matrix (Fin k) (Fin k) ℝ} {ℓ : ℕ} {C₇ : ℝ} :
    HasLowCovariateNoiseRatio X H_X W H_W A_R ℓ C₇ ↔
      0 < C₇ ∧ 0 < nsr X H_X k ∧
      A_R.singularValue 0 / X.singularValue 0 ≤
        C₇ * Real.sqrt (1 + nsr W H_W ℓ / nsr X H_X k) := by exact Iff.rfl

/-- Limited weighting-bias condition:
$\|I_\ell - A_L\|_2^2 \sigma_{\max}(X)^2 + \|A_L\|_2^2 \|\Sigma_* - A_R\|_2^2 \le C_8$. -/
def HasLimitedWeightingBias {n p k ℓ : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (DX : Matrix.CompactSVD n p k) (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) (C₈ : ℝ) : Prop :=
  0 ≤ C₈ ∧
    Matrix.spectralNorm (1 - A_L) ^ 2 * X.singularValue 0 ^ 2 +
      Matrix.spectralNorm A_L ^ 2 * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2 ≤ C₈

@[simp] theorem hasLimitedWeightingBias_iff {n p k ℓ : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {DX : Matrix.CompactSVD n p k} {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {A_R : Matrix (Fin k) (Fin k) ℝ} {C₈ : ℝ} :
    HasLimitedWeightingBias X DX A_L A_R C₈ ↔
      0 ≤ C₈ ∧
      Matrix.spectralNorm (1 - A_L) ^ 2 * X.singularValue 0 ^ 2 +
        Matrix.spectralNorm A_L ^ 2 *
          Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2 ≤ C₈ := by
  exact Iff.rfl

/-- Row truncation $E_r^\top Q \in \mathbb{R}^{r \times m}$ selecting the first $r$ rows of $Q$. -/
def rowTruncate {q' m r : ℕ} (hr : r ≤ q') (Q : Matrix (Fin q') (Fin m) ℝ) :
    Matrix (Fin r) (Fin m) ℝ :=
  Q.submatrix (Fin.castLE hr) id

theorem rowTruncate_def {q' m r : ℕ} (hr : r ≤ q') (Q : Matrix (Fin q') (Fin m) ℝ) :
    rowTruncate hr Q = Q.submatrix (Fin.castLE hr) id := by rfl

@[simp] theorem rowTruncate_apply {q' m r : ℕ} (hr : r ≤ q') (Q : Matrix (Fin q') (Fin m) ℝ)
    (i : Fin r) (j : Fin m) :
    rowTruncate hr Q i j = Q (Fin.castLE hr i) j := by rfl

/-- Smallest eigenvalue $\lambda_{\min}(B^\top B) = \sigma_m(B)^2$ of the Gram matrix of
$B \in \mathbb{R}^{r \times m}$. -/
noncomputable def minGramEigenvalue {r m : ℕ} (B : Matrix (Fin r) (Fin m) ℝ) : ℝ :=
  B.singularValue (m - 1) ^ 2

theorem minGramEigenvalue_def {r m : ℕ} (B : Matrix (Fin r) (Fin m) ℝ) :
    minGramEigenvalue B = B.singularValue (m - 1) ^ 2 := by rfl

/-- Restricted eigenvalue condition on the row-truncated overlap singular bases
$Q_\ell = E_\ell^\top Q$ and $R_k = F_k^\top R$: $c_\ell = \lambda_{\min}(Q_\ell^\top Q_\ell) \ge C$
and $c_k = \lambda_{\min}(R_k^\top R_k) \ge C$ with $C > 0$. -/
def HasRestrictedEigenvalue {q' p' m ℓ k : ℕ} (hℓ : ℓ ≤ q') (hk : k ≤ p')
    (Q : Matrix (Fin q') (Fin m) ℝ) (R : Matrix (Fin p') (Fin m) ℝ) (c_ℓ c_k C : ℝ) : Prop :=
  0 < C ∧ c_ℓ = minGramEigenvalue (rowTruncate hℓ Q) ∧
    c_k = minGramEigenvalue (rowTruncate hk R) ∧ C ≤ c_ℓ ∧ C ≤ c_k

@[simp] theorem hasRestrictedEigenvalue_iff {q' p' m ℓ k : ℕ} {hℓ : ℓ ≤ q'} {hk : k ≤ p'}
    {Q : Matrix (Fin q') (Fin m) ℝ} {R : Matrix (Fin p') (Fin m) ℝ} {c_ℓ c_k C : ℝ} :
    HasRestrictedEigenvalue hℓ hk Q R c_ℓ c_k C ↔
      0 < C ∧ c_ℓ = minGramEigenvalue (rowTruncate hℓ Q) ∧
      c_k = minGramEigenvalue (rowTruncate hk R) ∧ C ≤ c_ℓ ∧ C ≤ c_k := by exact Iff.rfl

/-- Simplifying rank condition $8 \le \mathrm{rank}(\Delta_*)$ for the Gilbert-Varshamov packing. -/
def HasRankAtLeastEight {n p q k ℓ : ℕ} (DX : Matrix.CompactSVD n p k)
    (DW : Matrix.CompactSVD n q ℓ) : Prop :=
  8 ≤ (oracleWeightedCorr DX DW).rank

@[simp] theorem hasRankAtLeastEight_iff {n p q k ℓ : ℕ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} :
    HasRankAtLeastEight DX DW ↔ 8 ≤ (oracleWeightedCorr DX DW).rank := by exact Iff.rfl

/-! ### 3. Motivating Examples of Canonical Correlation Regression (`3_algo.tex`) -/

/-- **Oracle 2SLS**: projecting clean covariates $X = U_* \Sigma_* V_*^\top$
onto clean instruments $W = \widetilde{U}_* \widetilde{\Sigma}_* \widetilde{V}_*^\top$ equals
canonical correlation regression on $(U_*, V_*, \widetilde{U}_*)$ with weights $A_L = I_\ell$
and $A_R = \Sigma_*$. -/
theorem oracle_twoSLS_regressor_eq {n p q k ℓ : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {W : Matrix (Fin n) (Fin q) ℝ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} (hDX : IsRankCompactSVD DX X)
    (hDW : IsRankCompactSVD DW W) :
    colProj W * X = ccrRegressor DW.U DX.U DX.V 1 (Matrix.diagonal DX.s) := by
  have hcol := hDW.colProj_eq
  have hX := hDX.eq_eval
  rw [hcol, ccrRegressor_def, weightedCorr_def, Matrix.one_mul]
  nth_rw 1 [hX]
  rw [Matrix.CompactSVD.eval_def]
  simp only [Matrix.mul_assoc]

/-- In the noiseless population limit $Y = X \beta_0$ ($\varepsilon^* = 0$), under minimal-norm
target identification and full subspace overlap, the oracle 2SLS estimator recovers $\beta^*$
identically: $(\mathrm{proj}_W X)^\dagger (X \beta_0) = \beta^*$. -/
theorem oracle_twoSLS_noiseless_recovery {n p q k ℓ : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {W : Matrix (Fin n) (Fin q) ℝ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} {β₀ βStar : EuclideanSpace ℝ (Fin p)} {B : ℝ}
    (hDX : IsRankCompactSVD DX X) (hDW : IsRankCompactSVD DW W)
    (hover : HasFullSubspaceOverlap DW.U DX.U) (hβ : IsBoundedMinNormTarget X β₀ βStar B) :
    minNormLeastSquares (colProj W * X) (X.toEuclideanLin β₀) = βStar := by
  have hrowX := hDX.rowProj_eq
  have horacle_rank := oracleWeightedCorr_rank_eq DW hDX hover
  rw [oracle_twoSLS_regressor_eq hDX hDW, minNormLeastSquares_def, ccrRegressor_def]
  have hVX := hDX.isOrthonormalCols_V
  have hX := hDX.eq_eval
  have hUW := hDW.isOrthonormalCols_U
  have hw : weightedCorr DW.U DX.U 1 (Matrix.diagonal DX.s) = oracleWeightedCorr DX DW := by
    rw [weightedCorr_def, oracleWeightedCorr_def, Matrix.one_mul]
  rw [hw, pinv_orthonormal_sandwich hUW hVX, hβ.eq_rowProj_beta0, hrowX]
  have hrow : rowProj (oracleWeightedCorr DX DW) = 1 :=
    rowProj_eq_one_of_rank_eq horacle_rank
  have hprod : (DX.V * (oracleWeightedCorr DX DW).pinv * DW.Uᵀ) * X = DX.V * DX.Vᵀ := by
    nth_rw 1 [hX]
    rw [Matrix.CompactSVD.eval_def]
    calc (DX.V * (oracleWeightedCorr DX DW).pinv * DW.Uᵀ) * (DX.U * Matrix.diagonal DX.s * DX.Vᵀ)
        = DX.V * ((oracleWeightedCorr DX DW).pinv * ((DW.Uᵀ * DX.U) * Matrix.diagonal DX.s)) *
            DX.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = DX.V * rowProj (oracleWeightedCorr DX DW) * DX.Vᵀ := by
          rw [← oracleWeightedCorr_def, rowProj_def]
      _ = DX.V * DX.Vᵀ := by rw [hrow, Matrix.mul_one]
  have hmul : ((DX.V * (oracleWeightedCorr DX DW).pinv * DW.Uᵀ) * X).toEuclideanLin β₀ =
      (DX.V * (oracleWeightedCorr DX DW).pinv * DW.Uᵀ).toEuclideanLin (X.toEuclideanLin β₀) := by
    ext i
    exact (congrFun (Matrix.mulVec_mulVec β₀.ofLp
      (DX.V * (oracleWeightedCorr DX DW).pinv * DW.Uᵀ) X) i).symm
  rw [← hmul, hprod]

/-- **PCA-2SLS**: conducting rank-$k$ and rank-$\ell$ PCA separately on $Z_X$
and $Z_W$ to form $\widehat{X} = U_k \Sigma_k V_k^\top$ and
$\widehat{W} = \widetilde{U}_\ell \widetilde{\Sigma}_\ell \widetilde{V}_\ell^\top$ (with positive
retained instrument singular values) and projecting $\widehat{X}$ onto $\widehat{W}$ yields
canonical correlation regression with $A_L = I_\ell$ and $A_R = \Sigma_k$. -/
theorem pca_twoSLS_regressor_eq {n p q k ℓ : ℕ} (DXhat : Matrix.CompactSVD n p k)
    (DWhat : Matrix.CompactSVD n q ℓ) (hW_svd : DWhat.IsCompactSVD DWhat.eval)
    (hW_ant : Antitone DWhat.s) (hW_pos : ∀ i : Fin ℓ, 0 < DWhat.s i) :
    colProj DWhat.eval * DXhat.eval =
      ccrRegressor DWhat.U DXhat.U DXhat.V 1 (Matrix.diagonal DXhat.s) := by
  have hDW : IsRankCompactSVD DWhat DWhat.eval :=
    isRankCompactSVD_iff.mpr ⟨hW_svd, hW_ant, hW_pos⟩
  rw [hDW.colProj_eq, Matrix.CompactSVD.eval_def, ccrRegressor_def, weightedCorr_def,
    Matrix.one_mul]
  simp only [Matrix.mul_assoc]

/-- **Whiten-2SLS**: whitening the truncated factors
$\underline{\widehat{X}} = U_k V_k^\top$ and
$\underline{\widehat{W}} = \widetilde{U}_\ell \widetilde{V}_\ell^\top$ before projecting yields
canonical correlation regression with $A_L = I_\ell$ and $A_R = I_k$. -/
theorem whiten_twoSLS_regressor_eq {n p q k ℓ : ℕ} (DXhat : Matrix.CompactSVD n p k)
    (DWhat : Matrix.CompactSVD n q ℓ) (hUW : DWhat.U.IsOrthonormalCols)
    (hVW : DWhat.V.IsOrthonormalCols) :
    colProj (whitenedFactor DWhat) * whitenedFactor DXhat =
      ccrRegressor DWhat.U DXhat.U DXhat.V 1 1 := by
  have hW_whiten : whitenedFactor DWhat = DWhat.U * (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) * DWhat.Vᵀ := by
    rw [whitenedFactor_def, Matrix.mul_one]
  have hcol : colProj (whitenedFactor DWhat) = DWhat.U * DWhat.Uᵀ := by
    rw [colProj_def, hW_whiten, pinv_orthonormal_sandwich hUW hVW,
      Matrix.pinv_one (R := ℝ) (n := Fin ℓ), Matrix.mul_one, Matrix.mul_one]
    have hVtV : DWhat.Vᵀ * DWhat.V = 1 := Matrix.isOrthonormalCols_iff.mp hVW
    calc DWhat.U * DWhat.Vᵀ * (DWhat.V * DWhat.Uᵀ)
        = DWhat.U * (DWhat.Vᵀ * DWhat.V) * DWhat.Uᵀ := by simp only [Matrix.mul_assoc]
      _ = DWhat.U * DWhat.Uᵀ := by rw [hVtV, Matrix.mul_one]
  rw [hcol, whitenedFactor_def, ccrRegressor_def, weightedCorr_def, Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- **CCA-2SLS**: joint canonical correlation first stage
$\widehat{W} (\widehat{W}^\top \widehat{W})^\dagger
(\underline{\widehat{W}}^\top \underline{\widehat{X}})$
(where $\underline{\widehat{W}}^\top \underline{\widehat{X}}$ already has rank at most $k$, so its
rank-$k$ truncation is itself) yields canonical correlation regression with
$A_L = \widetilde{\Sigma}_\ell^{-1}$ and $A_R = I_k$. -/
theorem cca_twoSLS_regressor_eq {n p q k ℓ : ℕ} (DXhat : Matrix.CompactSVD n p k)
    (DWhat : Matrix.CompactSVD n q ℓ) (hUW : DWhat.U.IsOrthonormalCols)
    (hVW : DWhat.V.IsOrthonormalCols) (hW_pos : ∀ i : Fin ℓ, 0 < DWhat.s i) :
    ((whitenedFactor DWhat)ᵀ * whitenedFactor DXhat).rank ≤ k ∧
    DWhat.eval * (DWhat.evalᵀ * DWhat.eval).pinv *
        ((whitenedFactor DWhat)ᵀ * whitenedFactor DXhat) =
      ccrRegressor DWhat.U DXhat.U DXhat.V (Matrix.diagonal (fun i ↦ (DWhat.s i)⁻¹)) 1 := by
  have hUtU : DWhat.Uᵀ * DWhat.U = 1 := Matrix.isOrthonormalCols_iff.mp hUW
  have hVtV : DWhat.Vᵀ * DWhat.V = 1 := Matrix.isOrthonormalCols_iff.mp hVW
  have hcross : (whitenedFactor DWhat)ᵀ * whitenedFactor DXhat =
      DWhat.V * (DWhat.Uᵀ * DXhat.U) * DXhat.Vᵀ := by
    rw [whitenedFactor_def, whitenedFactor_def, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · calc ((whitenedFactor DWhat)ᵀ * whitenedFactor DXhat).rank
        ≤ (whitenedFactor DXhat).rank := Matrix.rank_mul_le_right _ _
      _ = (DXhat.U * DXhat.Vᵀ).rank := by rw [whitenedFactor_def]
      _ ≤ DXhat.U.rank := Matrix.rank_mul_le_left _ _
      _ ≤ k := by simpa using Matrix.rank_le_width DXhat.U
  · have hgram : DWhat.evalᵀ * DWhat.eval =
        DWhat.V * Matrix.diagonal (fun i ↦ DWhat.s i ^ 2) * DWhat.Vᵀ := by
      rw [Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose]
      calc DWhat.V * (Matrix.diagonal DWhat.s * DWhat.Uᵀ) *
              (DWhat.U * Matrix.diagonal DWhat.s * DWhat.Vᵀ)
          = DWhat.V * (Matrix.diagonal DWhat.s * (DWhat.Uᵀ * DWhat.U) * Matrix.diagonal DWhat.s) *
              DWhat.Vᵀ := by simp only [Matrix.mul_assoc]
        _ = DWhat.V * (Matrix.diagonal DWhat.s * Matrix.diagonal DWhat.s) * DWhat.Vᵀ := by
            rw [hUtU, Matrix.mul_one]
        _ = DWhat.V * Matrix.diagonal (fun i ↦ DWhat.s i ^ 2) * DWhat.Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 3; funext i; exact (sq (DWhat.s i)).symm
    have hsq_pos : ∀ i : Fin ℓ, 0 < DWhat.s i ^ 2 := fun i ↦ sq_pos_of_pos (hW_pos i)
    have hgram_pinv : (DWhat.evalᵀ * DWhat.eval).pinv =
        DWhat.V * Matrix.diagonal (fun i ↦ (DWhat.s i ^ 2)⁻¹) * DWhat.Vᵀ := by
      rw [hgram, pinv_orthonormal_sandwich hVW hVW, pinv_diagonal_of_pos hsq_pos]
    have hdiag_cancel : Matrix.diagonal DWhat.s * Matrix.diagonal (fun i ↦ (DWhat.s i ^ 2)⁻¹) =
        Matrix.diagonal (fun i ↦ (DWhat.s i)⁻¹) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i; have hi := (hW_pos i).ne'; field_simp [hi]
    rw [hgram_pinv, hcross, Matrix.CompactSVD.eval_def, ccrRegressor_def, weightedCorr_def,
      Matrix.mul_one]
    calc (DWhat.U * Matrix.diagonal DWhat.s * DWhat.Vᵀ) *
            (DWhat.V * Matrix.diagonal (fun i ↦ (DWhat.s i ^ 2)⁻¹) * DWhat.Vᵀ) *
            (DWhat.V * (DWhat.Uᵀ * DXhat.U) * DXhat.Vᵀ)
        = DWhat.U * (Matrix.diagonal DWhat.s * (DWhat.Vᵀ * DWhat.V) *
            Matrix.diagonal (fun i ↦ (DWhat.s i ^ 2)⁻¹) * (DWhat.Vᵀ * DWhat.V)) *
            (DWhat.Uᵀ * DXhat.U) * DXhat.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = DWhat.U * (Matrix.diagonal (fun i ↦ (DWhat.s i)⁻¹) * (DWhat.Uᵀ * DXhat.U)) *
            DXhat.Vᵀ := by
          rw [hVtV, Matrix.mul_one, Matrix.mul_one, hdiag_cancel]
          simp only [Matrix.mul_assoc]

/-- **CCA-2SLS with explicit outer rank-$k$ truncation** (`\label{ex:cca}`, `3_algo.tex:77-89`):
for any rank-$k$ truncated compact SVD `Dcca` of the whitened cross-moment
$\underline{\widehat{W}}^\top \underline{\widehat{X}}$, the truncation is exact
(`Dcca.eval = (whitenedFactor DWhat)ᵀ * whitenedFactor DXhat`) and the first-stage projection
$\widehat{W} (\widehat{W}^\top \widehat{W})^\dagger \widehat{\underline{\widehat{W}}^\top
\underline{\widehat{X}}}$ equals `ccrRegressor` with $A_L = \widetilde{\Sigma}_\ell^{-1}$ and
$A_R = I_k$. -/
theorem cca_twoSLS_truncated_regressor_eq {n p q k ℓ : ℕ} (DXhat : Matrix.CompactSVD n p k)
    (DWhat : Matrix.CompactSVD n q ℓ) {Dcca : Matrix.CompactSVD q p k}
    (hUW : DWhat.U.IsOrthonormalCols) (hVW : DWhat.V.IsOrthonormalCols)
    (hW_pos : ∀ i : Fin ℓ, 0 < DWhat.s i)
    (hcca : IsTruncatedCompactSVD Dcca ((whitenedFactor DWhat)ᵀ * whitenedFactor DXhat)) :
    Dcca.eval = (whitenedFactor DWhat)ᵀ * whitenedFactor DXhat ∧
    DWhat.eval * (DWhat.evalᵀ * DWhat.eval).pinv * Dcca.eval =
      ccrRegressor DWhat.U DXhat.U DXhat.V (Matrix.diagonal (fun i ↦ (DWhat.s i)⁻¹)) 1 := by
  obtain ⟨hrank, heq⟩ := cca_twoSLS_regressor_eq DXhat DWhat hUW hVW hW_pos
  have heval := hcca.eval_eq_of_rank_le hrank
  exact ⟨heval, heval ▸ heq⟩

end Papers.arxiv_2512_22697
