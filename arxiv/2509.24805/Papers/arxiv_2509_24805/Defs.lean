module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andriy Enttsel, Alex Marchioni, Andrea
   Zanellini, Mauro Mangia, Gianluca Setti, Riccardo Rovatti, "RDD: Pareto Analysis of the
   Rate-Distortion-Distinguishability Trade-off", arXiv:2509.24805 (v1),
   https://arxiv.org/abs/2509.24805. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Core Definitions for Rate-Distortion-Distinguishability Trade-off Analysis

This module defines the canonical probabilistic and information-theoretic objects for the
rate-distortion-distinguishability (RDD) trade-off framework on `EuclideanSpace ℝ (Fin n)`,
including encoder integral operators, mean-squared distortion, bit-valued mutual information rate,
anomaly-agnostic and anomaly-aware distinguishability measures, Gaussian-additive channels, and the
normalized optimization functionals and feasibility domains.

## Main declarations

* `Papers.«arxiv-2509.24805».diagCov`, `Papers.«arxiv-2509.24805».whiteCov`: diagonal and white
  covariance matrices on `Fin n`.
* `Papers.«arxiv-2509.24805».encodedDensity`: pushforward output probability density induced by a
  conditional transition density (`\eqref{eq:encoder}`).
* `Papers.«arxiv-2509.24805».mseDistortion`, `Papers.«arxiv-2509.24805».rateBits`,
  `Papers.«arxiv-2509.24805».rateBitsENN`: mean-squared distortion and base-2 mutual information
  rate (`\eqref{eq:distortiondef}`, `\eqref{eq:rate-distortion}`).
* `Papers.«arxiv-2509.24805».distinguishabilityZDensity`,
  `Papers.«arxiv-2509.24805».distinguishabilityJDensity`,
  `Papers.«arxiv-2509.24805».distinguishabilityJMeasure`,
  `Papers.«arxiv-2509.24805».pDet`: anomaly-agnostic and anomaly-aware distinguishability
  measures and detection probability (`\eqref{eq:zeta}`, `\eqref{eq:kappa}`, `\eqref{eq:pdet}`).
* `Papers.«arxiv-2509.24805».gaussianAdditiveTriadCov`,
  `Papers.«arxiv-2509.24805».gaussianAdditiveLaw`: Gaussian-additive encoder joint covariance and
  joint Borel probability measure (`\eqref{eq:gaussian-additive-encoding}`).
* `Papers.«arxiv-2509.24805».distortionOfXi`, `Papers.«arxiv-2509.24805».distinguishabilityZ`,
  `Papers.«arxiv-2509.24805».distinguishabilityJ`, `Papers.«arxiv-2509.24805».rateOfXi`:
  closed-form distortion, distinguishability, and rate functionals in normalized encoder degrees
  of freedom (`\eqref{eq:GD}`, `\eqref{eq:Gz}`, `\eqref{eq:Gk}`, `\eqref{eq:q}`).
* `Papers.«arxiv-2509.24805».domainHZ`, `Papers.«arxiv-2509.24805».domainHJ`: attainable
  distortion-distinguishability regions (`\eqref{eq:Hz}`, `\eqref{eq:Hk}`).

## Source correspondence

* Section II (`\label{sec:RDD}`), equations `\eqref{eq:distortiondef}`,
  `\eqref{eq:rate-distortion}`, `\eqref{eq:encoder}`, `\eqref{eq:zeta}`, `\eqref{eq:kappa}`, and
  `P_{\rm det}` in `arxiv.tex` (`arXiv:2509.24805v1`).
* Section IV (`\label{sec:gaussian-framework}`), equations `\eqref{eq:gaussian-additive-encoding}`,
  `\eqref{eq:GD}`, `\eqref{eq:Gz}`, `\eqref{eq:Gk}`, `\eqref{eq:Hz}`, `\eqref{eq:Hk}`, and
  `\eqref{eq:q}` in `arxiv.tex` (`arXiv:2509.24805v1`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_24805

/-! ### 1. Covariance matrices and density-level encoder operator -/

/-- Diagonal covariance matrix on `Fin n` with diagonal entries `v`. -/
noncomputable def diagCov {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal v

/-- Definitional unfolding of `diagCov`. -/
theorem diagCov_def {n : ℕ} (v : Fin n → ℝ) : diagCov v = Matrix.diagonal v := by
  rfl

/-- Entrywise evaluation of `diagCov`. -/
@[simp, grind =]
theorem diagCov_apply {n : ℕ} (v : Fin n → ℝ) (i j : Fin n) :
    diagCov v i j = if i = j then v i else 0 :=
  Matrix.diagonal_apply v i j

/-- Trace of a diagonal covariance matrix on `Fin n`. -/
@[simp, grind =]
theorem diagCov_trace {n : ℕ} (v : Fin n → ℝ) : (diagCov v).trace = ∑ j : Fin n, v j :=
  Matrix.trace_diagonal v

/-- Determinant of a diagonal covariance matrix on `Fin n`. -/
@[simp, grind =]
theorem diagCov_det {n : ℕ} (v : Fin n → ℝ) : (diagCov v).det = ∏ j : Fin n, v j :=
  Matrix.det_diagonal

/-- A diagonal matrix with nonnegative entries is positive semidefinite. -/
theorem diagCov_posSemidef {n : ℕ} {v : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j) :
    (diagCov v).PosSemidef :=
  Matrix.PosSemidef.diagonal hv

/-- A diagonal matrix with strictly positive entries is positive definite. -/
theorem diagCov_posDef {n : ℕ} {v : Fin n → ℝ} (hv : ∀ j, 0 < v j) :
    (diagCov v).PosDef :=
  Matrix.PosDef.diagonal hv

/-- Isotropic white covariance matrix `α • I_n` on `Fin n`. -/
noncomputable def whiteCov (n : ℕ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional unfolding of `whiteCov`. -/
theorem whiteCov_def (n : ℕ) (α : ℝ) : whiteCov n α = α • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

/-- Entrywise evaluation of `whiteCov`. -/
@[simp, grind =]
theorem whiteCov_apply (n : ℕ) (α : ℝ) (i j : Fin n) :
    whiteCov n α i j = if i = j then α else 0 := by
  simp [whiteCov, Matrix.one_apply]

/-- Trace of `whiteCov n α` equals `α * n`. -/
@[simp, grind =]
theorem whiteCov_trace (n : ℕ) (α : ℝ) : (whiteCov n α).trace = α * (n : ℝ) := by
  simp [whiteCov, Matrix.trace_smul]

/-- Output probability density `f_{\hat{x}}(α) = ∫ f_{\hat{x}|x}(α, β) f_x(β) dβ` induced by a
conditional transition density `fCond` acting on an input density `fX` on `EuclideanSpace ℝ (Fin n)`
(`\eqref{eq:encoder}`). -/
noncomputable def encodedDensity {n : ℕ}
    (fCond : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (fX : EuclideanSpace ℝ (Fin n) → ℝ) (α : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ β : EuclideanSpace ℝ (Fin n), fCond α β * fX β

/-- Definitional unfolding of `encodedDensity`. -/
theorem encodedDensity_def {n : ℕ}
    (fCond : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (fX : EuclideanSpace ℝ (Fin n) → ℝ) (α : EuclideanSpace ℝ (Fin n)) :
    encodedDensity fCond fX α = ∫ β : EuclideanSpace ℝ (Fin n), fCond α β * fX β := by
  rfl

/-! ### 2. Distortion, bit-valued mutual information rate, and distinguishability -/

/-- Expected squared Euclidean distortion `D = E[‖x - \hat{x}‖^2]` for a joint law `ρ` of
`(x, \hat{x})` on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`
(`\eqref{eq:distortiondef}`). -/
noncomputable def mseDistortion {n : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), ‖p.1 - p.2‖ ^ 2 ∂ρ

/-- Definitional unfolding of `mseDistortion`. -/
theorem mseDistortion_def {n : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    mseDistortion ρ =
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), ‖p.1 - p.2‖ ^ 2 ∂ρ := by
  rfl

/-- Extended-nonnegative mutual information rate in bits `I(\hat{x}; x) / ln 2` for a joint law `ρ`
(`\eqref{eq:rate-distortion}`). -/
noncomputable def rateBitsENN {n : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  mutualInfo ρ / ENNReal.ofReal (Real.log 2)

/-- Definitional unfolding of `rateBitsENN`. -/
theorem rateBitsENN_def {n : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    rateBitsENN ρ = mutualInfo ρ / ENNReal.ofReal (Real.log 2) := by
  rfl

/-- Real-valued mutual information rate in bits `(I(\hat{x}; x)).toReal / ln 2` for a joint law `ρ`
(`\eqref{eq:rate-distortion}`). -/
noncomputable def rateBits {n : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ :=
  (mutualInfo ρ).toReal / Real.log 2

/-- Definitional unfolding of `rateBits`. -/
theorem rateBits_def {n : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    rateBits ρ = (mutualInfo ρ).toReal / Real.log 2 := by
  rfl

/-- Anomaly-agnostic distinguishability `Z` in bits between two output probability densities `fOk`
and `fKo` on `EuclideanSpace ℝ (Fin n)` (`\eqref{eq:zeta}`). -/
noncomputable def distinguishabilityZDensity {n : ℕ}
    (fOk fKo : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  |∫ α : EuclideanSpace ℝ (Fin n), (fOk α - fKo α) * (Real.log (fOk α) / Real.log 2)|

/-- Definitional unfolding of `distinguishabilityZDensity`. -/
theorem distinguishabilityZDensity_def {n : ℕ}
    (fOk fKo : EuclideanSpace ℝ (Fin n) → ℝ) :
    distinguishabilityZDensity fOk fKo =
      |∫ α : EuclideanSpace ℝ (Fin n), (fOk α - fKo α) * (Real.log (fOk α) / Real.log 2)| := by
  rfl

/-- Anomaly-aware distinguishability `J` (Jeffreys divergence in bits) between two output
probability densities `fOk` and `fKo` on `EuclideanSpace ℝ (Fin n)` (`\eqref{eq:kappa}`). -/
noncomputable def distinguishabilityJDensity {n : ℕ}
    (fOk fKo : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ α : EuclideanSpace ℝ (Fin n), (fOk α - fKo α) * (Real.log (fOk α / fKo α) / Real.log 2)

/-- Definitional unfolding of `distinguishabilityJDensity`. -/
theorem distinguishabilityJDensity_def {n : ℕ}
    (fOk fKo : EuclideanSpace ℝ (Fin n) → ℝ) :
    distinguishabilityJDensity fOk fKo =
      ∫ α : EuclideanSpace ℝ (Fin n),
        (fOk α - fKo α) * (Real.log (fOk α / fKo α) / Real.log 2) := by
  rfl

/-- Measure-theoretic anomaly-aware distinguishability `J` in bits, defined as the symmetrized
Kullback–Leibler (Jeffreys) divergence `(D_{KL}(μOk ‖ μKo) + D_{KL}(μKo ‖ μOk)).toReal / ln 2`
(`\eqref{eq:kappa}`). -/
noncomputable def distinguishabilityJMeasure {n : ℕ}
    (μOk μKo : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (klDiv μOk μKo + klDiv μKo μOk).toReal / Real.log 2

/-- Definitional unfolding of `distinguishabilityJMeasure`. -/
theorem distinguishabilityJMeasure_def {n : ℕ}
    (μOk μKo : Measure (EuclideanSpace ℝ (Fin n))) :
    distinguishabilityJMeasure μOk μKo = (klDiv μOk μKo + klDiv μKo μOk).toReal / Real.log 2 := by
  rfl

/-- Detection probability `P_{\rm det}` obtained from the ROC area under the curve `auc`
(`arxiv.tex:275-278`). -/
noncomputable def pDet (auc : ℝ) : ℝ :=
  if 1 / 2 ≤ auc then auc else 1 - auc

/-- Definitional unfolding of `pDet`. -/
theorem pDet_def (auc : ℝ) : pDet auc = if 1 / 2 ≤ auc then auc else 1 - auc := by
  rfl

/-- `pDet auc` equals `max auc (1 - auc)`. -/
theorem pDet_eq_max (auc : ℝ) : pDet auc = max auc (1 - auc) := by
  rw [pDet_def]
  split_ifs with h
  · exact (max_eq_left (by linarith)).symm
  · exact (max_eq_right (by linarith)).symm

/-- `pDet` is symmetric around `1 / 2`. -/
@[simp, grind =]
theorem pDet_one_sub (auc : ℝ) : pDet (1 - auc) = pDet auc := by
  rw [pDet_eq_max, pDet_eq_max, sub_sub_cancel, max_comm]

/-- `pDet auc` is always at least `1 / 2`. -/
theorem half_le_pDet (auc : ℝ) : 1 / 2 ≤ pDet auc := by
  rw [pDet_eq_max]
  rcases le_total (1 / 2) auc with h | h
  · exact le_max_of_le_left h
  · exact le_max_of_le_right (by linarith)

/-- For `auc ∈ [0, 1]`, `pDet auc ≤ 1`. -/
theorem pDet_le_one {auc : ℝ} (h0 : 0 ≤ auc) (h1 : auc ≤ 1) : pDet auc ≤ 1 := by
  rw [pDet_eq_max]
  exact max_le h1 (by linarith)

/-! ### 3. Gaussian-additive encoder covariance and joint law -/

/-- `3 × 3` covariance matrix of the triad `(\hat{x}^{\mathrm{ok}}_j, x^{\mathrm{ok}}_j, \Delta_j)`
for a Gaussian-additive encoder with signal variance `lamOk` and distortion variance `θ`
(`\eqref{eq:gaussian-additive-encoding}`). -/
noncomputable def gaussianAdditiveTriadCov (lamOk θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![lamOk - θ, lamOk - θ, 0], ![lamOk - θ, lamOk, -θ], ![0, -θ, θ]]

/-- Definitional unfolding of `gaussianAdditiveTriadCov`. -/
theorem gaussianAdditiveTriadCov_def (lamOk θ : ℝ) :
    gaussianAdditiveTriadCov lamOk θ =
      Matrix.of ![![lamOk - θ, lamOk - θ, 0], ![lamOk - θ, lamOk, -θ], ![0, -θ, θ]] := by
  rfl

/-- Entrywise evaluation of `gaussianAdditiveTriadCov`. -/
@[simp, grind =]
theorem gaussianAdditiveTriadCov_apply (lamOk θ : ℝ) (i j : Fin 3) :
    gaussianAdditiveTriadCov lamOk θ i j =
      ![![lamOk - θ, lamOk - θ, 0], ![lamOk - θ, lamOk, -θ], ![0, -θ, θ]] i j := by
  rfl

/-- Linear map on `EuclideanSpace ℝ (Fin n ⊕ Fin n)` sending `(x, z)` to `(x, y)` where
`y_j = (1 - θ_j / lamOk_j) * x_j + z_j`, realizing the Gaussian-additive channel
`\hat{x}_j = \xi_j x_j + z_j` with `z_j ~ N(0, θ_j \xi_j)` independent of `x`. -/
noncomputable def gaussianAdditiveChannelMat {n : ℕ} (lamOk θ : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 0 (Matrix.diagonal fun j ↦ 1 - θ j / lamOk j) 1

/-- Definitional unfolding of `gaussianAdditiveChannelMat`. -/
theorem gaussianAdditiveChannelMat_def {n : ℕ} (lamOk θ : Fin n → ℝ) :
    gaussianAdditiveChannelMat lamOk θ =
      Matrix.fromBlocks 1 0 (Matrix.diagonal fun j ↦ 1 - θ j / lamOk j) 1 := by
  rfl

/-- Joint covariance matrix on `Fin n ⊕ Fin n` of `(x^{\mathrm{ok}}, \hat{x}^{\mathrm{ok}})` under
the Gaussian-additive encoder with signal variances `lamOk` and distortion variances `θ`. -/
noncomputable def gaussianAdditiveJointCov {n : ℕ} (lamOk θ : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (diagCov lamOk)
    (diagCov fun j ↦ lamOk j - θ j)
    (diagCov fun j ↦ lamOk j - θ j)
    (diagCov fun j ↦ lamOk j - θ j)

/-- Definitional unfolding of `gaussianAdditiveJointCov`. -/
theorem gaussianAdditiveJointCov_def {n : ℕ} (lamOk θ : Fin n → ℝ) :
    gaussianAdditiveJointCov lamOk θ =
      Matrix.fromBlocks
        (diagCov lamOk)
        (diagCov fun j ↦ lamOk j - θ j)
        (diagCov fun j ↦ lamOk j - θ j)
        (diagCov fun j ↦ lamOk j - θ j) := by
  rfl

/-- Joint Borel probability measure on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` of
`(x^{\mathrm{ok}}, \hat{x}^{\mathrm{ok}})` under a Gaussian-additive encoding with signal variances
`lamOk` and distortion variances `θ` (`\eqref{eq:gaussian-additive-encoding}`). -/
noncomputable def gaussianAdditiveLaw {n : ℕ} (lamOk θ : Fin n → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (gaussianAdditiveJointCov lamOk θ)).map
    (fun v ↦ (WithLp.toLp 2 fun j ↦ v (Sum.inl j), WithLp.toLp 2 fun j ↦ v (Sum.inr j)))

/-- Definitional unfolding of `gaussianAdditiveLaw`. -/
theorem gaussianAdditiveLaw_def {n : ℕ} (lamOk θ : Fin n → ℝ) :
    gaussianAdditiveLaw lamOk θ =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
        (gaussianAdditiveJointCov lamOk θ)).map
        (fun v ↦ (WithLp.toLp 2 fun j ↦ v (Sum.inl j), WithLp.toLp 2 fun j ↦ v (Sum.inr j))) := by
  rfl

/-! ### 4. Closed-form functionals and feasibility sets in normalized parameters -/

/-- Distortion functional `D(ξ) = ∑_{j=0}^{n-1} lamOk_j (1 - ξ_j)` in normalized encoder degrees of
freedom `ξ_j = 1 - θ_j / lamOk_j` (`\eqref{eq:GD}`). -/
noncomputable def distortionOfXi {n : ℕ} (lamOk ξ : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, lamOk j * (1 - ξ j)

/-- Definitional unfolding of `distortionOfXi`. -/
theorem distortionOfXi_def {n : ℕ} (lamOk ξ : Fin n → ℝ) :
    distortionOfXi lamOk ξ = ∑ j : Fin n, lamOk j * (1 - ξ j) := by
  rfl

/-- Anomaly-agnostic distinguishability `Z(ξ) = (2 ln 2)⁻¹ |∑_{j=0}^{n-1} r_j ξ_j|` in normalized
encoder parameters (`\eqref{eq:Gz}`). -/
noncomputable def distinguishabilityZ {n : ℕ} (r ξ : Fin n → ℝ) : ℝ :=
  (2 * Real.log 2)⁻¹ * |∑ j : Fin n, r j * ξ j|

/-- Definitional unfolding of `distinguishabilityZ`. -/
theorem distinguishabilityZ_def {n : ℕ} (r ξ : Fin n → ℝ) :
    distinguishabilityZ r ξ = (2 * Real.log 2)⁻¹ * |∑ j : Fin n, r j * ξ j| := by
  rfl

/-- Anomaly-aware distinguishability `J(ξ) = (2 ln 2)⁻¹ ∑_{j=0}^{n-1} (r_j ξ_j)^2 / (1 - r_j ξ_j)`
in normalized encoder parameters (`\eqref{eq:Gk}`). -/
noncomputable def distinguishabilityJ {n : ℕ} (r ξ : Fin n → ℝ) : ℝ :=
  (2 * Real.log 2)⁻¹ * ∑ j : Fin n, (r j * ξ j) ^ 2 / (1 - r j * ξ j)

/-- Definitional unfolding of `distinguishabilityJ`. -/
theorem distinguishabilityJ_def {n : ℕ} (r ξ : Fin n → ℝ) :
    distinguishabilityJ r ξ =
      (2 * Real.log 2)⁻¹ * ∑ j : Fin n, (r j * ξ j) ^ 2 / (1 - r j * ξ j) := by
  rfl

/-- Rate objective `R(ξ) = -(2 ln 2)⁻¹ ∑_{j=0}^{n-1} ln(1 - ξ_j)` in normalized encoder parameters
(`\eqref{eq:q}`). -/
noncomputable def rateOfXi {n : ℕ} (ξ : Fin n → ℝ) : ℝ :=
  -(2 * Real.log 2)⁻¹ * ∑ j : Fin n, Real.log (1 - ξ j)

/-- Definitional unfolding of `rateOfXi`. -/
theorem rateOfXi_def {n : ℕ} (ξ : Fin n → ℝ) :
    rateOfXi ξ = -(2 * Real.log 2)⁻¹ * ∑ j : Fin n, Real.log (1 - ξ j) := by
  rfl

/-- Attainable distortion-distinguishability region `H_Z` for anomaly-agnostic Gaussian-additive
encoders (`\eqref{eq:Hz}`). -/
def domainHZ {n : ℕ} (lamOk r : Fin n → ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ ξ : Fin n → ℝ, (∀ j, ξ j ∈ Set.Icc (0 : ℝ) 1) ∧
    distortionOfXi lamOk ξ = p.1 ∧ distinguishabilityZ r ξ = p.2}

/-- Membership characterization of `domainHZ`. -/
@[simp, grind =]
theorem mem_domainHZ_iff {n : ℕ} (lamOk r : Fin n → ℝ) (p : ℝ × ℝ) :
    p ∈ domainHZ lamOk r ↔ ∃ ξ : Fin n → ℝ, (∀ j, ξ j ∈ Set.Icc (0 : ℝ) 1) ∧
      distortionOfXi lamOk ξ = p.1 ∧ distinguishabilityZ r ξ = p.2 :=
  Iff.rfl

/-- Attainable distortion-distinguishability region `H_J` for anomaly-aware Gaussian-additive
encoders (`\eqref{eq:Hk}`). -/
def domainHJ {n : ℕ} (lamOk r : Fin n → ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ ξ : Fin n → ℝ, (∀ j, ξ j ∈ Set.Icc (0 : ℝ) 1) ∧
    distortionOfXi lamOk ξ = p.1 ∧ distinguishabilityJ r ξ = p.2}

/-- Membership characterization of `domainHJ`. -/
@[simp, grind =]
theorem mem_domainHJ_iff {n : ℕ} (lamOk r : Fin n → ℝ) (p : ℝ × ℝ) :
    p ∈ domainHJ lamOk r ↔ ∃ ξ : Fin n → ℝ, (∀ j, ξ j ∈ Set.Icc (0 : ℝ) 1) ∧
      distortionOfXi lamOk ξ = p.1 ∧ distinguishabilityJ r ξ = p.2 :=
  Iff.rfl

end Papers.arxiv_2509_24805
