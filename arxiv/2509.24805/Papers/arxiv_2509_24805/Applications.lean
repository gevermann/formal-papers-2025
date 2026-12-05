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

public import Papers.arxiv_2509_24805.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Practical Compression and Detection Applications of the RDD Framework

This module formalizes the three practical compression and anomaly-detection schemes analyzed in
Section V of `arXiv:2509.24805v1`:

1. **Random Component Selection (Section V-B)**: component-subset covariance projection
   (`\eqref{eq:RCS-cov}`), zero-padded decoder reconstruction (`\eqref{eq:RCA-reconstructed}`),
   Gaussian-additive quantization at noise variance `\theta_\epsilon = \epsilon / m`
   (`\eqref{eq:RCS-quant}`), exact closed-form distortion (`\eqref{eq:distortion-RCC}`), mutual
   information rate invariance under the injective decoder (`\eqref{eq:rate-RCC}`), and the exact
   repaired rate-offset identity alongside a concrete counterexample to the unhalved offset in
   Footnote 1 (`arxiv.tex:724`).
2. **JPEG Compression and Detection (Section V-C)**: empirical DCT coefficient mean and variance
   estimators (`\eqref{eq:jpeg-moments}`) and empirical Shannon entropy rate estimate
   (`\eqref{eq:shannon-entropy}`).
3. **End-to-End Autoencoder Compression and Detection (Section V-D)**: uniform bottleneck
   quantization levels (`\eqref{eq:quatization_forward}`), differentiable softmax relaxation
   (`\eqref{eq:quatization_back}`), and the volume-regularized autoencoder training loss
   (`\eqref{eq:loss}`).

## Main declarations

* `Papers.«arxiv-2509.24805».ldScore`, `Papers.«arxiv-2509.24805».npdScore`,
  `Papers.«arxiv-2509.24805».npdScore_multivariateGaussian_eq`: likelihood-based detector (LD) and
  Neyman–Pearson detector (NPD) anomaly scores (`arxiv.tex:659`).
* `Papers.«arxiv-2509.24805».rcsNormalCov`, `Papers.«arxiv-2509.24805».rcsAnomalyCov`,
  `Papers.«arxiv-2509.24805».rcsAnomalyCov_diagCov`: projected normal and anomalous covariance
  matrices (`\eqref{eq:RCS-cov}`).
* `Papers.«arxiv-2509.24805».rcsReconstruct`, `Papers.«arxiv-2509.24805».rcsEmbed`,
  `Papers.«arxiv-2509.24805».rcsJointLaw`: zero-padded reconstruction
  (`\eqref{eq:RCA-reconstructed}`) and joint Gaussian-additive quantization law
  (`\eqref{eq:RCS-quant}`).
* `Papers.«arxiv-2509.24805».rcsDistortion_eq`, `Papers.«arxiv-2509.24805».rcsRateBits_eq`,
  `Papers.«arxiv-2509.24805».rcsKolmogorovRateExpr_eq`: closed-form distortion
  (`\eqref{eq:distortion-RCC}`), mutual information rate (`\eqref{eq:rate-RCC}`), and Kolmogorov
  differential-entropy rate identity (`arxiv.tex:722`).
* `Papers.«arxiv-2509.24805».rcsRateBits_sub_eq`,
  `Papers.«arxiv-2509.24805».footnote1_unhalved_counterexample`: repaired rate-offset identity and
  explicit counterexample to Footnote 1 (`arxiv.tex:724`).
* `Papers.«arxiv-2509.24805».empiricalMean`, `Papers.«arxiv-2509.24805».empiricalVar`,
  `Papers.«arxiv-2509.24805».empiricalShannonEntropy`: empirical DCT moments
  (`\eqref{eq:jpeg-moments}`) and Shannon entropy rate estimate (`\eqref{eq:shannon-entropy}`).
* `Papers.«arxiv-2509.24805».quantizationLevel`, `Papers.«arxiv-2509.24805».softQuantize`,
  `Papers.«arxiv-2509.24805».aeRegularizedLoss`: uniform quantization levels
  (`\eqref{eq:quatization_forward}`), softmax relaxation (`\eqref{eq:quatization_back}`), and
  regularized autoencoder loss (`\eqref{eq:loss}`).

## Source correspondence

* Section V-A (`arxiv.tex:650-666`): likelihood-based detector (LD) and Neyman–Pearson detector
  (NPD) anomaly scores (`arxiv.tex:659`) in `arxiv.tex`
  (`arXiv:2509.24805v1`).
* Section V-B (`arxiv.tex:682-728`), equations `\eqref{eq:RCS-cov}`, `\eqref{eq:RCS-quant}`,
  `\eqref{eq:RCA-reconstructed}`, `\eqref{eq:distortion-RCC}`, `\eqref{eq:rate-RCC}`, and
  Footnote 1 (`arxiv.tex:722-724`) in `arxiv.tex`
  (`arXiv:2509.24805v1`).
* Section V-C (`arxiv.tex:731-791`), equations `\eqref{eq:jpeg-moments}` and
  `\eqref{eq:shannon-entropy}` in `arxiv.tex` (`arXiv:2509.24805v1`).
* Section V-D (`arxiv.tex:793-840`), equations `\eqref{eq:quatization_forward}`,
  `\eqref{eq:quatization_back}`, and `\eqref{eq:loss}` in `arxiv.tex`
  (`arXiv:2509.24805v1`).

## Formalization notes

* Footnote 1 (`arxiv.tex:724`) states `I_{ε₂}(x̂; x) = I_{ε₁}(x̂; x) - m (log(1/ε₁) - log(1/ε₂))`,
  omitting the factor `1 / 2` from `\eqref{eq:rate-RCC}` (and writing `log` for `log₂`). The exact
  identity is proved in `rcsRateBits_sub_eq`, and the unhalved statement is refuted by an explicit
  counterexample in `footnote1_unhalved_counterexample`; see `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_24805

/-! ### 0. Likelihood-based and Neyman–Pearson detector anomaly scores (Section V-A) -/

/-- Likelihood-based detector (LD) anomaly score
`s(\hat{x}) = -\log f^{\mathrm{ok}}_{\hat{x}}(\hat{x})` for the anomaly-agnostic scenario
(`arxiv.tex:659`). -/
noncomputable def ldScore {n : ℕ} (fOk : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -Real.log (fOk x)

/-- Definitional unfolding of `ldScore`. -/
theorem ldScore_def {n : ℕ} (fOk : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ldScore fOk x = -Real.log (fOk x) := by
  rfl

/-- Neyman–Pearson detector (NPD) log-likelihood ratio anomaly score
`s(\hat{x}) = \log f^{\mathrm{ko}}_{\hat{x}}(\hat{x}) - \log f^{\mathrm{ok}}_{\hat{x}}(\hat{x})`
for the anomaly-aware scenario (`arxiv.tex:659`). -/
noncomputable def npdScore {n : ℕ} (fOk fKo : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (fKo x) - Real.log (fOk x)

/-- Definitional unfolding of `npdScore`. -/
theorem npdScore_def {n : ℕ} (fOk fKo : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    npdScore fOk fKo x = Real.log (fKo x) - Real.log (fOk x) := by
  rfl

/-- The Neyman–Pearson detector score decomposes as the difference of normal and anomalous
likelihood-based detector scores. -/
theorem npdScore_eq_ldScore_sub {n : ℕ} (fOk fKo : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    npdScore fOk fKo x = ldScore fOk x - ldScore fKo x := by
  rw [npdScore_def, ldScore_def, ldScore_def]
  ring

/-- Closed-form Neyman–Pearson detector (NPD) log-likelihood ratio score for zero-mean
positive-definite multivariate Gaussian densities `N(0, \Sigma^{\mathrm{ok}})` and
`N(0, \Sigma^{\mathrm{ko}})` (`arxiv.tex:659`). -/
theorem npdScore_multivariateGaussian_eq {n : ℕ} {sigmaOk sigmaKo : Matrix (Fin n) (Fin n) ℝ}
    (hSigmaOk : sigmaOk.PosDef) (hSigmaKo : sigmaKo.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    npdScore (multivariateGaussianPDFReal 0 sigmaOk)
        (multivariateGaussianPDFReal 0 sigmaKo) x =
      2⁻¹ * (Real.log (sigmaOk.det / sigmaKo.det) +
        ⟪x, sigmaOk⁻¹.toEuclideanLin x⟫ - ⟪x, sigmaKo⁻¹.toEuclideanLin x⟫) := by
  have hlog : ∀ {S : Matrix (Fin n) (Fin n) ℝ}, S.PosDef →
      Real.log (multivariateGaussianPDFReal 0 S x) =
        (-(n : ℝ) / 2) * Real.log (2 * Real.pi) + (-(1 : ℝ) / 2) * Real.log S.det +
          (-⟪x, S⁻¹.toEuclideanLin x⟫ / 2) := by
    intro S hS
    have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
    have hdet_pos : 0 < S.det := hS.det_pos
    have hc₁_ne : ((2 * Real.pi) ^ (-(n : ℝ) / 2)) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos h2pi_pos _)
    have hc₂_ne : (S.det ^ (-(1 : ℝ) / 2)) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos hdet_pos _)
    have hexp_ne : Real.exp (-⟪x, S⁻¹.toEuclideanLin x⟫ / 2) ≠ 0 :=
      Real.exp_ne_zero _
    rw [multivariateGaussianPDFReal_def]
    simp only [sub_zero, Fintype.card_fin]
    rw [Real.log_mul (mul_ne_zero hc₁_ne hc₂_ne) hexp_ne,
      Real.log_mul hc₁_ne hc₂_ne, Real.log_rpow h2pi_pos, Real.log_rpow hdet_pos,
      Real.log_exp]
  rw [npdScore_def, hlog hSigmaKo, hlog hSigmaOk,
    Real.log_div (ne_of_gt hSigmaOk.det_pos) (ne_of_gt hSigmaKo.det_pos)]
  ring

/-! ### 1. Random Component Selection: projected covariances and reconstruction (Section V-B) -/

/-- Projected normal covariance matrix
`\Sigma^{\mathrm{ok}}_{\hat{x}} = \mathrm{diag}((\lambda^{\mathrm{ok}}_j \mid j \in \mathbf{m}))`
on `Fin m` induced by an injective index selection `idx : Fin m ↪ Fin n` (`\eqref{eq:RCS-cov}`). -/
noncomputable def rcsNormalCov {n m : ℕ} (lamOk : Fin n → ℝ) (idx : Fin m ↪ Fin n) :
    Matrix (Fin m) (Fin m) ℝ :=
  diagCov fun i ↦ lamOk (idx i)

/-- Definitional unfolding of `rcsNormalCov`. -/
theorem rcsNormalCov_def {n m : ℕ} (lamOk : Fin n → ℝ) (idx : Fin m ↪ Fin n) :
    rcsNormalCov lamOk idx = diagCov fun i ↦ lamOk (idx i) := by
  rfl

/-- Entrywise evaluation of `rcsNormalCov`. -/
@[simp, grind =]
theorem rcsNormalCov_apply {n m : ℕ} (lamOk : Fin n → ℝ) (idx : Fin m ↪ Fin n) (i j : Fin m) :
    rcsNormalCov lamOk idx i j = if i = j then lamOk (idx i) else 0 :=
  diagCov_apply (fun k ↦ lamOk (idx k)) i j

/-- Projected normal covariance is positive semidefinite when `0 ≤ lamOk j` for all `j`. -/
theorem rcsNormalCov_posSemidef {n m : ℕ} {lamOk : Fin n → ℝ} (hlam : ∀ j, 0 ≤ lamOk j)
    (idx : Fin m ↪ Fin n) : (rcsNormalCov lamOk idx).PosSemidef :=
  diagCov_posSemidef fun i ↦ hlam (idx i)

/-- Projected normal covariance is positive definite when `0 < lamOk j` for all `j`. -/
theorem rcsNormalCov_posDef {n m : ℕ} {lamOk : Fin n → ℝ} (hlam : ∀ j, 0 < lamOk j)
    (idx : Fin m ↪ Fin n) : (rcsNormalCov lamOk idx).PosDef :=
  diagCov_posDef fun i ↦ hlam (idx i)

/-- Projected anomalous covariance submatrix
`\Sigma^{\mathrm{ko}}_{\hat{x}} = [\Sigma^{\mathrm{ko}}]_{\mathbf{m}}`
on `Fin m` (`\eqref{eq:RCS-cov}`). -/
noncomputable def rcsAnomalyCov {n m : ℕ} (sigmaKo : Matrix (Fin n) (Fin n) ℝ)
    (idx : Fin m ↪ Fin n) : Matrix (Fin m) (Fin m) ℝ :=
  sigmaKo.submatrix idx idx

/-- Definitional unfolding of `rcsAnomalyCov`. -/
theorem rcsAnomalyCov_def {n m : ℕ} (sigmaKo : Matrix (Fin n) (Fin n) ℝ) (idx : Fin m ↪ Fin n) :
    rcsAnomalyCov sigmaKo idx = sigmaKo.submatrix idx idx := by
  rfl

/-- Entrywise evaluation of `rcsAnomalyCov`. -/
@[simp, grind =]
theorem rcsAnomalyCov_apply {n m : ℕ} (sigmaKo : Matrix (Fin n) (Fin n) ℝ) (idx : Fin m ↪ Fin n)
    (i j : Fin m) : rcsAnomalyCov sigmaKo idx i j = sigmaKo (idx i) (idx j) := by
  rw [rcsAnomalyCov_def, Matrix.submatrix_apply]

/-- When `\Sigma^{\mathrm{ko}} = \mathrm{diag}(\lambda^{\mathrm{ko}})` is diagonal, the projected
submatrix reduces to `\mathrm{diag}((\lambda^{\mathrm{ko}}_j \mid j \in \mathbf{m}))`
(`\eqref{eq:RCS-cov}`, `arxiv.tex:693`). -/
theorem rcsAnomalyCov_diagCov {n m : ℕ} (lamKo : Fin n → ℝ) (idx : Fin m ↪ Fin n) :
    rcsAnomalyCov (diagCov lamKo) idx = rcsNormalCov lamKo idx := by
  ext i j
  simp [rcsAnomalyCov_apply, rcsNormalCov_apply, diagCov_apply, idx.injective.eq_iff]

/-- Principal submatrix of a positive semidefinite anomalous covariance matrix is positive
semidefinite. -/
theorem rcsAnomalyCov_posSemidef {n m : ℕ} {sigmaKo : Matrix (Fin n) (Fin n) ℝ}
    (hcov : sigmaKo.PosSemidef) (idx : Fin m ↪ Fin n) : (rcsAnomalyCov sigmaKo idx).PosSemidef :=
  hcov.submatrix idx

/-- Principal submatrix of a positive definite anomalous covariance matrix is positive definite. -/
theorem rcsAnomalyCov_posDef {n m : ℕ} {sigmaKo : Matrix (Fin n) (Fin n) ℝ}
    (hcov : sigmaKo.PosDef) (idx : Fin m ↪ Fin n) : (rcsAnomalyCov sigmaKo idx).PosDef :=
  hcov.submatrix idx.injective

/-- Coordinate projection `x ↦ (x_{idx(0)}, …, x_{idx(m-1)})` onto the selected components. -/
noncomputable def rcsProject {n m : ℕ} (idx : Fin m ↪ Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ x (idx i)

/-- Definitional unfolding of `rcsProject`. -/
theorem rcsProject_def {n m : ℕ} (idx : Fin m ↪ Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    rcsProject idx x = WithLp.toLp 2 fun i ↦ x (idx i) := by
  rfl

/-- Coordinatewise evaluation of `rcsProject`. -/
@[simp, grind =]
theorem rcsProject_apply {n m : ℕ} (idx : Fin m ↪ Fin n) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin m) : rcsProject idx x i = x (idx i) := by
  simp [rcsProject]

/-- Zero-padded decoder reconstruction on a subset `S : Finset (Fin n)`, setting coordinates in `S`
to `y j` and coordinates outside `S` to `0` (`\eqref{eq:RCA-reconstructed}`). -/
noncomputable def rcsReconstruct {n : ℕ} (S : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ if j ∈ S then y j else 0

/-- Definitional unfolding of `rcsReconstruct`. -/
theorem rcsReconstruct_def {n : ℕ} (S : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    rcsReconstruct S y = WithLp.toLp 2 fun j ↦ if j ∈ S then y j else 0 := by
  rfl

/-- Coordinatewise evaluation of `rcsReconstruct`. -/
@[simp, grind =]
theorem rcsReconstruct_apply {n : ℕ} (S : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : rcsReconstruct S y j = if j ∈ S then y j else 0 := by
  simp [rcsReconstruct]

/-- Injective decoder embedding `ℝ^m → ℝ^n` placing `y_i` at coordinate `idx i` and `0` on
`Finset.univ \ Finset.univ.image idx` (`\eqref{eq:RCA-reconstructed}`). -/
noncomputable def rcsEmbed {n m : ℕ} (idx : Fin m ↪ Fin n) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ ∑ i : Fin m, if idx i = j then y i else 0

/-- Definitional unfolding of `rcsEmbed`. -/
theorem rcsEmbed_def {n m : ℕ} (idx : Fin m ↪ Fin n) (y : EuclideanSpace ℝ (Fin m)) :
    rcsEmbed idx y = WithLp.toLp 2 fun j ↦ ∑ i : Fin m, if idx i = j then y i else 0 := by
  rfl

/-- At a selected index `idx i`, `rcsEmbed idx y` evaluates to `y i`. -/
@[simp, grind =]
theorem rcsEmbed_apply_idx {n m : ℕ} (idx : Fin m ↪ Fin n) (y : EuclideanSpace ℝ (Fin m))
    (i : Fin m) : rcsEmbed idx y (idx i) = y i := by
  simp [rcsEmbed, idx.injective.eq_iff]

/-- Outside the selected index range, `rcsEmbed idx y` evaluates to `0`. -/
theorem rcsEmbed_apply_of_notMem_range {n m : ℕ} (idx : Fin m ↪ Fin n)
    (y : EuclideanSpace ℝ (Fin m)) {j : Fin n} (hj : j ∉ Set.range idx) :
    rcsEmbed idx y j = 0 := by
  have hne : ∀ i : Fin m, idx i ≠ j := fun i hi ↦ hj ⟨i, hi⟩
  simp [rcsEmbed, hne]

/-- `rcsProject idx` is a left inverse to `rcsEmbed idx`. -/
@[simp, grind =]
theorem rcsProject_rcsEmbed {n m : ℕ} (idx : Fin m ↪ Fin n) (y : EuclideanSpace ℝ (Fin m)) :
    rcsProject idx (rcsEmbed idx y) = y := by
  ext i
  simp

/-- The zero-padded decoder embedding `rcsEmbed idx` is injective. -/
theorem rcsEmbed_injective {n m : ℕ} (idx : Fin m ↪ Fin n) : Function.Injective (rcsEmbed idx) :=
  fun _ _ h ↦ by simpa using congrArg (rcsProject idx) h

/-- Applying `rcsReconstruct (Finset.univ.image idx)` leaves `rcsEmbed idx y` invariant. -/
theorem rcsReconstruct_rcsEmbed {n m : ℕ} (idx : Fin m ↪ Fin n) (y : EuclideanSpace ℝ (Fin m)) :
    rcsReconstruct (Finset.univ.image idx) (rcsEmbed idx y) = rcsEmbed idx y := by
  ext j
  simp only [rcsReconstruct_apply, Finset.mem_image, Finset.mem_univ, true_and]
  split_ifs with hj
  · rfl
  · exact (rcsEmbed_apply_of_notMem_range idx y hj).symm

/-- `rcsEmbed idx` is continuous. -/
theorem continuous_rcsEmbed {n m : ℕ} (idx : Fin m ↪ Fin n) : Continuous (rcsEmbed idx) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  have hsum : ∀ s : Finset (Fin m),
      Continuous fun y : EuclideanSpace ℝ (Fin m) ↦ ∑ i ∈ s, if idx i = j then y i else 0 := by
    intro s
    refine Finset.induction_on s continuous_const fun a s ha ih ↦ ?_
    simp only [Finset.sum_insert ha]
    exact (Continuous.if_const (idx a = j)
      ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)) continuous_const).add ih
  exact hsum Finset.univ

/-- `rcsProject idx` is continuous. -/
theorem continuous_rcsProject {n m : ℕ} (idx : Fin m ↪ Fin n) : Continuous (rcsProject idx) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  exact (continuous_apply (idx i)).comp (PiLp.continuous_ofLp 2 _)

/-! ### 2. Joint quantization law, distortion, and mutual information rate (Section V-B) -/

/-- Binary selection matrix `P_{i, j} = 1` iff `idx i = j`. -/
noncomputable def rcsSelMat {n m : ℕ} (idx : Fin m ↪ Fin n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if idx i = j then 1 else 0

/-- Definitional unfolding of `rcsSelMat`. -/
theorem rcsSelMat_def {n m : ℕ} (idx : Fin m ↪ Fin n) :
    rcsSelMat idx = Matrix.of fun i j ↦ if idx i = j then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `rcsSelMat`. -/
@[simp, grind =]
theorem rcsSelMat_apply {n m : ℕ} (idx : Fin m ↪ Fin n) (i : Fin m) (j : Fin n) :
    rcsSelMat idx i j = if idx i = j then 1 else 0 := by
  simp [rcsSelMat]

/-- Joint covariance matrix on `Fin n ⊕ Fin m` of `(x^{\mathrm{ok}}, y^{\mathrm{ok}})` under
Gaussian-additive quantization of the `m` selected components with per-component distortion
variance `\theta_\epsilon = \epsilon / m` (`\eqref{eq:RCS-quant}`). -/
noncomputable def rcsLatentJointCov {n m : ℕ} (lamOk : Fin n → ℝ) (idx : Fin m ↪ Fin n) (ε : ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  let dy := diagCov fun i : Fin m ↦ lamOk (idx i) - ε / (m : ℝ)
  Matrix.fromBlocks (diagCov lamOk) ((rcsSelMat idx).transpose * dy) (dy * rcsSelMat idx) dy

/-- Definitional unfolding of `rcsLatentJointCov`. -/
theorem rcsLatentJointCov_def {n m : ℕ} (lamOk : Fin n → ℝ) (idx : Fin m ↪ Fin n) (ε : ℝ) :
    rcsLatentJointCov lamOk idx ε =
      let dy := diagCov fun i : Fin m ↦ lamOk (idx i) - ε / (m : ℝ)
      Matrix.fromBlocks (diagCov lamOk) ((rcsSelMat idx).transpose * dy)
        (dy * rcsSelMat idx) dy := by
  rfl

/-- Joint Borel probability measure of `(x^{\mathrm{ok}}, y^{\mathrm{ok}})` on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)` (`\eqref{eq:RCS-quant}`). -/
noncomputable def rcsLatentJointLaw {n m : ℕ} (lamOk : Fin n → ℝ) (idx : Fin m ↪ Fin n) (ε : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin m))
    (rcsLatentJointCov lamOk idx ε)).map
    (fun v ↦ (WithLp.toLp 2 fun j ↦ v (Sum.inl j), WithLp.toLp 2 fun i ↦ v (Sum.inr i)))

/-- Definitional unfolding of `rcsLatentJointLaw`. -/
theorem rcsLatentJointLaw_def {n m : ℕ} (lamOk : Fin n → ℝ) (idx : Fin m ↪ Fin n) (ε : ℝ) :
    rcsLatentJointLaw lamOk idx ε =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin m))
        (rcsLatentJointCov lamOk idx ε)).map
        (fun v ↦ (WithLp.toLp 2 fun j ↦ v (Sum.inl j), WithLp.toLp 2 fun i ↦ v (Sum.inr i))) := by
  rfl

/-- Joint Borel probability measure of `(x^{\mathrm{ok}}, \hat{x}^{\mathrm{ok}})` on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` obtained by applying the zero-padded
decoder `rcsEmbed idx` to `y^{\mathrm{ok}}`
(`\eqref{eq:RCS-quant}`, `\eqref{eq:RCA-reconstructed}`). -/
noncomputable def rcsJointLaw {n m : ℕ} (lamOk : Fin n → ℝ) (idx : Fin m ↪ Fin n) (ε : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (rcsLatentJointLaw lamOk idx ε).map (Prod.map id (rcsEmbed idx))

/-- Definitional unfolding of `rcsJointLaw`. -/
theorem rcsJointLaw_def {n m : ℕ} (lamOk : Fin n → ℝ) (idx : Fin m ↪ Fin n) (ε : ℝ) :
    rcsJointLaw lamOk idx ε = (rcsLatentJointLaw lamOk idx ε).map (Prod.map id (rcsEmbed idx)) := by
  rfl

/-- Conditional residual variance vector on `Fin n`: `\epsilon / m` on selected coordinates
`Set.range idx` and `\lambda^{\mathrm{ok}}_j` outside `Set.range idx`. -/
private noncomputable def rcsCondVar {n m : ℕ} (lamOk : Fin n → ℝ) (idx : Fin m ↪ Fin n) (ε : ℝ)
    (j : Fin n) : ℝ :=
  if j ∈ Set.range idx then ε / (m : ℝ) else lamOk j

private lemma rcsSelMat_transpose_mul_diag_mul_rcsSelMat {n m : ℕ} (idx : Fin m ↪ Fin n)
    (d : Fin m → ℝ) :
    (rcsSelMat idx).transpose * diagCov d * rcsSelMat idx =
      diagCov fun j : Fin n ↦ ∑ i : Fin m, if idx i = j then d i else 0 := by
  ext j j'
  simp only [rcsSelMat_apply, diagCov_apply, Matrix.mul_apply, Matrix.transpose_apply]
  by_cases hjj' : j = j'
  · subst hjj'
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : idx i = j
    · simp [hi]
    · simp [hi]
  · simp only [hjj', ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : idx i = j
    · simp [hi, hjj']
    · simp [hi]

private lemma diagCov_sub_rcsSelMat_quad {n m : ℕ} (lamOk : Fin n → ℝ) (idx : Fin m ↪ Fin n)
    (ε : ℝ) :
    let dy := diagCov fun i : Fin m ↦ lamOk (idx i) - ε / (m : ℝ)
    diagCov lamOk - (rcsSelMat idx).transpose * dy * rcsSelMat idx =
      diagCov (rcsCondVar lamOk idx ε) := by
  intro dy
  rw [rcsSelMat_transpose_mul_diag_mul_rcsSelMat]
  ext j j'
  simp only [Matrix.sub_apply, diagCov_apply, rcsCondVar]
  by_cases hjj' : j = j'
  · subst hjj'
    simp only [↓reduceIte, Set.mem_range]
    by_cases hj : ∃ i : Fin m, idx i = j
    · rcases hj with ⟨i₀, rfl⟩
      simp [idx.injective.eq_iff]
    · have hne : ∀ i : Fin m, idx i ≠ j := fun i hi ↦ hj ⟨i, hi⟩
      simp [hne]
  · simp [hjj']

private noncomputable def rcsTriUnit {n m : ℕ} (idx : Fin m ↪ Fin n) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 1 (-(rcsSelMat idx).transpose) 0 1

private lemma rcsTriUnit_det {n m : ℕ} (idx : Fin m ↪ Fin n) : (rcsTriUnit idx).det = 1 := by
  simp [rcsTriUnit]

private noncomputable def rcsErrMat {n m : ℕ} (idx : Fin m ↪ Fin n) :
    Matrix (Fin n) (Fin n ⊕ Fin m) ℝ :=
  Matrix.of fun (j : Fin n) (a : Fin n ⊕ Fin m) ↦
    match a with
    | Sum.inl j' => if j = j' then 1 else 0
    | Sum.inr i => if idx i = j then -1 else 0

private lemma rcsErrMat_toEuclideanLin {n m : ℕ} (idx : Fin m ↪ Fin n)
    (v : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    (rcsErrMat idx).toEuclideanLin v =
      (WithLp.toLp 2 fun j ↦ v (Sum.inl j)) -
        rcsEmbed idx (WithLp.toLp 2 fun i ↦ v (Sum.inr i)) := by
  ext j
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, rcsErrMat, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, PiLp.sub_apply, WithLp.ofLp_toLp, rcsEmbed]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

private lemma ite_ite_swap (P Q : Prop) [Decidable P] [Decidable Q] (a : ℝ) :
    (if P then if Q then a else 0 else 0) = (if Q then if P then a else 0 else 0) := by
  split_ifs <;> rfl

private lemma rcsErrMat_mul_cov_mul_transpose {n m : ℕ} (lamOk : Fin n → ℝ) (idx : Fin m ↪ Fin n)
    (ε : ℝ) :
    rcsErrMat idx * rcsLatentJointCov lamOk idx ε * (rcsErrMat idx).transpose =
      diagCov (rcsCondVar lamOk idx ε) := by
  have hsub := diagCov_sub_rcsSelMat_quad lamOk idx ε
  ext j j'
  have h11 := congrFun (congrFun hsub j) j'
  simp only [Matrix.sub_apply, diagCov_apply] at h11
  have hquad :
      ((rcsSelMat idx).transpose *
          (diagCov fun i : Fin m ↦ lamOk (idx i) - ε / (m : ℝ)) * rcsSelMat idx) j j' =
        ∑ i : Fin m, if idx i = j then
          (if idx i = j' then lamOk (idx i) - ε / (m : ℝ) else 0) else 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, rcsSelMat_apply, diagCov_apply,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl
  have hlhs :
      (rcsErrMat idx * rcsLatentJointCov lamOk idx ε * (rcsErrMat idx).transpose) j j' =
        (if j = j' then lamOk j else 0) -
          ∑ i : Fin m, if idx i = j then
            (if idx i = j' then lamOk (idx i) - ε / (m : ℝ) else 0) else 0 := by
    simp only [rcsErrMat, rcsLatentJointCov, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, Matrix.of_apply, diagCov_apply,
      rcsSelMat_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      neg_mul, mul_neg, ← Finset.sum_neg_distrib, ite_ite_swap (idx _ = j) (_ = _),
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      sub_eq_add_neg, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs₁ : (∑ x : Fin m, -if idx x = j' then
        (if i = x then lamOk (idx i) + -(ε / (m : ℝ)) else 0) else 0) =
        if idx i = j' then -(lamOk (idx i) + -(ε / (m : ℝ))) else 0 := by
      rw [Finset.sum_eq_single i]
      · simp; split_ifs <;> ring
      · intro x _ hx
        simp [Ne.symm hx]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    have hs₂ : (∑ x : Fin m, if idx x = j then
        -(if x = i then lamOk (idx x) + -(ε / (m : ℝ)) else 0) else 0) =
        if idx i = j then -(lamOk (idx i) + -(ε / (m : ℝ))) else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx
        simp [hx]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [hs₁, hs₂]
    split_ifs <;> ring
  rw [hlhs, ← hquad, h11, diagCov_apply]

private lemma rcsTriUnit_mul_cov_mul_transpose {n m : ℕ} (lamOk : Fin n → ℝ) (idx : Fin m ↪ Fin n)
    (ε : ℝ) :
    let dy := diagCov fun i : Fin m ↦ lamOk (idx i) - ε / (m : ℝ)
    rcsTriUnit idx * rcsLatentJointCov lamOk idx ε * (rcsTriUnit idx).transpose =
      Matrix.fromBlocks (diagCov (rcsCondVar lamOk idx ε)) 0 0 dy := by
  intro dy
  have herr := rcsErrMat_mul_cov_mul_transpose lamOk idx ε
  ext a b
  cases a with
  | inl j =>
    cases b with
    | inl j' =>
      have h11 := congrFun (congrFun herr j) j'
      have hrow : ∀ (k : Fin n) (c : Fin n ⊕ Fin m),
          rcsTriUnit idx (Sum.inl k) c = rcsErrMat idx k c := by
        intro k c
        cases c with
        | inl j'' =>
          simp [rcsTriUnit, rcsErrMat, Matrix.one_apply]
        | inr i =>
          simp only [rcsTriUnit, rcsErrMat, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
            Matrix.transpose_apply, rcsSelMat_apply, Matrix.of_apply]
          split_ifs <;> ring
      have heq : (rcsTriUnit idx * rcsLatentJointCov lamOk idx ε * (rcsTriUnit idx).transpose)
          (Sum.inl j) (Sum.inl j') =
          (rcsErrMat idx * rcsLatentJointCov lamOk idx ε * (rcsErrMat idx).transpose) j j' := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hrow]
      rw [heq, h11]
      simp
    | inr i' =>
      simp only [rcsTriUnit, rcsLatentJointCov, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.neg_apply, Matrix.transpose_apply,
        rcsSelMat_apply, diagCov_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero, neg_mul, Matrix.zero_apply]
      simp only [ite_ite_swap (idx _ = j) (_ = i'), Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.sum_const_zero, Finset.sum_neg_distrib, zero_add, add_neg_cancel]
  | inr i =>
    cases b with
    | inl j' =>
      simp [rcsTriUnit, rcsLatentJointCov, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply]
    | inr i' =>
      simp [rcsTriUnit, rcsLatentJointCov, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply, dy]

private lemma rcsLatentJointCov_posSemidef {n m : ℕ} {lamOk : Fin n → ℝ} (hlam : ∀ j, 0 ≤ lamOk j)
    (idx : Fin m ↪ Fin n) {ε : ℝ} (hε : 0 ≤ ε) (hθ : ∀ i, ε / (m : ℝ) ≤ lamOk (idx i)) :
    (rcsLatentJointCov lamOk idx ε).PosSemidef := by
  set dy := diagCov fun i : Fin m ↦ lamOk (idx i) - ε / (m : ℝ)
  set B : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
    Matrix.fromBlocks (diagCov (rcsCondVar lamOk idx ε)) 0 0 dy
  have hB : B.PosSemidef := by
    have hdiag : B = Matrix.diagonal (Sum.elim (rcsCondVar lamOk idx ε)
        (fun i : Fin m ↦ lamOk (idx i) - ε / (m : ℝ))) := by
      ext a b
      cases a <;> cases b <;> simp [B, dy, diagCov_apply, Matrix.diagonal_apply]
    rw [hdiag]
    refine Matrix.PosSemidef.diagonal fun a ↦ ?_
    cases a with
    | inl j =>
      simp only [Sum.elim_inl, rcsCondVar]
      split_ifs
      · exact div_nonneg hε (Nat.cast_nonneg m)
      · exact hlam j
    | inr i =>
      simp only [Sum.elim_inr]
      exact sub_nonneg.mpr (hθ i)
  have hcong := rcsTriUnit_mul_cov_mul_transpose lamOk idx ε
  have hUdet : IsUnit (rcsTriUnit idx).det := by
    rw [rcsTriUnit_det]
    exact isUnit_one
  have hUinv : IsUnit (rcsTriUnit idx) := (Matrix.isUnit_iff_isUnit_det _).mpr hUdet
  rcases hUinv with ⟨u, hu⟩
  have hinv : (↑u⁻¹ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) *
      (↑u : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) = 1 := Units.inv_mul u
  have hinvT : (↑u : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ).transpose *
      (↑u⁻¹ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ).transpose = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  have heq : rcsLatentJointCov lamOk idx ε =
      (↑u⁻¹ : Matrix _ _ ℝ) * B * (↑u⁻¹ : Matrix _ _ ℝ).conjTranspose := by
    have h1 : (↑u : Matrix _ _ ℝ) * rcsLatentJointCov lamOk idx ε *
        (↑u : Matrix _ _ ℝ).transpose = B := by
      simpa [hu] using hcong
    calc rcsLatentJointCov lamOk idx ε
        = 1 * rcsLatentJointCov lamOk idx ε * 1 := by simp
      _ = ((↑u⁻¹ : Matrix _ _ ℝ) * (↑u : Matrix _ _ ℝ)) * rcsLatentJointCov lamOk idx ε *
            ((↑u : Matrix _ _ ℝ).transpose * (↑u⁻¹ : Matrix _ _ ℝ).transpose) := by
          rw [hinv, hinvT]
      _ = (↑u⁻¹ : Matrix _ _ ℝ) * ((↑u : Matrix _ _ ℝ) * rcsLatentJointCov lamOk idx ε *
            (↑u : Matrix _ _ ℝ).transpose) * (↑u⁻¹ : Matrix _ _ ℝ).conjTranspose := by
          simp only [mul_assoc, Matrix.conjTranspose_eq_transpose_of_trivial]
      _ = (↑u⁻¹ : Matrix _ _ ℝ) * B * (↑u⁻¹ : Matrix _ _ ℝ).conjTranspose := by
          rw [h1]
  rw [heq]
  exact hB.mul_mul_conjTranspose_same _

private lemma rcsLatentJointCov_posDef {n m : ℕ} {lamOk : Fin n → ℝ} (hlam : ∀ j, 0 < lamOk j)
    (idx : Fin m ↪ Fin n) {ε : ℝ} (hε : 0 < ε) (hm : 0 < m)
    (hθ : ∀ i, ε / (m : ℝ) < lamOk (idx i)) :
    (rcsLatentJointCov lamOk idx ε).PosDef := by
  set dy := diagCov fun i : Fin m ↦ lamOk (idx i) - ε / (m : ℝ)
  set B : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
    Matrix.fromBlocks (diagCov (rcsCondVar lamOk idx ε)) 0 0 dy
  have hB : B.PosDef := by
    have hdiag : B = Matrix.diagonal (Sum.elim (rcsCondVar lamOk idx ε)
        (fun i : Fin m ↦ lamOk (idx i) - ε / (m : ℝ))) := by
      ext a b
      cases a <;> cases b <;> simp [B, dy, diagCov_apply, Matrix.diagonal_apply]
    rw [hdiag]
    refine Matrix.PosDef.diagonal fun a ↦ ?_
    cases a with
    | inl j =>
      simp only [Sum.elim_inl, rcsCondVar]
      split_ifs
      · exact div_pos hε (Nat.cast_pos.mpr hm)
      · exact hlam j
    | inr i =>
      simp only [Sum.elim_inr, sub_pos]
      exact hθ i
  have hcong := rcsTriUnit_mul_cov_mul_transpose lamOk idx ε
  have hUdet : IsUnit (rcsTriUnit idx).det := by
    rw [rcsTriUnit_det]
    exact isUnit_one
  have hUinv : IsUnit (rcsTriUnit idx) := (Matrix.isUnit_iff_isUnit_det _).mpr hUdet
  rcases hUinv with ⟨u, hu⟩
  have hinv : (↑u⁻¹ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) *
      (↑u : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) = 1 := Units.inv_mul u
  have hinvT : (↑u : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ).transpose *
      (↑u⁻¹ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ).transpose = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  have heq : rcsLatentJointCov lamOk idx ε =
      (↑u⁻¹ : Matrix _ _ ℝ) * B * (↑u⁻¹ : Matrix _ _ ℝ).conjTranspose := by
    have h1 : (↑u : Matrix _ _ ℝ) * rcsLatentJointCov lamOk idx ε *
        (↑u : Matrix _ _ ℝ).transpose = B := by
      simpa [hu] using hcong
    calc rcsLatentJointCov lamOk idx ε
        = 1 * rcsLatentJointCov lamOk idx ε * 1 := by simp
      _ = ((↑u⁻¹ : Matrix _ _ ℝ) * (↑u : Matrix _ _ ℝ)) * rcsLatentJointCov lamOk idx ε *
            ((↑u : Matrix _ _ ℝ).transpose * (↑u⁻¹ : Matrix _ _ ℝ).transpose) := by
          rw [hinv, hinvT]
      _ = (↑u⁻¹ : Matrix _ _ ℝ) * ((↑u : Matrix _ _ ℝ) * rcsLatentJointCov lamOk idx ε *
            (↑u : Matrix _ _ ℝ).transpose) * (↑u⁻¹ : Matrix _ _ ℝ).conjTranspose := by
          simp only [mul_assoc, Matrix.conjTranspose_eq_transpose_of_trivial]
      _ = (↑u⁻¹ : Matrix _ _ ℝ) * B * (↑u⁻¹ : Matrix _ _ ℝ).conjTranspose := by
          rw [h1]
  rw [heq]
  exact hB.mul_mul_conjTranspose_same (by
    intro v₁ v₂ hv
    have h1 : Matrix.vecMul (Matrix.vecMul v₁
        (↑u⁻¹ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ))
        (↑u : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) =
      Matrix.vecMul (Matrix.vecMul v₂
        (↑u⁻¹ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ))
        (↑u : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) :=
      congrArg (fun w ↦ Matrix.vecMul w
        (↑u : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)) hv
    simpa only [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one] using h1)

private lemma rcsLatentJointCov_det {n m : ℕ} (lamOk : Fin n → ℝ) (idx : Fin m ↪ Fin n) (ε : ℝ) :
    (rcsLatentJointCov lamOk idx ε).det =
      (∏ j : Fin n, rcsCondVar lamOk idx ε j) *
        ∏ i : Fin m, (lamOk (idx i) - ε / (m : ℝ)) := by
  have hcong := rcsTriUnit_mul_cov_mul_transpose lamOk idx ε
  have hdet := congrArg Matrix.det hcong
  simp only [Matrix.det_mul, Matrix.det_transpose, rcsTriUnit_det, one_mul, mul_one,
    Matrix.det_fromBlocks_zero₂₁, diagCov_det] at hdet
  exact hdet

private lemma sum_rcsCondVar {n m : ℕ} (hm : 0 < m) (lamOk : Fin n → ℝ) (idx : Fin m ↪ Fin n)
    (ε : ℝ) :
    ∑ j : Fin n, rcsCondVar lamOk idx ε j =
      (∑ j ∈ Finset.univ \ Finset.univ.image idx, lamOk j) + ε := by
  have hsub : Finset.univ.image idx ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  rw [← Finset.sum_sdiff hsub]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and] at hj
    simp [rcsCondVar, hj]
  · rw [Finset.sum_image (fun a _ b _ h ↦ idx.injective h)]
    have hmem : ∀ i : Fin m, rcsCondVar lamOk idx ε (idx i) = ε / (m : ℝ) := fun i ↦ by
      simp [rcsCondVar]
    simp only [hmem, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    exact mul_div_cancel₀ ε hm_ne

/-- **Closed-form Random Component Selection distortion** (`\eqref{eq:distortion-RCC}`,
`arxiv.tex:708`):
`D = ∑_{j ∉ m} λ^{ok}_j + ε`, decomposing into the discarded eigenvalue sum from dimensionality
reduction plus the quantization noise budget `ε`. -/
theorem rcsDistortion_eq {n m : ℕ} (hm : 0 < m) {lamOk : Fin n → ℝ} (hlam : ∀ j, 0 ≤ lamOk j)
    (idx : Fin m ↪ Fin n) {ε : ℝ} (hε : 0 ≤ ε) (hθ : ∀ i, ε / (m : ℝ) ≤ lamOk (idx i)) :
    mseDistortion (rcsJointLaw lamOk idx ε) =
      (∑ j ∈ Finset.univ \ Finset.univ.image idx, lamOk j) + ε := by
  set μ : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin m)) :=
    multivariateGaussian 0 (rcsLatentJointCov lamOk idx ε)
  set split : EuclideanSpace ℝ (Fin n ⊕ Fin m) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
    fun v ↦ (WithLp.toLp 2 fun j ↦ v (Sum.inl j), WithLp.toLp 2 fun i ↦ v (Sum.inr i))
  have hsplit_cont : Continuous split := by
    refine Continuous.prodMk ?_ ?_
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
        (continuous_pi fun j ↦ (continuous_apply (Sum.inl j)).comp (PiLp.continuous_ofLp 2 _))
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
        (continuous_pi fun i ↦ (continuous_apply (Sum.inr i)).comp (PiLp.continuous_ofLp 2 _))
  have hdec_cont : Continuous (Prod.map (id : EuclideanSpace ℝ (Fin n) → _) (rcsEmbed idx)) :=
    continuous_id.prodMap (continuous_rcsEmbed idx)
  have hcomp_meas : Measurable (Prod.map id (rcsEmbed idx) ∘ split) :=
    (hdec_cont.comp hsplit_cont).measurable
  have hlaw : rcsJointLaw lamOk idx ε = μ.map (Prod.map id (rcsEmbed idx) ∘ split) := by
    rw [rcsJointLaw_def, rcsLatentJointLaw_def, Measure.map_map hdec_cont.measurable
      hsplit_cont.measurable]
  have hcov_psd : (rcsLatentJointCov lamOk idx ε).PosSemidef :=
    rcsLatentJointCov_posSemidef hlam idx hε hθ
  have hquad_eq : ∀ v : EuclideanSpace ℝ (Fin n ⊕ Fin m),
      ‖(WithLp.toLp 2 fun j ↦ v (Sum.inl j)) -
          rcsEmbed idx (WithLp.toLp 2 fun i ↦ v (Sum.inr i))‖ ^ 2 =
        ⟪v - 0, ((rcsErrMat idx).transpose * rcsErrMat idx).toEuclideanLin (v - 0)⟫ := fun v ↦ by
    rw [sub_zero, ← rcsErrMat_toEuclideanLin, ← real_inner_self_eq_norm_sq]
    have h1 : ⟪(rcsErrMat idx).toEuclideanLin v, (rcsErrMat idx).toEuclideanLin v⟫ =
        ⟪(rcsErrMat idx).toEuclideanLin v,
          (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin ((rcsErrMat idx).toEuclideanLin v)⟫ := by
      simp
    rw [h1, Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hint_fn : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖p.1 - p.2‖ ^ 2)
      (μ.map (Prod.map id (rcsEmbed idx) ∘ split)) :=
    ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable
  rw [mseDistortion_def, hlaw, integral_map hcomp_meas.aemeasurable hint_fn]
  simp only [Function.comp_apply, Prod.map_apply, id_eq, split]
  rw [integral_congr_ae (.of_forall hquad_eq)]
  have hB_herm : ((rcsErrMat idx).transpose * rcsErrMat idx).IsHermitian := by
    simp [Matrix.IsHermitian]
  rw [integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id hB_herm 0,
    integral_id_multivariateGaussian, covMatrix_multivariateGaussian 0 hcov_psd]
  simp only [sub_zero, inner_zero_left, add_zero]
  have htrace :
      ((rcsErrMat idx).transpose * rcsErrMat idx * rcsLatentJointCov lamOk idx ε).trace =
        (rcsErrMat idx * rcsLatentJointCov lamOk idx ε * (rcsErrMat idx).transpose).trace := by
    rw [Matrix.mul_assoc (rcsErrMat idx).transpose (rcsErrMat idx)
        (rcsLatentJointCov lamOk idx ε),
      Matrix.trace_mul_comm (rcsErrMat idx).transpose
        (rcsErrMat idx * rcsLatentJointCov lamOk idx ε)]
  rw [htrace, rcsErrMat_mul_cov_mul_transpose, diagCov_trace, sum_rcsCondVar hm]

/-- Closed-form rate expression
`\frac{1}{2} \sum_{j \in \mathbf{m}} \log_2(\lambda^{\mathrm{ok}}_j / (\epsilon / m))`
(`\eqref{eq:rate-RCC}`, `arxiv.tex:715`). -/
noncomputable def rcsRateFormula {n m : ℕ} (lamOk : Fin n → ℝ) (idx : Fin m ↪ Fin n) (ε : ℝ) : ℝ :=
  (2 * Real.log 2)⁻¹ * ∑ i : Fin m, Real.log (lamOk (idx i) / (ε / (m : ℝ)))

/-- Definitional unfolding of `rcsRateFormula`. -/
theorem rcsRateFormula_def {n m : ℕ} (lamOk : Fin n → ℝ) (idx : Fin m ↪ Fin n) (ε : ℝ) :
    rcsRateFormula lamOk idx ε =
      (2 * Real.log 2)⁻¹ * ∑ i : Fin m, Real.log (lamOk (idx i) / (ε / (m : ℝ))) := by
  rfl

/-- Mutual information rate is invariant under the injective zero-padded decoder map `rcsEmbed idx`
(`I(\hat{x}^{ok}; x^{ok}) = I(y^{ok}; x^{ok})`, `arxiv.tex:712`). -/
theorem rateBits_rcsJointLaw_eq_latent {n m : ℕ} {lamOk : Fin n → ℝ} (hlam : ∀ j, 0 ≤ lamOk j)
    (idx : Fin m ↪ Fin n) {ε : ℝ} (hε : 0 ≤ ε) (hθ : ∀ i, ε / (m : ℝ) ≤ lamOk (idx i)) :
    rateBits (rcsJointLaw lamOk idx ε) =
      (mutualInfo (rcsLatentJointLaw lamOk idx ε)).toReal / Real.log 2 := by
  have hcov_psd : (rcsLatentJointCov lamOk idx ε).PosSemidef :=
    rcsLatentJointCov_posSemidef hlam idx hε hθ
  have hsplit_meas : Measurable (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦
      (WithLp.toLp 2 fun j ↦ v (Sum.inl j), WithLp.toLp 2 fun i ↦ v (Sum.inr i))) := by
    refine Continuous.measurable (Continuous.prodMk ?_ ?_)
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
        (continuous_pi fun j ↦ (continuous_apply (Sum.inl j)).comp (PiLp.continuous_ofLp 2 _))
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
        (continuous_pi fun i ↦ (continuous_apply (Sum.inr i)).comp (PiLp.continuous_ofLp 2 _))
  have : IsProbabilityMeasure (rcsLatentJointLaw lamOk idx ε) := by
    rw [rcsLatentJointLaw_def]
    infer_instance
  have : IsProbabilityMeasure (rcsJointLaw lamOk idx ε) := by
    rw [rcsJointLaw_def]
    infer_instance
  have hemb_meas : Measurable (rcsEmbed idx) := (continuous_rcsEmbed idx).measurable
  have hproj_meas : Measurable (rcsProject idx) := (continuous_rcsProject idx).measurable
  have hle₁ :
      mutualInfo (rcsJointLaw lamOk idx ε) ≤ mutualInfo (rcsLatentJointLaw lamOk idx ε) := by
    rw [rcsJointLaw_def]
    exact mutualInfo_map_prodMap_le _ measurable_id hemb_meas
  have hback : (rcsJointLaw lamOk idx ε).map (Prod.map id (rcsProject idx)) =
      rcsLatentJointLaw lamOk idx ε := by
    rw [rcsJointLaw_def, Measure.map_map (measurable_id.prodMap hproj_meas)
      (measurable_id.prodMap hemb_meas)]
    have hcomp : Prod.map (id : EuclideanSpace ℝ (Fin n) → _) (rcsProject idx) ∘
        Prod.map id (rcsEmbed idx) = id := by
      ext ⟨x, y⟩ <;> simp
    rw [hcomp, Measure.map_id]
  have hle₂ :
      mutualInfo (rcsLatentJointLaw lamOk idx ε) ≤ mutualInfo (rcsJointLaw lamOk idx ε) := by
    rw [← hback]
    exact mutualInfo_map_prodMap_le _ measurable_id hproj_meas
  simp only [rateBits_def, le_antisymm hle₁ hle₂]

private lemma prod_lamOk_div_prod_rcsCondVar {n m : ℕ} {lamOk : Fin n → ℝ} (hlam : ∀ j, 0 < lamOk j)
    (idx : Fin m ↪ Fin n) (ε : ℝ) :
    (∏ j : Fin n, lamOk j) / (∏ j : Fin n, rcsCondVar lamOk idx ε j) =
      ∏ i : Fin m, (lamOk (idx i) / (ε / (m : ℝ))) := by
  have hsub : Finset.univ.image idx ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  rw [← Finset.prod_sdiff hsub, ← Finset.prod_sdiff hsub]
  have hout : ∏ j ∈ Finset.univ \ Finset.univ.image idx, rcsCondVar lamOk idx ε j =
      ∏ j ∈ Finset.univ \ Finset.univ.image idx, lamOk j := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and] at hj
    simp [rcsCondVar, hj]
  have hout_ne : (∏ j ∈ Finset.univ \ Finset.univ.image idx, lamOk j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ ne_of_gt (hlam j)
  rw [hout, mul_div_mul_left _ _ hout_ne,
    Finset.prod_image (fun a _ b _ h ↦ idx.injective h),
    Finset.prod_image (fun a _ b _ h ↦ idx.injective h), ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmem : rcsCondVar lamOk idx ε (idx i) = ε / (m : ℝ) := by simp [rcsCondVar]
  rw [hmem]

/-- **Closed-form Random Component Selection mutual information rate** (`\eqref{eq:rate-RCC}`,
`arxiv.tex:715`):
`rateBits (rcsJointLaw lamOk idx ε) = (2 * ln 2)⁻¹ * ∑ i : Fin m, ln(λ^{ok}_{idx(i)} / (ε / m))`. -/
theorem rcsRateBits_eq {n m : ℕ} (hm : 0 < m) {lamOk : Fin n → ℝ} (hlam : ∀ j, 0 < lamOk j)
    (idx : Fin m ↪ Fin n) {ε : ℝ} (hε : 0 < ε) (hθ : ∀ i, ε / (m : ℝ) < lamOk (idx i)) :
    rateBits (rcsJointLaw lamOk idx ε) =
      (2 * Real.log 2)⁻¹ * ∑ i : Fin m, Real.log (lamOk (idx i) / (ε / (m : ℝ))) := by
  rw [rateBits_rcsJointLaw_eq_latent (fun j ↦ le_of_lt (hlam j)) idx (le_of_lt hε)
    (fun i ↦ le_of_lt (hθ i)), mutualInfo_def]
  set S₁ := rcsLatentJointCov lamOk idx ε
  set d₂ : Fin n ⊕ Fin m → ℝ :=
    Sum.elim lamOk (fun i : Fin m ↦ lamOk (idx i) - ε / (m : ℝ))
  set S₂ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := Matrix.diagonal d₂
  have hd₂ : ∀ a : Fin n ⊕ Fin m, 0 < d₂ a := fun a ↦ by
    cases a with
    | inl j => exact hlam j
    | inr i => exact sub_pos.mpr (hθ i)
  have hS₁ : S₁.PosDef := rcsLatentJointCov_posDef hlam idx hε hm hθ
  have hS₂ : S₂.PosDef := Matrix.PosDef.diagonal hd₂
  set split : EuclideanSpace ℝ (Fin n ⊕ Fin m) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
    fun v ↦ (WithLp.toLp 2 fun j ↦ v (Sum.inl j), WithLp.toLp 2 fun i ↦ v (Sum.inr i))
  set join : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
    fun p ↦ WithLp.toLp 2 (Sum.elim p.1 p.2)
  have hsplit_meas : Measurable split := by
    refine Continuous.measurable (Continuous.prodMk ?_ ?_)
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
        (continuous_pi fun j ↦ (continuous_apply (Sum.inl j)).comp (PiLp.continuous_ofLp 2 _))
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
        (continuous_pi fun i ↦ (continuous_apply (Sum.inr i)).comp (PiLp.continuous_ofLp 2 _))
  have hjoin_meas : Measurable join := by
    refine Continuous.measurable ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ⊕ Fin m ↦ ℝ)).comp (continuous_pi fun a ↦ ?_)
    cases a with
    | inl j => exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst
    | inr i => exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp continuous_snd
  have : IsProbabilityMeasure (rcsLatentJointLaw lamOk idx ε) := by
    rw [rcsLatentJointLaw_def]
    infer_instance
  have hjoin_split : join ∘ split = id := by
    ext v a
    cases a <;> rfl
  have hsplit_join : split ∘ join = id := by
    ext ⟨x, y⟩ <;> rfl
  set P₁ : Matrix (Fin n) (Fin n ⊕ Fin m) ℝ :=
    Matrix.of fun j a ↦ match a with | Sum.inl j' => if j = j' then 1 else 0 | Sum.inr _ => 0
  set P₂ : Matrix (Fin m) (Fin n ⊕ Fin m) ℝ :=
    Matrix.of fun i a ↦ match a with | Sum.inl _ => 0 | Sum.inr i' => if i = i' then 1 else 0
  have hfst : (rcsLatentJointLaw lamOk idx ε).fst =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (diagCov lamOk) := by
    rw [rcsLatentJointLaw_def, Measure.fst, Measure.map_map continuous_fst.measurable hsplit_meas]
    have hcomp₁ : (Prod.fst : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → _) ∘ split =
        fun v ↦ (split v).1 := rfl
    have hL : (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦ (split v).1) =
        fun v ↦ P₁.toEuclideanLin v + 0 := by
      ext v j
      simp [split, P₁, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rw [hcomp₁, hL, map_affine_multivariateGaussian 0 hS₁.posSemidef]
    congr 1
    · simp
    · ext j j'
      simp [S₁, P₁, rcsLatentJointCov, diagCov_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  have hsnd : (rcsLatentJointLaw lamOk idx ε).snd =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin m))
        (diagCov fun i : Fin m ↦ lamOk (idx i) - ε / (m : ℝ)) := by
    rw [rcsLatentJointLaw_def, Measure.snd, Measure.map_map continuous_snd.measurable hsplit_meas]
    have hcomp₂ : (Prod.snd : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → _) ∘ split =
        fun v ↦ (split v).2 := rfl
    have hL : (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦ (split v).2) =
        fun v ↦ P₂.toEuclideanLin v + 0 := by
      ext v i
      simp [split, P₂, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rw [hcomp₂, hL, map_affine_multivariateGaussian 0 hS₁.posSemidef]
    congr 1
    · simp
    · ext i i'
      simp [S₁, P₂, rcsLatentJointCov, diagCov_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  have hprod_map : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin m)) S₂).map split =
      (rcsLatentJointLaw lamOk idx ε).fst.prod (rcsLatentJointLaw lamOk idx ε).snd := by
    have h_eq : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin m)) S₂).map split =
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (diagCov lamOk)).prod
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m))
            (diagCov fun i : Fin m ↦ lamOk (idx i) - ε / (m : ℝ)))) := by
      have hindep := indepFun_sumEquivProd_multivariateGaussian_iff
        (0 : EuclideanSpace ℝ (Fin n ⊕ Fin m)) hS₂.posSemidef
      have h0 : S₂.submatrix Sum.inl Sum.inr = 0 := by
        ext a b
        simp [S₂]
      have hlaw_prod := (indepFun_iff_map_prod_eq_prod_map_map
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin n)
          (κ := Fin m)).continuous.fst.aemeasurable
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin n)
          (κ := Fin m)).continuous.snd.aemeasurable).mp (hindep.mpr h0)
      have hfst₂ : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin m)) S₂).map
          (fun x ↦ (EuclideanSpace.sumEquivProd x).1) =
          multivariateGaussian 0 (diagCov lamOk) := by
        have hL : (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦
            (EuclideanSpace.sumEquivProd x).1) =
            fun v ↦ P₁.toEuclideanLin v + 0 := by
          ext v j
          simp [P₁, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        rw [hL, map_affine_multivariateGaussian 0 hS₂.posSemidef]
        congr 1
        · simp
        · ext j j'
          simp only [S₂, P₁, d₂, diagCov_apply, Matrix.diagonal_apply, Matrix.mul_apply,
            Fintype.sum_sum_type, Matrix.of_apply, Matrix.transpose_apply, Sum.elim_inl]
          split_ifs with h <;> simp [h]
      have hsnd₂ : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin m)) S₂).map
          (fun x ↦ (EuclideanSpace.sumEquivProd x).2) =
          multivariateGaussian 0 (diagCov fun i : Fin m ↦ lamOk (idx i) - ε / (m : ℝ)) := by
        have hL : (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦
            (EuclideanSpace.sumEquivProd x).2) =
            fun v ↦ P₂.toEuclideanLin v + 0 := by
          ext v i
          simp [P₂, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        rw [hL, map_affine_multivariateGaussian 0 hS₂.posSemidef]
        congr 1
        · simp
        · ext i i'
          simp only [S₂, P₂, d₂, diagCov_apply, Matrix.diagonal_apply, Matrix.mul_apply,
            Fintype.sum_sum_type, Matrix.of_apply, Matrix.transpose_apply, Sum.elim_inr]
          split_ifs with h <;> simp [h]
      have hsplit_eq : split = fun v ↦
          ((EuclideanSpace.sumEquivProd v).1, (EuclideanSpace.sumEquivProd v).2) := by
        ext v <;> rfl
      rw [hsplit_eq, hlaw_prod, hfst₂, hsnd₂]
    rw [h_eq, hfst, hsnd]
  have hkl_le₁ : klDiv (rcsLatentJointLaw lamOk idx ε)
      ((rcsLatentJointLaw lamOk idx ε).fst.prod (rcsLatentJointLaw lamOk idx ε).snd) ≤
      klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂) := by
    rw [← hprod_map]
    conv_lhs => rw [rcsLatentJointLaw_def]
    exact klDiv_map_le _ _ hsplit_meas
  have hkl_le₂ : klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂) ≤
      klDiv (rcsLatentJointLaw lamOk idx ε)
        ((rcsLatentJointLaw lamOk idx ε).fst.prod (rcsLatentJointLaw lamOk idx ε).snd) := by
    have hm₁ : (rcsLatentJointLaw lamOk idx ε).map join = multivariateGaussian 0 S₁ := by
      rw [rcsLatentJointLaw_def, Measure.map_map hjoin_meas hsplit_meas, hjoin_split,
        Measure.map_id]
    have hm₂ : ((rcsLatentJointLaw lamOk idx ε).fst.prod
        (rcsLatentJointLaw lamOk idx ε).snd).map join = multivariateGaussian 0 S₂ := by
      rw [← hprod_map, Measure.map_map hjoin_meas hsplit_meas, hjoin_split, Measure.map_id]
    rw [← hm₁, ← hm₂]
    exact klDiv_map_le _ _ hjoin_meas
  rw [le_antisymm hkl_le₁ hkl_le₂, toReal_klDiv_multivariateGaussian 0 0 hS₁ hS₂]
  simp only [sub_self, inner_zero_left, add_zero]
  have htrace : (S₂⁻¹ * S₁).trace = (Fintype.card (Fin n ⊕ Fin m) : ℝ) := by
    have hinv : S₂⁻¹ = Matrix.diagonal fun a ↦ (d₂ a)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      ext a b
      simp only [S₂, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
      split_ifs with hab
      · subst hab
        exact mul_inv_cancel₀ (ne_of_gt (hd₂ a))
      · simp
    rw [hinv, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hdiag_eq : ∀ a : Fin n ⊕ Fin m, (d₂ a)⁻¹ * S₁ a a = 1 := fun a ↦ by
      cases a with
      | inl j =>
        simp [d₂, S₁, rcsLatentJointCov, diagCov_apply, inv_mul_cancel₀ (ne_of_gt (hlam j))]
      | inr i =>
        simp [d₂, S₁, rcsLatentJointCov, diagCov_apply,
          inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr (hθ i)))]
    simp [hdiag_eq]
  have hdet₂ : S₂.det = (∏ j : Fin n, lamOk j) * ∏ i : Fin m, (lamOk (idx i) - ε / (m : ℝ)) := by
    simp [S₂, Matrix.det_diagonal, d₂, Fintype.prod_sum_type]
  have hdet₁ : S₁.det =
      (∏ j : Fin n, rcsCondVar lamOk idx ε j) * ∏ i : Fin m, (lamOk (idx i) - ε / (m : ℝ)) :=
    rcsLatentJointCov_det lamOk idx ε
  have hdy_ne : (∏ i : Fin m, (lamOk (idx i) - ε / (m : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ ne_of_gt (sub_pos.mpr (hθ i))
  have hdet_ratio : S₂.det / S₁.det = ∏ i : Fin m, (lamOk (idx i) / (ε / (m : ℝ))) := by
    rw [hdet₂, hdet₁, mul_div_mul_right _ _ hdy_ne,
      prod_lamOk_div_prod_rcsCondVar hlam idx ε]
  rw [htrace, sub_add_cancel, hdet_ratio, Real.log_prod]
  · ring
  · intro i _
    exact ne_of_gt (div_pos (hlam (idx i)) (div_pos hε (Nat.cast_pos.mpr hm)))

/-- **Kolmogorov differential-entropy rate identity** (Footnote 1, `arxiv.tex:722`): for an
`m`-dimensional Gaussian projection `z^{\mathrm{ok}}` with component variances
`(\lambda^{\mathrm{ok}}_{idx(i)})_{i < m}` and differential entropy
`h(z^{\mathrm{ok}}) = \frac{1}{2} \log((2\pi e)^m \prod_{i < m} \lambda^{\mathrm{ok}}_{idx(i)})`,
the Kolmogorov asymptotic rate expression
`\frac{m}{2} \log\frac{m}{2\epsilon^2 \pi e} + h(z^{\mathrm{ok}})` equals
`\frac{1}{2} \sum_{i < m} \log(\lambda^{\mathrm{ok}}_{idx(i)} / (\epsilon^2 / m))`. -/
theorem rcsKolmogorovRateExpr_eq {n m : ℕ} (hm : 0 < m) {lamOk : Fin n → ℝ}
    (idx : Fin m ↪ Fin n) (hlam : ∀ i : Fin m, 0 < lamOk (idx i)) {ε : ℝ} (hε : 0 < ε) :
    let hZ : ℝ :=
      2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ m * ∏ i : Fin m, lamOk (idx i))
    ((m : ℝ) / 2) * Real.log ((m : ℝ) / (2 * ε ^ 2 * Real.pi * Real.exp 1)) + hZ =
      2⁻¹ * ∑ i : Fin m, Real.log (lamOk (idx i) / (ε ^ 2 / (m : ℝ))) := by
  dsimp only
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2pie_pos : 0 < 2 * Real.pi * Real.exp 1 :=
    mul_pos Real.two_pi_pos (Real.exp_pos 1)
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hprod_pos : 0 < ∏ i : Fin m, lamOk (idx i) :=
    Finset.prod_pos fun i _ ↦ hlam i
  have hden_eq : 2 * ε ^ 2 * Real.pi * Real.exp 1 = ε ^ 2 * (2 * Real.pi * Real.exp 1) := by
    ring
  have hden_pos : 0 < 2 * ε ^ 2 * Real.pi * Real.exp 1 := by
    rw [hden_eq]
    exact mul_pos hε2_pos h2pie_pos
  have hq_pos : 0 < ε ^ 2 / (m : ℝ) := div_pos hε2_pos hm_pos
  rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt hden_pos), hden_eq,
    Real.log_mul (ne_of_gt hε2_pos) (ne_of_gt h2pie_pos),
    Real.log_mul (pow_ne_zero m (ne_of_gt h2pie_pos)) (ne_of_gt hprod_pos),
    Real.log_pow, Real.log_prod (fun i _ ↦ ne_of_gt (hlam i))]
  have hsum : ∑ i : Fin m, Real.log (lamOk (idx i) / (ε ^ 2 / (m : ℝ))) =
      (∑ i : Fin m, Real.log (lamOk (idx i))) -
        (m : ℝ) * (Real.log (ε ^ 2) - Real.log (m : ℝ)) := by
    have hterm : ∀ i : Fin m,
        Real.log (lamOk (idx i) / (ε ^ 2 / (m : ℝ))) =
          Real.log (lamOk (idx i)) - (Real.log (ε ^ 2) - Real.log (m : ℝ)) := fun i ↦ by
      rw [Real.log_div (ne_of_gt (hlam i)) (ne_of_gt hq_pos),
        Real.log_div (ne_of_gt hε2_pos) (ne_of_gt hm_pos)]
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum]
  simp only [Real.log_pow, Nat.cast_ofNat]
  ring

/-! ### 3. Erratum verification and repair for Footnote 1 (`arxiv.tex:724`) -/

/-- **Repaired rate-offset identity** (fixing Footnote 1, `arxiv.tex:724`): changing the
quantization distortion budget from `ε₁` to `ε₂` shifts the Random Component Selection rate by
`-(m / 2) * (log₂(1 / ε₁) - log₂(1 / ε₂))` (with factor `1 / 2`, not `1`). -/
theorem rcsRateBits_sub_eq {n m : ℕ} (hm : 0 < m) {lamOk : Fin n → ℝ} (idx : Fin m ↪ Fin n)
    (hlam : ∀ i : Fin m, 0 < lamOk (idx i)) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    rcsRateFormula lamOk idx ε₂ =
      rcsRateFormula lamOk idx ε₁ -
        ((m : ℝ) / 2) * (Real.logb 2 (1 / ε₁) - Real.logb 2 (1 / ε₂)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hterm : ∀ i : Fin m,
      Real.log (lamOk (idx i) / (ε₂ / (m : ℝ))) =
        Real.log (lamOk (idx i) / (ε₁ / (m : ℝ))) -
          (Real.log (1 / ε₁) - Real.log (1 / ε₂)) := fun i ↦ by
    have hli : 0 < lamOk (idx i) := hlam i
    have hq₁ : 0 < ε₁ / (m : ℝ) := div_pos hε₁ hm_pos
    have hq₂ : 0 < ε₂ / (m : ℝ) := div_pos hε₂ hm_pos
    rw [Real.log_div (ne_of_gt hli) (ne_of_gt hq₂),
      Real.log_div (ne_of_gt hli) (ne_of_gt hq₁),
      Real.log_div (ne_of_gt hε₂) (ne_of_gt hm_pos),
      Real.log_div (ne_of_gt hε₁) (ne_of_gt hm_pos),
      Real.log_div one_ne_zero (ne_of_gt hε₁),
      Real.log_div one_ne_zero (ne_of_gt hε₂),
      Real.log_one]
    ring
  simp only [rcsRateFormula_def, hterm, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.logb, Real.logb]
  field_simp [hlog2_ne]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  ring

/-- **Information-theoretic rate-offset identity** on `rcsJointLaw` (`arxiv.tex:724`). -/
theorem rateBits_rcsJointLaw_sub_eq {n m : ℕ} (hm : 0 < m) {lamOk : Fin n → ℝ}
    (hlam : ∀ j, 0 < lamOk j) (idx : Fin m ↪ Fin n) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hθ₁ : ∀ i, ε₁ / (m : ℝ) < lamOk (idx i)) (hθ₂ : ∀ i, ε₂ / (m : ℝ) < lamOk (idx i)) :
    rateBits (rcsJointLaw lamOk idx ε₂) =
      rateBits (rcsJointLaw lamOk idx ε₁) -
        ((m : ℝ) / 2) * (Real.logb 2 (1 / ε₁) - Real.logb 2 (1 / ε₂)) := by
  rw [rcsRateBits_eq hm hlam idx hε₁ hθ₁, rcsRateBits_eq hm hlam idx hε₂ hθ₂]
  exact rcsRateBits_sub_eq hm idx (fun i ↦ hlam (idx i)) hε₁ hε₂

/-- **Explicit counterexample to Footnote 1 (`arxiv.tex:724`)**: for `n = 1`, `m = 1`,
`lamOk = ![1]`, `ε₁ = 1 / 4`, `ε₂ = 1 / 16` (satisfying `0 < ε_k` and `ε_k / m < lamOk 0`), the
paper's unhalved formula `I_{ε₂} = I_{ε₁} - m (log(1/ε₁) - log(1/ε₂))` fails both in base `2` and
in natural logarithms. -/
theorem footnote1_unhalved_counterexample :
    let lamOk : Fin 1 → ℝ := ![1]
    let idx : Fin 1 ↪ Fin 1 := Function.Embedding.refl (Fin 1)
    let ε₁ : ℝ := 1 / 4
    let ε₂ : ℝ := 1 / 16
    (0 < ε₁ ∧ 0 < ε₂ ∧ ε₁ / 1 < lamOk (idx 0) ∧ ε₂ / 1 < lamOk (idx 0)) ∧
      rcsRateFormula lamOk idx ε₂ ≠
        rcsRateFormula lamOk idx ε₁ - (1 : ℝ) * (Real.logb 2 (1 / ε₁) - Real.logb 2 (1 / ε₂)) ∧
      rcsRateFormula lamOk idx ε₂ ≠
        rcsRateFormula lamOk idx ε₁ - (1 : ℝ) * (Real.log (1 / ε₁) - Real.log (1 / ε₂)) := by
  dsimp only
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have h4 : (1 : ℝ) / (1 / 4 / (1 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  have h16 : (1 : ℝ) / (1 / 16 / (1 : ℝ)) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  have h4' : (1 : ℝ) / (1 / 4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  have h16' : (1 : ℝ) / (1 / 16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  have hr₁ : rcsRateFormula ![1] (Function.Embedding.refl (Fin 1)) (1 / 4) = 1 := by
    simp only [rcsRateFormula_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Function.Embedding.refl_apply, Matrix.cons_val_zero, Nat.cast_one]
    rw [h4, Real.log_pow]
    simp only [Nat.cast_ofNat]
    field_simp [hlog2_ne]
  have hr₂ : rcsRateFormula ![1] (Function.Embedding.refl (Fin 1)) (1 / 16) = 2 := by
    simp only [rcsRateFormula_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Function.Embedding.refl_apply, Matrix.cons_val_zero, Nat.cast_one]
    rw [h16, Real.log_pow]
    simp only [Nat.cast_ofNat]
    field_simp [hlog2_ne]
    norm_num
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [hr₁, hr₂, Real.logb, Real.logb, h4', h16']
    simp only [Real.log_pow, Nat.cast_ofNat]
    have hcalc : (1 : ℝ) - 1 * (2 * Real.log 2 / Real.log 2 - 4 * Real.log 2 / Real.log 2) = 3 := by
      field_simp [hlog2_ne]
      ring
    rw [hcalc]
    norm_num
  · rw [hr₁, hr₂, h4', h16']
    simp only [Real.log_pow, Nat.cast_ofNat]
    intro hfalse
    have hlog2_eq : Real.log 2 = 1 / 2 := by linarith
    have hhalf_lt : 1 / 2 < Real.log 2 := by
      have h1 : Real.log (1 / 2 : ℝ) < (1 / 2 : ℝ) - 1 :=
        Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
      rw [one_div, Real.log_inv] at h1
      linarith
    linarith

/-! ### 4. JPEG compression: empirical DCT moments and Shannon entropy rate (Section V-C) -/

/-- Empirical DCT coefficient sample sum/mean estimator
`\mu^{\mathrm{ok}}_j = \sum_{i=0}^{N-1} \sum_{l=0}^{B-1} z^{(i,l)}_j`
(`\eqref{eq:jpeg-moments}`, `arxiv.tex:749`). -/
def empiricalMean {N B d : ℕ} (z : Fin N → Fin B → Fin d → ℝ) (j : Fin d) : ℝ :=
  ∑ i : Fin N, ∑ l : Fin B, z i l j

/-- Definitional unfolding of `empiricalMean`. -/
theorem empiricalMean_def {N B d : ℕ} (z : Fin N → Fin B → Fin d → ℝ) (j : Fin d) :
    empiricalMean z j = ∑ i : Fin N, ∑ l : Fin B, z i l j := by
  rfl

/-- Empirical DCT coefficient variance estimator
`\lambda^{\mathrm{ok}}_j = \sum_{i=0}^{N-1} \sum_{l=0}^{B-1} (z^{(i,l)}_j - \mu^{\mathrm{ok}}_j)^2`
(`\eqref{eq:jpeg-moments}`, `arxiv.tex:751`). -/
def empiricalVar {N B d : ℕ} (z : Fin N → Fin B → Fin d → ℝ) (j : Fin d) : ℝ :=
  ∑ i : Fin N, ∑ l : Fin B, (z i l j - empiricalMean z j) ^ 2

/-- Definitional unfolding of `empiricalVar`. -/
theorem empiricalVar_def {N B d : ℕ} (z : Fin N → Fin B → Fin d → ℝ) (j : Fin d) :
    empiricalVar z j = ∑ i : Fin N, ∑ l : Fin B, (z i l j - empiricalMean z j) ^ 2 := by
  rfl

/-- Empirical DCT coefficient variance `empiricalVar z j` is always nonnegative. -/
theorem empiricalVar_nonneg {N B d : ℕ} (z : Fin N → Fin B → Fin d → ℝ) (j : Fin d) :
    0 ≤ empiricalVar z j :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `empiricalVar z j` vanishes iff every block coefficient `z i l j` equals `empiricalMean z j`. -/
theorem empiricalVar_eq_zero_iff {N B d : ℕ} (z : Fin N → Fin B → Fin d → ℝ) (j : Fin d) :
    empiricalVar z j = 0 ↔ ∀ i l, z i l j = empiricalMean z j := by
  rw [empiricalVar_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), Finset.mem_univ,
    forall_true_left, sq_eq_zero_iff, sub_eq_zero]

/-- Empirical Shannon entropy rate estimate `-n \sum_k \hat{p}_k \log \hat{p}_k`
(`\eqref{eq:shannon-entropy}`, `arxiv.tex:761`). -/
noncomputable def empiricalShannonEntropy {K : ℕ} (n : ℕ) (p : Fin K → ℝ) : ℝ :=
  -(n : ℝ) * ∑ k : Fin K, p k * Real.log (p k)

/-- Definitional unfolding of `empiricalShannonEntropy`. -/
theorem empiricalShannonEntropy_def {K : ℕ} (n : ℕ) (p : Fin K → ℝ) :
    empiricalShannonEntropy n p = -(n : ℝ) * ∑ k : Fin K, p k * Real.log (p k) := by
  rfl

/-- Empirical Shannon entropy rate estimate is nonnegative whenever `0 ≤ p k ≤ 1` for all `k`. -/
theorem empiricalShannonEntropy_nonneg {K : ℕ} (n : ℕ) {p : Fin K → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) :
    0 ≤ empiricalShannonEntropy n p := by
  rw [empiricalShannonEntropy_def]
  refine mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg n)) ?_
  refine Finset.sum_nonpos fun k _ ↦ ?_
  rcases eq_or_lt_of_le (hp0 k) with hk0 | hkpos
  · simp [← hk0]
  · exact mul_nonpos_of_nonneg_of_nonpos (hp0 k) (Real.log_nonpos (le_of_lt hkpos) (hp1 k))

/-! ### 5. End-to-end autoencoder quantization and regularized training loss (Section V-D) -/

/-- `k`-th uniform bottleneck quantization level `l_k = -1 + 2 k / (L - 1)`
(`\eqref{eq:quatization_forward}`, `arxiv.tex:811`). -/
noncomputable def quantizationLevel (L k : ℕ) : ℝ :=
  -1 + 2 * (k : ℝ) / ((L : ℝ) - 1)

/-- Definitional unfolding of `quantizationLevel`. -/
theorem quantizationLevel_def (L k : ℕ) :
    quantizationLevel L k = -1 + 2 * (k : ℝ) / ((L : ℝ) - 1) := by
  rfl

/-- For `2 ≤ L`, the `0`-th quantization level equals `-1`. -/
@[simp, grind =]
theorem quantizationLevel_zero {L : ℕ} : quantizationLevel L 0 = -1 := by
  simp [quantizationLevel_def]

/-- For `2 ≤ L`, the `(L - 1)`-th quantization level equals `1`. -/
@[simp, grind =]
theorem quantizationLevel_sub_one {L : ℕ} (hL : 2 ≤ L) : quantizationLevel L (L - 1) = 1 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
    linarith
  have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    simpa using Nat.cast_sub (by omega : 1 ≤ L)
  rw [quantizationLevel_def, hcast, mul_div_cancel_right₀ _ (ne_of_gt hL_pos)]
  ring

/-- For `2 ≤ L`, `quantizationLevel L` is strictly increasing. -/
theorem quantizationLevel_strictMono {L : ℕ} (hL : 2 ≤ L) : StrictMono (quantizationLevel L) := by
  intro a b hab
  have hL_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
    linarith
  simp only [quantizationLevel_def, add_lt_add_iff_left]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hab) zero_lt_two) hL_pos

/-- Every quantization level `l_k` with `k < L` (`2 ≤ L`) lies in `[-1, 1]`
(`\eqref{eq:quatization_forward}`, `arxiv.tex:811`). -/
theorem quantizationLevel_mem_Icc {L k : ℕ} (hL : 2 ≤ L) (hk : k < L) :
    quantizationLevel L k ∈ Set.Icc (-1 : ℝ) 1 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
    linarith
  have hk_le : (k : ℝ) ≤ (L : ℝ) - 1 := by
    have : (k : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hk
    linarith
  refine ⟨?_, ?_⟩
  · simp only [quantizationLevel_def, le_add_iff_nonneg_right]
    exact div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg k)) (le_of_lt hL_pos)
  · simp only [quantizationLevel_def]
    have hdiv : 2 * (k : ℝ) / ((L : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hL_pos]
      linarith
    linarith

/-- Differentiable softmax quantization weight for level `k : Fin L` at pre-activation `z : ℝ`
(`\eqref{eq:quatization_back}`, `arxiv.tex:816`). -/
noncomputable def softQuantizeWeight (L : ℕ) (z : ℝ) (k : Fin L) : ℝ :=
  Real.exp (-|Real.tanh z - quantizationLevel L k.1|) /
    ∑ t : Fin L, Real.exp (-|Real.tanh z - quantizationLevel L t.1|)

/-- Definitional unfolding of `softQuantizeWeight`. -/
theorem softQuantizeWeight_def (L : ℕ) (z : ℝ) (k : Fin L) :
    softQuantizeWeight L z k =
      Real.exp (-|Real.tanh z - quantizationLevel L k.1|) /
        ∑ t : Fin L, Real.exp (-|Real.tanh z - quantizationLevel L t.1|) := by
  rfl

/-- Softmax quantization weights are strictly positive for `0 < L`. -/
theorem softQuantizeWeight_pos {L : ℕ} (hL : 0 < L) (z : ℝ) (k : Fin L) :
    0 < softQuantizeWeight L z k := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  rw [softQuantizeWeight_def]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- Softmax quantization weights sum to `1` for `0 < L`. -/
@[simp, grind =]
theorem sum_softQuantizeWeight {L : ℕ} (hL : 0 < L) (z : ℝ) :
    ∑ k : Fin L, softQuantizeWeight L z k = 1 := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hden : (∑ t : Fin L, Real.exp (-|Real.tanh z - quantizationLevel L t.1|)) ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
  simp only [softQuantizeWeight_def, ← Finset.sum_div, div_self hden]

/-- Differentiable softmax relaxation `y_j = ∑_{k=0}^{L-1} w_k(z_j) l_k` of bottleneck
quantization (`\eqref{eq:quatization_back}`, `arxiv.tex:816`). -/
noncomputable def softQuantize (L : ℕ) (z : ℝ) : ℝ :=
  ∑ k : Fin L, softQuantizeWeight L z k * quantizationLevel L k.1

/-- Definitional unfolding of `softQuantize`. -/
theorem softQuantize_def (L : ℕ) (z : ℝ) :
    softQuantize L z = ∑ k : Fin L, softQuantizeWeight L z k * quantizationLevel L k.1 := by
  rfl

/-- For `2 ≤ L`, the differentiable softmax quantization output `softQuantize L z` always lies in
`[-1, 1]` as a convex combination of the levels `quantizationLevel L k`. -/
theorem softQuantize_mem_Icc {L : ℕ} (hL : 2 ≤ L) (z : ℝ) :
    softQuantize L z ∈ Set.Icc (-1 : ℝ) 1 := by
  have hL0 : 0 < L := by omega
  have hw_nonneg : ∀ k : Fin L, 0 ≤ softQuantizeWeight L z k := fun k ↦
    le_of_lt (softQuantizeWeight_pos hL0 z k)
  have hw_sum : ∑ k : Fin L, softQuantizeWeight L z k = 1 := sum_softQuantizeWeight hL0 z
  refine ⟨?_, ?_⟩
  · calc (-1 : ℝ) = ∑ k : Fin L, softQuantizeWeight L z k * (-1) := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ ∑ k : Fin L, softQuantizeWeight L z k * quantizationLevel L k.1 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (quantizationLevel_mem_Icc hL k.2).1 (hw_nonneg k)
      _ = softQuantize L z := rfl
  · calc softQuantize L z = ∑ k : Fin L, softQuantizeWeight L z k * quantizationLevel L k.1 := rfl
      _ ≤ ∑ k : Fin L, softQuantizeWeight L z k * 1 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (quantizationLevel_mem_Icc hL k.2).2 (hw_nonneg k)
      _ = 1 := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Coordinatewise sample mean squared error `(1 / n) * ‖x - xhat‖^2`. -/
noncomputable def sampleMse {n : ℕ} (x xhat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (n : ℝ)) * ‖x - xhat‖ ^ 2

/-- Definitional unfolding of `sampleMse`. -/
theorem sampleMse_def {n : ℕ} (x xhat : EuclideanSpace ℝ (Fin n)) :
    sampleMse x xhat = (1 / (n : ℝ)) * ‖x - xhat‖ ^ 2 := by
  rfl

/-- Sample mean squared error is always nonnegative. -/
theorem sampleMse_nonneg {n : ℕ} (x xhat : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sampleMse x xhat :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n)) (sq_nonneg _)

/-- Volume-regularized autoencoder training loss
`\mathcal{L}_\beta(x) = \mathrm{MSE}(x, \hat{x}) + (\beta / m) \|z\|^2`
(`\eqref{eq:loss}`, `arxiv.tex:822`). -/
noncomputable def aeRegularizedLoss {n : ℕ} (β : ℝ) (m : ℕ)
    (x xhat : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sampleMse x xhat + (β / (m : ℝ)) * ‖z‖ ^ 2

/-- Definitional unfolding of `aeRegularizedLoss`. -/
theorem aeRegularizedLoss_def {n : ℕ} (β : ℝ) (m : ℕ)
    (x xhat : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) :
    aeRegularizedLoss β m x xhat z = sampleMse x xhat + (β / (m : ℝ)) * ‖z‖ ^ 2 := by
  rfl

/-- Regularized autoencoder loss is nonnegative for any `0 ≤ β`. -/
theorem aeRegularizedLoss_nonneg {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (m : ℕ)
    (x xhat : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) :
    0 ≤ aeRegularizedLoss β m x xhat z :=
  add_nonneg (sampleMse_nonneg x xhat)
    (mul_nonneg (div_nonneg hβ (Nat.cast_nonneg m)) (sq_nonneg _))

/-- Regularized autoencoder loss is monotone nondecreasing in the regularization weight `β`. -/
theorem aeRegularizedLoss_mono_beta {n : ℕ} {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (m : ℕ)
    (x xhat : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) :
    aeRegularizedLoss β₁ m x xhat z ≤ aeRegularizedLoss β₂ m x xhat z := by
  simp only [aeRegularizedLoss_def, add_le_add_iff_left]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hβ (Nat.cast_nonneg m))
    (sq_nonneg _)

/-- At `β = 0`, `aeRegularizedLoss` reduces to pure reconstruction `sampleMse x xhat`. -/
@[simp, grind =]
theorem aeRegularizedLoss_zero_beta {n : ℕ} (m : ℕ)
    (x xhat : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) :
    aeRegularizedLoss 0 m x xhat z = sampleMse x xhat := by
  simp [aeRegularizedLoss_def]

end Papers.arxiv_2509_24805
