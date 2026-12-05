module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasia Georgiou, Daniel Jungen, Luise
   Kaven, Verena Hunstig, Constantine Frangakis, Ioannis Kevrekidis, Alexander Mitsos,
   "Deterministic Global Optimization of the Acquisition Function in Bayesian Optimization: To
   Do or Not To Do?", arXiv:2503.03625, https://arxiv.org/abs/2503.03625. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GaussianProcess.Calibration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2503_03625.Benchmarks
public import Papers.arxiv_2503_03625.Defs

import PaperLib.Statistics.Bayesian.OrdinaryKriging
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Bayesian Optimization Dynamics, GP Marginal Likelihood, and Study Design

This module formalizes the mathematical structure of the outer/inner Bayesian Optimization (BO)
loop (`alg:bayes_opt`), Gaussian Process (GP) existence and marginal log-likelihood equivalence,
Schur-complement posterior variance bounds, non-guarantee of outer global optimality under exact
inner optimization, the Srinivas et al. (2012) schedule endpoint bounds, and the hierarchical
`case study / experiment / run` conditional probability design (`sec:approach`,
`sec:likelihood_of_success`).

## Main declarations

- `Papers.arxiv_2503_03625.exists_zeroMeanMaternGP`,
  `Papers.arxiv_2503_03625.ZeroMeanMaternGP.hasLaw_toLp`,
  `Papers.arxiv_2503_03625.gpNegMarginalLogLik_eq_neg_log_pdf`: canonical path-space existence
  of the zero-mean Matérn ($\nu = 5/2$) GP, finite-sample Gaussian marginal laws, and exact
  equivalence between minimizing `gpNegMarginalLogLik` and maximizing the GP marginal log-density.
- `Papers.arxiv_2503_03625.gpPosteriorVar_nonneg`,
  `Papers.arxiv_2503_03625.gpPosteriorVar_le`,
  `Papers.arxiv_2503_03625.gpPosteriorVar_pos_of_fromBlocks_posDef`,
  `Papers.arxiv_2503_03625.lcbAcquisition_gp_at_obs`,
  `Papers.arxiv_2503_03625.lcbAcquisition_gp_lt_mean`: Schur-complement bounds on posterior
  variance and strict LCB exploration reduction off training sites.
- `Papers.arxiv_2503_03625.IsOuterInnerTrajectory`,
  `Papers.arxiv_2503_03625.bestObservedValue_antitone`,
  `Papers.arxiv_2503_03625.simpleRegret_bestObservedValue_antitone`,
  `Papers.arxiv_2503_03625.exists_exact_inner_minimizer_fails_outer_global`: Algorithm 1
  (`alg:bayes_opt`) trajectory characterization, monotonic decrease of best-observed value and
  simple regret, and explicit smooth counterexample showing exact global inner LCB minimization
  does not guarantee outer global optimality (`L261`).
- `Papers.arxiv_2503_03625.srinivasKappa_one_bounds`,
  `Papers.arxiv_2503_03625.srinivasKappa_thirty_bounds`: verified bounds confirming the prose
  Srinivas schedule endpoints `≈ 2.6` and `≈ 3.1` at `M = 10^6`, `δ = 0.1` (`L535`).
- `Papers.arxiv_2503_03625.condConvergenceProb`,
  `Papers.arxiv_2503_03625.integral_condConvergenceProb`,
  `Papers.arxiv_2503_03625.deterministic_condConvergenceProb_zero_one`,
  `Papers.arxiv_2503_03625.jointEmpiricalProb_eq_subsetEmpiricalProb`: hierarchical
  conditional probability `p^s_{dat}`, tower law `p^s = E[p^s_{dat}]`, deterministic solver
  `0/1` characterization, and exact bridge to `subsetEmpiricalProb`.

## Source correspondence

Compiled source `main_arXiv.tex` (`arXiv:2503.03625`):
- `\label{sec:problem_formulation}` & `\label{alg:bayes_opt}` (`L235`--`L262`): GP existence,
  marginal log-likelihood, posterior variance bounds, outer/inner BO loop, and non-guarantee of
  outer optimality from exact inner optimality (`L261`).
- `\label{sec:approach}` (`L319`--`L340`): deterministic solver `0/1` reproducibility and
  hierarchical `p^s_{dat}` / `p^s` framework.
- `\label{sec:muller_brown_potential}` (`L535`): Srinivas schedule endpoint values.
- `\label{sec:likelihood_of_success}` (`L748`): joint run-and-dataset empirical proportion
  `subsetEmpiricalProb`.
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2503_03625

/-! ### 1. GP Existence, Marginal Laws, MLL Equivalence, and Posterior Variance Bounds -/

/-- Canonical existence of a `ZeroMeanMaternGP` on `(EuclideanSpace ℝ (Fin d) → ℝ)` for any
nonnegative signal variance `0 ≤ σSq` and positive lengthscale `0 < ξ`. -/
theorem exists_zeroMeanMaternGP (d : ℕ) {σSq ξ : ℝ} (hσ : 0 ≤ σSq) (hξ : 0 < ξ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ),
      IsProbabilityMeasure P ∧ ZeroMeanMaternGP X σSq ξ P := by
  let hK := isCovarianceKernel_maternFiveHalvesKernel (d := d) hσ hξ
  let P := ProbabilityTheory.gaussianProcessLaw (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))
    (maternFiveHalvesKernel σSq ξ) hK
  refine ⟨EuclideanSpace ℝ (Fin d) → ℝ, inferInstance, P, (fun x ω ↦ ω x), inferInstance, ?_⟩
  rw [zeroMeanMaternGP_iff]
  have hgp := ProbabilityTheory.isMeanCovGaussianProcess_gaussianProcessLaw
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) hK
  exact (ProbabilityTheory.isMeanCovGaussianProcess_iff).mp hgp

/-- Finite-dimensional joint Gaussian law of evaluations `(X (xs i))_{i : ι}` under a
`ZeroMeanMaternGP`: `WithLp.toLp 2 (fun i ↦ X (xs i) ω)` has multivariate normal distribution
`multivariateGaussian 0 (maternFiveHalvesCovMatrix σSq ξ xs)`. -/
theorem ZeroMeanMaternGP.hasLaw_toLp {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {σSq ξ : ℝ}
    {P : Measure Ω} (hgp : ZeroMeanMaternGP X σSq ξ P) (xs : ι → EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ X (xs i) ω)
      (multivariateGaussian 0 (maternFiveHalvesCovMatrix σSq ξ xs)) P := by
  have hmean : (WithLp.toLp 2 fun _ : ι ↦ (0 : ℝ)) = 0 := by ext; rfl
  have hmat : (Matrix.of fun i j : ι ↦ maternFiveHalvesKernel σSq ξ (xs i) (xs j)) =
      maternFiveHalvesCovMatrix σSq ξ xs := rfl
  simpa [hmean, hmat] using
    ProbabilityTheory.IsMeanCovGaussianProcess.hasLaw_toLp
      ((zeroMeanMaternGP_iff).mp hgp |> (ProbabilityTheory.isMeanCovGaussianProcess_iff).mpr) xs

/-- When the Matérn ($\nu = 5/2$) covariance matrix is positive definite, `gpNegMarginalLogLik`
equals the negated logarithm of the canonical multivariate normal density. -/
theorem gpNegMarginalLogLik_eq_neg_log_pdf {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {σSq ξ : ℝ} (xs : n → EuclideanSpace ℝ (Fin d))
    (hPos : (maternFiveHalvesCovMatrix σSq ξ xs).PosDef) (y : EuclideanSpace ℝ n) :
    gpNegMarginalLogLik σSq ξ xs y =
      -Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
        (maternFiveHalvesCovMatrix σSq ξ xs) y) := by
  rw [gpNegMarginalLogLik_def,
    ProbabilityTheory.log_multivariateGaussianPDFReal_eq_neg_mvnNegLogLik 0 hPos y, neg_neg]

private lemma maternCorr_fromBlocks_eq {d : ℕ} {n : Type*}
    (ξ : ℝ) (xs : n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    maternFiveHalvesCorrMatrix ξ (Sum.elim xs (fun _ : Fin 1 ↦ x)) =
      Matrix.fromBlocks (maternFiveHalvesCorrMatrix ξ xs)
        (Matrix.replicateCol (Fin 1) (fun i ↦ Real.maternCov 1 (5 / 2) ξ ‖xs i - x‖))
        (Matrix.replicateRow (Fin 1) (fun i ↦ Real.maternCov 1 (5 / 2) ξ ‖xs i - x‖))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext (i | i) (j | j)
  · rfl
  · simp [maternFiveHalvesCorrMatrix_apply]
  · simp [maternFiveHalvesCorrMatrix_apply, norm_sub_rev]
  · fin_cases i; fin_cases j
    simp [maternFiveHalvesCorrMatrix_apply, Real.maternCov_zero]

/-- Nonnegativity of `gpPosteriorVar` whenever `0 ≤ σSq`, `0 < ξ`, and the sample correlation
matrix is positive definite. -/
theorem gpPosteriorVar_nonneg {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {σSq ξ : ℝ} (hσ : 0 ≤ σSq) (hξ : 0 < ξ) (xs : n → EuclideanSpace ℝ (Fin d))
    (hR : (maternFiveHalvesCorrMatrix ξ xs).PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gpPosteriorVar σSq ξ xs x := by
  by_cases hσ0 : σSq = 0
  · subst hσ0
    rw [gpPosteriorVar_def, ProbabilityTheory.simpleKrigingVar_zero_scale]
  · have hσ_pos : 0 < σSq := lt_of_le_of_ne hσ (Ne.symm hσ0)
    let v : n → ℝ := fun i ↦ Real.maternCov 1 (5 / 2) ξ ‖xs i - x‖
    have hpsd_blk :
        (Matrix.fromBlocks (maternFiveHalvesCorrMatrix ξ xs) (Matrix.replicateCol (Fin 1) v)
          (Matrix.replicateRow (Fin 1) v) (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
      rw [← maternCorr_fromBlocks_eq ξ xs x, ← one_smul ℝ (maternFiveHalvesCorrMatrix ξ _),
        ← maternFiveHalvesCovMatrix_eq_smul]
      exact posSemidef_maternFiveHalvesCovMatrix zero_le_one hξ _
    have hschur :=
      (ProbabilityTheory.posSemidef_simpleKrigingPredCov_iff (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (Matrix.replicateRow (Fin 1) v) hR).mpr hpsd_blk
    have h00 : 0 ≤ ProbabilityTheory.simpleKrigingPredCov (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (Matrix.replicateRow (Fin 1) v) (maternFiveHalvesCorrMatrix ξ xs) 0 0 := by
      have hquad := hschur.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_one] using hquad
    rw [ProbabilityTheory.simpleKrigingPredCov_diag_eq_simpleKrigingVar _ _
      (Matrix.one_apply_eq 0), ProbabilityTheory.simpleKrigingVar_def, one_mul] at h00
    rw [gpPosteriorVar_def, ProbabilityTheory.simpleKrigingVar_def]
    exact mul_nonneg hσ_pos.le h00

/-- Conditioning reduces predictive variance: `gpPosteriorVar σSq ξ xs x ≤ σSq` whenever
`0 ≤ σSq` and `0 < ξ`. -/
theorem gpPosteriorVar_le {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {σSq ξ : ℝ} (hσ : 0 ≤ σSq) (hξ : 0 < ξ) (xs : n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    gpPosteriorVar σSq ξ xs x ≤ σSq := by
  let v : n → ℝ := fun i ↦ Real.maternCov 1 (5 / 2) ξ ‖xs i - x‖
  have hR_psd : (maternFiveHalvesCorrMatrix ξ xs).PosSemidef := by
    rw [← one_smul ℝ (maternFiveHalvesCorrMatrix ξ xs), ← maternFiveHalvesCovMatrix_eq_smul]
    exact posSemidef_maternFiveHalvesCovMatrix zero_le_one hξ xs
  have hle := ProbabilityTheory.simpleKrigingPredCov_le (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (Matrix.replicateRow (Fin 1) v) hR_psd
  have hquad :
      (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ
          ((ProbabilityTheory.simpleKrigingPredCov (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (Matrix.replicateRow (Fin 1) v) (maternFiveHalvesCorrMatrix ξ xs)) *ᵥ
            (fun _ : Fin 1 ↦ (1 : ℝ))) ≤
        (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ
          ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ))) := by
    have hdiff := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hdiff
    linarith
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, mul_one, one_mul] at hquad
  rw [ProbabilityTheory.simpleKrigingPredCov_diag_eq_simpleKrigingVar _ _
    (Matrix.one_apply_eq 0), ProbabilityTheory.simpleKrigingVar_def, one_mul,
    Matrix.one_apply_eq 0] at hquad
  rw [gpPosteriorVar_def, ProbabilityTheory.simpleKrigingVar_def]
  calc
    σSq * (1 - dotProduct v ((maternFiveHalvesCorrMatrix ξ xs)⁻¹ *ᵥ v))
        ≤ σSq * 1 := mul_le_mul_of_nonneg_left hquad hσ
    _ = σSq := mul_one σSq

/-- Strict positivity of `gpPosteriorVar` whenever `0 < σSq` and the bordered correlation matrix on
`(xs, x)` is positive definite. -/
theorem gpPosteriorVar_pos_of_fromBlocks_posDef {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {σSq ξ : ℝ} (hσ : 0 < σSq) (xs : n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d))
    (hB : (maternFiveHalvesCorrMatrix ξ (Sum.elim xs (fun _ : Fin 1 ↦ x))).PosDef) :
    0 < gpPosteriorVar σSq ξ xs x := by
  rw [maternCorr_fromBlocks_eq ξ xs x] at hB
  rw [gpPosteriorVar_def]
  exact ProbabilityTheory.simpleKrigingVar_pos_of_fromBlocks_posDef hB hσ

/-- At every training site `xs i` (under nonsingular correlation matrix), the LCB acquisition
function reduces exactly to `gpPosteriorMean`. -/
theorem lcbAcquisition_gp_at_obs {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (σ ξ κ : ℝ) (xs : n → EuclideanSpace ℝ (Fin d))
    (hdet : (maternFiveHalvesCorrMatrix ξ xs).det ≠ 0) (y : n → ℝ) (i : n) :
    lcbAcquisition (gpPosteriorMean ξ xs y (xs i)) κ (gpPosteriorStd σ ξ xs (xs i)) =
      gpPosteriorMean ξ xs y (xs i) := by
  rw [gpPosteriorStd_eq_zero σ ξ xs hdet i, lcbAcquisition_zero_std]

/-- Off training sites where the bordered correlation matrix is positive definite and `0 < κ`,
`0 < σ`, the LCB acquisition value is strictly less than `gpPosteriorMean`. -/
theorem lcbAcquisition_gp_lt_mean {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {σ ξ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (xs : n → EuclideanSpace ℝ (Fin d))
    (y : n → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hB : (maternFiveHalvesCorrMatrix ξ (Sum.elim xs (fun _ : Fin 1 ↦ x))).PosDef) :
    lcbAcquisition (gpPosteriorMean ξ xs y x) κ (gpPosteriorStd σ ξ xs x) <
      gpPosteriorMean ξ xs y x := by
  have hvar : 0 < gpPosteriorVar (σ ^ 2) ξ xs x :=
    gpPosteriorVar_pos_of_fromBlocks_posDef (sq_pos_of_pos hσ) xs x hB
  have hstd_pos : 0 < gpPosteriorStd σ ξ xs x := by
    rw [gpPosteriorStd_def, ProbabilityTheory.simpleKrigingStd_def]
    have h1 : 0 < 1 - dotProduct (fun i ↦ Real.maternCov 1 (5 / 2) ξ ‖xs i - x‖)
        ((maternFiveHalvesCorrMatrix ξ xs)⁻¹ *ᵥ
          fun i ↦ Real.maternCov 1 (5 / 2) ξ ‖xs i - x‖) := by
      rw [gpPosteriorVar_def, ProbabilityTheory.simpleKrigingVar_def] at hvar
      exact (pos_iff_pos_of_mul_pos hvar).mp (sq_pos_of_pos hσ)
    exact mul_pos hσ (Real.sqrt_pos.mpr h1)
  rw [lcbAcquisition_def]
  linarith [mul_pos hκ hstd_pos]

/-! ### 2. Algorithm 1 Trajectory Semantics and Inner-vs-Outer Non-Guarantee (`L261`) -/

/-- Formal characterization of an outer-inner BO trajectory (`alg:bayes_opt`): starting from
`traj.numInit` initial points in `boxDomain xl xu`, each subsequent iterate `traj.numInit + t`
(`t < traj.numIter`) is a global minimizer of the LCB acquisition function constructed from the GP
posterior on the first `traj.numInit + t` points. -/
def IsOuterInnerTrajectory {d : ℕ} {xl xu : EuclideanSpace ℝ (Fin d)}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ ξ κ : ℕ → ℝ)
    (traj : BORunTrajectory d xl xu) : Prop :=
  ∀ t : ℕ, t < traj.numIter →
    let k := traj.numInit + t
    let xs : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦ traj.points i.1
    let y : Fin k → ℝ := fun i ↦ f (traj.points i.1)
    IsInnerAcquisitionMinimizer (gpPosteriorMean (ξ t) xs y)
      (gpPosteriorStd (σ t) (ξ t) xs) (κ t) xl xu (traj.points k)

/-- Monotonicity of `bestObservedValue`: the running best objective value is non-increasing along
any trajectory (`1 ≤ t₁ ≤ t₂`). -/
theorem bestObservedValue_antitone {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) {t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    bestObservedValue f x (lt_of_lt_of_le ht₁ hle) ≤ bestObservedValue f x ht₁ := by
  rw [bestObservedValue_def, bestObservedValue_def, Finset.le_inf'_iff]
  intro k hk
  exact Finset.inf'_le _ (Finset.range_mono hle hk)

/-- Non-increase of `simpleRegret` of the running best value whenever `fStar` lower-bounds
every evaluated point. -/
theorem simpleRegret_bestObservedValue_antitone {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) {fStar : ℝ} {t₁ t₂ : ℕ}
    (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂)
    (hmin : ∀ k < t₂, fStar ≤ f (x k)) :
    simpleRegret fStar (bestObservedValue f x (lt_of_lt_of_le ht₁ hle)) ≤
      simpleRegret fStar (bestObservedValue f x ht₁) := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ hle
  have hb₁ : fStar ≤ bestObservedValue f x ht₁ := by
    rw [bestObservedValue_def, Finset.le_inf'_iff]
    intro k hk
    exact hmin k (lt_of_lt_of_le (Finset.mem_range.mp hk) hle)
  have hb₂ : fStar ≤ bestObservedValue f x ht₂ := by
    rw [bestObservedValue_def, Finset.le_inf'_iff]
    intro k hk
    exact hmin k (Finset.mem_range.mp hk)
  rw [simpleRegret_of_le hb₁, simpleRegret_of_le hb₂]
  linarith [bestObservedValue_antitone f x ht₁ hle]

private noncomputable def smoothBump1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -expNegInvGlue ((x 0 - 0.1) * (0.9 - x 0))

private lemma smoothBump1D_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothBump1D := by
  have hx0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  exact (expNegInvGlue.contDiff.comp ((hx0.sub contDiff_const).mul
    (contDiff_const.sub hx0))).neg

private lemma smoothBump1D_eq_zero_of_le {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ≤ 0.1) :
    smoothBump1D x = 0 := by
  rw [smoothBump1D, expNegInvGlue.zero_of_nonpos (by nlinarith), neg_zero]

private lemma smoothBump1D_eq_zero_of_ge {x : EuclideanSpace ℝ (Fin 1)} (hx : 0.9 ≤ x 0) :
    smoothBump1D x = 0 := by
  rw [smoothBump1D, expNegInvGlue.zero_of_nonpos (by nlinarith), neg_zero]

private lemma smoothBump1D_half_lt_zero :
    smoothBump1D (WithLp.toLp 2 ![0.5]) < 0 := by
  rw [smoothBump1D]
  have hval : (WithLp.toLp 2 ![0.5] : EuclideanSpace ℝ (Fin 1)) 0 = 0.5 := rfl
  rw [hval, neg_lt_zero]
  exact expNegInvGlue.pos_of_pos (by norm_num)

private lemma continuous_gpPosteriorStd_finTwo
    (σ ξ : ℝ) (xs : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    Continuous (gpPosteriorStd σ ξ xs) := by
  have hv : ∀ i : Fin 2, Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
      Real.maternCov 1 (5 / 2) ξ ‖xs i - x‖) := fun i ↦
    (Real.continuous_maternCov 1 (by norm_num) ξ).comp (continuous_const.sub continuous_id).norm
  have hdot : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
      dotProduct (fun i ↦ Real.maternCov 1 (5 / 2) ξ ‖xs i - x‖)
        ((maternFiveHalvesCorrMatrix ξ xs)⁻¹ *ᵥ
          fun i ↦ Real.maternCov 1 (5 / 2) ξ ‖xs i - x‖)) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    exact ((hv 0).mul ((continuous_const.mul (hv 0)).add (continuous_const.mul (hv 1)))).add
      ((hv 1).mul ((continuous_const.mul (hv 0)).add (continuous_const.mul (hv 1))))
  have heq : gpPosteriorStd σ ξ xs = fun x ↦ σ * Real.sqrt (1 -
      dotProduct (fun i ↦ Real.maternCov 1 (5 / 2) ξ ‖xs i - x‖)
        ((maternFiveHalvesCorrMatrix ξ xs)⁻¹ *ᵥ
          fun i ↦ Real.maternCov 1 (5 / 2) ξ ‖xs i - x‖)) := by
    ext x
    rw [gpPosteriorStd_def, ProbabilityTheory.simpleKrigingStd_def]
  rw [heq]
  exact continuous_const.mul (continuous_const.sub hdot).sqrt

/-- **Non-guarantee of outer global optimality under exact inner optimization (`L261`)**:
there exists a smooth (`C^∞`) objective `f : EuclideanSpace ℝ (Fin 1) → ℝ` on `[-1, 1]` and an
exact outer-inner BO trajectory (`IsOuterInnerTrajectory`) for any exploration weight `κ ≥ 0`
whose every inner step is a global LCB minimizer on `[-1, 1]`, yet its best observed value stays
strictly above the true global minimum on `[-1, 1]`. -/
theorem exists_exact_inner_minimizer_fails_outer_global (κ : ℝ) :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (xl xu : EuclideanSpace ℝ (Fin 1))
      (traj : BORunTrajectory 1 xl xu),
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      0 < traj.numIter ∧
      IsOuterInnerTrajectory f (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ κ) traj ∧
      ∃ xStar ∈ boxDomain xl xu, f xStar < traj.bestValue f := by
  let xl : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  let xu : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let xs0 : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ![WithLp.toLp 2 ![-1], WithLp.toLp 2 ![1]]
  let y0 : Fin 2 → ℝ := fun i ↦ smoothBump1D (xs0 i)
  have hy0 : y0 = 0 := by
    ext i
    fin_cases i
    · exact smoothBump1D_eq_zero_of_le (by norm_num [xs0])
    · exact smoothBump1D_eq_zero_of_ge (by norm_num [xs0])
  have hmean0 : ∀ x, gpPosteriorMean 1 xs0 y0 x = 0 := by
    intro x
    rw [gpPosteriorMean_def, hy0, ProbabilityTheory.simpleKrigingMean_def]
    simp
  let acq : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ lcbAcquisition (gpPosteriorMean 1 xs0 y0 x) κ (gpPosteriorStd 1 1 xs0 x)
  have hacq_cont : Continuous acq := by
    have heq : acq = fun x ↦ -κ * gpPosteriorStd 1 1 xs0 x := by
      ext x; simp [acq, hmean0 x, lcbAcquisition_def]
    rw [heq]
    exact continuous_const.mul (continuous_gpPosteriorStd_finTwo 1 1 xs0)
  have hne : (boxDomain xl xu).Nonempty :=
    ⟨WithLp.toLp 2 ![0], fun i ↦ by fin_cases i; norm_num [xl, xu]⟩
  obtain ⟨xMin, hxMin_mem, hxMin_min⟩ :=
    (isCompact_boxDomain xl xu).exists_isMinOn hne hacq_cont.continuousOn
  let xPick : EuclideanSpace ℝ (Fin 1) := if xMin 0 ≤ 0 then xMin else -xMin
  have hneg_mem : ∀ {z : EuclideanSpace ℝ (Fin 1)}, z ∈ boxDomain xl xu →
      -z ∈ boxDomain xl xu := by
    intro z hz i
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    have hzi := hz 0
    have hxl : xl 0 = -1 := rfl
    have hxu : xu 0 = 1 := rfl
    rw [hxl, hxu] at hzi ⊢
    rw [PiLp.neg_apply]
    constructor <;> linarith
  have hxPick_mem : xPick ∈ boxDomain xl xu := by
    dsimp only [xPick]
    split_ifs
    · exact hxMin_mem
    · exact hneg_mem hxMin_mem
  have hR_diag :
      (maternFiveHalvesCorrMatrix 1 xs0) 0 0 = (maternFiveHalvesCorrMatrix 1 xs0) 1 1 := by
    rw [maternFiveHalvesCorrMatrix_diag, maternFiveHalvesCorrMatrix_diag]
  have hR_off :
      (maternFiveHalvesCorrMatrix 1 xs0) 0 1 = (maternFiveHalvesCorrMatrix 1 xs0) 1 0 := by
    rw [maternFiveHalvesCorrMatrix_apply, maternFiveHalvesCorrMatrix_apply, norm_sub_rev]
  have hinv_diag :
      (maternFiveHalvesCorrMatrix 1 xs0)⁻¹ 0 0 = (maternFiveHalvesCorrMatrix 1 xs0)⁻¹ 1 1 := by
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hR_diag]
  have hinv_off :
      (maternFiveHalvesCorrMatrix 1 xs0)⁻¹ 0 1 = (maternFiveHalvesCorrMatrix 1 xs0)⁻¹ 1 0 := by
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hR_off]
  have hv_swap : ∀ (z : EuclideanSpace ℝ (Fin 1)),
      Real.maternCov 1 (5 / 2) 1 ‖xs0 0 - (-z)‖ = Real.maternCov 1 (5 / 2) 1 ‖xs0 1 - z‖ ∧
      Real.maternCov 1 (5 / 2) 1 ‖xs0 1 - (-z)‖ = Real.maternCov 1 (5 / 2) 1 ‖xs0 0 - z‖ := by
    intro z
    have h01 : xs0 0 - (-z) = -(xs0 1 - z) := by
      ext i; fin_cases i; simp [xs0]; ring
    have h10 : xs0 1 - (-z) = -(xs0 0 - z) := by
      ext i; fin_cases i; simp [xs0]; ring
    rw [h01, h10, norm_neg, norm_neg]
    exact ⟨rfl, rfl⟩
  have hstd_symm : ∀ z : EuclideanSpace ℝ (Fin 1),
      gpPosteriorStd 1 1 xs0 (-z) = gpPosteriorStd 1 1 xs0 z := by
    intro z
    rw [gpPosteriorStd_def, gpPosteriorStd_def, ProbabilityTheory.simpleKrigingStd_def,
      ProbabilityTheory.simpleKrigingStd_def]
    congr 2
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, (hv_swap z).1, (hv_swap z).2,
      hinv_diag, hinv_off]
    ring
  have hacq_symm : ∀ z : EuclideanSpace ℝ (Fin 1), acq (-z) = acq z := by
    intro z
    dsimp only [acq]
    rw [hmean0 (-z), hmean0 z, hstd_symm z]
  have hxPick_min : IsInnerAcquisitionMinimizer (gpPosteriorMean 1 xs0 y0)
      (gpPosteriorStd 1 1 xs0) κ xl xu xPick := by
    refine ⟨hxPick_mem, fun z hz ↦ ?_⟩
    have hpick_eq : acq xPick = acq xMin := by
      dsimp only [xPick]
      split_ifs
      · rfl
      · exact hacq_symm xMin
    change acq xPick ≤ acq z
    rw [hpick_eq]
    exact hxMin_min hz
  let pts : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦
    if k = 0 then xs0 0 else if k = 1 then xs0 1 else xPick
  have hpts_mem : ∀ k, k < 2 + 1 → pts k ∈ boxDomain xl xu := by
    intro k _
    rcases k with _ | _ | _
    · intro i; fin_cases i; norm_num [pts, xs0, xl, xu]
    · intro i; fin_cases i; norm_num [pts, xs0, xl, xu]
    · simp only [pts, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.succ_inj]
      exact hxPick_mem
  let traj : BORunTrajectory 1 xl xu :=
    { numInit := 2
      numInit_pos := by norm_num
      numIter := 1
      points := pts
      mem_box := hpts_mem }
  refine ⟨smoothBump1D, xl, xu, traj, smoothBump1D_contDiff, by norm_num [traj], ?_, ?_⟩
  · intro t ht
    have ht0 : t = 0 := Nat.lt_one_iff.mp ht
    subst ht0
    have hxs : (fun i : Fin (traj.numInit + 0) ↦ traj.points i.1) = xs0 := by
      ext i j; fin_cases i <;> rfl
    have hy : (fun i : Fin (traj.numInit + 0) ↦ smoothBump1D (traj.points i.1)) = y0 := by
      ext i; fin_cases i <;> rfl
    have hpt : traj.points (traj.numInit + 0) = xPick := rfl
    dsimp only
    rw [hxs, hy, hpt]
    exact hxPick_min
  · refine ⟨WithLp.toLp 2 ![0.5], fun i ↦ by fin_cases i; norm_num [xl, xu], ?_⟩
    have hxPick_le : xPick 0 ≤ 0 := by
      dsimp only [xPick]
      split_ifs with h
      · exact h
      · simp only [PiLp.neg_apply]; linarith
    have hbest_eq : traj.bestValue smoothBump1D = 0 := by
      rw [BORunTrajectory.bestValue_def, bestObservedValue_def]
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le (fun k ↦ smoothBump1D (traj.points k))
          (Finset.mem_range.mpr (Nat.zero_lt_succ _))).trans
          (le_of_eq (smoothBump1D_eq_zero_of_le (by norm_num [traj, pts, xs0])))
      · rw [Finset.le_inf'_iff]
        intro k hk
        have hklt : k < 3 := by simpa [traj] using Finset.mem_range.mp hk
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · exact le_of_eq (smoothBump1D_eq_zero_of_le (by norm_num [traj, pts, xs0])).symm
        · exact le_of_eq (smoothBump1D_eq_zero_of_ge (by norm_num [traj, pts, xs0])).symm
        · exact le_of_eq (smoothBump1D_eq_zero_of_le (by
            simpa [traj, pts] using le_trans hxPick_le (by norm_num))).symm
    rw [hbest_eq]
    exact smoothBump1D_half_lt_zero

/-! ### 3. Srinivas et al. (2012) Schedule Endpoints (`L535`) -/

private lemma log_two_pow24_bounds :
    (16.61 : ℝ) < Real.log (5 * 10 ^ 6 * Real.pi ^ 2 / 3) ∧
      Real.log (5 * 10 ^ 6 * Real.pi ^ 2 / 3) < (16.64 : ℝ) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have harg_lo : (16448000 : ℝ) < 5 * 10 ^ 6 * Real.pi ^ 2 / 3 := by nlinarith
  have harg_hi : 5 * 10 ^ 6 * Real.pi ^ 2 / 3 < (16777216 : ℝ) := by nlinarith
  have hpow : (16777216 : ℝ) = (2 : ℝ) ^ 24 := by norm_num
  have hlog_hi : Real.log (5 * 10 ^ 6 * Real.pi ^ 2 / 3) < 24 * Real.log 2 := by
    calc Real.log (5 * 10 ^ 6 * Real.pi ^ 2 / 3)
        < Real.log ((2 : ℝ) ^ 24) :=
          Real.log_lt_log (by positivity) (hpow ▸ harg_hi)
      _ = 24 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hsplit : Real.log (16448000 : ℝ) =
      24 * Real.log 2 + Real.log (16448000 / 16777216 : ℝ) := by
    have hmul : (16448000 : ℝ) = (2 : ℝ) ^ 24 * (16448000 / 16777216 : ℝ) := by norm_num
    rw [hmul, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hfrac_lo : -(0.021 : ℝ) < Real.log (16448000 / 16777216 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16777216 / 16448000)
    have hinv : Real.log (16777216 / 16448000 : ℝ) =
        -Real.log (16448000 / 16777216 : ℝ) := by
      rw [show (16777216 / 16448000 : ℝ) = (16448000 / 16777216 : ℝ)⁻¹ by norm_num,
        Real.log_inv]
    linarith
  have hlog_lo : (16.61 : ℝ) < Real.log (5 * 10 ^ 6 * Real.pi ^ 2 / 3) := by
    have hlt := Real.log_lt_log (by norm_num) harg_lo
    linarith [hsplit, hfrac_lo, Real.log_two_gt_d9]
  exact ⟨hlog_lo, lt_trans hlog_hi (by linarith [Real.log_two_lt_d9])⟩

/-- Verified bounds `2.57 < srinivasKappa 1000000 0.1 1 < 2.59` (matching the reported rounded
value `κ_{1,S} ≈ 2.6` at `L535`). -/
theorem srinivasKappa_one_bounds :
    (2.57 : ℝ) < srinivasKappa 1000000 0.1 1 ∧ srinivasKappa 1000000 0.1 1 < (2.59 : ℝ) := by
  rw [srinivasKappa_def]
  have harg :
      ((1000000 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / (6 * (0.1 : ℝ)) =
        5 * 10 ^ 6 * Real.pi ^ 2 / 3 := by
    ring
  rw [harg]
  have hb := log_two_pow24_bounds
  have h5_lo : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.236)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5_hi : Real.sqrt 5 < (2.237 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.237)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnum_lo : (5.76 : ℝ) < Real.sqrt (2 * Real.log (5 * 10 ^ 6 * Real.pi ^ 2 / 3)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5.76)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [hb.1])
  have hnum_hi : Real.sqrt (2 * Real.log (5 * 10 ^ 6 * Real.pi ^ 2 / 3)) < (5.77 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5.77)]
    exact Real.sqrt_lt_sqrt (by linarith [hb.1]) (by linarith [hb.2])
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- Verified bounds `3.05 < srinivasKappa 1000000 0.1 30 < 3.08` (matching the reported rounded
value `κ_{30,S} ≈ 3.1` at `L535`). -/
theorem srinivasKappa_thirty_bounds :
    (3.05 : ℝ) < srinivasKappa 1000000 0.1 30 ∧
      srinivasKappa 1000000 0.1 30 < (3.08 : ℝ) := by
  rw [srinivasKappa_def]
  have harg :
      ((1000000 : ℕ) : ℝ) * ((30 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / (6 * (0.1 : ℝ)) =
        (5 * 10 ^ 6 * Real.pi ^ 2 / 3) * 900 := by
    ring
  have hlog_mul : Real.log ((5 * 10 ^ 6 * Real.pi ^ 2 / 3) * 900) =
      Real.log (5 * 10 ^ 6 * Real.pi ^ 2 / 3) + Real.log 900 :=
    Real.log_mul (by positivity) (by norm_num)
  have h900_split : Real.log (900 : ℝ) = 10 * Real.log 2 + Real.log (225 / 256 : ℝ) := by
    have h900 : (900 : ℝ) = (2 : ℝ) ^ 10 * (225 / 256 : ℝ) := by norm_num
    rw [h900, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hfrac_hi : Real.log (225 / 256 : ℝ) ≤ -31 / 256 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 225 / 256)
    linarith
  have hfrac_lo : -31 / 225 ≤ Real.log (225 / 256 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 256 / 225)
    have hinv : Real.log (256 / 225 : ℝ) = -Real.log (225 / 256 : ℝ) := by
      rw [show (256 / 225 : ℝ) = (225 / 256 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have h900_lo : (6.79 : ℝ) < Real.log 900 := by
    linarith [h900_split, hfrac_lo, Real.log_two_gt_d9]
  have h900_hi : Real.log 900 < (6.82 : ℝ) := by
    linarith [h900_split, hfrac_hi, Real.log_two_lt_d9]
  have hb := log_two_pow24_bounds
  rw [harg, hlog_mul]
  have h5_lo : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.236)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5_hi : Real.sqrt 5 < (2.237 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.237)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnum_lo : (6.84 : ℝ) <
      Real.sqrt (2 * (Real.log (5 * 10 ^ 6 * Real.pi ^ 2 / 3) + Real.log 900)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6.84)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [hb.1, h900_lo])
  have hnum_hi :
      Real.sqrt (2 * (Real.log (5 * 10 ^ 6 * Real.pi ^ 2 / 3) + Real.log 900)) < (6.86 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6.86)]
    exact Real.sqrt_lt_sqrt (by linarith [hb.1, h900_lo]) (by linarith [hb.2, h900_hi])
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-! ### 4. Hierarchical Statistical Design (`sec:approach`) and Empirical Proportions -/

/-- Dataset-level conditional convergence probability $p^s_{dat} = \mathbb{E}[Y \mid dat]$
(`sec:approach`, `L336`). -/
noncomputable def condConvergenceProb {Ω Δ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Δ] (P : Measure Ω) (dat : Ω → Δ) (Y : Ω → ℝ) : Ω → ℝ :=
  P[Y | MeasurableSpace.comap dat inferInstance]

/-- **Tower-law marginal probability (`L338`)**: $p^s = \mathbb{E}[Y] = \mathbb{E}[p^s_{dat}]$. -/
theorem integral_condConvergenceProb {Ω Δ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Δ] {P : Measure Ω} [IsProbabilityMeasure P] (dat : Ω → Δ)
    (hdat : Measurable dat) (Y : Ω → ℝ) :
    ∫ ω, condConvergenceProb P dat Y ω ∂P = ∫ ω, Y ω ∂P :=
  MeasureTheory.integral_condExp hdat.comap_le

/-- **Deterministic solver `0/1` reproducibility (`L319`--`L320`, `L337`)**: when a deterministic
solver's convergence outcome depends measurably on the initial dataset alone (`Y = g ∘ dat` with
`0/1`-valued `g`), its conditional probability $p^{\mathrm{MAiNGO}}_{dat}$ equals `g (dat ω)`
almost everywhere and takes values strictly in `{0, 1}`. -/
theorem deterministic_condConvergenceProb_zero_one {Ω Δ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Δ] {P : Measure Ω} [IsProbabilityMeasure P] (dat : Ω → Δ)
    (hdat : Measurable dat) (g : Δ → ℝ) (hg_meas : Measurable g)
    (hg_bin : ∀ d, g d = 0 ∨ g d = 1) :
    (condConvergenceProb P dat (fun ω ↦ g (dat ω)) = fun ω ↦ g (dat ω)) ∧
      ∀ ω, condConvergenceProb P dat (fun ω' ↦ g (dat ω')) ω = 0 ∨
        condConvergenceProb P dat (fun ω' ↦ g (dat ω')) ω = 1 := by
  have hsm : StronglyMeasurable[MeasurableSpace.comap dat inferInstance]
      (fun ω ↦ g (dat ω)) :=
    (hg_meas.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hint : Integrable (fun ω ↦ g (dat ω)) P := by
    refine (integrable_const (1 : ℝ)).mono' ((hg_meas.comp hdat).aestronglyMeasurable)
      (ae_of_all P fun ω ↦ ?_)
    rcases hg_bin (dat ω) with h | h <;> simp [h]
  have hce : condConvergenceProb P dat (fun ω ↦ g (dat ω)) = fun ω ↦ g (dat ω) :=
    MeasureTheory.condExp_of_stronglyMeasurable hdat.comap_le hsm hint
  refine ⟨hce, fun ω ↦ ?_⟩
  rw [hce]
  exact hg_bin (dat ω)

/-- Exact equivalence between the joint empirical convergence proportion across all `(d, r)` in
`ds × Fin R` and the dataset-subset empirical proportion `subsetEmpiricalProb` (`L748`). -/
theorem jointEmpiricalProb_eq_subsetEmpiricalProb {d : ℕ} {xl xu : EuclideanSpace ℝ (Fin d)}
    {S I : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar ε : ℝ)
    (traj : S → I → ℕ → BORunTrajectory d xl xu) (s : S) (ds : Finset I) (R : ℕ) :
    ((ds.card * R : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ ds, ∑ r ∈ Finset.range R, (traj s i r).convergesNearGlobal f fStar ε =
      subsetEmpiricalProb
        (fun s' i ↦ (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R, (traj s' i r).convergesNearGlobal f fStar ε)
        s ds := by
  rw [subsetEmpiricalProb_def, ← Finset.mul_sum, div_eq_inv_mul]
  have hmul : ((ds.card * R : ℕ) : ℝ)⁻¹ = (ds.card : ℝ)⁻¹ * (R : ℝ)⁻¹ := by
    push_cast
    rw [mul_inv, mul_comm]
  rw [hmul, mul_assoc]

end Papers.arxiv_2503_03625
