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

public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.Analysis.SpecialFunctions.MaternHalfInteger
public import PaperLib.Statistics.GaussianProcess.Calibration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.PositiveDefinite.AddGroup

/-!
# Core Definitions for Bayesian Optimization with GPs and Termination Criteria

This module formalizes the foundational objects of Bayesian Optimization (BO) with zero-mean
Matérn ($\nu = 5/2$) Gaussian Process (GP) surrogates, the Lower Confidence Bound (LCB)
acquisition function, dynamic exploration schedules, box-constrained inner/outer optimization
problems, termination criteria, simple regret, and the `case study / experiment / run`
statistical framework from `main_arXiv.tex`.

## Main declarations

- `Papers.arxiv_2503_03625.SolverKind`: inner solver classes (`ils`, `ims`, `maingo`).
- `Papers.arxiv_2503_03625.maternFiveHalvesKernel`,
  `Papers.arxiv_2503_03625.maternFiveHalvesCovMatrix`,
  `Papers.arxiv_2503_03625.ZeroMeanMaternGP`: zero-mean Matérn ($\nu = 5/2$) kernel,
  Gram covariance matrix, and mean-covariance GP surrogate built directly on
  `Real.maternCov`, `Real.maternCorrelation`, and `ProbabilityTheory.IsMeanCovGaussianProcess`.
- `Papers.arxiv_2503_03625.gpPosteriorMean`, `Papers.arxiv_2503_03625.gpPosteriorVar`,
  `Papers.arxiv_2503_03625.gpPosteriorStd`: zero-mean simple-kriging posterior mean,
  predictive variance, and standard deviation built on `ProbabilityTheory.simpleKrigingMean`,
  `ProbabilityTheory.simpleKrigingVar`, and `ProbabilityTheory.simpleKrigingStd`.
- `Papers.arxiv_2503_03625.lcbAcquisition`, `Papers.arxiv_2503_03625.srinivasKappa`,
  `Papers.arxiv_2503_03625.kandasamyKappa`: LCB acquisition function `μ - κ * σ` and the
  Srinivas et al. (2012) and Kandasamy et al. (2015) exploration schedules.
- `Papers.arxiv_2503_03625.boxDomain`, `Papers.arxiv_2503_03625.IsOuterMinimizer`,
  `Papers.arxiv_2503_03625.IsInnerAcquisitionMinimizer`, `Papers.arxiv_2503_03625.simpleRegret`:
  box-constrained outer/inner problems and simple regret.
- `Papers.arxiv_2503_03625.TerminationTolerances`,
  `Papers.arxiv_2503_03625.minCandidateDist`, `Papers.arxiv_2503_03625.bestObservedValue`,
  `Papers.arxiv_2503_03625.SatisfiesTC1`, `Papers.arxiv_2503_03625.SatisfiesTC21`,
  `Papers.arxiv_2503_03625.SatisfiesTC22Paper`, `Papers.arxiv_2503_03625.SatisfiesTC22`,
  `Papers.arxiv_2503_03625.SatisfiesTerminationPaper`,
  `Papers.arxiv_2503_03625.SatisfiesTermination`: termination criterion (`TC-1`, `TC-2.1`,
  `TC-2.2`, both verbatim and with repaired `|f^{*,t-1}|`).
- `Papers.arxiv_2503_03625.BORunTrajectory`,
  `Papers.arxiv_2503_03625.BORunTrajectory.convergesNearGlobal`: outer BO loop trajectory
  and run convergence indicator framework (`sec:approach`).

## Source correspondence

Compiled source `main_arXiv.tex` (`arXiv:2503.03625`):
- `\label{sec:problem_formulation}` & `\label{alg:bayes_opt}`: GP prior/posterior,
  outer/inner optimization problems, box constraints `[\boldsymbol{x}^l, \boldsymbol{x}^u]`,
  and BO trajectory loop.
- `\label{sec:approach}`: hierarchical `case study / experiment / run` design and indicator
  variables $y^s_{dat,r}$, $p^s_{dat}$, $p^s$.
- `\label{sec:acquisition_functions}` (`\eqref{eq:lcb}`): `lcbAcquisition`.
- `\label{sec:optimizers}`: `SolverKind` (`ils`, `ims`, `maingo`).
- `\label{sec:bo_termination_critereon}` (`\eqref{eq:termination_critereon}`, `\ref{eq:TC-1}`,
  `\ref{eq:TC-2.1}`, `\ref{eq:TC-2.2}`): `TerminationTolerances`, `SatisfiesTC1`,
  `SatisfiesTC21`, `SatisfiesTC22Paper`, `SatisfiesTC22`, `SatisfiesTermination`,
  `simpleRegret`.
- `\label{sec:muller_brown_potential}` (`\eqref{eq:kappa_t_Srinivas_2012}`,
  `\eqref{eq:kappa_t_Kandasamy_2015}`): `srinivasKappa`, `kandasamyKappa`.

## Formalization Notes

See `README.md#formalization-notes` and `Counterexamples.lean` regarding the missing
absolute value on `f^{*,t-1}` in `\ref{eq:TC-2.2}` and the mismatch between
`\eqref{eq:kappa_t_Kandasamy_2015}` and the prose numerical values reported for `D = 2`.
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2503_03625

/-! ### 1. Solver Classes and Zero-Mean Matérn ($\nu = 5/2$) Gaussian Process Surrogate -/

/-- Three representative inner-problem solver classes compared in the paper:
Informed Local Search (`ils`), Informed Multi-Start (`ims`), and deterministic global
optimization via MAiNGO (`maingo`). -/
inductive SolverKind : Type
  | ils
  | ims
  | maingo
  deriving DecidableEq, Repr

/-- Number of inner-solver runs per experiment used in the baseline statistical design
(MAiNGO uses $1$ deterministic run per dataset; ILS and IMS use $31$ stochastic runs). -/
def SolverKind.baselineRuns : SolverKind → ℕ
  | .ils => 31
  | .ims => 31
  | .maingo => 1

/-- Unfolding lemma for `SolverKind.baselineRuns`. -/
lemma SolverKind.baselineRuns_def (s : SolverKind) :
    s.baselineRuns = match s with | .ils => 31 | .ims => 31 | .maingo => 1 := by
  cases s <;> rfl

/-- Evaluation of `SolverKind.baselineRuns` for ILS. -/
@[simp]
lemma SolverKind.baselineRuns_ils : SolverKind.ils.baselineRuns = 31 := rfl

/-- Evaluation of `SolverKind.baselineRuns` for IMS. -/
@[simp]
lemma SolverKind.baselineRuns_ims : SolverKind.ims.baselineRuns = 31 := rfl

/-- Evaluation of `SolverKind.baselineRuns` for MAiNGO. -/
@[simp]
lemma SolverKind.baselineRuns_maingo : SolverKind.maingo.baselineRuns = 1 := rfl

/-- Isotropic Matérn ($\nu = 5/2$) covariance kernel on `EuclideanSpace ℝ (Fin d)` with signal
variance `σSq` and positive lengthscale `ξ`, wrapped directly around `Real.maternCov`. -/
noncomputable def maternFiveHalvesKernel {d : ℕ} (σSq ξ : ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.maternCov σSq (5 / 2) ξ ‖x - x'‖

/-- Unfolding lemma for `maternFiveHalvesKernel`. -/
lemma maternFiveHalvesKernel_def {d : ℕ} (σSq ξ : ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    maternFiveHalvesKernel σSq ξ x x' = Real.maternCov σSq (5 / 2) ξ ‖x - x'‖ := by
  rfl

/-- Explicit closed-form formula for `maternFiveHalvesKernel` when `0 < ξ`. -/
theorem maternFiveHalvesKernel_eq {d : ℕ} (σSq : ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    maternFiveHalvesKernel σSq ξ x x' =
      σSq * Real.exp (-(√5 * ‖x - x'‖ / ξ)) *
        (1 + √5 * ‖x - x'‖ / ξ + 5 * ‖x - x'‖ ^ 2 / (3 * ξ ^ 2)) :=
  Real.maternCov_five_halves σSq hξ (norm_nonneg (x - x'))

/-- Diagonal value of `maternFiveHalvesKernel` equals the signal variance `σSq`. -/
@[simp]
theorem maternFiveHalvesKernel_self {d : ℕ} (σSq ξ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    maternFiveHalvesKernel σSq ξ x x = σSq := by
  simp [maternFiveHalvesKernel_def, Real.maternCov_zero]

/-- Symmetry of `maternFiveHalvesKernel`. -/
theorem maternFiveHalvesKernel_symm {d : ℕ} (σSq ξ : ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    maternFiveHalvesKernel σSq ξ x x' = maternFiveHalvesKernel σSq ξ x' x := by
  simp [maternFiveHalvesKernel_def, norm_sub_rev]

/-- Nonnegativity of `maternFiveHalvesKernel` when `0 ≤ σSq`. -/
theorem maternFiveHalvesKernel_nonneg {d : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq) (ξ : ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    0 ≤ maternFiveHalvesKernel σSq ξ x x' :=
  Real.maternCov_nonneg hσ (by norm_num) ξ ‖x - x'‖

/-- Upper bound `maternFiveHalvesKernel σSq ξ x x' ≤ σSq` when `0 ≤ σSq`. -/
theorem maternFiveHalvesKernel_le {d : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq) (ξ : ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    maternFiveHalvesKernel σSq ξ x x' ≤ σSq :=
  Real.maternCov_le hσ (by norm_num) ξ ‖x - x'‖

/-- Normalized Matérn ($\nu = 5/2$) correlation matrix on observed points
`xs : n → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def maternFiveHalvesCorrMatrix {d : ℕ} {n : Type*} (ξ : ℝ)
    (xs : n → EuclideanSpace ℝ (Fin d)) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ Real.maternCov 1 (5 / 2) ξ ‖xs i - xs j‖

/-- Unfolding lemma for `maternFiveHalvesCorrMatrix`. -/
lemma maternFiveHalvesCorrMatrix_def {d : ℕ} {n : Type*} (ξ : ℝ)
    (xs : n → EuclideanSpace ℝ (Fin d)) :
    maternFiveHalvesCorrMatrix ξ xs =
      Matrix.of fun i j ↦ Real.maternCov 1 (5 / 2) ξ ‖xs i - xs j‖ := by
  rfl

/-- Entrywise evaluation of `maternFiveHalvesCorrMatrix`. -/
@[simp]
lemma maternFiveHalvesCorrMatrix_apply {d : ℕ} {n : Type*} (ξ : ℝ)
    (xs : n → EuclideanSpace ℝ (Fin d)) (i j : n) :
    maternFiveHalvesCorrMatrix ξ xs i j = Real.maternCov 1 (5 / 2) ξ ‖xs i - xs j‖ := by
  rfl

/-- Diagonal entries of `maternFiveHalvesCorrMatrix` equal `1`. -/
theorem maternFiveHalvesCorrMatrix_diag {d : ℕ} {n : Type*} (ξ : ℝ)
    (xs : n → EuclideanSpace ℝ (Fin d)) (i : n) :
    maternFiveHalvesCorrMatrix ξ xs i i = 1 := by
  simp [maternFiveHalvesCorrMatrix_apply, Real.maternCov_zero]

/-- Symmetry of `maternFiveHalvesCorrMatrix`. -/
theorem maternFiveHalvesCorrMatrix_isSymm {d : ℕ} {n : Type*} (ξ : ℝ)
    (xs : n → EuclideanSpace ℝ (Fin d)) :
    (maternFiveHalvesCorrMatrix ξ xs).IsSymm := by
  ext i j
  simp [maternFiveHalvesCorrMatrix_apply, norm_sub_rev]

/-- Covariance kernel matrix `Matrix.of fun i j ↦ maternFiveHalvesKernel σSq ξ (xs i) (xs j)`. -/
noncomputable def maternFiveHalvesCovMatrix {d : ℕ} {n : Type*} (σSq ξ : ℝ)
    (xs : n → EuclideanSpace ℝ (Fin d)) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ maternFiveHalvesKernel σSq ξ (xs i) (xs j)

/-- Unfolding lemma for `maternFiveHalvesCovMatrix`. -/
lemma maternFiveHalvesCovMatrix_def {d : ℕ} {n : Type*} (σSq ξ : ℝ)
    (xs : n → EuclideanSpace ℝ (Fin d)) :
    maternFiveHalvesCovMatrix σSq ξ xs =
      Matrix.of fun i j ↦ maternFiveHalvesKernel σSq ξ (xs i) (xs j) := by
  rfl

/-- `maternFiveHalvesCovMatrix` equals `σSq • maternFiveHalvesCorrMatrix ξ xs`. -/
theorem maternFiveHalvesCovMatrix_eq_smul {d : ℕ} {n : Type*} (σSq ξ : ℝ)
    (xs : n → EuclideanSpace ℝ (Fin d)) :
    maternFiveHalvesCovMatrix σSq ξ xs = σSq • maternFiveHalvesCorrMatrix ξ xs := by
  ext i j
  simp [maternFiveHalvesCovMatrix, maternFiveHalvesCorrMatrix_apply,
    maternFiveHalvesKernel_def, Real.maternCov_def]

/-- Predicate asserting that `X` is a zero-mean Matérn ($\nu = 5/2$) Gaussian process on
`EuclideanSpace ℝ (Fin d)` under `P`, built directly on
`ProbabilityTheory.IsMeanCovGaussianProcess`. -/
def ZeroMeanMaternGP {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (σSq ξ : ℝ) (P : Measure Ω) : Prop :=
  ProbabilityTheory.IsMeanCovGaussianProcess X (fun _ ↦ 0)
    (maternFiveHalvesKernel σSq ξ) P

/-- Characterization of `ZeroMeanMaternGP`. -/
@[simp]
lemma zeroMeanMaternGP_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {σSq ξ : ℝ} {P : Measure Ω} :
    ZeroMeanMaternGP X σSq ξ P ↔
      ProbabilityTheory.IsGaussianProcess X P ∧ (∀ x, ∫ ω, X x ω ∂P = 0) ∧
        (∀ x x', cov[X x, X x'; P] = maternFiveHalvesKernel σSq ξ x x') :=
  ProbabilityTheory.isMeanCovGaussianProcess_iff

/-- Bridge showing that the Matérn ($\nu = 5/2$) correlation function `Real.maternCov 1 (5 / 2) ξ`
matches the radial kernel `Real.maternCorrelation (5 / 2) (√5 / ξ)` for `0 < ξ`. -/
theorem maternCov_five_halves_eq_maternCorrelation {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    (h : EuclideanSpace ℝ (Fin d)) :
    Real.maternCov 1 (5 / 2) ξ ‖h‖ =
      Real.maternCorrelation (5 / 2) (√5 / ξ) h := by
  by_cases hh : h = 0
  · subst hh
    simp [Real.maternCov_zero]
  · have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    rw [Real.maternCov_of_pos 1 (5 / 2) hξ hnorm_pos,
      Real.maternCorrelation_of_ne_zero (5 / 2) (√5 / ξ) hh]
    have hmul : √(2 * (5 / 2 : ℝ)) * (‖h‖ / ξ) = √5 / ξ * ‖h‖ := by
      have h5 : (2 * (5 / 2 : ℝ)) = 5 := by norm_num
      rw [h5]
      ring
    rw [hmul, one_mul]

/-- The Matérn ($\nu = 5/2$) covariance kernel `maternFiveHalvesKernel σSq ξ` induces positive
semidefinite Gram matrices whenever `0 ≤ σSq` and `0 < ξ`, via
`Real.isPositiveDefiniteSub_maternCorrelation`. -/
theorem posSemidef_maternFiveHalvesCovMatrix {d : ℕ} {n : Type*} [Finite n]
    {σSq ξ : ℝ} (hσ : 0 ≤ σSq) (hξ : 0 < ξ) (xs : n → EuclideanSpace ℝ (Fin d)) :
    (maternFiveHalvesCovMatrix σSq ξ xs).PosSemidef := by
  have _ := Fintype.ofFinite n
  have hpd := Real.isPositiveDefiniteSub_maternCorrelation (E := EuclideanSpace ℝ (Fin d))
    (ν := 5 / 2) (a := √5 / ξ) (by norm_num) (by positivity)
  have hpsd_corr : (maternFiveHalvesCorrMatrix ξ xs).PosSemidef := by
    rw [Matrix.PosSemidef]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j
      simp [maternFiveHalvesCorrMatrix_apply, norm_sub_rev]
    · have hnonneg := hpd.sum_nonneg (fun i ↦ (v i : ℂ)) xs
      have hsub : ∀ i j : n,
          (v i : ℂ) * starRingEnd ℂ (v j : ℂ) *
            (Real.maternCorrelation (5 / 2) (√5 / ξ) (xs i - xs j) : ℂ) =
            ((v i * maternFiveHalvesCorrMatrix ξ xs i j * v j : ℝ) : ℂ) := by
        intro i j
        rw [Complex.conj_ofReal, maternFiveHalvesCorrMatrix_apply,
          maternCov_five_halves_eq_maternCorrelation hξ]
        push_cast
        ring
      have hsum_cast :
          ∑ i : n, ∑ j : n, (v i : ℂ) * starRingEnd ℂ (v j : ℂ) *
              (Real.maternCorrelation (5 / 2) (√5 / ξ) (xs i - xs j) : ℂ) =
            ((∑ i : n, ∑ j : n, v i * maternFiveHalvesCorrMatrix ξ xs i j * v j : ℝ) : ℂ) := by
        simp_rw [hsub]
        push_cast
        rfl
      rw [hsum_cast] at hnonneg
      have hreal : 0 ≤ ∑ i : n, ∑ j : n, v i * maternFiveHalvesCorrMatrix ξ xs i j * v j := by
        exact_mod_cast hnonneg
      have hsum_eq :
          v.sum (fun i xi ↦ v.sum fun j xj ↦ star xi * maternFiveHalvesCorrMatrix ξ xs i j * xj) =
            ∑ i : n, ∑ j : n, v i * maternFiveHalvesCorrMatrix ξ xs i j * v j := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [star_trivial]
      rw [hsum_eq]
      exact hreal
  rw [maternFiveHalvesCovMatrix_eq_smul]
  rw [Matrix.PosSemidef]
  refine ⟨hpsd_corr.isHermitian.smul (IsSelfAdjoint.all σSq), fun v ↦ ?_⟩
  have hsum_smul :
      v.sum (fun i xi ↦ v.sum fun j xj ↦
          star xi * (σSq • maternFiveHalvesCorrMatrix ξ xs) i j * xj) =
        σSq * v.sum (fun i xi ↦ v.sum fun j xj ↦
          star xi * maternFiveHalvesCorrMatrix ξ xs i j * xj) := by
    rw [Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsum_smul]
  exact mul_nonneg hσ (hpsd_corr.2 v)

/-- `maternFiveHalvesKernel σSq ξ` is a valid covariance kernel in the sense of
`ProbabilityTheory.IsCovarianceKernel` whenever `0 ≤ σSq` and `0 < ξ`. -/
theorem isCovarianceKernel_maternFiveHalvesKernel {d : ℕ} {σSq ξ : ℝ}
    (hσ : 0 ≤ σSq) (hξ : 0 < ξ) :
    ProbabilityTheory.IsCovarianceKernel (maternFiveHalvesKernel (d := d) σSq ξ) := by
  rw [ProbabilityTheory.isCovarianceKernel_iff]
  intro I
  exact posSemidef_maternFiveHalvesCovMatrix hσ hξ (fun i : I ↦ (i : EuclideanSpace ℝ (Fin d)))

/-! ### 2. Zero-Mean Simple-Kriging GP Posterior and Marginal Log-Likelihood -/

section Posterior

variable {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

/-- Zero-mean GP posterior predictive mean at candidate `x` conditioned on observations `y` at
training locations `xs`, built directly on `ProbabilityTheory.simpleKrigingMean`. -/
noncomputable def gpPosteriorMean (ξ : ℝ) (xs : n → EuclideanSpace ℝ (Fin d))
    (y : n → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.simpleKrigingMean (maternFiveHalvesCorrMatrix ξ xs)
    (fun i ↦ Real.maternCov 1 (5 / 2) ξ ‖xs i - x‖) y 0

/-- Unfolding lemma for `gpPosteriorMean`. -/
lemma gpPosteriorMean_def (ξ : ℝ) (xs : n → EuclideanSpace ℝ (Fin d))
    (y : n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gpPosteriorMean ξ xs y x =
      ProbabilityTheory.simpleKrigingMean (maternFiveHalvesCorrMatrix ξ xs)
        (fun i ↦ Real.maternCov 1 (5 / 2) ξ ‖xs i - x‖) y 0 :=
  rfl

/-- Exact training-site interpolation of `gpPosteriorMean` when the correlation matrix is
nonsingular (`det ≠ 0`). -/
theorem gpPosteriorMean_eq_obs (ξ : ℝ) (xs : n → EuclideanSpace ℝ (Fin d))
    (hdet : (maternFiveHalvesCorrMatrix ξ xs).det ≠ 0) (y : n → ℝ) (i : n) :
    gpPosteriorMean ξ xs y (xs i) = y i := by
  rw [gpPosteriorMean_def]
  have hcol : (fun j : n ↦ Real.maternCov 1 (5 / 2) ξ ‖xs j - xs i‖) =
      fun j : n ↦ maternFiveHalvesCorrMatrix ξ xs j i := rfl
  rw [hcol]
  exact ProbabilityTheory.simpleKrigingMean_col_eq hdet y 0 i

/-- Zero-mean GP posterior predictive variance at candidate `x` conditioned on training locations
`xs`, built directly on `ProbabilityTheory.simpleKrigingVar`. -/
noncomputable def gpPosteriorVar (σSq ξ : ℝ) (xs : n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.simpleKrigingVar (maternFiveHalvesCorrMatrix ξ xs)
    (fun i ↦ Real.maternCov 1 (5 / 2) ξ ‖xs i - x‖) σSq

/-- Unfolding lemma for `gpPosteriorVar`. -/
lemma gpPosteriorVar_def (σSq ξ : ℝ) (xs : n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    gpPosteriorVar σSq ξ xs x =
      ProbabilityTheory.simpleKrigingVar (maternFiveHalvesCorrMatrix ξ xs)
        (fun i ↦ Real.maternCov 1 (5 / 2) ξ ‖xs i - x‖) σSq :=
  rfl

/-- Zero-mean GP posterior predictive standard deviation at candidate `x`, built directly on
`ProbabilityTheory.simpleKrigingStd`. -/
noncomputable def gpPosteriorStd (σ ξ : ℝ) (xs : n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.simpleKrigingStd (maternFiveHalvesCorrMatrix ξ xs)
    (fun i ↦ Real.maternCov 1 (5 / 2) ξ ‖xs i - x‖) σ

/-- Unfolding lemma for `gpPosteriorStd`. -/
lemma gpPosteriorStd_def (σ ξ : ℝ) (xs : n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    gpPosteriorStd σ ξ xs x =
      ProbabilityTheory.simpleKrigingStd (maternFiveHalvesCorrMatrix ξ xs)
        (fun i ↦ Real.maternCov 1 (5 / 2) ξ ‖xs i - x‖) σ :=
  rfl

/-- Nonnegativity of `gpPosteriorStd` when `0 ≤ σ`. -/
theorem gpPosteriorStd_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (ξ : ℝ)
    (xs : n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gpPosteriorStd σ ξ xs x := by
  rw [gpPosteriorStd_def, ProbabilityTheory.simpleKrigingStd_def]
  exact mul_nonneg hσ (Real.sqrt_nonneg _)

/-- Exact vanishing of posterior variance at every training site `xs i` under nonsingular
correlation matrix. -/
theorem gpPosteriorVar_eq_zero (σSq ξ : ℝ) (xs : n → EuclideanSpace ℝ (Fin d))
    (hdet : (maternFiveHalvesCorrMatrix ξ xs).det ≠ 0) (i : n) :
    gpPosteriorVar σSq ξ xs (xs i) = 0 := by
  rw [gpPosteriorVar_def]
  have hcol : (fun j : n ↦ Real.maternCov 1 (5 / 2) ξ ‖xs j - xs i‖) =
      fun j : n ↦ maternFiveHalvesCorrMatrix ξ xs j i := rfl
  rw [hcol]
  exact ProbabilityTheory.simpleKrigingVar_col_eq_zero
    hdet (maternFiveHalvesCorrMatrix_diag ξ xs i) σSq

/-- Exact vanishing of posterior standard deviation at every training site `xs i` under
nonsingular correlation matrix. -/
theorem gpPosteriorStd_eq_zero (σ ξ : ℝ) (xs : n → EuclideanSpace ℝ (Fin d))
    (hdet : (maternFiveHalvesCorrMatrix ξ xs).det ≠ 0) (i : n) :
    gpPosteriorStd σ ξ xs (xs i) = 0 := by
  rw [gpPosteriorStd_def]
  have hcol : (fun j : n ↦ Real.maternCov 1 (5 / 2) ξ ‖xs j - xs i‖) =
      fun j : n ↦ maternFiveHalvesCorrMatrix ξ xs j i := rfl
  rw [hcol]
  exact ProbabilityTheory.simpleKrigingStd_col_eq_zero
    hdet (maternFiveHalvesCorrMatrix_diag ξ xs i) σ

/-- Zero-mean GP negative marginal log-likelihood used for fitting Matérn ($\nu = 5/2$)
hyperparameters (`(σSq, ξ)`), built directly on `ProbabilityTheory.mvnNegLogLik`. -/
noncomputable def gpNegMarginalLogLik (σSq ξ : ℝ) (xs : n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ n) : ℝ :=
  ProbabilityTheory.mvnNegLogLik 0 (maternFiveHalvesCovMatrix σSq ξ xs) y

/-- Unfolding lemma for `gpNegMarginalLogLik`. -/
lemma gpNegMarginalLogLik_def (σSq ξ : ℝ) (xs : n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ n) :
    gpNegMarginalLogLik σSq ξ xs y =
      ProbabilityTheory.mvnNegLogLik 0 (maternFiveHalvesCovMatrix σSq ξ xs) y :=
  rfl

end Posterior

/-! ### 3. Lower Confidence Bound Acquisition Function and Exploration Schedules -/

/-- Lower Confidence Bound (`\eqref{eq:lcb}`) acquisition function
$\mathrm{LCB}(\mu, \kappa, \sigma) = \mu - \kappa \sigma$. -/
def lcbAcquisition (μ κ σ : ℝ) : ℝ :=
  μ - κ * σ

/-- Unfolding lemma for `lcbAcquisition`. -/
lemma lcbAcquisition_def (μ κ σ : ℝ) :
    lcbAcquisition μ κ σ = μ - κ * σ :=
  rfl

/-- At zero uncertainty `σ = 0`, LCB reduces to the posterior mean `μ`. -/
@[simp]
lemma lcbAcquisition_zero_std (μ κ : ℝ) :
    lcbAcquisition μ κ 0 = μ := by
  simp [lcbAcquisition]

/-- At zero exploration weight `κ = 0`, LCB reduces to pure exploitation `μ`. -/
@[simp]
lemma lcbAcquisition_zero_kappa (μ σ : ℝ) :
    lcbAcquisition μ 0 σ = μ := by
  simp [lcbAcquisition]

/-- For fixed `κ` and `σ ≥ 0`, `lcbAcquisition` is monotone in posterior mean `μ`. -/
theorem lcbAcquisition_mono_mean {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) (κ σ : ℝ) :
    lcbAcquisition μ₁ κ σ ≤ lcbAcquisition μ₂ κ σ := by
  simp only [lcbAcquisition]
  linarith

/-- For `σ ≥ 0`, increasing exploration weight `κ` decreases `lcbAcquisition`. -/
theorem lcbAcquisition_anti_kappa (μ : ℝ) {κ₁ κ₂ σ : ℝ} (hκ : κ₁ ≤ κ₂) (hσ : 0 ≤ σ) :
    lcbAcquisition μ κ₂ σ ≤ lcbAcquisition μ κ₁ σ := by
  simp only [lcbAcquisition]
  nlinarith

/-- Minimizing LCB (`\eqref{eq:lcb}`) is equivalent to maximizing negative LCB (`-LCB`). -/
theorem isMinOn_lcb_iff_isMaxOn_neg {X : Type*} (μ σ : X → ℝ) (κ : ℝ) (S : Set X) (x : X) :
    IsMinOn (fun z ↦ lcbAcquisition (μ z) κ (σ z)) S x ↔
      IsMaxOn (fun z ↦ -(lcbAcquisition (μ z) κ (σ z))) S x := by
  constructor
  · intro h y hy
    exact neg_le_neg (h hy)
  · intro h y hy
    exact neg_le_neg_iff.mp (h hy)

/-- Srinivas et al. (2012) unscaled schedule (`\eqref{eq:kappa_t_Srinivas_2012}`):
$\sqrt{2 \log(M t^2 \pi^2 / (6 \delta))}$. -/
noncomputable def srinivasKappaUnscaled (M : ℕ) (δ : ℝ) (t : ℕ) : ℝ :=
  Real.sqrt (2 * Real.log ((M : ℝ) * (t : ℝ) ^ 2 * Real.pi ^ 2 / (6 * δ)))

/-- Unfolding lemma for `srinivasKappaUnscaled`. -/
lemma srinivasKappaUnscaled_def (M : ℕ) (δ : ℝ) (t : ℕ) :
    srinivasKappaUnscaled M δ t =
      Real.sqrt (2 * Real.log ((M : ℝ) * (t : ℝ) ^ 2 * Real.pi ^ 2 / (6 * δ))) :=
  rfl

/-- Practical $\sqrt{5}$-scaled Srinivas et al. (2012) schedule used in the paper's experiments
(`\ref{eq:kappa_t_Srinivas_2012}`):
$\kappa_{t,S} = \frac{1}{\sqrt{5}} \sqrt{2 \log(M t^2 \pi^2 / (6 \delta))}$. -/
noncomputable def srinivasKappa (M : ℕ) (δ : ℝ) (t : ℕ) : ℝ :=
  srinivasKappaUnscaled M δ t / Real.sqrt 5

/-- Unfolding lemma for `srinivasKappa`. -/
lemma srinivasKappa_def (M : ℕ) (δ : ℝ) (t : ℕ) :
    srinivasKappa M δ t =
      Real.sqrt (2 * Real.log ((M : ℝ) * (t : ℝ) ^ 2 * Real.pi ^ 2 / (6 * δ))) / Real.sqrt 5 :=
  rfl

/-- Kandasamy et al. (2015) schedule (`\eqref{eq:kappa_t_Kandasamy_2015}`):
$\kappa_{t,K} = \sqrt{0.2 \, D \, \log(2t)}$. -/
noncomputable def kandasamyKappa (D t : ℕ) : ℝ :=
  Real.sqrt (0.2 * (D : ℝ) * Real.log (2 * (t : ℝ)))

/-- Unfolding lemma for `kandasamyKappa`. -/
lemma kandasamyKappa_def (D t : ℕ) :
    kandasamyKappa D t = Real.sqrt (0.2 * (D : ℝ) * Real.log (2 * (t : ℝ))) :=
  rfl

/-- Nonnegativity of `srinivasKappa` for all parameters. -/
theorem srinivasKappa_nonneg (M : ℕ) (δ : ℝ) (t : ℕ) : 0 ≤ srinivasKappa M δ t :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Nonnegativity of `kandasamyKappa` for all parameters. -/
theorem kandasamyKappa_nonneg (D t : ℕ) : 0 ≤ kandasamyKappa D t :=
  Real.sqrt_nonneg _

/-- Monotonicity of `kandasamyKappa D` in positive timesteps `1 ≤ t₁ ≤ t₂`. -/
theorem kandasamyKappa_mono (D : ℕ) {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    kandasamyKappa D t₁ ≤ kandasamyKappa D t₂ := by
  rw [kandasamyKappa_def, kandasamyKappa_def]
  apply Real.sqrt_le_sqrt
  have hD : 0 ≤ 0.2 * (D : ℝ) := by positivity
  apply mul_le_mul_of_nonneg_left _ hD
  exact Real.log_le_log (by positivity) (by gcongr)

/-- Monotonicity of `srinivasKappa M δ` in positive timesteps `1 ≤ t₁ ≤ t₂` when `0 < M` and
`0 < δ`. -/
theorem srinivasKappa_mono {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ)
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    srinivasKappa M δ t₁ ≤ srinivasKappa M δ t₂ := by
  rw [srinivasKappa_def, srinivasKappa_def]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg 5)
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have harg_pos : 0 < (M : ℝ) * (t₁ : ℝ) ^ 2 * Real.pi ^ 2 / (6 * δ) := by positivity
  refine Real.log_le_log harg_pos ?_
  gcongr

/-! ### 4. Box Domains, Outer/Inner Problems, Termination Criteria, and BO Trajectories -/

/-- Coordinate box domain $[\boldsymbol{x}^l, \boldsymbol{x}^u] \subseteq
\mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;d)$. -/
def boxDomain {d : ℕ} (xl xu : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, xl i ≤ x i ∧ x i ≤ xu i}

/-- Characterization of membership in `boxDomain`. -/
@[simp]
lemma mem_boxDomain_iff {d : ℕ} {xl xu x : EuclideanSpace ℝ (Fin d)} :
    x ∈ boxDomain xl xu ↔ ∀ i : Fin d, xl i ≤ x i ∧ x i ≤ xu i :=
  Iff.rfl

/-- `boxDomain xl xu` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_boxDomain {d : ℕ} (xl xu : EuclideanSpace ℝ (Fin d)) :
    IsClosed (boxDomain xl xu) := by
  have heq : boxDomain xl xu =
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | xl i ≤ x i} ∩
        {x : EuclideanSpace ℝ (Fin d) | x i ≤ xu i} := by
    ext x
    simp [boxDomain]
  rw [heq]
  refine isClosed_iInter fun i ↦ IsClosed.inter ?_ ?_
  · exact isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)
  · exact isClosed_le (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i) continuous_const

/-- `boxDomain xl xu` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_boxDomain {d : ℕ} (xl xu : EuclideanSpace ℝ (Fin d)) :
    IsCompact (boxDomain xl xu) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph
  have hset : boxDomain xl xu = e ⁻¹' Set.pi Set.univ (fun i ↦ Set.Icc (xl i) (xu i)) := by
    ext x
    simp [boxDomain, e, Pi.le_def, forall_and]
  rw [hset]
  exact e.isCompact_preimage.mpr (isCompact_univ_pi fun i ↦ isCompact_Icc)

/-- Outer optimization problem: minimizing black-box
objective `f` over box domain `boxDomain xl xu`. -/
def IsOuterMinimizer {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xl xu xStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  xStar ∈ boxDomain xl xu ∧ IsMinOn f (boxDomain xl xu) xStar

/-- Characterization of `IsOuterMinimizer`. -/
lemma isOuterMinimizer_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xl xu xStar : EuclideanSpace ℝ (Fin d)} :
    IsOuterMinimizer f xl xu xStar ↔
      xStar ∈ boxDomain xl xu ∧ ∀ x ∈ boxDomain xl xu, f xStar ≤ f x := by
  rfl

/-- Inner acquisition minimization problem: minimizing LCB
acquisition `x ↦ lcbAcquisition (μ x) κ (σ x)` over `boxDomain xl xu`. -/
def IsInnerAcquisitionMinimizer {d : ℕ} (μ σ : EuclideanSpace ℝ (Fin d) → ℝ) (κ : ℝ)
    (xl xu xNext : EuclideanSpace ℝ (Fin d)) : Prop :=
  xNext ∈ boxDomain xl xu ∧
    IsMinOn (fun x ↦ lcbAcquisition (μ x) κ (σ x)) (boxDomain xl xu) xNext

/-- Characterization of `IsInnerAcquisitionMinimizer`. -/
lemma isInnerAcquisitionMinimizer_iff {d : ℕ} {μ σ : EuclideanSpace ℝ (Fin d) → ℝ} {κ : ℝ}
    {xl xu xNext : EuclideanSpace ℝ (Fin d)} :
    IsInnerAcquisitionMinimizer μ σ κ xl xu xNext ↔
      xNext ∈ boxDomain xl xu ∧
        ∀ x ∈ boxDomain xl xu,
          lcbAcquisition (μ xNext) κ (σ xNext) ≤ lcbAcquisition (μ x) κ (σ x) := by
  rfl

/-- Simple regret at iterate objective value `fCurr` relative to global optimum `fStar`: `|fStar
- fCurr|`. -/
def simpleRegret (fStar fCurr : ℝ) : ℝ :=
  |fStar - fCurr|

/-- Unfolding lemma for `simpleRegret`. -/
lemma simpleRegret_def (fStar fCurr : ℝ) :
    simpleRegret fStar fCurr = |fStar - fCurr| := by
  rfl

/-- Nonnegativity of `simpleRegret`. -/
theorem simpleRegret_nonneg (fStar fCurr : ℝ) : 0 ≤ simpleRegret fStar fCurr :=
  abs_nonneg _

/-- Simple regret equals `fCurr - fStar` whenever `fStar ≤ fCurr`. -/
theorem simpleRegret_of_le {fStar fCurr : ℝ} (h : fStar ≤ fCurr) :
    simpleRegret fStar fCurr = fCurr - fStar := by
  rw [simpleRegret_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]

/-- Near-optimality condition `simpleRegret fStar fCurr < ε`. -/
def IsNearOptimal (fStar fCurr ε : ℝ) : Prop :=
  simpleRegret fStar fCurr < ε

/-- Unfolding lemma for `IsNearOptimal`. -/
lemma isNearOptimal_def (fStar fCurr ε : ℝ) :
    IsNearOptimal fStar fCurr ε = (simpleRegret fStar fCurr < ε) := by
  rfl

/-- Termination tolerances `(\varepsilon_{x,1}, \varepsilon_{x,2}, \varepsilon_{f,r},
\varepsilon_{f,a})` from `\eqref{eq:termination_critereon}` (`0 < εx1 < εx2`, `0 < εfr`,
`0 < εfa`). -/
structure TerminationTolerances : Type where
  /-- Inner proximity tolerance $\varepsilon_{x,1}$ in `TC-1`. -/
  εx1 : ℝ
  /-- Outer proximity tolerance $\varepsilon_{x,2}$ in `TC-2.1`. -/
  εx2 : ℝ
  /-- Relative objective tolerance $\varepsilon_{f,r}$ in `TC-2.2`. -/
  εfr : ℝ
  /-- Absolute objective tolerance $\varepsilon_{f,a}$ in `TC-2.2`. -/
  εfa : ℝ
  /-- Strict ordering $0 < \varepsilon_{x,1}$. -/
  εx1_pos : 0 < εx1
  /-- Strict ordering $\varepsilon_{x,1} < \varepsilon_{x,2}$. -/
  εx1_lt_εx2 : εx1 < εx2
  /-- Positivity $\varepsilon_{f,r} > 0$. -/
  εfr_pos : 0 < εfr
  /-- Positivity $\varepsilon_{f,a} > 0$. -/
  εfa_pos : 0 < εfa

/-- Minimum Euclidean distance from candidate `x t` to all prior candidates `x k` (`k < t`),
defined via `Finset.inf'` for `0 < t`. -/
noncomputable def minCandidateDist {d : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 0 < t) : ℝ :=
  (Finset.range t).inf' (Finset.nonempty_range_iff.mpr ht.ne') fun k ↦ ‖x t - x k‖

/-- Equivalence characterizing `minCandidateDist x ht < δ` as `∃ k < t, ‖x t - x k‖ < δ`. -/
theorem minCandidateDist_lt_iff {d : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 0 < t) (δ : ℝ) :
    minCandidateDist x ht < δ ↔ ∃ k ∈ Finset.range t, ‖x t - x k‖ < δ :=
  Finset.inf'_lt_iff (Finset.nonempty_range_iff.mpr ht.ne')

/-- Best-found objective value $f^{*,t-1} = \min_{k < t} f(x^k)$ up to step `t - 1`. -/
noncomputable def bestObservedValue {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 0 < t) : ℝ :=
  (Finset.range t).inf' (Finset.nonempty_range_iff.mpr ht.ne') fun k ↦ f (x k)

/-- Unfolding lemma for `bestObservedValue`. -/
lemma bestObservedValue_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 0 < t) :
    bestObservedValue f x ht =
      (Finset.range t).inf' (Finset.nonempty_range_iff.mpr ht.ne') fun k ↦ f (x k) := by
  rfl

/-- `bestObservedValue` is a lower bound on every prior observation `f (x k)` for `k < t`. -/
theorem bestObservedValue_le {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) {t k : ℕ} (ht : 0 < t) (hk : k < t) :
    bestObservedValue f x ht ≤ f (x k) :=
  Finset.inf'_le (fun j ↦ f (x j)) (Finset.mem_range.mpr hk)

/-- Proximity sub-criterion `TC-1` (`\ref{eq:TC-1}`):
$\min_{k < t} \|x^t - x^k\| < \varepsilon_{x,1}$. -/
def SatisfiesTC1 {d : ℕ} (tol : TerminationTolerances)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 0 < t) : Prop :=
  minCandidateDist x ht < tol.εx1

/-- Characterization of `SatisfiesTC1`. -/
@[simp]
lemma satisfiesTC1_iff {d : ℕ} {tol : TerminationTolerances}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ} {ht : 0 < t} :
    SatisfiesTC1 tol x ht ↔ minCandidateDist x ht < tol.εx1 := by
  rfl

/-- Proximity sub-criterion `TC-2.1` (`\ref{eq:TC-2.1}`):
$\min_{k < t} \|x^t - x^k\| < \varepsilon_{x,2}$. -/
def SatisfiesTC21 {d : ℕ} (tol : TerminationTolerances)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 0 < t) : Prop :=
  minCandidateDist x ht < tol.εx2

/-- Characterization of `SatisfiesTC21`. -/
@[simp]
lemma satisfiesTC21_iff {d : ℕ} {tol : TerminationTolerances}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ} {ht : 0 < t} :
    SatisfiesTC21 tol x ht ↔ minCandidateDist x ht < tol.εx2 := by
  rfl

/-- Verbatim objective tolerance sub-criterion `TC-2.2` from `\eqref{eq:termination_critereon}`
(L443): `|f^t - f^{*,t-1}| < ε_{f,r} * f^{*,t-1} ∨ |f^t - f^{*,t-1}| < ε_{f,a}` (missing
absolute value around `f^{*,t-1}`; see `README.md#formalization-notes` and
`Counterexamples.lean`). -/
def SatisfiesTC22Paper {d : ℕ} (tol : TerminationTolerances)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 0 < t) : Prop :=
  let ft := f (x t)
  let fBest := bestObservedValue f x ht
  |ft - fBest| < tol.εfr * fBest ∨ |ft - fBest| < tol.εfa

/-- Characterization of `SatisfiesTC22Paper`. -/
@[simp]
lemma satisfiesTC22Paper_iff {d : ℕ} {tol : TerminationTolerances}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {t : ℕ} {ht : 0 < t} :
    SatisfiesTC22Paper tol f x ht ↔
      |f (x t) - bestObservedValue f x ht| < tol.εfr * bestObservedValue f x ht ∨
        |f (x t) - bestObservedValue f x ht| < tol.εfa := by
  rfl

/-- Repaired objective tolerance sub-criterion `TC-2.2` using `|f^{*,t-1}|`:
`|f^t - f^{*,t-1}| < ε_{f,r} * |f^{*,t-1}| ∨ |f^t - f^{*,t-1}| < ε_{f,a}`. -/
def SatisfiesTC22 {d : ℕ} (tol : TerminationTolerances)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 0 < t) : Prop :=
  let ft := f (x t)
  let fBest := bestObservedValue f x ht
  |ft - fBest| < tol.εfr * |fBest| ∨ |ft - fBest| < tol.εfa

/-- Characterization of `SatisfiesTC22`. -/
@[simp]
lemma satisfiesTC22_iff {d : ℕ} {tol : TerminationTolerances}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {t : ℕ} {ht : 0 < t} :
    SatisfiesTC22 tol f x ht ↔
      |f (x t) - bestObservedValue f x ht| < tol.εfr * |bestObservedValue f x ht| ∨
        |f (x t) - bestObservedValue f x ht| < tol.εfa := by
  rfl

/-- Verbatim BO termination criterion `\eqref{eq:termination_critereon}`:
`TC-1 ∨ (TC-2.1 ∧ TC-2.2Paper)`. -/
def SatisfiesTerminationPaper {d : ℕ} (tol : TerminationTolerances)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 0 < t) : Prop :=
  SatisfiesTC1 tol x ht ∨ (SatisfiesTC21 tol x ht ∧ SatisfiesTC22Paper tol f x ht)

/-- Characterization of `SatisfiesTerminationPaper`. -/
@[simp]
lemma satisfiesTerminationPaper_iff {d : ℕ} {tol : TerminationTolerances}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {t : ℕ} {ht : 0 < t} :
    SatisfiesTerminationPaper tol f x ht ↔
      SatisfiesTC1 tol x ht ∨ (SatisfiesTC21 tol x ht ∧ SatisfiesTC22Paper tol f x ht) := by
  rfl

/-- Repaired BO termination criterion `\eqref{eq:termination_critereon}`:
`TC-1 ∨ (TC-2.1 ∧ TC-2.2)`. -/
def SatisfiesTermination {d : ℕ} (tol : TerminationTolerances)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 0 < t) : Prop :=
  SatisfiesTC1 tol x ht ∨ (SatisfiesTC21 tol x ht ∧ SatisfiesTC22 tol f x ht)

/-- Characterization of `SatisfiesTermination`. -/
@[simp]
lemma satisfiesTermination_iff {d : ℕ} {tol : TerminationTolerances}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {t : ℕ} {ht : 0 < t} :
    SatisfiesTermination tol f x ht ↔
      SatisfiesTC1 tol x ht ∨ (SatisfiesTC21 tol x ht ∧ SatisfiesTC22 tol f x ht) := by
  rfl

/-- Since `εx1 < εx2`, `TC-1` automatically implies `TC-2.1`. -/
theorem satisfiesTC21_of_satisfiesTC1 {d : ℕ} {tol : TerminationTolerances}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ} {ht : 0 < t}
    (h1 : SatisfiesTC1 tol x ht) : SatisfiesTC21 tol x ht :=
  lt_trans h1 tol.εx1_lt_εx2

/-- Whenever `0 ≤ f^{*,t-1}`, the verbatim paper criterion `SatisfiesTC22Paper` and the repaired
criterion `SatisfiesTC22` coincide. -/
theorem satisfiesTC22Paper_iff_of_nonneg {d : ℕ} (tol : TerminationTolerances)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 0 < t) (hnn : 0 ≤ bestObservedValue f x ht) :
    SatisfiesTC22Paper tol f x ht ↔ SatisfiesTC22 tol f x ht := by
  simp [SatisfiesTC22Paper, SatisfiesTC22, abs_of_nonneg hnn]

/-- A single BO trajectory starting from `N` initial samples in `boxDomain xl xu` and running
for `numIter` outer BO iterations (`alg:bayes_opt`), producing total points `N + numIter`. -/
structure BORunTrajectory (d : ℕ) (xl xu : EuclideanSpace ℝ (Fin d)) where
  /-- Number of initial design points $N$. -/
  numInit : ℕ
  /-- Nonempty initial dataset $N > 0$. -/
  numInit_pos : 0 < numInit
  /-- Number of outer BO iterations executed before stopping. -/
  numIter : ℕ
  /-- Sequence of visited points (indices `0 .. numInit - 1` are initial samples,
  and indices `numInit + t` are the BO candidates). -/
  points : ℕ → EuclideanSpace ℝ (Fin d)
  /-- All visited points lie inside the box constraint `[xl, xu]`. -/
  mem_box : ∀ k, k < numInit + numIter → points k ∈ boxDomain xl xu

/-- Positivity of total point count `traj.numInit + traj.numIter` on a BO trajectory. -/
theorem BORunTrajectory.totalPoints_pos {d : ℕ} {xl xu : EuclideanSpace ℝ (Fin d)}
    (traj : BORunTrajectory d xl xu) : 0 < traj.numInit + traj.numIter :=
  Nat.add_pos_left traj.numInit_pos traj.numIter

/-- Best objective value observed across all points of a BO trajectory `traj`. -/
noncomputable def BORunTrajectory.bestValue {d : ℕ} {xl xu : EuclideanSpace ℝ (Fin d)}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (traj : BORunTrajectory d xl xu) : ℝ :=
  bestObservedValue f traj.points traj.totalPoints_pos

/-- Unfolding lemma for `BORunTrajectory.bestValue`. -/
lemma BORunTrajectory.bestValue_def {d : ℕ} {xl xu : EuclideanSpace ℝ (Fin d)}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (traj : BORunTrajectory d xl xu) :
    traj.bestValue f = bestObservedValue f traj.points traj.totalPoints_pos := by
  rfl

/-- Binary indicator (`0` or `1`) of whether a BO trajectory converged to a globally near-optimal
solution within tolerance `ε` (`y^s_{dat,r}` in `sec:approach`). -/
noncomputable def BORunTrajectory.convergesNearGlobal {d : ℕ} {xl xu : EuclideanSpace ℝ (Fin d)}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar ε : ℝ)
    (traj : BORunTrajectory d xl xu) : ℝ := by
  classical
  exact if simpleRegret fStar (traj.bestValue f) < ε then 1 else 0

/-- `BORunTrajectory.convergesNearGlobal` takes values in `{0, 1}` (hence in `[0, 1]`). -/
theorem BORunTrajectory.convergesNearGlobal_mem_Icc {d : ℕ} {xl xu : EuclideanSpace ℝ (Fin d)}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar ε : ℝ)
    (traj : BORunTrajectory d xl xu) :
    traj.convergesNearGlobal f fStar ε ∈ Set.Icc (0 : ℝ) 1 := by
  unfold BORunTrajectory.convergesNearGlobal
  split_ifs <;> simp

end Papers.arxiv_2503_03625
