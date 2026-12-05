module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Giulia Bertaglia, Elisa Iacomini, and
Alex Viguerie, "Ensemble-Based Estimation of Alzheimer's Disease Incidence from Dynamic
Population Reconstructions", arXiv:2507.20179 (v1), https://arxiv.org/abs/2507.20179v1.
Original paper copyright (c) 2025 Giulia Bertaglia, Elisa Iacomini, and Alex Viguerie,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Probability.Filtering.KalmanRecursion

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.HasLawExists

/-!
# Perturbed-Observation Ensemble Kalman Inversion Algorithm

Formalization of the iterative perturbed-observation Ensemble Kalman Inversion (EKI) scheme used to
estimate discretized age- and time-dependent mortality hazard vectors $\boldsymbol{\mu}_i \in
\mathbb{R}^n$ from age-binned observed death counts $\mathbf{y}^{\mathrm{obs}} \in \mathbb{R}^m$
through nonlinear demographic forward operators $\mathcal{H} : \mathbb{R}^n \to \mathbb{R}^m$:

1. **Empirical cross-covariance, innovation covariance, and EKI Kalman gain**: Bessel-corrected
   parameter-observation cross-covariance `ekiCrossCov`, regularized empirical innovation covariance
   `ekiInnovCov`, strict positive-definiteness and invertibility when $N_e \ge 2$ and $R \succ 0$,
   and the derivative-free empirical Kalman gain `ekiGain`.
2. **Single-step and multi-step perturbed-observation EKI recursion and Gaussian perturbations**:
   single-step ensemble assimilation update `ekiStep`, $J$-step sequential EKI trajectory
   `ekiTrajectory` and terminal posterior ensemble `ekiPosterior`, and multivariate Gaussian
   realization theory `IsEkiGaussianPerturbation` connecting $\epsilon_i^{(j)} \sim
   \mathcal{N}(0, R^{(j)})$ to `ProbabilityTheory.multivariateGaussian`, `vecMean`, `vecCov`, and
   `IsVecUncorrelated`.

## Main declarations

* `Papers.arxiv_2507_20179.ekiCrossCov`, `Papers.arxiv_2507_20179.ekiInnovCov`,
  `Papers.arxiv_2507_20179.ekiGain`, `Papers.arxiv_2507_20179.posDef_ekiInnovCov`,
  `Papers.arxiv_2507_20179.isUnit_ekiInnovCov`,
  `Papers.arxiv_2507_20179.ekiGain_mul_ekiInnovCov`.
* `Papers.arxiv_2507_20179.ekiStep`, `Papers.arxiv_2507_20179.ekiTrajectory`,
  `Papers.arxiv_2507_20179.ekiPosterior`,
  `Papers.arxiv_2507_20179.IsEkiGaussianPerturbation`,
  `Papers.arxiv_2507_20179.exists_isEkiGaussianPerturbation`.

## Source correspondence

* `templateArxiv.tex` (`arXiv:2507.20179v1`):
  * Section 2 (`\label{sec:model}`, lines 133–140): discretized mortality parameter ensemble
    $\{\boldsymbol{\mu}_i\}_{i=1}^{N_e} \subset \mathbb{R}^n$, observed death counts
    $\mathbf{y}^{\mathrm{obs}} \in \mathbb{R}^m$, and demographic forward operator
    $\mathcal{H} : \mathbb{R}^n \to \mathbb{R}^m$.
  * Subsection 2.1, Algorithm 1 (*EKI for Mortality Estimation*, lines 148–169):
    * Lines 157–158 (empirical moments and Kalman gain): `ensembleMean` and
      `ensembleCovarianceMatrix` (from `PaperLib.Probability.Filtering.EnsembleFilter`),
      `ekiCrossCov`, `ekiInnovCov`, `posDef_ekiInnovCov`, `isUnit_ekiInnovCov`, `ekiGain`,
      `ekiGain_mul_ekiInnovCov`.
    * Lines 151–167 (single-step and $J$-step perturbed-observation update and posterior return):
      `ekiStep`, `ekiTrajectory`, `ekiPosterior`, `IsEkiGaussianPerturbation`,
      `exists_isEkiGaussianPerturbation`, `IsEkiGaussianPerturbation.vecMean_eq_zero`,
      `IsEkiGaussianPerturbation.vecCov_eq`, `IsEkiGaussianPerturbation.isVecUncorrelated_of_ne`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_20179

open ProbabilityTheory
open scoped Matrix

/-! ### Empirical cross-covariance, innovation covariance, and EKI Kalman gain -/
section CrossCovarianceAndGain

private lemma cast_sub_one_pos {Ne : ℕ} (hNe : 2 ≤ Ne) : (0 : ℝ) < (Ne : ℝ) - 1 := by
  have h2 : (2 : ℝ) ≤ (Ne : ℝ) := by exact_mod_cast hNe
  linarith

private lemma cast_sub_one_ne_zero {Ne : ℕ} (hNe : 2 ≤ Ne) : (Ne : ℝ) - 1 ≠ 0 :=
  (cast_sub_one_pos hNe).ne'

section RawCovariances

variable {Ne : ℕ} {n m : Type*}

/-- Bessel-corrected empirical cross-covariance matrix
$C_{\mu y} = (N_e - 1)^{-1} A(\mu) A(y)^\top$ between a parameter ensemble $\mu$ and an observation
ensemble $y$. -/
noncomputable def ekiCrossCov (μ : Fin Ne → n → ℝ) (y : Fin Ne → m → ℝ) : Matrix n m ℝ :=
  ((Ne : ℝ) - 1)⁻¹ • (ensembleAnomalyMatrix μ * (ensembleAnomalyMatrix y)ᵀ)

/-- Definitional unfolding of `ekiCrossCov μ y`. -/
lemma ekiCrossCov_def (μ : Fin Ne → n → ℝ) (y : Fin Ne → m → ℝ) :
    ekiCrossCov μ y =
      ((Ne : ℝ) - 1)⁻¹ • (ensembleAnomalyMatrix μ * (ensembleAnomalyMatrix y)ᵀ) := rfl

/-- Entry `(a, b)` of `ekiCrossCov μ y`. -/
@[simp, grind =] lemma ekiCrossCov_apply (μ : Fin Ne → n → ℝ) (y : Fin Ne → m → ℝ) (a : n)
    (b : m) :
    ekiCrossCov μ y a b = ((Ne : ℝ) - 1)⁻¹ *
      ∑ i : Fin Ne, (μ i a - ensembleMean μ a) * (y i b - ensembleMean y b) := by
  simp [ekiCrossCov, Matrix.mul_apply]

/-- Cleared-denominator identity $(N_e - 1) C_{\mu y} = A(\mu) A(y)^\top$ for $N_e \ge 2$. -/
theorem smul_ekiCrossCov_eq_mul_transpose (hNe : 2 ≤ Ne) (μ : Fin Ne → n → ℝ)
    (y : Fin Ne → m → ℝ) :
    ((Ne : ℝ) - 1) • ekiCrossCov μ y =
      ensembleAnomalyMatrix μ * (ensembleAnomalyMatrix y)ᵀ := by
  rw [ekiCrossCov_def, smul_inv_smul₀ (cast_sub_one_ne_zero hNe)]

/-- Transpose duality $(C_{\mu y})^\top = C_{y \mu}$ of `ekiCrossCov`. -/
theorem transpose_ekiCrossCov (μ : Fin Ne → n → ℝ) (y : Fin Ne → m → ℝ) :
    (ekiCrossCov μ y)ᵀ = ekiCrossCov y μ := by
  rw [ekiCrossCov_def, ekiCrossCov_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Self cross-covariance `ekiCrossCov y y` coincides with `ensembleCovarianceMatrix y`. -/
theorem ekiCrossCov_self_eq_ensembleCovarianceMatrix (y : Fin Ne → m → ℝ) :
    ekiCrossCov y y = ensembleCovarianceMatrix y := by
  rw [ekiCrossCov_def, ensembleCovarianceMatrix_def]

/-- Bessel-corrected relation `ekiCrossCov y y = (Ne / (Ne - 1)) • centeredEnsembleCov y` for
$N_e \ge 2$. -/
theorem ekiCrossCov_self_eq_div_mul_centeredEnsembleCov (hNe : 2 ≤ Ne) (y : Fin Ne → m → ℝ) :
    ekiCrossCov y y = ((Ne : ℝ) / ((Ne : ℝ) - 1)) • centeredEnsembleCov y := by
  rw [ekiCrossCov_self_eq_ensembleCovarianceMatrix,
    ensembleCovarianceMatrix_eq_div_mul_centeredEnsembleCov hNe y]

/-- Regularized empirical innovation covariance matrix $C_{yy} + R$ of predicted observations $y$
and observation noise covariance $R$. -/
noncomputable def ekiInnovCov (y : Fin Ne → m → ℝ) (R : Matrix m m ℝ) : Matrix m m ℝ :=
  ensembleCovarianceMatrix y + R

/-- Definitional unfolding of `ekiInnovCov y R`. -/
lemma ekiInnovCov_def (y : Fin Ne → m → ℝ) (R : Matrix m m ℝ) :
    ekiInnovCov y R = ensembleCovarianceMatrix y + R := rfl

/-- Entry `(a, b)` of `ekiInnovCov y R`. -/
@[simp, grind =] lemma ekiInnovCov_apply (y : Fin Ne → m → ℝ) (R : Matrix m m ℝ) (a b : m) :
    ekiInnovCov y R a b = ensembleCovarianceMatrix y a b + R a b := rfl

/-- Symmetry of `ekiInnovCov y R` whenever the observation noise covariance $R$ is symmetric. -/
theorem isSymm_ekiInnovCov (y : Fin Ne → m → ℝ) {R : Matrix m m ℝ} (hR : R.IsSymm) :
    (ekiInnovCov y R).IsSymm := by
  rw [ekiInnovCov_def]
  exact (isSymm_ensembleCovarianceMatrix y).add hR

/-- Strict positive definiteness of `ekiInnovCov y R` when $N_e \ge 2$ and $R \succ 0$. -/
theorem posDef_ekiInnovCov [Finite m] (hNe : 2 ≤ Ne) (y : Fin Ne → m → ℝ) {R : Matrix m m ℝ}
    (hR : R.PosDef) : (ekiInnovCov y R).PosDef := by
  rw [ekiInnovCov_def]
  exact hR.posSemidef_add (posSemidef_ensembleCovarianceMatrix hNe y)

end RawCovariances

section GainAndInvertibility

variable {Ne : ℕ} {n m : Type*} [Fintype m] [DecidableEq m]

/-- Strict positivity of $\det(C_{yy} + R)$ when $N_e \ge 2$ and $R \succ 0$. -/
theorem det_ekiInnovCov_pos (hNe : 2 ≤ Ne) (y : Fin Ne → m → ℝ) {R : Matrix m m ℝ}
    (hR : R.PosDef) : 0 < (ekiInnovCov y R).det :=
  (posDef_ekiInnovCov hNe y hR).det_pos

/-- Matrix unit invertibility of `ekiInnovCov y R` when $N_e \ge 2$ and $R \succ 0$. -/
theorem isUnit_ekiInnovCov (hNe : 2 ≤ Ne) (y : Fin Ne → m → ℝ) {R : Matrix m m ℝ}
    (hR : R.PosDef) : IsUnit (ekiInnovCov y R) :=
  (posDef_ekiInnovCov hNe y hR).isUnit

/-- Empirical EKI Kalman gain matrix $K = C_{\mu y}(C_{yy} + R)^{-1}$. -/
noncomputable def ekiGain (μ : Fin Ne → n → ℝ) (y : Fin Ne → m → ℝ) (R : Matrix m m ℝ) :
    Matrix n m ℝ :=
  ekiCrossCov μ y * (ekiInnovCov y R)⁻¹

/-- Definitional unfolding of `ekiGain μ y R`. -/
lemma ekiGain_def (μ : Fin Ne → n → ℝ) (y : Fin Ne → m → ℝ) (R : Matrix m m ℝ) :
    ekiGain μ y R = ekiCrossCov μ y * (ekiInnovCov y R)⁻¹ := rfl

/-- Entry `(a, b)` of `ekiGain μ y R`. -/
@[simp, grind =] lemma ekiGain_apply (μ : Fin Ne → n → ℝ) (y : Fin Ne → m → ℝ) (R : Matrix m m ℝ)
    (a : n) (b : m) :
    ekiGain μ y R a b = (ekiCrossCov μ y * (ekiInnovCov y R)⁻¹) a b := rfl

/-- Right-inverse cancellation $K (C_{yy} + R) = C_{\mu y}$ whenever `ekiInnovCov y R` is a matrix
unit. -/
theorem ekiGain_mul_ekiInnovCov (μ : Fin Ne → n → ℝ) {y : Fin Ne → m → ℝ} {R : Matrix m m ℝ}
    (hS : IsUnit (ekiInnovCov y R)) :
    ekiGain μ y R * ekiInnovCov y R = ekiCrossCov μ y := by
  have hinv := Matrix.nonsing_inv_mul _ ((ekiInnovCov y R).isUnit_iff_isUnit_det.mp hS)
  rw [ekiGain_def, Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- Right-inverse cancellation $K (C_{yy} + R) = C_{\mu y}$ when $N_e \ge 2$ and $R \succ 0$. -/
theorem ekiGain_mul_ekiInnovCov_of_posDef (hNe : 2 ≤ Ne) (μ : Fin Ne → n → ℝ)
    (y : Fin Ne → m → ℝ) {R : Matrix m m ℝ} (hR : R.PosDef) :
    ekiGain μ y R * ekiInnovCov y R = ekiCrossCov μ y :=
  ekiGain_mul_ekiInnovCov μ (isUnit_ekiInnovCov hNe y hR)

end GainAndInvertibility

end CrossCovarianceAndGain

/-! ### Single-step and multi-step perturbed-observation EKI recursion -/
section RecursionAndPerturbations

section DeterministicRecursion

variable {Ne : ℕ} {n m : Type*} [Fintype m] [DecidableEq m]

/-- Single-step perturbed-observation EKI ensemble update
$\mu_i^+ = \mu_i + K(\mu, \mathcal{H}(\mu), R)(y^{\mathrm{obs}} + \epsilon_i - \mathcal{H}(\mu_i))$.
-/
noncomputable def ekiStep (H : (n → ℝ) → (m → ℝ)) (yObs : m → ℝ) (R : Matrix m m ℝ)
    (μ : Fin Ne → n → ℝ) (ε : Fin Ne → m → ℝ) (i : Fin Ne) : n → ℝ :=
  μ i + ekiGain μ (fun l ↦ H (μ l)) R *ᵥ (yObs + ε i - H (μ i))

/-- Definitional unfolding of `ekiStep H yObs R μ ε`. -/
lemma ekiStep_def (H : (n → ℝ) → (m → ℝ)) (yObs : m → ℝ) (R : Matrix m m ℝ)
    (μ : Fin Ne → n → ℝ) (ε : Fin Ne → m → ℝ) :
    ekiStep H yObs R μ ε =
      fun i ↦ μ i + ekiGain μ (fun l ↦ H (μ l)) R *ᵥ (yObs + ε i - H (μ i)) := rfl

/-- Ensemble member `i` of `ekiStep H yObs R μ ε`. -/
@[simp, grind =] lemma ekiStep_apply (H : (n → ℝ) → (m → ℝ)) (yObs : m → ℝ) (R : Matrix m m ℝ)
    (μ : Fin Ne → n → ℝ) (ε : Fin Ne → m → ℝ) (i : Fin Ne) :
    ekiStep H yObs R μ ε i =
      μ i + ekiGain μ (fun l ↦ H (μ l)) R *ᵥ (yObs + ε i - H (μ i)) := rfl

/-- Sequential $J$-step perturbed-observation EKI ensemble trajectory indexed by
$\mathrm{Fin}(J + 1)$, initialized at $\mu_0$ and updated at each assimilation epoch
$j \in \mathrm{Fin}\,J$ via `ekiStep`. -/
noncomputable def ekiTrajectory (J : ℕ) (H : Fin J → (n → ℝ) → (m → ℝ)) (yObs : Fin J → m → ℝ)
    (R : Fin J → Matrix m m ℝ) (μ₀ : Fin Ne → n → ℝ) (ε : Fin J → Fin Ne → m → ℝ) :
    Fin (J + 1) → Fin Ne → n → ℝ :=
  Fin.induction μ₀ fun j μPrev ↦ ekiStep (H j) (yObs j) (R j) μPrev (ε j)

/-- Definitional unfolding of `ekiTrajectory J H yObs R μ₀ ε`. -/
lemma ekiTrajectory_def (J : ℕ) (H : Fin J → (n → ℝ) → (m → ℝ)) (yObs : Fin J → m → ℝ)
    (R : Fin J → Matrix m m ℝ) (μ₀ : Fin Ne → n → ℝ) (ε : Fin J → Fin Ne → m → ℝ) :
    ekiTrajectory J H yObs R μ₀ ε =
      Fin.induction μ₀ fun j μPrev ↦ ekiStep (H j) (yObs j) (R j) μPrev (ε j) := rfl

/-- Initial ensemble `ekiTrajectory J H yObs R μ₀ ε 0 = μ₀`. -/
@[simp, grind =] lemma ekiTrajectory_zero (J : ℕ) (H : Fin J → (n → ℝ) → (m → ℝ))
    (yObs : Fin J → m → ℝ) (R : Fin J → Matrix m m ℝ) (μ₀ : Fin Ne → n → ℝ)
    (ε : Fin J → Fin Ne → m → ℝ) :
    ekiTrajectory J H yObs R μ₀ ε 0 = μ₀ :=
  Fin.induction_zero _ _

/-- Step recursion `ekiTrajectory J H yObs R μ₀ ε j.succ` in terms of `j.castSucc`. -/
@[simp, grind =] lemma ekiTrajectory_succ (J : ℕ) (H : Fin J → (n → ℝ) → (m → ℝ))
    (yObs : Fin J → m → ℝ) (R : Fin J → Matrix m m ℝ) (μ₀ : Fin Ne → n → ℝ)
    (ε : Fin J → Fin Ne → m → ℝ) (j : Fin J) :
    ekiTrajectory J H yObs R μ₀ ε j.succ =
      ekiStep (H j) (yObs j) (R j) (ekiTrajectory J H yObs R μ₀ ε j.castSucc) (ε j) :=
  Fin.induction_succ _ _ j

/-- Terminal posterior ensemble $\mu^{(J)}$ returned after $J$ sequential EKI assimilation steps. -/
noncomputable def ekiPosterior (J : ℕ) (H : Fin J → (n → ℝ) → (m → ℝ)) (yObs : Fin J → m → ℝ)
    (R : Fin J → Matrix m m ℝ) (μ₀ : Fin Ne → n → ℝ) (ε : Fin J → Fin Ne → m → ℝ) :
    Fin Ne → n → ℝ :=
  ekiTrajectory J H yObs R μ₀ ε (Fin.last J)

/-- Definitional unfolding of `ekiPosterior J H yObs R μ₀ ε`. -/
lemma ekiPosterior_def (J : ℕ) (H : Fin J → (n → ℝ) → (m → ℝ)) (yObs : Fin J → m → ℝ)
    (R : Fin J → Matrix m m ℝ) (μ₀ : Fin Ne → n → ℝ) (ε : Fin J → Fin Ne → m → ℝ) :
    ekiPosterior J H yObs R μ₀ ε = ekiTrajectory J H yObs R μ₀ ε (Fin.last J) := rfl

/-- Ensemble member `i` of `ekiPosterior J H yObs R μ₀ ε`. -/
@[simp, grind =] lemma ekiPosterior_apply (J : ℕ) (H : Fin J → (n → ℝ) → (m → ℝ))
    (yObs : Fin J → m → ℝ) (R : Fin J → Matrix m m ℝ) (μ₀ : Fin Ne → n → ℝ)
    (ε : Fin J → Fin Ne → m → ℝ) (i : Fin Ne) :
    ekiPosterior J H yObs R μ₀ ε i = ekiTrajectory J H yObs R μ₀ ε (Fin.last J) i := rfl

/-- For zero assimilation epochs ($J = 0$), `ekiPosterior` returns the prior ensemble $\mu_0$. -/
theorem ekiPosterior_zero (H : Fin 0 → (n → ℝ) → (m → ℝ)) (yObs : Fin 0 → m → ℝ)
    (R : Fin 0 → Matrix m m ℝ) (μ₀ : Fin Ne → n → ℝ) (ε : Fin 0 → Fin Ne → m → ℝ) :
    ekiPosterior 0 H yObs R μ₀ ε = μ₀ := by
  rw [ekiPosterior_def]
  exact ekiTrajectory_zero 0 H yObs R μ₀ ε

/-- For a single assimilation epoch ($J = 1$), `ekiPosterior` coincides with `ekiStep` at step
$0$. -/
theorem ekiPosterior_one (H : Fin 1 → (n → ℝ) → (m → ℝ)) (yObs : Fin 1 → m → ℝ)
    (R : Fin 1 → Matrix m m ℝ) (μ₀ : Fin Ne → n → ℝ) (ε : Fin 1 → Fin Ne → m → ℝ) :
    ekiPosterior 1 H yObs R μ₀ ε = ekiStep (H 0) (yObs 0) (R 0) μ₀ (ε 0) := by
  rw [ekiPosterior_def, show Fin.last 1 = (0 : Fin 1).succ from rfl, ekiTrajectory_succ,
    Fin.castSucc_zero, ekiTrajectory_zero]

end DeterministicRecursion

section GaussianPerturbations

open MeasureTheory WithLp

variable {Ne J : ℕ} {m Ω : Type*} [Fintype m] [DecidableEq m] [MeasurableSpace Ω]

/-- Jointly independent zero-mean multivariate Gaussian perturbation family
$\epsilon_i^{(j)} \sim \mathcal{N}(0, R^{(j)})$ across assimilation steps $j \in \mathrm{Fin}\,J$
and ensemble members $i \in \mathrm{Fin}\,N_e$ on a measurable space $(\Omega, P)$. -/
def IsEkiGaussianPerturbation (R : Fin J → Matrix m m ℝ) (P : Measure Ω)
    (ε : Ω → Fin J → Fin Ne → m → ℝ) : Prop :=
  (∀ j : Fin J, ∀ i : Fin Ne,
    HasLaw (fun ω ↦ toLp 2 (ε ω j i)) (multivariateGaussian 0 (R j)) P) ∧
  iIndepFun (fun p : Fin J × Fin Ne ↦ fun ω ↦ ε ω p.1 p.2) P

/-- Definitional characterization of `IsEkiGaussianPerturbation R P ε`. -/
@[simp, grind =] lemma isEkiGaussianPerturbation_iff (R : Fin J → Matrix m m ℝ) (P : Measure Ω)
    (ε : Ω → Fin J → Fin Ne → m → ℝ) :
    IsEkiGaussianPerturbation R P ε ↔
      (∀ j : Fin J, ∀ i : Fin Ne,
        HasLaw (fun ω ↦ toLp 2 (ε ω j i)) (multivariateGaussian 0 (R j)) P) ∧
      iIndepFun (fun p : Fin J × Fin Ne ↦ fun ω ↦ ε ω p.1 p.2) P := Iff.rfl

private lemma moments_of_hasLaw_zero_multivariateGaussian {P : Measure Ω} {X : Ω → m → ℝ}
    {S : Matrix m m ℝ} (hS : S.PosSemidef)
    (hLaw : HasLaw (fun ω ↦ toLp 2 (X ω)) (multivariateGaussian 0 S) P) :
    (∀ b : m, MemLp (fun ω ↦ X ω b) 2 P) ∧ vecMean P X = 0 ∧ vecCov P X = S := by
  have : IsProbabilityMeasure P := hLaw.hasGaussianLaw.isProbabilityMeasure
  have hXb : ∀ b : m, HasLaw (fun ω ↦ X ω b) (gaussianReal 0 (S b b).toNNReal) P := fun b ↦ by
    have hEval := (measurePreserving_eval_multivariateGaussian
      (μ := toLp 2 (0 : m → ℝ)) hS (i := b)).hasLaw
    have hLaw' : HasLaw (fun ω ↦ toLp 2 (X ω))
        (multivariateGaussian (toLp 2 (0 : m → ℝ)) S) P := by simpa using hLaw
    exact hEval.comp hLaw'
  refine ⟨fun b ↦ (hXb b).hasGaussianLaw.memLp_two,
    funext fun b ↦ by rw [vecMean_apply, (hXb b).integral_eq, integral_id_gaussianReal]; rfl, ?_⟩
  ext a b; rw [vecCov_apply]
  have hcov := covariance_map (μ := P)
    (X := fun z : EuclideanSpace ℝ m ↦ z a) (Y := fun z : EuclideanSpace ℝ m ↦ z b)
    (Z := fun ω ↦ toLp 2 (X ω)) (by fun_prop) (by fun_prop) hLaw.aemeasurable
  simpa [Function.comp_def, hLaw.map_eq, covariance_eval_multivariateGaussian hS] using hcov.symm

/-- Coordinatewise $L^2(P)$ integrability of every Gaussian observation perturbation
$\epsilon_i^{(j)}$ when $R^{(j)} \succeq 0$. -/
theorem IsEkiGaussianPerturbation.memLp {R : Fin J → Matrix m m ℝ}
    (hR : ∀ j : Fin J, (R j).PosSemidef) {P : Measure Ω} {ε : Ω → Fin J → Fin Ne → m → ℝ}
    (hε : IsEkiGaussianPerturbation R P ε) (j : Fin J) (i : Fin Ne) (b : m) :
    MemLp (fun ω ↦ ε ω j i b) 2 P :=
  (moments_of_hasLaw_zero_multivariateGaussian (hR j) (hε.1 j i)).1 b

/-- Exact zero-mean property $\mathbb{E}_P[\epsilon_i^{(j)}] = 0$ under
`IsEkiGaussianPerturbation`. -/
theorem IsEkiGaussianPerturbation.vecMean_eq_zero {R : Fin J → Matrix m m ℝ}
    (hR : ∀ j : Fin J, (R j).PosSemidef) {P : Measure Ω} {ε : Ω → Fin J → Fin Ne → m → ℝ}
    (hε : IsEkiGaussianPerturbation R P ε) (j : Fin J) (i : Fin Ne) :
    vecMean P (fun ω ↦ ε ω j i) = 0 :=
  (moments_of_hasLaw_zero_multivariateGaussian (hR j) (hε.1 j i)).2.1

/-- Exact covariance identity $\mathrm{Cov}_P(\epsilon_i^{(j)}) = R^{(j)}$ under
`IsEkiGaussianPerturbation` when $R^{(j)} \succeq 0$. -/
theorem IsEkiGaussianPerturbation.vecCov_eq {R : Fin J → Matrix m m ℝ}
    (hR : ∀ j : Fin J, (R j).PosSemidef) {P : Measure Ω} {ε : Ω → Fin J → Fin Ne → m → ℝ}
    (hε : IsEkiGaussianPerturbation R P ε) (j : Fin J) (i : Fin Ne) :
    vecCov P (fun ω ↦ ε ω j i) = R j :=
  (moments_of_hasLaw_zero_multivariateGaussian (hR j) (hε.1 j i)).2.2

/-- Pairwise vector uncorrelatedness between distinct step-member perturbation draws
$(j_1, i_1) \ne (j_2, i_2)$ under `IsEkiGaussianPerturbation`. -/
theorem IsEkiGaussianPerturbation.isVecUncorrelated_of_ne {R : Fin J → Matrix m m ℝ}
    (hR : ∀ j : Fin J, (R j).PosSemidef) {P : Measure Ω} {ε : Ω → Fin J → Fin Ne → m → ℝ}
    (hε : IsEkiGaussianPerturbation R P ε) {p q : Fin J × Fin Ne} (hpq : p ≠ q) :
    IsVecUncorrelated P (fun ω ↦ ε ω p.1 p.2) (fun ω ↦ ε ω q.1 q.2) :=
  (hε.2.indepFun hpq).isVecUncorrelated (hε.memLp hR p.1 p.2) (hε.memLp hR q.1 q.2)

/-- A deterministic constant family cannot satisfy `IsEkiGaussianPerturbation` when $J, N_e \ge 1$,
$m$ is nonempty, and $R^{(0)} \succ 0$. -/
theorem not_isEkiGaussianPerturbation_const_of_posDef (hNe : 0 < Ne) (hJ : 0 < J) [Nonempty m]
    {R : Fin J → Matrix m m ℝ} (hR₀ : (R ⟨0, hJ⟩).PosDef) (P : Measure Ω)
    [IsProbabilityMeasure P] (c : m → ℝ) :
    ¬ IsEkiGaussianPerturbation R P (fun _ : Ω ↦ fun _ : Fin J ↦ fun _ : Fin Ne ↦ c) := by
  intro hε
  obtain ⟨b₀⟩ := ‹Nonempty m›
  have hLaw := hε.1 ⟨0, hJ⟩ ⟨0, hNe⟩
  have hCov := (moments_of_hasLaw_zero_multivariateGaussian hR₀.posSemidef hLaw).2.2
  rw [vecCov_const] at hCov
  let e₀ : m → ℝ := Pi.single b₀ (1 : ℝ)
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    have h1 : (1 : ℝ) = 0 := by simpa [e₀] using congr_fun h b₀
    exact one_ne_zero h1
  have hDiag : (0 : ℝ) < R ⟨0, hJ⟩ b₀ b₀ := by
    have hPos := (Matrix.posDef_iff_dotProduct_mulVec.mp hR₀).2 he₀
    simpa [e₀, Matrix.mulVec_single, mul_one] using hPos
  have hZero : R ⟨0, hJ⟩ b₀ b₀ = 0 := congr_fun (congr_fun hCov.symm b₀) b₀
  exact hDiag.ne' hZero

end GaussianPerturbations

section ExistsGaussianPerturbation

open MeasureTheory WithLp

/-- Existence of a probability space $(\Omega, P)$ and a jointly independent Gaussian perturbation
realization $\epsilon_i^{(j)} \sim \mathcal{N}(0, R^{(j)})$ for any observation noise covariance
sequence $R : \mathrm{Fin}\,J \to \mathrm{Matrix}\,m\,m\,\mathbb{R}$. -/
theorem exists_isEkiGaussianPerturbation.{u} (Ne J : ℕ) {m : Type u} [Fintype m] [DecidableEq m]
    (R : Fin J → Matrix m m ℝ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ε : Ω → Fin J → Fin Ne → m → ℝ), IsEkiGaussianPerturbation R P ε := by
  let μFam : Fin J × Fin Ne → Measure (EuclideanSpace ℝ m) :=
    fun p ↦ multivariateGaussian 0 (R p.1)
  obtain ⟨Ω, mΩ, P, X, _, hX_law, hX_ind, hP⟩ :=
    exists_hasLaw_indepFun (fun _ : Fin J × Fin Ne ↦ EuclideanSpace ℝ m) μFam
  let ε : Ω → Fin J → Fin Ne → m → ℝ := fun ω j i ↦ (X (j, i) ω).ofLp
  refine ⟨Ω, mΩ, P, hP, ε, ⟨fun j i ↦ by simpa [ε, μFam] using hX_law (j, i), ?_⟩⟩
  let g : Fin J × Fin Ne → EuclideanSpace ℝ m → (m → ℝ) := fun _ ↦ ofLp
  have hg : ∀ p : Fin J × Fin Ne, Measurable (g p) :=
    fun _ ↦ (PiLp.continuous_ofLp 2 _).measurable
  simpa [ε, g, Function.comp_def] using hX_ind.comp g hg

end ExistsGaussianPerturbation

end RecursionAndPerturbations

end Papers.arxiv_2507_20179
