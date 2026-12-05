module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignace Bossuyt, Giovanni Samaey, Stefan
   Vandewalle, 'Convergence of the micro-macro Parareal Method for a Linear Scale-Separated
   Ornstein-Uhlenbeck SDE: extended version', arXiv:2501.19210,
   https://arxiv.org/abs/2501.19210. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Mathlib.Data.Matrix.Block
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2501_19210.SingularPerturbation

import PaperLib.Analysis.ODE.HurwitzISS
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.Inhomogeneous

/-!
# Multiscale Ornstein–Uhlenbeck Moment Equations, Coupling Operators, and Homogeneous Error Bounds

This module formalizes the linear scale-separated Ornstein–Uhlenbeck (OU) SDE model problem, its
conditional invariant Gaussian averaging, its exact first- and second-moment ODEs, the 5D
micro-macro coupling operators, the Schur-complement block inverse of the covariance generator,
and the uniform homogeneous singular perturbation bounds under standard Lean axioms, following
Bossuyt, Samaey, and Vandewalle (`arXiv:2501.19210v1`).

## Main declarations

* `Papers.«arxiv-2501.19210».ouDriftMatrix`, `Papers.«arxiv-2501.19210».ouDiffusionMatrix`,
  `Papers.«arxiv-2501.19210».ouCondInvariantLaw`, `Papers.«arxiv-2501.19210».ouReducedMeanRate`,
  `Papers.«arxiv-2501.19210».ouLambdaSigma`,
  `Papers.«arxiv-2501.19210».integral_ouSlowDrift_condInvariantLaw`,
  `Papers.«arxiv-2501.19210».integral_ouSlowDiffSq_condInvariantLaw`.
* `Papers.«arxiv-2501.19210».ouMeanP`, `Papers.«arxiv-2501.19210».ouMeanQ`,
  `Papers.«arxiv-2501.19210».ouMeanA`,
  `Papers.«arxiv-2501.19210».hasDerivAt_ouMean_iff_eq_multiscaleSol`,
  `Papers.«arxiv-2501.19210».ouPSigma`, `Papers.«arxiv-2501.19210».ouQSigma`,
  `Papers.«arxiv-2501.19210».ouASigma`, `Papers.«arxiv-2501.19210».ouBSigmaCLM`,
  `Papers.«arxiv-2501.19210».ouBSigmaBlock`, `Papers.«arxiv-2501.19210».ouForcingSigma`,
  `Papers.«arxiv-2501.19210».ouCovMatrix`, `Papers.«arxiv-2501.19210».hasDerivAt_ouCovMatrix_iff`,
  `Papers.«arxiv-2501.19210».ouCovMatrix_eq_ouCovariance_of_hasDerivAt`,
  `Papers.«arxiv-2501.19210».ouLambdaSigmaEps`,
  `Papers.«arxiv-2501.19210».tendsto_ouLambdaSigmaEps_nhds_zero`.
* `Papers.«arxiv-2501.19210».MomentMicroState`, `Papers.«arxiv-2501.19210».MomentMacroState`,
  `Papers.«arxiv-2501.19210».ouSdeRestrict`, `Papers.«arxiv-2501.19210».ouSdeFastProj`,
  `Papers.«arxiv-2501.19210».ouSdeMatching`, `Papers.«arxiv-2501.19210».ouSdeLifting`,
  `Papers.«arxiv-2501.19210».HasOUCovarianceAssumptions`,
  `Papers.«arxiv-2501.19210».ouBSigmaInvBlock`, `Papers.«arxiv-2501.19210».ouBSigmaInvCLM`,
  `Papers.«arxiv-2501.19210».lemma_inverse_B_Sigma`.
* `Papers.«arxiv-2501.19210».hasSpectralMargin_fin_two_iff`,
  `Papers.«arxiv-2501.19210».hasOUCovarianceAssumptions_benchmark`,
  `Papers.«arxiv-2501.19210».lemma_property_matrix_A_Sigma`,
  `Papers.«arxiv-2501.19210».lemma_homogeneous_covariance_bounds`.

## Source correspondence

* `the_rest.tex`, lines 340–417 (`\label{section_model_problem}`, `\label{slow_fast_OU_full}`,
  `\label{subsection_reduced_model}`, `\label{reduced_stochastic}`): drift/diffusion matrices,
  conditional invariant Gaussian law, and averaged slow-drift/diffusion identities.
* `the_rest.tex`, lines 418–602 (`\label{subsection_moments_OU}`, `\label{OU_mean_full}`,
  `\label{OU_variance_full}`, `\label{OU_lambda_reduced_model_exact}`): mean and covariance moment
  ODEs, differential Lyapunov bridge to `Matrix.ouCovariance`, and `λ_{Σ,ε} → λ_Σ`.
* `the_rest.tex`, lines 604–712 (`\label{subsection_Parareal_for_OU}`,
  `\label{coupling_operators_SDE_problem}`, `\label{lemma_inverse_B_SIGMA}`): 5D/2D SDE coupling
  operators, standing covariance assumptions, and Schur-complement block inverse of `B_Σ`.
* `the_rest.tex`, lines 749–914 (`\label{section_homogenised_covariance}`,
  `\label{lemma_property_matrix_A_Sigma}`, `\label{theorem_1}`): uniform `ouASigma` exponential
  decay and homogeneous covariance approximation bounds.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory NormedSpace Polynomial ProbabilityTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2501_19210

/-! ### Part 1: Multiscale OU Drift/Diffusion Matrices and Conditional Gaussian Averaging -/

section DriftDiffusionAndAveraging

/-- Drift matrix `[[α, β], [γ / ε, ζ / ε]]` of the two-dimensional scale-separated OU SDE. -/
def ouDriftMatrix (α β γ ζ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![α, β], ![γ / ε, ζ / ε]]
/-- Definitional unfolding of `ouDriftMatrix`. -/
theorem ouDriftMatrix_def (α β γ ζ ε : ℝ) :
    ouDriftMatrix α β γ ζ ε = Matrix.of ![![α, β], ![γ / ε, ζ / ε]] := rfl
@[simp, grind =] theorem ouDriftMatrix_apply_zero_zero (α β γ ζ ε : ℝ) :
    ouDriftMatrix α β γ ζ ε 0 0 = α := rfl
@[simp, grind =] theorem ouDriftMatrix_apply_zero_one (α β γ ζ ε : ℝ) :
    ouDriftMatrix α β γ ζ ε 0 1 = β := rfl
@[simp, grind =] theorem ouDriftMatrix_apply_one_zero (α β γ ζ ε : ℝ) :
    ouDriftMatrix α β γ ζ ε 1 0 = γ / ε := rfl
@[simp, grind =] theorem ouDriftMatrix_apply_one_one (α β γ ζ ε : ℝ) :
    ouDriftMatrix α β γ ζ ε 1 1 = ζ / ε := rfl

/-- Diffusion matrix `[[σ, 0], [0, σ / √ε]]` of the two-dimensional scale-separated OU SDE. -/
def ouDiffusionMatrix (σ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![σ, 0], ![0, σ / Real.sqrt ε]]
/-- Definitional unfolding of `ouDiffusionMatrix`. -/
theorem ouDiffusionMatrix_def (σ ε : ℝ) :
    ouDiffusionMatrix σ ε = Matrix.of ![![σ, 0], ![0, σ / Real.sqrt ε]] := rfl
@[simp, grind =] theorem ouDiffusionMatrix_apply_zero_zero (σ ε : ℝ) :
    ouDiffusionMatrix σ ε 0 0 = σ := rfl
@[simp, grind =] theorem ouDiffusionMatrix_apply_zero_one (σ ε : ℝ) :
    ouDiffusionMatrix σ ε 0 1 = 0 := rfl
@[simp, grind =] theorem ouDiffusionMatrix_apply_one_zero (σ ε : ℝ) :
    ouDiffusionMatrix σ ε 1 0 = 0 := rfl
@[simp, grind =] theorem ouDiffusionMatrix_apply_one_one (σ ε : ℝ) :
    ouDiffusionMatrix σ ε 1 1 = σ / Real.sqrt ε := rfl

/-- Product `G * Gᵀ` of `ouDiffusionMatrix σ ε` with its transpose for `0 ≤ ε`. -/
theorem ouDiffusionMatrix_mul_transpose {ε : ℝ} (hε : 0 ≤ ε) (σ : ℝ) :
    ouDiffusionMatrix σ ε * (ouDiffusionMatrix σ ε)ᵀ =
      Matrix.of ![![σ ^ 2, 0], ![0, σ ^ 2 / ε]] := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [ouDiffusionMatrix, Matrix.mul_apply, Fin.sum_univ_two, sq]
  · simp [ouDiffusionMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [ouDiffusionMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      ouDiffusionMatrix_apply_one_zero, mul_zero, zero_add, ouDiffusionMatrix_apply_one_one,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [div_mul_div_comm, Real.mul_self_sqrt hε, sq]

/-- Conditional invariant Gaussian law `N(-(γ * x / ζ), -(σ² / (2 * ζ)))` of the fast OU variable
`y` conditioned on a fixed slow state `x` when `ζ < 0`. -/
def ouCondInvariantLaw (γ ζ σ x : ℝ) : Measure ℝ :=
  gaussianReal (-(γ * x / ζ)) ((-(σ ^ 2 / (2 * ζ))).toNNReal)
/-- Definitional unfolding of `ouCondInvariantLaw`. -/
theorem ouCondInvariantLaw_def (γ ζ σ x : ℝ) :
    ouCondInvariantLaw γ ζ σ x =
      gaussianReal (-(γ * x / ζ)) ((-(σ ^ 2 / (2 * ζ))).toNNReal) := rfl

/-- Effective drift rate `α - β * γ / ζ` of the averaged slow SDE and reduced mean ODE. -/
def ouReducedMeanRate (α β γ ζ : ℝ) : ℝ := α - β * γ / ζ
/-- Definitional unfolding of `ouReducedMeanRate`. -/
theorem ouReducedMeanRate_def (α β γ ζ : ℝ) : ouReducedMeanRate α β γ ζ = α - β * γ / ζ := rfl

/-- Effective decay/growth rate `λ_Σ = 2 * (α - β * γ / ζ)` of the reduced slow-variance ODE. -/
def ouLambdaSigma (α β γ ζ : ℝ) : ℝ := 2 * (α - β * γ / ζ)
/-- Definitional unfolding of `ouLambdaSigma`. -/
theorem ouLambdaSigma_def (α β γ ζ : ℝ) : ouLambdaSigma α β γ ζ = 2 * (α - β * γ / ζ) := rfl
/-- `ouLambdaSigma` is twice `ouReducedMeanRate`. -/
theorem ouLambdaSigma_eq_two_mul_ouReducedMeanRate (α β γ ζ : ℝ) :
    ouLambdaSigma α β γ ζ = 2 * ouReducedMeanRate α β γ ζ := rfl

/-- `ouCondInvariantLaw γ ζ σ x` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureOuCondInvariantLaw (γ ζ σ x : ℝ) :
    IsProbabilityMeasure (ouCondInvariantLaw γ ζ σ x) := by
  rw [ouCondInvariantLaw_def]; infer_instance

/-- First moment (mean) of `ouCondInvariantLaw γ ζ σ x` equals `-(γ * x / ζ)`. -/
@[simp, grind =] theorem integral_id_ouCondInvariantLaw (γ ζ σ x : ℝ) :
    ∫ y, y ∂(ouCondInvariantLaw γ ζ σ x) = -(γ * x / ζ) := by
  rw [ouCondInvariantLaw_def]; exact integral_id_gaussianReal

/-- Under fast dissipation `ζ < 0`, the variance of `ouCondInvariantLaw γ ζ σ x` equals
`-(σ ^ 2 / (2 * ζ))`. -/
theorem variance_id_ouCondInvariantLaw {ζ : ℝ} (hζ : ζ < 0) (γ σ x : ℝ) :
    Var[id; ouCondInvariantLaw γ ζ σ x] = -(σ ^ 2 / (2 * ζ)) := by
  rw [ouCondInvariantLaw_def, variance_id_gaussianReal]
  exact Real.coe_toNNReal _ (neg_nonneg.mpr
    (div_nonpos_of_nonneg_of_nonpos (sq_nonneg σ) (by linarith)))

/-- When `ζ < 0` and `σ ≠ 0`, `ouCondInvariantLaw γ ζ σ x` has strictly positive variance and is
given by its Gaussian Lebesgue density. -/
theorem ouCondInvariantLaw_eq_withDensity {ζ σ : ℝ} (hζ : ζ < 0) (hσ : σ ≠ 0) (γ x : ℝ) :
    ouCondInvariantLaw γ ζ σ x =
      volume.withDensity (gaussianPDF (-(γ * x / ζ)) (-(σ ^ 2 / (2 * ζ))).toNNReal) := by
  rw [ouCondInvariantLaw_def]
  exact gaussianReal_of_var_ne_zero _ ((Real.toNNReal_pos.mpr (neg_pos.mpr
    (div_neg_of_pos_of_neg (sq_pos_of_ne_zero hσ) (by linarith)))).ne')

/-- **Averaged slow-drift identity**: integrating the slow drift `y ↦ α * X + β * y` against the
conditional invariant Gaussian law `ouCondInvariantLaw γ ζ σ X` (`ζ < 0`) yields
`ouReducedMeanRate α β γ ζ * X = (α - β * γ / ζ) * X`. -/
theorem integral_ouSlowDrift_condInvariantLaw {ζ : ℝ} (hζ : ζ < 0) (α β γ σ X : ℝ) :
    ∫ y, (α * X + β * y) ∂(ouCondInvariantLaw γ ζ σ X) =
      ouReducedMeanRate α β γ ζ * X := by
  have hint_id : Integrable (fun y : ℝ ↦ y) (ouCondInvariantLaw γ ζ σ X) := by
    rw [ouCondInvariantLaw_def]; exact (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_add (integrable_const (α * X)) (hint_id.const_mul β),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_id_ouCondInvariantLaw, ouReducedMeanRate_def]
  have hζ_ne : ζ ≠ 0 := hζ.ne; field_simp [hζ_ne]; ring

/-- **Averaged slow-diffusion identity**: integrating the constant slow diffusion-squared `σ ^ 2`
against `ouCondInvariantLaw γ ζ σ X` (`ζ < 0`) yields `σ ^ 2`. -/
theorem integral_ouSlowDiffSq_condInvariantLaw {ζ : ℝ} (hζ : ζ < 0) (γ σ X : ℝ) :
    ∫ _y, σ ^ 2 ∂(ouCondInvariantLaw γ ζ σ X) = σ ^ 2 := by
  by_cases hσ : σ = 0
  · simp [hσ]
  · rw [ouCondInvariantLaw_eq_withDensity hζ hσ γ X]
    have hv : (-(σ ^ 2 / (2 * ζ))).toNNReal ≠ 0 :=
      (Real.toNNReal_pos.mpr (neg_pos.mpr
        (div_neg_of_pos_of_neg (sq_pos_of_ne_zero hσ) (by linarith)))).ne'
    rw [← gaussianReal_of_var_ne_zero _ hv, integral_const, probReal_univ, one_smul]

/-- Counterexample witnessing the sign discrepancy in the inline conditional Gaussian formula:
for `ζ < 0` and nonzero `β, γ, X`, integrating `α * X + β * y` against a Gaussian with unnegated
mean `γ * X / ζ` yields `(α + β * γ / ζ) * X ≠ ouReducedMeanRate α β γ ζ * X`, while for `σ ≠ 0`
the unnegated variance expression `σ ^ 2 / (2 * ζ)` is strictly negative. -/
theorem uncorrected_ouSlowDrift_ne_ouReducedMeanRate {α β γ ζ σ X : ℝ}
    (hζ : ζ < 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hσ : σ ≠ 0) (hX : X ≠ 0) (v : ℝ≥0) :
    (σ ^ 2 / (2 * ζ) < 0) ∧
      (∫ y, (α * X + β * y) ∂(gaussianReal (γ * X / ζ) v)) ≠
        ouReducedMeanRate α β γ ζ * X := by
  refine ⟨div_neg_of_pos_of_neg (sq_pos_of_ne_zero hσ) (by linarith), ?_⟩
  have hint_id : Integrable (fun y : ℝ ↦ y) (gaussianReal (γ * X / ζ) v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_add (integrable_const (α * X)) (hint_id.const_mul β),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_id_gaussianReal, ouReducedMeanRate_def]
  intro heq
  have hζ_ne : ζ ≠ 0 := hζ.ne
  field_simp [hζ_ne] at heq
  exact (mul_ne_zero two_ne_zero (mul_ne_zero hβ hγ)) (by linarith)

end DriftDiffusionAndAveraging

/-! ### Part 2: Mean & Covariance Moment ODEs, Lyapunov Bridge, and Effective Rate Limit -/

section MeanMomentODE

/-- Fast-to-slow coupling vector `p = (β)` for the `d = 1` multiscale mean ODE. -/
def ouMeanP (β : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ β)
/-- Definitional unfolding of `ouMeanP`. -/
theorem ouMeanP_def (β : ℝ) : ouMeanP β = WithLp.toLp 2 (fun _ ↦ β) := rfl
@[simp, grind =] theorem ouMeanP_apply (β : ℝ) (i : Fin 1) : ouMeanP β i = β := rfl

/-- Slow-to-fast coupling vector `q = (γ)` for the `d = 1` multiscale mean ODE. -/
def ouMeanQ (γ : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ γ)
/-- Definitional unfolding of `ouMeanQ`. -/
theorem ouMeanQ_def (γ : ℝ) : ouMeanQ γ = WithLp.toLp 2 (fun _ ↦ γ) := rfl
@[simp, grind =] theorem ouMeanQ_apply (γ : ℝ) (i : Fin 1) : ouMeanQ γ i = γ := rfl

/-- Negated fast-drift `1 × 1` matrix `A = [[-ζ]]` for the `d = 1` multiscale mean ODE. -/
def ouMeanA (ζ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -ζ
/-- Definitional unfolding of `ouMeanA`. -/
theorem ouMeanA_def (ζ : ℝ) : ouMeanA ζ = Matrix.of fun _ _ ↦ -ζ := rfl
@[simp, grind =] theorem ouMeanA_apply (ζ : ℝ) (i j : Fin 1) : ouMeanA ζ i j = -ζ := rfl

private lemma ouMeanA_inv_apply {ζ : ℝ} (hζ : ζ ≠ 0) (i j : Fin 1) :
    (ouMeanA ζ)⁻¹ i j = -ζ⁻¹ := by
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -ζ⁻¹
  have hmul : ouMeanA ζ * B = 1 := by
    ext r s; fin_cases r; fin_cases s; simp [ouMeanA, B, Matrix.mul_apply, hζ]
  rw [Matrix.inv_eq_right_inv hmul]; rfl

/-- For `ζ ≠ 0`, the singular-perturbation reduced rate `reducedLambda` of the `d = 1` mean system
coincides with `ouReducedMeanRate α β γ ζ = α - β * γ / ζ`. -/
theorem reducedLambda_ouMean {ζ : ℝ} (hζ : ζ ≠ 0) (α β γ : ℝ) :
    reducedLambda α (ouMeanP β) (ouMeanQ γ) (ouMeanA ζ) = ouReducedMeanRate α β γ ζ := by
  rw [reducedLambda_def, ouReducedMeanRate_def, PiLp.inner_apply, Fin.sum_univ_one,
    Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_one, ouMeanA_inv_apply hζ]
  simp only [ouMeanP_apply, ouMeanQ_apply, RCLike.inner_apply, conj_trivial]
  field_simp [hζ]; ring

/-- Spectral margin characterization of `ouMeanA ζ` for arbitrary margin `μMin`. -/
theorem hasSpectralMargin_ouMeanA_iff {ζ μMin : ℝ} :
    HasSpectralMargin (ouMeanA ζ) μMin ↔ 0 < μMin ∧ μMin ≤ -ζ := by
  rw [hasSpectralMargin_iff]
  have hchar : (ouMeanA ζ).charpoly = X - C (-ζ) := by
    rw [Matrix.charpoly, Matrix.det_unique]; simp [ouMeanA, Matrix.charmatrix]
  rw [hchar]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ by simpa using h (-ζ : ℂ) (by simp), fun h z hz ↦ ?_⟩
  simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at hz
  subst hz; simpa using h

/-- `ouMeanA ζ` has spectral margin `-ζ` if and only if `ζ < 0`. -/
@[grind =] theorem hasSpectralMargin_ouMeanA_neg_iff {ζ : ℝ} :
    HasSpectralMargin (ouMeanA ζ) (-ζ) ↔ ζ < 0 := by
  rw [hasSpectralMargin_ouMeanA_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, le_rfl⟩⟩

/-- **Mean ODE multiscale equivalence**: for `ε ≠ 0`, a pair `m : ℝ → ℝ × ℝ` solves the full mean
ODE `(m_x', m_y') = ouDriftMatrix α β γ ζ ε *ᵥ (m_x, m_y)` with initial value `(mx₀, my₀)` if and
only if its `MicroState 1` embedding equals `multiscaleSol α (ouMeanP β) (ouMeanQ γ) (ouMeanA ζ) ε`
from `mkMicroState mx₀ (WithLp.toLp 2 fun _ ↦ my₀)`. -/
theorem hasDerivAt_ouMean_iff_eq_multiscaleSol {α β γ ζ ε mx₀ my₀ : ℝ} (hε : ε ≠ 0)
    (m : ℝ → ℝ × ℝ) :
    (m 0 = (mx₀, my₀) ∧
      ∀ t, HasDerivAt (fun s ↦ WithLp.toLp 2 ![(m s).1, (m s).2])
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix α β γ ζ ε)
          (WithLp.toLp 2 ![(m t).1, (m t).2])) t) ↔
      (fun t ↦ mkMicroState (m t).1 (WithLp.toLp 2 fun _ ↦ (m t).2)) =
        multiscaleSol α (ouMeanP β) (ouMeanQ γ) (ouMeanA ζ) ε
          (mkMicroState mx₀ (WithLp.toLp 2 fun _ ↦ my₀)) := by
  let u₀ : MicroState 1 := mkMicroState mx₀ (WithLp.toLp 2 fun _ ↦ my₀)
  let emb : ℝ → MicroState 1 := fun t ↦ mkMicroState (m t).1 (WithLp.toLp 2 fun _ ↦ (m t).2)
  let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let e1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let b0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 1)
  let b1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 1 1)
  let c1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 1)
  let p1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  constructor
  · rintro ⟨hm0, hderiv⟩
    have hm0_fst : (m 0).1 = mx₀ := congrArg Prod.fst hm0
    have hm0_snd : (WithLp.toLp 2 fun _ : Fin 1 ↦ (m 0).2) =
        WithLp.toLp 2 fun _ : Fin 1 ↦ my₀ := by ext i; simp [congrArg Prod.snd hm0]
    refine eq_multiscaleSol_of_hasDerivAt hm0_fst hm0_snd (fun t ↦ ?_) (fun t ↦ ?_)
    · refine (e0.hasFDerivAt.comp_hasDerivAt t (hderiv t)).congr_deriv ?_
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix α β γ ζ ε)
        (WithLp.toLp 2 ![(m t).1, (m t).2])) 0 =
        α * (m t).1 + inner ℝ (ouMeanP β) (WithLp.toLp 2 fun _ ↦ (m t).2)
      rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_one]
      simp [ouDriftMatrix, ouMeanP]; ring
    · have h1 := (c1.comp e1).hasFDerivAt.comp_hasDerivAt t (hderiv t)
      have hfun : ((c1.comp e1) ∘ fun s ↦ WithLp.toLp 2 ![(m s).1, (m s).2]) =
          fun s ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (m s).2 := by
        funext s; ext i; fin_cases i; simp [c1, e1, EuclideanSpace.single]
      rw [hfun] at h1
      refine h1.congr_deriv ?_
      ext i; fin_cases i; rw [Fin.zero_eta]
      have hlhs : ((c1.comp e1) (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix α β γ ζ ε)
          (WithLp.toLp 2 ![(m t).1, (m t).2]))) 0 =
          (γ / ε) * (m t).1 + (ζ / ε) * (m t).2 := by
        change (e1 (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix α β γ ζ ε)
          (WithLp.toLp 2 ![(m t).1, (m t).2]))) * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0) = _
        have hs0 : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0 = 1 := by
          simp [EuclideanSpace.single]
        rw [hs0, mul_one]
        change (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix α β γ ζ ε)
          (WithLp.toLp 2 ![(m t).1, (m t).2])) 1 = _
        rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]; simp
      have hrhs : (ε⁻¹ • ((m t).1 • ouMeanQ γ - Matrix.toEuclideanCLM (𝕜 := ℝ) (ouMeanA ζ)
          (WithLp.toLp 2 fun _ ↦ (m t).2))) 0 = ε⁻¹ * ((m t).1 * γ - (-ζ) * (m t).2) := by
        rw [PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, Matrix.toEuclideanCLM_apply_apply,
          Fin.sum_univ_one]; simp
      rw [hlhs, hrhs]; field_simp [hε]; ring
  · intro heq
    have hmx : ∀ s, (m s).1 = restrictClassical (multiscaleSol α (ouMeanP β) (ouMeanQ γ)
        (ouMeanA ζ) ε u₀ s) := fun s ↦ by
      simpa [emb] using congrArg restrictClassical (congrFun heq s)
    have hmy : ∀ s, (m s).2 = fastProjClassical (multiscaleSol α (ouMeanP β) (ouMeanQ γ)
        (ouMeanA ζ) ε u₀ s) 0 := fun s ↦ by
      simpa [emb] using congrArg (fun v ↦ fastProjClassical v 0) (congrFun heq s)
    refine ⟨Prod.ext (by rw [hmx 0, multiscaleSol_zero]; rfl)
        (by rw [hmy 0, multiscaleSol_zero]; rfl), fun t ↦ ?_⟩
    have hdx : HasDerivAt (fun s ↦ (m s).1) (α * (m t).1 + β * (m t).2) t := by
      have hd := hasDerivAt_restrictClassical_multiscaleSol α (ouMeanP β) (ouMeanQ γ)
        (ouMeanA ζ) ε u₀ t
      simp only [← hmx] at hd; refine hd.congr_deriv ?_
      rw [PiLp.inner_apply, Fin.sum_univ_one, ← hmy t]; simp [ouMeanP]; ring
    have hdy : HasDerivAt (fun s ↦ (m s).2) ((γ / ε) * (m t).1 + (ζ / ε) * (m t).2) t := by
      have hd := p1.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_fastProjClassical_multiscaleSol α (ouMeanP β) (ouMeanQ γ) (ouMeanA ζ) ε u₀ t)
      have hcomp : (p1 ∘ fun s ↦ fastProjClassical
          (multiscaleSol α (ouMeanP β) (ouMeanQ γ) (ouMeanA ζ) ε u₀ s)) =
          fun s ↦ (m s).2 := funext fun s ↦ (hmy s).symm
      rw [hcomp] at hd; refine hd.congr_deriv ?_
      change (ε⁻¹ • (restrictClassical (multiscaleSol α (ouMeanP β) (ouMeanQ γ) (ouMeanA ζ)
          ε u₀ t) • ouMeanQ γ - Matrix.toEuclideanCLM (𝕜 := ℝ) (ouMeanA ζ)
          (fastProjClassical (multiscaleSol α (ouMeanP β) (ouMeanQ γ) (ouMeanA ζ) ε u₀ t)))) 0 = _
      rw [PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, Matrix.toEuclideanCLM_apply_apply,
        Fin.sum_univ_one, ← hmx t, ← hmy t]
      simp only [ouMeanQ_apply, ouMeanA_apply, smul_eq_mul]; field_simp [hε]; ring
    have hvec : (fun s ↦ WithLp.toLp 2 ![(m s).1, (m s).2]) =
        fun s ↦ b0 (m s).1 + b1 (m s).2 := by
      funext s; ext i; fin_cases i <;> simp [b0, b1, EuclideanSpace.single]
    rw [hvec]
    refine ((b0.hasFDerivAt.comp_hasDerivAt t hdx).add
      (b1.hasFDerivAt.comp_hasDerivAt t hdy)).congr_deriv ?_
    ext i; fin_cases i <;>
      (rw [PiLp.add_apply, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two];
       simp [b0, b1, EuclideanSpace.single])

end MeanMomentODE

section CovarianceMomentODE

/-- Fast-to-slow covariance coupling vector `p_Σ = (2 * β, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
def ouPSigma (β : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * β, 0]
/-- Definitional unfolding of `ouPSigma`. -/
theorem ouPSigma_def (β : ℝ) : ouPSigma β = WithLp.toLp 2 ![2 * β, 0] := rfl
@[simp, grind =] theorem ouPSigma_apply_zero (β : ℝ) : ouPSigma β 0 = 2 * β := rfl
@[simp, grind =] theorem ouPSigma_apply_one (β : ℝ) : ouPSigma β 1 = 0 := rfl

/-- Slow-to-fast covariance coupling vector `q_Σ = (γ, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
def ouQSigma (γ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![γ, 0]
/-- Definitional unfolding of `ouQSigma`. -/
theorem ouQSigma_def (γ : ℝ) : ouQSigma γ = WithLp.toLp 2 ![γ, 0] := rfl
@[simp, grind =] theorem ouQSigma_apply_zero (γ : ℝ) : ouQSigma γ 0 = γ := rfl
@[simp, grind =] theorem ouQSigma_apply_one (γ : ℝ) : ouQSigma γ 1 = 0 := rfl

/-- Fast-subspace `2 × 2` covariance matrix `A_Σ(ε) = -[[α * ε + ζ, β * ε], [2 * γ, 2 * ζ]]`. -/
def ouASigma (α β γ ζ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -Matrix.of ![![α * ε + ζ, β * ε], ![2 * γ, 2 * ζ]]
/-- Definitional unfolding of `ouASigma`. -/
theorem ouASigma_def (α β γ ζ ε : ℝ) :
    ouASigma α β γ ζ ε = -Matrix.of ![![α * ε + ζ, β * ε], ![2 * γ, 2 * ζ]] := rfl
@[simp, grind =] theorem ouASigma_apply_zero_zero (α β γ ζ ε : ℝ) :
    ouASigma α β γ ζ ε 0 0 = -(α * ε + ζ) := rfl
@[simp, grind =] theorem ouASigma_apply_zero_one (α β γ ζ ε : ℝ) :
    ouASigma α β γ ζ ε 0 1 = -(β * ε) := rfl
@[simp, grind =] theorem ouASigma_apply_one_zero (α β γ ζ ε : ℝ) :
    ouASigma α β γ ζ ε 1 0 = -(2 * γ) := rfl
@[simp, grind =] theorem ouASigma_apply_one_one (α β γ ζ ε : ℝ) :
    ouASigma α β γ ζ ε 1 1 = -(2 * ζ) := rfl

/-- Continuous linear generator `B_Σ(ε)` on `MicroState 2` of the homogeneous covariance ODE. -/
def ouBSigmaCLM (α β γ ζ ε : ℝ) : MicroState 2 →L[ℝ] MicroState 2 :=
  multiscaleCLM (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε
/-- Definitional unfolding of `ouBSigmaCLM`. -/
theorem ouBSigmaCLM_def (α β γ ζ ε : ℝ) :
    ouBSigmaCLM α β γ ζ ε =
      multiscaleCLM (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε := rfl

/-- `2 × 2` block-matrix representation of `B_Σ(ε)` indexed by `Unit ⊕ Fin 2`. -/
def ouBSigmaBlock (α β γ ζ ε : ℝ) : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ 2 * α) (Matrix.of fun _ j ↦ ouPSigma β j)
    (Matrix.of fun i _ ↦ ouQSigma γ i / ε) (-(ε⁻¹ • ouASigma α β γ ζ ε))
/-- Definitional unfolding of `ouBSigmaBlock`. -/
theorem ouBSigmaBlock_def (α β γ ζ ε : ℝ) :
    ouBSigmaBlock α β γ ζ ε = Matrix.fromBlocks (Matrix.of fun _ _ ↦ 2 * α)
      (Matrix.of fun _ j ↦ ouPSigma β j) (Matrix.of fun i _ ↦ ouQSigma γ i / ε)
      (-(ε⁻¹ • ouASigma α β γ ζ ε)) := rfl

/-- Constant inhomogeneity vector `b_Σ = (σ², (0, σ² / ε))` in `MicroState 2` of the covariance
ODE. -/
def ouForcingSigma (σ ε : ℝ) : MicroState 2 :=
  mkMicroState (σ ^ 2) (WithLp.toLp 2 ![0, σ ^ 2 / ε])
/-- Definitional unfolding of `ouForcingSigma`. -/
theorem ouForcingSigma_def (σ ε : ℝ) :
    ouForcingSigma σ ε = mkMicroState (σ ^ 2) (WithLp.toLp 2 ![0, σ ^ 2 / ε]) := rfl
@[simp, grind =] theorem restrictClassical_ouForcingSigma (σ ε : ℝ) :
    restrictClassical (ouForcingSigma σ ε) = σ ^ 2 := rfl
@[simp, grind =] theorem fastProjClassical_ouForcingSigma_zero (σ ε : ℝ) :
    fastProjClassical (ouForcingSigma σ ε) 0 = 0 := rfl
@[simp, grind =] theorem fastProjClassical_ouForcingSigma_one (σ ε : ℝ) :
    fastProjClassical (ouForcingSigma σ ε) 1 = σ ^ 2 / ε := rfl

/-- Embeds `v = (Σ_x, (Σ_{xy}, Σ_y)) : MicroState 2` as `[[Σ_x, Σ_{xy}], [Σ_{xy}, Σ_y]]`. -/
def ouCovMatrix (v : MicroState 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![restrictClassical v, fastProjClassical v 0],
    ![fastProjClassical v 0, fastProjClassical v 1]]
/-- Definitional unfolding of `ouCovMatrix`. -/
theorem ouCovMatrix_def (v : MicroState 2) :
    ouCovMatrix v = Matrix.of ![![restrictClassical v, fastProjClassical v 0],
      ![fastProjClassical v 0, fastProjClassical v 1]] := rfl
@[simp, grind =] theorem ouCovMatrix_apply_zero_zero (v : MicroState 2) :
    ouCovMatrix v 0 0 = restrictClassical v := rfl
@[simp, grind =] theorem ouCovMatrix_apply_zero_one (v : MicroState 2) :
    ouCovMatrix v 0 1 = fastProjClassical v 0 := rfl
@[simp, grind =] theorem ouCovMatrix_apply_one_zero (v : MicroState 2) :
    ouCovMatrix v 1 0 = fastProjClassical v 0 := rfl
@[simp, grind =] theorem ouCovMatrix_apply_one_one (v : MicroState 2) :
    ouCovMatrix v 1 1 = fastProjClassical v 1 := rfl
/-- Every matrix in the image of `ouCovMatrix` is symmetric. -/
theorem isSymm_ouCovMatrix (v : MicroState 2) : (ouCovMatrix v).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private def ouCovMatrixCLM : MicroState 2 →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := ouCovMatrix
      map_add' := fun u v ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [ouCovMatrix]
      map_smul' := fun c u ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [ouCovMatrix] }

private def covExtractCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] MicroState 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ mkMicroState (M 0 0) (WithLp.toLp 2 ![M 0 1, M 1 1])
      map_add' := fun M N ↦ microState_ext (by simp) (by ext i; fin_cases i <;> simp)
      map_smul' := fun c M ↦ microState_ext (by simp) (by ext i; fin_cases i <;> simp) }

private lemma covExtractCLM_ouCovMatrix (v : MicroState 2) :
    covExtractCLM (ouCovMatrix v) = v := microState_ext rfl (by ext i; fin_cases i <;> rfl)

/-- Exact algebraic Lyapunov-vector identity for `ouCovMatrix` (`0 < ε`). -/
theorem ouCovMatrix_ouBSigmaCLM_add_ouForcingSigma {ε : ℝ} (hε : 0 < ε)
    (α β γ ζ σ : ℝ) (v : MicroState 2) :
    ouCovMatrix (ouBSigmaCLM α β γ ζ ε v + ouForcingSigma σ ε) =
      ouDriftMatrix α β γ ζ ε * ouCovMatrix v + ouCovMatrix v * (ouDriftMatrix α β γ ζ ε)ᵀ +
        ouDiffusionMatrix σ ε * (ouDiffusionMatrix σ ε)ᵀ := by
  have hε_ne : ε ≠ 0 := hε.ne'
  rw [ouDiffusionMatrix_mul_transpose hε.le σ]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [ouBSigmaCLM_def, restrictClassical_multiscaleCLM, fastProjClassical_multiscaleCLM,
      PiLp.inner_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two];
     field_simp [hε_ne]; ring)

/-- **Differential Lyapunov equivalence for the 3-component covariance ODE**: for `0 < ε`, `S`
solves `S' = ouBSigmaCLM α β γ ζ ε S + ouForcingSigma σ ε` iff `P = ouCovMatrix ∘ S` solves
`P' = D * P + P * Dᵀ + G * Gᵀ`. -/
theorem hasDerivAt_ouCovMatrix_iff {ε : ℝ} (hε : 0 < ε) (α β γ ζ σ : ℝ) (S : ℝ → MicroState 2) :
    (∀ t, HasDerivAt S (ouBSigmaCLM α β γ ζ ε (S t) + ouForcingSigma σ ε) t) ↔
      (∀ t, HasDerivAt (fun s ↦ ouCovMatrix (S s))
        (ouDriftMatrix α β γ ζ ε * ouCovMatrix (S t) +
          ouCovMatrix (S t) * (ouDriftMatrix α β γ ζ ε)ᵀ +
          ouDiffusionMatrix σ ε * (ouDiffusionMatrix σ ε)ᵀ) t) := by
  refine ⟨fun hS t ↦ (ouCovMatrixCLM.hasFDerivAt.comp_hasDerivAt t (hS t)).congr_deriv
    (ouCovMatrix_ouBSigmaCLM_add_ouForcingSigma hε α β γ ζ σ (S t)), fun hP t ↦ ?_⟩
  have hd := covExtractCLM.hasFDerivAt.comp_hasDerivAt t (hP t)
  rw [show (covExtractCLM ∘ fun s ↦ ouCovMatrix (S s)) = S from
    funext fun s ↦ covExtractCLM_ouCovMatrix (S s)] at hd
  exact hd.congr_deriv (by
    rw [← ouCovMatrix_ouBSigmaCLM_add_ouForcingSigma hε α β γ ζ σ (S t)]
    exact covExtractCLM_ouCovMatrix _)

/-- `Matrix.ouCovariance A B S₀` solves `P'(t) = A * P(t) + P(t) * Aᵀ + B * Bᵀ` on `ℝ`. -/
theorem hasDerivAt_ouCovariance {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S₀ : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (Matrix.ouCovariance A B S₀)
      (A * Matrix.ouCovariance A B S₀ t + Matrix.ouCovariance A B S₀ t * Aᵀ + B * Bᵀ) t := by
  have hd := (Matrix.hasDerivAt_exp_smul_mul_exp_smul_transpose A S₀ t).add
    (Matrix.hasDerivAt_continuousControllabilityGramian A B t)
  rw [show ((fun s ↦ NormedSpace.exp (s • A) * S₀ * NormedSpace.exp (s • Aᵀ)) +
      Matrix.continuousControllabilityGramian A B) = Matrix.ouCovariance A B S₀ from
    funext fun s ↦ (Matrix.ouCovariance_def A B S₀ s).symm] at hd
  refine hd.congr_deriv ?_
  rw [Matrix.ouCovariance_def, Matrix.mul_add, Matrix.add_mul,
    eq_add_of_sub_eq (Matrix.mul_continuousControllabilityGramian_add_mul_transpose A B t).symm]
  abel

/-- **Bridge from the 3-component covariance ODE to `Matrix.ouCovariance`**: for `0 < ε`, any
solution `S` of `S' = ouBSigmaCLM α β γ ζ ε S + ouForcingSigma σ ε` with `S 0 = S₀` satisfies
`ouCovMatrix (S t) = Matrix.ouCovariance D G (ouCovMatrix S₀) t`. -/
theorem ouCovMatrix_eq_ouCovariance_of_hasDerivAt {ε : ℝ} (hε : 0 < ε) (α β γ ζ σ : ℝ)
    {S₀ : MicroState 2} {S : ℝ → MicroState 2} (hS₀ : S 0 = S₀)
    (hS : ∀ t, HasDerivAt S (ouBSigmaCLM α β γ ζ ε (S t) + ouForcingSigma σ ε) t) (t : ℝ) :
    ouCovMatrix (S t) = Matrix.ouCovariance (ouDriftMatrix α β γ ζ ε) (ouDiffusionMatrix σ ε)
      (ouCovMatrix S₀) t := by
  let D := ouDriftMatrix α β γ ζ ε; let G := ouDiffusionMatrix σ ε; let P₀ := ouCovMatrix S₀
  let sylv : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ D * X + X * Dᵀ
        map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel
        map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, smul_add]; rfl }
  obtain ⟨U, _, huniq⟩ := sylv.existsUnique_hasDerivAt_add (f := fun _ ↦ G * Gᵀ)
    continuous_const P₀ 0
  have h1 : (fun s ↦ ouCovMatrix (S s)) = U :=
    huniq _ ⟨by dsimp; rw [hS₀], (hasDerivAt_ouCovMatrix_iff hε α β γ ζ σ S).mp hS⟩
  have h2 : Matrix.ouCovariance D G P₀ = U :=
    huniq _ ⟨Matrix.ouCovariance_zero D G P₀, hasDerivAt_ouCovariance D G P₀⟩
  exact congrFun (h1.trans h2.symm) t

/-- ODE-averaging scalar rate `λ_{Σ,ε} = 2α + ⟪p_Σ, A_Σ(ε)⁻¹ q_Σ⟫` of the homogeneous covariance
system. -/
def ouLambdaSigmaEps (α β γ ζ ε : ℝ) : ℝ :=
  reducedLambda (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε)
/-- Definitional unfolding of `ouLambdaSigmaEps`. -/
theorem ouLambdaSigmaEps_def (α β γ ζ ε : ℝ) :
    ouLambdaSigmaEps α β γ ζ ε =
      reducedLambda (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) := rfl

/-- Exact determinant `(ouASigma α β γ ζ ε).det = 2 * ((ε * α + ζ) * ζ - γ * β * ε)`. -/
theorem det_ouASigma (α β γ ζ ε : ℝ) :
    (ouASigma α β γ ζ ε).det = 2 * ((ε * α + ζ) * ζ - γ * β * ε) := by
  rw [Matrix.det_fin_two]
  simp only [ouASigma_apply_zero_zero, ouASigma_apply_one_one, ouASigma_apply_zero_one,
    ouASigma_apply_one_zero]; ring

/-- `ouASigma α β γ ζ ε` is invertible (`IsUnit`) iff `(ε * α + ζ) * ζ - γ * β * ε ≠ 0`. -/
theorem isUnit_ouASigma_iff {α β γ ζ ε : ℝ} :
    IsUnit (ouASigma α β γ ζ ε) ↔ (ε * α + ζ) * ζ - γ * β * ε ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_ouASigma]
  exact mul_ne_zero_iff.trans (and_iff_right two_ne_zero)

/-- Explicit `2 × 2` inverse of `ouASigma α β γ ζ ε` whenever `(ε * α + ζ) * ζ - γ * β * ε ≠ 0`. -/
theorem ouASigma_inv_eq {α β γ ζ ε : ℝ} (hdet : (ε * α + ζ) * ζ - γ * β * ε ≠ 0) :
    (ouASigma α β γ ζ ε)⁻¹ = (ouASigma α β γ ζ ε).det⁻¹ •
      Matrix.of ![![-(2 * ζ), β * ε], ![2 * γ, -(α * ε + ζ)]] := by
  have hd : (ouASigma α β γ ζ ε).det ≠ 0 := by
    rw [det_ouASigma]; exact mul_ne_zero two_ne_zero hdet
  refine Matrix.inv_eq_right_inv ?_
  have hprod : ouASigma α β γ ζ ε * Matrix.of ![![-(2 * ζ), β * ε], ![2 * γ, -(α * ε + ζ)]] =
      (ouASigma α β γ ζ ε).det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [det_ouASigma]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ouASigma] <;> ring
  rw [Matrix.mul_smul, hprod, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- **Exact rational formula for `ouLambdaSigmaEps`**: when `(ε * α + ζ) * ζ - γ * β * ε ≠ 0`,
`ouLambdaSigmaEps α β γ ζ ε = 2 * α - (2 * β * γ * ζ) / ((ε * α + ζ) * ζ - γ * β * ε)`. -/
theorem ouLambdaSigmaEps_eq {α β γ ζ ε : ℝ} (hdet : (ε * α + ζ) * ζ - γ * β * ε ≠ 0) :
    ouLambdaSigmaEps α β γ ζ ε = 2 * α - (2 * β * γ * ζ) / ((ε * α + ζ) * ζ - γ * β * ε) := by
  rw [ouLambdaSigmaEps_def, reducedLambda_def, ouASigma_inv_eq hdet, det_ouASigma,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [ouPSigma_apply_zero, ouPSigma_apply_one, RCLike.inner_apply, conj_trivial,
    mul_zero, add_zero, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two,
    ouQSigma_apply_zero, ouQSigma_apply_one, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hdet]; ring

/-- **Exact difference identity `λ_Σ - λ_{Σ,ε}`** when `ζ ≠ 0` and
`(ε * α + ζ) * ζ - γ * β * ε ≠ 0`. -/
theorem ouLambdaSigma_sub_ouLambdaSigmaEps {α β γ ζ ε : ℝ} (hζ : ζ ≠ 0)
    (hdet : (ε * α + ζ) * ζ - γ * β * ε ≠ 0) :
    ouLambdaSigma α β γ ζ - ouLambdaSigmaEps α β γ ζ ε =
      -(2 * β * γ / ζ) * ((α * ζ - γ * β) * ε) / ((α * ζ - γ * β) * ε + ζ ^ 2) := by
  have hden : (α * ζ - γ * β) * ε + ζ ^ 2 = (ε * α + ζ) * ζ - γ * β * ε := by ring
  rw [ouLambdaSigma_def, ouLambdaSigmaEps_eq hdet, hden, eq_comm]
  refine (div_eq_iff hdet).mpr ?_
  have hcancel : (2 * (α - β * γ / ζ) - (2 * α - 2 * β * γ * ζ / ((ε * α + ζ) * ζ - γ * β * ε))) *
      ((ε * α + ζ) * ζ - γ * β * ε) =
      -(2 * β * γ / ζ) * ((ε * α + ζ) * ζ - γ * β * ε) + 2 * β * γ * ζ := by
    have h1 : 2 * (α - β * γ / ζ) - (2 * α - 2 * β * γ * ζ / ((ε * α + ζ) * ζ - γ * β * ε)) =
        -(2 * β * γ / ζ) + 2 * β * γ * ζ / ((ε * α + ζ) * ζ - γ * β * ε) := by ring
    rw [h1, add_mul, div_mul_cancel₀ _ hdet]
  rw [hcancel]; field_simp [hζ]; ring

/-- **Zero-noise-scale limit `ε → 0` of `ouLambdaSigmaEps`** when `ζ ≠ 0`. -/
theorem tendsto_ouLambdaSigmaEps_nhds_zero {ζ : ℝ} (hζ : ζ ≠ 0) (α β γ : ℝ) :
    Tendsto (ouLambdaSigmaEps α β γ ζ) (𝓝 0) (𝓝 (ouLambdaSigma α β γ ζ)) := by
  let den : ℝ → ℝ := fun ε ↦ (ε * α + ζ) * ζ - γ * β * ε
  have hden_cont : Continuous den := by dsimp [den]; fun_prop
  have hden0 : den 0 = ζ ^ 2 := by simp [den, sq]
  have hden0_ne : den 0 ≠ 0 := by rw [hden0]; exact pow_ne_zero 2 hζ
  let rat : ℝ → ℝ := fun ε ↦ 2 * α - (2 * β * γ * ζ) / den ε
  have hrat_at : ContinuousAt rat 0 :=
    continuousAt_const.sub (continuousAt_const.div hden_cont.continuousAt hden0_ne)
  have hrat0 : rat 0 = ouLambdaSigma α β γ ζ := by
    dsimp [rat]; rw [hden0, ouLambdaSigma_def]; field_simp [hζ]
  have heq : rat =ᶠ[𝓝 0] ouLambdaSigmaEps α β γ ζ := by
    filter_upwards [hden_cont.continuousAt.eventually_ne hden0_ne] with ε hε
    exact (ouLambdaSigmaEps_eq hε).symm
  rw [← hrat0]; exact hrat_at.tendsto.congr' heq

end CovarianceMomentODE

/-! ### Part 3: SDE Coupling Operators, Standing Assumptions, and Block Inverse of `B_Σ` -/

section SdeCouplingAndBlockInverse

/-- Five-dimensional Euclidean micro-moment state `(m_x, m_y, Σ_x, Σ_{xy}, Σ_y)`. -/
abbrev MomentMicroState : Type := EuclideanSpace ℝ (Fin 5)
/-- Two-dimensional Euclidean macro-moment state `(M_X, S_X)`. -/
abbrev MomentMacroState : Type := EuclideanSpace ℝ (Fin 2)
/-- Extracts the mean components `(m_x, m_y)` from `u : MomentMicroState` into `MicroState 1`. -/
def momentToMean (u : MomentMicroState) : MicroState 1 :=
  mkMicroState (u 0) (WithLp.toLp 2 ![u 1])
/-- Definitional unfolding of `momentToMean`. -/
theorem momentToMean_def (u : MomentMicroState) :
    momentToMean u = mkMicroState (u 0) (WithLp.toLp 2 ![u 1]) := rfl
@[simp, grind =] theorem restrictClassical_momentToMean (u : MomentMicroState) :
    restrictClassical (momentToMean u) = u 0 := rfl
@[simp, grind =] theorem fastProjClassical_momentToMean_zero (u : MomentMicroState) :
    fastProjClassical (momentToMean u) 0 = u 1 := rfl
/-- Extracts the covariance components `(Σ_x, (Σ_{xy}, Σ_y))` from `u : MomentMicroState`. -/
def momentToCov (u : MomentMicroState) : MicroState 2 :=
  mkMicroState (u 2) (WithLp.toLp 2 ![u 3, u 4])
/-- Definitional unfolding of `momentToCov`. -/
theorem momentToCov_def (u : MomentMicroState) :
    momentToCov u = mkMicroState (u 2) (WithLp.toLp 2 ![u 3, u 4]) := rfl
@[simp, grind =] theorem restrictClassical_momentToCov (u : MomentMicroState) :
    restrictClassical (momentToCov u) = u 2 := rfl
@[simp, grind =] theorem fastProjClassical_momentToCov_zero (u : MomentMicroState) :
    fastProjClassical (momentToCov u) 0 = u 3 := rfl
@[simp, grind =] theorem fastProjClassical_momentToCov_one (u : MomentMicroState) :
    fastProjClassical (momentToCov u) 1 = u 4 := rfl
/-- Reassembles `m : MicroState 1` and `s : MicroState 2` into `MomentMicroState`. -/
def mkMomentMicroState (m : MicroState 1) (s : MicroState 2) : MomentMicroState :=
  WithLp.toLp 2 ![restrictClassical m, fastProjClassical m 0,
    restrictClassical s, fastProjClassical s 0, fastProjClassical s 1]
/-- Definitional unfolding of `mkMomentMicroState`. -/
theorem mkMomentMicroState_def (m : MicroState 1) (s : MicroState 2) :
    mkMomentMicroState m s = WithLp.toLp 2 ![restrictClassical m, fastProjClassical m 0,
      restrictClassical s, fastProjClassical s 0, fastProjClassical s 1] := rfl
@[simp, grind =] theorem momentToMean_mkMomentMicroState (m : MicroState 1) (s : MicroState 2) :
    momentToMean (mkMomentMicroState m s) = m :=
  microState_ext rfl (by ext i; fin_cases i; rfl)
@[simp, grind =] theorem momentToCov_mkMomentMicroState (m : MicroState 1) (s : MicroState 2) :
    momentToCov (mkMomentMicroState m s) = s :=
  microState_ext rfl (by ext i; fin_cases i <;> rfl)
@[simp, grind =] theorem mkMomentMicroState_eta (u : MomentMicroState) :
    mkMomentMicroState (momentToMean u) (momentToCov u) = u := by ext i; fin_cases i <;> rfl

/-- Orthogonal norm decomposition `‖mkMomentMicroState m s‖² = ‖m‖² + ‖s‖²`. -/
@[simp, grind =] theorem norm_mkMomentMicroState_sq (m : MicroState 1) (s : MicroState 2) :
    ‖mkMomentMicroState m s‖ ^ 2 = ‖m‖ ^ 2 + ‖s‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five, norm_microState_sq m, norm_microState_sq s,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [mkMomentMicroState_def, Real.norm_eq_abs, sq_abs]; ring

/-- SDE restriction operator `R_{\mathrm{SDE}}(m_x, m_y, Σ_x, Σ_{xy}, Σ_y) = (m_x, Σ_x)`. -/
def ouSdeRestrict : MomentMicroState →L[ℝ] MomentMacroState :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 ![u 0, u 2]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
/-- Definitional unfolding of `ouSdeRestrict` on a micro-moment vector `u`. -/
theorem ouSdeRestrict_def (u : MomentMicroState) :
    ouSdeRestrict u = WithLp.toLp 2 ![u 0, u 2] := rfl
@[simp, grind =] theorem ouSdeRestrict_apply_zero (u : MomentMicroState) :
    ouSdeRestrict u 0 = u 0 := rfl
@[simp, grind =] theorem ouSdeRestrict_apply_one (u : MomentMicroState) :
    ouSdeRestrict u 1 = u 2 := rfl

/-- Complementary SDE fast-moment projection `(m_y, Σ_{xy}, Σ_y)`. -/
def ouSdeFastProj : MomentMicroState →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 ![u 1, u 3, u 4]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
/-- Definitional unfolding of `ouSdeFastProj` on a micro-moment vector `u`. -/
theorem ouSdeFastProj_def (u : MomentMicroState) :
    ouSdeFastProj u = WithLp.toLp 2 ![u 1, u 3, u 4] := rfl
@[simp, grind =] theorem ouSdeFastProj_apply_zero (u : MomentMicroState) :
    ouSdeFastProj u 0 = u 1 := rfl
@[simp, grind =] theorem ouSdeFastProj_apply_one (u : MomentMicroState) :
    ouSdeFastProj u 1 = u 3 := rfl
@[simp, grind =] theorem ouSdeFastProj_apply_two (u : MomentMicroState) :
    ouSdeFastProj u 2 = u 4 := rfl

/-- SDE matching operator `(M_X, m_y, S_X, Σ_{xy}, Σ_y)`. -/
def ouSdeMatching (U : MomentMacroState) (u : MomentMicroState) : MomentMicroState :=
  WithLp.toLp 2 ![U 0, u 1, U 1, u 3, u 4]
/-- Definitional unfolding of `ouSdeMatching`. -/
theorem ouSdeMatching_def (U : MomentMacroState) (u : MomentMicroState) :
    ouSdeMatching U u = WithLp.toLp 2 ![U 0, u 1, U 1, u 3, u 4] := rfl
@[simp, grind =] theorem ouSdeMatching_apply_zero (U : MomentMacroState) (u : MomentMicroState) :
    ouSdeMatching U u 0 = U 0 := rfl
@[simp, grind =] theorem ouSdeMatching_apply_one (U : MomentMacroState) (u : MomentMicroState) :
    ouSdeMatching U u 1 = u 1 := rfl
@[simp, grind =] theorem ouSdeMatching_apply_two (U : MomentMacroState) (u : MomentMicroState) :
    ouSdeMatching U u 2 = U 1 := rfl
@[simp, grind =] theorem ouSdeMatching_apply_three (U : MomentMacroState) (u : MomentMicroState) :
    ouSdeMatching U u 3 = u 3 := rfl
@[simp, grind =] theorem ouSdeMatching_apply_four (U : MomentMacroState) (u : MomentMicroState) :
    ouSdeMatching U u 4 = u 4 := rfl

/-- SDE initial-condition lifting operator `(M_X, m_{y,0}, S_X, Σ_{xy,0}, Σ_{y,0})`. -/
def ouSdeLifting (u₀ : MomentMicroState) (U : MomentMacroState) : MomentMicroState :=
  WithLp.toLp 2 ![U 0, u₀ 1, U 1, u₀ 3, u₀ 4]
/-- Definitional unfolding of `ouSdeLifting`. -/
theorem ouSdeLifting_def (u₀ : MomentMicroState) (U : MomentMacroState) :
    ouSdeLifting u₀ U = WithLp.toLp 2 ![U 0, u₀ 1, U 1, u₀ 3, u₀ 4] := rfl
@[simp, grind =] theorem ouSdeLifting_apply_zero (u₀ : MomentMicroState) (U : MomentMacroState) :
    ouSdeLifting u₀ U 0 = U 0 := rfl
@[simp, grind =] theorem ouSdeLifting_apply_one (u₀ : MomentMicroState) (U : MomentMacroState) :
    ouSdeLifting u₀ U 1 = u₀ 1 := rfl
@[simp, grind =] theorem ouSdeLifting_apply_two (u₀ : MomentMicroState) (U : MomentMacroState) :
    ouSdeLifting u₀ U 2 = U 1 := rfl
@[simp, grind =] theorem ouSdeLifting_apply_three (u₀ : MomentMicroState) (U : MomentMacroState) :
    ouSdeLifting u₀ U 3 = u₀ 3 := rfl
@[simp, grind =] theorem ouSdeLifting_apply_four (u₀ : MomentMicroState) (U : MomentMacroState) :
    ouSdeLifting u₀ U 4 = u₀ 4 := rfl

/-- Restricting `ouSdeMatching U u` recovers `U`. -/
@[simp, grind =] theorem ouSdeRestrict_ouSdeMatching (U : MomentMacroState)
    (u : MomentMicroState) : ouSdeRestrict (ouSdeMatching U u) = U := by ext i; fin_cases i <;> rfl
/-- Restricting `ouSdeLifting u₀ U` recovers `U`. -/
@[simp, grind =] theorem ouSdeRestrict_ouSdeLifting (u₀ : MomentMicroState)
    (U : MomentMacroState) : ouSdeRestrict (ouSdeLifting u₀ U) = U := by ext i; fin_cases i <;> rfl
/-- Matching `u` with its own restriction `ouSdeRestrict u` recovers `u`. -/
@[simp, grind =] theorem ouSdeMatching_ouSdeRestrict_self (u : MomentMicroState) :
    ouSdeMatching (ouSdeRestrict u) u = u := by ext i; fin_cases i <;> rfl

/-- **Continuity bound for `ouSdeMatching`**: `‖ouSdeMatching U u‖ ≤ ‖U‖ + ‖ouSdeFastProj u‖`. -/
theorem norm_ouSdeMatching_le (U : MomentMacroState) (u : MomentMicroState) :
    ‖ouSdeMatching U u‖ ≤ ‖U‖ + ‖ouSdeFastProj u‖ := by
  let vSlow : MomentMicroState := WithLp.toLp 2 ![U 0, 0, U 1, 0, 0]
  let vFast : MomentMicroState := WithLp.toLp 2 ![0, u 1, 0, u 3, u 4]
  have hsplit : ouSdeMatching U u = vSlow + vFast := by
    ext i; fin_cases i <;> simp [ouSdeMatching, vSlow, vFast]
  have hSlow_sq : ‖vSlow‖ ^ 2 = ‖U‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [vSlow]
  have hFast_sq : ‖vFast‖ ^ 2 = ‖ouSdeFastProj u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [vFast]
  rw [hsplit, ← (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSlow_sq,
    ← (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hFast_sq]
  exact norm_add_le vSlow vFast

/-- Standing parameter assumptions for the multiscale OU covariance system. -/
def HasOUCovarianceAssumptions (α β γ ζ μMin : ℝ) : Prop :=
  (∀ ε ∈ Set.Ioo (0 : ℝ) 1, HasSpectralMargin (ouASigma α β γ ζ ε) μMin) ∧
    ouLambdaSigma α β γ ζ ≠ 0 ∧ (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ouLambdaSigmaEps α β γ ζ ε ≠ 0)
/-- Definitional unfolding of `HasOUCovarianceAssumptions`. -/
theorem hasOUCovarianceAssumptions_def (α β γ ζ μMin : ℝ) :
    HasOUCovarianceAssumptions α β γ ζ μMin =
      ((∀ ε ∈ Set.Ioo (0 : ℝ) 1, HasSpectralMargin (ouASigma α β γ ζ ε) μMin) ∧
        ouLambdaSigma α β γ ζ ≠ 0 ∧
        (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ouLambdaSigmaEps α β γ ζ ε ≠ 0)) := rfl
/-- Equational characterization of `HasOUCovarianceAssumptions`. -/
@[simp, grind =] theorem hasOUCovarianceAssumptions_iff {α β γ ζ μMin : ℝ} :
    HasOUCovarianceAssumptions α β γ ζ μMin ↔
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, HasSpectralMargin (ouASigma α β γ ζ ε) μMin) ∧
        ouLambdaSigma α β γ ζ ≠ 0 ∧
        (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ouLambdaSigmaEps α β γ ζ ε ≠ 0) := Iff.rfl

/-- Explicit Schur-complement `2 × 2` block inverse matrix of `ouBSigmaBlock α β γ ζ ε`. -/
def ouBSigmaInvBlock (α β γ ζ ε : ℝ) : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ :=
  (ouLambdaSigmaEps α β γ ζ ε)⁻¹ • Matrix.fromBlocks (1 : Matrix Unit Unit ℝ)
    (ε • (Matrix.of (fun _ : Unit ↦ fun j : Fin 2 ↦ ouPSigma β j) * (ouASigma α β γ ζ ε)⁻¹))
    ((ouASigma α β γ ζ ε)⁻¹ * Matrix.of (fun i : Fin 2 ↦ fun _ : Unit ↦ ouQSigma γ i))
    (-(ε * ouLambdaSigmaEps α β γ ζ ε) • (ouASigma α β γ ζ ε)⁻¹ +
      ε • ((ouASigma α β γ ζ ε)⁻¹ * Matrix.of (fun i : Fin 2 ↦ fun _ : Unit ↦ ouQSigma γ i) *
        Matrix.of (fun _ : Unit ↦ fun j : Fin 2 ↦ ouPSigma β j) * (ouASigma α β γ ζ ε)⁻¹))
/-- Definitional unfolding of `ouBSigmaInvBlock`. -/
theorem ouBSigmaInvBlock_def (α β γ ζ ε : ℝ) :
    ouBSigmaInvBlock α β γ ζ ε =
      (ouLambdaSigmaEps α β γ ζ ε)⁻¹ • Matrix.fromBlocks (1 : Matrix Unit Unit ℝ)
        (ε • (Matrix.of (fun _ : Unit ↦ fun j : Fin 2 ↦ ouPSigma β j) * (ouASigma α β γ ζ ε)⁻¹))
        ((ouASigma α β γ ζ ε)⁻¹ * Matrix.of (fun i : Fin 2 ↦ fun _ : Unit ↦ ouQSigma γ i))
        (-(ε * ouLambdaSigmaEps α β γ ζ ε) • (ouASigma α β γ ζ ε)⁻¹ +
          ε • ((ouASigma α β γ ζ ε)⁻¹ * Matrix.of (fun i : Fin 2 ↦ fun _ : Unit ↦ ouQSigma γ i) *
            Matrix.of (fun _ : Unit ↦ fun j : Fin 2 ↦ ouPSigma β j) *
            (ouASigma α β γ ζ ε)⁻¹)) := rfl

/-- Explicit continuous linear inverse operator of `ouBSigmaCLM α β γ ζ ε` on `MicroState 2`. -/
def ouBSigmaInvCLM (α β γ ζ ε : ℝ) : MicroState 2 →L[ℝ] MicroState 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        let sx := restrictClassical v
        let sy := fastProjClassical v
        let AinvCLM := Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹
        let qss := AinvCLM (ouQSigma γ)
        let lam := ouLambdaSigmaEps α β γ ζ ε
        let c := inner ℝ (ouPSigma β) (AinvCLM sy)
        lam⁻¹ • mkMicroState (sx + ε * c) (sx • qss - (ε * lam) • AinvCLM sy + (ε * c) • qss)
      map_add' := fun u v ↦ by
        simp only [restrictClassical_add, fastProjClassical_add, map_add, inner_add_right]
        exact microState_ext (by simp; ring) (by ext i; simp; ring)
      map_smul' := fun r v ↦ by
        simp only [restrictClassical_smul, fastProjClassical_smul, map_smul, inner_smul_right,
          RingHom.id_apply]
        exact microState_ext (by simp; ring) (by ext i; simp; ring) }
/-- Evaluation formula for `ouBSigmaInvCLM` on `mkMicroState sx sy`. -/
theorem ouBSigmaInvCLM_mkMicroState (α β γ ζ ε sx : ℝ) (sy : EuclideanSpace ℝ (Fin 2)) :
    ouBSigmaInvCLM α β γ ζ ε (mkMicroState sx sy) =
      (ouLambdaSigmaEps α β γ ζ ε)⁻¹ • mkMicroState
        (sx + ε * inner ℝ (ouPSigma β) (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹ sy))
        (sx • Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹ (ouQSigma γ) -
          (ε * ouLambdaSigmaEps α β γ ζ ε) •
            Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹ sy +
          (ε * inner ℝ (ouPSigma β)
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹ sy)) •
            Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹ (ouQSigma γ)) := rfl

private lemma pRow_mul_Ainv_mul_qCol_apply (α β γ ζ ε : ℝ) :
    (Matrix.of (fun _ : Unit ↦ fun j : Fin 2 ↦ ouPSigma β j) * (ouASigma α β γ ζ ε)⁻¹ *
      Matrix.of (fun i : Fin 2 ↦ fun _ : Unit ↦ ouQSigma γ i)) () () =
      ouLambdaSigmaEps α β γ ζ ε - 2 * α := by
  rw [ouLambdaSigmaEps_def, reducedLambda_def, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial]; ring

/-- **Explicit Schur-complement block inverse of `B_Σ`**: when `ε ≠ 0`, `IsUnit (ouASigma ...)`,
and `ouLambdaSigmaEps α β γ ζ ε ≠ 0`, `ouBSigmaInvBlock` is the two-sided matrix inverse of
`ouBSigmaBlock`, and `ouBSigmaInvCLM` is the two-sided operator inverse of `ouBSigmaCLM`. -/
theorem lemma_inverse_B_Sigma {α β γ ζ ε : ℝ} (hε : ε ≠ 0)
    (hA : IsUnit (ouASigma α β γ ζ ε)) (hlam : ouLambdaSigmaEps α β γ ζ ε ≠ 0) :
    ouBSigmaBlock α β γ ζ ε * ouBSigmaInvBlock α β γ ζ ε = 1 ∧
      ouBSigmaInvBlock α β γ ζ ε * ouBSigmaBlock α β γ ζ ε = 1 ∧
      IsUnit (ouBSigmaBlock α β γ ζ ε) ∧
      (ouBSigmaBlock α β γ ζ ε)⁻¹ = ouBSigmaInvBlock α β γ ζ ε ∧
      (∀ v : MicroState 2, ouBSigmaCLM α β γ ζ ε (ouBSigmaInvCLM α β γ ζ ε v) = v) ∧
      (∀ v : MicroState 2, ouBSigmaInvCLM α β γ ζ ε (ouBSigmaCLM α β γ ζ ε v) = v) := by
  let pRow : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ j ↦ ouPSigma β j
  let qCol : Matrix (Fin 2) Unit ℝ := Matrix.of fun i _ ↦ ouQSigma γ i
  have hA_det : IsUnit (ouASigma α β γ ζ ε).det :=
    (Matrix.isUnit_iff_isUnit_det (ouASigma α β γ ζ ε)).mp hA
  have hAAinv : ouASigma α β γ ζ ε * (ouASigma α β γ ζ ε)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hA_det
  have hAinvA : (ouASigma α β γ ζ ε)⁻¹ * ouASigma α β γ ζ ε = 1 :=
    Matrix.nonsing_inv_mul _ hA_det
  have hQCol : (Matrix.of fun i : Fin 2 ↦ fun _ : Unit ↦ ouQSigma γ i / ε) = ε⁻¹ • qCol := by
    ext i u; simp [qCol, div_eq_mul_inv, mul_comm]
  have hpAq : pRow * ((ouASigma α β γ ζ ε)⁻¹ * qCol) =
      Matrix.of fun _ _ : Unit ↦ ouLambdaSigmaEps α β γ ζ ε - 2 * α := by
    ext u w; cases u; cases w; rw [← Matrix.mul_assoc]; exact pRow_mul_Ainv_mul_qCol_apply α β γ ζ ε
  have hmulR : ouBSigmaBlock α β γ ζ ε * ouBSigmaInvBlock α β γ ζ ε = 1 := by
    rw [ouBSigmaBlock_def, ouBSigmaInvBlock_def, hQCol, Matrix.mul_smul,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
    have hb11 : (ouLambdaSigmaEps α β γ ζ ε)⁻¹ •
        ((Matrix.of fun _ _ : Unit ↦ 2 * α) * 1 + pRow * ((ouASigma α β γ ζ ε)⁻¹ * qCol)) = 1 := by
      rw [Matrix.mul_one, hpAq]; ext u w; cases u; cases w; simp [inv_mul_cancel₀ hlam]
    have hb12 : (ouLambdaSigmaEps α β γ ζ ε)⁻¹ •
        ((Matrix.of fun _ _ : Unit ↦ 2 * α) * (ε • (pRow * (ouASigma α β γ ζ ε)⁻¹)) +
        pRow * (-(ε * ouLambdaSigmaEps α β γ ζ ε) • (ouASigma α β γ ζ ε)⁻¹ +
          ε • ((ouASigma α β γ ζ ε)⁻¹ * qCol * pRow * (ouASigma α β γ ζ ε)⁻¹))) = 0 := by
      have h1 : (Matrix.of fun _ _ : Unit ↦ 2 * α) * (ε • (pRow * (ouASigma α β γ ζ ε)⁻¹)) =
          (2 * α * ε) • (pRow * (ouASigma α β γ ζ ε)⁻¹) := by
        ext u j; cases u; simp [Matrix.mul_apply]; ring
      have h2 : pRow * ((ouASigma α β γ ζ ε)⁻¹ * qCol * pRow * (ouASigma α β γ ζ ε)⁻¹) =
          (ouLambdaSigmaEps α β γ ζ ε - 2 * α) • (pRow * (ouASigma α β γ ζ ε)⁻¹) := by
        have hassoc : pRow * ((ouASigma α β γ ζ ε)⁻¹ * qCol * pRow * (ouASigma α β γ ζ ε)⁻¹) =
            (pRow * ((ouASigma α β γ ζ ε)⁻¹ * qCol)) * (pRow * (ouASigma α β γ ζ ε)⁻¹) := by
          simp [Matrix.mul_assoc]
        rw [hassoc, hpAq]; ext u j; cases u; simp [Matrix.mul_apply]
      rw [h1, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, h2, smul_smul]
      ext u j; cases u
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul]; ring
    have hb21 : (ouLambdaSigmaEps α β γ ζ ε)⁻¹ •
        ((ε⁻¹ • qCol) * (1 : Matrix Unit Unit ℝ) +
          (-(ε⁻¹ • ouASigma α β γ ζ ε)) * ((ouASigma α β γ ζ ε)⁻¹ * qCol)) = 0 := by
      have hsub : (-(ε⁻¹ • ouASigma α β γ ζ ε)) * ((ouASigma α β γ ζ ε)⁻¹ * qCol) =
          -(ε⁻¹ • qCol) := by
        rw [Matrix.neg_mul, Matrix.smul_mul, ← Matrix.mul_assoc, hAAinv, Matrix.one_mul]
      rw [Matrix.mul_one, hsub, add_neg_cancel, smul_zero]
    have hb22 : (ouLambdaSigmaEps α β γ ζ ε)⁻¹ •
        ((ε⁻¹ • qCol) * (ε • (pRow * (ouASigma α β γ ζ ε)⁻¹)) +
          (-(ε⁻¹ • ouASigma α β γ ζ ε)) *
            (-(ε * ouLambdaSigmaEps α β γ ζ ε) • (ouASigma α β γ ζ ε)⁻¹ +
              ε • ((ouASigma α β γ ζ ε)⁻¹ * qCol * pRow * (ouASigma α β γ ζ ε)⁻¹))) = 1 := by
      have h1 : (ε⁻¹ • qCol) * (ε • (pRow * (ouASigma α β γ ζ ε)⁻¹)) =
          qCol * (pRow * (ouASigma α β γ ζ ε)⁻¹) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hε, one_smul]
      have h2 : (-(ε⁻¹ • ouASigma α β γ ζ ε)) *
          (-(ε * ouLambdaSigmaEps α β γ ζ ε) • (ouASigma α β γ ζ ε)⁻¹) =
          (ouLambdaSigmaEps α β γ ζ ε) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, neg_smul, smul_neg, neg_neg,
          smul_smul, hAAinv]; congr 1; field_simp [hε]
      have h3 : (-(ε⁻¹ • ouASigma α β γ ζ ε)) *
          (ε • ((ouASigma α β γ ζ ε)⁻¹ * qCol * pRow * (ouASigma α β γ ζ ε)⁻¹)) =
          -(qCol * (pRow * (ouASigma α β γ ζ ε)⁻¹)) := by
        rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hε,
          one_smul]; congr 1
        calc
          ouASigma α β γ ζ ε * ((ouASigma α β γ ζ ε)⁻¹ * qCol * pRow * (ouASigma α β γ ζ ε)⁻¹)
            = (ouASigma α β γ ζ ε * (ouASigma α β γ ζ ε)⁻¹) * qCol *
                (pRow * (ouASigma α β γ ζ ε)⁻¹) := by simp [Matrix.mul_assoc]
          _ = qCol * (pRow * (ouASigma α β γ ζ ε)⁻¹) := by rw [hAAinv, Matrix.one_mul]
      rw [h1, Matrix.mul_add, h2, h3]
      have hcancel_q : qCol * (pRow * (ouASigma α β γ ζ ε)⁻¹) +
          (ouLambdaSigmaEps α β γ ζ ε • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            -(qCol * (pRow * (ouASigma α β γ ζ ε)⁻¹))) =
          ouLambdaSigmaEps α β γ ζ ε • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by abel
      rw [hcancel_q, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    rw [hb11, hb12, hb21, hb22, Matrix.fromBlocks_one]
  have hUnitB : IsUnit (ouBSigmaBlock α β γ ζ ε) :=
    isUnit_iff_exists_inv.mpr ⟨ouBSigmaInvBlock α β γ ζ ε, hmulR⟩
  have hInvB : (ouBSigmaBlock α β γ ζ ε)⁻¹ = ouBSigmaInvBlock α β γ ζ ε :=
    Matrix.inv_eq_right_inv hmulR
  have hmulL : ouBSigmaInvBlock α β γ ζ ε * ouBSigmaBlock α β γ ζ ε = 1 := by
    rw [← hInvB]; exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnitB)
  have hCLM_right : ∀ w : EuclideanSpace ℝ (Fin 2),
      Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹ w) = w :=
    Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply (isUnit_iff_ne_zero.mp hA_det)
  have hCLM_left : ∀ w : EuclideanSpace ℝ (Fin 2),
      Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε) w) = w := fun w ↦ by
    have hcomp : (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)) = 1 := by
      rw [← ContinuousLinearMap.mul_def, ← map_mul, hAinvA, map_one]
    exact congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ T w) hcomp
  have hInner_qss : inner ℝ (ouPSigma β)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹ (ouQSigma γ)) =
      ouLambdaSigmaEps α β γ ζ ε - 2 * α := by rw [ouLambdaSigmaEps_def, reducedLambda_def]; ring
  have hOpR : ∀ v : MicroState 2,
      ouBSigmaCLM α β γ ζ ε (ouBSigmaInvCLM α β γ ζ ε v) = v := fun v ↦ by
    rw [← mkMicroState_eta v, ouBSigmaInvCLM_mkMicroState, map_smul, ouBSigmaCLM_def,
      multiscaleCLM_mkMicroState]
    apply microState_ext
    · simp only [restrictClassical_smul, restrictClassical_mkMicroState, inner_add_right,
        inner_sub_right, inner_smul_right, hInner_qss]; field_simp [hlam]; ring
    · simp only [fastProjClassical_smul, fastProjClassical_mkMicroState, map_add, map_sub,
        map_smul, hCLM_right]
      ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
      field_simp [hε, hlam]; ring
  have hOpL : ∀ v : MicroState 2,
      ouBSigmaInvCLM α β γ ζ ε (ouBSigmaCLM α β γ ζ ε v) = v := fun v ↦ by
    rw [← mkMicroState_eta v, ouBSigmaCLM_def, multiscaleCLM_mkMicroState,
      ouBSigmaInvCLM_mkMicroState]
    apply microState_ext
    · simp only [restrictClassical_smul, restrictClassical_mkMicroState, map_smul, map_sub,
        hCLM_left, inner_smul_right, inner_sub_right, hInner_qss]; field_simp [hε, hlam]; ring
    · simp only [fastProjClassical_smul, fastProjClassical_mkMicroState, map_smul, map_sub,
        hCLM_left, inner_smul_right, inner_sub_right, hInner_qss]
      ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
      field_simp [hε, hlam]; ring
  exact ⟨hmulR, hmulL, hUnitB, hInvB, hOpR, hOpL⟩

end SdeCouplingAndBlockInverse

/-! ### Part 4: Uniform Exponential Decay of `ouASigma` and Homogeneous Covariance Bounds -/

section HomogeneousCovarianceBounds

private lemma forall_re_nonneg_of_quadratic_iff (τ δ : ℝ) :
    (∀ w : ℂ, w ^ 2 - (τ : ℂ) * w + (δ : ℂ) = 0 → 0 ≤ w.re) ↔ 0 ≤ τ ∧ 0 ≤ δ := by
  constructor
  · intro h
    by_cases hdisc : τ ^ 2 - 4 * δ < 0
    · let y : ℝ := Real.sqrt (4 * δ - τ ^ 2) / 2
      have hy : y ^ 2 = δ - τ ^ 2 / 4 := by
        dsimp [y]; rw [div_pow, Real.sq_sqrt (by linarith)]; ring
      let w : ℂ := ⟨τ / 2, y⟩
      have hw : w ^ 2 - (τ : ℂ) * w + (δ : ℂ) = 0 := by
        apply Complex.ext
        · simp only [w, sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero]; linarith [hy]
        · simp only [w, sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero]; ring
      have hre : 0 ≤ w.re := h w hw
      exact ⟨by dsimp [w] at hre; linarith, by nlinarith [sq_nonneg τ]⟩
    · have hs : Real.sqrt (τ ^ 2 - 4 * δ) ^ 2 = τ ^ 2 - 4 * δ := Real.sq_sqrt (not_lt.mp hdisc)
      let s : ℝ := Real.sqrt (τ ^ 2 - 4 * δ)
      have hroot : ∀ r : ℝ, r ^ 2 - τ * r + δ = 0 →
          ((r : ℂ) ^ 2 - (τ : ℂ) * (r : ℂ) + (δ : ℂ) = 0) := fun _ hr ↦ by exact_mod_cast hr
      have hr₁ : ((τ + s) / 2) ^ 2 - τ * ((τ + s) / 2) + δ = 0 := by
        linear_combination (1 / 4 : ℝ) * hs
      have hr₂ : ((τ - s) / 2) ^ 2 - τ * ((τ - s) / 2) + δ = 0 := by
        linear_combination (1 / 4 : ℝ) * hs
      have h₁ : 0 ≤ (τ + s) / 2 := by simpa using h ((τ + s) / 2 : ℝ) (hroot _ hr₁)
      have h₂ : 0 ≤ (τ - s) / 2 := by simpa using h ((τ - s) / 2 : ℝ) (hroot _ hr₂)
      have hδ : δ = ((τ + s) / 2) * ((τ - s) / 2) := by linear_combination (1 / 4 : ℝ) * hs
      exact ⟨by linarith, hδ.symm ▸ mul_nonneg h₁ h₂⟩
  · rintro ⟨hτ, hδ⟩ w hw
    have hre : w.re ^ 2 - w.im ^ 2 - τ * w.re + δ = 0 := by
      simpa [sq, Complex.add_re, Complex.sub_re, Complex.mul_re] using congrArg Complex.re hw
    have him : (2 * w.re - τ) * w.im = 0 := by
      have h0 := congrArg Complex.im hw
      simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero] at h0; linarith
    rcases mul_eq_zero.mp him with hlin | him0
    · linarith
    · rw [him0] at hre; by_contra hneg
      have hlt : w.re < 0 := not_le.mp hneg
      nlinarith [sq_pos_of_ne_zero hlt.ne, mul_nonpos_of_nonneg_of_nonpos hτ hlt.le]

/-- **`2 × 2` algebraic characterization of `HasSpectralMargin`**: for `0 < μMin`, a `2 × 2` real
matrix `M` has spectral margin `μMin` if and only if the shifted matrix `M - μMin • 1` has
nonnegative trace and nonnegative determinant. -/
theorem hasSpectralMargin_fin_two_iff {M : Matrix (Fin 2) (Fin 2) ℝ} {μMin : ℝ} (hμ : 0 < μMin) :
    HasSpectralMargin M μMin ↔
      0 ≤ (M - μMin • (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace ∧
        0 ≤ (M - μMin • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := M - μMin • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have htr : N.trace = M.trace - 2 * μMin := by simp [N, Matrix.trace_fin_two]; ring
  have hdet : N.det = M.det - μMin * M.trace + μMin ^ 2 := by
    simp [N, Matrix.det_fin_two, Matrix.trace_fin_two]; ring
  have hshift : ∀ z : ℂ, aeval z M.charpoly =
      (z - (μMin : ℂ)) ^ 2 - (N.trace : ℂ) * (z - (μMin : ℂ)) + (N.det : ℂ) := fun z ↦ by
    simp [Matrix.charpoly_fin_two, htr, hdet]; ring
  rw [hasSpectralMargin_iff, and_iff_right hμ, ← forall_re_nonneg_of_quadratic_iff]
  constructor
  · intro h w hw
    have hz := h (w + (μMin : ℂ)) (by rw [hshift, add_sub_cancel_right]; exact hw)
    simp only [Complex.add_re, Complex.ofReal_re] at hz; linarith
  · intro h z hz
    have hw := h (z - (μMin : ℂ)) (by rwa [← hshift])
    simp only [Complex.sub_re, Complex.ofReal_re] at hw; linarith

/-- Uniform spectral margin of `ouASigma α β γ ζ ε` on `(0, 1)` extends by continuity to
`[0, 1]`. -/
theorem hasSpectralMargin_ouASigma_Icc_of_Ioo {α β γ ζ μMin : ℝ} (hμ : 0 < μMin)
    (hA : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, HasSpectralMargin (ouASigma α β γ ζ ε) μMin) :
    ∀ ε ∈ Set.Icc (0 : ℝ) 1, HasSpectralMargin (ouASigma α β γ ζ ε) μMin := by
  let fTr : ℝ → ℝ := fun ε ↦ (ouASigma α β γ ζ ε - μMin • 1).trace
  let fDet : ℝ → ℝ := fun ε ↦ (ouASigma α β γ ζ ε - μMin • 1).det
  have hfTr : Continuous fTr := by
    have heq : fTr = fun ε ↦ -(α * ε + ζ) - μMin + (-(2 * ζ) - μMin) := by
      funext ε; simp [fTr, Matrix.trace_fin_two]; ring
    rw [heq]; fun_prop
  have hfDet : Continuous fDet := by
    have heq : fDet = fun ε ↦
        (-(α * ε + ζ) - μMin) * (-(2 * ζ) - μMin) - (-(β * ε)) * (-(2 * γ)) := by
      funext ε; simp [fDet, Matrix.det_fin_two]
    rw [heq]; fun_prop
  have hcl : Set.Icc (0 : ℝ) 1 = closure (Set.Ioo (0 : ℝ) 1) :=
    (closure_Ioo (zero_ne_one' ℝ)).symm
  have hSubTr : Set.Icc (0 : ℝ) 1 ⊆ {x : ℝ | 0 ≤ fTr x} := by
    rw [hcl]
    exact closure_minimal (fun ε hε ↦ ((hasSpectralMargin_fin_two_iff hμ).mp (hA ε hε)).1)
      (isClosed_Ici.preimage hfTr)
  have hSubDet : Set.Icc (0 : ℝ) 1 ⊆ {x : ℝ | 0 ≤ fDet x} := by
    rw [hcl]
    exact closure_minimal (fun ε hε ↦ ((hasSpectralMargin_fin_two_iff hμ).mp (hA ε hε)).2)
      (isClosed_Ici.preimage hfDet)
  exact fun ε hε ↦ (hasSpectralMargin_fin_two_iff hμ).mpr ⟨hSubTr hε, hSubDet hε⟩

/-- Under `0 < μMin` and `HasSpectralMargin (ouASigma α β γ ζ ε) μMin` on `(0, 1)`, evaluating the
spectrum at `ε = 0` yields `ζ ≤ -μMin`, hence `ζ < 0` and `ζ ≠ 0`. -/
theorem zeta_le_neg_of_hasSpectralMargin_ouASigma {α β γ ζ μMin : ℝ} (hμ : 0 < μMin)
    (hA : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, HasSpectralMargin (ouASigma α β γ ζ ε) μMin) :
    ζ ≤ -μMin ∧ ζ < 0 ∧ ζ ≠ 0 := by
  have h0 := hasSpectralMargin_ouASigma_Icc_of_Ioo hμ hA 0 ⟨le_rfl, zero_le_one⟩
  have hroot : aeval (-ζ : ℂ) (ouASigma α β γ ζ 0).charpoly = 0 := by
    simp [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]; ring
  have hre : μMin ≤ (-ζ : ℂ).re := h0.2 (-ζ : ℂ) hroot
  simp only [Complex.neg_re, Complex.ofReal_re] at hre
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Concrete intended-domain benchmark check: the coupled non-diagonal test parameters
`α = -1, β = -1, γ = 1 / 10, ζ = -1` satisfy `HasOUCovarianceAssumptions` with spectral margin
`μMin = 1 / 2`. -/
theorem hasOUCovarianceAssumptions_benchmark :
    HasOUCovarianceAssumptions (-1) (-1) (1 / 10) (-1) (1 / 2) := by
  have hμ : (0 : ℝ) < 1 / 2 := by norm_num
  have hmargin : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      HasSpectralMargin (ouASigma (-1) (-1) (1 / 10) (-1) ε) (1 / 2) := fun ε hε ↦ by
    rw [hasSpectralMargin_fin_two_iff hμ]
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
      ouASigma_apply_zero_zero, ouASigma_apply_zero_one, ouASigma_apply_one_zero,
      ouASigma_apply_one_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero, sub_zero]
    exact ⟨by linarith [hε.1], by linarith [hε.1]⟩
  refine ⟨hmargin, by norm_num [ouLambdaSigma], fun ε hε ↦ ?_⟩
  have hden : (ε * (-1) + (-1)) * (-1) - (1 / 10) * (-1) * ε > 0 := by linarith [hε.1]
  rw [ouLambdaSigmaEps_eq hden.ne']
  have hfrac : 0 < (2 * (-1) * (1 / 10 : ℝ) * (-1)) /
      ((ε * (-1) + (-1)) * (-1) - (1 / 10) * (-1) * ε) := div_pos (by norm_num) hden
  linarith

private lemma integral_gronwall_exp_le {z : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hz : Continuous z) (hb : 0 ≤ b)
    (hbound : ∀ s ≥ 0, ‖z s‖ ≤ a + b * ∫ r in (0 : ℝ)..s, ‖z r‖) :
    ∀ t ≥ 0, ‖z t‖ ≤ a * Real.exp (b * t) := by
  let I : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, ‖z r‖
  have hI_deriv : ∀ s : ℝ, HasDerivAt I ‖z s‖ s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hz.norm.intervalIntegrable 0 s)
      hz.norm.aestronglyMeasurable.stronglyMeasurableAtFilter hz.norm.continuousAt
  let F : ℝ → ℝ := fun s ↦ Real.exp (-b * s) * (a + b * I s)
  have hF_deriv : ∀ s : ℝ,
      HasDerivAt F (Real.exp (-b * s) * b * (‖z s‖ - (a + b * I s))) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -b * r) (-b) s := by
      simpa using (hasDerivAt_id s).const_mul (-b)
    exact (hlin.exp.mul (((hI_deriv s).const_mul b).const_add a)).congr_deriv (by ring)
  have hF_diff : Differentiable ℝ F := fun s ↦ (hF_deriv s).differentiableAt
  have hF_anti : AntitoneOn F (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hF_diff.continuous.continuousOn
      hF_diff.differentiableOn fun s hs ↦ by
        rw [(hF_deriv s).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le hb)
          (sub_nonpos.mpr (hbound s (interior_subset hs)))
  intro t ht
  have hFt : F t ≤ F 0 := hF_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have hF0 : F 0 = a := by simp [F, I]
  rw [hF0] at hFt
  have hmul := mul_le_mul_of_nonneg_left hFt (Real.exp_pos (b * t)).le
  have hexp_cancel : Real.exp (b * t) * (Real.exp (-b * t) * (a + b * I t)) = a + b * I t := by
    rw [← mul_assoc, ← Real.exp_add]
    have hz0 : b * t + -b * t = 0 := by ring
    rw [hz0, Real.exp_zero, one_mul]
  rw [hexp_cancel] at hmul; linarith [hbound t ht]

private lemma exp_toEuclideanCLM_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    NormedSpace.exp (Matrix.toEuclideanCLM (𝕜 := ℝ) M) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp M) := by
  let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
  exact (NormedSpace.map_exp (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))
    Matrix.continuous_toEuclideanCLM M).symm

private lemma perturbed_hurwitz_exp_bound {H₀ H : Matrix (Fin 2) (Fin 2) ℝ} {K₀ β : ℝ}
    (hK₀ : 0 < K₀) (hβ : 0 < β)
    (hH₀ : ∀ s : ℝ, 0 ≤ s →
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (NormedSpace.exp (s • H₀))‖ ≤ K₀)
    (hPert : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (H - H₀)‖ ≤ β / K₀) :
    ∀ t : ℝ, 0 ≤ t → ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (NormedSpace.exp (t • H))‖ ≤
      K₀ * Real.exp (β * t) := by
  let Ψ := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := Ψ H₀
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := Ψ H
  let Δ := L - L₀
  have hΔ_norm : ‖Δ‖ ≤ β / K₀ := by
    have heq : Δ = Ψ (H - H₀) := (Ψ.map_sub H H₀).symm
    rwa [heq]
  have hExpL₀ : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • L₀)‖ ≤ K₀ := fun s hs ↦ by
    have heq : s • L₀ = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (s • H₀) :=
      (Ψ.map_smul s H₀).symm
    rw [heq, exp_toEuclideanCLM_fin_two]; exact hH₀ s hs
  intro t ht
  have hexpL : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (NormedSpace.exp (t • H)) =
      NormedSpace.exp (t • L) := by
    rw [← exp_toEuclideanCLM_fin_two]; exact congrArg NormedSpace.exp (Ψ.map_smul t H)
  rw [hexpL]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ NormedSpace.exp (s • L) v
  have hz_cont : Continuous z :=
    (differentiable_exp_smul_const ℝ L).continuous.clm_apply continuous_const
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (L₀ (z s) + Δ (z s)) s := fun s ↦ by
    refine ((hasDerivAt_exp_smul_const' L s).clm_apply (hasDerivAt_const s v)).congr_deriv ?_
    dsimp [z, Δ]
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_zero, add_zero,
      sub_apply, add_sub_cancel]
  have hz_cara : ODE.IsLinearCaratheodorySolFrom L₀ (fun s ↦ Δ (z s)) 0 z :=
    ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt (fun s _ ↦ hz_deriv s)
      (fun T₁ _ ↦ (Δ.continuous.comp hz_cont).intervalIntegrable 0 T₁)
  have hz_int_bound : ∀ s : ℝ, 0 ≤ s → ‖z s‖ ≤ K₀ * ‖v‖ + β * ∫ r in (0 : ℝ)..s, ‖z r‖ :=
    fun s hs ↦ by
      have hvoc := hz_cara.eq_variationOfConstants hs
      have hz0 : z 0 = v := by simp [z]
      rw [sub_zero, hz0] at hvoc
      have h1 : ‖NormedSpace.exp (s • L₀) v‖ ≤ K₀ * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hExpL₀ s hs) (norm_nonneg v))
      have hpt : ∀ r ∈ Set.Ioc (0 : ℝ) s,
          ‖NormedSpace.exp ((s - r) • L₀) (Δ (z r))‖ ≤ β * ‖z r‖ := fun r hr ↦ by
        calc
          ‖NormedSpace.exp ((s - r) • L₀) (Δ (z r))‖
            ≤ ‖NormedSpace.exp ((s - r) • L₀)‖ * ‖Δ (z r)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ K₀ * ((β / K₀) * ‖z r‖) :=
              mul_le_mul (hExpL₀ (s - r) (sub_nonneg.mpr hr.2))
                ((ContinuousLinearMap.le_opNorm Δ (z r)).trans
                  (mul_le_mul_of_nonneg_right hΔ_norm (norm_nonneg _))) (norm_nonneg _) hK₀.le
          _ = β * ‖z r‖ := by field_simp [hK₀.ne']
      have h2 : ‖∫ r in (0 : ℝ)..s, NormedSpace.exp ((s - r) • L₀) (Δ (z r))‖ ≤
          β * ∫ r in (0 : ℝ)..s, ‖z r‖ :=
        (intervalIntegral.norm_integral_le_of_norm_le hs (Eventually.of_forall hpt)
          ((hz_cont.norm.const_mul β).intervalIntegrable 0 s)).trans_eq
          (intervalIntegral.integral_const_mul β _)
      rw [hvoc]; exact (norm_add_le _ _).trans (add_le_add h1 h2)
  exact (integral_gronwall_exp_le hz_cont hβ.le hz_int_bound t ht).trans_eq (by ring)

/-- **Uniform exponential decay and inverse norm bounds for `ouASigma(ε)`**: under `0 < μMin` and
`HasSpectralMargin (ouASigma α β γ ζ ε) μMin` on `(0, 1)`, there exists `C > 0` independent of `ε`
such that for all `ε ∈ (0, 1)` and `t ≥ 0` we obtain uniform `exp(-(μMin / 2) * t)` decay and
`C / μMin` inverse operator-norm bounds. -/
theorem lemma_property_matrix_A_Sigma {α β γ ζ μMin : ℝ} (hμ : 0 < μMin)
    (hA : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, HasSpectralMargin (ouASigma α β γ ζ ε) μMin) :
    ∃ C : ℝ, 0 < C ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t →
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((-t) • ouASigma α β γ ζ ε))‖ ≤
          C * Real.exp (-(μMin / 2) * t)) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹‖ ≤ C / μMin) := by
  classical
  let Ψ := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have hA_Icc := hasSpectralMargin_ouASigma_Icc_of_Ioo hμ hA
  let H : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε ↦ -ouASigma α β γ ζ ε + ((3 / 4) * μMin) • 1
  have hH_decay : ∀ x : Set.Icc (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
      ∀ s : ℝ, 0 ≤ s →
        ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (NormedSpace.exp (s • H x.1))‖ ≤ K :=
    fun x ↦ by
      obtain ⟨K, η, hK, hη, hbd⟩ := ((hA_Icc x.1 x.2).neg_add_smul_isHurwitzStable
        (c := (3 / 4) * μMin) (by linarith)).exists_l2_opNorm_exp_smul_le
      refine ⟨K, hK, fun s hs ↦ ?_⟩
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact (hbd s hs).trans ((mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by nlinarith)) hK.le).trans_eq (mul_one K))
  choose K₀ hK₀_pos hK₀_bd using hH_decay
  have hA_cont : Continuous (fun ε : ℝ ↦ Ψ (ouASigma α β γ ζ ε)) := by
    refine Matrix.continuous_toEuclideanCLM.comp (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, ouASigma_apply_zero_zero, ouASigma_apply_zero_one,
        ouASigma_apply_one_zero, ouASigma_apply_one_one] <;> fun_prop
  let U : Set.Icc (0 : ℝ) 1 → Set ℝ := fun x ↦
    {ε : ℝ | ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (H ε - H x.1)‖ < (μMin / 4) / K₀ x}
  have hU_open : ∀ x : Set.Icc (0 : ℝ) 1, IsOpen (U x) := fun x ↦ by
    have hdiff_cont : Continuous (fun ε : ℝ ↦ Ψ (H ε - H x.1)) := by
      have heq : (fun ε : ℝ ↦ Ψ (H ε - H x.1)) =
          fun ε : ℝ ↦ -(Ψ (ouASigma α β γ ζ ε) - Ψ (ouASigma α β γ ζ x.1)) := by
        funext ε; rw [← Ψ.map_sub, ← Ψ.map_neg]; congr 1; simp [H]; abel
      rw [heq]; exact (hA_cont.sub continuous_const).neg
    exact isOpen_lt hdiff_cont.norm continuous_const
  have hU_cov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ x : Set.Icc (0 : ℝ) 1, U x := fun ε hε ↦ by
    refine Set.mem_iUnion.mpr ⟨⟨ε, hε⟩, ?_⟩
    simp only [U, Set.mem_ofPred_eq, sub_self, map_zero, norm_zero]
    exact div_pos (by linarith) (hK₀_pos ⟨ε, hε⟩)
  obtain ⟨s, hs_cov⟩ := isCompact_Icc.elim_finite_subcover U hU_open hU_cov
  let K_exp : ℝ := 1 + ∑ x ∈ s, K₀ x
  have hKexp_pos : 0 < K_exp := by
    linarith [Finset.sum_nonneg fun x (_ : x ∈ s) ↦ (hK₀_pos x).le]
  have hexp_all : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t →
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
          (NormedSpace.exp ((-t) • ouASigma α β γ ζ ε))‖ ≤
        K_exp * Real.exp (-(μMin / 2) * t) := fun ε hε t ht ↦ by
    have hmem := hs_cov hε; rw [Set.mem_iUnion₂] at hmem
    obtain ⟨x, hx_mem, hε_Ux⟩ := hmem
    have hpert := perturbed_hurwitz_exp_bound (hK₀_pos x) (by linarith : 0 < μMin / 4)
      (hK₀_bd x) (le_of_lt hε_Ux) t ht
    have hsplit : (-t) • ouASigma α β γ ζ ε =
        t • H ε + (-(3 / 4) * μMin * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; simp [H]; ring
    have hexp_scalar : NormedSpace.exp ((-(3 / 4) * μMin * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        Real.exp (-(3 / 4) * μMin * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hd : ((-(3 / 4) * μMin * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
          Matrix.diagonal (fun _ ↦ -(3 / 4) * μMin * t) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hd, Matrix.exp_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; simp [Real.exp_eq_exp_ℝ]
      · simp [hij]
    have hexp_eq : NormedSpace.exp ((-t) • ouASigma α β γ ζ ε) =
        Real.exp (-(3 / 4) * μMin * t) • NormedSpace.exp (t • H ε) := by
      rw [hsplit, Matrix.exp_add_of_commute _ _ ((Commute.one_right (t • H ε)).smul_right _),
        hexp_scalar, Matrix.mul_smul, Matrix.mul_one]
    have hKx_le : K₀ x ≤ K_exp := by
      linarith [Finset.single_le_sum (fun y _ ↦ (hK₀_pos y).le) hx_mem]
    have hsmul : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (Real.exp (-(3 / 4) * μMin * t) • NormedSpace.exp (t • H ε)) =
        Real.exp (-(3 / 4) * μMin * t) •
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (NormedSpace.exp (t • H ε)) :=
      Ψ.map_smul _ _
    rw [hexp_eq, hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact ((mul_le_mul_of_nonneg_left hpert (Real.exp_pos _).le).trans_eq
      (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)).trans
      (mul_le_mul_of_nonneg_right hKx_le (Real.exp_pos _).le)
  let invCand : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε ↦
    ((ouASigma α β γ ζ ε).det)⁻¹ • Matrix.of ![![-(2 * ζ), β * ε], ![2 * γ, -(α * ε + ζ)]]
  have hdet_cont : Continuous (fun ε : ℝ ↦ (ouASigma α β γ ζ ε).det) := by
    have heq : (fun ε : ℝ ↦ (ouASigma α β γ ζ ε).det) =
        fun ε : ℝ ↦ 2 * ((ε * α + ζ) * ζ - γ * β * ε) := funext (det_ouASigma α β γ ζ)
    rw [heq]; fun_prop
  have hdet_ne : ∀ ε ∈ Set.Icc (0 : ℝ) 1, (ouASigma α β γ ζ ε).det ≠ 0 := fun ε hε ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hA_Icc ε hε).isUnit)
  have hadj_cont : Continuous (fun ε : ℝ ↦ Ψ
      (Matrix.of ![![-(2 * ζ), β * ε], ![2 * γ, -(α * ε + ζ)]])) := by
    refine Matrix.continuous_toEuclideanCLM.comp (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> fun_prop
  have hinv_contOn : ContinuousOn (fun ε : ℝ ↦
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (invCand ε)‖) (Set.Icc 0 1) := by
    have hclm : ContinuousOn (fun ε : ℝ ↦ Ψ (invCand ε)) (Set.Icc 0 1) := by
      have heq : (fun ε : ℝ ↦ Ψ (invCand ε)) =
          fun ε : ℝ ↦ ((ouASigma α β γ ζ ε).det)⁻¹ • Ψ
            (Matrix.of ![![-(2 * ζ), β * ε], ![2 * γ, -(α * ε + ζ)]]) :=
        funext fun ε ↦ Ψ.map_smul _ _
      rw [heq]; exact (hdet_cont.continuousOn.inv₀ hdet_ne).smul hadj_cont.continuousOn
    exact hclm.norm
  obtain ⟨M_inv, hM_inv⟩ := isCompact_Icc.exists_bound_of_continuousOn hinv_contOn
  let C : ℝ := max K_exp (μMin * max M_inv 0 + 1)
  refine ⟨C, lt_of_lt_of_le hKexp_pos (le_max_left _ _), fun ε hε t ht ↦ ?_, fun ε hε ↦ ?_⟩
  · exact (hexp_all ε ⟨hε.1.le, hε.2.le⟩ t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hε_Icc : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.1.le, hε.2.le⟩
    have hden_ne : (ε * α + ζ) * ζ - γ * β * ε ≠ 0 := by
      have hd := hdet_ne ε hε_Icc; rw [det_ouASigma] at hd; exact (mul_ne_zero_iff.mp hd).2
    have hb1 : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (invCand ε)‖ ≤ max M_inv 0 := by
      simpa only [Real.norm_eq_abs, abs_norm] using (hM_inv ε hε_Icc).trans (le_max_left M_inv 0)
    have hb2 : max M_inv 0 ≤ C / μMin := by
      rw [le_div_iff₀' hμ]; linarith [le_max_right K_exp (μMin * max M_inv 0 + 1)]
    rw [ouASigma_inv_eq hden_ne]; exact hb1.trans hb2

/-- **Homogeneous multiscale covariance approximation bounds**: under `0 < μMin`, uniform spectral
margin `HasSpectralMargin (ouASigma α β γ ζ ε) μMin` on `(0, 1)`, and horizon `0 < T`, there exist
`ε₀ ∈ (0, 1)` and `C > 0` independent of `ε` and `Σ₀` such that for all `ε ∈ (0, ε₀)` we obtain
`0 < boundaryLayerTime μMin ε < T`, slow-variance `O(ε)` supremum error against `λ_Σ`, and
post-boundary-layer `[t_BL, T]` fast-norm and quasi-steady-residual `O(ε)` bounds. -/
theorem lemma_homogeneous_covariance_bounds {α β γ ζ μMin T : ℝ} (hμ : 0 < μMin)
    (hA : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, HasSpectralMargin (ouASigma α β γ ζ ε) μMin) (hT : 0 < T) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ ε ∈ Set.Ioo 0 ε₀,
        0 < boundaryLayerTime μMin ε ∧ boundaryLayerTime μMin ε < T ∧
        ∀ s₀ : MicroState 2,
          let sx₀ := restrictClassical s₀
          let sy₀ := fastProjClassical s₀
          let sHom := multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε s₀
          let sRed := reducedSol (ouLambdaSigma α β γ ζ) sx₀
          let qss := Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹ (ouQSigma γ)
          let sDiff := (fun t ↦ |restrictClassical (sHom t) - sRed t|) '' Set.Icc 0 T
          let sFast := (fun t ↦ ‖fastProjClassical (sHom t)‖) ''
            Set.Icc (boundaryLayerTime μMin ε) T
          let sRes := (fun t ↦
            ‖fastProjClassical (sHom t) - restrictClassical (sHom t) • qss‖) ''
            Set.Icc (boundaryLayerTime μMin ε) T
          sDiff.Nonempty ∧ BddAbove sDiff ∧ sFast.Nonempty ∧ BddAbove sFast ∧
          sRes.Nonempty ∧ BddAbove sRes ∧
          sSup sDiff ≤ C * ε * (|sx₀| + ‖sy₀ - sx₀ • qss‖) ∧
          sSup sFast ≤ C * (|sx₀| + ε * ‖sy₀‖) ∧
          sSup sRes ≤ C * ε * (|sx₀| + ‖sy₀‖) := by
  have ⟨_, _, hζ_ne⟩ := zeta_le_neg_of_hasSpectralMargin_ouASigma hμ hA
  have hA_Icc := hasSpectralMargin_ouASigma_Icc_of_Ioo hμ hA
  obtain ⟨C_A, hCA_pos, hExp, hInv⟩ := lemma_property_matrix_A_Sigma hμ hA
  obtain ⟨ε₀, hε₀_mem, C₁, hC₁_pos, hUni⟩ := exists_uniform_multiscale_bounds (2 * α)
    (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ) hμ hT hCA_pos
    (fun ε hε ↦ (hA ε hε).isUnit) hExp hInv
  let den : ℝ → ℝ := fun ε ↦ (ε * α + ζ) * ζ - γ * β * ε
  have hden_cont : Continuous den := by dsimp [den]; fun_prop
  have hden_ne : ∀ ε ∈ Set.Icc (0 : ℝ) 1, den ε ≠ 0 := fun ε hε ↦ by
    have hd : (ouASigma α β γ ζ ε).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hA_Icc ε hε).isUnit)
    rw [det_ouASigma] at hd; exact (mul_ne_zero_iff.mp hd).2
  obtain ⟨M_den, hM_den⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hden_cont.continuousOn.inv₀ hden_ne)
  let C_lam : ℝ := |2 * β * γ / ζ| * |α * ζ - γ * β| * max M_den 0
  have hClam_nn : 0 ≤ C_lam :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_max_right _ _)
  have hlam_diff : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      |ouLambdaSigma α β γ ζ - ouLambdaSigmaEps α β γ ζ ε| ≤ C_lam * ε := fun ε hε ↦ by
    have hε_Icc : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.1.le, hε.2.le⟩
    rw [ouLambdaSigma_sub_ouLambdaSigmaEps hζ_ne (hden_ne ε hε_Icc)]
    have hden_eq : (α * ζ - γ * β) * ε + ζ ^ 2 = den ε := by dsimp [den]; ring
    rw [hden_eq, div_eq_mul_inv, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos hε.1]
    have hinv_le : |(den ε)⁻¹| ≤ max M_den 0 := by
      simpa only [Real.norm_eq_abs, Pi.inv_apply] using
        (hM_den ε hε_Icc).trans (le_max_left M_den 0)
    exact (mul_le_mul_of_nonneg_left hinv_le
      (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hε.1.le))).trans_eq
      (by dsimp [C_lam]; ring)
  let M_exp : ℝ := (|ouLambdaSigma α β γ ζ| + C_lam) * T
  let C : ℝ := C₁ + Real.exp M_exp * C_lam * T
  have h2_nn : 0 ≤ Real.exp M_exp * C_lam * T :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le hClam_nn) hT.le
  refine ⟨ε₀, hε₀_mem, C, by linarith, fun ε hε ↦ ?_⟩
  have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans hε₀_mem.2⟩
  obtain ⟨hBL_lt, hu_bounds⟩ := hUni ε hε
  refine ⟨boundaryLayerTime_pos hμ hε.1 hε_Ioo.2, hBL_lt, fun s₀ ↦ ?_⟩
  intro sx₀ sy₀ sHom sRed qss sDiff sFast sRes
  obtain ⟨hb1, _, hb3, hb4⟩ := hu_bounds s₀
  have hC1_le : C₁ ≤ C := by linarith
  have hdiff_pt : ∀ t ∈ Set.Icc (0 : ℝ) T,
      |restrictClassical (sHom t) - sRed t| ≤ C * ε * (|sx₀| + ‖sy₀ - sx₀ • qss‖) :=
    fun t ht ↦ by
      let sMid := reducedSol (ouLambdaSigmaEps α β γ ζ ε) sx₀ t
      have htri : |restrictClassical (sHom t) - sRed t| ≤
          |restrictClassical (sHom t) - sMid| + |sMid - sRed t| := by
        have h := abs_add_le (restrictClassical (sHom t) - sMid) (sMid - sRed t)
        rwa [sub_add_sub_cancel] at h
      have hlam_abs : |ouLambdaSigmaEps α β γ ζ ε| ≤ |ouLambdaSigma α β γ ζ| + C_lam := by
        have h1 : ouLambdaSigmaEps α β γ ζ ε =
            ouLambdaSigma α β γ ζ - (ouLambdaSigma α β γ ζ - ouLambdaSigmaEps α β γ ζ ε) := by ring
        have h3 : C_lam * ε ≤ C_lam := by
          simpa using mul_le_mul_of_nonneg_left hε_Ioo.2.le hClam_nn
        have htri_l := abs_sub (ouLambdaSigma α β γ ζ)
          (ouLambdaSigma α β γ ζ - ouLambdaSigmaEps α β γ ζ ε)
        rw [← h1] at htri_l; linarith [hlam_diff ε hε_Ioo]
      have harg1 : ouLambdaSigmaEps α β γ ζ ε * t ∈ Set.Iic M_exp :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) ht.1).trans
          (mul_le_mul hlam_abs ht.2 ht.1 (add_nonneg (abs_nonneg _) hClam_nn))
      have harg2 : ouLambdaSigma α β γ ζ * t ∈ Set.Iic M_exp :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) ht.1).trans
          (mul_le_mul (by linarith) ht.2 ht.1 (add_nonneg (abs_nonneg _) hClam_nn))
      have hexp_mvt : |Real.exp (ouLambdaSigmaEps α β γ ζ ε * t) -
          Real.exp (ouLambdaSigma α β γ ζ * t)| ≤ Real.exp M_exp * (C_lam * T * ε) := by
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := Real.exp) (f' := Real.exp) (s := Set.Iic M_exp) (C := Real.exp M_exp)
          (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
          (fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]; exact Real.exp_le_exp.mpr hx)
          (convex_Iic M_exp) harg2 harg1
        simp only [Real.norm_eq_abs] at hmvt
        have hsub_arg : |ouLambdaSigmaEps α β γ ζ ε * t - ouLambdaSigma α β γ ζ * t| ≤
            C_lam * T * ε := by
          have heq : ouLambdaSigmaEps α β γ ζ ε * t - ouLambdaSigma α β γ ζ * t =
              -(ouLambdaSigma α β γ ζ - ouLambdaSigmaEps α β γ ζ ε) * t := by ring
          rw [heq, abs_mul, abs_neg, abs_of_nonneg ht.1]
          exact (mul_le_mul (hlam_diff ε hε_Ioo) ht.2 ht.1
            (mul_nonneg hClam_nn hε.1.le)).trans_eq (by ring)
        exact hmvt.trans (mul_le_mul_of_nonneg_left hsub_arg (Real.exp_pos _).le)
      have hterm2 : |sMid - sRed t| ≤
          (Real.exp M_exp * C_lam * T) * ε * (|sx₀| + ‖sy₀ - sx₀ • qss‖) := by
        rw [show sMid = Real.exp (ouLambdaSigmaEps α β γ ζ ε * t) * sx₀ from reducedSol_def _ _ _,
          show sRed t = Real.exp (ouLambdaSigma α β γ ζ * t) * sx₀ from reducedSol_def _ _ _,
          ← sub_mul, abs_mul]
        exact ((mul_le_mul_of_nonneg_right hexp_mvt (abs_nonneg sx₀)).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
            (mul_nonneg h2_nn hε.1.le))
      exact (htri.trans (add_le_add (hb1 t ht) hterm2)).trans_eq (by dsimp [C]; ring)
  have hfast_pt : ∀ t ∈ Set.Icc (boundaryLayerTime μMin ε) T,
      ‖fastProjClassical (sHom t)‖ ≤ C * (|sx₀| + ε * ‖sy₀‖) := fun t ht ↦
    (hb3 t ht).trans (mul_le_mul_of_nonneg_right hC1_le
      (add_nonneg (abs_nonneg _) (mul_nonneg hε.1.le (norm_nonneg _))))
  have hres_pt : ∀ t ∈ Set.Icc (boundaryLayerTime μMin ε) T,
      ‖fastProjClassical (sHom t) - restrictClassical (sHom t) • qss‖ ≤
        C * ε * (|sx₀| + ‖sy₀‖) := fun t ht ↦
    (hb4 t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1_le hε.1.le)
      (add_nonneg (abs_nonneg _) (norm_nonneg _)))
  have hne1 : sDiff.Nonempty := (Set.nonempty_Icc.mpr hT.le).image _
  have hne2 : sFast.Nonempty := (Set.nonempty_Icc.mpr hBL_lt.le).image _
  have hne3 : sRes.Nonempty := (Set.nonempty_Icc.mpr hBL_lt.le).image _
  refine ⟨hne1, ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hdiff_pt t ht⟩,
    hne2, ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hfast_pt t ht⟩,
    hne3, ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hres_pt t ht⟩,
    csSup_le hne1 (by rintro _ ⟨t, ht, rfl⟩; exact hdiff_pt t ht),
    csSup_le hne2 (by rintro _ ⟨t, ht, rfl⟩; exact hfast_pt t ht),
    csSup_le hne3 (by rintro _ ⟨t, ht, rfl⟩; exact hres_pt t ht)⟩

end HomogeneousCovarianceBounds
end Papers.arxiv_2501_19210
end
