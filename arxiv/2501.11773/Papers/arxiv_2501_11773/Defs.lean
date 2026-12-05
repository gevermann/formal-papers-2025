module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katharine Fisher, Youssef Marzouk, "Can
   Bayesian Neural Networks Make Confident Predictions?", arXiv:2501.11773 (v1),
   https://arxiv.org/abs/2501.11773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Basic

/-!
# Core Definitions for Bayesian Neural Networks with Discretized Interior Priors

This module formalizes the mathematical model of Section 2 (`\label{model}`) of Fisher and Marzouk
(`arXiv:2501.11773v1`), *Can Bayesian Neural Networks Make Confident Predictions?*:

* `BNNArchitecture` and `InteriorParams`: an `L`-transition (`(L + 1)`-layer) feedforward network
  `x_{ℓ+1} = σ(Θ_ℓᵀ x_ℓ - b_ℓ)` with component-wise activation `σ` (instantiated with
  `NeuralNetwork.relu` in downstream ReLU modules) and final linear readout `ŷ = wᵀ x_L`
  (Eqs. (1)–(2)), correcting the bias dimension typo `b_ℓ ∈ ℝ^{d_{ℓ+1}}`.
* `DiscretePrior`: a finitely supported prior `ℙ(Θ = Θ^(j)) = ρ_j` on interior parameters over
  `StdSimplex ℝ≥0 (Fin J)` (Eq. (3)).
* `gramKernelN`, `gramKernelP`, `condPredMean`, `condPredVar`, `condPredMeasure`, and
  `condPredPDF`: the Bayesian linear regression posterior predictive component
  `π(ỹ | X_1, Y, x̃_1, Θ^(j))` conditioned on interior parameters `Θ^(j)` (Eq. (6)).
* `marginalLikelihood`, `posteriorWeight`, `posteriorSimplex`, `posteriorPredictiveMeasure`, and
  `posteriorPredictivePDF`: the Gaussian marginal likelihood `ℒ(X_L(Θ^(j)))` (Eq. (8)), Bayes'
  rule posterior weights `ℙ(Θ^(j) | X_1, Y)` (Eq. (7)), and `J`-component Gaussian mixture
  predictive distribution (Eq. (5)) built on `TauCeti.Probability.gaussianMixtureMeasure`.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2501_11773

/-- An `(L + 1)`-layer feedforward neural network architecture (`L` affine+activation layers),
with layer widths `d 0, ..., d L` and component-wise nonlinear activation `σ : ℝ → ℝ`. -/
@[ext]
structure BNNArchitecture (L : ℕ) where
  /-- Width `d_ℓ` of each layer `ℓ ∈ {0, ..., L}`. -/
  d : Fin (L + 1) → ℕ
  /-- Component-wise nonlinear activation function `σ : ℝ → ℝ`. -/
  σ : ℝ → ℝ

/-- Interior parameters `Θ = {(Θ_ℓ, b_ℓ)}_{ℓ=0}^{L-1}` of an `(L + 1)`-layer network,
with weight matrices `Θ_ℓ ∈ ℝ^{d_ℓ × d_{ℓ+1}}` and bias vectors `b_ℓ ∈ ℝ^{d_{ℓ+1}}`. -/
@[ext]
structure InteriorParams {L : ℕ} (arch : BNNArchitecture L) where
  /-- Layer weight matrices `Θ_ℓ ∈ ℝ^{d_ℓ × d_{ℓ+1}}`. -/
  W : ∀ ℓ : Fin L, Matrix (Fin (arch.d ℓ.castSucc)) (Fin (arch.d ℓ.succ)) ℝ
  /-- Layer bias vectors `b_ℓ ∈ ℝ^{d_{ℓ+1}}`. -/
  b : ∀ ℓ : Fin L, Fin (arch.d ℓ.succ) → ℝ

/-- Single-layer forward map `x_{ℓ+1} = σ(Θ_ℓᵀ x_ℓ - b_ℓ)`. -/
def forwardStep {L : ℕ} (arch : BNNArchitecture L) (params : InteriorParams arch)
    (ℓ : Fin L) (x : Fin (arch.d ℓ.castSucc) → ℝ) : Fin (arch.d ℓ.succ) → ℝ :=
  fun i => arch.σ (((params.W ℓ)ᵀ *ᵥ x - params.b ℓ) i)

@[simp]
theorem forwardStep_apply {L : ℕ} (arch : BNNArchitecture L) (params : InteriorParams arch)
    (ℓ : Fin L) (x : Fin (arch.d ℓ.castSucc) → ℝ) (i : Fin (arch.d ℓ.succ)) :
    forwardStep arch params ℓ x i = arch.σ (((params.W ℓ)ᵀ *ᵥ x - params.b ℓ) i) := (rfl)

/-- Hidden representation `x_k` at layer index `k : Fin (L + 1)` starting from input `x_0`. -/
def forwardLayer {L : ℕ} (arch : BNNArchitecture L) (params : InteriorParams arch)
    (x₀ : Fin (arch.d 0) → ℝ) : ∀ k : Fin (L + 1), Fin (arch.d k) → ℝ :=
  Fin.induction x₀ (fun ℓ prev => forwardStep arch params ℓ prev)

@[simp]
theorem forwardLayer_zero {L : ℕ} (arch : BNNArchitecture L) (params : InteriorParams arch)
    (x₀ : Fin (arch.d 0) → ℝ) :
    forwardLayer arch params x₀ 0 = x₀ := by
  unfold forwardLayer
  exact Fin.induction_zero _ _

@[simp]
theorem forwardLayer_succ {L : ℕ} (arch : BNNArchitecture L) (params : InteriorParams arch)
    (x₀ : Fin (arch.d 0) → ℝ) (ℓ : Fin L) :
    forwardLayer arch params x₀ ℓ.succ =
      forwardStep arch params ℓ (forwardLayer arch params x₀ ℓ.castSucc) := by
  unfold forwardLayer
  exact Fin.induction_succ _ _ ℓ

/-- Final hidden layer feature vector `x_L(Θ, x_1) ∈ ℝ^p`. -/
def forwardFeatures {L : ℕ} (arch : BNNArchitecture L) (params : InteriorParams arch)
    (x₀ : Fin (arch.d 0) → ℝ) : Fin (arch.d (Fin.last L)) → ℝ :=
  forwardLayer arch params x₀ (Fin.last L)

theorem forwardFeatures_def {L : ℕ} (arch : BNNArchitecture L) (params : InteriorParams arch)
    (x₀ : Fin (arch.d 0) → ℝ) :
    forwardFeatures arch params x₀ = forwardLayer arch params x₀ (Fin.last L) := (rfl)

/-- Final hidden feature matrix `X_L(Θ, X_1) ∈ ℝ^{p × n}` whose `i`-th column is
`x_L(Θ, x_1^{(i)})`. -/
def forwardBatch {L n : ℕ} (arch : BNNArchitecture L) (params : InteriorParams arch)
    (X₀ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) : Matrix (Fin (arch.d (Fin.last L))) (Fin n) ℝ :=
  Matrix.of fun r i => forwardFeatures arch params (fun c => X₀ c i) r

@[simp]
theorem forwardBatch_apply {L n : ℕ} (arch : BNNArchitecture L) (params : InteriorParams arch)
    (X₀ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (r : Fin (arch.d (Fin.last L))) (i : Fin n) :
    forwardBatch arch params X₀ r i = forwardFeatures arch params (fun c => X₀ c i) r := (rfl)

/-- Scalar network prediction `ŷ = wᵀ x_L`. -/
def predict {L : ℕ} (arch : BNNArchitecture L) (params : InteriorParams arch)
    (w : Fin (arch.d (Fin.last L)) → ℝ) (x₀ : Fin (arch.d 0) → ℝ) : ℝ :=
  w ⬝ᵥ forwardFeatures arch params x₀

theorem predict_def {L : ℕ} (arch : BNNArchitecture L) (params : InteriorParams arch)
    (w : Fin (arch.d (Fin.last L)) → ℝ) (x₀ : Fin (arch.d 0) → ℝ) :
    predict arch params w x₀ = w ⬝ᵥ forwardFeatures arch params x₀ := (rfl)

/-- Discretized prior `ℙ(Θ = Θ^(j)) = ρ_j` supported on `J` interior parameter realizations
`{Θ^(j)}_{j=1}^J` with `∑_{j=1}^J ρ_j = 1`. -/
@[ext]
structure DiscretePrior {L : ℕ} (arch : BNNArchitecture L) (J : ℕ) where
  /-- Fixed candidate realizations `Θ^(j)` of the interior parameters. -/
  candidates : Fin J → InteriorParams arch
  /-- Prior probability weights `ρ ∈ Δ^{J-1}`. -/
  weights : StdSimplex ℝ≥0 (Fin J)

/-- Uniform weights `ρ_j = 1 / J` on `Fin J` when `0 < J`. -/
def uniformWeights {J : ℕ} (hJ : 0 < J) : StdSimplex ℝ≥0 (Fin J) where
  weights := Finsupp.equivFunOnFinite.symm fun _ => (J : ℝ≥0)⁻¹
  nonneg := fun _ => bot_le
  total := by
    have hne : (J : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hne]

@[simp]
theorem uniformWeights_apply {J : ℕ} (hJ : 0 < J) (j : Fin J) :
    (uniformWeights hJ).weights j = (J : ℝ≥0)⁻¹ := by
  unfold uniformWeights
  simp

/-- Uniform discretized prior `ρ_j = 1 / J` over `J` candidate realizations `Θ^(j)`. -/
def uniformDiscretePrior {L J : ℕ} (arch : BNNArchitecture L) (hJ : 0 < J)
    (candidates : Fin J → InteriorParams arch) : DiscretePrior arch J where
  candidates := candidates
  weights := uniformWeights hJ

@[simp]
theorem uniformDiscretePrior_candidates {L J : ℕ} (arch : BNNArchitecture L) (hJ : 0 < J)
    (candidates : Fin J → InteriorParams arch) :
    (uniformDiscretePrior arch hJ candidates).candidates = candidates := (rfl)

@[simp]
theorem uniformDiscretePrior_weights {L J : ℕ} (arch : BNNArchitecture L) (hJ : 0 < J)
    (candidates : Fin J → InteriorParams arch) :
    (uniformDiscretePrior arch hJ candidates).weights = uniformWeights hJ := (rfl)

/-- Sample-space regularized Gram matrix `K_n = p⁻¹ X_Lᵀ X_L + γ² I_n ∈ ℝ^{n × n}`. -/
def gramKernelN {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (p : ℝ)⁻¹ • (X_Lᵀ * X_L) + γ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem gramKernelN_def {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ) :
    gramKernelN p γ X_L = (p : ℝ)⁻¹ • (X_Lᵀ * X_L) + γ ^ 2 • 1 := (rfl)

/-- Feature-space regularized covariance matrix `K_p = p⁻¹ X_L X_Lᵀ + γ² I_p ∈ ℝ^{p × p}`. -/
def gramKernelP {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (p : ℝ)⁻¹ • (X_L * X_Lᵀ) + γ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)

theorem gramKernelP_def {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ) :
    gramKernelP p γ X_L = (p : ℝ)⁻¹ • (X_L * X_Lᵀ) + γ ^ 2 • 1 := (rfl)

theorem gramKernelN_posDef {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) : (gramKernelN p γ X_L).PosDef := by
  have h1 : ((p : ℝ)⁻¹ • (X_Lᵀ * X_L)).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self X_L).smul (inv_nonneg.mpr (Nat.cast_nonneg p))
  have h2 : (γ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_ne_zero hγ)
  exact Matrix.PosDef.posSemidef_add h1 h2

theorem gramKernelP_posDef {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) : (gramKernelP p γ X_L).PosDef := by
  have h1 : ((p : ℝ)⁻¹ • (X_L * X_Lᵀ)).PosSemidef :=
    (Matrix.posSemidef_self_mul_conjTranspose X_L).smul (inv_nonneg.mpr (Nat.cast_nonneg p))
  have h2 : (γ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_ne_zero hγ)
  exact Matrix.PosDef.posSemidef_add h1 h2

/-- Conditional posterior predictive mean `p⁻¹ x̃_Lᵀ X_L (p⁻¹ X_Lᵀ X_L + γ² I_n)⁻¹ Y`
given interior features `X_L`. -/
def condPredMean {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (Y : Fin n → ℝ) (x_tilde : Fin p → ℝ) : ℝ :=
  (p : ℝ)⁻¹ * (x_tilde ⬝ᵥ (X_L *ᵥ ((gramKernelN p γ X_L)⁻¹ *ᵥ Y)))

theorem condPredMean_def {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (Y : Fin n → ℝ) (x_tilde : Fin p → ℝ) :
    condPredMean p γ X_L Y x_tilde =
      (p : ℝ)⁻¹ * (x_tilde ⬝ᵥ (X_L *ᵥ ((gramKernelN p γ X_L)⁻¹ *ᵥ Y))) := (rfl)

/-- Conditional posterior predictive variance
`γ² + γ² p⁻¹ x̃_Lᵀ (p⁻¹ X_L X_Lᵀ + γ² I_p)⁻¹ x̃_L` given interior features `X_L`. -/
def condPredVar {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (x_tilde : Fin p → ℝ) : ℝ :=
  γ ^ 2 + γ ^ 2 * (p : ℝ)⁻¹ * (x_tilde ⬝ᵥ ((gramKernelP p γ X_L)⁻¹ *ᵥ x_tilde))

theorem condPredVar_def {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (x_tilde : Fin p → ℝ) :
    condPredVar p γ X_L x_tilde =
      γ ^ 2 + γ ^ 2 * (p : ℝ)⁻¹ * (x_tilde ⬝ᵥ ((gramKernelP p γ X_L)⁻¹ *ᵥ x_tilde)) := (rfl)

theorem condPredVar_pos {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (x_tilde : Fin p → ℝ) :
    0 < condPredVar p γ X_L x_tilde := by
  rw [condPredVar_def]
  have hK : (gramKernelP p γ X_L).PosDef := gramKernelP_posDef p hγ X_L
  have hinv : (gramKernelP p γ X_L)⁻¹.PosSemidef := hK.posSemidef.inv
  have hquad : 0 ≤ x_tilde ⬝ᵥ ((gramKernelP p γ X_L)⁻¹ *ᵥ x_tilde) := by
    simpa using hinv.dotProduct_mulVec_nonneg x_tilde
  have hterm : 0 ≤ γ ^ 2 * (p : ℝ)⁻¹ * (x_tilde ⬝ᵥ ((gramKernelP p γ X_L)⁻¹ *ᵥ x_tilde)) :=
    mul_nonneg (mul_nonneg (sq_nonneg γ) (inv_nonneg.mpr (Nat.cast_nonneg p))) hquad
  linarith [sq_pos_of_ne_zero hγ]

/-- Conditional Gaussian posterior predictive measure `π(ỹ | X_1, Y, x̃_1, Θ^(j))`. -/
def condPredMeasure {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (Y : Fin n → ℝ) (x_tilde : Fin p → ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal (condPredMean p γ X_L Y x_tilde)
    (condPredVar p γ X_L x_tilde).toNNReal

theorem condPredMeasure_def {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (Y : Fin n → ℝ) (x_tilde : Fin p → ℝ) :
    condPredMeasure p γ X_L Y x_tilde =
      ProbabilityTheory.gaussianReal (condPredMean p γ X_L Y x_tilde)
        (condPredVar p γ X_L x_tilde).toNNReal := (rfl)

/-- Conditional Gaussian posterior predictive density `π(ỹ | X_1, Y, x̃_1, Θ^(j))`. -/
def condPredPDF {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (Y : Fin n → ℝ) (x_tilde : Fin p → ℝ) (y_tilde : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal (condPredMean p γ X_L Y x_tilde)
    (condPredVar p γ X_L x_tilde).toNNReal y_tilde

theorem condPredPDF_def {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (Y : Fin n → ℝ) (x_tilde : Fin p → ℝ) (y_tilde : ℝ) :
    condPredPDF p γ X_L Y x_tilde y_tilde =
      ProbabilityTheory.gaussianPDFReal (condPredMean p γ X_L Y x_tilde)
        (condPredVar p γ X_L x_tilde).toNNReal y_tilde := (rfl)

/-- Marginal likelihood `ℒ(X_L) = 𝒩(Y; 0, p⁻¹ X_Lᵀ X_L + γ² I_n)` evaluated at training targets
`Y ∈ ℝ^n`. -/
def marginalLikelihood {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (Y : Fin n → ℝ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 (gramKernelN p γ X_L) (WithLp.toLp 2 Y)

theorem marginalLikelihood_def {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (Y : Fin n → ℝ) :
    marginalLikelihood p γ X_L Y =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (gramKernelN p γ X_L)
        (WithLp.toLp 2 Y) := (rfl)

theorem marginalLikelihood_pos {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (Y : Fin n → ℝ) :
    0 < marginalLikelihood p γ X_L Y :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos (gramKernelN_posDef p hγ X_L).det_pos 0 _

/-- Log marginal likelihood `log ℒ(X_L)`. -/
def logMarginalLikelihood {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (Y : Fin n → ℝ) : ℝ :=
  Real.log (marginalLikelihood p γ X_L Y)

theorem logMarginalLikelihood_def {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (Y : Fin n → ℝ) :
    logMarginalLikelihood p γ X_L Y = Real.log (marginalLikelihood p γ X_L Y) := (rfl)

/-- Sample-scaled log marginal likelihood `n⁻¹ log ℒ(X_L)`. -/
def scaledLogMarginalLikelihood {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (Y : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * logMarginalLikelihood p γ X_L Y

theorem scaledLogMarginalLikelihood_def {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (Y : Fin n → ℝ) :
    scaledLogMarginalLikelihood p γ X_L Y = (n : ℝ)⁻¹ * logMarginalLikelihood p γ X_L Y := (rfl)

/-- Marginal data evidence `π(Y | X_1) = ∑_{j=1}^J ρ_j ℒ(X_L(Θ^(j)))`. -/
def posteriorEvidence {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) (γ : ℝ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ) : ℝ :=
  ∑ j : Fin J,
    (prior.weights.weights j : ℝ) *
      marginalLikelihood (arch.d (Fin.last L)) γ
        (forwardBatch arch (prior.candidates j) X₁) Y

theorem posteriorEvidence_def {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) (γ : ℝ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ) :
    posteriorEvidence prior γ X₁ Y =
      ∑ j : Fin J,
        (prior.weights.weights j : ℝ) *
          marginalLikelihood (arch.d (Fin.last L)) γ
            (forwardBatch arch (prior.candidates j) X₁) Y := (rfl)

theorem posteriorEvidence_pos {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ) :
    0 < posteriorEvidence prior γ X₁ Y := by
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin J, 0 < prior.weights.weights j := by
    by_contra h
    push Not at h
    have hzero : ∀ j : Fin J, prior.weights.weights j = 0 :=
      fun j => le_antisymm (h j) bot_le
    have hsum := prior.weights.total_of_fintype
    simp [hzero] at hsum
  refine Finset.sum_pos' (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · exact mul_nonneg (NNReal.coe_nonneg _)
      (marginalLikelihood_pos _ hγ _ Y).le
  · exact mul_pos (NNReal.coe_pos.mpr hj₀)
      (marginalLikelihood_pos _ hγ _ Y)

/-- Posterior probability weight `ℙ(Θ^(j) | X_1, Y) = ρ_j ℒ(Θ^(j)) / π(Y | X_1)`. -/
def posteriorWeight {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) (γ : ℝ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ) (j : Fin J) : ℝ :=
  ((prior.weights.weights j : ℝ) *
      marginalLikelihood (arch.d (Fin.last L)) γ
        (forwardBatch arch (prior.candidates j) X₁) Y) /
    posteriorEvidence prior γ X₁ Y

theorem posteriorWeight_def {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) (γ : ℝ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ) (j : Fin J) :
    posteriorWeight prior γ X₁ Y j =
      ((prior.weights.weights j : ℝ) *
          marginalLikelihood (arch.d (Fin.last L)) γ
            (forwardBatch arch (prior.candidates j) X₁) Y) /
        posteriorEvidence prior γ X₁ Y := (rfl)

theorem posteriorWeight_nonneg {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ) (j : Fin J) :
    0 ≤ posteriorWeight prior γ X₁ Y j :=
  div_nonneg
    (mul_nonneg (NNReal.coe_nonneg _) (marginalLikelihood_pos _ hγ _ Y).le)
    (posteriorEvidence_pos prior hγ X₁ Y).le

theorem sum_posteriorWeight_eq_one {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ) :
    ∑ j : Fin J, posteriorWeight prior γ X₁ Y j = 1 := by
  unfold posteriorWeight
  rw [← Finset.sum_div]
  exact div_self (posteriorEvidence_pos prior hγ X₁ Y).ne'

/-- Posterior mixture weights packaged as a `StdSimplex ℝ≥0 (Fin J)`. -/
def posteriorSimplex {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ) : StdSimplex ℝ≥0 (Fin J) where
  weights := Finsupp.equivFunOnFinite.symm fun j => (posteriorWeight prior γ X₁ Y j).toNNReal
  nonneg := fun _ => bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    apply NNReal.coe_injective
    push_cast
    have hcoe : ∀ j : Fin J,
        ((posteriorWeight prior γ X₁ Y j).toNNReal : ℝ) = posteriorWeight prior γ X₁ Y j :=
      fun j => Real.coe_toNNReal _ (posteriorWeight_nonneg prior hγ X₁ Y j)
    simp_rw [hcoe]
    exact sum_posteriorWeight_eq_one prior hγ X₁ Y

@[simp]
theorem posteriorSimplex_weights_apply {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ) (j : Fin J) :
    ((posteriorSimplex prior hγ X₁ Y).weights j : ℝ) = posteriorWeight prior γ X₁ Y j := by
  unfold posteriorSimplex
  simp [Real.coe_toNNReal _ (posteriorWeight_nonneg prior hγ X₁ Y j)]

/-- Posterior predictive distribution `π(ỹ | X_1, Y, x̃_1)` represented as a `J`-component
`TauCeti.Probability.gaussianMixtureMeasure`. -/
def posteriorPredictiveMeasure {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ)
    (x_tilde₀ : Fin (arch.d 0) → ℝ) : Measure ℝ :=
  TauCeti.Probability.gaussianMixtureMeasure
    (posteriorSimplex prior hγ X₁ Y)
    (fun j => condPredMean (arch.d (Fin.last L)) γ
      (forwardBatch arch (prior.candidates j) X₁) Y
      (forwardFeatures arch (prior.candidates j) x_tilde₀))
    (fun j => (condPredVar (arch.d (Fin.last L)) γ
      (forwardBatch arch (prior.candidates j) X₁)
      (forwardFeatures arch (prior.candidates j) x_tilde₀)).toNNReal)

theorem posteriorPredictiveMeasure_def {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ)
    (x_tilde₀ : Fin (arch.d 0) → ℝ) :
    posteriorPredictiveMeasure prior hγ X₁ Y x_tilde₀ =
      TauCeti.Probability.gaussianMixtureMeasure
        (posteriorSimplex prior hγ X₁ Y)
        (fun j => condPredMean (arch.d (Fin.last L)) γ
          (forwardBatch arch (prior.candidates j) X₁) Y
          (forwardFeatures arch (prior.candidates j) x_tilde₀))
        (fun j => (condPredVar (arch.d (Fin.last L)) γ
          (forwardBatch arch (prior.candidates j) X₁)
          (forwardFeatures arch (prior.candidates j) x_tilde₀)).toNNReal) := (rfl)

/-- Posterior predictive density `π(ỹ | X_1, Y, x̃_1)` expressed as the weighted sum
`∑_{j=1}^J ℙ(Θ^(j) | X_1, Y) π(ỹ | X_1, Y, x̃_1, Θ^(j))`. -/
def posteriorPredictivePDF {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) (γ : ℝ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ)
    (x_tilde₀ : Fin (arch.d 0) → ℝ) (y_tilde : ℝ) : ℝ :=
  ∑ j : Fin J,
    posteriorWeight prior γ X₁ Y j *
      condPredPDF (arch.d (Fin.last L)) γ
        (forwardBatch arch (prior.candidates j) X₁) Y
        (forwardFeatures arch (prior.candidates j) x_tilde₀) y_tilde

theorem posteriorPredictivePDF_def {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) (γ : ℝ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ)
    (x_tilde₀ : Fin (arch.d 0) → ℝ) (y_tilde : ℝ) :
    posteriorPredictivePDF prior γ X₁ Y x_tilde₀ y_tilde =
      ∑ j : Fin J,
        posteriorWeight prior γ X₁ Y j *
          condPredPDF (arch.d (Fin.last L)) γ
            (forwardBatch arch (prior.candidates j) X₁) Y
            (forwardFeatures arch (prior.candidates j) x_tilde₀) y_tilde := (rfl)

end Papers.arxiv_2501_11773
