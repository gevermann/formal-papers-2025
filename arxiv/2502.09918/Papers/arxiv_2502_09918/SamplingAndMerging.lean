module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Knaup, Jovin D'sa, Behdad Chalaki,
   Hossein Nourkhiz Mahjoub, Ehsan Moradi-Pari, Panagiotis Tsiotras, "Dual Control for
   Interactive Autonomous Merging with Model Predictive Diffusion", arXiv:2502.09918 (v1),
   https://arxiv.org/abs/2502.09918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2502_09918.BayesianFiltering
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Density

/-!
# Particle Filtering, SAA Entropy Dual-Control Effect, and Merging Dynamics

This module formalizes particle-filter weight propagation and the sample-average approximation
surrogate for receding-horizon dual control (`main.tex:809-860`), together with the multi-vehicle
kinematic bicycle merging model, Gaussian Euler discretization, and indicator-penalized quadratic
costs (`main.tex:902-971`) of Knaup et al., `arXiv:2502.09918v1`.

## Main declarations

* `Papers.«arxiv-2502.09918».particleWeightUpdate`,
  `Papers.«arxiv-2502.09918».particleWeights`,
  `Papers.«arxiv-2502.09918».particleWeights_sum_eq_one`,
  `Papers.«arxiv-2502.09918».particleWeights_eq_normalized_likelihood`: online particle-filter
  weight recursion and simplex normalization (`eq:particle_sampling`, `eq:particle_weight_update`).
* `Papers.«arxiv-2502.09918».saaPredictedStep`,
  `Papers.«arxiv-2502.09918».saaPredictedStep_entropy_eq_log_iff`,
  `Papers.«arxiv-2502.09918».saaPredictedStep_entropy_lt_log_iff`,
  `Papers.«arxiv-2502.09918».saaBeliefPMF`,
  `Papers.«arxiv-2502.09918».saaMeanState`,
  `Papers.«arxiv-2502.09918».saaPredictedWeights`,
  `Papers.«arxiv-2502.09918».saaCost`,
  `Papers.«arxiv-2502.09918».saaProblemCost`,
  `Papers.«arxiv-2502.09918».saaProblem_dual_control_effect`,
  `Papers.«arxiv-2502.09918».saa_surrogate_dual_control_effect`: SAA weight update (`prob:saa`,
  `const:saa_weights`), general categorical Shannon-entropy characterization over `m + 1`
  particles, `u_plan`-coupled SAA dual-control theorem, and 3-particle linear-Gaussian witness.
* `Papers.«arxiv-2502.09918».MergeState`,
  `Papers.«arxiv-2502.09918».ControlBounds`,
  `Papers.«arxiv-2502.09918».slipAngle`,
  `Papers.«arxiv-2502.09918».bicycleDeriv`,
  `Papers.«arxiv-2502.09918».mergeDriftEuler`,
  `Papers.«arxiv-2502.09918».mergingTransitionDensity`,
  `Papers.«arxiv-2502.09918».mergingTransition_isMarkov`: kinematic bicycle merging dynamics
  with MR-IDM traffic inputs and Gaussian Euler transition density.
* `Papers.«arxiv-2502.09918».MergePenalties`,
  `Papers.«arxiv-2502.09918».mergingStageCost`,
  `Papers.«arxiv-2502.09918».mergingTerminalCost`,
  `Papers.«arxiv-2502.09918».nonvacuity_mergingModel`: quadratic + indicator-penalty costs and
  joint non-vacuity on a two-vehicle autonomous merging instance.

## Source correspondence

* `main.tex:815-824` (`eq:particle_sampling`, `eq:particle_weight_update`):
  `particleWeightUpdate`, `particleWeights`, `particleWeights_sum_eq_one`,
  `particleWeights_eq_normalized_likelihood`.
* `main.tex:831-859` (`eq:predicted_resampling`, `eq:predicted_weight_update`, `prob:saa`,
  `const:saa_weights`): `saaPredictedStep`, `saaBeliefPMF`, `saaMeanState`,
  `saaPredictedWeights`, `saaCost`, `saaProblemCost`, `saaPredictedStep_entropy_eq_log_iff`,
  `saaPredictedStep_entropy_lt_log_iff`, `saaProblem_dual_control_effect`,
  `saa_surrogate_dual_control_effect`.
* `main.tex:908-968`: `MergeState`, `ControlBounds`, `slipAngle`, `bicycleDeriv`,
  `mergeDriftEuler`, `mergingTransitionDensity`, `mergingTransition_isMarkov`, `MergePenalties`,
  `mergingStageCost`, `mergingTerminalCost`, `nonvacuity_mergingModel`.
-/

public section

namespace Papers.arxiv_2502_09918

open MeasureTheory ProbabilityTheory Real InformationTheory InnerProductSpace TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

section ParticleFilteringAndSAA

variable {Θ X U : Type*}

/-- Single-step normalized particle weight update
`ω'_{j} = ω_j L(θ_j) / ∑_i ω_i L(θ_i)` (`eq:particle_weight_update`, `main.tex:822`). -/
noncomputable def particleWeightUpdate {m : ℕ} (w : Fin (m + 1) → ℝ)
    (like : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : ℝ :=
  (w j * like j) / ∑ i, w i * like i

lemma particleWeightUpdate_def {m : ℕ} (w like : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    particleWeightUpdate w like j = (w j * like j) / ∑ i, w i * like i :=
  (rfl)

/-- Recursive particle-filter weights over `t` observed state transitions starting from uniform
weights `ω₀ j = 1 / (m + 1)` (`eq:particle_sampling`, `eq:particle_weight_update`,
`main.tex:819-824`). -/
noncomputable def particleWeights {m : ℕ} (f : X → U → Θ → X → ℝ) (θ : Fin (m + 1) → Θ) :
    ℕ → (ℕ → X) → (ℕ → U) → Fin (m + 1) → ℝ
  | 0, _, _, _ => ((m + 1 : ℕ) : ℝ)⁻¹
  | t + 1, x, u, j =>
      particleWeightUpdate (particleWeights f θ t x u)
        (fun i => f (x t) (u t) (θ i) (x (t + 1))) j

@[simp]
lemma particleWeights_zero {m : ℕ} (f : X → U → Θ → X → ℝ) (θ : Fin (m + 1) → Θ)
    (x : ℕ → X) (u : ℕ → U) (j : Fin (m + 1)) :
    particleWeights f θ 0 x u j = ((m + 1 : ℕ) : ℝ)⁻¹ :=
  (rfl)

lemma particleWeights_succ {m : ℕ} (f : X → U → Θ → X → ℝ) (θ : Fin (m + 1) → Θ)
    (t : ℕ) (x : ℕ → X) (u : ℕ → U) (j : Fin (m + 1)) :
    particleWeights f θ (t + 1) x u j =
      particleWeightUpdate (particleWeights f θ t x u)
        (fun i => f (x t) (u t) (θ i) (x (t + 1))) j :=
  (rfl)

/-- Particle weights remain nonnegative when transition likelihoods are nonnegative. -/
theorem particleWeights_nonneg {m : ℕ} (f : X → U → Θ → X → ℝ) (θ : Fin (m + 1) → Θ)
    (hf_nn : ∀ x₀ u₀ ϑ x₁, 0 ≤ f x₀ u₀ ϑ x₁) (t : ℕ) (x : ℕ → X) (u : ℕ → U)
    (j : Fin (m + 1)) :
    0 ≤ particleWeights f θ t x u j := by
  induction t generalizing j with
  | zero =>
    rw [particleWeights_zero]
    positivity
  | succ t ih =>
    rw [particleWeights_succ, particleWeightUpdate_def]
    have hnum : 0 ≤ particleWeights f θ t x u j * f (x t) (u t) (θ j) (x (t + 1)) :=
      mul_nonneg (ih j) (hf_nn _ _ _ _)
    have hden : 0 ≤ ∑ i, particleWeights f θ t x u i * f (x t) (u t) (θ i) (x (t + 1)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (hf_nn _ _ _ _)
    exact div_nonneg hnum hden

/-- Particle weights remain normalized on the probability simplex (`∑ j, ω_t j = 1`) whenever the
normalizing sum at each step is nonzero. -/
theorem particleWeights_sum_eq_one {m : ℕ} (f : X → U → Θ → X → ℝ) (θ : Fin (m + 1) → Θ)
    (t : ℕ) (x : ℕ → X) (u : ℕ → U)
    (hden : ∀ s < t, ∑ i, particleWeights f θ s x u i * f (x s) (u s) (θ i) (x (s + 1)) ≠ 0) :
    ∑ j, particleWeights f θ t x u j = 1 := by
  induction t with
  | zero =>
    simp only [particleWeights_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  | succ t _ =>
    have hsum_ne :
        ∑ i, particleWeights f θ t x u i * f (x t) (u t) (θ i) (x (t + 1)) ≠ 0 :=
      hden t (Nat.lt_succ_self t)
    simp only [particleWeights_succ, particleWeightUpdate_def, ← Finset.sum_div]
    exact div_self hsum_ne

/-- Closed-form equivalence between recursive particle weights and normalized batch history
likelihoods (`eq:particle_weight_update`, `main.tex:822`). -/
theorem particleWeights_eq_normalized_likelihood {m : ℕ} (f : X → U → Θ → X → ℝ)
    (θ : Fin (m + 1) → Θ) (t : ℕ) (x : ℕ → X) (u : ℕ → U)
    (hlike_ne : ∀ s < t, ∑ i, ∏ r ∈ Finset.range (s + 1), f (x r) (u r) (θ i) (x (r + 1)) ≠ 0) :
    ∀ j : Fin (m + 1),
      particleWeights f θ t x u j =
        (∏ r ∈ Finset.range t, f (x r) (u r) (θ j) (x (r + 1))) /
          ∑ i, ∏ r ∈ Finset.range t, f (x r) (u r) (θ i) (x (r + 1)) := by
  induction t with
  | zero =>
    intro j
    simp only [particleWeights_zero, Finset.range_zero, Finset.prod_empty, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_div]
  | succ t ih =>
    intro j
    have ih' := fun i => ih (fun s hs => hlike_ne s (Nat.lt_succ_of_lt hs)) i
    have hZ_ne : ∑ i, ∏ r ∈ Finset.range t, f (x r) (u r) (θ i) (x (r + 1)) ≠ 0 := by
      cases t with
      | zero =>
        simp only [Finset.range_zero, Finset.prod_empty, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      | succ t' => exact hlike_ne t' (by omega)
    have hden_t :
        ∑ i, particleWeights f θ t x u i * f (x t) (u t) (θ i) (x (t + 1)) =
          (∑ i, ∏ r ∈ Finset.range (t + 1), f (x r) (u r) (θ i) (x (r + 1))) /
            ∑ i, ∏ r ∈ Finset.range t, f (x r) (u r) (θ i) (x (r + 1)) := by
      have hterm :
          ∀ i : Fin (m + 1),
            particleWeights f θ t x u i * f (x t) (u t) (θ i) (x (t + 1)) =
              (∏ r ∈ Finset.range (t + 1), f (x r) (u r) (θ i) (x (r + 1))) /
                ∑ r, ∏ s ∈ Finset.range t, f (x s) (u s) (θ r) (x (s + 1)) := by
        intro i
        rw [ih' i, Finset.prod_range_succ, div_mul_eq_mul_div]
      simp_rw [hterm, ← Finset.sum_div]
    rw [particleWeights_succ, particleWeightUpdate_def, hden_t, ih' j]
    rw [Finset.prod_range_succ, div_mul_eq_mul_div, div_div_div_cancel_right₀ hZ_ne]

/-- One-step predicted SAA particle weight update conditioned on predicted mean state `x_mean`
(`eq:predicted_weight_update`, `main.tex:837`, `const:saa_weights`, `main.tex:849`). -/
noncomputable def saaPredictedStep {m : ℕ} (f_step : Θ → X → ℝ) (θ_hat : Fin (m + 1) → Θ)
    (x_mean : X) (w : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  particleWeightUpdate w (fun j => f_step (θ_hat j) x_mean)

lemma saaPredictedStep_def {m : ℕ} (f_step : Θ → X → ℝ) (θ_hat : Fin (m + 1) → Θ)
    (x_mean : X) (w : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    saaPredictedStep f_step θ_hat x_mean w j =
      (w j * f_step (θ_hat j) x_mean) / ∑ i, w i * f_step (θ_hat i) x_mean :=
  (rfl)

/-- Single-step SAA predicted weights remain nonnegative when input weights and particle
likelihoods are nonnegative. -/
theorem saaPredictedStep_nonneg {m : ℕ} (f_step : Θ → X → ℝ) (θ_hat : Fin (m + 1) → Θ)
    (x_mean : X) {w : Fin (m + 1) → ℝ} (hw_nn : ∀ j, 0 ≤ w j)
    (hf_nn : ∀ j, 0 ≤ f_step (θ_hat j) x_mean) (j : Fin (m + 1)) :
    0 ≤ saaPredictedStep f_step θ_hat x_mean w j := by
  rw [saaPredictedStep_def]
  exact div_nonneg (mul_nonneg (hw_nn j) (hf_nn j))
    (Finset.sum_nonneg fun i _ => mul_nonneg (hw_nn i) (hf_nn i))

/-- Single-step SAA predicted weights sum to `1` whenever the weighted likelihood sum is nonzero.
-/
theorem saaPredictedStep_sum_eq_one {m : ℕ} (f_step : Θ → X → ℝ) (θ_hat : Fin (m + 1) → Θ)
    (x_mean : X) {w : Fin (m + 1) → ℝ}
    (hden : ∑ i, w i * f_step (θ_hat i) x_mean ≠ 0) :
    ∑ j, saaPredictedStep f_step θ_hat x_mean w j = 1 := by
  simp only [saaPredictedStep_def, ← Finset.sum_div]
  exact div_self hden

/-- Categorical probability mass function on particle indices `Fin (m + 1)` induced by a normalized
nonnegative weight vector. -/
noncomputable def saaBeliefPMF {m : ℕ} (w : Fin (m + 1) → ℝ) (hw_nn : ∀ j, 0 ≤ w j)
    (hw_sum : ∑ j, w j = 1) : PMF (Fin (m + 1)) :=
  PMF.ofFintype (fun j => ENNReal.ofReal (w j)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw_nn j), hw_sum, ENNReal.ofReal_one]

@[simp]
lemma saaBeliefPMF_apply {m : ℕ} (w : Fin (m + 1) → ℝ) (hw_nn : ∀ j, 0 ≤ w j)
    (hw_sum : ∑ j, w j = 1) (j : Fin (m + 1)) :
    saaBeliefPMF w hw_nn hw_sum j = ENNReal.ofReal (w j) :=
  PMF.ofFintype_apply _ j

private lemma saaPredictedStep_unif_den_pos {m : ℕ} (f_step : Θ → X → ℝ)
    (θ_hat : Fin (m + 1) → Θ) (x_mean : X)
    (hf_nn : ∀ j, 0 ≤ f_step (θ_hat j) x_mean) (hf_pos : ∃ j, 0 < f_step (θ_hat j) x_mean) :
    0 < ∑ i : Fin (m + 1), ((m + 1 : ℕ) : ℝ)⁻¹ * f_step (θ_hat i) x_mean := by
  obtain ⟨j₀, hj₀⟩ := hf_pos
  have hw0_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
  have hterm_pos : 0 < ((m + 1 : ℕ) : ℝ)⁻¹ * f_step (θ_hat j₀) x_mean :=
    mul_pos hw0_pos hj₀
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum
      (f := fun i : Fin (m + 1) => ((m + 1 : ℕ) : ℝ)⁻¹ * f_step (θ_hat i) x_mean)
      (fun i _ => mul_nonneg hw0_pos.le (hf_nn i)) (Finset.mem_univ j₀))

/-- From uniform initial weights `w₀ j = 1 / (m + 1)`, the one-step SAA belief PMF equals the
uniform distribution on `Fin (m + 1)` iff the mean-state likelihood `j ↦ f_step (θ_hat j) x_mean`
is constant across particles. -/
theorem saaBeliefPMF_eq_uniform_iff {m : ℕ} (f_step : Θ → X → ℝ) (θ_hat : Fin (m + 1) → Θ)
    (x_mean : X) (hf_nn : ∀ j, 0 ≤ f_step (θ_hat j) x_mean)
    (hf_pos : ∃ j, 0 < f_step (θ_hat j) x_mean)
    (hw_nn : ∀ j, 0 ≤ saaPredictedStep f_step θ_hat x_mean (fun _ => ((m + 1 : ℕ) : ℝ)⁻¹) j)
    (hw_sum : ∑ j, saaPredictedStep f_step θ_hat x_mean (fun _ => ((m + 1 : ℕ) : ℝ)⁻¹) j = 1) :
    saaBeliefPMF (saaPredictedStep f_step θ_hat x_mean (fun _ => ((m + 1 : ℕ) : ℝ)⁻¹))
        hw_nn hw_sum = PMF.uniformFintype (Fin (m + 1)) ↔
      ∀ i j : Fin (m + 1), f_step (θ_hat i) x_mean = f_step (θ_hat j) x_mean := by
  have hden_pos :
      0 < ∑ r : Fin (m + 1), ((m + 1 : ℕ) : ℝ)⁻¹ * f_step (θ_hat r) x_mean :=
    saaPredictedStep_unif_den_pos f_step θ_hat x_mean hf_nn hf_pos
  constructor
  · intro heq i j
    have hi := congrArg (fun p : PMF (Fin (m + 1)) => (p i).toReal) heq
    have hj := congrArg (fun p : PMF (Fin (m + 1)) => (p j).toReal) heq
    simp only [saaBeliefPMF_apply, PMF.uniformFintype_apply, Fintype.card_fin] at hi hj
    rw [ENNReal.toReal_ofReal (hw_nn i)] at hi
    rw [ENNReal.toReal_ofReal (hw_nn j)] at hj
    have hw_eq :
        saaPredictedStep f_step θ_hat x_mean (fun _ => ((m + 1 : ℕ) : ℝ)⁻¹) i =
          saaPredictedStep f_step θ_hat x_mean (fun _ => ((m + 1 : ℕ) : ℝ)⁻¹) j :=
      hi.trans hj.symm
    have hmul := congrArg
      (· * ∑ r : Fin (m + 1), ((m + 1 : ℕ) : ℝ)⁻¹ * f_step (θ_hat r) x_mean) hw_eq
    simp only [saaPredictedStep_def] at hmul
    rw [div_mul_cancel₀ _ hden_pos.ne', div_mul_cancel₀ _ hden_pos.ne'] at hmul
    have hw0_ne : (((m + 1 : ℕ) : ℝ)⁻¹) ≠ 0 := by positivity
    exact mul_left_cancel₀ hw0_ne hmul
  · intro hconst
    obtain ⟨j₀, hj₀⟩ := hf_pos
    ext j
    rw [saaBeliefPMF_apply, PMF.uniformFintype_apply, Fintype.card_fin, saaPredictedStep_def]
    have hsum_eq :
        (∑ i : Fin (m + 1), ((m + 1 : ℕ) : ℝ)⁻¹ * f_step (θ_hat i) x_mean) =
          f_step (θ_hat j₀) x_mean := by
      simp_rw [fun i => hconst i j₀]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      have hmn : ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹ = 1 :=
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
      rw [hmn, one_mul]
    have hinv : ENNReal.ofReal (((m + 1 : ℕ) : ℝ)⁻¹) = (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
    rw [hconst j j₀, hsum_eq, mul_div_cancel_right₀ _ hj₀.ne', hinv]

/-- General SAA Shannon-entropy maximality characterization: starting from uniform weights
`1 / (m + 1)`, the induced categorical belief PMF attains maximal entropy `Real.log (m + 1)` iff
all particles receive equal likelihood at the predicted mean state `x_mean`. -/
theorem saaPredictedStep_entropy_eq_log_iff {m : ℕ} (f_step : Θ → X → ℝ) (θ_hat : Fin (m + 1) → Θ)
    (x_mean : X) (hf_nn : ∀ j, 0 ≤ f_step (θ_hat j) x_mean)
    (hf_pos : ∃ j, 0 < f_step (θ_hat j) x_mean)
    (hw_nn : ∀ j, 0 ≤ saaPredictedStep f_step θ_hat x_mean (fun _ => ((m + 1 : ℕ) : ℝ)⁻¹) j)
    (hw_sum : ∑ j, saaPredictedStep f_step θ_hat x_mean (fun _ => ((m + 1 : ℕ) : ℝ)⁻¹) j = 1) :
    pmfShannonEntropyReal
        (saaBeliefPMF (saaPredictedStep f_step θ_hat x_mean (fun _ => ((m + 1 : ℕ) : ℝ)⁻¹))
          hw_nn hw_sum) = Real.log (m + 1) ↔
      ∀ i j : Fin (m + 1), f_step (θ_hat i) x_mean = f_step (θ_hat j) x_mean := by
  have hcard : Real.log (Fintype.card (Fin (m + 1))) = Real.log (m + 1) := by
    rw [Fintype.card_fin]
    norm_cast
  rw [← hcard, pmfShannonEntropyReal_eq_log_card_iff,
    saaBeliefPMF_eq_uniform_iff f_step θ_hat x_mean hf_nn hf_pos hw_nn hw_sum]

/-- General SAA dual-control entropy reduction theorem (`main.tex:854-859`): starting from uniform
weights `1 / (m + 1)`, the categorical belief entropy is strictly below `Real.log (m + 1)` iff the
mean-state likelihood distinguishes at least two particles `θ_hat i` and `θ_hat j`. -/
theorem saaPredictedStep_entropy_lt_log_iff {m : ℕ} (f_step : Θ → X → ℝ) (θ_hat : Fin (m + 1) → Θ)
    (x_mean : X) (hf_nn : ∀ j, 0 ≤ f_step (θ_hat j) x_mean)
    (hf_pos : ∃ j, 0 < f_step (θ_hat j) x_mean)
    (hw_nn : ∀ j, 0 ≤ saaPredictedStep f_step θ_hat x_mean (fun _ => ((m + 1 : ℕ) : ℝ)⁻¹) j)
    (hw_sum : ∑ j, saaPredictedStep f_step θ_hat x_mean (fun _ => ((m + 1 : ℕ) : ℝ)⁻¹) j = 1) :
    pmfShannonEntropyReal
        (saaBeliefPMF (saaPredictedStep f_step θ_hat x_mean (fun _ => ((m + 1 : ℕ) : ℝ)⁻¹))
          hw_nn hw_sum) < Real.log (m + 1) ↔
      ∃ i j : Fin (m + 1), f_step (θ_hat i) x_mean ≠ f_step (θ_hat j) x_mean := by
  have hle : pmfShannonEntropyReal
      (saaBeliefPMF (saaPredictedStep f_step θ_hat x_mean (fun _ => ((m + 1 : ℕ) : ℝ)⁻¹))
        hw_nn hw_sum) ≤ Real.log (m + 1) := by
    have hcard : Real.log (Fintype.card (Fin (m + 1))) = Real.log (m + 1) := by
      rw [Fintype.card_fin]
      norm_cast
    simpa [hcard] using pmfShannonEntropyReal_le_log_card
      (saaBeliefPMF (saaPredictedStep f_step θ_hat x_mean (fun _ => ((m + 1 : ℕ) : ℝ)⁻¹))
        hw_nn hw_sum)
  rw [lt_iff_le_and_ne, iff_true_intro hle, true_and, ne_eq,
    saaPredictedStep_entropy_eq_log_iff f_step θ_hat x_mean hf_nn hf_pos hw_nn hw_sum]
  push Not
  rfl

/-- Predicted particle ensemble mean state `x̄_k = (1 / N_hat) ∑_{i=1}^{N_hat} x_{k|t}^i`
(`const:saa_weights`, `main.tex:849`). -/
noncomputable def saaMeanState {N_hat : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x_part : Fin N_hat → ℕ → E) (k : ℕ) : E :=
  (N_hat : ℝ)⁻¹ • ∑ i : Fin N_hat, x_part i k

/-- Recursive multi-step SAA predicted belief weights `ŵ_{t+r|t}` (`eq:predicted_weight_update`,
`main.tex:837`, `const:saa_weights`, `main.tex:849`), starting from uniform `1 / (m + 1)` at `r = 0`
and conditioning step `r + 1` on `u_plan` and the ensemble mean `saaMeanState x_part (t + r + 1)`.
-/
noncomputable def saaPredictedWeights {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f_pred : E → (ℕ → U) → ℕ → Θ → E → ℝ) (θ_hat : Fin (m + 1) → Θ)
    (x_init : E) (u_plan : ℕ → U) (x_part : Fin (m + 1) → ℕ → E) (t : ℕ) :
    ℕ → Fin (m + 1) → ℝ
  | 0 => fun _ => ((m + 1 : ℕ) : ℝ)⁻¹
  | r + 1 =>
      saaPredictedStep (f_pred x_init u_plan (t + r)) θ_hat
        (saaMeanState x_part (t + r + 1))
        (saaPredictedWeights f_pred θ_hat x_init u_plan x_part t r)

@[simp]
lemma saaPredictedWeights_zero {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f_pred : E → (ℕ → U) → ℕ → Θ → E → ℝ) (θ_hat : Fin (m + 1) → Θ)
    (x_init : E) (u_plan : ℕ → U) (x_part : Fin (m + 1) → ℕ → E) (t : ℕ) :
    saaPredictedWeights f_pred θ_hat x_init u_plan x_part t 0 = fun _ => ((m + 1 : ℕ) : ℝ)⁻¹ :=
  (rfl)

@[simp]
lemma saaPredictedWeights_succ {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f_pred : E → (ℕ → U) → ℕ → Θ → E → ℝ) (θ_hat : Fin (m + 1) → Θ)
    (x_init : E) (u_plan : ℕ → U) (x_part : Fin (m + 1) → ℕ → E) (t r : ℕ) :
    saaPredictedWeights f_pred θ_hat x_init u_plan x_part t (r + 1) =
      saaPredictedStep (f_pred x_init u_plan (t + r)) θ_hat
        (saaMeanState x_part (t + r + 1))
        (saaPredictedWeights f_pred θ_hat x_init u_plan x_part t r) :=
  (rfl)

/-- Recursive multi-step SAA weights remain nonnegative whenever predicted particle likelihoods are
nonnegative. -/
theorem saaPredictedWeights_nonneg {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f_pred : E → (ℕ → U) → ℕ → Θ → E → ℝ) (θ_hat : Fin (m + 1) → Θ)
    (x_init : E) (u_plan : ℕ → U) (x_part : Fin (m + 1) → ℕ → E) (t : ℕ)
    (hf_nn : ∀ r j, 0 ≤ f_pred x_init u_plan (t + r) (θ_hat j) (saaMeanState x_part (t + r + 1)))
    (r : ℕ) (j : Fin (m + 1)) :
    0 ≤ saaPredictedWeights f_pred θ_hat x_init u_plan x_part t r j := by
  induction r generalizing j with
  | zero =>
    rw [saaPredictedWeights_zero]
    positivity
  | succ r ih =>
    rw [saaPredictedWeights_succ]
    exact saaPredictedStep_nonneg _ θ_hat _ ih (hf_nn r) j

/-- Recursive multi-step SAA weights stay normalized on the probability simplex (`∑ j, w = 1`). -/
theorem saaPredictedWeights_sum_eq_one {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f_pred : E → (ℕ → U) → ℕ → Θ → E → ℝ) (θ_hat : Fin (m + 1) → Θ)
    (x_init : E) (u_plan : ℕ → U) (x_part : Fin (m + 1) → ℕ → E) (t r : ℕ)
    (hden : ∀ s < r,
      ∑ i, saaPredictedWeights f_pred θ_hat x_init u_plan x_part t s i *
        f_pred x_init u_plan (t + s) (θ_hat i) (saaMeanState x_part (t + s + 1)) ≠ 0) :
    ∑ j, saaPredictedWeights f_pred θ_hat x_init u_plan x_part t r j = 1 := by
  induction r with
  | zero =>
    simp only [saaPredictedWeights_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  | succ r _ =>
    rw [saaPredictedWeights_succ]
    exact saaPredictedStep_sum_eq_one _ θ_hat _ (hden r (Nat.lt_succ_self r))

/-- Sample-average approximation dual control cost (`prob:saa`, `cost:saa`, `main.tex:846`) over
downsampled particle trajectories `x_part : Fin N_hat → ℕ → X` and predicted weights
`w_hat : ℕ → Fin N_hat → ℝ`. -/
noncomputable def saaCost {N_hat : ℕ} (ϕ : X → ℝ) (ℓ : ℕ → X → U → ℝ) (t N : ℕ)
    (x_part : Fin N_hat → ℕ → X) (w_hat : ℕ → Fin N_hat → ℝ) (u_plan : ℕ → U) : ℝ :=
  ∑ j : Fin N_hat,
    (ϕ (x_part j (t + N)) * w_hat (t + N) j +
      ∑ k ∈ Finset.Ico t (t + N), ℓ k (x_part j k) (u_plan k) * w_hat k j)

/-- Coupled sample-average approximation objective (`prob:saa`, `cost:saa`, `const:saa_weights`,
`main.tex:844-851`) evaluating `saaCost` at the recursive `u_plan`-dependent predicted weights
`saaPredictedWeights`. -/
noncomputable def saaProblemCost {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f_pred : E → (ℕ → U) → ℕ → Θ → E → ℝ) (θ_hat : Fin (m + 1) → Θ)
    (ϕ : E → ℝ) (ℓ : ℕ → E → U → ℝ) (x_init : E) (t N : ℕ)
    (x_part : Fin (m + 1) → ℕ → E) (u_plan : ℕ → U) : ℝ :=
  saaCost ϕ ℓ t N x_part
    (fun k => saaPredictedWeights f_pred θ_hat x_init u_plan x_part t (k - t)) u_plan

lemma saaProblemCost_def {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f_pred : E → (ℕ → U) → ℕ → Θ → E → ℝ) (θ_hat : Fin (m + 1) → Θ)
    (ϕ : E → ℝ) (ℓ : ℕ → E → U → ℝ) (x_init : E) (t N : ℕ)
    (x_part : Fin (m + 1) → ℕ → E) (u_plan : ℕ → U) :
    saaProblemCost f_pred θ_hat ϕ ℓ x_init t N x_part u_plan =
      saaCost ϕ ℓ t N x_part
        (fun k => saaPredictedWeights f_pred θ_hat x_init u_plan x_part t (k - t)) u_plan :=
  (rfl)

/-- General dual-control entropy theorem for `prob:saa` (`main.tex:854-859`): for arbitrary
particle count `m + 1`, particle ensemble `θ_hat`, and objective `saaProblemCost` coupled to
`u_plan` via `saaPredictedWeights` (`const:saa_weights`), a non-probing control plan `u₁` with
constant step-1 mean-state likelihoods keeps step-1 belief entropy at `Real.log (m + 1)`, whereas
a probing control plan `u₂` distinguishing at least two particles strictly reduces the predicted
belief entropy below `Real.log (m + 1)`. -/
theorem saaProblem_dual_control_effect {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f_pred : E → (ℕ → U) → ℕ → Θ → E → ℝ) (θ_hat : Fin (m + 1) → Θ)
    (ϕ : E → ℝ) (ℓ : ℕ → E → U → ℝ) (x_init : E) (t N : ℕ)
    (u₁ u₂ : ℕ → U) (x_part₁ x_part₂ : Fin (m + 1) → ℕ → E)
    (h₁_nn : ∀ j, 0 ≤ f_pred x_init u₁ t (θ_hat j) (saaMeanState x_part₁ (t + 1)))
    (h₁_pos : ∃ j, 0 < f_pred x_init u₁ t (θ_hat j) (saaMeanState x_part₁ (t + 1)))
    (h₁_const : ∀ i j : Fin (m + 1),
      f_pred x_init u₁ t (θ_hat i) (saaMeanState x_part₁ (t + 1)) =
        f_pred x_init u₁ t (θ_hat j) (saaMeanState x_part₁ (t + 1)))
    (h₂_nn : ∀ j, 0 ≤ f_pred x_init u₂ t (θ_hat j) (saaMeanState x_part₂ (t + 1)))
    (h₂_pos : ∃ j, 0 < f_pred x_init u₂ t (θ_hat j) (saaMeanState x_part₂ (t + 1)))
    (h₂_diff : ∃ i j : Fin (m + 1),
      f_pred x_init u₂ t (θ_hat i) (saaMeanState x_part₂ (t + 1)) ≠
        f_pred x_init u₂ t (θ_hat j) (saaMeanState x_part₂ (t + 1)))
    (hw₁_nn : ∀ j, 0 ≤ saaPredictedWeights f_pred θ_hat x_init u₁ x_part₁ t 1 j)
    (hw₁_sum : ∑ j, saaPredictedWeights f_pred θ_hat x_init u₁ x_part₁ t 1 j = 1)
    (hw₂_nn : ∀ j, 0 ≤ saaPredictedWeights f_pred θ_hat x_init u₂ x_part₂ t 1 j)
    (hw₂_sum : ∑ j, saaPredictedWeights f_pred θ_hat x_init u₂ x_part₂ t 1 j = 1) :
    saaProblemCost f_pred θ_hat ϕ ℓ x_init t N x_part₁ u₁ =
      saaCost ϕ ℓ t N x_part₁
        (fun k => saaPredictedWeights f_pred θ_hat x_init u₁ x_part₁ t (k - t)) u₁ ∧
    pmfShannonEntropyReal
        (saaBeliefPMF (saaPredictedWeights f_pred θ_hat x_init u₁ x_part₁ t 1)
          hw₁_nn hw₁_sum) = Real.log (m + 1) ∧
    pmfShannonEntropyReal
        (saaBeliefPMF (saaPredictedWeights f_pred θ_hat x_init u₂ x_part₂ t 1)
          hw₂_nn hw₂_sum) < Real.log (m + 1) := by
  refine ⟨rfl, ?_, ?_⟩
  · exact (saaPredictedStep_entropy_eq_log_iff (f_pred x_init u₁ t) θ_hat
      (saaMeanState x_part₁ (t + 1)) h₁_nn h₁_pos hw₁_nn hw₁_sum).mpr h₁_const
  · exact (saaPredictedStep_entropy_lt_log_iff (f_pred x_init u₂ t) θ_hat
      (saaMeanState x_part₂ (t + 1)) h₂_nn h₂_pos hw₂_nn hw₂_sum).mpr h₂_diff

/-- Non-vacuity separation witness for the SAA surrogate dual-control entropy theorem
(`main.tex:854-859`): on three particles `θ̂ = ![0, 1, 3]` with bilinear Gaussian transition
`N(u · θ, 1)` and particle trajectories `x_part u j k = u * θ̂ j`, computing the ensemble mean
`saaMeanState (x_part u) 1 = (1/3) ∑ j, u * θ̂ j` directly yields maximal Shannon entropy `log 3`
for `u = 0` and strictly smaller entropy `< log 3` for probing `u = 1` via
`saaProblem_dual_control_effect`. -/
theorem saa_surrogate_dual_control_effect :
    let θ_hat : Fin 3 → ℝ := ![0, 1, 3]
    let f_pred : ℝ → (ℕ → ℝ) → ℕ → ℝ → ℝ → ℝ :=
      fun _ u_plan k θ x' => gaussianPDFReal (u_plan k * θ) 1 x'
    let x_part : (ℕ → ℝ) → Fin 3 → ℕ → ℝ := fun u_plan j k => u_plan k * θ_hat j
    let w_zero := saaPredictedWeights f_pred θ_hat 0 (fun _ => 0) (x_part (fun _ => 0)) 0 1
    let w_probe := saaPredictedWeights f_pred θ_hat 0 (fun _ => 1) (x_part (fun _ => 1)) 0 1
    (∀ j, 0 ≤ w_zero j) ∧ (∑ j, w_zero j = 1) ∧
    (∀ j, 0 ≤ w_probe j) ∧ (∑ j, w_probe j = 1) ∧
    (∀ hwz_nn hwz_sum hwp_nn hwp_sum,
      pmfShannonEntropyReal (saaBeliefPMF w_zero hwz_nn hwz_sum) = Real.log 3 ∧
      pmfShannonEntropyReal (saaBeliefPMF w_probe hwp_nn hwp_sum) < Real.log 3) := by
  let θ_hat : Fin 3 → ℝ := ![0, 1, 3]
  let f_pred : ℝ → (ℕ → ℝ) → ℕ → ℝ → ℝ → ℝ :=
    fun _ u_plan k θ x' => gaussianPDFReal (u_plan k * θ) 1 x'
  let x_part : (ℕ → ℝ) → Fin 3 → ℕ → ℝ := fun u_plan j k => u_plan k * θ_hat j
  let u₀ : ℕ → ℝ := fun _ => 0
  let u₁ : ℕ → ℝ := fun _ => 1
  let w_zero := saaPredictedWeights f_pred θ_hat 0 u₀ (x_part u₀) 0 1
  let w_probe := saaPredictedWeights f_pred θ_hat 0 u₁ (x_part u₁) 0 1
  have hwz_nn : ∀ j, 0 ≤ w_zero j := by
    intro j
    dsimp only [w_zero]
    rw [saaPredictedWeights_succ, saaPredictedWeights_zero]
    exact saaPredictedStep_nonneg _ θ_hat _ (fun _ => by positivity)
      (fun i => gaussianPDFReal_nonneg _ 1 _) j
  have hden_z_pos :
      0 < ∑ i : Fin 3, ((3 : ℕ) : ℝ)⁻¹ *
        f_pred 0 u₀ 0 (θ_hat i) (saaMeanState (x_part u₀) 1) :=
    saaPredictedStep_unif_den_pos (f_pred 0 u₀ 0) θ_hat (saaMeanState (x_part u₀) 1)
      (fun i => gaussianPDFReal_nonneg _ 1 _)
      ⟨0, gaussianPDFReal_pos _ 1 _ one_ne_zero⟩
  have hwz_sum : ∑ j, w_zero j = 1 := by
    dsimp only [w_zero]
    rw [saaPredictedWeights_succ, saaPredictedWeights_zero]
    exact saaPredictedStep_sum_eq_one _ θ_hat _ hden_z_pos.ne'
  have hwp_nn : ∀ j, 0 ≤ w_probe j := by
    intro j
    dsimp only [w_probe]
    rw [saaPredictedWeights_succ, saaPredictedWeights_zero]
    exact saaPredictedStep_nonneg _ θ_hat _ (fun _ => by positivity)
      (fun i => gaussianPDFReal_nonneg _ 1 _) j
  have hden_p_pos :
      0 < ∑ i : Fin 3, ((3 : ℕ) : ℝ)⁻¹ *
        f_pred 0 u₁ 0 (θ_hat i) (saaMeanState (x_part u₁) 1) :=
    saaPredictedStep_unif_den_pos (f_pred 0 u₁ 0) θ_hat (saaMeanState (x_part u₁) 1)
      (fun i => gaussianPDFReal_nonneg _ 1 _)
      ⟨0, gaussianPDFReal_pos _ 1 _ one_ne_zero⟩
  have hwp_sum : ∑ j, w_probe j = 1 := by
    dsimp only [w_probe]
    rw [saaPredictedWeights_succ, saaPredictedWeights_zero]
    exact saaPredictedStep_sum_eq_one _ θ_hat _ hden_p_pos.ne'
  refine ⟨hwz_nn, hwz_sum, hwp_nn, hwp_sum, fun hwz_nn' hwz_sum' hwp_nn' hwp_sum' => ?_⟩
  have h₁_const : ∀ i j : Fin 3,
      f_pred 0 u₀ 0 (θ_hat i) (saaMeanState (x_part u₀) 1) =
        f_pred 0 u₀ 0 (θ_hat j) (saaMeanState (x_part u₀) 1) := by
    intro i j
    simp [f_pred, u₀]
  have h₂_diff : ∃ i j : Fin 3,
      f_pred 0 u₁ 0 (θ_hat i) (saaMeanState (x_part u₁) 1) ≠
        f_pred 0 u₁ 0 (θ_hat j) (saaMeanState (x_part u₁) 1) := by
    refine ⟨0, 1, fun heq => ?_⟩
    have hmean : saaMeanState (x_part u₁) 1 = (4 / 3 : ℝ) := by
      simp only [saaMeanState, x_part, u₁, θ_hat, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
      norm_num
    simp only [f_pred, u₁, θ_hat, Matrix.cons_val_zero, Matrix.cons_val_one, hmean,
      gaussianPDFReal_def] at heq
    have hpre : (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ ≠ 0 := by positivity
    have hexp := mul_left_cancel₀ hpre heq
    rw [Real.exp_eq_exp] at hexp
    norm_num at hexp
  have hwz_nn0 : ∀ j, 0 ≤ saaPredictedWeights f_pred θ_hat 0 u₀ (x_part u₀) 0 1 j := hwz_nn
  have hwz_sum0 : ∑ j, saaPredictedWeights f_pred θ_hat 0 u₀ (x_part u₀) 0 1 j = 1 := hwz_sum
  have hwp_nn0 : ∀ j, 0 ≤ saaPredictedWeights f_pred θ_hat 0 u₁ (x_part u₁) 0 1 j := hwp_nn
  have hwp_sum0 : ∑ j, saaPredictedWeights f_pred θ_hat 0 u₁ (x_part u₁) 0 1 j = 1 := hwp_sum
  have heff := (saaProblem_dual_control_effect f_pred θ_hat (fun _ => 0) (fun _ _ _ => 0) 0 0 1
    u₀ u₁ (x_part u₀) (x_part u₁)
    (fun i => gaussianPDFReal_nonneg _ 1 _) ⟨0, gaussianPDFReal_pos _ 1 _ one_ne_zero⟩ h₁_const
    (fun i => gaussianPDFReal_nonneg _ 1 _) ⟨0, gaussianPDFReal_pos _ 1 _ one_ne_zero⟩ h₂_diff
    hwz_nn0 hwz_sum0 hwp_nn0 hwp_sum0).2
  have hlog3 : Real.log (((2 : ℕ) : ℝ) + 1) = Real.log 3 := by norm_num
  rw [hlog3] at heff
  exact heff

end ParticleFilteringAndSAA

section InteractiveAutonomousDriving

/-- Stacked state vector for `1 + n_v` vehicles (`0` = ego in merge lane, `1..n_v` = traffic in
main lane), each carrying `[v, Ψ, X, Y]ᵀ` (`main.tex:909-920`). -/
abbrev MergeState (n_v : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (n_v + 1) × Fin 4)

/-- Ego and traffic control input bounds `a_min ≤ a ≤ a_max`, `δ_min ≤ δ ≤ δ_max`
(`main.tex:951`). -/
structure ControlBounds where
  /-- Minimum longitudinal acceleration `a_min`. -/
  accelMin : ℝ
  /-- Maximum longitudinal acceleration `a_max`. -/
  accelMax : ℝ
  /-- Minimum steering angle `δ_min`. -/
  steerMin : ℝ
  /-- Maximum steering angle `δ_max`. -/
  steerMax : ℝ
  accel_le : accelMin ≤ accelMax
  steer_le : steerMin ≤ steerMax

/-- Scalar interval clamping `clamp(lo, hi, x) = min hi (max lo x)`. -/
def clampReal (lo hi x : ℝ) : ℝ :=
  min hi (max lo x)

lemma clampReal_le_hi {lo hi x : ℝ} : clampReal lo hi x ≤ hi :=
  min_le_left hi (max lo x)

lemma lo_le_clampReal {lo hi x : ℝ} (h : lo ≤ hi) : lo ≤ clampReal lo hi x :=
  le_min h (le_max_left lo x)

/-- Clamping function `σ(u)` enforcing acceleration and steering bounds (`main.tex:951`). -/
noncomputable def clampControl (b : ControlBounds) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![clampReal b.accelMin b.accelMax (u 0), clampReal b.steerMin b.steerMax (u 1)]

lemma clampControl_in_bounds (b : ControlBounds) (u : EuclideanSpace ℝ (Fin 2)) :
    b.accelMin ≤ clampControl b u 0 ∧ clampControl b u 0 ≤ b.accelMax ∧
    b.steerMin ≤ clampControl b u 1 ∧ clampControl b u 1 ≤ b.steerMax := by
  refine ⟨lo_le_clampReal b.accel_le, clampReal_le_hi,
    lo_le_clampReal b.steer_le, clampReal_le_hi⟩

/-- Kinematic bicycle sideslip angle `β(δ) = arctan((L_r / (L_f + L_r)) tan δ)`
(`main.tex:941`). -/
noncomputable def slipAngle (L_f L_r δ : ℝ) : ℝ :=
  Real.arctan ((L_r / (L_f + L_r)) * Real.tan δ)

/-- Continuous-time single-vehicle kinematic bicycle ODE `[v̇, Ψ̇, Ẋ, Ẏ]` (`main.tex:934-941`)
from vehicle state `(v, Ψ, X, Y)` and `(a, δ)` input. -/
noncomputable def bicycleDeriv (L_f L_r : ℝ) (x_i : Fin 4 → ℝ) (a δ : ℝ) : Fin 4 → ℝ :=
  let v := x_i 0
  let psi := x_i 1
  let beta := slipAngle L_f L_r δ
  ![a, Real.sin beta * v / L_r, v * Real.cos (psi + beta), v * Real.sin (psi + beta)]

/-- Deterministic Euler-discretized multi-vehicle merge dynamics mean
`x + Δt · ẋ(x, u, θ)` (`main.tex:947-949`): ego vehicle (`i = 0`) uses clamped control `σ(u)` and
traffic vehicle `i ≠ 0` uses MR-IDM acceleration `ρ(x, θ^i)` with zero steering. -/
noncomputable def mergeDriftEuler {n_v : ℕ} {Θ_veh : Type*}
    (Δt : ℝ) (L_f L_r : Fin (n_v + 1) → ℝ)
    (ρ : MergeState n_v → Θ_veh → ℝ) (b : ControlBounds)
    (x : MergeState n_v) (u : EuclideanSpace ℝ (Fin 2)) (θ : Fin n_v → Θ_veh) :
    MergeState n_v :=
  let u_clamped := clampControl b u
  x + Δt • WithLp.toLp 2 (fun p : Fin (n_v + 1) × Fin 4 =>
    let x_i : Fin 4 → ℝ := fun c => x (p.1, c)
    if h0 : p.1 = 0 then
      bicycleDeriv (L_f 0) (L_r 0) x_i (u_clamped 0) (u_clamped 1) p.2
    else
      let idx : Fin n_v := ⟨p.1.1 - 1, by omega⟩
      bicycleDeriv (L_f p.1) (L_r p.1) x_i (ρ x (θ idx)) 0 p.2)

/-- Gaussian Euler Markov transition density `f(x' | x, u, θ) = N(mergeDriftEuler x u θ, Σ_w)(x')`
for the autonomous merging dynamics (`main.tex:946-955`). -/
noncomputable def mergingTransitionDensity {n_v : ℕ} {Θ_veh : Type*}
    (Δt : ℝ) (L_f L_r : Fin (n_v + 1) → ℝ)
    (ρ : MergeState n_v → Θ_veh → ℝ) (b : ControlBounds)
    (SigmaW : Matrix (Fin (n_v + 1) × Fin 4) (Fin (n_v + 1) × Fin 4) ℝ)
    (x : MergeState n_v) (u : EuclideanSpace ℝ (Fin 2)) (θ : Fin n_v → Θ_veh)
    (x' : MergeState n_v) : ℝ :=
  multivariateGaussianPDFReal (mergeDriftEuler Δt L_f L_r ρ b x u θ) SigmaW x'

/-- Whenever the process noise covariance `Σ_w` is positive definite, `mergingTransitionDensity` is
a valid controlled Markov transition density wrt `volume` (`IsControlledMarkovDensity`). -/
theorem mergingTransition_isMarkov {n_v : ℕ} {Θ_veh : Type*}
    (Δt : ℝ) (L_f L_r : Fin (n_v + 1) → ℝ)
    (ρ : MergeState n_v → Θ_veh → ℝ) (b : ControlBounds)
    {SigmaW : Matrix (Fin (n_v + 1) × Fin 4) (Fin (n_v + 1) × Fin 4) ℝ}
    (hSigma : SigmaW.PosDef) :
    IsControlledMarkovDensity volume (mergingTransitionDensity Δt L_f L_r ρ b SigmaW) := by
  rw [isControlledMarkovDensity_iff]
  refine ⟨fun x u θ => (InformationTheory.isProbDensity_iff).mpr ?_,
    fun x u θ x' => multivariateGaussianPDFReal_nonneg _ _ x'⟩
  have h_meas :=
    TauCeti.Probability.integrable_of_eq_withDensity
      (ν := multivariateGaussian (mergeDriftEuler Δt L_f L_r ρ b x u θ) SigmaW)
      (μ := volume) (ρ := mergingTransitionDensity Δt L_f L_r ρ b SigmaW x u θ)
      (by
        rw [multivariateGaussian_eq_withDensity hSigma _]
        congr 1
        ext x'
        rw [multivariateGaussianPDF_def, mergingTransitionDensity])
      (measurable_multivariateGaussianPDFReal _ _).aemeasurable
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg _ _))
  have h_eq : (∫ x', mergingTransitionDensity Δt L_f L_r ρ b SigmaW x u θ x') =
      ∫ _x' : MergeState n_v, (1 : ℝ)
        ∂(multivariateGaussian (mergeDriftEuler Δt L_f L_r ρ b x u θ) SigmaW) := by
    rw [multivariateGaussian_eq_withDensity hSigma _]
    have hpdf : multivariateGaussianPDF (mergeDriftEuler Δt L_f L_r ρ b x u θ) SigmaW =
        fun x' =>
          ENNReal.ofReal (multivariateGaussianPDFReal (mergeDriftEuler Δt L_f L_r ρ b x u θ)
            SigmaW x') := by
      ext x'
      rw [multivariateGaussianPDF_def]
    rw [hpdf, integral_withDensity_ofReal
      (measurable_multivariateGaussianPDFReal _ _).aemeasurable
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg _ _))]
    refine integral_congr_ae (ae_of_all _ fun x' => ?_)
    simp [mergingTransitionDensity]
  refine ⟨(measurable_multivariateGaussianPDFReal _ _).aemeasurable,
    ae_of_all _ (multivariateGaussianPDFReal_nonneg _ _), h_meas, ?_⟩
  rw [h_eq, integral_const, smul_eq_mul, mul_one]
  simp [Measure.real, measure_univ]

/-- Boolean violation indicators `(collision, road-boundary, improper-merge)` (`main.tex:964,
969`). -/
structure MergePenalties (n_v : ℕ) where
  /-- Collision predicate on joint multi-vehicle state (`main.tex:969`). -/
  collision : MergeState n_v → Prop
  /-- Road-boundary violation predicate on joint state (`main.tex:969`). -/
  roadViolation : MergeState n_v → Prop
  /-- Improper-merge violation predicate on joint state (`main.tex:969`). -/
  invalidMerge : MergeState n_v → Prop

/-- Weighted indicator constraint penalty `ℓ^pen(x)` (`main.tex:964`). -/
noncomputable def mergingPenaltyCost {n_v : ℕ} (pen : MergePenalties n_v) (Q_pen : ℝ)
    (x : MergeState n_v) : ℝ := by
  classical
  exact ((if pen.collision x then (1 : ℝ) else 0) +
    (if pen.roadViolation x then 1 else 0) +
    (if pen.invalidMerge x then 1 else 0)) * Q_pen

/-- Ego quadratic + penalty stage cost `ℓ_k(x, u)` (`main.tex:962`). -/
noncomputable def mergingStageCost {n_v : ℕ}
    (Q : Matrix (Fin 4) (Fin 4) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (pen : MergePenalties n_v) (Q_pen : ℝ) (x_g : EuclideanSpace ℝ (Fin 4))
    (x : MergeState n_v) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let x_ego : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun c => x (0, c)
  ⟪x_ego - x_g, Q.toEuclideanLin (x_ego - x_g)⟫_ℝ +
    ⟪u, R.toEuclideanLin u⟫_ℝ +
    mergingPenaltyCost pen Q_pen x

/-- Ego quadratic + penalty terminal cost `φ(x)` (`main.tex:963`). -/
noncomputable def mergingTerminalCost {n_v : ℕ}
    (Q_f : Matrix (Fin 4) (Fin 4) ℝ)
    (pen : MergePenalties n_v) (Q_pen : ℝ) (x_g : EuclideanSpace ℝ (Fin 4))
    (x : MergeState n_v) : ℝ :=
  let x_ego : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun c => x (0, c)
  ⟪x_ego - x_g, Q_f.toEuclideanLin (x_ego - x_g)⟫_ℝ +
    mergingPenaltyCost pen Q_pen x

private lemma quadForm_nonneg_of_posSemidef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ κ) :
    0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  have hdot : ⟪v, M.toEuclideanLin v⟫_ℝ = dotProduct (star v.ofLp) (M.mulVec v.ofLp) := by
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, mul_comm]
  rw [hdot]
  exact hM.dotProduct_mulVec_nonneg v.ofLp

/-- Both `mergingStageCost` and `mergingTerminalCost` are nonnegative whenever `Q, Q_f, R` are
positive semidefinite and `0 ≤ Q_pen`. -/
theorem mergingCosts_nonneg {n_v : ℕ}
    {Q Q_f : Matrix (Fin 4) (Fin 4) ℝ} {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosSemidef) (hQf : Q_f.PosSemidef) (hR : R.PosSemidef)
    (pen : MergePenalties n_v) {Q_pen : ℝ} (hpen : 0 ≤ Q_pen)
    (x_g : EuclideanSpace ℝ (Fin 4)) (x : MergeState n_v) (u : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ mergingStageCost Q R pen Q_pen x_g x u ∧
      0 ≤ mergingTerminalCost Q_f pen Q_pen x_g x := by
  have hp : 0 ≤ mergingPenaltyCost pen Q_pen x := by
    classical
    unfold mergingPenaltyCost
    refine mul_nonneg ?_ hpen
    split_ifs <;> positivity
  refine ⟨add_nonneg (add_nonneg (quadForm_nonneg_of_posSemidef hQ _)
      (quadForm_nonneg_of_posSemidef hR _)) hp,
    add_nonneg (quadForm_nonneg_of_posSemidef hQf _) hp⟩

/-- Non-vacuity witness for the multi-vehicle merging model: on a 2-vehicle merge (`n_v = 1`, ego
+ 1 traffic car) with identity noise covariance `Σ_w = I`, `Q = Q_f = I`, `R = I`, `Q_pen = 100`,
all standing model assumptions (`Σ_w.PosDef`, `IsControlledMarkovDensity`, strict positivity of
transition density, control clamping bounds, and cost nonnegativity) hold jointly. -/
theorem nonvacuity_mergingModel :
    let b : ControlBounds := ⟨-3, 3, -1 / 2, 1 / 2, by norm_num, by norm_num⟩
    let L : Fin 2 → ℝ := fun _ => 1
    let ρ : MergeState 1 → ℝ → ℝ := fun _ θ => θ
    let SigmaW : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ := 1
    let pen : MergePenalties 1 :=
      ⟨fun x => ‖WithLp.toLp 2 (fun c => x (0, c) - x (1, c))‖ < 1,
       fun x => 4 < |x (0, 3)|,
       fun _ => False⟩
    let x₀ : MergeState 1 := WithLp.toLp 2 fun p => if p.2 = 0 then 10 else if p.1 = 1 then 5 else 0
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let θ₀ : Fin 1 → ℝ := fun _ => 0
    SigmaW.PosDef ∧
    IsControlledMarkovDensity volume (mergingTransitionDensity (1 / 10) L L ρ b SigmaW) ∧
    (∀ x', 0 < mergingTransitionDensity (1 / 10) L L ρ b SigmaW x₀ u₀ θ₀ x') ∧
    (0 ≤ mergingStageCost 1 1 pen 100 0 x₀ u₀ ∧
      0 ≤ mergingTerminalCost 1 pen 100 0 x₀) := by
  let b : ControlBounds := ⟨-3, 3, -1 / 2, 1 / 2, by norm_num, by norm_num⟩
  let L : Fin 2 → ℝ := fun _ => 1
  let ρ : MergeState 1 → ℝ → ℝ := fun _ θ => θ
  let SigmaW : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ := 1
  let pen : MergePenalties 1 :=
    ⟨fun x => ‖WithLp.toLp 2 (fun c => x (0, c) - x (1, c))‖ < 1,
     fun x => 4 < |x (0, 3)|,
     fun _ => False⟩
  let x₀ : MergeState 1 := WithLp.toLp 2 fun p => if p.2 = 0 then 10 else if p.1 = 1 then 5 else 0
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let θ₀ : Fin 1 → ℝ := fun _ => 0
  have hSigma : SigmaW.PosDef := Matrix.PosDef.one
  refine ⟨hSigma, mergingTransition_isMarkov (1 / 10) L L ρ b hSigma, fun x' => ?_, ?_⟩
  · exact multivariateGaussianPDFReal_pos hSigma.det_pos _ x'
  · exact mergingCosts_nonneg Matrix.PosSemidef.one Matrix.PosSemidef.one
      Matrix.PosSemidef.one pen (by norm_num) 0 x₀ u₀

end InteractiveAutonomousDriving

end Papers.arxiv_2502_09918
