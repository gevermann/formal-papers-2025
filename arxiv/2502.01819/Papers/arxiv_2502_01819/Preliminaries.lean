module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyang Zhao, Haoxian Chen, Ji Zhang, David
   D. Yao, Wenpin Tang, "Score as Action: Fine-Tuning Diffusion Generative Models by
   Continuous-time Reinforcement Learning", arXiv:2502.01819 (v1),
   https://arxiv.org/abs/2502.01819. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Preliminaries: Continuous-Time RL and Score-Based Diffusion Models

This module formalizes Section 2 (`Preliminaries`) and the core shared carrier definitions of
Sections 3 and 4 of *Score as Action: Fine-Tuning Diffusion Generative Models by Continuous-time
Reinforcement Learning* (`arXiv:2502.01819v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_01819.policyAvgDrift`: Policy-averaged drift coefficient
  $\tilde{b}(t, x, \pi) = \int_{\mathcal{A}} b(t, x, a)\,\pi(\mathrm{d}a)$.
* `Papers.arxiv_2502_01819.policyAvgReward`: Policy-averaged running reward
  $\tilde{r}(t, x, \pi) = \int_{\mathcal{A}} r(t, x, a)\,\pi(\mathrm{d}a)$.
* `Papers.arxiv_2502_01819.trajectoryReturn`, `Papers.arxiv_2502_01819.avgTrajectoryReturn`:
  Finite-horizon cumulative running plus terminal reward along state-action trajectories.
* `Papers.arxiv_2502_01819.policyPerformance`, `Papers.arxiv_2502_01819.optimalValue`:
  Initial-distribution performance metric $V^\pi = \int V(0, x; \pi)\,\rho(\mathrm{d}x)$ and its
  supremum $V^* = \sup_\pi V^\pi$.
* `Papers.arxiv_2502_01819.hamiltonFunction`, `Papers.arxiv_2502_01819.hessianMatrix`,
  `Papers.arxiv_2502_01819.qValue`: Generalized Hamilton function $\mathcal{H}$, spatial Hessian
  matrix $\nabla_x^2 V$, and continuous-time $q$-value function $q(t, x, a; \pi)$.
* `Papers.arxiv_2502_01819.SatisfiesPolicyEvaluationPDE`,
  `Papers.arxiv_2502_01819.qValue_eq_of_satisfiesPolicyEvaluationPDE`,
  `Papers.arxiv_2502_01819.integral_qValue_eq_zero_of_satisfiesPolicyEvaluationPDE`:
  Feynman-Kac policy evaluation PDE and the resulting centered representation and zero policy mean
  of the continuous-time $q$-value.
* `Papers.arxiv_2502_01819.steinScore`, `Papers.arxiv_2502_01819.timeReversedDrift`,
  `Papers.arxiv_2502_01819.dsmPointwiseLoss`, `Papers.arxiv_2502_01819.dsmObjective`,
  `Papers.arxiv_2502_01819.inferenceReverseDrift`: Stein score $\nabla_x \log p(x)$,
  time-reversed drift, denoising score matching (DSM) objective with Vincent's bias-variance
  decomposition, and pretrained inference reverse drift.
* `Papers.arxiv_2502_01819.ctrlDiffusion`, `Papers.arxiv_2502_01819.ctrlDrift`,
  `Papers.arxiv_2502_01819.exploratoryGaussianPolicy`,
  `Papers.arxiv_2502_01819.ctrlRunningReward`, `Papers.arxiv_2502_01819.terminalKLObjective`,
  `Papers.arxiv_2502_01819.actionAdvantageRate`: Score-as-action continuous-time RL carriers.

## Source correspondence

* Section 2.1 (`CRL4DM_arxiv.tex`, lines 220–297).
* Section 2.2 (`CRL4DM_arxiv.tex`, lines 298–369).
* Section 3 (`CRL4DM_arxiv.tex`, lines 380–496) and
  Section 4 (`CRL4DM_arxiv.tex`, line 604).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2502_01819

variable {d : ℕ} {A C : Type*}

/-! ### Section 2.1: Continuous-time Reinforcement Learning -/

/-- The policy-averaged drift coefficient
$\tilde{b}(t, x, \pi) = \int_{\mathcal{A}} b(t, x, a)\,\pi(\mathrm{d}a)$ of the equivalent
non-randomized state dynamics. -/
def policyAvgDrift [MeasurableSpace A]
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (π : Measure A) : EuclideanSpace ℝ (Fin d) :=
  ∫ a, b t x a ∂π

theorem policyAvgDrift_def [MeasurableSpace A]
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (π : Measure A) :
    policyAvgDrift b t x π = ∫ a, b t x a ∂π := by
  rfl

@[simp, grind =]
theorem policyAvgDrift_apply [MeasurableSpace A]
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (π : Measure A) :
    policyAvgDrift b t x π = ∫ a, b t x a ∂π := by
  rfl

/-- Under a Dirac policy concentrated at action `a₀`, the policy-averaged drift reduces to
`b t x a₀`. -/
theorem policyAvgDrift_dirac [MeasurableSpace A] [MeasurableSingletonClass A]
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a₀ : A) :
    policyAvgDrift b t x (Measure.dirac a₀) = b t x a₀ := by
  simp [policyAvgDrift]

/-- If the drift is independent of the action and `π` is a probability measure, the policy-averaged
drift equals the constant drift vector. -/
theorem policyAvgDrift_const [MeasurableSpace A]
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (π : Measure A) [IsProbabilityMeasure π] :
    policyAvgDrift (fun s y _ ↦ v s y) t x π = v t x := by
  simp [policyAvgDrift]

/-- The policy-averaged running reward
$\tilde{r}(t, x, \pi) = \int_{\mathcal{A}} r(t, x, a)\,\pi(\mathrm{d}a)$. -/
def policyAvgReward [MeasurableSpace A]
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (π : Measure A) : ℝ :=
  ∫ a, r t x a ∂π

theorem policyAvgReward_def [MeasurableSpace A]
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (π : Measure A) :
    policyAvgReward r t x π = ∫ a, r t x a ∂π := by
  rfl

@[simp, grind =]
theorem policyAvgReward_apply [MeasurableSpace A]
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (π : Measure A) :
    policyAvgReward r t x π = ∫ a, r t x a ∂π := by
  rfl

/-- Under a Dirac policy concentrated at action `a₀`, the policy-averaged running reward reduces to
`r t x a₀`. -/
theorem policyAvgReward_dirac [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a₀ : A) :
    policyAvgReward r t x (Measure.dirac a₀) = r t x a₀ := by
  simp [policyAvgReward]

/-- If the running reward is independent of the action and `π` is a probability measure, the
policy-averaged running reward equals the action-independent reward. -/
theorem policyAvgReward_const [MeasurableSpace A]
    (r₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (π : Measure A) [IsProbabilityMeasure π] :
    policyAvgReward (fun s y _ ↦ r₀ s y) t x π = r₀ t x := by
  simp [policyAvgReward]

/-- The cumulative return $\int_t^T r(s, X_s, a_s)\,\mathrm{d}s + h(X_T)$ along a state trajectory
`X` and action trajectory `a` on $[t, T]$. -/
def trajectoryReturn
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (t T : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin d)) (a : ℝ → A) : ℝ :=
  (∫ s in Set.Icc t T, r s (X s) (a s)) + h (X T)

theorem trajectoryReturn_def
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (t T : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin d)) (a : ℝ → A) :
    trajectoryReturn r h t T X a = (∫ s in Set.Icc t T, r s (X s) (a s)) + h (X T) := by
  rfl

@[simp, grind =]
theorem trajectoryReturn_apply
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (t T : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin d)) (a : ℝ → A) :
    trajectoryReturn r h t T X a = (∫ s in Set.Icc t T, r s (X s) (a s)) + h (X T) := by
  rfl

/-- At the terminal time `t = T`, the trajectory return equals the terminal reward `h (X T)`. -/
theorem trajectoryReturn_self
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin d)) (a : ℝ → A) :
    trajectoryReturn r h T T X a = h (X T) := by
  simp [trajectoryReturn, Measure.restrict_eq_zero.mpr (Real.volume_singleton (a := T))]

/-- The policy-averaged cumulative return
$\int_t^T \tilde{r}(s, \tilde{X}_s, \pi(\cdot \mid s, \tilde{X}_s))\,\mathrm{d}s + h(\tilde{X}_T)$
along a state trajectory `X` under feedback policy `π` on $[t, T]$. -/
def avgTrajectoryReturn [MeasurableSpace A]
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin d) → Measure A)
    (t T : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ s in Set.Icc t T, policyAvgReward r s (X s) (π s (X s))) + h (X T)

theorem avgTrajectoryReturn_def [MeasurableSpace A]
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin d) → Measure A)
    (t T : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin d)) :
    avgTrajectoryReturn r h π t T X =
      (∫ s in Set.Icc t T, policyAvgReward r s (X s) (π s (X s))) + h (X T) := by
  rfl

@[simp, grind =]
theorem avgTrajectoryReturn_apply [MeasurableSpace A]
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin d) → Measure A)
    (t T : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin d)) :
    avgTrajectoryReturn r h π t T X =
      (∫ s in Set.Icc t T, policyAvgReward r s (X s) (π s (X s))) + h (X T) := by
  rfl

/-- At the terminal time `t = T`, the policy-averaged trajectory return equals the terminal reward
`h (X T)`. -/
theorem avgTrajectoryReturn_self [MeasurableSpace A]
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin d) → Measure A)
    (T : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin d)) :
    avgTrajectoryReturn r h π T T X = h (X T) := by
  simp [avgTrajectoryReturn, Measure.restrict_eq_zero.mpr (Real.volume_singleton (a := T))]

/-- For a deterministic Dirac feedback policy concentrated along `a s`, the policy-averaged
trajectory return coincides with `trajectoryReturn`. -/
theorem avgTrajectoryReturn_dirac [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (t T : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin d)) (a : ℝ → A) :
    avgTrajectoryReturn r h (fun s _ ↦ Measure.dirac (a s)) t T X =
      trajectoryReturn r h t T X a := by
  simp [avgTrajectoryReturn, trajectoryReturn]

/-- The overall performance metric $V^\pi = \int_{\mathbb{R}^d} V(0, x; \pi)\,\rho(\mathrm{d}x)$
of a policy with initial-time value function `V₀` under initial state distribution `ρ`. -/
def policyPerformance
    (V₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ x, V₀ x ∂ρ

theorem policyPerformance_def
    (V₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : Measure (EuclideanSpace ℝ (Fin d))) :
    policyPerformance V₀ ρ = ∫ x, V₀ x ∂ρ := by
  rfl

@[simp, grind =]
theorem policyPerformance_apply
    (V₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : Measure (EuclideanSpace ℝ (Fin d))) :
    policyPerformance V₀ ρ = ∫ x, V₀ x ∂ρ := by
  rfl

/-- Monotonicity of `policyPerformance` with respect to pointwise comparison of initial-time value
functions. -/
theorem policyPerformance_mono
    {V₁ V₂ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    (h₁ : Integrable V₁ ρ) (h₂ : Integrable V₂ ρ) (hle : ∀ x, V₁ x ≤ V₂ x) :
    policyPerformance V₁ ρ ≤ policyPerformance V₂ ρ :=
  integral_mono h₁ h₂ hle

/-- The optimal value $V^* = \sup_{\pi \in \Pi} V^\pi$ over a family `P` of initial-time value
functions under initial state distribution `ρ`. -/
def optimalValue
    (P : Set (EuclideanSpace ℝ (Fin d) → ℝ)) (ρ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup ((policyPerformance · ρ) '' P)

theorem optimalValue_def
    (P : Set (EuclideanSpace ℝ (Fin d) → ℝ)) (ρ : Measure (EuclideanSpace ℝ (Fin d))) :
    optimalValue P ρ = sSup ((policyPerformance · ρ) '' P) := by
  rfl

@[simp, grind =]
theorem optimalValue_apply
    (P : Set (EuclideanSpace ℝ (Fin d) → ℝ)) (ρ : Measure (EuclideanSpace ℝ (Fin d))) :
    optimalValue P ρ = sSup ((policyPerformance · ρ) '' P) := by
  rfl

/-- Every admissible policy value function in a bounded-above family `P` has performance at most
`optimalValue P ρ`. -/
theorem le_optimalValue_of_mem
    {P : Set (EuclideanSpace ℝ (Fin d) → ℝ)} {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hV₀ : V₀ ∈ P)
    (hBdd : BddAbove ((policyPerformance · ρ) '' P)) :
    policyPerformance V₀ ρ ≤ optimalValue P ρ :=
  le_csSup hBdd (Set.mem_image_of_mem _ hV₀)

/-- The generalized Hamilton function
$\mathcal{H}(t, x, a, y, H) = \langle b(t, x, a), y\rangle + \frac{1}{2}\sigma(t)^2 \sum_i H_{ii}
+ r(t, x, a)$ in continuous-time stochastic control. -/
def hamiltonFunction
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → ℝ) (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A)
    (y : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ⟪b t x a, y⟫ + (2 : ℝ)⁻¹ * (σ t) ^ 2 * (∑ i : Fin d, H i i) + r t x a

theorem hamiltonFunction_def
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → ℝ) (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A)
    (y : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ) :
    hamiltonFunction b σ r t x a y H =
      ⟪b t x a, y⟫ + (2 : ℝ)⁻¹ * (σ t) ^ 2 * (∑ i : Fin d, H i i) + r t x a := by
  rfl

@[simp, grind =]
theorem hamiltonFunction_apply
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → ℝ) (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A)
    (y : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ) :
    hamiltonFunction b σ r t x a y H =
      ⟪b t x a, y⟫ + (2 : ℝ)⁻¹ * (σ t) ^ 2 * (∑ i : Fin d, H i i) + r t x a := by
  rfl

/-- Integrating the generalized Hamilton function over a probability policy `π` replaces the drift
and reward by their policy averages `policyAvgDrift` and `policyAvgReward`. -/
theorem integral_hamiltonFunction_eq [MeasurableSpace A]
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → ℝ) (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (π : Measure A) [IsProbabilityMeasure π]
    (y : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ)
    (hb : Integrable (fun a ↦ b t x a) π) (hr : Integrable (fun a ↦ r t x a) π) :
    ∫ a, hamiltonFunction b σ r t x a y H ∂π =
      ⟪policyAvgDrift b t x π, y⟫ +
        (2 : ℝ)⁻¹ * (σ t) ^ 2 * (∑ i : Fin d, H i i) +
        policyAvgReward r t x π := by
  have h_inner_int : Integrable (fun a ↦ ⟪b t x a, y⟫) π := by
    simpa [real_inner_comm] using (innerSL ℝ y).integrable_comp hb
  have h_inner : (∫ a, ⟪b t x a, y⟫ ∂π) = ⟪policyAvgDrift b t x π, y⟫ := by
    simpa [real_inner_comm] using (innerSL ℝ y).integral_comp_comm hb
  have h_const : Integrable (fun _ : A ↦ (2 : ℝ)⁻¹ * (σ t) ^ 2 * (∑ i : Fin d, H i i)) π :=
    integrable_const _
  simp only [hamiltonFunction_apply]
  rw [integral_add, integral_add, h_inner, integral_const]
  · simp [policyAvgReward]
  · exact h_inner_int
  · exact h_const
  · exact h_inner_int.add h_const
  · exact hr

/-- The spatial Hessian matrix $(\nabla_x^2 u(x))_{ij}$ of a scalar function
$u : \mathbb{R}^d \to \mathbb{R}$ evaluated in the standard orthonormal basis of
`EuclideanSpace ℝ (Fin d)`. -/
def hessianMatrix
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦
    fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1)

theorem hessianMatrix_def
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix u x =
      fun i j ↦
        fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1) := by
  rfl

@[simp, grind =]
theorem hessianMatrix_apply
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    hessianMatrix u x i j =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) := by
  rfl

/-- The continuous-time $q$-value function
$q(t, x, a; \pi) = \partial_t V(t, x; \pi) + \mathcal{H}(t, x, a, \nabla_x V(t, x; \pi),
\nabla_x^2 V(t, x; \pi))$. -/
def qValue
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → ℝ) (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) : ℝ :=
  deriv (fun s ↦ V s x) t +
    hamiltonFunction b σ r t x a (gradient (V t) x) (hessianMatrix (V t) x)

theorem qValue_def
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → ℝ) (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) :
    qValue b σ r V t x a =
      deriv (fun s ↦ V s x) t +
        hamiltonFunction b σ r t x a (gradient (V t) x) (hessianMatrix (V t) x) := by
  rfl

@[simp, grind =]
theorem qValue_apply
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → ℝ) (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) :
    qValue b σ r V t x a =
      deriv (fun s ↦ V s x) t +
        hamiltonFunction b σ r t x a (gradient (V t) x) (hessianMatrix (V t) x) := by
  rfl

/-- The Feynman-Kac policy evaluation partial differential equation
$\partial_t V(t, x) + \langle \tilde{b}(t, x, \pi(t, x)), \nabla_x V(t, x)\rangle
+ \frac{1}{2}\sigma(t)^2 \sum_i (\nabla_x^2 V(t, x))_{ii} + \tilde{r}(t, x, \pi(t, x)) = 0$
at $(t, x)$. -/
def SatisfiesPolicyEvaluationPDE [MeasurableSpace A]
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → ℝ) (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin d) → Measure A)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  deriv (fun s ↦ V s x) t +
    ⟪policyAvgDrift b t x (π t x), gradient (V t) x⟫ +
    (2 : ℝ)⁻¹ * (σ t) ^ 2 * (∑ i : Fin d, hessianMatrix (V t) x i i) +
    policyAvgReward r t x (π t x) = 0

theorem satisfiesPolicyEvaluationPDE_def [MeasurableSpace A]
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → ℝ) (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin d) → Measure A)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesPolicyEvaluationPDE b σ r π V t x ↔
      deriv (fun s ↦ V s x) t +
        ⟪policyAvgDrift b t x (π t x), gradient (V t) x⟫ +
        (2 : ℝ)⁻¹ * (σ t) ^ 2 * (∑ i : Fin d, hessianMatrix (V t) x i i) +
        policyAvgReward r t x (π t x) = 0 := by
  rfl

@[simp, grind =]
theorem satisfiesPolicyEvaluationPDE_iff [MeasurableSpace A]
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → ℝ) (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin d) → Measure A)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesPolicyEvaluationPDE b σ r π V t x ↔
      deriv (fun s ↦ V s x) t +
        ⟪policyAvgDrift b t x (π t x), gradient (V t) x⟫ +
        (2 : ℝ)⁻¹ * (σ t) ^ 2 * (∑ i : Fin d, hessianMatrix (V t) x i i) +
        policyAvgReward r t x (π t x) = 0 := by
  rfl

/-- When the value function `V` satisfies the policy evaluation PDE at `(t, x)`, the second-order
diffusion trace cancels from the $q$-value, leaving the centered drift-gradient inner product plus
centered running reward. -/
theorem qValue_eq_of_satisfiesPolicyEvaluationPDE [MeasurableSpace A]
    {b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → ℝ} {r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin d) → Measure A}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (a : A)
    (hPDE : SatisfiesPolicyEvaluationPDE b σ r π V t x) :
    qValue b σ r V t x a =
      ⟪b t x a - policyAvgDrift b t x (π t x), gradient (V t) x⟫ +
        r t x a - policyAvgReward r t x (π t x) := by
  rw [satisfiesPolicyEvaluationPDE_iff] at hPDE
  rw [qValue_apply, hamiltonFunction_apply, inner_sub_left]
  linarith

/-- When `V` satisfies the policy evaluation PDE at `(t, x)` under a probability policy `π t x`,
the expectation of `qValue b σ r V t x a` under `a ∼ π t x` vanishes. -/
theorem integral_qValue_eq_zero_of_satisfiesPolicyEvaluationPDE [MeasurableSpace A]
    {b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → ℝ} {r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin d) → Measure A}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    [IsProbabilityMeasure (π t x)]
    (hPDE : SatisfiesPolicyEvaluationPDE b σ r π V t x)
    (hb : Integrable (fun a ↦ b t x a) (π t x))
    (hr : Integrable (fun a ↦ r t x a) (π t x)) :
    ∫ a, qValue b σ r V t x a ∂(π t x) = 0 := by
  have hH : Integrable
      (fun a ↦ hamiltonFunction b σ r t x a (gradient (V t) x) (hessianMatrix (V t) x))
      (π t x) := by
    have h_inner : Integrable (fun a ↦ ⟪b t x a, gradient (V t) x⟫) (π t x) := by
      simpa [real_inner_comm] using (innerSL ℝ (gradient (V t) x)).integrable_comp hb
    exact (h_inner.add (integrable_const _)).add hr
  simp only [qValue_apply]
  rw [integral_add (integrable_const _) hH, integral_const,
    integral_hamiltonFunction_eq b σ r t x (π t x) (gradient (V t) x) (hessianMatrix (V t) x) hb hr]
  rw [satisfiesPolicyEvaluationPDE_iff] at hPDE
  simpa [add_assoc] using hPDE

/-- Rate of performance difference for the one-step action perturbation $\hat{\pi}$ taking action
`a` on $[t, t + \Delta t)$ and following $\pi$ thereafter: if the cumulative reward integral
`R_int Δt` has derivative `r t x a` at `Δt = 0` and the expected continuation value `E_V Δt` has
Itô generator derivative at `Δt = 0`, then the perturbed performance difference has derivative
`qValue b σ r V t x a` at `Δt = 0`. -/
theorem hasDerivAt_perturbedValue_eq_qValue
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → ℝ) (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A)
    {R_int E_V : ℝ → ℝ}
    (hR : HasDerivAt R_int (r t x a) 0)
    (hEV : HasDerivAt E_V
      (deriv (fun s ↦ V s x) t +
        ⟪b t x a, gradient (V t) x⟫ +
        (2 : ℝ)⁻¹ * (σ t) ^ 2 * (∑ i : Fin d, hessianMatrix (V t) x i i)) 0) :
    HasDerivAt (fun Δt ↦ E_V Δt + R_int Δt - V t x) (qValue b σ r V t x a) 0 := by
  have hsum := (hEV.add hR).sub_const (V t x)
  convert hsum using 1
  simp only [qValue_apply, hamiltonFunction_apply]
  ring

/-- The derivative at `Δt = 0` of the one-step action-perturbed value difference equals
`qValue b σ r V t x a`. -/
theorem deriv_perturbedValue_eq_qValue
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → ℝ) (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A)
    {R_int E_V : ℝ → ℝ}
    (hR : HasDerivAt R_int (r t x a) 0)
    (hEV : HasDerivAt E_V
      (deriv (fun s ↦ V s x) t +
        ⟪b t x a, gradient (V t) x⟫ +
        (2 : ℝ)⁻¹ * (σ t) ^ 2 * (∑ i : Fin d, hessianMatrix (V t) x i i)) 0) :
    deriv (fun Δt ↦ E_V Δt + R_int Δt - V t x) 0 = qValue b σ r V t x a :=
  (hasDerivAt_perturbedValue_eq_qValue b σ r V t x a hR hEV).deriv

/-! ### Section 2.2: Score-Based Diffusion Models -/

/-- Stein's score function $\nabla_x \log p(x)$ of a density $p : \mathbb{R}^d \to \mathbb{R}$. -/
def steinScore (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  gradient (fun y ↦ Real.log (p y)) x

theorem steinScore_def (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    steinScore p x = gradient (fun y ↦ Real.log (p y)) x := by
  rfl

@[simp, grind =]
theorem steinScore_apply (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    steinScore p x = gradient (fun y ↦ Real.log (p y)) x := by
  rfl

/-- Chain-rule formula for Stein's score function: wherever `p` is differentiable and nonzero,
$\nabla_x \log p(x) = p(x)^{-1} \nabla_x p(x)$. -/
theorem steinScore_eq_inv_smul_gradient
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : DifferentiableAt ℝ p x) (hx : p x ≠ 0) :
    steinScore p x = (p x)⁻¹ • gradient p x := by
  have hlog : HasFDerivAt (fun y ↦ Real.log (p y)) ((p x)⁻¹ • fderiv ℝ p x) x :=
    hp.hasFDerivAt.log hx
  rw [steinScore_apply, gradient, hlog.fderiv, map_smul, ← gradient]

/-- On an isotropic Gaussian density $\exp(-\|x - m\|^2 / (2\sigma^2))$ with $\sigma \neq 0$,
Stein's score function evaluates to $-\sigma^{-2} (x - m)$. -/
theorem steinScore_gaussianDensity
    (m : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    steinScore (fun y ↦ Real.exp (-‖y - m‖ ^ 2 / (2 * σ ^ 2))) x =
      -(σ ^ 2)⁻¹ • (x - m) := by
  have hlog_eq :
      (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.log (Real.exp (-‖y - m‖ ^ 2 / (2 * σ ^ 2)))) =
        fun y ↦ -(2 * σ ^ 2)⁻¹ * ‖y - m‖ ^ 2 := by
    ext y
    rw [Real.log_exp]
    ring
  have h_sub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - m)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).sub_const m
  have h_fderiv :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -(2 * σ ^ 2)⁻¹ * ‖y - m‖ ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (-(σ ^ 2)⁻¹ • (x - m))) x := by
    refine (h_sub.norm_sq.const_mul (-(2 * σ ^ 2)⁻¹)).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      inner_smul_left, RCLike.conj_to_real, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    field_simp [hσ]
  have h_grad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -(2 * σ ^ 2)⁻¹ * ‖y - m‖ ^ 2)
      (-(σ ^ 2)⁻¹ • (x - m)) x :=
    hasGradientAt_iff_hasFDerivAt.mpr h_fderiv
  rw [steinScore_apply, hlog_eq, h_grad.gradient]

/-- The drift coefficient $-f(T - t, x) + g(T - t)^2 \nabla_x \log p_{T - t}(x)$ of the exact
time-reversed backward SDE. -/
def timeReversedDrift
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ℝ) (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -f (T - t) x + (g (T - t)) ^ 2 • steinScore (p (T - t)) x

theorem timeReversedDrift_def
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ℝ) (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    timeReversedDrift f g p T t x =
      -f (T - t) x + (g (T - t)) ^ 2 • steinScore (p (T - t)) x := by
  rfl

@[simp, grind =]
theorem timeReversedDrift_apply
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ℝ) (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    timeReversedDrift f g p T t x =
      -f (T - t) x + (g (T - t)) ^ 2 • steinScore (p (T - t)) x := by
  rfl

/-- Pointwise denoising score matching (DSM) loss
$\lambda(t) \|s_\theta(t, x_t) - \nabla_{x_t} \log p_t(x_t \mid x_0)\|_2^2$. -/
def dsmPointwiseLoss
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (condScore :
      ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℝ → ℝ) (t : ℝ) (x₀ xₜ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam t * ‖s t xₜ - condScore t x₀ xₜ‖ ^ 2

theorem dsmPointwiseLoss_def
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (condScore :
      ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℝ → ℝ) (t : ℝ) (x₀ xₜ : EuclideanSpace ℝ (Fin d)) :
    dsmPointwiseLoss s condScore lam t x₀ xₜ = lam t * ‖s t xₜ - condScore t x₀ xₜ‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem dsmPointwiseLoss_apply
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (condScore :
      ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℝ → ℝ) (t : ℝ) (x₀ xₜ : EuclideanSpace ℝ (Fin d)) :
    dsmPointwiseLoss s condScore lam t x₀ xₜ = lam t * ‖s t xₜ - condScore t x₀ xₜ‖ ^ 2 := by
  rfl

/-- Pointwise Vincent decomposition relating the denoising score matching loss to the explicit
marginal score matching loss $\lambda(t)\|s_\theta(t, x_t) - \nabla \log p_t(x_t)\|^2$, a
parameter-independent conditional score variance term, and a cross inner-product term. -/
theorem dsmPointwiseLoss_sub_explicitScoreLoss_eq
    (s marginalScore : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (condScore :
      ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℝ → ℝ) (t : ℝ) (x₀ xₜ : EuclideanSpace ℝ (Fin d)) :
    dsmPointwiseLoss s condScore lam t x₀ xₜ -
        lam t * ‖s t xₜ - marginalScore t xₜ‖ ^ 2 =
      lam t * ‖marginalScore t xₜ - condScore t x₀ xₜ‖ ^ 2 +
        2 * lam t * ⟪s t xₜ - marginalScore t xₜ, marginalScore t xₜ - condScore t x₀ xₜ⟫ := by
  have hsplit : s t xₜ - condScore t x₀ xₜ =
      (s t xₜ - marginalScore t xₜ) + (marginalScore t xₜ - condScore t x₀ xₜ) := by
    abel
  simp only [dsmPointwiseLoss_apply]
  rw [hsplit, norm_add_sq_real]
  ring

/-- The denoising score matching (DSM) objective
$\mathcal{J}_{\mathrm{DSM}}(\theta) = \mathbb{E}[\lambda(t)\|s_\theta(t, x_t)
- \nabla \log p_t(x_t \mid x_0)\|_2^2]$ integrated with respect to a joint distribution `ν` over
$(t, x_0, x_t)$. -/
def dsmObjective
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (condScore :
      ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℝ → ℝ)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ z, dsmPointwiseLoss s condScore lam z.1 z.2.1 z.2.2 ∂ν

theorem dsmObjective_def
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (condScore :
      ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℝ → ℝ)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    dsmObjective s condScore lam ν =
      ∫ z, dsmPointwiseLoss s condScore lam z.1 z.2.1 z.2.2 ∂ν := by
  rfl

@[simp, grind =]
theorem dsmObjective_apply
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (condScore :
      ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℝ → ℝ)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    dsmObjective s condScore lam ν =
      ∫ z, dsmPointwiseLoss s condScore lam z.1 z.2.1 z.2.2 ∂ν := by
  rfl

/-- Vincent's denoising score matching equivalence: when the conditional score residual
$\nabla \log p_t(x_t) - \nabla \log p_t(x_t \mid x_0)$ is $L^2(\nu)$-orthogonal to the marginal
score error $s_\theta(t, x_t) - \nabla \log p_t(x_t)$ (as guaranteed by the tower property of
conditional expectation
$\mathbb{E}[\nabla \log p_t(x_t \mid x_0) \mid x_t] = \nabla \log p_t(x_t)$),
the DSM objective equals the explicit score matching objective plus a $\theta$-independent
constant. -/
theorem dsmObjective_eq_explicitScoreObjective_add_const
    (s marginalScore : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (condScore :
      ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℝ → ℝ)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (h_exp : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      lam z.1 * ‖s z.1 z.2.2 - marginalScore z.1 z.2.2‖ ^ 2) ν)
    (h_var : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      lam z.1 * ‖marginalScore z.1 z.2.2 - condScore z.1 z.2.1 z.2.2‖ ^ 2) ν)
    (h_cross_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * lam z.1 *
        ⟪s z.1 z.2.2 - marginalScore z.1 z.2.2,
          marginalScore z.1 z.2.2 - condScore z.1 z.2.1 z.2.2⟫) ν)
    (h_orth : (∫ z, 2 * lam z.1 *
        ⟪s z.1 z.2.2 - marginalScore z.1 z.2.2,
          marginalScore z.1 z.2.2 - condScore z.1 z.2.1 z.2.2⟫ ∂ν) = 0) :
    dsmObjective s condScore lam ν =
      (∫ z, lam z.1 * ‖s z.1 z.2.2 - marginalScore z.1 z.2.2‖ ^ 2 ∂ν) +
        (∫ z, lam z.1 * ‖marginalScore z.1 z.2.2 - condScore z.1 z.2.1 z.2.2‖ ^ 2 ∂ν) := by
  have hpoint :
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        dsmPointwiseLoss s condScore lam z.1 z.2.1 z.2.2) =
      fun z ↦
        (lam z.1 * ‖s z.1 z.2.2 - marginalScore z.1 z.2.2‖ ^ 2 +
          lam z.1 * ‖marginalScore z.1 z.2.2 - condScore z.1 z.2.1 z.2.2‖ ^ 2) +
        2 * lam z.1 *
          ⟪s z.1 z.2.2 - marginalScore z.1 z.2.2,
            marginalScore z.1 z.2.2 - condScore z.1 z.2.1 z.2.2⟫ := by
    ext z
    have h :=
      dsmPointwiseLoss_sub_explicitScoreLoss_eq s marginalScore condScore lam z.1 z.2.1 z.2.2
    linarith
  rw [dsmObjective_apply, hpoint, integral_add, integral_add, h_orth, add_zero]
  · exact h_exp
  · exact h_var
  · exact h_exp.add h_var
  · exact h_cross_int

/-- The drift coefficient $-f(T - t, x) + g(T - t)^2 s_{\theta_{\mathrm{pre}}}(T - t, x)$ of the
inference-time reverse SDE driven by a pretrained score network $s_{\theta_{\mathrm{pre}}}$. -/
def inferenceReverseDrift
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ℝ) (sPre : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -f (T - t) x + (g (T - t)) ^ 2 • sPre (T - t) x

theorem inferenceReverseDrift_def
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ℝ) (sPre : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    inferenceReverseDrift f g sPre T t x =
      -f (T - t) x + (g (T - t)) ^ 2 • sPre (T - t) x := by
  rfl

@[simp, grind =]
theorem inferenceReverseDrift_apply
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ℝ) (sPre : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    inferenceReverseDrift f g sPre T t x =
      -f (T - t) x + (g (T - t)) ^ 2 • sPre (T - t) x := by
  rfl

/-- When the pretrained score network matches Stein's score $\nabla \log p_{T-t}(x)$, the
inference reverse drift equals the exact time-reversed drift. -/
theorem inferenceReverseDrift_eq_timeReversedDrift
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ℝ) (sPre : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (h : sPre (T - t) x = steinScore (p (T - t)) x) :
    inferenceReverseDrift f g sPre T t x = timeReversedDrift f g p T t x := by
  simp [inferenceReverseDrift, timeReversedDrift, h]

/-! ### Section 3 & Section 4: Score-as-Action Continuous-Time RL Carriers -/

/-- The diffusion coefficient $\sigma(t) := g(T - t)$ of the continuous-time RL formulation of
backward diffusion sampling. -/
def ctrlDiffusion (g : ℝ → ℝ) (T t : ℝ) : ℝ :=
  g (T - t)

theorem ctrlDiffusion_def (g : ℝ → ℝ) (T t : ℝ) :
    ctrlDiffusion g T t = g (T - t) := by
  rfl

@[simp, grind =]
theorem ctrlDiffusion_apply (g : ℝ → ℝ) (T t : ℝ) :
    ctrlDiffusion g T t = g (T - t) := by
  rfl

/-- The drift coefficient $b(t, x, a) := -f(T - t, x) + g(T - t)^2 a$ of the continuous-time RL
formulation treating the score estimate as action $a \in \mathbb{R}^d$. -/
def ctrlDrift
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ℝ) (T t : ℝ) (x a : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -f (T - t) x + (g (T - t)) ^ 2 • a

theorem ctrlDrift_def
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ℝ) (T t : ℝ) (x a : EuclideanSpace ℝ (Fin d)) :
    ctrlDrift f g T t x a = -f (T - t) x + (g (T - t)) ^ 2 • a := by
  rfl

@[simp, grind =]
theorem ctrlDrift_apply
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ℝ) (T t : ℝ) (x a : EuclideanSpace ℝ (Fin d)) :
    ctrlDrift f g T t x a = -f (T - t) x + (g (T - t)) ^ 2 • a := by
  rfl

/-- Taking the pretrained score $a_t^{\theta_{\mathrm{pre}}} = s_{\theta_{\mathrm{pre}}}(T - t, x)$
as a deterministic feedback action in `ctrlDrift` recovers the inference reverse drift. -/
theorem ctrlDrift_pretrained_eq_inferenceReverseDrift
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ℝ) (sPre : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ctrlDrift f g T t x (sPre (T - t) x) = inferenceReverseDrift f g sPre T t x := by
  rfl

/-- The Gaussian exploratory policy
$\pi^\theta(\cdot \mid t, x, c) = \mathcal{N}(\mu^\theta(t, x, c), \Sigma_t)$ on the score action
space $\mathbb{R}^d$. -/
def exploratoryGaussianPolicy
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (S : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.multivariateGaussian (μ t x c) (S t)

theorem exploratoryGaussianPolicy_def
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (S : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    exploratoryGaussianPolicy μ S t x c =
      ProbabilityTheory.multivariateGaussian (μ t x c) (S t) := by
  rfl

@[simp, grind =]
theorem exploratoryGaussianPolicy_apply
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (S : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    exploratoryGaussianPolicy μ S t x c =
      ProbabilityTheory.multivariateGaussian (μ t x c) (S t) := by
  rfl

/-- The Gaussian exploratory policy $\pi^\theta(\cdot \mid t, x, c)$ is a probability measure on
$\mathbb{R}^d$. -/
scoped instance isProbabilityMeasure_exploratoryGaussianPolicy
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (S : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    IsProbabilityMeasure (exploratoryGaussianPolicy μ S t x c) := by
  unfold exploratoryGaussianPolicy
  infer_instance

/-- Averaging `ctrlDrift` over the Gaussian exploratory policy $\mathcal{N}(\mu^\theta(t, x, c),
\Sigma_t)$ yields the exploratory SDE drift $-f(T - t, x) + g(T - t)^2 \mu^\theta(t, x, c)$. -/
theorem policyAvgDrift_ctrlDrift_exploratoryGaussianPolicy
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ℝ)
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (S : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    policyAvgDrift (ctrlDrift f g T) t x (exploratoryGaussianPolicy μ S t x c) =
      -f (T - t) x + (g (T - t)) ^ 2 • μ t x c := by
  have hid : Integrable (fun a : EuclideanSpace ℝ (Fin d) ↦ a)
      (multivariateGaussian (μ t x c) (S t)) :=
    IsGaussian.integrable_id
  simp only [policyAvgDrift_apply, ctrlDrift_apply, exploratoryGaussianPolicy_apply]
  rw [integral_add, integral_const, integral_smul, integral_id_multivariateGaussian]
  · simp
  · exact integrable_const _
  · exact hid.smul ((g (T - t)) ^ 2)

/-- The KL-regularized continuous-time running reward
$r(t, x, a) = -\frac{\beta}{2} g(T - t)^2 \|\mu^\theta(t, x, c) - \mu^{\theta_{\mathrm{pre}}}(t, x,
c)\|^2$. -/
def ctrlRunningReward
    (β : ℝ) (g : ℝ → ℝ)
    (μ μPre : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) : ℝ :=
  -((β / 2) * (g (T - t)) ^ 2 * ‖μ t x c - μPre t x c‖ ^ 2)

theorem ctrlRunningReward_def
    (β : ℝ) (g : ℝ → ℝ)
    (μ μPre : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    ctrlRunningReward β g μ μPre T t x c =
      -((β / 2) * (g (T - t)) ^ 2 * ‖μ t x c - μPre t x c‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem ctrlRunningReward_apply
    (β : ℝ) (g : ℝ → ℝ)
    (μ μPre : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    ctrlRunningReward β g μ μPre T t x c =
      -((β / 2) * (g (T - t)) ^ 2 * ‖μ t x c - μPre t x c‖ ^ 2) := by
  rfl

/-- For nonnegative penalty coefficient $\beta \ge 0$, the KL-regularized running reward is
nonpositive. -/
theorem ctrlRunningReward_nonpos
    {β : ℝ} (hβ : 0 ≤ β) (g : ℝ → ℝ)
    (μ μPre : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    ctrlRunningReward β g μ μPre T t x c ≤ 0 := by
  simp only [ctrlRunningReward_apply, Left.neg_nonpos_iff]
  positivity

/-- When the policy mean $\mu^\theta$ equals the pretrained mean $\mu^{\theta_{\mathrm{pre}}}$, the
KL-regularized running reward vanishes. -/
theorem ctrlRunningReward_self
    (β : ℝ) (g : ℝ → ℝ)
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    ctrlRunningReward β g μ μ T t x c = 0 := by
  simp [ctrlRunningReward]

/-- The terminal KL-regularized RLHF objective
$\mathbb{E}_{X_T^\theta \sim p^\theta(T, \cdot, c)}[\mathrm{RM}(c, X_T^\theta)]
- \beta\,\mathrm{KL}(p^\theta(T, \cdot, c) \,\|\, p^{\theta_{\mathrm{pre}}}(T, \cdot, c))$. -/
def terminalKLObjective
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (c : C)
    (pTheta pPre : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (∫ x, RM c x ∂pTheta) - β * (InformationTheory.klDiv pTheta pPre).toReal

theorem terminalKLObjective_def
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (c : C)
    (pTheta pPre : Measure (EuclideanSpace ℝ (Fin d))) :
    terminalKLObjective RM β c pTheta pPre =
      (∫ x, RM c x ∂pTheta) - β * (InformationTheory.klDiv pTheta pPre).toReal := by
  rfl

@[simp, grind =]
theorem terminalKLObjective_apply
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (c : C)
    (pTheta pPre : Measure (EuclideanSpace ℝ (Fin d))) :
    terminalKLObjective RM β c pTheta pPre =
      (∫ x, RM c x ∂pTheta) - β * (InformationTheory.klDiv pTheta pPre).toReal := by
  rfl

/-- At the pretrained terminal distribution $p^\theta = p^{\theta_{\mathrm{pre}}}$, the KL penalty
vanishes and the objective equals the expected terminal reward. -/
theorem terminalKLObjective_self
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (c : C)
    (pPre : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite pPre] :
    terminalKLObjective RM β c pPre pPre = ∫ x, RM c x ∂pPre := by
  simp [terminalKLObjective]

/-- The action-dependent portion
$\tilde{q}^\theta(t, x, a) := g(T - t)^2 \langle a, \nabla_x V^\theta(t, x)\rangle$
of the continuous-time $q$-value function. -/
def actionAdvantageRate
    (g : ℝ → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (T t : ℝ) (x a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (g (T - t)) ^ 2 * ⟪a, gradient (V t) x⟫

theorem actionAdvantageRate_def
    (g : ℝ → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (T t : ℝ) (x a : EuclideanSpace ℝ (Fin d)) :
    actionAdvantageRate g V T t x a = (g (T - t)) ^ 2 * ⟪a, gradient (V t) x⟫ := by
  rfl

@[simp, grind =]
theorem actionAdvantageRate_apply
    (g : ℝ → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (T t : ℝ) (x a : EuclideanSpace ℝ (Fin d)) :
    actionAdvantageRate g V T t x a = (g (T - t)) ^ 2 * ⟪a, gradient (V t) x⟫ := by
  rfl

/-- For the score-as-action drift `ctrlDrift f g T` and any action-independent running reward, the
difference between `qValue` at two actions `a` and `a'` is given by `actionAdvantageRate` at
`a - a'`. -/
theorem qValue_ctrlDrift_sub_eq_actionAdvantageRate
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ℝ) (r₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (T t : ℝ) (x a a' : EuclideanSpace ℝ (Fin d)) :
    qValue (ctrlDrift f g T) (ctrlDiffusion g T) (fun s y _ ↦ r₀ s y) V t x a -
        qValue (ctrlDrift f g T) (ctrlDiffusion g T) (fun s y _ ↦ r₀ s y) V t x a' =
      actionAdvantageRate g V T t x (a - a') := by
  simp only [qValue_apply, hamiltonFunction_apply, ctrlDrift_apply, actionAdvantageRate_apply,
    inner_add_left, inner_smul_left, inner_sub_left, RCLike.conj_to_real]
  ring

end Papers.arxiv_2502_01819
