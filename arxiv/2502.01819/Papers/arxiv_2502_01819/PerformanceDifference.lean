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

public import Papers.arxiv_2502_01819.Preliminaries
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.SpaceTimeIto

import Mathlib.Analysis.Calculus.Deriv.Slope
import PaperLib.Probability.StochasticCalculus.MultiIto
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Continuous-Time Performance Difference Lemma and Dynkin's Formula

Formalizes the finite-difference action advantage estimator, the policy likelihood ratio and local
approximation objective $L^\theta(\hat{\theta})$, the baseline-invariant policy gradient
functional, isotropic $d$-dimensional SDE dynamics and Dynkin's formula from space-time $C^{1,2}$
Itô calculus, and Lemma 4.2 (`Continuous-time Performance Difference Lemma`) with the Feynman–Kac
policy evaluation identity of *Score as Action: Fine-Tuning Diffusion Generative Models by
Continuous-time Reinforcement Learning* (`arXiv:2502.01819v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_01819.finiteDiffAdvantageRate`, `actionAdvantageRate_sub`,
  `hasDerivAt_spatialShift_eq_actionAdvantageRate`, `tendsto_finiteDiffAdvantageRate`,
  `finiteDiffAdvantageRate_eq_actionAdvantageRate_of_affine`:
  Finite-difference estimator of $\tilde{q}^\theta(t, x, a)$ and its $\eta \to 0$ limit.
* `Papers.arxiv_2502_01819.qValue_ctrlDrift_eq_actionAdvantageRate_sub_of_pde`:
  Closed-form $q$-value simplification for exploratory Gaussian score-as-action policies.
* `Papers.arxiv_2502_01819.policyLikelihoodRatio`, `policyLikelihoodRatio_self`,
  `localApproxObjective`, `integral_likelihoodRatio_mul_qValue_eq`, `localApproxObjective_self`,
  `policyGradientFunctional`, `hasDerivAt_likelihoodRatio_mul_qValue_eq`,
  `policyGradient_add_baseline_eq`:
  Likelihood ratio, $L^\theta(\hat{\theta})$, policy gradient functional, and baseline invariance.
* `Papers.arxiv_2502_01819.IsIsotropicSDESolution`, `isIsotropicSDESolution_const_drift`,
  `sum_spaceTimeGradCoord_mul_eq_inner_gradient`, `sum_spaceTimeHessCoord_diag_eq`,
  `ito_formula_isotropic_sub`, `integral_ito_spacetime_sub_eq`, `integral_ito_spacetime_eq`:
  Isotropic SDE solution predicate, space-time $C^{1,2}$ Itô increment formula, and Dynkin's
  formula.
* `Papers.arxiv_2502_01819.continuousTime_performance_difference_ito`,
  `continuousTime_performance_difference`, `policyPerformance_eq_initialValue_of_pde`:
  Continuous-time Performance Difference Lemma (Lemma 4.2) and Feynman–Kac evaluation identity.

## Source correspondence

* Section 4.1 & 4.2 (`CRL4DM_arxiv.tex`, lines 577–635).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Gradient Topology

namespace Papers.arxiv_2502_01819

variable {d p : ℕ} {A C : Type*}

/-! ### Part 1: Finite-Difference Estimator, Local Approximation, and Core Helpers -/

/-- The finite-difference estimator $\big(V(t, x + \eta\, g(T - t)^2 a) - V(t, x)\big) / \eta$
of the action advantage rate $\tilde{q}^\theta(t, x, a) = g(T - t)^2 \langle a, \nabla_x V(t,
x)\rangle$. -/
def finiteDiffAdvantageRate (g : ℝ → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (η T t : ℝ) (x a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (V t (x + (η * (g (T - t)) ^ 2) • a) - V t x) / η

theorem finiteDiffAdvantageRate_def (g : ℝ → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (η T t : ℝ) (x a : EuclideanSpace ℝ (Fin d)) :
    finiteDiffAdvantageRate g V η T t x a =
      (V t (x + (η * (g (T - t)) ^ 2) • a) - V t x) / η := by rfl

@[simp, grind =]
theorem finiteDiffAdvantageRate_apply (g : ℝ → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (η T t : ℝ) (x a : EuclideanSpace ℝ (Fin d)) :
    finiteDiffAdvantageRate g V η T t x a =
      (V t (x + (η * (g (T - t)) ^ 2) • a) - V t x) / η := by rfl

/-- Linearity of `actionAdvantageRate` in the action difference `a - a'`. -/
theorem actionAdvantageRate_sub (g : ℝ → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (T t : ℝ) (x a a' : EuclideanSpace ℝ (Fin d)) :
    actionAdvantageRate g V T t x (a - a') =
      actionAdvantageRate g V T t x a - actionAdvantageRate g V T t x a' := by
  simp only [actionAdvantageRate_apply, inner_sub_left]; ring

/-- Whenever `V t` is differentiable at `x`, the spatial shift curve
$\eta \mapsto V(t, x + \eta\,g(T - t)^2 a)$ has derivative
$\tilde{q}^\theta(t, x, a) = g(T - t)^2 \langle a, \nabla_x V(t, x)\rangle$ at $\eta = 0$. -/
theorem hasDerivAt_spatialShift_eq_actionAdvantageRate
    (g : ℝ → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (T t : ℝ) (x a : EuclideanSpace ℝ (Fin d)) (hV : DifferentiableAt ℝ (V t) x) :
    HasDerivAt (fun η : ℝ ↦ V t (x + (η * (g (T - t)) ^ 2) • a))
      (actionAdvantageRate g V T t x a) 0 := by
  have h_shift : HasDerivAt (fun η : ℝ ↦ x + (η * (g (T - t)) ^ 2) • a)
      ((g (T - t)) ^ 2 • a) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ((g (T - t)) ^ 2)).smul_const a).const_add x
  refine (((by simpa using hasGradientAt_iff_hasFDerivAt.mp hV.hasGradientAt : HasFDerivAt (V t)
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (V t) x))
    (x + ((0 : ℝ) * (g (T - t)) ^ 2) • a)).comp_hasDerivAt 0 h_shift).congr_deriv ?_)
  simp only [InnerProductSpace.toDual_apply_apply, inner_smul_right, actionAdvantageRate_apply,
    real_inner_comm]

/-- As the scaling parameter $\eta \to 0$ with $\eta \neq 0$, the finite-difference estimator
`finiteDiffAdvantageRate g V η T t x a` converges to `actionAdvantageRate g V T t x a`. -/
theorem tendsto_finiteDiffAdvantageRate (g : ℝ → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (T t : ℝ) (x a : EuclideanSpace ℝ (Fin d)) (hV : DifferentiableAt ℝ (V t) x) :
    Tendsto (fun η : ℝ ↦ finiteDiffAdvantageRate g V η T t x a)
      (𝓝[≠] 0) (𝓝 (actionAdvantageRate g V T t x a)) := by
  have h := (hasDerivAt_spatialShift_eq_actionAdvantageRate g V T t x a hV).tendsto_slope_zero
  simpa [finiteDiffAdvantageRate_apply, div_eq_inv_mul] using h

/-- When `V t` is affine in `x`, the finite-difference estimator `finiteDiffAdvantageRate` is exact
for every nonzero step size $\eta \neq 0$. -/
theorem finiteDiffAdvantageRate_eq_actionAdvantageRate_of_affine
    (g : ℝ → ℝ) (w : ℝ → EuclideanSpace ℝ (Fin d)) (c₀ : ℝ → ℝ)
    {η : ℝ} (hη : η ≠ 0) (T t : ℝ) (x a : EuclideanSpace ℝ (Fin d)) :
    finiteDiffAdvantageRate g (fun s y ↦ ⟪w s, y⟫ + c₀ s) η T t x a =
      actionAdvantageRate g (fun s y ↦ ⟪w s, y⟫ + c₀ s) T t x a := by
  have h_grad : gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w t, y⟫ + c₀ t) x = w t :=
    (hasGradientAt_iff_hasFDerivAt.mpr (((innerSL ℝ (w t)).hasFDerivAt.add_const
      (c₀ t)).congr_fderiv (by ext v; simp [InnerProductSpace.toDual_apply_apply]))).gradient
  simp only [finiteDiffAdvantageRate_apply, actionAdvantageRate_apply, h_grad, inner_add_right,
    inner_smul_right, real_inner_comm (w t) a]
  field_simp [hη]; ring

/-- When $V^\theta$ satisfies the Feynman-Kac policy evaluation PDE for the exploratory Gaussian
policy $\mathcal{N}(\mu^\theta(t, x, c), \Sigma_t)$ under score-as-action drift `ctrlDrift f g T`
and action-independent running reward, the $q$-value simplifies in closed form to
$\tilde{q}^\theta(t, x, a) - \tilde{q}^\theta(t, x, \mu^\theta(t, x, c))$. -/
theorem qValue_ctrlDrift_eq_actionAdvantageRate_sub_of_pde
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ℝ) (r₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (S : ℝ → Matrix (Fin d) (Fin d) ℝ) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (T t : ℝ) (x a : EuclideanSpace ℝ (Fin d)) (c : C)
    (hPDE : SatisfiesPolicyEvaluationPDE (ctrlDrift f g T) (ctrlDiffusion g T)
      (fun s y _ ↦ r₀ s y) (fun s y ↦ exploratoryGaussianPolicy μ S s y c) V t x) :
    qValue (ctrlDrift f g T) (ctrlDiffusion g T) (fun s y _ ↦ r₀ s y) V t x a =
      actionAdvantageRate g V T t x a - actionAdvantageRate g V T t x (μ t x c) := by
  rw [qValue_eq_of_satisfiesPolicyEvaluationPDE a hPDE,
    policyAvgDrift_ctrlDrift_exploratoryGaussianPolicy, policyAvgReward_const]
  simp only [ctrlDrift_apply, actionAdvantageRate_apply]
  rw [show (-f (T - t) x + (g (T - t)) ^ 2 • a) - (-f (T - t) x + (g (T - t)) ^ 2 • μ t x c) =
      (g (T - t)) ^ 2 • (a - μ t x c) by rw [smul_sub]; abel,
    inner_smul_left, inner_sub_left, RCLike.conj_to_real]; ring

/-- The policy likelihood ratio
$\rho_t^{\hat{\theta}}(x, a) = \frac{\pi^{\hat{\theta}}(a \mid t, x)}{\pi^\theta(a \mid t, x)}$
between a target policy density $\pi^{\hat{\theta}}$ and a reference policy density $\pi^\theta$. -/
def policyLikelihoodRatio (πHat π : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) : ℝ :=
  πHat t x a / π t x a

theorem policyLikelihoodRatio_def (πHat π : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) :
    policyLikelihoodRatio πHat π t x a = πHat t x a / π t x a := by rfl

@[simp, grind =]
theorem policyLikelihoodRatio_apply (πHat π : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) :
    policyLikelihoodRatio πHat π t x a = πHat t x a / π t x a := by rfl

/-- At the reference policy $\pi^{\hat{\theta}} = \pi^\theta$, the likelihood ratio equals $1$
wherever the reference density is nonzero. -/
theorem policyLikelihoodRatio_self (π : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) (hπ : π t x a ≠ 0) :
    policyLikelihoodRatio π π t x a = 1 := div_self hπ

/-- The local approximation function
$L^\theta(\hat{\theta}) = V^\theta + \int_0^T \int_{\mathbb{R}^d} \int_{\mathcal{A}}
\frac{\pi^{\hat{\theta}}(a \mid t, x)}{\pi^\theta(a \mid t, x)} q(t, x, a; \pi^\theta)
\,\pi^\theta(a \mid t, x)\,\mathrm{d}\nu(a)\,\mathrm{d}P_t^\theta(x)\,\mathrm{d}t$
to the policy performance $V^{\hat{\theta}}$. -/
def localApproxObjective [MeasurableSpace A] (VTheta : ℝ)
    (πHat π : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (P : ℝ → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure A) (T : ℝ) : ℝ :=
  VTheta + ∫ t in Set.Icc 0 T,
    ∫ x, (∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν) ∂(P t)

theorem localApproxObjective_def [MeasurableSpace A] (VTheta : ℝ)
    (πHat π : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (P : ℝ → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure A) (T : ℝ) :
    localApproxObjective VTheta πHat π q P ν T = VTheta + ∫ t in Set.Icc 0 T,
      ∫ x, (∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν) ∂(P t) := by rfl

@[simp, grind =]
theorem localApproxObjective_apply [MeasurableSpace A] (VTheta : ℝ)
    (πHat π : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (P : ℝ → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure A) (T : ℝ) :
    localApproxObjective VTheta πHat π q P ν T = VTheta + ∫ t in Set.Icc 0 T,
      ∫ x, (∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν) ∂(P t) := by rfl

/-- Importance-sampling identity for the action integral: whenever $\pi^\theta(a \mid t, x) \neq 0$
almost everywhere on the support of $\pi^{\hat{\theta}}(\cdot \mid t, x)$, integrating the
likelihood-ratio-weighted $q$-value under $\pi^\theta$ equals integrating $q$ under
$\pi^{\hat{\theta}}$. -/
theorem integral_likelihoodRatio_mul_qValue_eq [MeasurableSpace A]
    (πHat π : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (ν : Measure A) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (h_supp : ∀ᵐ a ∂ν, πHat t x a ≠ 0 → π t x a ≠ 0) :
    (∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν) =
      ∫ a, q t x a * πHat t x a ∂ν := by
  refine integral_congr_ae ?_
  filter_upwards [h_supp] with a ha
  simp only [policyLikelihoodRatio_apply]
  by_cases hHat : πHat t x a = 0
  · simp [hHat]
  · rw [mul_right_comm, div_mul_cancel₀ _ (ha hHat), mul_comm]

/-- When the mean $q$-value under the reference policy $\pi^\theta$ vanishes at every $(t, x)$
(as holds under the Feynman-Kac policy evaluation PDE), the local approximation function at
$\hat{\theta} = \theta$ satisfies $L^\theta(\theta) = V^\theta$. -/
theorem localApproxObjective_self [MeasurableSpace A] (VTheta : ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (P : ℝ → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure A) (T : ℝ)
    (hq_zero : ∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂(P t), (∫ a, q t x a * π t x a ∂ν) = 0) :
    localApproxObjective VTheta π π q P ν T = VTheta := by
  have h_point_a (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
      (fun a ↦ policyLikelihoodRatio π π t x a * q t x a * π t x a) =
        fun a ↦ q t x a * π t x a := by
    ext a; simp only [policyLikelihoodRatio_apply]
    by_cases hπ : π t x a = 0 <;> simp [hπ]
  rw [localApproxObjective_apply, setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
    simp_rw [h_point_a t]; exact integral_eq_zero_of_ae (hq_zero t ht), add_zero]

/-- The continuous-time policy gradient functional
$\int_0^T \int_{\mathbb{R}^d} \int_{\mathcal{A}}
\nabla_\theta \log \pi^\theta(a \mid t, x)\, q(t, x, a; \pi^\theta)\,\pi^\theta(a \mid t, x)
\,\mathrm{d}\nu(a)\,\mathrm{d}P_t^\theta(x)\,\mathrm{d}t$. -/
def policyGradientFunctional [MeasurableSpace A]
    (gradLogPi : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin p))
    (π : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (P : ℝ → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure A) (T : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  ∫ t in Set.Icc 0 T, ∫ x, (∫ a, (q t x a * π t x a) • gradLogPi t x a ∂ν) ∂(P t)

theorem policyGradientFunctional_def [MeasurableSpace A]
    (gradLogPi : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin p))
    (π : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (P : ℝ → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure A) (T : ℝ) :
    policyGradientFunctional gradLogPi π q P ν T =
      ∫ t in Set.Icc 0 T, ∫ x, (∫ a, (q t x a * π t x a) • gradLogPi t x a ∂ν) ∂(P t) := by rfl

@[simp, grind =]
theorem policyGradientFunctional_apply [MeasurableSpace A]
    (gradLogPi : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin p))
    (π : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (P : ℝ → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure A) (T : ℝ) :
    policyGradientFunctional gradLogPi π q P ν T =
      ∫ t in Set.Icc 0 T, ∫ x, (∫ a, (q t x a * π t x a) • gradLogPi t x a ∂ν) ∂(P t) := by rfl

/-- At $\hat{\theta} = \theta$, the derivative of the likelihood ratio
$\hat{\theta} \mapsto \frac{\pi^{\hat{\theta}}(a \mid t, x)}{\pi^\theta(a \mid t, x)}$ equals the
log-density derivative $\frac{\partial_\theta \pi^\theta(a \mid t, x)}{\pi^\theta(a \mid t, x)} =
\partial_\theta \log \pi^\theta(a \mid t, x)$, and the derivative of the weighted integrand
$\frac{\pi^{\hat{\theta}}(a \mid t, x)}{\pi^\theta(a \mid t, x)} q(t, x, a)\,\pi^\theta(a \mid t,
x)$ equals $\partial_\theta \log \pi^\theta(a \mid t, x)\, q(t, x, a)\,\pi^\theta(a \mid t, x)$. -/
theorem hasDerivAt_likelihoodRatio_mul_qValue_eq
    (πParam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (θ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A)
    {dπ : ℝ} (hDeriv : HasDerivAt (fun θHat ↦ πParam θHat t x a) dπ θ)
    (hPos : πParam θ t x a ≠ 0) :
    HasDerivAt (fun θHat ↦ Real.log (πParam θHat t x a)) (dπ / πParam θ t x a) θ ∧
      HasDerivAt
        (fun θHat ↦
          policyLikelihoodRatio (πParam θHat) (πParam θ) t x a * q t x a * πParam θ t x a)
        ((dπ / πParam θ t x a) * q t x a * πParam θ t x a) θ := by
  refine ⟨hDeriv.log hPos, ?_⟩
  have h_ratio : HasDerivAt (fun θHat ↦ policyLikelihoodRatio (πParam θHat) (πParam θ) t x a)
      (dπ / πParam θ t x a) θ := by
    simpa [policyLikelihoodRatio_apply] using hDeriv.div_const (πParam θ t x a)
  exact (h_ratio.mul_const (q t x a)).mul_const (πParam θ t x a)

/-- Baseline invariance of the continuous-time policy gradient: if the log-policy gradient satisfies
the score-function identity $\int_{\mathcal{A}} \pi^\theta(a \mid t, x)\,\nabla_\theta \log
\pi^\theta(a \mid t, x)\,\mathrm{d}\nu(a) = 0$ at every $(t, x)$, then adding any
action-independent baseline $b_0(t, x)$ to $\tilde{q}(t, x, a)$ leaves `policyGradientFunctional`
unchanged. -/
theorem policyGradient_add_baseline_eq [MeasurableSpace A]
    (gradLogPi : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin p))
    (π : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (qTilde : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (b₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : ℝ → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure A) (T : ℝ)
    (hq_int : ∀ t ∈ Set.Icc 0 T, ∀ x,
      Integrable (fun a ↦ (qTilde t x a * π t x a) • gradLogPi t x a) ν)
    (hπ_int : ∀ t ∈ Set.Icc 0 T, ∀ x, Integrable (fun a ↦ π t x a • gradLogPi t x a) ν)
    (hScoreZero : ∀ t ∈ Set.Icc 0 T, ∀ x, (∫ a, π t x a • gradLogPi t x a ∂ν) = 0) :
    policyGradientFunctional gradLogPi π (fun t x a ↦ qTilde t x a + b₀ t x) P ν T =
      policyGradientFunctional gradLogPi π qTilde P ν T := by
  simp only [policyGradientFunctional_apply]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦
    integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have h_split : (fun a ↦ ((qTilde t x a + b₀ t x) * π t x a) • gradLogPi t x a) = fun a ↦
      (qTilde t x a * π t x a) • gradLogPi t x a + b₀ t x • (π t x a • gradLogPi t x a) := by
    ext a; rw [add_mul, add_smul, smul_smul]
  have h_smul_int : Integrable (fun a ↦ b₀ t x • (π t x a • gradLogPi t x a)) ν :=
    (hπ_int t ht x).smul (b₀ t x)
  rw [h_split, integral_add (hq_int t ht x) h_smul_int,
    integral_smul, hScoreZero t ht x, smul_zero, add_zero]

/-! ### Part 2: Bridge between Multidimensional Space-Time Itô Calculus and `Preliminaries` -/

/-- A continuous strongly predictable process `X` solving the isotropic $d$-dimensional SDE
$\mathrm{d}X_u = b_{\mathrm{eff}}(u, \omega)\,\mathrm{d}u + \sigma(u)\,\mathrm{d}B_u$ on $[0, T]$
driven by a filtered independent pre-Brownian motion `hB`. -/
def IsIsotropicSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (b_eff : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → ℝ) (T : ℝ≥0) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsStronglyPredictable ℱ (fun s : ℝ≥0 ↦ X (s : ℝ)) ∧
  (∀ᵐ ω ∂P, Continuous (fun s : ℝ≥0 ↦ X (s : ℝ) ω)) ∧
  (∀ i r : Fin d, LocallyBrownianIntegrable ℱ P (fun s _ ↦ if i = r then σ (s : ℝ) else 0)) ∧
  (∀ i : Fin d, ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ≥0 ↦ b_eff (s : ℝ) ω i) (Set.Iic T) nnvolume) ∧
  (∀ᵐ ω ∂P, ∀ u ≤ T, ∀ i : Fin d, X (u : ℝ) ω i = X 0 ω i +
    multiLocalItoIntegral hB (fun r s _ ↦ if i = r then σ (s : ℝ) else 0) u ω +
    ∫ s in Set.Iic u, b_eff (s : ℝ) ω i ∂nnvolume)

/-- Genuine non-trivial producer of `IsIsotropicSDESolution`: drifted scaled Brownian motion
$X_t(\omega) = x_0 + \sigma_0 B_t(\omega) + t v$ solves $\mathrm{d}X_t = v\,\mathrm{d}t +
\sigma_0\,\mathrm{d}B_t$ on $[0, T]$. -/
theorem isIsotropicSDESolution_const_drift {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hB_cont : ∀ i, ∀ ω, Continuous (fun s ↦ B i s ω))
    (x₀ v : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (T : ℝ≥0) :
    IsIsotropicSDESolution hB (fun _ _ ↦ v) (fun _ ↦ σ₀) T
      (fun t ω ↦ WithLp.toLp 2 (fun i : Fin d ↦ x₀ i + σ₀ * B i t.toNNReal ω + t * v i)) := by
  have hc (r : Fin d) : ∀ᵐ ω ∂P, Continuous (fun s ↦ B r s ω) := ae_of_all _ (hB_cont r)
  have hX_cont (ω : Ω) : Continuous (fun s : ℝ≥0 ↦
      WithLp.toLp 2 (fun i : Fin d ↦ x₀ i + σ₀ * B i ((s : ℝ).toNNReal) ω + (s : ℝ) * v i)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      simp only [Real.toNNReal_coe]; have := hB_cont i ω; fun_prop)
  have hX_ad : StronglyAdapted ℱ (fun (s : ℝ≥0) ω ↦
      WithLp.toLp 2 (fun i : Fin d ↦ x₀ i + σ₀ * B i ((s : ℝ).toNNReal) ω + (s : ℝ) * v i)) :=
    fun s ↦ (Measurable.comp (PiLp.continuous_toLp 2 _).measurable
      (@Measurable.of_eval Ω (Fin d) (fun _ ↦ ℝ) (ℱ s) _ _ fun i ↦ by
        simp only [Real.toNNReal_coe]
        exact ((((hB.coord_isFilteredPreBrownianReal i).adapted s).stronglyMeasurable.const_mul
          σ₀).const_add (x₀ i)).add_const ((s : ℝ) * v i) |>.measurable)).stronglyMeasurable
  have hσ_bi (i r : Fin d) : BrownianIntegrable ℱ P (fun _ _ ↦ if i = r then σ₀ else 0) :=
    brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const _⟩
  refine ⟨hX_ad.isStronglyPredictable_of_continuous hX_cont, ae_of_all _ hX_cont,
    fun i r ↦ (hσ_bi i r).locallyBrownianIntegrable,
    fun _ ↦ ae_of_all _ fun _ ↦ integrableOn_const (by rw [nnvolume_Iic]; exact ENNReal.coe_ne_top),
    ?_⟩
  have hIto_eq (i : Fin d) :
      multiLocalItoIntegral hB (fun r _ _ ↦ if i = r then σ₀ else 0) ≡ᵐ[P]
        fun u ω ↦ σ₀ * B i u ω := by
    have hcoord (r : Fin d) :
        (hB.coord_isFilteredPreBrownianReal r).itoIntegral (fun _ _ ↦ if i = r then σ₀ else 0)
          ≡ᵐ[P] fun u ω ↦ if i = r then σ₀ * B r u ω else 0 := by
      by_cases hir : i = r
      · subst hir
        have h1 := (hB.coord_isFilteredPreBrownianReal i).itoIntegral_const_mul_indist (hc i)
          (H := (1 : ℝ≥0 → Ω → ℝ))
          (brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const _⟩) σ₀
        have h2 := (hB.coord_isFilteredPreBrownianReal i).itoIntegral_one_indist (hc i)
        filter_upwards [h1, h2] with ω h1ω h2ω u
        simp only [↓reduceIte, show (fun (_ : ℝ≥0) (_ : Ω) ↦ σ₀) =
          fun s ω ↦ σ₀ * (1 : ℝ≥0 → Ω → ℝ) s ω by ext; simp, h1ω u, h2ω u]
      · filter_upwards [(hB.coord_isFilteredPreBrownianReal r).itoIntegral_zero_indist (hc r)]
          with ω h0 u
        simp only [hir, ↓reduceIte]
        rw [show (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = (0 : ℝ≥0 → Ω → ℝ) from rfl]; exact h0 u
    filter_upwards [hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc (hσ_bi i),
      ae_all_iff.mpr hcoord] with ω hω hcω u
    rw [hω u, indepMultiIto_apply]
    trans ∑ r : Fin d, if r = i then σ₀ * B r u ω else 0
    · exact Finset.sum_congr rfl fun r _ ↦ (hcω r u).trans (by simp [eq_comm])
    · simp
  have hB0 (i : Fin d) : ∀ᵐ ω ∂P, B i 0 ω = 0 := by
    filter_upwards [((hB.coord_isFilteredPreBrownianReal i).itoIntegral_one_indist
        (hc i)).ae_eq_eval 0, (hB.coord_isFilteredPreBrownianReal i).itoIntegral_zero_ae_eq (hc i)
      (brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const _⟩)] with ω h1 h2
    simpa only [Pi.zero_apply] using h1.symm.trans h2
  filter_upwards [ae_all_iff.mpr hIto_eq, ae_all_iff.mpr hB0] with ω hItoω h0ω u _ i
  simp only [Real.toNNReal_coe, Real.toNNReal_zero, h0ω i, mul_zero, add_zero, zero_mul,
    hItoω i u, setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Iic, ENNReal.coe_toReal]

private lemma spaceTimeGradCoord_eq_gradient_coord {V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hV : DifferentiableAt ℝ (V t) x) (i : Fin d) :
    spaceTimeGradCoord V i t x = gradient (V t) x i := by
  rw [spaceTimeGradCoord_apply, (hasGradientAt_iff_hasFDerivAt.mp hV.hasGradientAt).fderiv,
    InnerProductSpace.toDual_apply_apply]
  simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]

/-- For spatially differentiable `V t`, $\sum_i \partial_{x_i} V(t, x) v_i =
\langle v, \nabla_x V(t, x)\rangle$. -/
theorem sum_spaceTimeGradCoord_mul_eq_inner_gradient (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) (hV : DifferentiableAt ℝ (V t) x) :
    ∑ i : Fin d, spaceTimeGradCoord V i t x * v i = ⟪v, gradient (V t) x⟫ := by
  simp_rw [spaceTimeGradCoord_eq_gradient_coord hV]
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [dotProduct, star_trivial, mul_comm]

/-- For isotropic diffusion $\sigma(t) I_d$, the multidimensional Itô Hessian contraction
collapses to $\sigma(t)^2 \sum_i (\nabla_x^2 V(t, x))_{ii}$. -/
theorem sum_spaceTimeHessCoord_diag_eq (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, ∑ j : Fin d, spaceTimeHessCoord V i j t x *
        (∑ r : Fin d, (if i = r then σ t else 0) * (if j = r then σ t else 0)) =
      (σ t) ^ 2 * ∑ i : Fin d, hessianMatrix (V t) x i i := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner (j : Fin d) : (∑ r : Fin d, (if i = r then σ t else 0) * (if j = r then σ t else 0)) =
      if j = i then (σ t) ^ 2 else 0 := by
    rw [Finset.sum_congr rfl fun r _ ↦ show (if i = r then σ t else 0) * (if j = r then σ t else 0)
        = if r = i then (if j = i then (σ t) ^ 2 else 0) else 0 by
      by_cases hri : r = i
      · subst hri; by_cases hji : j = r <;> simp [hji, sq]
      · simp [Ne.symm hri, hri]]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  rw [Finset.sum_congr rfl fun j _ ↦ show spaceTimeHessCoord V i j t x *
      (if j = i then (σ t) ^ 2 else 0) = if j = i then spaceTimeHessCoord V i i t x * (σ t) ^ 2
      else 0 by by_cases hji : j = i <;> simp [hji]]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm, spaceTimeHessCoord_apply,
    hessianMatrix_apply]

private lemma integral_Icc_real_eq_nnvolume_Ioc (f : ℝ → ℝ) (t T : ℝ≥0) :
    ∫ u in Set.Icc (t : ℝ) (T : ℝ), f u = ∫ s in Set.Ioc t T, f (s : ℝ) ∂nnvolume := by
  have hsub : Set.Ioc (t : ℝ) (T : ℝ) ⊆ Set.Ici (0 : ℝ) := fun _ hu ↦ le_trans t.coe_nonneg hu.1.le
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← inter_eq_self_of_subset_left hsub,
    ← Measure.restrict_restrict measurableSet_Ioc, ← map_coe_nnvolume,
    (NNReal.isEmbedding_coe.measurableEmbedding
      (NNReal.range_coe ▸ measurableSet_Ici)).setIntegral_map,
    show ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (t : ℝ) (T : ℝ) = Set.Ioc t T by ext s; simp]

/-- Space-time $C^{1,2}$ Itô increment formula on `[t, T]` (`t ≤ T`) specialized to isotropic
diffusion $\sigma(t) I_d$. -/
theorem ito_formula_isotropic_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun s ↦ B r s ω))
    {V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hV : IsSpaceTimeC12 V) {t T : ℝ≥0} (htT : t ≤ T)
    {b_eff : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ → ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hSol : IsIsotropicSDESolution hB b_eff σ T X) :
    ∀ᵐ ω ∂P, V (T : ℝ) (X (T : ℝ) ω) - V (t : ℝ) (X (t : ℝ) ω) =
      multiLocalItoIntegral hB (fun r u ω' ↦ (Set.Ioc t T).indicator (fun _ ↦
        gradient (V (u : ℝ)) (X (u : ℝ) ω') r * σ (u : ℝ)) u) T ω +
      ∫ u in Set.Ioc t T, (deriv (fun s ↦ V s (X (u : ℝ) ω)) (u : ℝ) +
        ⟪b_eff (u : ℝ) ω, gradient (V (u : ℝ)) (X (u : ℝ) ω)⟫ +
        (2 : ℝ)⁻¹ * (σ (u : ℝ)) ^ 2 *
          ∑ i : Fin d, hessianMatrix (V (u : ℝ)) (X (u : ℝ) ω) i i) ∂nnvolume := by
  obtain ⟨hX_pred, hX_cont, hσ, hb, hX⟩ := hSol
  have hDiff (s x) : DifferentiableAt ℝ (V s) x :=
    ((isSpaceTimeC12_iff V).mp hV |>.2.2.1 s |>.differentiable (by decide)).differentiableAt
  have hH_eq : (fun r (u : ℝ≥0) ω' ↦ (Set.Ioc t T).indicator (fun _ ↦
      ∑ i : Fin d, spaceTimeGradCoord V i (u : ℝ) (X (u : ℝ) ω') *
        (if i = r then σ (u : ℝ) else 0)) u) = fun r (u : ℝ≥0) ω' ↦ (Set.Ioc t T).indicator
      (fun _ ↦ gradient (V (u : ℝ)) (X (u : ℝ) ω') r * σ (u : ℝ)) u := by
    ext r u ω'; congr 1; ext _
    rw [Finset.sum_congr rfl fun i _ ↦ show spaceTimeGradCoord V i (u : ℝ) (X (u : ℝ) ω') *
        (if i = r then σ (u : ℝ) else 0) = if i = r then
        gradient (V (u : ℝ)) (X (u : ℝ) ω') r * σ (u : ℝ) else 0 by
      by_cases hir : i = r
      · subst hir; simp only [↓reduceIte, spaceTimeGradCoord_eq_gradient_coord (hDiff _ _)]
      · simp only [hir, ↓reduceIte, mul_zero]]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  filter_upwards [hB.ito_formula_spacetime_multidim_sub hc hV htT le_rfl hX_pred hX_cont hσ hb hX]
    with ω hω
  rw [hω, hH_eq]; refine congrArg (_ + ·) (setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_)
  rw [spaceTimeTimeDeriv_apply, sum_spaceTimeGradCoord_mul_eq_inner_gradient V _ _ _ (hDiff _ _),
    sum_spaceTimeHessCoord_diag_eq V σ]; simp only [one_div, mul_assoc]

private lemma integrable_prod_left' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {f : α → β → ℝ}
    (hf : Integrable (Function.uncurry f) (μ.prod ν)) :
    Integrable (fun x ↦ ∫ y, f x y ∂ν) μ := hf.integral_prod_left

private lemma integrable_prod_right' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {f : α → β → ℝ}
    (hf : Integrable (Function.uncurry f) (μ.prod ν)) :
    Integrable (fun y ↦ ∫ x, f x y ∂μ) ν := hf.integral_prod_right

/-- Increment form of Dynkin's formula on `[t, T]` (`t ≤ T`) derived from
`ito_formula_spacetime_multidim_sub`, `integral_indepMultiIto_eq_zero`, and Fubini's theorem. -/
theorem integral_ito_spacetime_sub_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun s ↦ B r s ω))
    {V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hV : IsSpaceTimeC12 V) {t T : ℝ≥0} (htT : t ≤ T)
    {b_eff : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ → ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hSol : IsIsotropicSDESolution hB b_eff σ T X)
    (hH_bi : ∀ r : Fin d, BrownianIntegrable ℱ P
      (fun (s : ℝ≥0) ω ↦ gradient (V (s : ℝ)) (X (s : ℝ) ω) r * σ (s : ℝ)))
    (hVt_int : Integrable (fun ω ↦ V (t : ℝ) (X (t : ℝ) ω)) P)
    (hVT_int : Integrable (fun ω ↦ V (T : ℝ) (X (T : ℝ) ω)) P)
    (hD_prod : Integrable (Function.uncurry fun u ω ↦ deriv (fun s ↦ V s (X u ω)) u +
        ⟪b_eff u ω, gradient (V u) (X u ω)⟫ +
        (2 : ℝ)⁻¹ * (σ u) ^ 2 * ∑ i : Fin d, hessianMatrix (V u) (X u ω) i i)
      ((volume.restrict (Set.Icc (t : ℝ) (T : ℝ))).prod P)) :
    (∫ ω, V (T : ℝ) (X (T : ℝ) ω) ∂P) - (∫ ω, V (t : ℝ) (X (t : ℝ) ω) ∂P) =
      ∫ u in Set.Icc (t : ℝ) (T : ℝ), ∫ ω, (deriv (fun s ↦ V s (X u ω)) u +
        ⟪b_eff u ω, gradient (V u) (X u ω)⟫ +
        (2 : ℝ)⁻¹ * (σ u) ^ 2 * ∑ i : Fin d, hessianMatrix (V u) (X u ω) i i) ∂P := by
  let H_ind : Fin d → ℝ≥0 → Ω → ℝ := fun r u ω' ↦
    (Set.Ioc t T).indicator (fun _ ↦ gradient (V (u : ℝ)) (X (u : ℝ) ω') r * σ (u : ℝ)) u
  have hH_ind_bi (r : Fin d) : BrownianIntegrable ℱ P (H_ind r) := by
    rw [show H_ind r = fun u ω' ↦ (Set.Ioc t T ×ˢ (Set.univ : Set Ω)).indicator
        (Function.uncurry fun (s : ℝ≥0) ω ↦ gradient (V (s : ℝ)) (X (s : ℝ) ω) r * σ (s : ℝ))
        (u, ω') by ext u ω'; by_cases hu : u ∈ Set.Ioc t T <;> simp [H_ind, hu]]
    exact (hH_bi r).indicator (ℱ.measurableSet_predictable_of_mem_elementarySets
      (ℱ.Ioc_prod_mem_elementarySets t T MeasurableSet.univ))
  have hae_eq : (fun ω ↦ V (T : ℝ) (X (T : ℝ) ω) - V (t : ℝ) (X (t : ℝ) ω)) =ᵐ[P]
      fun ω ↦ indepMultiIto hB H_ind T ω + ∫ u in Set.Icc (t : ℝ) (T : ℝ),
        (deriv (fun s ↦ V s (X u ω)) u + ⟪b_eff u ω, gradient (V u) (X u ω)⟫ +
          (2 : ℝ)⁻¹ * (σ u) ^ 2 * ∑ i : Fin d, hessianMatrix (V u) (X u ω) i i) := by
    filter_upwards [ito_formula_isotropic_sub hB hc hV htT hSol,
      (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc hH_ind_bi).ae_eq_eval T] with ω hω hM
    rw [hω, hM, integral_Icc_real_eq_nnvolume_Ioc]
  rw [← integral_sub hVT_int hVt_int, integral_congr_ae hae_eq,
    integral_add ((hB.memLp_indepMultiIto hc hH_ind_bi T).integrable one_le_two)
      (integrable_prod_right' hD_prod),
    hB.integral_indepMultiIto_eq_zero hc hH_ind_bi T, zero_add]
  exact (integral_integral_swap hD_prod).symm

/-- Dynkin's formula on `[0, T]` derived from `integral_ito_spacetime_sub_eq`. -/
theorem integral_ito_spacetime_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun s ↦ B r s ω))
    {V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hV : IsSpaceTimeC12 V) {T : ℝ≥0}
    {b_eff : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ → ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hSol : IsIsotropicSDESolution hB b_eff σ T X)
    (hH_bi : ∀ r : Fin d, BrownianIntegrable ℱ P
      (fun (s : ℝ≥0) ω ↦ gradient (V (s : ℝ)) (X (s : ℝ) ω) r * σ (s : ℝ)))
    (hV0_int : Integrable (fun ω ↦ V 0 (X 0 ω)) P)
    (hVT_int : Integrable (fun ω ↦ V (T : ℝ) (X (T : ℝ) ω)) P)
    (hD_prod : Integrable (Function.uncurry fun u ω ↦ deriv (fun s ↦ V s (X u ω)) u +
        ⟪b_eff u ω, gradient (V u) (X u ω)⟫ +
        (2 : ℝ)⁻¹ * (σ u) ^ 2 * ∑ i : Fin d, hessianMatrix (V u) (X u ω) i i)
      ((volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))).prod P)) :
    (∫ ω, V (T : ℝ) (X (T : ℝ) ω) ∂P) - (∫ ω, V 0 (X 0 ω) ∂P) =
      ∫ u in Set.Icc (0 : ℝ) (T : ℝ), ∫ ω, (deriv (fun s ↦ V s (X u ω)) u +
        ⟪b_eff u ω, gradient (V u) (X u ω)⟫ +
        (2 : ℝ)⁻¹ * (σ u) ^ 2 * ∑ i : Fin d, hessianMatrix (V u) (X u ω) i i) ∂P := by
  simpa only [NNReal.coe_zero] using integral_ito_spacetime_sub_eq hB hc hV
    (zero_le (a := T)) hSol hH_bi (by simpa only [NNReal.coe_zero] using hV0_int) hVT_int
    (by simpa only [NNReal.coe_zero] using hD_prod)

/-! ### Part 3: Lemma 4.2 (Continuous-Time Performance Difference Lemma) and Feynman–Kac -/

/-- **Lemma 4.2 (Continuous-Time Performance Difference Lemma, feedback-action SDE form)**. -/
theorem continuousTime_performance_difference_ito {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P_traj : Measure Ω) [IsFiniteMeasure P_traj] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P_traj)
    (hc : ∀ r, ∀ᵐ ω ∂P_traj, Continuous (fun s ↦ B r s ω))
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)) (σ : ℝ → ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (hV : IsSpaceTimeC12 V)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (a : ℝ → Ω → A) (T : ℝ≥0)
    (hTerm : ∀ x, V (T : ℝ) x = h x)
    (hSol : IsIsotropicSDESolution hB (fun u ω ↦ b u (X u ω) (a u ω)) σ T X)
    (hH_bi : ∀ j : Fin d, BrownianIntegrable ℱ P_traj
      (fun (s : ℝ≥0) ω ↦ gradient (V (s : ℝ)) (X (s : ℝ) ω) j * σ (s : ℝ)))
    (hV0_int : Integrable (fun ω ↦ V 0 (X 0 ω)) P_traj)
    (hVT_int : Integrable (fun ω ↦ V (T : ℝ) (X (T : ℝ) ω)) P_traj)
    (hGen_prod : Integrable (Function.uncurry fun u ω ↦ deriv (fun s ↦ V s (X u ω)) u +
        ⟪b u (X u ω) (a u ω), gradient (V u) (X u ω)⟫ +
        (2 : ℝ)⁻¹ * (σ u) ^ 2 * ∑ i : Fin d, hessianMatrix (V u) (X u ω) i i)
      ((volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))).prod P_traj))
    (hRew_prod : Integrable (Function.uncurry fun u ω ↦ r u (X u ω) (a u ω))
      ((volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))).prod P_traj)) :
    ((∫ t in Set.Icc (0 : ℝ) (T : ℝ), (∫ ω, r t (X t ω) (a t ω) ∂P_traj)) +
        (∫ ω, h (X (T : ℝ) ω) ∂P_traj)) - (∫ ω, V 0 (X 0 ω) ∂P_traj) =
      ∫ t in Set.Icc (0 : ℝ) (T : ℝ), (∫ ω, qValue b σ r V t (X t ω) (a t ω) ∂P_traj) := by
  have hIto := integral_ito_spacetime_eq hB hc hV hSol hH_bi hV0_int hVT_int hGen_prod
  have h_ae : (fun t ↦ ∫ ω, qValue b σ r V t (X t ω) (a t ω) ∂P_traj) =ᵐ[
      volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))]
      fun t ↦ (∫ ω, (deriv (fun s ↦ V s (X t ω)) t +
          ⟪b t (X t ω) (a t ω), gradient (V t) (X t ω)⟫ +
          (2 : ℝ)⁻¹ * (σ t) ^ 2 * ∑ i : Fin d, hessianMatrix (V t) (X t ω) i i) ∂P_traj) +
        (∫ ω, r t (X t ω) (a t ω) ∂P_traj) := by
    filter_upwards [hGen_prod.prod_right_ae, hRew_prod.prod_right_ae] with t hGt hRt
    rw [← integral_add (by exact hGt) (by exact hRt)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      simp only [qValue_apply, hamiltonFunction_apply]; ring)
  rw [integral_congr_ae h_ae,
    integral_add (integrable_prod_left' hGen_prod) (integrable_prod_left' hRew_prod), ← hIto]
  simp only [hTerm]; ring

/-- **Lemma 4.2 (Continuous-Time Performance Difference Lemma, exploratory SDE policy form)**. -/
theorem continuousTime_performance_difference [MeasurableSpace A] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P_traj : Measure Ω) [IsFiniteMeasure P_traj] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P_traj)
    (hc : ∀ r, ∀ᵐ ω ∂P_traj, Continuous (fun s ↦ B r s ω))
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)) (σ : ℝ → ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (πHat : ℝ → EuclideanSpace ℝ (Fin d) → Measure A) [∀ t x, IsProbabilityMeasure (πHat t x)]
    (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (hV : IsSpaceTimeC12 V)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℝ≥0) (hTerm : ∀ x, V (T : ℝ) x = h x)
    (hSol : IsIsotropicSDESolution hB
      (fun u ω ↦ policyAvgDrift b u (X u ω) (πHat u (X u ω))) σ T X)
    (hH_bi : ∀ j : Fin d, BrownianIntegrable ℱ P_traj
      (fun (s : ℝ≥0) ω ↦ gradient (V (s : ℝ)) (X (s : ℝ) ω) j * σ (s : ℝ)))
    (hV0_int : Integrable (fun ω ↦ V 0 (X 0 ω)) P_traj)
    (hVT_int : Integrable (fun ω ↦ V (T : ℝ) (X (T : ℝ) ω)) P_traj)
    (hGen_prod : Integrable (Function.uncurry fun u ω ↦ deriv (fun s ↦ V s (X u ω)) u +
        ⟪policyAvgDrift b u (X u ω) (πHat u (X u ω)), gradient (V u) (X u ω)⟫ +
        (2 : ℝ)⁻¹ * (σ u) ^ 2 * ∑ i : Fin d, hessianMatrix (V u) (X u ω) i i)
      ((volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))).prod P_traj))
    (hRew_prod : Integrable
      (Function.uncurry fun u ω ↦ policyAvgReward r u (X u ω) (πHat u (X u ω)))
      ((volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))).prod P_traj))
    (hb_a : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ ω, Integrable (fun a ↦ b t (X t ω) a) (πHat t (X t ω)))
    (hr_a : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ ω,
      Integrable (fun a ↦ r t (X t ω) a) (πHat t (X t ω))) :
    ((∫ t in Set.Icc (0 : ℝ) (T : ℝ),
        ∫ ω, policyAvgReward r t (X t ω) (πHat t (X t ω)) ∂P_traj) +
        ∫ ω, h (X (T : ℝ) ω) ∂P_traj) - ∫ ω, V 0 (X 0 ω) ∂P_traj =
      ∫ t in Set.Icc (0 : ℝ) (T : ℝ),
        ∫ ω, (∫ a, qValue b σ r V t (X t ω) a ∂(πHat t (X t ω))) ∂P_traj := by
  have hIto := integral_ito_spacetime_eq hB hc hV hSol hH_bi hV0_int hVT_int hGen_prod
  have h_ae : (fun t ↦ ∫ ω, (∫ a, qValue b σ r V t (X t ω) a ∂(πHat t (X t ω))) ∂P_traj) =ᵐ[
      volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))]
      fun t ↦ (∫ ω, (deriv (fun s ↦ V s (X t ω)) t +
          ⟪policyAvgDrift b t (X t ω) (πHat t (X t ω)), gradient (V t) (X t ω)⟫ +
          (2 : ℝ)⁻¹ * (σ t) ^ 2 * ∑ i : Fin d, hessianMatrix (V t) (X t ω) i i) ∂P_traj) +
        (∫ ω, policyAvgReward r t (X t ω) (πHat t (X t ω)) ∂P_traj) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hGen_prod.prod_right_ae,
      hRew_prod.prod_right_ae] with t ht hGt hRt
    rw [← integral_add (by exact hGt)
      (by exact hRt)]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have h_inner : Integrable (fun a ↦ ⟪b t (X t ω) a, gradient (V t) (X t ω)⟫) (πHat t (X t ω)) :=
      ((innerSL ℝ (gradient (V t) (X t ω))).integrable_comp (hb_a t ht ω)).congr
        (ae_of_all _ fun a ↦ by simp only [innerSL_apply_apply, real_inner_comm])
    have hH_int : Integrable (fun a ↦ hamiltonFunction b σ r t (X t ω) a
        (gradient (V t) (X t ω)) (hessianMatrix (V t) (X t ω))) (πHat t (X t ω)) := by
      simp only [hamiltonFunction_apply]
      exact (h_inner.add (integrable_const _)).add (hr_a t ht ω)
    simp only [qValue_apply]
    rw [integral_add (integrable_const _) hH_int, integral_const,
      integral_hamiltonFunction_eq b σ r t (X t ω) (πHat t (X t ω))
        (gradient (V t) (X t ω)) (hessianMatrix (V t) (X t ω)) (hb_a t ht ω) (hr_a t ht ω)]
    simp only [probReal_univ, one_smul]; ring
  rw [integral_congr_ae h_ae,
    integral_add (integrable_prod_left' hGen_prod) (integrable_prod_left' hRew_prod), ← hIto]
  simp only [hTerm]; ring

/-- **Feynman–Kac Policy Evaluation Identity**. -/
theorem policyPerformance_eq_initialValue_of_pde [MeasurableSpace A] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P_traj : Measure Ω) [IsFiniteMeasure P_traj] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P_traj)
    (hc : ∀ r, ∀ᵐ ω ∂P_traj, Continuous (fun s ↦ B r s ω))
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)) (σ : ℝ → ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin d) → Measure A) [∀ t x, IsProbabilityMeasure (π t x)]
    (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (hV : IsSpaceTimeC12 V)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (ρ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℝ≥0)
    (hTerm : ∀ x, V (T : ℝ) x = h x)
    (hPDE : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x, SatisfiesPolicyEvaluationPDE b σ r π V t x)
    (hρ : P_traj.map (X 0) = ρ) (hX0_meas : AEMeasurable (X 0) P_traj)
    (hV0_meas : AEStronglyMeasurable (V 0) ρ)
    (hSol : IsIsotropicSDESolution hB
      (fun u ω ↦ policyAvgDrift b u (X u ω) (π u (X u ω))) σ T X)
    (hH_bi : ∀ j : Fin d, BrownianIntegrable ℱ P_traj
      (fun (s : ℝ≥0) ω ↦ gradient (V (s : ℝ)) (X (s : ℝ) ω) j * σ (s : ℝ)))
    (hV0_int : Integrable (fun ω ↦ V 0 (X 0 ω)) P_traj)
    (hVT_int : Integrable (fun ω ↦ V (T : ℝ) (X (T : ℝ) ω)) P_traj)
    (hGen_prod : Integrable (Function.uncurry fun u ω ↦ deriv (fun s ↦ V s (X u ω)) u +
        ⟪policyAvgDrift b u (X u ω) (π u (X u ω)), gradient (V u) (X u ω)⟫ +
        (2 : ℝ)⁻¹ * (σ u) ^ 2 * ∑ i : Fin d, hessianMatrix (V u) (X u ω) i i)
      ((volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))).prod P_traj))
    (hRew_prod : Integrable (Function.uncurry fun u ω ↦ policyAvgReward r u (X u ω) (π u (X u ω)))
      ((volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))).prod P_traj))
    (hb_a : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ ω, Integrable (fun a ↦ b t (X t ω) a) (π t (X t ω)))
    (hr_a : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ ω,
      Integrable (fun a ↦ r t (X t ω) a) (π t (X t ω))) :
    policyPerformance (V 0) ρ =
      (∫ t in Set.Icc (0 : ℝ) (T : ℝ), ∫ ω, policyAvgReward r t (X t ω) (π t (X t ω)) ∂P_traj) +
        ∫ ω, h (X (T : ℝ) ω) ∂P_traj := by
  have hZero : (∫ t in Set.Icc (0 : ℝ) (T : ℝ),
      ∫ ω, (∫ a, qValue b σ r V t (X t ω) a ∂(π t (X t ω))) ∂P_traj) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ integral_eq_zero_of_ae (ae_of_all _ fun ω ↦
      integral_qValue_eq_zero_of_satisfiesPolicyEvaluationPDE
        (hPDE t ht (X t ω)) (hb_a t ht ω) (hr_a t ht ω))
  rw [policyPerformance_apply, ← hρ, integral_map hX0_meas (by rwa [hρ])]
  linarith [continuousTime_performance_difference P_traj hB hc b σ r h π V hV X T hTerm
    hSol hH_bi hV0_int hVT_int hGen_prod hRew_prod hb_a hr_a, hZero]

end Papers.arxiv_2502_01819
