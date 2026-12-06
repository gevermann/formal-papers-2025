module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "Why Smooth Stability
   Assumptions Fail for ReLU Learning", arXiv:2512.22055 (v1), https://arxiv.org/abs/2512.22055.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22055.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# Nonexistence of a Global Lipschitz Constant for ReLU Gradient Maps

This module formalizes Section 3.2 ("Nonexistence of a global Lipschitz constant for the gradient
map") of Ronald Katende, *Why Smooth Stability Assumptions Fail for ReLU Learning*
(`arXiv:2512.22055v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_22055.hasGradientAt_reluLoss_of_pos` and
  `Papers.arxiv_2512_22055.hasGradientAt_reluLoss_of_neg`: Exact Fréchet gradients of
  $\mathcal{L}$ on the active and inactive open half-spaces.
* `Papers.arxiv_2512_22055.thetaMinus`, `thetaPlus`,
  `grad_diff_quotient_thetaPlus_thetaMinus`,
  `tendsto_norm_gradient_reluLoss_thetaPlus_sub_thetaMinus`,
  and `tendsto_grad_diff_quotient_atTop`: Normal boundary perturbation probes
  $\theta^\pm(\varepsilon) = \theta_0 \pm \varepsilon(x, 1)$, the $O(1)$ gradient jump, and
  divergence of the gradient difference quotient as $\varepsilon \to 0^+$.
* `Papers.arxiv_2512_22055.not_isGloballyGradLipschitzWith_reluLoss`,
  `not_isGloballyGradLipschitzWith_reluLoss_of_ne_zero`,
  `not_exists_isGloballyGradLipschitzWith_reluLoss`,
  `not_exists_lipschitzWith_gradient_reluLoss`,
  `not_lipschitzWith_of_hasGradientAt_reluLoss_off_boundary`,
  `not_differentiableAt_reluLoss_of_mem_activationBoundary`,
  `not_contDiff_two_reluLoss`, and `not_exists_uniform_hessian_bound_reluLoss`: Theorem 1,
  ruling out any global Lipschitz constant for $\nabla \mathcal{L}$
  and any classical globally smooth / uniformly bounded Hessian proxy.
* `Papers.arxiv_2512_22055.lipschitzOnWith_gradient_reluLoss_activeRegion` and
  `lipschitzOnWith_gradient_reluLoss_inactiveRegion`: Local gradient Lipschitzness within each
  fixed activation region.
* `Papers.arxiv_2512_22055.multiNeuronReluModel`, `multiNeuronReluLoss`, `multiNeuronSliceLoss`,
  `not_isGloballyGradLipschitzWith_multiNeuronReluLoss`, `multiNeuronReluLossFull`, and
  `not_isGloballyGradLipschitzWith_multiNeuronReluLossFull`: Width-robust generalization of the
  obstruction along both a single hidden neuron's parameter slice and the full joint parameter
  space $\mathbb{R}^{2m}$ of a width-$m$ two-layer ReLU network (Remark 1; arbitrary-depth and
  arbitrary-width multi-layer extensions are formalized in
  `Papers.arxiv_2512_22055.DeepNetworkObstruction` and
  `Papers.arxiv_2512_22055.DeepNetworkWeightsObstruction`).

## Source correspondence

* Section 3.2 (lines 195–275):
  - Theorem 1: `not_isGloballyGradLipschitzWith_reluLoss`,
    `not_isGloballyGradLipschitzWith_reluLoss_of_ne_zero`,
    `not_exists_isGloballyGradLipschitzWith_reluLoss`,
    `not_exists_lipschitzWith_gradient_reluLoss`,
    `not_lipschitzWith_of_hasGradientAt_reluLoss_off_boundary`,
    `not_differentiableAt_reluLoss_of_mem_activationBoundary`,
    `not_contDiff_two_reluLoss`, `not_exists_uniform_hessian_bound_reluLoss`.
  - Figure 1: `thetaMinus`, `thetaPlus`,
    `tendsto_norm_gradient_reluLoss_thetaPlus_sub_thetaMinus`,
    `grad_diff_quotient_thetaPlus_thetaMinus`, `tendsto_grad_diff_quotient_atTop`.
  - Takeaway (global vs. local, lines 255–256):
    `lipschitzOnWith_gradient_reluLoss_activeRegion`,
    `lipschitzOnWith_gradient_reluLoss_inactiveRegion`.
  - Remark 1 (lines 258–269): `multiNeuronReluModel`,
    `multiNeuronSliceLoss`, `not_isGloballyGradLipschitzWith_multiNeuronSliceLoss`,
    `multiNeuronReluLoss`, `not_isGloballyGradLipschitzWith_multiNeuronReluLoss`,
    `multiNeuronReluLossFull`, `not_isGloballyGradLipschitzWith_multiNeuronReluLossFull`
    (with multi-layer arbitrary-depth/width extensions in `DeepNetworkObstruction` and
    `DeepNetworkWeightsObstruction`).
-/

public section

open Filter InnerProductSpace Metric Real Set
open scoped Gradient NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2512_22055

/-! ### Exact Gradients on the Active and Inactive Half-Spaces -/

/-- Auxiliary scalar quadratic loss $u \mapsto \frac{1}{2}(u - y)^2$ has derivative $u - y$. -/
private theorem hasDerivAt_half_sub_sq (y u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (s - y) ^ 2) (u - y) u := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s - y) 1 u := (hasDerivAt_id u).sub_const y
  have h2 : HasDerivAt (fun s : ℝ ↦ (s - y) * (s - y)) (1 * (u - y) + (u - y) * 1) u :=
    h1.mul h1
  have h3 : HasDerivAt (fun s : ℝ ↦ (s - y) ^ 2) (2 * (u - y)) u := by
    convert h2 using 1
    · ext s; ring
    · ring
  have h4 := h3.const_mul (1 / 2 : ℝ)
  convert h4 using 1
  ring

/-- The active-regime quadratic loss $\theta \mapsto \frac{1}{2}(s(\theta) - y)^2$ has gradient
$(s(\theta) - y)(x, 1)$ at every $\theta \in \mathbb{R}^2$. -/
theorem hasGradientAt_activeQuadLoss (x y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun θ' ↦ (1 / 2 : ℝ) * (preActivation x θ' - y) ^ 2)
      ((preActivation x θ - y) • featureVec x) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf := hasFDerivAt_preActivation x θ
  have hg := hasDerivAt_half_sub_sq y (preActivation x θ)
  have hcomp : HasFDerivAt (fun θ' ↦ (1 / 2 : ℝ) * (preActivation x θ' - y) ^ 2)
      ((preActivation x θ - y) • toDual ℝ (EuclideanSpace ℝ (Fin 2)) (featureVec x)) θ :=
    hg.comp_hasFDerivAt θ hf
  rwa [← map_smul (toDual ℝ (EuclideanSpace ℝ (Fin 2)))] at hcomp

/-- At any active parameter $\theta$ with $s(\theta) = w x + b > 0$, the ReLU loss is Fréchet
differentiable with gradient $\nabla \mathcal{L}(\theta) = (s(\theta) - y)(x, 1)$. -/
theorem hasGradientAt_reluLoss_of_pos {x y : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 < preActivation x θ) :
    HasGradientAt (reluLoss x y) ((preActivation x θ - y) • featureVec x) θ := by
  have h_eq : reluLoss x y =ᶠ[𝓝 θ] fun θ' ↦ (1 / 2 : ℝ) * (preActivation x θ' - y) ^ 2 := by
    filter_upwards [(isOpen_activeRegion x).mem_nhds (mem_activeRegion_iff.mpr hθ)] with θ' hθ'
    exact reluLoss_of_mem_activeRegion hθ'
  exact (hasGradientAt_activeQuadLoss x y θ).congr_of_eventuallyEq h_eq

/-- Formula for the gradient of `reluLoss` on the active open half-space $\{s(\theta) > 0\}$. -/
theorem gradient_reluLoss_of_pos {x y : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 < preActivation x θ) :
    gradient (reluLoss x y) θ = (preActivation x θ - y) • featureVec x :=
  (hasGradientAt_reluLoss_of_pos hθ).gradient

/-- At any inactive parameter $\theta$ with $s(\theta) = w x + b < 0$, the ReLU loss is locally
constant and therefore has zero gradient $\nabla \mathcal{L}(\theta) = (0, 0)$. -/
theorem hasGradientAt_reluLoss_of_neg {x y : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : preActivation x θ < 0) :
    HasGradientAt (reluLoss x y) 0 θ := by
  have h_eq : reluLoss x y =ᶠ[𝓝 θ] fun _ ↦ (1 / 2 : ℝ) * y ^ 2 := by
    filter_upwards [(isOpen_inactiveRegion x).mem_nhds (mem_inactiveRegion_iff.mpr hθ)] with θ' hθ'
    exact reluLoss_of_mem_inactiveRegion hθ'
  exact (hasGradientAt_const θ ((1 / 2 : ℝ) * y ^ 2)).congr_of_eventuallyEq h_eq

/-- Formula for the gradient of `reluLoss` on the inactive open half-space $\{s(\theta) < 0\}$. -/
theorem gradient_reluLoss_of_neg {x y : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : preActivation x θ < 0) :
    gradient (reluLoss x y) θ = 0 :=
  (hasGradientAt_reluLoss_of_neg hθ).gradient

/-! ### Normal Boundary Perturbation Probes and Figure 1 -/

/-- Inactive-side normal boundary perturbation
$\theta^-(\varepsilon) = \theta_0 - \varepsilon (x, 1)$. -/
def thetaMinus (x : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  θ₀ - ε • featureVec x

/-- Unfolding lemma for `thetaMinus`. -/
theorem thetaMinus_def (x : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    thetaMinus x θ₀ ε = θ₀ - ε • featureVec x := by rfl

/-- Active-side normal boundary perturbation
$\theta^+(\varepsilon) = \theta_0 + \varepsilon (x, 1)$. -/
def thetaPlus (x : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  θ₀ + ε • featureVec x

/-- Unfolding lemma for `thetaPlus`. -/
theorem thetaPlus_def (x : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    thetaPlus x θ₀ ε = θ₀ + ε • featureVec x := by rfl

/-- Pre-activation of $\theta^-(\varepsilon)$ when $s(\theta_0) = 0$:
$s(\theta^-(\varepsilon)) = -\varepsilon \|(x, 1)\|^2$. -/
theorem preActivation_thetaMinus {x : ℝ} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : preActivation x θ₀ = 0) (ε : ℝ) :
    preActivation x (thetaMinus x θ₀ ε) = -ε * ‖featureVec x‖ ^ 2 := by
  rw [thetaMinus_def, preActivation_sub, preActivation_smul, preActivation_featureVec, hθ₀,
    zero_sub, neg_mul]

/-- Pre-activation of $\theta^+(\varepsilon)$ when $s(\theta_0) = 0$:
$s(\theta^+(\varepsilon)) = \varepsilon \|(x, 1)\|^2$. -/
theorem preActivation_thetaPlus {x : ℝ} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : preActivation x θ₀ = 0) (ε : ℝ) :
    preActivation x (thetaPlus x θ₀ ε) = ε * ‖featureVec x‖ ^ 2 := by
  rw [thetaPlus_def, preActivation_add, preActivation_smul, preActivation_featureVec, hθ₀,
    zero_add]

/-- For $\varepsilon > 0$ and $s(\theta_0) = 0$, $s(\theta^-(\varepsilon)) < 0$. -/
theorem preActivation_thetaMinus_neg {x : ℝ} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : preActivation x θ₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    preActivation x (thetaMinus x θ₀ ε) < 0 := by
  rw [preActivation_thetaMinus hθ₀]
  have hnorm := norm_featureVec_sq_pos x
  nlinarith

/-- For $\varepsilon > 0$ and $s(\theta_0) = 0$, $s(\theta^+(\varepsilon)) > 0$. -/
theorem preActivation_thetaPlus_pos {x : ℝ} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : preActivation x θ₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    0 < preActivation x (thetaPlus x θ₀ ε) := by
  rw [preActivation_thetaPlus hθ₀]
  exact mul_pos hε (norm_featureVec_sq_pos x)

/-- For $\varepsilon > 0$ and $\theta_0 \in \mathrm{activationBoundary}(x)$,
$\theta^-(\varepsilon) \in \mathrm{inactiveRegion}(x)$. -/
theorem thetaMinus_mem_inactiveRegion {x : ℝ} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : θ₀ ∈ activationBoundary x) {ε : ℝ} (hε : 0 < ε) :
    thetaMinus x θ₀ ε ∈ inactiveRegion x :=
  mem_inactiveRegion_iff.mpr (preActivation_thetaMinus_neg (mem_activationBoundary_iff.mp hθ₀) hε)

/-- For $\varepsilon > 0$ and $\theta_0 \in \mathrm{activationBoundary}(x)$,
$\theta^+(\varepsilon) \in \mathrm{activeRegion}(x)$. -/
theorem thetaPlus_mem_activeRegion {x : ℝ} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : θ₀ ∈ activationBoundary x) {ε : ℝ} (hε : 0 < ε) :
    thetaPlus x θ₀ ε ∈ activeRegion x :=
  mem_activeRegion_iff.mpr (preActivation_thetaPlus_pos (mem_activationBoundary_iff.mp hθ₀) hε)

/-- For $\varepsilon > 0$ and $s(\theta_0) = 0$, $\nabla \mathcal{L}(\theta^-(\varepsilon)) = 0$. -/
theorem gradient_reluLoss_thetaMinus {x y : ℝ} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : preActivation x θ₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    gradient (reluLoss x y) (thetaMinus x θ₀ ε) = 0 :=
  gradient_reluLoss_of_neg (preActivation_thetaMinus_neg hθ₀ hε)

/-- For $\varepsilon > 0$ and $s(\theta_0) = 0$,
$\nabla \mathcal{L}(\theta^+(\varepsilon)) = (\varepsilon \|(x, 1)\|^2 - y)(x, 1)$. -/
theorem gradient_reluLoss_thetaPlus {x y : ℝ} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : preActivation x θ₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    gradient (reluLoss x y) (thetaPlus x θ₀ ε) =
      (ε * ‖featureVec x‖ ^ 2 - y) • featureVec x := by
  rw [gradient_reluLoss_of_pos (preActivation_thetaPlus_pos hθ₀ hε),
    preActivation_thetaPlus hθ₀]

/-- Norm of the gradient jump between $\theta^+(\varepsilon)$ and $\theta^-(\varepsilon)$:
$\|\nabla \mathcal{L}(\theta^+(\varepsilon)) - \nabla \mathcal{L}(\theta^-(\varepsilon))\|
= |\varepsilon \|(x, 1)\|^2 - y| \, \|(x, 1)\|$. -/
theorem norm_gradient_reluLoss_thetaPlus_sub_thetaMinus {x y : ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : preActivation x θ₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    ‖gradient (reluLoss x y) (thetaPlus x θ₀ ε) -
      gradient (reluLoss x y) (thetaMinus x θ₀ ε)‖ =
      |ε * ‖featureVec x‖ ^ 2 - y| * ‖featureVec x‖ := by
  rw [gradient_reluLoss_thetaPlus hθ₀ hε, gradient_reluLoss_thetaMinus hθ₀ hε, sub_zero,
    norm_smul, Real.norm_eq_abs]

/-- Displacement vector between the two boundary probes:
$\theta^+(\varepsilon) - \theta^-(\varepsilon) = 2 \varepsilon (x, 1)$. -/
theorem thetaPlus_sub_thetaMinus (x : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    thetaPlus x θ₀ ε - thetaMinus x θ₀ ε = (2 * ε) • featureVec x := by
  ext i
  simp only [thetaPlus, thetaMinus, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- Euclidean distance between the boundary probes for $\varepsilon > 0$:
$\|\theta^+(\varepsilon) - \theta^-(\varepsilon)\| = 2 \varepsilon \|(x, 1)\|$. -/
theorem norm_thetaPlus_sub_thetaMinus (x : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2))
    {ε : ℝ} (hε : 0 < ε) :
    ‖thetaPlus x θ₀ ε - thetaMinus x θ₀ ε‖ = 2 * ε * ‖featureVec x‖ := by
  rw [thetaPlus_sub_thetaMinus, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < 2 * ε)]

/-- Exact identity for the gradient difference quotient across the activation boundary:
$\frac{\|\nabla \mathcal{L}(\theta^+(\varepsilon)) - \nabla \mathcal{L}(\theta^-(\varepsilon))\|}
{\|\theta^+(\varepsilon) - \theta^-(\varepsilon)\|}
= \frac{|\varepsilon \|(x, 1)\|^2 - y|}{2 \varepsilon}$. -/
theorem grad_diff_quotient_thetaPlus_thetaMinus {x y : ℝ} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : preActivation x θ₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    ‖gradient (reluLoss x y) (thetaPlus x θ₀ ε) -
      gradient (reluLoss x y) (thetaMinus x θ₀ ε)‖ /
      ‖thetaPlus x θ₀ ε - thetaMinus x θ₀ ε‖ =
      |ε * ‖featureVec x‖ ^ 2 - y| / (2 * ε) := by
  rw [norm_gradient_reluLoss_thetaPlus_sub_thetaMinus hθ₀ hε,
    norm_thetaPlus_sub_thetaMinus x θ₀ hε,
    mul_div_mul_right _ _ (norm_featureVec_ne_zero x)]

/-- As $\varepsilon \to 0^+$, the gradient jump
$\|\nabla \mathcal{L}(\theta^+(\varepsilon)) - \nabla \mathcal{L}(\theta^-(\varepsilon))\|$
converges to the nonzero $O(1)$ quantity $|y| \|(x, 1)\|$ when $y \neq 0$. -/
theorem tendsto_norm_gradient_reluLoss_thetaPlus_sub_thetaMinus {x y : ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : preActivation x θ₀ = 0) :
    Tendsto (fun ε : ℝ ↦
      ‖gradient (reluLoss x y) (thetaPlus x θ₀ ε) -
        gradient (reluLoss x y) (thetaMinus x θ₀ ε)‖)
      (𝓝[>] 0) (𝓝 (|y| * ‖featureVec x‖)) := by
  have h_cont : Continuous fun ε : ℝ ↦ |ε * ‖featureVec x‖ ^ 2 - y| * ‖featureVec x‖ := by
    fun_prop
  have h_lim : Tendsto (fun ε : ℝ ↦ |ε * ‖featureVec x‖ ^ 2 - y| * ‖featureVec x‖)
      (𝓝[>] 0) (𝓝 (|y| * ‖featureVec x‖)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ |ε * ‖featureVec x‖ ^ 2 - y| * ‖featureVec x‖)
        (𝓝[>] (0 : ℝ)) (𝓝 (|0 * ‖featureVec x‖ ^ 2 - y| * ‖featureVec x‖)) :=
      h_cont.continuousWithinAt.tendsto
    simpa using h0
  refine h_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (norm_gradient_reluLoss_thetaPlus_sub_thetaMinus hθ₀ hε).symm

/-- Helper lemma: for $a \in \mathbb{R}$ and $y \neq 0$, the ratio
$|a \varepsilon - y| / (2 \varepsilon)$ diverges to $+\infty$ as $\varepsilon \to 0^+$. -/
private theorem tendsto_abs_mul_sub_div_two_atTop (a : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun ε : ℝ ↦ |ε * a - y| / (2 * ε)) (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hy_pos : 0 < |y| := abs_pos.mpr hy
  have h_cont : ContinuousAt (fun ε : ℝ ↦ |ε * a - y|) 0 := by fun_prop
  have h_ev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |y| / 2 ≤ |ε * a - y| := by
    have h_nhds : {v : ℝ | |y| / 2 < v} ∈ 𝓝 |0 * a - y| := by
      simp only [zero_mul, zero_sub, abs_neg]
      exact isOpen_Ioi.mem_nhds (half_lt_self hy_pos)
    filter_upwards [nhdsWithin_le_nhds (h_cont h_nhds)] with ε hε
    exact le_of_lt hε
  let δ : ℝ := |y| / (4 * (max B 1))
  have hδ_pos : 0 < δ := by positivity
  have h_ev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ δ := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (by linarith : (-1 : ℝ) < 0) hδ_pos] with ε hε _
    exact hε.2.le
  filter_upwards [self_mem_nhdsWithin, h_ev1, h_ev2] with ε hε h1 h2
  have hε_pos : 0 < ε := hε
  have h2ε_pos : 0 < 2 * ε := by linarith
  have hmax_pos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have h_bound : max B 1 ≤ (|y| / 2) / (2 * ε) := by
    rw [le_div_iff₀ h2ε_pos]
    have h_mul : max B 1 * (2 * ε) ≤ max B 1 * (2 * δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hmax_pos.le
    have h_eq : max B 1 * (2 * δ) = |y| / 2 := by
      dsimp [δ]
      have hne : max B 1 ≠ 0 := hmax_pos.ne'
      field_simp [hne]
      ring
    linarith
  have h_div : (|y| / 2) / (2 * ε) ≤ |ε * a - y| / (2 * ε) :=
    div_le_div_of_nonneg_right h1 h2ε_pos.le
  exact (le_max_left B 1).trans (h_bound.trans h_div)

/-- As $\varepsilon \to 0^+$, the gradient difference quotient across any activation boundary point
$\theta_0$ diverges to $+\infty$ whenever $y \neq 0$. -/
theorem tendsto_grad_diff_quotient_atTop {x y : ℝ} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : preActivation x θ₀ = 0) (hy : y ≠ 0) :
    Tendsto (fun ε : ℝ ↦
      ‖gradient (reluLoss x y) (thetaPlus x θ₀ ε) -
        gradient (reluLoss x y) (thetaMinus x θ₀ ε)‖ /
      ‖thetaPlus x θ₀ ε - thetaMinus x θ₀ ε‖)
      (𝓝[>] 0) atTop := by
  refine (tendsto_abs_mul_sub_div_two_atTop (‖featureVec x‖ ^ 2) hy).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (grad_diff_quotient_thetaPlus_thetaMinus hθ₀ hε).symm

/-! ### Theorem 1: Failure of Global $L$-Smoothness and Classical Bounded-Hessian Proxies -/

/-- **Failure of global $L$-smoothness for ReLU parameterizations**: for any input
$x \in \mathbb{R}$, any nonzero target $y \neq 0$, and any real constant $L \in \mathbb{R}$,
the one-neuron ReLU loss $\mathcal{L}(\theta) = \frac{1}{2}(\sigma(w x + b) - y)^2$ is not
globally $L$-smooth on $\mathbb{R}^2$. -/
theorem not_isGloballyGradLipschitzWith_reluLoss {x y : ℝ} (hy : y ≠ 0) (L : ℝ) :
    ¬ IsGloballyGradLipschitzWith L (reluLoss x y) := by
  intro hL
  have hθ₀ : preActivation x 0 = 0 := preActivation_zero x
  have h_div := tendsto_grad_diff_quotient_atTop hθ₀ hy
  rw [Filter.tendsto_atTop] at h_div
  have h_ev := h_div (L + 1)
  have h_ratio_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖gradient (reluLoss x y) (thetaPlus x 0 ε) -
        gradient (reluLoss x y) (thetaMinus x 0 ε)‖ /
      ‖thetaPlus x 0 ε - thetaMinus x 0 ε‖ ≤ L := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    have h_dist_pos : 0 < ‖thetaPlus x 0 ε - thetaMinus x 0 ε‖ := by
      rw [norm_thetaPlus_sub_thetaMinus x 0 hε_pos]
      exact mul_pos (by linarith) (norm_featureVec_pos x)
    rw [div_le_iff₀ h_dist_pos]
    exact isGloballyGradLipschitzWith_iff.mp hL (thetaPlus x 0 ε) (thetaMinus x 0 ε)
  rcases (h_ev.and h_ratio_le).exists with ⟨ε, h1, h2⟩
  linarith

/-- Weight-coordinate gradient difference quotient across any boundary point $\theta_0$:
for $\varepsilon > 0$, the first coordinate (partial derivative with respect to $w$) of
$\nabla \mathcal{L}(\theta^+(\varepsilon)) - \nabla \mathcal{L}(\theta^-(\varepsilon))$
divided by $\|\theta^+(\varepsilon) - \theta^-(\varepsilon)\|$ equals
$\frac{|\varepsilon \|(x, 1)\|^2 - y| \, |x|}{2 \varepsilon \|(x, 1)\|}$. -/
theorem weight_grad_diff_quotient_thetaPlus_thetaMinus {x y : ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : preActivation x θ₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    |(gradient (reluLoss x y) (thetaPlus x θ₀ ε) -
      gradient (reluLoss x y) (thetaMinus x θ₀ ε)) 0| /
      ‖thetaPlus x θ₀ ε - thetaMinus x θ₀ ε‖ =
      (|ε * ‖featureVec x‖ ^ 2 - y| / (2 * ε)) * (|x| / ‖featureVec x‖) := by
  rw [gradient_reluLoss_thetaPlus hθ₀ hε, gradient_reluLoss_thetaMinus hθ₀ hε, sub_zero,
    norm_thetaPlus_sub_thetaMinus x θ₀ hε]
  have h0 : ((ε * ‖featureVec x‖ ^ 2 - y) • featureVec x) 0 =
      (ε * ‖featureVec x‖ ^ 2 - y) * x := by
    simp [featureVec_zero]
  rw [h0, abs_mul]
  ring

/-- When $x \neq 0$ and $y \neq 0$, even the weight partial derivative
$\theta \mapsto (\nabla \mathcal{L}(\theta))_w$ has a difference quotient across the activation
boundary that diverges to $+\infty$ as $\varepsilon \to 0^+$. -/
theorem tendsto_weight_grad_diff_quotient_atTop {x y : ℝ} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : preActivation x θ₀ = 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    Tendsto (fun ε : ℝ ↦
      |(gradient (reluLoss x y) (thetaPlus x θ₀ ε) -
        gradient (reluLoss x y) (thetaMinus x θ₀ ε)) 0| /
      ‖thetaPlus x θ₀ ε - thetaMinus x θ₀ ε‖)
      (𝓝[>] 0) atTop := by
  have hc_pos : 0 < |x| / ‖featureVec x‖ :=
    div_pos (abs_pos.mpr hx) (norm_featureVec_pos x)
  have h_tendsto :=
    (tendsto_abs_mul_sub_div_two_atTop (‖featureVec x‖ ^ 2) hy).atTop_mul_const hc_pos
  refine h_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (weight_grad_diff_quotient_thetaPlus_thetaMinus hθ₀ hε).symm

/-- When $x \neq 0$ and $y \neq 0$, the weight-coordinate gradient map
$\theta \mapsto (\nabla \mathcal{L}(\theta))_0 = \frac{\partial \mathcal{L}}{\partial w}(\theta)$
is not globally Lipschitz on $\mathbb{R}^2$. -/
theorem not_exists_lipschitzWith_weight_gradient_reluLoss {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ¬ ∃ K : ℝ≥0, LipschitzWith K (fun θ ↦ gradient (reluLoss x y) θ 0) := by
  rintro ⟨K, hK⟩
  let θ₀ : EuclideanSpace ℝ (Fin 2) := param2D (-1 / x) 1
  have hθ₀ : preActivation x θ₀ = 0 :=
    mem_activationBoundary_iff.mp (param2D_neg_div_mem_activationBoundary hx 1)
  have h_div := tendsto_weight_grad_diff_quotient_atTop hθ₀ hx hy
  rw [Filter.tendsto_atTop] at h_div
  have h_ev := h_div ((K : ℝ) + 1)
  have h_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |(gradient (reluLoss x y) (thetaPlus x θ₀ ε) -
        gradient (reluLoss x y) (thetaMinus x θ₀ ε)) 0| /
      ‖thetaPlus x θ₀ ε - thetaMinus x θ₀ ε‖ ≤ (K : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    have h_dist_pos : 0 < ‖thetaPlus x θ₀ ε - thetaMinus x θ₀ ε‖ := by
      rw [norm_thetaPlus_sub_thetaMinus x θ₀ hε_pos]
      exact mul_pos (by linarith) (norm_featureVec_pos x)
    rw [div_le_iff₀ h_dist_pos]
    have hlip := hK.dist_le_mul (thetaPlus x θ₀ ε) (thetaMinus x θ₀ ε)
    simpa [Real.dist_eq, dist_eq_norm] using hlip
  rcases (h_ev.and h_le).exists with ⟨ε, h1, h2⟩
  linarith

/-- Nonexistence of any finite global Lipschitz constant $L$ for $\nabla \mathcal{L}$ under the
hypotheses $x \neq 0$ and $y \neq 0$, witnessed at the non-degenerate boundary point
$\theta_0 = (-1/x, 1)$ via the weight-coordinate gradient jump. -/
theorem not_isGloballyGradLipschitzWith_reluLoss_of_ne_zero {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (L : ℝ) :
    ¬ IsGloballyGradLipschitzWith L (reluLoss x y) := by
  intro hL
  let θ₀ : EuclideanSpace ℝ (Fin 2) := param2D (-1 / x) 1
  have hθ₀ : preActivation x θ₀ = 0 :=
    mem_activationBoundary_iff.mp (param2D_neg_div_mem_activationBoundary hx 1)
  have h_div := tendsto_weight_grad_diff_quotient_atTop hθ₀ hx hy
  rw [Filter.tendsto_atTop] at h_div
  have h_ev := h_div (L + 1)
  have h_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |(gradient (reluLoss x y) (thetaPlus x θ₀ ε) -
        gradient (reluLoss x y) (thetaMinus x θ₀ ε)) 0| /
      ‖thetaPlus x θ₀ ε - thetaMinus x θ₀ ε‖ ≤ L := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    have h_dist_pos : 0 < ‖thetaPlus x θ₀ ε - thetaMinus x θ₀ ε‖ := by
      rw [norm_thetaPlus_sub_thetaMinus x θ₀ hε_pos]
      exact mul_pos (by linarith) (norm_featureVec_pos x)
    rw [div_le_iff₀ h_dist_pos]
    have h_coord :
        |(gradient (reluLoss x y) (thetaPlus x θ₀ ε) -
          gradient (reluLoss x y) (thetaMinus x θ₀ ε)) 0| ≤
        ‖gradient (reluLoss x y) (thetaPlus x θ₀ ε) -
          gradient (reluLoss x y) (thetaMinus x θ₀ ε)‖ := by
      simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (gradient (reluLoss x y) (thetaPlus x θ₀ ε) -
          gradient (reluLoss x y) (thetaMinus x θ₀ ε)) 0)
    exact h_coord.trans
      (isGloballyGradLipschitzWith_iff.mp hL (thetaPlus x θ₀ ε) (thetaMinus x θ₀ ε))
  rcases (h_ev.and h_le).exists with ⟨ε, h1, h2⟩
  linarith

/-- There exists no finite $L \in \mathbb{R}$ for which `reluLoss x y` is globally $L$-smooth
when $y \neq 0$. -/
theorem not_exists_isGloballyGradLipschitzWith_reluLoss {x y : ℝ} (hy : y ≠ 0) :
    ¬ ∃ L : ℝ, IsGloballyGradLipschitzWith L (reluLoss x y) := by
  rintro ⟨L, hL⟩
  exact not_isGloballyGradLipschitzWith_reluLoss hy L hL

/-- The parameter-to-gradient map $\theta \mapsto \nabla \mathcal{L}(\theta)$ is not globally
Lipschitz for any Lipschitz constant $K \in \mathbb{R}_{\ge 0}$ when $y \neq 0$. -/
theorem not_exists_lipschitzWith_gradient_reluLoss {x y : ℝ} (hy : y ≠ 0) :
    ¬ ∃ K : ℝ≥0, LipschitzWith K (gradient (reluLoss x y)) := by
  rintro ⟨K, hK⟩
  exact not_isGloballyGradLipschitzWith_reluLoss hy (K : ℝ)
    ((isGloballyGradLipschitzWith_iff_lipschitzWith K (reluLoss x y)).mpr hK)

/-- Selection-independent failure of global gradient Lipschitzness: any vector field
$g : \mathbb{R}^2 \to \mathbb{R}^2$ that agrees with the Fréchet gradient of `reluLoss x y` on the
dense open union of the active and inactive half-spaces (regardless of its value on the measure-zero
activation boundary $\{w x + b = 0\}$) cannot be globally Lipschitz on $\mathbb{R}^2$. -/
theorem not_lipschitzWith_of_hasGradientAt_reluLoss_off_boundary {x y : ℝ} (hy : y ≠ 0)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hg_pos : ∀ θ ∈ activeRegion x, HasGradientAt (reluLoss x y) (g θ) θ)
    (hg_neg : ∀ θ ∈ inactiveRegion x, HasGradientAt (reluLoss x y) (g θ) θ)
    (K : ℝ≥0) : ¬ LipschitzWith K g := by
  intro hK
  have hθ₀ : preActivation x 0 = 0 := preActivation_zero x
  have h_div := tendsto_grad_diff_quotient_atTop hθ₀ hy
  rw [Filter.tendsto_atTop] at h_div
  have h_ev := h_div ((K : ℝ) + 1)
  have h_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖gradient (reluLoss x y) (thetaPlus x 0 ε) -
        gradient (reluLoss x y) (thetaMinus x 0 ε)‖ /
      ‖thetaPlus x 0 ε - thetaMinus x 0 ε‖ ≤ (K : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    have h_plus_mem : thetaPlus x 0 ε ∈ activeRegion x :=
      mem_activeRegion_iff.mpr (preActivation_thetaPlus_pos hθ₀ hε_pos)
    have h_minus_mem : thetaMinus x 0 ε ∈ inactiveRegion x :=
      mem_inactiveRegion_iff.mpr (preActivation_thetaMinus_neg hθ₀ hε_pos)
    have hg_plus : g (thetaPlus x 0 ε) = gradient (reluLoss x y) (thetaPlus x 0 ε) :=
      ((hg_pos _ h_plus_mem).gradient).symm
    have hg_minus : g (thetaMinus x 0 ε) = gradient (reluLoss x y) (thetaMinus x 0 ε) :=
      ((hg_neg _ h_minus_mem).gradient).symm
    have h_dist_pos : 0 < ‖thetaPlus x 0 ε - thetaMinus x 0 ε‖ := by
      rw [norm_thetaPlus_sub_thetaMinus x 0 hε_pos]
      exact mul_pos (by linarith) (norm_featureVec_pos x)
    rw [div_le_iff₀ h_dist_pos, ← hg_plus, ← hg_minus]
    simpa [dist_eq_norm] using hK.dist_le_mul (thetaPlus x 0 ε) (thetaMinus x 0 ε)
  rcases (h_ev.and h_le).exists with ⟨ε, h1, h2⟩
  linarith

/-- For $y \neq 0$, the ReLU loss $\mathcal{L}$ is not Fréchet differentiable at any point
$\theta_0$ on the activation boundary $\{w x + b = 0\}$. -/
theorem not_differentiableAt_reluLoss_of_mem_activationBoundary {x y : ℝ} (hy : y ≠ 0)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : θ₀ ∈ activationBoundary x) :
    ¬ DifferentiableAt ℝ (reluLoss x y) θ₀ := by
  intro hdiff
  let c : ℝ := ‖featureVec x‖ ^ 2
  have hc_pos : 0 < c := norm_featureVec_sq_pos x
  have h_ray : DifferentiableAt ℝ (fun t : ℝ ↦ reluLoss x y (θ₀ + t • featureVec x)) 0 := by
    have h_aff : HasDerivAt (fun t : ℝ ↦ θ₀ + t • featureVec x) (featureVec x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (featureVec x)).const_add θ₀
    have h_at : DifferentiableAt ℝ (reluLoss x y) (θ₀ + (0 : ℝ) • featureVec x) := by
      simpa using hdiff
    exact (h_at.hasFDerivAt.comp_hasDerivAt 0 h_aff).differentiableAt
  have h_right :
      HasDerivWithinAt (fun t : ℝ ↦ reluLoss x y (θ₀ + t • featureVec x)) (-y * c) (Ici 0) 0 := by
    have h_quad : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t * c - y) ^ 2) (-y * c) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * c) c 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
      have h2 := (hasDerivAt_half_sub_sq y (0 * c)).comp 0 h1
      simpa [Function.comp_def, zero_mul, zero_sub, neg_mul] using h2
    refine h_quad.hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
    · have hs : preActivation x (θ₀ + t • featureVec x) = t * c :=
        preActivation_thetaPlus (mem_activationBoundary_iff.mp hθ₀) t
      have hrel : relu (t * c) = t * c := Real.relu_of_nonneg (mul_nonneg ht hc_pos.le)
      rw [reluLoss_def, oneNeuronModel_def, hs, hrel]
    · rw [zero_smul, add_zero, reluLoss_of_mem_activationBoundary hθ₀]
      ring
  have h_left :
      HasDerivWithinAt (fun t : ℝ ↦ reluLoss x y (θ₀ + t • featureVec x)) 0 (Iic 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) ((1 / 2 : ℝ) * y ^ 2)).congr (fun t ht ↦ ?_) ?_
    · have hs : preActivation x (θ₀ + t • featureVec x) = t * c :=
        preActivation_thetaPlus (mem_activationBoundary_iff.mp hθ₀) t
      have hrel : relu (t * c) = 0 :=
        Real.relu_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ht hc_pos.le)
      rw [reluLoss_def, oneNeuronModel_def, hs, hrel]
      ring
    · rw [zero_smul, add_zero, reluLoss_of_mem_activationBoundary hθ₀]
  have hd_right : deriv (fun t : ℝ ↦ reluLoss x y (θ₀ + t • featureVec x)) 0 = -y * c := by
    have h1 := (h_ray.hasDerivAt.hasDerivWithinAt (s := Ici 0)).derivWithin
      (uniqueDiffWithinAt_Ici 0)
    have h2 := h_right.derivWithin (uniqueDiffWithinAt_Ici 0)
    exact h1.symm.trans h2
  have hd_left : deriv (fun t : ℝ ↦ reluLoss x y (θ₀ + t • featureVec x)) 0 = 0 := by
    have h1 := (h_ray.hasDerivAt.hasDerivWithinAt (s := Iic 0)).derivWithin
      (uniqueDiffWithinAt_Iic 0)
    have h2 := h_left.derivWithin (uniqueDiffWithinAt_Iic 0)
    exact h1.symm.trans h2
  have h_eq : -y * c = 0 := hd_right.symm.trans hd_left
  rcases mul_eq_zero.mp h_eq with hy' | hc'
  · exact hy (neg_eq_zero.mp hy')
  · exact hc_pos.ne' hc'

/-- For $y \neq 0$, the ReLU loss $\mathcal{L}$ is not globally $C^2$ on $\mathbb{R}^2$. -/
theorem not_contDiff_two_reluLoss {x y : ℝ} (hy : y ≠ 0) :
    ¬ ContDiff ℝ 2 (reluLoss x y) := by
  intro hC2
  exact not_differentiableAt_reluLoss_of_mem_activationBoundary hy
    (zero_mem_activationBoundary x) ((hC2.differentiable (by norm_num)) 0)

/-- Failure of any classical globally bounded-Hessian proxy (Theorem 1): when $y \neq 0$, there
exists no everywhere-differentiable vector field $g : \mathbb{R}^2 \to \mathbb{R}^2$ agreeing with
$\nabla \mathcal{L}$ off the activation boundary and having a uniformly bounded Fréchet derivative
$\sup_\theta \|D g(\theta)\| \le L$. -/
theorem not_exists_uniform_hessian_bound_reluLoss {x y : ℝ} (hy : y ≠ 0) :
    ¬ ∃ (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (L : ℝ),
        (∀ θ ∈ activeRegion x, HasGradientAt (reluLoss x y) (g θ) θ) ∧
        (∀ θ ∈ inactiveRegion x, HasGradientAt (reluLoss x y) (g θ) θ) ∧
        Differentiable ℝ g ∧
        ∀ θ : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ g θ‖ ≤ L := by
  rintro ⟨g, L, hg_pos, hg_neg, hg_diff, hL⟩
  let K : ℝ≥0 := (max L 0).toNNReal
  have hK_lip : LipschitzWith K g := by
    rw [← lipschitzOnWith_univ]
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (fun θ _ ↦ hg_diff θ)
      (fun θ _ ↦ ?_) convex_univ
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right L 0)]
    exact (hL θ).trans (le_max_left L 0)
  exact not_lipschitzWith_of_hasGradientAt_reluLoss_off_boundary hy g hg_pos hg_neg K hK_lip

/-! ### Takeaway: Global vs. Local Smoothness on Fixed Activation Regions -/

/-- Local gradient Lipschitzness on the active half-space: restricted to `activeRegion x`,
the gradient map $\theta \mapsto \nabla \mathcal{L}(\theta)$ is Lipschitz with constant
$\|(x, 1)\|^2 = x^2 + 1$. -/
theorem lipschitzOnWith_gradient_reluLoss_activeRegion (x y : ℝ) :
    LipschitzOnWith (‖featureVec x‖₊ ^ 2) (gradient (reluLoss x y)) (activeRegion x) := by
  refine LipschitzOnWith.of_dist_le_mul fun θ hθ θ' hθ' ↦ ?_
  simp only [dist_eq_norm, NNReal.coe_pow, coe_nnNorm]
  rw [gradient_reluLoss_of_pos (mem_activeRegion_iff.mp hθ),
    gradient_reluLoss_of_pos (mem_activeRegion_iff.mp hθ'), ← sub_smul,
    sub_sub_sub_cancel_right, ← preActivation_sub, norm_smul, Real.norm_eq_abs,
    preActivation_eq_inner]
  have hcs : |⟪θ - θ', featureVec x⟫| ≤ ‖θ - θ'‖ * ‖featureVec x‖ :=
    abs_real_inner_le_norm (θ - θ') (featureVec x)
  calc
    |⟪θ - θ', featureVec x⟫| * ‖featureVec x‖
      ≤ (‖θ - θ'‖ * ‖featureVec x‖) * ‖featureVec x‖ :=
        mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
    _ = ‖featureVec x‖ ^ 2 * ‖θ - θ'‖ := by ring

/-- Local gradient Lipschitzness on the inactive half-space: restricted to `inactiveRegion x`,
the gradient map $\theta \mapsto \nabla \mathcal{L}(\theta)$ vanishes identically and is
$0$-Lipschitz. -/
theorem lipschitzOnWith_gradient_reluLoss_inactiveRegion (x y : ℝ) :
    LipschitzOnWith 0 (gradient (reluLoss x y)) (inactiveRegion x) := by
  refine LipschitzOnWith.of_dist_le_mul fun θ hθ θ' hθ' ↦ ?_
  simp [dist_eq_norm, gradient_reluLoss_of_neg (mem_inactiveRegion_iff.mp hθ),
    gradient_reluLoss_of_neg (mem_inactiveRegion_iff.mp hθ')]

/-! ### Remark 1: Width-Robust Generalization to Multi-Neuron Networks -/

/-- Scalar output of a width-$m$ two-layer ReLU network
$f(x; \Theta) = \sum_{j=0}^{m-1} v_j \sigma(w_j x + b_j)$ with output weights $v \in \mathbb{R}^m$
and hidden neuron parameter pairs $\Theta_j = (w_j, b_j) \in \mathbb{R}^2$. -/
def multiNeuronReluModel {m : ℕ} (v : Fin m → ℝ) (x : ℝ)
    (Θ : Fin m → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j, v j * oneNeuronModel x (Θ j)

/-- Unfolding lemma for `multiNeuronReluModel`. -/
theorem multiNeuronReluModel_def {m : ℕ} (v : Fin m → ℝ) (x : ℝ)
    (Θ : Fin m → EuclideanSpace ℝ (Fin 2)) :
    multiNeuronReluModel v x Θ = ∑ j, v j * oneNeuronModel x (Θ j) := by rfl

/-- Full squared-error loss of a width-$m$ two-layer ReLU network:
$\mathcal{L}(\Theta) = \frac{1}{2}(f(x; \Theta) - y)^2$. -/
noncomputable def multiNeuronReluLoss {m : ℕ} (v : Fin m → ℝ) (x y : ℝ)
    (Θ : Fin m → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (multiNeuronReluModel v x Θ - y) ^ 2

/-- Unfolding lemma for `multiNeuronReluLoss`. -/
theorem multiNeuronReluLoss_def {m : ℕ} (v : Fin m → ℝ) (x y : ℝ)
    (Θ : Fin m → EuclideanSpace ℝ (Fin 2)) :
    multiNeuronReluLoss v x y Θ = (1 / 2 : ℝ) * (multiNeuronReluModel v x Θ - y) ^ 2 := by rfl

/-- Squared-error loss of a multi-neuron ReLU network along the $i$-th hidden neuron's parameter
slice $\theta_i = (w_i, b_i) \in \mathbb{R}^2$ when the remaining neurons contribute output sum $c$:
$\mathcal{L}_{v_i, c}(\theta_i) = \frac{1}{2}(v_i \sigma(w_i x + b_i) + c - y)^2$. -/
noncomputable def multiNeuronSliceLoss (v_i c x y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (v_i * oneNeuronModel x θ + c - y) ^ 2

/-- Unfolding lemma for `multiNeuronSliceLoss`. -/
theorem multiNeuronSliceLoss_def (v_i c x y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    multiNeuronSliceLoss v_i c x y θ =
      (1 / 2 : ℝ) * (v_i * oneNeuronModel x θ + c - y) ^ 2 := by rfl

/-- Along the $i$-th hidden neuron's parameter slice
$\theta \mapsto \mathrm{update}(\Theta, i, \theta)$, the multi-neuron ReLU loss coincides with
`multiNeuronSliceLoss` with residual output $c = \sum_{j \neq i} v_j \sigma(w_j x + b_j)$ from the
remaining neurons. -/
theorem multiNeuronReluLoss_update_eq_multiNeuronSliceLoss {m : ℕ} (v : Fin m → ℝ) (x y : ℝ)
    (Θ : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) (θ : EuclideanSpace ℝ (Fin 2)) :
    multiNeuronReluLoss v x y (Function.update Θ i θ) =
      multiNeuronSliceLoss (v i)
        (∑ j ∈ Finset.univ.erase i, v j * oneNeuronModel x (Θ j)) x y θ := by
  rw [multiNeuronReluLoss_def, multiNeuronSliceLoss_def, multiNeuronReluModel_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  have hsum :
      ∑ j ∈ Finset.univ.erase i, v j * oneNeuronModel x (Function.update Θ i θ j) =
        ∑ j ∈ Finset.univ.erase i, v j * oneNeuronModel x (Θ j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsum]

/-- Auxiliary derivative of $u \mapsto \frac{1}{2}(v_i u + c - y)^2$. -/
private theorem hasDerivAt_multiNeuronSlice_quad (v_i c y u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (v_i * s + c - y) ^ 2)
      (v_i * (v_i * u + c - y)) u := by
  have h1 : HasDerivAt (fun s : ℝ ↦ v_i * s + c - y) v_i u := by
    simpa using (((hasDerivAt_id u).const_mul v_i).add_const c).sub_const y
  have h2 : HasDerivAt (fun s : ℝ ↦ (v_i * s + c - y) * (v_i * s + c - y))
      (v_i * (v_i * u + c - y) + (v_i * u + c - y) * v_i) u :=
    h1.mul h1
  have h3 : HasDerivAt (fun s : ℝ ↦ (v_i * s + c - y) ^ 2)
      (2 * (v_i * u + c - y) * v_i) u := by
    convert h2 using 1
    · ext s; ring
    · ring
  have h4 := h3.const_mul (1 / 2 : ℝ)
  convert h4 using 1
  ring

/-- Active-regime quadratic loss for the $i$-th neuron slice has gradient
$v_i (v_i s(\theta) + c - y)(x, 1)$. -/
theorem hasGradientAt_multiNeuronSliceQuadLoss (v_i c x y : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun θ' ↦ (1 / 2 : ℝ) * (v_i * preActivation x θ' + c - y) ^ 2)
      ((v_i * (v_i * preActivation x θ + c - y)) • featureVec x) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf := hasFDerivAt_preActivation x θ
  have hg := hasDerivAt_multiNeuronSlice_quad v_i c y (preActivation x θ)
  have hcomp : HasFDerivAt (fun θ' ↦ (1 / 2 : ℝ) * (v_i * preActivation x θ' + c - y) ^ 2)
      ((v_i * (v_i * preActivation x θ + c - y)) •
        toDual ℝ (EuclideanSpace ℝ (Fin 2)) (featureVec x)) θ :=
    hg.comp_hasFDerivAt θ hf
  rwa [← map_smul (toDual ℝ (EuclideanSpace ℝ (Fin 2)))] at hcomp

/-- On the active region $\{w_i x + b_i > 0\}$, the multi-neuron slice loss has Fréchet gradient
$v_i (v_i s(\theta) + c - y)(x, 1)$. -/
theorem hasGradientAt_multiNeuronSliceLoss_of_pos {v_i c x y : ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < preActivation x θ) :
    HasGradientAt (multiNeuronSliceLoss v_i c x y)
      ((v_i * (v_i * preActivation x θ + c - y)) • featureVec x) θ := by
  have h_eq : multiNeuronSliceLoss v_i c x y =ᶠ[𝓝 θ]
      fun θ' ↦ (1 / 2 : ℝ) * (v_i * preActivation x θ' + c - y) ^ 2 := by
    filter_upwards [(isOpen_activeRegion x).mem_nhds (mem_activeRegion_iff.mpr hθ)] with θ' hθ'
    simp [multiNeuronSliceLoss, oneNeuronModel_of_mem_activeRegion hθ']
  exact (hasGradientAt_multiNeuronSliceQuadLoss v_i c x y θ).congr_of_eventuallyEq h_eq

/-- Gradient formula for `multiNeuronSliceLoss` on the active open half-space. -/
theorem gradient_multiNeuronSliceLoss_of_pos {v_i c x y : ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < preActivation x θ) :
    gradient (multiNeuronSliceLoss v_i c x y) θ =
      (v_i * (v_i * preActivation x θ + c - y)) • featureVec x :=
  (hasGradientAt_multiNeuronSliceLoss_of_pos hθ).gradient

/-- On the inactive region $\{w_i x + b_i < 0\}$, the multi-neuron slice loss is locally constant
with gradient $0$. -/
theorem hasGradientAt_multiNeuronSliceLoss_of_neg {v_i c x y : ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : preActivation x θ < 0) :
    HasGradientAt (multiNeuronSliceLoss v_i c x y) 0 θ := by
  have h_eq : multiNeuronSliceLoss v_i c x y =ᶠ[𝓝 θ]
      fun _ ↦ (1 / 2 : ℝ) * (c - y) ^ 2 := by
    filter_upwards [(isOpen_inactiveRegion x).mem_nhds (mem_inactiveRegion_iff.mpr hθ)] with θ' hθ'
    simp [multiNeuronSliceLoss, oneNeuronModel_of_mem_inactiveRegion hθ']
  exact (hasGradientAt_const θ ((1 / 2 : ℝ) * (c - y) ^ 2)).congr_of_eventuallyEq h_eq

/-- Gradient formula for `multiNeuronSliceLoss` on the inactive open half-space. -/
theorem gradient_multiNeuronSliceLoss_of_neg {v_i c x y : ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : preActivation x θ < 0) :
    gradient (multiNeuronSliceLoss v_i c x y) θ = 0 :=
  (hasGradientAt_multiNeuronSliceLoss_of_neg hθ).gradient

/-- Across any boundary point $\theta_0$ of the $i$-th neuron, when the output weight $v_i \neq 0$
and the boundary residual $c \neq y$, the multi-neuron slice loss fails to be globally $L$-smooth
for every $L \in \mathbb{R}$. -/
theorem not_isGloballyGradLipschitzWith_multiNeuronSliceLoss {v_i c x y : ℝ}
    (hv : v_i ≠ 0) (hcy : c ≠ y) (L : ℝ) :
    ¬ IsGloballyGradLipschitzWith L (multiNeuronSliceLoss v_i c x y) := by
  intro hL
  have hθ₀ : preActivation x 0 = 0 := preActivation_zero x
  have h_tendsto :
      Tendsto (fun ε : ℝ ↦
        (|ε * (v_i * ‖featureVec x‖ ^ 2) - (y - c)| / (2 * ε)) * |v_i|)
        (𝓝[>] 0) atTop :=
    (tendsto_abs_mul_sub_div_two_atTop (v_i * ‖featureVec x‖ ^ 2)
      (sub_ne_zero.mpr hcy.symm)).atTop_mul_const (abs_pos.mpr hv)
  rw [Filter.tendsto_atTop] at h_tendsto
  have h_ev := h_tendsto (L + 1)
  have h_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (|ε * (v_i * ‖featureVec x‖ ^ 2) - (y - c)| / (2 * ε)) * |v_i| ≤ L := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    have h_pos : 0 < preActivation x (thetaPlus x 0 ε) := preActivation_thetaPlus_pos hθ₀ hε_pos
    have h_neg : preActivation x (thetaMinus x 0 ε) < 0 := preActivation_thetaMinus_neg hθ₀ hε_pos
    have h_grad_norm :
        ‖gradient (multiNeuronSliceLoss v_i c x y) (thetaPlus x 0 ε) -
          gradient (multiNeuronSliceLoss v_i c x y) (thetaMinus x 0 ε)‖ =
        |v_i| * |ε * (v_i * ‖featureVec x‖ ^ 2) - (y - c)| * ‖featureVec x‖ := by
      rw [gradient_multiNeuronSliceLoss_of_pos h_pos,
        gradient_multiNeuronSliceLoss_of_neg h_neg, sub_zero, preActivation_thetaPlus hθ₀,
        norm_smul, Real.norm_eq_abs, abs_mul]
      have h_eq : v_i * (ε * ‖featureVec x‖ ^ 2) + c - y =
          ε * (v_i * ‖featureVec x‖ ^ 2) - (y - c) := by ring
      rw [h_eq]
    have h_dist : ‖thetaPlus x 0 ε - thetaMinus x 0 ε‖ = 2 * ε * ‖featureVec x‖ :=
      norm_thetaPlus_sub_thetaMinus x 0 hε_pos
    have h_dist_pos : 0 < ‖thetaPlus x 0 ε - thetaMinus x 0 ε‖ := by
      rw [h_dist]
      exact mul_pos (by linarith) (norm_featureVec_pos x)
    have h_quot :
        ‖gradient (multiNeuronSliceLoss v_i c x y) (thetaPlus x 0 ε) -
          gradient (multiNeuronSliceLoss v_i c x y) (thetaMinus x 0 ε)‖ /
        ‖thetaPlus x 0 ε - thetaMinus x 0 ε‖ =
        (|ε * (v_i * ‖featureVec x‖ ^ 2) - (y - c)| / (2 * ε)) * |v_i| := by
      rw [h_grad_norm, h_dist, mul_div_mul_right _ _ (norm_featureVec_ne_zero x)]
      ring
    rw [← h_quot, div_le_iff₀ h_dist_pos]
    exact isGloballyGradLipschitzWith_iff.mp hL (thetaPlus x 0 ε) (thetaMinus x 0 ε)
  rcases (h_ev.and h_le).exists with ⟨ε, h1, h2⟩
  linarith

/-- For any width-$m$ two-layer ReLU network, any active neuron index $i$ with nonzero output
weight $v_i \neq 0$, and any background parameter configuration $\Theta$ whose remaining neurons
do not exactly cancel the target $y$, the loss along the $i$-th neuron's parameter slice fails
to be globally $L$-smooth for every $L \in \mathbb{R}$. -/
theorem not_isGloballyGradLipschitzWith_multiNeuronReluLoss {m : ℕ}
    {v : Fin m → ℝ} {x y : ℝ} {Θ : Fin m → EuclideanSpace ℝ (Fin 2)} {i : Fin m}
    (hvi : v i ≠ 0)
    (hres : ∑ j ∈ Finset.univ.erase i, v j * oneNeuronModel x (Θ j) ≠ y) (L : ℝ) :
    ¬ IsGloballyGradLipschitzWith L
      (fun θ ↦ multiNeuronReluLoss v x y (Function.update Θ i θ)) := by
  have h_eq : (fun θ ↦ multiNeuronReluLoss v x y (Function.update Θ i θ)) =
      multiNeuronSliceLoss (v i)
        (∑ j ∈ Finset.univ.erase i, v j * oneNeuronModel x (Θ j)) x y := by
    ext θ
    exact multiNeuronReluLoss_update_eq_multiNeuronSliceLoss v x y Θ i θ
  rw [h_eq]
  exact not_isGloballyGradLipschitzWith_multiNeuronSliceLoss hvi hres L

/-- Full joint-parameter squared-error loss of a width-$m$ two-layer ReLU network on the Euclidean
parameter space $\mathbb{R}^{m \times 2}$:
$\mathcal{L}(\Theta) = \frac{1}{2}\left(\sum_{j=0}^{m-1} v_j \sigma(\Theta_{j,0} x + \Theta_{j,1})
- y\right)^2$. -/
noncomputable def multiNeuronReluLossFull {m : ℕ} (v : Fin m → ℝ) (x y : ℝ)
    (Θ : EuclideanSpace ℝ (Fin m × Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((∑ j : Fin m, v j * relu (Θ (j, 0) * x + Θ (j, 1))) - y) ^ 2

/-- Unfolding lemma for `multiNeuronReluLossFull`. -/
theorem multiNeuronReluLossFull_def {m : ℕ} (v : Fin m → ℝ) (x y : ℝ)
    (Θ : EuclideanSpace ℝ (Fin m × Fin 2)) :
    multiNeuronReluLossFull v x y Θ =
      (1 / 2 : ℝ) * ((∑ j : Fin m, v j * relu (Θ (j, 0) * x + Θ (j, 1))) - y) ^ 2 := by rfl

/-- Helper: coordinate projection $\Theta \mapsto \Theta(j, 0) x + \Theta(j, 1)$ on
$\mathbb{R}^{m \times 2}$ expressed as an inner product against the embedded feature vector. -/
private def neuronFeatureVecFull {m : ℕ} (i : Fin m) (x : ℝ) :
    EuclideanSpace ℝ (Fin m × Fin 2) :=
  WithLp.toLp 2 (fun p : Fin m × Fin 2 ↦ if p.1 = i then (if p.2 = 0 then x else 1) else 0)

private theorem inner_neuronFeatureVecFull {m : ℕ} (i : Fin m) (x : ℝ)
    (Θ : EuclideanSpace ℝ (Fin m × Fin 2)) :
    ⟪neuronFeatureVecFull i x, Θ⟫ = Θ (i, 0) * x + Θ (i, 1) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    neuronFeatureVecFull, WithLp.ofLp_toLp, Fin.isValue, ite_true, one_ne_zero, ite_false,
    mul_ite, mul_zero, mul_one, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]

private theorem norm_neuronFeatureVecFull_sq {m : ℕ} (i : Fin m) (x : ℝ) :
    ‖neuronFeatureVecFull i x‖ ^ 2 = ‖featureVec x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_neuronFeatureVecFull, norm_featureVec_sq]
  simp [neuronFeatureVecFull]
  ring

private theorem norm_neuronFeatureVecFull {m : ℕ} (i : Fin m) (x : ℝ) :
    ‖neuronFeatureVecFull i x‖ = ‖featureVec x‖ := by
  have hsq := norm_neuronFeatureVecFull_sq i x
  nlinarith [norm_nonneg (neuronFeatureVecFull i x), norm_nonneg (featureVec x)]

/-- **Full joint-parameter width-robust obstruction (Remark 1)**: on the full $2m$-dimensional
Euclidean parameter space $\mathbb{R}^{m \times 2}$ of a width-$m$ two-layer ReLU network, if any
hidden neuron $i$ has nonzero output weight $v_i \neq 0$ and the target $y \neq 0$, then the full
joint loss `multiNeuronReluLossFull v x y` is not globally $L$-smooth for any $L \in \mathbb{R}$. -/
theorem not_isGloballyGradLipschitzWith_multiNeuronReluLossFull {m : ℕ}
    {v : Fin m → ℝ} {x y : ℝ} {i : Fin m} (hvi : v i ≠ 0) (hy : y ≠ 0) (L : ℝ) :
    ¬ IsGloballyGradLipschitzWith L (multiNeuronReluLossFull v x y) := by
  intro hL
  let Θ₀ : EuclideanSpace ℝ (Fin m × Fin 2) :=
    WithLp.toLp 2 (fun p : Fin m × Fin 2 ↦ if p.1 ≠ i ∧ p.2 = 1 then (-1 : ℝ) else 0)
  let u : EuclideanSpace ℝ (Fin m × Fin 2) := neuronFeatureVecFull i x
  have hu_norm : ‖u‖ = ‖featureVec x‖ := norm_neuronFeatureVecFull i x
  have hu_sq : ‖u‖ ^ 2 = ‖featureVec x‖ ^ 2 := norm_neuronFeatureVecFull_sq i x
  have hΘ₀_i : Θ₀ (i, 0) * x + Θ₀ (i, 1) = 0 := by
    simp [Θ₀]
  have hΘ₀_ne : ∀ j : Fin m, j ≠ i → Θ₀ (j, 0) * x + Θ₀ (j, 1) = -1 := by
    intro j hj
    simp [Θ₀, hj]
  have hu_ne : ∀ j : Fin m, j ≠ i → u (j, 0) = 0 ∧ u (j, 1) = 0 := by
    intro j hj
    simp [u, neuronFeatureVecFull, hj]
  have h_pre_cont : ∀ j : Fin m,
      Continuous (fun Θ : EuclideanSpace ℝ (Fin m × Fin 2) ↦ Θ (j, 0) * x + Θ (j, 1)) := by
    intro j
    have h_eq : (fun Θ : EuclideanSpace ℝ (Fin m × Fin 2) ↦ Θ (j, 0) * x + Θ (j, 1)) =
        fun Θ ↦ ⟪neuronFeatureVecFull j x, Θ⟫ := by
      ext Θ
      exact (inner_neuronFeatureVecFull j x Θ).symm
    rw [h_eq]
    exact continuous_const.inner continuous_id
  have h_ev_other : ∀ (Θ : EuclideanSpace ℝ (Fin m × Fin 2)),
      (∀ j : Fin m, j ≠ i → Θ (j, 0) * x + Θ (j, 1) < 0) →
      ∀ᶠ Θ' in 𝓝 Θ, ∀ j : Fin m, j ≠ i → Θ' (j, 0) * x + Θ' (j, 1) < 0 := by
    intro Θ hΘ
    have h_open : IsOpen {Θ' : EuclideanSpace ℝ (Fin m × Fin 2) |
        ∀ j ∈ Finset.univ.erase i, Θ' (j, 0) * x + Θ' (j, 1) < 0} := by
      have h_eq : {Θ' : EuclideanSpace ℝ (Fin m × Fin 2) |
          ∀ j ∈ Finset.univ.erase i, Θ' (j, 0) * x + Θ' (j, 1) < 0} =
          ⋂ j ∈ Finset.univ.erase i,
            {Θ' : EuclideanSpace ℝ (Fin m × Fin 2) | Θ' (j, 0) * x + Θ' (j, 1) < 0} := by
        ext Θ'
        simp
      rw [h_eq]
      exact isOpen_biInter_finset fun j _ ↦ isOpen_lt (h_pre_cont j) continuous_const
    filter_upwards [h_open.mem_nhds (fun j hj ↦ hΘ j (Finset.ne_of_mem_erase hj))] with Θ' hΘ'
    intro j hj
    exact hΘ' j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  have h_tendsto :
      Tendsto (fun ε : ℝ ↦
        (|ε * (v i * ‖featureVec x‖ ^ 2) - y| / (2 * ε)) * |v i|)
        (𝓝[>] 0) atTop :=
    (tendsto_abs_mul_sub_div_two_atTop (v i * ‖featureVec x‖ ^ 2) hy).atTop_mul_const
      (abs_pos.mpr hvi)
  rw [Filter.tendsto_atTop] at h_tendsto
  have h_ev := h_tendsto (L + 1)
  have h_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (|ε * (v i * ‖featureVec x‖ ^ 2) - y| / (2 * ε)) * |v i| ≤ L := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    let Θp : EuclideanSpace ℝ (Fin m × Fin 2) := Θ₀ + ε • u
    let Θm : EuclideanSpace ℝ (Fin m × Fin 2) := Θ₀ - ε • u
    have hΘp_i : Θp (i, 0) * x + Θp (i, 1) = ε * ‖featureVec x‖ ^ 2 := by
      rw [← inner_neuronFeatureVecFull, inner_add_right, real_inner_smul_right,
        inner_neuronFeatureVecFull, hΘ₀_i, real_inner_self_eq_norm_sq, hu_sq, zero_add]
    have hΘm_i : Θm (i, 0) * x + Θm (i, 1) = -ε * ‖featureVec x‖ ^ 2 := by
      rw [← inner_neuronFeatureVecFull, inner_sub_right, real_inner_smul_right,
        inner_neuronFeatureVecFull, hΘ₀_i, real_inner_self_eq_norm_sq, hu_sq, zero_sub, neg_mul]
    have hΘp_other : ∀ j : Fin m, j ≠ i → Θp (j, 0) * x + Θp (j, 1) < 0 := by
      intro j hj
      obtain ⟨h0, h1⟩ := hu_ne j hj
      have hval : Θp (j, 0) * x + Θp (j, 1) = -1 := by
        simp only [Θp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h1, mul_zero, add_zero]
        exact hΘ₀_ne j hj
      linarith
    have hΘm_other : ∀ j : Fin m, j ≠ i → Θm (j, 0) * x + Θm (j, 1) < 0 := by
      intro j hj
      obtain ⟨h0, h1⟩ := hu_ne j hj
      have hval : Θm (j, 0) * x + Θm (j, 1) = -1 := by
        simp only [Θm, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0, h1, mul_zero, sub_zero]
        exact hΘ₀_ne j hj
      linarith
    have h_grad_m : gradient (multiNeuronReluLossFull v x y) Θm = 0 := by
      have h_eq : multiNeuronReluLossFull v x y =ᶠ[𝓝 Θm] fun _ ↦ (1 / 2 : ℝ) * y ^ 2 := by
        have h_neg_i : Θm (i, 0) * x + Θm (i, 1) < 0 := by
          rw [hΘm_i]
          nlinarith [norm_featureVec_sq_pos x]
        have h_ev_i : ∀ᶠ Θ' in 𝓝 Θm, Θ' (i, 0) * x + Θ' (i, 1) < 0 :=
          (isOpen_lt (h_pre_cont i) continuous_const).mem_nhds h_neg_i
        filter_upwards [h_ev_i, h_ev_other Θm hΘm_other] with Θ' h1 h2
        rw [multiNeuronReluLossFull_def]
        have hsum : ∑ j : Fin m, v j * relu (Θ' (j, 0) * x + Θ' (j, 1)) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hji : j = i
          · subst hji; rw [relu_of_neg h1, mul_zero]
          · rw [relu_of_neg (h2 j hji), mul_zero]
        rw [hsum]
        ring
      exact ((hasGradientAt_const Θm ((1 / 2 : ℝ) * y ^ 2)).congr_of_eventuallyEq h_eq).gradient
    have h_grad_p :
        gradient (multiNeuronReluLossFull v x y) Θp =
          (v i * (v i * (ε * ‖featureVec x‖ ^ 2) - y)) • u := by
      have h_eq : multiNeuronReluLossFull v x y =ᶠ[𝓝 Θp]
          fun Θ' ↦ (1 / 2 : ℝ) * (v i * ⟪u, Θ'⟫ + 0 - y) ^ 2 := by
        have h_pos_i : 0 < Θp (i, 0) * x + Θp (i, 1) := by
          rw [hΘp_i]
          exact mul_pos hε_pos (norm_featureVec_sq_pos x)
        have h_ev_i : ∀ᶠ Θ' in 𝓝 Θp, 0 < Θ' (i, 0) * x + Θ' (i, 1) :=
          (isOpen_lt continuous_const (h_pre_cont i)).mem_nhds h_pos_i
        filter_upwards [h_ev_i, h_ev_other Θp hΘp_other] with Θ' h1 h2
        rw [multiNeuronReluLossFull_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hsum : ∑ j ∈ Finset.univ.erase i, v j * relu (Θ' (j, 0) * x + Θ' (j, 1)) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [relu_of_neg (h2 j (Finset.ne_of_mem_erase hj)), mul_zero]
        rw [hsum, add_zero, relu_of_pos h1, ← inner_neuronFeatureVecFull, add_zero]
      have h_quad : HasGradientAt (fun Θ' ↦ (1 / 2 : ℝ) * (v i * ⟪u, Θ'⟫ + 0 - y) ^ 2)
          ((v i * (v i * ⟪u, Θp⟫ + 0 - y)) • u) Θp := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have hf : HasFDerivAt (fun Θ' ↦ ⟪u, Θ'⟫)
            (toDual ℝ (EuclideanSpace ℝ (Fin m × Fin 2)) u) Θp := by
          have h_eq' : (fun Θ' ↦ ⟪u, Θ'⟫) = ⇑(toDual ℝ (EuclideanSpace ℝ (Fin m × Fin 2)) u) := by
            ext Θ'; exact (toDual_apply_apply (𝕜 := ℝ) (x := u) (y := Θ')).symm
          rw [h_eq']
          exact (toDual ℝ (EuclideanSpace ℝ (Fin m × Fin 2)) u).hasFDerivAt
        have hg := hasDerivAt_multiNeuronSlice_quad (v i) 0 y ⟪u, Θp⟫
        have hcomp : HasFDerivAt (fun Θ' ↦ (1 / 2 : ℝ) * (v i * ⟪u, Θ'⟫ + 0 - y) ^ 2)
            ((v i * (v i * ⟪u, Θp⟫ + 0 - y)) •
              toDual ℝ (EuclideanSpace ℝ (Fin m × Fin 2)) u) Θp :=
          hg.comp_hasFDerivAt Θp hf
        rwa [← map_smul (toDual ℝ (EuclideanSpace ℝ (Fin m × Fin 2)))] at hcomp
      have h_uΘp : ⟪u, Θp⟫ = ε * ‖featureVec x‖ ^ 2 := by
        rw [inner_neuronFeatureVecFull, hΘp_i]
      rw [h_uΘp, add_zero] at h_quad
      exact (h_quad.congr_of_eventuallyEq h_eq).gradient
    have h_dist_eq : Θp - Θm = (2 * ε) • u := by
      ext p
      simp only [Θp, Θm, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have h_dist : ‖Θp - Θm‖ = 2 * ε * ‖featureVec x‖ := by
      rw [h_dist_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 2 * ε), hu_norm]
    have h_dist_pos : 0 < ‖Θp - Θm‖ := by
      rw [h_dist]
      exact mul_pos (by linarith) (norm_featureVec_pos x)
    have h_grad_norm :
        ‖gradient (multiNeuronReluLossFull v x y) Θp -
          gradient (multiNeuronReluLossFull v x y) Θm‖ =
          |v i| * |ε * (v i * ‖featureVec x‖ ^ 2) - y| * ‖featureVec x‖ := by
      rw [h_grad_p, h_grad_m, sub_zero, norm_smul, Real.norm_eq_abs, abs_mul, hu_norm]
      have h_eq' : v i * (ε * ‖featureVec x‖ ^ 2) - y = ε * (v i * ‖featureVec x‖ ^ 2) - y := by
        ring
      rw [h_eq']
    have h_quot :
        ‖gradient (multiNeuronReluLossFull v x y) Θp -
          gradient (multiNeuronReluLossFull v x y) Θm‖ / ‖Θp - Θm‖ =
        (|ε * (v i * ‖featureVec x‖ ^ 2) - y| / (2 * ε)) * |v i| := by
      rw [h_grad_norm, h_dist, mul_div_mul_right _ _ (norm_featureVec_ne_zero x)]
      ring
    rw [← h_quot, div_le_iff₀ h_dist_pos]
    exact isGloballyGradLipschitzWith_iff.mp hL Θp Θm
  rcases (h_ev.and h_le).exists with ⟨ε, h1, h2⟩
  linarith

end Papers.arxiv_2512_22055
