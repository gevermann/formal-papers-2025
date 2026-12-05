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

public import PaperLib.Analysis.SpecialFunctions.Smoothstep
public import Papers.arxiv_2512_22055.SurrogateDivergence
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Softplus Surrogate Instantiation, Joint Non-Vacuity, and Equation (3.4) Counterexample

This module instantiates the smooth surrogate divergence results of Section 3.3 of Ronald Katende,
*Why Smooth Stability Assumptions Fail for ReLU Learning* (`arXiv:2512.22055v1`), on the canonical
scaled softplus activation family $\sigma_\beta(u) = \beta^{-1} \log(1 + e^{\beta u})$, wired
directly to `Real.scaledSoftplus` (`PaperLib.Analysis.SpecialFunctions.Smoothstep`).

In addition to verifying all standing regularity and convergence hypotheses of Proposition 1, we
prove an explicit finite global gradient Lipschitz constant
$L_\beta = \bigl(2 + \frac{\log 2}{4} + \frac{|y| \beta}{4}\bigr) \|(x, 1)\|^2$ for every
$\beta > 0$, establishing joint non-vacuity of Proposition 1 and showing that the Equation (3.4)
counterexample holds simultaneously with every hypothesis of Proposition 1.

## Main declarations

* `Papers.«arxiv-2512.22055».softplus`: Transparent abbreviation for `Real.scaledSoftplus`.
* `Papers.«arxiv-2512.22055».contDiff_softplus`, `deriv_softplus`, `abs_deriv_softplus_le_one`,
  `deriv_deriv_softplus`, `iteratedDeriv_two_softplus_zero`, and `tendsto_softplus_relu`: Calculus
  and convergence properties recalled from `Real.scaledSoftplus`.
* `Papers.«arxiv-2512.22055».abs_surrogateHessianCoeff_softplus_le` and
  `isGloballyGradLipschitzWith_surrogateLoss_softplus`: Uniform Hessian bound and explicit global
  $L_\beta$-smoothness of the softplus surrogate loss for every $\beta > 0$.
* `Papers.«arxiv-2512.22055».exists_softplus_witness_prop1`: Joint non-vacuity witness showing
  that all hypotheses of Proposition 1 (`tendsto_surrogate_lipschitz_atTop_real`) hold
  simultaneously on `softplus`, with $L_\beta \to +\infty$.
* `Papers.«arxiv-2512.22055».tendsto_softplus_lipschitz_atTop`: Instantiation of Proposition 1 on
  the softplus surrogate family.
* `Papers.«arxiv-2512.22055».exists_softplus_counterexample_eq_hess_lower`: Counterexample on
  `softplus` showing that the literal lower bound Equation (3.4) (`\label{eq:hess-lower}`) fails
  when $(\sigma_\beta(s) - y)\sigma_\beta''(s) < 0$ cancels against $(\sigma_\beta'(s))^2$, even
  under all standing hypotheses of Proposition 1 (including global $L_\beta$-smoothness).

## Source correspondence

* Section 3.3 (`\label{subsec:surrogates}`, line 279, `\label{prop:surrogate-diverges}`,
  `\label{eq:hess-lower}`): `softplus`, `isGloballyGradLipschitzWith_surrogateLoss_softplus`,
  `exists_softplus_witness_prop1`, `tendsto_softplus_lipschitz_atTop`,
  `exists_softplus_counterexample_eq_hess_lower`.
-/

public section

open Filter InnerProductSpace Metric Real Set
open scoped Gradient NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2512_22055

/-! ### Canonical Scaled Softplus Surrogate Family -/

/-- The softplus smooth surrogate activation
$\sigma_\beta(u) = \beta^{-1} \log(1 + \exp(\beta u))$, wired to the canonical carrier
`Real.scaledSoftplus`. -/
noncomputable abbrev softplus : ℝ → ℝ → ℝ := Real.scaledSoftplus

/-- For every $\beta \in \mathbb{R}$, `softplus β` is $C^2$ on $\mathbb{R}$. -/
theorem contDiff_softplus (β : ℝ) : ContDiff ℝ 2 (softplus β) :=
  Real.contDiff_scaledSoftplus β 2

/-- For $\beta > 0$, `softplus β` has first derivative
$\sigma_\beta'(u) = \frac{\exp(\beta u)}{1 + \exp(\beta u)}$. -/
theorem hasDerivAt_softplus {β : ℝ} (hβ : 0 < β) (u : ℝ) :
    HasDerivAt (softplus β) (Real.exp (β * u) / (1 + Real.exp (β * u))) u :=
  Real.hasDerivAt_scaledSoftplus hβ u

/-- Explicit first derivative formula for `softplus β` when $\beta > 0$. -/
theorem deriv_softplus {β : ℝ} (hβ : 0 < β) (u : ℝ) :
    deriv (softplus β) u = Real.exp (β * u) / (1 + Real.exp (β * u)) :=
  Real.deriv_scaledSoftplus hβ u

/-- For $\beta > 0$, the derivative $\sigma_\beta'(u)$ lies strictly in $(0, 1)$. -/
theorem deriv_softplus_mem_Ioo {β : ℝ} (hβ : 0 < β) (u : ℝ) :
    deriv (softplus β) u ∈ Ioo (0 : ℝ) 1 := by
  rw [deriv_softplus hβ u]
  have h_exp : 0 < Real.exp (β * u) := Real.exp_pos (β * u)
  have h_den : 0 < 1 + Real.exp (β * u) := by linarith
  refine ⟨div_pos h_exp h_den, ?_⟩
  rw [div_lt_one h_den]
  linarith

/-- Uniform derivative bound $|\sigma_\beta'(u)| \le 1$ for `softplus β` whenever $\beta \ge 0$. -/
theorem abs_deriv_softplus_le_one {β : ℝ} (hβ : 0 ≤ β) (u : ℝ) :
    |deriv (softplus β) u| ≤ 1 := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · have h_zero : softplus 0 = fun _ ↦ 0 := by
      ext t
      simp [softplus, Real.scaledSoftplus_def]
    rw [h_zero, deriv_const]
    norm_num
  · obtain ⟨h_pos, h_lt_one⟩ := deriv_softplus_mem_Ioo hβ_pos u
    rw [abs_of_pos h_pos]
    exact h_lt_one.le

/-- For $\beta > 0$, the second derivative of `softplus β` is
$\sigma_\beta''(u) = \frac{\beta \exp(\beta u)}{(1 + \exp(\beta u))^2}$. -/
theorem hasDerivAt_deriv_softplus {β : ℝ} (hβ : 0 < β) (u : ℝ) :
    HasDerivAt (deriv (softplus β))
      (β * Real.exp (β * u) / (1 + Real.exp (β * u)) ^ 2) u :=
  Real.hasDerivAt_deriv_scaledSoftplus hβ u

/-- Explicit second derivative formula for `softplus β` when $\beta > 0$. -/
theorem deriv_deriv_softplus {β : ℝ} (hβ : 0 < β) (u : ℝ) :
    deriv (deriv (softplus β)) u =
      β * Real.exp (β * u) / (1 + Real.exp (β * u)) ^ 2 :=
  (hasDerivAt_deriv_softplus hβ u).deriv

/-- At the ReLU kink $u = 0$, the second derivative of `softplus β` equals $\beta / 4$ for every
$\beta > 0$. -/
theorem iteratedDeriv_two_softplus_zero {β : ℝ} (hβ : 0 < β) :
    deriv (deriv (softplus β)) 0 = β / 4 := by
  rw [deriv_deriv_softplus hβ 0]
  norm_num

/-- Pointwise convergence $\sigma_\beta(u) \to \mathrm{relu}(u)$ as $\beta \to +\infty$ for every
$u \in \mathbb{R}$. -/
theorem tendsto_softplus_relu (u : ℝ) :
    Tendsto (fun β : ℝ ↦ softplus β u) atTop (𝓝 (relu u)) := by
  change Tendsto (fun β : ℝ ↦ Real.scaledSoftplus β u) atTop (𝓝 (Real.relu u))
  simpa only [Real.relu_def] using Real.tendsto_scaledSoftplus_atTop u

/-! ### Explicit Global $L_\beta$-Smoothness and Joint Non-Vacuity of Proposition 1 -/

/-- Elementary bound $t / (1 + t)^2 \le 1/4$ for all $t \in \mathbb{R}$. -/
private theorem div_one_add_sq_le_quarter (t : ℝ) :
    t / (1 + t) ^ 2 ≤ 1 / 4 := by
  by_cases ht : 1 + t = 0
  · rw [ht]
    norm_num
  · have hpos : 0 < (1 + t) ^ 2 := sq_pos_of_ne_zero ht
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg (1 - t)]

/-- Uniform upper bound on the second derivative of `softplus β`:
$0 < \sigma_\beta''(s) \le \beta / 4$ for every $\beta > 0$ and $s \in \mathbb{R}$. -/
theorem deriv_deriv_softplus_bounds {β : ℝ} (hβ : 0 < β) (s : ℝ) :
    0 < deriv (deriv (softplus β)) s ∧ deriv (deriv (softplus β)) s ≤ β / 4 := by
  rw [deriv_deriv_softplus hβ s]
  have he : 0 < Real.exp (β * s) := Real.exp_pos (β * s)
  have hden : 0 < (1 + Real.exp (β * s)) ^ 2 := by positivity
  refine ⟨div_pos (mul_pos hβ he) hden, ?_⟩
  have hq := div_one_add_sq_le_quarter (Real.exp (β * s))
  calc
    β * Real.exp (β * s) / (1 + Real.exp (β * s)) ^ 2
      = β * (Real.exp (β * s) / (1 + Real.exp (β * s)) ^ 2) := by ring
    _ ≤ β * (1 / 4) := mul_le_mul_of_nonneg_left hq hβ.le
    _ = β / 4 := by ring

/-- Uniform bound on the product $\sigma_\beta(s) \sigma_\beta''(s)$: for every $\beta > 0$ and
$s \in \mathbb{R}$, $0 \le \sigma_\beta(s) \sigma_\beta''(s) \le 1 + \frac{\log 2}{4}$. -/
private theorem softplus_mul_second_deriv_le {β : ℝ} (hβ : 0 < β) (s : ℝ) :
    0 ≤ softplus β s * deriv (deriv (softplus β)) s ∧
      softplus β s * deriv (deriv (softplus β)) s ≤ 1 + Real.log 2 / 4 := by
  obtain ⟨h2_pos, h2_le⟩ := deriv_deriv_softplus_bounds hβ s
  have hsp_nonneg : 0 ≤ softplus β s := Real.scaledSoftplus_nonneg hβ.le s
  have hsp_le : softplus β s ≤ max 0 s + Real.log 2 / β :=
    Real.scaledSoftplus_le_max_zero_add hβ s
  refine ⟨mul_nonneg hsp_nonneg h2_pos.le, ?_⟩
  have hlog_term : (Real.log 2 / β) * deriv (deriv (softplus β)) s ≤ Real.log 2 / 4 := by
    have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc
      (Real.log 2 / β) * deriv (deriv (softplus β)) s
        ≤ (Real.log 2 / β) * (β / 4) :=
          mul_le_mul_of_nonneg_left h2_le (div_nonneg hlog2_nonneg hβ.le)
      _ = Real.log 2 / 4 := by field_simp [hβ.ne']
  have hmax_term : max 0 s * deriv (deriv (softplus β)) s ≤ 1 := by
    rcases le_or_gt s 0 with hs | hs
    · rw [max_eq_left hs, zero_mul]
      norm_num
    · rw [max_eq_right hs.le, deriv_deriv_softplus hβ s]
      have he : 0 < Real.exp (β * s) := Real.exp_pos (β * s)
      have hden_ge : Real.exp (β * s) ^ 2 ≤ (1 + Real.exp (β * s)) ^ 2 := by
        nlinarith
      have h1 : β * Real.exp (β * s) / (1 + Real.exp (β * s)) ^ 2 ≤ β / Real.exp (β * s) := by
        rw [div_le_div_iff₀ (by positivity) he]
        nlinarith
      have h2 : s * (β / Real.exp (β * s)) ≤ 1 := by
        rw [show s * (β / Real.exp (β * s)) = (β * s) / Real.exp (β * s) by ring,
          div_le_one he]
        linarith [Real.add_one_le_exp (β * s)]
      exact (mul_le_mul_of_nonneg_left h1 hs.le).trans h2
  calc
    softplus β s * deriv (deriv (softplus β)) s
      ≤ (max 0 s + Real.log 2 / β) * deriv (deriv (softplus β)) s :=
        mul_le_mul_of_nonneg_right hsp_le h2_pos.le
    _ = max 0 s * deriv (deriv (softplus β)) s +
          (Real.log 2 / β) * deriv (deriv (softplus β)) s := add_mul _ _ _
    _ ≤ 1 + Real.log 2 / 4 := add_le_add hmax_term hlog_term

/-- Uniform bound on the softplus surrogate Hessian scalar coefficient: for all $\beta > 0$ and
$y, s \in \mathbb{R}$,
$|(\sigma_\beta'(s))^2 + (\sigma_\beta(s) - y)\sigma_\beta''(s)|
  \le 2 + \frac{\log 2}{4} + \frac{|y|\beta}{4}$. -/
theorem abs_surrogateHessianCoeff_softplus_le {β : ℝ} (hβ : 0 < β) (y s : ℝ) :
    |surrogateHessianCoeff (softplus β) y s| ≤ 2 + Real.log 2 / 4 + |y| * β / 4 := by
  rw [surrogateHessianCoeff_def]
  have h1 : |(deriv (softplus β) s) ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hd := abs_deriv_softplus_le_one hβ.le s
    nlinarith [abs_nonneg (deriv (softplus β) s)]
  obtain ⟨hsp_prod_nonneg, hsp_prod_le⟩ := softplus_mul_second_deriv_le hβ s
  obtain ⟨h2_pos, h2_le⟩ := deriv_deriv_softplus_bounds hβ s
  have h2 : |softplus β s * deriv (deriv (softplus β)) s| ≤ 1 + Real.log 2 / 4 := by
    rwa [abs_of_nonneg hsp_prod_nonneg]
  have h3 : |y * deriv (deriv (softplus β)) s| ≤ |y| * β / 4 := by
    rw [abs_mul, abs_of_pos h2_pos]
    calc
      |y| * deriv (deriv (softplus β)) s ≤ |y| * (β / 4) :=
        mul_le_mul_of_nonneg_left h2_le (abs_nonneg y)
      _ = |y| * β / 4 := by ring
  have h_split :
      (deriv (softplus β) s) ^ 2 + (softplus β s - y) * deriv (deriv (softplus β)) s =
        (deriv (softplus β) s) ^ 2 +
          (softplus β s * deriv (deriv (softplus β)) s - y * deriv (deriv (softplus β)) s) := by
    ring
  rw [h_split]
  calc
    |(deriv (softplus β) s) ^ 2 +
        (softplus β s * deriv (deriv (softplus β)) s - y * deriv (deriv (softplus β)) s)|
      ≤ |(deriv (softplus β) s) ^ 2| +
          |softplus β s * deriv (deriv (softplus β)) s - y * deriv (deriv (softplus β)) s| :=
        abs_add_le _ _
    _ ≤ |(deriv (softplus β) s) ^ 2| +
          (|softplus β s * deriv (deriv (softplus β)) s| +
            |y * deriv (deriv (softplus β)) s|) := by
        linarith [abs_sub (softplus β s * deriv (deriv (softplus β)) s)
          (y * deriv (deriv (softplus β)) s)]
    _ ≤ 1 + ((1 + Real.log 2 / 4) + |y| * β / 4) := by linarith
    _ = 2 + Real.log 2 / 4 + |y| * β / 4 := by ring

/-- Explicit global $L_\beta$-smoothness of the softplus surrogate loss: for every $\beta > 0$ and
every datum $(x, y) \in \mathbb{R}^2$, $\mathcal{L}_\beta(\theta) =
\frac{1}{2}(\mathrm{softplus}_\beta(w x + b) - y)^2$ has globally Lipschitz gradient with explicit
finite constant $\bigl(2 + \frac{\log 2}{4} + \frac{|y|\beta}{4}\bigr)\|(x, 1)\|^2$. -/
theorem isGloballyGradLipschitzWith_surrogateLoss_softplus {β : ℝ} (hβ : 0 < β) (x y : ℝ) :
    IsGloballyGradLipschitzWith
      ((2 + Real.log 2 / 4 + |y| * β / 4) * ‖featureVec x‖ ^ 2)
      (surrogateLoss (softplus β) x y) := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL_nonneg : 0 ≤ (2 + Real.log 2 / 4 + |y| * β / 4) * ‖featureVec x‖ ^ 2 := by
    positivity
  let K : ℝ≥0 := ⟨(2 + Real.log 2 / 4 + |y| * β / 4) * ‖featureVec x‖ ^ 2, hL_nonneg⟩
  rw [show ((2 + Real.log 2 / 4 + |y| * β / 4) * ‖featureVec x‖ ^ 2) = (K : ℝ) from rfl,
    isGloballyGradLipschitzWith_iff_lipschitzWith, ← lipschitzOnWith_univ]
  refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun θ _ ↦ (hasFDerivAt_gradient_surrogateLoss (contDiff_softplus β) x y θ).differentiableAt)
    (fun θ _ ↦ ?_) convex_univ
  rw [← NNReal.coe_le_coe, coe_nnNorm, norm_fderiv_gradient_surrogateLoss (contDiff_softplus β)]
  exact mul_le_mul_of_nonneg_right
    (abs_surrogateHessianCoeff_softplus_le hβ y (preActivation x θ)) (sq_nonneg _)

/-- Instantiation of Proposition 1 on the softplus family: for any $x \neq 0$, $y \neq 0$, and any
global gradient Lipschitz constants $L_\beta$ of the softplus surrogate loss
$\mathcal{L}_\beta(\theta) = \frac{1}{2}(\mathrm{softplus}_\beta(w x + b) - y)^2$, one has
$L_\beta \to +\infty$ as $\beta \to +\infty$. -/
theorem tendsto_softplus_lipschitz_atTop {L_β : ℝ → ℝ} {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hLip : ∀ β ≥ (1 : ℝ), IsGloballyGradLipschitzWith (L_β β) (surrogateLoss (softplus β) x y)) :
    Tendsto L_β atTop atTop :=
  tendsto_surrogate_lipschitz_atTop_real
    (fun β _ ↦ contDiff_softplus β)
    tendsto_softplus_relu
    (fun β hβ u ↦ abs_deriv_softplus_le_one (by linarith) u)
    hx hy hLip

/-- **Joint non-vacuity witness for Proposition 1**: for every $x \neq 0$ and $y \neq 0$, the
canonical softplus family $\sigma_\beta = \mathrm{Real.scaledSoftplus}\,\beta$ satisfies every
hypothesis of Proposition 1 (`tendsto_surrogate_lipschitz_atTop_real`) simultaneously—including
global $L_\beta$-smoothness for every $\beta \ge 1$—and its explicit smoothness constants diverge
to $+\infty$. -/
theorem exists_softplus_witness_prop1 {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ L_β : ℝ → ℝ,
      (∀ β ≥ (1 : ℝ), ContDiff ℝ 2 (softplus β)) ∧
      (∀ u : ℝ, Tendsto (fun β : ℝ ↦ softplus β u) atTop (𝓝 (relu u))) ∧
      (∀ β ≥ (1 : ℝ), ∀ u : ℝ, |deriv (softplus β) u| ≤ 1) ∧
      (∀ β ≥ (1 : ℝ), IsGloballyGradLipschitzWith (L_β β) (surrogateLoss (softplus β) x y)) ∧
      Tendsto L_β atTop atTop := by
  let L_β : ℝ → ℝ := fun β ↦ (2 + Real.log 2 / 4 + |y| * β / 4) * ‖featureVec x‖ ^ 2
  have hLip : ∀ β ≥ (1 : ℝ),
      IsGloballyGradLipschitzWith (L_β β) (surrogateLoss (softplus β) x y) :=
    fun β hβ ↦ isGloballyGradLipschitzWith_surrogateLoss_softplus (by linarith) x y
  exact ⟨L_β, fun β _ ↦ contDiff_softplus β, tendsto_softplus_relu,
    fun β hβ u ↦ abs_deriv_softplus_le_one (by linarith) u, hLip,
    tendsto_softplus_lipschitz_atTop hx hy hLip⟩

/-! ### Verified Counterexample to Equation (3.4) Under All Standing Hypotheses -/

/-- Counterexample on the `softplus` surrogate family showing that the literal lower bound
Equation (3.4) (`\label{eq:hess-lower}`),
$\|\nabla^2 \mathcal{L}_\beta(\theta)\| \ge |(\sigma_\beta(s(\theta)) - y)
\sigma_\beta''(s(\theta))| \, \|(x, 1)\|^2$, fails under all standing hypotheses of Proposition 1
(including global $L_\beta$-smoothness) when $(\sigma_\beta(s) - y)\sigma_\beta''(s) < 0$ cancels
against $(\sigma_\beta'(s))^2$: for $\beta = 1 \ge 1$, $x = 1 \neq 0$, $y = \log 2 + 1 \neq 0$,
and $\theta = 0$, the Hessian operator norm vanishes while the right-hand side equals $1/2$. -/
theorem exists_softplus_counterexample_eq_hess_lower :
    let x : ℝ := 1
    let y : ℝ := Real.log 2 + 1
    let θ : EuclideanSpace ℝ (Fin 2) := 0
    (∀ β ≥ (1 : ℝ), ContDiff ℝ 2 (softplus β)) ∧
    (∀ u : ℝ, Tendsto (fun β : ℝ ↦ softplus β u) atTop (𝓝 (relu u))) ∧
    (∀ β ≥ (1 : ℝ), ∀ u : ℝ, |deriv (softplus β) u| ≤ 1) ∧
    (∃ L_β : ℝ → ℝ, ∀ β ≥ (1 : ℝ),
      IsGloballyGradLipschitzWith (L_β β) (surrogateLoss (softplus β) x y)) ∧
    x ≠ 0 ∧ y ≠ 0 ∧
    ‖fderiv ℝ (gradient (surrogateLoss (softplus 1) x y)) θ‖ = 0 ∧
    |(softplus 1 (preActivation x θ) - y) *
      deriv (deriv (softplus 1)) (preActivation x θ)| * ‖featureVec x‖ ^ 2 = 1 / 2 ∧
    ‖fderiv ℝ (gradient (surrogateLoss (softplus 1) x y)) θ‖ <
      |(softplus 1 (preActivation x θ) - y) *
        deriv (deriv (softplus 1)) (preActivation x θ)| * ‖featureVec x‖ ^ 2 := by
  dsimp only
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsp0 : softplus 1 0 = Real.log 2 := by
    rw [softplus, Real.scaledSoftplus_zero, div_one]
  have hd1 : deriv (softplus 1) 0 = 1 / 2 := by
    rw [deriv_softplus zero_lt_one 0]; norm_num
  have hd2 : deriv (deriv (softplus 1)) 0 = 1 / 4 :=
    iteratedDeriv_two_softplus_zero zero_lt_one
  have hcoeff : surrogateHessianCoeff (softplus 1) (Real.log 2 + 1) 0 = 0 := by
    rw [surrogateHessianCoeff_def, hsp0, hd1, hd2]; ring
  have hnorm :
      ‖fderiv ℝ (gradient (surrogateLoss (softplus 1) 1 (Real.log 2 + 1))) 0‖ = 0 := by
    rw [norm_fderiv_gradient_surrogateLoss (contDiff_softplus 1) 1 (Real.log 2 + 1) 0,
      preActivation_zero, hcoeff, abs_zero, zero_mul]
  have hrhs :
      |(softplus 1 (preActivation 1 0) - (Real.log 2 + 1)) *
        deriv (deriv (softplus 1)) (preActivation 1 0)| * ‖featureVec 1‖ ^ 2 = 1 / 2 := by
    rw [preActivation_zero, hsp0, hd2, norm_featureVec_sq,
      show (Real.log 2 - (Real.log 2 + 1)) * (1 / 4) = (-1 / 4 : ℝ) by ring]
    norm_num
  obtain ⟨L_β, _, _, _, hLip, _⟩ :=
    exists_softplus_witness_prop1 (x := 1) (y := Real.log 2 + 1) one_ne_zero (by linarith)
  refine ⟨fun β _ ↦ contDiff_softplus β, tendsto_softplus_relu,
    fun β hβ u ↦ abs_deriv_softplus_le_one (by linarith) u, ⟨L_β, hLip⟩,
    one_ne_zero, by linarith, hnorm, hrhs, ?_⟩
  rw [hnorm, hrhs]
  norm_num

end Papers.arxiv_2512_22055
