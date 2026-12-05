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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Discrete-Time and Continuous-Time Diffusion Samplers

This module formalizes the mathematical connection between discrete-time diffusion samplers
(DDPM and DDIM) and continuous-time Variance-Preserving (VP) stochastic and ordinary differential
equations from Appendix A of Hanyang Zhao, Haoxian Chen, Ji Zhang, David D. Yao, and Wenpin Tang,
*Score as Action: Fine-Tuning Diffusion Generative Models by Continuous-time Reinforcement
Learning* (`arXiv:2502.01819v1`).

## Main declarations

* `Papers.arxiv_2502_01819.ddpmForwardStep`, `Papers.arxiv_2502_01819.ddpmAlphaBar`:
  discrete-time DDPM forward Markov transition and cumulative signal retention product
  $\bar{\alpha}_i = \prod_{j < i} (1 - \beta_j)$, together with multi-step mean and variance
  recursion identities (`ddpm_marginal_mean_recursion`, `ddpm_marginal_variance_step`,
  `ddpm_marginal_variance_recursion`).
* `Papers.arxiv_2502_01819.vpForwardDrift`, `Papers.arxiv_2502_01819.vpDiffusion`,
  `Papers.arxiv_2502_01819.hasDerivAt_ddpmForward_drift`,
  `Papers.arxiv_2502_01819.tendsto_ddpmForward_drift_vpForwardDrift`:
  first-order continuous-time Taylor limit of the DDPM forward drift to the VP-SDE drift
  $f(t, x) = -\frac{1}{2}\beta(t) x$.
* `Papers.arxiv_2502_01819.ddpmBackwardMean`, `Papers.arxiv_2502_01819.ddpmBackwardStep`,
  `Papers.arxiv_2502_01819.vpBackwardDrift`,
  `Papers.arxiv_2502_01819.hasDerivAt_ddpmBackwardMean`,
  `Papers.arxiv_2502_01819.tendsto_ddpmBackwardMean_vpBackwardDrift`:
  DDPM reverse transition step and its continuous-time Taylor limit to the reverse VP-SDE drift
  $\frac{1}{2}\beta(T - t) x + \beta(T - t) s(T - t, x) = -f(T - t, x) + g(T - t)^2 s(T - t, x)$.
* `Papers.arxiv_2502_01819.ddimDiscreteUpdate`, `Papers.arxiv_2502_01819.ddimContinuousUpdate`,
  `Papers.arxiv_2502_01819.denoisedFromNoise`, `Papers.arxiv_2502_01819.noiseFromDenoised`,
  `Papers.arxiv_2502_01819.scoreFromDenoised`, `Papers.arxiv_2502_01819.scoreFromNoise`,
  `Papers.arxiv_2502_01819.scaledScoreFromDenoised`:
  DDIM update rules and conversions among noise prediction, clean-data prediction, score, and
  scaled score parameterizations.
* `Papers.arxiv_2502_01819.vpSigmoid`, `Papers.arxiv_2502_01819.vpAlphaOfLambda`,
  `Papers.arxiv_2502_01819.vpSigmaOfLambda`,
  `Papers.arxiv_2502_01819.hasDerivAt_vpAlphaOfLambda`,
  `Papers.arxiv_2502_01819.hasDerivAt_vpSigmaOfLambda`,
  `Papers.arxiv_2502_01819.hasDerivAt_ddimContinuousUpdate_lambda`,
  `Papers.arxiv_2502_01819.deriv_ddimContinuousUpdate_lambda_self`:
  log-SNR VP parameterization $\alpha_\lambda^2 = 1 - \sigma_\lambda^2 = \mathrm{sigmoid}(\lambda)$
  and the first-order derivative match between DDIM and the probability flow ODE.
* `Papers.arxiv_2502_01819.hasDerivAt_inv_vpSigma_smul_of_denoisedODE`,
  `Papers.arxiv_2502_01819.ddim_exponential_integrator_from_const_denoised`,
  `Papers.arxiv_2502_01819.hasDerivAt_inv_vpAlpha_smul_of_scaledScoreODE`,
  `Papers.arxiv_2502_01819.ddim_exponential_integrator_from_const_scaledScore`:
  both exact exponential-integrator derivations of the DDIM update rule from the probability flow
  ODE under either constant denoised prediction or constant scaled score.
-/

public section

namespace Papers.arxiv_2502_01819

variable {d : ℕ}

/-! ## Appendix A.1: DDPM Sampler as Discretization of the VP-SDE -/

/-- Single forward noising transition step of the Denoising Diffusion Probabilistic Model (DDPM):
given noise scale $\beta$ and standard normal innovation $z$, maps $x$ to
$\sqrt{1 - \beta}\, x + \sqrt{\beta}\, z$. -/
noncomputable def ddpmForwardStep (β : ℝ) (x z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Real.sqrt (1 - β) • x + Real.sqrt β • z

@[simp, grind =]
theorem ddpmForwardStep_def (β : ℝ) (x z : EuclideanSpace ℝ (Fin d)) :
    ddpmForwardStep β x z = Real.sqrt (1 - β) • x + Real.sqrt β • z := by rfl

theorem ddpmForwardStep_zero (x z : EuclideanSpace ℝ (Fin d)) :
    ddpmForwardStep 0 x z = x := by simp [ddpmForwardStep]

theorem ddpmForwardStep_one (x z : EuclideanSpace ℝ (Fin d)) :
    ddpmForwardStep 1 x z = z := by simp [ddpmForwardStep]

/-- Cumulative signal retention product $\bar{\alpha}_i = \prod_{j < i} (1 - \beta_j)$ in the DDPM
forward Markov chain. -/
def ddpmAlphaBar (β : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∏ j ∈ Finset.range i, (1 - β j)

theorem ddpmAlphaBar_def (β : ℕ → ℝ) (i : ℕ) :
    ddpmAlphaBar β i = ∏ j ∈ Finset.range i, (1 - β j) := by rfl

@[simp, grind =]
theorem ddpmAlphaBar_zero (β : ℕ → ℝ) : ddpmAlphaBar β 0 = 1 := by simp [ddpmAlphaBar]

@[simp, grind =]
theorem ddpmAlphaBar_succ (β : ℕ → ℝ) (i : ℕ) :
    ddpmAlphaBar β (i + 1) = ddpmAlphaBar β i * (1 - β i) := by
  simp [ddpmAlphaBar, Finset.prod_range_succ]

/-- When every step noise scale $\beta_j < 1$ for $j < i$, the cumulative retention factor
$\bar{\alpha}_i$ is strictly positive. -/
theorem ddpmAlphaBar_pos {β : ℕ → ℝ} {i : ℕ} (hβ : ∀ j < i, β j < 1) :
    0 < ddpmAlphaBar β i := by
  unfold ddpmAlphaBar
  exact Finset.prod_pos fun j hj => by linarith [hβ j (Finset.mem_range.mp hj)]

/-- When $\beta_j \le 1$ for all $j < i$, the cumulative retention factor satisfies
$0 \le \bar{\alpha}_i$. -/
theorem ddpmAlphaBar_nonneg {β : ℕ → ℝ} {i : ℕ} (hβ : ∀ j < i, β j ≤ 1) :
    0 ≤ ddpmAlphaBar β i := by
  unfold ddpmAlphaBar
  exact Finset.prod_nonneg fun j hj => by linarith [hβ j (Finset.mem_range.mp hj)]

/-- When $0 \le \beta_j \le 1$ for all $j < i$, the cumulative retention factor satisfies
$\bar{\alpha}_i \le 1$. -/
theorem ddpmAlphaBar_le_one {β : ℕ → ℝ} {i : ℕ}
    (hβ₀ : ∀ j < i, 0 ≤ β j) (hβ₁ : ∀ j < i, β j ≤ 1) :
    ddpmAlphaBar β i ≤ 1 := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [ddpmAlphaBar_succ]
    have hk_le := ih (fun j hj => hβ₀ j (Nat.lt_succ_of_lt hj))
      (fun j hj => hβ₁ j (Nat.lt_succ_of_lt hj))
    have hk_nonneg := ddpmAlphaBar_nonneg (fun j hj => hβ₁ j (Nat.lt_succ_of_lt hj))
    nlinarith [hβ₀ k (Nat.lt_succ_self k), hβ₁ k (Nat.lt_succ_self k)]

/-- For $i > 0$ and $0 < \beta_j < 1$ for all $j < i$, the cumulative retention factor satisfies
$\bar{\alpha}_i < 1$. -/
theorem ddpmAlphaBar_lt_one {β : ℕ → ℝ} {i : ℕ} (hi : 0 < i)
    (hβ₀ : ∀ j < i, 0 < β j) (hβ₁ : ∀ j < i, β j < 1) :
    ddpmAlphaBar β i < 1 := by
  induction i with
  | zero => contradiction
  | succ k _ =>
    rw [ddpmAlphaBar_succ]
    have hk_le := ddpmAlphaBar_le_one
      (fun j hj => le_of_lt (hβ₀ j (Nat.lt_succ_of_lt hj)))
      (fun j hj => le_of_lt (hβ₁ j (Nat.lt_succ_of_lt hj)))
    have hk_pos := ddpmAlphaBar_pos (fun j hj => hβ₁ j (Nat.lt_succ_of_lt hj))
    nlinarith [hβ₀ k (Nat.lt_succ_self k), hβ₁ k (Nat.lt_succ_self k)]

/-- One-step recursion for the marginal signal multiplier: composing step $i$ scale
$\sqrt{1 - \beta_i}$ with $\sqrt{\bar{\alpha}_i}$ yields $\sqrt{\bar{\alpha}_{i+1}}$. -/
theorem ddpm_marginal_mean_recursion {β : ℕ → ℝ} {i : ℕ} (hβ : β i ≤ 1) :
    Real.sqrt (1 - β i) * Real.sqrt (ddpmAlphaBar β i) =
      Real.sqrt (ddpmAlphaBar β (i + 1)) := by
  rw [ddpmAlphaBar_succ, mul_comm (ddpmAlphaBar β i), Real.sqrt_mul (by linarith)]

/-- One-step recursion for the marginal noise variance: composing prior variance
$1 - \bar{\alpha}_i$ scaled by $1 - \beta_i$ with independent innovation variance $\beta_i$ yields
$1 - \bar{\alpha}_{i+1}$. -/
theorem ddpm_marginal_variance_step {β : ℕ → ℝ} {i : ℕ}
    (hβ₀ : ∀ j < i + 1, 0 ≤ β j) (hβ₁ : ∀ j < i + 1, β j ≤ 1) :
    (Real.sqrt (1 - β i) * Real.sqrt (1 - ddpmAlphaBar β i)) ^ 2 +
      Real.sqrt (β i) ^ 2 = 1 - ddpmAlphaBar β (i + 1) := by
  have hα_le := ddpmAlphaBar_le_one (fun j hj => hβ₀ j (Nat.lt_succ_of_lt hj))
    (fun j hj => hβ₁ j (Nat.lt_succ_of_lt hj))
  rw [mul_pow, Real.sq_sqrt (by linarith [hβ₁ i (Nat.lt_succ_self i)]),
    Real.sq_sqrt (by linarith), Real.sq_sqrt (hβ₀ i (Nat.lt_succ_self i)), ddpmAlphaBar_succ]
  ring

/-- Total variance-preservation identity at step $i$: the squared signal coefficient, scaled prior
noise variance, and innovation variance sum to $1$. -/
theorem ddpm_marginal_variance_recursion {β : ℕ → ℝ} {i : ℕ}
    (hβ₀ : ∀ j < i + 1, 0 ≤ β j) (hβ₁ : ∀ j < i + 1, β j ≤ 1) :
    (Real.sqrt (1 - β i) * Real.sqrt (ddpmAlphaBar β i)) ^ 2 +
      (Real.sqrt (1 - β i) * Real.sqrt (1 - ddpmAlphaBar β i)) ^ 2 + β i = 1 := by
  have hα_nonneg := ddpmAlphaBar_nonneg (fun j hj => hβ₁ j (Nat.lt_succ_of_lt hj))
  have hα_le := ddpmAlphaBar_le_one (fun j hj => hβ₀ j (Nat.lt_succ_of_lt hj))
    (fun j hj => hβ₁ j (Nat.lt_succ_of_lt hj))
  have h1β : 0 ≤ 1 - β i := by linarith [hβ₁ i (Nat.lt_succ_self i)]
  rw [mul_pow, mul_pow, Real.sq_sqrt h1β, Real.sq_sqrt hα_nonneg, Real.sq_sqrt (by linarith)]
  ring

/-- Reparameterization of the DDPM forward transition step applied to a marginal state
$x_i = \sqrt{\bar{\alpha}_i}\, x_0 + \sqrt{1 - \bar{\alpha}_i}\, \bar{z}_i$. -/
theorem ddpmForwardStep_marginal_reparam {β : ℕ → ℝ} {i : ℕ}
    (x₀ zBar z : EuclideanSpace ℝ (Fin d)) (hβ : β i ≤ 1) :
    ddpmForwardStep (β i)
      (Real.sqrt (ddpmAlphaBar β i) • x₀ + Real.sqrt (1 - ddpmAlphaBar β i) • zBar) z =
      Real.sqrt (ddpmAlphaBar β (i + 1)) • x₀ +
        ((Real.sqrt (1 - β i) * Real.sqrt (1 - ddpmAlphaBar β i)) • zBar +
          Real.sqrt (β i) • z) := by
  rw [ddpmForwardStep_def, smul_add, smul_smul, smul_smul,
    ddpm_marginal_mean_recursion hβ, add_assoc]

/-- Drift vector field $f(t, x) = -\frac{1}{2}\beta(t) x$ of the continuous-time
Variance-Preserving (VP) forward SDE. -/
noncomputable def vpForwardDrift (β : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -((2 : ℝ)⁻¹ * β t) • x

@[simp, grind =]
theorem vpForwardDrift_def (β : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vpForwardDrift β t x = -((2 : ℝ)⁻¹ * β t) • x := by rfl

/-- Diffusion coefficient $g(t) = \sqrt{\beta(t)}$ of the continuous-time Variance-Preserving (VP)
SDE. -/
noncomputable def vpDiffusion (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (β t)

@[simp, grind =]
theorem vpDiffusion_def (β : ℝ → ℝ) (t : ℝ) :
    vpDiffusion β t = Real.sqrt (β t) := by rfl

theorem sq_vpDiffusion {β : ℝ → ℝ} {t : ℝ} (hβ : 0 ≤ β t) :
    vpDiffusion β t ^ 2 = β t :=
  Real.sq_sqrt hβ

private theorem hasDerivAt_sqrt_one_sub_mul_zero (c : ℝ) :
    HasDerivAt (fun Δt : ℝ => Real.sqrt (1 - c * Δt)) (-((2 : ℝ)⁻¹ * c)) 0 := by
  have hlin : HasDerivAt (fun Δt : ℝ => 1 - c * Δt) (-c) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ) |>.const_mul c |>.const_sub 1)
  have hsqrt := HasDerivAt.sqrt hlin (by norm_num : (1 - c * (0 : ℝ)) ≠ 0)
  convert hsqrt using 1
  norm_num
  ring

/-- The deterministic signal part $\Delta t \mapsto \sqrt{1 - \beta(t)\Delta t}\, x$ of the DDPM
forward transition has derivative $-\frac{1}{2}\beta(t) x = f_{\mathrm{VP}}(t, x)$ at
$\Delta t = 0$. -/
theorem hasDerivAt_ddpmForward_drift (β : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun Δt : ℝ => Real.sqrt (1 - β t * Δt) • x)
      (vpForwardDrift β t x) 0 := by
  simpa [vpForwardDrift, neg_smul] using
    (hasDerivAt_sqrt_one_sub_mul_zero (β t)).smul_const x

/-- Continuous-time Taylor limit of the DDPM forward signal step:
$\lim_{\Delta t \to 0} \frac{\sqrt{1 - \beta(t)\Delta t}\, x - x}{\Delta t}
= -\frac{1}{2}\beta(t) x$. -/
theorem tendsto_ddpmForward_drift_vpForwardDrift (β : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto
      (fun Δt : ℝ => Δt⁻¹ • (Real.sqrt (1 - β t * Δt) • x - x))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (vpForwardDrift β t x)) := by
  simpa using hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_ddpmForward_drift β t x)

/-- Conditional mean $\frac{1}{\sqrt{1 - \beta}}(x + \beta s)$ of the DDPM reverse Markov
transition given score vector $s$. -/
noncomputable def ddpmBackwardMean (β : ℝ) (x s : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (1 - β))⁻¹ • (x + β • s)

@[simp, grind =]
theorem ddpmBackwardMean_def (β : ℝ) (x s : EuclideanSpace ℝ (Fin d)) :
    ddpmBackwardMean β x s = (Real.sqrt (1 - β))⁻¹ • (x + β • s) := by rfl

theorem ddpmBackwardMean_zero (x s : EuclideanSpace ℝ (Fin d)) :
    ddpmBackwardMean 0 x s = x := by simp [ddpmBackwardMean]

/-- Single reverse sampling step of the Denoising Diffusion Probabilistic Model (DDPM): maps state
$x$, score vector $s$, and Gaussian innovation $z$ to
$\frac{1}{\sqrt{1 - \beta}}(x + \beta s) + \sqrt{\beta}\, z$. -/
noncomputable def ddpmBackwardStep (β : ℝ) (x s z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (1 - β))⁻¹ • (x + β • s) + Real.sqrt β • z

@[simp, grind =]
theorem ddpmBackwardStep_def (β : ℝ) (x s z : EuclideanSpace ℝ (Fin d)) :
    ddpmBackwardStep β x s z = (Real.sqrt (1 - β))⁻¹ • (x + β • s) + Real.sqrt β • z := by rfl

theorem ddpmBackwardStep_eq_ddpmBackwardMean_add (β : ℝ)
    (x s z : EuclideanSpace ℝ (Fin d)) :
    ddpmBackwardStep β x s z = ddpmBackwardMean β x s + Real.sqrt β • z := by rfl

/-- Drift vector field $\frac{1}{2}\beta(T - t) x + \beta(T - t) s(T - t, x)$ of the time-reversed
Variance-Preserving (VP) backward SDE on $[0, T]$. -/
noncomputable def vpBackwardDrift (β : ℝ → ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((2 : ℝ)⁻¹ * β (T - t)) • x + β (T - t) • s (T - t) x

@[simp, grind =]
theorem vpBackwardDrift_def (β : ℝ → ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vpBackwardDrift β s T t x = ((2 : ℝ)⁻¹ * β (T - t)) • x + β (T - t) • s (T - t) x := by rfl

/-- For $\beta(T - t) \ge 0$, the backward VP-SDE drift satisfies
$\frac{1}{2}\beta(T - t) x + \beta(T - t) s(T - t, x)
= -f_{\mathrm{VP}}(T - t, x) + g_{\mathrm{VP}}(T - t)^2 s(T - t, x)$. -/
theorem vpBackwardDrift_eq_neg_vpForwardDrift_add {β : ℝ → ℝ}
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T t : ℝ} (x : EuclideanSpace ℝ (Fin d)) (hβ : 0 ≤ β (T - t)) :
    vpBackwardDrift β s T t x =
      -vpForwardDrift β (T - t) x + (vpDiffusion β (T - t) ^ 2) • s (T - t) x := by
  rw [sq_vpDiffusion hβ, vpBackwardDrift_def, vpForwardDrift_def, neg_smul, neg_neg]

private theorem hasDerivAt_inv_sqrt_one_sub_mul_zero (c : ℝ) :
    HasDerivAt (fun Δt : ℝ => (Real.sqrt (1 - c * Δt))⁻¹) ((2 : ℝ)⁻¹ * c) 0 := by
  have hinv := (hasDerivAt_sqrt_one_sub_mul_zero c).inv
    (by norm_num : Real.sqrt (1 - c * (0 : ℝ)) ≠ 0)
  convert hinv using 1
  norm_num

/-- The DDPM reverse conditional mean $\Delta t \mapsto \frac{1}{\sqrt{1 - \beta(T - t)\Delta t}}
(x + \beta(T - t)\Delta t \cdot s(T - t, x))$ has derivative
$\frac{1}{2}\beta(T - t) x + \beta(T - t) s(T - t, x)$ at $\Delta t = 0$. -/
theorem hasDerivAt_ddpmBackwardMean (β : ℝ → ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun Δt : ℝ => ddpmBackwardMean (β (T - t) * Δt) x (s (T - t) x))
      (vpBackwardDrift β s T t x) 0 := by
  have h1 := hasDerivAt_inv_sqrt_one_sub_mul_zero (β (T - t))
  have h2 : HasDerivAt (fun Δt : ℝ => x + (β (T - t) * Δt) • s (T - t) x)
      (β (T - t) • s (T - t) x) 0 := by
    have hmul : HasDerivAt (fun Δt : ℝ => β (T - t) * Δt) (β (T - t)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ) |>.const_mul (β (T - t)))
    simpa using (hmul.smul_const (s (T - t) x) |>.const_add x)
  have hprod : HasDerivAt
      (fun Δt : ℝ => ddpmBackwardMean (β (T - t) * Δt) x (s (T - t) x))
      ((Real.sqrt (1 - β (T - t) * 0))⁻¹ • (β (T - t) • s (T - t) x) +
        ((2 : ℝ)⁻¹ * β (T - t)) • (x + (β (T - t) * 0) • s (T - t) x)) 0 :=
    h1.smul h2
  convert hprod using 1
  simp [vpBackwardDrift, add_comm]

/-- Continuous-time Taylor limit of the DDPM reverse conditional mean:
$\lim_{\Delta t \to 0} \frac{\mathrm{ddpmBackwardMean}(\beta(T-t)\Delta t, x, s(T-t, x)) - x}
{\Delta t} = \frac{1}{2}\beta(T - t) x + \beta(T - t) s(T - t, x)$. -/
theorem tendsto_ddpmBackwardMean_vpBackwardDrift (β : ℝ → ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto
      (fun Δt : ℝ =>
        Δt⁻¹ • (ddpmBackwardMean (β (T - t) * Δt) x (s (T - t) x) - x))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (vpBackwardDrift β s T t x)) := by
  simpa using hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_ddpmBackwardMean β s T t x)

/-! ## Appendix A.2: DDIM Sampler, Parameterizations, and Continuous Update Rule -/

/-- Discrete-time DDIM update rule mapping state $x_t$ and predicted noise $\varepsilon$ at
cumulative signal products $\bar{\alpha}_s$ and $\bar{\alpha}_t$ to
$\sqrt{\bar{\alpha}_s}\left(\frac{x_t - \sqrt{1 - \bar{\alpha}_t}\,\varepsilon}
{\sqrt{\bar{\alpha}_t}}\right) + \sqrt{1 - \bar{\alpha}_s}\,\varepsilon$. -/
noncomputable def ddimDiscreteUpdate (αBar_s αBar_t : ℝ)
    (x_t ε : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Real.sqrt αBar_s • ((Real.sqrt αBar_t)⁻¹ • (x_t - Real.sqrt (1 - αBar_t) • ε)) +
    Real.sqrt (1 - αBar_s) • ε

@[simp, grind =]
theorem ddimDiscreteUpdate_def (αBar_s αBar_t : ℝ) (x_t ε : EuclideanSpace ℝ (Fin d)) :
    ddimDiscreteUpdate αBar_s αBar_t x_t ε =
      Real.sqrt αBar_s • ((Real.sqrt αBar_t)⁻¹ • (x_t - Real.sqrt (1 - αBar_t) • ε)) +
        Real.sqrt (1 - αBar_s) • ε := by rfl

/-- Clean data prediction $\hat{x}_0 = \frac{x - \sigma_t \varepsilon}{\alpha_t}$ recovered from
noisy state $x$ and predicted noise $\varepsilon$. -/
noncomputable def denoisedFromNoise (α_t σ_t : ℝ)
    (x ε : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  α_t⁻¹ • (x - σ_t • ε)

@[simp, grind =]
theorem denoisedFromNoise_def (α_t σ_t : ℝ) (x ε : EuclideanSpace ℝ (Fin d)) :
    denoisedFromNoise α_t σ_t x ε = α_t⁻¹ • (x - σ_t • ε) := by rfl

/-- Noise prediction $\varepsilon = \frac{x - \alpha_t \hat{x}_0}{\sigma_t}$ recovered from noisy
state $x$ and clean data prediction $\hat{x}_0$. -/
noncomputable def noiseFromDenoised (α_t σ_t : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  σ_t⁻¹ • (x - α_t • xHat)

@[simp, grind =]
theorem noiseFromDenoised_def (α_t σ_t : ℝ) (x xHat : EuclideanSpace ℝ (Fin d)) :
    noiseFromDenoised α_t σ_t x xHat = σ_t⁻¹ • (x - α_t • xHat) := by rfl

/-- Score approximation $s_\theta(t, x) = \frac{\alpha_t \hat{x}_0 - x}{\sigma_t^2}$ expressed in
terms of clean data prediction $\hat{x}_0$. -/
noncomputable def scoreFromDenoised (α_t σ_t : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (σ_t ^ 2)⁻¹ • (α_t • xHat - x)

@[simp, grind =]
theorem scoreFromDenoised_def (α_t σ_t : ℝ) (x xHat : EuclideanSpace ℝ (Fin d)) :
    scoreFromDenoised α_t σ_t x xHat = (σ_t ^ 2)⁻¹ • (α_t • xHat - x) := by rfl

/-- Score approximation $s_\theta(t, x) = -\frac{\varepsilon}{\sigma_t}$ expressed in terms of
predicted noise $\varepsilon$. -/
noncomputable def scoreFromNoise (σ_t : ℝ)
    (ε : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(σ_t⁻¹ • ε)

@[simp, grind =]
theorem scoreFromNoise_def (σ_t : ℝ) (ε : EuclideanSpace ℝ (Fin d)) :
    scoreFromNoise σ_t ε = -(σ_t⁻¹ • ε) := by rfl

/-- Scaled score $\sigma_t s_\theta(t, x) = \frac{\alpha_t \hat{x}_0 - x}{\sigma_t}$ expressed in
terms of clean data prediction $\hat{x}_0$. -/
noncomputable def scaledScoreFromDenoised (α_t σ_t : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  σ_t⁻¹ • (α_t • xHat - x)

@[simp, grind =]
theorem scaledScoreFromDenoised_def (α_t σ_t : ℝ) (x xHat : EuclideanSpace ℝ (Fin d)) :
    scaledScoreFromDenoised α_t σ_t x xHat = σ_t⁻¹ • (α_t • xHat - x) := by rfl

/-- `noiseFromDenoised` is the left inverse of `denoisedFromNoise` when $\alpha_t \ne 0$ and
$\sigma_t \ne 0$. -/
theorem noiseFromDenoised_denoisedFromNoise {α_t σ_t : ℝ}
    (x ε : EuclideanSpace ℝ (Fin d)) (hα : α_t ≠ 0) (hσ : σ_t ≠ 0) :
    noiseFromDenoised α_t σ_t x (denoisedFromNoise α_t σ_t x ε) = ε := by
  simp only [noiseFromDenoised, denoisedFromNoise]
  rw [smul_smul, mul_inv_cancel₀ hα, one_smul, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hσ,
    one_smul]

/-- `denoisedFromNoise` is the left inverse of `noiseFromDenoised` when $\alpha_t \ne 0$ and
$\sigma_t \ne 0$. -/
theorem denoisedFromNoise_noiseFromDenoised {α_t σ_t : ℝ}
    (x xHat : EuclideanSpace ℝ (Fin d)) (hα : α_t ≠ 0) (hσ : σ_t ≠ 0) :
    denoisedFromNoise α_t σ_t x (noiseFromDenoised α_t σ_t x xHat) = xHat := by
  simp only [denoisedFromNoise, noiseFromDenoised]
  rw [smul_smul, mul_inv_cancel₀ hσ, one_smul, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hα,
    one_smul]

/-- Equivalence between the clean-data and noise-prediction score parameterizations:
$\frac{\alpha_t \hat{x}_0 - x}{\sigma_t^2} = -\frac{\varepsilon}{\sigma_t}$ for
$\varepsilon = \frac{x - \alpha_t \hat{x}_0}{\sigma_t}$. -/
theorem scoreFromDenoised_eq_scoreFromNoise_noiseFromDenoised (α_t σ_t : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin d)) :
    scoreFromDenoised α_t σ_t x xHat =
      scoreFromNoise σ_t (noiseFromDenoised α_t σ_t x xHat) := by
  simp only [scoreFromDenoised, scoreFromNoise, noiseFromDenoised]
  rw [smul_smul, ← smul_neg, neg_sub, sq, mul_inv]

/-- The scaled score equals $\sigma_t$ times the score when $\sigma_t \ne 0$. -/
theorem scaledScoreFromDenoised_eq_smul_scoreFromDenoised {α_t σ_t : ℝ}
    (x xHat : EuclideanSpace ℝ (Fin d)) (hσ : σ_t ≠ 0) :
    scaledScoreFromDenoised α_t σ_t x xHat =
      σ_t • scoreFromDenoised α_t σ_t x xHat := by
  simp only [scaledScoreFromDenoised, scoreFromDenoised]; rw [smul_smul]; congr 1; field_simp [hσ]

/-- The scaled score is the negation of the predicted noise $\varepsilon$. -/
theorem scaledScoreFromDenoised_eq_neg_noiseFromDenoised (α_t σ_t : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin d)) :
    scaledScoreFromDenoised α_t σ_t x xHat = -noiseFromDenoised α_t σ_t x xHat := by
  simp only [scaledScoreFromDenoised, noiseFromDenoised]; rw [← smul_neg, neg_sub]

/-- Continuous-time DDIM update rule mapping state $x_t$ and clean data prediction $\hat{x}_0$
from schedule parameters $(\alpha_t, \sigma_t)$ to $(\alpha_s, \sigma_s)$:
$X_s = \frac{\sigma_s}{\sigma_t}(x_t - \alpha_t \hat{x}_0) + \alpha_s \hat{x}_0$. -/
noncomputable def ddimContinuousUpdate (α_s σ_s α_t σ_t : ℝ)
    (x_t xHat : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (σ_s / σ_t) • (x_t - α_t • xHat) + α_s • xHat

@[simp, grind =]
theorem ddimContinuousUpdate_def (α_s σ_s α_t σ_t : ℝ) (x_t xHat : EuclideanSpace ℝ (Fin d)) :
    ddimContinuousUpdate α_s σ_s α_t σ_t x_t xHat =
      (σ_s / σ_t) • (x_t - α_t • xHat) + α_s • xHat := by rfl

/-- Rearranged linear-combination form of the continuous DDIM update rule:
$X_s = \frac{\sigma_s}{\sigma_t} X_t + \left(\alpha_s - \alpha_t \frac{\sigma_s}{\sigma_t}\right)
\hat{x}_0$. -/
theorem ddimContinuousUpdate_eq_rearranged (α_s σ_s α_t σ_t : ℝ)
    (x_t xHat : EuclideanSpace ℝ (Fin d)) :
    ddimContinuousUpdate α_s σ_s α_t σ_t x_t xHat =
      (σ_s / σ_t) • x_t + (α_s - α_t * (σ_s / σ_t)) • xHat := by
  simp only [ddimContinuousUpdate]; module

/-- Evaluating the continuous DDIM update rule at $(\alpha_s, \sigma_s) = (\alpha_t, \sigma_t)$
with $\sigma_t \ne 0$ recovers $x_t$. -/
theorem ddimContinuousUpdate_self {α_t σ_t : ℝ}
    (x_t xHat : EuclideanSpace ℝ (Fin d)) (hσ : σ_t ≠ 0) :
    ddimContinuousUpdate α_t σ_t α_t σ_t x_t xHat = x_t := by
  simp [ddimContinuousUpdate, div_self hσ]

/-- Equivalence of the discrete DDIM update rule and the continuous DDIM update rule under
$\alpha = \sqrt{\bar{\alpha}}$, $\sigma = \sqrt{1 - \bar{\alpha}}$, and
$\hat{x}_0 = \mathrm{denoisedFromNoise}(\alpha_t, \sigma_t, x_t, \varepsilon)$. -/
theorem ddimDiscreteUpdate_eq_ddimContinuousUpdate {αBar_s αBar_t : ℝ}
    (x_t ε : EuclideanSpace ℝ (Fin d))
    (hα : Real.sqrt αBar_t ≠ 0) (hσ : Real.sqrt (1 - αBar_t) ≠ 0) :
    ddimDiscreteUpdate αBar_s αBar_t x_t ε =
      ddimContinuousUpdate (Real.sqrt αBar_s) (Real.sqrt (1 - αBar_s))
        (Real.sqrt αBar_t) (Real.sqrt (1 - αBar_t)) x_t
        (denoisedFromNoise (Real.sqrt αBar_t) (Real.sqrt (1 - αBar_t)) x_t ε) := by
  have hnoise := noiseFromDenoised_denoisedFromNoise x_t ε hα hσ
  rw [ddimDiscreteUpdate_def, ddimContinuousUpdate_def]
  have h1 : (Real.sqrt (1 - αBar_s) / Real.sqrt (1 - αBar_t)) •
      (x_t - Real.sqrt αBar_t •
        denoisedFromNoise (Real.sqrt αBar_t) (Real.sqrt (1 - αBar_t)) x_t ε) =
      Real.sqrt (1 - αBar_s) • ε := by
    rw [div_eq_mul_inv, mul_smul, ← noiseFromDenoised_def, hnoise]
  rw [h1, ← denoisedFromNoise_def, add_comm]

/-- Equivalence of the discrete DDIM update rule and the continuous DDIM update rule when the
noise prediction $\varepsilon$ is expressed via `noiseFromDenoised`. -/
theorem ddimDiscreteUpdate_noiseFromDenoised_eq_ddimContinuousUpdate {αBar_s αBar_t : ℝ}
    (x_t xHat : EuclideanSpace ℝ (Fin d))
    (hα : Real.sqrt αBar_t ≠ 0) (hσ : Real.sqrt (1 - αBar_t) ≠ 0) :
    ddimDiscreteUpdate αBar_s αBar_t x_t
      (noiseFromDenoised (Real.sqrt αBar_t) (Real.sqrt (1 - αBar_t)) x_t xHat) =
      ddimContinuousUpdate (Real.sqrt αBar_s) (Real.sqrt (1 - αBar_s))
        (Real.sqrt αBar_t) (Real.sqrt (1 - αBar_t)) x_t xHat := by
  rw [ddimDiscreteUpdate_eq_ddimContinuousUpdate _ _ hα hσ,
    denoisedFromNoise_noiseFromDenoised x_t xHat hα hσ]

/-! ## Appendix A.2.1: Log-SNR VP Parameterization and Derivative Analysis -/

/-- Logistic sigmoid function $\mathrm{sigmoid}(\lambda) = (1 + e^{-\lambda})^{-1}$ mapping the
log signal-to-noise ratio $\lambda$ to $\alpha_\lambda^2 \in (0, 1)$. -/
noncomputable def vpSigmoid (lam : ℝ) : ℝ := (1 + Real.exp (-lam))⁻¹

@[simp, grind =]
theorem vpSigmoid_def (lam : ℝ) : vpSigmoid lam = (1 + Real.exp (-lam))⁻¹ := by rfl

/-- Signal scale $\alpha_\lambda = \sqrt{\mathrm{sigmoid}(\lambda)}$ parameterized by log-SNR
$\lambda$. -/
noncomputable def vpAlphaOfLambda (lam : ℝ) : ℝ := Real.sqrt (vpSigmoid lam)

@[simp, grind =]
theorem vpAlphaOfLambda_def (lam : ℝ) : vpAlphaOfLambda lam = Real.sqrt (vpSigmoid lam) := by rfl

/-- Noise scale $\sigma_\lambda = \sqrt{1 - \mathrm{sigmoid}(\lambda)}$ parameterized by log-SNR
$\lambda$. -/
noncomputable def vpSigmaOfLambda (lam : ℝ) : ℝ := Real.sqrt (1 - vpSigmoid lam)

@[simp, grind =]
theorem vpSigmaOfLambda_def (lam : ℝ) :
    vpSigmaOfLambda lam = Real.sqrt (1 - vpSigmoid lam) := by rfl

theorem vpSigmoid_pos (lam : ℝ) : 0 < vpSigmoid lam := by unfold vpSigmoid; positivity

theorem one_sub_vpSigmoid (lam : ℝ) :
    1 - vpSigmoid lam = Real.exp (-lam) * vpSigmoid lam := by
  unfold vpSigmoid; have h : 1 + Real.exp (-lam) ≠ 0 := by positivity
  field_simp [h]; ring

theorem one_sub_vpSigmoid_pos (lam : ℝ) : 0 < 1 - vpSigmoid lam := by
  rw [one_sub_vpSigmoid]; exact mul_pos (Real.exp_pos _) (vpSigmoid_pos lam)

theorem vpSigmoid_lt_one (lam : ℝ) : vpSigmoid lam < 1 := by linarith [one_sub_vpSigmoid_pos lam]

theorem vpAlphaOfLambda_pos (lam : ℝ) : 0 < vpAlphaOfLambda lam :=
  Real.sqrt_pos.mpr (vpSigmoid_pos lam)

theorem vpSigmaOfLambda_pos (lam : ℝ) : 0 < vpSigmaOfLambda lam :=
  Real.sqrt_pos.mpr (one_sub_vpSigmoid_pos lam)

theorem vpAlphaOfLambda_ne_zero (lam : ℝ) : vpAlphaOfLambda lam ≠ 0 :=
  ne_of_gt (vpAlphaOfLambda_pos lam)

theorem vpSigmaOfLambda_ne_zero (lam : ℝ) : vpSigmaOfLambda lam ≠ 0 :=
  ne_of_gt (vpSigmaOfLambda_pos lam)

theorem sq_vpAlphaOfLambda (lam : ℝ) : vpAlphaOfLambda lam ^ 2 = vpSigmoid lam :=
  Real.sq_sqrt (le_of_lt (vpSigmoid_pos lam))

theorem sq_vpSigmaOfLambda (lam : ℝ) : vpSigmaOfLambda lam ^ 2 = 1 - vpSigmoid lam :=
  Real.sq_sqrt (le_of_lt (one_sub_vpSigmoid_pos lam))

/-- Variance-preserving identity $\alpha_\lambda^2 + \sigma_\lambda^2 = 1$. -/
theorem sq_vpAlphaOfLambda_add_sq_vpSigmaOfLambda (lam : ℝ) :
    vpAlphaOfLambda lam ^ 2 + vpSigmaOfLambda lam ^ 2 = 1 := by
  rw [sq_vpAlphaOfLambda, sq_vpSigmaOfLambda]; ring

theorem one_sub_sq_vpAlphaOfLambda (lam : ℝ) :
    1 - vpAlphaOfLambda lam ^ 2 = vpSigmaOfLambda lam ^ 2 := by
  linarith [sq_vpAlphaOfLambda_add_sq_vpSigmaOfLambda lam]

theorem one_sub_sq_vpSigmaOfLambda (lam : ℝ) :
    1 - vpSigmaOfLambda lam ^ 2 = vpAlphaOfLambda lam ^ 2 := by
  linarith [sq_vpAlphaOfLambda_add_sq_vpSigmaOfLambda lam]

/-- The signal-to-noise ratio $\alpha_\lambda^2 / \sigma_\lambda^2$ equals $e^\lambda$. -/
theorem sq_vpAlpha_div_sq_vpSigma (lam : ℝ) :
    vpAlphaOfLambda lam ^ 2 / vpSigmaOfLambda lam ^ 2 = Real.exp lam := by
  rw [sq_vpAlphaOfLambda, sq_vpSigmaOfLambda, one_sub_vpSigmoid, Real.exp_neg]
  have hsig : vpSigmoid lam ≠ 0 := ne_of_gt (vpSigmoid_pos lam)
  have hexp : Real.exp lam ≠ 0 := ne_of_gt (Real.exp_pos _)
  field_simp [hsig, hexp]

/-- Log-SNR identity $\log(\alpha_\lambda^2 / \sigma_\lambda^2) = \lambda$. -/
theorem log_sq_vpAlpha_div_sq_vpSigma (lam : ℝ) :
    Real.log (vpAlphaOfLambda lam ^ 2 / vpSigmaOfLambda lam ^ 2) = lam := by
  rw [sq_vpAlpha_div_sq_vpSigma, Real.log_exp]

/-- Amplitude ratio identity $\frac{\alpha_\lambda}{\sigma_\lambda} = e^{\lambda / 2}$. -/
theorem vpAlphaOfLambda_div_vpSigmaOfLambda (lam : ℝ) :
    vpAlphaOfLambda lam / vpSigmaOfLambda lam = Real.exp (lam / 2) := by
  rw [← Real.sqrt_sq (le_of_lt (vpAlphaOfLambda_pos lam)),
    ← Real.sqrt_sq (le_of_lt (vpSigmaOfLambda_pos lam)),
    ← Real.sqrt_div (sq_nonneg _), sq_vpAlpha_div_sq_vpSigma]
  have hexp : Real.exp lam = Real.exp (lam / 2) ^ 2 := by rw [sq, ← Real.exp_add, add_halves]
  rw [hexp, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]

/-- Inverse amplitude ratio identity $\frac{\sigma_\lambda}{\alpha_\lambda} = e^{-\lambda / 2}$. -/
theorem vpSigmaOfLambda_div_vpAlphaOfLambda (lam : ℝ) :
    vpSigmaOfLambda lam / vpAlphaOfLambda lam = Real.exp (-lam / 2) := by
  rw [← inv_div, vpAlphaOfLambda_div_vpSigmaOfLambda, ← Real.exp_neg, neg_div]

/-- Derivative of the logistic sigmoid function:
$\frac{\mathrm{d}}{\mathrm{d}\lambda}\mathrm{sigmoid}(\lambda)
= \mathrm{sigmoid}(\lambda)(1 - \mathrm{sigmoid}(\lambda))$. -/
theorem hasDerivAt_vpSigmoid (lam : ℝ) :
    HasDerivAt vpSigmoid (vpSigmoid lam * (1 - vpSigmoid lam)) lam := by
  have hadd : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (Real.exp (-lam) * (-1)) lam :=
    (HasDerivAt.exp (hasDerivAt_id lam).neg).const_add 1
  have hne : 1 + Real.exp (-lam) ≠ 0 := by positivity
  have hinv : HasDerivAt vpSigmoid
      (-(Real.exp (-lam) * (-1)) / (1 + Real.exp (-lam)) ^ 2) lam := hadd.inv hne
  convert hinv using 1; rw [one_sub_vpSigmoid]; unfold vpSigmoid; field_simp [hne]

/-- Derivative of $\alpha_\lambda$ with respect to log-SNR $\lambda$:
$\frac{\mathrm{d}\alpha_\lambda}{\mathrm{d}\lambda}
= \frac{1}{2}\alpha_\lambda \sigma_\lambda^2$. -/
theorem hasDerivAt_vpAlphaOfLambda (lam : ℝ) :
    HasDerivAt vpAlphaOfLambda
      ((2 : ℝ)⁻¹ * vpAlphaOfLambda lam * vpSigmaOfLambda lam ^ 2) lam := by
  have hsqrt : HasDerivAt vpAlphaOfLambda
      (vpSigmoid lam * (1 - vpSigmoid lam) / (2 * vpAlphaOfLambda lam)) lam :=
    HasDerivAt.sqrt (hasDerivAt_vpSigmoid lam) (ne_of_gt (vpSigmoid_pos lam))
  convert hsqrt using 1
  rw [sq_vpSigmaOfLambda, ← sq_vpAlphaOfLambda]
  have hα : vpAlphaOfLambda lam ≠ 0 := vpAlphaOfLambda_ne_zero lam
  field_simp [hα]

/-- Derivative of $\sigma_\lambda$ with respect to log-SNR $\lambda$:
$\frac{\mathrm{d}\sigma_\lambda}{\mathrm{d}\lambda}
= -\frac{1}{2}\sigma_\lambda \alpha_\lambda^2$. -/
theorem hasDerivAt_vpSigmaOfLambda (lam : ℝ) :
    HasDerivAt vpSigmaOfLambda
      (-((2 : ℝ)⁻¹ * vpSigmaOfLambda lam * vpAlphaOfLambda lam ^ 2)) lam := by
  have hsig : HasDerivAt (fun x : ℝ => 1 - vpSigmoid x)
      (-(vpSigmoid lam * (1 - vpSigmoid lam))) lam := (hasDerivAt_vpSigmoid lam).const_sub 1
  have hsqrt : HasDerivAt vpSigmaOfLambda
      (-(vpSigmoid lam * (1 - vpSigmoid lam)) / (2 * vpSigmaOfLambda lam)) lam :=
    HasDerivAt.sqrt hsig (ne_of_gt (one_sub_vpSigmoid_pos lam))
  convert hsqrt using 1
  rw [sq_vpAlphaOfLambda, ← sq_vpSigmaOfLambda]
  have hσ : vpSigmaOfLambda lam ≠ 0 := vpSigmaOfLambda_ne_zero lam
  field_simp [hσ]

/-- Derivative of $\frac{\alpha_\lambda}{\sigma_\lambda} = e^{\lambda / 2}$ with respect to
$\lambda$. -/
theorem hasDerivAt_vpAlpha_div_vpSigma (lam : ℝ) :
    HasDerivAt (fun μ => vpAlphaOfLambda μ / vpSigmaOfLambda μ)
      ((2 : ℝ)⁻¹ * Real.exp (lam / 2)) lam := by
  have hfun : (fun μ => vpAlphaOfLambda μ / vpSigmaOfLambda μ) =
      fun μ => Real.exp (μ / 2) := funext vpAlphaOfLambda_div_vpSigmaOfLambda
  rw [hfun]
  have hlin : HasDerivAt (fun μ : ℝ => μ / 2) (2 : ℝ)⁻¹ lam := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id lam).mul_const (2 : ℝ)⁻¹
  convert HasDerivAt.exp hlin using 1; ring

/-- Derivative of $-\frac{\sigma_\lambda}{\alpha_\lambda} = -e^{-\lambda / 2}$ with respect to
$\lambda$. -/
theorem hasDerivAt_neg_vpSigma_div_vpAlpha (lam : ℝ) :
    HasDerivAt (fun μ => -(vpSigmaOfLambda μ / vpAlphaOfLambda μ))
      ((2 : ℝ)⁻¹ * Real.exp (-lam / 2)) lam := by
  have hfun : (fun μ => -(vpSigmaOfLambda μ / vpAlphaOfLambda μ)) =
      fun μ => -Real.exp (-μ / 2) := by ext μ; rw [vpSigmaOfLambda_div_vpAlphaOfLambda]
  rw [hfun]
  have hlin : HasDerivAt (fun μ : ℝ => -μ / 2) (-(2 : ℝ)⁻¹) lam := by
    simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_id lam).neg).mul_const (2 : ℝ)⁻¹
  convert (HasDerivAt.exp hlin).neg using 1
  ring

/-- Derivative of the continuous DDIM trajectory $X_{\lambda_s}$ with respect to the target log-SNR
$\lambda_s$:
$\frac{\mathrm{d}X_{\lambda_s}}{\mathrm{d}\lambda_s}
= -\frac{1}{2}\alpha_{\lambda_s}^2 \frac{\sigma_{\lambda_s}}{\sigma_{\lambda_t}}
(X_t - \alpha_{\lambda_t}\hat{x}_0) + \frac{1}{2}\alpha_{\lambda_s}\sigma_{\lambda_s}^2 \hat{x}_0$.
-/
theorem hasDerivAt_ddimContinuousUpdate_lambda (lam_s lam_t : ℝ)
    (x_t xHat : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun lam => ddimContinuousUpdate (vpAlphaOfLambda lam) (vpSigmaOfLambda lam)
        (vpAlphaOfLambda lam_t) (vpSigmaOfLambda lam_t) x_t xHat)
      ((-((2 : ℝ)⁻¹ * vpAlphaOfLambda lam_s ^ 2 *
          (vpSigmaOfLambda lam_s / vpSigmaOfLambda lam_t))) •
          (x_t - vpAlphaOfLambda lam_t • xHat) +
        ((2 : ℝ)⁻¹ * vpAlphaOfLambda lam_s * vpSigmaOfLambda lam_s ^ 2) • xHat)
      lam_s := by
  have hσ : HasDerivAt (fun lam => vpSigmaOfLambda lam / vpSigmaOfLambda lam_t)
      (-((2 : ℝ)⁻¹ * vpAlphaOfLambda lam_s ^ 2 *
        (vpSigmaOfLambda lam_s / vpSigmaOfLambda lam_t))) lam_s := by
    convert (hasDerivAt_vpSigmaOfLambda lam_s).div_const (vpSigmaOfLambda lam_t) using 1; ring
  exact (hσ.smul_const (x_t - vpAlphaOfLambda lam_t • xHat)).add
    ((hasDerivAt_vpAlphaOfLambda lam_s).smul_const xHat)

/-- Evaluating the $\lambda_s$-derivative of the DDIM trajectory at $\lambda_s = \lambda_t$ yields
$\left.\frac{\mathrm{d}X_{\lambda_s}}{\mathrm{d}\lambda_s}\right|_{s=t}
= \frac{1}{2}(\alpha_{\lambda_t}\hat{x}_0 - \alpha_{\lambda_t}^2 X_t)$. -/
theorem hasDerivAt_ddimContinuousUpdate_lambda_self (lam_t : ℝ)
    (x_t xHat : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun lam => ddimContinuousUpdate (vpAlphaOfLambda lam) (vpSigmaOfLambda lam)
        (vpAlphaOfLambda lam_t) (vpSigmaOfLambda lam_t) x_t xHat)
      ((2 : ℝ)⁻¹ • (vpAlphaOfLambda lam_t • xHat - vpAlphaOfLambda lam_t ^ 2 • x_t))
      lam_t := by
  convert hasDerivAt_ddimContinuousUpdate_lambda lam_t lam_t x_t xHat using 1
  rw [div_self (vpSigmaOfLambda_ne_zero lam_t), ← one_sub_sq_vpAlphaOfLambda]; module

/-- First-order derivative formula for the DDIM trajectory at $\lambda_s = \lambda_t$:
$\left.\frac{\mathrm{d}X_{\lambda_s}}{\mathrm{d}\lambda_s}\right|_{s=t}
= \frac{1}{2}(\alpha_{\lambda_t}\hat{x}_0 - \alpha_{\lambda_t}^2 X_t)$. -/
theorem deriv_ddimContinuousUpdate_lambda_self (lam_t : ℝ)
    (x_t xHat : EuclideanSpace ℝ (Fin d)) :
    deriv
      (fun lam => ddimContinuousUpdate (vpAlphaOfLambda lam) (vpSigmaOfLambda lam)
        (vpAlphaOfLambda lam_t) (vpSigmaOfLambda lam_t) x_t xHat)
      lam_t =
      (2 : ℝ)⁻¹ • (vpAlphaOfLambda lam_t • xHat - vpAlphaOfLambda lam_t ^ 2 • x_t) :=
  (hasDerivAt_ddimContinuousUpdate_lambda_self lam_t x_t xHat).deriv

/-- Chain-rule derivative of $\log \alpha_{\lambda(t)}$ along a differentiable log-SNR schedule
$\lambda(t)$:
$\frac{\mathrm{d}\log \alpha_{\lambda(t)}}{\mathrm{d}t}
= \frac{1}{2}\sigma_{\lambda(t)}^2 \frac{\mathrm{d}\lambda_t}{\mathrm{d}t}$. -/
theorem hasDerivAt_log_vpAlpha_comp {lam : ℝ → ℝ} {t lam' : ℝ}
    (hlam : HasDerivAt lam lam' t) :
    HasDerivAt (fun τ => Real.log (vpAlphaOfLambda (lam τ)))
      ((2 : ℝ)⁻¹ * vpSigmaOfLambda (lam t) ^ 2 * lam') t := by
  have hα : HasDerivAt (fun τ => vpAlphaOfLambda (lam τ))
      ((2 : ℝ)⁻¹ * vpAlphaOfLambda (lam t) * vpSigmaOfLambda (lam t) ^ 2 * lam') t :=
    (hasDerivAt_vpAlphaOfLambda (lam t)).comp t hlam
  have hlog : HasDerivAt (fun τ => Real.log (vpAlphaOfLambda (lam τ)))
      ((2 : ℝ)⁻¹ * vpAlphaOfLambda (lam t) * vpSigmaOfLambda (lam t) ^ 2 * lam' /
        vpAlphaOfLambda (lam t)) t :=
    hα.log (vpAlphaOfLambda_ne_zero (lam t))
  convert hlog using 1
  have hne : vpAlphaOfLambda (lam t) ≠ 0 := vpAlphaOfLambda_ne_zero (lam t)
  field_simp [hne]

/-- Chain-rule derivative of $\sigma_{\lambda(t)}^2$ along a differentiable log-SNR schedule
$\lambda(t)$:
$\frac{\mathrm{d}\sigma_{\lambda(t)}^2}{\mathrm{d}t}
= (\sigma_{\lambda(t)}^4 - \sigma_{\lambda(t)}^2)\frac{\mathrm{d}\lambda_t}{\mathrm{d}t}$. -/
theorem hasDerivAt_sq_vpSigma_comp {lam : ℝ → ℝ} {t lam' : ℝ}
    (hlam : HasDerivAt lam lam' t) :
    HasDerivAt (fun τ => vpSigmaOfLambda (lam τ) ^ 2)
      ((vpSigmaOfLambda (lam t) ^ 4 - vpSigmaOfLambda (lam t) ^ 2) * lam') t := by
  have hfun : (fun τ => vpSigmaOfLambda (lam τ) ^ 2) =
      fun τ => 1 - vpSigmoid (lam τ) := funext fun τ => sq_vpSigmaOfLambda (lam τ)
  rw [hfun]
  have hsig : HasDerivAt (fun τ => 1 - vpSigmoid (lam τ))
      (-(vpSigmoid (lam t) * (1 - vpSigmoid (lam t))) * lam') t :=
    ((hasDerivAt_vpSigmoid (lam t)).const_sub 1).comp t hlam
  convert hsig using 1
  rw [← sq_vpSigmaOfLambda, ← sq_vpAlphaOfLambda, ← one_sub_sq_vpSigmaOfLambda]; ring

/-- Under the VP log-SNR parameterization, the general squared diffusion coefficient
$g^2(t) = \frac{\mathrm{d}\sigma_t^2}{\mathrm{d}t}
- 2\frac{\mathrm{d}\log \alpha_t}{\mathrm{d}t}\sigma_t^2$ simplifies to
$-\sigma_{\lambda(t)}^2 \frac{\mathrm{d}\lambda_t}{\mathrm{d}t}$. -/
theorem vp_gSq_from_logSNR_schedule (lam_t lam' : ℝ) :
    (vpSigmaOfLambda lam_t ^ 4 - vpSigmaOfLambda lam_t ^ 2) * lam' -
      2 * ((2 : ℝ)⁻¹ * vpSigmaOfLambda lam_t ^ 2 * lam') *
        vpSigmaOfLambda lam_t ^ 2 =
      -(vpSigmaOfLambda lam_t ^ 2 * lam') := by ring

/-- Probability flow ODE drift vector field
$f(t, x) - \frac{1}{2}g^2(t) s = \left(\frac{\mathrm{d}\log \alpha_t}{\mathrm{d}t}\right) x
- \frac{1}{2}g^2(t) s$. -/
noncomputable def probFlowODEDrift (dlogα gSq : ℝ)
    (x score : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  dlogα • x - ((2 : ℝ)⁻¹ * gSq) • score

@[simp, grind =]
theorem probFlowODEDrift_def (dlogα gSq : ℝ) (x score : EuclideanSpace ℝ (Fin d)) :
    probFlowODEDrift dlogα gSq x score = dlogα • x - ((2 : ℝ)⁻¹ * gSq) • score := by rfl

/-- Under the VP log-SNR relations $\frac{\mathrm{d}\log \alpha_t}{\mathrm{d}t}
= \frac{1}{2}\sigma_t^2 \lambda'_t$ and $g^2(t) = -\sigma_t^2 \lambda'_t$, the probability flow ODE
drift equals $\frac{1}{2}\sigma_t^2 \lambda'_t (x + s)$. -/
theorem probFlowODEDrift_vp_eq (lam_t lam' : ℝ)
    (x score : EuclideanSpace ℝ (Fin d)) :
    probFlowODEDrift ((2 : ℝ)⁻¹ * vpSigmaOfLambda lam_t ^ 2 * lam')
      (-(vpSigmaOfLambda lam_t ^ 2 * lam')) x score =
      ((2 : ℝ)⁻¹ * vpSigmaOfLambda lam_t ^ 2 * lam') • (x + score) := by
  simp only [probFlowODEDrift]; module

/-- Substituting the denoised score parameterization
$s_\theta(t, x) = \frac{\alpha_t \hat{x}_0 - x}{\sigma_t^2}$ into the VP probability flow ODE drift
yields $\frac{1}{2}\lambda'_t (\alpha_t \hat{x}_0 - \alpha_t^2 x)$, matching the
$\lambda$-derivative of the DDIM update rule at first order. -/
theorem probFlowODEDrift_vp_scoreFromDenoised_eq (lam_t lam' : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin d)) :
    probFlowODEDrift ((2 : ℝ)⁻¹ * vpSigmaOfLambda lam_t ^ 2 * lam')
      (-(vpSigmaOfLambda lam_t ^ 2 * lam')) x
      (scoreFromDenoised (vpAlphaOfLambda lam_t) (vpSigmaOfLambda lam_t) x xHat) =
      lam' • ((2 : ℝ)⁻¹ •
        (vpAlphaOfLambda lam_t • xHat - vpAlphaOfLambda lam_t ^ 2 • x)) := by
  rw [probFlowODEDrift_vp_eq, scoreFromDenoised_def]
  have hσ2 : vpSigmaOfLambda lam_t ^ 2 ≠ 0 := pow_ne_zero 2 (vpSigmaOfLambda_ne_zero lam_t)
  have hcancel :
      ((2 : ℝ)⁻¹ * vpSigmaOfLambda lam_t ^ 2 * lam') •
        (x + (vpSigmaOfLambda lam_t ^ 2)⁻¹ • (vpAlphaOfLambda lam_t • xHat - x)) =
      ((2 : ℝ)⁻¹ * vpSigmaOfLambda lam_t ^ 2 * lam') • x +
        ((2 : ℝ)⁻¹ * lam') • (vpAlphaOfLambda lam_t • xHat - x) := by
    rw [smul_add, smul_smul]; congr 2
    rw [mul_right_comm, mul_assoc (2 : ℝ)⁻¹, mul_inv_cancel₀ hσ2, mul_one]
  rw [hcancel, ← one_sub_sq_vpAlphaOfLambda]; module

/-! ## Appendix A.2.2: Exponential Integrator Derivations (a) and (b) -/

private theorem hasDerivAt_inv_vpSigmaOfLambda (lam : ℝ) :
    HasDerivAt (fun μ => (vpSigmaOfLambda μ)⁻¹)
      ((2 : ℝ)⁻¹ * (vpSigmaOfLambda lam)⁻¹ * vpAlphaOfLambda lam ^ 2) lam := by
  convert (hasDerivAt_vpSigmaOfLambda lam).inv (vpSigmaOfLambda_ne_zero lam) using 1
  have hσ : vpSigmaOfLambda lam ≠ 0 := vpSigmaOfLambda_ne_zero lam
  field_simp [hσ]

private theorem hasDerivAt_inv_vpAlphaOfLambda (lam : ℝ) :
    HasDerivAt (fun μ => (vpAlphaOfLambda μ)⁻¹)
      (-((2 : ℝ)⁻¹ * (vpAlphaOfLambda lam)⁻¹ * vpSigmaOfLambda lam ^ 2)) lam := by
  convert (hasDerivAt_vpAlphaOfLambda lam).inv (vpAlphaOfLambda_ne_zero lam) using 1
  have hα : vpAlphaOfLambda lam ≠ 0 := vpAlphaOfLambda_ne_zero lam
  field_simp [hα]

/-- **Exponential Integrator Derivation (a) — Differential Step**:
If a trajectory $X : \mathbb{R} \to \mathbb{R}^d$ satisfies the probability flow ODE with constant
clean-data prediction $\hat{x}_0$,
$\frac{\mathrm{d}X_\lambda}{\mathrm{d}\lambda} + \frac{1}{2}\alpha_\lambda^2 X_\lambda
= \frac{1}{2}\alpha_\lambda \hat{x}_0$,
then $\sigma_\lambda^{-1} X_\lambda$ has derivative
$\frac{\mathrm{d}}{\mathrm{d}\lambda}\left(\frac{\alpha_\lambda}{\sigma_\lambda}\right)\hat{x}_0
= \frac{1}{2}e^{\lambda / 2}\hat{x}_0$. -/
theorem hasDerivAt_inv_vpSigma_smul_of_denoisedODE
    {X : ℝ → EuclideanSpace ℝ (Fin d)} {X' : EuclideanSpace ℝ (Fin d)}
    {xHat : EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    (hX : HasDerivAt X X' lam)
    (hODE : X' + ((2 : ℝ)⁻¹ * vpAlphaOfLambda lam ^ 2) • X lam =
      ((2 : ℝ)⁻¹ * vpAlphaOfLambda lam) • xHat) :
    HasDerivAt (fun μ => (vpSigmaOfLambda μ)⁻¹ • X μ)
      (((2 : ℝ)⁻¹ * Real.exp (lam / 2)) • xHat) lam := by
  convert (hasDerivAt_inv_vpSigmaOfLambda lam).smul hX using 1
  rw [eq_sub_of_add_eq hODE, ← vpAlphaOfLambda_div_vpSigmaOfLambda]
  have hstep :
      (vpSigmaOfLambda lam)⁻¹ • (((2 : ℝ)⁻¹ * vpAlphaOfLambda lam) • xHat -
        ((2 : ℝ)⁻¹ * vpAlphaOfLambda lam ^ 2) • X lam) +
      ((2 : ℝ)⁻¹ * (vpSigmaOfLambda lam)⁻¹ * vpAlphaOfLambda lam ^ 2) • X lam =
      ((vpSigmaOfLambda lam)⁻¹ * ((2 : ℝ)⁻¹ * vpAlphaOfLambda lam)) • xHat := by module
  rw [hstep]; congr 1; ring

/-- The continuous DDIM trajectory $X(\lambda) = \mathrm{ddimContinuousUpdate}(\alpha_\lambda,
\sigma_\lambda, \alpha_{\lambda_t}, \sigma_{\lambda_t}, X_t, \hat{x}_0)$ satisfies the
constant-denoised probability flow ODE
$\frac{\mathrm{d}X_\lambda}{\mathrm{d}\lambda}
= \frac{1}{2}(\alpha_\lambda \hat{x}_0 - \alpha_\lambda^2 X_\lambda)$ for every
$\lambda \in \mathbb{R}$. -/
theorem hasDerivAt_ddimContinuousUpdate_satisfies_denoisedODE
    (lam_t : ℝ) (x_t xHat : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    let X := fun μ => ddimContinuousUpdate (vpAlphaOfLambda μ) (vpSigmaOfLambda μ)
      (vpAlphaOfLambda lam_t) (vpSigmaOfLambda lam_t) x_t xHat
    HasDerivAt X
      ((2 : ℝ)⁻¹ • (vpAlphaOfLambda lam • xHat - vpAlphaOfLambda lam ^ 2 • X lam))
      lam := by
  intro X
  convert hasDerivAt_ddimContinuousUpdate_lambda lam lam_t x_t xHat using 1
  dsimp [X, ddimContinuousUpdate]
  rw [← one_sub_sq_vpAlphaOfLambda]; module

/-- **Exponential Integrator Derivation (a) — Integrated Form and DDIM Recovery**:
If $X : \mathbb{R} \to \mathbb{R}^d$ satisfies the probability flow ODE with constant clean-data
prediction $\hat{x}_0$ on $\mathbb{R}$, then for all $\lambda_t, \lambda_s \in \mathbb{R}$,
$\sigma_{\lambda_s}^{-1} X_{\lambda_s} - \sigma_{\lambda_t}^{-1} X_{\lambda_t}
= \left(\frac{\alpha_{\lambda_s}}{\sigma_{\lambda_s}}
- \frac{\alpha_{\lambda_t}}{\sigma_{\lambda_t}}\right)\hat{x}_0$
and $X_{\lambda_s} = \mathrm{ddimContinuousUpdate}(\alpha_{\lambda_s}, \sigma_{\lambda_s},
\alpha_{\lambda_t}, \sigma_{\lambda_t}, X_{\lambda_t}, \hat{x}_0)$. -/
theorem ddim_exponential_integrator_from_const_denoised
    {X : ℝ → EuclideanSpace ℝ (Fin d)} {X' : ℝ → EuclideanSpace ℝ (Fin d)}
    {xHat : EuclideanSpace ℝ (Fin d)}
    (hX : ∀ lam, HasDerivAt X (X' lam) lam)
    (hODE : ∀ lam, X' lam + ((2 : ℝ)⁻¹ * vpAlphaOfLambda lam ^ 2) • X lam =
      ((2 : ℝ)⁻¹ * vpAlphaOfLambda lam) • xHat)
    (lam_t lam_s : ℝ) :
    (vpSigmaOfLambda lam_s)⁻¹ • X lam_s - (vpSigmaOfLambda lam_t)⁻¹ • X lam_t =
      (vpAlphaOfLambda lam_s / vpSigmaOfLambda lam_s -
        vpAlphaOfLambda lam_t / vpSigmaOfLambda lam_t) • xHat ∧
    X lam_s = ddimContinuousUpdate (vpAlphaOfLambda lam_s) (vpSigmaOfLambda lam_s)
      (vpAlphaOfLambda lam_t) (vpSigmaOfLambda lam_t) (X lam_t) xHat := by
  let F : ℝ → EuclideanSpace ℝ (Fin d) := fun μ =>
    (vpSigmaOfLambda μ)⁻¹ • X μ - (vpAlphaOfLambda μ / vpSigmaOfLambda μ) • xHat
  have hF_deriv : ∀ μ, HasDerivAt F 0 μ := fun μ => by
    have hsub : HasDerivAt F
        (((2 : ℝ)⁻¹ * Real.exp (μ / 2)) • xHat -
          ((2 : ℝ)⁻¹ * Real.exp (μ / 2)) • xHat) μ :=
      (hasDerivAt_inv_vpSigma_smul_of_denoisedODE (hX μ) (hODE μ)).sub
        ((hasDerivAt_vpAlpha_div_vpSigma μ).smul_const xHat)
    rwa [sub_self] at hsub
  have hF_const : F lam_s = F lam_t :=
    is_const_of_deriv_eq_zero (fun μ => (hF_deriv μ).differentiableAt)
      (fun μ => (hF_deriv μ).deriv) lam_s lam_t
  have hdiff :
      (vpSigmaOfLambda lam_s)⁻¹ • X lam_s - (vpSigmaOfLambda lam_t)⁻¹ • X lam_t =
        (vpAlphaOfLambda lam_s / vpSigmaOfLambda lam_s -
          vpAlphaOfLambda lam_t / vpSigmaOfLambda lam_t) • xHat := by
    rw [← sub_add_cancel ((vpSigmaOfLambda lam_s)⁻¹ • X lam_s)
      ((vpAlphaOfLambda lam_s / vpSigmaOfLambda lam_s) • xHat)]
    change F lam_s + (vpAlphaOfLambda lam_s / vpSigmaOfLambda lam_s) • xHat -
      (vpSigmaOfLambda lam_t)⁻¹ • X lam_t = _
    rw [hF_const]; dsimp [F]; module
  refine ⟨hdiff, ?_⟩
  have hmul := congrArg (fun v : EuclideanSpace ℝ (Fin d) => vpSigmaOfLambda lam_s • v) hdiff
  have hσs : vpSigmaOfLambda lam_s ≠ 0 := vpSigmaOfLambda_ne_zero lam_s
  have hLHS : vpSigmaOfLambda lam_s •
      ((vpSigmaOfLambda lam_s)⁻¹ • X lam_s - (vpSigmaOfLambda lam_t)⁻¹ • X lam_t) =
      X lam_s - (vpSigmaOfLambda lam_s / vpSigmaOfLambda lam_t) • X lam_t := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hσs, one_smul, smul_smul, ← div_eq_mul_inv]
  have hRHS : vpSigmaOfLambda lam_s •
      ((vpAlphaOfLambda lam_s / vpSigmaOfLambda lam_s -
        vpAlphaOfLambda lam_t / vpSigmaOfLambda lam_t) • xHat) =
      (vpAlphaOfLambda lam_s -
        vpAlphaOfLambda lam_t * (vpSigmaOfLambda lam_s / vpSigmaOfLambda lam_t)) • xHat := by
    rw [smul_smul]; congr 1; field_simp [hσs]
  rw [hLHS, hRHS] at hmul
  rw [sub_eq_iff_eq_add.mp hmul, ddimContinuousUpdate_eq_rearranged, add_comm]

/-- **Exponential Integrator Derivation (b) — Differential Step**:
If a trajectory $X : \mathbb{R} \to \mathbb{R}^d$ satisfies the probability flow ODE with constant
scaled score $c_{\mathrm{score}}$,
$\frac{\mathrm{d}X_\lambda}{\mathrm{d}\lambda}
= \frac{1}{2}\sigma_\lambda^2 (X_\lambda + \sigma_\lambda^{-1} c_{\mathrm{score}})$,
then $\alpha_\lambda^{-1} X_\lambda$ has derivative
$\frac{\mathrm{d}}{\mathrm{d}\lambda}\left(-\frac{\sigma_\lambda}{\alpha_\lambda}\right)
c_{\mathrm{score}} = \frac{1}{2}e^{-\lambda / 2} c_{\mathrm{score}}$. -/
theorem hasDerivAt_inv_vpAlpha_smul_of_scaledScoreODE
    {X : ℝ → EuclideanSpace ℝ (Fin d)} {X' : EuclideanSpace ℝ (Fin d)}
    {cScore : EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    (hX : HasDerivAt X X' lam)
    (hODE : X' = ((2 : ℝ)⁻¹ * vpSigmaOfLambda lam ^ 2) •
      (X lam + (vpSigmaOfLambda lam)⁻¹ • cScore)) :
    HasDerivAt (fun μ => (vpAlphaOfLambda μ)⁻¹ • X μ)
      (((2 : ℝ)⁻¹ * Real.exp (-lam / 2)) • cScore) lam := by
  convert (hasDerivAt_inv_vpAlphaOfLambda lam).smul hX using 1
  rw [hODE, ← vpSigmaOfLambda_div_vpAlphaOfLambda]
  have hσ : vpSigmaOfLambda lam ≠ 0 := vpSigmaOfLambda_ne_zero lam
  have hsimp :
      ((2 : ℝ)⁻¹ * vpSigmaOfLambda lam ^ 2) • (X lam + (vpSigmaOfLambda lam)⁻¹ • cScore) =
      ((2 : ℝ)⁻¹ * vpSigmaOfLambda lam ^ 2) • X lam +
        ((2 : ℝ)⁻¹ * vpSigmaOfLambda lam) • cScore := by
    rw [smul_add, smul_smul]; congr 2; field_simp [hσ]
  rw [hsimp]
  have hstep :
      (vpAlphaOfLambda lam)⁻¹ • (((2 : ℝ)⁻¹ * vpSigmaOfLambda lam ^ 2) • X lam +
        ((2 : ℝ)⁻¹ * vpSigmaOfLambda lam) • cScore) +
      (-((2 : ℝ)⁻¹ * (vpAlphaOfLambda lam)⁻¹ * vpSigmaOfLambda lam ^ 2)) • X lam =
      ((vpAlphaOfLambda lam)⁻¹ * ((2 : ℝ)⁻¹ * vpSigmaOfLambda lam)) • cScore := by module
  rw [hstep]; congr 1; ring

/-- The continuous DDIM trajectory $X(\lambda) = \mathrm{ddimContinuousUpdate}(\alpha_\lambda,
\sigma_\lambda, \alpha_{\lambda_t}, \sigma_{\lambda_t}, X_t, \hat{x}_0)$ also satisfies the
constant-scaled-score probability flow ODE
$\frac{\mathrm{d}X_\lambda}{\mathrm{d}\lambda}
= \frac{1}{2}\sigma_\lambda^2 (X_\lambda + \sigma_\lambda^{-1} c_{\mathrm{score}})$
with $c_{\mathrm{score}} = \sigma_{\lambda_t}^{-1}(\alpha_{\lambda_t}\hat{x}_0 - X_t)$ for every
$\lambda \in \mathbb{R}$. -/
theorem hasDerivAt_ddimContinuousUpdate_satisfies_scaledScoreODE
    (lam_t : ℝ) (x_t xHat : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    let X := fun μ => ddimContinuousUpdate (vpAlphaOfLambda μ) (vpSigmaOfLambda μ)
      (vpAlphaOfLambda lam_t) (vpSigmaOfLambda lam_t) x_t xHat
    let cScore := scaledScoreFromDenoised (vpAlphaOfLambda lam_t) (vpSigmaOfLambda lam_t)
      x_t xHat
    HasDerivAt X
      (((2 : ℝ)⁻¹ * vpSigmaOfLambda lam ^ 2) •
        (X lam + (vpSigmaOfLambda lam)⁻¹ • cScore))
      lam := by
  intro X cScore
  convert hasDerivAt_ddimContinuousUpdate_lambda lam lam_t x_t xHat using 1
  dsimp [X, cScore, ddimContinuousUpdate, scaledScoreFromDenoised]
  have hσ : vpSigmaOfLambda lam ≠ 0 := vpSigmaOfLambda_ne_zero lam
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  have hcoeff1 : ((2 : ℝ)⁻¹ * vpSigmaOfLambda lam ^ 2) *
      (vpSigmaOfLambda lam / vpSigmaOfLambda lam_t) =
      (2 : ℝ)⁻¹ * vpSigmaOfLambda lam ^ 3 / vpSigmaOfLambda lam_t := by ring
  have hcoeff2 : ((2 : ℝ)⁻¹ * vpSigmaOfLambda lam ^ 2) *
      (vpSigmaOfLambda lam)⁻¹ * (vpSigmaOfLambda lam_t)⁻¹ =
      (2 : ℝ)⁻¹ * vpSigmaOfLambda lam / vpSigmaOfLambda lam_t := by field_simp [hσ]
  rw [hcoeff1, hcoeff2, ← one_sub_sq_vpSigmaOfLambda]; module

/-- **Exponential Integrator Derivation (b) — Integrated Form and DDIM Recovery**:
If $X : \mathbb{R} \to \mathbb{R}^d$ satisfies the probability flow ODE on $\mathbb{R}$ with
constant scaled score
$c_{\mathrm{score}} = \frac{\alpha_{\lambda_t}\hat{x}_0 - X_{\lambda_t}}{\sigma_{\lambda_t}}$,
then for all $\lambda_t, \lambda_s \in \mathbb{R}$,
$\alpha_{\lambda_s}^{-1} X_{\lambda_s} - \alpha_{\lambda_t}^{-1} X_{\lambda_t}
= \left(-\frac{\sigma_{\lambda_s}}{\alpha_{\lambda_s}}
+ \frac{\sigma_{\lambda_t}}{\alpha_{\lambda_t}}\right) c_{\mathrm{score}}$
and once again
$X_{\lambda_s} = \mathrm{ddimContinuousUpdate}(\alpha_{\lambda_s}, \sigma_{\lambda_s},
\alpha_{\lambda_t}, \sigma_{\lambda_t}, X_{\lambda_t}, \hat{x}_0)$. -/
theorem ddim_exponential_integrator_from_const_scaledScore
    {X : ℝ → EuclideanSpace ℝ (Fin d)} {X' : ℝ → EuclideanSpace ℝ (Fin d)}
    {xHat : EuclideanSpace ℝ (Fin d)} {lam_t : ℝ}
    (hX : ∀ lam, HasDerivAt X (X' lam) lam)
    (hODE : ∀ lam, X' lam = ((2 : ℝ)⁻¹ * vpSigmaOfLambda lam ^ 2) •
      (X lam + (vpSigmaOfLambda lam)⁻¹ •
        scaledScoreFromDenoised (vpAlphaOfLambda lam_t) (vpSigmaOfLambda lam_t)
          (X lam_t) xHat))
    (lam_s : ℝ) :
    (vpAlphaOfLambda lam_s)⁻¹ • X lam_s - (vpAlphaOfLambda lam_t)⁻¹ • X lam_t =
      (-(vpSigmaOfLambda lam_s / vpAlphaOfLambda lam_s) +
        vpSigmaOfLambda lam_t / vpAlphaOfLambda lam_t) •
        scaledScoreFromDenoised (vpAlphaOfLambda lam_t) (vpSigmaOfLambda lam_t)
          (X lam_t) xHat ∧
    X lam_s = ddimContinuousUpdate (vpAlphaOfLambda lam_s) (vpSigmaOfLambda lam_s)
      (vpAlphaOfLambda lam_t) (vpSigmaOfLambda lam_t) (X lam_t) xHat := by
  let cScore :=
    scaledScoreFromDenoised (vpAlphaOfLambda lam_t) (vpSigmaOfLambda lam_t) (X lam_t) xHat
  let F : ℝ → EuclideanSpace ℝ (Fin d) := fun μ =>
    (vpAlphaOfLambda μ)⁻¹ • X μ - (-(vpSigmaOfLambda μ / vpAlphaOfLambda μ)) • cScore
  have hF_deriv : ∀ μ, HasDerivAt F 0 μ := fun μ => by
    have hsub : HasDerivAt F
        (((2 : ℝ)⁻¹ * Real.exp (-μ / 2)) • cScore -
          ((2 : ℝ)⁻¹ * Real.exp (-μ / 2)) • cScore) μ :=
      (hasDerivAt_inv_vpAlpha_smul_of_scaledScoreODE (hX μ) (hODE μ)).sub
        ((hasDerivAt_neg_vpSigma_div_vpAlpha μ).smul_const cScore)
    rwa [sub_self] at hsub
  have hF_const : F lam_s = F lam_t :=
    is_const_of_deriv_eq_zero (fun μ => (hF_deriv μ).differentiableAt)
      (fun μ => (hF_deriv μ).deriv) lam_s lam_t
  have hdiff :
      (vpAlphaOfLambda lam_s)⁻¹ • X lam_s - (vpAlphaOfLambda lam_t)⁻¹ • X lam_t =
        (-(vpSigmaOfLambda lam_s / vpAlphaOfLambda lam_s) +
          vpSigmaOfLambda lam_t / vpAlphaOfLambda lam_t) • cScore := by
    rw [← sub_add_cancel ((vpAlphaOfLambda lam_s)⁻¹ • X lam_s)
      ((-(vpSigmaOfLambda lam_s / vpAlphaOfLambda lam_s)) • cScore)]
    change F lam_s + (-(vpSigmaOfLambda lam_s / vpAlphaOfLambda lam_s)) • cScore -
      (vpAlphaOfLambda lam_t)⁻¹ • X lam_t = _
    rw [hF_const]; dsimp [F]; module
  refine ⟨hdiff, ?_⟩
  have hmul := congrArg (fun v : EuclideanSpace ℝ (Fin d) => vpAlphaOfLambda lam_s • v) hdiff
  dsimp [cScore, scaledScoreFromDenoised] at hmul
  have hαs : vpAlphaOfLambda lam_s ≠ 0 := vpAlphaOfLambda_ne_zero lam_s
  have hαt : vpAlphaOfLambda lam_t ≠ 0 := vpAlphaOfLambda_ne_zero lam_t
  have hσt : vpSigmaOfLambda lam_t ≠ 0 := vpSigmaOfLambda_ne_zero lam_t
  have hLHS : vpAlphaOfLambda lam_s •
      ((vpAlphaOfLambda lam_s)⁻¹ • X lam_s - (vpAlphaOfLambda lam_t)⁻¹ • X lam_t) =
      X lam_s - (vpAlphaOfLambda lam_s / vpAlphaOfLambda lam_t) • X lam_t := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hαs, one_smul, smul_smul, ← div_eq_mul_inv]
  have hRHS : vpAlphaOfLambda lam_s •
      ((-(vpSigmaOfLambda lam_s / vpAlphaOfLambda lam_s) +
        vpSigmaOfLambda lam_t / vpAlphaOfLambda lam_t) •
        ((vpSigmaOfLambda lam_t)⁻¹ • (vpAlphaOfLambda lam_t • xHat - X lam_t))) =
      (-(vpSigmaOfLambda lam_s / vpSigmaOfLambda lam_t) +
        vpAlphaOfLambda lam_s / vpAlphaOfLambda lam_t) •
        (vpAlphaOfLambda lam_t • xHat - X lam_t) := by
    rw [smul_smul, smul_smul]; congr 1; field_simp [hαs, hαt, hσt]
  rw [hLHS, hRHS] at hmul
  have hsolve : X lam_s =
      (vpAlphaOfLambda lam_s / vpAlphaOfLambda lam_t) • X lam_t +
      (-(vpSigmaOfLambda lam_s / vpSigmaOfLambda lam_t) +
        vpAlphaOfLambda lam_s / vpAlphaOfLambda lam_t) •
        (vpAlphaOfLambda lam_t • xHat - X lam_t) := by
    rw [sub_eq_iff_eq_add.mp hmul, add_comm]
  rw [hsolve, ddimContinuousUpdate_eq_rearranged]
  have hcomb :
      (vpAlphaOfLambda lam_s / vpAlphaOfLambda lam_t) • X lam_t +
      (-(vpSigmaOfLambda lam_s / vpSigmaOfLambda lam_t) +
        vpAlphaOfLambda lam_s / vpAlphaOfLambda lam_t) •
        (vpAlphaOfLambda lam_t • xHat - X lam_t) =
      (vpSigmaOfLambda lam_s / vpSigmaOfLambda lam_t) • X lam_t +
        ((-(vpSigmaOfLambda lam_s / vpSigmaOfLambda lam_t) +
          vpAlphaOfLambda lam_s / vpAlphaOfLambda lam_t) * vpAlphaOfLambda lam_t) • xHat := by
    module
  rw [hcomb]; congr 2; field_simp [hαt, hσt]; ring

end Papers.arxiv_2502_01819
