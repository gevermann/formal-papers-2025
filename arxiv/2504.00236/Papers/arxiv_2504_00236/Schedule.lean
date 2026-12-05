module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darshan Gadginmath, Fabio Pasqualetti,
   "Dynamics-aware Diffusion Models for Planning and Control", arXiv:2504.00236 (v1),
   https://arxiv.org/abs/2504.00236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

/-!
# DDPM Variance Schedules, Posterior Mean, and Gaussian Transition Laws

This module formalizes the denoising diffusion probabilistic model (DDPM) preliminaries from
Section II.A of Gadginmath and Pasqualetti (`arXiv:2504.00236v1`):

1. **Variance schedules `(C1)`–`(C3)`**: boundary conditions $\beta_0 = 0, \beta_L = 1$, unit
   interval bounds $\beta_i \in [0, 1]$, monotonicity $\beta_i \le \beta_{i+1}$, and verification
   that the linear schedule $\beta_i = i / L$ satisfies `(C1)`–`(C3)`.
2. **Signal retention and cumulative products**: $\alpha_i = 1 - \beta_i$ and
   $\bar{\alpha}_i = \prod_{s=1}^i \alpha_s$, including $\bar{\alpha}_0 = 1$,
   $0 \le \bar{\alpha}_i \le 1$, antitonicity in $i$, and $\bar{\alpha}_L = 0$.
3. **Posterior conditional mean and Gaussian transitions**: the DDPM posterior conditional mean
   $\mu_q(\tau_i, \tau_0, i)$, its noise-reparameterization identity, and the forward/reverse
   multivariate Gaussian transition laws on `EuclideanSpace ℝ ι`.

## Main declarations

- `Papers.arxiv_2504_00236.IsVarianceSchedule`
- `Papers.arxiv_2504_00236.linearSchedule`
- `Papers.arxiv_2504_00236.isVarianceSchedule_linearSchedule`
- `Papers.arxiv_2504_00236.signalRetention`
- `Papers.arxiv_2504_00236.cumSignalRetention`
- `Papers.arxiv_2504_00236.ddpmPosteriorMean`
- `Papers.arxiv_2504_00236.ddpmPosteriorMean_reparam`
- `Papers.arxiv_2504_00236.ddpmForwardLaw`
- `Papers.arxiv_2504_00236.ddpmReverseLaw`

## Source correspondence

- `main.tex` (`\label{sec:bgrnd}`, Subsection II.A):
  - Conditions `\label{condition:init}`, `\label{condition:increasing}`:
    `IsVarianceSchedule`, `isVarianceSchedule_linearSchedule`.
  - Forward/reverse Gaussian transitions and $\alpha_i, \bar{\alpha}_i$:
    `signalRetention`, `cumSignalRetention`, `ddpmForwardLaw`, `ddpmReverseLaw`.
  - Conditional posterior mean $\mu_q(\tau_{i-1} \mid \tau_i, \tau_0)$:
    `ddpmPosteriorMean`, `ddpmPosteriorMean_reparam`, `ddpmPosteriorMean_noiseless`.

## Formalization Notes

- In `main.tex` (Section III.A, line 308), the prose states
  "$1 - \bar{\alpha}_i \to 1$ as $i \to 0$", whereas under `(C1)`–`(C3)` we have
  $\bar{\alpha}_0 = 1$ (so $1 - \bar{\alpha}_0 = 0$) and $\bar{\alpha}_L = 0$ (so
  $1 - \bar{\alpha}_L = 1$). Both exact boundary identities are proved below.
-/

@[expose] public section

namespace Papers.arxiv_2504_00236

/-! ### Variance schedules `(C1)`–`(C3)` -/

/-- A noise variance schedule $\beta : \mathbb{N} \to \mathbb{R}$ over $L$ diffusion steps
satisfies `(C1)` boundary values $\beta_0 = 0$ and $\beta_L = 1$, `(C2)` unit-interval bounds
$\beta_i \in [0, 1]$ for $i \le L$, and `(C3)` monotonicity $\beta_i \le \beta_{i+1}$ for
$i < L$. -/
structure IsVarianceSchedule (L : ℕ) (β : ℕ → ℝ) : Prop where
  /-- `(C1a)` Initial noise scale vanishes: $\beta_0 = 0$. -/
  beta_zero : β 0 = 0
  /-- `(C1b)` Final noise scale equals one: $\beta_L = 1$. -/
  beta_last : β L = 1
  /-- `(C2a)` Nonnegativity of noise scales for $i \le L$. -/
  nonneg : ∀ i ≤ L, 0 ≤ β i
  /-- `(C2b)` Upper bound by one for $i \le L$. -/
  le_one : ∀ i ≤ L, β i ≤ 1
  /-- `(C3)` Monotonicity of the noise schedule for $i < L$. -/
  mono : ∀ i < L, β i ≤ β (i + 1)

/-- Unfolding characterization of `IsVarianceSchedule`. -/
@[simp, grind =]
theorem isVarianceSchedule_iff (L : ℕ) (β : ℕ → ℝ) :
    IsVarianceSchedule L β ↔
      β 0 = 0 ∧ β L = 1 ∧ (∀ i ≤ L, 0 ≤ β i) ∧ (∀ i ≤ L, β i ≤ 1) ∧
        (∀ i < L, β i ≤ β (i + 1)) :=
  ⟨fun h ↦ ⟨h.beta_zero, h.beta_last, h.nonneg, h.le_one, h.mono⟩,
    fun ⟨h0, hL, hnn, hle, hm⟩ ↦ ⟨h0, hL, hnn, hle, hm⟩⟩

/-- Order-preserving monotonicity of a variance schedule across arbitrary indices `i ≤ j ≤ L`. -/
theorem IsVarianceSchedule.monotoneOn {L : ℕ} {β : ℕ → ℝ} (hβ : IsVarianceSchedule L β)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) : β i ≤ β j := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi
    exact le_rfl
  | succ k ih =>
    rcases Nat.of_le_succ hij with hik | rfl
    · exact (ih hik (Nat.le_of_succ_le hj)).trans (hβ.mono k (Nat.lt_of_succ_le hj))
    · exact le_rfl

/-- The linear variance schedule $\beta_i = i / L$ for an $L$-step diffusion process. -/
noncomputable def linearSchedule (L : ℕ) (i : ℕ) : ℝ :=
  (i : ℝ) / (L : ℝ)

/-- Definitional unfolding of `linearSchedule`. -/
theorem linearSchedule_def (L i : ℕ) : linearSchedule L i = (i : ℝ) / (L : ℝ) := rfl

/-- At step `0`, the linear variance schedule vanishes. -/
@[simp]
lemma linearSchedule_zero (L : ℕ) : linearSchedule L 0 = 0 := by
  simp [linearSchedule]

/-- At step `L > 0`, the linear variance schedule equals `1`. -/
@[simp]
lemma linearSchedule_self {L : ℕ} (hL : 0 < L) : linearSchedule L L = 1 := by
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  simp [linearSchedule, hL']

/-- For any positive horizon `L > 0`, the linear schedule $\beta_i = i / L$ satisfies
conditions `(C1)`–`(C3)`. -/
theorem isVarianceSchedule_linearSchedule {L : ℕ} (hL : 0 < L) :
    IsVarianceSchedule L (linearSchedule L) where
  beta_zero := linearSchedule_zero L
  beta_last := linearSchedule_self hL
  nonneg i _ := by
    unfold linearSchedule
    positivity
  le_one i hi := by
    unfold linearSchedule
    have hL' : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    rw [div_le_one hL']
    exact Nat.cast_le.mpr hi
  mono i _ := by
    unfold linearSchedule
    have hL' : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    gcongr
    exact Nat.le_succ i

/-! ### Signal retention factors $\alpha_i$ and cumulative products $\bar{\alpha}_i$ -/

/-- One-step signal retention factor $\alpha_i = 1 - \beta_i$. -/
def signalRetention (β : ℕ → ℝ) (i : ℕ) : ℝ :=
  1 - β i

/-- Definitional unfolding of `signalRetention`. -/
theorem signalRetention_def (β : ℕ → ℝ) (i : ℕ) : signalRetention β i = 1 - β i := rfl

/-- At index `0`, $\alpha_0 = 1$ under `(C1)`. -/
lemma signalRetention_zero {L : ℕ} {β : ℕ → ℝ} (hβ : IsVarianceSchedule L β) :
    signalRetention β 0 = 1 := by
  simp [signalRetention, hβ.beta_zero]

/-- At the final step `L`, $\alpha_L = 0$ under `(C1)`. -/
lemma signalRetention_last {L : ℕ} {β : ℕ → ℝ} (hβ : IsVarianceSchedule L β) :
    signalRetention β L = 0 := by
  simp [signalRetention, hβ.beta_last]

/-- Nonnegativity of $\alpha_i = 1 - \beta_i$ for $i \le L$. -/
theorem signalRetention_nonneg {L : ℕ} {β : ℕ → ℝ} (hβ : IsVarianceSchedule L β)
    {i : ℕ} (hi : i ≤ L) : 0 ≤ signalRetention β i :=
  sub_nonneg.mpr (hβ.le_one i hi)

/-- Upper bound $\alpha_i \le 1$ for $i \le L$. -/
theorem signalRetention_le_one {L : ℕ} {β : ℕ → ℝ} (hβ : IsVarianceSchedule L β)
    {i : ℕ} (hi : i ≤ L) : signalRetention β i ≤ 1 :=
  sub_le_self 1 (hβ.nonneg i hi)

/-- Cumulative signal retention product $\bar{\alpha}_i = \prod_{s=1}^i (1 - \beta_s)$. -/
def cumSignalRetention (β : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∏ s ∈ Finset.range i, signalRetention β (s + 1)

/-- Definitional unfolding of `cumSignalRetention`. -/
theorem cumSignalRetention_def (β : ℕ → ℝ) (i : ℕ) :
    cumSignalRetention β i = ∏ s ∈ Finset.range i, signalRetention β (s + 1) := rfl

/-- At step `0`, the empty cumulative product equals `1`: $\bar{\alpha}_0 = 1$. -/
@[simp]
lemma cumSignalRetention_zero (β : ℕ → ℝ) : cumSignalRetention β 0 = 1 := by
  simp [cumSignalRetention]

/-- One-step recurrence $\bar{\alpha}_{i+1} = \bar{\alpha}_i \alpha_{i+1}$. -/
@[simp]
lemma cumSignalRetention_succ (β : ℕ → ℝ) (i : ℕ) :
    cumSignalRetention β (i + 1) = cumSignalRetention β i * signalRetention β (i + 1) := by
  simp [cumSignalRetention, Finset.prod_range_succ]

/-- Nonnegativity of $\bar{\alpha}_i$ for all $i \le L$. -/
theorem cumSignalRetention_nonneg {L : ℕ} {β : ℕ → ℝ} (hβ : IsVarianceSchedule L β)
    {i : ℕ} (hi : i ≤ L) : 0 ≤ cumSignalRetention β i := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [cumSignalRetention_succ]
    exact mul_nonneg (ih (Nat.le_of_succ_le hi)) (signalRetention_nonneg hβ hi)

/-- Upper bound $\bar{\alpha}_i \le 1$ for all $i \le L$. -/
theorem cumSignalRetention_le_one {L : ℕ} {β : ℕ → ℝ} (hβ : IsVarianceSchedule L β)
    {i : ℕ} (hi : i ≤ L) : cumSignalRetention β i ≤ 1 := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [cumSignalRetention_succ]
    have hk := ih (Nat.le_of_succ_le hi)
    have hnn := cumSignalRetention_nonneg hβ (Nat.le_of_succ_le hi)
    exact (mul_le_of_le_one_right hnn (signalRetention_le_one hβ hi)).trans hk

/-- Antitonicity of $\bar{\alpha}_i$ along the forward diffusion process ($i < L$). -/
theorem cumSignalRetention_succ_le {L : ℕ} {β : ℕ → ℝ} (hβ : IsVarianceSchedule L β)
    {i : ℕ} (hi : i < L) : cumSignalRetention β (i + 1) ≤ cumSignalRetention β i := by
  rw [cumSignalRetention_succ]
  exact mul_le_of_le_one_right (cumSignalRetention_nonneg hβ (Nat.le_of_lt hi))
    (signalRetention_le_one hβ hi)

/-- At the terminal diffusion step `L > 0`, $\bar{\alpha}_L = 0$ because $\alpha_L = 0$. -/
theorem cumSignalRetention_last_eq_zero {L : ℕ} (hL : 0 < L) {β : ℕ → ℝ}
    (hβ : IsVarianceSchedule L β) : cumSignalRetention β L = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  rw [cumSignalRetention_succ, signalRetention_last hβ, mul_zero]

/-! ### Conditional posterior mean $\mu_q(\tau_{i-1} \mid \tau_i, \tau_0)$ -/

/-- DDPM posterior conditional mean
$$\mu_q(\tau_i, \tau_0, i) = \frac{1}{\sqrt{\alpha_i}}\left(\tau_i -
\frac{\beta_i (\tau_i - \sqrt{\bar{\alpha}_i}\tau_0)}{1 - \bar{\alpha}_i}\right)$$
from Equation (8) of `main.tex`. -/
noncomputable def ddpmPosteriorMean {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℕ → ℝ) (i : ℕ) (τᵢ τ₀ : E) : E :=
  (Real.sqrt (signalRetention β i))⁻¹ •
    (τᵢ - (β i / (1 - cumSignalRetention β i)) •
      (τᵢ - Real.sqrt (cumSignalRetention β i) • τ₀))

/-- Definitional unfolding of `ddpmPosteriorMean`. -/
theorem ddpmPosteriorMean_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℕ → ℝ) (i : ℕ) (τᵢ τ₀ : E) :
    ddpmPosteriorMean β i τᵢ τ₀ =
      (Real.sqrt (signalRetention β i))⁻¹ •
        (τᵢ - (β i / (1 - cumSignalRetention β i)) •
          (τᵢ - Real.sqrt (cumSignalRetention β i) • τ₀)) := rfl

/-- Reparameterization identity: when $\tau_i = \sqrt{\bar{\alpha}_i}\tau_0 +
\sqrt{1 - \bar{\alpha}_i}\epsilon$ with $1 - \bar{\alpha}_i > 0$, the posterior mean simplifies
to $\frac{1}{\sqrt{\alpha_i}}\left(\tau_i -
\frac{\beta_i}{\sqrt{1 - \bar{\alpha}_i}}\epsilon\right)$. -/
theorem ddpmPosteriorMean_reparam {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℕ → ℝ) (i : ℕ) (τ₀ ε : E)
    (h1m : 0 < 1 - cumSignalRetention β i) :
    ddpmPosteriorMean β i
      (Real.sqrt (cumSignalRetention β i) • τ₀ +
        Real.sqrt (1 - cumSignalRetention β i) • ε) τ₀ =
      (Real.sqrt (signalRetention β i))⁻¹ •
        ((Real.sqrt (cumSignalRetention β i) • τ₀ +
            Real.sqrt (1 - cumSignalRetention β i) • ε) -
          (β i / Real.sqrt (1 - cumSignalRetention β i)) • ε) := by
  have hsqrt_ne : Real.sqrt (1 - cumSignalRetention β i) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr h1m)
  have hsq : Real.sqrt (1 - cumSignalRetention β i) *
      Real.sqrt (1 - cumSignalRetention β i) = 1 - cumSignalRetention β i :=
    Real.mul_self_sqrt (le_of_lt h1m)
  simp only [ddpmPosteriorMean_def, add_sub_cancel_left, smul_smul]
  congr 2
  have hcoeff :
      (β i / (1 - cumSignalRetention β i)) * Real.sqrt (1 - cumSignalRetention β i) =
        β i / Real.sqrt (1 - cumSignalRetention β i) := by
    calc
      (β i / (1 - cumSignalRetention β i)) * Real.sqrt (1 - cumSignalRetention β i)
        = (β i / (Real.sqrt (1 - cumSignalRetention β i) *
            Real.sqrt (1 - cumSignalRetention β i))) *
            Real.sqrt (1 - cumSignalRetention β i) := by rw [hsq]
      _ = β i / Real.sqrt (1 - cumSignalRetention β i) := by
            field_simp [hsqrt_ne]
  rw [hcoeff]

/-- In the noiseless case $\tau_i = \sqrt{\bar{\alpha}_i}\tau_0$ with $\alpha_i > 0$, the
posterior mean recovers $\sqrt{\bar{\alpha}_{i-1}}\tau_0$. -/
theorem ddpmPosteriorMean_noiseless {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : ℕ} {β : ℕ → ℝ} (hβ : IsVarianceSchedule L β) {k : ℕ} (hk : k + 1 ≤ L)
    (hα : 0 < signalRetention β (k + 1)) (τ₀ : E) :
    ddpmPosteriorMean β (k + 1)
      (Real.sqrt (cumSignalRetention β (k + 1)) • τ₀) τ₀ =
      Real.sqrt (cumSignalRetention β k) • τ₀ := by
  have hα_bar_k : 0 ≤ cumSignalRetention β k :=
    cumSignalRetention_nonneg hβ (Nat.le_of_succ_le hk)
  have hsqrt_ne : Real.sqrt (signalRetention β (k + 1)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hα)
  simp only [ddpmPosteriorMean_def, sub_self, smul_zero, sub_zero, smul_smul]
  congr 1
  rw [cumSignalRetention_succ, Real.sqrt_mul hα_bar_k]
  field_simp [hsqrt_ne]

/-! ### Forward and reverse Gaussian transition kernels -/

section GaussianTransitions

open MeasureTheory ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One-step forward diffusion transition kernel
$q(\tau_i \mid \tau_{i-1}) = \mathcal{N}(\sqrt{1 - \beta_i}\,\tau_{i-1},\, \beta_i I)$. -/
noncomputable def ddpmForwardLaw (β : ℕ → ℝ) (i : ℕ) (τPrev : EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (Real.sqrt (signalRetention β i) • τPrev)
    (β i • (1 : Matrix ι ι ℝ))

/-- One-step parameterized reverse denoising transition kernel
$p_\theta(\tau_{i-1} \mid \tau_i) = \mathcal{N}(\mu_\theta(\tau_i, i),\, \beta_i I)$. -/
noncomputable def ddpmReverseLaw (μθ : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (β : ℕ → ℝ) (i : ℕ) (τCurr : EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (μθ τCurr i) (β i • (1 : Matrix ι ι ℝ))

/-- The forward diffusion transition law is a Gaussian measure. -/
theorem isGaussian_ddpmForwardLaw (β : ℕ → ℝ) (i : ℕ) (τPrev : EuclideanSpace ℝ ι) :
    IsGaussian (ddpmForwardLaw β i τPrev) := by
  unfold ddpmForwardLaw
  infer_instance

/-- The reverse denoising transition law is a Gaussian measure. -/
theorem isGaussian_ddpmReverseLaw (μθ : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (β : ℕ → ℝ) (i : ℕ) (τCurr : EuclideanSpace ℝ ι) :
    IsGaussian (ddpmReverseLaw μθ β i τCurr) := by
  unfold ddpmReverseLaw
  infer_instance

/-- The mean of the forward diffusion transition kernel is $\sqrt{1 - \beta_i}\,\tau_{i-1}$. -/
@[simp]
theorem integral_id_ddpmForwardLaw (β : ℕ → ℝ) (i : ℕ) (τPrev : EuclideanSpace ℝ ι) :
    ∫ x, x ∂(ddpmForwardLaw β i τPrev) = Real.sqrt (signalRetention β i) • τPrev := by
  simp [ddpmForwardLaw]

/-- The mean of the reverse denoising transition kernel is $\mu_\theta(\tau_i, i)$. -/
@[simp]
theorem integral_id_ddpmReverseLaw (μθ : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (β : ℕ → ℝ) (i : ℕ) (τCurr : EuclideanSpace ℝ ι) :
    ∫ x, x ∂(ddpmReverseLaw μθ β i τCurr) = μθ τCurr i := by
  simp [ddpmReverseLaw]

end GaussianTransitions

end Papers.arxiv_2504_00236
