module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuxia Chen, Taposh Banerjee, Vahid Tarokh,
   "Conditional Score Learning for Quickest Change Detection in Markov Transition Kernels",
   arXiv:2511.03953 (v1), https://arxiv.org/abs/2511.03953. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2511_03953.ConditionalScore

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional Score Matching Objective and Surrogate Equivalence (`arXiv:2511.03953v1`, Section 3)

Formalizes the joint-versus-conditional score identity $\nabla_y \log p_{\mathrm{joint}}(x, y)
= \nabla_y \log p(y \mid x)$, the conditional score matching objective $J(\theta)$, its
inner-product expansion, the multivariate integration-by-parts elimination of the unknown target
score, the tractable surrogate objective $\widetilde{J}(\theta)$, the additive constant relation
$J(\theta) = \widetilde{J}(\theta) + C$, equivalence of minimizers on any parameter set $\Theta$,
and characterization of global zeros $J(\theta^*) = 0$.

## Main declarations

1. **Joint vs. conditional score identity** (`sec:score_learning`, Eq. (9)):
   `joint_vs_cond_score`.
2. **Conditional score matching loss and expansion** (Eqs. (10)–(11)):
   `condScoreMatchingLoss`, `condScoreMatchingLoss_nonneg`, `condScoreMatchingLoss_expand`.
3. **Integration-by-parts cross-term identity** (Eqs. (12)–(14)):
   `cross_term_eq_divergence`.
4. **Surrogate score matching loss and minimizer equivalence** (Eq. (15)):
   `surrogateScoreMatchingLoss`, `condScoreMatchingLoss_eq_surrogate_add_const`,
   `isMinOn_condScoreMatchingLoss_iff`, `condScoreMatchingLoss_eq_zero_iff_ae`,
   `condScoreMatchingLoss_eq_zero_iff_ae_withDensity`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.03953v1`), Section 3:
* `\label{eq:score_joint_identity}` (Eq. (9)): `joint_vs_cond_score`.
* `\label{eq:loss_conditional}` (Eq. (10)): `condScoreMatchingLoss`,
  `condScoreMatchingLoss_nonneg`, `condScoreMatchingLoss_eq_zero_iff_ae`.
* `\label{eq:loss_expanded}` (Eq. (11)): `condScoreMatchingLoss_expand`.
* `\label{eq:3rd_term}`, `\label{eq:int_byparts}`, `\label{eq:regularity}` (Eqs. (12)–(14)):
  `cross_term_eq_divergence`.
* `\label{eq:surrogate_loss}` (Eq. (15) & minimizer equivalence): `surrogateScoreMatchingLoss`,
  `condScoreMatchingLoss_eq_surrogate_add_const`, `isMinOn_condScoreMatchingLoss_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_03953

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Joint vs. Conditional Score Identity (Section 3.1, Eq. (9)) -/

section JointScore

variable {α : Type*} {d : ℕ}

/-- **Joint-versus-conditional score identity** (`Eq. (9)`): for a joint density
$p_{\mathrm{joint}}(x, y) = \pi(x) p(y \mid x)$ with $\pi(x) > 0$ and $p(\cdot \mid x)$
continuous and nonzero at $y$, differentiating $\log p_{\mathrm{joint}}(x, y)$ with respect to
$y$ eliminates $\log \pi(x)$ and recovers $\nabla_y \log p(y \mid x)$. -/
theorem joint_vs_cond_score {π : α → ℝ} {p : α → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : α} {y : EuclideanSpace ℝ (Fin d)} (hπ : 0 < π x)
    (hp_cont : ContinuousAt (p x) y) (hp_ne : p x y ≠ 0) :
    condScore (fun a z ↦ π a * p a z) x y = condScore p x y :=
  condScore_of_indep (pX := π) (pY := p x) hπ.ne' hp_cont hp_ne

end JointScore

/-! ### 2. Conditional Score Matching Objective and Surrogate Equivalence (Eqs. (10)–(15)) -/

section ScoreMatchingObjective

variable {Θ α : Type*} [MeasurableSpace α] {d : ℕ}

/-- **Conditional score matching loss** (`Eq. (10)`):
$$J(\theta) \triangleq \mathbb{E}_{(x, y) \sim p}\left[
\frac{1}{2} \|\psi(y, x; \theta) - \nabla_y \log p(y \mid x)\|^2\right]$$
under the joint density $\pi(x) p(y \mid x)$ with respect to $\mu_X \otimes \mathrm{vol}$. -/
@[expose] def condScoreMatchingLoss
    (ψ : EuclideanSpace ℝ (Fin d) → α → Θ → EuclideanSpace ℝ (Fin d))
    (p : α → EuclideanSpace ℝ (Fin d) → ℝ) (π : α → ℝ)
    (μX : Measure α) (θ : Θ) : ℝ :=
  ∫ x, (∫ y, π x * p x y * ((1 / 2 : ℝ) * ‖ψ y x θ - condScore p x y‖ ^ 2)) ∂μX

theorem condScoreMatchingLoss_def
    (ψ : EuclideanSpace ℝ (Fin d) → α → Θ → EuclideanSpace ℝ (Fin d))
    (p : α → EuclideanSpace ℝ (Fin d) → ℝ) (π : α → ℝ)
    (μX : Measure α) (θ : Θ) :
    condScoreMatchingLoss ψ p π μX θ =
      ∫ x, (∫ y, π x * p x y * ((1 / 2 : ℝ) * ‖ψ y x θ - condScore p x y‖ ^ 2)) ∂μX :=
  rfl

/-- Nonnegativity of the conditional score matching loss whenever $\pi(x) \ge 0$ and
$p(y \mid x) \ge 0$. -/
theorem condScoreMatchingLoss_nonneg
    {ψ : EuclideanSpace ℝ (Fin d) → α → Θ → EuclideanSpace ℝ (Fin d)}
    {p : α → EuclideanSpace ℝ (Fin d) → ℝ} {π : α → ℝ} {μX : Measure α}
    (hπ : ∀ᵐ x ∂μX, 0 ≤ π x) (hp : ∀ x, ∀ᵐ y ∂volume, 0 ≤ p x y) (θ : Θ) :
    0 ≤ condScoreMatchingLoss ψ p π μX θ := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hπ] with x hx
  refine integral_nonneg_of_ae ?_
  filter_upwards [hp x] with y hy
  exact mul_nonneg (mul_nonneg hx hy) (mul_nonneg (by positivity) (sq_nonneg _))

/-- **Quadratic expansion of the conditional score matching loss** (`Eq. (11)`):
$$J(\theta) = \mathbb{E}\left[\frac{1}{2}\|\psi(y, x; \theta)\|^2\right]
+ \mathbb{E}\left[\frac{1}{2}\|\nabla_y \log p(y \mid x)\|^2\right]
+ \mathbb{E}\left[-\langle \psi(y, x; \theta), \nabla_y \log p(y \mid x) \rangle\right].$$ -/
theorem condScoreMatchingLoss_expand
    {ψ : EuclideanSpace ℝ (Fin d) → α → Θ → EuclideanSpace ℝ (Fin d)}
    {p : α → EuclideanSpace ℝ (Fin d) → ℝ} {π : α → ℝ} {μX : Measure α} {θ : Θ}
    (hint_ψ_y : ∀ x, Integrable (fun y ↦ π x * p x y * ((1 / 2 : ℝ) * ‖ψ y x θ‖ ^ 2)) volume)
    (hint_s_y : ∀ x,
      Integrable (fun y ↦ π x * p x y * ((1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2)) volume)
    (hint_c_y : ∀ x,
      Integrable (fun y ↦ π x * p x y * (-inner ℝ (ψ y x θ) (condScore p x y))) volume)
    (hint_ψ_x : Integrable
      (fun x ↦ ∫ y, π x * p x y * ((1 / 2 : ℝ) * ‖ψ y x θ‖ ^ 2)) μX)
    (hint_s_x : Integrable
      (fun x ↦ ∫ y, π x * p x y * ((1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2)) μX)
    (hint_c_x : Integrable
      (fun x ↦ ∫ y, π x * p x y * (-inner ℝ (ψ y x θ) (condScore p x y))) μX) :
    condScoreMatchingLoss ψ p π μX θ =
      (∫ x, (∫ y, π x * p x y * ((1 / 2 : ℝ) * ‖ψ y x θ‖ ^ 2)) ∂μX) +
        (∫ x, (∫ y, π x * p x y * ((1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2)) ∂μX) +
        (∫ x, (∫ y, π x * p x y * (-inner ℝ (ψ y x θ) (condScore p x y))) ∂μX) := by
  have hinner_eq : ∀ x : α,
      (∫ y, π x * p x y * ((1 / 2 : ℝ) * ‖ψ y x θ - condScore p x y‖ ^ 2)) =
      (∫ y, π x * p x y * ((1 / 2 : ℝ) * ‖ψ y x θ‖ ^ 2)) +
        (∫ y, π x * p x y * ((1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2)) +
        (∫ y, π x * p x y * (-inner ℝ (ψ y x θ) (condScore p x y))) := by
    intro x
    have hpt :
        (fun y ↦ π x * p x y * ((1 / 2 : ℝ) * ‖ψ y x θ - condScore p x y‖ ^ 2)) =
        fun y ↦ (π x * p x y * ((1 / 2 : ℝ) * ‖ψ y x θ‖ ^ 2) +
          π x * p x y * ((1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2)) +
          π x * p x y * (-inner ℝ (ψ y x θ) (condScore p x y)) := by
      ext y
      rw [norm_sub_sq_real]
      ring
    rw [hpt,
      integral_add
        (f := fun y ↦ π x * p x y * ((1 / 2 : ℝ) * ‖ψ y x θ‖ ^ 2) +
          π x * p x y * ((1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2))
        (g := fun y ↦ π x * p x y * (-inner ℝ (ψ y x θ) (condScore p x y)))
        ((hint_ψ_y x).add (hint_s_y x)) (hint_c_y x),
      integral_add
        (f := fun y ↦ π x * p x y * ((1 / 2 : ℝ) * ‖ψ y x θ‖ ^ 2))
        (g := fun y ↦ π x * p x y * ((1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2))
        (hint_ψ_y x) (hint_s_y x)]
  simp_rw [condScoreMatchingLoss, hinner_eq]
  rw [integral_add
      (f := fun x ↦ (∫ y, π x * p x y * ((1 / 2 : ℝ) * ‖ψ y x θ‖ ^ 2)) +
        ∫ y, π x * p x y * ((1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2))
      (g := fun x ↦ ∫ y, π x * p x y * (-inner ℝ (ψ y x θ) (condScore p x y)))
      (hint_ψ_x.add hint_s_x) hint_c_x,
    integral_add
      (f := fun x ↦ ∫ y, π x * p x y * ((1 / 2 : ℝ) * ‖ψ y x θ‖ ^ 2))
      (g := fun x ↦ ∫ y, π x * p x y * ((1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2))
      hint_ψ_x hint_s_x]

/-- **Integration-by-parts identity for the score-matching cross term** (`Eqs. (12)–(14)`):
via `integral_partialDeriv_eq_zero_of_tendsto`,
$$\mathbb{E}_{(x, y) \sim p}\left[-\langle \psi(y, x; \theta), \nabla_y \log p(y \mid x)
\rangle\right]
= \mathbb{E}_{(x, y) \sim p}\left[\sum_{i=1}^d \partial_{y_i} \psi_i(y, x; \theta)\right].$$ -/
theorem cross_term_eq_divergence
    {ψ : EuclideanSpace ℝ (Fin d) → α → Θ → EuclideanSpace ℝ (Fin d)}
    {p : α → EuclideanSpace ℝ (Fin d) → ℝ} {π : α → ℝ} {μX : Measure α} {θ : Θ}
    (hp_nonneg : ∀ x z, 0 ≤ p x z) (hp_diff : ∀ x, Differentiable ℝ (p x))
    (hψ_diff : ∀ (x) (i : Fin d), Differentiable ℝ (fun z ↦ ψ z x θ i))
    (hint_score : ∀ (x) (i : Fin d),
      Integrable (fun y ↦ p x y * (condScore p x y i * ψ y x θ i)) volume)
    (hint_div : ∀ (x) (i : Fin d),
      Integrable (fun y ↦ p x y * partialDeriv i (fun z ↦ ψ z x θ i) y) volume)
    (hbot : ∀ (x) (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ p x (y + t • EuclideanSpace.single i 1) *
        ψ (y + t • EuclideanSpace.single i 1) x θ i) atBot (𝓝 0))
    (htop : ∀ (x) (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ p x (y + t • EuclideanSpace.single i 1) *
        ψ (y + t • EuclideanSpace.single i 1) x θ i) atTop (𝓝 0)) :
    (∫ x, (∫ y, π x * p x y * (-inner ℝ (ψ y x θ) (condScore p x y))) ∂μX) =
      ∫ x, (∫ y, π x * p x y *
        (∑ i : Fin d, partialDeriv i (fun z ↦ ψ z x θ i) y)) ∂μX := by
  have hinner_x : ∀ x : α,
      (∫ y, π x * p x y * (-inner ℝ (ψ y x θ) (condScore p x y))) =
      ∫ y, π x * p x y * (∑ i : Fin d, partialDeriv i (fun z ↦ ψ z x θ i) y) := by
    intro x
    have hibp := integral_mul_divergence_eq_neg_integral_inner
      (hp_nonneg x) (hp_diff x) (hψ_diff x) (hint_score x) (hint_div x) (hbot x) (htop x)
    have hlhs : (fun y ↦ π x * p x y * (-inner ℝ (ψ y x θ) (condScore p x y))) =
        fun y ↦ (-π x) * (p x y * inner ℝ (condScore p x y) (ψ y x θ)) := by
      ext y
      rw [real_inner_comm]
      ring
    have hrhs : (fun y ↦ π x * p x y * (∑ i : Fin d, partialDeriv i (fun z ↦ ψ z x θ i) y)) =
        fun y ↦ π x * (p x y * ∑ i : Fin d, partialDeriv i (fun z ↦ ψ z x θ i) y) := by
      ext y; ring
    rw [hlhs, hrhs, integral_const_mul, integral_const_mul, hibp]
    simp_rw [condScore_def]
    ring
  simp_rw [hinner_x]

/-- **Tractable surrogate score matching objective** (`Eq. (15)`):
$$\widetilde{J}(\theta) \triangleq \mathbb{E}_{(x, y) \sim p}\left[
\sum_{i=1}^d \left(\frac{1}{2} \psi_i(y, x; \theta)^2 + \partial_{y_i} \psi_i(y, x; \theta)
\right)\right],$$
which depends only on the model $\psi(\cdot, \cdot; \theta)$ and its coordinate derivatives,
without evaluating the unknown conditional density $p(y \mid x)$. -/
@[expose] def surrogateScoreMatchingLoss
    (ψ : EuclideanSpace ℝ (Fin d) → α → Θ → EuclideanSpace ℝ (Fin d))
    (p : α → EuclideanSpace ℝ (Fin d) → ℝ) (π : α → ℝ)
    (μX : Measure α) (θ : Θ) : ℝ :=
  ∫ x, (∫ y, π x * p x y *
    (∑ i : Fin d, ((1 / 2 : ℝ) * (ψ y x θ i) ^ 2 +
      partialDeriv i (fun z ↦ ψ z x θ i) y))) ∂μX

theorem surrogateScoreMatchingLoss_def
    (ψ : EuclideanSpace ℝ (Fin d) → α → Θ → EuclideanSpace ℝ (Fin d))
    (p : α → EuclideanSpace ℝ (Fin d) → ℝ) (π : α → ℝ)
    (μX : Measure α) (θ : Θ) :
    surrogateScoreMatchingLoss ψ p π μX θ =
      ∫ x, (∫ y, π x * p x y *
        (∑ i : Fin d, ((1 / 2 : ℝ) * (ψ y x θ i) ^ 2 +
          partialDeriv i (fun z ↦ ψ z x θ i) y))) ∂μX :=
  rfl

private lemma half_norm_sq_euclidean (v : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 = ∑ i : Fin d, (1 / 2 : ℝ) * (v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- **Equivalence of conditional score matching loss and surrogate objective up to an additive
constant** (Section 3.1, following Eq. (15)):
$$J(\theta) = \widetilde{J}(\theta)
+ \frac{1}{2} \mathbb{E}_{(x, y) \sim p}\left[\|\nabla_y \log p(y \mid x)\|^2\right],$$
where the second term is independent of $\theta$. -/
theorem condScoreMatchingLoss_eq_surrogate_add_const
    {ψ : EuclideanSpace ℝ (Fin d) → α → Θ → EuclideanSpace ℝ (Fin d)}
    {p : α → EuclideanSpace ℝ (Fin d) → ℝ} {π : α → ℝ} {μX : Measure α} {θ : Θ}
    (hp_nonneg : ∀ x z, 0 ≤ p x z) (hp_diff : ∀ x, Differentiable ℝ (p x))
    (hψ_diff : ∀ (x) (i : Fin d), Differentiable ℝ (fun z ↦ ψ z x θ i))
    (hint_score : ∀ (x) (i : Fin d),
      Integrable (fun y ↦ p x y * (condScore p x y i * ψ y x θ i)) volume)
    (hint_div : ∀ (x) (i : Fin d),
      Integrable (fun y ↦ p x y * partialDeriv i (fun z ↦ ψ z x θ i) y) volume)
    (hbot : ∀ (x) (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ p x (y + t • EuclideanSpace.single i 1) *
        ψ (y + t • EuclideanSpace.single i 1) x θ i) atBot (𝓝 0))
    (htop : ∀ (x) (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ p x (y + t • EuclideanSpace.single i 1) *
        ψ (y + t • EuclideanSpace.single i 1) x θ i) atTop (𝓝 0))
    (hint_ψ_y : ∀ x, Integrable (fun y ↦ π x * p x y * ((1 / 2 : ℝ) * ‖ψ y x θ‖ ^ 2)) volume)
    (hint_s_y : ∀ x,
      Integrable (fun y ↦ π x * p x y * ((1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2)) volume)
    (hint_c_y : ∀ x,
      Integrable (fun y ↦ π x * p x y * (-inner ℝ (ψ y x θ) (condScore p x y))) volume)
    (hint_div_y : ∀ x,
      Integrable (fun y ↦ π x * p x y *
        (∑ i : Fin d, partialDeriv i (fun z ↦ ψ z x θ i) y)) volume)
    (hint_ψ_x : Integrable
      (fun x ↦ ∫ y, π x * p x y * ((1 / 2 : ℝ) * ‖ψ y x θ‖ ^ 2)) μX)
    (hint_s_x : Integrable
      (fun x ↦ ∫ y, π x * p x y * ((1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2)) μX)
    (hint_c_x : Integrable
      (fun x ↦ ∫ y, π x * p x y * (-inner ℝ (ψ y x θ) (condScore p x y))) μX)
    (hint_div_x : Integrable
      (fun x ↦ ∫ y, π x * p x y *
        (∑ i : Fin d, partialDeriv i (fun z ↦ ψ z x θ i) y)) μX) :
    condScoreMatchingLoss ψ p π μX θ =
      surrogateScoreMatchingLoss ψ p π μX θ +
        (1 / 2 : ℝ) * ∫ x, (∫ y, π x * p x y * ‖condScore p x y‖ ^ 2) ∂μX := by
  rw [condScoreMatchingLoss_expand hint_ψ_y hint_s_y hint_c_y hint_ψ_x hint_s_x hint_c_x,
    cross_term_eq_divergence hp_nonneg hp_diff hψ_diff hint_score hint_div hbot htop]
  have hcomb :
      (∫ x, (∫ y, π x * p x y * ((1 / 2 : ℝ) * ‖ψ y x θ‖ ^ 2)) ∂μX) +
        (∫ x, (∫ y, π x * p x y *
          (∑ i : Fin d, partialDeriv i (fun z ↦ ψ z x θ i) y)) ∂μX) =
      surrogateScoreMatchingLoss ψ p π μX θ := by
    rw [← integral_add hint_ψ_x hint_div_x]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← integral_add (hint_ψ_y x) (hint_div_y x)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [half_norm_sq_euclidean, ← mul_add, ← Finset.sum_add_distrib]
  have hconst :
      (∫ x, (∫ y, π x * p x y * ((1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2)) ∂μX) =
      (1 / 2 : ℝ) * ∫ x, (∫ y, π x * p x y * ‖condScore p x y‖ ^ 2) ∂μX := by
    have hfun : (fun x ↦ ∫ y, π x * p x y * ((1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2)) =
        fun x ↦ (1 / 2 : ℝ) * ∫ y, π x * p x y * ‖condScore p x y‖ ^ 2 := by
      ext x
      have hinner : (fun y ↦ π x * p x y * ((1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2)) =
          fun y ↦ (1 / 2 : ℝ) * (π x * p x y * ‖condScore p x y‖ ^ 2) := by
        ext y; ring
      rw [hinner, integral_const_mul]
    rw [hfun, integral_const_mul]
  linarith

/-- **Minimizer equivalence between $J$ and $\widetilde{J}$** (Section 3.1): if
$J(\theta) = \widetilde{J}(\theta) + C$ holds for every $\theta \in s$ with a $\theta$-independent
constant $C$, then $\theta^*$ minimizes $J$ on $s$ if and only if $\theta^*$ minimizes
$\widetilde{J}$ on $s$. -/
theorem isMinOn_condScoreMatchingLoss_iff
    {ψ : EuclideanSpace ℝ (Fin d) → α → Θ → EuclideanSpace ℝ (Fin d)}
    {p : α → EuclideanSpace ℝ (Fin d) → ℝ} {π : α → ℝ} {μX : Measure α} {s : Set Θ}
    {θStar : Θ} (hθStar : θStar ∈ s)
    (heq : ∀ θ ∈ s, condScoreMatchingLoss ψ p π μX θ =
      surrogateScoreMatchingLoss ψ p π μX θ +
        (1 / 2 : ℝ) * ∫ x, (∫ y, π x * p x y * ‖condScore p x y‖ ^ 2) ∂μX) :
    IsMinOn (condScoreMatchingLoss ψ p π μX) s θStar ↔
      IsMinOn (surrogateScoreMatchingLoss ψ p π μX) s θStar := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro hmin θ hθ
    have hle := hmin θ hθ
    rw [heq θStar hθStar, heq θ hθ, add_le_add_iff_right] at hle
    exact hle
  · intro hmin θ hθ
    rw [heq θStar hθStar, heq θ hθ, add_le_add_iff_right]
    exact hmin θ hθ

/-- **Zero-loss characterization of exact score recovery** (Section 3.1): under nonnegativity and
joint integrability, $J(\theta^*) = 0$ if and only if $\psi(y, x; \theta^*) =
\nabla_y \log p(y \mid x)$ almost everywhere on the support $\{(x, y) \mid \pi(x) p(y \mid x)
\ne 0\}$. -/
theorem condScoreMatchingLoss_eq_zero_iff_ae
    {ψ : EuclideanSpace ℝ (Fin d) → α → Θ → EuclideanSpace ℝ (Fin d)}
    {p : α → EuclideanSpace ℝ (Fin d) → ℝ} {π : α → ℝ} {μX : Measure α} [SFinite μX]
    {θStar : Θ} (hπ : ∀ x, 0 ≤ π x) (hp : ∀ x y, 0 ≤ p x y)
    (hint : Integrable (fun pair : α × EuclideanSpace ℝ (Fin d) ↦
      π pair.1 * p pair.1 pair.2 *
        ((1 / 2 : ℝ) * ‖ψ pair.2 pair.1 θStar - condScore p pair.1 pair.2‖ ^ 2))
      (μX.prod volume)) :
    condScoreMatchingLoss ψ p π μX θStar = 0 ↔
      ∀ᵐ pair : α × EuclideanSpace ℝ (Fin d) ∂(μX.prod volume),
        π pair.1 * p pair.1 pair.2 ≠ 0 →
          ψ pair.2 pair.1 θStar = condScore p pair.1 pair.2 := by
  have hprod : condScoreMatchingLoss ψ p π μX θStar =
      ∫ pair : α × EuclideanSpace ℝ (Fin d),
        π pair.1 * p pair.1 pair.2 *
          ((1 / 2 : ℝ) * ‖ψ pair.2 pair.1 θStar - condScore p pair.1 pair.2‖ ^ 2)
        ∂(μX.prod volume) := by
    rw [integral_prod _ hint]
    rfl
  have hnonneg : 0 ≤ᵐ[μX.prod volume] fun pair : α × EuclideanSpace ℝ (Fin d) ↦
      π pair.1 * p pair.1 pair.2 *
        ((1 / 2 : ℝ) * ‖ψ pair.2 pair.1 θStar - condScore p pair.1 pair.2‖ ^ 2) :=
    ae_of_all _ fun pair ↦
      mul_nonneg (mul_nonneg (hπ pair.1) (hp pair.1 pair.2))
        (mul_nonneg (by positivity) (sq_nonneg _))
  rw [hprod, integral_eq_zero_iff_of_nonneg_ae hnonneg hint]
  refine Filter.eventually_congr (.of_forall fun pair ↦ ?_)
  simp [mul_eq_zero, sub_eq_zero, imp_iff_not_or]

/-- Equivalent characterization of $J(\theta^*) = 0$ in terms of the joint density measure
`(μX.prod volume).withDensity (fun pair ↦ ENNReal.ofReal (π pair.1 * p pair.1 pair.2))`. -/
theorem condScoreMatchingLoss_eq_zero_iff_ae_withDensity
    {ψ : EuclideanSpace ℝ (Fin d) → α → Θ → EuclideanSpace ℝ (Fin d)}
    {p : α → EuclideanSpace ℝ (Fin d) → ℝ} {π : α → ℝ} {μX : Measure α} [SFinite μX]
    {θStar : Θ}
    (hmeas : Measurable (fun pair : α × EuclideanSpace ℝ (Fin d) ↦ π pair.1 * p pair.1 pair.2))
    (hπ : ∀ x, 0 ≤ π x) (hp : ∀ x y, 0 ≤ p x y)
    (hint : Integrable (fun pair : α × EuclideanSpace ℝ (Fin d) ↦
      π pair.1 * p pair.1 pair.2 *
        ((1 / 2 : ℝ) * ‖ψ pair.2 pair.1 θStar - condScore p pair.1 pair.2‖ ^ 2))
      (μX.prod volume)) :
    condScoreMatchingLoss ψ p π μX θStar = 0 ↔
      ∀ᵐ pair : α × EuclideanSpace ℝ (Fin d)
        ∂((μX.prod volume).withDensity (fun q ↦ ENNReal.ofReal (π q.1 * p q.1 q.2))),
        ψ pair.2 pair.1 θStar = condScore p pair.1 pair.2 := by
  have hmeas_dens :
      Measurable (fun q : α × EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (π q.1 * p q.1 q.2)) :=
    ENNReal.measurable_ofReal.comp hmeas
  rw [condScoreMatchingLoss_eq_zero_iff_ae hπ hp hint, ae_withDensity_iff hmeas_dens]
  refine Filter.eventually_congr (.of_forall fun pair ↦ ?_)
  have hnonneg : 0 ≤ π pair.1 * p pair.1 pair.2 := mul_nonneg (hπ pair.1) (hp pair.1 pair.2)
  simp [ENNReal.ofReal_eq_zero, not_le, hnonneg.lt_iff_ne']

end ScoreMatchingObjective

end Papers.arxiv_2511_03953
