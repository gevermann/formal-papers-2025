module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab, "Adaptive Control with Set-Point Tracking and Linear-like Closed-loop Behavior",
arXiv:2508.12225 (v1), https://arxiv.org/abs/2508.12225v1. Original paper copyright (c) 2025 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Modified Projection Parameter Estimator and Lyapunov Monotonicity

This module formalizes Subsection III-A of
Mohamad T. Shahab, *"Adaptive Control with Set-Point Tracking and Linear-like Closed-loop Behavior"*
(`arXiv:2508.12225v1`):

1. **Modified projection parameter estimator (`estimatorPreUpdate`, `estimatorStep`,
   `predictionError`, `paramError`)**: for $\mu > 0$ and a nonempty compact convex set
   $\overline{\mathcal{S}} \subset \mathbb{R}^d$, the pre-projected gradient update
   $\check{\theta}(t+1) = \hat{\theta}(t) + \frac{\psi(t)}{\mu + \|\psi(t)\|^2}
   [\overline{y}(t+1) - \psi(t)^\top \hat{\theta}(t)]$ followed by Euclidean
   projection $\hat{\theta}(t+1) =
   \mathrm{Proj}_{\overline{\mathcal{S}}}\{\check{\theta}(t+1)\}$ via
   `GameTheory.hilbertProjection`.
2. **Proposition 1 (`estimator_lyapunov_bound`, `estimator_step_norm_le_of_le_norm_sq`,
   `estimator_large_regressor_lyapunov_bound`, `estimator_step_norm_sq_le`)**: telescoping
   quadratic parameter-error bounds for general signals and tightened step-difference and Lyapunov
   bounds on intervals where $\|\psi(t)\|^2 \ge \mu$.

## Main declarations

- `Papers.arxiv_2508_12225.estimatorPreUpdate`,
  `Papers.arxiv_2508_12225.estimatorPreUpdate_def`,
  `Papers.arxiv_2508_12225.estimatorStep`, `Papers.arxiv_2508_12225.estimatorStep_def`,
  `Papers.arxiv_2508_12225.estimatorStep_mem`, `Papers.arxiv_2508_12225.predictionError`,
  `Papers.arxiv_2508_12225.predictionError_def`, `Papers.arxiv_2508_12225.paramError`,
  `Papers.arxiv_2508_12225.paramError_def`.
- `Papers.arxiv_2508_12225.estimator_one_step_lyapunov_le`,
  `Papers.arxiv_2508_12225.estimator_lyapunov_bound`,
  `Papers.arxiv_2508_12225.estimator_step_norm_le_of_le_norm_sq`,
  `Papers.arxiv_2508_12225.estimator_large_regressor_lyapunov_bound`,
  `Papers.arxiv_2508_12225.estimator_step_norm_sq_le`.

## Source correspondence

- `cdc25_pp_arxiv_v1.tex` (`arXiv:2508.12225v1`), Subsection III-A:
  - `\label{est2a}` (lines 755–767): `estimatorPreUpdate`.
  - `\label{est2b}` (lines 768–772): `estimatorStep`.
  - `\label{predict1}` (lines 797–802): `predictionError`, `paramError`.
  - Proposition 1 (`\label{est_prop}`, lines 805–872):
    - Part (i): `estimator_lyapunov_bound`.
    - Part (ii): `estimator_step_norm_le_of_le_norm_sq`,
      `estimator_large_regressor_lyapunov_bound`.
  - Step-size square bound used in Theorem 1(ii) (lines 2436–2445): `estimator_step_norm_sq_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2508_12225

section Estimator

variable {d : ℕ}

/-- Prediction error $e(t+1) = \overline{y}(t+1) - \psi(t)^\top \hat{\theta}(t)$. -/
def predictionError (yNext : ℝ) (ψ θHat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  yNext - inner ℝ ψ θHat

/-- Definitional unfolding of `predictionError`. -/
theorem predictionError_def (yNext : ℝ) (ψ θHat : EuclideanSpace ℝ (Fin d)) :
    predictionError yNext ψ θHat = yNext - inner ℝ ψ θHat :=
  rfl

/-- Parameter estimation error $\tilde{\theta}(t) = \hat{\theta}(t) - \theta^*$. -/
def paramError (θHat θStar : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  θHat - θStar

/-- Definitional unfolding of `paramError`. -/
theorem paramError_def (θHat θStar : EuclideanSpace ℝ (Fin d)) :
    paramError θHat θStar = θHat - θStar :=
  rfl

/-- Unprojected parameter estimator update:
$\check{\theta}(t+1) = \hat{\theta}(t) + \frac{\psi(t)}{\mu + \|\psi(t)\|^2}
[\overline{y}(t+1) - \psi(t)^\top \hat{\theta}(t)]$. -/
def estimatorPreUpdate (μ : ℝ) (yNext : ℝ) (ψ θHat : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  θHat + (predictionError yNext ψ θHat / (μ + ‖ψ‖ ^ 2)) • ψ

/-- Definitional unfolding of `estimatorPreUpdate`. -/
theorem estimatorPreUpdate_def (μ : ℝ) (yNext : ℝ) (ψ θHat : EuclideanSpace ℝ (Fin d)) :
    estimatorPreUpdate μ yNext ψ θHat =
      θHat + (predictionError yNext ψ θHat / (μ + ‖ψ‖ ^ 2)) • ψ :=
  rfl

/-- Projected parameter estimator update:
$\hat{\theta}(t+1) = \mathrm{Proj}_{\overline{\mathcal{S}}}\{\check{\theta}(t+1)\}$. -/
def estimatorStep (Sbar : Set (EuclideanSpace ℝ (Fin d))) (hNe : Sbar.Nonempty)
    (hComp : IsCompact Sbar) (hConv : Convex ℝ Sbar) (μ : ℝ) (yNext : ℝ)
    (ψ θHat : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  GameTheory.hilbertProjection Sbar hNe hComp.isComplete hConv
    (estimatorPreUpdate μ yNext ψ θHat)

/-- Definitional unfolding of `estimatorStep`. -/
theorem estimatorStep_def (Sbar : Set (EuclideanSpace ℝ (Fin d))) (hNe : Sbar.Nonempty)
    (hComp : IsCompact Sbar) (hConv : Convex ℝ Sbar) (μ : ℝ) (yNext : ℝ)
    (ψ θHat : EuclideanSpace ℝ (Fin d)) :
    estimatorStep Sbar hNe hComp hConv μ yNext ψ θHat =
      GameTheory.hilbertProjection Sbar hNe hComp.isComplete hConv
        (estimatorPreUpdate μ yNext ψ θHat) :=
  rfl

/-- Every projected parameter estimate lies in $\overline{\mathcal{S}}$. -/
@[simp]
theorem estimatorStep_mem (Sbar : Set (EuclideanSpace ℝ (Fin d))) (hNe : Sbar.Nonempty)
    (hComp : IsCompact Sbar) (hConv : Convex ℝ Sbar) (μ : ℝ) (yNext : ℝ)
    (ψ θHat : EuclideanSpace ℝ (Fin d)) :
    estimatorStep Sbar hNe hComp hConv μ yNext ψ θHat ∈ Sbar :=
  GameTheory.hilbertProjection_mem Sbar hNe hComp.isComplete hConv _

/-- Decomposition identity $e(t+1) = -\psi(t)^\top \tilde{\theta}(t) + \overline{w}(t)$. -/
theorem predictionError_eq_neg_inner_paramError_add {yNext wBar : ℝ}
    {ψ θHat θStar : EuclideanSpace ℝ (Fin d)}
    (hy : yNext = inner ℝ ψ θStar + wBar) :
    predictionError yNext ψ θHat = -inner ℝ ψ (paramError θHat θStar) + wBar := by
  rw [predictionError, paramError, hy, inner_sub_right]
  ring

/-- Single-step quadratic Lyapunov inequality for the modified projection estimator:
$\|\tilde{\theta}(t+1)\|^2 \le \|\tilde{\theta}(t)\|^2 -
\frac{1}{2} \frac{e(t+1)^2}{\mu + \|\psi(t)\|^2} +
\frac{2 \overline{w}(t)^2}{\mu + \|\psi(t)\|^2}$. -/
theorem estimator_one_step_lyapunov_le {Sbar : Set (EuclideanSpace ℝ (Fin d))}
    (hNe : Sbar.Nonempty) (hComp : IsCompact Sbar) (hConv : Convex ℝ Sbar)
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Sbar)
    {μ : ℝ} (hμ : 0 < μ) {yNext wBar : ℝ} {ψ θHat : EuclideanSpace ℝ (Fin d)}
    (hy : yNext = inner ℝ ψ θStar + wBar) :
    ‖paramError (estimatorStep Sbar hNe hComp hConv μ yNext ψ θHat) θStar‖ ^ 2 ≤
      ‖paramError θHat θStar‖ ^ 2 +
        (-(1 / 2 : ℝ) * (predictionError yNext ψ θHat ^ 2 / (μ + ‖ψ‖ ^ 2)) +
          2 * wBar ^ 2 / (μ + ‖ψ‖ ^ 2)) := by
  set θCheck := estimatorPreUpdate μ yNext ψ θHat
  set θNext := estimatorStep Sbar hNe hComp hConv μ yNext ψ θHat
  set e := predictionError yNext ψ θHat
  set denom := μ + ‖ψ‖ ^ 2
  have hdenom_pos : 0 < denom := by positivity
  have hnonexp : ‖θNext - θStar‖ ≤ ‖θCheck - θStar‖ := by
    have hlip :=
      (GameTheory.lipschitzWith_one_hilbertProjection Sbar hNe hComp.isComplete hConv).dist_le_mul
        θCheck θStar
    rw [GameTheory.hilbertProjection_eq_self hNe hComp.isComplete hConv hθStar] at hlip
    simpa [θNext, estimatorStep, dist_eq_norm] using hlip
  have hsq1 : ‖paramError θNext θStar‖ ^ 2 ≤ ‖θCheck - θStar‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnonexp 2
  have he_eq : inner ℝ ψ (θHat - θStar) = wBar - e := by
    have hp := predictionError_eq_neg_inner_paramError_add (θHat := θHat) hy
    change e = -inner ℝ ψ (θHat - θStar) + wBar at hp
    linarith
  have hdiff : θCheck - θStar = (θHat - θStar) + (e / denom) • ψ := by
    simp only [θCheck, estimatorPreUpdate, e, denom]
    abel
  have hnorm_check : ‖θCheck - θStar‖ ^ 2 =
      ‖θHat - θStar‖ ^ 2 + 2 * (e / denom) * (wBar - e) + (e / denom) ^ 2 * ‖ψ‖ ^ 2 := by
    have he_eq' : inner ℝ (θHat - θStar) ψ = wBar - e := by rw [real_inner_comm, he_eq]
    rw [hdiff, norm_add_sq_real, inner_smul_right, he_eq',
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hpsi_le : (e / denom) ^ 2 * ‖ψ‖ ^ 2 ≤ e ^ 2 / denom := by
    have h1 : ‖ψ‖ ^ 2 ≤ denom := le_add_of_nonneg_left hμ.le
    calc (e / denom) ^ 2 * ‖ψ‖ ^ 2
        = (e ^ 2 / denom ^ 2) * ‖ψ‖ ^ 2 := by rw [div_pow]
      _ ≤ (e ^ 2 / denom ^ 2) * denom :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg e) (sq_nonneg denom))
      _ = e ^ 2 / denom := by field_simp [hdenom_pos.ne']
  have hcomp_sq : -e ^ 2 + 2 * e * wBar ≤ -(1 / 2 : ℝ) * e ^ 2 + 2 * wBar ^ 2 := by
    have hsq : 0 ≤ (e - 2 * wBar) ^ 2 := sq_nonneg _
    linarith
  have hstep2 : ‖θCheck - θStar‖ ^ 2 ≤
      ‖paramError θHat θStar‖ ^ 2 + (-(1 / 2 : ℝ) * (e ^ 2 / denom) + 2 * wBar ^ 2 / denom) := by
    rw [hnorm_check, paramError]
    have hcomb : 2 * (e / denom) * (wBar - e) + (e / denom) ^ 2 * ‖ψ‖ ^ 2 ≤
        (-e ^ 2 + 2 * e * wBar) / denom := by
      have hid : 2 * (e / denom) * (wBar - e) = (-2 * e ^ 2 + 2 * e * wBar) / denom := by
        field_simp [hdenom_pos.ne']
        ring
      rw [hid]
      have hadd := add_le_add_right hpsi_le ((-2 * e ^ 2 + 2 * e * wBar) / denom)
      refine hadd.trans_eq ?_
      rw [← add_div]
      congr 1
      ring
    have hdiv_cs : (-e ^ 2 + 2 * e * wBar) / denom ≤
        -(1 / 2 : ℝ) * (e ^ 2 / denom) + 2 * wBar ^ 2 / denom := by
      have hd := div_le_div_of_nonneg_right hcomp_sq hdenom_pos.le
      refine hd.trans_eq ?_
      ring
    linarith
  exact hsq1.trans hstep2

/-- Telescoping quadratic parameter-error bound: for every $t \ge \tau \ge t_0$,
$\|\tilde{\theta}(t)\|^2 \le \|\tilde{\theta}(\tau)\|^2 + \sum_{j=\tau}^{t-1}
\left[-\frac{1}{2}\frac{e(j+1)^2}{\mu + \|\psi(j)\|^2} +
\frac{2\overline{w}(j)^2}{\mu + \|\psi(j)\|^2}\right]$. -/
theorem estimator_lyapunov_bound {Sbar : Set (EuclideanSpace ℝ (Fin d))}
    (hNe : Sbar.Nonempty) (hComp : IsCompact Sbar) (hConv : Convex ℝ Sbar)
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Sbar)
    {μ : ℝ} (hμ : 0 < μ) (t₀ : ℤ)
    (yBar wBar : ℤ → ℝ) (ψ θHat : ℤ → EuclideanSpace ℝ (Fin d))
    (hplant : ∀ j ≥ t₀, yBar (j + 1) = inner ℝ (ψ j) θStar + wBar j)
    (hest : ∀ j ≥ t₀,
      θHat (j + 1) = estimatorStep Sbar hNe hComp hConv μ (yBar (j + 1)) (ψ j) (θHat j))
    {t τ : ℤ} (hτ : t₀ ≤ τ) (ht : τ ≤ t) :
    ‖paramError (θHat t) θStar‖ ^ 2 ≤
      ‖paramError (θHat τ) θStar‖ ^ 2 +
        ∑ j ∈ Finset.Ico τ t,
          (-(1 / 2 : ℝ) * (predictionError (yBar (j + 1)) (ψ j) (θHat j) ^ 2 / (μ + ‖ψ j‖ ^ 2)) +
            2 * wBar j ^ 2 / (μ + ‖ψ j‖ ^ 2)) := by
  have hrec : ∀ k : ℕ, ‖paramError (θHat (τ + k)) θStar‖ ^ 2 ≤
      ‖paramError (θHat τ) θStar‖ ^ 2 +
        ∑ j ∈ Finset.Ico τ (τ + k),
          (-(1 / 2 : ℝ) * (predictionError (yBar (j + 1)) (ψ j) (θHat j) ^ 2 / (μ + ‖ψ j‖ ^ 2)) +
            2 * wBar j ^ 2 / (μ + ‖ψ j‖ ^ 2)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : t₀ ≤ τ + (k : ℤ) := by omega
      have hτk : τ ≤ τ + (k : ℤ) := by omega
      have heq : τ + ((k + 1 : ℕ) : ℤ) = (τ + (k : ℤ)) + 1 := by omega
      rw [heq, hest (τ + k) hk]
      have hstep := estimator_one_step_lyapunov_le hNe hComp hConv hθStar hμ
        (θHat := θHat (τ + k)) (hplant (τ + k) hk)
      have hIco : Finset.Ico τ ((τ + (k : ℤ)) + 1) =
          insert (τ + (k : ℤ)) (Finset.Ico τ (τ + (k : ℤ))) := by
        ext z
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hIco, Finset.sum_insert (by simp)]
      linarith
  have ht_eq : t = τ + ((t - τ).toNat : ℤ) := by omega
  rw [ht_eq]
  exact hrec (t - τ).toNat

/-- Single-step estimator difference bound: whenever $\hat{\theta}(t) \in \overline{\mathcal{S}}$
and $\mu > 0$,
$\|\hat{\theta}(t+1) - \hat{\theta}(t)\| \le \frac{\|\psi(t)\| |e(t+1)|}{\mu + \|\psi(t)\|^2}$. -/
theorem estimator_step_norm_le {Sbar : Set (EuclideanSpace ℝ (Fin d))}
    (hNe : Sbar.Nonempty) (hComp : IsCompact Sbar) (hConv : Convex ℝ Sbar)
    {μ : ℝ} (hμ : 0 < μ) (yNext : ℝ) (ψ θHat : EuclideanSpace ℝ (Fin d))
    (hθHat : θHat ∈ Sbar) :
    ‖estimatorStep Sbar hNe hComp hConv μ yNext ψ θHat - θHat‖ ≤
      ‖ψ‖ * |predictionError yNext ψ θHat| / (μ + ‖ψ‖ ^ 2) := by
  have hlip :=
    (GameTheory.lipschitzWith_one_hilbertProjection Sbar hNe hComp.isComplete hConv).dist_le_mul
      (estimatorPreUpdate μ yNext ψ θHat) θHat
  rw [GameTheory.hilbertProjection_eq_self hNe hComp.isComplete hConv hθHat] at hlip
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
  refine hlip.trans_eq ?_
  have hdenom_pos : 0 < μ + ‖ψ‖ ^ 2 := by positivity
  rw [estimatorPreUpdate_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_div, abs_of_pos hdenom_pos]
  ring

/-- Square-norm step difference bound:
$\|\hat{\theta}(t+1) - \hat{\theta}(t)\|^2 \le \frac{\|\psi(t)\|^2}{\mu^2} e(t+1)^2$. -/
theorem estimator_step_norm_sq_le {Sbar : Set (EuclideanSpace ℝ (Fin d))}
    (hNe : Sbar.Nonempty) (hComp : IsCompact Sbar) (hConv : Convex ℝ Sbar)
    {μ : ℝ} (hμ : 0 < μ) (yNext : ℝ) (ψ θHat : EuclideanSpace ℝ (Fin d))
    (hθHat : θHat ∈ Sbar) :
    ‖estimatorStep Sbar hNe hComp hConv μ yNext ψ θHat - θHat‖ ^ 2 ≤
      (‖ψ‖ ^ 2 / μ ^ 2) * predictionError yNext ψ θHat ^ 2 := by
  have h1 := estimator_step_norm_le hNe hComp hConv hμ yNext ψ θHat hθHat
  have h2 : ‖ψ‖ * |predictionError yNext ψ θHat| / (μ + ‖ψ‖ ^ 2) ≤
      ‖ψ‖ * |predictionError yNext ψ θHat| / μ := by
    refine div_le_div_of_nonneg_left (by positivity) hμ ?_
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
  refine hsq.trans_eq ?_
  rw [div_pow, mul_pow, sq_abs]
  ring

/-- Large-regressor parameter step bound: whenever $\|\psi(t)\|^2 \ge \mu > 0$ and
$\hat{\theta}(t) \in \overline{\mathcal{S}}$,
$\|\hat{\theta}(t+1) - \hat{\theta}(t)\| \le \frac{|e(t+1)|}{\|\psi(t)\|}$. -/
theorem estimator_step_norm_le_of_le_norm_sq {Sbar : Set (EuclideanSpace ℝ (Fin d))}
    (hNe : Sbar.Nonempty) (hComp : IsCompact Sbar) (hConv : Convex ℝ Sbar)
    {μ : ℝ} (hμ : 0 < μ) (yNext : ℝ) (ψ θHat : EuclideanSpace ℝ (Fin d))
    (hθHat : θHat ∈ Sbar) (hψ : μ ≤ ‖ψ‖ ^ 2) :
    ‖estimatorStep Sbar hNe hComp hConv μ yNext ψ θHat - θHat‖ ≤
      |predictionError yNext ψ θHat| / ‖ψ‖ := by
  have hpsi_pos : 0 < ‖ψ‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖ψ‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, sq, mul_zero] at hψ
    linarith
  have h1 := estimator_step_norm_le hNe hComp hConv hμ yNext ψ θHat hθHat
  refine h1.trans ?_
  rw [div_le_div_iff₀ (by positivity) hpsi_pos]
  have hle : ‖ψ‖ * |predictionError yNext ψ θHat| * ‖ψ‖ ≤
      |predictionError yNext ψ θHat| * (μ + ‖ψ‖ ^ 2) := by
    calc ‖ψ‖ * |predictionError yNext ψ θHat| * ‖ψ‖
        = |predictionError yNext ψ θHat| * ‖ψ‖ ^ 2 := by ring
      _ ≤ |predictionError yNext ψ θHat| * (μ + ‖ψ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hμ.le) (abs_nonneg _)
  exact hle

/-- Large-regressor telescoping Lyapunov bound: on any interval
$[\underline{t}, \overline{t}) \subset [t_0, \infty)$ where $\|\psi(j)\|^2 \ge \mu$ for all
$j \in [\underline{t}, \overline{t})$, for all $\overline{t} \ge t \ge \tau \ge \underline{t}$,
$\|\tilde{\theta}(t)\|^2 \le \|\tilde{\theta}(\tau)\|^2 + \sum_{j=\tau}^{t-1}
\left[-\frac{1}{4}\frac{e(j+1)^2}{\|\psi(j)\|^2} +
\frac{2\overline{w}(j)^2}{\|\psi(j)\|^2}\right]$. -/
theorem estimator_large_regressor_lyapunov_bound {Sbar : Set (EuclideanSpace ℝ (Fin d))}
    (hNe : Sbar.Nonempty) (hComp : IsCompact Sbar) (hConv : Convex ℝ Sbar)
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Sbar)
    {μ : ℝ} (hμ : 0 < μ) (t₀ : ℤ)
    (yBar wBar : ℤ → ℝ) (ψ θHat : ℤ → EuclideanSpace ℝ (Fin d))
    (hplant : ∀ j ≥ t₀, yBar (j + 1) = inner ℝ (ψ j) θStar + wBar j)
    (hest : ∀ j ≥ t₀,
      θHat (j + 1) = estimatorStep Sbar hNe hComp hConv μ (yBar (j + 1)) (ψ j) (θHat j))
    {t_low t_high : ℤ} (ht_low : t₀ ≤ t_low)
    (hlarge : ∀ j ∈ Finset.Ico t_low t_high, μ ≤ ‖ψ j‖ ^ 2)
    {t τ : ℤ} (hτ : t_low ≤ τ) (hτt : τ ≤ t) (ht : t ≤ t_high) :
    ‖paramError (θHat t) θStar‖ ^ 2 ≤
      ‖paramError (θHat τ) θStar‖ ^ 2 +
        ∑ j ∈ Finset.Ico τ t,
          (-(1 / 4 : ℝ) * (predictionError (yBar (j + 1)) (ψ j) (θHat j) ^ 2 / ‖ψ j‖ ^ 2) +
            2 * wBar j ^ 2 / ‖ψ j‖ ^ 2) := by
  have h1 := estimator_lyapunov_bound hNe hComp hConv hθStar hμ t₀ yBar wBar ψ θHat hplant hest
    (ht_low.trans hτ) hτt
  refine h1.trans (add_le_add le_rfl (Finset.sum_le_sum fun j hj ↦ ?_))
  have hj_large : μ ≤ ‖ψ j‖ ^ 2 :=
    hlarge j (Finset.mem_Ico.mpr ⟨hτ.trans (Finset.mem_Ico.mp hj).1,
      (Finset.mem_Ico.mp hj).2.trans_le ht⟩)
  have hpsi_pos : 0 < ‖ψ j‖ ^ 2 := hμ.trans_le hj_large
  have hdenom_le : μ + ‖ψ j‖ ^ 2 ≤ 2 * ‖ψ j‖ ^ 2 := by linarith
  have hdenom_pos : 0 < μ + ‖ψ j‖ ^ 2 := by positivity
  have hdiv : predictionError (yBar (j + 1)) (ψ j) (θHat j) ^ 2 / (2 * ‖ψ j‖ ^ 2) ≤
      predictionError (yBar (j + 1)) (ψ j) (θHat j) ^ 2 / (μ + ‖ψ j‖ ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hdenom_pos hdenom_le
  have hid : predictionError (yBar (j + 1)) (ψ j) (θHat j) ^ 2 / (2 * ‖ψ j‖ ^ 2) =
      (1 / 2 : ℝ) * (predictionError (yBar (j + 1)) (ψ j) (θHat j) ^ 2 / ‖ψ j‖ ^ 2) := by
    ring
  rw [hid] at hdiv
  have hterm1 :
      -(1 / 2 : ℝ) * (predictionError (yBar (j + 1)) (ψ j) (θHat j) ^ 2 / (μ + ‖ψ j‖ ^ 2)) ≤
        -(1 / 4 : ℝ) * (predictionError (yBar (j + 1)) (ψ j) (θHat j) ^ 2 / ‖ψ j‖ ^ 2) := by
    linarith
  have hterm2 : 2 * wBar j ^ 2 / (μ + ‖ψ j‖ ^ 2) ≤ 2 * wBar j ^ 2 / ‖ψ j‖ ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) hpsi_pos (le_add_of_nonneg_left hμ.le)
  exact add_le_add hterm1 hterm2

end Estimator

end Papers.arxiv_2508_12225
